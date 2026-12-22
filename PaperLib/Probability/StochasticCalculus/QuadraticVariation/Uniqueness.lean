module

public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Variation

/-!
# Bounded-Variation Local Martingale Vanishing and Semimartingale Uniqueness

This module proves the vanishing of continuous bounded-variation local martingales, canonical
continuous semimartingale decomposition uniqueness, uniqueness of predictable quadratic variation,
and domain-authentic `[Nontrivial]` witnesses on Wiener space:

1. **Bounded-variation local martingales**:
   `ProbabilityTheory.indist_zero_of_locally_martingale_of_locallyBoundedVariationOn`, showing that
   every `(ℱ, P)`-local martingale started at `0` with `P`-almost surely continuous sample paths of
   locally bounded variation is `P`-indistinguishable from `0` on any finite measure space.
2. **Canonical decomposition and bracket uniqueness**:
   `ProbabilityTheory.indist_of_locally_martingale_add_eq` and
   `ProbabilityTheory.IsPredictableQuadVar.indist`.
3. **Wiener-space witnesses**:
   `ProbabilityTheory.exists_nontrivial_isPredictableQuadVar` and
   `ProbabilityTheory.exists_nontrivial_not_isPredictableQuadVar`.

## Main declarations

* `ProbabilityTheory.indist_zero_of_locally_martingale_of_locallyBoundedVariationOn`,
  `ProbabilityTheory.indist_of_locally_martingale_add_eq`,
  `ProbabilityTheory.IsPredictableQuadVar.indist`,
  `ProbabilityTheory.exists_nontrivial_isPredictableQuadVar`,
  `ProbabilityTheory.exists_nontrivial_not_isPredictableQuadVar`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Bounded-variation local martingales and canonical decomposition uniqueness -/

namespace ProbabilityTheory

section BoundedVariationLocalMartingale

private lemma locallyBoundedVariationOn_stopped_path {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : LocallyBoundedVariationOn (fun t ↦ X t ω) univ) (τ : Ω → WithTop ℝ≥0) :
    LocallyBoundedVariationOn (fun t ↦ stoppedProcess X τ t ω) univ := fun a b _ _ ↦ by
  rw [univ_inter]
  cases hτ : τ ω with
  | top =>
    have hab : BoundedVariationOn (fun t ↦ X t ω) (Icc a b) := by
      simpa only [univ_inter] using hX a b (mem_univ _) (mem_univ _)
    exact hab.congr fun _ _ ↦ (stoppedProcess_eq_of_le (hτ ▸ le_top)).symm
  | coe v =>
    have h0b : BoundedVariationOn (fun t ↦ X t ω) (Icc 0 b) := by
      simpa only [univ_inter] using hX 0 b (mem_univ _) (mem_univ _)
    have heq_min : EqOn (fun s ↦ stoppedProcess X τ s ω)
        ((fun s ↦ X s ω) ∘ fun s ↦ min s v) (Icc a b) := fun s _ ↦ by
      dsimp only [Function.comp_apply]; rcases le_total s v with hsv | hvs
      · simp [min_eq_left hsv, stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr hsv)]
      · rw [min_eq_right hvs, stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hvs), hτ]; rfl
    rw [BoundedVariationOn, eVariationOn.congr heq_min,
      eVariationOn.comp_eq_of_monotoneOn _ _ (fun _ _ _ _ hle ↦ min_le_min_right v hle)]
    exact ne_of_lt ((eVariationOn.mono _ (by
        rintro _ ⟨s, hs, rfl⟩; exact ⟨zero_le, (min_le_left _ _).trans hs.2⟩)).trans_lt
      (lt_top_iff_ne_top.mpr h0b))

private lemma ae_eq_zero_of_martingale_of_eVariationOn_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : Martingale W₀ ℱ μ) (hW₀_zero : ∀ ω, W₀ 0 ω = 0)
    (hW₀_cont : ∀ ω, Continuous (fun t ↦ W₀ t ω)) {R : ℝ} (hR : 0 ≤ R)
    (hvar : ∀ t ω, eVariationOn (fun s ↦ W₀ s ω) (Icc 0 t) ≤ ENNReal.ofReal R) (t : ℝ≥0) :
    W₀ t =ᵐ[μ] 0 := by
  have hbound (s : ℝ≥0) (ω : Ω) : |W₀ s ω| ≤ R := by
    have hed := (eVariationOn.edist_le (fun u ↦ W₀ u ω)
      (⟨zero_le, le_rfl⟩ : s ∈ Icc 0 s) (⟨le_rfl, zero_le⟩ : (0 : ℝ≥0) ∈ Icc 0 s)).trans (hvar s ω)
    rw [hW₀_zero ω, edist_dist, Real.dist_eq, sub_zero] at hed
    exact (ENNReal.ofReal_le_ofReal_iff hR).mp hed
  have hlp (s : ℝ≥0) : MemLp (W₀ s) 2 μ :=
    MemLp.of_bound ((hW₀.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable R
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbound s ω)
  have hstep_orth {u v : ℝ≥0} (huv : u ≤ v) :
      ∫ ω, (W₀ v ω) ^ 2 ∂μ - ∫ ω, (W₀ u ω) ^ 2 ∂μ = ∫ ω, (W₀ v ω - W₀ u ω) ^ 2 ∂μ := by
    let D := W₀ v - W₀ u; have hD_lp : MemLp D 2 μ := (hlp v).sub (hlp u)
    have hD_ce : μ[D | ℱ u] =ᵐ[μ] 0 := by
      filter_upwards [MeasureTheory.condExp_sub (m := ℱ u) (hW₀.integrable v) (hW₀.integrable u),
        hW₀.condExp_ae_eq huv] with ω h1 h2
      rw [condExp_of_stronglyMeasurable (ℱ.le u) (hW₀.stronglyAdapted u) (hW₀.integrable u)] at h1
      dsimp [D] at h1 ⊢; linarith
    have hcross_ce : μ[W₀ u * D | ℱ u] =ᵐ[μ] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u) (hW₀.stronglyAdapted u)
        ((hlp u).integrable_mul hD_lp) ((hW₀.integrable v).sub (hW₀.integrable u)), hD_ce]
        with ω hp hz; rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
    have hcross0 : ∫ ω, W₀ u ω * D ω ∂μ = 0 := by
      change ∫ ω, (W₀ u * D) ω ∂μ = 0; rw [← integral_condExp (ℱ.le u), integral_congr_ae hcross_ce]
      simp
    have h1i : Integrable (fun ω ↦ (W₀ u ω) ^ 2) μ := (hlp u).integrable_sq
    have h2i : Integrable (fun ω ↦ 2 * (W₀ u ω * D ω)) μ :=
      ((hlp u).integrable_mul hD_lp).const_mul 2
    have h12 : ∫ ω, ((W₀ u ω) ^ 2 + 2 * (W₀ u ω * D ω)) ∂μ =
        ∫ ω, (W₀ u ω) ^ 2 ∂μ + ∫ ω, 2 * (W₀ u ω * D ω) ∂μ := integral_add h1i h2i
    have h123 : ∫ ω, (((W₀ u ω) ^ 2 + 2 * (W₀ u ω * D ω)) + (D ω) ^ 2) ∂μ =
        ∫ ω, ((W₀ u ω) ^ 2 + 2 * (W₀ u ω * D ω)) ∂μ + ∫ ω, (D ω) ^ 2 ∂μ :=
      integral_add (h1i.add h2i) hD_lp.integrable_sq
    have hv_eq : ∫ ω, (W₀ v ω) ^ 2 ∂μ = ∫ ω, (W₀ u ω) ^ 2 ∂μ + ∫ ω, (D ω) ^ 2 ∂μ := by
      rw [show (fun ω ↦ (W₀ v ω) ^ 2) = fun ω ↦ ((W₀ u ω) ^ 2 + 2 * (W₀ u ω * D ω)) + (D ω) ^ 2
          from funext fun _ ↦ by dsimp [D]; ring,
        h123, h12, integral_const_mul, hcross0, mul_zero, add_zero]
    rw [hv_eq, add_sub_cancel_left]; rfl
  let g (k j : ℕ) : ℝ≥0 := (min j (2 ^ k) : ℕ) * t / (2 : ℝ≥0) ^ k
  have hg_mono (k : ℕ) : Monotone (g k) := fun _ _ hij ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ hij)) zero_le) (by positivity)
  have hg_mem (k j : ℕ) : g k j ∈ Icc 0 t := by
    refine ⟨zero_le, ?_⟩; dsimp [g]; rw [div_le_iff₀ (by positivity)]
    simpa [mul_comm] using mul_le_mul_right
      (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) t
  have htel (k : ℕ) : ∫ ω, (W₀ t ω) ^ 2 ∂μ =
      ∫ ω, (∑ j ∈ Finset.range (2 ^ k), (W₀ (g k (j + 1)) ω - W₀ (g k j) ω) ^ 2) ∂μ := by
    rw [integral_finsetSum (Finset.range (2 ^ k)) fun j _ ↦
      show Integrable (fun ω ↦ (W₀ (g k (j + 1)) ω - W₀ (g k j) ω) ^ 2) μ from
        ((hlp _).sub (hlp _)).integrable_sq]
    simp_rw [← fun j ↦ hstep_orth (hg_mono k (Nat.le_succ j))]
    rw [Finset.sum_range_sub (fun j ↦ ∫ ω, (W₀ (g k j) ω) ^ 2 ∂μ),
      show g k (2 ^ k) = t by dsimp [g]; rw [min_self, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ (by positivity)],
      show g k 0 = 0 by simp [g],
      show (∫ ω, (W₀ 0 ω) ^ 2 ∂μ) = 0 from
        integral_eq_zero_of_ae (.of_forall fun ω ↦ by simp [hW₀_zero ω]), sub_zero]
  let Δ (k j : ℕ) (ω : Ω) : ℝ := |W₀ (g k (j + 1)) ω - W₀ (g k j) ω|
  let osc (k : ℕ) : Ω → ℝ := partialSups (Δ k) (2 ^ k - 1)
  have hosc_eval (k : ℕ) (ω : Ω) : osc k ω = partialSups (fun j ↦ Δ k j ω) (2 ^ k - 1) :=
    Pi.partialSups_apply (Δ k) (2 ^ k - 1) ω
  have hΔ_sm (k j : ℕ) : StronglyMeasurable (Δ k j) := by
    have h1 : StronglyMeasurable (W₀ (g k (j + 1))) :=
      (hW₀.stronglyAdapted (g k (j + 1))).mono (ℱ.le _)
    have h2 : StronglyMeasurable (W₀ (g k j)) :=
      (hW₀.stronglyAdapted (g k j)).mono (ℱ.le _)
    exact h1.sub h2 |>.norm
  have hosc_sm (k : ℕ) : StronglyMeasurable (osc k) := by
    have hps : ∀ m, StronglyMeasurable (partialSups (Δ k) m) := fun m ↦ by
      induction m with
      | zero => rw [partialSups_zero]; exact hΔ_sm k 0
      | succ m ih => rw [← Order.succ_eq_add_one, partialSups_succ]; exact ih.sup (hΔ_sm k (m + 1))
    exact hps (2 ^ k - 1)
  have hosc_nn (k : ℕ) (ω : Ω) : 0 ≤ osc k ω := by
    rw [hosc_eval]; exact (abs_nonneg _).trans (le_partialSups (fun j ↦ Δ k j ω) _)
  have hosc_bd (k : ℕ) (ω : Ω) : osc k ω ≤ 2 * R := by
    rw [hosc_eval, partialSups_apply]
    exact Finset.sup'_le _ _ fun j _ ↦ (abs_sub _ _).trans
      (by linarith [hbound (g k (j + 1)) ω, hbound (g k j) ω])
  have hsum_abs_le (k : ℕ) (ω : Ω) : ∑ j ∈ Finset.range (2 ^ k), Δ k j ω ≤ R := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eVariationOn.sum_le (f := fun s ↦ W₀ s ω) (s := Icc 0 t) (n := 2 ^ k)
        (hg_mono k) (hg_mem k)).trans (hvar t ω))
    rw [ENNReal.toReal_ofReal hR, ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at hreal
    exact (Finset.sum_le_sum fun j _ ↦ by
      rw [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]).trans hreal
  have hsq_le (k : ℕ) : ∫ ω, (W₀ t ω) ^ 2 ∂μ ≤ R * ∫ ω, osc k ω ∂μ := by
    rw [htel k, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ((Integrable.of_bound (hosc_sm k).aestronglyMeasurable (2 * R) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hosc_nn k ω)]; exact hosc_bd k ω)).const_mul R)
      (.of_forall fun ω ↦ ?_)
    dsimp only
    refine ((Finset.sum_le_sum fun j hj ↦ ?_).trans (Finset.mul_sum _ _ _).symm.le).trans
      (mul_comm (osc k ω) _ ▸ mul_le_mul_of_nonneg_right (hsum_abs_le k ω) (hosc_nn k ω))
    rw [← sq_abs, sq, hosc_eval]
    exact mul_le_mul_of_nonneg_right
      (le_partialSups_of_le (fun i ↦ Δ k i ω) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
      (abs_nonneg _)
  have hosc_lim (ω : Ω) : Tendsto (fun k ↦ osc k ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hW₀_cont ω).continuousOn)
      (ε / 2) (half_pos hε)
    have hmesh : Tendsto (fun k : ℕ ↦ (t : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (t : ℝ)
    filter_upwards [hmesh.eventually (Iio_mem_nhds hδ)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hosc_nn k ω), hosc_eval, partialSups_apply]
    refine (Finset.sup'_le _ _ fun j hj ↦ ?_).trans_lt (half_lt_self hε)
    have hj_lt : j < 2 ^ k := Nat.lt_of_le_of_lt (Finset.mem_Iic.mp hj)
      (Nat.sub_lt (by positivity) zero_lt_one)
    have hstep : dist (g k (j + 1)) (g k j) ≤ δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (NNReal.coe_le_coe.mpr (hg_mono k (Nat.le_succ j))))]
      have hdiff : (g k (j + 1) : ℝ) - g k j = (t : ℝ) * (1 / 2 : ℝ) ^ k := by
        dsimp [g]; rw [min_eq_left (Nat.succ_le_of_lt hj_lt), min_eq_left hj_lt.le]
        push_cast; rw [one_div_pow]; ring
      exact hdiff.trans_le (le_of_lt hk)
    simpa [Δ, Real.dist_eq] using huc _ (hg_mem k (j + 1)) _ (hg_mem k j) hstep
  have hint_osc_zero : Tendsto (fun k ↦ ∫ ω, osc k ω ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R)
      (fun k ↦ (hosc_sm k).aestronglyMeasurable) (integrable_const (2 * R))
      (fun k ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hosc_nn k ω)]; exact hosc_bd k ω)
      (.of_forall hosc_lim)
  have hsq_eq_zero : ∫ ω, (W₀ t ω) ^ 2 ∂μ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using hint_osc_zero.const_mul R) (.of_forall hsq_le))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hlp t).integrable_sq).mp hsq_eq_zero).mono fun _ h0 ↦ sq_eq_zero_iff.mp h0

private lemma ae_eq_zero_of_martingale_of_locallyBoundedVariationOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ μ) (hN_zero : ∀ ω, N 0 ω = 0)
    (hN_cont : ∀ ω, Continuous (fun t ↦ N t ω))
    (hN_bv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ N t ω) univ) (t : ℝ≥0) :
    N t =ᵐ[μ] 0 := by
  let V : ℝ≥0 → Ω → ℝ := fun u ω ↦ _root_.variationOnFromTo (fun s ↦ N s ω) univ 0 u
  have hV_pred : IsStronglyPredictable ℱ V :=
    hN.stronglyAdapted.isStronglyPredictable_variationOnFromTo hN_cont hN_bv
  have hV_cont (ω : Ω) : Continuous (fun u ↦ V u ω) := by
    refine continuous_iff_continuousAt.mpr fun u ↦ ?_
    let T := u + 1
    have hnb : Icc 0 T ∈ 𝓝 u :=
      Filter.mem_of_superset (Iio_mem_nhds (lt_add_one u)) fun s hs ↦ ⟨zero_le, hs.le⟩
    have hb : BoundedVariationOn (fun s ↦ N s ω) (Icc 0 T) := by
      simpa only [univ_inter] using hN_bv ω 0 T (mem_univ _) (mem_univ _)
    refine (((hb.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr zero_le)
      (⟨zero_le, (lt_add_one u).le⟩ : u ∈ Icc 0 T)).mpr
        (hN_cont ω).continuousAt.continuousWithinAt).continuousAt hnb).congr_of_eventuallyEq ?_
    filter_upwards [hnb] with s hs; dsimp only [V]
    rw [_root_.variationOnFromTo.eq_of_le _ _ zero_le,
      _root_.variationOnFromTo.eq_of_le _ _ zero_le, univ_inter,
      inter_eq_right.mpr (Icc_subset_Icc le_rfl hs.2)]
  let σ (R : ℕ) : Ω → WithTop ℝ≥0 :=
    fun ω ↦ Function.hittingAfter (V · ω) (Ici ((R : ℝ) + 1)) 0
  have hσ (R : ℕ) : IsStoppingTime ℱ (σ R) :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed hV_pred.stronglyAdapted.adapted
      hV_cont isClosed_Ici 0
  have hσ_top (ω : Ω) : Tendsto (fun R ↦ σ R ω) atTop (𝓝 ⊤) := by
    simp_rw [show ∀ R, σ R ω = Function.hittingAfter (V · ω) (Iio ((R : ℝ) + 1))ᶜ 0 from
      fun _ ↦ by simp [σ, compl_Iio]]
    exact (hV_cont ω).tendsto_hittingAfter_compl (fun _ ↦ isOpen_Iio)
      (fun _ _ hij ↦ Iio_subset_Iio (by exact_mod_cast Nat.succ_le_succ hij))
      fun u ↦ let ⟨R, hR⟩ := exists_nat_gt (V u ω); ⟨R, mem_Iio.mpr (by linarith)⟩
  have hV_le_hit {R : ℕ} {u : ℝ≥0} {ω : Ω} (hu : (u : WithTop ℝ≥0) ≤ σ R ω) :
      V u ω ≤ (R : ℝ) + 1 :=
    (hV_cont ω).le_of_le_hittingAfter_Ici zero_le
      (by dsimp [V]; rw [_root_.variationOnFromTo.self]; positivity) hu
  have hstop_zero (R : ℕ) : stoppedProcess N (σ R) t =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_martingale_of_eVariationOn_le
      (hN.stoppedProcess_of_continuous hN_cont (hσ R))
      (fun ω ↦ by rw [stoppedProcess_eq_of_le bot_le]; exact hN_zero ω)
      (fun ω ↦ continuous_stoppedProcess (hN_cont ω) (σ R))
      (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1) (fun u ω ↦ ?_) t
    have hev_eq (w : ℝ≥0) : eVariationOn (fun s ↦ N s ω) (Icc 0 w) = ENNReal.ofReal (V w ω) := by
      have hbw : BoundedVariationOn (fun s ↦ N s ω) (Icc 0 w) := by
        simpa only [univ_inter] using hN_bv ω 0 w (mem_univ _) (mem_univ _)
      dsimp only [V]
      rw [_root_.variationOnFromTo.eq_of_le _ _ zero_le, univ_inter, ENNReal.ofReal_toReal hbw]
    by_cases hu : (u : WithTop ℝ≥0) ≤ σ R ω
    · rw [eVariationOn.congr (g := fun s ↦ N s ω) fun s (hs : s ∈ Icc 0 u) ↦
        stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs.2).trans hu), hev_eq u]
      exact ENNReal.ofReal_le_ofReal (hV_le_hit hu)
    · have hlt := lt_of_not_ge hu
      obtain ⟨v, hv_eq, _, _⟩ :=
        isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous (hV_cont ω).isRightContinuous
          hlt.ne_top
      have hv_eq' : σ R ω = v := hv_eq
      have hv_lt : v < u := WithTop.coe_lt_coe.mp (hv_eq' ▸ hlt)
      have heq_min : EqOn (fun s ↦ stoppedProcess N (σ R) s ω)
          (fun s ↦ N (min s v) ω) (Icc 0 u) := fun s _ ↦ by
        dsimp only; rcases le_total s v with hsv | hvs
        · simp [min_eq_left hsv, stoppedProcess_eq_of_le (hv_eq' ▸ WithTop.coe_le_coe.mpr hsv)]
        · rw [min_eq_right hvs, stoppedProcess_eq_of_ge (hv_eq' ▸ WithTop.coe_le_coe.mpr hvs),
            hv_eq']; rfl
      have himg : (fun s : ℝ≥0 ↦ min s v) '' Icc 0 u = Icc 0 v := by
        ext r; simp only [mem_image, Set.mem_Icc]
        exact ⟨by rintro ⟨s, _, rfl⟩; exact ⟨zero_le, min_le_right _ _⟩,
          fun ⟨_, hrv⟩ ↦ ⟨r, ⟨zero_le, hrv.trans hv_lt.le⟩, min_eq_left hrv⟩⟩
      rw [eVariationOn.congr heq_min,
        show (fun s ↦ N (min s v) ω) = (fun s ↦ N s ω) ∘ (fun s ↦ min s v) from rfl,
        eVariationOn.comp_eq_of_monotoneOn _ _ (fun _ _ _ _ hle ↦ min_le_min_right v hle),
        himg, hev_eq v]
      exact ENNReal.ofReal_le_ofReal (hV_le_hit hv_eq'.symm.le)
  filter_upwards [ae_all_iff.mpr hstop_zero] with ω hω
  obtain ⟨R, hR⟩ := ((hσ_top ω).eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  simpa only [stoppedProcess_eq_of_le hR.le] using hω R

private lemma clean_nullAugment_local_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [SigmaFiniteFiltration P ℱ] {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    {E : Set Ω} (hE_ae : ∀ᵐ ω ∂P, ω ∈ E) :
    ∃ M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      StronglyAdapted (ℱ.nullAugment P) M₁ ∧
      (∀ ω, Continuous (fun t ↦ M₁ t ω)) ∧
      Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
        (ℱ.nullAugment P) M₁ P.completion ∧
      (∀ ω : NullMeasurableSpace Ω P, (ω : Ω) ∈ E ∧ Continuous (fun t ↦ M t (ω : Ω)) ∧
          Tendsto (fun n ↦ hM.localSeq n (ω : Ω)) atTop (𝓝 ⊤) →
            ∀ t, M₁ t ω = M t (ω : Ω)) ∧
      (∀ ω : NullMeasurableSpace Ω P, ¬ ((ω : Ω) ∈ E ∧ Continuous (fun t ↦ M t (ω : Ω)) ∧
          Tendsto (fun n ↦ hM.localSeq n (ω : Ω)) atTop (𝓝 ⊤)) → ∀ t, M₁ t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, M₁ t ω = M t ω) := by
  have hM' := hM.martingale_nullAugment
  let τ := hM.localSeq
  let Z (n : ℕ) := stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator (M s)) (τ n)
  let G : Set Ω := {ω | ω ∈ E ∧ Continuous (fun t ↦ M t ω) ∧ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)}
  let G' : Set (NullMeasurableSpace Ω P) := G
  have hGc_ae : ∀ᵐ ω ∂P, ω ∈ G :=
    hE_ae.and (hM_cont.and hM.isLocalizingSequence_localSeq.tendsto_top)
  have hG_meas (t : ℝ≥0) : MeasurableSet[ℱ.nullAugment P t] G' :=
    compl_compl G' ▸ (ℱ.measurableSet_nullAugment_of_null P t (mem_ae_iff.mp hGc_ae)).compl
  have hZ_eval (n : ℕ) (t : ℝ≥0) (x : Ω) (hn : (t : WithTop ℝ≥0) < τ n x) : Z n t x = M t x := by
    dsimp only [Z]
    rw [stoppedProcess_eq_of_le hn.le,
      indicator_of_mem (lt_of_le_of_lt bot_le hn : x ∈ {y | (⊥ : WithTop ℝ≥0) < τ n y})]
  let M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ G'.indicator (fun ω' ↦ M t ω') ω
  have hM₁_lim (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) :
      M₁ t ω = limUnder atTop (fun n ↦ G'.indicator (fun ω' ↦ Z n t ω') ω) := by
    by_cases hω : ω ∈ G'
    · dsimp only [M₁]; rw [indicator_of_mem hω]
      refine ((tendsto_const_nhds (x := M t (ω : Ω))).congr' ?_).limUnder_eq.symm
      filter_upwards [hω.2.2.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n hn
      rw [indicator_of_mem hω]; exact (hZ_eval n t (ω : Ω) hn).symm
    · dsimp only [M₁]; rw [indicator_of_notMem hω]
      simp_rw [indicator_of_notMem hω]; exact tendsto_const_nhds.limUnder_eq.symm
  have hM₁_sa : StronglyAdapted (ℱ.nullAugment P) M₁ := fun t ↦ by
    rw [funext (hM₁_lim t)]
    have hsm_lim : ∀ {m : MeasurableSpace (NullMeasurableSpace Ω P)}
        {g : ℕ → NullMeasurableSpace Ω P → ℝ},
        (∀ n, StronglyMeasurable[m] (g n)) →
          StronglyMeasurable[m] (fun a ↦ limUnder atTop (fun n ↦ g n a)) :=
      fun hg ↦ StronglyMeasurable.limUnder hg
    exact hsm_lim fun n ↦
      (((hM.stoppedProcess_localSeq n).stronglyAdapted t).mono
        (ℱ.le_nullAugment P t)).indicator (hG_meas t)
  have hM₁_cont (ω : NullMeasurableSpace Ω P) : Continuous (fun t ↦ M₁ t ω) := by
    by_cases hω : ω ∈ G'
    · exact hω.2.1.congr fun t ↦ (indicator_of_mem hω _).symm
    · exact continuous_const.congr fun t ↦ (indicator_of_notMem hω _).symm
  have hM₁_prog := (hM₁_sa.isStronglyPredictable_of_continuous hM₁_cont).isStronglyProgressive
  have hindist' : (fun t (ω : NullMeasurableSpace Ω P) ↦ M t ω) ≡ᵐ[P.completion] M₁ := by
    change ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t (ω : Ω) = M₁ t ω
    exact hGc_ae.mono fun ω hω t ↦ (indicator_of_mem hω _).symm
  exact ⟨M₁, hM₁_sa, hM₁_cont, hM₁_prog.locally_martingale_of_indist hM' hindist',
    fun ω hω t ↦ indicator_of_mem hω _,
    fun ω hω t ↦ indicator_of_notMem hω _,
    hGc_ae.mono fun ω hω t ↦ indicator_of_mem hω _⟩

private lemma continuous_indicator_stoppedProcess {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hX : Continuous (fun t ↦ X t ω)) :
    Continuous (fun t ↦ stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (X s))
      τ t ω) := by
  have heq (t : ℝ≥0) : stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (X s))
      τ t ω = {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (stoppedProcess X τ t) ω :=
    congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}) (u := X) (τ := τ)) t ω
  simp_rw [heq]
  by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}
  · exact (continuous_stoppedProcess hX τ).congr fun t ↦ (indicator_of_mem hp _).symm
  · exact continuous_const.congr fun t ↦ (indicator_of_notMem hp _).symm

/-- **Continuous bounded-variation local martingales vanish**:
on any finite measure space, every native `(ℱ, P)`-local
martingale `M` with `M 0 =ᵐ[P] 0` and `P`-almost surely continuous sample paths of locally bounded
variation is `P`-indistinguishable from `0`. -/
theorem indist_zero_of_locally_martingale_of_locallyBoundedVariationOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hM0 : M 0 =ᵐ[P] 0)
    (hM_path : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ M t ω) ∧ LocallyBoundedVariationOn (fun t ↦ M t ω) univ) :
    M ≡ᵐ[P] 0 := by
  have hfin_comp : @IsFiniteMeasure (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans_lt (measure_lt_top P univ)⟩
  let E : Set Ω := {ω | M 0 ω = 0 ∧ LocallyBoundedVariationOn (fun t ↦ M t ω) univ}
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [hM0, hM_path] with ω h0 hp; exact ⟨h0, hp.2⟩
  obtain ⟨M₁, _, hM₁_cont, hM₁_loc, hM₁_in, hM₁_out, hM₁_ae⟩ :=
    clean_nullAugment_local_martingale hM (hM_path.mono fun _ h ↦ h.1) hE_ae
  have hM₁_zero (ω : NullMeasurableSpace Ω P) : M₁ 0 ω = 0 := by
    by_cases hω : (ω : Ω) ∈ E ∧ Continuous (fun t ↦ M t (ω : Ω)) ∧
        Tendsto (fun n ↦ hM.localSeq n (ω : Ω)) atTop (𝓝 ⊤)
    · exact (hM₁_in ω hω 0).trans hω.1.1
    · exact hM₁_out ω hω 0
  have hM₁_bv (ω : NullMeasurableSpace Ω P) : LocallyBoundedVariationOn (fun t ↦ M₁ t ω) univ := by
    by_cases hω : (ω : Ω) ∈ E ∧ Continuous (fun t ↦ M t (ω : Ω)) ∧
        Tendsto (fun n ↦ hM.localSeq n (ω : Ω)) atTop (𝓝 ⊤)
    · exact fun a b ha hb ↦ (hω.1.2 a b ha hb).congr fun s _ ↦ (hM₁_in ω hω s).symm
    · intro a b _ _; simp [hM₁_out ω hω, BoundedVariationOn, eVariationOn]
  obtain ⟨(σ : ℕ → NullMeasurableSpace Ω P → WithTop ℝ≥0), hσ_loc, hσ_mart⟩ := hM₁_loc
  let Zn (n : ℕ) : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := stoppedProcess
    (fun s ↦ {ω : NullMeasurableSpace Ω P | (⊥ : WithTop ℝ≥0) < σ n ω}.indicator (M₁ s)) (σ n)
  have hZn_eval (n : ℕ) (t : ℝ≥0) (x : NullMeasurableSpace Ω P) (hn : (t : WithTop ℝ≥0) < σ n x) :
      Zn n t x = M₁ t x := by
    dsimp only [Zn]
    rw [stoppedProcess_eq_of_le hn.le,
      indicator_of_mem (lt_of_le_of_lt bot_le hn :
        x ∈ {y : NullMeasurableSpace Ω P | (⊥ : WithTop ℝ≥0) < σ n y})]
  have hZ_zero (n : ℕ) (t : ℝ≥0) : Zn n t =ᵐ[P.completion] 0 :=
    @ae_eq_zero_of_martingale_of_locallyBoundedVariationOn (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) (Zn n)
      (hσ_mart n)
      (fun ω ↦ by
        dsimp only [Zn]; rw [stoppedProcess_eq_of_le bot_le]
        exact indicator_apply_eq_zero.mpr fun _ ↦ hM₁_zero ω)
      (fun ω ↦ continuous_indicator_stoppedProcess (hM₁_cont ω))
      (fun ω ↦ by
        have heq (s : ℝ≥0) : Zn n s ω =
            {ω' : NullMeasurableSpace Ω P | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator
              (stoppedProcess M₁ (σ n) s) ω :=
          congrFun₂ (stoppedProcess_indicator_comm'
            (s := {ω' : NullMeasurableSpace Ω P | (⊥ : WithTop ℝ≥0) < σ n ω'})
            (u := M₁) (τ := σ n)) s ω
        simp_rw [heq]
        by_cases hp : ω ∈ {ω' : NullMeasurableSpace Ω P | (⊥ : WithTop ℝ≥0) < σ n ω'}
        · simp only [indicator_of_mem hp]
          exact locallyBoundedVariationOn_stopped_path (hM₁_bv ω) _
        · intro a b _ _
          have hz (s : ℝ≥0) :
              {ω' : NullMeasurableSpace Ω P | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator
                (stoppedProcess M₁ (σ n) s) ω = 0 := indicator_of_notMem hp _
          simp_rw [hz]; simp [BoundedVariationOn, eVariationOn])
      t
  have htop : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n (ω : NullMeasurableSpace Ω P)) atTop (𝓝 ⊤) :=
    hσ_loc.tendsto_top
  refine (indist_iff_forall_ae_eq (hM_path.mono fun _ h ↦ h.1)
    (.of_forall fun _ ↦ continuous_const)).mpr fun t ↦ ?_
  have hZ_P (n : ℕ) : ∀ᵐ ω ∂P, Zn n t (ω : NullMeasurableSpace Ω P) = 0 := hZ_zero n t
  filter_upwards [hM₁_ae, htop, ae_all_iff.mpr hZ_P] with ω h1 hω hz
  obtain ⟨n, hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  change M t ω = 0
  exact (h1 t).symm.trans ((hZn_eval n t (ω : NullMeasurableSpace Ω P) hn).symm.trans (hz n))

private lemma locally_martingale_sub_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ}
    (hM_sa : StronglyAdapted ℱ M) (hN_sa : StronglyAdapted ℱ N)
    (hM_cont : ∀ ω, Continuous (fun t ↦ M t ω)) (hN_cont : ∀ ω, Continuous (fun t ↦ N t ω))
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ μ) ℱ M μ)
    (hN_loc : Locally (fun Y ↦ Martingale Y ℱ μ) ℱ N μ) :
    Locally (fun Y ↦ Martingale Y ℱ μ) ℱ (M - N) μ := by
  let σ := hM_loc.localSeq ⊓ hN_loc.localSeq
  have hσ_loc : IsLocalizingSequence ℱ σ μ :=
    hM_loc.isLocalizingSequence_localSeq.min hN_loc.isLocalizingSequence_localSeq
  have hstop_mart {U : ℝ≥0 → Ω → ℝ} (hU_cont : ∀ ω, Continuous (fun t ↦ U t ω))
      (hU_loc : Locally (fun Y ↦ Martingale Y ℱ μ) ℱ U μ)
      {η : Ω → WithTop ℝ≥0} (hη : IsStoppingTime ℱ η) (n : ℕ) :
      Martingale (stoppedProcess (stoppedProcess
        (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < hU_loc.localSeq n ω}.indicator (U s))
        (hU_loc.localSeq n)) η) ℱ μ :=
    (hU_loc.stoppedProcess_localSeq n).stoppedProcess_of_continuous
      (fun ω ↦ continuous_indicator_stoppedProcess (hU_cont ω)) hη
  refine ((hM_sa.sub hN_sa).isStronglyPredictable_of_continuous
    (fun ω ↦ (hM_cont ω).sub (hN_cont ω))
    ).isStronglyProgressive.locally_martingale_of_ae_stopped_eq hσ_loc
    (Z := fun n t ω ↦ {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator
      (fun ω' ↦ stoppedProcess (stoppedProcess
          (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < hM_loc.localSeq n ω}.indicator (M s))
          (hM_loc.localSeq n)) (hN_loc.localSeq n) t ω' -
        stoppedProcess (stoppedProcess
          (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < hN_loc.localSeq n ω}.indicator (N s))
          (hN_loc.localSeq n)) (hM_loc.localSeq n) t ω') ω)
    (fun n ↦ ((hstop_mart hM_cont hM_loc (hN_loc.isLocalizingSequence_localSeq.isStoppingTime n) n
      ).sub (hstop_mart hN_cont hN_loc (hM_loc.isLocalizingSequence_localSeq.isStoppingTime n) n)
      ).indicator (fun t ↦ ℱ.mono bot_le _ ((hσ_loc.isStoppingTime n).measurableSet_gt ⊥)))
    (fun n t ↦ .of_forall fun ω ↦ ?_)
  change {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator _ ω =
    {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator (stoppedProcess (M - N) (σ n) t) ω
  by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}
  · have hp' : (⊥ : WithTop ℝ≥0) < σ n ω := hp
    have hpM : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < hM_loc.localSeq n ω'} := hp'.trans_le inf_le_left
    have hpN : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < hN_loc.localSeq n ω'} := hp'.trans_le inf_le_right
    rw [indicator_of_mem hp, indicator_of_mem hp, stoppedProcess_stoppedProcess,
      stoppedProcess_stoppedProcess, inf_comm (hN_loc.localSeq n)]
    have h1 := congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < hM_loc.localSeq n ω'}) (u := M) (τ := σ n)) t ω
    have h2 := congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < hN_loc.localSeq n ω'}) (u := N) (τ := σ n)) t ω
    change stoppedProcess _ (σ n) t ω - stoppedProcess _ (σ n) t ω = _
    rw [h1, h2, indicator_of_mem hpM, indicator_of_mem hpN]; rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

/-- **Uniqueness of canonical continuous semimartingale decompositions**:
if `M, N` are `P`-a.s. continuous `(ℱ, P)`-local
martingales and `A, B` have `A 0 =ᵐ[P] 0`, `B 0 =ᵐ[P] 0`, and `P`-a.s. continuous sample paths of
locally bounded variation such that `M + A ≡ᵐ[P] N + B`, then `A ≡ᵐ[P] B` and
`(fun t ω ↦ M t ω - M 0 ω) ≡ᵐ[P] (fun t ω ↦ N t ω - N 0 ω)`. -/
theorem indist_of_locally_martingale_add_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M N A B : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hN : Locally (fun Y ↦ Martingale Y ℱ P) ℱ N P)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hN_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ N t ω))
    (hA0 : A 0 =ᵐ[P] 0) (hB0 : B 0 =ᵐ[P] 0)
    (hA_path : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) univ)
    (hB_path : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ B t ω) ∧ LocallyBoundedVariationOn (fun t ↦ B t ω) univ)
    (heq : M + A ≡ᵐ[P] N + B) :
    (A ≡ᵐ[P] B) ∧
      ((fun t ω ↦ M t ω - M 0 ω) ≡ᵐ[P] (fun t ω ↦ N t ω - N 0 ω)) := by
  have hfin_comp : @IsFiniteMeasure (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans_lt (measure_lt_top P univ)⟩
  have hMN0 : M 0 =ᵐ[P] N 0 := by
    filter_upwards [heq.ae_eq_eval 0, hA0, hB0] with ω h0 ha0 hb0
    dsimp only [Pi.add_apply, Pi.zero_apply] at h0 ha0 hb0; linarith
  obtain ⟨M₁, hM₁_sa, hM₁_cont, hM₁_loc, _, _, hM₁_ae⟩ :=
    clean_nullAugment_local_martingale hM.martingale_sub_initialValue
      (hM_cont.mono fun _ hc ↦ hc.sub continuous_const) (.of_forall fun _ ↦ mem_univ _)
  obtain ⟨N₁, hN₁_sa, hN₁_cont, hN₁_loc, _, _, hN₁_ae⟩ :=
    clean_nullAugment_local_martingale hN.martingale_sub_initialValue
      (hN_cont.mono fun _ hc ↦ hc.sub continuous_const) (.of_forall fun _ ↦ mem_univ _)
  have hdiff_loc := @locally_martingale_sub_of_continuous (NullMeasurableSpace Ω P)
    (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) M₁ N₁
    hM₁_sa hN₁_sa hM₁_cont hN₁_cont hM₁_loc hN₁_loc
  have hMN_eq_BA : ∀ᵐ ω ∂P, ∀ t, M₁ t ω - N₁ t ω = B t ω - A t ω := by
    filter_upwards [heq, hMN0, hM₁_ae, hN₁_ae] with ω hsum (h0 : M 0 ω = N 0 ω) hm1 hn1 t
    have hs : M t ω + A t ω = N t ω + B t ω := hsum t
    have hm1' : M₁ t ω = M t (ω : Ω) - M 0 (ω : Ω) := hm1 t
    have hn1' : N₁ t ω = N t (ω : Ω) - N 0 (ω : Ω) := hn1 t
    linarith
  have h0_comp : (M₁ - N₁) 0 =ᵐ[P.completion] 0 := by
    change ∀ᵐ ω ∂P, (M₁ - N₁) 0 ω = 0
    filter_upwards [hMN_eq_BA, hA0, hB0] with ω hba (ha0 : A 0 ω = 0) (hb0 : B 0 ω = 0)
    dsimp only [Pi.sub_apply]; linarith [hba 0]
  have hpath_comp : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Continuous (fun t ↦ (M₁ - N₁) t ω) ∧
        LocallyBoundedVariationOn (fun t ↦ (M₁ - N₁) t ω) univ := by
    change ∀ᵐ ω ∂P, Continuous (fun t ↦ (M₁ - N₁) t ω) ∧
        LocallyBoundedVariationOn (fun t ↦ (M₁ - N₁) t ω) univ
    filter_upwards [hMN_eq_BA, hA_path, hB_path] with ω hba ha hb
    refine ⟨(hM₁_cont ω).sub (hN₁_cont ω), fun u v hu hv ↦ ?_⟩
    exact ((hb.2 u v hu hv).sub (ha.2 u v hu hv)).congr fun s _ ↦ by
      dsimp only [Pi.sub_apply]; linarith [hba s]
  have hdiff_zero := @indist_zero_of_locally_martingale_of_locallyBoundedVariationOn
    (NullMeasurableSpace Ω P) (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp
    (ℱ.nullAugment P) (M₁ - N₁) hdiff_loc h0_comp hpath_comp
  have hdiff_P : ∀ᵐ ω ∂P, ∀ t, M₁ t ω - N₁ t ω = 0 :=
    (hdiff_zero : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M₁ t ω - N₁ t ω = 0)
  refine ⟨?_, ?_⟩
  · filter_upwards [hMN_eq_BA, hdiff_P] with ω hba hd t
    linarith [hba t, hd t]
  · filter_upwards [hM₁_ae, hN₁_ae, hdiff_P] with ω hm1 hn1 hd t
    have hm1' : M₁ t ω = M t (ω : Ω) - M 0 (ω : Ω) := hm1 t
    have hn1' : N₁ t ω = N t (ω : Ω) - N 0 (ω : Ω) := hn1 t
    linarith [hd t]

/-- **Uniqueness of predictable quadratic variation** up to `P`-indistinguishability on any finite
measure space. -/
theorem IsPredictableQuadVar.indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M A₁ A₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsPredictableQuadVar ℱ P M A₁) (h₂ : IsPredictableQuadVar ℱ P M A₂) :
    A₁ ≡ᵐ[P] A₂ := by
  have hmart : Martingale (A₂ - A₁) ℱ P :=
    (h₁.martingale_sq_sub.sub h₂.martingale_sq_sub).congr
      (fun t ↦ (h₂.stronglyAdapted t).sub (h₁.stronglyAdapted t))
      fun _ ↦ .of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring
  have hz : (A₂ - A₁) 0 =ᵐ[P] 0 := by
    filter_upwards [h₁.zero_ae_eq, h₂.zero_ae_eq] with _ h10 h20
    dsimp only [Pi.sub_apply, Pi.zero_apply] at h10 h20 ⊢; linarith
  have hpath : ∀ᵐ ω ∂P, Continuous (fun t ↦ (A₂ - A₁) t ω) ∧
      LocallyBoundedVariationOn (fun t ↦ (A₂ - A₁) t ω) univ := by
    filter_upwards [h₁.ae_continuous_and_monotone, h₂.ae_continuous_and_monotone]
      with ω ⟨hc₁, hm₁⟩ ⟨hc₂, hm₂⟩
    refine ⟨hc₂.sub hc₁, fun a b _ _ ↦ ?_⟩
    have hbv {f : ℝ≥0 → ℝ} (hf : Monotone f) : BoundedVariationOn f (univ ∩ Icc a b) := by
      rw [univ_inter]
      exact (hf.monotoneOn _).boundedVariationOn (C := max |f a| |f b|) fun x hx ↦ abs_le.mpr
        ⟨by linarith [hf hx.1, neg_abs_le (f a), le_max_left |f a| |f b|],
         by linarith [hf hx.2, le_abs_self (f b), le_max_right |f a| |f b|]⟩
    exact (hbv hm₂).sub (hbv hm₁)
  exact (indist_zero_of_locally_martingale_of_locallyBoundedVariationOn
    (Locally.of_prop hmart) hz hpath).mono fun _ hω t ↦ by
      have ht := hω t; dsimp only [Pi.sub_apply, Pi.zero_apply] at ht; linarith

end BoundedVariationLocalMartingale

/-! ### Domain-authentic positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- **Positive witness on Wiener space**: there exists a nontrivial probability space `(Ω, mΩ, P)`,
filtration `ℱ`, and non-constant martingale `M` with bracket `A` satisfying
`IsPredictableQuadVar ℱ P M A` and `∫ ω, M 1 ω ^ 2 ∂P = 1`. -/
theorem exists_nontrivial_isPredictableQuadVar :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Martingale M ℱ P ∧ M 0 =ᵐ[P] 0 ∧ ∫ ω, M 1 ω ^ 2 ∂P = 1 ∧
      IsPredictableQuadVar ℱ P M A := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have h1 : BrownianIntegrable ℱ stdWienerInfinitePi 1 :=
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, hW.itoIntegral 1, itoQuadVar 1, hnt, hW.martingale_itoIntegral hc h1,
    hW.itoIntegral_zero_ae_eq hc h1, ?_, hW.isPredictableQuadVar_itoIntegral hc h1⟩
  rw [hW.integral_sq_itoIntegral hc h1 1, timeMeasure_def, ← nnvolume_def]
  simp [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, nnvolume_Ioc]

/-- **Negative witness on Wiener space**: there exists a nontrivial probability space `(Ω, mΩ, P)`,
filtration `ℱ`, continuous `(ℱ, P)`-martingale `M` started at `0`, and continuous monotone
strongly adapted process `A = 0` such that `¬ IsPredictableQuadVar ℱ P M 0`. -/
theorem exists_nontrivial_not_isPredictableQuadVar :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Martingale M ℱ P ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) ∧
      StronglyAdapted ℱ A ∧ A = 0 ∧
      (∀ ω, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω)) ∧
      ¬ IsPredictableQuadVar ℱ P M A := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have h1 : BrownianIntegrable ℱ stdWienerInfinitePi 1 :=
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, hW.itoIntegral 1, 0, hnt, hW.martingale_itoIntegral hc h1,
    hW.ae_continuous_itoIntegral hc h1, fun _ ↦ stronglyMeasurable_const, rfl,
    fun _ ↦ ⟨continuous_const, monotone_const⟩, fun h0 ↦ ?_⟩
  have hind := (hW.isPredictableQuadVar_itoIntegral hc h1).indist h0
  have hae1 := hind.ae_eq_eval 1
  obtain ⟨ω, hω⟩ := hae1.exists
  have hq1 : itoQuadVar (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) 1 ω = 1 := by
    simp [itoQuadVar_apply, Measure.real, nnvolume_Ioc]
  have hz1 : (0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) 1 ω = 0 := rfl
  linarith [hq1, hz1, (hω : itoQuadVar (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) 1 ω = 0)]

end Witnesses

end ProbabilityTheory

end
end
