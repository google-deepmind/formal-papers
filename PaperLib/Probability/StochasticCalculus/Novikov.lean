module

public import PaperLib.Probability.StochasticCalculus.StochasticExponential

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.Local.Nonnegative
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime

/-!
# Novikov's Criterion for Brownian Stochastic Exponentials

This module establishes the local martingale, supermartingale, and Novikov true-martingale and
uniform-integrability theorems for the continuous Brownian Doléans–Dade stochastic exponential
`TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp`:

1. **Bounded quadratic variation**: clamping `H` into `[-k, k]` lifts the bounded-integrand
   `L²`-martingale property to every `H ∈ LocallyBrownianIntegrable ℱ P` whose accumulated
   quadratic variation `itoQuadVar H t` is almost surely bounded by a constant `M`.
2. **Native local martingale and supermartingale properties**: energy-hitting localization proves
   that `hW.stochasticExp H` is a native `(ℱ, P)`-local martingale and a true nonnegative
   `Supermartingale`, and that the horizon-stopped exponential is a true martingale on `[0, T]`
   if and only if `∫ hW.stochasticExp H T = 1`.
3. **Novikov's criterion**: under `Integrable (fun ω ↦ exp ((1 / 2) * itoQuadVar H T ω)) P`,
   exact Hölder interpolation (`p = (r (2 - r))⁻¹ > 1`, `u = 2 - r`, `v = (2 - r) / (1 - r)`)
   proves `∫ hW.stochasticExp (r • H) T = 1` for every `r ∈ (0, 1)`, and letting `r ↑ 1` gives
   unit terminal expectation, the true martingale property, and uniform integrability on `[0, T]`.
4. **Domain-authentic witnesses**: on `stdWienerInfinitePi`, constant integrands satisfy Novikov's
   criterion and match `exponentialMartingale`, whereas the adapted `BrownianIntegrable` integrand
   `1_{(1, ∞)} · W_1` has `itoQuadVar H 2 = W_1^2` and violates Novikov's exponential integrability.

## Main declarations

* `ProbabilityTheory.exists_isLocalizingSequence_itoQuadVar_le`,
  `ProbabilityTheory.brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_stochasticExp_of_itoQuadVar_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.locally_martingale_stochasticExp`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.supermartingale_stochasticExp`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_stochasticExp_le_one`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_stochasticExp_min_iff_integral_eq_one`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_stochasticExp_of_itoQuadVar_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_stochasticExp_of_bdd_on_Ioc`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.integral_stochasticExp_smul_eq_one_of_novikov`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_stochasticExp_eq_one_of_novikov`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_stochasticExp_min_of_novikov`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.uniformIntegrable_stochasticExp_min_of_novikov`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_stochasticExp_of_novikov`.
* `ProbabilityTheory.exists_novikov_witness_and_nonintegrable_integrand`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-- Existence of a strictly positive monotone energy-hitting localizing sequence with uniformly
bounded `itoQuadVar` at each stage for any `H ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem exists_isLocalizingSequence_itoQuadVar_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ Monotone τ ∧
      (∀ n ω, (0 : WithTop ℝ≥0) < τ n ω) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then H t ω' else 0) T ω ≤
          (n + 1 : ℝ) := by
  classical
  have hcont_E := nnvolume.continuous_accumulatedEnergy_finiteEnergyCutoff H
  let birat : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ENNReal.orderIsoUnitIntervalBirational
      (nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω)
  have hcont_b (ω : Ω) : Continuous (fun t ↦ birat t ω) :=
    (continuous_subtypeVal.comp
      ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous).comp (hcont_E ω)
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    Function.hittingAfter (birat · ω)
      (Ici (ENNReal.orderIsoUnitIntervalBirational ((n + 1 : ℕ) : ℝ≥0∞) : ℝ)) 0
  have hτ_stop (n : ℕ) : IsStoppingTime ℱ (τ n) :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed
      (fun t ↦ (continuous_subtypeVal.comp
        ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous).measurable.comp
        ((((hH.isStronglyPredictable.finiteEnergyCutoff nnvolume).isStronglyProgressive
          |>.isStronglyPredictable_accumulatedEnergy nnvolume).stronglyAdapted.adapted) t))
      hcont_b isClosed_Ici 0
  have hτ_mono : Monotone τ := fun _ _ hmn ω ↦
    Function.hittingAfter_set_antitone (birat · ω) 0 (Set.Ici_subset_Ici.mpr <| by
      rw [Subtype.coe_le_coe, OrderIso.le_iff_le]; exact_mod_cast Nat.succ_le_succ hmn)
  have hτ_pos (n : ℕ) (ω : Ω) : (0 : WithTop ℝ≥0) < τ n ω := by
    by_contra hle
    obtain ⟨u, hu, hmem⟩ := (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
      (hcont_b ω).isRightContinuous).mp (show τ n ω ≤ (0 : ℝ≥0) from le_of_not_gt hle)
    change (ENNReal.orderIsoUnitIntervalBirational ((n + 1 : ℕ) : ℝ≥0∞) : ℝ) ≤ birat u ω at hmem
    rw [Subtype.coe_le_coe, OrderIso.le_iff_le] at hmem
    exact (hmem.trans (nnvolume.monotone_accumulatedEnergy _ ω hu.2)).not_gt (by simp)
  have hae_fin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, nnvolume.accumulatedEnergy H T ω < ∞ :=
    hH.ae_integrableOn_sq.mono fun _ hω T ↦ by
      rw [Measure.accumulatedEnergy_def]; dsimp only
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, NNReal.bot_eq_zero]
      simpa only [← eNorm_pow] using hasFiniteIntegral_iff_eNorm.mp (hω T).2
  have hτ_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) := by
    refine hae_fin.mono fun ω hfin ↦ ?_
    let U (n : ℕ) : Set ℝ :=
      Iio (ENNReal.orderIsoUnitIntervalBirational ((n + 1 : ℕ) : ℝ≥0∞) : ℝ)
    simp_rw [show ∀ n, τ n ω = Function.hittingAfter (birat · ω) (U n)ᶜ 0 from
      fun _ ↦ by rw [compl_Iio]]
    refine (hcont_b ω).tendsto_hittingAfter_compl (fun _ ↦ isOpen_Iio)
      (fun _ _ hmn ↦ Iio_subset_Iio (by
        rw [Subtype.coe_le_coe, OrderIso.le_iff_le]; exact_mod_cast Nat.succ_le_succ hmn))
      fun t ↦ ?_
    have ht_fin := (nnvolume.accumulatedEnergy_finiteEnergyCutoff_le H t ω).trans_lt (hfin t)
    obtain ⟨n, hn⟩ :=
      exists_nat_gt (nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω).toNNReal
    refine ⟨n, ?_⟩
    change birat t ω < (ENNReal.orderIsoUnitIntervalBirational ((n + 1 : ℕ) : ℝ≥0∞) : ℝ)
    rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt, ← ENNReal.coe_toNNReal ht_fin.ne]
    exact (ENNReal.coe_lt_coe.mpr hn).trans (by exact_mod_cast Nat.lt_succ_self n)
  refine ⟨τ, ⟨⟨hτ_stop, hτ_top⟩, .of_forall fun ω _ _ hij ↦ hτ_mono hij ω⟩, hτ_mono, hτ_pos,
    fun n ↦ ?_⟩
  filter_upwards [hae_fin, hH.ae_integrableOn_sq] with ω hfin hsq T
  have hle_at_hit {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ τ n ω) :
      nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) u ω ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
    by_contra hgt
    have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hgt (by simp [h0])
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      (((hcont_b ω).tendsto u).eventually (Ioi_mem_nhds
        (show (ENNReal.orderIsoUnitIntervalBirational ((n + 1 : ℕ) : ℝ≥0∞) : ℝ) < birat u ω by
          rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt]; exact lt_of_not_ge hgt)))
    let m : ℝ := min (δ / 2) ((u : ℝ) / 2)
    have hm_pos : 0 < m := lt_min (half_pos hδ_pos) (half_pos (NNReal.coe_pos.mpr hu_pos))
    let v : ℝ≥0 := ((u : ℝ) - m).toNNReal
    have hv_coe : (v : ℝ) = (u : ℝ) - m :=
      Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((u : ℝ) / 2), u.coe_nonneg])
    have hv_dist : dist v u < δ := by
      rw [NNReal.dist_eq, hv_coe, show (u : ℝ) - m - u = -m by ring, abs_neg, abs_of_pos hm_pos]
      linarith [min_le_left (δ / 2) ((u : ℝ) / 2)]
    exact (WithTop.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe, hv_coe]; linarith : v < u)).not_ge
      (hu.trans (Function.hittingAfter_le_of_mem bot_le (hball hv_dist).le))
  have hlint_le : (∫⁻ s in Ioc 0 T,
      ‖if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0‖ₑ ^ 2 ∂nnvolume) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [nnvolume.setLIntegral_enorm_sq_ite_le_eq_stoppedProcess_accumulatedEnergy]
    by_cases hT : (T : WithTop ℝ≥0) ≤ τ n ω
    · rw [stoppedProcess_eq_of_le hT, ← nnvolume.accumulatedEnergy_finiteEnergyCutoff_of_lt_top
        (hfin T)]
      exact hle_at_hit hT
    · have hlt := lt_of_not_ge hT
      obtain ⟨u, hu_eq, _, _⟩ := isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
        (hcont_b ω).isRightContinuous hlt.ne_top
      have hu_eq' : τ n ω = u := hu_eq
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ n ω).untopA = u by rw [hu_eq']; rfl,
        ← nnvolume.accumulatedEnergy_finiteEnergyCutoff_of_lt_top (hfin u)]
      exact hle_at_hit hu_eq'.symm.le
  have hint_cut : IntegrableOn
      (fun s : ℝ≥0 ↦ (if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0) ^ 2) (Ioc 0 T) nnvolume :=
    (hsq T).mono' ((((hH.ite_le (hτ_stop n)).isStronglyPredictable.pow 2).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s ↦ by split_ifs <;> simp [sq_nonneg])
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [itoQuadVar_apply,
    ofReal_integral_eq_lintegral_ofReal hint_cut (.of_forall fun _ ↦ sq_nonneg _),
    setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]]
  exact hlint_le.trans_eq (by rw [← ENNReal.ofReal_natCast]; push_cast; rfl)

/-- A locally Brownian-integrable process with almost surely bounded `itoQuadVar` is globally
`BrownianIntegrable`, and its `[-k, k]`-clamped approximations converge to it in `L²`. -/
theorem brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) {M : ℝ}
    (hQM : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ M) :
    let Hc : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ max (-(k : ℝ)) (min (k : ℝ) (H t ω))
    BrownianIntegrable ℱ P H ∧ (∀ k, IsStronglyPredictable ℱ (Hc k)) ∧
      (∀ k, BrownianIntegrable ℱ P (Hc k)) ∧
      (∀ k s ω, |Hc k s ω| ≤ (k : ℝ) ∧ |Hc k s ω| ≤ |H s ω|) ∧
      ∀ u : ℝ≥0, Tendsto (fun k ↦ eLpNorm
        (Function.uncurry (Hc k) - Function.uncurry H) 2 ((timeMeasure u).prod P)) atTop (𝓝 0) := by
  intro Hc
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH.isStronglyPredictable, fun T ↦ by
    rw [show (0 : ℝ) = (0 : ℝ≥0).toReal from rfl,
      Measure.comap_coe_nnreal_restrict_Ioc _ 0 T, ← nnvolume_def]
    have haesm := (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    change (∫⁻ z, ‖(Function.uncurry H ^ 2) z‖ₑ ∂(nnvolume.restrict (Ioc 0 T)).prod P) < ∞
    rw [lintegral_prod_symm _ (haesm.pow 2).eNorm]
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal M) ?_).trans_lt ?_
    · filter_upwards [hH.ae_integrableOn_sq, hQM T] with ω hsq hle
      have hcongr : (∫⁻ s in Ioc 0 T, ‖(Function.uncurry H ^ 2) (s, ω)‖ₑ ∂nnvolume) =
          ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((H s ω) ^ 2) ∂nnvolume :=
        setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hsq T) (.of_forall fun _ ↦ sq_nonneg _)]
      rw [itoQuadVar_apply] at hle; exact ENNReal.ofReal_le_ofReal hle
    · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)⟩
  have hHc_pred (k : ℕ) : IsStronglyPredictable ℱ (Hc k) :=
    (measurable_const.sup
      (measurable_const.inf hH.isStronglyPredictable.measurable)).stronglyMeasurable
  have hHc_abs (k : ℕ) (s : ℝ≥0) (ω : Ω) : |Hc k s ω| ≤ (k : ℝ) ∧ |Hc k s ω| ≤ |H s ω| := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ha0 := abs_nonneg (H s ω)
    exact ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)),
        max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩⟩
  have hHc_bi (k : ℕ) : BrownianIntegrable ℱ P (Hc k) := ⟨hHc_pred k, fun T ↦
    MemLp.of_bound ((hHc_pred k).mono ℱ.predictable_le_prod).aestronglyMeasurable (k : ℝ)
      (.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs, Function.uncurry] using (hHc_abs k p.1 p.2).1)⟩
  refine ⟨hH_bi, hHc_pred, hHc_bi, hHc_abs, fun u ↦ ?_⟩
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure u).prod P
  have hsq_lim : Tendsto (fun k ↦ ∫ p, (Hc k p.1 p.2 - H p.1 p.2) ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ≥0 × Ω) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ 4 * (H p.1 p.2) ^ 2)
      (fun k ↦ (((hHc_bi k).memLp_timeMeasure u).sub
        (hH_bi.memLp_timeMeasure u)).aestronglyMeasurable.pow 2)
      ((hH_bi.memLp_timeMeasure u).integrable_sq.const_mul 4)
      (fun k ↦ .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |Hc k p.1 p.2 - H p.1 p.2| ≤ 2 * |H p.1 p.2| := by
          linarith [abs_sub (Hc k p.1 p.2) (H p.1 p.2), (hHc_abs k p.1 p.2).2]
        calc (Hc k p.1 p.2 - H p.1 p.2) ^ 2 = |Hc k p.1 p.2 - H p.1 p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |H p.1 p.2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * (H p.1 p.2) ^ 2 := by rw [mul_pow, sq_abs]; ring)
      (.of_forall fun p ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |H p.1 p.2|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hk))
    have hEq : Hc k p.1 p.2 = H p.1 p.2 := by
      dsimp only [Hc]; rw [min_eq_right hle.2, max_eq_right hle.1]
    simp [hEq]
  have hrew (k : ℕ) : eLpNorm (Function.uncurry (Hc k) - Function.uncurry H) 2 μ =
      (ENNReal.ofReal (∫ p, (Hc k p.1 p.2 - H p.1 p.2) ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) := by
    have hdiff := ((hHc_bi k).memLp_timeMeasure u).sub (hH_bi.memLp_timeMeasure u)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
      hdiff.aestronglyMeasurable, ENNReal.toReal_ofNat]
    congr 1
    change (∫⁻ x, ‖(Function.uncurry (Hc k) - Function.uncurry H) x‖ₑ ^ (2 : ℝ) ∂μ) =
      ENNReal.ofReal (∫ p, ((Function.uncurry (Hc k) - Function.uncurry H) p) ^ 2 ∂μ)
    rw [ofReal_integral_eq_lintegral_ofReal hdiff.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ⟨s, ω⟩ ↦ ?_
    change ‖Hc k s ω - H s ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((Hc k s ω - H s ω) ^ 2)
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  change Tendsto (fun k ↦ eLpNorm (Function.uncurry (Hc k) - Function.uncurry H) 2 μ) atTop (𝓝 0)
  simp_rw [hrew]
  simpa only [Function.comp_def,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp
      (ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp hsq_lim))

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}

/-- **Bounded quadratic variation**: if `H ∈ LocallyBrownianIntegrable ℱ P` satisfies
`itoQuadVar H t ≤ M` almost surely for every `t : ℝ≥0`, then `hW.stochasticExp H` is a true
`L²`-martingale with `∫ (Z_t)^2 ≤ exp M` and `∫ Z_t = 1`. -/
theorem martingale_stochasticExp_of_itoQuadVar_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {M : ℝ} (hQM : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ M) :
    Martingale (hW.stochasticExp H) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, hW.stochasticExp H t ω ∂P = 1) ∧
      (∀ t : ℝ≥0, ∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P ≤ Real.exp M) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Hc : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ max (-(k : ℝ)) (min (k : ℝ) (H t ω))
  obtain ⟨hH_bi, hHc_pred, hHc_bi, hHc_abs, hHc_conv⟩ :=
    brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le hH hQM
  have hHc_L2 (u : ℝ≥0) (k : ℕ) :
      ∫⁻ ω, ‖hW.stochasticExp (Hc k) u ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (Real.exp M) := by
    have h2Hc_mart := hW.martingale_stochasticExp_of_bdd hc ((hHc_pred k).const_mul 2)
      (by positivity : (0 : ℝ) ≤ 2 * k) fun s ω ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (hHc_abs k s ω).1 (by norm_num)
    have hle_ae : ∀ᵐ ω ∂P, ‖hW.stochasticExp (Hc k) u ω‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (hW.stochasticExp (fun s ω' ↦ 2 * Hc k s ω') u ω * Real.exp M) := by
      filter_upwards
        [(hW.stochasticExp_rpow_indist hc (hHc_bi k).locallyBrownianIntegrable 2).ae_eq_eval u,
          hH.ae_integrableOn_sq, hQM u] with ω hω hsq hqM
      have hqv_le : itoQuadVar (Hc k) u ω ≤ M := le_trans (by
        rw [itoQuadVar_apply, itoQuadVar_apply]
        refine setIntegral_mono_on ((hsq u).mono'
            ((((hHc_pred k).pow 2).mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            (.of_forall fun s ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact sq_le_sq.mpr (hHc_abs k s ω).2))
          (hsq u) measurableSet_Ioc fun s _ ↦ sq_le_sq.mpr (hHc_abs k s ω).2) hqM
      rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg _ _ _), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (hW.stochasticExp_nonneg _ _ _) 2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_two, hω, show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hqv_le) (hW.stochasticExp_nonneg _ _ _)
    calc ∫⁻ ω, ‖hW.stochasticExp (Hc k) u ω‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (hW.stochasticExp (fun s ω' ↦ 2 * Hc k s ω') u ω * Real.exp M) ∂P :=
          lintegral_mono_ae hle_ae
      _ = ENNReal.ofReal (∫ ω, hW.stochasticExp (fun s ω' ↦ 2 * Hc k s ω') u ω * Real.exp M ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal ((h2Hc_mart.1.integrable u).mul_const _)
            (.of_forall fun _ ↦
              mul_nonneg (hW.stochasticExp_nonneg _ _ _) (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal (Real.exp M) := by rw [integral_mul_const, h2Hc_mart.2.1 u, one_mul]
  have hI_meas (u : ℝ≥0) : TendstoInMeasure P (fun k ↦ hW.itoIntegral (Hc k) u) atTop
      (hW.itoIntegral H u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) <|
      (hHc_conv u).congr fun k ↦ by
        change eLpNorm (Function.uncurry (Hc k - H)) 2 _ = _
        rw [← hW.eLpNorm_itoIntegral_eq hc ((hHc_bi k).sub hH_bi) u]
        exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hHc_bi k) hH_bi).ae_eq_eval u)
  have hQ_meas (u : ℝ≥0) : TendstoInMeasure P (fun k ω ↦ itoQuadVar (Hc k) u ω) atTop
      (fun ω ↦ itoQuadVar H u ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun k ↦ (hHc_bi k).memLp_timeMeasure u) (hH_bi.memLp_timeMeasure u) (hHc_conv u)
  have hZ_ae {u : ℝ≥0} {ψ : ℕ → ℕ}
      (hI : ∀ᵐ ω ∂P,
        Tendsto (fun j ↦ hW.itoIntegral (Hc (ψ j)) u ω) atTop (𝓝 (hW.itoIntegral H u ω)))
      (hQ : ∀ᵐ ω ∂P,
        Tendsto (fun j ↦ itoQuadVar (Hc (ψ j)) u ω) atTop (𝓝 (itoQuadVar H u ω))) :
      ∀ᵐ ω ∂P, Tendsto (fun j ↦ hW.stochasticExp (Hc (ψ j)) u ω) atTop
        (𝓝 (hW.stochasticExp H u ω)) := by
    filter_upwards [hI, hQ, (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval u,
      ae_all_iff.mpr fun j ↦
        (hW.localItoIntegral_eq_itoIntegral_indist hc (hHc_bi (ψ j))).ae_eq_eval u]
      with ω hIω hQω hHeq hkeq
    rw [stochasticExp_apply, hHeq]
    refine ((Real.continuous_exp.tendsto _).comp (hIω.sub (tendsto_const_nhds.mul hQω))).congr
      fun j ↦ ?_
    change Real.exp (hW.itoIntegral (Hc (ψ j)) u ω - 1 / 2 * itoQuadVar (Hc (ψ j)) u ω) = _
    rw [stochasticExp_apply, hkeq j]
  have hpair (s t : ℝ≥0) (hst : s ≤ t) :
      Integrable (hW.stochasticExp H t) P ∧
      (∀ A, MeasurableSet[ℱ s] A →
        ∫ ω in A, hW.stochasticExp H t ω ∂P = ∫ ω in A, hW.stochasticExp H s ω ∂P) ∧
      (∫ ω, hW.stochasticExp H t ω ∂P = 1) ∧
      (∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P ≤ Real.exp M) := by
    obtain ⟨φ₁, hφ₁, hIs⟩ := (hI_meas s).exists_seq_tendsto_ae
    obtain ⟨φ₂, hφ₂, hQs⟩ := ((hQ_meas s).comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨φ₃, hφ₃, hIt⟩ :=
      (((hI_meas t).comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨φ₄, hφ₄, hQt⟩ :=
      ((((hQ_meas t).comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop).comp
        hφ₃.tendsto_atTop).exists_seq_tendsto_ae
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
    have hs_ae := hZ_ae (ψ := ψ)
      (hIs.mono fun _ h ↦ h.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop)
      (hQs.mono fun _ h ↦ h.comp (hφ₃.comp hφ₄).tendsto_atTop)
    have ht_ae := hZ_ae (ψ := ψ) (hIt.mono fun _ h ↦ h.comp hφ₄.tendsto_atTop) hQt
    obtain ⟨ht_int, ht_rpow, ht_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
      one_lt_two ENNReal.ofReal_ne_top
      (fun j ↦ ((hW.stronglyAdapted_stochasticExp
        (hHc_pred (ψ j)) t).mono (ℱ.le t)).aestronglyMeasurable) (fun j ↦ hHc_L2 t (ψ j)) ht_ae
    obtain ⟨_, _, hs_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
      one_lt_two ENNReal.ofReal_ne_top
      (fun j ↦ ((hW.stronglyAdapted_stochasticExp
        (hHc_pred (ψ j)) s).mono (ℱ.le s)).aestronglyMeasurable) (fun j ↦ hHc_L2 s (ψ j)) hs_ae
    refine ⟨ht_int, fun A hA ↦ tendsto_nhds_unique (ht_set A) ((hs_set A).congr fun j ↦
      (hW.martingale_stochasticExp_of_bdd hc (hHc_pred (ψ j))
        (Nat.cast_nonneg _) (fun s ω ↦ (hHc_abs (ψ j) s ω).1)).1.setIntegral_eq hst hA), ?_, ?_⟩
    · exact tendsto_nhds_unique (by simpa only [setIntegral_univ] using ht_set univ)
        (tendsto_const_nhds.congr fun j ↦ ((hW.martingale_stochasticExp_of_bdd hc (hHc_pred (ψ j))
          (Nat.cast_nonneg _) (fun s ω ↦ (hHc_abs (ψ j) s ω).1)).2.1 t).symm)
    · have hsq_int : Integrable (fun ω ↦ (hW.stochasticExp H t ω) ^ 2) P :=
        ⟨ht_int.aestronglyMeasurable.pow 2, hasFiniteIntegral_iff_eNorm.mpr <|
          (lintegral_congr fun ω ↦ by rw [eNorm_pow, ENNReal.rpow_two]).trans_lt
            (ht_rpow.trans_lt ENNReal.ofReal_lt_top)⟩
      refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact (lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg _ _ _), ENNReal.rpow_two,
          ENNReal.ofReal_pow (hW.stochasticExp_nonneg _ _ _) 2]).trans_le ht_rpow
  refine ⟨⟨hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable, fun {s t} hst ↦ ?_⟩,
    fun t ↦ (hpair t t le_rfl).2.2.1, fun t ↦ (hpair t t le_rfl).2.2.2⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hpair t t le_rfl).1
    (fun A _ _ ↦ (hpair s s le_rfl).1.integrableOn)
    (fun A hA _ ↦ ((hpair s t hst).2.1 A hA).symm)
    (hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable s).aestronglyMeasurable).symm

/-- **Native local martingale property**: for every `H ∈ LocallyBrownianIntegrable ℱ P`,
`hW.stochasticExp H` is a native `(ℱ, P)`-local martingale. -/
theorem locally_martingale_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (hW.stochasticExp H) P := by
  classical
  obtain ⟨τ, hτ_loc, _, hτ_pos, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hH
  refine (hW.isStronglyPredictable_stochasticExp hH.isStronglyPredictable).isStronglyProgressive
    |>.locally_martingale_of_ae_stopped_eq
      (Z := fun n ↦
        hW.stochasticExp (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0))
      hτ_loc (fun n ↦ ?_) fun n t ↦ ?_
  · exact (hW.martingale_stochasticExp_of_itoQuadVar_le hc
      (hH.ite_le (hτ_loc.isStoppingTime n))
      (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u)).1
  · filter_upwards
      [(hW.stoppedProcess_stochasticExp_indist hc hH (hτ_loc.isStoppingTime n)).ae_eq_eval t]
      with ω hω
    rw [stoppedProcess_indicator_comm']
    change hW.stochasticExp _ t ω =
      {ω' | (⊥ : WithTop ℝ≥0) < τ n ω'}.indicator (stoppedProcess (hW.stochasticExp H) (τ n) t) ω
    rw [indicator_of_mem (hτ_pos n ω)]; exact hω.symm

/-- **Supermartingale property**: for every `H ∈ LocallyBrownianIntegrable ℱ P`,
`hW.stochasticExp H` is a true nonnegative `(ℱ, P)`-supermartingale. -/
theorem supermartingale_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    Supermartingale (hW.stochasticExp H) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0_int : Integrable (hW.stochasticExp H 0) P :=
    (integrable_const (1 : ℝ)).congr (hW.stochasticExp_zero_time_ae_eq hc hH).symm
  exact (hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable)
    |>.supermartingale_of_locally_martingale_of_nonneg
      (hW.locally_martingale_stochasticExp hc hH)
      (.of_forall fun ω t ↦ hW.stochasticExp_nonneg H t ω) h0_int

/-- Every Brownian stochastic exponential has expectation at most `1` at every time `t`. -/
theorem integral_stochasticExp_le_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (t : ℝ≥0) : ∫ ω, hW.stochasticExp H t ω ∂P ≤ 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hle := (hW.supermartingale_stochasticExp hc hH).setIntegral_le (i := 0) (j := t)
    bot_le MeasurableSet.univ
  simp only [setIntegral_univ] at hle
  refine hle.trans_eq ?_
  rw [integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hH)]; simp

/-- The horizon-stopped stochastic exponential `t ↦ hW.stochasticExp H (min t T)` is a true
`(ℱ, P)`-martingale iff `∫ ω, hW.stochasticExp H T ω ∂P = 1`. -/
theorem martingale_stochasticExp_min_iff_integral_eq_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (T : ℝ≥0) :
    Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P ↔
      ∫ ω, hW.stochasticExp H T ω ∂P = 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsup := hW.supermartingale_stochasticExp hc hH
  constructor
  · intro hmart
    have h0 := hmart.setIntegral_eq (i := 0) (j := T) bot_le MeasurableSet.univ
    simp only [setIntegral_univ, min_self, show min (0 : ℝ≥0) T = 0 from min_eq_left bot_le] at h0
    rw [← h0, integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hH)]; simp
  · intro hT1
    refine ⟨fun t ↦ (hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable (min t T)).mono
      (ℱ.mono (min_le_left t T)), fun {s t} hst ↦ ?_⟩
    have hce_le :
        P[hW.stochasticExp H (min t T) | ℱ s] ≤ᵐ[P] hW.stochasticExp H (min s T) := by
      rcases le_total s T with hsT | hTs
      · simpa only [min_eq_left hsT] using hsup.condExp_ae_le (min_le_min_right T hst)
      · simp only [min_eq_right hTs, min_eq_right (hTs.trans hst)]
        exact (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
          ((hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable T).mono (ℱ.mono hTs))
          (hsup.integrable T))).le
    have hint_le (u : ℝ≥0) (hu : u ≤ T) : ∫ ω, hW.stochasticExp H u ω ∂P = 1 :=
      le_antisymm (hW.integral_stochasticExp_le_one hc hH u) <| by
        rw [← hT1]; simpa only [setIntegral_univ] using hsup.setIntegral_le hu MeasurableSet.univ
    have hdiff_zero : ∫ ω, (hW.stochasticExp H (min s T) ω -
        P[hW.stochasticExp H (min t T) | ℱ s] ω) ∂P = 0 := by
      rw [integral_sub (hsup.integrable (min s T)) integrable_condExp,
        integral_condExp (ℱ.le s), hint_le _ (min_le_right s T),
        hint_le _ (min_le_right t T), sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae (hce_le.mono fun _ hω ↦ sub_nonneg.mpr hω)
      ((hsup.integrable (min s T)).sub integrable_condExp)).mp hdiff_zero).mono
      fun _ hω ↦ (sub_eq_zero.mp hω).symm

/-- **Sub-critical scaling step for Novikov's criterion**: under Novikov's condition at horizon `T`,
every scaled exponential `hW.stochasticExp (r • H)` with `r ∈ (0, 1)` has expectation `1` at `T`. -/
theorem integral_stochasticExp_smul_eq_one_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H T ω)) P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ω, hW.stochasticExp (fun s ω' ↦ r * H s ω') T ω ∂P = 1 := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hH
  let Hn : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0
  let rHn : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ r * Hn n t ω
  have hHn_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hn n) :=
    hH.ite_le (hτ_loc.isStoppingTime n)
  have hrHn_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (rHn n) := (hHn_loc n).const_mul r
  let p : ℝ := (r * (2 - r))⁻¹
  let u : ℝ := 2 - r
  let v : ℝ := (2 - r) / (1 - r)
  have hr2 : 0 < 2 - r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hp_gt : 1 < p := one_lt_inv_iff₀.mpr ⟨mul_pos hr0 hr2, by nlinarith⟩
  have hu_gt : 1 < u := by linarith
  have huv : u.HolderConjugate v := by
    rw [Real.holderConjugate_iff]; refine ⟨hu_gt, ?_⟩; dsimp only [u, v]; field_simp; ring
  have hp_bound (n : ℕ) :
      ∫⁻ ω, ‖hW.stochasticExp (rHn n) T ω‖ₑ ^ p ∂P ≤
        (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * itoQuadVar H T ω) ∂P)) ^ v⁻¹ := by
    have hfactor : ∀ᵐ ω ∂P, ‖hW.stochasticExp (rHn n) T ω‖ₑ ^ p ≤
        (‖hW.stochasticExp (Hn n) T ω‖ₑ ^ u⁻¹) *
          (ENNReal.ofReal (Real.exp ((1 / 2) * itoQuadVar H T ω))) ^ v⁻¹ := by
      filter_upwards [(hW.localItoIntegral_const_mul_indist hc r (hHn_loc n)).ae_eq_eval T,
        (stoppedProcess_itoQuadVar_indist (τ := τ n) hH).ae_eq_eval T,
        ae_monotone_itoQuadVar hH] with ω hmul hqstop hqmono
      have hqv_le : itoQuadVar (Hn n) T ω ≤ itoQuadVar H T ω := by
        rw [← hqstop]
        by_cases hT : (T : WithTop ℝ≥0) ≤ τ n ω
        · rw [stoppedProcess_eq_of_le hT]
        · have hlt := lt_of_not_ge hT
          cases hτ : τ n ω with
          | top => exact absurd (hτ ▸ le_top) hT
          | coe s =>
            rw [stoppedProcess_eq_of_ge hlt.le, show (τ n ω).untopA = s by rw [hτ]; rfl]
            exact hqmono (WithTop.coe_le_coe.mp (hτ ▸ hlt.le))
      rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg _ _ _),
        Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg _ _ _),
        ENNReal.ofReal_rpow_of_pos (hW.stochasticExp_pos _ _ _),
        ENNReal.ofReal_rpow_of_pos (hW.stochasticExp_pos _ _ _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hW.stochasticExp_nonneg _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [stochasticExp_apply, stochasticExp_apply, ← Real.exp_mul, ← Real.exp_mul,
        ← Real.exp_mul, ← Real.exp_add, hmul, itoQuadVar_const_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [show (r * hW.localItoIntegral (Hn n) T ω -
            (1 / 2) * (r ^ 2 * itoQuadVar (Hn n) T ω)) * p =
          (hW.localItoIntegral (Hn n) T ω - (1 / 2) * itoQuadVar (Hn n) T ω) * u⁻¹ +
            (1 / 2) * itoQuadVar (Hn n) T ω * v⁻¹ by dsimp only [p, u, v]; field_simp; ring]
      gcongr
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P huv
      ((((hW.stronglyAdapted_stochasticExp (hHn_loc n).isStronglyPredictable T).mono
        (ℱ.le T)).aestronglyMeasurable.eNorm).pow_const u⁻¹)
      ((hNov.aemeasurable.ennreal_ofReal).pow_const v⁻¹)
    have hrew1 : (∫⁻ ω, (‖hW.stochasticExp (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ ≤ 1 := by
      have hmart_n := hW.martingale_stochasticExp_of_itoQuadVar_le hc (hHn_loc n)
        (fun t ↦ (hτ_qv n).mono fun ω hω ↦ hω t)
      rw [lintegral_congr fun ω ↦ by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (zero_lt_one.trans hu_gt).ne', ENNReal.rpow_one,
          Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg _ _ _)],
        ← ofReal_integral_eq_lintegral_ofReal (hmart_n.1.integrable T)
          (.of_forall fun _ ↦ hW.stochasticExp_nonneg _ _ _), hmart_n.2.1 T, ENNReal.ofReal_one,
        ENNReal.one_rpow]
    have hrew2 :
        (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * itoQuadVar H T ω))) ^ v⁻¹) ^ v ∂P) ^ v⁻¹ =
        (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * itoQuadVar H T ω) ∂P)) ^ v⁻¹ := by
      rw [lintegral_congr fun ω ↦ by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (div_pos hr2 h1r).ne', ENNReal.rpow_one],
        ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    calc ∫⁻ ω, ‖hW.stochasticExp (rHn n) T ω‖ₑ ^ p ∂P
        ≤ _ := lintegral_mono_ae hfactor
      _ ≤ (∫⁻ ω, (‖hW.stochasticExp (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ *
            (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * itoQuadVar H T ω))) ^ v⁻¹) ^ v ∂P) ^
              v⁻¹ := by simpa only [one_div, Pi.mul_apply] using hhol
      _ ≤ 1 * (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * itoQuadVar H T ω) ∂P)) ^ v⁻¹ := by
          rw [hrew2]; gcongr
      _ = _ := one_mul _
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ hW.stochasticExp (rHn n) T ω) atTop
      (𝓝 (hW.stochasticExp (fun s ω' ↦ r * H s ω') T ω)) := by
    have hcongr (n : ℕ) :
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then r * H t ω else 0) = rHn n := by
      ext t ω; dsimp only [rHn, Hn]; split_ifs <;> ring
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr fun n ↦
        (hW.stoppedProcess_stochasticExp_indist hc (hH.const_mul r)
          (hτ_loc.isStoppingTime n)).ae_eq_eval T] with ω htop hstop
    refine tendsto_const_nhds.congr' <|
      (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ ?_
    have hs := hstop n; rw [stoppedProcess_eq_of_le hn.le, hcongr n] at hs; exact hs
  obtain ⟨_, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le hp_gt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (div_nonneg hr2.le h1r.le))
      ENNReal.ofReal_ne_top)
    (fun n ↦ ((hW.stronglyAdapted_stochasticExp (hrHn_loc n).isStronglyPredictable T).mono
      (ℱ.le T)).aestronglyMeasurable) hp_bound hlim_ae
  refine tendsto_nhds_unique (by simpa only [setIntegral_univ] using hset univ)
    (tendsto_const_nhds.congr fun n ↦ ?_)
  exact ((hW.martingale_stochasticExp_of_itoQuadVar_le hc (hrHn_loc n) fun t ↦
    (hτ_qv n).mono fun ω hω ↦ by
      rw [show rHn n = fun s ω' ↦ r * Hn n s ω' from rfl, itoQuadVar_const_mul]
      exact mul_le_mul_of_nonneg_left (hω t) (sq_nonneg r)).2.1 T).symm

/-- **Novikov's criterion (unit terminal expectation)**: if
`Integrable (fun ω ↦ exp ((1 / 2) * itoQuadVar H T ω)) P`, then
`∫ ω, hW.stochasticExp H T ω ∂P = 1`. -/
theorem integral_stochasticExp_eq_one_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H T ω)) P) :
    ∫ ω, hW.stochasticExp H T ω ∂P = 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hle_one := hW.integral_stochasticExp_le_one hc hH T
  have hsup := hW.supermartingale_stochasticExp hc hH
  let E : ℝ := ∫ ω, hW.stochasticExp H T ω ∂P
  let C : ℝ := ∫ ω, Real.exp ((1 / 2) * itoQuadVar H T ω) ∂P
  have hE_nonneg : 0 ≤ E := integral_nonneg fun _ ↦ hW.stochasticExp_nonneg _ _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one <| by
    have h1 := integral_mono (integrable_const (1 : ℝ)) hNov fun ω ↦
      Real.one_le_exp (mul_nonneg (by norm_num) (itoQuadVar_nonneg H T ω))
    simpa only [integral_const, probReal_univ, one_smul] using h1
  have hr_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 ≤ E ^ r * C ^ (1 - r) := by
    have hconj : r⁻¹.HolderConjugate (1 - r)⁻¹ := by
      rw [Real.holderConjugate_iff]
      refine ⟨one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩, ?_⟩; rw [inv_inv, inv_inv]; ring
    have h1 := hW.integral_stochasticExp_smul_eq_one_of_novikov hc hH hNov hr0 hr1
    have hfactor : ∀ᵐ ω ∂P,
        ENNReal.ofReal (hW.stochasticExp (fun s ω' ↦ r * H s ω') T ω) ≤
        (ENNReal.ofReal (hW.stochasticExp H T ω)) ^ r *
          (ENNReal.ofReal (Real.exp ((1 / 2) * itoQuadVar H T ω))) ^ (1 - r) := by
      filter_upwards [(hW.localItoIntegral_const_mul_indist hc r hH).ae_eq_eval T] with ω hmul
      rw [ENNReal.ofReal_rpow_of_pos (hW.stochasticExp_pos _ _ _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hW.stochasticExp_nonneg _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [stochasticExp_apply, stochasticExp_apply, ← Real.exp_mul, ← Real.exp_mul,
        ← Real.exp_add, hmul, itoQuadVar_const_mul]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (1 / 2) * (1 - r) ^ 2 * itoQuadVar H T ω :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (itoQuadVar_nonneg H T ω)
      linarith [show (hW.localItoIntegral H T ω - (1 / 2) * itoQuadVar H T ω) * r +
          (1 / 2) * itoQuadVar H T ω * (1 - r) -
          (r * hW.localItoIntegral H T ω - (1 / 2) * (r ^ 2 * itoQuadVar H T ω)) =
          (1 / 2) * (1 - r) ^ 2 * itoQuadVar H T ω by ring]
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj
      (((hsup.integrable T).aemeasurable.ennreal_ofReal).pow_const r)
      ((hNov.aemeasurable.ennreal_ofReal).pow_const (1 - r))
    have hlint1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by
      have hlhs : (1 : ℝ≥0∞) =
          ∫⁻ ω, ENNReal.ofReal (hW.stochasticExp (fun s ω' ↦ r * H s ω') T ω) ∂P := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((hW.supermartingale_stochasticExp hc (hH.const_mul r)).integrable T)
          (.of_forall fun _ ↦ hW.stochasticExp_nonneg _ _ _), h1, ENNReal.ofReal_one]
      have hrewE : (∫⁻ ω, ((ENNReal.ofReal (hW.stochasticExp H T ω)) ^ r) ^ r⁻¹ ∂P) ^ (1 / r⁻¹) =
          ENNReal.ofReal E ^ r := by
        rw [one_div, inv_inv, lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal (hsup.integrable T)
            (.of_forall fun _ ↦ hW.stochasticExp_nonneg _ _ _)]
      have hrewC : (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * itoQuadVar H T ω))) ^ (1 - r)) ^
            (1 - r)⁻¹ ∂P) ^ (1 / (1 - r)⁻¹) = ENNReal.ofReal C ^ (1 - r) := by
        rw [show (1 : ℝ) / (1 - r)⁻¹ = 1 - r by rw [one_div, inv_inv], lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (sub_pos.mpr hr1).ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      calc (1 : ℝ≥0∞) = _ := hlhs
        _ ≤ _ := lintegral_mono_ae hfactor
        _ ≤ _ := by simpa only [Pi.mul_apply] using hhol
        _ = ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by rw [hrewE, hrewC]
    rw [ENNReal.ofReal_rpow_of_nonneg hE_nonneg hr0.le,
      ENNReal.ofReal_rpow_of_nonneg hC_pos.le (sub_pos.mpr hr1).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hE_nonneg _), ← ENNReal.ofReal_one] at hlint1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hE_nonneg _)
      (Real.rpow_nonneg hC_pos.le _))).mp hlint1
  have hE_pos : 0 < E := by
    by_contra hE0
    have hhalf := hr_ineq (r := 1 / 2) (by norm_num) (by norm_num)
    rw [le_antisymm (le_of_not_gt hE0) hE_nonneg, Real.zero_rpow (by norm_num), zero_mul] at hhalf
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ E ^ (1 - (n + 2 : ℝ)⁻¹) * C ^ (1 - (1 - (n + 2 : ℝ)⁻¹)))
      atTop (𝓝 E) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (n + 2 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ ↦ 1 - (1 - (n + 2 : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_zero, mul_one] using
      ((Real.continuousAt_const_rpow hE_pos.ne').tendsto.comp h1).mul
        ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp h2)
  exact le_antisymm hle_one <| ge_of_tendsto hlim (.of_forall fun n ↦ by
    have hn : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    exact hr_ineq (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))
      (sub_lt_self 1 (inv_pos.mpr hn)))

/-- **Novikov's criterion (true martingale on `[0, T]`)**: if
`Integrable (fun ω ↦ exp ((1 / 2) * itoQuadVar H T ω)) P`, then
`t ↦ hW.stochasticExp H (min t T)` is a true `(ℱ, P)`-martingale. -/
theorem martingale_stochasticExp_min_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H T ω)) P) :
    Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P :=
  (hW.martingale_stochasticExp_min_iff_integral_eq_one hc hH T).mpr
    (hW.integral_stochasticExp_eq_one_of_novikov hc hH hNov)

/-- **Novikov's criterion (uniform integrability on `[0, T]`)**: under Novikov's condition at
horizon `T`, the closed martingale `t ↦ hW.stochasticExp H (min t T)` is uniformly integrable in
`L¹(P)`. -/
theorem uniformIntegrable_stochasticExp_min_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H T ω)) P) :
    UniformIntegrable (fun t ↦ hW.stochasticExp H (min t T)) 1 P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmart := hW.martingale_stochasticExp_min_of_novikov hc hH hNov
  have hT_int : Integrable (hW.stochasticExp H T) P := by
    simpa only [min_self] using hmart.integrable T
  have hUI := hT_int.uniformIntegrable_condExp (ℱ := fun t ↦ ℱ t) (fun t ↦ ℱ.le t)
  refine hUI.ae_eq fun t ↦ ?_
  rcases le_total t T with htT | hTt
  · simpa only [min_self, min_eq_left htT] using hmart.condExp_ae_eq htT
  · simpa only [min_self, min_eq_right hTt] using
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t)
        ((hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable T).mono (ℱ.mono hTt))
        hT_int)

/-- **Global Novikov criterion**: if `Integrable (fun ω ↦ exp ((1 / 2) * itoQuadVar H T ω)) P`
holds for every finite horizon `T : ℝ≥0`, then `hW.stochasticExp H` is a global `(ℱ, P)`-martingale
with unit expectation at every time. -/
theorem martingale_stochasticExp_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hNov : ∀ T : ℝ≥0, Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H T ω)) P) :
    Martingale (hW.stochasticExp H) ℱ P := by
  refine ⟨hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable, fun {s t} hst ↦ ?_⟩
  have hm := (hW.martingale_stochasticExp_min_of_novikov hc hH (hNov t)).condExp_ae_eq hst
  simpa only [min_self, min_eq_left hst] using hm

/-- **General `L^p` moment bound under bounded quadratic variation**: if
`itoQuadVar H T ≤ M` almost surely, then for every `p ≥ 1`, `hW.stochasticExp H T ∈ L^p(P)` with
`∫ (Z_T)^p ≤ exp (p (p - 1) / 2 * M)`. -/
theorem memLp_stochasticExp_of_itoQuadVar_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} {M : ℝ} (hQM : ∀ᵐ ω ∂P, itoQuadVar H T ω ≤ M) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (hW.stochasticExp H T) (ENNReal.ofReal p) P ∧
      ∫ ω, (hW.stochasticExp H T ω) ^ p ∂P ≤ Real.exp (p * (p - 1) / 2 * M) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcoeff : 0 ≤ p * (p - 1) / 2 := by nlinarith
  have hsup_p := hW.supermartingale_stochasticExp hc (hH.const_mul p)
  have hle_ae : ∀ᵐ ω ∂P, (hW.stochasticExp H T ω) ^ p ≤
      hW.stochasticExp (fun s ω' ↦ p * H s ω') T ω * Real.exp (p * (p - 1) / 2 * M) := by
    filter_upwards [(hW.stochasticExp_rpow_indist hc hH p).ae_eq_eval T, hQM] with ω hrpow hqM
    rw [hrpow]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqM hcoeff))
      (hW.stochasticExp_nonneg _ _ _)
  have haesm : AEStronglyMeasurable (hW.stochasticExp H T) P :=
    ((hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable T).mono
      (ℱ.le T)).aestronglyMeasurable
  have hint_rpow : Integrable (fun ω ↦ (hW.stochasticExp H T ω) ^ p) P :=
    ((hsup_p.integrable T).mul_const _).mono'
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable haesm)
      (hle_ae.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hW.stochasticExp_nonneg _ _ _) _)]
        exact hω)
  refine ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0)).mpr ?_, ?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) (ne_of_lt ?_)
    rw [lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg _ _ _),
        ENNReal.ofReal_rpow_of_pos (hW.stochasticExp_pos _ _ _)],
      ← ofReal_integral_eq_lintegral_ofReal hint_rpow
        (.of_forall fun _ ↦ Real.rpow_nonneg (hW.stochasticExp_nonneg _ _ _) _)]
    exact ENNReal.ofReal_lt_top
  · calc ∫ ω, (hW.stochasticExp H T ω) ^ p ∂P
        ≤ ∫ ω, hW.stochasticExp (fun s ω' ↦ p * H s ω') T ω *
            Real.exp (p * (p - 1) / 2 * M) ∂P :=
          integral_mono_ae hint_rpow ((hsup_p.integrable T).mul_const _) hle_ae
      _ = (∫ ω, hW.stochasticExp (fun s ω' ↦ p * H s ω') T ω ∂P) *
            Real.exp (p * (p - 1) / 2 * M) := integral_mul_const _ _
      _ ≤ 1 * Real.exp (p * (p - 1) / 2 * M) :=
          mul_le_mul_of_nonneg_right (hW.integral_stochasticExp_le_one hc (hH.const_mul p) T)
            (Real.exp_pos _).le
      _ = Real.exp (p * (p - 1) / 2 * M) := one_mul _

/-- **Horizon-localized bounded predictable integrand**: if `|H s ω| ≤ K` on `(0, T] × Ω`, then
`hW.stochasticExp H T ∈ L^p(P)` with `∫ (Z_T)^p ≤ exp (p (p - 1) / 2 * K^2 * T)` for all `p ≥ 1`,
`∫ (Z_T)^2 ≤ exp (K^2 * T)`, `t ↦ hW.stochasticExp H (min t T)` is a true `(ℱ, P)`-martingale,
and `∫ Z_T = 1`. -/
theorem martingale_stochasticExp_of_bdd_on_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (T : ℝ≥0) {K : ℝ} (hHb : ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H s ω| ≤ K) :
    (∀ p : ℝ, 1 ≤ p →
      MemLp (hW.stochasticExp H T) (ENNReal.ofReal p) P ∧
        ∫ ω, (hW.stochasticExp H T ω) ^ p ∂P ≤
          Real.exp (p * (p - 1) / 2 * K ^ 2 * (T : ℝ))) ∧
    (∫ ω, (hW.stochasticExp H T ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (T : ℝ))) ∧
    Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P ∧
    ∫ ω, hW.stochasticExp H T ω ∂P = 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hqv_le : ∀ᵐ ω ∂P, itoQuadVar H T ω ≤ K ^ 2 * (T : ℝ) :=
    hH.ae_integrableOn_sq.mono fun ω hsq ↦ by
      rw [itoQuadVar_apply]
      calc ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume
          ≤ ∫ _ in Ioc 0 T, K ^ 2 ∂nnvolume :=
            setIntegral_mono_on (hsq T)
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun s hs ↦ by
                rw [← sq_abs (H s ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb s hs ω) 2
        _ = K ^ 2 * (T : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, mul_comm]
  have hLp (p : ℝ) (hp : 1 ≤ p) :
      MemLp (hW.stochasticExp H T) (ENNReal.ofReal p) P ∧
        ∫ ω, (hW.stochasticExp H T ω) ^ p ∂P ≤
          Real.exp (p * (p - 1) / 2 * K ^ 2 * (T : ℝ)) := by
    simpa only [mul_assoc] using hW.memLp_stochasticExp_of_itoQuadVar_le hc hH hqv_le hp
  have hL2 : ∫ ω, (hW.stochasticExp H T ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (T : ℝ)) := by
    simpa only [Real.rpow_two, show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul] using
      (hLp 2 one_le_two).2
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H T ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((((isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted T).mono
          (ℱ.le T)).aestronglyMeasurable.const_mul _))
      (Real.exp ((1 / 2) * (K ^ 2 * (T : ℝ))))
      (hqv_le.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by norm_num)))
  exact ⟨hLp, hL2, hW.martingale_stochasticExp_min_of_novikov hc hH hNov,
    hW.integral_stochasticExp_eq_one_of_novikov hc hH hNov⟩

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-authentic positive and negative witnesses on Wiener space -/

namespace ProbabilityTheory

/-- **Domain-authentic Wiener-space witness for Novikov's criterion**: on `stdWienerInfinitePi`
(`Nontrivial`), the unit integrand satisfies Novikov's condition with `stochasticExp 1` equal to
`exponentialMartingale 1 gluedWienerProcess` and expectation `1`, whereas the adapted
`BrownianIntegrable` integrand `1_{(1, 2]} · W_1` has `itoQuadVar H 2 = W_1^2` and violates
Novikov's exponential integrability condition. -/
theorem exists_novikov_witness_and_nonintegrable_integrand :
    ∃ (mΩ : MeasurableSpace (ℕ → C(unitInterval, ℝ)))
      (P : Measure (ℕ → C(unitInterval, ℝ))) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
      (Martingale (hW.stochasticExp 1) ℱ P ∧
        hW.stochasticExp 1 ≡ᵐ[P] exponentialMartingale 1 W ∧
        ∀ T : ℝ≥0, ∫ ω, hW.stochasticExp 1 T ω ∂P = 1) ∧
      ∃ H : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ,
        BrownianIntegrable ℱ P H ∧
        ¬ Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H 2 ω)) P := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hmeas
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩).locallyBrownianIntegrable
  have h1_nov (T : ℝ≥0) : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar 1 T ω)) P := by
    have heq : (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar (1 : ℝ≥0 → Ω → ℝ) T ω)) =
        fun _ ↦ Real.exp ((1 / 2) * (T : ℝ)) := by
      ext ω; rw [itoQuadVar_apply]
      simp only [Pi.one_apply, one_pow, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
    rw [heq]; exact integrable_const _
  let τ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then 1 else 2
  have hτ_mono : MonotoneOn τ (Set.Iic 1) := fun i _ j _ hij ↦ by
    dsimp only [τ]; split_ifs <;> first | exact le_rfl | omega | norm_num
  let H : ℝ≥0 → Ω → ℝ := simpleHolding τ 1 (fun _ ↦ W 1)
  have hH_bi : BrownianIntegrable ℱ P H :=
    brownianIntegrable_simpleHolding (P := P)
      (fun j hj ↦ by obtain rfl : j = 0 := (by omega); exact (hW.adapted 1).stronglyMeasurable)
      (fun j hj ↦ by
        obtain rfl : j = 0 := (by omega)
        exact (hW.hasLaw_eval 1).memLp (memLp_id_gaussianReal 2))
  have hH_not_nov : ¬ Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H 2 ω)) P := by
    have hqv (ω : Ω) : itoQuadVar H 2 ω = (W 1 ω) ^ 2 := by
      rw [itoQuadVar_apply, nnvolume_def, setIntegral_sq_simpleHolding hτ_mono]; simp [τ]; norm_num
    simp_rw [hqv]; intro hint
    have hlaw : HasLaw (W 1) (gaussianReal 0 1) P := hW.hasLaw_eval 1
    have hint_g : Integrable (fun x : ℝ ↦ Real.exp ((1 / 2) * x ^ 2)) (gaussianReal 0 1) := by
      rw [← hlaw.map_eq]
      exact (integrable_map_measure
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
        hlaw.aemeasurable).mpr hint
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hint_g
    have hint_vol : Integrable (fun _ : ℝ ↦ (√(2 * Real.pi))⁻¹) volume := by
      refine ((integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (.of_forall fun _ ↦ gaussianPDF_lt_top)).mp hint_g).congr (.of_forall fun x ↦ ?_)
      simp only [gaussianPDF_def]
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_comm, mul_assoc, ← Real.exp_add,
        show -x ^ 2 / (2 : ℝ) + 1 / 2 * x ^ 2 = 0 by ring, Real.exp_zero, mul_one]
    rcases (integrable_const_iff (μ := (volume : Measure ℝ))).mp hint_vol with hc0 | hvol
    · exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') hc0
    · exact lt_irrefl ∞ (Real.volume_univ ▸ hvol.measure_univ_lt_top)
  refine ⟨inferInstance, P, inferInstance, ℱ, W, hW, inferInstance, hc,
    ⟨hW.martingale_stochasticExp_of_novikov hc h1_loc h1_nov,
      hW.stochasticExp_const_indist hc 1,
      fun T ↦ hW.integral_stochasticExp_eq_one_of_novikov hc h1_loc (h1_nov T)⟩,
    H, hH_bi, hH_not_nov⟩

end ProbabilityTheory

end
