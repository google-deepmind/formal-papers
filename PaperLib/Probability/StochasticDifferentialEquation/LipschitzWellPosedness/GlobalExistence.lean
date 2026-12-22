module

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzWellPosedness.Picard

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.VariationalSPDE.CylindricalCalculus
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping

/-!
# Global Existence, Uniqueness, Local-Lipschitz Well-Posedness, and `L²` Stability

This module completes the strong well-posedness theory for multidimensional Itô SDEs on
`EuclideanSpace ℝ ι`:

1. **Arbitrary initial conditions (`exists_strongItoSDESolutionOn_of_lipschitz_initial`)**:
   partitioning Ω into `A_k = {ω | k ≤ ‖ξ ω‖ < k + 1}` and patching the `L²`-initial Picard
   solutions via `localItoIntegral_eq_zero_on_event_ae` removes the `MemLp ξ 2 P` hypothesis.
2. **Finite-horizon and global Lipschitz well-posedness**
   (`existsUnique_strongItoSDESolutionOn_of_lipschitz`,
   `exists_strongItoSDESolution_of_lipschitz`, `existsUnique_strongItoSDESolution_of_lipschitz`):
   gluing `[0, N]` solutions via pathwise uniqueness and `isLocalStrongItoSDESolution_of_forall_on`.
3. **Local-Lipschitz + linear-growth global well-posedness**
   (`exists_strongItoSDESolutionOn_of_localLipschitz_linearGrowth`,
   `existsUnique_strongItoSDESolution_of_localLipschitz_linearGrowth`):
   radial ball clamping `clampBall` yields globally Lipschitz approximations satisfying uniform
   a priori `L²` supremum moment bounds; Borel–Cantelli on `{sup_{t ≤ T} ‖X_k t‖ ≥ 2^k}` gives
   almost-sure eventual stabilization of the clamped sequence.
4. **Continuous `L²` dependence on initial conditions**
   (`tendsto_integral_sq_sSup_sub_of_lipschitz`).

## Main declarations

* `ProbabilityTheory.exists_strongItoSDESolutionOn_of_lipschitz_initial`
* `ProbabilityTheory.existsUnique_strongItoSDESolutionOn_of_lipschitz`
* `ProbabilityTheory.exists_strongItoSDESolution_of_lipschitz`
* `ProbabilityTheory.existsUnique_strongItoSDESolution_of_lipschitz`
* `ProbabilityTheory.exists_strongItoSDESolutionOn_of_localLipschitz_linearGrowth`
* `ProbabilityTheory.existsUnique_strongItoSDESolution_of_localLipschitz_linearGrowth`
* `ProbabilityTheory.tendsto_integral_sq_sSup_sub_of_lipschitz`

## Source correspondence

* Companion TeX (
.

## References

* A. Leroy, B. Leimkuhler, J. Latz, D. J. Higham, *Adaptive Stepsize Algorithms for Langevin
  Dynamics*, arXiv:2403.11993 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Pathwise Event Locality, Patching, and Horizon Monotonicity -/

section Helpers

private lemma localItoIntegral_congr_on_Iic_event {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hH₁ : LocallyBrownianIntegrable ℱ P H₁) (hH₂ : LocallyBrownianIntegrable ℱ P H₂)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ∈ Set.Ioc (0 : ℝ≥0) T, H₁ s ω = H₂ s ω) →
      ∀ t ≤ T, hW.localItoIntegral H₁ t ω = hW.localItoIntegral H₂ t ω := by
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  filter_upwards [
    ae_all_iff.mpr fun n ↦ hW.localItoIntegral_eq_zero_on_event_ae hc (hH₁.sub hH₂) (q n).val,
    hW.ae_continuous_localItoIntegral hc (hH₁.sub hH₂),
    hW.localItoIntegral_sub_indist hc hH₁ hH₂] with ω hz hc_sub hsub heq t ht
  have hzero_on : ∀ u : Set.Iic T, hW.localItoIntegral (H₁ - H₂) u.val ω = 0 :=
    congr_fun (hq_dense.equalizer (hc_sub.comp continuous_subtypeVal) continuous_const
      (funext fun n ↦ hz n fun s hs ↦ by
        have hsT : s ∈ Set.Ioc (0 : ℝ≥0) T := ⟨hs.1, hs.2.trans (q n).property⟩
        dsimp only [Pi.sub_apply]
        rw [heq s hsT, sub_self]))
  have h0t := hzero_on ⟨t, ht⟩
  have hsub_t := hsub t
  dsimp only [Pi.sub_apply] at hsub_t
  linarith only [h0t, hsub_t]

private lemma coe_min_untopA' (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    (((min (t : WithTop ℝ≥0) τ).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) τ := by
  have hne : min (t : WithTop ℝ≥0) τ ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  cases h : min (t : WithTop ℝ≥0) τ with
  | top => exact absurd h hne
  | coe _ => rfl

private lemma setIntegral_stopped_ite_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    (∫ s in Set.Icc (0 : ℝ) ((min (t : WithTop ℝ≥0) τ).untopA : ℝ), f s) =
      ∫ s in Set.Icc (0 : ℝ) t,
        if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ then f s else 0 := by
  let u : ℝ≥0 := (min (t : WithTop ℝ≥0) τ).untopA
  have hu_coe : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) τ := coe_min_untopA' t τ
  have hut : u ≤ t := WithTop.coe_le_coe.mp (hu_coe.symm ▸ min_le_left _ _)
  have huτ : (u : WithTop ℝ≥0) ≤ τ := hu_coe.symm ▸ min_le_right _ _
  have hsub : Set.Icc (0 : ℝ) (u : ℝ) ⊆ Set.Icc (0 : ℝ) (t : ℝ) :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hut)
  have h0u : (volume.restrict (Set.Icc (0 : ℝ) t)) ({0, (u : ℝ)} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.insert (measurableSet_singleton (u : ℝ)) 0)]
    refine measure_mono_null Set.inter_subset_left ?_
    rw [Set.insert_eq]
    exact measure_union_null (measure_singleton 0) (measure_singleton _)
  have hae : (Set.Icc (0 : ℝ) (u : ℝ)).indicator f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) t)]
      fun s ↦ if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ then f s else 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr h0u] with s hs hne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    rcases lt_or_gt_of_ne hne.2 with hsu | hus
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne.1)
      have hs_mem : s ∈ Set.Icc (0 : ℝ) (u : ℝ) := ⟨hs_pos.le, hsu.le⟩
      have hs_nn_pos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs_pos
      have hs_nn_le : (s.toNNReal : WithTop ℝ≥0) ≤ τ :=
        (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hsu.le)).trans huτ
      simp only [Set.indicator_of_mem hs_mem, hs_nn_pos, hs_nn_le, and_self, ↓reduceIte]
    · have hnot1 : s ∉ Set.Icc (0 : ℝ) (u : ℝ) := fun h ↦ hus.not_ge h.2
      have hu_lt_t : u < t := lt_of_lt_of_le (Real.lt_toNNReal_iff_coe_lt.mpr hus)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have hmin_lt : min (t : WithTop ℝ≥0) τ < (t : WithTop ℝ≥0) := by
        rw [← hu_coe]; exact WithTop.coe_lt_coe.mpr hu_lt_t
      have hτ_eq : τ = (u : WithTop ℝ≥0) := by
        have hnot_le : ¬ (t : WithTop ℝ≥0) ≤ τ := fun h ↦ hmin_lt.ne (min_eq_left h)
        rw [hu_coe, min_eq_right (le_of_not_ge hnot_le)]
      have hτ_lt : τ < (s.toNNReal : WithTop ℝ≥0) := by
        rw [hτ_eq]; exact WithTop.coe_lt_coe.mpr (Real.lt_toNNReal_iff_coe_lt.mpr hus)
      simp only [Set.indicator_of_notMem hnot1, hτ_lt.not_ge, and_false, ↓reduceIte]
  calc ∫ s in Set.Icc (0 : ℝ) (u : ℝ), f s
      = ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (Set.Icc (0 : ℝ) (u : ℝ)).indicator f s := by
          rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
    _ = ∫ s in Set.Icc (0 : ℝ) t,
          if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ then f s else 0 :=
          integral_congr_ae hae

private lemma isLocalStrongItoSDESolutionOn_mono_time {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolutionOn hB T₂ ξ b σ X) :
    IsLocalStrongItoSDESolutionOn hB T₁ ξ b σ X := by
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  let H₁ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T₁ then σ s (X (min s T₁) ω) i j else 0
  let H₂ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T₂ then σ s (X (min s T₂) ω) i j else 0
  have heq_fn (i : ι) (j : κ) :
      H₁ i j = fun s ω ↦ if s ≤ T₁ then H₂ i j s ω else 0 := by
    ext s ω
    by_cases hs1 : s ≤ T₁
    · simp [H₁, H₂, hs1, hs1.trans hT]
    · simp [H₁, hs1]
  have hloc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H₁ i j) := by
    rw [heq_fn i j]
    exact (hX.locallyBrownianIntegrable_diffusion i j).ite_le_const T₁
  have hcongr (i : ι) (j : κ) : ∀ᵐ ω ∂P, ∀ t ≤ T₁,
      (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) t ω =
        (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) t ω := by
    refine localItoIntegral_congr_on_Iic (hB𝒢.coord_isFilteredPreBrownianReal j) (hcB j)
      (hloc i j) (hX.locallyBrownianIntegrable_diffusion i j) (.of_forall fun ω s hs ↦ ?_)
    have hs1 : s ≤ T₁ := hs.2
    simp [H₁, hs1, hs1.trans hT]
  refine ⟨fun _ ht ↦ hX.stronglyMeasurable (ht.trans hT),
    fun ω ↦ (hX.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr hT),
    hX.ae_integrableOn_drift.mono fun _ hω ↦
      hω.mono_set (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hT)),
    hloc, ?_⟩
  filter_upwards [hX.ae_eq_integral, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcongr i j]
    with ω hω hc t ht i
  rw [hω t (ht.trans hT) i]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hc i j t ht).symm

private lemma patch_solutions_of_memLp_builder
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hbuild : ∀ (ξ' : Ω → EuclideanSpace ℝ ι),
      StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ' → MemLp ξ' 2 P →
        ∃ X' : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
          IsLocalStrongItoSDESolutionOn hB T ξ' b σ X' ∧ ∀ ω, Continuous (fun t ↦ X' t ω)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB T ξ b σ X ∧ ∀ ω, Continuous (fun t ↦ X t ω) := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  let A : ℕ → Set Ω := fun k ↦ {ω : Ω | (k : ℝ) ≤ ‖ξ ω‖ ∧ ‖ξ ω‖ < (k : ℝ) + 1}
  have hA_meas (k : ℕ) : MeasurableSet[𝒢 0] (A k) := by
    let : MeasurableSpace Ω := 𝒢 0
    exact measurableSet_Ico.preimage hξ_sm.norm.measurable
  let ξk : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ if ω ∈ A k then ξ ω else 0
  have hξk_sm (k : ℕ) : StronglyMeasurable[𝒢 0] (ξk k) := by
    let : MeasurableSpace Ω := 𝒢 0
    exact hξ_sm.ite (hA_meas k) stronglyMeasurable_const
  have hξk_lp (k : ℕ) : MemLp (ξk k) 2 P :=
    MemLp.of_bound ((hξk_sm k).mono (𝒢.le 0)).aestronglyMeasurable ((k : ℝ) + 1)
      (.of_forall fun ω ↦ by
        by_cases h : ω ∈ A k
        · simp only [ξk, h, ↓reduceIte]; exact h.2.le
        · simp only [ξk, h, ↓reduceIte, norm_zero]; positivity)
  choose Xk hXk_sol hXk_cont using fun k ↦ hbuild (ξk k) (hξk_sm k) (hξk_lp k)
  let k_of : Ω → ℕ := fun ω ↦ Nat.floor ‖ξ ω‖
  have h_mem_k (ω : Ω) : ω ∈ A (k_of ω) := ⟨Nat.floor_le (norm_nonneg _), Nat.lt_floor_add_one _⟩
  have h_eq_k (ω : Ω) {k : ℕ} (hk : ω ∈ A k) : k = k_of ω :=
    (Nat.floor_eq_iff (norm_nonneg _)).mpr hk |>.symm
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun t ω ↦ Xk (k_of ω) t ω
  have hX_sm : ∀ t ≤ T, StronglyMeasurable[𝒢 t] (X t) := by
    intro t ht
    let f : ℕ → Ω → EuclideanSpace ℝ ι := fun N ω ↦
      ∑ k ∈ Finset.range N, if ω ∈ A k then Xk k t ω else 0
    have hf_sm (N : ℕ) : StronglyMeasurable[𝒢 t] (f N) := by
      let : MeasurableSpace Ω := 𝒢 t
      exact Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
        ((hXk_sol k).stronglyMeasurable ht).ite (𝒢.mono bot_le _ (hA_meas k))
          stronglyMeasurable_const
    have hf_lim (ω : Ω) : Tendsto (fun N ↦ f N ω) atTop (𝓝 (X t ω)) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k_of ω + 1, fun N hN ↦ ?_⟩)
      dsimp only [f, X]
      rw [Finset.sum_eq_single (k_of ω) (fun k _ hne ↦ ?_) (fun hnot ↦ ?_)]
      · simp only [h_mem_k ω, ↓reduceIte]
      · have hnot_mem : ω ∉ A k := fun h ↦ hne (h_eq_k ω h)
        simp only [hnot_mem, ↓reduceIte]
      · exact absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN)) hnot
    exact stronglyMeasurable_of_tendsto atTop hf_sm (tendsto_pi_nhds.mpr hf_lim)
  have hX_cont (ω : Ω) : Continuous (fun t ↦ X t ω) := hXk_cont (k_of ω) ω
  have hX_drift : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω))
      (Set.Icc (0 : ℝ) T) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hXk_sol k).ae_integrableOn_drift] with ω hω
    exact hω (k_of ω)
  let H : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0
  let Hk : ℕ → ι → κ → ℝ≥0 → Ω → ℝ :=
    fun k i j s ω ↦ if s ≤ T then σ s (Xk k (min s T) ω) i j else 0
  have hH_loc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H i j) := by
    let ck : ℕ → ℝ≥0 → Ω → ℝ := fun k _ ω ↦ if ω ∈ A k then 1 else 0
    have hck_pred (k : ℕ) : IsStronglyPredictable 𝒢 (ck k) := by
      have had : StronglyAdapted 𝒢 (ck k) := fun t ↦ by
        let : MeasurableSpace Ω := 𝒢 t
        exact stronglyMeasurable_const.ite (𝒢.mono bot_le _ (hA_meas k)) stronglyMeasurable_const
      exact had.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
    have hpred : IsStronglyPredictable 𝒢 (H i j) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      let f : ℕ → ℝ≥0 × Ω → ℝ := fun N p ↦
        ∑ k ∈ Finset.range N, ck k p.1 p.2 * Hk k i j p.1 p.2
      have hf_sm (N : ℕ) : StronglyMeasurable[𝒢.predictable] (f N) :=
        Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ (hck_pred k).mul
          ((hXk_sol k).locallyBrownianIntegrable_diffusion i j).isStronglyPredictable
      have hf_lim (p : ℝ≥0 × Ω) : Tendsto (fun N ↦ f N p) atTop (𝓝 (H i j p.1 p.2)) := by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k_of p.2 + 1, fun N hN ↦ ?_⟩)
        dsimp only [f]
        rw [Finset.sum_eq_single (k_of p.2) (fun k _ hne ↦ ?_) (fun hnot ↦ ?_)]
        · simp only [ck, h_mem_k p.2, ↓reduceIte, one_mul]; rfl
        · have hnot_mem : p.2 ∉ A k := fun h ↦ hne (h_eq_k p.2 h)
          simp only [ck, hnot_mem, ↓reduceIte, zero_mul]
        · exact absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN)) hnot
      exact stronglyMeasurable_of_tendsto atTop hf_sm (tendsto_pi_nhds.mpr hf_lim)
    refine ⟨hpred, ?_⟩
    filter_upwards [ae_all_iff.mpr fun k ↦
      ((hXk_sol k).locallyBrownianIntegrable_diffusion i j).ae_memLp] with ω hω R
    exact MemLp.ae_eq (.of_forall fun _ ↦ rfl) (hω (k_of ω) R)
  have hcongr (k : ℕ) (i : ι) (j : κ) : ∀ᵐ ω ∂P,
      (∀ s ∈ Set.Ioc (0 : ℝ≥0) T, H i j s ω = Hk k i j s ω) →
      ∀ t ≤ T, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H i j) t ω =
        (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (Hk k i j) t ω :=
    localItoIntegral_congr_on_Iic_event (hB𝒢.coord_isFilteredPreBrownianReal j) (hcB j)
      (hH_loc i j) ((hXk_sol k).locallyBrownianIntegrable_diffusion i j) T
  refine ⟨X, ⟨hX_sm, fun ω ↦ (hX_cont ω).continuousOn, hX_drift, hH_loc, ?_⟩, hX_cont⟩
  filter_upwards [ae_all_iff.mpr fun k ↦ (hXk_sol k).ae_eq_integral,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcongr k i j]
    with ω heq hc t ht i
  let k := k_of ω
  have hξ_eq : ξk k ω = ξ ω := by
    dsimp only [ξk]; exact ite_eq_left_iff.mpr fun h ↦ absurd (h_mem_k ω) h
  have hX_eq_t : X t ω = Xk k t ω := rfl
  have heq_k := heq k t ht i
  rw [hξ_eq] at heq_k
  rw [hX_eq_t, heq_k]
  have hint_eq : (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Xk k s.toNNReal ω) i) =
      ∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i :=
    setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ rfl
  have hsum_eq : (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
      (fun s ω' ↦ if s ≤ T then σ s (Xk k (min s T) ω') i j else 0) t ω) =
      ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω :=
    Finset.sum_congr rfl fun j _ ↦ (hc k i j (fun _ _ ↦ rfl) t ht).symm
  rw [hint_eq, hsum_eq]

private lemma global_solution_of_forall_on {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    (hex : ∀ N : ℕ, ∃ XN : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB N ξ b σ XN ∧ ∀ ω, Continuous (fun t ↦ XN t ω))
    (huniq : ∀ N : ℕ, ∀ X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB N ξ b σ X₁ → IsLocalStrongItoSDESolutionOn hB N ξ b σ X₂ →
        ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), X₁ t ω = X₂ t ω) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsLocalStrongItoSDESolution hB ξ b σ X := by
  classical
  let 𝒢 := ℱ.ambientNullAugmentation P
  choose XN hXN_sol hXN_cont using hex
  have h_agree (N M : ℕ) (hNM : N ≤ M) :
      ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), XN N t ω = XN M t ω :=
    huniq N (XN N) (XN M) (hXN_sol N)
      (isLocalStrongItoSDESolutionOn_mono_time hcB (Nat.cast_le.mpr hNM) (hXN_sol M))
  have hae_all : ∀ᵐ ω ∂P, ∀ N M : ℕ, N ≤ M → ∀ t ≤ (N : ℝ≥0), XN N t ω = XN M t ω :=
    ae_all_iff.mpr fun N : ℕ ↦ ae_all_iff.mpr fun M : ℕ ↦ by
      by_cases hNM : N ≤ M
      · exact (h_agree N M hNM).mono fun ω hω _ ↦ hω
      · exact .of_forall fun _ h ↦ absurd h hNM
  obtain ⟨N_bad, hN_sub, hN_meas, hN_null⟩ :=
    MeasureTheory.exists_measurable_superset_of_null (ae_iff.mp hae_all)
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun t ω ↦
    if ω ∈ N_bad then 0 else XN (Nat.ceil (t : ℝ)) t ω
  have hX_ad : StronglyAdapted 𝒢 X := fun t ↦ by
    let : MeasurableSpace Ω := 𝒢 t
    exact stronglyMeasurable_const.ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
      ((hXN_sol (Nat.ceil (t : ℝ))).stronglyMeasurable
        (NNReal.coe_le_coe.mp (Nat.le_ceil (t : ℝ))))
  have hX_cont (ω : Ω) : Continuous (fun t ↦ X t ω) := by
    by_cases hω : ω ∈ N_bad
    · simp only [X, hω, ↓reduceIte]; exact continuous_const
    · have hgood : ∀ N M : ℕ, N ≤ M → ∀ t ≤ (N : ℝ≥0), XN N t ω = XN M t ω := by
        by_contra h
        exact hω (hN_sub h)
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      let M : ℕ := Nat.floor (t : ℝ) + 1
      have htM : t < (M : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]
        dsimp only [M]; push_cast
        exact Nat.lt_floor_add_one (t : ℝ)
      have h_ev : (fun s ↦ X s ω) =ᶠ[𝓝 t] fun s ↦ XN M s ω := by
        filter_upwards [eventually_lt_nhds htM] with s hs
        have hceil : Nat.ceil (s : ℝ) ≤ M := by
          rw [Nat.ceil_le]
          exact NNReal.coe_le_coe.mpr hs.le
        have hs_le : s ≤ ((Nat.ceil (s : ℝ) : ℕ) : ℝ≥0) :=
          NNReal.coe_le_coe.mp (Nat.le_ceil (s : ℝ))
        simp only [X, hω, ↓reduceIte]
        exact hgood (Nat.ceil (s : ℝ)) M hceil s hs_le
      exact (hXN_cont M ω).continuousAt.congr h_ev.symm
  have h_eq_N (N : ℕ) {ω : Ω} (hω : ω ∉ N_bad) {t : ℝ≥0} (ht : t ≤ N) :
      X t ω = XN N t ω := by
    have hgood : ∀ N' M' : ℕ, N' ≤ M' → ∀ s ≤ (N' : ℝ≥0), XN N' s ω = XN M' s ω := by
      by_contra h
      exact hω (hN_sub h)
    have hceil : Nat.ceil (t : ℝ) ≤ N := Nat.ceil_le.mpr (NNReal.coe_le_coe.mp ht)
    have ht_le : t ≤ ((Nat.ceil (t : ℝ) : ℕ) : ℝ≥0) :=
      NNReal.coe_le_coe.mp (Nat.le_ceil (t : ℝ))
    simp only [X, hω, ↓reduceIte]
    exact hgood (Nat.ceil (t : ℝ)) N hceil t ht_le
  have hN (N : ℕ) : IsLocalStrongItoSDESolutionOn hB N ξ b σ X := by
    have hσ_pred (i : ι) (j : κ) : IsStronglyPredictable 𝒢
        (fun s ω ↦ if s ≤ (N : ℝ≥0) then σ s (X (min s N) ω) i j else 0) := by
      let cBad : ℝ≥0 → Ω → ℝ := fun _ ω ↦ if ω ∈ N_bad then 1 else 0
      have hcBad_ad : StronglyAdapted 𝒢 cBad := fun t ↦ by
        let : MeasurableSpace Ω := 𝒢 t
        exact stronglyMeasurable_const.ite
          (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
          stronglyMeasurable_const
      have hcBad : IsStronglyPredictable 𝒢 cBad :=
        hcBad_ad.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
      let cGood : ℝ≥0 → Ω → ℝ := fun _ ω ↦ if ω ∈ N_bad then 0 else 1
      have hcGood_ad : StronglyAdapted 𝒢 cGood := fun t ↦ by
        let : MeasurableSpace Ω := 𝒢 t
        exact stronglyMeasurable_const.ite
          (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
          stronglyMeasurable_const
      have hcGood : IsStronglyPredictable 𝒢 cGood :=
        hcGood_ad.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
      let h0 : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ (N : ℝ≥0) then σ s 0 i j else 0
      have hh0_base : IsStronglyPredictable 𝒢 (fun s _ ↦ σ s 0 i j) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
        exact (hσ_meas 0 i j).stronglyMeasurable.comp_measurable 𝒢.measurable_fst_predictable
      have hh0 : IsStronglyPredictable 𝒢 h0 := IsStronglyPredictable.ite_le_const hh0_base N
      have hcomb := (hcBad.mul hh0).add
        (hcGood.mul ((hXN_sol N).locallyBrownianIntegrable_diffusion i j).isStronglyPredictable)
      have heq : (fun s ω ↦ if s ≤ (N : ℝ≥0) then σ s (X (min s N) ω) i j else 0) =
          fun s ω ↦ cBad s ω * h0 s ω +
            cGood s ω * (if s ≤ (N : ℝ≥0) then σ s (XN N (min s N) ω) i j else 0) := by
        ext s ω
        by_cases hω : ω ∈ N_bad
        · simp only [cBad, cGood, h0, hω, ↓reduceIte, one_mul, zero_mul, add_zero, X]
        · simp only [cBad, cGood, h0, hω, ↓reduceIte, zero_mul, zero_add, one_mul,
            h_eq_N N hω (min_le_right s N)]
      rwa [heq]
    refine (hXN_sol N).congr hcB .rfl (fun t _ ↦ hX_ad t) (fun ω ↦ (hX_cont ω).continuousOn)
      hσ_pred ?_
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω t ht
    exact (h_eq_N N hω ht).symm
  exact ⟨X, isLocalStrongItoSDESolution_of_forall_on hcB hX_ad hX_cont hN⟩

private lemma stopped_diff_eq_of_eq_on_ball
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ₁ σ₂ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX₁ : IsLocalStrongItoSDESolutionOn hB T ξ b₁ σ₁ X₁)
    (hX₂ : IsLocalStrongItoSDESolutionOn hB T ξ b₂ σ₂ X₂)
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)
    (hb_eq : ∀ t ≤ T, ∀ x, ‖x‖ ≤ r → b₁ t x = b₂ t x)
    (hσ_eq : ∀ t ≤ T, ∀ x, ‖x‖ ≤ r → ∀ i j, σ₁ t x i j = σ₂ t x i j)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖b₁ t x - b₁ t y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ∑ i : ι, ∑ j : κ, (σ₁ t x i j - σ₁ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      let Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω' ↦ X₁ (min s T) ω'
      let Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω' ↦ X₂ (min s T) ω'
      let τ := fun ω' ↦ Function.hittingAfter (fun s ↦ max ‖Y₁ s ω'‖ ‖Y₂ s ω'‖)
        (Metric.ball (0 : ℝ) r)ᶜ 0
      stoppedProcess Y₁ τ t ω = stoppedProcess Y₂ τ t ω := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  let Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X₁ (min s T) ω
  let Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X₂ (min s T) ω
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ max ‖Y₁ s ω‖ ‖Y₂ s ω‖
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) r)ᶜ 0
  have hY₁_ad : StronglyAdapted 𝒢 Y₁ := fun t ↦
    (hX₁.stronglyMeasurable (min_le_right t T)).mono (𝒢.mono (min_le_left t T))
  have hY₂_ad : StronglyAdapted 𝒢 Y₂ := fun t ↦
    (hX₂.stronglyMeasurable (min_le_right t T)).mono (𝒢.mono (min_le_left t T))
  have hY₁_cont (ω : Ω) : Continuous (fun t ↦ Y₁ t ω) :=
    (hX₁.continuousOn_path ω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t T
  have hY₂_cont (ω : Ω) : Continuous (fun t ↦ Y₂ t ω) :=
    (hX₂.continuousOn_path ω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t T
  have hZ_ad : Adapted 𝒢 Z := fun t ↦
    (hY₁_ad t).norm.measurable.max (hY₂_ad t).norm.measurable
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z t ω) :=
    (continuous_norm.comp (hY₁_cont ω)).max (continuous_norm.comp (hY₂_cont ω))
  have hτ : IsStoppingTime 𝒢 τ :=
    hZ_ad.isStoppingTime_hittingAfter_compl_of_isOpen hZ_cont Metric.isOpen_ball 0
  let Δ : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun t ω ↦ stoppedProcess Y₁ τ t ω - stoppedProcess Y₂ τ t ω
  have hΔ_ad : StronglyAdapted 𝒢 Δ := fun t ↦
    (((hY₁_ad.isStronglyProgressive_of_isRightContinuous
        (fun ω ↦ (hY₁_cont ω).isRightContinuous)).stoppedProcess hτ).stronglyAdapted t).sub
      (((hY₂_ad.isStronglyProgressive_of_isRightContinuous
        (fun ω ↦ (hY₂_cont ω).isRightContinuous)).stoppedProcess hτ).stronglyAdapted t)
  have hΔ_cont (ω : Ω) : Continuous (fun t ↦ Δ t ω) :=
    (continuous_stoppedProcess (hY₁_cont ω) τ).sub (continuous_stoppedProcess (hY₂_cont ω) τ)
  have hZ_nn (t : ℝ≥0) (ω : Ω) : 0 ≤ Z t ω := le_max_of_le_left (norm_nonneg _)
  have hY_bd {u : ℝ≥0} {ω : Ω} (hu : (u : WithTop ℝ≥0) ≤ τ ω) (hpos : (0 : WithTop ℝ≥0) < τ ω) :
      ‖Y₁ u ω‖ ≤ r ∧ ‖Y₂ u ω‖ ≤ r := by
    have hZle := hittingAfter_ball_norm_le (hZ_cont ω) (fun t ↦ hZ_nn t ω) hu hpos
    exact ⟨(le_max_left _ _).trans hZle, (le_max_right _ _).trans hZle⟩
  have hΔ_bd_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖Δ t ω‖ ≤ 2 * r := by
    filter_upwards [hX₁.eval_zero_ae_eq hcB, hX₂.eval_zero_ae_eq hcB] with ω h01 h02 t
    rcases eq_or_lt_of_le (zero_le : (0 : WithTop ℝ≥0) ≤ τ ω) with h0 | hpos
    · have hτ0 : τ ω = 0 := h0.symm
      have hmin : (min (t : WithTop ℝ≥0) (τ ω)).untopA = 0 := by
        rw [hτ0, min_eq_right (zero_le : (0 : WithTop ℝ≥0) ≤ t)]; rfl
      have hΔ0 : Δ t ω = 0 := by
        dsimp only [Δ]
        rw [stoppedProcess_apply, stoppedProcess_apply, hmin]
        dsimp only [Y₁, Y₂]
        rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), h01, h02, sub_self]
      rw [hΔ0, norm_zero]; exact mul_nonneg (by norm_num) (by linarith only [hr])
    · let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
      have huτ : (u : WithTop ℝ≥0) ≤ τ ω := (coe_min_untopA' t (τ ω)).symm ▸ min_le_right _ _
      obtain ⟨h1, h2⟩ := hY_bd huτ hpos
      dsimp only [Δ]
      rw [stoppedProcess_apply, stoppedProcess_apply]
      exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hΔ_sup : HasContinuousSupMoment 𝒢 P T 2 Δ :=
    hasContinuousSupMoment_of_continuous_ae_bdd T hΔ_ad hΔ_cont (memLp_const (2 * r))
      (hΔ_bd_ae.mono fun ω hω t _ ↦ hω t)
  let H₁ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ₁ s (Y₁ s ω) i j else 0
  let H₂ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ₂ s (Y₂ s ω) i j else 0
  let Hτ₁ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H₁ i j s ω else 0
  let Hτ₂ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H₂ i j s ω else 0
  let ΔH : ι → κ → ℝ≥0 → Ω → ℝ := fun i j s ω ↦ Hτ₁ i j s ω - Hτ₂ i j s ω
  have hH₁_loc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H₁ i j) :=
    hX₁.locallyBrownianIntegrable_diffusion i j
  have hH₂_loc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H₂ i j) :=
    hX₂.locallyBrownianIntegrable_diffusion i j
  have hΔH_pt (s : ℝ≥0) (hs0 : 0 < s) (ω : Ω) :
      ∑ i : ι, ∑ j : κ, (ΔH i j s ω) ^ 2 ≤ L ^ 2 * ‖Δ s ω‖ ^ 2 ∧
        ∀ i j, |ΔH i j s ω| ≤ L * (2 * r) := by
    by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
    · by_cases hsT : s ≤ T
      · have hpos : (0 : WithTop ℝ≥0) < τ ω :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs0) hsτ
        obtain ⟨h1, h2⟩ := hY_bd hsτ hpos
        have hY_eq₁ : Y₁ s ω = stoppedProcess Y₁ τ s ω := (stoppedProcess_eq_of_le hsτ).symm
        have hY_eq₂ : Y₂ s ω = stoppedProcess Y₂ τ s ω := (stoppedProcess_eq_of_le hsτ).symm
        have hlip := hσ_lip s hsT (Y₁ s ω) (Y₂ s ω) h1 h2
        have hsum_le : ∑ i : ι, ∑ j : κ, (ΔH i j s ω) ^ 2 ≤ L ^ 2 * ‖Δ s ω‖ ^ 2 := by
          have heq (i : ι) (j : κ) :
              ΔH i j s ω = σ₁ s (Y₁ s ω) i j - σ₁ s (Y₂ s ω) i j := by
            simp only [ΔH, Hτ₁, Hτ₂, H₁, H₂, hsτ, hsT, ↓reduceIte,
              hσ_eq s hsT (Y₂ s ω) h2 i j]
          simp_rw [heq]
          rwa [show Y₁ s ω - Y₂ s ω = Δ s ω from by dsimp [Δ]; rw [hY_eq₁, hY_eq₂]] at hlip
        have hΔ_s : ‖Δ s ω‖ ≤ 2 * r := by
          rw [show Δ s ω = Y₁ s ω - Y₂ s ω from by dsimp [Δ]; rw [hY_eq₁, hY_eq₂]]
          exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
        refine ⟨hsum_le, fun i j ↦ ?_⟩
        have hsq_ij : (ΔH i j s ω) ^ 2 ≤ (L * (2 * r)) ^ 2 := by
          have h1s : (ΔH i j s ω) ^ 2 ≤ ∑ j' : κ, (ΔH i j' s ω) ^ 2 :=
            Finset.single_le_sum (fun j' _ ↦ sq_nonneg (ΔH i j' s ω)) (Finset.mem_univ j)
          have h2s : ∑ j' : κ, (ΔH i j' s ω) ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (ΔH i' j' s ω) ^ 2 :=
            Finset.single_le_sum
              (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (ΔH i' j' s ω))
              (Finset.mem_univ i)
          have h3s : L ^ 2 * ‖Δ s ω‖ ^ 2 ≤ (L * (2 * r)) ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hΔ_s 2) (sq_nonneg _)
          exact (h1s.trans h2s).trans (hsum_le.trans h3s)
        have hr_nn : 0 ≤ L * (2 * r) := mul_nonneg hL (by linarith only [hr])
        rwa [← abs_of_nonneg hr_nn, ← sq_le_sq]
      · have h0 (i : ι) (j : κ) : ΔH i j s ω = 0 := by
          simp only [ΔH, Hτ₁, Hτ₂, H₁, H₂, hsT, ↓reduceIte, ite_self, sub_self]
        simp [h0, mul_nonneg (sq_nonneg L) (sq_nonneg _),
          mul_nonneg hL (by linarith only [hr] : 0 ≤ 2 * r)]
    · have h0 (i : ι) (j : κ) : ΔH i j s ω = 0 := by
        simp only [ΔH, Hτ₁, Hτ₂, hsτ, ↓reduceIte, sub_self]
      simp [h0, mul_nonneg (sq_nonneg L) (sq_nonneg _),
        mul_nonneg hL (by linarith only [hr] : 0 ≤ 2 * r)]
  have hΔH_bi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P (ΔH i j) := by
    have hpred : IsStronglyPredictable 𝒢 (ΔH i j) :=
      ((hH₁_loc i j).ite_le hτ).isStronglyPredictable.sub
        ((hH₂_loc i j).ite_le hτ).isStronglyPredictable
    refine ⟨hpred, fun R ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)) := ⟨by simp⟩
    have hconst : MemLp (fun _ : ℝ≥0 × Ω ↦ L * (2 * r)) 2
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) := memLp_const _
    have hsm : AEStronglyMeasurable (Function.uncurry (ΔH i j))
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) :=
      (hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable
    refine hconst.mono hsm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with ⟨s, ω⟩ hs
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hL (by linarith only [hr]))]
    exact (hΔH_pt s hs.1 ω).2 i j
  have hstop₁ (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).stoppedProcess_localItoIntegral_indist (hcB j)
      (hH₁_loc i j) hτ
  have hstop₂ (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).stoppedProcess_localItoIntegral_indist (hcB j)
      (hH₂_loc i j) hτ
  have hsub_ind (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist (hcB j)
      ((hH₁_loc i j).ite_le hτ) ((hH₂_loc i j).ite_le hτ)
  have hito_ind (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist (hcB j)
      (hΔH_bi i j)
  have hΔ_bound : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖Δ t ω‖ ≤ (0 : ℝ) + (∫ s in Set.Icc (0 : ℝ) t, 0 + L * ‖Δ s.toNNReal ω‖) +
        ‖WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω)‖ := by
    filter_upwards [hX₁.ae_eq_integral, hX₂.ae_eq_integral, hX₁.ae_integrableOn_drift,
      hX₂.ae_integrableOn_drift,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hstop₁ i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hstop₂ i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsub_ind i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hito_ind i j]
      with ω h1 h2 hb1 hb2 hs1 hs2 hsub hito t ht
    let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
    have hut : u ≤ t := WithTop.coe_le_coe.mp ((coe_min_untopA' t (τ ω)).symm ▸ min_le_left _ _)
    have huT : u ≤ T := hut.trans ht
    have hsub_cc : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hsub_u : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT)
    have hb1_t := hb1.mono_set hsub_cc
    have hb2_t := hb2.mono_set hsub_cc
    have hb1_u := hb1.mono_set hsub_u
    have hb2_u := hb2.mono_set hsub_u
    let g : ℝ → EuclideanSpace ℝ ι := fun s ↦
      if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
        b₁ s.toNNReal (Y₁ s.toNNReal ω) - b₂ s.toNNReal (Y₂ s.toNNReal ω) else 0
    have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) t) := by
      have hm_set : MeasurableSet {s : ℝ | 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω} :=
        (measurableSet_lt measurable_const continuous_real_toNNReal.measurable).inter
          (measurableSet_le
            (WithTop.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)
            measurable_const)
      have hb1_y : IntegrableOn (fun s : ℝ ↦ b₁ s.toNNReal (Y₁ s.toNNReal ω)) (Set.Icc (0 : ℝ) t) :=
        hb1_t.congr_fun (fun s hs ↦ by
          simp [Y₁, Real.toNNReal_le_iff_le_coe.mpr (hsub_cc hs).2]) measurableSet_Icc
      have hb2_y : IntegrableOn (fun s : ℝ ↦ b₂ s.toNNReal (Y₂ s.toNNReal ω)) (Set.Icc (0 : ℝ) t) :=
        hb2_t.congr_fun (fun s hs ↦ by
          simp [Y₂, Real.toNNReal_le_iff_le_coe.mpr (hsub_cc hs).2]) measurableSet_Icc
      refine (hb1_y.sub hb2_y).indicator hm_set |>.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      dsimp only [g, Pi.sub_apply]
      by_cases hc : s ∈ {s : ℝ | 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω}
      · have hc' : 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := hc
        rw [Set.indicator_of_mem hc]; exact (ite_eq_left_iff.mpr fun hn ↦ absurd hc' hn).symm
      · have hc' : ¬(0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω) := hc
        rw [Set.indicator_of_notMem hc]; exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp hc').symm
    let Vω : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω)
    have hΔ_vec : Δ t ω = (∫ s in Set.Icc (0 : ℝ) t, g s) + Vω := by
      ext i
      dsimp only [Δ, Vω]
      rw [stoppedProcess_apply, stoppedProcess_apply]
      dsimp only [Y₁, Y₂]
      rw [min_eq_left huT]
      change (X₁ u ω i) - (X₂ u ω i) =
        ((∫ s in Set.Icc (0 : ℝ) t, g s) i) + indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω
      rw [h1 u huT i, h2 u huT i]
      have hcoord_g : (∫ s in Set.Icc (0 : ℝ) t, g s) i =
          (∫ s in Set.Icc (0 : ℝ) u, b₁ s.toNNReal (X₁ s.toNNReal ω) i) -
            (∫ s in Set.Icc (0 : ℝ) u, b₂ s.toNNReal (X₂ s.toNNReal ω) i) := by
        change (EuclideanSpace.proj i) (∫ s in Set.Icc (0 : ℝ) t, g s) = _
        rw [(ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hg_int).symm]
        have hsub_proj :
            (∫ s in Set.Icc (0 : ℝ) u, b₁ s.toNNReal (X₁ s.toNNReal ω) i) -
              (∫ s in Set.Icc (0 : ℝ) u, b₂ s.toNNReal (X₂ s.toNNReal ω) i) =
              ∫ s in Set.Icc (0 : ℝ) u,
                (b₁ s.toNNReal (Y₁ s.toNNReal ω) i - b₂ s.toNNReal (Y₂ s.toNNReal ω) i) := by
          let L' : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
          change (∫ s in Set.Icc (0 : ℝ) u, L' (b₁ s.toNNReal (X₁ s.toNNReal ω))) -
              (∫ s in Set.Icc (0 : ℝ) u, L' (b₂ s.toNNReal (X₂ s.toNNReal ω))) = _
          rw [← integral_sub (L'.integrable_comp hb1_u) (L'.integrable_comp hb2_u)]
          refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub_u hs).2
          dsimp only [L', Y₁, Y₂]
          simp [hsT]
        rw [hsub_proj, setIntegral_stopped_ite_eq' _ t (τ ω)]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        dsimp only [g]
        split_ifs <;> simp
      have hsum_ito :
          (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) u ω) -
            (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) u ω) =
            indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω := by
        rw [indepMultiIto_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hst1 : (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) u ω =
            (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (Hτ₁ i j) t ω := by
          have hs1_t := hs1 i j t
          rw [stoppedProcess_apply] at hs1_t
          exact hs1_t
        have hst2 : (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) u ω =
            (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (Hτ₂ i j) t ω := by
          have hs2_t := hs2 i j t
          rw [stoppedProcess_apply] at hs2_t
          exact hs2_t
        have hsub_t := hsub i j t
        have hito_t := hito i j t
        dsimp only [Pi.sub_apply] at hsub_t
        rw [hst1, hst2, ← hsub_t]
        exact hito_t
      have hcongr_sum1 :
          (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ if s ≤ T then σ₁ s (X₁ (min s T) ω') i j else 0) u ω) =
            ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) u ω := rfl
      have hcongr_sum2 :
          (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ if s ≤ T then σ₂ s (X₂ (min s T) ω') i j else 0) u ω) =
            ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) u ω := rfl
      rw [hcongr_sum1, hcongr_sum2]
      linarith only [hcoord_g, hsum_ito]
    have hnorm_g :
        ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ≤
          ∫ s in Set.Icc (0 : ℝ) t, 0 + L * ‖Δ s.toNNReal ω‖ := by
      have hΔ_int : IntegrableOn (fun s : ℝ ↦ 0 + L * ‖Δ s.toNNReal ω‖) (Set.Icc (0 : ℝ) t) :=
        ((continuousOn_const.add (continuousOn_const.mul ((continuous_norm.comp
          (hΔ_cont ω)).comp_continuousOn continuous_real_toNNReal.continuousOn))).integrableOn_Icc)
      refine setIntegral_mono_on hg_int.norm hΔ_int measurableSet_Icc fun s hs ↦ ?_
      dsimp only [g]
      split_ifs with hcond
      · have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
        have hpos : (0 : WithTop ℝ≥0) < τ ω :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hcond.1) hcond.2
        obtain ⟨hb1_r, hb2_r⟩ := hY_bd hcond.2 hpos
        have hb_s := hb_eq s.toNNReal hsT (Y₂ s.toNNReal ω) hb2_r
        have hlip := hb_lip s.toNNReal hsT (Y₁ s.toNNReal ω) (Y₂ s.toNNReal ω) hb1_r hb2_r
        have hΔ_eq_s : Y₁ s.toNNReal ω - Y₂ s.toNNReal ω = Δ s.toNNReal ω := by
          dsimp [Δ]; rw [stoppedProcess_eq_of_le hcond.2, stoppedProcess_eq_of_le hcond.2]
        rw [hb_s, hΔ_eq_s] at hlip
        linarith only [hlip]
      · rw [norm_zero, zero_add]; exact mul_nonneg hL (norm_nonneg _)
    calc ‖Δ t ω‖ = ‖(∫ s in Set.Icc (0 : ℝ) t, g s) + Vω‖ := by rw [hΔ_vec]
      _ ≤ ‖∫ s in Set.Icc (0 : ℝ) t, g s‖ + ‖Vω‖ := norm_add_le _ _
      _ ≤ (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) + ‖Vω‖ := by
            gcongr; exact norm_integral_le_integral_norm _
      _ ≤ (0 : ℝ) + (∫ s in Set.Icc (0 : ℝ) t, 0 + L * ‖Δ s.toNNReal ω‖) + ‖Vω‖ := by
            linarith only [hnorm_g]
  have hgron := integral_sq_sSup_le_of_ito_bound hB𝒢 hcB hΔ_sup (fun i j ↦ hΔH_bi i j)
    (MemLp.zero : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P) (.of_forall fun _ ↦ le_rfl)
    le_rfl hL le_rfl (sq_nonneg L) hΔ_bound
    (.of_forall fun ω s hs0 _ ↦ by simpa using (hΔH_pt s hs0 ω).1)
  have hzero_int : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 ∂P = 0 := by
    have hnn : 0 ≤ ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hle0 : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤ 0 := by
      simpa using hgron
    linarith only [hnn, hle0]
  have hae0 : (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hΔ_sup.memLp_sSup_norm.integrable_sq).mp
      hzero_int
  filter_upwards [hae0] with ω hω t ht
  have hsq0 : (sSup ((fun r' : ℝ≥0 ↦ ‖Δ r' ω‖) '' Set.Iic T)) ^ 2 = 0 := hω
  have hsup0 : sSup ((fun r' : ℝ≥0 ↦ ‖Δ r' ω‖) '' Set.Iic T) = 0 := sq_eq_zero_iff.mp hsq0
  have hle0 : ‖Δ t ω‖ ≤ 0 := hsup0 ▸ norm_le_sSup_image_Iic_of_le ht (hΔ_cont ω).continuousOn
  have hΔ_eq0 : Δ t ω = 0 := norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  exact sub_eq_zero.mp hΔ_eq0

end Helpers

/-! ### Finite-Horizon and Global Lipschitz Well-Posedness for Arbitrary Initial Data -/

section GlobalLipschitz

/-- **Finite-horizon existence for arbitrary initial data**: drops the `MemLp ξ 2 P` hypothesis
from `exists_strongItoSDESolutionOn_of_lipschitz` via `A_k = {ω | k ≤ ‖ξ ω‖ < k + 1}`
partitioning and pathwise `localItoIntegral` locality. -/
theorem exists_strongItoSDESolutionOn_of_lipschitz_initial
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb0 : ∀ t ≤ T, ‖b t 0‖ ≤ C₀)
    (hσ0 : ∀ t ≤ T, ∑ i : ι, ∑ j : κ, (σ t 0 i j) ^ 2 ≤ C₀ ^ 2)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y,
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB T ξ b σ X ∧ ∀ ω, Continuous (fun t ↦ X t ω) := by
  refine patch_solutions_of_memLp_builder hB hcB hξ_sm fun ξ' hξ'_sm hξ'_lp ↦ ?_
  obtain ⟨X', hX'_sol, _, hX'_cont⟩ :=
    exists_strongItoSDESolutionOn_of_lipschitz hB hcB T hξ'_sm hξ'_lp hb_meas hσ_meas
      ⟨C₀, hC₀, hb0⟩ ⟨C₀, hC₀, hσ0⟩ hC₁ hC₂ hb_lip hσ_lip
  exact ⟨X', hX'_sol, hX'_cont⟩

/-- **Finite-horizon strong well-posedness** under Lipschitz continuity and boundedness at the
origin on `[0, T]` with arbitrary `(ℱ.ambientNullAugmentation P) 0`-measurable initial data. -/
theorem existsUnique_strongItoSDESolutionOn_of_lipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb0 : ∀ t ≤ T, ‖b t 0‖ ≤ C₀)
    (hσ0 : ∀ t ≤ T, ∑ i : ι, ∑ j : κ, (σ t 0 i j) ^ 2 ≤ C₀ ^ 2)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y,
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB T ξ b σ X ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      ∀ X', IsLocalStrongItoSDESolutionOn hB T ξ b σ X' → ∀ᵐ ω ∂P, ∀ t ≤ T, X' t ω = X t ω := by
  obtain ⟨X, hX_sol, hX_cont⟩ :=
    exists_strongItoSDESolutionOn_of_lipschitz_initial hB hcB hξ_sm hb_meas hσ_meas
      hC₀ hC₁ hC₂ hb0 hσ0 hb_lip hσ_lip
  refine ⟨X, hX_sol, hX_cont, fun X' hX' ↦ ?_⟩
  exact pathwise_unique_on_of_lipschitz hB hcB hX' hX_sol .rfl hC₁ hC₂ hb_lip hσ_lip

/-- **Global-in-time existence of strong solutions** to `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`
under measurable time dependence, horizon-wise boundedness at `0`, and horizon-wise Lipschitz
continuity, for arbitrary `(ℱ.ambientNullAugmentation P) 0`-measurable initial data `ξ`. -/
theorem exists_strongItoSDESolution_of_lipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    (h_lip : ∀ T : ℝ≥0, ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ t ≤ T, ‖b t 0‖ ≤ C₀) ∧
      (∀ t ≤ T, ∑ i : ι, ∑ j : κ, (σ t 0 i j) ^ 2 ≤ C₀ ^ 2) ∧
      (∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖) ∧
      (∀ t ≤ T, ∀ x y,
        ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsLocalStrongItoSDESolution hB ξ b σ X := by
  refine global_solution_of_forall_on hB hcB hσ_meas (fun N ↦ ?_) (fun N X₁ X₂ hX₁ hX₂ ↦ ?_)
  · obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hb0, hσ0, hb_lip, hσ_lip⟩ := h_lip N
    exact exists_strongItoSDESolutionOn_of_lipschitz_initial hB hcB hξ_sm hb_meas hσ_meas
      hC₀ hC₁ hC₂ hb0 hσ0 hb_lip hσ_lip
  · obtain ⟨_, C₁, C₂, _, hC₁, hC₂, _, _, hb_lip, hσ_lip⟩ := h_lip N
    exact pathwise_unique_on_of_lipschitz hB hcB hX₁ hX₂ .rfl hC₁ hC₂ hb_lip hσ_lip

/-- **Global-in-time existence and pathwise uniqueness** for multidimensional Itô SDEs under
horizon-wise global Lipschitz continuity and origin boundedness. -/
theorem existsUnique_strongItoSDESolution_of_lipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    (h_lip : ∀ T : ℝ≥0, ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ t ≤ T, ‖b t 0‖ ≤ C₀) ∧
      (∀ t ≤ T, ∑ i : ι, ∑ j : κ, (σ t 0 i j) ^ 2 ≤ C₀ ^ 2) ∧
      (∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖) ∧
      (∀ t ≤ T, ∀ x y,
        ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolution hB ξ b σ X ∧
      ∀ X', IsLocalStrongItoSDESolution hB ξ b σ X' → X' ≡ᵐ[P] X := by
  obtain ⟨X, hX⟩ := exists_strongItoSDESolution_of_lipschitz hB hcB hξ_sm hb_meas hσ_meas h_lip
  refine ⟨X, hX, fun X' hX' ↦ ?_⟩
  refine pathwise_unique_of_localLipschitz hB hcB hX' hX .rfl fun T r hr ↦ ?_
  obtain ⟨_, C₁, C₂, _, hC₁, hC₂, _, _, hb_lip, hσ_lip⟩ := h_lip T
  exact ⟨max C₁ C₂, le_max_of_le_left hC₁, fun t ht x y _ _ ↦
    ⟨(hb_lip t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
     (hσ_lip t ht x y).trans (mul_le_mul_of_nonneg_right
       (pow_le_pow_left₀ hC₂ (le_max_right _ _) 2) (sq_nonneg _))⟩⟩

end GlobalLipschitz

/-! ### Local Lipschitz + Linear Growth Global Well-Posedness -/

section LocalLipschitzLinearGrowth

private lemma exists_strongItoSDESolutionOn_of_localLipschitz_linearGrowth_memLp
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hξ_lp : MemLp ξ 2 P)
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    {K : ℝ} (hK : 0 ≤ K)
    (hb_growth : ∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖))
    (hσ_growth : ∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2)
    (hb_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖b t x - b t y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB T ξ b σ X ∧ ∀ ω, Continuous (fun t ↦ X t ω) := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  let r_k : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  have hr_ge1 (k : ℕ) : (1 : ℝ) ≤ r_k k := one_le_pow₀ (by norm_num)
  have hr_nn (k : ℕ) : 0 ≤ r_k k := by positivity
  let bk : ℕ → ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun k t x ↦ b t (clampBall (r_k k) x)
  let σk : ℕ → ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ :=
    fun k t x i j ↦ σ t (clampBall (r_k k) x) i j
  have hXk_exists (k : ℕ) : ∃ Xk : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB T ξ (bk k) (σk k) Xk ∧
      HasContinuousSupMoment 𝒢 P T 2 Xk ∧
      (∀ ω, Continuous (fun t ↦ Xk t ω)) ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Xk t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤
        (3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * K ^ 2 * (T : ℝ) * ((T : ℝ) + 4)) *
          Real.exp (6 * K ^ 2 * ((T : ℝ) + 4) * (T : ℝ)) := by
    obtain ⟨L₁, hL₁, hL₁_lip⟩ := hb_lip (r_k k) (hr_nn k)
    obtain ⟨L₂, hL₂, hL₂_lip⟩ := hσ_lip (r_k k) (hr_nn k)
    have hclamp0 : clampBall (r_k k) (0 : EuclideanSpace ℝ ι) = 0 :=
      clampBall_eq_self (by rw [norm_zero]; exact hr_nn k)
    have hb0 : ∀ t ≤ T, ‖bk k t 0‖ ≤ K := fun t ht ↦ by
      dsimp only [bk]; rw [hclamp0]; simpa using hb_growth t ht 0
    have hσ0 : ∀ t ≤ T, ∑ i : ι, ∑ j : κ, (σk k t 0 i j) ^ 2 ≤ K ^ 2 := fun t ht ↦ by
      dsimp only [σk]; rw [hclamp0]; simpa using hσ_growth t ht 0
    have hbk_lip : ∀ t ≤ T, ∀ x y, ‖bk k t x - bk k t y‖ ≤ L₁ * ‖x - y‖ := fun t ht x y ↦
      (hL₁_lip t ht (clampBall (r_k k) x) (clampBall (r_k k) y)
        (norm_clampBall_le (hr_nn k) x) (norm_clampBall_le (hr_nn k) y)).trans
        (mul_le_mul_of_nonneg_left (norm_clampBall_sub_le (hr_nn k) x y) hL₁)
    have hσk_lip : ∀ t ≤ T, ∀ x y,
        ∑ i : ι, ∑ j : κ, (σk k t x i j - σk k t y i j) ^ 2 ≤ L₂ ^ 2 * ‖x - y‖ ^ 2 :=
      fun t ht x y ↦
        (hL₂_lip t ht (clampBall (r_k k) x) (clampBall (r_k k) y)
          (norm_clampBall_le (hr_nn k) x) (norm_clampBall_le (hr_nn k) y)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_clampBall_sub_le (hr_nn k) x y) 2)
            (sq_nonneg L₂))
    obtain ⟨Xk, hXk_sol, _, hXk_cont⟩ := exists_strongItoSDESolutionOn_of_lipschitz
      hB hcB T hξ_sm hξ_lp (fun x ↦ hb_meas (clampBall (r_k k) x))
      (fun x i j ↦ hσ_meas (clampBall (r_k k) x) i j)
      ⟨K, hK, hb0⟩ ⟨K, hK, hσ0⟩ hL₁ hL₂ hbk_lip hσk_lip
    have hbk_gr : ∀ t ≤ T, ∀ x, ‖bk k t x‖ ≤ K * (1 + ‖x‖) := fun t ht x ↦
      (hb_growth t ht _).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (norm_clampBall_le_norm (hr_nn k) x) _) hK)
    have hσk_gr : ∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σk k t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2 :=
      fun t ht x ↦ (hσ_growth t ht _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [norm_nonneg (clampBall (r_k k) x)])
          (add_le_add_right (norm_clampBall_le_norm (hr_nn k) x) _) 2)
        (sq_nonneg K))
    have hmom := hasContinuousSupMoment_and_integral_sq_sSup_le hB hcB hXk_sol hξ_lp
      hK hbk_gr hσk_gr
    exact ⟨Xk, hXk_sol, hmom.1, hXk_cont, hmom.2.1⟩
  choose Xk hXk_sol hXk_sup hXk_cont hXk_bd using hXk_exists
  let C_bd : ℝ :=
    (3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * K ^ 2 * (T : ℝ) * ((T : ℝ) + 4)) *
      Real.exp (6 * K ^ 2 * ((T : ℝ) + 4) * (T : ℝ))
  have hC_nn : 0 ≤ C_bd :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (by positivity)) (Real.exp_pos _).le
  let S_k : ℕ → Ω → ℝ := fun k ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Set.Iic T)
  let E_k : ℕ → Set Ω := fun k ↦ {ω : Ω | r_k k ≤ S_k k ω}
  have h_sum_ne : ∑' k : ℕ, P (E_k k) ≠ ⊤ := by
    have h_meas (k : ℕ) : P (E_k k) ≤ ENNReal.ofReal C_bd * (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
      have hSk_meas : Measurable (S_k k) := measurable_sSup_norm_image_Iic (T := T)
        (fun t ht ↦ ((hXk_sol k).stronglyMeasurable ht).mono (𝒢.le t))
        (fun ω ↦ (hXk_cont k ω).continuousOn)
      have hSk2_nn (ω : Ω) : 0 ≤ S_k k ω ^ 2 := sq_nonneg _
      have hsub_E : E_k k ⊆ {ω : Ω | ENNReal.ofReal ((4 : ℝ) ^ k) ≤ ENNReal.ofReal (S_k k ω ^ 2)} :=
        fun ω hω ↦ ENNReal.ofReal_le_ofReal (by
          have hsq := pow_le_pow_left₀ (hr_nn k) hω 2
          rwa [show (r_k k) ^ 2 = (4 : ℝ) ^ k from by
            dsimp only [r_k]; rw [← pow_mul, mul_comm, pow_mul]; norm_num] at hsq)
      have hmk := (measure_mono hsub_E).trans
        (meas_ge_le_lintegral_div (μ := P) (hSk_meas.pow_const 2).ennreal_ofReal.aemeasurable
          (by positivity) ENNReal.ofReal_ne_top)
      have hint_eq : ∫⁻ ω, ENNReal.ofReal (S_k k ω ^ 2) ∂P = ENNReal.ofReal (∫ ω, S_k k ω ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hXk_sup k).memLp_sSup_norm.integrable_sq
          (.of_forall hSk2_nn)).symm
      rw [hint_eq] at hmk
      have hdiv : ENNReal.ofReal (∫ ω, S_k k ω ^ 2 ∂P) / ENNReal.ofReal ((4 : ℝ) ^ k) ≤
          ENNReal.ofReal C_bd / ENNReal.ofReal ((4 : ℝ) ^ k) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hXk_bd k)) _
      refine hmk.trans (hdiv.trans_eq ?_)
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k),
        ← inv_pow, ← one_div, ← ENNReal.ofReal_pow (by positivity)]
    have hgeom : ∑' k : ℕ, ENNReal.ofReal C_bd * (ENNReal.ofReal (1 / 4 : ℝ)) ^ k < ⊤ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (by
        rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one]; norm_num))
    exact ((tsum_le_tsum h_meas).trans_lt hgeom).ne
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, S_k k ω < r_k k :=
    (ae_eventually_notMem h_sum_ne).mono fun ω hω ↦ hω.mono fun k hk ↦ lt_of_not_ge hk
  have h_stop_pair (k m : ℕ) (hkm : k ≤ m) :
      ∀ᵐ ω ∂P, ∀ t ≤ T,
        let Yk := fun s ω' ↦ Xk k (min s T) ω'
        let Ym := fun s ω' ↦ Xk m (min s T) ω'
        let τ := fun ω' ↦ Function.hittingAfter (fun s ↦ max ‖Yk s ω'‖ ‖Ym s ω'‖)
          (Metric.ball (0 : ℝ) (r_k k))ᶜ 0
        stoppedProcess Yk τ t ω = stoppedProcess Ym τ t ω := by
    obtain ⟨L₁, hL₁, hL₁_lip⟩ := hb_lip (r_k k) (hr_nn k)
    obtain ⟨L₂, hL₂, hL₂_lip⟩ := hσ_lip (r_k k) (hr_nn k)
    let L : ℝ := max L₁ L₂
    have hL : 0 ≤ L := le_max_of_le_left hL₁
    have hrk_le : r_k k ≤ r_k m := pow_le_pow_right₀ (by norm_num) hkm
    refine stopped_diff_eq_of_eq_on_ball hB hcB (hXk_sol k) (hXk_sol m) (hr_ge1 k) hL ?_ ?_ ?_ ?_
    · intro t _ x hx
      simp only [bk, clampBall_eq_self hx, clampBall_eq_self (hx.trans hrk_le)]
    · intro t _ x hx i j
      simp only [σk, clampBall_eq_self hx, clampBall_eq_self (hx.trans hrk_le)]
    · intro t ht x y hx hy
      simp only [bk, clampBall_eq_self hx, clampBall_eq_self hy]
      exact (hL₁_lip t ht x y hx hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · intro t ht x y hx hy
      simp only [σk, clampBall_eq_self hx, clampBall_eq_self hy]
      exact (hL₂_lip t ht x y hx hy).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₂ (le_max_right _ _) 2) (sq_nonneg _))
  have hae_stop : ∀ᵐ ω ∂P, ∀ k m : ℕ, k ≤ m → ∀ t ≤ T,
      let Yk := fun s ω' ↦ Xk k (min s T) ω'
      let Ym := fun s ω' ↦ Xk m (min s T) ω'
      let τ := fun ω' ↦ Function.hittingAfter (fun s ↦ max ‖Yk s ω'‖ ‖Ym s ω'‖)
        (Metric.ball (0 : ℝ) (r_k k))ᶜ 0
      stoppedProcess Yk τ t ω = stoppedProcess Ym τ t ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ by
      by_cases hkm : k ≤ m
      · exact (h_stop_pair k m hkm).mono fun ω h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hkm
  have hae_good : ∀ᵐ ω ∂P,
      (∀ᶠ k in atTop, S_k k ω < r_k k) ∧
      (∀ k : ℕ, Xk k 0 ω = ξ ω) ∧
      (∀ k m : ℕ, k ≤ m → ∀ t ≤ T,
        let Yk := fun s ω' ↦ Xk k (min s T) ω'
        let Ym := fun s ω' ↦ Xk m (min s T) ω'
        let τ := fun ω' ↦ Function.hittingAfter (fun s ↦ max ‖Yk s ω'‖ ‖Ym s ω'‖)
          (Metric.ball (0 : ℝ) (r_k k))ᶜ 0
        stoppedProcess Yk τ t ω = stoppedProcess Ym τ t ω) := by
    filter_upwards [hbc, ae_all_iff.mpr fun k ↦ (hXk_sol k).eval_zero_ae_eq hcB, hae_stop]
      with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N_bad, hN_sub, hN_meas, hN_null⟩ :=
    MeasureTheory.exists_measurable_superset_of_null (ae_iff.mp hae_good)
  have h_stab (ω : Ω) (hω : ω ∉ N_bad) :
      ∃ K₀ : ℕ, ‖ξ ω‖ < r_k K₀ ∧ S_k K₀ ω < r_k K₀ ∧
        ∀ m ≥ K₀, ∀ t ≤ T, Xk m t ω = Xk K₀ t ω := by
    have hgood : (∀ᶠ k in atTop, S_k k ω < r_k k) ∧
        (∀ k : ℕ, Xk k 0 ω = ξ ω) ∧
        (∀ k m : ℕ, k ≤ m → ∀ t ≤ T,
          let Yk := fun s ω' ↦ Xk k (min s T) ω'
          let Ym := fun s ω' ↦ Xk m (min s T) ω'
          let τ := fun ω' ↦ Function.hittingAfter (fun s ↦ max ‖Yk s ω'‖ ‖Ym s ω'‖)
            (Metric.ball (0 : ℝ) (r_k k))ᶜ 0
          stoppedProcess Yk τ t ω = stoppedProcess Ym τ t ω) := by
      by_contra h
      exact hω (hN_sub h)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hgood.1
    obtain ⟨K₂, hK₂⟩ := pow_unbounded_of_one_lt ‖ξ ω‖ (by norm_num : (1 : ℝ) < 2)
    let K₀ := max K₁ K₂
    have hK₀_xi : ‖ξ ω‖ < r_k K₀ :=
      hK₂.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    have hK₀_S : S_k K₀ ω < r_k K₀ := hK₁ K₀ (le_max_left _ _)
    refine ⟨K₀, hK₀_xi, hK₀_S, fun m hm t ht ↦ ?_⟩
    let Yk : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω' ↦ Xk K₀ (min s T) ω'
    let Ym : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω' ↦ Xk m (min s T) ω'
    let Zkm : ℝ≥0 → Ω → ℝ := fun s ω' ↦ max ‖Yk s ω'‖ ‖Ym s ω'‖
    let τ : Ω → WithTop ℝ≥0 :=
      fun ω' ↦ Function.hittingAfter (Zkm · ω') (Metric.ball (0 : ℝ) (r_k K₀))ᶜ 0
    have hZ_cont : Continuous (fun s ↦ Zkm s ω) :=
      (continuous_norm.comp ((hXk_cont K₀ ω).comp (continuous_id.min continuous_const))).max
        (continuous_norm.comp ((hXk_cont m ω).comp (continuous_id.min continuous_const)))
    have hT_lt : (T : WithTop ℝ≥0) < τ ω := by
      by_contra hle
      push Not at hle
      have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨u, hτ_val, _, hu_mem⟩ := IsClosed.exists_hittingAfter_eq_of_isRightContinuous
        Metric.isOpen_ball.isClosed_compl hZ_cont.isRightContinuous hne
      have huT : u ≤ T := WithTop.coe_le_coe.mp (hτ_val ▸ hle)
      have hZu_ge : r_k K₀ ≤ Zkm u ω := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu_mem
        rwa [Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _))] at hu_mem
      have hstop_u := hgood.2.2 K₀ m hm u huT
      have hu_le_tau : (u : WithTop ℝ≥0) ≤ τ ω := hτ_val ▸ le_rfl
      dsimp only at hstop_u
      rw [stoppedProcess_eq_of_le hu_le_tau, stoppedProcess_eq_of_le hu_le_tau] at hstop_u
      have hX_eq_u : Xk K₀ u ω = Xk m u ω := by
        simpa [Yk, Ym, min_eq_left huT] using hstop_u
      have hZu_le : Zkm u ω ≤ S_k K₀ ω := by
        simp only [Zkm, Yk, Ym, min_eq_left huT, ← hX_eq_u, max_self]
        exact norm_le_sSup_image_Iic_of_le huT (hXk_cont K₀ ω).continuousOn
      linarith only [hZu_ge, hZu_le, hK₀_S]
    have ht_le_tau : (t : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr ht).trans hT_lt.le
    have hstop_t := hgood.2.2 K₀ m hm t ht
    dsimp only at hstop_t
    rw [stoppedProcess_eq_of_le ht_le_tau, stoppedProcess_eq_of_le ht_le_tau] at hstop_t
    simpa [Yk, Ym, min_eq_left ht] using hstop_t.symm
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun t ω ↦
    if ω ∈ N_bad then 0 else limUnder atTop (fun k ↦ Xk k (min t T) ω)
  have hX_eq_K₀ (ω : Ω) (hω : ω ∉ N_bad) :
      ∃ K₀ : ℕ, S_k K₀ ω < r_k K₀ ∧ ∀ t ≤ T, X t ω = Xk K₀ t ω := by
    obtain ⟨K₀, _, hKS, h_ev⟩ := h_stab ω hω
    refine ⟨K₀, hKS, fun t ht ↦ ?_⟩
    simp only [X, hω, ↓reduceIte, min_eq_left ht]
    exact (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨K₀, fun m hm ↦ (h_ev m hm t ht).symm⟩)).limUnder_eq
  have hX_sm : ∀ t ≤ T, StronglyMeasurable[𝒢 t] (X t) := by
    intro t ht
    let f : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ if ω ∈ N_bad then 0 else Xk k (min t T) ω
    have hf_sm (k : ℕ) : StronglyMeasurable[𝒢 t] (f k) := by
      let : MeasurableSpace Ω := 𝒢 t
      exact stronglyMeasurable_const.ite
        (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
        (((hXk_sol k).stronglyMeasurable (min_le_right t T)).mono (𝒢.mono (min_le_left t T)))
    have hf_lim (ω : Ω) : Tendsto (fun k ↦ f k ω) atTop (𝓝 (X t ω)) := by
      by_cases hω : ω ∈ N_bad
      · simp [f, X, hω]
      · obtain ⟨K₀, _, hK₀⟩ := hX_eq_K₀ ω hω
        obtain ⟨K₀', _, _, h_ev⟩ := h_stab ω hω
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max K₀ K₀', fun m hm ↦ ?_⟩)
        dsimp only [f, X]
        simp only [hω, ↓reduceIte, min_eq_left ht]
        rw [h_ev m (le_trans (le_max_right _ _) hm) t ht]
        exact (tendsto_const_nhds.congr' (eventually_atTop.mpr
          ⟨K₀', fun m' hm' ↦ (h_ev m' hm' t ht).symm⟩)).limUnder_eq
    exact stronglyMeasurable_of_tendsto atTop hf_sm (tendsto_pi_nhds.mpr hf_lim)
  have hX_cont (ω : Ω) : Continuous (fun t ↦ X t ω) := by
    by_cases hω : ω ∈ N_bad
    · simp only [X, hω, ↓reduceIte]; exact continuous_const
    · obtain ⟨K₀, _, _, h_ev⟩ := h_stab ω hω
      refine ((hXk_cont K₀ ω).comp (continuous_id.min (continuous_const (y := T)))).congr
        fun t ↦ ?_
      simp only [Function.comp_apply, X, hω, ↓reduceIte, id_eq]
      exact (tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨K₀, fun m hm ↦ (h_ev m hm (min t T) (min_le_right t T)).symm⟩)).limUnder_eq.symm
  have hX_drift : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc (0 : ℝ) T) := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null,
      ae_all_iff.mpr fun k ↦ (hXk_sol k).ae_integrableOn_drift] with ω hω h_dr
    obtain ⟨K₀, hKS, h_eq⟩ := hX_eq_K₀ ω hω
    refine (h_dr K₀).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hnorm : ‖Xk K₀ s.toNNReal ω‖ ≤ r_k K₀ :=
      (norm_le_sSup_image_Iic_of_le hsT (hXk_cont K₀ ω).continuousOn).trans hKS.le
    dsimp only [bk]
    rw [h_eq s.toNNReal hsT, clampBall_eq_self hnorm]
  let H : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0
  let Hk : ℕ → ι → κ → ℝ≥0 → Ω → ℝ :=
    fun k i j s ω ↦ if s ≤ T then σk k s (Xk k (min s T) ω) i j else 0
  have hH_loc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H i j) := by
    let cBad : ℝ≥0 → Ω → ℝ := fun _ ω ↦ if ω ∈ N_bad then 1 else 0
    have hcBad_pred : IsStronglyPredictable 𝒢 cBad := by
      have had : StronglyAdapted 𝒢 cBad := fun t ↦ by
        let : MeasurableSpace Ω := 𝒢 t
        exact stronglyMeasurable_const.ite
          (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
          stronglyMeasurable_const
      exact had.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
    let cGood : ℝ≥0 → Ω → ℝ := fun _ ω ↦ if ω ∈ N_bad then 0 else 1
    have hcGood_pred : IsStronglyPredictable 𝒢 cGood := by
      have had : StronglyAdapted 𝒢 cGood := fun t ↦ by
        let : MeasurableSpace Ω := 𝒢 t
        exact stronglyMeasurable_const.ite
          (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
          stronglyMeasurable_const
      exact had.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
    let h0 : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ T then σ s 0 i j else 0
    have hh0_pred : IsStronglyPredictable 𝒢 h0 := by
      have hh0_base : IsStronglyPredictable 𝒢 (fun s _ ↦ σ s 0 i j) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
        exact (hσ_meas 0 i j).stronglyMeasurable.comp_measurable 𝒢.measurable_fst_predictable
      exact IsStronglyPredictable.ite_le_const hh0_base T
    have hpred : IsStronglyPredictable 𝒢 (H i j) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      let f : ℕ → ℝ≥0 × Ω → ℝ := fun k p ↦
        cBad p.1 p.2 * h0 p.1 p.2 + cGood p.1 p.2 * Hk k i j p.1 p.2
      have hf_sm (k : ℕ) : StronglyMeasurable[𝒢.predictable] (f k) :=
        (hcBad_pred.mul hh0_pred).add (hcGood_pred.mul
          ((hXk_sol k).locallyBrownianIntegrable_diffusion i j).isStronglyPredictable)
      have hf_lim (p : ℝ≥0 × Ω) : Tendsto (fun k ↦ f k p) atTop (𝓝 (H i j p.1 p.2)) := by
        by_cases hω : p.2 ∈ N_bad
        · refine tendsto_const_nhds.congr fun k ↦ ?_
          dsimp only [f, cBad, cGood, h0, H]
          simp only [hω, ↓reduceIte, one_mul, zero_mul, add_zero, X]
        · obtain ⟨K₀, _, hKS, h_ev⟩ := h_stab p.2 hω
          have h_eq : ∀ t ≤ T, X t p.2 = Xk K₀ t p.2 := fun t ht ↦ by
            simp only [X, hω, ↓reduceIte, min_eq_left ht]
            exact (tendsto_const_nhds.congr'
              (eventually_atTop.mpr ⟨K₀, fun m hm ↦ (h_ev m hm t ht).symm⟩)).limUnder_eq
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩)
          dsimp only [f, cBad, cGood, Hk, H]
          simp only [hω, ↓reduceIte, zero_mul, zero_add, one_mul]
          by_cases hs : p.1 ≤ T
          · have hminT : min p.1 T ≤ T := min_le_right _ _
            have hXk_K0 : Xk k (min p.1 T) p.2 = Xk K₀ (min p.1 T) p.2 := h_ev k hk _ hminT
            have hXk_eq : Xk k (min p.1 T) p.2 = X (min p.1 T) p.2 :=
              hXk_K0.trans (h_eq _ hminT).symm
            have hnorm : ‖Xk k (min p.1 T) p.2‖ ≤ r_k k := by
              rw [hXk_K0]
              exact ((norm_le_sSup_image_Iic_of_le hminT (hXk_cont K₀ p.2).continuousOn).trans
                hKS.le).trans (pow_le_pow_right₀ (by norm_num) hk)
            simp only [hs, ↓reduceIte, σk, hXk_eq]
            rw [← hXk_eq, clampBall_eq_self hnorm]
          · simp only [hs, ↓reduceIte]
      exact stronglyMeasurable_of_tendsto atTop hf_sm (tendsto_pi_nhds.mpr hf_lim)
    refine ⟨hpred, ?_⟩
    filter_upwards [compl_mem_ae_iff.mpr hN_null,
      ae_all_iff.mpr fun k ↦ ((hXk_sol k).locallyBrownianIntegrable_diffusion i j).ae_memLp]
      with ω hω hmem R
    obtain ⟨K₀, hKS, h_eq⟩ := hX_eq_K₀ ω hω
    refine MemLp.ae_eq (.of_forall fun s ↦ ?_) (hmem K₀ R)
    by_cases hs : s ≤ T
    · have hminT : min s T ≤ T := min_le_right _ _
      have hnorm : ‖Xk K₀ (min s T) ω‖ ≤ r_k K₀ :=
        (norm_le_sSup_image_Iic_of_le hminT (hXk_cont K₀ ω).continuousOn).trans hKS.le
      simp only [H, hs, ↓reduceIte, σk, h_eq (min s T) hminT, clampBall_eq_self hnorm]
    · simp only [H, hs, ↓reduceIte]
  have hcongr (k : ℕ) (i : ι) (j : κ) : ∀ᵐ ω ∂P,
      (∀ s ∈ Set.Ioc (0 : ℝ≥0) T, H i j s ω = Hk k i j s ω) →
      ∀ t ≤ T, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H i j) t ω =
        (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (Hk k i j) t ω :=
    localItoIntegral_congr_on_Iic_event (hB𝒢.coord_isFilteredPreBrownianReal j) (hcB j)
      (hH_loc i j) ((hXk_sol k).locallyBrownianIntegrable_diffusion i j) T
  refine ⟨X, ⟨hX_sm, fun ω ↦ (hX_cont ω).continuousOn, hX_drift, hH_loc, ?_⟩, hX_cont⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null,
    ae_all_iff.mpr fun k ↦ (hXk_sol k).ae_eq_integral,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcongr k i j]
    with ω hω heq hc t ht i
  obtain ⟨K₀, hKS, h_eq⟩ := hX_eq_K₀ ω hω
  rw [h_eq t ht, heq K₀ t ht i]
  congr 1
  · congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hsT : s.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht))
    have hnorm : ‖Xk K₀ s.toNNReal ω‖ ≤ r_k K₀ :=
      (norm_le_sSup_image_Iic_of_le hsT (hXk_cont K₀ ω).continuousOn).trans hKS.le
    simp only [bk, h_eq s.toNNReal hsT, clampBall_eq_self hnorm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine (hc K₀ i j (fun s hs ↦ ?_) t ht).symm
    have hminT : min s T ≤ T := min_le_right _ _
    have hnorm : ‖Xk K₀ (min s T) ω‖ ≤ r_k K₀ :=
      (norm_le_sSup_image_Iic_of_le hminT (hXk_cont K₀ ω).continuousOn).trans hKS.le
    simp only [H, Hk, hs.2, ↓reduceIte, σk, h_eq (min s T) hminT, clampBall_eq_self hnorm]

/-- **Finite-horizon existence under local Lipschitz continuity and linear growth**, for any
`(ℱ.ambientNullAugmentation P) 0`-measurable initial datum `ξ`. -/
theorem exists_strongItoSDESolutionOn_of_localLipschitz_linearGrowth
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    {K : ℝ} (hK : 0 ≤ K)
    (hb_growth : ∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖))
    (hσ_growth : ∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2)
    (hb_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖b t x - b t y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB T ξ b σ X ∧ ∀ ω, Continuous (fun t ↦ X t ω) :=
  patch_solutions_of_memLp_builder hB hcB hξ_sm fun _ hξ'_sm hξ'_lp ↦
    exists_strongItoSDESolutionOn_of_localLipschitz_linearGrowth_memLp hB hcB hξ'_sm hξ'_lp
      hb_meas hσ_meas hK hb_growth hσ_growth hb_lip hσ_lip

/-- **Global-in-time existence and pathwise uniqueness under local Lipschitz continuity and
linear growth**: measurable-in-time coefficients `(b, σ)` that are locally Lipschitz on every ball
and satisfy linear growth on every horizon `[0, T]` admit a pathwise unique global strong solution
for every `(ℱ.ambientNullAugmentation P) 0`-measurable initial datum `ξ`. -/
theorem existsUnique_strongItoSDESolution_of_localLipschitz_linearGrowth
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t ↦ σ t x i j))
    (h_growth : ∀ T : ℝ≥0, ∃ K : ℝ, 0 ≤ K ∧
      (∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖)) ∧
      (∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2))
    (h_lip : ∀ T : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      (∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
      (∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolution hB ξ b σ X ∧
      ∀ X', IsLocalStrongItoSDESolution hB ξ b σ X' → X' ≡ᵐ[P] X := by
  have hex : ∀ N : ℕ, ∃ XN : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB N ξ b σ XN ∧ ∀ ω, Continuous (fun t ↦ XN t ω) := by
    intro N
    obtain ⟨K, hK, hbg, hσg⟩ := h_growth N
    refine exists_strongItoSDESolutionOn_of_localLipschitz_linearGrowth hB hcB hξ_sm hb_meas
      hσ_meas hK hbg hσg ?_ ?_
    · intro r _
      obtain ⟨L, hL, hbl, _⟩ := h_lip N (max r 1) (le_max_right _ _)
      exact ⟨L, hL, fun t ht x y hx hy ↦
        hbl t ht x y (hx.trans (le_max_left _ _)) (hy.trans (le_max_left _ _))⟩
    · intro r _
      obtain ⟨L, hL, _, hσl⟩ := h_lip N (max r 1) (le_max_right _ _)
      exact ⟨L, hL, fun t ht x y hx hy ↦
        hσl t ht x y (hx.trans (le_max_left _ _)) (hy.trans (le_max_left _ _))⟩
  have h_loc_lip (T : ℝ≥0) : ∀ R : ℝ, 0 ≤ R → ∃ L ≥ 0, ∀ t ≤ T, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖b t x - b t y‖ ≤ L * ‖x - y‖ ∧
        ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    intro R _
    obtain ⟨L, hL, hbl, hσl⟩ := h_lip T (max R 1) (le_max_right _ _)
    exact ⟨L, hL, fun t ht x y hx hy ↦
      ⟨hbl t ht x y (hx.trans (le_max_left _ _)) (hy.trans (le_max_left _ _)),
       hσl t ht x y (hx.trans (le_max_left _ _)) (hy.trans (le_max_left _ _))⟩⟩
  have huniq : ∀ N : ℕ, ∀ X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB N ξ b σ X₁ → IsLocalStrongItoSDESolutionOn hB N ξ b σ X₂ →
        ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), X₁ t ω = X₂ t ω :=
    fun N X₁ X₂ hX₁ hX₂ ↦ pathwise_unique_on_of_localLipschitz hB hcB hX₁ hX₂ .rfl (h_loc_lip N)
  obtain ⟨X, hX⟩ := global_solution_of_forall_on hB hcB hσ_meas hex huniq
  exact ⟨X, hX, fun X' hX' ↦ pathwise_unique_of_localLipschitz hB hcB hX' hX .rfl h_loc_lip⟩

end LocalLipschitzLinearGrowth

/-! ### Continuous `L²` Dependence on Initial Conditions -/

section ContinuousDependence

/-- **Continuous `L²` dependence on initial data**: if `ξₙ → ξ` in `L²(P)`, then the
corresponding global Lipschitz solutions `Xₙ` satisfy `E[(sup_{t ≤ T} ‖Xₙ t - X t‖)²] → 0`
on every finite horizon `[0, T]`. -/
theorem tendsto_integral_sq_sSup_sub_of_lipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι} {ξn : ℕ → Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {Xn : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolutionOn hB T ξ b σ X)
    (hXn : ∀ n : ℕ, IsLocalStrongItoSDESolutionOn hB T (ξn n) b σ (Xn n))
    (hξ_lp : MemLp ξ 2 P) (hξn_lp : ∀ n : ℕ, MemLp (ξn n) 2 P)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb0 : ∀ t ≤ T, ‖b t 0‖ ≤ C₀)
    (hσ0 : ∀ t ≤ T, ∑ i : ι, ∑ j : κ, (σ t 0 i j) ^ 2 ≤ C₀ ^ 2)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y,
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2)
    (htend : Tendsto (fun n ↦ ∫ ω, ‖ξn n ω - ξ ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Xn n t ω - X t ω‖) '' Set.Iic T)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let K : ℝ := max C₀ (max C₁ C₂)
  have hK : 0 ≤ K := le_max_of_le_left hC₀
  have h_growth :
      (∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖)) ∧
      (∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2) :=
    ⟨fun t ht x ↦ (linearGrowth_of_lipschitz_at_zero hC₀ hC₁ hC₂ (hb0 t ht) (hσ0 t ht)
      (hb_lip t ht) (hσ_lip t ht) x).1,
     fun t ht x ↦ (linearGrowth_of_lipschitz_at_zero hC₀ hC₁ hC₂ (hb0 t ht) (hσ0 t ht)
      (hb_lip t ht) (hσ_lip t ht) x).2⟩
  have hX_sup := (hasContinuousSupMoment_and_integral_sq_sSup_le hB hcB hX hξ_lp hK
    h_growth.1 h_growth.2).1
  have hXn_sup (n : ℕ) := (hasContinuousSupMoment_and_integral_sq_sSup_le hB hcB (hXn n)
    (hξn_lp n) hK h_growth.1 h_growth.2).1
  let c : ℝ := 3 * Real.exp ((6 * C₁ ^ 2 * (T : ℝ) + 12 * C₂ ^ 2) * (T : ℝ))
  have hc_tend : Tendsto (fun n ↦ c * ∫ ω, ‖ξn n ω - ξ ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [mul_zero] using htend.const_mul c
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hc_tend
  have hsub := integral_sq_sSup_sub_le_of_lipschitz hB hcB (hXn n) hX (hXn_sup n) hX_sup
    (hξn_lp n) hξ_lp hC₁ hC₂ hb_lip hσ_lip
  exact hsub.trans_eq (by dsimp only [c]; ring)

end ContinuousDependence

end ProbabilityTheory

end

