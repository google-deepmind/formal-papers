module

public import PaperLib.Probability.Martingale.OptionalStopping.Basic

import PaperLib.Probability.Martingale.OptionalStopping.Martingale
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Process.StoppedValue

/-!
# Unbounded Optional Stopping for Uniformly Integrable Submartingales and Supermartingales

This module extends Doob's unbounded optional stopping theorem from uniformly `L¹`-integrable
martingales to real-valued uniformly `L¹`-integrable submartingales and supermartingales on finite
measure spaces. Decomposing a uniformly integrable submartingale `Y` via its closed martingale
majorant `M n = μ[ℱ.limitProcess Y μ | ℱ n]` and nonnegative supermartingale defect `U = M - Y`
yields integrability of `stoppedValueAtTop Y ℱ μ τ`, the conditional inequality
`stoppedValueAtTop Y ℱ μ τ ≤ᵐ[μ] μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace]`, expectation
monotonicity for `τ ≤ π`, and the dual supermartingale corollaries by negation.

## Main declarations

* `MeasureTheory.Submartingale.ae_le_condExp_limitProcess`: finite-horizon dominance
  `Y n ≤ᵐ[μ] μ[ℱ.limitProcess Y μ | ℱ n]` for uniformly `L¹`-integrable submartingales.
* `MeasureTheory.Submartingale.integrable_stoppedValueAtTop`,
  `MeasureTheory.Submartingale.ae_le_condExp_stoppedValueAtTop`,
  `MeasureTheory.Submartingale.integral_stoppedValueAtTop_mono`: integrability, conditional
  optional stopping, and expectation monotonicity for uniformly `L¹`-integrable submartingales at
  arbitrary unbounded stopping times `τ ≤ π`.
* `MeasureTheory.Supermartingale.condExp_limitProcess_ae_le`,
  `MeasureTheory.Supermartingale.integrable_stoppedValueAtTop`,
  `MeasureTheory.Supermartingale.condExp_stoppedValueAtTop_ae_le`,
  `MeasureTheory.Supermartingale.integral_stoppedValueAtTop_antitone`: dual unbounded optional
  stopping theorems for uniformly `L¹`-integrable supermartingales.
-/

@[expose] public section

open Filter
open scoped Topology MeasureTheory

namespace MeasureTheory

/-! ### Unbounded optional stopping for uniformly integrable sub- and supermartingales -/

section UniformlyIntegrableSubmartingale

private lemma integral_le_of_nonneg_of_ae_tendsto {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {c : ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hf_nonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hg_meas : AEStronglyMeasurable g μ)
    (htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hbdd : ∀ᶠ n in atTop, ∫ ω, f n ω ∂μ ≤ c) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ ≤ c := by
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_all_iff.mpr hf_nonneg, htend] with ω hfn hlim
    exact ge_of_tendsto' hlim hfn
  have hc_nonneg : 0 ≤ c := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbdd
    exact (integral_nonneg_of_ae (hf_nonneg N)).trans (hN N le_rfl)
  have heLp_fn : ∀ᶠ n in atTop, eLpNorm (f n) 1 μ ≤ ENNReal.ofReal c := by
    filter_upwards [hbdd] with n hn
    rw [eLpNorm_one_eq_lintegral_eNorm (hf_int n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hf_int n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : ∫ ω, ‖f n ω‖ ∂μ = ∫ ω, f n ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_nonneg n] with ω hω
      exact Real.norm_of_nonneg hω
    exact heq.trans_le hn
  have heLp_g : eLpNorm g 1 μ ≤ ENNReal.ofReal c :=
    Lp.eLpNorm_le_of_ae_tendsto heLp_fn (fun n ↦ (hf_int n).aestronglyMeasurable) hg_meas htend
  have hg_int : Integrable g μ := by
    refine ⟨hg_meas, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [eLpNorm_one_eq_lintegral_eNorm hg_meas] using
      heLp_g.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  have hnorm_g : ∫ ω, g ω ∂μ = ∫ ω, ‖g ω‖ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg_nonneg] with ω hω
    exact (Real.norm_of_nonneg hω).symm
  rw [hnorm_g, ← ENNReal.ofReal_le_ofReal_iff hc_nonneg,
    ofReal_integral_norm_eq_lintegral_eNorm hg_int, ← eLpNorm_one_eq_lintegral_eNorm hg_meas]
  exact heLp_g

private theorem supermartingale_setIntegral_stoppedValue_le_of_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {U : ℕ → Ω → ℝ} {α β : Ω → WithTop ℕ} {M : ℕ} {B : Set Ω}
    (hU : Supermartingale U ℱ μ) (hα : IsStoppingTime ℱ α) (hβ : IsStoppingTime ℱ β)
    (hle : α ≤ β) (hbdd : ∀ ω, β ω ≤ M) (hB : MeasurableSet[hα.measurableSpace] B) :
    ∫ ω in B, stoppedValue U β ω ∂μ ≤ ∫ ω in B, stoppedValue U α ω ∂μ := by
  classical
  have hB_m0 : MeasurableSet B := hα.measurableSpace_le B hB
  let σ : Ω → WithTop ℕ := B.piecewise β α
  have hσ : IsStoppingTime ℱ σ := by
    intro i
    change MeasurableSet[ℱ i] {ω | σ ω ≤ (i : WithTop ℕ)}
    have h_eq : {ω | σ ω ≤ (i : WithTop ℕ)} =
        (B ∩ {ω | α ω ≤ (i : WithTop ℕ)} ∩ {ω | β ω ≤ (i : WithTop ℕ)}) ∪
          (Bᶜ ∩ {ω | α ω ≤ (i : WithTop ℕ)}) := by
      ext ω
      by_cases hω : ω ∈ B
      · simp only [σ, Set.piecewise_eq_of_mem _ _ _ hω, Set.mem_ofPred_eq, Set.mem_union,
          Set.mem_inter_iff, Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false,
          true_and]
        exact ⟨fun h ↦ ⟨(hle ω).trans h, h⟩, fun ⟨_, h⟩ ↦ h⟩
      · simp [σ, hω]
    rw [h_eq]
    exact ((hB.2 i).inter (hβ i)).union (hB.compl.2 i)
  have hα_le_σ : α ≤ σ := fun ω ↦ by
    by_cases hω : ω ∈ B <;> simp [σ, hω, hle ω]
  have hσ_bdd : ∀ ω, σ ω ≤ M := fun ω ↦ by
    by_cases hω : ω ∈ B <;> simp [σ, hω, hbdd ω, (hle ω).trans (hbdd ω)]
  have hexp : ∫ ω, stoppedValue U σ ω ∂μ ≤ ∫ ω, stoppedValue U α ω ∂μ := by
    rw [← neg_le_neg_iff, ← integral_neg, ← integral_neg]
    exact hU.neg.expected_stoppedValue_mono hα hσ hα_le_σ hσ_bdd
  have hα_int : Integrable (stoppedValue U α) μ :=
    integrable_stoppedValue ℕ hα hU.integrable fun ω ↦ (hle ω).trans (hbdd ω)
  have hβ_int : Integrable (stoppedValue U β) μ :=
    integrable_stoppedValue ℕ hβ hU.integrable hbdd
  have hpiece : stoppedValue U σ = B.piecewise (stoppedValue U β) (stoppedValue U α) := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [σ, stoppedValue, hω]
  rw [hpiece, integral_piecewise hB_m0 hβ_int.integrableOn hα_int.integrableOn,
    ← integral_add_compl hB_m0 hα_int, add_le_add_iff_right] at hexp
  exact hexp

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {τ π : Ω → WithTop ℕ}

/-- Every real uniformly `L¹`-integrable submartingale `Y` on a finite measure space is bounded
above at each finite date `n` by the conditional expectation `μ[ℱ.limitProcess Y μ | ℱ n]`. -/
theorem Submartingale.ae_le_condExp_limitProcess
    (hY : Submartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ) (n : ℕ) :
    Y n ≤ᵐ[μ] μ[ℱ.limitProcess Y μ | ℱ n] := by
  have hlim_int : Integrable (ℱ.limitProcess Y μ) μ :=
    (hY.memLp_limitProcess hui.iSup_eLpNorm_lt one_ne_zero).integrable le_rfl
  have hl1 : Tendsto (fun m ↦ eLpNorm (Y m - ℱ.limitProcess Y μ) 1 μ) atTop (𝓝 0) :=
    hY.tendsto_eLpNorm_one_limitProcess hui
  suffices htrim : 0 ≤ᵐ[μ.trim (ℱ.le n)] μ[ℱ.limitProcess Y μ | ℱ n] - Y n by
    filter_upwards [ae_le_of_ae_le_trim htrim] with _ hω
    exact sub_nonneg.mp hω
  refine ae_nonneg_of_forall_setIntegral_nonneg
    ((integrable_condExp.sub (hY.integrable n)).trim (ℱ.le n)
      (stronglyMeasurable_condExp.sub (hY.stronglyMeasurable n)))
    fun A hA _ ↦ ?_
  rw [← setIntegral_trim (ℱ.le n) (stronglyMeasurable_condExp.sub (hY.stronglyMeasurable n)) hA,
    integral_sub' integrable_condExp.integrableOn (hY.integrable n).integrableOn,
    sub_nonneg, setIntegral_condExp (ℱ.le n) hlim_int hA]
  have htend :
      Tendsto (fun m ↦ ∫ ω in A, Y m ω ∂μ) atTop (𝓝 (∫ ω in A, ℱ.limitProcess Y μ ω ∂μ)) :=
    tendsto_setIntegral_of_L1' (ℱ.limitProcess Y μ)
      (Eventually.of_forall fun m ↦ hY.integrable m) hl1 A
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦ hY.setIntegral_le hm hA⟩)

private lemma submartingale_defect_props
    (hY : Submartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ) :
    let M : ℕ → Ω → ℝ := fun n ↦ μ[ℱ.limitProcess Y μ | ℱ n]
    let U : ℕ → Ω → ℝ := M - Y
    Martingale M ℱ μ ∧ UniformIntegrable M 1 μ ∧ Supermartingale U ℱ μ ∧
      (∀ n, 0 ≤ᵐ[μ] U n) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ U n ω) atTop (𝓝 (ℱ.limitProcess U μ ω))) ∧
      ℱ.limitProcess U μ =ᵐ[μ] 0 ∧
      ℱ.limitProcess M μ =ᵐ[μ] ℱ.limitProcess Y μ := by
  have hYlim_int : Integrable (ℱ.limitProcess Y μ) μ :=
    (hY.memLp_limitProcess hui.iSup_eLpNorm_lt one_ne_zero).integrable le_rfl
  let M : ℕ → Ω → ℝ := fun n ↦ μ[ℱ.limitProcess Y μ | ℱ n]
  let U : ℕ → Ω → ℝ := M - Y
  have hM : Martingale M ℱ μ := martingale_condExp (ℱ.limitProcess Y μ) ℱ μ
  have hM_ui : UniformIntegrable M 1 μ := hYlim_int.uniformIntegrable_condExp fun n ↦ ℱ.le n
  have hU : Supermartingale U ℱ μ := hM.supermartingale.sub_submartingale hY
  have hU_nonneg : ∀ n, 0 ≤ᵐ[μ] U n := fun n ↦ by
    filter_upwards [hY.ae_le_condExp_limitProcess hui n] with _ hω
    exact sub_nonneg.mpr hω
  have hM_tend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ M n ω) atTop (𝓝 (ℱ.limitProcess Y μ ω)) :=
    hYlim_int.tendsto_ae_condExp ℱ.stronglyMeasurable_limitProcess
  have hM_lim : ℱ.limitProcess M μ =ᵐ[μ] ℱ.limitProcess Y μ :=
    ℱ.limitProcess_ae_eq ℱ.stronglyMeasurable_limitProcess hM_tend
  have hU_tend0 : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ U n ω) atTop (𝓝 0) := by
    filter_upwards [hM_tend, hY.ae_tendsto_limitProcess_of_uniformIntegrable hui] with ω h1 h2
    simpa only [U, Pi.sub_apply, sub_self] using h1.sub h2
  have hU_lim0 : ℱ.limitProcess U μ =ᵐ[μ] 0 :=
    ℱ.limitProcess_ae_eq stronglyMeasurable_zero hU_tend0
  have hU_tend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ U n ω) atTop (𝓝 (ℱ.limitProcess U μ ω)) := by
    filter_upwards [hU_tend0, hU_lim0] with ω h1 h2
    simpa [h2] using h1
  exact ⟨hM, hM_ui, hU, hU_nonneg, hU_tend, hU_lim0, hM_lim⟩

private lemma stoppedValueAtTop_submartingale_decomp
    (hY : Submartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ) (τ : Ω → WithTop ℕ) :
    let M : ℕ → Ω → ℝ := fun n ↦ μ[ℱ.limitProcess Y μ | ℱ n]
    let U : ℕ → Ω → ℝ := M - Y
    stoppedValueAtTop Y ℱ μ τ =ᵐ[μ]
      stoppedValueAtTop M ℱ μ τ - stoppedValueAtTop U ℱ μ τ := by
  obtain ⟨_, _, _, _, _, hU_lim0, hM_lim⟩ := submartingale_defect_props hY hui
  let M : ℕ → Ω → ℝ := fun n ↦ μ[ℱ.limitProcess Y μ | ℱ n]
  let U : ℕ → Ω → ℝ := M - Y
  filter_upwards [hM_lim, hU_lim0] with ω hMω hUω
  change stoppedValueAtTop Y ℱ μ τ ω =
    stoppedValueAtTop M ℱ μ τ ω - stoppedValueAtTop U ℱ μ τ ω
  cases hτ : τ ω with
  | top =>
    rw [stoppedValueAtTop_of_eq_top hτ, stoppedValueAtTop_of_eq_top hτ,
      stoppedValueAtTop_of_eq_top hτ]
    have hU0 : ℱ.limitProcess U μ ω = 0 := hUω
    linarith
  | coe n =>
    rw [stoppedValueAtTop_of_eq_coe hτ, stoppedValueAtTop_of_eq_coe hτ,
      stoppedValueAtTop_of_eq_coe hτ]
    change Y n ω = M n ω - (M n ω - Y n ω)
    ring

/-- If `Y` is a real uniformly `L¹`-integrable submartingale on a finite measure space, then
`stoppedValueAtTop Y ℱ μ τ` is integrable for every stopping time `τ`. -/
theorem Submartingale.integrable_stoppedValueAtTop
    (hY : Submartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ) (hτ : IsStoppingTime ℱ τ) :
    Integrable (stoppedValueAtTop Y ℱ μ τ) μ := by
  obtain ⟨hM, hM_ui, hU, hU_nonneg, hU_tend, _, _⟩ := submartingale_defect_props hY hui
  let M : ℕ → Ω → ℝ := fun n ↦ μ[ℱ.limitProcess Y μ | ℱ n]
  let U : ℕ → Ω → ℝ := M - Y
  have hM_int : Integrable (stoppedValueAtTop M ℱ μ τ) μ :=
    hM.integrable_stoppedValueAtTop hM_ui hτ
  have hUN_int : ∀ N : ℕ, Integrable (stoppedValue U (fun ω ↦ min (τ ω) N)) μ := fun N ↦
    integrable_stoppedValue ℕ (hτ.min_const N) hU.integrable fun _ ↦ min_le_right _ _
  have hUN_nonneg : ∀ N : ℕ, 0 ≤ᵐ[μ] stoppedValue U (fun ω ↦ min (τ ω) N) := fun N ↦ by
    filter_upwards [ae_all_iff.mpr hU_nonneg] with ω hω
    exact hω (min (τ ω) N).untopA
  have hUN_bdd : ∀ᶠ N : ℕ in atTop,
      ∫ ω, stoppedValue U (fun ω' ↦ min (τ ω') N) ω ∂μ ≤ ∫ ω, U 0 ω ∂μ := by
    refine Eventually.of_forall fun N ↦ ?_
    have h0 : U 0 = stoppedValue U (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) := rfl
    rw [h0, ← setIntegral_univ (μ := μ),
      ← setIntegral_univ (μ := μ) (f := stoppedValue U fun _ ↦ ((0 : ℕ) : WithTop ℕ))]
    exact supermartingale_setIntegral_stoppedValue_le_of_le hU (isStoppingTime_const ℱ (0 : ℕ))
      (hτ.min_const N) (fun ω ↦ by cases τ ω <;> simp) (fun _ ↦ min_le_right _ _)
      MeasurableSet.univ
  have hUtop_meas : AEStronglyMeasurable (stoppedValueAtTop U ℱ μ τ) μ :=
    ((hU.stronglyAdapted.stronglyMeasurable_stoppedValueAtTop hτ).mono
      hτ.measurableSpace_le).aestronglyMeasurable
  have hUN_tend : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ stoppedValue U (fun ω' ↦ min (τ ω') N) ω)
      atTop (𝓝 (stoppedValueAtTop U ℱ μ τ ω)) := by
    filter_upwards [hU_tend] with ω hω
    exact tendsto_stoppedValue_min_const_stoppedValueAtTop hω
  have hU_int : Integrable (stoppedValueAtTop U ℱ μ τ) μ :=
    (integral_le_of_nonneg_of_ae_tendsto hUN_int hUN_nonneg hUtop_meas hUN_tend hUN_bdd).1
  exact (hM_int.sub hU_int).congr (stoppedValueAtTop_submartingale_decomp hY hui τ).symm

/-- **Doob's unbounded optional stopping theorem for uniformly integrable submartingales**: for a
real uniformly `L¹`-integrable submartingale `Y` on a finite measure space and stopping times
`τ ≤ π`, `stoppedValueAtTop Y ℱ μ τ ≤ᵐ[μ] μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace]`. -/
theorem Submartingale.ae_le_condExp_stoppedValueAtTop
    (hY : Submartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π) (hle : τ ≤ π) :
    stoppedValueAtTop Y ℱ μ τ ≤ᵐ[μ] μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] := by
  have hYτ_int : Integrable (stoppedValueAtTop Y ℱ μ τ) μ :=
    hY.integrable_stoppedValueAtTop hui hτ
  have hYπ_int : Integrable (stoppedValueAtTop Y ℱ μ π) μ :=
    hY.integrable_stoppedValueAtTop hui hπ
  have hYτ_meas : StronglyMeasurable[hτ.measurableSpace] (stoppedValueAtTop Y ℱ μ τ) :=
    hY.stronglyAdapted.stronglyMeasurable_stoppedValueAtTop hτ
  suffices hset : ∀ A, MeasurableSet[hτ.measurableSpace] A →
      ∫ ω in A, stoppedValueAtTop Y ℱ μ τ ω ∂μ ≤
        ∫ ω in A, stoppedValueAtTop Y ℱ μ π ω ∂μ by
    suffices htrim : 0 ≤ᵐ[μ.trim hτ.measurableSpace_le]
        μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] - stoppedValueAtTop Y ℱ μ τ by
      filter_upwards [ae_le_of_ae_le_trim htrim] with _ hω
      exact sub_nonneg.mp hω
    refine ae_nonneg_of_forall_setIntegral_nonneg
      ((integrable_condExp.sub hYτ_int).trim hτ.measurableSpace_le
        (stronglyMeasurable_condExp.sub hYτ_meas))
      fun A hA _ ↦ ?_
    rw [← setIntegral_trim hτ.measurableSpace_le (stronglyMeasurable_condExp.sub hYτ_meas) hA,
      integral_sub' integrable_condExp.integrableOn hYτ_int.integrableOn, sub_nonneg,
      setIntegral_condExp hτ.measurableSpace_le hYπ_int hA]
    exact hset A hA
  intro A hA
  have hA_m0 : MeasurableSet A := hτ.measurableSpace_le A hA
  obtain ⟨hM, hM_ui, hU, hU_nonneg, hU_tend, _, _⟩ := submartingale_defect_props hY hui
  let M : ℕ → Ω → ℝ := fun n ↦ μ[ℱ.limitProcess Y μ | ℱ n]
  let U : ℕ → Ω → ℝ := M - Y
  have hMτ_int : Integrable (stoppedValueAtTop M ℱ μ τ) μ :=
    hM.integrable_stoppedValueAtTop hM_ui hτ
  have hMπ_int : Integrable (stoppedValueAtTop M ℱ μ π) μ :=
    hM.integrable_stoppedValueAtTop hM_ui hπ
  have hU_int_τ : Integrable (stoppedValueAtTop U ℱ μ τ) μ := by
    have heq : stoppedValueAtTop U ℱ μ τ =ᵐ[μ]
        stoppedValueAtTop M ℱ μ τ - stoppedValueAtTop Y ℱ μ τ := by
      filter_upwards [stoppedValueAtTop_submartingale_decomp hY hui τ] with ω hω
      change stoppedValueAtTop U ℱ μ τ ω =
        stoppedValueAtTop M ℱ μ τ ω - stoppedValueAtTop Y ℱ μ τ ω
      have hω' : stoppedValueAtTop Y ℱ μ τ ω =
          stoppedValueAtTop M ℱ μ τ ω - stoppedValueAtTop U ℱ μ τ ω := hω
      linarith
    exact (hMτ_int.sub hYτ_int).congr heq.symm
  have hU_int_π : Integrable (stoppedValueAtTop U ℱ μ π) μ := by
    have heq : stoppedValueAtTop U ℱ μ π =ᵐ[μ]
        stoppedValueAtTop M ℱ μ π - stoppedValueAtTop Y ℱ μ π := by
      filter_upwards [stoppedValueAtTop_submartingale_decomp hY hui π] with ω hω
      change stoppedValueAtTop U ℱ μ π ω =
        stoppedValueAtTop M ℱ μ π ω - stoppedValueAtTop Y ℱ μ π ω
      have hω' : stoppedValueAtTop Y ℱ μ π ω =
          stoppedValueAtTop M ℱ μ π ω - stoppedValueAtTop U ℱ μ π ω := hω
      linarith
    exact (hMπ_int.sub hYπ_int).congr heq.symm
  have hM_set : ∫ ω in A, stoppedValueAtTop M ℱ μ τ ω ∂μ =
      ∫ ω in A, stoppedValueAtTop M ℱ μ π ω ∂μ := by
    rw [← setIntegral_condExp hτ.measurableSpace_le hMπ_int hA]
    exact setIntegral_congr_ae hA_m0
      ((hM.condExp_stoppedValueAtTop_ae_eq hM_ui hτ hπ hle).symm.mono fun _ h _ ↦ h)
  suffices hU_set : ∫ ω in A, stoppedValueAtTop U ℱ μ π ω ∂μ ≤
      ∫ ω in A, stoppedValueAtTop U ℱ μ τ ω ∂μ by
    have hYτ_eq : ∫ ω in A, stoppedValueAtTop Y ℱ μ τ ω ∂μ =
        ∫ ω in A, stoppedValueAtTop M ℱ μ τ ω ∂μ -
          ∫ ω in A, stoppedValueAtTop U ℱ μ τ ω ∂μ := by
      rw [setIntegral_congr_ae hA_m0
        ((stoppedValueAtTop_submartingale_decomp hY hui τ).mono fun _ h _ ↦ h),
        integral_sub' hMτ_int.integrableOn hU_int_τ.integrableOn]
    have hYπ_eq : ∫ ω in A, stoppedValueAtTop Y ℱ μ π ω ∂μ =
        ∫ ω in A, stoppedValueAtTop M ℱ μ π ω ∂μ -
          ∫ ω in A, stoppedValueAtTop U ℱ μ π ω ∂μ := by
      rw [setIntegral_congr_ae hA_m0
        ((stoppedValueAtTop_submartingale_decomp hY hui π).mono fun _ h _ ↦ h),
        integral_sub' hMπ_int.integrableOn hU_int_π.integrableOn]
    linarith
  have hAN_le : ∀ N : ℕ,
      ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValueAtTop U ℱ μ π ω ∂μ ≤
        ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValueAtTop U ℱ μ τ ω ∂μ := by
    intro N
    have hAN_meas : MeasurableSet[(hτ.min_const N).measurableSpace] (A ∩ {ω | τ ω ≤ N}) :=
      (hτ.measurableSet_inter_le_const_iff A N).mp (hA.inter (hτ.measurableSet_le' N))
    have hAN_m0 : MeasurableSet (A ∩ {ω | τ ω ≤ N}) :=
      (hτ.min_const N).measurableSpace_le _ hAN_meas
    have hUπM_int : ∀ M : ℕ,
        Integrable (stoppedValue U (fun ω ↦ min (π ω) M)) (μ.restrict (A ∩ {ω | τ ω ≤ N})) :=
      fun M ↦ (integrable_stoppedValue ℕ (hπ.min_const M) hU.integrable
        fun _ ↦ min_le_right _ _).integrableOn
    have hUπM_nonneg : ∀ M : ℕ,
        0 ≤ᵐ[μ.restrict (A ∩ {ω | τ ω ≤ N})] stoppedValue U (fun ω ↦ min (π ω) M) := fun M ↦
      ae_restrict_of_ae (by
        filter_upwards [ae_all_iff.mpr hU_nonneg] with ω hω
        exact hω (min (π ω) M).untopA)
    have hUπ_meas : AEStronglyMeasurable (stoppedValueAtTop U ℱ μ π)
        (μ.restrict (A ∩ {ω | τ ω ≤ N})) := hU_int_π.aestronglyMeasurable.restrict
    have hUπM_tend : ∀ᵐ ω ∂μ.restrict (A ∩ {ω | τ ω ≤ N}),
        Tendsto (fun M : ℕ ↦ stoppedValue U (fun ω' ↦ min (π ω') M) ω)
          atTop (𝓝 (stoppedValueAtTop U ℱ μ π ω)) :=
      ae_restrict_of_ae (by
        filter_upwards [hU_tend] with ω hω
        exact tendsto_stoppedValue_min_const_stoppedValueAtTop hω)
    have hUπM_bdd : ∀ᶠ M : ℕ in atTop,
        ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValue U (fun ω' ↦ min (π ω') M) ω ∂μ ≤
          ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValueAtTop U ℱ μ τ ω ∂μ := by
      refine eventually_atTop.mpr ⟨N, fun M hNM ↦ ?_⟩
      have hle_min : (fun ω ↦ min (τ ω) N) ≤ fun ω ↦ min (π ω) M := fun ω ↦
        min_le_min (hle ω) (WithTop.coe_le_coe.mpr hNM)
      have hstep := supermartingale_setIntegral_stoppedValue_le_of_le hU (hτ.min_const N)
        (hπ.min_const M) hle_min (fun _ ↦ min_le_right _ _) hAN_meas
      have heq_τ : ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValue U (fun ω' ↦ min (τ ω') N) ω ∂μ =
          ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValueAtTop U ℱ μ τ ω ∂μ := by
        refine setIntegral_congr_fun hAN_m0 fun ω hω ↦ ?_
        have hωN : τ ω ≤ N := hω.2
        lift τ ω to ℕ using ((hωN.trans_lt (WithTop.coe_lt_top N)).ne) with k hk
        have hmin : min (τ ω) (N : WithTop ℕ) = (k : WithTop ℕ) := by
          rw [← hk]
          exact min_eq_left hωN
        exact (stoppedValue_of_eq (u := U) (τ := fun ω' ↦ min (τ ω') N) hmin).trans
          (stoppedValueAtTop_of_eq_coe hk.symm).symm
      exact hstep.trans_eq heq_τ
    exact (integral_le_of_nonneg_of_ae_tendsto hUπM_int hUπM_nonneg hUπ_meas hUπM_tend hUπM_bdd).2
  have hAfin_le : ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, stoppedValueAtTop U ℱ μ π ω ∂μ ≤
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, stoppedValueAtTop U ℱ μ τ ω ∂μ :=
    le_of_tendsto_of_tendsto
      (hτ.tendsto_setIntegral_inter_le_const hA hU_int_π)
      (hτ.tendsto_setIntegral_inter_le_const hA hU_int_τ)
      (Eventually.of_forall hAN_le)
  have hA_top_m0 : MeasurableSet (A ∩ {ω | τ ω = ⊤}) :=
    (iSup_le ℱ.le) _ (hA.1.inter hτ.measurableSet_eq_top_iSup)
  have hAtop_eq : ∫ ω in A ∩ {ω | τ ω = ⊤}, stoppedValueAtTop U ℱ μ π ω ∂μ =
      ∫ ω in A ∩ {ω | τ ω = ⊤}, stoppedValueAtTop U ℱ μ τ ω ∂μ := by
    refine setIntegral_congr_fun hA_top_m0 fun ω hω ↦ ?_
    have hτ_top : τ ω = ⊤ := hω.2
    have hπ_top : π ω = ⊤ := top_le_iff.mp (hτ_top ▸ hle ω)
    rw [stoppedValueAtTop_of_eq_top hπ_top, stoppedValueAtTop_of_eq_top hτ_top]
  have hunion : A = (A ∩ {ω | τ ω ≠ ⊤}) ∪ (A ∩ {ω | τ ω = ⊤}) := by
    ext ω
    by_cases h : τ ω = ⊤ <;> simp [h]
  have hdisj : Disjoint (A ∩ {ω | τ ω ≠ ⊤}) (A ∩ {ω | τ ω = ⊤}) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  rw [hunion, setIntegral_union hdisj hA_top_m0 hU_int_π.integrableOn hU_int_π.integrableOn,
    setIntegral_union hdisj hA_top_m0 hU_int_τ.integrableOn hU_int_τ.integrableOn, hAtop_eq]
  exact add_le_add_left hAfin_le _

/-- **Unbounded optional stopping (expectation monotonicity)** for uniformly integrable
submartingales: whenever `τ ≤ π`,
`∫ ω, stoppedValueAtTop Y ℱ μ τ ω ∂μ ≤ ∫ ω, stoppedValueAtTop Y ℱ μ π ω ∂μ`. -/
theorem Submartingale.integral_stoppedValueAtTop_mono
    (hY : Submartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π) (hle : τ ≤ π) :
    ∫ ω, stoppedValueAtTop Y ℱ μ τ ω ∂μ ≤ ∫ ω, stoppedValueAtTop Y ℱ μ π ω ∂μ := by
  calc ∫ ω, stoppedValueAtTop Y ℱ μ τ ω ∂μ
      ≤ ∫ ω, μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] ω ∂μ :=
        integral_mono_ae (hY.integrable_stoppedValueAtTop hui hτ) integrable_condExp
          (hY.ae_le_condExp_stoppedValueAtTop hui hτ hπ hle)
    _ = ∫ ω, stoppedValueAtTop Y ℱ μ π ω ∂μ := integral_condExp hτ.measurableSpace_le

end UniformlyIntegrableSubmartingale

section UniformlyIntegrableSupermartingale

private lemma uniformIntegrable_neg_process {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hui : UniformIntegrable Y 1 μ) :
    UniformIntegrable (-Y) 1 μ :=
  ⟨hui.unifIntegrable.neg, by simpa only [Pi.neg_apply, eLpNorm_neg] using hui.iSup_eLpNorm_lt⟩

private lemma stoppedValueAtTop_neg_ae_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} (Y : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) :
    stoppedValueAtTop (-Y) ℱ μ τ =ᵐ[μ] -stoppedValueAtTop Y ℱ μ τ := by
  filter_upwards [ℱ.limitProcess_neg Y] with ω hlim
  change stoppedValueAtTop (-Y) ℱ μ τ ω = -stoppedValueAtTop Y ℱ μ τ ω
  cases hτ : τ ω with
  | top =>
    rw [stoppedValueAtTop_of_eq_top hτ, stoppedValueAtTop_of_eq_top hτ]
    exact hlim
  | coe n =>
    rw [stoppedValueAtTop_of_eq_coe hτ, stoppedValueAtTop_of_eq_coe hτ]
    rfl

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {τ π : Ω → WithTop ℕ}

/-- Every real uniformly `L¹`-integrable supermartingale `Y` on a finite measure space satisfies
`μ[ℱ.limitProcess Y μ | ℱ n] ≤ᵐ[μ] Y n` at each finite date `n`. -/
theorem Supermartingale.condExp_limitProcess_ae_le
    (hY : Supermartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ) (n : ℕ) :
    μ[ℱ.limitProcess Y μ | ℱ n] ≤ᵐ[μ] Y n := by
  have hle := hY.neg.ae_le_condExp_limitProcess (uniformIntegrable_neg_process hui) n
  have hlim_neg : ℱ.limitProcess (-Y) μ =ᵐ[μ] -ℱ.limitProcess Y μ := ℱ.limitProcess_neg Y
  filter_upwards [hle, condExp_congr_ae hlim_neg, condExp_neg (ℱ.limitProcess Y μ) (ℱ n)]
    with ω h1 h2 h3
  have h4 : -Y n ω ≤ -(μ[ℱ.limitProcess Y μ | ℱ n] ω) := by
    calc -Y n ω ≤ μ[ℱ.limitProcess (-Y) μ | ℱ n] ω := h1
      _ = μ[-ℱ.limitProcess Y μ | ℱ n] ω := h2
      _ = -(μ[ℱ.limitProcess Y μ | ℱ n] ω) := h3
  linarith

/-- If `Y` is a real uniformly `L¹`-integrable supermartingale on a finite measure space, then
`stoppedValueAtTop Y ℱ μ τ` is integrable for every stopping time `τ`. -/
theorem Supermartingale.integrable_stoppedValueAtTop
    (hY : Supermartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ) (hτ : IsStoppingTime ℱ τ) :
    Integrable (stoppedValueAtTop Y ℱ μ τ) μ := by
  have hint := (hY.neg.integrable_stoppedValueAtTop (uniformIntegrable_neg_process hui) hτ).neg
  refine hint.congr ?_
  filter_upwards [stoppedValueAtTop_neg_ae_eq (ℱ := ℱ) (μ := μ) Y τ] with ω hω
  simp [hω]

/-- **Doob's unbounded optional stopping theorem for uniformly integrable supermartingales**: for a
real uniformly `L¹`-integrable supermartingale `Y` on a finite measure space and stopping times
`τ ≤ π`, `μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] ≤ᵐ[μ] stoppedValueAtTop Y ℱ μ τ`. -/
theorem Supermartingale.condExp_stoppedValueAtTop_ae_le
    (hY : Supermartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π) (hle : τ ≤ π) :
    μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] ≤ᵐ[μ] stoppedValueAtTop Y ℱ μ τ := by
  have hle_neg :=
    hY.neg.ae_le_condExp_stoppedValueAtTop (uniformIntegrable_neg_process hui) hτ hπ hle
  filter_upwards [hle_neg, stoppedValueAtTop_neg_ae_eq (ℱ := ℱ) (μ := μ) Y τ,
    condExp_congr_ae (m := hτ.measurableSpace) (stoppedValueAtTop_neg_ae_eq (ℱ := ℱ) (μ := μ) Y π),
    condExp_neg (stoppedValueAtTop Y ℱ μ π) hτ.measurableSpace] with ω h1 h2 h3 h4
  have h5 : -(stoppedValueAtTop Y ℱ μ τ ω) ≤
      -(μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] ω) := by
    calc -(stoppedValueAtTop Y ℱ μ τ ω)
        = stoppedValueAtTop (-Y) ℱ μ τ ω := h2.symm
      _ ≤ μ[stoppedValueAtTop (-Y) ℱ μ π | hτ.measurableSpace] ω := h1
      _ = μ[-stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] ω := h3
      _ = -(μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] ω) := h4
  linarith

/-- **Unbounded optional stopping (expectation antitonicity)** for uniformly integrable
supermartingales: whenever `τ ≤ π`,
`∫ ω, stoppedValueAtTop Y ℱ μ π ω ∂μ ≤ ∫ ω, stoppedValueAtTop Y ℱ μ τ ω ∂μ`. -/
theorem Supermartingale.integral_stoppedValueAtTop_antitone
    (hY : Supermartingale Y ℱ μ) (hui : UniformIntegrable Y 1 μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π) (hle : τ ≤ π) :
    ∫ ω, stoppedValueAtTop Y ℱ μ π ω ∂μ ≤ ∫ ω, stoppedValueAtTop Y ℱ μ τ ω ∂μ := by
  calc ∫ ω, stoppedValueAtTop Y ℱ μ π ω ∂μ
      = ∫ ω, μ[stoppedValueAtTop Y ℱ μ π | hτ.measurableSpace] ω ∂μ :=
        (integral_condExp hτ.measurableSpace_le).symm
    _ ≤ ∫ ω, stoppedValueAtTop Y ℱ μ τ ω ∂μ :=
        integral_mono_ae integrable_condExp (hY.integrable_stoppedValueAtTop hui hτ)
          (hY.condExp_stoppedValueAtTop_ae_le hui hτ hπ hle)

end UniformlyIntegrableSupermartingale

end MeasureTheory
