module

public import PaperLib.Probability.Martingale.OptionalStopping.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Probability.Process.StoppedValue

/-!
# Unbounded Optional Sampling and Optional Stopping for Uniformly Integrable Martingales

This module develops unbounded optional sampling and optional stopping for Banach-valued closed
martingales and real-valued uniformly `L¹`-integrable martingales on finite measure spaces, using
the extended stopped value `MeasureTheory.stoppedValueAtTop` from
`PaperLib.Probability.Martingale.OptionalStopping.Basic`, together with nontrivial sharpness
witnesses showing both the necessity of extending `stoppedValue` at `⊤` and the necessity of
uniform integrability.

## Main declarations

* `MeasureTheory.IsStoppingTime.measurableSet_eq_top_iSup`,
  `MeasureTheory.IsStoppingTime.tendsto_setIntegral_inter_le_const`: `⨆ n, ℱ n`-measurability of
  `{τ = ⊤}` and dominated-convergence exhaustion of set integrals on `A ∩ {τ ≠ ⊤}` by
  `A ∩ {τ ≤ N}`.
* `MeasureTheory.Martingale.integrable_stoppedValueAtTop_of_ae_eq_condExp`,
  `MeasureTheory.Martingale.stoppedValueAtTop_ae_eq_condExp_of_ae_eq_condExp`: Banach-space closed
  martingale optional sampling at arbitrary unbounded stopping times.
* `MeasureTheory.Martingale.integrable_stoppedValueAtTop`,
  `MeasureTheory.Martingale.stoppedValueAtTop_ae_eq_condExp_limitProcess`,
  `MeasureTheory.Martingale.uniformIntegrable_stoppedValueAtTop`,
  `MeasureTheory.Martingale.condExp_stoppedValueAtTop_ae_eq`,
  `MeasureTheory.Martingale.stoppedValueAtTop_min_ae_eq_condExp`,
  `MeasureTheory.Martingale.integral_stoppedValueAtTop_eq_zero`,
  `MeasureTheory.Martingale.integral_stoppedValueAtTop_eq_limitProcess`,
  `MeasureTheory.Martingale.integral_stoppedValueAtTop_eq`: Doob's unbounded optional
  sampling, uniform integrability across arbitrary stopping-time families, and optional stopping
  identities for uniformly integrable real martingales.
* `MeasureTheory.exists_ui_martingale_integral_stoppedValue_ne`,
  `MeasureTheory.exists_martingale_not_uniformIntegrable_integral_stoppedValueAtTop_ne`:
  nontrivial sharpness witnesses demonstrating (1) failure of naive `stoppedValue` vs success of
  `stoppedValueAtTop` on `Bool` for a uniformly integrable martingale at an unbounded stopping time,
  and (2) failure of unbounded optional stopping for a non-uniformly-integrable martingale on `ℕ`.
-/

public section

open Filter
open scoped Topology ENNReal NNReal MeasureTheory

namespace MeasureTheory

/-! ### Banach-space closed martingale optional sampling -/

section BanachClosedMartingale

private lemma stoppedValue_min_const_ae_eq_condExp {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → E} {Z : Ω → E}
    {τ : Ω → WithTop ℕ} (hX : Martingale X ℱ μ) (hcond : ∀ n, X n =ᵐ[μ] μ[Z | ℱ n])
    (hτ : IsStoppingTime ℱ τ) (N : ℕ) :
    stoppedValue X (fun ω ↦ min (τ ω) N) =ᵐ[μ] μ[Z | (hτ.min_const N).measurableSpace] := by
  have hb : ∀ ω, min (τ ω) N ≤ (N : WithTop ℕ) := fun _ ↦ min_le_right _ _
  calc stoppedValue X (fun ω ↦ min (τ ω) N)
      =ᵐ[μ] μ[X N | (hτ.min_const N).measurableSpace] :=
        hX.stoppedValue_ae_eq_condExp_of_le_const (hτ.min_const N) hb
    _ =ᵐ[μ] μ[μ[Z | ℱ N] | (hτ.min_const N).measurableSpace] := condExp_congr_ae (hcond N)
    _ =ᵐ[μ] μ[Z | (hτ.min_const N).measurableSpace] :=
        condExp_condExp_of_le ((hτ.min_const N).measurableSpace_le_of_le_const hb) (ℱ.le N)

/-- For a discrete-time stopping time `τ : Ω → WithTop ℕ`, the event `{ω | τ ω = ⊤}` is measurable
with respect to the supremum σ-algebra `⨆ n, ℱ n`. -/
theorem IsStoppingTime.measurableSet_eq_top_iSup {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[⨆ n, ℱ n] {ω | τ ω = ⊤} := by
  have hcompl : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω ≤ n})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    cases τ ω with
    | top => simp
    | coe n =>
      simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
      exact ⟨n, le_rfl⟩
  rw [hcompl]
  exact (MeasurableSet.iUnion fun n ↦ le_iSup ℱ n _ (hτ n)).compl

/-- For a discrete-time stopping time `τ`, an `ℱ_τ`-measurable event `A`, and an integrable function
`g`, the set integrals of `g` over `A ∩ {τ ≤ N}` converge to the set integral over `A ∩ {τ ≠ ⊤}`
as `N → ∞`. -/
theorem IsStoppingTime.tendsto_setIntegral_inter_le_const {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) {g : Ω → E} (hg : Integrable g μ) :
    Tendsto (fun N : ℕ ↦ ∫ ω in A ∩ {ω | τ ω ≤ N}, g ω ∂μ)
      atTop (𝓝 (∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g ω ∂μ)) := by
  have hA_m0 : MeasurableSet A := hτ.measurableSpace_le A hA
  have hAN_m0 (N : ℕ) : MeasurableSet (A ∩ {ω | τ ω ≤ N}) :=
    hA_m0.inter (ℱ.le N _ (hτ N))
  have hAfin_m0 : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    hA_m0.inter ((iSup_le ℱ.le) _ hτ.measurableSet_eq_top_iSup).compl
  simp_rw [← integral_indicator (hAN_m0 _), ← integral_indicator hAfin_m0]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖g ω‖)
    (fun N ↦ hg.aestronglyMeasurable.indicator (hAN_m0 N)) hg.norm
    (fun _ ↦ ae_of_all μ fun ω ↦ norm_indicator_le_norm_self g ω)
    (ae_of_all μ fun ω ↦ ?_)
  by_cases hωA : ω ∈ A
  · cases hτω : τ ω with
    | top => simp [hωA, hτω]
    | coe k =>
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun N hN ↦ ?_
      have hmem1 : ω ∈ A ∩ {ω' | τ ω' ≤ N} := ⟨hωA, by simp [hτω, hN]⟩
      have hmem2 : ω ∈ A ∩ {ω' | τ ω' ≠ ⊤} := ⟨hωA, by simp [hτω]⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
  · simp [hωA]

/-- Let `X : ℕ → Ω → E` be a Banach-valued martingale on a finite measure space closed by an
integrable random variable `Z` (`X n =ᵐ[μ] μ[Z | ℱ n]`) and converging almost surely to
`ℱ.limitProcess X μ`. Then `stoppedValueAtTop X ℱ μ τ` is Bochner integrable for every (possibly
unbounded) stopping time `τ`. No separability or second-countability assumption on `E` is needed. -/
theorem Martingale.integrable_stoppedValueAtTop_of_ae_eq_condExp
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → E} {Z : Ω → E}
    {τ : Ω → WithTop ℕ} (hX : Martingale X ℱ μ) (hZ : Integrable Z μ)
    (hcond : ∀ n, X n =ᵐ[μ] μ[Z | ℱ n])
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)))
    (hτ : IsStoppingTime ℱ τ) :
    Integrable (stoppedValueAtTop X ℱ μ τ) μ := by
  have hZ_lp : MemLp Z 1 μ := memLp_one_iff_integrable.mpr hZ
  have hui_cond : UniformIntegrable (fun N : ℕ ↦ μ[Z | (hτ.min_const N).measurableSpace]) 1 μ :=
    hZ_lp.uniformIntegrable_condExp le_rfl ENNReal.one_ne_top
      fun N ↦ (hτ.min_const N).measurableSpace_le
  have hui : UniformIntegrable (fun N : ℕ ↦ stoppedValue X (fun ω ↦ min (τ ω) N)) 1 μ :=
    hui_cond.ae_eq fun N ↦ (stoppedValue_min_const_ae_eq_condExp hX hcond hτ N).symm
  refine hui.integrable_of_ae_tendsto (u := atTop) ?_
  filter_upwards [hlim] with ω hω
  exact tendsto_stoppedValue_min_const_stoppedValueAtTop hω

/-- **Closed martingale unbounded optional sampling** in a Banach space `E`: if `X : ℕ → Ω → E` is a
martingale on a finite measure space closed by `Z ∈ L¹(μ; E)` (`X n =ᵐ[μ] μ[Z | ℱ n]`) such that
`X n → ℱ.limitProcess X μ` almost surely and `μ[Z | ⨆ n, ℱ n] =ᵐ[μ] ℱ.limitProcess X μ`, then
`stoppedValueAtTop X ℱ μ τ =ᵐ[μ] μ[Z | hτ.measurableSpace]` for every stopping time `τ`. -/
theorem Martingale.stoppedValueAtTop_ae_eq_condExp_of_ae_eq_condExp
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → E} {Z : Ω → E}
    {τ : Ω → WithTop ℕ} (hX : Martingale X ℱ μ) (hZ : Integrable Z μ)
    (hcond : ∀ n, X n =ᵐ[μ] μ[Z | ℱ n])
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)))
    (hlim_eq : μ[Z | ⨆ n, ℱ n] =ᵐ[μ] ℱ.limitProcess X μ)
    (hτ : IsStoppingTime ℱ τ) :
    stoppedValueAtTop X ℱ μ τ =ᵐ[μ] μ[Z | hτ.measurableSpace] := by
  have hint_top : Integrable (stoppedValueAtTop X ℱ μ τ) μ :=
    hX.integrable_stoppedValueAtTop_of_ae_eq_condExp hZ hcond hlim hτ
  have hmeas_top : StronglyMeasurable[hτ.measurableSpace] (stoppedValueAtTop X ℱ μ τ) :=
    hX.stronglyAdapted.stronglyMeasurable_stoppedValueAtTop hτ
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hZ
    (fun _ _ _ ↦ hint_top.integrableOn) (fun A hA _ ↦ ?_) hmeas_top.aestronglyMeasurable
  have hA_top_iSup : MeasurableSet[⨆ n, ℱ n] (A ∩ {ω | τ ω = ⊤}) :=
    hA.1.inter hτ.measurableSet_eq_top_iSup
  have hle_iSup : ⨆ n, ℱ n ≤ m0 := iSup_le ℱ.le
  have hA_top_m0 : MeasurableSet (A ∩ {ω | τ ω = ⊤}) := hle_iSup _ hA_top_iSup
  have hfin_int : ∀ N : ℕ,
      ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValueAtTop X ℱ μ τ ω ∂μ =
        ∫ ω in A ∩ {ω | τ ω ≤ N}, Z ω ∂μ := by
    intro N
    have hAN_meas : MeasurableSet[(hτ.min_const N).measurableSpace] (A ∩ {ω | τ ω ≤ N}) :=
      (hτ.measurableSet_inter_le_const_iff A N).mp (hA.inter (hτ.measurableSet_le' N))
    have hAN_m0 : MeasurableSet (A ∩ {ω | τ ω ≤ N}) :=
      (hτ.min_const N).measurableSpace_le _ hAN_meas
    have h1 : ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValueAtTop X ℱ μ τ ω ∂μ =
        ∫ ω in A ∩ {ω | τ ω ≤ N}, stoppedValue X (fun ω' ↦ min (τ ω') N) ω ∂μ := by
      refine setIntegral_congr_fun hAN_m0 fun ω hω ↦ ?_
      have hωN : τ ω ≤ N := hω.2
      lift τ ω to ℕ using ((hωN.trans_lt (WithTop.coe_lt_top N)).ne) with k hk
      have hmin : min (τ ω) (N : WithTop ℕ) = (k : WithTop ℕ) := by
        rw [← hk]
        exact min_eq_left hωN
      exact (stoppedValueAtTop_of_eq_coe hk.symm).trans
        (stoppedValue_of_eq (u := X) (τ := fun ω' ↦ min (τ ω') N) hmin).symm
    rw [h1, setIntegral_congr_ae hAN_m0
      ((stoppedValue_min_const_ae_eq_condExp hX hcond hτ N).mono fun _ h _ ↦ h),
      setIntegral_condExp (hτ.min_const N).measurableSpace_le hZ hAN_meas]
  have h_eq_fin : ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, stoppedValueAtTop X ℱ μ τ ω ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, Z ω ∂μ :=
    tendsto_nhds_unique (hτ.tendsto_setIntegral_inter_le_const hA hint_top)
      ((hτ.tendsto_setIntegral_inter_le_const hA hZ).congr fun N ↦ (hfin_int N).symm)
  have h_eq_top : ∫ ω in A ∩ {ω | τ ω = ⊤}, stoppedValueAtTop X ℱ μ τ ω ∂μ =
      ∫ ω in A ∩ {ω | τ ω = ⊤}, Z ω ∂μ := by
    have h1 : ∫ ω in A ∩ {ω | τ ω = ⊤}, stoppedValueAtTop X ℱ μ τ ω ∂μ =
        ∫ ω in A ∩ {ω | τ ω = ⊤}, ℱ.limitProcess X μ ω ∂μ :=
      setIntegral_congr_fun hA_top_m0 fun _ hω ↦ stoppedValueAtTop_of_eq_top hω.2
    rw [h1, ← setIntegral_congr_ae hA_top_m0 (hlim_eq.mono fun _ h _ ↦ h),
      setIntegral_condExp hle_iSup hZ hA_top_iSup]
  have hunion : A = (A ∩ {ω | τ ω ≠ ⊤}) ∪ (A ∩ {ω | τ ω = ⊤}) := by
    ext ω
    by_cases h : τ ω = ⊤ <;> simp [h]
  have hdisj : Disjoint (A ∩ {ω | τ ω ≠ ⊤}) (A ∩ {ω | τ ω = ⊤}) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  rw [hunion, setIntegral_union hdisj hA_top_m0 hint_top.integrableOn hint_top.integrableOn,
    setIntegral_union hdisj hA_top_m0 hZ.integrableOn hZ.integrableOn, h_eq_fin, h_eq_top]

end BanachClosedMartingale

/-! ### Unbounded optional sampling and optional stopping for uniformly integrable martingales -/

section UniformlyIntegrableMartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ π : Ω → WithTop ℕ}

/-- If `X` is a real uniformly `L¹`-integrable martingale on a finite measure space, then
`stoppedValueAtTop X ℱ μ τ` is integrable for every stopping time `τ`. -/
theorem Martingale.integrable_stoppedValueAtTop (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) (hτ : IsStoppingTime ℱ τ) :
    Integrable (stoppedValueAtTop X ℱ μ τ) μ :=
  hX.integrable_stoppedValueAtTop_of_ae_eq_condExp
    ((hX.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt one_ne_zero).integrable le_rfl)
    (hX.ae_eq_condExp_limitProcess hui)
    (hX.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui) hτ

/-- **Doob's unbounded optional sampling (limit-closure form)**: for a real uniformly
`L¹`-integrable martingale `X` on a finite measure space and any stopping time `τ`,
`stoppedValueAtTop X ℱ μ τ =ᵐ[μ] μ[ℱ.limitProcess X μ | hτ.measurableSpace]`. -/
theorem Martingale.stoppedValueAtTop_ae_eq_condExp_limitProcess (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) (hτ : IsStoppingTime ℱ τ) :
    stoppedValueAtTop X ℱ μ τ =ᵐ[μ] μ[ℱ.limitProcess X μ | hτ.measurableSpace] := by
  have hlim_int : Integrable (ℱ.limitProcess X μ) μ :=
    (hX.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt one_ne_zero).integrable le_rfl
  refine hX.stoppedValueAtTop_ae_eq_condExp_of_ae_eq_condExp hlim_int
    (hX.ae_eq_condExp_limitProcess hui)
    (hX.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui) ?_ hτ
  exact (condExp_of_stronglyMeasurable (iSup_le ℱ.le)
    ℱ.stronglyMeasurable_limitProcess hlim_int).eventuallyEq

/-- For a real uniformly `L¹`-integrable martingale `X` on a finite measure space, the family
`fun i ↦ stoppedValueAtTop X ℱ μ (σ i)` indexed by any family of stopping times `σ` is uniformly
`L¹`-integrable. -/
theorem Martingale.uniformIntegrable_stoppedValueAtTop {κ : Type*} (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) {σ : κ → Ω → WithTop ℕ}
    (hσ : ∀ i, IsStoppingTime ℱ (σ i)) :
    UniformIntegrable (fun i ↦ stoppedValueAtTop X ℱ μ (σ i)) 1 μ := by
  have hlim_int : Integrable (ℱ.limitProcess X μ) μ :=
    (hX.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt one_ne_zero).integrable le_rfl
  exact (hlim_int.uniformIntegrable_condExp fun i ↦ (hσ i).measurableSpace_le).ae_eq
    fun i ↦ (hX.stoppedValueAtTop_ae_eq_condExp_limitProcess hui (hσ i)).symm

/-- **Doob's unbounded optional sampling theorem**: for a real uniformly `L¹`-integrable martingale
`X` on a finite measure space and arbitrary stopping times `τ ≤ π`,
`μ[stoppedValueAtTop X ℱ μ π | hτ.measurableSpace] =ᵐ[μ] stoppedValueAtTop X ℱ μ τ`. -/
theorem Martingale.condExp_stoppedValueAtTop_ae_eq (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π)
    (hle : τ ≤ π) :
    μ[stoppedValueAtTop X ℱ μ π | hτ.measurableSpace] =ᵐ[μ] stoppedValueAtTop X ℱ μ τ := by
  calc μ[stoppedValueAtTop X ℱ μ π | hτ.measurableSpace]
      =ᵐ[μ] μ[μ[ℱ.limitProcess X μ | hπ.measurableSpace] | hτ.measurableSpace] :=
        condExp_congr_ae (hX.stoppedValueAtTop_ae_eq_condExp_limitProcess hui hπ)
    _ =ᵐ[μ] μ[ℱ.limitProcess X μ | hτ.measurableSpace] :=
        condExp_condExp_of_le (hτ.measurableSpace_mono hπ hle) hπ.measurableSpace_le
    _ =ᵐ[μ] stoppedValueAtTop X ℱ μ τ :=
        (hX.stoppedValueAtTop_ae_eq_condExp_limitProcess hui hτ).symm

/-- **Unbounded optional sampling for `min τ π`**: for a real uniformly `L¹`-integrable martingale
`X` on a finite measure space and arbitrary stopping times `τ, π`, conditioning
`stoppedValueAtTop X ℱ μ π` on `hτ.measurableSpace` recovers
`stoppedValueAtTop X ℱ μ (fun ω ↦ min (τ ω) (π ω))` almost everywhere. -/
theorem Martingale.stoppedValueAtTop_min_ae_eq_condExp (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π) :
    stoppedValueAtTop X ℱ μ (fun ω ↦ min (τ ω) (π ω)) =ᵐ[μ]
      μ[stoppedValueAtTop X ℱ μ π | hτ.measurableSpace] := by
  have h1 : stoppedValueAtTop X ℱ μ (fun ω ↦ min (τ ω) (π ω)) =ᵐ[μ]
      μ[stoppedValueAtTop X ℱ μ π | (hτ.min hπ).measurableSpace] :=
    (hX.condExp_stoppedValueAtTop_ae_eq hui (hτ.min hπ) hπ fun _ ↦ min_le_right _ _).symm
  refine h1.trans (ae_of_ae_restrict_of_ae_restrict_compl {ω | τ ω ≤ π ω} ?_ ?_)
  · exact condExp_min_stopping_time_ae_eq_restrict_le hτ hπ
  · have hmeas_π : StronglyMeasurable[hπ.measurableSpace] (stoppedValueAtTop X ℱ μ π) :=
      hX.stronglyAdapted.stronglyMeasurable_stoppedValueAtTop hπ
    have hint_π : Integrable (stoppedValueAtTop X ℱ μ π) μ :=
      hX.integrable_stoppedValueAtTop hui hπ
    have hself_π : μ[stoppedValueAtTop X ℱ μ π | hπ.measurableSpace] = stoppedValueAtTop X ℱ μ π :=
      condExp_of_stronglyMeasurable hπ.measurableSpace_le hmeas_π hint_π
    have hA : MeasurableSet[hπ.measurableSpace] {ω | π ω ≤ τ ω} :=
      hπ.measurableSet_le_stopping_time hτ
    have hB : MeasurableSet[hτ.measurableSpace] {ω | π ω ≤ τ ω} :=
      hπ.measurableSet_stopping_time_le hτ
    have hrest_τ : μ[stoppedValueAtTop X ℱ μ π | hτ.measurableSpace]
        =ᵐ[μ.restrict {ω | π ω ≤ τ ω}] stoppedValueAtTop X ℱ μ π := by
      rw [ae_eq_restrict_iff_indicator_ae_eq (hπ.measurableSpace_le _ hA)]
      refine (condExp_indicator hint_π hB).symm.trans ?_
      refine (condExp_of_stronglyMeasurable hτ.measurableSpace_le ?_
        (hint_π.indicator (hπ.measurableSpace_le _ hA))).eventuallyEq
      refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hA
        (fun t ht ↦ ?_) (hmeas_π.indicator hA) (fun _ hω ↦ Set.indicator_of_notMem hω _)
      rw [Set.inter_comm, hπ.measurableSet_inter_le_iff hτ,
        IsStoppingTime.measurableSet_min_iff hπ hτ] at ht
      simpa only [Set.inter_comm] using ht.2
    have heq : μ[stoppedValueAtTop X ℱ μ π | (hτ.min hπ).measurableSpace]
        =ᵐ[μ.restrict {ω | π ω ≤ τ ω}] μ[stoppedValueAtTop X ℱ μ π | hτ.measurableSpace] := by
      calc μ[stoppedValueAtTop X ℱ μ π | (hτ.min hπ).measurableSpace]
          = μ[stoppedValueAtTop X ℱ μ π | (hπ.min hτ).measurableSpace] := by
              rw [hτ.measurableSpace_min hπ, hπ.measurableSpace_min hτ, inf_comm]
        _ =ᵐ[μ.restrict {ω | π ω ≤ τ ω}] stoppedValueAtTop X ℱ μ π := by
              simpa only [hself_π] using
                condExp_min_stopping_time_ae_eq_restrict_le
                  (μ := μ) (f := stoppedValueAtTop X ℱ μ π) hπ hτ
        _ =ᵐ[μ.restrict {ω | π ω ≤ τ ω}] μ[stoppedValueAtTop X ℱ μ π | hτ.measurableSpace] :=
              hrest_τ.symm
    rw [ae_restrict_iff' (hτ.measurableSpace_le _ (hτ.measurableSet_le_stopping_time hπ).compl)]
    rw [EventuallyEq, ae_restrict_iff' (hπ.measurableSpace_le _ hA)] at heq
    filter_upwards [heq] with ω hω hmem
    exact hω (not_le.mp hmem).le

/-- **Unbounded optional stopping (expectation at `0`)**: for a real uniformly `L¹`-integrable
martingale `X` on a finite measure space and any stopping time `τ`,
`∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValueAtTop_eq_zero (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have hae := hX.condExp_stoppedValueAtTop_ae_eq hui (isStoppingTime_const ℱ (0 : ℕ)) hτ fun ω ↦
    by cases τ ω <;> simp
  calc ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ
      = ∫ ω,
          μ[stoppedValueAtTop X ℱ μ τ | (isStoppingTime_const ℱ (0 : ℕ)).measurableSpace] ω ∂μ :=
        (integral_condExp (isStoppingTime_const ℱ (0 : ℕ)).measurableSpace_le).symm
    _ = ∫ ω, stoppedValueAtTop X ℱ μ (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂μ := integral_congr_ae hae
    _ = ∫ ω, X 0 ω ∂μ := by simp

/-- **Unbounded optional stopping (expectation at `∞`)**: for a real uniformly `L¹`-integrable
martingale `X` on a finite measure space and any stopping time `τ`,
`∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, ℱ.limitProcess X μ ω ∂μ`. -/
theorem Martingale.integral_stoppedValueAtTop_eq_limitProcess (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, ℱ.limitProcess X μ ω ∂μ := by
  calc ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ
      = ∫ ω, μ[ℱ.limitProcess X μ | hτ.measurableSpace] ω ∂μ :=
        integral_congr_ae (hX.stoppedValueAtTop_ae_eq_condExp_limitProcess hui hτ)
    _ = ∫ ω, ℱ.limitProcess X μ ω ∂μ := integral_condExp hτ.measurableSpace_le

/-- **Unbounded optional stopping (any two stopping times)**: for a real uniformly `L¹`-integrable
martingale `X` on a finite measure space and any two stopping times `τ, π` (in particular whenever
`τ ≤ π`), `∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, stoppedValueAtTop X ℱ μ π ω ∂μ`. -/
theorem Martingale.integral_stoppedValueAtTop_eq (hX : Martingale X ℱ μ)
    (hui : UniformIntegrable X 1 μ) (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π) :
    ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, stoppedValueAtTop X ℱ μ π ω ∂μ :=
  (hX.integral_stoppedValueAtTop_eq_limitProcess hui hτ).trans
    (hX.integral_stoppedValueAtTop_eq_limitProcess hui hπ).symm

end UniformlyIntegrableMartingale

/-! ### Nontriviality and sharpness witnesses -/

section Witnesses

private def stepFiltration (m : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n ≤ m then ⊥ else (inferInstance : MeasurableSpace Bool)
  mono' i j hij := by
    dsimp only
    split_ifs with him hjm
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' n := by
    split_ifs
    · exact bot_le
    · exact le_rfl

private def stepMartingale (m : ℕ) (n : ℕ) (b : Bool) : ℝ :=
  if n ≤ m then 0 else if b then 1 else -1

private def stepStoppingTime (m : ℕ) (b : Bool) : WithTop ℕ :=
  if b then ((m + 1 : ℕ) : WithTop ℕ) else ⊤

private lemma isStoppingTime_stepStoppingTime (m : ℕ) :
    IsStoppingTime (stepFiltration m) (stepStoppingTime m) := by
  intro n
  change MeasurableSet[stepFiltration m n] {ω | stepStoppingTime m ω ≤ (n : WithTop ℕ)}
  by_cases hnm : n ≤ m
  · have hseq : stepFiltration m n = ⊥ := by simp [stepFiltration, hnm]
    have hemp : {ω : Bool | stepStoppingTime m ω ≤ (n : WithTop ℕ)} = ∅ := by
      ext b
      cases b
      · simp [stepStoppingTime]
      · simp only [stepStoppingTime, ↓reduceIte, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact not_le.mpr (WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hnm))
    rw [hseq, hemp]
    exact @MeasurableSet.empty _ ⊥
  · have hseq : stepFiltration m n = (inferInstance : MeasurableSpace Bool) := by
      simp [stepFiltration, hnm]
    rw [hseq]
    exact MeasurableSet.of_discrete

private lemma martingale_stepMartingale (m : ℕ) :
    Martingale (stepMartingale m) (stepFiltration m)
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) := by
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ ?_) (fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _) (fun n s hs ↦ ?_)
  · by_cases hnm : n ≤ m
    · have hseq : stepFiltration m n = ⊥ := by simp [stepFiltration, hnm]
      have hzero : stepMartingale m n = 0 := by ext b; simp [stepMartingale, hnm]
      rw [hseq, hzero]
      exact stronglyMeasurable_zero
    · have hseq : stepFiltration m n = (inferInstance : MeasurableSpace Bool) := by
        simp [stepFiltration, hnm]
      rw [hseq]
      exact StronglyMeasurable.of_discrete
  · by_cases hnm : n ≤ m
    · have hseq : stepFiltration m n = ⊥ := by simp [stepFiltration, hnm]
      rw [hseq] at hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, ProbabilityTheory.integral_bernoulliMeasure]
        by_cases hn1 : n + 1 ≤ m
        · simp [stepMartingale, hnm, hn1]
        · simp only [stepMartingale, hnm, hn1, ↓reduceIte, Bool.false_eq_true]
          norm_num
    · have hn1 : ¬ n + 1 ≤ m := by omega
      have heq : stepMartingale m n = stepMartingale m (n + 1) := by
        ext b; simp [stepMartingale, hnm, hn1]
      rw [heq]

private lemma uniformIntegrable_stepMartingale (m : ℕ) :
    UniformIntegrable (stepMartingale m) 1
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun _ ↦ StronglyMeasurable.aestronglyMeasurable .of_discrete) fun _ _ ↦ ⟨2, fun n ↦ ?_⟩
  have hzero : {b : Bool | (2 : ℝ≥0) ≤ ‖stepMartingale m n b‖₊}.indicator
      (stepMartingale m n) = 0 := by
    ext b
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    have hb : ‖stepMartingale m n b‖ ≤ 1 := by
      dsimp only [stepMartingale]
      split_ifs <;> norm_num
    have h2 : (2 : ℝ) ≤ ‖stepMartingale m n b‖ := by exact_mod_cast h
    linarith
  simp [hzero]

/-- **Positive & sharpness witness (`stoppedValueAtTop` vs `stoppedValue`)**: on the nontrivial
carrier `Bool` equipped with a probability measure, there exist a filtration `ℱ`, a non-constant
uniformly `L¹`-integrable martingale `X`, and an unbounded stopping time `τ` taking the value `⊤`
with positive probability such that Mathlib's fallback `stoppedValue X τ` fails optional stopping
(`∫ stoppedValue X τ ∂μ ≠ ∫ X 0 ∂μ`), whereas `stoppedValueAtTop X ℱ μ τ` preserves exact
expectation (`∫ stoppedValueAtTop X ℱ μ τ ∂μ = ∫ X 0 ∂μ`). -/
theorem exists_ui_martingale_integral_stoppedValue_ne :
    ∃ (X : ℕ → Bool → ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (μ : Measure Bool) (τ : Bool → WithTop ℕ),
      IsProbabilityMeasure μ ∧ Martingale X ℱ μ ∧ UniformIntegrable X 1 μ ∧
      (∃ n b, X n b ≠ X 0 b) ∧
      IsStoppingTime ℱ τ ∧ μ {b | τ b = ⊤} ≠ 0 ∧
      ∫ b, stoppedValue X τ b ∂μ ≠ ∫ b, X 0 b ∂μ ∧
      ∫ b, stoppedValueAtTop X ℱ μ τ b ∂μ = ∫ b, X 0 b ∂μ := by
  let m := (⊤ : WithTop ℕ).untopA
  have hmg := martingale_stepMartingale m
  have hui := uniformIntegrable_stepMartingale m
  have hst := isStoppingTime_stepStoppingTime m
  refine ⟨stepMartingale m, stepFiltration m,
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩,
    stepStoppingTime m, inferInstance, hmg, hui, ⟨m + 1, true, by simp [stepMartingale]⟩, hst,
    ?_, ?_, hmg.integral_stoppedValueAtTop_eq_zero hui hst⟩
  · have hset : {b : Bool | stepStoppingTime m b = ⊤} = {false} := by
      ext b; cases b <;> simp [stepStoppingTime]
    rw [hset, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp)]
    intro h0
    have h0' : ((unitInterval.toNNReal (unitInterval.symm
        ⟨1 / 2, by constructor <;> norm_num⟩) : ℝ≥0) : ℝ) = 0 := by
      exact_mod_cast ENNReal.coe_eq_zero.mp h0
    rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at h0'
    norm_num at h0'
  · rw [ProbabilityTheory.integral_bernoulliMeasure, ProbabilityTheory.integral_bernoulliMeasure]
    have htrue : stoppedValue (stepMartingale m) (stepStoppingTime m) true = 1 := by
      have ht : stepStoppingTime m true = ((m + 1 : ℕ) : WithTop ℕ) := rfl
      rw [stoppedValue_of_eq ht]
      simp [stepMartingale]
    have hfalse : stoppedValue (stepMartingale m) (stepStoppingTime m) false = 0 := by
      simp [stoppedValue, stepStoppingTime, stepMartingale, m]
    have h0t : stepMartingale m 0 true = 0 := by simp [stepMartingale]
    have h0f : stepMartingale m 0 false = 0 := by simp [stepMartingale]
    rw [htrue, hfalse, h0t, h0f]
    norm_num

private noncomputable def geomWeight (k : ℕ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) ^ (k + 1)

private noncomputable def geomMeasure : Measure ℕ :=
  Measure.count.withDensity geomWeight

private lemma tsum_geomWeight_from (n : ℕ) :
    (∑' k : ℕ, geomWeight (n + k)) = (1 / 2 : ℝ≥0∞) ^ n := by
  simp only [geomWeight]
  have h1 : ∀ k : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + k + 1) =
      (1 / 2 : ℝ≥0∞) ^ n * ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k) := fun k ↦ by ring
  simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := ENNReal.sub_half ENNReal.one_ne_top
  rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by finiteness), mul_one]

/-- The geometric weight measure `geomMeasure` on `ℕ` is a probability measure. -/
private instance instIsProbabilityMeasureGeomMeasure : IsProbabilityMeasure geomMeasure := by
  constructor
  rw [geomMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  simpa using tsum_geomWeight_from 0

private def geomFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq n := MeasurableSpace.comap (fun k : ℕ ↦ min k n) inferInstance
  mono' i j hij := by
    dsimp only
    have hcomp : (fun k : ℕ ↦ min k i) = (fun k : ℕ ↦ min k i) ∘ (fun k : ℕ ↦ min k j) := by
      ext k; simp [min_assoc, min_eq_right hij]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  le' _ := Measurable.of_discrete.comap_le

private noncomputable def doublingMartingale (n : ℕ) (k : ℕ) : ℝ :=
  if k < n then 0 else (2 : ℝ) ^ n

private lemma geomMeasure_Ici (n : ℕ) :
    geomMeasure (Set.Ici n) = (1 / 2 : ℝ≥0∞) ^ n := by
  rw [geomMeasure, withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count]
  let f : ℕ → ℝ≥0∞ := (Set.Ici n).indicator geomWeight
  have hinj : Function.Injective (fun k : ℕ ↦ n + k) := add_right_injective n
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ ↦ n + k) := by
    intro m hm
    have hmn : n ≤ m := by
      by_contra hlt
      exact hm (Set.indicator_of_notMem (by simp [hlt]) _)
    exact ⟨m - n, Nat.add_sub_of_le hmn⟩
  rw [← Function.Injective.tsum_eq hinj hsupp]
  have htail : ∀ k : ℕ, f (n + k) = geomWeight (n + k) := fun k ↦
    Set.indicator_of_mem (Set.mem_Ici.mpr (Nat.le_add_right n k)) _
  simp_rw [htail]
  exact tsum_geomWeight_from n

private lemma integrable_doublingMartingale (n : ℕ) :
    Integrable (doublingMartingale n) geomMeasure := by
  refine Integrable.of_bound
    (StronglyMeasurable.aestronglyMeasurable .of_discrete) ((2 : ℝ) ^ n)
    (ae_of_all _ fun _ ↦ ?_)
  dsimp only [doublingMartingale]
  split_ifs <;> simp

private lemma setIntegral_doublingMartingale_Ici (n m : ℕ) (hnm : n ≤ m) :
    ∫ k in Set.Ici m, doublingMartingale n k ∂geomMeasure =
      (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ m) := by
  have hcongr : ∫ k in Set.Ici m, doublingMartingale n k ∂geomMeasure =
      ∫ _ in Set.Ici m, ((2 : ℝ) ^ n) ∂geomMeasure := by
    refine setIntegral_congr_fun MeasurableSet.of_discrete fun k hk ↦ ?_
    have hkn : ¬ k < n := not_lt.mpr (hnm.trans hk)
    simp [doublingMartingale, hkn]
  rw [hcongr, setIntegral_const, Measure.real, geomMeasure_Ici m, smul_eq_mul, mul_comm]
  simp

private lemma martingale_doublingMartingale :
    Martingale doublingMartingale geomFiltration geomMeasure := by
  classical
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ ?_) integrable_doublingMartingale (fun n s hs ↦ ?_)
  · have heq : doublingMartingale n =
        (fun m : ℕ ↦ if m < n then (0 : ℝ) else (2 : ℝ) ^ n) ∘ (fun k : ℕ ↦ min k n) := by
      ext k
      simp only [doublingMartingale, Function.comp_apply]
      by_cases hkn : k < n
      · simp [hkn, min_eq_left hkn.le]
      · simp [hkn, min_eq_right (not_lt.mp hkn)]
    rw [heq]
    exact StronglyMeasurable.comp_measurable .of_discrete (Measurable.of_comap_le le_rfl)
  · rcases hs with ⟨t, _, rfl⟩
    have hpre : ∀ m ≥ n,
        ∫ k in (fun k : ℕ ↦ min k n) ⁻¹' t, doublingMartingale m k ∂geomMeasure =
          if n ∈ t then ∫ k in Set.Ici n, doublingMartingale m k ∂geomMeasure else 0 := by
      intro m hm
      rw [← integral_indicator MeasurableSet.of_discrete]
      split_ifs with hnt
      · rw [← integral_indicator MeasurableSet.of_discrete]
        congr 1 with k
        by_cases hkn : k < n
        · have hkm : k < m := hkn.trans_le hm
          simp [doublingMartingale, hkn, hkm]
        · have hge : n ≤ k := not_lt.mp hkn
          simp [Set.mem_Ici.mpr hge, min_eq_right hge, hnt]
      · convert integral_zero ℕ ℝ using 1
        congr 1 with k
        by_cases hkn : k < n
        · have hkm : k < m := hkn.trans_le hm
          simp [doublingMartingale, hkm]
        · have hge : n ≤ k := not_lt.mp hkn
          simp [min_eq_right hge, hnt]
    rw [hpre n le_rfl, hpre (n + 1) (Nat.le_succ n)]
    split_ifs with hnt
    · rw [setIntegral_doublingMartingale_Ici n n le_rfl]
      have hsplit_int : ∫ k in Set.Ici n, doublingMartingale (n + 1) k ∂geomMeasure =
          ∫ k in Set.Ici (n + 1), doublingMartingale (n + 1) k ∂geomMeasure := by
        rw [← integral_indicator MeasurableSet.of_discrete,
          ← integral_indicator MeasurableSet.of_discrete]
        congr 1 with k
        by_cases hk : k = n
        · subst hk; simp [doublingMartingale]
        · by_cases hkn : n ≤ k
          · have hkn1 : n + 1 ≤ k := by omega
            simp [hkn, hkn1]
          · have hkn1 : ¬ n + 1 ≤ k := by omega
            simp [hkn, hkn1]
      rw [hsplit_int, setIntegral_doublingMartingale_Ici (n + 1) (n + 1) le_rfl]
      ring
    · rfl

/-- **Sharpness witness (necessity of uniform integrability)**: on the nontrivial carrier `ℕ`
equipped with a geometric probability measure, the doubling martingale `M` is a genuine martingale
converging everywhere to `0` and `τ k = k + 1` is an everywhere-finite unbounded stopping time for
which `stoppedValueAtTop M ℱ μ τ` is integrable, yet `M` is not uniformly `L¹`-integrable and
optional stopping fails (`∫ stoppedValueAtTop M ℱ μ τ ∂μ = 0 ≠ 1 = ∫ M 0 ∂μ`). -/
theorem exists_martingale_not_uniformIntegrable_integral_stoppedValueAtTop_ne :
    ∃ (M : ℕ → ℕ → ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (τ : ℕ → WithTop ℕ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ ¬ UniformIntegrable M 1 μ ∧
      IsStoppingTime ℱ τ ∧ Integrable (stoppedValueAtTop M ℱ μ τ) μ ∧
      ∫ k, stoppedValueAtTop M ℱ μ τ k ∂μ ≠ ∫ k, M 0 k ∂μ := by
  let τ : ℕ → WithTop ℕ := fun k ↦ ((k + 1 : ℕ) : WithTop ℕ)
  have hτ : IsStoppingTime geomFiltration τ := by
    intro n
    change MeasurableSet[MeasurableSpace.comap (fun k : ℕ ↦ min k n) inferInstance]
      {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)}
    refine ⟨{m : ℕ | m + 1 ≤ n}, MeasurableSet.of_discrete, ?_⟩
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Nat.cast_le]
    omega
  have hstop_zero : stoppedValueAtTop doublingMartingale geomFiltration geomMeasure τ = 0 := by
    ext k
    have hτk : τ k = ((k + 1 : ℕ) : WithTop ℕ) := rfl
    rw [stoppedValueAtTop_of_eq_coe hτk]
    simp [doublingMartingale]
  have hint_stop : Integrable
      (stoppedValueAtTop doublingMartingale geomFiltration geomMeasure τ) geomMeasure := by
    rw [hstop_zero]
    exact integrable_zero _ _ _
  have hint_eq_ne :
      ∫ k, stoppedValueAtTop doublingMartingale geomFiltration geomMeasure τ k ∂geomMeasure ≠
        ∫ k, doublingMartingale 0 k ∂geomMeasure := by
    have h0 : doublingMartingale 0 = fun _ ↦ (1 : ℝ) := by ext k; simp [doublingMartingale]
    rw [hstop_zero, Pi.zero_def, integral_zero, h0, integral_const, probReal_univ, one_smul]
    exact zero_ne_one
  have hnot_ui : ¬ UniformIntegrable doublingMartingale 1 geomMeasure := fun hui ↦
    hint_eq_ne (martingale_doublingMartingale.integral_stoppedValueAtTop_eq_zero hui hτ)
  exact ⟨doublingMartingale, geomFiltration, geomMeasure, τ, inferInstance,
    martingale_doublingMartingale, hnot_ui, hτ, hint_stop, hint_eq_ne⟩

end Witnesses

end MeasureTheory
