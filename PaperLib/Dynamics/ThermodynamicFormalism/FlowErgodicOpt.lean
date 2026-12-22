module

public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Continuous-Time Ergodic Optimization on Spaces of Probability Measures

Canonical continuous-time ergodic optimization on `MeasureTheory.ProbabilityMeasure X` (weak-$*$
topology), replacing raw functional states `(X → ℝ) → ℝ`:

1. **Invariant measures**: `flowInvariantProbSet` and `flowInvariantProbOn`, pushforward/integral
   characterizations, bridges to `flowInvariantProbMeasures` (`FlowBasicSet`), Portmanteau
   closedness, Prokhorov compactness (for compact `K` without `CompactSpace X`), weak-$*$
   continuity of integration on compactly supported measures, and `ℝ≥0`/weak-$*$ convexity.
2. **Empirical measures & Krylov–Bogoliubov**: `empiricalProbMeasure` (uniform Lebesgue pushforward
   on `(0, T]`), Birkhoff integral identity, uniform asymptotic invariance `(2 * |s| / T) * ‖f‖`,
   and Krylov–Bogoliubov cluster-point and existence theorems.
3. **Time-average invariance & cohomology**: Fubini identity `∫ φ^T dμ = T * ∫ φ dμ` and invariance
   of invariant integrals under `IsFlowCohomologousOn` without transfer-function regularity.
4. **Ergodic optimization**: `maxBirkhoffAvg`, `minBirkhoffAvg`, `ergodicMax`, `ergodicMin`,
   subadditivity/superadditivity, attainment, cohomology invariance, and `T → ∞` limit /
   `sInf`–`sSup` identities.
5. **Witnesses**: identity flow on `Bool`, and $2$-periodic rotation on `AddCircle (2 : ℝ)` giving
   strict separation `ergodicMax < sSup (Set.range φ)`.

## Main declarations

* `Dynamics.flowInvariantProbSet`, `Dynamics.flowInvariantProbOn`,
  `Dynamics.mem_flowInvariantProbSet_iff_map_eq`,
  `Dynamics.mem_flowInvariantProbSet_iff_forall_integral_eq`,
  `Dynamics.mem_flowInvariantProbMeasures_iff_mem_flowInvariantProbOn`,
  `Dynamics.isClosed_flowInvariantProbSet`, `Dynamics.isClosed_flowInvariantProbOn`,
  `Dynamics.isCompact_flowInvariantProbSet`, `Dynamics.isCompact_flowInvariantProbOn`,
  `Dynamics.continuousOn_integral_of_isCompact`,
  `Dynamics.convex_toMeasure_image_flowInvariantProbSet`,
  `Dynamics.convex_toWeakDualBCF_image_flowInvariantProbOn`.
* `Dynamics.empiricalProbMeasure`, `Dynamics.integral_empiricalProbMeasure`,
  `Dynamics.abs_integral_comp_sub_integral_empiricalProbMeasure_le`,
  `Dynamics.mem_flowInvariantProbOn_of_mapClusterPt_empiricalProbMeasure`,
  `Dynamics.nonempty_flowInvariantProbOn`, `Dynamics.nonempty_flowInvariantProbSet`.
* `Dynamics.integral_flowBirkhoffIntegral_eq_mul_of_integrable`,
  `Dynamics.integral_flowBirkhoffIntegral_eq_mul`,
  `Dynamics.inv_mul_integral_flowBirkhoffIntegral_eq`,
  `Dynamics.integral_eq_of_isFlowCohomologousOn`.
* `Dynamics.maxBirkhoffAvg`, `Dynamics.minBirkhoffAvg`, `Dynamics.ergodicMax`,
  `Dynamics.ergodicMin`, `Dynamics.maxBirkhoffAvg_add_le`, `Dynamics.minBirkhoffAvg_add_ge`,
  `Dynamics.exists_mem_flowInvariantProbOn_eq_ergodicMax`,
  `Dynamics.exists_mem_flowInvariantProbOn_eq_ergodicMin`,
  `Dynamics.ergodicMax_le_maxBirkhoffAvg_div`, `Dynamics.tendsto_maxBirkhoffAvg_div_ergodicMax`,
  `Dynamics.sInf_maxBirkhoffAvg_div_eq_ergodicMax`,
  `Dynamics.tendsto_minBirkhoffAvg_div_ergodicMin`,
  `Dynamics.sSup_minBirkhoffAvg_div_eq_ergodicMin`.
* `Dynamics.ergodicMax_id_bool`, `Dynamics.ergodicMin_id_bool`, `Dynamics.circleRotationFlow`,
  `Dynamics.circleCosPotential`, `Dynamics.ergodicMax_circleRotationFlow_eq_zero`,
  `Dynamics.ergodicMax_circleRotationFlow_lt_sSup`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise

namespace Dynamics

private lemma continuous_curry_left {X : Type*} [TopologicalSpace X] {g : ℝ → X → X}
    (hg : Continuous (Function.uncurry g)) (t : ℝ) : Continuous (g t) :=
  hg.comp (continuous_const.prodMk continuous_id)

private lemma continuous_curry_right {X : Type*} [TopologicalSpace X] {g : ℝ → X → X}
    (hg : Continuous (Function.uncurry g)) (x : X) : Continuous (fun t : ℝ ↦ g t x) :=
  hg.comp (continuous_id.prodMk continuous_const)

private lemma image_neg_eq {α : Type*} (f : α → ℝ) (s : Set α) :
    (fun x ↦ -f x) '' s = -(f '' s) := by
  ext r; simp only [Set.mem_image, Set.mem_neg]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-! ### 1. Flow-Invariant Probability Measures, Compactness, and Convexity -/

section InvariantMeasures
variable {X : Type*} [MeasurableSpace X]

/-- The set of probability measures on `X` preserved by every time-$t$ map `g t`. -/
def flowInvariantProbSet (g : ℝ → X → X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | ∀ t : ℝ, MeasurePreserving (g t) (μ : Measure X) (μ : Measure X)}

lemma flowInvariantProbSet_def (g : ℝ → X → X) : flowInvariantProbSet g =
    {μ : ProbabilityMeasure X |
      ∀ t : ℝ, MeasurePreserving (g t) (μ : Measure X) (μ : Measure X)} := rfl

@[simp, grind =] lemma mem_flowInvariantProbSet_iff {g : ℝ → X → X} {μ : ProbabilityMeasure X} :
    μ ∈ flowInvariantProbSet g ↔
      ∀ t : ℝ, MeasurePreserving (g t) (μ : Measure X) (μ : Measure X) := Iff.rfl

/-- For measurable `g t`, `μ ∈ flowInvariantProbSet g` iff `μ.map (g t) = μ` for all `t`. -/
theorem mem_flowInvariantProbSet_iff_map_eq {g : ℝ → X → X} (hmeas : ∀ t : ℝ, Measurable (g t))
    {μ : ProbabilityMeasure X} : μ ∈ flowInvariantProbSet g ↔ ∀ t : ℝ, μ.map (g t) = μ :=
  ⟨fun h t ↦ ProbabilityMeasure.toMeasure_injective (by
    simpa only [ProbabilityMeasure.toMeasure_map] using (h t).map_eq),
    fun h t ↦ ⟨hmeas t, congrArg ProbabilityMeasure.toMeasure (h t)⟩⟩

/-- The set of `g`-invariant probability measures supported on `K ⊆ X` (`μ Kᶜ = 0`). -/
def flowInvariantProbOn (g : ℝ → X → X) (K : Set X) : Set (ProbabilityMeasure X) :=
  {μ ∈ flowInvariantProbSet g | (μ : Measure X) Kᶜ = 0}

lemma flowInvariantProbOn_def (g : ℝ → X → X) (K : Set X) :
    flowInvariantProbOn g K = {μ ∈ flowInvariantProbSet g | (μ : Measure X) Kᶜ = 0} := rfl

@[simp, grind =] lemma mem_flowInvariantProbOn_iff {g : ℝ → X → X} {K : Set X}
    {μ : ProbabilityMeasure X} :
    μ ∈ flowInvariantProbOn g K ↔ μ ∈ flowInvariantProbSet g ∧ (μ : Measure X) Kᶜ = 0 := Iff.rfl

@[simp, grind =] lemma flowInvariantProbOn_univ (g : ℝ → X → X) :
    flowInvariantProbOn g Set.univ = flowInvariantProbSet g := by ext μ; simp

/-- Monotonicity of `Dynamics.flowInvariantProbOn` in the support set `K`. -/
theorem flowInvariantProbOn_mono {g : ℝ → X → X} {K L : Set X} (hKL : K ⊆ L) :
    flowInvariantProbOn g K ⊆ flowInvariantProbOn g L :=
  fun _ ⟨hinv, hK⟩ ↦ ⟨hinv, measure_mono_null (Set.compl_subset_compl.mpr hKL) hK⟩

/-- For measurable `K`, `μ ∈ flowInvariantProbOn g K` iff `μ` is `g`-invariant and `μ K = 1`. -/
theorem mem_flowInvariantProbOn_iff_measure_eq_one {g : ℝ → X → X} {K : Set X}
    (hK : MeasurableSet K) {μ : ProbabilityMeasure X} :
    μ ∈ flowInvariantProbOn g K ↔ μ ∈ flowInvariantProbSet g ∧ (μ : Measure X) K = 1 := by
  simp [prob_compl_eq_zero_iff₀ hK.nullMeasurableSet]

/-- Bridge between `Dynamics.flowInvariantProbOn` and `Dynamics.flowInvariantProbMeasures`. -/
theorem mem_flowInvariantProbMeasures_iff_mem_flowInvariantProbOn {g : ℝ → X → X} {K : Set X}
    {φ : X → ℝ} {μ : ProbabilityMeasure X} : (μ : Measure X) ∈ flowInvariantProbMeasures g K φ ↔
      μ ∈ flowInvariantProbOn g K ∧ Integrable φ (μ : Measure X) := by
  simp only [mem_flowInvariantProbMeasures_iff, mem_flowInvariantProbOn_iff,
    mem_flowInvariantProbSet_iff]
  exact ⟨fun ⟨_, h, hK, hi⟩ ↦ ⟨⟨h, hK⟩, hi⟩, fun ⟨⟨h, hK⟩, hi⟩ ↦ ⟨inferInstance, h, hK, hi⟩⟩

/-- Bridge on `Set.univ` connecting `flowInvariantProbMeasures` with `flowInvariantProbSet`. -/
theorem mem_flowInvariantProbMeasures_univ_iff_mem_flowInvariantProbSet {g : ℝ → X → X}
    {φ : X → ℝ} {μ : ProbabilityMeasure X} :
    (μ : Measure X) ∈ flowInvariantProbMeasures g Set.univ φ ↔
      μ ∈ flowInvariantProbSet g ∧ Integrable φ (μ : Measure X) := by
  simpa only [flowInvariantProbOn_univ] using
    mem_flowInvariantProbMeasures_iff_mem_flowInvariantProbOn (g := g) (K := Set.univ) (φ := φ)

/-- `ℝ≥0`-convexity of the underlying measure image of `Dynamics.flowInvariantProbOn`. -/
theorem convex_toMeasure_image_flowInvariantProbOn (g : ℝ → X → X) (K : Set X) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbOn g K) := by
  rintro _ ⟨μ₁, ⟨hμ₁, hK₁⟩, rfl⟩ _ ⟨μ₂, ⟨hμ₂, hK₂⟩, rfl⟩ a b _ _ hab
  let ν : ProbabilityMeasure X := ⟨a • (μ₁ : Measure X) + b • (μ₂ : Measure X), ⟨by
    simp only [Measure.coe_nnreal_smul_apply, add_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩
  refine ⟨ν, ⟨fun t ↦ ⟨(hμ₁ t).measurable, ?_⟩, by simp [ν, hK₁, hK₂]⟩, rfl⟩
  change (a • (μ₁ : Measure X) + b • (μ₂ : Measure X)).map (g t) =
    a • (μ₁ : Measure X) + b • (μ₂ : Measure X)
  ext s hs; simp [Measure.map_apply (hμ₁ t).measurable hs, add_apply,
    (hμ₁ t).measure_preimage hs.nullMeasurableSet, (hμ₂ t).measure_preimage hs.nullMeasurableSet]

/-- `ℝ≥0`-convexity of the underlying measure image of `Dynamics.flowInvariantProbSet`. -/
theorem convex_toMeasure_image_flowInvariantProbSet (g : ℝ → X → X) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbSet g) := by
  simpa only [flowInvariantProbOn_univ] using convex_toMeasure_image_flowInvariantProbOn g Set.univ

section Topological
variable [TopologicalSpace X]

/-- Bridge between `flowInvariantProbMeasures` and `flowInvariantProbOn` for `φ : X →ᵇ ℝ`. -/
theorem mem_flowInvariantProbMeasures_iff_mem_flowInvariantProbOn_of_bcf [OpensMeasurableSpace X]
    {g : ℝ → X → X} {K : Set X} (φ : X →ᵇ ℝ) {μ : ProbabilityMeasure X} :
    (μ : Measure X) ∈ flowInvariantProbMeasures g K φ ↔ μ ∈ flowInvariantProbOn g K := by
  rw [mem_flowInvariantProbMeasures_iff_mem_flowInvariantProbOn]
  exact ⟨And.left, fun h ↦ ⟨h, BoundedContinuousFunction.integrable (μ : Measure X) φ⟩⟩

/-- Weak-$*$ `ℝ`-convexity of `Dynamics.flowInvariantProbSet` under `toWeakDualBCF`. -/
theorem convex_toWeakDualBCF_image_flowInvariantProbSet [OpensMeasurableSpace X] (g : ℝ → X → X) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' flowInvariantProbSet g) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure (convex_toMeasure_image_flowInvariantProbSet g)

/-- Weak-$*$ `ℝ`-convexity of `Dynamics.flowInvariantProbOn` under `toWeakDualBCF`. -/
theorem convex_toWeakDualBCF_image_flowInvariantProbOn [OpensMeasurableSpace X]
    (g : ℝ → X → X) (K : Set X) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' flowInvariantProbOn g K) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure (convex_toMeasure_image_flowInvariantProbOn g K)

/-- Integral characterization of `flowInvariantProbSet` against all `f : X →ᵇ ℝ`. -/
theorem mem_flowInvariantProbSet_iff_forall_integral_eq [HasOuterApproxClosed X] [BorelSpace X]
    {g : ℝ → X → X} (hcont : ∀ t : ℝ, Continuous (g t)) {μ : ProbabilityMeasure X} :
    μ ∈ flowInvariantProbSet g ↔
      ∀ t : ℝ, ∀ f : X →ᵇ ℝ, ∫ x, f (g t x) ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X) := by
  refine ⟨fun hμ t f ↦ ?_, fun hint t ↦ ?_⟩
  · have h := integral_map (hμ t).measurable.aemeasurable
      (f.continuous.aestronglyMeasurable : AEStronglyMeasurable f ((μ : Measure X).map (g t)))
    rw [(hμ t).map_eq] at h; exact h.symm
  · refine ⟨(hcont t).measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
    rw [integral_map (hcont t).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact hint t f

/-- For continuous `g t`, `Dynamics.flowInvariantProbSet g` is weak-$*$ closed. -/
theorem isClosed_flowInvariantProbSet [HasOuterApproxClosed X] [BorelSpace X] {g : ℝ → X → X}
    (hcont : ∀ t : ℝ, Continuous (g t)) : IsClosed (flowInvariantProbSet g) := by
  rw [show flowInvariantProbSet g = ⋂ t : ℝ, {μ : ProbabilityMeasure X | μ.map (g t) = μ} by
    ext μ; simp [mem_flowInvariantProbSet_iff_map_eq (fun t ↦ (hcont t).measurable)]]
  exact isClosed_iInter fun t ↦ isClosed_eq (ProbabilityMeasure.continuous_map (hcont t))
    continuous_id

/-- `{μ : ProbabilityMeasure X | μ Kᶜ = 0}` is weak-$*$ closed for closed `K` (Portmanteau). -/
theorem isClosed_probMeasure_compl_eq_zero [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {K : Set X} (hK : IsClosed K) :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} := by
  rw [← closure_subset_iff_isClosed]; intro μ hμ
  set S : Set (ProbabilityMeasure X) := {ν | (ν : Measure X) Kᶜ = 0}
  have _ : (𝓝[S] μ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hμ
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (continuous_id.continuousWithinAt : Tendsto (fun ν : ProbabilityMeasure X ↦ ν) (𝓝[S] μ) (𝓝 μ))
    hK
  dsimp only [id_eq] at hls
  rw [limsup_congr (eventually_nhdsWithin_of_forall fun ν hν ↦
      (prob_compl_eq_zero_iff₀ hK.measurableSet.nullMeasurableSet).mp hν), limsup_const] at hls
  exact (prob_compl_eq_zero_iff₀ hK.measurableSet.nullMeasurableSet).mpr
    (le_antisymm prob_le_one hls)

/-- For continuous `g t` and closed `K`, `Dynamics.flowInvariantProbOn g K` is weak-$*$ closed. -/
theorem isClosed_flowInvariantProbOn [HasOuterApproxClosed X] [BorelSpace X] {g : ℝ → X → X}
    (hcont : ∀ t : ℝ, Continuous (g t)) {K : Set X} (hK : IsClosed K) :
    IsClosed (flowInvariantProbOn g K) :=
  (isClosed_flowInvariantProbSet hcont).inter (isClosed_probMeasure_compl_eq_zero hK)

/-- On a compact space, `Dynamics.flowInvariantProbSet g` is compact in `ProbabilityMeasure X`. -/
theorem isCompact_flowInvariantProbSet [CompactSpace X] [T2Space X] [HasOuterApproxClosed X]
    [BorelSpace X] {g : ℝ → X → X} (hcont : ∀ t : ℝ, Continuous (g t)) :
    IsCompact (flowInvariantProbSet g) := (isClosed_flowInvariantProbSet hcont).isCompact

section CompactSupport
variable [T2Space X] [BorelSpace X]

private lemma range_map_subtypeVal_eq {K : Set X} (hK : IsCompact K) :
    Set.range (fun ν : ProbabilityMeasure K ↦ ν.map Subtype.val) =
      {μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} := by
  have hf : Topology.IsClosedEmbedding (Subtype.val : K → X) :=
    Topology.IsClosedEmbedding.subtypeVal hK.isClosed
  have him : ∀ s : Set K, MeasurableSet s → MeasurableSet (Subtype.val '' s) :=
    fun _ ht ↦ hf.measurableEmbedding.measurableSet_image' ht
  ext μ; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ν, hν⟩ ↦ by rw [← hν, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_subtypeVal hK.isClosed.measurableSet.compl]; simp, fun hμ ↦ ?_⟩
  let ν : ProbabilityMeasure K := ⟨(μ : Measure X).comap (Subtype.val : K → X), ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective him _ MeasurableSet.univ, Set.image_univ,
      Subtype.range_val]
    exact (prob_compl_eq_zero_iff₀ hK.isClosed.measurableSet.nullMeasurableSet).mp hμ⟩⟩
  refine ⟨ν, ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [ProbabilityMeasure.toMeasure_map]; ext s hs
  change ((μ : Measure X).comap (Subtype.val : K → X)).map Subtype.val s = (μ : Measure X) s
  rw [Measure.map_apply measurable_subtypeVal hs, Measure.comap_apply _ Subtype.val_injective him
    _ (measurable_subtypeVal hs), Set.image_preimage_eq_inter_range, Subtype.range_val,
    ← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ)]

private lemma injective_map_subtypeVal {K : Set X} (hK : IsCompact K) :
    Function.Injective (fun ν : ProbabilityMeasure K ↦ ν.map (Subtype.val : K → X)) := by
  have hf : Topology.IsClosedEmbedding (Subtype.val : K → X) :=
    Topology.IsClosedEmbedding.subtypeVal hK.isClosed
  intro ν₁ ν₂ h; apply ProbabilityMeasure.toMeasure_injective; ext s hs
  have hm := hf.measurableEmbedding.measurableSet_image' hs
  have h1 := congrArg (fun m : ProbabilityMeasure X ↦ (m : Measure X) (Subtype.val '' s)) h
  simp only [ProbabilityMeasure.toMeasure_map] at h1
  rwa [Measure.map_apply measurable_subtypeVal hm, Measure.map_apply measurable_subtypeVal hm,
    Subtype.val_injective.preimage_image s] at h1

/-- For any compact `K ⊆ X` (without `CompactSpace X`), `{μ | μ Kᶜ = 0}` is weakly compact. -/
theorem isCompact_probMeasure_compl_eq_zero {K : Set X} (hK : IsCompact K) :
    IsCompact {μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [← range_map_subtypeVal_eq hK]
  exact isCompact_range (ProbabilityMeasure.continuous_map continuous_subtypeVal)

/-- For any compact `K ⊆ X` (without `CompactSpace X`), `flowInvariantProbOn g K` is compact. -/
theorem isCompact_flowInvariantProbOn [HasOuterApproxClosed X] {g : ℝ → X → X}
    (hcont : ∀ t : ℝ, Continuous (g t)) {K : Set X} (hK : IsCompact K) :
    IsCompact (flowInvariantProbOn g K) :=
  (isCompact_probMeasure_compl_eq_zero hK).inter_left (isClosed_flowInvariantProbSet hcont)

/-- Weak-$*$ continuity of `μ ↦ ∫ x, φ x ∂μ` on `{μ | μ Kᶜ = 0}` for compact `K` and continuous
`φ : X → ℝ` (no `CompactSpace X` required). -/
theorem continuousOn_integral_of_isCompact [HasOuterApproxClosed X] {K : Set X} (hK : IsCompact K)
    {φ : X → ℝ} (hφ : Continuous φ) :
    ContinuousOn (fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X))
      {μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hemb := (ProbabilityMeasure.continuous_map
    (continuous_subtypeVal : Continuous (Subtype.val : K → X))).isClosedEmbedding
      (injective_map_subtypeVal hK)
  rw [← range_map_subtypeVal_eq hK, continuousOn_iff_continuous_domRestrict]
  let e := hemb.isEmbedding.toHomeomorph
  have hcomp : (Set.range fun ν : ProbabilityMeasure K ↦ ν.map Subtype.val).domRestrict
        (fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) =
      (fun ν : ProbabilityMeasure K ↦ ∫ y : K, φ y ∂(ν : Measure K)) ∘ e.symm := by
    ext ⟨_, ν, rfl⟩
    have hsymm : e.symm ⟨ν.map Subtype.val, Set.mem_range_self ν⟩ = ν :=
      hemb.isEmbedding.toHomeomorph_symm_apply ν
    simp only [Set.domRestrict_apply, Function.comp_apply, hsymm]
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map measurable_subtypeVal.aemeasurable hφ.aestronglyMeasurable]
  rw [hcomp]
  exact (ProbabilityMeasure.continuous_integral_of_compactSpace
    (⟨fun y : K ↦ φ y, hφ.comp continuous_subtypeVal⟩ : C(K, ℝ))).comp e.symm.continuous

end CompactSupport
end Topological
end InvariantMeasures

/-! ### 2. Empirical Orbital Probability Measures and Krylov–Bogoliubov -/

section EmpiricalAndKrylovBogoliubov
variable {X : Type*} [MeasurableSpace X]

/-- Empirical orbital probability measure over `(0, T]` (`0 < T`): pushforward of normalized
Lebesgue measure `(ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)` along `t ↦ g t x`. -/
noncomputable def empiricalProbMeasure (g : ℝ → X → X) (x : X) (T : ℝ) (hT : 0 < T) :
    ProbabilityMeasure X :=
  ⟨((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map (fun t ↦ g t x), by
    have : IsProbabilityMeasure ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)) := ⟨by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top⟩
    infer_instance⟩

lemma empiricalProbMeasure_def (g : ℝ → X → X) (x : X) (T : ℝ) (hT : 0 < T) :
    (empiricalProbMeasure g x T hT : Measure X) =
      ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map (fun t ↦ g t x) := rfl

@[simp, grind =] lemma toMeasure_empiricalProbMeasure (g : ℝ → X → X) (x : X) (T : ℝ)
    (hT : 0 < T) : (empiricalProbMeasure g x T hT).toMeasure =
      ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map (fun t ↦ g t x) := rfl

/-- If `{g t x | t ∈ (0, T]} ⊆ K` for measurable `K`, `empiricalProbMeasure` vanishes on `Kᶜ`. -/
theorem empiricalProbMeasure_compl_eq_zero {g : ℝ → X → X} {K : Set X} (hK : MeasurableSet K)
    {x : X} {T : ℝ} (hT : 0 < T)
    (hmeas : AEMeasurable (fun t : ℝ ↦ g t x) (volume.restrict (Set.Ioc 0 T)))
    (horbit : ∀ t ∈ Set.Ioc 0 T, g t x ∈ K) :
    (empiricalProbMeasure g x T hT : Measure X) Kᶜ = 0 := by
  rw [empiricalProbMeasure_def, Measure.map_apply_of_aemeasurable (hmeas.smul_measure _) hK.compl]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply' measurableSet_Ioc, show (fun t : ℝ ↦ g t x) ⁻¹' Kᶜ ∩ Set.Ioc 0 T = ∅
    by ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_empty_iff_false, iff_false, not_and]; exact fun hn ht ↦ hn (horbit t ht),
    measure_empty, mul_zero]

/-- Specialization of `empiricalProbMeasure_compl_eq_zero` to forward-invariant `K`. -/
theorem empiricalProbMeasure_compl_eq_zero_of_isForwardInvariant {g : ℝ → X → X} {K : Set X}
    (hK : MeasurableSet K) (hinv : IsForwardInvariant g K) {x : X} (hx : x ∈ K) {T : ℝ}
    (hT : 0 < T) (hmeas : AEMeasurable (fun t : ℝ ↦ g t x) (volume.restrict (Set.Ioc 0 T))) :
    (empiricalProbMeasure g x T hT : Measure X) Kᶜ = 0 :=
  empiricalProbMeasure_compl_eq_zero hK hT hmeas fun _ ht ↦ hinv ht.1.le hx

/-- Integral identity: `∫ y, f y ∂μ_{x,T} = (1 / T) * flowBirkhoffIntegral g f T x`. -/
theorem integral_empiricalProbMeasure {g : ℝ → X → X} {x : X} {T : ℝ} (hT : 0 < T) {f : X → ℝ}
    (hmeas : AEMeasurable (fun t : ℝ ↦ g t x) (volume.restrict (Set.Ioc 0 T)))
    (hf : AEStronglyMeasurable f (empiricalProbMeasure g x T hT : Measure X)) :
    ∫ y, f y ∂(empiricalProbMeasure g x T hT : Measure X) =
      (1 / T) * flowBirkhoffIntegral g f T x := by
  rw [empiricalProbMeasure_def] at hf ⊢
  rw [integral_map (hmeas.smul_measure _) hf, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul, one_div, flowBirkhoffIntegral_def,
    intervalIntegral.integral_of_le hT.le]

private lemma lintegral_Ioc_add_eq_of_periodic {F : ℝ → ℝ≥0∞} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hper : Function.Periodic F ℓ) (s : ℝ) :
    ∫⁻ t in Set.Ioc (0 : ℝ) ℓ, F (t + s) = ∫⁻ t in Set.Ioc (0 : ℝ) ℓ, F t := by
  have hshift : ∀ a b c : ℝ,
      ∫⁻ t in Set.Ioc a b, F (t + c) = ∫⁻ t in Set.Ioc (a + c) (b + c), F t := fun a b c ↦ by
    have h1 := lintegral_add_right_eq_self (μ := volume)
      (fun t ↦ (Set.Ioc (a + c) (b + c)).indicator F t) c
    have hind : ∀ t : ℝ, (Set.Ioc (a + c) (b + c)).indicator F (t + c) =
        (Set.Ioc a b).indicator (fun u ↦ F (u + c)) t := fun t ↦ by
      simp only [Set.indicator_apply, Set.mem_Ioc, add_lt_add_iff_right, add_le_add_iff_right]
    simp_rw [hind] at h1
    rwa [lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc] at h1
  let k : ℤ := ⌊s / ℓ⌋; let r : ℝ := s - (k : ℝ) * ℓ
  have hr0 : 0 ≤ r := by have := (le_div_iff₀ hℓ).mp (Int.floor_le (s / ℓ)); linarith
  have hrℓ : r < ℓ := by have := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (s / ℓ)); linarith
  have hFs : ∀ t : ℝ, F (t + s) = F (t + r) := fun t ↦ by
    rw [show t + s = t + r + (k : ℝ) * ℓ by dsimp only [r]; ring]; exact hper.int_mul k (t + r)
  simp_rw [hFs]; rw [hshift 0 ℓ r, zero_add,
    (Set.Ioc_union_Ioc_eq_Ioc hrℓ.le (by linarith) : Set.Ioc r ℓ ∪ Set.Ioc ℓ (ℓ + r) = _).symm,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
    (Set.Ioc_union_Ioc_eq_Ioc hr0 hrℓ.le : Set.Ioc 0 r ∪ Set.Ioc r ℓ = _).symm,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
  congr 1; have h2 := hshift 0 r ℓ; rw [zero_add, add_comm r ℓ] at h2; rw [← h2]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hper t

/-- Along a periodic orbit `g L x = x` (`0 < L`) of an additive measurable flow,
`empiricalProbMeasure g x L hL` is flow-invariant. -/
theorem empiricalProbMeasure_mem_flowInvariantProbSet_of_periodic {g : ℝ → X → X}
    (hadd : ∀ s t y, g (s + t) y = g s (g t y)) (hmeas_x : ∀ t : ℝ, Measurable (g t))
    {x : X} (hmeas_t : Measurable (fun t : ℝ ↦ g t x)) {L : ℝ} (hL : 0 < L) (hper : g L x = x) :
    empiricalProbMeasure g x L hL ∈ flowInvariantProbSet g := fun s ↦ by
  refine ⟨hmeas_x s, ?_⟩; ext A hA
  rw [toMeasure_empiricalProbMeasure, Measure.map_map (hmeas_x s) hmeas_t,
    Measure.map_apply ((hmeas_x s).comp hmeas_t) hA, Measure.map_apply hmeas_t hA]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; congr 1
  rw [← lintegral_indicator_one (((hmeas_x s).comp hmeas_t) hA),
    ← lintegral_indicator_one (hmeas_t hA)]
  have hFper : Function.Periodic (((fun t : ℝ ↦ g t x) ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞)) L := by
    intro t; have hgt : g (t + L) x = g t x := by rw [hadd, hper]
    by_cases h : t ∈ (fun u : ℝ ↦ g u x) ⁻¹' A
    · rw [Set.indicator_of_mem (show t + L ∈ _ by simpa [hgt] using h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show t + L ∉ _ by simpa [hgt] using h),
        Set.indicator_of_notMem h]
  have hcomp : ∀ t : ℝ, (((g s ∘ fun u : ℝ ↦ g u x) ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞)) t =
      (((fun u : ℝ ↦ g u x) ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞)) (t + s) := fun t ↦ by
    have hgt : g s (g t x) = g (t + s) x := by rw [← hadd, add_comm]
    by_cases h : t + s ∈ (fun u : ℝ ↦ g u x) ⁻¹' A
    · rw [Set.indicator_of_mem (show t ∈ _ by simpa [hgt] using h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show t ∉ _ by simpa [hgt] using h), Set.indicator_of_notMem h]
  simp_rw [hcomp]; exact lintegral_Ioc_add_eq_of_periodic hL hFper s

section AsymptoticAndKB
variable [TopologicalSpace X] [BorelSpace X]

/-- **Asymptotic invariance bound**: for `f : X →ᵇ ℝ`, `s : ℝ`, and `0 < T`,
`|∫ y, f (g s y) ∂μ_{x,T} - ∫ y, f y ∂μ_{x,T}| ≤ (2 * |s| / T) * ‖f‖`. -/
theorem abs_integral_comp_sub_integral_empiricalProbMeasure_le {g : ℝ → X → X}
    (hadd : ∀ s t y, g (s + t) y = g s (g t y)) {x : X} (hcont_t : Continuous (fun t : ℝ ↦ g t x))
    {s : ℝ} (hcont_s : Continuous (g s)) (f : X →ᵇ ℝ) {T : ℝ} (hT : 0 < T) :
    |∫ y, f (g s y) ∂(empiricalProbMeasure g x T hT : Measure X) -
        ∫ y, f y ∂(empiricalProbMeasure g x T hT : Measure X)| ≤ (2 * |s| / T) * ‖f‖ := by
  have hm := hcont_t.measurable.aemeasurable (μ := volume.restrict (Set.Ioc 0 T))
  rw [integral_empiricalProbMeasure (g := g) (x := x) hT (f := fun y ↦ f (g s y)) hm
      (f.continuous.comp hcont_s).aestronglyMeasurable,
    integral_empiricalProbMeasure (g := g) (x := x) hT (f := f) hm
      f.continuous.aestronglyMeasurable, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hT)]
  let h : ℝ → ℝ := fun t ↦ f (g t x)
  have hh : Continuous h := f.continuous.comp hcont_t
  have hshift : flowBirkhoffIntegral g (fun y ↦ f (g s y)) T x = ∫ u in s..(s + T), h u := by
    rw [flowBirkhoffIntegral_def]
    have hc := intervalIntegral.integral_comp_add_left h s (a := 0) (b := T)
    rw [add_zero] at hc; rw [← hc]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [h, hadd s t x]
  have hsplit : (∫ u in s..(s + T), h u) - ∫ u in (0 : ℝ)..T, h u =
      (∫ u in T..(s + T), h u) - ∫ u in (0 : ℝ)..s, h u := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hh.intervalIntegrable (μ := volume) 0 s) (hh.intervalIntegrable (μ := volume) s (s + T)),
      intervalIntegral.integral_add_adjacent_intervals
        (hh.intervalIntegrable (μ := volume) 0 T) (hh.intervalIntegrable (μ := volume) T (s + T))]
  have hbd : ∀ a b : ℝ, |∫ u in a..b, h u| ≤ ‖f‖ * |b - a| := fun a b ↦ by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := ‖f‖) (fun u _ ↦ f.norm_coe_le_norm (g u x))
  have hdiff : |flowBirkhoffIntegral g (fun y ↦ f (g s y)) T x -
      flowBirkhoffIntegral g f T x| ≤ 2 * |s| * ‖f‖ := by
    rw [hshift, flowBirkhoffIntegral_def, hsplit]
    calc |(∫ u in T..(s + T), h u) - ∫ u in (0 : ℝ)..s, h u|
        ≤ |∫ u in T..(s + T), h u| + |∫ u in (0 : ℝ)..s, h u| := abs_sub _ _
      _ ≤ ‖f‖ * |(s + T) - T| + ‖f‖ * |s - 0| := add_le_add (hbd T (s + T)) (hbd 0 s)
      _ = 2 * |s| * ‖f‖ := by simp only [add_sub_cancel_right, sub_zero]; ring
  calc (1 / T) * |flowBirkhoffIntegral g (fun y ↦ f (g s y)) T x - flowBirkhoffIntegral g f T x|
      ≤ (1 / T) * (2 * |s| * ‖f‖) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (2 * |s| / T) * ‖f‖ := by ring

/-- **Krylov–Bogoliubov cluster-point theorem**: for closed forward-invariant `K`, `x i ∈ K`,
`0 < T i`, and `T i → ∞` along `L`, every weak-$*$ cluster point of `empiricalProbMeasure` lies
in `Dynamics.flowInvariantProbOn g K`. -/
theorem mem_flowInvariantProbOn_of_mapClusterPt_empiricalProbMeasure [HasOuterApproxClosed X]
    {g : ℝ → X → X} (hadd : ∀ s t y, g (s + t) y = g s (g t y))
    (hcont_x : ∀ t : ℝ, Continuous (g t)) (hcont_t : ∀ y : X, Continuous (fun t : ℝ ↦ g t y))
    {K : Set X} (hK : IsClosed K) (hinv : IsForwardInvariant g K)
    {ι : Type*} {L : Filter ι} {x : ι → X} (hx : ∀ i, x i ∈ K) {T : ι → ℝ} (hT : ∀ i, 0 < T i)
    (hT_top : Tendsto T L atTop) {μ : ProbabilityMeasure X}
    (hμ : MapClusterPt μ L (fun i ↦ empiricalProbMeasure g (x i) (T i) (hT i))) :
    μ ∈ flowInvariantProbOn g K := by
  have hmem : ∀ i, empiricalProbMeasure g (x i) (T i) (hT i) ∈
      {ν : ProbabilityMeasure X | (ν : Measure X) Kᶜ = 0} := fun i ↦
    empiricalProbMeasure_compl_eq_zero_of_isForwardInvariant hK.measurableSet hinv (hx i) (hT i)
      (hcont_t (x i)).measurable.aemeasurable
  refine ⟨(mem_flowInvariantProbSet_iff_forall_integral_eq hcont_x).mpr fun s f ↦ ?_, by
    rcases mapClusterPt_iff_ultrafilter.mp hμ with ⟨_, _, hU⟩
    exact (isClosed_probMeasure_compl_eq_zero hK).mem_of_tendsto hU (Eventually.of_forall hmem)⟩
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt (hcont_x s) hμ
    (squeeze_zero_norm (fun i ↦ by
      simpa [Real.norm_eq_abs, Function.comp_apply] using
        abs_integral_comp_sub_integral_empiricalProbMeasure_le hadd (hcont_t (x i))
          (hcont_x s) f (hT i))
      (by simpa using (tendsto_const_nhds.div_atTop hT_top :
        Tendsto (fun i ↦ (2 * |s|) / T i) L (𝓝 0)).mul_const ‖f‖))

/-- **Krylov–Bogoliubov existence theorem** on nonempty compact forward-invariant `K`. -/
theorem nonempty_flowInvariantProbOn [T2Space X] [HasOuterApproxClosed X] {g : ℝ → X → X}
    (hadd : ∀ s t y, g (s + t) y = g s (g t y)) (hcont_x : ∀ t : ℝ, Continuous (g t))
    (hcont_t : ∀ y : X, Continuous (fun t : ℝ ↦ g t y)) {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (hinv : IsForwardInvariant g K) : (flowInvariantProbOn g K).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hT : ∀ n, 0 < T n := fun n ↦ by positivity
  obtain ⟨μ, _, hc⟩ := (isCompact_probMeasure_compl_eq_zero hK).exists_mapClusterPt (f := atTop)
    (tendsto_principal.mpr <| Eventually.of_forall fun n ↦
      empiricalProbMeasure_compl_eq_zero_of_isForwardInvariant hK.isClosed.measurableSet hinv
        hx₀ (hT n) (hcont_t x₀).measurable.aemeasurable)
  exact ⟨μ, mem_flowInvariantProbOn_of_mapClusterPt_empiricalProbMeasure hadd hcont_x hcont_t
    hK.isClosed hinv (fun _ ↦ hx₀) hT
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hc⟩

/-- **Krylov–Bogoliubov existence theorem** on a nonempty compact space `X`. -/
theorem nonempty_flowInvariantProbSet [CompactSpace X] [Nonempty X] [T2Space X]
    [HasOuterApproxClosed X] {g : ℝ → X → X} (hadd : ∀ s t y, g (s + t) y = g s (g t y))
    (hcont_x : ∀ t : ℝ, Continuous (g t)) (hcont_t : ∀ y : X, Continuous (fun t : ℝ ↦ g t y)) :
    (flowInvariantProbSet g).Nonempty := by
  rw [← flowInvariantProbOn_univ]
  exact nonempty_flowInvariantProbOn hadd hcont_x hcont_t isCompact_univ Set.univ_nonempty
    fun _ _ _ _ ↦ Set.mem_univ _

end AsymptoticAndKB
end EmpiricalAndKrylovBogoliubov

/-! ### 3. Time-Average Invariance, Fubini, and Flow Cohomology -/

section FubiniAndCohomology
variable {X : Type*} [MeasurableSpace X]

/-- General Fubini time-average identity for `μ ∈ flowInvariantProbSet g` and `0 ≤ T`. -/
theorem integral_flowBirkhoffIntegral_eq_mul_of_integrable {g : ℝ → X → X}
    {μ : ProbabilityMeasure X} (hμ : μ ∈ flowInvariantProbSet g) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ (μ : Measure X)) {T : ℝ} (hT : 0 ≤ T)
    (hint : Integrable (fun p : ℝ × X ↦ φ (g p.1 p.2))
      ((volume.restrict (Set.Ioc 0 T)).prod (μ : Measure X))) :
    ∫ x, flowBirkhoffIntegral g φ T x ∂(μ : Measure X) = T * ∫ x, φ x ∂(μ : Measure X) := by
  rw [show (fun x ↦ flowBirkhoffIntegral g φ T x) = fun x ↦ ∫ t in Set.Ioc 0 T, φ (g t x) by
      ext x; rw [flowBirkhoffIntegral_def, intervalIntegral.integral_of_le hT],
    ← integral_integral_swap hint]
  simp_rw [show ∀ t : ℝ, ∫ x, φ (g t x) ∂(μ : Measure X) = ∫ x, φ x ∂(μ : Measure X) from
    fun t ↦ by
      have h := integral_map (hμ t).measurable.aemeasurable
        ((hμ t).map_eq.symm ▸ hφ : AEStronglyMeasurable φ ((μ : Measure X).map (g t)))
      rw [(hμ t).map_eq] at h; exact h.symm]
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hT, smul_eq_mul]

section TopologicalFubini
variable [TopologicalSpace X] [BorelSpace X] {g : ℝ → X → X} (hg : Continuous (Function.uncurry g))
include hg

/-- Product-measure integrability of `(t, x) ↦ φ (g t x)` on `(volume.restrict (Ioc 0 T)).prod μ`
for compact forward-invariant `K` and continuous `φ`, `g`. -/
theorem integrable_uncurry_of_isCompact_support {K : Set X} (hK : IsCompact K)
    (hinv : IsForwardInvariant g K) {φ : X → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure X} (hμK : (μ : Measure X) Kᶜ = 0) (T : ℝ) :
    Integrable (fun p : ℝ × X ↦ φ (g p.1 p.2))
      ((volume.restrict (Set.Ioc 0 T)).prod (μ : Measure X)) := by
  obtain ⟨C, hC⟩ := (hK.image hφ.norm).isBounded.subset_closedBall 0
  refine Integrable.of_bound (hφ.comp hg).aestronglyMeasurable (max C 0) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae (mem_ae_iff.mpr hμK))] with p ⟨ht, hx⟩
  exact (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
    Metric.mem_closedBall.mp (hC ⟨g p.1 p.2, hinv ht.1.le hx, rfl⟩) : ‖φ (g p.1 p.2)‖ ≤ C).trans
    (le_max_left _ _)

private lemma integrable_flowBirkhoffIntegral_of_isCompact {K : Set X} (hK : IsCompact K)
    (hinv : IsForwardInvariant g K) {φ : X → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure X} (hμK : (μ : Measure X) Kᶜ = 0) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun x ↦ flowBirkhoffIntegral g φ T x) (μ : Measure X) := by
  simpa only [flowBirkhoffIntegral_def, intervalIntegral.integral_of_le hT] using
    (integrable_uncurry_of_isCompact_support hg hK hinv hφ hμK T).integral_prod_right

/-- Fubini time-average invariance on compact forward-invariant `K` (`0 ≤ T`). -/
theorem integral_flowBirkhoffIntegral_eq_mul {K : Set X} (hK : IsCompact K)
    (hinv : IsForwardInvariant g K) {φ : X → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ flowInvariantProbOn g K) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x, flowBirkhoffIntegral g φ T x ∂(μ : Measure X) = T * ∫ x, φ x ∂(μ : Measure X) :=
  integral_flowBirkhoffIntegral_eq_mul_of_integrable hμ.1 hφ.aestronglyMeasurable hT
    (integrable_uncurry_of_isCompact_support hg hK hinv hφ hμ.2 T)

/-- Normalized time-average invariance (`0 < T`): `(1 / T) * ∫ φ^T dμ = ∫ φ dμ`. -/
theorem inv_mul_integral_flowBirkhoffIntegral_eq {K : Set X} (hK : IsCompact K)
    (hinv : IsForwardInvariant g K) {φ : X → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ flowInvariantProbOn g K) {T : ℝ} (hT : 0 < T) :
    (1 / T) * ∫ x, flowBirkhoffIntegral g φ T x ∂(μ : Measure X) = ∫ x, φ x ∂(μ : Measure X) := by
  rw [integral_flowBirkhoffIntegral_eq_mul hg hK hinv hφ hμ hT.le, one_div,
    inv_mul_cancel_left₀ hT.ne']

/-- Fubini time-average invariance for bounded continuous `φ : X →ᵇ ℝ` (no `K` required). -/
theorem integral_flowBirkhoffIntegral_eq_mul_of_bcf (φ : X →ᵇ ℝ) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ flowInvariantProbSet g) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x, flowBirkhoffIntegral g φ T x ∂(μ : Measure X) = T * ∫ x, φ x ∂(μ : Measure X) :=
  integral_flowBirkhoffIntegral_eq_mul_of_integrable hμ φ.continuous.aestronglyMeasurable hT
    (Integrable.of_bound (φ.continuous.comp hg).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun p ↦ φ.norm_coe_le_norm (g p.1 p.2)))

/-- **Cohomology invariance of invariant integrals**: `IsFlowCohomologousOn g K ψ φ` implies
`∫ x, ψ x ∂μ = ∫ x, φ x ∂μ` for every `μ ∈ flowInvariantProbOn g K` (no transfer regularity). -/
theorem integral_eq_of_isFlowCohomologousOn {K : Set X} (hK : IsCompact K)
    (hinv : IsForwardInvariant g K) {ψ φ : X → ℝ} (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcob : IsFlowCohomologousOn g K ψ φ) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ flowInvariantProbOn g K) :
    ∫ x, ψ x ∂(μ : Measure X) = ∫ x, φ x ∂(μ : Measure X) := by
  rcases isFlowCohomologousOn_iff.mp hcob with ⟨η, B, hB, hdiff⟩
  set d : ℝ := |∫ x, ψ x ∂(μ : Measure X) - ∫ x, φ x ∂(μ : Measure X)|
  have hd_le : ∀ T : ℝ, 0 < T → T * d ≤ 2 * max B 0 := fun T hT ↦ by
    have hn := norm_integral_le_of_norm_le_const (C := 2 * max B 0)
      (f := fun x ↦ flowBirkhoffIntegral g ψ T x - flowBirkhoffIntegral g φ T x) (by
        filter_upwards [mem_ae_iff.mpr hμ.2] with x hx
        rw [Real.norm_eq_abs, hdiff T x hx]
        calc |η (g T x) - η x| ≤ |η (g T x)| + |η x| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB _ (hinv hT.le hx)) (hB _ hx)
          _ ≤ 2 * max B 0 := by linarith [le_max_left B 0])
    rw [integral_sub (integrable_flowBirkhoffIntegral_of_isCompact hg hK hinv hψ hμ.2 hT.le)
        (integrable_flowBirkhoffIntegral_of_isCompact hg hK hinv hφ hμ.2 hT.le),
      integral_flowBirkhoffIntegral_eq_mul hg hK hinv hψ hμ hT.le,
      integral_flowBirkhoffIntegral_eq_mul hg hK hinv hφ hμ hT.le, ← mul_sub,
      probReal_univ, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hT] at hn
    exact hn
  by_contra hne
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle := hd_le ((2 * max B 0 + 1) / d) (div_pos (by positivity) hd_pos)
  rw [div_mul_cancel₀ _ hd_pos.ne'] at hle; linarith

end TopologicalFubini
end FubiniAndCohomology

/-! ### 4. Continuous-Time Ergodic Optimization Theorem -/

section ErgodicOptimization
variable {X : Type*}

/-- Spatial supremum of the time-$T$ Birkhoff integral over `K`. -/
noncomputable def maxBirkhoffAvg (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun x ↦ flowBirkhoffIntegral g φ T x) '' K)

lemma maxBirkhoffAvg_def (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) (T : ℝ) :
    maxBirkhoffAvg g K φ T = sSup ((fun x ↦ flowBirkhoffIntegral g φ T x) '' K) := rfl

/-- Spatial infimum of the time-$T$ Birkhoff integral over `K`. -/
noncomputable def minBirkhoffAvg (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) (T : ℝ) : ℝ :=
  sInf ((fun x ↦ flowBirkhoffIntegral g φ T x) '' K)

lemma minBirkhoffAvg_def (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) (T : ℝ) :
    minBirkhoffAvg g K φ T = sInf ((fun x ↦ flowBirkhoffIntegral g φ T x) '' K) := rfl

@[simp, grind =] lemma maxBirkhoffAvg_zero (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) :
    maxBirkhoffAvg g K φ 0 = 0 := by
  by_cases hK : K.Nonempty
  · simp [maxBirkhoffAvg_def, hK.image_const]
  · rw [Set.not_nonempty_iff_eq_empty.mp hK, maxBirkhoffAvg_def, Set.image_empty, Real.sSup_empty]

@[simp, grind =] lemma maxBirkhoffAvg_neg_potential (g : ℝ → X → X) (K : Set X) (φ : X → ℝ)
    (T : ℝ) : maxBirkhoffAvg g K (-φ) T = -minBirkhoffAvg g K φ T := by
  simp only [maxBirkhoffAvg_def, minBirkhoffAvg_def, flowBirkhoffIntegral_neg_potential,
    image_neg_eq, Real.sSup_neg]

@[simp, grind =] lemma minBirkhoffAvg_neg_potential (g : ℝ → X → X) (K : Set X) (φ : X → ℝ)
    (T : ℝ) : minBirkhoffAvg g K (-φ) T = -maxBirkhoffAvg g K φ T := by
  have h := maxBirkhoffAvg_neg_potential g K (-φ) T; rw [neg_neg] at h; linarith

@[simp, grind =] lemma minBirkhoffAvg_zero (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) :
    minBirkhoffAvg g K φ 0 = 0 := by
  have h := maxBirkhoffAvg_zero g K (-φ); rw [maxBirkhoffAvg_neg_potential] at h; linarith

/-- For nonempty `K`, `maxBirkhoffAvg` of a constant potential `c` equals `T * c`. -/
theorem maxBirkhoffAvg_const (g : ℝ → X → X) {K : Set X} (hK : K.Nonempty) (c T : ℝ) :
    maxBirkhoffAvg g K (fun _ ↦ c) T = T * c := by simp [maxBirkhoffAvg_def, hK.image_const]

/-- For nonempty `K`, `minBirkhoffAvg` of a constant potential `c` equals `T * c`. -/
theorem minBirkhoffAvg_const (g : ℝ → X → X) {K : Set X} (hK : K.Nonempty) (c T : ℝ) :
    minBirkhoffAvg g K (fun _ ↦ c) T = T * c := by simp [minBirkhoffAvg_def, hK.image_const]

section ErgodicExtremaDefs
variable [MeasurableSpace X]

/-- The ergodic maximum (supremum of invariant integrals) of `φ` for flow `g` on `K`. -/
noncomputable def ergodicMax (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) '' flowInvariantProbOn g K)

lemma ergodicMax_def (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) : ergodicMax g K φ =
    sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) ''
      flowInvariantProbOn g K) := rfl

/-- The ergodic minimum (infimum of invariant integrals) of `φ` for flow `g` on `K`. -/
noncomputable def ergodicMin (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) : ℝ :=
  sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) '' flowInvariantProbOn g K)

lemma ergodicMin_def (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) : ergodicMin g K φ =
    sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) ''
      flowInvariantProbOn g K) := rfl

/-- For nonempty `flowInvariantProbOn g K`, `ergodicMax` of a constant equals `c`. -/
theorem ergodicMax_const {g : ℝ → X → X} {K : Set X} (hne : (flowInvariantProbOn g K).Nonempty)
    (c : ℝ) : ergodicMax g K (fun _ ↦ c) = c := by simp [ergodicMax_def, hne.image_const]

/-- For nonempty `flowInvariantProbOn g K`, `ergodicMin` of a constant equals `c`. -/
theorem ergodicMin_const {g : ℝ → X → X} {K : Set X} (hne : (flowInvariantProbOn g K).Nonempty)
    (c : ℝ) : ergodicMin g K (fun _ ↦ c) = c := by simp [ergodicMin_def, hne.image_const]

@[simp, grind =] lemma ergodicMax_neg_potential (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) :
    ergodicMax g K (-φ) = -ergodicMin g K φ := by
  simp only [ergodicMax_def, ergodicMin_def, Pi.neg_apply, integral_neg, image_neg_eq,
    Real.sSup_neg]

@[simp, grind =] lemma ergodicMin_neg_potential (g : ℝ → X → X) (K : Set X) (φ : X → ℝ) :
    ergodicMin g K (-φ) = -ergodicMax g K φ := by
  have h := ergodicMax_neg_potential g K (-φ); rw [neg_neg] at h; linarith
end ErgodicExtremaDefs

section OptimizationTop
variable [TopologicalSpace X] {g : ℝ → X → X} (hg : Continuous (Function.uncurry g))
include hg

/-- Continuity of `x ↦ flowBirkhoffIntegral g φ T x` from joint continuity of `g` and `φ`. -/
theorem continuous_flowBirkhoffIntegral {φ : X → ℝ} (hφ : Continuous φ) (T : ℝ) :
    Continuous (fun x : X ↦ flowBirkhoffIntegral g φ T x) := by
  simpa only [flowBirkhoffIntegral_def] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t ↦ φ (g t x)) (μ := volume) (hφ.comp (hg.comp continuous_swap)) 0 T

/-- On compact nonempty `K`, `maxBirkhoffAvg g K φ T` is attained at some `x₀ ∈ K`. -/
theorem exists_mem_eq_maxBirkhoffAvg {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {φ : X → ℝ} (hφ : Continuous φ) (T : ℝ) :
    ∃ x₀ ∈ K, flowBirkhoffIntegral g φ T x₀ = maxBirkhoffAvg g K φ T := by
  have hc := continuous_flowBirkhoffIntegral hg hφ T
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  exact ⟨x₀, hx₀, le_antisymm (le_csSup (hK.image hc).bddAbove ⟨x₀, hx₀, rfl⟩)
    (csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))⟩

/-- **Subadditivity of `Dynamics.maxBirkhoffAvg`** for `0 ≤ S` on compact nonempty
forward-invariant `K`. -/
theorem maxBirkhoffAvg_add_le (hadd : ∀ s t y, g (s + t) y = g s (g t y)) {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : IsForwardInvariant g K) {φ : X → ℝ}
    (hφ : Continuous φ) {S : ℝ} (hS : 0 ≤ S) (T : ℝ) :
    maxBirkhoffAvg g K φ (S + T) ≤ maxBirkhoffAvg g K φ S + maxBirkhoffAvg g K φ T := by
  have horb : IsOrbitContinuous g φ := fun v ↦ hφ.comp (continuous_curry_right hg v)
  rw [maxBirkhoffAvg_def]; refine csSup_le (hne.image _) fun _ ⟨x, hx, hr⟩ ↦ ?_
  rw [← hr]; dsimp only; rw [flowBirkhoffIntegral_add hadd horb S T x]
  exact add_le_add (le_csSup (hK.image (continuous_flowBirkhoffIntegral hg hφ S)).bddAbove
    ⟨x, hx, rfl⟩) (le_csSup (hK.image (continuous_flowBirkhoffIntegral hg hφ T)).bddAbove
    ⟨g S x, hinv hS hx, rfl⟩)

/-- **Superadditivity of `Dynamics.minBirkhoffAvg`** for `0 ≤ S`. -/
theorem minBirkhoffAvg_add_ge (hadd : ∀ s t y, g (s + t) y = g s (g t y)) {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : IsForwardInvariant g K) {φ : X → ℝ}
    (hφ : Continuous φ) {S : ℝ} (hS : 0 ≤ S) (T : ℝ) :
    minBirkhoffAvg g K φ S + minBirkhoffAvg g K φ T ≤ minBirkhoffAvg g K φ (S + T) := by
  have h := maxBirkhoffAvg_add_le hg hadd hK hne hinv hφ.neg hS T
  simp only [maxBirkhoffAvg_neg_potential] at h; linarith

end OptimizationTop

section CohomologyExtrema
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {g : ℝ → X → X}
  (hg : Continuous (Function.uncurry g)) {K : Set X} (hK : IsCompact K)
  (hinv : IsForwardInvariant g K) {ψ φ : X → ℝ} (hψ : Continuous ψ) (hφ : Continuous φ)
  (hcob : IsFlowCohomologousOn g K ψ φ)
include hg hK hinv hψ hφ hcob

/-- Cohomology invariance of `Dynamics.ergodicMax`. -/
theorem ergodicMax_eq_of_isFlowCohomologousOn : ergodicMax g K ψ = ergodicMax g K φ := by
  rw [ergodicMax_def, ergodicMax_def]; congr 1; ext r; simp only [Set.mem_image]
  exact ⟨fun ⟨μ, hμ, hr⟩ ↦ ⟨μ, hμ, hr ▸ (integral_eq_of_isFlowCohomologousOn hg hK hinv hψ hφ hcob
    hμ).symm⟩, fun ⟨μ, hμ, hr⟩ ↦ ⟨μ, hμ, hr ▸ integral_eq_of_isFlowCohomologousOn hg hK hinv hψ hφ
    hcob hμ⟩⟩

/-- Cohomology invariance of `Dynamics.ergodicMin`. -/
theorem ergodicMin_eq_of_isFlowCohomologousOn : ergodicMin g K ψ = ergodicMin g K φ := by
  have hneg : IsFlowCohomologousOn g K (-ψ) (-φ) := by
    rcases isFlowCohomologousOn_iff.mp hcob with ⟨η, B, hB, hd⟩
    exact ⟨-η, B, fun u hu ↦ by simpa using hB u hu, fun T v hv ↦ by
      simp only [flowBirkhoffIntegral_neg_potential, Pi.neg_apply]; linarith [hd T v hv]⟩
  have h := ergodicMax_eq_of_isFlowCohomologousOn hg hK hinv hψ.neg hφ.neg hneg
  rw [ergodicMax_neg_potential, ergodicMax_neg_potential] at h; linarith

end CohomologyExtrema

section OptimizationMain
variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [HasOuterApproxClosed X]
  [BorelSpace X]

private lemma bddAbove_integral_flowInvariantProbOn {g : ℝ → X → X}
    (hcont_x : ∀ t : ℝ, Continuous (g t)) {K : Set X} (hK : IsCompact K) {φ : X → ℝ}
    (hφ : Continuous φ) :
    BddAbove ((fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) ''
      flowInvariantProbOn g K) :=
  ((isCompact_flowInvariantProbOn hcont_x hK).image_of_continuousOn
    ((continuousOn_integral_of_isCompact hK hφ).mono fun _ h ↦ h.2)).bddAbove

/-- For every `μ ∈ flowInvariantProbOn g K`, `∫ x, φ x ∂μ ≤ ergodicMax g K φ`. -/
theorem le_ergodicMax {g : ℝ → X → X} (hcont_x : ∀ t : ℝ, Continuous (g t)) {K : Set X}
    (hK : IsCompact K) {φ : X → ℝ} (hφ : Continuous φ) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ flowInvariantProbOn g K) : ∫ x, φ x ∂(μ : Measure X) ≤ ergodicMax g K φ :=
  le_csSup (bddAbove_integral_flowInvariantProbOn hcont_x hK hφ) ⟨μ, hμ, rfl⟩

/-- For every `μ ∈ flowInvariantProbOn g K`, `ergodicMin g K φ ≤ ∫ x, φ x ∂μ`. -/
theorem ergodicMin_le {g : ℝ → X → X} (hcont_x : ∀ t : ℝ, Continuous (g t)) {K : Set X}
    (hK : IsCompact K) {φ : X → ℝ} (hφ : Continuous φ) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ flowInvariantProbOn g K) : ergodicMin g K φ ≤ ∫ x, φ x ∂(μ : Measure X) := by
  have h := le_ergodicMax hcont_x hK hφ.neg hμ
  rw [ergodicMax_neg_potential] at h; simp only [Pi.neg_apply, integral_neg] at h; linarith

variable {g : ℝ → X → X} (hg : Continuous (Function.uncurry g))
  (hadd : ∀ s t y, g (s + t) y = g s (g t y)) {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
  (hinv : IsForwardInvariant g K) {φ : X → ℝ} (hφ : Continuous φ)
include hg hadd hK hne hinv hφ

/-- **Attainment of `ergodicMax`**: some `μ₀ ∈ flowInvariantProbOn g K` achieves `ergodicMax`. -/
theorem exists_mem_flowInvariantProbOn_eq_ergodicMax :
    ∃ μ₀ ∈ flowInvariantProbOn g K, ∫ x, φ x ∂(μ₀ : Measure X) = ergodicMax g K φ := by
  have hne_inv := nonempty_flowInvariantProbOn hadd (continuous_curry_left hg)
    (continuous_curry_right hg) hK hne hinv
  have hcomp := isCompact_flowInvariantProbOn (continuous_curry_left hg) hK
  obtain ⟨μ₀, hμ₀, hmax⟩ := hcomp.exists_isMaxOn hne_inv
    ((continuousOn_integral_of_isCompact hK hφ).mono fun _ h ↦ h.2)
  exact ⟨μ₀, hμ₀, le_antisymm (le_ergodicMax (continuous_curry_left hg) hK hφ hμ₀)
    (csSup_le (hne_inv.image _) (by rintro _ ⟨μ, hμ, rfl⟩; exact hmax hμ))⟩

/-- **Attainment of `ergodicMin`**: some `μ₀ ∈ flowInvariantProbOn g K` achieves `ergodicMin`. -/
theorem exists_mem_flowInvariantProbOn_eq_ergodicMin :
    ∃ μ₀ ∈ flowInvariantProbOn g K, ∫ x, φ x ∂(μ₀ : Measure X) = ergodicMin g K φ := by
  obtain ⟨μ₀, hμ₀, hmax⟩ := exists_mem_flowInvariantProbOn_eq_ergodicMax hg hadd hK hne hinv hφ.neg
  rw [ergodicMax_neg_potential] at hmax; simp only [Pi.neg_apply, integral_neg] at hmax
  exact ⟨μ₀, hμ₀, by linarith⟩

/-- **Lower bound**: for every `0 < T`, `ergodicMax g K φ ≤ maxBirkhoffAvg g K φ T / T`. -/
theorem ergodicMax_le_maxBirkhoffAvg_div {T : ℝ} (hT : 0 < T) :
    ergodicMax g K φ ≤ maxBirkhoffAvg g K φ T / T := by
  have hne_inv := nonempty_flowInvariantProbOn hadd (continuous_curry_left hg)
    (continuous_curry_right hg) hK hne hinv
  have hbdd := (hK.image (continuous_flowBirkhoffIntegral hg hφ T)).bddAbove
  rw [ergodicMax_def]; refine csSup_le (hne_inv.image _) fun _ ⟨μ, hμ, hr⟩ ↦ ?_
  rw [← hr]; refine (le_div_iff₀' hT).mpr ?_
  rw [← integral_flowBirkhoffIntegral_eq_mul hg hK hinv hφ hμ hT.le]
  exact (integral_mono_ae (integrable_flowBirkhoffIntegral_of_isCompact hg hK hinv hφ hμ.2 hT.le)
    (integrable_const (maxBirkhoffAvg g K φ T))
    (by filter_upwards [mem_ae_iff.mpr hμ.2] with x hx; exact le_csSup hbdd ⟨x, hx, rfl⟩)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- **Dual upper bound**: for every `0 < T`, `minBirkhoffAvg g K φ T / T ≤ ergodicMin g K φ`. -/
theorem minBirkhoffAvg_div_le_ergodicMin {T : ℝ} (hT : 0 < T) :
    minBirkhoffAvg g K φ T / T ≤ ergodicMin g K φ := by
  have h := ergodicMax_le_maxBirkhoffAvg_div hg hadd hK hne hinv hφ.neg hT
  rw [ergodicMax_neg_potential, maxBirkhoffAvg_neg_potential, neg_div] at h; linarith

/-- **Continuous-Time Ergodic Optimization Theorem (Supremum Limit)**:
`Tendsto (fun T ↦ maxBirkhoffAvg g K φ T / T) atTop (𝓝 (ergodicMax g K φ))`. -/
theorem tendsto_maxBirkhoffAvg_div_ergodicMax :
    Tendsto (fun T ↦ maxBirkhoffAvg g K φ T / T) atTop (𝓝 (ergodicMax g K φ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  have hfreq : ∀ n : ℕ, ∃ T : ℝ, (n : ℝ) + 1 ≤ T ∧
      ergodicMax g K φ + ε ≤ maxBirkhoffAvg g K φ T / T := fun n ↦ by
    obtain ⟨T, hTn, hdist⟩ := hnot ((n : ℝ) + 1)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ergodicMax_le_maxBirkhoffAvg_div hg hadd hK
      hne hinv hφ (lt_of_lt_of_le (by positivity) hTn)))] at hdist
    exact ⟨T, hTn, by linarith⟩
  choose T hTn hTbound using hfreq
  have hTpos : ∀ n : ℕ, 0 < T n := fun n ↦ lt_of_lt_of_le (by positivity) (hTn n)
  choose x hxK hxEq using fun n ↦ exists_mem_eq_maxBirkhoffAvg hg hK hne hφ (T n)
  let μs : ℕ → ProbabilityMeasure X := fun n ↦ empiricalProbMeasure g (x n) (T n) (hTpos n)
  have hmem : ∀ n, μs n ∈ {ν : ProbabilityMeasure X | (ν : Measure X) Kᶜ = 0} := fun n ↦
    empiricalProbMeasure_compl_eq_zero_of_isForwardInvariant hK.isClosed.measurableSet hinv
      (hxK n) (hTpos n) (continuous_curry_right hg (x n)).measurable.aemeasurable
  obtain ⟨μ, hμK, hc⟩ := (isCompact_probMeasure_compl_eq_zero hK).exists_mapClusterPt (f := atTop)
    (tendsto_principal.mpr (Eventually.of_forall hmem))
  have hμ_inv := mem_flowInvariantProbOn_of_mapClusterPt_empiricalProbMeasure hadd
    (continuous_curry_left hg) (continuous_curry_right hg) hK.isClosed hinv hxK hTpos
    (tendsto_atTop_mono hTn (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) hc
  rcases mapClusterPt_iff_ultrafilter.mp hc with ⟨U, _, hU⟩
  have hge : ergodicMax g K φ + ε ≤ ∫ y, φ y ∂(μ : Measure X) :=
    ge_of_tendsto' (((continuousOn_integral_of_isCompact hK hφ) μ hμK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within μs hU (Eventually.of_forall hmem)))
      fun n ↦ by
        dsimp only [Function.comp_apply, μs]
        rw [integral_empiricalProbMeasure (g := g) (x := x n) (hTpos n)
          (continuous_curry_right hg (x n)).measurable.aemeasurable hφ.aestronglyMeasurable,
          hxEq n, one_div_mul_eq_div]
        exact hTbound n
  linarith [le_ergodicMax (continuous_curry_left hg) hK hφ hμ_inv]

/-- **Continuous-Time Ergodic Optimization Identity (`sInf` form)**:
`sInf ((fun T ↦ maxBirkhoffAvg g K φ T / T) '' Set.Ioi 0) = ergodicMax g K φ`. -/
theorem sInf_maxBirkhoffAvg_div_eq_ergodicMax :
    sInf ((fun T ↦ maxBirkhoffAvg g K φ T / T) '' Set.Ioi 0) = ergodicMax g K φ := by
  have hlow : ∀ r ∈ (fun T ↦ maxBirkhoffAvg g K φ T / T) '' Set.Ioi 0, ergodicMax g K φ ≤ r :=
    fun _ ⟨_, hT, hr⟩ ↦ hr ▸ ergodicMax_le_maxBirkhoffAvg_div hg hadd hK hne hinv hφ hT
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf ⟨_, 1, by norm_num, rfl⟩ hlow)
  obtain ⟨M, hM⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_maxBirkhoffAvg_div_ergodicMax hg hadd hK hne hinv hφ)) ε hε
  have hdist := hM (max M 1) (le_max_left M 1); rw [Real.dist_eq] at hdist
  exact (csInf_le ⟨ergodicMax g K φ, hlow⟩
    ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), rfl⟩).trans
    (by linarith [(abs_lt.mp hdist).2])

/-- **Continuous-Time Ergodic Optimization Theorem (Infimum Limit)**:
`Tendsto (fun T ↦ minBirkhoffAvg g K φ T / T) atTop (𝓝 (ergodicMin g K φ))`. -/
theorem tendsto_minBirkhoffAvg_div_ergodicMin :
    Tendsto (fun T ↦ minBirkhoffAvg g K φ T / T) atTop (𝓝 (ergodicMin g K φ)) := by
  simpa only [maxBirkhoffAvg_neg_potential, ergodicMax_neg_potential, neg_div, neg_neg] using
    (tendsto_maxBirkhoffAvg_div_ergodicMax hg hadd hK hne hinv hφ.neg).neg

/-- **Continuous-Time Ergodic Optimization Identity (`sSup` form)**:
`sSup ((fun T ↦ minBirkhoffAvg g K φ T / T) '' Set.Ioi 0) = ergodicMin g K φ`. -/
theorem sSup_minBirkhoffAvg_div_eq_ergodicMin :
    sSup ((fun T ↦ minBirkhoffAvg g K φ T / T) '' Set.Ioi 0) = ergodicMin g K φ := by
  have h := sInf_maxBirkhoffAvg_div_eq_ergodicMax hg hadd hK hne hinv hφ.neg
  simp only [maxBirkhoffAvg_neg_potential, neg_div, image_neg_eq, Real.sInf_neg,
    ergodicMax_neg_potential] at h; linarith

end OptimizationMain
end ErgodicOptimization

/-! ### 5. Non-Vacuous Concrete Witnesses -/

section ConcreteWitnesses

/-- Every Dirac probability measure is invariant under the identity flow `fun (_ : ℝ) y ↦ y`. -/
theorem dirac_mem_flowInvariantProbSet_id {X : Type*} [MeasurableSpace X] (x : X) :
    (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure X) ∈
      flowInvariantProbSet (fun (_ : ℝ) (y : X) ↦ y) := fun _ ↦ MeasurePreserving.id _

/-- **Identity-flow witness on `Bool`**: `ergodicMax = max (φ false) (φ true)`. -/
theorem ergodicMax_id_bool (φ : Bool → ℝ) :
    ergodicMax (fun _ (b : Bool) ↦ b) Set.univ φ = max (φ false) (φ true) := by
  let δ : Bool → ProbabilityMeasure Bool := fun b ↦ ⟨Measure.dirac b, inferInstance⟩
  have hδ : ∀ b, δ b ∈ flowInvariantProbOn (fun _ (c : Bool) ↦ c) Set.univ := fun b ↦ by
    rw [flowInvariantProbOn_univ]; exact dirac_mem_flowInvariantProbSet_id b
  have hle : ∀ μ : ProbabilityMeasure Bool,
      ∫ b, φ b ∂(μ : Measure Bool) ≤ max (φ false) (φ true) := fun μ ↦
    (integral_mono Integrable.of_finite (integrable_const (max (φ false) (φ true))) fun b ↦
      by cases b <;> [exact le_max_left _ _; exact le_max_right _ _]).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
  have hbdd : BddAbove ((fun μ : ProbabilityMeasure Bool ↦ ∫ b, φ b ∂(μ : Measure Bool)) ''
      flowInvariantProbOn (fun _ (b : Bool) ↦ b) Set.univ) :=
    ⟨max (φ false) (φ true), fun _ ⟨μ, _, hr⟩ ↦ hr ▸ hle μ⟩
  rw [ergodicMax_def]
  exact le_antisymm (csSup_le ⟨_, δ false, hδ false, rfl⟩ fun _ ⟨μ, _, hr⟩ ↦ hr ▸ hle μ)
    (max_le (by simpa [δ] using le_csSup hbdd ⟨δ false, hδ false, rfl⟩)
      (by simpa [δ] using le_csSup hbdd ⟨δ true, hδ true, rfl⟩))

/-- **Identity-flow witness on `Bool` (dual minimum)**: `ergodicMin = min (φ false) (φ true)`. -/
theorem ergodicMin_id_bool (φ : Bool → ℝ) :
    ergodicMin (fun _ (b : Bool) ↦ b) Set.univ φ = min (φ false) (φ true) := by
  have h := ergodicMax_id_bool (-φ)
  rw [ergodicMax_neg_potential] at h; simp only [Pi.neg_apply, max_neg_neg] at h; linarith

/-- The $2$-periodic rotation flow on `AddCircle (2 : ℝ)`: `t ↦ (x ↦ (t : AddCircle 2) + x)`. -/
def circleRotationFlow (t : ℝ) (x : AddCircle (2 : ℝ)) : AddCircle (2 : ℝ) :=
  (t : AddCircle (2 : ℝ)) + x

lemma circleRotationFlow_def (t : ℝ) (x : AddCircle (2 : ℝ)) :
    circleRotationFlow t x = (t : AddCircle (2 : ℝ)) + x := rfl

@[simp, grind =] lemma circleRotationFlow_zero (x : AddCircle (2 : ℝ)) :
    circleRotationFlow 0 x = x := by simp [circleRotationFlow_def]

/-- Joint continuity of `Dynamics.circleRotationFlow`. -/
theorem continuous_circleRotationFlow : Continuous (Function.uncurry circleRotationFlow) :=
  ((AddCircle.continuous_mk' (2 : ℝ)).comp continuous_fst).add continuous_snd

/-- Additivity of `Dynamics.circleRotationFlow`. -/
theorem circleRotationFlow_add (s t : ℝ) (x : AddCircle (2 : ℝ)) :
    circleRotationFlow (s + t) x = circleRotationFlow s (circleRotationFlow t x) := by
  simp [circleRotationFlow_def, add_assoc]

/-- The real cosine observable `x ↦ (fourier 1 x).re` on `AddCircle (2 : ℝ)`. -/
noncomputable def circleCosPotential (x : AddCircle (2 : ℝ)) : ℝ :=
  (AddCircle.fourier (T := (2 : ℝ)) (1 : ℤ) x).re

lemma circleCosPotential_def (x : AddCircle (2 : ℝ)) :
    circleCosPotential x = (AddCircle.fourier (T := (2 : ℝ)) (1 : ℤ) x).re := rfl

/-- Continuity of `Dynamics.circleCosPotential`. -/
theorem continuous_circleCosPotential : Continuous circleCosPotential :=
  Complex.continuous_re.comp (AddCircle.fourier (T := (2 : ℝ)) (1 : ℤ)).continuous

@[simp, grind =] lemma circleCosPotential_coe (a : ℝ) :
    circleCosPotential (a : AddCircle (2 : ℝ)) = Real.cos (Real.pi * a) := by
  rw [circleCosPotential_def, AddCircle.fourier_coe_apply,
    show (2 * Real.pi * Complex.I * (1 : ℤ) * (a : ℂ) / (2 : ℝ)) =
      ((Real.pi * a : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- Every orbit of `circleRotationFlow` has vanishing period-`2` `circleCosPotential` integral. -/
theorem flowBirkhoffIntegral_circleRotationFlow_two (x : AddCircle (2 : ℝ)) :
    flowBirkhoffIntegral circleRotationFlow circleCosPotential 2 x = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x; rw [flowBirkhoffIntegral_def]
  simp_rw [show ∀ t : ℝ, circleCosPotential (circleRotationFlow t (a : AddCircle (2 : ℝ))) =
    Real.cos (Real.pi * (t + a)) from fun t ↦ by
      rw [show circleRotationFlow t (a : AddCircle (2 : ℝ)) = ((t + a : ℝ) : AddCircle (2 : ℝ)) by
        simp [circleRotationFlow_def], circleCosPotential_coe]]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun u : ℝ ↦ (1 / Real.pi) * Real.sin (Real.pi * (u + a)))
        (Real.cos (Real.pi * (t + a))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi * (u + a)) Real.pi t := by
      simpa using ((hasDerivAt_id t).add_const a).const_mul Real.pi
    convert h1.sin.const_mul (1 / Real.pi) using 1; field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_cos.comp
    (continuous_const.mul (continuous_id.add continuous_const))).intervalIntegrable 0 2)]
  simp only [zero_add]
  rw [show Real.pi * (2 + a) = Real.pi * a + 2 * Real.pi by ring, Real.sin_add_two_pi, sub_self]

private lemma image_integral_circleCosPotential_eq_singleton :
    ((fun μ : ProbabilityMeasure (AddCircle (2 : ℝ)) ↦
      ∫ x, circleCosPotential x ∂(μ : Measure (AddCircle (2 : ℝ)))) ''
      flowInvariantProbOn circleRotationFlow Set.univ) = {0} := by
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  have hne := nonempty_flowInvariantProbOn circleRotationFlow_add
    (continuous_curry_left continuous_circleRotationFlow)
    (continuous_curry_right continuous_circleRotationFlow)
    isCompact_univ Set.univ_nonempty (fun _ _ _ _ ↦ Set.mem_univ _)
  have hz : ∀ μ ∈ flowInvariantProbOn circleRotationFlow Set.univ,
      ∫ x, circleCosPotential x ∂(μ : Measure (AddCircle (2 : ℝ))) = 0 := fun μ hμ ↦ by
    have hf := integral_flowBirkhoffIntegral_eq_mul continuous_circleRotationFlow isCompact_univ
      (fun _ _ _ _ ↦ Set.mem_univ _) continuous_circleCosPotential hμ (by norm_num : (0 : ℝ) ≤ 2)
    simp_rw [flowBirkhoffIntegral_circleRotationFlow_two] at hf; simp only [integral_zero] at hf
    linarith
  ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
  exact ⟨fun ⟨μ, hμ, hr⟩ ↦ by rw [← hr, hz μ hμ],
    fun hr ↦ ⟨hne.some, hne.some_mem, by rw [hz _ hne.some_mem, hr]⟩⟩

/-- For `Dynamics.circleRotationFlow`, the ergodic maximum of `circleCosPotential` is `0`. -/
theorem ergodicMax_circleRotationFlow_eq_zero :
    ergodicMax circleRotationFlow Set.univ circleCosPotential = 0 := by
  rw [ergodicMax_def, image_integral_circleCosPotential_eq_singleton, csSup_singleton]

/-- Dual minimum witness: `ergodicMin` of `Dynamics.circleCosPotential` is also `0`. -/
theorem ergodicMin_circleRotationFlow_eq_zero :
    ergodicMin circleRotationFlow Set.univ circleCosPotential = 0 := by
  rw [ergodicMin_def, image_integral_circleCosPotential_eq_singleton, csInf_singleton]

/-- Strict separation witness: on `AddCircle (2 : ℝ)` under `circleRotationFlow`,
`ergodicMax = 0 < 1 = sSup (Set.range circleCosPotential)`. -/
theorem ergodicMax_circleRotationFlow_lt_sSup :
    ergodicMax circleRotationFlow Set.univ circleCosPotential <
      sSup (Set.range circleCosPotential) := by
  have hbdd : BddAbove (Set.range circleCosPotential) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
           rw [circleCosPotential_coe]; exact Real.cos_le_one _⟩
  have hzero : circleCosPotential (0 : AddCircle (2 : ℝ)) = 1 := by
    change circleCosPotential ((0 : ℝ) : AddCircle (2 : ℝ)) = 1
    rw [circleCosPotential_coe, mul_zero, Real.cos_zero]
  rw [ergodicMax_circleRotationFlow_eq_zero]
  exact lt_of_lt_of_le zero_lt_one (hzero ▸ le_csSup hbdd ⟨0, rfl⟩)

end ConcreteWitnesses
end Dynamics
