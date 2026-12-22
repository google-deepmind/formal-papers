module

public import PaperLib.Dynamics.AverageShadowing.BesicovitchMetric
public import PaperLib.Dynamics.Ergodic.Joining
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# The Joining Metric $\bar{\rho}$, Generic Points, and Ergodic Closedness

Develops the $\bar{\rho}$ joining distance `MeasureTheory.joiningDist` on compact metric dynamical
systems $(X, T)$, its metric, extreme-point, and weak*-convergence properties,
$\bar{\rho}$-closedness of ergodic invariant probability measures, and the BCKO generic-point
Besicovitch upper bound `Dynamics.joiningDist_le_orbitBesicovitchDist_of_isGenericPoint` (and its
one-sided form).

## Main declarations

- `MeasureTheory.joiningDist`, `MeasureTheory.joiningDist_def`, `MeasureTheory.joiningDist_nonneg`,
  `MeasureTheory.joiningDist_self`, `MeasureTheory.joiningDist_symm`,
  `MeasureTheory.joiningDist_le_of_isJoining`, `MeasureTheory.joiningDist_le_diam`.
- `MeasureTheory.exists_extremePoint_joinings_integral_dist_eq`,
  `MeasureTheory.exists_isJoining_integral_dist_eq`,
  `MeasureTheory.ergodic_prodMap_of_mem_extremePoints_joinings`.
- `MeasureTheory.wassersteinEDist_one_le_ofReal_joiningDist`,
  `MeasureTheory.joiningDist_eq_zero_iff`,
  `MeasureTheory.tendsto_probabilityMeasure_of_tendsto_joiningDist_zero`,
  `MeasureTheory.joiningDist_triangle`, `MeasureTheory.ergodic_of_tendsto_joiningDist_zero`.
- `Dynamics.IsGenericPoint`, `Dynamics.isGenericPoint_def`, `Dynamics.isGenericPoint_iff`,
  `Dynamics.ae_isGenericPoint_of_ergodic`,
  `Dynamics.exists_invariant_joiningDist_le_orbitBesicovitchDist_of_isGenericPoint`,
  `Dynamics.joiningDist_le_orbitBesicovitchDist_of_isGenericPoint`.
- `Dynamics.joiningDist_bool_dirac_witness`, `Dynamics.isGenericPoint_bool_not_witness`.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### The joining distance $\bar{\rho}$ -/

section JoiningDist

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The $\bar{\rho}$-joining distance between two measures `μ, ν` under `T : X → X`, defined as
the infimum of `∫ z, dist z.1 z.2 ∂ρ` over all joinings `ρ ∈ joinings T T μ ν`. -/
noncomputable def joiningDist (T : X → X) (μ ν : Measure X) : ℝ :=
  sInf ((fun ρ : Measure (X × X) ↦ ∫ z, dist z.1 z.2 ∂ρ) '' joinings T T μ ν)

/-- Definitional unfolding of `MeasureTheory.joiningDist`. -/
theorem joiningDist_def (T : X → X) (μ ν : Measure X) : joiningDist T μ ν =
    sInf ((fun ρ : Measure (X × X) ↦ ∫ z, dist z.1 z.2 ∂ρ) '' joinings T T μ ν) := rfl

/-- The joining distance `joiningDist T μ ν` is always nonnegative. -/
theorem joiningDist_nonneg (T : X → X) (μ ν : Measure X) : 0 ≤ joiningDist T μ ν :=
  Real.sInf_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ dist_nonneg

/-- Any joining `ρ` of `(T, μ)` and `(T, ν)` bounds `joiningDist T μ ν` from above by its
expected distance `∫ z, dist z.1 z.2 ∂ρ`. -/
theorem joiningDist_le_of_isJoining {T : X → X} {μ ν : Measure X} {ρ : Measure (X × X)}
    (hρ : IsJoining T T μ ν ρ) : joiningDist T μ ν ≤ ∫ z, dist z.1 z.2 ∂ρ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ dist_nonneg⟩
    ⟨ρ, mem_joinings_iff.mpr hρ, rfl⟩

/-- The joining distance from a `T`-invariant probability measure to itself is `0`. -/
@[simp]
theorem joiningDist_self {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) : joiningDist T μ μ = 0 := by
  refine le_antisymm ((joiningDist_le_of_isJoining hT.isJoining_map_diag).trans_eq ?_)
    (joiningDist_nonneg T μ μ)
  have hdiag : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
  by_cases h : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 z.2) (μ.map fun x ↦ (x, x))
  · rw [integral_map hdiag.aemeasurable h]; simp
  · exact integral_non_aestronglyMeasurable h

/-- Symmetry of `MeasureTheory.joiningDist` for measurable `T`. -/
theorem joiningDist_symm {T : X → X} (hT : Measurable T) (μ ν : Measure X) :
    joiningDist T μ ν = joiningDist T ν μ := by
  have hbij := bijOn_map_swap_joinings (T := T) (S := T) (μ := μ) (ν := ν) hT hT
  have hint_swap : ∀ ρ : Measure (X × X),
      ∫ z, dist z.1 z.2 ∂(ρ.map Prod.swap) = ∫ z, dist z.1 z.2 ∂ρ := fun ρ ↦ by
    let e : X × X ≃ᵐ X × X := MeasurableEquiv.prodComm
    change ∫ z, dist z.1 z.2 ∂(ρ.map e) = _
    rw [e.measurableEmbedding.integral_map]
    exact integral_congr_ae (.of_forall fun z ↦ dist_comm z.2 z.1)
  simp only [joiningDist_def]; congr 1; ext r
  exact ⟨fun ⟨ρ, hρ, hr⟩ ↦ ⟨ρ.map Prod.swap, hbij.mapsTo hρ, hr ▸ hint_swap ρ⟩,
    fun ⟨σ, hσ, hr⟩ ↦ let ⟨ρ, hρ, h⟩ := hbij.surjOn hσ; ⟨ρ, hρ, hr ▸ h ▸ (hint_swap ρ).symm⟩⟩

/-- On a bounded pseudometric space, `joiningDist T μ ν` is bounded above by `Metric.diam univ`. -/
theorem joiningDist_le_diam [BoundedSpace X] {T : X → X} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν) :
    joiningDist T μ ν ≤ Metric.diam (Set.univ : Set X) := by
  refine (joiningDist_le_of_isJoining (hμ.isJoining_prod hν)).trans ?_
  by_cases hint : Integrable (fun z : X × X ↦ dist z.1 z.2) (μ.prod ν)
  · simpa [integral_const] using integral_mono hint (integrable_const _) fun _ ↦
      Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance) ⟨⟩ ⟨⟩
  · rw [integral_undef hint]; exact Metric.diam_nonneg

end JoiningDist

/-! ### Compactness, extreme-point attainment, and $(T \times T)$-ergodicity -/

section ExtremePoints

private lemma integrable_of_continuous_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def probToWeakDual {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : ProbabilityMeasure Ω) :
    WeakDual ℝ C(Ω, ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : C(Ω, ℝ) ↦ ∫ x, f x ∂(ν : Measure Ω)
      map_add' := fun f g ↦ integral_add (integrable_of_continuous_compact _ f.continuous)
        (integrable_of_continuous_compact _ g.continuous)
      map_smul' := fun c f ↦ integral_const_mul c fun x ↦ f x } 1
    fun f ↦ (norm_integral_le_integral_norm _).trans <| (integral_mono
      (integrable_of_continuous_compact _ f.continuous).norm (integrable_const _)
      fun x ↦ ContinuousMap.norm_coe_le_norm f x).trans (by simp)

private lemma probToWeakDual_apply {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : ProbabilityMeasure Ω) (f : C(Ω, ℝ)) :
    probToWeakDual ν f = ∫ x, f x ∂(ν : Measure Ω) := by simp [probToWeakDual]

private lemma probToWeakDual_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] : Continuous (probToWeakDual (Ω := Ω)) :=
  WeakBilin.continuous_of_continuous_eval _ fun f ↦
    (ProbabilityMeasure.continuous_integral_of_compactSpace (X := Ω) f).congr
      fun ν ↦ (probToWeakDual_apply ν f).symm

private lemma probToWeakDual_injective {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] : Function.Injective (probToWeakDual (Ω := Ω)) :=
  fun _ _ h ↦ ProbabilityMeasure.eq_of_forall_integral_eq fun f ↦ by
    have hf := congrArg (fun φ : WeakDual ℝ C(Ω, ℝ) ↦ φ f.toContinuousMap) h
    rwa [probToWeakDual_apply, probToWeakDual_apply] at hf

private lemma ne_top_of_smul_add_smul_prob {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ≥0∞} {ρ₁ ρ₂ ρ₀ : Measure Ω} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₀]
    (hcomb : a • ρ₁ + b • ρ₂ = ρ₀) : a ≠ ⊤ := fun htop ↦ ENNReal.one_ne_top
  ((by rw [hcomb, measure_univ] : (a • ρ₁ + b • ρ₂) Set.univ = 1).symm.trans (by simp [htop]))

private lemma prob_map_eq_of_forall_integral_eq {Ω₁ Ω₂ : Type*} [MetricSpace Ω₁]
    [MeasurableSpace Ω₁] [BorelSpace Ω₁] [MetricSpace Ω₂] [MeasurableSpace Ω₂] [BorelSpace Ω₂]
    {π : Ω₁ → Ω₂} (hπ : Continuous π)
    (ρ : ProbabilityMeasure Ω₁) (η : ProbabilityMeasure Ω₂)
    (h : ∀ f : C(Ω₂, ℝ), ∫ x, f (π x) ∂(ρ : Measure Ω₁) = ∫ y, f y ∂(η : Measure Ω₂)) :
    (ρ : Measure Ω₁).map π = η :=
  congrArg (fun p : ProbabilityMeasure Ω₂ ↦ (p : Measure Ω₂))
    (ProbabilityMeasure.eq_of_forall_integral_eq (ν₁ := ⟨_, (Measure.isProbabilityMeasure_map_iff
      hπ.measurable.aemeasurable).mpr inferInstance⟩) (ν₂ := η) fun g ↦ by
      change ∫ y, g y ∂((ρ : Measure Ω₁).map π) = ∫ y, g y ∂(η : Measure Ω₂)
      rw [integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      exact h g.toContinuousMap)

private lemma isClosed_joinings_prob {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsClosed {ρ : ProbabilityMeasure (X × X) | IsJoining T T μ ν (ρ : Measure (X × X))} := by
  let P := ProbabilityMeasure (X × X)
  have hmap : ∀ {π : X × X → X} (hπ : Continuous π) (η : Measure X) [IsProbabilityMeasure η],
      IsClosed {ρ : P | (ρ : Measure (X × X)).map π = η} := fun {π} hπ η _ ↦ by
    rw [show {ρ : P | (ρ : Measure (X × X)).map π = η} = ⋂ f : C(X, ℝ),
        {ρ : P | ∫ z, f (π z) ∂(ρ : Measure (X × X)) = ∫ y, f y ∂η} by
      ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h f ↦ by rw [← h, integral_map hπ.measurable.aemeasurable
          f.continuous.aestronglyMeasurable],
        fun h ↦ prob_map_eq_of_forall_integral_eq hπ ρ ⟨η, inferInstance⟩ h⟩]
    exact isClosed_iInter fun f ↦ isClosed_eq
      (ProbabilityMeasure.continuous_integral_of_compactSpace (f.comp ⟨π, hπ⟩)) continuous_const
  have hinv : IsClosed {ρ : P | (ρ : Measure (X × X)).map (Prod.map T T) = ρ} := by
    rw [show {ρ : P | (ρ : Measure (X × X)).map (Prod.map T T) = ρ} = ⋂ f : C(X × X, ℝ),
        {ρ : P | ∫ z, f (Prod.map T T z) ∂(ρ : Measure (X × X)) =
          ∫ z, f z ∂(ρ : Measure (X × X))} by
      ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h f ↦ by
          conv_rhs => rw [← h]
          rw [integral_map (hT.prodMap hT).measurable.aemeasurable
            f.continuous.aestronglyMeasurable],
        fun h ↦ prob_map_eq_of_forall_integral_eq (hT.prodMap hT) ρ ρ h⟩]
    exact isClosed_iInter fun f ↦ isClosed_eq
      (ProbabilityMeasure.continuous_integral_of_compactSpace
        (f.comp ⟨Prod.map T T, hT.prodMap hT⟩))
      (ProbabilityMeasure.continuous_integral_of_compactSpace f)
  rw [show {ρ : P | IsJoining T T μ ν (ρ : Measure (X × X))} =
      {ρ : P | (ρ : Measure (X × X)).map Prod.fst = μ} ∩
        {ρ : P | (ρ : Measure (X × X)).map Prod.snd = ν} ∩
        {ρ : P | (ρ : Measure (X × X)).map (Prod.map T T) = ρ} by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isJoining_iff]
    exact ⟨fun h ↦ ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨ρ.prop, h1, h2, h3⟩⟩]
  exact ((hmap continuous_fst μ).inter (hmap continuous_snd ν)).inter hinv

/-- **Extreme-point attainment for $\bar{\rho}$**: on a compact metric space with continuous `T`,
for any `T`-invariant probability measures `μ` and `ν`, the infimum defining `joiningDist T μ ν` is
attained at an extreme point of `joinings T T μ ν`. -/
theorem exists_extremePoint_joinings_integral_dist_eq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν) :
    ∃ ρ ∈ (joinings T T μ ν).extremePoints ℝ≥0∞, ∫ z, dist z.1 z.2 ∂ρ = joiningDist T μ ν := by
  let S : Set (WeakDual ℝ C(X × X, ℝ)) :=
    probToWeakDual '' {ρ : ProbabilityMeasure (X × X) | IsJoining T T μ ν (ρ : Measure (X × X))}
  have hS_cp : IsCompact S := (isClosed_joinings_prob hT).isCompact.image probToWeakDual_continuous
  let dCont : C(X × X, ℝ) := ⟨fun z ↦ dist z.1 z.2, continuous_dist⟩
  let Φ : WeakDual ℝ C(X × X, ℝ) → ℝ := fun w ↦ w dCont
  have hΦ_cont : Continuous Φ := WeakDual.continuous_eval continuous_id dCont
  obtain ⟨w_min, hw_min_S, hw_min_isMin⟩ := hS_cp.exists_isMinOn ⟨probToWeakDual ⟨μ.prod ν,
    inferInstance⟩, ⟨⟨μ.prod ν, inferInstance⟩, hμ.isJoining_prod hν, rfl⟩⟩ hΦ_cont.continuousOn
  have hmin_eq : Φ w_min = joiningDist T μ ν := by
    refine le_antisymm (le_csInf ⟨_, μ.prod ν, hμ.prod_mem_joinings hν, rfl⟩ ?_) ?_
    · rintro _ ⟨ρ, hρ, rfl⟩; have hρJ := mem_joinings_iff.mp hρ
      let p : ProbabilityMeasure (X × X) := ⟨ρ, hρJ.isProbabilityMeasure⟩
      have hle : Φ w_min ≤ probToWeakDual p dCont := hw_min_isMin ⟨p, hρJ, rfl⟩
      rwa [probToWeakDual_apply] at hle
    · obtain ⟨ρ_min, hρ_min_J, rfl⟩ := hw_min_S
      simpa only [Φ, probToWeakDual_apply, dCont, ContinuousMap.coe_mk] using
        joiningDist_le_of_isJoining hρ_min_J
  let F : Set (WeakDual ℝ C(X × X, ℝ)) := {w ∈ S | Φ w = joiningDist T μ ν}
  have hSF_ext : IsExtreme ℝ S F := by
    refine ⟨fun _ hw ↦ hw.1, fun w₁ hw₁ w₂ hw₂ w hw ⟨a, b, ha, hb, hab, hw_eq⟩ ↦ ⟨hw₁, ?_⟩⟩
    have hcomb : a * Φ w₁ + b * Φ w₂ = joiningDist T μ ν := by
      have h1 := congrArg Φ hw_eq; change a * Φ w₁ + b * Φ w₂ = Φ w at h1; rwa [hw.2] at h1
    have h1 : a * joiningDist T μ ν ≤ a * Φ w₁ :=
      mul_le_mul_of_nonneg_left (hmin_eq ▸ hw_min_isMin hw₁) ha.le
    have h2 : b * joiningDist T μ ν ≤ b * Φ w₂ :=
      mul_le_mul_of_nonneg_left (hmin_eq ▸ hw_min_isMin hw₂) hb.le
    have h3 : a * joiningDist T μ ν + b * joiningDist T μ ν = joiningDist T μ ν := by
      rw [← add_mul, hab, one_mul]
    exact mul_left_cancel₀ ha.ne' (by linarith)
  obtain ⟨w₀, hw₀_F⟩ := (hS_cp.inter_right (isClosed_singleton.preimage
    hΦ_cont)).extremePoints_nonempty ⟨w_min, hw_min_S, hmin_eq⟩
  obtain ⟨ρ₀, hρ₀_J, hw₀_eq⟩ := hw₀_F.1.1
  refine ⟨(ρ₀ : Measure (X × X)), ⟨mem_joinings_iff.mpr hρ₀_J, ?_⟩, ?_⟩
  · rintro ρ₁ hρ₁ ρ₂ hρ₂ ⟨a, b, ha, hb, hab, hcomb⟩
    have hρ₁J := mem_joinings_iff.mp hρ₁; have hρ₂J := mem_joinings_iff.mp hρ₂
    have := hρ₁J.isProbabilityMeasure; have := hρ₂J.isProbabilityMeasure
    have ha_top := ne_top_of_smul_add_smul_prob hcomb
    have hb_top := ne_top_of_smul_add_smul_prob ((add_comm (a • ρ₁) (b • ρ₂)).symm.trans hcomb)
    let p₁ : ProbabilityMeasure (X × X) := ⟨ρ₁, hρ₁J.isProbabilityMeasure⟩
    let p₂ : ProbabilityMeasure (X × X) := ⟨ρ₂, hρ₂J.isProbabilityMeasure⟩
    have hseg : probToWeakDual ρ₀ ∈ openSegment ℝ (probToWeakDual p₁) (probToWeakDual p₂) := by
      refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha_top,
        ENNReal.toReal_pos hb.ne' hb_top, by rw [← ENNReal.toReal_add ha_top hb_top, hab,
          ENNReal.toReal_one], DFunLike.ext _ _ fun f ↦ ?_⟩
      change a.toReal * probToWeakDual p₁ f + b.toReal * probToWeakDual p₂ f = probToWeakDual ρ₀ f
      simp only [probToWeakDual_apply]
      have h := congrArg (fun m : Measure (X × X) ↦ ∫ z, f z ∂m) hcomb
      rwa [integral_add_measure ((integrable_of_continuous_compact ρ₁ f.continuous).smul_measure
          ha_top) ((integrable_of_continuous_compact ρ₂ f.continuous).smul_measure hb_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul] at h
    exact congrArg (fun p : ProbabilityMeasure (X × X) ↦ (p : Measure (X × X)))
      (probToWeakDual_injective (((hSF_ext.extremePoints_subset_extremePoints hw₀_F).2
        ⟨p₁, hρ₁J, rfl⟩ ⟨p₂, hρ₂J, rfl⟩ (hw₀_eq ▸ hseg)).trans hw₀_eq.symm))
  · have h : Φ w₀ = joiningDist T μ ν := hw₀_F.1.2
    rw [← hw₀_eq] at h; change probToWeakDual ρ₀ dCont = joiningDist T μ ν at h
    rwa [probToWeakDual_apply] at h

/-- Attainment of `joiningDist T μ ν` by an optimal joining in `joinings T T μ ν`. -/
theorem exists_isJoining_integral_dist_eq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν) :
    ∃ ρ ∈ joinings T T μ ν, ∫ z, dist z.1 z.2 ∂ρ = joiningDist T μ ν :=
  let ⟨ρ, hρ, hval⟩ := exists_extremePoint_joinings_integral_dist_eq hT hμ hν
  ⟨ρ, extremePoints_subset hρ, hval⟩

/-- **Ergodicity of extreme joinings**: if `(T, μ)` and `(T, ν)` are ergodic probability
measure-preserving systems, then every extreme point of `joinings T T μ ν` is ergodic for
`Prod.map T T`. -/
theorem ergodic_prodMap_of_mem_extremePoints_joinings
    {X : Type*} [MeasurableSpace X] {T : X → X} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Ergodic T μ) (hν : Ergodic T ν) {ρ : Measure (X × X)}
    (hρ : ρ ∈ (joinings T T μ ν).extremePoints ℝ≥0∞) : Ergodic (Prod.map T T) ρ := by
  have hTm := hμ.measurable; have hρJ := mem_joinings_iff.mp hρ.1
  refine Ergodic.of_mem_extremePoints ⟨⟨hρJ.measurePreserving_prodMap hTm hTm,
    hρJ.isProbabilityMeasure⟩, ?_⟩
  rintro σ₁ ⟨hσ₁_mp, hσ₁_prob⟩ σ₂ ⟨hσ₂_mp, hσ₂_prob⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have hseg : ∀ {π : X × X → X} (hπ : Measurable π) {η : Measure X},
      ρ.map π = η → η ∈ openSegment ℝ≥0∞ (σ₁.map π) (σ₂.map π) := fun {π} hπ {η} hη ↦
    ⟨a, b, ha, hb, hab, by rw [← Measure.map_smul, ← Measure.map_smul, ← Measure.map_add _ _ hπ,
      hcomb, hη] <;> exact hπ.aemeasurable⟩
  have hmp : ∀ {σ : Measure (X × X)} [IsProbabilityMeasure σ]
      (_hσ : MeasurePreserving (Prod.map T T) σ σ) {π : X × X → X} (hπ : Measurable π)
      (_hc : T ∘ π = π ∘ Prod.map T T),
      MeasurePreserving T (σ.map π) (σ.map π) ∧ IsProbabilityMeasure (σ.map π) :=
    fun {σ} _ hσ {π} hπ hc ↦ ⟨⟨hTm, by rw [Measure.map_map hTm hπ, hc,
      ← Measure.map_map hπ (hTm.prodMap hTm), hσ.map_eq]⟩,
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance⟩
  have hfst_seg := hseg measurable_fst hρJ.map_fst; have hsnd_seg := hseg measurable_snd hρJ.map_snd
  exact hρ.2 (mem_joinings_iff.mpr (isJoining_iff.mpr ⟨hσ₁_prob, hμ.mem_extremePoints.2
      (hmp hσ₁_mp measurable_fst rfl) (hmp hσ₂_mp measurable_fst rfl) hfst_seg,
      hν.mem_extremePoints.2 (hmp hσ₁_mp measurable_snd rfl) (hmp hσ₂_mp measurable_snd rfl)
        hsnd_seg, hσ₁_mp.map_eq⟩))
    (mem_joinings_iff.mpr (isJoining_iff.mpr ⟨hσ₂_prob, hμ.mem_extremePoints.2
      (hmp hσ₂_mp measurable_fst rfl) (hmp hσ₁_mp measurable_fst rfl) (by rwa [openSegment_symm]),
      hν.mem_extremePoints.2 (hmp hσ₂_mp measurable_snd rfl) (hmp hσ₁_mp measurable_snd rfl)
        (by rwa [openSegment_symm]), hσ₂_mp.map_eq⟩)) ⟨a, b, ha, hb, hab, hcomb⟩

end ExtremePoints

/-! ### Wasserstein-$1$ comparison, separation, weak* convergence, and triangle inequality -/

section MetricProperties

/-- Every joining is a coupling, so the Wasserstein-$1$ distance is bounded above by the joining
distance: `TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (joiningDist T μ ν)`. -/
theorem wassersteinEDist_one_le_ofReal_joiningDist
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν) :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (joiningDist T μ ν) := by
  have hW : ∀ ρ ∈ joinings T T μ ν,
      TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (∫ z, dist z.1 z.2 ∂ρ) := fun ρ hρ ↦ by
    have hρJ := mem_joinings_iff.mp hρ; have := hρJ.isProbabilityMeasure
    refine (TauCeti.wassersteinEDist_le ⟨hρJ.map_fst, hρJ.map_snd⟩ 1).trans_eq ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact ρ continuous_dist)
        (.of_forall fun _ ↦ dist_nonneg)]
    exact lintegral_congr fun z ↦ by simp [edist_dist]
  refine (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hW _ (hμ.prod_mem_joinings hν)))).symm.trans_le (ENNReal.ofReal_le_ofReal <| le_csInf
    ⟨_, μ.prod ν, hμ.prod_mem_joinings hν, rfl⟩ fun _ ⟨ρ, hρ, hr⟩ ↦ hr ▸
      ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ dist_nonneg) (hW ρ hρ))

/-- **Separation of invariant probability measures by $\bar{\rho}$**: on a compact metric space,
`joiningDist T μ ν = 0 ↔ μ = ν`. -/
theorem joiningDist_eq_zero_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν) :
    joiningDist T μ ν = 0 ↔ μ = ν :=
  ⟨fun h ↦ TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero μ ν <| le_antisymm
    (by simpa [h] using wassersteinEDist_one_le_ofReal_joiningDist hμ hν) bot_le,
    fun h ↦ h ▸ joiningDist_self hμ⟩

/-- Convergence in `joiningDist` implies weak* convergence in `ProbabilityMeasure X`. -/
theorem tendsto_probabilityMeasure_of_tendsto_joiningDist_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ_n : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ_n : ∀ n, MeasurePreserving T (μ_n n : Measure X) (μ_n n : Measure X))
    (hμ : MeasurePreserving T (μ : Measure X) (μ : Measure X))
    (htend : Tendsto (fun n ↦ joiningDist T (μ_n n : Measure X) (μ : Measure X)) atTop (𝓝 0)) :
    Tendsto μ_n atTop (𝓝 μ) := by
  refine (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto
    (LevyProkhorov.ofMeasure μ)).comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  let δ : ℝ := min (ε / 2) 1; have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hjd := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (joiningDist_nonneg _ _ _)] at hjd
  have hW : TauCeti.wassersteinEDist 1 (μ_n n : Measure X) (μ : Measure X) <
      ENNReal.ofReal δ * ENNReal.ofReal δ :=
    (wassersteinEDist_one_le_ofReal_joiningDist (hμ_n n) hμ).trans_lt <| by
      rw [← ENNReal.ofReal_mul hδ.le, ← pow_two]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ)).mpr hjd
  rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist le_rfl
      hW)).trans_eq (ENNReal.toReal_ofReal hδ.le)).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε))

private lemma prodMap_iterate_apply {X : Type*} (T : X → X) (j : ℕ) (p : X × X) :
    (Prod.map T T)^[j] p = (T^[j] p.1, T^[j] p.2) := by
  induction j generalizing p with | zero => rfl | succ j ih =>
    simp [Function.iterate_succ_apply', ih]

private lemma integral_dist_iterate_eq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) (lam : Measure (X × X))
    (hinv : lam.map (Prod.map T T) = lam) (j : ℕ) :
    ∫ w : X × X, dist (T^[j] w.1) (T^[j] w.2) ∂lam = ∫ w : X × X, dist w.1 w.2 ∂lam := by
  have hmp : MeasurePreserving (Prod.map T T) lam lam := ⟨hT.measurable.prodMap hT.measurable, hinv⟩
  rw [show (fun w : X × X ↦ dist (T^[j] w.1) (T^[j] w.2)) = fun w ↦ dist
      ((Prod.map T T)^[j] w).1 ((Prod.map T T)^[j] w).2 by funext w; simp [prodMap_iterate_apply],
    ← integral_map (hmp.measurable.iterate j).aemeasurable continuous_dist.aestronglyMeasurable,
    (hmp.iterate j).map_eq]

private lemma map_eq_of_tendsto_map_const {Ω₁ Ω₂ : Type*} [MetricSpace Ω₁] [CompactSpace Ω₁]
    [MeasurableSpace Ω₁] [BorelSpace Ω₁] [MetricSpace Ω₂] [MeasurableSpace Ω₂] [BorelSpace Ω₂]
    {π : Ω₁ → Ω₂} (hπ : Continuous π)
    {σ : ℕ → ProbabilityMeasure Ω₁} {lam : ProbabilityMeasure Ω₁} {ψ : ℕ → ℕ}
    (hlim : Tendsto (σ ∘ ψ) atTop (𝓝 lam)) (η : Measure Ω₂) [IsProbabilityMeasure η]
    (hconst : ∀ k, (σ (ψ k) : Measure Ω₁).map π = η) : (lam : Measure Ω₁).map π = η := by
  refine prob_map_eq_of_forall_integral_eq hπ lam ⟨η, inferInstance⟩ fun f ↦ ?_
  have hconst_int : ∀ k, ∫ w, f (π w) ∂(σ (ψ k) : Measure Ω₁) = ∫ y, f y ∂η := fun k ↦ by
    rw [← hconst k, integral_map hπ.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique ((ProbabilityMeasure.continuous_integral_of_compactSpace
    (f.comp ⟨π, hπ⟩)).tendsto lam |>.comp hlim)
    (tendsto_const_nhds.congr fun k ↦ (hconst_int k).symm)

private lemma integral_cesaro_eq {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (γ : ℕ → Measure Ω)
    (hγ : ∀ j, IsFiniteMeasure (γ j)) (N : ℕ) {g : Ω → ℝ} (hg : Continuous g) :
    ∫ w, g w ∂(((N + 1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (N + 1), γ j) =
      (N + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N + 1), ∫ w, g w ∂(γ j) := by
  rw [integral_smul_measure, integral_finsetSum_measure (fun j _ ↦ have := hγ j
    integrable_of_continuous_compact (γ j) hg), ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one, smul_eq_mul]

private lemma map_eq_self_of_tendsto_cesaro_orbit {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {F : Ω → Ω} (hF : Continuous F)
    {η : ℕ → Measure Ω} (hη_prob : ∀ j, IsProbabilityMeasure (η j))
    (hη_step : ∀ j, (η j).map F = η (j + 1)) {σ : ℕ → ProbabilityMeasure Ω}
    (hσ : ∀ N, (σ N : Measure Ω) = ((N + 1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (N + 1), η j)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {lam : ProbabilityMeasure Ω}
    (hlim : Tendsto (σ ∘ ψ) atTop (𝓝 lam)) : (lam : Measure Ω).map F = lam := by
  refine prob_map_eq_of_forall_integral_eq hF lam lam fun f ↦ ?_
  let fc : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  have hbound : ∀ N : ℕ, |∫ w, f (F w) ∂(σ N : Measure Ω) - ∫ w, f w ∂(σ N : Measure Ω)| ≤
      2 * ‖fc‖ / (N + 1 : ℝ) := fun N ↦ by
    have hη_fin : ∀ j, IsFiniteMeasure (η j) := fun j ↦ have := hη_prob j; inferInstance
    rw [hσ N, integral_cesaro_eq η hη_fin N (show Continuous (fun w ↦ f (F w)) from
        f.continuous.comp hF), integral_cesaro_eq η hη_fin N f.continuous,
      show ∑ j ∈ Finset.range (N + 1), ∫ w, f (F w) ∂(η j) =
        ∑ j ∈ Finset.range (N + 1), ∫ w, f w ∂(η (j + 1)) from Finset.sum_congr rfl fun j _ ↦ by
        rw [← hη_step j, integral_map hF.measurable.aemeasurable f.continuous.aestronglyMeasurable],
      ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ ∫ w, f w ∂(η j)) (N + 1),
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div]
    have hle : ∀ j, |∫ w, f w ∂(η j)| ≤ ‖fc‖ := fun j ↦ have := hη_prob j
      abs_integral_le_integral_abs.trans ((integral_mono (fc.integrable (η j)).abs
        (integrable_const _) fun w ↦ fc.norm_coe_le_norm w).trans (by simp))
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hle (N + 1), hle 0]))
      (by positivity)
  have hlim0 := tendsto_nhds_unique (((ProbabilityMeasure.continuous_integral_of_compactSpace
    (f.comp ⟨F, hF⟩)).tendsto lam |>.comp hlim).sub
    ((ProbabilityMeasure.continuous_integral_of_compactSpace f).tendsto lam |>.comp hlim))
    (tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp
        hψ).atTop_add tendsto_const_nhds)) (fun _ ↦ norm_nonneg _)
      fun k ↦ by simpa [Real.norm_eq_abs] using hbound (ψ k))
  change ∫ x, f (F x) ∂(lam : Measure Ω) - ∫ x, f x ∂(lam : Measure Ω) = 0 at hlim0; linarith

private lemma isProbabilityMeasure_cesaro {Ω : Type*} [MeasurableSpace Ω]
    (γ : ℕ → Measure Ω) (hγ : ∀ j, IsProbabilityMeasure (γ j)) (N : ℕ) :
    IsProbabilityMeasure (((N + 1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (N + 1), γ j) := ⟨by
  classical
  have hsum : ∀ s : Finset ℕ, (∑ j ∈ s, γ j) Set.univ = s.card := fun s ↦ by
    induction s using Finset.induction_on with | empty => simp | @insert j s hj ih =>
      rw [Finset.sum_insert hj, add_apply, (hγ j).measure_univ, ih, Finset.card_insert_of_notMem hj]
      push_cast; ring
  rw [smul_apply, smul_eq_mul, hsum, Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- **Triangle inequality for $\bar{\rho}$** on compact metric spaces for arbitrary (not
necessarily invertible) continuous maps `T`. -/
theorem joiningDist_triangle
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ₁ μ₂ μ₃ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    (hμ₁ : MeasurePreserving T μ₁ μ₁) (hμ₂ : MeasurePreserving T μ₂ μ₂)
    (hμ₃ : MeasurePreserving T μ₃ μ₃) :
    joiningDist T μ₁ μ₃ ≤ joiningDist T μ₁ μ₂ + joiningDist T μ₂ μ₃ := by
  obtain ⟨lam₁₂, hlam₁₂m, hval₁₂⟩ := exists_isJoining_integral_dist_eq hT hμ₁ hμ₂
  obtain ⟨lam₂₃, hlam₂₃m, hval₂₃⟩ := exists_isJoining_integral_dist_eq hT hμ₂ hμ₃
  have hlam₁₂ := mem_joinings_iff.mp hlam₁₂m; have hlam₂₃ := mem_joinings_iff.mp hlam₂₃m
  have := hlam₁₂.isProbabilityMeasure; have := hlam₂₃.isProbabilityMeasure
  obtain ⟨Γ, hΓ₁₂, hΓ₂₃⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right lam₁₂ lam₂₃
    (hlam₁₂.map_snd.trans hlam₂₃.map_fst.symm)
  have hΓ_prob : IsProbabilityMeasure Γ := ⟨by rw [← Measure.snd_univ, hΓ₂₃]; simp⟩
  let γ₀ : Measure (X × X) := Γ.map (Prod.map id Prod.snd)
  have hTm : Measurable (Prod.map T T) := hT.measurable.prodMap hT.measurable
  let γ : ℕ → Measure (X × X) := fun j ↦ γ₀.map ((Prod.map T T)^[j])
  have hγ_marg : ∀ (π : X × X → X) (hπ : Measurable π) (η : Measure X), γ₀.map π = η →
      (∀ j, π ∘ (Prod.map T T)^[j] = T^[j] ∘ π) → MeasurePreserving T η η →
      ∀ j, (γ j).map π = η := fun π hπ η h₀ hc hη j ↦ by
    rw [Measure.map_map hπ (hTm.iterate j), hc j,
      ← Measure.map_map (hT.measurable.iterate j) hπ, h₀, (hη.iterate j).map_eq]
  have hγ_fst := hγ_marg Prod.fst measurable_fst μ₁
    ((MeasureTheory.Measure.fst_map_prodMap_id_snd hΓ₁₂).trans hlam₁₂.map_fst)
    (fun j ↦ by ext p; simp) hμ₁
  have hγ_snd := hγ_marg Prod.snd measurable_snd μ₃
    ((MeasureTheory.Measure.snd_map_prodMap_id_snd hΓ₂₃).trans hlam₂₃.map_snd)
    (fun j ↦ by ext p; simp) hμ₃
  have hγ_prob : ∀ j, IsProbabilityMeasure (γ j) := fun j ↦
    ⟨by rw [← Measure.fst_univ, Measure.fst, hγ_fst j, measure_univ]⟩
  have hγ_dist : ∀ j, ∫ w, dist w.1 w.2 ∂(γ j) ≤ joiningDist T μ₁ μ₂ + joiningDist T μ₂ μ₃ := by
    intro j; have hcont : Continuous fun w : X × X ↦ dist (T^[j] w.1) (T^[j] w.2) := by fun_prop
    rw [show γ j = Γ.map (((Prod.map T T)^[j]) ∘ Prod.map id Prod.snd) from
        Measure.map_map (hTm.iterate j) (measurable_id.prodMap measurable_snd),
      integral_map ((hTm.iterate j).comp (measurable_id.prodMap measurable_snd)).aemeasurable
        continuous_dist.aestronglyMeasurable]
    simp only [Function.comp_apply, prodMap_iterate_apply, Prod.map_fst, Prod.map_snd, id_eq]
    have hint₁ := integrable_of_continuous_compact Γ (by fun_prop : Continuous fun p : X × X × X ↦
      dist (T^[j] p.1) (T^[j] p.2.1))
    have hint₂ := integrable_of_continuous_compact Γ (by fun_prop : Continuous fun p : X × X × X ↦
      dist (T^[j] p.2.1) (T^[j] p.2.2))
    have htri := (integral_mono (integrable_of_continuous_compact Γ (by fun_prop)) (hint₁.add hint₂)
      fun p ↦ dist_triangle _ _ _).trans_eq (integral_add hint₁ hint₂)
    have hL := (integral_map (measurable_id.prodMap measurable_fst).aemeasurable
      hcont.aestronglyMeasurable).symm.trans (by
      rw [hΓ₁₂, integral_dist_iterate_eq hT lam₁₂ hlam₁₂.map_prodMap j, hval₁₂])
    have hR := (integral_map measurable_snd.aemeasurable hcont.aestronglyMeasurable).symm.trans (by
      rw [show Γ.map Prod.snd = lam₂₃ from hΓ₂₃,
        integral_dist_iterate_eq hT lam₂₃ hlam₂₃.map_prodMap j, hval₂₃])
    simp only [Prod.map_fst, Prod.map_snd, id_eq] at hL; linarith
  let σ : ℕ → ProbabilityMeasure (X × X) := fun N ↦
    ⟨((N + 1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (N + 1), γ j, isProbabilityMeasure_cesaro γ hγ_prob N⟩
  obtain ⟨lam₁₃, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq σ
  have hσ_marg : ∀ (π : X × X → X) (hπm : Measurable π) (η : Measure X),
      (∀ j, (γ j).map π = η) → ∀ N, (σ N : Measure (X × X)).map π = η := fun π hπm η hγπ N ↦ by
    classical
    have hmap_sum : ∀ s : Finset ℕ, (∑ j ∈ s, γ j).map π = ∑ j ∈ s, (γ j).map π := fun s ↦ by
      induction s using Finset.induction_on with | empty => simp | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Measure.map_add _ _ hπm, ih]
    change (((N + 1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (N + 1), γ j).map π = η
    rw [Measure.map_smul _ hπm.aemeasurable, hmap_sum]; simp_rw [hγπ, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, Nat.cast_add, Nat.cast_one,
      ENNReal.inv_mul_cancel (by simp : (N : ℝ≥0∞) + 1 ≠ 0) (by simp), one_smul]
  refine (joiningDist_le_of_isJoining (isJoining_iff.mpr ⟨lam₁₃.prop,
    map_eq_of_tendsto_map_const continuous_fst hφ_lim μ₁ (fun k ↦ hσ_marg Prod.fst measurable_fst
      μ₁ hγ_fst (φ k)),
    map_eq_of_tendsto_map_const continuous_snd hφ_lim μ₃ (fun k ↦ hσ_marg Prod.snd measurable_snd
      μ₃ hγ_snd (φ k)),
    map_eq_self_of_tendsto_cesaro_orbit (hT.prodMap hT) hγ_prob (fun j ↦ by
      rw [Measure.map_map hTm (hTm.iterate j), ← Function.iterate_succ']) (fun _ ↦ rfl)
      hφ_mono.tendsto_atTop hφ_lim⟩)).trans <| le_of_tendsto
    ((ProbabilityMeasure.continuous_integral_of_compactSpace (⟨fun w : X × X ↦ dist w.1 w.2,
      continuous_dist⟩ : C(X × X, ℝ))).tendsto lam₁₃ |>.comp hφ_lim)
    (Eventually.of_forall fun k ↦ ?_)
  change ∫ w : X × X, dist w.1 w.2 ∂(((φ k + 1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (φ k + 1), γ j) ≤ _
  rw [integral_cesaro_eq γ (fun j ↦ have := hγ_prob j; inferInstance) (φ k) continuous_dist]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hγ_dist j) (by positivity)).trans_eq
    (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp)

end MetricProperties

/-! ### $\bar{\rho}$-closedness of ergodic invariant measures -/

section ErgodicClosedness

private lemma continuous_birkhoffAverage {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (g : X →ᵇ ℝ) (N : ℕ) : Continuous (fun x ↦ birkhoffAverage ℝ T g N x) := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]; fun_prop

private lemma abs_birkhoffAverage_le {X : Type*} [TopologicalSpace X] (T : X → X)
    (g : X →ᵇ ℝ) (N : ℕ) (x : X) : |birkhoffAverage ℝ T g N x| ≤ ‖g‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [birkhoffAverage]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun j _ ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (T^[j] x)))
      (by positivity)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul,
        inv_mul_cancel_left₀ hNpos.ne'])

private lemma abs_birkhoffAverage_sub_le {X : Type*} (T : X → X) (f₁ f₂ : X → ℝ)
    {N : ℕ} (hN : 0 < N) (x y : X) :
    |birkhoffAverage ℝ T f₁ N x - birkhoffAverage ℝ T f₂ N y| ≤
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, |f₁ (T^[j] x) - f₂ (T^[j] y)| := by
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hN_real.le), ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma integral_abs_sub_le_three {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {f₁ f₂ : Ω → ℝ} (hf₁ : Integrable f₁ ν) (hf₂ : Integrable f₂ ν)
    (c₁ c₂ : ℝ) :
    ∫ w, |f₂ w - c₂| ∂ν ≤ ∫ w, |f₂ w - f₁ w| ∂ν + ∫ w, |f₁ w - c₁| ∂ν + |c₁ - c₂| := by
  have h1 : Integrable (fun w ↦ |f₂ w - f₁ w|) ν := (hf₂.sub hf₁).abs
  have h2 : Integrable (fun w ↦ |f₁ w - c₁|) ν := (hf₁.sub (integrable_const _)).abs
  have h12 : Integrable (fun w ↦ |f₂ w - f₁ w| + |f₁ w - c₁|) ν := h1.add h2
  calc ∫ w, |f₂ w - c₂| ∂ν ≤ ∫ w, (|f₂ w - f₁ w| + |f₁ w - c₁| + |c₁ - c₂|) ∂ν :=
        integral_mono (hf₂.sub (integrable_const _)).abs (h12.add (integrable_const _)) fun w ↦ by
          have ha := abs_add_le ((f₂ w - f₁ w) + (f₁ w - c₁)) (c₁ - c₂)
          have hb := abs_add_le (f₂ w - f₁ w) (f₁ w - c₁)
          rw [show (f₂ w - f₁ w) + (f₁ w - c₁) + (c₁ - c₂) = f₂ w - c₂ by ring] at ha; linarith
    _ = ∫ w, |f₂ w - f₁ w| ∂ν + ∫ w, |f₁ w - c₁| ∂ν + |c₁ - c₂| := by
        rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const]; simp

private lemma tendsto_l1_birkhoffAverage_of_tendsto_joiningDist_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ_n : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsProbabilityMeasure (μ_n n)] [IsProbabilityMeasure μ]
    (hErg : ∀ n, Ergodic T (μ_n n)) (hμ : MeasurePreserving T μ μ)
    (htend : Tendsto (fun n ↦ joiningDist T (μ_n n) μ) atTop (𝓝 0)) (g : X →ᵇ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ y, |birkhoffAverage ℝ T g N y - ∫ z, g z ∂μ| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 5) (by positivity)
  let C : ℝ := 2 * ‖g‖ / δ
  have hpoint : ∀ u v : X, |g u - g v| ≤ ε / 5 + C * dist u v := fun u v ↦ by
    by_cases huv : dist u v < δ
    · exact ((Real.dist_eq _ _ ▸ huc huv).le).trans (le_add_of_nonneg_right (by positivity))
    · have hbd : ∀ x, |g x| ≤ ‖g‖ := fun x ↦ by simpa using g.norm_coe_le_norm x
      have h1 : |g u - g v| ≤ 2 * ‖g‖ := (abs_sub _ _).trans (by linarith [hbd u, hbd v])
      linarith [mul_le_mul_of_nonneg_left (le_of_not_gt huv) (by positivity : 0 ≤ C),
        show 2 * ‖g‖ = C * δ by dsimp only [C]; rw [div_mul_cancel₀ _ hδ_pos.ne']]
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend (ε / (5 * (C + 1))) (by positivity)
  have hC_jd : C * joiningDist T (μ_n n) μ < ε / 5 := by
    have hjd := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (joiningDist_nonneg _ _ _)] at hjd
    exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
      (joiningDist_nonneg _ _ _)).trans_lt ((mul_lt_mul_of_pos_left hjd (by positivity)).trans_eq
      (by field_simp [(by positivity : C + 1 ≠ 0)]))
  obtain ⟨lam, hlam_m, hlam_val⟩ :=
    exists_isJoining_integral_dist_eq hT (hErg n).toMeasurePreserving hμ
  have hlam := mem_joinings_iff.mp hlam_m; have := hlam.isProbabilityMeasure
  let c := ∫ z, g z ∂μ; let c₁ := ∫ z, g z ∂(μ_n n)
  have hg_lam_diff : |c₁ - c| < 2 * ε / 5 := by
    have h1 : Integrable (fun w : X × X ↦ g w.1) lam :=
      (g.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable lam
    have h2 : Integrable (fun w : X × X ↦ g w.2) lam :=
      (g.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable lam
    have hd := integrable_of_continuous_compact lam continuous_dist
    change |∫ z, g z ∂(μ_n n) - ∫ z, g z ∂μ| < _
    rw [← hlam.map_fst, integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
      ← hlam.map_snd, integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable,
      ← integral_sub h1 h2]
    refine abs_integral_le_integral_abs.trans_lt ((integral_mono (h1.sub h2).abs
      (show Integrable (fun w : X × X ↦ ε / 5 + C * dist w.1 w.2) lam from
        (integrable_const _).add (hd.const_mul C)) fun w ↦ hpoint w.1 w.2).trans_lt ?_)
    rw [integral_add (integrable_const _) (hd.const_mul C), integral_const, integral_const_mul,
      hlam_val]; simp; linarith
  have hErg_L1 : Tendsto (fun N : ℕ ↦ ∫ x, |birkhoffAverage ℝ T g N x - c₁| ∂(μ_n n))
      atTop (𝓝 0) := by
    have hint_le : |c₁| ≤ ‖g‖ := abs_integral_le_integral_abs.trans ((integral_mono
      (g.integrable _).abs (integrable_const _) fun z ↦ by simpa using g.norm_coe_le_norm z).trans
      (by simp))
    rw [← integral_zero (α := X) (G := ℝ) (μ := μ_n n)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖g‖) (fun N ↦
        ((continuous_birkhoffAverage hT g N).sub continuous_const).abs.aestronglyMeasurable)
      (integrable_const _) (fun N ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (birkhoffAverage ℝ T g N x) c₁, abs_birkhoffAverage_le T g N x]) ?_
    filter_upwards [ae_tendsto_occupationMeasure_map_of_ergodic (hErg n) isCompact_univ
      measurable_id (Eventually.of_forall fun _ ↦ Set.mem_univ _)] with x ⟨_, hx⟩
    have hconv := hx g; simp only [Measure.map_id, id_eq] at hconv
    simp_rw [show ∀ N, birkhoffAverage ℝ T g N x =
      ∫ z, g z ∂(occupationMeasure (fun t ↦ T^[t] x) N) from fun N ↦ by
        simpa using (integral_occupationMeasure_orbit_eq_birkhoffAverage T id x N
          g.continuous.stronglyMeasurable).symm]
    simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.mpr hconv).abs
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hErg_L1 (ε / 5) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := (le_max_right _ _).trans hN
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hErg_lt := hN₀ N ((le_max_left _ _).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hErg_lt
  let B := birkhoffAverage ℝ T g N
  have hb_cont : Continuous B := continuous_birkhoffAverage hT g N
  have hb_int1 : Integrable (fun w : X × X ↦ B w.1) lam :=
    integrable_of_continuous_compact lam (hb_cont.comp continuous_fst)
  have hb_int2 : Integrable (fun w : X × X ↦ B w.2) lam :=
    integrable_of_continuous_compact lam (hb_cont.comp continuous_snd)
  have hdist_int : ∀ j, Integrable (fun w : X × X ↦ dist (T^[j] w.1) (T^[j] w.2)) lam :=
    fun j ↦ integrable_of_continuous_compact lam (by fun_prop)
  have hsum_int := integrable_finsetSum (Finset.range N) fun j _ ↦ hdist_int j
  have hcouple : ∫ w : X × X, |B w.2 - B w.1| ∂lam < 2 * ε / 5 := by
    refine (integral_mono (hb_int2.sub hb_int1).abs (show Integrable (fun w : X × X ↦
      ε / 5 + C * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, dist (T^[j] w.1) (T^[j] w.2))) lam from
        (integrable_const _).add ((hsum_int.const_mul _).const_mul _)) fun w ↦ by
      rw [Pi.sub_apply, abs_sub_comm]
      have h1 := (abs_birkhoffAverage_sub_le T g g hN_pos w.1 w.2).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpoint _ _) (by positivity))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_real.ne', one_mul] at h1
      linarith).trans_lt ?_
    rw [integral_add (integrable_const _) ((hsum_int.const_mul _).const_mul _), integral_const,
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hdist_int j]
    simp [integral_dist_iterate_eq hT lam hlam.map_prodMap, hlam_val, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_real.ne']; linarith
  have htri := integral_abs_sub_le_three lam hb_int1 hb_int2 c₁ c
  rw [← integral_map measurable_snd.aemeasurable (by fun_prop :
      Continuous fun y ↦ |B y - c|).aestronglyMeasurable, hlam.map_snd,
    ← integral_map measurable_fst.aemeasurable (by fun_prop :
      Continuous fun y ↦ |B y - c₁|).aestronglyMeasurable, hlam.map_fst] at htri
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]; linarith

/-- **$\bar{\rho}$-closedness of ergodic measures**: if `(μ_n)` is a sequence of ergodic
`T`-invariant Borel probability measures on a compact metric space converging in `joiningDist` to a
`T`-invariant Borel probability measure `μ`, then `μ` is ergodic. -/
theorem ergodic_of_tendsto_joiningDist_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ_n : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsProbabilityMeasure (μ_n n)] [IsProbabilityMeasure μ]
    (hErg : ∀ n, Ergodic T (μ_n n)) (hμ : MeasurePreserving T μ μ)
    (htend : Tendsto (fun n ↦ joiningDist T (μ_n n) μ) atTop (𝓝 0)) : Ergodic T μ := by
  refine Ergodic.of_preimage_eq hμ fun E hE hpre ↦ ?_
  let φ : X → ℝ := E.indicator 1
  have hφ_int : Integrable φ μ := (integrable_const (1 : ℝ)).indicator hE
  have hφ1 : ∀ y : X, φ (T y) = φ y := fun y ↦ by
    have hm : T y ∈ E ↔ y ∈ E := by change y ∈ T ⁻¹' E ↔ _; rw [hpre]
    by_cases hy : y ∈ E <;> simp [φ, hy, mt hm.mp, hm.mpr]
  have hφ_inv : ∀ (j : ℕ) (y : X), φ (T^[j] y) = φ y := fun j y ↦ by
    induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', hφ1, ih]
  have hbirk_φ : ∀ {N : ℕ}, 1 ≤ N → ∀ y : X, birkhoffAverage ℝ T φ N y = φ y := fun {N} hN y ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hφ_inv, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hzero : ∫ y, |φ y - ∫ z, φ z ∂μ| ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [zero_add]
    obtain ⟨g, hg_sub, _⟩ :=
      hφ_int.exists_boundedContinuous_integral_sub_le (by positivity : 0 < ε / 3)
    have hg_diff : ∫ y, |φ y - g y| ∂μ ≤ ε / 3 := by simpa only [Real.norm_eq_abs] using hg_sub
    have hint_diff : |∫ z, φ z ∂μ - ∫ z, g z ∂μ| ≤ ε / 3 := by
      rw [← integral_sub hφ_int (g.integrable μ)]; exact abs_integral_le_integral_abs.trans hg_diff
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_l1_birkhoffAverage_of_tendsto_joiningDist_zero hT hErg hμ htend g)
      (ε / 3) (by positivity)
    let N := max N₀ 1; have hN_pos : 1 ≤ N := le_max_right _ _
    have hN_real : (0 : ℝ) < N := by positivity
    let B := birkhoffAverage ℝ T g N
    have hN_lt : ∫ y, |B y - ∫ z, g z ∂μ| ∂μ ≤ ε / 3 := by
      have h1 := hN₀ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
      exact h1.le
    have hb_int := integrable_of_continuous_compact μ (continuous_birkhoffAverage hT g N)
    have hterm_int : ∀ j, Integrable (fun y ↦ |g (T^[j] y) - φ (T^[j] y)|) μ := fun j ↦ by
      simp_rw [hφ_inv]
      exact ((integrable_of_continuous_compact μ (g.continuous.comp (hT.iterate j))).sub hφ_int).abs
    have hbirk_diff : ∫ y, |B y - φ y| ∂μ ≤ ε / 3 := by
      have hle := (integral_mono (hb_int.sub hφ_int).abs
        ((integrable_finsetSum _ fun j _ ↦ hterm_int j).const_mul _) fun y ↦ by
          simpa [hbirk_φ hN_pos y] using abs_birkhoffAverage_sub_le T g φ hN_pos y y).trans_eq
        (by rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hterm_int j])
      have hmap : ∀ j, ∫ y, |g (T^[j] y) - φ (T^[j] y)| ∂μ = ∫ y, |φ y - g y| ∂μ := fun j ↦ by
        have hsm : AEStronglyMeasurable (fun y ↦ |φ y - g y|) (μ.map (T^[j])) :=
          (continuous_abs.measurable.comp ((measurable_const.indicator hE).sub
            g.continuous.measurable)).aestronglyMeasurable
        conv_rhs => rw [← (hμ.iterate j).map_eq]
        rw [integral_map (hT.measurable.iterate j).aemeasurable hsm]
        exact integral_congr_ae (.of_forall fun y ↦ abs_sub_comm _ _)
      simp only [hmap, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN_real.ne', one_mul] at hle
      exact hle.trans hg_diff
    have htri := integral_abs_sub_le_three μ hb_int hφ_int (∫ z, g z ∂μ) (∫ z, φ z ∂μ)
    rw [abs_sub_comm (∫ z, g z ∂μ) (∫ z, φ z ∂μ),
      integral_congr_ae (.of_forall fun y ↦ abs_sub_comm (φ y) (B y))] at htri
    linarith
  let p : ℝ := μ.real E
  have hp_eq : ∫ z, φ z ∂μ = p := by simp [φ, integral_indicator hE, measureReal_def, p]
  have hp0 : 0 ≤ p := measureReal_nonneg; have hp1 : p ≤ 1 := by simp [p]
  have hsplit : ∫ y, |φ y - p| ∂μ = (1 - p) * p + p * (1 - p) := by
    have hint_sub : Integrable (fun y ↦ |φ y - p|) μ :=
      (show Integrable (fun y ↦ φ y - p) μ from hφ_int.sub (integrable_const p)).abs
    rw [← integral_add_compl hE hint_sub,
      setIntegral_congr_fun hE (show Set.EqOn (fun y ↦ |φ y - p|) (fun _ ↦ 1 - p) E from
        fun y hy ↦ by simp [φ, hy, abs_of_nonneg (sub_nonneg.mpr hp1)]),
      setIntegral_congr_fun hE.compl (show Set.EqOn (fun y ↦ |φ y - p|) (fun _ ↦ p) Eᶜ from
        fun y hy ↦ by have hy' : y ∉ E := hy; simp [φ, hy', abs_of_nonneg hp0]),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      show μ.real Eᶜ = 1 - p by rw [measureReal_compl hE]; simp [p]]
    ring
  rw [hp_eq, hsplit] at hzero; rw [eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (by linarith : 2 * p * (1 - p) = 0) with hp_z | h1p_z
  · exact Or.inl (ae_eq_empty.mpr ((measureReal_eq_zero_iff (measure_ne_top μ E)).mp (by linarith)))
  · exact Or.inr (ae_eq_univ.mpr ((measureReal_eq_zero_iff (measure_ne_top μ Eᶜ)).mp
      (by rw [measureReal_compl hE]; simp; linarith)))

end ErgodicClosedness

end MeasureTheory

/-! ### Generic points and the BCKO Besicovitch upper bound -/

namespace Dynamics

open MeasureTheory

section GenericPoints

/-- A point `x : X` is *generic* for a probability measure `μ : ProbabilityMeasure X` under `T` if
its empirical occupation probability measures `occupationProbMeasure (fun j ↦ T^[j] x)` converge
weakly to `μ`. -/
def IsGenericPoint {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (T : X → X) (x : X) (μ : ProbabilityMeasure X) : Prop :=
  Tendsto (occupationProbMeasure (fun j ↦ T^[j] x)) atTop (𝓝 μ)

/-- Definitional unfolding of `Dynamics.IsGenericPoint`. -/
lemma isGenericPoint_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) (μ : ProbabilityMeasure X) :
    IsGenericPoint T x μ = Tendsto (occupationProbMeasure (fun j ↦ T^[j] x)) atTop (𝓝 μ) := rfl

/-- Characterization of `Dynamics.IsGenericPoint`. -/
@[simp, grind =]
lemma isGenericPoint_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    IsGenericPoint T x μ ↔ Tendsto (occupationProbMeasure (fun j ↦ T^[j] x)) atTop (𝓝 μ) :=
  Iff.rfl

/-- For an ergodic Borel probability measure `μ` on a compact metric space, `μ`-almost every point
is generic for `μ`. -/
theorem ae_isGenericPoint_of_ergodic
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : ProbabilityMeasure X} (hErg : Ergodic T (μ : Measure X)) :
    ∀ᵐ x ∂(μ : Measure X), IsGenericPoint T x μ := by
  have hae := ae_tendsto_occupationMeasure_map_of_ergodic hErg isCompact_univ measurable_id
    (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  have hμ_eq : ((μ : Measure X).map id).toProbabilityMeasure = μ :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  filter_upwards [hae] with x ⟨hx, _⟩; simpa only [isGenericPoint_iff, hμ_eq, id_eq] using hx

private lemma exists_strictMono_tendsto_orbitBesicovitchDist
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] (T : X → X) (x y : X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ (φ k + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ k + 1),
        dist (T^[j] x) (T^[j] y)) atTop (𝓝 (orbitBesicovitchDist T x y)) := by
  let a : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range n, dist (T^[j] x) (T^[j] y)) / (n : ℝ)
  let L : ℝ := orbitBesicovitchDist T x y
  have hbdd : IsBoundedUnder (· ≤ ·) atTop a := isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X),
    fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [a, Metric.diam_nonneg]
      · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
        exact (Finset.sum_le_sum fun _ _ ↦ Metric.dist_le_diam_of_mem
          (Bornology.isBounded_univ.mpr inferInstance) ⟨⟩ ⟨⟩).trans_eq
          (by simp [Finset.sum_const, mul_comm])⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop a := isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
      n.cast_nonneg)
  have hL_eq : L = limsup a atTop := orbitBesicovitchDist_def T x y
  have hfreq : ∀ (k N : ℕ), ∃ n ≥ N, 1 ≤ n ∧ |a n - L| < 1 / ((k : ℝ) + 1) := fun k N ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨n, _, ⟨_, hnN⟩, hn1⟩ := ((frequently_lt_of_lt_limsup hcobdd
      (b := L - 1 / ((k : ℝ) + 1)) (by linarith)).and_eventually (((eventually_lt_of_limsup_lt
      (b := L + 1 / ((k : ℝ) + 1)) (by linarith) hbdd).and (eventually_ge_atTop N)).and
      (eventually_ge_atTop 1))).exists
    exact ⟨n, hnN, hn1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose nxt hnxt_ge hnxt_one hnxt_abs using hfreq
  let seq : ℕ → ℕ := fun k ↦ Nat.rec (nxt 0 1) (fun m prev ↦ nxt (m + 1) (prev + 1)) k
  have hseq_pos : ∀ k, 1 ≤ seq k := fun k ↦ by
    cases k with | zero => exact hnxt_one 0 1 | succ m => exact hnxt_one (m + 1) (seq m + 1)
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hnxt_ge (m + 1) (seq m + 1))
  refine ⟨fun k ↦ seq k - 1, fun i j hij ↦ by
      dsimp only; have := hseq_pos i; have := hseq_pos j; have := hseq_mono hij; omega, ?_⟩
  have hlim_seq : Tendsto (fun k ↦ a (seq k)) atTop (𝓝 L) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [Real.norm_eq_abs]; cases k with
          | zero => simpa [seq] using (hnxt_abs 0 1).le
          | succ m => simpa [seq] using (hnxt_abs (m + 1) (seq m + 1)).le))
  exact hlim_seq.congr fun k ↦ by rw [← Nat.sub_add_cancel (hseq_pos k)]; simp [a, div_eq_inv_mul]

private lemma exists_besicovitch_clusterPoint
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (x y : X) :
    ∃ (lam : ProbabilityMeasure (X × X)) (ψ : ℕ → ℕ), Tendsto ψ atTop atTop ∧
      Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ (T^[j] x, T^[j] y)) (ψ k)) atTop (𝓝 lam) ∧
      (lam : Measure (X × X)).map (Prod.map T T) = lam ∧
      ∫ w, dist w.1 w.2 ∂(lam : Measure (X × X)) ≤ orbitBesicovitchDist T x y := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_orbitBesicovitchDist T x y
  let ρ : ℕ → ProbabilityMeasure (X × X) :=
    fun N ↦ occupationProbMeasure (fun j ↦ (T^[j] x, T^[j] y)) N
  obtain ⟨lam, ι, hι_mono, hι_lim⟩ := CompactSpace.tendsto_subseq (ρ ∘ φ)
  have hψ_top := hφ_mono.tendsto_atTop.comp hι_mono.tendsto_atTop
  refine ⟨lam, φ ∘ ι, hψ_top, hι_lim, MeasureTheory.map_eq_self_of_tendsto_cesaro_orbit
    (hT.prodMap hT) (η := fun j ↦ Measure.dirac (T^[j] x, T^[j] y))
    (fun _ ↦ Measure.dirac.isProbabilityMeasure) (fun j ↦ by
      simp [Measure.map_dirac' (hT.measurable.prodMap hT.measurable), Function.iterate_succ_apply'])
    (fun N ↦ by simp [ρ, occupationProbMeasure_def, occupationMeasure_def]) hψ_top hι_lim,
    (tendsto_nhds_unique ((ProbabilityMeasure.continuous_integral_of_compactSpace
      (⟨fun w : X × X ↦ dist w.1 w.2, continuous_dist⟩ : C(X × X, ℝ))).tendsto lam |>.comp
      hι_lim) ((hφ_lim.comp hι_mono.tendsto_atTop).congr fun k ↦ by
        change _ = ∫ w : X × X, dist w.1 w.2 ∂(occupationMeasure _ (φ (ι k) + 1))
        rw [integral_occupationMeasure_real_of_stronglyMeasurable _ _
          continuous_dist.stronglyMeasurable]; norm_cast)).le⟩

private lemma map_eq_of_isGenericPoint_subseq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {x y z : X} {T : X → X} {π : X × X → X} (hπ : Continuous π) {γ : ProbabilityMeasure X}
    (hz : IsGenericPoint T z γ) (hπ_eq : ∀ j, π (T^[j] x, T^[j] y) = T^[j] z)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {lam : ProbabilityMeasure (X × X)}
    (hlim : Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ (T^[j] x, T^[j] y)) (ψ k))
      atTop (𝓝 lam)) : (lam : Measure (X × X)).map π = γ :=
  MeasureTheory.prob_map_eq_of_forall_integral_eq hπ lam γ fun f ↦ tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_integral_of_compactSpace (f.comp ⟨π, hπ⟩)).tendsto lam |>.comp
      hlim)
    (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (isGenericPoint_iff.mp hz)
      (BoundedContinuousFunction.mkOfCompact f)).comp hψ).congr fun k ↦ by
      change ∫ u, f u ∂(occupationMeasure (fun j ↦ T^[j] z) (ψ k + 1)) =
        ∫ w : X × X, (f ∘ π) w ∂(occupationMeasure (fun j ↦ (T^[j] x, T^[j] y)) (ψ k + 1))
      rw [integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable,
        integral_occupationMeasure_real_of_stronglyMeasurable _ _
          (f.continuous.comp hπ).stronglyMeasurable]; simp_rw [Function.comp_apply, hπ_eq])

/-- **One-sided generic-point Besicovitch upper bound**: if `x` is generic for `μ` under
continuous `T` on a compact metric space, then for *any* point `y : X` there exists a `T`-invariant
Borel probability measure `ν` with `joiningDist T (μ : Measure X) (ν : Measure X) ≤
orbitBesicovitchDist T x y`. -/
theorem exists_invariant_joiningDist_le_orbitBesicovitchDist_of_isGenericPoint
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {x : X} {μ : ProbabilityMeasure X}
    (hx : IsGenericPoint T x μ) (y : X) :
    ∃ ν : ProbabilityMeasure X, (ν : Measure X).map T = ν ∧
      joiningDist T (μ : Measure X) (ν : Measure X) ≤ orbitBesicovitchDist T x y := by
  obtain ⟨lam, ψ, hψ, hlim, hlam_inv, hlam_dist⟩ := exists_besicovitch_clusterPoint hT x y
  refine ⟨⟨(lam : Measure (X × X)).map Prod.snd,
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance⟩,
    ?_, (joiningDist_le_of_isJoining (isJoining_iff.mpr ⟨lam.prop,
      map_eq_of_isGenericPoint_subseq continuous_fst hx (fun _ ↦ rfl) hψ hlim, rfl,
      hlam_inv⟩)).trans hlam_dist⟩
  change ((lam : Measure (X × X)).map Prod.snd).map T = (lam : Measure (X × X)).map Prod.snd
  rw [Measure.map_map hT.measurable measurable_snd, show T ∘ Prod.snd = Prod.snd ∘ Prod.map T T
    from rfl, ← Measure.map_map measurable_snd (hT.measurable.prodMap hT.measurable), hlam_inv]

/-- **BCKO generic-point Besicovitch upper bound**: if `x` and `y` are generic points for `μ` and
`ν` respectively under continuous `T` on a compact metric space, then
`joiningDist T (μ : Measure X) (ν : Measure X) ≤ orbitBesicovitchDist T x y`. -/
theorem joiningDist_le_orbitBesicovitchDist_of_isGenericPoint
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {x y : X} {μ ν : ProbabilityMeasure X}
    (hx : IsGenericPoint T x μ) (hy : IsGenericPoint T y ν) :
    joiningDist T (μ : Measure X) (ν : Measure X) ≤ orbitBesicovitchDist T x y := by
  obtain ⟨lam, ψ, hψ, hlim, hlam_inv, hlam_dist⟩ := exists_besicovitch_clusterPoint hT x y
  exact (joiningDist_le_of_isJoining (isJoining_iff.mpr ⟨lam.prop,
    map_eq_of_isGenericPoint_subseq continuous_fst hx (fun _ ↦ rfl) hψ hlim,
    map_eq_of_isGenericPoint_subseq continuous_snd hy (fun _ ↦ rfl) hψ hlim,
    hlam_inv⟩)).trans hlam_dist

end GenericPoints

/-! ### Concrete `[Nontrivial]` witnesses on `Bool` -/

section Witnesses

private lemma bool_not_iterate_false (j : ℕ) : Bool.not^[j] false = decide (j % 2 = 1) := by
  induction j with | zero => simp | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj | hj <;> simp [Nat.add_mod, hj]

private lemma ae_coord_eq_of_map_dirac {ρ : Measure (Bool × Bool)} {π : Bool × Bool → Bool}
    (hπ : Measurable π) {b : Bool} (hmap : ρ.map π = Measure.dirac b) : ∀ᵐ z ∂ρ, π z = b := by
  have hm : (Measure.dirac b) {b}ᶜ = 0 := by simp
  rw [← hmap, Measure.map_apply hπ (measurableSet_singleton b).compl] at hm
  exact ae_iff.mpr (measure_mono_null (fun _ h ↦ h) hm)

/-- **Nontrivial Dirac witness on `Bool`**: under `boolDiscreteMetricSpace` and `id`, the
joining distance between `Measure.dirac false` and `Measure.dirac true` is `1`, while
self-distance is `0`. -/
theorem joiningDist_bool_dirac_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    joiningDist (id : Bool → Bool) (Measure.dirac false) (Measure.dirac true) = 1 ∧
      joiningDist (id : Bool → Bool) (Measure.dirac false) (Measure.dirac false) = 0 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  refine ⟨le_antisymm ?_ ?_, joiningDist_self (MeasurePreserving.id (Measure.dirac false))⟩
  · refine (joiningDist_le_of_isJoining ((MeasurePreserving.id (Measure.dirac false)).isJoining_prod
      (MeasurePreserving.id (Measure.dirac true)))).trans_eq ?_
    rw [Measure.dirac_prod_dirac, integral_dirac' _ _ (by fun_prop)]
    change (if false = true then (0 : ℝ) else 1) = 1; simp
  · refine le_csInf ⟨_, _, (MeasurePreserving.id (Measure.dirac false)).prod_mem_joinings
        (MeasurePreserving.id (Measure.dirac true)), rfl⟩ ?_
    rintro _ ⟨ρ, hρm, rfl⟩; have hρ := mem_joinings_iff.mp hρm; have := hρ.isProbabilityMeasure
    have hae : (fun z : Bool × Bool ↦ dist z.1 z.2) =ᵐ[ρ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_coord_eq_of_map_dirac measurable_fst hρ.map_fst,
        ae_coord_eq_of_map_dirac measurable_snd hρ.map_snd] with z hz1 hz2
      rw [hz1, hz2]; change (if false = true then (0 : ℝ) else 1) = 1; simp
    dsimp only; rw [integral_congr_ae hae, integral_const]; simp

/-- **Nontrivial generic-point and joining witness on `Bool`**: `false` is generic for the uniform
probability measure `μ` under `Bool.not`, and under `boolDiscreteMetricSpace` and `id`,
`joiningDist id (μ : Measure Bool) (Measure.dirac false) = 1 / 2`. -/
theorem isGenericPoint_bool_not_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ∃ μ : ProbabilityMeasure Bool,
      (μ : Measure Bool) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) ∧
      IsGenericPoint Bool.not false μ ∧
      joiningDist (id : Bool → Bool) (μ : Measure Bool) (Measure.dirac false) = 1 / 2 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let μ_meas : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have hμ_prob : IsProbabilityMeasure μ_meas := ⟨by
    simp only [μ_meas, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let μ : ProbabilityMeasure Bool := ⟨μ_meas, hμ_prob⟩
  have hgen : IsGenericPoint Bool.not false μ := by
    rw [isGenericPoint_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hint_μ : ∫ z, f z ∂μ_meas = (f false + f true) / 2 := by
      simp only [μ_meas, integral_smul_measure, integral_add_measure (f.integrable _)
        (f.integrable _), integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
      ring
    let g : ℕ → ℝ := fun j ↦ f (Bool.not^[j] false) - (f false + f true) / 2
    have hsum : ∀ M : ℕ, ∑ j ∈ Finset.range M, g j =
        if M % 2 = 0 then 0 else (f false - f true) / 2 := fun M ↦ by
      induction M with | zero => simp | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm | hm <;>
          · simp [g, bool_not_iterate_false, Nat.add_mod, hm]; ring
    refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds
          (x := (1 : ℝ))))).mul_const (|f false - f true| / 2))) (fun _ ↦ norm_nonneg _)
        fun N ↦ ?_))
    change ‖∫ z, f z ∂(occupationProbMeasure (fun j ↦ Bool.not^[j] false) N : Measure Bool) -
      ∫ z, f z ∂μ_meas‖ ≤ _
    rw [hint_μ, coe_occupationProbMeasure, integral_occupationMeasure_real_of_stronglyMeasurable _ _
      f.continuous.stronglyMeasurable, show ((↑(N + 1) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N + 1),
        f (Bool.not^[j] false)) - (f false + f true) / 2 =
        (N + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N + 1), g j by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul],
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), hsum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs <;> simp only [abs_zero, abs_div, abs_two, le_rfl]; positivity
  have hjd : joiningDist (id : Bool → Bool) (μ : Measure Bool) (Measure.dirac false) = 1 / 2 := by
    have hint_eq : ∀ ρ : Measure (Bool × Bool),
        IsJoining id id (μ : Measure Bool) (Measure.dirac false) ρ →
        ∫ z, dist z.1 z.2 ∂ρ = 1 / 2 := fun ρ hρ ↦ by
      rw [integral_congr_ae (show (fun z : Bool × Bool ↦ dist z.1 z.2) =ᵐ[ρ]
          fun z ↦ dist z.1 false from by
        filter_upwards [ae_coord_eq_of_map_dirac measurable_snd hρ.map_snd] with z hz2; rw [hz2])]
      have hcont : Continuous (fun x : Bool ↦ dist x false) := continuous_id.dist continuous_const
      change ∫ z : Bool × Bool, (fun x : Bool ↦ dist x false) z.1 ∂ρ = 1 / 2
      rw [← integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable, hρ.map_fst]
      have htf : dist true false = 1 := by change (if true = false then (0 : ℝ) else 1) = 1; simp
      simp only [μ, ProbabilityMeasure.coe_mk, μ_meas, integral_smul_measure,
        integral_add_measure (integrable_of_continuous_compact (Measure.dirac false) hcont)
          (integrable_of_continuous_compact (Measure.dirac true) hcont),
        integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, dist_self, htf]
      norm_num
    have hprod := (MeasurePreserving.id (μ : Measure Bool)).isJoining_prod
      (MeasurePreserving.id (Measure.dirac false))
    exact le_antisymm ((joiningDist_le_of_isJoining hprod).trans_eq (hint_eq _ hprod))
      (le_csInf ⟨_, _, mem_joinings_iff.mpr hprod, rfl⟩ fun _ ⟨ρ, hρm, hr⟩ ↦
        hr ▸ (hint_eq ρ (mem_joinings_iff.mp hρm)).ge)
  exact ⟨μ, rfl, hgen, hjd⟩

end Witnesses

end Dynamics

end
