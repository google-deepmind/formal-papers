module

public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.Dynamics.Torus.Automorphism
public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.WarpedSurface
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.ProductSpectrum
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Physical Measures, Ergodic Basins, and Hyperbolic Measures

This module develops the foundational theory of physical (SRB-type) invariant probability measures,
forward Birkhoff ergodic basins, empirical occupation weak* convergence, and pointwise Lyapunov
exponents / hyperbolic invariant measures on `C¹` Riemannian manifolds:

1. **Physical measures (`MeasureTheory.IsPhysicalMeasure`, `MeasureTheory.physicalMeasures`)**:
   an invariant Borel probability measure `μ` of a self-map `f : M → M` on a Riemannian manifold
   `(M, I)` whose forward Birkhoff ergodic basin `MeasureTheory.ergodicBasin f μ` has strictly
   positive Riemannian volume `TauCeti.riemannianVolume I M (ergodicBasin f μ) > 0`.
2. **Weak* occupation-measure bridge and automatic invariance**: on compact spaces, `x` lies in
   `ergodicBasin f μ` if and only if the empirical occupation probability measures
   `MeasureTheory.occupationProbMeasure (fun t ↦ f^[t] x) T` converge weakly to `μ`
   (`MeasureTheory.mem_ergodicBasin_iff_tendsto_occupationProbMeasure`). On compact metric
   spaces, any Borel probability measure whose ergodic basin is nonempty is automatically
   `f`-invariant (`MeasureTheory.measurePreserving_of_mem_ergodicBasin`), yielding the
   volume-positivity characterization `MeasureTheory.isPhysicalMeasure_iff_volume_ergodicBasin_pos`.
3. **Full-basin ergodic theorem, uniqueness, and finiteness**: for an ergodic Borel probability
   measure `μ` on a compact metric space, `μ`-almost every point belongs to `ergodicBasin f μ`
   (`MeasureTheory.ae_mem_ergodicBasin_of_ergodic`). When `f` is continuous and
   `TauCeti.riemannianVolume I M ≪ μ`, `μ` is the unique physical measure of `f`
   (`MeasureTheory.unique_isPhysicalMeasure_of_ergodic`, specialized to conservative ergodic maps
   in `MeasureTheory.unique_isPhysicalMeasure_of_ergodic_riemannianVolume`). If a finite family
   `μ : Fin l → Measure M` of physical measures has full-volume union of basins, then
   `physicalMeasures I f = Set.range μ`
   (`MeasureTheory.physicalMeasures_eq_range_of_full_riemannianVolume`).
4. **Pointwise Lyapunov exponents and hyperbolic measures**: `Dynamics.HasLyapunovExponentAt` and
   `Dynamics.IsHyperbolicMeasure`, uniqueness of pointwise Lyapunov exponents, and obstructions to
   hyperbolicity from positive-measure sets admitting zero-exponent directions
   (`Dynamics.not_isHyperbolicMeasure_of_hasZeroLyapunovExponent`).
5. **Concrete `[Nontrivial]` witnesses**:
   - Irrational circle rotation `(· + (Real.sqrt 2 : UnitAddCircle))` on `UnitAddCircle` admits
     `TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle` as its unique physical measure and is
     non-hyperbolic (`MeasureTheory.witness_irrationalRotation_physicalMeasure`).
   - The identity map on `UnitAddCircle` has no physical measures
     (`MeasureTheory.witness_id_unitAddCircle_physicalMeasures_empty`).
   - Arnold's cat map `Dynamics.arnoldCatMap` on `UnitAddTorus (Fin 2)` admits both the Dirac mass
     at `0` as a non-physical hyperbolic measure
     (`Dynamics.witness_arnoldCatMap_dirac_zero_isHyperbolicMeasure`) and the flat Riemannian
     volume as a physical hyperbolic measure
     (`Dynamics.witness_arnoldCatMap_volume_physical_and_hyperbolic`).

## Main declarations

- `MeasureTheory.IsPhysicalMeasure`, `MeasureTheory.isPhysicalMeasure_def`,
  `MeasureTheory.isPhysicalMeasure_iff`, `MeasureTheory.physicalMeasures`,
  `MeasureTheory.physicalMeasures_def`, `MeasureTheory.mem_physicalMeasures_iff`,
  `MeasureTheory.IsPhysicalMeasure.isProbabilityMeasure`,
  `MeasureTheory.IsPhysicalMeasure.measurePreserving`,
  `MeasureTheory.IsPhysicalMeasure.volume_ergodicBasin_pos`,
  `MeasureTheory.IsPhysicalMeasure.nonempty_ergodicBasin`.
- `MeasureTheory.mem_ergodicBasin_iff_tendsto_occupationProbMeasure`,
  `MeasureTheory.measurePreserving_of_tendsto_occupationProbMeasure`,
  `MeasureTheory.measurePreserving_of_mem_ergodicBasin`,
  `MeasureTheory.isPhysicalMeasure_iff_volume_ergodicBasin_pos`.
- `MeasureTheory.ae_mem_ergodicBasin_of_ergodic`,
  `MeasureTheory.measure_compl_ergodicBasin_eq_zero_of_ergodic`,
  `MeasureTheory.unique_isPhysicalMeasure_of_ergodic`,
  `MeasureTheory.unique_isPhysicalMeasure_of_ergodic_riemannianVolume`,
  `MeasureTheory.physicalMeasures_eq_range_of_full_riemannianVolume`,
  `MeasureTheory.finite_physicalMeasures_of_full_riemannianVolume`,
  `MeasureTheory.riemannianVolume_singleton`,
  `MeasureTheory.nullSingletonClass_riemannianVolume`,
  `MeasureTheory.physicalMeasures_id_eq_empty`.
- `Dynamics.HasLyapunovExponentAt`, `Dynamics.hasLyapunovExponentAt_def`,
  `Dynamics.hasLyapunovExponentAt_iff`, `Dynamics.HasLyapunovExponentAt.unique`,
  `Dynamics.HasLyapunovExponentAt.congr_norm`,
  `Dynamics.hasLyapunovExponentAt_zero_of_norm_eq`, `Dynamics.IsHyperbolicMeasure`,
  `Dynamics.isHyperbolicMeasure_def`, `Dynamics.isHyperbolicMeasure_iff`,
  `Dynamics.IsHyperbolicMeasure.isProbabilityMeasure`,
  `Dynamics.IsHyperbolicMeasure.measurePreserving`,
  `Dynamics.IsHyperbolicMeasure.ae_forall_exists_nonzero_lyapunov`,
  `Dynamics.not_isHyperbolicMeasure_of_hasZeroLyapunovExponent`,
  `Dynamics.not_isHyperbolicMeasure_of_forall_exists_zero_lyapunov`.
- `MeasureTheory.witness_irrationalRotation_physicalMeasure`,
  `MeasureTheory.witness_id_unitAddCircle_physicalMeasures_empty`, `Dynamics.arnoldCatMap`,
  `Dynamics.witness_arnoldCatMap_dirac_zero_isHyperbolicMeasure`,
  `Dynamics.witness_arnoldCatMap_volume_physical_and_hyperbolic`.

## References

* Hangyue Zhang, *Notes on any given number of non-hyperbolic physical measures of some
  partially hyperbolic diffeomorphism*, arXiv:2310.19363 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Topology

namespace MeasureTheory

/-! ### 1. Physical measures on Riemannian manifolds -/

section PhysicalMeasureDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A Borel measure `μ` on a Riemannian manifold `(M, I)` is a *physical measure* for `f : M → M`
if `μ` is an `f`-invariant probability measure whose forward Birkhoff ergodic basin
`ergodicBasin f μ` has strictly positive Riemannian volume. -/
def IsPhysicalMeasure (f : M → M) (μ : Measure M) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
    0 < TauCeti.riemannianVolume I M (ergodicBasin f μ)

/-- Definitional unfolding of `MeasureTheory.IsPhysicalMeasure`. -/
lemma isPhysicalMeasure_def (f : M → M) (μ : Measure M) :
    IsPhysicalMeasure I f μ =
      (IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        0 < TauCeti.riemannianVolume I M (ergodicBasin f μ)) := rfl

@[simp, grind =]
lemma isPhysicalMeasure_iff {f : M → M} {μ : Measure M} :
    IsPhysicalMeasure I f μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        0 < TauCeti.riemannianVolume I M (ergodicBasin f μ) := Iff.rfl

/-- The set of all physical measures of `f : M → M` on `(M, I)`. -/
def physicalMeasures (f : M → M) : Set (Measure M) :=
  {μ | IsPhysicalMeasure I f μ}

/-- Definitional unfolding of `MeasureTheory.physicalMeasures`. -/
lemma physicalMeasures_def (f : M → M) :
    physicalMeasures I f = {μ | IsPhysicalMeasure I f μ} := rfl

@[simp, grind =]
lemma mem_physicalMeasures_iff {f : M → M} {μ : Measure M} :
    μ ∈ physicalMeasures I f ↔ IsPhysicalMeasure I f μ := Iff.rfl

variable {I}

/-- Every physical measure is a probability measure. -/
theorem IsPhysicalMeasure.isProbabilityMeasure {f : M → M} {μ : Measure M}
    (h : IsPhysicalMeasure I f μ) : IsProbabilityMeasure μ := h.1

/-- Every physical measure is preserved by the dynamics. -/
theorem IsPhysicalMeasure.measurePreserving {f : M → M} {μ : Measure M}
    (h : IsPhysicalMeasure I f μ) : MeasurePreserving f μ μ := h.2.1

/-- The ergodic basin of a physical measure has strictly positive Riemannian volume. -/
theorem IsPhysicalMeasure.volume_ergodicBasin_pos {f : M → M} {μ : Measure M}
    (h : IsPhysicalMeasure I f μ) :
    0 < TauCeti.riemannianVolume I M (ergodicBasin f μ) := h.2.2

/-- The ergodic basin of a physical measure is nonempty. -/
theorem IsPhysicalMeasure.nonempty_ergodicBasin {f : M → M} {μ : Measure M}
    (h : IsPhysicalMeasure I f μ) : (ergodicBasin f μ).Nonempty :=
  nonempty_of_measure_ne_zero h.volume_ergodicBasin_pos.ne'

end PhysicalMeasureDefs

/-! ### 2. Weak* occupation-measure bridge and automatic invariance -/

section OccupationBridge

/-- On a compact space, a point `x` belongs to `ergodicBasin f (μ : Measure M)` if and only if
the empirical occupation probability measures `occupationProbMeasure (fun t ↦ f^[t] x) T`
converge weakly to `μ`. -/
theorem mem_ergodicBasin_iff_tendsto_occupationProbMeasure
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {f : M → M} {μ : ProbabilityMeasure M} {x : M} :
    x ∈ ergodicBasin f (μ : Measure M) ↔
      Tendsto (fun T : ℕ ↦ occupationProbMeasure (fun t ↦ f^[t] x) T) atTop (𝓝 μ) := by
  rw [mem_ergodicBasin_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  have hint (ψ : M →ᵇ ℝ) (T : ℕ) :
      ∫ z, ψ z ∂(occupationProbMeasure (fun t ↦ f^[t] x) T : Measure M) =
        birkhoffAverage ℝ f ψ.toContinuousMap (T + 1) x := by
    rw [coe_occupationProbMeasure]
    exact integral_occupationMeasure_orbit_eq_birkhoffAverage f id x (T + 1)
      ψ.continuous.stronglyMeasurable
  refine ⟨fun hx ψ ↦ ?_, fun hlim φ ↦ ?_⟩
  · simp_rw [hint ψ]
    exact (tendsto_add_atTop_iff_nat 1).mpr (hx ψ.toContinuousMap)
  · let ψ : M →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ
    have h1 := hlim ψ
    simp_rw [hint ψ] at h1
    exact (tendsto_add_atTop_iff_nat 1).mp h1

/-- If the empirical occupation probability measures along the forward orbit of `x` under a
continuous map `f` on a metric space converge weakly to `μ : ProbabilityMeasure M`, then
`(μ : Measure M)` is `f`-invariant. -/
theorem measurePreserving_of_tendsto_occupationProbMeasure
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : M → M} (hf : Continuous f) {μ : ProbabilityMeasure M} {x : M}
    (hlim : Tendsto (fun T : ℕ ↦ occupationProbMeasure (fun t ↦ f^[t] x) T) atTop (𝓝 μ)) :
    MeasurePreserving f (μ : Measure M) (μ : Measure M) := by
  have hmap_prob : IsProbabilityMeasure ((μ : Measure M).map f) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hf.measurable, congrArg Subtype.val
    (ProbabilityMeasure.eq_of_forall_integral_eq
      (ν₁ := ⟨(μ : Measure M).map f, hmap_prob⟩) (ν₂ := μ) fun g ↦ ?_)⟩
  change ∫ z, g z ∂((μ : Measure M).map f) = ∫ z, g z ∂(μ : Measure M)
  rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
  let gf : M →ᵇ ℝ := g.compContinuous ⟨f, hf⟩
  have hgf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim gf
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
  have hdiff : Tendsto (fun T : ℕ ↦
      (∫ z, gf z ∂(occupationProbMeasure (fun t ↦ f^[t] x) T : Measure M)) -
        ∫ z, g z ∂(occupationProbMeasure (fun t ↦ f^[t] x) T : Measure M)) atTop (𝓝 0) := by
    have hbound : ∀ T : ℕ,
        ‖(∫ z, gf z ∂(occupationProbMeasure (fun t ↦ f^[t] x) T : Measure M)) -
          ∫ z, g z ∂(occupationProbMeasure (fun t ↦ f^[t] x) T : Measure M)‖ ≤
          ((T + 1 : ℕ) : ℝ)⁻¹ * (‖g‖ + ‖g‖) := fun T ↦ by
      have hgf_eq :
          ∫ z, gf z ∂occupationMeasure (fun t ↦ f^[t] x) (T + 1) =
            birkhoffAverage ℝ f (gf ∘ id) (T + 1) x :=
        integral_occupationMeasure_orbit_eq_birkhoffAverage f id x (T + 1)
          gf.continuous.stronglyMeasurable
      have hg_eq :
          ∫ z, g z ∂occupationMeasure (fun t ↦ f^[t] x) (T + 1) =
            birkhoffAverage ℝ f (g ∘ id) (T + 1) x :=
        integral_occupationMeasure_orbit_eq_birkhoffAverage f id x (T + 1)
          g.continuous.stronglyMeasurable
      rw [coe_occupationProbMeasure, hgf_eq, hg_eq]
      simp only [birkhoffAverage, birkhoffSum, Function.comp_apply, id_eq, smul_eq_mul,
        ← mul_sub, gf, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      have hsub :
          (∑ t ∈ Finset.range (T + 1), g (f (f^[t] x))) -
            ∑ t ∈ Finset.range (T + 1), g (f^[t] x) =
            g (f^[T + 1] x) - g x := by
        have h := Finset.sum_range_sub' (fun t ↦ g (f^[t] x)) (T + 1)
        rw [Finset.sum_sub_distrib] at h
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
        rw [Function.iterate_succ_apply']
        linarith
      rw [hsub, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |g (f^[T + 1] x) - g x| ≤ |g (f^[T + 1] x)| + |g x| := abs_sub _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
    have htend0 :
        Tendsto (fun T : ℕ ↦ ((T + 1 : ℕ) : ℝ)⁻¹ * (‖g‖ + ‖g‖)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun T : ℕ ↦ (‖g‖ + ‖g‖) / ((T + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [div_eq_inv_mul] using hdiv
    exact squeeze_zero_norm hbound htend0
  have hzero := tendsto_nhds_unique (hgf.sub hg) hdiff
  exact sub_eq_zero.mp hzero

/-- If a Borel probability measure `μ` on a compact metric space has a nonempty ergodic basin
under a continuous map `f`, then `μ` is `f`-invariant. -/
theorem measurePreserving_of_mem_ergodicBasin
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : M → M} (hf : Continuous f) {μ : Measure M} [IsProbabilityMeasure μ] {x : M}
    (hx : x ∈ ergodicBasin f μ) :
    MeasurePreserving f μ μ :=
  measurePreserving_of_tendsto_occupationProbMeasure hf (μ := μ.toProbabilityMeasure)
    (mem_ergodicBasin_iff_tendsto_occupationProbMeasure.mp hx)

/-- On a compact metric Riemannian manifold `(M, I)`, a Borel probability measure
`μ : ProbabilityMeasure M` is a physical measure for a continuous map `f : M → M` if and only if
its ergodic basin has strictly positive Riemannian volume. -/
theorem isPhysicalMeasure_iff_volume_ergodicBasin_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    {f : M → M} (hf : Continuous f) (μ : ProbabilityMeasure M) :
    IsPhysicalMeasure I f (μ : Measure M) ↔
      0 < TauCeti.riemannianVolume I M (ergodicBasin f (μ : Measure M)) := by
  refine ⟨fun h ↦ h.volume_ergodicBasin_pos, fun hpos ↦ ?_⟩
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact ⟨inferInstance, measurePreserving_of_mem_ergodicBasin hf hx, hpos⟩

end OccupationBridge

/-! ### 3. Full-basin ergodic theorem, uniqueness, and finite basin decompositions -/

section ErgodicPhysicalMeasures

/-- **Full-basin ergodic theorem on compact metric spaces.** If `f` is ergodic for a Borel
probability measure `μ` on a compact metric space `M`, then `μ`-almost every point of `M`
belongs to `ergodicBasin f μ`. -/
theorem ae_mem_ergodicBasin_of_ergodic
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : M → M} {μ : Measure M} [IsProbabilityMeasure μ] (herg : Ergodic f μ) :
    ∀ᵐ x ∂μ, x ∈ ergodicBasin f μ := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(M, ℝ)
  have hint : ∀ φ : C(M, ℝ), Integrable φ μ := fun φ ↦
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD_ae : ∀ᵐ x ∂μ, ∀ ψ ∈ D,
      Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f ψ N x) atTop (𝓝 (∫ y, ψ y ∂μ)) :=
    (ae_ball_iff hD_count).mpr fun ψ _ ↦ herg.ae_tendsto_birkhoffAverage_integral (hint ψ)
  filter_upwards [hD_ae] with x hxD φ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ, hψ_dist, hψD⟩ := Metric.dense_iff.mp hD_dense φ (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hψ_dist
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hxD ψ hψD) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hN)
  have hpt (z : M) : |φ z - ψ z| ≤ ε / 3 := by
    have hle := ContinuousMap.norm_coe_le_norm (φ - ψ) z
    rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] at hle
    exact hle.trans (by rw [← dist_eq_norm]; exact hψ_dist.le)
  have havg : |birkhoffAverage ℝ f φ N x - birkhoffAverage ℝ f ψ N x| ≤ ε / 3 := by
    rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, abs_inv, abs_of_pos hNpos]
    have hs : |birkhoffSum f φ N x - birkhoffSum f ψ N x| ≤ (N : ℝ) * (ε / 3) := by
      rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ hpt (f^[k] x)).trans (by simp)
    calc (N : ℝ)⁻¹ * |birkhoffSum f φ N x - birkhoffSum f ψ N x|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 3)) := by gcongr
      _ = ε / 3 := by field_simp [hNpos.ne']
  have hint_diff : |∫ y, φ y ∂μ - ∫ y, ψ y ∂μ| ≤ ε / 3 := by
    rw [← integral_sub (hint φ) (hint ψ)]
    exact abs_integral_le_integral_abs.trans <|
      (integral_mono (hint φ |>.sub (hint ψ)).abs (integrable_const _) hpt).trans (by simp)
  have hmid := hN₀ N ((le_max_left N₀ 1).trans hN)
  rw [Real.dist_eq] at hmid ⊢
  have h1 := abs_sub_le (birkhoffAverage ℝ f φ N x) (birkhoffAverage ℝ f ψ N x) (∫ y, φ y ∂μ)
  have h2 := abs_sub_le (birkhoffAverage ℝ f ψ N x) (∫ y, ψ y ∂μ) (∫ y, φ y ∂μ)
  rw [abs_sub_comm (∫ y, ψ y ∂μ) (∫ y, φ y ∂μ)] at h2
  linarith

/-- The complement of the ergodic basin of an ergodic Borel probability measure on a compact
metric space is null. -/
theorem measure_compl_ergodicBasin_eq_zero_of_ergodic
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : M → M} {μ : Measure M} [IsProbabilityMeasure μ] (herg : Ergodic f μ) :
    μ (ergodicBasin f μ)ᶜ = 0 :=
  ae_iff.mp (ae_mem_ergodicBasin_of_ergodic herg)

/-- **Uniqueness of physical measures for absolutely continuous ergodic systems.** If `f` is
continuous and ergodic for a Borel probability measure `μ` on a nonempty compact Riemannian
manifold `(M, I)` with `TauCeti.riemannianVolume I M ≪ μ`, then `μ` is the unique physical
measure of `f` and its ergodic basin has full Riemannian volume. -/
theorem unique_isPhysicalMeasure_of_ergodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    {f : M → M} {μ : Measure M} [IsProbabilityMeasure μ]
    (hf : Continuous f) (herg : Ergodic f μ)
    (hac : TauCeti.riemannianVolume I M ≪ μ) :
    (∃! ν, IsPhysicalMeasure I f ν) ∧ physicalMeasures I f = {μ} ∧
      TauCeti.riemannianVolume I M (ergodicBasin f μ)ᶜ = 0 := by
  have hμ_compl : μ (ergodicBasin f μ)ᶜ = 0 :=
    measure_compl_ergodicBasin_eq_zero_of_ergodic herg
  have hvol_compl : TauCeti.riemannianVolume I M (ergodicBasin f μ)ᶜ = 0 :=
    hac hμ_compl
  have huniv_pos : 0 < TauCeti.riemannianVolume I M Set.univ :=
    isOpen_univ.measure_pos (TauCeti.riemannianVolume I M) Set.univ_nonempty
  have hbasin_meas : MeasurableSet (ergodicBasin f μ) :=
    measurableSet_ergodicBasin hf μ
  have hvol_pos : 0 < TauCeti.riemannianVolume I M (ergodicBasin f μ) := by
    have hadd := measure_add_measure_compl hbasin_meas (μ := TauCeti.riemannianVolume I M)
    rw [hvol_compl, add_zero] at hadd
    rwa [hadd]
  have hμ_phys : IsPhysicalMeasure I f μ :=
    ⟨inferInstance, herg.toMeasurePreserving, hvol_pos⟩
  have huniq : ∀ ν : Measure M, IsPhysicalMeasure I f ν → ν = μ := by
    intro ν hν
    have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have hnot_sub : ¬ (ergodicBasin f ν ⊆ (ergodicBasin f μ)ᶜ) := fun hsub ↦
      hν.volume_ergodicBasin_pos.ne' (measure_mono_null hsub hvol_compl)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨x, hxν, hxμ⟩ := hnot_sub
    exact eq_of_mem_ergodicBasin hxν (by simpa using hxμ)
  refine ⟨⟨μ, hμ_phys, huniq⟩, ?_, hvol_compl⟩
  ext ν
  simp only [mem_physicalMeasures_iff, Set.mem_singleton_iff]
  exact ⟨huniq ν, fun h ↦ h ▸ hμ_phys⟩

/-- **Unique physical measure for conservative ergodic maps.** When the normalized Riemannian
volume `TauCeti.riemannianVolume I M` is a probability measure and `f` is continuous and ergodic
for it, `TauCeti.riemannianVolume I M` is the unique physical measure of `f`. -/
theorem unique_isPhysicalMeasure_of_ergodic_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    {f : M → M} (hf : Continuous f)
    [IsProbabilityMeasure (TauCeti.riemannianVolume I M)]
    (herg : Ergodic f (TauCeti.riemannianVolume I M)) :
    (∃! ν, IsPhysicalMeasure I f ν) ∧
      physicalMeasures I f = {TauCeti.riemannianVolume I M} ∧
      TauCeti.riemannianVolume I M
        (ergodicBasin f (TauCeti.riemannianVolume I M))ᶜ = 0 :=
  unique_isPhysicalMeasure_of_ergodic I hf herg Measure.AbsolutelyContinuous.rfl

/-- **Finite physical-measure exhaustion.** If a finite family `μ : Fin l → Measure M` of
physical measures for `f` on `(M, I)` has ergodic basins whose union has full Riemannian volume,
then `physicalMeasures I f = Set.range μ`. -/
theorem physicalMeasures_eq_range_of_full_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    {l : ℕ} (f : M → M) (μ : Fin l → Measure M)
    (hphys : ∀ i, IsPhysicalMeasure I f (μ i))
    (hfull : TauCeti.riemannianVolume I M (⋃ i, ergodicBasin f (μ i))ᶜ = 0) :
    physicalMeasures I f = Set.range μ := by
  ext ν
  simp only [mem_physicalMeasures_iff, Set.mem_range]
  refine ⟨fun hν ↦ ?_, ?_⟩
  · have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have hnot_sub : ¬ (ergodicBasin f ν ⊆ (⋃ i, ergodicBasin f (μ i))ᶜ) := fun hsub ↦
      hν.volume_ergodicBasin_pos.ne' (measure_mono_null hsub hfull)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨x, hxν, hxU⟩ := hnot_sub
    rw [Set.mem_compl_iff, not_not, Set.mem_iUnion] at hxU
    obtain ⟨i, hxi⟩ := hxU
    have _ : IsProbabilityMeasure (μ i) := (hphys i).isProbabilityMeasure
    exact ⟨i, (eq_of_mem_ergodicBasin hxν hxi).symm⟩
  · rintro ⟨i, rfl⟩
    exact hphys i

/-- If a finite family of physical measures covers full Riemannian volume via its basins, then
`physicalMeasures I f` is finite. -/
theorem finite_physicalMeasures_of_full_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    {l : ℕ} (f : M → M) (μ : Fin l → Measure M)
    (hphys : ∀ i, IsPhysicalMeasure I f (μ i))
    (hfull : TauCeti.riemannianVolume I M (⋃ i, ergodicBasin f (μ i))ᶜ = 0) :
    (physicalMeasures I f).Finite := by
  rw [physicalMeasures_eq_range_of_full_riemannianVolume I f μ hphys hfull]
  exact Set.finite_range μ

/-- On any Riemannian manifold `(M, I)` modelled on a nontrivial finite-dimensional normed space
`E`, every singleton `{x}` has Riemannian volume zero. -/
theorem riemannianVolume_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) :
    TauCeti.riemannianVolume I M {x} = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  rw [TauCeti.riemannianVolume_eq_zero_iff_image_of_subset
    (Set.singleton_subset_iff.mpr (mem_extChartAt_source x)) (Module.finBasis ℝ E).addHaar,
    Set.image_singleton, measure_singleton]

/-- On any Riemannian manifold `(M, I)` modelled on a nontrivial finite-dimensional normed space
`E`, the Riemannian volume measure has null singletons. -/
theorem nullSingletonClass_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    NullSingletonClass (TauCeti.riemannianVolume I M) :=
  ⟨riemannianVolume_singleton I⟩

/-- On any positive-dimensional compact metric Riemannian manifold `(M, I)` (`[Nontrivial E]`),
the identity map `id : M → M` admits no physical measures. -/
theorem physicalMeasures_id_eq_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] :
    physicalMeasures I (id : M → M) = ∅ := by
  ext μ
  simp only [mem_physicalMeasures_iff, Set.mem_empty_iff_false, iff_false]
  intro hμ
  have _ : NullSingletonClass (TauCeti.riemannianVolume I M) :=
    nullSingletonClass_riemannianVolume I
  have hsub : (ergodicBasin (id : M → M) μ).Subsingleton := by
    intro x hx y hy
    let φ : C(M, ℝ) := ⟨fun z ↦ dist z x, continuous_id.dist continuous_const⟩
    have havg (z : M) :
        Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (id : M → M) φ N z) atTop (𝓝 (φ z)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp [birkhoffAverage, birkhoffSum, ← mul_assoc, inv_mul_cancel₀ hNpos.ne']
    have hzx : φ x = ∫ z, φ z ∂μ := tendsto_nhds_unique (havg x) (hx φ)
    have hzy : φ y = ∫ z, φ z ∂μ := tendsto_nhds_unique (havg y) (hy φ)
    have hdist : dist y x = 0 := by simpa [φ] using hzy.trans hzx.symm
    exact (dist_eq_zero.mp hdist).symm
  exact hμ.volume_ergodicBasin_pos.ne' (hsub.measure_zero (TauCeti.riemannianVolume I M))

end ErgodicPhysicalMeasures

end MeasureTheory

/-! ### 4. Pointwise Lyapunov exponents and hyperbolic invariant measures -/

namespace Dynamics

section LyapunovAndHyperbolic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise forward Lyapunov exponent `chi` of `f : M → M` at `(x, v) ∈ TM`:
`(1 / n) * log ‖df^n_x(v)‖ → chi` as `n → ∞`. -/
def HasLyapunovExponentAt (f : M → M) (x : M) (v : TangentSpace I x) (chi : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖mfderiv I I (f^[n]) x v‖) atTop (𝓝 chi)

/-- Definitional unfolding of `Dynamics.HasLyapunovExponentAt`. -/
lemma hasLyapunovExponentAt_def (f : M → M) (x : M) (v : TangentSpace I x) (chi : ℝ) :
    HasLyapunovExponentAt I f x v chi =
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖mfderiv I I (f^[n]) x v‖) atTop (𝓝 chi) :=
  rfl

@[simp, grind =]
lemma hasLyapunovExponentAt_iff {f : M → M} {x : M} {v : TangentSpace I x} {chi : ℝ} :
    HasLyapunovExponentAt I f x v chi ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖mfderiv I I (f^[n]) x v‖) atTop (𝓝 chi) :=
  Iff.rfl

variable {I}

/-- Uniqueness of the pointwise Lyapunov exponent at `(x, v)`. -/
theorem HasLyapunovExponentAt.unique {f : M → M} {x : M} {v : TangentSpace I x}
    {chi₁ chi₂ : ℝ} (h₁ : HasLyapunovExponentAt I f x v chi₁)
    (h₂ : HasLyapunovExponentAt I f x v chi₂) : chi₁ = chi₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Congruence of `HasLyapunovExponentAt` under eventual equality of tangent norms along
iterates. -/
theorem HasLyapunovExponentAt.congr_norm {f : M → M} {x : M} {v : TangentSpace I x}
    {chi : ℝ} (h : HasLyapunovExponentAt I f x v chi) {g : M → M}
    (hnorm : ∀ᶠ n : ℕ in atTop,
      ‖mfderiv I I (g^[n]) x v‖ = ‖mfderiv I I (f^[n]) x v‖) :
    HasLyapunovExponentAt I g x v chi := by
  refine h.congr' ?_
  filter_upwards [hnorm] with n hn
  rw [hn]

/-- If `‖mfderiv I I (f^[n]) x v‖ = ‖v‖` for all `n`, then `HasLyapunovExponentAt I f x v 0`. -/
theorem hasLyapunovExponentAt_zero_of_norm_eq {f : M → M} {x : M} {v : TangentSpace I x}
    (hnorm : ∀ n : ℕ, ‖mfderiv I I (f^[n]) x v‖ = ‖v‖) :
    HasLyapunovExponentAt I f x v 0 := by
  rw [hasLyapunovExponentAt_iff]
  simp_rw [hnorm]
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log ‖v‖)

variable (I)

/-- An invariant Borel probability measure `μ` for `f : M → M` on `(M, I)` is *hyperbolic* if
for `μ`-almost every `x ∈ M`, every nonzero tangent vector `v ∈ T_x M \ {0}` admits a nonzero
pointwise Lyapunov exponent. -/
def IsHyperbolicMeasure [MeasurableSpace M] (f : M → M) (μ : Measure M) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
    ∀ᵐ x ∂μ, ∀ v : TangentSpace I x, v ≠ 0 →
      ∃ chi : ℝ, chi ≠ 0 ∧ HasLyapunovExponentAt I f x v chi

/-- Definitional unfolding of `Dynamics.IsHyperbolicMeasure`. -/
lemma isHyperbolicMeasure_def [MeasurableSpace M] (f : M → M) (μ : Measure M) :
    IsHyperbolicMeasure I f μ =
      (IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        ∀ᵐ x ∂μ, ∀ v : TangentSpace I x, v ≠ 0 →
          ∃ chi : ℝ, chi ≠ 0 ∧ HasLyapunovExponentAt I f x v chi) := rfl

@[simp, grind =]
lemma isHyperbolicMeasure_iff [MeasurableSpace M] {f : M → M} {μ : Measure M} :
    IsHyperbolicMeasure I f μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        ∀ᵐ x ∂μ, ∀ v : TangentSpace I x, v ≠ 0 →
          ∃ chi : ℝ, chi ≠ 0 ∧ HasLyapunovExponentAt I f x v chi := Iff.rfl

variable {I}

/-- Every hyperbolic measure is a probability measure. -/
theorem IsHyperbolicMeasure.isProbabilityMeasure [MeasurableSpace M] {f : M → M} {μ : Measure M}
    (h : IsHyperbolicMeasure I f μ) : IsProbabilityMeasure μ := h.1

/-- Every hyperbolic measure is preserved by the dynamics. -/
theorem IsHyperbolicMeasure.measurePreserving [MeasurableSpace M] {f : M → M} {μ : Measure M}
    (h : IsHyperbolicMeasure I f μ) : MeasurePreserving f μ μ := h.2.1

/-- For a hyperbolic measure `μ`, almost every point has nonzero Lyapunov exponents in all
nonzero tangent directions. -/
theorem IsHyperbolicMeasure.ae_forall_exists_nonzero_lyapunov [MeasurableSpace M]
    {f : M → M} {μ : Measure M} (h : IsHyperbolicMeasure I f μ) :
    ∀ᵐ x ∂μ, ∀ v : TangentSpace I x, v ≠ 0 →
      ∃ chi : ℝ, chi ≠ 0 ∧ HasLyapunovExponentAt I f x v chi := h.2.2

/-- **Zero-Lyapunov-exponent obstruction to hyperbolicity.** If a Borel measurable set `S` of
positive `μ`-measure has the property that every `x ∈ S` admits a nonzero tangent vector with
Lyapunov exponent `0`, then `μ` is not a hyperbolic measure for `f`. -/
theorem not_isHyperbolicMeasure_of_hasZeroLyapunovExponent [MeasurableSpace M]
    {f : M → M} {μ : Measure M}
    (hS : ∃ S, MeasurableSet S ∧ 0 < μ S ∧
      ∀ x ∈ S, ∃ v : TangentSpace I x, v ≠ 0 ∧ HasLyapunovExponentAt I f x v 0) :
    ¬ IsHyperbolicMeasure I f μ := by
  intro hhyp
  obtain ⟨S, hS_meas, hS_pos, hS_zero⟩ := hS
  have h_ae_hyp :
      ∀ᵐ x ∂(μ.restrict S), ∀ v : TangentSpace I x, v ≠ 0 →
        ∃ chi : ℝ, chi ≠ 0 ∧ HasLyapunovExponentAt I f x v chi :=
    ae_restrict_of_ae hhyp.ae_forall_exists_nonzero_lyapunov
  have h_ae_zero :
      ∀ᵐ x ∂(μ.restrict S), ∃ v : TangentSpace I x, v ≠ 0 ∧ HasLyapunovExponentAt I f x v 0 :=
    ae_restrict_of_forall_mem hS_meas hS_zero
  have _ : NeBot (ae (μ.restrict S)) := ae_neBot.mpr (by simpa using hS_pos.ne')
  obtain ⟨x, hx_hyp, v, hv_ne, hv_zero⟩ := (h_ae_hyp.and h_ae_zero).exists
  obtain ⟨chi, hchi_ne, hv_chi⟩ := hx_hyp v hv_ne
  exact hchi_ne (hv_chi.unique hv_zero)

/-- If every point `x : M` admits a nonzero tangent vector with Lyapunov exponent `0`, then no
probability measure `μ` on `M` is hyperbolic for `f`. -/
theorem not_isHyperbolicMeasure_of_forall_exists_zero_lyapunov [MeasurableSpace M]
    {f : M → M} {μ : Measure M} [IsProbabilityMeasure μ]
    (hzero : ∀ x : M, ∃ v : TangentSpace I x, v ≠ 0 ∧ HasLyapunovExponentAt I f x v 0) :
    ¬ IsHyperbolicMeasure I f μ :=
  not_isHyperbolicMeasure_of_hasZeroLyapunovExponent
    ⟨Set.univ, MeasurableSet.univ, by simp, fun x _ ↦ hzero x⟩

end LyapunovAndHyperbolic

end Dynamics

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Scoped flat Riemannian bundle on `UnitAddCircle = AddCircle (1 : ℝ)` induced by
`TauCeti.Manifold.flatAddCircleMetric 1`. -/
@[instance_reducible]
noncomputable def unitAddCircleFlatRiemannianBundle :
    RiemannianBundle (fun θ : UnitAddCircle ↦ TangentSpace 𝓘(ℝ) θ) :=
  ⟨(TauCeti.Manifold.flatAddCircleMetric 1).toRiemannianMetric⟩

/-- Scoped continuous Riemannian bundle witness for `unitAddCircleFlatRiemannianBundle`. -/
theorem unitAddCircleFlatIsContinuousRiemannianBundle :
    let _ : RiemannianBundle (fun θ : UnitAddCircle ↦ TangentSpace 𝓘(ℝ) θ) :=
      unitAddCircleFlatRiemannianBundle
    IsContinuousRiemannianBundle ℝ (fun θ : UnitAddCircle ↦ TangentSpace 𝓘(ℝ) θ) :=
  let _ : RiemannianBundle (fun θ : UnitAddCircle ↦ TangentSpace 𝓘(ℝ) θ) :=
    unitAddCircleFlatRiemannianBundle
  Bundle.instIsContinuousRiemannianBundle
    (TauCeti.Manifold.flatAddCircleMetric 1).toContinuousRiemannianMetric

scoped[PhysicalMeasure] attribute [instance]
  unitAddCircleFlatRiemannianBundle
  unitAddCircleFlatIsContinuousRiemannianBundle

open scoped FlatTorus PhysicalMeasure

private lemma nontrivial_unitAddCircle : Nontrivial UnitAddCircle := by
  refine ⟨⟨0, ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ :=
    AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h.symm)
  rw [zsmul_eq_mul, mul_one] at hk
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
  omega

private lemma riemannianVolume_unitAddCircle_eq_haar :
    TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle =
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h1 :
      Measure.map TauCeti.WithMetric.ofWithMetric
          (TauCeti.riemannianVolume 𝓘(ℝ)
            (TauCeti.WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ)))) =
        TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle :=
    (TauCeti.WithMetric.measurePreserving_ofWithMetric
      (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))).map_eq
  have h2 := TauCeti.Manifold.map_ofWithMetric_riemannianVolume_flatAddCircle (1 : ℝ)
  have hvol : TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle = (volume : Measure UnitAddCircle) :=
    h1.symm.trans h2
  rw [hvol, AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))]
  simp

private lemma norm_tangentSpace_unitAddCircle (θ : UnitAddCircle)
    (v : TangentSpace 𝓘(ℝ) θ) :
    ‖v‖ = |tangentSpaceCastModel 𝓘(ℝ) θ v| := by
  have hsq : ‖v‖ ^ 2 = |tangentSpaceCastModel 𝓘(ℝ) θ v| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (TauCeti.Manifold.flatAddCircleMetric 1).inner θ v v =
      |tangentSpaceCastModel 𝓘(ℝ) θ v| ^ 2
    rw [TauCeti.Manifold.flatAddCircleMetric_inner, sq_abs, sq]
  nlinarith [norm_nonneg v, abs_nonneg (tangentSpaceCastModel 𝓘(ℝ) θ v)]

namespace MeasureTheory

/-- **Positive physical-measure and non-hyperbolicity witness:** on the nontrivial compact
manifold `UnitAddCircle`, irrational rotation `(· + (Real.sqrt 2 : UnitAddCircle))` has
`TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle` as its unique physical measure (with full-volume
ergodic basin), yet `TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle` is not hyperbolic because all
tangent Lyapunov exponents vanish. -/
theorem witness_irrationalRotation_physicalMeasure :
    let rot : UnitAddCircle → UnitAddCircle := (· + ((Real.sqrt 2 : ℝ) : UnitAddCircle))
    let vol : Measure UnitAddCircle := TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle
    Nontrivial UnitAddCircle ∧
      (∃! ν, IsPhysicalMeasure 𝓘(ℝ) rot ν) ∧
      physicalMeasures 𝓘(ℝ) rot = {vol} ∧
      vol (ergodicBasin rot vol)ᶜ = 0 ∧
      ¬ Dynamics.IsHyperbolicMeasure 𝓘(ℝ) rot vol := by
  intro rot vol
  have _ : IsProbabilityMeasure vol := by
    rw [show vol = AddCircle.haarAddCircle from riemannianVolume_unitAddCircle_eq_haar]
    infer_instance
  have hrot_eq : rot = (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·) :=
    funext fun x ↦ add_comm x _
  have herg : Ergodic rot vol := by
    rw [show vol = AddCircle.haarAddCircle from riemannianVolume_unitAddCircle_eq_haar, hrot_eq]
    exact isTotallyErgodic_add_left_sqrt_two_unitAddCircle.ergodic
  obtain ⟨huniq, hset, hcompl⟩ :=
    unique_isPhysicalMeasure_of_ergodic_riemannianVolume 𝓘(ℝ)
      (continuous_id.add continuous_const) herg
  have hnot_hyp : ¬ Dynamics.IsHyperbolicMeasure 𝓘(ℝ) rot vol := by
    refine _root_.Dynamics.not_isHyperbolicMeasure_of_forall_exists_zero_lyapunov fun x ↦ ?_
    let v : TangentSpace 𝓘(ℝ) x := (tangentSpaceCastModel 𝓘(ℝ) x).symm (1 : ℝ)
    have hv : v ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrArg (tangentSpaceCastModel 𝓘(ℝ) x) h)
    refine ⟨v, hv, _root_.Dynamics.hasLyapunovExponentAt_zero_of_norm_eq fun n ↦ ?_⟩
    have hiter : rot^[n] = (· + (n : ℕ) • ((Real.sqrt 2 : ℝ) : UnitAddCircle)) := by
      funext y
      induction n generalizing y with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply, ih, succ_nsmul, add_assoc,
          add_comm ((Real.sqrt 2 : ℝ) : UnitAddCircle) _]
    have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (rot^[n]) x v =
        (tangentSpaceCastModel 𝓘(ℝ) (rot^[n] x)).symm (tangentSpaceCastModel 𝓘(ℝ) x v) := by
      rw [hiter]
      exact AddCircle.mfderiv_add_right (1 : ℝ) _ x ▸ rfl
    rw [hmf, norm_tangentSpace_unitAddCircle, norm_tangentSpace_unitAddCircle,
      ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨nontrivial_unitAddCircle, huniq, hset, hcompl, hnot_hyp⟩

/-- **Negative physical-measure witness:** on the nontrivial compact manifold `UnitAddCircle`, the
identity map `id : UnitAddCircle → UnitAddCircle` admits no physical measures. -/
theorem witness_id_unitAddCircle_physicalMeasures_empty :
    Nontrivial UnitAddCircle ∧
      physicalMeasures 𝓘(ℝ) (id : UnitAddCircle → UnitAddCircle) = ∅ :=
  ⟨nontrivial_unitAddCircle, physicalMeasures_id_eq_empty 𝓘(ℝ)⟩

end MeasureTheory

namespace Dynamics

/-- Arnold's cat map on `UnitAddTorus (Fin 2)` induced by `TauCeti.catMap = !![2, 1; 1, 1]`. -/
noncomputable def arnoldCatMap : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) :=
  UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL

/-- Definitional unfolding of `Dynamics.arnoldCatMap`. -/
lemma arnoldCatMap_def :
    arnoldCatMap = UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL := rfl

@[simp, grind =]
lemma arnoldCatMap_apply (z : UnitAddTorus (Fin 2)) :
    arnoldCatMap z = UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL z := rfl

private lemma nontrivial_unitAddTorus_fin_two : Nontrivial (UnitAddTorus (Fin 2)) := by
  refine ⟨⟨0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ ?_⟩⟩
  have h0 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := (congrFun h 0).symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
  rw [zsmul_eq_mul, mul_one] at hk
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
  omega

private noncomputable def catGold : ℝ := (1 + Real.sqrt 5) / 2

private noncomputable def catEigPos : ℝ := (3 + Real.sqrt 5) / 2

private noncomputable def catEigNeg : ℝ := (3 - Real.sqrt 5) / 2

private lemma catGold_sq : catGold ^ 2 = catGold + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [catGold]
  nlinarith

private lemma one_lt_catEigPos : 1 < catEigPos := by
  have hgt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [catEigPos]
  linarith

private lemma catEigNeg_pos : 0 < catEigNeg := by
  have hlt : Real.sqrt 5 < 3 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [catEigNeg]
  linarith

private lemma catEigNeg_lt_one : catEigNeg < 1 := by
  have hgt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [catEigNeg]
  linarith

private noncomputable def catRealMat : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.catMap.map ((↑) : ℤ → ℝ)

private noncomputable def catVecPos : Fin 2 → ℝ := ![catGold, 1]

private noncomputable def catVecNeg : Fin 2 → ℝ := ![1, -catGold]

private lemma catRealMat_mulVec_pos : catRealMat *ᵥ catVecPos = catEigPos • catVecPos := by
  ext i
  fin_cases i <;>
    simp only [catRealMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      TauCeti.catMap_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, catVecPos,
      catEigPos, catGold]
  · have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    norm_num
    nlinarith
  · norm_num
    ring

private lemma catRealMat_mulVec_neg : catRealMat *ᵥ catVecNeg = catEigNeg • catVecNeg := by
  ext i
  fin_cases i <;>
    simp only [catRealMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      TauCeti.catMap_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, catVecNeg,
      catEigNeg, catGold]
  · norm_num
    ring
  · have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    norm_num
    nlinarith

private lemma catRealMat_pow_mulVec_pos (n : ℕ) :
    (catRealMat ^ n) *ᵥ catVecPos = (catEigPos ^ n) • catVecPos := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, catRealMat_mulVec_pos,
      smul_smul, ← pow_succ]

private lemma catRealMat_pow_mulVec_neg (n : ℕ) :
    (catRealMat ^ n) *ᵥ catVecNeg = (catEigNeg ^ n) • catVecNeg := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, catRealMat_mulVec_neg,
      smul_smul, ← pow_succ]

private lemma arnoldCatMap_mfderiv_iterate (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (arnoldCatMap^[n]) x v =
      (catRealMat ^ n) *ᵥ (v : Fin 2 → ℝ) := by
  have hfn : (arnoldCatMap^[n] : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      fun y ↦ (UnitAddTorus.catMapGL ^ n) • y := by
    funext y
    rw [arnoldCatMap_def, UnitAddTorus.matrixAutomorphism_iterate]
    ext i
    rw [UnitAddTorus.matrixEndomorphism_apply, AddCircle.generalLinearGroup_smul_apply,
      Units.val_pow_eq_pow_val, UnitAddTorus.catMapGL_val]
  rw [hfn]
  have hmf := AddCircle.mfderiv_generalLinearGroup_smul_apply 1 (UnitAddTorus.catMapGL ^ n) x v
  rw [Units.val_pow_eq_pow_val, UnitAddTorus.catMapGL_val] at hmf
  have hmap : (TauCeti.catMap ^ n).map ((↑) : ℤ → ℝ) = catRealMat ^ n :=
    Matrix.map_pow TauCeti.catMap (Int.castRingHom ℝ) n
  rwa [hmap] at hmf

private lemma norm_sq_arnoldCatMap_mfderiv_iterate (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    let denom : ℝ := 1 + catGold ^ 2
    let cPos : ℝ := (catGold * (v : Fin 2 → ℝ) 0 + (v : Fin 2 → ℝ) 1) / denom
    let cNeg : ℝ := ((v : Fin 2 → ℝ) 0 - catGold * (v : Fin 2 → ℝ) 1) / denom
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (arnoldCatMap^[n]) x v‖ ^ 2 =
      denom * (cPos ^ 2 * catEigPos ^ (2 * n) + cNeg ^ 2 * catEigNeg ^ (2 * n)) := by
  intro denom cPos cNeg
  have hdenom : denom ≠ 0 := by positivity
  have hv_decomp : (v : Fin 2 → ℝ) = cPos • catVecPos + cNeg • catVecNeg := by
    refine funext fun i ↦ ?_
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, catVecPos, catVecNeg]
    · dsimp [cPos, cNeg, denom]
      field_simp [hdenom]
      ring
    · dsimp [cPos, cNeg, denom]
      field_simp [hdenom]
      ring
  have hmul : (catRealMat ^ n) *ᵥ (v : Fin 2 → ℝ) =
      (cPos * catEigPos ^ n) • catVecPos + (cNeg * catEigNeg ^ n) • catVecNeg := by
    rw [hv_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      catRealMat_pow_mulVec_pos, catRealMat_pow_mulVec_neg, smul_smul, smul_smul]
  rw [UnitAddTorus.norm_sq_flatTorus, arnoldCatMap_mfderiv_iterate, hmul, Fin.sum_univ_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, catVecPos, catVecNeg,
    Matrix.cons_val_zero, Matrix.cons_val_one, denom]
  ring

private lemma tendsto_lyapunov_two_mode {a b r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hlt : r₂ < r₁) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log (Real.sqrt (a * r₁ ^ (2 * n) + b * r₂ ^ (2 * n))))
      atTop (𝓝 (Real.log r₁)) := by
  let q : ℝ := r₂ / r₁
  have hq0 : 0 ≤ q := div_nonneg hr₂.le hr₁.le
  have hq1 : q < 1 := (div_lt_one hr₁).mpr hlt
  have hq_sq_lt : q ^ 2 < 1 := by nlinarith
  have hpow_tend : Tendsto (fun n : ℕ ↦ a + b * (q ^ 2) ^ n) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) hq_sq_lt).const_mul b)
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (a + b * (q ^ 2) ^ n)) atTop (𝓝 (Real.sqrt a)) :=
    (Real.continuous_sqrt.tendsto a).comp hpow_tend
  have hlog_tend :
      Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (a + b * (q ^ 2) ^ n)))
        atTop (𝓝 (Real.log (Real.sqrt a))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr ha).ne').tendsto.comp hsqrt_tend
  have hinv_log :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Real.sqrt (a + b * (q ^ 2) ^ n)))
        atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog_tend
  have hmain :
      Tendsto (fun n : ℕ ↦
        Real.log r₁ + (n : ℝ)⁻¹ * Real.log (Real.sqrt (a + b * (q ^ 2) ^ n)))
        atTop (𝓝 (Real.log r₁)) := by
    simpa using tendsto_const_nhds.add hinv_log
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrad_pos : 0 < a + b * (q ^ 2) ^ n := by positivity
  have hsqrt_pos : 0 < Real.sqrt (a + b * (q ^ 2) ^ n) := Real.sqrt_pos.mpr hrad_pos
  have hr₁_pow_pos : 0 < r₁ ^ n := pow_pos hr₁ n
  have hfactor :
      Real.sqrt (a * r₁ ^ (2 * n) + b * r₂ ^ (2 * n)) =
        r₁ ^ n * Real.sqrt (a + b * (q ^ 2) ^ n) := by
    have hpow1 : r₁ ^ (2 * n) = (r₁ ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    have hpow2 : r₂ ^ (2 * n) = (r₂ ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    have hpow3 : (r₁ ^ 2) ^ n = (r₁ ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    have hpow4 : (r₂ ^ 2) ^ n = (r₂ ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    have hrad_eq :
        a * r₁ ^ (2 * n) + b * r₂ ^ (2 * n) = (r₁ ^ n) ^ 2 * (a + b * (q ^ 2) ^ n) := by
      dsimp [q]
      rw [div_pow, div_pow, hpow1, hpow2, hpow3, hpow4]
      field_simp [hr₁.ne']
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr₁_pow_pos.le]
  rw [hfactor, Real.log_mul hr₁_pow_pos.ne' hsqrt_pos.ne', Real.log_pow, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma arnoldCatMap_exists_nonzero_lyapunov (x : UnitAddTorus (Fin 2))
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) (hv : v ≠ 0) :
    ∃ chi : ℝ, chi ≠ 0 ∧
      HasLyapunovExponentAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        arnoldCatMap x v chi := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let denom : ℝ := 1 + catGold ^ 2
  let cPos : ℝ := (catGold * (v : Fin 2 → ℝ) 0 + (v : Fin 2 → ℝ) 1) / denom
  let cNeg : ℝ := ((v : Fin 2 → ℝ) 0 - catGold * (v : Fin 2 → ℝ) 1) / denom
  have hdenom_pos : 0 < denom := by positivity
  have hnorm_sq (n : ℕ) :
      ‖mfderiv I₂ I₂ (arnoldCatMap^[n]) x v‖ ^ 2 =
        denom * (cPos ^ 2 * catEigPos ^ (2 * n) + cNeg ^ 2 * catEigNeg ^ (2 * n)) :=
    norm_sq_arnoldCatMap_mfderiv_iterate x n v
  by_cases hcPos : cPos = 0
  · have hcNeg : cNeg ≠ 0 := by
      intro hcN
      have hv0 : (v : Fin 2 → ℝ) 0 = 0 := by
        have h0 : cPos * catGold + cNeg = (v : Fin 2 → ℝ) 0 := by
          dsimp [cPos, cNeg, denom]
          field_simp [hdenom_pos.ne']
          ring
        simpa [hcPos, hcN] using h0.symm
      have hv1 : (v : Fin 2 → ℝ) 1 = 0 := by
        have h1 : cPos - cNeg * catGold = (v : Fin 2 → ℝ) 1 := by
          dsimp [cPos, cNeg, denom]
          field_simp [hdenom_pos.ne']
          ring
        simpa [hcPos, hcN] using h1.symm
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    have hlog_neg : Real.log catEigNeg ≠ 0 :=
      (Real.log_neg catEigNeg_pos catEigNeg_lt_one).ne
    refine ⟨Real.log catEigNeg, hlog_neg, ?_⟩
    rw [hasLyapunovExponentAt_iff]
    have htend :
        Tendsto (fun n : ℕ ↦
          Real.log catEigNeg + (n : ℝ)⁻¹ * Real.log (Real.sqrt (denom * cNeg ^ 2)))
          atTop (𝓝 (Real.log catEigNeg)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
          (Real.log (Real.sqrt (denom * cNeg ^ 2))))
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hC_pos : 0 < Real.sqrt (denom * cNeg ^ 2) :=
      Real.sqrt_pos.mpr (mul_pos hdenom_pos (sq_pos_of_ne_zero hcNeg))
    have hpow_pos : 0 < catEigNeg ^ n := pow_pos catEigNeg_pos n
    have hnorm_eq :
        ‖mfderiv I₂ I₂ (arnoldCatMap^[n]) x v‖ =
          catEigNeg ^ n * Real.sqrt (denom * cNeg ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq n, hcPos]
      have hsq_eq :
          denom * (0 ^ 2 * catEigPos ^ (2 * n) + cNeg ^ 2 * catEigNeg ^ (2 * n)) =
            (catEigNeg ^ n) ^ 2 * (denom * cNeg ^ 2) := by
        rw [mul_comm 2 n, pow_mul]
        ring
      rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg catEigNeg_pos.le n)]
    rw [hnorm_eq, Real.log_mul hpow_pos.ne' hC_pos.ne', Real.log_pow, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  · have hlog_pos : Real.log catEigPos ≠ 0 :=
      (Real.log_pos one_lt_catEigPos).ne'
    refine ⟨Real.log catEigPos, hlog_pos, ?_⟩
    rw [hasLyapunovExponentAt_iff]
    have htend := tendsto_lyapunov_two_mode (a := denom * cPos ^ 2) (b := denom * cNeg ^ 2)
      (mul_pos hdenom_pos (sq_pos_of_ne_zero hcPos)) (mul_nonneg hdenom_pos.le (sq_nonneg _))
      (zero_lt_one.trans one_lt_catEigPos) catEigNeg_pos
      (catEigNeg_lt_one.trans one_lt_catEigPos)
    refine htend.congr fun n ↦ ?_
    congr 2
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq n]
    ring_nf

private lemma riemannianVolume_unitAddTorus_fin_two_eq :
    TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin 2)) =
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  UnitAddTorus.riemannianVolume_flatMetric_eq_volume

private lemma ergodic_arnoldCatMap_riemannianVolume :
    let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    Ergodic arnoldCatMap (TauCeti.riemannianVolume I₂ (UnitAddTorus (Fin 2))) := by
  intro I₂
  rw [riemannianVolume_unitAddTorus_fin_two_eq]
  exact UnitAddTorus.ergodic_catMap

/-- **Positive physical and hyperbolic measure witness:** on `UnitAddTorus (Fin 2)`, Arnold's cat
map `Dynamics.arnoldCatMap` admits the flat Riemannian volume as its unique physical measure (with
full-volume ergodic basin), and this measure is also hyperbolic. -/
theorem witness_arnoldCatMap_volume_physical_and_hyperbolic :
    let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let vol : Measure (UnitAddTorus (Fin 2)) :=
      TauCeti.riemannianVolume I₂ (UnitAddTorus (Fin 2))
    Nontrivial (UnitAddTorus (Fin 2)) ∧
      (∃! ν, MeasureTheory.IsPhysicalMeasure I₂ arnoldCatMap ν) ∧
      MeasureTheory.physicalMeasures I₂ arnoldCatMap = {vol} ∧
      vol (MeasureTheory.ergodicBasin arnoldCatMap vol)ᶜ = 0 ∧
      IsHyperbolicMeasure I₂ arnoldCatMap vol := by
  intro I₂ vol
  have _ : IsProbabilityMeasure vol :=
    ⟨UnitAddTorus.riemannianVolume_flatMetric_univ⟩
  have hcont : Continuous arnoldCatMap :=
    (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).continuous
  have herg : Ergodic arnoldCatMap vol := ergodic_arnoldCatMap_riemannianVolume
  obtain ⟨huniq, hset, hcompl⟩ :=
    MeasureTheory.unique_isPhysicalMeasure_of_ergodic_riemannianVolume I₂ hcont herg
  have hhyp : IsHyperbolicMeasure I₂ arnoldCatMap vol :=
    ⟨inferInstance, herg.toMeasurePreserving, Eventually.of_forall fun x v hv ↦
      arnoldCatMap_exists_nonzero_lyapunov x v hv⟩
  exact ⟨nontrivial_unitAddTorus_fin_two, huniq, hset, hcompl, hhyp⟩

/-- **Positive hyperbolic-measure witness (Dirac mass at `0`):** on the nontrivial compact
Riemannian manifold `UnitAddTorus (Fin 2)`, the Dirac probability measure `Measure.dirac 0` is a
hyperbolic invariant measure for `Dynamics.arnoldCatMap`, and is not a physical measure. -/
theorem witness_arnoldCatMap_dirac_zero_isHyperbolicMeasure :
    let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    Nontrivial (UnitAddTorus (Fin 2)) ∧
      IsHyperbolicMeasure I₂ arnoldCatMap (Measure.dirac (0 : UnitAddTorus (Fin 2))) ∧
      ¬ MeasureTheory.IsPhysicalMeasure I₂ arnoldCatMap
        (Measure.dirac (0 : UnitAddTorus (Fin 2))) := by
  intro I₂
  have hmeas : Measurable arnoldCatMap :=
    (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).continuous.measurable
  have hmp :
      MeasurePreserving arnoldCatMap (Measure.dirac (0 : UnitAddTorus (Fin 2)))
        (Measure.dirac (0 : UnitAddTorus (Fin 2))) := by
    refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hmeas hs, Measure.dirac_apply' _ (hmeas hs), Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : UnitAddTorus (Fin 2)) ∈ s <;> simp [h0]
  have hhyp :
      IsHyperbolicMeasure I₂ arnoldCatMap (Measure.dirac (0 : UnitAddTorus (Fin 2))) :=
    ⟨inferInstance, hmp, Eventually.of_forall fun x v hv ↦
      arnoldCatMap_exists_nonzero_lyapunov x v hv⟩
  have hnot_phys :
      ¬ MeasureTheory.IsPhysicalMeasure I₂ arnoldCatMap
        (Measure.dirac (0 : UnitAddTorus (Fin 2))) := by
    intro hphys
    obtain ⟨_, _, hset, _, _⟩ := witness_arnoldCatMap_volume_physical_and_hyperbolic
    have heq :
        Measure.dirac (0 : UnitAddTorus (Fin 2)) =
          TauCeti.riemannianVolume I₂ (UnitAddTorus (Fin 2)) := by
      have hmem :
          Measure.dirac (0 : UnitAddTorus (Fin 2)) ∈
            MeasureTheory.physicalMeasures I₂ arnoldCatMap := hphys
      rw [hset, Set.mem_singleton_iff] at hmem
      exact hmem
    have h0 :
        (Measure.dirac (0 : UnitAddTorus (Fin 2))) {(0 : UnitAddTorus (Fin 2))} =
          TauCeti.riemannianVolume I₂ (UnitAddTorus (Fin 2)) {(0 : UnitAddTorus (Fin 2))} :=
      congrArg (fun m : Measure (UnitAddTorus (Fin 2)) ↦ m {(0 : UnitAddTorus (Fin 2))}) heq
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton _),
      MeasureTheory.riemannianVolume_singleton I₂ 0] at h0
    exact one_ne_zero h0
  exact ⟨nontrivial_unitAddTorus_fin_two, hhyp, hnot_phys⟩

end Dynamics

end Witnesses

end
