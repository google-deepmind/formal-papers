module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Instances.Discrete

/-!
# Weak-$*$ Existence of Infinite-Volume Gibbs Measures on Finite-Spin Product Spaces

General existence and weak-$*$ stability theory for finite-volume Dobrushin–Lanford–Ruelle (DLR)
Gibbs measures over product spin spaces $\Omega = \prod_{i \in I} \Xi_i$ with countable index
type $I$ and finite discrete single-site spin spaces $\Xi_i$:

1. **Product cylinders and continuous test observables (`isClopen_finset_pi_of_discrete`,
   `isVolDLRCompatible_iff_forall_continuousMap`)**: every measurable square cylinder is clopen in
   the product topology, so its indicator belongs to $C(\Omega, \mathbb{R})$; via Dynkin's
   $\pi$-$\lambda$ theorem on `squareCylinders`, finite-volume DLR compatibility
   `IsVolDLRCompatible` for a Borel probability measure is equivalent to expectation invariance
   against all continuous observables $f \in C(\Omega, \mathbb{R})$.
2. **Feller specifications (`IsFellerVolKernel`, `isFellerVolKernel_of_tvContinuous`,
   `isFellerVolKernel_of_finiteDependence`)**: continuity of
   $\xi \mapsto \int f(\mathrm{sp}_\Gamma(\xi', \xi))\,\gamma_\Gamma(\xi, d\xi')$ for all
   continuous observables $f$, established whenever $\gamma_\Gamma$ is continuous in total
   variation with respect to finite coordinate windows (and in particular whenever $\gamma_\Gamma$
   depends on only finitely many boundary coordinates).
3. **Compactness, weak-$*$ cluster points, and symmetry breaking
   (`exists_mapClusterPt_probabilityMeasure`, `isVolDLRCompatible_of_mapClusterPt`,
   `exists_isVolDLRCompatible_and_mapClusterPt`, `clusterPt_measureReal_le_of_isClopen`,
   `le_clusterPt_measureReal_of_isClopen`)**: weak-$*$ compactness of `ProbabilityMeasure Ω` yields
   cluster points along any nontrivial filter of finite-volume approximating measures, passes
   asymptotic finite-volume DLR consistency to full infinite-volume `IsVolDLRCompatible`, and
   transfers clopen probability bounds (for phase coexistence / symmetry breaking) to the limit.
4. **Concrete witnesses**: nontrivial phase-coexisting DLR witness on `ℕ → Bool` with two distinct
   Gibbs measures, together with negative witnesses showing failure of `IsFellerVolKernel` for a
   tail-dependent boundary-only kernel and failure of clopen transfer for proper open sets.

## Main declarations

* `ProbabilityTheory.isClopen_finset_pi_of_discrete`, `ProbabilityTheory.isClopen_squareCylinder`,
  `ProbabilityTheory.continuous_spliceConfig_right`,
  `ProbabilityTheory.isVolDLRCompatible_iff_forall_continuousMap`.
* `ProbabilityTheory.IsFellerVolKernel`, `ProbabilityTheory.isFellerVolKernel_def`,
  `ProbabilityTheory.isFellerVolKernel_iff`,
  `ProbabilityTheory.isFellerVolKernel_of_tvContinuous`,
  `ProbabilityTheory.isFellerVolKernel_of_finiteDependence`.
* `ProbabilityTheory.exists_mapClusterPt_probabilityMeasure`,
  `ProbabilityTheory.isVolDLRCompatible_of_tendsto_mapClusterPt`,
  `ProbabilityTheory.isVolDLRCompatible_of_mapClusterPt`,
  `ProbabilityTheory.exists_isVolDLRCompatible_and_mapClusterPt`,
  `ProbabilityTheory.clusterPt_integral_le_of_mapClusterPt`,
  `ProbabilityTheory.le_clusterPt_integral_of_mapClusterPt`,
* `ProbabilityTheory.clusterPt_measureReal_le_of_isClopen`,
  `ProbabilityTheory.le_clusterPt_measureReal_of_isClopen`,
  `ProbabilityTheory.exists_nontrivial_feller_phase_coexistence_witness`,
  `ProbabilityTheory.exists_nontrivial_boundaryOnly_not_isFellerVolKernel_witness`,
  `ProbabilityTheory.exists_nontrivial_not_closed_open_clusterPt_witness`.

## References

* M. M. Rahmatullaev, M. A. Rasulova, J. N Asqarov, *Ground states and Gibbs measures of Ising
  model with competing interactions and an external field on a Cayley tree*, arXiv:2303.03045
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ENNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

section ProductCylinders

variable {I : Type*} {Ξ : I → Type*}

/-- Any finite-coordinate box `(s : Set I).pi t` is clopen in a product of discrete topological
spaces. -/
theorem isClopen_finset_pi_of_discrete [∀ i, TopologicalSpace (Ξ i)]
    [∀ i, DiscreteTopology (Ξ i)] (s : Finset I) (t : ∀ i, Set (Ξ i)) :
    IsClopen ((s : Set I).pi t) := by
  rw [Set.pi_def]
  exact ⟨isClosed_biInter fun i _ ↦ (isClosed_discrete (t i)).preimage (continuous_apply i),
    s.finite_toSet.isOpen_biInter fun i _ ↦
      (isOpen_discrete (t i)).preimage (continuous_apply i)⟩

/-- Every set in `squareCylinders C` on a product of discrete spaces is clopen. -/
theorem isClopen_squareCylinder [∀ i, TopologicalSpace (Ξ i)] [∀ i, DiscreteTopology (Ξ i)]
    {C : ∀ i, Set (Set (Ξ i))} {S : Set (∀ i, Ξ i)} (hS : S ∈ squareCylinders C) :
    IsClopen S := by
  rcases hS with ⟨s, t, _, rfl⟩
  exact isClopen_finset_pi_of_discrete s t

/-- For a fixed interior configuration `ξ'` and finite volume `Γ`, splicing
`ξ ↦ spliceConfig Γ ξ' ξ` is continuous in the exterior configuration `ξ`. -/
theorem continuous_spliceConfig_right [∀ i, TopologicalSpace (Ξ i)] (Γ : Finset I)
    (ξ' : ∀ i, Ξ i) : Continuous fun ξ ↦ spliceConfig Γ ξ' ξ := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k ∈ Γ
  · simp only [spliceConfig_of_mem hk]
    exact continuous_const
  · simp only [spliceConfig_of_notMem hk]
    exact continuous_apply k

private lemma continuous_indicator_const_of_isClopen {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClopen S) (c : ℝ) : Continuous (S.indicator fun _ ↦ c) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ S
  · refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [hS.isOpen.mem_nhds hx] with y hy
    simp [Set.indicator_of_mem hy]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [Set.indicator_of_notMem hy]

private noncomputable def clopenIndicatorContinuousMap {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClopen S) : C(X, ℝ) :=
  ⟨S.indicator (1 : X → ℝ), continuous_indicator_const_of_isClopen hS 1⟩

@[simp] private lemma clopenIndicatorContinuousMap_apply {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClopen S) (x : X) :
    clopenIndicatorContinuousMap hS x = S.indicator (1 : X → ℝ) x := rfl

end ProductCylinders

section DLRContinuousTesting

variable {I : Type*} {Ξ : I → Type*}
  [Countable I] [∀ i, TopologicalSpace (Ξ i)] [∀ i, DiscreteTopology (Ξ i)]
  [∀ i, Finite (Ξ i)] [∀ i, MeasurableSpace (Ξ i)] [∀ i, BorelSpace (Ξ i)]

/-- On a countable product of finite discrete spin spaces, a Borel probability measure satisfies
finite-volume DLR compatibility `IsVolDLRCompatible γ Q` iff expectations match against all
continuous observables `f : C(∀ k, Ξ k, ℝ)`. -/
theorem isVolDLRCompatible_iff_forall_continuousMap
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ Γ, IsMarkovKernel (γ Γ)]
    {Q : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q] :
    IsVolDLRCompatible γ Q ↔
      ∀ (Γ : Finset I) (f : C(∀ k, Ξ k, ℝ)),
        ∫ ξ, f ξ ∂Q = ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂Q := by
  refine ⟨fun hvol Γ f ↦ ?_, fun hcont Γ g hg ⟨M, hM⟩ ↦ ?_⟩
  · let fb : (∀ k, Ξ k) →ᵇ ℝ := mkOfCompact f
    exact hvol Γ f f.continuous.measurable
      ⟨‖fb‖, fun ξ ↦ by simpa [fb, Real.norm_eq_abs] using fb.norm_coe_le_norm ξ⟩
  · let Φ : (∀ k, Ξ k) × (∀ k, Ξ k) → (∀ k, Ξ k) := fun p ↦ spliceConfig Γ p.2 p.1
    have hΦ : Measurable Φ := (measurable_uncurry_spliceConfig Γ).comp measurable_swap
    let ν : Measure (∀ k, Ξ k) := (Q ⊗ₘ γ Γ).map Φ
    have hprobν : IsProbabilityMeasure ν := inferInstance
    have hQν : Q = ν := by
      refine ext_of_generate_finite
        (squareCylinders fun i ↦ {s : Set (Ξ i) | MeasurableSet s})
        generateFrom_squareCylinders.symm
        (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
          (fun _ ↦ MeasurableSet.univ))
        (fun S hS ↦ ?_) (by rw [measure_univ, hprobν.measure_univ])
      have hScl : IsClopen S := isClopen_squareCylinder hS
      let fS : C(∀ k, Ξ k, ℝ) := clopenIndicatorContinuousMap hScl
      have hfS_meas : Measurable (fS : (∀ k, Ξ k) → ℝ) := fS.continuous.measurable
      have hint_comp : Integrable (fun p ↦ fS (Φ p)) (Q ⊗ₘ γ Γ) :=
        Integrable.of_bound (hfS_meas.comp hΦ).aestronglyMeasurable 1 <|
          Eventually.of_forall fun p ↦ by
            by_cases hp : Φ p ∈ S <;> simp [fS, Set.indicator_of_mem, Set.indicator_of_notMem, hp]
      have hid := hcont Γ fS
      have hLHS : ∫ ξ, fS ξ ∂Q = Q.real S := by
        simpa [fS] using integral_indicator_one hScl.isOpen.measurableSet
      have hRHS : ∫ ξ, (∫ ξ', fS (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂Q = ν.real S := by
        calc ∫ ξ, (∫ ξ', fS (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂Q
          _ = ∫ p, fS (Φ p) ∂(Q ⊗ₘ γ Γ) := (Measure.integral_compProd hint_comp).symm
          _ = ∫ ξ, fS ξ ∂ν :=
            (integral_map hΦ.aemeasurable hfS_meas.aestronglyMeasurable).symm
          _ = ν.real S := by
            simpa [fS] using integral_indicator_one (μ := ν) hScl.isOpen.measurableSet
      have hreal : Q.real S = ν.real S := by rw [← hLHS, hid, hRHS]
      simp only [measureReal_def] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q S) (measure_ne_top ν S)).mp hreal
    have hint_g : Integrable (fun p ↦ g (Φ p)) (Q ⊗ₘ γ Γ) :=
      Integrable.of_bound (hg.comp hΦ).aestronglyMeasurable M <|
        Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM (Φ p)
    calc ∫ ξ, g ξ ∂Q
      _ = ∫ ξ, g ξ ∂ν := by rw [hQν]
      _ = ∫ p, g (Φ p) ∂(Q ⊗ₘ γ Γ) :=
        integral_map hΦ.aemeasurable hg.aestronglyMeasurable
      _ = ∫ ξ, (∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂Q :=
        Measure.integral_compProd hint_g

end DLRContinuousTesting

section FellerSpecification

variable {I : Type*} {Ξ : I → Type*}

/-- Feller continuity of a finite-volume kernel specification `γ`: for every finite volume `Γ`
and every continuous observable `f : C(∀ k, Ξ k, ℝ)`, the conditional expectation
`ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)` is continuous on configurations. -/
def IsFellerVolKernel [∀ i, TopologicalSpace (Ξ i)] [∀ i, MeasurableSpace (Ξ i)]
    (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)) : Prop :=
  ∀ (Γ : Finset I) (f : C(∀ k, Ξ k, ℝ)),
    Continuous fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)

/-- Definitional unfolding of `IsFellerVolKernel`. -/
theorem isFellerVolKernel_def [∀ i, TopologicalSpace (Ξ i)] [∀ i, MeasurableSpace (Ξ i)]
    (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)) :
    IsFellerVolKernel γ =
      (∀ (Γ : Finset I) (f : C(∀ k, Ξ k, ℝ)),
        Continuous fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) := rfl

/-- Characterization of `IsFellerVolKernel`. -/
@[simp, grind =] theorem isFellerVolKernel_iff [∀ i, TopologicalSpace (Ξ i)]
    [∀ i, MeasurableSpace (Ξ i)] {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} :
    IsFellerVolKernel γ ↔
      ∀ (Γ : Finset I) (f : C(∀ k, Ξ k, ℝ)),
        Continuous fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ) := Iff.rfl

/-- Total-variation quasilocal continuity with respect to finite coordinate windows implies the
Feller property `IsFellerVolKernel` on finite discrete product spin spaces. -/
theorem isFellerVolKernel_of_tvContinuous
    [Countable I] [∀ i, TopologicalSpace (Ξ i)] [∀ i, DiscreteTopology (Ξ i)]
    [∀ i, Finite (Ξ i)] [∀ i, MeasurableSpace (Ξ i)] [∀ i, BorelSpace (Ξ i)]
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ Γ, IsMarkovKernel (γ Γ)]
    (hql : ∀ (Γ : Finset I), ∀ ε > 0, ∃ W : Finset I, ∀ η ζ,
      (∀ k ∈ W, η k = ζ k) → probTvDist (γ Γ η) (γ Γ ζ) ≤ ε) :
    IsFellerVolKernel γ := by
  intro Γ f
  rw [continuous_iff_continuousAt]
  intro ξ₀
  let fb : (∀ k, Ξ k) →ᵇ ℝ := mkOfCompact f
  let B : ℝ := ‖fb‖
  have hB_nonneg : 0 ≤ B := norm_nonneg fb
  have hbound : ∀ x : ∀ k, Ξ k, |f x| ≤ B := fun x ↦ by
    simpa [fb, B, Real.norm_eq_abs] using fb.norm_coe_le_norm x
  have hfixed_cont : ContinuousAt (fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ₀)) ξ₀ := by
    refine continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
    · refine Eventually.of_forall fun ξ ↦ ?_
      have hm : Measurable fun ξ' ↦ f (spliceConfig Γ ξ' ξ) :=
        f.continuous.measurable.comp ((measurable_uncurry_spliceConfig Γ).comp
          (measurable_id.prodMk measurable_const))
      exact hm.aestronglyMeasurable
    · refine Eventually.of_forall fun ξ ↦ Eventually.of_forall fun ξ' ↦ ?_
      rw [Real.norm_eq_abs]
      exact hbound _
    · refine Eventually.of_forall fun ξ' ↦ ?_
      exact (f.continuous.comp (continuous_spliceConfig_right Γ ξ')).continuousAt
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hε_pos : 0 < δ / (4 * (B + 1)) := div_pos hδ (by positivity)
  obtain ⟨W, hW⟩ := hql Γ (δ / (4 * (B + 1))) hε_pos
  have hU₁ : ∀ᶠ ξ in 𝓝 ξ₀, ∀ k ∈ W, ξ k = ξ₀ k := by
    have hcl := isClopen_finset_pi_of_discrete W (fun k ↦ ({ξ₀ k} : Set (Ξ k)))
    refine Filter.mem_of_superset (hcl.isOpen.mem_nhds fun k _ ↦ rfl) fun ξ hξ k hk ↦ hξ k hk
  have hU₂ :
      ∀ᶠ ξ in 𝓝 ξ₀,
        dist (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ₀))
          (∫ ξ', f (spliceConfig Γ ξ' ξ₀) ∂(γ Γ ξ₀)) < δ / 2 :=
    Metric.tendsto_nhds.mp hfixed_cont (δ / 2) (half_pos hδ)
  filter_upwards [hU₁, hU₂] with ξ hξW hξcont
  have htv : probTvDist (γ Γ ξ) (γ Γ ξ₀) ≤ δ / (4 * (B + 1)) := hW ξ ξ₀ hξW
  have hm_ξ : Measurable fun ξ' ↦ f (spliceConfig Γ ξ' ξ) :=
    f.continuous.measurable.comp ((measurable_uncurry_spliceConfig Γ).comp
      (measurable_id.prodMk measurable_const))
  have hdiff₁ :
      |∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ) -
          ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ₀)| ≤
        2 * B * probTvDist (γ Γ ξ) (γ Γ ξ₀) :=
    abs_integral_sub_integral_le_two_mul_probTvDist (γ Γ ξ) (γ Γ ξ₀) hm_ξ hB_nonneg
      (Eventually.of_forall fun _ ↦ hbound _) (Eventually.of_forall fun _ ↦ hbound _)
  have hB1 : 2 * B * (δ / (4 * (B + 1))) ≤ δ / 2 := by
    have hle : 2 * B ≤ 2 * (B + 1) := by linarith
    have hmul : 2 * B * (δ / (4 * (B + 1))) ≤ 2 * (B + 1) * (δ / (4 * (B + 1))) :=
      mul_le_mul_of_nonneg_right hle hε_pos.le
    have hsimp : 2 * (B + 1) * (δ / (4 * (B + 1))) = δ / 2 := by
      field_simp [show B + 1 ≠ 0 by linarith]
      ring
    linarith
  have h1 : |∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ) -
      ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ₀)| ≤ δ / 2 :=
    hdiff₁.trans ((mul_le_mul_of_nonneg_left htv (by positivity)).trans hB1)
  have h2 : |∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ₀) -
      ∫ ξ', f (spliceConfig Γ ξ' ξ₀) ∂(γ Γ ξ₀)| < δ / 2 := by
    simpa [Real.dist_eq] using hξcont
  rw [Real.dist_eq]
  exact (abs_sub_le _ (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ₀)) _).trans_lt (by linarith)

/-- Any finite-volume specification whose kernel `γ Γ` depends on only finitely many boundary
coordinates satisfies `IsFellerVolKernel γ`. -/
theorem isFellerVolKernel_of_finiteDependence
    [Countable I] [∀ i, TopologicalSpace (Ξ i)] [∀ i, DiscreteTopology (Ξ i)]
    [∀ i, Finite (Ξ i)] [∀ i, MeasurableSpace (Ξ i)] [∀ i, BorelSpace (Ξ i)]
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ Γ, IsMarkovKernel (γ Γ)]
    (hfin : ∀ Γ : Finset I, ∃ W : Finset I, ∀ η ζ, (∀ k ∈ W, η k = ζ k) → γ Γ η = γ Γ ζ) :
    IsFellerVolKernel γ :=
  isFellerVolKernel_of_tvContinuous fun Γ ε hε ↦
    let ⟨W, hW⟩ := hfin Γ
    ⟨W, fun η ζ hηζ ↦ by rw [hW η ζ hηζ, probTvDist_self]; exact hε.le⟩

end FellerSpecification

section WeakStarClusterGibbs

variable {I : Type*} {Ξ : I → Type*}

/-- On a compact Hausdorff Borel space, every nontrivial filter of probability measures admits a
weak-$*$ cluster point. -/
theorem exists_mapClusterPt_probabilityMeasure {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] {ι : Type*} {L : Filter ι} [L.NeBot]
    (μs : ι → ProbabilityMeasure Ω) :
    ∃ μ : ProbabilityMeasure Ω, MapClusterPt μ L μs := by
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_clusterPt (f := Filter.map μs L)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  exact ⟨μ, hμ⟩

variable [Countable I] [∀ i, TopologicalSpace (Ξ i)] [∀ i, DiscreteTopology (Ξ i)]
  [∀ i, Finite (Ξ i)] [∀ i, MeasurableSpace (Ξ i)] [∀ i, BorelSpace (Ξ i)]

/-- Any weak-$*$ cluster point `μ` of probability measures `μs` along `L` whose continuous
finite-volume DLR defects vanish in the limit satisfies `IsVolDLRCompatible γ μ`, provided `γ` is a
Feller Markov specification. -/
theorem isVolDLRCompatible_of_tendsto_mapClusterPt
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ Γ, IsMarkovKernel (γ Γ)]
    (hFeller : IsFellerVolKernel γ) {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (∀ k, Ξ k)} {μ : ProbabilityMeasure (∀ k, Ξ k)}
    (hclus : MapClusterPt μ L μs)
    (htend : ∀ (Γ : Finset I) (f : C(∀ k, Ξ k, ℝ)),
      Tendsto (fun i ↦
        (∫ ξ, f ξ ∂(μs i : Measure (∀ k, Ξ k))) -
          ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ))
            ∂(μs i : Measure (∀ k, Ξ k))) L (𝓝 0)) :
    IsVolDLRCompatible γ (μ : Measure (∀ k, Ξ k)) := by
  rw [isVolDLRCompatible_iff_forall_continuousMap]
  intro Γ f
  let Tf : C(∀ k, Ξ k, ℝ) := ⟨fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ), hFeller Γ f⟩
  let D : ProbabilityMeasure (∀ k, Ξ k) → ℝ := fun ν ↦
    (∫ ξ, f ξ ∂(ν : Measure (∀ k, Ξ k))) - ∫ ξ, Tf ξ ∂(ν : Measure (∀ k, Ξ k))
  have hD_cont : Continuous D :=
    (ProbabilityMeasure.continuous_integral_of_compactSpace f).sub
      (ProbabilityMeasure.continuous_integral_of_compactSpace Tf)
  have hD_clus : MapClusterPt (D μ) L (D ∘ μs) :=
    hclus.continuousAt_comp hD_cont.continuousAt
  have hD_eq_zero : D μ = 0 :=
    eq_of_nhds_neBot (hD_clus.clusterPt.mono (htend Γ f))
  exact sub_eq_zero.mp hD_eq_zero

/-- If `μ` is a weak-$*$ cluster point of `μs` along `L` and, for every finite volume `Γ`, `μs i`
satisfies exact `Γ`-DLR compatibility eventually along `L`, then `μ` satisfies
`IsVolDLRCompatible γ μ`. -/
theorem isVolDLRCompatible_of_mapClusterPt
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ Γ, IsMarkovKernel (γ Γ)]
    (hFeller : IsFellerVolKernel γ) {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (∀ k, Ξ k)} {μ : ProbabilityMeasure (∀ k, Ξ k)}
    (hclus : MapClusterPt μ L μs)
    (hcompat : ∀ Γ : Finset I, ∀ᶠ i in L, ∀ (f : C(∀ k, Ξ k, ℝ)),
      ∫ ξ, f ξ ∂(μs i : Measure (∀ k, Ξ k)) =
        ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂(μs i : Measure (∀ k, Ξ k))) :
    IsVolDLRCompatible γ (μ : Measure (∀ k, Ξ k)) := by
  refine isVolDLRCompatible_of_tendsto_mapClusterPt hFeller hclus fun Γ f ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hcompat Γ] with i hi
  exact (sub_eq_zero.mpr (hi f)).symm

/-- Existence of an infinite-volume DLR Gibbs measure as a weak-$*$ cluster point of finite-volume
approximating probability measures `μs` along any nontrivial filter `L`. -/
theorem exists_isVolDLRCompatible_and_mapClusterPt
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ Γ, IsMarkovKernel (γ Γ)]
    (hFeller : IsFellerVolKernel γ) {ι : Type*} {L : Filter ι} [L.NeBot]
    (μs : ι → ProbabilityMeasure (∀ k, Ξ k))
    (hcompat : ∀ Γ : Finset I, ∀ᶠ i in L, ∀ (f : C(∀ k, Ξ k, ℝ)),
      ∫ ξ, f ξ ∂(μs i : Measure (∀ k, Ξ k)) =
        ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂(μs i : Measure (∀ k, Ξ k))) :
    ∃ μ : ProbabilityMeasure (∀ k, Ξ k),
      MapClusterPt μ L μs ∧ IsVolDLRCompatible γ (μ : Measure (∀ k, Ξ k)) := by
  obtain ⟨μ, hclus⟩ := exists_mapClusterPt_probabilityMeasure (L := L) μs
  exact ⟨μ, hclus, isVolDLRCompatible_of_mapClusterPt hFeller hclus hcompat⟩

/-- Upper integral bounds for continuous observables pass to weak-$*$ cluster points. -/
theorem clusterPt_integral_le_of_mapClusterPt {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hclus : MapClusterPt μ L μs) (f : C(Ω, ℝ)) {c : ℝ}
    (hle : ∀ᶠ i in L, ∫ x, f x ∂(μs i : Measure Ω) ≤ c) :
    ∫ x, f x ∂(μ : Measure Ω) ≤ c := by
  let F : ProbabilityMeasure Ω → ℝ := fun ν ↦ ∫ x, f x ∂(ν : Measure Ω)
  have hclusF : ClusterPt (F μ) (Filter.map (F ∘ μs) L) :=
    (hclus.continuousAt_comp
      (ProbabilityMeasure.continuous_integral_of_compactSpace f).continuousAt).clusterPt
  have hmem : (F ∘ μs) '' {i | F (μs i) ≤ c} ∈ Filter.map (F ∘ μs) L :=
    Filter.image_mem_map hle
  exact isClosed_Iic.closure_subset_iff.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hi)
    (hclusF.mem_closure_of_mem _ hmem)

/-- Lower integral bounds for continuous observables pass to weak-$*$ cluster points. -/
theorem le_clusterPt_integral_of_mapClusterPt {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hclus : MapClusterPt μ L μs) (f : C(Ω, ℝ)) {c : ℝ}
    (hle : ∀ᶠ i in L, c ≤ ∫ x, f x ∂(μs i : Measure Ω)) :
    c ≤ ∫ x, f x ∂(μ : Measure Ω) := by
  have hneg := clusterPt_integral_le_of_mapClusterPt hclus (-f) (c := -c) <|
    hle.mono fun i hi ↦ by simpa [integral_neg] using neg_le_neg hi
  simpa [integral_neg] using hneg

/-- Upper real-measure bounds on clopen sets pass to weak-$*$ cluster points. -/
theorem clusterPt_measureReal_le_of_isClopen {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hclus : MapClusterPt μ L μs) {E : Set Ω} (hE : IsClopen E) {c : ℝ}
    (hle : ∀ᶠ i in L, (μs i : Measure Ω).real E ≤ c) :
    (μ : Measure Ω).real E ≤ c := by
  let fE : C(Ω, ℝ) := clopenIndicatorContinuousMap hE
  have heval (ν : ProbabilityMeasure Ω) : ∫ x, fE x ∂(ν : Measure Ω) = (ν : Measure Ω).real E := by
    simpa [fE] using integral_indicator_one (μ := (ν : Measure Ω)) hE.isOpen.measurableSet
  rw [← heval μ]
  exact clusterPt_integral_le_of_mapClusterPt hclus fE (hle.mono fun i hi ↦ by rwa [heval])

/-- Lower real-measure bounds on clopen sets pass to weak-$*$ cluster points. -/
theorem le_clusterPt_measureReal_of_isClopen {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hclus : MapClusterPt μ L μs) {E : Set Ω} (hE : IsClopen E) {c : ℝ}
    (hle : ∀ᶠ i in L, c ≤ (μs i : Measure Ω).real E) :
    c ≤ (μ : Measure Ω).real E := by
  let fE : C(Ω, ℝ) := clopenIndicatorContinuousMap hE
  have heval (ν : ProbabilityMeasure Ω) : ∫ x, fE x ∂(ν : Measure Ω) = (ν : Measure Ω).real E := by
    simpa [fE] using integral_indicator_one (μ := (ν : Measure Ω)) hE.isOpen.measurableSet
  rw [← heval μ]
  exact le_clusterPt_integral_of_mapClusterPt hclus fE (hle.mono fun i hi ↦ by rwa [heval])

end WeakStarClusterGibbs

section Witnesses

private noncomputable def maxBoundaryCopyKernel (Γ : Finset ℕ) : Kernel (ℕ → Bool) (ℕ → Bool) where
  toFun ξ := Measure.dirac (fun _ ↦ ξ (Γ.sup id + 1))
  measurable' := Measure.measurable_dirac.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private instance (Γ : Finset ℕ) : IsMarkovKernel (maxBoundaryCopyKernel Γ) where
  isProbabilityMeasure _ := Measure.dirac.isProbabilityMeasure

/-- Positive witness on `ℕ → Bool`: a finite-range boundary-copying specification satisfies
`IsBoundaryOnlyVolKernel` and `IsFellerVolKernel`, and admits two distinct weak-$*$ cluster-point
infinite-volume DLR Gibbs measures (`all-true` and `all-false`). -/
theorem exists_nontrivial_feller_phase_coexistence_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool)) (μ₁ μ₂ : ProbabilityMeasure (ℕ → Bool)),
        (∀ Γ, IsMarkovKernel (γ Γ)) ∧ IsBoundaryOnlyVolKernel γ ∧ IsFellerVolKernel γ ∧
          IsVolDLRCompatible γ (μ₁ : Measure (ℕ → Bool)) ∧
          IsVolDLRCompatible γ (μ₂ : Measure (ℕ → Bool)) ∧
          μ₁ ≠ μ₂ := by
  let γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool) := maxBoundaryCopyKernel
  let μ₁ : ProbabilityMeasure (ℕ → Bool) := ⟨Measure.dirac (fun _ ↦ true), inferInstance⟩
  let μ₂ : ProbabilityMeasure (ℕ → Bool) := ⟨Measure.dirac (fun _ ↦ false), inferInstance⟩
  have hDLR (b : Bool) : IsVolDLRCompatible γ (Measure.dirac (fun _ ↦ b)) := by
    intro Γ g hg _
    have hid : ∀ ξ : ℕ → Bool,
        ∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ) =
          g (spliceConfig Γ (fun _ ↦ ξ (Γ.sup id + 1)) ξ) := fun ξ ↦ by
      simp only [γ, maxBoundaryCopyKernel, Kernel.coe_mk]
      exact integral_dirac' _ _
        (hg.comp ((measurable_uncurry_spliceConfig Γ).comp
          (measurable_id.prodMk measurable_const))).stronglyMeasurable
    simp_rw [hid]
    rw [integral_dirac' g _ hg.stronglyMeasurable,
      integral_dirac' (fun ξ ↦ g (spliceConfig Γ (fun _ ↦ ξ (Γ.sup id + 1)) ξ)) _
        (hg.comp ((measurable_uncurry_spliceConfig Γ).comp
          ((Measurable.of_eval (f := fun (ξ : ℕ → Bool) (_ : ℕ) ↦ ξ (Γ.sup id + 1))
            fun _ ↦ measurable_pi_apply _).prodMk measurable_id))).stronglyMeasurable,
      spliceConfig_self]
  refine ⟨inferInstance, γ, μ₁, μ₂, fun _ ↦ inferInstance, ?_, ?_, hDLR true, hDLR false, ?_⟩
  · intro Γ η ζ heq
    have hnot : Γ.sup id + 1 ∉ Γ := fun hmem ↦
      (Nat.lt_succ_self (Γ.sup id)).not_ge (Finset.le_sup (f := id) hmem)
    simp only [γ, maxBoundaryCopyKernel, Kernel.coe_mk, heq _ hnot]
  · refine isFellerVolKernel_of_finiteDependence fun Γ ↦ ⟨{Γ.sup id + 1}, fun η ζ heq ↦ ?_⟩
    simp only [γ, maxBoundaryCopyKernel, Kernel.coe_mk, heq _ (Finset.mem_singleton_self _)]
  · intro h
    have heq := congrArg (fun ν : ProbabilityMeasure (ℕ → Bool) ↦ (ν : Measure (ℕ → Bool))
      {ξ : ℕ → Bool | ξ 0 = true}) h
    have hE : MeasurableSet {ξ : ℕ → Bool | ξ 0 = true} :=
      (MeasurableSet.singleton true).preimage (measurable_pi_apply 0)
    simp [μ₁, μ₂, Measure.dirac_apply' _ hE] at heq

/-- Negative witness on `ℕ → Bool`: a boundary-only Markov specification determined by the
tail predicate `∀ k ∉ Γ, ξ k = true` fails `IsFellerVolKernel`. -/
theorem exists_nontrivial_boundaryOnly_not_isFellerVolKernel_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool),
        (∀ Γ, IsMarkovKernel (γ Γ)) ∧ IsBoundaryOnlyVolKernel γ ∧ ¬ IsFellerVolKernel γ := by
  classical
  let S (Γ : Finset ℕ) : Set (ℕ → Bool) := ⋂ k : {k : ℕ // k ∉ Γ}, {ξ | ξ k.val = true}
  have hS (Γ : Finset ℕ) : MeasurableSet (S Γ) :=
    MeasurableSet.iInter fun k ↦ (MeasurableSet.singleton true).preimage (measurable_pi_apply k.val)
  let g (Γ : Finset ℕ) : (ℕ → Bool) → (ℕ → Bool) := fun ξ ↦
    if ξ ∈ S Γ then (fun _ ↦ true) else (fun _ ↦ false)
  have hg (Γ : Finset ℕ) : Measurable (g Γ) :=
    Measurable.ite (hS Γ) measurable_const measurable_const
  let γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool) := fun Γ ↦
    { toFun := fun ξ ↦ Measure.dirac (g Γ ξ)
      measurable' := Measure.measurable_dirac.comp (hg Γ) }
  refine ⟨inferInstance, γ, fun Γ ↦ ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩, ?_, ?_⟩
  · intro Γ η ζ heq
    have hmem : η ∈ S Γ ↔ ζ ∈ S Γ := by
      simp only [S, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h k ↦ heq k.val k.property ▸ h k, fun h k ↦ (heq k.val k.property).symm ▸ h k⟩
    simp only [γ, Kernel.coe_mk, g]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hmem.mp h1) h2
    · exact absurd (hmem.mpr h2) h1
    · rfl
  · intro hFeller
    let f : C(ℕ → Bool, ℝ) := ⟨fun ξ ↦ if ξ 0 then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (continuous_apply 0)⟩
    have hcont := hFeller {0} f
    have hval (ξ : ℕ → Bool) :
        ∫ ξ', f (spliceConfig ({0} : Finset ℕ) ξ' ξ) ∂(γ {0} ξ) =
          if ξ ∈ S {0} then (1 : ℝ) else 0 := by
      simp only [γ, Kernel.coe_mk, g]
      split_ifs with h <;> simp [f]
    have hcont_ind : Continuous fun ξ : ℕ → Bool ↦
        if ξ ∈ S ({0} : Finset ℕ) then (1 : ℝ) else 0 := by
      simpa only [funext hval] using hcont
    have hopen : IsOpen (S ({0} : Finset ℕ)) := by
      have hpre : (fun ξ : ℕ → Bool ↦ if ξ ∈ S ({0} : Finset ℕ) then (1 : ℝ) else 0) ⁻¹'
          Set.Ioi (1 / 2 : ℝ) = S {0} := by
        ext ξ
        by_cases hξ : ξ ∈ S {0} <;> simp [hξ]; norm_num
      rw [← hpre]
      exact isOpen_Ioi.preimage hcont_ind
    have ht_mem : (fun _ : ℕ ↦ true) ∈ S ({0} : Finset ℕ) := by simp [S]
    rw [isOpen_pi_iff] at hopen
    obtain ⟨J, t, ht, hJsub⟩ := hopen _ ht_mem
    let m : ℕ := J.sup id + 1
    have hm0 : m ∉ ({0} : Finset ℕ) := by simp [m]
    let ζ : ℕ → Bool := fun k ↦ k != m
    have hζ_mem : ζ ∈ (J : Set ℕ).pi t := fun k hk ↦ by
      have hkne : k ≠ m := ((Nat.lt_succ_self (J.sup id)).trans_le' (Finset.le_sup hk)).ne
      have hkm : (k != m) = true := bne_iff_ne.mpr hkne
      simpa [ζ, hkm] using (ht k hk).2
    have hζ_S : ζ ∈ S ({0} : Finset ℕ) := hJsub hζ_mem
    simp only [S, mem_iInter, mem_ofPred_eq] at hζ_S
    have hfalse := hζ_S ⟨m, hm0⟩
    simp [ζ] at hfalse

/-- Negative witness on `ℕ → Bool`: lower measure bounds fail to transfer across weak-$*$ cluster
points for an open non-closed event `U` (`1 ≤ μs n U` yet `μ U < 1`), and symmetrically upper
measure bounds fail for its closed complement (`μs n Uᶜ ≤ 0` yet `0 < μ Uᶜ`). -/
theorem exists_nontrivial_not_closed_open_clusterPt_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (μs : ℕ → ProbabilityMeasure (ℕ → Bool)) (μ : ProbabilityMeasure (ℕ → Bool))
        (U : Set (ℕ → Bool)),
        IsOpen U ∧ ¬ IsClosed U ∧ MapClusterPt μ atTop μs ∧
          (∀ n, (1 : ℝ) ≤ (μs n : Measure (ℕ → Bool)).real U) ∧
          (μ : Measure (ℕ → Bool)).real U < 1 ∧
          (∀ n, (μs n : Measure (ℕ → Bool)).real Uᶜ ≤ 0) ∧
          (0 : ℝ) < (μ : Measure (ℕ → Bool)).real Uᶜ := by
  let x₀ : ℕ → Bool := fun _ ↦ true
  let x : ℕ → (ℕ → Bool) := fun n k ↦ k != n
  let U : Set (ℕ → Bool) := ({x₀} : Set (ℕ → Bool))ᶜ
  let μs : ℕ → ProbabilityMeasure (ℕ → Bool) := fun n ↦ ⟨Measure.dirac (x n), inferInstance⟩
  let μ : ProbabilityMeasure (ℕ → Bool) := ⟨Measure.dirac x₀, inferInstance⟩
  have hU_open : IsOpen U := isClosed_singleton.isOpen_compl
  have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
    refine tendsto_pi_nhds.mpr fun k ↦ tendsto_const_nhds.congr' ?_
    refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    have hne : k ≠ n := Nat.ne_of_lt hn
    simp [x, x₀, hne]
  have hU_notClosed : ¬ IsClosed U := by
    intro hcl
    have hUc_open : IsOpen ({x₀} : Set (ℕ → Bool)) := by simpa [U] using hcl.isOpen_compl
    have hev : ∀ᶠ n in atTop, x n ∈ ({x₀} : Set (ℕ → Bool)) :=
      hx_tendsto (hUc_open.mem_nhds (Set.mem_singleton x₀))
    obtain ⟨n, hn⟩ := hev.exists
    have hbit := congrFun hn n
    simp [x, x₀] at hbit
  have hμ_tendsto : Tendsto μs atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hcont : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)) :=
      f.continuous.continuousAt.tendsto.comp hx_tendsto
    simpa [μs, μ, integral_dirac' (f : (ℕ → Bool) → ℝ) _
      f.continuous.measurable.stronglyMeasurable] using hcont
  have hx_memU (n : ℕ) : x n ∈ U := by
    intro hmem
    have hbit := congrFun (Set.mem_singleton_iff.mp hmem) n
    simp [x, x₀] at hbit
  refine ⟨inferInstance, μs, μ, U, hU_open, hU_notClosed, hμ_tendsto.mapClusterPt, ?_, ?_, ?_,
      ?_⟩
  · intro n
    have hmeas : MeasurableSet U := hU_open.measurableSet
    simp [μs, Measure.real_def, Measure.dirac_apply' (x n) hmeas, Set.indicator_of_mem (hx_memU n)]
  · simp [μ, Measure.real_def, U]
  · intro n
    have hmeas : MeasurableSet Uᶜ := hU_open.measurableSet.compl
    have hnot : x n ∉ Uᶜ := fun h ↦ h (hx_memU n)
    simp [μs, Measure.real_def, Measure.dirac_apply' (x n) hmeas, Set.indicator_of_notMem hnot]
  · simp [μ, Measure.real_def, U]

end Witnesses

end ProbabilityTheory
