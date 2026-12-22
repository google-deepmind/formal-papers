module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation

/-!
# Skorokhod Representation Theorem on Polish Spaces

This module provides the sequential Polish-space Skorokhod representation API on `[0, 1)` and
abstract probability spaces, together with weak-convergence equivalences and concrete Dirac
witnesses, delegating the core representation, converse, and counterexample constructions to the
canonical hub `PaperLib.Probability.WeakConvergence.SkorokhodRepresentation`:

1. **Unit-interval probability space and single-law quantization**: Lebesgue measure restricted to
   `[0, 1) ⊆ ℝ` is a probability measure, and every Borel probability measure `P` on a Polish
   space `X` is the pushforward law of a Borel-measurable map `Y : ℝ → X` under
   `volume.restrict (Set.Ico 0 1)`.
2. **Skorokhod's representation theorem**: for any sequence `Ps : ℕ → ProbabilityMeasure X`
   converging weakly to `P : ProbabilityMeasure X` on a Polish Borel space `X`, there exist
   Borel-measurable maps `Ys : ℕ → ℝ → X` and `Y : ℝ → X` whose pushforward laws under
   `volume.restrict (Set.Ico 0 1)` are `Ps n` and `P` and which satisfy `Ys n ω → Y ω` for
   `volume.restrict (Set.Ico 0 1)`-almost every `ω`, yielding in particular an abstract common
   probability space representation.
3. **Converse and equivalence characterization**: almost-sure convergence of coupled random
   elements along any countably generated filter implies weak convergence of their laws, making
   weak convergence of sequences of Borel probability measures on a Polish space equivalent to the
   existence of an almost-surely convergent coupling.
4. **Concrete Dirac witnesses**: explicit convergent and non-convergent point-mass sequences on
   `ℝ` illustrating non-degenerate applicability and sharpness of weak convergence.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one`:
  `volume.restrict (Set.Ico (0 : ℝ) 1)` is a probability measure.
* `MeasureTheory.ProbabilityMeasure.exists_measurable_map_volume_restrict_Ico_eq`: every Borel
  probability measure on a Polish space is a measurable pushforward of
  `volume.restrict (Set.Ico (0 : ℝ) 1)`.
* `MeasureTheory.ProbabilityMeasure.exists_ae_tendsto_of_tendsto`: Skorokhod's representation
  theorem realized concretely on `(ℝ, volume.restrict (Set.Ico (0 : ℝ) 1))`.
* `MeasureTheory.ProbabilityMeasure.exists_skorokhod_representation`: Skorokhod's representation
  theorem on an abstract probability space `(Ω, μ)`.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_ae_tendsto_map`: almost-sure convergence of coupled
  random elements along a countably generated filter implies weak convergence of their laws.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_exists_ae_tendsto_Ico`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_exists_skorokhod_representation`: equivalence
  between sequential weak convergence and almost-surely convergent couplings on Polish Borel
  spaces.
* `MeasureTheory.ProbabilityMeasure.exists_ae_tendsto_dirac_inv_succ`,
  `MeasureTheory.ProbabilityMeasure.not_exists_skorokhod_representation_alternating`: concrete
  convergent and non-convergent Dirac sequence witnesses on `ℝ`.

## References

* A. V. Skorokhod, *Limit Theorems for Stochastic Processes*, Theory Probab. Appl. 1 (1956),
  261–290, DOI:10.1137/1101022.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  DOI:10.1002/9780470316962.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI:10.1007/978-3-030-61871-1.
* Yan Ru Pei, *Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz
  gases*, arXiv:2609.28503 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure

/-- Lebesgue measure restricted to the half-open unit interval `[0, 1) ⊆ ℝ` is a probability
measure. -/
theorem isProbabilityMeasure_volume_restrict_Ico_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- **Skorokhod's Representation Theorem on `[0, 1)`**: if a sequence `Ps` of Borel probability
measures on a Polish space `X` converges weakly to `P`, then there exist Borel-measurable maps
`Ys : ℕ → ℝ → X` and `Y : ℝ → X` whose pushforward laws under
`volume.restrict (Set.Ico (0 : ℝ) 1)` equal `Ps n` and `P` and which converge almost surely on
`[0, 1)` to `Y`. -/
theorem exists_ae_tendsto_of_tendsto {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ps : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X}
    (hlim : Tendsto Ps atTop (𝓝 P)) :
    ∃ (Ys : ℕ → ℝ → X) (Y : ℝ → X),
      (∀ n, Measurable (Ys n)) ∧ Measurable Y ∧
      (∀ n, (volume.restrict (Set.Ico (0 : ℝ) 1)).map (Ys n) = (Ps n : Measure X)) ∧
      (volume.restrict (Set.Ico (0 : ℝ) 1)).map Y = (P : Measure X) ∧
      ∀ᵐ ω ∂volume.restrict (Set.Ico (0 : ℝ) 1), Tendsto (fun n ↦ Ys n ω) atTop (𝓝 (Y ω)) :=
  exists_measurable_ae_tendsto_of_tendsto hlim

/-- Every Borel probability measure `P` on a Polish space `X` arises as the pushforward of
Lebesgue measure restricted to `[0, 1) ⊆ ℝ` along a Borel-measurable map `Y : ℝ → X`. -/
theorem exists_measurable_map_volume_restrict_Ico_eq {X : Type u} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (P : ProbabilityMeasure X) :
    ∃ Y : ℝ → X, Measurable Y ∧
      (volume.restrict (Set.Ico (0 : ℝ) 1)).map Y = (P : Measure X) := by
  obtain ⟨_, Y, -, hY, -, hmap, -⟩ :=
    exists_ae_tendsto_of_tendsto (Ps := fun _ ↦ P) (P := P) tendsto_const_nhds
  exact ⟨Y, hY, hmap⟩

/-- **Skorokhod's Representation Theorem**: if a sequence `Ps` of Borel probability measures on a
Polish space `X` converges weakly to `P`, then there exist a probability space `(Ω, μ)` and
measurable maps `Ys : ℕ → Ω → X` and `Y : Ω → X` with pushforward laws `Ps n` and `P` such that
`Ys n ω → Y ω` for `μ`-almost every `ω`. -/
theorem exists_skorokhod_representation {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ps : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X}
    (hlim : Tendsto Ps atTop (𝓝 P)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Ys : ℕ → Ω → X) (Y : Ω → X),
      (∀ n, Measurable (Ys n)) ∧ Measurable Y ∧
      (∀ n, μ.map (Ys n) = (Ps n : Measure X)) ∧
      μ.map Y = (P : Measure X) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Ys n ω) atTop (𝓝 (Y ω)) := by
  obtain ⟨Ys, Y, hYs, hY, hmap_n, hmap, hae⟩ := exists_ae_tendsto_of_tendsto hlim
  exact ⟨ℝ, inferInstance, volume.restrict (Set.Ico (0 : ℝ) 1),
    isProbabilityMeasure_volume_restrict_Ico_zero_one, Ys, Y, hYs, hY, hmap_n, hmap, hae⟩

/-- Almost-sure convergence of coupled random elements along a countably generated filter implies
weak convergence of their pushforward probability measures. -/
theorem tendsto_of_ae_tendsto_map {X : Type u} {Ω : Type v} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Ps : ι → ProbabilityMeasure X}
    {P : ProbabilityMeasure X} {Ys : ι → Ω → X} {Y : Ω → X} (hYs : ∀ i, AEMeasurable (Ys i) μ)
    (hY : AEMeasurable Y μ) (hlaw_n : ∀ i, μ.map (Ys i) = (Ps i : Measure X))
    (hlaw : μ.map Y = (P : Measure X)) (hae : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ Ys i ω) l (𝓝 (Y ω))) :
    Tendsto Ps l (𝓝 P) :=
  PaperLib.Probability.tendsto_of_ae_tendsto_map hYs hY hlaw_n hlaw hae

/-- Sequential weak convergence of Borel probability measures on a Polish space is equivalent to
the existence of an almost-surely convergent measurable representation on
`(ℝ, volume.restrict (Set.Ico (0 : ℝ) 1))`. -/
theorem tendsto_iff_exists_ae_tendsto_Ico {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ps : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X} :
    Tendsto Ps atTop (𝓝 P) ↔
      ∃ (Ys : ℕ → ℝ → X) (Y : ℝ → X),
        (∀ n, Measurable (Ys n)) ∧ Measurable Y ∧
        (∀ n, (volume.restrict (Set.Ico (0 : ℝ) 1)).map (Ys n) = (Ps n : Measure X)) ∧
        (volume.restrict (Set.Ico (0 : ℝ) 1)).map Y = (P : Measure X) ∧
        ∀ᵐ ω ∂volume.restrict (Set.Ico (0 : ℝ) 1), Tendsto (fun n ↦ Ys n ω) atTop (𝓝 (Y ω)) :=
  PaperLib.Probability.tendsto_iff_exists_measurable_ae_tendsto_Ico

/-- Sequential weak convergence of Borel probability measures on a Polish space is equivalent to
the existence of an almost-surely convergent measurable coupling on a common probability space. -/
theorem tendsto_iff_exists_skorokhod_representation {X : Type u} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {Ps : ℕ → ProbabilityMeasure X}
    {P : ProbabilityMeasure X} :
    Tendsto Ps atTop (𝓝 P) ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (Ys : ℕ → Ω → X) (Y : Ω → X),
        (∀ n, Measurable (Ys n)) ∧ Measurable Y ∧
        (∀ n, μ.map (Ys n) = (Ps n : Measure X)) ∧
        μ.map Y = (P : Measure X) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Ys n ω) atTop (𝓝 (Y ω)) := by
  refine ⟨exists_skorokhod_representation, ?_⟩
  rintro ⟨Ω, _, μ, _, Ys, Y, hYs, hY, hmap_n, hmap, hae⟩
  exact tendsto_of_ae_tendsto_map (fun n ↦ (hYs n).aemeasurable) hY.aemeasurable hmap_n hmap hae

/-! ### Concrete convergent and non-convergent Dirac witnesses on `ℝ` -/

/-- Concrete Skorokhod representation witness on `ℝ` for the sequence of distinct point masses
`δ_{1/(n+1)}` converging weakly to `δ_0`. -/
theorem exists_ae_tendsto_dirac_inv_succ :
    ∃ (Ps : ℕ → ProbabilityMeasure ℝ) (P : ProbabilityMeasure ℝ) (Ys : ℕ → ℝ → ℝ) (Y : ℝ → ℝ),
      (∀ n, Ps n ≠ P) ∧
      (∀ n, (Ps n : Measure ℝ) = Measure.dirac (1 / ((n : ℝ) + 1))) ∧
      (P : Measure ℝ) = Measure.dirac (0 : ℝ) ∧
      (∀ n, Measurable (Ys n)) ∧ Measurable Y ∧
      (∀ n, (volume.restrict (Set.Ico (0 : ℝ) 1)).map (Ys n) = (Ps n : Measure ℝ)) ∧
      (volume.restrict (Set.Ico (0 : ℝ) 1)).map Y = (P : Measure ℝ) ∧
      ∀ᵐ ω ∂volume.restrict (Set.Ico (0 : ℝ) 1), Tendsto (fun n ↦ Ys n ω) atTop (𝓝 (Y ω)) := by
  let Ps : ℕ → ProbabilityMeasure ℝ := fun n ↦
    (Measure.dirac (1 / ((n : ℝ) + 1))).toProbabilityMeasure
  let P : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
  have hne : ∀ n, Ps n ≠ P := by
    intro n heq
    have hval := congr_arg (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ) {(0 : ℝ)}) heq
    have hpos : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    simp [Ps, P, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)),
      Pi.single_eq_of_ne hpos] at hval
  have hlim_pt : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto Ps atTop (𝓝 P) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
    intro f
    have hmf : Measurable (fun ω : ℝ ↦ (f ω : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp f.continuous).measurable
    simp_rw [Ps, P, Measure.coe_toProbabilityMeasure, lintegral_dirac' _ hmf]
    exact (ENNReal.continuous_coe.tendsto _).comp ((f.continuous.tendsto 0).comp hlim_pt)
  obtain ⟨Ys, Y, hYs, hY, hmap_n, hmap, hae⟩ := exists_ae_tendsto_of_tendsto hlim
  exact ⟨Ps, P, Ys, Y, hne, fun n ↦ rfl, rfl, hYs, hY, hmap_n, hmap, hae⟩

/-- Hypothesis-sharpness witness on `ℝ`: the tight alternating point-mass sequence `δ_0, δ_1,
δ_0, δ_1, ...` fails weak convergence and admits no almost-surely convergent coupling on any
probability space `(Ω : Type v)`. -/
theorem not_exists_skorokhod_representation_alternating :
    ¬ ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Ys : ℕ → Ω → ℝ) (Y : Ω → ℝ),
      (∀ n, Measurable (Ys n)) ∧ Measurable Y ∧
      (∀ n, μ.map (Ys n) = Measure.dirac (if Even n then (0 : ℝ) else 1)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Ys n ω) atTop (𝓝 (Y ω)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    (Measure.dirac (if Even n then (0 : ℝ) else 1)).toProbabilityMeasure
  have hμs (n : ℕ) : (μs n : Measure ℝ) =
      if Even n then Measure.dirac 0 else Measure.dirac 1 := by
    by_cases hn : Even n <;> simp [μs, hn]
  have hnot := (ProbabilityTheory.not_exists_ae_tendsto_coupling_of_alternating_dirac.{v} μs hμs).2
  rintro ⟨Ω, _, μ, hμ, Ys, Y, hYs, hY, hmap, hae⟩
  exact hnot ⟨Ω, inferInstance, μ, hμ, Ys, Y, hYs, hY, fun n ↦ by simpa [μs] using hmap n, hae⟩

end MeasureTheory.ProbabilityMeasure
