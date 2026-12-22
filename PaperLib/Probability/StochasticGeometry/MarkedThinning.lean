module

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.PointProcess.Poisson.Independence

import TauCeti.Probability.PointProcess.Poisson.Acceptance
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Independent Marking, Random Displacement, Splitting, and Shot-Noise Processes

This module develops kernel marking, Doob's random-displacement translation invariance,
multi-colour splitting, location-dependent `p`-thinning, and nonnegative and real-valued
shot-noise random fields for Poisson random measures, building on `TauCeti`'s point-process
library and `PaperLib.Probability.StochasticGeometry.CampbellMecke`.

## Main declarations

- `MeasureTheory.Measure.map_fst_compProd`,
  `MeasureTheory.Measure.map_snd_compProd`,
  `MeasureTheory.Measure.map_add_prod_eq_left`,
  `MeasureTheory.Measure.map_add_compProd_const_eq_left`: marginal and
  right-invariant convolution identities for composition-product and product measures.
- `TauCeti.Probability.IsPoissonRandomMeasure.map_fst_of_compProd`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_snd_of_compProd`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_add_of_prod`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_add_of_compProd_const`,
  `TauCeti.Probability.IsPoissonRandomMeasure.identDistrib_map_add_map_fst_of_prod`: ground and
  mark projections of kernel-marked Poisson random measures and Doob's displacement invariance on
  measurable additive groups.
- `TauCeti.Probability.IsPoissonRandomMeasure.indepFun_map_fst_restrict`,
  `TauCeti.Probability.IsPoissonRandomMeasure.acceptance_compProd`,
  `TauCeti.Probability.IsPoissonRandomMeasure.colouring_of_compProd`: independent multi-colour
  splitting of kernel-marked Poisson random measures over arbitrary pairwise-disjoint measurable
  families.
- `TauCeti.Probability.IsPoissonRandomMeasure.thinning_of_prod_restrict_Icc`,
  `TauCeti.Probability.IsPoissonRandomMeasure.thinning_of_prod_unitInterval`: location-dependent
  `p`-thinning splitting into independent accepted and rejected Poisson random measures with
  exact pathwise reconstruction on both `X × ℝ` and `X × Set.Icc (0 : ℝ) 1`.
- `ProbabilityTheory.ennrealShotNoise`, `ProbabilityTheory.shotNoise`: nonnegative (`ℝ≥0∞`-valued)
  and real-valued shot-noise random fields indexed by an arbitrary parameter type `Y`.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_expNeg_ennrealShotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_ennrealShotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_integrable_shotNoise_slice`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integrable_shotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_shotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.memLp_two_shotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.covariance_shotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.variance_shotNoise`: Laplace transform, Campbell
  mean, `L²` integrability, covariance, and variance of Poisson shot noise.
- `TauCeti.Probability.exists_poisson_shotNoise_variance_pos_real`,
  `TauCeti.Probability.exists_not_indepFun_overlapping_thinning_real`,
  `TauCeti.Probability.not_poisson_shotNoise_variance_dirac_real`: domain-authentic positive and
  negative witnesses on `ℝ`.

## References

* Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor, *Spatiotemporal Analysis for
  Age of Information in Random Access Networks under Last-Come First-Serve with Replacement
  Protocol*, arXiv:2109.08825 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Deterministic composition-product, section-density, and displacement identities -/

namespace MeasureTheory.Measure

section CompProdMarginals

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]

/-- Pushing an s-finite base measure composed with a Markov kernel forward along `Prod.fst`
recovers the base measure. -/
@[simp]
theorem map_fst_compProd (Λ : Measure X) [SFinite Λ] (κ : Kernel X E) [IsMarkovKernel κ] :
    (Λ ⊗ₘ κ).map Prod.fst = Λ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, ← Measure.fst_apply hs, Measure.fst_compProd]

/-- Pushing `Λ ⊗ₘ κ` forward along `Prod.snd` yields the kernel composition `κ ∘ₘ Λ`. -/
@[simp]
theorem map_snd_compProd (Λ : Measure X) [SFinite Λ] (κ : Kernel X E) [IsSFiniteKernel κ] :
    (Λ ⊗ₘ κ).map Prod.snd = κ ∘ₘ Λ := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, ← Measure.snd_apply hs, Measure.snd_compProd]

end CompProdMarginals

section Displacement

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- Convolving a right-translation-invariant s-finite measure `Λ` on a measurable additive group
with a probability measure `ν` on the right leaves `Λ` invariant. -/
theorem map_add_prod_eq_left (Λ ν : Measure G) [SFinite Λ] [IsAddRightInvariant Λ]
    [IsProbabilityMeasure ν] :
    (Λ.prod ν).map (fun p : G × G ↦ p.1 + p.2) = Λ := by
  ext A hA
  rw [map_apply measurable_add hA, prod_apply_symm (measurable_add hA)]
  have hsec (v : G) :
      Λ ((fun x ↦ (x, v)) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' A)) = Λ A := by
    change Λ ((fun x ↦ x + v) ⁻¹' A) = Λ A
    exact measure_preimage_add_right Λ v A
  simp_rw [hsec]
  simp

/-- Semidirect-product formulation of right-invariant displacement invariance for a constant
probability kernel `Kernel.const G ν`. -/
theorem map_add_compProd_const_eq_left (Λ ν : Measure G) [SFinite Λ] [IsAddRightInvariant Λ]
    [IsProbabilityMeasure ν] :
    (Λ ⊗ₘ Kernel.const G ν).map (fun p : G × G ↦ p.1 + p.2) = Λ := by
  rw [compProd_const, map_add_prod_eq_left]

end Displacement

end MeasureTheory.Measure

/-! ### Independent marking, random displacement, colouring, and `p`-thinning -/

namespace TauCeti.Probability

section MarkingAndDisplacement

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} {Λ : Measure X} {κ : Kernel X E} {M : Ω → Measure (X × E)}

/-- **Ground projection of a kernel-marked Poisson random measure.** If `M` has intensity
`Λ ⊗ₘ κ` for an s-finite base measure `Λ` and a Markov kernel `κ`, then projecting `M` onto `X`
yields a Poisson random measure with intensity `Λ`. -/
theorem IsPoissonRandomMeasure.map_fst_of_compProd [SFinite Λ] [IsMarkovKernel κ]
    (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ κ)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map Prod.fst) Λ := by
  simpa only [Measure.map_fst_compProd] using hM.map measurable_fst

/-- **Mark projection of a kernel-marked Poisson random measure.** If `M` has intensity `Λ ⊗ₘ κ`
for an s-finite base measure `Λ` and an s-finite kernel `κ`, then projecting `M` onto `E` yields
a Poisson random measure with intensity `κ ∘ₘ Λ`. -/
theorem IsPoissonRandomMeasure.map_snd_of_compProd [SFinite Λ] [IsSFiniteKernel κ]
    (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ κ)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map Prod.snd) (κ ∘ₘ Λ) := by
  simpa only [Measure.map_snd_compProd] using hM.map measurable_snd

end MarkingAndDisplacement

section DoobDisplacement

variable {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  {P : Measure Ω} {Λ ν : Measure G} {M : Ω → Measure (G × G)}

/-- **Doob's displacement invariance theorem.** On a measurable additive group `G` with a
right-translation-invariant s-finite measure `Λ` and a probability measure `ν`, pushing a Poisson
random measure of intensity `Λ.prod ν` forward along `(x, v) ↦ x + v` yields a Poisson random
measure with intensity `Λ`. -/
theorem IsPoissonRandomMeasure.map_add_of_prod [SFinite Λ] [Measure.IsAddRightInvariant Λ]
    [IsProbabilityMeasure ν] (hM : IsPoissonRandomMeasure P M (Λ.prod ν)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map (fun p : G × G ↦ p.1 + p.2)) Λ := by
  simpa only [Measure.map_add_prod_eq_left] using hM.map measurable_add

/-- **Doob's displacement invariance** for a Poisson random measure with semidirect-product
intensity `Λ ⊗ₘ Kernel.const G ν`. -/
theorem IsPoissonRandomMeasure.map_add_of_compProd_const [SFinite Λ] [Measure.IsAddRightInvariant Λ]
    [IsProbabilityMeasure ν] (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ Kernel.const G ν)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map (fun p : G × G ↦ p.1 + p.2)) Λ := by
  rw [Measure.compProd_const] at hM
  exact hM.map_add_of_prod

/-- For any right-invariant s-finite ground intensity `Λ`, the randomly displaced process
`(M ω).map (fun p ↦ p.1 + p.2)` has the same law as the undisplaced ground process
`(M ω).map Prod.fst`. -/
theorem IsPoissonRandomMeasure.identDistrib_map_add_map_fst_of_prod
    [SFinite Λ] [Measure.IsAddRightInvariant Λ] [IsProbabilityMeasure ν]
    (hM : IsPoissonRandomMeasure P M (Λ.prod ν)) :
    IdentDistrib (fun ω ↦ (M ω).map (fun p : G × G ↦ p.1 + p.2))
      (fun ω ↦ (M ω).map Prod.fst) P P := by
  have hfst : IsPoissonRandomMeasure P (fun ω ↦ (M ω).map Prod.fst) Λ := by
    rw [← Measure.compProd_const] at hM
    exact hM.map_fst_of_compProd
  exact hM.map_add_of_prod.identDistrib hfst

end DoobDisplacement

section ColouringAndThinning

variable {Ω X E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} {Λ : Measure X} {κ : Kernel X E} {M : Ω → Measure (X × E)}

/-- Projecting restrictions of a Poisson random measure on `X × E` to two disjoint measurable
subsets onto `X` yields independent random measures. -/
theorem IsPoissonRandomMeasure.indepFun_map_fst_restrict {μ : Measure (X × E)}
    (hM : IsPoissonRandomMeasure P M μ) {s t : Set (X × E)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    IndepFun (fun ω ↦ ((M ω).restrict s).map Prod.fst)
      (fun ω ↦ ((M ω).restrict t).map Prod.fst) P :=
  (hM.indepFun_restrict hs ht hst).comp
    (Measure.measurable_map Prod.fst measurable_fst)
    (Measure.measurable_map Prod.fst measurable_fst)

/-- Projecting the restriction of a kernel-marked Poisson random measure `M` (with intensity
`Λ ⊗ₘ κ`) to a measurable region `A` onto `X` produces a Poisson random measure with intensity
`Λ.withDensity (fun x ↦ κ x (Prod.mk x ⁻¹' A))`. -/
theorem IsPoissonRandomMeasure.acceptance_compProd [SFinite Λ] [IsSFiniteKernel κ]
    (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ κ)) {A : Set (X × E)} (hA : MeasurableSet A) :
    IsPoissonRandomMeasure P (fun ω ↦ ((M ω).restrict A).map Prod.fst)
      (Λ.withDensity fun x ↦ κ x (Prod.mk x ⁻¹' A)) := by
  simpa only [Measure.map_fst_restrict_compProd_eq_withDensity Λ κ hA] using
    (hM.restrict hA).map measurable_fst

/-- **Independent Poisson colouring theorem.** For any pairwise-disjoint measurable family
`A : ι → Set (X × E)` (of arbitrary cardinality), the ground-projected restrictions
`ω ↦ ((M ω).restrict (A i)).map Prod.fst` are mutually independent Poisson random measures on `X`
with intensities `Λ.withDensity (fun x ↦ κ x (Prod.mk x ⁻¹' A i))`. -/
theorem IsPoissonRandomMeasure.colouring_of_compProd [SFinite Λ] [IsSFiniteKernel κ]
    (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ κ)) {A : ι → Set (X × E)}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ ((M ω).restrict (A i)).map Prod.fst) P ∧
      ∀ i, IsPoissonRandomMeasure P (fun ω ↦ ((M ω).restrict (A i)).map Prod.fst)
        (Λ.withDensity fun x ↦ κ x (Prod.mk x ⁻¹' A i)) :=
  ⟨hM.iIndepFun_map_fst_restrict hA hd, fun i ↦ hM.acceptance_compProd (hA i)⟩

private lemma restrict_Icc_zero_one_Iic {r : ℝ} (hr1 : r ≤ 1) :
    ((volume : Measure ℝ).restrict (Icc 0 1)) (Iic r) = ENNReal.ofReal r := by
  have hinter : Iic r ∩ Icc (0 : ℝ) 1 = Icc 0 r := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨hur, hu0, _⟩ ↦ ⟨hu0, hur⟩, fun ⟨hu0, hur⟩ ↦ ⟨hur, hu0, hur.trans hr1⟩⟩
  rw [Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero]

private lemma restrict_Icc_zero_one_Ioi {r : ℝ} (hr0 : 0 ≤ r) :
    ((volume : Measure ℝ).restrict (Icc 0 1)) (Ioi r) = ENNReal.ofReal (1 - r) := by
  have hinter : Ioi r ∩ Icc (0 : ℝ) 1 = Ioc r 1 := by
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨hru, _, hu1⟩ ↦ ⟨hru, hu1⟩, fun ⟨hru, hu1⟩ ↦ ⟨hru, hr0.trans hru.le, hu1⟩⟩
  rw [Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc]

/-- **Location-dependent `p`-thinning splitting on `X × ℝ`.** Let `p : X → ℝ` be measurable with
`0 ≤ p x ≤ 1` and let `M` be a Poisson random measure on `X × ℝ` with intensity
`Λ.prod ((volume : Measure ℝ).restrict (Icc 0 1))`. Splitting along `{q | q.2 ≤ p q.1}` and
`{q | p q.1 < q.2}` produces independent accepted and rejected Poisson random measures on `X`
with densities `p` and `1 - p` whose pathwise sum recovers `(M ω).map Prod.fst`. -/
theorem IsPoissonRandomMeasure.thinning_of_prod_restrict_Icc
    {M : Ω → Measure (X × ℝ)}
    (hM : IsPoissonRandomMeasure P M (Λ.prod ((volume : Measure ℝ).restrict (Icc 0 1))))
    {p : X → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    let Nacc : Ω → Measure X := fun ω ↦ ((M ω).restrict {q | q.2 ≤ p q.1}).map Prod.fst
    let Nrej : Ω → Measure X := fun ω ↦ ((M ω).restrict {q | p q.1 < q.2}).map Prod.fst
    IndepFun Nacc Nrej P ∧
      IsPoissonRandomMeasure P Nacc (Λ.withDensity fun x ↦ ENNReal.ofReal (p x)) ∧
      IsPoissonRandomMeasure P Nrej (Λ.withDensity fun x ↦ ENNReal.ofReal (1 - p x)) ∧
      ∀ ω, Nacc ω + Nrej ω = (M ω).map Prod.fst := by
  have hAacc : MeasurableSet {q : X × ℝ | q.2 ≤ p q.1} :=
    measurableSet_le measurable_snd (hp.comp measurable_fst)
  have hArej : MeasurableSet {q : X × ℝ | p q.1 < q.2} :=
    measurableSet_lt (hp.comp measurable_fst) measurable_snd
  have hdisj : Disjoint {q : X × ℝ | q.2 ≤ p q.1} {q : X × ℝ | p q.1 < q.2} :=
    Set.disjoint_left.mpr fun _ (hle : _ ≤ _) (hlt : _ < _) ↦ not_lt_of_ge hle hlt
  have hunion : {q : X × ℝ | q.2 ≤ p q.1} ∪ {q : X × ℝ | p q.1 < q.2} = univ := by
    ext q; simp [le_or_gt]
  refine ⟨hM.indepFun_map_fst_restrict hAacc hArej hdisj, ?_, ?_, fun ω ↦ ?_⟩
  · have hsec (x : X) :
        ((volume : Measure ℝ).restrict (Icc 0 1)) (Prod.mk x ⁻¹' {q : X × ℝ | q.2 ≤ p q.1}) =
          ENNReal.ofReal (p x) :=
      restrict_Icc_zero_one_Iic (hp1 x)
    simpa only [hsec] using hM.acceptance hAacc
  · have hsec (x : X) :
        ((volume : Measure ℝ).restrict (Icc 0 1)) (Prod.mk x ⁻¹' {q : X × ℝ | p q.1 < q.2}) =
          ENNReal.ofReal (1 - p x) :=
      restrict_Icc_zero_one_Ioi (hp0 x)
    simpa only [hsec] using hM.acceptance hArej
  · rw [← Measure.map_add _ _ measurable_fst,
      ← Measure.restrict_union hdisj hArej, hunion, Measure.restrict_univ]

/-- **Location-dependent `p`-thinning splitting on `X × Icc (0 : ℝ) 1`.** Directly on the mark
space `Icc (0 : ℝ) 1` equipped with restricted Lebesgue measure `volume`, splitting along
`Aacc = {q | (q.2 : ℝ) ≤ (p q.1 : ℝ)}` and `Arej = Aaccᶜ` yields independent Poisson random
measures with densities `p` and `1 - p` summing everywhere to `(M ω).map Prod.fst`. -/
theorem IsPoissonRandomMeasure.thinning_of_prod_unitInterval
    {M : Ω → Measure (X × Icc (0 : ℝ) 1)}
    (hM : IsPoissonRandomMeasure P M (Λ.prod (volume : Measure (Icc (0 : ℝ) 1))))
    {p : X → Icc (0 : ℝ) 1} (hp : Measurable p) :
    let Aacc : Set (X × Icc (0 : ℝ) 1) := {q | (q.2 : ℝ) ≤ (p q.1 : ℝ)}
    let Nacc : Ω → Measure X := fun ω ↦ ((M ω).restrict Aacc).map Prod.fst
    let Nrej : Ω → Measure X := fun ω ↦ ((M ω).restrict Aaccᶜ).map Prod.fst
    IndepFun Nacc Nrej P ∧
      IsPoissonRandomMeasure P Nacc (Λ.withDensity fun x ↦ ENNReal.ofReal (p x : ℝ)) ∧
      IsPoissonRandomMeasure P Nrej (Λ.withDensity fun x ↦ ENNReal.ofReal (1 - (p x : ℝ))) ∧
      ∀ ω, Nacc ω + Nrej ω = (M ω).map Prod.fst := by
  let Aacc : Set (X × Icc (0 : ℝ) 1) := {q | (q.2 : ℝ) ≤ (p q.1 : ℝ)}
  have hAacc : MeasurableSet Aacc :=
    measurableSet_le (measurable_subtypeVal.comp measurable_snd)
      (measurable_subtypeVal.comp (hp.comp measurable_fst))
  have hdisj : Disjoint Aacc Aaccᶜ := disjoint_compl_right
  have hmap_vol : (volume : Measure (Icc (0 : ℝ) 1)).map Subtype.val =
      (volume : Measure ℝ).restrict (Icc 0 1) :=
    unitInterval.measurePreserving_subtypeVal.map_eq
  refine ⟨hM.indepFun_map_fst_restrict hAacc hAacc.compl hdisj, ?_, ?_, fun ω ↦ ?_⟩
  · have hsec (x : X) :
        (volume : Measure (Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' Aacc) =
          ENNReal.ofReal (p x : ℝ) := by
      have hpre : Prod.mk x ⁻¹' Aacc = Subtype.val ⁻¹' Iic (p x : ℝ) := rfl
      rw [hpre, ← Measure.map_apply measurable_subtypeVal measurableSet_Iic, hmap_vol]
      exact restrict_Icc_zero_one_Iic (p x).property.2
    simpa only [hsec] using hM.acceptance hAacc
  · have hsec (x : X) :
        (volume : Measure (Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' Aaccᶜ) =
          ENNReal.ofReal (1 - (p x : ℝ)) := by
      have hpre : Prod.mk x ⁻¹' Aaccᶜ = Subtype.val ⁻¹' Ioi (p x : ℝ) := by
        ext u; simp [Aacc]
      rw [hpre, ← Measure.map_apply measurable_subtypeVal measurableSet_Ioi, hmap_vol]
      exact restrict_Icc_zero_one_Ioi (p x).property.1
    simpa only [hsec] using hM.acceptance hAacc.compl
  · rw [← Measure.map_add _ _ measurable_fst,
      ← Measure.restrict_union hdisj hAacc.compl, union_compl_self, Measure.restrict_univ]

end ColouringAndThinning

end TauCeti.Probability

/-! ### Nonnegative and real-valued shot-noise random fields -/

namespace ProbabilityTheory

section ShotNoiseDefs

variable {Ω X Y : Type*} [MeasurableSpace X]

/-- The **nonnegative shot-noise random field** `S_h(ω, y) = ∫⁻ x, h x y ∂N ω` associated to a
random measure `N : Ω → Measure X` and an `ℝ≥0∞`-valued kernel `h : X → Y → ℝ≥0∞`. -/
def ennrealShotNoise (N : Ω → Measure X) (h : X → Y → ℝ≥0∞) (ω : Ω) (y : Y) : ℝ≥0∞ :=
  ∫⁻ x, h x y ∂N ω

/-- Defining equation for `ProbabilityTheory.ennrealShotNoise`. -/
theorem ennrealShotNoise_def (N : Ω → Measure X) (h : X → Y → ℝ≥0∞) (ω : Ω) (y : Y) :
    ennrealShotNoise N h ω y = ∫⁻ x, h x y ∂N ω := (rfl)

/-- The nonnegative shot-noise field driven by the zero random measure vanishes identically. -/
@[simp, grind =]
theorem ennrealShotNoise_zero_measure (h : X → Y → ℝ≥0∞) (ω : Ω) (y : Y) :
    ennrealShotNoise (fun _ ↦ (0 : Measure X)) h ω y = 0 := by
  simp [ennrealShotNoise_def]

/-- The nonnegative shot-noise field of the zero response kernel vanishes identically. -/
@[simp, grind =]
theorem ennrealShotNoise_zero_kernel (N : Ω → Measure X) (ω : Ω) (y : Y) :
    ennrealShotNoise N 0 ω y = 0 := by
  simp [ennrealShotNoise_def]

/-- Additivity of `ennrealShotNoise` with respect to superposition of driving random measures. -/
@[simp]
theorem ennrealShotNoise_add_measure (N₁ N₂ : Ω → Measure X) (h : X → Y → ℝ≥0∞) (ω : Ω) (y : Y) :
    ennrealShotNoise (fun ω' ↦ N₁ ω' + N₂ ω') h ω y =
      ennrealShotNoise N₁ h ω y + ennrealShotNoise N₂ h ω y :=
  lintegral_add_measure _ (N₁ ω) (N₂ ω)

/-- Nonnegative scalar homogeneity of `ennrealShotNoise` for a measurable kernel slice. -/
theorem ennrealShotNoise_const_mul (N : Ω → Measure X) {h : X → Y → ℝ≥0∞} {y : Y}
    (hh : Measurable fun x ↦ h x y) (c : ℝ≥0∞) (ω : Ω) :
    ennrealShotNoise N (fun x y' ↦ c * h x y') ω y = c * ennrealShotNoise N h ω y :=
  lintegral_const_mul c hh

/-- Evaluation of `ennrealShotNoise` driven by a random Dirac measure at a measurable kernel
slice. -/
@[simp]
theorem ennrealShotNoise_dirac (Z : Ω → X) {h : X → Y → ℝ≥0∞} {y : Y}
    (hh : Measurable fun x ↦ h x y) (ω : Ω) :
    ennrealShotNoise (fun ω' ↦ Measure.dirac (Z ω')) h ω y = h (Z ω) y :=
  lintegral_dirac' (Z ω) hh

/-- Slice measurability of `ω ↦ ennrealShotNoise N h ω y` whenever `N` and `x ↦ h x y` are
measurable. -/
@[fun_prop]
theorem measurable_ennrealShotNoise [MeasurableSpace Ω] {N : Ω → Measure X} (hN : Measurable N)
    {h : X → Y → ℝ≥0∞} {y : Y} (hh : Measurable fun x ↦ h x y) :
    Measurable fun ω ↦ ennrealShotNoise N h ω y :=
  (Measure.measurable_lintegral hh).comp hN

/-- The **real shot-noise random field** `S_h(ω, y) = ∫ x, h x y ∂N ω` associated to a random
measure `N : Ω → Measure X` and a real-valued kernel `h : X → Y → ℝ`. -/
def shotNoise (N : Ω → Measure X) (h : X → Y → ℝ) (ω : Ω) (y : Y) : ℝ :=
  ∫ x, h x y ∂N ω

/-- Defining equation for `ProbabilityTheory.shotNoise`. -/
theorem shotNoise_def (N : Ω → Measure X) (h : X → Y → ℝ) (ω : Ω) (y : Y) :
    shotNoise N h ω y = ∫ x, h x y ∂N ω := (rfl)

/-- The real shot-noise field driven by the zero random measure vanishes identically. -/
@[simp, grind =]
theorem shotNoise_zero_measure (h : X → Y → ℝ) (ω : Ω) (y : Y) :
    shotNoise (fun _ ↦ (0 : Measure X)) h ω y = 0 := by
  simp [shotNoise_def]

/-- The real shot-noise field of the zero response kernel vanishes identically. -/
@[simp, grind =]
theorem shotNoise_zero_kernel (N : Ω → Measure X) (ω : Ω) (y : Y) :
    shotNoise N 0 ω y = 0 := by
  simp [shotNoise_def]

/-- Scalar homogeneity of `shotNoise` in the real-valued response kernel. -/
@[simp]
theorem shotNoise_const_mul (N : Ω → Measure X) (h : X → Y → ℝ) (c : ℝ) (ω : Ω) (y : Y) :
    shotNoise N (fun x y' ↦ c * h x y') ω y = c * shotNoise N h ω y :=
  integral_const_mul c _

/-- Negating the response kernel negates the real shot-noise field. -/
@[simp]
theorem shotNoise_neg (N : Ω → Measure X) (h : X → Y → ℝ) (ω : Ω) (y : Y) :
    shotNoise N (fun x y' ↦ -h x y') ω y = -shotNoise N h ω y :=
  integral_neg _

/-- Additivity of `shotNoise` in the driving random measure for integrable slices. -/
theorem shotNoise_add_measure {N₁ N₂ : Ω → Measure X} {h : X → Y → ℝ} {ω : Ω} {y : Y}
    (h₁ : Integrable (fun x ↦ h x y) (N₁ ω)) (h₂ : Integrable (fun x ↦ h x y) (N₂ ω)) :
    shotNoise (fun ω' ↦ N₁ ω' + N₂ ω') h ω y =
      shotNoise N₁ h ω y + shotNoise N₂ h ω y :=
  integral_add_measure h₁ h₂

/-- Evaluation of `shotNoise` driven by a random Dirac measure at a strongly measurable kernel
slice. -/
@[simp]
theorem shotNoise_dirac (Z : Ω → X) {h : X → Y → ℝ} {y : Y}
    (hh : StronglyMeasurable fun x ↦ h x y) (ω : Ω) :
    shotNoise (fun ω' ↦ Measure.dirac (Z ω')) h ω y = h (Z ω) y :=
  integral_dirac' (fun x ↦ h x y) (Z ω) hh

end ShotNoiseDefs

end ProbabilityTheory

/-! ### Laplace transform, Campbell mean, and covariance of Poisson shot noise -/

namespace TauCeti.Probability

section ShotNoiseMoments

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Laplace transform of nonnegative Poisson shot noise** (general `t : ℝ≥0∞`, including
`t = 0` under `0 * ∞ = 0` and `t = ∞`). -/
theorem IsPoissonRandomMeasure.lintegral_expNeg_ennrealShotNoise
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ≥0∞} {y : Y}
    (hh : Measurable fun x ↦ h x y) (t : ℝ≥0∞) :
    ∫⁻ ω, (ENNReal.expNeg (t * ennrealShotNoise N h ω y) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (t * h x y) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
  have hscale (ω : Ω) : t * ennrealShotNoise N h ω y = ∫⁻ x, t * h x y ∂N ω :=
    (lintegral_const_mul t hh).symm
  simp_rw [hscale]
  rw [← Measure.laplaceFunctional_def, hp.laplaceFunctional_eq_expNeg (hh.const_mul t)]

/-- **Campbell mean for nonnegative Poisson shot noise.** -/
theorem IsPoissonRandomMeasure.lintegral_ennrealShotNoise
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ≥0∞} {y : Y}
    (hh : Measurable fun x ↦ h x y) :
    ∫⁻ ω, ennrealShotNoise N h ω y ∂P = ∫⁻ x, h x y ∂Λ :=
  hp.lintegral_lintegral_eq hh

/-- Almost-sure sample-path integrability of a `Λ`-integrable real shot-noise slice `x ↦ h x y`. -/
theorem IsPoissonRandomMeasure.ae_integrable_shotNoise_slice
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ} {y : Y}
    (hh : Measurable fun x ↦ h x y) (hint : Integrable (fun x ↦ h x y) Λ) :
    ∀ᵐ ω ∂P, Integrable (fun x ↦ h x y) (N ω) :=
  hp.ae_integrable hh hint

/-- `L¹(P)` integrability of the real Poisson shot-noise field `ω ↦ shotNoise N h ω y`. -/
theorem IsPoissonRandomMeasure.integrable_shotNoise
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ} {y : Y}
    (hh : Measurable fun x ↦ h x y) (hint : Integrable (fun x ↦ h x y) Λ) :
    Integrable (fun ω ↦ shotNoise N h ω y) P :=
  hp.integrable_integral hh hint

/-- **Campbell mean for real-valued Poisson shot noise.** -/
theorem IsPoissonRandomMeasure.integral_shotNoise
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ} {y : Y}
    (hh : Measurable fun x ↦ h x y) (hint : Integrable (fun x ↦ h x y) Λ) :
    ∫ ω, shotNoise N h ω y ∂P = ∫ x, h x y ∂Λ :=
  hp.integral_integral_eq hh hint

/-- **`L²(P)` membership of real Poisson shot noise** under sigma-finite intensity `Λ` and
`h(·, y) ∈ L¹(Λ) ∩ L²(Λ)`. -/
theorem IsPoissonRandomMeasure.memLp_two_shotNoise [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ} {y : Y}
    (hh : Measurable fun x ↦ h x y) (hint : Integrable (fun x ↦ h x y) Λ)
    (hint2 : Integrable (fun x ↦ h x y ^ 2) Λ) :
    MemLp (fun ω ↦ shotNoise N h ω y) 2 P :=
  hp.memLp_two_integral hh hint hint2

/-- **Covariance formula for real-valued Poisson shot noise.** Under sigma-finite intensity `Λ`,
if `h(·, y₁), h(·, y₂) ∈ L¹(Λ) ∩ L²(Λ)`, then
`cov[S_h(·, y₁), S_h(·, y₂); P] = ∫ x, h x y₁ * h x y₂ ∂Λ`. -/
theorem IsPoissonRandomMeasure.covariance_shotNoise [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ} {y₁ y₂ : Y}
    (hh₁ : Measurable fun x ↦ h x y₁) (hh₂ : Measurable fun x ↦ h x y₂)
    (hi₁ : Integrable (fun x ↦ h x y₁) Λ) (hi₂ : Integrable (fun x ↦ h x y₂) Λ)
    (hi2₁ : Integrable (fun x ↦ h x y₁ ^ 2) Λ) (hi2₂ : Integrable (fun x ↦ h x y₂ ^ 2) Λ) :
    cov[fun ω ↦ shotNoise N h ω y₁, fun ω ↦ shotNoise N h ω y₂; P] =
      ∫ x, h x y₁ * h x y₂ ∂Λ :=
  hp.covariance_integral hh₁ hh₂ hi₁ hi₂ hi2₁ hi2₂

/-- **Variance formula for real-valued Poisson shot noise.** Under sigma-finite intensity `Λ`,
if `h(·, y) ∈ L¹(Λ) ∩ L²(Λ)`, then `Var[S_h(·, y); P] = ∫ x, h x y ^ 2 ∂Λ`. -/
theorem IsPoissonRandomMeasure.variance_shotNoise [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ} {y : Y}
    (hh : Measurable fun x ↦ h x y) (hi : Integrable (fun x ↦ h x y) Λ)
    (hi2 : Integrable (fun x ↦ h x y ^ 2) Λ) :
    Var[fun ω ↦ shotNoise N h ω y; P] = ∫ x, h x y ^ 2 ∂Λ :=
  hp.variance_integral hh hi hi2

end ShotNoiseMoments

/-! ### Domain-authentic positive and negative witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: for a standard homogeneous Poisson random measure on `ℝ` and the
moving-window indicator kernel `h(x, y) = 1_{[y, y + 1]}(x)`, the shot-noise field at `y = 0`
lies in `L²` and has strictly positive finite variance `1`. -/
theorem exists_poisson_shotNoise_variance_pos_real :
    ∃ (P : Measure (Measure ℝ)) (h : ℝ → ℝ → ℝ),
      IsPoissonRandomMeasure P id (volume : Measure ℝ) ∧
      MemLp (fun ω ↦ shotNoise id h ω 0) 2 P ∧
      Var[fun ω ↦ shotNoise id h ω 0; P] = 1 ∧
      0 < Var[fun ω ↦ shotNoise id h ω 0; P] := by
  let h : ℝ → ℝ → ℝ := fun x y ↦ (Icc y (y + 1)).indicator (fun _ ↦ (1 : ℝ)) x
  have hp := isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  have hh0 : Measurable fun x : ℝ ↦ h x 0 :=
    measurable_const.indicator measurableSet_Icc
  have hint : Integrable (fun x : ℝ ↦ h x 0) (volume : Measure ℝ) := by
    refine (integrableOn_const (hs := ?_) (hC := by simp)).integrable_indicator measurableSet_Icc
    rw [Real.volume_Icc]
    simp
  have hsq_eq : (fun x : ℝ ↦ h x 0 ^ 2) = fun x ↦ h x 0 := by
    ext x
    dsimp [h]
    by_cases hx : x ∈ Icc (0 : ℝ) (0 + 1)
    · rw [indicator_of_mem hx]; norm_num
    · rw [indicator_of_notMem hx]; norm_num
  have hint2 : Integrable (fun x : ℝ ↦ h x 0 ^ 2) (volume : Measure ℝ) := hsq_eq ▸ hint
  have hval : ∫ x : ℝ, h x 0 ^ 2 ∂(volume : Measure ℝ) = 1 := by
    rw [hsq_eq]
    dsimp [h]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
      Real.volume_Icc]
    norm_num
  refine ⟨(volume : Measure ℝ).poissonLaw, h, hp, hp.memLp_two_shotNoise hh0 hint hint2, ?_, ?_⟩
  · rw [hp.variance_shotNoise hh0 hint hint2, hval]
  · rw [hp.variance_shotNoise hh0 hint hint2, hval]
    exact zero_lt_one

/-- Negative witness on `ℝ` (necessity of disjointness in Poisson colouring/thinning): for a
standard unit-rate Poisson random measure on `ℝ`, restricting to the overlapping measurable sets
`[0, 1]` and `[0, 2]` fails `IndepFun`. -/
theorem exists_not_indepFun_overlapping_thinning_real :
    ∃ (P : Measure (Measure ℝ)) (A₁ A₂ : Set ℝ),
      IsPoissonRandomMeasure P id (volume : Measure ℝ) ∧
      MeasurableSet A₁ ∧ MeasurableSet A₂ ∧
      ¬ IndepFun (fun ω : Measure ℝ ↦ ω.restrict A₁) (fun ω : Measure ℝ ↦ ω.restrict A₂) P := by
  let P : Measure (Measure ℝ) := (volume : Measure ℝ).poissonLaw
  have hp : IsPoissonRandomMeasure P id (volume : Measure ℝ) :=
    isPoissonRandomMeasure_poissonLaw _
  let := hp.isProbabilityMeasure
  refine ⟨P, Icc 0 1, Icc 0 2, hp, measurableSet_Icc, measurableSet_Icc, fun hind ↦ ?_⟩
  have hind_eval : IndepFun (fun ω : Measure ℝ ↦ (ω.restrict (Icc 0 1)) (Icc 0 1))
      (fun ω : Measure ℝ ↦ (ω.restrict (Icc 0 2)) (Icc 0 1)) P :=
    hind.comp (Measure.measurable_coe measurableSet_Icc)
      (Measure.measurable_coe measurableSet_Icc)
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc_right (by norm_num)
  have hsame : (fun ω : Measure ℝ ↦ (ω.restrict (Icc 0 2)) (Icc 0 1)) =
      fun ω : Measure ℝ ↦ ω (Icc 0 1) := by
    ext ω; rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub]
  have hsame1 : (fun ω : Measure ℝ ↦ (ω.restrict (Icc 0 1)) (Icc 0 1)) =
      fun ω : Measure ℝ ↦ ω (Icc 0 1) := by
    ext ω; rw [Measure.restrict_apply measurableSet_Icc, inter_self]
  rw [hsame, hsame1] at hind_eval
  have hind_set := hind_eval.measure_inter_preimage_eq_mul
    (s := {(0 : ℝ≥0∞)}) (t := {(0 : ℝ≥0∞)})
    (measurableSet_singleton 0) (measurableSet_singleton 0)
  rw [inter_self] at hind_set
  have hp0 : P ((fun ω : Measure ℝ ↦ ω (Icc 0 1)) ⁻¹' {(0 : ℝ≥0∞)}) =
      (ENNReal.expNeg 1 : ℝ≥0∞) := by
    have hpre : (fun ω : Measure ℝ ↦ ω (Icc 0 1)) ⁻¹' {(0 : ℝ≥0∞)} =
        {ω : Measure ℝ | id ω (Icc 0 1) = 0} := rfl
    rw [hpre, ← Measure.voidProb_def, hp.voidProb_eq measurableSet_Icc, Real.volume_Icc]
    simp
  rw [hp0] at hind_set
  have hne0 : (ENNReal.expNeg 1 : ℝ≥0∞) ≠ 0 := by simp
  have hlt1 : (ENNReal.expNeg 1 : ℝ≥0∞) < 1 := ENNReal.expNeg_lt_one one_ne_zero
  have hone : (ENNReal.expNeg 1 : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_left hne0 (ne_top_of_lt hlt1)).mp hind_set.symm
  exact hlt1.ne hone

/-- Negative witness on `ℝ` (necessity of the Poisson hypothesis in the shot-noise variance
formula): the deterministic single-atom random measure `δ_{δ_0}` on `ℝ` has mean measure `δ_0`,
yet for `h(x, y) = 1` its shot-noise variance vanishes (`0 ≠ 1 = ∫ h(x, 0)^2 ∂δ_0`). -/
theorem not_poisson_shotNoise_variance_dirac_real :
    let P : Measure (Measure ℝ) := Measure.dirac (Measure.dirac (0 : ℝ))
    let Λ : Measure ℝ := Measure.dirac (0 : ℝ)
    let h : ℝ → Unit → ℝ := fun _ _ ↦ 1
    P.bind id = Λ ∧
      Var[fun ω ↦ shotNoise id h ω (); P] = 0 ∧
      ∫ x, h x () ^ 2 ∂Λ = 1 ∧
      Var[fun ω ↦ shotNoise id h ω (); P] ≠ ∫ x, h x () ^ 2 ∂Λ := by
  let P : Measure (Measure ℝ) := Measure.dirac (Measure.dirac (0 : ℝ))
  let Λ : Measure ℝ := Measure.dirac (0 : ℝ)
  let h : ℝ → Unit → ℝ := fun _ _ ↦ 1
  have hae : (fun ω : Measure ℝ ↦ shotNoise id h ω ()) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    rw [EventuallyEq, ae_dirac_iff]
    · simp [shotNoise_def, h]
    · have hm : Measurable fun ω : Measure ℝ ↦ shotNoise id h ω () := by
        have heq : (fun ω : Measure ℝ ↦ shotNoise id h ω ()) = fun ω ↦ (ω univ).toReal := by
          ext ω; simp [shotNoise_def, h, Measure.real]
        rw [heq]
        exact (Measure.measurable_coe MeasurableSet.univ).ennreal_toReal
      exact measurableSet_eq_fun hm measurable_const
  have hvar : Var[fun ω ↦ shotNoise id h ω (); P] = 0 := by
    rw [variance_congr hae]
    have hconst : (fun _ : Measure ℝ ↦ (1 : ℝ)) = fun ω : Measure ℝ ↦ (0 : ℝ) + 1 := by
      ext; ring
    rw [hconst, variance_add_const aestronglyMeasurable_const 1]
    exact variance_zero P
  have hint : ∫ x, h x () ^ 2 ∂Λ = 1 := by simp [Λ, h]
  exact ⟨Measure.dirac_bind measurable_id _, hvar, hint, by rw [hvar, hint]; exact zero_ne_one⟩

end Witnesses

end TauCeti.Probability
