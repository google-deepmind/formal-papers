module

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Neyman–Scott Poisson Cluster Processes: Measurable Realization and Pathwise Integrality

This module constructs Neyman–Scott Poisson cluster processes and marked cluster processes on
measurable additive groups (under standard Lean axioms), proves joint Giry–Borel measurability of
finite-measure sections and cluster shift maps, establishes the canonical realization law
`(Λp.prod νd.poissonLaw).poissonLaw`, proves the first-moment Campbell intensity identity,
establishes almost-sure pathwise integrality and local finiteness on finite-dimensional real inner
product spaces, and provides positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.MeasureTheory.Measure.measurable_measure_section_of_lt_top`: joint Giry–Borel
  measurability of truncated product-section masses
  `(x, μ) ↦ if μ Set.univ < ∞ then μ {y | (x, y) ∈ S} else 0`.
- `PaperLib.ProbabilityTheory.clusterShiftMap`,
  `PaperLib.ProbabilityTheory.clusterShiftMap_def`,
  `PaperLib.ProbabilityTheory.clusterShiftMap_of_lt_top`,
  `PaperLib.ProbabilityTheory.clusterShiftMap_of_not_lt_top`,
  `PaperLib.ProbabilityTheory.clusterShiftMap_apply_of_lt_top`,
  `PaperLib.ProbabilityTheory.lintegral_clusterShiftMap_of_lt_top`,
  `PaperLib.ProbabilityTheory.measurable_clusterShiftMap`,
  `PaperLib.MeasureTheory.Measure.IsIntegerValued.clusterShiftMap`: measurable cluster pushforward
  map truncated outside finite-mass daughter configurations.
- `PaperLib.ProbabilityTheory.clusterPointMap`, `PaperLib.ProbabilityTheory.clusterMarkedMap`,
  `PaperLib.ProbabilityTheory.neymanScottProcess`,
  `PaperLib.ProbabilityTheory.neymanScottMarkedProcess`,
  `PaperLib.ProbabilityTheory.measurable_neymanScottProcess`,
  `PaperLib.ProbabilityTheory.measurable_neymanScottMarkedProcess`,
  `PaperLib.ProbabilityTheory.neymanScottProcess_apply`,
  `PaperLib.ProbabilityTheory.neymanScottMarkedProcess_apply`,
  `PaperLib.ProbabilityTheory.lintegral_neymanScottProcess`,
  `PaperLib.ProbabilityTheory.lintegral_neymanScottMarkedProcess`,
  `PaperLib.ProbabilityTheory.map_fst_neymanScottMarkedProcess`: unmarked and parent-marked
  Neyman–Scott cluster processes, Giry measurability, and integration formulas.
- `PaperLib.ProbabilityTheory.neymanScottGermIntensity`,
  `PaperLib.ProbabilityTheory.neymanScottLaw`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasureNeymanScottLaw`,
  `PaperLib.ProbabilityTheory.isPoissonRandomMeasure_neymanScottLaw`: canonical germ–cluster
  intensity `Λp.prod νd.poissonLaw` and its Poisson realization law.
- `PaperLib.ProbabilityTheory.IsPoissonRandomMeasure.lintegral_neymanScottProcess`,
  `PaperLib.ProbabilityTheory.IsPoissonRandomMeasure.lintegral_neymanScottMarkedProcess`,
  `PaperLib.ProbabilityTheory.IsPoissonRandomMeasure.lintegral_neymanScottProcess_apply`,
  and in `PaperLib.ProbabilityTheory.IsPoissonRandomMeasure`:
  `lintegral_neymanScottProcess_apply_smul_volume`, `ae_isLocallyFiniteMeasure_neymanScottProcess`,
  `ae_isIntegerValued_neymanScottProcess`:
  first-moment Campbell identities, homogeneous intensity formula, and almost-sure local
  finiteness and pathwise integrality.
- `PaperLib.ProbabilityTheory.IsPoissonRandomMeasure.ae_neymanScottProcess_eq_zero`,
  `PaperLib.ProbabilityTheory.neymanScottLaw_unitDisk_witness_euclidean`,
  `PaperLib.ProbabilityTheory.neymanScottProcess_zero_intensity_witness_euclidean`: positive and
  negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* S. N. Chiu, D. Stoyan, W. S. Kendall, and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd edition, Wiley, 2013, doi:10.1002/9781118658222.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd edition, Springer, 2007, doi:10.1007/978-0-387-49835-5.
* O. Kallenberg, *Characterization and convergence of random measures and point processes*,
  Z. Wahrsch. Verw. Gebiete 27 (1973), 9–21, doi:10.1007/bf00736004.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2017,
  doi:10.1017/9781316104477.
* J. Neyman and E. L. Scott, *Statistical approach to problems of cosmology*, J. R. Stat. Soc.
  Ser. B 20 (1958), 1–43, doi:10.1111/j.2517-6161.1958.tb00272.x.
* Kaushlendra Pandey, Abhishek Gupta, *On the Coverage Performance of Boolean-Poisson Cluster
  Models for Wireless Sensor Networks*, arXiv:2001.11920 (2020) (source licensed under CC0 1.0).

## Tags

Neyman-Scott process, Poisson cluster process, Giry measurability, Campbell theorem, stochastic
geometry
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Joint Giry–Borel measurability of finite-measure sections -/

namespace PaperLib.MeasureTheory.Measure

section SectionMeasurability

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For measurable spaces `X` and `Y` and any measurable set `S : Set (X × Y)`, the map
`p : X × Measure Y ↦ if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ S} else 0` is jointly
Giry–Borel measurable. -/
theorem measurable_measure_section_of_lt_top {S : Set (X × Y)} (hS : MeasurableSet S) :
    Measurable fun p : X × Measure Y ↦
      if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ S} else 0 := by
  let E : Set (X × Measure Y) := {p | p.2 Set.univ < ∞}
  have hE : MeasurableSet E :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd)
      measurable_const
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp
  | basic S hS =>
    rcases hS with ⟨A, hA, B, hB, rfl⟩
    have hAB : MeasurableSet (E ∩ {p : X × Measure Y | p.1 ∈ A}) :=
      hE.inter (hA.preimage measurable_fst)
    have heq : (fun p : X × Measure Y ↦
        if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ A ×ˢ B} else 0) =
        (E ∩ {p : X × Measure Y | p.1 ∈ A}).indicator (fun p ↦ p.2 B) := by
      ext ⟨x, μ⟩
      by_cases hlt : μ Set.univ < ∞ <;> by_cases hx : x ∈ A <;>
        simp [E, hlt, hx]
    rw [heq]
    exact ((Measure.measurable_coe hB).comp measurable_snd).indicator hAB
  | compl S hSm ih =>
    have heq : (fun p : X × Measure Y ↦
        if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ Sᶜ} else 0) =
        fun p : X × Measure Y ↦
          E.indicator (fun p ↦ p.2 Set.univ) p -
            (if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ S} else 0) := by
      ext ⟨x, μ⟩
      by_cases hlt : μ Set.univ < ∞
      · have hsec : MeasurableSet {y : Y | (x, y) ∈ S} := measurable_prodMk_left hSm
        have hcompl : {y : Y | (x, y) ∈ Sᶜ} = {y : Y | (x, y) ∈ S}ᶜ := rfl
        simp only [E, mem_ofPred_eq, hlt, ↓reduceIte, indicator_of_mem, hcompl]
        exact measure_compl hsec (ne_top_of_le_ne_top hlt.ne (measure_mono (subset_univ _)))
      · simp [E, hlt]
    rw [heq]
    exact (((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd).indicator hE).sub ih
  | iUnion f hfd hfm ih =>
    have heq : (fun p : X × Measure Y ↦
        if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ ⋃ n, f n} else 0) =
        fun p : X × Measure Y ↦
          ∑' n, if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ f n} else 0 := by
      ext ⟨x, μ⟩
      by_cases hlt : μ Set.univ < ∞
      · simp only [hlt, ↓reduceIte]
        have hunion : {y : Y | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y : Y | (x, y) ∈ f n} := by
          ext y; simp
        have hdisj : Pairwise (Disjoint on fun n ↦ {y : Y | (x, y) ∈ f n}) :=
          fun _ _ hmn ↦ (hfd hmn).preimage (Prod.mk x)
        rw [hunion, measure_iUnion hdisj fun n ↦ measurable_prodMk_left (hfm n)]
      · simp [hlt]
    rw [heq]
    exact Measurable.tsum ih

end SectionMeasurability

end PaperLib.MeasureTheory.Measure

/-! ### Cluster shift map and Giry measurability -/

namespace PaperLib.ProbabilityTheory

section ClusterShiftMap

variable {X Y Z : Type*}

/-- Maps a pair `(x, μ) : X × Measure Y` to `μ.map (fun y ↦ φ (x, y))` when `μ Set.univ < ∞`,
and to `0` otherwise. -/
def clusterShiftMap [MeasurableSpace Y] [MeasurableSpace Z]
    (φ : X × Y → Z) (p : X × Measure Y) : Measure Z :=
  if p.2 Set.univ < ∞ then p.2.map (fun y ↦ φ (p.1, y)) else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.clusterShiftMap`. -/
theorem clusterShiftMap_def [MeasurableSpace Y] [MeasurableSpace Z]
    (φ : X × Y → Z) (p : X × Measure Y) :
    clusterShiftMap φ p =
      if p.2 Set.univ < ∞ then p.2.map (fun y ↦ φ (p.1, y)) else 0 := (rfl)

/-- When `p.2` has finite total mass, `clusterShiftMap φ p` equals
`p.2.map (fun y ↦ φ (p.1, y))`. -/
@[simp, grind =]
theorem clusterShiftMap_of_lt_top [MeasurableSpace Y] [MeasurableSpace Z]
    (φ : X × Y → Z) {p : X × Measure Y} (hp : p.2 Set.univ < ∞) :
    clusterShiftMap φ p = p.2.map (fun y ↦ φ (p.1, y)) := by
  simp [clusterShiftMap_def, hp]

/-- When `p.2` has infinite total mass, `clusterShiftMap φ p` vanishes. -/
@[simp, grind =]
theorem clusterShiftMap_of_not_lt_top [MeasurableSpace Y] [MeasurableSpace Z]
    (φ : X × Y → Z) {p : X × Measure Y} (hp : ¬ p.2 Set.univ < ∞) :
    clusterShiftMap φ p = 0 := by
  simp [clusterShiftMap_def, hp]

/-- Evaluation of `clusterShiftMap φ p` on a measurable set when `p.2` has finite total mass. -/
theorem clusterShiftMap_apply_of_lt_top [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {φ : X × Y → Z} (hφ : Measurable φ)
    {p : X × Measure Y} (hp : p.2 Set.univ < ∞) {A : Set Z} (hA : MeasurableSet A) :
    clusterShiftMap φ p A = p.2 ((fun y ↦ φ (p.1, y)) ⁻¹' A) := by
  have hcomp : Measurable fun y ↦ φ (p.1, y) := hφ.comp measurable_prodMk_left
  rw [clusterShiftMap_of_lt_top φ hp, Measure.map_apply hcomp hA]

/-- Lebesgue integral against `clusterShiftMap φ p` when `p.2` has finite total mass. -/
theorem lintegral_clusterShiftMap_of_lt_top [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {φ : X × Y → Z} (hφ : Measurable φ)
    {p : X × Measure Y} (hp : p.2 Set.univ < ∞) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂clusterShiftMap φ p = ∫⁻ y, f (φ (p.1, y)) ∂p.2 := by
  have hcomp : Measurable fun y ↦ φ (p.1, y) := hφ.comp measurable_prodMk_left
  rw [clusterShiftMap_of_lt_top φ hp, lintegral_map hf hcomp]

/-- Joint Giry–Borel measurability of `clusterShiftMap φ` whenever `φ : X × Y → Z` is jointly
measurable. -/
@[fun_prop]
theorem measurable_clusterShiftMap [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {φ : X × Y → Z} (hφ : Measurable φ) :
    Measurable (clusterShiftMap φ) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun p : X × Measure Y ↦ clusterShiftMap φ p A) =
      fun p : X × Measure Y ↦
        if p.2 Set.univ < ∞ then p.2 {y | (p.1, y) ∈ φ ⁻¹' A} else 0 := by
    ext ⟨x, μ⟩
    by_cases hlt : μ Set.univ < ∞
    · rw [clusterShiftMap_apply_of_lt_top hφ hlt hA]
      simp [hlt]
      rfl
    · simp [hlt]
  rw [heq]
  exact PaperLib.MeasureTheory.Measure.measurable_measure_section_of_lt_top (hA.preimage hφ)

end ClusterShiftMap

end PaperLib.ProbabilityTheory

namespace PaperLib.MeasureTheory.Measure

/-- If `p.2` is integer-valued, then `PaperLib.ProbabilityTheory.clusterShiftMap φ p` is
integer-valued. -/
theorem IsIntegerValued.clusterShiftMap {X Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (φ : X × Y → Z) {p : X × Measure Y} (hp : p.2.IsIntegerValued) :
    (PaperLib.ProbabilityTheory.clusterShiftMap φ p).IsIntegerValued := by
  by_cases hlt : p.2 Set.univ < ∞
  · rw [PaperLib.ProbabilityTheory.clusterShiftMap_of_lt_top φ hlt]
    exact hp.map
  · rw [PaperLib.ProbabilityTheory.clusterShiftMap_of_not_lt_top φ hlt]
    exact Measure.isIntegerValued_zero

end PaperLib.MeasureTheory.Measure

/-! ### Neyman–Scott cluster process, marked cluster process, and canonical law -/

namespace PaperLib.ProbabilityTheory

section ClusterProcesses

variable {Ω E : Type*} [AddCommGroup E] [MeasurableSpace E]

/-- Shifts a finite daughter configuration `p.2` by its parent location `p.1` via
`(x, y) ↦ x + y`, returning `0` when `p.2 Set.univ = ∞`. -/
def clusterPointMap (p : E × Measure E) : Measure E :=
  clusterShiftMap (fun q : E × E ↦ q.1 + q.2) p

/-- Defining equation for `PaperLib.ProbabilityTheory.clusterPointMap`. -/
theorem clusterPointMap_def (p : E × Measure E) :
    clusterPointMap p = clusterShiftMap (fun q : E × E ↦ q.1 + q.2) p := (rfl)

/-- When `p.2` has finite total mass, `clusterPointMap p` is `p.2.map (fun y ↦ p.1 + y)`. -/
@[simp, grind =]
theorem clusterPointMap_of_lt_top {p : E × Measure E} (hp : p.2 Set.univ < ∞) :
    clusterPointMap p = p.2.map (fun y ↦ p.1 + y) :=
  clusterShiftMap_of_lt_top _ hp

/-- When `p.2` has infinite total mass, `clusterPointMap p` vanishes. -/
@[simp, grind =]
theorem clusterPointMap_of_not_lt_top {p : E × Measure E} (hp : ¬ p.2 Set.univ < ∞) :
    clusterPointMap p = 0 :=
  clusterShiftMap_of_not_lt_top _ hp

/-- Joint Giry–Borel measurability of `clusterPointMap` on a measurable additive group. -/
@[fun_prop]
theorem measurable_clusterPointMap [MeasurableAdd₂ E] :
    Measurable (clusterPointMap : E × Measure E → Measure E) :=
  measurable_clusterShiftMap measurable_add

/-- Maps a parent–daughter pair `(x, μ)` with finite daughter mass to the marked point measure
`μ.map (fun y ↦ (x + y, x))` pairing each offspring point with its parent location, and to `0`
when `μ Set.univ = ∞`. -/
def clusterMarkedMap (p : E × Measure E) : Measure (E × E) :=
  clusterShiftMap (fun q : E × E ↦ (q.1 + q.2, q.1)) p

/-- Defining equation for `PaperLib.ProbabilityTheory.clusterMarkedMap`. -/
theorem clusterMarkedMap_def (p : E × Measure E) :
    clusterMarkedMap p = clusterShiftMap (fun q : E × E ↦ (q.1 + q.2, q.1)) p := (rfl)

/-- When `p.2` has finite total mass, `clusterMarkedMap p` is
`p.2.map (fun y ↦ (p.1 + y, p.1))`. -/
@[simp, grind =]
theorem clusterMarkedMap_of_lt_top {p : E × Measure E} (hp : p.2 Set.univ < ∞) :
    clusterMarkedMap p = p.2.map (fun y ↦ (p.1 + y, p.1)) :=
  clusterShiftMap_of_lt_top _ hp

/-- When `p.2` has infinite total mass, `clusterMarkedMap p` vanishes. -/
@[simp, grind =]
theorem clusterMarkedMap_of_not_lt_top {p : E × Measure E} (hp : ¬ p.2 Set.univ < ∞) :
    clusterMarkedMap p = 0 :=
  clusterShiftMap_of_not_lt_top _ hp

/-- Joint Giry–Borel measurability of `clusterMarkedMap` on a measurable additive group. -/
@[fun_prop]
theorem measurable_clusterMarkedMap [MeasurableAdd₂ E] :
    Measurable (clusterMarkedMap : E × Measure E → Measure (E × E)) :=
  measurable_clusterShiftMap (measurable_add.prodMk measurable_fst)

/-- Projecting the marked cluster `clusterMarkedMap p` onto its first coordinate recovers
`clusterPointMap p`. -/
@[simp]
theorem map_fst_clusterMarkedMap [MeasurableAdd₂ E] (p : E × Measure E) :
    (clusterMarkedMap p).map Prod.fst = clusterPointMap p := by
  by_cases hp : p.2 Set.univ < ∞
  · have hcomp : Measurable fun y : E ↦ (p.1 + y, p.1) :=
      (measurable_add.prodMk measurable_fst).comp measurable_prodMk_left
    rw [clusterMarkedMap_of_lt_top hp, clusterPointMap_of_lt_top hp,
      Measure.map_map measurable_fst hcomp]
    rfl
  · simp [clusterMarkedMap_of_not_lt_top hp, clusterPointMap_of_not_lt_top hp]

/-- The Neyman–Scott cluster point process `(M ω).bind clusterPointMap` generated by a random
germ–cluster configuration `M : Ω → Measure (E × Measure E)`. -/
def neymanScottProcess (M : Ω → Measure (E × Measure E)) (ω : Ω) : Measure E :=
  (M ω).bind clusterPointMap

/-- Defining equation for `PaperLib.ProbabilityTheory.neymanScottProcess`. -/
theorem neymanScottProcess_def (M : Ω → Measure (E × Measure E)) (ω : Ω) :
    neymanScottProcess M ω = (M ω).bind clusterPointMap := (rfl)

/-- The marked Neyman–Scott cluster process `(M ω).bind clusterMarkedMap` recording each offspring
point together with its parent center. -/
def neymanScottMarkedProcess (M : Ω → Measure (E × Measure E)) (ω : Ω) : Measure (E × E) :=
  (M ω).bind clusterMarkedMap

/-- Defining equation for `PaperLib.ProbabilityTheory.neymanScottMarkedProcess`. -/
theorem neymanScottMarkedProcess_def (M : Ω → Measure (E × Measure E)) (ω : Ω) :
    neymanScottMarkedProcess M ω = (M ω).bind clusterMarkedMap := (rfl)

/-- Measurability of `neymanScottProcess M` whenever `M` is Giry-measurable. -/
@[fun_prop]
theorem measurable_neymanScottProcess [MeasurableSpace Ω] [MeasurableAdd₂ E]
    {M : Ω → Measure (E × Measure E)} (hM : Measurable M) :
    Measurable (neymanScottProcess M) :=
  (Measure.measurable_bind' measurable_clusterPointMap).comp hM

/-- Measurability of `neymanScottMarkedProcess M` whenever `M` is Giry-measurable. -/
@[fun_prop]
theorem measurable_neymanScottMarkedProcess [MeasurableSpace Ω] [MeasurableAdd₂ E]
    {M : Ω → Measure (E × Measure E)} (hM : Measurable M) :
    Measurable (neymanScottMarkedProcess M) :=
  (Measure.measurable_bind' measurable_clusterMarkedMap).comp hM

/-- Evaluation of `neymanScottProcess M ω` on a measurable set `A : Set E`. -/
@[simp, grind =]
theorem neymanScottProcess_apply [MeasurableAdd₂ E]
    (M : Ω → Measure (E × Measure E)) (ω : Ω) {A : Set E} (hA : MeasurableSet A) :
    neymanScottProcess M ω A = ∫⁻ p : E × Measure E, clusterPointMap p A ∂M ω :=
  Measure.bind_apply hA measurable_clusterPointMap.aemeasurable

/-- Evaluation of `neymanScottMarkedProcess M ω` on a measurable set `A : Set (E × E)`. -/
@[simp, grind =]
theorem neymanScottMarkedProcess_apply [MeasurableAdd₂ E]
    (M : Ω → Measure (E × Measure E)) (ω : Ω) {A : Set (E × E)} (hA : MeasurableSet A) :
    neymanScottMarkedProcess M ω A = ∫⁻ p : E × Measure E, clusterMarkedMap p A ∂M ω :=
  Measure.bind_apply hA measurable_clusterMarkedMap.aemeasurable

/-- Lebesgue integral of a nonnegative measurable function against `neymanScottProcess M ω`. -/
theorem lintegral_neymanScottProcess [MeasurableAdd₂ E]
    (M : Ω → Measure (E × Measure E)) (ω : Ω) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂neymanScottProcess M ω =
      ∫⁻ p : E × Measure E, ∫⁻ z, f z ∂clusterPointMap p ∂M ω :=
  Measure.lintegral_bind measurable_clusterPointMap.aemeasurable hf.aemeasurable

/-- Lebesgue integral of a nonnegative measurable function against
`neymanScottMarkedProcess M ω`. -/
theorem lintegral_neymanScottMarkedProcess [MeasurableAdd₂ E]
    (M : Ω → Measure (E × Measure E)) (ω : Ω) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂neymanScottMarkedProcess M ω =
      ∫⁻ p : E × Measure E, ∫⁻ z, f z ∂clusterMarkedMap p ∂M ω :=
  Measure.lintegral_bind measurable_clusterMarkedMap.aemeasurable hf.aemeasurable

/-- Pushing the marked Neyman–Scott cluster process forward along `Prod.fst` recovers the
unmarked Neyman–Scott cluster process pathwise. -/
@[simp]
theorem map_fst_neymanScottMarkedProcess [MeasurableAdd₂ E]
    (M : Ω → Measure (E × Measure E)) (ω : Ω) :
    (neymanScottMarkedProcess M ω).map Prod.fst = neymanScottProcess M ω := by
  rw [neymanScottMarkedProcess_def, neymanScottProcess_def,
    Measure.map_bind measurable_clusterMarkedMap.aemeasurable measurable_fst.aemeasurable]
  simp

end ClusterProcesses

section CanonicalLaw

variable {E : Type*} [MeasurableSpace E]

/-- The germ–cluster intensity measure `Λp.prod νd.poissonLaw` on `E × Measure E` for parent
intensity `Λp` and daughter cluster intensity `νd`. -/
def neymanScottGermIntensity (Λp νd : Measure E) [SigmaFinite νd] :
    Measure (E × Measure E) :=
  Λp.prod νd.poissonLaw

/-- Defining equation for `PaperLib.ProbabilityTheory.neymanScottGermIntensity`. -/
theorem neymanScottGermIntensity_def (Λp νd : Measure E) [SigmaFinite νd] :
    neymanScottGermIntensity Λp νd = Λp.prod νd.poissonLaw := (rfl)

/-- Sigma-finiteness of `neymanScottGermIntensity Λp νd` for sigma-finite `Λp` and `νd`. -/
instance instSigmaFiniteNeymanScottGermIntensity (Λp νd : Measure E)
    [SigmaFinite Λp] [SigmaFinite νd] :
    SigmaFinite (neymanScottGermIntensity Λp νd) := by
  rw [neymanScottGermIntensity_def]
  infer_instance

/-- The canonical Poisson germ–cluster probability law `(Λp.prod νd.poissonLaw).poissonLaw` on
`Measure (E × Measure E)`. -/
def neymanScottLaw (Λp νd : Measure E) [SigmaFinite Λp] [SigmaFinite νd] :
    Measure (Measure (E × Measure E)) :=
  (neymanScottGermIntensity Λp νd).poissonLaw

/-- Defining equation for `PaperLib.ProbabilityTheory.neymanScottLaw`. -/
theorem neymanScottLaw_def (Λp νd : Measure E) [SigmaFinite Λp] [SigmaFinite νd] :
    neymanScottLaw Λp νd = (neymanScottGermIntensity Λp νd).poissonLaw := (rfl)

/-- `neymanScottLaw Λp νd` is a probability measure whenever `Λp` and `νd` are sigma-finite. -/
instance instIsProbabilityMeasureNeymanScottLaw (Λp νd : Measure E)
    [SigmaFinite Λp] [SigmaFinite νd] :
    IsProbabilityMeasure (neymanScottLaw Λp νd) := by
  rw [neymanScottLaw_def]
  infer_instance

end CanonicalLaw

/-- Under `neymanScottLaw Λp νd`, the coordinate identity map on `Measure (E × Measure E)` is a
Poisson random measure with intensity `neymanScottGermIntensity Λp νd`. -/
theorem isPoissonRandomMeasure_neymanScottLaw {E : Type*} [MeasurableSpace E]
    (Λp νd : Measure E) [SigmaFinite Λp] [SigmaFinite νd] :
    IsPoissonRandomMeasure (neymanScottLaw Λp νd) id (neymanScottGermIntensity Λp νd) := by
  rw [neymanScottLaw_def]
  exact isPoissonRandomMeasure_poissonLaw (neymanScottGermIntensity Λp νd)

/-! ### First-moment Campbell identity and pathwise integrality / local finiteness -/

section FirstMomentAndIntegrality

private lemma measure_compl_eq_zero_of_measure_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    (h1 : μ s = 1) : μ sᶜ = 0 := by
  have hsum := measure_add_measure_compl (μ := μ) hs
  rw [h1, measure_univ] at hsum
  exact WithTop.add_left_cancel ENNReal.one_ne_top (hsum.trans (add_zero 1).symm)

private lemma measure_eq_one_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    (h : ∀ᵐ x ∂μ, x ∈ s) : μ s = 1 := by
  have hcompl : μ sᶜ = 0 := ae_iff.mp h
  have hsum := measure_add_measure_compl (μ := μ) hs
  rw [hcompl, add_zero, measure_univ] at hsum
  exact hsum

private lemma sigmaFinite_smul_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (rate : ℝ≥0) :
    SigmaFinite ((rate : ℝ≥0∞) • (volume : Measure E)) := by
  let : IsFiniteMeasureOnCompacts ((rate : ℝ≥0∞) • (volume : Measure E)) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.coe_ne_top
  infer_instance

private def closedBallPiIntSet {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (C : Set (Set E)) : Set (Measure E) :=
  ⋂ k : ℕ, {μ : Measure E |
    μ (Metric.closedBall (0 : E) k) < ∞ ∧
      ∀ s ∈ C, μ (s ∩ Metric.closedBall (0 : E) k) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)}

private lemma measurableSet_closedBallPiIntSet {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {C : Set (Set E)} (hCcount : C.Countable)
    (hCmeas : ∀ s ∈ C, MeasurableSet s) :
    MeasurableSet (closedBallPiIntSet C) := by
  refine MeasurableSet.iInter fun k ↦ ?_
  have heq : {μ : Measure E |
      μ (Metric.closedBall (0 : E) k) < ∞ ∧
        ∀ s ∈ C, μ (s ∩ Metric.closedBall (0 : E) k) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)} =
      {μ : Measure E | μ (Metric.closedBall (0 : E) k) < ∞} ∩
        ⋂ s ∈ C, {μ : Measure E |
          μ (s ∩ Metric.closedBall (0 : E) k) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)} := by
    ext μ; simp
  rw [heq]
  refine (measurableSet_lt (Measure.measurable_coe measurableSet_closedBall)
    measurable_const).inter (MeasurableSet.biInter hCcount fun s hs ↦ ?_)
  exact (Set.countable_range _).measurableSet.preimage
    (Measure.measurable_coe ((hCmeas s hs).inter measurableSet_closedBall))

private lemma isIntegerValued_of_mem_closedBallPiIntSet {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {C : Set (Set E)}
    (hCgen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C) (hCpi : IsPiSystem C)
    (hCuniv : Set.univ ∈ C) (hCmeas : ∀ s ∈ C, MeasurableSet s)
    {μ : Measure E} (hμ : μ ∈ closedBallPiIntSet C) :
    μ.IsIntegerValued := by
  have hcover : ⋃ k : ℕ, Metric.closedBall (0 : E) k = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    exact exists_nat_ge ‖x‖
  refine Measure.isIntegerValued_of_restrict hcover fun k ↦ ?_
  obtain ⟨_, hkC⟩ := mem_iInter.mp hμ k
  refine Measure.isIntegerValued_of_isPiSystem hCgen hCpi (fun s hs ↦ ?_) ?_
  · rw [Measure.restrict_apply (hCmeas s hs)]
    obtain ⟨n, hn⟩ := hkC s hs
    exact ⟨n, hn.symm⟩
  · rw [Measure.restrict_apply MeasurableSet.univ]
    obtain ⟨n, hn⟩ := hkC Set.univ hCuniv
    exact ⟨n, hn.symm⟩

private lemma mem_closedBallPiIntSet_of_isIntegerValued {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {C : Set (Set E)} (hCmeas : ∀ s ∈ C, MeasurableSet s)
    {μ : Measure E} (hfin : ∀ k : ℕ, μ (Metric.closedBall (0 : E) k) < ∞)
    (hμ : μ.IsIntegerValued) :
    μ ∈ closedBallPiIntSet C := by
  refine mem_iInter.mpr fun k ↦ ⟨hfin k, fun s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ := hμ.exists_eq_natCast ((hCmeas s hs).inter measurableSet_closedBall)
    ((measure_mono inter_subset_right).trans_lt (hfin k))
  exact ⟨n, hn.symm⟩

private lemma lintegral_neymanScott_aux {Ω E Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Z] {P : Measure Ω}
    {M : Ω → Measure (E × Measure E)} {Λp νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M (Λp.prod νd.poissonLaw)) (hνd : νd Set.univ < ∞)
    {φ : E × E → Z} (hφ : Measurable φ) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂((M ω).bind (clusterShiftMap φ)) ∂P =
      ∫⁻ x, ∫⁻ y, f (φ (x, y)) ∂νd ∂Λp := by
  let g : E × Measure E → ℝ≥0∞ := fun p ↦ ∫⁻ z, f z ∂clusterShiftMap φ p
  have hg : Measurable g :=
    (Measure.measurable_lintegral hf).comp (measurable_clusterShiftMap hφ)
  have hbind (ω : Ω) :
      ∫⁻ z, f z ∂((M ω).bind (clusterShiftMap φ)) = ∫⁻ p, g p ∂M ω :=
    Measure.lintegral_bind (measurable_clusterShiftMap hφ).aemeasurable hf.aemeasurable
  simp_rw [hbind]
  rw [h.lintegral_lintegral_eq hg, lintegral_prod g hg.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hν_prm : IsPoissonRandomMeasure νd.poissonLaw id νd :=
    isPoissonRandomMeasure_poissonLaw νd
  have hlt : ∀ᵐ μ ∂νd.poissonLaw, μ Set.univ < ∞ :=
    hν_prm.ae_lt_top MeasurableSet.univ hνd
  have hae : (fun μ : Measure E ↦ g (x, μ)) =ᵐ[νd.poissonLaw]
      fun μ : Measure E ↦ ∫⁻ y, f (φ (x, y)) ∂μ := by
    filter_upwards [hlt] with μ hμ
    exact lintegral_clusterShiftMap_of_lt_top hφ hμ hf
  rw [lintegral_congr_ae hae]
  exact hν_prm.lintegral_lintegral_eq (hf.comp (hφ.comp measurable_prodMk_left))

/-- **First-moment Campbell identity for Neyman–Scott Poisson cluster processes.** If `M` is a
Poisson random measure with intensity `Λp.prod νd.poissonLaw` where `νd` is sigma-finite and
has finite total mass, then for any nonnegative measurable `f : E → ℝ≥0∞`,
`∫⁻ ω, ∫⁻ z, f z ∂neymanScottProcess M ω ∂P = ∫⁻ x, ∫⁻ y, f (x + y) ∂νd ∂Λp`. -/
theorem IsPoissonRandomMeasure.lintegral_neymanScottProcess
    {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {Λp νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M (Λp.prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂neymanScottProcess M ω ∂P =
      ∫⁻ x, ∫⁻ y, f (x + y) ∂νd ∂Λp :=
  lintegral_neymanScott_aux h hνd measurable_add hf

/-- **First-moment Campbell identity for marked Neyman–Scott Poisson cluster processes.** Under
the hypotheses of
`PaperLib.ProbabilityTheory.IsPoissonRandomMeasure.lintegral_neymanScottProcess`, integrating
`f : E × E → ℝ≥0∞` against `neymanScottMarkedProcess M ω` yields
`∫⁻ x, ∫⁻ y, f (x + y, x) ∂νd ∂Λp`. -/
theorem IsPoissonRandomMeasure.lintegral_neymanScottMarkedProcess
    {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {Λp νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M (Λp.prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂neymanScottMarkedProcess M ω ∂P =
      ∫⁻ x, ∫⁻ y, f (x + y, x) ∂νd ∂Λp :=
  lintegral_neymanScott_aux h hνd (measurable_add.prodMk measurable_fst) hf

/-- **First-moment intensity of a Neyman–Scott Poisson cluster process.** For any measurable set
`A : Set E`, the expected cluster count in `A` equals `∫⁻ x, νd ((fun y ↦ x + y) ⁻¹' A) ∂Λp`. -/
theorem IsPoissonRandomMeasure.lintegral_neymanScottProcess_apply
    {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {Λp νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M (Λp.prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω, neymanScottProcess M ω A ∂P =
      ∫⁻ x, νd ((fun y ↦ x + y) ⁻¹' A) ∂Λp := by
  have hcamp := IsPoissonRandomMeasure.lintegral_neymanScottProcess h hνd
    (measurable_one.indicator hA)
  have hlhs (ω : Ω) : ∫⁻ z, A.indicator (1 : E → ℝ≥0∞) z ∂neymanScottProcess M ω =
      neymanScottProcess M ω A := lintegral_indicator_one hA
  have hrhs (x : E) : ∫⁻ y, A.indicator (1 : E → ℝ≥0∞) (x + y) ∂νd =
      νd ((fun y ↦ x + y) ⁻¹' A) := by
    have hind : (fun y : E ↦ A.indicator (1 : E → ℝ≥0∞) (x + y)) =
        ((fun y ↦ x + y) ⁻¹' A).indicator 1 := by
      ext y; by_cases hy : x + y ∈ A <;> simp [hy]
    have hpre : MeasurableSet ((fun y ↦ x + y) ⁻¹' A) :=
      hA.preimage (measurable_const.add measurable_id)
    rw [hind, lintegral_indicator_one hpre]
  simpa only [hlhs, hrhs] using hcamp

/-- **Stationary Neyman–Scott intensity formula.** When the parent intensity is
`(rate : ℝ≥0∞) • volume` on a finite-dimensional real inner product space `E`, the expected cluster
count in any measurable set `A` equals `(rate : ℝ≥0∞) * νd Set.univ * volume A`. -/
theorem IsPoissonRandomMeasure.lintegral_neymanScottProcess_apply_smul_volume
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω, neymanScottProcess M ω A ∂P =
      (rate : ℝ≥0∞) * νd Set.univ * volume A := by
  rw [IsPoissonRandomMeasure.lintegral_neymanScottProcess_apply h hνd hA, lintegral_smul_measure]
  let S : Set (E × E) := (fun q : E × E ↦ q.1 + q.2) ⁻¹' A
  have hS : MeasurableSet S := hA.preimage measurable_add
  have hlhs : (∫⁻ x, νd ((fun y ↦ x + y) ⁻¹' A) ∂(volume : Measure E)) =
      ∫⁻ x, ∫⁻ y, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂νd ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    have hind : (fun y : E ↦ S.indicator (1 : E × E → ℝ≥0∞) (x, y)) =
        ((fun y ↦ x + y) ⁻¹' A).indicator 1 := by
      ext y; by_cases hy : x + y ∈ A <;> simp [S, hy]
    have hpre : MeasurableSet ((fun y ↦ x + y) ⁻¹' A) :=
      hA.preimage (measurable_const.add measurable_id)
    rw [hind, lintegral_indicator_one hpre]
  have hrhs : (∫⁻ y, ∫⁻ x, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume ∂νd) =
      νd Set.univ * volume A := by
    have hsec (y : E) : (∫⁻ x, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume) = volume A := by
      have hind : (fun x : E ↦ S.indicator (1 : E × E → ℝ≥0∞) (x, y)) =
          ((fun x ↦ x + y) ⁻¹' A).indicator 1 := by
        ext x; by_cases hx : x + y ∈ A <;> simp [S, hx]
      have hpre : MeasurableSet ((fun x ↦ x + y) ⁻¹' A) :=
        hA.preimage (measurable_id.add measurable_const)
      rw [hind, lintegral_indicator_one hpre, measure_preimage_add_right volume y A]
    simp_rw [hsec]
    simp [mul_comm]
  rw [hlhs, lintegral_lintegral_swap (f := fun x y ↦ S.indicator (1 : E × E → ℝ≥0∞) (x, y))
    (measurable_one.indicator hS).aemeasurable, hrhs]
  simp [mul_assoc]

/-- **Almost-sure local finiteness of stationary Neyman–Scott cluster processes.** On a
finite-dimensional real inner product space `E`, if `M` is a Poisson random measure with intensity
`((rate : ℝ≥0∞) • volume).prod νd.poissonLaw` and `νd Set.univ < ∞`, then almost every realization
`neymanScottProcess M ω` is locally finite. -/
theorem IsPoissonRandomMeasure.ae_isLocallyFiniteMeasure_neymanScottProcess
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (neymanScottProcess M ω) := by
  have hball_lt (k : ℕ) :
      ∀ᵐ ω ∂P, neymanScottProcess M ω (Metric.closedBall (0 : E) k) < ∞ := by
    have hmeas : Measurable fun ω ↦ neymanScottProcess M ω (Metric.closedBall (0 : E) k) :=
      (Measure.measurable_coe measurableSet_closedBall).comp
        (measurable_neymanScottProcess h.measurable)
    refine MeasureTheory.ae_lt_top hmeas ?_
    rw [IsPoissonRandomMeasure.lintegral_neymanScottProcess_apply_smul_volume h hνd
      measurableSet_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hνd.ne)
      (isCompact_closedBall (0 : E) k).measure_lt_top.ne
  filter_upwards [ae_all_iff.2 hball_lt] with ω hω
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  refine ⟨Metric.ball (0 : E) k, Metric.isOpen_ball.mem_nhds (by simpa using hk), ?_⟩
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt (hω k)

private lemma ae_mem_closedBallPiIntSet_canonical
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (rate : ℝ≥0) (νd : Measure E) [SigmaFinite νd]
    (hνd : νd Set.univ < ∞) {C : Set (Set E)} (hCcount : C.Countable) (hCpi : IsPiSystem C)
    (hCuniv : Set.univ ∈ C) (hCgen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C) :
    let Λp : Measure E := (rate : ℝ≥0∞) • (volume : Measure E)
    have : SigmaFinite Λp := sigmaFinite_smul_volume rate
    ∀ᵐ ξ ∂neymanScottLaw Λp νd, neymanScottProcess id ξ ∈ closedBallPiIntSet C := by
  classical
  intro Λp hΛp
  have hCmeas : ∀ s ∈ C, MeasurableSet s :=
    fun s hs ↦ hCgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  let S_int : Set (Measure E) :=
    {μ : Measure E | μ Set.univ < ∞ ∧ ∀ s ∈ C, μ s ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)}
  have hS_int_meas : MeasurableSet S_int := by
    have heq : S_int = {μ : Measure E | μ Set.univ < ∞} ∩
        ⋂ s ∈ C, {μ : Measure E | μ s ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)} := by
      ext μ; simp [S_int]
    rw [heq]
    refine (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const).inter
      (MeasurableSet.biInter hCcount fun s hs ↦ ?_)
    exact (Set.countable_range _).measurableSet.preimage
      (Measure.measurable_coe (hCmeas s hs))
  have hS_int_imp : ∀ μ ∈ S_int, μ.IsIntegerValued := by
    rintro μ ⟨_, hμC⟩
    refine Measure.isIntegerValued_of_isPiSystem hCgen hCpi (fun s hs ↦ ?_) ?_
    · obtain ⟨n, hn⟩ := hμC s hs
      exact ⟨n, hn.symm⟩
    · obtain ⟨n, hn⟩ := hμC Set.univ hCuniv
      exact ⟨n, hn.symm⟩
  let IntMeasSet := closedBallPiIntSet C
  have hIntMeasSet_meas : MeasurableSet IntMeasSet :=
    measurableSet_closedBallPiIntSet hCcount hCmeas
  let Λ : Measure (E × Measure E) := Λp.prod νd.poissonLaw
  let GoodBase : Set (E × Measure E) := {p : E × Measure E | p.2 ∈ S_int}
  have hGoodBase : MeasurableSet GoodBase := hS_int_meas.preimage measurable_snd
  have hΛGoodBase : Λ GoodBaseᶜ = 0 := by
    have hcompl : GoodBaseᶜ = Set.univ ×ˢ S_intᶜ := by
      ext ⟨x, μ⟩; simp [GoodBase]
    rw [hcompl, Measure.prod_prod]
    have hν_prm : IsPoissonRandomMeasure νd.poissonLaw id νd :=
      isPoissonRandomMeasure_poissonLaw νd
    have hae_int : ∀ᵐ μ ∂νd.poissonLaw, μ ∈ S_int := by
      filter_upwards [hν_prm.ae_lt_top MeasurableSet.univ hνd,
        hν_prm.ae_isIntegerValued] with μ hlt hint
      refine ⟨hlt, fun s hs ↦ ?_⟩
      obtain ⟨n, hn⟩ := hint.exists_eq_natCast (hCmeas s hs)
        ((measure_mono (subset_univ s)).trans_lt hlt)
      exact ⟨n, hn.symm⟩
    have hnull : νd.poissonLaw S_intᶜ = 0 := ae_iff.mp hae_int
    rw [hnull, mul_zero]
  let piece : ℕ → Measure (E × Measure E) := fun n ↦ Λ.poissonPiece n
  let r : ℕ → ℝ≥0 := fun n ↦ (piece n Set.univ).toNNReal
  let Q : ℕ → Measure (E × Measure E) := fun n ↦
    if piece n = 0 then Measure.dirac (0, 0) else (piece n Set.univ)⁻¹ • piece n
  have hQ_prob (n : ℕ) : IsProbabilityMeasure (Q n) := by
    dsimp [Q]
    split_ifs with h0
    · infer_instance
    · refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
      · exact Measure.measure_univ_eq_zero.not.mpr h0
      · exact measure_ne_top (piece n) Set.univ
  have hQ_good (n : ℕ) : Q n GoodBaseᶜ = 0 := by
    dsimp [Q]
    split_ifs with h0
    · have h00 : ((0 : E), (0 : Measure E)) ∈ GoodBase := ⟨by simp, fun _ _ ↦ ⟨0, by simp⟩⟩
      rw [Measure.dirac_apply' _ hGoodBase.compl]
      simp [h00]
    · rw [smul_apply, smul_eq_mul]
      have hle : piece n GoodBaseᶜ ≤ Λ GoodBaseᶜ := by
        change (Λ.poissonPiece n) GoodBaseᶜ ≤ Λ GoodBaseᶜ
        rw [Measure.poissonPiece_def]
        exact Measure.restrict_le_self GoodBaseᶜ
      have hp0 : piece n GoodBaseᶜ = 0 := le_antisymm (hle.trans hΛGoodBase.le) bot_le
      rw [hp0, mul_zero]
  let Φ : ℕ × (ℕ → E × Measure E) → Measure (E × Measure E) :=
    fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
  have hΦ : Measurable Φ :=
    measurable_from_prod_countable_right fun m ↦
      Finset.measurable_sum (Finset.range m) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hpieceLaw (n : ℕ) :
      (piece n).finitePoissonLawOf =
        ((poissonMeasure (r n)).prod (Measure.infinitePi fun _ : ℕ ↦ Q n)).map Φ := by
    by_cases h0 : piece n = 0
    · have hr0 : r n = 0 := by simp [r, h0]
      rw [h0, Measure.finitePoissonLawOf_zero, hr0, poissonMeasure_zero]
      let μQ := Measure.infinitePi fun _ : ℕ ↦ Q n
      have hmap : ((Measure.dirac (0 : ℕ)).prod μQ).map Φ =
          μQ.map (fun _ : ℕ → E × Measure E ↦ (0 : Measure (E × Measure E))) := by
        rw [Measure.dirac_prod, Measure.map_map hΦ measurable_prodMk_left]
        rfl
      rw [hmap, Measure.map_const, measure_univ, one_smul]
    · have hQeq : Q n = (piece n Set.univ)⁻¹ • piece n :=
        ite_eq_right fun h ↦ False.elim (h0 h)
      rw [Measure.finitePoissonLawOf_def, ← hQeq]
      exact finitePoissonLaw_eq_map_prod_infinitePi (r n) (Q n)
  let ν : ℕ → Measure (ℕ × (ℕ → E × Measure E)) :=
    fun n ↦ (poissonMeasure (r n)).prod (Measure.infinitePi fun _ : ℕ ↦ Q n)
  let Ψ : (ℕ → ℕ × (ℕ → E × Measure E)) → Measure (E × Measure E) :=
    fun g ↦ Measure.sum (fun n ↦ Φ (g n))
  have hΨ : Measurable Ψ :=
    Measure.measurable_sum.comp (measurable_pi_iff.mpr fun n ↦ hΦ.comp (measurable_pi_apply n))
  have hlaw_eq : neymanScottLaw Λp νd = (Measure.infinitePi ν).map Ψ := by
    have hpi : Measure.infinitePi (fun n : ℕ ↦ (piece n).finitePoissonLawOf) =
        (Measure.infinitePi ν).map (fun g n ↦ Φ (g n)) := by
      simp_rw [hpieceLaw]
      exact (Measure.infinitePi_map_pi ν (fun _ ↦ hΦ)).symm
    have hcomp : (Measure.infinitePi ν).map Ψ =
        ((Measure.infinitePi ν).map (fun g n ↦ Φ (g n))).map Measure.sum :=
      (Measure.map_map Measure.measurable_sum
        (measurable_pi_iff.mpr fun n ↦ hΦ.comp (measurable_pi_apply n))).symm
    rw [← hpi] at hcomp
    have hlaw : neymanScottLaw Λp νd =
        (Measure.infinitePi fun n : ℕ ↦ (piece n).finitePoissonLawOf).map Measure.sum := by
      rw [neymanScottLaw_def, Measure.poissonLaw_def]
      rfl
    exact hlaw.trans hcomp.symm
  let GoodConfig : Set (Measure (E × Measure E)) :=
    (fun ξ : Measure (E × Measure E) ↦ ξ.bind clusterPointMap) ⁻¹' IntMeasSet
  have hGoodConfig : MeasurableSet GoodConfig :=
    hIntMeasSet_meas.preimage (Measure.measurable_bind' measurable_clusterPointMap)
  have hprm : IsPoissonRandomMeasure (neymanScottLaw Λp νd) id (Λp.prod νd.poissonLaw) :=
    isPoissonRandomMeasure_neymanScottLaw Λp νd
  have hfin_law : ∀ᵐ ξ ∂neymanScottLaw Λp νd,
      ∀ k : ℕ, (ξ.bind clusterPointMap) (Metric.closedBall (0 : E) k) < ∞ := by
    filter_upwards [IsPoissonRandomMeasure.ae_isLocallyFiniteMeasure_neymanScottProcess
      hprm hνd] with ξ hloc k
    have : IsLocallyFiniteMeasure (ξ.bind clusterPointMap) := hloc
    exact (isCompact_closedBall (0 : E) k).measure_lt_top
  have hfin_set : MeasurableSet {ξ : Measure (E × Measure E) |
      ∀ k : ℕ, (ξ.bind clusterPointMap) (Metric.closedBall (0 : E) k) < ∞} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt
      ((Measure.measurable_coe measurableSet_closedBall).comp
        (Measure.measurable_bind' measurable_clusterPointMap))
      measurable_const
  have hfin_pi : ∀ᵐ g ∂Measure.infinitePi ν,
      ∀ k : ℕ, ((Ψ g).bind clusterPointMap) (Metric.closedBall (0 : E) k) < ∞ := by
    rw [hlaw_eq, ae_map_iff hΨ.aemeasurable hfin_set] at hfin_law
    exact hfin_law
  have hcoord (n i : ℕ) : ∀ᵐ g ∂Measure.infinitePi ν, (g n).2 i ∈ GoodBase := by
    have hmp : MeasurePreserving (fun g : ℕ → ℕ × (ℕ → E × Measure E) ↦ (g n).2 i)
        (Measure.infinitePi ν) (Q n) :=
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q n) i).comp
        measurePreserving_snd).comp (measurePreserving_eval_infinitePi ν n)
    rw [ae_iff]
    have hpre : {g : ℕ → ℕ × (ℕ → E × Measure E) | (g n).2 i ∉ GoodBase} =
        (fun g ↦ (g n).2 i) ⁻¹' GoodBaseᶜ := rfl
    rw [hpre, hmp.measure_preimage hGoodBase.compl.nullMeasurableSet, hQ_good n]
  have hall_coord : ∀ᵐ g ∂Measure.infinitePi ν, ∀ n i : ℕ, (g n).2 i ∈ GoodBase :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 (hcoord n)
  have hpi_good : ∀ᵐ g ∂Measure.infinitePi ν, Ψ g ∈ GoodConfig := by
    filter_upwards [hfin_pi, hall_coord] with g hg_fin hg_base
    refine mem_closedBallPiIntSet_of_isIntegerValued hCmeas hg_fin ?_
    change ((Ψ g).bind clusterPointMap).IsIntegerValued
    have hbind_sum : (Ψ g).bind clusterPointMap =
        Measure.sum fun n ↦ (Φ (g n)).bind clusterPointMap :=
      Measure.bind_sum (fun n ↦ Φ (g n)) clusterPointMap measurable_clusterPointMap.aemeasurable
    rw [hbind_sum]
    refine Measure.IsIntegerValued.sum fun n ↦ ?_
    have hΦ_eq : Φ (g n) =
        Measure.sum fun i : ↥(Finset.range (g n).1) ↦ Measure.dirac ((g n).2 i.val) := by
      dsimp [Φ]
      rw [← Measure.sum_coe_finset]
    rw [hΦ_eq, Measure.bind_sum _ clusterPointMap measurable_clusterPointMap.aemeasurable]
    refine Measure.IsIntegerValued.sum fun i ↦ ?_
    rw [Measure.dirac_bind measurable_clusterPointMap]
    exact PaperLib.MeasureTheory.Measure.IsIntegerValued.clusterShiftMap _
      (hS_int_imp _ (hg_base n i.val))
  rw [hlaw_eq]
  exact (ae_map_iff hΨ.aemeasurable hGoodConfig).mpr hpi_good

/-- **Almost-sure pathwise integrality of stationary Neyman–Scott cluster processes.** On a
finite-dimensional real inner product space `E`, if `M` is a Poisson random measure with intensity
`((rate : ℝ≥0∞) • volume).prod νd.poissonLaw` and `νd Set.univ < ∞`, then almost every realization
`neymanScottProcess M ω` is integer-valued. -/
theorem IsPoissonRandomMeasure.ae_isIntegerValued_neymanScottProcess
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) :
    ∀ᵐ ω ∂P, (neymanScottProcess M ω).IsIntegerValued := by
  let Λp : Measure E := (rate : ℝ≥0∞) • (volume : Measure E)
  have hΛp : SigmaFinite Λp := sigmaFinite_smul_volume rate
  obtain ⟨C, hCcount, hCpi, hCuniv, hCgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := E)
  have hCmeas : ∀ s ∈ C, MeasurableSet s :=
    fun s hs ↦ hCgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  let IntMeasSet := closedBallPiIntSet C
  have hIntMeasSet_meas : MeasurableSet IntMeasSet :=
    measurableSet_closedBallPiIntSet hCcount hCmeas
  let P₀ := neymanScottLaw Λp νd
  have hP₀_prm : IsPoissonRandomMeasure P₀ id (Λp.prod νd.poissonLaw) :=
    isPoissonRandomMeasure_neymanScottLaw Λp νd
  have hae_P₀ : ∀ᵐ ξ ∂P₀, neymanScottProcess id ξ ∈ IntMeasSet :=
    ae_mem_closedBallPiIntSet_canonical rate νd hνd hCcount hCpi hCuniv hCgen
  have hid : IdentDistrib (neymanScottProcess M) (neymanScottProcess id) P P₀ :=
    (h.identDistrib hP₀_prm).comp (Measure.measurable_bind' measurable_clusterPointMap)
  have hP_prob := h.isProbabilityMeasure
  have hP₀_prob := hP₀_prm.isProbabilityMeasure
  have hpre0 : MeasurableSet (neymanScottProcess id ⁻¹' IntMeasSet) :=
    hIntMeasSet_meas.preimage (Measure.measurable_bind' measurable_clusterPointMap)
  have hone0 : P₀ (neymanScottProcess id ⁻¹' IntMeasSet) = 1 :=
    measure_eq_one_of_ae hpre0 hae_P₀
  have hone : P (neymanScottProcess M ⁻¹' IntMeasSet) = 1 :=
    (hid.measure_mem_eq hIntMeasSet_meas).trans hone0
  have hpre : MeasurableSet (neymanScottProcess M ⁻¹' IntMeasSet) :=
    hIntMeasSet_meas.preimage (measurable_neymanScottProcess h.measurable)
  have hcompl := measure_compl_eq_zero_of_measure_eq_one hpre hone
  filter_upwards [ae_iff.mpr hcompl] with ω hω
  exact isIntegerValued_of_mem_closedBallPiIntSet hCgen hCpi hCuniv hCmeas hω

end FirstMomentAndIntegrality

/-! ### Domain-authentic witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- When the parent intensity measure vanishes (`Λp = 0`), any Poisson germ–cluster process `M`
with intensity `Λp.prod νd.poissonLaw` induces `neymanScottProcess M ω = 0` almost surely. -/
theorem IsPoissonRandomMeasure.ae_neymanScottProcess_eq_zero
    {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [MeasurableSpace E]
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M ((0 : Measure E).prod νd.poissonLaw)) :
    ∀ᵐ ω ∂P, neymanScottProcess M ω = 0 := by
  have h0 : ((0 : Measure E).prod νd.poissonLaw) Set.univ < ∞ := by simp
  have hlaw := h.hasLaw MeasurableSet.univ h0
  have huniv : ∀ᵐ ω ∂P, M ω Set.univ = 0 := by
    have hzero : ((0 : Measure E).prod νd.poissonLaw) Set.univ = 0 := by simp
    rw [hzero, ENNReal.toNNReal_zero, poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at hlaw
    have hm : MeasurableSet ({(0 : ℝ≥0∞)} : Set ℝ≥0∞) := measurableSet_singleton 0
    have hprob := h.isProbabilityMeasure
    have hmeas_univ : Measurable fun ω ↦ M ω Set.univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp h.measurable
    have hmem : P ((fun ω ↦ M ω Set.univ) ⁻¹' {0}) = 1 := by
      rw [← Measure.map_apply hmeas_univ hm, hlaw.map_eq, Measure.dirac_apply' _ hm]
      simp
    have hpre : MeasurableSet ((fun ω ↦ M ω Set.univ) ⁻¹' {0}) := hm.preimage hmeas_univ
    exact ae_iff.mpr (measure_compl_eq_zero_of_measure_eq_one hpre hmem)
  filter_upwards [huniv] with ω hω
  rw [neymanScottProcess_def, Measure.measure_univ_eq_zero.mp hω, Measure.bind_zero_left]

/-- **Positive witness on `EuclideanSpace ℝ (Fin 2)`.** The canonical Neyman–Scott process with
parent intensity `1 • volume` and daughter intensity `2 • Measure.dirac 0` is a probability
measure whose realizations are almost surely integer-valued and locally finite, with expected
count `2 * Real.pi` in the closed unit disk `Metric.closedBall 0 1`. -/
theorem neymanScottLaw_unitDisk_witness_euclidean :
    let Λp : Measure (EuclideanSpace ℝ (Fin 2)) := (1 : ℝ≥0) • volume
    let νd : Measure (EuclideanSpace ℝ (Fin 2)) := (2 : ℝ≥0) • Measure.dirac 0
    IsProbabilityMeasure (neymanScottLaw Λp νd) ∧
      (∀ᵐ ξ ∂neymanScottLaw Λp νd, (neymanScottProcess id ξ).IsIntegerValued) ∧
      (∀ᵐ ξ ∂neymanScottLaw Λp νd, IsLocallyFiniteMeasure (neymanScottProcess id ξ)) ∧
      ∫⁻ ξ, neymanScottProcess id ξ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∂neymanScottLaw Λp νd =
        ENNReal.ofReal (2 * Real.pi) := by
  intro Λp νd
  have hνd : νd Set.univ < ∞ := by simp [νd]
  have hprm0 : IsPoissonRandomMeasure (neymanScottLaw Λp νd) id
      (neymanScottGermIntensity Λp νd) :=
    isPoissonRandomMeasure_neymanScottLaw Λp νd
  have hΛp_eq : Λp = ((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    ext s _; simp [Λp]
  have hprm : IsPoissonRandomMeasure (neymanScottLaw Λp νd) id
      ((((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        νd.poissonLaw) := by
    convert hprm0 using 2
    rw [neymanScottGermIntensity_def, hΛp_eq]
  refine ⟨inferInstance,
    IsPoissonRandomMeasure.ae_isIntegerValued_neymanScottProcess hprm hνd,
    IsPoissonRandomMeasure.ae_isLocallyFiniteMeasure_neymanScottProcess hprm hνd, ?_⟩
  rw [IsPoissonRandomMeasure.lintegral_neymanScottProcess_apply_smul_volume hprm hνd
    measurableSet_closedBall]
  have hνd_univ : νd Set.univ = 2 := by simp [νd]
  rw [hνd_univ, EuclideanSpace.volume_closedBall_fin_two]
  simp only [ENNReal.coe_one, one_mul, ENNReal.ofReal_one, one_pow]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]

/-- **Negative witness on `EuclideanSpace ℝ (Fin 2)`.** When the parent intensity vanishes
(`Λp = 0`), any Poisson germ–cluster process `M` with intensity `Λp.prod νd.poissonLaw` yields
`neymanScottProcess M ω = 0` almost surely and expected count `0` on `Metric.closedBall 0 1`. -/
theorem neymanScottProcess_zero_intensity_witness_euclidean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)))}
    {νd : Measure (EuclideanSpace ℝ (Fin 2))} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      ((0 : Measure (EuclideanSpace ℝ (Fin 2))).prod νd.poissonLaw)) :
    (∀ᵐ ω ∂P, neymanScottProcess M ω = 0) ∧
      ∫⁻ ω, neymanScottProcess M ω
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∂P = 0 := by
  have hae := IsPoissonRandomMeasure.ae_neymanScottProcess_eq_zero h
  refine ⟨hae, ?_⟩
  have hcongr : (fun ω ↦ neymanScottProcess M ω
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hae] with ω hω
    simp [hω]
  rw [lintegral_congr_ae hcongr, lintegral_zero]

end Witnesses

end PaperLib.ProbabilityTheory
