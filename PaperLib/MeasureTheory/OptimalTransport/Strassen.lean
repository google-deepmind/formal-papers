/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Strassen's Coupling Theorem for Closed Thickenings

This module proves Strassen's coupling theorem for closed `β`-thickenings and additive slack `α`
on Polish spaces, together with its closed-set, open-set, and infimum-distance variants, the
exact Prokhorov–Strassen coupling criterion at `MeasureTheory.levyProkhorovDist`, and concrete
separation witnesses on `ℝ`. Within PaperLib, all results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.halfDiracZeroTwoMeasure`: the two-point probability measure
  `(1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 2` on `ℝ` witnessing sharpness of
  Strassen's coupling threshold.

## Main results

* `MeasureTheory.isCoupling_dist_le_iff_lt_le`,
  `MeasureTheory.measure_le_cthickening_add_of_isCoupling`,
  `MeasureTheory.measure_le_cthickening_add_of_isCoupling_closed`: complement duality and
  necessity of Strassen's closed-thickening condition for probability couplings.
* `MeasureTheory.exists_isCoupling_measure_closed_le_of_forall_cthickening`,
  `MeasureTheory.exists_isCoupling_dist_gt_le_of_forall_cthickening`,
  `MeasureTheory.exists_isCoupling_of_forall_cthickening`: Strassen's coupling existence theorem on
  Polish spaces via open-thickening Kantorovich duality, coupling compactness, closed-set
  Portmanteau, and countable monotone intersection.
* `MeasureTheory.strassen_cthickening_iff`, `MeasureTheory.strassen_cthickening_lt_iff`,
  `MeasureTheory.strassen_isClosed_cthickening_iff`,
  `MeasureTheory.strassen_isOpen_cthickening_iff`, `MeasureTheory.strassen_infDist_le_iff`,
  `MeasureTheory.strassen_isOpen_infDist_le_iff`: full Strassen equivalences across measurable,
  closed, open, and infimum-distance formulations.
* `MeasureTheory.levyProkhorovDist_le_of_isCoupling`,
  `MeasureTheory.levyProkhorovDist_le_of_isCoupling_closed`,
  `MeasureTheory.exists_isCoupling_of_levyProkhorovDist_le`,
  `MeasureTheory.exists_isCoupling_at_levyProkhorovDist`,
  `MeasureTheory.levyProkhorovDist_le_iff_exists_isCoupling`: the exact Prokhorov–Strassen
  coupling criterion, including attainment at `MeasureTheory.levyProkhorovDist μ ν`.
* `MeasureTheory.strassen_dirac_zero_dirac_one_of_one_le`,
  `MeasureTheory.not_strassen_dirac_zero_dirac_one_of_lt_one`,
  `MeasureTheory.levyProkhorovDist_dirac_zero_dirac_one`,
  `MeasureTheory.strassen_halfDiracZeroTwo_dirac_zero`,
  `MeasureTheory.not_strassen_halfDiracZeroTwo_dirac_zero_of_lt_half`,
  `MeasureTheory.levyProkhorovDist_halfDiracZeroTwo_dirac_zero`: concrete Dirac and two-point
  separation and sharpness witnesses on `ℝ`.

## References

* V. Strassen, *The Existence of Probability Measures with Given Marginals*, The Annals of
  Mathematical Statistics 36 (1965), 423–439, doi:10.1214/aoms/1177700153.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, New York,
  1999, doi:10.1002/9780470316962.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, American
  Mathematical Society, Providence, RI, 2003, doi:10.1090/gsm/058.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-71050-9.
* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).

## Tags

Strassen, coupling, Lévy-Prokhorov distance, closed thickening, optimal transport, Polish space
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Necessity and Complement Duality for Couplings -/

section Necessity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- For a probability coupling `π` on a product with measurable open sets, the closed distance
event bound `1 - ENNReal.ofReal α ≤ π {z | dist z.1 z.2 ≤ β}` is equivalent to the open tail
bound `π {z | β < dist z.1 z.2} ≤ ENNReal.ofReal α`. -/
theorem isCoupling_dist_le_iff_lt_le [OpensMeasurableSpace (X × X)]
    {μ ν : Measure X} [IsProbabilityMeasure μ] {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π μ ν) {α β : ℝ} :
    1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β} ↔
      π {z : X × X | β < dist z.1 z.2} ≤ ENNReal.ofReal α := by
  let S : Set (X × X) := {z | dist z.1 z.2 ≤ β}
  have hS : MeasurableSet S := (isClosed_le continuous_dist continuous_const).measurableSet
  have hSc : Sᶜ = {z : X × X | β < dist z.1 z.2} := by
    ext z; simp only [S, mem_compl_iff, mem_ofPred_eq, not_le]
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hsum : π S + π Sᶜ = 1 := by rw [measure_add_measure_compl hS, measure_univ]
  rw [← hSc, tsub_le_iff_right, ← hsum, ENNReal.add_le_add_iff_left (measure_ne_top π S)]

/-- **Strassen necessity (open-tail form)**: any coupling `π` of `μ` and `ν` satisfying
`π {z | β < dist z.1 z.2} ≤ ENNReal.ofReal α` satisfies `μ A ≤ ν (Metric.cthickening β A) +
ENNReal.ofReal α` for every measurable `A ⊆ X`. -/
theorem measure_le_cthickening_add_of_isCoupling {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π μ ν) {α β : ℝ}
    (h : π {z : X × X | β < dist z.1 z.2} ≤ ENNReal.ofReal α)
    {A : Set X} (hA : MeasurableSet A) :
    μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α :=
  calc μ A = π (A ×ˢ univ) := (hπ.measure_prod_univ hA).symm
    _ ≤ π (Prod.snd ⁻¹' Metric.cthickening β A ∪ {z : X × X | β < dist z.1 z.2}) := by
        refine measure_mono fun z hz ↦ ?_
        rcases le_or_gt (dist z.1 z.2) β with hle | hgt
        · exact Or.inl (Metric.mem_cthickening_of_dist_le z.2 z.1 β A hz.1
            (dist_comm z.2 z.1 ▸ hle))
        · exact Or.inr hgt
    _ ≤ π (Prod.snd ⁻¹' Metric.cthickening β A) + π {z : X × X | β < dist z.1 z.2} :=
        measure_union_le _ _
    _ ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α := by
        rw [← hπ.snd_eq]
        exact add_le_add (Measure.le_map_apply measurable_snd.aemeasurable _) h

/-- **Strassen necessity (closed-event form)**: any probability coupling `π` of `μ` and `ν` with
`1 - ENNReal.ofReal α ≤ π {z | dist z.1 z.2 ≤ β}` satisfies `μ A ≤ ν (Metric.cthickening β A) +
ENNReal.ofReal α` for every measurable `A ⊆ X`. -/
theorem measure_le_cthickening_add_of_isCoupling_closed [OpensMeasurableSpace (X × X)]
    {μ ν : Measure X} [IsProbabilityMeasure μ] {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π μ ν) {α β : ℝ}
    (h : 1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β})
    {A : Set X} (hA : MeasurableSet A) :
    μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α :=
  measure_le_cthickening_add_of_isCoupling hπ ((isCoupling_dist_le_iff_lt_le hπ).mp h) hA

end Necessity

/-! ### 2. Strassen's Closed-Thickening Coupling Theorem on Polish Spaces -/

section PolishHelpers

private lemma tendsto_ofReal_add_one_div (r : ℝ) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (r + 1 / (k + 1 : ℝ))) atTop (𝓝 (ENNReal.ofReal r)) :=
  (ENNReal.continuous_ofReal.tendsto r).comp <| by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma iInter_cthickening_add_one_div {X : Type*} [PseudoEMetricSpace X]
    (β : ℝ) (A : Set X) :
    (⋂ k : ℕ, Metric.cthickening (β + 1 / (k + 1 : ℝ)) A) = Metric.cthickening β A := by
  refine Subset.antisymm ?_ (subset_iInter fun k ↦ Metric.cthickening_mono
    (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]) A)
  intro x hx
  rw [Metric.mem_cthickening_iff]
  exact ge_of_tendsto (tendsto_ofReal_add_one_div β) <| Eventually.of_forall fun k ↦
    Metric.mem_cthickening_iff.mp (mem_iInter.mp hx k)

private lemma tendsto_measure_cthickening_add_one_div {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (r : ℝ) (A : Set X) :
    Tendsto (fun k : ℕ ↦ ν (Metric.cthickening (r + 1 / (k + 1 : ℝ)) A)) atTop
      (𝓝 (ν (Metric.cthickening r A))) := by
  have hanti : Antitone (fun k : ℕ ↦ Metric.cthickening (r + 1 / (k + 1 : ℝ)) A) :=
    fun _ _ hmn ↦ Metric.cthickening_mono (by gcongr) A
  have htend := tendsto_measure_iInter_atTop
    (fun _ ↦ Metric.isClosed_cthickening.measurableSet.nullMeasurableSet)
    hanti ⟨0, measure_ne_top ν _⟩
  rwa [iInter_cthickening_add_one_div r A] at htend

private lemma iInter_setOf_dist_le {X : Type*} [PseudoMetricSpace X] (β : ℝ) :
    (⋂ m : ℕ, {z : X × X | dist z.1 z.2 ≤ β + 1 / (m + 1 : ℝ)}) =
      {z : X × X | dist z.1 z.2 ≤ β} := by
  ext z
  simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
    fun h m ↦ h.trans (by linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity])⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (h m).trans (by linarith)

private lemma cthickening_thickening_subset {X : Type*} [PseudoEMetricSpace X]
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (F : Set X) :
    Metric.cthickening β (Metric.thickening δ F) ⊆ Metric.cthickening (β + δ) F := by
  intro x hx
  rw [Metric.mem_cthickening_iff] at hx ⊢
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : Metric.infEDist x (Metric.thickening δ F) < ENNReal.ofReal β + (ε : ℝ≥0∞) :=
    hx.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (by exact_mod_cast hε.ne'))
  obtain ⟨y, hy, hxy⟩ := Metric.infEDist_lt_iff.mp hlt
  obtain ⟨z, hz, hyz⟩ := (Metric.mem_thickening_iff_exists_edist_lt F y).mp hy
  refine (Metric.infEDist_le_edist_of_mem hz).trans ((edist_triangle x y z).trans ?_)
  rw [ENNReal.ofReal_add hβ hδ.le, add_right_comm]
  exact add_le_add hxy.le hyz.le

private lemma forall_nonempty_infDist_le_iff_forall_cthickening {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ ν : Measure X} {P : Set X → Prop} {α β : ℝ} (hβ : 0 ≤ β) :
    (∀ S : Set X, P S → S.Nonempty →
      μ S ≤ ν {y : X | Metric.infDist y S ≤ β} + ENNReal.ofReal α) ↔
      ∀ S : Set X, P S → μ S ≤ ν (Metric.cthickening β S) + ENNReal.ofReal α := by
  refine ⟨fun h S hS ↦ ?_, fun h S hS hSne ↦ ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · simpa only [show {y : X | Metric.infDist y S ≤ β} = Metric.cthickening β S from
        Set.ext fun _ ↦ (TauCeti.mem_cthickening_iff_infDist_le hSne hβ).symm] using
        h S hS hSne
  · simpa only [show {y : X | Metric.infDist y S ≤ β} = Metric.cthickening β S from
      Set.ext fun _ ↦ (TauCeti.mem_cthickening_iff_infDist_le hSne hβ).symm] using h S hS

end PolishHelpers

section PolishStrassen

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Open-thickening Kantorovich duality step used to build approximating couplings in Strassen's
closed-thickening theorem. -/
private lemma exists_isCoupling_dist_gt_le_of_thickening_aux
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r α : ℝ} (hα : 0 ≤ α)
    (hstr : ∀ A : Set X, MeasurableSet A →
      μ A ≤ ν (Metric.thickening r A) + ENNReal.ofReal α) :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      π {z : X × X | r < dist z.1 z.2} ≤ ENNReal.ofReal α := by
  have : PolishSpace X := inferInstance
  have hU_open : IsOpen {z : X × X | r < dist z.1 z.2} :=
    isOpen_lt continuous_const continuous_dist
  have hc_lsc : LowerSemicontinuous ({z : X × X | r < dist z.1 z.2}.indicator
      (1 : X × X → ℝ≥0∞)) := hU_open.lowerSemicontinuous_indicator zero_le_one
  obtain ⟨π, hπopt⟩ := TauCeti.exists_isOptimalCoupling μ ν hc_lsc
  refine ⟨π, hπopt.toIsCoupling, ?_⟩
  rw [← lintegral_indicator_one hU_open.measurableSet]
  exact hπopt.lintegral_eq.le.trans <|
    (TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) hc_lsc).2 fun _ ⟨φ, ψ, hfeas, hEq⟩ ↦ hEq ▸
    ENNReal.ofReal_le_ofReal (kantorovichDualValue_le_of_thickening hα hstr hfeas)

/-- **Strassen's closed-thickening coupling theorem (existence)**: on a Polish Borel space `X`,
if `μ` and `ν` are probability measures satisfying `μ A ≤ ν (Metric.cthickening β A) +
ENNReal.ofReal α` for all measurable `A ⊆ X` (`0 ≤ α`, `0 ≤ β`), then there exists a coupling
`π` of `μ` and `ν` with `1 - ENNReal.ofReal α ≤ π {z | dist z.1 z.2 ≤ β}`. -/
theorem exists_isCoupling_measure_closed_le_of_forall_cthickening
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hstr : ∀ A : Set X, MeasurableSet A →
      μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α) :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β} := by
  -- Step 1: Build approximating couplings at radii `r k = β + 1 / (k + 1)` via Kantorovich duality.
  have : PolishSpace X := inferInstance
  let r : ℕ → ℝ := fun k ↦ β + 1 / (k + 1 : ℝ)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  have hr_lt : ∀ k, β < r k := fun k ↦ by
    dsimp only [r]; linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
  have hr_anti : Antitone r := fun m n hmn ↦ by dsimp only [r]; gcongr
  have happrox : ∀ k : ℕ, ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ r k} := by
    intro k
    obtain ⟨π, hπ, hlt⟩ := exists_isCoupling_dist_gt_le_of_thickening_aux hα fun A hA ↦
      (hstr A hA).trans <| add_le_add
        (measure_mono (Metric.cthickening_subset_thickening' (hr_pos k) (hr_lt k) A)) le_rfl
    exact ⟨π, hπ, (isCoupling_dist_le_iff_lt_le hπ).mpr hlt⟩
  choose π hπ_coup hπ_le using happrox
  -- Step 2: Extract a weakly convergent subsequence by Prokhorov compactness of `Π(μ, ν)`.
  let σ : ℕ → ProbabilityMeasure (X × X) := fun k ↦ ⟨π k, (hπ_coup k).isProbabilityMeasure⟩
  have hK : IsCompact {q : ProbabilityMeasure (X × X) | TauCeti.IsCoupling q.toMeasure μ ν} :=
    TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace ⟨μ, ‹_›⟩ ⟨ν, ‹_›⟩
  obtain ⟨π₀, hπ₀, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq (x := σ) fun k ↦ hπ_coup k
  -- Step 3: Pass to the limit via closed-set Portmanteau and downward continuity of measure.
  let F : ℕ → Set (X × X) := fun m ↦ {z | dist z.1 z.2 ≤ r m}
  have hF_closed : ∀ m, IsClosed (F m) := fun m ↦ isClosed_le continuous_dist continuous_const
  have hF_anti : Antitone F := fun m n hmn _ hz ↦ hz.trans (hr_anti hmn)
  have hF_bound : ∀ m, 1 - ENNReal.ofReal α ≤ π₀.toMeasure (F m) := by
    intro m
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hφ_tend (hF_closed m)
    have hev : ∀ᶠ k in atTop, 1 - ENNReal.ofReal α ≤ (σ (φ k) : Measure (X × X)) (F m) :=
      eventually_atTop.mpr ⟨m, fun k hk ↦ (hπ_le (φ k)).trans <|
        measure_mono (hF_anti (hk.trans (hφ_mono.id_le k)))⟩
    have hconst : 1 - ENNReal.ofReal α ≤
        atTop.limsup fun k ↦ (σ (φ k) : Measure (X × X)) (F m) := by
      simpa only [limsup_const] using limsup_le_limsup hev
    exact hconst.trans hport
  have h_tend : Tendsto (fun m ↦ π₀.toMeasure (F m)) atTop (𝓝 (π₀.toMeasure (⋂ m, F m))) :=
    tendsto_measure_iInter_atTop (fun m ↦ (hF_closed m).measurableSet.nullMeasurableSet)
      hF_anti ⟨0, measure_ne_top _ _⟩
  rw [show (⋂ m, F m) = {z : X × X | dist z.1 z.2 ≤ β} from iInter_setOf_dist_le β] at h_tend
  exact ⟨π₀.toMeasure, hπ₀, ge_of_tendsto h_tend (Eventually.of_forall hF_bound)⟩

/-- **Strassen's closed-thickening coupling theorem (open-tail form)**: existence of a coupling
`π` with `π {z | β < dist z.1 z.2} ≤ ENNReal.ofReal α`. -/
theorem exists_isCoupling_dist_gt_le_of_forall_cthickening
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hstr : ∀ A : Set X, MeasurableSet A →
      μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α) :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      π {z : X × X | β < dist z.1 z.2} ≤ ENNReal.ofReal α :=
  let ⟨π, hπ, hle⟩ := exists_isCoupling_measure_closed_le_of_forall_cthickening hα hβ hstr
  ⟨π, hπ, (isCoupling_dist_le_iff_lt_le hπ).mp hle⟩

/-- **Strassen's closed-thickening coupling theorem (combined bounds)**: produces a single
coupling satisfying both `1 - ENNReal.ofReal α ≤ π {z | dist z.1 z.2 ≤ β}` and
`π {z | β < dist z.1 z.2} ≤ ENNReal.ofReal α`. -/
theorem exists_isCoupling_of_forall_cthickening
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hstr : ∀ A : Set X, MeasurableSet A →
      μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α) :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β} ∧
      π {z : X × X | β < dist z.1 z.2} ≤ ENNReal.ofReal α :=
  let ⟨π, hπ, hle⟩ := exists_isCoupling_measure_closed_le_of_forall_cthickening hα hβ hstr
  ⟨π, hπ, hle, (isCoupling_dist_le_iff_lt_le hπ).mp hle⟩

/-! ### 3. Full Strassen Equivalences and Closed/Open/`infDist` Variants -/

/-- **Strassen's coupling theorem (closed-thickening equivalence)** on Polish Borel spaces. -/
theorem strassen_cthickening_iff {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ A : Set X, MeasurableSet A →
      μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α) ↔
      ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
        1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β} :=
  ⟨exists_isCoupling_measure_closed_le_of_forall_cthickening hα hβ,
    fun ⟨_, hπ, hle⟩ _ hA ↦ measure_le_cthickening_add_of_isCoupling_closed hπ hle hA⟩

/-- **Strassen's coupling theorem (open-tail equivalence)** on Polish Borel spaces. -/
theorem strassen_cthickening_lt_iff {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ A : Set X, MeasurableSet A →
      μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α) ↔
      ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
        π {z : X × X | β < dist z.1 z.2} ≤ ENNReal.ofReal α :=
  ⟨exists_isCoupling_dist_gt_le_of_forall_cthickening hα hβ,
    fun ⟨_, hπ, hlt⟩ _ hA ↦ measure_le_cthickening_add_of_isCoupling hπ hlt hA⟩

private lemma forall_measurable_cthickening_iff_forall_isClosed
    {μ ν : Measure X} [IsProbabilityMeasure μ] (α β : ℝ) :
    (∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.cthickening β A) + ENNReal.ofReal α) ↔
      ∀ F : Set X, IsClosed F → μ F ≤ ν (Metric.cthickening β F) + ENNReal.ofReal α := by
  refine ⟨fun h F hF ↦ h F hF.measurableSet, fun h A hA ↦ ?_⟩
  by_contra! hlt
  have : PolishSpace X := inferInstance
  obtain ⟨K, hKA, ⟨_, hKc⟩, hμK⟩ :=
    (innerRegular_isCompact_isClosed_measurableSet_of_finite μ) hA _ hlt
  exact hμK.not_ge <| (h K hKc).trans <|
    add_le_add (measure_mono (Metric.cthickening_subset_of_subset β hKA)) le_rfl

private lemma forall_isClosed_cthickening_iff_forall_isOpen
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : ℝ} (hβ : 0 ≤ β) :
    (∀ F : Set X, IsClosed F → μ F ≤ ν (Metric.cthickening β F) + ENNReal.ofReal α) ↔
      ∀ G : Set X, IsOpen G → μ G ≤ ν (Metric.cthickening β G) + ENNReal.ofReal α := by
  refine ⟨fun h G hG ↦
    (forall_measurable_cthickening_iff_forall_isClosed α β).mpr h G hG.measurableSet,
    fun h F _ ↦ ?_⟩
  let G : ℕ → Set X := fun n ↦ Metric.thickening (1 / (n + 1 : ℝ)) F
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := fun _ ↦ by positivity
  have hbound : ∀ n : ℕ,
      μ F ≤ ν (Metric.cthickening (β + 1 / (n + 1 : ℝ)) F) + ENNReal.ofReal α := fun n ↦
    (measure_mono (Metric.self_subset_thickening (hpos n) F)).trans <|
      (h (G n) Metric.isOpen_thickening).trans <| add_le_add
        (measure_mono (cthickening_thickening_subset hβ (hpos n) F)) le_rfl
  exact ge_of_tendsto ((tendsto_measure_cthickening_add_one_div ν β F).add tendsto_const_nhds)
    (Eventually.of_forall hbound)

/-- **Strassen's coupling theorem (closed-set equivalence)** on Polish Borel spaces. -/
theorem strassen_isClosed_cthickening_iff {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ F : Set X, IsClosed F →
      μ F ≤ ν (Metric.cthickening β F) + ENNReal.ofReal α) ↔
      ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
        1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β} :=
  (forall_measurable_cthickening_iff_forall_isClosed α β).symm.trans
    (strassen_cthickening_iff hα hβ)

/-- **Strassen's coupling theorem (open-set equivalence)** on Polish Borel spaces. -/
theorem strassen_isOpen_cthickening_iff {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ G : Set X, IsOpen G →
      μ G ≤ ν (Metric.cthickening β G) + ENNReal.ofReal α) ↔
      ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
        1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β} :=
  (forall_isClosed_cthickening_iff_forall_isOpen hβ).symm.trans
    (strassen_isClosed_cthickening_iff hα hβ)

/-- **Strassen's coupling theorem via `Metric.infDist` on nonempty closed sets** on Polish Borel
spaces. Restricting to nonempty sets guards against `Metric.infDist y ∅ = 0`. -/
theorem strassen_infDist_le_iff {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ F : Set X, IsClosed F → F.Nonempty →
      μ F ≤ ν {y : X | Metric.infDist y F ≤ β} + ENNReal.ofReal α) ↔
      ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
        1 - ENNReal.ofReal α ≤ π {z : X × X | dist z.1 z.2 ≤ β} :=
  (forall_nonempty_infDist_le_iff_forall_cthickening hβ).trans
    (strassen_isClosed_cthickening_iff hα hβ)

/-- **Strassen's coupling theorem via `Metric.infDist` on nonempty open sets** on Polish Borel
spaces. -/
theorem strassen_isOpen_infDist_le_iff {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ G : Set X, IsOpen G → G.Nonempty →
      μ G ≤ ν {y : X | Metric.infDist y G ≤ β} + ENNReal.ofReal α) ↔
      ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
        π {z : X × X | β < dist z.1 z.2} ≤ ENNReal.ofReal α :=
  (forall_nonempty_infDist_le_iff_forall_cthickening hβ).trans <|
    (strassen_isOpen_cthickening_iff hα hβ).trans <|
      exists_congr fun _ ↦ and_congr_right fun hπ ↦ isCoupling_dist_le_iff_lt_le hπ

end PolishStrassen

/-! ### 4. Exact Prokhorov–Strassen Criterion for `MeasureTheory.levyProkhorovDist` -/

section ProkhorovStrassen

/-- **Prokhorov–Strassen upper bound (open-tail form)**: any coupling `π` of `μ` and `ν` satisfying
`π {z | δ < dist z.1 z.2} ≤ ENNReal.ofReal δ` certifies `levyProkhorovDist μ ν ≤ δ`. -/
theorem levyProkhorovDist_le_of_isCoupling {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) {δ : ℝ}
    (h : π {z : X × X | δ < dist z.1 z.2} ≤ ENNReal.ofReal δ) :
    levyProkhorovDist μ ν ≤ δ := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hδ0 : 0 ≤ δ := by
    by_contra! hneg
    have huniv : {z : X × X | δ < dist z.1 z.2} = univ :=
      eq_univ_of_forall fun z ↦ hneg.trans_le dist_nonneg
    rw [huniv, measure_univ, ENNReal.ofReal_of_nonpos hneg.le] at h
    simp at h
  refine levyProkhorovDist_le_of_forall_le μ ν hδ0 fun ε B hε hB ↦ ?_
  exact (measure_le_cthickening_add_of_isCoupling hπ h hB).trans <| add_le_add
    (measure_mono (Metric.cthickening_subset_thickening' (hδ0.trans_lt hε) hε B))
    (ENNReal.ofReal_le_ofReal hε.le)

/-- **Prokhorov–Strassen upper bound (closed-event form)**: any coupling `π` of `μ` and `ν` with
`1 - ENNReal.ofReal δ ≤ π {z | dist z.1 z.2 ≤ δ}` certifies `levyProkhorovDist μ ν ≤ δ`. -/
theorem levyProkhorovDist_le_of_isCoupling_closed {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [OpensMeasurableSpace (X × X)]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) {δ : ℝ}
    (h : 1 - ENNReal.ofReal δ ≤ π {z : X × X | dist z.1 z.2 ≤ δ}) :
    levyProkhorovDist μ ν ≤ δ :=
  levyProkhorovDist_le_of_isCoupling hπ ((isCoupling_dist_le_iff_lt_le hπ).mp h)

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Prokhorov–Strassen coupling attainment**: if `levyProkhorovDist μ ν ≤ δ` on a Polish Borel
space, there exists a coupling `π` of `μ` and `ν` satisfying both `1 - ENNReal.ofReal δ ≤
π {z | dist z.1 z.2 ≤ δ}` and `π {z | δ < dist z.1 z.2} ≤ ENNReal.ofReal δ`. -/
theorem exists_isCoupling_of_levyProkhorovDist_le
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : levyProkhorovDist μ ν ≤ δ) :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      1 - ENNReal.ofReal δ ≤ π {z : X × X | dist z.1 z.2 ≤ δ} ∧
      π {z : X × X | δ < dist z.1 z.2} ≤ ENNReal.ofReal δ := by
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg.trans hδ
  refine exists_isCoupling_of_forall_cthickening hδ0 hδ0 fun A hA ↦ ?_
  let r : ℕ → ℝ := fun k ↦ δ + 1 / (k + 1 : ℝ)
  have hbound : ∀ k : ℕ,
      μ A ≤ ν (Metric.cthickening (r k) A) + ENNReal.ofReal (r k) := by
    intro k
    have hrk_pos : 0 < r k := by dsimp only [r]; positivity
    have hrk_lt : levyProkhorovDist μ ν < r k :=
      hδ.trans_lt (by dsimp only [r]; linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
    have hLP_lt : levyProkhorovEDist μ ν < ENNReal.ofReal (r k) := by
      rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top μ ν)]
      exact (ENNReal.ofReal_lt_ofReal_iff hrk_pos).mpr hrk_lt
    have hleft := left_measure_le_of_levyProkhorovEDist_lt hLP_lt hA
    rw [ENNReal.toReal_ofReal hrk_pos.le] at hleft
    exact hleft.trans <| add_le_add
      (measure_mono (Metric.thickening_subset_cthickening (r k) A)) le_rfl
  exact ge_of_tendsto
    ((tendsto_measure_cthickening_add_one_div ν δ A).add (tendsto_ofReal_add_one_div δ))
    (Eventually.of_forall hbound)

/-- **Exact Prokhorov–Strassen attainment at the infimum**: for any two Borel probability measures
`μ` and `ν` on a Polish space, there exists a coupling `π` attaining `δ = levyProkhorovDist μ ν`.
-/
theorem exists_isCoupling_at_levyProkhorovDist
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      1 - ENNReal.ofReal (levyProkhorovDist μ ν) ≤
        π {z : X × X | dist z.1 z.2 ≤ levyProkhorovDist μ ν} ∧
      π {z : X × X | levyProkhorovDist μ ν < dist z.1 z.2} ≤
        ENNReal.ofReal (levyProkhorovDist μ ν) :=
  exists_isCoupling_of_levyProkhorovDist_le le_rfl

/-- **Prokhorov–Strassen equivalence**: on a Polish Borel space, `levyProkhorovDist μ ν ≤ δ` holds
if and only if there exists a coupling `π` of `μ` and `ν` with `1 - ENNReal.ofReal δ ≤
π {z | dist z.1 z.2 ≤ δ}`. -/
theorem levyProkhorovDist_le_iff_exists_isCoupling
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (δ : ℝ) :
    levyProkhorovDist μ ν ≤ δ ↔
      ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
        1 - ENNReal.ofReal δ ≤ π {z : X × X | dist z.1 z.2 ≤ δ} :=
  ⟨fun hδ ↦ let ⟨π, hπ, hle, _⟩ := exists_isCoupling_of_levyProkhorovDist_le hδ; ⟨π, hπ, hle⟩,
    fun ⟨_, hπ, hle⟩ ↦ levyProkhorovDist_le_of_isCoupling_closed hπ hle⟩

end ProkhorovStrassen

/-! ### 5. Concrete Non-Vacuity Witnesses on `ℝ` -/

section RealWitnesses

/-- Positive witness for `Measure.dirac 0` and `Measure.dirac 1`: whenever `1 ≤ β` and `0 ≤ α`,
the closed-thickening Strassen condition holds and is witnessed by `Measure.dirac (0, 1)`. -/
theorem strassen_dirac_zero_dirac_one_of_one_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) :
    (∀ A : Set ℝ, MeasurableSet A →
      Measure.dirac (0 : ℝ) A ≤
        Measure.dirac (1 : ℝ) (Metric.cthickening β A) + ENNReal.ofReal α) ∧
      TauCeti.IsCoupling (Measure.dirac ((0 : ℝ), (1 : ℝ)))
        (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ∧
      1 - ENNReal.ofReal α ≤
        Measure.dirac ((0 : ℝ), (1 : ℝ)) {z : ℝ × ℝ | dist z.1 z.2 ≤ β} := by
  have hπ : TauCeti.IsCoupling (Measure.dirac ((0 : ℝ), (1 : ℝ)))
      (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) :=
    TauCeti.isCoupling_dirac_dirac 0 1
  have hle : 1 - ENNReal.ofReal α ≤
      Measure.dirac ((0 : ℝ), (1 : ℝ)) {z : ℝ × ℝ | dist z.1 z.2 ≤ β} := by
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ {z : ℝ × ℝ | dist z.1 z.2 ≤ β} := by
      simpa only [mem_ofPred_eq, Real.dist_eq, zero_sub, abs_neg, abs_one] using hβ
    rw [Measure.dirac_apply_of_mem hmem]
    exact tsub_le_self
  refine ⟨(strassen_cthickening_iff hα (zero_le_one.trans hβ)).mpr ⟨_, hπ, hle⟩, hπ, hle⟩

/-- Separation witness for `Measure.dirac 0` and `Measure.dirac 1`: for `0 ≤ β < 1` and
`0 ≤ α < 1`, both the closed-thickening condition and coupling existence fail. -/
theorem not_strassen_dirac_zero_dirac_one_of_lt_one {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ¬ (∀ A : Set ℝ, MeasurableSet A →
      Measure.dirac (0 : ℝ) A ≤
        Measure.dirac (1 : ℝ) (Metric.cthickening β A) + ENNReal.ofReal α) ∧
      ¬ ∃ π : Measure (ℝ × ℝ),
        TauCeti.IsCoupling π (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ∧
          1 - ENNReal.ofReal α ≤ π {z : ℝ × ℝ | dist z.1 z.2 ≤ β} := by
  have hnot : ¬ (∀ A : Set ℝ, MeasurableSet A →
      Measure.dirac (0 : ℝ) A ≤
        Measure.dirac (1 : ℝ) (Metric.cthickening β A) + ENNReal.ofReal α) := by
    intro h
    have h0 := h {0} (measurableSet_singleton 0)
    have h1not : (1 : ℝ) ∉ Metric.cthickening β ({0} : Set ℝ) := by
      rw [Metric.cthickening_singleton 0 hβ0, Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_one]
      exact hβ1.not_ge
    rw [Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ)),
      Measure.dirac_apply' (1 : ℝ) Metric.isClosed_cthickening.measurableSet,
      indicator_of_notMem h1not, zero_add] at h0
    exact (ENNReal.ofReal_lt_one.mpr hα1).not_ge h0
  exact ⟨hnot, fun h ↦ hnot ((strassen_cthickening_iff hα0 hβ0).mpr h)⟩

/-- Exact Lévy–Prokhorov distance between `Measure.dirac (0 : ℝ)` and `Measure.dirac (1 : ℝ)`. -/
theorem levyProkhorovDist_dirac_zero_dirac_one :
    levyProkhorovDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
  refine le_antisymm ?_ ?_
  · exact levyProkhorovDist_le_of_isCoupling_closed (TauCeti.isCoupling_dirac_dirac 0 1)
      (strassen_dirac_zero_dirac_one_of_one_le zero_le_one le_rfl).2.2
  · by_contra! hlt
    obtain ⟨π, hπ, hle, _⟩ :=
      exists_isCoupling_at_levyProkhorovDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))
    have hdl := ENNReal.toReal_nonneg (a := levyProkhorovEDist (Measure.dirac (0 : ℝ))
      (Measure.dirac (1 : ℝ)))
    exact (not_strassen_dirac_zero_dirac_one_of_lt_one hdl hlt hdl hlt).2 ⟨π, hπ, hle⟩

/-- The two-point probability measure `(1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 2` on
`ℝ`. -/
@[expose] def halfDiracZeroTwoMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)

instance instIsProbabilityMeasureHalfDiracZeroTwoMeasure :
    IsProbabilityMeasure halfDiracZeroTwoMeasure where
  measure_univ := by simp [halfDiracZeroTwoMeasure, ENNReal.inv_two_add_inv_two]

/-- Positive two-point witness at `α = 1 / 2, β = 0`: `halfDiracZeroTwoMeasure` and
`Measure.dirac 0` satisfy Strassen's zero-radius closed-thickening condition with slack `1 / 2`
and admit a coupling placing mass at least `1 / 2` on the diagonal. -/
theorem strassen_halfDiracZeroTwo_dirac_zero :
    (∀ A : Set ℝ, MeasurableSet A →
      halfDiracZeroTwoMeasure A ≤
        Measure.dirac (0 : ℝ) (Metric.cthickening 0 A) + ENNReal.ofReal (1 / 2)) ∧
      ∃ π : Measure (ℝ × ℝ),
        TauCeti.IsCoupling π halfDiracZeroTwoMeasure (Measure.dirac (0 : ℝ)) ∧
          1 - ENNReal.ofReal (1 / 2) ≤ π {z : ℝ × ℝ | dist z.1 z.2 ≤ 0} := by
  have hstr : ∀ A : Set ℝ, MeasurableSet A →
      halfDiracZeroTwoMeasure A ≤
        Measure.dirac (0 : ℝ) (Metric.cthickening 0 A) + ENNReal.ofReal (1 / 2) := by
    intro A hA
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    by_cases h0 : (0 : ℝ) ∈ A
    · have h0c : (0 : ℝ) ∈ Metric.cthickening 0 A :=
        Metric.self_subset_cthickening (δ := 0) A h0
      rw [Measure.dirac_apply_of_mem h0c, hhalf]
      exact (measure_mono (subset_univ A)).trans <|
        (measure_univ (μ := halfDiracZeroTwoMeasure)).le.trans le_self_add
    · simp only [halfDiracZeroTwoMeasure, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' (0 : ℝ) hA, indicator_of_notMem h0, mul_zero, zero_add, hhalf]
      refine (mul_le_of_le_one_right'
        ((measure_mono (subset_univ A)).trans_eq (measure_univ (μ := Measure.dirac 2)))).trans
        le_add_self
  exact ⟨hstr, exists_isCoupling_measure_closed_le_of_forall_cthickening
    (by norm_num) le_rfl hstr⟩

/-- Sharpness witness for `halfDiracZeroTwoMeasure` and `Measure.dirac 0`: for `0 ≤ α < 1 / 2`
and `0 ≤ β < 2`, no coupling can achieve `1 - ENNReal.ofReal α ≤ π {z | dist z.1 z.2 ≤ β}`. -/
theorem not_strassen_halfDiracZeroTwo_dirac_zero_of_lt_half {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hβ2 : β < 2) :
    ¬ ∃ π : Measure (ℝ × ℝ),
      TauCeti.IsCoupling π halfDiracZeroTwoMeasure (Measure.dirac (0 : ℝ)) ∧
        1 - ENNReal.ofReal α ≤ π {z : ℝ × ℝ | dist z.1 z.2 ≤ β} := by
  rw [← strassen_cthickening_iff hα0 hβ0]
  intro h
  have h2 := h {2} (measurableSet_singleton 2)
  have h0not : (0 : ℝ) ∉ Metric.cthickening β ({2} : Set ℝ) := by
    rw [Metric.cthickening_singleton 2 hβ0, Metric.mem_closedBall, Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos zero_lt_two]
    exact hβ2.not_ge
  have hμ2 : halfDiracZeroTwoMeasure {2} = (2 : ℝ≥0∞)⁻¹ := by
    simp [halfDiracZeroTwoMeasure, Measure.dirac_apply' _ (measurableSet_singleton (2 : ℝ))]
  rw [hμ2, Measure.dirac_apply' (0 : ℝ) Metric.isClosed_cthickening.measurableSet,
    indicator_of_notMem h0not, zero_add] at h2
  have hlt : ENNReal.ofReal α < (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← one_div]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hα1
  exact hlt.not_ge h2

/-- Exact Lévy–Prokhorov distance between `halfDiracZeroTwoMeasure` and `Measure.dirac (0 : ℝ)`.
-/
theorem levyProkhorovDist_halfDiracZeroTwo_dirac_zero :
    levyProkhorovDist halfDiracZeroTwoMeasure (Measure.dirac (0 : ℝ)) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let π : Measure (ℝ × ℝ) :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ), (0 : ℝ))
    have hπ : TauCeti.IsCoupling π halfDiracZeroTwoMeasure (Measure.dirac (0 : ℝ)) := by
      have h := ((TauCeti.isCoupling_dirac_dirac (0 : ℝ) (0 : ℝ)).smul (2 : ℝ≥0∞)⁻¹).add
        ((TauCeti.isCoupling_dirac_dirac (2 : ℝ) (0 : ℝ)).smul (2 : ℝ≥0∞)⁻¹)
      rwa [← add_smul, ENNReal.inv_two_add_inv_two, one_smul] at h
    refine levyProkhorovDist_le_of_isCoupling hπ ?_
    have hU : MeasurableSet {z : ℝ × ℝ | (1 / 2 : ℝ) < dist z.1 z.2} :=
      (isOpen_lt continuous_const continuous_dist).measurableSet
    have h00 : ((0 : ℝ), (0 : ℝ)) ∉ {z : ℝ × ℝ | (1 / 2 : ℝ) < dist z.1 z.2} := by
      simp [dist_self]
    have h20 : ((2 : ℝ), (0 : ℝ)) ∈ {z : ℝ × ℝ | (1 / 2 : ℝ) < dist z.1 z.2} := by
      simp only [mem_ofPred_eq, Real.dist_eq]; norm_num
    rw [show π {z : ℝ × ℝ | (1 / 2 : ℝ) < dist z.1 z.2} = (2 : ℝ≥0∞)⁻¹ by
      dsimp only [π]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hU, Measure.dirac_apply' _ hU, indicator_of_notMem h00,
        indicator_of_mem h20, Pi.one_apply, mul_zero, zero_add, mul_one]]
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  · by_contra! hlt
    obtain ⟨π, hπ, hle, _⟩ :=
      exists_isCoupling_at_levyProkhorovDist halfDiracZeroTwoMeasure (Measure.dirac (0 : ℝ))
    have hdl : 0 ≤ levyProkhorovDist halfDiracZeroTwoMeasure (Measure.dirac (0 : ℝ)) :=
      ENNReal.toReal_nonneg
    exact not_strassen_halfDiracZeroTwo_dirac_zero_of_lt_half hdl hlt hdl
      (hlt.trans (by norm_num)) ⟨π, hπ, hle⟩

end RealWitnesses

end MeasureTheory
