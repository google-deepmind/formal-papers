/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.MeasureTheory.Function.FamilyEssSup

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import PaperLib.MeasureTheory.Constructions.FilippovSelection

/-!
# Essential Supremum of Carathéodory Families on Closed-Ball Selectors

Given a $\sigma$-finite measure space $(\Omega, \mathcal{F}, P)$ and a finite-dimensional real
normed space $E$, let $F : \Omega \times E \to \mathbb{R}$ be a Carathéodory integrand and let
$K : \Omega \to \mathbb{R}$ be measurable with $K > 0$ almost everywhere. Following Lemma 12 of
Carassus and Rásonyi (2016), this module proves under standard Lean axioms that
$S(\omega) := \sup_{\|y\| \le K(\omega)} F(\omega, y)$ is $P$-a.e. measurable and coincides
$P$-a.e. with the essential supremum over measurable selectors bounded by $K$, together with
real-interval specializations $[-K(\omega), K(\omega)]$, sub-$\sigma$-algebra restrictions
`P.trim hm`, and Lebesgue witnesses on $[0, 1]$.

## Main definitions

* `MeasureTheory.caratheodoryClosedBallFamily`: compositions `ω ↦ F ω (ξ ω)` over measurable
  selectors `ξ : Ω → E` with `‖ξ ω‖ ≤ K ω` everywhere.
* `MeasureTheory.caratheodoryClosedBallAEFamily`: compositions `ω ↦ F ω (ξ ω)` over measurable
  selectors `ξ : Ω → E` with `‖ξ ω‖ ≤ K ω` `P`-almost everywhere.
* `MeasureTheory.caratheodoryIccFamily`: real-interval specialization with `|ξ ω| ≤ K ω`
  everywhere.

## Main results

* `MeasureTheory.sSup_continuous_image_closedBall_eq_iSup`,
  `MeasureTheory.aemeasurable_sSup_closedBall_of_caratheodory`,
  `MeasureTheory.measurable_sSup_closedBall_of_caratheodory`: countable dense representation and
  (`AE`)measurability of the pointwise closed-ball supremum.
* `MeasureTheory.isFamilyEssSup_caratheodory_closedBall_ae`,
  `MeasureTheory.familyEssSup_caratheodory_closedBall_ae`,
  `MeasureTheory.isFamilyEssSup_caratheodory_closedBall`,
  `MeasureTheory.familyEssSup_caratheodory_closedBall`: Carassus–Rásonyi Lemma 12 for both
  a.e.-bounded and everywhere-bounded measurable selectors.
* `MeasureTheory.isFamilyEssSup_caratheodory_Icc`, `MeasureTheory.familyEssSup_caratheodory_Icc`,
  `MeasureTheory.isFamilyEssSup_trim_caratheodory_closedBall`,
  `MeasureTheory.familyEssSup_trim_caratheodory_closedBall`,
  `MeasureTheory.isFamilyEssSup_trim_caratheodory_Icc`,
  `MeasureTheory.familyEssSup_trim_caratheodory_Icc`,
  `MeasureTheory.measurable_sSup_Icc_of_trim_caratheodory`, `MeasureTheory.sSup_Icc_trim_ae_le`,
  `MeasureTheory.familyEssSup_trim_caratheodory_Icc_of_ae_continuous`: real-interval and
  sub-$\sigma$-algebra (`P.trim hm`) specializations.
* `MeasureTheory.familyEssSup_caratheodory_mul_unitInterval_ae_eq`,
  `MeasureTheory.familyEssSup_caratheodory_mul_unitInterval_completion_ae_eq`,
  `MeasureTheory.exists_trim_isComplete_not_isFamilyEssSup_caratheodory_Icc`: Lebesgue-measure
  witnesses on `[0, 1]` and sharpness of `(P.trim hm)`-a.e. continuity.

## References

* L. Carassus and M. Rásonyi, *Maximization of non-concave utility functions in discrete-time
  financial market models*, Math. Oper. Res. **41** (2016), 146–173.
  `doi:10.1287/moor.2015.0720`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren Math. Wiss. **317**,
  Springer-Verlag, Berlin, 1998. `doi:10.1007/978-3-642-02431-3`.
* C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Math. **580**, Springer-Verlag, Berlin–New York, 1977. `doi:10.1007/bfb0087685`.
* Lóránt Nagy, Miklós Rásonyi, *On the utility problem in a market where price impact is
  transient*, arXiv:2511.12093 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Selector Families for Carathéodory Integrands -/

section Families

/-- The family of measurable-selector compositions `ω ↦ F ω (ξ ω)` where `ξ : Ω → E` is
measurable and satisfies `‖ξ ω‖ ≤ K ω` everywhere. -/
def caratheodoryClosedBallFamily {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Norm E] (F : Ω → E → ℝ) (K : Ω → ℝ) : Set (Ω → ℝ) :=
  {U : Ω → ℝ | ∃ ξ : Ω → E, Measurable[mΩ] ξ ∧ (∀ ω, ‖ξ ω‖ ≤ K ω) ∧ U = fun ω ↦ F ω (ξ ω)}

/-- Definitional unfolding of `MeasureTheory.caratheodoryClosedBallFamily`. -/
theorem caratheodoryClosedBallFamily_def {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [Norm E] (F : Ω → E → ℝ) (K : Ω → ℝ) :
    caratheodoryClosedBallFamily F K =
      {U : Ω → ℝ | ∃ ξ : Ω → E, Measurable[mΩ] ξ ∧ (∀ ω, ‖ξ ω‖ ≤ K ω) ∧
        U = fun ω ↦ F ω (ξ ω)} := by rfl

/-- Membership characterization for `MeasureTheory.caratheodoryClosedBallFamily`. -/
@[simp, grind =]
theorem mem_caratheodoryClosedBallFamily_iff {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [Norm E] {F : Ω → E → ℝ} {K : Ω → ℝ} {U : Ω → ℝ} :
    U ∈ caratheodoryClosedBallFamily F K ↔
      ∃ ξ : Ω → E, Measurable[mΩ] ξ ∧ (∀ ω, ‖ξ ω‖ ≤ K ω) ∧ U = fun ω ↦ F ω (ξ ω) :=
  Iff.rfl

/-- The family of measurable-selector compositions `ω ↦ F ω (ξ ω)` where `ξ : Ω → E` is
measurable and satisfies `‖ξ ω‖ ≤ K ω` `P`-almost everywhere. -/
def caratheodoryClosedBallAEFamily {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Norm E] (P : Measure Ω) (F : Ω → E → ℝ) (K : Ω → ℝ) : Set (Ω → ℝ) :=
  {U : Ω → ℝ |
    ∃ ξ : Ω → E, Measurable[mΩ] ξ ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ ≤ K ω) ∧ U = fun ω ↦ F ω (ξ ω)}

/-- Definitional unfolding of `MeasureTheory.caratheodoryClosedBallAEFamily`. -/
theorem caratheodoryClosedBallAEFamily_def {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [Norm E] (P : Measure Ω) (F : Ω → E → ℝ) (K : Ω → ℝ) :
    caratheodoryClosedBallAEFamily P F K =
      {U : Ω → ℝ | ∃ ξ : Ω → E, Measurable[mΩ] ξ ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ ≤ K ω) ∧
        U = fun ω ↦ F ω (ξ ω)} := by rfl

/-- Membership characterization for `MeasureTheory.caratheodoryClosedBallAEFamily`. -/
@[simp, grind =]
theorem mem_caratheodoryClosedBallAEFamily_iff {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [Norm E] {P : Measure Ω} {F : Ω → E → ℝ} {K : Ω → ℝ} {U : Ω → ℝ} :
    U ∈ caratheodoryClosedBallAEFamily P F K ↔
      ∃ ξ : Ω → E, Measurable[mΩ] ξ ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ ≤ K ω) ∧ U = fun ω ↦ F ω (ξ ω) :=
  Iff.rfl

/-- The family of measurable-selector compositions `ω ↦ F ω (ξ ω)` for real-valued measurable
selectors `ξ : Ω → ℝ` satisfying `|ξ ω| ≤ K ω` everywhere. -/
def caratheodoryIccFamily {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Ω → ℝ → ℝ) (K : Ω → ℝ) :
    Set (Ω → ℝ) :=
  {U : Ω → ℝ | ∃ ξ : Ω → ℝ, Measurable[mΩ] ξ ∧ (∀ ω, |ξ ω| ≤ K ω) ∧ U = fun ω ↦ F ω (ξ ω)}

/-- Definitional unfolding of `MeasureTheory.caratheodoryIccFamily`. -/
theorem caratheodoryIccFamily_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Ω → ℝ → ℝ)
    (K : Ω → ℝ) :
    caratheodoryIccFamily F K =
      {U : Ω → ℝ | ∃ ξ : Ω → ℝ, Measurable[mΩ] ξ ∧ (∀ ω, |ξ ω| ≤ K ω) ∧
        U = fun ω ↦ F ω (ξ ω)} := by rfl

/-- Membership characterization for `MeasureTheory.caratheodoryIccFamily`. -/
@[simp, grind =]
theorem mem_caratheodoryIccFamily_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    {K : Ω → ℝ} {U : Ω → ℝ} :
    U ∈ caratheodoryIccFamily F K ↔
      ∃ ξ : Ω → ℝ, Measurable[mΩ] ξ ∧ (∀ ω, |ξ ω| ≤ K ω) ∧ U = fun ω ↦ F ω (ξ ω) :=
  Iff.rfl

/-- `MeasureTheory.caratheodoryIccFamily` coincides with
`MeasureTheory.caratheodoryClosedBallFamily` specialized to `E = ℝ`. -/
theorem caratheodoryIccFamily_eq_caratheodoryClosedBallFamily {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ) (K : Ω → ℝ) :
    caratheodoryIccFamily (mΩ := mΩ) F K = caratheodoryClosedBallFamily (mΩ := mΩ) F K := by
  ext U
  simp only [mem_caratheodoryIccFamily_iff, mem_caratheodoryClosedBallFamily_iff,
    Real.norm_eq_abs]

end Families

/-! ### 2. Countable Representation and Measurability of the Closed-Ball Supremum -/

section PointwiseSupMeasurability

private lemma dense_closure_inter_open {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : Dense s) (ht : IsOpen t) : closure (s ∩ t) = closure t := by
  refine subset_antisymm (closure_mono inter_subset_right) fun x hx ↦ ?_
  refine mem_closure_iff.mpr fun U hU hxU ↦ ?_
  have hUt : (U ∩ t).Nonempty := mem_closure_iff.mp hx U hU hxU
  obtain ⟨y, ⟨hyU, hyt⟩, hys⟩ := hs.inter_open_nonempty (U ∩ t) (hU.inter ht) hUt
  exact ⟨y, hyU, hys, hyt⟩

/-- On a finite-dimensional real normed space `E`, if `f : E → ℝ` is continuous, `0 < r`, and
`d : ℕ → E` has dense range, then `sSup (f '' Metric.closedBall 0 r)` equals the countable
supremum `⨆ i : ℕ, if ‖d i‖ < r then f (d i) else f 0`. -/
theorem sSup_continuous_image_closedBall_eq_iSup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) {d : ℕ → E} (hd : DenseRange d) :
    sSup (f '' Metric.closedBall (0 : E) r) =
      ⨆ i : ℕ, if ‖d i‖ < r then f (d i) else f 0 := by
  let g : ℕ → ℝ := fun i ↦ if ‖d i‖ < r then f (d i) else f 0
  have hcomp : IsCompact (Metric.closedBall (0 : E) r) := isCompact_closedBall (0 : E) r
  have himg_ne : (f '' Metric.closedBall (0 : E) r).Nonempty :=
    ⟨f 0, 0, Metric.mem_closedBall_self hr.le, rfl⟩
  have himg_bdd : BddAbove (f '' Metric.closedBall (0 : E) r) := (hcomp.image hf).bddAbove
  have hg_mem : ∀ i : ℕ, g i ∈ f '' Metric.closedBall (0 : E) r := fun i ↦ by
    dsimp only [g]
    split_ifs with hlt
    · exact ⟨d i, mem_closedBall_zero_iff.mpr hlt.le, rfl⟩
    · exact ⟨0, Metric.mem_closedBall_self hr.le, rfl⟩
  have hg_bdd : BddAbove (Set.range g) := by
    obtain ⟨M, hM⟩ := himg_bdd
    exact ⟨M, fun _ ⟨i, hi⟩ ↦ hi ▸ hM (hg_mem i)⟩
  refine le_antisymm ?_ (ciSup_le fun i ↦ le_csSup himg_bdd (hg_mem i))
  refine csSup_le himg_ne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hclos : Metric.closedBall (0 : E) r = closure (Set.range d ∩ Metric.ball (0 : E) r) := by
    rw [← closure_ball (0 : E) hr.ne', dense_closure_inter_open hd Metric.isOpen_ball]
  have hx_clos : x ∈ closure (Set.range d ∩ Metric.ball (0 : E) r) := hclos ▸ hx
  have hsub : Set.range d ∩ Metric.ball (0 : E) r ⊆ f ⁻¹' Set.Iic (⨆ i : ℕ, g i) := by
    rintro y ⟨⟨i, rfl⟩, hy_ball⟩
    have hlt : ‖d i‖ < r := mem_ball_zero_iff.mp hy_ball
    have hgi : f (d i) = g i := by
      dsimp only [g]
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot).symm
    rw [mem_preimage, mem_Iic, hgi]
    exact le_ciSup hg_bdd i
  exact (closure_minimal hsub (isClosed_Iic.preimage hf)) hx_clos

private noncomputable def caratheodoryDenseSup {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : Ω → E → ℝ) (K : Ω → ℝ) (ω : Ω) : ℝ :=
  let d : ℕ → E := TopologicalSpace.denseSeq E
  ⨆ i : ℕ, if ‖d i‖ < K ω then F ω (d i) else F ω 0

private lemma measurable_caratheodoryDenseSup {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → E → ℝ} {K : Ω → ℝ} (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) :
    Measurable (caratheodoryDenseSup F K) := by
  refine Measurable.iSup fun i ↦ ?_
  let y : E := TopologicalSpace.denseSeq E i
  exact Measurable.ite (measurableSet_lt measurable_const hK_meas) (hmeas y) (hmeas 0)

private lemma sSup_closedBall_ae_eq_caratheodoryDenseSup {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → E → ℝ} {K : Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (F ω))
    (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) =ᵐ[P]
      caratheodoryDenseSup F K := by
  filter_upwards [hcont, hK_pos] with ω hω_cont hω_pos
  exact sSup_continuous_image_closedBall_eq_iSup hω_cont hω_pos
    (TopologicalSpace.denseRange_denseSeq E)

/-- Pointwise closed-ball supremum of a Carathéodory integrand is `P`-almost everywhere
measurable (`AEMeasurable`) for every finite-dimensional real normed space `E`. -/
theorem aemeasurable_sSup_closedBall_of_caratheodory {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → E → ℝ} {K : Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (F ω))
    (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y)) (hK_meas : Measurable K)
    (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    AEMeasurable (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) P :=
  (measurable_caratheodoryDenseSup hmeas hK_meas).aemeasurable.congr
    (sSup_closedBall_ae_eq_caratheodoryDenseSup hcont hK_pos).symm

/-- When `P` is complete, the pointwise closed-ball supremum of a Carathéodory integrand is
genuinely `Measurable`. -/
theorem measurable_sSup_closedBall_of_caratheodory {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [P.IsComplete] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    Measurable (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) :=
  (aemeasurable_sSup_closedBall_of_caratheodory hcont hmeas hK_meas
    hK_pos).nullMeasurable.measurable_of_complete

end PointwiseSupMeasurability

/-! ### 3. Carassus–Rásonyi Lemma 12 on Complete and General $\sigma$-Finite Spaces -/

section CaratheodoryEssSupMain

private lemma caratheodory_joint_mod {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {F : Ω → E → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (F ω))
    (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y)) :
    ∃ G : E × Ω → ℝ, Measurable G ∧ ∀ᵐ ω ∂P, ∀ y : E, G (y, ω) = F ω y :=
  exists_measurable_eq_ae_of_ae_continuous_of_measurable_denseSeq
    (f := fun p : E × Ω ↦ F p.2 p.1) (TopologicalSpace.denseRange_denseSeq E) hcont
    fun i ↦ hmeas (TopologicalSpace.denseSeq E i)

private lemma aemeasurable_selector_of_caratheodory {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    {ξ : Ω → E} (hξ : Measurable ξ) :
    AEMeasurable (fun ω ↦ F ω (ξ ω)) P := by
  obtain ⟨G, hG_meas, hG_ae⟩ := caratheodory_joint_mod hcont hmeas
  refine ⟨fun ω ↦ G (ξ ω, ω), hG_meas.comp (hξ.prodMk measurable_id), ?_⟩
  filter_upwards [hG_ae] with ω hω
  exact (hω (ξ ω)).symm

private lemma selector_ae_le_sSup_closedBall {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → E → ℝ} {K : Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (F ω))
    {ξ : Ω → E} (hξ_le : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ K ω) :
    (fun ω ↦ F ω (ξ ω)) ≤ᵐ[P] fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) := by
  filter_upwards [hcont, hξ_le] with ω hω_cont hω_le
  have hbdd : BddAbove ((F ω) '' Metric.closedBall (0 : E) (K ω)) :=
    ((isCompact_closedBall (0 : E) (K ω)).image hω_cont).bddAbove
  exact le_csSup hbdd ⟨ξ ω, mem_closedBall_zero_iff.mpr hω_le, rfl⟩

private lemma exists_graph_superlevel_of_not_sSup_ae_le {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hK_meas : Measurable K)
    (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) {G : E × Ω → ℝ} (hG_meas : Measurable G)
    (hG_ae : ∀ᵐ ω ∂P, ∀ y : E, G (y, ω) = F ω y) {S_m f : Ω → ℝ}
    (hS_m : Measurable S_m)
    (hS_ae : (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) =ᵐ[P] S_m)
    (hf_meas : Measurable f)
    (hnot : ¬ (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) ≤ᵐ[P] f) :
    ∃ (ε : ℝ) (A' : Set Ω), 0 < ε ∧ MeasurableSet A' ∧ P A' ≠ 0 ∧
      (∀ ω ∈ A', ∀ y : E, G (y, ω) = F ω y) ∧
      let Φ : Ω → Set E := fun ω ↦ {y : E | ω ∈ A' ∧ ‖y‖ ≤ K ω ∧ f ω + ε ≤ G (y, ω)}
      MeasurableSet (SetValuedMap.graph Φ) ∧ A' ⊆ SetValuedMap.dom Φ := by
  -- Step 1: Extract a measurable superlevel `{f + ε ≤ S_m}` of positive `P`-measure.
  have hnot_m : ¬ S_m ≤ᵐ[P] f := fun hle ↦ hnot (hS_ae.le.trans hle)
  have h_pos_meas : P {ω : Ω | f ω < S_m ω} ≠ 0 := by
    intro h0
    apply hnot_m
    rw [EventuallyLE, ae_iff]
    convert h0 using 2
    ext ω
    simp [not_le]
  have hunion : {ω : Ω | f ω < S_m ω} =
      ⋃ n : ℕ, {ω : Ω | f ω + 1 / ((n : ℝ) + 1) ≤ S_m ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hunion] at h_pos_meas
  have hex : ∃ n : ℕ, P {ω : Ω | f ω + 1 / ((n : ℝ) + 1) ≤ S_m ω} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact h_pos_meas (measure_iUnion_null hnone)
  obtain ⟨n, hn⟩ := hex
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let A : Set Ω := {ω : Ω | f ω + ε ≤ S_m ω}
  have hA_meas : MeasurableSet A := measurableSet_le (hf_meas.add_const ε) hS_m
  -- Step 2: Excise a measurable hull of the exceptional null set while preserving `P A' ≠ 0`.
  let N : Set Ω :=
    {ω : Ω | ¬ (Continuous (F ω) ∧ 0 < K ω ∧ (∀ y : E, G (y, ω) = F ω y) ∧
      sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) = S_m ω)}
  have hN_null : P N = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [hcont, hK_pos, hG_ae, hS_ae] with ω h1 h2 h3 h4
    exact fun hbad ↦ hbad ⟨h1, h2, h3, h4⟩
  let M : Set Ω := toMeasurable P N
  have hM_null : P M = 0 := by rw [measure_toMeasurable, hN_null]
  let A' : Set Ω := A \ M
  have hA'_meas : MeasurableSet A' := hA_meas.diff (measurableSet_toMeasurable P N)
  have hA'_ne : P A' ≠ 0 := by
    intro h0
    have hle : P A ≤ P A' + P M :=
      (measure_mono fun ω hω ↦
        (em (ω ∈ M)).symm.imp (fun hM ↦ ⟨hω, hM⟩) id).trans (measure_union_le A' M)
    rw [h0, hM_null, add_zero] at hle
    exact hn (le_antisymm hle bot_le)
  have hA'_good : ∀ ω ∈ A',
      Continuous (F ω) ∧ 0 < K ω ∧ (∀ y : E, G (y, ω) = F ω y) ∧
        sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) = S_m ω := by
    intro ω hω
    by_contra hbad
    exact hω.2 (subset_toMeasurable P N hbad)
  -- Step 3: Show the superlevel multifunction has measurable graph and covers `A'`.
  let Φ : Ω → Set E := fun ω ↦ {y : E | ω ∈ A' ∧ ‖y‖ ≤ K ω ∧ f ω + ε ≤ G (y, ω)}
  have hΦ_graph : MeasurableSet (SetValuedMap.graph Φ) := by
    have h_eq : SetValuedMap.graph Φ =
        (Prod.fst ⁻¹' A') ∩ {p : Ω × E | ‖p.2‖ ≤ K p.1} ∩
          {p : Ω × E | f p.1 + ε ≤ G (p.2, p.1)} := by
      ext ⟨ω, y⟩
      simp only [SetValuedMap.mem_graph_iff, Φ, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      tauto
    rw [h_eq]
    exact ((measurable_fst hA'_meas).inter (measurableSet_le
      (continuous_norm.measurable.comp measurable_snd) (hK_meas.comp measurable_fst))).inter
      (measurableSet_le ((hf_meas.comp measurable_fst).add_const ε)
        (hG_meas.comp measurable_swap))
  have hA'_dom : A' ⊆ SetValuedMap.dom Φ := by
    intro ω hω
    obtain ⟨hω_cont, hω_pos, hω_G, hω_S⟩ := hA'_good ω hω
    have hne : (Metric.closedBall (0 : E) (K ω)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hω_pos.le⟩
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
      (isCompact_closedBall (0 : E) (K ω)).exists_isMaxOn hne hω_cont.continuousOn
    have hy₀_sSup : sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) ≤ F ω y₀ := by
      refine csSup_le ⟨F ω 0, 0, Metric.mem_closedBall_self hω_pos.le, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hy₀_max hz
    refine SetValuedMap.mem_dom_iff.mpr ⟨y₀, hω, mem_closedBall_zero_iff.mp hy₀_mem, ?_⟩
    rw [hω_G y₀]
    linarith [hω_S, hy₀_sSup, show f ω + ε ≤ S_m ω from hω.1]
  exact ⟨ε, A', hε_pos, hA'_meas, hA'_ne, fun ω hω ↦ (hA'_good ω hω).2.2.1, hΦ_graph, hA'_dom⟩

private lemma exists_witness_in_nonnull_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A' : Set Ω} (hA'_ne : P A' ≠ 0) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) :
    ∃ ω ∈ A', Q ω := by
  by_contra hnone
  push Not at hnone
  exact hA'_ne (measure_mono_null (fun ω hω ↦ hnone ω hω) (ae_iff.mp hQ))

private lemma false_of_caratheodory_selector {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → E → ℝ} {G : E × Ω → ℝ} {f : Ω → ℝ} {A' : Set Ω} {ε : ℝ}
    (hε_pos : 0 < ε) (hA'_ne : P A' ≠ 0) (hA'_G : ∀ ω ∈ A', ∀ y : E, G (y, ω) = F ω y)
    {η ξ' : Ω → E} (hξ'_on : ∀ ω ∈ A', ξ' ω = η ω)
    (hη_bound : ∀ᵐ ω ∂P, ω ∈ A' → f ω + ε ≤ G (η ω, ω))
    (hU'_le_f : (fun ω ↦ F ω (ξ' ω)) ≤ᵐ[P] f) :
    False := by
  obtain ⟨ω, hωA, hω_bd, hω_le⟩ := exists_witness_in_nonnull_set hA'_ne (hη_bound.and hU'_le_f)
  have hU'_eq : F ω (ξ' ω) = G (η ω, ω) := by
    rw [hξ'_on ω hωA, hA'_G ω hωA]
  linarith [hω_bd hωA]

private lemma caratheodoryFamily_essSup_aux {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SigmaFinite P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_mem : ∀ U ∈ 𝒰, ∃ ξ : Ω → E, Measurable ξ ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ ≤ K ω) ∧
      U = fun ω ↦ F ω (ξ ω)) :
    IsFamilyEssSup P 𝒰 (familyEssSup P 𝒰) ∧
      familyEssSup P 𝒰 ≤ᵐ[P] fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) := by
  have h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U P := by
    rintro U hU
    obtain ⟨ξ, hξ_meas, _, rfl⟩ := h𝒰_mem U hU
    exact aemeasurable_selector_of_caratheodory hcont hmeas hξ_meas
  have hS_meas := aemeasurable_sSup_closedBall_of_caratheodory hcont hmeas hK_meas hK_pos
  have hU_le_S : ∀ U ∈ 𝒰,
      U ≤ᵐ[P] fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) := by
    rintro U hU
    obtain ⟨ξ, _, hξ_le, rfl⟩ := h𝒰_mem U hU
    exact selector_ae_le_sSup_closedBall hcont hξ_le
  have hf := isFamilyEssSup_familyEssSup h𝒰_ne h𝒰_meas ⟨_, hS_meas, hU_le_S⟩
  exact ⟨hf, hf.ae_le hS_meas hU_le_S⟩

private lemma caratheodoryClosedBallAEFamily_essSup_aux {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    IsFamilyEssSup P (caratheodoryClosedBallAEFamily P F K)
        (familyEssSup P (caratheodoryClosedBallAEFamily P F K)) ∧
      familyEssSup P (caratheodoryClosedBallAEFamily P F K) ≤ᵐ[P]
        fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) :=
  caratheodoryFamily_essSup_aux hcont hmeas hK_meas hK_pos
    ⟨fun ω ↦ F ω 0, 0, measurable_const, hK_pos.mono fun _ h ↦ by simpa using h.le, rfl⟩
    fun _ hU ↦ hU

private lemma caratheodoryClosedBallFamily_essSup_aux {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    IsFamilyEssSup P (caratheodoryClosedBallFamily F K)
        (familyEssSup P (caratheodoryClosedBallFamily F K)) ∧
      familyEssSup P (caratheodoryClosedBallFamily F K) ≤ᵐ[P]
        fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) :=
  caratheodoryFamily_essSup_aux hcont hmeas hK_meas hK_pos
    ⟨fun ω ↦ F ω 0, 0, measurable_const, fun ω ↦ by simpa using hK_nonneg ω, rfl⟩
    fun _ ⟨ξ, hξ_m, hξ_le, hU⟩ ↦ ⟨ξ, hξ_m, ae_of_all P hξ_le, hU⟩

/-- **Carassus–Rásonyi Lemma 12 (a.e.-bounded selector form)**: on any $\sigma$-finite measure
space `(Ω, P)` and finite-dimensional real normed space `E`, if `F : Ω → E → ℝ` is continuous in
`y` for `P`-a.e. `ω` and measurable in `ω` for each `y`, and `K : Ω → ℝ` is measurable and
`P`-a.e. positive, then `ω ↦ sSup ((F ω) '' Metric.closedBall 0 (K ω))` is a `P`-essential
supremum of `caratheodoryClosedBallAEFamily P F K`. -/
theorem isFamilyEssSup_caratheodory_closedBall_ae {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    IsFamilyEssSup P (caratheodoryClosedBallAEFamily P F K)
      (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) := by
  classical
  let 𝒰 := caratheodoryClosedBallAEFamily P F K
  let S : Ω → ℝ := fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))
  let f : Ω → ℝ := familyEssSup P 𝒰
  obtain ⟨hf_ess, hf_le_S⟩ :=
    caratheodoryClosedBallAEFamily_essSup_aux hcont hmeas hK_meas hK_pos
  have hS_le_f : S ≤ᵐ[P] f := by
    by_contra hnot
    obtain ⟨G, hG_meas, hG_ae⟩ := caratheodory_joint_mod hcont hmeas
    obtain ⟨ε, A', hε_pos, hA'_meas, hA'_ne, hA'_G, hΦ_graph, hA'_dom⟩ :=
      exists_graph_superlevel_of_not_sSup_ae_le hcont hK_meas hK_pos hG_meas hG_ae
        (measurable_caratheodoryDenseSup hmeas hK_meas)
        (sSup_closedBall_ae_eq_caratheodoryDenseSup hcont hK_pos)
        (measurable_familyEssSup P 𝒰) hnot
    obtain ⟨η, hη_meas, hη_dom⟩ := exists_measurable_ae_mem_dom_of_measurableSet_graph P hΦ_graph
    let ξ' : Ω → E := fun ω ↦ if ω ∈ A' then η ω else 0
    have hξ'_meas : Measurable ξ' := Measurable.ite hA'_meas hη_meas measurable_const
    have hξ'_le : ∀ᵐ ω ∂P, ‖ξ' ω‖ ≤ K ω := by
      filter_upwards [hη_dom, hK_pos] with ω hω_dom hω_pos
      dsimp only [ξ']; split_ifs with hωA
      · exact (hω_dom (hA'_dom hωA)).2.1
      · simpa using hω_pos.le
    exact false_of_caratheodory_selector hε_pos hA'_ne hA'_G (fun _ hωA ↦ by simp [ξ', hωA])
      (hη_dom.mono fun ω hω hωA ↦ (hω (hA'_dom hωA)).2.2)
      (hf_ess.le_ae ⟨ξ', hξ'_meas, hξ'_le, rfl⟩)
  exact hf_ess.congr_ae (hf_le_S.antisymm hS_le_f)

/-- **Carassus–Rásonyi Lemma 12 (`familyEssSup` form, a.e.-bounded selectors)**: under the
hypotheses of `isFamilyEssSup_caratheodory_closedBall_ae`, `familyEssSup P` coincides `P`-almost
everywhere with `ω ↦ sSup ((F ω) '' Metric.closedBall 0 (K ω))`. -/
theorem familyEssSup_caratheodory_closedBall_ae {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    familyEssSup P (caratheodoryClosedBallAEFamily P F K) =ᵐ[P]
      fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) :=
  (caratheodoryClosedBallAEFamily_essSup_aux hcont hmeas hK_meas hK_pos).1.ae_eq
    (isFamilyEssSup_caratheodory_closedBall_ae hcont hmeas hK_meas hK_pos)

/-- **Carassus–Rásonyi Lemma 12 (everywhere-bounded selector form)**: on a complete
$\sigma$-finite measure space `(Ω, P)` and finite-dimensional real normed space `E`, if
`F : Ω → E → ℝ` is continuous in `y` for `P`-a.e. `ω` and measurable in `ω` for each `y`, and
`K : Ω → ℝ` is measurable, everywhere nonnegative, and `P`-a.e. positive, then
`ω ↦ sSup ((F ω) '' Metric.closedBall 0 (K ω))` is a `P`-essential supremum of
`caratheodoryClosedBallFamily F K`. -/
theorem isFamilyEssSup_caratheodory_closedBall {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] [P.IsComplete] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    IsFamilyEssSup P (caratheodoryClosedBallFamily F K)
      (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) := by
  classical
  let 𝒰 := caratheodoryClosedBallFamily F K
  let S : Ω → ℝ := fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))
  let f : Ω → ℝ := familyEssSup P 𝒰
  obtain ⟨hf_ess, hf_le_S⟩ :=
    caratheodoryClosedBallFamily_essSup_aux hcont hmeas hK_meas hK_nonneg hK_pos
  have hS_le_f : S ≤ᵐ[P] f := by
    by_contra hnot
    obtain ⟨G, hG_meas, hG_ae⟩ := caratheodory_joint_mod hcont hmeas
    obtain ⟨ε, A', hε_pos, hA'_meas, hA'_ne, hA'_G, hΦ_graph, hA'_dom⟩ :=
      exists_graph_superlevel_of_not_sSup_ae_le hcont hK_meas hK_pos hG_meas hG_ae
        (measurable_caratheodoryDenseSup hmeas hK_meas)
        (sSup_closedBall_ae_eq_caratheodoryDenseSup hcont hK_pos)
        (measurable_familyEssSup P 𝒰) hnot
    obtain ⟨η, hη_meas, hη_dom⟩ := exists_measurable_mem_dom_of_measurableSet_graph P hΦ_graph
    let ξ' : Ω → E := fun ω ↦ if ω ∈ A' then η ω else 0
    have hξ'_meas : Measurable ξ' := Measurable.ite hA'_meas hη_meas measurable_const
    have hξ'_le : ∀ ω, ‖ξ' ω‖ ≤ K ω := fun ω ↦ by
      dsimp only [ξ']; split_ifs with hωA
      · exact (hη_dom ω (hA'_dom hωA)).2.1
      · simpa using hK_nonneg ω
    exact false_of_caratheodory_selector hε_pos hA'_ne hA'_G (fun _ hωA ↦ by simp [ξ', hωA])
      (ae_of_all P fun ω hωA ↦ (hη_dom ω (hA'_dom hωA)).2.2)
      (hf_ess.le_ae ⟨ξ', hξ'_meas, hξ'_le, rfl⟩)
  exact hf_ess.congr_ae (hf_le_S.antisymm hS_le_f)

/-- **Carassus–Rásonyi Lemma 12 (`familyEssSup` form)**: on a complete $\sigma$-finite measure
space `(Ω, P)`, `familyEssSup P (caratheodoryClosedBallFamily F K)` coincides `P`-almost
everywhere with `ω ↦ sSup ((F ω) '' Metric.closedBall 0 (K ω))`. -/
theorem familyEssSup_caratheodory_closedBall {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] [P.IsComplete] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : E, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    familyEssSup P (caratheodoryClosedBallFamily F K) =ᵐ[P]
      fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) :=
  (caratheodoryClosedBallFamily_essSup_aux hcont hmeas hK_meas hK_nonneg hK_pos).1.ae_eq
    (isFamilyEssSup_caratheodory_closedBall hcont hmeas hK_meas hK_nonneg hK_pos)

end CaratheodoryEssSupMain

/-! ### 4. Real-Interval Specialization and Sub-σ-Algebra Restrictions -/

section IccAndTrim

private lemma sSup_Icc_eq_sSup_closedBall {Ω : Type*} (F : Ω → ℝ → ℝ) (K : Ω → ℝ) :
    (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) =
      fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : ℝ) (K ω)) := by
  ext ω; rw [Real.closedBall_zero_eq_Icc]

/-- One-dimensional closed-interval form of `isFamilyEssSup_caratheodory_closedBall`: for
`F : Ω → ℝ → ℝ`, `ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))` is a `P`-essential supremum of
`caratheodoryIccFamily F K`. -/
theorem isFamilyEssSup_caratheodory_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SigmaFinite P] [P.IsComplete] {F : Ω → ℝ → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : ℝ, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    IsFamilyEssSup P (caratheodoryIccFamily F K)
      (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) := by
  rw [caratheodoryIccFamily_eq_caratheodoryClosedBallFamily, sSup_Icc_eq_sSup_closedBall]
  exact isFamilyEssSup_caratheodory_closedBall hcont hmeas hK_meas hK_nonneg hK_pos

/-- One-dimensional closed-interval form of `familyEssSup_caratheodory_closedBall`: on a
complete $\sigma$-finite space `(Ω, P)`, `familyEssSup P (caratheodoryIccFamily F K)` equals
`ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))` `P`-almost everywhere. -/
theorem familyEssSup_caratheodory_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SigmaFinite P] [P.IsComplete] {F : Ω → ℝ → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω)) (hmeas : ∀ y : ℝ, Measurable (fun ω ↦ F ω y))
    (hK_meas : Measurable K) (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    familyEssSup P (caratheodoryIccFamily F K) =ᵐ[P]
      fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω)) := by
  rw [caratheodoryIccFamily_eq_caratheodoryClosedBallFamily, sSup_Icc_eq_sSup_closedBall]
  exact familyEssSup_caratheodory_closedBall hcont hmeas hK_meas hK_nonneg hK_pos

private lemma ae_trim_pos_of_measurable {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (hm : m ≤ m₀) {K : Ω → ℝ} (hK_meas : Measurable[m] K)
    (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    ∀ᵐ ω ∂(P.trim hm), 0 < K ω := by
  have hset : MeasurableSet[m] {ω : Ω | ¬ 0 < K ω} := (hK_meas measurableSet_Ioi).compl
  rw [ae_iff, trim_measurableSet_eq hm hset]
  exact ae_iff.mp hK_pos

/-- Sub-$\sigma$-algebra (`P.trim hm`) Carassus–Rásonyi essential-supremum characterization on a
general finite-dimensional real normed space `E`. -/
theorem isFamilyEssSup_trim_caratheodory_closedBall {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] [(P.trim hm).IsComplete]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂(P.trim hm), Continuous (F ω))
    (hmeas : ∀ y : E, Measurable[m] (fun ω ↦ F ω y)) (hK_meas : Measurable[m] K)
    (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    @IsFamilyEssSup Ω m (P.trim hm) (caratheodoryClosedBallFamily (mΩ := m) F K)
      (fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω))) :=
  @isFamilyEssSup_caratheodory_closedBall Ω E m (P.trim hm) _ _ _ _ _ _ _ F K
    hcont hmeas hK_meas hK_nonneg (ae_trim_pos_of_measurable hm hK_meas hK_pos)

/-- Sub-$\sigma$-algebra (`P.trim hm`) `familyEssSup` identification on `E`:
`familyEssSup (P.trim hm) (caratheodoryClosedBallFamily (mΩ := m) F K)` agrees `P`-almost
everywhere with `ω ↦ sSup ((F ω) '' Metric.closedBall 0 (K ω))`. -/
theorem familyEssSup_trim_caratheodory_closedBall {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] [(P.trim hm).IsComplete]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {F : Ω → E → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂(P.trim hm), Continuous (F ω))
    (hmeas : ∀ y : E, Measurable[m] (fun ω ↦ F ω y)) (hK_meas : Measurable[m] K)
    (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    @familyEssSup Ω m (P.trim hm) (caratheodoryClosedBallFamily (mΩ := m) F K) =ᵐ[P]
      fun ω ↦ sSup ((F ω) '' Metric.closedBall (0 : E) (K ω)) :=
  ae_of_ae_trim hm
    (@familyEssSup_caratheodory_closedBall Ω E m (P.trim hm) _ _ _ _ _ _ _ F K
      hcont hmeas hK_meas hK_nonneg (ae_trim_pos_of_measurable hm hK_meas hK_pos))

/-- Sub-$\sigma$-algebra (`P.trim hm`) Carassus–Rásonyi essential-supremum characterization on
`ℝ` (`Set.Icc (-K ω) (K ω)`). -/
theorem isFamilyEssSup_trim_caratheodory_Icc {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] [(P.trim hm).IsComplete]
    {F : Ω → ℝ → ℝ} {K : Ω → ℝ} (hcont : ∀ᵐ ω ∂(P.trim hm), Continuous (F ω))
    (hmeas : ∀ y : ℝ, Measurable[m] (fun ω ↦ F ω y)) (hK_meas : Measurable[m] K)
    (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    @IsFamilyEssSup Ω m (P.trim hm) (caratheodoryIccFamily (mΩ := m) F K)
      (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) :=
  @isFamilyEssSup_caratheodory_Icc Ω m (P.trim hm) _ _ F K
    hcont hmeas hK_meas hK_nonneg (ae_trim_pos_of_measurable hm hK_meas hK_pos)

/-- Sub-$\sigma$-algebra (`P.trim hm`) `familyEssSup` identification on `ℝ`:
`familyEssSup (P.trim hm) (caratheodoryIccFamily (mΩ := m) F K)` agrees `P`-almost everywhere
with `ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))`. -/
theorem familyEssSup_trim_caratheodory_Icc {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] [(P.trim hm).IsComplete]
    {F : Ω → ℝ → ℝ} {K : Ω → ℝ} (hcont : ∀ᵐ ω ∂(P.trim hm), Continuous (F ω))
    (hmeas : ∀ y : ℝ, Measurable[m] (fun ω ↦ F ω y)) (hK_meas : Measurable[m] K)
    (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    @familyEssSup Ω m (P.trim hm) (caratheodoryIccFamily (mΩ := m) F K) =ᵐ[P]
      fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω)) :=
  ae_of_ae_trim hm
    (@familyEssSup_caratheodory_Icc Ω m (P.trim hm) _ _ F K
      hcont hmeas hK_meas hK_nonneg (ae_trim_pos_of_measurable hm hK_meas hK_pos))

/-- Under completeness of `P.trim hm`, `ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))` is genuinely
`m`-measurable. -/
theorem measurable_sSup_Icc_of_trim_caratheodory {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (hm : m ≤ m₀) [(P.trim hm).IsComplete]
    {F : Ω → ℝ → ℝ} {K : Ω → ℝ} (hcont : ∀ᵐ ω ∂(P.trim hm), Continuous (F ω))
    (hmeas : ∀ y : ℝ, Measurable[m] (fun ω ↦ F ω y)) (hK_meas : Measurable[m] K)
    (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    Measurable[m] (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) := by
  rw [sSup_Icc_eq_sSup_closedBall]
  exact @measurable_sSup_closedBall_of_caratheodory Ω ℝ m (P.trim hm) _ _ _ _ F K
    hcont hmeas hK_meas (ae_trim_pos_of_measurable hm hK_meas hK_pos)

/-- Ambient `P`-almost-everywhere least-upper-bound property for the sub-$\sigma$-algebra
supremum `ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))`: any `m`-a.e. measurable `Z` dominating
`caratheodoryIccFamily (mΩ := m) F K` `P`-a.e. dominates the pointwise supremum `P`-a.e. -/
theorem sSup_Icc_trim_ae_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] [(P.trim hm).IsComplete] {F : Ω → ℝ → ℝ}
    {K : Ω → ℝ} (hcont : ∀ᵐ ω ∂(P.trim hm), Continuous (F ω))
    (hmeas : ∀ y : ℝ, Measurable[m] (fun ω ↦ F ω y)) (hK_meas : Measurable[m] K)
    (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) {Z : Ω → ℝ}
    (hZ : AEMeasurable[m] Z (P.trim hm))
    (hUZ : ∀ U ∈ caratheodoryIccFamily (mΩ := m) F K, U ≤ᵐ[P] Z) :
    (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) ≤ᵐ[P] Z := by
  have hS_ess := isFamilyEssSup_trim_caratheodory_Icc hm hcont hmeas hK_meas hK_nonneg hK_pos
  have hUZ_trim : ∀ U ∈ caratheodoryIccFamily (mΩ := m) F K, U ≤ᵐ[P.trim hm] Z := by
    rintro U ⟨ξ, hξ_meas, hξ_le, rfl⟩
    have hU_meas : AEMeasurable[m] (fun ω ↦ F ω (ξ ω)) (P.trim hm) :=
      @aemeasurable_selector_of_caratheodory Ω ℝ m (P.trim hm) _ _ _ _ _ F hcont hmeas ξ hξ_meas
    exact ae_le_trim_of_aemeasurable hm hU_meas hZ (hUZ _ ⟨ξ, hξ_meas, hξ_le, rfl⟩)
  exact ae_le_of_ae_le_trim (hS_ess.ae_le hZ hUZ_trim)

/-- Usual-conditions variant: when the sub-$\sigma$-algebra `m` contains all `P`-null sets,
`P`-a.e. continuity of `F` suffices for `familyEssSup (P.trim hm)` on `caratheodoryIccFamily`
to agree `P`-a.e. with `ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))`. -/
theorem familyEssSup_trim_caratheodory_Icc_of_ae_continuous {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} (hm : m ≤ m₀) [IsFiniteMeasure P]
    (hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[m] s) {F : Ω → ℝ → ℝ} {K : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (F ω))
    (hmeas : ∀ y : ℝ, Measurable[m] (fun ω ↦ F ω y)) (hK_meas : Measurable[m] K)
    (hK_nonneg : ∀ ω, 0 ≤ K ω) (hK_pos : ∀ᵐ ω ∂P, 0 < K ω) :
    @familyEssSup Ω m (P.trim hm) (caratheodoryIccFamily (mΩ := m) F K) =ᵐ[P]
      fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω)) := by
  have hcomp : (P.trim hm).IsComplete := by
    refine ⟨fun s hs ↦ hnull s ?_⟩
    obtain ⟨T, hST, hT_m, hT_zero⟩ :=
      @exists_measurable_superset_of_null Ω m (P.trim hm) s hs
    rw [trim_measurableSet_eq hm hT_m] at hT_zero
    exact measure_mono_null hST hT_zero
  have hcont_trim : ∀ᵐ ω ∂(P.trim hm), Continuous (F ω) := by
    obtain ⟨N, hN_sub, _, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hcont)
    rw [ae_iff]
    refine measure_mono_null hN_sub ?_
    rw [trim_measurableSet_eq hm (hnull N hN_null), hN_null]
  exact familyEssSup_trim_caratheodory_Icc hm hcont_trim hmeas hK_meas hK_nonneg hK_pos

end IccAndTrim

/-! ### 5. Lebesgue Witnesses on $[0, 1]$ and Sharpness of `(P.trim hm)`-A.E. Continuity -/

section Witnesses

private lemma sSup_mul_unitInterval_eq {ω : ℝ} (hω : 0 ≤ ω) :
    sSup ((fun y : ℝ ↦ ω * y) '' Set.Icc (-1 : ℝ) 1) = ω := by
  refine le_antisymm (csSup_le ⟨ω, 1, ⟨by norm_num, by norm_num⟩, mul_one ω⟩ ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact mul_le_of_le_one_right hω hy.2
  · exact le_csSup ⟨ω, fun z ⟨y, hy, hyz⟩ ↦ hyz ▸ mul_le_of_le_one_right hω hy.2⟩
      ⟨1, ⟨by norm_num, by norm_num⟩, mul_one ω⟩

/-- **Lebesgue-measure witness on `[0, 1]`**: for `μ = volume.restrict (Set.Icc 0 1)`,
`F ω y = ω * y`, and `K ω = 1`, the essential supremum of `caratheodoryIccFamily F K` coincides
`μ`-almost everywhere with `ω ↦ sSup ((F ω) '' Set.Icc (-1) 1) = ω`. -/
theorem familyEssSup_caratheodory_mul_unitInterval_ae_eq :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let F : ℝ → ℝ → ℝ := fun ω y ↦ ω * y
    let K : ℝ → ℝ := fun _ ↦ 1
    (∀ᵐ ω ∂μ, sSup ((F ω) '' Set.Icc (-K ω) (K ω)) = ω) ∧
      familyEssSup μ (caratheodoryIccFamily F K) =ᵐ[μ]
        fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω)) := by
  intro μ F K
  have h_ae_mem : ∀ᵐ ω ∂μ, ω ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h_ae_sSup : (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) =ᵐ[μ] fun ω ↦ ω :=
    h_ae_mem.mono fun ω hω ↦ sSup_mul_unitInterval_eq hω.1
  refine ⟨h_ae_sSup, ?_⟩
  have h𝒰_ne : (caratheodoryIccFamily F K).Nonempty :=
    ⟨fun ω ↦ ω, fun _ ↦ 1, measurable_const, fun _ ↦ by norm_num, by ext ω; simp [F]⟩
  have h𝒰_meas : ∀ U ∈ caratheodoryIccFamily F K, AEMeasurable U μ := by
    rintro _ ⟨ξ, hξ_meas, _, rfl⟩
    exact (measurable_id.mul hξ_meas).aemeasurable
  have hU_le : ∀ U ∈ caratheodoryIccFamily F K, U ≤ᵐ[μ] fun ω ↦ ω := by
    rintro _ ⟨ξ, _, hξ_le, rfl⟩
    filter_upwards [h_ae_mem] with ω hω
    exact mul_le_of_le_one_right hω.1 (abs_le.mp (hξ_le ω)).2
  have hB : ∃ B : ℝ → ℝ, AEMeasurable B μ ∧
      ∀ U ∈ caratheodoryIccFamily F K, U ≤ᵐ[μ] B :=
    ⟨fun ω ↦ ω, measurable_id.aemeasurable, hU_le⟩
  have h_upper : familyEssSup μ (caratheodoryIccFamily F K) ≤ᵐ[μ] fun ω ↦ ω :=
    familyEssSup_ae_le h𝒰_ne h𝒰_meas hB measurable_id.aemeasurable hU_le
  have h_lower : (fun ω ↦ ω) ≤ᵐ[μ] familyEssSup μ (caratheodoryIccFamily F K) :=
    ae_le_familyEssSup h𝒰_meas hB
      ⟨fun _ ↦ 1, measurable_const, fun _ ↦ by norm_num, by ext ω; simp [F]⟩
  exact (h_upper.antisymm h_lower).trans h_ae_sSup.symm

/-- **Complete Lebesgue-measure witness on `[0, 1]`**: applying
`familyEssSup_caratheodory_Icc` directly to the Lebesgue completion
`(volume.restrict (Set.Icc 0 1)).completion` recovers the exact closed-ball supremum `ω`. -/
theorem familyEssSup_caratheodory_mul_unitInterval_completion_ae_eq :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let toR : NullMeasurableSpace ℝ μ → ℝ := id
    let F : NullMeasurableSpace ℝ μ → ℝ → ℝ := fun ω y ↦ toR ω * y
    let K : NullMeasurableSpace ℝ μ → ℝ := fun _ ↦ 1
    @familyEssSup (NullMeasurableSpace ℝ μ) _ μ.completion
        (@caratheodoryIccFamily (NullMeasurableSpace ℝ μ) _ F K) =ᵐ[μ.completion] toR := by
  intro μ toR _ _
  have htoR_meas : Measurable toR := measurable_id'' le_eventuallyMeasurableSpace
  have h_ess := familyEssSup_caratheodory_Icc (P := μ.completion)
    (ae_of_all _ fun _ ↦ continuous_const.mul continuous_id)
    (fun y ↦ htoR_meas.mul_const y) measurable_const
    (fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ zero_lt_one)
  have h_ae_mem : ∀ᵐ ω ∂μ.completion, toR ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Measure.ae_completion]
    exact ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
  refine h_ess.trans ?_
  filter_upwards [h_ae_mem] with ω hω
  exact sSup_mul_unitInterval_eq hω.1

/-- **Sharpness of `(P.trim hm)`-a.e. continuity for sub-$\sigma$-algebras**: even when `P` is a
finite measure and `P.trim hm` is complete, `P`-almost-everywhere continuity of `F` (without
`(P.trim hm)`-a.e. continuity or `P`-null completeness of `m`) does not guarantee that
`ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))` satisfies `IsFamilyEssSup (P.trim hm)` or admits
any `m`-a.e. measurable upper bound agreeing with it `P`-almost everywhere. -/
theorem exists_trim_isComplete_not_isFamilyEssSup_caratheodory_Icc :
    ∃ (m m₀ : MeasurableSpace (ℝ × Bool)) (hm : m ≤ m₀) (P : @Measure (ℝ × Bool) m₀)
      (_ : IsFiniteMeasure P) (_ : @(P.trim hm).IsComplete)
      (F : (ℝ × Bool) → ℝ → ℝ) (K : (ℝ × Bool) → ℝ),
      Measurable[m] K ∧ (∀ ω, 0 ≤ K ω) ∧ (∀ᵐ ω ∂P, 0 < K ω) ∧
      (∀ᵐ ω ∂P, Continuous (F ω)) ∧ (∀ y : ℝ, Measurable[m] (fun ω ↦ F ω y)) ∧
      ¬ @IsFamilyEssSup (ℝ × Bool) m (P.trim hm) (caratheodoryIccFamily (mΩ := m) F K)
          (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) ∧
      ¬ ∃ Y : (ℝ × Bool) → ℝ, AEMeasurable[m] Y (P.trim hm) ∧
          (∀ U ∈ caratheodoryIccFamily (mΩ := m) F K, U ≤ᵐ[P.trim hm] Y) ∧
          Y =ᵐ[P] fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω)) := by
  -- Step 1: Build ambient `m₀` (false-slice null-measurable) and sub-`σ`-algebra `m`.
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let m₀ : MeasurableSpace (ℝ × Bool) :=
    { MeasurableSet' := fun S ↦ NullMeasurableSet {x : ℝ | (x, false) ∈ S} μ
      measurableSet_empty := nullMeasurableSet_empty
      measurableSet_compl := fun _ hS ↦ hS.compl
      measurableSet_iUnion := fun S hS ↦ by
        have hpre : {x : ℝ | (x, false) ∈ ⋃ i, S i} = ⋃ i, {x : ℝ | (x, false) ∈ S i} := by
          ext x; simp
        exact hpre ▸ NullMeasurableSet.iUnion hS }
  let m : MeasurableSpace (ℝ × Bool) :=
    { MeasurableSet' := fun S ↦
        NullMeasurableSet {x : ℝ | (x, false) ∈ S} μ ∧
        NullMeasurableSet {x : ℝ | (x, true) ∈ S} μ ∧
        ∀ᵐ x ∂μ, (x, false) ∈ S ↔ (x, true) ∈ S
      measurableSet_empty := ⟨nullMeasurableSet_empty, nullMeasurableSet_empty,
        ae_of_all _ fun _ ↦ Iff.rfl⟩
      measurableSet_compl := fun _ hS ↦ ⟨hS.1.compl, hS.2.1.compl,
        hS.2.2.mono fun _ hx ↦ not_congr hx⟩
      measurableSet_iUnion := fun S hS ↦ by
        have h0 : {x : ℝ | (x, false) ∈ ⋃ i, S i} = ⋃ i, {x : ℝ | (x, false) ∈ S i} := by
          ext x; simp
        have h1 : {x : ℝ | (x, true) ∈ ⋃ i, S i} = ⋃ i, {x : ℝ | (x, true) ∈ S i} := by
          ext x; simp
        refine ⟨h0 ▸ NullMeasurableSet.iUnion fun i ↦ (hS i).1,
          h1 ▸ NullMeasurableSet.iUnion fun i ↦ (hS i).2.1,
          (ae_all_iff.mpr fun i ↦ (hS i).2.2).mono fun x hx ↦ ?_⟩
        simp only [mem_iUnion]; exact exists_congr hx }
  have hm : m ≤ m₀ := fun _ hS ↦ hS.1
  -- Step 2: Push forward `μ.completion` onto `ℝ × {false}` and prove `P.trim hm` is complete.
  let ι : NullMeasurableSpace ℝ μ → ℝ × Bool := fun x ↦ (x, false)
  have hι_meas : @Measurable (NullMeasurableSpace ℝ μ) (ℝ × Bool) _ m₀ ι := fun _ hS ↦ hS
  let P : @Measure (ℝ × Bool) m₀ :=
    @Measure.map (NullMeasurableSpace ℝ μ) (ℝ × Bool) _ m₀ ι μ.completion
  have hP_eval : ∀ S : Set (ℝ × Bool), @MeasurableSet (ℝ × Bool) m₀ S →
      P S = μ {x : ℝ | (x, false) ∈ S} := fun S hS ↦ by
    let _ := m₀; exact Measure.map_apply hι_meas hS
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]
  have hP_fin : @IsFiniteMeasure (ℝ × Bool) m₀ P := ⟨by
    rw [hP_eval Set.univ (@MeasurableSet.univ (ℝ × Bool) m₀)]
    change μ Set.univ < ⊤; rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have h_ae_notMem : ∀ A : Set ℝ, μ A = 0 → ∀ᵐ x ∂μ, x ∉ A := fun A hA ↦ by
    rw [ae_iff]; simp only [not_not, ofPred_mem_eq]; exact hA
  have h_true_zero : ∀ T : Set (ℝ × Bool), MeasurableSet[m] T →
      μ {x : ℝ | (x, false) ∈ T} = 0 → μ {x : ℝ | (x, true) ∈ T} = 0 := fun T hT h0 ↦ by
    have h_eq : {x : ℝ | (x, true) ∈ T} =ᵐ[μ] ({x : ℝ | (x, false) ∈ T} : Set ℝ) :=
      hT.2.2.mono fun _ hx ↦ hx.symm
    rw [measure_congr h_eq, h0]
  have hP_trim_comp : @(P.trim hm).IsComplete := ⟨fun S hS ↦ by
    obtain ⟨T, hST, hT_m, hT_zero⟩ :=
      @exists_measurable_superset_of_null (ℝ × Bool) m (P.trim hm) S hS
    rw [trim_measurableSet_eq hm hT_m, hP_eval T (hm T hT_m)] at hT_zero
    have hS0 : μ {x : ℝ | (x, false) ∈ S} = 0 := measure_mono_null (fun _ hx ↦ hST hx) hT_zero
    have hS1 : μ {x : ℝ | (x, true) ∈ S} = 0 :=
      measure_mono_null (fun _ hx ↦ hST hx) (h_true_zero T hT_m hT_zero)
    refine ⟨NullMeasurableSet.of_null hS0, NullMeasurableSet.of_null hS1, ?_⟩
    filter_upwards [h_ae_notMem _ hS0, h_ae_notMem _ hS1] with x hx0 hx1
    exact ⟨fun h ↦ absurd h hx0, fun h ↦ absurd h hx1⟩⟩
  -- Step 3: Define `F` with a diagonal spike on `ℝ × {true}` and check `P`-a.e. continuity.
  let F : (ℝ × Bool) → ℝ → ℝ := fun ω y ↦ 2 + if ω.2 = true ∧ y = ω.1 then 1 else 0
  let K : (ℝ × Bool) → ℝ := fun _ ↦ 1
  have hfalse_null : P {ω : ℝ × Bool | ω.2 = true} = 0 := by
    have h_m₀ : @MeasurableSet (ℝ × Bool) m₀ {ω : ℝ × Bool | ω.2 = true} := by
      change NullMeasurableSet {x : ℝ | (x, false).2 = true} μ; simp
    rw [hP_eval _ h_m₀]; simp
  have hcont : ∀ᵐ ω ∂P, Continuous (F ω) := by
    rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) hfalse_null
    by_contra hnot
    have hF_eq : F ω = fun _ ↦ 2 := by ext y; simp [F, Bool.eq_false_iff.mpr hnot]
    exact hω (hF_eq ▸ continuous_const)
  have hmeas : ∀ y : ℝ, Measurable[m] (fun ω ↦ F ω y) := fun y ↦ by
    let p : ℝ × Bool := (y, true)
    have hp_m : MeasurableSet[m] {p} := by
      have h0 : μ {x : ℝ | (x, false) ∈ ({p} : Set (ℝ × Bool))} = 0 := by
        have hempty : {x : ℝ | (x, false) ∈ ({p} : Set (ℝ × Bool))} = ∅ := by ext x; simp [p]
        rw [hempty, measure_empty]
      have h1 : μ {x : ℝ | (x, true) ∈ ({p} : Set (ℝ × Bool))} = 0 := by
        have hsub : {x : ℝ | (x, true) ∈ ({p} : Set (ℝ × Bool))} = {y} := by ext x; simp [p]
        rw [hsub]; simp [μ]
      refine ⟨NullMeasurableSet.of_null h0, NullMeasurableSet.of_null h1, ?_⟩
      filter_upwards [h_ae_notMem _ h0, h_ae_notMem _ h1] with x hx0 hx1
      exact ⟨fun h ↦ absurd h hx0, fun h ↦ absurd h hx1⟩
    have h_eq : (fun ω ↦ F ω y) = ({p} : Set (ℝ × Bool)).piecewise (fun _ ↦ 3) (fun _ ↦ 2) := by
      ext ω; by_cases hωp : ω = p
      · subst hωp; simp [F, p]; norm_num
      · have hnot : ¬ (ω.2 = true ∧ y = ω.1) := fun ⟨h2, hy⟩ ↦ hωp (Prod.ext hy.symm h2)
        simp [F, hωp, hnot]
    rw [h_eq]; let _ := m; exact Measurable.piecewise hp_m measurable_const measurable_const
  -- Step 4: Test `ξ(x, b) = clamp₀₁ x` against any `m`-a.e. measurable upper bound `Y`.
  have h_no_upper : ¬ ∃ Y : (ℝ × Bool) → ℝ, AEMeasurable[m] Y (P.trim hm) ∧
      (∀ U ∈ caratheodoryIccFamily (mΩ := m) F K, U ≤ᵐ[P.trim hm] Y) ∧
      Y =ᵐ[P] fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω)) := by
    rintro ⟨Y, hY_meas, hUY, hYP⟩
    let ξ : (ℝ × Bool) → ℝ := fun ω ↦ max 0 (min 1 ω.1)
    have hξ_meas : Measurable[m] ξ := fun s hs ↦ by
      have hnull_s : NullMeasurableSet {x : ℝ | (x, false) ∈ ξ ⁻¹' s} μ :=
        ((continuous_const.max (continuous_const.min continuous_id)).measurable
          hs).nullMeasurableSet
      exact ⟨hnull_s, hnull_s, ae_of_all _ fun _ ↦ Iff.rfl⟩
    have hξ_le : ∀ ω, |ξ ω| ≤ K ω := fun ω ↦ by
      dsimp only [ξ, K]; rw [abs_le]
      exact ⟨le_trans (by norm_num) (le_max_left 0 _), max_le (by norm_num) (min_le_left 1 _)⟩
    obtain ⟨g, hg_meas, hg_ae⟩ := hY_meas
    obtain ⟨T₁, hT₁_sub, hT₁_m, hT₁_zero⟩ :=
      @exists_measurable_superset_of_null (ℝ × Bool) m (P.trim hm) {ω | ¬ F ω (ξ ω) ≤ g ω}
        (ae_iff.mp ((hUY _ ⟨ξ, hξ_meas, hξ_le, rfl⟩).trans hg_ae.le))
    rw [trim_measurableSet_eq hm hT₁_m, hP_eval T₁ (hm T₁ hT₁_m)] at hT₁_zero
    have h_not_true : ∀ᵐ ω ∂P, ¬ ω.2 = true := by
      rw [ae_iff]; simp only [not_not]; exact hfalse_null
    have h_P_two : (fun ω ↦ sSup ((F ω) '' Set.Icc (-K ω) (K ω))) =ᵐ[P] fun _ ↦ 2 := by
      filter_upwards [h_not_true] with ω hω
      have h2 : ω.2 = false := Bool.eq_false_iff.mpr hω
      have himg : (F ω) '' Set.Icc (-K ω) (K ω) = {2} := by
        ext z; simp only [F, K, h2, mem_image, mem_Icc, mem_singleton_iff]
        exact ⟨by rintro ⟨y, _, rfl⟩; simp, by rintro rfl; exact ⟨0, by norm_num, by simp⟩⟩
      simp [himg]
    have h_g_eq_2_P : g =ᵐ[P] fun _ ↦ 2 :=
      EventuallyEq.trans (EventuallyEq.symm (ae_of_ae_trim hm hg_ae)) (hYP.trans h_P_two)
    have h_g_eq_2_μ : ∀ᵐ x ∂μ, g (x, false) = 2 := by
      have h_m₀ : @MeasurableSet (ℝ × Bool) m₀ {ω | g ω ≠ 2} :=
        hm _ ((hg_meas (measurableSet_singleton 2)).compl)
      have hnull_g : μ {x : ℝ | (x, false) ∈ {ω | g ω ≠ 2}} = 0 := by
        rw [← hP_eval _ h_m₀]; exact ae_iff.mp h_g_eq_2_P
      exact ae_iff.mpr hnull_g
    have hg_set : MeasurableSet[m] (g ⁻¹' Set.Iic (5 / 2 : ℝ)) := hg_meas measurableSet_Iic
    have h_bad : ∀ᵐ _ ∂μ, False := by
      filter_upwards [h_ae_notMem _ (h_true_zero T₁ hT₁_m hT₁_zero), h_g_eq_2_μ, hg_set.2.2,
        ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))] with
        x hx1 hgx2 hgx hx_mem
      have hle : F (x, true) (ξ (x, true)) ≤ g (x, true) := by
        by_contra hgt; exact hx1 (hT₁_sub hgt)
      have hU3 : F (x, true) (ξ (x, true)) = 3 := by
        have hξ_eq : ξ (x, true) = x := by
          dsimp only [ξ]; rw [min_eq_right hx_mem.2, max_eq_right hx_mem.1]
        simp [F, hξ_eq]; norm_num
      have hg1 : g (x, true) ≤ 5 / 2 :=
        hgx.mp (show g (x, false) ≤ 5 / 2 by rw [hgx2]; norm_num)
      linarith
    have hμ_zero : μ Set.univ = 0 :=
      measure_mono_null (fun x _ ↦ show ¬ False from id) (ae_iff.mp h_bad)
    rw [hμ_univ] at hμ_zero; exact one_ne_zero hμ_zero
  exact ⟨m, m₀, hm, P, hP_fin, hP_trim_comp, F, K, @measurable_const ℝ (ℝ × Bool) _ m 1,
    fun _ ↦ zero_le_one, ae_of_all _ fun _ ↦ zero_lt_one, hcont, hmeas,
    fun h_ess ↦ h_no_upper ⟨_, h_ess.aemeasurable, fun _ hU ↦ h_ess.le_ae hU, EventuallyEq.rfl⟩,
    h_no_upper⟩

end Witnesses

end MeasureTheory
