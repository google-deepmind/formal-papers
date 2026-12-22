/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Optimal Sub-Couplings, Caffarelli–McCann Augmentation, and Unbalanced Kantorovich Duality

Develops the primal attainment, marginal and support geometry, Caffarelli–McCann reservoir
reduction, and bounded-potential Kantorovich duality for unbalanced optimal transport with linear
mass-deviation penalty under standard Lean axioms.

## Main declarations

* `MeasureTheory.unbalancedPlanCost` and `MeasureTheory.IsOptimalSubCoupling`: candidate plan
  objective `(∫⁻ z, c z ∂π) + lam * ((μ univ - π univ) + (ν univ - π univ))` and optimality
  predicate attaining `MeasureTheory.unbalancedTransportCost`.
* `MeasureTheory.IsOptimalSubCoupling.isOptimalCoupling`, `.to_fst`, `.to_snd`: balanced
  optimality of an optimal sub-coupling between its own marginals and unbalanced optimality with
  either marginal fixed.
* `MeasureTheory.IsOptimalSubCoupling.ae_cost_le_two_mul`, `.mem_support_le_two_mul`, and
  `.two_mul_le_cost_of_mem_support_sub`: `2 * lam` cost truncation on the active plan and
  separation between untransported residual supports `μ - π.fst` and `ν - π.snd`.
* `MeasureTheory.exists_isOptimalSubCoupling`: primal attainment on Polish Borel spaces for lower
  semicontinuous costs via Caffarelli–McCann reservoir augmentation on `Unit ⊕ X` and `Unit ⊕ Y`.
* `MeasureTheory.isLUB_ofReal_unbalancedDual_of_lowerSemicontinuous` and
  `MeasureTheory.unbalancedTransportCost_eq_sSup_ofReal_unbalancedDual_of_lowerSemicontinuous`:
  strong Kantorovich duality over bounded continuous potentials `(φ, ψ)` bounded in absolute
  value by `lam`.
* `MeasureTheory.unbalancedTransportCost_dirac_dirac`,
  `MeasureTheory.isOptimalSubCoupling_dirac_zero_three_dichotomy`, and
  `MeasureTheory.unbalancedTransportCost_dirac_zero_two_smul_dirac_three`: exact point-mass
  evaluations and sharp `2 * lam = 3` phase transition on `ℝ`.

## References

* Yikun Bai, Ivan Medri, Rocio Diaz Martin, Rana Muhammad Shahroz Khan, Soheil Kolouri, *Linear
  Optimal Partial Transport Embedding*, arXiv:2302.03232 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Optimal sub-couplings, marginal optimality, and support geometry -/

section OptimalSubCoupling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Objective of a candidate sub-coupling `π` in unbalanced optimal transport with cost `c` and
linear mass-deviation penalty `lam`. -/
def unbalancedPlanCost (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  (∫⁻ z, c z ∂π) + lam * ((μ univ - π univ) + (ν univ - π univ))

/-- Explicit formula for `MeasureTheory.unbalancedPlanCost`. -/
theorem unbalancedPlanCost_def (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) :
    unbalancedPlanCost c lam π μ ν =
      (∫⁻ z, c z ∂π) + lam * ((μ univ - π univ) + (ν univ - π univ)) := by
  rfl

/-- At the zero plan `π = 0`, `unbalancedPlanCost` pays the full mass penalty `lam * (μ + ν)`. -/
@[simp, grind =]
theorem unbalancedPlanCost_zero_plan (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    unbalancedPlanCost c lam 0 μ ν = lam * (μ univ + ν univ) := by
  simp [unbalancedPlanCost_def]

/-- At zero penalty `lam = 0`, `unbalancedPlanCost` reduces to the transport integral. -/
@[simp, grind =]
theorem unbalancedPlanCost_zero_penalty (c : X × Y → ℝ≥0∞) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) :
    unbalancedPlanCost c 0 π μ ν = ∫⁻ z, c z ∂π := by
  simp [unbalancedPlanCost_def]

/-- For a full coupling `π` of `μ` and `ν`, `unbalancedPlanCost` has zero mass-deficit penalty. -/
theorem unbalancedPlanCost_of_isCoupling {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : TauCeti.IsCoupling π μ ν) :
    unbalancedPlanCost c lam π μ ν = ∫⁻ z, c z ∂π := by
  rw [unbalancedPlanCost_def, hπ.measure_univ_left, hπ.measure_univ_right, tsub_self, add_zero,
    mul_zero, add_zero]

/-- `unbalancedTransportCost` is the infimum of `unbalancedPlanCost` over sub-couplings. -/
theorem unbalancedTransportCost_eq_iInf_unbalancedPlanCost (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    unbalancedTransportCost c lam μ ν =
      ⨅ (π : Measure (X × Y)) (_ : IsSubCoupling π μ ν), unbalancedPlanCost c lam π μ ν := by
  rw [unbalancedTransportCost_def]
  rfl

/-- Every sub-coupling bounds `unbalancedTransportCost` above by its `unbalancedPlanCost`. -/
theorem unbalancedTransportCost_le_unbalancedPlanCost {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞}
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (hπ : IsSubCoupling π μ ν) :
    unbalancedTransportCost c lam μ ν ≤ unbalancedPlanCost c lam π μ ν :=
  unbalancedTransportCost_le hπ

/-- For finite `μ` and `ν`, a sub-coupling's mass-deficit penalty equals the total mass of the
residual marginals `μ - π.fst` and `ν - π.snd`. -/
theorem unbalancedPlanCost_eq_sub_marginals {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞}
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (hπ : IsSubCoupling π μ ν)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    unbalancedPlanCost c lam π μ ν =
      (∫⁻ z, c z ∂π) + lam * ((μ - π.fst) univ + (ν - π.snd) univ) := by
  have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hπ.fst_le
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hπ.snd_le
  rw [unbalancedPlanCost_def, Measure.sub_apply .univ hπ.fst_le,
    Measure.sub_apply .univ hπ.snd_le, Measure.fst_univ, Measure.snd_univ]

/-- `IsOptimalSubCoupling c lam π μ ν` states that `π` is a sub-coupling between `μ` and `ν`
attaining the infimum `unbalancedTransportCost c lam μ ν`. -/
structure IsOptimalSubCoupling (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞) (π : Measure (X × Y))
    (μ : Measure X) (ν : Measure Y) : Prop extends IsSubCoupling π μ ν where
  /-- Attainment of the infimal unbalanced optimal transport cost. -/
  cost_eq : unbalancedPlanCost c lam π μ ν = unbalancedTransportCost c lam μ ν

/-- Minimization characterization of `MeasureTheory.IsOptimalSubCoupling`. -/
theorem isOptimalSubCoupling_iff {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} :
    IsOptimalSubCoupling c lam π μ ν ↔
      IsSubCoupling π μ ν ∧
        ∀ σ, IsSubCoupling σ μ ν →
          unbalancedPlanCost c lam π μ ν ≤ unbalancedPlanCost c lam σ μ ν :=
  ⟨fun h ↦ ⟨h.toIsSubCoupling,
      fun _ hσ ↦ h.cost_eq.trans_le (unbalancedTransportCost_le_unbalancedPlanCost hσ)⟩,
    fun ⟨hπ, hle⟩ ↦ ⟨hπ, le_antisymm (le_unbalancedTransportCost hle)
      (unbalancedTransportCost_le_unbalancedPlanCost hπ)⟩⟩

namespace IsOptimalSubCoupling

/-- An optimal sub-coupling has plan cost at most that of any competing sub-coupling. -/
theorem unbalancedPlanCost_le {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π σ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hopt : IsOptimalSubCoupling c lam π μ ν)
    (hσ : IsSubCoupling σ μ ν) :
    unbalancedPlanCost c lam π μ ν ≤ unbalancedPlanCost c lam σ μ ν :=
  (isOptimalSubCoupling_iff.1 hopt).2 σ hσ

/-- For finite measures `μ, ν` and finite penalty `lam ≠ ∞`, any optimal sub-coupling has finite
total plan cost. -/
theorem unbalancedPlanCost_lt_top {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hlam : lam ≠ ∞)
    (hopt : IsOptimalSubCoupling c lam π μ ν) :
    unbalancedPlanCost c lam π μ ν < ∞ :=
  hopt.cost_eq.trans_lt <| (unbalancedTransportCost_le_mul_add_univ c lam μ ν).trans_lt <|
    ENNReal.mul_lt_top hlam.lt_top
      (ENNReal.add_lt_top.2 ⟨measure_lt_top μ univ, measure_lt_top ν univ⟩)

/-- For finite measures `μ, ν` and finite penalty `lam ≠ ∞`, the transport cost integral of an
optimal sub-coupling is finite. -/
theorem lintegral_lt_top {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hlam : lam ≠ ∞)
    (hopt : IsOptimalSubCoupling c lam π μ ν) :
    ∫⁻ z, c z ∂π < ∞ :=
  le_self_add.trans_lt (hopt.unbalancedPlanCost_lt_top hlam)

private lemma sub_eq_add_sub {a b d : ℝ≥0∞} (hdb : d ≤ b) (hba : b ≤ a) (hb : b ≠ ∞) :
    a - d = (a - b) + (b - d) := by
  have hd : d ≠ ∞ := (lt_of_le_of_lt hdb hb.lt_top).ne
  rcases eq_or_ne a ∞ with rfl | ha
  · simp [hb, hd]
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_toReal hd]
    have h1 := ENNReal.toReal_mono ha hba
    have h2 := ENNReal.toReal_mono hb hdb
    repeat rw [← ENNReal.ofReal_sub _ (by positivity)]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

/-- An optimal sub-coupling is a balanced optimal coupling between its own marginals `π.fst` and
`π.snd`. -/
theorem isOptimalCoupling {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hlam : lam ≠ ∞)
    (hopt : IsOptimalSubCoupling c lam π μ ν) :
    TauCeti.IsOptimalCoupling c π π.fst π.snd := by
  refine TauCeti.isOptimalCoupling_iff.2 ⟨⟨rfl, rfl⟩, fun σ hσ ↦ ?_⟩
  have hsub : IsSubCoupling σ μ ν := ⟨hσ.fst_eq.le.trans hopt.fst_le,
    hσ.snd_eq.le.trans hopt.snd_le⟩
  have hmass : σ univ = π univ := by rw [← Measure.fst_univ, hσ.fst_eq, Measure.fst_univ]
  have hP : lam * ((μ univ - π univ) + (ν univ - π univ)) ≠ ∞ :=
    ENNReal.mul_ne_top hlam (ENNReal.add_ne_top.2
      ⟨(tsub_le_self.trans_lt (measure_lt_top μ univ)).ne,
       (tsub_le_self.trans_lt (measure_lt_top ν univ)).ne⟩)
  have hle := hopt.unbalancedPlanCost_le hsub
  rwa [unbalancedPlanCost_def, unbalancedPlanCost_def, hmass,
    ENNReal.add_le_add_iff_right hP] at hle

/-- Replacing the source measure `μ` by `π.fst` preserves optimality of `π`. -/
theorem to_fst {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] (hlam : lam ≠ ∞)
    (hopt : IsOptimalSubCoupling c lam π μ ν) :
    IsOptimalSubCoupling c lam π π.fst ν := by
  refine isOptimalSubCoupling_iff.2 ⟨⟨le_rfl, hopt.snd_le⟩, fun σ hσ ↦ ?_⟩
  have hπm : π.fst univ ≤ μ univ := hopt.fst_le univ
  have hπtop : π.fst univ ≠ ∞ := (hπm.trans_lt (measure_lt_top μ univ)).ne
  have hσm : σ univ ≤ π.fst univ := Measure.fst_univ.symm.trans_le (hσ.fst_le univ)
  have hP : lam * (μ univ - π.fst univ) ≠ ∞ :=
    ENNReal.mul_ne_top hlam (tsub_le_self.trans_lt (measure_lt_top μ univ)).ne
  have hrw (γ : Measure (X × Y)) (hγ : γ univ ≤ π.fst univ) :
      unbalancedPlanCost c lam γ μ ν =
        unbalancedPlanCost c lam γ π.fst ν + lam * (μ univ - π.fst univ) := by
    rw [unbalancedPlanCost_def, unbalancedPlanCost_def, sub_eq_add_sub hγ hπm hπtop]
    ring
  have hle := hopt.unbalancedPlanCost_le ⟨hσ.fst_le.trans hopt.fst_le, hσ.snd_le⟩
  rwa [hrw π Measure.fst_univ.symm.le, hrw σ hσm, ENNReal.add_le_add_iff_right hP] at hle

/-- Replacing the target measure `ν` by `π.snd` preserves optimality of `π`. -/
theorem to_snd {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν] (hlam : lam ≠ ∞)
    (hopt : IsOptimalSubCoupling c lam π μ ν) :
    IsOptimalSubCoupling c lam π μ π.snd := by
  refine isOptimalSubCoupling_iff.2 ⟨⟨hopt.fst_le, le_rfl⟩, fun σ hσ ↦ ?_⟩
  have hπn : π.snd univ ≤ ν univ := hopt.snd_le univ
  have hπtop : π.snd univ ≠ ∞ := (hπn.trans_lt (measure_lt_top ν univ)).ne
  have hσn : σ univ ≤ π.snd univ := Measure.snd_univ.symm.trans_le (hσ.snd_le univ)
  have hP : lam * (ν univ - π.snd univ) ≠ ∞ :=
    ENNReal.mul_ne_top hlam (tsub_le_self.trans_lt (measure_lt_top ν univ)).ne
  have hrw (γ : Measure (X × Y)) (hγ : γ univ ≤ π.snd univ) :
      unbalancedPlanCost c lam γ μ ν =
        unbalancedPlanCost c lam γ μ π.snd + lam * (ν univ - π.snd univ) := by
    rw [unbalancedPlanCost_def, unbalancedPlanCost_def, sub_eq_add_sub hγ hπn hπtop]
    ring
  have hle := hopt.unbalancedPlanCost_le ⟨hσ.fst_le, hσ.snd_le.trans hopt.snd_le⟩
  rwa [hrw π Measure.snd_univ.symm.le, hrw σ hσn, ENNReal.add_le_add_iff_right hP] at hle

/-- **Almost-everywhere cost truncation**: an optimal sub-coupling concentrates on
`{z | c z ≤ 2 * lam}` whenever `c` is measurable and `lam ≠ ∞`. -/
theorem ae_cost_le_two_mul {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hc : Measurable c) (hlam : lam ≠ ∞) (hopt : IsOptimalSubCoupling c lam π μ ν) :
    ∀ᵐ z ∂π, c z ≤ 2 * lam := by
  have : IsFiniteMeasure π :=
    ⟨(Measure.fst_univ.symm.trans_le (hopt.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
  set E : Set (X × Y) := {z | c z ≤ 2 * lam}
  have hE : MeasurableSet E := hc measurableSet_Iic
  set π' := π.restrict E
  have hsub : IsSubCoupling π' μ ν :=
    ⟨(Measure.fst_mono Measure.restrict_le_self).trans hopt.fst_le,
     (Measure.snd_mono Measure.restrict_le_self).trans hopt.snd_le⟩
  have hπm : π univ ≤ μ univ := Measure.fst_univ.symm.trans_le (hopt.fst_le univ)
  have hπn : π univ ≤ ν univ := Measure.snd_univ.symm.trans_le (hopt.snd_le univ)
  have hπ'u : π' univ ≤ π univ := Measure.restrict_le_self univ
  have hEc : π univ - π' univ = π Eᶜ := by
    rw [← measure_add_measure_compl hE (μ := π), Measure.restrict_apply_univ,
      ENNReal.add_sub_cancel_left (measure_ne_top π E)]
  have hP : lam * ((μ univ - π univ) + (ν univ - π univ)) ≠ ∞ :=
    ENNReal.mul_ne_top hlam (ENNReal.add_ne_top.2
      ⟨(tsub_le_self.trans_lt (measure_lt_top μ univ)).ne,
       (tsub_le_self.trans_lt (measure_lt_top ν univ)).ne⟩)
  have hintE : ∫⁻ z in E, c z ∂π ≠ ∞ :=
    ((setLIntegral_le_lintegral E c).trans_lt (hopt.lintegral_lt_top hlam)).ne
  have hcost' : unbalancedPlanCost c lam π' μ ν =
      (∫⁻ z in E, c z ∂π) + lam * ((μ univ - π univ) + (ν univ - π univ)) + 2 * lam * π Eᶜ := by
    rw [unbalancedPlanCost_def, sub_eq_add_sub hπ'u hπm (measure_ne_top π univ),
      sub_eq_add_sub hπ'u hπn (measure_ne_top π univ), hEc]
    have hmul : lam * ((μ univ - π univ + π Eᶜ) + (ν univ - π univ + π Eᶜ)) =
        lam * ((μ univ - π univ) + (ν univ - π univ)) + 2 * lam * π Eᶜ := by ring
    rw [hmul, add_assoc]
  have hcost : unbalancedPlanCost c lam π μ ν =
      (∫⁻ z in E, c z ∂π) + lam * ((μ univ - π univ) + (ν univ - π univ)) +
        ∫⁻ z in Eᶜ, c z ∂π := by
    rw [unbalancedPlanCost_def, ← lintegral_add_compl c hE]; abel
  have hle := hopt.unbalancedPlanCost_le hsub
  rw [hcost, hcost', ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.2 ⟨hintE, hP⟩)] at hle
  have h2top : ∫⁻ _, 2 * lam ∂π.restrict Eᶜ ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hlam) (measure_ne_top π Eᶜ)
  have hae_eq : (fun _ : X × Y ↦ 2 * lam) =ᵐ[π.restrict Eᶜ] c :=
    ae_eq_of_ae_le_of_lintegral_le
      ((ae_restrict_mem hE.compl).mono fun _ hz ↦ le_of_not_ge hz) h2top hc.aemeasurable
      (hle.trans_eq (by rw [lintegral_const, Measure.restrict_apply_univ]))
  have hbot : ∀ᵐ z ∂π.restrict Eᶜ, False := by
    filter_upwards [hae_eq, ae_restrict_mem hE.compl] with z heq hz
    exact hz heq.symm.le
  rw [ae_iff, show {z : X × Y | ¬False} = univ by simp, Measure.restrict_apply_univ] at hbot
  rw [ae_iff]
  exact (show {z : X × Y | ¬c z ≤ 2 * lam} = Eᶜ by ext z; simp [E]) ▸ hbot

/-- **Topological support truncation**: for continuous `c` and `lam ≠ ∞`, every point in the
topological support of an optimal sub-coupling satisfies `c z ≤ 2 * lam`. -/
theorem mem_support_le_two_mul [TopologicalSpace X] [TopologicalSpace Y]
    [OpensMeasurableSpace (X × Y)] {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hc : Continuous c) (hlam : lam ≠ ∞) (hopt : IsOptimalSubCoupling c lam π μ ν)
    {z : X × Y} (hz : z ∈ π.support) :
    c z ≤ 2 * lam := by
  by_contra hlt
  rw [not_le] at hlt
  have hopen : IsOpen {w : X × Y | 2 * lam < c w} := isOpen_Ioi.preimage hc
  have hpos : 0 < π {w : X × Y | 2 * lam < c w} :=
    (Measure.mem_support_iff_forall z).1 hz _ (hopen.mem_nhds hlt)
  have hzero : π {w : X × Y | 2 * lam < c w} = 0 := by
    simpa [not_le] using (ae_iff.1 (hopt.ae_cost_le_two_mul hc.measurable hlam))
  exact hpos.ne' hzero

/-- **Residual support separation**: for continuous `c` and `lam ≠ ∞`, any pair `(x, y)` in the
supports of the untransported residuals `μ - π.fst` and `ν - π.snd` satisfies
`2 * lam ≤ c (x, y)`. -/
theorem two_mul_le_cost_of_mem_support_sub [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞}
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hc : Continuous c) (hlam : lam ≠ ∞) (hopt : IsOptimalSubCoupling c lam π μ ν)
    {x : X} (hx : x ∈ (μ - π.fst).support) {y : Y} (hy : y ∈ (ν - π.snd).support) :
    2 * lam ≤ c (x, y) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hcr, hr2⟩ := exists_between hlt
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    isOpen_prod_iff.1 (isOpen_Iio.preimage hc) x y hcr
  have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hopt.fst_le
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hopt.snd_le
  have : IsFiniteMeasure π :=
    ⟨(Measure.fst_univ.symm.trans_le (hopt.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
  set μr := (μ - π.fst).restrict U
  set νr := (ν - π.snd).restrict V
  set a := μr univ
  set b := νr univ
  have ha0 : 0 < a := by
    simpa [a, μr] using (Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hxU)
  have hb0 : 0 < b := by
    simpa [b, νr] using (Measure.mem_support_iff_forall y).1 hy V (hV.mem_nhds hyV)
  have hatop : a ≠ ∞ := measure_ne_top μr univ
  have hbtop : b ≠ ∞ := measure_ne_top νr univ
  set δ := min a b
  have hδ0 : δ ≠ 0 := (lt_min ha0 hb0).ne'
  have hδtop : δ ≠ ∞ := ((min_le_left a b).trans_lt hatop.lt_top).ne
  set σ : Measure (X × Y) := (a⁻¹ * b⁻¹ * δ) • (μr.prod νr)
  have hσ_univ : σ univ = δ := by
    rw [smul_apply, ← univ_prod_univ, Measure.prod_prod, smul_eq_mul]
    calc a⁻¹ * b⁻¹ * δ * (a * b)
        = (a⁻¹ * a) * (b⁻¹ * b) * δ := by ring
      _ = δ := by rw [ENNReal.inv_mul_cancel ha0.ne' hatop,
        ENNReal.inv_mul_cancel hb0.ne' hbtop, one_mul, one_mul]
  have hσ_fst : σ.fst ≤ μ - π.fst := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [Measure.fst_apply hA, smul_apply, show Prod.fst ⁻¹' A = A ×ˢ univ by ext ⟨x, y⟩; simp,
      Measure.prod_prod, smul_eq_mul]
    have hcoef : a⁻¹ * b⁻¹ * δ * b ≤ 1 := calc
      a⁻¹ * b⁻¹ * δ * b = a⁻¹ * δ * (b⁻¹ * b) := by ring
      _ = a⁻¹ * δ := by rw [ENNReal.inv_mul_cancel hb0.ne' hbtop, mul_one]
      _ ≤ a⁻¹ * a := mul_le_mul_right (min_le_left a b) a⁻¹
      _ = 1 := ENNReal.inv_mul_cancel ha0.ne' hatop
    calc a⁻¹ * b⁻¹ * δ * (μr A * b) = (a⁻¹ * b⁻¹ * δ * b) * μr A := by ring
      _ ≤ 1 * μr A := mul_le_mul_left hcoef (μr A)
      _ = μr A := one_mul _
      _ ≤ (μ - π.fst) A := Measure.restrict_le_self A
  have hσ_snd : σ.snd ≤ ν - π.snd := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [Measure.snd_apply hB, smul_apply, show Prod.snd ⁻¹' B = univ ×ˢ B by ext ⟨x, y⟩; simp,
      Measure.prod_prod, smul_eq_mul]
    have hcoef : a⁻¹ * b⁻¹ * δ * a ≤ 1 := calc
      a⁻¹ * b⁻¹ * δ * a = b⁻¹ * δ * (a⁻¹ * a) := by ring
      _ = b⁻¹ * δ := by rw [ENNReal.inv_mul_cancel ha0.ne' hatop, mul_one]
      _ ≤ b⁻¹ * b := mul_le_mul_right (min_le_right a b) b⁻¹
      _ = 1 := ENNReal.inv_mul_cancel hb0.ne' hbtop
    calc a⁻¹ * b⁻¹ * δ * (a * νr B) = (a⁻¹ * b⁻¹ * δ * a) * νr B := by ring
      _ ≤ 1 * νr B := mul_le_mul_left hcoef (νr B)
      _ = νr B := one_mul _
      _ ≤ (ν - π.snd) B := Measure.restrict_le_self B
  have hsub : IsSubCoupling (π + σ) μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst_add]
      exact (add_le_add_right hσ_fst π.fst).trans_eq
        (by rw [add_comm, Measure.sub_add_cancel_of_le hopt.fst_le])
    · rw [Measure.snd_add]
      exact (add_le_add_right hσ_snd π.snd).trans_eq
        (by rw [add_comm, Measure.sub_add_cancel_of_le hopt.snd_le])
  have hUVc : σ (U ×ˢ V)ᶜ = 0 := by
    have hcompl : (U ×ˢ V)ᶜ ⊆ (Uᶜ ×ˢ univ) ∪ (univ ×ˢ Vᶜ) := fun z hz ↦ by
      rw [mem_compl_iff, mem_prod, not_and_or] at hz
      exact hz.elim (fun h ↦ Or.inl ⟨h, trivial⟩) (fun h ↦ Or.inr ⟨trivial, h⟩)
    refine nonpos_iff_eq_zero.1 ((measure_mono hcompl).trans ((measure_union_le _ _).trans ?_))
    have h1 : μr Uᶜ = 0 := by simp [μr, Measure.restrict_apply hU.measurableSet.compl]
    have h2 : νr Vᶜ = 0 := by simp [νr, Measure.restrict_apply hV.measurableSet.compl]
    simp [σ, Measure.prod_prod, h1, h2]
  have hint_σ : ∫⁻ z, c z ∂σ ≤ r * δ := by
    have hae : c ≤ᵐ[σ] fun _ ↦ r := by
      rw [EventuallyLE, eventually_iff_exists_mem]
      exact ⟨U ×ˢ V, mem_ae_iff.2 hUVc, fun z hz ↦ (hUV hz).le⟩
    exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const, hσ_univ])
  have hπσ_m : (π + σ) univ ≤ μ univ := Measure.fst_univ.symm.trans_le (hsub.fst_le univ)
  have hπσ_n : (π + σ) univ ≤ ν univ := Measure.snd_univ.symm.trans_le (hsub.snd_le univ)
  have hπσ_top : (π + σ) univ ≠ ∞ := (hπσ_m.trans_lt (measure_lt_top μ univ)).ne
  have hle_πσ : π univ ≤ (π + σ) univ := by rw [add_apply]; exact le_self_add
  have hdiff : (π + σ) univ - π univ = δ := by
    rw [add_apply, hσ_univ, ENNReal.add_sub_cancel_left (measure_ne_top π univ)]
  set P := lam * ((μ univ - (π + σ) univ) + (ν univ - (π + σ) univ))
  have hP : P ≠ ∞ := ENNReal.mul_ne_top hlam (ENNReal.add_ne_top.2
    ⟨(tsub_le_self.trans_lt (measure_lt_top μ univ)).ne,
     (tsub_le_self.trans_lt (measure_lt_top ν univ)).ne⟩)
  have hcost_π : unbalancedPlanCost c lam π μ ν = (∫⁻ z, c z ∂π) + P + 2 * lam * δ := by
    rw [unbalancedPlanCost_def, sub_eq_add_sub hle_πσ hπσ_m hπσ_top,
      sub_eq_add_sub hle_πσ hπσ_n hπσ_top, hdiff]
    have hmul : lam * ((μ univ - (π + σ) univ + δ) + (ν univ - (π + σ) univ + δ)) =
        P + 2 * lam * δ := by ring
    rw [hmul, add_assoc]
  have hle : unbalancedPlanCost c lam π μ ν ≤ (∫⁻ z, c z ∂π) + P + r * δ := by
    calc unbalancedPlanCost c lam π μ ν
        ≤ unbalancedPlanCost c lam (π + σ) μ ν := hopt.unbalancedPlanCost_le hsub
      _ = (∫⁻ z, c z ∂π) + (∫⁻ z, c z ∂σ) + P := by
          rw [unbalancedPlanCost_def, lintegral_add_measure]
      _ ≤ (∫⁻ z, c z ∂π) + r * δ + P := add_le_add (add_le_add le_rfl hint_σ) le_rfl
      _ = (∫⁻ z, c z ∂π) + P + r * δ := by abel
  rw [hcost_π, ENNReal.add_le_add_iff_left
    (ENNReal.add_ne_top.2 ⟨(hopt.lintegral_lt_top hlam).ne, hP⟩)] at hle
  have hlt_mul : r * δ < 2 * lam * δ := by
    rw [mul_comm r δ, mul_comm (2 * lam) δ]
    exact ENNReal.mul_lt_mul_right hδ0 hδtop hr2
  exact hlt_mul.not_ge hle

end IsOptimalSubCoupling

end OptimalSubCoupling

/-! ### 2. Caffarelli–McCann reservoir augmentation, primal attainment, and strong duality -/

section ReservoirAndDuality

private def reservoirCost {X Y : Type*} (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞) :
    (Unit ⊕ X) × (Unit ⊕ Y) → ℝ≥0∞
  | (Sum.inr x, Sum.inr y) => c (x, y)
  | (Sum.inr _, Sum.inl _) => lam
  | (Sum.inl _, Sum.inr _) => lam
  | (Sum.inl _, Sum.inl _) => 0

private def reservoirLeft {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Measure (Unit ⊕ X) :=
  μ.map Sum.inr + (ν univ) • Measure.dirac (Sum.inl ())

private def reservoirRight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Measure (Unit ⊕ Y) :=
  ν.map Sum.inr + (μ univ) • Measure.dirac (Sum.inl ())

private lemma borelSpace_sum {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] :
    BorelSpace (α ⊕ β) := by
  borelize α β
  constructor
  refine le_antisymm ?_ ?_
  · have hinl : ∀ t : Set α, MeasurableSet t →
        MeasurableSet[borel (α ⊕ β)] (Sum.inl '' t : Set (α ⊕ β)) := by
      let mα : MeasurableSpace α :=
        { MeasurableSet' u := MeasurableSet[borel (α ⊕ β)] (Sum.inl '' u : Set (α ⊕ β))
          measurableSet_empty := by simp
          measurableSet_compl u hu := by
            have hc : (Sum.inl '' uᶜ : Set (α ⊕ β)) = range Sum.inl \ Sum.inl '' u := by
              ext z; cases z <;> simp
            rw [hc]
            exact (MeasurableSpace.measurableSet_generateFrom isOpen_range_inl).diff hu
          measurableSet_iUnion f hf := by rw [image_iUnion]; exact .iUnion hf }
      exact MeasurableSpace.generateFrom_le (m := mα) fun u hu ↦
        MeasurableSpace.measurableSet_generateFrom (isOpenMap_inl u hu)
    have hinr : ∀ t : Set β, MeasurableSet t →
        MeasurableSet[borel (α ⊕ β)] (Sum.inr '' t : Set (α ⊕ β)) := by
      let mβ : MeasurableSpace β :=
        { MeasurableSet' v := MeasurableSet[borel (α ⊕ β)] (Sum.inr '' v : Set (α ⊕ β))
          measurableSet_empty := by simp
          measurableSet_compl v hv := by
            have hc : (Sum.inr '' vᶜ : Set (α ⊕ β)) = range Sum.inr \ Sum.inr '' v := by
              ext z; cases z <;> simp
            rw [hc]
            exact (MeasurableSpace.measurableSet_generateFrom isOpen_range_inr).diff hv
          measurableSet_iUnion f hf := by rw [image_iUnion]; exact .iUnion hf }
      exact MeasurableSpace.generateFrom_le (m := mβ) fun v hv ↦
        MeasurableSpace.measurableSet_generateFrom (isOpenMap_inr v hv)
    intro s hs
    rw [measurableSet_sum_iff] at hs
    have heq : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext z; cases z <;> simp
    rw [heq]
    exact (hinl _ hs.1).union (hinr _ hs.2)
  · refine MeasurableSpace.generateFrom_le fun s (hs : IsOpen s) ↦ ?_
    rw [isOpen_sum_iff] at hs
    exact ⟨hs.1.measurableSet, hs.2.measurableSet⟩

private lemma lowerSemicontinuous_reservoirCost {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (lam : ℝ≥0∞) :
    LowerSemicontinuous (reservoirCost c lam) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  have heq : reservoirCost c lam ⁻¹' Ioi a =
      (Prod.map (@Sum.inr Unit X) (@Sum.inr Unit Y) '' {z | a < c z}) ∪
        ((if a < lam then range (@Sum.inr Unit X) ×ˢ range (@Sum.inl Unit Y) else ∅) ∪
          (if a < lam then range (@Sum.inl Unit X) ×ˢ range (@Sum.inr Unit Y) else ∅)) := by
    ext ⟨u, v⟩
    cases u with
    | inl u0 =>
      cases u0; cases v with
      | inl v0 => cases v0; simp [reservoirCost]
      | inr y => by_cases h : a < lam <;> simp [reservoirCost, h]
    | inr x =>
      cases v with
      | inl v0 => cases v0; by_cases h : a < lam <;> simp [reservoirCost, h]
      | inr y => simp [reservoirCost]
  rw [heq]
  have h1 : IsOpen (Prod.map (@Sum.inr Unit X) (@Sum.inr Unit Y) '' {z | a < c z}) :=
    (IsOpenMap.prodMap isOpenMap_inr isOpenMap_inr) _ (hc.isOpen_preimage a)
  have h2 :
      IsOpen (if a < lam then range (@Sum.inr Unit X) ×ˢ range (@Sum.inl Unit Y) else ∅) := by
    split_ifs
    · exact isOpen_range_inr.prod isOpen_range_inl
    · exact isOpen_empty
  have h3 :
      IsOpen (if a < lam then range (@Sum.inl Unit X) ×ˢ range (@Sum.inr Unit Y) else ∅) := by
    split_ifs
    · exact isOpen_range_inl.prod isOpen_range_inr
    · exact isOpen_empty
  exact h1.union (h2.union h3)

private lemma reservoirLeft_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) :
    reservoirLeft μ ν univ = μ univ + ν univ := by
  simp [reservoirLeft, Measure.map_apply measurable_inr .univ]

private lemma reservoirRight_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) :
    reservoirRight μ ν univ = μ univ + ν univ := by
  simp [reservoirRight, Measure.map_apply measurable_inr .univ, add_comm]

private lemma reservoirLeft_image_inr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {A : Set X} (hA : MeasurableSet A) :
    reservoirLeft μ ν (Sum.inr '' A) = μ A := by
  have hm : MeasurableSet (Sum.inr '' A : Set (Unit ⊕ X)) :=
    MeasurableEmbedding.inr.measurableSet_image.2 hA
  rw [reservoirLeft, add_apply, Measure.map_apply measurable_inr hm,
    Sum.inr_injective.preimage_image, smul_apply, Measure.dirac_apply' _ hm]
  simp

private lemma reservoirRight_image_inr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {B : Set Y} (hB : MeasurableSet B) :
    reservoirRight μ ν (Sum.inr '' B) = ν B := by
  have hm : MeasurableSet (Sum.inr '' B : Set (Unit ⊕ Y)) :=
    MeasurableEmbedding.inr.measurableSet_image.2 hB
  rw [reservoirRight, add_apply, Measure.map_apply measurable_inr hm,
    Sum.inr_injective.preimage_image, smul_apply, Measure.dirac_apply' _ hm]
  simp

private lemma isSubCoupling_comap_reservoir {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {γ : Measure ((Unit ⊕ X) × (Unit ⊕ Y))}
    (hγ : TauCeti.IsCoupling γ (reservoirLeft μ ν) (reservoirRight μ ν)) :
    IsSubCoupling (γ.comap (Prod.map Sum.inr Sum.inr)) μ ν := by
  have hemb := MeasurableEmbedding.prodMap (@MeasurableEmbedding.inr Unit X _ _)
    (@MeasurableEmbedding.inr Unit Y _ _)
  refine ⟨Measure.le_iff.2 fun A hA ↦ ?_, Measure.le_iff.2 fun B hB ↦ ?_⟩
  · rw [Measure.fst_apply hA, hemb.comap_apply,
      show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Y) by ext ⟨x, y⟩; simp,
      Set.prodMap_image_prod, image_univ]
    calc γ ((Sum.inr '' A) ×ˢ range Sum.inr)
        ≤ γ ((Sum.inr '' A) ×ˢ univ) := measure_mono (prod_mono subset_rfl (subset_univ _))
      _ = γ.fst (Sum.inr '' A) := by
          rw [Measure.fst_apply (MeasurableEmbedding.inr.measurableSet_image.2 hA)]
          congr 1; ext ⟨u, v⟩; simp
      _ = μ A := by rw [hγ.fst_eq, reservoirLeft_image_inr μ ν hA]
  · rw [Measure.snd_apply hB, hemb.comap_apply,
      show Prod.snd ⁻¹' B = (univ : Set X) ×ˢ B by ext ⟨x, y⟩; simp,
      Set.prodMap_image_prod, image_univ]
    calc γ (range Sum.inr ×ˢ (Sum.inr '' B))
        ≤ γ (univ ×ˢ (Sum.inr '' B)) := measure_mono (prod_mono (subset_univ _) subset_rfl)
      _ = γ.snd (Sum.inr '' B) := by
          rw [Measure.snd_apply (MeasurableEmbedding.inr.measurableSet_image.2 hB)]
          congr 1; ext ⟨u, v⟩; simp
      _ = ν B := by rw [hγ.snd_eq, reservoirRight_image_inr μ ν hB]

private lemma unbalancedPlanCost_comap_reservoir {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : Measure ((Unit ⊕ X) × (Unit ⊕ Y))}
    (hγ : TauCeti.IsCoupling γ (reservoirLeft μ ν) (reservoirRight μ ν)) :
    unbalancedPlanCost c lam (γ.comap (Prod.map Sum.inr Sum.inr)) μ ν =
      ∫⁻ w, reservoirCost c lam w ∂γ := by
  set f := Prod.map (@Sum.inr Unit X) (@Sum.inr Unit Y)
  have hemb : MeasurableEmbedding f :=
    MeasurableEmbedding.prodMap MeasurableEmbedding.inr MeasurableEmbedding.inr
  set π := γ.comap f
  have hS11 : MeasurableSet (range f) := hemb.measurableSet_range
  have hrng : range f = range (@Sum.inr Unit X) ×ˢ range (@Sum.inr Unit Y) := by
    rw [← image_univ, ← univ_prod_univ, Set.prodMap_image_prod, image_univ, image_univ]
  set S10 : Set ((Unit ⊕ X) × (Unit ⊕ Y)) := range Sum.inr ×ˢ range Sum.inl
  set S01 : Set ((Unit ⊕ X) × (Unit ⊕ Y)) := range Sum.inl ×ˢ range Sum.inr
  set S00 : Set ((Unit ⊕ X) × (Unit ⊕ Y)) := range Sum.inl ×ˢ range Sum.inl
  have hmrX : MeasurableSet (range (@Sum.inr Unit X)) :=
    image_univ ▸ MeasurableEmbedding.inr.measurableSet_image.2 .univ
  have hmlX : MeasurableSet (range (@Sum.inl Unit X)) :=
    image_univ ▸ MeasurableEmbedding.inl.measurableSet_image.2 .univ
  have hmrY : MeasurableSet (range (@Sum.inr Unit Y)) :=
    image_univ ▸ MeasurableEmbedding.inr.measurableSet_image.2 .univ
  have hmlY : MeasurableSet (range (@Sum.inl Unit Y)) :=
    image_univ ▸ MeasurableEmbedding.inl.measurableSet_image.2 .univ
  have hS10 : MeasurableSet S10 := hmrX.prod hmlY
  have hS01 : MeasurableSet S01 := hmlX.prod hmrY
  have hS00 : MeasurableSet S00 := hmlX.prod hmlY
  have hπu : γ (range f) = π univ := by
    rw [hemb.comap_apply, image_univ]
  have hmap : π.map f = γ.restrict (range f) := hemb.map_comap γ
  have hint11 : ∫⁻ w in range f, reservoirCost c lam w ∂γ = ∫⁻ z, c z ∂π := by
    rw [← hmap, hemb.lintegral_map]
    rfl
  have hfinL : IsFiniteMeasure (reservoirLeft μ ν) := ⟨by
    rw [reservoirLeft_univ]
    exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩
  have hγ_top : IsFiniteMeasure γ := hγ.isFiniteMeasure
  have hπ_top : π univ ≠ ∞ := by rw [← hπu]; exact measure_ne_top γ (range f)
  have h10_u : range f ∪ S10 = range (@Sum.inr Unit X) ×ˢ univ := by
    ext ⟨u, v⟩; cases u <;> cases v <;> simp [hrng, S10]
  have h10_disj : Disjoint (range f) S10 := by
    rw [disjoint_iff_inter_eq_empty]; ext ⟨u, v⟩; cases u <;> cases v <;> simp [hrng, S10]
  have hγ10 : γ S10 = μ univ - π univ := by
    have hsum : γ (range f) + γ S10 = μ univ := by
      rw [← measure_union h10_disj hS10, h10_u,
        show range (@Sum.inr Unit X) ×ˢ (univ : Set (Unit ⊕ Y)) =
          Prod.fst ⁻¹' range Sum.inr by ext ⟨u, v⟩; simp,
        ← Measure.fst_apply hmrX, hγ.fst_eq,
        ← image_univ, reservoirLeft_image_inr μ ν .univ]
    rw [hπu] at hsum
    rw [← hsum, ENNReal.add_sub_cancel_left hπ_top]
  have h01_u : range f ∪ S01 = univ ×ˢ range (@Sum.inr Unit Y) := by
    ext ⟨u, v⟩; cases u <;> cases v <;> simp [hrng, S01]
  have h01_disj : Disjoint (range f) S01 := by
    rw [disjoint_iff_inter_eq_empty]; ext ⟨u, v⟩; cases u <;> cases v <;> simp [hrng, S01]
  have hγ01 : γ S01 = ν univ - π univ := by
    have hsum : γ (range f) + γ S01 = ν univ := by
      rw [← measure_union h01_disj hS01, h01_u,
        show (univ : Set (Unit ⊕ X)) ×ˢ range (@Sum.inr Unit Y) =
          Prod.snd ⁻¹' range Sum.inr by ext ⟨u, v⟩; simp,
        ← Measure.snd_apply hmrY, hγ.snd_eq,
        ← image_univ, reservoirRight_image_inr μ ν .univ]
    rw [hπu] at hsum
    rw [← hsum, ENNReal.add_sub_cancel_left hπ_top]
  have hint10 : ∫⁻ w in S10, reservoirCost c lam w ∂γ = lam * (μ univ - π univ) := by
    rw [setLIntegral_congr_fun hS10 (g := fun _ ↦ lam) (fun ⟨u, v⟩ hw ↦ ?_),
      setLIntegral_const, hγ10]
    rcases hw with ⟨⟨x, rfl⟩, ⟨⟨⟩, rfl⟩⟩; rfl
  have hint01 : ∫⁻ w in S01, reservoirCost c lam w ∂γ = lam * (ν univ - π univ) := by
    rw [setLIntegral_congr_fun hS01 (g := fun _ ↦ lam) (fun ⟨u, v⟩ hw ↦ ?_),
      setLIntegral_const, hγ01]
    rcases hw with ⟨⟨⟨⟩, rfl⟩, ⟨y, rfl⟩⟩; rfl
  have hint00 : ∫⁻ w in S00, reservoirCost c lam w ∂γ = 0 := by
    rw [setLIntegral_congr_fun hS00 (g := fun _ ↦ 0) (fun ⟨u, v⟩ hw ↦ ?_), lintegral_zero]
    rcases hw with ⟨⟨⟨⟩, rfl⟩, ⟨⟨⟩, rfl⟩⟩; rfl
  have hcompl : (range f)ᶜ = S10 ∪ (S01 ∪ S00) := by
    ext ⟨u, v⟩; cases u <;> cases v <;> simp [hrng, S10, S01, S00]
  have hd1 : Disjoint S10 (S01 ∪ S00) := by
    rw [disjoint_iff_inter_eq_empty]; ext ⟨u, v⟩; cases u <;> cases v <;> simp [S10, S01, S00]
  have hd2 : Disjoint S01 S00 := by
    rw [disjoint_iff_inter_eq_empty]; ext ⟨u, v⟩; cases u <;> cases v <;> simp [S01, S00]
  rw [← lintegral_add_compl (reservoirCost c lam) hS11, hcompl,
    lintegral_union (hS01.union hS00) hd1, lintegral_union hS00 hd2,
    hint11, hint10, hint01, hint00, add_zero, ← mul_add, unbalancedPlanCost_def]

private lemma exists_reservoirCoupling_of_isSubCoupling {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : Measure (X × Y)} (hπ : IsSubCoupling π μ ν) :
    ∃ γ : Measure ((Unit ⊕ X) × (Unit ⊕ Y)),
      TauCeti.IsCoupling γ (reservoirLeft μ ν) (reservoirRight μ ν) ∧
        ∫⁻ w, reservoirCost c lam w ∂γ = unbalancedPlanCost c lam π μ ν := by
  have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hπ.fst_le
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hπ.snd_le
  have : IsFiniteMeasure π :=
    ⟨(Measure.fst_univ.symm.trans_le (hπ.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
  set f := Prod.map (@Sum.inr Unit X) (@Sum.inr Unit Y)
  have hemb : MeasurableEmbedding f :=
    MeasurableEmbedding.prodMap MeasurableEmbedding.inr MeasurableEmbedding.inr
  set μr : Measure (Unit ⊕ X) := (μ - π.fst).map Sum.inr
  set νr : Measure (Unit ⊕ Y) := (ν - π.snd).map Sum.inr
  set δX : Measure (Unit ⊕ X) := Measure.dirac (Sum.inl ())
  set δY : Measure (Unit ⊕ Y) := Measure.dirac (Sum.inl ())
  have : IsFiniteMeasure μr := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure νr := Measure.isFiniteMeasure_map _ _
  set γ : Measure ((Unit ⊕ X) × (Unit ⊕ Y)) :=
    π.map f + μr.prod δY + δX.prod νr + (π univ) • (δX.prod δY)
  have hμr_u : μr univ = μ univ - π univ := by
    rw [Measure.map_apply measurable_inr .univ, preimage_univ, Measure.sub_apply .univ hπ.fst_le,
      Measure.fst_univ]
  have hνr_u : νr univ = ν univ - π univ := by
    rw [Measure.map_apply measurable_inr .univ, preimage_univ, Measure.sub_apply .univ hπ.snd_le,
      Measure.snd_univ]
  have hfst_prod (σ₁ : Measure (Unit ⊕ X)) (σ₂ : Measure (Unit ⊕ Y)) [SFinite σ₂] :
      (σ₁.prod σ₂).fst = (σ₂ univ) • σ₁ := by
    ext A hA
    rw [Measure.fst_apply hA, show Prod.fst ⁻¹' A = A ×ˢ univ by ext ⟨u, v⟩; simp,
      Measure.prod_prod, smul_apply, smul_eq_mul, mul_comm]
  have hsnd_prod (σ₁ : Measure (Unit ⊕ X)) (σ₂ : Measure (Unit ⊕ Y)) [SFinite σ₁] [SFinite σ₂] :
      (σ₁.prod σ₂).snd = (σ₁ univ) • σ₂ := by
    ext B hB
    rw [Measure.snd_apply hB, show Prod.snd ⁻¹' B = univ ×ˢ B by ext ⟨u, v⟩; simp,
      Measure.prod_prod, smul_apply, smul_eq_mul]
  have hfst4 : ((π univ) • (δX.prod δY)).fst = (π univ) • δX := by
    ext A hA
    rw [Measure.fst_apply hA, smul_apply, show Prod.fst ⁻¹' A = A ×ˢ univ by ext ⟨u, v⟩; simp,
      Measure.prod_prod, show δY univ = 1 from measure_univ, mul_one, smul_apply]
  have hsnd4 : ((π univ) • (δX.prod δY)).snd = (π univ) • δY := by
    ext B hB
    rw [Measure.snd_apply hB, smul_apply, show Prod.snd ⁻¹' B = univ ×ˢ B by ext ⟨u, v⟩; simp,
      Measure.prod_prod, show δX univ = 1 from measure_univ, one_mul, smul_apply]
  have hcoup : TauCeti.IsCoupling γ (reservoirLeft μ ν) (reservoirRight μ ν) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst_add, Measure.fst_add, Measure.fst_add, hfst4,
        hfst_prod μr δY, hfst_prod δX νr, show δY univ = 1 from measure_univ, one_smul, hνr_u]
      have h1 : (π.map f).fst + μr = μ.map Sum.inr := by
        rw [Measure.fst, Measure.map_map measurable_fst hemb.measurable,
          show Prod.fst ∘ f = Sum.inr ∘ Prod.fst from rfl,
          ← Measure.map_map measurable_inr measurable_fst, ← Measure.fst,
          ← Measure.map_add _ _ measurable_inr, add_comm, Measure.sub_add_cancel_of_le hπ.fst_le]
      have h2 : (ν univ - π univ) • δX + (π univ) • δX = (ν univ) • δX := by
        rw [← add_smul, tsub_add_cancel_of_le (Measure.snd_univ.symm.trans_le (hπ.snd_le univ))]
      rw [h1, add_assoc, h2, reservoirLeft]
    · rw [Measure.snd_add, Measure.snd_add, Measure.snd_add, hsnd4,
        hsnd_prod μr δY, hsnd_prod δX νr, show δX univ = 1 from measure_univ, one_smul, hμr_u]
      have h1 : (π.map f).snd + νr = ν.map Sum.inr := by
        rw [Measure.snd, Measure.map_map measurable_snd hemb.measurable,
          show Prod.snd ∘ f = Sum.inr ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_inr measurable_snd, ← Measure.snd,
          ← Measure.map_add _ _ measurable_inr, add_comm, Measure.sub_add_cancel_of_le hπ.snd_le]
      have h2 : (μ univ - π univ) • δY + (π univ) • δY = (μ univ) • δY := by
        rw [← add_smul, tsub_add_cancel_of_le (Measure.fst_univ.symm.trans_le (hπ.fst_le univ))]
      calc (π.map f).snd + (μ univ - π univ) • δY + νr + (π univ) • δY
          = ((π.map f).snd + νr) + ((μ univ - π univ) • δY + (π univ) • δY) := by abel
        _ = reservoirRight μ ν := by rw [h1, h2, reservoirRight]
  have hcomap : γ.comap f = π := by
    ext A hA
    rw [hemb.comap_apply]
    have hA' : MeasurableSet (f '' A) := hemb.measurableSet_image.2 hA
    have hmrX : MeasurableSet (range (@Sum.inr Unit X)) :=
      image_univ ▸ MeasurableEmbedding.inr.measurableSet_image.2 .univ
    have hmrY : MeasurableSet (range (@Sum.inr Unit Y)) :=
      image_univ ▸ MeasurableEmbedding.inr.measurableSet_image.2 .univ
    have hδX0 : δX (range Sum.inr) = 0 := by simp [δX, Measure.dirac_apply' _ hmrX]
    have hδY0 : δY (range Sum.inr) = 0 := by simp [δY, Measure.dirac_apply' _ hmrY]
    have hsubA : f '' A ⊆ range (@Sum.inr Unit X) ×ˢ range (@Sum.inr Unit Y) := by
      rintro _ ⟨⟨x, y⟩, -, rfl⟩; exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    have hz1 : (μr.prod δY) (f '' A) = 0 := nonpos_iff_eq_zero.1 <|
      (measure_mono hsubA).trans_eq (by rw [Measure.prod_prod, hδY0, mul_zero])
    have hz2 : (δX.prod νr) (f '' A) = 0 := nonpos_iff_eq_zero.1 <|
      (measure_mono hsubA).trans_eq (by rw [Measure.prod_prod, hδX0, zero_mul])
    have hz3 : ((π univ) • (δX.prod δY)) (f '' A) = 0 := nonpos_iff_eq_zero.1 <|
      (measure_mono hsubA).trans_eq
        (by rw [smul_apply, Measure.prod_prod, hδX0, zero_mul, smul_zero])
    simp only [γ, add_apply, hz1, hz2, hz3, add_zero, Measure.map_apply hemb.measurable hA',
      hemb.injective.preimage_image]
  exact ⟨γ, hcoup, (unbalancedPlanCost_comap_reservoir hcoup).symm.trans (by rw [hcomap])⟩

private lemma unbalancedTransportCost_eq_reservoir_transportCost {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    unbalancedTransportCost c lam μ ν =
      TauCeti.transportCost (reservoirCost c lam) (reservoirLeft μ ν) (reservoirRight μ ν) := by
  refine le_antisymm (TauCeti.le_transportCost fun γ hγ ↦ ?_)
    (le_unbalancedTransportCost fun π hπ ↦ ?_)
  · exact (unbalancedTransportCost_le_unbalancedPlanCost
      (isSubCoupling_comap_reservoir hγ)).trans_eq (unbalancedPlanCost_comap_reservoir hγ)
  · obtain ⟨γ, hγ, heq⟩ := exists_reservoirCoupling_of_isSubCoupling (c := c) (lam := lam) hπ
    exact (TauCeti.transportCost_le_lintegral hγ _).trans_eq heq

private lemma transportCost_smul_measure_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : α × β → ℝ≥0∞) (μ : Measure α) (ν : Measure β) {m : ℝ≥0∞} (hm0 : m ≠ 0) (hm_top : m ≠ ∞) :
    TauCeti.transportCost c (m • μ) (m • ν) = m * TauCeti.transportCost c μ ν := by
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · conv_rhs => rw [TauCeti.transportCost_def]
    rw [ENNReal.mul_iInf_of_ne hm0 hm_top]
    refine le_iInf fun π ↦ ?_
    by_cases hπ : TauCeti.IsCoupling π μ ν
    · rw [iInf_pos hπ]
      exact (TauCeti.transportCost_le_lintegral (hπ.smul m) c).trans_eq
        (by rw [lintegral_smul_measure, smul_eq_mul])
    · rw [iInf_neg hπ, ENNReal.mul_top hm0]; exact le_top
  · have hπ' : TauCeti.IsCoupling (m⁻¹ • π) μ ν := by
      have h := hπ.smul m⁻¹
      rwa [smul_smul, smul_smul, ENNReal.inv_mul_cancel hm0 hm_top, one_smul, one_smul] at h
    calc m * TauCeti.transportCost c μ ν
        ≤ m * ∫⁻ z, c z ∂(m⁻¹ • π) := by gcongr; exact TauCeti.transportCost_le_lintegral hπ' c
      _ = ∫⁻ z, c z ∂π := by
          rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hm0 hm_top, one_mul]

/-- **Primal attainment for unbalanced optimal transport on Polish spaces**: every lower
semicontinuous cost `c : X × Y → ℝ≥0∞` and penalty `lam ∈ [0, ∞]` admits an optimal sub-coupling
between arbitrary finite Borel measures `μ` and `ν`. -/
theorem exists_isOptimalSubCoupling {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (lam : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ π, IsOptimalSubCoupling c lam π μ ν := by
  have : BorelSpace (Unit ⊕ X) := borelSpace_sum
  have : BorelSpace (Unit ⊕ Y) := borelSpace_sum
  set M := μ univ + ν univ
  rcases eq_or_ne M 0 with hM0 | hM0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1
      (nonpos_iff_eq_zero.1 (le_self_add.trans_eq hM0))
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1
      (nonpos_iff_eq_zero.1 (le_add_self.trans_eq hM0))
    subst hμ0 hν0
    refine ⟨0, isSubCoupling_zero 0 0, le_antisymm ?_
      (unbalancedTransportCost_le_unbalancedPlanCost (isSubCoupling_zero 0 0))⟩
    simp [unbalancedPlanCost_zero_plan]
  · have hM_top : M ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top μ univ, measure_ne_top ν univ⟩
    set hatμ := M⁻¹ • reservoirLeft μ ν
    set hatν := M⁻¹ • reservoirRight μ ν
    have hprobμ : IsProbabilityMeasure hatμ :=
      ⟨by rw [smul_apply, reservoirLeft_univ, smul_eq_mul, ENNReal.inv_mul_cancel hM0 hM_top]⟩
    have hprobν : IsProbabilityMeasure hatν :=
      ⟨by rw [smul_apply, reservoirRight_univ, smul_eq_mul, ENNReal.inv_mul_cancel hM0 hM_top]⟩
    obtain ⟨γ₀, hγ₀⟩ := TauCeti.exists_isOptimalCoupling hatμ hatν
      (lowerSemicontinuous_reservoirCost hc lam)
    set γ := M • γ₀
    have hγ_coup : TauCeti.IsCoupling γ (reservoirLeft μ ν) (reservoirRight μ ν) := by
      have h := hγ₀.toIsCoupling.smul M
      rwa [smul_smul, smul_smul, ENNReal.mul_inv_cancel hM0 hM_top, one_smul, one_smul] at h
    refine ⟨γ.comap (Prod.map Sum.inr Sum.inr), isSubCoupling_comap_reservoir hγ_coup, ?_⟩
    rw [unbalancedPlanCost_comap_reservoir hγ_coup, lintegral_smul_measure, smul_eq_mul,
      hγ₀.lintegral_eq, unbalancedTransportCost_eq_reservoir_transportCost]
    have hscale := transportCost_smul_measure_aux (reservoirCost c lam) hatμ hatν hM0 hM_top
    simpa [hatμ, hatν, smul_smul, ENNReal.mul_inv_cancel hM0 hM_top] using hscale.symm

/-- **Strong unbalanced Kantorovich duality on Polish spaces**: for a lower semicontinuous cost
`c : X × Y → ℝ≥0∞` and finite penalty `lam : ℝ≥0`, `unbalancedTransportCost c lam μ ν` is the
least upper bound in `ℝ≥0∞` of `ENNReal.ofReal (∫ φ dμ + ∫ ψ dν)` over bounded continuous
potentials `(φ, ψ)` bounded in absolute value by `lam` and satisfying `φ x + ψ y ≤ c (x, y)`. -/
theorem isLUB_ofReal_unbalancedDual_of_lowerSemicontinuous {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (lam : ℝ≥0)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsLUB {r : ℝ≥0∞ | ∃ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ),
        (∀ x, |φ x| ≤ lam) ∧ (∀ y, |ψ y| ≤ lam) ∧
          (∀ x y, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) ∧
          ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) = r}
      (unbalancedTransportCost c (lam : ℝ≥0∞) μ ν) := by
  have : BorelSpace (Unit ⊕ X) := borelSpace_sum
  have : BorelSpace (Unit ⊕ Y) := borelSpace_sum
  constructor
  · rintro r ⟨φ, ψ, hφb, hψb, hfeas, rfl⟩
    refine le_unbalancedTransportCost fun π hπ ↦ ?_
    have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hπ.fst_le
    have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hπ.snd_le
    have : IsFiniteMeasure π :=
      ⟨(Measure.fst_univ.symm.trans_le (hπ.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
    have hμ_split : ∫ x, φ x ∂μ = (∫ x, φ x ∂π.fst) + ∫ x, φ x ∂(μ - π.fst) := by
      conv_lhs => rw [← Measure.sub_add_cancel_of_le hπ.fst_le, add_comm]
      exact integral_add_measure (φ.integrable π.fst) (φ.integrable (μ - π.fst))
    have hν_split : ∫ y, ψ y ∂ν = (∫ y, ψ y ∂π.snd) + ∫ y, ψ y ∂(ν - π.snd) := by
      conv_lhs => rw [← Measure.sub_add_cancel_of_le hπ.snd_le, add_comm]
      exact integral_add_measure (ψ.integrable π.snd) (ψ.integrable (ν - π.snd))
    have hfst : ∫ x, φ x ∂π.fst = ∫ z, φ z.1 ∂π :=
      integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable
    have hsnd : ∫ y, ψ y ∂π.snd = ∫ z, ψ z.2 ∂π :=
      integral_map measurable_snd.aemeasurable ψ.continuous.aestronglyMeasurable
    have hpair : (∫ x, φ x ∂π.fst) + ∫ y, ψ y ∂π.snd = ∫ z, (φ z.1 + ψ z.2) ∂π := by
      rw [hfst, hsnd]
      exact (integral_add
        ((φ.compContinuous ContinuousMap.fst).integrable π)
        ((ψ.compContinuous ContinuousMap.snd).integrable π)).symm
    have hres_μ : ∫ x, φ x ∂(μ - π.fst) ≤ (lam : ℝ) * (μ - π.fst).real univ := by
      refine (integral_mono (φ.integrable _) (integrable_const (lam : ℝ))
        fun x ↦ (abs_le.1 (hφb x)).2).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm]
    have hres_ν : ∫ y, ψ y ∂(ν - π.snd) ≤ (lam : ℝ) * (ν - π.snd).real univ := by
      refine (integral_mono (ψ.integrable _) (integrable_const (lam : ℝ))
        fun y ↦ (abs_le.1 (hψb y)).2).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm]
    have hsum : ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν ≤
        (∫ z, (φ z.1 + ψ z.2) ∂π) +
          (lam : ℝ) * ((μ - π.fst).real univ + (ν - π.snd).real univ) := by
      linarith
    refine (ENNReal.ofReal_le_ofReal hsum).trans (ENNReal.ofReal_add_le.trans ?_)
    have h1 : ENNReal.ofReal (∫ z, (φ z.1 + ψ z.2) ∂π) ≤ ∫⁻ z, c z ∂π :=
      TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
        (lintegral_mono fun z ↦ hfeas z.1 z.2)
    have h2 : ENNReal.ofReal ((lam : ℝ) * ((μ - π.fst).real univ + (ν - π.snd).real univ)) =
        (lam : ℝ≥0∞) * ((μ univ - π univ) + (ν univ - π univ)) := by
      rw [ENNReal.ofReal_mul lam.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
        ofReal_measureReal, ofReal_measureReal,
        Measure.sub_apply .univ hπ.fst_le, Measure.sub_apply .univ hπ.snd_le,
        Measure.fst_univ, Measure.snd_univ]
    exact add_le_add h1 h2.le
  · intro b hb
    set M := μ univ + ν univ
    rcases eq_or_ne M 0 with hM0 | hM0
    · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1
        (nonpos_iff_eq_zero.1 (le_self_add.trans_eq hM0))
      have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1
        (nonpos_iff_eq_zero.1 (le_add_self.trans_eq hM0))
      subst hμ0 hν0
      exact (unbalancedTransportCost_le_mul_add_univ c (lam : ℝ≥0∞) 0 0).trans (by simp)
    · have hM_top : M ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top μ univ, measure_ne_top ν univ⟩
      set hatμ := M⁻¹ • reservoirLeft μ ν
      set hatν := M⁻¹ • reservoirRight μ ν
      have : IsProbabilityMeasure hatμ :=
        ⟨by rw [smul_apply, reservoirLeft_univ, smul_eq_mul, ENNReal.inv_mul_cancel hM0 hM_top]⟩
      have : IsProbabilityMeasure hatν :=
        ⟨by rw [smul_apply, reservoirRight_univ, smul_eq_mul, ENNReal.inv_mul_cancel hM0 hM_top]⟩
      have hscale : unbalancedTransportCost c (lam : ℝ≥0∞) μ ν =
          M * TauCeti.transportCost (reservoirCost c (lam : ℝ≥0∞)) hatμ hatν := by
        rw [unbalancedTransportCost_eq_reservoir_transportCost]
        have hs := transportCost_smul_measure_aux
          (reservoirCost c (lam : ℝ≥0∞)) hatμ hatν hM0 hM_top
        simpa [hatμ, hatν, smul_smul, ENNReal.mul_inv_cancel hM0 hM_top] using hs
      have hdual :=
        TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
          (lowerSemicontinuous_reservoirCost hc (lam : ℝ≥0∞)) (μ := hatμ) (ν := hatν)
      rw [hscale, ← hdual.sSup_eq, ENNReal.mul_sSup]
      refine iSup₂_le fun r hr ↦ ?_
      rcases hr with ⟨hatφ, hatψ, hfeas, rfl⟩
      have h00 : hatφ (Sum.inl ()) + hatψ (Sum.inl ()) ≤ 0 := by
        have h := hfeas.ofReal_add_le (Sum.inl ()) (Sum.inl ())
        simpa [reservoirCost] using h
      have h10 (x : X) : hatφ (Sum.inr x) + hatψ (Sum.inl ()) ≤ (lam : ℝ) := by
        have h := hfeas.ofReal_add_le (Sum.inr x) (Sum.inl ())
        rwa [reservoirCost, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff lam.coe_nonneg] at h
      have h01 (y : Y) : hatφ (Sum.inl ()) + hatψ (Sum.inr y) ≤ (lam : ℝ) := by
        have h := hfeas.ofReal_add_le (Sum.inl ()) (Sum.inr y)
        rwa [reservoirCost, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff lam.coe_nonneg] at h
      have h11 (x : X) (y : Y) :
          ENNReal.ofReal (hatφ (Sum.inr x) + hatψ (Sum.inr y)) ≤ c (x, y) :=
        hfeas.ofReal_add_le (Sum.inr x) (Sum.inr y)
      let φ₂ : X →ᵇ ℝ := hatφ.compContinuous ⟨Sum.inr, continuous_inr⟩ +
        BoundedContinuousFunction.const X (hatψ (Sum.inl ()))
      let ψ₂ : Y →ᵇ ℝ := hatψ.compContinuous ⟨Sum.inr, continuous_inr⟩ +
        BoundedContinuousFunction.const Y (hatφ (Sum.inl ()))
      let φ : X →ᵇ ℝ := φ₂ ⊔ BoundedContinuousFunction.const X (-(lam : ℝ))
      let ψ : Y →ᵇ ℝ := ψ₂ ⊔ BoundedContinuousFunction.const Y (-(lam : ℝ))
      have hφ_abs (x : X) : |φ x| ≤ lam := by
        change |max (hatφ (Sum.inr x) + hatψ (Sum.inl ())) (-(lam : ℝ))| ≤ lam
        exact abs_le.2 ⟨le_max_right _ _, max_le (h10 x) (neg_le_self lam.coe_nonneg)⟩
      have hψ_abs (y : Y) : |ψ y| ≤ lam := by
        change |max (hatψ (Sum.inr y) + hatφ (Sum.inl ())) (-(lam : ℝ))| ≤ lam
        exact abs_le.2 ⟨le_max_right _ _,
          max_le (by rw [add_comm]; exact h01 y) (neg_le_self lam.coe_nonneg)⟩
      have hφψ_feas (x : X) (y : Y) : ENNReal.ofReal (φ x + ψ y) ≤ c (x, y) := by
        by_cases hx : φ₂ x ≤ -(lam : ℝ)
        · have hφx : φ x = -(lam : ℝ) := max_eq_right hx
          have hle : φ x + ψ y ≤ 0 := by linarith [(abs_le.1 (hψ_abs y)).2]
          simp [ENNReal.ofReal_eq_zero.2 hle]
        · by_cases hy : ψ₂ y ≤ -(lam : ℝ)
          · have hψy : ψ y = -(lam : ℝ) := max_eq_right hy
            have hle : φ x + ψ y ≤ 0 := by linarith [(abs_le.1 (hφ_abs x)).2]
            simp [ENNReal.ofReal_eq_zero.2 hle]
          · have hφx : φ x = hatφ (Sum.inr x) + hatψ (Sum.inl ()) := max_eq_left (le_of_not_ge hx)
            have hψy : ψ y = hatψ (Sum.inr y) + hatφ (Sum.inl ()) := max_eq_left (le_of_not_ge hy)
            refine (ENNReal.ofReal_le_ofReal ?_).trans (h11 x y)
            linarith [h00]
      have hM_mul : M.toReal * TauCeti.kantorovichDualValue hatμ hatν hatφ hatψ =
          ∫ x, φ₂ x ∂μ + ∫ y, ψ₂ y ∂ν := by
        have hhatμ : M • hatμ = reservoirLeft μ ν := by
          simp [hatμ, smul_smul, ENNReal.mul_inv_cancel hM0 hM_top]
        have hhatν : M • hatν = reservoirRight μ ν := by
          simp [hatν, smul_smul, ENNReal.mul_inv_cancel hM0 hM_top]
        have hintL : M.toReal * ∫ u, hatφ u ∂hatμ =
            (∫ x, hatφ (Sum.inr x) ∂μ) + ν.real univ * hatφ (Sum.inl ()) := by
          have hs : ∫ u, hatφ u ∂(reservoirLeft μ ν) = M.toReal * ∫ u, hatφ u ∂hatμ := by
            rw [← hhatμ, integral_smul_measure, smul_eq_mul]
          have : IsFiniteMeasure (μ.map (@Sum.inr Unit X)) :=
            Measure.isFiniteMeasure_map μ Sum.inr
          have : IsFiniteMeasure ((ν univ) • Measure.dirac (@Sum.inl Unit X ())) :=
            ⟨by simp [measure_lt_top ν univ]⟩
          rw [← hs, reservoirLeft, integral_add_measure
              (hatφ.integrable _) (hatφ.integrable _),
            integral_map measurable_inr.aemeasurable hatφ.continuous.aestronglyMeasurable,
            integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]
        have hintR : M.toReal * ∫ v, hatψ v ∂hatν =
            (∫ y, hatψ (Sum.inr y) ∂ν) + μ.real univ * hatψ (Sum.inl ()) := by
          have hs : ∫ v, hatψ v ∂(reservoirRight μ ν) = M.toReal * ∫ v, hatψ v ∂hatν := by
            rw [← hhatν, integral_smul_measure, smul_eq_mul]
          have : IsFiniteMeasure (ν.map (@Sum.inr Unit Y)) :=
            Measure.isFiniteMeasure_map ν Sum.inr
          have : IsFiniteMeasure ((μ univ) • Measure.dirac (@Sum.inl Unit Y ())) :=
            ⟨by simp [measure_lt_top μ univ]⟩
          rw [← hs, reservoirRight, integral_add_measure
              (hatψ.integrable _) (hatψ.integrable _),
            integral_map measurable_inr.aemeasurable hatψ.continuous.aestronglyMeasurable,
            integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]
        have hφ2_int : ∫ x, φ₂ x ∂μ =
            (∫ x, hatφ (Sum.inr x) ∂μ) + μ.real univ * hatψ (Sum.inl ()) := by
          have hi : Integrable (fun x : X ↦ hatφ (Sum.inr x)) μ :=
            (hatφ.compContinuous ⟨Sum.inr, continuous_inr⟩).integrable μ
          change ∫ x, (hatφ (Sum.inr x) + hatψ (Sum.inl ())) ∂μ = _
          rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul]
        have hψ2_int : ∫ y, ψ₂ y ∂ν =
            (∫ y, hatψ (Sum.inr y) ∂ν) + ν.real univ * hatφ (Sum.inl ()) := by
          have hi : Integrable (fun y : Y ↦ hatψ (Sum.inr y)) ν :=
            (hatψ.compContinuous ⟨Sum.inr, continuous_inr⟩).integrable ν
          change ∫ y, (hatψ (Sum.inr y) + hatφ (Sum.inl ())) ∂ν = _
          rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul]
        rw [TauCeti.kantorovichDualValue_def, mul_add, hintL, hintR, hφ2_int, hψ2_int]
        ring
      have hclamp : ∫ x, φ₂ x ∂μ + ∫ y, ψ₂ y ∂ν ≤ ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν :=
        add_le_add (integral_mono (φ₂.integrable μ) (φ.integrable μ) fun x ↦ le_max_left _ _)
          (integral_mono (ψ₂.integrable ν) (ψ.integrable ν) fun y ↦ le_max_left _ _)
      calc M * ENNReal.ofReal (TauCeti.kantorovichDualValue hatμ hatν hatφ hatψ)
          = ENNReal.ofReal (M.toReal * TauCeti.kantorovichDualValue hatμ hatν hatφ hatψ) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM_top]
        _ ≤ ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) :=
            ENNReal.ofReal_le_ofReal (hM_mul ▸ hclamp)
        _ ≤ b := hb ⟨φ, ψ, hφ_abs, hψ_abs, hφψ_feas, rfl⟩

/-- Equality form of strong unbalanced Kantorovich duality on Polish spaces. -/
theorem unbalancedTransportCost_eq_sSup_ofReal_unbalancedDual_of_lowerSemicontinuous
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (lam : ℝ≥0)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    unbalancedTransportCost c (lam : ℝ≥0∞) μ ν =
      sSup {r : ℝ≥0∞ | ∃ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ),
        (∀ x, |φ x| ≤ lam) ∧ (∀ y, |ψ y| ≤ lam) ∧
          (∀ x y, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) ∧
          ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) = r} :=
  (isLUB_ofReal_unbalancedDual_of_lowerSemicontinuous hc lam μ ν).sSup_eq.symm

end ReservoirAndDuality

/-! ### 3. Point-mass evaluations and sharp `2 * lam` phase-transition benchmarks on `ℝ` -/

section Benchmarks

/-- Between two unit point masses `δ_x` and `δ_y`, `unbalancedTransportCost c lam` equals
`min (c (x, y)) (2 * lam)` for any measurable cost `c`. -/
@[simp, grind =]
theorem unbalancedTransportCost_dirac_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) (lam : ℝ≥0∞) (x : X) (y : Y) :
    unbalancedTransportCost c lam (Measure.dirac x) (Measure.dirac y) =
      min (c (x, y)) (2 * lam) := by
  rw [unbalancedTransportCost_eq_transportCost_min hc lam (by simp),
    TauCeti.transportCost_dirac_dirac (hc.min measurable_const) x y]

/-- **Sharp `2 * lam = 3` phase-transition dichotomy on `ℝ`**: between `δ_0` and `δ_3` under the
Euclidean distance cost, the zero sub-coupling `0` is optimal when `2 * lam ≤ 3`, whereas the
full transport coupling `δ_{(0, 3)}` is optimal when `3 ≤ 2 * lam`. -/
theorem isOptimalSubCoupling_dirac_zero_three_dichotomy (lam : ℝ≥0∞) :
    (2 * lam ≤ 3 →
      IsOptimalSubCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2) lam
        0 (Measure.dirac 0) (Measure.dirac 3)) ∧
    (3 ≤ 2 * lam →
      IsOptimalSubCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2) lam
        (Measure.dirac (0, 3)) (Measure.dirac 0) (Measure.dirac 3)) := by
  have hd3 : edist (0 : ℝ) 3 = 3 := by
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by norm_num)]
    norm_num
  have hval : unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2) lam
      (Measure.dirac 0) (Measure.dirac 3) = min 3 (2 * lam) := by
    rw [unbalancedTransportCost_dirac_dirac continuous_edist.measurable, hd3]
  refine ⟨fun hle ↦ ⟨isSubCoupling_zero _ _, ?_⟩, fun hge ↦ ?_⟩
  · rw [unbalancedPlanCost_zero_plan, hval, min_eq_right hle]
    simp [two_mul, mul_add]
  · have hcoup : TauCeti.IsCoupling (Measure.dirac ((0 : ℝ), (3 : ℝ)))
        (Measure.dirac 0) (Measure.dirac 3) :=
      ⟨by simp [Measure.fst, Measure.map_dirac' measurable_fst],
       by simp [Measure.snd, Measure.map_dirac' measurable_snd]⟩
    refine ⟨⟨hcoup.fst_eq.le, hcoup.snd_eq.le⟩, ?_⟩
    rw [unbalancedPlanCost_of_isCoupling hcoup, hval, min_eq_left hge,
      lintegral_dirac' _ continuous_edist.measurable, hd3]

/-- **Unequal-mass point-mass benchmark on `ℝ`**: between `μ = δ_0` and `ν = 2 • δ_3` under the
Euclidean distance cost, `unbalancedTransportCost` equals `min (3 + lam) (3 * lam)`. -/
theorem unbalancedTransportCost_dirac_zero_two_smul_dirac_three (lam : ℝ≥0∞) :
    unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2) lam
      (Measure.dirac 0) ((2 : ℝ≥0∞) • Measure.dirac 3) = min (3 + lam) (3 * lam) := by
  set c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ edist z.1 z.2
  set μ : Measure ℝ := Measure.dirac 0
  set ν : Measure ℝ := (2 : ℝ≥0∞) • Measure.dirac 3
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hd3 : edist (0 : ℝ) 3 = 3 := by
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by norm_num)]
    norm_num
  have hμu : μ univ = 1 := by simp [μ]
  have hνu : ν univ = 2 := by simp [ν]
  refine le_antisymm ?_ (le_unbalancedTransportCost fun σ hσ ↦ ?_)
  · refine le_min ?_ ?_
    · have hcoup : IsSubCoupling (Measure.dirac ((0 : ℝ), (3 : ℝ))) μ ν := by
        refine ⟨?_, ?_⟩
        · simp [μ, Measure.fst, Measure.map_dirac' measurable_fst]
        · rw [show (Measure.dirac ((0 : ℝ), (3 : ℝ))).snd = Measure.dirac 3 by
            simp [Measure.snd, Measure.map_dirac' measurable_snd]]
          intro s
          simp only [ν, smul_apply, smul_eq_mul]
          calc (Measure.dirac (3 : ℝ)) s = 1 * (Measure.dirac (3 : ℝ)) s := (one_mul _).symm
            _ ≤ 2 * (Measure.dirac (3 : ℝ)) s := by gcongr; norm_num
      refine (unbalancedTransportCost_le_unbalancedPlanCost hcoup).trans_eq ?_
      rw [unbalancedPlanCost_def, lintegral_dirac' _ continuous_edist.measurable,
        hμu, hνu, show Measure.dirac ((0 : ℝ), (3 : ℝ)) univ = 1 by simp]
      simp [hd3, show (2 : ℝ≥0∞) - 1 = 1 from
        ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)]
    · refine (unbalancedTransportCost_le_unbalancedPlanCost (isSubCoupling_zero μ ν)).trans_eq ?_
      rw [unbalancedPlanCost_zero_plan, hμu, hνu, show (1 : ℝ≥0∞) + 2 = 3 by norm_num, mul_comm]
  · have h1 : σ {z : ℝ × ℝ | z.1 ≠ 0} = 0 := by
      refine nonpos_iff_eq_zero.1 ?_
      have hle := hσ.fst_le {(0 : ℝ)}ᶜ
      rwa [Measure.fst_apply (ρ := σ) (MeasurableSet.singleton (0 : ℝ)).compl,
        show μ {(0 : ℝ)}ᶜ = 0 by simp [μ]] at hle
    have h2 : σ {z : ℝ × ℝ | z.2 ≠ 3} = 0 := by
      refine nonpos_iff_eq_zero.1 ?_
      have hle := hσ.snd_le {(3 : ℝ)}ᶜ
      rwa [Measure.snd_apply (ρ := σ) (MeasurableSet.singleton (3 : ℝ)).compl,
        show ν {(3 : ℝ)}ᶜ = 0 by simp [ν]] at hle
    have hae : c =ᵐ[σ] fun _ ↦ 3 := by
      filter_upwards [ae_iff.2 h1, ae_iff.2 h2] with z hz1 hz2
      simp [c, hz1, hz2, hd3]
    set m := σ univ
    have hm1 : m ≤ 1 := by
      rw [← hμu]; exact Measure.fst_univ.symm.trans_le (hσ.fst_le univ)
    have hm_top : m ≠ ∞ := (hm1.trans_lt ENNReal.one_lt_top).ne
    have hsub2 : 2 - m = 1 + (1 - m) :=
      ENNReal.sub_eq_of_eq_add hm_top <| by
        rw [add_assoc, tsub_add_cancel_of_le hm1]; norm_num
    rw [lintegral_congr_ae hae, lintegral_const, hμu, hνu, hsub2]
    rcases le_total (2 * lam) 3 with hle | hge
    · rw [min_eq_right (by
        calc 3 * lam = lam + 2 * lam := by ring
          _ ≤ lam + 3 := add_le_add le_rfl hle
          _ = 3 + lam := add_comm _ _)]
      calc 3 * lam = 2 * lam * m + lam * ((1 - m) + (1 + (1 - m))) := by
            have : (1 - m) + m = 1 := tsub_add_cancel_of_le hm1
            calc 3 * lam = lam + 2 * lam * ((1 - m) + m) := by rw [this]; ring
              _ = 2 * lam * m + lam * ((1 - m) + (1 + (1 - m))) := by ring
        _ ≤ 3 * m + lam * ((1 - m) + (1 + (1 - m))) := by gcongr
    · rw [min_eq_left (by
        calc 3 + lam = lam + 3 := add_comm _ _
          _ ≤ lam + 2 * lam := add_le_add le_rfl hge
          _ = 3 * lam := by ring)]
      calc 3 + lam = 3 * ((1 - m) + m) + lam := by rw [tsub_add_cancel_of_le hm1, mul_one]
        _ = 3 * m + 3 * (1 - m) + lam := by ring
        _ ≤ 3 * m + 2 * lam * (1 - m) + lam := by gcongr
        _ = 3 * m + lam * ((1 - m) + (1 + (1 - m))) := by ring

end Benchmarks

end MeasureTheory

end
