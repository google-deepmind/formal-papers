/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.StationaryHJ
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Discontinuous Hamilton–Jacobi Viscosity Solutions and Bellman DPP Bridges

Junk-free semicontinuous envelopes via extended-real (`EReal`) filter limits, discontinuous
stationary and backward-time Hamilton–Jacobi viscosity solutions in the sense of
Bardi–Capuzzo-Dolcetta and Crandall–Lions, general optimal-control Bellman Hamiltonians with
dynamic-programming sub-optimality and super-optimality bridges, and a genuinely discontinuous
step solution witness on `EuclideanSpace ℝ (Fin 1)`:

1. **Semicontinuous envelopes** (`IsLocallyBoundedOn`, `uscEnvelopeERealOn`, `lscEnvelopeERealOn`,
   `uscEnvelopeOn`, `lscEnvelopeOn`) with negation duality, local filter congruence,
   open-restriction invariance, pointwise sandwich bounds, semicontinuity, and consistency at
   points of continuity.
2. **Discontinuous viscosity solutions** (`IsDiscontinuousStationaryHJSolutionOn`,
   `IsDiscontinuousBackwardHJSolutionOnSet`, `IsDiscontinuousBackwardHJSolutionOn`), collapsing to
   ordinary viscosity solutions under `ContinuousOn` and satisfying open-subdomain monotonicity and
   open-union gluing.
3. **Optimal-control Bellman Hamiltonian and dynamic-programming bridges** (`bellmanHamiltonian`,
   `neg_bellmanHamiltonian`, `isBackwardHJSubsolutionOnSet_of_suboptimality`,
   `isStationaryHJSubsolutionOn_of_suboptimality`,
   `isBackwardHJSupersolutionOnSet_of_superoptimality`,
   `isStationaryHJSupersolutionOn_of_superoptimality`).
4. **Genuinely discontinuous step witness** on `EuclideanSpace ℝ (Fin 1)` (`stepWitnessFin1`,
   `not_continuous_stepWitness_fin1`, `isDiscontinuousBackwardHJSolutionOn_step_fin1`).

## Main declarations

* `Viscosity.IsLocallyBoundedOn`, `Viscosity.uscEnvelopeERealOn`,
  `Viscosity.lscEnvelopeERealOn`, `Viscosity.uscEnvelopeOn`, `Viscosity.lscEnvelopeOn`.
* `Viscosity.IsDiscontinuousStationaryHJSolutionOn`,
  `Viscosity.IsDiscontinuousBackwardHJSolutionOnSet`,
  `Viscosity.IsDiscontinuousBackwardHJSolutionOn`,
  `Viscosity.isDiscontinuousStationaryHJSolutionOn_iff_of_continuousOn`,
  `Viscosity.isDiscontinuousBackwardHJSolutionOnSet_iff_of_continuousOn`,
  `Viscosity.IsDiscontinuousStationaryHJSolutionOn.union`,
  `Viscosity.IsDiscontinuousBackwardHJSolutionOnSet.union`.
* `Viscosity.bellmanHamiltonian`, `Viscosity.neg_bellmanHamiltonian`,
  `Viscosity.isBackwardHJSubsolutionOnSet_of_suboptimality`,
  `Viscosity.isStationaryHJSubsolutionOn_of_suboptimality`,
  `Viscosity.isBackwardHJSupersolutionOnSet_of_superoptimality`,
  `Viscosity.isStationaryHJSupersolutionOn_of_superoptimality`.
* `Viscosity.stepWitnessFin1`, `Viscosity.not_continuous_stepWitness_fin1`,
  `Viscosity.isDiscontinuousBackwardHJSolutionOn_step_fin1`.

## References

* Mallory E. Gaspard, Alexander Vladimirsky, *Optimal Driving Under Traffic Signal Uncertainty*,
  arXiv:2201.04521 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

namespace Viscosity

open TauCeti.PDE

/-! ### Section 1: Junk-Free Semicontinuous Envelopes -/

section SemicontinuousEnvelopes

variable {X : Type*} [TopologicalSpace X]

/-- `u : X → ℝ` is **locally bounded on `S`** if every `x ∈ S` admits a relative neighborhood
`U ∈ 𝓝[S] x` on which `u` is bounded both below and above. -/
def IsLocallyBoundedOn (S : Set X) (u : X → ℝ) : Prop :=
  ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, BddBelow (u '' U) ∧ BddAbove (u '' U)

/-- Extended-real upper semicontinuous envelope
$\widehat{u}^*_S(x) = \limsup_{y \to x, y \in S} u(y)$ in `EReal`. -/
def uscEnvelopeERealOn (S : Set X) (u : X → ℝ) (x : X) : EReal :=
  Filter.limsup (fun y ↦ (u y : EReal)) (𝓝[S] x)

/-- Extended-real lower semicontinuous envelope
$\widehat{u}_{*,S}(x) = \liminf_{y \to x, y \in S} u(y)$ in `EReal`. -/
def lscEnvelopeERealOn (S : Set X) (u : X → ℝ) (x : X) : EReal :=
  Filter.liminf (fun y ↦ (u y : EReal)) (𝓝[S] x)

/-- Real-valued upper semicontinuous envelope $u^*_S(x)$ of `u` relative to `S`, obtained by
projecting `uscEnvelopeERealOn S u x` to `ℝ`. -/
def uscEnvelopeOn (S : Set X) (u : X → ℝ) (x : X) : ℝ :=
  (uscEnvelopeERealOn S u x).toReal

/-- Real-valued lower semicontinuous envelope $u_{*,S}(x)$ of `u` relative to `S`, obtained by
projecting `lscEnvelopeERealOn S u x` to `ℝ`. -/
def lscEnvelopeOn (S : Set X) (u : X → ℝ) (x : X) : ℝ :=
  (lscEnvelopeERealOn S u x).toReal

/-- Definitional unfolding of `IsLocallyBoundedOn`. -/
theorem isLocallyBoundedOn_def (S : Set X) (u : X → ℝ) :
    IsLocallyBoundedOn S u =
      (∀ x ∈ S, ∃ U ∈ 𝓝[S] x, BddBelow (u '' U) ∧ BddAbove (u '' U)) := by
  rw [IsLocallyBoundedOn]

theorem isLocallyBoundedOn_iff {S : Set X} {u : X → ℝ} :
    IsLocallyBoundedOn S u ↔ ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, BddBelow (u '' U) ∧ BddAbove (u '' U) := by
  rw [isLocallyBoundedOn_def]

/-- Definitional unfolding of `uscEnvelopeERealOn`. -/
theorem uscEnvelopeERealOn_def (S : Set X) (u : X → ℝ) (x : X) :
    uscEnvelopeERealOn S u x = Filter.limsup (fun y ↦ (u y : EReal)) (𝓝[S] x) := by
  rw [uscEnvelopeERealOn]

/-- Definitional unfolding of `lscEnvelopeERealOn`. -/
theorem lscEnvelopeERealOn_def (S : Set X) (u : X → ℝ) (x : X) :
    lscEnvelopeERealOn S u x = Filter.liminf (fun y ↦ (u y : EReal)) (𝓝[S] x) := by
  rw [lscEnvelopeERealOn]

/-- Definitional unfolding of `uscEnvelopeOn`. -/
theorem uscEnvelopeOn_def (S : Set X) (u : X → ℝ) (x : X) :
    uscEnvelopeOn S u x = (uscEnvelopeERealOn S u x).toReal := by
  rw [uscEnvelopeOn]

/-- Definitional unfolding of `lscEnvelopeOn`. -/
theorem lscEnvelopeOn_def (S : Set X) (u : X → ℝ) (x : X) :
    lscEnvelopeOn S u x = (lscEnvelopeERealOn S u x).toReal := by
  rw [lscEnvelopeOn]

/-- Negation preserves `IsLocallyBoundedOn`. -/
theorem IsLocallyBoundedOn.neg {S : Set X} {u : X → ℝ} (h : IsLocallyBoundedOn S u) :
    IsLocallyBoundedOn S (fun y ↦ -u y) := by
  rw [isLocallyBoundedOn_iff] at h ⊢
  intro x hx
  obtain ⟨U, hU, ⟨m, hm⟩, ⟨M, hM⟩⟩ := h x hx
  refine ⟨U, hU, ⟨-M, ?_⟩, ⟨-m, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (hM ⟨y, hy, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (hm ⟨y, hy, rfl⟩)

/-- Exact negation duality for extended-real semicontinuous envelopes. -/
theorem lscEnvelopeERealOn_eq_neg_uscEnvelopeERealOn (S : Set X) (u : X → ℝ) (x : X) :
    lscEnvelopeERealOn S u x = -uscEnvelopeERealOn S (fun y ↦ -u y) x := by
  rw [lscEnvelopeERealOn_def, uscEnvelopeERealOn_def]
  have hfn : (fun y ↦ (u y : EReal)) = -fun y ↦ ((-u y : ℝ) : EReal) := by
    ext y
    simp
  rw [hfn, EReal.liminf_neg]

/-- Exact negation duality between `lscEnvelopeOn` and `uscEnvelopeOn`. -/
theorem lscEnvelopeOn_eq_neg_uscEnvelopeOn (S : Set X) (u : X → ℝ) (x : X) :
    lscEnvelopeOn S u x = -uscEnvelopeOn S (fun y ↦ -u y) x := by
  rw [lscEnvelopeOn_def, uscEnvelopeOn_def, lscEnvelopeERealOn_eq_neg_uscEnvelopeERealOn,
    EReal.toReal_neg_eq]

/-- Exact negation duality expressing `uscEnvelopeOn` via `lscEnvelopeOn`. -/
theorem uscEnvelopeOn_eq_neg_lscEnvelopeOn (S : Set X) (u : X → ℝ) (x : X) :
    uscEnvelopeOn S u x = -lscEnvelopeOn S (fun y ↦ -u y) x := by
  rw [lscEnvelopeOn_eq_neg_uscEnvelopeOn]
  simp only [neg_neg]

/-- Local filter congruence for `uscEnvelopeOn`. -/
theorem uscEnvelopeOn_congr {S : Set X} {u₁ u₂ : X → ℝ} {x : X}
    (h : u₁ =ᶠ[𝓝[S] x] u₂) :
    uscEnvelopeOn S u₁ x = uscEnvelopeOn S u₂ x := by
  rw [uscEnvelopeOn_def, uscEnvelopeOn_def, uscEnvelopeERealOn_def, uscEnvelopeERealOn_def]
  exact congrArg EReal.toReal (Filter.limsup_congr (h.mono fun _ hy ↦ by rw [hy]))

/-- Local filter congruence for `lscEnvelopeOn`. -/
theorem lscEnvelopeOn_congr {S : Set X} {u₁ u₂ : X → ℝ} {x : X}
    (h : u₁ =ᶠ[𝓝[S] x] u₂) :
    lscEnvelopeOn S u₁ x = lscEnvelopeOn S u₂ x := by
  rw [lscEnvelopeOn_eq_neg_uscEnvelopeOn, lscEnvelopeOn_eq_neg_uscEnvelopeOn,
    uscEnvelopeOn_congr (h.mono fun _ hy ↦ by rw [hy])]

/-- Open-restriction invariance for `uscEnvelopeOn`: intersecting `S` with an open set containing
`x` leaves `uscEnvelopeOn` unchanged at `x`. -/
theorem uscEnvelopeOn_inter_open {S U : Set X} (u : X → ℝ) {x : X}
    (hU : IsOpen U) (hx : x ∈ U) :
    uscEnvelopeOn (S ∩ U) u x = uscEnvelopeOn S u x := by
  have hnhds : 𝓝[S ∩ U] x = 𝓝[S] x := nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hx))
  rw [uscEnvelopeOn_def, uscEnvelopeOn_def, uscEnvelopeERealOn_def, uscEnvelopeERealOn_def, hnhds]

/-- Open-restriction invariance for `lscEnvelopeOn`. -/
theorem lscEnvelopeOn_inter_open {S U : Set X} (u : X → ℝ) {x : X}
    (hU : IsOpen U) (hx : x ∈ U) :
    lscEnvelopeOn (S ∩ U) u x = lscEnvelopeOn S u x := by
  rw [lscEnvelopeOn_eq_neg_uscEnvelopeOn, lscEnvelopeOn_eq_neg_uscEnvelopeOn,
    uscEnvelopeOn_inter_open (fun y ↦ -u y) hU hx]

private lemma coe_uscEnvelopeOn_and_bounds {S : Set X} {u : X → ℝ} {x : X}
    (hb : IsLocallyBoundedOn S u) (hx : x ∈ S) :
    ((uscEnvelopeOn S u x : ℝ) : EReal) = uscEnvelopeERealOn S u x ∧
      (u x : EReal) ≤ uscEnvelopeERealOn S u x := by
  obtain ⟨U, hU, _, ⟨M, hM⟩⟩ := isLocallyBoundedOn_iff.mp hb x hx
  have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  have hle_M : uscEnvelopeERealOn S u x ≤ (M : EReal) := by
    rw [uscEnvelopeERealOn_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.mem_of_superset hU fun y hy ↦ EReal.coe_le_coe_iff.mpr (hM ⟨y, hy, rfl⟩))
  have hpure : pure x ≤ 𝓝[S] x := le_inf (pure_le_nhds x) (le_principal_iff.mpr hx)
  have hux_le : (u x : EReal) ≤ uscEnvelopeERealOn S u x := by
    rw [uscEnvelopeERealOn_def]
    calc (u x : EReal) = Filter.limsup (fun y ↦ (u y : EReal)) (pure x) := by simp
      _ ≤ Filter.limsup (fun y ↦ (u y : EReal)) (𝓝[S] x) :=
          Filter.limsup_le_limsup_of_le hpure (by isBoundedDefault) (by isBoundedDefault)
  have hne_top : uscEnvelopeERealOn S u x ≠ ⊤ :=
    (lt_of_le_of_lt hle_M (EReal.coe_lt_top M)).ne
  have hne_bot : uscEnvelopeERealOn S u x ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe (u x)) hux_le).ne'
  rw [uscEnvelopeOn_def]
  exact ⟨EReal.coe_toReal hne_top hne_bot, hux_le⟩

/-- Under `IsLocallyBoundedOn S u`, `u x ≤ uscEnvelopeOn S u x` for every `x ∈ S`. -/
theorem le_uscEnvelopeOn_self {S : Set X} {u : X → ℝ} {x : X}
    (hb : IsLocallyBoundedOn S u) (hx : x ∈ S) :
    u x ≤ uscEnvelopeOn S u x := by
  obtain ⟨hcoe, hle⟩ := coe_uscEnvelopeOn_and_bounds hb hx
  exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hle)

/-- Under `IsLocallyBoundedOn S u`, `lscEnvelopeOn S u x ≤ u x` for every `x ∈ S`. -/
theorem lscEnvelopeOn_le_self {S : Set X} {u : X → ℝ} {x : X}
    (hb : IsLocallyBoundedOn S u) (hx : x ∈ S) :
    lscEnvelopeOn S u x ≤ u x := by
  rw [lscEnvelopeOn_eq_neg_uscEnvelopeOn]
  have h := le_uscEnvelopeOn_self hb.neg hx
  linarith

/-- Under `IsLocallyBoundedOn S u`, `uscEnvelopeOn S u` is upper semicontinuous on `S`. -/
theorem upperSemicontinuousOn_uscEnvelopeOn {S : Set X} {u : X → ℝ}
    (hb : IsLocallyBoundedOn S u) :
    UpperSemicontinuousOn (uscEnvelopeOn S u) S := by
  intro x hx c hc
  obtain ⟨c', hxc', hc'c⟩ := exists_between hc
  obtain ⟨hcoe_x, _⟩ := coe_uscEnvelopeOn_and_bounds hb hx
  have hlt_ereal : Filter.limsup (fun z ↦ (u z : EReal)) (𝓝[S] x) < (c' : EReal) := by
    rw [← uscEnvelopeERealOn_def, ← hcoe_x]
    exact EReal.coe_lt_coe_iff.mpr hxc'
  have hev : ∀ᶠ z in 𝓝[S] x, (u z : EReal) < (c' : EReal) :=
    eventually_lt_of_limsup_lt hlt_ereal ⟨⊤, .of_forall fun _ ↦ le_top⟩
  obtain ⟨W, hW_open, hxW, hW_sub⟩ := mem_nhdsWithin.mp hev
  filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hxW), self_mem_nhdsWithin] with y hyW hyS
  obtain ⟨hcoe_y, _⟩ := coe_uscEnvelopeOn_and_bounds hb hyS
  have hy_nhds : W ∩ S ∈ 𝓝[S] y :=
    Filter.inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hyW)) self_mem_nhdsWithin
  have hle_y : uscEnvelopeERealOn S u y ≤ (c' : EReal) := by
    rw [uscEnvelopeERealOn_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hy_nhds] with z hz
    exact (hW_sub hz).le
  have hreal_le : uscEnvelopeOn S u y ≤ c' :=
    EReal.coe_le_coe_iff.mp (hcoe_y.symm ▸ hle_y)
  exact lt_of_le_of_lt hreal_le hc'c

/-- Under `IsLocallyBoundedOn S u`, `lscEnvelopeOn S u` is lower semicontinuous on `S`. -/
theorem lowerSemicontinuousOn_lscEnvelopeOn {S : Set X} {u : X → ℝ}
    (hb : IsLocallyBoundedOn S u) :
    LowerSemicontinuousOn (lscEnvelopeOn S u) S := by
  have hfn : lscEnvelopeOn S u = fun x ↦ -uscEnvelopeOn S (fun y ↦ -u y) x :=
    funext (lscEnvelopeOn_eq_neg_uscEnvelopeOn S u)
  rw [hfn]
  exact (upperSemicontinuousOn_uscEnvelopeOn hb.neg).neg

/-- At any point `x ∈ S` where `u` is continuous within `S`, `uscEnvelopeOn S u x = u x`. -/
theorem uscEnvelopeOn_eq_self_of_continuousWithinAt {S : Set X} {u : X → ℝ} {x : X}
    (hu : ContinuousWithinAt u S x) (hx : x ∈ S) :
    uscEnvelopeOn S u x = u x := by
  have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  have htend : Tendsto (fun y ↦ (u y : EReal)) (𝓝[S] x) (𝓝 (u x : EReal)) :=
    EReal.tendsto_coe.mpr hu.tendsto
  rw [uscEnvelopeOn_def, uscEnvelopeERealOn_def, htend.limsup_eq, EReal.toReal_coe]

/-- At any point `x ∈ S` where `u` is continuous within `S`, `lscEnvelopeOn S u x = u x`. -/
theorem lscEnvelopeOn_eq_self_of_continuousWithinAt {S : Set X} {u : X → ℝ} {x : X}
    (hu : ContinuousWithinAt u S x) (hx : x ∈ S) :
    lscEnvelopeOn S u x = u x := by
  rw [lscEnvelopeOn_eq_neg_uscEnvelopeOn]
  have h := uscEnvelopeOn_eq_self_of_continuousWithinAt hu.neg hx
  change uscEnvelopeOn S (fun y ↦ -u y) x = -u x at h
  linarith

/-- Every function continuous on `S` is locally bounded on `S`. -/
theorem isLocallyBoundedOn_of_continuousOn {S : Set X} {u : X → ℝ} (hu : ContinuousOn u S) :
    IsLocallyBoundedOn S u := by
  rw [isLocallyBoundedOn_iff]
  intro x hx
  have hmem : u ⁻¹' Ioo (u x - 1) (u x + 1) ∈ 𝓝[S] x :=
    (hu x hx).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  refine ⟨u ⁻¹' Ioo (u x - 1) (u x + 1), hmem, ⟨u x - 1, ?_⟩, ⟨u x + 1, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.1.le
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2.le

/-- If `u` is continuous on `S`, both semicontinuous envelopes coincide with `u` at every point of
`S`. -/
theorem uscEnvelopeOn_and_lscEnvelopeOn_eq_of_continuousOn {S : Set X} {u : X → ℝ}
    (hu : ContinuousOn u S) :
    ∀ x ∈ S, uscEnvelopeOn S u x = u x ∧ lscEnvelopeOn S u x = u x :=
  fun x hx ↦ ⟨uscEnvelopeOn_eq_self_of_continuousWithinAt (hu x hx) hx,
    lscEnvelopeOn_eq_self_of_continuousWithinAt (hu x hx) hx⟩

end SemicontinuousEnvelopes

/-! ### Section 2: Discontinuous Hamilton–Jacobi Viscosity Solutions -/

section DiscontinuousHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `q : E → ℝ` is a **discontinuous stationary Hamilton–Jacobi viscosity solution** of
$F(x, \nabla q(x)) = 0$ on `Ω` (Bardi–Capuzzo-Dolcetta Ch. V) if `q` is locally bounded on `Ω`,
`uscEnvelopeOn Ω q` is a stationary subsolution on `Ω`, and `lscEnvelopeOn Ω q` is a stationary
supersolution on `Ω`. -/
def IsDiscontinuousStationaryHJSolutionOn (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) : Prop :=
  IsLocallyBoundedOn Ω q ∧
    IsStationaryHJSubsolutionOn F Ω (uscEnvelopeOn Ω q) ∧
    IsStationaryHJSupersolutionOn F Ω (lscEnvelopeOn Ω q)

/-- `u : ℝ → E → ℝ` is a **discontinuous backward-time Hamilton–Jacobi viscosity solution** of
$-\partial_t u + F(x, \nabla_x u) = 0$ on `Q ⊆ ℝ × E` if `Function.uncurry u` is locally bounded on
`Q`, its upper semicontinuous envelope is a backward-time subsolution on `Q`, and its lower
semicontinuous envelope is a backward-time supersolution on `Q`. -/
def IsDiscontinuousBackwardHJSolutionOnSet (F : E → E → ℝ) (Q : Set (ℝ × E))
    (u : ℝ → E → ℝ) : Prop :=
  IsLocallyBoundedOn Q (Function.uncurry u) ∧
    IsBackwardHJSubsolutionOnSet F Q (fun t x ↦ uscEnvelopeOn Q (Function.uncurry u) (t, x)) ∧
    IsBackwardHJSupersolutionOnSet F Q (fun t x ↦ lscEnvelopeOn Q (Function.uncurry u) (t, x))

/-- Cylindrical **discontinuous backward-time Hamilton–Jacobi viscosity solution** on `I ×ˢ Ω`. -/
def IsDiscontinuousBackwardHJSolutionOn (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  IsDiscontinuousBackwardHJSolutionOnSet F (I ×ˢ Ω) u

/-- Definitional unfolding of `IsDiscontinuousStationaryHJSolutionOn`. -/
theorem isDiscontinuousStationaryHJSolutionOn_def (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) :
    IsDiscontinuousStationaryHJSolutionOn F Ω q =
      (IsLocallyBoundedOn Ω q ∧
        IsStationaryHJSubsolutionOn F Ω (uscEnvelopeOn Ω q) ∧
        IsStationaryHJSupersolutionOn F Ω (lscEnvelopeOn Ω q)) := by
  rw [IsDiscontinuousStationaryHJSolutionOn]

/-- Definitional unfolding of `IsDiscontinuousBackwardHJSolutionOnSet`. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_def (F : E → E → ℝ) (Q : Set (ℝ × E))
    (u : ℝ → E → ℝ) :
    IsDiscontinuousBackwardHJSolutionOnSet F Q u =
      (IsLocallyBoundedOn Q (Function.uncurry u) ∧
        IsBackwardHJSubsolutionOnSet F Q
          (fun t x ↦ uscEnvelopeOn Q (Function.uncurry u) (t, x)) ∧
        IsBackwardHJSupersolutionOnSet F Q
          (fun t x ↦ lscEnvelopeOn Q (Function.uncurry u) (t, x))) := by
  rw [IsDiscontinuousBackwardHJSolutionOnSet]

/-- Definitional unfolding of `IsDiscontinuousBackwardHJSolutionOn`. -/
theorem isDiscontinuousBackwardHJSolutionOn_def (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsDiscontinuousBackwardHJSolutionOn F I Ω u =
      IsDiscontinuousBackwardHJSolutionOnSet F (I ×ˢ Ω) u := by
  rw [IsDiscontinuousBackwardHJSolutionOn]

theorem isDiscontinuousStationaryHJSolutionOn_iff {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsDiscontinuousStationaryHJSolutionOn F Ω q ↔
      IsLocallyBoundedOn Ω q ∧
        IsStationaryHJSubsolutionOn F Ω (uscEnvelopeOn Ω q) ∧
        IsStationaryHJSupersolutionOn F Ω (lscEnvelopeOn Ω q) := by
  rw [isDiscontinuousStationaryHJSolutionOn_def]

theorem isDiscontinuousBackwardHJSolutionOnSet_iff {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} :
    IsDiscontinuousBackwardHJSolutionOnSet F Q u ↔
      IsLocallyBoundedOn Q (Function.uncurry u) ∧
        IsBackwardHJSubsolutionOnSet F Q
          (fun t x ↦ uscEnvelopeOn Q (Function.uncurry u) (t, x)) ∧
        IsBackwardHJSupersolutionOnSet F Q
          (fun t x ↦ lscEnvelopeOn Q (Function.uncurry u) (t, x)) := by
  rw [isDiscontinuousBackwardHJSolutionOnSet_def]

@[simp, grind =]
theorem isDiscontinuousBackwardHJSolutionOn_iff_onSet {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsDiscontinuousBackwardHJSolutionOn F I Ω u ↔
      IsDiscontinuousBackwardHJSolutionOnSet F (I ×ˢ Ω) u := by
  rw [isDiscontinuousBackwardHJSolutionOn_def]

/-- For `ContinuousOn q Ω`, discontinuous and continuous stationary viscosity solutions coincide. -/
theorem isDiscontinuousStationaryHJSolutionOn_iff_of_continuousOn {F : E → E → ℝ} {Ω : Set E}
    {q : E → ℝ} (hq : ContinuousOn q Ω) :
    IsDiscontinuousStationaryHJSolutionOn F Ω q ↔ IsStationaryHJSolutionOn F Ω q := by
  rw [isDiscontinuousStationaryHJSolutionOn_iff, isStationaryHJSolutionOn_iff]
  have henv := uscEnvelopeOn_and_lscEnvelopeOn_eq_of_continuousOn hq
  refine ⟨fun ⟨_, hsub, hsup⟩ ↦
    ⟨hsub.congr (fun _ _ _ ↦ rfl) fun x hx ↦ (henv x hx).1,
     hsup.congr (fun _ _ _ ↦ rfl) fun x hx ↦ (henv x hx).2⟩,
    fun ⟨hsub, hsup⟩ ↦ ⟨isLocallyBoundedOn_of_continuousOn hq,
      hsub.congr (fun _ _ _ ↦ rfl) fun x hx ↦ (henv x hx).1.symm,
      hsup.congr (fun _ _ _ ↦ rfl) fun x hx ↦ (henv x hx).2.symm⟩⟩

/-- For `ContinuousOn (Function.uncurry u) Q`, discontinuous and continuous backward-time viscosity
solutions coincide. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_iff_of_continuousOn {F : E → E → ℝ}
    {Q : Set (ℝ × E)} {u : ℝ → E → ℝ} (hu : ContinuousOn (Function.uncurry u) Q) :
    IsDiscontinuousBackwardHJSolutionOnSet F Q u ↔ IsBackwardHJSolutionOnSet F Q u := by
  rw [isDiscontinuousBackwardHJSolutionOnSet_iff, isBackwardHJSolutionOnSet_iff]
  have henv := uscEnvelopeOn_and_lscEnvelopeOn_eq_of_continuousOn hu
  refine ⟨fun ⟨_, hsub, hsup⟩ ↦
    ⟨hsub.congr (fun _ _ _ ↦ rfl) fun q hq ↦ (henv q hq).1,
     hsup.congr (fun _ _ _ ↦ rfl) fun q hq ↦ (henv q hq).2⟩,
    fun ⟨hsub, hsup⟩ ↦ ⟨isLocallyBoundedOn_of_continuousOn hu,
      hsub.congr (fun _ _ _ ↦ rfl) fun q hq ↦ (henv q hq).1.symm,
      hsup.congr (fun _ _ _ ↦ rfl) fun q hq ↦ (henv q hq).2.symm⟩⟩

/-- Cylindrical specialization of `isDiscontinuousBackwardHJSolutionOnSet_iff_of_continuousOn`. -/
theorem isDiscontinuousBackwardHJSolutionOn_iff_of_continuousOn {F : E → E → ℝ}
    {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} (hu : ContinuousOn (Function.uncurry u) (I ×ˢ Ω)) :
    IsDiscontinuousBackwardHJSolutionOn F I Ω u ↔ IsBackwardHJSolutionOn F I Ω u := by
  rw [isDiscontinuousBackwardHJSolutionOn_iff_onSet, isBackwardHJSolutionOn_iff_onSet,
    isDiscontinuousBackwardHJSolutionOnSet_iff_of_continuousOn hu]

private lemma isLocallyBoundedOn_mono_open {X : Type*} [TopologicalSpace X] {S S' : Set X}
    {u : X → ℝ} (hb : IsLocallyBoundedOn S u) (hS' : IsOpen S') (hsub : S' ⊆ S) :
    IsLocallyBoundedOn S' u := by
  rw [isLocallyBoundedOn_iff] at hb ⊢
  intro x hx
  obtain ⟨U, hU, hbdd⟩ := hb x (hsub hx)
  have hnhds : 𝓝[S'] x = 𝓝[S] x := by
    rw [← inter_eq_self_of_subset_right hsub, inter_comm]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hS'.mem_nhds hx))
  exact ⟨U, hnhds ▸ hU, hbdd⟩

/-- Open-subdomain monotonicity for `IsDiscontinuousStationaryHJSolutionOn`. -/
theorem IsDiscontinuousStationaryHJSolutionOn.mono {F : E → E → ℝ} {Ω Ω' : Set E} {q : E → ℝ}
    (h : IsDiscontinuousStationaryHJSolutionOn F Ω q) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsDiscontinuousStationaryHJSolutionOn F Ω' q := by
  rw [isDiscontinuousStationaryHJSolutionOn_iff] at h ⊢
  rcases h with ⟨hb, hsub_sol, hsup_sol⟩
  have hinter : Ω ∩ Ω' = Ω' := inter_eq_self_of_subset_right hsub
  refine ⟨isLocallyBoundedOn_mono_open hb hΩ' hsub,
    (hsub_sol.mono hΩ' hsub).congr (fun _ _ _ ↦ rfl) fun x hx ↦ ?_,
    (hsup_sol.mono hΩ' hsub).congr (fun _ _ _ ↦ rfl) fun x hx ↦ ?_⟩
  · rw [← hinter]
    exact (uscEnvelopeOn_inter_open q hΩ' (hinter ▸ hx)).symm
  · rw [← hinter]
    exact (lscEnvelopeOn_inter_open q hΩ' (hinter ▸ hx)).symm

/-- Open-subdomain monotonicity for `IsDiscontinuousBackwardHJSolutionOnSet`. -/
theorem IsDiscontinuousBackwardHJSolutionOnSet.mono {F : E → E → ℝ} {Q Q' : Set (ℝ × E)}
    {u : ℝ → E → ℝ} (h : IsDiscontinuousBackwardHJSolutionOnSet F Q u) (hQ' : IsOpen Q')
    (hsub : Q' ⊆ Q) :
    IsDiscontinuousBackwardHJSolutionOnSet F Q' u := by
  rw [isDiscontinuousBackwardHJSolutionOnSet_iff] at h ⊢
  rcases h with ⟨hb, hsub_sol, hsup_sol⟩
  have hinter : Q ∩ Q' = Q' := inter_eq_self_of_subset_right hsub
  refine ⟨isLocallyBoundedOn_mono_open hb hQ' hsub,
    (hsub_sol.mono hQ' hsub).congr (fun _ _ _ ↦ rfl) fun z hz ↦ ?_,
    (hsup_sol.mono hQ' hsub).congr (fun _ _ _ ↦ rfl) fun z hz ↦ ?_⟩
  · change uscEnvelopeOn Q (Function.uncurry u) z = uscEnvelopeOn Q' (Function.uncurry u) z
    rw [← hinter]
    exact (uscEnvelopeOn_inter_open (Function.uncurry u) hQ' (hinter ▸ hz)).symm
  · change lscEnvelopeOn Q (Function.uncurry u) z = lscEnvelopeOn Q' (Function.uncurry u) z
    rw [← hinter]
    exact (lscEnvelopeOn_inter_open (Function.uncurry u) hQ' (hinter ▸ hz)).symm

/-- Open-union gluing for `IsDiscontinuousStationaryHJSolutionOn`. -/
theorem IsDiscontinuousStationaryHJSolutionOn.union {F : E → E → ℝ} {Ω₁ Ω₂ : Set E} {q : E → ℝ}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (h₁ : IsDiscontinuousStationaryHJSolutionOn F Ω₁ q)
    (h₂ : IsDiscontinuousStationaryHJSolutionOn F Ω₂ q) :
    IsDiscontinuousStationaryHJSolutionOn F (Ω₁ ∪ Ω₂) q := by
  rw [isDiscontinuousStationaryHJSolutionOn_iff] at h₁ h₂ ⊢
  have hb_union : IsLocallyBoundedOn (Ω₁ ∪ Ω₂) q := by
    rw [isLocallyBoundedOn_iff]
    intro x hx
    rcases hx with hx₁ | hx₂
    · obtain ⟨U, hU, hbdd⟩ := isLocallyBoundedOn_iff.mp h₁.1 x hx₁
      have hnhds : 𝓝[Ω₁ ∪ Ω₂] x = 𝓝[Ω₁] x := by
        have hmem : Ω₁ ∈ 𝓝[Ω₁ ∪ Ω₂] x := nhdsWithin_le_nhds (hΩ₁.mem_nhds hx₁)
        have h1 := nhdsWithin_inter_of_mem' (s := Ω₁ ∪ Ω₂) (t := Ω₁) hmem
        rw [inter_eq_self_of_subset_right subset_union_left] at h1
        exact h1.symm
      exact ⟨U, hnhds ▸ hU, hbdd⟩
    · obtain ⟨U, hU, hbdd⟩ := isLocallyBoundedOn_iff.mp h₂.1 x hx₂
      have hnhds : 𝓝[Ω₁ ∪ Ω₂] x = 𝓝[Ω₂] x := by
        have hmem : Ω₂ ∈ 𝓝[Ω₁ ∪ Ω₂] x := nhdsWithin_le_nhds (hΩ₂.mem_nhds hx₂)
        have h1 := nhdsWithin_inter_of_mem' (s := Ω₁ ∪ Ω₂) (t := Ω₂) hmem
        rw [inter_eq_self_of_subset_right subset_union_right] at h1
        exact h1.symm
      exact ⟨U, hnhds ▸ hU, hbdd⟩
  have hi₁ : (Ω₁ ∪ Ω₂) ∩ Ω₁ = Ω₁ := inter_eq_self_of_subset_right subset_union_left
  have hi₂ : (Ω₁ ∪ Ω₂) ∩ Ω₂ = Ω₂ := inter_eq_self_of_subset_right subset_union_right
  refine ⟨hb_union, ?_, ?_⟩
  · refine (h₁.2.1.congr (fun _ _ _ ↦ rfl) fun x hx ↦ ?_).union
      (h₂.2.1.congr (fun _ _ _ ↦ rfl) fun x hx ↦ ?_)
    · simpa [hi₁] using uscEnvelopeOn_inter_open (S := Ω₁ ∪ Ω₂) q hΩ₁ hx
    · simpa [hi₂] using uscEnvelopeOn_inter_open (S := Ω₁ ∪ Ω₂) q hΩ₂ hx
  · refine (h₁.2.2.congr (fun _ _ _ ↦ rfl) fun x hx ↦ ?_).union
      (h₂.2.2.congr (fun _ _ _ ↦ rfl) fun x hx ↦ ?_)
    · simpa [hi₁] using lscEnvelopeOn_inter_open (S := Ω₁ ∪ Ω₂) q hΩ₁ hx
    · simpa [hi₂] using lscEnvelopeOn_inter_open (S := Ω₁ ∪ Ω₂) q hΩ₂ hx

/-- Open-union gluing for `IsDiscontinuousBackwardHJSolutionOnSet`. -/
theorem IsDiscontinuousBackwardHJSolutionOnSet.union {F : E → E → ℝ} {Q₁ Q₂ : Set (ℝ × E)}
    {u : ℝ → E → ℝ} (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂)
    (h₁ : IsDiscontinuousBackwardHJSolutionOnSet F Q₁ u)
    (h₂ : IsDiscontinuousBackwardHJSolutionOnSet F Q₂ u) :
    IsDiscontinuousBackwardHJSolutionOnSet F (Q₁ ∪ Q₂) u := by
  rw [isDiscontinuousBackwardHJSolutionOnSet_iff] at h₁ h₂ ⊢
  have hb_union : IsLocallyBoundedOn (Q₁ ∪ Q₂) (Function.uncurry u) := by
    rw [isLocallyBoundedOn_iff]
    intro z hz
    rcases hz with hz₁ | hz₂
    · obtain ⟨U, hU, hbdd⟩ := isLocallyBoundedOn_iff.mp h₁.1 z hz₁
      have hnhds : 𝓝[Q₁ ∪ Q₂] z = 𝓝[Q₁] z := by
        have hmem : Q₁ ∈ 𝓝[Q₁ ∪ Q₂] z := nhdsWithin_le_nhds (hQ₁.mem_nhds hz₁)
        have h1 := nhdsWithin_inter_of_mem' (s := Q₁ ∪ Q₂) (t := Q₁) hmem
        rw [inter_eq_self_of_subset_right subset_union_left] at h1
        exact h1.symm
      exact ⟨U, hnhds ▸ hU, hbdd⟩
    · obtain ⟨U, hU, hbdd⟩ := isLocallyBoundedOn_iff.mp h₂.1 z hz₂
      have hnhds : 𝓝[Q₁ ∪ Q₂] z = 𝓝[Q₂] z := by
        have hmem : Q₂ ∈ 𝓝[Q₁ ∪ Q₂] z := nhdsWithin_le_nhds (hQ₂.mem_nhds hz₂)
        have h1 := nhdsWithin_inter_of_mem' (s := Q₁ ∪ Q₂) (t := Q₂) hmem
        rw [inter_eq_self_of_subset_right subset_union_right] at h1
        exact h1.symm
      exact ⟨U, hnhds ▸ hU, hbdd⟩
  have hi₁ : (Q₁ ∪ Q₂) ∩ Q₁ = Q₁ := inter_eq_self_of_subset_right subset_union_left
  have hi₂ : (Q₁ ∪ Q₂) ∩ Q₂ = Q₂ := inter_eq_self_of_subset_right subset_union_right
  refine ⟨hb_union, ?_, ?_⟩
  · refine (h₁.2.1.congr (fun _ _ _ ↦ rfl) fun z hz ↦ ?_).union
      (h₂.2.1.congr (fun _ _ _ ↦ rfl) fun z hz ↦ ?_)
    · simpa [hi₁] using uscEnvelopeOn_inter_open (S := Q₁ ∪ Q₂) (Function.uncurry u) hQ₁ hz
    · simpa [hi₂] using uscEnvelopeOn_inter_open (S := Q₁ ∪ Q₂) (Function.uncurry u) hQ₂ hz
  · refine (h₁.2.2.congr (fun _ _ _ ↦ rfl) fun z hz ↦ ?_).union
      (h₂.2.2.congr (fun _ _ _ ↦ rfl) fun z hz ↦ ?_)
    · simpa [hi₁] using lscEnvelopeOn_inter_open (S := Q₁ ∪ Q₂) (Function.uncurry u) hQ₁ hz
    · simpa [hi₂] using lscEnvelopeOn_inter_open (S := Q₁ ∪ Q₂) (Function.uncurry u) hQ₂ hz

end DiscontinuousHJ

/-! ### Section 3: Optimal-Control Bellman Hamiltonian and Dynamic Programming Bridges -/

section BellmanBridges

/-- Optimal-control **Bellman Hamiltonian** in the proper Crandall–Lions /
Bardi–Capuzzo-Dolcetta sign convention:
$H_{\mathrm{B}}(x, p) = \sup_{a \in U} (-\langle p, f(x, a) \rangle - L(x, a))$. -/
def bellmanHamiltonian {E α : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set α) (f : E → α → E) (L : E → α → ℝ) (x p : E) : ℝ :=
  sSup ((fun a ↦ -⟪p, f x a⟫_ℝ - L x a) '' U)

/-- Definitional unfolding of `bellmanHamiltonian`. -/
theorem bellmanHamiltonian_def {E α : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set α) (f : E → α → E) (L : E → α → ℝ) (x p : E) :
    bellmanHamiltonian U f L x p = sSup ((fun a ↦ -⟪p, f x a⟫_ℝ - L x a) '' U) := by
  rw [bellmanHamiltonian]

/-- Exact duality between the proper Bellman supremum and the classical Bellman infimum:
$-H_{\mathrm{B}}(x, p) = \inf_{a \in U} (L(x, a) + \langle p, f(x, a) \rangle)$. -/
theorem neg_bellmanHamiltonian {E α : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set α) (f : E → α → E) (L : E → α → ℝ) (x p : E) :
    -bellmanHamiltonian U f L x p = sInf ((fun a ↦ L x a + ⟪p, f x a⟫_ℝ) '' U) := by
  rw [bellmanHamiltonian_def, ← Real.sInf_neg]
  congr 1
  ext r
  simp only [Set.mem_neg, mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, by linarith⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by ring⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma tendsto_div_intervalIntegral_right {g : ℝ → ℝ}
    (hg_cont : ContinuousWithinAt g (Ici 0) 0)
    (hg_int : ∀ᶠ τ in 𝓝[>] (0 : ℝ), IntervalIntegrable g volume 0 τ) :
    Tendsto (fun τ : ℝ ↦ (∫ r in (0 : ℝ)..τ, g r) / τ) (𝓝[>] 0) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hclose : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, |g r - g 0| < ε / 2 := by
    have hcw := Metric.continuousWithinAt_iff'.mp hg_cont (ε / 2) (half_pos hε)
    filter_upwards [hcw] with r hr
    simpa [Real.dist_eq] using hr
  obtain ⟨W, hW_open, h0W, hW_sub⟩ := mem_nhdsWithin.mp hclose
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  filter_upwards [Ioo_mem_nhdsGT hδ, hg_int] with τ hτ hτ_int
  have hτ_pos : 0 < τ := hτ.1
  have hbound_Icc : ∀ r ∈ Icc (0 : ℝ) τ, ‖g r - g 0‖ ≤ ε / 2 := fun r hr ↦ by
    have hrW : r ∈ W := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact lt_of_le_of_lt hr.2 hτ.2))
    rw [Real.norm_eq_abs]
    exact (hW_sub ⟨hrW, hr.1⟩).le
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ g 0) volume 0 τ :=
    intervalIntegrable_const
  have hdiff_eq : (∫ r in (0 : ℝ)..τ, g r) / τ - g 0 =
      (∫ r in (0 : ℝ)..τ, (g r - g 0)) / τ := by
    rw [intervalIntegral.integral_sub hτ_int hconst_int, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, sub_div, mul_div_cancel_left₀ (g 0) hτ_pos.ne']
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hτ_pos, ← Real.norm_eq_abs]
  have hint_le : ‖∫ r in (0 : ℝ)..τ, (g r - g 0)‖ ≤ (ε / 2) * |τ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
      hbound_Icc r (by rw [uIoc_of_le hτ_pos.le] at hr; exact ⟨hr.1.le, hr.2⟩)
  rw [sub_zero, abs_of_pos hτ_pos] at hint_le
  have hdiv_le : ‖∫ r in (0 : ℝ)..τ, (g r - g 0)‖ / τ ≤ ε / 2 :=
    (div_le_iff₀ hτ_pos).mpr hint_le
  linarith

private lemma fderiv_uncurry_apply_pair {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀)) (dt : ℝ) (dx : E) :
    fderiv ℝ (Function.uncurry φ) (t₀, x₀) (dt, dx) =
      dt * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, dx⟫_ℝ := by
  have hsplit : (dt, dx) = dt • ((1 : ℝ), (0 : E)) + ((0 : ℝ), dx) := by simp
  rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hd_t : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hφ.hasFDerivAt.comp_hasDerivAt t₀ hline).deriv
  have hd_x : ⟪gradient (φ t₀) x₀, dx⟫_ℝ = fderiv ℝ (Function.uncurry φ) (t₀, x₀) (0, dx) := by
    have hinr : HasFDerivAt (fun x : E ↦ (t₀, x)) (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hslice : HasFDerivAt (φ t₀)
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
      hφ.hasFDerivAt.comp x₀ hinr
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hslice.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hd_t, hd_x]

/-- **Dynamic-programming sub-optimality bridge (backward-time on general `Q ⊆ ℝ × E`)**: if for
every `(t₀, x₀) ∈ Q` and every control `a ∈ U` (`U.Nonempty`) there is an admissible trajectory
satisfying the infinitesimal dynamic-programming sub-optimality inequality along `(t₀ + τ, γ τ)`
for small `τ > 0`, then `u` is a backward-time viscosity subsolution for `bellmanHamiltonian U f L`
on `Q`. -/
theorem isBackwardHJSubsolutionOnSet_of_suboptimality {α : Type*} {U : Set α}
    (hUne : U.Nonempty) {f : E → α → E} {L : E → α → ℝ} {Q : Set (ℝ × E)} {u : ℝ → E → ℝ}
    (hdpp : ∀ t₀ x₀, (t₀, x₀) ∈ Q → ∀ a ∈ U, ∃ γ : ℝ → E,
      γ 0 = x₀ ∧ HasDerivWithinAt γ (f x₀ a) (Ici 0) 0 ∧
      ContinuousWithinAt (fun r ↦ L (γ r) a) (Ici 0) 0 ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), (t₀ + τ, γ τ) ∈ Q ∧
        IntervalIntegrable (fun r ↦ L (γ r) a) volume 0 τ ∧
        u t₀ x₀ ≤ (∫ r in (0 : ℝ)..τ, L (γ r) a) + u (t₀ + τ) (γ τ)) :
    IsBackwardHJSubsolutionOnSet (bellmanHamiltonian U f L) Q u := by
  rw [isBackwardHJSubsolutionOnSet_iff]
  intro t₀ x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  rcases ht with ⟨hq₀, heq, hle⟩
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  set b₀ : ℝ := deriv (fun t ↦ φ t x₀) t₀
  set p₀ : E := gradient (φ t₀) x₀
  have ha_bound : ∀ a ∈ U, -⟪p₀, f x₀ a⟫_ℝ - L x₀ a ≤ b₀ := by
    intro a ha
    obtain ⟨γ, hγ0, hγ_deriv, hL_cont, hev⟩ := hdpp t₀ x₀ hq₀ a ha
    have hcurve_deriv : HasDerivWithinAt (fun r : ℝ ↦ (t₀ + r, γ r)) (1, f x₀ a) (Ici 0) 0 :=
      ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_add t₀).prodMk hγ_deriv
    have hcurve_at0 : (t₀ + (0 : ℝ), γ 0) = (t₀, x₀) := by simp [hγ0]
    have hcomp_deriv : HasDerivWithinAt (fun r : ℝ ↦ φ (t₀ + r) (γ r))
        (b₀ + ⟪p₀, f x₀ a⟫_ℝ) (Ici 0) 0 := by
      have hc := (hcurve_at0 ▸ hφ_diff.hasFDerivAt).comp_hasDerivWithinAt 0 hcurve_deriv
      have heval : fderiv ℝ (Function.uncurry φ) (t₀ + 0, γ 0) (1, f x₀ a) =
          b₀ + ⟪p₀, f x₀ a⟫_ℝ := by
        rw [hcurve_at0, fderiv_uncurry_apply_pair hφ_diff 1 (f x₀ a), one_mul]
      exact heval ▸ hc
    have hφ_quo : Tendsto (fun τ : ℝ ↦ (φ (t₀ + τ) (γ τ) - φ t₀ x₀) / τ)
        (𝓝[>] 0) (𝓝 (b₀ + ⟪p₀, f x₀ a⟫_ℝ)) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp
        (hcomp_deriv.mono Ioi_subset_Ici_self))
      have hfilter : (𝓝[Ioi (0 : ℝ) \ {0}] 0) = 𝓝[>] 0 := by
        have hdiff : Ioi (0 : ℝ) \ {0} = Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
        rw [hdiff]
      rw [hfilter] at hsl
      refine hsl.congr fun τ ↦ ?_
      simp [slope_def_module, hγ0, div_eq_inv_mul]
    have hL_quo : Tendsto (fun τ : ℝ ↦ (∫ r in (0 : ℝ)..τ, L (γ r) a) / τ)
        (𝓝[>] 0) (𝓝 (L x₀ a)) := by
      simpa [hγ0] using tendsto_div_intervalIntegral_right hL_cont (hev.mono fun _ h ↦ h.2.1)
    have hcurve_tendsto : Tendsto (fun τ : ℝ ↦ (t₀ + τ, γ τ)) (𝓝[>] 0) (𝓝[Q] (t₀, x₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (hev.mono fun _ h ↦ h.1)
      have hc : ContinuousWithinAt (fun r : ℝ ↦ (t₀ + r, γ r)) (Ici 0) 0 :=
        hcurve_deriv.continuousWithinAt
      have hc_tend : Tendsto (fun r : ℝ ↦ (t₀ + r, γ r)) (𝓝[Ici 0] 0) (𝓝 (t₀ + 0, γ 0)) :=
        hc.tendsto
      rw [hcurve_at0] at hc_tend
      exact hc_tend.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hnonneg : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        0 ≤ (∫ r in (0 : ℝ)..τ, L (γ r) a) / τ + (φ (t₀ + τ) (γ τ) - φ t₀ x₀) / τ := by
      filter_upwards [self_mem_nhdsWithin, hev, hcurve_tendsto.eventually hle] with τ hτ_pos hτ_dpp
          hτ_le
      have hpos : 0 < τ := hτ_pos
      change u (t₀ + τ) (γ τ) ≤ φ (t₀ + τ) (γ τ) at hτ_le
      change u t₀ x₀ = φ t₀ x₀ at heq
      have hnum : 0 ≤ (∫ r in (0 : ℝ)..τ, L (γ r) a) + (φ (t₀ + τ) (γ τ) - φ t₀ x₀) := by
        linarith [hτ_dpp.2.2]
      rw [← add_div]
      exact div_nonneg hnum hpos.le
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hlim_nonneg : 0 ≤ L x₀ a + (b₀ + ⟪p₀, f x₀ a⟫_ℝ) :=
      ge_of_tendsto (hL_quo.add hφ_quo) hnonneg
    linarith
  have hsup_le : bellmanHamiltonian U f L x₀ p₀ ≤ b₀ := by
    rw [bellmanHamiltonian_def]
    refine csSup_le (hUne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ha_bound a ha
  linarith

/-- **Dynamic-programming sub-optimality bridge (stationary on `Ω ⊆ E`)**: specialization of
`isBackwardHJSubsolutionOnSet_of_suboptimality` to time-independent value functions. -/
theorem isStationaryHJSubsolutionOn_of_suboptimality {α : Type*} {U : Set α}
    (hUne : U.Nonempty) {f : E → α → E} {L : E → α → ℝ} {Ω : Set E} {q : E → ℝ}
    (hdpp : ∀ x₀ ∈ Ω, ∀ a ∈ U, ∃ γ : ℝ → E,
      γ 0 = x₀ ∧ HasDerivWithinAt γ (f x₀ a) (Ici 0) 0 ∧
      ContinuousWithinAt (fun r ↦ L (γ r) a) (Ici 0) 0 ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), γ τ ∈ Ω ∧
        IntervalIntegrable (fun r ↦ L (γ r) a) volume 0 τ ∧
        q x₀ ≤ (∫ r in (0 : ℝ)..τ, L (γ r) a) + q (γ τ)) :
    IsStationaryHJSubsolutionOn (bellmanHamiltonian U f L) Ω q := by
  have hback : IsBackwardHJSubsolutionOnSet (bellmanHamiltonian U f L) (Set.univ ×ˢ Ω)
      (fun _ x ↦ q x) :=
    isBackwardHJSubsolutionOnSet_of_suboptimality hUne fun t₀ x₀ hq₀ a ha ↦ by
      obtain ⟨γ, hγ0, hγ_deriv, hL_cont, hev⟩ := hdpp x₀ hq₀.2 a ha
      exact ⟨γ, hγ0, hγ_deriv, hL_cont, hev.mono fun τ hτ ↦ ⟨⟨trivial, hτ.1⟩, hτ.2.1, hτ.2.2⟩⟩
  rw [← isBackwardHJSubsolutionOn_iff_onSet] at hback
  rw [isStationaryHJSubsolutionOn_iff]
  intro x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  let Φ : ℝ → E → ℝ := fun _ x ↦ φ x
  have hΦ_cd : ContDiffAt ℝ 1 (Function.uncurry Φ) (0, x₀) := by
    change ContDiffAt ℝ 1 (φ ∘ Prod.snd) (0, x₀)
    exact hφ.comp (0, x₀) contDiffAt_snd
  have hΦ_touch : TouchesEvoFromAboveOn Set.univ Ω (fun _ x ↦ q x) Φ 0 x₀ := by
    rw [touchesEvoFromAboveOn_iff]
    refine ⟨trivial, ht.1, ht.2.1, ?_⟩
    have hmaps : MapsTo (Prod.snd : ℝ × E → E) (Set.univ ×ˢ Ω) Ω := fun z hz ↦ hz.2
    have hten : Tendsto (Prod.snd : ℝ × E → E) (𝓝[Set.univ ×ˢ Ω] (0, x₀)) (𝓝[Ω] x₀) :=
      continuous_snd.continuousWithinAt.tendsto_nhdsWithin hmaps
    exact (hten.eventually ht.2.2).mono fun _ hz ↦ hz
  have hres := isBackwardHJSubsolutionOn_iff.mp hback 0 x₀ Φ hΦ_cd hΦ_touch
  simpa [Φ] using hres

private lemma uniform_fiber_bounds_on_compact_control {E₀ α : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [TopologicalSpace α]
    {U : Set α} (hU : IsCompact U) {f : E₀ → α → E₀} {L : E₀ → α → ℝ} {Ω : Set E₀}
    (hf : ContinuousOn (fun p : E₀ × α ↦ f p.1 p.2) (Ω ×ˢ U))
    (hL : ContinuousOn (fun p : E₀ × α ↦ L p.1 p.2) (Ω ×ˢ U))
    {x₀ p₀ : E₀} (hx₀ : x₀ ∈ Ω) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (r M : ℝ), 0 < r ∧ 1 ≤ M ∧ ∀ x ∈ Ω, dist x x₀ < r → ∀ b ∈ U,
      ‖f x b‖ ≤ M ∧
        |(L x b + ⟪p₀, f x b⟫_ℝ) - (L x₀ b + ⟪p₀, f x₀ b⟫_ℝ)| ≤ η₀ := by
  classical
  let G : E₀ × α → ℝ := fun q ↦ L q.1 q.2 + ⟪p₀, f q.1 q.2⟫_ℝ
  have hG_cont : ContinuousOn G (Ω ×ˢ U) :=
    hL.add ((innerSL ℝ p₀).continuous.comp_continuousOn hf)
  have hf_norm_cont : ContinuousOn (fun b : α ↦ ‖f x₀ b‖) U := by
    have hslice : ContinuousOn (fun b : α ↦ (x₀, b)) U :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hf.comp hslice fun b hb ↦ ⟨hx₀, hb⟩).norm
  obtain ⟨M₀, hM₀⟩ := hU.exists_bound_of_continuousOn hf_norm_cont
  set M : ℝ := max 1 (M₀ + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  by_cases hUne : U.Nonempty
  · have hlocal : ∀ b ∈ U, ∃ r_b > 0, ∃ V_b : Set α, IsOpen V_b ∧ b ∈ V_b ∧
        ∀ x ∈ Ω, dist x x₀ < r_b → ∀ a ∈ U ∩ V_b,
          ‖f x a - f x₀ b‖ < 1 / 2 ∧ |G (x, a) - G (x₀, b)| < η₀ / 2 := by
      intro b hb
      have hev1 : ∀ᶠ q : E₀ × α in 𝓝[Ω ×ˢ U] (x₀, b), ‖f q.1 q.2 - f x₀ b‖ < 1 / 2 := by
        have hcw := Metric.continuousWithinAt_iff'.mp (hf (x₀, b) ⟨hx₀, hb⟩) (1 / 2) (by norm_num)
        filter_upwards [hcw] with q hq
        simpa [dist_eq_norm] using hq
      have hev2 : ∀ᶠ q : E₀ × α in 𝓝[Ω ×ˢ U] (x₀, b), |G q - G (x₀, b)| < η₀ / 2 := by
        have hcw := Metric.continuousWithinAt_iff'.mp (hG_cont (x₀, b) ⟨hx₀, hb⟩) (η₀ / 2)
          (half_pos hη₀)
        filter_upwards [hcw] with q hq
        simpa [Real.dist_eq] using hq
      obtain ⟨W, hW_open, hxbW, hW_sub⟩ := mem_nhdsWithin.mp (hev1.and hev2)
      obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hx₀W₁, hbW₂, hprod⟩ :=
        isOpen_prod_iff.mp hW_open x₀ b hxbW
      obtain ⟨r_b, hr_b, hball_W₁⟩ := Metric.isOpen_iff.mp hW₁_open x₀ hx₀W₁
      refine ⟨r_b, hr_b, W₂, hW₂_open, hbW₂, fun x hxΩ hdist a ⟨haU, haW₂⟩ ↦ ?_⟩
      exact hW_sub ⟨hprod (Set.mk_mem_prod (hball_W₁ (Metric.mem_ball.mpr hdist)) haW₂), hxΩ, haU⟩
    choose r_fn hr_pos V_fn hV_open hb_mem hV_est using hlocal
    let V_cov : α → Set α := fun b ↦ if hb : b ∈ U then V_fn b hb else Set.univ
    obtain ⟨t, ht_sub, hcover⟩ := hU.elim_nhds_subcover V_cov fun b hb ↦ by
      simpa [V_cov, hb] using (hV_open b hb).mem_nhds (hb_mem b hb)
    have ht_ne : t.Nonempty := by
      obtain ⟨b₀, hb₀⟩ := hUne
      obtain ⟨b, hb_t, _⟩ := Set.mem_iUnion₂.mp (hcover hb₀)
      exact ⟨b, hb_t⟩
    let r : ℝ := t.inf' ht_ne fun b ↦ if hb : b ∈ U then r_fn b hb else 1
    have hr_pos' : 0 < r := (Finset.lt_inf'_iff ht_ne).mpr fun b hb_t ↦ by
      split_ifs with hbU
      · exact hr_pos b hbU
      · exact absurd (ht_sub b hb_t) hbU
    refine ⟨r, M, hr_pos', hM1, fun x hxΩ hdist b hbU ↦ ?_⟩
    obtain ⟨b_i, hb_it, hb_Vcov⟩ := Set.mem_iUnion₂.mp (hcover hbU)
    have hb_iU : b_i ∈ U := ht_sub b_i hb_it
    have hb_V : b ∈ V_fn b_i hb_iU := by simpa [V_cov, hb_iU] using hb_Vcov
    have hr_le : r ≤ r_fn b_i hb_iU := by
      have h1 := Finset.inf'_le (f := fun b ↦ if hb : b ∈ U then r_fn b hb else 1) hb_it
      simpa [hb_iU] using h1
    have h_at_x := hV_est b_i hb_iU x hxΩ (lt_of_lt_of_le hdist hr_le) b ⟨hbU, hb_V⟩
    have h_at_x₀ := hV_est b_i hb_iU x₀ hx₀ (by rw [dist_self]; exact hr_pos b_i hb_iU) b
      ⟨hbU, hb_V⟩
    have hnorm_b_i : ‖f x₀ b_i‖ ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ b_i hb_iU
    refine ⟨?_, ?_⟩
    · calc ‖f x b‖ = ‖f x₀ b_i + (f x b - f x₀ b_i)‖ := by abel_nf
        _ ≤ ‖f x₀ b_i‖ + ‖f x b - f x₀ b_i‖ := norm_add_le _ _
        _ ≤ M₀ + 1 / 2 := add_le_add hnorm_b_i h_at_x.1.le
        _ ≤ M₀ + 1 := by linarith
        _ ≤ M := le_max_right _ _
    · calc |G (x, b) - G (x₀, b)|
          = |(G (x, b) - G (x₀, b_i)) - (G (x₀, b) - G (x₀, b_i))| := by ring_nf
        _ ≤ |G (x, b) - G (x₀, b_i)| + |G (x₀, b) - G (x₀, b_i)| := abs_sub _ _
        _ ≤ η₀ / 2 + η₀ / 2 := add_le_add h_at_x.2.le h_at_x₀.2.le
        _ = η₀ := add_halves η₀
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    exact ⟨1, M, one_pos, hM1, fun _ _ _ b hb ↦ by rw [hUne] at hb; exact hb.elim⟩

private lemma norm_trajectory_lt_of_integral_bound {E₀ α : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀]
    {x₀ : E₀} {r M τ : ℝ} {γ : ℝ → E₀} {a : ℝ → α} {f : E₀ → α → E₀}
    (hr : 0 < r) (hτ_pos : 0 < τ) (hMτ : M * τ < r / 2)
    (hγ_cont : ContinuousOn γ (Icc 0 τ)) (hγ0 : γ 0 = x₀)
    (hode : ∀ s ∈ Icc 0 τ, γ s - x₀ = ∫ θ in (0 : ℝ)..s, f (γ θ) (a θ))
    (hf_step : ∀ θ ∈ Icc 0 τ, dist (γ θ) x₀ < r → ‖f (γ θ) (a θ)‖ ≤ M) :
    (∀ s ∈ Icc 0 τ, dist (γ s) x₀ < r / 2) ∧ ‖γ τ - x₀‖ ≤ M * τ := by
  let g : ℝ → ℝ := fun s ↦ ‖γ s - x₀‖
  have hg_cont : ContinuousOn g (Icc 0 τ) := (hγ_cont.sub continuousOn_const).norm
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have hall_lt : ∀ s ∈ Icc 0 τ, g s < r / 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁, hs₁_mem, hs₁_ge⟩ := hnot
    let S_bad : Set ℝ := Icc 0 τ ∩ g ⁻¹' Ici (r / 2)
    have hS_ne : S_bad.Nonempty := ⟨s₁, hs₁_mem, hs₁_ge⟩
    have hS_closed : IsClosed S_bad :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_compact : IsCompact S_bad :=
      isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
    set s_star : ℝ := sInf S_bad
    have hs_mem : s_star ∈ S_bad := hS_compact.sInf_mem hS_ne
    have hs_Icc : s_star ∈ Icc 0 τ := hs_mem.1
    have hs_ge : r / 2 ≤ g s_star := hs_mem.2
    have hs_pos : 0 < s_star := by
      refine lt_of_le_of_ne hs_Icc.1 fun heq ↦ ?_
      rw [← heq, hg0] at hs_ge
      linarith
    have hs_le : g s_star ≤ r / 2 := by
      by_contra hgt
      push Not at hgt
      have hivt : r / 2 ∈ Ioo (g 0) (g s_star) := ⟨by rw [hg0]; exact half_pos hr, hgt⟩
      have hsub_ivt : Ioo (g 0) (g s_star) ⊆ g '' Ioo 0 s_star :=
        intermediate_value_Ioo hs_pos.le (hg_cont.mono (Icc_subset_Icc_right hs_Icc.2))
      obtain ⟨s₂, hs₂_Ioo, hs₂_eq⟩ := hsub_ivt hivt
      have hs₂_bad : s₂ ∈ S_bad := ⟨⟨hs₂_Ioo.1.le, hs₂_Ioo.2.le.trans hs_Icc.2⟩, hs₂_eq.symm.le⟩
      exact not_lt_of_ge (csInf_le hS_compact.bddBelow hs₂_bad) hs₂_Ioo.2
    have hs_eq : g s_star = r / 2 := le_antisymm hs_le hs_ge
    have htheta_bound : ∀ θ ∈ Icc 0 s_star, ‖f (γ θ) (a θ)‖ ≤ M := by
      intro θ hθ
      refine hf_step θ ⟨hθ.1, hθ.2.trans hs_Icc.2⟩ ?_
      rw [dist_eq_norm]
      by_cases hθ_lt : θ < s_star
      · have hnot_bad : θ ∉ S_bad := fun hbad ↦
          not_lt_of_ge (csInf_le hS_compact.bddBelow hbad) hθ_lt
        have hlt_half : g θ < r / 2 := by
          by_contra hge
          push Not at hge
          exact hnot_bad ⟨⟨hθ.1, hθ.2.trans hs_Icc.2⟩, hge⟩
        linarith
      · have hθ_eq : θ = s_star := le_antisymm hθ.2 (not_lt.mp hθ_lt)
        rw [hθ_eq]
        change g s_star < r
        linarith
    have hint_norm : g s_star ≤ M * s_star := by
      change ‖γ s_star - x₀‖ ≤ M * s_star
      rw [hode s_star hs_Icc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦
        htheta_bound θ (by rw [uIoc_of_le hs_pos.le] at hθ; exact ⟨hθ.1.le, hθ.2⟩)
      simpa [abs_of_pos hs_pos] using hle
    have hM_nonneg : 0 ≤ M := by
      have h0 := htheta_bound 0 ⟨le_rfl, hs_pos.le⟩
      exact (norm_nonneg _).trans h0
    have hMs_le : M * s_star ≤ M * τ := mul_le_mul_of_nonneg_left hs_Icc.2 hM_nonneg
    linarith
  have hall_dist : ∀ s ∈ Icc 0 τ, dist (γ s) x₀ < r / 2 := fun s hs ↦ by
    rw [dist_eq_norm]
    exact hall_lt s hs
  refine ⟨hall_dist, ?_⟩
  rw [hode τ ⟨hτ_pos.le, le_rfl⟩]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
    have hθ_Icc : θ ∈ Icc 0 τ := by
      rw [uIoc_of_le hτ_pos.le] at hθ
      exact ⟨hθ.1.le, hθ.2⟩
    exact hf_step θ hθ_Icc (lt_trans (hall_dist θ hθ_Icc) (half_lt_self hr))
  simpa [abs_of_pos hτ_pos] using hle

/-- **Dynamic-programming super-optimality bridge (backward-time on general `Q ⊆ ℝ × E`)**: if `U`
is compact and nonempty, `f` and `L` are continuous on `Ω ×ˢ U` (where `Q` projects spatially into
`Ω`), and for every `(t₀, x₀) ∈ Q`, `ε > 0`, and `δ > 0` there exists an `(ε * τ)`-suboptimal
controlled integral curve on `[0, τ]` with `τ ∈ (0, δ)`, then `u` is a backward-time viscosity
supersolution for `bellmanHamiltonian U f L` on `Q`. -/
theorem isBackwardHJSupersolutionOnSet_of_superoptimality {α : Type*} [TopologicalSpace α]
    {U : Set α} (hU : IsCompact U) (_hUne : U.Nonempty)
    {f : E → α → E} {L : E → α → ℝ} {Ω : Set E} {Q : Set (ℝ × E)} {u : ℝ → E → ℝ}
    (hQΩ : ∀ q ∈ Q, q.2 ∈ Ω)
    (hf : ContinuousOn (fun p : E × α ↦ f p.1 p.2) (Ω ×ˢ U))
    (hL : ContinuousOn (fun p : E × α ↦ L p.1 p.2) (Ω ×ˢ U))
    (hdpp : ∀ t₀ x₀, (t₀, x₀) ∈ Q → ∀ ε > 0, ∀ δ > 0,
      ∃ τ ∈ Ioo 0 δ, ∃ (γ : ℝ → E) (a : ℝ → α),
        ContinuousOn γ (Icc 0 τ) ∧ γ 0 = x₀ ∧
        (∀ s ∈ Icc 0 τ, (t₀ + s, γ s) ∈ Q ∧ a s ∈ U) ∧
        IntervalIntegrable (fun s ↦ f (γ s) (a s)) volume 0 τ ∧
        IntervalIntegrable (fun s ↦ L (γ s) (a s)) volume 0 τ ∧
        (∀ s ∈ Icc 0 τ, γ s - x₀ = ∫ θ in (0 : ℝ)..s, f (γ θ) (a θ)) ∧
        (∫ s in (0 : ℝ)..τ, L (γ s) (a s)) + u (t₀ + τ) (γ τ) ≤ u t₀ x₀ + ε * τ) :
    IsBackwardHJSupersolutionOnSet (bellmanHamiltonian U f L) Q u := by
  rw [isBackwardHJSupersolutionOnSet_iff]
  intro t₀ x₀ φ hφ ht
  rw [touchesFromBelowOn_iff] at ht
  rcases ht with ⟨hq₀, heq, hle⟩
  have hx₀ : x₀ ∈ Ω := hQΩ (t₀, x₀) hq₀
  set b₀ : ℝ := deriv (fun t ↦ φ t x₀) t₀
  set p₀ : E := gradient (φ t₀) x₀
  by_contra hlt
  push Not at hlt
  set η₀ : ℝ := (b₀ - bellmanHamiltonian U f L x₀ p₀) / 3
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  have hslice_cont : ContinuousOn (fun b : α ↦ -⟪p₀, f x₀ b⟫_ℝ - L x₀ b) U := by
    have hin : ContinuousOn (fun b : α ↦ (x₀, b)) U :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (((innerSL ℝ p₀).continuous.comp_continuousOn (hf.comp hin fun b hb ↦ ⟨hx₀, hb⟩)).neg).sub
      (hL.comp hin fun b hb ↦ ⟨hx₀, hb⟩)
  have hbdd_U : BddAbove ((fun b : α ↦ -⟪p₀, f x₀ b⟫_ℝ - L x₀ b) '' U) :=
    (hU.image_of_continuousOn hslice_cont).bddAbove
  have hall_3η : ∀ b ∈ U, 3 * η₀ ≤ b₀ + L x₀ b + ⟪p₀, f x₀ b⟫_ℝ := by
    intro b hb
    have hle_sup : -⟪p₀, f x₀ b⟫_ℝ - L x₀ b ≤ bellmanHamiltonian U f L x₀ p₀ := by
      rw [bellmanHamiltonian_def]
      exact le_csSup hbdd_U ⟨b, hb, rfl⟩
    dsimp [η₀]
    linarith [hlt]
  obtain ⟨r, M, hr, hM1, hfiber⟩ :=
    uniform_fiber_bounds_on_compact_control hU hf hL hx₀ hη₀
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
  have h1M_pos : 0 < 1 + M := by linarith
  set c_err : ℝ := η₀ / (2 * (1 + M))
  have hc_pos : 0 < c_err := div_pos hη₀ (by positivity)
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hφ_lo : ∀ᶠ q : ℝ × E in 𝓝 (t₀, x₀),
      ‖Function.uncurry φ q - Function.uncurry φ (t₀, x₀) -
          fderiv ℝ (Function.uncurry φ) (t₀, x₀) (q - (t₀, x₀))‖ ≤
        c_err * ‖q - (t₀, x₀)‖ :=
    hφ_diff.hasFDerivAt.isLittleO.bound hc_pos
  obtain ⟨r_φ, hr_φ, hball_φ⟩ := Metric.eventually_nhds_iff.mp hφ_lo
  obtain ⟨W_t, hWt_open, hq₀Wt, hWt_sub⟩ := mem_nhdsWithin.mp hle
  obtain ⟨r_t, hr_t, hball_t⟩ := Metric.isOpen_iff.mp hWt_open (t₀, x₀) hq₀Wt
  set δ : ℝ := min (r / (2 * M)) (min (r_φ / (2 * (1 + M))) (r_t / (2 * (1 + M))))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨τ, ⟨hτ_pos, hτ_lt⟩, γ, a, hγ_cont, hγ0, hmem_Qa, hf_int, hL_int, hode, hdpp_le⟩ :=
    hdpp t₀ x₀ hq₀ (η₀ / 2) (half_pos hη₀) δ hδ_pos
  have hMτ_lt : M * τ < r / 2 := by
    have h1 : τ < r / (2 * M) := lt_of_lt_of_le hτ_lt (min_le_left _ _)
    have h2 : M * τ < M * (r / (2 * M)) := mul_lt_mul_of_pos_left h1 hM_pos
    have h3 : M * (r / (2 * M)) = r / 2 := by field_simp [hM_pos.ne']
    linarith
  obtain ⟨hdist_lt, hnorm_γτ⟩ := norm_trajectory_lt_of_integral_bound hr hτ_pos hMτ_lt
    hγ_cont hγ0 hode
    (fun θ hθ hd ↦ (hfiber (γ θ) (hQΩ _ (hmem_Qa θ hθ).1) hd (a θ) (hmem_Qa θ hθ).2).1)
  have hdist_prod : dist (t₀ + τ, γ τ) (t₀, x₀) ≤ (1 + M) * τ := by
    rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ_pos, dist_eq_norm]
    calc max τ ‖γ τ - x₀‖ ≤ τ + ‖γ τ - x₀‖ := max_le_add_of_nonneg hτ_pos.le (norm_nonneg _)
      _ ≤ τ + M * τ := add_le_add_right hnorm_γτ τ
      _ = (1 + M) * τ := by ring
  have h1Mτ_lt_φ : (1 + M) * τ < r_φ := by
    have h1 : τ < r_φ / (2 * (1 + M)) :=
      lt_of_lt_of_le hτ_lt ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : (1 + M) * τ < (1 + M) * (r_φ / (2 * (1 + M))) := mul_lt_mul_of_pos_left h1 h1M_pos
    have h3 : (1 + M) * (r_φ / (2 * (1 + M))) = r_φ / 2 := by field_simp [h1M_pos.ne']
    linarith
  have h1Mτ_lt_t : (1 + M) * τ < r_t := by
    have h1 : τ < r_t / (2 * (1 + M)) :=
      lt_of_lt_of_le hτ_lt ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (1 + M) * τ < (1 + M) * (r_t / (2 * (1 + M))) := mul_lt_mul_of_pos_left h1 h1M_pos
    have h3 : (1 + M) * (r_t / (2 * (1 + M))) = r_t / 2 := by field_simp [h1M_pos.ne']
    linarith
  have hφ_le_u : φ (t₀ + τ) (γ τ) ≤ u (t₀ + τ) (γ τ) :=
    hWt_sub ⟨hball_t (lt_of_le_of_lt hdist_prod h1Mτ_lt_t), (hmem_Qa τ ⟨hτ_pos.le, le_rfl⟩).1⟩
  have hfrechet := hball_φ (lt_of_le_of_lt hdist_prod h1Mτ_lt_φ)
  have hfderiv_val :
      fderiv ℝ (Function.uncurry φ) (t₀, x₀) ((t₀ + τ, γ τ) - (t₀, x₀)) =
        τ * b₀ + ⟪p₀, γ τ - x₀⟫_ℝ := by
    have hsub_pair : (t₀ + τ, γ τ) - (t₀, x₀) = (τ, γ τ - x₀) := by ext <;> simp
    rw [hsub_pair, fderiv_uncurry_apply_pair hφ_diff τ (γ τ - x₀)]
  rw [hfderiv_val, Real.norm_eq_abs] at hfrechet
  have hnorm_pair_le : ‖(t₀ + τ, γ τ) - (t₀, x₀)‖ ≤ (1 + M) * τ := by
    rwa [← dist_eq_norm]
  have herr_le : c_err * ‖(t₀ + τ, γ τ) - (t₀, x₀)‖ ≤ (η₀ / 2) * τ := by
    calc c_err * ‖(t₀ + τ, γ τ) - (t₀, x₀)‖
        ≤ c_err * ((1 + M) * τ) := mul_le_mul_of_nonneg_left hnorm_pair_le hc_pos.le
      _ = (η₀ / 2) * τ := by dsimp [c_err]; field_simp [h1M_pos.ne']
  have hφ_lower : τ * b₀ + ⟪p₀, γ τ - x₀⟫_ℝ - (η₀ / 2) * τ ≤ φ (t₀ + τ) (γ τ) - φ t₀ x₀ := by
    have h1 := (abs_le.mp hfrechet).1
    change -(c_err * ‖(t₀ + τ, γ τ) - (t₀, x₀)‖) ≤
      φ (t₀ + τ) (γ τ) - φ t₀ x₀ - (τ * b₀ + ⟪p₀, γ τ - x₀⟫_ℝ) at h1
    linarith
  have hinner_int_eq : ⟪p₀, γ τ - x₀⟫_ℝ = ∫ s in (0 : ℝ)..τ, ⟪p₀, f (γ s) (a s)⟫_ℝ := by
    rw [hode τ ⟨hτ_pos.le, le_rfl⟩]
    exact ((innerSL ℝ p₀).intervalIntegral_comp_comm hf_int).symm
  have hpf_int : IntervalIntegrable (fun s ↦ ⟪p₀, f (γ s) (a s)⟫_ℝ) volume 0 τ := by
    rw [intervalIntegrable_iff] at hf_int ⊢
    exact (innerSL ℝ p₀).integrableOn_comp hf_int
  have hb₀_int : IntervalIntegrable (fun _ : ℝ ↦ b₀) volume 0 τ := intervalIntegrable_const
  have hb₀_eval : (∫ _s in (0 : ℝ)..τ, b₀) = τ * b₀ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have htot_int : IntervalIntegrable
      (fun s ↦ b₀ + L (γ s) (a s) + ⟪p₀, f (γ s) (a s)⟫_ℝ) volume 0 τ :=
    (hb₀_int.add hL_int).add hpf_int
  have hsum_int : (∫ s in (0 : ℝ)..τ, (b₀ + L (γ s) (a s) + ⟪p₀, f (γ s) (a s)⟫_ℝ)) =
      τ * b₀ + (∫ s in (0 : ℝ)..τ, L (γ s) (a s)) + ⟪p₀, γ τ - x₀⟫_ℝ := by
    rw [intervalIntegral.integral_add (hb₀_int.add hL_int) hpf_int,
      intervalIntegral.integral_add hb₀_int hL_int, hb₀_eval, hinner_int_eq]
  have hpointwise_ge : ∀ s ∈ Icc 0 τ, 2 * η₀ ≤ b₀ + L (γ s) (a s) + ⟪p₀, f (γ s) (a s)⟫_ℝ := by
    intro s hs
    have hd_s : dist (γ s) x₀ < r := lt_trans (hdist_lt s hs) (half_lt_self hr)
    have hdiff_le := (hfiber (γ s) (hQΩ _ (hmem_Qa s hs).1) hd_s (a s) (hmem_Qa s hs).2).2
    have hbase := hall_3η (a s) (hmem_Qa s hs).2
    linarith [(abs_le.mp hdiff_le).1]
  have hint_ge : (2 * η₀) * τ ≤
      ∫ s in (0 : ℝ)..τ, (b₀ + L (γ s) (a s) + ⟪p₀, f (γ s) (a s)⟫_ℝ) := by
    have hconst_le := intervalIntegral.integral_mono_on hτ_pos.le intervalIntegrable_const
      htot_int hpointwise_ge
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm τ (2 * η₀)] at hconst_le
    exact hconst_le
  change u t₀ x₀ = φ t₀ x₀ at heq
  have h1 : (2 * η₀) * τ ≤ τ * b₀ + (∫ s in (0 : ℝ)..τ, L (γ s) (a s)) + ⟪p₀, γ τ - x₀⟫_ℝ :=
    hsum_int ▸ hint_ge
  have h2 : (∫ s in (0 : ℝ)..τ, L (γ s) (a s)) + φ (t₀ + τ) (γ τ) ≤ φ t₀ x₀ + (η₀ / 2) * τ := by
    linarith [hφ_le_u, hdpp_le, heq]
  have h3 : (3 / 2 : ℝ) * η₀ * τ ≤ (1 / 2 : ℝ) * η₀ * τ := by linarith [h1, h2, hφ_lower]
  nlinarith [hη₀, hτ_pos]

/-- **Dynamic-programming super-optimality bridge (stationary on `Ω ⊆ E`)**: specialization of
`isBackwardHJSupersolutionOnSet_of_superoptimality` to time-independent value functions. -/
theorem isStationaryHJSupersolutionOn_of_superoptimality {α : Type*} [TopologicalSpace α]
    {U : Set α} (hU : IsCompact U) (hUne : U.Nonempty)
    {f : E → α → E} {L : E → α → ℝ} {Ω : Set E} {q : E → ℝ}
    (hf : ContinuousOn (fun p : E × α ↦ f p.1 p.2) (Ω ×ˢ U))
    (hL : ContinuousOn (fun p : E × α ↦ L p.1 p.2) (Ω ×ˢ U))
    (hdpp : ∀ x₀ ∈ Ω, ∀ ε > 0, ∀ δ > 0,
      ∃ τ ∈ Ioo 0 δ, ∃ (γ : ℝ → E) (a : ℝ → α),
        ContinuousOn γ (Icc 0 τ) ∧ γ 0 = x₀ ∧
        (∀ s ∈ Icc 0 τ, γ s ∈ Ω ∧ a s ∈ U) ∧
        IntervalIntegrable (fun s ↦ f (γ s) (a s)) volume 0 τ ∧
        IntervalIntegrable (fun s ↦ L (γ s) (a s)) volume 0 τ ∧
        (∀ s ∈ Icc 0 τ, γ s - x₀ = ∫ θ in (0 : ℝ)..s, f (γ θ) (a θ)) ∧
        (∫ s in (0 : ℝ)..τ, L (γ s) (a s)) + q (γ τ) ≤ q x₀ + ε * τ) :
    IsStationaryHJSupersolutionOn (bellmanHamiltonian U f L) Ω q := by
  have hback : IsBackwardHJSupersolutionOnSet (bellmanHamiltonian U f L) (Set.univ ×ˢ Ω)
      (fun _ x ↦ q x) :=
    isBackwardHJSupersolutionOnSet_of_superoptimality hU hUne (fun z hz ↦ hz.2) hf hL
      fun _ x₀ hq₀ ε hε δ hδ ↦ by
        obtain ⟨τ, hτ, γ, a, hγc, hγ0, hmem, hf_i, hL_i, hode, hle⟩ := hdpp x₀ hq₀.2 ε hε δ hδ
        exact ⟨τ, hτ, γ, a, hγc, hγ0, fun s hs ↦ ⟨⟨trivial, (hmem s hs).1⟩, (hmem s hs).2⟩,
          hf_i, hL_i, hode, hle⟩
  rw [← isBackwardHJSupersolutionOn_iff_onSet] at hback
  rw [isStationaryHJSupersolutionOn_iff]
  intro x₀ φ hφ ht
  rw [touchesFromBelowOn_iff] at ht
  let Φ : ℝ → E → ℝ := fun _ x ↦ φ x
  have hΦ_cd : ContDiffAt ℝ 1 (Function.uncurry Φ) (0, x₀) := by
    change ContDiffAt ℝ 1 (φ ∘ Prod.snd) (0, x₀)
    exact hφ.comp (0, x₀) contDiffAt_snd
  have hΦ_touch : TouchesEvoFromBelowOn Set.univ Ω (fun _ x ↦ q x) Φ 0 x₀ := by
    rw [touchesEvoFromBelowOn_iff]
    refine ⟨trivial, ht.1, ht.2.1, ?_⟩
    have hmaps : MapsTo (Prod.snd : ℝ × E → E) (Set.univ ×ˢ Ω) Ω := fun z hz ↦ hz.2
    have hten : Tendsto (Prod.snd : ℝ × E → E) (𝓝[Set.univ ×ˢ Ω] (0, x₀)) (𝓝[Ω] x₀) :=
      continuous_snd.continuousWithinAt.tendsto_nhdsWithin hmaps
    exact (hten.eventually ht.2.2).mono fun _ hz ↦ hz
  have hres := isBackwardHJSupersolutionOn_iff.mp hback 0 x₀ Φ hΦ_cd hΦ_touch
  simpa [Φ] using hres

end BellmanBridges

/-! ### Section 4: Genuinely Discontinuous Step Witness on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private def e1Unit : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)

private lemma e1Unit_apply_zero : e1Unit 0 = 1 := by
  simp [e1Unit]

private lemma e1_eq_smul_unit (x : EuclideanSpace ℝ (Fin 1)) : x = (x 0) • e1Unit := by
  ext i
  fin_cases i
  simp [e1Unit_apply_zero]

/-- Stationary step function along characteristic speed `0` on
`ℝ × EuclideanSpace ℝ (Fin 1)`. -/
def stepWitnessFin1 (_t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 ≤ 0 then 0 else 1

/-- Definitional unfolding of `stepWitnessFin1`. -/
theorem stepWitnessFin1_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    stepWitnessFin1 t x = if x 0 ≤ 0 then 0 else 1 := by
  rw [stepWitnessFin1]

/-- `stepWitnessFin1` is genuinely discontinuous on `ℝ × EuclideanSpace ℝ (Fin 1)`. -/
theorem not_continuous_stepWitness_fin1 :
    ¬ Continuous (Function.uncurry stepWitnessFin1) := by
  intro hcont
  let seq : ℕ → ℝ × EuclideanSpace ℝ (Fin 1) := fun n ↦ (0, ((n : ℝ) + 1)⁻¹ • e1Unit)
  have hseq_lim : Tendsto seq atTop (𝓝 (0, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.smul_const e1Unit
  have hval_lim : Tendsto (fun n ↦ Function.uncurry stepWitnessFin1 (seq n)) atTop
      (𝓝 (Function.uncurry stepWitnessFin1 (0, 0))) :=
    (hcont.tendsto (0, 0)).comp hseq_lim
  have hval_one : ∀ n, Function.uncurry stepWitnessFin1 (seq n) = 1 := fun n ↦ by
    have hpos : ¬ (((n : ℝ) + 1)⁻¹ • e1Unit) 0 ≤ 0 := by
      rw [PiLp.smul_apply, e1Unit_apply_zero, smul_eq_mul, mul_one, not_le]
      positivity
    simp only [Function.uncurry, stepWitnessFin1_def, seq, hpos, ↓reduceIte]
  have hval_zero : Function.uncurry stepWitnessFin1 (0, 0) = 0 := by
    simp [Function.uncurry, stepWitnessFin1_def]
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have h := hval_lim
    simp only [hval_one, hval_zero] at h
    exact h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)

private lemma isLocallyBoundedOn_stepWitness_fin1 :
    IsLocallyBoundedOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
      (Function.uncurry stepWitnessFin1) := by
  rw [isLocallyBoundedOn_iff]
  refine fun _ _ ↦ ⟨Set.univ, univ_mem, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    simp only [Function.uncurry, stepWitnessFin1_def]
    split_ifs <;> norm_num
  · rintro _ ⟨q, _, rfl⟩
    simp only [Function.uncurry, stepWitnessFin1_def]
    split_ifs <;> norm_num

private lemma usc_and_lsc_stepWitness_fin1 :
    (∀ t (x : EuclideanSpace ℝ (Fin 1)),
      uscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
        (Function.uncurry stepWitnessFin1) (t, x) = if x 0 < 0 then 0 else 1) ∧
    (∀ t (x : EuclideanSpace ℝ (Fin 1)),
      lscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
        (Function.uncurry stepWitnessFin1) (t, x) = if x 0 ≤ 0 then 0 else 1) := by
  have hb := isLocallyBoundedOn_stepWitness_fin1
  have hcoord_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  have husc : ∀ t (x : EuclideanSpace ℝ (Fin 1)),
      uscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
        (Function.uncurry stepWitnessFin1) (t, x) = if x 0 < 0 then 0 else 1 := by
    intro t x
    by_cases hlt : x 0 < 0
    · simp only [hlt, ↓reduceIte]
      let U : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := {q | q.2 0 < 0}
      have hU_open : IsOpen U := isOpen_Iio.preimage hcoord_cont
      have heq_ev :
          Function.uncurry stepWitnessFin1 =ᶠ[𝓝[Set.univ] (t, x)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hlt)] with q hq
        have hle : q.2 0 ≤ 0 := le_of_lt hq
        simp [Function.uncurry, stepWitnessFin1_def, hle]
      rw [uscEnvelopeOn_congr heq_ev,
        uscEnvelopeOn_eq_self_of_continuousWithinAt continuousWithinAt_const trivial]
    · simp only [hlt, ↓reduceIte]
      push Not at hlt
      by_cases hgt : 0 < x 0
      · let U : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := {q | 0 < q.2 0}
        have hU_open : IsOpen U := isOpen_Ioi.preimage hcoord_cont
        have heq_ev :
            Function.uncurry stepWitnessFin1 =ᶠ[𝓝[Set.univ] (t, x)] fun _ ↦ (1 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hgt)] with q hq
          have hnle : ¬ q.2 0 ≤ 0 := not_le.mpr hq
          simp [Function.uncurry, stepWitnessFin1_def, hnle]
        rw [uscEnvelopeOn_congr heq_ev,
          uscEnvelopeOn_eq_self_of_continuousWithinAt continuousWithinAt_const trivial]
      · have hx0 : x 0 = 0 := le_antisymm (not_lt.mp hgt) hlt
        have hx_eq : x = 0 := by rw [e1_eq_smul_unit x, hx0, zero_smul]
        subst hx_eq
        have hle1 : uscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
            (Function.uncurry stepWitnessFin1) (t, 0) ≤ 1 := by
          obtain ⟨hcoe, _⟩ := coe_uscEnvelopeOn_and_bounds hb (Set.mem_univ (t, (0 : _)))
          have hlim_le : uscEnvelopeERealOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
              (Function.uncurry stepWitnessFin1) (t, 0) ≤ (1 : EReal) := by
            rw [uscEnvelopeERealOn_def]
            refine Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun q ↦ ?_)
            simp only [Function.uncurry, stepWitnessFin1_def]
            split_ifs <;> norm_num
          exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hlim_le)
        have hge1 : 1 ≤ uscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
            (Function.uncurry stepWitnessFin1) (t, 0) := by
          obtain ⟨hcoe, _⟩ := coe_uscEnvelopeOn_and_bounds hb (Set.mem_univ (t, (0 : _)))
          let seq : ℕ → ℝ × EuclideanSpace ℝ (Fin 1) :=
            fun n ↦ (t, ((n : ℝ) + 1)⁻¹ • e1Unit)
          have hseq_lim : Tendsto seq atTop (𝓝[Set.univ] (t, 0)) := by
            rw [nhdsWithin_univ]
            refine tendsto_const_nhds.prodMk_nhds ?_
            have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using hinv.smul_const e1Unit
          have hval_one : ∀ n, ((Function.uncurry stepWitnessFin1 (seq n) : ℝ) : EReal) = 1 :=
            fun n ↦ by
              have hpos : ¬ (((n : ℝ) + 1)⁻¹ • e1Unit) 0 ≤ 0 := by
                rw [PiLp.smul_apply, e1Unit_apply_zero, smul_eq_mul, mul_one, not_le]
                positivity
              simp only [Function.uncurry, stepWitnessFin1_def, seq, hpos, ↓reduceIte,
                EReal.coe_one]
          have hlim_ge : (1 : EReal) ≤ uscEnvelopeERealOn
              (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
              (Function.uncurry stepWitnessFin1) (t, 0) := by
            rw [uscEnvelopeERealOn_def]
            let g : ℝ × EuclideanSpace ℝ (Fin 1) → EReal :=
              fun q ↦ ((Function.uncurry stepWitnessFin1 q : ℝ) : EReal)
            have hg_seq : g ∘ seq = fun _ ↦ (1 : EReal) := funext hval_one
            calc (1 : EReal)
                = Filter.limsup (g ∘ seq) atTop := by rw [hg_seq]; simp
              _ ≤ Filter.limsup g (𝓝[Set.univ] (t, 0)) :=
                  hseq_lim.limsup_comp_le_limsup (by isBoundedDefault) (by isBoundedDefault)
          exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hlim_ge)
        exact le_antisymm hle1 hge1
  refine ⟨husc, fun t x ↦ ?_⟩
  by_cases hle : x 0 ≤ 0
  · simp only [hle, ↓reduceIte]
    have h_up : lscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
        (Function.uncurry stepWitnessFin1) (t, x) ≤ 0 := by
      have h1 := lscEnvelopeOn_le_self hb (Set.mem_univ (t, x))
      simpa [Function.uncurry, stepWitnessFin1_def, hle] using h1
    have h_lo : 0 ≤ lscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
        (Function.uncurry stepWitnessFin1) (t, x) := by
      rw [lscEnvelopeOn_eq_neg_uscEnvelopeOn]
      obtain ⟨hcoe, _⟩ := coe_uscEnvelopeOn_and_bounds hb.neg (Set.mem_univ (t, x))
      have hlim_le : uscEnvelopeERealOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
          (fun q ↦ -Function.uncurry stepWitnessFin1 q) (t, x) ≤ (0 : EReal) := by
        rw [uscEnvelopeERealOn_def]
        refine Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun q ↦ ?_)
        simp only [Function.uncurry, stepWitnessFin1_def]
        split_ifs <;> norm_num
      have hr : uscEnvelopeOn (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
          (fun q ↦ -Function.uncurry stepWitnessFin1 q) (t, x) ≤ 0 :=
        EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hlim_le)
      linarith
    exact le_antisymm h_up h_lo
  · simp only [hle, ↓reduceIte]
    have hgt : 0 < x 0 := not_le.mp hle
    let U : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := {q | 0 < q.2 0}
    have hU_open : IsOpen U := isOpen_Ioi.preimage hcoord_cont
    have heq_ev :
        Function.uncurry stepWitnessFin1 =ᶠ[𝓝[Set.univ] (t, x)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hgt)] with q hq
      have hnle : ¬ q.2 0 ≤ 0 := not_le.mpr hq
      simp [Function.uncurry, stepWitnessFin1_def, hnle]
    rw [lscEnvelopeOn_congr heq_ev,
      lscEnvelopeOn_eq_self_of_continuousWithinAt continuousWithinAt_const trivial]

/-- **Genuinely discontinuous viscosity solution witness**: `stepWitnessFin1` has a strict envelope
jump `0 < 1` at `(0, 0)` and satisfies `IsDiscontinuousBackwardHJSolutionOn` for the zero
Hamiltonian (`-∂_t u = 0`) on `Set.univ ×ˢ Set.univ`. -/
theorem isDiscontinuousBackwardHJSolutionOn_step_fin1 :
    lscEnvelopeOn (Set.univ ×ˢ Set.univ) (Function.uncurry stepWitnessFin1) (0, 0) = 0 ∧
      uscEnvelopeOn (Set.univ ×ˢ Set.univ) (Function.uncurry stepWitnessFin1) (0, 0) = 1 ∧
      IsDiscontinuousBackwardHJSolutionOn (fun (_ _ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : ℝ))
        Set.univ Set.univ stepWitnessFin1 := by
  have huniv : (Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = Set.univ :=
    Set.univ_prod_univ
  obtain ⟨husc, hlsc⟩ := usc_and_lsc_stepWitness_fin1
  refine ⟨by rw [huniv, hlsc]; simp, by rw [huniv, husc]; simp, ?_⟩
  rw [isDiscontinuousBackwardHJSolutionOn_iff_onSet, huniv,
    isDiscontinuousBackwardHJSolutionOnSet_iff]
  have htime_indep_sub : ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsBackwardHJSubsolutionOnSet (fun (_ _ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : ℝ)) Set.univ
        (fun _ x ↦ g x) := by
    intro g
    rw [isBackwardHJSubsolutionOnSet_iff]
    intro t₀ x₀ φ hφ ht
    rw [touchesFromAboveOn_iff, nhdsWithin_univ] at ht
    have hmin : IsLocalMin (fun t ↦ φ t x₀) t₀ := by
      have hslice : ∀ᶠ t in 𝓝 t₀, g x₀ ≤ φ t x₀ :=
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually ht.2.2
      exact hslice.mono fun t ht_le ↦ by
        have heq : g x₀ = φ t₀ x₀ := ht.2.1
        linarith
    rw [IsLocalMin.deriv_eq_zero hmin]
    norm_num
  have htime_indep_sup : ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsBackwardHJSupersolutionOnSet (fun (_ _ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : ℝ)) Set.univ
        (fun _ x ↦ g x) := by
    intro g
    rw [isBackwardHJSupersolutionOnSet_iff]
    intro t₀ x₀ φ hφ ht
    rw [touchesFromBelowOn_iff, nhdsWithin_univ] at ht
    have hmax : IsLocalMax (fun t ↦ φ t x₀) t₀ := by
      have hslice : ∀ᶠ t in 𝓝 t₀, φ t x₀ ≤ g x₀ :=
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually ht.2.2
      exact hslice.mono fun t ht_le ↦ by
        have heq : g x₀ = φ t₀ x₀ := ht.2.1
        linarith
    rw [IsLocalMax.deriv_eq_zero hmax]
    norm_num
  refine ⟨isLocallyBoundedOn_stepWitness_fin1, ?_, ?_⟩
  · exact (htime_indep_sub (fun x ↦ if x 0 < 0 then 0 else 1)).congr
      (fun _ _ _ ↦ rfl) fun q _ ↦ (husc q.1 q.2).symm
  · exact (htime_indep_sup (fun x ↦ if x 0 ≤ 0 then 0 else 1)).congr
      (fun _ _ _ ↦ rfl) fun q _ ↦ (hlsc q.1 q.2).symm

end Witnesses

end Viscosity
