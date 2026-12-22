/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime

/-!
# Interoperability Bridge to Random-Walk Conductance Networks

Connects the combinatorial resistor-network API (`ElectricalNetwork.ResistorNetwork` and
`SimpleGraph.resistorNetwork`) to the probabilistic random-walk electrical-network API
(`PaperLib.Probability.RandomWalk.ElectricalNetwork`), showing that every finite resistor
network `N : ResistorNetwork V` induces a symmetric nonnegative conductance kernel
`N.toConductance : V → V → ℝ≥0` whose bilinear Dirichlet form, Dirichlet energy, variational
effective conductance, and effective resistance agree identically with those of
`ProbabilityTheory`.

Keeping this bridge in a dedicated leaf module allows `Basic.lean`, `Platonic.lean`, and
`SpanningTrees.lean` to remain free of `MeasureTheory` / `Probability.Kernel` imports while
enabling full interoperability between Foster's theorem, Platonic solid resistances, Kirchhoff's
matrix--tree theorem, and random-walk commute times.

## Main declarations

- `ElectricalNetwork.ResistorNetwork.toConductance`, `toConductance_def`, `coe_toConductance`,
  `toConductance_symm`, `toConductance_self`: canonical `ℝ≥0` conductance kernel of a resistor
  network.
- `ElectricalNetwork.ResistorNetwork.isConductanceNetwork_toConductance`,
  `networkDirichlet_toConductance`, `networkEnergy_toConductance`,
  `effectiveConductance_toConductance`, `effectiveResistance_toConductance`: exact agreement of
  symmetry, Dirichlet form, Dirichlet energy, effective conductance, and effective resistance.
- `SimpleGraph.toConductance_resistorNetwork_one`,
  `SimpleGraph.effectiveResistance_unitConductance`,
  `SimpleGraph.effectiveResistance_eq_mul_unitConductance`: identification of
  `(G.resistorNetwork 1).toConductance` with `SimpleGraph.unitConductance` and exact agreement of
  simple-graph effective resistances.
-/

@[expose] public section

open scoped NNReal

namespace ElectricalNetwork

namespace ResistorNetwork

variable {V : Type*}

/-- View the nonnegative real conductances of a resistor network `N` as an `ℝ≥0`-valued
conductance kernel `V → V → ℝ≥0`. -/
noncomputable def toConductance (N : ResistorNetwork V) (x y : V) : ℝ≥0 :=
  ⟨N.conductance x y, N.conductance_nonneg x y⟩

theorem toConductance_def (N : ResistorNetwork V) (x y : V) :
    N.toConductance x y = ⟨N.conductance x y, N.conductance_nonneg x y⟩ := rfl

@[simp, grind =]
theorem coe_toConductance (N : ResistorNetwork V) (x y : V) :
    (N.toConductance x y : ℝ) = N.conductance x y := rfl

/-- Symmetry of `N.toConductance`. -/
theorem toConductance_symm (N : ResistorNetwork V) (x y : V) :
    N.toConductance x y = N.toConductance y x :=
  NNReal.eq (N.conductance_symm x y)

@[simp, grind =]
theorem toConductance_self (N : ResistorNetwork V) (x : V) :
    N.toConductance x x = 0 :=
  NNReal.eq (N.conductance_self x)

/-- Every `ResistorNetwork` induces a symmetric `ProbabilityTheory.IsConductanceNetwork`. -/
theorem isConductanceNetwork_toConductance (N : ResistorNetwork V) :
    ProbabilityTheory.IsConductanceNetwork N.toConductance :=
  ProbabilityTheory.isConductanceNetwork_iff.mpr fun x y ↦ N.toConductance_symm x y

variable [Fintype V]

/-- The probabilistic `networkDirichlet` of `N.toConductance` equals `N.dirichletForm`. -/
theorem networkDirichlet_toConductance (N : ResistorNetwork V) (φ ψ : V → ℝ) :
    ProbabilityTheory.networkDirichlet N.toConductance φ ψ = N.dirichletForm φ ψ := by
  rw [ProbabilityTheory.networkDirichlet_def, dirichletForm_def]
  simp only [coe_toConductance]

/-- The probabilistic `networkEnergy` of `N.toConductance` equals `N.dirichletEnergy`. -/
theorem networkEnergy_toConductance (N : ResistorNetwork V) (φ : V → ℝ) :
    ProbabilityTheory.networkEnergy N.toConductance φ = N.dirichletEnergy φ := by
  rw [ProbabilityTheory.networkEnergy_def, dirichletEnergy_def, networkDirichlet_toConductance]

/-- The probabilistic `effectiveConductance` between `{s}` and `{t}` equals
`N.effectiveConductance s t`. -/
theorem effectiveConductance_toConductance (N : ResistorNetwork V) (s t : V) :
    ProbabilityTheory.effectiveConductance N.toConductance {s} {t} =
      N.effectiveConductance s t := by
  rw [ProbabilityTheory.effectiveConductance_def, effectiveConductance_def]
  congr 1; ext r
  simp only [Set.mem_image, ProbabilityTheory.mem_voltageSet_iff, Set.mem_singleton_iff,
    forall_eq, Set.mem_ofPred_eq, networkEnergy_toConductance]

/-- For distinct reachable vertices `s` and `t`, the probabilistic `effectiveResistance` of
`N.toConductance` equals `N.effectiveResistance s t`. -/
theorem effectiveResistance_toConductance (N : ResistorNetwork V) {s t : V} (hst : s ≠ t)
    (hreach : N.supportGraph.Reachable s t) :
    ProbabilityTheory.effectiveResistance N.toConductance s t = N.effectiveResistance s t := by
  rw [ProbabilityTheory.effectiveResistance_def, effectiveConductance_toConductance]
  exact (eq_inv_of_mul_eq_one_left
    (N.effectiveResistance_mul_effectiveConductance hst hreach)).symm

end ResistorNetwork

end ElectricalNetwork

namespace SimpleGraph

variable {V : Type*}

/-- The `ℝ≥0` conductance kernel of `G.resistorNetwork 1` coincides with `G.unitConductance`. -/
theorem toConductance_resistorNetwork_one (G : SimpleGraph V) :
    (G.resistorNetwork 1).toConductance = G.unitConductance := by
  ext x y; rw [ElectricalNetwork.ResistorNetwork.coe_toConductance]
  by_cases h : G.Adj x y
  · rw [resistorNetwork_conductance_of_adj one_pos h, unitConductance_of_adj h]; simp
  · rw [resistorNetwork_conductance_of_not_adj 1 h, unitConductance_of_not_adj h]; simp

/-- For distinct reachable vertices in a finite simple graph `G`, `ProbabilityTheory`'s
effective resistance on `G.unitConductance` equals `G.effectiveResistance 1`. -/
theorem effectiveResistance_unitConductance [Fintype V] (G : SimpleGraph V) {s t : V}
    (hst : s ≠ t) (hreach : G.Reachable s t) :
    ProbabilityTheory.effectiveResistance G.unitConductance s t = G.effectiveResistance 1 s t := by
  rw [← toConductance_resistorNetwork_one, effectiveResistance_def]
  exact (G.resistorNetwork 1).effectiveResistance_toConductance hst
    (by rwa [resistorNetwork_supportGraph_of_pos G one_pos])

/-- Scaling link between `SimpleGraph.effectiveResistance` (for arbitrary `R > 0`) and
`ProbabilityTheory.effectiveResistance G.unitConductance`. -/
theorem effectiveResistance_eq_mul_unitConductance [Fintype V] (G : SimpleGraph V) {R : ℝ}
    (hR : 0 < R) {s t : V} (hst : s ≠ t) (hreach : G.Reachable s t) :
    G.effectiveResistance R s t =
      R * ProbabilityTheory.effectiveResistance G.unitConductance s t := by
  rw [effectiveResistance_scale_of_pos G hR, effectiveResistance_unitConductance G hst hreach]

end SimpleGraph

end
