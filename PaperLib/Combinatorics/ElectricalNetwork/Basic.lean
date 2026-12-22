/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Transitive

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Pointwise
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Finite Resistor Networks, Thomson's Principle, and Foster's Theorem

Finite undirected resistor networks, Kirchhoff's laws, discrete harmonic potentials, Dirichlet and
flow energies, Thomson's energy minimization principle, effective resistance and conductance,
Rayleigh monotonicity, isomorphism invariance, Foster's first theorem, and simple-graph
edge-transitive effective resistance formulas.

## Main declarations

- `ElectricalNetwork.unitDemand`, `ElectricalNetwork.flowDivergence`,
  `ElectricalNetwork.sum_mul_potential_diff_eq_sum_mul_flowDivergence`,
  `ElectricalNetwork.sum_flowDivergence_eq_zero`: unit demands, flow divergence, and discrete
  Tellegen identities.
- `ElectricalNetwork.ResistorNetwork`, `ResistorNetwork.resistance`, `ResistorNetwork.supportGraph`,
  `ResistorNetwork.Connected`, `ResistorNetwork.scale`, `ResistorNetwork.map`,
  `ResistorNetwork.ohmCurrent`, `ResistorNetwork.IsFlow`, `ResistorNetwork.netCurrent`,
  `ResistorNetwork.laplacianLin`, `ResistorNetwork.IsHarmonicOn`, `ResistorNetwork.IsUnitPotential`,
  `ResistorNetwork.IsUnitFlow`, `ResistorNetwork.dirichletForm`, `ResistorNetwork.dirichletEnergy`,
  `ResistorNetwork.flowEnergy`: finite resistor networks, Ohm's law, flows, Laplacians, and
  energies.
- `ElectricalNetwork.ResistorNetwork.dirichletForm_eq_sum_mul_netCurrent`,
  `ElectricalNetwork.ResistorNetwork.sum_netCurrent_eq_zero`,
  `ElectricalNetwork.ResistorNetwork.dirichletEnergy_eq_zero_iff_forall_adj`,
  `ElectricalNetwork.ResistorNetwork.netCurrent_eq_zero_iff_forall_adj`,
  `ElectricalNetwork.ResistorNetwork.netCurrent_eq_zero_iff_const_of_connected`,
  `ElectricalNetwork.ResistorNetwork.exists_netCurrent_eq_iff`,
  `ElectricalNetwork.ResistorNetwork.existsUnique_isUnitPotential_grounded`,
  `ElectricalNetwork.ResistorNetwork.flowEnergy_ohmCurrent_le`,
  `ElectricalNetwork.ResistorNetwork.dirichletEnergy_le_flowEnergy`,
  `ElectricalNetwork.ResistorNetwork.flowEnergy_eq_ohmCurrent_iff`: Green's identity, Laplacian
  kernel characterizations, Fredholm solvability, existence/uniqueness, and Thomson's principle.
- `ElectricalNetwork.ResistorNetwork.effectiveResistance`, `ResistorNetwork.effectiveConductance`,
  `ResistorNetwork.effectiveResistance_mul_effectiveConductance`,
  `ResistorNetwork.effectiveResistance_anti_of_le`, `ResistorNetwork.effectiveResistance_map`,
  `ResistorNetwork.foster_first_theorem`: effective resistance, Dirichlet duality, Rayleigh
  monotonicity, and Foster's first theorem.
- `SimpleGraph.resistorNetwork`, `SimpleGraph.effectiveResistance`,
  `SimpleGraph.effectiveResistance_map_iso`, `SimpleGraph.IsEdgeTransitive.effectiveResistance_eq`,
  `SimpleGraph.IsEdgeTransitive.effectiveResistance_eq_of_isRegularOfDegree`: simple-graph
  resistor networks and edge-transitive Foster corollaries.
-/

@[expose] public section

open scoped Pointwise

namespace ElectricalNetwork

/-! ### 1. Finite Resistor Networks, Potentials, Flows, and Kirchhoff's Laws -/

/-- A finite undirected resistor network on `V` with symmetric nonnegative conductances vanishing
on the diagonal. -/
@[ext]
structure ResistorNetwork (V : Type*) where
  /-- Edge conductance `c(x, y) ≥ 0`. -/
  conductance : V → V → ℝ
  /-- Conductances are nonnegative. -/
  conductance_nonneg : ∀ x y, 0 ≤ conductance x y
  /-- Conductances are symmetric. -/
  conductance_symm : ∀ x y, conductance x y = conductance y x
  /-- Diagonal conductances vanish. -/
  conductance_self : ∀ x, conductance x x = 0

namespace ResistorNetwork

variable {V W : Type*}

/-- Edge resistance `r(x, y) = c(x, y)⁻¹` (and `0` when `c(x, y) = 0`). -/
noncomputable def resistance (N : ResistorNetwork V) (x y : V) : ℝ := (N.conductance x y)⁻¹

theorem resistance_def (N : ResistorNetwork V) (x y : V) :
    N.resistance x y = (N.conductance x y)⁻¹ := rfl

/-- Edge resistances are nonnegative. -/
theorem resistance_nonneg (N : ResistorNetwork V) (x y : V) : 0 ≤ N.resistance x y :=
  inv_nonneg.mpr (N.conductance_nonneg x y)

/-- Edge resistances are symmetric. -/
theorem resistance_symm (N : ResistorNetwork V) (x y : V) :
    N.resistance x y = N.resistance y x := by
  rw [resistance_def, resistance_def, N.conductance_symm]

/-- Support simple graph `G_N` whose edges are pairs with `0 < c(x, y)`. -/
def supportGraph (N : ResistorNetwork V) : SimpleGraph V where
  Adj x y := 0 < N.conductance x y
  symm := ⟨fun _ _ h ↦ by rwa [N.conductance_symm]⟩
  loopless := ⟨fun x h ↦ by linarith [N.conductance_self x]⟩

@[simp, grind =]
theorem supportGraph_adj (N : ResistorNetwork V) (x y : V) :
    N.supportGraph.Adj x y ↔ 0 < N.conductance x y := Iff.rfl

/-- A resistor network is connected when its support graph is connected. -/
def Connected (N : ResistorNetwork V) : Prop := N.supportGraph.Connected

@[simp, grind =]
theorem connected_iff (N : ResistorNetwork V) : N.Connected ↔ N.supportGraph.Connected := Iff.rfl

/-- Scaling all conductances of `N` by `a ≥ 0`. -/
def scale (a : ℝ) (ha : 0 ≤ a) (N : ResistorNetwork V) : ResistorNetwork V where
  conductance x y := a * N.conductance x y
  conductance_nonneg x y := mul_nonneg ha (N.conductance_nonneg x y)
  conductance_symm x y := by rw [N.conductance_symm]
  conductance_self x := by rw [N.conductance_self, mul_zero]

@[simp, grind =]
theorem scale_conductance (a : ℝ) (ha : 0 ≤ a) (N : ResistorNetwork V) (x y : V) :
    (N.scale a ha).conductance x y = a * N.conductance x y := rfl

/-- Pushing a resistor network forward along a bijection `e : V ≃ W`. -/
def map (e : V ≃ W) (N : ResistorNetwork V) : ResistorNetwork W where
  conductance x y := N.conductance (e.symm x) (e.symm y)
  conductance_nonneg _ _ := N.conductance_nonneg _ _
  conductance_symm _ _ := N.conductance_symm _ _
  conductance_self _ := N.conductance_self _

@[simp, grind =]
theorem map_conductance (e : V ≃ W) (N : ResistorNetwork V) (x y : W) :
    (N.map e).conductance x y = N.conductance (e.symm x) (e.symm y) := rfl

/-- Ohm current `i_φ(x, y) = c(x, y) * (φ x - φ y)` induced by `φ`. -/
def ohmCurrent (N : ResistorNetwork V) (φ : V → ℝ) (x y : V) : ℝ :=
  N.conductance x y * (φ x - φ y)

@[simp, grind =]
theorem ohmCurrent_apply (N : ResistorNetwork V) (φ : V → ℝ) (x y : V) :
    N.ohmCurrent φ x y = N.conductance x y * (φ x - φ y) := rfl

/-- Ohm currents are antisymmetric. -/
theorem ohmCurrent_skew (N : ResistorNetwork V) (φ : V → ℝ) (x y : V) :
    N.ohmCurrent φ x y = -N.ohmCurrent φ y x := by
  simp only [ohmCurrent_apply, N.conductance_symm x y]; ring

/-- An oriented flow `θ : V → V → ℝ` is antisymmetric and supported on active edges. -/
def IsFlow (N : ResistorNetwork V) (θ : V → V → ℝ) : Prop :=
  (∀ x y, θ x y = -θ y x) ∧ ∀ x y, N.conductance x y = 0 → θ x y = 0

@[simp, grind =]
theorem isFlow_iff (N : ResistorNetwork V) (θ : V → V → ℝ) :
    N.IsFlow θ ↔ (∀ x y, θ x y = -θ y x) ∧ ∀ x y, N.conductance x y = 0 → θ x y = 0 := Iff.rfl

/-- Every Ohm current is an oriented flow on `N`. -/
theorem isFlow_ohmCurrent (N : ResistorNetwork V) (φ : V → ℝ) : N.IsFlow (N.ohmCurrent φ) :=
  ⟨N.ohmCurrent_skew φ, fun x y h0 ↦ by simp [ohmCurrent_apply, h0]⟩

/-- The difference of two oriented flows is an oriented flow. -/
theorem IsFlow.sub {N : ResistorNetwork V} {θ₁ θ₂ : V → V → ℝ}
    (h₁ : N.IsFlow θ₁) (h₂ : N.IsFlow θ₂) : N.IsFlow (fun x y ↦ θ₁ x y - θ₂ x y) :=
  ⟨fun x y ↦ by dsimp only; rw [h₁.1 x y, h₂.1 x y]; ring,
    fun x y h0 ↦ by dsimp only; rw [h₁.2 x y h0, h₂.2 x y h0, sub_self]⟩

/-- The negation of an oriented flow is an oriented flow. -/
theorem IsFlow.neg {N : ResistorNetwork V} {θ : V → V → ℝ} (h : N.IsFlow θ) :
    N.IsFlow (fun x y ↦ -θ x y) :=
  ⟨fun x y ↦ by dsimp only; rw [h.1 x y], fun x y h0 ↦ by dsimp only; rw [h.2 x y h0, neg_zero]⟩

private lemma reachable_ind_const (N : ResistorNetwork V) (s : V) :
    let ψ : V → ℝ := fun x ↦ @ite ℝ (N.supportGraph.Reachable s x) (Classical.propDecidable _) 1 0
    (∀ x y, N.supportGraph.Reachable x y → ψ x = ψ y) ∧ ψ s = 1 ∧
      (∀ t, ¬ N.supportGraph.Reachable s t → ψ t = 0) := by
  classical
  refine ⟨fun x y hxy ↦ ?_, by simp, fun t hnt ↦ by simp [hnt]⟩
  by_cases hsx : N.supportGraph.Reachable s x
  · simp [hsx, hsx.trans hxy]
  · simp [hsx, show ¬ N.supportGraph.Reachable s y from fun hsy ↦ hsx (hsy.trans hxy.symm)]

end ResistorNetwork

/-- The unit `s`-to-`t` demand vector `δ_{s, t}(x) = 1_{x = s} - 1_{x = t}`. -/
noncomputable def unitDemand {V : Type*} (s t x : V) : ℝ :=
  @ite ℝ (x = s) (Classical.propDecidable _) 1 0 - @ite ℝ (x = t) (Classical.propDecidable _) 1 0

theorem unitDemand_def {V : Type*} (s t x : V) :
    unitDemand s t x = @ite ℝ (x = s) (Classical.propDecidable _) 1 0 -
      @ite ℝ (x = t) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
theorem unitDemand_self {V : Type*} (s x : V) : unitDemand s s x = 0 := by
  classical simp [unitDemand_def]

/-- `unitDemand s t s = 1` when `s ≠ t`. -/
theorem unitDemand_apply_left {V : Type*} {s t : V} (hst : s ≠ t) : unitDemand s t s = 1 := by
  classical simp [unitDemand_def, hst]

/-- `unitDemand s t t = -1` when `s ≠ t`. -/
theorem unitDemand_apply_right {V : Type*} {s t : V} (hst : s ≠ t) : unitDemand s t t = -1 := by
  classical simp [unitDemand_def, hst.symm]

/-- `unitDemand s t x = 0` outside `{s, t}`. -/
theorem unitDemand_apply_of_ne {V : Type*} {s t x : V} (hxs : x ≠ s) (hxt : x ≠ t) :
    unitDemand s t x = 0 := by classical simp [unitDemand_def, hxs, hxt]

/-- Vertex divergence `div(θ)(x) = ∑ y, θ(x, y)`. -/
def flowDivergence {V : Type*} [Fintype V] (θ : V → V → ℝ) (x : V) : ℝ := ∑ y : V, θ x y

@[simp, grind =]
theorem flowDivergence_apply {V : Type*} [Fintype V] (θ : V → V → ℝ) (x : V) :
    flowDivergence θ x = ∑ y : V, θ x y := rfl

/-- **Discrete Tellegen identity.** -/
theorem sum_mul_potential_diff_eq_sum_mul_flowDivergence {V : Type*} [Fintype V]
    {θ : V → V → ℝ} (hskew : ∀ x y, θ x y = -θ y x) (φ : V → ℝ) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, θ x y * (φ x - φ y) = ∑ x : V, φ x * flowDivergence θ x := by
  have hswap : ∑ x : V, ∑ y : V, θ x y * φ y = -(∑ x : V, ∑ y : V, θ x y * φ x) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hskew y x]; ring
  have hrhs : ∑ x : V, φ x * flowDivergence θ x = ∑ x : V, ∑ y : V, θ x y * φ x :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [flowDivergence_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, hrhs]; ring

/-- Every antisymmetric edge function has total divergence zero. -/
theorem sum_flowDivergence_eq_zero {V : Type*} [Fintype V] {θ : V → V → ℝ}
    (hskew : ∀ x y, θ x y = -θ y x) : ∑ x : V, flowDivergence θ x = 0 := by
  have h := sum_mul_potential_diff_eq_sum_mul_flowDivergence hskew (fun _ ↦ (1 : ℝ))
  simpa using h.symm

/-- Pairing `φ` against `unitDemand s t` yields `φ s - φ t`. -/
theorem sum_mul_unitDemand {V : Type*} [Fintype V] (φ : V → ℝ) (s t : V) :
    ∑ x : V, φ x * unitDemand s t x = φ s - φ t := by
  classical
  simp only [unitDemand_def, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

namespace ResistorNetwork

variable {V W : Type*} [Fintype V]

/-- Net current `(L_N φ)(x) = ∑ y, c(x, y) * (φ x - φ y)` leaving vertex `x`. -/
def netCurrent (N : ResistorNetwork V) (φ : V → ℝ) (x : V) : ℝ := flowDivergence (N.ohmCurrent φ) x

@[simp, grind =]
theorem netCurrent_apply (N : ResistorNetwork V) (φ : V → ℝ) (x : V) :
    N.netCurrent φ x = ∑ y : V, N.conductance x y * (φ x - φ y) := rfl

/-- The weighted graph Laplacian `L_N : (V → ℝ) →ₗ[ℝ] (V → ℝ)`. -/
def laplacianLin (N : ResistorNetwork V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := N.netCurrent
  map_add' _ _ := by
    ext; simp only [netCurrent_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    ext; simp only [netCurrent_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem laplacianLin_apply (N : ResistorNetwork V) (φ : V → ℝ) (x : V) :
    N.laplacianLin φ x = N.netCurrent φ x := rfl

/-- Constant potentials have zero net current. -/
theorem netCurrent_const (N : ResistorNetwork V) (c : ℝ) (x : V) :
    N.netCurrent (fun _ ↦ c) x = 0 := by simp

/-- Adding a constant leaves `netCurrent` unchanged. -/
theorem netCurrent_add_const (N : ResistorNetwork V) (φ : V → ℝ) (c : ℝ) (x : V) :
    N.netCurrent (fun y ↦ φ y + c) x = N.netCurrent φ x := by
  simp only [netCurrent_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A potential `φ` is discrete harmonic on `S ⊆ V` if `N.netCurrent φ x = 0` on `S`. -/
def IsHarmonicOn (N : ResistorNetwork V) (S : Set V) (φ : V → ℝ) : Prop :=
  ∀ x ∈ S, N.netCurrent φ x = 0

@[simp, grind =]
theorem isHarmonicOn_iff (N : ResistorNetwork V) (S : Set V) (φ : V → ℝ) :
    N.IsHarmonicOn S φ ↔ ∀ x ∈ S, N.netCurrent φ x = 0 := Iff.rfl

/-- A unit `s`-to-`t` equilibrium potential satisfies `L_N φ = δ_{s, t}`. -/
def IsUnitPotential (N : ResistorNetwork V) (s t : V) (φ : V → ℝ) : Prop :=
  ∀ x, N.netCurrent φ x = unitDemand s t x

theorem isUnitPotential_def (N : ResistorNetwork V) (s t : V) (φ : V → ℝ) :
    N.IsUnitPotential s t φ ↔ ∀ x, N.netCurrent φ x = unitDemand s t x := Iff.rfl

/-- Explicit characterization of `IsUnitPotential` when `s ≠ t`. -/
theorem isUnitPotential_iff_of_ne (N : ResistorNetwork V) {s t : V} (hst : s ≠ t) (φ : V → ℝ) :
    N.IsUnitPotential s t φ ↔ N.netCurrent φ s = 1 ∧ N.netCurrent φ t = -1 ∧
      ∀ x, x ≠ s → x ≠ t → N.netCurrent φ x = 0 := by
  refine ⟨fun h ↦ ⟨(h s).trans (unitDemand_apply_left hst),
      (h t).trans (unitDemand_apply_right hst),
      fun x hxs hxt ↦ (h x).trans (unitDemand_apply_of_ne hxs hxt)⟩, fun ⟨hs, ht, ho⟩ x ↦ ?_⟩
  by_cases hxs : x = s
  · subst hxs; rw [hs, unitDemand_apply_left hst]
  · by_cases hxt : x = t
    · subst hxt; rw [ht, unitDemand_apply_right hst]
    · rw [ho x hxs hxt, unitDemand_apply_of_ne hxs hxt]

/-- Every unit `s`-to-`t` equilibrium potential is harmonic outside `{s, t}`. -/
theorem IsUnitPotential.isHarmonicOn {N : ResistorNetwork V} {s t : V} {φ : V → ℝ}
    (hφ : N.IsUnitPotential s t φ) : N.IsHarmonicOn ({s, t}ᶜ) φ := fun x hx ↦
  (hφ x).trans (unitDemand_apply_of_ne (fun h ↦ hx (Or.inl h)) (fun h ↦ hx (Or.inr h)))

/-- A unit `s`-to-`t` flow satisfies `N.IsFlow θ` and `div(θ) = δ_{s, t}`. -/
def IsUnitFlow (N : ResistorNetwork V) (s t : V) (θ : V → V → ℝ) : Prop :=
  N.IsFlow θ ∧ ∀ x, flowDivergence θ x = unitDemand s t x

theorem isUnitFlow_def (N : ResistorNetwork V) (s t : V) (θ : V → V → ℝ) :
    N.IsUnitFlow s t θ ↔ N.IsFlow θ ∧ ∀ x, flowDivergence θ x = unitDemand s t x := Iff.rfl

/-- The Ohm current of a unit `s`-to-`t` equilibrium potential is a unit `s`-to-`t` flow. -/
theorem IsUnitPotential.isUnitFlow_ohmCurrent {N : ResistorNetwork V} {s t : V} {φ : V → ℝ}
    (hφ : N.IsUnitPotential s t φ) : N.IsUnitFlow s t (N.ohmCurrent φ) :=
  ⟨N.isFlow_ohmCurrent φ, hφ⟩

/-- Bilinear Dirichlet form `𝓔_N(φ, ψ)`. -/
noncomputable def dirichletForm (N : ResistorNetwork V) (φ ψ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (φ x - φ y) * (ψ x - ψ y)

theorem dirichletForm_def (N : ResistorNetwork V) (φ ψ : V → ℝ) :
    N.dirichletForm φ ψ =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (φ x - φ y) * (ψ x - ψ y) := rfl

/-- Symmetry of `dirichletForm`. -/
theorem dirichletForm_symm (N : ResistorNetwork V) (φ ψ : V → ℝ) :
    N.dirichletForm φ ψ = N.dirichletForm ψ φ :=
  congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Discrete Green's identity.** `𝓔_N(φ, ψ) = ∑ x, φ x * (L_N ψ)(x)`. -/
theorem dirichletForm_eq_sum_mul_netCurrent (N : ResistorNetwork V) (φ ψ : V → ℝ) :
    N.dirichletForm φ ψ = ∑ x : V, φ x * N.netCurrent ψ x := by
  rw [dirichletForm_def]
  change _ = ∑ x : V, φ x * flowDivergence (N.ohmCurrent ψ) x
  rw [← sum_mul_potential_diff_eq_sum_mul_flowDivergence (N.ohmCurrent_skew ψ) φ]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by simp only [ohmCurrent_apply]; ring)

/-- Symmetry of `L_N` under the standard inner product. -/
theorem sum_mul_netCurrent_comm (N : ResistorNetwork V) (φ ψ : V → ℝ) :
    ∑ x : V, φ x * N.netCurrent ψ x = ∑ x : V, ψ x * N.netCurrent φ x := by
  rw [← N.dirichletForm_eq_sum_mul_netCurrent, N.dirichletForm_symm,
    N.dirichletForm_eq_sum_mul_netCurrent]

/-- Every potential has total net current zero across all vertices. -/
theorem sum_netCurrent_eq_zero (N : ResistorNetwork V) (φ : V → ℝ) :
    ∑ x : V, N.netCurrent φ x = 0 :=
  sum_flowDivergence_eq_zero (N.ohmCurrent_skew φ)

/-- Potential Dirichlet energy `𝓔_N(φ) = 𝓔_N(φ, φ)`. -/
noncomputable def dirichletEnergy (N : ResistorNetwork V) (φ : V → ℝ) : ℝ := N.dirichletForm φ φ

theorem dirichletEnergy_def (N : ResistorNetwork V) (φ : V → ℝ) :
    N.dirichletEnergy φ = N.dirichletForm φ φ := rfl

/-- Quadratic sum expansion of `dirichletEnergy`. -/
theorem dirichletEnergy_eq_half_sum_sq (N : ResistorNetwork V) (φ : V → ℝ) :
    N.dirichletEnergy φ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (φ x - φ y) ^ 2 :=
  congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Potential Dirichlet energy is nonnegative. -/
theorem dirichletEnergy_nonneg (N : ResistorNetwork V) (φ : V → ℝ) : 0 ≤ N.dirichletEnergy φ := by
  rw [dirichletEnergy_eq_half_sum_sq]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (N.conductance_nonneg x y) (sq_nonneg _)

/-- Flow energy `𝓔_N^{flow}(θ) = (1 / 2) * ∑ x, ∑ y, r(x, y) * θ(x, y)^2`. -/
noncomputable def flowEnergy (N : ResistorNetwork V) (θ : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.resistance x y * (θ x y) ^ 2

theorem flowEnergy_def (N : ResistorNetwork V) (θ : V → V → ℝ) :
    N.flowEnergy θ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.resistance x y * (θ x y) ^ 2 := rfl

/-- Flow energy is nonnegative. -/
theorem flowEnergy_nonneg (N : ResistorNetwork V) (θ : V → V → ℝ) : 0 ≤ N.flowEnergy θ := by
  rw [flowEnergy_def]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (N.resistance_nonneg x y) (sq_nonneg _)

/-- **Ohm--Dirichlet energy equality.** -/
theorem flowEnergy_ohmCurrent (N : ResistorNetwork V) (φ : V → ℝ) :
    N.flowEnergy (N.ohmCurrent φ) = N.dirichletEnergy φ := by
  rw [flowEnergy_def, dirichletEnergy_eq_half_sum_sq]
  refine congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [resistance_def, ohmCurrent_apply]
  rcases eq_or_ne (N.conductance x y) 0 with h0 | hne
  · simp [h0]
  · field_simp [hne]

private lemma sum_sum_eq_zero_of_nonneg {f : V → V → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    (h0 : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, f x y = 0) (x y : V) : f x y = 0 := by
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ hf a b).mp (by linarith : ∑ a : V, ∑ b : V, f a b = 0) x
      (Finset.mem_univ x)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hf x b).mp hx y (Finset.mem_univ y)

/-- An oriented flow has zero flow energy iff it is identically zero. -/
theorem flowEnergy_eq_zero_iff {N : ResistorNetwork V} {θ : V → V → ℝ} (hθ : N.IsFlow θ) :
    N.flowEnergy θ = 0 ↔ θ = 0 := by
  refine ⟨fun h0 ↦ funext fun x ↦ funext fun y ↦ ?_, fun h0 ↦ by simp [flowEnergy_def, h0]⟩
  have hxy := sum_sum_eq_zero_of_nonneg
    (fun a b ↦ mul_nonneg (N.resistance_nonneg a b) (sq_nonneg _)) h0 x y
  rcases eq_or_lt_of_le (N.conductance_nonneg x y) with hc0 | hcpos
  · exact hθ.2 x y hc0.symm
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hxy).resolve_left (inv_pos.mpr hcpos).ne')

/-- A potential has zero Dirichlet energy iff it is constant on each connected component. -/
theorem dirichletEnergy_eq_zero_iff_forall_reachable (N : ResistorNetwork V) (φ : V → ℝ) :
    N.dirichletEnergy φ = 0 ↔ ∀ x y, N.supportGraph.Reachable x y → φ x = φ y := by
  refine ⟨fun h0 x y ⟨w⟩ ↦ ?_, fun hreach ↦ ?_⟩
  · rw [dirichletEnergy_eq_half_sum_sq] at h0
    have hadj : ∀ a b : V, N.supportGraph.Adj a b → φ a = φ b := fun a b hab ↦
      sub_eq_zero.mp <| sq_eq_zero_iff.mp <| (mul_eq_zero.mp <| sum_sum_eq_zero_of_nonneg
        (fun u v ↦ mul_nonneg (N.conductance_nonneg u v) (sq_nonneg _)) h0 a b).resolve_left
        (show 0 < N.conductance a b from hab).ne'
    induction w with
    | nil => rfl
    | cons h w' ih => exact (hadj _ _ h).trans (ih ⟨w'⟩)
  · rw [dirichletEnergy_eq_half_sum_sq]
    have hzero : ∀ x y : V, N.conductance x y * (φ x - φ y) ^ 2 = 0 := fun x y ↦ by
      rcases eq_or_lt_of_le (N.conductance_nonneg x y) with hc0 | hcpos
      · rw [← hc0, zero_mul]
      · rw [hreach x y (SimpleGraph.Adj.reachable hcpos), sub_self, zero_pow two_ne_zero, mul_zero]
    simp [hzero]

/-- A potential lies in `ker L_N` iff it is constant on each connected component. -/
theorem netCurrent_eq_zero_iff_forall_reachable (N : ResistorNetwork V) (φ : V → ℝ) :
    (∀ x, N.netCurrent φ x = 0) ↔ ∀ x y, N.supportGraph.Reachable x y → φ x = φ y := by
  rw [← N.dirichletEnergy_eq_zero_iff_forall_reachable]
  refine ⟨fun h ↦ by
      rw [dirichletEnergy_def, dirichletForm_eq_sum_mul_netCurrent]; simp_rw [h]; simp,
    fun h0 x ↦ by
      rw [netCurrent_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      rcases eq_or_lt_of_le (N.conductance_nonneg x y) with hc0 | hcpos
      · rw [← hc0, zero_mul]
      · rw [(N.dirichletEnergy_eq_zero_iff_forall_reachable φ).mp h0 x y
          (SimpleGraph.Adj.reachable hcpos), sub_self, mul_zero]⟩

/-- A potential has zero Dirichlet energy iff it is constant along every active edge. -/
theorem dirichletEnergy_eq_zero_iff_forall_adj (N : ResistorNetwork V) (φ : V → ℝ) :
    N.dirichletEnergy φ = 0 ↔ ∀ x y, 0 < N.conductance x y → φ x = φ y := by
  rw [N.dirichletEnergy_eq_zero_iff_forall_reachable]
  refine ⟨fun h x y hpos ↦ h x y (SimpleGraph.Adj.reachable hpos), fun h x y ⟨w⟩ ↦ ?_⟩
  induction w with
  | nil => rfl
  | cons hadj w' ih => exact (h _ _ hadj).trans (ih ⟨w'⟩)

/-- A potential lies in `ker L_N` iff it is constant along every active edge. -/
theorem netCurrent_eq_zero_iff_forall_adj (N : ResistorNetwork V) (φ : V → ℝ) :
    (∀ x, N.netCurrent φ x = 0) ↔ ∀ x y, 0 < N.conductance x y → φ x = φ y := by
  rw [N.netCurrent_eq_zero_iff_forall_reachable, ← N.dirichletEnergy_eq_zero_iff_forall_reachable,
    N.dirichletEnergy_eq_zero_iff_forall_adj]

/-- On a connected network, `ker L_N` consists precisely of the constant potentials. -/
theorem netCurrent_eq_zero_iff_const_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) (φ : V → ℝ) :
    (∀ x, N.netCurrent φ x = 0) ↔ ∃ c : ℝ, ∀ x, φ x = c := by
  rw [N.netCurrent_eq_zero_iff_forall_reachable]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ x y _ ↦ by rw [hc x, hc y]⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  exact ⟨φ v₀, fun x ↦ h x v₀ (hconn.preconnected x v₀)⟩

/-! ### 2. Existence, Uniqueness, and Thomson's Energy Minimization Principle -/

/-- **Fredholm solvability of Poisson's equation.** -/
theorem exists_netCurrent_eq_iff (N : ResistorNetwork V) (b : V → ℝ) :
    (∃ φ : V → ℝ, ∀ x, N.netCurrent φ x = b x) ↔
      ∀ ψ : V → ℝ, (∀ x, N.netCurrent ψ x = 0) → ∑ x : V, ψ x * b x = 0 := by
  let L := N.laplacianLin; let K := LinearMap.ker L
  let Φ : (V → ℝ) →ₗ[ℝ] Module.Dual ℝ K :=
    { toFun := fun v ↦
        { toFun := fun ψ ↦ ∑ x : V, ψ.val x * v x
          map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] }
      map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hle : LinearMap.range L ≤ LinearMap.ker Φ := by
    rintro _ ⟨φ, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨ψ, hψ⟩
    change ∑ x : V, ψ x * N.netCurrent φ x = 0; rw [N.sum_mul_netCurrent_comm]
    simp_rw [show ∀ x, N.netCurrent ψ x = 0 from fun x ↦ congrFun (LinearMap.mem_ker.mp hψ) x]; simp
  have hinj : Function.Injective (Φ.comp K.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨ψ, hψ⟩ hker
    have h0 : ∑ x : V, ψ x * ψ x = 0 := by
      simpa [Φ] using congrArg (fun f : Module.Dual ℝ K ↦ f ⟨ψ, hψ⟩) (LinearMap.mem_ker.mp hker)
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_self_nonneg (ψ y)).mp h0
    exact Subtype.ext (funext fun x ↦ mul_self_eq_zero.mp (hsq x (Finset.mem_univ x)))
  have hsurj : Function.Surjective Φ := fun f ↦
    let ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := K)).symm).mp hinj f
    ⟨v.val, hv⟩
  have heq : LinearMap.range L = LinearMap.ker Φ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := L.finrank_range_add_finrank_ker; have h2 := Φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq] at h2
    change Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ (LinearMap.ker Φ) = _ at h2; omega
  refine ⟨fun ⟨φ, hφ⟩ ψ hψ ↦ ?_, fun horth ↦ ?_⟩
  · have hker : b ∈ LinearMap.ker Φ := heq ▸ ⟨φ, funext hφ⟩
    simpa [Φ] using congrArg (fun f : Module.Dual ℝ K ↦
      f ⟨ψ, LinearMap.mem_ker.mpr (funext hψ)⟩) (LinearMap.mem_ker.mp hker)
  · have hbker : b ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]; ext ⟨ψ, hψ⟩
      exact horth ψ fun x ↦ congrFun (LinearMap.mem_ker.mp hψ) x
    obtain ⟨φ, hφ⟩ := heq.symm ▸ hbker; exact ⟨φ, fun x ↦ congrFun hφ x⟩

/-- A unit `s`-to-`t` equilibrium potential exists iff `s` and `t` are reachable. -/
theorem exists_isUnitPotential_iff_reachable (N : ResistorNetwork V) (s t : V) :
    (∃ φ : V → ℝ, N.IsUnitPotential s t φ) ↔ N.supportGraph.Reachable s t := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun hst ↦ (N.exists_netCurrent_eq_iff (unitDemand s t)).mpr fun ψ hψ ↦
    by rw [sum_mul_unitDemand, (N.netCurrent_eq_zero_iff_forall_reachable ψ).mp hψ s t hst,
      sub_self]⟩
  let ψ : V → ℝ := fun x ↦ @ite ℝ (N.supportGraph.Reachable s x) (Classical.propDecidable _) 1 0
  obtain ⟨hconst, hψs, hψ0⟩ := N.reachable_ind_const s
  have h0 := (N.exists_netCurrent_eq_iff (unitDemand s t)).mp ⟨φ, hφ⟩ ψ
    ((N.netCurrent_eq_zero_iff_forall_reachable ψ).mpr hconst)
  rw [sum_mul_unitDemand] at h0; by_contra hnr; linarith [hψ0 t hnr]

/-- A unit `s`-to-`t` flow exists iff `s` and `t` are reachable. -/
theorem exists_isUnitFlow_iff_reachable (N : ResistorNetwork V) (s t : V) :
    (∃ θ : V → V → ℝ, N.IsUnitFlow s t θ) ↔ N.supportGraph.Reachable s t := by
  refine ⟨fun ⟨θ, hθflow, hθdiv⟩ ↦ ?_, fun hst ↦
    let ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable s t).mpr hst
    ⟨N.ohmCurrent φ, hφ.isUnitFlow_ohmCurrent⟩⟩
  let ψ : V → ℝ := fun x ↦ @ite ℝ (N.supportGraph.Reachable s x) (Classical.propDecidable _) 1 0
  obtain ⟨hconst, hψs, hψ0⟩ := N.reachable_ind_const s
  have hterm : ∀ x y : V, θ x y * (ψ x - ψ y) = 0 := fun x y ↦ by
    rcases eq_or_lt_of_le (N.conductance_nonneg x y) with hc0 | hcpos
    · rw [hθflow.2 x y hc0.symm, zero_mul]
    · rw [show ψ x = ψ y from hconst x y (SimpleGraph.Adj.reachable hcpos), sub_self, mul_zero]
  have h0 := sum_mul_potential_diff_eq_sum_mul_flowDivergence hθflow.1 ψ
  simp only [hterm, Finset.sum_const_zero, mul_zero, hθdiv] at h0
  rw [sum_mul_unitDemand] at h0; by_contra hnr; linarith [hψ0 t hnr]

/-- Any two unit `s`-to-`t` equilibrium potentials agree up to a constant on each component. -/
theorem IsUnitPotential.potential_diff_eq {N : ResistorNetwork V} {s t : V} {φ₁ φ₂ : V → ℝ}
    (h₁ : N.IsUnitPotential s t φ₁) (h₂ : N.IsUnitPotential s t φ₂) {x y : V}
    (hxy : N.supportGraph.Reachable x y) : φ₁ x - φ₁ y = φ₂ x - φ₂ y := by
  have hdiff : ∀ w, N.netCurrent (φ₁ - φ₂) w = 0 := fun w ↦ by
    have hw := congrFun (N.laplacianLin.map_sub φ₁ φ₂) w
    simp only [laplacianLin_apply, Pi.sub_apply] at hw; rw [hw, h₁ w, h₂ w, sub_self]
  have heq := (N.netCurrent_eq_zero_iff_forall_reachable (φ₁ - φ₂)).mp hdiff x y hxy
  simp only [Pi.sub_apply] at heq; linarith

/-- Any two unit `s`-to-`t` equilibrium potentials induce the same Ohm current. -/
theorem IsUnitPotential.ohmCurrent_eq {N : ResistorNetwork V} {s t : V} {φ₁ φ₂ : V → ℝ}
    (h₁ : N.IsUnitPotential s t φ₁) (h₂ : N.IsUnitPotential s t φ₂) :
    N.ohmCurrent φ₁ = N.ohmCurrent φ₂ := by
  ext x y; simp only [ohmCurrent_apply]
  rcases eq_or_lt_of_le (N.conductance_nonneg x y) with hc0 | hcpos
  · simp [← hc0]
  · rw [h₁.potential_diff_eq h₂ (SimpleGraph.Adj.reachable hcpos)]

/-- On a connected network, any two unit `s`-to-`t` equilibrium potentials differ by a constant. -/
theorem IsUnitPotential.exists_add_const_of_connected {N : ResistorNetwork V} (hconn : N.Connected)
    {s t : V} {φ₁ φ₂ : V → ℝ} (h₁ : N.IsUnitPotential s t φ₁) (h₂ : N.IsUnitPotential s t φ₂) :
    ∃ c : ℝ, ∀ x, φ₁ x = φ₂ x + c :=
  ⟨φ₁ t - φ₂ t, fun x ↦ by linarith [h₁.potential_diff_eq h₂ (hconn.preconnected x t)]⟩

/-- On a connected network, there is a unique unit `s`-to-`t` equilibrium potential with `φ t = 0`.
-/
theorem existsUnique_isUnitPotential_grounded {N : ResistorNetwork V} (hconn : N.Connected)
    (s t : V) : ∃! φ : V → ℝ, N.IsUnitPotential s t φ ∧ φ t = 0 := by
  obtain ⟨φ₀, hφ₀⟩ := (N.exists_isUnitPotential_iff_reachable s t).mpr (hconn.preconnected s t)
  have hshift : N.IsUnitPotential s t (fun x ↦ φ₀ x - φ₀ t) := fun x ↦ by
    simpa [sub_eq_add_neg] using (N.netCurrent_add_const φ₀ (-φ₀ t) x).trans (hφ₀ x)
  exact ⟨fun x ↦ φ₀ x - φ₀ t, ⟨hshift, sub_self _⟩, fun ψ ⟨hψ, hψt⟩ ↦ funext fun x ↦ by
    linarith [hψ.potential_diff_eq hshift (hconn.preconnected x t)]⟩

/-- **Pythagorean energy decomposition (Thomson's identity).** -/
theorem flowEnergy_eq_add_of_isUnitPotential {N : ResistorNetwork V} {s t : V}
    {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) {θ : V → V → ℝ} (hθ : N.IsUnitFlow s t θ) :
    N.flowEnergy θ =
      N.flowEnergy (N.ohmCurrent φ) + N.flowEnergy (fun x y ↦ θ x y - N.ohmCurrent φ x y) := by
  let i := N.ohmCurrent φ; let η : V → V → ℝ := fun x y ↦ θ x y - i x y
  have hηflow : N.IsFlow η := hθ.1.sub (N.isFlow_ohmCurrent φ)
  have hηdiv : ∀ x, flowDivergence η x = 0 := fun x ↦ by
    simp only [flowDivergence_apply, η, Finset.sum_sub_distrib]
    change flowDivergence θ x - N.netCurrent φ x = 0; rw [hθ.2 x, hφ x, sub_self]
  have hcross_term : ∀ x y : V, N.resistance x y * i x y * η x y = η x y * (φ x - φ y) :=
    fun x y ↦ by
      rw [resistance_def]; rcases eq_or_ne (N.conductance x y) 0 with hc0 | hcne
      · simp [η, hηflow.2 x y hc0]
      · simp only [i, ohmCurrent_apply]; field_simp [hcne]
  have hcross : ∑ x : V, ∑ y : V, N.resistance x y * i x y * η x y = 0 := by
    have ht := sum_mul_potential_diff_eq_sum_mul_flowDivergence hηflow.1 φ
    simp only [hηdiv, mul_zero, Finset.sum_const_zero] at ht
    simpa only [hcross_term] using show ∑ x : V, ∑ y : V, η x y * (φ x - φ y) = 0 by linarith
  have hexp : ∀ x y : V, N.resistance x y * (θ x y) ^ 2 = N.resistance x y * (i x y) ^ 2 +
      2 * (N.resistance x y * i x y * η x y) + N.resistance x y * (η x y) ^ 2 := fun x y ↦ by
    rw [show θ x y = i x y + η x y by simp [η]]; ring
  rw [flowEnergy_def, flowEnergy_def, flowEnergy_def]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hcross]; ring

/-- **Thomson's energy minimization principle.** -/
theorem flowEnergy_ohmCurrent_le {N : ResistorNetwork V} {s t : V}
    {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) {θ : V → V → ℝ} (hθ : N.IsUnitFlow s t θ) :
    N.flowEnergy (N.ohmCurrent φ) ≤ N.flowEnergy θ := by
  rw [flowEnergy_eq_add_of_isUnitPotential hφ hθ]
  linarith [N.flowEnergy_nonneg (fun x y ↦ θ x y - N.ohmCurrent φ x y)]

/-- **Thomson's principle in Dirichlet-energy form.** -/
theorem dirichletEnergy_le_flowEnergy {N : ResistorNetwork V} {s t : V}
    {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) {θ : V → V → ℝ} (hθ : N.IsUnitFlow s t θ) :
    N.dirichletEnergy φ ≤ N.flowEnergy θ := by
  rw [← N.flowEnergy_ohmCurrent]
  exact flowEnergy_ohmCurrent_le hφ hθ

/-- **Strict uniqueness in Thomson's principle.** -/
theorem flowEnergy_eq_ohmCurrent_iff {N : ResistorNetwork V} {s t : V}
    {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) {θ : V → V → ℝ} (hθ : N.IsUnitFlow s t θ) :
    N.flowEnergy θ = N.flowEnergy (N.ohmCurrent φ) ↔ θ = N.ohmCurrent φ := by
  rw [flowEnergy_eq_add_of_isUnitPotential hφ hθ, add_eq_left,
    flowEnergy_eq_zero_iff (hθ.1.sub (N.isFlow_ohmCurrent φ))]
  exact ⟨fun h ↦ funext fun x ↦ funext fun y ↦ by
      have hxy := congrFun (congrFun h x) y; dsimp only [Pi.zero_apply] at hxy; linarith,
    fun h ↦ funext fun x ↦ funext fun y ↦ by simp [h]⟩

/-- The equilibrium flow energy equals `φ s - φ t`. -/
theorem flowEnergy_ohmCurrent_eq_potential_diff {N : ResistorNetwork V} {s t : V}
    {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) : N.flowEnergy (N.ohmCurrent φ) = φ s - φ t := by
  rw [flowEnergy_ohmCurrent, dirichletEnergy_def, dirichletForm_eq_sum_mul_netCurrent]
  have hnet : ∀ x, N.netCurrent φ x = unitDemand s t x := hφ
  simp_rw [hnet]; exact sum_mul_unitDemand φ s t

/-! ### 3. Effective Resistance, Dirichlet Duality, Rayleigh Monotonicity, and Foster's Theorem -/

/-- Effective resistance `R_eff(N; s, t)` via Thomson's infimum over unit `s`-to-`t` flows. -/
noncomputable def effectiveResistance (N : ResistorNetwork V) (s t : V) : ℝ :=
  sInf (N.flowEnergy '' {θ | N.IsUnitFlow s t θ})

theorem effectiveResistance_def (N : ResistorNetwork V) (s t : V) :
    N.effectiveResistance s t = sInf (N.flowEnergy '' {θ | N.IsUnitFlow s t θ}) := rfl

/-- Effective conductance `C_eff(N; s, t)` via Dirichlet's infimum. -/
noncomputable def effectiveConductance (N : ResistorNetwork V) (s t : V) : ℝ :=
  sInf (N.dirichletEnergy '' {f : V → ℝ | f s = 1 ∧ f t = 0})

theorem effectiveConductance_def (N : ResistorNetwork V) (s t : V) :
    N.effectiveConductance s t = sInf (N.dirichletEnergy '' {f : V → ℝ | f s = 1 ∧ f t = 0}) := rfl

/-- Every unit `s`-to-`t` flow upper-bounds `N.effectiveResistance s t`. -/
theorem effectiveResistance_le_flowEnergy {N : ResistorNetwork V} {s t : V} {θ : V → V → ℝ}
    (hθ : N.IsUnitFlow s t θ) : N.effectiveResistance s t ≤ N.flowEnergy θ :=
  csInf_le ⟨0, by rintro _ ⟨η, -, rfl⟩; exact N.flowEnergy_nonneg η⟩ ⟨θ, hθ, rfl⟩

/-- Any unit `s`-to-`t` equilibrium potential computes `N.effectiveResistance s t = φ s - φ t`. -/
theorem effectiveResistance_eq_of_isUnitPotential {N : ResistorNetwork V} {s t : V}
    {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) : N.effectiveResistance s t = φ s - φ t := by
  rw [← flowEnergy_ohmCurrent_eq_potential_diff hφ]
  refine le_antisymm (effectiveResistance_le_flowEnergy hφ.isUnitFlow_ohmCurrent)
    (le_csInf ⟨_, _, hφ.isUnitFlow_ohmCurrent, rfl⟩ ?_)
  rintro _ ⟨θ, hθ, rfl⟩; exact flowEnergy_ohmCurrent_le hφ hθ

/-- Effective resistance is always nonnegative. -/
theorem effectiveResistance_nonneg (N : ResistorNetwork V) (s t : V) :
    0 ≤ N.effectiveResistance s t := by
  by_cases hne : ({θ | N.IsUnitFlow s t θ} : Set (V → V → ℝ)).Nonempty
  · exact le_csInf (hne.image _) (by rintro _ ⟨θ, -, rfl⟩; exact N.flowEnergy_nonneg θ)
  · rw [effectiveResistance_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
      Real.sInf_empty]

@[simp, grind =]
theorem effectiveResistance_self (N : ResistorNetwork V) (s : V) :
    N.effectiveResistance s s = 0 := by
  have hφ : N.IsUnitPotential s s (fun _ ↦ 0) := fun x ↦ by simp
  rw [effectiveResistance_eq_of_isUnitPotential hφ, sub_self]

/-- Effective resistance is symmetric in `s` and `t`. -/
theorem effectiveResistance_symm (N : ResistorNetwork V) (s t : V) :
    N.effectiveResistance s t = N.effectiveResistance t s := by
  have hmap : ∀ (a b : V) (θ : V → V → ℝ), N.IsUnitFlow a b θ →
      N.IsUnitFlow b a (fun x y ↦ -θ x y) ∧ N.flowEnergy (fun x y ↦ -θ x y) = N.flowEnergy θ :=
    fun a b θ ⟨hflow, hdiv⟩ ↦ ⟨⟨hflow.neg, fun x ↦ by
        rw [flowDivergence_apply, Finset.sum_neg_distrib, ← flowDivergence_apply, hdiv x]
        classical simp [unitDemand_def]⟩, by simp [flowEnergy_def]⟩
  have himg : N.flowEnergy '' {θ | N.IsUnitFlow s t θ} = N.flowEnergy '' {θ | N.IsUnitFlow t s θ} :=
    Set.ext fun _ ↦
      ⟨fun ⟨θ, hθ, hr⟩ ↦ ⟨fun x y ↦ -θ x y, (hmap s t θ hθ).1, (hmap s t θ hθ).2.trans hr⟩,
       fun ⟨θ, hθ, hr⟩ ↦ ⟨fun x y ↦ -θ x y, (hmap t s θ hθ).1, (hmap t s θ hθ).2.trans hr⟩⟩
  rw [effectiveResistance_def, effectiveResistance_def, himg]

/-- Effective resistance between distinct reachable vertices is strictly positive. -/
theorem effectiveResistance_pos_of_ne_of_reachable {N : ResistorNetwork V} {s t : V}
    (hst : s ≠ t) (hreach : N.supportGraph.Reachable s t) : 0 < N.effectiveResistance s t := by
  obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable s t).mpr hreach
  rcases eq_or_lt_of_le (N.effectiveResistance_nonneg s t) with h0 | hpos
  · exfalso
    have hE0 : N.dirichletEnergy φ = 0 := by
      rw [← N.flowEnergy_ohmCurrent, flowEnergy_ohmCurrent_eq_potential_diff hφ,
        ← effectiveResistance_eq_of_isUnitPotential hφ, ← h0]
    have hL0 := (N.netCurrent_eq_zero_iff_forall_reachable φ).mpr
      ((N.dirichletEnergy_eq_zero_iff_forall_reachable φ).mp hE0)
    linarith [hL0 s, (hφ s).trans (unitDemand_apply_left hst)]
  · exact hpos

/-- **Dirichlet duality.** `R_eff(N; s, t) * C_eff(N; s, t) = 1` for distinct reachable `s, t`. -/
theorem effectiveResistance_mul_effectiveConductance {N : ResistorNetwork V} {s t : V}
    (hst : s ≠ t) (hreach : N.supportGraph.Reachable s t) :
    N.effectiveResistance s t * N.effectiveConductance s t = 1 := by
  obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable s t).mpr hreach
  set r := N.effectiveResistance s t
  have hrpos : 0 < r := effectiveResistance_pos_of_ne_of_reachable hst hreach
  have hr_eq : r = φ s - φ t := effectiveResistance_eq_of_isUnitPotential hφ
  let h : V → ℝ := fun x ↦ (φ x - φ t) / r
  have hh_mem : h ∈ {f : V → ℝ | f s = 1 ∧ f t = 0} :=
    ⟨by simp [h, ← hr_eq, hrpos.ne'], by simp [h]⟩
  have hh_net : ∀ x, N.netCurrent h x = r⁻¹ * unitDemand s t x := fun x ↦ by
    have hsm := congrFun (N.laplacianLin.map_smul r⁻¹ (fun y ↦ φ y + (-φ t))) x
    simp only [laplacianLin_apply, Pi.smul_apply, smul_eq_mul] at hsm
    rw [show h = r⁻¹ • (fun y ↦ φ y + (-φ t)) from
      funext fun y ↦ by simp [h, div_eq_inv_mul, sub_eq_add_neg], hsm, N.netCurrent_add_const, hφ x]
  have hh_energy : N.dirichletEnergy h = r⁻¹ := by
    rw [dirichletEnergy_def, dirichletForm_eq_sum_mul_netCurrent]
    simp_rw [hh_net, show ∀ x, h x * (r⁻¹ * unitDemand s t x) = r⁻¹ * (h x * unitDemand s t x)
      from fun _ ↦ by ring, ← Finset.mul_sum, sum_mul_unitDemand, hh_mem.1, hh_mem.2]; ring
  have hmin : ∀ f ∈ {f : V → ℝ | f s = 1 ∧ f t = 0}, N.dirichletEnergy h ≤ N.dirichletEnergy f := by
    intro f ⟨hfs, hft⟩; let η : V → ℝ := fun x ↦ f x - h x
    have horth : N.dirichletForm η h = 0 := by
      rw [dirichletForm_eq_sum_mul_netCurrent]
      refine Finset.sum_eq_zero fun x _ ↦ ?_; rw [hh_net x]
      by_cases hxs : x = s
      · subst hxs; simp [η, hfs, hh_mem.1]
      · by_cases hxt : x = t
        · subst hxt; simp [η, hft, hh_mem.2]
        · rw [unitDemand_apply_of_ne hxs hxt, mul_zero, mul_zero]
    have hterm : ∀ x y : V, N.conductance x y * (f x - f y) ^ 2 =
        N.conductance x y * (h x - h y) ^ 2 +
          2 * (N.conductance x y * (η x - η y) * (h x - h y)) +
          N.conductance x y * (η x - η y) ^ 2 :=
      fun x y ↦ by rw [show f x = h x + η x by simp [η], show f y = h y + η y by simp [η]]; ring
    have hexp : N.dirichletEnergy f =
        N.dirichletEnergy h + 2 * N.dirichletForm η h + N.dirichletEnergy η := by
      rw [dirichletEnergy_eq_half_sum_sq, dirichletEnergy_eq_half_sum_sq,
        dirichletEnergy_eq_half_sum_sq, dirichletForm_def]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hexp, horth]; linarith [N.dirichletEnergy_nonneg η]
  have hC : N.effectiveConductance s t = r⁻¹ := by
    rw [effectiveConductance_def, ← hh_energy]
    exact le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨f, -, rfl⟩; exact N.dirichletEnergy_nonneg f⟩ ⟨h, hh_mem, rfl⟩)
      (le_csInf ⟨_, _, hh_mem, rfl⟩ fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hmin f hf)
  rw [hC, mul_inv_cancel₀ hrpos.ne']

/-- Scaling conductances by `a > 0` scales effective resistance by `a⁻¹`. -/
theorem effectiveResistance_scale {N : ResistorNetwork V} {a : ℝ} (ha : 0 < a) (s t : V) :
    (N.scale a ha.le).effectiveResistance s t = a⁻¹ * N.effectiveResistance s t := by
  have hflow : ∀ θ, (N.scale a ha.le).IsUnitFlow s t θ ↔ N.IsUnitFlow s t θ := fun θ ↦ by
    simp only [isUnitFlow_def, isFlow_iff, scale_conductance, mul_eq_zero, ha.ne', false_or]
  have henergy : ∀ θ, (N.scale a ha.le).flowEnergy θ = a⁻¹ * N.flowEnergy θ := fun θ ↦ by
    rw [flowEnergy_def, flowEnergy_def, ← mul_assoc, mul_comm a⁻¹, mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [resistance_def]; ring
  have himg : (N.scale a ha.le).flowEnergy '' {θ | (N.scale a ha.le).IsUnitFlow s t θ} =
      a⁻¹ • (N.flowEnergy '' {θ | N.IsUnitFlow s t θ}) := by
    ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred, hflow, henergy]
    exact ⟨fun ⟨θ, hθ, hr⟩ ↦ ⟨N.flowEnergy θ, ⟨θ, hθ, rfl⟩, hr⟩,
      fun ⟨_, ⟨θ, hθ, rfl⟩, hr⟩ ↦ ⟨θ, hθ, hr⟩⟩
  rw [effectiveResistance_def, effectiveResistance_def, himg,
    Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]

/-- **Rayleigh's monotonicity law.** -/
theorem effectiveResistance_anti_of_le {N₁ N₂ : ResistorNetwork V}
    (hle : ∀ x y, N₁.conductance x y ≤ N₂.conductance x y) {s t : V}
    (hreach : N₁.supportGraph.Reachable s t) :
    N₂.effectiveResistance s t ≤ N₁.effectiveResistance s t := by
  obtain ⟨θ₀, hθ₀⟩ := (N₁.exists_isUnitFlow_iff_reachable s t).mpr hreach
  refine le_csInf ⟨_, _, hθ₀, rfl⟩ ?_; rintro _ ⟨θ, hθ, rfl⟩
  have hθ₂ : N₂.IsUnitFlow s t θ :=
    ⟨⟨hθ.1.1, fun x y hc2 ↦ hθ.1.2 x y (le_antisymm (by linarith [hle x y])
      (N₁.conductance_nonneg x y))⟩, hθ.2⟩
  refine (effectiveResistance_le_flowEnergy hθ₂).trans ?_; rw [flowEnergy_def, flowEnergy_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
    (by positivity)
  rcases eq_or_lt_of_le (N₁.conductance_nonneg x y) with hc1 | hc1pos
  · rw [hθ.1.2 x y hc1.symm]; simp
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hc1pos (hle x y)) (sq_nonneg _)

/-- **Isomorphism invariance.** -/
theorem effectiveResistance_map [Fintype W] (e : V ≃ W) (N : ResistorNetwork V) (s t : V) :
    (N.map e).effectiveResistance (e s) (e t) = N.effectiveResistance s t := by
  let push : (V → V → ℝ) → (W → W → ℝ) := fun θ x y ↦ θ (e.symm x) (e.symm y)
  let pull : (W → W → ℝ) → (V → V → ℝ) := fun η x y ↦ η (e x) (e y)
  have hpf : ∀ θ, N.IsUnitFlow s t θ → (N.map e).IsUnitFlow (e s) (e t) (push θ) :=
    fun θ ⟨⟨hs, hu⟩, hd⟩ ↦ ⟨⟨fun _ _ ↦ hs _ _, fun _ _ hc ↦ hu _ _ hc⟩, fun x ↦ by
      rw [flowDivergence_apply, Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl, ← flowDivergence_apply,
        hd (e.symm x)]; classical simp only [unitDemand_def, e.symm_apply_eq]⟩
  have hqf : ∀ η, (N.map e).IsUnitFlow (e s) (e t) η → N.IsUnitFlow s t (pull η) :=
    fun η ⟨⟨hs, hu⟩, hd⟩ ↦ ⟨⟨fun _ _ ↦ hs _ _, fun x y hc ↦ hu (e x) (e y) (by simpa using hc)⟩,
      fun x ↦ by
        rw [flowDivergence_apply, Fintype.sum_equiv e _ _ fun _ ↦ rfl, ← flowDivergence_apply,
          hd (e x)]; classical simp only [unitDemand_def, e.injective.eq_iff]⟩
  have hpe : ∀ θ, (N.map e).flowEnergy (push θ) = N.flowEnergy θ := fun θ ↦
    congrArg ((1 / 2 : ℝ) * ·) <| Fintype.sum_equiv e.symm _ _ fun _ ↦
      Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp [resistance_def, push]
  have hqe : ∀ η, N.flowEnergy (pull η) = (N.map e).flowEnergy η := fun η ↦
    congrArg ((1 / 2 : ℝ) * ·) <| Fintype.sum_equiv e _ _ fun _ ↦
      Fintype.sum_equiv e _ _ fun _ ↦ by simp [resistance_def, pull]
  have himg : (N.map e).flowEnergy '' {η | (N.map e).IsUnitFlow (e s) (e t) η} =
      N.flowEnergy '' {θ | N.IsUnitFlow s t θ} := Set.ext fun _ ↦
    ⟨fun ⟨η, hη, hr⟩ ↦ ⟨pull η, hqf η hη, (hqe η).trans hr⟩,
     fun ⟨θ, hθ, hr⟩ ↦ ⟨push θ, hpf θ hθ, (hpe θ).trans hr⟩⟩
  rw [effectiveResistance_def, effectiveResistance_def, himg]

/-- **Symmetry reduction.** Automorphisms fixing `s` and `t` fix unit equilibrium potentials. -/
theorem IsUnitPotential.comp_aut_eq {N : ResistorNetwork V} (hconn : N.Connected)
    {s t : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) (σ : V ≃ V)
    (hσ : ∀ x y, N.conductance (σ x) (σ y) = N.conductance x y)
    (hs : σ s = s) (ht : σ t = t) (x : V) : φ (σ x) = φ x := by
  have hφ' : N.IsUnitPotential s t (fun y ↦ φ (σ y)) := fun y ↦ by
    rw [netCurrent_apply, Fintype.sum_equiv σ _ (fun z ↦ N.conductance (σ y) z * (φ (σ y) - φ z))
      fun z ↦ by rw [hσ], ← netCurrent_apply, hφ (σ y)]
    have hys : σ y = s ↔ y = s := ⟨fun h ↦ σ.injective (h.trans hs.symm), fun h ↦ by rw [h, hs]⟩
    have hyt : σ y = t ↔ y = t := ⟨fun h ↦ σ.injective (h.trans ht.symm), fun h ↦ by rw [h, ht]⟩
    classical simp only [unitDemand_def, hys, hyt]
  have hdiff := hφ'.potential_diff_eq hφ (hconn.preconnected x t); rw [ht] at hdiff; linarith

/-- **Foster's first theorem.** -/
theorem foster_first_theorem {N : ResistorNetwork V} (hconn : N.Connected) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * N.effectiveResistance x y =
      (Fintype.card V : ℝ) - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  set n : ℝ := (Fintype.card V : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hex_g : ∀ u : V, ∃ g : V → ℝ,
      (∀ x, N.netCurrent g x = (if x = u then 1 else 0) - n⁻¹) ∧ ∑ x : V, g x = 0 := by
    intro u; let b : V → ℝ := fun x ↦ (if x = u then 1 else 0) - n⁻¹
    obtain ⟨g₀, hg₀⟩ := (N.exists_netCurrent_eq_iff b).mpr fun ψ hψ ↦ by
      have hc : ∀ x, ψ x = ψ u := fun x ↦
        (N.netCurrent_eq_zero_iff_forall_reachable ψ).mp hψ x u (hconn.preconnected x u)
      simp_rw [hc, ← Finset.mul_sum]
      rw [show ∑ x : V, b x = 0 by simp [b, Finset.sum_sub_distrib, n, hn_pos.ne'], mul_zero]
    let avg : ℝ := n⁻¹ * ∑ x : V, g₀ x
    refine ⟨fun x ↦ g₀ x - avg, fun x ↦
      (show N.netCurrent (fun y ↦ g₀ y - avg) x = N.netCurrent g₀ x by
        simpa only [sub_eq_add_neg] using N.netCurrent_add_const g₀ (-avg) x).trans (hg₀ x), ?_⟩
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
    change (∑ x : V, g₀ x) - n * (n⁻¹ * ∑ x : V, g₀ x) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, sub_self]
  choose g hg_net hg_sum using hex_g
  have hg_symm : ∀ u v : V, g u v = g v u := fun u v ↦ by
    have hp : ∀ a b : V, ∑ x : V, g a x * N.netCurrent (g b) x = g a b := fun a b ↦ by
      simp only [hg_net b, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hg_sum a, zero_mul,
        sub_zero]
    rw [← hp u v, ← hp v u, N.sum_mul_netCurrent_comm]
  have hReff : ∀ x y : V, N.effectiveResistance x y = g x x + g y y - 2 * g x y := fun x y ↦ by
    have hφ : N.IsUnitPotential x y (fun w ↦ g x w - g y w) := fun w ↦ by
      have hsub := congrFun (N.laplacianLin.map_sub (g x) (g y)) w
      simp only [laplacianLin_apply, Pi.sub_apply] at hsub
      change N.netCurrent (g x - g y) w = unitDemand x y w
      rw [hsub, hg_net x w, hg_net y w, unitDemand_def]; ring
    rw [effectiveResistance_eq_of_isUnitPotential hφ, hg_symm y x]; ring
  simp_rw [hReff]
  have hsym : ∑ x : V, ∑ y : V, N.conductance x y * g y y =
      ∑ x : V, ∑ y : V, N.conductance x y * g x x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [N.conductance_symm]
  have hsplit : ∑ x : V, ∑ y : V, N.conductance x y * (g x x + g y y - 2 * g x y) =
      2 * ∑ x : V, N.netCurrent (g x) x := by
    have h1 : ∀ x y : V, N.conductance x y * (g x x + g y y - 2 * g x y) =
        N.conductance x y * g x x + N.conductance x y * g y y - 2 * (N.conductance x y * g x y) :=
      fun _ _ ↦ by ring
    have h2 : ∑ x : V, N.netCurrent (g x) x = (∑ x : V, ∑ y : V, N.conductance x y * g x x) -
        ∑ x : V, ∑ y : V, N.conductance x y * g x y := by
      simp_rw [netCurrent_apply, mul_sub, Finset.sum_sub_distrib]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsym, h2]; ring
  have hdiag : ∑ x : V, N.netCurrent (g x) x = n - 1 := by
    simp only [hg_net, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change n - n * n⁻¹ = n - 1; rw [mul_inv_cancel₀ hn_pos.ne']
  rw [hsplit, hdiag]; ring

end ResistorNetwork

end ElectricalNetwork

/-! ### 4. Simple-Graph Resistor Networks, Edge-Transitivity, and Foster Corollaries -/

namespace SimpleGraph

open ElectricalNetwork

variable {V W : Type*}

/-- Uniform resistor network of `G` with edge resistance `R` (conductance `R⁻¹` when `0 < R`). -/
noncomputable def resistorNetwork (G : SimpleGraph V) (R : ℝ) : ResistorNetwork V where
  conductance x y := @ite ℝ (G.Adj x y ∧ 0 < R) (Classical.propDecidable _) R⁻¹ 0
  conductance_nonneg x y := by
    classical split_ifs with h
    · exact inv_nonneg.mpr h.2.le
    · exact le_rfl
  conductance_symm x y := by
    by_cases h : G.Adj x y ∧ 0 < R
    · have h' : G.Adj y x ∧ 0 < R := ⟨h.1.symm, h.2⟩
      simp [h, h']
    · have h' : ¬ (G.Adj y x ∧ 0 < R) := fun ⟨ha, hr⟩ ↦ h ⟨ha.symm, hr⟩
      simp [h, h']
  conductance_self x := by classical simp

theorem resistorNetwork_conductance (G : SimpleGraph V) (R : ℝ) (x y : V) :
    (G.resistorNetwork R).conductance x y =
      @ite ℝ (G.Adj x y ∧ 0 < R) (Classical.propDecidable _) R⁻¹ 0 := rfl

@[simp, grind =]
theorem resistorNetwork_conductance_of_adj {G : SimpleGraph V} {R : ℝ} (hR : 0 < R)
    {x y : V} (h : G.Adj x y) : (G.resistorNetwork R).conductance x y = R⁻¹ := by
  classical simp [resistorNetwork_conductance, h, hR]

@[simp, grind =]
theorem resistorNetwork_conductance_of_not_adj {G : SimpleGraph V} (R : ℝ)
    {x y : V} (h : ¬ G.Adj x y) : (G.resistorNetwork R).conductance x y = 0 := by
  classical simp [resistorNetwork_conductance, h]

/-- For `0 < R`, `(G.resistorNetwork R).supportGraph = G`. -/
theorem resistorNetwork_supportGraph_of_pos (G : SimpleGraph V) {R : ℝ} (hR : 0 < R) :
    (G.resistorNetwork R).supportGraph = G := by
  ext x y; rw [ResistorNetwork.supportGraph_adj]
  by_cases h : G.Adj x y
  · rw [resistorNetwork_conductance_of_adj hR h]; exact iff_of_true (inv_pos.mpr hR) h
  · rw [resistorNetwork_conductance_of_not_adj R h]; exact iff_of_false (lt_irrefl 0) h

/-- For `0 < R`, `(G.resistorNetwork R).Connected ↔ G.Connected`. -/
theorem resistorNetwork_connected_iff_of_pos (G : SimpleGraph V) {R : ℝ} (hR : 0 < R) :
    (G.resistorNetwork R).Connected ↔ G.Connected := by
  rw [ResistorNetwork.connected_iff, resistorNetwork_supportGraph_of_pos G hR]

/-- Effective resistance between `s` and `t` in `G` with uniform edge resistance `R`. -/
noncomputable def effectiveResistance [Fintype V] (G : SimpleGraph V) (R : ℝ) (s t : V) : ℝ :=
  (G.resistorNetwork R).effectiveResistance s t

theorem effectiveResistance_def [Fintype V] (G : SimpleGraph V) (R : ℝ) (s t : V) :
    G.effectiveResistance R s t = (G.resistorNetwork R).effectiveResistance s t := rfl

/-- Uniform resistance scaling: for `0 < R`, `R_eff(G, R; s, t) = R * R_eff(G, 1; s, t)`. -/
theorem effectiveResistance_scale_of_pos [Fintype V] (G : SimpleGraph V) {R : ℝ} (hR : 0 < R)
    (s t : V) : G.effectiveResistance R s t = R * G.effectiveResistance 1 s t := by
  have heq : G.resistorNetwork R = (G.resistorNetwork 1).scale R⁻¹ (inv_nonneg.mpr hR.le) := by
    ext x y; rw [ResistorNetwork.scale_conductance]; by_cases h : G.Adj x y <;> simp [h, hR]
  rw [effectiveResistance_def, heq,
    ResistorNetwork.effectiveResistance_scale (inv_pos.mpr hR), inv_inv, ← effectiveResistance_def]

/-- **Isomorphism invariance for simple-graph effective resistance.** -/
theorem effectiveResistance_map_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : ℝ) (s t : V) :
    H.effectiveResistance R (e s) (e t) = G.effectiveResistance R s t := by
  have hmap : H.resistorNetwork R = (G.resistorNetwork R).map e.toEquiv := by
    ext x y; rw [ResistorNetwork.map_conductance, resistorNetwork_conductance,
      resistorNetwork_conductance]
    by_cases h : H.Adj x y ∧ 0 < R
    · have h' : G.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) ∧ 0 < R :=
        ⟨e.symm.map_rel_iff.mpr h.1, h.2⟩
      simp [h, h']
    · have h' : ¬ (G.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) ∧ 0 < R) :=
        fun ⟨ha, hr⟩ ↦ h ⟨e.symm.map_rel_iff.mp ha, hr⟩
      simp [h, h']
  rw [effectiveResistance_def, effectiveResistance_def, hmap]
  exact ResistorNetwork.effectiveResistance_map e.toEquiv (G.resistorNetwork R) s t

/-- **Rayleigh monotonicity for simple graphs.** -/
theorem effectiveResistance_anti_of_le [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    {R : ℝ} (hR : 0 < R) {s t : V} (hreach : G.Reachable s t) :
    H.effectiveResistance R s t ≤ G.effectiveResistance R s t := by
  rw [effectiveResistance_def, effectiveResistance_def]
  refine ResistorNetwork.effectiveResistance_anti_of_le (fun x y ↦ ?_)
    (by rwa [resistorNetwork_supportGraph_of_pos G hR])
  by_cases h : G.Adj x y
  · rw [resistorNetwork_conductance_of_adj hR h, resistorNetwork_conductance_of_adj hR (hle h)]
  · rw [resistorNetwork_conductance_of_not_adj R h]
    exact (H.resistorNetwork R).conductance_nonneg x y

/-- **Foster's formula for connected edge-transitive simple graphs.** -/
theorem IsEdgeTransitive.effectiveResistance_eq [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (het : G.IsEdgeTransitive) {R : ℝ} (hR : 0 < R)
    {u v : V} (huv : G.Adj u v) :
    G.effectiveResistance R u v = ((Fintype.card V : ℝ) - 1) / (G.edgeSet.ncard : ℝ) * R := by
  classical
  have hconst : ∀ x y : V, G.Adj x y →
      G.effectiveResistance R x y = G.effectiveResistance R u v := fun x y hxy ↦ by
    obtain ⟨σ, hσ⟩ := isEdgeTransitive_iff.mp het s(u, v) huv s(x, y) hxy
    have h1 := effectiveResistance_map_iso σ R u v
    rw [Sym2.map_mk] at hσ
    rcases Sym2.eq_iff.mp hσ with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
    · rwa [hux, hvy] at h1
    · rw [huy, hvx] at h1
      rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_symm,
        ← effectiveResistance_def, h1]
  have hfoster := ResistorNetwork.foster_first_theorem
    ((G.resistorNetwork_connected_iff_of_pos hR).mpr hconn)
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
  have hterm : ∀ x y : V,
      (G.resistorNetwork R).conductance x y * (G.resistorNetwork R).effectiveResistance x y =
        (if G.Adj x y then (1 : ℝ) else 0) * (R⁻¹ * G.effectiveResistance R u v) := fun x y ↦ by
    by_cases h : G.Adj x y
    · simp [h, resistorNetwork_conductance_of_adj hR h, ← effectiveResistance_def, hconst x y h]
    · simp [h]
  have hdeg : ∀ x : V, (∑ y : V, if G.Adj x y then (1 : ℝ) else 0) = (G.degree x : ℝ) := fun x ↦ by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hsum : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      (G.resistorNetwork R).conductance x y * (G.resistorNetwork R).effectiveResistance x y =
      (G.edgeSet.ncard : ℝ) * R⁻¹ * G.effectiveResistance R u v := by
    simp_rw [hterm, ← Finset.sum_mul, hdeg, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
      hcard]
    push_cast; ring
  rw [hsum] at hfoster
  have hneE : (G.edgeSet.ncard : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (hcard ▸ Finset.card_pos.mpr ⟨s(u, v), mem_edgeFinset.mpr huv⟩)).ne'
  have hneR : R ≠ 0 := hR.ne'
  have hmul := congrArg (· * R) hfoster; field_simp [hneE, hneR] at hmul ⊢; linarith

/-- **Foster's formula for connected edge-transitive `d`-regular graphs.** -/
theorem IsEdgeTransitive.effectiveResistance_eq_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (het : G.IsEdgeTransitive)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {R : ℝ} (hR : 0 < R) {u v : V} (huv : G.Adj u v) :
    G.effectiveResistance R u v =
      2 * ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) * (d : ℝ)) * R := by
  rw [het.effectiveResistance_eq hconn hR huv]
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ x : V, G.degree x = Fintype.card V * d := by simp [hreg.degree_eq]
  have h3 : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
  rw [h2, h3] at h1
  have h4 : (Fintype.card V : ℝ) * (d : ℝ) = 2 * (G.edgeSet.ncard : ℝ) := by exact_mod_cast h1
  rw [show (G.edgeSet.ncard : ℝ) = ((Fintype.card V : ℝ) * (d : ℝ)) / 2 by linarith]; ring

/-! ### 5. Nontrivial Separation and Predicate Witnesses -/

private lemma fin3_eq_one {x : Fin 3} (h0 : x ≠ 0) (h2 : x ≠ 2) : x = 1 :=
  Fin.ext (by have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h2; omega)

/-- On `pathGraph 3` with edge resistance `R > 0`, `R_eff(0, 2) = 2 * R`. -/
theorem effectiveResistance_pathGraph_three {R : ℝ} (hR : 0 < R) :
    (pathGraph 3).effectiveResistance R 0 2 = 2 * R := by
  let φ : Fin 3 → ℝ := fun | 0 => 2 * R | 1 => R | 2 => 0
  have hφ : ((pathGraph 3).resistorNetwork R).IsUnitPotential 0 2 φ := by
    rw [ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide : (0 : Fin 3) ≠ 2)]
    have h01 : (pathGraph 3).Adj 0 1 := by decide
    have h12 : (pathGraph 3).Adj 1 2 := by decide
    have h02 : ¬ (pathGraph 3).Adj 0 2 := by decide
    have hneR : R ≠ 0 := hR.ne'
    refine ⟨?_, ?_, fun x hx0 hx2 ↦ ?_⟩
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
        resistorNetwork_conductance_of_not_adj R ((pathGraph 3).loopless.irrefl 0),
        resistorNetwork_conductance_of_adj hR h01, resistorNetwork_conductance_of_not_adj R h02]
      field_simp [hneR]; ring
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
        resistorNetwork_conductance_of_not_adj R fun h ↦ h02 h.symm,
        resistorNetwork_conductance_of_adj hR h12.symm,
        resistorNetwork_conductance_of_not_adj R ((pathGraph 3).loopless.irrefl 2)]
      field_simp [hneR]; ring
    · rw [fin3_eq_one hx0 hx2]
      simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
        resistorNetwork_conductance_of_adj hR h01.symm,
        resistorNetwork_conductance_of_not_adj R ((pathGraph 3).loopless.irrefl 1),
        resistorNetwork_conductance_of_adj hR h12]; ring
  rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  simp [φ]

/-- Positive and negative nontrivial witnesses for `SimpleGraph.IsEdgeTransitive`. -/
theorem exists_nontrivial_isEdgeTransitive_and_not :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeTransitive ∧ ¬ (pathGraph 4).IsEdgeTransitive := by
  refine ⟨isArcTransitive_top.isEdgeTransitive, fun het ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := isEdgeTransitive_iff.mp het s(0, 1) (by decide : (pathGraph 4).Adj 0 1)
    s(1, 2) (by decide : (pathGraph 4).Adj 1 2)
  rw [Sym2.map_mk] at hσ
  have hdeg0 : (pathGraph 4).degree (σ 0) = 1 := by rw [σ.degree_eq 0]; decide
  have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 4).degree 2 = 2 := by decide
  rcases Sym2.eq_iff.mp hσ with ⟨h0, _⟩ | ⟨h0, _⟩
  · rw [h0, hdeg1] at hdeg0; omega
  · rw [h0, hdeg2] at hdeg0; omega

/-- On `⊤ : SimpleGraph (Fin 3)` with edge resistance `R > 0`, `R_eff(0, 2) = (2 / 3) * R`. -/
theorem effectiveResistance_top_fin_three {R : ℝ} (hR : 0 < R) :
    (⊤ : SimpleGraph (Fin 3)).effectiveResistance R 0 2 = (2 / 3 : ℝ) * R := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected :=
    SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable huv
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 :=
    show ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 by decide
  rw [exists_nontrivial_isEdgeTransitive_and_not.1.effectiveResistance_eq_of_isRegularOfDegree
      hconn hreg hR (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)]
  norm_num

/-- **Strict Rayleigh separation witness on `Fin 3`.** -/
theorem effectiveResistance_top_lt_pathGraph_three {R : ℝ} (hR : 0 < R) :
    (⊤ : SimpleGraph (Fin 3)).effectiveResistance R 0 2 <
      (pathGraph 3).effectiveResistance R 0 2 := by
  rw [effectiveResistance_top_fin_three hR, effectiveResistance_pathGraph_three hR]; linarith

end SimpleGraph

namespace ElectricalNetwork

/-- Positive and negative nontrivial witnesses for `ResistorNetwork.IsHarmonicOn`. -/
theorem exists_nontrivial_isHarmonicOn_and_not :
    let N := (SimpleGraph.pathGraph 3).resistorNetwork 1
    (∃ φ : Fin 3 → ℝ, N.IsHarmonicOn ({(1 : Fin 3)}) φ) ∧
      (∃ ψ : Fin 3 → ℝ, ¬ N.IsHarmonicOn ({(1 : Fin 3)}) ψ) := by
  intro N
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  refine ⟨⟨fun | 0 => 2 | 1 => 1 | 2 => 0, fun x hx ↦ ?_⟩,
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 0, fun h ↦ ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp hx, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01.symm,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 1),
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12]; norm_num
  · have h1 := h 1 rfl
    rw [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01.symm,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 1),
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12] at h1
    norm_num at h1

/-- Positive and negative nontrivial witnesses for `ResistorNetwork.IsFlow`. -/
theorem exists_nontrivial_isFlow_and_not :
    let N := (SimpleGraph.pathGraph 3).resistorNetwork 1
    (∃ θ : Fin 3 → Fin 3 → ℝ, N.IsFlow θ ∧ θ ≠ 0) ∧
      (∃ η : Fin 3 → Fin 3 → ℝ, ¬ N.IsFlow η) := by
  intro N
  let φ : Fin 3 → ℝ := fun | 0 => 2 | 1 => 1 | 2 => 0
  refine ⟨⟨N.ohmCurrent φ, N.isFlow_ohmCurrent φ, fun h0 ↦ ?_⟩,
    ⟨fun _ _ ↦ 1, fun h ↦ by linarith [h.1 0 0]⟩⟩
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have := congrFun (congrFun h0 0) 1
  simp only [N, φ, ResistorNetwork.ohmCurrent_apply,
    SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01, Pi.zero_apply] at this
  norm_num at this

/-- Positive and negative nontrivial witnesses for `IsUnitPotential` and `IsUnitFlow`. -/
theorem exists_nontrivial_isUnitPotential_and_isUnitFlow_and_not :
    let N := (SimpleGraph.pathGraph 3).resistorNetwork 1
    (∃ φ : Fin 3 → ℝ, N.IsUnitPotential 0 2 φ) ∧ (∃ ψ : Fin 3 → ℝ, ¬ N.IsUnitPotential 0 2 ψ) ∧
      (∃ θ : Fin 3 → Fin 3 → ℝ, N.IsUnitFlow 0 2 θ) ∧
      (∃ η : Fin 3 → Fin 3 → ℝ, ¬ N.IsUnitFlow 0 2 η) := by
  intro N
  have hreach : N.supportGraph.Reachable 0 2 := by
    rw [SimpleGraph.resistorNetwork_supportGraph_of_pos _ one_pos]
    exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.pathGraph 3).Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.pathGraph 3).Adj 1 2))
  obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable 0 2).mpr hreach
  refine ⟨⟨φ, hφ⟩, ⟨0, fun h ↦ ?_⟩, ⟨N.ohmCurrent φ, hφ.isUnitFlow_ohmCurrent⟩, ⟨0, fun h ↦ ?_⟩⟩
  · have hs := (h 0).trans (unitDemand_apply_left (by decide : (0 : Fin 3) ≠ 2))
    simp [ResistorNetwork.netCurrent_apply] at hs
  · have hs := (h.2 0).trans (unitDemand_apply_left (by decide : (0 : Fin 3) ≠ 2))
    simp [flowDivergence_apply] at hs

end ElectricalNetwork

end
