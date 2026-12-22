/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.Weak

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Torsional Rigidity and Torsion Stress Function on `W^{1,2}_0(Ω)`

Variational theory of Saint-Venant torsional rigidity `T(Ω)` and the weak torsion stress equation
`-Δu = 1` in `W^{1,2}_0(Ω) = TauCeti.W1p0 volume Ω 2` for open sets `Ω ⊆ ℝ^d` (`d : ℕ`).

## Main declarations

* `TauCeti.PDE.torsionPairing`, `TauCeti.PDE.torsionFunctional`,
  `TauCeti.PDE.torsionRayleighQuotient`, `TauCeti.PDE.IsTorsionStressFunction`,
  `TauCeti.PDE.torsionalRigidity`: Saint-Venant linear pairing, quadratic torsion functional,
  torsional Rayleigh quotient, weak torsion stress predicate, and elasticity-normalized torsional
  rigidity `T(Ω)`.
* `TauCeti.PDE.not_bddAbove_range_torsionFunctional_dim_zero`: positive-dimension necessity witness
  showing `torsionFunctional` is unbounded above on `⊤ : Opens (EuclideanSpace ℝ (Fin 0))`.
* `TauCeti.PDE.torsionStressFunction`, `TauCeti.PDE.isTorsionStressFunction_torsionStressFunction`,
  `TauCeti.PDE.eq_torsionStressFunction_of_isTorsionStressFunction`,
  `TauCeti.PDE.existsUnique_isTorsionStressFunction`,
  `TauCeti.PDE.value_torsionStressFunction_ae_nonneg`,
  `TauCeti.PDE.dirichletEnergy_torsionStressFunction`,
  `TauCeti.PDE.torsionFunctional_eq_sub_dirichletEnergy`: existence, uniqueness, a.e.
  nonnegativity, energy identity, and completion of the square for the stress function on bounded
  domains in dimension `d ≥ 1`.
* `TauCeti.PDE.torsionalRigidity_eq_four_mul_integral_torsionStressFunction`,
  `TauCeti.PDE.torsionalRigidity_eq_four_mul_dirichletEnergy_torsionStressFunction`,
  `TauCeti.PDE.four_mul_torsionFunctional_le_torsionalRigidity`,
  `TauCeti.PDE.torsionalRigidity_eq_four_mul_sSup_torsionRayleighQuotient`,
  `TauCeti.PDE.torsionalRigidity_mono`, `TauCeti.PDE.torsionalRigidity_translate`,
  `TauCeti.PDE.torsionalRigidity_dilate`, `TauCeti.PDE.torsionalRigidity_nonneg`,
  `TauCeti.PDE.torsionalRigidity_bot`, `TauCeti.PDE.torsionalRigidity_pos`: variational
  characterizations and geometric properties of `T(Ω)`.
* `TauCeti.PDE.ballOpen`, `TauCeti.PDE.value_torsionStressFunction_ball_ae`,
  `TauCeti.PDE.gradient_torsionStressFunction_ball_ae`,
  `TauCeti.PDE.torsionalRigidity_ball`,
  `TauCeti.PDE.not_isTorsionStressFunction_zero_ball`: exact torsion stress function and torsional
  rigidity of an open Euclidean ball `B(x₀, R) ⊆ ℝ^d`, plus `[Nontrivial]` separation witnesses.

## References

* M. A. Perelmuter, *A sharp lower bound for torsional rigidity of convex domains*,
  arXiv:2610.39666 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### Definitions and Basic Algebraic API -/

section Definitions

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- The Saint-Venant linear pairing `∫_Ω u(x) dx` of `u ∈ W^{1,2}_0(Ω)`. On bounded domains `Ω`
(or any domain of finite Lebesgue measure), `u ∈ L²(Ω) ⊆ L¹(Ω)` so the Bochner integral computes
the genuine Lebesgue integral. -/
def torsionPairing (u : W1p0 volume Omega 2) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), W1p.value (u : W1p volume Omega 2) x

/-- The quadratic Saint-Venant torsion functional `2 ∫_Ω u(x) dx - ∫_Ω ‖∇u(x)‖² dx` on
`W^{1,2}_0(Ω)`. -/
def torsionFunctional (u : W1p0 volume Omega 2) : ℝ :=
  2 * torsionPairing u - dirichletEnergy u

/-- The torsional Rayleigh quotient `(∫_Ω |u(x)| dx)² / ∫_Ω ‖∇u(x)‖² dx` on `W^{1,2}_0(Ω)`. -/
def torsionRayleighQuotient (u : W1p0 volume Omega 2) : ℝ :=
  (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
    |W1p.value (u : W1p volume Omega 2) x|) ^ 2 / dirichletEnergy u

/-- `u ∈ W^{1,2}_0(Ω)` is a weak torsion stress function on `Ω` (solving `-Δu = 1` weakly in
`W^{1,2}_0(Ω)`) if `∫_Ω ⟪∇u, ∇v⟫ = ∫_Ω v` for every `v ∈ W^{1,2}_0(Ω)`. -/
def IsTorsionStressFunction (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p0 volume Omega 2) : Prop :=
  ∀ v : W1p0 volume Omega 2, dirichletBilin u v = torsionPairing v

/-- The torsional rigidity `T(Ω) = 4 sup_{ψ ∈ W^{1,2}_0(Ω)} (2 ∫_Ω ψ - ∫_Ω ‖∇ψ‖²)` in elasticity
normalization. Whenever `Ω` is bounded and `d ≥ 1` (or `Ω = ⊥`), the supremum set is nonempty and
bounded above in `ℝ`. -/
def torsionalRigidity (Omega : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  4 * sSup (Set.range (torsionFunctional (Omega := Omega)))

theorem torsionPairing_def (u : W1p0 volume Omega 2) :
    torsionPairing u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (u : W1p volume Omega 2) x := by rfl

theorem torsionFunctional_def (u : W1p0 volume Omega 2) :
    torsionFunctional u = 2 * torsionPairing u - dirichletEnergy u := by rfl

theorem torsionRayleighQuotient_def (u : W1p0 volume Omega 2) :
    torsionRayleighQuotient u =
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        |W1p.value (u : W1p volume Omega 2) x|) ^ 2 / dirichletEnergy u := by rfl

@[simp, grind =]
theorem isTorsionStressFunction_iff (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p0 volume Omega 2) :
    IsTorsionStressFunction Omega u ↔
      ∀ v : W1p0 volume Omega 2, dirichletBilin u v = torsionPairing v := by rfl

theorem torsionalRigidity_def (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    torsionalRigidity Omega = 4 * sSup (Set.range (torsionFunctional (Omega := Omega))) := by rfl

@[simp]
theorem dirichletEnergy_zero : dirichletEnergy (0 : W1p0 volume Omega 2) = 0 := by
  rw [dirichletEnergy_def, Submodule.coe_zero, map_zero]
  simp

@[simp]
theorem dirichletBilin_zero_left (v : W1p0 volume Omega 2) :
    dirichletBilin (0 : W1p0 volume Omega 2) v = 0 := by
  rw [dirichletBilin_def, Submodule.coe_zero, map_zero, inner_zero_left]

@[simp]
theorem dirichletBilin_zero_right (u : W1p0 volume Omega 2) :
    dirichletBilin u (0 : W1p0 volume Omega 2) = 0 := by
  rw [dirichletBilin_comm, dirichletBilin_zero_left]

@[simp]
theorem torsionPairing_zero : torsionPairing (0 : W1p0 volume Omega 2) = 0 := by
  rw [torsionPairing_def, Submodule.coe_zero, map_zero]
  exact integral_eq_zero_of_ae (Lp.coeFn_zero ℝ 2 _)

@[simp]
theorem torsionPairing_neg (u : W1p0 volume Omega 2) :
    torsionPairing (-u) = -torsionPairing u := by
  rw [torsionPairing_def, torsionPairing_def, Submodule.coe_neg, map_neg, ← integral_neg]
  exact integral_congr_ae ((Lp.coeFn_neg _).mono fun _ hx ↦ hx)

@[simp]
theorem torsionPairing_smul (c : ℝ) (u : W1p0 volume Omega 2) :
    torsionPairing (c • u) = c * torsionPairing u := by
  rw [torsionPairing_def, torsionPairing_def, SetLike.val_smul, map_smul, ← integral_const_mul]
  exact integral_congr_ae ((Lp.coeFn_smul c _).mono fun _ hx ↦ hx)

@[simp]
theorem torsionFunctional_zero : torsionFunctional (0 : W1p0 volume Omega 2) = 0 := by
  simp [torsionFunctional_def]

@[simp]
theorem torsionRayleighQuotient_zero : torsionRayleighQuotient (0 : W1p0 volume Omega 2) = 0 := by
  simp [torsionRayleighQuotient_def]

/-- The torsional Rayleigh quotient is nonnegative on `W^{1,2}_0(Ω)`. -/
theorem torsionRayleighQuotient_nonneg (u : W1p0 volume Omega 2) :
    0 ≤ torsionRayleighQuotient u :=
  div_nonneg (sq_nonneg _) (dirichletEnergy_nonneg u)

/-- Every element of `W^{1,2}_0(Ω)` is integrable on `Ω` when `Ω` is bounded. -/
theorem integrableOn_value_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume Omega 2) :
    IntegrableOn (W1p.value (u : W1p volume Omega 2))
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  exact (Lp.memLp (W1p.value (u : W1p volume Omega 2))).integrable one_le_two

/-- Additivity of `torsionPairing` on bounded open sets `Ω`. -/
theorem torsionPairing_add
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p0 volume Omega 2) :
    torsionPairing (u + v) = torsionPairing u + torsionPairing v := by
  rw [torsionPairing_def, torsionPairing_def, torsionPairing_def, Submodule.coe_add, map_add,
    ← integral_add (integrableOn_value_of_isBounded hOmega u)
      (integrableOn_value_of_isBounded hOmega v)]
  exact integral_congr_ae ((Lp.coeFn_add _ _).mono fun _ hx ↦ hx)

/-- Linearity of `torsionPairing` under subtraction on bounded open sets `Ω`. -/
theorem torsionPairing_sub
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p0 volume Omega 2) :
    torsionPairing (u - v) = torsionPairing u - torsionPairing v := by
  rw [sub_eq_add_neg, torsionPairing_add hOmega, torsionPairing_neg, sub_eq_add_neg]

/-- On a bounded open set `Ω` (or any open set of finite Lebesgue measure),
`IsTorsionStressFunction Ω u` is equivalent to solving `-Δu = 1` weakly via
`TauCeti.PDE.IsWeakSolutionDirichlet` with forcing `Lp.const 2 (volume.restrict Ω) 1`. -/
theorem isTorsionStressFunction_iff_isWeakSolutionDirichlet
    [IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))]
    (u : W1p0 volume Omega 2) :
    IsTorsionStressFunction Omega u ↔
      IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        (Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) 1) u := by
  rw [isTorsionStressFunction_iff, isWeakSolutionDirichlet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [dirichletBilin_eq_energyFormH1, torsionPairing_def]
  refine eq_iff_eq_cancel_left.2 (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (1 : ℝ)] with x hx
  change _ =
    ((Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ) : _ → ℝ) x) * _
  rw [hx, Function.const_apply, one_mul]

private theorem norm_sub_sq_map {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : V →ₗ[ℝ] H) (u v : V) :
    ‖L (u - v)‖ ^ 2 = ‖L u‖ ^ 2 - 2 * ⟪L u, L v⟫_ℝ + ‖L v‖ ^ 2 := by
  rw [map_sub, norm_sub_sq_real]

/-- Quadratic expansion of `dirichletEnergy` on differences `u - v` in `W^{1,2}_0(Ω)`. -/
theorem dirichletEnergy_sub (u v : W1p0 volume Omega 2) :
    dirichletEnergy (u - v) = dirichletEnergy u - 2 * dirichletBilin u v + dirichletEnergy v := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, ← dirichletEnergy_def, ← dirichletBilin_def] using
    norm_sub_sq_map ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
      (w1p0Submodule volume Omega 2).toSubmodule.subtype) u v

end Definitions

/-! ### Necessity of Positive Dimension `d ≥ 1` -/

section DimZeroSharpness

/-- In dimension `d = 0`, `EuclideanSpace ℝ (Fin 0)` is a singleton of positive finite Lebesgue
measure, so constant test functions have zero gradient and make `torsionFunctional` unbounded above
on the bounded open set `⊤`. -/
theorem not_bddAbove_range_torsionFunctional_dim_zero :
    ¬ BddAbove (Set.range (torsionFunctional
      (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))))) := by
  rintro ⟨M, hM⟩
  let top0 : Opens (EuclideanSpace ℝ (Fin 0)) := ⊤
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 0))).real univ := by
    have heq : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ := by
      ext x; simp [Subsingleton.elim x 0]
    have hpos := measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 0))) 0 zero_lt_one
    have hlt := measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin 0))))
      (x := (0 : EuclideanSpace ℝ (Fin 0))) (r := 1)
    rw [heq] at hpos hlt
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  let c : ℝ := (max M 0 + 1) / (volume : Measure (EuclideanSpace ℝ (Fin 0))).real univ
  let φ : 𝓓(top0, ℝ) :=
    ⟨fun _ ↦ c, contDiff_const, HasCompactSupport.of_compactSpace _, subset_univ _⟩
  let u : W1p0 volume top0 2 :=
    ⟨W1p.ofTestFunctionₗ volume top0 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hgrad : W1p.gradient (u : W1p volume top0 2) = 0 :=
    Lp.ext (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
  have henergy : dirichletEnergy u = 0 := by
    rw [dirichletEnergy_def, hgrad, norm_zero, zero_pow two_ne_zero]
  have hpair : torsionPairing u = max M 0 + 1 := by
    rw [torsionPairing_def]
    have hae : (W1p.value (u : W1p volume top0 2) : EuclideanSpace ℝ (Fin 0) → ℝ) =ᵐ[volume.restrict
        (top0 : Set (EuclideanSpace ℝ (Fin 0)))] fun _ ↦ c :=
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
    rw [integral_congr_ae hae]
    change ∫ _ in (univ : Set (EuclideanSpace ℝ (Fin 0))), c = max M 0 + 1
    rw [setIntegral_univ, integral_const, smul_eq_mul]
    exact mul_div_cancel₀ _ hvol_pos.ne'
  have hle : torsionFunctional u ≤ M := hM ⟨u, rfl⟩
  rw [torsionFunctional_def, hpair, henergy, sub_zero] at hle
  have hMc : M < max M 0 + 1 := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  have h0 : 0 ≤ max M 0 + 1 := by positivity
  linarith

end DimZeroSharpness

/-! ### Existence, Uniqueness, Positivity, and Quadratic Identity for the Stress Function -/

section StressFunction

variable {d : ℕ} [NeZero d] {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private theorem norm_value_le_mul_norm_gradient_of_subset_ball_neZero
    {z : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball z R)
    (u : W1p0 volume Omega 2) :
    ‖W1p.value (u : W1p volume Omega 2)‖ ≤
      2 * R * ‖W1p.gradient (u : W1p volume Omega 2)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.property

/-- **Poincaré inequality in `W^{1,2}_0(Ω)`**: on a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), an
element of `W^{1,2}_0(Ω)` has zero Dirichlet energy if and only if it is `0`. -/
theorem dirichletEnergy_eq_zero_iff
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : W1p0 volume Omega 2} :
    dirichletEnergy u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dirichletEnergy_zero⟩
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  have hgrad : ‖W1p.gradient (u : W1p volume Omega 2)‖ = 0 :=
    sq_eq_zero_iff.1 (by rwa [← dirichletEnergy_def])
  have hval : ‖W1p.value (u : W1p volume Omega 2)‖ ≤ 0 := by
    have := norm_value_le_mul_norm_gradient_of_subset_ball_neZero hball u
    rwa [hgrad, mul_zero] at this
  have hv0 : W1p.value (u : W1p volume Omega 2) = 0 :=
    norm_eq_zero.1 (le_antisymm hval (norm_nonneg _))
  exact Subtype.ext (W1p.ext_value (hv0.trans (by
    rw [Submodule.coe_zero, map_zero])))

/-- On a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `dirichletEnergy u > 0` iff `u ≠ 0`. -/
theorem dirichletEnergy_pos_iff
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : W1p0 volume Omega 2} :
    0 < dirichletEnergy u ↔ u ≠ 0 := by
  rw [(dirichletEnergy_nonneg u).lt_iff_ne', Ne, dirichletEnergy_eq_zero_iff hOmega]

/-- **Existence and uniqueness of the weak torsion stress function** (`-Δu = 1` in
`W^{1,2}_0(Ω)`) on any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem existsUnique_isTorsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃! u : W1p0 volume Omega 2, IsTorsionStressFunction Omega u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  simpa only [← isTorsionStressFunction_iff_isWeakSolutionDirichlet] using
    existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball
      (Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))) 1)

/-- The canonical weak torsion stress function `u_Ω ∈ W^{1,2}_0(Ω)` solving `-Δu_Ω = 1` weakly on a
bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
def torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    W1p0 volume Omega 2 :=
  (existsUnique_isTorsionStressFunction hOmega).choose

/-- `torsionStressFunction hOmega` solves the weak torsion stress equation. -/
theorem isTorsionStressFunction_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    IsTorsionStressFunction Omega (torsionStressFunction hOmega) :=
  (existsUnique_isTorsionStressFunction hOmega).choose_spec.1

/-- Uniqueness of the weak torsion stress function on a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem eq_torsionStressFunction_of_isTorsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : W1p0 volume Omega 2} (hu : IsTorsionStressFunction Omega u) :
    u = torsionStressFunction hOmega :=
  (existsUnique_isTorsionStressFunction hOmega).choose_spec.2 u hu

theorem isTorsionStressFunction_iff_eq_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : W1p0 volume Omega 2} :
    IsTorsionStressFunction Omega u ↔ u = torsionStressFunction hOmega :=
  ⟨eq_torsionStressFunction_of_isTorsionStressFunction hOmega,
    fun h ↦ h ▸ isTorsionStressFunction_torsionStressFunction hOmega⟩

/-- **Almost-everywhere nonnegativity of the torsion stress function**: `u_Ω ≥ 0` a.e. on `Ω`. -/
theorem value_torsionStressFunction_ae_nonneg
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value (torsionStressFunction hOmega : W1p volume Omega 2) x := by
  let u := torsionStressFunction hOmega
  let w : W1p0 volume Omega 2 :=
    ⟨W1p.posPart (by norm_num) (-u : W1p volume Omega 2),
      W1p.posPart_mem_w1p0Submodule (by norm_num) (-u).property⟩
  have hval_w : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (w : W1p volume Omega 2) x =
        max (-W1p.value (u : W1p volume Omega 2) x) 0 := by
    have hneg : W1p.value (-(u : W1p volume Omega 2)) =
        -W1p.value (u : W1p volume Omega 2) := by
      rw [map_neg]
    dsimp only [w]
    rw [W1p.value_posPart, hneg]
    filter_upwards [Lp.coeFn_posPart (-W1p.value (u : W1p volume Omega 2)),
      Lp.coeFn_neg (W1p.value (u : W1p volume Omega 2))] with x hx1 hx2
    rw [hx1, hx2, Pi.neg_apply]
  have hpair_nonneg : 0 ≤ torsionPairing w := by
    rw [torsionPairing_def]
    exact integral_nonneg_of_ae (hval_w.mono fun _ hx ↦ hx.symm ▸ le_max_right _ _)
  have hbilin : dirichletBilin (-u) w = dirichletEnergy w := by
    rw [dirichletBilin_eq_energyFormH1, dirichletEnergy_eq_energyFormH1]
    exact energyFormH1_posPart_right (-u : W1p volume Omega 2)
  have htest : dirichletBilin u w = torsionPairing w :=
    isTorsionStressFunction_torsionStressFunction hOmega w
  have henergy_nonpos : dirichletEnergy w ≤ 0 := by
    rw [← hbilin, dirichletBilin_neg_left, htest]
    linarith
  have hw0 : w = 0 :=
    (dirichletEnergy_eq_zero_iff hOmega).1
      (le_antisymm henergy_nonpos (dirichletEnergy_nonneg w))
  have hw_ae0 : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (w : W1p volume Omega 2) x = 0 := by
    rw [hw0, Submodule.coe_zero, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [hval_w, hw_ae0] with x hx1 hx2
  have hmax : -W1p.value (u : W1p volume Omega 2) x ≤ 0 := by
    rw [hx2] at hx1
    exact (le_max_left _ _).trans hx1.symm.le
  linarith

/-- **Energy identity**: `∫_Ω ‖∇u_Ω‖² = ∫_Ω u_Ω` for the weak torsion stress function `u_Ω`. -/
theorem dirichletEnergy_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    dirichletEnergy (torsionStressFunction hOmega) =
      torsionPairing (torsionStressFunction hOmega) := by
  rw [← dirichletBilin_self]
  exact isTorsionStressFunction_torsionStressFunction hOmega (torsionStressFunction hOmega)

/-- **Completion of the square**: `J_Ω(ψ) = ∫_Ω u_Ω - ∫_Ω ‖∇(ψ - u_Ω)‖²` for every
`ψ ∈ W^{1,2}_0(Ω)`. -/
theorem torsionFunctional_eq_sub_dirichletEnergy
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : W1p0 volume Omega 2) :
    torsionFunctional ψ =
      torsionPairing (torsionStressFunction hOmega) -
        dirichletEnergy (ψ - torsionStressFunction hOmega) := by
  rw [dirichletEnergy_sub, dirichletBilin_comm,
    isTorsionStressFunction_torsionStressFunction hOmega ψ,
    dirichletEnergy_torsionStressFunction hOmega, torsionFunctional_def]
  ring

@[simp]
theorem torsionFunctional_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionFunctional (torsionStressFunction hOmega) =
      torsionPairing (torsionStressFunction hOmega) := by
  rw [torsionFunctional_eq_sub_dirichletEnergy hOmega, sub_self, dirichletEnergy_zero, sub_zero]

/-- The torsion functional `J_Ω(ψ)` is bounded above on `W^{1,2}_0(Ω)` by `∫_Ω u_Ω`. -/
theorem torsionFunctional_le_torsionPairing_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : W1p0 volume Omega 2) :
    torsionFunctional ψ ≤ torsionPairing (torsionStressFunction hOmega) := by
  rw [torsionFunctional_eq_sub_dirichletEnergy hOmega]
  linarith [dirichletEnergy_nonneg (ψ - torsionStressFunction hOmega)]

/-- On any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `Set.range torsionFunctional` is bounded above by
`∫_Ω u_Ω`. -/
theorem bddAbove_range_torsionFunctional
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    BddAbove (Set.range (torsionFunctional (Omega := Omega))) :=
  ⟨torsionPairing (torsionStressFunction hOmega),
    fun _ ⟨ψ, hψ⟩ ↦ hψ ▸ torsionFunctional_le_torsionPairing_torsionStressFunction hOmega ψ⟩

end StressFunction

/-! ### Variational Characterizations and Geometric Properties of Torsional Rigidity -/

section VariationalCharacterizations

variable {d : ℕ} [NeZero d] {Omega Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Stress integral formula**: `T(Ω) = 4 ∫_Ω u_Ω` on any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem torsionalRigidity_eq_four_mul_integral_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionalRigidity Omega =
      4 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (torsionStressFunction hOmega : W1p volume Omega 2) x := by
  rw [torsionalRigidity_def, ← torsionPairing_def]
  congr 1
  refine le_antisymm (csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_)
    (le_csSup (bddAbove_range_torsionFunctional hOmega)
      ⟨torsionStressFunction hOmega, torsionFunctional_torsionStressFunction hOmega⟩)
  rintro _ ⟨ψ, rfl⟩
  exact torsionFunctional_le_torsionPairing_torsionStressFunction hOmega ψ

/-- `T(Ω) = 4 L_Ω(u_Ω)` on any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem torsionalRigidity_eq_four_mul_torsionPairing_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionalRigidity Omega = 4 * torsionPairing (torsionStressFunction hOmega) :=
  torsionalRigidity_eq_four_mul_integral_torsionStressFunction hOmega

/-- **Dirichlet energy formula**: `T(Ω) = 4 ∫_Ω ‖∇u_Ω‖²` on any bounded open set `Ω ⊆ ℝ^d`
(`d ≥ 1`). -/
theorem torsionalRigidity_eq_four_mul_dirichletEnergy_torsionStressFunction
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionalRigidity Omega = 4 * dirichletEnergy (torsionStressFunction hOmega) := by
  rw [dirichletEnergy_torsionStressFunction,
    torsionalRigidity_eq_four_mul_torsionPairing_torsionStressFunction]

/-- **Quadratic variational lower bound**: `4 J_Ω(ψ) ≤ T(Ω)` for every `ψ ∈ W^{1,2}_0(Ω)` on a
bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem four_mul_torsionFunctional_le_torsionalRigidity
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : W1p0 volume Omega 2) :
    4 * torsionFunctional ψ ≤ torsionalRigidity Omega := by
  rw [torsionalRigidity_eq_four_mul_torsionPairing_torsionStressFunction hOmega]
  exact mul_le_mul_of_nonneg_left
    (torsionFunctional_le_torsionPairing_torsionStressFunction hOmega ψ) (by positivity)

/-- Torsional rigidity is nonnegative for every open set `Ω ⊆ ℝ^d` (without boundedness or
dimension hypotheses). -/
theorem torsionalRigidity_nonneg {d' : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d'))) :
    0 ≤ torsionalRigidity U := by
  rw [torsionalRigidity_def]
  by_cases hbdd : BddAbove (Set.range (torsionFunctional (Omega := U)))
  · exact mul_nonneg (by positivity)
      (le_csSup_of_le hbdd ⟨0, torsionFunctional_zero⟩ le_rfl)
  · rw [Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- On the empty open set `⊥`, `T(⊥) = 0` in every dimension `d ≥ 0`. -/
@[simp]
theorem torsionalRigidity_bot {d' : ℕ} :
    torsionalRigidity (⊥ : Opens (EuclideanSpace ℝ (Fin d'))) = 0 := by
  have hzero : ∀ u : W1p0 volume (⊥ : Opens (EuclideanSpace ℝ (Fin d'))) 2,
      torsionFunctional u = 0 := fun u ↦ by
    have hbot : ae ((volume : Measure (EuclideanSpace ℝ (Fin d'))).restrict
        ((⊥ : Opens (EuclideanSpace ℝ (Fin d'))) : Set (EuclideanSpace ℝ (Fin d')))) = ⊥ :=
      ae_eq_bot.2 (by simp)
    have hv : W1p.value (u : W1p volume ⊥ 2) = 0 :=
      Lp.ext (by rw [hbot]; exact Filter.eventually_bot)
    have hg : W1p.gradient (u : W1p volume ⊥ 2) = 0 :=
      Lp.ext (by rw [hbot]; exact Filter.eventually_bot)
    rw [torsionFunctional_def, torsionPairing_def, dirichletEnergy_def, hv, hg]
    simp
  have hrange : Set.range (torsionFunctional
      (Omega := (⊥ : Opens (EuclideanSpace ℝ (Fin d'))))) = {0} := by
    ext r
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ hzero u, fun hr ↦ ⟨0, hr.symm ▸ torsionFunctional_zero⟩⟩
  rw [torsionalRigidity_def, hrange, csSup_singleton, mul_zero]

omit [NeZero d] in
private theorem dirichletBilin_posPart_neg_self (u : W1p0 volume Omega 2) :
    dirichletBilin ⟨W1p.posPart (by norm_num) (u : W1p volume Omega 2),
        W1p.posPart_mem_w1p0Submodule (by norm_num) u.property⟩
      ⟨W1p.posPart (by norm_num) (-(u : W1p volume Omega 2)),
        W1p.posPart_mem_w1p0Submodule (by norm_num) (-u).property⟩ = 0 := by
  rw [dirichletBilin_eq_setIntegral]
  refine integral_eq_zero_of_ae ?_
  have hneg : W1p.value (-(u : W1p volume Omega 2)) = -W1p.value (u : W1p volume Omega 2) := by
    rw [map_neg]
  filter_upwards [W1p.gradient_posPart_ae (by norm_num) (u : W1p volume Omega 2),
    W1p.gradient_posPart_ae (by norm_num) (-(u : W1p volume Omega 2)),
    Lp.coeFn_neg (W1p.value (u : W1p volume Omega 2))] with x hg1 hg2 hv_neg
  rw [hg1, hg2, hneg, Pi.zero_apply]
  by_cases hx : 0 < W1p.value (u : W1p volume Omega 2) x
  · have hnot : ¬ (0 < (-W1p.value (u : W1p volume Omega 2)) x) := by
      have hv' : (-W1p.value (u : W1p volume Omega 2) : _ → ℝ) x =
          -W1p.value (u : W1p volume Omega 2) x := hv_neg
      linarith
    rw [indicator_of_notMem (s := {y | 0 < (-W1p.value (u : W1p volume Omega 2)) y}) hnot,
      inner_zero_right]
  · rw [indicator_of_notMem (s := {y | 0 < W1p.value (u : W1p volume Omega 2) y}) hx,
      inner_zero_left]

private theorem norm_add_sq_map {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : V →ₗ[ℝ] H) (u v : V) :
    ‖L (u + v)‖ ^ 2 = ‖L u‖ ^ 2 + 2 * ⟪L u, L v⟫_ℝ + ‖L v‖ ^ 2 := by
  rw [map_add, norm_add_sq_real]

omit [NeZero d] in
private theorem dirichletEnergy_add (u v : W1p0 volume Omega 2) :
    dirichletEnergy (u + v) = dirichletEnergy u + 2 * dirichletBilin u v + dirichletEnergy v := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, ← dirichletEnergy_def, ← dirichletBilin_def] using
    norm_add_sq_map ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
      (w1p0Submodule volume Omega 2).toSubmodule.subtype) u v

private theorem posPart_sub_posPart_neg_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : Lp.posPart f - Lp.posPart (-f) = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (Lp.posPart f) (Lp.posPart (-f)),
    Lp.coeFn_posPart f, Lp.coeFn_posPart (-f), Lp.coeFn_neg f] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.neg_apply]
  rcases le_or_gt 0 ((f : _ → ℝ) x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hx.le, max_eq_left (by linarith), zero_sub, neg_neg]

private theorem posPart_add_posPart_neg_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ,
      ((Lp.posPart f + Lp.posPart (-f) : Lp ℝ 2 μ) : α → ℝ) x = |((f : Lp ℝ 2 μ) : α → ℝ) x| := by
  filter_upwards [Lp.coeFn_add (Lp.posPart f) (Lp.posPart (-f)),
    Lp.coeFn_posPart f, Lp.coeFn_posPart (-f), Lp.coeFn_neg f] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, Pi.neg_apply]
  rcases le_or_gt 0 ((f : _ → ℝ) x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx, add_zero]
  · rw [max_eq_right hx.le, max_eq_left (by linarith), abs_of_neg hx, zero_add]

omit [NeZero d] in
private theorem exists_abs_w1p0 (ψ : W1p0 volume Omega 2) :
    ∃ w : W1p0 volume Omega 2,
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (w : W1p volume Omega 2) x = |W1p.value (ψ : W1p volume Omega 2) x|) ∧
      dirichletEnergy w = dirichletEnergy ψ := by
  let ψw : W1p volume Omega 2 := (ψ : W1p volume Omega 2)
  let pPos : W1p0 volume Omega 2 :=
    ⟨W1p.posPart (by norm_num) ψw, W1p.posPart_mem_w1p0Submodule (by norm_num) ψ.property⟩
  let pNeg : W1p0 volume Omega 2 :=
    ⟨W1p.posPart (by norm_num) (-ψw), W1p.posPart_mem_w1p0Submodule (by norm_num) (-ψ).property⟩
  have hneg_val : W1p.value (-ψw) = -W1p.value ψw := by
    rw [map_neg]
  have hdiff : pPos - pNeg = ψ := by
    apply Subtype.ext
    apply W1p.ext_value
    rw [Submodule.coe_sub, map_sub]
    dsimp only [pPos, pNeg]
    rw [W1p.value_posPart, W1p.value_posPart, hneg_val]
    exact posPart_sub_posPart_neg_eq (W1p.value ψw)
  refine ⟨pPos + pNeg, ?_, ?_⟩
  · have hadd_val : W1p.value ((pPos + pNeg : W1p0 volume Omega 2) : W1p volume Omega 2) =
        Lp.posPart (W1p.value ψw) + Lp.posPart (-W1p.value ψw) := by
      rw [Submodule.coe_add, map_add]
      dsimp only [pPos, pNeg]
      rw [W1p.value_posPart, W1p.value_posPart, hneg_val]
    rw [hadd_val]
    exact posPart_add_posPart_neg_ae (W1p.value ψw)
  · rw [← hdiff, dirichletEnergy_add, dirichletEnergy_sub, dirichletBilin_posPart_neg_self ψ]
    ring

/-- **Rayleigh quotient characterization**: `4 Q_Ω(ψ) ≤ T(Ω)` for every `ψ ∈ W^{1,2}_0(Ω)` on a
bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem four_mul_torsionRayleighQuotient_le_torsionalRigidity
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : W1p0 volume Omega 2) :
    4 * torsionRayleighQuotient ψ ≤ torsionalRigidity Omega := by
  by_cases hψ : ψ = 0
  · subst hψ
    rw [torsionRayleighQuotient_zero, mul_zero]
    exact torsionalRigidity_nonneg Omega
  have hpos : 0 < dirichletEnergy ψ := (dirichletEnergy_pos_iff hOmega).2 hψ
  obtain ⟨w, hw_val, hw_en⟩ := exists_abs_w1p0 ψ
  let I : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
    |W1p.value (ψ : W1p volume Omega 2) x|
  have hpair_w : torsionPairing w = I := by
    rw [torsionPairing_def]
    exact integral_congr_ae hw_val
  let c : ℝ := I / dirichletEnergy ψ
  have htest := four_mul_torsionFunctional_le_torsionalRigidity hOmega (c • w)
  have heval : torsionFunctional (c • w) = torsionRayleighQuotient ψ := by
    rw [torsionFunctional_def, torsionPairing_smul, dirichletEnergy_smul, hpair_w, hw_en,
      torsionRayleighQuotient_def]
    dsimp only [c, I]
    field_simp [hpos.ne']
    ring
  rwa [heval] at htest

/-- **Strict positivity of torsional rigidity**: on a nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`),
`0 < T(Ω)`. -/
theorem torsionalRigidity_pos
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < torsionalRigidity Omega := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : closedBall x₀ (r / 2) ⊆ (Omega : Set _) :=
    (closedBall_subset_ball (by linarith)).trans hball
  let φ : 𝓓(Omega, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, b.tsupport_eq.subset.trans hsub⟩
  let v : W1p0 volume Omega 2 :=
    ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hφ0 : φ = 0 := W1p.ofTestFunctionₗ_injective
      ((congrArg Subtype.val hv0).trans (map_zero (W1p.ofTestFunctionₗ volume Omega 2)).symm)
    simpa [φ, b.one_of_mem_closedBall (mem_closedBall_self (by positivity))] using
      congrArg (fun f : 𝓓(Omega, ℝ) ↦ f x₀) hφ0
  have hpos_int : 0 < ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value (v : W1p volume Omega 2) x| := by
    have hae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
        |W1p.value (v : W1p volume Omega 2) x| = (b : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
      have hxb : W1p.value (v : W1p volume Omega 2) x = (b : EuclideanSpace ℝ (Fin d) → ℝ) x := hx
      rw [hxb, abs_of_nonneg b.nonneg]
    rw [integral_congr_ae hae]
    have hsub_ball : ball x₀ (r / 4) ⊆ (Omega : Set _) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub
    have hint : IntegrableOn (b : EuclideanSpace ℝ (Fin d) → ℝ) (Omega : Set _) volume :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).integrableOn
    have hmono : ∫ x in ball x₀ (r / 4), (b : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), (b : _ → ℝ) x :=
      setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ b.nonneg) hsub_ball.eventuallySubset
    have heq1 : ∫ x in ball x₀ (r / 4), (b : EuclideanSpace ℝ (Fin d) → ℝ) x =
        volume.real (ball x₀ (r / 4)) := by
      have hcongr : EqOn (b : EuclideanSpace ℝ (Fin d) → ℝ) (fun _ ↦ (1 : ℝ)) (ball x₀ (r / 4)) :=
        fun x hx ↦ b.one_of_mem_closedBall (ball_subset_closedBall hx)
      rw [setIntegral_congr_fun measurableSet_ball hcongr, setIntegral_const, smul_eq_mul, mul_one]
    have hvol : 0 < volume.real (ball x₀ (r / 4)) :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne
    linarith
  have hQ_pos : 0 < torsionRayleighQuotient v :=
    div_pos (sq_pos_of_pos hpos_int) ((dirichletEnergy_pos_iff hOmega).2 hv_ne)
  exact lt_of_lt_of_le (by positivity)
    (four_mul_torsionRayleighQuotient_le_torsionalRigidity hOmega v)

/-- On a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `0 < T(Ω)` iff `Ω` is nonempty. -/
theorem torsionalRigidity_pos_iff
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < torsionalRigidity Omega ↔ (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  refine ⟨fun h ↦ ?_, torsionalRigidity_pos hOmega⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hbot : Omega = ⊥ := SetLike.ext' hempty
  rw [hbot, torsionalRigidity_bot] at h
  exact lt_irrefl 0 h

/-- On a nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), the torsion stress function is nonzero. -/
theorem torsionStressFunction_ne_zero
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    torsionStressFunction hOmega ≠ 0 := by
  intro h0
  have hpos := torsionalRigidity_pos hOmega hne
  rw [torsionalRigidity_eq_four_mul_torsionPairing_torsionStressFunction hOmega, h0,
    torsionPairing_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem sSup_nonzero_image_eq_sSup_range {V : Type*} [Zero V] (R : V → ℝ) (h0 : R 0 = 0)
    (hnonneg : ∀ v, 0 ≤ R v) :
    sSup {q : ℝ | ∃ v : V, v ≠ 0 ∧ R v = q} = sSup (Set.range R) := by
  by_cases hne : ∃ v : V, v ≠ 0
  · obtain ⟨v₀, hv₀⟩ := hne
    by_cases hbdd : BddAbove (Set.range R)
    · have hbdd' : BddAbove {q : ℝ | ∃ v : V, v ≠ 0 ∧ R v = q} := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨M, fun q ⟨v, _, hq⟩ ↦ hM ⟨v, hq⟩⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨R v₀, v₀, hv₀, rfl⟩ ?_
        rintro _ ⟨v, -, rfl⟩
        exact le_csSup hbdd ⟨v, rfl⟩
      · refine csSup_le ⟨R 0, 0, rfl⟩ ?_
        rintro _ ⟨v, rfl⟩
        by_cases hv : v = 0
        · rw [hv, h0]; exact (hnonneg v₀).trans (le_csSup hbdd' ⟨v₀, hv₀, rfl⟩)
        · exact le_csSup hbdd' ⟨v, hv, rfl⟩
    · have hnbdd' : ¬ BddAbove {q : ℝ | ∃ v : V, v ≠ 0 ∧ R v = q} := by
        rintro ⟨M, hM⟩
        refine hbdd ⟨max M 0, ?_⟩
        rintro _ ⟨v, rfl⟩
        by_cases hv : v = 0
        · rw [hv, h0]; exact le_max_right M 0
        · exact (hM ⟨v, hv, rfl⟩).trans (le_max_left M 0)
      rw [Real.sSup_of_not_bddAbove hnbdd', Real.sSup_of_not_bddAbove hbdd]
  · push Not at hne
    have hempty : {q : ℝ | ∃ v : V, v ≠ 0 ∧ R v = q} = ∅ := by
      ext q; exact ⟨fun ⟨v, hv, _⟩ ↦ (hv (hne v)).elim, False.elim⟩
    have hrange : Set.range R = {0} := by
      ext q; exact ⟨fun ⟨v, hq⟩ ↦ hq ▸ (hne v).symm ▸ h0, fun hq ↦ ⟨0, hq.symm ▸ h0⟩⟩
    rw [hempty, hrange, Real.sSup_empty, csSup_singleton]

/-- **Variational Rayleigh quotient formula**: on any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`),
`T(Ω) = 4 sup_{ψ ∈ W^{1,2}_0(Ω), ψ ≠ 0} (∫_Ω |ψ|)² / ∫_Ω ‖∇ψ‖²`. -/
theorem torsionalRigidity_eq_four_mul_sSup_torsionRayleighQuotient
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionalRigidity Omega =
      4 * sSup {q : ℝ | ∃ ψ : W1p0 volume Omega 2, ψ ≠ 0 ∧ torsionRayleighQuotient ψ = q} := by
  rw [sSup_nonzero_image_eq_sSup_range torsionRayleighQuotient torsionRayleighQuotient_zero
    torsionRayleighQuotient_nonneg]
  let u := torsionStressFunction hOmega
  have hQu : torsionRayleighQuotient u = torsionPairing u := by
    by_cases hu : u = 0
    · rw [hu, torsionRayleighQuotient_zero, torsionPairing_zero]
    · have hu_en_pos : 0 < dirichletEnergy u := (dirichletEnergy_pos_iff hOmega).2 hu
      have hu_abs : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          |W1p.value (u : W1p volume Omega 2) x| = torsionPairing u := by
        rw [torsionPairing_def]
        refine integral_congr_ae ?_
        filter_upwards [value_torsionStressFunction_ae_nonneg hOmega] with x hx
        exact abs_of_nonneg hx
      rw [torsionRayleighQuotient_def, hu_abs, ← dirichletEnergy_torsionStressFunction hOmega,
        sq, mul_div_cancel_right₀ _ hu_en_pos.ne']
  have hbdd : BddAbove (Set.range (torsionRayleighQuotient (Omega := Omega))) := by
    refine ⟨torsionalRigidity Omega / 4, ?_⟩
    rintro q ⟨ψ, rfl⟩
    linarith [four_mul_torsionRayleighQuotient_le_torsionalRigidity hOmega ψ]
  refine le_antisymm ?_ ?_
  · rw [torsionalRigidity_eq_four_mul_torsionPairing_torsionStressFunction hOmega, ← hQu]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨u, rfl⟩) (by positivity)
  · have hle : sSup (Set.range (torsionRayleighQuotient (Omega := Omega))) ≤
        torsionalRigidity Omega / 4 := by
      refine csSup_le ⟨torsionRayleighQuotient 0, 0, rfl⟩ ?_
      rintro q ⟨ψ, rfl⟩
      linarith [four_mul_torsionRayleighQuotient_le_torsionalRigidity hOmega ψ]
    linarith

omit [NeZero d] in
/-- Zero extension from `Ω₁ ⊆ Ω₂` preserves `torsionPairing` when `Ω₂` is bounded. -/
theorem torsionPairing_extendByZeroL
    (hOmega₂ : Bornology.IsBounded (Omega₂ : Set (EuclideanSpace ℝ (Fin d))))
    (hsub : Omega₁ ≤ Omega₂) (u : W1p0 volume Omega₁ 2) :
    torsionPairing (W1p0.extendByZeroL hsub u) = torsionPairing u := by
  have : IsFiniteMeasure (volume.restrict (Omega₂ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hOmega₂.measure_lt_top.ne
  rw [torsionPairing_def, torsionPairing_def, W1p0.value_extendByZeroL]
  have hae := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) Omega₁.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.2 hsub) (W1p.value (u : W1p volume Omega₁ 2))
  rw [integral_congr_ae hae, setIntegral_indicator Omega₁.isOpen.measurableSet,
    inter_eq_right.2 (SetLike.coe_subset_coe.2 hsub)]

omit [NeZero d] in
/-- Zero extension from `Ω₁ ⊆ Ω₂` preserves `torsionFunctional` when `Ω₂` is bounded. -/
theorem torsionFunctional_extendByZeroL
    (hOmega₂ : Bornology.IsBounded (Omega₂ : Set (EuclideanSpace ℝ (Fin d))))
    (hsub : Omega₁ ≤ Omega₂) (u : W1p0 volume Omega₁ 2) :
    torsionFunctional (W1p0.extendByZeroL hsub u) = torsionFunctional u := by
  rw [torsionFunctional_def, torsionFunctional_def,
    torsionPairing_extendByZeroL hOmega₂ hsub u, dirichletEnergy_def, dirichletEnergy_def,
    W1p0.norm_gradient_extendByZeroL (mu := volume) (p := 2) hsub u]

/-- **Domain monotonicity**: if `Ω₁ ⊆ Ω₂` and `Ω₂ ⊆ ℝ^d` (`d ≥ 1`) is bounded, then
`T(Ω₁) ≤ T(Ω₂)`. -/
theorem torsionalRigidity_mono (hsub : Omega₁ ≤ Omega₂)
    (hOmega₂ : Bornology.IsBounded (Omega₂ : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionalRigidity Omega₁ ≤ torsionalRigidity Omega₂ := by
  rw [torsionalRigidity_def]
  have hle : sSup (Set.range (torsionFunctional (Omega := Omega₁))) ≤
      torsionalRigidity Omega₂ / 4 := by
    refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_
    rintro _ ⟨ψ, rfl⟩
    have := four_mul_torsionFunctional_le_torsionalRigidity hOmega₂ (W1p0.extendByZeroL hsub ψ)
    rw [torsionFunctional_extendByZeroL hOmega₂ hsub ψ] at this
    linarith
  linarith

/-- **Translation invariance of torsional rigidity**: translating a bounded open set `Ω ⊆ ℝ^d`
(`d ≥ 1`) by `h ∈ ℝ^d` (written as `Opens.comap ⟨fun x ↦ x - h, _⟩ Ω = {x | x - h ∈ Ω}`) leaves
`T(Ω)` invariant. -/
theorem torsionalRigidity_translate
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (h : EuclideanSpace ℝ (Fin d)) :
    torsionalRigidity
      (Opens.comap ⟨fun x ↦ x - h, continuous_id.sub continuous_const⟩ Omega) =
      torsionalRigidity Omega := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) :=
    Opens.comap ⟨fun x ↦ x - h, continuous_id.sub continuous_const⟩ Omega
  have hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) := by
    obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
    have hb : Bornology.IsBounded (Metric.ball h R) := Metric.isBounded_ball
    refine hb.subset fun x hx ↦ ?_
    have hx' : x - h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := hball hx
    simpa [mem_ball, dist_eq_norm] using hx'
  suffices hle : ∀ (V₁ V₂ : Opens (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded (V₁ : Set (EuclideanSpace ℝ (Fin d))) →
      Bornology.IsBounded (V₂ : Set (EuclideanSpace ℝ (Fin d))) →
      (V₁ : Set (EuclideanSpace ℝ (Fin d))) =
        (fun x ↦ x + v) ⁻¹' (V₂ : Set (EuclideanSpace ℝ (Fin d))) →
      torsionalRigidity V₂ ≤ torsionalRigidity V₁ by
    refine le_antisymm ?_ ?_
    · refine hle Omega U h hOmega hU_bdd ?_
      ext x; simp [U]
    · refine hle U Omega (-h) hU_bdd hOmega ?_
      ext x; simp [U, sub_eq_add_neg]
  intro V₁ V₂ v hV₁ _ hpre
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineIsometryEquiv.vaddConst ℝ v
  have hg_apply : ∀ x : EuclideanSpace ℝ (Fin d), g x = x + v := fun x ↦ by
    simp [g, vadd_eq_add, add_comm]
  have hUV : (V₁ : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' (V₂ : Set _) := by
    rw [hpre]; ext x; simp [hg_apply]
  rw [torsionalRigidity_def]
  have hsup : sSup (Set.range (torsionFunctional (Omega := V₂))) ≤
      torsionalRigidity V₁ / 4 := by
    refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_
    rintro _ ⟨ψ, rfl⟩
    let ψ₁ : W1p0 volume V₁ 2 :=
      ⟨W1p.compAffineIsometryEquivL g hUV (ψ : W1p volume V₂ 2),
        W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUV ψ.property⟩
    have hmp : MeasurePreserving g (volume : Measure (EuclideanSpace ℝ (Fin d))) volume :=
      g.measurePreserving
    have hpair : torsionPairing ψ₁ = torsionPairing ψ := by
      rw [torsionPairing_def, torsionPairing_def]
      have hae := W1p.value_compAffineIsometryEquivL_ae (p := 2) g hUV (ψ : W1p volume V₂ 2)
      dsimp only [ψ₁]
      rw [integral_congr_ae hae, hUV,
        hmp.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding]
    have henergy : dirichletEnergy ψ₁ = dirichletEnergy ψ := by
      rw [dirichletEnergy_eq_setIntegral, dirichletEnergy_eq_setIntegral]
      have hae := W1p.gradient_compAffineIsometryEquivL_ae (p := 2) g hUV (ψ : W1p volume V₂ 2)
      dsimp only [ψ₁]
      let G : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun y ↦ ‖W1p.gradient (ψ : W1p volume V₂ 2) y‖ ^ 2
      have hae_norm : ∀ᵐ x ∂volume.restrict (V₁ : Set (EuclideanSpace ℝ (Fin d))),
          ‖W1p.gradient (W1p.compAffineIsometryEquivL g hUV (ψ : W1p volume V₂ 2)) x‖ ^ 2 =
            G (g x) := by
        filter_upwards [hae] with x hx
        dsimp only [G]
        rw [hx, LinearIsometryEquiv.norm_map]
      rw [integral_congr_ae hae_norm, hUV,
        hmp.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding G V₂]
    have hJ : torsionFunctional ψ = torsionFunctional ψ₁ := by
      rw [torsionFunctional_def, torsionFunctional_def, hpair, henergy]
    have htest := four_mul_torsionFunctional_le_torsionalRigidity hV₁ ψ₁
    linarith
  linarith

omit [NeZero d] in
private theorem setIntegral_smul_preimage_dilate {V₁ V₂ : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 0 < s) (hUV : V₁ = (fun y : EuclideanSpace ℝ (Fin d) ↦ s⁻¹ • y) ⁻¹' V₂)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hae : ∀ᵐ y ∂volume.restrict V₁, F y = G (s⁻¹ • y)) :
    ∫ y in V₁, F y = s ^ d * ∫ z in V₂, G z := by
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin d) ↦ s⁻¹ • y) :=
    measurableEmbedding_const_smul₀ (inv_ne_zero hs.ne')
  have hmap_vol : Measure.map (fun y : EuclideanSpace ℝ (Fin d) ↦ s⁻¹ • y)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal (s ^ d) • volume := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hs.ne'), finrank_euclideanSpace_fin,
      inv_pow, inv_inv, abs_of_pos (pow_pos hs d)]
  rw [integral_congr_ae hae, hUV, ← hemb.setIntegral_map G V₂, hmap_vol, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hs.le d), smul_eq_mul]

/-- **Scaling law of torsional rigidity**: for `r > 0`, dilating a bounded open set `Ω ⊆ ℝ^d`
(`d ≥ 1`) to `r Ω = {y | r⁻¹ • y ∈ Ω}` scales torsional rigidity by `r ^ (d + 2)`. -/
theorem torsionalRigidity_dilate
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 < r) :
    torsionalRigidity
      (Opens.comap ⟨fun y ↦ r⁻¹ • y, continuous_const_smul r⁻¹⟩ Omega) =
      r ^ (d + 2) * torsionalRigidity Omega := by
  suffices hscale : ∀ (V₁ V₂ : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ),
      0 < s → Bornology.IsBounded (V₁ : Set (EuclideanSpace ℝ (Fin d))) →
      Bornology.IsBounded (V₂ : Set (EuclideanSpace ℝ (Fin d))) →
      (V₁ : Set (EuclideanSpace ℝ (Fin d))) =
        (fun y ↦ s⁻¹ • y) ⁻¹' (V₂ : Set (EuclideanSpace ℝ (Fin d))) →
      s ^ (d + 2) * torsionalRigidity V₂ ≤ torsionalRigidity V₁ by
    let U : Opens (EuclideanSpace ℝ (Fin d)) :=
      Opens.comap ⟨fun y ↦ r⁻¹ • y, continuous_const_smul r⁻¹⟩ Omega
    have hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) := by
      obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
      refine (Metric.isBounded_ball (x := 0) (r := r * R)).subset fun y hy ↦ ?_
      have hy' : r⁻¹ • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := hball hy
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        inv_mul_lt_iff₀ hr] at hy'
      rwa [mem_ball_zero_iff]
    have hle1 : r ^ (d + 2) * torsionalRigidity Omega ≤ torsionalRigidity U :=
      hscale U Omega r hr hU_bdd hOmega rfl
    have hle2 : r⁻¹ ^ (d + 2) * torsionalRigidity U ≤ torsionalRigidity Omega := by
      refine hscale Omega U r⁻¹ (inv_pos.2 hr) hOmega hU_bdd ?_
      ext x; simp [U, smul_smul, inv_mul_cancel₀ hr.ne']
    refine le_antisymm ?_ hle1
    have hmul := mul_le_mul_of_nonneg_left hle2 (pow_nonneg hr.le (d + 2))
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul] at hmul
  intro V₁ V₂ s hs hV₁ _ hUV
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ s⁻¹ • y
  let CL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hfderiv : ∀ y, fderiv ℝ Φ y = CL := fun _ ↦ CL.hasFDerivAt.fderiv
  have hΦ_diff : DifferentiableOn ℝ Φ V₁ := CL.differentiable.differentiableOn
  have hinj : InjOn Φ V₁ := fun _ _ _ _ hxy ↦ smul_right_injective _ (inv_ne_zero hs.ne') hxy
  have hmaps : MapsTo Φ V₁ V₂ := fun _ hy ↦ by rwa [hUV] at hy
  have hL : ∀ y ∈ (V₁ : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ Φ y‖ ≤ s⁻¹ := fun y _ ↦ by
    rw [hfderiv y, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    exact mul_le_of_le_one_right (inv_pos.2 hs).le ContinuousLinearMap.norm_id_le
  have hc_pos : 0 < s⁻¹ ^ d := pow_pos (inv_pos.2 hs) d
  have hdet : ∀ y ∈ (V₁ : Set (EuclideanSpace ℝ (Fin d))), s⁻¹ ^ d ≤ |(fderiv ℝ Φ y).det| :=
    fun y _ ↦ by
      rw [hfderiv y, ContinuousLinearMap.det]
      dsimp only [CL]
      rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
        LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, abs_of_pos hc_pos]
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ s • z
  have hΨ_cont : ContinuousOn Ψ V₂ := (continuous_const_smul s).continuousOn
  have hΨ_maps : MapsTo Ψ V₂ V₁ := fun _ hz ↦ by
    rw [hUV, mem_preimage]; dsimp only [Ψ]; rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hΨΦ : LeftInvOn Ψ Φ V₁ := fun _ _ ↦ by
    dsimp only [Φ, Ψ]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hadj : CL.adjoint = CL := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    dsimp only [CL]
    simp [real_inner_smul_left, real_inner_smul_right]
  rw [torsionalRigidity_def]
  have hsup : sSup (Set.range (torsionFunctional (Omega := V₂))) ≤
      torsionalRigidity V₁ / (4 * s ^ (d + 2)) := by
    refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_
    rintro _ ⟨ψ, rfl⟩
    let w₀ : W1p0 volume V₁ 2 :=
      ⟨W1p.compL Φ (by norm_num) hΦ_diff hinj hmaps hL hc_pos hdet (ψ : W1p volume V₂ 2),
        W1p.compL_mem_w1p0Submodule_of_leftInvOn Φ (by norm_num) hΦ_diff hinj hmaps hL hc_pos
          hdet hΨ_cont hΨ_maps hΨΦ ψ.property⟩
    let w : W1p0 volume V₁ 2 := s ^ 2 • w₀
    have hpair_w₀ : torsionPairing w₀ = s ^ d * torsionPairing ψ := by
      rw [torsionPairing_def, torsionPairing_def]
      exact setIntegral_smul_preimage_dilate hs hUV
        (W1p.value (w₀ : W1p volume V₁ 2)) (W1p.value (ψ : W1p volume V₂ 2))
        (W1p.value_compL_ae Φ (by norm_num) hΦ_diff hinj hmaps hL hc_pos hdet
          (ψ : W1p volume V₂ 2))
    have henergy_w₀ : dirichletEnergy w₀ = s ^ d * (s⁻¹ ^ 2 * dirichletEnergy ψ) := by
      rw [dirichletEnergy_eq_setIntegral, dirichletEnergy_eq_setIntegral, ← integral_const_mul]
      refine setIntegral_smul_preimage_dilate hs hUV
        (fun y ↦ ‖W1p.gradient (w₀ : W1p volume V₁ 2) y‖ ^ 2)
        (fun z ↦ s⁻¹ ^ 2 * ‖W1p.gradient (ψ : W1p volume V₂ 2) z‖ ^ 2) ?_
      filter_upwards [W1p.gradient_compL_ae Φ (by norm_num) hΦ_diff hinj hmaps hL hc_pos hdet
        (ψ : W1p volume V₂ 2)] with y hy
      have hy' : W1p.gradient (w₀ : W1p volume V₁ 2) y =
          (fderiv ℝ Φ y).adjoint (W1p.gradient (ψ : W1p volume V₂ 2) (s⁻¹ • y)) := hy
      rw [hy', hfderiv y, hadj]
      dsimp only [CL]
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hJw : torsionFunctional w = s ^ (d + 2) * torsionFunctional ψ := by
      rw [torsionFunctional_def, torsionFunctional_def, torsionPairing_smul, dirichletEnergy_smul,
        hpair_w₀, henergy_w₀]
      have hs2 : (s ^ 2) ^ 2 * (s ^ d * (s⁻¹ ^ 2 * dirichletEnergy ψ)) =
          s ^ (d + 2) * dirichletEnergy ψ := by
        rw [pow_add, inv_pow]; field_simp [hs.ne']
      rw [hs2, pow_add]; ring
    have htest := four_mul_torsionFunctional_le_torsionalRigidity hV₁ w
    rw [hJw] at htest
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsup (by positivity : 0 ≤ 4 * s ^ (d + 2))
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  linarith

end VariationalCharacterizations

/-! ### Exact Torsion Stress Function and Torsional Rigidity of a Euclidean Ball -/

section BallExactFormula

variable {d : ℕ}

/-- The open Euclidean ball `B(x₀, R)` bundled as an element of
`Opens (EuclideanSpace ℝ (Fin d))`. -/
def ballOpen (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩

theorem ballOpen_def (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ballOpen x₀ R = ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_ballOpen (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball x₀ R := by rfl

@[simp]
theorem mem_ballOpen {x₀ x : EuclideanSpace ℝ (Fin d)} {R : ℝ} :
    x ∈ ballOpen x₀ R ↔ x ∈ Metric.ball x₀ R := by rfl

/-- Every open Euclidean ball `ballOpen x₀ R` is bounded. -/
theorem isBounded_ballOpen (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Bornology.IsBounded (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coe_ballOpen]
  exact Metric.isBounded_ball

variable [NeZero d]

private def ballStressProfile (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (R ^ 2 - ‖y - x₀‖ ^ 2) / (2 * (d : ℝ))

private theorem gradient_ballStressProfile (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (ballStressProfile x₀ R) x = -(1 / (d : ℝ)) • (x - x₀) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h1 : HasDerivAt (fun τ : ℝ ↦ (R ^ 2 - τ) / (2 * (d : ℝ)))
      (-(1 / (2 * (d : ℝ)))) (‖x - x₀‖ ^ 2) := by
    have hlin := ((hasDerivAt_const (‖x - x₀‖ ^ 2) (R ^ 2)).sub
      (hasDerivAt_id (‖x - x₀‖ ^ 2))).div_const (2 * (d : ℝ))
    exact hlin.congr_deriv (by ring)
  have hg := (HasDerivAt.comp_hasGradientAt
    (f := fun τ : ℝ ↦ (R ^ 2 - τ) / (2 * (d : ℝ)))
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2)
    h1 (hasGradientAt_norm_sq_sub x₀ x)).gradient
  refine hg.trans ?_
  rw [smul_smul]
  congr 1
  field_simp [hd]

private theorem laplacian_ballStressProfile (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (ballStressProfile x₀ R) x = -1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  let ρ : ℝ → ℝ := fun τ ↦ (R ^ 2 - τ) / (2 * (d : ℝ))
  have hρ : ContDiff ℝ 2 ρ := (contDiff_const.sub contDiff_id).div_const _
  have hcomp : ballStressProfile x₀ R =
      fun y ↦ (fun z : EuclideanSpace ℝ (Fin d) ↦ ρ (‖z‖ ^ 2)) (y + (-x₀)) := by
    ext y; simp [ballStressProfile, ρ, sub_eq_add_neg]
  have hderiv1 : deriv ρ = fun _ ↦ -(1 / (2 * (d : ℝ))) := by
    ext τ
    have hlin := ((hasDerivAt_const τ (R ^ 2)).sub (hasDerivAt_id τ)).div_const (2 * (d : ℝ))
    exact (hlin.congr_deriv (by ring)).deriv
  have hderiv2 : deriv (deriv ρ) = fun _ ↦ 0 := by
    rw [hderiv1]; ext τ; exact deriv_const τ _
  rw [hcomp,
    congrFun (laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin d) ↦ ρ (‖z‖ ^ 2)) (-x₀)) x,
    hρ.contDiffAt.laplacian_comp_norm_sq, hderiv2, hderiv1, finrank_euclideanSpace_fin]
  field_simp [hd]; ring

private theorem eventuallyEq_of_measure_eq {α β : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (hμ : μ₁ = μ₂) {f g : α → β} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := by
  rw [hμ]; exact h

/-- **Exact torsion stress function of an open Euclidean ball**: on `B(x₀, R) ⊆ ℝ^d` (`d ≥ 1`,
`R > 0`), `u_{B(x₀, R)}(x) = (R² - ‖x - x₀‖²) / (2d)` almost everywhere. -/
theorem value_torsionStressFunction_ball_ae (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    W1p.value (torsionStressFunction (isBounded_ballOpen x₀ R) : W1p volume (ballOpen x₀ R) 2)
      =ᵐ[volume.restrict (Metric.ball x₀ R)]
      fun x ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (d : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let B : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ballOpen x₀ R
  have : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
        (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    isFiniteMeasure_restrict.2 (isBounded_ballOpen x₀ R).measure_lt_top.ne
  have hw_smooth : ContDiff ℝ 2 (ballStressProfile x₀ R) :=
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)
  have hw_front : ∀ x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ballStressProfile x₀ R x = 0 := by
    intro x hx
    rw [show (B : Set _) = Metric.ball x₀ R from coe_ballOpen x₀ R,
      frontier_ball x₀ hR.ne', mem_sphere_iff_norm] at hx
    simp [ballStressProfile, hx]
  have hsol : IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 0
      (Lp.const 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) (1 : ℝ))
      (torsionStressFunction (isBounded_ballOpen x₀ R)) :=
    (isTorsionStressFunction_iff_isWeakSolutionDirichlet _).1
      (isTorsionStressFunction_torsionStressFunction (isBounded_ballOpen x₀ R))
  have hf : Lp.const 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) (1 : ℝ)
      =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))]
      -Δ (ballStressProfile x₀ R) := by
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) (1 : ℝ)] with x hx
    rw [hx, Function.const_apply, Pi.neg_apply, laplacian_ballStressProfile x₀ R x, neg_neg]
  have hae := hsol.value_ae_eq_of_contDiffOn
    (by rw [show (B : Set _) = ball x₀ R from coe_ballOpen x₀ R] : (B : Set _) ⊆ ball x₀ R)
    hw_smooth.contDiffOn hw_smooth.continuous.continuousOn hw_front hf
  exact eventuallyEq_of_measure_eq
    (by rw [show (B : Set _) = Metric.ball x₀ R from coe_ballOpen x₀ R]) hae

/-- **Exact weak gradient of the ball torsion stress function**: on `B(x₀, R) ⊆ ℝ^d` (`d ≥ 1`,
`R > 0`), `∇u_{B(x₀, R)}(x) = -(1 / d) • (x - x₀)` almost everywhere. -/
theorem gradient_torsionStressFunction_ball_ae (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) :
    W1p.gradient (torsionStressFunction (isBounded_ballOpen x₀ R) : W1p volume (ballOpen x₀ R) 2)
      =ᵐ[volume.restrict (Metric.ball x₀ R)]
      fun x ↦ -(1 / (d : ℝ)) • (x - x₀) := by
  have hw_smooth : ContDiff ℝ 1 (ballStressProfile x₀ R) :=
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)
  obtain ⟨v, hv_val, hv_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ballOpen x₀ R) (p := 2) isOpen_univ hw_smooth.contDiffOn
    (isCompact_closedBall x₀ R) (by rw [coe_ballOpen]; exact ball_subset_closedBall) (subset_univ _)
  have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d))) = volume.restrict (Metric.ball x₀ R) := by
    rw [coe_ballOpen]
  have hval_u : W1p.value (torsionStressFunction (isBounded_ballOpen x₀ R) :
      W1p volume (ballOpen x₀ R) 2) =ᵐ[volume.restrict (ballOpen x₀ R : Set _)]
      ballStressProfile x₀ R :=
    eventuallyEq_of_measure_eq hres (value_torsionStressFunction_ball_ae x₀ hR)
  have hveq : (torsionStressFunction (isBounded_ballOpen x₀ R) : W1p volume (ballOpen x₀ R) 2) =
      v := W1p.ext_value (Lp.ext (hval_u.trans hv_val.symm))
  rw [hveq]
  have hv_grad' : W1p.gradient v =ᵐ[volume.restrict (Metric.ball x₀ R)]
      ∇ (ballStressProfile x₀ R) :=
    eventuallyEq_of_measure_eq hres.symm hv_grad
  filter_upwards [hv_grad'] with x hx
  rw [hx, gradient_ballStressProfile x₀ R x]

/-- **Exact torsional rigidity of an open Euclidean ball**: for `d ≥ 1`, `x₀ ∈ ℝ^d`, and `R > 0`,
`T(B(x₀, R)) = 4 |B(0, 1)| R ^ (d + 2) / (d * (d + 2))`. -/
theorem torsionalRigidity_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    torsionalRigidity (ballOpen x₀ R) =
      4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ (d + 2) /
        ((d : ℝ) * ((d : ℝ) + 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d))) = volume.restrict (Metric.ball x₀ R) := by
    rw [coe_ballOpen]
  have hint_eq : (∫ x in (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (torsionStressFunction (isBounded_ballOpen x₀ R) :
        W1p volume (ballOpen x₀ R) 2) x) =
      ∫ x in Metric.ball x₀ R, (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (d : ℝ)) := by
    have hae : W1p.value (torsionStressFunction (isBounded_ballOpen x₀ R) :
        W1p volume (ballOpen x₀ R) 2) =ᵐ[volume.restrict (ballOpen x₀ R : Set _)]
        fun x ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (d : ℝ)) :=
      eventuallyEq_of_measure_eq hres (value_torsionStressFunction_ball_ae x₀ hR)
    rw [integral_congr_ae hae, coe_ballOpen]
  rw [torsionalRigidity_eq_four_mul_integral_torsionStressFunction (isBounded_ballOpen x₀ R),
    hint_eq, setIntegral_ball_eq_setIntegral_ball_zero_add _ x₀ R]
  simp only [add_sub_cancel_right]
  have hf_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (R ^ 2 - ‖y‖ ^ 2) / (2 * (d : ℝ)))
      (Metric.ball 0 R) volume :=
    ((((continuous_const.sub (continuous_norm.pow 2)).div_const _).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
  rw [setIntegral_ball_zero_eq_integral_Ioo hf_int, finrank_euclideanSpace_fin]
  let S : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ
  have hsphere : S = (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have h1 := integral_Ioo_pow_mul_toSphere_real_univ
      (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (R := 1)
    rw [finrank_euclideanSpace_fin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
      Nat.sub_add_cancel hd1, Nat.cast_pred hd1, sub_add_cancel, one_pow,
      zero_pow (NeZero.ne d), sub_zero, one_div_mul_eq_div] at h1
    dsimp only [S]
    exact ((div_eq_iff hd_pos.ne').1 h1).trans (mul_comm _ _)
  have hpolar : (∫ s in Ioo 0 R, s ^ (d - 1) •
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (R ^ 2 - ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ ^ 2) / (2 * (d : ℝ)) ∂volume.toSphere) =
      ∫ s in Ioo 0 R, S / (2 * (d : ℝ)) * (R ^ 2 * s ^ (d - 1) - s ^ (d + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul]
    have hpow : s ^ (d - 1) * s ^ 2 = s ^ (d + 1) := by
      rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
    dsimp only [S]
    linear_combination (S / (2 * (d : ℝ))) * (-hpow)
  rw [hpolar, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ R ^ 2 * s ^ (d - 1)) volume 0 R :=
    (continuous_const.mul (continuous_pow (d - 1))).intervalIntegrable 0 R
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (d + 1)) volume 0 R :=
    (continuous_pow (d + 1)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, Nat.sub_add_cancel hd1, Nat.cast_pred hd1, sub_add_cancel,
    zero_pow (NeZero.ne d), zero_pow (by positivity : d + 1 + 1 ≠ 0), sub_zero, sub_zero,
    hsphere]
  push_cast
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hpow1 : R ^ 2 * R ^ d = R ^ (d + 2) := by rw [pow_add]; ring
  field_simp [hd_pos.ne', hd2]
  linear_combination 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    ((d : ℝ) + 2) * hpow1

/-- **Negative separation witness for `IsTorsionStressFunction`**: on any nonempty open ball
`B(x₀, R) ⊆ ℝ^d` (`d ≥ 1`, `R > 0`), `0 ∈ W^{1,2}_0(B(x₀, R))` is not a torsion stress function. -/
theorem not_isTorsionStressFunction_zero_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) :
    ¬ IsTorsionStressFunction (ballOpen x₀ R) 0 := by
  intro h0
  have heq := eq_torsionStressFunction_of_isTorsionStressFunction (isBounded_ballOpen x₀ R) h0
  exact torsionStressFunction_ne_zero (isBounded_ballOpen x₀ R) (nonempty_ball.2 hR) heq.symm

/-- **Strict non-maximality of the zero test function**: on `B(x₀, R) ⊆ ℝ^d` (`d ≥ 1`, `R > 0`),
`4 J_{B(x₀, R)}(0) = 0 < T(B(x₀, R))`. -/
theorem torsionFunctional_zero_lt_torsionalRigidity_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) :
    4 * torsionFunctional (0 : W1p0 volume (ballOpen x₀ R) 2) <
      torsionalRigidity (ballOpen x₀ R) := by
  rw [torsionFunctional_zero, mul_zero]
  exact torsionalRigidity_pos (isBounded_ballOpen x₀ R) (nonempty_ball.2 hR)

/-- Non-vacuity witness: on the planar unit disk `B(0, 1) ⊆ ℝ²`, `IsTorsionStressFunction` is
nontrivially inhabited and separated from `0`. -/
theorem exists_and_exists_not_isTorsionStressFunction_unitDisk :
    (∃ u : W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) 2,
      IsTorsionStressFunction (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) u) ∧
    (∃ u : W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) 2,
      ¬ IsTorsionStressFunction (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) u) :=
  ⟨⟨torsionStressFunction (isBounded_ballOpen 0 1),
    isTorsionStressFunction_torsionStressFunction (isBounded_ballOpen 0 1)⟩,
   ⟨0, not_isTorsionStressFunction_zero_ball 0 zero_lt_one⟩⟩

end BallExactFormula

end PDE

end TauCeti
