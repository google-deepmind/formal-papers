/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Real

import PaperLib.Optimization.Conic.FinitelyGenerated
import PaperLib.Optimization.LinearProgramming.StrongDuality
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Parametric Right-Hand-Side Linear Programming

This module develops sensitivity and epigraph geometry for linear programs parameterized by a
scalar right-hand-side budget $D \in \mathbb{R}$:
\[
  v(D) \coloneqq \inf \bigl\{\langle c, x \rangle \;\big|\;
    A x = b,\ \langle a, x \rangle \le D,\ x \ge 0\bigr\}.
\]

Using slack-variable reduction to standard form, unconditional linear programming strong duality,
and Minkowski--Weyl finite generation for the homogenized dual polyhedral cone, we establish that
whenever $v(D_0)$ is finite at a single budget $D_0$, the optimal value function $D \mapsto v(D)$
is realized on the feasible domain
$\{D \in \mathbb{R} \mid \exists x,\ A x = b \wedge \langle a, x \rangle \le D \wedge x \ge 0\}$
as the pointwise maximum of a finite nonempty family of antitone affine functionals, and is
consequently convex, antitone, continuous, and piecewise affine. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearProgramming.IsParamRhsFeasible`: primal feasibility predicate for a parametric
  right-hand-side linear program.
* `PaperLib.LinearProgramming.paramRhsOptVal`: real-valued optimal objective `v(D)` defined via
  `sInf`.

## Main results

* `PaperLib.LinearProgramming.isParamRhsFeasible_iff`,
  `PaperLib.LinearProgramming.IsParamRhsFeasible.mulVec_eq`,
  `PaperLib.LinearProgramming.IsParamRhsFeasible.dotProduct_le`,
  `PaperLib.LinearProgramming.IsParamRhsFeasible.nonneg`,
  `PaperLib.LinearProgramming.IsParamRhsFeasible.mono_rhs`: characterization and basic API for
  parametric right-hand-side feasibility.
* `PaperLib.LinearProgramming.paramRhsOptVal_le_of_feasible`,
  `PaperLib.LinearProgramming.exists_isParamRhsFeasible_dotProduct_eq`,
  `PaperLib.LinearProgramming.bddBelow_paramRhs_of_feasible`: attainment and uniform lower
  boundedness of the primal objective across all budgets.
* `PaperLib.LinearProgramming.exists_finset_affine_eq_paramRhsOptVal`,
  `PaperLib.LinearProgramming.convex_paramRhsFeasibleSet`,
  `PaperLib.LinearProgramming.convexOn_paramRhsOptVal`,
  `PaperLib.LinearProgramming.antitoneOn_paramRhsOptVal`,
  `PaperLib.LinearProgramming.continuousOn_paramRhsOptVal`,
  `PaperLib.LinearProgramming.exists_affine_mem_eq_paramRhsOptVal`: finite antitone affine
  envelope representation, convexity, antitonicity, continuity, and piecewise-affine selection on
  the feasible budget domain.

## References

* T. Gal, *Postoptimal Analyses, Parametric Programming, and Related Topics*, Walter de Gruyter,
  1994, doi:10.1515/9783110871203.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.

## Tags

linear programming, parametric optimization, sensitivity analysis, Minkowski-Weyl, piecewise affine
-/

public section

open scoped Matrix

namespace PaperLib.LinearProgramming

/-! ### Parametric right-hand-side feasibility and optimal value -/

section Defs

variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a parametric right-hand-side linear program:
`A *ᵥ x = b`, `a ⬝ᵥ x ≤ D`, and `0 ≤ x j` for all `j`. -/
@[expose] def IsParamRhsFeasible (A : Matrix m n R) (b : m → R) (a : n → R) (D : R) (x : n → R) :
    Prop :=
  A *ᵥ x = b ∧ a ⬝ᵥ x ≤ D ∧ ∀ j, 0 ≤ x j

/-- Definitional unfolding of `IsParamRhsFeasible`. -/
theorem isParamRhsFeasible_def (A : Matrix m n R) (b : m → R) (a : n → R) (D : R) (x : n → R) :
    IsParamRhsFeasible A b a D x = (A *ᵥ x = b ∧ a ⬝ᵥ x ≤ D ∧ ∀ j, 0 ≤ x j) := rfl

/-- Characterization of `IsParamRhsFeasible`. -/
theorem isParamRhsFeasible_iff {A : Matrix m n R} {b : m → R} {a : n → R} {D : R} {x : n → R} :
    IsParamRhsFeasible A b a D x ↔ A *ᵥ x = b ∧ a ⬝ᵥ x ≤ D ∧ ∀ j, 0 ≤ x j := Iff.rfl

/-- Equality constraint from `IsParamRhsFeasible`. -/
theorem IsParamRhsFeasible.mulVec_eq {A : Matrix m n R} {b : m → R} {a : n → R} {D : R}
    {x : n → R} (hx : IsParamRhsFeasible A b a D x) : A *ᵥ x = b := hx.1

/-- Budget inequality from `IsParamRhsFeasible`. -/
theorem IsParamRhsFeasible.dotProduct_le {A : Matrix m n R} {b : m → R} {a : n → R} {D : R}
    {x : n → R} (hx : IsParamRhsFeasible A b a D x) : a ⬝ᵥ x ≤ D := hx.2.1

/-- Nonnegativity from `IsParamRhsFeasible`. -/
theorem IsParamRhsFeasible.nonneg {A : Matrix m n R} {b : m → R} {a : n → R} {D : R}
    {x : n → R} (hx : IsParamRhsFeasible A b a D x) (j : n) : 0 ≤ x j := hx.2.2 j

/-- Monotonicity of `IsParamRhsFeasible` with respect to relaxing the budget `D₁ ≤ D₂`. -/
theorem IsParamRhsFeasible.mono_rhs {A : Matrix m n R} {b : m → R} {a : n → R} {D₁ D₂ : R}
    {x : n → R} (hx : IsParamRhsFeasible A b a D₁ x) (hD : D₁ ≤ D₂) :
    IsParamRhsFeasible A b a D₂ x :=
  ⟨hx.1, hx.2.1.trans hD, hx.2.2⟩

end Defs

section OptVal

variable {m n : Type*} [Fintype n]

/-- Optimal objective value `inf {c ⬝ᵥ x | A *ᵥ x = b ∧ a ⬝ᵥ x ≤ D ∧ 0 ≤ x}` of a parametric
right-hand-side linear program over `ℝ`. -/
@[expose] noncomputable def paramRhsOptVal (A : Matrix m n ℝ) (b : m → ℝ) (a c : n → ℝ)
    (D : ℝ) : ℝ :=
  sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D x})

/-- Definitional unfolding of `paramRhsOptVal`. -/
theorem paramRhsOptVal_def (A : Matrix m n ℝ) (b : m → ℝ) (a c : n → ℝ) (D : ℝ) :
    paramRhsOptVal A b a c D =
      sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D x}) := rfl

private def slackMat (A : Matrix m n ℝ) (a : n → ℝ) : Matrix (m ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.of fun r col ↦ match r, col with
    | .inl i, .inl j => A i j
    | .inl _, .inr _ => 0
    | .inr _, .inl j => a j
    | .inr _, .inr _ => 1

private def slackRhs (b : m → ℝ) (D : ℝ) : m ⊕ Unit → ℝ :=
  Sum.elim b (fun _ ↦ D)

private def slackCost (c : n → ℝ) : n ⊕ Unit → ℝ :=
  Sum.elim c (fun _ ↦ 0)

private lemma slackMat_mulVec_elim (A : Matrix m n ℝ) (a : n → ℝ) (x : n → ℝ) (s : ℝ) :
    slackMat A a *ᵥ Sum.elim x (fun _ ↦ s) = Sum.elim (A *ᵥ x) (fun _ ↦ a ⬝ᵥ x + s) := by
  ext r
  cases r <;> simp [slackMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma slackCost_dotProduct (c : n → ℝ) (x' : n ⊕ Unit → ℝ) :
    slackCost c ⬝ᵥ x' = c ⬝ᵥ (fun j ↦ x' (.inl j)) := by
  simp [slackCost, dotProduct, Fintype.sum_sum_type]

private lemma slackCost_dotProduct_elim (c : n → ℝ) (x : n → ℝ) (s : ℝ) :
    slackCost c ⬝ᵥ Sum.elim x (fun _ ↦ s) = c ⬝ᵥ x := by
  simp [slackCost, dotProduct, Fintype.sum_sum_type]

private lemma of_slack_feasible (A : Matrix m n ℝ) (b : m → ℝ) (a : n → ℝ) (D : ℝ)
    {x' : n ⊕ Unit → ℝ}
    (hx' : _root_.LinearProgramming.IsPrimalFeasible (slackMat A a) (slackRhs b D) x') :
    IsParamRhsFeasible A b a D (fun j ↦ x' (.inl j)) := by
  refine ⟨funext fun i ↦ ?_, ?_, fun j ↦ hx'.nonneg (.inl j)⟩
  · have hi := congrFun hx'.mulVec_eq (.inl i)
    simpa [slackMat, slackRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
  · have hu := congrFun hx'.mulVec_eq (.inr ())
    simp only [slackMat, slackRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inr, Fintype.sum_unique, one_mul] at hu
    have hs0 : 0 ≤ x' (.inr ()) := hx'.nonneg (.inr ())
    change (∑ j, a j * x' (.inl j)) ≤ D
    linarith

private lemma isPrimalFeasible_slack_elim (A : Matrix m n ℝ) (b : m → ℝ) (a : n → ℝ) (D : ℝ)
    {x : n → ℝ} (hx : IsParamRhsFeasible A b a D x) :
    _root_.LinearProgramming.IsPrimalFeasible (slackMat A a) (slackRhs b D)
      (Sum.elim x (fun _ ↦ D - a ⬝ᵥ x)) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [slackMat_mulVec_elim]
    ext r
    cases r <;> simp [slackRhs, hx.mulVec_eq]
  · cases k with
    | inl j => exact hx.nonneg j
    | inr _ => exact sub_nonneg.mpr hx.dotProduct_le

private lemma exists_paramRhs_iff_exists_slack (A : Matrix m n ℝ) (b : m → ℝ) (a : n → ℝ) (D : ℝ) :
    (∃ x, IsParamRhsFeasible A b a D x) ↔
      ∃ x', _root_.LinearProgramming.IsPrimalFeasible (slackMat A a) (slackRhs b D) x' := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, isPrimalFeasible_slack_elim A b a D hx⟩
  · rintro ⟨x', hx'⟩
    exact ⟨fun j ↦ x' (.inl j), of_slack_feasible A b a D hx'⟩

private lemma paramRhsOptVal_eq_slack (A : Matrix m n ℝ) (b : m → ℝ) (a c : n → ℝ) (D : ℝ) :
    paramRhsOptVal A b a c D =
      sInf ((slackCost c ⬝ᵥ ·) ''
        {x' | _root_.LinearProgramming.IsPrimalFeasible (slackMat A a) (slackRhs b D) x'}) := by
  rw [paramRhsOptVal_def]
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, isPrimalFeasible_slack_elim A b a D hx, slackCost_dotProduct_elim c x _⟩
  · rintro ⟨x', hx', rfl⟩
    exact ⟨fun j ↦ x' (.inl j), of_slack_feasible A b a D hx', (slackCost_dotProduct c x').symm⟩

private lemma bddBelow_slack_of_bddBelow (A : Matrix m n ℝ) (b : m → ℝ) (a c : n → ℝ) (D : ℝ)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D x})) :
    BddBelow ((slackCost c ⬝ᵥ ·) ''
      {x' | _root_.LinearProgramming.IsPrimalFeasible (slackMat A a) (slackRhs b D) x'}) := by
  obtain ⟨δ, hδ⟩ := hbdd
  refine ⟨δ, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  change δ ≤ slackCost c ⬝ᵥ x'
  rw [slackCost_dotProduct]
  exact hδ ⟨_, of_slack_feasible A b a D hx', rfl⟩

/-- Any feasible point upper-bounds `paramRhsOptVal` when the primal objective image is bounded
below. -/
theorem paramRhsOptVal_le_of_feasible {A : Matrix m n ℝ} {b : m → ℝ} {a c : n → ℝ} {D : ℝ}
    {x : n → ℝ} (hx : IsParamRhsFeasible A b a D x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsParamRhsFeasible A b a D x'})) :
    paramRhsOptVal A b a c D ≤ c ⬝ᵥ x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Whenever a parametric right-hand-side LP is feasible and bounded below at `D`, the infimum
`paramRhsOptVal A b a c D` is attained by some feasible vector `x`. -/
theorem exists_isParamRhsFeasible_dotProduct_eq [Finite m] {A : Matrix m n ℝ} {b : m → ℝ}
    {a c : n → ℝ} {D : ℝ} (hfeas : ∃ x, IsParamRhsFeasible A b a D x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D x})) :
    ∃ x, IsParamRhsFeasible A b a D x ∧ c ⬝ᵥ x = paramRhsOptVal A b a c D := by
  have : Fintype m := Fintype.ofFinite m
  have hfeas' := (exists_paramRhs_iff_exists_slack A b a D).1 hfeas
  have hbdd' := bddBelow_slack_of_bddBelow A b a c D hbdd
  obtain ⟨x', hx'opt⟩ :=
    @_root_.LinearProgramming.exists_isPrimalOptimal_of_bddBelow (m ⊕ Unit) (n ⊕ Unit) _ _
      (slackMat A a) (slackRhs b D) (slackCost c) hfeas' hbdd'
  refine ⟨fun j ↦ x' (.inl j), of_slack_feasible A b a D hx'opt.isPrimalFeasible, ?_⟩
  rw [paramRhsOptVal_eq_slack, ← hx'opt.dotProduct_eq_sInf, slackCost_dotProduct]

/-- If the parametric right-hand-side LP is feasible and bounded below at some `D₀`, then its
primal objective image is bounded below at every budget `D : ℝ`. -/
theorem bddBelow_paramRhs_of_feasible [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {a c : n → ℝ}
    {D₀ : ℝ} (hfeas₀ : ∃ x, IsParamRhsFeasible A b a D₀ x)
    (hbdd₀ : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D₀ x})) (D : ℝ) :
    BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D x}) := by
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨δ, hδ⟩ := bddBelow_slack_of_bddBelow A b a c D₀ hbdd₀
  have hfeas₀' := (exists_paramRhs_iff_exists_slack A b a D₀).1 hfeas₀
  obtain ⟨y₀, hy₀, _⟩ :=
    _root_.LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hfeas₀'
      fun x' hx' ↦ hδ ⟨x', hx', rfl⟩
  refine ⟨slackRhs b D ⬝ᵥ y₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := isPrimalFeasible_slack_elim A b a D hx
  simpa [slackCost_dotProduct_elim] using _root_.LinearProgramming.weak_duality hx' hy₀

end OptVal

/-! ### Polyhedral piecewise-affine sensitivity via Minkowski--Weyl duality -/

section SensitivityHelpers

variable {m n : Type*}

private noncomputable def dualHomFunctional [Fintype m] (A : Matrix m n ℝ) (a c : n → ℝ) :
    (n ⊕ Unit) ⊕ Unit → Module.Dual ℝ ((m ⊕ Unit → ℝ) × ℝ)
  | .inl k =>
    { toFun := fun p ↦ p.2 * slackCost c k - ((slackMat A a)ᵀ *ᵥ p.1) k
      map_add' := fun p q ↦ by simp [Matrix.mulVec_add]; ring
      map_smul' := fun r p ↦ by simp [Matrix.mulVec_smul]; ring }
  | .inr () =>
    { toFun := fun p ↦ p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def dualHomCone [Fintype m] (A : Matrix m n ℝ) (a c : n → ℝ) :
    PointedCone ℝ ((m ⊕ Unit → ℝ) × ℝ) :=
  PointedCone.dual LinearMap.id (Set.range (dualHomFunctional A a c))

private lemma dualHomCone_fg [Fintype m] [Finite n] (A : Matrix m n ℝ) (a c : n → ℝ) :
    (dualHomCone A a c).FG := by
  classical
  have hfin : (Set.range (dualHomFunctional A a c)).Finite := Set.finite_range _
  have hdualFG : PointedCone.DualFG
      (LinearMap.id : Module.Dual ℝ ((m ⊕ Unit → ℝ) × ℝ) →ₗ[ℝ]
        Module.Dual ℝ ((m ⊕ Unit → ℝ) × ℝ)) (dualHomCone A a c) :=
    ⟨hfin.toFinset, by simp [dualHomCone]⟩
  exact hdualFG.fg

private lemma mem_dualHomCone_iff [Fintype m] (A : Matrix m n ℝ) (a c : n → ℝ)
    (p : (m ⊕ Unit → ℝ) × ℝ) :
    p ∈ dualHomCone A a c ↔ 0 ≤ p.2 ∧ ∀ k, ((slackMat A a)ᵀ *ᵥ p.1) k ≤ p.2 * slackCost c k := by
  rw [dualHomCone, PointedCone.mem_dual]
  constructor
  · intro h
    refine ⟨?_, fun k ↦ ?_⟩
    · have hr : dualHomFunctional A a c (.inr ()) ∈ Set.range (dualHomFunctional A a c) :=
        ⟨.inr (), rfl⟩
      simpa [dualHomFunctional] using h hr
    · have hk : dualHomFunctional A a c (.inl k) ∈ Set.range (dualHomFunctional A a c) :=
        ⟨.inl k, rfl⟩
      have hval := h hk
      simp only [LinearMap.id_apply, dualHomFunctional, LinearMap.coe_mk, AddHom.coe_mk,
        sub_nonneg] at hval
      exact hval
  · rintro ⟨ht, hk⟩ f ⟨idx, rfl⟩
    cases idx with
    | inl k =>
      simp only [LinearMap.id_apply, dualHomFunctional, LinearMap.coe_mk, AddHom.coe_mk,
        sub_nonneg]
      exact hk k
    | inr _ =>
      simpa [dualHomFunctional] using ht

private lemma isDualFeasible_inv_smul_of_mem_dualHomCone [Fintype m] (A : Matrix m n ℝ)
    (a c : n → ℝ) {p : (m ⊕ Unit → ℝ) × ℝ} (hp : p ∈ dualHomCone A a c) (hp2 : 0 < p.2) :
    _root_.LinearProgramming.IsDualFeasible (slackMat A a) (slackCost c) (p.2⁻¹ • p.1) := by
  intro k
  have hk := ((mem_dualHomCone_iff A a c p).1 hp).2 k
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  calc p.2⁻¹ * ((slackMat A a)ᵀ *ᵥ p.1) k
      ≤ p.2⁻¹ * (p.2 * slackCost c k) := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hp2.le)
    _ = slackCost c k := inv_mul_cancel_left₀ hp2.ne' _

end SensitivityHelpers

section Sensitivity

variable {m n : Type*} [Fintype n]

private lemma dotProduct_recession_nonpos_of_mem_dualHomCone [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {a c : n → ℝ} {D : ℝ}
    (hfeas : ∃ x', _root_.LinearProgramming.IsPrimalFeasible (slackMat A a) (slackRhs b D) x')
    {y₀ : m ⊕ Unit → ℝ}
    (hy₀ : _root_.LinearProgramming.IsDualFeasible (slackMat A a) (slackCost c) y₀)
    {p : (m ⊕ Unit → ℝ) × ℝ} (hp : p ∈ dualHomCone A a c) (hp2 : p.2 = 0) :
    slackRhs b D ⬝ᵥ p.1 ≤ 0 := by
  by_contra hpos_ray
  push Not at hpos_ray
  obtain ⟨x', hx'⟩ := hfeas
  have hray_feas : ∀ t : ℝ, 0 ≤ t →
      _root_.LinearProgramming.IsDualFeasible (slackMat A a) (slackCost c) (y₀ + t • p.1) := by
    intro t ht k
    have hk0 := hy₀ k
    have hkp := ((mem_dualHomCone_iff A a c p).1 hp).2 k
    rw [hp2, zero_mul] at hkp
    change (((slackMat A a)ᵀ *ᵥ (y₀ + t • p.1)) k) ≤ slackCost c k
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul_nonpos : t * ((slackMat A a)ᵀ *ᵥ p.1) k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hkp
    linarith
  let M : ℝ := (slackCost c ⬝ᵥ x' - slackRhs b D ⬝ᵥ y₀ + 1) / (slackRhs b D ⬝ᵥ p.1)
  have hM_nonneg : 0 ≤ M := by
    have hwd := _root_.LinearProgramming.weak_duality hx' hy₀
    exact div_nonneg (by linarith) hpos_ray.le
  have hwd_ray := _root_.LinearProgramming.weak_duality hx' (hray_feas M hM_nonneg)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hwd_ray
  have hcancel : M * (slackRhs b D ⬝ᵥ p.1) = slackCost c ⬝ᵥ x' - slackRhs b D ⬝ᵥ y₀ + 1 :=
    div_mul_cancel₀ _ hpos_ray.ne'
  linarith

private noncomputable def dualAffineFunctional [Fintype m] (b : m → ℝ) (y : m ⊕ Unit → ℝ) :
    ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.mk (fun D ↦ b ⬝ᵥ (fun i ↦ y (.inl i)) + y (.inr ()) * D)
    (LinearMap.mulLeft ℝ (y (.inr ())))
    (fun D₁ D₂ ↦ by simp [mul_add]; ring)

private lemma dualAffineFunctional_apply [Fintype m] (b : m → ℝ) (y : m ⊕ Unit → ℝ) (D : ℝ) :
    dualAffineFunctional b y D = slackRhs b D ⬝ᵥ y := by
  simp [dualAffineFunctional, slackRhs, dotProduct, Fintype.sum_sum_type, mul_comm]

/-- **Polyhedral piecewise-affine representation**: whenever a parametric right-hand-side linear
program over `ℝ` is feasible and bounded below at some `D₀`, there exists a nonempty finite family
`ℱ : Finset (ℝ →ᵃ[ℝ] ℝ)` of antitone affine functionals such that on the entire feasible domain
`{D : ℝ | ∃ x, IsParamRhsFeasible A b a D x}`, the optimal objective `paramRhsOptVal A b a c D`
coincides with the pointwise maximum `ℱ.sup' hℱ (fun φ ↦ φ D)`. -/
theorem exists_finset_affine_eq_paramRhsOptVal [Finite m] {A : Matrix m n ℝ} {b : m → ℝ}
    {a c : n → ℝ} {D₀ : ℝ} (hfeas₀ : ∃ x, IsParamRhsFeasible A b a D₀ x)
    (hbdd₀ : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D₀ x})) :
    ∃ (ℱ : Finset (ℝ →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      (∀ φ ∈ ℱ, Antitone φ) ∧
        ∀ D : ℝ, (∃ x, IsParamRhsFeasible A b a D x) →
          paramRhsOptVal A b a c D = ℱ.sup' hℱ (fun φ ↦ φ D) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  -- Step 1: Apply Minkowski--Weyl finite generation to the homogenized dual cone.
  obtain ⟨L, hL⟩ := dualHomCone_fg A a c
  have hL_memC : ∀ p ∈ L, p ∈ dualHomCone A a c := fun p hp ↦ by
    rw [← hL]
    exact Submodule.subset_span hp
  obtain ⟨δ, hδ⟩ := bddBelow_slack_of_bddBelow A b a c D₀ hbdd₀
  have hfeas₀' := (exists_paramRhs_iff_exists_slack A b a D₀).1 hfeas₀
  obtain ⟨y₀, hy₀, _⟩ :=
    _root_.LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hfeas₀'
      fun x' hx' ↦ hδ ⟨x', hx', rfl⟩
  -- Step 2: Partition generators into positive-height vertices `V` and recession rays `R`.
  let V : Finset ((m ⊕ Unit → ℝ) × ℝ) := L.filter (fun p ↦ 0 < p.2)
  let R : Finset ((m ⊕ Unit → ℝ) × ℝ) := L.filter (fun p ↦ p.2 = 0)
  have hy₀_memC : (y₀, (1 : ℝ)) ∈ dualHomCone A a c :=
    (mem_dualHomCone_iff A a c _).2 ⟨zero_le_one, fun k ↦ by simpa using hy₀ k⟩
  have hV_nonempty : V.Nonempty := by
    by_contra hV_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hV_empty
    have hy₀_span : (y₀, (1 : ℝ)) ∈
        Submodule.span (Nonneg ℝ) (L : Set ((m ⊕ Unit → ℝ) × ℝ)) := by
      simpa [hL] using hy₀_memC
    have hzero : (y₀, (1 : ℝ)).2 = 0 := by
      refine Submodule.span_induction (p := fun p _ ↦ p.2 = 0) ?_ rfl ?_ ?_ hy₀_span
      · intro p hp
        have hp0 : 0 ≤ p.2 := ((mem_dualHomCone_iff A a c p).1 (hL_memC p hp)).1
        rcases hp0.eq_or_lt with h0 | hpos
        · exact h0.symm
        · exfalso
          have hpV : p ∈ V := Finset.mem_filter.2 ⟨hp, hpos⟩
          rw [hV_empty] at hpV
          exact Finset.notMem_empty p hpV
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro r u _ hu; simp [hu]
    norm_num at hzero
  set vertexDual : (m ⊕ Unit → ℝ) × ℝ → m ⊕ Unit → ℝ := fun p ↦ p.2⁻¹ • p.1
  have hvertex_feas : ∀ p ∈ V,
      _root_.LinearProgramming.IsDualFeasible (slackMat A a) (slackCost c) (vertexDual p) :=
    fun p hpV ↦
      isDualFeasible_inv_smul_of_mem_dualHomCone A a c
        (hL_memC p (Finset.mem_filter.1 hpV).1) (Finset.mem_filter.1 hpV).2
  -- Step 3: Build the finite antitone affine family `ℱ` from normalized vertices `V`.
  let ℱ : Finset (ℝ →ᵃ[ℝ] ℝ) := V.image (fun p ↦ dualAffineFunctional b (vertexDual p))
  have hℱ : ℱ.Nonempty := hV_nonempty.image _
  refine ⟨ℱ, hℱ, ?_, ?_⟩
  · intro φ hφ D₁ D₂ hD
    obtain ⟨p, hpV, rfl⟩ := Finset.mem_image.1 hφ
    have hy := hvertex_feas p hpV (.inr ())
    simp only [slackMat, slackCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, one_mul, zero_add] at hy
    simp only [dualAffineFunctional, AffineMap.coe_mk]
    linarith [mul_le_mul_of_nonneg_right hD (by linarith : -vertexDual p (.inr ()) ≥ 0)]
  -- Step 4: Match `paramRhsOptVal` with `sup' ℱ` on feasible budgets via strong duality.
  · intro D hfeasD
    have hfeasD' := (exists_paramRhs_iff_exists_slack A b a D).1 hfeasD
    obtain ⟨v₀, hv₀V⟩ := hV_nonempty
    rw [paramRhsOptVal_eq_slack,
      _root_.LinearProgramming.sInf_primalObj_eq_sSup_dualObj_of_feasible hfeasD'
        ⟨vertexDual v₀, hvertex_feas v₀ hv₀V⟩]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨slackRhs b D ⬝ᵥ vertexDual v₀, vertexDual v₀, hvertex_feas v₀ hv₀V, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_memC : (y, (1 : ℝ)) ∈
          Submodule.span (Nonneg ℝ) (L : Set ((m ⊕ Unit → ℝ) × ℝ)) := by
        rw [hL]
        exact (mem_dualHomCone_iff A a c _).2 ⟨zero_le_one, fun k ↦ by simpa using hy k⟩
      obtain ⟨w, hw_sum⟩ :=
        (Submodule.mem_span_finset (R := Nonneg ℝ) (s := L) (x := (y, (1 : ℝ)))).1 hy_memC
      have hsum1 : ∑ p ∈ L, (w p : ℝ) • p.1 = y := by
        have h := congrArg Prod.fst hw_sum.2
        rwa [Prod.fst_sum] at h
      have hsum2 : ∑ p ∈ L, (w p : ℝ) * p.2 = 1 := by
        have h := congrArg Prod.snd hw_sum.2
        rwa [Prod.snd_sum] at h
      have hL_split : L = V ∪ R := by
        ext p
        simp only [V, R, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hpL
          have hp0 : 0 ≤ p.2 := ((mem_dualHomCone_iff A a c p).1 (hL_memC p hpL)).1
          rcases hp0.eq_or_lt with h0 | hpos
          · exact Or.inr ⟨hpL, h0.symm⟩
          · exact Or.inl ⟨hpL, hpos⟩
        · rintro (⟨hpL, _⟩ | ⟨hpL, _⟩) <;> exact hpL
      have hVR_disj : Disjoint V R := Finset.disjoint_filter.2 fun _ _ hpos h0 ↦ hpos.ne' h0
      have hV_weight_sum : ∑ p ∈ V, (w p : ℝ) * p.2 = 1 := by
        rw [← hsum2, hL_split, Finset.sum_union hVR_disj]
        have hR0 : ∑ p ∈ R, (w p : ℝ) * p.2 = 0 :=
          Finset.sum_eq_zero fun p hpR ↦ by rw [(Finset.mem_filter.1 hpR).2, mul_zero]
        rw [hR0, add_zero]
      have hobj_split : slackRhs b D ⬝ᵥ y =
          ∑ p ∈ V, ((w p : ℝ) * p.2) * (slackRhs b D ⬝ᵥ vertexDual p) +
            ∑ p ∈ R, (w p : ℝ) * (slackRhs b D ⬝ᵥ p.1) := by
        rw [← hsum1, dotProduct_sum, hL_split, Finset.sum_union hVR_disj]
        congr 1
        · refine Finset.sum_congr rfl fun p hpV ↦ ?_
          have hp2 : 0 < p.2 := (Finset.mem_filter.1 hpV).2
          dsimp only [vertexDual]
          rw [dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul]
          field_simp [hp2.ne']
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul]
      have hR_le : ∑ p ∈ R, (w p : ℝ) * (slackRhs b D ⬝ᵥ p.1) ≤ 0 := by
        refine Finset.sum_nonpos fun p hpR ↦ mul_nonpos_of_nonneg_of_nonpos (w p).2 ?_
        exact dotProduct_recession_nonpos_of_mem_dualHomCone hfeasD' (hvertex_feas v₀ hv₀V)
          (hL_memC p (Finset.mem_filter.1 hpR).1) (Finset.mem_filter.1 hpR).2
      have hV_le : ∑ p ∈ V, ((w p : ℝ) * p.2) * (slackRhs b D ⬝ᵥ vertexDual p) ≤
          ℱ.sup' hℱ (fun φ ↦ φ D) := by
        calc ∑ p ∈ V, ((w p : ℝ) * p.2) * (slackRhs b D ⬝ᵥ vertexDual p)
            ≤ ∑ p ∈ V, ((w p : ℝ) * p.2) * ℱ.sup' hℱ (fun φ ↦ φ D) := by
              refine Finset.sum_le_sum fun p hpV ↦ ?_
              have hp2 : 0 < p.2 := (Finset.mem_filter.1 hpV).2
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w p).2 hp2.le)
              rw [← dualAffineFunctional_apply]
              exact Finset.le_sup' (f := fun φ : ℝ →ᵃ[ℝ] ℝ ↦ φ D) (s := ℱ)
                (Finset.mem_image.2 ⟨p, hpV, rfl⟩)
          _ = (∑ p ∈ V, (w p : ℝ) * p.2) * ℱ.sup' hℱ (fun φ ↦ φ D) := by rw [Finset.sum_mul]
          _ = ℱ.sup' hℱ (fun φ ↦ φ D) := by rw [hV_weight_sum, one_mul]
      linarith
    · refine Finset.sup'_le hℱ _ ?_
      intro φ hφ
      obtain ⟨p, hpV, rfl⟩ := Finset.mem_image.1 hφ
      rw [dualAffineFunctional_apply]
      refine le_csSup ?_ ⟨vertexDual p, hvertex_feas p hpV, rfl⟩
      obtain ⟨x', hx'⟩ := hfeasD'
      refine ⟨slackCost c ⬝ᵥ x', ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact _root_.LinearProgramming.weak_duality hx' hy

/-- The set of budgets `D` for which `IsParamRhsFeasible A b a D` is nonempty is convex. -/
theorem convex_paramRhsFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) (a : n → ℝ) :
    Convex ℝ {D : ℝ | ∃ x, IsParamRhsFeasible A b a D x} := by
  rintro D₁ ⟨x₁, hAx₁, ha₁, hx₁0⟩ D₂ ⟨x₂, hAx₂, ha₂, hx₂0⟩ u v hu hv huv
  refine ⟨u • x₁ + v • x₂, ?_, ?_, fun j ↦ add_nonneg (mul_nonneg hu (hx₁0 j))
    (mul_nonneg hv (hx₂0 j))⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAx₁, hAx₂, ← add_smul, huv,
      one_smul]
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    nlinarith

private lemma convexOn_affineMap (S : Set ℝ) (hS : Convex ℝ S) (φ : ℝ →ᵃ[ℝ] ℝ) :
    ConvexOn ℝ S φ := by
  refine ⟨hS, fun D₁ _ D₂ _ u v _hu _hv huv ↦ ?_⟩
  have haff : φ (u • D₁ + v • D₂) = u * φ D₁ + v * φ D₂ := by
    have hd := congrFun (AffineMap.decomp φ)
    have h0 : φ (u • D₁ + v • D₂) = φ.linear (u * D₁ + v * D₂) + φ 0 := by
      simpa [smul_eq_mul] using hd (u * D₁ + v * D₂)
    have h1 : φ D₁ = φ.linear D₁ + φ 0 := hd D₁
    have h2 : φ D₂ = φ.linear D₂ + φ 0 := hd D₂
    have hm1 : φ.linear (u * D₁) = u * φ.linear D₁ := by
      simpa [smul_eq_mul] using φ.linear.map_smul u D₁
    have hm2 : φ.linear (v * D₂) = v * φ.linear D₂ := by
      simpa [smul_eq_mul] using φ.linear.map_smul v D₂
    rw [h0, h1, h2, map_add, hm1, hm2]
    linear_combination -φ 0 * huv
  rw [haff, smul_eq_mul, smul_eq_mul]

/-- Convexity of `D ↦ paramRhsOptVal A b a c D` on the feasible budget set whenever the LP is
feasible and bounded below at some budget `D₀`. -/
theorem convexOn_paramRhsOptVal [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {a c : n → ℝ} {D₀ : ℝ}
    (hfeas₀ : ∃ x, IsParamRhsFeasible A b a D₀ x)
    (hbdd₀ : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D₀ x})) :
    ConvexOn ℝ {D : ℝ | ∃ x, IsParamRhsFeasible A b a D x} (paramRhsOptVal A b a c) := by
  obtain ⟨ℱ, hℱ, _, hsup⟩ := exists_finset_affine_eq_paramRhsOptVal hfeas₀ hbdd₀
  have hS := convex_paramRhsFeasibleSet A b a
  have hsup_cvx : ConvexOn ℝ {D : ℝ | ∃ x, IsParamRhsFeasible A b a D x}
      (fun D ↦ ℱ.sup' hℱ (fun φ ↦ φ D)) := by
    refine hℱ.cons_induction (fun φ ↦ ?_) (fun φ S hφS hS_ne ih ↦ ?_)
    · simpa only [Finset.sup'_singleton] using convexOn_affineMap _ hS φ
    · have heq : (fun D : ℝ ↦ (Finset.cons φ S hφS).sup' (Finset.cons_nonempty (a := φ) hφS)
          (fun ψ ↦ ψ D)) = fun D : ℝ ↦ max (φ D) (S.sup' hS_ne (fun ψ ↦ ψ D)) :=
        funext fun D ↦ Finset.sup'_cons (f := fun ψ : ℝ →ᵃ[ℝ] ℝ ↦ ψ D) (H := hS_ne)
      rw [heq]
      exact (convexOn_affineMap _ hS φ).sup ih
  exact hsup_cvx.congr fun D hD ↦ (hsup D hD).symm

/-- Antitonicity of `D ↦ paramRhsOptVal A b a c D` on the feasible budget set whenever the LP is
feasible and bounded below at some budget `D₀`. -/
theorem antitoneOn_paramRhsOptVal [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {a c : n → ℝ} {D₀ : ℝ}
    (hfeas₀ : ∃ x, IsParamRhsFeasible A b a D₀ x)
    (hbdd₀ : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D₀ x})) :
    AntitoneOn (paramRhsOptVal A b a c) {D : ℝ | ∃ x, IsParamRhsFeasible A b a D x} := by
  obtain ⟨ℱ, hℱ, hanti, hsup⟩ := exists_finset_affine_eq_paramRhsOptVal hfeas₀ hbdd₀
  intro D₁ hD₁ D₂ hD₂ hle
  rw [hsup D₁ hD₁, hsup D₂ hD₂, Finset.sup'_le_iff]
  intro φ hφ
  exact (hanti φ hφ hle).trans (Finset.le_sup' (fun ψ : ℝ →ᵃ[ℝ] ℝ ↦ ψ D₁) hφ)

/-- Continuity of `D ↦ paramRhsOptVal A b a c D` on the feasible budget set whenever the LP is
feasible and bounded below at some budget `D₀`. -/
theorem continuousOn_paramRhsOptVal [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {a c : n → ℝ}
    {D₀ : ℝ} (hfeas₀ : ∃ x, IsParamRhsFeasible A b a D₀ x)
    (hbdd₀ : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D₀ x})) :
    ContinuousOn (paramRhsOptVal A b a c) {D : ℝ | ∃ x, IsParamRhsFeasible A b a D x} := by
  obtain ⟨ℱ, hℱ, _, hsup⟩ := exists_finset_affine_eq_paramRhsOptVal hfeas₀ hbdd₀
  have hcont : Continuous (fun D : ℝ ↦ ℱ.sup' hℱ (fun φ ↦ φ D)) := by
    refine hℱ.cons_induction (fun φ ↦ ?_) (fun φ S hφS hS_ne ih ↦ ?_)
    · simpa only [Finset.sup'_singleton] using φ.continuous_of_finiteDimensional
    · have heq : (fun D : ℝ ↦ (Finset.cons φ S hφS).sup' (Finset.cons_nonempty (a := φ) hφS)
          (fun ψ ↦ ψ D)) = fun D : ℝ ↦ max (φ D) (S.sup' hS_ne (fun ψ ↦ ψ D)) :=
        funext fun D ↦ Finset.sup'_cons (f := fun ψ : ℝ →ᵃ[ℝ] ℝ ↦ ψ D) (H := hS_ne)
      rw [heq]
      exact φ.continuous_of_finiteDimensional.max ih
  exact hcont.continuousOn.congr fun D hD ↦ hsup D hD

/-- **Piecewise-affine selection on the feasible domain**: under the hypotheses of
`exists_finset_affine_eq_paramRhsOptVal`, there is a finite nonempty set `ℱ` of affine functions
covering the graph of `paramRhsOptVal A b a c` on `{D | ∃ x, IsParamRhsFeasible A b a D x}`. -/
theorem exists_affine_mem_eq_paramRhsOptVal [Finite m] {A : Matrix m n ℝ} {b : m → ℝ}
    {a c : n → ℝ} {D₀ : ℝ} (hfeas₀ : ∃ x, IsParamRhsFeasible A b a D₀ x)
    (hbdd₀ : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsParamRhsFeasible A b a D₀ x})) :
    ∃ ℱ : Finset (ℝ →ᵃ[ℝ] ℝ), ℱ.Nonempty ∧
      ∀ D : ℝ, (∃ x, IsParamRhsFeasible A b a D x) →
        ∃ φ ∈ ℱ, paramRhsOptVal A b a c D = φ D := by
  obtain ⟨ℱ, hℱ, _, hsup⟩ := exists_finset_affine_eq_paramRhsOptVal hfeas₀ hbdd₀
  refine ⟨ℱ, hℱ, fun D hD ↦ ?_⟩
  obtain ⟨φ, hφ, hφ_eq⟩ := Finset.exists_mem_eq_sup' hℱ (fun ψ : ℝ →ᵃ[ℝ] ℝ ↦ ψ D)
  exact ⟨φ, hφ, (hsup D hD).trans hφ_eq⟩

end Sensitivity

end PaperLib.LinearProgramming
