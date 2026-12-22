/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.LieGroupIntegrators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Runge–Kutta–Munthe–Kaas (RKMK) Integrators on Lie Groups and Algebras

Explicit Runge–Kutta–Munthe–Kaas (RKMK) methods for differential equations
`Y'(t) = A(t) * Y(t)` in a normed real algebra `R` (or its closed unit subgroups `K ≤ Rˣ`):

* Recursive explicit RKMK stage generators `ButcherTableau.rkmkStagesF`, `ButcherTableau.rkmkTheta`,
  accumulated increment `ButcherTableau.rkmkExplicitInc`, step `ButcherTableau.rkmkExplicitStep`,
  and rollout `ButcherTableau.rkmkExplicitRollout`.
* Unconditional invariance in every (not necessarily closed) real Lie subalgebra `g ≤ R` and
  closed Lie-subgroup permanence `ButcherTableau.rkmkExplicitRollout_mem_of_mem_lieSubalgebra`.
* Exact reduction `ButcherTableau.rkmkExplicitInc_eq_explicitStepNonauto` to non-autonomous
  explicit Runge–Kutta starting from `Ω₀ = 0`.
* Canonical tableaus `NumericalAnalysis.explicitMidpointTableau` and
  `NumericalAnalysis.classicalRK4Tableau`, exact equality between midpoint RK2-MK (`j = 1`) and
  `magnus2Gen`, and explicit 4-stage `RKMK4` formulas.
* Rigorous order-2 local error $O(h^3)$ and global convergence $O(h^2)$ for arbitrary explicit
  order-2 Butcher tableaus with `1 ≤ j` and `c_i ∈ [0, 1]`.

## Main declarations

- `ButcherTableau.rkmkStagesF`, `ButcherTableau.rkmkTheta`, `ButcherTableau.rkmkExplicitInc`,
  `ButcherTableau.rkmkExplicitStep`, `ButcherTableau.rkmkExplicitRollout`: explicit RKMK recursion.
- `ButcherTableau.rkmkStagesF_mem`, `ButcherTableau.rkmkExplicitInc_mem`,
  `ButcherTableau.rkmkExplicitRollout_mem_of_mem_lieSubalgebra`: Lie-subalgebra and closed-subgroup
  permanence.
- `ButcherTableau.rkmkExplicitInc_eq_explicitStepNonauto`: reduction to
  `ButcherTableau.explicitStepNonauto`.
- `NumericalAnalysis.explicitMidpointTableau`, `NumericalAnalysis.classicalRK4Tableau`,
  `NumericalAnalysis.rkmkExplicitInc_explicitMidpoint_one`,
  `NumericalAnalysis.rkmkExplicitInc_classicalRK4_three`: midpoint = Magnus2 and RKMK4 realizations.
- `ButcherTableau.norm_rkmkExplicitStep_local_le`,
  `ButcherTableau.norm_rkmkExplicitRollout_sub_dysonSeries_le`: $O(h^3)$ local error and
  $O(h^2)$ global convergence against `LieGroup.dysonSeries`.

## References

* L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón, *Geometry preserving numerical
  methods for physical systems with finite-dimensional Lie algebras*, arXiv:2308.00820 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Nat Set Topology
open scoped BigOperators Interval Manifold NNReal Topology

noncomputable section

/-! ### 1. Explicit RKMK Stages, Subalgebra Permanence, and Non-Autonomous Reduction -/

namespace ButcherTableau

section ExplicitRKMK

variable {s : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Recursive RKMK Lie-algebra stage values `F_i = dexp_{-Θ_i, j}⁻¹ (A (t + h * c_i))`
where `Θ_i = h • ∑ l < i, a_{il} • F_l`. -/
def rkmkStagesF (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ) : Fin s → R
  | i =>
    NumericalAnalysis.dexpInvTrunc j
      (h • ∑ l : Fin s, if _ : l.val < i.val then T.matrix i l • T.rkmkStagesF j A t h l else 0)
      (A (t + h * T.nodes i))
termination_by i => i.val

lemma rkmkStagesF_apply (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ) (i : Fin s) :
    T.rkmkStagesF j A t h i =
      NumericalAnalysis.dexpInvTrunc j
        (h • ∑ l : Fin s, if l.val < i.val then T.matrix i l • T.rkmkStagesF j A t h l else 0)
        (A (t + h * T.nodes i)) := by
  conv_lhs => rw [rkmkStagesF]
  simp only [dite_eq_ite]

/-- Stage Lie-algebra coordinate `Θ_i = h • ∑ l < i, a_{il} • F_l`. -/
def rkmkTheta (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ) (i : Fin s) : R :=
  h • ∑ l : Fin s, if l.val < i.val then T.matrix i l • T.rkmkStagesF j A t h l else 0

lemma rkmkTheta_apply (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ) (i : Fin s) :
    T.rkmkTheta j A t h i =
      h • ∑ l : Fin s, if l.val < i.val then T.matrix i l • T.rkmkStagesF j A t h l else 0 := rfl

lemma rkmkStagesF_eq_dexpInvTrunc (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ)
    (i : Fin s) :
    T.rkmkStagesF j A t h i =
      NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) :=
  T.rkmkStagesF_apply j A t h i

@[simp, grind =] lemma rkmkStagesF_zero [NeZero s] (T : ButcherTableau s) (j : ℕ) (A : ℝ → R)
    (t h : ℝ) :
    T.rkmkStagesF j A t h 0 = NumericalAnalysis.dexpInvTrunc j 0 (A (t + h * T.nodes 0)) := by
  rw [rkmkStagesF_apply]
  simp

/-- Accumulated RKMK Lie-algebra generator increment `Θ(t, h) = h • ∑ i, b_i • F_i`. -/
def rkmkExplicitInc (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ) : R :=
  h • ∑ i : Fin s, T.weights i • T.rkmkStagesF j A t h i

lemma rkmkExplicitInc_def (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ) :
    T.rkmkExplicitInc j A t h = h • ∑ i : Fin s, T.weights i • T.rkmkStagesF j A t h i := rfl

@[simp, grind =] lemma rkmkExplicitInc_zero_step (T : ButcherTableau s) (j : ℕ) (A : ℝ → R)
    (t : ℝ) : T.rkmkExplicitInc j A t 0 = 0 := by
  simp [rkmkExplicitInc]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Unconditional Lie-subalgebra invariance of RKMK stages for every real Lie subalgebra
`g ≤ R` (requiring no topological closedness). -/
theorem rkmkStagesF_mem (g : LieSubalgebra ℝ R) (T : ButcherTableau s) (j : ℕ) {A : ℝ → R}
    (hA : ∀ u : ℝ, A u ∈ g) (t h : ℝ) (i : Fin s) :
    T.rkmkStagesF j A t h i ∈ g := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → T.rkmkStagesF j A t h m ∈ g from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [rkmkStagesF_apply]
    refine NumericalAnalysis.dexpInvTrunc_mem g ?_ (hA _)
    refine g.smul_mem h (g.toSubmodule.sum_mem fun l _ ↦ ?_)
    split_ifs with hl
    · exact g.smul_mem _ (ih l.val (hm ▸ hl) l rfl)
    · exact g.zero_mem

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Unconditional Lie-subalgebra invariance of `T.rkmkExplicitInc j A t h` in any real Lie
subalgebra `g ≤ R`. -/
theorem rkmkExplicitInc_mem (g : LieSubalgebra ℝ R) (T : ButcherTableau s) (j : ℕ) {A : ℝ → R}
    (hA : ∀ u : ℝ, A u ∈ g) (t h : ℝ) :
    T.rkmkExplicitInc j A t h ∈ g :=
  g.smul_mem h (g.toSubmodule.sum_mem fun i _ ↦ g.smul_mem _ (T.rkmkStagesF_mem g j hA t h i))

/-- Equivalence between `rkmkExplicitInc` and non-autonomous explicit Runge–Kutta
`T.explicitStepNonauto (fun u Ω ↦ dexpInvTrunc j Ω (A u)) t h 0`. -/
theorem rkmkExplicitInc_eq_explicitStepNonauto (T : ButcherTableau s) (j : ℕ) (A : ℝ → R)
    (t h : ℝ) :
    T.rkmkExplicitInc j A t h =
      T.explicitStepNonauto (fun u Ω ↦ NumericalAnalysis.dexpInvTrunc j Ω (A u)) t h 0 := by
  let g : ℝ → R → R := fun u Ω ↦ NumericalAnalysis.dexpInvTrunc j Ω (A u)
  have hstages : ∀ i : Fin s,
      T.rkmkTheta j A t h i = T.explicitStagesNonauto g t h 0 i := by
    intro i
    suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
        T.rkmkTheta j A t h m = T.explicitStagesNonauto g t h 0 m from hrec i.val i rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hm
      rw [rkmkTheta_apply, T.explicitStagesNonauto_apply g t h 0 m, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · have ih' := ih l.val (hm ▸ hl) l rfl
        rw [rkmkStagesF_eq_dexpInvTrunc, ih']
      · rfl
  rw [rkmkExplicitInc_def, T.explicitStepNonauto_eq_add_smul g t h 0, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rkmkStagesF_eq_dexpInvTrunc, hstages i]

end ExplicitRKMK

section RKMKSteps

variable {s : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- One-step RKMK propagator on `R`: `Y ↦ exp (T.rkmkExplicitInc j A t h) * Y`. -/
def rkmkExplicitStep (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t h : ℝ) (Y : R) : R :=
  NumericalAnalysis.lieGroupExpStep (T.rkmkExplicitInc j A) t h Y

omit [CompleteSpace R] in
@[simp, grind =] lemma rkmkExplicitStep_apply (T : ButcherTableau s) (j : ℕ) (A : ℝ → R)
    (t h : ℝ) (Y : R) :
    T.rkmkExplicitStep j A t h Y = NormedSpace.exp (T.rkmkExplicitInc j A t h) * Y := rfl

/-- Fixed-step rollout of the explicit RKMK integrator on `R`. -/
def rkmkExplicitRollout (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t₀ h : ℝ) (Y₀ : R) :
    ℕ → R
  | 0 => Y₀
  | k + 1 => T.rkmkExplicitStep j A (t₀ + k * h) h (T.rkmkExplicitRollout j A t₀ h Y₀ k)

omit [CompleteSpace R] in
@[simp, grind =] lemma rkmkExplicitRollout_zero (T : ButcherTableau s) (j : ℕ) (A : ℝ → R)
    (t₀ h : ℝ) (Y₀ : R) : T.rkmkExplicitRollout j A t₀ h Y₀ 0 = Y₀ := rfl

omit [CompleteSpace R] in
@[simp, grind =] lemma rkmkExplicitRollout_succ (T : ButcherTableau s) (j : ℕ) (A : ℝ → R)
    (t₀ h : ℝ) (Y₀ : R) (k : ℕ) :
    T.rkmkExplicitRollout j A t₀ h Y₀ (k + 1) =
      T.rkmkExplicitStep j A (t₀ + k * h) h (T.rkmkExplicitRollout j A t₀ h Y₀ k) := rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **RKMK Closed-Subgroup Permanence**: if `K ≤ Rˣ` is a closed subgroup of units of a
finite-dimensional normed algebra `R` and `A(u)` lies in `lieSubalgebraOfSubgroup K`, every RKMK
unit-group iterate stays in `K`. -/
theorem rkmkExplicitRollout_mem_of_mem_lieSubalgebra [FiniteDimensional ℝ R]
    (T : ButcherTableau s) (j : ℕ) {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {A : ℝ → R} {t₀ h : ℝ} {Y₀ : Rˣ} {M : ℕ} (hY₀ : Y₀ ∈ K)
    (hA : ∀ u : ℝ, (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (A u) ∈
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K) :
    ∀ k ≤ M,
      NumericalAnalysis.lieGroupExpRollout (T.rkmkExplicitInc j A) t₀ h Y₀ k ∈ K := by
  let g : LieSubalgebra ℝ R :=
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K).map
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLieHom
  have hAg : ∀ u : ℝ, A u ∈ g := fun u ↦ ⟨_, hA u, by simp⟩
  refine NumericalAnalysis.lieGroupExpRollout_mem_of_mem_lieSubalgebra hK hY₀ (fun k _ ↦ ?_)
  obtain ⟨v, hv, hv_eq⟩ := T.rkmkExplicitInc_mem g j hAg (t₀ + k * h) h
  have hvsym : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm
      (T.rkmkExplicitInc j A (t₀ + k * h) h) = v := by
    rw [← hv_eq]
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm_apply_apply v
  rwa [hvsym]

end RKMKSteps

end ButcherTableau

/-! ### 2. Canonical Tableaus, Midpoint = Magnus2, and Classical RKMK4 -/

namespace NumericalAnalysis

section CanonicalRKMKTableaus

/-- Classical 2-stage explicit midpoint Butcher tableau
(`c = (0, 1/2)`, `a₁₀ = 1/2`, `b = (0, 1)`). -/
noncomputable def explicitMidpointTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 2 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 0 | _ => 1
  nodes := fun i ↦ match i.val with | 0 => 0 | _ => 1 / 2

theorem explicitMidpointTableau_isExplicit : explicitMidpointTableau.IsExplicit := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [explicitMidpointTableau]

theorem explicitMidpointTableau_isNodeConsistent :
    explicitMidpointTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [explicitMidpointTableau]

theorem explicitMidpointTableau_isOrderTwo : explicitMidpointTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num [Fin.sum_univ_two, explicitMidpointTableau]

/-- At truncation `j = 1`, explicit RK2-MK with `explicitMidpointTableau` coincides identically
with second-order midpoint Magnus (`magnus2Gen` / `magnus2Step`). -/
theorem rkmkExplicitInc_explicitMidpoint_one {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (A : ℝ → R) (t h : ℝ) :
    explicitMidpointTableau.rkmkExplicitInc 1 A t h = magnus2Gen A t h := by
  rw [ButcherTableau.rkmkExplicitInc_def, Fin.sum_univ_two]
  have h1 : explicitMidpointTableau.rkmkStagesF 1 A t h 1 = A (t + h / 2) := by
    rw [ButcherTableau.rkmkStagesF_eq_dexpInvTrunc, dexpInvTrunc_one_order]
    change A (t + h * (1 / 2 : ℝ)) = A (t + h / 2)
    rw [mul_one_div]
  change h • ((0 : ℝ) • explicitMidpointTableau.rkmkStagesF 1 A t h 0 +
      (1 : ℝ) • explicitMidpointTableau.rkmkStagesF 1 A t h 1) = magnus2Gen A t h
  rw [h1, zero_smul, zero_add, one_smul, magnus2Gen_apply]

/-- Classical 4-stage fourth-order Runge–Kutta (RK4) Butcher tableau. -/
noncomputable def classicalRK4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦ match i.val with
    | 0 => 1 / 6
    | 1 => 1 / 3
    | 2 => 1 / 3
    | _ => 1 / 6
  nodes := fun i ↦ match i.val with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1 / 2
    | _ => 1

theorem classicalRK4Tableau_isExplicit : classicalRK4Tableau.IsExplicit := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [classicalRK4Tableau]

theorem classicalRK4Tableau_isNodeConsistent : classicalRK4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [classicalRK4Tableau]

theorem classicalRK4Tableau_isOrderTwo : classicalRK4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
  norm_num [Fin.sum_univ_four, classicalRK4Tableau]

theorem classicalRK4Tableau_isOrderThree : classicalRK4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨classicalRK4Tableau_isOrderTwo, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_four, classicalRK4Tableau] <;> norm_num

/-- Explicit closed-form 4-stage recursion for classical RKMK4 (`j = 3`). -/
theorem rkmkExplicitInc_classicalRK4_three {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (A : ℝ → R) (t h : ℝ) :
    let F₀ := A t
    let F₁ := dexpInvTrunc 3 ((h / 2) • F₀) (A (t + h / 2))
    let F₂ := dexpInvTrunc 3 ((h / 2) • F₁) (A (t + h / 2))
    let F₃ := dexpInvTrunc 3 (h • F₂) (A (t + h))
    classicalRK4Tableau.rkmkExplicitInc 3 A t h =
      (h / 6) • (F₀ + (2 : ℝ) • F₁ + (2 : ℝ) • F₂ + F₃) := by
  intro F₀ F₁ F₂ F₃
  have hF0 : classicalRK4Tableau.rkmkStagesF 3 A t h 0 = F₀ := by
    rw [ButcherTableau.rkmkStagesF_zero,
      dexpInvTrunc_of_commute (by norm_num) (Commute.zero_left _)]
    change A (t + h * (0 : ℝ)) = A t
    rw [mul_zero, add_zero]
  have hF1 : classicalRK4Tableau.rkmkStagesF 3 A t h 1 = F₁ := by
    rw [ButcherTableau.rkmkStagesF_apply, Fin.sum_univ_four]
    change dexpInvTrunc 3
        (h • ((1 / 2 : ℝ) • classicalRK4Tableau.rkmkStagesF 3 A t h 0 + 0 + 0 + 0))
        (A (t + h * (1 / 2 : ℝ))) = F₁
    rw [hF0, add_zero, add_zero, add_zero, smul_smul, mul_comm h (1 / 2 : ℝ), one_div,
      ← div_eq_inv_mul]
  have hF2 : classicalRK4Tableau.rkmkStagesF 3 A t h 2 = F₂ := by
    rw [ButcherTableau.rkmkStagesF_apply, Fin.sum_univ_four]
    change dexpInvTrunc 3
        (h • ((0 : ℝ) • classicalRK4Tableau.rkmkStagesF 3 A t h 0 +
          (1 / 2 : ℝ) • classicalRK4Tableau.rkmkStagesF 3 A t h 1 + 0 + 0))
        (A (t + h * (1 / 2 : ℝ))) = F₂
    rw [hF1, zero_smul, zero_add, add_zero, add_zero, smul_smul, mul_comm h (1 / 2 : ℝ), one_div,
      ← div_eq_inv_mul]
  have hF3 : classicalRK4Tableau.rkmkStagesF 3 A t h 3 = F₃ := by
    rw [ButcherTableau.rkmkStagesF_apply, Fin.sum_univ_four]
    change dexpInvTrunc 3
        (h • ((0 : ℝ) • classicalRK4Tableau.rkmkStagesF 3 A t h 0 +
          (0 : ℝ) • classicalRK4Tableau.rkmkStagesF 3 A t h 1 +
          (1 : ℝ) • classicalRK4Tableau.rkmkStagesF 3 A t h 2 + 0))
        (A (t + h * (1 : ℝ))) = F₃
    rw [hF2, zero_smul, zero_smul, zero_add, zero_add, add_zero, one_smul, mul_one]
  rw [ButcherTableau.rkmkExplicitInc_def, Fin.sum_univ_four, hF0, hF1, hF2, hF3]
  change h • ((1 / 6 : ℝ) • F₀ + (1 / 3 : ℝ) • F₁ + (1 / 3 : ℝ) • F₂ + (1 / 6 : ℝ) • F₃) =
    (h / 6) • (F₀ + (2 : ℝ) • F₁ + (2 : ℝ) • F₂ + F₃)
  rw [smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]
  simp only [smul_smul]
  module

end CanonicalRKMKTableaus

end NumericalAnalysis

/-! ### 3. Local Defect O(h^3) and Global Order-2 Convergence of Explicit RKMK -/

namespace ButcherTableau

section RKMKConvergence

variable {s : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private lemma norm_dexpInvTrunc_Ico_le {m₀ j : ℕ} {x a : R} (hx : ‖x‖ ≤ 1 / 2) :
    ‖∑ k ∈ Finset.Ico m₀ j, ((bernoulli k / k.factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖ ≤
      (24 / 5 : ℝ) * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ := by
  refine (norm_sum_le _ _).trans ?_
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hq_nn : 0 ≤ ‖x‖ / Real.pi := by positivity
  have hq_le : ‖x‖ / Real.pi ≤ 1 / 6 := by
    calc
      ‖x‖ / Real.pi ≤ (1 / 2 : ℝ) / Real.pi := div_le_div_of_nonneg_right hx Real.pi_pos.le
      _ ≤ (1 / 2 : ℝ) / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
      _ = 1 / 6 := by norm_num
  have hterm : ∀ k ∈ Finset.Ico m₀ j,
      ‖((bernoulli k / k.factorial : ℚ) : ℝ) •
          ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖ ≤
        4 * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ * (1 / 6 : ℝ) ^ (k - m₀) := fun k hk ↦ by
    have hmk : m₀ ≤ k := (Finset.mem_Ico.mp hk).1
    rw [norm_smul, Real.norm_eq_abs]
    have hB : |((bernoulli k / k.factorial : ℚ) : ℝ)| ≤ 4 / (2 * Real.pi) ^ k := by
      have hb := NormedSpace.abs_bernoulli_div_factorial_le k
      rw [inv_pow, ← div_eq_mul_inv] at hb
      simpa only [Rat.cast_div, Rat.cast_natCast] using hb
    have hpow_le : ∀ m : ℕ,
        ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ m) a‖ ≤ (2 * ‖x‖) ^ m * ‖a‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [_root_.pow_succ', mul_apply_eq_comp, _root_.pow_succ']
        refine ((TauCeti.Lie.continuousCommutator ℝ x).le_opNorm _).trans ?_
        calc
          ‖TauCeti.Lie.continuousCommutator ℝ x‖ *
              ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ m) a‖
              ≤ (2 * ‖x‖) * ((2 * ‖x‖) ^ m * ‖a‖) :=
            mul_le_mul (LieGroup.norm_continuousCommutator_le x) ih (norm_nonneg _)
              (by positivity)
          _ = 2 * ‖x‖ * (2 * ‖x‖) ^ m * ‖a‖ := by ring
    have hpow : ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖ ≤ (2 * ‖x‖) ^ k * ‖a‖ :=
      hpow_le k
    calc
      |((bernoulli k / k.factorial : ℚ) : ℝ)| * ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖
          ≤ (4 / (2 * Real.pi) ^ k) * ((2 * ‖x‖) ^ k * ‖a‖) :=
        mul_le_mul hB hpow (norm_nonneg _) (by positivity)
      _ = 4 * (‖x‖ / Real.pi) ^ k * ‖a‖ := by
        rw [div_pow, mul_pow, mul_pow]
        have hpi0 : Real.pi ^ k ≠ 0 := (pow_pos Real.pi_pos _).ne'
        have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hpi0, h20]
      _ = 4 * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ * (‖x‖ / Real.pi) ^ (k - m₀) := by
        rw [mul_right_comm _ ‖a‖, show (4 : ℝ) * (‖x‖ / Real.pi) ^ m₀ *
          (‖x‖ / Real.pi) ^ (k - m₀) = 4 * ((‖x‖ / Real.pi) ^ m₀ *
          (‖x‖ / Real.pi) ^ (k - m₀)) by ring, ← pow_add, Nat.add_sub_cancel' hmk]
      _ ≤ 4 * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ * (1 / 6 : ℝ) ^ (k - m₀) := by
        gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : (∑ k ∈ Finset.Ico m₀ j, (1 / 6 : ℝ) ^ (k - m₀)) ≤ 6 / 5 := by
    by_cases hmj : m₀ ≤ j
    · have heq : (∑ k ∈ Finset.Ico m₀ j, (1 / 6 : ℝ) ^ (k - m₀)) =
          ∑ n ∈ Finset.range (j - m₀), (1 / 6 : ℝ) ^ n := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Nat.add_sub_cancel_left]
      rw [heq]
      have hs := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 6)
        (by norm_num : (1 / 6 : ℝ) < 1)
      exact (hs.summable.sum_le_tsum (Finset.range _) (fun _ _ ↦ by positivity)).trans_eq
        (by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num)
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hmj), Finset.sum_empty]
      norm_num
  calc
    (4 * (‖x‖ / Real.pi) ^ m₀ * ‖a‖) * ∑ k ∈ Finset.Ico m₀ j, (1 / 6 : ℝ) ^ (k - m₀)
        ≤ (4 * (‖x‖ / Real.pi) ^ m₀ * ‖a‖) * (6 / 5) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (24 / 5 : ℝ) * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ := by ring

private lemma norm_dexpInvTrunc_sub_self_le {j : ℕ} (hj : 1 ≤ j) {x a : R} (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a - a‖ ≤ 2 * ‖x‖ * ‖a‖ := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsplit : NumericalAnalysis.dexpInvTrunc j x a - a =
      ∑ k ∈ Finset.Ico 1 j, ((bernoulli k / k.factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a := by
    rw [NumericalAnalysis.dexpInvTrunc_apply, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot hj]
    simp
  rw [hsplit]
  refine (norm_dexpInvTrunc_Ico_le hx).trans ?_
  simp only [pow_one]
  have hcoeff : (24 / 5 : ℝ) * (‖x‖ / Real.pi) ≤ 2 * ‖x‖ := by
    calc
      (24 / 5 : ℝ) * (‖x‖ / Real.pi) ≤ (24 / 5 : ℝ) * (‖x‖ / 3) := by gcongr
      _ = (8 / 5 : ℝ) * ‖x‖ := by ring
      _ ≤ 2 * ‖x‖ := by linarith [norm_nonneg x]
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

private lemma norm_dexpInvTrunc_le (j : ℕ) {x a : R} (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a‖ ≤ 2 * ‖a‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · calc
      ‖NumericalAnalysis.dexpInvTrunc j x a‖
          = ‖(NumericalAnalysis.dexpInvTrunc j x a - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖NumericalAnalysis.dexpInvTrunc j x a - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 2 * ‖x‖ * ‖a‖ + ‖a‖ := add_le_add (norm_dexpInvTrunc_sub_self_le hj hx) le_rfl
      _ ≤ 2 * (1 / 2 : ℝ) * ‖a‖ + ‖a‖ := by gcongr
      _ = 2 * ‖a‖ := by ring

private lemma norm_dexpInvTrunc_sub_two_order_le {j : ℕ} (hj : 2 ≤ j) {x a : R}
    (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a - (a - (1 / 2 : ℝ) • (x * a - a * x))‖ ≤
      ‖x‖ ^ 2 * ‖a‖ := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsplit : NumericalAnalysis.dexpInvTrunc j x a - (a - (1 / 2 : ℝ) • (x * a - a * x)) =
      ∑ k ∈ Finset.Ico 2 j, ((bernoulli k / k.factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a := by
    rw [← NumericalAnalysis.dexpInvTrunc_two_order x a, NumericalAnalysis.dexpInvTrunc_apply,
      ← Finset.sum_range_add_sum_Ico _ hj, ← NumericalAnalysis.dexpInvTrunc_apply 2 x a,
      add_sub_cancel_left]
  rw [hsplit]
  refine (norm_dexpInvTrunc_Ico_le hx).trans ?_
  have h1 : (‖x‖ / Real.pi) ^ 2 ≤ (‖x‖ / 3) ^ 2 := by
    have : ‖x‖ / Real.pi ≤ ‖x‖ / 3 := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hpi.le
    gcongr
  have hcoeff : (24 / 5 : ℝ) * (‖x‖ / Real.pi) ^ 2 ≤ ‖x‖ ^ 2 := by
    have h2 : (24 / 5 : ℝ) * (‖x‖ / 3) ^ 2 ≤ ‖x‖ ^ 2 := by
      have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      linarith [show (24 / 5 : ℝ) * (‖x‖ / 3) ^ 2 = (8 / 15 : ℝ) * ‖x‖ ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

private lemma norm_taylor_remainder_le {f f' f'' : ℝ → R} {h M₂ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s)
    (hf'' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂)
    {u : ℝ} (hu : u ∈ Icc 0 h) :
    ‖f u - f 0 - u • f' 0‖ ≤ M₂ / 2 * u ^ 2 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp
  let G : ℝ → R := fun w ↦ f w - f 0 - w • f' 0
  have hG_cont : ContinuousOn G (Icc 0 u) :=
    ((hf_cont.mono (Icc_subset_Icc_right hu.2)).sub continuousOn_const).sub
      (continuous_id.continuousOn.smul continuousOn_const)
  have hG_deriv : ∀ w ∈ Ico 0 u, HasDerivWithinAt G (f' w - f' 0) (Ici w) w := by
    intro w hw
    have hw_mem : w ∈ Icc 0 h := ⟨hw.1, hw.2.le.trans hu.2⟩
    have hnhds : Icc 0 h ∈ 𝓝[Ici w] w := by
      rw [mem_nhdsWithin]
      exact ⟨Iio h, isOpen_Iio, hw.2.trans_le hu.2, fun x hx ↦ ⟨hw.1.trans (mem_Ici.mp hx.2),
        (mem_Iio.mp hx.1).le⟩⟩
    have hfd := (hf' w hw_mem).mono_of_mem_nhdsWithin hnhds
    have hld := ((hasDerivWithinAt_id w (Ici w)).smul_const (f' 0))
    exact ((hfd.sub_const (f 0)).sub hld).congr_deriv (by simp)
  have hbound : ∀ w ∈ Ico 0 u, ‖f' w - f' 0‖ ≤ M₂ * w := by
    intro w hw
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf'' hM₂
      (convex_Icc 0 h) ⟨le_rfl, hh⟩ ⟨hw.1, hw.2.le.trans hu.2⟩
    simpa [sub_zero, Real.norm_of_nonneg hw.1] using hmvt
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hG_cont hG_deriv
    (by simp [G]) (fun w ↦ (((hasDerivAt_pow 2 w).const_mul M₂).div_const 2).congr_deriv (by ring))
    hbound ⟨hu.1, le_rfl⟩
  simpa [G, div_mul_eq_mul_div] using hres.trans_eq (by ring)

private lemma norm_rkmkTheta_and_stagesF_le (T : ButcherTableau s) (j : ℕ) {A : ℝ → R}
    {T_end t h M₀ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀)
    (hbound : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2) :
    ∀ i : Fin s, ‖T.rkmkTheta j A t h i‖ ≤ h * T.rowSumNorm * (2 * M₀) ∧
      ‖T.rkmkStagesF j A t h i‖ ≤ 2 * M₀ := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, by linarith⟩)
  have hrow_nn : 0 ≤ T.rowSumNorm := T.rowSumNorm_nonneg
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      ‖T.rkmkTheta j A t h m‖ ≤ h * T.rowSumNorm * (2 * M₀) ∧
        ‖T.rkmkStagesF j A t h m‖ ≤ 2 * M₀ from fun i ↦ hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have hθ : ‖T.rkmkTheta j A t h m‖ ≤ h * T.rowSumNorm * (2 * M₀) := by
      rw [rkmkTheta_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      have hsum : ‖∑ l : Fin s, if l.val < m.val then T.matrix m l • T.rkmkStagesF j A t h l else
          0‖ ≤
          T.rowSumNorm * (2 * M₀) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ l : Fin s,
            ‖if l.val < m.val then T.matrix m l • T.rkmkStagesF j A t h l else 0‖ ≤
              ‖T.matrix m l‖ * (2 * M₀) := fun l ↦ by
          split_ifs with hl
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (ih l.val (hm ▸ hl) l rfl).2 (norm_nonneg _)
          · simp only [norm_zero]
            positivity
        refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m) (by positivity)
      exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)
    have hnode : t + h * T.nodes m ∈ Icc 0 T_end := by
      have hnc := hc m
      exact ⟨add_nonneg ht0 (mul_nonneg hh hnc.1), by nlinarith [hnc.2]⟩
    have hF : ‖T.rkmkStagesF j A t h m‖ ≤ 2 * M₀ := by
      rw [rkmkStagesF_eq_dexpInvTrunc]
      exact (norm_dexpInvTrunc_le j (hθ.trans hbound)).trans
        (mul_le_mul_of_nonneg_left (hM₀ _ hnode) (by norm_num))
    exact ⟨hθ, hF⟩

private lemma norm_rkmkStagesF_sub_node_le (T : ButcherTableau s) {j : ℕ} (hj : 1 ≤ j)
    {A A' : ℝ → R} {T_end t h M₀ M₁ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀)
    (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hbound : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2) :
    ∀ i : Fin s, ‖T.rkmkStagesF j A t h i - A (t + h * T.nodes i)‖ ≤
      T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) * h ^ 2 := by
  have hT_nn : 0 ≤ T_end := by linarith
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hrow_nn : 0 ≤ T.rowSumNorm := T.rowSumNorm_nonneg
  have ht_mem : t ∈ Icc 0 T_end := ⟨ht0, by linarith⟩
  have hnode_mem : ∀ l : Fin s, t + h * T.nodes l ∈ Icc 0 T_end := fun l ↦
    ⟨add_nonneg ht0 (mul_nonneg hh (hc l).1), by nlinarith [(hc l).2]⟩
  have hdrift : ∀ l : Fin s, ‖T.rkmkStagesF j A t h l - A t‖ ≤
      (4 * T.rowSumNorm * M₀ ^ 2 + M₁) * h := fun l ↦ by
    have h1 := (norm_rkmkTheta_and_stagesF_le T j hh ht0 htT hc hM₀ hbound l).1
    have hF1 : ‖T.rkmkStagesF j A t h l - A (t + h * T.nodes l)‖ ≤
        4 * T.rowSumNorm * M₀ ^ 2 * h := by
      rw [rkmkStagesF_eq_dexpInvTrunc]
      refine (norm_dexpInvTrunc_sub_self_le hj (h1.trans hbound)).trans ?_
      have ha := hM₀ _ (hnode_mem l)
      calc
        2 * ‖T.rkmkTheta j A t h l‖ * ‖A (t + h * T.nodes l)‖
            ≤ 2 * (h * T.rowSumNorm * (2 * M₀)) * M₀ := by gcongr
        _ = 4 * T.rowSumNorm * M₀ ^ 2 * h := by ring
    have hA_lip : ‖A (t + h * T.nodes l) - A t‖ ≤ M₁ * h := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hA' hM₁
        (convex_Icc 0 T_end) ht_mem (hnode_mem l)
      rw [add_sub_cancel_left, Real.norm_of_nonneg (mul_nonneg hh (hc l).1)] at hmvt
      refine hmvt.trans ?_
      have hcn : h * T.nodes l ≤ h := mul_le_of_le_one_right hh (hc l).2
      exact mul_le_mul_of_nonneg_left hcn hM₁_nn
    have htri := norm_add_le (T.rkmkStagesF j A t h l - A (t + h * T.nodes l))
      (A (t + h * T.nodes l) - A t)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans (by linarith)
  intro i
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hj_eq : j = 1 := by omega
    subst hj_eq
    rw [rkmkStagesF_eq_dexpInvTrunc, NumericalAnalysis.dexpInvTrunc_one_order, sub_self, norm_zero]
    positivity
  · rw [rkmkStagesF_eq_dexpInvTrunc]
    have hθ_bnd := (norm_rkmkTheta_and_stagesF_le T j hh ht0 htT hc hM₀ hbound i).1
    have htail : ‖NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i)
          (A (t + h * T.nodes i)) -
        (A (t + h * T.nodes i) - (1 / 2 : ℝ) •
          (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
            A (t + h * T.nodes i) * T.rkmkTheta j A t h i))‖ ≤
        4 * T.rowSumNorm ^ 2 * M₀ ^ 3 * h ^ 2 := by
      refine (norm_dexpInvTrunc_sub_two_order_le hj2 (hθ_bnd.trans hbound)).trans ?_
      calc
        ‖T.rkmkTheta j A t h i‖ ^ 2 * ‖A (t + h * T.nodes i)‖
            ≤ (h * T.rowSumNorm * (2 * M₀)) ^ 2 * M₀ := by
              gcongr; exact hM₀ _ (hnode_mem i)
        _ = 4 * T.rowSumNorm ^ 2 * M₀ ^ 3 * h ^ 2 := by ring
    let α : ℝ := ∑ l : Fin s, if l.val < i.val then T.matrix i l else 0
    let δΘ : R := h • ∑ l : Fin s,
      if l.val < i.val then T.matrix i l • (T.rkmkStagesF j A t h l - A t) else 0
    let δA : R := A (t + h * T.nodes i) - A t
    have hΘ_split : T.rkmkTheta j A t h i = (h * α) • A t + δΘ := by
      rw [rkmkTheta_apply, mul_smul]
      dsimp [α, δΘ]
      rw [Finset.sum_smul, ← smul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> simp [smul_sub]
    have hA_split : A (t + h * T.nodes i) = A t + δA := by simp [δA]
    have hcomm_eq : T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
        A (t + h * T.nodes i) * T.rkmkTheta j A t h i =
        (δΘ * A (t + h * T.nodes i) - A (t + h * T.nodes i) * δΘ) +
          (((h * α) • A t) * δA - δA * ((h * α) • A t)) := by
      rw [hΘ_split, hA_split]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add]
      abel_nf
    have hα : |α| ≤ T.rowSumNorm := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun l _ ↦ ?_).trans (T.sum_abs_matrix_le_rowSumNorm i)
      split_ifs <;> simp [abs_nonneg]
    have hδΘ : ‖δΘ‖ ≤ T.rowSumNorm * (4 * T.rowSumNorm * M₀ ^ 2 + M₁) * h ^ 2 := by
      dsimp [δΘ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      have hsum : ‖∑ l : Fin s,
            if l.val < i.val then T.matrix i l • (T.rkmkStagesF j A t h l - A t) else 0‖ ≤
          T.rowSumNorm * ((4 * T.rowSumNorm * M₀ ^ 2 + M₁) * h) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ l : Fin s,
            ‖if l.val < i.val then T.matrix i l • (T.rkmkStagesF j A t h l - A t) else 0‖ ≤
              ‖T.matrix i l‖ * ((4 * T.rowSumNorm * M₀ ^ 2 + M₁) * h) := fun l ↦ by
          split_ifs
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hdrift l) (norm_nonneg _)
          · simp only [norm_zero]
            positivity
        refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) (by positivity)
      exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)
    have hδA : ‖δA‖ ≤ M₁ * h := by
      dsimp [δA]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hA' hM₁
        (convex_Icc 0 T_end) ht_mem (hnode_mem i)
      rw [add_sub_cancel_left, Real.norm_of_nonneg (mul_nonneg hh (hc i).1)] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh (hc i).2) hM₁_nn)
    have hcomm_bnd : ‖(1 / 2 : ℝ) •
        (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i)‖ ≤
        T.rowSumNorm * M₀ * (4 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hcomm_eq]
      have hAi : ‖A (t + h * T.nodes i)‖ ≤ M₀ := hM₀ _ (hnode_mem i)
      have hAt : ‖A t‖ ≤ M₀ := hM₀ _ ht_mem
      have h1 : ‖δΘ * A (t + h * T.nodes i) - A (t + h * T.nodes i) * δΘ‖ ≤
          2 * (T.rowSumNorm * (4 * T.rowSumNorm * M₀ ^ 2 + M₁) * h ^ 2) * M₀ := by
        refine (norm_sub_le _ _).trans ?_
        have hl := (norm_mul_le δΘ _).trans
          (mul_le_mul hδΘ hAi (norm_nonneg _) (by positivity))
        have hr := (norm_mul_le _ δΘ).trans
          (mul_le_mul hAi hδΘ (norm_nonneg _) hM₀_nn)
        linarith
      have h2 : ‖((h * α) • A t) * δA - δA * ((h * α) • A t)‖ ≤
          2 * (h * T.rowSumNorm * M₀) * (M₁ * h) := by
        have hαAt : ‖(h * α) • A t‖ ≤ h * T.rowSumNorm * M₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hα hh) hAt (norm_nonneg _)
            (mul_nonneg hh hrow_nn)
        refine (norm_sub_le _ _).trans ?_
        have hl := (norm_mul_le ((h * α) • A t) δA).trans
          (mul_le_mul hαAt hδA (norm_nonneg _) (by positivity))
        have hr := (norm_mul_le δA ((h * α) • A t)).trans
          (mul_le_mul hδA hαAt (norm_nonneg _) (by positivity))
        linarith
      calc
        (1 / 2 : ℝ) * ‖(δΘ * A (t + h * T.nodes i) - A (t + h * T.nodes i) * δΘ) +
            (((h * α) • A t) * δA - δA * ((h * α) • A t))‖
            ≤ (1 / 2 : ℝ) * (‖δΘ * A (t + h * T.nodes i) - A (t + h * T.nodes i) * δΘ‖ +
                ‖((h * α) • A t) * δA - δA * ((h * α) • A t)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (2 * (T.rowSumNorm * (4 * T.rowSumNorm * M₀ ^ 2 + M₁) * h ^ 2) * M₀ +
                2 * (h * T.rowSumNorm * M₀) * (M₁ * h)) := by gcongr
        _ = T.rowSumNorm * M₀ * (4 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) * h ^ 2 := by ring
    have hsplit_F : NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i)
          (A (t + h * T.nodes i)) - A (t + h * T.nodes i) =
        (NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) -
          (A (t + h * T.nodes i) - (1 / 2 : ℝ) •
            (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
              A (t + h * T.nodes i) * T.rkmkTheta j A t h i))) -
          (1 / 2 : ℝ) •
            (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
              A (t + h * T.nodes i) * T.rkmkTheta j A t h i) := by
      abel
    rw [hsplit_F]
    have hfin := (norm_sub_le _ _).trans (add_le_add htail hcomm_bnd)
    linarith

/-- Lie-algebra discrepancy between an explicit order-2 RKMK increment (`1 ≤ j`, nodes in `[0, 1]`)
and the midpoint generator `h • A (t + h / 2)` on `[t, t + h] ⊆ [0, T]`. -/
theorem norm_rkmkExplicitInc_sub_midpoint_le (T : ButcherTableau s) {j : ℕ} (hj : 1 ≤ j)
    (hT2 : T.IsOrderTwo) (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    {A A' A'' : ℝ → R} {T_end t h M₀ M₁ M₂ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀)
    (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂)
    (hbound : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2) :
    ‖T.rkmkExplicitInc j A t h - h • A (t + h / 2)‖ ≤
      (T.weightNorm * T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) +
        (T.weightNorm + 1) * M₂ / 2) * h ^ 3 := by
  have hT_nn : 0 ≤ T_end := by linarith
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  let f : ℝ → R := fun u ↦ A (t + u)
  let f' : ℝ → R := fun u ↦ A' (t + u)
  let f'' : ℝ → R := fun u ↦ A'' (t + u)
  have hsub : MapsTo (fun u : ℝ ↦ t + u) (Icc 0 h) (Icc 0 T_end) := fun u hu ↦
    ⟨add_nonneg ht0 hu.1, by linarith [hu.2]⟩
  have hf_cont : ContinuousOn f (Icc 0 h) :=
    hA_cont.comp (continuous_const.add continuous_id).continuousOn hsub
  have hf' : ∀ u ∈ Icc 0 h, HasDerivWithinAt f (f' u) (Icc 0 h) u := fun u hu ↦
    ((hA' (t + u) (hsub hu)).scomp u ((hasDerivWithinAt_id u (Icc 0 h)).const_add t)
      hsub).congr_deriv (one_smul _ _)
  have hf'' : ∀ u ∈ Icc 0 h, HasDerivWithinAt f' (f'' u) (Icc 0 h) u := fun u hu ↦
    ((hA'' (t + u) (hsub hu)).scomp u ((hasDerivWithinAt_id u (Icc 0 h)).const_add t)
      hsub).congr_deriv (one_smul _ _)
  have hfM₂ : ∀ u ∈ Icc 0 h, ‖f'' u‖ ≤ M₂ := fun u hu ↦ hM₂ (t + u) (hsub hu)
  have hrem : ∀ u ∈ Icc 0 h, ‖f u - f 0 - u • f' 0‖ ≤ M₂ / 2 * u ^ 2 →
      ‖f u - f 0 - u • f' 0‖ ≤ M₂ / 2 * h ^ 2 := fun u hu hle ↦ by
    refine hle.trans ?_
    gcongr
    · exact hu.1
    · exact hu.2
  have hrem' : ∀ u ∈ Icc 0 h, ‖f u - f 0 - u • f' 0‖ ≤ M₂ / 2 * h ^ 2 := fun u hu ↦
    hrem u hu (norm_taylor_remainder_le hh hf_cont hf' hf'' hfM₂ hu)
  have hb1 : ∑ i : Fin s, T.weights i = 1 :=
    (isOrderOne_iff.mp hT2.isOrderOne)
  have hb2 : ∑ i : Fin s, T.weights i * T.nodes i = 1 / 2 :=
    (isOrderTwo_iff.mp hT2).2
  have hsplit : T.rkmkExplicitInc j A t h - h • A (t + h / 2) =
      h • (∑ i : Fin s, T.weights i • (T.rkmkStagesF j A t h i - A (t + h * T.nodes i))) +
        h • ((∑ i : Fin s, T.weights i • (f (h * T.nodes i) - f 0 - (h * T.nodes i) • f' 0)) -
          (f (h / 2) - f 0 - (h / 2) • f' 0)) := by
    rw [rkmkExplicitInc_def, ← smul_add, ← smul_sub]
    congr 1
    simp only [f, f', add_zero]
    calc
      (∑ i : Fin s, T.weights i • T.rkmkStagesF j A t h i) - A (t + h / 2)
          = (∑ i : Fin s, T.weights i • (T.rkmkStagesF j A t h i - A (t + h * T.nodes i))) +
              ((∑ i : Fin s, T.weights i • A (t + h * T.nodes i)) - A (t + h / 2)) := by
            simp only [smul_sub, Finset.sum_sub_distrib]; abel
      _ = (∑ i : Fin s, T.weights i • (T.rkmkStagesF j A t h i - A (t + h * T.nodes i))) +
              ((∑ i : Fin s, T.weights i • (A (t + h * T.nodes i) - A t -
                  (h * T.nodes i) • A' t)) -
                (A (t + h / 2) - A t - (h / 2) • A' t)) := by
            congr 1
            have hsum_rem :
                ∑ i : Fin s, T.weights i • (A (t + h * T.nodes i) - A t - (h * T.nodes i) • A' t) =
                  (∑ i : Fin s, T.weights i • A (t + h * T.nodes i)) -
                    (∑ i : Fin s, T.weights i) • A t -
                    (h * ∑ i : Fin s, T.weights i * T.nodes i) • A' t := by
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.mul_sum]
              simp_rw [smul_smul, mul_left_comm, ← Finset.sum_smul]
            rw [hsum_rem, hb1, hb2, one_smul, show h * (1 / 2 : ℝ) = h / 2 by ring]
            abel_nf
  have hF_bnd : ‖h • ∑ i : Fin s, T.weights i •
        (T.rkmkStagesF j A t h i - A (t + h * T.nodes i))‖ ≤
      T.weightNorm * T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    have hsum : ‖∑ i : Fin s, T.weights i •
          (T.rkmkStagesF j A t h i - A (t + h * T.nodes i))‖ ≤
        T.weightNorm *
          (T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) * h ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin s,
          ‖T.weights i • (T.rkmkStagesF j A t h i - A (t + h * T.nodes i))‖ ≤
            |T.weights i| *
              (T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) * h ^ 2) := fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_rkmkStagesF_sub_node_le T hj hh ht0 htT hc hA' hM₀ hM₁ hbound i) (abs_nonneg _)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.sum_mul, T.weightNorm_def]
    exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)
  have hQ_bnd : ‖h • ((∑ i : Fin s, T.weights i •
          (f (h * T.nodes i) - f 0 - (h * T.nodes i) • f' 0)) -
        (f (h / 2) - f 0 - (h / 2) • f' 0))‖ ≤
      (T.weightNorm + 1) * M₂ / 2 * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    have hsum_r : ‖∑ i : Fin s, T.weights i •
          (f (h * T.nodes i) - f 0 - (h * T.nodes i) • f' 0)‖ ≤
        T.weightNorm * (M₂ / 2 * h ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin s,
          ‖T.weights i • (f (h * T.nodes i) - f 0 - (h * T.nodes i) • f' 0)‖ ≤
            |T.weights i| * (M₂ / 2 * h ^ 2) := fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (hrem' (h * T.nodes i) ⟨mul_nonneg hh (hc i).1, mul_le_of_le_one_right hh (hc i).2⟩)
          (abs_nonneg _)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.sum_mul, T.weightNorm_def]
    have hmid_r := hrem' (h / 2) ⟨by linarith, by linarith⟩
    have hdiff := (norm_sub_le _ _).trans (add_le_add hsum_r hmid_r)
    exact (mul_le_mul_of_nonneg_left hdiff hh).trans_eq (by ring)
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add hF_bnd hQ_bnd)).trans_eq (by ring)

/-- **Local Third-Order Truncation Error of Explicit Order-2 RKMK**:
on `[t, t + h] ⊆ [0, T]` with `1 ≤ j`, nodes in `[0, 1]`, and small `h`,
`‖T.rkmkExplicitStep j A t h Y - dysonSeries (A ∘ (t + ·)) h * Y‖ ≤ C_loc * h ^ 3 * ‖Y‖`. -/
theorem norm_rkmkExplicitStep_local_le [CompleteSpace R] (T : ButcherTableau s) {j : ℕ}
    (hj : 1 ≤ j) (hT2 : T.IsOrderTwo) (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    {A A' A'' : ℝ → R} {T_end t h M₀ M₁ M₂ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀)
    (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂)
    (hbound : h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) < 1 / 2) (Y : R) :
    ‖T.rkmkExplicitStep j A t h Y - LieGroup.dysonSeries (fun u ↦ A (t + u)) h * Y‖ ≤
      Real.exp 1 *
        ((T.weightNorm * T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) +
          (T.weightNorm + 1) * M₂ / 2) +
          (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3)) * h ^ 3 * ‖Y‖ := by
  have hT_nn : 0 ≤ T_end := by linarith
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hbound_stage : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2 := by
    have h1 : h * T.rowSumNorm * (2 * M₀) ≤ h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) := by
      have : T.rowSumNorm ≤ 1 + T.rowSumNorm + T.weightNorm := by
        linarith [T.weightNorm_nonneg]
      rw [mul_assoc]
      gcongr
    exact h1.trans hbound.le
  have hbound_M₀ : h * M₀ < 1 / 2 := by
    have h1 : M₀ ≤ (1 + T.rowSumNorm + T.weightNorm) * (2 * M₀) := by
      have hrow_nn := T.rowSumNorm_nonneg
      have hwt_nn := T.weightNorm_nonneg
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hh).trans_lt hbound
  let f : ℝ → R := fun u ↦ A (t + u)
  let f' : ℝ → R := fun u ↦ A' (t + u)
  let f'' : ℝ → R := fun u ↦ A'' (t + u)
  have hsub : MapsTo (fun u : ℝ ↦ t + u) (Icc 0 h) (Icc 0 T_end) := fun u hu ↦
    ⟨add_nonneg ht0 hu.1, by linarith [hu.2]⟩
  have hf_cont : ContinuousOn f (Icc 0 h) :=
    hA_cont.comp (continuous_const.add continuous_id).continuousOn hsub
  have hf' : ∀ u ∈ Icc 0 h, HasDerivWithinAt f (f' u) (Icc 0 h) u := fun u hu ↦
    ((hA' (t + u) (hsub hu)).scomp u ((hasDerivWithinAt_id u (Icc 0 h)).const_add t)
      hsub).congr_deriv (one_smul _ _)
  have hf''_deriv : ∀ u ∈ Ioo 0 h, HasDerivWithinAt f' (f'' u) (Icc 0 h) u := fun u hu ↦
    ((hA'' (t + u) (hsub (Ioo_subset_Icc_self hu))).scomp u
      ((hasDerivWithinAt_id u (Icc 0 h)).const_add t) hsub).congr_deriv (one_smul _ _)
  have hfM₀ : ∀ u ∈ Icc 0 h, ‖f u‖ ≤ M₀ := fun u hu ↦ hM₀ (t + u) (hsub hu)
  have hfM₁ : ∀ u ∈ Icc 0 h, ‖f' u‖ ≤ M₁ := fun u hu ↦ hM₁ (t + u) (hsub hu)
  have hfM₂ : ∀ u ∈ Icc 0 h, ‖f'' u‖ ≤ M₂ := fun u hu ↦ hM₂ (t + u) (hsub hu)
  have h_int_half : ∫ u in (0 : ℝ)..h, ‖f u‖ < 1 / 2 := by
    have hb : IntervalIntegrable (fun _ : ℝ ↦ M₀) volume 0 h := intervalIntegrable_const
    have hle : ∫ u in (0 : ℝ)..h, ‖f u‖ ≤ h * M₀ :=
      (intervalIntegral.integral_mono_on hh
        ((continuous_norm.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hh)
        hb fun u hu ↦ hfM₀ u hu).trans_eq (by simp)
    exact hle.trans_lt hbound_M₀
  have hinc_bnd : ‖T.rkmkExplicitInc j A t h‖ ≤ 1 := by
    rw [rkmkExplicitInc_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    have hsum : ‖∑ i : Fin s, T.weights i • T.rkmkStagesF j A t h i‖ ≤
        T.weightNorm * (2 * M₀) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin s, ‖T.weights i • T.rkmkStagesF j A t h i‖ ≤
          |T.weights i| * (2 * M₀) := fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_rkmkTheta_and_stagesF_le T j hh ht0 htT hc hM₀ hbound_stage i).2 (abs_nonneg _)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.sum_mul, T.weightNorm_def]
    have h1 : h * ‖∑ i : Fin s, T.weights i • T.rkmkStagesF j A t h i‖ ≤
        h * (T.weightNorm * (2 * M₀)) := mul_le_mul_of_nonneg_left hsum hh
    have h2 : h * (T.weightNorm * (2 * M₀)) ≤
        h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) := by
      have : T.weightNorm ≤ 1 + T.rowSumNorm + T.weightNorm := by
        linarith [T.rowSumNorm_nonneg]
      gcongr
    exact (h1.trans (h2.trans hbound.le)).trans (by norm_num)
  have hmsum_bnd : ‖LieGroup.magnusSum f h‖ ≤ 1 :=
    (LieGroup.norm_magnusSum_le hh hf_cont h_int_half.le ⟨hh, le_rfl⟩).trans
      (sub_le_self 1 (Real.sqrt_nonneg _))
  have hdiff_mid := norm_rkmkExplicitInc_sub_midpoint_le T hj hT2 hc hh ht0 htT hA_cont hA' hA''
    hM₀ hM₁ hM₂ hbound_stage
  have hdiff_mag := NumericalAnalysis.norm_magnusSum_sub_midpoint_le hh hf_cont hf' hf''_deriv
    hfM₀ hfM₁ hfM₂ hbound_M₀.le
  have hdiff_inc : ‖T.rkmkExplicitInc j A t h - LieGroup.magnusSum f h‖ ≤
      ((T.weightNorm * T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) +
          (T.weightNorm + 1) * M₂ / 2) +
        (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3)) * h ^ 3 := by
    have htri := norm_add_le (T.rkmkExplicitInc j A t h - h • A (t + h / 2))
      (h • A (t + h / 2) - LieGroup.magnusSum f h)
    rw [sub_add_sub_cancel] at htri
    rw [norm_sub_rev (h • A (t + h / 2))] at htri
    have hfa : f (h / 2) = A (t + h / 2) := rfl
    rw [← hfa] at htri
    linarith
  have hexp_eq : LieGroup.dysonSeries f h = NormedSpace.exp (LieGroup.magnusSum f h) :=
    (LieGroup.exp_magnusSum_eq_dysonSeries hh hf_cont h_int_half ⟨hh, le_rfl⟩).symm
  rw [rkmkExplicitStep_apply, hexp_eq, ← sub_mul]
  refine (norm_mul_le _ Y).trans ?_
  have hexp := (NumericalAnalysis.norm_exp_sub_exp_le hinc_bnd hmsum_bnd).trans
    (mul_le_mul_of_nonneg_left hdiff_inc (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (by ring)

/-- **Global Order-2 Convergence of Explicit RKMK**:
for any explicit order-2 tableau `T` with nodes in `[0, 1]`, `1 ≤ j`, and `k * h ≤ T`,
`‖T.rkmkExplicitRollout j A 0 h 1 k - dysonSeries A (k * h)‖ = O(h ^ 2)`. -/
theorem norm_rkmkExplicitRollout_sub_dysonSeries_le [CompleteSpace R] (T : ButcherTableau s)
    {j : ℕ} (hj : 1 ≤ j) (hT2 : T.IsOrderTwo) (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    {A A' A'' : ℝ → R} {T_end h M₀ M₁ M₂ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀)
    (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂)
    (hbound : h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) < 1 / 2)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end) :
    let C_loc : ℝ := Real.exp 1 *
      ((T.weightNorm * T.rowSumNorm * M₀ * (8 * T.rowSumNorm * M₀ ^ 2 + 2 * M₁) +
          (T.weightNorm + 1) * M₂ / 2) +
        (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3))
    ‖T.rkmkExplicitRollout j A 0 h 1 k - LieGroup.dysonSeries A (k * h)‖ ≤
      ‖(1 : R)‖ * Real.exp (T_end * max (T.weightNorm * (2 * M₀)) M₀) * C_loc * T_end * h ^ 2 := by
  intro C_loc
  have hT_nn : 0 ≤ T_end := (mul_nonneg (Nat.cast_nonneg k) hh).trans hkT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hC_nn : 0 ≤ C_loc := by
    dsimp [C_loc]
    have h1 : 0 ≤ T.weightNorm := T.weightNorm_nonneg
    have h2 : 0 ≤ T.rowSumNorm := T.rowSumNorm_nonneg
    positivity
  have hΛ_nn : 0 ≤ T.weightNorm * (2 * M₀) := mul_nonneg T.weightNorm_nonneg (by positivity)
  have hbound_stage : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2 := by
    have h1 : h * T.rowSumNorm * (2 * M₀) ≤ h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) := by
      have : T.rowSumNorm ≤ 1 + T.rowSumNorm + T.weightNorm := by linarith [T.weightNorm_nonneg]
      rw [mul_assoc]; gcongr
    exact h1.trans hbound.le
  have h_roll_eq : ∀ n : ℕ, T.rkmkExplicitRollout j A 0 h 1 n =
      Nat.rec (1 : R)
        (fun m cur ↦
          NumericalAnalysis.lieGroupExpStep (T.rkmkExplicitInc j A) (m * h) h cur) n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => simp [rkmkExplicitRollout_succ, rkmkExplicitStep, ih]
  rw [h_roll_eq k]
  refine NumericalAnalysis.norm_expGenRollout_sub_dysonSeries_le hh hC_nn hΛ_nn hA_cont hM₀
    ?_ ?_ hkT
  · intro t ht0 htT
    rw [rkmkExplicitInc_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    have hsum : ‖∑ i : Fin s, T.weights i • T.rkmkStagesF j A t h i‖ ≤
        T.weightNorm * (2 * M₀) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin s, ‖T.weights i • T.rkmkStagesF j A t h i‖ ≤
          |T.weights i| * (2 * M₀) := fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_rkmkTheta_and_stagesF_le T j hh ht0 htT hc hM₀ hbound_stage i).2 (abs_nonneg _)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.sum_mul, T.weightNorm_def]
    exact mul_le_mul_of_nonneg_left hsum hh
  · intro t ht0 htT Y
    exact T.norm_rkmkExplicitStep_local_le hj hT2 hc hh ht0 htT hA_cont hA' hA'' hM₀ hM₁ hM₂
      hbound Y

end RKMKConvergence

end ButcherTableau
