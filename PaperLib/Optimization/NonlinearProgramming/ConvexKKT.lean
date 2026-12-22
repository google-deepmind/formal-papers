module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Convex KKT Sufficiency

Global primal optimality, Lagrangian minimality, active-constraint slices, and strict-convexity
uniqueness for Karush–Kuhn–Tucker points of convex nonlinear programs
$\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$ on real normed vector spaces:

1. **Convexity of feasible sets and Lagrangians**: convexity of `Ω ∩ P.feasibleSet`
   (`convex_inter_feasibleSet`), convexity of `y ↦ P.lagrangian y μ lam` (`convexOn_lagrangian`),
   affine-equality convenience theorems (`convexOn_lagrangian_of_affine`,
   `convexOn_lagrangian_of_affineMap`), and strict convexity variants (`strictConvexOn_lagrangian`,
   `strictConvexOn_lagrangian_of_affine`).
2. **Lagrangian minimality & global primal optimality**: global minimality of the Lagrangian on `Ω`
   at a differentiable KKT point (`isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian`,
   `isMinOn_lagrangian_of_isKKTPoint_of_convexOn`, `isMinOn_lagrangian_of_isKKTPoint_of_affine`),
   global primal optimality on `Ω ∩ P.feasibleSet` and on `P.feasibleSet`
   (`isMinOn_of_isKKTPoint_of_convexOn_lagrangian`, `isMinOn_of_isKKTPoint_of_convexOn`,
   `isMinOn_of_isKKTPoint_of_affine`, `isMinOn_feasibleSet_of_isKKTPoint_of_convexOn`,
   `isMinOn_feasibleSet_of_isKKTPoint_of_affine`), plus `HasFDerivAt` variants.
3. **Optimal slices & strict multiplier activity**: any `y ∈ Ω ∩ P.feasibleSet` satisfying
   `P.obj y ≤ P.obj x` attains `P.obj y = P.obj x`, minimizes the Lagrangian on `Ω`, and activates
   every constraint with `0 < lam j` (`obj_eq_of_isKKTPoint_of_obj_le`,
   `isMinOn_lagrangian_of_isKKTPoint_of_obj_le`, `ineqCon_eq_zero_of_isKKTPoint_of_obj_le`,
   `ineqCon_midpoint_eq_zero_of_isKKTPoint_of_obj_le`).
4. **Uniqueness under strict convexity**: strict primal growth and uniqueness when `P.obj` (or the
   Lagrangian) is strictly convex on `Ω` (`lt_of_isKKTPoint_of_strictConvexOn`,
   `eq_of_isKKTPoint_of_isMinOn_of_strictConvexOn`, `eq_of_isKKTPoint_of_strictConvexOn`,
   `eq_of_isKKTPoint_univ_of_strictConvexOn`).
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: positive nonlinear strictly convex KKT
   program with active multiplier `0 < lam 0` and unique global minimizer, plus non-convex
   objective and non-concave inequality counterexamples where KKT and LICQ hold at non-minimizers.

## Main declarations

- `Optimization.NonlinearProgram.convex_inter_feasibleSet`,
  `Optimization.NonlinearProgram.convex_feasibleSet`,
  `Optimization.NonlinearProgram.convexOn_lagrangian`,
  `Optimization.NonlinearProgram.convexOn_lagrangian_of_affine`,
  `Optimization.NonlinearProgram.convexOn_lagrangian_of_affineMap`,
  `Optimization.NonlinearProgram.strictConvexOn_lagrangian`,
  `Optimization.NonlinearProgram.strictConvexOn_lagrangian_of_affine`.
- `Optimization.NonlinearProgram.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian`,
  `Optimization.NonlinearProgram.isMinOn_lagrangian_of_isKKTPoint_of_convexOn`,
  `Optimization.NonlinearProgram.isMinOn_lagrangian_of_isKKTPoint_of_affine`,
  `Optimization.NonlinearProgram.isMinOn_of_isKKTPoint_of_convexOn_lagrangian`,
  `Optimization.NonlinearProgram.isMinOn_of_isKKTPoint_of_convexOn`,
  `Optimization.NonlinearProgram.isMinOn_of_isKKTPoint_of_affine`,
  `Optimization.NonlinearProgram.isMinOn_feasibleSet_of_isKKTPoint_of_convexOn_lagrangian`,
  `Optimization.NonlinearProgram.isMinOn_feasibleSet_of_isKKTPoint_of_convexOn`,
  `Optimization.NonlinearProgram.isMinOn_feasibleSet_of_isKKTPoint_of_affine`.
- `Optimization.NonlinearProgram.obj_eq_of_isKKTPoint_of_obj_le`,
  `Optimization.NonlinearProgram.isMinOn_lagrangian_of_isKKTPoint_of_obj_le`,
  `Optimization.NonlinearProgram.ineqCon_eq_zero_of_isKKTPoint_of_obj_le`,
  `Optimization.NonlinearProgram.ineqCon_midpoint_eq_zero_of_isKKTPoint_of_obj_le`.
- `Optimization.NonlinearProgram.lt_of_isKKTPoint_of_strictConvexOn_lagrangian`,
  `Optimization.NonlinearProgram.lt_of_isKKTPoint_of_strictConvexOn`,
  `Optimization.NonlinearProgram.eq_of_isKKTPoint_of_isMinOn_of_strictConvexOn`,
  `Optimization.NonlinearProgram.eq_of_isKKTPoint_of_strictConvexOn`,
  `Optimization.NonlinearProgram.eq_of_isKKTPoint_univ_of_strictConvexOn`.
- `Optimization.exists_strictConvex_concave_kkt_unique_min_fin2`,
  `Optimization.exists_kkt_licq_not_isMinOn_nonconvex_obj_fin2`,
  `Optimization.exists_kkt_licq_not_isMinOn_nonconcave_ineq_fin2`.

## References

* Mariana Sarkociová Remešíková, Peter Sarkoci, Mária Trnovská, *Length-minimizing LED Trees*,
  arXiv:2408.11385 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Optimization

namespace NonlinearProgram

/-! ### 1. Feasible Set and Lagrangian Convexity -/

section Convexity

private lemma concaveOn_finset_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConcaveOn ℝ Ω (f i)) :
    ConcaveOn ℝ Ω (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hΩ
  | @insert a t ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma concaveOn_const_mul_of_convexOn_of_concaveOn {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {Ω : Set E} {g : E → ℝ} (hg1 : ConvexOn ℝ Ω g) (hg2 : ConcaveOn ℝ Ω g) (c : ℝ) :
    ConcaveOn ℝ Ω (fun x ↦ c * g x) := by
  rcases le_total 0 c with hc | hc
  · simpa [smul_eq_mul] using hg2.smul hc
  · have hneg : ConcaveOn ℝ Ω (-(fun x ↦ (-c) • g x)) := (hg1.smul (neg_nonneg.2 hc)).neg
    refine hneg.congr fun x _ ↦ ?_
    simp [smul_eq_mul]

private lemma convexOn_and_concaveOn_of_eqOn_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {g : E → ℝ} {L : E →ᵃ[ℝ] ℝ} (hEq : Set.EqOn g L Ω) :
    ConvexOn ℝ Ω g ∧ ConcaveOn ℝ Ω g := by
  refine ⟨⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩, ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · rw [hEq hx, hEq hy, hEq (hΩ hx hy ha hb hab)]
    exact (Convex.combo_affine_apply hab).le
  · rw [hEq hx, hEq hy, hEq (hΩ hx hy ha hb hab)]
    exact (Convex.combo_affine_apply hab).ge

/-- Convexity of `Ω ∩ P.feasibleSet` when `Ω` is convex, each `P.eqCon i` is both convex and
concave on `Ω`, and each `P.ineqCon j` is concave on `Ω`. -/
theorem convex_inter_feasibleSet {E ιEq ιIneq : Type*} [AddCommMonoid E] [SMul ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    Convex ℝ (Ω ∩ P.feasibleSet) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hΩ hx.1 hy.1 ha hb hab, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hle : P.eqCon i (a • x + b • y) ≤ 0 := by
      have h1 := (hEq i).1.2 hx.1 hy.1 ha hb hab
      simp only [hx.2.1 i, hy.2.1 i, smul_zero, add_zero] at h1
      exact h1
    have hge : 0 ≤ P.eqCon i (a • x + b • y) := by
      have h2 := (hEq i).2.2 hx.1 hy.1 ha hb hab
      simp only [hx.2.1 i, hy.2.1 i, smul_zero, add_zero] at h2
      exact h2
    exact le_antisymm hle hge
  · have h3 := (hIneq j).2 hx.1 hy.1 ha hb hab
    have hnonneg : 0 ≤ a • P.ineqCon j x + b • P.ineqCon j y :=
      add_nonneg (smul_nonneg ha (hx.2.2 j)) (smul_nonneg hb (hy.2.2 j))
    exact hnonneg.trans h3

/-- Convexity of `Ω ∩ P.feasibleSet` when equality constraints agree with affine maps on `Ω` and
inequality constraints are concave on `Ω`. -/
theorem convex_inter_feasibleSet_of_affineMap {E ιEq ιIneq : Type*} [AddCommGroup E] [Module ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hEq : ∀ i, ∃ L : E →ᵃ[ℝ] ℝ, Set.EqOn (P.eqCon i) L Ω)
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    Convex ℝ (Ω ∩ P.feasibleSet) :=
  P.convex_inter_feasibleSet hΩ
    (fun i ↦ let ⟨_, hL⟩ := hEq i; convexOn_and_concaveOn_of_eqOn_affineMap hΩ hL) hIneq

/-- Global convexity of `P.feasibleSet` when equality constraints are convex and concave on
`Set.univ` and inequality constraints are concave on `Set.univ`. -/
theorem convex_feasibleSet {E ιEq ιIneq : Type*} [AddCommMonoid E] [SMul ℝ E]
    (P : NonlinearProgram E ιEq ιIneq)
    (hEq : ∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) :
    Convex ℝ P.feasibleSet := by
  simpa only [Set.univ_inter] using P.convex_inter_feasibleSet convex_univ hEq hIneq

section LagrangianConvexity
variable {E ιEq ιIneq : Type*} [AddCommMonoid E] [SMul ℝ E] [Fintype ιEq] [Fintype ιIneq]

/-- **Convexity of the Lagrangian**: if `P.obj` is convex on `Ω`, each `μ i * P.eqCon i` is
concave on `Ω`, each `P.ineqCon j` is concave on `Ω`, and `0 ≤ lam j`, then
`fun y ↦ P.lagrangian y μ lam` is convex on `Ω`. -/
theorem convexOn_lagrangian (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConcaveOn ℝ Ω (fun x ↦ μ i * P.eqCon i x))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hlam : ∀ j, 0 ≤ lam j) :
    ConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam) := by
  have hSumEq : ConcaveOn ℝ Ω (fun y ↦ ∑ i, μ i * P.eqCon i y) :=
    concaveOn_finset_sum hObj.1 fun i _ ↦ hEq i
  have hSumIneq : ConcaveOn ℝ Ω (fun y ↦ ∑ j, lam j * P.ineqCon j y) :=
    concaveOn_finset_sum hObj.1 fun j _ ↦ by
      simpa [smul_eq_mul] using (hIneq j).smul (hlam j)
  exact (hObj.sub hSumEq).sub hSumIneq

/-- **Convexity of the Lagrangian with affine equality constraints**: when each `P.eqCon i` is
both convex and concave on `Ω`, `fun y ↦ P.lagrangian y μ lam` is convex on `Ω` for all `μ` and
all `lam ≥ 0`. -/
theorem convexOn_lagrangian_of_affine (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hlam : ∀ j, 0 ≤ lam j) :
    ConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam) :=
  P.convexOn_lagrangian μ lam hObj
    (fun i ↦ concaveOn_const_mul_of_convexOn_of_concaveOn (hEq i).1 (hEq i).2 (μ i))
    hIneq hlam

/-- **Strict convexity of the Lagrangian**: if `P.obj` is strictly convex on `Ω`, each
`μ i * P.eqCon i` is concave on `Ω`, each `P.ineqCon j` is concave on `Ω`, and `0 ≤ lam j`, then
`fun y ↦ P.lagrangian y μ lam` is strictly convex on `Ω`. -/
theorem strictConvexOn_lagrangian (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (hObj : StrictConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConcaveOn ℝ Ω (fun x ↦ μ i * P.eqCon i x))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hlam : ∀ j, 0 ≤ lam j) :
    StrictConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam) := by
  have hSumEq : ConcaveOn ℝ Ω (fun y ↦ ∑ i, μ i * P.eqCon i y) :=
    concaveOn_finset_sum hObj.1 fun i _ ↦ hEq i
  have hSumIneq : ConcaveOn ℝ Ω (fun y ↦ ∑ j, lam j * P.ineqCon j y) :=
    concaveOn_finset_sum hObj.1 fun j _ ↦ by
      simpa [smul_eq_mul] using (hIneq j).smul (hlam j)
  exact (hObj.sub_concaveOn hSumEq).sub_concaveOn hSumIneq

/-- **Strict convexity of the Lagrangian with affine equality constraints**: when `P.obj` is
strictly convex on `Ω` and each `P.eqCon i` is both convex and concave on `Ω`,
`fun y ↦ P.lagrangian y μ lam` is strictly convex on `Ω` for all `μ` and all `lam ≥ 0`. -/
theorem strictConvexOn_lagrangian_of_affine (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (hObj : StrictConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hlam : ∀ j, 0 ≤ lam j) :
    StrictConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam) :=
  P.strictConvexOn_lagrangian μ lam hObj
    (fun i ↦ concaveOn_const_mul_of_convexOn_of_concaveOn (hEq i).1 (hEq i).2 (μ i))
    hIneq hlam

end LagrangianConvexity

section LagrangianConvexityAffineMap
variable {E ιEq ιIneq : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ιEq] [Fintype ιIneq]

/-- **Convexity of the Lagrangian with `AffineMap` equality constraints**: when each `P.eqCon i`
agrees on `Ω` with an affine map `E →ᵃ[ℝ] ℝ`, `fun y ↦ P.lagrangian y μ lam` is convex on `Ω`
for all `μ` and all `lam ≥ 0`. -/
theorem convexOn_lagrangian_of_affineMap (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ∃ L : E →ᵃ[ℝ] ℝ, Set.EqOn (P.eqCon i) L Ω)
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hlam : ∀ j, 0 ≤ lam j) :
    ConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam) :=
  P.convexOn_lagrangian_of_affine μ lam hObj
    (fun i ↦ let ⟨_, hL⟩ := hEq i; convexOn_and_concaveOn_of_eqOn_affineMap hObj.1 hL)
    hIneq hlam

/-- **Strict convexity of the Lagrangian with `AffineMap` equality constraints**: when `P.obj` is
strictly convex on `Ω` and each `P.eqCon i` agrees on `Ω` with an affine map `E →ᵃ[ℝ] ℝ`,
`fun y ↦ P.lagrangian y μ lam` is strictly convex on `Ω` for all `μ` and all `lam ≥ 0`. -/
theorem strictConvexOn_lagrangian_of_affineMap (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (hObj : StrictConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ∃ L : E →ᵃ[ℝ] ℝ, Set.EqOn (P.eqCon i) L Ω)
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hlam : ∀ j, 0 ≤ lam j) :
    StrictConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam) :=
  P.strictConvexOn_lagrangian_of_affine μ lam hObj
    (fun i ↦ let ⟨_, hL⟩ := hEq i; convexOn_and_concaveOn_of_eqOn_affineMap hObj.1 hL)
    hIneq hlam

end LagrangianConvexityAffineMap

end Convexity

/-! ### 2. Lagrangian Minimality and Global KKT Sufficiency -/

section LagrangianAndPrimalIdentity
variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- At any feasible point satisfying complementary slackness (in particular at any KKT point),
the Lagrangian value equals the primal objective `P.obj x`. -/
theorem lagrangian_eq_obj_of_feasible_compl (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hx : P.IsFeasible x)
    (hcomp : ∀ j, lam j * P.ineqCon j x = 0) :
    P.lagrangian x μ lam = P.obj x := by
  simp [lagrangian_apply, hx.1, hcomp]

/-- At any KKT point `(x, μ, lam)`, `P.lagrangian x μ lam = P.obj x`. -/
theorem lagrangian_eq_obj_of_isKKTPoint {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam) : P.lagrangian x μ lam = P.obj x :=
  P.lagrangian_eq_obj_of_feasible_compl hkkt.1 hkkt.compl_slackness

/-- For any feasible point `y` and nonnegative multipliers `lam ≥ 0`, `P.lagrangian y μ lam`
lower-bounds `P.obj y`. -/
theorem lagrangian_le_obj_of_isFeasible (P : NonlinearProgram E ιEq ιIneq) {y : E}
    (μ : ιEq → ℝ) {lam : ιIneq → ℝ} (hy : P.IsFeasible y) (hlam : ∀ j, 0 ≤ lam j) :
    P.lagrangian y μ lam ≤ P.obj y := by
  have hsum : 0 ≤ ∑ j, lam j * P.ineqCon j y :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hy.2 j)
  rw [lagrangian_apply]
  have heq : (∑ i, μ i * P.eqCon i y) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hy.1 i]
  rw [heq, sub_zero]
  exact sub_le_self _ hsum

end LagrangianAndPrimalIdentity

section Sufficiency
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Construct `P.IsKKTPoint x μ lam` from explicit `HasFDerivAt` certificates. -/
theorem isKKTPoint_of_hasFDerivAt (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E}
    {g' : ιIneq → StrongDual ℝ E}
    (hfeas : P.IsFeasible x) (hlam : ∀ j, 0 ≤ lam j)
    (hcomp : ∀ j, lam j * P.ineqCon j x = 0)
    (hf : HasFDerivAt P.obj f' x)
    (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x)
    (hstat : f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j) = 0) :
    P.IsKKTPoint x μ lam := by
  refine ⟨hfeas, hlam, hcomp, ?_⟩
  simpa only [hf.fderiv, (hEq _).fderiv, (hIneq _).fderiv] using hstat

/-- **Lagrangian global minimality at a KKT point (convex Lagrangian)**: if `x ∈ Ω` is a
differentiable KKT point of `P` with multipliers `(μ, lam)` and `y ↦ P.lagrangian y μ lam` is
convex on `Ω`, then `x` globally minimizes `y ↦ P.lagrangian y μ lam` on `Ω`. -/
theorem isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam)) :
    IsMinOn (fun y ↦ P.lagrangian y μ lam) Ω x := by
  have hderiv : HasFDerivAt (fun y ↦ P.lagrangian y μ lam) (0 : StrongDual ℝ E) x := by
    have h := P.hasFDerivAt_lagrangian (μ := μ) (lam := lam) hObjDiff.hasFDerivAt
      (fun i ↦ (hEqDiff i).hasFDerivAt) (fun j ↦ (hIneqDiff j).hasFDerivAt)
    simpa only [hObjDiff.hasFDerivAt.fderiv, (hEqDiff _).hasFDerivAt.fderiv,
      (hIneqDiff _).hasFDerivAt.fderiv, hkkt.stationarity] using h
  exact hLag.isMinOn_of_hasFDerivAt_zero hx hderiv

/-- **Lagrangian global minimality at a KKT point**: if `x ∈ Ω` is a differentiable KKT point
with convex `P.obj`, concave `μ i * P.eqCon i`, and concave `P.ineqCon j` on `Ω`, then `x`
globally minimizes `y ↦ P.lagrangian y μ lam` on `Ω`. -/
theorem isMinOn_lagrangian_of_isKKTPoint_of_convexOn
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConcaveOn ℝ Ω (fun y ↦ μ i * P.eqCon i y))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    IsMinOn (fun y ↦ P.lagrangian y μ lam) Ω x :=
  P.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.convexOn_lagrangian μ lam hObj hEq hIneq hkkt.2.1)

/-- **Lagrangian global minimality at a KKT point (affine equality constraints)**: if `x ∈ Ω` is
a differentiable KKT point with convex `P.obj`, convex-and-concave `P.eqCon i`, and concave
`P.ineqCon j` on `Ω`, then `x` globally minimizes `y ↦ P.lagrangian y μ lam` on `Ω`. -/
theorem isMinOn_lagrangian_of_isKKTPoint_of_affine
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    IsMinOn (fun y ↦ P.lagrangian y μ lam) Ω x :=
  P.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.convexOn_lagrangian_of_affine μ lam hObj hEq hIneq hkkt.2.1)

/-- `HasFDerivAt` variant of Lagrangian global minimality for a convex Lagrangian. -/
theorem isMinOn_lagrangian_of_hasFDerivAt_of_convexOn_lagrangian
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hx : x ∈ Ω) (hfeas : P.IsFeasible x) (hlam : ∀ j, 0 ≤ lam j)
    (hcomp : ∀ j, lam j * P.ineqCon j x = 0)
    (hf : HasFDerivAt P.obj f' x)
    (hEqD : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneqD : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x)
    (hstat : f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j) = 0)
    (hLag : ConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam)) :
    IsMinOn (fun y ↦ P.lagrangian y μ lam) Ω x :=
  P.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian hx
    (P.isKKTPoint_of_hasFDerivAt hfeas hlam hcomp hf hEqD hIneqD hstat)
    hf.differentiableAt (fun i ↦ (hEqD i).differentiableAt)
    (fun j ↦ (hIneqD j).differentiableAt) hLag

/-- **Global primal optimality from KKT (convex Lagrangian)**: if `x ∈ Ω` is a differentiable KKT
point of `P` with multipliers `(μ, lam)` and `y ↦ P.lagrangian y μ lam` is convex on `Ω`, then `x`
globally minimizes `P.obj` on `Ω ∩ P.feasibleSet`. -/
theorem isMinOn_of_isKKTPoint_of_convexOn_lagrangian
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Ω (fun y ↦ P.lagrangian y μ lam)) :
    IsMinOn P.obj (Ω ∩ P.feasibleSet) x := by
  have hmin := P.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian
    hx hkkt hObjDiff hEqDiff hIneqDiff hLag
  intro y hy
  calc P.obj x = P.lagrangian x μ lam := (P.lagrangian_eq_obj_of_isKKTPoint hkkt).symm
    _ ≤ P.lagrangian y μ lam := hmin hy.1
    _ ≤ P.obj y := P.lagrangian_le_obj_of_isFeasible μ hy.2 hkkt.2.1

/-- **Convex KKT sufficiency theorem on `Ω ∩ P.feasibleSet`**: if `x ∈ Ω` is a differentiable KKT
point with convex `P.obj`, concave `μ i * P.eqCon i`, and concave `P.ineqCon j` on `Ω`, then `x`
globally minimizes `P.obj` on `Ω ∩ P.feasibleSet`. -/
theorem isMinOn_of_isKKTPoint_of_convexOn
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConcaveOn ℝ Ω (fun y ↦ μ i * P.eqCon i y))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    IsMinOn P.obj (Ω ∩ P.feasibleSet) x :=
  P.isMinOn_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.convexOn_lagrangian μ lam hObj hEq hIneq hkkt.2.1)

/-- **Convex KKT sufficiency theorem on `Ω ∩ P.feasibleSet` (affine equality constraints)**:
if `x ∈ Ω` is a differentiable KKT point with convex `P.obj`, convex-and-concave `P.eqCon i`, and
concave `P.ineqCon j` on `Ω`, then `x` globally minimizes `P.obj` on `Ω ∩ P.feasibleSet`. -/
theorem isMinOn_of_isKKTPoint_of_affine
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    IsMinOn P.obj (Ω ∩ P.feasibleSet) x :=
  P.isMinOn_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.convexOn_lagrangian_of_affine μ lam hObj hEq hIneq hkkt.2.1)

/-- **Convex KKT sufficiency theorem on `Ω ∩ P.feasibleSet` (`AffineMap` equalities)**:
if `x ∈ Ω` is a differentiable KKT point with convex `P.obj`, `P.eqCon i` affine on `Ω`, and
concave `P.ineqCon j` on `Ω`, then `x` globally minimizes `P.obj` on `Ω ∩ P.feasibleSet`. -/
theorem isMinOn_of_isKKTPoint_of_affineMap
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ∃ L : E →ᵃ[ℝ] ℝ, Set.EqOn (P.eqCon i) L Ω)
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    IsMinOn P.obj (Ω ∩ P.feasibleSet) x :=
  P.isMinOn_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.convexOn_lagrangian_of_affineMap μ lam hObj hEq hIneq hkkt.2.1)

/-- `HasFDerivAt` variant of convex KKT sufficiency on `Ω ∩ P.feasibleSet`. -/
theorem isMinOn_of_hasFDerivAt_of_convexOn
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hx : x ∈ Ω) (hfeas : P.IsFeasible x) (hlam : ∀ j, 0 ≤ lam j)
    (hcomp : ∀ j, lam j * P.ineqCon j x = 0)
    (hf : HasFDerivAt P.obj f' x)
    (hEqD : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneqD : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x)
    (hstat : f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j) = 0)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConcaveOn ℝ Ω (fun y ↦ μ i * P.eqCon i y))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    IsMinOn P.obj (Ω ∩ P.feasibleSet) x :=
  P.isMinOn_of_isKKTPoint_of_convexOn hx
    (P.isKKTPoint_of_hasFDerivAt hfeas hlam hcomp hf hEqD hIneqD hstat)
    hf.differentiableAt (fun i ↦ (hEqD i).differentiableAt)
    (fun j ↦ (hIneqD j).differentiableAt) hObj hEq hIneq

/-- Global specialization (`Ω = Set.univ`) of `isMinOn_of_isKKTPoint_of_convexOn_lagrangian`. -/
theorem isMinOn_feasibleSet_of_isKKTPoint_of_convexOn_lagrangian
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Set.univ (fun y ↦ P.lagrangian y μ lam)) :
    IsMinOn P.obj P.feasibleSet x := by
  simpa only [Set.univ_inter] using P.isMinOn_of_isKKTPoint_of_convexOn_lagrangian
    (mem_univ x) hkkt hObjDiff hEqDiff hIneqDiff hLag

/-- Global specialization (`Ω = Set.univ`) of `isMinOn_of_isKKTPoint_of_convexOn`. -/
theorem isMinOn_feasibleSet_of_isKKTPoint_of_convexOn
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Set.univ P.obj)
    (hEq : ∀ i, ConcaveOn ℝ Set.univ (fun y ↦ μ i * P.eqCon i y))
    (hIneq : ∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) :
    IsMinOn P.obj P.feasibleSet x := by
  simpa only [Set.univ_inter] using P.isMinOn_of_isKKTPoint_of_convexOn
    (mem_univ x) hkkt hObjDiff hEqDiff hIneqDiff hObj hEq hIneq

/-- Global specialization (`Ω = Set.univ`) of `isMinOn_of_isKKTPoint_of_affine`. -/
theorem isMinOn_feasibleSet_of_isKKTPoint_of_affine
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Set.univ P.obj)
    (hEq : ∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) :
    IsMinOn P.obj P.feasibleSet x := by
  simpa only [Set.univ_inter] using P.isMinOn_of_isKKTPoint_of_affine
    (mem_univ x) hkkt hObjDiff hEqDiff hIneqDiff hObj hEq hIneq

/-- Global specialization (`Ω = Set.univ`) of `isMinOn_of_isKKTPoint_of_affineMap`. -/
theorem isMinOn_feasibleSet_of_isKKTPoint_of_affineMap
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Set.univ P.obj)
    (hEq : ∀ i, ∃ L : E →ᵃ[ℝ] ℝ, Set.EqOn (P.eqCon i) L Set.univ)
    (hIneq : ∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) :
    IsMinOn P.obj P.feasibleSet x := by
  simpa only [Set.univ_inter] using P.isMinOn_of_isKKTPoint_of_affineMap
    (mem_univ x) hkkt hObjDiff hEqDiff hIneqDiff hObj hEq hIneq

end Sufficiency

/-! ### 3. Optimal Slice, Lagrangian Optimality, and Strict-Multiplier Activity -/

section OptimalSlice
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma lagrangian_chain_of_obj_le (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Ω (fun z ↦ P.lagrangian z μ lam))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hle : P.obj y ≤ P.obj x) :
    P.obj y = P.obj x ∧ P.lagrangian y μ lam = P.lagrangian x μ lam ∧
      ∑ j, lam j * P.ineqCon j y = 0 := by
  have hmin : IsMinOn (fun z ↦ P.lagrangian z μ lam) Ω x :=
    P.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
      hLag
  have hLx : P.lagrangian x μ lam = P.obj x := P.lagrangian_eq_obj_of_isKKTPoint hkkt
  have hLxy : P.lagrangian x μ lam ≤ P.lagrangian y μ lam := hmin hy.1
  have hLy_obj : P.lagrangian y μ lam ≤ P.obj y :=
    P.lagrangian_le_obj_of_isFeasible μ hy.2 hkkt.2.1
  have hobj_eq : P.obj y = P.obj x := by linarith
  have hL_eq : P.lagrangian y μ lam = P.lagrangian x μ lam := by linarith
  have hEq0 : (∑ i, μ i * P.eqCon i y) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hy.2.1 i]
  have hsum : ∑ j, lam j * P.ineqCon j y = 0 := by
    have hLy : P.lagrangian y μ lam = P.obj y - ∑ j, lam j * P.ineqCon j y := by
      rw [lagrangian_apply, hEq0, sub_zero]
    linarith
  exact ⟨hobj_eq, hL_eq, hsum⟩

/-- On the optimal slice `{y ∈ Ω ∩ P.feasibleSet | P.obj y ≤ P.obj x}` above a convex KKT point
`(x, μ, lam)`, `P.obj y = P.obj x`. -/
theorem obj_eq_of_isKKTPoint_of_obj_le (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Ω (fun z ↦ P.lagrangian z μ lam))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hle : P.obj y ≤ P.obj x) :
    P.obj y = P.obj x :=
  (P.lagrangian_chain_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff hLag hy hle).1

/-- Any optimal feasible point `y ∈ Ω ∩ P.feasibleSet` (`P.obj y ≤ P.obj x`) also globally
minimizes the Lagrangian `z ↦ P.lagrangian z μ lam` on `Ω`. -/
theorem isMinOn_lagrangian_of_isKKTPoint_of_obj_le (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Ω (fun z ↦ P.lagrangian z μ lam))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hle : P.obj y ≤ P.obj x) :
    IsMinOn (fun z ↦ P.lagrangian z μ lam) Ω y := by
  have hmin : IsMinOn (fun z ↦ P.lagrangian z μ lam) Ω x :=
    P.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
      hLag
  have hL_eq :=
    (P.lagrangian_chain_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff hLag hy hle).2.1
  intro z hz
  change P.lagrangian y μ lam ≤ P.lagrangian z μ lam
  rw [hL_eq]
  exact hmin hz

/-- **Strict-multiplier active constraint invariance**: if `P.IsKKTPoint x μ lam` with convex
Lagrangian on `Ω` and `y ∈ Ω ∩ P.feasibleSet` satisfies `P.obj y ≤ P.obj x`, then every inequality
constraint carrying a strictly positive multiplier `0 < lam j` is active at `y`
(`P.ineqCon j y = 0`). -/
theorem ineqCon_eq_zero_of_isKKTPoint_of_obj_le (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Ω (fun z ↦ P.lagrangian z μ lam))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hle : P.obj y ≤ P.obj x)
    {j : ιIneq} (hj : 0 < lam j) :
    P.ineqCon j y = 0 := by
  have hsum :=
    (P.lagrangian_chain_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff hLag hy hle).2.2
  have hterm : lam j * P.ineqCon j y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hkkt.2.1 k) (hy.2.2 k))).1 hsum j
      (Finset.mem_univ j)
  exact (mul_eq_zero.1 hterm).resolve_left hj.ne'

/-- Bundled optimal-slice conclusion: `P.obj y = P.obj x`, Lagrangian global minimality at `y`, and
activity `P.ineqCon j y = 0` for all `j` with `0 < lam j`. -/
theorem optimal_slice_of_isKKTPoint_of_obj_le (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : ConvexOn ℝ Ω (fun z ↦ P.lagrangian z μ lam))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hle : P.obj y ≤ P.obj x) :
    P.obj y = P.obj x ∧ IsMinOn (fun z ↦ P.lagrangian z μ lam) Ω y ∧
      ∀ j, 0 < lam j → P.ineqCon j y = 0 :=
  ⟨P.obj_eq_of_isKKTPoint_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff hLag hy hle,
   P.isMinOn_lagrangian_of_isKKTPoint_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff hLag hy hle,
   fun _ hj ↦ P.ineqCon_eq_zero_of_isKKTPoint_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff hLag hy
     hle hj⟩

/-- Convex-combination specialization of `ineqCon_eq_zero_of_isKKTPoint_of_obj_le`: any convex
combination of two optimal feasible points `y₁, y₂ ∈ Ω ∩ P.feasibleSet` activates every constraint
carrying a strictly positive multiplier `0 < lam j`. -/
theorem ineqCon_combo_eq_zero_of_isKKTPoint_of_obj_le
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x y₁ y₂ : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {a b : ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hy₁ : y₁ ∈ Ω ∩ P.feasibleSet) (hy₂ : y₂ ∈ Ω ∩ P.feasibleSet)
    (hle₁ : P.obj y₁ ≤ P.obj x) (hle₂ : P.obj y₂ ≤ P.obj x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {j : ιIneq} (hj : 0 < lam j) :
    P.ineqCon j (a • y₁ + b • y₂) = 0 := by
  have hm : a • y₁ + b • y₂ ∈ Ω ∩ P.feasibleSet :=
    (P.convex_inter_feasibleSet hObj.1 hEq hIneq) hy₁ hy₂ ha hb hab
  have hobj_m : P.obj (a • y₁ + b • y₂) ≤ P.obj x := by
    calc P.obj (a • y₁ + b • y₂) ≤ a • P.obj y₁ + b • P.obj y₂ := hObj.2 hy₁.1 hy₂.1 ha hb hab
      _ ≤ a • P.obj x + b • P.obj x := by
        gcongr
      _ = P.obj x := Convex.combo_self hab _
  exact P.ineqCon_eq_zero_of_isKKTPoint_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.convexOn_lagrangian_of_affine μ lam hObj hEq hIneq hkkt.2.1) hm hobj_m hj

/-- Midpoint specialization of `ineqCon_eq_zero_of_isKKTPoint_of_obj_le`: if
`y₁, y₂ ∈ Ω ∩ P.feasibleSet` satisfy `P.obj y₁ ≤ P.obj x` and `P.obj y₂ ≤ P.obj x` under convex
`P.obj`, convex-and-concave `P.eqCon`, and concave `P.ineqCon`, then every constraint with
`0 < lam j` vanishes at the midpoint `(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂`. -/
theorem ineqCon_midpoint_eq_zero_of_isKKTPoint_of_obj_le
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x y₁ y₂ : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : ConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hy₁ : y₁ ∈ Ω ∩ P.feasibleSet) (hy₂ : y₂ ∈ Ω ∩ P.feasibleSet)
    (hle₁ : P.obj y₁ ≤ P.obj x) (hle₂ : P.obj y₂ ≤ P.obj x)
    {j : ιIneq} (hj : 0 < lam j) :
    P.ineqCon j ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) = 0 :=
  P.ineqCon_combo_eq_zero_of_isKKTPoint_of_obj_le hx hkkt hObjDiff hEqDiff hIneqDiff hObj hEq
    hIneq hy₁ hy₂ hle₁ hle₂ (by norm_num) (by norm_num) (by norm_num) hj

end OptimalSlice

/-! ### 4. Uniqueness under Strict Convexity -/

section StrictConvexity
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Strict primal objective growth at a KKT point with strictly convex Lagrangian on `Ω`:
for every `y ∈ Ω ∩ P.feasibleSet` with `y ≠ x`, `P.obj x < P.obj y`. -/
theorem lt_of_isKKTPoint_of_strictConvexOn_lagrangian
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hLag : StrictConvexOn ℝ Ω (fun z ↦ P.lagrangian z μ lam))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hne : y ≠ x) :
    P.obj x < P.obj y := by
  have hmin := P.isMinOn_lagrangian_of_isKKTPoint_of_convexOn_lagrangian hx hkkt hObjDiff hEqDiff
    hIneqDiff hLag.convexOn
  let m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmΩ : m ∈ Ω := hLag.1 hx hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hLxm : P.lagrangian x μ lam ≤ P.lagrangian m μ lam := hmin hmΩ
  have hLmid : P.lagrangian m μ lam <
      (1 / 2 : ℝ) • P.lagrangian x μ lam + (1 / 2 : ℝ) • P.lagrangian y μ lam :=
    hLag.2 hx hy.1 hne.symm (by norm_num) (by norm_num) (by norm_num)
  have hLxy : P.lagrangian x μ lam < P.lagrangian y μ lam := by
    simp only [smul_eq_mul] at hLmid
    linarith
  have hLx : P.lagrangian x μ lam = P.obj x := P.lagrangian_eq_obj_of_isKKTPoint hkkt
  have hLy : P.lagrangian y μ lam ≤ P.obj y := P.lagrangian_le_obj_of_isFeasible μ hy.2 hkkt.2.1
  linarith

/-- Strict primal objective growth at a KKT point when `P.obj` is strictly convex on `Ω`,
`μ i * P.eqCon i` is concave on `Ω`, and `P.ineqCon j` is concave on `Ω`. -/
theorem lt_of_isKKTPoint_of_strictConvexOn
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : StrictConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConcaveOn ℝ Ω (fun z ↦ μ i * P.eqCon i z))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hne : y ≠ x) :
    P.obj x < P.obj y :=
  P.lt_of_isKKTPoint_of_strictConvexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.strictConvexOn_lagrangian μ lam hObj hEq hIneq hkkt.2.1) hy hne

/-- Uniqueness of a minimizer relative to a KKT point under strict convexity of `P.obj` on `Ω`,
affine `P.eqCon`, and concave `P.ineqCon`. -/
theorem eq_of_isKKTPoint_of_isMinOn_of_strictConvexOn
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x y : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hx : x ∈ Ω) (hkkt : P.IsKKTPoint x μ lam)
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hObj : StrictConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j))
    (hy : y ∈ Ω ∩ P.feasibleSet) (hmin : IsMinOn P.obj (Ω ∩ P.feasibleSet) y) :
    y = x := by
  by_contra hne
  have hlt := P.lt_of_isKKTPoint_of_strictConvexOn_lagrangian hx hkkt hObjDiff hEqDiff hIneqDiff
    (P.strictConvexOn_lagrangian_of_affine μ lam hObj hEq hIneq hkkt.2.1) hy hne
  have hle : P.obj y ≤ P.obj x := hmin ⟨hx, hkkt.1⟩
  linarith

/-- **Primal uniqueness of convex KKT points under strict convexity**: if `P.obj` is strictly
convex on `Ω`, each `P.eqCon i` is both convex and concave on `Ω`, each `P.ineqCon j` is concave
on `Ω`, and `x₁, x₂ ∈ Ω` both admit differentiable KKT points `(x₁, μ₁, lam₁)` and
`(x₂, μ₂, lam₂)`, then `x₁ = x₂`. -/
theorem eq_of_isKKTPoint_of_strictConvexOn
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x₁ x₂ : E} {μ₁ μ₂ : ιEq → ℝ} {lam₁ lam₂ : ιIneq → ℝ}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    (hkkt₁ : P.IsKKTPoint x₁ μ₁ lam₁) (hkkt₂ : P.IsKKTPoint x₂ μ₂ lam₂)
    (hObjDiff₁ : DifferentiableAt ℝ P.obj x₁)
    (hEqDiff₁ : ∀ i, DifferentiableAt ℝ (P.eqCon i) x₁)
    (hIneqDiff₁ : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x₁)
    (hObjDiff₂ : DifferentiableAt ℝ P.obj x₂)
    (hEqDiff₂ : ∀ i, DifferentiableAt ℝ (P.eqCon i) x₂)
    (hIneqDiff₂ : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x₂)
    (hObj : StrictConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ConvexOn ℝ Ω (P.eqCon i) ∧ ConcaveOn ℝ Ω (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    x₁ = x₂ := by
  have hmin₁ : IsMinOn P.obj (Ω ∩ P.feasibleSet) x₁ :=
    P.isMinOn_of_isKKTPoint_of_affine hx₁ hkkt₁ hObjDiff₁ hEqDiff₁ hIneqDiff₁ hObj.convexOn hEq
      hIneq
  have hmin₂ : IsMinOn P.obj (Ω ∩ P.feasibleSet) x₂ :=
    P.isMinOn_of_isKKTPoint_of_affine hx₂ hkkt₂ hObjDiff₂ hEqDiff₂ hIneqDiff₂ hObj.convexOn hEq
      hIneq
  have hstrict : StrictConvexOn ℝ (Ω ∩ P.feasibleSet) P.obj :=
    hObj.subset Set.inter_subset_left (P.convex_inter_feasibleSet hObj.1 hEq hIneq)
  exact hstrict.eq_of_isMinOn hmin₁ hmin₂ ⟨hx₁, hkkt₁.1⟩ ⟨hx₂, hkkt₂.1⟩

/-- Global (`Ω = Set.univ`) uniqueness of convex KKT points under strict convexity of `P.obj`. -/
theorem eq_of_isKKTPoint_univ_of_strictConvexOn
    (P : NonlinearProgram E ιEq ιIneq)
    {x₁ x₂ : E} {μ₁ μ₂ : ιEq → ℝ} {lam₁ lam₂ : ιIneq → ℝ}
    (hkkt₁ : P.IsKKTPoint x₁ μ₁ lam₁) (hkkt₂ : P.IsKKTPoint x₂ μ₂ lam₂)
    (hObjDiff₁ : DifferentiableAt ℝ P.obj x₁)
    (hEqDiff₁ : ∀ i, DifferentiableAt ℝ (P.eqCon i) x₁)
    (hIneqDiff₁ : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x₁)
    (hObjDiff₂ : DifferentiableAt ℝ P.obj x₂)
    (hEqDiff₂ : ∀ i, DifferentiableAt ℝ (P.eqCon i) x₂)
    (hIneqDiff₂ : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x₂)
    (hObj : StrictConvexOn ℝ Set.univ P.obj)
    (hEq : ∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i))
    (hIneq : ∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) :
    x₁ = x₂ :=
  P.eq_of_isKKTPoint_of_strictConvexOn (mem_univ x₁) (mem_univ x₂) hkkt₁ hkkt₂ hObjDiff₁
    hEqDiff₁ hIneqDiff₁ hObjDiff₂ hEqDiff₂ hIneqDiff₂ hObj hEq hIneq

/-- Uniqueness of KKT points when `P.obj` is strictly convex on `Ω` and each `P.eqCon i` agrees
with an affine map `E →ᵃ[ℝ] ℝ` on `Ω`. -/
theorem eq_of_isKKTPoint_of_strictConvexOn_of_affineMap
    (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E}
    {x₁ x₂ : E} {μ₁ μ₂ : ιEq → ℝ} {lam₁ lam₂ : ιIneq → ℝ}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    (hkkt₁ : P.IsKKTPoint x₁ μ₁ lam₁) (hkkt₂ : P.IsKKTPoint x₂ μ₂ lam₂)
    (hObjDiff₁ : DifferentiableAt ℝ P.obj x₁)
    (hEqDiff₁ : ∀ i, DifferentiableAt ℝ (P.eqCon i) x₁)
    (hIneqDiff₁ : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x₁)
    (hObjDiff₂ : DifferentiableAt ℝ P.obj x₂)
    (hEqDiff₂ : ∀ i, DifferentiableAt ℝ (P.eqCon i) x₂)
    (hIneqDiff₂ : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x₂)
    (hObj : StrictConvexOn ℝ Ω P.obj)
    (hEq : ∀ i, ∃ L : E →ᵃ[ℝ] ℝ, Set.EqOn (P.eqCon i) L Ω)
    (hIneq : ∀ j, ConcaveOn ℝ Ω (P.ineqCon j)) :
    x₁ = x₂ :=
  P.eq_of_isKKTPoint_of_strictConvexOn hx₁ hx₂ hkkt₁ hkkt₂ hObjDiff₁ hEqDiff₁ hIneqDiff₁
    hObjDiff₂ hEqDiff₂ hIneqDiff₂ hObj
    (fun i ↦ let ⟨_, hL⟩ := hEq i; convexOn_and_concaveOn_of_eqOn_affineMap hObj.1 hL) hIneq

end StrictConvexity

end NonlinearProgram

/-! ### 5. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma strictConvexOn_shifted_sq_sum (c₀ c₁ : ℝ) :
    StrictConvexOn ℝ Set.univ (fun y : R2 ↦ (y 0 - c₀) ^ 2 + (y 1 - c₁) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h
    push Not at h
    exact hxy (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  have hcalc : ∀ u v c : ℝ,
      (a * u + b * v - c) ^ 2 + a * b * (u - v) ^ 2 =
        a * (u - c) ^ 2 + b * (v - c) ^ 2 := fun u v c ↦ by
    calc (a * u + b * v - c) ^ 2 + a * b * (u - v) ^ 2
        = (a * u + b * v - (a + b) * c) ^ 2 + a * b * (u - v) ^ 2 := by rw [hab, one_mul]
      _ = (a + b) * (a * (u - c) ^ 2 + b * (v - c) ^ 2) := by ring
      _ = a * (u - c) ^ 2 + b * (v - c) ^ 2 := by rw [hab, one_mul]
  have hid :
      (a * x 0 + b * y 0 - c₀) ^ 2 + (a * x 1 + b * y 1 - c₁) ^ 2 +
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
      a * ((x 0 - c₀) ^ 2 + (x 1 - c₁) ^ 2) +
        b * ((y 0 - c₀) ^ 2 + (y 1 - c₁) ^ 2) := by
    have h0 := hcalc (x 0) (y 0) c₀
    have h1 := hcalc (x 1) (y 1) c₁
    linarith
  have hpos : 0 < a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    have hsq : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 h0)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.2 h1))
    exact mul_pos (mul_pos ha hb) hsq
  change (a * x 0 + b * y 0 - c₀) ^ 2 + (a * x 1 + b * y 1 - c₁) ^ 2 <
    a * ((x 0 - c₀) ^ 2 + (x 1 - c₁) ^ 2) + b * ((y 0 - c₀) ^ 2 + (y 1 - c₁) ^ 2)
  linarith

private lemma concaveOn_sub_sq_sum (r : ℝ) :
    ConcaveOn ℝ Set.univ (fun y : R2 ↦ r - y 0 ^ 2 - y 1 ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcalc : ∀ u v : ℝ,
      a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := fun u v ↦ by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  have hid :
      r - (a * x 0 + b * y 0) ^ 2 - (a * x 1 + b * y 1) ^ 2 -
        (a * (r - x 0 ^ 2 - x 1 ^ 2) + b * (r - y 0 ^ 2 - y 1 ^ 2)) =
      a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    calc r - (a * x 0 + b * y 0) ^ 2 - (a * x 1 + b * y 1) ^ 2 -
          (a * (r - x 0 ^ 2 - x 1 ^ 2) + b * (r - y 0 ^ 2 - y 1 ^ 2))
        = (1 - (a + b)) * r + (a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2) +
          (a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2) := by ring
      _ = a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        rw [hab, sub_self, zero_mul, zero_add, hcalc, hcalc]; ring
  have hnonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change a * (r - x 0 ^ 2 - x 1 ^ 2) + b * (r - y 0 ^ 2 - y 1 ^ 2) ≤
    r - (a * x 0 + b * y 0) ^ 2 - (a * x 1 + b * y 1) ^ 2
  linarith

private lemma hasFDerivAt_shifted_sq_sum (c₀ c₁ : ℝ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y 0 - c₀) ^ 2 + (y 1 - c₁) ^ 2)
      ((2 * (x 0 - c₀)) • proj2 0 + (2 * (x 1 - c₁)) • proj2 1) x := by
  have h0 : HasFDerivAt (fun y : R2 ↦ (y 0 - c₀) ^ 2) ((2 * (x 0 - c₀)) • proj2 0) x := by
    simpa [pow_one, mul_comm] using ((proj2 0).hasFDerivAt.sub_const c₀).pow 2
  have h1 : HasFDerivAt (fun y : R2 ↦ (y 1 - c₁) ^ 2) ((2 * (x 1 - c₁)) • proj2 1) x := by
    simpa [pow_one, mul_comm] using ((proj2 1).hasFDerivAt.sub_const c₁).pow 2
  exact h0.add h1

private lemma hasFDerivAt_sub_sq_sum (r : ℝ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ r - y 0 ^ 2 - y 1 ^ 2)
      ((-2 * x 0) • proj2 0 + (-2 * x 1) • proj2 1) x := by
  have h0 : HasFDerivAt (fun y : R2 ↦ y 0 ^ 2) ((2 * x 0) • proj2 0) x := by
    simpa [pow_one, mul_comm] using (proj2 0).hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun y : R2 ↦ y 1 ^ 2) ((2 * x 1) • proj2 1) x := by
    simpa [pow_one, mul_comm] using (proj2 1).hasFDerivAt.pow 2
  have hsub := ((hasFDerivAt_const r x).sub h0).sub h1
  convert hsub using 1
  ext v
  simp; ring

/-- **Positive nonlinear convex KKT sufficiency witness on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ (y_0 - 3)^2 + (y_1 - 1)^2 \mid y_1 - y_0 = 0,\ 2 - y_0^2 - y_1^2 \ge 0 \}$,
$x = (1, 1)$ is feasible with $0 \in \mathcal{A}(x)$, satisfies LICQ and KKT with
$\mu_0 = 2$ and $\lambda_0 = 1 > 0$, has strictly convex objective, affine equality constraint,
and concave inequality constraint on `Set.univ`, and is the unique global minimizer on
`P.feasibleSet`. -/
theorem exists_strictConvex_concave_kkt_unique_min_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (μ lam : Fin 1 → ℝ),
      StrictConvexOn ℝ Set.univ P.obj ∧
      (∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i)) ∧
      (∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) ∧
      P.IsFeasible x ∧ (0 : Fin 1) ∈ P.activeSet x ∧ P.HasLICQ x ∧
      P.IsKKTPoint x μ lam ∧ 0 < lam 0 ∧ IsMinOn P.obj P.feasibleSet x ∧
      (∀ y ∈ P.feasibleSet, y ≠ x → P.obj x < P.obj y) ∧
      (∀ y ∈ P.feasibleSet, IsMinOn P.obj P.feasibleSet y → y = x) := by
  let P : NonlinearProgram R2 (Fin 1) (Fin 1) :=
    ⟨fun y ↦ (y 0 - 3) ^ 2 + (y 1 - 1) ^ 2,
     fun _ y ↦ y 1 - y 0,
     fun _ y ↦ 2 - y 0 ^ 2 - y 1 ^ 2⟩
  let x : R2 := WithLp.toLp 2 ![1, 1]
  let μ : Fin 1 → ℝ := fun _ ↦ 2
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 1 := rfl
  have hObjStrict : StrictConvexOn ℝ Set.univ P.obj := strictConvexOn_shifted_sq_sum 3 1
  have hEqAff : ∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i) :=
    fun _ ↦ ⟨⟨convex_univ, fun u _ v _ a b _ _ hab ↦ by
        change (a * u 1 + b * v 1) - (a * u 0 + b * v 0) ≤
          a * (u 1 - u 0) + b * (v 1 - v 0)
        linarith⟩,
      ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ by
        change a * (u 1 - u 0) + b * (v 1 - v 0) ≤
          (a * u 1 + b * v 1) - (a * u 0 + b * v 0)
        linarith⟩⟩
  have hIneqConc : ∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j) := fun _ ↦ concaveOn_sub_sq_sum 2
  have hfeas : P.IsFeasible x :=
    ⟨fun _ ↦ by change x 1 - x 0 = 0; rw [hx0, hx1]; norm_num,
     fun _ ↦ by change 0 ≤ 2 - x 0 ^ 2 - x 1 ^ 2; rw [hx0, hx1]; norm_num⟩
  have hact : (0 : Fin 1) ∈ P.activeSet x := by
    change 2 - x 0 ^ 2 - x 1 ^ 2 = 0; rw [hx0, hx1]; norm_num
  have hf_deriv : HasFDerivAt P.obj ((-4 : ℝ) • proj2 0) x := by
    convert hasFDerivAt_shifted_sq_sum 3 1 x using 1
    rw [hx0, hx1]
    ext v
    simp
    ring
  have hh_deriv : ∀ i, HasFDerivAt (P.eqCon i) (proj2 1 - proj2 0) x :=
    fun _ ↦ (proj2 1).hasFDerivAt.sub (proj2 0).hasFDerivAt
  have hg_deriv : ∀ j, HasFDerivAt (P.ineqCon j) ((-2 : ℝ) • proj2 0 + (-2 : ℝ) • proj2 1) x :=
    fun _ ↦ by simpa [P, hx0, hx1] using hasFDerivAt_sub_sq_sum 2 x
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]
    intro μ' lam' _ hsum
    have hsum' : μ' 0 • (proj2 1 - proj2 0) +
        lam' 0 • ((-2 : ℝ) • proj2 0 + (-2 : ℝ) • proj2 1) = 0 := by
      simpa [(hh_deriv 0).fderiv, (hg_deriv 0).fderiv] using hsum
    have he0 : -μ' 0 - 2 * lam' 0 = 0 := by
      have h := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hsum'
      simp [e0] at h
      linarith
    have he1 : μ' 0 - 2 * lam' 0 = 0 := by
      have h := congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hsum'
      simp [e1] at h
      linarith
    have hμ0 : μ' 0 = 0 := by linarith
    have hlam0 : lam' 0 = 0 := by linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hkkt : P.IsKKTPoint x μ lam := by
    refine P.isKKTPoint_of_hasFDerivAt hfeas (fun _ ↦ zero_le_one)
      (fun _ ↦ by change lam 0 * (2 - x 0 ^ 2 - x 1 ^ 2) = 0; rw [hx0, hx1]; norm_num)
      hf_deriv hh_deriv hg_deriv ?_
    ext v
    simp [μ, lam]
    ring
  have hObjDiff : DifferentiableAt ℝ P.obj x := hf_deriv.differentiableAt
  have hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x := fun i ↦ (hh_deriv i).differentiableAt
  have hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x := fun j ↦ (hg_deriv j).differentiableAt
  have hmin : IsMinOn P.obj P.feasibleSet x :=
    P.isMinOn_feasibleSet_of_isKKTPoint_of_affine hkkt hObjDiff hEqDiff hIneqDiff
      hObjStrict.convexOn hEqAff hIneqConc
  have hlt : ∀ y ∈ P.feasibleSet, y ≠ x → P.obj x < P.obj y := fun y hy hne ↦ by
    simpa only [Set.univ_inter] using
      P.lt_of_isKKTPoint_of_strictConvexOn_lagrangian (mem_univ x) hkkt hObjDiff hEqDiff
        hIneqDiff (P.strictConvexOn_lagrangian_of_affine μ lam hObjStrict hEqAff hIneqConc
          hkkt.2.1) ⟨mem_univ y, hy⟩ hne
  have huniq : ∀ y ∈ P.feasibleSet, IsMinOn P.obj P.feasibleSet y → y = x := fun y hy hminy ↦ by
    simpa only [Set.univ_inter] using
      P.eq_of_isKKTPoint_of_isMinOn_of_strictConvexOn (mem_univ x) hkkt hObjDiff hEqDiff
        hIneqDiff hObjStrict hEqAff hIneqConc ⟨mem_univ y, hy⟩
        (by simpa only [Set.univ_inter] using hminy)
  exact ⟨P, x, μ, lam, hObjStrict, hEqAff, hIneqConc, hfeas, hact, hlicq, hkkt, zero_lt_one,
    hmin, hlt, huniq⟩

/-- **Non-convex objective sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ -y_0^2 + y_1 \mid y_1 \ge 0 \}$, $x = (0, 0)$ is feasible, satisfies LICQ and KKT
with $\lambda_0 = 1 > 0$, and has concave constraint $g_0$, yet $f$ fails convexity and $x$ is
neither a local nor a global minimizer on `P.feasibleSet`. -/
theorem exists_kkt_licq_not_isMinOn_nonconvex_obj_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      (∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) ∧
      P.IsFeasible x ∧ P.HasLICQ x ∧ P.IsKKTPoint x Fin.elim0 lam ∧ 0 < lam 0 ∧
      ¬ IsLocalMinOn P.obj P.feasibleSet x ∧ ¬ IsMinOn P.obj P.feasibleSet x := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 1) :=
    ⟨fun y ↦ -(y 0) ^ 2 + y 1, Fin.elim0, fun _ y ↦ y 1⟩
  let x : R2 := 0
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hIneqConc : ∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j) := fun _ ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by change a * u 1 + b * v 1 ≤ a * u 1 + b * v 1; rfl⟩
  have hfeas : P.IsFeasible x := ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [P, x]⟩
  have hf_deriv : HasFDerivAt P.obj (proj2 1) x := by
    have hsq : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) ((2 * x 0) • proj2 0) x := by
      simpa [pow_one, mul_comm] using (proj2 0).hasFDerivAt.pow 2
    have hsq0 : HasFDerivAt (fun y : R2 ↦ -(y 0) ^ 2) (0 : StrongDual ℝ R2) x := by
      have hx0 : x 0 = 0 := rfl
      simpa [hx0] using hsq.fun_neg
    simpa [P] using hsq0.fun_add (proj2 1).hasFDerivAt
  have hg_deriv : ∀ j, HasFDerivAt (P.ineqCon j) (proj2 1) x := fun _ ↦ (proj2 1).hasFDerivAt
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]
    intro _ lam' _ hsum
    have hlam' : lam' 0 • proj2 1 = 0 := by simpa [(hg_deriv 0).fderiv] using hsum
    have hlam0 : lam' 0 = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hlam'
    exact ⟨funext fun i ↦ Fin.elim0 i, funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hkkt : P.IsKKTPoint x Fin.elim0 lam :=
    P.isKKTPoint_of_hasFDerivAt (h' := Fin.elim0) hfeas (fun _ ↦ zero_le_one)
      (fun _ ↦ by simp [P, x]) hf_deriv (fun i ↦ Fin.elim0 i) hg_deriv (by simp [lam])
  have hnotLocal : ¬ IsLocalMinOn P.obj P.feasibleSet x := by
    intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨r, hr, hball⟩ := hmin
    let y : R2 := WithLp.toLp 2 ![r / 2, 0]
    have hnorm : ‖y‖ = r / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [y, Fin.sum_univ_two, Real.sqrt_sq (half_pos hr).le]
    have hle := hball (by rw [dist_zero_right, hnorm]; exact half_lt_self hr)
      ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [P, y]⟩
    have hobjx : P.obj x = 0 := by simp [P, x]
    have hobjy : P.obj y = -(r / 2) ^ 2 := by
      change -(y 0) ^ 2 + y 1 = -(r / 2) ^ 2; simp [y]
    rw [hobjx, hobjy] at hle
    linarith [sq_pos_of_pos (half_pos hr)]
  exact ⟨P, x, lam, hIneqConc, hfeas, hlicq, hkkt, zero_lt_one, hnotLocal,
    fun hmin ↦ hnotLocal hmin.isLocalMinOn⟩

/-- **Non-concave inequality sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ (y_0 + 1)^2 + y_1^2 \mid y_0^2 + y_1^2 - 1 \ge 0 \}$, $P.\mathrm{obj}$ is strictly
convex on `Set.univ`, $x = (1, 0)$ is feasible, satisfies LICQ and KKT with $\lambda_0 = 2 > 0$,
yet $g_0$ fails concavity and $x$ is neither a local nor a global minimizer on `P.feasibleSet`. -/
theorem exists_kkt_licq_not_isMinOn_nonconcave_ineq_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      StrictConvexOn ℝ Set.univ P.obj ∧
      P.IsFeasible x ∧ P.HasLICQ x ∧ P.IsKKTPoint x Fin.elim0 lam ∧ 0 < lam 0 ∧
      ¬ IsLocalMinOn P.obj P.feasibleSet x ∧ ¬ IsMinOn P.obj P.feasibleSet x := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 1) :=
    ⟨fun y ↦ (y 0 + 1) ^ 2 + (y 1) ^ 2, Fin.elim0, fun _ y ↦ y 0 ^ 2 + y 1 ^ 2 - 1⟩
  let x : R2 := e0
  let lam : Fin 1 → ℝ := fun _ ↦ 2
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hObjStrict : StrictConvexOn ℝ Set.univ P.obj := by
    simpa [P, sub_neg_eq_add, sub_zero] using strictConvexOn_shifted_sq_sum (-1) 0
  have hfeas : P.IsFeasible x :=
    ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by change 0 ≤ x 0 ^ 2 + x 1 ^ 2 - 1; rw [hx0, hx1]; norm_num⟩
  have hf_deriv : HasFDerivAt P.obj ((4 : ℝ) • proj2 0) x := by
    have h := hasFDerivAt_shifted_sq_sum (-1) 0 x
    simpa [P, sub_neg_eq_add, sub_zero, hx0, hx1, show (2 : ℝ) * (1 + 1) = 4 by norm_num] using h
  have hg_deriv : ∀ j, HasFDerivAt (P.ineqCon j) ((2 : ℝ) • proj2 0) x := fun _ ↦ by
    have h0 : HasFDerivAt (fun y : R2 ↦ y 0 ^ 2) ((2 * x 0) • proj2 0) x := by
      simpa [pow_one, mul_comm] using (proj2 0).hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun y : R2 ↦ y 1 ^ 2) ((2 * x 1) • proj2 1) x := by
      simpa [pow_one, mul_comm] using (proj2 1).hasFDerivAt.pow 2
    simpa [P, hx0, hx1] using (h0.add h1).sub_const 1
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]
    intro _ lam' _ hsum
    have hlam' : lam' 0 • ((2 : ℝ) • proj2 0) = 0 := by simpa [(hg_deriv 0).fderiv] using hsum
    have hlam0 : lam' 0 = 0 := by
      have h : lam' 0 * 2 = 0 := by
        simpa [e0] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hlam'
      linarith
    exact ⟨funext fun i ↦ Fin.elim0 i, funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hkkt : P.IsKKTPoint x Fin.elim0 lam := by
    refine P.isKKTPoint_of_hasFDerivAt (h' := Fin.elim0) hfeas (fun _ ↦ by norm_num [lam])
      (fun _ ↦ by change lam 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) = 0; rw [hx0, hx1]; norm_num)
      hf_deriv (fun i ↦ Fin.elim0 i) hg_deriv ?_
    ext v
    simp [lam]
    ring
  have hnotLocal : ¬ IsLocalMinOn P.obj P.feasibleSet x := by
    intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨r, hr, hball⟩ := hmin
    let t : ℝ := min (r / 4) 1
    have ht_pos : 0 < t := lt_min (by positivity) one_pos
    have hden : 0 < 1 + t ^ 2 := by positivity
    let y : R2 := WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]
    have hy0 : y 0 = (1 - t ^ 2) / (1 + t ^ 2) := rfl
    have hy1 : y 1 = 2 * t / (1 + t ^ 2) := rfl
    have hy_feas : y ∈ P.feasibleSet := ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by
      change 0 ≤ y 0 ^ 2 + y 1 ^ 2 - 1
      rw [hy0, hy1]
      have hcirc : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 - 1 = 0 := by
        field_simp [hden.ne']
        ring
      rw [hcirc]⟩
    have hdist_sq : dist y x ^ 2 = 4 * t ^ 2 / (1 + t ^ 2) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq_nonneg : 0 ≤ (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by positivity
      rw [Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt hsq_nonneg, hy0, hy1, hx0, hx1]
      field_simp [hden.ne']
      ring
    have hdist_lt : dist y x < r := by
      have hle_t : 4 * t ^ 2 / (1 + t ^ 2) ≤ 4 * t ^ 2 :=
        div_le_self (by positivity) (by linarith [sq_nonneg t])
      have hlt_r2 : 4 * t ^ 2 < r ^ 2 := by
        have ht_le : t ≤ r / 4 := min_le_left _ _
        nlinarith [sq_nonneg t, hr]
      have hsq_lt : dist y x ^ 2 < r ^ 2 := by linarith
      nlinarith [dist_nonneg (x := y) (y := x), hr]
    have hle := hball hdist_lt hy_feas
    have hobj_x : P.obj x = 4 := by change (x 0 + 1) ^ 2 + (x 1) ^ 2 = 4; rw [hx0, hx1]; norm_num
    have hobj_y : P.obj y = 4 / (1 + t ^ 2) := by
      change (y 0 + 1) ^ 2 + (y 1) ^ 2 = 4 / (1 + t ^ 2)
      rw [hy0, hy1]
      field_simp [hden.ne']
      ring
    rw [hobj_x, hobj_y] at hle
    have hlt4 : 4 / (1 + t ^ 2) < 4 := by
      rw [div_lt_iff₀ hden]
      nlinarith [sq_pos_of_pos ht_pos]
    linarith
  exact ⟨P, x, lam, hObjStrict, hfeas, hlicq, hkkt, by norm_num [lam], hnotLocal,
    fun hmin ↦ hnotLocal hmin.isLocalMinOn⟩

end Witnesses

end Optimization
