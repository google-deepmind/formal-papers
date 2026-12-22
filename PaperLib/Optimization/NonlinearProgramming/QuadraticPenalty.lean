/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exterior Quadratic Penalty Functions and Asymptotic Convergence

Exterior quadratic penalty methods for constrained nonlinear optimization problems
$\min_{x \in X} \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$ on general topological and real normed
spaces, following the classical theory of Courant, Zangwill, Bazaraa–Sherali–Shetty, Nocedal–Wright,
and Luenberger–Ye. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Subset-constrained feasibility**: `PaperLib.Optimization.feasibleSetOn`, monotonicity, and
   closedness / compactness under constraint continuity on `X`.
2. **Quadratic constraint-violation measure & $C^1$ smoothness**:
   `PaperLib.Optimization.quadViolation`, nonnegativity, exact feasibility characterization
   (`quadViolation_eq_zero_iff`), continuity, scalar derivative
   `PaperLib.Optimization.hasDerivAt_max_zero_sq`, and Fréchet derivative / gradient rules
   (`hasFDerivAt_quadViolation`, `fderiv_quadViolation`, `hasGradientAt_quadViolation`).
3. **Penalized objective & value functions**: `PaperLib.Optimization.quadPenaltyObj`, `optValOn`,
   `optVal`, `quadPenaltyValOn`, and `quadPenaltyVal`, guarded via `sInf` on image sets.
4. **Monotonicity & auxiliary inequalities**: feasible upper bounds on penalized minimizers and
   values, monotonicity of `μ ↦ quadPenaltyValOn P X μ`, and the three minimizer monotonicity
   inequalities for `quadPenaltyObj`, `quadViolation`, and `P.obj`.
5. **Exact asymptotic convergence on compact domains**: Weierstrass attainment of `optValOn` and
   `quadPenaltyValOn`, feasibility and global optimality of cluster points of penalty minimizers on
   closed sets, value convergence `Tendsto (quadPenaltyValOn P X) atTop (𝓝 (optValOn P X))`, and
   sequence convergence of penalized values, primal objectives, and penalty terms.
6. **Coercive compact-sublevel convergence**: reduction from an arbitrary or unbounded domain `X`
   to a compact sublevel witness `K ⊆ X`, yielding global minimizer attainment in `K` for `μ ≥ μ₀`
   and exact value convergence `Tendsto (quadPenaltyValOn P X) atTop (𝓝 (optValOn P X))`.
7. **Concrete witnesses & sharpness**: closed-form evaluation `μ / (1 + μ) → 1` on `ℝ` and a smooth
   non-compact program on `ℝ` where every penalty subproblem attains a global minimum yet a strict
   asymptotic penalty gap `quadPenaltyVal P μ ≤ -1 < 0 = optVal P` persists.

## Main definitions

* `PaperLib.Optimization.feasibleSetOn`: subset-constrained feasible set `P.feasibleSet ∩ X`.
* `PaperLib.Optimization.quadViolation`: $C^1$ quadratic constraint-violation functional
  `(∑ i, (P.eqCon i x) ^ 2) + ∑ j, (max (-P.ineqCon j x) 0) ^ 2`.
* `PaperLib.Optimization.quadPenaltyObj`: exterior quadratic penalized objective
  `P.obj x + μ * quadViolation P x`.
* `PaperLib.Optimization.optValOn`, `PaperLib.Optimization.optVal`:
  subset-constrained and global constrained optimal values via `sInf`.
* `PaperLib.Optimization.quadPenaltyValOn`, `PaperLib.Optimization.quadPenaltyVal`:
  subset-constrained and global quadratic penalized optimal values via `sInf`.

## Main results

* `PaperLib.Optimization.isClosed_feasibleSetOn`,
  `PaperLib.Optimization.isCompact_feasibleSetOn`: closedness and compactness of
  `feasibleSetOn P X` under constraint continuity.
* `PaperLib.Optimization.quadViolation_nonneg`,
  `PaperLib.Optimization.quadViolation_eq_zero_iff`,
  `PaperLib.Optimization.quadViolation_eq_zero_of_isFeasible`,
  `PaperLib.Optimization.hasDerivAt_max_zero_sq`,
  `PaperLib.Optimization.hasFDerivAt_quadViolation`,
  `PaperLib.Optimization.fderiv_quadViolation`,
  `PaperLib.Optimization.hasGradientAt_quadViolation`,
  `PaperLib.Optimization.hasFDerivAt_quadPenaltyObj`,
  `PaperLib.Optimization.fderiv_quadPenaltyObj`: nonnegativity, exact feasibility characterization,
  and first-order Fréchet/Riesz calculus for `quadViolation` and `quadPenaltyObj`.
* `PaperLib.Optimization.quadPenaltyValOn_le_optValOn`,
  `PaperLib.Optimization.quadPenaltyValOn_mono`,
  `PaperLib.Optimization.quadPenaltyObj_mono_of_isMinOn`,
  `PaperLib.Optimization.quadViolation_anti_of_isMinOn`,
  `PaperLib.Optimization.obj_mono_of_isMinOn`: fundamental value-function and minimizer
  monotonicity inequalities.
* `PaperLib.Optimization.isMinOn_feasibleSetOn_of_mapClusterPt`,
  `PaperLib.Optimization.tendsto_quadPenaltyValOn_of_isCompact`,
  `PaperLib.Optimization.tendsto_quadPenalty_seq_of_isCompact`,
  `PaperLib.Optimization.tendsto_quadViolation_of_isCompact`: cluster-point optimality on closed
  domains and exact value/sequence convergence on compact domains.
* `PaperLib.Optimization.tendsto_quadPenaltyValOn_of_isCompact_sublevel`: exact attainment and
  asymptotic convergence on general domains with a coercive compact sublevel set.
* `PaperLib.Optimization.exists_quadPenalty_convergence_real`,
  `PaperLib.Optimization.exists_noncompact_quadPenaltyVal_lt_optVal_real`: closed-form quadratic
  witness and non-compact sharpness counterexample with a strict asymptotic penalty gap.

## References

* R. Courant, *Variational methods for the solution of problems of equilibrium and vibrations*,
  Bull. Amer. Math. Soc. **49** (1943), 1–23, `doi:10.1090/S0002-9904-1943-07818-4`.
* W. I. Zangwill, *Non-linear programming via penalty functions*, Management Sci. **13** (1967),
  no. 5, 344–358, `doi:10.1287/mnsc.13.5.344`.
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming: Theory and Algorithms*,
  3rd ed., John Wiley & Sons, 2006, Chapter 9, `doi:10.1002/0471787779`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Chapter 17,
  `doi:10.1007/978-0-387-40065-5`.
* D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  `doi:10.1007/978-0-387-74503-9`.
* Hong Sheng Tan, *Optimal Cosine Polynomials for Riemann Zeta Zero-Free Region*,
  arXiv:2411.01385 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization
open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

/-! ### 1. Scalar Calculus for the Squared Positive Part -/

/-- The squared positive-part function `s ↦ (max s 0) ^ 2` is everywhere differentiable on `ℝ`
with continuous derivative `t ↦ 2 * max t 0`. -/
theorem hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [max_eq_right (le_of_lt hs)]
    simpa [max_eq_right (le_of_lt ht)] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto]
    have hnorm : ∀ x : ℝ,
        ‖x - 0‖⁻¹ * ‖(max x 0) ^ 2 - (max (0 : ℝ) 0) ^ 2 - (x - 0) • (2 * max (0 : ℝ) 0)‖ =
          max x 0 := fun x ↦ by
      simp only [sub_zero, max_self, sq (0 : ℝ), mul_zero, smul_eq_mul]
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [max_eq_right (le_of_lt hx)]
      · norm_num
      · rw [max_eq_left (le_of_lt hx), Real.norm_of_nonneg (le_of_lt hx),
          Real.norm_of_nonneg (sq_nonneg x), sq, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
    simp_rw [hnorm]
    exact ((continuous_id (X := ℝ)).max continuous_const).tendsto' 0 0 (max_self 0)
  · have heq : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [max_eq_left (le_of_lt hs)]
    simpa [max_eq_left (le_of_lt ht)] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq heq

/-! ### 2. Subset-Constrained Feasibility -/

section FeasibleSetOn
variable {E ιEq ιIneq : Type*}

/-- Subset-constrained feasible set `P.feasibleSet ∩ X` of `P` on an ambient domain `X ⊆ E`. -/
@[expose] def feasibleSetOn (P : NonlinearProgram E ιEq ιIneq) (X : Set E) : Set E :=
  P.feasibleSet ∩ X

/-- Definitional unfolding of `PaperLib.Optimization.feasibleSetOn`. -/
theorem feasibleSetOn_def (P : NonlinearProgram E ιEq ιIneq) (X : Set E) :
    feasibleSetOn P X = P.feasibleSet ∩ X := rfl

/-- Membership characterization for `PaperLib.Optimization.feasibleSetOn`. -/
@[grind =] theorem mem_feasibleSetOn_iff (P : NonlinearProgram E ιEq ιIneq) {X : Set E}
    {x : E} : x ∈ feasibleSetOn P X ↔ P.IsFeasible x ∧ x ∈ X := Iff.rfl

/-- Restricting feasibility to `Set.univ` recovers `P.feasibleSet`. -/
@[simp] theorem feasibleSetOn_univ (P : NonlinearProgram E ιEq ιIneq) :
    feasibleSetOn P Set.univ = P.feasibleSet := Set.inter_univ _

/-- Monotonicity of `PaperLib.Optimization.feasibleSetOn` in the ambient domain `X`. -/
@[gcongr] theorem feasibleSetOn_mono (P : NonlinearProgram E ιEq ιIneq) {X Y : Set E}
    (hXY : X ⊆ Y) : feasibleSetOn P X ⊆ feasibleSetOn P Y :=
  Set.inter_subset_inter_right _ hXY

/-- On a closed domain `X`, continuity of all equality and inequality constraints on `X` implies
that `feasibleSetOn P X` is closed. -/
theorem isClosed_feasibleSetOn [TopologicalSpace E] (P : NonlinearProgram E ιEq ιIneq) {X : Set E}
    (hX : IsClosed X) (hEq : ∀ i, ContinuousOn (P.eqCon i) X)
    (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X) :
    IsClosed (feasibleSetOn P X) := by
  have h1 : IsClosed (⋂ i, X ∩ P.eqCon i ⁻¹' {(0 : ℝ)}) :=
    isClosed_iInter fun i ↦ (hEq i).preimage_isClosed_of_isClosed hX isClosed_singleton
  have h2 : IsClosed (⋂ j, X ∩ P.ineqCon j ⁻¹' Set.Ici (0 : ℝ)) :=
    isClosed_iInter fun j ↦ (hIneq j).preimage_isClosed_of_isClosed hX isClosed_Ici
  have heq : feasibleSetOn P X =
      X ∩ (⋂ i, X ∩ P.eqCon i ⁻¹' {(0 : ℝ)}) ∩ (⋂ j, X ∩ P.ineqCon j ⁻¹' Set.Ici (0 : ℝ)) := by
    ext x
    simp only [mem_feasibleSetOn_iff, NonlinearProgram.isFeasible_iff, mem_inter_iff, mem_iInter,
      mem_preimage, mem_singleton_iff, mem_Ici]
    exact ⟨fun ⟨⟨heq, hineq⟩, hxX⟩ ↦ ⟨⟨hxX, fun i ↦ ⟨hxX, heq i⟩⟩, fun j ↦ ⟨hxX, hineq j⟩⟩,
      fun ⟨⟨hxX, heq⟩, hineq⟩ ↦ ⟨⟨fun i ↦ (heq i).2, fun j ↦ (hineq j).2⟩, hxX⟩⟩
  rw [heq]
  exact (hX.inter h1).inter h2

/-- On a compact domain `X`, continuity of all equality and inequality constraints on `X` implies
that `feasibleSetOn P X` is compact (without requiring Hausdorff separation on `E`). -/
theorem isCompact_feasibleSetOn [TopologicalSpace E] (P : NonlinearProgram E ιEq ιIneq) {X : Set E}
    (hX : IsCompact X) (hEq : ∀ i, ContinuousOn (P.eqCon i) X)
    (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X) :
    IsCompact (feasibleSetOn P X) := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  let S : Set X := (⋂ i, (fun z : X ↦ P.eqCon i z.val) ⁻¹' {(0 : ℝ)}) ∩
    (⋂ j, (fun z : X ↦ P.ineqCon j z.val) ⁻¹' Set.Ici (0 : ℝ))
  have hS_closed : IsClosed S :=
    (isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.1
      (hEq i))).inter
      (isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.1
        (hIneq j)))
  have himg : Subtype.val '' S = feasibleSetOn P X := by
    ext x
    simp only [S, mem_image, Subtype.exists, mem_inter_iff, mem_iInter, mem_preimage,
      mem_singleton_iff, mem_Ici, exists_and_right, exists_eq_right, mem_feasibleSetOn_iff,
      NonlinearProgram.isFeasible_iff]
    exact ⟨fun ⟨⟨hxX, heq⟩, hineq⟩ ↦ ⟨⟨heq, hineq⟩, hxX⟩,
      fun ⟨⟨heq, hineq⟩, hxX⟩ ↦ ⟨⟨hxX, heq⟩, hineq⟩⟩
  rw [← himg]
  exact hS_closed.isCompact.image continuous_subtypeVal

end FeasibleSetOn

/-! ### 3. Quadratic Constraint-Violation Measure and Calculus -/

section QuadViolation
variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Exterior quadratic constraint-violation functional
`(∑ i, (P.eqCon i x) ^ 2) + (∑ j, (max (-P.ineqCon j x) 0) ^ 2)`. -/
@[expose] def quadViolation (P : NonlinearProgram E ιEq ιIneq) (x : E) : ℝ :=
  (∑ i : ιEq, (P.eqCon i x) ^ 2) + ∑ j : ιIneq, (max (-P.ineqCon j x) 0) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.quadViolation`. -/
theorem quadViolation_def (P : NonlinearProgram E ιEq ιIneq) :
    quadViolation P =
      fun x ↦ (∑ i : ιEq, (P.eqCon i x) ^ 2) + ∑ j : ιIneq, (max (-P.ineqCon j x) 0) ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.quadViolation`. -/
@[grind =] theorem quadViolation_apply (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    quadViolation P x =
      (∑ i : ιEq, (P.eqCon i x) ^ 2) + ∑ j : ιIneq, (max (-P.ineqCon j x) 0) ^ 2 := rfl

/-- The quadratic constraint-violation measure is everywhere nonnegative. -/
theorem quadViolation_nonneg (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    0 ≤ quadViolation P x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `quadViolation P x = 0` if and only if `x` is feasible for `P`. -/
@[grind =] theorem quadViolation_eq_zero_iff (P : NonlinearProgram E ιEq ιIneq) {x : E} :
    quadViolation P x = 0 ↔ P.IsFeasible x := by
  rw [quadViolation_apply, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), NonlinearProgram.isFeasible_iff]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, max_eq_right_iff, neg_nonpos]

/-- At any feasible point `x`, `quadViolation P x = 0`. -/
theorem quadViolation_eq_zero_of_isFeasible {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hx : P.IsFeasible x) : quadViolation P x = 0 :=
  (quadViolation_eq_zero_iff P).2 hx

/-- Continuity of `PaperLib.Optimization.quadViolation` on a set `X`. -/
theorem continuousOn_quadViolation [TopologicalSpace E] (P : NonlinearProgram E ιEq ιIneq)
    {X : Set E} (hEq : ∀ i, ContinuousOn (P.eqCon i) X)
    (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X) :
    ContinuousOn (quadViolation P) X := by
  rw [quadViolation_def]
  fun_prop

/-- Global continuity of `PaperLib.Optimization.quadViolation`. -/
theorem continuous_quadViolation [TopologicalSpace E] (P : NonlinearProgram E ιEq ιIneq)
    (hEq : ∀ i, Continuous (P.eqCon i)) (hIneq : ∀ j, Continuous (P.ineqCon j)) :
    Continuous (quadViolation P) := by
  rw [quadViolation_def]
  fun_prop

end QuadViolation

section QuadViolationCalculus
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Fréchet derivative of `PaperLib.Optimization.quadViolation` at `x`. -/
theorem hasFDerivAt_quadViolation (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x) :
    HasFDerivAt (quadViolation P)
      ((2 : ℝ) • (∑ i, P.eqCon i x • h' i) -
        (2 : ℝ) • ∑ j, max (-P.ineqCon j x) 0 • g' j) x := by
  have h1 : HasFDerivAt (fun y ↦ ∑ i : ιEq, (P.eqCon i y) ^ 2)
      ((2 : ℝ) • ∑ i, P.eqCon i x • h' i) x := by
    rw [Finset.smul_sum]
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hasDerivAt_pow 2 (P.eqCon i x)).hasFDerivAt.comp x (hEq i)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h2 : HasFDerivAt (fun y ↦ ∑ j : ιIneq, (max (-P.ineqCon j y) 0) ^ 2)
      (-((2 : ℝ) • ∑ j, max (-P.ineqCon j x) 0 • g' j)) x := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    refine ((hasDerivAt_max_zero_sq (-P.ineqCon j x)).hasFDerivAt.comp x
      (hIneq j).neg).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
    ring
  simpa [quadViolation_def, sub_eq_add_neg] using h1.fun_add h2

/-- Formula for `fderiv ℝ (quadViolation P) x`. -/
theorem fderiv_quadViolation (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    fderiv ℝ (quadViolation P) x =
      (2 : ℝ) • (∑ i, P.eqCon i x • fderiv ℝ (P.eqCon i) x) -
        (2 : ℝ) • ∑ j, max (-P.ineqCon j x) 0 • fderiv ℝ (P.ineqCon j) x :=
  (hasFDerivAt_quadViolation P (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt)).fderiv

end QuadViolationCalculus

section QuadViolationGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Riesz gradient rule (`HasGradientAt`) for `PaperLib.Optimization.quadViolation` on a complete
real inner product space. -/
theorem hasGradientAt_quadViolation (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {h' : ιEq → E} {g' : ιIneq → E} (hEq : ∀ i, HasGradientAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasGradientAt (P.ineqCon j) (g' j) x) :
    HasGradientAt (quadViolation P)
      ((2 : ℝ) • (∑ i, P.eqCon i x • h' i) -
        (2 : ℝ) • ∑ j, max (-P.ineqCon j x) 0 • g' j) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_smul, map_smul, map_sum, map_sum]
  simpa only [map_smul] using hasFDerivAt_quadViolation P
    (fun i ↦ hasGradientAt_iff_hasFDerivAt.1 (hEq i))
    (fun j ↦ hasGradientAt_iff_hasFDerivAt.1 (hIneq j))

end QuadViolationGradient

/-! ### 4. Quadratic Penalized Objective and Value Functions -/

section OptVal
variable {E ιEq ιIneq : Type*}

/-- Subset-constrained optimal value `sInf (P.obj '' feasibleSetOn P X)`. -/
@[expose] noncomputable def optValOn (P : NonlinearProgram E ιEq ιIneq) (X : Set E) : ℝ :=
  sInf (P.obj '' feasibleSetOn P X)

/-- Definitional unfolding of `PaperLib.Optimization.optValOn`. -/
theorem optValOn_def (P : NonlinearProgram E ιEq ιIneq) (X : Set E) :
    optValOn P X = sInf (P.obj '' feasibleSetOn P X) := rfl

/-- Global constrained optimal value `optValOn P Set.univ`. -/
@[expose] noncomputable def optVal (P : NonlinearProgram E ιEq ιIneq) : ℝ :=
  optValOn P Set.univ

/-- Definitional unfolding of `PaperLib.Optimization.optVal`. -/
theorem optVal_def (P : NonlinearProgram E ιEq ιIneq) :
    optVal P = optValOn P Set.univ := rfl

/-- Characterization of `PaperLib.Optimization.optVal` as `sInf (P.obj '' P.feasibleSet)`. -/
theorem optVal_eq_sInf (P : NonlinearProgram E ιEq ιIneq) :
    optVal P = sInf (P.obj '' P.feasibleSet) := by
  rw [optVal_def, optValOn_def, feasibleSetOn_univ]

/-- If `xStar ∈ feasibleSetOn P X` minimizes `P.obj` on `feasibleSetOn P X`, then
`optValOn P X = P.obj xStar`. -/
theorem isMinOn_optValOn_eq (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {xStar : E}
    (hx : xStar ∈ feasibleSetOn P X) (hmin : IsMinOn P.obj (feasibleSetOn P X) xStar) :
    optValOn P X = P.obj xStar :=
  IsLeast.csInf_eq ⟨⟨xStar, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

end OptVal

section QuadPenaltyObj
variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Exterior quadratic penalized objective `P.obj x + μ * quadViolation P x`. -/
@[expose] def quadPenaltyObj (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ) (x : E) : ℝ :=
  P.obj x + μ * quadViolation P x

/-- Definitional unfolding of `PaperLib.Optimization.quadPenaltyObj`. -/
theorem quadPenaltyObj_def (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ) :
    quadPenaltyObj P μ = fun x ↦ P.obj x + μ * quadViolation P x := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.quadPenaltyObj`. -/
@[grind =] theorem quadPenaltyObj_apply (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ) (x : E) :
    quadPenaltyObj P μ x = P.obj x + μ * quadViolation P x := rfl

/-- At any feasible point `x`, the penalized objective equals `P.obj x` for every `μ : ℝ`. -/
theorem quadPenaltyObj_eq_obj_of_isFeasible {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hx : P.IsFeasible x) (μ : ℝ) : quadPenaltyObj P μ x = P.obj x := by
  rw [quadPenaltyObj_apply, quadViolation_eq_zero_of_isFeasible hx, mul_zero, add_zero]

/-- Pointwise monotonicity of `PaperLib.Optimization.quadPenaltyObj` in the penalty parameter
`μ`. -/
@[gcongr] theorem quadPenaltyObj_mono_mu (P : NonlinearProgram E ιEq ιIneq) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (x : E) : quadPenaltyObj P μ₁ x ≤ quadPenaltyObj P μ₂ x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hμ (quadViolation_nonneg P x))

/-- Continuity of `PaperLib.Optimization.quadPenaltyObj` on a set `X`. -/
theorem continuousOn_quadPenaltyObj [TopologicalSpace E] (P : NonlinearProgram E ιEq ιIneq)
    (μ : ℝ) {X : Set E} (hObj : ContinuousOn P.obj X) (hEq : ∀ i, ContinuousOn (P.eqCon i) X)
    (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X) :
    ContinuousOn (quadPenaltyObj P μ) X :=
  hObj.add (continuousOn_const.mul (continuousOn_quadViolation P hEq hIneq))

/-- Global continuity of `PaperLib.Optimization.quadPenaltyObj`. -/
theorem continuous_quadPenaltyObj [TopologicalSpace E] (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ)
    (hObj : Continuous P.obj) (hEq : ∀ i, Continuous (P.eqCon i))
    (hIneq : ∀ j, Continuous (P.ineqCon j)) :
    Continuous (quadPenaltyObj P μ) :=
  hObj.add (continuous_const.mul (continuous_quadViolation P hEq hIneq))

/-- Subset-constrained quadratic penalty value `sInf (quadPenaltyObj P μ '' X)`. -/
@[expose] noncomputable def quadPenaltyValOn (P : NonlinearProgram E ιEq ιIneq) (X : Set E)
    (μ : ℝ) : ℝ :=
  sInf (quadPenaltyObj P μ '' X)

/-- Definitional unfolding of `PaperLib.Optimization.quadPenaltyValOn`. -/
theorem quadPenaltyValOn_def (P : NonlinearProgram E ιEq ιIneq) (X : Set E) (μ : ℝ) :
    quadPenaltyValOn P X μ = sInf (quadPenaltyObj P μ '' X) := rfl

/-- Global quadratic penalty value `quadPenaltyValOn P Set.univ μ`. -/
@[expose] noncomputable def quadPenaltyVal (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ) : ℝ :=
  quadPenaltyValOn P Set.univ μ

/-- Definitional unfolding of `PaperLib.Optimization.quadPenaltyVal`. -/
theorem quadPenaltyVal_def (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ) :
    quadPenaltyVal P μ = quadPenaltyValOn P Set.univ μ := rfl

/-- If `xMu ∈ X` minimizes `quadPenaltyObj P μ` on `X`, then
`quadPenaltyValOn P X μ = quadPenaltyObj P μ xMu`. -/
theorem isMinOn_quadPenaltyValOn_eq (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {μ : ℝ}
    {xMu : E} (hx : xMu ∈ X) (hmin : IsMinOn (quadPenaltyObj P μ) X xMu) :
    quadPenaltyValOn P X μ = quadPenaltyObj P μ xMu :=
  IsLeast.csInf_eq ⟨⟨xMu, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

end QuadPenaltyObj

section QuadPenaltyCalculus
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Fréchet derivative rule for `PaperLib.Optimization.quadPenaltyObj` at `x`. -/
theorem hasFDerivAt_quadPenaltyObj (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ) {x : E}
    {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hf : HasFDerivAt P.obj f' x) (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x) :
    HasFDerivAt (quadPenaltyObj P μ)
      (f' + μ • ((2 : ℝ) • (∑ i, P.eqCon i x • h' i) -
        (2 : ℝ) • ∑ j, max (-P.ineqCon j x) 0 • g' j)) x :=
  hf.fun_add ((hasFDerivAt_quadViolation P hEq hIneq).const_mul μ)

/-- Formula for `fderiv ℝ (quadPenaltyObj P μ) x`. -/
theorem fderiv_quadPenaltyObj (P : NonlinearProgram E ιEq ιIneq) (μ : ℝ) {x : E}
    (hf : DifferentiableAt ℝ P.obj x) (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    fderiv ℝ (quadPenaltyObj P μ) x =
      fderiv ℝ P.obj x + μ • ((2 : ℝ) • (∑ i, P.eqCon i x • fderiv ℝ (P.eqCon i) x) -
        (2 : ℝ) • ∑ j, max (-P.ineqCon j x) 0 • fderiv ℝ (P.ineqCon j) x) :=
  (hasFDerivAt_quadPenaltyObj P μ hf.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt)).fderiv

end QuadPenaltyCalculus

/-! ### 5. Monotonicity and Auxiliary Penalty Inequalities -/

section Monotonicity
variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Any minimizer `xMu` of `quadPenaltyObj P μ` on `X` achieves a penalized value bounded above by
`P.obj xFeas` at every feasible point `xFeas ∈ feasibleSetOn P X`. -/
theorem quadPenaltyObj_le_obj_of_isMinOn (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {μ : ℝ}
    {xFeas xMu : E} (hxFeas : xFeas ∈ feasibleSetOn P X)
    (hmin : IsMinOn (quadPenaltyObj P μ) X xMu) :
    quadPenaltyObj P μ xMu ≤ P.obj xFeas :=
  (hmin hxFeas.2).trans_eq (quadPenaltyObj_eq_obj_of_isFeasible hxFeas.1 μ)

/-- If `feasibleSetOn P X` is nonempty and `xMu` minimizes `quadPenaltyObj P μ` on `X`, then
`quadPenaltyObj P μ xMu ≤ optValOn P X`. -/
theorem quadPenaltyObj_le_optValOn_of_isMinOn (P : NonlinearProgram E ιEq ιIneq) {X : Set E}
    {μ : ℝ} {xMu : E} (hfeas : (feasibleSetOn P X).Nonempty)
    (hmin : IsMinOn (quadPenaltyObj P μ) X xMu) :
    quadPenaltyObj P μ xMu ≤ optValOn P X :=
  le_csInf (hfeas.image P.obj) <| by
    rintro _ ⟨x, hx, rfl⟩
    exact quadPenaltyObj_le_obj_of_isMinOn P hx hmin

/-- Whenever `feasibleSetOn P X` is nonempty and `quadPenaltyObj P μ '' X` is bounded below, the
penalized value on `X` is a lower bound on the constrained optimal value `optValOn P X`. -/
theorem quadPenaltyValOn_le_optValOn (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {μ : ℝ}
    (hfeas : (feasibleSetOn P X).Nonempty) (hbdd : BddBelow (quadPenaltyObj P μ '' X)) :
    quadPenaltyValOn P X μ ≤ optValOn P X := by
  refine csInf_le_csInf hbdd (hfeas.image P.obj) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.2, quadPenaltyObj_eq_obj_of_isFeasible hx.1 μ⟩

/-- Monotonicity of `μ ↦ quadPenaltyValOn P X μ` on nonempty domains where the smaller-penalty
image is bounded below. -/
theorem quadPenaltyValOn_mono (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (hX : X.Nonempty) (hbdd : BddBelow (quadPenaltyObj P μ₁ '' X)) :
    quadPenaltyValOn P X μ₁ ≤ quadPenaltyValOn P X μ₂ := by
  refine le_csInf (hX.image (quadPenaltyObj P μ₂)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans (quadPenaltyObj_mono_mu P hμ x)

/-- First auxiliary minimizer inequality: for `μ₁ ≤ μ₂` and minimizers `x₁, x₂ ∈ X`, the optimal
penalized objective is nondecreasing (`quadPenaltyObj P μ₁ x₁ ≤ quadPenaltyObj P μ₂ x₂`). -/
theorem quadPenaltyObj_mono_of_isMinOn (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {μ₁ μ₂ : ℝ}
    {x₁ x₂ : E} (hμ : μ₁ ≤ μ₂) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn (quadPenaltyObj P μ₁) X x₁) :
    quadPenaltyObj P μ₁ x₁ ≤ quadPenaltyObj P μ₂ x₂ :=
  (hmin₁ hx₂).trans (quadPenaltyObj_mono_mu P hμ x₂)

/-- Second auxiliary minimizer inequality: for `μ₁ < μ₂` and minimizers `x₁, x₂ ∈ X` of
`quadPenaltyObj P μ₁` and `quadPenaltyObj P μ₂`, the constraint violation is nonincreasing
(`quadViolation P x₂ ≤ quadViolation P x₁`). -/
theorem quadViolation_anti_of_isMinOn (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {μ₁ μ₂ : ℝ}
    {x₁ x₂ : E} (hμ : μ₁ < μ₂) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn (quadPenaltyObj P μ₁) X x₁) (hmin₂ : IsMinOn (quadPenaltyObj P μ₂) X x₂) :
    quadViolation P x₂ ≤ quadViolation P x₁ := by
  have h1 : P.obj x₁ + μ₁ * quadViolation P x₁ ≤ P.obj x₂ + μ₁ * quadViolation P x₂ := hmin₁ hx₂
  have h2 : P.obj x₂ + μ₂ * quadViolation P x₂ ≤ P.obj x₁ + μ₂ * quadViolation P x₁ := hmin₂ hx₁
  have hdiff : (μ₂ - μ₁) * quadViolation P x₂ ≤ (μ₂ - μ₁) * quadViolation P x₁ := by linarith
  exact le_of_mul_le_mul_left hdiff (sub_pos.2 hμ)

/-- Third auxiliary minimizer inequality: for `0 ≤ μ₁ < μ₂` and minimizers `x₁, x₂ ∈ X` of
`quadPenaltyObj P μ₁` and `quadPenaltyObj P μ₂`, the primal objective is nondecreasing
(`P.obj x₁ ≤ P.obj x₂`). -/
theorem obj_mono_of_isMinOn (P : NonlinearProgram E ιEq ιIneq) {X : Set E} {μ₁ μ₂ : ℝ}
    {x₁ x₂ : E} (hμ₀ : 0 ≤ μ₁) (hμ : μ₁ < μ₂) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn (quadPenaltyObj P μ₁) X x₁) (hmin₂ : IsMinOn (quadPenaltyObj P μ₂) X x₂) :
    P.obj x₁ ≤ P.obj x₂ := by
  have hviol := quadViolation_anti_of_isMinOn P hμ hx₁ hx₂ hmin₁ hmin₂
  have hmul : μ₁ * quadViolation P x₂ ≤ μ₁ * quadViolation P x₁ :=
    mul_le_mul_of_nonneg_left hviol hμ₀
  have h1 : P.obj x₁ + μ₁ * quadViolation P x₁ ≤ P.obj x₂ + μ₁ * quadViolation P x₂ := hmin₁ hx₂
  linarith

end Monotonicity

/-! ### 6. Exact Asymptotic Convergence on Compact and Coercive Domains -/

section Convergence
variable {E ιEq ιIneq : Type*} [TopologicalSpace E]

/-- On a compact domain `X` with continuous objective and constraints and nonempty
`feasibleSetOn P X`, `P.obj` attains its constrained optimal value `optValOn P X`. -/
theorem exists_isMinOn_optValOn_of_isCompact (P : NonlinearProgram E ιEq ιIneq) {X : Set E}
    (hX : IsCompact X) (hfeas : (feasibleSetOn P X).Nonempty) (hObj : ContinuousOn P.obj X)
    (hEq : ∀ i, ContinuousOn (P.eqCon i) X) (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X) :
    ∃ xStar ∈ feasibleSetOn P X,
      IsMinOn P.obj (feasibleSetOn P X) xStar ∧ optValOn P X = P.obj xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (isCompact_feasibleSetOn P hX hEq hIneq).exists_isMinOn hfeas (hObj.mono Set.inter_subset_right)
  exact ⟨xStar, hxStar, hmin, isMinOn_optValOn_eq P hxStar hmin⟩

variable [Fintype ιEq] [Fintype ιIneq]

/-- On a nonempty compact domain `X` with continuous objective and constraints, every quadratic
penalized problem `quadPenaltyObj P μ` attains its optimal value `quadPenaltyValOn P X μ` on
`X`. -/
theorem exists_isMinOn_quadPenaltyObj_of_isCompact (P : NonlinearProgram E ιEq ιIneq) {X : Set E}
    (hX : IsCompact X) (hne : X.Nonempty) (hObj : ContinuousOn P.obj X)
    (hEq : ∀ i, ContinuousOn (P.eqCon i) X) (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X)
    (μ : ℝ) :
    ∃ xMu ∈ X, IsMinOn (quadPenaltyObj P μ) X xMu ∧
      quadPenaltyValOn P X μ = quadPenaltyObj P μ xMu := by
  obtain ⟨xMu, hxMu, hmin⟩ :=
    hX.exists_isMinOn hne (continuousOn_quadPenaltyObj P μ hObj hEq hIneq)
  exact ⟨xMu, hxMu, hmin, isMinOn_quadPenaltyValOn_eq P hxMu hmin⟩

private lemma exists_mem_of_mapClusterPt_nhdsWithin {κ : Type*} {F : Filter κ} {X S : Set E}
    {xseq : κ → E} {xBar : E} (hclus : MapClusterPt xBar F xseq) (hxseq : ∀ k, xseq k ∈ X)
    (hS : S ∈ 𝓝[X] xBar) {Q : κ → Prop} (hQ : ∀ᶠ k in F, Q k) :
    ∃ k, xseq k ∈ S ∧ Q k := by
  obtain ⟨U, hU, hUX⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hS
  obtain ⟨k, hkU, hkQ⟩ := ((mapClusterPt_iff_frequently.1 hclus U hU).and_eventually hQ).exists
  exact ⟨k, hUX ⟨hkU, hxseq k⟩, hkQ⟩

private lemma isMinOn_feasibleSetOn_of_mem_of_mapClusterPt_filter {κ : Type*} {F : Filter κ}
    (P : NonlinearProgram E ιEq ιIneq) {X : Set E} (hfeas : (feasibleSetOn P X).Nonempty)
    (hObj : ContinuousOn P.obj X) (hEq : ∀ i, ContinuousOn (P.eqCon i) X)
    (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X) {μseq : κ → ℝ} {xseq : κ → E} {xBar : E}
    (hxBar : xBar ∈ X) (hμ : Tendsto μseq F atTop) (hxseq : ∀ k, xseq k ∈ X)
    (hmin : ∀ k, IsMinOn (quadPenaltyObj P (μseq k)) X (xseq k))
    (hclus : MapClusterPt xBar F xseq) :
    xBar ∈ feasibleSetOn P X ∧ IsMinOn P.obj (feasibleSetOn P X) xBar := by
  -- Step 1: Show `xBar` is feasible by ruling out `quadViolation P xBar > 0`.
  have hfeasBar : P.IsFeasible xBar := by
    rw [← quadViolation_eq_zero_iff P]
    by_contra hne
    have hpos : 0 < quadViolation P xBar :=
      lt_of_le_of_ne (quadViolation_nonneg P xBar) (Ne.symm hne)
    obtain ⟨x₀, hx₀⟩ := hfeas
    have hS : {y | P.obj xBar - 1 < P.obj y} ∩
        {y | quadViolation P xBar / 2 < quadViolation P y} ∈ 𝓝[X] xBar :=
      Filter.inter_mem
        ((hObj xBar hxBar).eventually (Ioi_mem_nhds (sub_one_lt _)))
        ((continuousOn_quadViolation P hEq hIneq xBar hxBar).eventually
          (Ioi_mem_nhds (half_lt_self hpos)))
    let M : ℝ := max 0 ((P.obj x₀ - (P.obj xBar - 1) + 1) / (quadViolation P xBar / 2))
    obtain ⟨k, ⟨hobj_gt, hviol_gt⟩, hkM⟩ :=
      exists_mem_of_mapClusterPt_nhdsWithin hclus hxseq hS (hμ.eventually_ge_atTop M)
    rw [mem_ofPred_eq] at hobj_gt hviol_gt
    have hμ_nonneg : 0 ≤ μseq k := (le_max_left _ _).trans hkM
    have hM_mul : P.obj x₀ - (P.obj xBar - 1) + 1 ≤ M * (quadViolation P xBar / 2) :=
      (div_le_iff₀ (by linarith)).1 (le_max_right _ _)
    have hpen_le : quadPenaltyObj P (μseq k) (xseq k) ≤ P.obj x₀ :=
      quadPenaltyObj_le_obj_of_isMinOn P hx₀ (hmin k)
    have hmul1 : M * (quadViolation P xBar / 2) ≤ μseq k * quadViolation P (xseq k) :=
      mul_le_mul hkM (le_of_lt hviol_gt) (by linarith) hμ_nonneg
    rw [quadPenaltyObj_apply] at hpen_le
    linarith
  -- Step 2: Show `xBar` minimizes `P.obj` over `feasibleSetOn P X`.
  refine ⟨⟨hfeasBar, hxBar⟩, fun z hz ↦ ?_⟩
  by_contra hlt
  rw [mem_ofPred_eq, not_le] at hlt
  let ε : ℝ := (P.obj xBar - P.obj z) / 2
  have hε : 0 < ε := half_pos (sub_pos.2 hlt)
  have hS : {y | P.obj xBar - ε < P.obj y} ∈ 𝓝[X] xBar :=
    (hObj xBar hxBar).eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  obtain ⟨k, hobj_gt, hk0⟩ :=
    exists_mem_of_mapClusterPt_nhdsWithin hclus hxseq hS (hμ.eventually_ge_atTop 0)
  have hpen_le : quadPenaltyObj P (μseq k) (xseq k) ≤ P.obj z :=
    quadPenaltyObj_le_obj_of_isMinOn P hz (hmin k)
  have hviol_nonneg : 0 ≤ μseq k * quadViolation P (xseq k) :=
    mul_nonneg hk0 (quadViolation_nonneg P (xseq k))
  rw [quadPenaltyObj_apply] at hpen_le
  change P.obj xBar - (P.obj xBar - P.obj z) / 2 < P.obj (xseq k) at hobj_gt
  linarith

/-- **Cluster-point global optimality**: on a closed domain `X` with nonempty `feasibleSetOn P X`
and continuous objective and constraints on `X`, if `μseq` diverges to `+∞` along `atTop` and
`xseq k ∈ X` minimizes `quadPenaltyObj P (μseq k)` on `X`, then every cluster point `xBar` of
`xseq` belongs to `feasibleSetOn P X` and globally minimizes `P.obj` over `feasibleSetOn P X`. -/
theorem isMinOn_feasibleSetOn_of_mapClusterPt {κ : Type*} [Preorder κ]
    (P : NonlinearProgram E ιEq ιIneq) {X : Set E} (hX : IsClosed X)
    (hfeas : (feasibleSetOn P X).Nonempty) (hObj : ContinuousOn P.obj X)
    (hEq : ∀ i, ContinuousOn (P.eqCon i) X) (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X)
    {μseq : κ → ℝ} {xseq : κ → E} {xBar : E} (hμ : Tendsto μseq atTop atTop)
    (hxseq : ∀ k, xseq k ∈ X) (hmin : ∀ k, IsMinOn (quadPenaltyObj P (μseq k)) X (xseq k))
    (hclus : MapClusterPt xBar atTop xseq) :
    xBar ∈ feasibleSetOn P X ∧ IsMinOn P.obj (feasibleSetOn P X) xBar :=
  isMinOn_feasibleSetOn_of_mem_of_mapClusterPt_filter P hfeas hObj hEq hIneq
    (hX.mem_of_mapClusterPt hclus (Eventually.of_forall hxseq)) hμ hxseq hmin hclus

/-- **Exact asymptotic value convergence on compact domains**: if `X` is compact,
`feasibleSetOn P X` is nonempty, and `P.obj`, `P.eqCon i`, `P.ineqCon j` are continuous on `X`,
then `quadPenaltyValOn P X μ → optValOn P X` as `μ → +∞`. -/
theorem tendsto_quadPenaltyValOn_of_isCompact (P : NonlinearProgram E ιEq ιIneq) {X : Set E}
    (hX : IsCompact X) (hfeas : (feasibleSetOn P X).Nonempty) (hObj : ContinuousOn P.obj X)
    (hEq : ∀ i, ContinuousOn (P.eqCon i) X) (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X) :
    Tendsto (quadPenaltyValOn P X) atTop (𝓝 (optValOn P X)) := by
  -- Step 1: Attain `optValOn P X` and bound every penalized subproblem below.
  have hneX : X.Nonempty := hfeas.mono Set.inter_subset_right
  have hbdd : ∀ μ, BddBelow (quadPenaltyObj P μ '' X) := fun μ ↦ by
    obtain ⟨xMu, _hxMu, hmin, _⟩ :=
      exists_isMinOn_quadPenaltyObj_of_isCompact P hX hneX hObj hEq hIneq μ
    exact ⟨quadPenaltyObj P μ xMu, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  obtain ⟨xStar, _hxStar, hminStar, hoptEq⟩ :=
    exists_isMinOn_optValOn_of_isCompact P hX hfeas hObj hEq hIneq
  -- Step 2: Upper bound holds for all `μ`; prove lower bound via compactness along `μ = n : ℕ`.
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun μ ↦
    (quadPenaltyValOn_le_optValOn P hfeas (hbdd μ)).trans_lt hb⟩
  by_contra hnot
  have hall_le : ∀ n : ℕ, quadPenaltyValOn P X (n : ℝ) ≤ a := fun n ↦ by
    by_contra hgt
    push Not at hgt
    refine hnot (Filter.eventually_atTop.2 ⟨(n : ℝ), fun μ hμ ↦ ?_⟩)
    exact hgt.trans_le (quadPenaltyValOn_mono P hμ hneX (hbdd (n : ℝ)))
  have hex : ∀ n : ℕ, ∃ x ∈ X, IsMinOn (quadPenaltyObj P (n : ℝ)) X x ∧
      quadPenaltyValOn P X (n : ℝ) = quadPenaltyObj P (n : ℝ) x :=
    fun n ↦ exists_isMinOn_quadPenaltyObj_of_isCompact P hX hneX hObj hEq hIneq (n : ℝ)
  choose xseq hxseq hmin hval using hex
  obtain ⟨xBar, hxBar, hclus⟩ := hX.exists_clusterPt (f := Filter.map xseq atTop)
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall hxseq)))
  obtain ⟨hxBarFeas, _⟩ := isMinOn_feasibleSetOn_of_mem_of_mapClusterPt_filter P hfeas hObj hEq
    hIneq hxBar tendsto_natCast_atTop_atTop hxseq hmin hclus
  have ha_lt_bar : a < P.obj xBar := ha.trans_le (hoptEq ▸ hminStar hxBarFeas)
  have hS : {y | a < P.obj y} ∈ 𝓝[X] xBar :=
    (hObj xBar hxBar).eventually (Ioi_mem_nhds ha_lt_bar)
  obtain ⟨n, ha_lt_n, _⟩ :=
    exists_mem_of_mapClusterPt_nhdsWithin hclus hxseq hS (Eventually.of_forall fun _ ↦ trivial)
  rw [mem_ofPred_eq] at ha_lt_n
  have hpen_le_a : quadPenaltyObj P (n : ℝ) (xseq n) ≤ a := (hval n).symm.trans_le (hall_le n)
  have hviol_nonneg : 0 ≤ (n : ℝ) * quadViolation P (xseq n) :=
    mul_nonneg (Nat.cast_nonneg n) (quadViolation_nonneg P (xseq n))
  rw [quadPenaltyObj_apply] at hpen_le_a
  linarith

/-- **Sequence convergence on compact domains**: along any family `μseq → +∞` with minimizers
`xseq k ∈ X` on compact `X`, the penalized objectives and primal objectives both converge to
`optValOn P X`, and the penalty term `μseq k * quadViolation P (xseq k)` converges to `0`. -/
theorem tendsto_quadPenalty_seq_of_isCompact {κ : Type*} [Preorder κ]
    (P : NonlinearProgram E ιEq ιIneq) {X : Set E} (hX : IsCompact X)
    (hfeas : (feasibleSetOn P X).Nonempty) (hObj : ContinuousOn P.obj X)
    (hEq : ∀ i, ContinuousOn (P.eqCon i) X) (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X)
    {μseq : κ → ℝ} {xseq : κ → E} (hμ : Tendsto μseq atTop atTop) (hxseq : ∀ k, xseq k ∈ X)
    (hmin : ∀ k, IsMinOn (quadPenaltyObj P (μseq k)) X (xseq k)) :
    Tendsto (fun k ↦ quadPenaltyObj P (μseq k) (xseq k)) atTop (𝓝 (optValOn P X)) ∧
      Tendsto (fun k ↦ P.obj (xseq k)) atTop (𝓝 (optValOn P X)) ∧
      Tendsto (fun k ↦ μseq k * quadViolation P (xseq k)) atTop (𝓝 0) := by
  -- Step 1: Penalized values match `quadPenaltyValOn P X (μseq k)` and converge by composition.
  have hpen : Tendsto (fun k ↦ quadPenaltyObj P (μseq k) (xseq k)) atTop (𝓝 (optValOn P X)) := by
    have heq : (fun k ↦ quadPenaltyObj P (μseq k) (xseq k)) =
        fun k ↦ quadPenaltyValOn P X (μseq k) :=
      funext fun k ↦ (isMinOn_quadPenaltyValOn_eq P (hxseq k) (hmin k)).symm
    rw [heq]
    exact (tendsto_quadPenaltyValOn_of_isCompact P hX hfeas hObj hEq hIneq).comp hμ
  -- Step 2: Primal values converge to `optValOn P X` (lower bound via cluster points).
  obtain ⟨xStar, _hxStar, hminStar, hoptEq⟩ :=
    exists_isMinOn_optValOn_of_isCompact P hX hfeas hObj hEq hIneq
  have hobj : Tendsto (fun k ↦ P.obj (xseq k)) atTop (𝓝 (optValOn P X)) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · by_contra hnot
      have hfreq : ∃ᶠ k in atTop, k ∈ {k | P.obj (xseq k) ≤ a} := by
        rw [Filter.Frequently]
        intro hev
        exact hnot (hev.mono fun _ hk ↦ lt_of_not_ge hk)
      let F : Filter κ := atTop ⊓ 𝓟 {k | P.obj (xseq k) ≤ a}
      have : F.NeBot := Filter.frequently_mem_iff_neBot.1 hfreq
      obtain ⟨xBar, hxBar, hclus⟩ := hX.exists_clusterPt (f := Filter.map xseq F)
        (Filter.le_principal_iff.2 (Filter.mem_map.2
          (Filter.mem_inf_of_left (Eventually.of_forall hxseq))))
      obtain ⟨hxBarFeas, _⟩ := isMinOn_feasibleSetOn_of_mem_of_mapClusterPt_filter P hfeas hObj
        hEq hIneq hxBar (hμ.mono_left inf_le_left) hxseq hmin hclus
      have ha_lt_bar : a < P.obj xBar := ha.trans_le (hoptEq ▸ hminStar hxBarFeas)
      have hS : {y | a < P.obj y} ∈ 𝓝[X] xBar :=
        (hObj xBar hxBar).eventually (Ioi_mem_nhds ha_lt_bar)
      have hleF : ∀ᶠ k in F, P.obj (xseq k) ≤ a :=
        Filter.mem_inf_of_right (Filter.mem_principal_self _)
      obtain ⟨k, ha_lt_k, hka⟩ := exists_mem_of_mapClusterPt_nhdsWithin hclus hxseq hS hleF
      rw [mem_ofPred_eq] at ha_lt_k
      exact lt_irrefl a (ha_lt_k.trans_le hka)
    · filter_upwards [hμ.eventually_ge_atTop 0,
        hpen.eventually (isOpen_Iio.mem_nhds hb)] with k hk0 hkpen
      have hviol : 0 ≤ μseq k * quadViolation P (xseq k) :=
        mul_nonneg hk0 (quadViolation_nonneg P (xseq k))
      rw [quadPenaltyObj_apply] at hkpen
      linarith
  -- Step 3: Subtract to deduce `μseq k * quadViolation P (xseq k) → 0`.
  have hprod : Tendsto (fun k ↦ μseq k * quadViolation P (xseq k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ μseq k * quadViolation P (xseq k)) =
        fun k ↦ quadPenaltyObj P (μseq k) (xseq k) - P.obj (xseq k) := by
      ext k; simp [quadPenaltyObj_apply]
    rw [heq, ← sub_self (optValOn P X)]
    exact hpen.sub hobj
  exact ⟨hpen, hobj, hprod⟩

/-- Along any family `μseq → +∞` with minimizers `xseq k ∈ X` on compact `X`, the constraint
violation `quadViolation P (xseq k)` converges to `0`. -/
theorem tendsto_quadViolation_of_isCompact {κ : Type*} [Preorder κ]
    (P : NonlinearProgram E ιEq ιIneq) {X : Set E} (hX : IsCompact X)
    (hfeas : (feasibleSetOn P X).Nonempty) (hObj : ContinuousOn P.obj X)
    (hEq : ∀ i, ContinuousOn (P.eqCon i) X) (hIneq : ∀ j, ContinuousOn (P.ineqCon j) X)
    {μseq : κ → ℝ} {xseq : κ → E} (hμ : Tendsto μseq atTop atTop) (hxseq : ∀ k, xseq k ∈ X)
    (hmin : ∀ k, IsMinOn (quadPenaltyObj P (μseq k)) X (xseq k)) :
    Tendsto (fun k ↦ quadViolation P (xseq k)) atTop (𝓝 0) := by
  have hprod := (tendsto_quadPenalty_seq_of_isCompact P hX hfeas hObj hEq hIneq hμ hxseq hmin).2.2
  refine squeeze_zero' (Eventually.of_forall fun k ↦ quadViolation_nonneg P (xseq k)) ?_ hprod
  filter_upwards [hμ.eventually_ge_atTop 1] with k hk1
  simpa using mul_le_mul_of_nonneg_right hk1 (quadViolation_nonneg P (xseq k))

/-- **Coercive compact-sublevel convergence**: on a general (possibly unbounded) domain `X`, if a
compact subset `K ⊆ X` contains a feasible point `x₀ ∈ feasibleSetOn P X` and satisfies the strict
sublevel barrier `P.obj x₀ < quadPenaltyObj P μ₀ x` outside `K`, then `optValOn P X = optValOn P K`,
every penalized subproblem with `μ ≥ μ₀` attains a global minimizer over `X` inside `K` with
`quadPenaltyValOn P X μ = quadPenaltyValOn P K μ`, and `quadPenaltyValOn P X μ → optValOn P X`. -/
theorem tendsto_quadPenaltyValOn_of_isCompact_sublevel (P : NonlinearProgram E ιEq ιIneq)
    {X K : Set E} {x₀ : E} {μ₀ : ℝ} (hx₀ : x₀ ∈ feasibleSetOn P X) (hKX : K ⊆ X)
    (hK : IsCompact K) (hx₀K : x₀ ∈ K) (hObj : ContinuousOn P.obj K)
    (hEq : ∀ i, ContinuousOn (P.eqCon i) K) (hIneq : ∀ j, ContinuousOn (P.ineqCon j) K)
    (hcoerc : ∀ x ∈ X \ K, P.obj x₀ < quadPenaltyObj P μ₀ x) :
    optValOn P X = optValOn P K ∧
      (∀ μ ≥ μ₀, (∃ xMu ∈ K, IsMinOn (quadPenaltyObj P μ) X xMu) ∧
        quadPenaltyValOn P X μ = quadPenaltyValOn P K μ) ∧
      Tendsto (quadPenaltyValOn P X) atTop (𝓝 (optValOn P X)) := by
  -- Step 1: Any minimizer on `K` is also globally optimal on `X`, so `optValOn P X = optValOn P K`.
  have hx₀FeasK : x₀ ∈ feasibleSetOn P K := ⟨hx₀.1, hx₀K⟩
  have hfeasK : (feasibleSetOn P K).Nonempty := ⟨x₀, hx₀FeasK⟩
  obtain ⟨xStar, hxStarK, hminStarK, hoptK⟩ :=
    exists_isMinOn_optValOn_of_isCompact P hK hfeasK hObj hEq hIneq
  have hminStarX : IsMinOn P.obj (feasibleSetOn P X) xStar := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact hminStarK ⟨hx.1, hxK⟩
    · have hlt := hcoerc x ⟨hx.2, hxK⟩
      rw [quadPenaltyObj_eq_obj_of_isFeasible hx.1 μ₀] at hlt
      exact (hminStarK hx₀FeasK).trans (le_of_lt hlt)
  have hoptEq : optValOn P X = optValOn P K :=
    (isMinOn_optValOn_eq P (feasibleSetOn_mono P hKX hxStarK) hminStarX).trans hoptK.symm
  -- Step 2: For `μ ≥ μ₀`, penalized minimizers on `K` remain globally optimal on `X`.
  have hsub : ∀ μ ≥ μ₀, (∃ xMu ∈ K, IsMinOn (quadPenaltyObj P μ) X xMu) ∧
      quadPenaltyValOn P X μ = quadPenaltyValOn P K μ := fun μ hμ ↦ by
    obtain ⟨xMu, hxMuK, hminK, hvalK⟩ :=
      exists_isMinOn_quadPenaltyObj_of_isCompact P hK ⟨x₀, hx₀K⟩ hObj hEq hIneq μ
    have hminX : IsMinOn (quadPenaltyObj P μ) X xMu := fun x hx ↦ by
      by_cases hxK : x ∈ K
      · exact hminK hxK
      · have h1 : quadPenaltyObj P μ xMu ≤ P.obj x₀ :=
          quadPenaltyObj_le_obj_of_isMinOn P hx₀FeasK hminK
        have h2 : P.obj x₀ < quadPenaltyObj P μ₀ x := hcoerc x ⟨hx, hxK⟩
        have h3 : quadPenaltyObj P μ₀ x ≤ quadPenaltyObj P μ x := quadPenaltyObj_mono_mu P hμ x
        exact h1.trans (le_of_lt (h2.trans_le h3))
    exact ⟨⟨xMu, hxMuK, hminX⟩,
      (isMinOn_quadPenaltyValOn_eq P (hKX hxMuK) hminX).trans hvalK.symm⟩
  -- Step 3: Transfer compact-domain value convergence from `K` to `X`.
  have htendK := tendsto_quadPenaltyValOn_of_isCompact P hK hfeasK hObj hEq hIneq
  have hev : quadPenaltyValOn P K =ᶠ[atTop] quadPenaltyValOn P X := by
    filter_upwards [eventually_ge_atTop μ₀] with μ hμ using (hsub μ hμ).2.symm
  exact ⟨hoptEq, hsub, hoptEq ▸ htendK.congr' hev⟩

end Convergence

/-! ### 7. Concrete Witnesses and Non-Compact Sharpness Counterexample -/

/-- Closed-form quadratic penalty convergence witness on `ℝ`: for `min { x ^ 2 | x - 1 = 0 }`,
`optVal P = 1`, `quadPenaltyVal P μ = μ / (1 + μ)` for all `μ ≥ 0`, and
`quadPenaltyVal P μ → optVal P` as `μ → +∞`. -/
theorem exists_quadPenalty_convergence_real :
    ∃ P : NonlinearProgram ℝ (Fin 1) (Fin 0),
      optVal P = 1 ∧ (∀ μ ≥ 0, quadPenaltyVal P μ = μ / (1 + μ)) ∧
        Tendsto (quadPenaltyVal P) atTop (𝓝 (optVal P)) := by
  let P : NonlinearProgram ℝ (Fin 1) (Fin 0) :=
    { obj := fun x ↦ x ^ 2
      eqCon := fun _ x ↦ x - 1
      ineqCon := Fin.elim0 }
  refine ⟨P, ?_, ?_, ?_⟩
  · have hfeas1 : (1 : ℝ) ∈ feasibleSetOn P Set.univ := by
      simp [P, NonlinearProgram.isFeasible_iff]
    have hmin1 : IsMinOn P.obj (feasibleSetOn P Set.univ) 1 := fun x hx ↦ by
      have hx1 : x = 1 := sub_eq_zero.1 (hx.1.1 0)
      subst hx1; exact le_rfl
    simpa [P, optVal_def] using isMinOn_optValOn_eq P hfeas1 hmin1
  · intro μ hμ
    have hpos : (0 : ℝ) < 1 + μ := by linarith
    let xMu : ℝ := μ / (1 + μ)
    have hmin : IsMinOn (quadPenaltyObj P μ) Set.univ xMu := fun x _ ↦ by
      have hval : quadPenaltyObj P μ x - quadPenaltyObj P μ xMu =
          (1 + μ) * (x - xMu) ^ 2 := by
        simp only [P, xMu, quadPenaltyObj_apply, quadViolation_apply,
          Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
        field_simp
        ring
      exact sub_nonneg.1 (hval ▸ mul_nonneg (le_of_lt hpos) (sq_nonneg _))
    have heval : quadPenaltyObj P μ xMu = μ / (1 + μ) := by
      simp only [P, xMu, quadPenaltyObj_apply, quadViolation_apply,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      field_simp
      ring
    exact (isMinOn_quadPenaltyValOn_eq P (mem_univ xMu) hmin).trans heval
  · have hfeas1 : (1 : ℝ) ∈ feasibleSetOn P Set.univ := by
      simp [P, NonlinearProgram.isFeasible_iff]
    have hcoerc : ∀ x ∈ Set.univ \ Set.Icc (-2 : ℝ) 2, P.obj 1 < quadPenaltyObj P 0 x := by
      rintro x ⟨_, hxK⟩
      simp only [Set.mem_Icc, not_and_or, not_le] at hxK
      simp only [P, quadPenaltyObj_apply, zero_mul, add_zero]
      rcases hxK with hlt | hgt <;> nlinarith
    exact (tendsto_quadPenaltyValOn_of_isCompact_sublevel P hfeas1 (subset_univ _) isCompact_Icc
      (by norm_num) (continuous_pow 2).continuousOn
      (fun _ ↦ (continuous_id.sub continuous_const).continuousOn) (fun j ↦ Fin.elim0 j)
      hcoerc).2.2

/-- **Sharpness of compactness / coercive sublevels**: on non-compact `E = ℝ` (`X = Set.univ`),
the smooth program `obj x = -1 + (1 - x ^ 2) / (1 + x ^ 4)` subject to `x / (1 + x ^ 4) = 0` has
nonempty feasible set `{0}` and `optValOn P Set.univ = 0`, and every penalized subproblem (`μ ≥ 0`)
attains a global minimizer on `ℝ`, yet `quadPenaltyValOn P Set.univ μ ≤ -1` for all `μ ≥ 0` so
`quadPenaltyValOn P Set.univ` fails to converge to `optValOn P Set.univ`. Notice that escaping
sequences `x_μ → +∞` satisfy `quadViolation P x_μ → 0` while `P.obj x_μ → -1 < 0`. -/
theorem exists_noncompact_quadPenaltyVal_lt_optVal_real :
    ∃ P : NonlinearProgram ℝ (Fin 1) (Fin 0),
      Continuous P.obj ∧ (∀ i, Continuous (P.eqCon i)) ∧
        (feasibleSetOn P Set.univ).Nonempty ∧ optValOn P Set.univ = 0 ∧
        (∀ μ ≥ 0, (∃ xMu : ℝ, IsMinOn (quadPenaltyObj P μ) Set.univ xMu) ∧
          quadPenaltyValOn P Set.univ μ ≤ -1) ∧
        ¬ Tendsto (quadPenaltyValOn P Set.univ) atTop (𝓝 (optValOn P Set.univ)) := by
  -- Step 1: Define the smooth rational program on `ℝ` and verify `feasibleSet = {0}`, `optVal = 0`.
  let P : NonlinearProgram ℝ (Fin 1) (Fin 0) :=
    { obj := fun x ↦ -1 + (1 - x ^ 2) / (1 + x ^ 4)
      eqCon := fun _ x ↦ x / (1 + x ^ 4)
      ineqCon := Fin.elim0 }
  have hden : ∀ x : ℝ, 0 < 1 + x ^ 4 := fun x ↦ by positivity
  have hcontObj : Continuous P.obj :=
    continuous_const.add ((continuous_const.sub (continuous_pow 2)).div
      (continuous_const.add (continuous_pow 4)) fun x ↦ (hden x).ne')
  have hcontEq : ∀ i, Continuous (P.eqCon i) := fun _ ↦
    continuous_id.div (continuous_const.add (continuous_pow 4)) fun x ↦ (hden x).ne'
  have hfeas0 : (0 : ℝ) ∈ feasibleSetOn P Set.univ := by
    simp [P, NonlinearProgram.isFeasible_iff]
  have hopt : optValOn P Set.univ = 0 := by
    have hmin0 : IsMinOn P.obj (feasibleSetOn P Set.univ) 0 := fun x hx ↦ by
      have hx0 : x = 0 := (div_eq_zero_iff.1 (hx.1.1 0)).resolve_right (hden x).ne'
      subst hx0; exact le_rfl
    have heq := isMinOn_optValOn_eq P hfeas0 hmin0
    norm_num [P] at heq ⊢
    exact heq
  -- Step 2: For every `μ ≥ 0`, show global attainment and `quadPenaltyValOn P Set.univ μ ≤ -1`.
  have hgap : ∀ μ ≥ 0, (∃ xMu : ℝ, IsMinOn (quadPenaltyObj P μ) Set.univ xMu) ∧
      quadPenaltyValOn P Set.univ μ ≤ -1 := fun μ hμ ↦ by
    let x₁ : ℝ := μ + 2
    have _hx₁ : 2 ≤ x₁ := by dsimp [x₁]; linarith
    have hlt_neg1 : quadPenaltyObj P μ x₁ < -1 := by
      have hnum : (1 - x₁ ^ 2) * (1 + x₁ ^ 4) + μ * x₁ ^ 2 < 0 := by
        have h1 : (1 - x₁ ^ 2) * (1 + x₁ ^ 4) ≤ -3 * (1 + x₁ ^ 4) := by
          have : 1 - x₁ ^ 2 ≤ -3 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (le_of_lt (hden x₁))
        have h2 : μ * x₁ ^ 2 < x₁ ^ 4 := by
          have hμeq : μ = x₁ - 2 := by dsimp [x₁]; ring
          rw [hμeq]
          have : 0 < x₁ ^ 2 * (x₁ ^ 2 - x₁ + 2) := by
            refine mul_pos (by positivity) ?_
            nlinarith [sq_nonneg (x₁ - 1)]
          linarith
        linarith [hden x₁]
      have hsum : quadPenaltyObj P μ x₁ + 1 =
          ((1 - x₁ ^ 2) * (1 + x₁ ^ 4) + μ * x₁ ^ 2) / (1 + x₁ ^ 4) ^ 2 := by
        simp only [P, quadPenaltyObj_apply, quadViolation_apply,
          Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
        have hd := (hden x₁).ne'
        field_simp
        ring
      have hdiv : ((1 - x₁ ^ 2) * (1 + x₁ ^ 4) + μ * x₁ ^ 2) / (1 + x₁ ^ 4) ^ 2 < 0 :=
        div_neg_of_neg_of_pos hnum (sq_pos_of_pos (hden x₁))
      linarith
    let c : ℝ := -1 - quadPenaltyObj P μ x₁
    have hc : 0 < c := by change 0 < -1 - quadPenaltyObj P μ x₁; linarith
    let R : ℝ := max x₁ (1 / c + 1)
    have hR1 : 1 ≤ R := by linarith [le_max_left x₁ (1 / c + 1)]
    have hRc : 1 / c < R := by linarith [le_max_right x₁ (1 / c + 1)]
    have hx₁R : x₁ ∈ Set.Icc (-R) R := ⟨by linarith, le_max_left _ _⟩
    obtain ⟨xMu, _hxMuR, hminK⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, hx₁R⟩
      (continuous_quadPenaltyObj P μ hcontObj hcontEq (fun j ↦ Fin.elim0 j)).continuousOn
    have hminUniv : IsMinOn (quadPenaltyObj P μ) Set.univ xMu := fun x _ ↦ by
      by_cases hxR : x ∈ Set.Icc (-R) R
      · exact hminK hxR
      · have habs : R < |x| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hxR
          rcases hxR with hlt | hgt
          · rw [abs_of_neg (by linarith : x < 0)]; linarith
          · exact hgt.trans_le (le_abs_self x)
        have hx2_gt : 1 / c < x ^ 2 := by
          have hR_lt_x2 : R < x ^ 2 := by
            have h1 : R ≤ R ^ 2 := by nlinarith
            have h2 : R ^ 2 < |x| ^ 2 :=
              sq_lt_sq.2 (by simpa [abs_of_pos (by linarith : 0 < R)] using habs)
            rw [sq_abs] at h2
            exact h1.trans_lt h2
          exact hRc.trans hR_lt_x2
        have hx2_pos : 0 < x ^ 2 := (one_div_pos.2 hc).trans hx2_gt
        have hinv_lt : 1 / x ^ 2 < c :=
          (div_lt_iff₀ hx2_pos).2 (((div_lt_iff₀ hc).1 hx2_gt).trans_eq (mul_comm (x ^ 2) c))
        have hobj_gt : -1 - 1 / x ^ 2 ≤ P.obj x := by
          have _hle : -(1 + x ^ 4) ≤ (1 - x ^ 2) * x ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
          have hdiv : -(1 / x ^ 2) ≤ (1 - x ^ 2) / (1 + x ^ 4) := by
            rw [← neg_div, div_le_div_iff₀ hx2_pos (hden x)]
            linarith
          dsimp [P]
          linarith
        have hviol_nn : 0 ≤ μ * quadViolation P x := mul_nonneg hμ (quadViolation_nonneg P x)
        have hpen_gt : quadPenaltyObj P μ x₁ < quadPenaltyObj P μ x := by
          rw [quadPenaltyObj_apply P μ x]
          change 1 / x ^ 2 < -1 - quadPenaltyObj P μ x₁ at hinv_lt
          linarith
        exact (hminK hx₁R).trans (le_of_lt hpen_gt)
    have hval_eq := isMinOn_quadPenaltyValOn_eq P (mem_univ xMu) hminUniv
    exact ⟨⟨xMu, hminUniv⟩, hval_eq.trans_le ((hminK hx₁R).trans (le_of_lt hlt_neg1))⟩
  -- Step 3: Conclude non-convergence to `optValOn P Set.univ = 0`.
  refine ⟨P, hcontObj, hcontEq, ⟨0, hfeas0⟩, hopt, hgap, ?_⟩
  rw [hopt]
  intro htend
  have hev1 : ∀ᶠ μ : ℝ in atTop, quadPenaltyValOn P Set.univ μ < -1 / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ hμ
    linarith [(hgap μ hμ).2]
  have hev2 : ∀ᶠ μ : ℝ in atTop, -1 / 2 < quadPenaltyValOn P Set.univ μ :=
    htend.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))
  obtain ⟨μ, h1, h2⟩ := (hev1.and hev2).exists
  exact lt_irrefl _ (h1.trans h2)

end PaperLib.Optimization
