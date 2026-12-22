module

public import PaperLib.Optimization.NonlinearProgramming.GauvinRecession

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Critical Cones, Fritz-John Curvature, and Second-Order Optimality

Critical cones, Fritz-John Lagrangian second Fréchet derivatives and coordinate Hessian matrices,
affine multiplier combinations, parabolic equality-feasible lifts, and Bonnans–Shapiro Fritz-John
second-order necessary optimality conditions without constraint qualifications for smooth nonlinear
programs $\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$:

1. **Critical cone (`criticalCone`)**: cone structure and convexity (`convex_criticalCone`),
   `linearizedFeasibleCone` inclusion, KKT characterization (`IsKKTPoint.mem_criticalCone_iff`),
   strict-complementarity collapse to `activeKernel`, and Hilbert gradient characterization.
2. **Fritz-John Lagrangian, second derivative, and affine multiplier combinations**:
   `fritzJohnLagrangian`, first- and second-order Fréchet calculus (`fritzJohnSecondDeriv`),
   Schwarz symmetry, decomposition, KKT scaling, Euclidean Hessian (`fritzJohnHessianMatrix`), and
   affine-combination linearity (`lagrangianSecondDeriv_sum_smul`,
   `lagrangianHessianMatrix_sum_smul`).
3. **Parabolic equality-feasible curve and Fritz-John second-order necessity**:
   Hilbert-space parabolic lift (`exists_eqFeasible_secondOrder_contDiffAt_curve`), Bonnans–Shapiro
   Fritz-John second-order necessity (`exists_isFritzJohnPoint_secondOrder_of_isLocalMinOn`),
   first-order Fritz-John necessity, directional KKT necessity under MFCQ, and matrix forms.
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: abnormal Fritz-John curvature witness and
   multi-multiplier MFCQ witness with opposite extreme Lagrangian curvatures.

## Main declarations

- `criticalCone`, `convex_criticalCone`, `IsKKTPoint.mem_criticalCone_iff`,
  `IsKKTPoint.criticalCone_eq_activeKernel_of_hasStrictComplementarity`,
  `mem_criticalCone_iff_gradient`.
- `fritzJohnLagrangian`, `hasFDerivAt_fritzJohnLagrangian`, `fderiv_fritzJohnLagrangian`,
  `contDiffAt_fritzJohnLagrangian`, `isFritzJohnPoint_iff_fderiv_fritzJohnLagrangian`.
- `fritzJohnSecondDeriv`, `fritzJohnSecondDeriv_symm`, `fritzJohnSecondDeriv_eq_sub`,
  `fritzJohnSecondDeriv_div_eq_lagrangianSecondDeriv`, `lagrangianSecondDeriv_sum_smul`.
- `fritzJohnHessianMatrix`, `fritzJohnSecondDeriv_eq_dotProduct_mulVec`,
  `fritzJohnHessianMatrix_eq_sub`, `fritzJohnHessianMatrix_isSymm`,
  `lagrangianHessianMatrix_sum_smul`.
- `exists_eqFeasible_secondOrder_contDiffAt_curve`,
  `exists_isFritzJohnPoint_secondOrder_of_isLocalMinOn`, `exists_isFritzJohnPoint_of_isLocalMinOn`,
  `exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasMFCQ`,
  `exists_isFritzJohnPoint_secondOrder_matrix_of_isLocalMinOn`,
  `exists_isKKTPoint_secondOrder_matrix_of_isLocalMinOn_hasMFCQ`.
- `Optimization.exists_abnormal_fritzJohn_secondOrder_fin2`,
  `Optimization.exists_hasMFCQ_multi_multiplier_kkt_secondOrder_fin2`.

## References

* Mengmeng Song, Yong Xia, *Polyak's convexity theorem, Yuan's lemma and S-lemma: extensions and
  applications*, arXiv:2108.08517 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization
namespace NonlinearProgram

/-! ### 1. Critical Cone, Fritz-John Lagrangian, and Second-Order Calculus -/

section CriticalCone
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **critical cone** of `P` at `x`: directions `v` in `P.linearizedFeasibleCone x` with
`fderiv ℝ P.obj x v ≤ 0`. -/
def criticalCone (P : NonlinearProgram E ιEq ιIneq) (x : E) : Set E :=
  {v | fderiv ℝ P.obj x v ≤ 0 ∧ (∀ i, fderiv ℝ (P.eqCon i) x v = 0) ∧
    (∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x v)}

/-- Definitional unfolding of `NonlinearProgram.criticalCone`. -/
theorem criticalCone_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.criticalCone x = {v | fderiv ℝ P.obj x v ≤ 0 ∧ (∀ i, fderiv ℝ (P.eqCon i) x v = 0) ∧
      (∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x v)} := rfl

@[simp, grind =] theorem mem_criticalCone_iff (P : NonlinearProgram E ιEq ιIneq) {x v : E} :
    v ∈ P.criticalCone x ↔ fderiv ℝ P.obj x v ≤ 0 ∧ (∀ i, fderiv ℝ (P.eqCon i) x v = 0) ∧
      (∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x v) := Iff.rfl

/-- Zero belongs to `P.criticalCone x`. -/
theorem zero_mem_criticalCone (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    (0 : E) ∈ P.criticalCone x := by simp [mem_criticalCone_iff]

/-- Nonnegative scaling preserves `P.criticalCone x`. -/
theorem smul_mem_criticalCone (P : NonlinearProgram E ιEq ιIneq) {x v : E} {t : ℝ} (ht : 0 ≤ t)
    (hv : v ∈ P.criticalCone x) : t • v ∈ P.criticalCone x :=
  ⟨by rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos ht hv.1,
   fun i ↦ by rw [map_smul, hv.2.1 i, smul_zero],
   fun j hj ↦ by rw [map_smul, smul_eq_mul]; exact mul_nonneg ht (hv.2.2 j hj)⟩

/-- The critical cone `P.criticalCone x` is convex. -/
theorem convex_criticalCone (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    Convex ℝ (P.criticalCone x) := by
  intro u hu v hv a b ha hb _
  refine ⟨?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu.1)
      (mul_nonpos_of_nonneg_of_nonpos hb hv.1)
  · rw [map_add, map_smul, map_smul, hu.2.1 i, hv.2.1 i, smul_zero, smul_zero, add_zero]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu.2.2 j hj)) (mul_nonneg hb (hv.2.2 j hj))

/-- Every critical direction lies in the linearized feasible cone. -/
theorem criticalCone_subset_linearizedFeasibleCone (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.criticalCone x ⊆ P.linearizedFeasibleCone x := fun _ hv ↦ hv.2

/-- At any KKT point `(x, μ, lam)`, `fderiv ℝ P.obj x v ≥ 0` on `P.linearizedFeasibleCone x`. -/
theorem IsKKTPoint.fderiv_obj_nonneg_of_mem_linearizedFeasibleCone [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam) {v : E} (hv : v ∈ P.linearizedFeasibleCone x) :
    0 ≤ fderiv ℝ P.obj x v := by
  have hst := congr_arg (fun L : StrongDual ℝ E ↦ L v) hkkt.stationarity
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    zero_apply] at hst
  have heq0 : ∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x v = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hv.1 i, mul_zero]
  have hineq_nn : 0 ≤ ∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x v :=
    Finset.sum_nonneg fun j _ ↦ by
      by_cases hj : j ∈ P.activeSet x
      · exact mul_nonneg (hkkt.2.1 j) (hv.2 j hj)
      · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj, zero_mul]
  linarith

/-- Characterization of `P.criticalCone x` at any KKT point `(x, μ, lam)`: critical directions are
linearized feasible directions orthogonal to active constraints with positive multipliers. -/
theorem IsKKTPoint.mem_criticalCone_iff [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam) {v : E} :
    v ∈ P.criticalCone x ↔ (∀ i, fderiv ℝ (P.eqCon i) x v = 0) ∧
      (∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x v) ∧
      (∀ j, lam j ≠ 0 → fderiv ℝ (P.ineqCon j) x v = 0) := by
  constructor
  · intro hv
    refine ⟨hv.2.1, hv.2.2, fun j hj_ne ↦ ?_⟩
    have hst := congr_arg (fun L : StrongDual ℝ E ↦ L v) hkkt.stationarity
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hst
    have heq0 : ∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x v = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hv.2.1 i, mul_zero]
    have hterms : ∀ k ∈ (Finset.univ : Finset ιIneq),
        0 ≤ lam k * fderiv ℝ (P.ineqCon k) x v := fun k _ ↦ by
      by_cases hk : k ∈ P.activeSet x
      · exact mul_nonneg (hkkt.2.1 k) (hv.2.2 k hk)
      · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hk, zero_mul]
    have hsum0 : ∑ k : ιIneq, lam k * fderiv ℝ (P.ineqCon k) x v = 0 :=
      le_antisymm (by linarith [hv.1]) (Finset.sum_nonneg hterms)
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hterms).1 hsum0 j
      (Finset.mem_univ j))).resolve_left hj_ne
  · rintro ⟨hEq, hIneq, hpos⟩
    refine ⟨?_, hEq, hIneq⟩
    have hst := congr_arg (fun L : StrongDual ℝ E ↦ L v) hkkt.stationarity
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hst
    have heq0 : ∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x v = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hEq i, mul_zero]
    have hin0 : ∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x v = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : lam j = 0 <;> [rw [hj, zero_mul]; rw [hpos j hj, mul_zero]]
    linarith

/-- Under strict complementarity at a KKT point, `criticalCone` coincides with `activeKernel`. -/
theorem IsKKTPoint.criticalCone_eq_activeKernel_of_hasStrictComplementarity
    [Fintype ιEq] [Fintype ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam) :
    P.criticalCone x = (P.activeKernel x : Set E) := by
  ext v
  rw [SetLike.mem_coe, hkkt.mem_criticalCone_iff, mem_activeKernel_iff]
  refine ⟨fun ⟨hEq, _, hpos⟩ ↦ ⟨hEq, fun j hj ↦ hpos j (hstrict.pos hj).ne'⟩,
    fun ⟨hEq, hIneq⟩ ↦ ⟨hEq, fun j hj ↦ (hIneq j hj).ge, fun j hj ↦ hIneq j (by
      by_contra hna; exact hj (hkkt.lam_eq_zero_of_not_mem_activeSet hna))⟩⟩

end CriticalCone

section CriticalConeGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Equivalent gradient formulation of `P.criticalCone x` on a complete inner product space. -/
theorem mem_criticalCone_iff_gradient (P : NonlinearProgram E ιEq ιIneq) {x v : E} :
    v ∈ P.criticalCone x ↔ ⟪∇ P.obj x, v⟫_ℝ ≤ 0 ∧ (∀ i, ⟪∇ (P.eqCon i) x, v⟫_ℝ = 0) ∧
      (∀ j ∈ P.activeSet x, 0 ≤ ⟪∇ (P.ineqCon j) x, v⟫_ℝ) := by
  have hi : ∀ g : E → ℝ, ⟪∇ g x, v⟫_ℝ = fderiv ℝ g x v := fun g ↦ by
    change InnerProductSpace.toDual ℝ E (∇ g x) v = fderiv ℝ g x v; simp [gradient]
  simp only [mem_criticalCone_iff, hi]

end CriticalConeGradient

section FritzJohnLagrangian
variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- The Fritz-John Lagrangian `L_FJ(x, yObj, yEq, yIneq) = yObj * obj x - ∑ yEq * eqCon -
∑ yIneq * ineqCon`. -/
def fritzJohnLagrangian (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) : ℝ :=
  yObj * P.obj x - (∑ i, yEq i * P.eqCon i x) - (∑ j, yIneq j * P.ineqCon j x)

/-- Definitional unfolding of `NonlinearProgram.fritzJohnLagrangian`. -/
theorem fritzJohnLagrangian_def (P : NonlinearProgram E ιEq ιIneq) :
    P.fritzJohnLagrangian = fun x yObj yEq yIneq ↦
      yObj * P.obj x - (∑ i, yEq i * P.eqCon i x) - (∑ j, yIneq j * P.ineqCon j x) := rfl

@[simp, grind =] theorem fritzJohnLagrangian_apply (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P.fritzJohnLagrangian x yObj yEq yIneq =
      yObj * P.obj x - (∑ i, yEq i * P.eqCon i x) - (∑ j, yIneq j * P.ineqCon j x) := rfl

/-- At `yObj = 1`, `fritzJohnLagrangian` reduces to `lagrangian`. -/
theorem fritzJohnLagrangian_one_eq_lagrangian (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.fritzJohnLagrangian x 1 μ lam = P.lagrangian x μ lam := by
  simp [fritzJohnLagrangian_apply, lagrangian_apply]

end FritzJohnLagrangian

section FritzJohnLagrangianCalculus
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Fréchet derivative rule for the Fritz-John Lagrangian with respect to `x`. -/
theorem hasFDerivAt_fritzJohnLagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {yObj : ℝ} {yEq : ιEq → ℝ} {yIneq : ιIneq → ℝ}
    {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hf : HasFDerivAt P.obj f' x) (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x) :
    HasFDerivAt (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq)
      (yObj • f' - (∑ i, yEq i • h' i) - (∑ j, yIneq j • g' j)) x :=
  ((hf.const_mul yObj).fun_sub
    (HasFDerivAt.fun_sum fun i _ ↦ (hEq i).const_mul (yEq i))).fun_sub
    (HasFDerivAt.fun_sum fun j _ ↦ (hIneq j).const_mul (yIneq j))

/-- Formula for `fderiv ℝ (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq) x`. -/
theorem fderiv_fritzJohnLagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    fderiv ℝ (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq) x =
      yObj • fderiv ℝ P.obj x - (∑ i, yEq i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) x) :=
  (P.hasFDerivAt_fritzJohnLagrangian hf.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt)).fderiv

/-- `C^n` regularity of the Fritz-John Lagrangian at `x`. -/
theorem contDiffAt_fritzJohnLagrangian {n : WithTop ℕ∞} (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) (hf : ContDiffAt ℝ n P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ n (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ n (P.ineqCon j) x) :
    ContDiffAt ℝ n (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq) x :=
  ((contDiffAt_const.mul hf).sub
    (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hEq i))).sub
    (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hIneq j))

/-- Equivalent characterization of `IsFritzJohnPoint` via stationarity of
`fritzJohnLagrangian` when differentiable at `x`. -/
theorem isFritzJohnPoint_iff_fderiv_fritzJohnLagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.IsFritzJohnPoint x yObj yEq yIneq ↔ P.IsFeasible x ∧ 0 ≤ yObj ∧ (∀ j, 0 ≤ yIneq j) ∧
      yObj + (∑ i, |yEq i|) + (∑ j, yIneq j) = 1 ∧ (∀ j, yIneq j * P.ineqCon j x = 0) ∧
      fderiv ℝ (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq) x = 0 := by
  rw [isFritzJohnPoint_iff, P.fderiv_fritzJohnLagrangian yObj yEq yIneq hf hEq hIneq]

private lemma hasFDerivAt_fderiv_contDiff2 {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {g : E' → ℝ} {x : E'} (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
  ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- The **second Fréchet derivative** of the Fritz-John Lagrangian
`z ↦ P.fritzJohnLagrangian z yObj yEq yIneq` at `x`. -/
noncomputable def fritzJohnSecondDeriv (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) : E →L[ℝ] StrongDual ℝ E :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.fritzJohnLagrangian z yObj yEq yIneq) y) x

/-- Definitional unfolding of `NonlinearProgram.fritzJohnSecondDeriv`. -/
theorem fritzJohnSecondDeriv_def (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P.fritzJohnSecondDeriv x yObj yEq yIneq =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.fritzJohnLagrangian z yObj yEq yIneq) y) x := rfl

@[simp, grind =] theorem fritzJohnSecondDeriv_apply (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) (p q : E) :
    P.fritzJohnSecondDeriv x yObj yEq yIneq p q =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.fritzJohnLagrangian z yObj yEq yIneq) y) x p q := rfl

/-- Symmetry of `fritzJohnSecondDeriv` under $C^2$ regularity (Schwarz's theorem). -/
theorem fritzJohnSecondDeriv_symm (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (p q : E) :
    P.fritzJohnSecondDeriv x yObj yEq yIneq p q =
      P.fritzJohnSecondDeriv x yObj yEq yIneq q p :=
  (P.contDiffAt_fritzJohnLagrangian yObj yEq yIneq hf hEq hIneq).isSymmSndFDerivAt
    (by norm_num) p q

/-- Decomposition formula for `fritzJohnSecondDeriv` under $C^2$ regularity at `x`. -/
theorem fritzJohnSecondDeriv_eq_sub (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    P.fritzJohnSecondDeriv x yObj yEq yIneq =
      yObj • fderiv ℝ (fderiv ℝ P.obj) x -
        (∑ i, yEq i • fderiv ℝ (fderiv ℝ (P.eqCon i)) x) -
        (∑ j, yIneq j • fderiv ℝ (fderiv ℝ (P.ineqCon j)) x) := by
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ P.fritzJohnLagrangian z yObj yEq yIneq) y) =ᶠ[𝓝 x]
      fun y ↦ yObj • fderiv ℝ P.obj y - (∑ i, yEq i • fderiv ℝ (P.eqCon i) y) -
        (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) y) := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun i ↦
        ((hEq i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦
        ((hIneq j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with y hyf hyeq hyineq using P.fderiv_fritzJohnLagrangian yObj yEq yIneq hyf hyeq hyineq
  rw [fritzJohnSecondDeriv_def, heq.fderiv_eq]
  exact ((((hasFDerivAt_fderiv_contDiff2 hf).const_smul yObj).fun_sub
    (HasFDerivAt.fun_sum fun i _ ↦
      (hasFDerivAt_fderiv_contDiff2 (hEq i)).const_smul (yEq i))).fun_sub
    (HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_fderiv_contDiff2 (hIneq j)).const_smul (yIneq j))).fderiv

/-- At `yObj = 1`, `fritzJohnSecondDeriv` equals `lagrangianSecondDeriv`. -/
@[simp] theorem fritzJohnSecondDeriv_one_eq_lagrangianSecondDeriv (P : NonlinearProgram E ιEq ιIneq)
    (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.fritzJohnSecondDeriv x 1 μ lam = P.lagrangianSecondDeriv x μ lam := by
  simp [fritzJohnSecondDeriv_def, lagrangianSecondDeriv_def]

/-- Scaling relation between `lagrangianSecondDeriv` for normalized KKT multipliers and
`fritzJohnSecondDeriv` when `yObj ≠ 0` under $C^2$ regularity. -/
theorem fritzJohnSecondDeriv_div_eq_lagrangianSecondDeriv (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {yObj : ℝ} (hy : yObj ≠ 0) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    P.lagrangianSecondDeriv x (fun i ↦ yEq i / yObj) (fun j ↦ yIneq j / yObj) =
      yObj⁻¹ • P.fritzJohnSecondDeriv x yObj yEq yIneq := by
  rw [P.lagrangianSecondDeriv_eq_sub _ _ hf hEq hIneq,
    P.fritzJohnSecondDeriv_eq_sub yObj yEq yIneq hf hEq hIneq]
  ext p q
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, div_eq_inv_mul,
    mul_sub, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]

/-- Under $C^2$ regularity at `x`, `lagrangianSecondDeriv` commutes with affine combinations of
multipliers (`∑ k, t k = 1`). -/
theorem lagrangianSecondDeriv_sum_smul {κ : Type*} [Fintype κ]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {t : κ → ℝ} (ht : ∑ k : κ, t k = 1)
    (μ : κ → ιEq → ℝ) (lam : κ → ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    P.lagrangianSecondDeriv x (∑ k, t k • μ k) (∑ k, t k • lam k) =
      ∑ k, t k • P.lagrangianSecondDeriv x (μ k) (lam k) := by
  rw [P.lagrangianSecondDeriv_eq_sub _ _ hf hEq hIneq]
  ext p q
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, Pi.smul_apply, smul_eq_mul,
    P.lagrangianSecondDeriv_eq_sub _ _ hf hEq hIneq]
  have h0 : (fderiv ℝ (fderiv ℝ P.obj) x p) q =
      ∑ k : κ, t k * (fderiv ℝ (fderiv ℝ P.obj) x p) q := by rw [← Finset.sum_mul, ht, one_mul]
  conv_lhs => enter [1, 1]; rw [h0]
  simp only [Finset.sum_mul, mul_sub, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  refine congr_arg₂ (· - ·) (congr_arg₂ (· - ·) rfl Finset.sum_comm) Finset.sum_comm

end FritzJohnLagrangianCalculus

section EuclideanFritzJohnHessianBasic
variable {ι ιEq ιIneq : Type*} [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]

/-- Coordinate **Fritz-John Lagrangian Hessian matrix** on `EuclideanSpace ℝ ι`. -/
noncomputable def fritzJohnHessianMatrix (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (x : EuclideanSpace ℝ ι) (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) : Matrix ι ι ℝ :=
  hessianMatrix (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq) x

/-- Definitional unfolding of `NonlinearProgram.fritzJohnHessianMatrix`. -/
theorem fritzJohnHessianMatrix_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (x : EuclideanSpace ℝ ι) (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P.fritzJohnHessianMatrix x yObj yEq yIneq =
      hessianMatrix (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq) x := rfl

/-- At `yObj = 1`, `fritzJohnHessianMatrix` reduces to `lagrangianHessianMatrix`. -/
@[simp] theorem fritzJohnHessianMatrix_one_eq_lagrangianHessianMatrix
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (x : EuclideanSpace ℝ ι) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.fritzJohnHessianMatrix x 1 μ lam = P.lagrangianHessianMatrix x μ lam := by
  simp [fritzJohnHessianMatrix_def, lagrangianHessianMatrix_def]

end EuclideanFritzJohnHessianBasic

section EuclideanFritzJohnHessian
variable {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]

@[simp, grind =] theorem fritzJohnHessianMatrix_apply
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (x : EuclideanSpace ℝ ι)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) (j k : ι) :
    P.fritzJohnHessianMatrix x yObj yEq yIneq j k =
      P.fritzJohnSecondDeriv x yObj yEq yIneq
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := rfl

/-- Quadratic-form bridge `P.fritzJohnSecondDeriv x yObj yEq yIneq p q = pᵀ H_FJ q`. -/
theorem fritzJohnSecondDeriv_eq_dotProduct_mulVec
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (x p q : EuclideanSpace ℝ ι)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P.fritzJohnSecondDeriv x yObj yEq yIneq p q =
      p.ofLp ⬝ᵥ (P.fritzJohnHessianMatrix x yObj yEq yIneq *ᵥ q.ofLp) :=
  fderiv_fderiv_eq_dotProduct_mulVec (fun y ↦ P.fritzJohnLagrangian y yObj yEq yIneq) x p q

/-- Matrix decomposition of `fritzJohnHessianMatrix` under $C^2$ regularity at `x`. -/
theorem fritzJohnHessianMatrix_eq_sub (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {x : EuclideanSpace ℝ ι} (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    P.fritzJohnHessianMatrix x yObj yEq yIneq =
      yObj • hessianMatrix P.obj x - (∑ i, yEq i • hessianMatrix (P.eqCon i) x) -
        (∑ j, yIneq j • hessianMatrix (P.ineqCon j) x) := by
  ext j k
  rw [fritzJohnHessianMatrix_apply, P.fritzJohnSecondDeriv_eq_sub yObj yEq yIneq hf hEq hIneq]
  simp [Matrix.sum_apply, hessianMatrix_apply]

/-- Symmetry of `fritzJohnHessianMatrix` under $C^2$ regularity. -/
theorem fritzJohnHessianMatrix_isSymm (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {x : EuclideanSpace ℝ ι} (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    (P.fritzJohnHessianMatrix x yObj yEq yIneq).IsSymm :=
  hessianMatrix_isSymm (P.contDiffAt_fritzJohnLagrangian yObj yEq yIneq hf hEq hIneq)

/-- Under $C^2$ regularity at `x`, `lagrangianHessianMatrix` commutes with affine combinations of
multipliers (`∑ k, t k = 1`). -/
theorem lagrangianHessianMatrix_sum_smul {κ : Type*} [Fintype κ]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    {t : κ → ℝ} (ht : ∑ k : κ, t k = 1) (μ : κ → ιEq → ℝ) (lam : κ → ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    P.lagrangianHessianMatrix x (∑ k, t k • μ k) (∑ k, t k • lam k) =
      ∑ k, t k • P.lagrangianHessianMatrix x (μ k) (lam k) := by
  ext j m
  rw [lagrangianHessianMatrix_apply, P.lagrangianSecondDeriv_sum_smul ht μ lam hf hEq hIneq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, lagrangianHessianMatrix_apply,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply]

end EuclideanFritzJohnHessian

/-! ### 2. Separation and Surjectivity Helpers -/

section SeparationAndSurjectivityHelpers

private lemma exists_nonneg_dual_disjoint_range_affine {E κ : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (K : Submodule ℝ E) (T : E →L[ℝ] (κ → ℝ)) (c₀ : κ → ℝ)
    (hdisj : Disjoint {u : κ → ℝ | ∀ k, 0 < u k} (Set.range fun z : K ↦ c₀ + T z)) :
    ∃ α : κ → ℝ, (∀ k, 0 ≤ α k) ∧ α ≠ 0 ∧
      (∀ z : K, ∑ k, α k * T z k = 0) ∧ 0 ≤ -(∑ k, α k * c₀ k) := by
  classical
  let Ppos : Set (κ → ℝ) := {u | ∀ k, 0 < u k}
  let U : Set (κ → ℝ) := Set.range fun z : K ↦ c₀ + T z
  have hP_conv : Convex ℝ Ppos := fun _ hu _ hv _ _ ha hb hab k ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hv k
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu k)) (mul_nonneg hb (hv k).le)
  have hP_open : IsOpen Ppos := by
    have heq : Ppos = ⋂ k : κ, (fun u : κ → ℝ ↦ u k) ⁻¹' Ioi 0 := by ext u; simp [Ppos]
    rw [heq]; exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage (continuous_apply k)
  have hU_conv : Convex ℝ U := by
    intro _ ⟨z₁, hz₁⟩ _ ⟨z₂, hz₂⟩ a b _ _ hab
    refine ⟨a • z₁ + b • z₂, ?_⟩
    rw [← hz₁, ← hz₂]; ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul,
      map_add, map_smul]
    calc c₀ k + (a * T z₁ k + b * T z₂ k)
        = (a + b) * c₀ k + (a * T z₁ k + b * T z₂ k) := by rw [hab, one_mul]
      _ = a * (c₀ k + T z₁ k) + b * (c₀ k + T z₂ k) := by ring
  obtain ⟨φ, c, hφ_pos, hφ_U⟩ := geometric_hahn_banach_open hP_conv hP_open hU_conv hdisj
  let ones : κ → ℝ := fun _ ↦ 1
  have hones_pos : ones ∈ Ppos := fun _ ↦ zero_lt_one
  have hones_mem : ∀ {t : ℝ}, 0 < t → t • ones ∈ Ppos := fun ht k ↦ by simpa [ones] using ht
  have hφ_ones_np : φ ones ≤ 0 := by
    by_contra hlt; have hp : 0 < φ ones := not_le.1 hlt
    let t : ℝ := max 1 ((|c| + 1) / φ ones)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlt_c := hφ_pos (t • ones) (hones_mem ht_pos)
    rw [map_smul, smul_eq_mul] at hlt_c
    have hle := mul_le_mul_of_nonneg_right (le_max_right 1 ((|c| + 1) / φ ones)) hp.le
    rw [div_mul_cancel₀ _ hp.ne'] at hle; linarith [le_abs_self c]
  have hc_nn : 0 ≤ c := by
    by_contra hneg; have hcn : c < 0 := not_le.1 hneg
    rcases eq_or_lt_of_le hφ_ones_np with h0 | hlt0
    · linarith [hφ_pos ones hones_pos]
    · let s : ℝ := c / (2 * φ ones)
      have hs_pos : 0 < s := div_pos_of_neg_of_neg hcn (by linarith)
      have hlt_c := hφ_pos (s • ones) (hones_mem hs_pos)
      rw [map_smul, smul_eq_mul] at hlt_c
      have hval : s * φ ones = c / 2 := by
        dsimp [s]; rw [div_mul_eq_mul_div, mul_div_mul_right c 2 hlt0.ne]
      linarith
  let α : κ → ℝ := fun k ↦ - φ (Pi.single k 1)
  have hα_nn : ∀ k : κ, 0 ≤ α k := fun k ↦ by
    by_contra hneg; have hp : 0 < φ (Pi.single k 1) := by dsimp only [α] at hneg; linarith
    let t : ℝ := max 1 ((|c - φ ones| + 1) / φ (Pi.single k 1))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlt_c := hφ_pos (ones + t • Pi.single k 1) fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one, ones]; linarith [ht_pos]
      · simp [ones, hjk]
    rw [map_add, map_smul, smul_eq_mul] at hlt_c
    have hle := mul_le_mul_of_nonneg_right
      (le_max_right 1 ((|c - φ ones| + 1) / φ (Pi.single k 1))) hp.le
    rw [div_mul_cancel₀ _ hp.ne'] at hle; linarith [le_abs_self (c - φ ones)]
  have hφ_eval : ∀ w : κ → ℝ, φ w = -(∑ k, α k * w k) := fun w ↦ by
    conv_lhs => rw [show w = ∑ k : κ, w k • Pi.single k (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; simp only [map_smul, smul_eq_mul, α, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hφ0 : φ = 0 := ContinuousLinearMap.ext fun w ↦ by simp [hφ_eval w, h0]
    have hlt := hφ_pos ones hones_pos; have hle := hφ_U (c₀ + T (0 : K)) ⟨0, rfl⟩
    simp only [hφ0, zero_apply] at hlt hle; linarith
  have hker : ∀ z : K, ∑ k, α k * T z k = 0 := fun z ↦ by
    have hline : ∀ t : ℝ, c ≤ φ c₀ + t * φ (T z) := fun t ↦ by
      have hle := hφ_U (c₀ + T (t • z)) ⟨t • z, rfl⟩
      change c ≤ φ (c₀ + T (t • (z : E))) at hle
      rwa [T.map_smul, map_add, map_smul, smul_eq_mul] at hle
    have hφTz : φ (T z) = 0 := by
      by_contra hne
      have hle := hline ((c - 1 - φ c₀) / φ (T z)); rw [div_mul_cancel₀ _ hne] at hle; linarith
    linarith [hφ_eval (T z)]
  have h0 : c ≤ φ (c₀ + T (0 : K)) := hφ_U _ ⟨0, rfl⟩
  simp only [ZeroMemClass.coe_zero, map_zero, add_zero, hφ_eval c₀] at h0
  exact ⟨α, hα_nn, hα_ne, hker, by linarith⟩

private lemma surjective_pi_fderiv_of_linearIndependent {E ιEq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ιEq]
    (eqCon : ιEq → E → ℝ) (x : E)
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (eqCon i) x)) :
    Function.Surjective (ContinuousLinearMap.pi fun i : ιEq ↦ fderiv ℝ (eqCon i) x) := by
  classical
  cases nonempty_fintype ιEq
  let P_eq : NonlinearProgram E ιEq Empty := ⟨fun _ ↦ 0, eqCon, isEmptyElim⟩
  have hlicq : P_eq.HasLICQ x := by
    rw [P_eq.hasLICQ_iff]
    let e : ιEq ⊕ {j : Empty // P_eq.ineqCon j x = 0} ≃ ιEq := Equiv.sumEmpty _ _
    have hcomp : Sum.elim (fun i : ιEq ↦ fderiv ℝ (P_eq.eqCon i) x)
        (fun j : {j : Empty // P_eq.ineqCon j x = 0} ↦ fderiv ℝ (P_eq.ineqCon j.val) x) =
        (fun i : ιEq ↦ fderiv ℝ (eqCon i) x) ∘ e := by
      ext (i | ⟨j, _⟩) <;> [rfl; exact j.elim]
    rw [hcomp]; exact hEqIndep.comp e e.injective
  have hr := (P_eq.hasLICQ_iff_range_eq_top x).1 hlicq
  rw [LinearMap.range_eq_top] at hr
  intro y
  obtain ⟨u, hu⟩ := hr (Sum.elim y isEmptyElim)
  exact ⟨u, funext fun i ↦ congr_fun hu (Sum.inl i)⟩

private lemma exists_lift_of_linearIndependent_eqDeriv {E ιEq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    (eqCon : ιEq → E → ℝ) {x : E}
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (eqCon i) x))
    (L : StrongDual ℝ E) (hL_ker : ∀ z : E, (∀ i, fderiv ℝ (eqCon i) x z = 0) → L z = 0) :
    ∃ μ : ιEq → ℝ, L = ∑ i, μ i • fderiv ℝ (eqCon i) x := by
  classical
  have hsurj := surjective_pi_fderiv_of_linearIndependent eqCon x hEqIndep
  have hv_ex : ∀ i : ιEq, ∃ v : E, ∀ k : ιEq,
      fderiv ℝ (eqCon k) x v = if k = i then 1 else 0 := fun i ↦ by
    obtain ⟨v, hv⟩ := hsurj (Pi.single i (1 : ℝ))
    exact ⟨v, fun k ↦ by simpa [Pi.single_apply, eq_comm] using congr_fun hv k⟩
  choose v hv using hv_ex
  refine ⟨fun i ↦ L (v i), ContinuousLinearMap.ext fun w ↦ ?_⟩
  let z : E := w - ∑ i : ιEq, fderiv ℝ (eqCon i) x w • v i
  have hLz := hL_ker z fun k ↦ by
    simp only [z, map_sub, map_sum, map_smul, smul_eq_mul, hv, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  simp only [z, map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hLz
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [hLz]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sum_subtype_filter_eq {ι M : Type*} [AddCommMonoid M] [Fintype ι]
    (p : ι → Prop) [DecidablePred p] (f : {j : ι // p j} → M) (g : ι → M)
    (hg : ∀ j (hj : p j), g j = f ⟨j, hj⟩) (h0 : ∀ j, ¬ p j → g j = 0) :
    ∑ j : ι, g j = ∑ j : {j : ι // p j}, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have hinact : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ p j), g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_filter.1 hj).2
  rw [hinact, add_zero]
  exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.1 hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun j _ ↦ ⟨j.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.property⟩, rfl⟩)
    (fun j hj ↦ hg j (Finset.mem_filter.1 hj).2)

end SeparationAndSurjectivityHelpers

/-! ### 3. Parabolic Lift and Fritz-John Second-Order Necessary Conditions -/

section SecondOrderParabolicLift

private lemma second_deriv_comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {x v w : E} {φ : E → ℝ}
    (hγ_cd : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = x) (hγ_d1 : HasDerivAt γ v 0)
    (hγ_d2 : HasDerivAt (deriv γ) w 0) (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 2 (φ ∘ γ) 0 ∧ HasDerivAt (φ ∘ γ) (fderiv ℝ φ x v) 0 ∧
      HasDerivAt (deriv (φ ∘ γ)) (fderiv ℝ (fderiv ℝ φ) x v v + fderiv ℝ φ x w) 0 := by
  have hcomp_cd : ContDiffAt ℝ 2 (φ ∘ γ) 0 := (hγ0 ▸ hφ).comp 0 hγ_cd
  have hφ_d1 : HasFDerivAt φ (fderiv ℝ φ x) (γ 0) := by
    rw [hγ0]; exact (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp_d1 : HasDerivAt (φ ∘ γ) (fderiv ℝ φ x v) 0 := hφ_d1.comp_hasDerivAt 0 hγ_d1
  have hcont_γ : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by simpa [hγ0] using hγ_cd.continuousAt.tendsto
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (φ ∘ γ) t = fderiv ℝ φ (γ t) (deriv γ t) := by
    filter_upwards [hγ_cd.eventually (by norm_num),
      hcont_γ.eventually (hφ.eventually (by norm_num))] with t hγt hφt
    exact ((hφt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hγt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd_fderiv_φ : HasDerivAt (fun t ↦ fderiv ℝ φ (γ t)) (fderiv ℝ (fderiv ℝ φ) x v) 0 := by
    have hφ2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (γ 0) := by
      rw [hγ0]; exact hasFDerivAt_fderiv_contDiff2 hφ
    exact hφ2.comp_hasDerivAt 0 hγ_d1
  have hd_pair := hd_fderiv_φ.clm_apply hγ_d2
  have hcomp_d2 : HasDerivAt (deriv (φ ∘ γ))
      (fderiv ℝ (fderiv ℝ φ) x v v + fderiv ℝ φ x w) 0 := by
    refine hd_pair.congr_of_eventuallyEq hderiv_ev |>.congr_deriv ?_; rw [hγ_d1.deriv, hγ0]
  exact ⟨hcomp_cd, hcomp_d1, hcomp_d2⟩

private lemma eventually_gt_of_second_deriv_pos {ψ : ℝ → ℝ} {a : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t)
    (hd0 : deriv ψ 0 = 0) (hd2 : HasDerivAt (deriv ψ) a 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ 0 < ψ t := by
  have hslope : Tendsto (slope (deriv ψ) 0) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.1 hd2).mono_left (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  have hderiv_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv ψ t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds ha), self_mem_nhdsWithin] with t ht ht0
    have ht_pos : 0 < t := ht0; rw [slope_def_field, sub_zero, hd0, sub_zero] at ht
    exact (mul_pos ht ht_pos).trans_eq (div_mul_cancel₀ _ ht_pos.ne')
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hderiv_pos
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht ht0 ↦ ?_⟩
  have ht_pos : 0 < t := ht0
  have ht_lt : t < min r₁ r₂ := by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht
  have hs_lt : ∀ s ∈ Icc (0 : ℝ) t, dist s 0 < r₁ := fun s hs ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (ht_lt.trans_le (min_le_left _ _))
  obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) ht_pos
    (fun s hs ↦ (hb₁ (hs_lt s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hb₁ (hs_lt s (Ioo_subset_Icc_self hs))).hasDerivAt)
  have hc_pos : 0 < deriv ψ c := hb₂ ⟨hc.1, hc.2.trans (ht_lt.trans_le (min_le_right _ _))⟩
  have hdiv : 0 < (ψ t - ψ 0) / (t - 0) := by linarith
  linarith [(div_pos_iff_of_pos_right (by linarith)).1 hdiv]

private lemma eventually_lt_of_second_deriv_neg {ψ : ℝ → ℝ} {a : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t)
    (hd0 : deriv ψ 0 = 0) (hd2 : HasDerivAt (deriv ψ) a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t < ψ 0 := by
  have hderiv_ev : deriv (-ψ) = fun t ↦ -deriv ψ t := by ext t; exact deriv.fun_neg
  have hpos := eventually_gt_of_second_deriv_pos (hdiff.mono fun _ h ↦ h.neg)
    (by change deriv (fun t ↦ -ψ t) 0 = 0; rw [deriv.fun_neg, hd0, neg_zero])
    (by rw [hderiv_ev]; exact hd2.neg) (neg_pos.2 ha)
  exact hpos.mono fun t ht ↦ by change -ψ 0 < -ψ t at ht; linarith

private lemma eventually_lt_of_first_deriv_neg {ψ : ℝ → ℝ} {a : ℝ}
    (hder : HasDerivAt ψ a 0) (ha : a < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t < ψ 0 := by
  have hslope : Tendsto (slope ψ 0) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.1 hder).mono_left (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  filter_upwards [hslope.eventually (Iio_mem_nhds ha), self_mem_nhdsWithin] with t ht ht0
  have ht_pos : 0 < t := ht0; rw [slope_def_field, sub_zero] at ht
  have hmul := mul_neg_of_neg_of_pos ht ht_pos; rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul; linarith

/-- **Second-order equality-feasible parabolic curve in a Hilbert space**:
if `P.eqCon i` are $C^2$ at `x` with linearly independent Fréchet derivatives,
`∀ i, P.eqCon i x = 0`, `v` annihilates all `fderiv ℝ (P.eqCon i) x`, and `w₀` solves the
second-order tangent equation
`fderiv ℝ (P.eqCon i) x w₀ + fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v = 0`, then there exists a $C^2$
curve `γ : ℝ → E` at `0` with `γ 0 = x`, `HasDerivAt γ v 0`, `HasDerivAt (deriv γ) w₀ 0`, and
`∀ᶠ t in 𝓝 0, ∀ i, P.eqCon i (γ t) = 0`. -/
theorem exists_eqFeasible_secondOrder_contDiffAt_curve {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ιEq]
    (P : NonlinearProgram E ιEq ιIneq) {x v w₀ : E} (hx : ∀ i, P.eqCon i x = 0)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x))
    (hv : ∀ i, fderiv ℝ (P.eqCon i) x v = 0)
    (hw₀ : ∀ i, fderiv ℝ (P.eqCon i) x w₀ + fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v = 0) :
    ∃ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 ∧ γ 0 = x ∧ HasDerivAt γ v 0 ∧
      HasDerivAt (deriv γ) w₀ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, P.eqCon i (γ t) = 0 := by
  classical
  cases nonempty_fintype ιEq
  let DH : E →L[ℝ] (ιEq → ℝ) := ContinuousLinearMap.pi fun i ↦ fderiv ℝ (P.eqCon i) x
  let K : Submodule ℝ E := DH.ker; let Kperp : Submodule ℝ E := Kᗮ
  have : CompleteSpace K := DH.isClosed_ker.completeSpace_coe
  have : CompleteSpace Kperp := K.isClosed_orthogonal.completeSpace_coe
  let ι : Kperp →L[ℝ] E := Kperp.subtypeL
  let aff : ℝ × Kperp → E := fun p ↦ x + p.1 • v + ((1 / 2 : ℝ) * p.1 ^ 2) • w₀ + ι p.2
  let F : ℝ × Kperp → (ιEq → ℝ) := fun p i ↦ P.eqCon i (aff p)
  have haff0 : aff (0, 0) = x := by simp [aff]
  have haff_cd : ContDiffAt ℝ 2 aff (0, 0) :=
    ((contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add
      ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).smul contDiffAt_const)).add
      (ι.contDiff.comp contDiff_snd).contDiffAt
  have hF_cd : ContDiffAt ℝ 2 F (0, 0) :=
    contDiffAt_pi.2 fun i ↦ (haff0 ▸ hEq i).comp (0, 0) haff_cd
  let Daff : ℝ × Kperp →L[ℝ] E :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ Kperp) v) +
      ι.comp (ContinuousLinearMap.snd ℝ ℝ Kperp)
  have hDaff : HasFDerivAt aff Daff (0, 0) := by
    let p₀ : ℝ × Kperp := (0, 0)
    have hquad : HasFDerivAt (fun p : ℝ × Kperp ↦ ((1 / 2 : ℝ) * p.1 ^ 2) • w₀)
        (0 : ℝ × Kperp →L[ℝ] E) p₀ := by
      have hsq : HasFDerivAt (fun p : ℝ × Kperp ↦ (1 / 2 : ℝ) * p.1 ^ 2)
          (0 : ℝ × Kperp →L[ℝ] ℝ) p₀ := by
        simpa [p₀] using ((hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)).pow 2).const_mul (1 / 2 : ℝ)
      simpa using hsq.smul_const w₀
    have hlin : HasFDerivAt (fun p : ℝ × Kperp ↦ x + p.1 • v)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ Kperp) v) p₀ := by
      simpa only [zero_add] using (hasFDerivAt_const x p₀).fun_add
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)).smul_const v)
    convert (hlin.fun_add hquad).fun_add
      ((ι.comp (ContinuousLinearMap.snd ℝ ℝ Kperp)).hasFDerivAt) using 1
    · ext p; simp [aff]
    · simp [Daff]
  let DF : ℝ × Kperp →L[ℝ] (ιEq → ℝ) := DH.comp Daff
  have hDF : HasFDerivAt F DF (0, 0) := hasFDerivAt_pi.2 fun i ↦ by
    have hEi : HasFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) (aff (0, 0)) := by
      rw [haff0]; exact ((hEq i).differentiableAt (by norm_num)).hasFDerivAt
    exact hEi.comp (0, 0) hDaff
  have hsurj_DH := surjective_pi_fderiv_of_linearIndependent P.eqCon x hEqIndep
  let A₂ : Kperp →L[ℝ] (ιEq → ℝ) := fderiv ℝ F (0, 0) ∘L .inr ℝ ℝ Kperp
  have hA₂_eq : A₂ = DH ∘L ι := by ext u i; simp [A₂, hDF.fderiv, DF, Daff]
  have hker_bot : A₂.ker = ⊥ := by
    rw [hA₂_eq, Submodule.eq_bot_iff]; intro u hu
    have hu_bot : (u : E) ∈ K ⊓ Kperp := ⟨LinearMap.mem_ker.1 hu, u.property⟩
    rw [K.isCompl_orthogonal.inf_eq_bot, Submodule.mem_bot] at hu_bot; exact Subtype.ext hu_bot
  have hrange_top : A₂.range = ⊤ := by
    rw [hA₂_eq, LinearMap.range_eq_top]; intro y; obtain ⟨u, hu⟩ := hsurj_DH y
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_add⟩ :=
      Submodule.mem_sup.1 (by rw [K.isCompl_orthogonal.sup_eq_top]; trivial : u ∈ K ⊔ Kperp)
    have hu1_0 : DH u₁ = 0 := hu₁
    refine ⟨⟨u₂, hu₂⟩, by simpa [ι] using (by rw [← hu_add, map_add, hu1_0, zero_add] :
      DH u = DH u₂).symm.trans hu⟩
  have hinv : A₂.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective A₂ hker_bot hrange_top,
    ContinuousLinearEquiv.coe_ofBijective A₂ hker_bot hrange_top⟩
  have hn2 : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let z : ℝ → Kperp := hF_cd.implicitFunction hn2 hinv
  have hz_cd : ContDiffAt ℝ 2 z 0 := hF_cd.contDiffAt_implicitFunction hn2 hinv
  have hz0 : z 0 = 0 := hF_cd.implicitFunction_apply_self hn2 hinv
  have hF_ev : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, z t) = F (0, 0) :=
    hF_cd.eventually_apply_implicitFunction hn2 hinv
  have hdz0 : deriv z 0 = 0 := by
    rw [← fderiv_apply_one_eq_deriv,
      (hF_cd.hasStrictFDerivAt_implicitFunction hn2 hinv).hasFDerivAt.fderiv]
    simp [show (fderiv ℝ F (0, 0) ∘L .inl ℝ ℝ Kperp) 1 = 0 by
      rw [hDF.fderiv]; ext i; simp [DF, DH, Daff, hv i]]
  let γ : ℝ → E := fun t ↦ x + t • v + ((1 / 2 : ℝ) * t ^ 2) • w₀ + ι (z t)
  have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
    ((contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).smul contDiffAt_const)).add
      (ι.contDiff.contDiffAt.comp 0 hz_cd)
  have hγ0 : γ 0 = x := by simp [γ, hz0]
  have hγ_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv γ t = v + t • w₀ + ι (deriv z t) := by
    filter_upwards [(hz_cd.eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt (by norm_num)] with t hzt
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • w₀) (t • w₀) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).smul_const w₀
    exact ((h1.fun_add h2).fun_add (ι.hasFDerivAt.comp_hasDerivAt t hzt.hasDerivAt)).deriv
  have hγ_d1 : HasDerivAt γ v 0 := by
    have hd : deriv γ 0 = v := by
      rw [hγ_deriv_ev.self_of_nhds, zero_smul, add_zero, hdz0, map_zero, add_zero]
    rw [← hd]; exact (hγ_cd.differentiableAt (by norm_num)).hasDerivAt
  have hz_d2 : HasDerivAt (deriv z) (deriv (deriv z) 0) 0 :=
    (((hz_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))).hasDerivAt
  have hγ_d2_raw : HasDerivAt (deriv γ) (w₀ + ι (deriv (deriv z) 0)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ v + t • w₀) w₀ 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w₀).const_add v
    exact (h1.fun_add (ι.hasFDerivAt.comp_hasDerivAt 0 hz_d2)).congr_of_eventuallyEq hγ_deriv_ev
  have hFγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, P.eqCon i (γ t) = 0 := by
    filter_upwards [hF_ev] with t ht i
    have hti := congr_fun ht i; have hFx0 : F (0, 0) i = 0 := by simpa [F, aff] using hx i
    rw [hFx0] at hti; exact hti
  have hdz2_ker : ι (deriv (deriv z) 0) ∈ K := by
    rw [LinearMap.mem_ker]; ext i
    have hcomp_d2 := (second_deriv_comp_curve hγ_cd hγ0 hγ_d1 hγ_d2_raw (hEq i)).2.2
    have heq_ev : (P.eqCon i ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := hFγ_ev.mono fun t ht ↦ ht i
    have hd1_ev : deriv (P.eqCon i ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by simpa using heq_ev.deriv
    have heq0 := hcomp_d2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hd1_ev)
    change fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v +
      fderiv ℝ (P.eqCon i) x (w₀ + ι (deriv (deriv z) 0)) = 0 at heq0
    rw [map_add] at heq0; change fderiv ℝ (P.eqCon i) x (ι (deriv (deriv z) 0)) = 0
    linarith [hw₀ i]
  have hdz2_bot : ι (deriv (deriv z) 0) ∈ K ⊓ Kperp := ⟨hdz2_ker, (deriv (deriv z) 0).property⟩
  rw [K.isCompl_orthogonal.inf_eq_bot, Submodule.mem_bot] at hdz2_bot
  rw [hdz2_bot, add_zero] at hγ_d2_raw
  exact ⟨γ, hγ_cd, hγ0, hγ_d1, hγ_d2_raw, hFγ_ev⟩

private lemma eventually_feasible_along_parabolic_curve {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x v w₀ : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x))
    (hv : v ∈ P.criticalCone x)
    (hw₀_eq : ∀ i, fderiv ℝ (P.eqCon i) x w₀ + fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v = 0)
    (hw₀_ineq : ∀ j ∈ P.activeSet x, fderiv ℝ (P.ineqCon j) x v = 0 →
      0 < fderiv ℝ (P.ineqCon j) x w₀ + fderiv ℝ (fderiv ℝ (P.ineqCon j)) x v v) :
    ∃ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 ∧ γ 0 = x ∧ HasDerivAt γ v 0 ∧
      HasDerivAt (deriv γ) w₀ 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ P.feasibleSet := by
  obtain ⟨γ, hγ_cd, hγ0, hγ_d1, hγ_d2, hγ_eq⟩ :=
    P.exists_eqFeasible_secondOrder_contDiffAt_curve hx.1 hEq hEqIndep hv.2.1 hw₀_eq
  have hineq_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : ιIneq, 0 ≤ P.ineqCon j (γ t) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet x
      · obtain ⟨hcomp_cd, hcomp_d1, hcomp_d2⟩ :=
          second_deriv_comp_curve hγ_cd hγ0 hγ_d1 hγ_d2 (hIneq j)
        rcases eq_or_lt_of_le (hv.2.2 j hj) with h0 | hpos
        · have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (P.ineqCon j ∘ γ) t :=
            (hcomp_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
          have hgt := eventually_gt_of_second_deriv_pos hdiff_ev
            (by rw [hcomp_d1.deriv, ← h0]) hcomp_d2 (by linarith [hw₀_ineq j hj h0.symm])
          refine hgt.mono fun t ht ↦ ?_
          change P.ineqCon j (γ 0) < P.ineqCon j (γ t) at ht
          rw [hγ0, (P.mem_activeSet_iff).1 hj] at ht; exact ht.le
        · have hlt := eventually_lt_of_first_deriv_neg hcomp_d1.neg (neg_lt_zero.2 hpos)
          refine hlt.mono fun t ht ↦ ?_
          change -(P.ineqCon j (γ t)) < -(P.ineqCon j (γ 0)) at ht
          rw [hγ0, (P.mem_activeSet_iff).1 hj] at ht; linarith
      · have hcont : Tendsto (fun t ↦ P.ineqCon j (γ t)) (𝓝 (0 : ℝ)) (𝓝 (P.ineqCon j x)) :=
          (hIneq j).continuousAt.tendsto.comp (by simpa [hγ0] using hγ_cd.continuousAt.tendsto)
        exact nhdsWithin_le_nhds
          ((hcont.eventually (Ioi_mem_nhds (hx.ineqCon_pos_of_not_mem_activeSet hj))).mono
            fun _ h ↦ h.le)
  refine ⟨γ, hγ_cd, hγ0, hγ_d1, hγ_d2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hγ_eq, hineq_ev] with t htEq htIneq
  exact ⟨htEq, htIneq⟩

end SecondOrderParabolicLift

section SecondOrderFritzJohnNormalization
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma fritzJohn_secondOrder_of_dependent_eq
    (P : NonlinearProgram E ιEq ιIneq) {x v : E} (hx : P.IsFeasible x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hdep : ¬ LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ),
      P.IsFritzJohnPoint x yObj yEq yIneq ∧ 0 ≤ P.fritzJohnSecondDeriv x yObj yEq yIneq v v := by
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨c, hcsum, i₀, hi₀⟩ := hdep
  have hsing : P.IsSingularMultiplier x c 0 :=
    ⟨hx, fun h0 ↦ hi₀ (congr_fun (congr_arg Prod.fst h0) i₀), fun _ ↦ le_rfl,
      fun _ ↦ zero_mul _, by simpa using hcsum⟩
  let s : ℝ := (∑ i, |c i|) + (∑ _ : ιIneq, (0 : ℝ))
  let yEq : ιEq → ℝ := fun i ↦ c i / s
  have hfj_pos : P.IsFritzJohnPoint x 0 yEq 0 := by
    simpa [s, yEq, zero_div] using hsing.toFritzJohn
  have hfj_neg : P.IsFritzJohnPoint x 0 (-yEq) 0 := ⟨hx, le_rfl, fun _ ↦ le_rfl,
    by simpa only [Pi.neg_apply, abs_neg] using hfj_pos.sum_eq_one, fun _ ↦ zero_mul _, by
      have hs := hfj_pos.stationarity
      simp only [zero_smul, zero_sub, Pi.zero_apply, Finset.sum_const_zero, sub_zero,
        neg_eq_zero] at hs ⊢
      simpa only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_eq_zero] using hs⟩
  rcases le_total 0 (P.fritzJohnSecondDeriv x 0 yEq 0 v v) with hge | hle
  · exact ⟨0, yEq, 0, hfj_pos, hge⟩
  · refine ⟨0, -yEq, 0, hfj_neg, ?_⟩
    rw [P.fritzJohnSecondDeriv_eq_sub 0 (-yEq) 0 hf hEq hIneq]
    have hpos_eq := P.fritzJohnSecondDeriv_eq_sub 0 yEq 0 hf hEq hIneq
    have hneg_val : ((0 : ℝ) • fderiv ℝ (fderiv ℝ P.obj) x -
        (∑ i, (-yEq) i • fderiv ℝ (fderiv ℝ (P.eqCon i)) x) -
        (∑ j, (0 : ιIneq → ℝ) j • fderiv ℝ (fderiv ℝ (P.ineqCon j)) x)) v v =
        -(P.fritzJohnSecondDeriv x 0 yEq 0 v v) := by
      rw [hpos_eq]; simp [Pi.neg_apply]
    rw [hneg_val]; linarith

private lemma normalize_fritzJohn_secondOrder (P : NonlinearProgram E ιEq ιIneq) {x v : E}
    (hx : P.IsFeasible x) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    {yObjRaw : ℝ} {yEqRaw : ιEq → ℝ} {lamRaw : ιIneq → ℝ}
    (hyObj_nn : 0 ≤ yObjRaw) (hlam_nn : ∀ j, 0 ≤ lamRaw j)
    (hne : yObjRaw ≠ 0 ∨ lamRaw ≠ 0) (hcomp : ∀ j, lamRaw j * P.ineqCon j x = 0)
    (hstat : yObjRaw • fderiv ℝ P.obj x - (∑ i, yEqRaw i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, lamRaw j • fderiv ℝ (P.ineqCon j) x) = 0)
    (hsec : 0 ≤ P.fritzJohnSecondDeriv x yObjRaw yEqRaw lamRaw v v) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ),
      P.IsFritzJohnPoint x yObj yEq yIneq ∧ 0 ≤ P.fritzJohnSecondDeriv x yObj yEq yIneq v v := by
  let s : ℝ := yObjRaw + (∑ i, |yEqRaw i|) + (∑ j, lamRaw j)
  have hs_pos : 0 < s := by
    have hnn1 : 0 ≤ ∑ i : ιEq, |yEqRaw i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hnn2 : 0 ≤ ∑ j : ιIneq, lamRaw j := Finset.sum_nonneg fun j _ ↦ hlam_nn j
    by_contra hle
    have hs0 : s = 0 := le_antisymm (not_lt.1 hle) (add_nonneg (add_nonneg hyObj_nn hnn1) hnn2)
    rcases hne with hy0 | hlam_ne
    · exact hy0 (by linarith)
    · exact hlam_ne (funext fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hlam_nn k).1 (by linarith) j
          (Finset.mem_univ j))
  let yObj : ℝ := yObjRaw / s; let yEq : ιEq → ℝ := fun i ↦ yEqRaw i / s
  let yIneq : ιIneq → ℝ := fun j ↦ lamRaw j / s
  refine ⟨yObj, yEq, yIneq, ⟨hx, div_nonneg hyObj_nn hs_pos.le,
      fun j ↦ div_nonneg (hlam_nn j) hs_pos.le, ?_,
      fun j ↦ by rw [div_mul_eq_mul_div, hcomp j, zero_div], ?_⟩, ?_⟩
  · have habs : ∑ i : ιEq, |yEq i| = (∑ i : ιEq, |yEqRaw i|) / s := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [yEq, abs_div, abs_of_pos hs_pos]
    rw [habs, ← Finset.sum_div, ← add_div, ← add_div, div_self hs_pos.ne']
  · have hs_stat := congr_arg (s⁻¹ • ·) hstat
    simp only [smul_sub, Finset.smul_sum, smul_smul, smul_zero] at hs_stat
    simpa only [yObj, yEq, yIneq, div_eq_inv_mul] using hs_stat
  · rw [P.fritzJohnSecondDeriv_eq_sub yObj yEq yIneq hf hEq hIneq]
    rw [P.fritzJohnSecondDeriv_eq_sub yObjRaw yEqRaw lamRaw hf hEq hIneq] at hsec
    have hscale : (yObj • fderiv ℝ (fderiv ℝ P.obj) x -
        (∑ i, yEq i • fderiv ℝ (fderiv ℝ (P.eqCon i)) x) -
        (∑ j, yIneq j • fderiv ℝ (fderiv ℝ (P.ineqCon j)) x)) v v =
        s⁻¹ * ((yObjRaw • fderiv ℝ (fderiv ℝ P.obj) x -
          (∑ i, yEqRaw i • fderiv ℝ (fderiv ℝ (P.eqCon i)) x) -
          (∑ j, lamRaw j • fderiv ℝ (fderiv ℝ (P.ineqCon j)) x)) v v) := by
      simp only [yObj, yEq, yIneq, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_eq_mul, div_eq_inv_mul]
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      exact congr_arg₂ (· - ·) (congr_arg₂ (· - ·) (by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hscale]; exact mul_nonneg (inv_pos.2 hs_pos).le hsec

end SecondOrderFritzJohnNormalization

section SecondOrderFritzJohnNecessity
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma fritzJohn_secondOrder_of_independent_eq
    (P : NonlinearProgram E ιEq ιIneq) {x v : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x))
    (hv : v ∈ P.criticalCone x) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ),
      P.IsFritzJohnPoint x yObj yEq yIneq ∧ 0 ≤ P.fritzJohnSecondDeriv x yObj yEq yIneq v v := by
  classical
  let DH : E →L[ℝ] (ιEq → ℝ) := ContinuousLinearMap.pi fun i ↦ fderiv ℝ (P.eqCon i) x
  obtain ⟨wBase, hwBase⟩ :=
    surjective_pi_fderiv_of_linearIndependent P.eqCon x hEqIndep
      (-fun i ↦ fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v)
  have hwBase_eq : ∀ i : ιEq,
      fderiv ℝ (P.eqCon i) x wBase + fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v = 0 := fun i ↦ by
    have := congr_fun hwBase i; simp only [Pi.neg_apply, ContinuousLinearMap.pi_apply] at this
    linarith
  let J₀ := {j : ιIneq // j ∈ P.activeSet x ∧ fderiv ℝ (P.ineqCon j) x v = 0}
  let κ := Unit ⊕ J₀; let K : Submodule ℝ E := DH.ker
  let T : E →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun k : κ ↦ match k with
    | Sum.inl () => -fderiv ℝ P.obj x | Sum.inr j => fderiv ℝ (P.ineqCon j.val) x
  let c₀ : κ → ℝ := fun k ↦ match k with
    | Sum.inl () => -(fderiv ℝ P.obj x wBase + fderiv ℝ (fderiv ℝ P.obj) x v v)
    | Sum.inr j => fderiv ℝ (P.ineqCon j.val) x wBase + fderiv ℝ (fderiv ℝ (P.ineqCon j.val)) x v v
  have hdisj : Disjoint {u : κ → ℝ | ∀ k, 0 < u k} (Set.range fun z : K ↦ c₀ + T z) := by
    rw [Set.disjoint_left]; rintro u hu ⟨z, hzu⟩
    let w₀ : E := wBase + z.val
    have hw₀_eq : ∀ i, fderiv ℝ (P.eqCon i) x w₀ + fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v = 0 :=
      fun i ↦ by
        have hz_i : fderiv ℝ (P.eqCon i) x z.val = 0 := congr_fun z.property i
        rw [map_add, hz_i, add_zero]; exact hwBase_eq i
    have hw₀_ineq : ∀ j ∈ P.activeSet x, fderiv ℝ (P.ineqCon j) x v = 0 →
        0 < fderiv ℝ (P.ineqCon j) x w₀ + fderiv ℝ (fderiv ℝ (P.ineqCon j)) x v v :=
      fun j hj hj0 ↦ by
        have h1 := hu (Sum.inr ⟨j, hj, hj0⟩); rw [← hzu] at h1
        simp only [Pi.add_apply, c₀, T, ContinuousLinearMap.pi_apply] at h1; rw [map_add]; linarith
    obtain ⟨γ, hγ_cd, hγ0, hγ_d1, hγ_d2, hγ_feas⟩ :=
      eventually_feasible_along_parabolic_curve P hx hEq hIneq hEqIndep hv hw₀_eq hw₀_ineq
    obtain ⟨hobj_cd, hobj_d1, hobj_d2⟩ := second_deriv_comp_curve hγ_cd hγ0 hγ_d1 hγ_d2 hf
    have hobj_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (P.obj ∘ γ) t < (P.obj ∘ γ) 0 := by
      rcases lt_or_eq_of_le hv.1 with hv_neg | hv_zero
      · exact eventually_lt_of_first_deriv_neg hobj_d1 hv_neg
      · have hobj_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (P.obj ∘ γ) t :=
          (hobj_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
        have hobj_d2_neg : fderiv ℝ (fderiv ℝ P.obj) x v v + fderiv ℝ P.obj x w₀ < 0 := by
          have h1 := hu (Sum.inl ()); rw [← hzu] at h1
          simp only [Pi.add_apply, c₀, T, ContinuousLinearMap.pi_apply, neg_apply] at h1
          rw [map_add]; linarith
        exact eventually_lt_of_second_deriv_neg hobj_diff_ev
          (by rw [hobj_d1.deriv, hv_zero]) hobj_d2 hobj_d2_neg
    have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by simpa [hγ0] using hγ_cd.continuousAt.tendsto
    have hcont : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[P.feasibleSet] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ_tend.mono_left nhdsWithin_le_nhds, hγ_feas⟩
    obtain ⟨t, hlt, hle⟩ := (hobj_lt.and (hcont.eventually hmin)).exists
    change P.obj (γ t) < P.obj (γ 0) at hlt; rw [hγ0] at hlt; exact not_le_of_gt hlt hle
  obtain ⟨α, hα_nn, hα_ne, hα_ker, hα_c₀⟩ :=
    exists_nonneg_dual_disjoint_range_affine K T c₀ hdisj
  let yObjRaw : ℝ := α (Sum.inl ())
  let lamRaw : ιIneq → ℝ := fun j ↦
    if hj : j ∈ P.activeSet x ∧ fderiv ℝ (P.ineqCon j) x v = 0 then α (Sum.inr ⟨j, hj⟩) else 0
  have hyObj_nn : 0 ≤ yObjRaw := hα_nn (Sum.inl ())
  have hlam_nn : ∀ j, 0 ≤ lamRaw j := fun j ↦ by
    dsimp only [lamRaw]; split_ifs with hj <;> [exact hα_nn _; exact le_rfl]
  have hlam_comp : ∀ j, lamRaw j * P.ineqCon j x = 0 := fun j ↦ by
    dsimp only [lamRaw]; split_ifs with hj <;> [rw [(P.mem_activeSet_iff).1 hj.1, mul_zero];
      rw [zero_mul]]
  have hne : yObjRaw ≠ 0 ∨ lamRaw ≠ 0 := by
    by_cases hy0 : yObjRaw = 0
    · right; intro hlam0; apply hα_ne; ext (⟨⟩ | j)
      · exact hy0
      · have hj := congr_fun hlam0 j.val; dsimp only [lamRaw] at hj
        split_ifs at hj with h
        · exact hj
        · exact absurd j.property h
    · exact Or.inl hy0
  have hsum_lam : ∀ (m : ιIneq → ℝ), (∑ j : ιIneq, lamRaw j * m j) =
      ∑ j : J₀, α (Sum.inr j) * m j.val := fun m ↦
    sum_subtype_filter_eq (fun j ↦ j ∈ P.activeSet x ∧ fderiv ℝ (P.ineqCon j) x v = 0)
      (fun j ↦ α (Sum.inr j) * m j.val) (fun j ↦ lamRaw j * m j)
      (fun j hj ↦ by dsimp only [lamRaw]; split_ifs; rfl)
      (fun j hj ↦ by dsimp only [lamRaw]; split_ifs; exact zero_mul _)
  let L : StrongDual ℝ E :=
    yObjRaw • fderiv ℝ P.obj x - ∑ j : ιIneq, lamRaw j • fderiv ℝ (P.ineqCon j) x
  have hL_ker : ∀ z : E, (∀ i, fderiv ℝ (P.eqCon i) x z = 0) → L z = 0 := fun z hz ↦ by
    have hk := hα_ker ⟨z, funext hz⟩
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at hk
    simp only [T, ContinuousLinearMap.pi_apply, neg_apply, PUnit.default_eq_unit] at hk
    have hL_ev : L z = yObjRaw * fderiv ℝ P.obj x z -
        ∑ j : J₀, α (Sum.inr j) * fderiv ℝ (P.ineqCon j.val) x z := by
      simp only [L, sub_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, hsum_lam]
    linarith
  obtain ⟨yEqRaw, hL_eq⟩ := exists_lift_of_linearIndependent_eqDeriv P.eqCon hEqIndep L hL_ker
  have hL_wBase : L wBase = -(∑ i, yEqRaw i * fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v) := by
    have hL1 := congr_arg (fun Φ : StrongDual ℝ E ↦ Φ wBase) hL_eq
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at hL1
    rw [hL1, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : fderiv ℝ (P.eqCon i) x wBase = -fderiv ℝ (fderiv ℝ (P.eqCon i)) x v v := by
      linarith [hwBase_eq i]
    rw [hi, mul_neg]
  have hsec_raw : 0 ≤ P.fritzJohnSecondDeriv x yObjRaw yEqRaw lamRaw v v := by
    rw [P.fritzJohnSecondDeriv_eq_sub yObjRaw yEqRaw lamRaw hf hEq hIneq]
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hLw : L wBase = yObjRaw * fderiv ℝ P.obj x wBase -
        ∑ j : J₀, α (Sum.inr j) * fderiv ℝ (P.ineqCon j.val) x wBase := by
      simp only [L, sub_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, hsum_lam]
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at hα_c₀
    simp only [c₀, PUnit.default_eq_unit, mul_neg, mul_add, Finset.sum_add_distrib] at hα_c₀
    rw [hsum_lam]; linarith
  have hstat_raw : yObjRaw • fderiv ℝ P.obj x - (∑ i, yEqRaw i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, lamRaw j • fderiv ℝ (P.ineqCon j) x) = 0 := by
    rw [sub_right_comm]; change L - ∑ i, yEqRaw i • fderiv ℝ (P.eqCon i) x = 0; rw [hL_eq, sub_self]
  exact normalize_fritzJohn_secondOrder P hx hf hEq hIneq hyObj_nn hlam_nn hne hlam_comp
    hstat_raw hsec_raw

/-- **Bonnans–Shapiro Fritz-John second-order necessary optimality condition without constraint
qualification**: for a $C^2$ local minimizer `x` of `P.obj` on `P.feasibleSet` in a real Hilbert
space `E` with finitely many constraints, every critical direction `v ∈ P.criticalCone x` admits
normalized Fritz-John multipliers `(yObj, yEq, yIneq)` satisfying
`0 ≤ P.fritzJohnSecondDeriv x yObj yEq yIneq v v`. -/
theorem exists_isFritzJohnPoint_secondOrder_of_isLocalMinOn
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    {v : E} (hv : v ∈ P.criticalCone x) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ),
      P.IsFritzJohnPoint x yObj yEq yIneq ∧ 0 ≤ P.fritzJohnSecondDeriv x yObj yEq yIneq v v := by
  by_cases hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
  · exact fritzJohn_secondOrder_of_independent_eq P hx hmin hf hEq hIneq hEqIndep hv
  · exact fritzJohn_secondOrder_of_dependent_eq P hx hf hEq hIneq hEqIndep

/-- **First-order Fritz-John necessity without constraint qualification**: at any $C^2$ local
minimizer `x` of `P.obj` on `P.feasibleSet` in a real Hilbert space, there exist normalized
Fritz-John multipliers `(yObj, yEq, yIneq)`. -/
theorem exists_isFritzJohnPoint_of_isLocalMinOn
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ), P.IsFritzJohnPoint x yObj yEq yIneq := by
  obtain ⟨yObj, yEq, yIneq, hfj, _⟩ :=
    P.exists_isFritzJohnPoint_secondOrder_of_isLocalMinOn hx hmin hf hEq hIneq
      (P.zero_mem_criticalCone x)
  exact ⟨yObj, yEq, yIneq, hfj⟩

/-- **Directional second-order KKT necessity under MFCQ**: at a $C^2$ local minimizer `x`
satisfying `P.HasMFCQ x` in a real Hilbert space, for every `v ∈ P.criticalCone x` there exists a
direction-dependent KKT multiplier pair `(μ, lam)` such that
`0 ≤ P.lagrangianSecondDeriv x μ lam v v`. -/
theorem exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasMFCQ
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hmfcq : P.HasMFCQ x) {v : E} (hv : v ∈ P.criticalCone x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      P.IsKKTPoint x μ lam ∧ 0 ≤ P.lagrangianSecondDeriv x μ lam v v := by
  obtain ⟨yObj, yEq, yIneq, hfj, hsec⟩ :=
    P.exists_isFritzJohnPoint_secondOrder_of_isLocalMinOn hx hmin hf hEq hIneq hv
  have hy_pos : 0 < yObj := hfj.yObj_pos_of_hasMFCQ hmfcq
  refine ⟨fun i ↦ yEq i / yObj, fun j ↦ yIneq j / yObj, hfj.toKKT_of_hasMFCQ hmfcq, ?_⟩
  rw [P.fritzJohnSecondDeriv_div_eq_lagrangianSecondDeriv hy_pos.ne' yEq yIneq hf hEq hIneq]
  exact mul_nonneg (inv_pos.2 hy_pos).le hsec

end SecondOrderFritzJohnNecessity

section EuclideanSecondOrderFritzJohn
variable {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]

/-- **Matrix-form Fritz-John second-order necessity without constraint qualification**:
on `EuclideanSpace ℝ ι`, every critical direction `v` admits Fritz-John multipliers making
`vᵀ (fritzJohnHessianMatrix x yObj yEq yIneq) v ≥ 0`. -/
theorem exists_isFritzJohnPoint_secondOrder_matrix_of_isLocalMinOn
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) {v : ι → ℝ}
    (hv : WithLp.toLp 2 v ∈ P.criticalCone x) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ),
      P.IsFritzJohnPoint x yObj yEq yIneq ∧
        0 ≤ v ⬝ᵥ (P.fritzJohnHessianMatrix x yObj yEq yIneq *ᵥ v) := by
  obtain ⟨yObj, yEq, yIneq, hfj, hsec⟩ :=
    P.exists_isFritzJohnPoint_secondOrder_of_isLocalMinOn hx hmin hf hEq hIneq hv
  refine ⟨yObj, yEq, yIneq, hfj, ?_⟩
  simpa [P.fritzJohnSecondDeriv_eq_dotProduct_mulVec] using hsec

/-- **Matrix-form directional KKT second-order necessity under MFCQ**: on `EuclideanSpace ℝ ι`,
under `P.HasMFCQ x`, every critical direction `v` admits a KKT multiplier `(μ, lam)` making
`vᵀ (lagrangianHessianMatrix x μ lam) v ≥ 0`. -/
theorem exists_isKKTPoint_secondOrder_matrix_of_isLocalMinOn_hasMFCQ
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hmfcq : P.HasMFCQ x) {v : ι → ℝ}
    (hv : WithLp.toLp 2 v ∈ P.criticalCone x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      P.IsKKTPoint x μ lam ∧ 0 ≤ v ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ v) := by
  obtain ⟨μ, lam, hkkt, hsec⟩ :=
    P.exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasMFCQ hx hmin hf hEq hIneq hmfcq hv
  refine ⟨μ, lam, hkkt, ?_⟩
  simpa [P.lagrangianSecondDeriv_eq_dotProduct_mulVec] using hsec

end EuclideanSecondOrderFritzJohn

end NonlinearProgram

/-! ### 4. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

private lemma fderiv2_add_const_mul_sq (c : ℝ) (x : R2) :
    fderiv ℝ (fderiv ℝ (fun y : R2 ↦ y 0 + c * (y 1) ^ 2)) x =
      c • (((2 : ℝ) • proj2 1).smulRight (proj2 1)) := by
  have hfun : fderiv ℝ (fun y : R2 ↦ y 0 + c * (y 1) ^ 2) =
      fun y : R2 ↦ proj2 0 + (2 * c * y 1) • proj2 1 := funext fun y ↦ by
    have hfd : HasFDerivAt (fun z : R2 ↦ z 0 + c * (z 1) ^ 2)
        (proj2 0 + c • ((2 * y 1) • proj2 1)) y :=
      (proj2 0).hasFDerivAt.fun_add ((hasFDerivAt_coord_sq 1 y).const_mul c)
    rw [hfd.fderiv, smul_smul]; congr 2; ring
  have h1 : HasFDerivAt (fun y : R2 ↦ 2 * c * y 1) ((2 * c) • proj2 1) x := by
    simpa [mul_assoc] using (proj2 1).hasFDerivAt.const_mul (2 * c)
  rw [hfun, ((hasFDerivAt_const (proj2 0) x).fun_add (h1.smul_const (proj2 1))).fderiv, zero_add]
  ext u w; simp; ring

/-- **Abnormal Fritz-John second-order witness on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ y_0 + y_1^2 \mid -y_0^2 \ge 0 \}$ at $x = (0, 0)$, LICQ and MFCQ fail, no KKT
multipliers exist, $v = (-1, 0) \neq 0$ lies in `P.criticalCone x`, and the unique normalized
Fritz-John multiplier $(y_{\mathrm{obj}} = 0,\, y_{\mathrm{ineq}, 0} = 1)$ satisfies
`0 < P.fritzJohnSecondDeriv x 0 Fin.elim0 yIneq v v`. -/
theorem exists_abnormal_fritzJohn_secondOrder_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 1))
      (x v : EuclideanSpace ℝ (Fin 2)) (yIneq : Fin 1 → ℝ),
      P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x ∧ ¬ P.HasMFCQ x ∧
      (∀ μ lam, ¬ P.IsKKTPoint x μ lam) ∧ v ≠ 0 ∧ v ∈ P.criticalCone x ∧
      P.IsFritzJohnPoint x 0 Fin.elim0 yIneq ∧
      0 < P.fritzJohnSecondDeriv x 0 Fin.elim0 yIneq v v := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 1) :=
    ⟨fun y ↦ y 0 + (y 1) ^ 2, Fin.elim0, fun _ y ↦ -(y 0) ^ 2⟩
  let x : R2 := 0; let v : R2 := -e0; let yIneq : Fin 1 → ℝ := fun _ ↦ 1
  have hobj_cd : ContDiff ℝ 2 P.obj := (proj2 0).contDiff.add ((proj2 1).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ ((proj2 0).contDiff.pow 2).neg
  have hfeas : P.IsFeasible x := ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [P, x]⟩
  have hmin : IsMinOn P.obj P.feasibleSet x := fun y hy ↦ by
    have hy0 : y 0 = 0 := by have hsq : 0 ≤ -(y 0) ^ 2 := hy.2 0; nlinarith [sq_nonneg (y 0)]
    change x 0 + (x 1) ^ 2 ≤ y 0 + (y 1) ^ 2
    have hx0 : x 0 + (x 1) ^ 2 = 0 := by simp [x]
    rw [hx0, hy0, zero_add]; exact sq_nonneg (y 1)
  have hf0 : fderiv ℝ P.obj x = proj2 0 := by
    simpa [P, x] using ((proj2 0).hasFDerivAt.fun_add (hasFDerivAt_coord_sq 1 x)).fderiv
  have hg0 : fderiv ℝ (P.ineqCon 0) x = 0 := by
    simpa [P, x] using (hasFDerivAt_coord_sq 0 x).fun_neg.fderiv
  have hnot_mfcq : ¬ P.HasMFCQ x := by
    rintro ⟨-, d, -, hd⟩; have h0 := hd 0 (by simp [P, x]); rw [hg0, zero_apply] at h0
    exact lt_irrefl 0 h0
  have hno_kkt : ∀ μ lam, ¬ P.IsKKTPoint x μ lam := fun μ lam hkkt ↦ by
    have h1 := congr_arg (fun L ↦ L e0) hkkt.stationarity
    simp [hf0, hg0, e0] at h1
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have : (-1 : ℝ) = 0 := by simpa [v, e0] using congr_arg (fun u : R2 ↦ u 0) h0
    norm_num at this
  have hv_crit : v ∈ P.criticalCone x := ⟨by rw [hf0]; norm_num [v, proj2_apply, e0],
    fun i ↦ Fin.elim0 i, fun j _ ↦ by
      have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [hg0]⟩
  have hfj : P.IsFritzJohnPoint x 0 Fin.elim0 yIneq :=
    ⟨hfeas, le_rfl, fun _ ↦ zero_le_one, by simp [yIneq], fun _ ↦ by simp [P, x], by simp [hg0]⟩
  have hsec_pos : 0 < P.fritzJohnSecondDeriv x 0 Fin.elim0 yIneq v v := by
    rw [P.fritzJohnSecondDeriv_eq_sub 0 Fin.elim0 yIneq hobj_cd.contDiffAt (fun i ↦ Fin.elim0 i)
      (fun j ↦ (hineq_cd j).contDiffAt)]
    have hg2 : fderiv ℝ (fderiv ℝ (P.ineqCon 0)) x =
        -(((2 : ℝ) • proj2 0).smulRight (proj2 0)) := by
      have heq : fderiv ℝ (P.ineqCon 0) = fun y : R2 ↦ -((2 * y 0) • proj2 0) :=
        funext fun y ↦ (hasFDerivAt_coord_sq 0 y).fun_neg.fderiv
      change fderiv ℝ (fderiv ℝ (P.ineqCon 0)) x = _
      rw [heq]
      exact ((((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 0)).fun_neg).fderiv
    simp [yIneq, hg2, v, e0]
  exact ⟨P, x, v, yIneq, hfeas, hmin, hnot_mfcq, hno_kkt, hv_ne, hv_crit, hfj, hsec_pos⟩

/-- **Multi-multiplier MFCQ witness on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ y_0 + y_1^2 \mid y_0 + 2 y_1^2 \ge 0,\ y_0 - 2 y_1^2 \ge 0 \}$ at $x = (0, 0)$,
MFCQ holds while LICQ fails, the KKT multiplier set is the compact convex segment between the
two extreme points `(Fin.elim0, ![1, 0])` and `(Fin.elim0, ![0, 1])` (satisfying Krein–Milman),
and along the critical direction $v = (0, 1)$, the first extreme multiplier has negative Lagrangian
curvature while the second has positive curvature. -/
theorem exists_hasMFCQ_multi_multiplier_kkt_secondOrder_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x v : EuclideanSpace ℝ (Fin 2)) (lam₀ lam₁ : Fin 2 → ℝ),
      P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x ∧ P.HasMFCQ x ∧ ¬ P.HasLICQ x ∧
      Bornology.IsBounded (P.kktMultiplierSet x) ∧
      (Fin.elim0, lam₀) ∈ (P.kktMultiplierSet x).extremePoints ℝ ∧
      (Fin.elim0, lam₁) ∈ (P.kktMultiplierSet x).extremePoints ℝ ∧
      lam₀ ≠ lam₁ ∧
      convexHull ℝ ((P.kktMultiplierSet x).extremePoints ℝ) = P.kktMultiplierSet x ∧
      v ∈ P.criticalCone x ∧
      P.lagrangianSecondDeriv x Fin.elim0 lam₀ v v < 0 ∧
      0 < P.lagrangianSecondDeriv x Fin.elim0 lam₁ v v := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0 + (y 1) ^ 2, Fin.elim0,
      fun j y ↦ if j = 0 then y 0 + 2 * (y 1) ^ 2 else y 0 - 2 * (y 1) ^ 2⟩
  let x : R2 := 0; let v : R2 := e1
  let lam₀ : Fin 2 → ℝ := ![1, 0]; let lam₁ : Fin 2 → ℝ := ![0, 1]
  have hobj_cd : ContDiff ℝ 2 P.obj := (proj2 0).contDiff.add ((proj2 1).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 2, ContDiff ℝ 2 (P.ineqCon j) := fun j ↦ by
    fin_cases j
    · exact (proj2 0).contDiff.add (contDiff_const.mul ((proj2 1).contDiff.pow 2))
    · exact (proj2 0).contDiff.sub (contDiff_const.mul ((proj2 1).contDiff.pow 2))
  have hfeas : P.IsFeasible x := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P, x]⟩
  have hmin : IsMinOn P.obj P.feasibleSet x := fun y hy ↦ by
    have h1 : 0 ≤ y 0 - 2 * (y 1) ^ 2 := by simpa [P] using hy.2 1
    change x 0 + (x 1) ^ 2 ≤ y 0 + (y 1) ^ 2
    rw [show x 0 + (x 1) ^ 2 = 0 by simp [x]]; linarith [sq_nonneg (y 1)]
  have hf0 : fderiv ℝ P.obj x = proj2 0 := by
    simpa [P, x] using ((proj2 0).hasFDerivAt.fun_add (hasFDerivAt_coord_sq 1 x)).fderiv
  have hg0_0 : fderiv ℝ (P.ineqCon 0) x = proj2 0 := by
    simpa [P, x] using
      ((proj2 0).hasFDerivAt.fun_add ((hasFDerivAt_coord_sq 1 x).const_mul 2)).fderiv
  have hg0_1 : fderiv ℝ (P.ineqCon 1) x = proj2 0 := by
    simpa [P, x] using
      ((proj2 0).hasFDerivAt.fun_sub ((hasFDerivAt_coord_sq 1 x).const_mul 2)).fderiv
  have hmfcq : P.HasMFCQ x := ⟨linearIndependent_empty_type, e0, fun i ↦ Fin.elim0 i, fun j _ ↦ by
    fin_cases j <;> dsimp <;> [rw [hg0_0]; rw [hg0_1]] <;> norm_num [proj2_apply, e0]⟩
  have hnot_licq : ¬ P.HasLICQ x := fun hlicq ↦ by
    have hres := (P.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq Fin.elim0 ![1, -1]
      (fun j hj ↦ by fin_cases j <;> simp [P, x] at hj)
      (by simp [Fin.sum_univ_two, hg0_0, hg0_1])
    have h0 : (1 : ℝ) = 0 := congr_fun hres.2 0; norm_num at h0
  have hkkt_iff : ∀ lam : Fin 2 → ℝ,
      P.IsKKTPoint x Fin.elim0 lam ↔ 0 ≤ lam 0 ∧ 0 ≤ lam 1 ∧ lam 0 + lam 1 = 1 := fun lam ↦ by
    rw [P.isKKTPoint_iff]
    refine ⟨fun ⟨_, hnn, _, hst⟩ ↦ ⟨hnn 0, hnn 1, ?_⟩,
      fun ⟨h0, h1, hsum⟩ ↦ ⟨hfeas, fun j ↦ by fin_cases j <;> assumption,
        fun j ↦ by fin_cases j <;> simp [P, x], ?_⟩⟩
    · have he := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hst
      have he' : 1 - (lam 0 * 1 + lam 1 * 1) = 0 := by
        simpa [Fin.sum_univ_two, hf0, hg0_0, hg0_1, proj2_apply, e0] using he
      linarith
    · rw [hf0, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_two, hg0_0, hg0_1]
      ext w
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Fin.isValue, zero_apply]
      calc proj2 0 w - (lam 0 * proj2 0 w + lam 1 * proj2 0 w)
          = (1 - (lam 0 + lam 1)) * proj2 0 w := by ring
        _ = 0 := by rw [hsum, sub_self, zero_mul]
  have hext : ∀ (lam : Fin 2 → ℝ) (k : Fin 2), 0 ≤ lam 0 → 0 ≤ lam 1 → lam 0 + lam 1 = 1 →
      lam k = 0 → (Fin.elim0, lam) ∈ (P.kktMultiplierSet x).extremePoints ℝ :=
    fun lam k hl0 hl1 hls hlk ↦ mem_extremePoints_iff_left.2 ⟨(hkkt_iff lam).2 ⟨hl0, hl1, hls⟩,
      fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, _, hmix⟩ ↦ by
        have hp1' := (hkkt_iff p₁.2).1 hp₁; have hp2' := (hkkt_iff p₂.2).1 hp₂
        have hk := congr_fun (congr_arg Prod.snd hmix) k
        change a * p₁.2 k + b * p₂.2 k = lam k at hk; rw [hlk] at hk
        fin_cases k <;> dsimp at hlk hk
        · have hp10 : p₁.2 0 = 0 := by nlinarith [hp1'.1, hp1'.2.1, hp2'.1, hp2'.2.1]
          have hp11 : p₁.2 1 = 1 := by linarith [hp1'.2.2]
          exact Prod.ext (funext fun i ↦ Fin.elim0 i)
            (funext fun j ↦ by fin_cases j <;> dsimp <;> linarith [hlk, hls])
        · have hp11 : p₁.2 1 = 0 := by nlinarith [hp1'.1, hp1'.2.1, hp2'.1, hp2'.2.1]
          have hp10 : p₁.2 0 = 1 := by linarith [hp1'.2.2]
          exact Prod.ext (funext fun i ↦ Fin.elim0 i)
            (funext fun j ↦ by fin_cases j <;> dsimp <;> linarith [hlk, hls])⟩
  have hext0 : (Fin.elim0, lam₀) ∈ (P.kktMultiplierSet x).extremePoints ℝ :=
    hext lam₀ 1 zero_le_one le_rfl (by simp [lam₀]) rfl
  have hext1 : (Fin.elim0, lam₁) ∈ (P.kktMultiplierSet x).extremePoints ℝ :=
    hext lam₁ 0 le_rfl zero_le_one (by simp [lam₁]) rfl
  have hne : lam₀ ≠ lam₁ := fun h ↦ by have h0 := congr_fun h 0; norm_num [lam₀, lam₁] at h0
  have hv_crit : v ∈ P.criticalCone x := ⟨by rw [hf0]; norm_num [v, proj2_apply, e1],
    fun i ↦ Fin.elim0 i, fun j _ ↦ by
      fin_cases j <;> dsimp <;> [rw [hg0_0]; rw [hg0_1]] <;> norm_num [v, proj2_apply, e1]⟩
  have hf2 : fderiv ℝ (fderiv ℝ P.obj) x = ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
    simpa [P] using fderiv2_add_const_mul_sq 1 x
  have hg2_0 : fderiv ℝ (fderiv ℝ (P.ineqCon 0)) x =
      (2 : ℝ) • (((2 : ℝ) • proj2 1).smulRight (proj2 1)) := fderiv2_add_const_mul_sq 2 x
  have hg2_1 : fderiv ℝ (fderiv ℝ (P.ineqCon 1)) x =
      (-2 : ℝ) • (((2 : ℝ) • proj2 1).smulRight (proj2 1)) := by
    rw [show P.ineqCon 1 = fun y : R2 ↦ y 0 + (-2) * (y 1) ^ 2 by ext y; simp [P]; ring]
    exact fderiv2_add_const_mul_sq (-2) x
  have hcurv0 : P.lagrangianSecondDeriv x Fin.elim0 lam₀ v v < 0 := by
    rw [P.lagrangianSecondDeriv_eq_sub Fin.elim0 lam₀ hobj_cd.contDiffAt (fun i ↦ Fin.elim0 i)
      (fun j ↦ (hineq_cd j).contDiffAt)]
    simp [Fin.sum_univ_two, hf2, hg2_0, hg2_1, lam₀, v, e1]
  have hcurv1 : 0 < P.lagrangianSecondDeriv x Fin.elim0 lam₁ v v := by
    rw [P.lagrangianSecondDeriv_eq_sub Fin.elim0 lam₁ hobj_cd.contDiffAt (fun i ↦ Fin.elim0 i)
      (fun j ↦ (hineq_cd j).contDiffAt)]
    have hval : (((2 : ℝ) • proj2 1).smulRight (proj2 1) -
        (0 : R2 →L[ℝ] StrongDual ℝ R2) -
        ((lam₁ 0) • (2 : ℝ) • ((2 : ℝ) • proj2 1).smulRight (proj2 1) +
         (lam₁ 1) • (-2 : ℝ) • ((2 : ℝ) • proj2 1).smulRight (proj2 1))) v v = 6 := by
      norm_num [lam₁, v, e1, proj2_apply]
    simpa [Fin.sum_univ_two, hf2, hg2_0, hg2_1] using
      (show (0 : ℝ) < 6 by norm_num).trans_eq hval.symm
  have hbdd : Bornology.IsBounded (P.kktMultiplierSet x) :=
    (P.hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet hfeas hmin.isLocalMinOn
      (hobj_cd.differentiable (by norm_num) x) (fun i ↦ Fin.elim0 i)
      (fun j ↦ (hineq_cd j).differentiable (by norm_num) x)).1 hmfcq |>.2
  exact ⟨P, x, v, lam₀, lam₁, hfeas, hmin, hmfcq, hnot_licq, hbdd, hext0, hext1, hne,
    P.convexHull_extremePoints_kktMultiplierSet_eq hmfcq, hv_crit, hcurv0, hcurv1⟩

end Witnesses

end Optimization
