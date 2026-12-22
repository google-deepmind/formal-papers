module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strong Second-Order Sufficient Conditions (SSOSC) and Isolated Local Minimizers

Second-order optimality theory for smooth nonlinear programming
$\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$ in finite-dimensional real normed spaces and
`EuclideanSpace`: strict/isolated local minimizers, strict complementarity, active constraint
kernel, second-order Lagrangian form, Euclidean Hessian bridge, quadratic growth under SSOSC
(without LICQ), Robinson's local KKT uniqueness and isolated local minimizer theorem under
LICQ + SSOSC, and concrete `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations

- `IsStrictLocalMinOn`, `isStrictLocalMinOn_of_quadratic_growth`, `IsIsolatedLocalMinOn`,
  `isIsolatedLocalMinOn_iff_exists_mem_nhds`, `NonlinearProgram.HasStrictComplementarity`,
  `hasStrictComplementarity_iff_ineqCon`, `IsKKTPoint.hasStrictComplementarity_iff_pos_add`.
- `NonlinearProgram.activeKernel`, `activeKernel_subset_linearizedFeasibleCone`,
  `mem_activeKernel_iff_gradient`, `NonlinearProgram.lagrangianSecondDeriv`,
  `lagrangianSecondDeriv_symm`, `lagrangianSecondDeriv_eq_sub`, `NonlinearProgram.HasSSOSC`.
- `hessianMatrix`, `fderiv_fderiv_eq_dotProduct_mulVec`, `hessianMatrix_isSymm`,
  `hessianMatrix_eq_fderiv_gradient`, `NonlinearProgram.lagrangianHessianMatrix`,
  `lagrangianSecondDeriv_eq_dotProduct_mulVec`, `lagrangianHessianMatrix_eq_sub`,
  `lagrangianHessianMatrix_isSymm`, `hasSSOSC_iff_matrix`.
- `exists_quadratic_growth_of_ssosc`, `isStrictLocalMinOn_of_ssosc`, `isLocalMinOn_of_ssosc`,
  `isStrictLocalMinOn_of_ssosc_matrix`, `exists_nhds_unique_kkt_of_ssosc`,
  `isIsolatedLocalMinOn_of_ssosc`, `isIsolatedLocalMinOn_of_ssosc_matrix`.
- `exists_ssosc_indefinite_hessian_fin2`, `exists_kkt_licq_not_hasStrictComplementarity_fin2`,
  `exists_kkt_strict_compl_not_isIsolatedLocalMinOn_fin2`.

## References

* Anugrah Jo Joshy, John T. Hwang, *OpenSQP: A Reconfigurable Open-Source SQP Algorithm in
  Python for Nonlinear Optimization*, arXiv:2512.05392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization

/-! ### 1. Strict and Isolated Local Minimizers -/

section LocalMinimizers
variable {E : Type*} [TopologicalSpace E]

/-- `x ∈ S` is a **strict local minimizer** of `f` on `S`: `f x < f y` near `x` (`y ≠ x`). -/
def IsStrictLocalMinOn (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → f x < f y

theorem isStrictLocalMinOn_def (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalMinOn f S x = (x ∈ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → f x < f y) := rfl

@[simp, grind =] theorem isStrictLocalMinOn_iff (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalMinOn f S x ↔ x ∈ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → f x < f y := Iff.rfl

theorem IsStrictLocalMinOn.mem {f : E → ℝ} {S : Set E} {x : E}
    (h : IsStrictLocalMinOn f S x) : x ∈ S := h.1

/-- Every strict local minimizer on `S` is a local minimizer on `S`. -/
theorem IsStrictLocalMinOn.isLocalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (h : IsStrictLocalMinOn f S x) : IsLocalMinOn f S x := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [h.2] with y hy hyS
  by_cases hyx : y = x
  · simp [hyx]
  · exact (hy hyS hyx).le

/-- `x ∈ S` is an **isolated local minimizer** of `f` on `S`: a local minimizer on `S` with no
other local minimizer `y ∈ S` nearby (`y ∈ S` guards vacuity outside `closure S`). -/
def IsIsolatedLocalMinOn (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ IsLocalMinOn f S x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → IsLocalMinOn f S y → y = x

theorem isIsolatedLocalMinOn_def (f : E → ℝ) (S : Set E) (x : E) :
    IsIsolatedLocalMinOn f S x =
      (x ∈ S ∧ IsLocalMinOn f S x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → IsLocalMinOn f S y → y = x) := rfl

@[simp, grind =] theorem isIsolatedLocalMinOn_iff (f : E → ℝ) (S : Set E) (x : E) :
    IsIsolatedLocalMinOn f S x ↔
      x ∈ S ∧ IsLocalMinOn f S x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → IsLocalMinOn f S y → y = x := Iff.rfl

theorem IsIsolatedLocalMinOn.mem {f : E → ℝ} {S : Set E} {x : E}
    (h : IsIsolatedLocalMinOn f S x) : x ∈ S := h.1

theorem IsIsolatedLocalMinOn.isLocalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (h : IsIsolatedLocalMinOn f S x) : IsLocalMinOn f S x := h.2.1

theorem isIsolatedLocalMinOn_iff_exists_mem_nhds (f : E → ℝ) (S : Set E) (x : E) :
    IsIsolatedLocalMinOn f S x ↔ x ∈ S ∧ IsLocalMinOn f S x ∧
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ S → IsLocalMinOn f S y → y = x :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_iff_exists_mem
end LocalMinimizers

/-- Local quadratic growth at `x ∈ S` implies `x` is a strict local minimizer on `S`. -/
theorem isStrictLocalMinOn_of_quadratic_growth {E : Type*} [NormedAddCommGroup E] {f : E → ℝ}
    {S : Set E} {x : E} (hx : x ∈ S) {c : ℝ} (hc : 0 < c)
    (hgrow : ∀ᶠ y in 𝓝 x, y ∈ S → f x + c * ‖y - x‖ ^ 2 ≤ f y) : IsStrictLocalMinOn f S x :=
  ⟨hx, hgrow.mono fun _ hy hyS hyne ↦ by
    linarith [hy hyS, mul_pos hc (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyne)))]⟩

/-! ### 2. Strict Complementarity, Active Kernel, and Second-Order Lagrangian Form -/

namespace NonlinearProgram

section StrictComplementarity
variable {E ιEq ιIneq : Type*}

/-- **Strict complementarity** at `(x, lam)`: `0 < lam j` for every active inequality `j`. -/
def HasStrictComplementarity (P : NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) : Prop :=
  ∀ j, j ∈ P.activeSet x → 0 < lam j

theorem hasStrictComplementarity_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    P.HasStrictComplementarity x lam = (∀ j, j ∈ P.activeSet x → 0 < lam j) := rfl

@[simp, grind =] theorem hasStrictComplementarity_iff (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (lam : ιIneq → ℝ) : P.HasStrictComplementarity x lam ↔ ∀ j, j ∈ P.activeSet x → 0 < lam j :=
  Iff.rfl

theorem HasStrictComplementarity.pos {P : NonlinearProgram E ιEq ιIneq} {x : E} {lam : ιIneq → ℝ}
    (h : P.HasStrictComplementarity x lam) {j : ιIneq} (hj : j ∈ P.activeSet x) : 0 < lam j :=
  h j hj

theorem hasStrictComplementarity_iff_ineqCon (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (lam : ιIneq → ℝ) : P.HasStrictComplementarity x lam ↔ ∀ j, P.ineqCon j x = 0 → 0 < lam j := by
  simp only [hasStrictComplementarity_iff, P.mem_activeSet_iff]

/-- At a KKT point, strict complementarity holds iff `0 < lam j + P.ineqCon j x` for all `j`. -/
theorem IsKKTPoint.hasStrictComplementarity_iff_pos_add [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : P.IsKKTPoint x μ lam) :
    P.HasStrictComplementarity x lam ↔ ∀ j, 0 < lam j + P.ineqCon j x := by
  have hp := (P.isKKTPoint_iff x μ lam).1 hkkt; have hf := (P.isFeasible_iff x).1 hp.1
  refine ⟨fun h j ↦ ?_, fun h j hj ↦ by linarith [(P.mem_activeSet_iff (x := x)).1 hj, h j]⟩
  by_cases hj : j ∈ P.activeSet x
  · linarith [h j hj, hf.2 j]
  · linarith [hp.1.ineqCon_pos_of_not_mem_activeSet hj, hp.2.1 j]
end StrictComplementarity

section ActiveKernel
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **active constraint kernel**: subspace annihilated by `fderiv` of equalities and active
inequalities at `x`. -/
def activeKernel (P : NonlinearProgram E ιEq ιIneq) (x : E) : Submodule ℝ E where
  carrier := {p : E | (∀ i, fderiv ℝ (P.eqCon i) x p = 0) ∧
    (∀ j, j ∈ P.activeSet x → fderiv ℝ (P.ineqCon j) x p = 0)}
  add_mem' ha hb := ⟨fun i ↦ by rw [map_add, ha.1 i, hb.1 i, add_zero],
    fun j hj ↦ by rw [map_add, ha.2 j hj, hb.2 j hj, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  smul_mem' _ _ ha := ⟨fun i ↦ by rw [map_smul, ha.1 i, smul_zero],
    fun j hj ↦ by rw [map_smul, ha.2 j hj, smul_zero]⟩

theorem activeKernel_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    (P.activeKernel x : Set E) = {p : E | (∀ i, fderiv ℝ (P.eqCon i) x p = 0) ∧
      (∀ j, j ∈ P.activeSet x → fderiv ℝ (P.ineqCon j) x p = 0)} := rfl

@[simp, grind =] theorem mem_activeKernel_iff (P : NonlinearProgram E ιEq ιIneq) {x p : E} :
    p ∈ P.activeKernel x ↔ (∀ i, fderiv ℝ (P.eqCon i) x p = 0) ∧
      (∀ j, j ∈ P.activeSet x → fderiv ℝ (P.ineqCon j) x p = 0) := Iff.rfl

theorem activeKernel_subset_linearizedFeasibleCone (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    (P.activeKernel x : Set E) ⊆ P.linearizedFeasibleCone x := fun _ hp ↦
  (P.mem_linearizedFeasibleCone_iff).2 ⟨hp.1, fun j hj ↦ le_of_eq (hp.2 j hj).symm⟩
end ActiveKernel

/-- Gradient orthogonality characterization of `activeKernel` on a complete inner product space. -/
theorem mem_activeKernel_iff_gradient {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : NonlinearProgram E ιEq ιIneq) {x p : E} :
    p ∈ P.activeKernel x ↔ (∀ i, ⟪∇ (P.eqCon i) x, p⟫_ℝ = 0) ∧
      (∀ j, j ∈ P.activeSet x → ⟪∇ (P.ineqCon j) x, p⟫_ℝ = 0) := by
  have hi : ∀ (g : E → ℝ), ⟪∇ g x, p⟫_ℝ = fderiv ℝ g x p := fun g ↦ by
    change InnerProductSpace.toDual ℝ E (∇ g x) p = fderiv ℝ g x p; simp [gradient]
  simp only [mem_activeKernel_iff, hi]

private lemma hasFDerivAt_fderiv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
  ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

section SecondDerivAndSSOSC
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- The **second Fréchet derivative** of the Lagrangian `z ↦ P.lagrangian z μ lam` at `x`. -/
noncomputable def lagrangianSecondDeriv (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : E →L[ℝ] StrongDual ℝ E :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z μ lam) y) x

theorem lagrangianSecondDeriv_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) : P.lagrangianSecondDeriv x μ lam =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z μ lam) y) x := rfl

@[simp, grind =] theorem lagrangianSecondDeriv_apply (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (p q : E) : P.lagrangianSecondDeriv x μ lam p q =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z μ lam) y) x p q := rfl

/-- Symmetry of `lagrangianSecondDeriv` under $C^2$ regularity (Schwarz's theorem). -/
theorem lagrangianSecondDeriv_symm (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (p q : E) :
    P.lagrangianSecondDeriv x μ lam p q = P.lagrangianSecondDeriv x μ lam q p :=
  (P.contDiffAt_lagrangian μ lam hf hEq hIneq).isSymmSndFDerivAt (by norm_num) p q

/-- Decomposition formula for `lagrangianSecondDeriv` under $C^2$ regularity at `x`. -/
theorem lagrangianSecondDeriv_eq_sub (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    P.lagrangianSecondDeriv x μ lam = fderiv ℝ (fderiv ℝ P.obj) x -
      (∑ i, μ i • fderiv ℝ (fderiv ℝ (P.eqCon i)) x) -
      (∑ j, lam j • fderiv ℝ (fderiv ℝ (P.ineqCon j)) x) := by
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z μ lam) y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ P.obj y - (∑ i, μ i • fderiv ℝ (P.eqCon i) y) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) y) := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun i ↦
        ((hEq i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦
        ((hIneq j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with y hyf hyeq hyineq using P.fderiv_lagrangian μ lam hyf hyeq hyineq
  rw [lagrangianSecondDeriv_def, heq.fderiv_eq]
  exact (((hasFDerivAt_fderiv_of_contDiffAt hf).fun_sub (HasFDerivAt.fun_sum fun i _ ↦
    (hasFDerivAt_fderiv_of_contDiffAt (hEq i)).const_smul (μ i))).fun_sub
    (HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_fderiv_of_contDiffAt (hIneq j)).const_smul (lam j))).fderiv

/-- **Strong Second-Order Sufficient Condition (SSOSC)**: `lagrangianSecondDeriv` is strictly
positive definite on `P.activeKernel x`. -/
def HasSSOSC (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : Prop :=
  ∀ p ∈ P.activeKernel x, p ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam p p

theorem hasSSOSC_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.HasSSOSC x μ lam =
      (∀ p ∈ P.activeKernel x, p ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam p p) := rfl

@[simp, grind =] theorem hasSSOSC_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) : P.HasSSOSC x μ lam ↔
      ∀ p ∈ P.activeKernel x, p ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam p p := Iff.rfl

theorem HasSSOSC.pos {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (h : P.HasSSOSC x μ lam) {p : E} (hp : p ∈ P.activeKernel x) (hne : p ≠ 0) :
    0 < P.lagrangianSecondDeriv x μ lam p p := h p hp hne
end SecondDerivAndSSOSC

end NonlinearProgram

/-! ### 3. Euclidean Hessian Matrix Bridge -/

section EuclideanHessianBasic
variable {ι : Type*} [DecidableEq ι]

/-- Coordinate **Hessian matrix** of `φ : EuclideanSpace ℝ ι → ℝ` at `x`:
entry `(j, k)` is `fderiv ℝ (fderiv ℝ φ) x e_j e_k`. -/
noncomputable def hessianMatrix (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ := Matrix.of fun j k ↦
  fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))

theorem hessianMatrix_def (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    hessianMatrix φ x = Matrix.of fun j k ↦
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) :=
  rfl

@[simp, grind =] theorem hessianMatrix_apply (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (j k : ι) : hessianMatrix φ x j k =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) :=
  rfl
end EuclideanHessianBasic

section EuclideanHessianFintype
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_ofLp_smul_single (v : EuclideanSpace ℝ ι) :
    ∑ k : ι, v.ofLp k • EuclideanSpace.single k (1 : ℝ) = v := by ext j; simp [Pi.single_apply]

/-- Bilinear evaluation identity `fderiv (fderiv φ) x p q = pᵀ (hessianMatrix φ x) q`. -/
theorem fderiv_fderiv_eq_dotProduct_mulVec (φ : EuclideanSpace ℝ ι → ℝ)
    (x p q : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ φ) x p q = p.ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ q.ofLp) := by
  conv_lhs => rw [← sum_ofLp_smul_single p]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; conv_lhs => rw [← sum_ofLp_smul_single q]
  simp [map_sum, map_smul, hessianMatrix_apply, mul_comm]

/-- Symmetry of `hessianMatrix φ x` when `φ` is $C^2$ at `x`. -/
theorem hessianMatrix_isSymm {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x) : (hessianMatrix φ x).IsSymm := by
  ext j k
  exact hφ.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)

/-- Bridge identifying `hessianMatrix` entries with coordinates of `fderiv ℝ (∇ φ) x`. -/
theorem hessianMatrix_eq_fderiv_gradient {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x) (j k : ι) :
    hessianMatrix φ x j k = (fderiv ℝ (∇ φ) x (EuclideanSpace.single j (1 : ℝ))).ofLp k := by
  let toDualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap
  have hgrad : (∇ φ) = toDualInv ∘ fderiv ℝ φ := by ext y; rfl
  rw [hgrad, (toDualInv.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  have h1 : (toDualInv (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1))).ofLp k =
      ⟪toDualInv (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)),
        EuclideanSpace.single k 1⟫_ℝ := by simp [EuclideanSpace.inner_single_right]
  rw [h1]; exact (InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single k 1)).symm
end EuclideanHessianFintype

namespace NonlinearProgram

section EuclideanLagrangianHessianBasic
variable {ι ιEq ιIneq : Type*} [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]

/-- Coordinate **Lagrangian Hessian matrix** on `EuclideanSpace ℝ ι`. -/
noncomputable def lagrangianHessianMatrix (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (x : EuclideanSpace ℝ ι) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : Matrix ι ι ℝ :=
  hessianMatrix (fun y ↦ P.lagrangian y μ lam) x

theorem lagrangianHessianMatrix_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (x : EuclideanSpace ℝ ι) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.lagrangianHessianMatrix x μ lam = hessianMatrix (fun y ↦ P.lagrangian y μ lam) x := rfl
end EuclideanLagrangianHessianBasic

section EuclideanLagrangianHessian
variable {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]

@[simp, grind =] theorem lagrangianHessianMatrix_apply
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (x : EuclideanSpace ℝ ι)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (j k : ι) : P.lagrangianHessianMatrix x μ lam j k =
      P.lagrangianSecondDeriv x μ lam (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := rfl

/-- Quadratic-form bridge `P.lagrangianSecondDeriv x μ lam p q = pᵀ H(x, μ, λ) q`. -/
theorem lagrangianSecondDeriv_eq_dotProduct_mulVec
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (x p q : EuclideanSpace ℝ ι)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : P.lagrangianSecondDeriv x μ lam p q =
      p.ofLp ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ q.ofLp) :=
  fderiv_fderiv_eq_dotProduct_mulVec (fun y ↦ P.lagrangian y μ lam) x p q

/-- Matrix decomposition `H(x, μ, λ) = ∇²f(x) - ∑ μ_i ∇²h_i(x) - ∑ λ_j ∇²g_j(x)` under $C^2$. -/
theorem lagrangianHessianMatrix_eq_sub (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {x : EuclideanSpace ℝ ι} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    P.lagrangianHessianMatrix x μ lam = hessianMatrix P.obj x -
      (∑ i, μ i • hessianMatrix (P.eqCon i) x) - (∑ j, lam j • hessianMatrix (P.ineqCon j) x) := by
  ext j k; rw [lagrangianHessianMatrix_apply, P.lagrangianSecondDeriv_eq_sub μ lam hf hEq hIneq]
  simp [Matrix.sum_apply, hessianMatrix_apply]

/-- Symmetry of `lagrangianHessianMatrix` under $C^2$ regularity. -/
theorem lagrangianHessianMatrix_isSymm (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {x : EuclideanSpace ℝ ι} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    (P.lagrangianHessianMatrix x μ lam).IsSymm :=
  hessianMatrix_isSymm (P.contDiffAt_lagrangian μ lam hf hEq hIneq)

/-- Matrix quadratic-form characterization of `HasSSOSC` on `EuclideanSpace ℝ ι`. -/
theorem hasSSOSC_iff_matrix (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (x : EuclideanSpace ℝ ι) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : P.HasSSOSC x μ lam ↔
      ∀ p : ι → ℝ, WithLp.toLp 2 p ∈ P.activeKernel x → p ≠ 0 →
        0 < p ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ p) := by
  refine ⟨fun h p hp hne ↦ ?_, fun h p hp hne ↦ ?_⟩
  · simpa [P.lagrangianSecondDeriv_eq_dotProduct_mulVec] using
      h (WithLp.toLp 2 p) hp fun h0 ↦ hne (by simpa using congr_arg WithLp.ofLp h0)
  · rw [P.lagrangianSecondDeriv_eq_dotProduct_mulVec]
    exact h p.ofLp (by simpa using hp) fun h0 ↦ hne (by ext k; exact congr_fun h0 k)
end EuclideanLagrangianHessian

/-! ### 4. Calculus Helpers: Second-Order Taylor, Slopes, and Active Sums -/

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma second_order_taylor_bound {h : E → ℝ} {x : E}
    (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z) (hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, |h y - h x - fderiv ℝ h x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ h) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ h (x + t • v) - h x - t * fderiv ℝ h x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ h (x + t • v) - fderiv ℝ h x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ h x v) (fderiv ℝ h x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ h x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1
      · ext s; ring
      · ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (h x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = h y - h x - fderiv ℝ h x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖
      ≤ ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

private lemma tendsto_slope_along_seq {g : E → ℝ} {x u : E} {y : ℕ → E}
    (hg : DifferentiableAt ℝ g x) (hy : Tendsto y atTop (𝓝 x)) (hne : ∀ k, y k ≠ x)
    (hu : Tendsto (fun k ↦ ‖y k - x‖⁻¹ • (y k - x)) atTop (𝓝 u)) :
    Tendsto (fun k ↦ (g (y k) - g x) / ‖y k - x‖) atTop (𝓝 (fderiv ℝ g x u)) := by
  have h1 : Tendsto (fun k ↦ (g (y k) - g x - fderiv ℝ g x (y k - x)) / ‖y k - x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hy.eventually (Asymptotics.isLittleO_iff.1 hg.hasFDerivAt.isLittleO (half_pos hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have ht : 0 < ‖y k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne k))
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
    have := hN k hk; rw [Real.norm_eq_abs] at this
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) ht]
  simpa only [zero_add] using (h1.add (((fderiv ℝ g x).continuous.tendsto u).comp hu)).congr
    fun k ↦ by
      have ht : ‖y k - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne k))
      dsimp only [Function.comp_apply]; rw [map_smul, smul_eq_mul]; field_simp [ht]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma sum_active_eq_sum_all {ιEq ιIneq M : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E)
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x]
    (lam : ιIneq → ℝ) (v : ιIneq → M) (hzero : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    (∑ j : {j : ιIneq // j ∈ P.activeSet x}, lam j.val • v j.val) = ∑ j : ιIneq, lam j • v j := by
  have hi : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ P.activeSet x), lam j • v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_filter.1 hj).2, zero_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x),
    hi, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x))
    (p := fun j : ιIneq ↦ j ∈ P.activeSet x) (fun _ ↦ by simp) (fun j ↦ lam j • v j)).symm

private lemma active_eq_zero_of_hasLICQ {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x]
    (hlicq : P.HasLICQ x) (dmu : ιEq → ℝ) (dlam : {j : ιIneq // j ∈ P.activeSet x} → ℝ)
    (hsum : (∑ i, dmu i • fderiv ℝ (P.eqCon i) x) +
      (∑ j : {j : ιIneq // j ∈ P.activeSet x}, dlam j • fderiv ℝ (P.ineqCon j.val) x) = 0) :
    dmu = 0 ∧ dlam = 0 := by
  let ext : ιIneq → ℝ := fun j ↦ if hj : j ∈ P.activeSet x then dlam ⟨j, hj⟩ else 0
  have hz : ∀ j, j ∉ P.activeSet x → ext j = 0 := fun j hj ↦ by simp only [ext, hj, ↓reduceDIte]
  have hs : ∑ j : ιIneq, ext j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : {j : ιIneq // j ∈ P.activeSet x}, dlam j • fderiv ℝ (P.ineqCon j.val) x := by
    rw [← sum_active_eq_sum_all P x ext (fun j ↦ fderiv ℝ (P.ineqCon j) x) hz]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [ext, j.property, ↓reduceDIte,
        Subtype.coe_eta]
  obtain ⟨h1, h2⟩ := (P.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq dmu ext hz (by rwa [hs])
  exact ⟨h1, funext fun j ↦ by
    have := congr_fun h2 j.val; change dlam j = 0
    simpa only [ext, j.property, ↓reduceDIte, Subtype.coe_eta, Pi.zero_apply] using this⟩

private lemma hasFDerivAt_sum_smul_fderiv {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype ι] {z₀ : Z} (pE : Z →L[ℝ] E) (pM : Z →L[ℝ] (ι → ℝ)) {g : ι → E → ℝ}
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (pE z₀)) :
    HasFDerivAt (fun z ↦ ∑ i, pM z i • fderiv ℝ (g i) (pE z))
      (∑ i, (pM z₀ i • ((fderiv ℝ (fderiv ℝ (g i)) (pE z₀)).comp pE) +
        ((ContinuousLinearMap.proj i).comp pM).smulRight (fderiv ℝ (g i) (pE z₀)))) z₀ :=
  HasFDerivAt.fun_sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp pM).hasFDerivAt.fun_smul
      ((hasFDerivAt_fderiv_of_contDiffAt (hg i)).comp z₀ pE.hasFDerivAt)

private lemma local_zero_isolated_of_injective_fderiv {Z W : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Z → W} {DF : Z →L[ℝ] W} {z₀ : Z}
    (hF : HasFDerivAt F DF z₀) (hzero : F z₀ = 0) (hinj : Function.Injective DF) :
    ∀ᶠ z in 𝓝 z₀, F z = 0 → z = z₀ := by
  obtain ⟨K, hKpos, hK⟩ :=
    LinearMap.exists_antilipschitzWith DF.toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have hKR : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.2 hKpos
  filter_upwards [Asymptotics.isLittleO_iff.1 hF.isLittleO (half_pos (inv_pos.2 hKR))] with z hz hFz
  have h1 : ‖z - z₀‖ ≤ (K : ℝ) * ‖DF (z - z₀)‖ := by
    have hd := hK.le_mul_dist z z₀; rwa [dist_eq_norm, dist_eq_norm, ← map_sub] at hd
  have hbd : (K : ℝ)⁻¹ * ‖z - z₀‖ ≤ ‖DF (z - z₀)‖ := (inv_mul_le_iff₀ hKR).2 h1
  rw [hFz, hzero, sub_zero, zero_sub, norm_neg] at hz
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (z - z₀), inv_pos.2 hKR]))

private lemma tendsto_active_deriv_sums {ιEq ιIneq : Type*} [Fintype ιEq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) {y : ℕ → E} (hy : Tendsto y atTop (𝓝 x))
    {A : Type*} [Fintype A] (toIdx : A → ιIneq)
    {m : ℕ → (ιEq → ℝ) × (A → ℝ)} {mlim : (ιEq → ℝ) × (A → ℝ)} (hm : Tendsto m atTop (𝓝 mlim)) :
    Tendsto (fun k ↦ (∑ i : ιEq, (m k).1 i • fderiv ℝ (P.eqCon i) (y k)) +
      (∑ j : A, (m k).2 j • fderiv ℝ (P.ineqCon (toIdx j)) (y k))) atTop
      (𝓝 ((∑ i : ιEq, mlim.1 i • fderiv ℝ (P.eqCon i) x) +
        (∑ j : A, mlim.2 j • fderiv ℝ (P.ineqCon (toIdx j)) x))) :=
  (tendsto_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst |>.tendsto mlim
      |>.comp hm).smul (((hEq i).continuousAt_fderiv (by norm_num)).tendsto.comp hy)).add
    (tendsto_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_snd |>.tendsto mlim
      |>.comp hm).smul (((hIneq (toIdx j)).continuousAt_fderiv (by norm_num)).tendsto.comp hy))
end Helpers

/-! ### 5. Quadratic Growth and Strict Local Optimality under SSOSC (No LICQ Needed) -/

section QuadraticGrowth
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Quadratic growth under SSOSC** (no LICQ required): at a $C^2$ KKT point satisfying strict
complementarity and SSOSC on `activeKernel`, `P.obj x + c * ‖y - x‖ ^ 2 ≤ P.obj y` near `x`. -/
theorem exists_quadratic_growth_of_ssosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam) (hssosc : P.HasSSOSC x μ lam) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, y ∈ P.feasibleSet → P.obj x + c * ‖y - x‖ ^ 2 ≤ P.obj y := by
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y : E, dist y x < 1 / (n + 1 : ℝ) ∧ y ∈ P.feasibleSet ∧
      P.obj y < P.obj x + (1 / (n + 1 : ℝ)) * ‖y - x‖ ^ 2 := fun n ↦ by
    have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.2 (Nat.cast_add_one_pos n)
    obtain ⟨y, ⟨hf', hl⟩, hb⟩ := ((hnot _ hp).and_eventually (Metric.ball_mem_nhds x hp)).exists
    exact ⟨y, Metric.mem_ball.1 hb, hf', hl⟩
  choose y hdist hfeas hlt using hseq
  have hy_ne : ∀ n, y n ≠ x := fun n h0 ↦ by
    have := hlt n; rw [h0, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at this
    exact lt_irrefl _ this
  have hy_tend : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let uSeq : ℕ → E := fun n ↦ ‖y n - x‖⁻¹ • (y n - x)
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := uSeq) fun n ↦ by
      simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hy_ne n)))]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
  have hy'_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 x) := hy_tend.comp hφ_mono.tendsto_atTop
  have hpair := (P.isKKTPoint_iff x μ lam).1 hkkt; have hxfeas := (P.isFeasible_iff x).1 hpair.1
  have heq_zero : ∀ i, fderiv ℝ (P.eqCon i) x u = 0 := fun i ↦ by
    have hlim := tendsto_slope_along_seq ((hEq i).differentiableAt (by norm_num)) hy'_tend
      (fun k ↦ hy_ne (φ k)) hu_tend
    have hc : (fun k ↦ (P.eqCon i (y (φ k)) - P.eqCon i x) / ‖y (φ k) - x‖) = fun _ ↦ 0 := by
      ext k; rw [((P.isFeasible_iff (y (φ k))).1 ((P.mem_feasibleSet_iff).1 (hfeas (φ k)))).1 i,
        hxfeas.1 i, sub_self, zero_div]
    exact tendsto_nhds_unique (hc ▸ hlim) tendsto_const_nhds
  have hineq_nn : ∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x u := fun j hj ↦
    ge_of_tendsto (tendsto_slope_along_seq ((hIneq j).differentiableAt (by norm_num))
      hy'_tend (fun k ↦ hy_ne (φ k)) hu_tend) (Eventually.of_forall fun k ↦ by
        rw [(P.mem_activeSet_iff).1 hj, sub_zero]
        exact div_nonneg (((P.isFeasible_iff _).1 ((P.mem_feasibleSet_iff).1 (hfeas (φ k)))).2 j)
          (norm_nonneg _))
  have hobj_np : fderiv ℝ P.obj x u ≤ 0 := by
    have hrhs : Tendsto (fun k ↦ (1 / ((φ k : ℝ) + 1)) * ‖y (φ k) - x‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have h2 : Tendsto (fun k ↦ ‖y (φ k) - x‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hy'_tend
      simpa only [mul_zero] using h1.mul h2
    refine le_of_tendsto_of_tendsto (tendsto_slope_along_seq (hf.differentiableAt (by norm_num))
      hy'_tend (fun k ↦ hy_ne (φ k)) hu_tend) hrhs (Eventually.of_forall fun k ↦ ?_)
    have ht : 0 < ‖y (φ k) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy_ne (φ k)))
    dsimp only; rw [div_le_iff₀ ht]; have := hlt (φ k); nlinarith
  have hstat_u : fderiv ℝ P.obj x u = ∑ j, lam j * fderiv ℝ (P.ineqCon j) x u := by
    have hs := congr_arg (fun L : StrongDual ℝ E ↦ L u) hkkt.stationarity
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hs
    have hse : ∑ i, μ i * fderiv ℝ (P.eqCon i) x u = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [heq_zero i, mul_zero]
    linarith
  have hterms : ∀ j ∈ (Finset.univ : Finset ιIneq), 0 ≤ lam j * fderiv ℝ (P.ineqCon j) x u :=
    fun j _ ↦ by
      by_cases hj : j ∈ P.activeSet x
      · exact mul_nonneg (hpair.2.1 j) (hineq_nn j hj)
      · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj, zero_mul]
  have hu_ker : u ∈ P.activeKernel x := (P.mem_activeKernel_iff).2 ⟨heq_zero, fun j hj ↦
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hterms).1
      (le_antisymm (hstat_u ▸ hobj_np) (Finset.sum_nonneg hterms)) j
      (Finset.mem_univ j))).resolve_left (hstrict.pos hj).ne'⟩
  set α : ℝ := P.lagrangianSecondDeriv x μ lam u u; have hα : 0 < α := hssosc.pos hu_ker hu_ne
  let L : E → ℝ := fun z ↦ P.lagrangian z μ lam
  have hL_cd : ContDiffAt ℝ 2 L x := P.contDiffAt_lagrangian μ lam hf hEq hIneq
  have hLx : L x = P.obj x := by
    change P.lagrangian x μ lam = P.obj x; rw [P.lagrangian_apply]
    have h1 : ∑ i, μ i * P.eqCon i x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hxfeas.1 i, mul_zero]
    have h2 : ∑ j, lam j * P.ineqCon j x = 0 := Finset.sum_eq_zero fun j _ ↦ hkkt.compl_slackness j
    linarith
  have hL_d0 : fderiv ℝ L x = 0 := ((P.isKKTPoint_iff_fderiv_lagrangian μ lam
    (hf.differentiableAt (by norm_num)) (fun i ↦ (hEq i).differentiableAt (by norm_num))
    (fun j ↦ (hIneq j).differentiableAt (by norm_num))).1 hkkt).2.2.2
  have hT_ev := hy'_tend.eventually <| second_order_taylor_bound
    ((hL_cd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
    ((hL_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (by positivity : 0 < α / 8)
  have hH_ev : ∀ᶠ k in atTop, α / 2 < P.lagrangianSecondDeriv x μ lam (uSeq (φ k)) (uSeq (φ k)) :=
    (((P.lagrangianSecondDeriv x μ lam).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)).tendsto u |>.comp hu_tend).eventually
        (Ioi_mem_nhds (half_lt_self hα))
  have hc_ev : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < α / 8 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < α / 8))
  obtain ⟨k, hTk, hHk, hck⟩ := (hT_ev.and (hH_ev.and hc_ev)).exists
  rw [hL_d0, zero_apply, sub_zero] at hTk
  have hk_f := (P.isFeasible_iff (y (φ k))).1 ((P.mem_feasibleSet_iff).1 (hfeas (φ k)))
  have hL_le : L (y (φ k)) ≤ P.obj (y (φ k)) := by
    change P.lagrangian (y (φ k)) μ lam ≤ P.obj (y (φ k)); rw [P.lagrangian_apply]
    have h1 : ∑ i, μ i * P.eqCon i (y (φ k)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hk_f.1 i, mul_zero]
    have h2 : 0 ≤ ∑ j, lam j * P.ineqCon j (y (φ k)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpair.2.1 j) (hk_f.2 j)
    linarith
  have ht : 0 < ‖y (φ k) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy_ne (φ k)))
  have hy_eq : y (φ k) - x = ‖y (φ k) - x‖ • uSeq (φ k) := by
    simp only [uSeq, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hsc : P.lagrangianSecondDeriv x μ lam (y (φ k) - x) (y (φ k) - x) =
      ‖y (φ k) - x‖ ^ 2 * P.lagrangianSecondDeriv x μ lam (uSeq (φ k)) (uSeq (φ k)) := by
    have h1 : P.lagrangianSecondDeriv x μ lam (y (φ k) - x) (y (φ k) - x) =
        ‖y (φ k) - x‖ * (‖y (φ k) - x‖ *
          P.lagrangianSecondDeriv x μ lam (uSeq (φ k)) (uSeq (φ k))) := by
      conv_lhs =>
        arg 1
        arg 2
        rw [hy_eq]
      conv_lhs =>
        arg 2
        rw [hy_eq]
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [h1]; ring
  change |L (y (φ k)) - L x -
    (1 / 2 : ℝ) * P.lagrangianSecondDeriv x μ lam (y (φ k) - x) (y (φ k) - x)| ≤
      α / 8 * ‖y (φ k) - x‖ ^ 2 at hTk
  rw [hsc, abs_le] at hTk
  have hobj_lt := hlt (φ k); have ht2 : 0 < ‖y (φ k) - x‖ ^ 2 := sq_pos_of_pos ht
  nlinarith [hTk.1, hL_le, hLx, hHk, hck]

/-- **Strict local optimality under SSOSC** (no LICQ required). -/
theorem isStrictLocalMinOn_of_ssosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam) (hssosc : P.HasSSOSC x μ lam) :
    IsStrictLocalMinOn P.obj P.feasibleSet x := by
  obtain ⟨c, hc, hgrow⟩ := P.exists_quadratic_growth_of_ssosc hf hEq hIneq hkkt hstrict hssosc
  exact isStrictLocalMinOn_of_quadratic_growth
    ((P.mem_feasibleSet_iff).2 ((P.isKKTPoint_iff x μ lam).1 hkkt).1) hc hgrow

/-- **Local optimality under SSOSC** (no LICQ required). -/
theorem isLocalMinOn_of_ssosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam) (hssosc : P.HasSSOSC x μ lam) :
    IsLocalMinOn P.obj P.feasibleSet x :=
  (P.isStrictLocalMinOn_of_ssosc hf hEq hIneq hkkt hstrict hssosc).isLocalMinOn

/-- Matrix-form strict local optimality under SSOSC on `EuclideanSpace ℝ ι`. -/
theorem isStrictLocalMinOn_of_ssosc_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hpd : ∀ p : ι → ℝ, WithLp.toLp 2 p ∈ P.activeKernel x → p ≠ 0 →
      0 < p ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ p)) :
    IsStrictLocalMinOn P.obj P.feasibleSet x :=
  P.isStrictLocalMinOn_of_ssosc hf hEq hIneq hkkt hstrict ((P.hasSSOSC_iff_matrix x μ lam).2 hpd)
end QuadraticGrowth

/-! ### 6. Local Uniqueness of KKT Points and Isolated Local Minimizers (Robinson) -/

section IsolatedMinimizer
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

omit [FiniteDimensional ℝ E] in
private lemma active_kkt_system_hasFDerivAt_and_injective
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hssosc : P.HasSSOSC x μ lam)
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x] :
    ∃ DF : (E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) →L[ℝ]
        (StrongDual ℝ E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)),
      HasFDerivAt (fun z : E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ) ↦
        (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
          (∑ j : {j : ιIneq // j ∈ P.activeSet x}, z.2.2 j • fderiv ℝ (P.ineqCon j.val) z.1),
          fun i ↦ P.eqCon i z.1, fun j ↦ P.ineqCon j.val z.1))
        DF (x, μ, fun j ↦ lam j.val) ∧ Function.Injective DF := by
  let A := {j : ιIneq // j ∈ P.activeSet x}
  let Z := E × (ιEq → ℝ) × (A → ℝ); let z₀ : Z := (x, μ, fun j : A ↦ lam j.val)
  let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (A → ℝ))
  let snd1Z := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (A → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ)))
  let snd2Z := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (A → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ)))
  have hdf := (hasFDerivAt_fderiv_of_contDiffAt hf).comp z₀ fstZ.hasFDerivAt
  have hdeq := hasFDerivAt_sum_smul_fderiv (z₀ := z₀) fstZ snd1Z hEq
  have hdineq := hasFDerivAt_sum_smul_fderiv (z₀ := z₀) fstZ snd2Z (fun j : A ↦ hIneq j.val)
  have hd2 : HasFDerivAt (fun z : Z ↦ fun i : ιEq ↦ P.eqCon i z.1)
      (ContinuousLinearMap.pi fun i ↦ (fderiv ℝ (P.eqCon i) x).comp fstZ) z₀ :=
    hasFDerivAt_pi.2 fun i ↦
      ((hEq i).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
  have hd3 : HasFDerivAt (fun z : Z ↦ fun j : A ↦ P.ineqCon j.val z.1)
      (ContinuousLinearMap.pi fun j : A ↦ (fderiv ℝ (P.ineqCon j.val) x).comp fstZ) z₀ :=
    hasFDerivAt_pi.2 fun j ↦
      ((hIneq j.val).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
  refine ⟨_, ((hdf.fun_sub hdeq).fun_sub hdineq).prodMk (hd2.prodMk hd3),
    LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun ⟨p, dmu, dlam⟩ hker ↦ ?_)⟩
  have hpeq : ∀ i, fderiv ℝ (P.eqCon i) x p = 0 :=
    fun i ↦ congr_fun (congr_arg (fun w ↦ w.2.1) hker) i
  have hpineq : ∀ j, j ∈ P.activeSet x → fderiv ℝ (P.ineqCon j) x p = 0 :=
    fun j hj ↦ congr_fun (congr_arg (fun w ↦ w.2.2) hker) ⟨j, hj⟩
  have h1_simp : P.lagrangianSecondDeriv x μ lam p - (∑ i, dmu i • fderiv ℝ (P.eqCon i) x) -
      (∑ j : A, dlam j • fderiv ℝ (P.ineqCon j.val) x) = 0 := by
    rw [P.lagrangianSecondDeriv_eq_sub μ lam hf hEq hIneq]
    have hfst : fstZ (p, dmu, dlam) = p := rfl
    have hs1 : snd1Z (p, dmu, dlam) = dmu := rfl; have hs2 : snd2Z (p, dmu, dlam) = dlam := rfl
    have h1' := congr_arg Prod.fst hker
    simp only [ContinuousLinearMap.prod_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_coe, hfst, hs1, hs2,
      Prod.fst_zero, Finset.sum_add_distrib] at h1'
    change _ = 0 at h1'
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    rw [← sum_active_eq_sum_all P x lam (fun j ↦ fderiv ℝ (fderiv ℝ (P.ineqCon j)) x p)
      (fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj)]
    have hμ0 : (∑ i : ιEq, snd1Z z₀ i • (fderiv ℝ (fderiv ℝ (P.eqCon i)) (fstZ z₀)) p) =
        ∑ i : ιEq, μ i • (fderiv ℝ (fderiv ℝ (P.eqCon i)) x) p := rfl
    have hlam0 : (∑ j : A, snd2Z z₀ j • (fderiv ℝ (fderiv ℝ (P.ineqCon j.val)) (fstZ z₀)) p) =
        ∑ j : A, lam j.val • (fderiv ℝ (fderiv ℝ (P.ineqCon j.val)) x) p := rfl
    have hfst0 : fstZ z₀ = x := rfl
    rw [hμ0, hlam0, hfst0] at h1'
    ext v
    have hv := congr_arg (fun L : StrongDual ℝ E ↦ L v) h1'
    simp only [sub_apply, add_apply, zero_apply] at hv ⊢
    linarith
  have hp0 : p = 0 := by
    by_contra hpne
    have hev := congr_arg (fun L : StrongDual ℝ E ↦ L p) h1_simp
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hev
    have hs1 : ∑ i, dmu i * fderiv ℝ (P.eqCon i) x p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hpeq i, mul_zero]
    have hs2 : ∑ j : A, dlam j * fderiv ℝ (P.ineqCon j.val) x p = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hpineq j.val j.property, mul_zero]
    linarith [hssosc.pos ((P.mem_activeKernel_iff).2 ⟨hpeq, hpineq⟩) hpne]
  rw [hp0, map_zero, zero_sub] at h1_simp
  obtain ⟨hdmu, hdlam⟩ := active_eq_zero_of_hasLICQ P hlicq dmu dlam
    (neg_eq_zero.1 (by abel_nf at h1_simp ⊢; exact h1_simp))
  exact Prod.ext hp0 (Prod.ext hdmu hdlam)

omit [FiniteDimensional ℝ E] in
private lemma multipliers_bounded_of_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x]
    {y : ℕ → E} {μ' : ℕ → ιEq → ℝ} {lam' : ℕ → ιIneq → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hkkt_n : ∀ n, P.IsKKTPoint (y n) (μ' n) (lam' n))
    {N₀ : ℕ} (hsub : ∀ n ≥ N₀, ∀ j, j ∉ P.activeSet x → lam' n j = 0) :
    ∃ R : ℝ, ∀ n, ‖((μ' n, fun j : {j : ιIneq // j ∈ P.activeSet x} ↦ lam' n j.val) :
      (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ))‖ ≤ R := by
  let A := {j : ιIneq // j ∈ P.activeSet x}
  let m : ℕ → (ιEq → ℝ) × (A → ℝ) := fun n ↦ (μ' n, fun j : A ↦ lam' n j.val)
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ n, max N₀ k ≤ n ∧ (k + 1 : ℝ) < ‖m n‖ := fun k ↦ by
    obtain ⟨n, hn⟩ := hnot (max (k + 1 : ℝ) (∑ j ∈ Finset.range (max N₀ k), ‖m j‖))
    refine ⟨n, ?_, (le_max_left _ _).trans_lt hn⟩
    by_contra hlt; exact not_le_of_gt hn ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (m j))
      (Finset.mem_range.2 (Nat.lt_of_not_ge hlt))).trans (le_max_right _ _))
  choose idx hge hnorm using hseq
  have hnp : ∀ k, 0 < ‖m (idx k)‖ := fun k ↦ lt_trans (Nat.cast_add_one_pos k) (hnorm k)
  let v : ℕ → (ιEq → ℝ) × (A → ℝ) := fun k ↦ ‖m (idx k)‖⁻¹ • m (idx k)
  obtain ⟨vlim, hvlim_mem, ψ, hψ_mono, hv_tend⟩ :=
    (isCompact_sphere (0 : (ιEq → ℝ) × (A → ℝ)) 1).tendsto_subseq (x := v) fun k ↦ by
      simp [v, norm_smul, inv_mul_cancel₀ (hnp k).ne']
  have hidx_tend : Tendsto (fun k ↦ y (idx (ψ k))) atTop (𝓝 x) := hy.comp <|
    (tendsto_atTop_mono (fun k ↦ (le_max_right N₀ k).trans (hge k)) tendsto_id).comp
      hψ_mono.tendsto_atTop
  have hs_tend : Tendsto (fun k ↦ ‖m (idx (ψ k))‖⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (inv_pos.2 (hnp (ψ k))).le)
      (fun k ↦ by
        rw [← one_div]; exact one_div_le_one_div_of_le (Nat.cast_add_one_pos _) (hnorm (ψ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
  have hlim0 : (0 : ℝ) • fderiv ℝ P.obj x - ((∑ i : ιEq, vlim.1 i • fderiv ℝ (P.eqCon i) x) +
      (∑ j : A, vlim.2 j • fderiv ℝ (P.ineqCon j.val) x)) = 0 :=
    tendsto_nhds_unique
      ((hs_tend.smul ((hf.continuousAt_fderiv (by norm_num)).tendsto.comp hidx_tend)).sub
        (tendsto_active_deriv_sums P hEq hIneq hidx_tend (fun j : A ↦ j.val) hv_tend))
      (tendsto_const_nhds.congr fun k ↦ by
        have hs := (hkkt_n (idx (ψ k))).stationarity
        rw [← sum_active_eq_sum_all P x (lam' (idx (ψ k)))
          (fun j ↦ fderiv ℝ (P.ineqCon j) (y (idx (ψ k))))
          (hsub _ ((le_max_left _ _).trans (hge (ψ k)))), sub_sub] at hs
        have hs' := congr_arg (fun L : StrongDual ℝ E ↦ ‖m (idx (ψ k))‖⁻¹ • L) hs
        simp only [smul_zero, smul_sub, smul_add, Finset.smul_sum, smul_smul] at hs'
        exact hs'.symm)
  rw [zero_smul, zero_sub, neg_eq_zero] at hlim0
  obtain ⟨h1, h2⟩ := active_eq_zero_of_hasLICQ P hlicq vlim.1 vlim.2 hlim0
  rw [Metric.mem_sphere, show vlim = 0 from Prod.ext h1 h2, dist_self] at hvlim_mem
  norm_num at hvlim_mem

/-- **Local uniqueness of KKT points under SSOSC and LICQ (Robinson)**:
at a $C^2$ KKT point satisfying LICQ, strict complementarity, and SSOSC, `(x, μ, lam)` is the
unique primal-dual KKT point in some neighborhood of `x`. -/
theorem exists_nhds_unique_kkt_of_ssosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam) :
    ∀ᶠ y in 𝓝 x, ∀ (μ' : ιEq → ℝ) (lam' : ιIneq → ℝ),
      P.IsKKTPoint y μ' lam' → y = x ∧ μ' = μ ∧ lam' = lam := by
  classical
  let A := {j : ιIneq // j ∈ P.activeSet x}; let lamA : A → ℝ := fun j ↦ lam j.val
  let z₀ : E × (ιEq → ℝ) × (A → ℝ) := (x, μ, lamA)
  let F : E × (ιEq → ℝ) × (A → ℝ) → StrongDual ℝ E × (ιEq → ℝ) × (A → ℝ) := fun z ↦
    (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
      (∑ j : A, z.2.2 j • fderiv ℝ (P.ineqCon j.val) z.1),
      fun i ↦ P.eqCon i z.1, fun j ↦ P.ineqCon j.val z.1)
  have hsum_lamA : (∑ j : A, lam j.val • fderiv ℝ (P.ineqCon j.val) x) =
      ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x :=
    sum_active_eq_sum_all P x lam (fun j ↦ fderiv ℝ (P.ineqCon j) x)
      fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj
  have hFz₀ : F z₀ = 0 := by
    have hfeas := (P.isFeasible_iff x).1 ((P.isKKTPoint_iff x μ lam).1 hkkt).1
    exact Prod.ext (by dsimp [F, z₀, lamA]; rw [hsum_lamA]; exact hkkt.stationarity)
      (Prod.ext (funext fun i ↦ hfeas.1 i) (funext fun j ↦ (P.mem_activeSet_iff).1 j.property))
  obtain ⟨DF, hDF, hinj⟩ :=
    active_kkt_system_hasFDerivAt_and_injective P hf hEq hIneq hlicq hkkt hssosc
  have hisol := local_zero_isolated_of_injective_fderiv hDF hFz₀ hinj
  by_contra hnot; rw [Metric.eventually_nhds_iff] at hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y : E, dist y x < 1 / (n + 1 : ℝ) ∧ ∃ (μ' : ιEq → ℝ) (lam' : ιIneq → ℝ),
      P.IsKKTPoint y μ' lam' ∧ ¬ (y = x ∧ μ' = μ ∧ lam' = lam) := fun n ↦ by
    obtain ⟨y, hy, μ', lam', hk, hne⟩ :=
      hnot (1 / (n + 1 : ℝ)) (one_div_pos.2 (Nat.cast_add_one_pos n))
    exact ⟨y, hy, μ', lam', hk, fun ⟨h1, h2, h3⟩ ↦ hne h1 h2 h3⟩
  choose y hdist μ' lam' hkkt_n hne_n using hseq
  have hy_tend : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hy_tend.eventually (P.eventually_activeSet_subset fun j ↦ (hIneq j).continuousAt))
  have hsub : ∀ n ≥ N₀, ∀ j, j ∉ P.activeSet x → lam' n j = 0 := fun n hn j hj ↦
    (hkkt_n n).lam_eq_zero_of_not_mem_activeSet fun hm ↦ hj (hN₀ n hn hm)
  obtain ⟨R, hR⟩ := multipliers_bounded_of_hasLICQ P hf hEq hIneq hlicq hy_tend hkkt_n hsub
  let m : ℕ → (ιEq → ℝ) × (A → ℝ) := fun n ↦ (μ' n, fun j : A ↦ lam' n j.val)
  obtain ⟨mlim, _, φ, hφ_mono, hm_tend⟩ :=
    (isCompact_closedBall (0 : (ιEq → ℝ) × (A → ℝ)) R).tendsto_subseq
      (fun n ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR n)
  have hyφ_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 x) := hy_tend.comp hφ_mono.tendsto_atTop
  have hstat_ev : ∀ᶠ k in atTop, fderiv ℝ P.obj (y (φ k)) -
      ((∑ i : ιEq, μ' (φ k) i • fderiv ℝ (P.eqCon i) (y (φ k))) +
        (∑ j : A, lam' (φ k) j.val • fderiv ℝ (P.ineqCon j.val) (y (φ k)))) = 0 := by
    filter_upwards [eventually_ge_atTop N₀] with k hk
    rw [sum_active_eq_sum_all P x (lam' (φ k)) (fun j ↦ fderiv ℝ (P.ineqCon j) (y (φ k)))
      (hsub (φ k) (hk.trans (hφ_mono.id_le k))), ← sub_sub]
    exact (hkkt_n (φ k)).stationarity
  have hlim0 : fderiv ℝ P.obj x - ((∑ i : ιEq, mlim.1 i • fderiv ℝ (P.eqCon i) x) +
      (∑ j : A, mlim.2 j • fderiv ℝ (P.ineqCon j.val) x)) = 0 :=
    tendsto_nhds_unique (((hf.continuousAt_fderiv (by norm_num)).tendsto.comp hyφ_tend).sub
      (tendsto_active_deriv_sums P hEq hIneq hyφ_tend (fun j : A ↦ j.val) hm_tend))
      (tendsto_const_nhds.congr' (hstat_ev.mono fun _ h ↦ h.symm))
  have hmlim_eq : mlim = (μ, lamA) := by
    have hsum_d : (∑ i, (mlim.1 - μ) i • fderiv ℝ (P.eqCon i) x) +
        (∑ j : A, (mlim.2 - lamA) j • fderiv ℝ (P.ineqCon j.val) x) = 0 := by
      have hst := hkkt.stationarity; rw [← hsum_lamA, sub_sub] at hst
      have hd := congr_arg₂ (· - ·) hst hlim0; simp only [sub_self] at hd
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, lamA]
      abel_nf at hd ⊢; exact hd
    obtain ⟨hμ, hl⟩ := active_eq_zero_of_hasLICQ P hlicq (mlim.1 - μ) (mlim.2 - lamA) hsum_d
    exact Prod.ext (sub_eq_zero.1 hμ) (sub_eq_zero.1 hl)
  have hz_tend : Tendsto (fun k ↦ (y (φ k), m (φ k))) atTop (𝓝 z₀) :=
    hyφ_tend.prodMk_nhds (hmlim_eq ▸ hm_tend)
  have hpos_ev : ∀ᶠ k in atTop, ∀ j : A, 0 < lam' (φ k) j.val :=
    Filter.eventually_all.2 fun j ↦ (((continuous_apply j).comp continuous_snd).tendsto (μ, lamA)
      |>.comp (hmlim_eq ▸ hm_tend)).eventually (Ioi_mem_nhds (hstrict.pos j.property))
  obtain ⟨k, hge, hisol_k, hpos_k, hstat_k⟩ :=
    ((eventually_ge_atTop N₀).and ((hz_tend.eventually hisol).and (hpos_ev.and hstat_ev))).exists
  have hzk : (y (φ k), m (φ k)) = z₀ := hisol_k <| by
    have hf_k := (P.isFeasible_iff (y (φ k))).1 ((P.isKKTPoint_iff _ _ _).1 (hkkt_n (φ k))).1
    exact Prod.ext (by dsimp only [F, m]; rw [sub_sub]; exact hstat_k)
      (Prod.ext (funext fun i ↦ hf_k.1 i) (funext fun j ↦
        (mul_eq_zero.1 ((hkkt_n (φ k)).compl_slackness j.val)).resolve_left (hpos_k j).ne'))
  exact hne_n (φ k) ⟨congr_arg Prod.fst hzk, congr_arg (fun z ↦ z.2.1) hzk, funext fun j ↦ by
    by_cases hj : j ∈ P.activeSet x
    · exact congr_fun (congr_arg (fun z ↦ z.2.2) hzk) ⟨j, hj⟩
    · rw [hsub (φ k) (hge.trans (hφ_mono.id_le k)) j hj, hkkt.lam_eq_zero_of_not_mem_activeSet hj]⟩

/-- **Isolated local minimizer under SSOSC and LICQ (Robinson)**:
at a $C^2$ KKT point satisfying LICQ, strict complementarity, and SSOSC, `x` is an isolated local
minimizer of `P.obj` on `P.feasibleSet`. -/
theorem isIsolatedLocalMinOn_of_ssosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam) : IsIsolatedLocalMinOn P.obj P.feasibleSet x := by
  refine ⟨(P.mem_feasibleSet_iff).2 ((P.isKKTPoint_iff x μ lam).1 hkkt).1,
    P.isLocalMinOn_of_ssosc hf hEq hIneq hkkt hstrict hssosc, ?_⟩
  filter_upwards [P.exists_nhds_unique_kkt_of_ssosc hf hEq hIneq hlicq hkkt hstrict hssosc,
    hlicq.eventually_of_contDiffAt (fun i ↦ (hEq i).of_le one_le_two)
      (fun j ↦ (hIneq j).of_le one_le_two),
    (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
    Filter.eventually_all.2 fun i ↦ ((hEq i).eventually (by norm_num)).mono fun _ h ↦
      h.of_le one_le_two,
    Filter.eventually_all.2 fun j ↦ ((hIneq j).eventually (by norm_num)).mono fun _ h ↦
      h.of_le one_le_two] with y hyu hyl hyf hye hyi hyfeas hymin
  obtain ⟨μ', lam', hk'⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    ((P.mem_feasibleSet_iff).1 hyfeas) hymin hyf hye hyi hyl
  exact (hyu μ' lam' hk').1

/-- Matrix-form isolated local minimizer theorem under SSOSC and LICQ on `EuclideanSpace ℝ ι`. -/
theorem isIsolatedLocalMinOn_of_ssosc_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam)
    (hpd : ∀ p : ι → ℝ, WithLp.toLp 2 p ∈ P.activeKernel x → p ≠ 0 →
      0 < p ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ p)) :
    IsIsolatedLocalMinOn P.obj P.feasibleSet x :=
  P.isIsolatedLocalMinOn_of_ssosc hf hEq hIneq hlicq hkkt hstrict
    ((P.hasSSOSC_iff_matrix x μ lam).2 hpd)
end IsolatedMinimizer

end NonlinearProgram

/-! ### 7. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_proj2 (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

private lemma dist_toLp_half_lt {r : ℝ} (hr : 0 < r) :
    dist (WithLp.toLp 2 ![r / 2, 0] : R2) 0 < r := by
  rw [dist_zero_right, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq (half_pos hr).le, half_lt_self hr]

private lemma single_coord_hasLICQ (i : Fin 2) (f : R2 → ℝ) (x : R2) :
    (NonlinearProgram.mk f (isEmptyElim : Empty → R2 → ℝ)
      (fun _ : Fin 1 ↦ fun y : R2 ↦ y i)).HasLICQ x := by
  let P : NonlinearProgram R2 Empty (Fin 1) := ⟨f, isEmptyElim, fun _ y ↦ y i⟩
  rw [P.hasLICQ_iff_forall_sum_eq_zero x]; intro _ lam _ hsum
  have hsum' : lam 0 • proj2 i = 0 := by simpa [P, fderiv_proj2] using hsum
  have h0 : lam 0 = 0 := by
    simpa [proj2_apply] using
      congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single i (1 : ℝ))) hsum'
  exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact h0⟩

/-- **Positive SSOSC witness with indefinite full Lagrangian Hessian**:
$\min \{ x_0 + x_1^2 - 2 x_0^2 \mid x_0 \ge 0 \}$ at $(0, 0)$ with $\lambda_0 = 1$ satisfies
LICQ, KKT, strict complementarity, and SSOSC (hence is strict and isolated), though its full
Lagrangian Hessian $\mathrm{diag}(-4, 2)$ is indefinite. -/
theorem exists_ssosc_indefinite_hessian_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      ContDiff ℝ 2 P.obj ∧ (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧
      (0 : Fin 1) ∈ P.activeSet x ∧ P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧
      P.HasStrictComplementarity x lam ∧ P.HasSSOSC x isEmptyElim lam ∧
      P.lagrangianSecondDeriv x isEmptyElim lam
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) < 0 ∧
      0 < P.lagrangianSecondDeriv x isEmptyElim lam
        (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![0, 1]) ∧
      IsStrictLocalMinOn P.obj P.feasibleSet x ∧ IsIsolatedLocalMinOn P.obj P.feasibleSet x := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ y 0 + (y 1) ^ 2 - 2 * (y 0) ^ 2, isEmptyElim, fun _ y ↦ y 0⟩
  let x : R2 := 0; let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hobj_cd : ContDiff ℝ 2 P.obj := ((proj2 0).contDiff.add ((proj2 1).contDiff.pow 2)).sub
    (contDiff_const.mul ((proj2 0).contDiff.pow 2))
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ (proj2 0).contDiff
  have hact : (0 : Fin 1) ∈ P.activeSet x := by rw [P.mem_activeSet_iff]; rfl
  have hf_d : ∀ y : R2,
      fderiv ℝ P.obj y = proj2 0 + (2 * y 1) • proj2 1 - (2 : ℝ) • ((2 * y 0) • proj2 0) :=
    fun y ↦ (((proj2 0).hasFDerivAt.fun_add (hasFDerivAt_coord_sq 1 y)).fun_sub
      ((hasFDerivAt_coord_sq 0 y).const_smul (2 : ℝ))).fderiv
  have hkkt : P.IsKKTPoint x isEmptyElim lam := (P.isKKTPoint_iff x isEmptyElim lam).2
    ⟨(P.isFeasible_iff x).2 ⟨isEmptyElim, fun _ ↦ by simp [P, x]⟩, fun _ ↦ zero_le_one,
      fun _ ↦ by simp [P, x], by simp [P, hf_d, fderiv_proj2, x, lam]⟩
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P.lagrangian z isEmptyElim lam) y) =
      fun y : R2 ↦ (2 * y 1) • proj2 1 - (2 : ℝ) • ((2 * y 0) • proj2 0) := by
    ext y v
    rw [P.fderiv_lagrangian isEmptyElim lam (hobj_cd.differentiable (by norm_num) y)
      isEmptyElim (fun j ↦ (hineq_cd j).differentiable (by norm_num) y)]
    simp [P, hf_d, fderiv_proj2, lam]; ring
  have hL2 : P.lagrangianSecondDeriv x isEmptyElim lam =
      ((2 : ℝ) • proj2 1).smulRight (proj2 1) -
        (2 : ℝ) • (((2 : ℝ) • proj2 0).smulRight (proj2 0)) := by
    rw [P.lagrangianSecondDeriv_def, hL_d]
    exact ((((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 1)).fun_sub
      ((((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 0)).const_smul (2 : ℝ))).fderiv
  have hssosc : P.HasSSOSC x isEmptyElim lam := fun p hp hne ↦ by
    have hp0 : p 0 = 0 := by
      simpa [P, fderiv_proj2, proj2_apply] using ((P.mem_activeKernel_iff).1 hp).2 0 hact
    have hp1 : p 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> [exact hp0; exact h1])
    rw [hL2]
    have hv : (((2 : ℝ) • proj2 1).smulRight (proj2 1) -
        (2 : ℝ) • (((2 : ℝ) • proj2 0).smulRight (proj2 0))) p p =
        2 * (p 1) ^ 2 - 4 * (p 0) ^ 2 := by simp; ring
    rw [hv, hp0]; linarith [sq_pos_of_ne_zero hp1]
  have hsc : P.HasStrictComplementarity x lam := fun _ _ ↦ zero_lt_one
  refine ⟨P, x, lam, hobj_cd, hineq_cd, hact, single_coord_hasLICQ 0 P.obj x, hkkt, hsc, hssosc,
    by rw [hL2]; norm_num [proj2_apply], by rw [hL2]; norm_num [proj2_apply],
    P.isStrictLocalMinOn_of_ssosc hobj_cd.contDiffAt isEmptyElim
      (fun j ↦ (hineq_cd j).contDiffAt) hkkt hsc hssosc,
    P.isIsolatedLocalMinOn_of_ssosc hobj_cd.contDiffAt isEmptyElim
      (fun j ↦ (hineq_cd j).contDiffAt) (single_coord_hasLICQ 0 P.obj x) hkkt hsc hssosc⟩

/-- **Negative strict-complementarity witness**:
$\min \{ x_0^2 + x_1^2 \mid x_0 \ge 0 \}$ at $(0, 0)$ satisfies LICQ and KKT with active
constraint $x_0 = 0$ and unique multiplier $\lambda_0 = 0$. -/
theorem exists_kkt_licq_not_hasStrictComplementarity_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      (0 : Fin 1) ∈ P.activeSet x ∧ P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧
      ¬ P.HasStrictComplementarity x lam := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ (y 0) ^ 2 + (y 1) ^ 2, isEmptyElim, fun _ y ↦ y 0⟩
  let x : R2 := 0; have hact : (0 : Fin 1) ∈ P.activeSet x := by rw [P.mem_activeSet_iff]; rfl
  have hf0 : fderiv ℝ P.obj x = 0 := by
    have hx0 : x 0 = 0 := rfl; have hx1 : x 1 = 0 := rfl
    simpa [P, hx0, hx1] using ((hasFDerivAt_coord_sq 0 x).fun_add (hasFDerivAt_coord_sq 1 x)).fderiv
  exact ⟨P, x, 0, hact, single_coord_hasLICQ 0 P.obj x, (P.isKKTPoint_iff x isEmptyElim 0).2
    ⟨(P.isFeasible_iff x).2 ⟨isEmptyElim, fun _ ↦ by simp [P, x]⟩, fun _ ↦ le_rfl,
      fun _ ↦ by simp, by simp [hf0]⟩, fun hsc ↦ lt_irrefl (0 : ℝ) (hsc 0 hact)⟩

/-- **Sharpness witness for SSOSC**:
$\min \{ x_1 + x_1^2 \mid x_1 \ge 0 \}$ at $(0, 0)$ with $\lambda_0 = 1$ satisfies LICQ, KKT,
and strict complementarity ($C^\infty$), yet curvature vanishes along $(1, 0)$ so SSOSC fails
and $(0, 0)$ is neither strict nor isolated. -/
theorem exists_kkt_strict_compl_not_isIsolatedLocalMinOn_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      ContDiff ℝ 2 P.obj ∧ (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧
      P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧ P.HasStrictComplementarity x lam ∧
      ¬ P.HasSSOSC x isEmptyElim lam ∧ ¬ IsStrictLocalMinOn P.obj P.feasibleSet x ∧
      ¬ IsIsolatedLocalMinOn P.obj P.feasibleSet x := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ y 1 + (y 1) ^ 2, isEmptyElim, fun _ y ↦ y 1⟩
  let x : R2 := 0; let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hobj_cd : ContDiff ℝ 2 P.obj := (proj2 1).contDiff.add ((proj2 1).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ (proj2 1).contDiff
  have hf_d : ∀ y : R2, fderiv ℝ P.obj y = proj2 1 + (2 * y 1) • proj2 1 := fun y ↦
    ((proj2 1).hasFDerivAt.fun_add (hasFDerivAt_coord_sq 1 y)).fderiv
  have hkkt : P.IsKKTPoint x isEmptyElim lam := (P.isKKTPoint_iff x isEmptyElim lam).2
    ⟨(P.isFeasible_iff x).2 ⟨isEmptyElim, fun _ ↦ by simp [P, x]⟩, fun _ ↦ zero_le_one,
      fun _ ↦ by simp [P, x], by simp [P, hf_d, fderiv_proj2, x, lam]⟩
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P.lagrangian z isEmptyElim lam) y) =
      fun y : R2 ↦ (2 * y 1) • proj2 1 := by
    ext y v
    rw [P.fderiv_lagrangian isEmptyElim lam (hobj_cd.differentiable (by norm_num) y)
      isEmptyElim (fun j ↦ (hineq_cd j).differentiable (by norm_num) y)]
    simp [P, hf_d, fderiv_proj2, lam]
  have hnot_ssosc : ¬ P.HasSSOSC x isEmptyElim lam := fun hssosc ↦ by
    let e0 : R2 := WithLp.toLp 2 ![1, 0]
    have hk : e0 ∈ P.activeKernel x := (P.mem_activeKernel_iff).2 ⟨isEmptyElim, fun _ _ ↦ by
      change fderiv ℝ (fun y : R2 ↦ y 1) x e0 = 0; rw [fderiv_proj2]; rfl⟩
    have hne : e0 ≠ 0 := fun h0 ↦ by
      have : (1 : ℝ) = 0 := congr_arg (fun v : R2 ↦ v 0) h0; norm_num at this
    have hd : fderiv ℝ (fun y : R2 ↦ (2 * y 1) • proj2 1) x =
        ((2 : ℝ) • proj2 1).smulRight (proj2 1) :=
      (((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 1)).fderiv
    have hp := hssosc.pos hk hne
    rw [P.lagrangianSecondDeriv_apply, hL_d, hd] at hp; norm_num [proj2_apply, e0] at hp
  have hmin : ∀ t : ℝ, (WithLp.toLp 2 ![t, 0] : R2) ∈ P.feasibleSet ∧
      P.obj (WithLp.toLp 2 ![t, 0]) = 0 ∧
      IsLocalMinOn P.obj P.feasibleSet (WithLp.toLp 2 ![t, 0]) := fun t ↦ by
    let y : R2 := WithLp.toLp 2 ![t, 0]
    refine ⟨(P.mem_feasibleSet_iff).2 ((P.isFeasible_iff y).2
      ⟨isEmptyElim, fun _ ↦ by simp [P, y]⟩), by simp [P], ?_⟩
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun z hz ↦ ?_
    have hz1 : 0 ≤ z 1 := ((P.isFeasible_iff z).1 ((P.mem_feasibleSet_iff).1 hz)).2 0
    rw [show P.obj y = 0 by simp [P, y]]; change 0 ≤ z 1 + (z 1) ^ 2; positivity
  refine ⟨P, x, lam, hobj_cd, hineq_cd, single_coord_hasLICQ 1 P.obj x, hkkt,
    fun _ _ ↦ zero_lt_one, hnot_ssosc, fun hst ↦ ?_, fun hiso ↦ ?_⟩
  · obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hst.2
    have hlt := hb (dist_toLp_half_lt hr) (hmin (r / 2)).1 fun h0 ↦ by
      have : r / 2 = 0 := congr_arg (fun v : R2 ↦ v 0) h0; linarith [half_pos hr]
    rw [show P.obj x = 0 by simp [P, x], (hmin (r / 2)).2.1] at hlt; exact lt_irrefl 0 hlt
  · obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hiso.2.2
    have : r / 2 = 0 := congr_arg (fun v : R2 ↦ v 0)
      (hb (dist_toLp_half_lt hr) (hmin (r / 2)).1 (hmin (r / 2)).2.2)
    linarith [half_pos hr]

end Witnesses

end Optimization
