module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Parametric KKT Sensitivity and Tangent-Projected Hessian Linearization

Smooth parametric sensitivity theory (Fiacco 1976; Robinson 1980; Bonnans–Shapiro 2000) for
constrained nonlinear programs $\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$:

1. **Active KKT system and invertible linearization**: `activeKKTMap`, its Fréchet derivative
   `activeKKTDeriv` at a $C^2$ KKT point, injectivity under LICQ and SSOSC, and finite-dimensional
   `Module.finrank` upgrade to `activeKKTEquiv`.
2. **Filter multiplier convergence and exact active-set stability**: automatic local KKT
   multiplier existence/uniqueness along perturbed local-minimizer filters under LICQ,
   sequential-compactness-free multiplier convergence on normed spaces via antilipschitz
   injectivity, and exact active-set stability $\mathcal{A}(y_u) = \mathcal{A}(x)$ under strict
   complementarity.
3. **First-order perturbation expansion and parametric differentiability**: `primalKKTInv` and
   Fréchet differentiability of parametric KKT trajectories and constrained local minimizers.
4. **Hilbert-space tangent-projected Lagrangian Hessian inverse and tilt sensitivity**:
   `tangentHessianInv`, variational uniqueness, symmetry, nonnegativity, Riesz bridge to
   `activeKKTEquiv.symm`, and linear / $C^1$ gradient-perturbed tilt sensitivity corollaries.
5. **Concrete witnesses**: nonlinear active unit-disk program on `EuclideanSpace ℝ (Fin 2)` and
   non-differentiable tilt minimizer $v \mapsto \max(-v, 0)$ on `ℝ` without strict complementarity.

## Main declarations

- `Optimization.NonlinearProgram.activeKKTMap`, `Optimization.NonlinearProgram.activeKKTDeriv`,
  `Optimization.NonlinearProgram.hasFDerivAt_activeKKTMap`,
  `Optimization.NonlinearProgram.injective_activeKKTDeriv`,
  `Optimization.NonlinearProgram.bijective_activeKKTDeriv`,
  `Optimization.NonlinearProgram.activeKKTEquiv`,
  `Optimization.NonlinearProgram.hasFDerivAt_activeKKTMap_equiv`.
- `Optimization.NonlinearProgram.eventually_existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ`,
  `Optimization.NonlinearProgram.tendsto_multipliers_of_isKKTPoint_hasLICQ`,
  `Optimization.NonlinearProgram.eventually_activeSet_eq_of_isKKTPoint_hasLICQ`,
  `Optimization.NonlinearProgram.exists_tendsto_multipliers_of_isLocalMinOn_hasLICQ`,
  `Optimization.NonlinearProgram.eventually_activeSet_eq_of_isLocalMinOn_hasLICQ`.
- `Optimization.NonlinearProgram.primalKKTInv`,
  `Optimization.NonlinearProgram.hasFDerivAt_primal_dual_of_eventually_isKKTPoint`,
  `Optimization.NonlinearProgram.hasFDerivAt_of_eventually_isKKTPoint`,
  `Optimization.NonlinearProgram.hasFDerivAt_of_eventually_isLocalMinOn`.
- `Optimization.NonlinearProgram.activeKKTEquiv_symm_fst_mem_activeKernel`,
  `Optimization.NonlinearProgram.lagrangianSecondDeriv_activeKKTEquiv_symm_fst`,
  `Optimization.NonlinearProgram.eq_activeKKTEquiv_symm_neg_toDual_fst_iff`,
  `Optimization.NonlinearProgram.tangentHessianInv`,
  `Optimization.NonlinearProgram.tangentHessianInv_mem_activeKernel`,
  `Optimization.NonlinearProgram.lagrangianSecondDeriv_tangentHessianInv`,
  `Optimization.NonlinearProgram.eq_tangentHessianInv_iff`,
  `Optimization.NonlinearProgram.isSymmetric_tangentHessianInv`,
  `Optimization.NonlinearProgram.inner_tangentHessianInv_left`,
  `Optimization.NonlinearProgram.inner_tangentHessianInv_self_nonneg`,
  `Optimization.NonlinearProgram.activeKKTEquiv_symm_fst_eq_tangentHessianInv`,
  `Optimization.NonlinearProgram.activeKKTEquiv_symm_fst_eq_neg_tangentHessianInv`,
  `Optimization.NonlinearProgram.primalKKTInv_comp_toDual_eq_tangentHessianInv`,
  `Optimization.NonlinearProgram.hasFDerivAt_of_linear_tilt_sub`,
  `Optimization.NonlinearProgram.hasFDerivAt_of_linear_tilt`,
  `Optimization.NonlinearProgram.hasFDerivAt_of_gradient_perturbation_at`,
  `Optimization.NonlinearProgram.hasFDerivAt_of_gradient_perturbation`.
- `Optimization.exists_nonlinear_active_tangentHessianInv_fin2`,
  `Optimization.exists_not_strict_compl_nondiff_tilt_minimizer_real`.

## References

* Koulik Khamaru, *Stochastic Optimization with Constraints: A Non-asymptotic Instance-Dependent
  Analysis*, arXiv:2404.00042 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization

namespace NonlinearProgram

/-! ### 1. Active KKT System and Invertible Linearization -/

section ActiveSumHelper
private lemma sum_active_eq_sum_all {E ιEq ιIneq M : Type*} [Fintype ιIneq] [AddCommMonoid M]
    [Module ℝ M] (P : NonlinearProgram E ιEq ιIneq) (x : E)
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x] (lam : ιIneq → ℝ) (v : ιIneq → M)
    (hzero : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    (∑ j : {j : ιIneq // j ∈ P.activeSet x}, lam j.val • v j.val) = ∑ j : ιIneq, lam j • v j := by
  have hi : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ P.activeSet x), lam j • v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_filter.1 hj).2, zero_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x),
    hi, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x))
    (p := fun j : ιIneq ↦ j ∈ P.activeSet x) (fun _ ↦ by simp) (fun j ↦ lam j • v j)).symm
end ActiveSumHelper

section ActiveKKTMapDef
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]

/-- The **active KKT system map** at reference point `x`, sending `(y, μ', lamA)` to the
Lagrangian stationarity residual together with equality and active-inequality values at `y`. -/
noncomputable def activeKKTMap (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (z : E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :
    StrongDual ℝ E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ) :=
  (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
      (∑ᶠ j : {j : ιIneq // j ∈ P.activeSet x}, z.2.2 j • fderiv ℝ (P.ineqCon j.val) z.1),
    fun i ↦ P.eqCon i z.1, fun j ↦ P.ineqCon j.val z.1)

/-- Definitional unfolding of `NonlinearProgram.activeKKTMap`. -/
theorem activeKKTMap_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.activeKKTMap x = fun z ↦
      (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
          (∑ᶠ j : {j : ιIneq // j ∈ P.activeSet x}, z.2.2 j • fderiv ℝ (P.ineqCon j.val) z.1),
        fun i ↦ P.eqCon i z.1, fun j ↦ P.ineqCon j.val z.1) := rfl

@[simp, grind =] theorem activeKKTMap_apply (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (z : E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :
    P.activeKKTMap x z =
      (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
          (∑ᶠ j : {j : ιIneq // j ∈ P.activeSet x}, z.2.2 j • fderiv ℝ (P.ineqCon j.val) z.1),
        fun i ↦ P.eqCon i z.1, fun j ↦ P.ineqCon j.val z.1) := rfl
end ActiveKKTMapDef

section ActiveKKTDefs
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma active_eq_zero_of_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x] (hlicq : P.HasLICQ x)
    (dmu : ιEq → ℝ) (dlam : {j : ιIneq // j ∈ P.activeSet x} → ℝ)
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

private lemma hasFDerivAt_fderiv_of_contDiffAt {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
  ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma hasFDerivAt_sum_smul_fderiv {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype ι] {z₀ : Z} (pE : Z →L[ℝ] E) (pM : Z →L[ℝ] (ι → ℝ)) {g : ι → E → ℝ}
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (pE z₀)) :
    HasFDerivAt (fun z ↦ ∑ i, pM z i • fderiv ℝ (g i) (pE z))
      (∑ i, (pM z₀ i • ((fderiv ℝ (fderiv ℝ (g i)) (pE z₀)).comp pE) +
        ((ContinuousLinearMap.proj i).comp pM).smulRight (fderiv ℝ (g i) (pE z₀)))) z₀ :=
  HasFDerivAt.fun_sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp pM).hasFDerivAt.fun_smul
      ((hasFDerivAt_fderiv_of_contDiffAt (hg i)).comp z₀ pE.hasFDerivAt)

/-- Every KKT point `(x, μ, lam)` is a zero of `P.activeKKTMap x` upon restricting `lam` to
`P.activeSet x`. -/
theorem activeKKTMap_eq_zero_of_isKKTPoint {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : P.IsKKTPoint x μ lam) :
    P.activeKKTMap x (x, μ, fun j ↦ lam j.val) = 0 := by
  classical
  have hfeas := (P.isFeasible_iff x).1 ((P.isKKTPoint_iff x μ lam).1 hkkt).1
  have hsum := sum_active_eq_sum_all P x lam (fun j ↦ fderiv ℝ (P.ineqCon j) x)
    fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj
  refine Prod.ext ?_ (Prod.ext (funext fun i ↦ hfeas.1 i)
    (funext fun j ↦ (P.mem_activeSet_iff).1 j.property))
  dsimp only [activeKKTMap]; rw [finsum_eq_sum_of_fintype, hsum]; exact hkkt.stationarity

/-- The **linearized active KKT operator** at `(x, μ, lam)` on
`E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)`. -/
noncomputable def activeKKTDeriv (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    (E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) →L[ℝ]
      (StrongDual ℝ E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :=
  let A := {j : ιIneq // j ∈ P.activeSet x}; let Z := E × (ιEq → ℝ) × (A → ℝ)
  let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (A → ℝ))
  let snd1Z := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (A → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ)))
  let snd2Z := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (A → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ)))
  let sumAct : Z →L[ℝ] StrongDual ℝ E :=
    { toFun := fun w ↦ ∑ᶠ j : A, w.2.2 j • fderiv ℝ (P.ineqCon j.val) x
      map_add' := fun u v ↦ by
        classical
        let clmSum : Z →L[ℝ] StrongDual ℝ E :=
          ∑ j : A, ((ContinuousLinearMap.proj j).comp snd2Z).smulRight (fderiv ℝ
              (P.ineqCon j.val) x)
        have heq : ∀ w : Z, (∑ᶠ j : A, w.2.2 j • fderiv ℝ (P.ineqCon j.val) x) = clmSum w :=
          fun w ↦ by rw [finsum_eq_sum_of_fintype]; ext z; simp [clmSum, snd2Z]; rfl
        rw [heq, heq, heq, map_add]
      map_smul' := fun c v ↦ by
        classical
        let clmSum : Z →L[ℝ] StrongDual ℝ E :=
          ∑ j : A, ((ContinuousLinearMap.proj j).comp snd2Z).smulRight (fderiv ℝ
              (P.ineqCon j.val) x)
        have heq : ∀ w : Z, (∑ᶠ j : A, w.2.2 j • fderiv ℝ (P.ineqCon j.val) x) = clmSum w :=
          fun w ↦ by rw [finsum_eq_sum_of_fintype]; ext z; simp [clmSum, snd2Z]; rfl
        rw [heq, heq, map_smul, RingHom.id_apply]
      cont := by
        classical
        let clmSum : Z →L[ℝ] StrongDual ℝ E :=
          ∑ j : A, ((ContinuousLinearMap.proj j).comp snd2Z).smulRight (fderiv ℝ
              (P.ineqCon j.val) x)
        have heq : (fun w : Z ↦ ∑ᶠ j : A, w.2.2 j • fderiv ℝ (P.ineqCon j.val) x) = clmSum :=
          funext fun w ↦ by rw [finsum_eq_sum_of_fintype]; ext z; simp [clmSum, snd2Z]; rfl
        rw [heq]; exact clmSum.continuous }
  (((P.lagrangianSecondDeriv x μ lam).comp fstZ -
      (∑ i : ιEq, ((ContinuousLinearMap.proj i).comp snd1Z).smulRight (fderiv ℝ (P.eqCon i) x)) -
      sumAct).prod
    ((ContinuousLinearMap.pi fun i : ιEq ↦ (fderiv ℝ (P.eqCon i) x).comp fstZ).prod
      (ContinuousLinearMap.pi fun j : A ↦ (fderiv ℝ (P.ineqCon j.val) x).comp fstZ)))

/-- Definitional evaluation formula for `NonlinearProgram.activeKKTDeriv`. -/
theorem activeKKTDeriv_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (w : E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :
    P.activeKKTDeriv x μ lam w =
      (P.lagrangianSecondDeriv x μ lam w.1 - (∑ i : ιEq, w.2.1 i • fderiv ℝ (P.eqCon i) x) -
          (∑ᶠ j : {j : ιIneq // j ∈ P.activeSet x}, w.2.2 j • fderiv ℝ (P.ineqCon j.val) x),
        fun i ↦ fderiv ℝ (P.eqCon i) x w.1, fun j ↦ fderiv ℝ (P.ineqCon j.val) x w.1) := by
  ext <;> simp [activeKKTDeriv]

@[simp, grind =] theorem activeKKTDeriv_apply (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (w : E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :
    P.activeKKTDeriv x μ lam w =
      (P.lagrangianSecondDeriv x μ lam w.1 - (∑ i : ιEq, w.2.1 i • fderiv ℝ (P.eqCon i) x) -
          (∑ᶠ j : {j : ιIneq // j ∈ P.activeSet x}, w.2.2 j • fderiv ℝ (P.ineqCon j.val) x),
        fun i ↦ fderiv ℝ (P.eqCon i) x w.1, fun j ↦ fderiv ℝ (P.ineqCon j.val) x w.1) :=
  P.activeKKTDeriv_def x μ lam w

/-- At a $C^2$ KKT point `(x, μ, lam)`, `P.activeKKTMap x` has Fréchet derivative
`P.activeKKTDeriv x μ lam` at `(x, μ, fun j ↦ lam j.1)`. -/
theorem hasFDerivAt_activeKKTMap (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hkkt : P.IsKKTPoint x μ lam) :
    HasFDerivAt (P.activeKKTMap x) (P.activeKKTDeriv x μ lam) (x, μ, fun j ↦ lam j.val) := by
  classical
  let A := {j : ιIneq // j ∈ P.activeSet x}
  let Z := E × (ιEq → ℝ) × (A → ℝ); let z₀ : Z := (x, μ, fun j : A ↦ lam j.val)
  let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (A → ℝ))
  let snd1Z := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (A → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ)))
  let snd2Z := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (A → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ)))
  have hdf := (hasFDerivAt_fderiv_of_contDiffAt hf).comp z₀ fstZ.hasFDerivAt
  have hd2 := hasFDerivAt_pi.2 fun i : ιEq ↦
    ((hEq i).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
  have hd3 := hasFDerivAt_pi.2 fun j : A ↦
    ((hIneq j.val).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
  have hraw := (((hdf.fun_sub (hasFDerivAt_sum_smul_fderiv (z₀ := z₀) fstZ snd1Z hEq)).fun_sub
    (hasFDerivAt_sum_smul_fderiv (z₀ := z₀) fstZ snd2Z fun j : A ↦ hIneq j.val)).prodMk
    (hd2.prodMk hd3))
  have hmap_eq : P.activeKKTMap x = fun z : Z ↦
      (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
          (∑ j : A, z.2.2 j • fderiv ℝ (P.ineqCon j.val) z.1),
        fun i ↦ P.eqCon i z.1, fun j ↦ P.ineqCon j.val z.1) :=
    funext fun z ↦ by rw [P.activeKKTMap_apply, finsum_eq_sum_of_fintype]
  rw [hmap_eq]
  refine hraw.congr_fderiv (ContinuousLinearMap.ext fun ⟨p, dmu, dlam⟩ ↦ Prod.ext ?_ rfl)
  have hlam_sum : (∑ j : A, lam j.val • fderiv ℝ (fderiv ℝ (P.ineqCon j.val)) x p) =
      ∑ j : ιIneq, lam j • fderiv ℝ (fderiv ℝ (P.ineqCon j)) x p :=
    sum_active_eq_sum_all P x lam (fun j ↦ fderiv ℝ (fderiv ℝ (P.ineqCon j)) x p)
      fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj
  ext v
  simp only [P.activeKKTDeriv_apply, finsum_eq_sum_of_fintype,
    P.lagrangianSecondDeriv_eq_sub μ lam hf hEq hIneq, ContinuousLinearMap.prod_apply, sub_apply,
    FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.sum_add_distrib]
  have hfst0 : fstZ z₀ = x := rfl
  have hs10 : snd1Z z₀ = μ := rfl
  have hs20 : snd2Z z₀ = fun j : A ↦ lam j.val := rfl
  have hfst : fstZ (p, dmu, dlam) = p := rfl
  have hs1 : snd1Z (p, dmu, dlam) = dmu := rfl
  have hs2 : snd2Z (p, dmu, dlam) = dlam := rfl
  rw [hfst0, hs10, hs20, hfst, hs1, hs2]
  have hlam_v := congr_arg (fun L : StrongDual ℝ E ↦ L v) hlam_sum
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply] at hlam_v
  linarith

/-- Under LICQ and SSOSC, `P.activeKKTDeriv x μ lam` is injective on any real normed space `E`. -/
theorem injective_activeKKTDeriv {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    Function.Injective (P.activeKKTDeriv x μ lam) := by
  classical
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun ⟨p, dmu, dlam⟩ hker ↦ ?_)
  change P.activeKKTDeriv x μ lam (p, dmu, dlam) = 0 at hker
  rw [P.activeKKTDeriv_apply, finsum_eq_sum_of_fintype] at hker
  have hpeq : ∀ i, fderiv ℝ (P.eqCon i) x p = 0 :=
    fun i ↦ congr_fun (congr_arg (fun w ↦ w.2.1) hker) i
  have hpineq : ∀ j, j ∈ P.activeSet x → fderiv ℝ (P.ineqCon j) x p = 0 :=
    fun j hj ↦ congr_fun (congr_arg (fun w ↦ w.2.2) hker) ⟨j, hj⟩
  have h1 : P.lagrangianSecondDeriv x μ lam p - (∑ i, dmu i • fderiv ℝ (P.eqCon i) x) -
      (∑ j : {j : ιIneq // j ∈ P.activeSet x}, dlam j • fderiv ℝ (P.ineqCon j.val) x) = 0 := by
    simpa only [Prod.fst_zero] using congr_arg Prod.fst hker
  have hp0 : p = 0 := by
    by_contra hpne
    have hev := congr_arg (fun L : StrongDual ℝ E ↦ L p) h1
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hev
    have hs1 : ∑ i, dmu i * fderiv ℝ (P.eqCon i) x p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hpeq i, mul_zero]
    have hs2 : ∑ j : {j : ιIneq // j ∈ P.activeSet x}, dlam j * fderiv ℝ (P.ineqCon j.val) x p =
        0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hpineq j.val j.property, mul_zero]
    linarith [hssosc.pos ((P.mem_activeKernel_iff).2 ⟨hpeq, hpineq⟩) hpne]
  rw [hp0, map_zero, zero_sub] at h1
  obtain ⟨hdmu, hdlam⟩ := active_eq_zero_of_hasLICQ P hlicq dmu dlam
    (neg_eq_zero.1 (by abel_nf at h1 ⊢; exact h1))
  exact Prod.ext hp0 (Prod.ext hdmu hdlam)
end ActiveKKTDefs

section ActiveKKTEquiv
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- On a finite-dimensional real normed space, LICQ and SSOSC imply that `P.activeKKTDeriv x μ lam`
is bijective (injectivity upgraded via equality of `Module.finrank`). -/
theorem bijective_activeKKTDeriv {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    Function.Bijective (P.activeKKTDeriv x μ lam) := by
  have hinj := P.injective_activeKKTDeriv (μ := μ) (lam := lam) hlicq hssosc
  let A := {j : ιIneq // j ∈ P.activeSet x}
  have : FiniteDimensional ℝ (StrongDual ℝ E) :=
    Module.Finite.equiv (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ))
  have hrk_dual : Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  have hrk : Module.finrank ℝ (E × (ιEq → ℝ) × (A → ℝ)) =
      Module.finrank ℝ (StrongDual ℝ E × (ιEq → ℝ) × (A → ℝ)) := by
    simp only [Module.finrank_prod, hrk_dual]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).1 hinj⟩

/-- The **invertible active KKT linearization** `activeKKTEquiv` upgrading `activeKKTDeriv` to a
`ContinuousLinearEquiv` on a finite-dimensional real normed space under LICQ and SSOSC. -/
noncomputable def activeKKTEquiv (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    (E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) ≃L[ℝ]
      (StrongDual ℝ E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :=
  have : FiniteDimensional ℝ (StrongDual ℝ E) :=
    Module.Finite.equiv (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ))
  let eL := LinearEquiv.ofBijective (P.activeKKTDeriv x μ lam).toLinearMap
    (P.bijective_activeKKTDeriv hlicq hssosc)
  { eL with
    continuous_toFun := (P.activeKKTDeriv x μ lam).continuous
    continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Definitional characterization of `NonlinearProgram.activeKKTEquiv` as a linear equivalence. -/
theorem activeKKTEquiv_def (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    (P.activeKKTEquiv hlicq hssosc).toLinearEquiv =
      LinearEquiv.ofBijective (P.activeKKTDeriv x μ lam).toLinearMap
        (P.bijective_activeKKTDeriv hlicq hssosc) := rfl

@[simp, grind =] theorem coe_activeKKTEquiv (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    (P.activeKKTEquiv hlicq hssosc :
      (E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) →L[ℝ]
        (StrongDual ℝ E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ))) =
      P.activeKKTDeriv x μ lam := by ext w <;> rfl

@[simp, grind =] theorem activeKKTEquiv_apply (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (w : E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :
    P.activeKKTEquiv hlicq hssosc w = P.activeKKTDeriv x μ lam w := rfl

theorem activeKKTDeriv_activeKKTEquiv_symm (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (y : StrongDual ℝ E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :
    P.activeKKTDeriv x μ lam ((P.activeKKTEquiv hlicq hssosc).symm y) = y :=
  (P.activeKKTEquiv hlicq hssosc).apply_symm_apply y

theorem activeKKTEquiv_symm_activeKKTDeriv (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (w : E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) :
    (P.activeKKTEquiv hlicq hssosc).symm (P.activeKKTDeriv x μ lam w) = w :=
  (P.activeKKTEquiv hlicq hssosc).symm_apply_apply w

/-- Fréchet derivative of `P.activeKKTMap x` at `(x, μ, fun j ↦ lam j.1)` expressed directly via
`P.activeKKTEquiv hlicq hssosc`. -/
theorem hasFDerivAt_activeKKTMap_equiv (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hssosc : P.HasSSOSC x μ lam) :
    HasFDerivAt (P.activeKKTMap x)
      (P.activeKKTEquiv hlicq hssosc :
        (E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)) →L[ℝ]
          (StrongDual ℝ E × (ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)))
      (x, μ, fun j ↦ lam j.val) := by
  rw [coe_activeKKTEquiv]; exact P.hasFDerivAt_activeKKTMap hf hEq hIneq hkkt
end ActiveKKTEquiv

/-! ### 2. Filter Multiplier Convergence and Exact Active-Set Stability -/

section ProdNormHelpers
private lemma norm_fst_le_prod {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (p : α × β) : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _

private lemma norm_snd_le_prod {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (p : α × β) : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
end ProdNormHelpers

section MultiplierConvergence
variable {E ιEq ιIneq α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Filter KKT multiplier convergence under LICQ** (without sequential compactness or
finite-dimensionality of `E`): if `y u → x` along any filter `l`, `(μ' u, lam' u)` are eventually
KKT multipliers for `{ P with obj := obj_pert u }` at `y u`, and `fderiv (obj_pert u) (y u)`
tends to `fderiv P.obj x`, then `μ' u → μ` and `lam' u → lam` along `l`. -/
theorem tendsto_multipliers_of_isKKTPoint_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    {l : Filter α} {obj_pert : α → E → ℝ} {y : α → E}
    {μ' : α → ιEq → ℝ} {lam' : α → ιIneq → ℝ}
    (hy : Tendsto y l (𝓝 x))
    (hkkt_pert : ∀ᶠ u in l,
      ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
        (y u) (μ' u) (lam' u))
    (hobj_deriv : Tendsto (fun u ↦ fderiv ℝ (obj_pert u) (y u)) l (𝓝 (fderiv ℝ P.obj x))) :
    Tendsto μ' l (𝓝 μ) ∧ Tendsto lam' l (𝓝 lam) := by
  classical
  let A := {j : ιIneq // j ∈ P.activeSet x}; let M := (ιEq → ℝ) × (A → ℝ)
  let T : E → M →ₗ[ℝ] StrongDual ℝ E := fun z ↦
    ((∑ i : ιEq, (LinearMap.proj i).smulRight (fderiv ℝ (P.eqCon i) z)).comp
      (LinearMap.fst ℝ (ιEq → ℝ) (A → ℝ))) +
    ((∑ j : A, (LinearMap.proj j).smulRight (fderiv ℝ (P.ineqCon j.val) z)).comp
      (LinearMap.snd ℝ (ιEq → ℝ) (A → ℝ)))
  have hT_apply : ∀ (z : E) (m : M), T z m =
      (∑ i : ιEq, m.1 i • fderiv ℝ (P.eqCon i) z) +
      (∑ j : A, m.2 j • fderiv ℝ (P.ineqCon j.val) z) := fun z m ↦ by ext v; simp [T]; rfl
  have hinj : Function.Injective (T x) :=
    LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun ⟨m₁, m₂⟩ hm ↦ by
      rw [LinearMap.mem_ker, hT_apply] at hm
      obtain ⟨h1, h2⟩ := active_eq_zero_of_hasLICQ P hlicq m₁ m₂ hm; exact Prod.ext h1 h2)
  obtain ⟨K, hKpos, hK⟩ :=
    LinearMap.exists_antilipschitzWith (T x) ((LinearMap.ker_eq_bot (f := T x)).2 hinj)
  have hKR : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.2 hKpos
  let err : E → ℝ := fun z ↦
    (∑ i : ιEq, ‖fderiv ℝ (P.eqCon i) z - fderiv ℝ (P.eqCon i) x‖) +
      (∑ j : A, ‖fderiv ℝ (P.ineqCon j.val) z - fderiv ℝ (P.ineqCon j.val) x‖)
  have herr_tend : Tendsto err (𝓝 x) (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ ∑ i : ιEq, ‖fderiv ℝ (P.eqCon i) z - fderiv ℝ (P.eqCon i) x‖)
        (𝓝 x) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (i : ιEq) _ ↦
        ((hEqDeriv i).tendsto.sub (tendsto_const_nhds (x := fderiv ℝ (P.eqCon i) x))).norm
    have h2 : Tendsto (fun z ↦ ∑ j : A, ‖fderiv ℝ (P.ineqCon j.val) z -
        fderiv ℝ (P.ineqCon j.val) x‖)
        (𝓝 x) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (j : A) _ ↦
        ((hIneqDeriv j.val).tendsto.sub (tendsto_const_nhds (x :=
            fderiv ℝ (P.ineqCon j.val) x))).norm
    simpa using h1.add h2
  have hdiff_le : ∀ (z : E) (m : M), ‖T z m - T x m‖ ≤ err z * ‖m‖ := fun z m ↦ by
    have hrew : T z m - T x m =
        (∑ i : ιEq, m.1 i • (fderiv ℝ (P.eqCon i) z - fderiv ℝ (P.eqCon i) x)) +
        (∑ j : A, m.2 j • (fderiv ℝ (P.ineqCon j.val) z - fderiv ℝ (P.ineqCon j.val) x)) := by
      simp only [hT_apply, smul_sub, Finset.sum_sub_distrib]; abel
    rw [hrew]; refine (norm_add_le _ _).trans ?_
    have hb1 : ‖∑ i : ιEq, m.1 i • (fderiv ℝ (P.eqCon i) z - fderiv ℝ (P.eqCon i) x)‖ ≤
        (∑ i : ιEq, ‖fderiv ℝ (P.eqCon i) z - fderiv ℝ (P.eqCon i) x‖) * ‖m‖ := by
      rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm m.1 i).trans (norm_fst_le_prod m)) (norm_nonneg _)
    have hb2 : ‖∑ j : A, m.2 j • (fderiv ℝ (P.ineqCon j.val) z - fderiv ℝ (P.ineqCon j.val) x)‖ ≤
        (∑ j : A, ‖fderiv ℝ (P.ineqCon j.val) z - fderiv ℝ (P.ineqCon j.val) x‖) * ‖m‖ := by
      rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm m.2 j).trans (norm_snd_le_prod m)) (norm_nonneg _)
    linarith [hb1, hb2]
  let m₀ : M := (μ, fun j : A ↦ lam j.val); let m : α → M :=
      fun u ↦ (μ' u, fun j : A ↦ lam' u j.val)
  have hTx_m₀ : T x m₀ = fderiv ℝ P.obj x := by
    have hst := hkkt.stationarity; rw [sub_sub] at hst
    have hs := sum_active_eq_sum_all P x lam (fun j ↦ fderiv ℝ (P.ineqCon j) x)
      fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj
    rw [hT_apply, hs]; exact (sub_eq_zero.1 hst).symm
  have hTy_m₀ : Tendsto (fun u ↦ T (y u) m₀) l (𝓝 (fderiv ℝ P.obj x)) := by
    rw [← hTx_m₀, hT_apply]
    have hsum_t := (tendsto_finsetSum Finset.univ fun (i : ιEq) _ ↦
        (((hEqDeriv i).tendsto.comp hy).const_smul (m₀.1 i))).add
      (tendsto_finsetSum Finset.univ fun (j : A) _ ↦
        (((hIneqDeriv j.val).tendsto.comp hy).const_smul (m₀.2 j)))
    exact hsum_t.congr fun u ↦ (hT_apply (y u) m₀).symm
  have hsub_ev : ∀ᶠ u in l, P.activeSet (y u) ⊆ P.activeSet x :=
    hy.eventually (P.eventually_activeSet_subset hIneqCont)
  have hinact_zero : ∀ᶠ u in l, ∀ j, j ∉ P.activeSet x → lam' u j = 0 := by
    filter_upwards [hsub_ev, hkkt_pert] with u hsub hk j hj
    exact hk.lam_eq_zero_of_not_mem_activeSet fun hm ↦ hj (hsub hm)
  have hTy_mu : ∀ᶠ u in l, T (y u) (m u) = fderiv ℝ (obj_pert u) (y u) := by
    filter_upwards [hinact_zero, hkkt_pert] with u hz hk
    have hst := hk.stationarity; rw [sub_sub] at hst
    have hs := sum_active_eq_sum_all P x (lam' u) (fun j ↦ fderiv ℝ (P.ineqCon j) (y u)) hz
    rw [hT_apply, hs]; exact (sub_eq_zero.1 hst).symm
  have hres_tend : Tendsto (fun u ↦ ‖T (y u) (m u - m₀)‖) l (𝓝 0) := by
    have h1 : Tendsto (fun u ↦ ‖fderiv ℝ (obj_pert u) (y u) - T (y u) m₀‖) l (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hobj_deriv.sub hTy_m₀).norm
    exact h1.congr' (by filter_upwards [hTy_mu] with u hu; rw [map_sub, hu])
  have herr_small : ∀ᶠ u in l, err (y u) ≤ (2 * (K : ℝ))⁻¹ :=
    (herr_tend.comp hy).eventually (Iic_mem_nhds (inv_pos.2 (by positivity)))
  have hnorm_bound : ∀ᶠ u in l, ‖m u - m₀‖ ≤ 2 * (K : ℝ) * ‖T (y u) (m u - m₀)‖ := by
    filter_upwards [herr_small] with u herr
    let d := m u - m₀
    have hanti : (K : ℝ)⁻¹ * ‖d‖ ≤ ‖T x d‖ := by
      have hd := hK.le_mul_dist d 0; rw [dist_zero_right, map_zero, dist_zero_right] at hd
      exact (inv_mul_le_iff₀ hKR).2 hd
    have htri : ‖T x d‖ ≤ ‖T (y u) d‖ + ‖T (y u) d - T x d‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (T (y u) d) (T (y u) d - T x d)
    have hd_err : ‖T (y u) d - T x d‖ ≤ (2 * (K : ℝ))⁻¹ * ‖d‖ :=
      (hdiff_le (y u) d).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg d))
    have hhalf : (2 * (K : ℝ))⁻¹ * ‖d‖ ≤ ‖T (y u) d‖ := by
      have hk_id : (K : ℝ)⁻¹ - (2 * (K : ℝ))⁻¹ = (2 * (K : ℝ))⁻¹ := by field_simp [hKR.ne']; ring
      nlinarith [hanti, htri, hd_err, hk_id, norm_nonneg d]
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
    have h2K : (2 * (K : ℝ)) * ((2 * (K : ℝ))⁻¹ * ‖d‖) = ‖d‖ := by field_simp [hKR.ne']
    linarith [hmul, h2K]
  have hm_tend : Tendsto m l (𝓝 m₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound ?_
    simpa only [mul_zero] using hres_tend.const_mul (2 * (K : ℝ))
  refine ⟨continuous_fst.continuousAt.tendsto.comp hm_tend, tendsto_pi_nhds.2 fun j ↦ ?_⟩
  by_cases hj : j ∈ P.activeSet x
  · exact ((continuous_apply (⟨j, hj⟩ : A)).comp continuous_snd).continuousAt.tendsto.comp hm_tend
  · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj]
    exact tendsto_const_nhds.congr' (hinact_zero.mono fun u hu ↦ (hu j hj).symm)

/-- **Exact active-set stability under LICQ and strict complementarity**: along any filter `l`
satisfying the hypotheses of `tendsto_multipliers_of_isKKTPoint_hasLICQ` together with
`P.HasStrictComplementarity x lam`, eventually `P.activeSet (y u) = P.activeSet x`. -/
theorem eventually_activeSet_eq_of_isKKTPoint_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam)
    {l : Filter α} {obj_pert : α → E → ℝ} {y : α → E}
    {μ' : α → ιEq → ℝ} {lam' : α → ιIneq → ℝ}
    (hy : Tendsto y l (𝓝 x))
    (hkkt_pert : ∀ᶠ u in l,
      ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
        (y u) (μ' u) (lam' u))
    (hobj_deriv : Tendsto (fun u ↦ fderiv ℝ (obj_pert u) (y u)) l (𝓝 (fderiv ℝ P.obj x))) :
    ∀ᶠ u in l, P.activeSet (y u) = P.activeSet x := by
  obtain ⟨_, hlam_tend⟩ := P.tendsto_multipliers_of_isKKTPoint_hasLICQ hIneqCont hEqDeriv
    hIneqDeriv hlicq hkkt hy hkkt_pert hobj_deriv
  have hsub : ∀ᶠ u in l, P.activeSet (y u) ⊆ P.activeSet x :=
    hy.eventually (P.eventually_activeSet_subset hIneqCont)
  have hsup : ∀ᶠ u in l, ∀ j : ιIneq, j ∈ P.activeSet x → j ∈ P.activeSet (y u) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet x
      · have hpos : ∀ᶠ u in l, 0 < lam' u j :=
          (tendsto_pi_nhds.1 hlam_tend j).eventually (Ioi_mem_nhds (hstrict.pos hj))
        filter_upwards [hpos, hkkt_pert] with u hlu hk _
        exact (P.mem_activeSet_iff).2 ((mul_eq_zero.1 (hk.compl_slackness j)).resolve_left hlu.ne')
      · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hj
  filter_upwards [hsub, hsup] with u h₁ h₂
  exact Set.Subset.antisymm h₁ fun j hj ↦ h₂ j hj

/-- **Automatic local KKT existence and uniqueness along perturbed local-minimizer filters**:
on a Banach space `E` with $C^1$ constraints and `P.HasLICQ x`, if `y u → x` along `l`, `y u` is
eventually feasible and locally minimizes `obj_pert u` on `P.feasibleSet`, and `obj_pert u` is
eventually differentiable at `y u`, then `{ P with obj := obj_pert u }` eventually admits a unique
pair of KKT multipliers at `y u`. -/
theorem eventually_existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ [CompleteSpace E]
    (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) {l : Filter α} {obj_pert : α → E → ℝ} {y : α → E}
    (hy : Tendsto y l (𝓝 x)) (hfeas : ∀ᶠ u in l, y u ∈ P.feasibleSet)
    (hmin : ∀ᶠ u in l, IsLocalMinOn (obj_pert u) P.feasibleSet (y u))
    (hdiff : ∀ᶠ u in l, DifferentiableAt ℝ (obj_pert u) (y u)) :
    ∀ᶠ u in l, ∃! p : (ιEq → ℝ) × (ιIneq → ℝ),
      ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint (y u) p.1 p.2 := by
  filter_upwards [hy.eventually (hlicq.eventually_of_contDiffAt hEq hIneq),
    hy.eventually (Filter.eventually_all.2 fun i ↦ (hEq i).eventually (by norm_num)),
    hy.eventually (Filter.eventually_all.2 fun j ↦ (hIneq j).eventually (by norm_num)),
    hfeas, hmin, hdiff] with u hlu hequ hinequ hfu hmu hdu
  exact ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq
    ).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      ((P.mem_feasibleSet_iff).1 hfu) hmu hdu hequ hinequ hlu

/-- **Multiplier existence and convergence for perturbed local minimizers** on a Banach space. -/
theorem exists_tendsto_multipliers_of_isLocalMinOn_hasLICQ [CompleteSpace E]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    {l : Filter α} {obj_pert : α → E → ℝ} {y : α → E}
    (hy : Tendsto y l (𝓝 x)) (hfeas : ∀ᶠ u in l, y u ∈ P.feasibleSet)
    (hmin : ∀ᶠ u in l, IsLocalMinOn (obj_pert u) P.feasibleSet (y u))
    (hdiff : ∀ᶠ u in l, DifferentiableAt ℝ (obj_pert u) (y u))
    (hobj_deriv : Tendsto (fun u ↦ fderiv ℝ (obj_pert u) (y u)) l (𝓝 (fderiv ℝ P.obj x))) :
    ∃ (μ' : α → ιEq → ℝ) (lam' : α → ιIneq → ℝ),
      (∀ᶠ u in l,
        ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
          (y u) (μ' u) (lam' u)) ∧
      Tendsto μ' l (𝓝 μ) ∧ Tendsto lam' l (𝓝 lam) := by
  classical
  have hev := P.eventually_existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ hEq hIneq hlicq
    hy hfeas hmin hdiff
  let pair : α → (ιEq → ℝ) × (ιIneq → ℝ) := fun u ↦
    if h : ∃ p : (ιEq → ℝ) × (ιIneq → ℝ),
        ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint (y u) p.1 p.2
    then h.choose else (μ, lam)
  have hkkt_pert : ∀ᶠ u in l,
      ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
        (y u) (pair u).1 (pair u).2 := by
    filter_upwards [hev] with u hu
    have hex : ∃ p : (ιEq → ℝ) × (ιIneq → ℝ),
        ({ P with obj := obj_pert u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint (y u) p.1 p.2 :=
      ⟨hu.choose, hu.choose_spec.1⟩
    simp only [pair, hex, ↓reduceDIte]; exact hex.choose_spec
  obtain ⟨hμ, hlam⟩ := P.tendsto_multipliers_of_isKKTPoint_hasLICQ
    (fun j ↦ (hIneq j).continuousAt) (fun i ↦ (hEq i).continuousAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).continuousAt_fderiv one_ne_zero) hlicq hkkt hy hkkt_pert hobj_deriv
  exact ⟨fun u ↦ (pair u).1, fun u ↦ (pair u).2, hkkt_pert, hμ, hlam⟩

/-- **Exact active-set stability for perturbed local minimizers** on a Banach space `E` under
LICQ and strict complementarity. -/
theorem eventually_activeSet_eq_of_isLocalMinOn_hasLICQ [CompleteSpace E]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam)
    {l : Filter α} {obj_pert : α → E → ℝ} {y : α → E}
    (hy : Tendsto y l (𝓝 x)) (hfeas : ∀ᶠ u in l, y u ∈ P.feasibleSet)
    (hmin : ∀ᶠ u in l, IsLocalMinOn (obj_pert u) P.feasibleSet (y u))
    (hdiff : ∀ᶠ u in l, DifferentiableAt ℝ (obj_pert u) (y u))
    (hobj_deriv : Tendsto (fun u ↦ fderiv ℝ (obj_pert u) (y u)) l (𝓝 (fderiv ℝ P.obj x))) :
    ∀ᶠ u in l, P.activeSet (y u) = P.activeSet x := by
  obtain ⟨μ', lam', hkkt_pert, _, _⟩ := P.exists_tendsto_multipliers_of_isLocalMinOn_hasLICQ
    hEq hIneq hlicq hkkt hy hfeas hmin hdiff hobj_deriv
  exact P.eventually_activeSet_eq_of_isKKTPoint_hasLICQ
    (fun j ↦ (hIneq j).continuousAt) (fun i ↦ (hEq i).continuousAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).continuousAt_fderiv one_ne_zero) hlicq hkkt hstrict hy hkkt_pert hobj_deriv
end MultiplierConvergence

/-! ### 3. First-Order Perturbation Expansion and Parametric Differentiability -/

section ParametricDifferentiability
variable {E ιEq ιIneq F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **primal KKT sensitivity operator** `StrongDual ℝ E →L[ℝ] E` mapping a cotangent
perturbation `φ` to the primal component `((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).1`. -/
noncomputable def primalKKTInv (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    StrongDual ℝ E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ))).comp
    ((P.activeKKTEquiv hlicq hssosc).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (StrongDual ℝ E)
        ((ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ))))

/-- Definitional unfolding of `NonlinearProgram.primalKKTInv`. -/
theorem primalKKTInv_def (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    P.primalKKTInv hlicq hssosc =
      (ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ))).comp
        ((P.activeKKTEquiv hlicq hssosc).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (StrongDual ℝ E)
            ((ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ)))) := rfl

@[simp, grind =] theorem primalKKTInv_apply (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (φ : StrongDual ℝ E) :
    P.primalKKTInv hlicq hssosc φ = ((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).1 := rfl

/-- **Primal-dual Fréchet differentiability of parametric KKT trajectories**: under $C^2$
regularity, LICQ, strict complementarity, and SSOSC at `(x, μ, lam)`, if `(sol u, μ' u, lam' u)`
is eventually a KKT point of `{ P with obj := obj_param u }` with `sol u₀ = x`, `sol u → x`,
`μ' u₀ = μ`, `lam' u₀ = lam`, and `(fderiv (obj_param u) (sol u) - fderiv P.obj (sol u) -
J (u - u₀)) = o(‖u - u₀‖ + ‖sol u - x‖)`, then `sol` and `μ'` are Fréchet differentiable at `u₀`,
with primal derivative `-(P.primalKKTInv hlicq hssosc).comp J`. -/
theorem hasFDerivAt_primal_dual_of_eventually_isKKTPoint (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam)
    {u₀ : F} {obj_param : F → E → ℝ} {sol : F → E}
    {μ' : F → ιEq → ℝ} {lam' : F → ιIneq → ℝ} {J : F →L[ℝ] StrongDual ℝ E}
    (hsol₀ : sol u₀ = x) (hμ₀ : μ' u₀ = μ) (hlam₀ : lam' u₀ = lam)
    (hsol_tend : Tendsto sol (𝓝 u₀) (𝓝 x))
    (hkkt_pert : ∀ᶠ u in 𝓝 u₀,
      ({ P with obj := obj_param u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
        (sol u) (μ' u) (lam' u))
    (hexp : (fun u ↦ fderiv ℝ (obj_param u) (sol u) - fderiv ℝ P.obj (sol u) - J (u - u₀)) =o[𝓝 u₀]
      (fun u ↦ ‖u - u₀‖ + ‖sol u - x‖)) :
    HasFDerivAt sol (-(P.primalKKTInv hlicq hssosc).comp J) u₀ ∧
    HasFDerivAt μ'
      (-((ContinuousLinearMap.fst ℝ (ιEq → ℝ) ({j : ιIneq // j ∈ P.activeSet x} → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ E
          ((ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ))).comp
          ((P.activeKKTEquiv hlicq hssosc).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ (StrongDual ℝ E)
              ((ιEq → ℝ) × ({j : ιIneq // j ∈ P.activeSet x} → ℝ))).comp J))))) u₀ := by
  classical
  let A := {j : ιIneq // j ∈ P.activeSet x}
  let Z := E × (ιEq → ℝ) × (A → ℝ); let W := StrongDual ℝ E × (ιEq → ℝ) × (A → ℝ)
  let z₀ : Z := (x, μ, fun j : A ↦ lam j.val)
  let z : F → Z := fun u ↦ (sol u, μ' u, fun j : A ↦ lam' u j.val)
  have hz₀ : z u₀ = z₀ := by simp [z, z₀, hsol₀, hμ₀, hlam₀]
  let δg : F → StrongDual ℝ E := fun u ↦ fderiv ℝ (obj_param u) (sol u) - fderiv ℝ P.obj (sol u)
  have hδg_tend : Tendsto δg (𝓝 u₀) (𝓝 0) := by
    have h1 : Tendsto (fun u ↦ δg u - J (u - u₀)) (𝓝 u₀) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun u ↦ ‖u - u₀‖ + ‖sol u - x‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((isLittleO_iff.1 hexp zero_lt_one).mono fun u hu ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), one_mul] at hu
        simpa only [δg, sub_zero] using hu
      · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id).add
          (tendsto_iff_norm_sub_tendsto_zero.1 hsol_tend)
    have h2 : Tendsto (fun u ↦ J (u - u₀)) (𝓝 u₀) (𝓝 0) := by
      have hsub0 : Tendsto (fun u : F ↦ u - u₀) (𝓝 u₀) (𝓝 (u₀ - u₀)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at hsub0
      simpa only [Function.comp_def, map_zero] using (J.continuous.tendsto (0 : F)).comp hsub0
    simpa using h1.add h2
  have hobj_deriv : Tendsto (fun u ↦ fderiv ℝ (obj_param u) (sol u)) (𝓝 u₀)
      (𝓝 (fderiv ℝ P.obj x)) := by
    simpa [δg] using ((hf.continuousAt_fderiv (by norm_num)).tendsto.comp hsol_tend).add hδg_tend
  have hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x := fun j ↦ (hIneq j).continuousAt
  have hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x :=
    fun i ↦ (hEq i).continuousAt_fderiv (by norm_num)
  have hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x :=
    fun j ↦ (hIneq j).continuousAt_fderiv (by norm_num)
  obtain ⟨hμ_tend, hlam_tend⟩ := P.tendsto_multipliers_of_isKKTPoint_hasLICQ hIneqCont
    hEqDeriv hIneqDeriv hlicq hkkt hsol_tend hkkt_pert hobj_deriv
  have hact_eq : ∀ᶠ u in 𝓝 u₀, P.activeSet (sol u) = P.activeSet x :=
    P.eventually_activeSet_eq_of_isKKTPoint_hasLICQ hIneqCont hEqDeriv hIneqDeriv
      hlicq hkkt hstrict hsol_tend hkkt_pert hobj_deriv
  have hz_tend : Tendsto z (𝓝 u₀) (𝓝 z₀) :=
    hsol_tend.prodMk_nhds (hμ_tend.prodMk_nhds
      (tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.1 hlam_tend j.val))
  have hF_zu : ∀ᶠ u in 𝓝 u₀, P.activeKKTMap x (z u) = (-δg u, 0, 0) := by
    filter_upwards [hkkt_pert, hact_eq] with u hk hact
    have hfeas := (P.isFeasible_iff (sol u)).1 hk.1
    have hsum := sum_active_eq_sum_all P x (lam' u) (fun j ↦ fderiv ℝ (P.ineqCon j) (sol u))
      fun j hj ↦ hk.lam_eq_zero_of_not_mem_activeSet (show j ∉ P.activeSet (sol u) by rwa [hact])
    have hst := hk.stationarity; rw [sub_sub] at hst
    refine Prod.ext ?_ (Prod.ext (funext fun i ↦ hfeas.1 i)
      (funext fun j ↦ (P.mem_activeSet_iff).1 (hact.symm ▸ j.property)))
    dsimp only [activeKKTMap, z, δg]
    rw [finsum_eq_sum_of_fintype, hsum, sub_sub, (sub_eq_zero.1 hst).symm]; abel
  let E_eq : Z ≃L[ℝ] W := P.activeKKTEquiv hlicq hssosc
  let DF : Z →L[ℝ] W := (E_eq : Z →L[ℝ] W)
  have hDF : HasFDerivAt (P.activeKKTMap x) DF z₀ :=
    P.hasFDerivAt_activeKKTMap_equiv hf hEq hIneq hlicq hkkt hssosc
  have hFz₀ : P.activeKKTMap x z₀ = 0 := P.activeKKTMap_eq_zero_of_isKKTPoint hkkt
  let C₁ : ℝ := max ‖(E_eq.symm : W →L[ℝ] Z)‖ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinv_le : ∀ w : W, ‖E_eq.symm w‖ ≤ C₁ * ‖w‖ := fun w ↦
    ((E_eq.symm : W →L[ℝ] Z).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
  have hinl_norm : ∀ φ : StrongDual ℝ E, ‖(φ, (0 : ιEq → ℝ), (0 : A → ℝ))‖ = ‖φ‖ := fun φ ↦ by
    simp [Prod.norm_def]
  have hz_le_δg : ∀ᶠ u in 𝓝 u₀, ‖z u - z₀‖ ≤ 2 * C₁ * ‖δg u‖ := by
    have hrem := hz_tend.eventually
      (isLittleO_iff.1 hDF.isLittleO (inv_pos.2 (by positivity : 0 < 2 * C₁)))
    filter_upwards [hrem, hF_zu] with u hr hFu
    rw [hFz₀, sub_zero] at hr
    have h1 : ‖z u - z₀‖ ≤ C₁ * ‖DF (z u - z₀)‖ := by
      have hi := hinv_le (E_eq (z u - z₀))
      rwa [E_eq.symm_apply_apply] at hi
    have h2 : ‖DF (z u - z₀)‖ ≤ ‖P.activeKKTMap x (z u)‖ +
        ‖P.activeKKTMap x (z u) - DF (z u - z₀)‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le (P.activeKKTMap x (z u)) (P.activeKKTMap x (z u) - DF (z u - z₀))
    have hnormF : ‖P.activeKKTMap x (z u)‖ = ‖δg u‖ := by rw [hFu, hinl_norm, norm_neg]
    rw [hnormF] at h2
    have h3 : C₁ * ((2 * C₁)⁻¹ * ‖z u - z₀‖) = (1 / 2 : ℝ) * ‖z u - z₀‖ := by field_simp [hC₁.ne']
    nlinarith [h1, h2, hr, h3, norm_nonneg (z u - z₀), norm_nonneg (δg u)]
  let M_bd : ℝ := 4 * C₁ * ‖J‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  have hz_bigO : ∀ᶠ u in 𝓝 u₀, ‖z u - z₀‖ ≤ M_bd * ‖u - u₀‖ := by
    have hexp1 := isLittleO_iff.1 hexp (inv_pos.2 (by positivity : 0 < 4 * C₁))
    filter_upwards [hz_le_δg, hexp1] with u hzb hexpu
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hexpu
    have hsol_le : ‖sol u - x‖ ≤ ‖z u - z₀‖ := norm_fst_le_prod (z u - z₀)
    have hδg_le : ‖δg u‖ ≤ ‖J‖ * ‖u - u₀‖ + (4 * C₁)⁻¹ * (‖u - u₀‖ + ‖z u - z₀‖) := by
      have htri : ‖δg u‖ ≤ ‖J (u - u₀)‖ + ‖δg u - J (u - u₀)‖ := by
        simpa only [add_sub_cancel] using norm_add_le (J (u - u₀)) (δg u - J (u - u₀))
      refine htri.trans (add_le_add (J.le_opNorm (u - u₀)) (hexpu.trans ?_))
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsol_le) (by positivity)
    have hmul : 2 * C₁ * ((4 * C₁)⁻¹ * (‖u - u₀‖ + ‖z u - z₀‖)) =
        (1 / 2 : ℝ) * (‖u - u₀‖ + ‖z u - z₀‖) := by field_simp [hC₁.ne']; ring
    have hstep : ‖z u - z₀‖ ≤ 2 * C₁ * ‖J‖ * ‖u - u₀‖ + (1 / 2 : ℝ) * (‖u - u₀‖ + ‖z u - z₀‖) := by
      nlinarith [hzb, hδg_le, hmul, hC₁]
    dsimp only [M_bd]; linarith [hstep]
  let inlW := ContinuousLinearMap.inl ℝ (StrongDual ℝ E) ((ιEq → ℝ) × (A → ℝ))
  let L_z : F →L[ℝ] Z := -E_eq.symm.toContinuousLinearMap.comp (inlW.comp J)
  have hz_fderiv : HasFDerivAt z L_z u₀ := by
    rw [hasFDerivAt_iff_isLittleO, hz₀]
    refine isLittleO_iff.2 fun ε hε ↦ ?_
    have hε₁ : 0 < ε / (2 * C₁ * M_bd) := by positivity
    have hε₂ : 0 < ε / (2 * C₁ * (1 + M_bd)) := by positivity
    filter_upwards [hz_tend.eventually (isLittleO_iff.1 hDF.isLittleO hε₁),
      isLittleO_iff.1 hexp hε₂, hz_bigO, hF_zu] with u hr₁ hr₂ hzb hFu
    rw [hFz₀, sub_zero] at hr₁
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hr₂
    have hrew : z u - z₀ - L_z (u - u₀) =
        E_eq.symm (-(P.activeKKTMap x (z u) - DF (z u - z₀)) - inlW (δg u - J (u - u₀))) := by
      apply E_eq.injective
      rw [E_eq.apply_symm_apply, E_eq.map_sub (z u - z₀) (L_z (u - u₀))]
      have hLz : E_eq (L_z (u - u₀)) = -inlW (J (u - u₀)) := by simp [L_z]
      have hinl_F : P.activeKKTMap x (z u) = -inlW (δg u) := by
        rw [hFu, ← map_neg inlW (δg u)]; rfl
      have hinl_sub : inlW (δg u - J (u - u₀)) = inlW (δg u) - inlW (J (u - u₀)) :=
        map_sub inlW (δg u) (J (u - u₀))
      change DF (z u - z₀) - E_eq (L_z (u - u₀)) = _
      rw [hLz, hinl_F, hinl_sub]; abel
    rw [hrew]
    have hb1 : ‖P.activeKKTMap x (z u) - DF (z u - z₀)‖ ≤ (ε / (2 * C₁)) * ‖u - u₀‖ :=
      hr₁.trans ((mul_le_mul_of_nonneg_left hzb hε₁.le).trans_eq
        (by field_simp [hC₁.ne', hM_pos.ne']))
    have hb2 : ‖inlW (δg u - J (u - u₀))‖ ≤ (ε / (2 * C₁)) * ‖u - u₀‖ := by
      rw [show inlW (δg u - J (u - u₀)) = (δg u - J (u - u₀), (0 : ιEq → ℝ), (0 : A → ℝ)) from rfl,
        hinl_norm]
      have hs1 : ‖sol u - x‖ ≤ ‖z u - z₀‖ := norm_fst_le_prod (z u - z₀)
      have hsol_le : ‖u - u₀‖ + ‖sol u - x‖ ≤ (1 + M_bd) * ‖u - u₀‖ := by linarith [hs1, hzb]
      exact hr₂.trans ((mul_le_mul_of_nonneg_left hsol_le hε₂.le).trans_eq
        (by have h1M : (1 + M_bd) ≠ 0 := by positivity
            field_simp [hC₁.ne', h1M]))
    calc ‖E_eq.symm (-(P.activeKKTMap x (z u) - DF (z u - z₀)) - inlW (δg u - J (u - u₀)))‖
        ≤ C₁ * (‖P.activeKKTMap x (z u) - DF (z u - z₀)‖ + ‖inlW (δg u - J (u - u₀))‖) :=
          (hinv_le _).trans (mul_le_mul_of_nonneg_left (by
            simpa only [norm_neg] using
              norm_sub_le (-(P.activeKKTMap x (z u) - DF (z u - z₀))) (inlW (δg u - J (u - u₀))))
            hC₁.le)
      _ ≤ C₁ * ((ε / (2 * C₁)) * ‖u - u₀‖ + (ε / (2 * C₁)) * ‖u - u₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hC₁.le
      _ = ε * ‖u - u₀‖ := by field_simp [hC₁.ne']; ring
  let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (A → ℝ))
  let snd1Z := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (A → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ)))
  exact ⟨(fstZ.hasFDerivAt.comp u₀ hz_fderiv).congr_fderiv (by ext v; rfl),
    (snd1Z.hasFDerivAt.comp u₀ hz_fderiv).congr_fderiv (by ext v i; rfl)⟩

/-- **Primal Fréchet differentiability of parametric KKT solutions** (without requiring boundary
values on the perturbed multipliers `(μ' u₀, lam' u₀)`). -/
theorem hasFDerivAt_of_eventually_isKKTPoint (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam)
    {u₀ : F} {obj_param : F → E → ℝ} {sol : F → E}
    {μ' : F → ιEq → ℝ} {lam' : F → ιIneq → ℝ} {J : F →L[ℝ] StrongDual ℝ E}
    (hsol₀ : sol u₀ = x) (hsol_tend : Tendsto sol (𝓝 u₀) (𝓝 x))
    (hkkt_pert : ∀ᶠ u in 𝓝 u₀,
      ({ P with obj := obj_param u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
        (sol u) (μ' u) (lam' u))
    (hexp : (fun u ↦ fderiv ℝ (obj_param u) (sol u) - fderiv ℝ P.obj (sol u) - J (u - u₀)) =o[𝓝 u₀]
      (fun u ↦ ‖u - u₀‖ + ‖sol u - x‖)) :
    HasFDerivAt sol (-(P.primalKKTInv hlicq hssosc).comp J) u₀ := by
  classical
  let μ'' : F → ιEq → ℝ := fun u ↦ if u = u₀ then μ else μ' u
  let lam'' : F → ιIneq → ℝ := fun u ↦ if u = u₀ then lam else lam' u
  have h0_eq : fderiv ℝ (obj_param u₀) x = fderiv ℝ P.obj x := by
    have h0 := (isLittleO_iff.1 hexp zero_lt_one).self_of_nhds
    simp only [hsol₀, sub_self, norm_zero, add_zero, map_zero, sub_zero, mul_zero,
      norm_le_zero_iff] at h0
    exact sub_eq_zero.1 h0
  have hkkt'' : ∀ᶠ u in 𝓝 u₀,
      ({ P with obj := obj_param u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
        (sol u) (μ'' u) (lam'' u) := by
    filter_upwards [hkkt_pert] with u hk
    by_cases hu : u = u₀
    · subst hu; simp only [μ'', lam'', ↓reduceIte, hsol₀]
      rw [NonlinearProgram.isKKTPoint_iff] at hkkt ⊢
      refine ⟨hkkt.1, hkkt.2.1, hkkt.2.2.1, ?_⟩
      dsimp only; rw [h0_eq]; exact hkkt.2.2.2
    · simpa only [μ'', lam'', hu, ↓reduceIte] using hk
  exact (P.hasFDerivAt_primal_dual_of_eventually_isKKTPoint hf hEq hIneq hlicq hkkt hstrict
    hssosc hsol₀ (by simp [μ'']) (by simp [lam'']) hsol_tend hkkt'' hexp).1

/-- **Fréchet differentiability of parametric constrained local minimizers**: under $C^2$
regularity, LICQ, strict complementarity, and SSOSC at `(x, μ, lam)`, if `sol : F → E` satisfies
`sol u₀ = x`, `sol u → x`, `sol u ∈ P.feasibleSet` is eventually a local minimizer of `obj_param u`
on `P.feasibleSet` with `obj_param u` differentiable at `sol u`, and `fderiv (obj_param u) (sol u)
- fderiv P.obj (sol u)` admits first-order linear part `J : F →L[ℝ] StrongDual ℝ E`, then
`HasFDerivAt sol (-(P.primalKKTInv hlicq hssosc).comp J) u₀`. -/
theorem hasFDerivAt_of_eventually_isLocalMinOn (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam)
    {u₀ : F} {obj_param : F → E → ℝ} {sol : F → E} {J : F →L[ℝ] StrongDual ℝ E}
    (hsol₀ : sol u₀ = x) (hsol_tend : Tendsto sol (𝓝 u₀) (𝓝 x))
    (hfeas : ∀ᶠ u in 𝓝 u₀, sol u ∈ P.feasibleSet)
    (hmin : ∀ᶠ u in 𝓝 u₀, IsLocalMinOn (obj_param u) P.feasibleSet (sol u))
    (hdiff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ (obj_param u) (sol u))
    (hexp : (fun u ↦ fderiv ℝ (obj_param u) (sol u) - fderiv ℝ P.obj (sol u) - J (u - u₀)) =o[𝓝 u₀]
      (fun u ↦ ‖u - u₀‖ + ‖sol u - x‖)) :
    HasFDerivAt sol (-(P.primalKKTInv hlicq hssosc).comp J) u₀ := by
  classical
  have hev := P.eventually_existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ
    (fun i ↦ (hEq i).of_le one_le_two) (fun j ↦ (hIneq j).of_le one_le_two) hlicq
    hsol_tend hfeas hmin hdiff
  let pair : F → (ιEq → ℝ) × (ιIneq → ℝ) := fun u ↦
    if h : ∃ p : (ιEq → ℝ) × (ιIneq → ℝ),
        ({ P with obj := obj_param u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint (sol u) p.1 p.2
    then h.choose else (μ, lam)
  have hkkt_pert : ∀ᶠ u in 𝓝 u₀,
      ({ P with obj := obj_param u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint
        (sol u) (pair u).1 (pair u).2 := by
    filter_upwards [hev] with u hu
    have hex : ∃ p : (ιEq → ℝ) × (ιIneq → ℝ),
        ({ P with obj := obj_param u } : NonlinearProgram E ιEq ιIneq).IsKKTPoint (sol u) p.1 p.2 :=
      ⟨hu.choose, hu.choose_spec.1⟩
    simp only [pair, hex, ↓reduceDIte]; exact hex.choose_spec
  exact P.hasFDerivAt_of_eventually_isKKTPoint hf hEq hIneq hlicq hkkt hstrict hssosc
    hsol₀ hsol_tend hkkt_pert hexp
end ParametricDifferentiability

/-! ### 4. Hilbert-Space Tangent-Projected Hessian Inverse and Tilt Sensitivity -/

section PrimalKKTVariational
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- For every `φ : StrongDual ℝ E`, the primal inverse component
`((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).1` lies in `P.activeKernel x`. -/
theorem activeKKTEquiv_symm_fst_mem_activeKernel (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (φ : StrongDual ℝ E) :
    ((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).1 ∈ P.activeKernel x := by
  have h := P.activeKKTDeriv_activeKKTEquiv_symm hlicq hssosc (φ, 0, 0)
  rw [P.activeKKTDeriv_apply] at h
  exact (P.mem_activeKernel_iff).2
    ⟨fun i ↦ congr_fun (congr_arg (fun w ↦ w.2.1) h) i,
     fun j hj ↦ congr_fun (congr_arg (fun w ↦ w.2.2) h) ⟨j, hj⟩⟩

/-- Variational identity for `((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).1` on
`P.activeKernel x`: its pairing under `lagrangianSecondDeriv` with any `v ∈ P.activeKernel x`
equals `φ v`. -/
theorem lagrangianSecondDeriv_activeKKTEquiv_symm_fst (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (φ : StrongDual ℝ E) {v : E} (hv : v ∈ P.activeKernel x) :
    P.lagrangianSecondDeriv x μ lam
      ((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).1 v = φ v := by
  classical
  have h := P.activeKKTDeriv_activeKKTEquiv_symm hlicq hssosc (φ, 0, 0)
  rw [P.activeKKTDeriv_apply, finsum_eq_sum_of_fintype] at h
  have h1 := congr_arg (fun w ↦ w.1 v) h; dsimp only at h1
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at h1
  have hv' := (P.mem_activeKernel_iff).1 hv
  have hs1 : ∑ i : ιEq,
      ((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).2.1 i * fderiv ℝ (P.eqCon i) x v = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hv'.1 i, mul_zero]
  have hs2 : ∑ j : {j : ιIneq // j ∈ P.activeSet x},
      ((P.activeKKTEquiv hlicq hssosc).symm (φ, 0, 0)).2.2 j * fderiv ℝ (P.ineqCon j.val) x v = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hv'.2 j.val j.property, mul_zero]
  linarith
end PrimalKKTVariational

section TangentHessianInv
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ιEq] [Fintype ιIneq]

/-- On a finite-dimensional real inner product space under LICQ and SSOSC,
`((P.activeKKTEquiv hlicq hssosc).symm (-InnerProductSpace.toDual ℝ E w, 0, 0)).1` is the unique
element `p ∈ P.activeKernel x` satisfying
`∀ v ∈ P.activeKernel x, P.lagrangianSecondDeriv x μ lam p v = -⟪w, v⟫_ℝ`. -/
theorem eq_activeKKTEquiv_symm_neg_toDual_fst_iff (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (w p : E) :
    p = ((P.activeKKTEquiv hlicq hssosc).symm (-InnerProductSpace.toDual ℝ E w, 0, 0)).1 ↔
      p ∈ P.activeKernel x ∧
      ∀ v ∈ P.activeKernel x, P.lagrangianSecondDeriv x μ lam p v = -⟪w, v⟫_ℝ := by
  let p₀ := ((P.activeKKTEquiv hlicq hssosc).symm (-InnerProductSpace.toDual ℝ E w, 0, 0)).1
  have hp₀_mem := P.activeKKTEquiv_symm_fst_mem_activeKernel hlicq hssosc
    (-InnerProductSpace.toDual ℝ E w)
  have hp₀_var : ∀ v ∈ P.activeKernel x, P.lagrangianSecondDeriv x μ lam p₀ v = -⟪w, v⟫_ℝ :=
    fun v hv ↦ by
      rw [P.lagrangianSecondDeriv_activeKKTEquiv_symm_fst hlicq hssosc
        (-InnerProductSpace.toDual ℝ E w) hv]
      rfl
  refine ⟨fun hp ↦ hp ▸ ⟨hp₀_mem, hp₀_var⟩, fun ⟨hp_mem, hp_var⟩ ↦ ?_⟩
  by_contra hne
  have hdiff_ne : p - p₀ ≠ 0 := sub_ne_zero.2 hne
  have hdiff_mem : p - p₀ ∈ P.activeKernel x := (P.activeKernel x).sub_mem hp_mem hp₀_mem
  have hpos := hssosc.pos hdiff_mem hdiff_ne
  have hzero : P.lagrangianSecondDeriv x μ lam (p - p₀) (p - p₀) = 0 := by
    rw [(P.lagrangianSecondDeriv x μ lam).map_sub p p₀, sub_apply,
      hp_var _ hdiff_mem, hp₀_var _ hdiff_mem, sub_self]
  linarith

/-- The **tangent-projected Lagrangian Hessian inverse** `P.tangentHessianInv x μ lam : E →L[ℝ] E`:
when `P.HasSSOSC x μ lam` holds, maps `w : E` to the unique `q ∈ P.activeKernel x` satisfying
`∀ v ∈ P.activeKernel x, P.lagrangianSecondDeriv x μ lam q v = ⟪w, v⟫_ℝ`; defaults to `0` when
`¬ P.HasSSOSC x μ lam`. -/
noncomputable def tangentHessianInv (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : E →L[ℝ] E :=
  let kernelForm : P.activeKernel x →ₗ[ℝ] Module.Dual ℝ (P.activeKernel x) :=
    { toFun := fun q ↦
        { toFun := fun v ↦ P.lagrangianSecondDeriv x μ lam q.val v.val
          map_add' := fun u v ↦ by simp
          map_smul' := fun c v ↦ by simp }
      map_add' := fun q₁ q₂ ↦ by ext v; simp
      map_smul' := fun c q ↦ by ext v; simp }
  let r : E →ₗ[ℝ] Module.Dual ℝ (P.activeKernel x) :=
    { toFun := fun w ↦
        { toFun := fun v ↦ ⟪w, v.val⟫_ℝ
          map_add' := fun u v ↦ inner_add_right w u.val v.val
          map_smul' := fun c v ↦ by simp [inner_smul_right] }
      map_add' := fun w₁ w₂ ↦ by ext v; exact inner_add_left w₁ w₂ v.val
      map_smul' := fun c w ↦ by ext v; simp [inner_smul_left] }
  @dite _ (P.HasSSOSC x μ lam) (Classical.dec _)
    (fun hssosc ↦
      have hinj : Function.Injective kernelForm :=
        LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun q hq ↦ by
          by_contra hne
          have hq1 : q.val ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
          have h0 : P.lagrangianSecondDeriv x μ lam q.val q.val = 0 :=
            congr_arg (fun φ : Module.Dual ℝ (P.activeKernel x) ↦ φ q) hq
          linarith [hssosc.pos q.property hq1])
      let eB := LinearEquiv.ofBijective kernelForm
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          Subspace.dual_finrank_eq.symm).1 hinj⟩
      ((P.activeKernel x).subtype.comp (eB.symm.toLinearMap.comp r)).toContinuousLinearMap)
    (fun _ ↦ 0)

/-- Definitional vanishing of `tangentHessianInv` when `P.HasSSOSC x μ lam` fails. -/
@[grind =] theorem tangentHessianInv_of_not_hasSSOSC (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : ¬ P.HasSSOSC x μ lam) :
    P.tangentHessianInv x μ lam = 0 := by
  dsimp only [tangentHessianInv]; split_ifs; rfl

/-- For every `w : E`, `P.tangentHessianInv x μ lam w` belongs to `P.activeKernel x`. -/
theorem tangentHessianInv_mem_activeKernel (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (w : E) :
    P.tangentHessianInv x μ lam w ∈ P.activeKernel x := by
  dsimp only [tangentHessianInv]; split_ifs
  · exact Subtype.prop _
  · exact (P.activeKernel x).zero_mem

/-- Variational equation satisfied by `P.tangentHessianInv x μ lam w` on `P.activeKernel x` under
`P.HasSSOSC x μ lam`. -/
theorem lagrangianSecondDeriv_tangentHessianInv (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hssosc : P.HasSSOSC x μ lam) (w : E) {v : E}
    (hv : v ∈ P.activeKernel x) :
    P.lagrangianSecondDeriv x μ lam (P.tangentHessianInv x μ lam w) v = ⟪w, v⟫_ℝ := by
  let kernelForm : P.activeKernel x →ₗ[ℝ] Module.Dual ℝ (P.activeKernel x) :=
    { toFun := fun q ↦
        { toFun := fun u ↦ P.lagrangianSecondDeriv x μ lam q.val u.val
          map_add' := fun a b ↦ by simp
          map_smul' := fun c a ↦ by simp }
      map_add' := fun q₁ q₂ ↦ by ext u; simp
      map_smul' := fun c q ↦ by ext u; simp }
  let r : E →ₗ[ℝ] Module.Dual ℝ (P.activeKernel x) :=
    { toFun := fun u ↦
        { toFun := fun z ↦ ⟪u, z.val⟫_ℝ
          map_add' := fun a b ↦ inner_add_right u a.val b.val
          map_smul' := fun c a ↦ by simp [inner_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext z; exact inner_add_left u₁ u₂ z.val
      map_smul' := fun c u ↦ by ext z; simp [inner_smul_left] }
  have hinj : Function.Injective kernelForm :=
    LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun q hq ↦ by
      by_contra hne
      have hq1 : q.val ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
      have h0 : P.lagrangianSecondDeriv x μ lam q.val q.val = 0 :=
        congr_arg (fun φ : Module.Dual ℝ (P.activeKernel x) ↦ φ q) hq
      linarith [hssosc.pos q.property hq1])
  let eB := LinearEquiv.ofBijective kernelForm
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩
  have hdef : P.tangentHessianInv x μ lam w = (eB.symm (r w)).val := by
    dsimp only [tangentHessianInv]; split_ifs; rfl
  rw [hdef]
  exact congr_arg (fun φ : Module.Dual ℝ (P.activeKernel x) ↦ φ ⟨v, hv⟩)
    (eB.apply_symm_apply (r w))

/-- Complete uniqueness characterization of `P.tangentHessianInv x μ lam w` under SSOSC. -/
theorem eq_tangentHessianInv_iff (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hssosc : P.HasSSOSC x μ lam) (w q : E) :
    q = P.tangentHessianInv x μ lam w ↔
      q ∈ P.activeKernel x ∧
      ∀ v ∈ P.activeKernel x, P.lagrangianSecondDeriv x μ lam q v = ⟪w, v⟫_ℝ := by
  let q₀ := P.tangentHessianInv x μ lam w
  have hq₀_mem := P.tangentHessianInv_mem_activeKernel x μ lam w
  have hq₀_var : ∀ v ∈ P.activeKernel x, P.lagrangianSecondDeriv x μ lam q₀ v = ⟪w, v⟫_ℝ :=
    fun _ hv ↦ P.lagrangianSecondDeriv_tangentHessianInv hssosc w hv
  refine ⟨fun hq ↦ hq ▸ ⟨hq₀_mem, hq₀_var⟩, fun ⟨hq_mem, hq_var⟩ ↦ ?_⟩
  by_contra hne
  have hdiff_ne : q - q₀ ≠ 0 := sub_ne_zero.2 hne
  have hdiff_mem : q - q₀ ∈ P.activeKernel x := (P.activeKernel x).sub_mem hq_mem hq₀_mem
  have hpos := hssosc.pos hdiff_mem hdiff_ne
  have hzero : P.lagrangianSecondDeriv x μ lam (q - q₀) (q - q₀) = 0 := by
    rw [(P.lagrangianSecondDeriv x μ lam).map_sub q q₀, sub_apply,
      hq_var _ hdiff_mem, hq₀_var _ hdiff_mem, sub_self]
  linarith

/-- Definitional characterization of `P.tangentHessianInv x μ lam` (valid whether or not SSOSC
holds). -/
theorem tangentHessianInv_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (w : E) :
    P.tangentHessianInv x μ lam w ∈ P.activeKernel x ∧
      (P.HasSSOSC x μ lam → ∀ v ∈ P.activeKernel x,
        P.lagrangianSecondDeriv x μ lam (P.tangentHessianInv x μ lam w) v = ⟪w, v⟫_ℝ) :=
  ⟨P.tangentHessianInv_mem_activeKernel x μ lam w,
   fun hssosc _ hv ↦ P.lagrangianSecondDeriv_tangentHessianInv hssosc w hv⟩

/-- Under $C^2$ regularity at `x`, `P.tangentHessianInv x μ lam` is symmetric with respect to the
inner product on `E`. -/
theorem isSymmetric_tangentHessianInv (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    LinearMap.IsSymmetric (P.tangentHessianInv x μ lam : E →ₗ[ℝ] E) := by
  intro u v
  by_cases hssosc : P.HasSSOSC x μ lam
  · have hu := P.tangentHessianInv_mem_activeKernel x μ lam u
    have hv := P.tangentHessianInv_mem_activeKernel x μ lam v
    calc ⟪P.tangentHessianInv x μ lam u, v⟫_ℝ
        = ⟪v, P.tangentHessianInv x μ lam u⟫_ℝ := real_inner_comm _ _
      _ = P.lagrangianSecondDeriv x μ lam
            (P.tangentHessianInv x μ lam v) (P.tangentHessianInv x μ lam u) :=
          (P.lagrangianSecondDeriv_tangentHessianInv hssosc v hu).symm
      _ = P.lagrangianSecondDeriv x μ lam
            (P.tangentHessianInv x μ lam u) (P.tangentHessianInv x μ lam v) :=
          P.lagrangianSecondDeriv_symm μ lam hf hEq hIneq _ _
      _ = ⟪u, P.tangentHessianInv x μ lam v⟫_ℝ :=
          P.lagrangianSecondDeriv_tangentHessianInv hssosc u hv
  · simp [P.tangentHessianInv_of_not_hasSSOSC hssosc]

/-- Pointwise symmetry of `P.tangentHessianInv x μ lam` under $C^2$ regularity. -/
theorem inner_tangentHessianInv_left (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (u v : E) :
    ⟪P.tangentHessianInv x μ lam u, v⟫_ℝ = ⟪u, P.tangentHessianInv x μ lam v⟫_ℝ :=
  P.isSymmetric_tangentHessianInv μ lam hf hEq hIneq u v

/-- Positive semidefiniteness of `P.tangentHessianInv x μ lam` on `E` (unconditional). -/
theorem inner_tangentHessianInv_self_nonneg (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (w : E) :
    0 ≤ ⟪P.tangentHessianInv x μ lam w, w⟫_ℝ := by
  by_cases hssosc : P.HasSSOSC x μ lam
  · let q := P.tangentHessianInv x μ lam w
    have hq := P.tangentHessianInv_mem_activeKernel x μ lam w
    have hid : ⟪q, w⟫_ℝ = P.lagrangianSecondDeriv x μ lam q q := by
      rw [real_inner_comm]; exact (P.lagrangianSecondDeriv_tangentHessianInv hssosc w hq).symm
    rw [hid]
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact (hssosc.pos hq hq0).le
  · simp [P.tangentHessianInv_of_not_hasSSOSC hssosc]

/-- Identification of `((P.activeKKTEquiv hlicq hssosc).symm (toDual w, 0, 0)).1` with
`P.tangentHessianInv x μ lam w`. -/
theorem activeKKTEquiv_symm_fst_eq_tangentHessianInv (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (w : E) :
    ((P.activeKKTEquiv hlicq hssosc).symm (InnerProductSpace.toDual ℝ E w, 0, 0)).1 =
      P.tangentHessianInv x μ lam w :=
  (P.eq_tangentHessianInv_iff hssosc w _).2
    ⟨P.activeKKTEquiv_symm_fst_mem_activeKernel hlicq hssosc (InnerProductSpace.toDual ℝ E w),
     fun _ hv ↦ P.lagrangianSecondDeriv_activeKKTEquiv_symm_fst hlicq hssosc
       (InnerProductSpace.toDual ℝ E w) hv⟩

/-- Identification of `((P.activeKKTEquiv hlicq hssosc).symm (-toDual w, 0, 0)).1` with
`-P.tangentHessianInv x μ lam w`. -/
theorem activeKKTEquiv_symm_fst_eq_neg_tangentHessianInv (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam)
    (w : E) :
    ((P.activeKKTEquiv hlicq hssosc).symm (-InnerProductSpace.toDual ℝ E w, 0, 0)).1 =
      -P.tangentHessianInv x μ lam w := by
  symm
  refine (P.eq_activeKKTEquiv_symm_neg_toDual_fst_iff hlicq hssosc w _).2
    ⟨(P.activeKernel x).neg_mem (P.tangentHessianInv_mem_activeKernel x μ lam w), fun v hv ↦ ?_⟩
  rw [map_neg, neg_apply, P.lagrangianSecondDeriv_tangentHessianInv hssosc w hv]

/-- Operator-level Riesz bridge `(P.primalKKTInv hlicq hssosc).comp toDual =
P.tangentHessianInv x μ lam`. -/
@[simp, grind =] theorem primalKKTInv_comp_toDual_eq_tangentHessianInv
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hlicq : P.HasLICQ x) (hssosc : P.HasSSOSC x μ lam) :
    (P.primalKKTInv hlicq hssosc).comp (InnerProductSpace.toDual ℝ E).toContinuousLinearMap =
      P.tangentHessianInv x μ lam := by
  ext w; exact P.activeKKTEquiv_symm_fst_eq_tangentHessianInv hlicq hssosc w
end TangentHessianInv

section HilbertTiltSensitivity
variable {E ιEq ιIneq F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ιEq] [Fintype ιIneq]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **General $C^1$ gradient-perturbed tilt sensitivity at `u₀`**: if `sol : F → E` satisfies
`sol u₀ = x`, `sol u → x`, `sol u ∈ P.feasibleSet` is eventually a local minimizer of
`obj_param u` on `P.feasibleSet`, `obj_param u` has gradient `grad_param u (sol u)` at `sol u`,
`P.obj` has gradient `grad_obj y` near `x`, and `grad_param u (sol u) - grad_obj (sol u) -
S (u - u₀) = o(‖u - u₀‖ + ‖sol u - x‖)`, then
`HasFDerivAt sol (-(P.tangentHessianInv x μ lam).comp S) u₀`. -/
theorem hasFDerivAt_of_gradient_perturbation_at (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam)
    {u₀ : F} {obj_param : F → E → ℝ} {grad_param : F → E → E} {grad_obj : E → E}
    {sol : F → E} {S : F →L[ℝ] E}
    (hsol₀ : sol u₀ = x) (hsol_tend : Tendsto sol (𝓝 u₀) (𝓝 x))
    (hfeas : ∀ᶠ u in 𝓝 u₀, sol u ∈ P.feasibleSet)
    (hmin : ∀ᶠ u in 𝓝 u₀, IsLocalMinOn (obj_param u) P.feasibleSet (sol u))
    (hgrad_param : ∀ᶠ u in 𝓝 u₀, HasGradientAt (obj_param u) (grad_param u (sol u)) (sol u))
    (hgrad_obj : ∀ᶠ y in 𝓝 x, HasGradientAt P.obj (grad_obj y) y)
    (hexp : (fun u ↦ grad_param u (sol u) - grad_obj (sol u) - S (u - u₀)) =o[𝓝 u₀]
      (fun u ↦ ‖u - u₀‖ + ‖sol u - x‖)) :
    HasFDerivAt sol (-(P.tangentHessianInv x μ lam).comp S) u₀ := by
  let toDualCLM : E →L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  have hdiff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ (obj_param u) (sol u) :=
    hgrad_param.mono fun _ hg ↦ (hasGradientAt_iff_hasFDerivAt.1 hg).differentiableAt
  have hexp_dual : (fun u ↦ fderiv ℝ (obj_param u) (sol u) - fderiv ℝ P.obj (sol u) -
      (toDualCLM.comp S) (u - u₀)) =o[𝓝 u₀] (fun u ↦ ‖u - u₀‖ + ‖sol u - x‖) := by
    refine isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [isLittleO_iff.1 hexp hc, hgrad_param, hsol_tend.eventually hgrad_obj]
      with u hu hgp hgo
    have hf1 := (hasGradientAt_iff_hasFDerivAt.1 hgp).fderiv
    have hf2 := (hasGradientAt_iff_hasFDerivAt.1 hgo).fderiv
    have heq : fderiv ℝ (obj_param u) (sol u) - fderiv ℝ P.obj (sol u) -
        (toDualCLM.comp S) (u - u₀) =
        InnerProductSpace.toDual ℝ E (grad_param u (sol u) - grad_obj (sol u) - S (u - u₀)) := by
      simp [toDualCLM, hf1, hf2]
    rwa [heq, LinearIsometryEquiv.norm_map]
  have hfd := P.hasFDerivAt_of_eventually_isLocalMinOn hf hEq hIneq hlicq hkkt hstrict hssosc
    hsol₀ hsol_tend hfeas hmin hdiff hexp_dual
  refine hfd.congr_fderiv ?_
  ext u; simp [toDualCLM, P.activeKKTEquiv_symm_fst_eq_tangentHessianInv hlicq hssosc]

/-- **General $C^1$ gradient-perturbed tilt sensitivity at `0 : F`**. -/
theorem hasFDerivAt_of_gradient_perturbation (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam)
    {obj_param : F → E → ℝ} {grad_param : F → E → E} {grad_obj : E → E}
    {sol : F → E} {S : F →L[ℝ] E}
    (hsol₀ : sol 0 = x) (hsol_tend : Tendsto sol (𝓝 0) (𝓝 x))
    (hfeas : ∀ᶠ u in 𝓝 0, sol u ∈ P.feasibleSet)
    (hmin : ∀ᶠ u in 𝓝 0, IsLocalMinOn (obj_param u) P.feasibleSet (sol u))
    (hgrad_param : ∀ᶠ u in 𝓝 0, HasGradientAt (obj_param u) (grad_param u (sol u)) (sol u))
    (hgrad_obj : ∀ᶠ y in 𝓝 x, HasGradientAt P.obj (grad_obj y) y)
    (hexp : (fun u ↦ grad_param u (sol u) - grad_obj (sol u) - S u) =o[𝓝 0]
      (fun u ↦ ‖u‖ + ‖sol u - x‖)) :
    HasFDerivAt sol (-(P.tangentHessianInv x μ lam).comp S) 0 :=
  P.hasFDerivAt_of_gradient_perturbation_at hf hEq hIneq hlicq hkkt hstrict hssosc
    hsol₀ hsol_tend hfeas hmin hgrad_param hgrad_obj (by simpa only [sub_zero] using hexp)

/-- **Linear tilt sensitivity centered at `x`**: if `sol : E → E` satisfies `sol 0 = x`,
`sol v → x`, and `sol v ∈ P.feasibleSet` locally minimizes `y ↦ P.obj y + ⟪v, y - x⟫_ℝ` on
`P.feasibleSet` for `v` near `0`, then `HasFDerivAt sol (-P.tangentHessianInv x μ lam) 0`. -/
theorem hasFDerivAt_of_linear_tilt_sub (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam) {sol : E → E}
    (hsol₀ : sol 0 = x) (hsol_tend : Tendsto sol (𝓝 0) (𝓝 x))
    (hfeas : ∀ᶠ v in 𝓝 0, sol v ∈ P.feasibleSet)
    (hmin : ∀ᶠ v in 𝓝 0, IsLocalMinOn (fun y ↦ P.obj y + ⟪v, y - x⟫_ℝ) P.feasibleSet (sol v)) :
    HasFDerivAt sol (-P.tangentHessianInv x μ lam) 0 := by
  have hgo : ∀ᶠ y in 𝓝 x, HasGradientAt P.obj (∇ P.obj y) y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ (hy.differentiableAt (by norm_num)).hasGradientAt
  have hgp : ∀ᶠ v in 𝓝 0,
      HasGradientAt (fun y ↦ P.obj y + ⟪v, y - x⟫_ℝ) (∇ P.obj (sol v) + v) (sol v) := by
    filter_upwards [hsol_tend.eventually hgo] with v hv
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.1 hv).fun_add
      ((InnerProductSpace.toDual ℝ E v).hasFDerivAt.comp (sol v)
        ((hasFDerivAt_id (sol v)).sub_const x))
  have hexp : (fun v : E ↦ (∇ P.obj (sol v) + v) - ∇ P.obj (sol v) -
      ContinuousLinearMap.id ℝ E v) =o[𝓝 0] (fun v ↦ ‖v‖ + ‖sol v - x‖) := by
    simp only [add_sub_cancel_left, ContinuousLinearMap.id_apply, sub_self, isLittleO_zero]
  simpa using P.hasFDerivAt_of_gradient_perturbation hf hEq hIneq hlicq hkkt hstrict hssosc
    (grad_param := fun v y ↦ ∇ P.obj y + v) (grad_obj := fun y ↦ ∇ P.obj y)
    (S := ContinuousLinearMap.id ℝ E) hsol₀ hsol_tend hfeas hmin hgp hgo hexp

/-- **Uncentered linear tilt sensitivity**: if `sol : E → E` satisfies `sol 0 = x`, `sol v → x`,
and `sol v ∈ P.feasibleSet` locally minimizes `y ↦ P.obj y + ⟪v, y⟫_ℝ` on `P.feasibleSet` for
`v` near `0`, then `HasFDerivAt sol (-P.tangentHessianInv x μ lam) 0`. -/
theorem hasFDerivAt_of_linear_tilt (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam) {sol : E → E}
    (hsol₀ : sol 0 = x) (hsol_tend : Tendsto sol (𝓝 0) (𝓝 x))
    (hfeas : ∀ᶠ v in 𝓝 0, sol v ∈ P.feasibleSet)
    (hmin : ∀ᶠ v in 𝓝 0, IsLocalMinOn (fun y ↦ P.obj y + ⟪v, y⟫_ℝ) P.feasibleSet (sol v)) :
    HasFDerivAt sol (-P.tangentHessianInv x μ lam) 0 := by
  refine P.hasFDerivAt_of_linear_tilt_sub hf hEq hIneq hlicq hkkt hstrict hssosc
    hsol₀ hsol_tend hfeas (hmin.mono fun v hv ↦ ?_)
  rw [IsLocalMinOn, IsMinFilter] at hv ⊢
  exact hv.mono fun y hy ↦ by
    linarith [inner_sub_right (𝕜 := ℝ) v y x, inner_sub_right (𝕜 := ℝ) v (sol v) x]
end HilbertTiltSensitivity

end NonlinearProgram

/-! ### 5. Concrete Non-Vacuity and Strict-Complementarity Sharpness Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

private lemma not_differentiableAt_max_neg_zero :
    ¬ DifferentiableAt ℝ (fun v : ℝ ↦ max (-v) 0) 0 := by
  intro h
  have hd := h.hasDerivAt
  let sPos : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  let sNeg : ℕ → ℝ := fun n ↦ -sPos n
  have hpos_ne : ∀ n, sPos n ≠ 0 := fun n ↦ (one_div_pos.2 (Nat.cast_add_one_pos n)).ne'
  have hneg_ne : ∀ n, sNeg n ≠ 0 := fun n ↦ neg_ne_zero.2 (hpos_ne n)
  have hpos0 : Tendsto sPos atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos_tend : Tendsto sPos atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hpos0, Eventually.of_forall hpos_ne⟩
  have hneg_tend : Tendsto sNeg atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [neg_zero] using hpos0.neg,
      Eventually.of_forall hneg_ne⟩
  have hsl_pos := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hpos_tend
  have hsl_neg := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hneg_tend
  have h0 : deriv (fun v : ℝ ↦ max (-v) 0) 0 = 0 :=
    tendsto_nhds_unique hsl_pos (tendsto_const_nhds.congr fun n ↦ by
      have hp : 0 < sPos n := one_div_pos.2 (Nat.cast_add_one_pos n)
      simp [Function.comp_apply, max_eq_right (neg_nonpos.2 hp.le)])
  have hm1 : deriv (fun v : ℝ ↦ max (-v) 0) 0 = -1 :=
    tendsto_nhds_unique hsl_neg (tendsto_const_nhds.congr fun n ↦ by
      have hp : 0 < sPos n := one_div_pos.2 (Nat.cast_add_one_pos n)
      have hn : sPos n ≠ 0 := hp.ne'
      dsimp only [Function.comp_apply, sNeg]
      rw [zero_add, neg_neg, max_eq_left hp.le]
      simp only [neg_zero, max_self, sub_zero, smul_eq_mul, inv_neg]
      field_simp [hn])
  linarith

/-- **Positive nonlinear active-constraint sensitivity witness on `EuclideanSpace ℝ (Fin 2)`**:
minimizing $f(x_0, x_1) = \tfrac{1}{2}(x_0 - 2)^2 + x_1^2$ subject to the unit-disk inequality
$g_0(x_0, x_1) = \tfrac{1}{2}(1 - x_0^2 - x_1^2) \ge 0$ at $x^\star = (1, 0)$ with multiplier
$\lambda_0^\star = 1 > 0$ satisfies $C^2$ smoothness, LICQ, KKT optimality, strict
complementarity, and SSOSC, with explicit tangent-projected Hessian inverse
`P.tangentHessianInv x^\star isEmptyElim lam w = (0, w_1 / 3)` reflecting the active boundary
curvature $+1$ added to the objective curvature $+2$. -/
theorem exists_nonlinear_active_tangentHessianInv_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      x = WithLp.toLp 2 ![1, 0] ∧ lam 0 = 1 ∧
      ContDiff ℝ 2 P.obj ∧ (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧
      (0 : Fin 1) ∈ P.activeSet x ∧ P.HasLICQ x ∧
      P.IsKKTPoint x isEmptyElim lam ∧ P.HasStrictComplementarity x lam ∧
      P.HasSSOSC x isEmptyElim lam ∧
      ∀ w : EuclideanSpace ℝ (Fin 2),
        P.tangentHessianInv x isEmptyElim lam w = WithLp.toLp 2 ![0, w 1 / 3] := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ (1 / 2 : ℝ) * (y 0 - 2) ^ 2 + (y 1) ^ 2, isEmptyElim,
     fun _ y ↦ (1 / 2 : ℝ) * (1 - (y 0) ^ 2 - (y 1) ^ 2)⟩
  let x : R2 := WithLp.toLp 2 ![1, 0]
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hobj_cd : ContDiff ℝ 2 P.obj :=
    (contDiff_const.mul (((proj2 0).contDiff.sub contDiff_const).pow 2)).add
      ((proj2 1).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦
    contDiff_const.mul ((contDiff_const.sub ((proj2 0).contDiff.pow 2)).sub
      ((proj2 1).contDiff.pow 2))
  have hact : (0 : Fin 1) ∈ P.activeSet x := by
    rw [P.mem_activeSet_iff]; dsimp [P]; rw [hx0, hx1]; norm_num
  have hf_d : ∀ y : R2, fderiv ℝ P.obj y = (y 0 - 2) • proj2 0 + (2 * y 1) • proj2 1 := fun y ↦ by
    have h1 : HasFDerivAt (fun z : R2 ↦ (1 / 2 : ℝ) * (z 0 - 2) ^ 2) ((y 0 - 2) • proj2 0) y :=
      ((((proj2 0).hasFDerivAt.sub_const (2 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp; ring)
    exact (h1.fun_add (hasFDerivAt_coord_sq 1 y)).fderiv
  have hg_d : ∀ y : R2, fderiv ℝ (P.ineqCon 0) y = (-y 0) • proj2 0 - y 1 • proj2 1 := fun y ↦
    (((((hasFDerivAt_const (1 : ℝ) y).fun_sub (hasFDerivAt_coord_sq 0 y)).fun_sub
      (hasFDerivAt_coord_sq 1 y)).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp; ring)).fderiv
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]; intro _ l _ hsum
    have hev := congr_arg (fun L : StrongDual ℝ R2 ↦ L x) hsum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_empty,
      zero_add, smul_apply, smul_eq_mul, zero_apply] at hev
    have hl0 : l 0 = 0 := by rw [hg_d x] at hev; simpa [hx0, hx1] using hev
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact hl0⟩
  have hkkt : P.IsKKTPoint x isEmptyElim lam := (P.isKKTPoint_iff x isEmptyElim lam).2
    ⟨(P.isFeasible_iff x).2 ⟨isEmptyElim, fun _ ↦ by dsimp [P]; rw [hx0, hx1]; norm_num⟩,
     fun _ ↦ zero_le_one, fun _ ↦ by dsimp [P, lam]; rw [hx0, hx1]; norm_num,
     by ext v; simp [hf_d, hg_d, lam, hx0, hx1]; ring⟩
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P.lagrangian z isEmptyElim lam) y) =
      fun y : R2 ↦ (2 * y 0 - 2) • proj2 0 + (3 * y 1) • proj2 1 := by
    ext y v
    rw [P.fderiv_lagrangian isEmptyElim lam (hobj_cd.differentiable (by norm_num) y)
      isEmptyElim (fun j ↦ (hineq_cd j).differentiable (by norm_num) y)]
    simp [hf_d, hg_d, lam]; ring
  have hL2 : P.lagrangianSecondDeriv x isEmptyElim lam =
      ((2 : ℝ) • proj2 0).smulRight (proj2 0) + ((3 : ℝ) • proj2 1).smulRight (proj2 1) := by
    rw [P.lagrangianSecondDeriv_def, hL_d]
    exact (((((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).sub_const (2 : ℝ)).smul_const
      (proj2 0)).fun_add (((proj2 1).hasFDerivAt.const_mul (3 : ℝ)).smul_const (proj2 1))).fderiv
  have hker_iff : ∀ v : R2, v ∈ P.activeKernel x ↔ v 0 = 0 := fun v ↦ by
    rw [P.mem_activeKernel_iff]
    refine ⟨fun hv ↦ ?_, fun hv0 ↦ ⟨isEmptyElim, fun j _ ↦ ?_⟩⟩
    · have := hv.2 0 hact; rw [hg_d, hx0, hx1] at this; simpa [proj2_apply] using this
    · fin_cases j; rw [hg_d, hx0, hx1]; simp [hv0]
  have hssosc : P.HasSSOSC x isEmptyElim lam := fun p hp hne ↦ by
    have hp0 : p 0 = 0 := (hker_iff p).1 hp
    have hp1 : p 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> [exact hp0; exact h1])
    rw [hL2]
    have hv : (((2 : ℝ) • proj2 0).smulRight (proj2 0) +
        ((3 : ℝ) • proj2 1).smulRight (proj2 1)) p p = 2 * (p 0) ^ 2 + 3 * (p 1) ^ 2 := by
      simp; ring
    rw [hv, hp0]; linarith [sq_pos_of_ne_zero hp1]
  refine ⟨P, x, lam, rfl, rfl, hobj_cd, hineq_cd, hact, hlicq, hkkt, fun _ _ ↦ zero_lt_one,
    hssosc, fun w ↦ ?_⟩
  symm
  refine (P.eq_tangentHessianInv_iff hssosc w (WithLp.toLp 2 ![0, w 1 / 3])).2
    ⟨(hker_iff _).2 rfl, fun v hv ↦ ?_⟩
  have hv0 : v 0 = 0 := (hker_iff v).1 hv
  rw [hL2, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, hv0]; ring

/-- **Sharpness witness for strict complementarity on `ℝ`**: for $\min \{ \tfrac{1}{2} y^2 \mid
y \ge 0 \}$ at $x^\star = 0$, the unique KKT multiplier is $\lambda_0^\star = 0$; $C^2$
regularity, LICQ, KKT optimality, and SSOSC all hold while strict complementarity fails, and the
exact global tilt minimizer $v \mapsto \max(-v, 0)$ of $y \mapsto \tfrac{1}{2} y^2 + \langle v,
y \rangle_{\mathbb{R}}$ on $\{y \mid y \ge 0\}$ is continuous at $0$ yet **not** differentiable at
$0$. -/
theorem exists_not_strict_compl_nondiff_tilt_minimizer_real :
    ∃ (P : NonlinearProgram ℝ Empty (Fin 1)) (sol : ℝ → ℝ),
      sol = (fun v : ℝ ↦ max (-v) 0) ∧
      ContDiff ℝ 2 P.obj ∧ (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧
      (0 : Fin 1) ∈ P.activeSet 0 ∧ P.HasLICQ 0 ∧
      P.IsKKTPoint 0 isEmptyElim 0 ∧ P.HasSSOSC 0 isEmptyElim 0 ∧
      ¬ P.HasStrictComplementarity 0 0 ∧
      sol 0 = 0 ∧ Continuous sol ∧
      (∀ v : ℝ, sol v ∈ P.feasibleSet ∧
        IsMinOn (fun y : ℝ ↦ P.obj y + ⟪v, y⟫_ℝ) P.feasibleSet (sol v)) ∧
      ¬ DifferentiableAt ℝ sol 0 := by
  let P : NonlinearProgram ℝ Empty (Fin 1) :=
    ⟨fun y ↦ (1 / 2 : ℝ) * y ^ 2, isEmptyElim, fun _ y ↦ y⟩
  let sol : ℝ → ℝ := fun v ↦ max (-v) 0
  have hobj_cd : ContDiff ℝ 2 P.obj := contDiff_const.mul (contDiff_id.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ contDiff_id
  have hact : (0 : Fin 1) ∈ P.activeSet 0 := (P.mem_activeSet_iff).2 rfl
  have hf_d : ∀ y : ℝ, fderiv ℝ P.obj y = y • ContinuousLinearMap.id ℝ ℝ := fun y ↦
    (((hasFDerivAt_id y).pow 2).const_mul (1 / 2 : ℝ) |>.congr_fderiv (by ext; simp)).fderiv
  have hg_d : fderiv ℝ (P.ineqCon 0) 0 = ContinuousLinearMap.id ℝ ℝ :=
    (hasFDerivAt_id (0 : ℝ)).fderiv
  have hlicq : P.HasLICQ 0 := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero 0]; intro _ l _ hsum
    have hl0 : l 0 = 0 := by
      simpa [P, hg_d] using congr_arg (fun L : StrongDual ℝ ℝ ↦ L 1) hsum
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact hl0⟩
  have hkkt : P.IsKKTPoint 0 isEmptyElim 0 := (P.isKKTPoint_iff 0 isEmptyElim 0).2
    ⟨(P.isFeasible_iff 0).2 ⟨isEmptyElim, fun _ ↦ le_rfl⟩,
     fun _ ↦ le_rfl, fun _ ↦ by simp, by simp [hf_d]⟩
  have hssosc : P.HasSSOSC 0 isEmptyElim 0 := fun p hp hne ↦
    absurd (by simpa [hg_d] using ((P.mem_activeKernel_iff).1 hp).2 0 hact) hne
  refine ⟨P, sol, rfl, hobj_cd, hineq_cd, hact, hlicq, hkkt, hssosc,
    fun hsc ↦ lt_irrefl (0 : ℝ) (hsc 0 hact), by simp [sol], continuous_neg.max continuous_const,
    fun v ↦ ?_, not_differentiableAt_max_neg_zero⟩
  refine ⟨(P.mem_feasibleSet_iff).2 ⟨isEmptyElim, fun _ ↦ le_max_right (-v) 0⟩, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := ((P.isFeasible_iff y).1 ((P.mem_feasibleSet_iff).1 hy)).2 0
  change (1 / 2 : ℝ) * (max (-v) 0) ^ 2 + ⟪v, max (-v) 0⟫_ℝ ≤ (1 / 2 : ℝ) * y ^ 2 + ⟪v, y⟫_ℝ
  simp only [Real.inner_apply]
  by_cases hv : 0 ≤ -v
  · rw [max_eq_left hv]; nlinarith [sq_nonneg (y + v)]
  · push Not at hv; rw [max_eq_right hv.le]
    nlinarith [mul_nonneg hy0 (show 0 ≤ v by linarith), sq_nonneg y]

end Witnesses

end Optimization

