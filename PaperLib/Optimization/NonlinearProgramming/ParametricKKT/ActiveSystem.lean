module

public import PaperLib.Optimization.NonlinearProgramming.ParametricKKT.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Active KKT Residual Systems and Local Primal-Dual Uniqueness

Active-constraint KKT residual mappings, Jacobian invertibility, and local primal-dual KKT
uniqueness for smooth parametric nonlinear programs:

1. **Active KKT residual map (`activeKKTMap`)**: definition over an active-inequality indexing
   `idx : ιA → ιIneq`, `_def` and `@[simp, grind =]` APIs, $C^1$ regularity under joint $C^2$
   problem data (`activeKKTMap_contDiffAt`), explicit partial Fréchet derivative formula
   (`activeKKTMap_fst_fderiv_apply`), finite-dimensional Jacobian invertibility under LICQ, KKT,
   and SSOSC (`activeKKTMap_fst_fderiv_isInvertible`), and the implicit sensitivity identity
   (`activeKKTMap_sensitivity_eq_zero`).
2. **Local primal-dual KKT uniqueness (`exists_nhds_unique_isKKTPoint`)**: LICQ multiplier
   boundedness and compactness argument showing that near a jointly $C^2$ KKT point satisfying
   LICQ and strict complementarity, any branch locally equivalent to vanishing of
   `activeKKTMap idx` uniquely captures all nearby KKT triples `(w, μ, lam)`.

## Main declarations

- `Optimization.ParametricNonlinearProgram.activeKKTMap`,
  `Optimization.ParametricNonlinearProgram.activeKKTMap_def`,
  `Optimization.ParametricNonlinearProgram.activeKKTMap_apply`,
  `Optimization.ParametricNonlinearProgram.activeKKTMap_contDiffAt`,
  `Optimization.ParametricNonlinearProgram.activeKKTMap_fst_fderiv_apply`,
  `Optimization.ParametricNonlinearProgram.activeKKTMap_fst_fderiv_isInvertible`,
  `Optimization.ParametricNonlinearProgram.activeKKTMap_sensitivity_eq_zero`.
- `Optimization.ParametricNonlinearProgram.exists_nhds_unique_isKKTPoint`.

## References

* Zawadi Mdoe, Dinesh Krishnamoorthy, Johannes Jäschke, *Stability Properties of the Adaptive
  Horizon Multi-Stage MPC*, arXiv:2305.19448 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff

namespace Optimization

namespace ParametricNonlinearProgram

/-! ### 1. Active KKT Residual Map and Jacobian Invertibility -/

section ActiveKKTMap

private lemma contDiffAt_partial_fst {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {g : E × P → ℝ} {w : E} {p : P}
    (hg : ContDiffAt ℝ n g (w, p)) : ContDiffAt ℝ n (fun w' ↦ g (w', p)) w :=
  hg.comp w (contDiffAt_id.prodMk contDiffAt_const)

private lemma sum_image_eq_sum_all {ιA ι M : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ιA] [Fintype ι] (idx : ιA → ι) (hidx : Function.Injective idx)
    (c : ι → ℝ) (v : ι → M) (hzero : ∀ j, j ∉ Set.range idx → c j = 0) :
    (∑ a : ιA, c (idx a) • v (idx a)) = ∑ j : ι, c j • v j := by
  classical
  have hsub := Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))
    (f := fun j ↦ c j • v j) fun j _ hj ↦ by
      have hj' : j ∉ Set.range idx := fun ⟨a, ha⟩ ↦
        hj (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
      rw [hzero j hj', zero_smul]
  rw [← hsub, Finset.sum_image fun _ _ _ _ h ↦ hidx h]

private lemma eq_zero_of_hasLICQ_sum_idx_eq_zero {E P ιEq ιIneq ιA : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Finite ιIneq] [Fintype ιA]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq)
    (hidx_inj : Function.Injective idx) {w₀ : E} {p₀ : P}
    (hidx_range : Set.range idx = (Q.atParam p₀).activeSet w₀)
    (hlicq : (Q.atParam p₀).HasLICQ w₀) (cEq : ιEq → ℝ) (cA : ιA → ℝ)
    (hsum : (∑ i : ιEq, cEq i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) +
      (∑ a : ιA, cA a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀) = 0) :
    cEq = 0 ∧ cA = 0 := by
  classical
  let _ := Fintype.ofFinite ιIneq
  let P₀ := Q.atParam p₀
  let ext : ιIneq → ℝ := fun j ↦
    if hj : j ∈ P₀.activeSet w₀ then cA (Classical.choose (hidx_range ▸ hj)) else 0
  have hext_off : ∀ j, j ∉ P₀.activeSet w₀ → ext j = 0 := fun j hj ↦ by
    dsimp only [ext]; exact dite_eq_right hj
  have hext_idx : ∀ a : ιA, ext (idx a) = cA a := fun a ↦ by
    have ha : idx a ∈ P₀.activeSet w₀ := hidx_range ▸ ⟨a, rfl⟩
    simp only [ext, ha, ↓reduceDIte]
    exact congr_arg cA (hidx_inj (Classical.choose_spec (hidx_range ▸ ha)))
  have hsum_ext : ∑ j : ιIneq, ext j • fderiv ℝ (P₀.ineqCon j) w₀ =
      ∑ a : ιA, cA a • fderiv ℝ (P₀.ineqCon (idx a)) w₀ := by
    rw [← sum_image_eq_sum_all idx hidx_inj ext (fun j ↦ fderiv ℝ (P₀.ineqCon j) w₀)
      fun j hj ↦ hext_off j (by rwa [← hidx_range])]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hext_idx a]
  obtain ⟨hcEq, hext0⟩ := (P₀.hasLICQ_iff_forall_sum_eq_zero w₀).1 hlicq cEq ext hext_off
    (by rwa [hsum_ext])
  exact ⟨hcEq, funext fun a ↦ by rw [← hext_idx a]; exact congr_fun hext0 (idx a)⟩

/-- The **active KKT residual map** associated with a parametric nonlinear program `Q` and an
active-inequality indexing `idx : ιA → ιIneq`:
`G ((w, μ, λ_A), p) = (∇_w L(w, μ, λ_A, p), (h_i(w, p)), (g_{idx(a)}(w, p)))`. -/
noncomputable def activeKKTMap {E P ιEq ιIneq ιA : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιA]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq) :
    (E × (ιEq → ℝ) × (ιA → ℝ)) × P → StrongDual ℝ E × (ιEq → ℝ) × (ιA → ℝ) :=
  fun z ↦
    (fderiv ℝ (Q.atParam z.2).obj z.1.1 -
        (∑ i : ιEq, z.1.2.1 i • fderiv ℝ ((Q.atParam z.2).eqCon i) z.1.1) -
        (∑ a : ιA, z.1.2.2 a • fderiv ℝ ((Q.atParam z.2).ineqCon (idx a)) z.1.1),
      fun i : ιEq ↦ Q.eqCon i (z.1.1, z.2),
      fun a : ιA ↦ Q.ineqCon (idx a) (z.1.1, z.2))

/-- Definitional unfolding of `ParametricNonlinearProgram.activeKKTMap`. -/
theorem activeKKTMap_def {E P ιEq ιIneq ιA : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιA]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq) :
    Q.activeKKTMap idx = fun z ↦
      (fderiv ℝ (Q.atParam z.2).obj z.1.1 -
          (∑ i : ιEq, z.1.2.1 i • fderiv ℝ ((Q.atParam z.2).eqCon i) z.1.1) -
          (∑ a : ιA, z.1.2.2 a • fderiv ℝ ((Q.atParam z.2).ineqCon (idx a)) z.1.1),
        fun i : ιEq ↦ Q.eqCon i (z.1.1, z.2),
        fun a : ιA ↦ Q.ineqCon (idx a) (z.1.1, z.2)) := by
  rfl

@[simp, grind =]
theorem activeKKTMap_apply {E P ιEq ιIneq ιA : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιA]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq)
    (w : E) (μ : ιEq → ℝ) (lamA : ιA → ℝ) (p : P) :
    Q.activeKKTMap idx ((w, μ, lamA), p) =
      (fderiv ℝ (Q.atParam p).obj w -
          (∑ i : ιEq, μ i • fderiv ℝ ((Q.atParam p).eqCon i) w) -
          (∑ a : ιA, lamA a • fderiv ℝ ((Q.atParam p).ineqCon (idx a)) w),
        fun i : ιEq ↦ Q.eqCon i (w, p),
        fun a : ιA ↦ Q.ineqCon (idx a) (w, p)) := by
  rfl

section ActiveKKTReg
variable {E P ιEq ιIneq ιA : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιA]

/-- Under joint $C^2$ regularity at `(w₀, p₀)`, `Q.activeKKTMap idx` is $C^1$ at
`((w₀, μ₀, lamA₀), p₀)`. -/
theorem activeKKTMap_contDiffAt (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq)
    {w₀ : E} {μ₀ : ιEq → ℝ} {lamA₀ : ιA → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ a, ContDiffAt ℝ 2 (Q.ineqCon (idx a)) (w₀, p₀)) :
    ContDiffAt ℝ 1 (Q.activeKKTMap idx) ((w₀, μ₀, lamA₀), p₀) := by
  let Z := E × (ιEq → ℝ) × (ιA → ℝ)
  let wpProj : Z × P → E × P := fun zp ↦ (zp.1.1, zp.2)
  have hwp_cd : ContDiff ℝ 1 wpProj := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hf1 : ContDiffAt ℝ 1 (fun zp : Z × P ↦ fderiv ℝ (Q.atParam zp.2).obj zp.1.1)
      ((w₀, μ₀, lamA₀), p₀) := by
    have h := (contDiffAt_fderiv_atParam hf (n := 1) (by norm_num) (by norm_num)).comp
      ((w₀, μ₀, lamA₀), p₀) hwp_cd.contDiffAt
    exact h
  have hEq1 : ∀ i : ιEq,
      ContDiffAt ℝ 1 (fun zp : Z × P ↦ zp.1.2.1 i • fderiv ℝ ((Q.atParam zp.2).eqCon i) zp.1.1)
        ((w₀, μ₀, lamA₀), p₀) := fun i ↦ by
    have hproj : ContDiffAt ℝ 1 (fun zp : Z × P ↦ zp.1.2.1 i) ((w₀, μ₀, lamA₀), p₀) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).contDiff.contDiffAt.comp
        ((w₀, μ₀, lamA₀), p₀) (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
    have hd : ContDiffAt ℝ 1 (fun zp : Z × P ↦ fderiv ℝ ((Q.atParam zp.2).eqCon i) zp.1.1)
        ((w₀, μ₀, lamA₀), p₀) := by
      have h := (contDiffAt_fderiv_atParam (hEq i) (n := 1) (by norm_num) (by norm_num)).comp
        ((w₀, μ₀, lamA₀), p₀) hwp_cd.contDiffAt
      exact h
    exact hproj.smul hd
  have hIneq1 : ∀ a : ιA, ContDiffAt ℝ 1
      (fun zp : Z × P ↦ zp.1.2.2 a • fderiv ℝ ((Q.atParam zp.2).ineqCon (idx a)) zp.1.1)
      ((w₀, μ₀, lamA₀), p₀) := fun a ↦ by
    have hproj : ContDiffAt ℝ 1 (fun zp : Z × P ↦ zp.1.2.2 a) ((w₀, μ₀, lamA₀), p₀) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιA ↦ ℝ) a).contDiff.contDiffAt.comp
        ((w₀, μ₀, lamA₀), p₀) (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
    have hd : ContDiffAt ℝ 1
        (fun zp : Z × P ↦ fderiv ℝ ((Q.atParam zp.2).ineqCon (idx a)) zp.1.1)
        ((w₀, μ₀, lamA₀), p₀) := by
      have h := (contDiffAt_fderiv_atParam (hIneq a) (n := 1) (by norm_num) (by norm_num)).comp
        ((w₀, μ₀, lamA₀), p₀) hwp_cd.contDiffAt
      exact h
    exact hproj.smul hd
  have hcomp1 : ContDiffAt ℝ 1 (fun zp : Z × P ↦ (Q.activeKKTMap idx zp).1)
      ((w₀, μ₀, lamA₀), p₀) :=
    (hf1.sub (ContDiffAt.sum fun i _ ↦ hEq1 i)).sub (ContDiffAt.sum fun a _ ↦ hIneq1 a)
  have hcomp2 : ContDiffAt ℝ 1 (fun zp : Z × P ↦ fun i : ιEq ↦ Q.eqCon i (wpProj zp))
      ((w₀, μ₀, lamA₀), p₀) :=
    contDiffAt_pi.2 fun i ↦ ((hEq i).of_le one_le_two).comp ((w₀, μ₀, lamA₀), p₀) hwp_cd.contDiffAt
  have hcomp3 : ContDiffAt ℝ 1 (fun zp : Z × P ↦ fun a : ιA ↦ Q.ineqCon (idx a) (wpProj zp))
      ((w₀, μ₀, lamA₀), p₀) :=
    contDiffAt_pi.2 fun a ↦
      ((hIneq a).of_le one_le_two).comp ((w₀, μ₀, lamA₀), p₀) hwp_cd.contDiffAt
  exact hcomp1.prodMk (hcomp2.prodMk hcomp3)

private lemma activeKKTMap_hasFDerivAt_fst (Q : ParametricNonlinearProgram E P ιEq ιIneq)
    (idx : ιA → ιIneq) {w₀ : E} {μ₀ : ιEq → ℝ} {lamA₀ : ιA → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ a, ContDiffAt ℝ 2 (Q.ineqCon (idx a)) (w₀, p₀)) :
    let Z := E × (ιEq → ℝ) × (ιA → ℝ)
    let z₀ : Z := (w₀, μ₀, lamA₀)
    let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (ιA → ℝ))
    let snd1Z := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιA → ℝ)).comp
      (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (ιA → ℝ)))
    let snd2Z := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιA → ℝ)).comp
      (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (ιA → ℝ)))
    let P₀ := Q.atParam p₀
    let DF1 : Z →L[ℝ] StrongDual ℝ E :=
      (fderiv ℝ (fderiv ℝ P₀.obj) w₀).comp fstZ -
        (∑ i : ιEq, (μ₀ i • ((fderiv ℝ (fderiv ℝ (P₀.eqCon i)) w₀).comp fstZ) +
          ((ContinuousLinearMap.proj i).comp snd1Z).smulRight (fderiv ℝ (P₀.eqCon i) w₀))) -
        (∑ a : ιA, (lamA₀ a • ((fderiv ℝ (fderiv ℝ (P₀.ineqCon (idx a))) w₀).comp fstZ) +
          ((ContinuousLinearMap.proj a).comp snd2Z).smulRight
            (fderiv ℝ (P₀.ineqCon (idx a)) w₀)))
    let DF2 : Z →L[ℝ] (ιEq → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ (fderiv ℝ (P₀.eqCon i) w₀).comp fstZ
    let DF3 : Z →L[ℝ] (ιA → ℝ) :=
      ContinuousLinearMap.pi fun a ↦ (fderiv ℝ (P₀.ineqCon (idx a)) w₀).comp fstZ
    HasFDerivAt (fun z : Z ↦ Q.activeKKTMap idx (z, p₀)) (DF1.prod (DF2.prod DF3)) z₀ := by
  intro Z z₀ fstZ snd1Z snd2Z P₀ DF1 DF2 DF3
  have hfP : ContDiffAt ℝ 2 P₀.obj w₀ := contDiffAt_partial_fst hf
  have hEqP : ∀ i, ContDiffAt ℝ 2 (P₀.eqCon i) w₀ := fun i ↦ contDiffAt_partial_fst (hEq i)
  have hIneqP : ∀ a, ContDiffAt ℝ 2 (P₀.ineqCon (idx a)) w₀ :=
    fun a ↦ contDiffAt_partial_fst (hIneq a)
  have hasF : ∀ {g : E → ℝ}, ContDiffAt ℝ 2 g w₀ →
      HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) w₀) w₀ := fun hg ↦
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdf : HasFDerivAt (fun z : Z ↦ fderiv ℝ P₀.obj z.1)
      ((fderiv ℝ (fderiv ℝ P₀.obj) w₀).comp fstZ) z₀ :=
    (hasF hfP).comp z₀ fstZ.hasFDerivAt
  have hdeq : HasFDerivAt (fun z : Z ↦ ∑ i : ιEq, z.2.1 i • fderiv ℝ (P₀.eqCon i) z.1)
      (∑ i : ιEq, (μ₀ i • ((fderiv ℝ (fderiv ℝ (P₀.eqCon i)) w₀).comp fstZ) +
        ((ContinuousLinearMap.proj i).comp snd1Z).smulRight (fderiv ℝ (P₀.eqCon i) w₀))) z₀ :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp snd1Z).hasFDerivAt.fun_smul
        ((hasF (hEqP i)).comp z₀ fstZ.hasFDerivAt)
  have hdineq : HasFDerivAt
      (fun z : Z ↦ ∑ a : ιA, z.2.2 a • fderiv ℝ (P₀.ineqCon (idx a)) z.1)
      (∑ a : ιA, (lamA₀ a • ((fderiv ℝ (fderiv ℝ (P₀.ineqCon (idx a))) w₀).comp fstZ) +
        ((ContinuousLinearMap.proj a).comp snd2Z).smulRight
          (fderiv ℝ (P₀.ineqCon (idx a)) w₀))) z₀ :=
    HasFDerivAt.fun_sum fun a _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιA ↦ ℝ) a).comp snd2Z).hasFDerivAt.fun_smul
        ((hasF (hIneqP a)).comp z₀ fstZ.hasFDerivAt)
  have hd2 : HasFDerivAt (fun z : Z ↦ fun i : ιEq ↦ P₀.eqCon i z.1) DF2 z₀ :=
    hasFDerivAt_pi.2 fun i ↦
      ((hEqP i).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
  have hd3 : HasFDerivAt (fun z : Z ↦ fun a : ιA ↦ P₀.ineqCon (idx a) z.1) DF3 z₀ :=
    hasFDerivAt_pi.2 fun a ↦
      ((hIneqP a).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
  have hcomb := ((hdf.fun_sub hdeq).fun_sub hdineq).prodMk (hd2.prodMk hd3)
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  exact Q.activeKKTMap_apply idx z.1 z.2.1 z.2.2 p₀

/-- Explicit formula for the partial Fréchet derivative `D₁(activeKKTMap idx)` at `(z₀, p₀)`. -/
theorem activeKKTMap_fst_fderiv_apply [Fintype ιIneq]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq)
    (hidx_inj : Function.Injective idx)
    {w₀ : E} {μ₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ} {lamA₀ : ιA → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hidx_range : Set.range idx = (Q.atParam p₀).activeSet w₀)
    (hkkt : (Q.atParam p₀).IsKKTPoint w₀ μ₀ lam₀) (hlamA : ∀ a, lamA₀ a = lam₀ (idx a))
    (dw : E) (dmu : ιEq → ℝ) (dlamA : ιA → ℝ) :
    fderiv ℝ (fun z ↦ Q.activeKKTMap idx (z, p₀)) (w₀, μ₀, lamA₀) (dw, dmu, dlamA) =
      ((Q.atParam p₀).lagrangianSecondDeriv w₀ μ₀ lam₀ dw -
          (∑ i : ιEq, dmu i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) -
          (∑ a : ιA, dlamA a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀),
        fun i : ιEq ↦ fderiv ℝ ((Q.atParam p₀).eqCon i) w₀ dw,
        fun a : ιA ↦ fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀ dw) := by
  have hfd := Q.activeKKTMap_hasFDerivAt_fst idx hf hEq (fun a ↦ hIneq (idx a))
    (μ₀ := μ₀) (lamA₀ := lamA₀)
  rw [hfd.fderiv]
  refine Prod.ext ?_ (Prod.ext (by ext i; rfl) (by ext a; rfl))
  have hsub := (Q.atParam p₀).lagrangianSecondDeriv_eq_sub μ₀ lam₀
    (contDiffAt_partial_fst hf) (fun i ↦ contDiffAt_partial_fst (hEq i))
    (fun j ↦ contDiffAt_partial_fst (hIneq j))
  have hsum_lam : (∑ a : ιA, lamA₀ a • fderiv ℝ (fderiv ℝ ((Q.atParam p₀).ineqCon (idx a))) w₀) =
      ∑ j : ιIneq, lam₀ j • fderiv ℝ (fderiv ℝ ((Q.atParam p₀).ineqCon j)) w₀ := by
    have h1 : (∑ a : ιA, lamA₀ a • fderiv ℝ (fderiv ℝ ((Q.atParam p₀).ineqCon (idx a))) w₀) =
        ∑ a : ιA, lam₀ (idx a) • fderiv ℝ (fderiv ℝ ((Q.atParam p₀).ineqCon (idx a))) w₀ :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hlamA a]
    rw [h1]
    exact sum_image_eq_sum_all idx hidx_inj lam₀
      (fun j ↦ fderiv ℝ (fderiv ℝ ((Q.atParam p₀).ineqCon j)) w₀) fun j hj ↦
        hkkt.lam_eq_zero_of_not_mem_activeSet (by rwa [← hidx_range])
  rw [hsub, ← hsum_lam]
  ext v
  simp only [ContinuousLinearMap.prod_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Finset.sum_add_distrib]
  ring

/-- **Bijectivity and invertibility of the active KKT Jacobian**: under joint $C^2$ regularity,
LICQ, KKT, and SSOSC at `(w₀, μ₀, lam₀, p₀)` with `[FiniteDimensional ℝ E]`, the partial
derivative `D₁(activeKKTMap idx) (z₀, p₀)` is injective and `IsInvertible`. -/
theorem activeKKTMap_fst_fderiv_isInvertible [FiniteDimensional ℝ E] [Fintype ιIneq]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq)
    (hidx_inj : Function.Injective idx)
    {w₀ : E} {μ₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ} {lamA₀ : ιA → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hidx_range : Set.range idx = (Q.atParam p₀).activeSet w₀)
    (hlicq : (Q.atParam p₀).HasLICQ w₀) (hkkt : (Q.atParam p₀).IsKKTPoint w₀ μ₀ lam₀)
    (hssosc : (Q.atParam p₀).HasSSOSC w₀ μ₀ lam₀) (hlamA : ∀ a, lamA₀ a = lam₀ (idx a)) :
    (fderiv ℝ (fun z ↦ Q.activeKKTMap idx (z, p₀)) (w₀, μ₀, lamA₀)).IsInvertible := by
  let P₀ := Q.atParam p₀
  let DF := fderiv ℝ (fun z ↦ Q.activeKKTMap idx (z, p₀)) (w₀, μ₀, lamA₀)
  have hinj : Function.Injective DF := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun ⟨dw, dmu, dlamA⟩ hker ↦ ?_)
    have hval := Q.activeKKTMap_fst_fderiv_apply idx hidx_inj hf hEq hIneq hidx_range hkkt hlamA
      dw dmu dlamA
    change DF (dw, dmu, dlamA) = 0 at hker
    rw [hker] at hval
    have hpeq : ∀ i, fderiv ℝ (P₀.eqCon i) w₀ dw = 0 :=
      fun i ↦ (congr_fun (congr_arg (fun w ↦ w.2.1) hval) i).symm
    have hpineq : ∀ j ∈ P₀.activeSet w₀, fderiv ℝ (P₀.ineqCon j) w₀ dw = 0 := by
      intro j hj
      rw [← hidx_range] at hj
      obtain ⟨a, rfl⟩ := hj
      exact (congr_fun (congr_arg (fun w ↦ w.2.2) hval) a).symm
    have hstat : P₀.lagrangianSecondDeriv w₀ μ₀ lam₀ dw -
        (∑ i : ιEq, dmu i • fderiv ℝ (P₀.eqCon i) w₀) -
        (∑ a : ιA, dlamA a • fderiv ℝ (P₀.ineqCon (idx a)) w₀) = 0 :=
      (congr_arg Prod.fst hval).symm
    have hdw0 : dw = 0 := by
      by_contra hne
      have hev := congr_arg (fun L : StrongDual ℝ E ↦ L dw) hstat
      simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        zero_apply] at hev
      have hs1 : ∑ i : ιEq, dmu i * fderiv ℝ (P₀.eqCon i) w₀ dw = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hpeq i, mul_zero]
      have hs2 : ∑ a : ιA, dlamA a * fderiv ℝ (P₀.ineqCon (idx a)) w₀ dw = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          rw [hpineq (idx a) (hidx_range ▸ ⟨a, rfl⟩), mul_zero]
      linarith [hssosc.pos ((P₀.mem_activeKernel_iff).2 ⟨hpeq, hpineq⟩) hne]
    rw [hdw0, map_zero, zero_sub] at hstat
    have hsum0 : (∑ i : ιEq, dmu i • fderiv ℝ (P₀.eqCon i) w₀) +
        (∑ a : ιA, dlamA a • fderiv ℝ (P₀.ineqCon (idx a)) w₀) = 0 := by
      rw [← neg_eq_zero]; abel_nf at hstat ⊢; exact hstat
    obtain ⟨hdmu, hdlamA⟩ :=
      Q.eq_zero_of_hasLICQ_sum_idx_eq_zero idx hidx_inj hidx_range hlicq dmu dlamA hsum0
    exact Prod.ext hdw0 (Prod.ext hdmu hdlamA)
  have hfin_dual : Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
    have h1 : Module.finrank ℝ (Module.Dual ℝ E) = Module.finrank ℝ (StrongDual ℝ E) :=
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq
    rw [← h1, Subspace.dual_finrank_eq]
  have hfin : Module.finrank ℝ (E × (ιEq → ℝ) × (ιA → ℝ)) =
      Module.finrank ℝ (StrongDual ℝ E × (ιEq → ℝ) × (ιA → ℝ)) := by
    simp only [Module.finrank_prod, hfin_dual]
  have hbij : Function.Bijective DF.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
  exact ⟨(LinearEquiv.ofBijective DF.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- **Implicit sensitivity identity for `activeKKTMap`**: if `zStar : P → E × (ιEq → ℝ) × (ιA → ℝ)`
is differentiable at `p₀` with `zStar p₀ = z₀` and solves `Q.activeKKTMap idx (zStar p, p) = 0`
on a neighborhood of `p₀`, then `D₁G(z₀, p₀) ∘L Dz*(p₀) + D₂G(z₀, p₀) = 0`. -/
theorem activeKKTMap_sensitivity_eq_zero (Q : ParametricNonlinearProgram E P ιEq ιIneq)
    (idx : ιA → ιIneq) {w₀ : E} {μ₀ : ιEq → ℝ} {lamA₀ : ιA → ℝ} {p₀ : P}
    {zStar : P → E × (ιEq → ℝ) × (ιA → ℝ)} (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ a, ContDiffAt ℝ 2 (Q.ineqCon (idx a)) (w₀, p₀))
    (hz0 : zStar p₀ = (w₀, μ₀, lamA₀)) (hz_diff : DifferentiableAt ℝ zStar p₀)
    (hsol : ∀ᶠ p in 𝓝 p₀, Q.activeKKTMap idx (zStar p, p) = 0) :
    (fderiv ℝ (fun z ↦ Q.activeKKTMap idx (z, p₀)) (w₀, μ₀, lamA₀)).comp (fderiv ℝ zStar p₀) +
      fderiv ℝ (fun p ↦ Q.activeKKTMap idx ((w₀, μ₀, lamA₀), p)) p₀ = 0 := by
  let Z := E × (ιEq → ℝ) × (ιA → ℝ)
  let W := StrongDual ℝ E × (ιEq → ℝ) × (ιA → ℝ)
  let z₀ : Z := (w₀, μ₀, lamA₀)
  let G := Q.activeKKTMap idx
  have hG_diff : DifferentiableAt ℝ G (z₀, p₀) :=
    (Q.activeKKTMap_contDiffAt idx hf hEq hIneq).differentiableAt one_ne_zero
  have hG_at : HasFDerivAt G (fderiv ℝ G (z₀, p₀)) ((fun p ↦ (zStar p, p)) p₀) := by
    dsimp only; rw [hz0]; exact hG_diff.hasFDerivAt
  have hcomp_deriv : HasFDerivAt (fun p ↦ G (zStar p, p))
      ((fderiv ℝ G (z₀, p₀)).comp ((fderiv ℝ zStar p₀).prod (.id ℝ P))) p₀ :=
    HasFDerivAt.comp (g := G) (f := fun p ↦ (zStar p, p)) p₀ hG_at
      (hz_diff.hasFDerivAt.prodMk (hasFDerivAt_id p₀))
  have hzero : fderiv ℝ (fun p ↦ G (zStar p, p)) p₀ = 0 :=
    (EventuallyEq.fderiv_eq hsol).trans (fderiv_const_apply (0 : W))
  have hD1 : fderiv ℝ (fun z ↦ G (z, p₀)) z₀ = (fderiv ℝ G (z₀, p₀)).comp (.inl ℝ Z P) :=
    (HasFDerivAt.comp (g := G) (f := fun z ↦ (z, p₀)) z₀ hG_diff.hasFDerivAt
      ((hasFDerivAt_id z₀).prodMk (hasFDerivAt_const p₀ z₀))).fderiv
  have hD2 : fderiv ℝ (fun p ↦ G (z₀, p)) p₀ = (fderiv ℝ G (z₀, p₀)).comp (.inr ℝ Z P) :=
    (HasFDerivAt.comp (g := G) (f := fun p ↦ (z₀, p)) p₀ hG_diff.hasFDerivAt
      ((hasFDerivAt_const z₀ p₀).prodMk (hasFDerivAt_id p₀))).fderiv
  rw [hD1, hD2]
  ext1 dp
  have hev := congr_arg (fun L : P →L[ℝ] W ↦ L dp) (hcomp_deriv.fderiv.symm.trans hzero)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, add_apply] at hev ⊢
  have hsplit : (fderiv ℝ zStar p₀ dp, dp) =
      ContinuousLinearMap.inl ℝ Z P (fderiv ℝ zStar p₀ dp) + ContinuousLinearMap.inr ℝ Z P dp := by
    ext <;> simp
  rw [hsplit, map_add] at hev
  exact hev

end ActiveKKTReg

end ActiveKKTMap

/-! ### 2. Local Primal-Dual Uniqueness of KKT Points -/

section LocalUniqueness

private lemma tendsto_parametric_active_deriv_sums {E P ιEq ιIneq ιA : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype ιEq] [Fintype ιA] (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {p₀ : P}
    (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀)) (idx : ιA → ιIneq)
    {wSeq : ℕ → E} {pSeq : ℕ → P} (hwp : Tendsto (fun k ↦ (wSeq k, pSeq k)) atTop (𝓝 (w₀, p₀)))
    {m : ℕ → (ιEq → ℝ) × (ιA → ℝ)} {mlim : (ιEq → ℝ) × (ιA → ℝ)} (hm : Tendsto m atTop (𝓝 mlim)) :
    Tendsto (fun k ↦
      (∑ i : ιEq, (m k).1 i • fderiv ℝ ((Q.atParam (pSeq k)).eqCon i) (wSeq k)) +
      (∑ a : ιA, (m k).2 a • fderiv ℝ ((Q.atParam (pSeq k)).ineqCon (idx a)) (wSeq k))) atTop
      (𝓝 ((∑ i : ιEq, mlim.1 i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) +
        (∑ a : ιA, mlim.2 a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀))) := by
  have h1 : Tendsto (fun k ↦ ∑ i : ιEq, (m k).1 i •
      fderiv ℝ ((Q.atParam (pSeq k)).eqCon i) (wSeq k)) atTop
      (𝓝 (∑ i : ιEq, mlim.1 i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀)) :=
    tendsto_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp continuous_fst).tendsto mlim |>.comp hm).smul
        ((continuousAt_fderiv_atParam_of_contDiffAt ((hEq i).of_le one_le_two)).tendsto.comp hwp)
  have h2 : Tendsto (fun k ↦ ∑ a : ιA, (m k).2 a •
      fderiv ℝ ((Q.atParam (pSeq k)).ineqCon (idx a)) (wSeq k)) atTop
      (𝓝 (∑ a : ιA, mlim.2 a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀)) :=
    tendsto_finsetSum _ fun a _ ↦
      (((continuous_apply a).comp continuous_snd).tendsto mlim |>.comp hm).smul
        ((continuousAt_fderiv_atParam_of_contDiffAt
          ((hIneq (idx a)).of_le one_le_two)).tendsto.comp hwp)
  exact h1.add h2

private lemma parametric_multipliers_bounded_of_hasLICQ {E P ιEq ιIneq ιA : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιA]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq)
    (hidx_inj : Function.Injective idx) {w₀ : E} {p₀ : P}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hidx_range : Set.range idx = (Q.atParam p₀).activeSet w₀)
    (hlicq : (Q.atParam p₀).HasLICQ w₀)
    {wSeq : ℕ → E} {pSeq : ℕ → P} {μ' : ℕ → ιEq → ℝ} {lam' : ℕ → ιIneq → ℝ}
    (hw : Tendsto wSeq atTop (𝓝 w₀)) (hp : Tendsto pSeq atTop (𝓝 p₀))
    (hkkt_n : ∀ n, (Q.atParam (pSeq n)).IsKKTPoint (wSeq n) (μ' n) (lam' n))
    {N₀ : ℕ} (hsub : ∀ n ≥ N₀, ∀ j, j ∉ (Q.atParam p₀).activeSet w₀ → lam' n j = 0) :
    ∃ R : ℝ, ∀ n, ‖((μ' n, fun a : ιA ↦ lam' n (idx a)) : (ιEq → ℝ) × (ιA → ℝ))‖ ≤ R := by
  let m : ℕ → (ιEq → ℝ) × (ιA → ℝ) := fun n ↦ (μ' n, fun a : ιA ↦ lam' n (idx a))
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ n, max N₀ k ≤ n ∧ (k + 1 : ℝ) < ‖m n‖ := fun k ↦ by
    obtain ⟨n, hn⟩ := hnot (max (k + 1 : ℝ) (∑ j ∈ Finset.range (max N₀ k), ‖m j‖))
    refine ⟨n, ?_, (le_max_left _ _).trans_lt hn⟩
    by_contra hlt
    exact not_le_of_gt hn ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (m j))
      (Finset.mem_range.2 (Nat.lt_of_not_ge hlt))).trans (le_max_right _ _))
  choose nSeq hge hnorm using hseq
  have hnp : ∀ k, 0 < ‖m (nSeq k)‖ := fun k ↦ lt_trans (Nat.cast_add_one_pos k) (hnorm k)
  let v : ℕ → (ιEq → ℝ) × (ιA → ℝ) := fun k ↦ ‖m (nSeq k)‖⁻¹ • m (nSeq k)
  obtain ⟨vlim, hvlim_mem, ψ, hψ_mono, hv_tend⟩ :=
    (isCompact_sphere (0 : (ιEq → ℝ) × (ιA → ℝ)) 1).tendsto_subseq (x := v) fun k ↦ by
      simp [v, norm_smul, inv_mul_cancel₀ (hnp k).ne']
  have hwp_tend : Tendsto (fun k ↦ (wSeq (nSeq (ψ k)), pSeq (nSeq (ψ k)))) atTop (𝓝 (w₀, p₀)) :=
    (hw.prodMk_nhds hp).comp <|
      (tendsto_atTop_mono (fun k ↦ (le_max_right N₀ k).trans (hge k)) tendsto_id).comp
        hψ_mono.tendsto_atTop
  have hs_tend : Tendsto (fun k ↦ ‖m (nSeq (ψ k))‖⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (inv_pos.2 (hnp (ψ k))).le) (fun k ↦ by
      rw [← one_div]
      exact one_div_le_one_div_of_le (Nat.cast_add_one_pos _) (hnorm (ψ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
  have hf_tend := (continuousAt_fderiv_atParam_of_contDiffAt (w₀ := w₀) (p₀ := p₀)
    (hf.of_le one_le_two)).tendsto.comp hwp_tend
  have hsum_tend := tendsto_parametric_active_deriv_sums Q hEq hIneq idx hwp_tend hv_tend
  have hlim0 : (0 : ℝ) • fderiv ℝ ((Q.atParam p₀).obj) w₀ -
      ((∑ i : ιEq, vlim.1 i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) +
        (∑ a : ιA, vlim.2 a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀)) = 0 := by
    refine tendsto_nhds_unique ((hs_tend.smul hf_tend).sub hsum_tend)
      (tendsto_const_nhds.congr fun k ↦ ?_)
    have hs := (hkkt_n (nSeq (ψ k))).stationarity
    rw [← sum_image_eq_sum_all idx hidx_inj (lam' (nSeq (ψ k)))
      (fun j ↦ fderiv ℝ ((Q.atParam (pSeq (nSeq (ψ k)))).ineqCon j) (wSeq (nSeq (ψ k))))
      (fun j hj ↦ hsub _ ((le_max_left _ _).trans (hge (ψ k))) j (by rwa [← hidx_range])),
      sub_sub] at hs
    have hs' := congr_arg (fun L : StrongDual ℝ E ↦ ‖m (nSeq (ψ k))‖⁻¹ • L) hs
    simp only [smul_zero, smul_sub, smul_add, Finset.smul_sum, smul_smul] at hs'
    exact hs'.symm
  rw [zero_smul, zero_sub, neg_eq_zero] at hlim0
  obtain ⟨h1, h2⟩ :=
    Q.eq_zero_of_hasLICQ_sum_idx_eq_zero idx hidx_inj hidx_range hlicq vlim.1 vlim.2 hlim0
  rw [Metric.mem_sphere, show vlim = 0 from Prod.ext h1 h2, dist_self] at hvlim_mem
  norm_num at hvlim_mem

/-- **Local primal-dual KKT uniqueness near `(w₀, p₀)`**: if `Q` is jointly $C^2$ at `(w₀, p₀)`,
`(w₀, μ₀, lam₀)` is a KKT point of `Q.atParam p₀` satisfying LICQ and strict complementarity,
`idx : ιA → ιIneq` bijects onto `(Q.atParam p₀).activeSet w₀` with `lamA₀ a = lam₀ (idx a)`, and
`zStar = (wStar, muStar, lamAStar)` locally characterizes zeros of `Q.activeKKTMap idx` near
`((w₀, μ₀, lamA₀), p₀)` with `lamStar` extending `lamAStar` by zero outside the reference active
set, then there exist neighborhoods `U ∈ 𝓝 p₀` and `V ∈ 𝓝 w₀` such that every KKT triple
`(w, μ, lam)` of `Q.atParam p` with `p ∈ U` and `w ∈ V` equals `(wStar p, muStar p, lamStar p)`. -/
theorem exists_nhds_unique_isKKTPoint {E P ιEq ιIneq ιA : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιA]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) (idx : ιA → ιIneq)
    (hidx_inj : Function.Injective idx)
    {w₀ : E} {p₀ : P} {μ₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ} {lamA₀ : ιA → ℝ}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hidx_range : Set.range idx = (Q.atParam p₀).activeSet w₀)
    (hlicq : (Q.atParam p₀).HasLICQ w₀) (hkkt : (Q.atParam p₀).IsKKTPoint w₀ μ₀ lam₀)
    (hstrict : (Q.atParam p₀).HasStrictComplementarity w₀ lam₀)
    (hlamA : ∀ a, lamA₀ a = lam₀ (idx a))
    {zStar : P → E × (ιEq → ℝ) × (ιA → ℝ)}
    {wStar : P → E} {muStar : P → ιEq → ℝ} {lamStar : P → ιIneq → ℝ}
    (hwStar : ∀ p, wStar p = (zStar p).1) (hmuStar : ∀ p, muStar p = (zStar p).2.1)
    (hlamStar_act : ∀ p a, lamStar p (idx a) = (zStar p).2.2 a)
    (hlamStar_off : ∀ p j, j ∉ (Q.atParam p₀).activeSet w₀ → lamStar p j = 0)
    (heqv : ∀ᶠ pz : P × (E × (ιEq → ℝ) × (ιA → ℝ)) in 𝓝 (p₀, (w₀, μ₀, lamA₀)),
      Q.activeKKTMap idx (pz.2, pz.1) = 0 ↔ zStar pz.1 = pz.2) :
    ∃ U ∈ 𝓝 p₀, ∃ V ∈ 𝓝 w₀, ∀ p ∈ U, ∀ w ∈ V, ∀ μ lam,
      (Q.atParam p).IsKKTPoint w μ lam → w = wStar p ∧ μ = muStar p ∧ lam = lamStar p := by
  let z₀ : E × (ιEq → ℝ) × (ιA → ℝ) := (w₀, μ₀, lamA₀)
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ p : P, dist p p₀ < 1 / (n + 1 : ℝ) ∧
      ∃ w : E, dist w w₀ < 1 / (n + 1 : ℝ) ∧ ∃ (μ' : ιEq → ℝ) (lam' : ιIneq → ℝ),
        (Q.atParam p).IsKKTPoint w μ' lam' ∧
        ¬ (w = wStar p ∧ μ' = muStar p ∧ lam' = lamStar p) := fun n ↦ by
    have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.2 (Nat.cast_add_one_pos n)
    obtain ⟨p, hp_mem, w, hw_mem, μ', lam', hk, hne⟩ :=
      hnot (Metric.ball p₀ (1 / (n + 1 : ℝ))) (Metric.ball_mem_nhds p₀ hp)
        (Metric.ball w₀ (1 / (n + 1 : ℝ))) (Metric.ball_mem_nhds w₀ hp)
    exact ⟨p, Metric.mem_ball.1 hp_mem, w, Metric.mem_ball.1 hw_mem, μ', lam', hk,
      fun ⟨h1, h2, h3⟩ ↦ hne h1 h2 h3⟩
  choose pSeq hp_dist wSeq hw_dist μ' lam' hkkt_n hne_n using hseq
  have hp_tend : Tendsto pSeq atTop (𝓝 p₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hp_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_tend : Tendsto wSeq atTop (𝓝 w₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hw_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hwp_tend : Tendsto (fun n ↦ (wSeq n, pSeq n)) atTop (𝓝 (w₀, p₀)) :=
    hw_tend.prodMk_nhds hp_tend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hwp_tend.eventually (Q.eventually_activeSet_subset fun j ↦ (hIneq j).continuousAt))
  have hsub : ∀ n ≥ N₀, ∀ j, j ∉ (Q.atParam p₀).activeSet w₀ → lam' n j = 0 :=
    fun n hn j hj ↦ (hkkt_n n).lam_eq_zero_of_not_mem_activeSet fun hm ↦ hj (hN₀ n hn hm)
  obtain ⟨R, hR⟩ := Q.parametric_multipliers_bounded_of_hasLICQ idx hidx_inj hf hEq hIneq
    hidx_range hlicq hw_tend hp_tend hkkt_n hsub
  let m : ℕ → (ιEq → ℝ) × (ιA → ℝ) := fun n ↦ (μ' n, fun a : ιA ↦ lam' n (idx a))
  obtain ⟨mlim, _, φ, hφ_mono, hm_tend⟩ :=
    (isCompact_closedBall (0 : (ιEq → ℝ) × (ιA → ℝ)) R).tendsto_subseq
      (fun n ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR n)
  have hwpφ_tend : Tendsto (fun k ↦ (wSeq (φ k), pSeq (φ k))) atTop (𝓝 (w₀, p₀)) :=
    hwp_tend.comp hφ_mono.tendsto_atTop
  have hstat_ev : ∀ᶠ k in atTop,
      fderiv ℝ ((Q.atParam (pSeq (φ k))).obj) (wSeq (φ k)) -
        ((∑ i : ιEq, μ' (φ k) i • fderiv ℝ ((Q.atParam (pSeq (φ k))).eqCon i) (wSeq (φ k))) +
          (∑ a : ιA, lam' (φ k) (idx a) •
            fderiv ℝ ((Q.atParam (pSeq (φ k))).ineqCon (idx a)) (wSeq (φ k)))) = 0 := by
    filter_upwards [eventually_ge_atTop N₀] with k hk
    have hs := (hkkt_n (φ k)).stationarity
    rw [← sum_image_eq_sum_all idx hidx_inj (lam' (φ k))
      (fun j ↦ fderiv ℝ ((Q.atParam (pSeq (φ k))).ineqCon j) (wSeq (φ k)))
      (fun j hj ↦ hsub (φ k) (hk.trans (hφ_mono.id_le k)) j (by rwa [← hidx_range])),
      sub_sub] at hs
    exact hs
  have hf_tend := (continuousAt_fderiv_atParam_of_contDiffAt (w₀ := w₀) (p₀ := p₀)
    (hf.of_le one_le_two)).tendsto.comp hwpφ_tend
  have hsum_tend := tendsto_parametric_active_deriv_sums Q hEq hIneq idx hwpφ_tend hm_tend
  have hlim0 : fderiv ℝ ((Q.atParam p₀).obj) w₀ -
      ((∑ i : ιEq, mlim.1 i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) +
        (∑ a : ιA, mlim.2 a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀)) = 0 :=
    tendsto_nhds_unique (hf_tend.sub hsum_tend)
      (tendsto_const_nhds.congr' (hstat_ev.mono fun _ h ↦ h.symm))
  have hmlim_eq : mlim = (μ₀, lamA₀) := by
    have hsum_lamA : ∑ a : ιA, lamA₀ a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀ =
        ∑ j : ιIneq, lam₀ j • fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ := by
      have h1 : ∑ a : ιA, lamA₀ a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀ =
          ∑ a : ιA, lam₀ (idx a) • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hlamA a]
      rw [h1]
      exact sum_image_eq_sum_all idx hidx_inj lam₀
        (fun j ↦ fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀)
        fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet (by rwa [← hidx_range])
    have hsum_d : (∑ i : ιEq, (mlim.1 - μ₀) i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) +
        (∑ a : ιA, (mlim.2 - lamA₀) a • fderiv ℝ ((Q.atParam p₀).ineqCon (idx a)) w₀) = 0 := by
      have hst := hkkt.stationarity; rw [← hsum_lamA, sub_sub] at hst
      have hd := congr_arg₂ (· - ·) hst hlim0; simp only [sub_self] at hd
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      abel_nf at hd ⊢; exact hd
    obtain ⟨hμ, hl⟩ := Q.eq_zero_of_hasLICQ_sum_idx_eq_zero idx hidx_inj hidx_range hlicq
      (mlim.1 - μ₀) (mlim.2 - lamA₀) hsum_d
    exact Prod.ext (sub_eq_zero.1 hμ) (sub_eq_zero.1 hl)
  have hpz_tend : Tendsto (fun k ↦ (pSeq (φ k), (wSeq (φ k), m (φ k)))) atTop (𝓝 (p₀, z₀)) :=
    (hp_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds
      ((hw_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds (hmlim_eq ▸ hm_tend))
  have hpos_ev : ∀ᶠ k in atTop, ∀ a : ιA, 0 < lam' (φ k) (idx a) :=
    Filter.eventually_all.2 fun a ↦ by
      have ha_pos : 0 < lamA₀ a := by rw [hlamA a]; exact hstrict.pos (hidx_range ▸ ⟨a, rfl⟩)
      exact (((continuous_apply a).comp continuous_snd).tendsto (μ₀, lamA₀) |>.comp
        (hmlim_eq ▸ hm_tend)).eventually (Ioi_mem_nhds ha_pos)
  obtain ⟨k, hge, heqv_k, hpos_k, hstat_k⟩ :=
    ((eventually_ge_atTop N₀).and ((hpz_tend.eventually heqv).and (hpos_ev.and hstat_ev))).exists
  have hzero_k : Q.activeKKTMap idx ((wSeq (φ k), m (φ k)), pSeq (φ k)) = 0 := by
    have hf_k := ((Q.atParam (pSeq (φ k))).isFeasible_iff (wSeq (φ k))).1
      (((Q.atParam (pSeq (φ k))).isKKTPoint_iff _ _ _).1 (hkkt_n (φ k))).1
    rw [activeKKTMap_apply]
    exact Prod.ext (by dsimp only [m]; rw [sub_sub]; exact hstat_k)
      (Prod.ext (funext fun i ↦ hf_k.1 i) (funext fun a ↦
        (mul_eq_zero.1 ((hkkt_n (φ k)).compl_slackness (idx a))).resolve_left (hpos_k a).ne'))
  have hzk : zStar (pSeq (φ k)) = (wSeq (φ k), m (φ k)) := heqv_k.1 hzero_k
  refine hne_n (φ k) ⟨?_, ?_, funext fun j ↦ ?_⟩
  · rw [hwStar, hzk]
  · rw [hmuStar, hzk]
  · by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀
    · obtain ⟨a, rfl⟩ : j ∈ Set.range idx := hidx_range.symm ▸ hj
      rw [hlamStar_act, hzk]
    · rw [hlamStar_off _ _ hj, hsub (φ k) (hge.trans (hφ_mono.id_le k)) j hj]

end LocalUniqueness

end ParametricNonlinearProgram

end Optimization
