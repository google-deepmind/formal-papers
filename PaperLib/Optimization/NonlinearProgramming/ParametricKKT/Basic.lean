module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Parametric Nonlinear Programs and Joint Openness of Regularity Conditions

Foundational parametric nonlinear programming carriers and local regularity persistence over
decision spaces `E` and parameter spaces `P`:

1. **Parametric nonlinear programs (`ParametricNonlinearProgram`)**: problem carrier, parameter
   slices `atParam`, `g_j(w, p) ≤ 0` sign-flip bridge `ofLeCon`, `_def` and `@[simp, grind =]` APIs,
   and joint local non-expansion of active inequality sets (`eventually_activeSet_subset`).
2. **Joint partial-derivative calculus**: continuity and $C^n$ regularity of partial Fréchet
   derivatives in `w` (`contDiffAt_fderiv_atParam`,
   `continuousAt_fderiv_atParam_of_contDiffAt`).
3. **Joint openness of LICQ and SSOSC**: joint persistence of `HasLICQ` in `(w, p)` from
   continuity of constraints and partial derivatives (and $C^1$ specialization), uniform quadratic
   lower bounds on the reference active kernel under `HasSSOSC`, and joint persistence of
   `HasSSOSC` in `(w, μ, lam, p)` when active inequalities persist.

## Main declarations

- `Optimization.ParametricNonlinearProgram`, `ParametricNonlinearProgram.atParam`,
  `ParametricNonlinearProgram.atParam_def`, `ParametricNonlinearProgram.atParam_obj`,
  `ParametricNonlinearProgram.atParam_eqCon`,
  `ParametricNonlinearProgram.atParam_ineqCon`,
  `ParametricNonlinearProgram.ofLeCon`, `ParametricNonlinearProgram.ofLeCon_def`,
  `ParametricNonlinearProgram.ofLeCon_obj`,
  `ParametricNonlinearProgram.ofLeCon_eqCon`,
  `ParametricNonlinearProgram.ofLeCon_ineqCon`,
  `ParametricNonlinearProgram.isFeasible_atParam_ofLeCon_iff`,
  `ParametricNonlinearProgram.mem_activeSet_atParam_ofLeCon_iff`,
  `ParametricNonlinearProgram.eventually_activeSet_subset`.
- `Optimization.contDiffAt_fderiv_atParam`,
  `Optimization.continuousAt_fderiv_atParam_of_contDiffAt`.
- `ParametricNonlinearProgram.eventually_hasLICQ_joint_of_continuousAt_fderiv`,
  `ParametricNonlinearProgram.eventually_hasLICQ_joint_of_contDiffAt`,
  `ParametricNonlinearProgram.exists_pos_quad_lower_bound_activeKernel_of_hasSSOSC`,
  `ParametricNonlinearProgram.eventually_hasSSOSC_joint_of_activeSet_superset`,
  `ParametricNonlinearProgram.eventually_hasSSOSC_joint_of_compl_slackness`.

## References

* Zawadi Mdoe, Dinesh Krishnamoorthy, Johannes Jäschke, *Stability Properties of the Adaptive
  Horizon Multi-Stage MPC*, arXiv:2305.19448 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff

namespace Optimization

/-! ### 1. Parametric Nonlinear Programs and Joint Active-Set Persistence -/

/-- A parametric nonlinear programming problem over decision space `E` and parameter space `P`,
with equality constraints `eqCon i (w, p) = 0` (`i : ιEq`) and inequality constraints
`0 ≤ ineqCon j (w, p)` (`j : ιIneq`). -/
@[ext]
structure ParametricNonlinearProgram (E P ιEq ιIneq : Type*) where
  /-- Objective function `(w, p) ↦ obj (w, p)` to be minimized in `w`. -/
  obj : E × P → ℝ
  /-- Equality constraint functions `eqCon i (w, p) = 0`. -/
  eqCon : ιEq → E × P → ℝ
  /-- Inequality constraint functions `0 ≤ ineqCon j (w, p)`. -/
  ineqCon : ιIneq → E × P → ℝ

namespace ParametricNonlinearProgram

section Basic
variable {E P ιEq ιIneq : Type*}

/-- The nonparametric `NonlinearProgram` obtained by fixing the parameter `p : P`. -/
@[expose]
def atParam (Q : ParametricNonlinearProgram E P ιEq ιIneq) (p : P) :
    NonlinearProgram E ιEq ιIneq where
  obj w := Q.obj (w, p)
  eqCon i w := Q.eqCon i (w, p)
  ineqCon j w := Q.ineqCon j (w, p)

/-- Definitional unfolding of `ParametricNonlinearProgram.atParam`. -/
theorem atParam_def (Q : ParametricNonlinearProgram E P ιEq ιIneq) (p : P) :
    Q.atParam p = ⟨fun w ↦ Q.obj (w, p), fun i w ↦ Q.eqCon i (w, p),
      fun j w ↦ Q.ineqCon j (w, p)⟩ := rfl

@[simp, grind =]
theorem atParam_obj (Q : ParametricNonlinearProgram E P ιEq ιIneq) (p : P) (w : E) :
    (Q.atParam p).obj w = Q.obj (w, p) := rfl

@[simp, grind =]
theorem atParam_eqCon (Q : ParametricNonlinearProgram E P ιEq ιIneq) (p : P) (i : ιEq) (w : E) :
    (Q.atParam p).eqCon i w = Q.eqCon i (w, p) := rfl

@[simp, grind =]
theorem atParam_ineqCon (Q : ParametricNonlinearProgram E P ιEq ιIneq) (p : P) (j : ιIneq)
    (w : E) : (Q.atParam p).ineqCon j w = Q.ineqCon j (w, p) := rfl

/-- Construct a `ParametricNonlinearProgram` from the `leCon j (w, p) ≤ 0` convention by setting
`ineqCon j wp := -leCon j wp`. -/
@[expose]
def ofLeCon (obj : E × P → ℝ) (eqCon : ιEq → E × P → ℝ) (leCon : ιIneq → E × P → ℝ) :
    ParametricNonlinearProgram E P ιEq ιIneq where
  obj := obj
  eqCon := eqCon
  ineqCon j wp := -leCon j wp

/-- Definitional unfolding of `ParametricNonlinearProgram.ofLeCon`. -/
theorem ofLeCon_def (obj : E × P → ℝ) (eqCon : ιEq → E × P → ℝ)
    (leCon : ιIneq → E × P → ℝ) :
    ofLeCon obj eqCon leCon = ⟨obj, eqCon, fun j wp ↦ -leCon j wp⟩ := rfl

@[simp, grind =]
theorem ofLeCon_obj (obj : E × P → ℝ) (eqCon : ιEq → E × P → ℝ) (leCon : ιIneq → E × P → ℝ) :
    (ofLeCon obj eqCon leCon).obj = obj := rfl

@[simp, grind =]
theorem ofLeCon_eqCon (obj : E × P → ℝ) (eqCon : ιEq → E × P → ℝ) (leCon : ιIneq → E × P → ℝ) :
    (ofLeCon obj eqCon leCon).eqCon = eqCon := rfl

@[simp, grind =]
theorem ofLeCon_ineqCon (obj : E × P → ℝ) (eqCon : ιEq → E × P → ℝ)
    (leCon : ιIneq → E × P → ℝ) (j : ιIneq) (wp : E × P) :
    (ofLeCon obj eqCon leCon).ineqCon j wp = -leCon j wp := rfl

/-- Feasibility of `w` in `(ofLeCon obj eqCon leCon).atParam p` is equivalent to
`eqCon i (w, p) = 0` for all `i` and `leCon j (w, p) ≤ 0` for all `j`. -/
theorem isFeasible_atParam_ofLeCon_iff (obj : E × P → ℝ) (eqCon : ιEq → E × P → ℝ)
    (leCon : ιIneq → E × P → ℝ) (p : P) (w : E) :
    ((ofLeCon obj eqCon leCon).atParam p).IsFeasible w ↔
      (∀ i, eqCon i (w, p) = 0) ∧ (∀ j, leCon j (w, p) ≤ 0) := by
  simp [NonlinearProgram.isFeasible_iff]

/-- Membership of `j` in the active set of `(ofLeCon obj eqCon leCon).atParam p` at `w` is
equivalent to `leCon j (w, p) = 0`. -/
theorem mem_activeSet_atParam_ofLeCon_iff (obj : E × P → ℝ) (eqCon : ιEq → E × P → ℝ)
    (leCon : ιIneq → E × P → ℝ) (p : P) (w : E) (j : ιIneq) :
    j ∈ ((ofLeCon obj eqCon leCon).atParam p).activeSet w ↔ leCon j (w, p) = 0 := by
  simp [NonlinearProgram.mem_activeSet_iff]

/-- For finitely many jointly continuous inequality constraints, the active set is jointly locally
non-expanding in `(w, p)`. -/
theorem eventually_activeSet_subset [TopologicalSpace E] [TopologicalSpace P] [Finite ιIneq]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {p₀ : P}
    (hcont : ∀ j, ContinuousAt (Q.ineqCon j) (w₀, p₀)) :
    ∀ᶠ wp : E × P in 𝓝 (w₀, p₀),
      (Q.atParam wp.2).activeSet wp.1 ⊆ (Q.atParam p₀).activeSet w₀ := by
  have hevt : ∀ᶠ wp : E × P in 𝓝 (w₀, p₀),
      ∀ j : ιIneq, Q.ineqCon j wp = 0 → Q.ineqCon j (w₀, p₀) = 0 :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : Q.ineqCon j (w₀, p₀) = 0
      · exact Eventually.of_forall fun _ _ ↦ hj
      · filter_upwards [(hcont j).eventually (isOpen_ne.mem_nhds hj)] with wp hwp hz
        exact absurd hz hwp
  filter_upwards [hevt] with wp hwp j hj
  rw [NonlinearProgram.mem_activeSet_iff, atParam_ineqCon] at hj ⊢
  exact hwp j hj

end Basic

end ParametricNonlinearProgram

/-! ### 2. Partial Derivative Calculus -/

section PartialCalculus

private lemma tendsto_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Lseq : ℕ → E →L[ℝ] F} {L₀ : E →L[ℝ] F}
    {xseq : ℕ → E} {x₀ : E} (hL : Tendsto Lseq atTop (𝓝 L₀)) (hx : Tendsto xseq atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ Lseq k (xseq k)) atTop (𝓝 (L₀ x₀)) :=
  isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hL.prodMk_nhds hx)

private noncomputable def precompInl (E P : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] : StrongDual ℝ (E × P) →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E (E × P) ℝ).flip (ContinuousLinearMap.inl ℝ E P)

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma hasFDerivAt_inl_const (w : E) (p : P) :
    HasFDerivAt (fun w' : E ↦ (w', p)) (ContinuousLinearMap.inl ℝ E P) w :=
  (hasFDerivAt_id w).prodMk (hasFDerivAt_const p w)

private lemma fderiv_partial_eq_precompInl {g : E × P → ℝ} {w : E} {p : P}
    (hg : DifferentiableAt ℝ g (w, p)) :
    fderiv ℝ (fun w' ↦ g (w', p)) w = precompInl E P (fderiv ℝ g (w, p)) :=
  (hg.hasFDerivAt.comp w (hasFDerivAt_inl_const w p)).fderiv

private lemma contDiffAt_partial_fst {n : WithTop ℕ∞} {g : E × P → ℝ} {w : E} {p : P}
    (hg : ContDiffAt ℝ n g (w, p)) : ContDiffAt ℝ n (fun w' ↦ g (w', p)) w :=
  hg.comp w (contDiffAt_id.prodMk contDiffAt_const)

/-- If `g : E × P → ℝ` is `ContDiffAt ℝ m` at `(w₀, p₀)` with `n + 1 ≤ m` (`m ≠ ∞`), then the
partial Fréchet derivative `(w, p) ↦ fderiv ℝ (fun w' ↦ g (w', p)) w` is `ContDiffAt ℝ n` at
`(w₀, p₀)`. -/
theorem contDiffAt_fderiv_atParam {m n : WithTop ℕ∞} {g : E × P → ℝ} {w₀ : E} {p₀ : P}
    (hg : ContDiffAt ℝ m g (w₀, p₀)) (hmn : n + 1 ≤ m) (hm : m ≠ ∞) :
    ContDiffAt ℝ n (fun wp : E × P ↦ fderiv ℝ (fun w' ↦ g (w', wp.2)) wp.1) (w₀, p₀) := by
  have hev : (fun wp : E × P ↦ fderiv ℝ (fun w' ↦ g (w', wp.2)) wp.1) =ᶠ[𝓝 (w₀, p₀)]
      fun wp : E × P ↦ precompInl E P (fderiv ℝ g wp) := by
    filter_upwards [hg.eventually hm] with wp hwp
    have hdiff : DifferentiableAt ℝ g wp := hwp.differentiableAt (by
      intro h0
      have hle : (1 : WithTop ℕ∞) ≤ m := le_trans le_add_self hmn
      rw [h0] at hle
      exact absurd hle (by decide))
    exact fderiv_partial_eq_precompInl (w := wp.1) (p := wp.2) hdiff
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (precompInl E P).contDiff.contDiffAt.comp (w₀, p₀) (hg.fderiv_right hmn)

/-- Joint continuity at `(w₀, p₀)` of the partial Fréchet derivative of a jointly $C^1$ map. -/
theorem continuousAt_fderiv_atParam_of_contDiffAt {g : E × P → ℝ} {w₀ : E} {p₀ : P}
    (hg : ContDiffAt ℝ 1 g (w₀, p₀)) :
    ContinuousAt (fun wp : E × P ↦ fderiv ℝ (fun w' ↦ g (w', wp.2)) wp.1) (w₀, p₀) :=
  (contDiffAt_fderiv_atParam hg (n := 0) le_rfl (by norm_num)).continuousAt

private lemma continuousAt_sndFDeriv_partial {g : E × P → ℝ} {w₀ : E} {p₀ : P}
    (hg : ContDiffAt ℝ 2 g (w₀, p₀)) :
    ContinuousAt (fun wp : E × P ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun w' ↦ g (w', wp.2)) y) wp.1) (w₀, p₀) := by
  have h1 : ContDiffAt ℝ 1 (fun wp : E × P ↦ fderiv ℝ (fun w' ↦ g (w', wp.2)) wp.1)
      (w₀, p₀) :=
    contDiffAt_fderiv_atParam hg (n := 1) (by norm_num) (by norm_num)
  have hcont : ContinuousAt (fun wp : E × P ↦
      (fderiv ℝ (fun wp' : E × P ↦ fderiv ℝ (fun w' ↦ g (w', wp'.2)) wp'.1) wp).comp
        (ContinuousLinearMap.inl ℝ E P)) (w₀, p₀) :=
    ((ContinuousLinearMap.compL ℝ E (E × P) (StrongDual ℝ E)).flip
      (ContinuousLinearMap.inl ℝ E P)).continuous.continuousAt.comp
        (h1.continuousAt_fderiv one_ne_zero)
  refine hcont.congr ?_
  filter_upwards [h1.eventually (by norm_num : (1 : WithTop ℕ∞) ≠ ∞)] with wp hwp
  have hdiff : DifferentiableAt ℝ
      (fun wp' : E × P ↦ fderiv ℝ (fun w' ↦ g (w', wp'.2)) wp'.1) wp :=
    hwp.differentiableAt one_ne_zero
  exact (hdiff.hasFDerivAt.comp wp.1 (hasFDerivAt_inl_const wp.1 wp.2)).fderiv.symm

private lemma continuousAt_lagrangianSecondDeriv {ιEq ιIneq : Type*} [Fintype ιEq]
    [Fintype ιIneq] (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {μ₀ : ιEq → ℝ}
    {lam₀ : ιIneq → ℝ} {p₀ : P} (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀)) :
    ContinuousAt (fun z : E × (ιEq → ℝ) × (ιIneq → ℝ) × P ↦
      (Q.atParam z.2.2.2).lagrangianSecondDeriv z.1 z.2.1 z.2.2.1) (w₀, μ₀, lam₀, p₀) := by
  let Z := E × (ιEq → ℝ) × (ιIneq → ℝ) × P
  let wpProj : Z → E × P := fun z ↦ (z.1, z.2.2.2)
  let S : Z → E →L[ℝ] StrongDual ℝ E := fun z ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fun w' ↦ Q.obj (w', z.2.2.2)) y) z.1 -
      (∑ i : ιEq, z.2.1 i •
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w' ↦ Q.eqCon i (w', z.2.2.2)) y) z.1) -
      (∑ j : ιIneq, z.2.2.1 j •
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w' ↦ Q.ineqCon j (w', z.2.2.2)) y) z.1)
  have hwp : ContinuousAt wpProj (w₀, μ₀, lam₀, p₀) :=
    (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hS : ContinuousAt S (w₀, μ₀, lam₀, p₀) := by
    have h0 : ContinuousAt
        (fun z : Z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun w' ↦ Q.obj (w', z.2.2.2)) y) z.1)
        (w₀, μ₀, lam₀, p₀) :=
      ContinuousAt.comp_of_eq (continuousAt_sndFDeriv_partial hf) hwp rfl
    have h1 : ContinuousAt (fun z : Z ↦ ∑ i : ιEq, z.2.1 i •
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w' ↦ Q.eqCon i (w', z.2.2.2)) y) z.1)
        (w₀, μ₀, lam₀, p₀) :=
      tendsto_finsetSum _ fun i _ ↦
        (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt).smul
          (ContinuousAt.comp_of_eq (continuousAt_sndFDeriv_partial (hEq i)) hwp rfl)
    have h2 : ContinuousAt (fun z : Z ↦ ∑ j : ιIneq, z.2.2.1 j •
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w' ↦ Q.ineqCon j (w', z.2.2.2)) y) z.1)
        (w₀, μ₀, lam₀, p₀) :=
      tendsto_finsetSum _ fun j _ ↦
        (((continuous_apply j).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt).smul
            (ContinuousAt.comp_of_eq (continuousAt_sndFDeriv_partial (hIneq j)) hwp rfl)
    exact (h0.sub h1).sub h2
  refine hS.congr ?_
  have hev_wp : ∀ᶠ wp : E × P in 𝓝 (w₀, p₀),
      ContDiffAt ℝ 2 Q.obj wp ∧ (∀ i, ContDiffAt ℝ 2 (Q.eqCon i) wp) ∧
        (∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) wp) :=
    (hf.eventually (by norm_num)).and
      ((Filter.eventually_all.2 fun i ↦ (hEq i).eventually (by norm_num)).and
        (Filter.eventually_all.2 fun j ↦ (hIneq j).eventually (by norm_num)))
  filter_upwards [hwp.eventually hev_wp] with z hz
  exact ((Q.atParam z.2.2.2).lagrangianSecondDeriv_eq_sub z.2.1 z.2.2.1
    (contDiffAt_partial_fst hz.1) (fun i ↦ contDiffAt_partial_fst (hz.2.1 i))
    (fun j ↦ contDiffAt_partial_fst (hz.2.2 j))).symm

end PartialCalculus

namespace ParametricNonlinearProgram

/-! ### 3. Joint Openness of LICQ and SSOSC -/

section JointOpenness

/-- **Joint openness of LICQ**: if `ιEq` and `ιIneq` are finite, the inequality constraints and
all partial Fréchet derivatives with respect to `w` are jointly continuous at `(w₀, p₀)`, and
LICQ holds at `(w₀, p₀)`, then LICQ persists in `(w, p)` on a neighborhood of `(w₀, p₀)`. -/
theorem eventually_hasLICQ_joint_of_continuousAt_fderiv {E P ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [Finite ιEq] [Finite ιIneq]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {p₀ : P}
    (hlicq : (Q.atParam p₀).HasLICQ w₀)
    (hIneqCont : ∀ j, ContinuousAt (Q.ineqCon j) (w₀, p₀))
    (hEqDeriv : ∀ i, ContinuousAt
      (fun wp : E × P ↦ fderiv ℝ ((Q.atParam wp.2).eqCon i) wp.1) (w₀, p₀))
    (hIneqDeriv : ∀ j, ContinuousAt
      (fun wp : E × P ↦ fderiv ℝ ((Q.atParam wp.2).ineqCon j) wp.1) (w₀, p₀)) :
    ∀ᶠ wp : E × P in 𝓝 (w₀, p₀), (Q.atParam wp.2).HasLICQ wp.1 := by
  let A := {j : ιIneq // j ∈ (Q.atParam p₀).activeSet w₀}
  let Φ : E × P → ιEq ⊕ A → StrongDual ℝ E := fun wp ↦
    Sum.elim (fun i : ιEq ↦ fderiv ℝ ((Q.atParam wp.2).eqCon i) wp.1)
      (fun j : A ↦ fderiv ℝ ((Q.atParam wp.2).ineqCon j.val) wp.1)
  have hΦ_cont : ContinuousAt Φ (w₀, p₀) :=
    continuousAt_pi.2 fun k ↦ match k with
      | Sum.inl i => hEqDeriv i
      | Sum.inr j => hIneqDeriv j.val
  have hΦ₀ : LinearIndependent ℝ (Φ (w₀, p₀)) := (NonlinearProgram.hasLICQ_iff _ _).1 hlicq
  filter_upwards [Q.eventually_activeSet_subset hIneqCont, hΦ_cont.eventually hΦ₀.eventually]
    with wp hsub hindep
  let e : ιEq ⊕ {j : ιIneq // j ∈ (Q.atParam wp.2).activeSet wp.1} → ιEq ⊕ A :=
    Sum.map id fun j ↦ ⟨j.val, hsub j.property⟩
  have hcomp : Sum.elim (fun i : ιEq ↦ fderiv ℝ ((Q.atParam wp.2).eqCon i) wp.1)
      (fun j : {j : ιIneq // (Q.atParam wp.2).ineqCon j wp.1 = 0} ↦
        fderiv ℝ ((Q.atParam wp.2).ineqCon j.val) wp.1) = Φ wp ∘ e := by
    funext k; cases k <;> rfl
  rw [NonlinearProgram.hasLICQ_iff, hcomp]
  exact hindep.comp e (Function.injective_id.sumMap fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))

/-- **Joint openness of LICQ for jointly $C^1$ constraints**: if `ιEq` and `ιIneq` are finite,
all constraints are jointly $C^1$ at `(w₀, p₀)`, and LICQ holds at `(w₀, p₀)`, then LICQ persists
jointly in `(w, p)` on a neighborhood of `(w₀, p₀)`. -/
theorem eventually_hasLICQ_joint_of_contDiffAt {E P ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Finite ιEq] [Finite ιIneq] (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {p₀ : P}
    (hlicq : (Q.atParam p₀).HasLICQ w₀)
    (hEq : ∀ i, ContDiffAt ℝ 1 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 1 (Q.ineqCon j) (w₀, p₀)) :
    ∀ᶠ wp : E × P in 𝓝 (w₀, p₀), (Q.atParam wp.2).HasLICQ wp.1 :=
  Q.eventually_hasLICQ_joint_of_continuousAt_fderiv hlicq
    (fun j ↦ (hIneq j).continuousAt)
    (fun i ↦ continuousAt_fderiv_atParam_of_contDiffAt (hEq i))
    (fun j ↦ continuousAt_fderiv_atParam_of_contDiffAt (hIneq j))

/-- **Uniform quadratic coercivity on the reference active kernel**: if `E` is finite-dimensional,
`Q` is jointly $C^2$ at `(w₀, p₀)`, and `(Q.atParam p₀).HasSSOSC w₀ μ₀ lam₀` holds, then there
exists `c > 0` such that `c * ‖q‖ ^ 2 ≤ L''(w, μ, lam, p)(q, q)` uniformly near `(w₀, μ₀, lam₀, p₀)`
for all `q` in the kernel of the equality and `A₀`-active inequality derivatives at `(w, p)`. -/
theorem exists_pos_quad_lower_bound_activeKernel_of_hasSSOSC {E P ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {μ₀ : ιEq → ℝ}
    {lam₀ : ιIneq → ℝ} {p₀ : P} (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hssosc : (Q.atParam p₀).HasSSOSC w₀ μ₀ lam₀) :
    ∃ c > 0, ∀ᶠ z : E × (ιEq → ℝ) × (ιIneq → ℝ) × P in 𝓝 (w₀, μ₀, lam₀, p₀),
      ∀ q : E, (∀ i, fderiv ℝ ((Q.atParam z.2.2.2).eqCon i) z.1 q = 0) →
        (∀ j ∈ (Q.atParam p₀).activeSet w₀,
          fderiv ℝ ((Q.atParam z.2.2.2).ineqCon j) z.1 q = 0) →
        c * ‖q‖ ^ 2 ≤ (Q.atParam z.2.2.2).lagrangianSecondDeriv z.1 z.2.1 z.2.2.1 q q := by
  by_contra hnot
  push Not at hnot
  let Z := E × (ιEq → ℝ) × (ιIneq → ℝ) × P
  let z₀ : Z := (w₀, μ₀, lam₀, p₀)
  have hseq : ∀ n : ℕ, ∃ z : Z, dist z z₀ < 1 / (n + 1 : ℝ) ∧ ∃ q : E,
      (∀ i, fderiv ℝ ((Q.atParam z.2.2.2).eqCon i) z.1 q = 0) ∧
      (∀ j ∈ (Q.atParam p₀).activeSet w₀,
        fderiv ℝ ((Q.atParam z.2.2.2).ineqCon j) z.1 q = 0) ∧
      (Q.atParam z.2.2.2).lagrangianSecondDeriv z.1 z.2.1 z.2.2.1 q q <
        (1 / (n + 1 : ℝ)) * ‖q‖ ^ 2 := fun n ↦ by
    have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.2 (Nat.cast_add_one_pos n)
    obtain ⟨z, ⟨q, h1, h2, h3⟩, hb⟩ :=
      ((hnot _ hp).and_eventually (Metric.ball_mem_nhds z₀ hp)).exists
    exact ⟨z, Metric.mem_ball.1 hb, q, h1, h2, h3⟩
  choose z hdist q hq_eq hq_ineq hq_lt using hseq
  have hq_ne : ∀ n, q n ≠ 0 := fun n h0 ↦ by
    have h := hq_lt n; simp [h0] at h
  have hz_tend : Tendsto z atTop (𝓝 z₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let uSeq : ℕ → E := fun n ↦ ‖q n‖⁻¹ • q n
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := uSeq) fun n ↦ by
      simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hq_ne n))]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
  have hz'_tend : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 z₀) := hz_tend.comp hφ_mono.tendsto_atTop
  have hwp_tend : Tendsto (fun k ↦ ((z (φ k)).1, (z (φ k)).2.2.2)) atTop (𝓝 (w₀, p₀)) :=
    (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
      |>.tendsto.comp hz'_tend
  have hu_eq : ∀ i, fderiv ℝ ((Q.atParam p₀).eqCon i) w₀ u = 0 := fun i ↦ by
    have hderiv_tend : Tendsto (fun k ↦ fderiv ℝ ((Q.atParam (z (φ k)).2.2.2).eqCon i) (z (φ k)).1)
        atTop (𝓝 (fderiv ℝ ((Q.atParam p₀).eqCon i) w₀)) :=
      (continuousAt_fderiv_atParam_of_contDiffAt ((hEq i).of_le one_le_two)).tendsto.comp hwp_tend
    have hc : (fun k ↦
        fderiv ℝ ((Q.atParam (z (φ k)).2.2.2).eqCon i) (z (φ k)).1 (uSeq (φ k))) = fun _ ↦ 0 := by
      ext k; simp [uSeq, map_smul, hq_eq (φ k) i]
    exact tendsto_nhds_unique (hc ▸ tendsto_clm_apply hderiv_tend hu_tend) tendsto_const_nhds
  have hu_ineq : ∀ j ∈ (Q.atParam p₀).activeSet w₀,
      fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ u = 0 := fun j hj ↦ by
    have hderiv_tend : Tendsto
        (fun k ↦ fderiv ℝ ((Q.atParam (z (φ k)).2.2.2).ineqCon j) (z (φ k)).1)
        atTop (𝓝 (fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀)) :=
      (continuousAt_fderiv_atParam_of_contDiffAt
        ((hIneq j).of_le one_le_two)).tendsto.comp hwp_tend
    have hc : (fun k ↦
        fderiv ℝ ((Q.atParam (z (φ k)).2.2.2).ineqCon j) (z (φ k)).1 (uSeq (φ k))) =
        fun _ ↦ 0 := by
      ext k; simp [uSeq, map_smul, hq_ineq (φ k) j hj]
    exact tendsto_nhds_unique (hc ▸ tendsto_clm_apply hderiv_tend hu_tend) tendsto_const_nhds
  have hL2_base : Tendsto (fun k ↦
      (Q.atParam (z (φ k)).2.2.2).lagrangianSecondDeriv (z (φ k)).1 (z (φ k)).2.1 (z (φ k)).2.2.1)
      atTop (𝓝 ((Q.atParam p₀).lagrangianSecondDeriv w₀ μ₀ lam₀)) :=
    (continuousAt_lagrangianSecondDeriv Q hf hEq hIneq).tendsto.comp hz'_tend
  have hL2_tend : Tendsto (fun k ↦
      (Q.atParam (z (φ k)).2.2.2).lagrangianSecondDeriv
        (z (φ k)).1 (z (φ k)).2.1 (z (φ k)).2.2.1 (uSeq (φ k)) (uSeq (φ k)))
      atTop (𝓝 ((Q.atParam p₀).lagrangianSecondDeriv w₀ μ₀ lam₀ u u)) :=
    tendsto_clm_apply (tendsto_clm_apply hL2_base hu_tend) hu_tend
  have hle0 : (Q.atParam p₀).lagrangianSecondDeriv w₀ μ₀ lam₀ u u ≤ 0 := by
    refine le_of_tendsto_of_tendsto hL2_tend
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    have hn : 0 < ‖q (φ k)‖ := norm_pos_iff.2 (hq_ne (φ k))
    have hscale : (Q.atParam (z (φ k)).2.2.2).lagrangianSecondDeriv
        (z (φ k)).1 (z (φ k)).2.1 (z (φ k)).2.2.1 (uSeq (φ k)) (uSeq (φ k)) =
        (‖q (φ k)‖ ^ 2)⁻¹ * (Q.atParam (z (φ k)).2.2.2).lagrangianSecondDeriv
          (z (φ k)).1 (z (φ k)).2.1 (z (φ k)).2.2.1 (q (φ k)) (q (φ k)) := by
      simp only [uSeq, map_smul, smul_apply, smul_eq_mul]; ring
    rw [hscale]
    have hmul := mul_lt_mul_of_pos_left (hq_lt (φ k)) (inv_pos.2 (sq_pos_of_pos hn))
    rw [mul_left_comm, inv_mul_cancel₀ (sq_pos_of_pos hn).ne', mul_one] at hmul
    exact hmul.le
  exact absurd (hssosc.pos (((Q.atParam p₀).mem_activeKernel_iff).2 ⟨hu_eq, hu_ineq⟩) hu_ne)
    (not_lt_of_ge hle0)

/-- **Joint openness of SSOSC under active-set containment**: if `A₀ ⊆ activeSet (w, p)`, then
`(Q.atParam p).HasSSOSC w μ lam` persists in a neighborhood of `(w₀, μ₀, lam₀, p₀)`. -/
theorem eventually_hasSSOSC_joint_of_activeSet_superset {E P ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {μ₀ : ιEq → ℝ}
    {lam₀ : ιIneq → ℝ} {p₀ : P} (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hssosc : (Q.atParam p₀).HasSSOSC w₀ μ₀ lam₀) :
    ∀ᶠ z : E × (ιEq → ℝ) × (ιIneq → ℝ) × P in 𝓝 (w₀, μ₀, lam₀, p₀),
      (Q.atParam p₀).activeSet w₀ ⊆ (Q.atParam z.2.2.2).activeSet z.1 →
      (Q.atParam z.2.2.2).HasSSOSC z.1 z.2.1 z.2.2.1 := by
  obtain ⟨c, hc, hev⟩ := Q.exists_pos_quad_lower_bound_activeKernel_of_hasSSOSC hf hEq hIneq hssosc
  filter_upwards [hev] with z hz hsub q hq hqne
  have hq' := ((Q.atParam z.2.2.2).mem_activeKernel_iff).1 hq
  have hbd := hz q hq'.1 fun j hj ↦ hq'.2 j (hsub hj)
  exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.2 hqne))) hbd

/-- **Joint openness of SSOSC under positive active multipliers and complementary slackness**:
if the `A₀`-active multipliers stay positive and satisfy complementary slackness near
`(w₀, μ₀, lam₀, p₀)`, then `HasSSOSC` persists jointly in `(w, μ, lam, p)`. -/
theorem eventually_hasSSOSC_joint_of_compl_slackness {E P ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNonlinearProgram E P ιEq ιIneq) {w₀ : E} {μ₀ : ιEq → ℝ}
    {lam₀ : ιIneq → ℝ} {p₀ : P} (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hssosc : (Q.atParam p₀).HasSSOSC w₀ μ₀ lam₀) :
    ∀ᶠ z : E × (ιEq → ℝ) × (ιIneq → ℝ) × P in 𝓝 (w₀, μ₀, lam₀, p₀),
      (∀ j ∈ (Q.atParam p₀).activeSet w₀,
        0 < z.2.2.1 j ∧ z.2.2.1 j * Q.ineqCon j (z.1, z.2.2.2) = 0) →
      (Q.atParam z.2.2.2).HasSSOSC z.1 z.2.1 z.2.2.1 := by
  filter_upwards [Q.eventually_hasSSOSC_joint_of_activeSet_superset hf hEq hIneq hssosc]
    with z hz hpos
  refine hz fun j hj ↦ ?_
  rw [NonlinearProgram.mem_activeSet_iff, atParam_ineqCon]
  exact (mul_eq_zero.1 (hpos j hj).2).resolve_left (hpos j hj).1.ne'

end JointOpenness

end ParametricNonlinearProgram

end Optimization
