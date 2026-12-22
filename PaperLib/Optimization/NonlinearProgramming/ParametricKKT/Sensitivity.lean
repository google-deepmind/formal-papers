module

public import PaperLib.Optimization.NonlinearProgramming.ParametricKKT.ActiveSystem

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fiacco's Parametric KKT Sensitivity Theorem and Euclidean Witnesses

Parametric nonlinear programming sensitivity theory built on
`PaperLib.Optimization.NonlinearProgramming.ParametricKKT.ActiveSystem`:

1. **Fiacco's KKT sensitivity theorem (`exists_kkt_sensitivity_of_licq_ssosc_sc`)**: at a jointly
   $C^2$ reference point `(w₀, p₀)` satisfying LICQ, KKT, strict complementarity, and SSOSC, proves
   isolated optimality and multiplier uniqueness at `(w₀, p₀)`, existence of locally unique
   differentiable solution branches `(wStar, muStar, lamStar)` with constant active set and
   persisting LICQ/SC/SSOSC/isolated optimality on `U × V`, linear stability bounds on
   `Metric.ball p₀ δ`, the exact KKT sensitivity derivative system, and the Lagrangian envelope
   derivative formula at `p₀`.
2. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: positive smooth sensitivity witness
   (`exists_parametric_kkt_sensitivity_witness_fin2`) and sharpness counterexample without strict
   complementarity (`exists_parametric_kkt_nondiff_without_strict_compl_fin2`).

## Main declarations

- `Optimization.ParametricNonlinearProgram.exists_kkt_sensitivity_of_licq_ssosc_sc`.
- `Optimization.exists_parametric_kkt_sensitivity_witness_fin2`,
  `Optimization.exists_parametric_kkt_nondiff_without_strict_compl_fin2`.

## References

* Zawadi Mdoe, Dinesh Krishnamoorthy, Johannes Jäschke, *Stability Properties of the Adaptive
  Horizon Multi-Stage MPC*, arXiv:2305.19448 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff

namespace Optimization

namespace ParametricNonlinearProgram

section SensitivityHelpers

private lemma sum_subtype_eq_sum_all {ι M : Type*} [AddCommMonoid M] [Module ℝ M] [Fintype ι]
    (S : Set ι) [DecidablePred fun j : ι ↦ j ∈ S] (c : ι → ℝ) (v : ι → M)
    (hzero : ∀ j, j ∉ S → c j = 0) :
    (∑ j : {j : ι // j ∈ S}, c j.val • v j.val) = ∑ j : ι, c j • v j := by
  have hi : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ∉ S), c j • v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_filter.1 hj).2, zero_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι ↦ j ∈ S), hi, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j : ι ↦ j ∈ S))
    (p := fun j : ι ↦ j ∈ S) (fun _ ↦ by simp) (fun j ↦ c j • v j)).symm

private lemma contDiffAt_partial_w {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {g : E × P → ℝ} {w : E} {p : P}
    (hg : ContDiffAt ℝ n g (w, p)) : ContDiffAt ℝ n (fun w' ↦ g (w', p)) w :=
  hg.comp w (contDiffAt_id.prodMk contDiffAt_const)

private lemma exists_norm_sub_le_linear_of_hasFDerivAt {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → F} {Df : P →L[ℝ] F}
    {p₀ : P} (hf : HasFDerivAt f Df p₀) :
    ∃ L > 0, ∀ᶠ p in 𝓝 p₀, ‖f p - f p₀‖ ≤ L * ‖p - p₀‖ := by
  refine ⟨‖Df‖ + 1, by positivity, ?_⟩
  filter_upwards [Asymptotics.isLittleO_iff.1 hf.isLittleO zero_lt_one] with p hp
  have h1 : ‖f p - f p₀‖ ≤ ‖f p - f p₀ - Df (p - p₀)‖ + ‖Df (p - p₀)‖ := by
    simpa using norm_add_le (f p - f p₀ - Df (p - p₀)) (Df (p - p₀))
  linarith [Df.le_opNorm (p - p₀)]

variable {E P ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιIneq]

private lemma hasFDerivAt_obj_envelope (Q : ParametricNonlinearProgram E P ιEq ιIneq)
    {w₀ : E} {p₀ : P} {μ₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ} {wStar : P → E}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hkkt : (Q.atParam p₀).IsKKTPoint w₀ μ₀ lam₀) (hw_p₀ : wStar p₀ = w₀)
    (hw_fd : HasFDerivAt wStar (fderiv ℝ wStar p₀) p₀)
    (hEq_ev : ∀ᶠ p in 𝓝 p₀, ∀ i, Q.eqCon i (wStar p, p) = 0)
    (hAct_ev : ∀ᶠ p in 𝓝 p₀, ∀ j ∈ (Q.atParam p₀).activeSet w₀, Q.ineqCon j (wStar p, p) = 0) :
    HasFDerivAt (fun p ↦ Q.obj (wStar p, p))
      (fderiv ℝ (fun p ↦ (Q.atParam p).lagrangian w₀ μ₀ lam₀) p₀) p₀ := by
  let L₀ : E × P → ℝ := fun wp ↦ (Q.atParam wp.2).lagrangian wp.1 μ₀ lam₀
  have hL₀_cd : ContDiffAt ℝ 2 L₀ (w₀, p₀) :=
    (hf.sub (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hEq i))).sub
      (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hIneq j))
  have hL₀_eq : (fun p ↦ Q.obj (wStar p, p)) =ᶠ[𝓝 p₀] fun p ↦ L₀ (wStar p, p) := by
    filter_upwards [hEq_ev, hAct_ev] with p hpEq hpAct
    change Q.obj (wStar p, p) = Q.obj (wStar p, p) - (∑ i : ιEq, μ₀ i * Q.eqCon i (wStar p, p)) -
      (∑ j : ιIneq, lam₀ j * Q.ineqCon j (wStar p, p))
    have h1 : ∑ i : ιEq, μ₀ i * Q.eqCon i (wStar p, p) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hpEq i, mul_zero]
    have h2 : ∑ j : ιIneq, lam₀ j * Q.ineqCon j (wStar p, p) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀
        · rw [hpAct j hj, mul_zero]
        · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj, zero_mul]
    linarith
  have hL₀_diff : DifferentiableAt ℝ L₀ (w₀, p₀) := hL₀_cd.differentiableAt (by norm_num)
  have hL₀_fd : HasFDerivAt (fun p ↦ L₀ (wStar p, p))
      ((fderiv ℝ L₀ (w₀, p₀)).comp ((fderiv ℝ wStar p₀).prod (.id ℝ P))) p₀ := by
    have h1 : HasFDerivAt L₀ (fderiv ℝ L₀ (w₀, p₀)) ((fun p ↦ (wStar p, p)) p₀) := by
      dsimp only; rw [hw_p₀]; exact hL₀_diff.hasFDerivAt
    exact HasFDerivAt.comp (g := L₀) (f := fun p ↦ (wStar p, p)) p₀ h1
      (hw_fd.prodMk (hasFDerivAt_id p₀))
  have hD_w0 : fderiv ℝ (fun w ↦ L₀ (w, p₀)) w₀ = 0 :=
    (((Q.atParam p₀).isKKTPoint_iff_fderiv_lagrangian μ₀ lam₀
      ((contDiffAt_partial_w hf).differentiableAt (by norm_num))
      (fun i ↦ (contDiffAt_partial_w (hEq i)).differentiableAt (by norm_num))
      (fun j ↦ (contDiffAt_partial_w (hIneq j)).differentiableAt (by norm_num))).1 hkkt).2.2.2
  have hD_eq : (fderiv ℝ L₀ (w₀, p₀)).comp ((fderiv ℝ wStar p₀).prod (.id ℝ P)) =
      fderiv ℝ (fun p ↦ (Q.atParam p).lagrangian w₀ μ₀ lam₀) p₀ := by
    have hDw : fderiv ℝ (fun w ↦ L₀ (w, p₀)) w₀ = (fderiv ℝ L₀ (w₀, p₀)).comp (.inl ℝ E P) :=
      (HasFDerivAt.comp (g := L₀) (f := fun w ↦ (w, p₀)) w₀ hL₀_diff.hasFDerivAt
        ((hasFDerivAt_id w₀).prodMk (hasFDerivAt_const p₀ w₀))).fderiv
    have hDp : fderiv ℝ (fun p ↦ L₀ (w₀, p)) p₀ = (fderiv ℝ L₀ (w₀, p₀)).comp (.inr ℝ E P) :=
      (HasFDerivAt.comp (g := L₀) (f := fun p ↦ (w₀, p)) p₀ hL₀_diff.hasFDerivAt
        ((hasFDerivAt_const w₀ p₀).prodMk (hasFDerivAt_id p₀))).fderiv
    ext dp
    have hsp : (fderiv ℝ wStar p₀ dp, dp) = ContinuousLinearMap.inl ℝ E P (fderiv ℝ wStar p₀ dp) +
        ContinuousLinearMap.inr ℝ E P dp := by ext <;> simp
    change fderiv ℝ L₀ (w₀, p₀) (fderiv ℝ wStar p₀ dp, dp) = fderiv ℝ (fun p ↦ L₀ (w₀, p)) p₀ dp
    rw [hsp, map_add, show fderiv ℝ L₀ (w₀, p₀)
        (ContinuousLinearMap.inl ℝ E P (fderiv ℝ wStar p₀ dp)) = 0 by
      rw [← ContinuousLinearMap.comp_apply, ← hDw, hD_w0, zero_apply]]
    rw [zero_add, ← ContinuousLinearMap.comp_apply, ← hDp]
  rw [hD_eq] at hL₀_fd
  exact hL₀_fd.congr_of_eventuallyEq hL₀_eq

private lemma kkt_sensitivity_deriv_system (Q : ParametricNonlinearProgram E P ιEq ιIneq)
    {w₀ : E} {p₀ : P} {μ₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    [DecidablePred fun j : ιIneq ↦ j ∈ (Q.atParam p₀).activeSet w₀]
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀))
    (hkkt : (Q.atParam p₀).IsKKTPoint w₀ μ₀ lam₀)
    {zStar : P → E × (ιEq → ℝ) × ({j : ιIneq // j ∈ (Q.atParam p₀).activeSet w₀} → ℝ)}
    {ext : ({j : ιIneq // j ∈ (Q.atParam p₀).activeSet w₀} → ℝ) →L[ℝ] (ιIneq → ℝ)}
    (hext_act : ∀ v (a : {j : ιIneq // j ∈ (Q.atParam p₀).activeSet w₀}), ext v a.val = v a)
    (hext_off : ∀ v j, j ∉ (Q.atParam p₀).activeSet w₀ → ext v j = 0)
    (hzStar_p₀ : zStar p₀ = (w₀, μ₀, fun a ↦ lam₀ a.val)) (hz_diff : DifferentiableAt ℝ zStar p₀)
    (hsol_ev : ∀ᶠ p in 𝓝 p₀, Q.activeKKTMap Subtype.val (zStar p, p) = 0) (dp : P) :
    let wStar : P → E := fun p ↦ (zStar p).1
    let muStar : P → ιEq → ℝ := fun p ↦ (zStar p).2.1
    let lamStar : P → ιIneq → ℝ := fun p ↦ ext (zStar p).2.2
    ((Q.atParam p₀).lagrangianSecondDeriv w₀ μ₀ lam₀ (fderiv ℝ wStar p₀ dp) -
        (∑ i : ιEq, fderiv ℝ muStar p₀ dp i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) -
        (∑ j : ιIneq, fderiv ℝ lamStar p₀ dp j • fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀) +
        fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ (Q.atParam p).lagrangian w μ₀ lam₀) w₀) p₀ dp = 0) ∧
    (∀ i : ιEq, fderiv ℝ ((Q.atParam p₀).eqCon i) w₀ (fderiv ℝ wStar p₀ dp) +
        fderiv ℝ (fun p ↦ Q.eqCon i (w₀, p)) p₀ dp = 0) ∧
    (∀ j ∈ (Q.atParam p₀).activeSet w₀,
      fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ (fderiv ℝ wStar p₀ dp) +
        fderiv ℝ (fun p ↦ Q.ineqCon j (w₀, p)) p₀ dp = 0) ∧
    (∀ j, j ∉ (Q.atParam p₀).activeSet w₀ → fderiv ℝ lamStar p₀ dp j = 0) := by
  intro wStar muStar lamStar
  let A := {j : ιIneq // j ∈ (Q.atParam p₀).activeSet w₀}
  let W := StrongDual ℝ E × (ιEq → ℝ) × (A → ℝ)
  let lamA₀ : A → ℝ := fun a ↦ lam₀ a.val
  let z₀ : E × (ιEq → ℝ) × (A → ℝ) := (w₀, μ₀, lamA₀)
  have hSens := Q.activeKKTMap_sensitivity_eq_zero Subtype.val hf hEq (fun a ↦ hIneq a.val)
    hzStar_p₀ hz_diff hsol_ev
  have hD2_fst : fderiv ℝ (fun p ↦ (Q.activeKKTMap Subtype.val (z₀, p)).1) p₀ =
      fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ (Q.atParam p).lagrangian w μ₀ lam₀) w₀) p₀ := by
    refine EventuallyEq.fderiv_eq ?_
    have hev_p : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 2 Q.obj (w₀, p) ∧
        (∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p)) ∧ (∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually <|
        (hf.eventually (by norm_num)).and
          ((Filter.eventually_all.2 fun i ↦ (hEq i).eventually (by norm_num)).and
            (Filter.eventually_all.2 fun j ↦ (hIneq j).eventually (by norm_num)))
    filter_upwards [hev_p] with p hp
    have hfd_lag := (Q.atParam p).fderiv_lagrangian μ₀ lam₀
      ((contDiffAt_partial_w hp.1).differentiableAt (by norm_num))
      (fun i ↦ (contDiffAt_partial_w (hp.2.1 i)).differentiableAt (by norm_num))
      (fun j ↦ (contDiffAt_partial_w (hp.2.2 j)).differentiableAt (by norm_num))
    have hsum_lam : ∑ a : A, lamA₀ a • fderiv ℝ ((Q.atParam p).ineqCon a.val) w₀ =
        ∑ j : ιIneq, lam₀ j • fderiv ℝ ((Q.atParam p).ineqCon j) w₀ :=
      sum_subtype_eq_sum_all ((Q.atParam p₀).activeSet w₀) lam₀
        (fun j ↦ fderiv ℝ ((Q.atParam p).ineqCon j) w₀)
        fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj
    dsimp only [z₀]; rw [activeKKTMap_apply, hsum_lam, hfd_lag]
  have hD2_diff : DifferentiableAt ℝ (fun p ↦ Q.activeKKTMap Subtype.val (z₀, p)) p₀ :=
    (HasFDerivAt.comp (g := Q.activeKKTMap Subtype.val) (f := fun p ↦ (z₀, p)) p₀
      ((Q.activeKKTMap_contDiffAt Subtype.val hf hEq (fun a ↦ hIneq a.val)).differentiableAt
        one_ne_zero).hasFDerivAt
      ((hasFDerivAt_const z₀ p₀).prodMk (hasFDerivAt_id p₀))).differentiableAt
  let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (A → ℝ))
  let sndZ := ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (A → ℝ))
  let fstM := ContinuousLinearMap.fst ℝ (ιEq → ℝ) (A → ℝ)
  let sndM := ContinuousLinearMap.snd ℝ (ιEq → ℝ) (A → ℝ)
  have hw_deriv : fderiv ℝ wStar p₀ = fstZ.comp (fderiv ℝ zStar p₀) :=
    (fstZ.hasFDerivAt.comp p₀ hz_diff.hasFDerivAt).fderiv
  have hmu_deriv : fderiv ℝ muStar p₀ = (fstM.comp sndZ).comp (fderiv ℝ zStar p₀) :=
    ((fstM.comp sndZ).hasFDerivAt.comp p₀ hz_diff.hasFDerivAt).fderiv
  have hlam_deriv : fderiv ℝ lamStar p₀ = (ext.comp (sndM.comp sndZ)).comp (fderiv ℝ zStar p₀) :=
    ((ext.comp (sndM.comp sndZ)).hasFDerivAt.comp p₀ hz_diff.hasFDerivAt).fderiv
  have hlam_off_d : ∀ j, j ∉ (Q.atParam p₀).activeSet w₀ → fderiv ℝ lamStar p₀ dp j = 0 :=
    fun j hj ↦ by rw [hlam_deriv]; exact hext_off _ j hj
  have hD1_val := Q.activeKKTMap_fst_fderiv_apply Subtype.val Subtype.val_injective hf hEq hIneq
    Subtype.range_coe hkkt (fun _ ↦ rfl) (fderiv ℝ wStar p₀ dp) (fderiv ℝ muStar p₀ dp)
    (fun a ↦ (fderiv ℝ zStar p₀ dp).2.2 a)
  have hz_eq : fderiv ℝ zStar p₀ dp =
      (fderiv ℝ wStar p₀ dp, fderiv ℝ muStar p₀ dp, (fderiv ℝ zStar p₀ dp).2.2) := by
    rw [hw_deriv, hmu_deriv]; ext <;> rfl
  have hev := congr_arg (fun L : P →L[ℝ] W ↦ L dp) hSens
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at hev
  rw [hz_eq, hD1_val] at hev
  let fstW := ContinuousLinearMap.fst ℝ (StrongDual ℝ E) ((ιEq → ℝ) × (A → ℝ))
  let sndW := ContinuousLinearMap.snd ℝ (StrongDual ℝ E) ((ιEq → ℝ) × (A → ℝ))
  have hD2_1 : (fderiv ℝ (fun p ↦ Q.activeKKTMap Subtype.val (z₀, p)) p₀ dp).1 =
      fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ (Q.atParam p).lagrangian w μ₀ lam₀) w₀) p₀ dp := by
    have h1 := (fstW.hasFDerivAt.comp p₀ hD2_diff.hasFDerivAt).fderiv
    rw [← hD2_fst]; exact congr_arg (fun L : P →L[ℝ] StrongDual ℝ E ↦ L dp) h1.symm
  have hD2_2 : (fderiv ℝ (fun p ↦ Q.activeKKTMap Subtype.val (z₀, p)) p₀ dp).2.1 =
      fun i ↦ fderiv ℝ (fun p ↦ Q.eqCon i (w₀, p)) p₀ dp := by
    ext i
    have h1 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp
      (fstM.comp sndW)).hasFDerivAt.comp p₀ hD2_diff.hasFDerivAt).fderiv
    have heq : (⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp
        (fstM.comp sndW)) ∘ fun p ↦ Q.activeKKTMap Subtype.val (z₀, p)) =
        fun p ↦ Q.eqCon i (w₀, p) := by ext p; simp [z₀, fstM, sndW]
    rw [heq] at h1; exact congr_arg (fun L : P →L[ℝ] ℝ ↦ L dp) h1.symm
  have hD2_3 : (fderiv ℝ (fun p ↦ Q.activeKKTMap Subtype.val (z₀, p)) p₀ dp).2.2 =
      fun a ↦ fderiv ℝ (fun p ↦ Q.ineqCon a.val (w₀, p)) p₀ dp := by
    ext a
    have h1 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).comp
      (sndM.comp sndW)).hasFDerivAt.comp p₀ hD2_diff.hasFDerivAt).fderiv
    have heq : (⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).comp
        (sndM.comp sndW)) ∘ fun p ↦ Q.activeKKTMap Subtype.val (z₀, p)) =
        fun p ↦ Q.ineqCon a.val (w₀, p) := by ext p; simp [z₀, sndM, sndW]
    rw [heq] at h1; exact congr_arg (fun L : P →L[ℝ] ℝ ↦ L dp) h1.symm
  have hsum_dlam : ∑ a : A, (fderiv ℝ zStar p₀ dp).2.2 a •
        fderiv ℝ ((Q.atParam p₀).ineqCon a.val) w₀ =
      ∑ j : ιIneq, fderiv ℝ lamStar p₀ dp j • fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ := by
    rw [← sum_subtype_eq_sum_all ((Q.atParam p₀).activeSet w₀) (fderiv ℝ lamStar p₀ dp)
      (fun j ↦ fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀) hlam_off_d]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hlam_deriv]; simp only [ContinuousLinearMap.comp_apply, hext_act]; rfl
  dsimp only [z₀] at hD2_1 hD2_2 hD2_3
  refine ⟨?_, fun i ↦ ?_, fun j hj ↦ ?_, hlam_off_d⟩
  · have h1 := congr_arg Prod.fst hev
    change ((Q.atParam p₀).lagrangianSecondDeriv w₀ μ₀ lam₀ (fderiv ℝ wStar p₀ dp) -
        (∑ i : ιEq, fderiv ℝ muStar p₀ dp i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) -
        (∑ a : A, (fderiv ℝ zStar p₀ dp).2.2 a • fderiv ℝ ((Q.atParam p₀).ineqCon a.val) w₀)) +
        (fderiv ℝ (fun p ↦ Q.activeKKTMap Subtype.val ((w₀, μ₀, lamA₀), p)) p₀ dp).1 = 0 at h1
    rw [hsum_dlam, hD2_1] at h1; exact h1
  · have h2 := congr_fun (congr_arg (fun w : W ↦ w.2.1) hev) i
    change fderiv ℝ ((Q.atParam p₀).eqCon i) w₀ (fderiv ℝ wStar p₀ dp) +
        (fderiv ℝ (fun p ↦ Q.activeKKTMap Subtype.val ((w₀, μ₀, lamA₀), p)) p₀ dp).2.1 i = 0 at h2
    rw [congr_fun hD2_2 i] at h2; exact h2
  · have h3 := congr_fun (congr_arg (fun w : W ↦ w.2.2) hev) ⟨j, hj⟩
    change fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ (fderiv ℝ wStar p₀ dp) +
        (fderiv ℝ (fun p ↦ Q.activeKKTMap Subtype.val ((w₀, μ₀, lamA₀), p)) p₀ dp).2.2 ⟨j, hj⟩ =
        0 at h3
    rw [congr_fun hD2_3 ⟨j, hj⟩] at h3; exact h3

end SensitivityHelpers

/-! ### 1. Fiacco's Parametric KKT Sensitivity Theorem -/

section MainTheorem
variable {E P ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [Fintype ιEq] [Fintype ιIneq]

/-- **Fiacco's Parametric KKT Sensitivity Theorem**:
At a jointly $C^2$ reference point `(w₀, p₀)` where `(w₀, μ₀, lam₀)` satisfies LICQ, KKT,
strict complementarity, and SSOSC for `Q.atParam p₀`:
1. `w₀` is an isolated local minimizer of `Q.atParam p₀` with unique KKT multipliers `(μ₀, lam₀)`.
2. There exist local solution branches `wStar`, `muStar`, `lamStar` passing through `(w₀, μ₀, lam₀)`
   at `p₀`, differentiable on an open neighborhood `U` of `p₀` and `HasFDerivAt` at `p₀`.
3. On `U`, `wStar p ∈ V`, the active inequality set stays equal to `(Q.atParam p₀).activeSet w₀`
   with inactive multipliers vanishing, `(wStar p, muStar p, lamStar p)` satisfies KKT, LICQ, strict
   complementarity, SSOSC, and isolated local optimality, and is the unique KKT triple of
   `Q.atParam p` with primal component in `V`.
4. Linear sensitivity stability holds on a ball `Metric.ball p₀ δ` for both the primal-dual
   solution and the optimal value `Q.obj (wStar p, p)`.
5. `(wStar, muStar, lamStar)` satisfies the exact KKT sensitivity derivative system and envelope
   formula at `p₀`. -/
theorem exists_kkt_sensitivity_of_licq_ssosc_sc (Q : ParametricNonlinearProgram E P ιEq ιIneq)
    {w₀ : E} {p₀ : P} {μ₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 Q.obj (w₀, p₀)) (hEq : ∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (w₀, p₀)) (hlicq : (Q.atParam p₀).HasLICQ w₀)
    (hkkt : (Q.atParam p₀).IsKKTPoint w₀ μ₀ lam₀)
    (hstrict : (Q.atParam p₀).HasStrictComplementarity w₀ lam₀)
    (hssosc : (Q.atParam p₀).HasSSOSC w₀ μ₀ lam₀) :
    ∃ (wStar : P → E) (muStar : P → ιEq → ℝ) (lamStar : P → ιIneq → ℝ) (U : Set P) (V : Set E),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ w₀ ∈ V ∧
      IsIsolatedLocalMinOn (Q.atParam p₀).obj (Q.atParam p₀).feasibleSet w₀ ∧
      (∀ μ lam, (Q.atParam p₀).IsKKTPoint w₀ μ lam → μ = μ₀ ∧ lam = lam₀) ∧
      wStar p₀ = w₀ ∧ muStar p₀ = μ₀ ∧ lamStar p₀ = lam₀ ∧
      DifferentiableOn ℝ wStar U ∧ DifferentiableOn ℝ muStar U ∧ DifferentiableOn ℝ lamStar U ∧
      HasFDerivAt wStar (fderiv ℝ wStar p₀) p₀ ∧ HasFDerivAt muStar (fderiv ℝ muStar p₀) p₀ ∧
      HasFDerivAt lamStar (fderiv ℝ lamStar p₀) p₀ ∧
      (∀ p ∈ U, wStar p ∈ V ∧
        (Q.atParam p).activeSet (wStar p) = (Q.atParam p₀).activeSet w₀ ∧
        (∀ j, j ∉ (Q.atParam p₀).activeSet w₀ → lamStar p j = 0) ∧
        (Q.atParam p).IsKKTPoint (wStar p) (muStar p) (lamStar p) ∧
        (Q.atParam p).HasLICQ (wStar p) ∧
        (Q.atParam p).HasStrictComplementarity (wStar p) (lamStar p) ∧
        (Q.atParam p).HasSSOSC (wStar p) (muStar p) (lamStar p) ∧
        IsIsolatedLocalMinOn (Q.atParam p).obj (Q.atParam p).feasibleSet (wStar p) ∧
        (∀ w ∈ V, ∀ μ lam, (Q.atParam p).IsKKTPoint w μ lam →
          w = wStar p ∧ μ = muStar p ∧ lam = lamStar p)) ∧
      (∃ L_s > 0, ∃ L_v > 0, ∃ δ > 0, ∀ p ∈ Metric.ball p₀ δ,
        ‖wStar p - w₀‖ + ‖muStar p - μ₀‖ + ‖lamStar p - lam₀‖ ≤ L_s * ‖p - p₀‖ ∧
        |Q.obj (wStar p, p) - Q.obj (w₀, p₀)| ≤ L_v * ‖p - p₀‖) ∧
      (∀ dp : P,
        ((Q.atParam p₀).lagrangianSecondDeriv w₀ μ₀ lam₀ (fderiv ℝ wStar p₀ dp) -
            (∑ i : ιEq, fderiv ℝ muStar p₀ dp i • fderiv ℝ ((Q.atParam p₀).eqCon i) w₀) -
            (∑ j : ιIneq, fderiv ℝ lamStar p₀ dp j • fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀) +
            fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ (Q.atParam p).lagrangian w μ₀ lam₀) w₀) p₀ dp =
          0) ∧
        (∀ i : ιEq, fderiv ℝ ((Q.atParam p₀).eqCon i) w₀ (fderiv ℝ wStar p₀ dp) +
            fderiv ℝ (fun p ↦ Q.eqCon i (w₀, p)) p₀ dp = 0) ∧
        (∀ j ∈ (Q.atParam p₀).activeSet w₀,
          fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ (fderiv ℝ wStar p₀ dp) +
            fderiv ℝ (fun p ↦ Q.ineqCon j (w₀, p)) p₀ dp = 0) ∧
        (∀ j, j ∉ (Q.atParam p₀).activeSet w₀ → fderiv ℝ lamStar p₀ dp j = 0)) ∧
      HasFDerivAt (fun p ↦ Q.obj (wStar p, p))
        (fderiv ℝ (fun p ↦ (Q.atParam p).lagrangian w₀ μ₀ lam₀) p₀) p₀ := by
  classical
  let A := {j : ιIneq // j ∈ (Q.atParam p₀).activeSet w₀}
  let Z := E × (ιEq → ℝ) × (A → ℝ)
  let W := StrongDual ℝ E × (ιEq → ℝ) × (A → ℝ)
  let lamA₀ : A → ℝ := fun a ↦ lam₀ a.val
  let z₀ : Z := (w₀, μ₀, lamA₀)
  let G_pz : P × Z → W := fun pz ↦ Q.activeKKTMap Subtype.val (pz.2, pz.1)
  have hG_cd : ContDiffAt ℝ 1 G_pz (p₀, z₀) :=
    (Q.activeKKTMap_contDiffAt Subtype.val hf hEq (fun a ↦ hIneq a.val)).comp (p₀, z₀)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have hG₀ : G_pz (p₀, z₀) = 0 := by
    have hfeas := ((Q.atParam p₀).isFeasible_iff w₀).1
      (((Q.atParam p₀).isKKTPoint_iff w₀ μ₀ lam₀).1 hkkt).1
    have hsum_lam : ∑ a : A, lamA₀ a • fderiv ℝ ((Q.atParam p₀).ineqCon a.val) w₀ =
        ∑ j : ιIneq, lam₀ j • fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ :=
      sum_subtype_eq_sum_all ((Q.atParam p₀).activeSet w₀) lam₀
        (fun j ↦ fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀)
        fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj
    dsimp only [G_pz, z₀]; rw [activeKKTMap_apply]
    exact Prod.ext (by rw [hsum_lam]; exact hkkt.stationarity)
      (Prod.ext (funext fun i ↦ hfeas.1 i)
        (funext fun a ↦ ((Q.atParam p₀).mem_activeSet_iff).1 a.property))
  have hDF_eq : fderiv ℝ G_pz (p₀, z₀) ∘L .inr ℝ P Z =
      fderiv ℝ (fun z ↦ Q.activeKKTMap Subtype.val (z, p₀)) z₀ :=
    ((hG_cd.differentiableAt one_ne_zero).hasFDerivAt.comp z₀
      ((hasFDerivAt_const p₀ z₀).prodMk (hasFDerivAt_id z₀))).fderiv.symm
  have hDF_inv : (fderiv ℝ G_pz (p₀, z₀) ∘L .inr ℝ P Z).IsInvertible := by
    rw [hDF_eq]
    exact Q.activeKKTMap_fst_fderiv_isInvertible Subtype.val Subtype.val_injective hf hEq hIneq
      Subtype.range_coe hlicq hkkt hssosc fun _ ↦ rfl
  let zStar : P → Z := hG_cd.implicitFunction one_ne_zero hDF_inv
  let ext : (A → ℝ) →L[ℝ] (ιIneq → ℝ) :=
    { toFun := fun v j ↦ if hj : j ∈ (Q.atParam p₀).activeSet w₀ then v ⟨j, hj⟩ else 0
      map_add' := fun u v ↦ funext fun j ↦ by
        by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀ <;> simp [hj]
      map_smul' := fun c u ↦ funext fun j ↦ by
        by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀ <;> simp [hj]
      cont := continuous_pi fun j ↦ by
        by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀ <;> simp only [hj, ↓reduceDIte]
        exacts [continuous_apply _, continuous_const] }
  let wStar : P → E := fun p ↦ (zStar p).1
  let muStar : P → ιEq → ℝ := fun p ↦ (zStar p).2.1
  let lamStar : P → ιIneq → ℝ := fun p ↦ ext (zStar p).2.2
  have hzStar_p₀ : zStar p₀ = z₀ := hG_cd.implicitFunction_apply_self one_ne_zero hDF_inv
  have hw_p₀ : wStar p₀ = w₀ := congr_arg Prod.fst hzStar_p₀
  have hmu_p₀ : muStar p₀ = μ₀ := congr_arg (fun z : Z ↦ z.2.1) hzStar_p₀
  have hlam_p₀ : lamStar p₀ = lam₀ := funext fun j ↦ by
    dsimp [lamStar, ext]; by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀
    · simp [hj, hzStar_p₀, z₀, lamA₀]
    · simp [hj, hkkt.lam_eq_zero_of_not_mem_activeSet hj]
  have hz_cd : ContDiffAt ℝ 1 zStar p₀ := hG_cd.contDiffAt_implicitFunction one_ne_zero hDF_inv
  have hw_cd : ContDiffAt ℝ 1 wStar p₀ := contDiffAt_fst.comp p₀ hz_cd
  have hmu_cd : ContDiffAt ℝ 1 muStar p₀ := (contDiffAt_fst.comp _ contDiffAt_snd).comp p₀ hz_cd
  have hlam_cd : ContDiffAt ℝ 1 lamStar p₀ :=
    (ext.contDiff.contDiffAt.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)).comp p₀ hz_cd
  have heqv : ∀ᶠ pz : P × Z in 𝓝 (p₀, z₀),
      Q.activeKKTMap Subtype.val (pz.2, pz.1) = 0 ↔ zStar pz.1 = pz.2 := by
    filter_upwards [hG_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hDF_inv] with pz hpz
    change G_pz pz = G_pz (p₀, z₀) ↔ zStar pz.1 = pz.2 at hpz; rwa [hG₀] at hpz
  obtain ⟨U₁, hU₁, V₁, hV₁, huniq_kkt⟩ :=
    Q.exists_nhds_unique_isKKTPoint Subtype.val Subtype.val_injective hf hEq hIneq
      Subtype.range_coe hlicq hkkt hstrict (fun _ ↦ rfl)
      (wStar := wStar) (muStar := muStar) (lamStar := lamStar) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun p a ↦ by dsimp [lamStar, ext]; simp [a.property])
      (fun p j hj ↦ by dsimp [lamStar, ext]; simp [hj]) heqv
  obtain ⟨V, hV_sub, hV_open, hw₀_V⟩ := mem_nhds_iff.1 hV₁
  have hsol_ev : ∀ᶠ p in 𝓝 p₀, Q.activeKKTMap Subtype.val (zStar p, p) = 0 := by
    filter_upwards [hG_cd.eventually_apply_implicitFunction one_ne_zero hDF_inv] with p hp
    change G_pz (p, zStar p) = G_pz (p₀, z₀) at hp; rwa [hG₀] at hp
  have hw_tend : Tendsto wStar (𝓝 p₀) (𝓝 w₀) := hw_p₀ ▸ hw_cd.continuousAt.tendsto
  have hwp_tend : Tendsto (fun p ↦ (wStar p, p)) (𝓝 p₀) (𝓝 (w₀, p₀)) :=
    hw_tend.prodMk_nhds tendsto_id
  have hfull_tend : Tendsto (fun p ↦ (wStar p, muStar p, lamStar p, p))
      (𝓝 p₀) (𝓝 (w₀, μ₀, lam₀, p₀)) :=
    hw_tend.prodMk_nhds ((hmu_p₀ ▸ hmu_cd.continuousAt.tendsto).prodMk_nhds
      ((hlam_p₀ ▸ hlam_cd.continuousAt.tendsto).prodMk_nhds tendsto_id))
  have hinact_pos : ∀ᶠ p in 𝓝 p₀,
      ∀ j : ιIneq, j ∉ (Q.atParam p₀).activeSet w₀ → 0 < Q.ineqCon j (wStar p, p) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hc : Tendsto (fun p ↦ Q.ineqCon j (wStar p, p)) (𝓝 p₀) (𝓝 (Q.ineqCon j (w₀, p₀))) :=
          (hIneq j).continuousAt.tendsto.comp hwp_tend
        filter_upwards [hc.eventually (Ioi_mem_nhds (hkkt.1.ineqCon_pos_of_not_mem_activeSet hj))]
          with p hp _ using hp
  have hact_pos : ∀ᶠ p in 𝓝 p₀, ∀ a : A, 0 < (zStar p).2.2 a :=
    Filter.eventually_all.2 fun a ↦ by
      have ha_cont : ContinuousAt (fun z : Z ↦ z.2.2 a) z₀ :=
        ((continuous_apply a).comp (continuous_snd.comp continuous_snd)).continuousAt
      exact (ha_cont.tendsto.comp (hzStar_p₀ ▸ hz_cd.continuousAt.tendsto)).eventually
        (Ioi_mem_nhds (hstrict.pos a.property))
  have hcd2_ev : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 2 Q.obj (wStar p, p) ∧
      (∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (wStar p, p)) ∧
      (∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (wStar p, p)) :=
    hwp_tend.eventually <| (hf.eventually (by norm_num)).and
      ((Filter.eventually_all.2 fun i ↦ (hEq i).eventually (by norm_num)).and
        (Filter.eventually_all.2 fun j ↦ (hIneq j).eventually (by norm_num)))
  have hlicq_ev := hwp_tend.eventually <| Q.eventually_hasLICQ_joint_of_contDiffAt hlicq
    (fun i ↦ (hEq i).of_le one_le_two) (fun j ↦ (hIneq j).of_le one_le_two)
  have hssosc_ev := hfull_tend.eventually <|
    Q.eventually_hasSSOSC_joint_of_activeSet_superset hf hEq hIneq hssosc
  have hU_ev : ∀ᶠ p in 𝓝 p₀, p ∈ U₁ ∧ wStar p ∈ V ∧ DifferentiableAt ℝ wStar p ∧
      DifferentiableAt ℝ muStar p ∧ DifferentiableAt ℝ lamStar p ∧
      Q.activeKKTMap Subtype.val (zStar p, p) = 0 ∧
      (∀ j : ιIneq, j ∉ (Q.atParam p₀).activeSet w₀ → 0 < Q.ineqCon j (wStar p, p)) ∧
      (∀ a : A, 0 < (zStar p).2.2 a) ∧ (Q.atParam p).HasLICQ (wStar p) ∧
      ((Q.atParam p₀).activeSet w₀ ⊆ (Q.atParam p).activeSet (wStar p) →
        (Q.atParam p).HasSSOSC (wStar p) (muStar p) (lamStar p)) ∧
      ContDiffAt ℝ 2 Q.obj (wStar p, p) ∧ (∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (wStar p, p)) ∧
      (∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (wStar p, p)) := by
    filter_upwards [hU₁, hw_tend.eventually (hV_open.mem_nhds hw₀_V),
      (hw_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero,
      (hmu_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero,
      (hlam_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero,
      hsol_ev, hinact_pos, hact_pos, hlicq_ev, hssosc_ev, hcd2_ev] with p h1 h2 h3 h4 h5 h6 h7 h8 h9
        h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.1, h11.2.1, h11.2.2⟩
  obtain ⟨U, hU_sub, hU_open, hp₀_U⟩ := mem_nhds_iff.1 hU_ev
  have hw_fd : HasFDerivAt wStar (fderiv ℝ wStar p₀) p₀ :=
    (hw_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hmu_fd : HasFDerivAt muStar (fderiv ℝ muStar p₀) p₀ :=
    (hmu_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hlam_fd : HasFDerivAt lamStar (fderiv ℝ lamStar p₀) p₀ :=
    (hlam_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hEnv : HasFDerivAt (fun p ↦ Q.obj (wStar p, p))
      (fderiv ℝ (fun p ↦ (Q.atParam p).lagrangian w₀ μ₀ lam₀) p₀) p₀ :=
    Q.hasFDerivAt_obj_envelope hf hEq hIneq hkkt hw_p₀ hw_fd
      (hsol_ev.mono fun p hp i ↦ by
        rw [activeKKTMap_apply] at hp; exact congr_fun (congr_arg (fun w ↦ w.2.1) hp) i)
      (hsol_ev.mono fun p hp j hj ↦ by
        rw [activeKKTMap_apply] at hp; exact congr_fun (congr_arg (fun w ↦ w.2.2) hp) ⟨j, hj⟩)
  refine ⟨wStar, muStar, lamStar, U, V, hU_open, hp₀_U, hV_open, hw₀_V,
    (Q.atParam p₀).isIsolatedLocalMinOn_of_ssosc (contDiffAt_partial_w hf)
      (fun i ↦ contDiffAt_partial_w (hEq i)) (fun j ↦ contDiffAt_partial_w (hIneq j))
      hlicq hkkt hstrict hssosc,
    fun _ _ h ↦ h.unique_multipliers_of_hasLICQ hlicq hkkt, hw_p₀, hmu_p₀, hlam_p₀,
    fun p hp ↦ (hU_sub hp).2.2.1.differentiableWithinAt,
    fun p hp ↦ (hU_sub hp).2.2.2.1.differentiableWithinAt,
    fun p hp ↦ (hU_sub hp).2.2.2.2.1.differentiableWithinAt,
    hw_fd, hmu_fd, hlam_fd, fun p hp ↦ ?_, ?_,
    Q.kkt_sensitivity_deriv_system hf hEq hIneq hkkt
      (fun v a ↦ by dsimp [ext]; simp [a.property]) (fun v j hj ↦ by dsimp [ext]; simp [hj])
      hzStar_p₀ (hz_cd.differentiableAt one_ne_zero) hsol_ev, hEnv⟩
  · obtain ⟨hpU₁, hwV, _, _, _, hsol_p, hinact, hactp, hlicqp, hssoscp_imp,
      hf2p, hEq2p, hIneq2p⟩ := hU_sub hp
    rw [activeKKTMap_apply] at hsol_p
    have hact_eq : (Q.atParam p).activeSet (wStar p) = (Q.atParam p₀).activeSet w₀ := by
      ext j; rw [NonlinearProgram.mem_activeSet_iff, atParam_ineqCon]
      exact ⟨fun hj0 ↦ by_contra fun hj_not ↦ absurd hj0 (hinact j hj_not).ne',
        fun hj ↦ congr_fun (congr_arg (fun w ↦ w.2.2) hsol_p) ⟨j, hj⟩⟩
    have hlam_off : ∀ j, j ∉ (Q.atParam p₀).activeSet w₀ → lamStar p j = 0 := fun j hj ↦ by
      dsimp only [lamStar, ext]; exact dite_eq_right hj
    have hkkt_p : (Q.atParam p).IsKKTPoint (wStar p) (muStar p) (lamStar p) := by
      refine ((Q.atParam p).isKKTPoint_iff _ _ _).2 ⟨((Q.atParam p).isFeasible_iff _).2
        ⟨fun i ↦ congr_fun (congr_arg (fun w ↦ w.2.1) hsol_p) i, fun j ↦ ?_⟩,
        fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀
        · rw [atParam_ineqCon, show Q.ineqCon j (wStar p, p) = 0 from
            congr_fun (congr_arg (fun w ↦ w.2.2) hsol_p) ⟨j, hj⟩]
        · rw [atParam_ineqCon]; exact (hinact j hj).le
      · dsimp [lamStar, ext]; by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀
        · simp [hj, (hactp ⟨j, hj⟩).le]
        · simp [hj]
      · by_cases hj : j ∈ (Q.atParam p₀).activeSet w₀
        · rw [atParam_ineqCon, show Q.ineqCon j (wStar p, p) = 0 from
            congr_fun (congr_arg (fun w ↦ w.2.2) hsol_p) ⟨j, hj⟩, mul_zero]
        · rw [hlam_off j hj, zero_mul]
      · have hsum_lam : ∑ a : A, (zStar p).2.2 a • fderiv ℝ ((Q.atParam p).ineqCon a.val)
          (wStar p) =
            ∑ j : ιIneq, lamStar p j • fderiv ℝ ((Q.atParam p).ineqCon j) (wStar p) := by
          rw [← sum_subtype_eq_sum_all ((Q.atParam p₀).activeSet w₀) (lamStar p)
            (fun j ↦ fderiv ℝ ((Q.atParam p).ineqCon j) (wStar p)) hlam_off]
          exact Finset.sum_congr rfl fun a _ ↦ by dsimp [lamStar, ext]; simp [a.property]
        have hstat := congr_arg Prod.fst hsol_p; rw [hsum_lam] at hstat; exact hstat
    have hsc_p : (Q.atParam p).HasStrictComplementarity (wStar p) (lamStar p) := fun j hj ↦ by
      rw [hact_eq] at hj; dsimp [lamStar, ext]; simpa [hj] using hactp ⟨j, hj⟩
    have hssosc_p := hssoscp_imp hact_eq.symm.subset
    have hisol_p := (Q.atParam p).isIsolatedLocalMinOn_of_ssosc (contDiffAt_partial_w hf2p)
      (fun i ↦ contDiffAt_partial_w (hEq2p i)) (fun j ↦ contDiffAt_partial_w (hIneq2p j))
      hlicqp hkkt_p hsc_p hssosc_p
    exact ⟨hwV, hact_eq, hlam_off, hkkt_p, hlicqp, hsc_p, hssosc_p, hisol_p,
      fun w hwV' μ lam hk ↦ huniq_kkt p hpU₁ w (hV_sub hwV') μ lam hk⟩
  · obtain ⟨Lw, _, hbw⟩ := exists_norm_sub_le_linear_of_hasFDerivAt hw_fd
    obtain ⟨Lmu, _, hbmu⟩ := exists_norm_sub_le_linear_of_hasFDerivAt hmu_fd
    obtain ⟨Llam, _, hblam⟩ := exists_norm_sub_le_linear_of_hasFDerivAt hlam_fd
    obtain ⟨Lv, hLv, hbv⟩ := exists_norm_sub_le_linear_of_hasFDerivAt hEnv
    have hall : ∀ᶠ p in 𝓝 p₀,
        ‖wStar p - w₀‖ + ‖muStar p - μ₀‖ + ‖lamStar p - lam₀‖ ≤ (Lw + Lmu + Llam) * ‖p - p₀‖ ∧
        |Q.obj (wStar p, p) - Q.obj (w₀, p₀)| ≤ Lv * ‖p - p₀‖ := by
      filter_upwards [hbw, hbmu, hblam, hbv] with p h1 h2 h3 h4
      rw [hw_p₀] at h1 h4; rw [hmu_p₀] at h2; rw [hlam_p₀] at h3
      exact ⟨by linarith, by simpa [Real.norm_eq_abs] using h4⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
    exact ⟨Lw + Lmu + Llam, by linarith, Lv, hLv, δ, hδ, fun p hp ↦ hball hp⟩

end MainTheorem

end ParametricNonlinearProgram

/-! ### 2. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma diffAt_slice {g : R2 × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (p : ℝ) (y : R2) :
    DifferentiableAt ℝ (fun z ↦ g (z, p)) y :=
  (hg.contDiffAt.comp y (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)

private lemma hasFDerivAt_coord_sq_fin2 (i : Fin 2) (w : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * w i) • proj2 i) w := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

private lemma single_coord0_hasLICQ (Q : ParametricNonlinearProgram R2 ℝ Empty (Fin 1))
    (hcon : ∀ p w, Q.ineqCon 0 (w, p) = w 0 - p) (p : ℝ) (w : R2) :
    (Q.atParam p).HasLICQ w := by
  rw [(Q.atParam p).hasLICQ_iff_forall_sum_eq_zero w]; intro μ lam _ hsum
  have hd : fderiv ℝ (fun y : R2 ↦ y 0 - p) w = proj2 0 :=
    ((proj2 0).hasFDerivAt.sub_const p).fderiv
  have heq : (fun y : R2 ↦ (Q.atParam p).ineqCon 0 y) = fun y : R2 ↦ y 0 - p :=
    funext fun y ↦ hcon p y
  have hsum' : lam 0 • proj2 0 = 0 := by simpa [heq, hd] using hsum
  have h0 : lam 0 = 0 := by
    simpa using congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single 0 (1 : ℝ))) hsum'
  exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact h0⟩

/-- **Positive KKT sensitivity witness on `EuclideanSpace ℝ (Fin 2)`**:
$\min \{ w_0 + w_1^2 \mid w_0 \ge p \}$ at $p_0 = 1$, $w_0 = (1, 0)$, $\lambda_0 = 1$ satisfies
joint $C^2$ regularity, LICQ, KKT, strict complementarity, and SSOSC. Near $p_0 = 1$, the unique
KKT solution branch is $w^*(p) = (p, 0)$ with $\lambda^*(p) = 1$, verifying
$\mathrm{D}w^*(1) = (1, 0)$ and envelope optimal-value derivative $1$. -/
theorem exists_parametric_kkt_sensitivity_witness_fin2 :
    ∃ (Q : ParametricNonlinearProgram (EuclideanSpace ℝ (Fin 2)) ℝ Empty (Fin 1))
      (w₀ : EuclideanSpace ℝ (Fin 2)) (p₀ : ℝ) (lam₀ : Fin 1 → ℝ),
      ContDiff ℝ 2 Q.obj ∧ (∀ j, ContDiff ℝ 2 (Q.ineqCon j)) ∧
      (Q.atParam p₀).HasLICQ w₀ ∧ (Q.atParam p₀).IsKKTPoint w₀ isEmptyElim lam₀ ∧
      (Q.atParam p₀).HasStrictComplementarity w₀ lam₀ ∧
      (Q.atParam p₀).HasSSOSC w₀ isEmptyElim lam₀ ∧
      ∃ (wStar : ℝ → EuclideanSpace ℝ (Fin 2)) (lamStar : ℝ → Fin 1 → ℝ) (U : Set ℝ),
        IsOpen U ∧ p₀ ∈ U ∧
        (∀ p ∈ U, wStar p = WithLp.toLp 2 ![p, 0] ∧ lamStar p = (fun _ ↦ 1) ∧
          (Q.atParam p).IsKKTPoint (wStar p) isEmptyElim (lamStar p)) ∧
        HasDerivAt wStar (WithLp.toLp 2 ![1, 0]) p₀ ∧
        HasDerivAt (fun p ↦ Q.obj (wStar p, p)) 1 p₀ := by
  let Q : ParametricNonlinearProgram R2 ℝ Empty (Fin 1) :=
    ⟨fun wp ↦ wp.1 0 + (wp.1 1) ^ 2, isEmptyElim, fun _ wp ↦ wp.1 0 - wp.2⟩
  let w₀ : R2 := WithLp.toLp 2 ![1, 0]
  let p₀ : ℝ := 1
  let lam₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hobj_cd : ContDiff ℝ 2 Q.obj :=
    ((proj2 0).comp (ContinuousLinearMap.fst ℝ R2 ℝ)).contDiff.add
      (((proj2 1).comp (ContinuousLinearMap.fst ℝ R2 ℝ)).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (Q.ineqCon j) := fun j ↦ by
    fin_cases j; exact ((proj2 0).comp (ContinuousLinearMap.fst ℝ R2 ℝ)).contDiff.sub contDiff_snd
  have hlicq : (Q.atParam p₀).HasLICQ w₀ := single_coord0_hasLICQ Q (fun _ _ ↦ rfl) p₀ w₀
  have hf_d : ∀ p (w : R2), fderiv ℝ ((Q.atParam p).obj) w = proj2 0 + (2 * w 1) • proj2 1 :=
    fun p w ↦ (((proj2 0).hasFDerivAt).fun_add (hasFDerivAt_coord_sq_fin2 1 w)).fderiv
  have hg_d : ∀ p (w : R2), fderiv ℝ ((Q.atParam p).ineqCon 0) w = proj2 0 :=
    fun p w ↦ ((proj2 0).hasFDerivAt.sub_const p).fderiv
  have hkkt_all : ∀ p : ℝ, (Q.atParam p).IsKKTPoint (WithLp.toLp 2 ![p, 0]) isEmptyElim lam₀ :=
    fun p ↦ ((Q.atParam p).isKKTPoint_iff _ _ _).2
      ⟨((Q.atParam p).isFeasible_iff _).2 ⟨isEmptyElim, fun j ↦ by
        fin_cases j; change p - p ≥ 0; linarith⟩,
      fun _ ↦ zero_le_one, fun j ↦ by fin_cases j; change 1 * (p - p) = 0; ring,
      by simp [hf_d, hg_d, lam₀]⟩
  have hkkt₀ : (Q.atParam p₀).IsKKTPoint w₀ isEmptyElim lam₀ := hkkt_all p₀
  have hsc₀ : (Q.atParam p₀).HasStrictComplementarity w₀ lam₀ := fun _ _ ↦ zero_lt_one
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ (Q.atParam p₀).lagrangian z isEmptyElim lam₀) y) =
      fun y : R2 ↦ (2 * y 1) • proj2 1 := by
    ext y v
    rw [(Q.atParam p₀).fderiv_lagrangian isEmptyElim lam₀ (diffAt_slice hobj_cd p₀ y)
      isEmptyElim fun j ↦ diffAt_slice (hineq_cd j) p₀ y]
    simp [hf_d, hg_d, lam₀]
  have hL2 : (Q.atParam p₀).lagrangianSecondDeriv w₀ isEmptyElim lam₀ =
      ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
    rw [(Q.atParam p₀).lagrangianSecondDeriv_def, hL_d]
    exact (((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 1)).fderiv
  have hssosc₀ : (Q.atParam p₀).HasSSOSC w₀ isEmptyElim lam₀ := fun q hq hne ↦ by
    have hact0 : (0 : Fin 1) ∈ (Q.atParam p₀).activeSet w₀ := by
      rw [NonlinearProgram.mem_activeSet_iff]; change (1 : ℝ) - 1 = 0; ring
    have hq0 : q 0 = 0 := by
      simpa [hg_d] using ((Q.atParam p₀).mem_activeKernel_iff.1 hq).2 0 hact0
    have hq1 : q 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> [exact hq0; exact h1])
    rw [hL2]
    have hv : (((2 : ℝ) • proj2 1).smulRight (proj2 1)) q q = 2 * (q 1) ^ 2 := by
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      dsimp [proj2, EuclideanSpace.proj]; ring
    rw [hv]; exact mul_pos two_pos (sq_pos_of_ne_zero hq1)
  obtain ⟨wStar, _, lamStar, U, V, hU_open, hp₀_U, hV_open, hw₀_V,
      _, _, _, _, _, _, _, _, _, _, _, hp_prop, _, _, _⟩ :=
    Q.exists_kkt_sensitivity_of_licq_ssosc_sc hobj_cd.contDiffAt isEmptyElim
      (fun j ↦ (hineq_cd j).contDiffAt) hlicq hkkt₀ hsc₀ hssosc₀
  let cand : ℝ → R2 := fun p ↦ WithLp.toLp 2 ![p, 0]
  have hcand_eq : cand = fun p : ℝ ↦ p • WithLp.toLp 2 ![1, 0] := by
    ext p i; fin_cases i <;> simp [cand]
  have hcand_cont : Continuous cand := by rw [hcand_eq]; exact continuous_id.smul continuous_const
  have hev_V : ∀ᶠ p in 𝓝 p₀, cand p ∈ V :=
    hcand_cont.continuousAt.tendsto.eventually (by simpa [cand, w₀] using hV_open.mem_nhds hw₀_V)
  obtain ⟨U', hU'_sub, hU'_open, hp₀_U'⟩ :=
    mem_nhds_iff.1 (Filter.Eventually.and (hU_open.mem_nhds hp₀_U) hev_V)
  have hmatch : ∀ p ∈ U', wStar p = cand p ∧ lamStar p = (fun _ ↦ 1) := fun p hp ↦ by
    have h1 := (hp_prop p (hU'_sub hp).1).2.2.2.2.2.2.2.2 (cand p) (hU'_sub hp).2
      isEmptyElim lam₀ (hkkt_all p)
    exact ⟨h1.1.symm, h1.2.2.symm⟩
  have hw_deriv : HasDerivAt wStar (WithLp.toLp 2 ![1, 0]) p₀ :=
    (by rw [hcand_eq]; simpa using (hasDerivAt_id p₀).smul_const (WithLp.toLp 2 ![1, 0] : R2) :
      HasDerivAt cand _ p₀).congr_of_eventuallyEq <|
      Eventually.mono (hU'_open.mem_nhds hp₀_U') fun p hp ↦ (hmatch p hp).1
  have hv_deriv : HasDerivAt (fun p ↦ Q.obj (wStar p, p)) 1 p₀ :=
    (hasDerivAt_id p₀).congr_of_eventuallyEq <|
      Eventually.mono (hU'_open.mem_nhds hp₀_U') fun p hp ↦ by
        dsimp only; rw [(hmatch p hp).1]; change p + (0 : ℝ) ^ 2 = p; ring
  exact ⟨Q, w₀, p₀, lam₀, hobj_cd, hineq_cd, hlicq, hkkt₀, hsc₀, hssosc₀, wStar, lamStar, U',
    hU'_open, hp₀_U', fun p hp ↦
      ⟨(hmatch p hp).1, (hmatch p hp).2, (hp_prop p (hU'_sub hp).1).2.2.2.1⟩, hw_deriv, hv_deriv⟩

/-- **Sharpness counterexample without strict complementarity on `EuclideanSpace ℝ (Fin 2)`**:
$\min \{ w_0^2 + w_1^2 \mid w_0 \ge p \}$ at $p_0 = 0$, $w_0 = (0, 0)$, $\lambda_0 = 0$ satisfies
joint $C^2$ regularity, LICQ, KKT, and SSOSC, while strict complementarity fails. For every
$p \in \mathbb{R}$, $w^*(p) = (\max p\, 0, 0)$ is the unique KKT primal point and global minimizer,
yet $w^*$ is not differentiable at $0$ and the active set changes for every $p < 0$. -/
theorem exists_parametric_kkt_nondiff_without_strict_compl_fin2 :
    ∃ (Q : ParametricNonlinearProgram (EuclideanSpace ℝ (Fin 2)) ℝ Empty (Fin 1))
      (w₀ : EuclideanSpace ℝ (Fin 2)) (p₀ : ℝ) (lam₀ : Fin 1 → ℝ),
      ContDiff ℝ 2 Q.obj ∧ (∀ j, ContDiff ℝ 2 (Q.ineqCon j)) ∧
      (0 : Fin 1) ∈ (Q.atParam p₀).activeSet w₀ ∧
      (Q.atParam p₀).HasLICQ w₀ ∧ (Q.atParam p₀).IsKKTPoint w₀ isEmptyElim lam₀ ∧
      (Q.atParam p₀).HasSSOSC w₀ isEmptyElim lam₀ ∧
      ¬ (Q.atParam p₀).HasStrictComplementarity w₀ lam₀ ∧
      let wStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![max p 0, 0]
      (∀ p : ℝ,
        (∃ lam, (Q.atParam p).IsKKTPoint (wStar p) isEmptyElim lam) ∧
        IsMinOn (Q.atParam p).obj (Q.atParam p).feasibleSet (wStar p) ∧
        (∀ w μ lam, (Q.atParam p).IsKKTPoint w μ lam → w = wStar p)) ∧
      ¬ DifferentiableAt ℝ wStar p₀ ∧
      (∀ p < p₀, (Q.atParam p).activeSet (wStar p) ≠ (Q.atParam p₀).activeSet w₀) := by
  let Q : ParametricNonlinearProgram R2 ℝ Empty (Fin 1) :=
    ⟨fun wp ↦ (wp.1 0) ^ 2 + (wp.1 1) ^ 2, isEmptyElim, fun _ wp ↦ wp.1 0 - wp.2⟩
  let w₀ : R2 := 0; let p₀ : ℝ := 0; let lam₀ : Fin 1 → ℝ := 0
  let wStar : ℝ → R2 := fun p ↦ WithLp.toLp 2 ![max p 0, 0]
  have hobj_cd : ContDiff ℝ 2 Q.obj :=
    (((proj2 0).comp (ContinuousLinearMap.fst ℝ R2 ℝ)).contDiff.pow 2).add
      (((proj2 1).comp (ContinuousLinearMap.fst ℝ R2 ℝ)).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (Q.ineqCon j) := fun j ↦ by
    fin_cases j; exact ((proj2 0).comp (ContinuousLinearMap.fst ℝ R2 ℝ)).contDiff.sub contDiff_snd
  have hact₀ : (0 : Fin 1) ∈ (Q.atParam p₀).activeSet w₀ := by
    rw [NonlinearProgram.mem_activeSet_iff]; simp [Q, w₀, p₀]
  have hlicq₀ : (Q.atParam p₀).HasLICQ w₀ := single_coord0_hasLICQ Q (fun _ _ ↦ rfl) p₀ w₀
  have hf_d : ∀ p (w : R2), fderiv ℝ ((Q.atParam p).obj) w =
      (2 * w 0) • proj2 0 + (2 * w 1) • proj2 1 := fun p w ↦
    ((hasFDerivAt_coord_sq_fin2 0 w).fun_add (hasFDerivAt_coord_sq_fin2 1 w)).fderiv
  have hg_d : ∀ p (w : R2), fderiv ℝ ((Q.atParam p).ineqCon 0) w = proj2 0 :=
    fun p w ↦ ((proj2 0).hasFDerivAt.sub_const p).fderiv
  have hkkt₀ : (Q.atParam p₀).IsKKTPoint w₀ isEmptyElim lam₀ :=
    ((Q.atParam p₀).isKKTPoint_iff _ _ _).2
      ⟨((Q.atParam p₀).isFeasible_iff _).2 ⟨isEmptyElim, fun _ ↦ by simp [Q, w₀, p₀]⟩,
      fun _ ↦ le_rfl, fun _ ↦ by simp [lam₀], by simp [hf_d, w₀, lam₀]⟩
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ (Q.atParam p₀).lagrangian z isEmptyElim lam₀) y) =
      fun y : R2 ↦ (2 * y 0) • proj2 0 + (2 * y 1) • proj2 1 := by
    ext y v
    rw [(Q.atParam p₀).fderiv_lagrangian isEmptyElim lam₀ (diffAt_slice hobj_cd p₀ y)
      isEmptyElim fun j ↦ diffAt_slice (hineq_cd j) p₀ y]
    simp [hf_d, lam₀]
  have hL2 : (Q.atParam p₀).lagrangianSecondDeriv w₀ isEmptyElim lam₀ =
      ((2 : ℝ) • proj2 0).smulRight (proj2 0) + ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
    rw [(Q.atParam p₀).lagrangianSecondDeriv_def, hL_d]
    exact ((((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 0)).fun_add
      (((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 1))).fderiv
  have hssosc₀ : (Q.atParam p₀).HasSSOSC w₀ isEmptyElim lam₀ := fun q _ hne ↦ by
    rw [hL2]
    have hv : (((2 : ℝ) • proj2 0).smulRight (proj2 0) +
        ((2 : ℝ) • proj2 1).smulRight (proj2 1)) q q = 2 * (q 0) ^ 2 + 2 * (q 1) ^ 2 := by
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      dsimp [proj2, EuclideanSpace.proj]; ring
    rw [hv]
    have hq01 : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact hne (by ext i; fin_cases i <;> [exact hnot.1; exact hnot.2])
    rcases hq01 with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (q 1)]
    · linarith [sq_nonneg (q 0), sq_pos_of_ne_zero h1]
  have hnot_sc : ¬ (Q.atParam p₀).HasStrictComplementarity w₀ lam₀ :=
    fun hsc ↦ lt_irrefl (0 : ℝ) (hsc 0 hact₀)
  have hall_p : ∀ p : ℝ,
      (∃ lam, (Q.atParam p).IsKKTPoint (wStar p) isEmptyElim lam) ∧
      IsMinOn (Q.atParam p).obj (Q.atParam p).feasibleSet (wStar p) ∧
      (∀ w μ lam, (Q.atParam p).IsKKTPoint w μ lam → w = wStar p) := fun p ↦ by
    refine ⟨⟨fun _ ↦ 2 * max p 0, ((Q.atParam p).isKKTPoint_iff _ _ _).2 ?_⟩, fun y hy ↦ ?_,
      fun w μ lam hk ↦ ?_⟩
    · refine ⟨((Q.atParam p).isFeasible_iff _).2 ⟨isEmptyElim, fun j ↦ ?_⟩,
        fun _ ↦ mul_nonneg two_pos.le (le_max_right p 0), fun j ↦ ?_, ?_⟩
      · fin_cases j; change 0 ≤ max p 0 - p; linarith [le_max_left p 0]
      · fin_cases j; change 2 * max p 0 * (max p 0 - p) = 0
        rcases le_total p 0 with hp | hp <;> simp [hp]
      · rw [hf_d]; ext v; simp [hg_d, wStar]
    · have hy0 : p ≤ y 0 := by
        have h := (((Q.atParam p).isFeasible_iff y).1 ((Q.atParam p).mem_feasibleSet_iff.1 hy)).2 0
        change 0 ≤ y 0 - p at h; linarith
      change (max p 0) ^ 2 + (0 : ℝ) ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2
      rcases le_total p 0 with hp | hp
      · rw [max_eq_right hp]; linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      · rw [max_eq_left hp]; nlinarith [sq_nonneg (y 1)]
    · have hst := hk.stationarity; rw [hf_d] at hst
      have hw1 : w 1 = 0 := by
        simpa [hg_d] using
          congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single 1 (1 : ℝ))) hst
      have hw0_eq : 2 * w 0 - lam 0 = 0 := by
        simpa [hg_d] using
          congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single 0 (1 : ℝ))) hst
      have hfeas := ((Q.atParam p).isFeasible_iff w).1 (((Q.atParam p).isKKTPoint_iff _ _ _).1 hk).1
      have hge : p ≤ w 0 := by have h := hfeas.2 0; change 0 ≤ w 0 - p at h; linarith
      have hlam_nn : 0 ≤ lam 0 := (((Q.atParam p).isKKTPoint_iff _ _ _).1 hk).2.1 0
      have hcomp : lam 0 * (w 0 - p) = 0 := hk.compl_slackness 0
      have hw0 : w 0 = max p 0 := by
        have hpos_imp : 0 < w 0 → w 0 = p := fun hpos ↦ by
          linarith [(mul_eq_zero.1 hcomp).resolve_left (by linarith : lam 0 ≠ 0)]
        rcases le_or_gt p 0 with hp | hp
        · rw [max_eq_right hp]
          exact le_antisymm (not_lt.1 fun hpos ↦ by linarith [hpos_imp hpos]) (by linarith)
        · rw [max_eq_left hp.le]; exact hpos_imp (lt_of_lt_of_le hp hge)
      ext i; fin_cases i <;> [exact hw0; exact hw1]
  have hnot_diff : ¬ DifferentiableAt ℝ wStar p₀ := fun hdiff ↦ by
    have hderiv : HasDerivAt (fun p : ℝ ↦ max p 0) (deriv (fun p : ℝ ↦ max p 0) 0) 0 :=
      ((proj2 0).differentiableAt.comp 0 hdiff).hasDerivAt
    have hsl := hasDerivAt_iff_tendsto_slope.1 hderiv
    have hr1 : deriv (fun p : ℝ ↦ max p 0) 0 = 1 := tendsto_nhds_unique
      (hsl.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ)))
      (tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) ↦ by
        simp [slope_def_field, max_eq_left ht.le, ht.ne'])
    have hl0 : deriv (fun p : ℝ ↦ max p 0) 0 = 0 := tendsto_nhds_unique
      (hsl.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_lt ht : Iio (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ)))
      (tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t (ht : t < (0 : ℝ)) ↦ by
        simp [slope_def_field, max_eq_right ht.le])
    linarith
  refine ⟨Q, w₀, p₀, lam₀, hobj_cd, hineq_cd, hact₀, hlicq₀, hkkt₀, hssosc₀, hnot_sc,
    hall_p, hnot_diff, fun p hp hset ↦ ?_⟩
  have hmem : (0 : Fin 1) ∈ (Q.atParam p).activeSet (wStar p) := hset ▸ hact₀
  rw [NonlinearProgram.mem_activeSet_iff] at hmem; change max p 0 - p = 0 at hmem
  rw [max_eq_right hp.le] at hmem; linarith

end Witnesses
end Optimization
