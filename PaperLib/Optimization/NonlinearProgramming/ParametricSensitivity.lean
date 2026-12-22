module

public import PaperLib.Optimization.NonlinearProgramming.Sensitivity
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Parametric Nonlinear Programming Sensitivity and Envelope Theorem

Smooth parametric sensitivity theory (Fiacco 1976, Theorem 2.1) and optimal-value envelope
differentiability (Bertsekas 2014, Proposition 1.28) for equality-constrained nonlinear programs
$\min \{ f(\theta, x) \mid h_i(\theta, x) = 0 \}$ parameterized by $\theta \in \Theta$:

1. **Implicit KKT solution branch, stability, and uniform local optimality** (Fiacco 1976):
   if $f$ and each $h_i$ are jointly $C^2$ at $(\theta_0, x_0)$ and $(x_0, \mu_0)$ satisfies KKT,
   LICQ, and SSOSC at $\theta_0$, then on a neighborhood of $\theta_0$ there exist unique $C^1$
   primal-dual branches $(\hat x(\theta), \hat\mu(\theta))$ solving the KKT system, retaining
   LICQ and SSOSC, and achieving uniform strict local optimality on a ball around $x_0$.
2. **Envelope theorem for the parametric optimal value** (Bertsekas 2014):
   Fr\'echet differentiability of $\theta \mapsto f(\theta, \hat x(\theta))$ via the Lagrangian
   derivative formula and its right-hand-side / linear-tilt specialization.
3. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
   a perturbed unit-circle quadratic problem illustrating the explicit $C^1$ branch and envelope
   derivative, together with sharpness counterexamples dropping LICQ or SSOSC.

## Main declarations

- `Optimization.exists_parametric_contDiff_localMinOn_of_licq_ssosc`:
  Fiacco's parametric $C^1$ local-minimizer and multiplier sensitivity theorem under LICQ + SSOSC.
- `Optimization.hasFDerivAt_parametricOptimalValue`,
  `Optimization.hasFDerivAt_parametricOptimalValue_of_contDiffAt`,
  `Optimization.hasFDerivAt_rhs_parametricOptimalValue`,
  `Optimization.hasFDerivAt_rhs_parametricOptimalValue_p`,
  `Optimization.hasFDerivAt_rhs_parametricOptimalValue_d`:
  envelope theorem and right-hand-side / linear-tilt specializations.
- `Optimization.exists_parametric_unit_circle_sensitivity_fin2`,
  `Optimization.exists_parametric_no_licq_no_feasible_and_nonunique_fin2`,
  `Optimization.exists_parametric_no_ssosc_nondiff_kkt_fin2`:
  concrete `EuclideanSpace ℝ (Fin 2)` positive and sharpness witnesses.

## References

* Anirudh Subramanyam, Youngdae Kim, Michel Schanen, François Pacaud, Mihai Anitescu, *A
  Globally Convergent Distributed Jacobi Scheme for Block-Structured Nonconvex Constrained
  Optimization Problems*, arXiv:2112.09027 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff

namespace Optimization

noncomputable section

/-! ### 1. Smoothness, Second-Order MVT, and Implicit KKT Linearization Helpers -/

section CalculusHelpers

private lemma contDiffAt_param_fderiv {Θ E F : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Θ → E → F} {θ₀ : Θ} {x₀ : E} {m n : ℕ∞ω}
    (hg : ContDiffAt ℝ n (Function.uncurry g) (θ₀, x₀)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : Θ × E ↦ fderiv ℝ (g q.1) q.2) (θ₀, x₀) := by
  let g' : (Θ × E) → E → F := fun q y ↦ g q.1 y
  have hg' : ContDiffAt ℝ n (Function.uncurry g') ((θ₀, x₀), x₀) := by
    change ContDiffAt ℝ n (Function.uncurry g ∘ fun p : (Θ × E) × E ↦ (p.1.1, p.2)) ((θ₀, x₀), x₀)
    exact hg.comp ((θ₀, x₀), x₀)
      (((ContinuousLinearMap.fst ℝ Θ E).comp (ContinuousLinearMap.fst ℝ (Θ × E) E)).prod
        (ContinuousLinearMap.snd ℝ (Θ × E) E)).contDiff.contDiffAt
  exact ContDiffAt.fderiv hg' contDiffAt_snd hmn

private lemma continuousAt_param_fderiv {Θ E F : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Θ → E → F} {θ₀ : Θ} {x₀ : E}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (θ₀, x₀)) :
    ContinuousAt (fun q : Θ × E ↦ fderiv ℝ (g q.1) q.2) (θ₀, x₀) :=
  (contDiffAt_param_fderiv hg (by norm_num : (0 : ℕ∞ω) + 1 ≤ 2)).continuousAt

private lemma continuousAt_param_sndFDeriv {Θ E F : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Θ → E → F} {θ₀ : Θ} {x₀ : E}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (θ₀, x₀)) :
    ContinuousAt (fun q : Θ × E ↦ fderiv ℝ (fderiv ℝ (g q.1)) q.2) (θ₀, x₀) := by
  have h1 : ContDiffAt ℝ 1 (fun q : Θ × E ↦ fderiv ℝ (g q.1) q.2) (θ₀, x₀) :=
    contDiffAt_param_fderiv hg (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  exact (contDiffAt_param_fderiv (g := fun θ y ↦ fderiv ℝ (g θ) y) h1
    (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt

private lemma contDiffAt_slice_of_joint {Θ E F : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Θ → E → F) {θ : Θ} {x : E} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n (Function.uncurry g) (θ, x)) :
    ContDiffAt ℝ n (g θ) x := by
  change ContDiffAt ℝ n (Function.uncurry g ∘ fun y : E ↦ (θ, y)) x
  exact hg.comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma second_order_lagrange_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {a b : E}
    (hdiff1 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ h (a + t • (b - a)))
    (hdiff2 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fderiv ℝ h) (a + t • (b - a)))
    (ha : fderiv ℝ h a = 0) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      h b - h a = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) (a + c • (b - a)) (b - a) (b - a) := by
  let v := b - a
  let ψ : ℝ → ℝ := fun t ↦ h (a + t • v)
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ h (a + t • v) v
  let ψ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ h) (a + t • v) v v
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a + s • v) v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add a
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦
    (hdiff1 t ht).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hψ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := fun t ht ↦ by
    let ev : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    exact (ev.hasFDerivAt.comp (a + t • v) (hdiff2 t ht).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hsq : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1
    · ext s; ring
    · ring
  obtain ⟨s₁, hs₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ ψ' zero_lt_one
    (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ t (Ioo_subset_Icc_self ht)) (fun s : ℝ ↦ s ^ 2 / 2) id (by fun_prop) hsq
  have hs₁_sub : Icc (0 : ℝ) s₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs₁.2.le
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hs₁.1
    (fun t ht ↦ (hψ' t (hs₁_sub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ' t (hs₁_sub (Ioo_subset_Icc_self ht)))
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', ha]
  have hψ's₁ : ψ' s₁ = s₁ * ψ'' c := by
    rw [hψ'0, sub_zero, sub_zero, eq_div_iff hs₁.1.ne'] at hslope; linarith
  have hψ_diff : ψ 1 - ψ 0 = h b - h a := by simp [ψ, v]
  norm_num at hratio
  rw [hψ_diff, hψ's₁] at hratio
  exact ⟨c, ⟨hc.1, hc.2.trans hs₁.2⟩, mul_right_cancel₀ hs₁.1.ne' (by linarith)⟩

end CalculusHelpers

/-! ### 2. Parametric Implicit KKT Sensitivity Theorem (Fiacco 1976, Theorem 2.1) -/

section FiaccoParametricSensitivity

private def paramKKTMap {Θ E ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) :
    Θ × (E × (ιEq → ℝ)) → StrongDual ℝ E × (ιEq → ℝ) :=
  fun p ↦ (fderiv ℝ (obj p.1) p.2.1 - ∑ i : ιEq, p.2.2 i • fderiv ℝ (eqCon p.1 i) p.2.1,
    fun i ↦ eqCon p.1 i p.2.1)

private lemma paramKKTMap_eq_zero_iff_isKKTPoint {Θ E ιEq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) (θ : Θ) (x : E) (μ : ιEq → ℝ) :
    paramKKTMap obj eqCon (θ, (x, μ)) = 0 ↔
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
        x μ isEmptyElim := by
  let P : NonlinearProgram E ιEq Empty := ⟨obj θ, eqCon θ, isEmptyElim⟩
  rw [P.isKKTPoint_iff, P.isFeasible_iff]
  simp only [paramKKTMap, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply,
    Fintype.sum_empty, sub_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2, isEmptyElim⟩, isEmptyElim, isEmptyElim, h1⟩,
    fun ⟨⟨h2, _⟩, _, _, h1⟩ ↦ ⟨h1, h2⟩⟩

private lemma contDiffAt_paramKKTMap {Θ E ιEq : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) (θ₀ : Θ) (x₀ : E) (μ₀ : ιEq → ℝ)
    (hObj : ContDiffAt ℝ 2 (Function.uncurry obj) (θ₀, x₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) (θ₀, x₀)) :
    ContDiffAt ℝ 1 (paramKKTMap obj eqCon) (θ₀, (x₀, μ₀)) := by
  let Z := E × (ιEq → ℝ)
  let p0 : Θ × Z := (θ₀, (x₀, μ₀))
  let toQE : (Θ × Z) → Θ × E := fun p ↦ (p.1, p.2.1)
  have htoQE : ContDiffAt ℝ 1 toQE p0 :=
    ((ContinuousLinearMap.fst ℝ Θ Z).prod
      ((ContinuousLinearMap.fst ℝ E (ιEq → ℝ)).comp
        (ContinuousLinearMap.snd ℝ Θ Z))).contDiff.contDiffAt
  have hdObj : ContDiffAt ℝ 1 (fun p : Θ × Z ↦ fderiv ℝ (obj p.1) p.2.1) p0 := by
    change ContDiffAt ℝ 1 ((fun q : Θ × E ↦ fderiv ℝ (obj q.1) q.2) ∘ toQE) p0
    exact (contDiffAt_param_fderiv hObj (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).comp p0 htoQE
  have hdEq : ∀ i : ιEq,
      ContDiffAt ℝ 1 (fun p : Θ × Z ↦ p.2.2 i • fderiv ℝ (eqCon p.1 i) p.2.1) p0 := fun i ↦ by
    have hμ : ContDiffAt ℝ 1 (fun p : Θ × Z ↦ p.2.2 i) p0 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ E (ιEq → ℝ))).comp
          (ContinuousLinearMap.snd ℝ Θ Z)).contDiff.contDiffAt
    have hfd : ContDiffAt ℝ 1 (fun p : Θ × Z ↦ fderiv ℝ (eqCon p.1 i) p.2.1) p0 := by
      change ContDiffAt ℝ 1 ((fun q : Θ × E ↦ fderiv ℝ (eqCon q.1 i) q.2) ∘ toQE) p0
      exact (contDiffAt_param_fderiv (hEq i) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).comp p0 htoQE
    exact hμ.smul hfd
  have hval : ContDiffAt ℝ 1 (fun p : Θ × Z ↦ fun i : ιEq ↦ eqCon p.1 i p.2.1) p0 := by
    refine contDiffAt_pi.2 fun i ↦ ?_
    change ContDiffAt ℝ 1 (Function.uncurry (fun θ ↦ eqCon θ i) ∘ toQE) p0
    exact ((hEq i).of_le one_le_two).comp p0 htoQE
  exact (hdObj.sub (ContDiffAt.sum fun i _ ↦ hdEq i)).prodMk hval

private lemma invertible_paramKKTMap_snd {Θ E ιEq : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) (θ₀ : Θ) (x₀ : E) (μ₀ : ιEq → ℝ)
    (hObj : ContDiffAt ℝ 2 (Function.uncurry obj) (θ₀, x₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) (θ₀, x₀))
    (hkkt₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
      x₀ μ₀ isEmptyElim)
    (hlicq₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasLICQ x₀)
    (hssosc₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasSSOSC
      x₀ μ₀ isEmptyElim) :
    (fderiv ℝ (paramKKTMap obj eqCon) (θ₀, (x₀, μ₀)) ∘L
      ContinuousLinearMap.inr ℝ Θ (E × (ιEq → ℝ))).IsInvertible := by
  classical
  let P₀ : NonlinearProgram E ιEq Empty := ⟨obj θ₀, eqCon θ₀, isEmptyElim⟩
  let A := {j : Empty // j ∈ P₀.activeSet x₀}
  let Z := E × (ιEq → ℝ)
  let Z' := E × (ιEq → ℝ) × (A → ℝ)
  let W := StrongDual ℝ E × (ιEq → ℝ)
  let W' := StrongDual ℝ E × (ιEq → ℝ) × (A → ℝ)
  let eZ : Z ≃L[ℝ] Z' :=
    { toFun := fun z ↦ (z.1, z.2, fun j ↦ isEmptyElim j.val), invFun := fun z ↦ (z.1, z.2.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ isEmptyElim j.val))
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ isEmptyElim j.val))
      map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ isEmptyElim j.val))
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_pi fun j ↦ isEmptyElim j.val))
      continuous_invFun := continuous_fst.prodMk (continuous_fst.comp continuous_snd) }
  let eW : W' ≃L[ℝ] W :=
    { toFun := fun w ↦ (w.1, w.2.1), invFun := fun w ↦ (w.1, w.2, fun j ↦ isEmptyElim j.val)
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ isEmptyElim j.val))
      right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ rfl
      map_smul' := fun _ ⟨_, _, _⟩ ↦ rfl
      continuous_toFun := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_pi fun j ↦ isEmptyElim j.val)) }
  let eFull : Z ≃L[ℝ] W := (eZ.trans (P₀.activeKKTEquiv hlicq₀ hssosc₀)).trans eW
  have hslice_eq : (fun z : Z ↦ paramKKTMap obj eqCon (θ₀, z)) =
      (eW ∘ P₀.activeKKTMap x₀ ∘ eZ) := by
    funext z
    have hfs : (∑ᶠ j : A, (isEmptyElim j.val : ℝ) • fderiv ℝ (P₀.ineqCon j.val) z.1) = 0 := by
      rw [finsum_def]; split_ifs <;> [exact Finset.sum_eq_zero fun j _ ↦ j.val.elim; rfl]
    change paramKKTMap obj eqCon (θ₀, z) =
      ((P₀.activeKKTMap x₀ (z.1, z.2, fun j ↦ isEmptyElim j.val)).1,
        (P₀.activeKKTMap x₀ (z.1, z.2, fun j ↦ isEmptyElim j.val)).2.1)
    rw [NonlinearProgram.activeKKTMap_apply, hfs, sub_zero]
    rfl
  have hfd_active := P₀.hasFDerivAt_activeKKTMap_equiv (contDiffAt_slice_of_joint obj hObj)
    (fun i ↦ contDiffAt_slice_of_joint (fun θ ↦ eqCon θ i) (hEq i)) isEmptyElim hlicq₀ hkkt₀ hssosc₀
  have hfd_slice : HasFDerivAt (fun z : Z ↦ paramKKTMap obj eqCon (θ₀, z)) (eFull : Z →L[ℝ] W)
      (x₀, μ₀) := by
    rw [hslice_eq]
    exact (eW.hasFDerivAt.comp (x₀, μ₀) (hfd_active.comp (x₀, μ₀) eZ.hasFDerivAt)).congr_fderiv
      (by ext z <;> rfl)
  have hfd_joint : HasFDerivAt (fun z : Z ↦ paramKKTMap obj eqCon (θ₀, z))
      (fderiv ℝ (paramKKTMap obj eqCon) (θ₀, (x₀, μ₀)) ∘L ContinuousLinearMap.inr ℝ Θ Z) (x₀, μ₀) :=
    ((contDiffAt_paramKKTMap obj eqCon θ₀ x₀ μ₀ hObj hEq).differentiableAt
      one_ne_zero).hasFDerivAt.comp (x₀, μ₀)
        ((hasFDerivAt_const θ₀ (x₀, μ₀)).prodMk (hasFDerivAt_id (x₀, μ₀)))
  rw [hfd_joint.unique hfd_slice]
  exact ContinuousLinearMap.isInvertible_equiv (f := eFull)

private lemma eventually_hasLICQ_param {Θ E ιEq : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) {θ₀ : Θ} {x₀ : E} {xHat : Θ → E}
    (hEq : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) (θ₀, x₀))
    (hlicq₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasLICQ x₀)
    (hxHat_cont : ContinuousAt xHat θ₀) (hxHat₀ : xHat θ₀ = x₀) :
    ∀ᶠ θ in 𝓝 θ₀,
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasLICQ (xHat θ) := by
  cases nonempty_fintype ιEq
  have heq_li : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (eqCon θ₀ i) x₀) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    let P₀ : NonlinearProgram E ιEq Empty := ⟨obj θ₀, eqCon θ₀, isEmptyElim⟩
    have h0 := (P₀.hasLICQ_iff_forall_sum_eq_zero x₀).1 hlicq₀ c isEmptyElim isEmptyElim
      (by simpa [P₀, Fintype.sum_empty] using hc)
    exact congr_fun h0.1 i
  let G : Θ → ιEq → StrongDual ℝ E := fun θ i ↦ fderiv ℝ (eqCon θ i) (xHat θ)
  have hG_cont : ContinuousAt G θ₀ := by
    refine continuousAt_pi.2 fun i ↦ ?_
    change ContinuousAt ((fun q : Θ × E ↦ fderiv ℝ (eqCon q.1 i) q.2) ∘ fun θ ↦ (θ, xHat θ)) θ₀
    refine ContinuousAt.comp ?_ (continuousAt_id.prodMk hxHat_cont)
    simpa [hxHat₀] using continuousAt_param_fderiv (hEq i)
  have hGx₀ : G θ₀ = fun i ↦ fderiv ℝ (eqCon θ₀ i) x₀ := by simp [G, hxHat₀]
  filter_upwards [hG_cont.eventually (hGx₀ ▸ heq_li).eventually] with θ hθ
  let Pθ : NonlinearProgram E ιEq Empty := ⟨obj θ, eqCon θ, isEmptyElim⟩
  rw [Pθ.hasLICQ_iff_forall_sum_eq_zero (xHat θ)]
  intro μ _ _ hsum
  have hsum' : ∑ i : ιEq, μ i • G θ i = 0 := by simpa [Pθ, G, Fintype.sum_empty] using hsum
  exact ⟨funext (Fintype.linearIndependent_iff.1 hθ μ hsum'), funext isEmptyElim⟩

private lemma continuousAt_param_lagrangianSecondDeriv {Θ E ιEq : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) {θ₀ : Θ} {x₀ : E}
    {xHat : Θ → E} {muHat : Θ → (ιEq → ℝ)}
    (hObj : ContDiffAt ℝ 2 (Function.uncurry obj) (θ₀, x₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) (θ₀, x₀))
    (hxHat_cont : ContinuousAt xHat θ₀) (hxHat₀ : xHat θ₀ = x₀)
    (hmuHat_cont : ContinuousAt muHat θ₀) :
    ContinuousAt (fun θ ↦
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).lagrangianSecondDeriv
        (xHat θ) (muHat θ) isEmptyElim) θ₀ := by
  let L2 : Θ → E →L[ℝ] StrongDual ℝ E := fun θ ↦
    fderiv ℝ (fderiv ℝ (obj θ)) (xHat θ) -
      ∑ i : ιEq, muHat θ i • fderiv ℝ (fderiv ℝ (eqCon θ i)) (xHat θ)
  have hL2_eq : (fun θ ↦
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).lagrangianSecondDeriv
        (xHat θ) (muHat θ) isEmptyElim) =ᶠ[𝓝 θ₀] L2 := by
    have hjoint : ∀ᶠ q : Θ × E in 𝓝 (θ₀, x₀),
        ContDiffAt ℝ 2 (Function.uncurry obj) q ∧
        ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) q :=
      (hObj.eventually (by norm_num)).and
        (Filter.eventually_all.2 fun i ↦ (hEq i).eventually (by norm_num))
    have htend : Tendsto (fun θ ↦ (θ, xHat θ)) (𝓝 θ₀) (𝓝 (θ₀, x₀)) := by
      simpa [hxHat₀] using (continuousAt_id.prodMk hxHat_cont).tendsto
    filter_upwards [htend.eventually hjoint] with θ ⟨hO, hE⟩
    let P : NonlinearProgram E ιEq Empty := ⟨obj θ, eqCon θ, isEmptyElim⟩
    rw [P.lagrangianSecondDeriv_eq_sub (muHat θ) isEmptyElim
      (contDiffAt_slice_of_joint obj hO)
      (fun i ↦ contDiffAt_slice_of_joint (fun θ' ↦ eqCon θ' i) (hE i)) isEmptyElim]
    simp [L2, P]
  have hL2_cont : ContinuousAt L2 θ₀ := by
    have htend : ContinuousAt (fun θ ↦ (θ, xHat θ)) θ₀ := continuousAt_id.prodMk hxHat_cont
    have h1 : ContinuousAt (fun θ ↦ fderiv ℝ (fderiv ℝ (obj θ)) (xHat θ)) θ₀ := by
      change ContinuousAt ((fun q : Θ × E ↦ fderiv ℝ (fderiv ℝ (obj q.1)) q.2) ∘
        fun θ ↦ (θ, xHat θ)) θ₀
      refine ContinuousAt.comp ?_ htend
      simpa [hxHat₀] using continuousAt_param_sndFDeriv hObj
    have h2 : ContinuousAt (fun θ ↦
        ∑ i : ιEq, muHat θ i • fderiv ℝ (fderiv ℝ (eqCon θ i)) (xHat θ)) θ₀ := by
      classical
      suffices ∀ s : Finset ιEq, ContinuousAt (fun θ ↦
          ∑ i ∈ s, muHat θ i • fderiv ℝ (fderiv ℝ (eqCon θ i)) (xHat θ)) θ₀ from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          have hμi : ContinuousAt (fun θ ↦ muHat θ i) θ₀ :=
            ContinuousAt.comp (continuous_apply i).continuousAt hmuHat_cont
          have hEi : ContinuousAt (fun θ ↦ fderiv ℝ (fderiv ℝ (eqCon θ i)) (xHat θ)) θ₀ := by
            change ContinuousAt ((fun q : Θ × E ↦ fderiv ℝ (fderiv ℝ (eqCon q.1 i)) q.2) ∘
              fun θ ↦ (θ, xHat θ)) θ₀
            refine ContinuousAt.comp ?_ htend
            simpa [hxHat₀] using continuousAt_param_sndFDeriv (hEq i)
          exact (hμi.smul hEi).add ih
    exact h1.sub h2
  exact hL2_cont.congr hL2_eq.symm

private lemma eventually_hasSSOSC_param {Θ E ιEq : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) {θ₀ : Θ} {x₀ : E} {μ₀ : ιEq → ℝ}
    {xHat : Θ → E} {muHat : Θ → (ιEq → ℝ)}
    (hObj : ContDiffAt ℝ 2 (Function.uncurry obj) (θ₀, x₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) (θ₀, x₀))
    (hssosc₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasSSOSC
      x₀ μ₀ isEmptyElim)
    (hxHat_cont : ContinuousAt xHat θ₀) (hxHat₀ : xHat θ₀ = x₀)
    (hmuHat_cont : ContinuousAt muHat θ₀) (hmuHat₀ : muHat θ₀ = μ₀) :
    ∀ᶠ θ in 𝓝 θ₀,
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasSSOSC
        (xHat θ) (muHat θ) isEmptyElim := by
  by_contra hnot
  rw [Metric.eventually_nhds_iff] at hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ θ : Θ, dist θ θ₀ < 1 / (k + 1 : ℝ) ∧
      ∃ p : E, p ∈ (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).activeKernel
        (xHat θ) ∧
      p ≠ 0 ∧ (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).lagrangianSecondDeriv
        (xHat θ) (muHat θ) isEmptyElim p p ≤ 0 := fun k ↦ by
    obtain ⟨θ, hdist, hfail⟩ := hnot (1 / (k + 1 : ℝ)) (one_div_pos.2 (Nat.cast_add_one_pos k))
    simp only [NonlinearProgram.hasSSOSC_iff] at hfail
    push Not at hfail
    obtain ⟨p, hp, hne, hle⟩ := hfail
    exact ⟨θ, hdist, p, hp, hne, hle⟩
  choose θ hθ_dist p hp_ker hp_ne hp_le using hseq
  let u : ℕ → E := fun k ↦ ‖p k‖⁻¹ • p k
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hp_ne k))]
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu₀_mem; norm_num at hu₀_mem
  have hθ_tend : Tendsto θ atTop (𝓝 θ₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hθ_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hθφ_tend : Tendsto (fun k ↦ θ (φ k)) atTop (𝓝 θ₀) := hθ_tend.comp hφ_mono.tendsto_atTop
  have hq_tend : Tendsto (fun k ↦ (θ (φ k), xHat (θ (φ k)))) atTop (𝓝 (θ₀, x₀)) :=
    hθφ_tend.prodMk_nhds ((hxHat₀ ▸ hxHat_cont.tendsto).comp hθφ_tend)
  have hu₀_ker :
      u₀ ∈ (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).activeKernel x₀ := by
    refine (NonlinearProgram.mem_activeKernel_iff _).2 ⟨fun i ↦ ?_, isEmptyElim⟩
    have hfd_tend : Tendsto (fun k ↦ fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k))))
        atTop (𝓝 (fderiv ℝ (eqCon θ₀ i) x₀)) :=
      (continuousAt_param_fderiv (hEq i)).tendsto.comp hq_tend
    have hev_tend : Tendsto (fun k ↦ fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k))) (u (φ k)))
        atTop (𝓝 (fderiv ℝ (eqCon θ₀ i) x₀ u₀)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hfd_tend.prodMk_nhds hu_tend)
    have h0 : ∀ k, fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k))) (u (φ k)) = 0 := fun k ↦ by
      have hk := ((NonlinearProgram.mem_activeKernel_iff _).1 (hp_ker (φ k))).1 i
      simp [u, map_smul, hk]
    exact tendsto_nhds_unique (hev_tend.congr h0) tendsto_const_nhds
  have hL2_cont := continuousAt_param_lagrangianSecondDeriv obj eqCon hObj hEq
    hxHat_cont hxHat₀ hmuHat_cont
  have hB_tend : Tendsto (fun k ↦ (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv (xHat (θ (φ k))) (muHat (θ (φ k)))
          isEmptyElim) atTop (𝓝 ((⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv x₀ μ₀ isEmptyElim)) := by
    have hlim := hL2_cont.tendsto.comp hθφ_tend; rwa [hxHat₀, hmuHat₀] at hlim
  have hev1 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hB_tend.prodMk_nhds hu_tend)
  have hL2_tend := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hev1.prodMk_nhds hu_tend)
  have hle_seq : ∀ k, (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv (xHat (θ (φ k))) (muHat (θ (φ k)))
          isEmptyElim (u (φ k)) (u (φ k)) ≤ 0 := fun k ↦ by
    have hcalc : (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
          NonlinearProgram E ιEq Empty).lagrangianSecondDeriv (xHat (θ (φ k))) (muHat (θ (φ k)))
            isEmptyElim (u (φ k)) (u (φ k)) = ‖p (φ k)‖⁻¹ ^ 2 *
          (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
            NonlinearProgram E ιEq Empty).lagrangianSecondDeriv (xHat (θ (φ k))) (muHat (θ (φ k)))
              isEmptyElim (p (φ k)) (p (φ k)) := by
      simp only [u, map_smul, smul_apply, smul_eq_mul]; ring
    rw [hcalc]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hp_le (φ k))
  linarith [le_of_tendsto hL2_tend (Eventually.of_forall hle_seq), hssosc₀.pos hu₀_ker hu₀_ne]

private lemma exists_uniform_strictLocalMin_param {Θ E ιEq : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) {θ₀ : Θ} {x₀ : E} {μ₀ : ιEq → ℝ}
    {xHat : Θ → E} {muHat : Θ → (ιEq → ℝ)}
    (hObj : ContDiffAt ℝ 2 (Function.uncurry obj) (θ₀, x₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) (θ₀, x₀))
    (hssosc₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasSSOSC
      x₀ μ₀ isEmptyElim)
    (hxHat_cont : ContinuousAt xHat θ₀) (hxHat₀ : xHat θ₀ = x₀)
    (hmuHat_cont : ContinuousAt muHat θ₀) (hmuHat₀ : muHat θ₀ = μ₀)
    (hkkt_ev : ∀ᶠ θ in 𝓝 θ₀,
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
        (xHat θ) (muHat θ) isEmptyElim) :
    ∃ δ > 0, ∃ r > 0, ∀ θ ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball x₀ r,
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsFeasible y →
        y ≠ xHat θ → obj θ (xHat θ) < obj θ y := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ θ : Θ, dist θ θ₀ < 1 / (k + 1 : ℝ) ∧
      ∃ y : E, dist y x₀ < 1 / (k + 1 : ℝ) ∧
        (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsFeasible y ∧
        y ≠ xHat θ ∧ obj θ y ≤ obj θ (xHat θ) := fun k ↦ by
    have hk : (0 : ℝ) < 1 / (k + 1 : ℝ) := one_div_pos.2 (Nat.cast_add_one_pos k)
    obtain ⟨θ, hθb, y, hyb, hyf, hyne, hyle⟩ := hnot (1 / (k + 1 : ℝ)) hk (1 / (k + 1 : ℝ)) hk
    exact ⟨θ, Metric.mem_ball.1 hθb, y, Metric.mem_ball.1 hyb, hyf, hyne, hyle⟩
  choose θ hθ_dist y hy_dist hy_feas hy_ne hy_le using hseq
  have hθ_tend : Tendsto θ atTop (𝓝 θ₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hθ_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hy_tend : Tendsto y atTop (𝓝 x₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hy_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_tend : Tendsto (fun k ↦ xHat (θ k)) atTop (𝓝 x₀) :=
    (hxHat₀ ▸ hxHat_cont.tendsto).comp hθ_tend
  let v : ℕ → E := fun k ↦ y k - xHat (θ k)
  let u : ℕ → E := fun k ↦ ‖v k‖⁻¹ • v k
  have hv_ne : ∀ k, v k ≠ 0 := fun k ↦ sub_ne_zero.2 (hy_ne k)
  have hv_tend : Tendsto v atTop (𝓝 0) := by simpa only [sub_self] using hy_tend.sub hx_tend
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv_ne k))]
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu₀_mem; norm_num at hu₀_mem
  have hjoint : ∀ᶠ q : Θ × E in 𝓝 (θ₀, x₀),
      ContDiffAt ℝ 2 (Function.uncurry obj) q ∧
      ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) q :=
    (hObj.eventually (by norm_num)).and
      (Filter.eventually_all.2 fun i ↦ (hEq i).eventually (by norm_num))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.1 hjoint
  have hθφ_tend : Tendsto (fun k ↦ θ (φ k)) atTop (𝓝 θ₀) := hθ_tend.comp hφ_mono.tendsto_atTop
  have hxφ_tend : Tendsto (fun k ↦ xHat (θ (φ k))) atTop (𝓝 x₀) :=
    hx_tend.comp hφ_mono.tendsto_atTop
  have hvφ_tend : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 0) := hv_tend.comp hφ_mono.tendsto_atTop
  have hmuφ_tend : Tendsto (fun k ↦ muHat (θ (φ k))) atTop (𝓝 μ₀) :=
    (hmuHat₀ ▸ hmuHat_cont.tendsto).comp hθφ_tend
  have hkkt_φ : ∀ᶠ k in atTop,
      (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).IsKKTPoint (xHat (θ (φ k))) (muHat (θ (φ k))) isEmptyElim :=
    hθφ_tend.eventually hkkt_ev
  have hv_ball : ∀ᶠ k in atTop, ‖v (φ k)‖ < ρ / 2 := by
    filter_upwards [hvφ_tend.eventually (Metric.ball_mem_nhds (0 : E) (half_pos hρ_pos))] with k hk
    simpa [Metric.mem_ball, dist_zero_right] using hk
  have hball_φ : ∀ᶠ k in atTop,
      dist (θ (φ k)) θ₀ < ρ ∧ dist (xHat (θ (φ k))) x₀ < ρ / 2 ∧ ‖v (φ k)‖ < ρ / 2 :=
    (hθφ_tend.eventually (Metric.ball_mem_nhds θ₀ hρ_pos)).and
      ((hxφ_tend.eventually (Metric.ball_mem_nhds x₀ (half_pos hρ_pos))).and hv_ball)
  have hseg_cd : ∀ k, dist (θ k) θ₀ < ρ → dist (xHat (θ k)) x₀ < ρ / 2 → ‖v k‖ < ρ / 2 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 (obj (θ k)) (xHat (θ k) + t • v k) ∧
        ∀ i, ContDiffAt ℝ 2 (eqCon (θ k) i) (xHat (θ k) + t • v k) := by
    intro k hθk hxk hvk t ht
    have hxt : dist (xHat (θ k) + t • v k) x₀ < ρ := by
      rw [dist_eq_norm, show xHat (θ k) + t • v k - x₀ = (xHat (θ k) - x₀) + t • v k by abel]
      have ht_le : ‖t • v k‖ ≤ ‖v k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      calc ‖(xHat (θ k) - x₀) + t • v k‖
          ≤ ‖xHat (θ k) - x₀‖ + ‖t • v k‖ := norm_add_le _ _
        _ ≤ ‖xHat (θ k) - x₀‖ + ‖v k‖ := add_le_add_right ht_le _
        _ < ρ / 2 + ρ / 2 := add_lt_add (by rwa [← dist_eq_norm]) hvk
        _ = ρ := add_halves ρ
    have hq : dist (θ k, xHat (θ k) + t • v k) (θ₀, x₀) < ρ := by
      rw [Prod.dist_eq]; exact max_lt hθk hxt
    obtain ⟨hOk, hEk⟩ := hρ_sub hq
    exact ⟨contDiffAt_slice_of_joint obj hOk,
      fun i ↦ contDiffAt_slice_of_joint (fun θ' ↦ eqCon θ' i) (hEk i)⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hkkt_φ.and hball_φ)
  have hu₀_ker :
      u₀ ∈ (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).activeKernel x₀ := by
    refine (NonlinearProgram.mem_activeKernel_iff _).2 ⟨fun i ↦ ?_, isEmptyElim⟩
    have hc_seq : ∀ k ≥ N₀, ∃ c ∈ Ioo (0 : ℝ) 1,
        fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k)) + c • v (φ k)) (u (φ k)) = 0 := by
      intro k hk
      obtain ⟨hkkt_k, hθk, hxk, hvk⟩ := hN₀ k hk
      have hcd := hseg_cd (φ k) hθk hxk hvk
      let ψ : ℝ → ℝ := fun t ↦ eqCon (θ (φ k)) i (xHat (θ (φ k)) + t • v (φ k))
      let ψ' : ℝ → ℝ := fun t ↦
        fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k)) + t • v (φ k)) (v (φ k))
      have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ xHat (θ (φ k)) + s • v (φ k)) (v (φ k)) t := by
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (v (φ k))).const_add _
        exact ((hcd t ht).2 i).differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt t
          hline
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
        (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hψ t (Ioo_subset_Icc_self ht))
      have hψ0 : ψ 0 = 0 := by
        have hf0 := ((NonlinearProgram.isFeasible_iff _ _).1
          ((NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt_k).1).1 i
        simpa [ψ] using hf0
      have hψ1 : ψ 1 = 0 := by
        have hf1 := ((NonlinearProgram.isFeasible_iff _ _).1 (hy_feas (φ k))).1 i
        simpa [ψ, v] using hf1
      rw [hψ0, hψ1, sub_zero, sub_zero, div_one] at hslope
      refine ⟨c, hc, ?_⟩
      simp only [u, map_smul, smul_eq_mul]
      dsimp only [ψ'] at hslope; rw [hslope, mul_zero]
    let cSeq : ℕ → ℝ := fun k ↦ if h : N₀ ≤ k then (hc_seq k h).choose else 0
    have hc_mem : ∀ k ≥ N₀, cSeq k ∈ Ioo (0 : ℝ) 1 := fun k hk ↦ by
      simp only [cSeq, hk, ↓reduceDIte]; exact (hc_seq k hk).choose_spec.1
    have hc_eq : ∀ k ≥ N₀,
        fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k)) + cSeq k • v (φ k)) (u (φ k)) = 0 :=
      fun k hk ↦ by simp only [cSeq, hk, ↓reduceDIte]; exact (hc_seq k hk).choose_spec.2
    have hcv_tend : Tendsto (fun k ↦ xHat (θ (φ k)) + cSeq k • v (φ k)) atTop (𝓝 x₀) := by
      have hsm : Tendsto (fun k ↦ cSeq k • v (φ k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (tendsto_zero_iff_norm_tendsto_zero.1 hvφ_tend)
        filter_upwards [eventually_ge_atTop N₀] with k hk
        have hcm := hc_mem k hk
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcm.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hcm.2.le
      simpa only [add_zero] using hxφ_tend.add hsm
    have hfd_tend : Tendsto (fun k ↦
        fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k)) + cSeq k • v (φ k)))
        atTop (𝓝 (fderiv ℝ (eqCon θ₀ i) x₀)) :=
      (continuousAt_param_fderiv (hEq i)).tendsto.comp (hθφ_tend.prodMk_nhds hcv_tend)
    have hev_tend : Tendsto (fun k ↦
        fderiv ℝ (eqCon (θ (φ k)) i) (xHat (θ (φ k)) + cSeq k • v (φ k)) (u (φ k)))
        atTop (𝓝 (fderiv ℝ (eqCon θ₀ i) x₀ u₀)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hfd_tend.prodMk_nhds hu_tend)
    exact tendsto_nhds_unique (hev_tend.congr' (by
      filter_upwards [eventually_ge_atTop N₀] with k hk; exact hc_eq k hk)) tendsto_const_nhds
  have hL_mvt : ∀ k ≥ N₀, ∃ c ∈ Ioo (0 : ℝ) 1,
      (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv
          (xHat (θ (φ k)) + c • v (φ k)) (muHat (θ (φ k))) isEmptyElim (u (φ k)) (u (φ k)) ≤ 0 := by
    intro k hk
    obtain ⟨hkkt_k, hθk, hxk, hvk⟩ := hN₀ k hk
    let P_k : NonlinearProgram E ιEq Empty := ⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩
    let L_k : E → ℝ := fun z ↦ P_k.lagrangian z (muHat (θ (φ k))) isEmptyElim
    have hcd := hseg_cd (φ k) hθk hxk hvk
    have hL_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L_k (xHat (θ (φ k)) + t • v (φ k)) :=
      fun t ht ↦ P_k.contDiffAt_lagrangian (muHat (θ (φ k))) isEmptyElim
        (hcd t ht).1 (fun i ↦ (hcd t ht).2 i) isEmptyElim
    have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ L_k (xHat (θ (φ k)) + t • v (φ k)) :=
      fun t ht ↦ (hL_cd t ht).differentiableAt (by norm_num)
    have hd2 : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fderiv ℝ L_k) (xHat (θ (φ k)) + t • v (φ k)) := fun t ht ↦
      ((hL_cd t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have ha0 : fderiv ℝ L_k (xHat (θ (φ k))) = 0 := by
      have hc0 := hcd 0 ⟨le_rfl, zero_le_one⟩
      have hdO : DifferentiableAt ℝ P_k.obj (xHat (θ (φ k))) := by
        simpa only [P_k, zero_smul, add_zero] using hc0.1.differentiableAt (by norm_num)
      have hdE : ∀ i, DifferentiableAt ℝ (P_k.eqCon i) (xHat (θ (φ k))) := fun i ↦ by
        simpa only [P_k, zero_smul, add_zero] using (hc0.2 i).differentiableAt (by norm_num)
      exact ((P_k.isKKTPoint_iff_fderiv_lagrangian (muHat (θ (φ k))) isEmptyElim
        hdO hdE isEmptyElim).1 hkkt_k).2.2.2
    obtain ⟨c, hc, hrem⟩ := second_order_lagrange_mvt (a := xHat (θ (φ k))) (b := y (φ k))
      hd1 hd2 ha0
    have hLx : L_k (xHat (θ (φ k))) = obj (θ (φ k)) (xHat (θ (φ k))) := by
      have hf : ∀ i, eqCon (θ (φ k)) i (xHat (θ (φ k))) = 0 :=
        ((P_k.isFeasible_iff _).1 ((P_k.isKKTPoint_iff _ _ _).1 hkkt_k).1).1
      simp [L_k, P_k, NonlinearProgram.lagrangian_apply, hf]
    have hLy : L_k (y (φ k)) = obj (θ (φ k)) (y (φ k)) := by
      have hf : ∀ i, eqCon (θ (φ k)) i (y (φ k)) = 0 :=
        ((P_k.isFeasible_iff _).1 (hy_feas (φ k))).1
      simp [L_k, P_k, NonlinearProgram.lagrangian_apply, hf]
    have hdiff_le : L_k (y (φ k)) - L_k (xHat (θ (φ k))) ≤ 0 := by
      rw [hLx, hLy]; exact sub_nonpos.2 (hy_le (φ k))
    have hv_eq : v (φ k) = ‖v (φ k)‖ • u (φ k) := by
      simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hv_ne (φ k))), one_smul]
    have hscale : fderiv ℝ (fderiv ℝ L_k) (xHat (θ (φ k)) + c • v (φ k)) (v (φ k)) (v (φ k)) =
        ‖v (φ k)‖ ^ 2 *
          P_k.lagrangianSecondDeriv (xHat (θ (φ k)) + c • v (φ k)) (muHat (θ (φ k)))
            isEmptyElim (u (φ k)) (u (φ k)) := by
      conv_lhs => arg 1; arg 2; rw [hv_eq]
      conv_lhs => arg 2; rw [hv_eq]
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [P_k.lagrangianSecondDeriv_apply]
      ring
    change L_k (y (φ k)) - L_k (xHat (θ (φ k))) =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ L_k) (xHat (θ (φ k)) + c • v (φ k)) (v (φ k)) (v (φ k))
      at hrem
    rw [hrem, hscale] at hdiff_le
    have ht2 : 0 < (1 / 2 : ℝ) * ‖v (φ k)‖ ^ 2 := by
      have hvn := norm_pos_iff.2 (hv_ne (φ k)); positivity
    exact ⟨c, hc, by nlinarith⟩
  let dSeq : ℕ → ℝ := fun k ↦ if h : N₀ ≤ k then (hL_mvt k h).choose else 0
  have hd_mem : ∀ k ≥ N₀, dSeq k ∈ Ioo (0 : ℝ) 1 := fun k hk ↦ by
    simp only [dSeq, hk, ↓reduceDIte]; exact (hL_mvt k hk).choose_spec.1
  have hd_le : ∀ k ≥ N₀,
      (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv
          (xHat (θ (φ k)) + dSeq k • v (φ k)) (muHat (θ (φ k))) isEmptyElim (u (φ k)) (u (φ k)) ≤
        0 := fun k hk ↦ by
    simp only [dSeq, hk, ↓reduceDIte]; exact (hL_mvt k hk).choose_spec.2
  let xSeq : ℕ → E := fun k ↦ xHat (θ (φ k)) + dSeq k • v (φ k)
  have hxSeq_tend : Tendsto xSeq atTop (𝓝 x₀) := by
    have hsm : Tendsto (fun k ↦ dSeq k • v (φ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_zero_iff_norm_tendsto_zero.1 hvφ_tend)
      filter_upwards [eventually_ge_atTop N₀] with k hk
      have hdm := hd_mem k hk
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdm.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hdm.2.le
    simpa only [add_zero] using hxφ_tend.add hsm
  let L2 : Θ × E × (ιEq → ℝ) → E →L[ℝ] StrongDual ℝ E := fun s ↦
    fderiv ℝ (fderiv ℝ (obj s.1)) s.2.1 -
      ∑ i : ιEq, s.2.2 i • fderiv ℝ (fderiv ℝ (eqCon s.1 i)) s.2.1
  have hL2_cont : ContinuousAt L2 (θ₀, x₀, μ₀) := by
    have hproj12 : ContinuousAt (fun s : Θ × E × (ιEq → ℝ) ↦ (s.1, s.2.1)) (θ₀, x₀, μ₀) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    have h1 : ContinuousAt (fun s : Θ × E × (ιEq → ℝ) ↦ fderiv ℝ (fderiv ℝ (obj s.1)) s.2.1)
        (θ₀, x₀, μ₀) := by
      change ContinuousAt ((fun q : Θ × E ↦ fderiv ℝ (fderiv ℝ (obj q.1)) q.2) ∘
        fun s : Θ × E × (ιEq → ℝ) ↦ (s.1, s.2.1)) (θ₀, x₀, μ₀)
      exact ContinuousAt.comp (continuousAt_param_sndFDeriv hObj) hproj12
    have h2 : ContinuousAt (fun s : Θ × E × (ιEq → ℝ) ↦
        ∑ i : ιEq, s.2.2 i • fderiv ℝ (fderiv ℝ (eqCon s.1 i)) s.2.1) (θ₀, x₀, μ₀) := by
      classical
      suffices ∀ u : Finset ιEq, ContinuousAt (fun s : Θ × E × (ιEq → ℝ) ↦
          ∑ i ∈ u, s.2.2 i • fderiv ℝ (fderiv ℝ (eqCon s.1 i)) s.2.1) (θ₀, x₀, μ₀) from
        this Finset.univ
      intro u; induction u using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert i u hi ih =>
          simp only [Finset.sum_insert hi]
          have hμi : ContinuousAt (fun s : Θ × E × (ιEq → ℝ) ↦ s.2.2 i) (θ₀, x₀, μ₀) :=
            ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt
          have hEi : ContinuousAt (fun s : Θ × E × (ιEq → ℝ) ↦
              fderiv ℝ (fderiv ℝ (eqCon s.1 i)) s.2.1) (θ₀, x₀, μ₀) := by
            change ContinuousAt ((fun q : Θ × E ↦ fderiv ℝ (fderiv ℝ (eqCon q.1 i)) q.2) ∘
              fun s : Θ × E × (ιEq → ℝ) ↦ (s.1, s.2.1)) (θ₀, x₀, μ₀)
            exact ContinuousAt.comp (continuousAt_param_sndFDeriv (hEq i)) hproj12
          exact (hμi.smul hEi).add ih
    exact h1.sub h2
  have hs_tend : Tendsto (fun k ↦ (θ (φ k), xSeq k, muHat (θ (φ k)))) atTop (𝓝 (θ₀, x₀, μ₀)) :=
    hθφ_tend.prodMk_nhds (hxSeq_tend.prodMk_nhds hmuφ_tend)
  have hL2_eq_ev : ∀ᶠ k in atTop,
      (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv
          (xSeq k) (muHat (θ (φ k))) isEmptyElim = L2 (θ (φ k), xSeq k, muHat (θ (φ k))) := by
    filter_upwards [eventually_ge_atTop N₀] with k hk
    obtain ⟨_, hθk, hxk, hvk⟩ := hN₀ k hk
    have hdm := hd_mem k hk
    have hcd := hseg_cd (φ k) hθk hxk hvk (dSeq k) ⟨hdm.1.le, hdm.2.le⟩
    let P_k : NonlinearProgram E ιEq Empty := ⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩
    rw [P_k.lagrangianSecondDeriv_eq_sub (muHat (θ (φ k))) isEmptyElim hcd.1
      (fun i ↦ hcd.2 i) isEmptyElim]
    simp [L2, P_k, xSeq]
  have hB_tend := (hL2_cont.tendsto.comp hs_tend).congr' (hL2_eq_ev.mono fun _ h ↦ h.symm)
  have hL2_base : L2 (θ₀, x₀, μ₀) = (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ :
      NonlinearProgram E ιEq Empty).lagrangianSecondDeriv x₀ μ₀ isEmptyElim := by
    let P₀ : NonlinearProgram E ιEq Empty := ⟨obj θ₀, eqCon θ₀, isEmptyElim⟩
    rw [P₀.lagrangianSecondDeriv_eq_sub μ₀ isEmptyElim (contDiffAt_slice_of_joint obj hObj)
      (fun i ↦ contDiffAt_slice_of_joint (fun θ ↦ eqCon θ i) (hEq i)) isEmptyElim]
    simp [L2, P₀]
  have hev1 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hB_tend.prodMk_nhds hu_tend)
  have hval_tend : Tendsto (fun k ↦ (⟨obj (θ (φ k)), eqCon (θ (φ k)), isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv (xSeq k) (muHat (θ (φ k)))
          isEmptyElim (u (φ k)) (u (φ k)))
      atTop (𝓝 ((⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ :
        NonlinearProgram E ιEq Empty).lagrangianSecondDeriv x₀ μ₀ isEmptyElim u₀ u₀)) := by
    rw [← hL2_base]
    exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hev1.prodMk_nhds hu_tend)
  have hlim_le := le_of_tendsto hval_tend
    (by filter_upwards [eventually_ge_atTop N₀] with k hk; exact hd_le k hk)
  linarith [hssosc₀.pos hu₀_ker hu₀_ne]

/-- **Fiacco's parametric nonlinear programming sensitivity theorem** (Fiacco 1976, Theorem 2.1):
for an equality-constrained program $\min \{ f(\theta, x) \mid h_i(\theta, x) = 0 \}$ whose
objective and constraints are jointly $C^2$ at $(\theta_0, x_0)$, if $(x_0, \mu_0)$ satisfies KKT,
LICQ, and SSOSC at $\theta_0$, then there exist radii $\varepsilon_1, \varepsilon_2, r > 0$ and
$C^1$ maps $\hat x : \Theta \to E$ and $\hat\mu : \Theta \to \mathbb{R}^{I_{\mathrm{eq}}}$ on
$B(\theta_0, \varepsilon_1)$ passing through $(x_0, \mu_0)$ at $\theta_0$ such that for every
$\theta \in B(\theta_0, \varepsilon_1)$:
1. $(\hat x(\theta), \hat\mu(\theta))$ is a KKT point of $P(\theta)$ satisfying LICQ and SSOSC;
2. $\hat x(\theta) \in B(x_0, r)$ is a uniform strict local minimizer of $P(\theta)$ on
   $B(x_0, r)$;
3. $(\hat x(\theta), \hat\mu(\theta))$ is the unique KKT point of $P(\theta)$ within distance
   $\varepsilon_2$ of $(x_0, \mu_0)$. -/
theorem exists_parametric_contDiff_localMinOn_of_licq_ssosc
    {Θ E ιEq : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιEq]
    (obj : Θ → E → ℝ) (eqCon : Θ → ιEq → E → ℝ) (θ₀ : Θ) (x₀ : E) (μ₀ : ιEq → ℝ)
    (hObj : ContDiffAt ℝ 2 (Function.uncurry obj) (θ₀, x₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) (θ₀, x₀))
    (hkkt₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
      x₀ μ₀ isEmptyElim)
    (hlicq₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasLICQ x₀)
    (hssosc₀ : (⟨obj θ₀, eqCon θ₀, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasSSOSC
      x₀ μ₀ isEmptyElim) :
    ∃ ε₁ > 0, ∃ ε₂ > 0, ∃ r > 0, ∃ (xHat : Θ → E) (muHat : Θ → (ιEq → ℝ)),
      ContDiffOn ℝ 1 xHat (Metric.ball θ₀ ε₁) ∧
      ContDiffOn ℝ 1 muHat (Metric.ball θ₀ ε₁) ∧
      xHat θ₀ = x₀ ∧
      muHat θ₀ = μ₀ ∧
      (∀ θ ∈ Metric.ball θ₀ ε₁,
        xHat θ ∈ Metric.ball x₀ r ∧
        (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
          (xHat θ) (muHat θ) isEmptyElim ∧
        (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasLICQ (xHat θ) ∧
        (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).HasSSOSC
          (xHat θ) (muHat θ) isEmptyElim ∧
        (∀ y ∈ Metric.ball x₀ r,
          (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsFeasible y →
            obj θ (xHat θ) ≤ obj θ y) ∧
        (∀ y ∈ Metric.ball x₀ r,
          (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsFeasible y →
            y ≠ xHat θ → obj θ (xHat θ) < obj θ y)) ∧
      (∀ θ ∈ Metric.ball θ₀ ε₁, ∀ (x' : E) (μ' : ιEq → ℝ),
        (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
          x' μ' isEmptyElim →
        dist (x', μ') (x₀, μ₀) < ε₂ → x' = xHat θ ∧ μ' = muHat θ) := by
  have hΦ_cd := contDiffAt_paramKKTMap obj eqCon θ₀ x₀ μ₀ hObj hEq
  have hΦ_inv := invertible_paramKKTMap_snd obj eqCon θ₀ x₀ μ₀ hObj hEq hkkt₀ hlicq₀ hssosc₀
  let zHat : Θ → E × (ιEq → ℝ) := hΦ_cd.implicitFunction one_ne_zero hΦ_inv
  let xHat : Θ → E := fun θ ↦ (zHat θ).1
  let muHat : Θ → (ιEq → ℝ) := fun θ ↦ (zHat θ).2
  have hzHat₀ : zHat θ₀ = (x₀, μ₀) := hΦ_cd.implicitFunction_apply_self one_ne_zero hΦ_inv
  have hxHat₀ : xHat θ₀ = x₀ := congr_arg Prod.fst hzHat₀
  have hmuHat₀ : muHat θ₀ = μ₀ := congr_arg Prod.snd hzHat₀
  have hzHat_cd : ContDiffAt ℝ 1 zHat θ₀ := hΦ_cd.contDiffAt_implicitFunction one_ne_zero hΦ_inv
  have hxHat_cont : ContinuousAt xHat θ₀ := continuousAt_fst.comp hzHat_cd.continuousAt
  have hmuHat_cont : ContinuousAt muHat θ₀ := continuousAt_snd.comp hzHat_cd.continuousAt
  have hΦ₀ : paramKKTMap obj eqCon (θ₀, (x₀, μ₀)) = 0 :=
    (paramKKTMap_eq_zero_iff_isKKTPoint obj eqCon θ₀ x₀ μ₀).2 hkkt₀
  have hkkt_ev : ∀ᶠ θ in 𝓝 θ₀,
      (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
        (xHat θ) (muHat θ) isEmptyElim := by
    filter_upwards [hΦ_cd.eventually_apply_implicitFunction one_ne_zero hΦ_inv] with θ hθ
    rw [hΦ₀] at hθ
    exact (paramKKTMap_eq_zero_iff_isKKTPoint obj eqCon θ (xHat θ) (muHat θ)).1 hθ
  have huniq_ev : ∀ᶠ v : Θ × (E × (ιEq → ℝ)) in 𝓝 (θ₀, (x₀, μ₀)),
      paramKKTMap obj eqCon v = 0 ↔ zHat v.1 = v.2 := by
    simpa [hΦ₀] using hΦ_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hΦ_inv
  have hlicq_ev := eventually_hasLICQ_param obj eqCon hEq hlicq₀ hxHat_cont hxHat₀
  have hssosc_ev := eventually_hasSSOSC_param obj eqCon hObj hEq hssosc₀
    hxHat_cont hxHat₀ hmuHat_cont hmuHat₀
  obtain ⟨δ_opt, hδ_opt, r, hr, hopt⟩ := exists_uniform_strictLocalMin_param obj eqCon hObj hEq
    hssosc₀ hxHat_cont hxHat₀ hmuHat_cont hmuHat₀ hkkt_ev
  have hcd_ev : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 1 zHat θ := hzHat_cd.eventually (by norm_num)
  have hball_ev : ∀ᶠ θ in 𝓝 θ₀, xHat θ ∈ Metric.ball x₀ r :=
    (hxHat₀ ▸ hxHat_cont.tendsto).eventually (Metric.ball_mem_nhds x₀ hr)
  obtain ⟨δ_u, hδ_u, ε₂, hε₂, huniq⟩ : ∃ δ_u > 0, ∃ ε₂ > 0,
      ∀ θ, dist θ θ₀ < δ_u → ∀ z, dist z (x₀, μ₀) < ε₂ →
        (paramKKTMap obj eqCon (θ, z) = 0 ↔ zHat θ = z) := by
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at huniq_ev
    obtain ⟨p, hp, q, hq, hpq⟩ := huniq_ev
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.eventually_nhds_iff.1 hp
    obtain ⟨ε₂, hε₂, hε₂_sub⟩ := Metric.eventually_nhds_iff.1 hq
    exact ⟨δ₁, hδ₁, ε₂, hε₂, fun θ hθ z hz ↦ hpq (hδ₁_sub hθ) (hε₂_sub hz)⟩
  obtain ⟨δ_main, hδ_main, hmain⟩ := Metric.eventually_nhds_iff.1
    (hcd_ev.and (hball_ev.and (hkkt_ev.and (hlicq_ev.and hssosc_ev))))
  let ε₁ := min δ_main (min δ_opt δ_u)
  have hε₁ : 0 < ε₁ := lt_min hδ_main (lt_min hδ_opt hδ_u)
  refine ⟨ε₁, hε₁, ε₂, hε₂, r, hr, xHat, muHat, ?_, ?_, hxHat₀, hmuHat₀, ?_, ?_⟩
  · exact fun θ hθ ↦ (contDiffAt_fst.comp θ
      (hmain (lt_of_lt_of_le (Metric.mem_ball.1 hθ) (min_le_left _ _))).1).contDiffWithinAt
  · exact fun θ hθ ↦ (contDiffAt_snd.comp θ
      (hmain (lt_of_lt_of_le (Metric.mem_ball.1 hθ) (min_le_left _ _))).1).contDiffWithinAt
  · intro θ hθ
    have hθ_m : dist θ θ₀ < δ_main :=
      lt_of_lt_of_le (Metric.mem_ball.1 hθ) (min_le_left _ _)
    have hθ_o : θ ∈ Metric.ball θ₀ δ_opt :=
      Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hθ)
        ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨_, hbx, hkkt, hlicq, hssosc⟩ := hmain hθ_m
    refine ⟨hbx, hkkt, hlicq, hssosc,
      fun y hy hyf ↦ ?_,
      fun y hy hyf hyne ↦ hopt θ hθ_o y hy hyf hyne⟩
    by_cases hyx : y = xHat θ
    · rw [hyx]
    · exact (hopt θ hθ_o y hy hyf hyx).le
  · intro θ hθ x' μ' hkkt' hdist
    have hθ_u : dist θ θ₀ < δ_u :=
      lt_of_lt_of_le (Metric.mem_ball.1 hθ) ((min_le_right _ _).trans (min_le_right _ _))
    have hΦ' : paramKKTMap obj eqCon (θ, (x', μ')) = 0 :=
      (paramKKTMap_eq_zero_iff_isKKTPoint obj eqCon θ x' μ').2 hkkt'
    have hzeq := ((huniq θ hθ_u (x', μ') hdist).1 hΦ').symm
    exact ⟨congr_arg Prod.fst hzeq, congr_arg Prod.snd hzeq⟩

end FiaccoParametricSensitivity

/-! ### 3. Envelope Theorem and Right-Hand-Side / Tilt Sensitivity (Bertsekas 2014, Prop. 1.28) -/

section EnvelopeTheorem

private lemma hasFDerivAt_param_partial {Θ E F : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Θ → E → F) {θ : Θ} {x : E}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (θ, x)) :
    HasFDerivAt (fun θ' ↦ g θ' x)
      (fderiv ℝ (Function.uncurry g) (θ, x) ∘L ContinuousLinearMap.inl ℝ Θ E) θ := by
  have hinl : HasFDerivAt (fun θ' : Θ ↦ (θ', x)) (ContinuousLinearMap.inl ℝ Θ E) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const x θ)
  change HasFDerivAt (Function.uncurry g ∘ fun θ' ↦ (θ', x)) _ θ
  exact hg.hasFDerivAt.comp θ hinl

private lemma hasFDerivAt_slice_partial {Θ E F : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Θ → E → F) {θ : Θ} {x : E}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (θ, x)) :
    HasFDerivAt (g θ)
      (fderiv ℝ (Function.uncurry g) (θ, x) ∘L ContinuousLinearMap.inr ℝ Θ E) x := by
  have hinr : HasFDerivAt (fun y : E ↦ (θ, y)) (ContinuousLinearMap.inr ℝ Θ E) x :=
    (hasFDerivAt_const θ x).prodMk (hasFDerivAt_id x)
  change HasFDerivAt (Function.uncurry g ∘ fun y ↦ (θ, y)) _ x
  exact hg.hasFDerivAt.comp x hinr

/-- **Envelope theorem for parametric nonlinear programs** (Bertsekas 2014, Proposition 1.28):
if $\hat x : \Theta \to E$ is differentiable at $\theta$ and remains locally equality-feasible
around $\theta$, $f$ and each $h_i$ are jointly differentiable at $(\theta, \hat x(\theta))$, and
$(\hat x(\theta), \hat\mu(\theta))$ satisfies KKT stationarity at $\theta$, then the parametric
optimal-value function $\theta' \mapsto f(\theta', \hat x(\theta'))$ is Fr\'echet differentiable at
$\theta$ with derivative
\[
  \mathrm{D}_\theta f(\theta, \hat x(\theta))
  - \sum_{i} \hat\mu_i(\theta)\, \mathrm{D}_\theta h_i(\theta, \hat x(\theta)).
\] -/
theorem hasFDerivAt_parametricOptimalValue
    {Θ E ιEq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    {obj : Θ → E → ℝ} {eqCon : Θ → ιEq → E → ℝ}
    {xHat : Θ → E} {muHat : Θ → (ιEq → ℝ)} {θ : Θ}
    (hxHat : DifferentiableAt ℝ xHat θ)
    (hObj : DifferentiableAt ℝ (Function.uncurry obj) (θ, xHat θ))
    (hEq : ∀ i, DifferentiableAt ℝ (Function.uncurry (fun θ' ↦ eqCon θ' i)) (θ, xHat θ))
    (hfeas : ∀ᶠ θ' in 𝓝 θ, ∀ i, eqCon θ' i (xHat θ') = 0)
    (hkkt : (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
      (xHat θ) (muHat θ) isEmptyElim) :
    HasFDerivAt (fun θ' ↦ obj θ' (xHat θ'))
      (fderiv ℝ (fun θ' ↦ obj θ' (xHat θ)) θ -
        ∑ i : ιEq, muHat θ i • fderiv ℝ (fun θ' ↦ eqCon θ' i (xHat θ)) θ) θ := by
  let μ := muHat θ
  let L : Θ × E → ℝ := fun p ↦ obj p.1 p.2 - ∑ i : ιEq, μ i * eqCon p.1 i p.2
  have hL_diff : DifferentiableAt ℝ L (θ, xHat θ) :=
    hObj.fun_sub (DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_const (μ i)).mul (hEq i))
  have hcomp_diff : HasFDerivAt (fun θ' ↦ L (θ', xHat θ'))
      ((fderiv ℝ L (θ, xHat θ)).comp ((ContinuousLinearMap.id ℝ Θ).prod (fderiv ℝ xHat θ))) θ := by
    change HasFDerivAt (L ∘ fun θ' ↦ (θ', xHat θ')) _ θ
    exact hL_diff.hasFDerivAt.comp θ ((hasFDerivAt_id θ).prodMk hxHat.hasFDerivAt)
  have hev_eq : (fun θ' ↦ obj θ' (xHat θ')) =ᶠ[𝓝 θ] (fun θ' ↦ L (θ', xHat θ')) := by
    filter_upwards [hfeas] with θ' hθ'; simp [L, hθ']
  have hL_eq : (fderiv ℝ L (θ, xHat θ)).comp
        ((ContinuousLinearMap.id ℝ Θ).prod (fderiv ℝ xHat θ)) =
      fderiv ℝ (fun θ' ↦ obj θ' (xHat θ)) θ -
        ∑ i : ιEq, μ i • fderiv ℝ (fun θ' ↦ eqCon θ' i (xHat θ)) θ := by
    have hL_partial : fderiv ℝ L (θ, xHat θ) ∘L ContinuousLinearMap.inl ℝ Θ E =
        fderiv ℝ (fun θ' ↦ obj θ' (xHat θ)) θ -
          ∑ i : ιEq, μ i • fderiv ℝ (fun θ' ↦ eqCon θ' i (xHat θ)) θ := by
      have hLθ : HasFDerivAt (fun θ' ↦ L (θ', xHat θ))
          (fderiv ℝ L (θ, xHat θ) ∘L ContinuousLinearMap.inl ℝ Θ E) θ :=
        hasFDerivAt_param_partial (fun θ' y ↦ L (θ', y)) hL_diff
      have hOθ : HasFDerivAt (fun θ' ↦ obj θ' (xHat θ))
          (fderiv ℝ (fun θ' ↦ obj θ' (xHat θ)) θ) θ := by
        have h := hasFDerivAt_param_partial obj hObj; rwa [← h.fderiv] at h
      have hEθ : ∀ i, HasFDerivAt (fun θ' ↦ eqCon θ' i (xHat θ))
          (fderiv ℝ (fun θ' ↦ eqCon θ' i (xHat θ)) θ) θ := fun i ↦ by
        have h := hasFDerivAt_param_partial (fun θ' ↦ eqCon θ' i) (hEq i); rwa [← h.fderiv] at h
      exact hLθ.unique (hOθ.fun_sub (HasFDerivAt.fun_sum fun i _ ↦ (hEθ i).const_mul (μ i)))
    have hLx : fderiv ℝ L (θ, xHat θ) ∘L ContinuousLinearMap.inr ℝ Θ E = 0 := by
      have hLx1 : HasFDerivAt (fun y ↦ L (θ, y))
          (fderiv ℝ L (θ, xHat θ) ∘L ContinuousLinearMap.inr ℝ Θ E) (xHat θ) :=
        hasFDerivAt_slice_partial (fun θ' y ↦ L (θ', y)) hL_diff
      have hOx : HasFDerivAt (obj θ) (fderiv ℝ (obj θ) (xHat θ)) (xHat θ) := by
        have h := hasFDerivAt_slice_partial obj hObj; rwa [← h.fderiv] at h
      have hEx : ∀ i, HasFDerivAt (eqCon θ i) (fderiv ℝ (eqCon θ i) (xHat θ)) (xHat θ) :=
        fun i ↦ by
          have h := hasFDerivAt_slice_partial (fun θ' ↦ eqCon θ' i) (hEq i); rwa [← h.fderiv] at h
      have hLx2 : HasFDerivAt (fun y ↦ L (θ, y))
          (fderiv ℝ (obj θ) (xHat θ) - ∑ i : ιEq, μ i • fderiv ℝ (eqCon θ i) (xHat θ))
          (xHat θ) :=
        hOx.fun_sub (HasFDerivAt.fun_sum fun i _ ↦ (hEx i).const_mul (μ i))
      have hstat : fderiv ℝ (obj θ) (xHat θ) - ∑ i : ιEq, μ i • fderiv ℝ (eqCon θ i) (xHat θ) =
          0 := by simpa [Fintype.sum_empty, sub_zero] using hkkt.stationarity
      rw [hLx1.unique hLx2, hstat]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hdecomp : ((ContinuousLinearMap.id ℝ Θ).prod (fderiv ℝ xHat θ)) v =
        ContinuousLinearMap.inl ℝ Θ E v +
          ContinuousLinearMap.inr ℝ Θ E (fderiv ℝ xHat θ v) := by ext <;> simp
    rw [ContinuousLinearMap.comp_apply, hdecomp, map_add]
    change (fderiv ℝ L (θ, xHat θ) ∘L ContinuousLinearMap.inl ℝ Θ E) v +
        (fderiv ℝ L (θ, xHat θ) ∘L ContinuousLinearMap.inr ℝ Θ E) (fderiv ℝ xHat θ v) = _
    rw [hL_partial, hLx, zero_apply, add_zero]
  exact (hcomp_diff.congr_of_eventuallyEq hev_eq).congr_fderiv hL_eq

/-- $C^1$ neighborhood variant of `Optimization.hasFDerivAt_parametricOptimalValue`:
given an open parameter set $U$ on which $\hat x$ is differentiable and $(\hat x, \hat\mu)$ is a
KKT trajectory, together with joint $C^1$ regularity of $f$ and $h_i$ at $(\theta, \hat x(\theta))$,
the parametric value function has the envelope derivative at $\theta \in U$. -/
theorem hasFDerivAt_parametricOptimalValue_of_contDiffAt
    {Θ E ιEq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    {obj : Θ → E → ℝ} {eqCon : Θ → ιEq → E → ℝ}
    {xHat : Θ → E} {muHat : Θ → (ιEq → ℝ)} {U : Set Θ} {θ : Θ}
    (hU : IsOpen U) (hθ : θ ∈ U)
    (hxHat : DifferentiableAt ℝ xHat θ)
    (hObj : ContDiffAt ℝ 1 (Function.uncurry obj) (θ, xHat θ))
    (hEq : ∀ i, ContDiffAt ℝ 1 (Function.uncurry (fun θ' ↦ eqCon θ' i)) (θ, xHat θ))
    (hkkt : ∀ θ' ∈ U,
      (⟨obj θ', eqCon θ', isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
        (xHat θ') (muHat θ') isEmptyElim) :
    HasFDerivAt (fun θ' ↦ obj θ' (xHat θ'))
      (fderiv ℝ (fun θ' ↦ obj θ' (xHat θ)) θ -
        ∑ i : ιEq, muHat θ i • fderiv ℝ (fun θ' ↦ eqCon θ' i (xHat θ)) θ) θ :=
  hasFDerivAt_parametricOptimalValue hxHat (hObj.differentiableAt one_ne_zero)
    (fun i ↦ (hEq i).differentiableAt one_ne_zero)
    (Filter.Eventually.mono (hU.mem_nhds hθ) fun θ' hθ' ↦
      ((NonlinearProgram.isFeasible_iff _ _).1
        ((NonlinearProgram.isKKTPoint_iff _ _ _ _).1 (hkkt θ' hθ')).1).1)
    (hkkt θ hθ)

/-- **Right-hand-side and linear-tilt specialization of the envelope theorem** (Bertsekas 2014,
Proposition 1.28): for the parameterized program with objective $f((p, d), x) = f_0(x) -
\langle d, x\rangle$ and equality constraints $h_i((p, d), x) = c_{0, i}(x) - p_i$, the optimal
value $V(p, d) = f_0(\hat x(p, d)) - \langle d, \hat x(p, d)\rangle$ is Fr\'echet differentiable
at $(p, d)$ with derivative
\[
  (\delta p, \delta d) \longmapsto \sum_{i} \hat\mu_i(p, d)\, \delta p_i
  - \langle \hat x(p, d), \delta d \rangle.
\]
(Note: the $+\hat\mu$ sign reflects `NonlinearProgram.lagrangian`'s convention $f - \sum \mu_i h_i$,
where $h_i = c_{0, i} - p_i$ gives $\partial_{p_i} L = +\mu_i$.) -/
theorem hasFDerivAt_rhs_parametricOptimalValue
    {E ιEq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιEq]
    {f₀ : E → ℝ} {c₀ : ιEq → E → ℝ}
    {xHat : (ιEq → ℝ) × E → E} {muHat : (ιEq → ℝ) × E → (ιEq → ℝ)}
    {p : ιEq → ℝ} {d : E}
    (hf₀ : DifferentiableAt ℝ f₀ (xHat (p, d)))
    (hc₀ : ∀ i, DifferentiableAt ℝ (c₀ i) (xHat (p, d)))
    (hxHat : DifferentiableAt ℝ xHat (p, d))
    (hfeas : ∀ᶠ q in 𝓝 (p, d), ∀ i, c₀ i (xHat q) - q.1 i = 0)
    (hkkt : (⟨fun x ↦ f₀ x - ⟪d, x⟫_ℝ, fun i x ↦ c₀ i x - p i,
      isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
        (xHat (p, d)) (muHat (p, d)) isEmptyElim) :
    HasFDerivAt (fun q : (ιEq → ℝ) × E ↦ f₀ (xHat q) - ⟪q.2, xHat q⟫_ℝ)
      (((∑ i : ιEq, muHat (p, d) i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ιEq → ℝ) E)) -
        ((innerSL ℝ (xHat (p, d))).comp (ContinuousLinearMap.snd ℝ (ιEq → ℝ) E)))
      (p, d) := by
  let obj : (ιEq → ℝ) × E → E → ℝ := fun q x ↦ f₀ x - ⟪q.2, x⟫_ℝ
  let eqCon : (ιEq → ℝ) × E → ιEq → E → ℝ := fun q i x ↦ c₀ i x - q.1 i
  have hObj_diff : DifferentiableAt ℝ (Function.uncurry obj) ((p, d), xHat (p, d)) := by
    have hd1 : DifferentiableAt ℝ (fun r : ((ιEq → ℝ) × E) × E ↦ r.1.2) ((p, d), xHat (p, d)) :=
      ((ContinuousLinearMap.snd ℝ (ιEq → ℝ) E).comp
        (ContinuousLinearMap.fst ℝ ((ιEq → ℝ) × E) E)).differentiableAt
    have hinn : DifferentiableAt ℝ (fun r : ((ιEq → ℝ) × E) × E ↦ ⟪r.1.2, r.2⟫_ℝ)
        ((p, d), xHat (p, d)) := by
      change DifferentiableAt ℝ ((fun z : E × E ↦ ⟪z.1, z.2⟫_ℝ) ∘ fun r ↦ (r.1.2, r.2))
        ((p, d), xHat (p, d))
      exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).differentiableAt
        (d, xHat (p, d))).comp ((p, d), xHat (p, d)) (hd1.prodMk differentiableAt_snd)
    exact (hf₀.comp ((p, d), xHat (p, d)) differentiableAt_snd).fun_sub hinn
  have hEq_diff : ∀ i, DifferentiableAt ℝ (Function.uncurry (fun q ↦ eqCon q i))
      ((p, d), xHat (p, d)) := fun i ↦
    ((hc₀ i).comp ((p, d), xHat (p, d)) differentiableAt_snd).fun_sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ιEq → ℝ) E)).comp
          (ContinuousLinearMap.fst ℝ ((ιEq → ℝ) × E) E)).differentiableAt
  have hbase := hasFDerivAt_parametricOptimalValue (obj := obj) (eqCon := eqCon)
    hxHat hObj_diff hEq_diff hfeas hkkt
  have hd_obj : fderiv ℝ (fun q' : (ιEq → ℝ) × E ↦ obj q' (xHat (p, d))) (p, d) =
      -((innerSL ℝ (xHat (p, d))).comp (ContinuousLinearMap.snd ℝ (ιEq → ℝ) E)) := by
    let g : ((ιEq → ℝ) × E) →L[ℝ] ℝ :=
      (innerSL ℝ (xHat (p, d))).comp (ContinuousLinearMap.snd ℝ (ιEq → ℝ) E)
    have hlin : HasFDerivAt (fun q' : (ιEq → ℝ) × E ↦ ⟪q'.2, xHat (p, d)⟫_ℝ) g (p, d) := by
      rw [show (fun q' : (ιEq → ℝ) × E ↦ ⟪q'.2, xHat (p, d)⟫_ℝ) = g by
        ext q'; simp [g, real_inner_comm]]
      exact g.hasFDerivAt
    exact (((hasFDerivAt_const (f₀ (xHat (p, d))) (p, d)).fun_sub hlin).congr_fderiv
      (zero_sub g)).fderiv
  have hd_eq : ∀ i : ιEq,
      fderiv ℝ (fun q' : (ιEq → ℝ) × E ↦ eqCon q' i (xHat (p, d))) (p, d) =
      -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ιEq → ℝ) E)) := fun i ↦ by
    let l : ((ιEq → ℝ) × E) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ιEq → ℝ) E)
    exact (((hasFDerivAt_const (c₀ i (xHat (p, d))) (p, d)).fun_sub l.hasFDerivAt).congr_fderiv
      (zero_sub l)).fderiv
  refine hbase.congr_fderiv ?_
  rw [hd_obj]; simp only [hd_eq, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  exact ContinuousLinearMap.ext fun q ↦ by simp [add_comm, sub_eq_add_neg]

/-- Right-hand-side (`p`-slice) specialization of `hasFDerivAt_rhs_parametricOptimalValue`:
holding the linear tilt `d` fixed, the optimal value has Fr\'echet derivative
$\delta p \mapsto \sum_i \hat\mu_i(p, d)\, \delta p_i$ at `p`. -/
theorem hasFDerivAt_rhs_parametricOptimalValue_p
    {E ιEq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιEq]
    {f₀ : E → ℝ} {c₀ : ιEq → E → ℝ}
    {xHat : (ιEq → ℝ) × E → E} {muHat : (ιEq → ℝ) × E → (ιEq → ℝ)}
    {p : ιEq → ℝ} {d : E}
    (hf₀ : DifferentiableAt ℝ f₀ (xHat (p, d)))
    (hc₀ : ∀ i, DifferentiableAt ℝ (c₀ i) (xHat (p, d)))
    (hxHat : DifferentiableAt ℝ xHat (p, d))
    (hfeas : ∀ᶠ q in 𝓝 (p, d), ∀ i, c₀ i (xHat q) - q.1 i = 0)
    (hkkt : (⟨fun x ↦ f₀ x - ⟪d, x⟫_ℝ, fun i x ↦ c₀ i x - p i,
      isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
        (xHat (p, d)) (muHat (p, d)) isEmptyElim) :
    HasFDerivAt (fun p' : ιEq → ℝ ↦ f₀ (xHat (p', d)) - ⟪d, xHat (p', d)⟫_ℝ)
      (∑ i : ιEq, muHat (p, d) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) i) p := by
  have hfull := hasFDerivAt_rhs_parametricOptimalValue hf₀ hc₀ hxHat hfeas hkkt
  have hinl : HasFDerivAt (fun p' : ιEq → ℝ ↦ (p', d)) (ContinuousLinearMap.inl ℝ (ιEq → ℝ) E) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const d p)
  refine (hfull.comp p hinl).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun dp ↦ by simp

/-- Linear-tilt (`d`-slice) specialization of `hasFDerivAt_rhs_parametricOptimalValue`:
holding the constraint right-hand side `p` fixed, the optimal value has Fr\'echet derivative
$\delta d \mapsto -\langle \hat x(p, d), \delta d \rangle$ at `d`. -/
theorem hasFDerivAt_rhs_parametricOptimalValue_d
    {E ιEq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιEq]
    {f₀ : E → ℝ} {c₀ : ιEq → E → ℝ}
    {xHat : (ιEq → ℝ) × E → E} {muHat : (ιEq → ℝ) × E → (ιEq → ℝ)}
    {p : ιEq → ℝ} {d : E}
    (hf₀ : DifferentiableAt ℝ f₀ (xHat (p, d)))
    (hc₀ : ∀ i, DifferentiableAt ℝ (c₀ i) (xHat (p, d)))
    (hxHat : DifferentiableAt ℝ xHat (p, d))
    (hfeas : ∀ᶠ q in 𝓝 (p, d), ∀ i, c₀ i (xHat q) - q.1 i = 0)
    (hkkt : (⟨fun x ↦ f₀ x - ⟪d, x⟫_ℝ, fun i x ↦ c₀ i x - p i,
      isEmptyElim⟩ : NonlinearProgram E ιEq Empty).IsKKTPoint
        (xHat (p, d)) (muHat (p, d)) isEmptyElim) :
    HasFDerivAt (fun d' : E ↦ f₀ (xHat (p, d')) - ⟪d', xHat (p, d')⟫_ℝ)
      (-(innerSL ℝ (xHat (p, d)))) d := by
  have hfull := hasFDerivAt_rhs_parametricOptimalValue hf₀ hc₀ hxHat hfeas hkkt
  have hinr : HasFDerivAt (fun d' : E ↦ (p, d')) (ContinuousLinearMap.inr ℝ (ιEq → ℝ) E) d :=
    (hasFDerivAt_const p d).prodMk (hasFDerivAt_id d)
  exact (hfull.comp d hinr).congr_fderiv (ContinuousLinearMap.ext fun dd ↦ by simp)

end EnvelopeTheorem

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private abbrev proj2 (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

/-- **Positive `EuclideanSpace ℝ (Fin 2)` sensitivity witness (perturbed unit circle)**:
for $\min \{ \tfrac{1}{2}((y_0 - 2)^2 + y_1^2) \mid \tfrac{1}{2}(y_0^2 + y_1^2 - 1) - \theta = 0 \}$
at $\theta_0 = 0$, $x_0 = (1, 0)$, $\mu_0 = -1$, all hypotheses of Fiacco's theorem hold; the
implicit $C^1$ KKT branch coincides near $0$ with $\hat x(\theta) = (\sqrt{1 + 2\theta}, 0)$ and
$\hat\mu(\theta) = 1 - 2 / \sqrt{1 + 2\theta}$, and the envelope theorem evaluates the derivative of
the optimal value at $\theta_0 = 0$ as $-1$. -/
theorem exists_parametric_unit_circle_sensitivity_fin2 :
    let obj : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ y ↦ (1 / 2 : ℝ) * ((y 0 - 2) ^ 2 + (y 1) ^ 2)
    let eqCon : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun θ _ y ↦ (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 - 1) - θ
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let μ₀ : Fin 1 → ℝ := fun _ ↦ -1
    ∃ (ε₁ : ℝ), 0 < ε₁ ∧ ∃ (r : ℝ), 0 < r ∧
      ∃ (xHat : ℝ → EuclideanSpace ℝ (Fin 2)) (muHat : ℝ → (Fin 1 → ℝ)),
      ContDiffOn ℝ 1 xHat (Metric.ball 0 ε₁) ∧
      ContDiffOn ℝ 1 muHat (Metric.ball 0 ε₁) ∧
      xHat 0 = x₀ ∧
      muHat 0 = μ₀ ∧
      (∀ θ ∈ Metric.ball 0 ε₁,
        xHat θ ∈ Metric.ball x₀ r ∧
        (⟨obj θ, eqCon θ, isEmptyElim⟩ :
          NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsKKTPoint
            (xHat θ) (muHat θ) isEmptyElim ∧
        (⟨obj θ, eqCon θ, isEmptyElim⟩ :
          NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).HasLICQ (xHat θ) ∧
        (⟨obj θ, eqCon θ, isEmptyElim⟩ :
          NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).HasSSOSC
            (xHat θ) (muHat θ) isEmptyElim ∧
        (∀ y ∈ Metric.ball x₀ r,
          (⟨obj θ, eqCon θ, isEmptyElim⟩ :
            NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsFeasible y →
              obj θ (xHat θ) ≤ obj θ y)) ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ),
        xHat θ = WithLp.toLp 2 ![Real.sqrt (1 + 2 * θ), 0] ∧
        muHat θ 0 = 1 - 2 / Real.sqrt (1 + 2 * θ)) ∧
      HasFDerivAt (fun θ ↦ obj θ (xHat θ)) (-ContinuousLinearMap.id ℝ ℝ) 0 := by
  intro obj eqCon x₀ μ₀
  let R2 := EuclideanSpace ℝ (Fin 2)
  have hx0 : x₀ 0 = 1 := rfl
  have hx1 : x₀ 1 = 0 := rfl
  have hObj_cd : ContDiff ℝ 2 (Function.uncurry obj) := by
    change ContDiff ℝ 2 (fun p : ℝ × R2 ↦ (1 / 2 : ℝ) * ((proj2 0 p.2 - 2) ^ 2 + (proj2 1 p.2) ^ 2))
    exact contDiff_const.mul
      ((((proj2 0).contDiff.comp contDiff_snd).sub contDiff_const).pow 2 |>.add
        (((proj2 1).contDiff.comp contDiff_snd).pow 2))
  have hEq_cd : ∀ i : Fin 1, ContDiff ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) := fun _ ↦ by
    change ContDiff ℝ 2
      (fun p : ℝ × R2 ↦ (1 / 2 : ℝ) * ((proj2 0 p.2) ^ 2 + (proj2 1 p.2) ^ 2 - 1) - p.1)
    exact (contDiff_const.mul
      ((((((proj2 0).contDiff.comp contDiff_snd).pow 2).add
        (((proj2 1).contDiff.comp contDiff_snd).pow 2)).sub contDiff_const))).sub contDiff_fst
  have hf_d : ∀ (θ : ℝ) (y : R2),
      fderiv ℝ (obj θ) y = (y 0 - 2) • proj2 0 + (y 1) • proj2 1 := fun θ y ↦ by
    have h1 : HasFDerivAt (fun z : R2 ↦ (z 0 - 2) ^ 2) ((2 * (y 0 - 2)) • proj2 0) y := by
      simpa [pow_one, mul_comm] using ((proj2 0).hasFDerivAt.sub_const (2 : ℝ)).pow 2
    exact (((h1.fun_add (hasFDerivAt_coord_sq 1 y)).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp; ring)).fderiv
  have hg_d : ∀ (θ : ℝ) (y : R2),
      fderiv ℝ (eqCon θ 0) y = (y 0) • proj2 0 + (y 1) • proj2 1 := fun θ y ↦ by
    have h1 := ((hasFDerivAt_coord_sq 0 y).fun_add (hasFDerivAt_coord_sq 1 y)).sub_const (1 : ℝ)
    exact (((h1.const_mul (1 / 2 : ℝ)).sub_const θ).congr_fderiv (by ext v; simp; ring)).fderiv
  let P₀ : NonlinearProgram R2 (Fin 1) Empty := ⟨obj 0, eqCon 0, isEmptyElim⟩
  have hkkt₀ : P₀.IsKKTPoint x₀ μ₀ isEmptyElim := by
    rw [P₀.isKKTPoint_iff, P₀.isFeasible_iff]
    refine ⟨⟨fun _ ↦ by dsimp [P₀, eqCon]; rw [hx0, hx1]; norm_num, isEmptyElim⟩,
      isEmptyElim, isEmptyElim, ?_⟩
    simp only [P₀, hf_d, hg_d, hx0, hx1, μ₀, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fintype.sum_empty, sub_zero]
    ext v; simp; ring
  have hlicq₀ : P₀.HasLICQ x₀ := by
    rw [P₀.hasLICQ_iff_forall_sum_eq_zero x₀]; intro μ' _ _ hsum
    have hev := congr_arg (fun L : StrongDual ℝ R2 ↦ L x₀) hsum
    simp only [P₀, hg_d, hx0, hx1, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fintype.sum_empty, add_zero, smul_apply, smul_eq_mul,
      zero_apply] at hev
    have hμ0 : μ' 0 = 0 := by
      change μ' 0 * (1 * proj2 0 x₀ + 0 * proj2 1 x₀) = 0 at hev
      rw [show proj2 0 x₀ = 1 from hx0, show proj2 1 x₀ = 0 from hx1] at hev; linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext isEmptyElim⟩
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P₀.lagrangian z μ₀ isEmptyElim) y) =
      fun y : R2 ↦ (2 * y 0 - 2) • proj2 0 + (2 * y 1) • proj2 1 := by
    ext y v
    rw [P₀.fderiv_lagrangian μ₀ isEmptyElim
      ((contDiffAt_slice_of_joint obj (hObj_cd.contDiffAt (x := (0, y)))).differentiableAt
        (by norm_num))
      (fun i ↦ (contDiffAt_slice_of_joint (fun θ ↦ eqCon θ i)
        ((hEq_cd i).contDiffAt (x := (0, y)))).differentiableAt (by norm_num)) isEmptyElim]
    simp [P₀, hf_d, hg_d, μ₀]; ring
  have hL2 : P₀.lagrangianSecondDeriv x₀ μ₀ isEmptyElim =
      ((2 : ℝ) • proj2 0).smulRight (proj2 0) + ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
    rw [P₀.lagrangianSecondDeriv_def, hL_d]
    exact (((((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).sub_const (2 : ℝ)).smul_const
      (proj2 0)).fun_add (((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 1))).fderiv
  have hssosc₀ : P₀.HasSSOSC x₀ μ₀ isEmptyElim := fun p _ hne ↦ by
    rw [hL2, show (((2 : ℝ) • proj2 0).smulRight (proj2 0) +
        ((2 : ℝ) • proj2 1).smulRight (proj2 1)) p p = 2 * (p 0) ^ 2 + 2 * (p 1) ^ 2 by simp; ring]
    by_cases h0 : p 0 = 0
    · have h1 : p 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> [exact h0; exact h1])
      linarith [sq_nonneg (p 0), sq_pos_of_ne_zero h1]
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (p 1)]
  obtain ⟨ε₁, hε₁, ε₂, hε₂, r, hr, xHat, muHat, hcdx, hcdμ, hxHat₀, hmuHat₀, hprops, huniq⟩ :=
    exists_parametric_contDiff_localMinOn_of_licq_ssosc obj eqCon 0 x₀ μ₀
      hObj_cd.contDiffAt (fun i ↦ (hEq_cd i).contDiffAt) hkkt₀ hlicq₀ hssosc₀
  refine ⟨ε₁, hε₁, r, hr, xHat, muHat, hcdx, hcdμ, hxHat₀, hmuHat₀,
    fun θ hθ ↦ ⟨(hprops θ hθ).1, (hprops θ hθ).2.1, (hprops θ hθ).2.2.1,
      (hprops θ hθ).2.2.2.1, (hprops θ hθ).2.2.2.2.1⟩, ?_, ?_⟩
  · let xBr : ℝ → R2 := fun θ ↦ WithLp.toLp 2 ![Real.sqrt (1 + 2 * θ), 0]
    let μBr : ℝ → (Fin 1 → ℝ) := fun θ _ ↦ 1 - 2 / Real.sqrt (1 + 2 * θ)
    have hsqrt_cont : ContinuousAt (fun θ : ℝ ↦ Real.sqrt (1 + 2 * θ)) 0 :=
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt).sqrt
    have hxBr_cont : ContinuousAt xBr 0 := by
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
      have hc : ContinuousAt (fun θ : ℝ ↦ ![Real.sqrt (1 + 2 * θ), (0 : ℝ)]) 0 :=
        continuousAt_pi.2 fun i ↦ by fin_cases i <;> [exact hsqrt_cont; exact continuousAt_const]
      exact e.symm.continuous.continuousAt.comp hc
    have hμBr_cont : ContinuousAt μBr 0 :=
      continuousAt_pi.2 fun _ ↦ continuousAt_const.sub (continuousAt_const.div hsqrt_cont
        (by norm_num))
    have hxBr₀ : xBr 0 = x₀ := by ext i; fin_cases i <;> simp [xBr, x₀]
    have hμBr₀ : μBr 0 = μ₀ := by ext i; simp [μBr, μ₀]; norm_num
    have hdist_ev : ∀ᶠ θ in 𝓝 (0 : ℝ), dist (xBr θ, μBr θ) (x₀, μ₀) < ε₂ := by
      have ht : Tendsto (fun θ ↦ (xBr θ, μBr θ)) (𝓝 (0 : ℝ)) (𝓝 (x₀, μ₀)) := by
        simpa [hxBr₀, hμBr₀] using (hxBr_cont.prodMk hμBr_cont).tendsto
      exact ht.eventually (Metric.ball_mem_nhds (x₀, μ₀) hε₂)
    have hpos_ev : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < 1 + 2 * θ := by
      have hc : ContinuousAt (fun θ : ℝ ↦ 1 + 2 * θ) 0 :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      exact hc.tendsto.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 + 2 * 0))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₁, hdist_ev, hpos_ev] with θ hθb hdb hpos
    have hsq : Real.sqrt (1 + 2 * θ) ^ 2 = 1 + 2 * θ := Real.sq_sqrt hpos.le
    have hne0 : Real.sqrt (1 + 2 * θ) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hkk_br : (⟨obj θ, eqCon θ, isEmptyElim⟩ : NonlinearProgram R2 (Fin 1) Empty).IsKKTPoint
        (xBr θ) (μBr θ) isEmptyElim := by
      rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff]
      have hx0' : xBr θ 0 = Real.sqrt (1 + 2 * θ) := rfl
      have hx1' : xBr θ 1 = 0 := rfl
      refine ⟨⟨fun _ ↦ by dsimp [eqCon]; rw [hx0', hx1', hsq]; ring, isEmptyElim⟩,
        isEmptyElim, isEmptyElim, ?_⟩
      simp only [hf_d, hg_d, hx0', hx1', μBr, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Fintype.sum_empty, sub_zero]
      ext v; simp; field_simp [hne0]; ring
    obtain ⟨hx_eq, hμ_eq⟩ := huniq θ hθb (xBr θ) (μBr θ) hkk_br hdb
    exact ⟨hx_eq.symm, by rw [← hμ_eq]⟩
  · have hdiff_x : DifferentiableAt ℝ xHat 0 :=
      (hcdx.contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt one_ne_zero
    have henv := hasFDerivAt_parametricOptimalValue_of_contDiffAt
      (U := Metric.ball 0 ε₁) Metric.isOpen_ball (Metric.mem_ball_self hε₁)
      hdiff_x ((hObj_cd.contDiffAt).of_le one_le_two)
      (fun i ↦ ((hEq_cd i).contDiffAt).of_le one_le_two) (fun θ hθ ↦ (hprops θ hθ).2.1)
    refine henv.congr_fderiv ?_
    have hfd1 : fderiv ℝ (fun θ' : ℝ ↦ obj θ' (xHat 0)) 0 = 0 :=
      (hasFDerivAt_const (obj 0 (xHat 0)) (0 : ℝ)).fderiv
    have hfd2 : fderiv ℝ (fun θ' : ℝ ↦ eqCon θ' 0 x₀) 0 = -ContinuousLinearMap.id ℝ ℝ :=
      (((hasFDerivAt_const ((1 / 2 : ℝ) * ((x₀ 0) ^ 2 + (x₀ 1) ^ 2 - 1)) (0 : ℝ)).fun_sub
        (hasFDerivAt_id (0 : ℝ))).congr_fderiv (zero_sub _)).fderiv
    rw [hfd1, zero_sub, hxHat₀, hmuHat₀]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hfd2, μ₀]
    exact ContinuousLinearMap.ext fun t ↦ by simp

/-- **Sharpness witness dropping LICQ on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ \tfrac{1}{2}(y_0^2 + y_1^2) \mid y_0^2 + y_1^2 - \theta = 0 \}$ at $\theta_0 = 0$,
$x_0 = (0, 0)$, $\mu_0 = 0$, the data are $C^2$ and satisfy KKT and SSOSC (on the full space
$\mathbb{R}^2$), whereas LICQ fails at $x_0$: consequently multiplier uniqueness fails in every
neighborhood of $\mu_0$ at $\theta = 0$, and for every $\theta < 0$ the feasible set is empty so
no parametric feasible curve exists on any open ball around $\theta_0 = 0$. -/
theorem exists_parametric_no_licq_no_feasible_and_nonunique_fin2 :
    let obj : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2)
    let eqCon : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun θ _ y ↦ (y 0) ^ 2 + (y 1) ^ 2 - θ
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₀ : Fin 1 → ℝ := 0
    ContDiff ℝ 2 (Function.uncurry obj) ∧
    (∀ i, ContDiff ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i))) ∧
    (⟨obj 0, eqCon 0, isEmptyElim⟩ :
      NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsKKTPoint x₀ μ₀ isEmptyElim ∧
    (⟨obj 0, eqCon 0, isEmptyElim⟩ :
      NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).HasSSOSC x₀ μ₀ isEmptyElim ∧
    ¬ (⟨obj 0, eqCon 0, isEmptyElim⟩ :
      NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).HasLICQ x₀ ∧
    (∀ ε₂ : ℝ, 0 < ε₂ → ∃ μ' : Fin 1 → ℝ, μ' ≠ μ₀ ∧ dist (x₀, μ') (x₀, μ₀) < ε₂ ∧
      (⟨obj 0, eqCon 0, isEmptyElim⟩ :
        NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsKKTPoint x₀ μ' isEmptyElim) ∧
    (∀ θ < (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin 2),
      ¬ (⟨obj θ, eqCon θ, isEmptyElim⟩ :
        NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsFeasible y) := by
  intro obj eqCon x₀ μ₀
  let R2 := EuclideanSpace ℝ (Fin 2)
  have hObj_cd : ContDiff ℝ 2 (Function.uncurry obj) := by
    change ContDiff ℝ 2 (fun p : ℝ × R2 ↦ (1 / 2 : ℝ) * ((proj2 0 p.2) ^ 2 + (proj2 1 p.2) ^ 2))
    exact contDiff_const.mul
      ((((proj2 0).contDiff.comp contDiff_snd).pow 2).add
        (((proj2 1).contDiff.comp contDiff_snd).pow 2))
  have hEq_cd : ∀ i : Fin 1, ContDiff ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) := fun _ ↦ by
    change ContDiff ℝ 2 (fun p : ℝ × R2 ↦ (proj2 0 p.2) ^ 2 + (proj2 1 p.2) ^ 2 - p.1)
    exact ((((proj2 0).contDiff.comp contDiff_snd).pow 2).add
      (((proj2 1).contDiff.comp contDiff_snd).pow 2)).sub contDiff_fst
  have hf_d : ∀ y : R2, fderiv ℝ (obj 0) y = (y 0) • proj2 0 + (y 1) • proj2 1 := fun y ↦
    (((hasFDerivAt_coord_sq 0 y).fun_add (hasFDerivAt_coord_sq 1 y)).const_mul (1 / 2 : ℝ)
      |>.congr_fderiv (by ext v; simp; ring)).fderiv
  have hg_d : ∀ y : R2, fderiv ℝ (eqCon 0 0) y = (2 * y 0) • proj2 0 + (2 * y 1) • proj2 1 :=
    fun y ↦ (((hasFDerivAt_coord_sq 0 y).fun_add (hasFDerivAt_coord_sq 1 y)).sub_const 0).fderiv
  let P₀ : NonlinearProgram R2 (Fin 1) Empty := ⟨obj 0, eqCon 0, isEmptyElim⟩
  have hkkt_all : ∀ μ' : Fin 1 → ℝ, P₀.IsKKTPoint x₀ μ' isEmptyElim := fun μ' ↦ by
    rw [P₀.isKKTPoint_iff, P₀.isFeasible_iff]
    refine ⟨⟨fun _ ↦ by dsimp [P₀, eqCon, x₀]; norm_num, isEmptyElim⟩,
      isEmptyElim, isEmptyElim, ?_⟩
    simp only [P₀, hf_d, hg_d, x₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fintype.sum_empty, sub_zero]
    ext v; simp
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P₀.lagrangian z μ₀ isEmptyElim) y) =
      fun y : R2 ↦ (y 0) • proj2 0 + (y 1) • proj2 1 := by
    ext y v
    rw [P₀.fderiv_lagrangian μ₀ isEmptyElim
      ((contDiffAt_slice_of_joint obj (hObj_cd.contDiffAt (x := (0, y)))).differentiableAt
        (by norm_num))
      (fun i ↦ (contDiffAt_slice_of_joint (fun θ ↦ eqCon θ i)
        ((hEq_cd i).contDiffAt (x := (0, y)))).differentiableAt (by norm_num)) isEmptyElim]
    simp [P₀, hf_d, μ₀]
  have hL2 : P₀.lagrangianSecondDeriv x₀ μ₀ isEmptyElim =
      (proj2 0).smulRight (proj2 0) + (proj2 1).smulRight (proj2 1) := by
    rw [P₀.lagrangianSecondDeriv_def, hL_d]
    exact (((proj2 0).hasFDerivAt.smul_const (proj2 0)).fun_add
      ((proj2 1).hasFDerivAt.smul_const (proj2 1))).fderiv
  have hssosc₀ : P₀.HasSSOSC x₀ μ₀ isEmptyElim := fun p _ hne ↦ by
    rw [hL2, show ((proj2 0).smulRight (proj2 0) + (proj2 1).smulRight (proj2 1)) p p =
        (p 0) ^ 2 + (p 1) ^ 2 by simp; ring]
    by_cases h0 : p 0 = 0
    · have h1 : p 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> [exact h0; exact h1])
      linarith [sq_nonneg (p 0), sq_pos_of_ne_zero h1]
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (p 1)]
  have hnolicq : ¬ P₀.HasLICQ x₀ := fun hlicq ↦ by
    rw [P₀.hasLICQ_iff_forall_sum_eq_zero x₀] at hlicq
    have hsum : (∑ i : Fin 1, (1 : ℝ) • fderiv ℝ (P₀.eqCon i) x₀) +
        (∑ j : Empty, (j.elim : ℝ) • fderiv ℝ (P₀.ineqCon j) x₀) = 0 := by
      simp only [P₀, hg_d, x₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fintype.sum_empty, add_zero]
      ext v; simp
    have hzero : (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 :=
      (hlicq (fun _ ↦ 1) (fun j ↦ j.elim) (fun j _ ↦ j.elim) hsum).1
    have := congr_fun hzero 0
    norm_num at this
  refine ⟨hObj_cd, hEq_cd, hkkt_all μ₀, hssosc₀, hnolicq, fun ε₂ hε₂ ↦ ?_, fun θ hθ y hy ↦ ?_⟩
  · refine ⟨fun _ ↦ ε₂ / 2, fun h ↦ ?_, ?_, hkkt_all _⟩
    · have := congr_fun h 0
      simp only [μ₀, Pi.zero_apply] at this; linarith
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      have hle : ‖(fun _ : Fin 1 ↦ ε₂ / 2)‖ ≤ ε₂ / 2 :=
        (pi_norm_le_iff_of_nonneg (half_pos hε₂).le).2 fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (half_pos hε₂)]
      linarith [half_lt_self hε₂]
  · have he := ((NonlinearProgram.isFeasible_iff _ _).1 hy).1 0
    dsimp [eqCon] at he; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- **Sharpness witness dropping SSOSC on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ \tfrac{1}{4} y_0^4 + \tfrac{1}{2} y_1^2 - \theta y_0 \mid y_1 = 0 \}$ at
$\theta_0 = 0$, $x_0 = (0, 0)$, $\mu_0 = 0$, the data are $C^2$, $(x_0, \mu_0)$ satisfies KKT and
LICQ and is a strict global minimizer at $\theta_0 = 0$, whereas SSOSC fails along $(1, 0)$:
consequently every KKT branch satisfies $\hat x(\theta)_0^3 = \theta$, so no map
$\hat x : \mathbb{R} \to \mathbb{R}^2$ differentiable at $0$ with $\hat x(0) = 0$ can be a KKT
trajectory on a neighborhood of $\theta_0 = 0$. -/
theorem exists_parametric_no_ssosc_nondiff_kkt_fin2 :
    let obj : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun θ y ↦ (1 / 4 : ℝ) * (y 0) ^ 4 + (1 / 2 : ℝ) * (y 1) ^ 2 - θ * y 0
    let eqCon : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ y ↦ y 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₀ : Fin 1 → ℝ := 0
    ContDiff ℝ 2 (Function.uncurry obj) ∧
    (∀ i, ContDiff ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i))) ∧
    (⟨obj 0, eqCon 0, isEmptyElim⟩ :
      NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsKKTPoint x₀ μ₀ isEmptyElim ∧
    (⟨obj 0, eqCon 0, isEmptyElim⟩ :
      NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).HasLICQ x₀ ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), y ≠ x₀ →
      (⟨obj 0, eqCon 0, isEmptyElim⟩ :
        NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsFeasible y →
      obj 0 x₀ < obj 0 y) ∧
    ¬ (⟨obj 0, eqCon 0, isEmptyElim⟩ :
      NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).HasSSOSC x₀ μ₀ isEmptyElim ∧
    ∀ (xHat : ℝ → EuclideanSpace ℝ (Fin 2)), xHat 0 = x₀ → DifferentiableAt ℝ xHat 0 →
      ¬ ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ μ : Fin 1 → ℝ,
        (⟨obj θ, eqCon θ, isEmptyElim⟩ :
          NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty).IsKKTPoint
            (xHat θ) μ isEmptyElim := by
  intro obj eqCon x₀ μ₀
  let R2 := EuclideanSpace ℝ (Fin 2)
  have hObj_cd : ContDiff ℝ 2 (Function.uncurry obj) := by
    change ContDiff ℝ 2 (fun p : ℝ × R2 ↦
      (1 / 4 : ℝ) * (proj2 0 p.2) ^ 4 + (1 / 2 : ℝ) * (proj2 1 p.2) ^ 2 - p.1 * proj2 0 p.2)
    exact ((contDiff_const.mul (((proj2 0).contDiff.comp contDiff_snd).pow 4)).add
      (contDiff_const.mul (((proj2 1).contDiff.comp contDiff_snd).pow 2))).sub
      (contDiff_fst.mul ((proj2 0).contDiff.comp contDiff_snd))
  have hEq_cd : ∀ i : Fin 1, ContDiff ℝ 2 (Function.uncurry (fun θ ↦ eqCon θ i)) := fun _ ↦ by
    change ContDiff ℝ 2 (fun p : ℝ × R2 ↦ proj2 1 p.2)
    exact (proj2 1).contDiff.comp contDiff_snd
  have hf_d : ∀ (θ : ℝ) (y : R2),
      fderiv ℝ (obj θ) y = ((y 0) ^ 3 - θ) • proj2 0 + (y 1) • proj2 1 := fun θ y ↦ by
    have h1 : HasFDerivAt (fun z : R2 ↦ (1 / 4 : ℝ) * (z 0) ^ 4)
        (((y 0) ^ 3) • proj2 0) y :=
      (((proj2 0).hasFDerivAt.pow 4).const_mul (1 / 4 : ℝ)).congr_fderiv
        (by ext v; simp; ring)
    have h2 : HasFDerivAt (fun z : R2 ↦ (1 / 2 : ℝ) * (z 1) ^ 2) ((y 1) • proj2 1) y :=
      ((hasFDerivAt_coord_sq 1 y).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp; ring)
    have h3 : HasFDerivAt (fun z : R2 ↦ θ * z 0) (θ • proj2 0) y :=
      (proj2 0).hasFDerivAt.const_mul θ
    exact (((h1.fun_add h2).fun_sub h3).congr_fderiv (by ext v; simp; ring)).fderiv
  have hg_d : ∀ (θ : ℝ) (y : R2), fderiv ℝ (eqCon θ 0) y = proj2 1 := fun _ _ ↦
    (proj2 1).hasFDerivAt.fderiv
  let P₀ : NonlinearProgram R2 (Fin 1) Empty := ⟨obj 0, eqCon 0, isEmptyElim⟩
  have hkkt₀ : P₀.IsKKTPoint x₀ μ₀ isEmptyElim := by
    rw [P₀.isKKTPoint_iff, P₀.isFeasible_iff]
    refine ⟨⟨fun _ ↦ rfl, isEmptyElim⟩, isEmptyElim, isEmptyElim, ?_⟩
    simp only [P₀, hf_d, hg_d, x₀, μ₀, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fintype.sum_empty, sub_zero]
    ext v; simp
  have hlicq₀ : P₀.HasLICQ x₀ := by
    rw [P₀.hasLICQ_iff_forall_sum_eq_zero x₀]
    intro μ' _ _ hsum
    have hev := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![0, 1])) hsum
    simp only [P₀, hg_d, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fintype.sum_empty, add_zero, smul_apply, smul_eq_mul, zero_apply] at hev
    have hμ0 : μ' 0 = 0 := by
      have hp1 : proj2 1 (WithLp.toLp 2 ![0, 1]) = 1 := rfl
      change μ' 0 * proj2 1 (WithLp.toLp 2 ![0, 1]) = 0 at hev
      rw [hp1, mul_one] at hev; exact hev
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext isEmptyElim⟩
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P₀.lagrangian z μ₀ isEmptyElim) y) =
      fun y : R2 ↦ ((y 0) ^ 3) • proj2 0 + (y 1) • proj2 1 := by
    ext y v
    have hO : DifferentiableAt ℝ P₀.obj y :=
      (contDiffAt_slice_of_joint obj (hObj_cd.contDiffAt (x := (0, y)))).differentiableAt
        (by norm_num)
    have hE : ∀ i, DifferentiableAt ℝ (P₀.eqCon i) y := fun i ↦
      (contDiffAt_slice_of_joint (fun θ ↦ eqCon θ i)
        ((hEq_cd i).contDiffAt (x := (0, y)))).differentiableAt (by norm_num)
    rw [P₀.fderiv_lagrangian μ₀ isEmptyElim hO hE isEmptyElim]
    simp [P₀, hf_d, μ₀]
  have hnossosc : ¬ P₀.HasSSOSC x₀ μ₀ isEmptyElim := fun hssosc ↦ by
    let e0 : R2 := WithLp.toLp 2 ![1, 0]
    have hk : e0 ∈ P₀.activeKernel x₀ := (P₀.mem_activeKernel_iff).2 ⟨fun i ↦ by
      fin_cases i; change fderiv ℝ (eqCon 0 0) x₀ e0 = 0; rw [hg_d 0 x₀]; rfl, isEmptyElim⟩
    have hne : e0 ≠ 0 := fun h0 ↦ by
      have : (1 : ℝ) = 0 := congr_arg (fun v : R2 ↦ v 0) h0; norm_num at this
    have hL2_0 : P₀.lagrangianSecondDeriv x₀ μ₀ isEmptyElim =
        (proj2 1).smulRight (proj2 1) := by
      rw [P₀.lagrangianSecondDeriv_def, hL_d]
      have h1 : HasFDerivAt (fun y : R2 ↦ ((y 0) ^ 3) • proj2 0) (0 : R2 →L[ℝ] StrongDual ℝ R2)
          x₀ := by
        have hpow : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 3) (0 : R2 →L[ℝ] ℝ) x₀ := by
          simpa [x₀] using ((proj2 0).hasFDerivAt (x := x₀)).pow 3
        simpa [x₀] using hpow.smul_const (proj2 0)
      exact ((h1.fun_add ((proj2 1).hasFDerivAt.smul_const (proj2 1))).congr_fderiv
        (by ext u v; simp)).fderiv
    have hp := hssosc.pos hk hne
    rw [hL2_0] at hp
    have hp_z : ((proj2 1).smulRight (proj2 1)) e0 e0 = 0 := by simp [e0]
    linarith
  refine ⟨hObj_cd, hEq_cd, hkkt₀, hlicq₀, fun y hy _ ↦ ?_, hnossosc,
    fun xHat hxHat₀ hxHat_diff hkkt_ev ↦ ?_⟩
  · have hne01 : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hy (by ext i; fin_cases i <;> [simpa [x₀] using h.1; simpa [x₀] using h.2])
    have hobj0 : obj 0 x₀ = 0 := by simp [obj, x₀]
    rw [hobj0]; dsimp [obj]; simp only [zero_mul, sub_zero]
    rcases hne01 with h0 | h1
    · have hsq : 0 < (y 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_pos_of_pos hsq, sq_nonneg (y 1)]
    · have hp4 : 0 ≤ (y 0) ^ 4 := by
        rw [show (y 0) ^ 4 = ((y 0) ^ 2) ^ 2 by ring]; exact sq_nonneg _
      linarith [sq_pos_of_ne_zero h1]
  · let g : ℝ → ℝ := fun θ ↦ xHat θ 0
    have hg_diff : DifferentiableAt ℝ g 0 := (proj2 0).differentiableAt.comp 0 hxHat_diff
    have hev_cube : (fun θ : ℝ ↦ (g θ) ^ 3) =ᶠ[𝓝 0] id := by
      filter_upwards [hkkt_ev] with θ ⟨μ, hk⟩
      have hev0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![1, 0])) hk.stationarity
      simp only [hf_d, hg_d, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fintype.sum_empty, sub_zero, sub_apply, add_apply, smul_apply, smul_eq_mul,
        zero_apply] at hev0
      change ((xHat θ 0) ^ 3 - θ) * 1 + xHat θ 1 * 0 - μ 0 * 0 = 0 at hev0
      dsimp [g, id]; linarith [hev0]
    have hd1 : HasDerivAt (fun θ : ℝ ↦ (g θ) ^ 3) 0 0 := by
      have hg0 : g 0 = 0 := by simp [g, hxHat₀, x₀]
      have hd := (hg_diff.hasFDerivAt.pow 3).hasDerivAt
      simpa [hg0] using hd
    have hd2 : HasDerivAt (fun θ : ℝ ↦ (g θ) ^ 3) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev_cube
    have h01 := hd1.unique hd2
    norm_num at h01

end Witnesses

end

end Optimization
