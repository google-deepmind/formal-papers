module

public import PaperLib.Dynamics.Melnikov.HyperbolicAnchor
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Pointwise Nonlinearity Kernels and Variational Bounds for Stable Tails

This module provides the Banach-space decay sets, homogeneous stable flow operator, and pointwise
nonlinearity kernels `tailRraw`, `tailDθ`, and `tailDw` for anchor-centered nonautonomous
Lyapunov–Perron stable tails, together with their exact joint Fréchet derivative and uniform
derivative-Lipschitz estimate across shifted times.

## Main declarations

* `Dynamics.expDecaySub`, `Dynamics.isClosed_expDecaySub`: closed exponentially weighted tubes in
  `ℝ≥0 →ᵇ (ℝ × ℝ)`.
* `Dynamics.homStableCLM`: bounded linear homogeneous stable-coordinate propagator.
* `Dynamics.tailRraw`, `Dynamics.tailDθ`, `Dynamics.tailDw`: anchor-centered tail nonlinearity and
  its joint partial derivatives.
* `Dynamics.hasFDerivAt_tailRraw`, `Dynamics.lip_tailFDeriv`: pointwise Fréchet differentiability
  and uniform Lipschitz derivative bound for quadratic Taylor remainders.

## References

* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Math. 629, Springer, 1978.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal BoundedContinuousFunction

namespace Dynamics

section TailKernel

/-- Closed subset of bounded continuous curves on `ℝ≥0` within `B * exp (-β * σ)` of `z₀`. -/
def expDecaySub (z₀ : ℝ≥0 →ᵇ (ℝ × ℝ)) (B β : ℝ) : Set (ℝ≥0 →ᵇ (ℝ × ℝ)) :=
  {z | ∀ σ : ℝ≥0, ‖z σ - z₀ σ‖ ≤ B * Real.exp (-β * (σ : ℝ))}

/-- `Dynamics.expDecaySub` is closed in the supremum norm topology. -/
theorem isClosed_expDecaySub (z₀ : ℝ≥0 →ᵇ (ℝ × ℝ)) (B β : ℝ) :
    IsClosed (expDecaySub z₀ B β) := by
  simp only [expDecaySub, ofPred_forall]
  refine isClosed_iInter fun σ ↦ ?_
  have heval : Continuous (fun z : ℝ≥0 →ᵇ (ℝ × ℝ) ↦ z σ) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      exact BoundedContinuousFunction.dist_coe_le_dist σ).continuous
  exact isClosed_le (continuous_norm.comp (heval.sub continuous_const)) continuous_const

/-- Homogeneous stable-coordinate linear propagator `ξ₁ ↦ (σ ↦ (exp (lam₁ * σ) * ξ₁, 0))`. -/
noncomputable def homStableCLM (lam₁ : ℝ) (hlam₁ : lam₁ < 0) :
    ℝ →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun ξ₁ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun σ : ℝ≥0 ↦ (Real.exp (lam₁ * (σ : ℝ)) * ξ₁, (0 : ℝ)))
        (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          continuous_const).prodMk continuous_const)
        |ξ₁|
        (fun σ ↦ by
          rw [Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _),
            abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (lam₁ * (σ : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hlam₁.le σ.val_nonneg)
          exact mul_le_of_le_one_left (abs_nonneg ξ₁) hexp)
      map_add' := fun ξ₁ ξ₂ ↦ by
        refine BoundedContinuousFunction.ext fun σ ↦ ?_
        ext
        · change Real.exp (lam₁ * (σ : ℝ)) * (ξ₁ + ξ₂) =
            Real.exp (lam₁ * (σ : ℝ)) * ξ₁ + Real.exp (lam₁ * (σ : ℝ)) * ξ₂
          ring
        · simp
      map_smul' := fun c ξ₁ ↦ by
        refine BoundedContinuousFunction.ext fun σ ↦ ?_
        ext
        · change Real.exp (lam₁ * (σ : ℝ)) * (c * ξ₁) =
            c * (Real.exp (lam₁ * (σ : ℝ)) * ξ₁)
          ring
        · simp }
    1
    (fun ξ₁ ↦ by
      rw [one_mul, Real.norm_eq_abs]
      refine (BoundedContinuousFunction.norm_le (abs_nonneg ξ₁)).2 fun σ ↦ ?_
      change ‖(Real.exp (lam₁ * (σ : ℝ)) * ξ₁, (0 : ℝ))‖ ≤ |ξ₁|
      rw [Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _),
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg ξ₁)
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hlam₁.le σ.val_nonneg)))

/-- Pointwise evaluation of `Dynamics.homStableCLM`. -/
@[simp]
theorem homStableCLM_apply (lam₁ : ℝ) (hlam₁ : lam₁ < 0) (ξ₁ : ℝ) (σ : ℝ≥0) :
    homStableCLM lam₁ hlam₁ ξ₁ σ = (Real.exp (lam₁ * (σ : ℝ)) * ξ₁, 0) := rfl

/-- Identification of `Dynamics.homStableCLM` with `exp (σ • diagSaddleCLM lam₁ lam₂)`. -/
theorem homStableCLM_eq_exp (lam₁ lam₂ : ℝ) (hlam₁ : lam₁ < 0) (ξ₁ : ℝ) (σ : ℝ≥0) :
    homStableCLM lam₁ hlam₁ ξ₁ σ =
      NormedSpace.exp ((σ : ℝ) • diagSaddleCLM lam₁ lam₂) (diagStableProj (ξ₁, 0)) := by
  rw [exp_diagSaddleCLM_stable]
  rfl

/-- Exponential decay bound for `Dynamics.homStableCLM` whenever `β ≤ -lam₁`. -/
theorem norm_homStableCLM_apply_le_exp {lam₁ β : ℝ} (hlam₁ : lam₁ < 0)
    (hβ : β ≤ -lam₁) (ξ₁ : ℝ) (σ : ℝ≥0) :
    ‖homStableCLM lam₁ hlam₁ ξ₁ σ‖ ≤ |ξ₁| * Real.exp (-β * (σ : ℝ)) := by
  rw [homStableCLM_apply, Prod.norm_def, Real.norm_eq_abs, norm_zero,
    max_eq_left (abs_nonneg _), abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg ξ₁)
  exact mul_le_mul_of_nonneg_right (by linarith) σ.val_nonneg

/-- Raw anchor-centered saddle nonlinearity at shifted time `θ + s`. -/
noncomputable def tailRraw
    (X_H : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (ε_val : ℝ) (a : ℝ → ℝ × ℝ)
    (θ s : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  e.symm (X_H (a (θ + s) + e w) - X_H (a (θ + s)) - fderiv ℝ X_H p₀ (e w) +
    ε_val • (g (θ + s) (a (θ + s) + e w) - g (θ + s) (a (θ + s))))

/-- Explicit formula for `Dynamics.tailRraw`. -/
theorem tailRraw_def
    (X_H : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (ε_val : ℝ) (a : ℝ → ℝ × ℝ)
    (θ s : ℝ) (w : ℝ × ℝ) :
    tailRraw X_H p₀ e g ε_val a θ s w =
      e.symm (X_H (a (θ + s) + e w) - X_H (a (θ + s)) - fderiv ℝ X_H p₀ (e w) +
        ε_val • (g (θ + s) (a (θ + s) + e w) - g (θ + s) (a (θ + s)))) := rfl

/-- `Dynamics.tailRraw` vanishes identically at `w = 0`. -/
@[simp]
theorem tailRraw_zero
    (X_H : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (ε_val : ℝ) (a : ℝ → ℝ × ℝ) (θ s : ℝ) :
    tailRraw X_H p₀ e g ε_val a θ s 0 = 0 := by
  simp [tailRraw]

/-- Partial derivative of `Dynamics.tailRraw` with respect to the shift parameter `θ`. -/
noncomputable def tailDθ
    (X_H : ℝ × ℝ → ℝ × ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (ε_val : ℝ) (a : ℝ → ℝ × ℝ)
    (θ s : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  let v_a := X_H (a (θ + s)) + ε_val • g (θ + s) (a (θ + s))
  e.symm ((fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H (a (θ + s))) v_a +
    ε_val • (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w) -
      fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s))) (1, v_a))

/-- Partial Fréchet derivative of `Dynamics.tailRraw` with respect to the state `w`. -/
noncomputable def tailDw
    (X_H : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (ε_val : ℝ) (a : ℝ → ℝ × ℝ)
    (θ s : ℝ) (w : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
    (((fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H p₀) +
      ε_val • ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))

/-- Joint Fréchet differentiability of `(θ, w) ↦ tailRraw ... θ s w` at points inside the local
coordinate ball. -/
theorem hasFDerivAt_tailRraw
    {X_H : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hX_c2 : ContDiffOn ℝ 2 X_H V)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)} {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {ε_val : ℝ} {a : ℝ → ℝ × ℝ}
    (ha_sol : ∀ t : ℝ, HasDerivAt a (X_H (a t) + ε_val • g t (a t)) t)
    (ha_ball : ∀ t : ℝ, a t ∈ closedBall p₀ (δ₀ / 4))
    {r_rad : ℝ} (hw_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_rad, ‖e w‖ ≤ δ₀ / 4)
    (s : ℝ) {θ : ℝ} {w : ℝ × ℝ} (hw : w ∈ closedBall (0 : ℝ × ℝ) r_rad) :
    HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ tailRraw X_H p₀ e g ε_val a q.1 s q.2)
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (tailDθ X_H e g ε_val a θ s w)).coprod (tailDw X_H p₀ e g ε_val a θ s w))
      (θ, w) := by
  have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
  have ha_mem_U : a (θ + s) ∈ U :=
    hp₀_mem (closedBall_subset_closedBall (by linarith [norm_nonneg (e w), hw_ball w hw])
      (ha_ball (θ + s)))
  have haw_mem_U : a (θ + s) + e w ∈ U := by
    refine hp₀_mem ?_
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖a (θ + s) - p₀‖ ≤ δ₀ / 4 := by
      simpa [mem_closedBall, dist_eq_norm] using ha_ball (θ + s)
    have h2 : ‖e w‖ ≤ δ₀ / 4 := hw_ball w hw
    calc ‖a (θ + s) + e w - p₀‖ = ‖(a (θ + s) - p₀) + e w‖ := by
          congr 1
          abel
      _ ≤ ‖a (θ + s) - p₀‖ + ‖e w‖ := norm_add_le _ _
      _ ≤ δ₀ / 4 + δ₀ / 4 := add_le_add h1 h2
      _ ≤ δ₀ := by linarith [norm_nonneg (e w), h2]
  have ha_V : a (θ + s) ∈ V := hUV (subset_closure ha_mem_U)
  have haw_V : a (θ + s) + e w ∈ V := hUV (subset_closure haw_mem_U)
  let fst_q := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let snd_q := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let v_a := X_H (a (θ + s)) + ε_val • g (θ + s) (a (θ + s))
  have h_time : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ q.1 + s) fst_q (θ, w) :=
    fst_q.hasFDerivAt.add_const s
  have h_a : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ a (q.1 + s))
      (ContinuousLinearMap.smulRight fst_q v_a) (θ, w) := by
    have hd := (ha_sol (θ + s)).hasFDerivAt.comp (θ, w) h_time
    exact hd.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ by
      simp [ContinuousLinearMap.smulRight_apply, v_a, fst_q])
  have h_ew : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ e q.2)
      ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp snd_q) (θ, w) :=
    (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp (θ, w) snd_q.hasFDerivAt
  have h_aw : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ a (q.1 + s) + e q.2)
      (ContinuousLinearMap.smulRight fst_q v_a +
        (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp snd_q) (θ, w) := h_a.add h_ew
  have hX1 := (((hX_c2.differentiableOn (by norm_num) _ haw_V).differentiableAt
    (hV_open.mem_nhds haw_V)).hasFDerivAt).comp (θ, w) h_aw
  have hX0 := (((hX_c2.differentiableOn (by norm_num) _ ha_V).differentiableAt
    (hV_open.mem_nhds ha_V)).hasFDerivAt).comp (θ, w) h_a
  have hXlin := (fderiv ℝ X_H p₀).hasFDerivAt.comp (θ, w) h_ew
  have hg1 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ g (q.1 + s) (a (q.1 + s) + e q.2))
      ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w)).comp
        (fst_q.prod (ContinuousLinearMap.smulRight fst_q v_a +
          (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp snd_q))) (θ, w) := by
    simpa [Function.comp_def] using
      (((hg_smooth.differentiableOn (by norm_num) (θ + s, a (θ + s) + e w)
        ⟨trivial, haw_V⟩).differentiableAt
          (hUV_open.mem_nhds ⟨trivial, haw_V⟩)).hasFDerivAt).comp (θ, w) (h_time.prodMk h_aw)
  have hg0 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ g (q.1 + s) (a (q.1 + s)))
      ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s))).comp
        (fst_q.prod (ContinuousLinearMap.smulRight fst_q v_a))) (θ, w) := by
    simpa [Function.comp_def] using
      (((hg_smooth.differentiableOn (by norm_num) (θ + s, a (θ + s))
        ⟨trivial, ha_V⟩).differentiableAt
          (hUV_open.mem_nhds ⟨trivial, ha_V⟩)).hasFDerivAt).comp (θ, w) (h_time.prodMk h_a)
  have hcomb := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp (θ, w)
    (((hX1.sub hX0).sub hXlin).add ((hg1.sub hg0).const_smul ε_val))
  refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  rcases dq with ⟨δθ, δw⟩
  have hpair_split : (δθ, δθ • v_a + e δw) = δθ • ((1 : ℝ), v_a) + (0, e δw) :=
    Prod.ext (by simp) (by simp)
  have hpair_0 : (δθ, δθ • v_a) = δθ • ((1 : ℝ), v_a) :=
    Prod.ext (by simp) (by simp)
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    sub_apply, smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe,
    fst_q, snd_q, tailDθ, tailDw, v_a]
  rw [hpair_split, hpair_0, map_add (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w)),
    map_smul (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w)),
    map_smul (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s))),
    map_add (fderiv ℝ X_H (a (θ + s) + e w)),
    map_smul (fderiv ℝ X_H (a (θ + s) + e w)),
    map_smul (fderiv ℝ X_H (a (θ + s))),
    ← map_smul e.symm, ← map_add e.symm]
  congr 1
  simp only [smul_add, smul_sub, smul_smul, mul_comm ε_val δθ]
  abel

/-- Uniform-in-`s` Lipschitz estimate for the joint Fréchet derivative of `Dynamics.tailRraw`. -/
theorem lip_tailFDeriv
    {X_H : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_bd : ∀ x ∈ closure U, ‖fderiv ℝ X_H x‖ ≤ M_H)
    (hMH_lip : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ X_H x - fderiv ℝ X_H y‖ ≤ M_H * ‖x - y‖)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (_hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ} {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_lip2 : ∀ t₁ t₂ : ℝ, ∀ u₁ ∈ closedBall p₀ δ₀, ∀ u₂ ∈ closedBall p₀ δ₀,
      ‖fderiv ℝ (Function.uncurry g) (t₁, u₁) - fderiv ℝ (Function.uncurry g) (t₂, u₂)‖ ≤
        M_g * (|t₁ - t₂| + ‖u₁ - u₂‖))
    {ε_val ε_tail C_γ : ℝ} (hε_nn : 0 ≤ ε_val) (hε_le : ε_val ≤ ε_tail) (hCγ_pos : 0 < C_γ)
    {a a₂ : ℝ → ℝ × ℝ}
    (ha_sol : ∀ t : ℝ, HasDerivAt a (X_H (a t) + ε_val • g t (a t)) t)
    (ha_ball : ∀ t : ℝ, a t ∈ closedBall p₀ (δ₀ / 4))
    (ha_d1 : ∀ t : ℝ, ‖X_H (a t) + ε_val • g t (a t)‖ ≤ C_γ * ε_val)
    (ha_d2_deriv : ∀ t : ℝ, HasDerivAt (fun τ ↦ X_H (a τ) + ε_val • g τ (a τ)) (a₂ t) t)
    (ha_d2_bd : ∀ t : ℝ, ‖a₂ t‖ ≤ C_γ * ε_val)
    {r_rad : ℝ} (hw_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_rad, ‖e w‖ ≤ δ₀ / 4)
    (s : ℝ) {θ₁ θ₂ : ℝ} {w₁ w₂ : ℝ × ℝ}
    (hw₁ : w₁ ∈ closedBall (0 : ℝ × ℝ) r_rad) (hw₂ : w₂ ∈ closedBall (0 : ℝ × ℝ) r_rad) :
    let Ne_n := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
    let Nes_n := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
    let L_q := Nes_n * (2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
      2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) +
      Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) +
        ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n) + 1
    ‖((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (tailDθ X_H e g ε_val a θ₁ s w₁)).coprod (tailDw X_H p₀ e g ε_val a θ₁ s w₁)) -
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (tailDθ X_H e g ε_val a θ₂ s w₂)).coprod (tailDw X_H p₀ e g ε_val a θ₂ s w₂))‖ ≤
      L_q * ‖(θ₁, w₁) - (θ₂, w₂)‖ := by
  intro Ne_n Nes_n L_q
  have hεt_nn : 0 ≤ ε_tail := hε_nn.trans hε_le
  have hNe_nn : 0 ≤ Ne_n := norm_nonneg _
  have hNes_nn : 0 ≤ Nes_n := norm_nonneg _
  let qnorm := ‖(θ₁, w₁) - (θ₂, w₂)‖
  have hθ_le : |θ₁ - θ₂| ≤ qnorm := by
    dsimp only [qnorm]
    rw [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  have hw_le : ‖w₁ - w₂‖ ≤ qnorm := by
    dsimp only [qnorm]
    rw [Prod.mk_sub_mk, Prod.norm_def]
    exact le_max_right _ _
  have hq_nn : 0 ≤ qnorm := norm_nonneg _
  have ha_lip : ‖a (θ₁ + s) - a (θ₂ + s)‖ ≤ C_γ * ε_tail * qnorm := by
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ ↦ (ha_sol τ).hasDerivWithinAt)
      (fun τ _ ↦ (ha_d1 τ).trans (mul_le_mul_of_nonneg_left hε_le hCγ_pos.le))
      (mem_univ (θ₂ + s)) (mem_univ (θ₁ + s))
    rw [Real.norm_eq_abs, show (θ₁ + s) - (θ₂ + s) = θ₁ - θ₂ by ring] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hθ_le (mul_nonneg hCγ_pos.le hεt_nn))
  let v_a : ℝ → ℝ × ℝ := fun τ ↦ X_H (a τ) + ε_val • g τ (a τ)
  have hva_lip : ‖v_a (θ₁ + s) - v_a (θ₂ + s)‖ ≤ C_γ * ε_tail * qnorm := by
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ ↦ (ha_d2_deriv τ).hasDerivWithinAt)
      (fun τ _ ↦ (ha_d2_bd τ).trans (mul_le_mul_of_nonneg_left hε_le hCγ_pos.le))
      (mem_univ (θ₂ + s)) (mem_univ (θ₁ + s))
    rw [Real.norm_eq_abs, show (θ₁ + s) - (θ₂ + s) = θ₁ - θ₂ by ring] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hθ_le (mul_nonneg hCγ_pos.le hεt_nn))
  have hva_bd : ∀ τ : ℝ, ‖v_a τ‖ ≤ C_γ * ε_tail := fun τ ↦
    (ha_d1 τ).trans (mul_le_mul_of_nonneg_left hε_le hCγ_pos.le)
  have hmem_δ : ∀ τ : ℝ, ∀ w ∈ closedBall (0 : ℝ × ℝ) r_rad,
      a τ ∈ closedBall p₀ δ₀ ∧ a τ + e w ∈ closedBall p₀ δ₀ := by
    intro τ w hw
    have h1 : ‖a τ - p₀‖ ≤ δ₀ / 4 := by
      simpa [mem_closedBall, dist_eq_norm] using ha_ball τ
    have h2 : ‖e w‖ ≤ δ₀ / 4 := hw_ball w hw
    refine ⟨closedBall_subset_closedBall (by linarith) (ha_ball τ), ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖a τ + e w - p₀‖ = ‖(a τ - p₀) + e w‖ := by
          congr 1
          abel
      _ ≤ ‖a τ - p₀‖ + ‖e w‖ := norm_add_le _ _
      _ ≤ δ₀ / 4 + δ₀ / 4 := add_le_add h1 h2
      _ ≤ δ₀ := by linarith
  have haw_diff : ‖(a (θ₁ + s) + e w₁) - (a (θ₂ + s) + e w₂)‖ ≤
      (C_γ * ε_tail + Ne_n) * qnorm := by
    have hew : ‖e w₁ - e w₂‖ ≤ Ne_n * qnorm := by
      rw [← map_sub e]
      exact ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hw_le hNe_nn)
    calc ‖(a (θ₁ + s) + e w₁) - (a (θ₂ + s) + e w₂)‖
        = ‖(a (θ₁ + s) - a (θ₂ + s)) + (e w₁ - e w₂)‖ := by
          congr 1
          abel
      _ ≤ ‖a (θ₁ + s) - a (θ₂ + s)‖ + ‖e w₁ - e w₂‖ := norm_add_le _ _
      _ ≤ C_γ * ε_tail * qnorm + Ne_n * qnorm := add_le_add ha_lip hew
      _ = (C_γ * ε_tail + Ne_n) * qnorm := by ring
  have hdX_aw : ‖fderiv ℝ X_H (a (θ₁ + s) + e w₁) - fderiv ℝ X_H (a (θ₂ + s) + e w₂)‖ ≤
      M_H * (C_γ * ε_tail + Ne_n) * qnorm :=
    ((hMH_lip p₀ δ₀ hp₀_mem _ (hmem_δ (θ₁ + s) w₁ hw₁).2 _ (hmem_δ (θ₂ + s) w₂ hw₂).2).trans
      (mul_le_mul_of_nonneg_left haw_diff hMH_pos.le)).trans_eq (by ring)
  have hdX_a : ‖fderiv ℝ X_H (a (θ₁ + s)) - fderiv ℝ X_H (a (θ₂ + s))‖ ≤
      M_H * (C_γ * ε_tail) * qnorm :=
    ((hMH_lip p₀ δ₀ hp₀_mem _ (hmem_δ (θ₁ + s) w₁ hw₁).1 _ (hmem_δ (θ₂ + s) w₂ hw₂).1).trans
      (mul_le_mul_of_nonneg_left ha_lip hMH_pos.le)).trans_eq (by ring)
  have hdg_aw : ‖fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
      fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)‖ ≤
      M_g * (1 + C_γ * ε_tail + Ne_n) * qnorm := by
    have h1 := hg_lip2 (θ₁ + s) (θ₂ + s) _ (hmem_δ (θ₁ + s) w₁ hw₁).2
      _ (hmem_δ (θ₂ + s) w₂ hw₂).2
    rw [show (θ₁ + s) - (θ₂ + s) = θ₁ - θ₂ by ring] at h1
    have h2 : |θ₁ - θ₂| + ‖(a (θ₁ + s) + e w₁) - (a (θ₂ + s) + e w₂)‖ ≤
        (1 + C_γ * ε_tail + Ne_n) * qnorm := by
      calc |θ₁ - θ₂| + ‖(a (θ₁ + s) + e w₁) - (a (θ₂ + s) + e w₂)‖
          ≤ qnorm + (C_γ * ε_tail + Ne_n) * qnorm := add_le_add hθ_le haw_diff
        _ = (1 + C_γ * ε_tail + Ne_n) * qnorm := by ring
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hMg)).trans_eq (by ring)
  have hdg_a : ‖fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s)) -
      fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s))‖ ≤
      M_g * (1 + C_γ * ε_tail) * qnorm := by
    have h1 := hg_lip2 (θ₁ + s) (θ₂ + s) _ (hmem_δ (θ₁ + s) w₁ hw₁).1
      _ (hmem_δ (θ₂ + s) w₂ hw₂).1
    rw [show (θ₁ + s) - (θ₂ + s) = θ₁ - θ₂ by ring] at h1
    have h2 : |θ₁ - θ₂| + ‖a (θ₁ + s) - a (θ₂ + s)‖ ≤ (1 + C_γ * ε_tail) * qnorm := by
      calc |θ₁ - θ₂| + ‖a (θ₁ + s) - a (θ₂ + s)‖
          ≤ qnorm + C_γ * ε_tail * qnorm := add_le_add hθ_le ha_lip
        _ = (1 + C_γ * ε_tail) * qnorm := by ring
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hMg)).trans_eq (by ring)
  have hDθ_sub : ‖tailDθ X_H e g ε_val a θ₁ s w₁ - tailDθ X_H e g ε_val a θ₂ s w₂‖ ≤
      Nes_n * ((2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
        2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail))) * qnorm := by
    let A₁ := fderiv ℝ X_H (a (θ₁ + s) + e w₁) - fderiv ℝ X_H (a (θ₁ + s))
    let A₂ := fderiv ℝ X_H (a (θ₂ + s) + e w₂) - fderiv ℝ X_H (a (θ₂ + s))
    have hA_diff : ‖A₁ - A₂‖ ≤ M_H * (2 * C_γ * ε_tail + Ne_n) * qnorm := by
      have heq : A₁ - A₂ =
          (fderiv ℝ X_H (a (θ₁ + s) + e w₁) - fderiv ℝ X_H (a (θ₂ + s) + e w₂)) -
            (fderiv ℝ X_H (a (θ₁ + s)) - fderiv ℝ X_H (a (θ₂ + s))) := by
        dsimp only [A₁, A₂]
        abel
      rw [heq]
      calc ‖(fderiv ℝ X_H (a (θ₁ + s) + e w₁) - fderiv ℝ X_H (a (θ₂ + s) + e w₂)) -
              (fderiv ℝ X_H (a (θ₁ + s)) - fderiv ℝ X_H (a (θ₂ + s)))‖
          ≤ M_H * (C_γ * ε_tail + Ne_n) * qnorm + M_H * (C_γ * ε_tail) * qnorm :=
            (norm_sub_le _ _).trans (add_le_add hdX_aw hdX_a)
        _ = M_H * (2 * C_γ * ε_tail + Ne_n) * qnorm := by ring
    have hA₂_bd : ‖A₂‖ ≤ 2 * M_H := by
      have hb1 := hMH_bd _ (subset_closure (hp₀_mem (hmem_δ (θ₂ + s) w₂ hw₂).2))
      have hb2 := hMH_bd _ (subset_closure (hp₀_mem (hmem_δ (θ₂ + s) w₂ hw₂).1))
      calc ‖A₂‖ ≤ ‖fderiv ℝ X_H (a (θ₂ + s) + e w₂)‖ + ‖fderiv ℝ X_H (a (θ₂ + s))‖ :=
            norm_sub_le _ _
        _ ≤ M_H + M_H := add_le_add hb1 hb2
        _ = 2 * M_H := by ring
    have hpartX : ‖A₁ (v_a (θ₁ + s)) - A₂ (v_a (θ₂ + s))‖ ≤
        (M_H * (2 * C_γ * ε_tail + Ne_n) * (C_γ * ε_tail) + 2 * M_H * (C_γ * ε_tail)) * qnorm := by
      have hsplit : A₁ (v_a (θ₁ + s)) - A₂ (v_a (θ₂ + s)) =
          (A₁ - A₂) (v_a (θ₁ + s)) + A₂ (v_a (θ₁ + s) - v_a (θ₂ + s)) := by
        simp only [sub_apply, map_sub]
        abel
      rw [hsplit]
      have ht1 : ‖(A₁ - A₂) (v_a (θ₁ + s))‖ ≤
          M_H * (2 * C_γ * ε_tail + Ne_n) * (C_γ * ε_tail) * qnorm := by
        calc ‖(A₁ - A₂) (v_a (θ₁ + s))‖
            ≤ ‖A₁ - A₂‖ * ‖v_a (θ₁ + s)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M_H * (2 * C_γ * ε_tail + Ne_n) * qnorm) * (C_γ * ε_tail) :=
              mul_le_mul hA_diff (hva_bd (θ₁ + s)) (norm_nonneg _) (by positivity)
          _ = M_H * (2 * C_γ * ε_tail + Ne_n) * (C_γ * ε_tail) * qnorm := by ring
      have ht2 : ‖A₂ (v_a (θ₁ + s) - v_a (θ₂ + s))‖ ≤ 2 * M_H * (C_γ * ε_tail) * qnorm := by
        calc ‖A₂ (v_a (θ₁ + s) - v_a (θ₂ + s))‖
            ≤ ‖A₂‖ * ‖v_a (θ₁ + s) - v_a (θ₂ + s)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * M_H) * (C_γ * ε_tail * qnorm) :=
              mul_le_mul hA₂_bd hva_lip (norm_nonneg _) (by positivity)
          _ = 2 * M_H * (C_γ * ε_tail) * qnorm := by ring
      exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
    let B₁ := fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
      fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s))
    let B₂ := fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂) -
      fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s))
    have hB_diff : ‖B₁ - B₂‖ ≤ M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * qnorm := by
      have heq : B₁ - B₂ =
          (fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
            fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)) -
          (fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s)) -
            fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s))) := by
        dsimp only [B₁, B₂]
        abel
      rw [heq]
      calc ‖(fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
              fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)) -
            (fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s)) -
              fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s)))‖
          ≤ M_g * (1 + C_γ * ε_tail + Ne_n) * qnorm + M_g * (1 + C_γ * ε_tail) * qnorm :=
            (norm_sub_le _ _).trans (add_le_add hdg_aw hdg_a)
        _ = M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * qnorm := by ring
    have hB₂_bd : ‖B₂‖ ≤ 2 * M_g := by
      have hb1 := hg_d1 (θ₂ + s) _ (hp₀_mem (hmem_δ (θ₂ + s) w₂ hw₂).2)
      have hb2 := hg_d1 (θ₂ + s) _ (hp₀_mem (hmem_δ (θ₂ + s) w₂ hw₂).1)
      calc ‖B₂‖ ≤ ‖fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)‖ +
            ‖fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s))‖ := norm_sub_le _ _
        _ ≤ M_g + M_g := add_le_add hb1 hb2
        _ = 2 * M_g := by ring
    have hp1_bd : ‖((1 : ℝ), v_a (θ₁ + s))‖ ≤ 1 + C_γ * ε_tail := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
      exact max_le (le_add_of_nonneg_right (mul_nonneg hCγ_pos.le hεt_nn))
        ((hva_bd (θ₁ + s)).trans (le_add_of_nonneg_left zero_le_one))
    have hp_diff : ‖((1 : ℝ), v_a (θ₁ + s)) - ((1 : ℝ), v_a (θ₂ + s))‖ ≤
        C_γ * ε_tail * qnorm := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact hva_lip
    have hpartG : ‖ε_val • (B₁ (1, v_a (θ₁ + s)) - B₂ (1, v_a (θ₂ + s)))‖ ≤
        ε_tail * (M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) +
          2 * M_g * (C_γ * ε_tail)) * qnorm := by
      rw [norm_smul, Real.norm_of_nonneg hε_nn]
      have hsplit : B₁ (1, v_a (θ₁ + s)) - B₂ (1, v_a (θ₂ + s)) =
          (B₁ - B₂) (1, v_a (θ₁ + s)) +
            B₂ (((1 : ℝ), v_a (θ₁ + s)) - ((1 : ℝ), v_a (θ₂ + s))) := by
        simp only [sub_apply, map_sub]
        abel
      rw [hsplit]
      have ht1 : ‖(B₁ - B₂) (1, v_a (θ₁ + s))‖ ≤
          M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) * qnorm := by
        calc ‖(B₁ - B₂) (1, v_a (θ₁ + s))‖
            ≤ ‖B₁ - B₂‖ * ‖((1 : ℝ), v_a (θ₁ + s))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * qnorm) * (1 + C_γ * ε_tail) :=
              mul_le_mul hB_diff hp1_bd (norm_nonneg _) (by positivity)
          _ = M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) * qnorm := by ring
      have ht2 : ‖B₂ (((1 : ℝ), v_a (θ₁ + s)) - ((1 : ℝ), v_a (θ₂ + s)))‖ ≤
          2 * M_g * (C_γ * ε_tail) * qnorm := by
        calc ‖B₂ (((1 : ℝ), v_a (θ₁ + s)) - ((1 : ℝ), v_a (θ₂ + s)))‖
            ≤ ‖B₂‖ * ‖((1 : ℝ), v_a (θ₁ + s)) - ((1 : ℝ), v_a (θ₂ + s))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * M_g) * (C_γ * ε_tail * qnorm) :=
              mul_le_mul hB₂_bd hp_diff (norm_nonneg _) (by positivity)
          _ = 2 * M_g * (C_γ * ε_tail) * qnorm := by ring
      have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
      calc ε_val * ‖(B₁ - B₂) (1, v_a (θ₁ + s)) +
              B₂ (((1 : ℝ), v_a (θ₁ + s)) - ((1 : ℝ), v_a (θ₂ + s)))‖
          ≤ ε_tail * ((M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) +
              2 * M_g * (C_γ * ε_tail)) * qnorm) :=
            mul_le_mul hε_le (hsum.trans_eq (by ring)) (norm_nonneg _) hεt_nn
        _ = ε_tail * (M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) +
              2 * M_g * (C_γ * ε_tail)) * qnorm := by ring
    have hDθ_eq : tailDθ X_H e g ε_val a θ₁ s w₁ - tailDθ X_H e g ε_val a θ₂ s w₂ =
        e.symm ((A₁ (v_a (θ₁ + s)) - A₂ (v_a (θ₂ + s))) +
          ε_val • (B₁ (1, v_a (θ₁ + s)) - B₂ (1, v_a (θ₂ + s)))) := by
      dsimp only [tailDθ, v_a, A₁, A₂, B₁, B₂]
      rw [← map_sub e.symm]
      congr 1
      rw [smul_sub]
      abel
    rw [hDθ_eq]
    have h_inner := (norm_add_le _ _).trans (add_le_add hpartX hpartG)
    have hcoef_le :
        (M_H * (2 * C_γ * ε_tail + Ne_n) * (C_γ * ε_tail) + 2 * M_H * (C_γ * ε_tail)) +
        ε_tail * (M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) +
          2 * M_g * (C_γ * ε_tail)) ≤
        (2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
          2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) := by
      have h_id1 : (2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n)) -
          (M_H * (2 * C_γ * ε_tail + Ne_n) * (C_γ * ε_tail) + 2 * M_H * (C_γ * ε_tail)) =
          M_H * C_γ * ε_tail * Ne_n := by ring
      have h_id2 : 2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail) -
          ε_tail * (M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) +
            2 * M_g * (C_γ * ε_tail)) =
          ε_tail * M_g * (2 + 3 * Ne_n + Ne_n * C_γ * ε_tail) := by
        ring
      have hp1 : 0 ≤ M_H * C_γ * ε_tail * Ne_n := by positivity
      have hp2 : 0 ≤ ε_tail * M_g * (2 + 3 * Ne_n + Ne_n * C_γ * ε_tail) := by positivity
      linarith
    calc ‖e.symm ((A₁ (v_a (θ₁ + s)) - A₂ (v_a (θ₂ + s))) +
            ε_val • (B₁ (1, v_a (θ₁ + s)) - B₂ (1, v_a (θ₂ + s))))‖
        ≤ Nes_n * ‖(A₁ (v_a (θ₁ + s)) - A₂ (v_a (θ₂ + s))) +
            ε_val • (B₁ (1, v_a (θ₁ + s)) - B₂ (1, v_a (θ₂ + s)))‖ :=
          (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
      _ ≤ Nes_n * (((M_H * (2 * C_γ * ε_tail + Ne_n) * (C_γ * ε_tail) +
            2 * M_H * (C_γ * ε_tail)) +
            ε_tail * (M_g * (2 + 2 * C_γ * ε_tail + Ne_n) * (1 + C_γ * ε_tail) +
              2 * M_g * (C_γ * ε_tail))) * qnorm) :=
          mul_le_mul_of_nonneg_left (h_inner.trans_eq (by ring)) hNes_nn
      _ ≤ Nes_n * ((2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
            2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) * qnorm) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef_le hq_nn) hNes_nn
      _ = Nes_n * (2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
            2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) * qnorm := by ring
  have hDw_sub : ‖tailDw X_H p₀ e g ε_val a θ₁ s w₁ - tailDw X_H p₀ e g ε_val a θ₂ s w₂‖ ≤
      Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) + ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) *
        Ne_n) * qnorm := by
    have hDw_eq : tailDw X_H p₀ e g ε_val a θ₁ s w₁ - tailDw X_H p₀ e g ε_val a θ₂ s w₂ =
        (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          (((fderiv ℝ X_H (a (θ₁ + s) + e w₁) - fderiv ℝ X_H (a (θ₂ + s) + e w₂)) +
            ε_val • ((fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
              fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)).comp
                (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [tailDw, sub_apply, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply,
        ContinuousLinearEquiv.coe_coe, ← map_sub e.symm, smul_sub]
      congr 1
      abel
    rw [hDw_eq]
    have hinr_bd : ‖ε_val • ((fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
        fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))‖ ≤
        ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * qnorm := by
      rw [norm_smul, Real.norm_of_nonneg hε_nn]
      have hc := (ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
          fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))
          (norm_nonneg _))
      rw [mul_one] at hc
      calc ε_val * ‖(fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
              fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)).comp
                (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))‖
          ≤ ε_tail * (M_g * (1 + C_γ * ε_tail + Ne_n) * qnorm) :=
            mul_le_mul hε_le (hc.trans hdg_aw) (norm_nonneg _) hεt_nn
        _ = ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * qnorm := by ring
    have hmid := (norm_add_le _ _).trans (add_le_add hdX_aw hinr_bd)
    calc ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
            (((fderiv ℝ X_H (a (θ₁ + s) + e w₁) - fderiv ℝ X_H (a (θ₂ + s) + e w₂)) +
              ε_val • ((fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
                fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)).comp
                  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))‖
        ≤ Nes_n * (‖(fderiv ℝ X_H (a (θ₁ + s) + e w₁) - fderiv ℝ X_H (a (θ₂ + s) + e w₂)) +
            ε_val • ((fderiv ℝ (Function.uncurry g) (θ₁ + s, a (θ₁ + s) + e w₁) -
              fderiv ℝ (Function.uncurry g) (θ₂ + s, a (θ₂ + s) + e w₂)).comp
                (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))‖ * Ne_n) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hNes_nn)
      _ ≤ Nes_n * (((M_H * (C_γ * ε_tail + Ne_n) +
            ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * qnorm) * Ne_n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hmid.trans_eq (by ring)) hNe_nn) hNes_nn
      _ = Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) +
            ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n) * qnorm := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hq_nn) fun dq ↦ ?_
  rcases dq with ⟨δθ, δw⟩
  have hδθ_le : |δθ| ≤ ‖(δθ, δw)‖ := le_max_left _ _
  have hδw_le : ‖δw‖ ≤ ‖(δθ, δw)‖ := le_max_right _ _
  have hdq_nn : 0 ≤ ‖(δθ, δw)‖ := norm_nonneg _
  have happ : (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (tailDθ X_H e g ε_val a θ₁ s w₁)).coprod (tailDw X_H p₀ e g ε_val a θ₁ s w₁)) -
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (tailDθ X_H e g ε_val a θ₂ s w₂)).coprod (tailDw X_H p₀ e g ε_val a θ₂ s w₂))) (δθ, δw) =
      δθ • (tailDθ X_H e g ε_val a θ₁ s w₁ - tailDθ X_H e g ε_val a θ₂ s w₂) +
        (tailDw X_H p₀ e g ε_val a θ₁ s w₁ - tailDw X_H p₀ e g ε_val a θ₂ s w₂) δw := by
    simp only [sub_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_sub]
    abel
  rw [happ]
  have ht1 : ‖δθ • (tailDθ X_H e g ε_val a θ₁ s w₁ - tailDθ X_H e g ε_val a θ₂ s w₂)‖ ≤
      (Nes_n * (2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
        2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) * qnorm) *
          ‖(δθ, δw)‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm |δθ|]
    exact mul_le_mul hDθ_sub hδθ_le (abs_nonneg _) (by positivity)
  have ht2 : ‖(tailDw X_H p₀ e g ε_val a θ₁ s w₁ - tailDw X_H p₀ e g ε_val a θ₂ s w₂) δw‖ ≤
      (Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) +
        ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n) * qnorm) * ‖(δθ, δw)‖ := by
    calc ‖(tailDw X_H p₀ e g ε_val a θ₁ s w₁ - tailDw X_H p₀ e g ε_val a θ₂ s w₂) δw‖
        ≤ ‖tailDw X_H p₀ e g ε_val a θ₁ s w₁ - tailDw X_H p₀ e g ε_val a θ₂ s w₂‖ * ‖δw‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) +
            ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n) * qnorm) * ‖(δθ, δw)‖ :=
          mul_le_mul hDw_sub hδw_le (norm_nonneg _) (by positivity)
  have hsum_coef :
      Nes_n * (2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
        2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) +
      Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) +
        ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n) ≤ L_q := by
    dsimp only [L_q]
    linarith
  calc ‖δθ • (tailDθ X_H e g ε_val a θ₁ s w₁ - tailDθ X_H e g ε_val a θ₂ s w₂) +
          (tailDw X_H p₀ e g ε_val a θ₁ s w₁ - tailDw X_H p₀ e g ε_val a θ₂ s w₂) δw‖
      ≤ _ := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    _ = (Nes_n * (2 * M_H * C_γ * ε_tail + 2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
          2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) +
        Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) +
          ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n)) * qnorm * ‖(δθ, δw)‖ := by ring
    _ ≤ L_q * qnorm * ‖(δθ, δw)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_coef hq_nn) hdq_nn

/-- Operator-norm comparison between `Dynamics.tailDw` at `(ε_val, a, w₁)` and its unperturbed
value at `(0, fun _ ↦ p₀, w₀)`. -/
theorem norm_tailDw_sub_unperturbed_le
    {X_H : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_lip : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ X_H x - fderiv ℝ X_H y‖ ≤ M_H * ‖x - y‖)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ} {M_g : ℝ}
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    {ε_val C_γ : ℝ} (hε_nn : 0 ≤ ε_val)
    {a : ℝ → ℝ × ℝ} (ha_bd : ∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val)
    (ha_δ : ∀ t : ℝ, ‖a t - p₀‖ ≤ δ₀ / 4)
    {r_rad : ℝ} (hw_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_rad, ‖e w‖ ≤ δ₀ / 4)
    (θ s : ℝ) {w₁ w₀ : ℝ × ℝ}
    (hw₁ : w₁ ∈ closedBall (0 : ℝ × ℝ) r_rad) (hw₀ : w₀ ∈ closedBall (0 : ℝ × ℝ) r_rad) :
    let Ne_n := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
    let Nes_n := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
    ‖tailDw X_H p₀ e g ε_val a θ s w₁ - tailDw X_H p₀ e g 0 (fun _ ↦ p₀) 0 s w₀‖ ≤
      Nes_n * ((M_H * (C_γ * ε_val + Ne_n * ‖w₁ - w₀‖) + M_g * ε_val) * Ne_n) := by
  intro Ne_n Nes_n
  have hNe_nn : 0 ≤ Ne_n := norm_nonneg _
  have hNes_nn : 0 ≤ Nes_n := norm_nonneg _
  have haw₁_in : a (θ + s) + e w₁ ∈ closedBall p₀ δ₀ := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖a (θ + s) + e w₁ - p₀‖ = ‖(a (θ + s) - p₀) + e w₁‖ := by
          congr 1
          abel
      _ ≤ ‖a (θ + s) - p₀‖ + ‖e w₁‖ := norm_add_le _ _
      _ ≤ δ₀ / 4 + δ₀ / 4 := add_le_add (ha_δ (θ + s)) (hw_ball w₁ hw₁)
      _ ≤ δ₀ := by linarith [norm_nonneg (e w₁), hw_ball w₁ hw₁]
  have hpw₀_in : p₀ + e w₀ ∈ closedBall p₀ δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hw_ball w₀ hw₀).trans (by linarith [norm_nonneg (e w₀), hw_ball w₀ hw₀])
  have hDw_eq : tailDw X_H p₀ e g ε_val a θ s w₁ - tailDw X_H p₀ e g 0 (fun _ ↦ p₀) 0 s w₀ =
      (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        (((fderiv ℝ X_H (a (θ + s) + e w₁) - fderiv ℝ X_H (p₀ + e w₀)) +
          ε_val • ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w₁)).comp
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))).comp
          (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [tailDw, sub_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, zero_smul,
      add_zero, ContinuousLinearEquiv.coe_coe, ← map_sub e.symm]
    congr 1
    abel
  rw [hDw_eq]
  have hpt_sub : ‖(a (θ + s) + e w₁) - (p₀ + e w₀)‖ ≤ C_γ * ε_val + Ne_n * ‖w₁ - w₀‖ := by
    have hez : ‖e w₁ - e w₀‖ ≤ Ne_n * ‖w₁ - w₀‖ := by
      rw [← map_sub e]
      exact (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
    calc ‖(a (θ + s) + e w₁) - (p₀ + e w₀)‖
        = ‖(a (θ + s) - p₀) + (e w₁ - e w₀)‖ := by
          congr 1
          abel
      _ ≤ ‖a (θ + s) - p₀‖ + ‖e w₁ - e w₀‖ := norm_add_le _ _
      _ ≤ C_γ * ε_val + Ne_n * ‖w₁ - w₀‖ := add_le_add (ha_bd (θ + s)) hez
  have hdX_d : ‖fderiv ℝ X_H (a (θ + s) + e w₁) - fderiv ℝ X_H (p₀ + e w₀)‖ ≤
      M_H * (C_γ * ε_val + Ne_n * ‖w₁ - w₀‖) :=
    (hMH_lip p₀ δ₀ hp₀_mem _ haw₁_in _ hpw₀_in).trans
      (mul_le_mul_of_nonneg_left hpt_sub hMH_pos.le)
  have hdg_d : ‖ε_val • ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w₁)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))‖ ≤ M_g * ε_val := by
    rw [norm_smul, Real.norm_of_nonneg hε_nn, mul_comm]
    have hc := (ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w₁))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))
        (norm_nonneg _))
    rw [mul_one] at hc
    exact mul_le_mul_of_nonneg_right (hc.trans (hg_d1 _ _ (hp₀_mem haw₁_in))) hε_nn
  have hmid := (norm_add_le _ _).trans (add_le_add hdX_d hdg_d)
  calc ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          (((fderiv ℝ X_H (a (θ + s) + e w₁) - fderiv ℝ X_H (p₀ + e w₀)) +
            ε_val • ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w₁)).comp
              (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))).comp
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))‖
      ≤ Nes_n * (‖(fderiv ℝ X_H (a (θ + s) + e w₁) - fderiv ℝ X_H (p₀ + e w₀)) +
          ε_val • ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w₁)).comp
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))‖ * Ne_n) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hNes_nn)
    _ ≤ Nes_n * ((M_H * (C_γ * ε_val + Ne_n * ‖w₁ - w₀‖) + M_g * ε_val) * Ne_n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hNe_nn) hNes_nn

/-- Pointwise norm bound on `Dynamics.tailDθ` proportional to `ε_val * ‖w‖`. -/
theorem norm_tailDθ_le
    {X_H : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_lip : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ X_H x - fderiv ℝ X_H y‖ ≤ M_H * ‖x - y‖)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ} {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_lip2 : ∀ t₁ t₂ : ℝ, ∀ u₁ ∈ closedBall p₀ δ₀, ∀ u₂ ∈ closedBall p₀ δ₀,
      ‖fderiv ℝ (Function.uncurry g) (t₁, u₁) - fderiv ℝ (Function.uncurry g) (t₂, u₂)‖ ≤
        M_g * (|t₁ - t₂| + ‖u₁ - u₂‖))
    {ε_val ε_tail C_γ : ℝ} (hε_nn : 0 ≤ ε_val) (hε_le : ε_val ≤ ε_tail) (hCγ : 0 < C_γ)
    {a : ℝ → ℝ × ℝ} (ha_ball : ∀ t : ℝ, a t ∈ closedBall p₀ (δ₀ / 4))
    (ha_d1 : ∀ t : ℝ, ‖X_H (a t) + ε_val • g t (a t)‖ ≤ C_γ * ε_val)
    {r_rad : ℝ} (hw_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_rad, ‖e w‖ ≤ δ₀ / 4)
    (θ s : ℝ) {w : ℝ × ℝ} (hw : w ∈ closedBall (0 : ℝ × ℝ) r_rad) :
    let Ne_n := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
    let Nes_n := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
    ‖tailDθ X_H e g ε_val a θ s w‖ ≤
      Nes_n * (M_H * Ne_n * C_γ + M_g * Ne_n * (1 + C_γ * ε_tail)) * ε_val * ‖w‖ := by
  intro Ne_n Nes_n
  have hεt_nn : 0 ≤ ε_tail := hε_nn.trans hε_le
  have hNes_nn : 0 ≤ Nes_n := norm_nonneg _
  have ha_in : a (θ + s) ∈ closedBall p₀ δ₀ :=
    closedBall_subset_closedBall (by linarith [norm_nonneg (e w), hw_ball w hw]) (ha_ball (θ + s))
  have haw_in : a (θ + s) + e w ∈ closedBall p₀ δ₀ := by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖a (θ + s) - p₀‖ ≤ δ₀ / 4 := by
      simpa [mem_closedBall, dist_eq_norm] using ha_ball (θ + s)
    calc ‖a (θ + s) + e w - p₀‖ = ‖(a (θ + s) - p₀) + e w‖ := by
          congr 1
          abel
      _ ≤ ‖a (θ + s) - p₀‖ + ‖e w‖ := norm_add_le _ _
      _ ≤ δ₀ / 4 + δ₀ / 4 := add_le_add h1 (hw_ball w hw)
      _ ≤ δ₀ := by linarith [norm_nonneg (e w), hw_ball w hw]
  let v_a := X_H (a (θ + s)) + ε_val • g (θ + s) (a (θ + s))
  have hdX_sub : ‖(fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H (a (θ + s))) v_a‖ ≤
      M_H * Ne_n * C_γ * ε_val * ‖w‖ := by
    have hl := hMH_lip p₀ δ₀ hp₀_mem _ haw_in _ ha_in
    rw [add_sub_cancel_left] at hl
    have hew : ‖e w‖ ≤ Ne_n * ‖w‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
    calc ‖(fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H (a (θ + s))) v_a‖
        ≤ ‖fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H (a (θ + s))‖ * ‖v_a‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M_H * (Ne_n * ‖w‖)) * (C_γ * ε_val) :=
          mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hew hMH_pos.le))
            (ha_d1 _) (norm_nonneg _) (by positivity)
      _ = M_H * Ne_n * C_γ * ε_val * ‖w‖ := by ring
  have hdg_sub : ‖ε_val • (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w) -
      fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s))) (1, v_a)‖ ≤
      M_g * Ne_n * (1 + C_γ * ε_tail) * ε_val * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε_nn]
    have hl := hg_lip2 (θ + s) (θ + s) _ haw_in _ ha_in
    rw [sub_self, abs_zero, zero_add, add_sub_cancel_left] at hl
    have hew : ‖e w‖ ≤ Ne_n * ‖w‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
    have hp_n : ‖((1 : ℝ), v_a)‖ ≤ 1 + C_γ * ε_tail := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
      have hv_n : ‖v_a‖ ≤ C_γ * ε_tail :=
        (ha_d1 _).trans (mul_le_mul_of_nonneg_left hε_le hCγ.le)
      exact max_le (le_add_of_nonneg_right (by positivity))
        (hv_n.trans (le_add_of_nonneg_left zero_le_one))
    have h1 : ‖(fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w) -
        fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s))) (1, v_a)‖ ≤
        (M_g * (Ne_n * ‖w‖)) * (1 + C_γ * ε_tail) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hew hMg)) hp_n
          (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 hε_nn).trans_eq (by ring)
  have hsum := (norm_add_le _ _).trans (add_le_add hdX_sub hdg_sub)
  calc ‖tailDθ X_H e g ε_val a θ s w‖
      ≤ Nes_n * ‖(fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H (a (θ + s))) v_a +
        ε_val • (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w) -
          fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s))) (1, v_a)‖ :=
        (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
    _ ≤ Nes_n * ((M_H * Ne_n * C_γ + M_g * Ne_n * (1 + C_γ * ε_tail)) * ε_val * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hsum.trans_eq (by ring)) hNes_nn
    _ = Nes_n * (M_H * Ne_n * C_γ + M_g * Ne_n * (1 + C_γ * ε_tail)) * ε_val * ‖w‖ := by ring

/-- Exponential decay bound for the fixed point of a parameterized variational Lyapunov–Perron
operator on `ℝ≥0 →ᵇ (ℝ × ℝ)`. -/
theorem norm_tail_variational_fp_le
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : 0 < lam₂)
    {LP : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ))}
    (hLP_norm : ‖LP‖ ≤ 2 / min (-lam₁) lam₂)
    (hLP_exp : ∀ (w : ℝ≥0 →ᵇ (ℝ × ℝ)) (M : ℝ),
      (∀ s : ℝ, 0 ≤ s → ‖w s.toNNReal‖ ≤ M * Real.exp (-(min (-lam₁) lam₂ / 2) * s)) →
      ∀ τ : ℝ≥0,
        ‖LP w τ‖ ≤ (4 / min (-lam₁) lam₂) * M * Real.exp (-(min (-lam₁) lam₂ / 2) * (τ : ℝ)))
    {v_θ : ℝ≥0 →ᵇ (ℝ × ℝ)} {φ_x : ℝ≥0 →ᵇ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))}
    {K_θ r_ξ ε' : ℝ} (hKθ : 0 ≤ K_θ) (hr_ξ : 0 ≤ r_ξ) (hε' : 0 ≤ ε')
    (hv_pt : ∀ σ : ℝ≥0,
      ‖v_θ σ‖ ≤ 2 * K_θ * r_ξ * ε' * Real.exp (-(min (-lam₁) lam₂ / 2) * (σ : ℝ)))
    (hφ_bd : ∀ σ : ℝ≥0, ‖φ_x σ‖ ≤ min (-lam₁) lam₂ / 32)
    {δθ δξ : ℝ} {u : ℝ≥0 →ᵇ (ℝ × ℝ)}
    (hu_fix : u = homStableCLM lam₁ hlam₁ δξ +
      LP (δθ • v_θ + BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x u))
    (σ : ℝ≥0) :
    ‖u σ‖ ≤ (2 + (8 / min (-lam₁) lam₂) * (2 * K_θ * r_ξ)) * (|δξ| + ε' * |δθ|) *
      Real.exp (-(min (-lam₁) lam₂ / 2) * (σ : ℝ)) := by
  let α₀ : ℝ := min (-lam₁) lam₂
  have hα₀_pos : 0 < α₀ := lt_min (neg_pos.2 hlam₁) hlam₂
  have hφ_norm : ‖φ_x‖ ≤ α₀ / 32 := (BoundedContinuousFunction.norm_le (by positivity)).2 hφ_bd
  let linMap : (ℝ≥0 →ᵇ (ℝ × ℝ)) → (ℝ≥0 →ᵇ (ℝ × ℝ)) := fun w ↦
    homStableCLM lam₁ hlam₁ δξ +
      LP (δθ • v_θ + BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x w)
  have hlin_con : ContractingWith (1 / 2 : ℝ≥0) linMap := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    dsimp only [linMap]
    rw [add_sub_add_left_eq_sub, ← map_sub LP, add_sub_add_left_eq_sub,
      ← map_sub (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x)]
    have ha : ‖BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (w₁ - w₂)‖ ≤
        (α₀ / 32) * ‖w₁ - w₂‖ :=
      ((BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          ((BoundedContinuousFunction.norm_applyCLM_apply_le φ_x).trans hφ_norm) (norm_nonneg _))
    calc ‖LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (w₁ - w₂))‖
        ≤ ‖LP‖ * ‖BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (w₁ - w₂)‖ := LP.le_opNorm _
      _ ≤ (2 / α₀) * ((α₀ / 32) * ‖w₁ - w₂‖) :=
          mul_le_mul hLP_norm ha (norm_nonneg _) (by positivity)
      _ = (1 / 16) * ‖w₁ - w₂‖ := by
          field_simp [hα₀_pos.ne']
          ring
      _ ≤ (1 / 2) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hu_eq_fp : u = ContractingWith.fixedPoint _ hlin_con :=
    hlin_con.fixedPoint_unique hu_fix.symm
  let C_var : ℝ := 2 + (8 / α₀) * (2 * K_θ * r_ξ)
  have hCvar_nn : 0 ≤ C_var :=
    add_nonneg zero_le_two (mul_nonneg (div_nonneg (by norm_num) hα₀_pos.le)
      (mul_nonneg (mul_nonneg zero_le_two hKθ) hr_ξ))
  let B_V : ℝ := C_var * (|δξ| + ε' * |δθ|)
  let S_V := expDecaySub 0 B_V (α₀ / 2)
  have h0_in : (0 : ℝ≥0 →ᵇ (ℝ × ℝ)) ∈ S_V := fun τ ↦ by
    simp only [sub_zero, FunLike.coe_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg hCvar_nn
      (add_nonneg (abs_nonneg _) (mul_nonneg hε' (abs_nonneg _)))) (Real.exp_pos _).le
  have hmaps_V : MapsTo linMap S_V S_V := by
    intro w hw τ
    simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero]
    dsimp only [linMap]
    rw [FunLike.coe_add, Pi.add_apply]
    have hhom_v : ‖homStableCLM lam₁ hlam₁ δξ τ‖ ≤
        |δξ| * Real.exp (-(α₀ / 2) * (τ : ℝ)) :=
      norm_homStableCLM_apply_le_exp hlam₁
        (by linarith [min_le_left (-lam₁) lam₂] : α₀ / 2 ≤ -lam₁) δξ τ
    have hforce_v : ∀ s : ℝ, 0 ≤ s →
        ‖(δθ • v_θ + BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x w) s.toNNReal‖ ≤
          (2 * K_θ * r_ξ * (ε' * |δθ|) + (α₀ / 32) * B_V) * Real.exp (-(α₀ / 2) * s) := by
      intro s hs
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        BoundedContinuousFunction.applyCLM_apply]
      have ht1 : ‖δθ • v_θ s.toNNReal‖ ≤
          (2 * K_θ * r_ξ * (ε' * |δθ|)) * Real.exp (-(α₀ / 2) * s) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hv_s := hv_pt s.toNNReal
        rw [Real.coe_toNNReal s hs] at hv_s
        exact (mul_le_mul_of_nonneg_left hv_s (abs_nonneg δθ)).trans_eq (by ring)
      have ht2 : ‖φ_x s.toNNReal (w s.toNNReal)‖ ≤
          ((α₀ / 32) * B_V) * Real.exp (-(α₀ / 2) * s) := by
        have hw_s := hw s.toNNReal
        simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero, Real.coe_toNNReal s hs] at hw_s
        calc ‖φ_x s.toNNReal (w s.toNNReal)‖
            ≤ ‖φ_x s.toNNReal‖ * ‖w s.toNNReal‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (α₀ / 32) * (B_V * Real.exp (-(α₀ / 2) * s)) :=
              mul_le_mul (hφ_bd s.toNNReal) hw_s (norm_nonneg _) (by positivity)
          _ = ((α₀ / 32) * B_V) * Real.exp (-(α₀ / 2) * s) := by ring
      exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
    have hlp_v : ‖LP (δθ • v_θ + BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x w) τ‖ ≤
        ((4 / α₀) * (2 * K_θ * r_ξ) * (ε' * |δθ|) + (1 / 8) * B_V) *
          Real.exp (-(α₀ / 2) * (τ : ℝ)) := by
      have hraw := hLP_exp _ _ hforce_v τ
      have hcoef_eq :
          (4 / α₀) * (2 * K_θ * r_ξ * (ε' * |δθ|) + (α₀ / 32) * B_V) =
          (4 / α₀) * (2 * K_θ * r_ξ) * (ε' * |δθ|) + (1 / 8) * B_V := by
        field_simp [hα₀_pos.ne']
        ring
      exact hraw.trans_eq (congrArg (· * Real.exp (-(α₀ / 2) * (τ : ℝ))) hcoef_eq)
    have hcoef_v : |δξ| + ((4 / α₀) * (2 * K_θ * r_ξ) * (ε' * |δθ|) + (1 / 8) * B_V) ≤ B_V := by
      have hid : B_V -
          (|δξ| + ((4 / α₀) * (2 * K_θ * r_ξ) * (ε' * |δθ|) + (1 / 8) * B_V)) =
          (3 / 4 + (7 / α₀) * (2 * K_θ * r_ξ)) * |δξ| +
            (7 / 4 + (3 / α₀) * (2 * K_θ * r_ξ)) * (ε' * |δθ|) := by
        dsimp only [B_V, C_var]
        ring
      have hprod_nn : 0 ≤ ε' * |δθ| := mul_nonneg hε' (abs_nonneg _)
      have hpos_rem : 0 ≤ (3 / 4 + (7 / α₀) * (2 * K_θ * r_ξ)) * |δξ| +
          (7 / 4 + (3 / α₀) * (2 * K_θ * r_ξ)) * (ε' * |δθ|) := by positivity
      linarith
    calc ‖homStableCLM lam₁ hlam₁ δξ τ +
            LP (δθ • v_θ + BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x w) τ‖
        ≤ (|δξ| + ((4 / α₀) * (2 * K_θ * r_ξ) * (ε' * |δθ|) + (1 / 8) * B_V)) *
            Real.exp (-(α₀ / 2) * (τ : ℝ)) :=
          ((norm_add_le _ _).trans (add_le_add hhom_v hlp_v)).trans_eq (by ring)
      _ ≤ B_V * Real.exp (-(α₀ / 2) * (τ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef_v (Real.exp_pos _).le
  rw [hu_eq_fp]
  have hfp := fixedPoint_mem_of_isClosed hlin_con (isClosed_expDecaySub 0 B_V (α₀ / 2))
    h0_in hmaps_V σ
  simpa only [FunLike.coe_zero, Pi.zero_apply, sub_zero] using hfp

/-- Norm stability bound between perturbed and unperturbed variational fixed points on
`ℝ≥0 →ᵇ (ℝ × ℝ)`. -/
theorem norm_tail_variational_sub_le
    {LP : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ))}
    {α₀ : ℝ} (hα₀ : 0 < α₀) (hLP : ‖LP‖ ≤ 2 / α₀)
    {hom1 u₁ u₀ : ℝ≥0 →ᵇ (ℝ × ℝ)}
    {φ_x φ_x0 : ℝ≥0 →ᵇ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))}
    {B_φ B_u : ℝ} (hBφ : 0 ≤ B_φ)
    (hu₁ : u₁ = hom1 + LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x u₁))
    (hu₀ : u₀ = hom1 + LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 u₀))
    (hφ_bd : ∀ σ : ℝ≥0, ‖φ_x σ‖ ≤ α₀ / 32)
    (hφ_diff : ‖φ_x - φ_x0‖ ≤ B_φ)
    (hu₀_bd : ‖u₀‖ ≤ B_u) :
    ‖u₁ - u₀‖ ≤ (4 / α₀) * B_φ * B_u := by
  have hsub_u : u₁ - u₀ = LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (u₁ - u₀)) +
      LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) u₀) := by
    conv_lhs => rw [hu₁, hu₀]
    rw [add_sub_add_left_eq_sub, ← map_sub LP, ← map_add LP]
    congr 1
    refine BoundedContinuousFunction.ext fun σ ↦ ?_
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      BoundedContinuousFunction.applyCLM_apply, sub_apply, map_sub]
    abel
  have hφx_norm : ‖φ_x‖ ≤ α₀ / 32 := (BoundedContinuousFunction.norm_le (by positivity)).2 hφ_bd
  have hterm1 : ‖LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (u₁ - u₀))‖ ≤
      (1 / 2) * ‖u₁ - u₀‖ := by
    have ha1 : ‖BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (u₁ - u₀)‖ ≤
        (α₀ / 32) * ‖u₁ - u₀‖ :=
      ((BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          ((BoundedContinuousFunction.norm_applyCLM_apply_le φ_x).trans hφx_norm) (norm_nonneg _))
    calc ‖LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (u₁ - u₀))‖
        ≤ ‖LP‖ * ‖BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (u₁ - u₀)‖ := LP.le_opNorm _
      _ ≤ (2 / α₀) * ((α₀ / 32) * ‖u₁ - u₀‖) :=
          mul_le_mul hLP ha1 (norm_nonneg _) (by positivity)
      _ = (1 / 16) * ‖u₁ - u₀‖ := by
          field_simp [hα₀.ne']
          ring
      _ ≤ (1 / 2) * ‖u₁ - u₀‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hterm2 : ‖LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) u₀)‖ ≤
      (2 / α₀) * B_φ * B_u := by
    have ha2 : ‖BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) u₀‖ ≤ B_φ * B_u :=
      ((BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0)).le_opNorm u₀).trans
        (mul_le_mul ((BoundedContinuousFunction.norm_applyCLM_apply_le _).trans hφ_diff)
          hu₀_bd (norm_nonneg _) hBφ)
    calc ‖LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) u₀)‖
        ≤ ‖LP‖ * ‖BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) u₀‖ := LP.le_opNorm _
      _ ≤ (2 / α₀) * (B_φ * B_u) := mul_le_mul hLP ha2 (norm_nonneg _) (by positivity)
      _ = (2 / α₀) * B_φ * B_u := by ring
  have htri : ‖u₁ - u₀‖ ≤ (1 / 2) * ‖u₁ - u₀‖ + (2 / α₀) * B_φ * B_u := by
    calc ‖u₁ - u₀‖
        = ‖LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (u₁ - u₀)) +
            LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) u₀)‖ :=
          congrArg norm hsub_u
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hterm1 hterm2
  have h2_eq : 2 * ((2 / α₀) * B_φ * B_u) = (4 / α₀) * B_φ * B_u := by ring
  linarith

/-- Joint Fréchet differentiability of the radially cut-off tail Nemytskii operator on
`(ℝ × ℝ) × (ℝ≥0 →ᵇ (ℝ × ℝ))`. -/
theorem hasFDerivAt_tailNem_of_sq
    {r_loc L_q : ℝ} (hr_loc : 0 < r_loc) (hLq : 0 < L_q)
    {K_raw : ℝ → ℝ → (ℝ × ℝ) → ℝ × ℝ}
    {K_θ : ℝ → ℝ → (ℝ × ℝ) → ℝ × ℝ}
    {K_w : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {Nem_fn : ℝ → (ℝ≥0 →ᵇ (ℝ × ℝ)) → (ℝ≥0 →ᵇ (ℝ × ℝ))}
    (hNem_eval : ∀ (θ : ℝ) (z : ℝ≥0 →ᵇ (ℝ × ℝ)) (σ : ℝ≥0),
      Nem_fn θ z σ = K_raw θ (σ : ℝ) (TauCeti.radialRetraction r_loc (z σ)))
    {θ' ξ' : ℝ} {z' : ℝ≥0 →ᵇ (ℝ × ℝ)}
    (hz'_bd : ∀ σ : ℝ≥0, ‖z' σ‖ ≤ r_loc / 2)
    {v_θ' : ℝ≥0 →ᵇ (ℝ × ℝ)} {φ_x' : ℝ≥0 →ᵇ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))}
    (hv_eval : ∀ σ : ℝ≥0, v_θ' σ = K_θ θ' (σ : ℝ) (z' σ))
    (hφ_eval : ∀ σ : ℝ≥0, φ_x' σ = K_w θ' (σ : ℝ) (z' σ))
    (hsq_pt : ∀ (σ : ℝ≥0) (δθ : ℝ) (δz_σ : ℝ × ℝ),
      |δθ| ≤ r_loc / 8 → ‖δz_σ‖ ≤ r_loc / 8 →
      ‖K_raw (θ' + δθ) (σ : ℝ) (z' σ + δz_σ) - K_raw θ' (σ : ℝ) (z' σ) -
        (δθ • K_θ θ' (σ : ℝ) (z' σ) + K_w θ' (σ : ℝ) (z' σ) δz_σ)‖ ≤
        L_q * ‖(δθ, δz_σ)‖ ^ 2) :
    HasFDerivAt (fun pz : (ℝ × ℝ) × (ℝ≥0 →ᵇ (ℝ × ℝ)) ↦ Nem_fn pz.1.1 pz.2)
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v_θ').coprod
        (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x'))
      ((θ', ξ'), z') := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let δ_step : ℝ := min (r_loc / 8) (c / L_q)
  have hδ_pos : 0 < δ_step := lt_min (div_pos hr_loc (by norm_num)) (div_pos hc hLq)
  filter_upwards [ball_mem_nhds (0 : (ℝ × ℝ) × (ℝ≥0 →ᵇ (ℝ × ℝ))) hδ_pos] with dp hdp
  rw [mem_ball_zero_iff] at hdp
  rcases dp with ⟨⟨δθ, δξ⟩, δz⟩
  have hδθ_le : |δθ| ≤ r_loc / 8 :=
    ((le_max_left |δθ| |δξ|).trans ((le_max_left _ _).trans hdp.le)).trans (min_le_left _ _)
  have hδz_lt : ‖δz‖ < δ_step := (le_max_right _ _).trans_lt hdp
  have hdp_le_c : L_q * ‖((δθ, δξ), δz)‖ ≤ c := by
    have h1 : ‖((δθ, δξ), δz)‖ ≤ c / L_q := hdp.le.trans (min_le_right _ _)
    calc L_q * ‖((δθ, δξ), δz)‖ ≤ L_q * (c / L_q) := mul_le_mul_of_nonneg_left h1 hLq.le
      _ = c := mul_div_cancel₀ c hLq.ne'
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg hc.le (norm_nonneg _))).2 fun σ ↦ ?_
  simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, BoundedContinuousFunction.applyCLM_apply]
  rw [hNem_eval, hNem_eval, hv_eval, hφ_eval, FunLike.coe_add, Pi.add_apply]
  have hz_n : ‖z' σ‖ ≤ r_loc / 2 := hz'_bd σ
  have hδz_n : ‖δz σ‖ ≤ r_loc / 8 :=
    ((δz.norm_coe_le_norm σ).trans hδz_lt.le).trans (min_le_left _ _)
  have hsum_n : ‖z' σ + δz σ‖ ≤ r_loc := by
    calc ‖z' σ + δz σ‖ ≤ ‖z' σ‖ + ‖δz σ‖ := norm_add_le _ _
      _ ≤ r_loc / 2 + r_loc / 8 := add_le_add hz_n hδz_n
      _ ≤ r_loc := by linarith
  rw [TauCeti.radialRetraction_of_norm_le hsum_n,
    TauCeti.radialRetraction_of_norm_le (hz_n.trans (by linarith))]
  have hnorm_dp : ‖(δθ, δz σ)‖ ≤ ‖((δθ, δξ), δz)‖ := by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    exact max_le ((le_max_left _ _).trans (le_max_left _ _))
      ((δz.norm_coe_le_norm σ).trans (le_max_right _ _))
  calc ‖K_raw (θ' + δθ) (σ : ℝ) (z' σ + δz σ) - K_raw θ' (σ : ℝ) (z' σ) -
          (δθ • K_θ θ' (σ : ℝ) (z' σ) + K_w θ' (σ : ℝ) (z' σ) (δz σ))‖
      ≤ L_q * ‖(δθ, δz σ)‖ ^ 2 := hsq_pt σ δθ (δz σ) hδθ_le hδz_n
    _ ≤ L_q * ‖((δθ, δξ), δz)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_dp 2) hLq.le
    _ = (L_q * ‖((δθ, δξ), δz)‖) * ‖((δθ, δξ), δz)‖ := by ring
    _ ≤ c * ‖((δθ, δξ), δz)‖ := mul_le_mul_of_nonneg_right hdp_le_c (norm_nonneg _)

end TailKernel

end Dynamics
