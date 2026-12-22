/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsplundEnvelope
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Forward-Backward Envelope Subdifferential Calculus and Smoothness Decompositions

Variational analysis of the forward-backward envelope $\varphi_\lambda$ of a structured sum
$f + \psi$ on real Hilbert and finite-dimensional Euclidean spaces:

1. **General limiting subdifferential inclusion and stationary points**: the basic FBE
   subdifferential inclusion
   $\partial \varphi_\lambda(x) \subseteq \lambda^{-1}(I - \lambda \nabla^2 f(x))(x -
   \mathrm{prox}_{\lambda \psi}(x - \lambda \nabla f(x)))$
   (`innerLimitingSubdiff_forwardBackwardEnvelope_subset`) and the stationary-point implication
   yielding $x \in \mathrm{prox}_{\lambda \psi}(x - \lambda \nabla f(x))$,
   $-\nabla f(x) \in \widehat{\partial}\psi(x)$, and $0 \in \widehat{\partial}(f + \psi)(x)$
   under nonsingularity of $I - \lambda \nabla^2 f(x)$
   (`mem_highOrderProxOp_of_zero_mem_innerLimitingSubdiff_forwardBackwardEnvelope`).
2. **Smooth-minus-prox-regular decomposition**: $\varphi_\lambda = g - h$ where
   $g(x) = f(x) + \frac{1}{2\lambda}\|x\|^2$ is $C^{2,1}$ with Hessian lower-bounded by
   $\lambda^{-1} - L_f$ (`hessian_coercive_add_norm_sq_div`) and
   $h(x) = \langle \nabla f(x), x \rangle + A_\lambda \psi(x - \lambda \nabla f(x))$ is
   locally Lipschitz and prox-regular everywhere (`isProxRegularAt_inner_grad_add_asplundFun`).
3. **Closed-set indicator equality**: when $\psi = \delta_C$ for nonempty closed $C$ and
   $I - \lambda \nabla^2 f(x)$ is bijective, the basic FBE subdifferential inclusion holds as an
   exact equality with the Euclidean projection set $P_C(x - \lambda \nabla f(x))$
   (`innerLimitingSubdiff_forwardBackwardEnvelope_charIndicator`).
4. **Convex Moreau bridge and $C^{1,1}$ decomposition**: equivalence of `highOrderMoreauEnv`
   of order $2$ with `TauCeti.moreauYosida`, $C^{1,1}$ decomposition $\varphi_\lambda = g_c - h_c$
   for convex proper l.s.c. $\psi$, exact gradient formula
   `hasGradientAt_toReal_forwardBackwardEnvelope_of_convex`, and stationary-set / minimizer-set
   equalities (`setOf_gradient_toReal_forwardBackwardEnvelope_eq_zero`,
   `setOf_gradient_toReal_forwardBackwardEnvelope_eq_setOf_isMinOn_of_convex`).
5. **`[Nontrivial]` witnesses**: positive exact-equality and stationarity witness on `ℝ`, and
   sharpness counterexample on `EuclideanSpace ℝ (Fin 2)` showing failure of equality when
   $I - \lambda \nabla^2 f(x)$ is singular.

## Main declarations

- `VariationalAnalysis.forwardBackwardEnvelope_ne_bot`,
  `VariationalAnalysis.forwardBackwardEnvelope_ne_top`,
  `VariationalAnalysis.innerLimitingSubdiff_forwardBackwardEnvelope_subset`,
  `VariationalAnalysis.mem_highOrderProxOp_of_zero_mem_innerLimitingSubdiff_forwardBackwardEnvelope`
  (stationarity).
- `VariationalAnalysis.toReal_forwardBackwardEnvelope_eq_sub`,
  `VariationalAnalysis.contDiff_add_norm_sq_div`,
  `VariationalAnalysis.locallyLipschitz_fderiv_gradient_add_norm_sq_div`,
  `VariationalAnalysis.locallyLipschitz_inner_grad_add_asplundFun`,
  `VariationalAnalysis.isProxRegularAt_inner_grad_add_asplundFun`,
  `VariationalAnalysis.hessian_coercive_add_norm_sq_div`.
- `VariationalAnalysis.innerLimitingSubdiff_forwardBackwardEnvelope_charIndicator`.
- `VariationalAnalysis.highOrderMoreauEnv_two_eq_moreauYosida`,
  `VariationalAnalysis.highOrderProxThreshold_two_eq_top_of_convex`,
  `VariationalAnalysis.highOrderProxOp_two_eq_singleton_proximalOp`,
  `VariationalAnalysis.toReal_forwardBackwardEnvelope_eq_sub_half_norm_sq_grad`,
  `VariationalAnalysis.hasGradientAt_add_toReal_highOrderMoreauEnv_comp`,
  `VariationalAnalysis.locallyLipschitz_gradient_add_toReal_highOrderMoreauEnv_comp`,
  `VariationalAnalysis.isProxRegularAt_add_toReal_highOrderMoreauEnv_comp`,
  `VariationalAnalysis.hasGradientAt_half_mul_norm_sq_gradient`,
  `VariationalAnalysis.locallyLipschitz_gradient_half_mul_norm_sq_gradient`,
  `VariationalAnalysis.isProxRegularAt_half_mul_norm_sq_gradient`,
  `VariationalAnalysis.hasGradientAt_toReal_forwardBackwardEnvelope_of_convex`,
  `VariationalAnalysis.setOf_gradient_toReal_forwardBackwardEnvelope_eq_zero`,
  `VariationalAnalysis.setOf_gradient_toReal_forwardBackwardEnvelope_eq_setOf_isMinOn_of_convex`.
- `VariationalAnalysis.exists_nontrivial_forwardBackwardEnvelope_charIndicator_real`,
  `VariationalAnalysis.not_mem_innerLimitingSubdiff_forwardBackwardEnvelope_charIndicator_singular`.

## References

* Francisco J. Aragón-Artacho, Boris S. Mordukhovich, Pedro Pérez-Aros, *Coderivative-Based
  Semi-Newton Method in Nonsmooth Difference Programming*, arXiv:2301.03491 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

section PrivateHelpers

private lemma adjoint_fderiv_gradient_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H}
    (hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hH : DifferentiableAt ℝ (gradient f) x) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient f) x) = fderiv ℝ (gradient f) x := by
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient hf_ev hH.hasFDerivAt
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (hsymm u v).symm

private lemma adjoint_id_sub_smul_fderiv_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {lam : ℝ} {x : H}
    (hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hH : DifferentiableAt ℝ (gradient f) x) :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x) =
      ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x := by
  rw [map_sub, map_smul, ContinuousLinearMap.adjoint_id,
    adjoint_fderiv_gradient_eq hf_ev hH]

private lemma locallyLipschitzAt_bilin {E G₁ G₂ G₃ : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {u : E → G₁} {v : E → G₂} {x : E}
    (hu : LocallyLipschitzAt u x) (hv : LocallyLipschitzAt v x) :
    LocallyLipschitzAt (fun z ↦ B (u z) (v z)) x := by
  obtain ⟨Ku, U, hU, hlu⟩ := hu
  obtain ⟨Kv, V, hV, hlv⟩ := hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hV)
  let r₀ : ℝ := min r 1
  have hr₀ : 0 < r₀ := lt_min hr zero_lt_one
  have hsub : Metric.ball x r₀ ⊆ U ∩ V := fun z hz ↦
    hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  let Mu : ℝ := ‖u x‖ + (Ku : ℝ) * r₀
  let Mv : ℝ := ‖v x‖ + (Kv : ℝ) * r₀
  have hMu : ∀ z ∈ Metric.ball x r₀, ‖u z‖ ≤ Mu := fun z hz ↦ by
    have hd : dist (u z) (u x) ≤ (Ku : ℝ) * dist z x :=
      hlu.dist_le_mul z (hsub hz).1 x (hsub (Metric.mem_ball_self hr₀)).1
    have hzx : dist z x ≤ r₀ := (Metric.mem_ball.1 hz).le
    have htr : ‖u z‖ ≤ ‖u x‖ + dist (u z) (u x) := by
      rw [dist_eq_norm]
      simpa [add_sub_cancel] using norm_add_le (u x) (u z - u x)
    have hmul := mul_le_mul_of_nonneg_left hzx Ku.coe_nonneg
    dsimp only [Mu]; linarith
  have hMv : ∀ z ∈ Metric.ball x r₀, ‖v z‖ ≤ Mv := fun z hz ↦ by
    have hd : dist (v z) (v x) ≤ (Kv : ℝ) * dist z x :=
      hlv.dist_le_mul z (hsub hz).2 x (hsub (Metric.mem_ball_self hr₀)).2
    have hzx : dist z x ≤ r₀ := (Metric.mem_ball.1 hz).le
    have htr : ‖v z‖ ≤ ‖v x‖ + dist (v z) (v x) := by
      rw [dist_eq_norm]
      simpa [add_sub_cancel] using norm_add_le (v x) (v z - v x)
    have hmul := mul_le_mul_of_nonneg_left hzx Kv.coe_nonneg
    dsimp only [Mv]; linarith
  let K : ℝ≥0 := (‖B‖ * (Ku * Mv + Mu * Kv)).toNNReal
  refine ⟨K, Metric.ball x r₀, Metric.ball_mem_nhds x hr₀,
    lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
  have hsplit : B (u y) (v y) - B (u z) (v z) =
      B (u y - u z) (v y) + B (u z) (v y - v z) := by
    rw [map_sub, sub_apply, map_sub]; abel
  have h1 : ‖B (u y - u z) (v y)‖ ≤ ‖B‖ * ((Ku : ℝ) * dist y z * Mv) := by
    calc ‖B (u y - u z) (v y)‖
        ≤ ‖B (u y - u z)‖ * ‖v y‖ := (B (u y - u z)).le_opNorm (v y)
      _ ≤ (‖B‖ * ‖u y - u z‖) * Mv :=
          mul_le_mul (B.le_opNorm _) (hMv y hy) (norm_nonneg _) (by positivity)
      _ ≤ (‖B‖ * ((Ku : ℝ) * dist y z)) * Mv := by
          gcongr
          simpa [dist_eq_norm] using hlu.dist_le_mul y (hsub hy).1 z (hsub hz).1
      _ = ‖B‖ * ((Ku : ℝ) * dist y z * Mv) := by ring
  have h2 : ‖B (u z) (v y - v z)‖ ≤ ‖B‖ * (Mu * ((Kv : ℝ) * dist y z)) := by
    calc ‖B (u z) (v y - v z)‖
        ≤ ‖B (u z)‖ * ‖v y - v z‖ := (B (u z)).le_opNorm (v y - v z)
      _ ≤ (‖B‖ * Mu) * ((Kv : ℝ) * dist y z) := by
          gcongr
          · exact B.le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left (hMu z hz) (norm_nonneg _))
          · simpa [dist_eq_norm] using hlv.dist_le_mul y (hsub hy).2 z (hsub hz).2
      _ = ‖B‖ * (Mu * ((Kv : ℝ) * dist y z)) := by ring
  have hMu_nn : 0 ≤ Mu := by dsimp only [Mu]; positivity
  have hMv_nn : 0 ≤ Mv := by dsimp only [Mv]; positivity
  have hsum_nn : 0 ≤ ‖B‖ * ((Ku : ℝ) * Mv + Mu * (Kv : ℝ)) := by positivity
  rw [dist_eq_norm, hsplit]
  calc ‖B (u y - u z) (v y) + B (u z) (v y - v z)‖
      ≤ ‖B (u y - u z) (v y)‖ + ‖B (u z) (v y - v z)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ((Ku : ℝ) * Mv + Mu * (Kv : ℝ)) * dist y z := by linarith
    _ = (K : ℝ) * dist y z := by rw [Real.coe_toNNReal _ hsum_nn]

private lemma hasFDerivAt_inner_grad_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H}
    (hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hH : DifferentiableAt ℝ (gradient f) x) :
    HasFDerivAt (fun z : H ↦ ⟪gradient f z, z⟫)
      (innerSL ℝ (gradient f x + fderiv ℝ (gradient f) x x)) x := by
  have hinner := hH.hasFDerivAt.inner ℝ (hasFDerivAt_id x)
  refine hinner.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsymm : ∀ a b : H,
      ⟪fderiv ℝ (gradient f) x a, b⟫ = ⟪a, fderiv ℝ (gradient f) x b⟫ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hf_ev hH.hasFDerivAt
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, inner_add_left]
  rw [hsymm v x, real_inner_comm v (fderiv ℝ (gradient f) x x)]

private lemma contDiffAt_inner_grad_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (fun z : H ↦ ⟪gradient f z, z⟫) x :=
  (hf.gradient_right (m := 1) le_rfl).inner ℝ contDiffAt_id

private lemma hasFDerivAt_forwardBackwardSmoothPart {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {lam : ℝ} {x : H}
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam) - ⟪gradient f z, z⟫)
      (innerSL ℝ (lam⁻¹ • x - fderiv ℝ (gradient f) x x)) x := by
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hf_grad : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    (hasGradientAt_iff_hasFDerivAt.1 hf_diff.hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hnorm : HasFDerivAt (fun z : H ↦ ‖z‖ ^ 2 / (2 * lam)) (innerSL ℝ (lam⁻¹ • x)) x := by
    have h0 := (TauCeti.hasGradientAt_mul_norm_sq_add lam⁻¹ (0 : ℝ) x).hasFDerivAt
    convert h0 using 1
    · ext z; ring
    · ext v; simp
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hH : DifferentiableAt ℝ (gradient f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hlin := (hf_grad.add hnorm).sub (hasFDerivAt_inner_grad_self hf_ev hH)
  refine hlin.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, add_apply, innerSL_apply_apply, inner_add_left, inner_sub_left]
  ring

private lemma contDiffAt_forwardBackwardSmoothPart {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (lam : ℝ) {x : H}
    (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam) - ⟪gradient f z, z⟫) x :=
  ((hf.of_le one_le_two).add (((contDiffAt_id.norm_sq ℝ).div_const (2 * lam)))).sub
    (contDiffAt_inner_grad_self hf)

private lemma eq_of_mem_frechetSubdiff_coe_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {g' ξ : E →L[ℝ] ℝ} {x : E} (hg : HasFDerivAt g g' x)
    (hξ : ξ ∈ frechetSubdiff (fun u ↦ (g u : EReal)) x) : ξ = g' := by
  have hfun : (fun u ↦ (g u : EReal)) = fun u ↦ (0 : EReal) + (g u : EReal) := by ext u; simp
  rw [hfun, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg] at hξ
  have hle : ∀ v : E, (ξ - g') v ≤ 0 := fun v ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
    obtain ⟨r, hr, hball⟩ :=
      (mem_frechetSubdiff_iff_exists_pos.1 hξ).2.2 (δ / (‖v‖ + 1)) (div_pos hδ (by positivity))
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hlt : ‖(x + t • v) - x‖ < r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith
        _ = r / 2 := by dsimp only [t]; field_simp
        _ < r := half_lt_self hr
    have hi := hball (x + t • v) hlt
    rw [add_sub_cancel_left, EReal.toReal_zero, zero_add, ContinuousLinearMap.map_smul,
      smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hi
    have hdiv : (ξ - g') v ≤ (δ / (‖v‖ + 1)) * ‖v‖ := (mul_le_mul_iff_right₀ ht).1 (by linarith)
    have hbd : (δ / (‖v‖ + 1)) * ‖v‖ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
    linarith
  apply sub_eq_zero.1; ext v; change (ξ - g') v = 0
  exact le_antisymm (hle v) (by have := hle (-v); rw [map_neg] at this; linarith)

private lemma hasGradientAt_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {f' g' x : H}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {f' g' x : H}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z - g z) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

end PrivateHelpers

/-! ### General FBE Limiting Subdifferential Inclusion and Stationary Points -/

section SubdiffInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under properness of `ψ` and `0 < lam < highOrderProxThreshold ψ 2`,
`forwardBackwardEnvelope f ψ lam x ≠ ⊥` everywhere. -/
theorem forwardBackwardEnvelope_ne_bot (f : H → ℝ) {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (x : H) : forwardBackwardEnvelope f ψ lam x ≠ ⊥ := by
  rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f ψ hlam.ne' x]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    highOrderMoreauEnv_two_ne_bot hψ hlam hlam_lt (x - lam • gradient f x)⟩

/-- Under properness of `ψ` and `0 < lam`,
`forwardBackwardEnvelope f ψ lam x ≠ ⊤` everywhere. -/
theorem forwardBackwardEnvelope_ne_top (f : H → ℝ) {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (x : H) : forwardBackwardEnvelope f ψ lam x ≠ ⊤ := by
  rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f ψ hlam.ne' x]
  exact EReal.add_ne_top (EReal.coe_ne_top _)
    (highOrderMoreauEnv_ne_top hψ 2 lam (x - lam • gradient f x))

private lemma forwardBackwardEnvelope_eq_coe_add_neg_asplundFun (f : H → ℝ) {ψ : H → EReal}
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) :
    forwardBackwardEnvelope f ψ lam = fun z ↦
      ((-(asplundFun ψ lam (z - lam • gradient f z)).toReal : ℝ) : EReal) +
        ((f z + ‖z‖ ^ 2 / (2 * lam) - ⟪gradient f z, z⟫ : ℝ) : EReal) := by
  ext z
  have hbot := forwardBackwardEnvelope_ne_bot f hψ hlam hlam_lt z
  have htop := forwardBackwardEnvelope_ne_top f hψ hlam z
  rw [← EReal.coe_toReal htop hbot, toReal_forwardBackwardEnvelope_eq f hψ hlam hlam_lt z,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

/-- **General FBE limiting subdifferential inclusion** (`Subbasic`): in finite dimensions, for `f`
that is `C^2` at `x`, proper lower semicontinuous `ψ`, and
`0 < lam < highOrderProxThreshold ψ 2`,
`innerLimitingSubdiff (forwardBackwardEnvelope f ψ lam) x ⊆
  (fun p ↦ lam⁻¹ • ((I - lam • ∇²f(x)) (x - p))) '' highOrderProxOp ψ 2 lam (x - lam • ∇f(x))`.
-/
theorem innerLimitingSubdiff_forwardBackwardEnvelope_subset [FiniteDimensional ℝ H]
    {f : H → ℝ} {ψ : H → EReal} {x : H} (hf : ContDiffAt ℝ 2 f x)
    (hψ : IsProperPotential ψ) (hlsc : LowerSemicontinuous ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) :
    innerLimitingSubdiff (forwardBackwardEnvelope f ψ lam) x ⊆
      (fun p ↦ lam⁻¹ • ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x) (x - p))) ''
        highOrderProxOp ψ 2 lam (x - lam • gradient f x) := by
  intro w hw
  let G : H → H := fun z ↦ z - lam • gradient f z
  let L : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hH_cont : ContDiffAt ℝ 1 (gradient f) x := hf.gradient_right (m := 1) le_rfl
  have hH_diff : DifferentiableAt ℝ (gradient f) x := hH_cont.differentiableAt one_ne_zero
  have hG_strict : HasStrictFDerivAt G L x :=
    (hasStrictFDerivAt_id x).sub ((hH_cont.hasStrictFDerivAt_fderiv one_ne_zero).const_smul lam)
  have hL_adj : ContinuousLinearMap.adjoint L = L :=
    adjoint_id_sub_smul_fderiv_gradient hf_ev hH_diff
  rw [mem_innerLimitingSubdiff_iff,
    forwardBackwardEnvelope_eq_coe_add_neg_asplundFun f hψ hlam hlam_lt,
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt (contDiffAt_forwardBackwardSmoothPart lam hf),
    (hasFDerivAt_forwardBackwardSmoothPart hf).fderiv] at hw
  have hsub_eq : innerSL ℝ w - innerSL ℝ (lam⁻¹ • x - fderiv ℝ (gradient f) x x) =
      innerSL ℝ (w - lam⁻¹ • (L x)) := by
    ext v
    simp only [L, sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_sub, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul, innerSL_apply_apply, inner_sub_left]
  rw [hsub_eq] at hw
  have hmem_comp : w - lam⁻¹ • (L x) ∈
      innerLimitingSubdiff (fun z ↦ ((-(asplundFun ψ lam (G z)).toReal : ℝ) : EReal)) x := by
    simpa [mem_innerLimitingSubdiff_iff] using hw
  have hneg_lip : IsLocallyLipschitzAt (fun y ↦ -(asplundFun ψ lam y).toReal) (G x) :=
    locallyLipschitzAt_iff_isLocallyLipschitzAt.1
      ((locallyLipschitz_toReal_asplundFun hψ hlam hlam_lt).neg.locallyLipschitzAt (G x))
  have hchain := innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt hneg_lip hG_strict hmem_comp
  rw [hL_adj] at hchain
  obtain ⟨u, hu_mem, hu_eq⟩ := hchain
  obtain ⟨p, hp_prox, rfl⟩ := innerLimitingSubdiff_neg_asplundFun_subset hψ hlsc hlam hlam_lt
    (G x) hu_mem
  refine ⟨p, hp_prox, ?_⟩
  have hsub_p : w = lam⁻¹ • (L x) + L (-(lam⁻¹ • p)) := by
    rw [hu_eq]; abel
  change lam⁻¹ • (L (x - p)) = w
  rw [hsub_p, map_neg, map_smul, map_sub, smul_sub, sub_eq_add_neg]

/-- **Stationary-point implication** `(i)`: in finite dimensions, if
`0 ∈ innerLimitingSubdiff (forwardBackwardEnvelope f ψ lam) x` and `I - lam • ∇²f(x)` is
bijective, then `x ∈ highOrderProxOp ψ 2 lam (x - lam • gradient f x)`,
`-gradient f x ∈ innerFrechetSubdiff ψ x`, and
`0 ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal) + ψ z) x`. -/
theorem mem_highOrderProxOp_of_zero_mem_innerLimitingSubdiff_forwardBackwardEnvelope
    [FiniteDimensional ℝ H] {f : H → ℝ} {ψ : H → EReal} {x : H} (hf : ContDiffAt ℝ 2 f x)
    (hψ : IsProperPotential ψ) (hlsc : LowerSemicontinuous ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (hcrit : (0 : H) ∈ innerLimitingSubdiff (forwardBackwardEnvelope f ψ lam) x)
    (hbij : Function.Bijective (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)) :
    x ∈ highOrderProxOp ψ 2 lam (x - lam • gradient f x) ∧
      -gradient f x ∈ innerFrechetSubdiff ψ x ∧
      (0 : H) ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal) + ψ z) x := by
  obtain ⟨p, hp_prox, hp_eq⟩ :=
    innerLimitingSubdiff_forwardBackwardEnvelope_subset hf hψ hlsc hlam hlam_lt hcrit
  have hL0 : (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x) (x - p) = 0 :=
    smul_right_injective H (inv_ne_zero hlam.ne') (by simpa [smul_zero] using hp_eq)
  have hpx : p = x := (sub_eq_zero.1 (hbij.1 (by simpa using hL0))).symm
  have hx_prox : x ∈ highOrderProxOp ψ 2 lam (x - lam • gradient f x) := hpx ▸ hp_prox
  have hsub_psi : -gradient f x ∈ innerFrechetSubdiff ψ x := by
    have hfre := mem_frechetSubdiff_of_mem_highOrderProxOp one_lt_two hlam hx_prox
    have harg : (x - lam • gradient f x) - x = -(lam • gradient f x) := by abel
    rw [harg, sub_self, Real.rpow_zero, mul_one, one_div, map_neg, map_smul, smul_neg,
      smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hfre
    simpa [mem_innerFrechetSubdiff_iff] using hfre
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hf_grad : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    (hasGradientAt_iff_hasFDerivAt.1 hf_diff.hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsub_sum : (0 : H) ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal) + ψ z) x := by
    rw [mem_innerFrechetSubdiff_iff]
    have hfun : (fun z ↦ (f z : EReal) + ψ z) = fun z ↦ ψ z + (f z : EReal) := by
      ext z; exact add_comm _ _
    rw [hfun, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf_grad]
    simpa [mem_innerFrechetSubdiff_iff, map_zero, zero_sub] using hsub_psi
  exact ⟨hx_prox, hsub_psi, hsub_sum⟩

end SubdiffInclusion

/-! ### Smooth-Minus-Prox-Regular Decomposition and Hessian Coercivity -/

section ProxRegularDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit difference representation `(ii)`:
`(forwardBackwardEnvelope f ψ lam x).toReal =
  (f x + ‖x‖ ^ 2 / (2 * lam)) - (⟪gradient f x, x⟫ + (asplundFun ψ lam (x - lam • ∇f x)).toReal)`.
-/
theorem toReal_forwardBackwardEnvelope_eq_sub (f : H → ℝ) {ψ : H → EReal}
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) (x : H) :
    (forwardBackwardEnvelope f ψ lam x).toReal =
      (f x + ‖x‖ ^ 2 / (2 * lam)) -
        (⟪gradient f x, x⟫ + (asplundFun ψ lam (x - lam • gradient f x)).toReal) := by
  rw [toReal_forwardBackwardEnvelope_eq f hψ hlam hlam_lt x]
  ring

omit [CompleteSpace H] in
/-- Adding `‖z‖ ^ 2 / (2 * lam)` to a `C²` function yields a `C²` function. -/
theorem contDiff_add_norm_sq_div {f : H → ℝ} (hf : ContDiff ℝ 2 f) (lam : ℝ) :
    ContDiff ℝ 2 (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam)) :=
  hf.add ((contDiff_id.norm_sq ℝ).div_const (2 * lam))

/-- Under `ContDiff ℝ 2 f` and `LocallyLipschitz (fderiv ℝ (gradient f))`, the smooth part
`g z := f z + ‖z‖ ^ 2 / (2 * lam)` has locally Lipschitz Hessian `fderiv ℝ (gradient g)`. -/
theorem locallyLipschitz_fderiv_gradient_add_norm_sq_div {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_lip : LocallyLipschitz (fderiv ℝ (gradient f))) (lam : ℝ) :
    LocallyLipschitz (fderiv ℝ (gradient (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam)))) := by
  have hgrad_eq : gradient (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam)) =
      fun z ↦ gradient f z + lam⁻¹ • z := by
    ext z
    have hnorm : HasGradientAt (fun w : H ↦ ‖w‖ ^ 2 / (2 * lam)) (lam⁻¹ • z) z := by
      convert TauCeti.hasGradientAt_mul_norm_sq_add lam⁻¹ (0 : ℝ) z using 1
      ext w; ring
    exact HasGradientAt.gradient
      (hasGradientAt_add (hf.differentiable (by norm_num) z).hasGradientAt hnorm)
  have hfderiv_eq : fderiv ℝ (gradient (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam))) =
      fun z ↦ fderiv ℝ (gradient f) z + lam⁻¹ • ContinuousLinearMap.id ℝ H := by
    rw [hgrad_eq]
    ext z v
    have hdiff1 : DifferentiableAt ℝ (gradient f) z :=
      (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero z
    have hfd := hdiff1.hasFDerivAt.add (lam⁻¹ • ContinuousLinearMap.id ℝ H).hasFDerivAt
    exact congrArg (· v) hfd.fderiv
  rw [hfderiv_eq]
  intro x
  obtain ⟨K, U, hU, hlip⟩ := hf_lip x
  refine ⟨K, U, hU, lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
  simpa [dist_eq_norm, add_sub_add_right_eq_sub] using hlip.dist_le_mul y hy z hz

/-- Under `ContDiff ℝ 2 f`, proper `ψ`, and `0 < lam < highOrderProxThreshold ψ 2`, the nonsmooth
component `h z := ⟪gradient f z, z⟫ + (asplundFun ψ lam (z - lam • gradient f z)).toReal` is
locally Lipschitz everywhere on `H`. -/
theorem locallyLipschitz_inner_grad_add_asplundFun {f : H → ℝ} {ψ : H → EReal}
    (hf : ContDiff ℝ 2 f) (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) :
    LocallyLipschitz (fun z : H ↦
      ⟪gradient f z, z⟫ + (asplundFun ψ lam (z - lam • gradient f z)).toReal) := by
  have hG_c1 : ContDiff ℝ 1 (fun z : H ↦ z - lam • gradient f z) :=
    contDiff_id.sub ((hf.gradient_right (m := 1) le_rfl).const_smul lam)
  have hinner_c1 : ContDiff ℝ 1 (fun z : H ↦ ⟪gradient f z, z⟫) :=
    (hf.gradient_right (m := 1) le_rfl).inner ℝ contDiff_id
  intro x
  have h1 : LocallyLipschitzAt (fun z : H ↦ ⟪gradient f z, z⟫) x :=
    hinner_c1.contDiffAt.locallyLipschitzAt
  have h2 : LocallyLipschitzAt (fun z : H ↦ (asplundFun ψ lam (z - lam • gradient f z)).toReal)
      x :=
    ((locallyLipschitz_toReal_asplundFun hψ hlam hlam_lt).locallyLipschitzAt _).comp
      hG_c1.contDiffAt.locallyLipschitzAt
  exact h1.add h2

/-- **Prox-regularity of the nonsmooth FBE component** (`ii`): when `f` is `C^{2,1}` (`ContDiff ℝ 2`
with locally Lipschitz Hessian `fderiv ℝ (gradient f)`), `ψ` is proper, and
`0 < lam < highOrderProxThreshold ψ 2`, the function
`h z := ⟪gradient f z, z⟫ + (asplundFun ψ lam (z - lam • gradient f z)).toReal` is prox-regular at
every `x : H`. -/
theorem isProxRegularAt_inner_grad_add_asplundFun {f : H → ℝ} {ψ : H → EReal}
    (hf : ContDiff ℝ 2 f) (hf_lip : LocallyLipschitz (fderiv ℝ (gradient f)))
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) (x : H) :
    IsProxRegularAt (fun z : H ↦
      ((⟪gradient f z, z⟫ + (asplundFun ψ lam (z - lam • gradient f z)).toReal : ℝ) : EReal))
      x := by
  let G : H → H := fun z ↦ z - lam • gradient f z
  have hH_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) le_rfl
  have hG_c1 : ContDiff ℝ 1 G := contDiff_id.sub (hH_c1.const_smul lam)
  have hG_diff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ G z :=
    Eventually.of_forall (hG_c1.differentiable one_ne_zero)
  have hG_fderiv : fderiv ℝ G =
      fun z ↦ ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) z := by
    ext z v
    have hfd := (hasFDerivAt_id z).sub
      ((hH_c1.differentiable one_ne_zero z).hasFDerivAt.const_smul lam)
    exact congrArg (· v) hfd.fderiv
  have hG_lip : LocallyLipschitzAt (fderiv ℝ G) x := by
    rw [hG_fderiv]
    obtain ⟨K, U, hU, hlip⟩ := hf_lip x
    refine ⟨‖lam‖₊ * K, U, hU, lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul, norm_sub_rev, NNReal.coe_mul,
      coe_nnNorm, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hlip.dist_le_mul y hy z hz) (abs_nonneg lam)
  have hcomp_prox : IsProxRegularAt (fun z : H ↦ ((asplundFun ψ lam (G z)).toReal : EReal)) x :=
    isProxRegularAt_convex_comp_of_localLipschitz_fderiv
      (ψ := fun y ↦ (asplundFun ψ lam y).toReal) (G := G)
      (convexOn_toReal_asplundFun hψ hlam hlam_lt)
      (continuous_toReal_asplundFun hψ hlam hlam_lt) hG_diff hG_lip
  let k : H → ℝ := fun z ↦ ⟪gradient f z, z⟫
  have hk_diff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ k z :=
    Eventually.of_forall fun z ↦ (contDiffAt_inner_grad_self hf.contDiffAt).differentiableAt
      one_ne_zero
  have hk_fderiv : fderiv ℝ k =
      fun z ↦ innerSL ℝ (gradient f z) + (innerSL ℝ z).comp (fderiv ℝ (gradient f) z) := by
    ext z v
    have hfd := (hH_c1.differentiable one_ne_zero z).hasFDerivAt.inner ℝ (hasFDerivAt_id z)
    have heq := congrArg (· v) hfd.fderiv
    simpa [k, innerSL_apply_apply, real_inner_comm] using heq
  have hk_lip : LocallyLipschitzAt (fderiv ℝ k) x := by
    rw [hk_fderiv]
    have h1 : LocallyLipschitzAt (fun z ↦ innerSL ℝ (gradient f z)) x :=
      ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).lipschitzWith.locallyLipschitzAt (gradient f x)).comp
        hH_c1.contDiffAt.locallyLipschitzAt
    have h2 : LocallyLipschitzAt (fun z ↦ (innerSL ℝ z).comp (fderiv ℝ (gradient f) z)) x :=
      locallyLipschitzAt_bilin (ContinuousLinearMap.compL ℝ H H ℝ)
        ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).lipschitzWith.locallyLipschitzAt x) (hf_lip x)
    exact h1.add h2
  have hsum := hcomp_prox.add_of_localLipschitz_fderiv hk_diff hk_lip
  convert hsum using 2 with z
  rw [← EReal.coe_add]; congr 1; exact add_comm _ _

/-- **Hessian coercivity bound** (`ii`): under `TauCeti.HasLipschitzGrad L_f f (gradient f)` and
`ContDiffAt ℝ 2 f x`, the Hessian of `g z := f z + ‖z‖ ^ 2 / (2 * lam)` satisfies
`(1 / lam - L_f) * ‖d‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g) x d, d⟫` for all `d : H`. -/
theorem hessian_coercive_add_norm_sq_div {L_f lam : ℝ} {f : H → ℝ} {x : H}
    (hL : TauCeti.HasLipschitzGrad L_f f (gradient f)) (hf : ContDiffAt ℝ 2 f x) (d : H) :
    (1 / lam - L_f) * ‖d‖ ^ 2 ≤
      ⟪fderiv ℝ (gradient (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam))) x d, d⟫ := by
  have hgrad_eq : gradient (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam)) =
      fun z ↦ gradient f z + lam⁻¹ • z := by
    ext z
    have hf_grad : HasGradientAt f (gradient f z) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hL.hasFDerivAt z).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hnorm : HasGradientAt (fun w : H ↦ ‖w‖ ^ 2 / (2 * lam)) (lam⁻¹ • z) z := by
      convert TauCeti.hasGradientAt_mul_norm_sq_add lam⁻¹ (0 : ℝ) z using 1
      ext w; ring
    exact HasGradientAt.gradient (hasGradientAt_add hf_grad hnorm)
  have hH_diff : DifferentiableAt ℝ (gradient f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfderiv_g :
      fderiv ℝ (gradient (fun z : H ↦ f z + ‖z‖ ^ 2 / (2 * lam))) x d =
        fderiv ℝ (gradient f) x d + lam⁻¹ • d := by
    rw [hgrad_eq]
    have hfd := hH_diff.hasFDerivAt.add (lam⁻¹ • ContinuousLinearMap.id ℝ H).hasFDerivAt
    exact congrArg (· d) hfd.fderiv
  have hH_bound : ‖fderiv ℝ (gradient f) x d‖ ≤ L_f * ‖d‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (‖d‖ + 1) := div_pos hε (by positivity)
    have hbo := hH_diff.hasFDerivAt.isLittleO.bound hε'
    have htend : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa using (tendsto_const_nhds (x := x)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const d)
    have hIoi : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨t, htb, ht0⟩ := ((htend.eventually hbo).and hIoi).exists
    change 0 < t at ht0
    rw [add_sub_cancel_left, map_smul] at htb
    have hlip := hL.lipschitz (x + t • d) x
    rw [add_sub_cancel_left] at hlip
    have ht_norm : ‖t • d‖ = t * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have htri : ‖t • fderiv ℝ (gradient f) x d‖ ≤
        ‖gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d‖ +
          ‖gradient f (x + t • d) - gradient f x‖ := by
      have heq : t • fderiv ℝ (gradient f) x d =
          -(gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d) +
            (gradient f (x + t • d) - gradient f x) := by abel
      calc ‖t • fderiv ℝ (gradient f) x d‖
          = ‖-(gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d) +
              (gradient f (x + t • d) - gradient f x)‖ := congrArg norm heq
        _ ≤ ‖-(gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d)‖ +
              ‖gradient f (x + t • d) - gradient f x‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    rw [norm_smul, Real.norm_of_nonneg ht0.le] at htri
    have hcomb : t * ‖fderiv ℝ (gradient f) x d‖ ≤ t * (L_f * ‖d‖ + ε) := by
      calc t * ‖fderiv ℝ (gradient f) x d‖
          ≤ (ε / (‖d‖ + 1)) * (t * ‖d‖) + L_f * (t * ‖d‖) := by
            nlinarith [ht_norm ▸ htb, ht_norm ▸ hlip]
        _ = t * (ε * (‖d‖ / (‖d‖ + 1)) + L_f * ‖d‖) := by ring
        _ ≤ t * (ε * 1 + L_f * ‖d‖) := by
            gcongr
            rw [div_le_one (by positivity)]; linarith
        _ = t * (L_f * ‖d‖ + ε) := by ring
    exact le_of_mul_le_mul_left hcomb ht0
  have hcs : -⟪fderiv ℝ (gradient f) x d, d⟫ ≤ L_f * ‖d‖ ^ 2 := by
    calc -⟪fderiv ℝ (gradient f) x d, d⟫
        ≤ ‖fderiv ℝ (gradient f) x d‖ * ‖d‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (L_f * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hH_bound (norm_nonneg d)
      _ = L_f * ‖d‖ ^ 2 := by ring
  rw [hfderiv_g, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, one_div]
  linarith

end ProxRegularDecomposition

/-! ### Indicator Specialization and Exact Equality -/

section IndicatorEquality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Indicator projection equality for the FBE** (`iii`): in finite dimensions, for a nonempty
closed set `C : Set H`, `f` that is `C²` at `x`, `0 < lam`, and invertible
`I - lam • ∇²f(x)`,
`innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) lam) x =
  (fun p ↦ lam⁻¹ • ((I - lam • ∇²f(x)) (x - p))) '' P_C(x - lam • ∇f(x))`. -/
theorem innerLimitingSubdiff_forwardBackwardEnvelope_charIndicator
    {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) {f : H → ℝ} {x : H}
    (hf : ContDiffAt ℝ 2 f x) {lam : ℝ} (hlam : 0 < lam)
    (hbij : Function.Bijective (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)) :
    innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) lam) x =
      (fun p ↦ lam⁻¹ • ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x) (x - p))) ''
        {y ∈ C | dist (x - lam • gradient f x) y = Metric.infDist (x - lam • gradient f x) C} := by
  have hψ : IsProperPotential (charIndicator C) :=
    ⟨charIndicator_ne_bot C, let ⟨z₀, hz₀⟩ := hC_ne; ⟨z₀, by simp [hz₀]⟩⟩
  have hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold (charIndicator C) 2 := by
    rw [highOrderProxThreshold_charIndicator]; exact ENNReal.ofReal_lt_top
  let G : H → H := fun z ↦ z - lam • gradient f z
  let L : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hH_cont : ContDiffAt ℝ 1 (gradient f) x := hf.gradient_right (m := 1) le_rfl
  have hH_diff : DifferentiableAt ℝ (gradient f) x := hH_cont.differentiableAt one_ne_zero
  have hG_strict : HasStrictFDerivAt G L x :=
    (hasStrictFDerivAt_id x).sub ((hH_cont.hasStrictFDerivAt_fderiv one_ne_zero).const_smul lam)
  have hL_adj : ContinuousLinearMap.adjoint L = L :=
    adjoint_id_sub_smul_fderiv_gradient hf_ev hH_diff
  have hneg_lip : IsLocallyLipschitzAt
      (fun y ↦ -(asplundFun (charIndicator C) lam y).toReal) (G x) :=
    locallyLipschitzAt_iff_isLocallyLipschitzAt.1
      ((locallyLipschitz_toReal_asplundFun hψ hlam hlam_lt).neg.locallyLipschitzAt (G x))
  have hchain :
      innerLimitingSubdiff
          (fun z ↦ ((-(asplundFun (charIndicator C) lam (G z)).toReal : ℝ) : EReal)) x =
        L '' ((fun p ↦ -(lam⁻¹ • p)) ''
          {y ∈ C | dist (G x) y = Metric.infDist (G x) C}) := by
    rw [innerLimitingSubdiff_comp_eq_of_diffeo hneg_lip hG_strict hbij, hL_adj]
    simpa only [EReal.coe_neg] using
      congrArg (L '' ·) (innerLimitingSubdiff_neg_asplundFun_charIndicator hC_ne hC_cl hlam (G x))
  ext w
  rw [mem_innerLimitingSubdiff_iff,
    forwardBackwardEnvelope_eq_coe_add_neg_asplundFun f hψ hlam hlam_lt,
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt (contDiffAt_forwardBackwardSmoothPart lam hf),
    (hasFDerivAt_forwardBackwardSmoothPart hf).fderiv]
  have hsub_eq : innerSL ℝ w - innerSL ℝ (lam⁻¹ • x - fderiv ℝ (gradient f) x x) =
      innerSL ℝ (w - lam⁻¹ • (L x)) := by
    ext v
    simp only [L, sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_sub, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul, innerSL_apply_apply, inner_sub_left]
  rw [hsub_eq]
  change w - lam⁻¹ • (L x) ∈
      innerLimitingSubdiff
        (fun z ↦ ((-(asplundFun (charIndicator C) lam (G z)).toReal : ℝ) : EReal)) x ↔
    w ∈ (fun p ↦ lam⁻¹ • (L (x - p))) '' {y ∈ C | dist (G x) y = Metric.infDist (G x) C}
  rw [hchain]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hwp⟩
    refine ⟨p, hp, ?_⟩
    have h1 : w = lam⁻¹ • (L x) + L (-(lam⁻¹ • p)) := by rw [hwp]; abel
    change lam⁻¹ • (L (x - p)) = w
    rw [h1, map_neg, map_smul, map_sub, smul_sub, sub_eq_add_neg]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨-(lam⁻¹ • p), ⟨p, hp, rfl⟩, ?_⟩
    simp only [map_sub, map_smul, map_neg, smul_sub]
    abel

end IndicatorEquality

/-! ### Convex Moreau Bridge, `C^{1,1}` Decomposition, and Stationary Set Equality -/

section ConvexDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Exact coincidence between `highOrderMoreauEnv ψ 2 lam` and `TauCeti.moreauYosida ψ lam.toNNReal`
for `0 < lam`. -/
theorem highOrderMoreauEnv_two_eq_moreauYosida (ψ : H → EReal) {lam : ℝ} (hlam : 0 < lam)
    (x : H) :
    highOrderMoreauEnv ψ 2 lam x = TauCeti.moreauYosida ψ lam.toNNReal x := by
  have hτ : 0 < lam.toNNReal := Real.toNNReal_pos.2 hlam
  rw [highOrderMoreauEnv_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine iInf_congr fun z ↦ ?_
  rw [highOrderProxObj_apply, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z,
    Real.rpow_two, dist_eq_norm, Real.coe_toNNReal lam hlam.le]

/-- Every proper, convex-epigraph, lower semicontinuous potential `ψ` has quadratic prox-boundedness
threshold `highOrderProxThreshold ψ 2 = ⊤`. -/
theorem highOrderProxThreshold_two_eq_top_of_convex {ψ : H → EReal}
    (hψ : IsProperPotential ψ) (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) :
    highOrderProxThreshold ψ 2 = ⊤ := by
  rw [highOrderProxThreshold_def, sSup_eq_top]
  intro b hb
  let γ : ℝ := b.toReal + 1
  have hγ : 0 < γ := by positivity
  have hγ_lt : b < ENNReal.ofReal γ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by dsimp only [γ]; linarith)
  refine ⟨ENNReal.ofReal γ, ⟨γ, hγ, rfl, 0, ?_⟩, hγ_lt⟩
  rw [highOrderMoreauEnv_two_eq_moreauYosida ψ hγ 0]
  exact bot_lt_iff_ne_bot.2 (moreauYosida_ne_bot hψ hconv hlsc (Real.toNNReal_pos.2 hγ) 0)

/-- For proper, convex-epigraph, lower semicontinuous `ψ` on a Hilbert space and `0 < lam`,
`highOrderProxOp ψ 2 lam x = {proximalOp ψ lam.toNNReal x}`. -/
theorem highOrderProxOp_two_eq_singleton_proximalOp [CompleteSpace H] {ψ : H → EReal}
    (hψ : IsProperPotential ψ) (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    highOrderProxOp ψ 2 lam x = {proximalOp ψ lam.toNNReal x} := by
  have hτ : 0 < lam.toNNReal := Real.toNNReal_pos.2 hlam
  rw [← moreauYosidaResolvent_eq_singleton_proximalOp hψ hconv hlsc hτ x]
  ext y
  rw [mem_highOrderProxOp_iff, TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida,
    highOrderMoreauEnv_two_eq_moreauYosida ψ hlam x]
  have hbot := moreauYosida_ne_bot hψ hconv hlsc hτ x
  have htop := moreauYosida_ne_top hψ hτ x
  simp only [ne_eq, hbot, not_false_eq_true, htop, edist_ne_top, true_and]
  rw [highOrderProxObj_apply, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y,
    Real.rpow_two, dist_eq_norm, Real.coe_toNNReal lam hlam.le]

section ConvexCalculus

variable [CompleteSpace H]

/-- Convex Moreau decomposition of the real-valued FBE (`iv`):
`(forwardBackwardEnvelope f ψ lam x).toReal =
  (f x + (highOrderMoreauEnv ψ 2 lam (x - lam • ∇f x)).toReal) - (lam / 2) * ‖∇f x‖ ^ 2`. -/
theorem toReal_forwardBackwardEnvelope_eq_sub_half_norm_sq_grad (f : H → ℝ) {ψ : H → EReal}
    (hψ : IsProperPotential ψ) (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    (forwardBackwardEnvelope f ψ lam x).toReal =
      (f x + (highOrderMoreauEnv ψ 2 lam (x - lam • gradient f x)).toReal) -
        (lam / 2) * ‖gradient f x‖ ^ 2 := by
  have hτ : 0 < lam.toNNReal := Real.toNNReal_pos.2 hlam
  let y : H := x - lam • gradient f x
  have hbot : highOrderMoreauEnv ψ 2 lam y ≠ ⊥ := by
    rw [highOrderMoreauEnv_two_eq_moreauYosida ψ hlam y]
    exact moreauYosida_ne_bot hψ hconv hlsc hτ y
  have htop := highOrderMoreauEnv_ne_top hψ 2 lam y
  rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f ψ hlam.ne' x]
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  ring

/-- Fréchet differentiability and exact gradient of the first convex-case component
`g_c z := f z + (highOrderMoreauEnv ψ 2 lam (z - lam • ∇f z)).toReal` (`iv`). -/
theorem hasGradientAt_add_toReal_highOrderMoreauEnv_comp {f : H → ℝ} {ψ : H → EReal} {x : H}
    (hf : ContDiffAt ℝ 2 f x) (hψ : IsProperPotential ψ)
    (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous ψ)
    {lam : ℝ} (hlam : 0 < lam) :
    HasGradientAt
      (fun z : H ↦ f z + (highOrderMoreauEnv ψ 2 lam (z - lam • gradient f z)).toReal)
      (gradient f x + (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
        (lam⁻¹ • ((x - lam • gradient f x) -
          proximalOp ψ lam.toNNReal (x - lam • gradient f x)))) x := by
  have hτ : 0 < lam.toNNReal := Real.toNNReal_pos.2 hlam
  have hfun_eq :
      (fun z : H ↦ f z + (highOrderMoreauEnv ψ 2 lam (z - lam • gradient f z)).toReal) =
        fun z ↦ f z + (TauCeti.moreauYosida ψ lam.toNNReal (z - lam • gradient f z)).toReal := by
    ext z; rw [highOrderMoreauEnv_two_eq_moreauYosida ψ hlam]
  rw [hfun_eq]
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hf_grad := hf_diff.hasGradientAt
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hH_cont : ContDiffAt ℝ 1 (gradient f) x := hf.gradient_right (m := 1) le_rfl
  have hH_diff : DifferentiableAt ℝ (gradient f) x := hH_cont.differentiableAt one_ne_zero
  let G : H → H := fun z ↦ z - lam • gradient f z
  let L : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x
  have hG_fd : HasFDerivAt G L x := (hasFDerivAt_id x).sub (hH_diff.hasFDerivAt.const_smul lam)
  have hM_grad := hasGradientAt_toReal_moreauYosida hψ hconv hlsc hτ (G x)
  rw [Real.coe_toNNReal lam hlam.le] at hM_grad
  have hM_fd := (hasGradientAt_iff_hasFDerivAt.1 hM_grad).comp x hG_fd
  have hM_grad_comp : HasGradientAt (fun z ↦ (TauCeti.moreauYosida ψ lam.toNNReal (G z)).toReal)
      (L (lam⁻¹ • (G x - proximalOp ψ lam.toNNReal (G x)))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hM_fd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hL_adj := adjoint_id_sub_smul_fderiv_gradient (lam := lam) hf_ev hH_diff
    change ⟪lam⁻¹ • (G x - proximalOp ψ lam.toNNReal (G x)), L v⟫ =
      (InnerProductSpace.toDual ℝ H (L (lam⁻¹ • (G x - proximalOp ψ lam.toNNReal (G x))))) v
    rw [InnerProductSpace.toDual_apply_apply, ← ContinuousLinearMap.adjoint_inner_left L, hL_adj]
  exact hasGradientAt_add hf_grad hM_grad_comp

/-- When `f` is `C^{2,1}` and `ψ` is proper convex l.s.c., the first convex-case component
`g_c z := f z + (highOrderMoreauEnv ψ 2 lam (z - lam • ∇f z)).toReal` has locally Lipschitz
gradient (`C^{1,1}`). -/
theorem locallyLipschitz_gradient_add_toReal_highOrderMoreauEnv_comp {f : H → ℝ} {ψ : H → EReal}
    (hf : ContDiff ℝ 2 f) (hf_lip : LocallyLipschitz (fderiv ℝ (gradient f)))
    (hψ : IsProperPotential ψ) (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) {lam : ℝ} (hlam : 0 < lam) :
    LocallyLipschitz (gradient
      (fun z : H ↦ f z + (highOrderMoreauEnv ψ 2 lam (z - lam • gradient f z)).toReal)) := by
  have hτ : 0 < lam.toNNReal := Real.toNNReal_pos.2 hlam
  have hH_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) le_rfl
  let G : H → H := fun z ↦ z - lam • gradient f z
  have hG_c1 : ContDiff ℝ 1 G := contDiff_id.sub (hH_c1.const_smul lam)
  have hgrad_eq : gradient
      (fun z : H ↦ f z + (highOrderMoreauEnv ψ 2 lam (z - lam • gradient f z)).toReal) =
      fun x ↦ gradient f x + (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
        (gradient (fun y ↦ (TauCeti.moreauYosida ψ lam.toNNReal y).toReal) (G x)) := by
    ext x
    rw [(hasGradientAt_add_toReal_highOrderMoreauEnv_comp hf.contDiffAt hψ hconv hlsc
        hlam).gradient,
      gradient_toReal_moreauYosida hψ hconv hlsc hτ (G x), Real.coe_toNNReal lam hlam.le]
  rw [hgrad_eq]
  have hM_lip :
      LocallyLipschitz (gradient (fun y ↦ (TauCeti.moreauYosida ψ lam.toNNReal y).toReal)) :=
    (lipschitzWith_gradient_toReal_moreauYosida hψ hconv hlsc hτ).locallyLipschitz
  intro x
  have h1 : LocallyLipschitzAt (gradient f) x := hH_c1.contDiffAt.locallyLipschitzAt
  have hL_lip : LocallyLipschitzAt
      (fun z ↦ ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) z) x := by
    obtain ⟨K, U, hU, hlip⟩ := hf_lip x
    refine ⟨‖lam‖₊ * K, U, hU, lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul, norm_sub_rev, NNReal.coe_mul,
      coe_nnNorm, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hlip.dist_le_mul y hy z hz) (abs_nonneg lam)
  have h2 : LocallyLipschitzAt
      (fun z ↦ (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) z)
        (gradient (fun y ↦ (TauCeti.moreauYosida ψ lam.toNNReal y).toReal) (G z))) x :=
    locallyLipschitzAt_bilin (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) hL_lip
      ((hM_lip.locallyLipschitzAt (G x)).comp hG_c1.contDiffAt.locallyLipschitzAt)
  exact h1.add h2

/-- When `f` is `C^{2,1}` and `ψ` is proper convex l.s.c., the first convex-case component
`g_c z := f z + (highOrderMoreauEnv ψ 2 lam (z - lam • ∇f z)).toReal` is prox-regular at every
`x : H` (`iv`). -/
theorem isProxRegularAt_add_toReal_highOrderMoreauEnv_comp {f : H → ℝ} {ψ : H → EReal}
    (hf : ContDiff ℝ 2 f) (hf_lip : LocallyLipschitz (fderiv ℝ (gradient f)))
    (hψ : IsProperPotential ψ) (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    IsProxRegularAt (fun z : H ↦
      ((f z + (highOrderMoreauEnv ψ 2 lam (z - lam • gradient f z)).toReal : ℝ) : EReal)) x :=
  isProxRegularAt_of_localLipschitzGrad
    (Eventually.of_forall fun z ↦
      (hasGradientAt_iff_hasFDerivAt.1
        (hasGradientAt_add_toReal_highOrderMoreauEnv_comp hf.contDiffAt hψ hconv hlsc hlam
          (x := z)).differentiableAt.hasGradientAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp))
    ((locallyLipschitz_gradient_add_toReal_highOrderMoreauEnv_comp hf hf_lip hψ hconv hlsc
      hlam).locallyLipschitzAt x)

/-- Fréchet differentiability and exact gradient of the second convex-case component
`h_c z := (lam / 2) * ‖∇f z‖ ^ 2` (`iv`). -/
theorem hasGradientAt_half_mul_norm_sq_gradient {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 2 f x)
    (lam : ℝ) :
    HasGradientAt (fun z : H ↦ (lam / 2) * ‖gradient f z‖ ^ 2)
      (lam • fderiv ℝ (gradient f) x (gradient f x)) x := by
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hH_diff : DifferentiableAt ℝ (gradient f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd :=
    (((hasStrictFDerivAt_norm_sq (gradient f x)).hasFDerivAt.comp x
      hH_diff.hasFDerivAt).const_mul (lam / 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsymm : ∀ a b : H,
      ⟪fderiv ℝ (gradient f) x a, b⟫ = ⟪a, fderiv ℝ (gradient f) x b⟫ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hf_ev hH_diff.hasFDerivAt
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [← hsymm (gradient f x) v]
  ring

/-- When `f` is `C^{2,1}`, `h_c z := (lam / 2) * ‖∇f z‖ ^ 2` has locally Lipschitz gradient
(`C^{1,1}`). -/
theorem locallyLipschitz_gradient_half_mul_norm_sq_gradient {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_lip : LocallyLipschitz (fderiv ℝ (gradient f))) (lam : ℝ) :
    LocallyLipschitz (gradient (fun z : H ↦ (lam / 2) * ‖gradient f z‖ ^ 2)) := by
  have hH_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) le_rfl
  have hgrad_eq : gradient (fun z : H ↦ (lam / 2) * ‖gradient f z‖ ^ 2) =
      fun x ↦ lam • fderiv ℝ (gradient f) x (gradient f x) := by
    ext x; exact (hasGradientAt_half_mul_norm_sq_gradient hf.contDiffAt lam).gradient
  rw [hgrad_eq]
  intro x
  exact (locallyLipschitzAt_bilin (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (hf_lip x)
    hH_c1.contDiffAt.locallyLipschitzAt).smul lam

/-- When `f` is `C^{2,1}`, `h_c z := (lam / 2) * ‖∇f z‖ ^ 2` is prox-regular at every `x : H`
(`iv`). -/
theorem isProxRegularAt_half_mul_norm_sq_gradient {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_lip : LocallyLipschitz (fderiv ℝ (gradient f))) (lam : ℝ) (x : H) :
    IsProxRegularAt (fun z : H ↦ (((lam / 2) * ‖gradient f z‖ ^ 2 : ℝ) : EReal)) x :=
  isProxRegularAt_of_localLipschitzGrad
    (Eventually.of_forall fun z ↦
      (hasGradientAt_iff_hasFDerivAt.1
        (hasGradientAt_half_mul_norm_sq_gradient hf.contDiffAt lam
          (x := z)).differentiableAt.hasGradientAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp))
    ((locallyLipschitz_gradient_half_mul_norm_sq_gradient hf hf_lip lam).locallyLipschitzAt x)

/-- Exact Fréchet differentiability and gradient of `(forwardBackwardEnvelope f ψ lam ·).toReal`
when `f` is `C²` at `x`, `ψ` is proper convex l.s.c., and `0 < lam`:
`∇φ_λ(x) = λ⁻¹ (I - λ ∇²f(x))(x - prox_{λ ψ}(x - λ ∇f(x)))`. -/
theorem hasGradientAt_toReal_forwardBackwardEnvelope_of_convex {f : H → ℝ} {ψ : H → EReal}
    {x : H} (hf : ContDiffAt ℝ 2 f x) (hψ : IsProperPotential ψ)
    (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous ψ)
    {lam : ℝ} (hlam : 0 < lam) :
    HasGradientAt (fun z : H ↦ (forwardBackwardEnvelope f ψ lam z).toReal)
      (lam⁻¹ • ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
        (x - proximalOp ψ lam.toNNReal (x - lam • gradient f x)))) x := by
  have hfun : (fun z : H ↦ (forwardBackwardEnvelope f ψ lam z).toReal) =
      fun z ↦ (f z + (highOrderMoreauEnv ψ 2 lam (z - lam • gradient f z)).toReal) -
        (lam / 2) * ‖gradient f z‖ ^ 2 := by
    ext z; exact toReal_forwardBackwardEnvelope_eq_sub_half_norm_sq_grad f hψ hconv hlsc hlam z
  rw [hfun]
  have hdiff := hasGradientAt_sub
    (hasGradientAt_add_toReal_highOrderMoreauEnv_comp hf hψ hconv hlsc hlam)
    (hasGradientAt_half_mul_norm_sq_gradient hf lam)
  have hvec :
      (gradient f x + (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
          (lam⁻¹ • ((x - lam • gradient f x) -
            proximalOp ψ lam.toNNReal (x - lam • gradient f x)))) -
        lam • fderiv ℝ (gradient f) x (gradient f x) =
      lam⁻¹ • ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
        (x - proximalOp ψ lam.toNNReal (x - lam • gradient f x))) := by
    set p := proximalOp ψ lam.toNNReal (x - lam • gradient f x)
    set H₂ := fderiv ℝ (gradient f) x
    have harg : (x - lam • gradient f x) - p = (x - p) - lam • gradient f x := by abel
    rw [harg]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul, smul_sub,
      smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    abel
  exact hvec ▸ hdiff

/-- **Stationary-set equality in the convex case** (`iv`): when `f` is `C²`, `ψ` is proper convex
l.s.c., `0 < lam`, and `I - lam • ∇²f(x)` is invertible at every critical point of `φ_λ`,
`{x | ∇φ_λ(x) = 0} = {x | 0 ∈ ∂(f + ψ)(x)}`. -/
theorem setOf_gradient_toReal_forwardBackwardEnvelope_eq_zero {f : H → ℝ} {ψ : H → EReal}
    (hf : ContDiff ℝ 2 f) (hψ : IsProperPotential ψ)
    (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous ψ)
    {lam : ℝ} (hlam : 0 < lam)
    (hbij : ∀ x : H, gradient (fun z : H ↦ (forwardBackwardEnvelope f ψ lam z).toReal) x = 0 →
      Function.Bijective (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)) :
    {x : H | gradient (fun z : H ↦ (forwardBackwardEnvelope f ψ lam z).toReal) x = 0} =
      {x : H | (0 : H) ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal) + ψ z) x} := by
  have hτ : 0 < lam.toNNReal := Real.toNNReal_pos.2 hlam
  ext x
  simp only [mem_ofPred_eq]
  have hgrad :=
    (hasGradientAt_toReal_forwardBackwardEnvelope_of_convex (hf.contDiffAt (x := x)) hψ hconv hlsc
      hlam).gradient
  have hsub_iff : (0 : H) ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal) + ψ z) x ↔
      x = proximalOp ψ lam.toNNReal (x - lam • gradient f x) := by
    have hfun : (fun z ↦ (f z : EReal) + ψ z) = fun z ↦ ψ z + (f z : EReal) := by
      ext z; exact add_comm _ _
    rw [mem_innerLimitingSubdiff_iff, hfun,
      mem_limitingSubdiff_add_coe_iff_of_contDiffAt (hf.contDiffAt.of_le one_le_two)]
    have hfd : fderiv ℝ f x = InnerProductSpace.toDual ℝ H (gradient f x) :=
      (hasGradientAt_iff_hasFDerivAt.1 (hf.differentiable (by norm_num) x).hasGradientAt).fderiv
    rw [map_zero, zero_sub, hfd, ← map_neg,
      toDual_mem_limitingSubdiff_iff_mem_subdifferential (φ := ψ) hconv,
      eq_proximalOp_iff_mem_subdifferential hψ hconv hlsc hτ]
    have harg : (lam.toNNReal : ℝ)⁻¹ • ((x - lam • gradient f x) - x) = -gradient f x := by
      rw [Real.coe_toNNReal lam hlam.le, sub_sub_cancel_left, smul_neg, smul_smul,
        inv_mul_cancel₀ hlam.ne', one_smul]
    rw [harg]
  constructor
  · intro h0
    have hbij_x := hbij x h0
    rw [hgrad] at h0
    have hL0 : (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
        (x - proximalOp ψ lam.toNNReal (x - lam • gradient f x)) = 0 :=
      smul_right_injective H (inv_ne_zero hlam.ne') (by simpa [smul_zero] using h0)
    exact hsub_iff.2 (sub_eq_zero.1 (hbij_x.1 (by simpa using hL0)))
  · intro h0
    have hx_eq := hsub_iff.1 h0
    rw [hgrad, ← hx_eq, sub_self, map_zero, smul_zero]

/-- **Minimizer-set equality for convex `f + ψ`**: under the hypotheses of
`setOf_gradient_toReal_forwardBackwardEnvelope_eq_zero` and `ConvexOn ℝ Set.univ f`, critical
points of `φ_λ` coincide with global minimizers of `f + ψ` and with zeros of `∂(f + ψ)`. -/
theorem setOf_gradient_toReal_forwardBackwardEnvelope_eq_setOf_isMinOn_of_convex
    {f : H → ℝ} {ψ : H → EReal} (hf : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hψ : IsProperPotential ψ) (hconv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) {lam : ℝ} (hlam : 0 < lam)
    (hbij : ∀ x : H, gradient (fun z : H ↦ (forwardBackwardEnvelope f ψ lam z).toReal) x = 0 →
      Function.Bijective (ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)) :
    {x : H | gradient (fun z : H ↦ (forwardBackwardEnvelope f ψ lam z).toReal) x = 0} =
      {x : H | IsMinOn (fun z ↦ (f z : EReal) + ψ z) Set.univ x} := by
  rw [setOf_gradient_toReal_forwardBackwardEnvelope_eq_zero hf hψ hconv hlsc hlam hbij]
  have hsum_conv : Convex ℝ {q : H × ℝ | (f q.1 : EReal) + ψ q.1 ≤ q.2} := by
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq] at hp hq ⊢
    rcases eq_or_ne (ψ p.1) ⊤ with hpt | hpt
    · rw [hpt, EReal.coe_add_top] at hp; exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 hp))
    rcases eq_or_ne (ψ q.1) ⊤ with hqt | hqt
    · rw [hqt, EReal.coe_add_top] at hq; exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 hq))
    have hψ_le :
        ψ (a • p.1 + b • q.1) ≤ ((a * (ψ p.1).toReal + b * (ψ q.1).toReal : ℝ) : EReal) := by
      simpa using hconv (x := (p.1, (ψ p.1).toReal)) (y := (q.1, (ψ q.1).toReal))
        (EReal.le_coe_toReal hpt) (EReal.le_coe_toReal hqt) ha hb hab
    have hf_le : f (a • p.1 + b • q.1) ≤ a * f p.1 + b * f q.1 := by
      simpa [smul_eq_mul] using hf_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    have hp' : f p.1 + (ψ p.1).toReal ≤ p.2 := by
      rw [← EReal.coe_toReal hpt (hψ.ne_bot p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
      exact hp
    have hq' : f q.1 + (ψ q.1).toReal ≤ q.2 := by
      rw [← EReal.coe_toReal hqt (hψ.ne_bot q.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
      exact hq
    refine (add_le_add (EReal.coe_le_coe_iff.2 hf_le) hψ_le).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    change a * f p.1 + b * f q.1 + (a * (ψ p.1).toReal + b * (ψ q.1).toReal) ≤ a * p.2 + b * q.2
    nlinarith
  have hsum_prop : IsProperPotential (fun z ↦ (f z : EReal) + ψ z) :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hψ.ne_bot z⟩,
      let ⟨z₀, hz₀⟩ := hψ.exists_ne_top; ⟨z₀, EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩⟩
  ext x
  simp only [mem_ofPred_eq, mem_innerLimitingSubdiff_iff]
  rw [show innerSL ℝ (0 : H) = InnerProductSpace.toDual ℝ H (0 : H) from by ext; simp,
    toDual_mem_limitingSubdiff_iff_mem_subdifferential hsum_conv,
    zero_mem_subdifferential_iff_isMinOn (innerₗ H) hsum_prop]

end ConvexCalculus

end ConvexDecomposition

/-! ### Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `ℝ`: for `f(x) = x ^ 2 / 2`, `C = Set.Ici 1`, and
`lam = 1 / 2`, the exact indicator subdifferential formula holds at `x = 0` (`= {-1}`) and at
`x = 1` (`= {0}`), and `1` is both a critical point of `φ_{1/2}` and a stationary point of
`f + δ_C`. -/
theorem exists_nontrivial_forwardBackwardEnvelope_charIndicator_real :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let C : Set ℝ := Set.Ici 1
    let lam : ℝ := 1 / 2
    innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) lam) 0 = {-1} ∧
      innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) lam) 1 = {0} ∧
      gradient (fun z ↦ (forwardBackwardEnvelope f (charIndicator C) lam z).toReal) 1 = 0 ∧
      (0 : ℝ) ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal) + charIndicator C z) 1 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let C : Set ℝ := Set.Ici (1 : ℝ)
  let lam : ℝ := 1 / 2
  have hf_c2 : ContDiff ℝ 2 f := ((contDiff_id (𝕜 := ℝ)).pow 2).div_const 2
  have hC_ne : C.Nonempty := ⟨1, Set.mem_Ici.2 le_rfl⟩
  have hC_cl : IsClosed C := isClosed_Ici
  have hlam : (0 : ℝ) < lam := by norm_num
  have hgrad : ∀ z : ℝ, gradient f z = z := fun z ↦ by
    have hd : HasDerivAt f z z := by
      simpa [f] using ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ ℝ z) z :=
      hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hH_id : ∀ x : ℝ, fderiv ℝ (gradient f) x = ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    rw [show gradient f = id from funext hgrad]
    exact fderiv_id
  have hbij : ∀ x : ℝ,
      Function.Bijective (ContinuousLinearMap.id ℝ ℝ - lam • fderiv ℝ (gradient f) x) := fun x ↦ by
    rw [hH_id x]
    have heq : ContinuousLinearMap.id ℝ ℝ - lam • ContinuousLinearMap.id ℝ ℝ =
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
      ext; simp [lam]; ring
    rw [heq]
    exact ⟨fun a b h ↦ by simp at h; linarith, fun b ↦ ⟨2 * b, by simp⟩⟩
  have hinf_eq : ∀ u ≤ (1 : ℝ), Metric.infDist u C = 1 - u := fun u hu ↦ by
    refine le_antisymm ?_ (Metric.le_infDist hC_ne |>.2 fun y hy ↦ ?_)
    · have hle := Metric.infDist_le_dist_of_mem (x := u) (s := C) (Set.mem_Ici.2 le_rfl)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu), neg_sub] at hle
      exact hle
    · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hu.trans (Set.mem_Ici.1 hy)))]
      linarith [Set.mem_Ici.1 hy]
  have hproj_eq : ∀ u ≤ (1 : ℝ), {y ∈ C | dist u y = Metric.infDist u C} = {1} := fun u hu ↦ by
    ext y
    rw [mem_ofPred_eq, mem_singleton_iff, hinf_eq u hu]
    refine ⟨fun ⟨hyC, hy_dist⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (hu.trans (Set.mem_Ici.1 hyC)))] at hy_dist
      linarith [Set.mem_Ici.1 hyC]
    · subst hy
      refine ⟨Set.mem_Ici.2 le_rfl, ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu)]
  have hsub0 : innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) lam) 0 = {-1} := by
    rw [innerLimitingSubdiff_forwardBackwardEnvelope_charIndicator hC_ne hC_cl hf_c2.contDiffAt hlam
      (hbij 0), hgrad 0, smul_zero, sub_zero, hproj_eq 0 (by norm_num), image_singleton,
      hH_id 0]
    ext w
    simp [lam]; norm_num
  have hsub1 : innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) lam) 1 = {0} := by
    rw [innerLimitingSubdiff_forwardBackwardEnvelope_charIndicator hC_ne hC_cl hf_c2.contDiffAt hlam
      (hbij 1), hgrad 1]
    have hpt : (1 : ℝ) - lam • (1 : ℝ) = 1 / 2 := by dsimp [lam]; norm_num
    rw [hpt, hproj_eq (1 / 2) (by norm_num), image_singleton]
    simp
  have hcrit :
      (0 : ℝ) ∈ innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) lam) 1 := by
    rw [hsub1]; exact mem_singleton 0
  have hstat := mem_highOrderProxOp_of_zero_mem_innerLimitingSubdiff_forwardBackwardEnvelope
    hf_c2.contDiffAt ⟨charIndicator_ne_bot C, 1, by simp [C]⟩
    (lowerSemicontinuous_charIndicator_iff.2 hC_cl) hlam
    (by rw [highOrderProxThreshold_charIndicator]; exact ENNReal.ofReal_lt_top) hcrit (hbij 1)
  have hlim_sum : (0 : ℝ) ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal) + charIndicator C z) 1 :=
    innerFrechetSubdiff_subset_innerLimitingSubdiff _ 1 hstat.2.2
  have hgrad_1 :
      gradient (fun z ↦ (forwardBackwardEnvelope f (charIndicator C) lam z).toReal) 1 = 0 := by
    have hconv_C : Convex ℝ {q : ℝ × ℝ | charIndicator C q.1 ≤ q.2} := by
      have heq : {q : ℝ × ℝ | charIndicator C q.1 ≤ q.2} = C ×ˢ Set.Ici (0 : ℝ) := by
        ext q
        simp only [mem_ofPred_eq, mem_prod, Set.mem_Ici]
        by_cases hq : q.1 ∈ C
        · simp [hq, charIndicator_of_mem]
        · simp [hq, charIndicator_of_notMem, EReal.coe_ne_top]
      rw [heq]
      exact (convex_Ici (1 : ℝ)).prod (convex_Ici (0 : ℝ))
    have hψ_prop : IsProperPotential (charIndicator C) :=
      ⟨charIndicator_ne_bot C, 1, by simp [C]⟩
    have hψ_lsc : LowerSemicontinuous (charIndicator C) :=
      lowerSemicontinuous_charIndicator_iff.2 hC_cl
    have hg := (hasGradientAt_toReal_forwardBackwardEnvelope_of_convex (hf_c2.contDiffAt (x := 1))
      hψ_prop hconv_C hψ_lsc hlam).gradient
    have hprox_1 : proximalOp (charIndicator C) lam.toNNReal (1 - lam • gradient f 1) = 1 := by
      have hmem : (1 : ℝ) ∈ highOrderProxOp (charIndicator C) 2 lam (1 - lam • gradient f 1) :=
        hstat.1
      rw [highOrderProxOp_two_eq_singleton_proximalOp hψ_prop hconv_C hψ_lsc hlam,
        mem_singleton_iff] at hmem
      exact hmem.symm
    rw [hg, hprox_1, sub_self, map_zero, smul_zero]
  exact ⟨hsub0, hsub1, hgrad_1, hlim_sum⟩

/-- **Erratum sharpness counterexample** on `EuclideanSpace ℝ (Fin 2)`:
for `f(x₀, x₁) = x₀ ^ 2 / 2`, `lam = 1`, `C = {(1, 0), (0, 1), (0, -1)}`, and `x = 0`, the
operator `I - ∇²f(0)` is singular, so `0` belongs to the right-hand side of `(Subbasic)` (via
`(1, 0) ∈ P_C(0)`), whereas
`0 ∉ innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) 1) 0` (equality in `(iii)`
fails). -/
theorem not_mem_innerLimitingSubdiff_forwardBackwardEnvelope_charIndicator_singular :
    let H := EuclideanSpace ℝ (Fin 2)
    let f : H → ℝ := fun z ↦ z 0 ^ 2 / 2
    let C : Set H := {!₂[1, 0], !₂[0, 1], !₂[0, -1]}
    (0 : H) ∈
        (fun p ↦ (1 : ℝ)⁻¹ • ((ContinuousLinearMap.id ℝ H -
          (1 : ℝ) • fderiv ℝ (gradient f) 0) (0 - p))) ''
          highOrderProxOp (charIndicator C) 2 1 (0 - (1 : ℝ) • gradient f 0) ∧
      (0 : H) ∉ innerLimitingSubdiff (forwardBackwardEnvelope f (charIndicator C) 1) 0 := by
  let H := EuclideanSpace ℝ (Fin 2)
  let f : H → ℝ := fun z ↦ z 0 ^ 2 / 2
  let C : Set H := {!₂[1, 0], !₂[0, 1], !₂[0, -1]}
  let e₀ : H := !₂[1, 0]
  let e₁ : H := !₂[0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
  have hinner_e₀ : ∀ z : H, ⟪e₀, z⟫ = z 0 := fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e₀, Fin.sum_univ_two]
  have hinner_e₁ : ∀ z : H, ⟪e₁, z⟫ = z 1 := fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e₁, Fin.sum_univ_two]
  have hgrad : ∀ z : H, gradient f z = z 0 • e₀ := fun z ↦ by
    have hcoord : HasFDerivAt (fun w : H ↦ w 0) (innerSL ℝ e₀) z := by
      have h0 : (fun w : H ↦ w 0) = ⇑(innerSL ℝ e₀) := funext fun w ↦ by
        simp [innerSL_apply_apply, hinner_e₀]
      rw [h0]; exact (innerSL ℝ e₀).hasFDerivAt
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H (z 0 • e₀)) z := by
      have hsq : HasFDerivAt (fun w : H ↦ 1 / 2 * w 0 ^ 2)
          (InnerProductSpace.toDual ℝ H (z 0 • e₀)) z :=
        ((hcoord.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
            real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
          ring)
      convert hsq using 1
      ext w; dsimp [f]; ring
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hfderiv_grad : fderiv ℝ (gradient f) 0 = (innerSL ℝ e₀).smulRight e₀ := by
    have hfd : HasFDerivAt (gradient f) ((innerSL ℝ e₀).smulRight e₀) 0 := by
      have heq : gradient f = ⇑((innerSL ℝ e₀).smulRight e₀) := funext fun z ↦ by
        rw [hgrad z]; simp [innerSL_apply_apply, hinner_e₀]
      rw [heq]; exact ((innerSL ℝ e₀).smulRight e₀).hasFDerivAt
    exact hfd.fderiv
  have hC_ne : C.Nonempty := ⟨!₂[1, 0], by simp [C]⟩
  have hψ : IsProperPotential (charIndicator C) :=
    ⟨charIndicator_ne_bot C, !₂[1, 0], by simp [C]⟩
  have hlam_lt : ENNReal.ofReal 1 < highOrderProxThreshold (charIndicator C) 2 := by
    rw [highOrderProxThreshold_charIndicator]; exact ENNReal.ofReal_lt_top
  have hgrad0 : gradient f 0 = 0 := by simp [hgrad]
  have hd_10 : dist (0 : H) !₂[1, 0] = 1 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hd_01 : dist (0 : H) !₂[0, 1] = 1 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hd_0m1 : dist (0 : H) !₂[0, -1] = 1 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hinf0 : Metric.infDist (0 : H) C = 1 := by
    refine le_antisymm (hd_10 ▸ Metric.infDist_le_dist_of_mem (by simp [C])) ?_
    refine (Metric.le_infDist hC_ne).2 fun y hy ↦ ?_
    rcases hy with rfl | rfl | rfl
    · exact hd_10.ge
    · exact hd_01.ge
    · exact hd_0m1.ge
  have hrhs : (0 : H) ∈
      (fun p ↦ (1 : ℝ)⁻¹ • ((ContinuousLinearMap.id ℝ H -
        (1 : ℝ) • fderiv ℝ (gradient f) 0) (0 - p))) ''
        highOrderProxOp (charIndicator C) 2 1 (0 - (1 : ℝ) • gradient f 0) := by
    refine ⟨!₂[1, 0], ?_, ?_⟩
    · rw [hgrad0, smul_zero, sub_zero, highOrderProxOp_charIndicator hC_ne zero_lt_one 0]
      exact ⟨by simp [C], hd_10.trans hinf0.symm⟩
    · dsimp only
      rw [hfderiv_grad, inv_one, one_smul, zero_sub, map_neg, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, hinner_e₀, one_smul]
      ext i; fin_cases i <;> simp [e₀]
  refine ⟨hrhs, fun hmem ↦ ?_⟩
  let φ : H → EReal := forwardBackwardEnvelope f (charIndicator C) 1
  have hφ_real : ∀ z : H, (φ z).toReal = Metric.infDist (z - gradient f z) C ^ 2 / 2 := fun z ↦ by
    have hbot := highOrderMoreauEnv_two_ne_bot hψ zero_lt_one hlam_lt (z - (1 : ℝ) • gradient f z)
    have htop := highOrderMoreauEnv_ne_top hψ 2 1 (z - (1 : ℝ) • gradient f z)
    dsimp [φ]
    rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f (charIndicator C) one_ne_zero z]
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
    rw [one_smul, toReal_highOrderMoreauEnv_charIndicator hC_ne zero_lt_one (z - gradient f z)]
    have hcancel : f z - 1 / 2 * ‖gradient f z‖ ^ 2 = 0 := by
      rw [hgrad z, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
      dsimp [f]; ring
    linarith
  have hφ_ball : ∀ z ∈ Metric.ball (0 : H) 1, (φ z).toReal = (1 - |z 1|) ^ 2 / 2 := fun z hz ↦ by
    rw [hφ_real z]
    have hz1_lt : |z 1| < 1 := by
      have h1 : |z 1| ≤ ‖z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 1
      have h2 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      linarith
    have hsub_c : ∀ (a b : H) (i : Fin 2), (a - b) i = a i - b i := fun _ _ _ ↦ rfl
    have hsmul_c : ∀ (c : ℝ) (a : H) (i : Fin 2), (c • a) i = c * a i := fun _ _ _ ↦ rfl
    have hd1 : dist (z - gradient f z) !₂[1, 0] ^ 2 = 1 + z 1 ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hgrad z, e₀, hsub_c, hsmul_c]
    have hd2 : dist (z - gradient f z) !₂[0, 1] ^ 2 = (z 1 - 1) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hgrad z, e₀, hsub_c, hsmul_c]
    have hd3 : dist (z - gradient f z) !₂[0, -1] ^ 2 = (z 1 + 1) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hgrad z, e₀, hsub_c, hsmul_c]
    have hinf_sq : Metric.infDist (z - gradient f z) C = 1 - |z 1| := by
      refine le_antisymm ?_ ((Metric.le_infDist hC_ne).2 fun y hy ↦ ?_)
      · rcases le_total 0 (z 1) with hz1 | hz1
        · rw [abs_of_nonneg hz1]
          have hle := Metric.infDist_le_dist_of_mem (x := z - gradient f z)
            (show !₂[0, 1] ∈ C by simp [C])
          have hdeq : dist (z - gradient f z) !₂[0, 1] = 1 - z 1 := by
            rw [← Real.sqrt_sq dist_nonneg, hd2, show (z 1 - 1) ^ 2 = (1 - z 1) ^ 2 by ring,
              Real.sqrt_sq (by linarith [abs_lt.1 hz1_lt])]
          exact hdeq ▸ hle
        · rw [abs_of_nonpos hz1]
          have hle := Metric.infDist_le_dist_of_mem (x := z - gradient f z)
            (show !₂[0, -1] ∈ C by simp [C])
          have hdeq : dist (z - gradient f z) !₂[0, -1] = 1 + z 1 := by
            rw [← Real.sqrt_sq dist_nonneg, hd3, show (z 1 + 1) ^ 2 = (1 + z 1) ^ 2 by ring,
              Real.sqrt_sq (by linarith [abs_lt.1 hz1_lt])]
          simpa [sub_neg_eq_add] using hdeq ▸ hle
      · rcases hy with rfl | rfl | rfl
        · have h1 : (1 - |z 1|) ^ 2 ≤ dist (z - gradient f z) !₂[1, 0] ^ 2 := by
            rw [hd1]; nlinarith [abs_nonneg (z 1), sq_abs (z 1)]
          exact (sq_le_sq₀ (by linarith) dist_nonneg).1 h1
        · have h1 : (1 - |z 1|) ^ 2 ≤ dist (z - gradient f z) !₂[0, 1] ^ 2 := by
            rw [hd2]; linarith [le_abs_self (z 1), sq_abs (z 1)]
          exact (sq_le_sq₀ (by linarith) dist_nonneg).1 h1
        · have h1 : (1 - |z 1|) ^ 2 ≤ dist (z - gradient f z) !₂[0, -1] ^ 2 := by
            rw [hd3]; linarith [neg_le_abs (z 1), sq_abs (z 1)]
          exact (sq_le_sq₀ (by linarith) dist_nonneg).1 h1
    rw [hinf_sq]
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hmem
  rcases hmem with ⟨_, _, u, d, hfre, hu_lim, _, hd_lim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_lim.eventually (Metric.ball_mem_nhds 0 one_pos))
  have hbd : ∀ n ≥ N, 1 - |(u n) 1| ≤ |(d n) 1| := fun n hn ↦ by
    have hun : u n ∈ Metric.ball (0 : H) 1 := hN n hn
    have hu_n1 : |(u n) 1| < 1 := by
      have h1 : |(u n) 1| ≤ ‖u n‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (u n) 1
      have h2 : ‖u n‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hun
      linarith
    have hfre_n := hfre n
    have hfun_ev : φ =ᶠ[𝓝 (u n)] fun z ↦ (((1 - |z 1|) ^ 2 / 2 : ℝ) : EReal) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hun] with z hz
      have hbot_z := forwardBackwardEnvelope_ne_bot f hψ zero_lt_one hlam_lt z
      have htop_z := forwardBackwardEnvelope_ne_top f hψ zero_lt_one z
      dsimp only [φ] at hφ_ball ⊢
      rw [← EReal.coe_toReal htop_z hbot_z, hφ_ball z hz]
    have hfre_eq : d n ∈ innerFrechetSubdiff (fun z ↦ (((1 - |z 1|) ^ 2 / 2 : ℝ) : EReal))
        (u n) := by
      rw [mem_innerFrechetSubdiff_iff] at hfre_n ⊢
      have hev_l : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 (u n),
          ((((1 - |(u n) 1|) ^ 2 / 2 + (innerSL ℝ (d n)) (y - u n) - ε * ‖y - u n‖ : ℝ) :
            EReal)) ≤ (((1 - |y 1|) ^ 2 / 2 : ℝ) : EReal) := fun ε hε ↦ by
        filter_upwards [hfre_n.2.2 ε hε, hfun_ev,
          Eventually.of_forall (fun _ ↦ hfun_ev.eq_of_nhds)] with y hy hy_eq hu_eq
        dsimp only [φ, f, C] at hy_eq hu_eq
        rw [hu_eq, EReal.toReal_coe] at hy
        rw [hy_eq] at hy
        exact hy
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ by
        simpa only [EReal.toReal_coe] using hev_l ε hε⟩
    have hcoord1 : HasFDerivAt (fun z : H ↦ z 1) (innerSL ℝ e₁) (u n) := by
      have h0 : (fun z : H ↦ z 1) = ⇑(innerSL ℝ e₁) := funext fun z ↦ by
        simp [innerSL_apply_apply, hinner_e₁]
      rw [h0]; exact (innerSL ℝ e₁).hasFDerivAt
    rcases lt_trichotomy ((u n) 1) 0 with hlt | heq | hgt
    · have hev_neg : (fun z : H ↦ (1 - |z 1|) ^ 2 / 2) =ᶠ[𝓝 (u n)]
          fun z ↦ (1 + z 1) ^ 2 / 2 := by
        filter_upwards
          [((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto (u n)).eventually
            (Iio_mem_nhds hlt)] with z hz
        rw [abs_of_neg hz]; ring
      have hfd : HasFDerivAt (fun z : H ↦ (1 - |z 1|) ^ 2 / 2)
          (innerSL ℝ ((1 + (u n) 1) • e₁)) (u n) := by
        have h1 : HasFDerivAt (fun z : H ↦ 1 / 2 * (1 + z 1) ^ 2)
            (innerSL ℝ ((1 + (u n) 1) • e₁)) (u n) :=
          (((hcoord1.const_add 1).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by
              simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
                nsmul_eq_mul, Nat.cast_ofNat]
              ring)
        have hfun1 : (fun x : H ↦ 1 / 2 * (1 + x 1) ^ 2) = fun z : H ↦ (1 + z 1) ^ 2 / 2 :=
          funext fun z ↦ by ring
        rw [hfun1] at h1
        exact h1.congr_of_eventuallyEq hev_neg
      have hdn := eq_of_mem_frechetSubdiff_coe_of_hasFDerivAt hfd hfre_eq
      have hdn1 : d n = (1 + (u n) 1) • e₁ := ext_inner_right ℝ fun v ↦ by
        simpa [innerSL_apply_apply, real_inner_smul_left] using congrArg (· v) hdn
      rw [hdn1, PiLp.smul_apply, smul_eq_mul, show e₁ 1 = 1 by simp [e₁], mul_one, abs_of_neg hlt,
        abs_of_nonneg (by linarith [abs_lt.1 hu_n1])]
      linarith
    · exfalso
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hfre_eq).2.2 (1 / 4)
        (by norm_num)
      let t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
      have htest : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          σ * (d n) 1 * t - (1 / 4) * t ≤ (1 - t) ^ 2 / 2 - 1 / 2 := fun σ hσ ↦ by
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hnorm : ‖(u n + (σ * t) • e₁) - u n‖ = t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs,
            abs_of_pos ht_pos, one_mul, he₁_norm, mul_one]
        have hineq := hball (u n + (σ * t) • e₁)
          (hnorm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ))
        have hcoord_y : (u n + (σ * t) • e₁) 1 = σ * t := by
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heq, zero_add]
          simp [e₁]
        have hinner_y : ⟪d n, (u n + (σ * t) • e₁) - u n⟫ = σ * (d n) 1 * t := by
          rw [add_sub_cancel_left, real_inner_smul_right, real_inner_comm, hinner_e₁ (d n)]
          ring
        rw [EReal.toReal_coe, heq, abs_zero, sub_zero, one_pow, hcoord_y, abs_mul, hσ_abs,
          abs_of_pos ht_pos, one_mul, hinner_y, hnorm, EReal.coe_le_coe_iff] at hineq
        exact (sub_le_iff_le_add'.2 (by linarith))
      have h1 := htest 1 (.inl rfl)
      have h2 := htest (-1) (.inr rfl)
      have hsum : -(1 / 2) * t ≤ (1 - t) ^ 2 - 1 := by linarith
      have ht_le : t ≤ 1 / 2 := min_le_right _ _
      nlinarith
    · have hev_pos : (fun z : H ↦ (1 - |z 1|) ^ 2 / 2) =ᶠ[𝓝 (u n)]
          fun z ↦ (1 - z 1) ^ 2 / 2 := by
        filter_upwards
          [((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto (u n)).eventually
            (Ioi_mem_nhds hgt)] with z hz
        rw [abs_of_pos hz]
      have hfd : HasFDerivAt (fun z : H ↦ (1 - |z 1|) ^ 2 / 2)
          (innerSL ℝ ((-(1 - (u n) 1)) • e₁)) (u n) := by
        have hsub : HasFDerivAt (fun z : H ↦ 1 - z 1) (-innerSL ℝ e₁) (u n) :=
          hcoord1.const_sub 1
        have h1 : HasFDerivAt (fun z : H ↦ 1 / 2 * (1 - z 1) ^ 2)
            (innerSL ℝ ((-(1 - (u n) 1)) • e₁)) (u n) :=
          (((hsub.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by
              simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_smul_left,
                smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
              ring))
        have hfun1 : (fun z : H ↦ 1 / 2 * (1 - z 1) ^ 2) = fun z : H ↦ (1 - z 1) ^ 2 / 2 :=
          funext fun z ↦ by ring
        rw [hfun1] at h1
        exact h1.congr_of_eventuallyEq hev_pos
      have hdn := eq_of_mem_frechetSubdiff_coe_of_hasFDerivAt hfd hfre_eq
      have hdn1 : d n = (-(1 - (u n) 1)) • e₁ := ext_inner_right ℝ fun v ↦ by
        simpa [innerSL_apply_apply, real_inner_smul_left] using congrArg (· v) hdn
      rw [hdn1, PiLp.smul_apply, smul_eq_mul, show e₁ 1 = 1 by simp [e₁], mul_one, abs_neg,
        abs_of_pos hgt, abs_of_nonneg (by linarith [abs_lt.1 hu_n1])]
  have hu1_lim : Tendsto (fun n ↦ 1 - |(u n) 1|) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ (u n) 1) atTop (𝓝 ((0 : H) 1)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto 0).comp hu_lim
    simpa using tendsto_const_nhds.sub h0.abs
  have hd1_lim : Tendsto (fun n ↦ |(d n) 1|) atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun n ↦ (d n) 1) atTop (𝓝 ((0 : H) 1)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto 0).comp hd_lim
    simpa using h0.abs
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto'
    (hu1_lim.comp (tendsto_add_atTop_nat N))
    (hd1_lim.comp (tendsto_add_atTop_nat N))
    fun n ↦ hbd (n + N) (Nat.le_add_left N n)
  linarith

end Witnesses

end VariationalAnalysis
