/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Variational Tikhonov Regularization, Path Monotonicity, and Minimal-Norm Selection

Hilbert-space variational Tikhonov regularization for proper, convex, lower-semicontinuous
extended-real potentials $f : H \to \overline{\mathbb{R}}$, filter-based weak lower semicontinuity
of the norm and the inner-product Radon–Riesz property, Attouch–Cominetti path inequalities, and
strong convergence of the regularized minimizer path
$p_\varepsilon = \mathrm{prox}_{\varepsilon^{-1} f}(0)$ as $\varepsilon \to 0^+$ to the unique
minimal-norm minimizer $x^* \in \arg\min_H f$:

1. **Filter weak norm `liminf` and Radon–Riesz in inner product spaces**:
   `VariationalAnalysis.norm_le_liminf_of_tendsto_toWeakSpace_filter` and
   `VariationalAnalysis.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`.
2. **Tikhonov regularization objective and unique minimizer**:
   `VariationalAnalysis.tikhonovFunc` ($f_\varepsilon(x) = f(x) + \frac{\varepsilon}{2}\|x\|^2$),
   `VariationalAnalysis.isStronglyConvexWith_tikhonovFunc`,
   `VariationalAnalysis.tikhonovMin` ($p_\varepsilon = \mathrm{prox}_{\varepsilon^{-1} f}(0)$),
   Euler–Lagrange subdifferential inclusion `- (ε • tikhonovMin f ε) ∈ ∂f (tikhonovMin f ε)`,
   global optimality, uniqueness, finiteness, and quadratic growth
   `VariationalAnalysis.tikhonovFunc_tikhonovMin_add_sq_le`.
3. **Minimal-norm minimizer and Tikhonov path properties (Attouch–Cominetti)**:
   unique minimal-norm selection `VariationalAnalysis.existsUnique_minNorm_isMinOn_ereal`, radial
   domination `VariationalAnalysis.norm_tikhonovMin_le_of_isMinOn`, monotone-path inner-product and
   squared-norm estimates (`VariationalAnalysis.mul_inner_tikhonovMin_sub_ge_right`,
   `VariationalAnalysis.mul_inner_tikhonovMin_sub_ge_left`,
   `VariationalAnalysis.norm_tikhonovMin_le_of_le`,
   `VariationalAnalysis.norm_sq_sub_ge_of_tikhonovMin`,
   `VariationalAnalysis.inner_tikhonovMin_bounds`, `VariationalAnalysis.norm_tikhonovMin_sub_le`),
   and strong convergence `VariationalAnalysis.tendsto_tikhonovMin`.
4. **Benchmark and sharpness witnesses**:
   exact evaluations for the half-line indicator of $[1, \infty)$ (non-singleton minimizer set with
   minimal-norm selector $1$) and $x \mapsto |x - 1|$ (explicit moving path
   $\min(1, \varepsilon^{-1})$ converging to $1$), alongside a nonconvex two-point indicator
   demonstrating failure of strong convexity, Tikhonov uniqueness, and minimal-norm uniqueness.

## Main declarations

- `VariationalAnalysis.norm_le_liminf_of_tendsto_toWeakSpace_filter`,
  `VariationalAnalysis.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`.
- `VariationalAnalysis.tikhonovFunc`, `VariationalAnalysis.isStronglyConvexWith_tikhonovFunc`,
  `VariationalAnalysis.tikhonovMin`, `VariationalAnalysis.neg_smul_tikhonovMin_mem_subdifferential`,
  `VariationalAnalysis.isMinOn_tikhonovFunc_tikhonovMin`,
  `VariationalAnalysis.eq_tikhonovMin_of_isMinOn`, `VariationalAnalysis.apply_tikhonovMin_ne_top`,
  `VariationalAnalysis.tikhonovFunc_tikhonovMin_add_sq_le`.
- `VariationalAnalysis.existsUnique_minNorm_isMinOn_ereal`,
  `VariationalAnalysis.norm_tikhonovMin_le_of_isMinOn`,
  `VariationalAnalysis.mul_inner_tikhonovMin_sub_ge_right`,
  `VariationalAnalysis.mul_inner_tikhonovMin_sub_ge_left`,
  `VariationalAnalysis.norm_tikhonovMin_le_of_le`, `VariationalAnalysis.inner_tikhonovMin_nonneg`,
  `VariationalAnalysis.norm_sq_sub_ge_of_tikhonovMin`,
  `VariationalAnalysis.inner_tikhonovMin_bounds`, `VariationalAnalysis.norm_tikhonovMin_sub_le`,
  `VariationalAnalysis.tendsto_tikhonovMin`.
- `VariationalAnalysis.tikhonovMin_indicator_Ici_one`,
  `VariationalAnalysis.tikhonovMin_abs_sub_one`,
  `VariationalAnalysis.two_tikhonovFunc_minimizers_twoPointIndicator`.

## References

* Szilárd Csaba László, *On the convergence of an inertial proximal algorithm with a Tikhonov
  regularization term*, arXiv:2302.02115 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Weak lower semicontinuity and Radon–Riesz in inner product spaces -/

section WeakLowerSemicontinuity

/-- Filter form of weak lower semicontinuity of the norm in a normed space over `𝕜` under
`IsCoboundedUnder (· ≥ ·)`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace_filter {𝕜 E α : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} [l.NeBot] {x : α → E} {xBar : E}
    (hx : Tendsto (fun k ↦ toWeakSpace 𝕜 E (x k)) l (𝓝 (toWeakSpace 𝕜 E xBar)))
    (hcobdd : IsCoboundedUnder (· ≥ ·) l (fun k ↦ ‖x k‖)) :
    ‖xBar‖ ≤ Filter.liminf (fun k ↦ ‖x k‖) l :=
  le_of_forall_lt_imp_le_of_dense fun a ha ↦
    le_liminf_of_le hcobdd <|
      (hx.eventually (TauCeti.lowerSemicontinuous_norm_comp_toWeakSpace_symm (toWeakSpace 𝕜 E xBar)
        a (by simpa only [LinearEquiv.symm_apply_apply] using ha))).mono fun _ h ↦ h.le

/-- **Radon–Riesz (Kadec–Klee) theorem in inner product spaces**: if $x_k \rightharpoonup \bar{x}$
weakly and $\|x_k\| \to \|\bar{x}\|$, then $x_k \to \bar{x}$ strongly in norm. -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm {H α : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {l : Filter α} {x : α → H} {xBar : H}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H xBar)))
    (hnorm : Tendsto (fun k ↦ ‖x k‖) l (𝓝 ‖xBar‖)) :
    Tendsto x l (𝓝 xBar) := by
  have hinner : Tendsto (fun k ↦ ⟪xBar, x k⟫_ℝ) l (𝓝 (‖xBar‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ xBar)
  have hsq : Tendsto (fun k ↦ ‖x k - xBar‖ ^ 2) l (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ ‖x k‖ ^ 2 - 2 * ⟪xBar, x k⟫_ℝ + ‖xBar‖ ^ 2) l
        (𝓝 (‖xBar‖ ^ 2 - 2 * ‖xBar‖ ^ 2 + ‖xBar‖ ^ 2)) :=
      ((hnorm.pow 2).sub (hinner.const_mul 2)).add tendsto_const_nhds
    have hid : ∀ k, ‖x k - xBar‖ ^ 2 = ‖x k‖ ^ 2 - 2 * ⟪xBar, x k⟫_ℝ + ‖xBar‖ ^ 2 := fun k ↦ by
      rw [norm_sub_sq_real (x k) xBar, real_inner_comm (x k) xBar]
    rw [show ‖xBar‖ ^ 2 - 2 * ‖xBar‖ ^ 2 + ‖xBar‖ ^ 2 = 0 by ring] at hlim
    exact hlim.congr fun k ↦ (hid k).symm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end WeakLowerSemicontinuity

/-! ### Tikhonov regularization objective and unique minimizer -/

section TikhonovObjectiveAndMin

/-- The Tikhonov-regularized potential $f_\varepsilon(x) := f(x) + \frac{\varepsilon}{2}\|x\|^2$. -/
noncomputable def tikhonovFunc {H : Type*} [Norm H] (f : H → EReal) (ε : ℝ) (x : H) : EReal :=
  f x + (((ε / 2) * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `VariationalAnalysis.tikhonovFunc`. -/
theorem tikhonovFunc_def {H : Type*} [Norm H] (f : H → EReal) (ε : ℝ) :
    tikhonovFunc f ε = fun x ↦ f x + (((ε / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.tikhonovFunc`. -/
@[simp, grind =] theorem tikhonovFunc_apply {H : Type*} [Norm H] (f : H → EReal) (ε : ℝ) (x : H) :
    tikhonovFunc f ε x = f x + (((ε / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

/-- Quadratic Tikhonov regularization preserves `f x ≠ ⊥`. -/
theorem tikhonovFunc_ne_bot_iff {H : Type*} [Norm H] {f : H → EReal} {ε : ℝ} {x : H} :
    tikhonovFunc f ε x ≠ ⊥ ↔ f x ≠ ⊥ := by
  rw [tikhonovFunc_apply, ne_eq, EReal.add_eq_bot_iff]
  simp only [EReal.coe_ne_bot, or_false]

/-- Quadratic Tikhonov regularization preserves `f x ≠ ⊤`. -/
theorem tikhonovFunc_ne_top_iff {H : Type*} [Norm H] {f : H → EReal} {ε : ℝ} {x : H} :
    tikhonovFunc f ε x ≠ ⊤ ↔ f x ≠ ⊤ := by
  rw [tikhonovFunc_apply]
  set q : ℝ := (ε / 2) * ‖x‖ ^ 2
  induction f x with
  | bot => simp [EReal.bot_add]
  | top => simp
  | coe s => rw [← EReal.coe_add]; simp

/-- Properness is preserved under quadratic Tikhonov regularization. -/
theorem isProperPotential_tikhonovFunc {H : Type*} [Norm H] {f : H → EReal}
    (hf : IsProperPotential f) (ε : ℝ) : IsProperPotential (tikhonovFunc f ε) :=
  ⟨fun z ↦ tikhonovFunc_ne_bot_iff.mpr (hf.ne_bot z),
    let ⟨z₀, hz₀⟩ := hf.exists_ne_top; ⟨z₀, tikhonovFunc_ne_top_iff.mpr hz₀⟩⟩

/-- Real evaluation formula for `tikhonovFunc` at points where `f x` is finite. -/
theorem toReal_tikhonovFunc {H : Type*} [Norm H] {f : H → EReal} {ε : ℝ} {x : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    (tikhonovFunc f ε x).toReal = (f x).toReal + (ε / 2) * ‖x‖ ^ 2 := by
  rw [tikhonovFunc_apply]
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
  exact EReal.toReal_coe _

/-- Lower semicontinuity is preserved under Tikhonov regularization in any normed group. -/
theorem lowerSemicontinuous_tikhonovFunc {H : Type*} [SeminormedAddCommGroup H] {f : H → EReal}
    (hlsc : LowerSemicontinuous f) (ε : ℝ) : LowerSemicontinuous (tikhonovFunc f ε) := by
  let g : H → ℝ := fun x ↦ (ε / 2) * ‖x‖ ^ 2
  have hg : Continuous g := continuous_const.mul (continuous_norm.pow 2)
  intro x a ha
  induction a with
  | top => exact absurd ha (not_lt_of_ge le_top)
  | bot =>
    have hfx : (⊥ : EReal) < f x := by
      by_contra! hle
      have hbot : f x = ⊥ := le_bot_iff.mp hle
      rw [tikhonovFunc_apply, hbot, EReal.bot_add] at ha
      exact not_lt_bot ha
    filter_upwards [hlsc x ⊥ hfx] with z hz
    rw [tikhonovFunc_apply]
    exact bot_lt_iff_ne_bot.mpr ((tikhonovFunc_ne_bot_iff (ε := ε)).mpr hz.ne')
  | coe r =>
    have hfx : ((r - g x : ℝ) : EReal) < f x := by
      rw [tikhonovFunc_apply] at ha
      change (r : EReal) < f x + (g x : EReal) at ha
      induction h : f x with
      | bot => simp [h] at ha
      | top => exact EReal.coe_lt_top _
      | coe s =>
        rw [h, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        exact EReal.coe_lt_coe_iff.mpr (sub_lt_iff_lt_add.mpr ha)
    have hex : ∃ δ > 0, ((r - g x + δ : ℝ) : EReal) < f x := by
      induction h : f x with
      | bot => simp [h] at hfx
      | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
      | coe s =>
        rw [h, EReal.coe_lt_coe_iff] at hfx
        exact ⟨(s - (r - g x)) / 2, half_pos (sub_pos.mpr hfx),
          EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    obtain ⟨δ, hδ, hf_lt⟩ := hex
    have h1 : ∀ᶠ z in 𝓝 x, ((r - g x + δ : ℝ) : EReal) < f z := hlsc x _ hf_lt
    have h2 : ∀ᶠ z in 𝓝 x, g x - δ < g z :=
      hg.continuousAt.tendsto.eventually (Ioi_mem_nhds (sub_lt_self (g x) hδ))
    filter_upwards [h1, h2] with z hz1 hz2
    rw [tikhonovFunc_apply]
    change (r : EReal) < f z + (g z : EReal)
    induction hfz : f z with
    | bot => simp [hfz] at hz1
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact EReal.coe_lt_top _
    | coe s =>
      rw [hfz, EReal.coe_lt_coe_iff] at hz1
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith

/-- The Tikhonov-regularized objective `tikhonovFunc f ε` is $\varepsilon$-strongly convex
whenever $f$ has convex real epigraph. -/
theorem isStronglyConvexWith_tikhonovFunc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (ε : ℝ)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    IsStronglyConvexWith ε (tikhonovFunc f ε) := by
  rw [isStronglyConvexWith_iff]
  have heq : {p : H × ℝ | tikhonovFunc f ε p.1 - (((ε / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      {p : H × ℝ | f p.1 ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, tikhonovFunc_apply]
    set q : ℝ := (ε / 2) * ‖x‖ ^ 2
    induction f x with
    | bot => simp
    | top => simp
    | coe s => simp [← EReal.coe_add, ← EReal.coe_sub]
  rwa [heq]

/-- For $\varepsilon \ge 0$, `tikhonovFunc f ε` has convex real epigraph whenever $f$ does. -/
theorem convex_epigraph_tikhonovFunc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {ε : ℝ} (hε : 0 ≤ ε) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {p : H × ℝ | tikhonovFunc f ε p.1 ≤ p.2} :=
  (isStronglyConvexWith_tikhonovFunc ε hconv).convex_epigraph hε

/-- The Tikhonov minimizer $p_\varepsilon := \mathrm{prox}_{\varepsilon^{-1} f}(0)$ for a
potential $f$ and regularization parameter $\varepsilon > 0$. -/
noncomputable def tikhonovMin {H : Type*} [PseudoEMetricSpace H] [Zero H]
    (f : H → EReal) (ε : ℝ) : H :=
  proximalOp f (Real.toNNReal ε⁻¹) 0

/-- Definitional unfolding of `VariationalAnalysis.tikhonovMin`. -/
theorem tikhonovMin_def {H : Type*} [PseudoEMetricSpace H] [Zero H] (f : H → EReal) (ε : ℝ) :
    tikhonovMin f ε = proximalOp f (Real.toNNReal ε⁻¹) 0 := rfl

/-- Finiteness below of $f$ at the Tikhonov minimizer: $f(p_\varepsilon) \neq -\infty$. -/
theorem apply_tikhonovMin_ne_bot {H : Type*} [PseudoEMetricSpace H] [Zero H] {f : H → EReal}
    (hf : IsProperPotential f) (ε : ℝ) : f (tikhonovMin f ε) ≠ ⊥ := hf.ne_bot _

/-- Finiteness below of the regularized value $f_\varepsilon(p_\varepsilon) \neq -\infty$. -/
theorem tikhonovFunc_tikhonovMin_ne_bot {H : Type*} [PseudoEMetricSpace H] [Norm H] [Zero H]
    {f : H → EReal} (hf : IsProperPotential f) (ε : ℝ) :
    tikhonovFunc f ε (tikhonovMin f ε) ≠ ⊥ :=
  tikhonovFunc_ne_bot_iff.mpr (apply_tikhonovMin_ne_bot hf ε)

private lemma tikhonov_penalty_eq_div {H : Type*} [Norm H] {ε : ℝ} (hε : 0 < ε) (z : H) :
    ‖z‖ ^ 2 / (2 * (Real.toNNReal ε⁻¹ : ℝ)) = (ε / 2) * ‖z‖ ^ 2 := by
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le)]
  field_simp [hε.ne']

/-- Resolvent-minimizer equivalence at `0`: $p \in J_{\varepsilon^{-1}} f(0)$ if and only if $p$
globally minimizes `tikhonovFunc f ε`. -/
theorem mem_moreauYosidaResolvent_zero_iff_isMinOn_tikhonovFunc {H : Type*}
    [NormedAddCommGroup H] {f : H → EReal} {ε : ℝ} (hε : 0 < ε) {p : H} :
    p ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal ε⁻¹) 0 ↔
      IsMinOn (tikhonovFunc f ε) Set.univ p := by
  have hτ : 0 < Real.toNNReal ε⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ 0 p,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ 0 z, dist_zero_left, dist_zero_left,
    tikhonov_penalty_eq_div hε p, tikhonov_penalty_eq_div hε z]
  rfl

section HilbertTikhonov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal} (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous f) {ε : ℝ} (hε : 0 < ε)
include hf hconv hlsc hε

/-- First-order Euler–Lagrange subdifferential inclusion for the Tikhonov minimizer:
$-\varepsilon p_\varepsilon \in \partial f(p_\varepsilon)$. -/
theorem neg_smul_tikhonovMin_mem_subdifferential :
    -(ε • tikhonovMin f ε) ∈ TauCeti.subdifferential (innerₗ H) f (tikhonovMin f ε) := by
  have hτ : 0 < Real.toNNReal ε⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  have hsub := smul_sub_proximalOp_mem_subdifferential hf hconv hlsc hτ (0 : H)
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), inv_inv, zero_sub, smul_neg,
    ← tikhonovMin_def] at hsub
  exact hsub

/-- Global optimality of `tikhonovMin f ε` for `tikhonovFunc f ε` ($\varepsilon > 0$). -/
theorem isMinOn_tikhonovFunc_tikhonovMin :
    IsMinOn (tikhonovFunc f ε) Set.univ (tikhonovMin f ε) := by
  have hτ : 0 < Real.toNNReal ε⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  rw [tikhonovMin_def]
  exact (mem_moreauYosidaResolvent_zero_iff_isMinOn_tikhonovFunc hε).mp
    (proximalOp_mem_moreauYosidaResolvent hf hconv hlsc hτ 0)

/-- Uniqueness of the global minimizer of `tikhonovFunc f ε` ($\varepsilon > 0$). -/
theorem eq_tikhonovMin_of_isMinOn {p : H} (hp : IsMinOn (tikhonovFunc f ε) Set.univ p) :
    p = tikhonovMin f ε := by
  have hτ : 0 < Real.toNNReal ε⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  rw [tikhonovMin_def]
  exact (eq_proximalOp_iff_mem_moreauYosidaResolvent hf hconv hlsc hτ).mpr
    ((mem_moreauYosidaResolvent_zero_iff_isMinOn_tikhonovFunc hε).mpr hp)

/-- Characterization of minimizers of `tikhonovFunc f ε`: $p$ minimizes $f_\varepsilon$ iff
$p = p_\varepsilon$. -/
theorem isMinOn_tikhonovFunc_iff_eq_tikhonovMin {p : H} :
    IsMinOn (tikhonovFunc f ε) Set.univ p ↔ p = tikhonovMin f ε :=
  ⟨eq_tikhonovMin_of_isMinOn hf hconv hlsc hε,
    fun h ↦ h ▸ isMinOn_tikhonovFunc_tikhonovMin hf hconv hlsc hε⟩

/-- Subdifferential characterization of `tikhonovMin f ε`: if $-\varepsilon p \in \partial f(p)$,
then $p = p_\varepsilon$. -/
theorem eq_tikhonovMin_of_mem_subdifferential {p : H}
    (hp : -(ε • p) ∈ TauCeti.subdifferential (innerₗ H) f p) : p = tikhonovMin f ε := by
  have hτ : 0 < Real.toNNReal ε⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  rw [tikhonovMin_def]
  refine (eq_proximalOp_iff_mem_subdifferential hf hconv hlsc hτ).mpr ?_
  rwa [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), inv_inv, zero_sub, smul_neg]

/-- Finiteness of $f$ at the Tikhonov minimizer: $f(p_\varepsilon) \neq +\infty$. -/
theorem apply_tikhonovMin_ne_top : f (tikhonovMin f ε) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (neg_smul_tikhonovMin_mem_subdifferential hf hconv hlsc hε)

/-- Finiteness above of the regularized value $f_\varepsilon(p_\varepsilon) \neq +\infty$. -/
theorem tikhonovFunc_tikhonovMin_ne_top : tikhonovFunc f ε (tikhonovMin f ε) ≠ ⊤ :=
  tikhonovFunc_ne_top_iff.mpr (apply_tikhonovMin_ne_top hf hconv hlsc hε)

/-- Quadratic growth of the Tikhonov objective around $p_\varepsilon$:
$\mathrm{re}(f_\varepsilon(p_\varepsilon)) + \frac{\varepsilon}{2}\|x - p_\varepsilon\|^2 \le
\mathrm{re}(f_\varepsilon(x))$ whenever $f(x) \neq +\infty$. -/
theorem tikhonovFunc_tikhonovMin_add_sq_le {x : H} (hx : f x ≠ ⊤) :
    (tikhonovFunc f ε (tikhonovMin f ε)).toReal + (ε / 2) * ‖x - tikhonovMin f ε‖ ^ 2 ≤
      (tikhonovFunc f ε x).toReal := by
  set p := tikhonovMin f ε
  have hp_top : f p ≠ ⊤ := apply_tikhonovMin_ne_top hf hconv hlsc hε
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (neg_smul_tikhonovMin_mem_subdifferential hf hconv hlsc hε) hx
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_smul_right] at hineq
  have hid : (ε / 2) * ‖x‖ ^ 2 =
      (ε / 2) * ‖p‖ ^ 2 + ε * ⟪x - p, p⟫_ℝ + (ε / 2) * ‖x - p‖ ^ 2 := by
    have hnorm : ‖x‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, p⟫_ℝ + ‖p‖ ^ 2 := by
      simpa only [sub_add_cancel] using norm_add_sq_real (x - p) p
    rw [hnorm]; ring
  rw [toReal_tikhonovFunc (hf.ne_bot p) hp_top, toReal_tikhonovFunc (hf.ne_bot x) hx, hid]
  linarith

end HilbertTikhonov

end TikhonovObjectiveAndMin

/-! ### Minimal-norm minimizer and Tikhonov path properties (Attouch–Cominetti) -/

section TikhonovPath

/-- **Existence and uniqueness of the minimal-norm minimizer**: if $f : H \to \overline{\mathbb{R}}$
is epigraph-convex and lower semicontinuous on a complete real Hilbert space $H$ with nonempty
minimizer set, then $\arg\min_H f$ contains a unique element of minimal norm. -/
theorem existsUnique_minNorm_isMinOn_ereal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) :
    ∃! xStar : H, IsMinOn f Set.univ xStar ∧ ∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖ := by
  have heq : ∀ x : H, x ∈ nearestPts {z : H | IsMinOn f Set.univ z} 0 ↔
      IsMinOn f Set.univ x ∧ ∀ y : H, IsMinOn f Set.univ y → ‖x‖ ≤ ‖y‖ := fun x ↦ by
    simp only [mem_nearestPts_iff, mem_ofPred_eq, dist_zero_left]
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ := existsUnique_mem_nearestPts_of_isClosed_convex hne
    (by
      simpa only [mem_univ, true_and] using
        TauCeti.isClosed_setOf_isMinOn isClosed_univ (hlsc.lowerSemicontinuousOn Set.univ))
    (by simpa only [mem_univ, true_and] using TauCeti.convex_setOf_isMinOn convex_univ hconv)
    (0 : H)
  exact ⟨xStar, (heq xStar).mp hxStar, fun y hy ↦ hxStar_uniq y ((heq y).mpr hy)⟩

section PathInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal} (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous f)
include hf hconv hlsc

/-- Radial Pythagoras domination along any global minimizer $y$ of $f$:
$\|p_\varepsilon\|^2 + \|y - p_\varepsilon\|^2 \le \|y\|^2$. -/
theorem norm_tikhonovMin_sq_add_norm_sub_sq_le_of_isMinOn {ε : ℝ} (hε : 0 < ε) {y : H}
    (hy : IsMinOn f Set.univ y) :
    ‖tikhonovMin f ε‖ ^ 2 + ‖y - tikhonovMin f ε‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set p := tikhonovMin f ε
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hy_top : f y ≠ ⊤ := ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hy z₀)
  have hp_top : f p ≠ ⊤ := apply_tikhonovMin_ne_top hf hconv hlsc hε
  have hquad := tikhonovFunc_tikhonovMin_add_sq_le hf hconv hlsc hε hy_top
  rw [toReal_tikhonovFunc (hf.ne_bot p) hp_top, toReal_tikhonovFunc (hf.ne_bot y) hy_top] at hquad
  have hfy_le : (f y).toReal ≤ (f p).toReal :=
    EReal.toReal_le_toReal (isMinOn_univ_iff.mp hy p) (hf.ne_bot y) hp_top
  have hmul : (ε / 2) * (‖p‖ ^ 2 + ‖y - p‖ ^ 2) ≤ (ε / 2) * ‖y‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_left hmul (half_pos hε)

/-- Radial domination of the Tikhonov path: $\|p_\varepsilon\| \le \|y\|$ for every
$\varepsilon > 0$ and every global minimizer $y$ of $f$. -/
theorem norm_tikhonovMin_le_of_isMinOn {ε : ℝ} (hε : 0 < ε) {y : H}
    (hy : IsMinOn f Set.univ y) :
    ‖tikhonovMin f ε‖ ≤ ‖y‖ := by
  have hsq : ‖tikhonovMin f ε‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    linarith [norm_tikhonovMin_sq_add_norm_sub_sq_le_of_isMinOn hf hconv hlsc hε hy,
      sq_nonneg ‖y - tikhonovMin f ε‖]
  nlinarith [norm_nonneg (tikhonovMin f ε), norm_nonneg y]

private lemma tikhonovMin_monotonicity_inner {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    0 ≤ ⟪tikhonovMin f ε₂ - tikhonovMin f ε₁,
      ε₁ • tikhonovMin f ε₁ - ε₂ • tikhonovMin f ε₂⟫_ℝ := by
  set p₁ := tikhonovMin f ε₁; set p₂ := tikhonovMin f ε₂
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (neg_smul_tikhonovMin_mem_subdifferential hf hconv hlsc hε₂)
    (neg_smul_tikhonovMin_mem_subdifferential hf hconv hlsc hε₁)
  simp only [innerₗ_apply_apply] at hmono
  have hid : ⟪p₁ - p₂, -(ε₁ • p₁) - -(ε₂ • p₂)⟫_ℝ = ⟪p₂ - p₁, ε₁ • p₁ - ε₂ • p₂⟫_ℝ := by
    rw [show p₁ - p₂ = -(p₂ - p₁) by abel, show -(ε₁ • p₁) - -(ε₂ • p₂) = -(ε₁ • p₁ - ε₂ • p₂)
      by abel, inner_neg_neg]
  rw [inner_sub_right] at hid
  linarith

/-- Attouch–Cominetti right inner-product estimate along the Tikhonov path ($0 < \varepsilon_2 \le
\varepsilon_1$): $\|p_{\varepsilon_2} - p_{\varepsilon_1}\|^2 \le
\frac{\varepsilon_1 - \varepsilon_2}{\varepsilon_2}\langle p_{\varepsilon_1},
p_{\varepsilon_2} - p_{\varepsilon_1}\rangle$. -/
theorem mul_inner_tikhonovMin_sub_ge_right {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε : ε₂ ≤ ε₁) :
    ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 ≤
      ((ε₁ - ε₂) / ε₂) * ⟪tikhonovMin f ε₁, tikhonovMin f ε₂ - tikhonovMin f ε₁⟫_ℝ := by
  set p₁ := tikhonovMin f ε₁; set p₂ := tikhonovMin f ε₂
  have hm := tikhonovMin_monotonicity_inner hf hconv hlsc (hε₂.trans_le hε) hε₂
  change 0 ≤ ⟪p₂ - p₁, ε₁ • p₁ - ε₂ • p₂⟫_ℝ at hm
  have hid : ε₁ • p₁ - ε₂ • p₂ = (ε₁ - ε₂) • p₁ - ε₂ • (p₂ - p₁) := by module
  rw [hid, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm p₁ (p₂ - p₁)] at hm
  have hmul : ε₂ * ‖p₂ - p₁‖ ^ 2 ≤ (ε₁ - ε₂) * ⟪p₁, p₂ - p₁⟫_ℝ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hε₂]; linarith

/-- Attouch–Cominetti left inner-product estimate along the Tikhonov path ($0 < \varepsilon_2 \le
\varepsilon_1$): $\|p_{\varepsilon_2} - p_{\varepsilon_1}\|^2 \le
\frac{\varepsilon_1 - \varepsilon_2}{\varepsilon_1}\langle p_{\varepsilon_2},
p_{\varepsilon_2} - p_{\varepsilon_1}\rangle$. -/
theorem mul_inner_tikhonovMin_sub_ge_left {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε : ε₂ ≤ ε₁) :
    ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 ≤
      ((ε₁ - ε₂) / ε₁) * ⟪tikhonovMin f ε₂, tikhonovMin f ε₂ - tikhonovMin f ε₁⟫_ℝ := by
  set p₁ := tikhonovMin f ε₁; set p₂ := tikhonovMin f ε₂
  have hε₁ : 0 < ε₁ := hε₂.trans_le hε
  have hm := tikhonovMin_monotonicity_inner hf hconv hlsc hε₁ hε₂
  change 0 ≤ ⟪p₂ - p₁, ε₁ • p₁ - ε₂ • p₂⟫_ℝ at hm
  have hid : ε₁ • p₁ - ε₂ • p₂ = (ε₁ - ε₂) • p₂ - ε₁ • (p₂ - p₁) := by module
  rw [hid, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm p₂ (p₂ - p₁)] at hm
  have hmul : ε₁ * ‖p₂ - p₁‖ ^ 2 ≤ (ε₁ - ε₂) * ⟪p₂, p₂ - p₁⟫_ℝ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hε₁]; linarith

/-- Monotonicity of norm along the Tikhonov path ($0 < \varepsilon_2 \le \varepsilon_1$):
$\|p_{\varepsilon_1}\| \le \|p_{\varepsilon_2}\|$. -/
theorem norm_tikhonovMin_le_of_le {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε : ε₂ ≤ ε₁) :
    ‖tikhonovMin f ε₁‖ ≤ ‖tikhonovMin f ε₂‖ := by
  rcases hε.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hpos : 0 < (ε₁ - ε₂) / ε₂ := div_pos (sub_pos.mpr hlt) hε₂
    have hinner := mul_inner_tikhonovMin_sub_ge_right hf hconv hlsc hε₂ hε
    have hnonneg : 0 ≤ ⟪tikhonovMin f ε₁, tikhonovMin f ε₂ - tikhonovMin f ε₁⟫_ℝ :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hinner) hpos
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hnonneg
    have hcs := (real_inner_le_norm (tikhonovMin f ε₁) (tikhonovMin f ε₂)).trans'
      (by linarith : ‖tikhonovMin f ε₁‖ ^ 2 ≤ ⟪tikhonovMin f ε₁, tikhonovMin f ε₂⟫_ℝ)
    nlinarith [norm_nonneg (tikhonovMin f ε₁), norm_nonneg (tikhonovMin f ε₂)]

/-- Acute-angle positivity along the Tikhonov path ($0 < \varepsilon_2 \le \varepsilon_1$):
$0 \le \langle p_{\varepsilon_2}, p_{\varepsilon_1} \rangle$. -/
theorem inner_tikhonovMin_nonneg {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε : ε₂ ≤ ε₁) :
    0 ≤ ⟪tikhonovMin f ε₂, tikhonovMin f ε₁⟫_ℝ := by
  rcases hε.eq_or_lt with rfl | hlt
  · rw [real_inner_self_eq_norm_sq]; positivity
  · have hpos : 0 < (ε₁ - ε₂) / ε₂ := div_pos (sub_pos.mpr hlt) hε₂
    have hinner := mul_inner_tikhonovMin_sub_ge_right hf hconv hlsc hε₂ hε
    have hnonneg : 0 ≤ ⟪tikhonovMin f ε₁, tikhonovMin f ε₂ - tikhonovMin f ε₁⟫_ℝ :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hinner) hpos
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hnonneg
    linarith [sq_nonneg ‖tikhonovMin f ε₁‖]

/-- Two-sided inner-product bounds along the Tikhonov path ($0 < \varepsilon_2 < \varepsilon_1$). -/
theorem inner_tikhonovMin_bounds {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε : ε₂ < ε₁) :
    ‖tikhonovMin f ε₁‖ ^ 2 + (ε₂ / (ε₁ - ε₂)) * ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 ≤
        ⟪tikhonovMin f ε₂, tikhonovMin f ε₁⟫_ℝ ∧
      ⟪tikhonovMin f ε₂, tikhonovMin f ε₁⟫_ℝ ≤
        ‖tikhonovMin f ε₂‖ ^ 2 - (ε₁ / (ε₁ - ε₂)) * ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 := by
  set p₁ := tikhonovMin f ε₁; set p₂ := tikhonovMin f ε₂
  have hε₁ : 0 < ε₁ := hε₂.trans hε
  have hdiff : 0 < ε₁ - ε₂ := sub_pos.mpr hε
  have hr := mul_inner_tikhonovMin_sub_ge_right hf hconv hlsc hε₂ hε.le
  have hl := mul_inner_tikhonovMin_sub_ge_left hf hconv hlsc hε₂ hε.le
  have hr' : (ε₂ / (ε₁ - ε₂)) * ‖p₂ - p₁‖ ^ 2 ≤ ⟪p₁, p₂ - p₁⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hr (div_pos hε₂ hdiff).le
    have hsimp : (ε₂ / (ε₁ - ε₂)) * (((ε₁ - ε₂) / ε₂) * ⟪p₁, p₂ - p₁⟫_ℝ) = ⟪p₁, p₂ - p₁⟫_ℝ := by
      field_simp [hε₂.ne', hdiff.ne']
    linarith
  have hl' : (ε₁ / (ε₁ - ε₂)) * ‖p₂ - p₁‖ ^ 2 ≤ ⟪p₂, p₂ - p₁⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hl (div_pos hε₁ hdiff).le
    have hsimp : (ε₁ / (ε₁ - ε₂)) * (((ε₁ - ε₂) / ε₁) * ⟪p₂, p₂ - p₁⟫_ℝ) = ⟪p₂, p₂ - p₁⟫_ℝ := by
      field_simp [hε₁.ne', hdiff.ne']
    linarith
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hr'
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hl'
  exact ⟨by linarith, by linarith⟩

/-- Strong norm-difference lower bound on the squared-norm gap
($0 < \varepsilon_2 < \varepsilon_1$):
$\frac{\varepsilon_1 + \varepsilon_2}{\varepsilon_1 - \varepsilon_2}
\|p_{\varepsilon_2} - p_{\varepsilon_1}\|^2 \le \|p_{\varepsilon_2}\|^2 - \|p_{\varepsilon_1}\|^2$.
-/
theorem norm_sq_sub_ge_of_tikhonovMin {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε : ε₂ < ε₁) :
    ((ε₁ + ε₂) / (ε₁ - ε₂)) * ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 ≤
      ‖tikhonovMin f ε₂‖ ^ 2 - ‖tikhonovMin f ε₁‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := inner_tikhonovMin_bounds hf hconv hlsc hε₂ hε
  have hdiff : ε₁ - ε₂ ≠ 0 := (sub_pos.mpr hε).ne'
  have hcoef : ((ε₁ + ε₂) / (ε₁ - ε₂)) * ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 =
      (ε₂ / (ε₁ - ε₂)) * ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 +
        (ε₁ / (ε₁ - ε₂)) * ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ^ 2 := by
    field_simp [hdiff]; ring
  linarith

/-- Quantitative Lipschitz-type path continuity bound ($0 < \varepsilon_2 \le \varepsilon_1$):
$\|p_{\varepsilon_2} - p_{\varepsilon_1}\| \le \min\bigl(\frac{\varepsilon_1 - \varepsilon_2}
{\varepsilon_2}\|p_{\varepsilon_1}\|,\, \frac{\varepsilon_1 - \varepsilon_2}{\varepsilon_1}
\|p_{\varepsilon_2}\|\bigr)$. -/
theorem norm_tikhonovMin_sub_le {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε : ε₂ ≤ ε₁) :
    ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ≤
      min (((ε₁ - ε₂) / ε₂) * ‖tikhonovMin f ε₁‖)
        (((ε₁ - ε₂) / ε₁) * ‖tikhonovMin f ε₂‖) := by
  set p₁ := tikhonovMin f ε₁; set p₂ := tikhonovMin f ε₂
  have hε₁ : 0 < ε₁ := hε₂.trans_le hε
  have hr : ‖p₂ - p₁‖ ≤ ((ε₁ - ε₂) / ε₂) * ‖p₁‖ := by
    have h1 := (mul_inner_tikhonovMin_sub_ge_right hf hconv hlsc hε₂ hε).trans
      (mul_le_mul_of_nonneg_left (real_inner_le_norm p₁ (p₂ - p₁))
        (div_nonneg (sub_nonneg.mpr hε) hε₂.le))
    rcases eq_or_ne (p₂ - p₁) 0 with h0 | hne
    · rw [h0, norm_zero]; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hε) hε₂.le) (norm_nonneg _)
    · exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using h1) (norm_pos_iff.mpr hne)
  have hl : ‖p₂ - p₁‖ ≤ ((ε₁ - ε₂) / ε₁) * ‖p₂‖ := by
    have h1 := (mul_inner_tikhonovMin_sub_ge_left hf hconv hlsc hε₂ hε).trans
      (mul_le_mul_of_nonneg_left (real_inner_le_norm p₂ (p₂ - p₁))
        (div_nonneg (sub_nonneg.mpr hε) hε₁.le))
    rcases eq_or_ne (p₂ - p₁) 0 with h0 | hne
    · rw [h0, norm_zero]; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hε) hε₁.le) (norm_nonneg _)
    · exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using h1) (norm_pos_iff.mpr hne)
  exact le_min hr hl

/-- **Strong convergence of Tikhonov regularization**: if $x^*$ is the minimal-norm global
minimizer of $f \in \Gamma_0(H)$, then $p_\varepsilon = \mathrm{prox}_{\varepsilon^{-1} f}(0)$
converges strongly in norm to $x^*$ as $\varepsilon \to 0^+$. -/
theorem tendsto_tikhonovMin {xStar : H} (hxStar_min : IsMinOn f Set.univ xStar)
    (hxStar_norm : ∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖) :
    Tendsto (tikhonovMin f) (𝓝[>] (0 : ℝ)) (𝓝 xStar) := by
  refine tendsto_iff_seq_tendsto.mpr fun ε hε_tend ↦ ?_
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  have hpos_ev : ∀ᶠ j in atTop, 0 < ε (ν j) :=
    hν.eventually (hε_tend.eventually (eventually_mem_nhdsWithin))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hpos_ev
  let σ : ℕ → ℕ := fun j ↦ j + K
  have hσ_mono : StrictMono σ := fun a b hab ↦ Nat.add_lt_add_right hab K
  let ε' : ℕ → ℝ := fun j ↦ ε (ν (σ j))
  have hε'_pos (j : ℕ) : 0 < ε' j := hK (σ j) (Nat.le_add_left K j)
  have hε'_lim : Tendsto ε' atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp hε_tend).1.comp (hν.comp hσ_mono.tendsto_atTop)
  let p : ℕ → H := fun j ↦ tikhonovMin f (ε' j)
  have hp_norm (j : ℕ) : ‖p j‖ ≤ ‖xStar‖ :=
    norm_tikhonovMin_le_of_isMinOn hf hconv hlsc (hε'_pos j) hxStar_min
  have hcompact : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) ‖xStar‖) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (F := H)) 0 ‖xStar‖
  obtain ⟨-, ⟨xBar, -, rfl⟩, τ, hτ_mono, hweak⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcompact
      (x := fun j ↦ toWeakSpace ℝ H (p j))
      (fun j ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hp_norm j)))
  have hxBar_norm_le : ‖xBar‖ ≤ ‖xStar‖ :=
    convexOn_univ_norm.quasiconvexOn.le_of_tendsto_weak_of_frequently_le
      ((continuous_norm.lowerSemicontinuous.lowerSemicontinuousAt xBar).lowerSemicontinuousWithinAt
        Set.univ)
      (Eventually.of_forall fun _ ↦ mem_univ _) hweak
      (Eventually.of_forall fun m ↦ hp_norm (τ m)).frequently
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hxStar_top : f xStar ≠ ⊤ := ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hxStar_min z₀)
  have hfxStar_eq : f xStar = ((f xStar).toReal : EReal) :=
    (EReal.coe_toReal hxStar_top (hf.ne_bot xStar)).symm
  have hf_lim : Tendsto (fun m ↦ f (p (τ m))) atTop (𝓝 (f xStar)) := by
    have hupper : Tendsto (fun m ↦ (((f xStar).toReal + (ε' (τ m) / 2) * ‖xStar‖ ^ 2 : ℝ) : EReal))
        atTop (𝓝 (f xStar)) := by
      have hreal : Tendsto (fun m ↦ (f xStar).toReal + (ε' (τ m) / 2) * ‖xStar‖ ^ 2) atTop
          (𝓝 ((f xStar).toReal + (0 / 2) * ‖xStar‖ ^ 2)) :=
        tendsto_const_nhds.add
          (((hε'_lim.comp hτ_mono.tendsto_atTop).div_const 2).mul_const _)
      rw [zero_div, zero_mul, add_zero] at hreal
      simpa only [Function.comp_def, ← hfxStar_eq] using
        (continuous_coe_real_ereal.tendsto _).comp hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m ↦ isMinOn_univ_iff.mp hxStar_min (p (τ m))) (fun m ↦ ?_)
    have hmin := isMinOn_univ_iff.mp
      (isMinOn_tikhonovFunc_tikhonovMin hf hconv hlsc (hε'_pos (τ m))) xStar
    simp only [tikhonovFunc_apply] at hmin
    have hnonneg : (0 : EReal) ≤ (((ε' (τ m) / 2) * ‖p (τ m)‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg (half_pos (hε'_pos (τ m))).le (sq_nonneg _))
    have hle := (le_add_of_nonneg_right hnonneg).trans hmin
    rwa [hfxStar_eq, ← EReal.coe_add] at hle
  have hxBar_min : IsMinOn f Set.univ xBar := by
    have hq : QuasiconvexOn ℝ Set.univ f := fun c ↦ by
      simpa only [mem_univ, true_and] using TauCeti.convex_sublevel_of_convex_epigraph hconv c
    have hfxBar_le : f xBar ≤ f xStar :=
      (hq.le_liminf_of_tendsto_weak
        ((hlsc.lowerSemicontinuousAt xBar).lowerSemicontinuousWithinAt Set.univ)
        (Eventually.of_forall fun _ ↦ mem_univ _) hweak).trans_eq hf_lim.liminf_eq
    exact isMinOn_univ_iff.mpr fun y ↦ hfxBar_le.trans (isMinOn_univ_iff.mp hxStar_min y)
  have hxBar_eq : xBar = xStar := by
    have hS : Convex ℝ {z : H | IsMinOn f Set.univ z} := by
      simpa only [mem_univ, true_and] using TauCeti.convex_setOf_isMinOn convex_univ hconv
    have hxBar_np : xBar ∈ nearestPts {z : H | IsMinOn f Set.univ z} 0 :=
      ⟨hxBar_min, fun y hy ↦ by
        simpa only [dist_zero_left] using hxBar_norm_le.trans (hxStar_norm y hy)⟩
    have hxStar_np : xStar ∈ nearestPts {z : H | IsMinOn f Set.univ z} 0 :=
      ⟨hxStar_min, fun y hy ↦ by simpa only [dist_zero_left] using hxStar_norm y hy⟩
    exact subsingleton_nearestPts_of_convex hS 0 hxBar_np hxStar_np
  subst hxBar_eq
  have hnorm_lim : Tendsto (fun m ↦ ‖p (τ m)‖) atTop (𝓝 ‖xBar‖) := by
    have hliminf := TauCeti.norm_le_liminf_of_tendsto_toWeakSpace hweak
    have hlimsup : Filter.limsup (fun m ↦ ‖p (τ m)‖) atTop ≤ ‖xBar‖ :=
      limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := 0)
        (Frequently.of_forall fun m ↦ norm_nonneg _))
        (Eventually.of_forall fun m ↦ hp_norm (τ m))
    exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
      (isBoundedUnder_of ⟨‖xBar‖, fun m ↦ hp_norm (τ m)⟩)
      (isBoundedUnder_of ⟨0, fun m ↦ norm_nonneg _⟩)
  exact ⟨fun m ↦ σ (τ m), tendsto_of_tendsto_toWeakSpace_of_tendsto_norm hweak hnorm_lim⟩

/-- Combined existence, uniqueness, and convergence of Tikhonov regularization to the minimal-norm
minimizer whenever $\arg\min_H f \neq \emptyset$. -/
theorem existsUnique_minNorm_isMinOn_and_tendsto_tikhonovMin
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) :
    ∃! xStar : H, IsMinOn f Set.univ xStar ∧
      (∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖) ∧
      Tendsto (tikhonovMin f) (𝓝[>] (0 : ℝ)) (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hxStar_min, hxStar_norm⟩, hxStar_uniq⟩ :=
    existsUnique_minNorm_isMinOn_ereal hconv hlsc hne
  exact ⟨xStar, ⟨hxStar_min, hxStar_norm,
    tendsto_tikhonovMin hf hconv hlsc hxStar_min hxStar_norm⟩,
    fun y ⟨hy_min, hy_norm, _⟩ ↦ hxStar_uniq y ⟨hy_min, hy_norm⟩⟩

end PathInequalities

end TikhonovPath

/-! ### Benchmark and sharpness witnesses -/

section Witnesses

/-- Extended-real indicator of the half-line $[1, \infty) \subseteq \mathbb{R}$. -/
noncomputable def indicatorIciOne (x : ℝ) : EReal :=
  by classical exact if 1 ≤ x then (0 : EReal) else ⊤

/-- Definitional unfolding of `VariationalAnalysis.indicatorIciOne`. -/
theorem indicatorIciOne_def :
    indicatorIciOne = fun x : ℝ ↦ by classical exact if 1 ≤ x then (0 : EReal) else ⊤ := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.indicatorIciOne`. -/
@[simp, grind =] theorem indicatorIciOne_apply (x : ℝ) :
    indicatorIciOne x = by classical exact if 1 ≤ x then (0 : EReal) else ⊤ := rfl

/-- Properness of the extended-real indicator of $[1, \infty) \subseteq \mathbb{R}$. -/
theorem isProperPotential_indicator_Ici_one : IsProperPotential indicatorIciOne := by
  refine ⟨fun z ↦ ?_, 1, ?_⟩
  · classical by_cases hz : 1 ≤ z <;> simp [indicatorIciOne_apply, hz]
  · classical simp [indicatorIciOne_apply]

/-- Epigraphical convexity of the indicator of $[1, \infty) \subseteq \mathbb{R}$. -/
theorem convex_epigraph_indicator_Ici_one :
    Convex ℝ {p : ℝ × ℝ | indicatorIciOne p.1 ≤ p.2} := by
  classical
  have h_eq : {p : ℝ × ℝ | indicatorIciOne p.1 ≤ p.2} =
      (Set.Ici (1 : ℝ)) ×ˢ (Set.Ici (0 : ℝ)) := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, indicatorIciOne_apply, mem_prod, mem_Ici]
    by_cases hx : 1 ≤ x <;> simp [hx]
  rw [h_eq]
  exact (convex_Ici (1 : ℝ)).prod (convex_Ici (0 : ℝ))

/-- Lower semicontinuity of the indicator of $[1, \infty) \subseteq \mathbb{R}$. -/
theorem lowerSemicontinuous_indicator_Ici_one : LowerSemicontinuous indicatorIciOne := by
  classical
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | top =>
    have huniv : indicatorIciOne ⁻¹' Iic ⊤ = Set.univ := by simp
    exact huniv ▸ isClosed_univ
  | bot =>
    have hempty : indicatorIciOne ⁻¹' Iic ⊥ = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact isProperPotential_indicator_Ici_one.ne_bot x
    exact hempty ▸ isClosed_empty
  | coe r =>
    by_cases hr : 0 ≤ r
    · have hpre : indicatorIciOne ⁻¹' Iic (r : EReal) = Set.Ici (1 : ℝ) := by
        ext x; simp only [mem_preimage, mem_Iic, indicatorIciOne_apply]
        by_cases hx : 1 ≤ x <;> simp [hx, hr]
      exact hpre ▸ isClosed_Ici
    · have hpre : indicatorIciOne ⁻¹' Iic (r : EReal) = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          indicatorIciOne_apply]
        by_cases hx : 1 ≤ x <;> simp [hx, hr]
      exact hpre ▸ isClosed_empty

/-- Characterization of global minimizers of `indicatorIciOne`:
$\arg\min_{\mathbb{R}} = [1, \infty)$. -/
theorem isMinOn_indicator_Ici_one_iff {x : ℝ} :
    IsMinOn indicatorIciOne Set.univ x ↔ 1 ≤ x := by
  classical
  rw [isMinOn_univ_iff]
  refine ⟨fun h ↦ ?_, fun hx z ↦ ?_⟩
  · by_contra hlt
    have h1 := h 1
    simp [indicatorIciOne_apply, hlt] at h1
  · by_cases hz : 1 ≤ z <;> simp [indicatorIciOne_apply, hx, hz]

/-- Exact Tikhonov minimizer for the indicator of $[1, \infty)$: $p_\varepsilon = 1$ for every
$\varepsilon > 0$, converging to the minimal-norm minimizer $1 \in [1, \infty)$. -/
theorem tikhonovMin_indicator_Ici_one {ε : ℝ} (hε : 0 < ε) :
    tikhonovMin indicatorIciOne ε = 1 := by
  classical
  refine (eq_tikhonovMin_of_isMinOn isProperPotential_indicator_Ici_one
    convex_epigraph_indicator_Ici_one lowerSemicontinuous_indicator_Ici_one hε ?_).symm
  rw [isMinOn_univ_iff]
  intro z
  rw [tikhonovFunc_apply, tikhonovFunc_apply]
  by_cases hz : 1 ≤ z
  · simp only [indicatorIciOne_apply, le_refl, ↓reduceIte, zero_add, hz, EReal.coe_le_coe_iff,
      Real.norm_eq_abs, sq_abs, one_pow, mul_one]
    nlinarith [sq_nonneg (z - 1)]
  · rw [indicatorIciOne_apply, indicatorIciOne_apply]
    split_ifs with h1
    · rw [EReal.top_add_coe]; exact le_top
    · exact absurd le_rfl h1

/-- Shifted absolute-value potential $x \mapsto |x - 1|$ on $\mathbb{R}$. -/
noncomputable def absSubOne (x : ℝ) : EReal := ((|x - 1| : ℝ) : EReal)

/-- Definitional unfolding of `VariationalAnalysis.absSubOne`. -/
theorem absSubOne_def : absSubOne = fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal) := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.absSubOne`. -/
@[simp, grind =] theorem absSubOne_apply (x : ℝ) : absSubOne x = ((|x - 1| : ℝ) : EReal) := rfl

/-- Properness of $x \mapsto |x - 1|$ on $\mathbb{R}$. -/
theorem isProperPotential_abs_sub_one : IsProperPotential absSubOne :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 1, EReal.coe_ne_top _⟩

/-- Epigraphical convexity of $x \mapsto |x - 1|$ on $\mathbb{R}$. -/
theorem convex_epigraph_abs_sub_one : Convex ℝ {p : ℝ × ℝ | absSubOne p.1 ≤ p.2} := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x - 1|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsplit : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      linear_combination hab
    rw [hsplit]
    calc |a * (x - 1) + b * (y - 1)| ≤ |a * (x - 1)| + |b * (y - 1)| := abs_add_le _ _
      _ = a * |x - 1| + b * |y - 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  convert hconv.convex_epigraph using 1
  ext ⟨x, r⟩
  simp only [mem_ofPred_eq, absSubOne_apply, EReal.coe_le_coe_iff, mem_univ, true_and]

/-- Lower semicontinuity of $x \mapsto |x - 1|$ on $\mathbb{R}$. -/
theorem lowerSemicontinuous_abs_sub_one : LowerSemicontinuous absSubOne :=
  (continuous_coe_real_ereal.comp
    (continuous_abs.comp (continuous_id.sub continuous_const))).lowerSemicontinuous

/-- Explicit Tikhonov path witness for $f(x) = |x - 1|$ on $\mathbb{R}$:
$p_\varepsilon = \min(1, \varepsilon^{-1})$ for every $\varepsilon > 0$, strictly decreasing in
$\varepsilon$ for $\varepsilon > 1$ and converging to the unique minimizer $x^* = 1$ as
$\varepsilon \to 0^+$. -/
theorem tikhonovMin_abs_sub_one {ε : ℝ} (hε : 0 < ε) :
    tikhonovMin absSubOne ε = min 1 ε⁻¹ := by
  refine (eq_tikhonovMin_of_isMinOn isProperPotential_abs_sub_one convex_epigraph_abs_sub_one
    lowerSemicontinuous_abs_sub_one hε ?_).symm
  rw [isMinOn_univ_iff]
  intro z
  rw [tikhonovFunc_apply, tikhonovFunc_apply, absSubOne_apply, absSubOne_apply, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  by_cases hε1 : ε ≤ 1
  · have hmin : min 1 ε⁻¹ = 1 := min_eq_left ((one_le_inv₀ hε).mpr hε1)
    rw [hmin, sub_self, abs_zero, zero_add, one_pow, mul_one]
    rcases le_or_gt z 1 with hz | hz
    · rw [abs_of_nonpos (sub_nonpos.mpr hz)]
      have hsq : 0 ≤ (ε / 2) * (z - 1) ^ 2 := by positivity
      have hgap : (1 - ε) * (1 - z) ≥ 0 := mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr hz)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hz.le)]
      have hsq : 0 ≤ (ε / 2) * (z - 1) ^ 2 := by positivity
      have hgap : (1 + ε) * (z - 1) ≥ 0 := mul_nonneg (by linarith) (sub_nonneg.mpr hz.le)
      linarith
  · have hlt : 1 < ε := not_le.mp hε1
    have hinv_lt : ε⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
    have hmin : min 1 ε⁻¹ = ε⁻¹ := min_eq_right hinv_lt.le
    rw [hmin, abs_of_nonpos (sub_nonpos.mpr hinv_lt.le)]
    have hsq : 0 ≤ (ε / 2) * (z - ε⁻¹) ^ 2 := by positivity
    have hlin : (z - ε⁻¹) + |z - 1| ≥ (1 - ε⁻¹) := by
      rcases le_or_gt z 1 with hz | hz
      · rw [abs_of_nonpos (sub_nonpos.mpr hz)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hz.le)]; linarith
    have hquad : 1 - ε⁻¹ + (ε / 2) * (ε⁻¹) ^ 2 ≤
        |z - 1| + (ε / 2) * (z ^ 2) := by
      have hid : (ε / 2) * z ^ 2 - (ε / 2) * (ε⁻¹) ^ 2 =
          (z - ε⁻¹) + (ε / 2) * (z - ε⁻¹) ^ 2 := by
        field_simp [hε.ne']; ring
      linarith
    linarith

/-- Nonconvex extended-real indicator of the two-point set $\{-1, 1\} \subseteq \mathbb{R}$. -/
noncomputable def twoPointIndicator (x : ℝ) : EReal :=
  by classical exact if x = -1 ∨ x = 1 then (0 : EReal) else ⊤

/-- Definitional unfolding of `VariationalAnalysis.twoPointIndicator`. -/
theorem twoPointIndicator_def :
    twoPointIndicator =
      fun x : ℝ ↦ by classical exact if x = -1 ∨ x = 1 then (0 : EReal) else ⊤ := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.twoPointIndicator`. -/
@[simp, grind =] theorem twoPointIndicator_apply (x : ℝ) :
    twoPointIndicator x = by classical exact if x = -1 ∨ x = 1 then (0 : EReal) else ⊤ := rfl

/-- Properness of the two-point indicator of $\{-1, 1\} \subseteq \mathbb{R}$. -/
theorem isProperPotential_twoPointIndicator : IsProperPotential twoPointIndicator := by
  refine ⟨fun z ↦ ?_, 1, ?_⟩
  · classical by_cases hz : z = -1 ∨ z = 1 <;> simp [twoPointIndicator_apply, hz]
  · classical simp [twoPointIndicator_apply]

/-- Lower semicontinuity of the two-point indicator of $\{-1, 1\} \subseteq \mathbb{R}$. -/
theorem lowerSemicontinuous_twoPointIndicator : LowerSemicontinuous twoPointIndicator := by
  classical
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  have hcl_pair : IsClosed ({(-1 : ℝ), 1} : Set ℝ) :=
    (isClosed_singleton (x := (-1 : ℝ))).union isClosed_singleton
  induction a with
  | top =>
    have huniv : twoPointIndicator ⁻¹' Iic ⊤ = Set.univ := by simp
    exact huniv ▸ isClosed_univ
  | bot =>
    have hempty : twoPointIndicator ⁻¹' Iic ⊥ = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact isProperPotential_twoPointIndicator.ne_bot x
    exact hempty ▸ isClosed_empty
  | coe r =>
    by_cases hr : 0 ≤ r
    · have hpre : twoPointIndicator ⁻¹' Iic (r : EReal) = ({(-1 : ℝ), 1} : Set ℝ) := by
        ext x; simp only [mem_preimage, mem_Iic, twoPointIndicator_apply, mem_insert_iff,
          mem_singleton_iff]
        by_cases hx : x = -1 ∨ x = 1 <;> simp [hx, hr]
      exact hpre ▸ hcl_pair
    · have hpre : twoPointIndicator ⁻¹' Iic (r : EReal) = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          twoPointIndicator_apply]
        by_cases hx : x = -1 ∨ x = 1 <;> simp [hx, hr]
      exact hpre ▸ isClosed_empty

/-- Nonconvex sharpness: the two-point indicator of $\{-1, 1\} \subseteq \mathbb{R}$ does not
have convex epigraph. -/
theorem not_convex_epigraph_twoPointIndicator :
    ¬ Convex ℝ {p : ℝ × ℝ | twoPointIndicator p.1 ≤ p.2} := by
  classical
  intro hconv
  have hm1 : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | twoPointIndicator p.1 ≤ p.2} := by
    simp [twoPointIndicator_apply]
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | twoPointIndicator p.1 ≤ p.2} := by
    simp [twoPointIndicator_apply]
  have hmid := hconv hm1 hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp [twoPointIndicator_apply] at hmid

/-- Without convexity of $f$, `tikhonovFunc f ε` fails to be $\varepsilon$-strongly convex for
every $\varepsilon \in \mathbb{R}$. -/
theorem not_isStronglyConvexWith_tikhonovFunc_twoPointIndicator (ε : ℝ) :
    ¬ IsStronglyConvexWith ε (tikhonovFunc twoPointIndicator ε) := by
  intro hsc
  rw [isStronglyConvexWith_iff] at hsc
  apply not_convex_epigraph_twoPointIndicator
  convert hsc using 1
  ext ⟨x, r⟩
  simp only [mem_ofPred_eq, tikhonovFunc_apply]
  classical
  by_cases hx : x = -1 ∨ x = 1
  · rw [twoPointIndicator_apply]; split_ifs
    rw [zero_add, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  · rw [twoPointIndicator_apply]; split_ifs
    rw [EReal.top_add_coe, EReal.top_sub_coe]

/-- Without convexity of $f$, the global minimizer set fails to be convex. -/
theorem not_convex_setOf_isMinOn_twoPointIndicator :
    ¬ Convex ℝ {x : ℝ | IsMinOn twoPointIndicator Set.univ x} := by
  classical
  intro hconv
  have hm1 : (-1 : ℝ) ∈ {x : ℝ | IsMinOn twoPointIndicator Set.univ x} := by
    rw [mem_ofPred_eq, isMinOn_univ_iff]
    intro z; by_cases hz : z = -1 ∨ z = 1 <;> simp [twoPointIndicator_apply, hz]
  have hp1 : (1 : ℝ) ∈ {x : ℝ | IsMinOn twoPointIndicator Set.univ x} := by
    rw [mem_ofPred_eq, isMinOn_univ_iff]
    intro z; by_cases hz : z = -1 ∨ z = 1 <;> simp [twoPointIndicator_apply, hz]
  have hmid := hconv hm1 hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 : (0 : ℝ) ∈ {x : ℝ | IsMinOn twoPointIndicator Set.univ x} := by
    convert hmid using 1; norm_num
  have hzero := isMinOn_univ_iff.mp h0 1
  simp [twoPointIndicator_apply] at hzero

/-- Without convexity, minimal-norm global minimizers fail to be unique: both $-1$ and $1$ are
minimal-norm minimizers of `twoPointIndicator`. -/
theorem two_minNorm_minimizers_twoPointIndicator :
    (-1 : ℝ) ≠ 1 ∧
      (IsMinOn twoPointIndicator Set.univ (-1) ∧
        ∀ y : ℝ, IsMinOn twoPointIndicator Set.univ y → ‖(-1 : ℝ)‖ ≤ ‖y‖) ∧
      (IsMinOn twoPointIndicator Set.univ 1 ∧
        ∀ y : ℝ, IsMinOn twoPointIndicator Set.univ y → ‖(1 : ℝ)‖ ≤ ‖y‖) := by
  classical
  refine ⟨by norm_num, ⟨isMinOn_univ_iff.mpr fun z ↦ ?_, fun y hy ↦ ?_⟩,
    ⟨isMinOn_univ_iff.mpr fun z ↦ ?_, fun y hy ↦ ?_⟩⟩
  · by_cases hz : z = -1 ∨ z = 1 <;> simp [twoPointIndicator_apply, hz]
  · have hy1 := isMinOn_univ_iff.mp hy 1
    by_cases h : y = -1 ∨ y = 1
    · rcases h with rfl | rfl <;> norm_num
    · simp [twoPointIndicator_apply, h] at hy1
  · by_cases hz : z = -1 ∨ z = 1 <;> simp [twoPointIndicator_apply, hz]
  · have hy1 := isMinOn_univ_iff.mp hy 1
    by_cases h : y = -1 ∨ y = 1
    · rcases h with rfl | rfl <;> norm_num
    · simp [twoPointIndicator_apply, h] at hy1

/-- Without convexity, Tikhonov regularization fails to produce a unique minimizer for every
$\varepsilon \in \mathbb{R}$: both $-1$ and $1$ globally minimize
`tikhonovFunc twoPointIndicator ε`. -/
theorem two_tikhonovFunc_minimizers_twoPointIndicator (ε : ℝ) :
    (-1 : ℝ) ≠ 1 ∧
      IsMinOn (tikhonovFunc twoPointIndicator ε) Set.univ (-1 : ℝ) ∧
      IsMinOn (tikhonovFunc twoPointIndicator ε) Set.univ (1 : ℝ) := by
  classical
  refine ⟨by norm_num, isMinOn_univ_iff.mpr fun z ↦ ?_, isMinOn_univ_iff.mpr fun z ↦ ?_⟩
  · rw [tikhonovFunc_apply, tikhonovFunc_apply]
    by_cases hz : z = -1 ∨ z = 1
    · rcases hz with rfl | rfl <;> simp [twoPointIndicator_apply]
    · rw [twoPointIndicator_apply, twoPointIndicator_apply]
      split_ifs with h1
      · rw [EReal.top_add_coe]; exact le_top
      · exact absurd (Or.inl rfl) h1
  · rw [tikhonovFunc_apply, tikhonovFunc_apply]
    by_cases hz : z = -1 ∨ z = 1
    · rcases hz with rfl | rfl <;> simp [twoPointIndicator_apply]
    · rw [twoPointIndicator_apply, twoPointIndicator_apply]
      split_ifs with h1
      · rw [EReal.top_add_coe]; exact le_top
      · exact absurd (Or.inr rfl) h1

end Witnesses

end VariationalAnalysis
