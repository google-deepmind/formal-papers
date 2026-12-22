module

public import PaperLib.Optimization.FirstOrder.RelaxedSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local $(L_0, L_1)$-Smoothness Bounds, Hessian Criteria, and Smoothed Normalized Descent

Extensions of nonconvex local $(L_0, L_1)$-smoothness (`Optimization.IsLocalL0L1Smooth`) on real
Hilbert spaces `H` together with smoothed normalized gradient descent:

- **Radius and global specializations**: positive-radius (`isLocalL0L1Smooth_pos_iff`) and
  global Lipschitz (`isLocalL0L1Smooth_zero_right_iff`, `IsLocalL0L1Smooth.of_zero_right`)
  characterizations.
- **Closed-ball boundedness and scaling invariances**: uniform boundedness of `‖gradient f‖` and
  `|f|` on every metric closed ball in arbitrary (possibly infinite-dimensional) Hilbert spaces via
  uniform segment subdivision (`IsLocalL0L1Smooth.exists_norm_gradient_le_on_closedBall`,
  `IsLocalL0L1Smooth.exists_abs_le_on_closedBall`), and rescaling invariances
  (`IsLocalL0L1Smooth.scale`, `IsLocalL0L1Smooth.scale_one_div`).
- **Hessian sufficient condition via Grönwall integration**: global Lipschitz deduction
  (`isLocalL0L1Smooth_zero_of_norm_fderiv_gradient_le`), exponential gradient-increment bound
  (`norm_gradient_sub_le_exp_of_norm_fderiv_gradient_le`), and deduction of
  `IsLocalL0L1Smooth L₀ L₁ f` from `‖fderiv ℝ (gradient f) x‖ ≤ (L₀ + L₁ * ‖gradient f x‖) / 2`
  (`isLocalL0L1Smooth_of_norm_fderiv_gradient_le`).
- **Smoothed normalized gradient operator and one-step descent**: `Optimization.smoothedNormalize`,
  norm/continuity/measurability properties, the inexact gradient alignment inequality
  (`Optimization.inner_smoothedNormalize_ge`), and the one-step smoothed normalized gradient descent
  bound (`Optimization.IsLocalL0L1Smooth.apply_sub_smul_smoothedNormalize_le`).
- **Benchmark separation witnesses**: `Real.cosh` and `t ↦ t ^ 4` are locally `(L₀, L₁)`-smooth
  on `ℝ` yet not globally `L₀`-smooth for any `L₀`.

## Main declarations

- **Characterizations, ball bounds & scaling**: `Optimization.isLocalL0L1Smooth_pos_iff`,
  `Optimization.isLocalL0L1Smooth_zero_right_iff`,
  `Optimization.IsLocalL0L1Smooth.of_zero_right`,
  `Optimization.IsLocalL0L1Smooth.exists_norm_gradient_le_on_closedBall`,
  `Optimization.IsLocalL0L1Smooth.exists_abs_le_on_closedBall`,
  `Optimization.IsLocalL0L1Smooth.scale`, `Optimization.IsLocalL0L1Smooth.scale_one_div`.
- **Hessian sufficient condition**:
  `Optimization.isLocalL0L1Smooth_zero_of_norm_fderiv_gradient_le`,
  `Optimization.norm_gradient_sub_le_exp_of_norm_fderiv_gradient_le`,
  `Optimization.isLocalL0L1Smooth_of_norm_fderiv_gradient_le`.
- **Smoothed normalization & one-step descent**: `Optimization.smoothedNormalize`,
  `Optimization.smoothedNormalize_def`, `Optimization.smoothedNormalize_zero_vec`,
  `Optimization.norm_smoothedNormalize_le_one`, `Optimization.continuous_smoothedNormalize_of_pos`,
  `Optimization.measurable_smoothedNormalize`, `Optimization.inner_smoothedNormalize_ge`,
  `Optimization.IsLocalL0L1Smooth.apply_sub_smul_smoothedNormalize_le`.
- **Benchmark separation witnesses**:
  `Optimization.isLocalL0L1Smooth_cosh_and_not_lipschitz`,
  `Optimization.isLocalL0L1Smooth_pow_four_and_not_lipschitz`.

## References

* Yanpeng Liang, Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0,
  L_1)$-Smooth Nonconvex Optimization*, arXiv:2610.21692 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Gradient RealInnerProductSpace Topology

namespace Optimization

/-! ### Auxiliary scalar inequalities -/

/-- On `[0, 1 / 2]`, the exponential function satisfies `exp u - 1 ≤ 2 * u`. -/
private theorem exp_sub_one_le_two_mul_of_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  let g : ℝ → ℝ := fun t ↦ 2 * t - (Real.exp t - 1)
  have hg' : ∀ t, HasDerivAt g (2 - Real.exp t) t := fun t ↦ by
    have hd := ((hasDerivAt_id t).const_mul 2).fun_sub ((Real.hasDerivAt_exp t).sub_const 1)
    simpa [g] using hd
  have hmono : MonotoneOn g (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hg' t).deriv]
        have ht_le : t ≤ 1 / 2 := (interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ ht).2.le
        have hexpt : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hlet : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        have h1t : (1 - t) * Real.exp t ≤ 1 := by nlinarith [Real.exp_pos t]
        have h2t : (1 / 2 : ℝ) * Real.exp t ≤ (1 - t) * Real.exp t := by
          nlinarith [Real.exp_pos t]
        linarith
  have hle0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
  dsimp only [g] at hle0
  norm_num at hle0
  linarith

/-! ### Radius specializations, closed-ball bounds, and scaling invariances -/

section CharacterizationsAndScaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For `0 < L₁`, `IsLocalL0L1Smooth L₀ L₁ f` is equivalent to `0 ≤ L₀`, differentiability of `f`,
and the local gradient bound on metric balls `‖x - y‖ ≤ 1 / L₁`. -/
theorem isLocalL0L1Smooth_pos_iff {L₀ L₁ : ℝ} {f : H → ℝ} (hL₁ : 0 < L₁) :
    IsLocalL0L1Smooth L₀ L₁ f ↔
      0 ≤ L₀ ∧ Differentiable ℝ f ∧
        ∀ x y : H, ‖x - y‖ ≤ 1 / L₁ →
          ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ := by
  rw [isLocalL0L1Smooth_iff]
  refine ⟨fun ⟨hL₀, _, hdiff, hgrad⟩ ↦
      ⟨hL₀, hdiff, fun x y hxy ↦ hgrad x y ((le_div_iff₀' hL₁).1 hxy)⟩,
    fun ⟨hL₀, hdiff, hgrad⟩ ↦
      ⟨hL₀, hL₁.le, hdiff, fun x y hxy ↦ hgrad x y ((le_div_iff₀' hL₁).2 hxy)⟩⟩

/-- When `L₁ = 0`, `IsLocalL0L1Smooth L₀ 0 f` reduces to global `L₀`-Lipschitz gradient smoothness
(`0 ≤ L₀`, differentiability of `f`, and `‖∇ f x - ∇ f y‖ ≤ L₀ * ‖x - y‖` for all `x, y : H`). -/
theorem isLocalL0L1Smooth_zero_right_iff {L₀ : ℝ} {f : H → ℝ} :
    IsLocalL0L1Smooth L₀ 0 f ↔
      0 ≤ L₀ ∧ Differentiable ℝ f ∧
        ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L₀ * ‖x - y‖ := by
  simp [isLocalL0L1Smooth_iff]

namespace IsLocalL0L1Smooth

/-- Every globally `L₀`-smooth function (`IsLocalL0L1Smooth L₀ 0 f`) is locally `(L₀, L₁)`-smooth
for every `L₁ ≥ 0`. -/
theorem of_zero_right {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ 0 f) (hL₁ : 0 ≤ L₁) :
    IsLocalL0L1Smooth L₀ L₁ f :=
  hf.mono le_rfl hL₁

/-- Iterated gradient-norm bound along `N` equal subdivisions of `[x₀, x]`. -/
private theorem norm_gradient_subdiv_le {L₀ L₁ R : ℝ} {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    {x₀ x : H} (hx : ‖x - x₀‖ ≤ R) {N : ℕ} (hNpos : 0 < N)
    (hstep : L₁ * (R / (N : ℝ)) ≤ 1) :
    ∀ k : ℕ, k ≤ N →
      ‖gradient f (x₀ + ((k : ℝ) / (N : ℝ)) • (x - x₀))‖ ≤
        2 ^ k * ‖gradient f x₀‖ + (2 ^ k - 1) * L₀ * (R / (N : ℝ)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  have hRN0 : 0 ≤ R / (N : ℝ) := div_nonneg ((norm_nonneg _).trans hx) hNR.le
  intro k hk
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    set z_k := x₀ + ((k : ℝ) / (N : ℝ)) • (x - x₀)
    set z_succ := x₀ + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (x - x₀)
    have hdiff_z : z_k - z_succ = -((1 / (N : ℝ)) • (x - x₀)) := by
      have hscalar : (k : ℝ) / (N : ℝ) - ((k : ℝ) + 1) / (N : ℝ) = -(1 / (N : ℝ)) := by ring
      calc z_k - z_succ
          = ((k : ℝ) / (N : ℝ) - ((k : ℝ) + 1) / (N : ℝ)) • (x - x₀) := by
            simp only [z_k, z_succ, Nat.cast_add, Nat.cast_one]
            module
        _ = -((1 / (N : ℝ)) • (x - x₀)) := by rw [hscalar, neg_smul]
    have hnorm_z : ‖z_k - z_succ‖ ≤ R / (N : ℝ) := by
      rw [hdiff_z, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hNR),
        one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hx hNR.le
    have hrad : L₁ * ‖z_k - z_succ‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hnorm_z hf.nonneg_right).trans hstep
    have hgrad_step := hf.norm_gradient_sub_le hrad
    have htri : ‖gradient f z_succ‖ - ‖gradient f z_k‖ ≤ ‖gradient f z_k - gradient f z_succ‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le (gradient f z_succ) (gradient f z_k)
    have hL₀0 := hf.nonneg_left
    have hL₁0 := hf.nonneg_right
    have h1 : ‖gradient f z_succ‖ ≤
        ‖gradient f z_k‖ + (L₀ + L₁ * ‖gradient f z_k‖) * (R / (N : ℝ)) := by
      have hmul : (L₀ + L₁ * ‖gradient f z_k‖) * ‖z_k - z_succ‖ ≤
          (L₀ + L₁ * ‖gradient f z_k‖) * (R / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_z (by positivity)
      linarith
    have h2 : ‖gradient f z_succ‖ ≤ 2 * ‖gradient f z_k‖ + L₀ * (R / (N : ℝ)) := by
      have hL₁step : (L₁ * (R / (N : ℝ))) * ‖gradient f z_k‖ ≤ 1 * ‖gradient f z_k‖ :=
        mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
      nlinarith
    calc ‖gradient f z_succ‖
        ≤ 2 * (2 ^ k * ‖gradient f x₀‖ + (2 ^ k - 1) * L₀ * (R / (N : ℝ))) +
            L₀ * (R / (N : ℝ)) := by linarith
      _ = 2 ^ (k + 1) * ‖gradient f x₀‖ + (2 ^ (k + 1) - 1) * L₀ * (R / (N : ℝ)) := by ring

/-- **Boundedness of `‖gradient f‖` on closed balls.** On any real Hilbert space `H` (without
finite dimensionality), if `f : H → ℝ` is locally `(L₀, L₁)`-smooth, then `‖gradient f‖` is
uniformly bounded on every metric closed ball `Metric.closedBall x₀ R`. -/
theorem exists_norm_gradient_le_on_closedBall {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (x₀ : H) (R : ℝ) :
    ∃ M ≥ 0, ∀ x ∈ Metric.closedBall x₀ R, ‖gradient f x‖ ≤ M := by
  set R' := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  set N : ℕ := Nat.ceil (L₁ * R') + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  have hstep : L₁ * (R' / (N : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hNR]
    have hceil : L₁ * R' ≤ (Nat.ceil (L₁ * R') : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  set M := 2 ^ N * ‖gradient f x₀‖ + (2 ^ N - 1) * L₀ * (R' / (N : ℝ))
  have hM0 : 0 ≤ M := by
    have hL₀0 := hf.nonneg_left
    have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have hsub : 0 ≤ (2 : ℝ) ^ N - 1 := sub_nonneg.2 h2N
    positivity
  refine ⟨M, hM0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hx' : ‖x - x₀‖ ≤ R' := hx.trans (le_max_left R 0)
  have hN := norm_gradient_subdiv_le hf hx' hNpos hstep N le_rfl
  have hzN : x₀ + ((N : ℝ) / (N : ℝ)) • (x - x₀) = x := by
    rw [div_self hNR.ne', one_smul, add_sub_cancel]
  rwa [hzN] at hN

/-- **Boundedness of `|f|` on closed balls.** On any real Hilbert space `H` (without finite
dimensionality), if `f : H → ℝ` is locally `(L₀, L₁)`-smooth, then `|f|` is uniformly bounded on
every metric closed ball `Metric.closedBall x₀ R`. -/
theorem exists_abs_le_on_closedBall {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (x₀ : H) (R : ℝ) :
    ∃ M ≥ 0, ∀ x ∈ Metric.closedBall x₀ R, |f x| ≤ M := by
  set R' := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  obtain ⟨G, hG0, hG⟩ := hf.exists_norm_gradient_le_on_closedBall x₀ R'
  refine ⟨|f x₀| + G * R', by positivity, fun x hx ↦ ?_⟩
  have hx' : x ∈ Metric.closedBall x₀ R' :=
    Metric.closedBall_subset_closedBall (le_max_left R 0) hx
  have hseg : ∀ u ∈ segment ℝ x₀ x, ‖fderiv ℝ f u‖ ≤ G := by
    intro u hu
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    exact hG u ((convex_closedBall x₀ R').segment_subset (Metric.mem_closedBall_self hR'0) hx' hu)
  have hmvt := (convex_segment x₀ x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ ↦ (hf.differentiable u).hasFDerivAt.hasFDerivWithinAt) hseg
    (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)
  rw [Real.norm_eq_abs] at hmvt
  have hx_norm : ‖x - x₀‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'
  have htri : |f x| - |f x₀| ≤ |f x - f x₀| := abs_sub_abs_le_abs_sub (f x) (f x₀)
  have hmul : G * ‖x - x₀‖ ≤ G * R' := mul_le_mul_of_nonneg_left hx_norm hG0
  linarith

/-- **Scaling invariance of local $(L_0, L_1)$-smoothness.** If `f` is locally `(L₀, L₁)`-smooth,
`0 ≤ a`, and `0 < b`, then `x ↦ a * f (b⁻¹ • x)` is locally `(a * L₀ / b ^ 2, L₁ / b)`-smooth. -/
theorem scale {L₀ L₁ a b : ℝ} {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (ha : 0 ≤ a) (hb : 0 < b) :
    IsLocalL0L1Smooth (a * L₀ / b ^ 2) (L₁ / b) (fun x : H ↦ a * f (b⁻¹ • x)) := by
  have hgrad : ∀ u : H, gradient (fun x : H ↦ a * f (b⁻¹ • x)) u =
      (a * b⁻¹) • gradient f (b⁻¹ • u) := fun u ↦ by
    have h1 : HasFDerivAt (fun x : H ↦ b⁻¹ • x) (b⁻¹ • ContinuousLinearMap.id ℝ H) u :=
      (hasFDerivAt_id u).const_smul b⁻¹
    have h2 := ((hf.differentiable (b⁻¹ • u)).hasGradientAt.hasFDerivAt.comp u h1).const_mul a
    refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
    refine h2.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      real_inner_smul_right, smul_eq_mul]
    ring
  have hdiff : Differentiable ℝ (fun x : H ↦ a * f (b⁻¹ • x)) :=
    (hf.differentiable.comp (differentiable_id.const_smul b⁻¹)).const_mul a
  have hL₀0 := hf.nonneg_left
  have hL₁0 := hf.nonneg_right
  refine ⟨by positivity, by positivity, hdiff, fun x y hxy ↦ ?_⟩
  have hxy' : L₁ * ‖b⁻¹ • x - b⁻¹ • y‖ ≤ 1 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb)]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hxy
  have hstep := hf.norm_gradient_sub_le hxy'
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb)] at hstep
  have hab : 0 ≤ a * b⁻¹ := mul_nonneg ha (inv_nonneg.2 hb.le)
  rw [hgrad x, hgrad y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hab,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hab]
  calc (a * b⁻¹) * ‖gradient f (b⁻¹ • x) - gradient f (b⁻¹ • y)‖
      ≤ (a * b⁻¹) * ((L₀ + L₁ * ‖gradient f (b⁻¹ • x)‖) * (b⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hstep hab
    _ = (a * L₀ / b ^ 2 + L₁ / b * (a * b⁻¹ * ‖gradient f (b⁻¹ • x)‖)) * ‖x - y‖ := by
        field_simp [hb.ne']

/-- Scaling invariance of `IsLocalL0L1Smooth` written with `(1 / b) • x`. -/
theorem scale_one_div {L₀ L₁ a b : ℝ} {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (ha : 0 ≤ a) (hb : 0 < b) :
    IsLocalL0L1Smooth (a * L₀ / b ^ 2) (L₁ / b) (fun x : H ↦ a * f ((1 / b) • x)) := by
  simpa only [one_div] using hf.scale ha hb

end IsLocalL0L1Smooth

end CharacterizationsAndScaling

/-! ### Hessian sufficient condition via Grönwall integration -/

section HessianCriterion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `gradient f` is everywhere differentiable and `‖fderiv ℝ (gradient f) x‖ ≤ L₀` for all `x`,
then `f` is globally `L₀`-smooth (`IsLocalL0L1Smooth L₀ 0 f`). -/
theorem isLocalL0L1Smooth_zero_of_norm_fderiv_gradient_le {L₀ : ℝ} {f : H → ℝ}
    (hL₀ : 0 ≤ L₀) (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hbound : ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ L₀) :
    IsLocalL0L1Smooth L₀ 0 f := by
  rw [isLocalL0L1Smooth_zero_right_iff]
  refine ⟨hL₀, hf, fun x y ↦ ?_⟩
  simpa only [norm_sub_rev (gradient f x) (gradient f y), norm_sub_rev x y] using
    (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ ↦ (hgrad u).hasFDerivAt.hasFDerivWithinAt) (fun u _ ↦ hbound u)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- **Grönwall gradient-increment bound under affine Hessian control.** If `0 ≤ K₀`, `0 < K₁`,
`f : H → ℝ` is differentiable with `ContDiff ℝ 1 (gradient f)`, and
`‖fderiv ℝ (gradient f) x‖ ≤ K₀ + K₁ * ‖gradient f x‖` everywhere, then for all `x, y : H`,
`‖gradient f y - gradient f x‖ ≤ (K₀ + K₁ * ‖gradient f x‖) * ((exp (K₁ * ‖y - x‖) - 1) / K₁)`. -/
theorem norm_gradient_sub_le_exp_of_norm_fderiv_gradient_le {K₀ K₁ : ℝ} {f : H → ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 < K₁) (hf : Differentiable ℝ f) (hgrad : ContDiff ℝ 1 (gradient f))
    (hbound : ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ K₀ + K₁ * ‖gradient f x‖) (x y : H) :
    ‖gradient f y - gradient f x‖ ≤
      (K₀ + K₁ * ‖gradient f x‖) * ((Real.exp (K₁ * ‖y - x‖) - 1) / K₁) := by
  have hx_fderiv : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [← (hf x).hasGradientAt.gradient, TauCeti.norm_gradient_eq_norm_fderiv]
  have hcoeff_nonneg : 0 ≤ K₀ + K₁ * ‖gradient f x‖ :=
    add_nonneg hK₀ (mul_nonneg hK₁.le (hx_fderiv.symm ▸ norm_nonneg _))
  rcases eq_or_ne y x with rfl | hyx
  · rw [sub_self, norm_zero]
    exact mul_nonneg hcoeff_nonneg
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK₁.le (norm_nonneg _)))) hK₁.le)
  have hdiffG : Differentiable ℝ (gradient f) := hgrad.differentiable one_ne_zero
  let v := y - x
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  let γ : ℝ → H := fun t ↦ x + t • v
  let g : ℝ → H := fun t ↦ gradient f (γ t) - gradient f x
  let g' : ℝ → H := fun t ↦ fderiv ℝ (gradient f) (γ t) v
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hγ : HasDerivAt γ v t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
    exact (((hdiffG (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).sub_const (gradient f x))
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hright : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Ici t) t :=
    fun t _ ↦ (hderiv t).hasDerivWithinAt
  set K := K₁ * ‖v‖
  set ε := (K₀ + K₁ * ‖gradient f x‖) * ‖v‖
  have hnorm_g' : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ K * ‖g t‖ + ε := fun t _ ↦ by
    have h1 : ‖g' t‖ ≤ ‖fderiv ℝ (gradient f) (γ t)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have h2 : ‖fderiv ℝ (gradient f) (γ t)‖ ≤ K₀ + K₁ * ‖gradient f (γ t)‖ := hbound (γ t)
    have h3 : ‖gradient f (γ t)‖ ≤ ‖g t‖ + ‖gradient f x‖ := by
      simpa only [g, sub_add_cancel] using norm_add_le (g t) (gradient f x)
    calc ‖g' t‖
        ≤ (K₀ + K₁ * ‖gradient f (γ t)‖) * ‖v‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
      _ ≤ (K₀ + K₁ * (‖g t‖ + ‖gradient f x‖)) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          nlinarith
      _ = K * ‖g t‖ + ε := by simp only [K, ε]; ring
  have hg0 : ‖g 0‖ ≤ 0 := by simp [g, γ]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hright hg0 hnorm_g' 1
    (right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = gradient f y - gradient f x := by simp [g, γ, v]
  have hK_ne : K ≠ 0 := (mul_pos hK₁ hv_pos).ne'
  rw [hg1, sub_zero, gronwallBound_of_K_ne_0 hK_ne] at hgr
  refine hgr.trans_eq ?_
  have hv_ne : ‖y - x‖ ≠ 0 := hv_pos.ne'
  dsimp only [K, ε, v]
  field_simp [hK₁.ne', hv_ne]
  ring

/-- **Hessian sufficient condition for local $(L_0, L_1)$-smoothness.** If `0 ≤ L₀`, `0 ≤ L₁`,
`f : H → ℝ` is differentiable with `ContDiff ℝ 1 (gradient f)`, and
`‖fderiv ℝ (gradient f) x‖ ≤ (L₀ + L₁ * ‖gradient f x‖) / 2` for all `x : H`, then
`IsLocalL0L1Smooth L₀ L₁ f`. -/
theorem isLocalL0L1Smooth_of_norm_fderiv_gradient_le {L₀ L₁ : ℝ} {f : H → ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hf : Differentiable ℝ f) (hgrad : ContDiff ℝ 1 (gradient f))
    (hbound : ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ (L₀ + L₁ * ‖gradient f x‖) / 2) :
    IsLocalL0L1Smooth L₀ L₁ f := by
  rcases eq_or_lt_of_le hL₁ with rfl | hL₁_pos
  · refine (isLocalL0L1Smooth_zero_of_norm_fderiv_gradient_le (div_nonneg hL₀ zero_le_two) hf
      (hgrad.differentiable one_ne_zero) ?_).mono (half_le_self hL₀) le_rfl
    intro x
    simpa using hbound x
  · refine ⟨hL₀, hL₁, hf, fun x y hxy ↦ ?_⟩
    have hbound' : ∀ z : H, ‖fderiv ℝ (gradient f) z‖ ≤ L₀ / 2 + (L₁ / 2) * ‖gradient f z‖ := by
      intro z
      refine (hbound z).trans_eq (by ring)
    have hexp := norm_gradient_sub_le_exp_of_norm_fderiv_gradient_le
      (div_nonneg hL₀ zero_le_two) (half_pos hL₁_pos) hf hgrad hbound' x y
    rw [norm_sub_rev (gradient f y) (gradient f x), norm_sub_rev y x] at hexp
    set u := (L₁ / 2) * ‖x - y‖
    have hu0 : 0 ≤ u := by positivity
    have hu_half : u ≤ 1 / 2 := by
      simp only [u]
      linarith
    have hlin := exp_sub_one_le_two_mul_of_le_half hu0 hu_half
    have hdiv : (Real.exp u - 1) / (L₁ / 2) ≤ 2 * ‖x - y‖ := by
      rw [div_le_iff₀ (half_pos hL₁_pos)]
      calc Real.exp u - 1 ≤ 2 * u := hlin
        _ = 2 * ‖x - y‖ * (L₁ / 2) := by simp only [u]; ring
    calc ‖gradient f x - gradient f y‖
        ≤ (L₀ / 2 + (L₁ / 2) * ‖gradient f x‖) * ((Real.exp u - 1) / (L₁ / 2)) := hexp
      _ ≤ (L₀ / 2 + (L₁ / 2) * ‖gradient f x‖) * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ := by ring

end HessianCriterion

/-! ### Smoothed normalized gradient operator and one-step descent -/

section SmoothedNormalization

/-- **Smoothed normalized vector operator** `smoothedNormalize γ v = (‖v‖ + γ)⁻¹ • v`. -/
noncomputable def smoothedNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (v : E) : E :=
  (‖v‖ + γ)⁻¹ • v

/-- Definitional unfolding of `Optimization.smoothedNormalize`. -/
theorem smoothedNormalize_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (v : E) :
    smoothedNormalize γ v = (‖v‖ + γ)⁻¹ • v := by
  rfl

@[simp, grind =]
theorem smoothedNormalize_zero_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) :
    smoothedNormalize γ (0 : E) = 0 := by
  simp [smoothedNormalize_def]

/-- For `0 ≤ γ`, `smoothedNormalize γ v` has norm at most `1`. -/
theorem norm_smoothedNormalize_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ} (hγ : 0 ≤ γ) (v : E) :
    ‖smoothedNormalize γ v‖ ≤ 1 := by
  rw [smoothedNormalize_def, norm_smul, Real.norm_eq_abs]
  rcases eq_or_lt_of_le (add_nonneg (norm_nonneg v) hγ) with h0 | hpos
  · have hv0 : ‖v‖ = 0 := by linarith [norm_nonneg v]
    simp [hv0]
  · rw [abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos]
    linarith

/-- For `0 < γ`, the map `smoothedNormalize γ : E → E` is continuous. -/
theorem continuous_smoothedNormalize_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ} (hγ : 0 < γ) :
    Continuous (smoothedNormalize (E := E) γ) := by
  unfold smoothedNormalize
  exact ((continuous_norm.add continuous_const).inv₀
    (fun v ↦ (add_pos_of_nonneg_of_pos (norm_nonneg v) hγ).ne')).smul continuous_id

/-- On any normed space with Borel measurable structure, `smoothedNormalize γ` is measurable for
every `γ : ℝ` (including `γ = 0`). -/
theorem measurable_smoothedNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (γ : ℝ) :
    Measurable (smoothedNormalize (E := E) γ) := by
  unfold smoothedNormalize
  exact ((continuous_norm.measurable.add_const γ).inv).smul measurable_id

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Inexact gradient alignment inequality for `smoothedNormalize`.** For `0 ≤ γ` and all
`g, h : H`, `‖h‖ - 2 * ‖g - h‖ - γ ≤ ⟪h, smoothedNormalize γ g⟫`. -/
theorem inner_smoothedNormalize_ge {γ : ℝ} (hγ : 0 ≤ γ) (g h : H) :
    ‖h‖ - 2 * ‖g - h‖ - γ ≤ ⟪h, smoothedNormalize γ g⟫ := by
  rcases eq_or_lt_of_le (add_nonneg (norm_nonneg g) hγ) with h0 | hpos
  · have hg0 : g = 0 := norm_eq_zero.1 (by linarith [norm_nonneg g])
    have hγ0 : γ = 0 := by linarith [norm_nonneg g]
    subst hg0 hγ0
    simp only [smoothedNormalize_zero_vec, inner_zero_right, zero_sub, norm_neg, sub_zero]
    linarith [norm_nonneg h]
  · rw [smoothedNormalize_def, inner_smul_right, inv_mul_eq_div, le_div_iff₀ hpos]
    have hsplit : ⟪h, g⟫ = ‖g‖ ^ 2 + ⟪h - g, g⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hcs : -‖g - h‖ * ‖g‖ ≤ ⟪h - g, g⟫ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (h - g) g)
      rw [norm_sub_rev] at h1
      linarith
    have htri : ‖h‖ ≤ ‖g‖ + ‖g - h‖ := by
      have h1 := norm_add_le g (h - g)
      rw [add_sub_cancel, norm_sub_rev] at h1
      exact h1
    have h1 : (‖h‖ - 2 * ‖g - h‖ - γ) * (‖g‖ + γ) ≤
        (‖g‖ - ‖g - h‖ - γ) * (‖g‖ + γ) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have h2 : (‖g‖ - ‖g - h‖ - γ) * (‖g‖ + γ) ≤ ‖g‖ ^ 2 - ‖g - h‖ * ‖g‖ := by
      nlinarith [norm_nonneg (g - h), norm_nonneg g]
    linarith

variable [CompleteSpace H]

namespace IsLocalL0L1Smooth

/-- **One-step descent for smoothed normalized gradient descent.** For
`hf : IsLocalL0L1Smooth L₀ L₁ f`, stepsize `0 ≤ η` with `L₁ * η ≤ 1`, smoothing parameter `0 ≤ γ`,
and any iterate `x : H` and gradient estimator `g : H`,
`f (x - η • smoothedNormalize γ g) ≤
  f x - η * (1 - η * L₁ / 2) * ‖gradient f x‖ +
    2 * η * ‖g - gradient f x‖ + η * γ + η ^ 2 * L₀ / 2`. -/
theorem apply_sub_smul_smoothedNormalize_le {L₀ L₁ η γ : ℝ} {f : H → ℝ}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (hη : 0 ≤ η) (hL₁η : L₁ * η ≤ 1) (hγ : 0 ≤ γ)
    (x g : H) :
    f (x - η • smoothedNormalize γ g) ≤
      f x - η * (1 - η * L₁ / 2) * ‖gradient f x‖ +
        2 * η * ‖g - gradient f x‖ + η * γ + η ^ 2 * L₀ / 2 := by
  set d := smoothedNormalize γ g
  have hd_norm : ‖d‖ ≤ 1 := norm_smoothedNormalize_le_one hγ g
  have hstep_norm : ‖(x - η • d) - x‖ ≤ η := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη hd_norm
  have hrad : L₁ * ‖(x - η • d) - x‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hstep_norm hf.nonneg_right).trans hL₁η
  have hquad := hf.apply_le_add_inner_add_div_norm_sq hrad
  have halign := inner_smoothedNormalize_ge hγ g (gradient f x)
  have hinner : ⟪gradient f x, (x - η • d) - x⟫ ≤
      -η * (‖gradient f x‖ - 2 * ‖g - gradient f x‖ - γ) := by
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right]
    nlinarith
  have hsq : ‖(x - η • d) - x‖ ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
  have hL_nonneg : 0 ≤ (L₀ + L₁ * ‖gradient f x‖) / 2 := by
    have := hf.nonneg_left
    have := hf.nonneg_right
    positivity
  have hquad2 : (L₀ + L₁ * ‖gradient f x‖) / 2 * ‖(x - η • d) - x‖ ^ 2 ≤
      (L₀ + L₁ * ‖gradient f x‖) / 2 * η ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hL_nonneg
  linarith

end IsLocalL0L1Smooth

end InnerProduct

end SmoothedNormalization

/-! ### Benchmark separation witnesses -/

section Witnesses

/-- **Positive vs. global Lipschitz benchmark (`Real.cosh`).** The hyperbolic cosine `Real.cosh` on
`ℝ` is locally `(2, 2)`-smooth, yet fails to be globally `(L₀, 0)`-smooth (`L₀`-Lipschitz gradient)
for every `L₀ : ℝ`. -/
theorem isLocalL0L1Smooth_cosh_and_not_lipschitz :
    IsLocalL0L1Smooth 2 2 Real.cosh ∧ ¬ ∃ L₀ : ℝ, IsLocalL0L1Smooth L₀ 0 Real.cosh := by
  have hgrad_cosh : gradient Real.cosh = Real.sinh := by
    ext t
    rw [gradient_eq_deriv', Real.deriv_cosh]
  constructor
  · refine isLocalL0L1Smooth_of_norm_fderiv_gradient_le (by norm_num) (by norm_num)
      Real.differentiable_cosh ?_ ?_
    · rw [hgrad_cosh]
      exact Real.contDiff_sinh
    · intro x
      rw [hgrad_cosh, ← norm_deriv_eq_norm_fderiv, Real.deriv_sinh, Real.norm_eq_abs,
        abs_of_pos (Real.cosh_pos x), Real.norm_eq_abs]
      have hsq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq x]
      have hle_sq : Real.cosh x ^ 2 ≤ (1 + |Real.sinh x|) ^ 2 := by
        nlinarith [abs_nonneg (Real.sinh x), sq_abs (Real.sinh x)]
      have hle : Real.cosh x ≤ 1 + |Real.sinh x| := by
        nlinarith [Real.cosh_pos x, abs_nonneg (Real.sinh x)]
      linarith
  · rintro ⟨L₀, hL₀_sm⟩
    rw [isLocalL0L1Smooth_zero_right_iff] at hL₀_sm
    obtain ⟨hL₀, _, hlip⟩ := hL₀_sm
    set x : ℝ := max (4 * L₀ + 1) 1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hx_L₀ : 4 * L₀ + 1 ≤ x := le_max_left _ _
    have hstep := hlip x 0
    rw [hgrad_cosh, Real.sinh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hx_pos, abs_of_pos (Real.sinh_pos_iff.2 hx_pos)] at hstep
    have hsinh_lb : x ^ 2 / 4 < Real.sinh x := by
      rw [Real.sinh_eq]
      have hexp_neg : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx_pos)
      let ψ : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
      have hψ' : ∀ t, HasDerivAt ψ (Real.exp t - 1 - t) t := fun t ↦ by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
          ring
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (1 + t) t := by
          have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
          exact ha.fun_add hp
        refine ((Real.hasDerivAt_exp t).fun_sub h1).congr_deriv ?_
        ring
      have hmono : MonotoneOn ψ (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ ↦ (hψ' t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hψ' t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
            rw [(hψ' t).deriv]
            linarith [Real.add_one_le_exp t]
      have hle0 : ψ 0 ≤ ψ x := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx_pos.le hx_pos.le
      dsimp only [ψ] at hle0
      norm_num at hle0
      linarith
    nlinarith

/-- **Quartic polynomial benchmark (`t ↦ t ^ 4`).** The quartic `t ↦ t ^ 4` on `ℝ` is locally
`(12, 3)`-smooth, yet fails to be globally `(L₀, 0)`-smooth for every `L₀ : ℝ`. -/
theorem isLocalL0L1Smooth_pow_four_and_not_lipschitz :
    IsLocalL0L1Smooth 12 3 (fun t : ℝ ↦ t ^ 4) ∧
      ¬ ∃ L₀ : ℝ, IsLocalL0L1Smooth L₀ 0 (fun t : ℝ ↦ t ^ 4) := by
  have hgrad : gradient (fun t : ℝ ↦ t ^ 4) = fun t ↦ 4 * t ^ 3 := by
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
      simpa using hasDerivAt_pow 4 t
    exact hd.hasGradientAt'.gradient
  constructor
  · refine ⟨by norm_num, by norm_num, differentiable_id.pow 4, fun x y hxy ↦ ?_⟩
    rw [hgrad]
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hxy_abs : 3 * |x - y| ≤ 1 := by rwa [Real.norm_eq_abs] at hxy
    set h := y - x
    have hy : y = x + h := by simp [h]
    have hh_abs : 3 * |h| ≤ 1 := by simpa [h, abs_sub_comm] using hxy_abs
    rw [hy, show |x - (x + h)| = |h| by rw [show x - (x + h) = -h by ring, abs_neg]]
    have hdiff : 4 * x ^ 3 - 4 * (x + h) ^ 3 = -(h * (12 * x ^ 2 + 12 * x * h + 4 * h ^ 2)) := by
      ring
    rw [hdiff, abs_neg, abs_mul, mul_comm |h|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
    have htri1 : |12 * x ^ 2 + 12 * x * h + 4 * h ^ 2| ≤
        12 * |x| ^ 2 + 12 * |x| * |h| + 4 * |h| ^ 2 := by
      calc |12 * x ^ 2 + 12 * x * h + 4 * h ^ 2|
          ≤ |12 * x ^ 2 + 12 * x * h| + |4 * h ^ 2| := abs_add_le _ _
        _ ≤ |12 * x ^ 2| + |12 * x * h| + |4 * h ^ 2| := by
            linarith [abs_add_le (12 * x ^ 2) (12 * x * h)]
        _ = 12 * |x| ^ 2 + 12 * |x| * |h| + 4 * |h| ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
              abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hstep_h : 12 * |x| ^ 2 + 12 * |x| * |h| + 4 * |h| ^ 2 ≤
        12 * |x| ^ 2 + 4 * |x| + 4 / 9 := by
      have h1 : 12 * |x| * |h| ≤ 4 * |x| := by nlinarith [abs_nonneg x]
      have h2 : 9 * |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
      linarith
    have hcub : 12 * |x| ^ 2 + 4 * |x| + 4 / 9 ≤ 12 + 12 * |x| ^ 3 := by
      have hsq : 0 ≤ 12 * |x| * (|x| - 2 / 3) ^ 2 + 4 * (|x| - 7 / 6) ^ 2 + 55 / 9 :=
        add_nonneg (add_nonneg (mul_nonneg (by linarith [abs_nonneg x]) (sq_nonneg _))
          (by positivity)) (by norm_num)
      have hid : 12 + 12 * |x| ^ 3 - (12 * |x| ^ 2 + 4 * |x| + 4 / 9) =
          12 * |x| * (|x| - 2 / 3) ^ 2 + 4 * (|x| - 7 / 6) ^ 2 + 55 / 9 := by ring
      linarith
    have habs3 : |4 * x ^ 3| = 4 * |x| ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · rintro ⟨L₀, hL₀_sm⟩
    rw [isLocalL0L1Smooth_zero_right_iff] at hL₀_sm
    obtain ⟨hL₀, _, hlip⟩ := hL₀_sm
    set t : ℝ := max (L₀ + 1) 1
    have ht1 : 1 ≤ t := le_max_right _ _
    have htL : L₀ + 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hstep := hlip t 0
    rw [hgrad] at hstep
    dsimp only at hstep
    rw [sub_zero, show (4 : ℝ) * 0 ^ 3 = 0 by norm_num, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos, abs_of_pos (by positivity)] at hstep
    have ht2 : t ≤ 4 * t ^ 2 := by nlinarith
    nlinarith

end Witnesses

end Optimization
