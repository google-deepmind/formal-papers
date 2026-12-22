module

public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Globally Convergent Trust-Region Methods with Inexact Gradients

Global first-order convergence theory for trust-region algorithms with inexact model gradients on
real Hilbert spaces, following Kouri, Heinkenschloss, Ridzal, and van Bloemen Waanders (2013).
All results are proved under standard Lean axioms.

## Main declarations

- **Second-order Taylor and gradient Lipschitz bounds**:
  `Optimization.norm_gradient_sub_le_of_norm_gradHessian_le`,
  `Optimization.abs_sub_linearApprox_le_half_mul_sq_of_norm_gradHessian_le`.
- **Fraction of Cauchy decrease**:
  `Optimization.predRed_ge_half_of_isCauchyDecrease`,
  `Optimization.quadraticModel_sub_ge_half_of_isCauchyDecrease`.
- **Inexact-gradient trust-region parameters and sequences**:
  `Optimization.InexactTRParams`, `Optimization.trRatio`, `Optimization.trRatio_def`,
  `Optimization.trRatio_self`, `Optimization.trRatio_const_obj`,
  `Optimization.trRatio_const_model`, `Optimization.trRatio_of_pred_eq_zero`,
  `Optimization.le_trRatio_iff_of_pos`, `Optimization.trRatio_lt_iff_of_pos`,
  `Optimization.IsInexactTRSequence`, `Optimization.IsInexactTRSequence.radius_pos`,
  `Optimization.IsInexactTRSequence.radius_le_max`,
  `Optimization.IsInexactTRSequence.radius_ge_mul`,
  `Optimization.IsInexactTRSequence.pred_nonneg`,
  `Optimization.IsInexactTRSequence.obj_antitone`.
- **Global convergence**:
  `Optimization.frequently_norm_grad_lt_of_inexactTR`,
  `Optimization.liminf_norm_grad_eq_zero_of_inexactTR`.
- **Non-degenerate witness**:
  `Optimization.inexactTR_quadratic_witness`.

## References

* Tianshu Wen, Matthew J. Zahr, *A globally convergent method to accelerate large-scale
  optimization using on-the-fly model hyperreduction: application to shape optimization*,
  arXiv:2206.09942 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Optimization

section TaylorBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma differentiable_gradient_of_contDiff_two {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := by
    simpa using hf.fderiv_right (m := 1) (by norm_num)
  have hfd : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  exact fun z ↦ differentiableAt_gradient_iff_differentiableAt_fderiv.mpr (hfd z)

/-- **Global gradient Lipschitz bound**: if `f : H → ℝ` is `C²` and `‖gradHessian f z‖ ≤ M`
everywhere, then `‖∇ f y - ∇ f x‖ ≤ M * ‖y - x‖` for all `x, y : H`. -/
theorem norm_gradient_sub_le_of_norm_gradHessian_le {f : H → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ z : H, ‖gradHessian f z‖ ≤ M) (x y : H) :
    ‖∇ f y - ∇ f x‖ ≤ M * ‖y - x‖ := by
  have hgd : Differentiable ℝ (gradient f) := differentiable_gradient_of_contDiff_two hf
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hgd z) (fun z _ ↦ by simpa only [← gradHessian_def] using hM z)
    (mem_univ x) (mem_univ y)

/-- **Second-order linear-approximation Taylor bound**: if `f : H → ℝ` is `C²` and
`‖gradHessian f z‖ ≤ M` for all `z : H`, then for all `x, s : H`,
`|f (x + s) - f x - ⟪∇ f x, s⟫_ℝ| ≤ (M / 2) * ‖s‖ ^ 2`. -/
theorem abs_sub_linearApprox_le_half_mul_sq_of_norm_gradHessian_le {f : H → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ z : H, ‖gradHessian f z‖ ≤ M) (x s : H) :
    |f (x + s) - f x - ⟪∇ f x, s⟫_ℝ| ≤ (M / 2) * ‖s‖ ^ 2 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  let r : ℝ → ℝ := fun τ ↦ f (x + τ • s) - f x - τ * ⟪∇ f x, s⟫_ℝ
  let r' : ℝ → ℝ := fun τ ↦ ⟪∇ f (x + τ • s) - ∇ f x, s⟫_ℝ
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t _
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const s).const_add x
    have hf_d : HasDerivAt (fun τ ↦ f (x + τ • s)) ⟪∇ f (x + t • s), s⟫_ℝ t := by
      have hcomp := (hfd (x + t • s)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ⟪∇ f x, s⟫_ℝ) ⟪∇ f x, s⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ f x, s⟫_ℝ
    refine ((hf_d.sub_const (f x)).sub hlin).congr_deriv ?_
    simp only [r', inner_sub_left]
  let B : ℝ → ℝ := fun t ↦ (M / 2) * ‖s‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ M * ‖s‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul ((M / 2) * ‖s‖ ^ 2) using 1
    simp only [B']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := by
    intro t ht
    have hlip : ‖∇ f (x + t • s) - ∇ f x‖ ≤ M * ‖(x + t • s) - x‖ :=
      norm_gradient_sub_le_of_norm_gradHessian_le hf hM x (x + t • s)
    have hcs : ‖r' t‖ ≤ ‖∇ f (x + t • s) - ∇ f x‖ * ‖s‖ := by
      simpa only [r', Real.norm_eq_abs] using abs_real_inner_le_norm (∇ f (x + t • s) - ∇ f x) s
    calc ‖r' t‖ ≤ (M * ‖(x + t • s) - x‖) * ‖s‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg s))
      _ = B' t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [r, B, one_smul, one_mul, one_pow, mul_one, Real.norm_eq_abs] using hres

end TaylorBound

section FractionOfCauchyDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fraction of Cauchy decrease**: for any bounded linear operator `B : E →L[ℝ] E`, gradient
`g : E`, radius `Δ : ℝ`, curvature bound `0 < κ₂` with `‖B‖ ≤ κ₂` (in particular whenever `1 ≤ κ₂`
and `‖B‖ ≤ κ₂ - 1`), and step `s : E` satisfying `IsCauchyDecrease B g Δ s`,
`(1 / 2) * ‖g‖ * min (‖g‖ / κ₂) Δ ≤ -(quadraticModel 0 g B 0 s)`. -/
theorem predRed_ge_half_of_isCauchyDecrease {B : E →L[ℝ] E} {g s : E} {Δ κ₂ : ℝ}
    (hκ₂ : 0 < κ₂) (hB : ‖B‖ ≤ κ₂) (hs : IsCauchyDecrease B g Δ s) :
    (1 / 2 : ℝ) * ‖g‖ * min (‖g‖ / κ₂) Δ ≤ -(quadraticModel 0 g B 0 s) := by
  by_cases hg : g = 0
  · subst hg
    rw [norm_zero, mul_zero, zero_mul]
    linarith [hs.nonpos]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hg_ne : ‖g‖ ≠ 0 := hg_pos.ne'
    have hΔ : 0 ≤ Δ := hs.nonneg
    set r : ℝ := min (‖g‖ / κ₂) Δ
    have hr_nonneg : 0 ≤ r := le_min (div_nonneg hg_pos.le hκ₂.le) hΔ
    have hr_le_div : r ≤ ‖g‖ / κ₂ := min_le_left _ _
    have hr_le_Δ : r ≤ Δ := min_le_right _ _
    set t : ℝ := r / ‖g‖
    have ht0 : 0 ≤ t := div_nonneg hr_nonneg hg_pos.le
    have htΔ : ‖(-t) • g‖ ≤ Δ := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg ht0]
      simpa only [t, div_mul_cancel₀ r hg_ne] using hr_le_Δ
    have hray : quadraticModel 0 g B 0 s ≤ quadraticModel 0 g B 0 ((-t) • g) :=
      hs.le_ray ht0 htΔ
    have hq_ray :
        quadraticModel 0 g B 0 ((-t) • g) =
          -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
      rw [quadraticModel_def, sub_zero, zero_add, map_smul, inner_smul_right, inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    have hcurv : ⟪g, B g⟫_ℝ ≤ κ₂ * ‖g‖ ^ 2 := by
      calc ⟪g, B g⟫_ℝ ≤ |⟪g, B g⟫_ℝ| := le_abs_self _
        _ ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
        _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := mul_le_mul_of_nonneg_left (B.le_opNorm g) hg_pos.le
        _ ≤ ‖g‖ * (κ₂ * ‖g‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hg_pos.le) hg_pos.le
        _ = κ₂ * ‖g‖ ^ 2 := by ring
    have htκ : t * κ₂ ≤ 1 := by
      have hmul : r * κ₂ ≤ ‖g‖ := (le_div_iff₀ hκ₂).mp hr_le_div
      rw [show t * κ₂ = (r * κ₂) / ‖g‖ by dsimp only [t]; ring]
      exact (div_le_one hg_pos).mpr hmul
    have hquad : (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ ≤ (1 / 2 : ℝ) * t * ‖g‖ ^ 2 := by
      calc (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ
          ≤ (1 / 2 : ℝ) * t ^ 2 * (κ₂ * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcurv (by positivity)
        _ = (1 / 2 : ℝ) * t * (t * κ₂) * ‖g‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * t * 1 * ‖g‖ ^ 2 := by
            gcongr
        _ = (1 / 2 : ℝ) * t * ‖g‖ ^ 2 := by ring
    have ht_norm : t * ‖g‖ ^ 2 = ‖g‖ * r := by
      dsimp only [t]
      field_simp [hg_ne]
    linarith

/-- Shifted-basepoint variant of `predRed_ge_half_of_isCauchyDecrease` for
`quadraticModel f₀ g B x x - quadraticModel f₀ g B x (x + s)`. -/
theorem quadraticModel_sub_ge_half_of_isCauchyDecrease (f₀ : ℝ) {B : E →L[ℝ] E} {g : E}
    (x : E) {s : E} {Δ κ₂ : ℝ} (hκ₂ : 0 < κ₂) (hB : ‖B‖ ≤ κ₂)
    (hs : IsCauchyDecrease B g Δ s) :
    (1 / 2 : ℝ) * ‖g‖ * min (‖g‖ / κ₂) Δ ≤
      quadraticModel f₀ g B x x - quadraticModel f₀ g B x (x + s) := by
  have heq :
      quadraticModel f₀ g B x x - quadraticModel f₀ g B x (x + s) =
        -(quadraticModel 0 g B 0 s) := by
    rw [quadraticModel_self, quadraticModel_add, quadraticModel_def, sub_zero, zero_add]
    ring
  rw [heq]
  exact predRed_ge_half_of_isCauchyDecrease hκ₂ hB hs

end FractionOfCauchyDecrease

section InexactTRDefs

/-- Parameters governing the inexact-gradient trust-region algorithm: radius shrink factors
`0 < γ₁ ≤ γ₂ < 1`, acceptance thresholds `0 < η₁ < η₂ < 1`, maximum trust-region radius
`0 < Δmax`, and fraction-of-Cauchy-decrease constant `0 < κfcd`. -/
@[ext]
structure InexactTRParams where
  /-- Lower trust-region radius contraction factor on rejected steps. -/
  γ₁ : ℝ
  /-- Upper trust-region radius contraction factor on rejected (and lower factor on moderate)
  steps. -/
  γ₂ : ℝ
  /-- Step acceptance ratio threshold. -/
  η₁ : ℝ
  /-- Very-successful step threshold permitting radius expansion. -/
  η₂ : ℝ
  /-- Maximum permitted trust-region radius. -/
  Δmax : ℝ
  /-- Fraction-of-Cauchy-decrease constant. -/
  κfcd : ℝ
  hγ₁ : 0 < γ₁
  hγ₁₂ : γ₁ ≤ γ₂
  hγ₂ : γ₂ < 1
  hη₁ : 0 < η₁
  hη₁₂ : η₁ < η₂
  hη₂ : η₂ < 1
  hΔmax : 0 < Δmax
  hκfcd : 0 < κfcd

/-- Actual-to-predicted reduction ratio `(f x - f xHat) / (m x - m xHat)`. By real division
totalization, this equals `0` whenever `m x - m xHat = 0`. -/
noncomputable def trRatio {α : Type*} (f m : α → ℝ) (x xHat : α) : ℝ :=
  (f x - f xHat) / (m x - m xHat)

lemma trRatio_def {α : Type*} (f m : α → ℝ) (x xHat : α) :
    trRatio f m x xHat = (f x - f xHat) / (m x - m xHat) := by rfl

@[simp, grind =]
lemma trRatio_self {α : Type*} (f m : α → ℝ) (x : α) :
    trRatio f m x x = 0 := by
  rw [trRatio_def, sub_self, zero_div]

@[simp]
lemma trRatio_const_obj {α : Type*} (c : ℝ) (m : α → ℝ) (x xHat : α) :
    trRatio (fun _ ↦ c) m x xHat = 0 := by
  rw [trRatio_def, sub_self, zero_div]

@[simp]
lemma trRatio_const_model {α : Type*} (f : α → ℝ) (c : ℝ) (x xHat : α) :
    trRatio f (fun _ ↦ c) x xHat = 0 := by
  rw [trRatio_def, sub_self, div_zero]

lemma trRatio_of_pred_eq_zero {α : Type*} {f m : α → ℝ} {x xHat : α}
    (hpred : m x - m xHat = 0) : trRatio f m x xHat = 0 := by
  rw [trRatio_def, hpred, div_zero]

lemma le_trRatio_iff_of_pos {α : Type*} {f m : α → ℝ} {x xHat : α} {η : ℝ}
    (hpred : 0 < m x - m xHat) :
    η ≤ trRatio f m x xHat ↔ η * (m x - m xHat) ≤ f x - f xHat := by
  rw [trRatio_def, le_div_iff₀ hpred]

lemma trRatio_lt_iff_of_pos {α : Type*} {f m : α → ℝ} {x xHat : α} {η : ℝ}
    (hpred : 0 < m x - m xHat) :
    trRatio f m x xHat < η ↔ f x - f xHat < η * (m x - m xHat) := by
  rw [trRatio_def, div_lt_iff₀ hpred]

/-- Sequence generated by the inexact-gradient trust-region algorithm on a real Hilbert space `H`
with objective `f`, sequence of local models `m k`, iterates `x k`, trial points `xHat k`,
trust-region radii `Δ k`, algorithmic parameters `p`, and model curvature constant `κ₂`. -/
structure IsInexactTRSequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (m : ℕ → H → ℝ) (x xHat : ℕ → H) (Δ : ℕ → ℝ)
    (p : InexactTRParams) (κ₂ : ℝ) : Prop where
  hΔ₀_pos : 0 < Δ 0
  hΔ₀_le : Δ 0 ≤ p.Δmax
  hstep_norm : ∀ k, ‖xHat k - x k‖ ≤ Δ k
  hcauchy : ∀ k,
    p.κfcd * ‖∇ (m k) (x k)‖ * min (‖∇ (m k) (x k)‖ / κ₂) (Δ k) ≤
      m k (x k) - m k (xHat k)
  haccept : ∀ k, p.η₁ ≤ trRatio f (m k) (x k) (xHat k) → x (k + 1) = xHat k
  hreject : ∀ k, trRatio f (m k) (x k) (xHat k) < p.η₁ → x (k + 1) = x k
  hradius_reject : ∀ k, trRatio f (m k) (x k) (xHat k) < p.η₁ →
    p.γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ p.γ₂ * Δ k
  hradius_mid : ∀ k, p.η₁ ≤ trRatio f (m k) (x k) (xHat k) →
    trRatio f (m k) (x k) (xHat k) < p.η₂ →
    p.γ₂ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ Δ k
  hradius_high : ∀ k, p.η₂ ≤ trRatio f (m k) (x k) (xHat k) →
    Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ p.Δmax

section SequenceInvariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → ℝ} {m : ℕ → H → ℝ} {x xHat : ℕ → H} {Δ : ℕ → ℝ}
variable {p : InexactTRParams} {κ₂ : ℝ}

/-- The trust-region radius remains strictly positive at every iteration. -/
theorem IsInexactTRSequence.radius_pos
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) : ∀ k : ℕ, 0 < Δ k := by
  intro k
  induction k with
  | zero => exact hseq.hΔ₀_pos
  | succ k ih =>
      by_cases h1 : trRatio f (m k) (x k) (xHat k) < p.η₁
      · exact (mul_pos p.hγ₁ ih).trans_le (hseq.hradius_reject k h1).1
      · push Not at h1
        by_cases h2 : trRatio f (m k) (x k) (xHat k) < p.η₂
        · exact (mul_pos (p.hγ₁.trans_le p.hγ₁₂) ih).trans_le (hseq.hradius_mid k h1 h2).1
        · push Not at h2
          exact ih.trans_le (hseq.hradius_high k h2).1

/-- The trust-region radius never exceeds `p.Δmax`. -/
theorem IsInexactTRSequence.radius_le_max
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) : ∀ k : ℕ, Δ k ≤ p.Δmax := by
  intro k
  induction k with
  | zero => exact hseq.hΔ₀_le
  | succ k ih =>
      have hpos : 0 < Δ k := hseq.radius_pos k
      by_cases h1 : trRatio f (m k) (x k) (xHat k) < p.η₁
      · have hle := (hseq.hradius_reject k h1).2
        have hshrink : p.γ₂ * Δ k ≤ Δ k := by nlinarith [p.hγ₂]
        exact (hle.trans hshrink).trans ih
      · push Not at h1
        by_cases h2 : trRatio f (m k) (x k) (xHat k) < p.η₂
        · exact (hseq.hradius_mid k h1 h2).2.trans ih
        · push Not at h2
          exact (hseq.hradius_high k h2).2

/-- At every iteration, the trust-region radius shrinks by at most `p.γ₁`. -/
theorem IsInexactTRSequence.radius_ge_mul
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) (k : ℕ) :
    p.γ₁ * Δ k ≤ Δ (k + 1) := by
  have hpos : 0 < Δ k := hseq.radius_pos k
  by_cases h1 : trRatio f (m k) (x k) (xHat k) < p.η₁
  · exact (hseq.hradius_reject k h1).1
  · push Not at h1
    by_cases h2 : trRatio f (m k) (x k) (xHat k) < p.η₂
    · exact (mul_le_mul_of_nonneg_right p.hγ₁₂ hpos.le).trans (hseq.hradius_mid k h1 h2).1
    · push Not at h2
      have hγ₁_lt : p.γ₁ < 1 := p.hγ₁₂.trans_lt p.hγ₂
      have hmul : p.γ₁ * Δ k ≤ Δ k := by nlinarith
      exact hmul.trans (hseq.hradius_high k h2).1

/-- Whenever `0 < κ₂`, the predicted model reduction is nonnegative at every iteration. -/
theorem IsInexactTRSequence.pred_nonneg
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) (hκ₂ : 0 < κ₂) (k : ℕ) :
    0 ≤ m k (x k) - m k (xHat k) := by
  have hmin : 0 ≤ min (‖∇ (m k) (x k)‖ / κ₂) (Δ k) :=
    le_min (div_nonneg (norm_nonneg _) hκ₂.le) (hseq.radius_pos k).le
  exact (mul_nonneg (mul_nonneg p.hκfcd.le (norm_nonneg _)) hmin).trans (hseq.hcauchy k)

/-- Whenever `0 < κ₂`, the objective sequence `k ↦ f (x k)` is antitone (nonincreasing). -/
theorem IsInexactTRSequence.obj_antitone
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) (hκ₂ : 0 < κ₂) :
    Antitone (fun k ↦ f (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hacc : p.η₁ ≤ trRatio f (m k) (x k) (xHat k)
  · have hpred_nn : 0 ≤ m k (x k) - m k (xHat k) := hseq.pred_nonneg hκ₂ k
    have hpred_pos : 0 < m k (x k) - m k (xHat k) := by
      rcases hpred_nn.eq_or_lt with h0 | hpos
      · exfalso
        have hr0 : trRatio f (m k) (x k) (xHat k) = 0 := trRatio_of_pred_eq_zero h0.symm
        linarith [p.hη₁]
      · exact hpos
    have hare : p.η₁ * (m k (x k) - m k (xHat k)) ≤ f (x k) - f (xHat k) :=
      (le_trRatio_iff_of_pos hpred_pos).mp hacc
    rw [hseq.haccept k hacc]
    nlinarith [p.hη₁]
  · push Not at hacc
    rw [hseq.hreject k hacc]

end SequenceInvariants

end InexactTRDefs

section GlobalConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma abs_ared_sub_pred_le
    {f : H → ℝ} {m : ℕ → H → ℝ} {x xHat : ℕ → H} {Δ : ℕ → ℝ}
    {p : InexactTRParams} {κ₁ κ₂ ξ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hm_c2 : ∀ k, ContDiff ℝ 2 (m k))
    (hκ₁ : 0 < κ₁) (hκ₂ : 1 < κ₂)
    (hf_hess : ∀ z : H, ‖gradHessian f z‖ ≤ κ₁)
    (hm_hess : ∀ k (z : H), ‖gradHessian (m k) z‖ ≤ κ₂ - 1)
    (hξ : 0 < ξ)
    (hgrad_err : ∀ k, ‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ ξ * min ‖∇ (m k) (x k)‖ (Δ k))
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) (k : ℕ) :
    |(f (x k) - f (xHat k)) - (m k (x k) - m k (xHat k))| ≤
      ((κ₁ + (κ₂ - 1)) / 2 + ξ) * Δ k ^ 2 := by
  set s : H := xHat k - x k
  have hxHat : x k + s = xHat k := add_sub_cancel (x k) (xHat k)
  have hs_le : ‖s‖ ≤ Δ k := hseq.hstep_norm k
  have hs_sq : ‖s‖ ^ 2 ≤ Δ k ^ 2 := by
    nlinarith [norm_nonneg s, hseq.radius_pos k]
  have hf_tay : |f (xHat k) - f (x k) - ⟪∇ f (x k), s⟫_ℝ| ≤ (κ₁ / 2) * ‖s‖ ^ 2 := by
    simpa only [hxHat] using
      abs_sub_linearApprox_le_half_mul_sq_of_norm_gradHessian_le hf_c2 hf_hess (x k) s
  have hm_tay : |m k (xHat k) - m k (x k) - ⟪∇ (m k) (x k), s⟫_ℝ| ≤
      ((κ₂ - 1) / 2) * ‖s‖ ^ 2 := by
    simpa only [hxHat] using
      abs_sub_linearApprox_le_half_mul_sq_of_norm_gradHessian_le (hm_c2 k) (hm_hess k) (x k) s
  have herr_inner : |⟪∇ (m k) (x k) - ∇ f (x k), s⟫_ℝ| ≤ ξ * Δ k ^ 2 := by
    calc |⟪∇ (m k) (x k) - ∇ f (x k), s⟫_ℝ|
        ≤ ‖∇ (m k) (x k) - ∇ f (x k)‖ * ‖s‖ := abs_real_inner_le_norm _ _
      _ ≤ (ξ * min ‖∇ (m k) (x k)‖ (Δ k)) * Δ k :=
          mul_le_mul (hgrad_err k) hs_le (norm_nonneg s)
            (mul_nonneg hξ.le (le_min (norm_nonneg _) (hseq.radius_pos k).le))
      _ ≤ (ξ * Δ k) * Δ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right ‖∇ (m k) (x k)‖ (Δ k)) hξ.le)
            (hseq.radius_pos k).le
      _ = ξ * Δ k ^ 2 := by ring
  have hdecomp :
      (f (x k) - f (xHat k)) - (m k (x k) - m k (xHat k)) =
        -(f (xHat k) - f (x k) - ⟪∇ f (x k), s⟫_ℝ) +
          (m k (xHat k) - m k (x k) - ⟪∇ (m k) (x k), s⟫_ℝ) +
          ⟪∇ (m k) (x k) - ∇ f (x k), s⟫_ℝ := by
    rw [inner_sub_left]
    ring
  rw [hdecomp]
  have htri1 := abs_add_le
    (-(f (xHat k) - f (x k) - ⟪∇ f (x k), s⟫_ℝ) +
      (m k (xHat k) - m k (x k) - ⟪∇ (m k) (x k), s⟫_ℝ))
    ⟪∇ (m k) (x k) - ∇ f (x k), s⟫_ℝ
  have htri2 := abs_add_le
    (-(f (xHat k) - f (x k) - ⟪∇ f (x k), s⟫_ℝ))
    (m k (xHat k) - m k (x k) - ⟪∇ (m k) (x k), s⟫_ℝ)
  rw [abs_neg] at htri2
  have hf_Δ : (κ₁ / 2) * ‖s‖ ^ 2 ≤ (κ₁ / 2) * Δ k ^ 2 := by nlinarith
  have hm_Δ : ((κ₂ - 1) / 2) * ‖s‖ ^ 2 ≤ ((κ₂ - 1) / 2) * Δ k ^ 2 := by nlinarith
  linarith

private lemma trRatio_ge_eta2_of_small_radius
    {f : H → ℝ} {m : ℕ → H → ℝ} {x xHat : ℕ → H} {Δ : ℕ → ℝ}
    {p : InexactTRParams} {κ₁ κ₂ ξ ε : ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hm_c2 : ∀ k, ContDiff ℝ 2 (m k))
    (hκ₁ : 0 < κ₁) (hκ₂ : 1 < κ₂)
    (hf_hess : ∀ z : H, ‖gradHessian f z‖ ≤ κ₁)
    (hm_hess : ∀ k (z : H), ‖gradHessian (m k) z‖ ≤ κ₂ - 1)
    (hξ : 0 < ξ)
    (hgrad_err : ∀ k, ‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ ξ * min ‖∇ (m k) (x k)‖ (Δ k))
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂)
    {k : ℕ} (hε : 0 < ε) (hg : ε ≤ ‖∇ (m k) (x k)‖)
    (hΔ_le : Δ k ≤ min (ε / κ₂)
      ((1 - p.η₂) * p.κfcd * ε / ((κ₁ + (κ₂ - 1)) / 2 + ξ))) :
    p.η₂ ≤ trRatio f (m k) (x k) (xHat k) := by
  set L : ℝ := (κ₁ + (κ₂ - 1)) / 2 + ξ
  have hL : 0 < L := by dsimp only [L]; linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hΔ_pos : 0 < Δ k := hseq.radius_pos k
  have hΔ_div : Δ k ≤ ‖∇ (m k) (x k)‖ / κ₂ :=
    (hΔ_le.trans (min_le_left _ _)).trans (div_le_div_of_nonneg_right hg hκ₂_pos.le)
  have hmin_eq : min (‖∇ (m k) (x k)‖ / κ₂) (Δ k) = Δ k := min_eq_right hΔ_div
  have hpred_ge : p.κfcd * ε * Δ k ≤ m k (x k) - m k (xHat k) := by
    have hc := hseq.hcauchy k
    rw [hmin_eq] at hc
    have hmul : p.κfcd * ε * Δ k ≤ p.κfcd * ‖∇ (m k) (x k)‖ * Δ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg p.hκfcd.le) hΔ_pos.le
    exact hmul.trans hc
  have hpred_pos : 0 < m k (x k) - m k (xHat k) :=
    (mul_pos (mul_pos p.hκfcd hε) hΔ_pos).trans_le hpred_ge
  have herr := abs_ared_sub_pred_le hf_c2 hm_c2 hκ₁ hκ₂ hf_hess hm_hess hξ hgrad_err hseq k
  have hΔ_L : L * Δ k ≤ (1 - p.η₂) * p.κfcd * ε := by
    have h1 : Δ k ≤ (1 - p.η₂) * p.κfcd * ε / L := hΔ_le.trans (min_le_right _ _)
    have h2 : Δ k * L ≤ (1 - p.η₂) * p.κfcd * ε := (le_div_iff₀ hL).mp h1
    linarith
  have hdiff : (m k (x k) - m k (xHat k)) - (f (x k) - f (xHat k)) ≤
      (1 - p.η₂) * (m k (x k) - m k (xHat k)) := by
    have h1 : (m k (x k) - m k (xHat k)) - (f (x k) - f (xHat k)) ≤ L * Δ k ^ 2 := by
      have habs : -((f (x k) - f (xHat k)) - (m k (x k) - m k (xHat k))) ≤
          |(f (x k) - f (xHat k)) - (m k (x k) - m k (xHat k))| := neg_le_abs _
      dsimp only [L]
      linarith
    have h2 : L * Δ k ^ 2 ≤ ((1 - p.η₂) * p.κfcd * ε) * Δ k := by
      calc L * Δ k ^ 2 = (L * Δ k) * Δ k := by ring
        _ ≤ ((1 - p.η₂) * p.κfcd * ε) * Δ k := mul_le_mul_of_nonneg_right hΔ_L hΔ_pos.le
    have h3 : ((1 - p.η₂) * p.κfcd * ε) * Δ k ≤ (1 - p.η₂) * (m k (x k) - m k (xHat k)) := by
      rw [show ((1 - p.η₂) * p.κfcd * ε) * Δ k = (1 - p.η₂) * (p.κfcd * ε * Δ k) by ring]
      exact mul_le_mul_of_nonneg_left hpred_ge (by linarith [p.hη₂])
    exact h1.trans (h2.trans h3)
  exact (le_trRatio_iff_of_pos hpred_pos).mpr (by linarith)

private lemma liminf_eq_zero_of_nonneg_of_frequently_lt {a : ℕ → ℝ}
    (hnn : ∀ k, 0 ≤ a k) (hfreq : ∀ ε > 0, ∃ᶠ k in Filter.atTop, a k < ε) :
    Filter.liminf a Filter.atTop = 0 := by
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a :=
    Filter.isBoundedUnder_of ⟨0, hnn⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop a :=
    Filter.IsCoboundedUnder.of_frequently_le (a := (1 : ℝ))
      ((hfreq 1 zero_lt_one).mono fun _ h ↦ h.le)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ h ↦ h.le) hbdd
  · exact Filter.le_liminf_of_le hcobdd (Filter.Eventually.of_forall hnn)

/-- **Global first-order convergence (frequent-small-gradient form)**:
for an inexact-gradient trust-region sequence on a real Hilbert space `H` with `C²` objective
bounded below, uniformly bounded objective and model Hessians, and asymptotic gradient error
`‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ ξ * min ‖∇ (m k) (x k)‖ (Δ k)`, both model and true gradient
norms fall below every `ε > 0` infinitely often. -/
theorem frequently_norm_grad_lt_of_inexactTR
    {f : H → ℝ} {m : ℕ → H → ℝ} {x xHat : ℕ → H} {Δ : ℕ → ℝ}
    {p : InexactTRParams} {κ₁ κ₂ ξ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_bdd : ∃ fMin : ℝ, ∀ z : H, fMin ≤ f z)
    (hm_c2 : ∀ k, ContDiff ℝ 2 (m k))
    (hκ₁ : 0 < κ₁) (hκ₂ : 1 < κ₂)
    (hf_hess : ∀ z : H, ‖gradHessian f z‖ ≤ κ₁)
    (hm_hess : ∀ k (z : H), ‖gradHessian (m k) z‖ ≤ κ₂ - 1)
    (hξ : 0 < ξ)
    (hgrad_err : ∀ k, ‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ ξ * min ‖∇ (m k) (x k)‖ (Δ k))
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) :
    ∀ ε > 0, (∃ᶠ k in Filter.atTop, ‖∇ (m k) (x k)‖ < ε) ∧
      (∃ᶠ k in Filter.atTop, ‖∇ f (x k)‖ < ε) := by
  have hmodel : ∀ ε > 0, ∃ᶠ k in Filter.atTop, ‖∇ (m k) (x k)‖ < ε := by
    intro ε hε
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    rw [Filter.eventually_atTop] at hnot
    obtain ⟨K, hK⟩ := hnot
    have hK_ge : ∀ k ≥ K, ε ≤ ‖∇ (m k) (x k)‖ := fun k hk ↦ le_of_not_gt (hK k hk)
    set L : ℝ := (κ₁ + (κ₂ - 1)) / 2 + ξ
    have hL : 0 < L := by dsimp only [L]; linarith
    have hκ₂_pos : 0 < κ₂ := by linarith
    set δ₁ : ℝ := min (ε / κ₂) ((1 - p.η₂) * p.κfcd * ε / L)
    have hδ₁_pos : 0 < δ₁ := by
      refine lt_min (div_pos hε hκ₂_pos) (div_pos ?_ hL)
      exact mul_pos (mul_pos (by linarith [p.hη₂]) p.hκfcd) hε
    set Δlow : ℝ := min (Δ K) (p.γ₁ * δ₁)
    have hΔlow_pos : 0 < Δlow := lt_min (hseq.radius_pos K) (mul_pos p.hγ₁ hδ₁_pos)
    have hΔ_ge : ∀ k ≥ K, Δlow ≤ Δ k := by
      intro k hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction n with
      | zero => rw [add_zero]; exact min_le_left (Δ K) (p.γ₁ * δ₁)
      | succ n ih =>
          have ih' : Δlow ≤ Δ (K + n) := ih (Nat.le_add_right K n)
          by_cases hsmall : Δ (K + n) ≤ δ₁
          · have hhigh : p.η₂ ≤ trRatio f (m (K + n)) (x (K + n)) (xHat (K + n)) :=
              trRatio_ge_eta2_of_small_radius hf_c2 hm_c2 hκ₁ hκ₂ hf_hess hm_hess hξ
                hgrad_err hseq hε (hK_ge (K + n) (Nat.le_add_right K n)) hsmall
            exact ih'.trans (hseq.hradius_high (K + n) hhigh).1
          · push Not at hsmall
            have hstep : p.γ₁ * Δ (K + n) ≤ Δ (K + n + 1) := hseq.radius_ge_mul (K + n)
            have hmul : p.γ₁ * δ₁ ≤ p.γ₁ * Δ (K + n) :=
              mul_le_mul_of_nonneg_left hsmall.le p.hγ₁.le
            exact (min_le_right (Δ K) (p.γ₁ * δ₁)).trans (hmul.trans hstep)
    have hinf_acc : ∀ k ≥ K, ∃ j ≥ k, p.η₁ ≤ trRatio f (m j) (x j) (xHat j) := by
      intro k hk
      by_contra hno
      push Not at hno
      have hshrink : ∀ n : ℕ, Δ (k + n) ≤ p.γ₂ ^ n * Δ k := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            have hlt : trRatio f (m (k + n)) (x (k + n)) (xHat (k + n)) < p.η₁ :=
              hno (k + n) (Nat.le_add_right k n)
            have hle := (hseq.hradius_reject (k + n) hlt).2
            have hmul := mul_le_mul_of_nonneg_left ih (p.hγ₁.trans_le p.hγ₁₂).le
            calc Δ (k + (n + 1)) = Δ (k + n + 1) := by rw [add_assoc]
              _ ≤ p.γ₂ * Δ (k + n) := hle
              _ ≤ p.γ₂ * (p.γ₂ ^ n * Δ k) := hmul
              _ = p.γ₂ ^ (n + 1) * Δ k := by ring
      have htend : Tendsto (fun n : ℕ ↦ p.γ₂ ^ n * Δ k) Filter.atTop (𝓝 (0 * Δ k)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (p.hγ₁.trans_le p.hγ₁₂).le p.hγ₂).mul_const (Δ k)
      rw [zero_mul] at htend
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hΔlow_pos)).exists
      have hge := hΔ_ge (k + n) (hk.trans (Nat.le_add_right k n))
      linarith [hshrink n]
    set c : ℝ := p.η₁ * p.κfcd * ε * min (ε / κ₂) Δlow
    have hc_pos : 0 < c :=
      mul_pos (mul_pos (mul_pos p.hη₁ p.hκfcd) hε) (lt_min (div_pos hε hκ₂_pos) hΔlow_pos)
    have hdrop : ∀ j ≥ K, p.η₁ ≤ trRatio f (m j) (x j) (xHat j) →
        f (x (j + 1)) ≤ f (x j) - c := by
      intro j hj hacc
      have hmin_ge : min (ε / κ₂) Δlow ≤ min (‖∇ (m j) (x j)‖ / κ₂) (Δ j) :=
        min_le_min (div_le_div_of_nonneg_right (hK_ge j hj) hκ₂_pos.le) (hΔ_ge j hj)
      have hpred_ge : p.κfcd * ε * min (ε / κ₂) Δlow ≤ m j (x j) - m j (xHat j) := by
        have h1 : p.κfcd * ε * min (ε / κ₂) Δlow ≤
            p.κfcd * ‖∇ (m j) (x j)‖ * min (‖∇ (m j) (x j)‖ / κ₂) (Δ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hK_ge j hj) p.hκfcd.le) hmin_ge
            (le_min (div_nonneg hε.le hκ₂_pos.le) hΔlow_pos.le)
            (mul_nonneg p.hκfcd.le (norm_nonneg _))
        exact h1.trans (hseq.hcauchy j)
      have hpred_pos : 0 < m j (x j) - m j (xHat j) :=
        (mul_pos (mul_pos p.hκfcd hε) (lt_min (div_pos hε hκ₂_pos) hΔlow_pos)).trans_le hpred_ge
      have hared := (le_trRatio_iff_of_pos hpred_pos).mp hacc
      rw [hseq.haccept j hacc]
      have hc_le : c ≤ p.η₁ * (m j (x j) - m j (xHat j)) := by
        calc c = p.η₁ * (p.κfcd * ε * min (ε / κ₂) Δlow) := by dsimp only [c]; ring
          _ ≤ p.η₁ * (m j (x j) - m j (xHat j)) := mul_le_mul_of_nonneg_left hpred_ge p.hη₁.le
      linarith
    have hanti : Antitone (fun k ↦ f (x k)) := hseq.obj_antitone hκ₂_pos
    have hiter : ∀ N : ℕ, ∃ k ≥ K, f (x k) ≤ f (x K) - (N : ℝ) * c := by
      intro N
      induction N with
      | zero => exact ⟨K, le_rfl, by simp⟩
      | succ N ih =>
          obtain ⟨k, hkK, hfk⟩ := ih
          obtain ⟨j, hjk, hjacc⟩ := hinf_acc k hkK
          refine ⟨j + 1, hkK.trans (hjk.trans (Nat.le_succ j)), ?_⟩
          have hfj : f (x j) ≤ f (x k) := hanti hjk
          have hjdrop := hdrop j (hkK.trans hjk) hjacc
          push_cast
          linarith
    obtain ⟨fMin, hfMin⟩ := hf_bdd
    obtain ⟨N, hN⟩ := exists_nat_gt ((f (x K) - fMin) / c)
    obtain ⟨k, _, hfk⟩ := hiter N
    have hNc : f (x K) - fMin < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
    linarith [hfMin (x k)]
  intro ε hε
  refine ⟨hmodel ε hε, ?_⟩
  have h1ξ : 0 < 1 + ξ := by linarith
  refine (hmodel (ε / (1 + ξ)) (div_pos hε h1ξ)).mono fun k hk ↦ ?_
  have hgrad_le : ‖∇ f (x k)‖ ≤ (1 + ξ) * ‖∇ (m k) (x k)‖ := by
    have htri : ‖∇ f (x k)‖ ≤ ‖∇ (m k) (x k)‖ + ‖∇ (m k) (x k) - ∇ f (x k)‖ := by
      calc ‖∇ f (x k)‖ = ‖∇ (m k) (x k) - (∇ (m k) (x k) - ∇ f (x k))‖ := by
            congr 1; abel
        _ ≤ ‖∇ (m k) (x k)‖ + ‖∇ (m k) (x k) - ∇ f (x k)‖ := norm_sub_le _ _
    have herr : ‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ ξ * ‖∇ (m k) (x k)‖ :=
      (hgrad_err k).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hξ.le)
    linarith
  have hlt : (1 + ξ) * ‖∇ (m k) (x k)‖ < ε := by
    have := mul_lt_mul_of_pos_left hk h1ξ
    rwa [mul_div_cancel₀ ε h1ξ.ne'] at this
  exact hgrad_le.trans_lt hlt

private theorem isCoboundedUnder_ge_of_frequently_lt {a : ℕ → ℝ}
    (hfreq : ∃ᶠ k in Filter.atTop, a k < 1) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop a := by
  refine ⟨1, fun b hb ↦ ?_⟩
  obtain ⟨k, hk1, hbk⟩ := (hfreq.and_eventually hb).exists
  exact le_of_lt (lt_of_le_of_lt hbk hk1)

/-- **Global first-order convergence (guarded `liminf = 0` form, Kouri et al. 2013, Theorem 4.3)**:
under the hypotheses of `frequently_norm_grad_lt_of_inexactTR`, both gradient-norm sequences
drop below every `ε > 0` infinitely often, are cobounded under `(· ≥ ·)` along `Filter.atTop`
(ruling out the `Real.sSup` totalization junk value for sequences diverging to `+∞`), and
satisfy `Filter.liminf (fun k ↦ ‖∇ (m k) (x k)‖) Filter.atTop = 0` and
`Filter.liminf (fun k ↦ ‖∇ f (x k)‖) Filter.atTop = 0`. -/
theorem liminf_norm_grad_eq_zero_of_inexactTR
    {f : H → ℝ} {m : ℕ → H → ℝ} {x xHat : ℕ → H} {Δ : ℕ → ℝ}
    {p : InexactTRParams} {κ₁ κ₂ ξ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_bdd : ∃ fMin : ℝ, ∀ z : H, fMin ≤ f z)
    (hm_c2 : ∀ k, ContDiff ℝ 2 (m k))
    (hκ₁ : 0 < κ₁) (hκ₂ : 1 < κ₂)
    (hf_hess : ∀ z : H, ‖gradHessian f z‖ ≤ κ₁)
    (hm_hess : ∀ k (z : H), ‖gradHessian (m k) z‖ ≤ κ₂ - 1)
    (hξ : 0 < ξ)
    (hgrad_err : ∀ k, ‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ ξ * min ‖∇ (m k) (x k)‖ (Δ k))
    (hseq : IsInexactTRSequence f m x xHat Δ p κ₂) :
    (∀ ε > 0, (∃ᶠ k in Filter.atTop, ‖∇ (m k) (x k)‖ < ε) ∧
      (∃ᶠ k in Filter.atTop, ‖∇ f (x k)‖ < ε)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖∇ (m k) (x k)‖) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖∇ f (x k)‖) ∧
    Filter.liminf (fun k ↦ ‖∇ (m k) (x k)‖) Filter.atTop = 0 ∧
      Filter.liminf (fun k ↦ ‖∇ f (x k)‖) Filter.atTop = 0 := by
  have hfreq := frequently_norm_grad_lt_of_inexactTR hf_c2 hf_bdd hm_c2 hκ₁ hκ₂
    hf_hess hm_hess hξ hgrad_err hseq
  exact ⟨hfreq,
    isCoboundedUnder_ge_of_frequently_lt (hfreq 1 zero_lt_one).1,
    isCoboundedUnder_ge_of_frequently_lt (hfreq 1 zero_lt_one).2,
    liminf_eq_zero_of_nonneg_of_frequently_lt (fun _ ↦ norm_nonneg _)
      (fun ε hε ↦ (hfreq ε hε).1),
    liminf_eq_zero_of_nonneg_of_frequently_lt (fun _ ↦ norm_nonneg _)
      (fun ε hε ↦ (hfreq ε hε).2)⟩

end GlobalConvergence

section Witness

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def witnessX0 : Vec2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ))

private lemma witnessX0_norm : ‖witnessX0‖ = 1 := by
  have hsq : ‖witnessX0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    change (3 / 5 : ℝ) * (3 / 5 : ℝ) + (4 / 5 : ℝ) * (4 / 5 : ℝ) = 1
    norm_num
  nlinarith [norm_nonneg witnessX0]

/-- **Non-degenerate strictly inexact witness on `EuclideanSpace ℝ (Fin 2)`**:
for `f w = (1 / 2) * ‖w‖ ^ 2`, starting point `x 0 = (3/5, 4/5) ≠ 0`, strictly inexact quadratic
models `m k y = quadraticModel (f (x k)) ((9 / 8) • x k) id (x k) y` (so
`∇ (m k) (x k) = (9 / 8) • x k ≠ x k = ∇ f (x k)` for every `k`), iterates
`x k = (1 / 2) ^ k • x 0`, trial points `xHat k = (1 / 2) • x k`, and constant trust-region
radius `Δ k = 2`, all hypotheses of `liminf_norm_grad_eq_zero_of_inexactTR` hold jointly and the
guarded first-order stationarity conclusions hold. -/
theorem inexactTR_quadratic_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x xHat : ℕ → EuclideanSpace ℝ (Fin 2))
      (Δ : ℕ → ℝ) (p : InexactTRParams) (κ₁ κ₂ ξ : ℝ),
      x 0 ≠ 0 ∧
      (∀ k, ∇ (m k) (x k) ≠ ∇ f (x k)) ∧
      ContDiff ℝ 2 f ∧
      (∃ fMin : ℝ, ∀ z : EuclideanSpace ℝ (Fin 2), fMin ≤ f z) ∧
      (∀ k, ContDiff ℝ 2 (m k)) ∧
      0 < κ₁ ∧ 1 < κ₂ ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ‖gradHessian f z‖ ≤ κ₁) ∧
      (∀ k (z : EuclideanSpace ℝ (Fin 2)), ‖gradHessian (m k) z‖ ≤ κ₂ - 1) ∧
      0 < ξ ∧
      (∀ k, ‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ ξ * min ‖∇ (m k) (x k)‖ (Δ k)) ∧
      IsInexactTRSequence f m x xHat Δ p κ₂ ∧
      (∀ ε > 0, (∃ᶠ k in Filter.atTop, ‖∇ (m k) (x k)‖ < ε) ∧
        (∃ᶠ k in Filter.atTop, ‖∇ f (x k)‖ < ε)) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖∇ (m k) (x k)‖) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖∇ f (x k)‖) ∧
      Filter.liminf (fun k ↦ ‖∇ (m k) (x k)‖) Filter.atTop = 0 ∧
      Filter.liminf (fun k ↦ ‖∇ f (x k)‖) Filter.atTop = 0 := by
  let f : Vec2 → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let x : ℕ → Vec2 := fun k ↦ ((1 / 2 : ℝ) ^ k) • witnessX0
  let xHat : ℕ → Vec2 := fun k ↦ (1 / 2 : ℝ) • x k
  let B : Vec2 →L[ℝ] Vec2 := ContinuousLinearMap.id ℝ Vec2
  let m : ℕ → Vec2 → ℝ := fun k y ↦
    quadraticModel (f (x k)) ((9 / 8 : ℝ) • x k) B (x k) y
  let Δ : ℕ → ℝ := fun _ ↦ 2
  let p : InexactTRParams :=
    { γ₁ := 1 / 4, γ₂ := 1 / 2, η₁ := 1 / 4, η₂ := 3 / 4, Δmax := 4, κfcd := 1 / 4
      hγ₁ := by norm_num, hγ₁₂ := by norm_num, hγ₂ := by norm_num
      hη₁ := by norm_num, hη₁₂ := by norm_num, hη₂ := by norm_num
      hΔmax := by norm_num, hκfcd := by norm_num }
  have hB_sym : (B : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := fun _ _ ↦ rfl
  have hB_norm : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound B zero_le_one fun v ↦ by
    simp [B]
  have hx_norm : ∀ k, ‖x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    simp only [x, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k),
      witnessX0_norm, mul_one]
  have hx_pos : ∀ k, 0 < ‖x k‖ := fun k ↦ by rw [hx_norm k]; positivity
  have hx_le_one : ∀ k, ‖x k‖ ≤ 1 := fun k ↦ by
    rw [hx_norm k]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hx0_ne : x 0 ≠ 0 := norm_pos_iff.mp (hx_pos 0)
  have hf_c2 : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (fun w : Vec2 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
    have hnsq : ContDiff ℝ 2 (fun w : Vec2 ↦ ‖w‖ ^ 2) :=
      (contDiff_id : ContDiff ℝ 2 (fun w : Vec2 ↦ w)).norm_sq ℝ
    exact contDiff_const.mul hnsq
  have hf_bdd : ∃ fMin : ℝ, ∀ z : Vec2, fMin ≤ f z :=
    ⟨0, fun z ↦ by dsimp only [f]; positivity⟩
  have hm_c2 : ∀ k, ContDiff ℝ 2 (m k) := fun k ↦ by
    have hsub : ContDiff ℝ 2 (fun y : Vec2 ↦ y - x k) := contDiff_id.sub contDiff_const
    have hlin : ContDiff ℝ 2 (fun y : Vec2 ↦ ⟪(9 / 8 : ℝ) • x k, y - x k⟫_ℝ) :=
      contDiff_const.inner ℝ hsub
    have hquad : ContDiff ℝ 2 (fun y : Vec2 ↦ ⟪y - x k, B (y - x k)⟫_ℝ) :=
      hsub.inner ℝ (B.contDiff.comp hsub)
    have heq : m k = fun y : Vec2 ↦
        f (x k) + ⟪(9 / 8 : ℝ) • x k, y - x k⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x k, B (y - x k)⟫_ℝ := by
      ext y; exact quadraticModel_def _ _ _ _ _
    rw [heq]
    exact (contDiff_const.add hlin).add (contDiff_const.mul hquad)
  have hf_grad : ∀ z : Vec2, ∇ f z = z := fun z ↦ (gradHessian_half_norm_sq z).1
  have hf_hess : ∀ z : Vec2, ‖gradHessian f z‖ ≤ 1 := fun z ↦ by
    rw [(gradHessian_half_norm_sq z).2]; exact hB_norm
  have hm_grad : ∀ k, ∇ (m k) (x k) = (9 / 8 : ℝ) • x k := fun k ↦ by
    have hg := gradient_quadraticModel (f (x k)) ((9 / 8 : ℝ) • x k) hB_sym (x k) (x k)
    simpa only [m, sub_self, map_zero, add_zero] using hg
  have hm_hess : ∀ k (z : Vec2), ‖gradHessian (m k) z‖ ≤ 2 - 1 := fun k z ↦ by
    have hh := gradHessian_quadraticModel (f (x k)) ((9 / 8 : ℝ) • x k) hB_sym (x k) z
    rw [show gradHessian (m k) z = B from hh]
    linarith [hB_norm]
  have hgrad_ne : ∀ k, ∇ (m k) (x k) ≠ ∇ f (x k) := fun k h ↦ by
    rw [hm_grad k, hf_grad (x k)] at h
    have hsub : (1 / 8 : ℝ) • x k = 0 := by
      have : (9 / 8 : ℝ) • x k - (1 : ℝ) • x k = 0 := by rw [one_smul, h, sub_self]
      rwa [← sub_smul, show (9 / 8 : ℝ) - 1 = 1 / 8 by norm_num] at this
    have hzero : x k = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
    exact (norm_pos_iff.mp (hx_pos k)) hzero
  have hgrad_err : ∀ k, ‖∇ (m k) (x k) - ∇ f (x k)‖ ≤ 1 * min ‖∇ (m k) (x k)‖ (Δ k) := by
    intro k
    rw [hm_grad k, hf_grad (x k), one_mul]
    have hsub : (9 / 8 : ℝ) • x k - x k = (1 / 8 : ℝ) • x k := by
      calc (9 / 8 : ℝ) • x k - x k = (9 / 8 : ℝ) • x k - (1 : ℝ) • x k := by rw [one_smul]
        _ = ((9 / 8 : ℝ) - 1) • x k := (sub_smul _ _ _).symm
        _ = (1 / 8 : ℝ) • x k := by norm_num
    rw [hsub, norm_smul (1 / 8 : ℝ), norm_smul (9 / 8 : ℝ),
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    have hmin : min ((9 / 8 : ℝ) * ‖x k‖) (Δ k) = (9 / 8 : ℝ) * ‖x k‖ :=
      min_eq_left (by dsimp only [Δ]; linarith [hx_le_one k])
    rw [hmin]
    linarith [hx_pos k]
  have hdiff_eq : ∀ k, xHat k - x k = -(1 / 2 : ℝ) • x k := fun k ↦ by
    dsimp only [xHat]
    calc (1 / 2 : ℝ) • x k - x k = (1 / 2 : ℝ) • x k - (1 : ℝ) • x k := by rw [one_smul]
      _ = ((1 / 2 : ℝ) - 1) • x k := (sub_smul _ _ _).symm
      _ = -(1 / 2 : ℝ) • x k := by norm_num
  have hpred_eq : ∀ k, m k (x k) - m k (xHat k) = (7 / 16 : ℝ) * ‖x k‖ ^ 2 := fun k ↦ by
    rw [show m k (x k) = f (x k) from quadraticModel_self _ _ _ _,
      show m k (xHat k) = f (x k) + ⟪(9 / 8 : ℝ) • x k, xHat k - x k⟫_ℝ +
        (1 / 2 : ℝ) * ⟪xHat k - x k, B (xHat k - x k)⟫_ℝ from quadraticModel_def _ _ _ _ _,
      hdiff_eq k]
    simp only [B, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq]
    ring
  have hared_eq : ∀ k, f (x k) - f (xHat k) = (3 / 8 : ℝ) * ‖x k‖ ^ 2 := fun k ↦ by
    dsimp only [f, xHat]
    rw [norm_smul (1 / 2 : ℝ), Real.norm_of_nonneg (by norm_num)]
    ring
  have hratio_eq : ∀ k, trRatio f (m k) (x k) (xHat k) = 6 / 7 := fun k ↦ by
    rw [trRatio_def, hared_eq k, hpred_eq k]
    have hne : ‖x k‖ ≠ 0 := (hx_pos k).ne'
    field_simp [hne]
    norm_num
  have hseq : IsInexactTRSequence f m x xHat Δ p 2 :=
    { hΔ₀_pos := by dsimp only [Δ]; norm_num
      hΔ₀_le := by dsimp only [Δ, p]; norm_num
      hstep_norm := fun k ↦ by
        rw [hdiff_eq k, norm_smul (-(1 / 2 : ℝ)), Real.norm_eq_abs]
        dsimp only [Δ]
        norm_num
        linarith [hx_le_one k]
      hcauchy := fun k ↦ by
        rw [hpred_eq k, hm_grad k, norm_smul (9 / 8 : ℝ), Real.norm_of_nonneg (by norm_num)]
        have hmin : min ((9 / 8 : ℝ) * ‖x k‖ / 2) (Δ k) = (9 / 8 : ℝ) * ‖x k‖ / 2 :=
          min_eq_left (by dsimp only [Δ]; linarith [hx_le_one k])
        rw [hmin]
        dsimp only [p]
        nlinarith [sq_nonneg ‖x k‖]
      haccept := fun k _ ↦ by
        dsimp only [x, xHat]
        rw [pow_succ', mul_smul]
      hreject := fun k hlt ↦ by
        rw [hratio_eq k] at hlt
        dsimp only [p] at hlt
        norm_num at hlt
      hradius_reject := fun k hlt ↦ by
        rw [hratio_eq k] at hlt
        dsimp only [p] at hlt
        norm_num at hlt
      hradius_mid := fun k _ hlt ↦ by
        rw [hratio_eq k] at hlt
        dsimp only [p] at hlt
        norm_num at hlt
      hradius_high := fun k _ ↦ by
        dsimp only [Δ, p]; norm_num }
  have hlim := liminf_norm_grad_eq_zero_of_inexactTR hf_c2 hf_bdd hm_c2
    zero_lt_one (by norm_num) hf_hess hm_hess zero_lt_one hgrad_err hseq
  exact ⟨f, m, x, xHat, Δ, p, 1, 2, 1, hx0_ne, hgrad_ne, hf_c2, hf_bdd, hm_c2,
    zero_lt_one, by norm_num, hf_hess, hm_hess, zero_lt_one, hgrad_err, hseq,
    hlim.1, hlim.2.1, hlim.2.2.1, hlim.2.2.2.1, hlim.2.2.2.2⟩

end Witness

end Optimization
