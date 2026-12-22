module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fréchet Smoothness and Descent Bounds on Real Normed Spaces

Coordinate-free theory of `L`-smoothness (`Optimization.IsLSmoothOn`) for real-valued functions on
arbitrary real normed and Banach spaces, formulated directly via the operator norm on the continuous
dual `E →L[ℝ] ℝ`:

- Core predicate `Optimization.IsLSmoothOn` (`∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤
  L * ‖x - y‖`), definitional equation `Optimization.isLSmoothOn_def`, and `@[simp, grind =]`
  characterization `Optimization.isLSmoothOn_iff`.
- Structural closure and invariance properties: parameter monotonicity
  (`Optimization.IsLSmoothOn.mono`), domain restriction (`Optimization.IsLSmoothOn.subset`),
  addition (`Optimization.IsLSmoothOn.add`), subtraction (`Optimization.IsLSmoothOn.sub`),
  nonnegative scalar multiplication (`Optimization.IsLSmoothOn.smul_of_nonneg`), negation
  (`Optimization.IsLSmoothOn.neg`), additive constants (`Optimization.IsLSmoothOn.add_const`),
  finite sums (`Optimization.IsLSmoothOn.sum`), invariance under linear isometry
  equivalences (`Optimization.IsLSmoothOn.comp_linearIsometryEquiv`,
  `Optimization.isLSmoothOn_comp_linearIsometryEquiv_iff`), and `LipschitzOnWith` / `ContinuousOn`
  regularity of `fderiv ℝ f` (`Optimization.IsLSmoothOn.lipschitzOnWith_fderiv`,
  `Optimization.IsLSmoothOn.continuousOn_fderiv`).
- First-order convex mean-value bounds in operator-norm
  (`Optimization.norm_sub_le_of_norm_fderiv_le`) and directional-derivative
  (`Optimization.norm_sub_le_of_directional_fderiv_le`) forms.
- Second-order convex smoothness criteria from second Fréchet derivative bounds
  (`Optimization.isLSmoothOn_of_norm_fderiv_two_le`,
  `Optimization.isLSmoothOn_of_directional_hessian_le`, `Optimization.isLSmoothOn_of_contDiff_two`).
- Banach-space quadratic descent inequality
  (`Optimization.sub_le_fderiv_add_half_sq_of_isLSmoothOn`), two-sided Taylor quadratic sandwich
  (`Optimization.abs_sub_sub_fderiv_le_of_isLSmoothOn`), and steepest-descent step decrease bounds
  (`Optimization.steepestDescent_step_le_of_isLSmoothOn`,
  `Optimization.optimal_steepestDescent_step_le_of_isLSmoothOn`).
- Nontrivial sharpness witnesses: the inner-product quadratic `x ↦ (1 / 2) * ‖x‖ ^ 2` is
  `1`-smooth on `Set.univ` (`Optimization.isLSmoothOn_half_norm_sq`) and fails `L`-smoothness on
  any nontrivial inner product space for `L < 1`
  (`Optimization.not_isLSmoothOn_half_norm_sq_of_lt_one`), while the scalar cubic `x ↦ x ^ 3` is
  `(6 * R)`-smooth on `Set.Icc (-R) R` for `0 ≤ R` (`Optimization.isLSmoothOn_cube_Icc`) and fails
  global `L`-smoothness on `Set.univ` for every `L : ℝ`
  (`Optimization.not_isLSmoothOn_cube_univ`).

## Main declarations

- **Core predicate & structural lemmas**: `Optimization.IsLSmoothOn`,
  `Optimization.isLSmoothOn_def`, `Optimization.isLSmoothOn_iff`,
  `Optimization.IsLSmoothOn.mono`, `Optimization.IsLSmoothOn.subset`,
  `Optimization.IsLSmoothOn.add`, `Optimization.IsLSmoothOn.sub`,
  `Optimization.IsLSmoothOn.smul_of_nonneg`, `Optimization.IsLSmoothOn.neg`,
  `Optimization.IsLSmoothOn.add_const`, `Optimization.IsLSmoothOn.sum`,
  `Optimization.IsLSmoothOn.comp_linearIsometryEquiv`,
  `Optimization.isLSmoothOn_comp_linearIsometryEquiv_iff`,
  `Optimization.IsLSmoothOn.lipschitzOnWith_fderiv`,
  `Optimization.IsLSmoothOn.continuousOn_fderiv`.
- **First-order convex mean-value bounds**: `Optimization.norm_sub_le_of_norm_fderiv_le`,
  `Optimization.norm_sub_le_of_directional_fderiv_le`.
- **Second-order convex smoothness bounds**: `Optimization.isLSmoothOn_of_norm_fderiv_two_le`,
  `Optimization.isLSmoothOn_of_directional_hessian_le`,
  `Optimization.isLSmoothOn_of_contDiff_two`.
- **Quadratic descent & steepest-descent bounds**:
  `Optimization.sub_le_fderiv_add_half_sq_of_isLSmoothOn`,
  `Optimization.abs_sub_sub_fderiv_le_of_isLSmoothOn`,
  `Optimization.steepestDescent_step_le_of_isLSmoothOn`,
  `Optimization.optimal_steepestDescent_step_le_of_isLSmoothOn`.
- **Nontrivial sharpness witnesses**: `Optimization.isLSmoothOn_half_norm_sq`,
  `Optimization.not_isLSmoothOn_half_norm_sq_of_lt_one`, `Optimization.isLSmoothOn_cube_Icc`,
  `Optimization.not_isLSmoothOn_cube_univ`.

## References

* Ruihan Xu, Jiajin Li, Yiping Lu, *On the Width Scaling of Neural Optimizers Under Matrix
  Operator Norms I: Row/Column Normalization and Hyperparameter Transfer*, arXiv:2603.09952
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Optimization

/-! ### Core predicate and structural closure properties -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` on a real normed space is `L`-smooth on `s : Set E` if its Fréchet
derivative `fderiv ℝ f` is `L`-Lipschitz on `s` in the dual operator norm, i.e.,
`‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖` for all `x, y ∈ s`. -/
def IsLSmoothOn (s : Set E) (L : ℝ) (f : E → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖

/-- Definitional equation for `Optimization.IsLSmoothOn`. -/
theorem isLSmoothOn_def (s : Set E) (L : ℝ) (f : E → ℝ) :
    IsLSmoothOn s L f =
      (∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) := rfl

/-- Characterization of `Optimization.IsLSmoothOn` via operator-norm bounds on Fréchet derivative
differences. -/
@[simp, grind =]
theorem isLSmoothOn_iff {s : Set E} {L : ℝ} {f : E → ℝ} :
    IsLSmoothOn s L f ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Monotonicity of `IsLSmoothOn` in the smoothness constant `L₁ ≤ L₂`. -/
theorem IsLSmoothOn.mono {s : Set E} {L₁ L₂ : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L₁ f) (hL : L₁ ≤ L₂) : IsLSmoothOn s L₂ f :=
  fun x hx y hy ↦ (hf x hx y hy).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Restriction of `IsLSmoothOn` to a subset `t ⊆ s`. -/
theorem IsLSmoothOn.subset {s t : Set E} {L : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L f) (hts : t ⊆ s) : IsLSmoothOn t L f :=
  fun x hx y hy ↦ hf x (hts hx) y (hts hy)

/-- Adding two differentiable smooth functions on `s` adds their smoothness constants. -/
theorem IsLSmoothOn.add {s : Set E} {L₁ L₂ : ℝ} {f g : E → ℝ}
    (hf : IsLSmoothOn s L₁ f) (hg : IsLSmoothOn s L₂ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g) :
    IsLSmoothOn s (L₁ + L₂) (f + g) := by
  intro x hx y hy
  rw [fderiv_add (hf_diff x) (hg_diff x), fderiv_add (hf_diff y) (hg_diff y)]
  have hsplit :
      (fderiv ℝ f x + fderiv ℝ g x) - (fderiv ℝ f y + fderiv ℝ g y) =
        (fderiv ℝ f x - fderiv ℝ f y) + (fderiv ℝ g x - fderiv ℝ g y) := by
    abel
  rw [hsplit]
  calc
    ‖(fderiv ℝ f x - fderiv ℝ f y) + (fderiv ℝ g x - fderiv ℝ g y)‖
        ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ + ‖fderiv ℝ g x - fderiv ℝ g y‖ := norm_add_le _ _
    _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ := add_le_add (hf x hx y hy) (hg x hx y hy)
    _ = (L₁ + L₂) * ‖x - y‖ := by ring

/-- Scaling an `L`-smooth function by a nonnegative scalar `c ≥ 0` scales the smoothness
constant by `c`. -/
theorem IsLSmoothOn.smul_of_nonneg {s : Set E} {L c : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L f) (hc : 0 ≤ c) : IsLSmoothOn s (c * L) (c • f) := by
  intro x hx y hy
  have hsmul : ∀ u : E, fderiv ℝ (c • f) u = c • fderiv ℝ f u := fun u ↦ by
    rw [← fderivWithin_univ]
    exact (fderivWithin_const_smul_field (𝕜 := ℝ) c uniqueDiffWithinAt_univ).trans
      (by rw [fderivWithin_univ])
  rw [hsmul x, hsmul y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x hx y hy) hc

/-- Negating an `L`-smooth function preserves `L`-smoothness. -/
theorem IsLSmoothOn.neg {s : Set E} {L : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L f) : IsLSmoothOn s L (-f) := by
  intro x hx y hy
  rw [fderiv_neg, fderiv_neg, neg_sub_neg, norm_sub_rev]
  exact hf x hx y hy

/-- Subtracting two differentiable smooth functions on `s` adds their smoothness constants. -/
theorem IsLSmoothOn.sub {s : Set E} {L₁ L₂ : ℝ} {f g : E → ℝ}
    (hf : IsLSmoothOn s L₁ f) (hg : IsLSmoothOn s L₂ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g) :
    IsLSmoothOn s (L₁ + L₂) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg hf_diff hg_diff.neg

/-- Adding a constant preserves `L`-smoothness. -/
theorem IsLSmoothOn.add_const {s : Set E} {L : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L f) (c : ℝ) : IsLSmoothOn s L (fun x ↦ f x + c) := by
  intro x hx y hy
  simpa only [fderiv_add_const] using hf x hx y hy

/-- Finite sums of differentiable smooth functions on `s` are smooth with the sum of constants. -/
theorem IsLSmoothOn.sum {ι : Type*} (t : Finset ι) {s : Set E} {L : ι → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, IsLSmoothOn s (L i) (f i))
    (hf_diff : ∀ i ∈ t, Differentiable ℝ (f i)) :
    IsLSmoothOn s (∑ i ∈ t, L i) (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x _ y _
    simp
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [Finset.sum_insert ha, hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_diff i (Finset.mem_insert_of_mem hi)))
      (hf_diff a (Finset.mem_insert_self a t))
      (Differentiable.fun_sum fun i hi ↦ hf_diff i (Finset.mem_insert_of_mem hi))

/-- Precomposing an `L`-smooth function with a linear isometry equivalence `e : F ≃ₗᵢ[ℝ] E`
preserves `L`-smoothness on the preimage `e ⁻¹' s`. -/
theorem IsLSmoothOn.comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} {L : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L f) (e : F ≃ₗᵢ[ℝ] E) :
    IsLSmoothOn (e ⁻¹' s) L (f ∘ e) := by
  intro x hx y hy
  have hcomp : ∀ u : F, fderiv ℝ (f ∘ e) u = (fderiv ℝ f (e u)).comp (e : F →L[ℝ] E) :=
    fun _ ↦ e.toContinuousLinearEquiv.comp_right_fderiv
  rw [hcomp x, hcomp y, ← ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, ← e.norm_map (x - y), map_sub]
  exact hf (e x) hx (e y) hy

/-- Equivalence characterization of `IsLSmoothOn` under precomposition with a linear isometry
equivalence. -/
theorem isLSmoothOn_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} {L : ℝ} {f : E → ℝ} (e : F ≃ₗᵢ[ℝ] E) :
    IsLSmoothOn (e ⁻¹' s) L (f ∘ e) ↔ IsLSmoothOn s L f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearIsometryEquiv e⟩
  have h' := h.comp_linearIsometryEquiv e.symm
  have hpre : e.symm ⁻¹' (e ⁻¹' s) = s := by
    ext x
    simp
  have hfun : (f ∘ e) ∘ e.symm = f := by
    ext x
    simp
  rwa [hpre, hfun] at h'

/-- If `f` is `L`-smooth on `s` with `0 ≤ L`, then `fderiv ℝ f` is `Real.toNNReal L`-Lipschitz
on `s`. -/
theorem IsLSmoothOn.lipschitzOnWith_fderiv {s : Set E} {L : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L f) (hL : 0 ≤ L) :
    LipschitzOnWith (Real.toNNReal L) (fderiv ℝ f) s := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  simpa [Real.coe_toNNReal L hL] using hf x hx y hy

/-- If `f` is `L`-smooth on `s`, then `fderiv ℝ f` is continuous on `s`. -/
theorem IsLSmoothOn.continuousOn_fderiv {s : Set E} {L : ℝ} {f : E → ℝ}
    (hf : IsLSmoothOn s L f) : ContinuousOn (fderiv ℝ f) s :=
  ((hf.mono (le_max_left L 0)).lipschitzOnWith_fderiv (le_max_right L 0)).continuousOn

/-! ### First-order and second-order convex bounds -/

private lemma opNorm_le_of_unit_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {M : ℝ} (hM0 : 0 ≤ M) (hT : ∀ h : E, ‖h‖ ≤ 1 → ‖T h‖ ≤ M) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM0 fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have hTv := hT (‖v‖⁻¹ • v) hunit
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
      inv_mul_le_iff₀ hv_pos] at hTv
    simpa [mul_comm] using hTv

/-- First-order convex mean-value bound: if `s` is convex, `f` is Fréchet differentiable, and
`‖fderiv ℝ f z‖ ≤ M` for all `z ∈ s`, then `|f x - f y| ≤ M * ‖x - y‖` for all `x, y ∈ s`. -/
theorem norm_sub_le_of_norm_fderiv_le {s : Set E} {M : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f)
    (hM : ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ M) :
    ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖ := by
  intro x hx y hy
  simpa only [Real.norm_eq_abs, norm_sub_rev x y] using
    hs.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z) hM hy hx

/-- Directional-derivative convex mean-value bound: if `s` is convex, `f` is Fréchet
differentiable, and `|fderiv ℝ f z h| ≤ M` for all `z ∈ s` and `‖h‖ ≤ 1`, then
`|f x - f y| ≤ M * ‖x - y‖` for all `x, y ∈ s`. -/
theorem norm_sub_le_of_directional_fderiv_le {s : Set E} {M : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f)
    (hM : ∀ z ∈ s, ∀ h : E, ‖h‖ ≤ 1 → |fderiv ℝ f z h| ≤ M) :
    ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖ := by
  intro x hx y hy
  have hM0 : 0 ≤ M := by simpa using hM x hx 0 (by norm_num)
  refine norm_sub_le_of_norm_fderiv_le hs hf (fun z hz ↦ ?_) x hx y hy
  exact opNorm_le_of_unit_apply_le (fderiv ℝ f z) hM0 fun h hh ↦ by
    simpa only [Real.norm_eq_abs] using hM z hz h hh

/-- Second-order convex smoothness bound: if `s` is convex, `fderiv ℝ f` is Fréchet
differentiable, and `‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L` for all `z ∈ s`, then
`IsLSmoothOn s L f`. -/
theorem isLSmoothOn_of_norm_fderiv_two_le {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf' : Differentiable ℝ (fderiv ℝ f))
    (hL : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L) :
    IsLSmoothOn s L f := by
  intro x hx y hy
  simpa only [norm_sub_rev x y] using
    hs.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf' z) hL hy hx

/-- Directional-Hessian convex smoothness bound: if `s` is convex, `fderiv ℝ f` is Fréchet
differentiable, and `|fderiv ℝ (fderiv ℝ f) z h k| ≤ L` for all `z ∈ s` and `‖h‖, ‖k‖ ≤ 1`,
then `IsLSmoothOn s L f`. -/
theorem isLSmoothOn_of_directional_hessian_le {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf' : Differentiable ℝ (fderiv ℝ f))
    (hL : ∀ z ∈ s, ∀ h k : E, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → |fderiv ℝ (fderiv ℝ f) z h k| ≤ L) :
    IsLSmoothOn s L f := by
  intro x hx y hy
  have hL0 : 0 ≤ L := by simpa using hL x hx 0 0 (by norm_num) (by norm_num)
  refine isLSmoothOn_of_norm_fderiv_two_le hs hf' (fun z hz ↦ ?_) x hx y hy
  refine opNorm_le_of_unit_apply_le (fderiv ℝ (fderiv ℝ f) z) hL0 fun h hh ↦ ?_
  exact opNorm_le_of_unit_apply_le (fderiv ℝ (fderiv ℝ f) z h) hL0 fun k hk ↦ by
    simpa only [Real.norm_eq_abs] using hL z hz h k hh hk

/-- Second-order `C^2` convex smoothness bound: if `s` is convex, `ContDiff ℝ 2 f`, and
`‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L` for all `z ∈ s`, then `IsLSmoothOn s L f`. -/
theorem isLSmoothOn_of_contDiff_two {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : ContDiff ℝ 2 f)
    (hL : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L) :
    IsLSmoothOn s L f :=
  isLSmoothOn_of_norm_fderiv_two_le hs
    (((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2.differentiable one_ne_zero) hL

/-! ### Banach-space quadratic descent and steepest-descent bounds -/

/-- **Banach-space quadratic descent inequality (Descent Lemma)**: if `s` is convex, `f` is
Fréchet differentiable, and `IsLSmoothOn s L f`, then for all `x, y ∈ s`,
`f y ≤ f x + fderiv ℝ f x (y - x) + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem sub_le_fderiv_add_half_sq_of_isLSmoothOn {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f) (hL : IsLSmoothOn s L f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + fderiv ℝ f x (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * fderiv ℝ f x (y - x) + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg := hs.mapsTo_lineMap hx hy
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ f (AffineMap.lineMap (k := ℝ) x y t) (y - x)) t := fun t _ ↦
    (hf _).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (fderiv ℝ f x (y - x) + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const (fderiv ℝ f x (y - x))
    rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
      (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      fderiv ℝ f (AffineMap.lineMap (k := ℝ) x y t) (y - x) ≤
        fderiv ℝ f x (y - x) + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hdiff_le :
        (fderiv ℝ f (AffineMap.lineMap (k := ℝ) x y t) - fderiv ℝ f x) (y - x) ≤
          ‖fderiv ℝ f (AffineMap.lineMap (k := ℝ) x y t) - fderiv ℝ f x‖ * ‖y - x‖ :=
      (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ _)
    have hlip := hL (AffineMap.lineMap (k := ℝ) x y t) (hseg (Set.Ico_subset_Icc_self ht)) x hx
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))
    rw [sub_apply] at hdiff_le
    nlinarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (Set.right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + fderiv ℝ f x (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by simp [B]; ring
  linarith

/-- Two-sided quadratic Taylor sandwich for an `L`-smooth function on a convex set `s`. -/
theorem abs_sub_sub_fderiv_le_of_isLSmoothOn {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f) (hL : IsLSmoothOn s L f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  refine abs_le.2 ⟨?_, by linarith [sub_le_fderiv_add_half_sq_of_isLSmoothOn hs hf hL hx hy]⟩
  have hneg := sub_le_fderiv_add_half_sq_of_isLSmoothOn hs hf.neg hL.neg hx hy
  simp only [Pi.neg_apply, fderiv_neg, neg_apply] at hneg
  linarith

/-- Steepest-descent decrease bound along a unit-ball direction `d` satisfying
`fderiv ℝ f x d = -‖fderiv ℝ f x‖` on a convex set `s` for an `L`-smooth function (`0 ≤ L`). -/
theorem steepestDescent_step_le_of_isLSmoothOn {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f) (hL0 : 0 ≤ L) (hL : IsLSmoothOn s L f)
    {x d : E} {η : ℝ} (hx : x ∈ s) (hx_step : x + η • d ∈ s) (hη : 0 ≤ η)
    (hd_norm : ‖d‖ ≤ 1) (hd_dir : fderiv ℝ f x d = -‖fderiv ℝ f x‖) :
    f (x + η • d) ≤ f x - η * ‖fderiv ℝ f x‖ + (L / 2) * η ^ 2 := by
  have hdesc := sub_le_fderiv_add_half_sq_of_isLSmoothOn hs hf hL hx hx_step
  have hsub : (x + η • d) - x = η • d := add_sub_cancel_left x (η • d)
  rw [hsub, map_smul, smul_eq_mul, hd_dir, norm_smul, Real.norm_of_nonneg hη] at hdesc
  have hnorm_sq : (η * ‖d‖) ^ 2 ≤ η ^ 2 := by
    have h1 : η * ‖d‖ ≤ η := by simpa using mul_le_mul_of_nonneg_left hd_norm hη
    exact sq_le_sq' (by nlinarith [norm_nonneg d]) h1
  have hquad : (L / 2) * (η * ‖d‖) ^ 2 ≤ (L / 2) * η ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hL0 zero_le_two)
  linarith

/-- Optimal steepest-descent stepsize bound at `η = ‖fderiv ℝ f x‖ / L` (`0 < L`) along a
unit-ball direction `d` satisfying `fderiv ℝ f x d = -‖fderiv ℝ f x‖`. -/
theorem optimal_steepestDescent_step_le_of_isLSmoothOn {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f) (hL : 0 < L) (hLs : IsLSmoothOn s L f)
    {x d : E} (hx : x ∈ s) (hx_step : x + (‖fderiv ℝ f x‖ / L) • d ∈ s)
    (hd_norm : ‖d‖ ≤ 1) (hd_dir : fderiv ℝ f x d = -‖fderiv ℝ f x‖) :
    f (x + (‖fderiv ℝ f x‖ / L) • d) ≤ f x - ‖fderiv ℝ f x‖ ^ 2 / (2 * L) := by
  have hη : 0 ≤ ‖fderiv ℝ f x‖ / L := div_nonneg (norm_nonneg _) hL.le
  have hstep := steepestDescent_step_le_of_isLSmoothOn hs hf hL.le hLs hx hx_step hη
    hd_norm hd_dir
  have halg : f x - (‖fderiv ℝ f x‖ / L) * ‖fderiv ℝ f x‖ +
      (L / 2) * (‖fderiv ℝ f x‖ / L) ^ 2 = f x - ‖fderiv ℝ f x‖ ^ 2 / (2 * L) := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
    ring
  linarith

end NormedSpace

/-! ### Nontrivial sharpness witnesses -/

section Witnesses

open scoped RealInnerProductSpace

private lemma fderiv_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) :
    fderiv ℝ (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = innerSL ℝ x := by
  have hd : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)
  refine hd.fderiv.trans ?_
  ext v
  simp [nsmul_eq_mul]

/-- On any real inner product space `H`, the quadratic potential `x ↦ (1 / 2) * ‖x‖ ^ 2` is
`1`-smooth on `Set.univ`. -/
theorem isLSmoothOn_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsLSmoothOn (Set.univ : Set H) 1 (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro x _ y _
  rw [fderiv_half_norm_sq x, fderiv_half_norm_sq y, ← map_sub, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (x - y)) fun v ↦ by
    simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm (x - y) v

/-- Sharpness witness: on any nontrivial real inner product space `H`, `x ↦ (1 / 2) * ‖x‖ ^ 2`
is not `L`-smooth on `Set.univ` for any `L < 1`. -/
theorem not_isLSmoothOn_half_norm_sq_of_lt_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {L : ℝ} (hL : L < 1) :
    ¬ IsLSmoothOn (Set.univ : Set H) L (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u : H := ‖v‖⁻¹ • v
  have hun : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
  have hlip := h u (Set.mem_univ u) 0 (Set.mem_univ 0)
  rw [fderiv_half_norm_sq u, fderiv_half_norm_sq 0, map_zero, sub_zero, sub_zero, hun,
    mul_one] at hlip
  have heval : (1 : ℝ) ≤ ‖innerSL ℝ u‖ := by
    have hle := (innerSL ℝ u).le_opNorm u
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hun, one_pow, mul_one,
      Real.norm_of_nonneg zero_le_one] at hle
    exact hle
  linarith

private lemma fderiv_cube (x : ℝ) :
    fderiv ℝ (fun t : ℝ ↦ t ^ 3) x = (3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  refine hd.hasFDerivAt.fderiv.trans ?_
  ext
  simp

/-- For `0 ≤ R`, the scalar cubic `x ↦ x ^ 3` is `(6 * R)`-smooth on `Set.Icc (-R) R`. -/
theorem isLSmoothOn_cube_Icc {R : ℝ} (hR : 0 ≤ R) :
    IsLSmoothOn (Set.Icc (-R) R) (6 * R) (fun x : ℝ ↦ x ^ 3) := by
  have hf_eq : fderiv ℝ (fun t : ℝ ↦ t ^ 3) =
      fun x : ℝ ↦ (3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ :=
    funext fderiv_cube
  have hf_diff : Differentiable ℝ (fderiv ℝ (fun t : ℝ ↦ t ^ 3)) := by
    rw [hf_eq]
    fun_prop
  refine isLSmoothOn_of_norm_fderiv_two_le (convex_Icc (-R) R) hf_diff fun z hz ↦ ?_
  have hz_abs : |z| ≤ R := abs_le.2 hz
  have hd2 : HasDerivAt (fun x : ℝ ↦ (3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ)
      ((6 * z) • ContinuousLinearMap.id ℝ ℝ) z := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * z) z := by
      have hsq := (hasDerivAt_pow 2 z).const_mul 3
      convert hsq using 1
      ring
    exact hpoly.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hf2 : fderiv ℝ (fderiv ℝ (fun t : ℝ ↦ t ^ 3)) z =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((6 * z) • ContinuousLinearMap.id ℝ ℝ) := by
    rw [hf_eq]
    exact hd2.hasFDerivAt.fderiv
  rw [hf2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Real.norm_eq_abs]
  calc
    ‖v • ((6 * z) • ContinuousLinearMap.id ℝ ℝ)‖
        = |v| * ‖(6 * z) • ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
    _ = |v| * (|6 * z| * ‖ContinuousLinearMap.id ℝ ℝ‖) := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |v| * (|6 * z| * 1) := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
    _ = (6 * |z|) * |v| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        ring
    _ ≤ (6 * R) * |v| := by
        gcongr

/-- Global sharpness witness: the scalar cubic `x ↦ x ^ 3` is not `L`-smooth on `Set.univ` for
any `L : ℝ`. -/
theorem not_isLSmoothOn_cube_univ (L : ℝ) :
    ¬ IsLSmoothOn (Set.univ : Set ℝ) L (fun x : ℝ ↦ x ^ 3) := by
  intro h
  let x : ℝ := max L 0 + 1
  have hx_pos : 0 < x := by positivity
  have hlip := h x (Set.mem_univ x) 0 (Set.mem_univ 0)
  rw [fderiv_cube x, fderiv_cube 0] at hlip
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_smul,
    sub_zero, Real.norm_of_nonneg hx_pos.le] at hlip
  have heval : 3 * x ^ 2 ≤ ‖(3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ‖ := by
    have hle := ((3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ).le_opNorm (1 : ℝ)
    simpa [smul_eq_mul, abs_of_pos (by positivity : 0 < 3 * x ^ 2)] using hle
  have hmul : 3 * x ^ 2 ≤ L * x := heval.trans hlip
  have hlin : 3 * x ≤ L := by nlinarith
  linarith [le_max_left L 0]

end Witnesses

end Optimization

