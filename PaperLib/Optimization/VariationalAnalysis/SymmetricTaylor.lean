/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.SymmetricSubdifferential

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient

/-!
# $C^{1,1}$ Calculus, Second-Order Symmetric Subdifferentials, and Nonsmooth Taylor's Formula

This module develops Huy–Tuyen's second-order symmetric subdifferential and nonsmooth second-order
Taylor calculus for $C^{1,1}$ functions on real Hilbert and Euclidean spaces:

1. **Class $C^{1,1}$**: `IsC11On`, `IsC11`, algebraic closure under negation, addition,
   subtraction, real scalar multiplication, and embedding of $C^2$ functions
   (`IsC11On.of_contDiffOn`).
2. **Second-order symmetric subdifferential & directional support**:
   `secondOrderSymmetricSubdiff`, right and left scalar homogeneity, nonemptiness, compactness,
   local boundedness, sequential graph closedness (`mem_secondOrderSymmetricSubdiff_of_tendsto`),
   $C^2$ Hessian collapse onto `TauCeti.hessianOperator`, and `secondOrderSymmMax` with its
   coincidence with `TauCeti.clarkeDirDeriv`
   (`clarkeDirDeriv_inner_gradient_eq_secondOrderSymmMax`).
3. **Nonsmooth second-order Taylor's formula & parabolic limit**:
   `IsC11On.exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor`,
   `IsC11.exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor`,
   `IsC11On.exists_subseq_tendsto_parabolic_secondOrderSymmetricSubdiff`, and
   `IsC11On.eventually_lt_of_parabolic_lt_zero`.
4. **$C^{1,1} \setminus C^2$ and nonconvex witnesses**:
   `asymQuad` (`t ↦ (max 0 t)^2 + (1/2)(max 0 (-t))^2`), `saddleC11`, and exact strict-inclusion
   theorems for `saddleCusp`.

## Main declarations

- `VariationalAnalysis.IsC11On`, `VariationalAnalysis.IsC11`,
  `VariationalAnalysis.secondOrderSymmetricSubdiff`, `VariationalAnalysis.secondOrderSymmMax`,
  `VariationalAnalysis.secondOrderSymmetricSubdiff_smul_right`,
  `VariationalAnalysis.secondOrderSymmetricSubdiff_smul_left`,
  `VariationalAnalysis.nonempty_secondOrderSymmetricSubdiff`,
  `VariationalAnalysis.isCompact_secondOrderSymmetricSubdiff`,
  `VariationalAnalysis.mem_secondOrderSymmetricSubdiff_of_tendsto`,
  `VariationalAnalysis.secondOrderSymmetricSubdiff_eq_singleton_hessianOperator_of_contDiffAt`,
  `VariationalAnalysis.clarkeDirDeriv_inner_gradient_eq_secondOrderSymmMax`.
- `VariationalAnalysis.IsC11On.exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor`,
  `VariationalAnalysis.IsC11.exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor`,
  `VariationalAnalysis.IsC11On.exists_subseq_tendsto_parabolic_secondOrderSymmetricSubdiff`,
  `VariationalAnalysis.IsC11On.eventually_lt_of_parabolic_lt_zero`.
- `VariationalAnalysis.asymQuad`, `VariationalAnalysis.isC11_asymQuad`,
  `VariationalAnalysis.saddleC11`.

## References

* Nguyen Quang Huy, Do Sang Kim, Nguyen Van Tuyen, *Strong Second-Order Karush--Kuhn--Tucker
  Optimality Conditions for Vector Optimization*, arXiv:1612.00142 (2016) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma locallyLipschitzOn_continuousAt {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {D : Set E} {f : E → F} (hD : IsOpen D) (hf : LocallyLipschitzOn D f)
    {x : E} (hx : x ∈ D) : ContinuousAt f x := by
  obtain ⟨_, U, hU, hlip⟩ := hf hx
  rw [hD.nhdsWithin_eq hx] at hU
  exact hlip.continuousOn.continuousAt hU

private lemma hasFDerivAt_gradient_of_differentiableAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {x : H}
    (hφ : DifferentiableAt ℝ φ x) : HasFDerivAt φ (innerSL ℝ (gradient φ x)) x := by
  have h := hφ.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at h; exact h

private lemma hasDerivAt_posPartSq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by simp [max_eq_left hs.le])
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, mul_zero,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max 0 h))]
    have hm : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    rw [sq]; exact (mul_le_mul hm hm (le_max_left _ _) (abs_nonneg h)).trans
      (mul_le_mul_of_nonneg_right hh.le (abs_nonneg h))
  · simpa [max_eq_right ht.le] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by simp [max_eq_right hs.le])

/-! ### Part 1: $C^{1,1}(D)$ Class and Second-Order Symmetric Subdifferential -/

section C11AndSecondOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-valued function `φ : H → ℝ` belongs to `C^{1,1}(D)` (`IsC11On D φ`) if `D` is open,
`φ` is Fréchet differentiable on `D`, and `gradient φ` is locally Lipschitz on `D`. -/
def IsC11On [CompleteSpace H] (D : Set H) (φ : H → ℝ) : Prop :=
  IsOpen D ∧ DifferentiableOn ℝ φ D ∧ LocallyLipschitzOn D (gradient φ)

/-- Definitional unfolding of `VariationalAnalysis.IsC11On`. -/
theorem isC11On_def [CompleteSpace H] (D : Set H) (φ : H → ℝ) :
    IsC11On D φ ↔ IsOpen D ∧ DifferentiableOn ℝ φ D ∧ LocallyLipschitzOn D (gradient φ) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsC11On`. -/
theorem isC11On_iff [CompleteSpace H] {D : Set H} {φ : H → ℝ} :
    IsC11On D φ ↔ IsOpen D ∧ DifferentiableOn ℝ φ D ∧ LocallyLipschitzOn D (gradient φ) := Iff.rfl

/-- A real-valued function `φ : H → ℝ` belongs to `C^{1,1}(H)` (`IsC11 φ`) if `φ` is everywhere
Fréchet differentiable and `gradient φ` is locally Lipschitz everywhere. -/
def IsC11 [CompleteSpace H] (φ : H → ℝ) : Prop :=
  Differentiable ℝ φ ∧ LocallyLipschitz (gradient φ)

/-- Definitional unfolding of `VariationalAnalysis.IsC11`. -/
theorem isC11_def [CompleteSpace H] (φ : H → ℝ) :
    IsC11 φ ↔ Differentiable ℝ φ ∧ LocallyLipschitz (gradient φ) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsC11`. -/
theorem isC11_iff [CompleteSpace H] {φ : H → ℝ} :
    IsC11 φ ↔ Differentiable ℝ φ ∧ LocallyLipschitz (gradient φ) := Iff.rfl

section C11AlgebraComplete

variable [CompleteSpace H]

/-- Global `IsC11 φ` is equivalent to `IsC11On Set.univ φ`. -/
theorem isC11_iff_isC11On_univ {φ : H → ℝ} : IsC11 φ ↔ IsC11On Set.univ φ := by
  simp only [isC11_iff, isC11On_iff, isOpen_univ, differentiableOn_univ, locallyLipschitzOn_univ,
    true_and]

/-- Any `IsC11 φ` function satisfies `IsC11On D φ` on every open set `D`. -/
theorem IsC11.isC11On {D : Set H} {φ : H → ℝ} (hφ : IsC11 φ) (hD : IsOpen D) : IsC11On D φ :=
  ⟨hD, hφ.1.differentiableOn, hφ.2.locallyLipschitzOn.mono (Set.subset_univ D)⟩

/-- Constants belong to `IsC11On D` for any open set `D`. -/
theorem isC11On_const {D : Set H} (hD : IsOpen D) (c : ℝ) : IsC11On D (fun _ ↦ c) := by
  refine ⟨hD, differentiableOn_const c, ?_⟩
  have h0 : gradient (fun _ : H ↦ c) = fun _ ↦ 0 := by ext x; simp [gradient]
  rw [h0]; exact fun x _ ↦ ⟨0, Set.univ, univ_mem, fun a _ b _ ↦ by simp⟩

/-- Constants belong to `IsC11`. -/
theorem isC11_const (c : ℝ) : IsC11 (fun _ : H ↦ c) :=
  isC11_iff_isC11On_univ.2 (isC11On_const isOpen_univ c)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma locallyLipschitzOn_add_of_locallyLipschitzOn {D : Set H} {f₁ f₂ : H → H}
    (hf₁ : LocallyLipschitzOn D f₁) (hf₂ : LocallyLipschitzOn D f₂) :
    LocallyLipschitzOn D (fun x ↦ f₁ x + f₂ x) := fun x hx ↦ by
  obtain ⟨K₁, U₁, hU₁, hlip₁⟩ := hf₁ hx
  obtain ⟨K₂, U₂, hU₂, hlip₂⟩ := hf₂ hx
  refine ⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [dist_eq_norm, show f₁ a + f₂ a - (f₁ b + f₂ b) = (f₁ a - f₁ b) + (f₂ a - f₂ b) by abel]
  have h1 := hlip₁.dist_le_mul a ha.1 b hb.1
  have h2 := hlip₂.dist_le_mul a ha.2 b hb.2
  rw [dist_eq_norm, dist_eq_norm] at h1 h2
  calc ‖(f₁ a - f₁ b) + (f₂ a - f₂ b)‖ ≤ ‖f₁ a - f₁ b‖ + ‖f₂ a - f₂ b‖ := norm_add_le _ _
    _ ≤ (K₁ : ℝ) * ‖a - b‖ + (K₂ : ℝ) * ‖a - b‖ := add_le_add h1 h2
    _ = ((K₁ + K₂ : ℝ≥0) : ℝ) * dist a b := by rw [dist_eq_norm]; push_cast; ring

omit [CompleteSpace H] in
private lemma locallyLipschitzOn_smul_of_locallyLipschitzOn {D : Set H} (c : ℝ) {f : H → H}
    (hf : LocallyLipschitzOn D f) : LocallyLipschitzOn D (fun x ↦ c • f x) := fun x hx ↦ by
  obtain ⟨K, U, hU, hlip⟩ := hf hx
  let cNN : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  refine ⟨cNN * K, U, hU, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h1 := hlip.dist_le_mul a ha b hb
  rw [dist_eq_norm] at h1
  calc |c| * ‖f a - f b‖ ≤ |c| * ((K : ℝ) * dist a b) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = ((cNN * K : ℝ≥0) : ℝ) * dist a b := by
        change |c| * ((K : ℝ) * dist a b) = (|c| * (K : ℝ)) * dist a b; ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma locallyLipschitzOn_congr_open {D : Set H} (hD : IsOpen D) {f g : H → H}
    (hf : LocallyLipschitzOn D f) (heq : ∀ x ∈ D, f x = g x) :
    LocallyLipschitzOn D g := fun x hx ↦ by
  obtain ⟨K, U, hU, hlip⟩ := hf hx
  rw [hD.nhdsWithin_eq hx] at hU ⊢
  refine ⟨K, U ∩ D, Filter.inter_mem hU (hD.mem_nhds hx),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [← heq a ha.2, ← heq b hb.2]; exact hlip.dist_le_mul a ha.1 b hb.1

/-- `IsC11On D` is closed under negation. -/
theorem IsC11On.neg {D : Set H} {φ : H → ℝ} (hφ : IsC11On D φ) : IsC11On D (-φ) := by
  refine ⟨hφ.1, hφ.2.1.neg, ?_⟩
  have hsm : LocallyLipschitzOn D (fun x ↦ (-1 : ℝ) • gradient φ x) :=
    locallyLipschitzOn_smul_of_locallyLipschitzOn (-1) hφ.2.2
  refine locallyLipschitzOn_congr_open hφ.1 hsm fun x _ ↦ ?_
  rw [neg_one_smul]; exact (TauCeti.gradient_neg (f := φ) (x := x)).symm

/-- `IsC11` is closed under negation. -/
theorem IsC11.neg {φ : H → ℝ} (hφ : IsC11 φ) : IsC11 (-φ) :=
  isC11_iff_isC11On_univ.2 (isC11_iff_isC11On_univ.1 hφ).neg

/-- `IsC11On D` is closed under addition. -/
theorem IsC11On.add {D : Set H} {φ₁ φ₂ : H → ℝ} (h₁ : IsC11On D φ₁) (h₂ : IsC11On D φ₂) :
    IsC11On D (φ₁ + φ₂) := by
  refine ⟨h₁.1, h₁.2.1.add h₂.2.1, ?_⟩
  refine locallyLipschitzOn_congr_open h₁.1
    (locallyLipschitzOn_add_of_locallyLipschitzOn h₁.2.2 h₂.2.2) fun x hx ↦ ?_
  exact (TauCeti.gradient_add (h₁.2.1.differentiableAt (h₁.1.mem_nhds hx))
    (h₂.2.1.differentiableAt (h₁.1.mem_nhds hx))).symm

/-- `IsC11` is closed under addition. -/
theorem IsC11.add {φ₁ φ₂ : H → ℝ} (h₁ : IsC11 φ₁) (h₂ : IsC11 φ₂) : IsC11 (φ₁ + φ₂) :=
  isC11_iff_isC11On_univ.2 ((isC11_iff_isC11On_univ.1 h₁).add (isC11_iff_isC11On_univ.1 h₂))

/-- `IsC11On D` is closed under subtraction. -/
theorem IsC11On.sub {D : Set H} {φ₁ φ₂ : H → ℝ} (h₁ : IsC11On D φ₁) (h₂ : IsC11On D φ₂) :
    IsC11On D (φ₁ - φ₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- `IsC11` is closed under subtraction. -/
theorem IsC11.sub {φ₁ φ₂ : H → ℝ} (h₁ : IsC11 φ₁) (h₂ : IsC11 φ₂) : IsC11 (φ₁ - φ₂) :=
  isC11_iff_isC11On_univ.2 ((isC11_iff_isC11On_univ.1 h₁).sub (isC11_iff_isC11On_univ.1 h₂))

/-- `IsC11On D` is closed under scalar multiplication. -/
theorem IsC11On.smul {D : Set H} (c : ℝ) {φ : H → ℝ} (hφ : IsC11On D φ) :
    IsC11On D (fun y ↦ c * φ y) := by
  refine ⟨hφ.1, hφ.2.1.const_mul c, ?_⟩
  refine locallyLipschitzOn_congr_open hφ.1
    (locallyLipschitzOn_smul_of_locallyLipschitzOn c hφ.2.2) fun x _ ↦ ?_
  change c • gradient φ x = gradient (c • φ) x
  rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]

/-- `IsC11` is closed under scalar multiplication. -/
theorem IsC11.smul (c : ℝ) {φ : H → ℝ} (hφ : IsC11 φ) : IsC11 (fun y ↦ c * φ y) :=
  isC11_iff_isC11On_univ.2 ((isC11_iff_isC11On_univ.1 hφ).smul c)

/-- Every `C²` function on an open set `D` belongs to `IsC11On D`. -/
theorem IsC11On.of_contDiffOn {D : Set H} {φ : H → ℝ} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ 2 φ D) : IsC11On D φ := by
  refine ⟨hD, hφ.differentiableOn (by norm_num), fun x hx ↦ ?_⟩
  have hc2 : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hD.mem_nhds hx)
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient φ) x := hc2.gradient_right (m := 1) (by norm_num)
  obtain ⟨K, U, hU, hlip⟩ := (hgrad_c1.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hlip⟩

/-- Every global `C²` function belongs to `IsC11`. -/
theorem IsC11.of_contDiff {φ : H → ℝ} (hφ : ContDiff ℝ 2 φ) : IsC11 φ :=
  isC11_iff_isC11On_univ.2 (IsC11On.of_contDiffOn isOpen_univ hφ.contDiffOn)

end C11AlgebraComplete

/-- The second-order symmetric subdifferential (Huy–Tuyen) of `φ : H → ℝ` at `x : H` in
direction `v : H`, defined by `∂_S^2 φ(x)(v) := ∂_S ⟨v, ∇φ(·)⟩(x)`. -/
noncomputable def secondOrderSymmetricSubdiff [CompleteSpace H] (φ : H → ℝ) (x v : H) : Set H :=
  innerSymmetricSubdiff (fun y ↦ (⟪v, gradient φ y⟫_ℝ : EReal)) x

/-- Definitional unfolding of `VariationalAnalysis.secondOrderSymmetricSubdiff`. -/
theorem secondOrderSymmetricSubdiff_def [CompleteSpace H] (φ : H → ℝ) (x v : H) :
    secondOrderSymmetricSubdiff φ x v =
      innerSymmetricSubdiff (fun y ↦ (⟪v, gradient φ y⟫_ℝ : EReal)) x := rfl

/-- Membership characterization for `VariationalAnalysis.secondOrderSymmetricSubdiff`. -/
@[simp, grind =]
theorem mem_secondOrderSymmetricSubdiff_iff [CompleteSpace H] {φ : H → ℝ} {x v z : H} :
    z ∈ secondOrderSymmetricSubdiff φ x v ↔
      z ∈ innerSymmetricSubdiff (fun y ↦ (⟪v, gradient φ y⟫_ℝ : EReal)) x := Iff.rfl

/-- At `v = 0`, `secondOrderSymmetricSubdiff φ x 0 = {0}`. -/
@[simp]
theorem secondOrderSymmetricSubdiff_zero_right [CompleteSpace H] (φ : H → ℝ) (x : H) :
    secondOrderSymmetricSubdiff φ x 0 = {0} := by
  have hst : HasStrictFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (0 : H)) x := by
    rw [map_zero]; exact hasStrictFDerivAt_const (0 : ℝ) x
  have hst_neg : HasStrictFDerivAt (fun _ : H ↦ -(0 : ℝ)) (innerSL ℝ (0 : H)) x := by
    simpa using hst
  ext g
  simp only [mem_secondOrderSymmetricSubdiff_iff, inner_zero_left, mem_innerSymmetricSubdiff_iff,
    mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff,
    show -(fun _ : H ↦ ((0 : ℝ) : EReal)) = fun _ ↦ ((-(0 : ℝ) : ℝ) : EReal) by ext _; simp,
    innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst,
    innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst_neg]
  simp

section SecondOrderSymmetricSubdiffProps

variable [FiniteDimensional ℝ H]

private lemma isLocallyLipschitzAt_inner_gradient {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (v : H) :
    IsLocallyLipschitzAt (fun y ↦ ⟪v, gradient φ y⟫_ℝ) x := by
  obtain ⟨K, U, hU, hlip⟩ := hφ.2.2 hx
  rw [hφ.1.nhdsWithin_eq hx] at hU
  refine ⟨‖v‖ * (K : ℝ), by positivity, U, hU, fun a ha b hb ↦ ?_⟩
  rw [← inner_sub_right]
  have h1 : |⟪v, gradient φ a - gradient φ b⟫_ℝ| ≤ ‖v‖ * ‖gradient φ a - gradient φ b‖ :=
    abs_real_inner_le_norm v (gradient φ a - gradient φ b)
  have h2 : ‖gradient φ a - gradient φ b‖ ≤ (K : ℝ) * ‖a - b‖ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul a ha b hb
  calc |⟪v, gradient φ a - gradient φ b⟫_ℝ| ≤ ‖v‖ * ((K : ℝ) * ‖a - b‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg v))
    _ = ‖v‖ * (K : ℝ) * ‖a - b‖ := by ring

/-- Right homogeneity of the second-order symmetric subdifferential: for `φ ∈ C^{1,1}(D)` and
`x ∈ D`, `∂_S^2 φ(x)(c • v) = c • ∂_S^2 φ(x)(v)` for all `c : ℝ` and `v : H`. -/
theorem secondOrderSymmetricSubdiff_smul_right {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (c : ℝ) (v : H) :
    secondOrderSymmetricSubdiff φ x (c • v) = c • secondOrderSymmetricSubdiff φ x v := by
  rw [secondOrderSymmetricSubdiff_def, secondOrderSymmetricSubdiff_def]
  have hfun : (fun y ↦ (⟪c • v, gradient φ y⟫_ℝ : EReal)) =
      fun y ↦ ((c * ⟪v, gradient φ y⟫_ℝ : ℝ) : EReal) := by
    ext y; rw [real_inner_smul_left]
  rw [hfun]
  exact innerSymmetricSubdiff_coe_smul (isLocallyLipschitzAt_inner_gradient hφ hx v) c

/-- Left homogeneity of the second-order symmetric subdifferential: for `φ ∈ C^{1,1}(D)` and
`x ∈ D`, `∂_S^2 (c * φ)(x)(v) = c • ∂_S^2 φ(x)(v)` for all `c : ℝ` and `v : H`. -/
theorem secondOrderSymmetricSubdiff_smul_left {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (c : ℝ) (v : H) :
    secondOrderSymmetricSubdiff (fun y ↦ c * φ y) x v = c • secondOrderSymmetricSubdiff φ x v := by
  have hev : (fun y ↦ (⟪v, gradient (fun z ↦ c * φ z) y⟫_ℝ : EReal)) =ᶠ[𝓝 x]
      fun y ↦ ((c * ⟪v, gradient φ y⟫_ℝ : ℝ) : EReal) := by
    filter_upwards [hφ.1.mem_nhds hx] with y _
    have hsm : (fun z ↦ c * φ z) = c • φ := by ext z; simp [smul_eq_mul]
    rw [hsm, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
      real_inner_smul_right]
  rw [secondOrderSymmetricSubdiff_def, innerSymmetricSubdiff_congr_nhds hev]
  exact innerSymmetricSubdiff_coe_smul (isLocallyLipschitzAt_inner_gradient hφ hx v) c

/-- Nonemptiness of the second-order symmetric subdifferential: for `φ ∈ C^{1,1}(D)`, `x ∈ D`,
and `v : H`, `secondOrderSymmetricSubdiff φ x v` is nonempty. -/
theorem nonempty_secondOrderSymmetricSubdiff {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (v : H) :
    (secondOrderSymmetricSubdiff φ x v).Nonempty :=
  nonempty_innerSymmetricSubdiff_coe (isLocallyLipschitzAt_inner_gradient hφ hx v)

/-- Compactness of the second-order symmetric subdifferential: for `φ ∈ C^{1,1}(D)`, `x ∈ D`,
and `v : H`, `secondOrderSymmetricSubdiff φ x v` is compact. -/
theorem isCompact_secondOrderSymmetricSubdiff {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (v : H) :
    IsCompact (secondOrderSymmetricSubdiff φ x v) := by
  have hlip := isLocallyLipschitzAt_inner_gradient hφ hx v
  obtain ⟨K, hK⟩ := hlip
  exact (hK.isCompact_clarkeGradSubdiff).of_isClosed_subset
    (isClosed_innerSymmetricSubdiff _ x)
    (innerSymmetricSubdiff_coe_subset_clarkeGradSubdiff ⟨K, hK⟩)

/-- Local boundedness of the second-order symmetric subdifferential: for `φ ∈ C^{1,1}(D)`,
`x ∈ D`, and `v : H`, there is a neighborhood `U ∈ 𝓝 x` with `U ⊆ D` on which
`⋃ y ∈ U, secondOrderSymmetricSubdiff φ y v` is bounded. -/
theorem exists_nhds_isBounded_biUnion_secondOrderSymmetricSubdiff {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (v : H) :
    ∃ U ∈ 𝓝 x, U ⊆ D ∧ Bornology.IsBounded (⋃ y ∈ U, secondOrderSymmetricSubdiff φ y v) := by
  obtain ⟨K, U, hU, hlip⟩ := hφ.2.2 hx
  rw [hφ.1.nhdsWithin_eq hx] at hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hφ.1.mem_nhds hx))
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hball.trans inter_subset_right, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
  refine ⟨‖v‖ * (K : ℝ), fun z hz ↦ ?_⟩
  obtain ⟨y, hyB, hz_mem⟩ := Set.mem_iUnion₂.1 hz
  have hlip_y : IsLocallyLipschitzWithAt (‖v‖ * (K : ℝ)) (fun w ↦ ⟪v, gradient φ w⟫_ℝ) y := by
    refine ⟨by positivity, Metric.ball x r, Metric.isOpen_ball.mem_nhds hyB, fun a ha b hb ↦ ?_⟩
    rw [← inner_sub_right]
    have h1 := abs_real_inner_le_norm v (gradient φ a - gradient φ b)
    have h2 : ‖gradient φ a - gradient φ b‖ ≤ (K : ℝ) * ‖a - b‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul a (hball ha).1 b (hball hb).1
    nlinarith [norm_nonneg v]
  have hcl := innerSymmetricSubdiff_coe_subset_clarkeGradSubdiff hlip_y.isLocallyLipschitzAt hz_mem
  simpa [Metric.mem_closedBall, dist_zero_right] using hlip_y.norm_le_of_mem_clarkeGradSubdiff hcl

/-- Sequential graph closedness of the second-order symmetric subdifferential: if
`φ ∈ C^{1,1}(D)`, `x ∈ D`, `xSeq k → x`, `zSeq k → z`, and
`zSeq k ∈ secondOrderSymmetricSubdiff φ (xSeq k) v` for all `k`, then
`z ∈ secondOrderSymmetricSubdiff φ x v`. -/
theorem mem_secondOrderSymmetricSubdiff_of_tendsto {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x z v : H} (hx : x ∈ D) {xSeq zSeq : ℕ → H}
    (hx_lim : Tendsto xSeq atTop (𝓝 x)) (hz_lim : Tendsto zSeq atTop (𝓝 z))
    (hmem : ∀ k, zSeq k ∈ secondOrderSymmetricSubdiff φ (xSeq k) v) :
    z ∈ secondOrderSymmetricSubdiff φ x v := by
  let ψ : H → ℝ := fun y ↦ ⟪v, gradient φ y⟫_ℝ
  have hψ_cont : ContinuousAt ψ x :=
    continuousAt_const.inner (locallyLipschitzOn_continuousAt hφ.1 hφ.2.2 hx)
  have hval : Tendsto (fun k ↦ ((ψ (xSeq k) : EReal)).toReal) atTop (𝓝 (ψ x : EReal).toReal) := by
    have ht : Tendsto (fun k ↦ ψ (xSeq k)) atTop (𝓝 (ψ x)) := hψ_cont.tendsto.comp hx_lim
    simpa only [EReal.toReal_coe] using ht
  have hval_neg : Tendsto (fun k ↦ ((-((ψ (xSeq k) : EReal))).toReal)) atTop
      (𝓝 (-((ψ x : EReal))).toReal) := by
    have ht : Tendsto (fun k ↦ -ψ (xSeq k)) atTop (𝓝 (-ψ x)) := hψ_cont.tendsto.neg.comp hx_lim
    simpa only [← EReal.coe_neg, EReal.toReal_coe] using ht
  by_cases hfreq : ∃ᶠ k in atTop,
      zSeq k ∈ innerLimitingSubdiff (fun y ↦ (ψ y : EReal)) (xSeq k)
  · obtain ⟨σ, hσ, hσ_mem⟩ := extraction_of_frequently_atTop hfreq
    refine innerLimitingSubdiff_subset_innerSymmetricSubdiff _ x ?_
    rw [mem_innerLimitingSubdiff_iff]
    exact mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hσ_mem
      (hx_lim.comp hσ.tendsto_atTop) (hval.comp hσ.tendsto_atTop)
      (((innerSL ℝ).continuous.tendsto z).comp (hz_lim.comp hσ.tendsto_atTop))
  · rw [Filter.not_frequently] at hfreq
    obtain ⟨K, hK⟩ := eventually_atTop.1 hfreq
    have hupper (k : ℕ) : -(zSeq (k + K)) ∈
        innerLimitingSubdiff (-fun y ↦ (ψ y : EReal)) (xSeq (k + K)) := by
      have hm := hmem (k + K)
      rw [mem_secondOrderSymmetricSubdiff_iff, mem_innerSymmetricSubdiff_iff] at hm
      exact mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff.1
        (hm.resolve_left (hK (k + K) (Nat.le_add_left K k)))
    refine innerUpperSubdiff_subset_innerSymmetricSubdiff _ x ?_
    rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff, mem_innerLimitingSubdiff_iff]
    exact mem_limitingSubdiff_of_tendsto (by simp) (by simp) hupper
      (hx_lim.comp (tendsto_add_atTop_nat K)) (hval_neg.comp (tendsto_add_atTop_nat K))
      (((innerSL ℝ).continuous.tendsto (-z)).comp
        (hz_lim.neg.comp (tendsto_add_atTop_nat K)))

end SecondOrderSymmetricSubdiffProps

/-- $C^2$ Hessian collapse: if `φ : H → ℝ` is `C²` at `x`, then
`secondOrderSymmetricSubdiff φ x v = {TauCeti.hessianOperator φ x v}` for all `v : H`. -/
theorem secondOrderSymmetricSubdiff_eq_singleton_hessianOperator_of_contDiffAt
    [CompleteSpace H] {φ : H → ℝ} {x : H} (hφ : ContDiffAt ℝ 2 φ x) (v : H) :
    secondOrderSymmetricSubdiff φ x v = {TauCeti.hessianOperator φ x v} := by
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient φ) x := hφ.gradient_right (m := 1) (by norm_num)
  have hst_grad : HasStrictFDerivAt (gradient φ) (TauCeti.hessianOperator φ x) x := by
    rw [← TauCeti.fderiv_gradient]; exact hgrad_c1.hasStrictFDerivAt_fderiv one_ne_zero
  have hsym : ContinuousLinearMap.adjoint (TauCeti.hessianOperator φ x) =
      TauCeti.hessianOperator φ x := by
    rw [← TauCeti.fderiv_gradient]; exact adjoint_fderiv_gradient_eq_of_contDiffAt hφ
  have hst : HasStrictFDerivAt (fun y ↦ ⟪v, gradient φ y⟫_ℝ)
      (innerSL ℝ (TauCeti.hessianOperator φ x v)) x := by
    refine ((innerSL ℝ v).hasStrictFDerivAt.comp x hst_grad).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    change ⟪v, TauCeti.hessianOperator φ x w⟫_ℝ = ⟪TauCeti.hessianOperator φ x v, w⟫_ℝ
    calc ⟪v, TauCeti.hessianOperator φ x w⟫_ℝ
        = ⟪ContinuousLinearMap.adjoint (TauCeti.hessianOperator φ x) v, w⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ w v).symm
      _ = ⟪TauCeti.hessianOperator φ x v, w⟫_ℝ := by rw [hsym]
  have hst_neg : HasStrictFDerivAt (fun y ↦ -⟪v, gradient φ y⟫_ℝ)
      (innerSL ℝ (-(TauCeti.hessianOperator φ x v))) x := by
    convert hst.neg using 1; simp [map_neg]
  ext g
  simp only [mem_secondOrderSymmetricSubdiff_iff, mem_innerSymmetricSubdiff_iff,
    mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff]
  rw [show -(fun y ↦ (⟪v, gradient φ y⟫_ℝ : EReal)) =
      fun y ↦ ((-⟪v, gradient φ y⟫_ℝ : ℝ) : EReal) by ext y; simp [EReal.coe_neg],
    innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst,
    innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst_neg]
  simp [neg_inj]

/-! ### Part 2: Directional Support Maximum & Clarke $\varphi^{\circ\circ}$ Identity -/

section SecondOrderSymmMax

/-- The directional second-order symmetric support maximum
`sup {⟪ξ, u⟫_ℝ | ξ ∈ secondOrderSymmetricSubdiff φ x u}`. -/
noncomputable def secondOrderSymmMax [CompleteSpace H] (φ : H → ℝ) (x u : H) : ℝ :=
  sSup ((fun ξ ↦ ⟪ξ, u⟫_ℝ) '' secondOrderSymmetricSubdiff φ x u)

/-- Definitional unfolding of `VariationalAnalysis.secondOrderSymmMax`. -/
theorem secondOrderSymmMax_def [CompleteSpace H] (φ : H → ℝ) (x u : H) :
    secondOrderSymmMax φ x u =
      sSup ((fun ξ ↦ ⟪ξ, u⟫_ℝ) '' secondOrderSymmetricSubdiff φ x u) := rfl

/-- At `u = 0`, `secondOrderSymmMax φ x 0 = 0`. -/
@[simp]
theorem secondOrderSymmMax_zero_right [CompleteSpace H] (φ : H → ℝ) (x : H) :
    secondOrderSymmMax φ x 0 = 0 := by simp [secondOrderSymmMax_def]

/-- For `φ ∈ C^{1,1}(D)` and `x ∈ D` in finite dimensions, every `ξ ∈ ∂_S^2 φ(x)(u)` satisfies
`⟪ξ, u⟫_ℝ ≤ secondOrderSymmMax φ x u`. -/
theorem inner_le_secondOrderSymmMax_of_mem [FiniteDimensional ℝ H] {D : Set H} {φ : H → ℝ}
    (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) {u ξ : H}
    (hξ : ξ ∈ secondOrderSymmetricSubdiff φ x u) :
    ⟪ξ, u⟫_ℝ ≤ secondOrderSymmMax φ x u :=
  le_csSup ((isCompact_secondOrderSymmetricSubdiff hφ hx u).image
    (continuous_id.inner continuous_const)).bddAbove ⟨ξ, hξ, rfl⟩

/-- **Attained directional support maximum**: for `φ ∈ C^{1,1}(D)` and `x ∈ D` in finite
dimensions, there exists `ξStar ∈ ∂_S^2 φ(x)(u)` achieving
`⟪ξStar, u⟫_ℝ = secondOrderSymmMax φ x u`. -/
theorem exists_mem_secondOrderSymmetricSubdiff_inner_eq_secondOrderSymmMax
    [FiniteDimensional ℝ H] {D : Set H} {φ : H → ℝ} (hφ : IsC11On D φ) {x : H} (hx : x ∈ D)
    (u : H) :
    ∃ ξStar ∈ secondOrderSymmetricSubdiff φ x u,
      ⟪ξStar, u⟫_ℝ = secondOrderSymmMax φ x u ∧
      ∀ ξ ∈ secondOrderSymmetricSubdiff φ x u, ⟪ξ, u⟫_ℝ ≤ ⟪ξStar, u⟫_ℝ := by
  have hne := nonempty_secondOrderSymmetricSubdiff hφ hx u
  obtain ⟨ξStar, hξStar, hmax⟩ := (isCompact_secondOrderSymmetricSubdiff hφ hx u).exists_isMaxOn
    hne (continuous_id.inner continuous_const : Continuous fun ξ : H ↦ ⟪ξ, u⟫_ℝ).continuousOn
  exact ⟨ξStar, hξStar, le_antisymm (inner_le_secondOrderSymmMax_of_mem hφ hx hξStar)
    (csSup_le (hne.image _) (by rintro _ ⟨ξ, hξ, rfl⟩; exact hmax hξ)), fun ξ hξ ↦ hmax hξ⟩

/-- Uniqueness characterization of `secondOrderSymmMax` by a maximizing element. -/
theorem secondOrderSymmMax_eq_of_isMaxOn [CompleteSpace H] {φ : H → ℝ} {x u ξStar : H}
    (hξStar : ξStar ∈ secondOrderSymmetricSubdiff φ x u)
    (hmax : ∀ ξ ∈ secondOrderSymmetricSubdiff φ x u, ⟪ξ, u⟫_ℝ ≤ ⟪ξStar, u⟫_ℝ) :
    secondOrderSymmMax φ x u = ⟪ξStar, u⟫_ℝ :=
  le_antisymm (csSup_le ⟨⟪ξStar, u⟫_ℝ, ξStar, hξStar, rfl⟩
    (by rintro _ ⟨ξ, hξ, rfl⟩; exact hmax ξ hξ))
    (le_csSup ⟨⟪ξStar, u⟫_ℝ, by rintro _ ⟨ξ, hξ, rfl⟩; exact hmax ξ hξ⟩ ⟨ξStar, hξStar, rfl⟩)

/-- For `C²` functions at `x`, `secondOrderSymmMax φ x u = ⟪TauCeti.hessianOperator φ x u, u⟫_ℝ`.
-/
theorem secondOrderSymmMax_eq_hessianOperator_of_contDiffAt [CompleteSpace H] {φ : H → ℝ} {x : H}
    (hφ : ContDiffAt ℝ 2 φ x) (u : H) :
    secondOrderSymmMax φ x u = ⟪TauCeti.hessianOperator φ x u, u⟫_ℝ := by
  rw [secondOrderSymmMax_def, secondOrderSymmetricSubdiff_eq_singleton_hessianOperator_of_contDiffAt
    hφ u, Set.image_singleton, csSup_singleton]

/-- Coincidence with the Clarke directional derivative (`φ^{∘∘}` identity): for `φ ∈ C^{1,1}(D)`
and `x ∈ D` in finite dimensions,
`TauCeti.clarkeDirDeriv (fun y ↦ ⟪gradient φ y, u⟫_ℝ) x u = secondOrderSymmMax φ x u` and
`sSup ((fun ξ ↦ ⟪ξ, u⟫_ℝ) '' clarkeGradSubdiff (fun y ↦ ⟪gradient φ y, u⟫_ℝ) x) =
  secondOrderSymmMax φ x u`. -/
theorem clarkeDirDeriv_inner_gradient_eq_secondOrderSymmMax [FiniteDimensional ℝ H]
    {D : Set H} {φ : H → ℝ} (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (u : H) :
    TauCeti.clarkeDirDeriv (fun y ↦ ⟪gradient φ y, u⟫_ℝ) x u = secondOrderSymmMax φ x u ∧
      sSup ((fun ξ ↦ ⟪ξ, u⟫_ℝ) '' clarkeGradSubdiff (fun y ↦ ⟪gradient φ y, u⟫_ℝ) x) =
        secondOrderSymmMax φ x u := by
  let g : H → ℝ := fun y ↦ ⟪gradient φ y, u⟫_ℝ
  have hg_eq : g = fun y ↦ ⟪u, gradient φ y⟫_ℝ := by ext y; exact real_inner_comm _ _
  have hg_lip : IsLocallyLipschitzAt g x := by
    rw [hg_eq]; exact isLocallyLipschitzAt_inner_gradient hφ hx u
  obtain ⟨K, hK⟩ := hg_lip
  have hD_lip : LocallyLipschitzOn D g := by
    intro y hy
    obtain ⟨Ky, Uy, hUy, hly⟩ := hφ.2.2 hy
    refine ⟨‖u‖₊ * Ky, Uy, hUy, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    change |⟪gradient φ a, u⟫_ℝ - ⟪gradient φ b, u⟫_ℝ| ≤ (‖u‖ * (Ky : ℝ)) * ‖a - b‖
    rw [← inner_sub_left, real_inner_comm]
    have h1 := abs_real_inner_le_norm u (gradient φ a - gradient φ b)
    have h2 : ‖gradient φ a - gradient φ b‖ ≤ (Ky : ℝ) * ‖a - b‖ := by
      simpa [dist_eq_norm] using hly.dist_le_mul a ha b hb
    nlinarith [norm_nonneg u]
  have hcl_eq : clarkeGradSubdiff g x = convexHull ℝ (secondOrderSymmetricSubdiff φ x u) := by
    rw [hg_eq, ← convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff
      (isLocallyLipschitzAt_inner_gradient hφ hx u)]
    rfl
  obtain ⟨ξStar, hξStar, hξ_eq, _⟩ :=
    exists_mem_secondOrderSymmetricSubdiff_inner_eq_secondOrderSymmMax hφ hx u
  have hsSup_clarke : sSup ((fun ξ ↦ ⟪ξ, u⟫_ℝ) '' clarkeGradSubdiff g x) =
      secondOrderSymmMax φ x u := by
    rw [hcl_eq]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((nonempty_secondOrderSymmetricSubdiff hφ hx u).convexHull.image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hconv_sub : convexHull ℝ (secondOrderSymmetricSubdiff φ x u) ⊆
          {ζ : H | ⟪ζ, u⟫_ℝ ≤ secondOrderSymmMax φ x u} := by
        refine convexHull_min (fun ζ hζ ↦ inner_le_secondOrderSymmMax_of_mem hφ hx hζ) ?_
        intro a ha b hb s t hs ht hst
        change ⟪s • a + t • b, u⟫_ℝ ≤ secondOrderSymmMax φ x u
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have ha' : ⟪a, u⟫_ℝ ≤ secondOrderSymmMax φ x u := ha
        have hb' : ⟪b, u⟫_ℝ ≤ secondOrderSymmMax φ x u := hb
        have hlin : s * ⟪a, u⟫_ℝ + t * ⟪b, u⟫_ℝ ≤
            s * secondOrderSymmMax φ x u + t * secondOrderSymmMax φ x u :=
          add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' ht)
        linarith [show s * secondOrderSymmMax φ x u + t * secondOrderSymmMax φ x u =
          secondOrderSymmMax φ x u by rw [← add_mul, hst, one_mul]]
      exact hconv_sub hξ
    · rw [← hξ_eq]
      have hbdd : BddAbove ((fun ζ : H ↦ ⟪ζ, u⟫_ℝ) ''
          convexHull ℝ (secondOrderSymmetricSubdiff φ x u)) := by
        rw [← hcl_eq]
        exact (hK.isCompact_clarkeGradSubdiff.image
          (continuous_id.inner continuous_const)).bddAbove
      exact le_csSup hbdd ⟨ξStar, subset_convexHull ℝ _ hξStar, rfl⟩
  have hdir_eq : TauCeti.clarkeDirDeriv g x u = secondOrderSymmMax φ x u := by
    rw [TauCeti.clarkeDirDeriv_eq_sSup_clarkeSubdiff hφ.1 hD_lip hx u, ← hsSup_clarke]
    have himg : (fun ζ : H →L[ℝ] ℝ ↦ ζ u) '' TauCeti.clarkeSubdiff g x =
        (fun ξ : H ↦ ⟪ξ, u⟫_ℝ) '' clarkeGradSubdiff g x := by
      have hsub_eq : TauCeti.clarkeSubdiff g x = VariationalAnalysis.clarkeSubdiff g x := by
        ext ζ; simp only [TauCeti.mem_clarkeSubdiff_iff, mem_clarkeSubdiff_iff]
        refine forall_congr' fun v ↦ ?_
        have hbd_le := TauCeti.isBoundedUnder_le_clarkeDirDeriv hφ.1 hD_lip hx v
        have hbd_ge := TauCeti.isBoundedUnder_ge_clarkeDirDeriv hφ.1 hD_lip hx v
        have heq_dir : ((TauCeti.clarkeDirDeriv g x v : ℝ) : EReal) =
            VariationalAnalysis.clarkeDirDeriv g x v := by
          have hc : ContinuousAt Real.toEReal (TauCeti.clarkeDirDeriv g x v) :=
            continuous_coe_real_ereal.continuousAt
          have hmono : Monotone Real.toEReal := fun _ _ h ↦ EReal.coe_le_coe_iff.2 h
          rw [TauCeti.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
          exact hmono.map_limsup_of_continuousAt
            (fun p : H × ℝ ↦ (g (p.1 + p.2 • v) - g p.1) / p.2)
            hc hbd_le hbd_ge.isCoboundedUnder_le
        rw [← heq_dir, EReal.coe_le_coe_iff]
      rw [hsub_eq]; ext r; constructor
      · rintro ⟨ζ, hζ, rfl⟩
        refine ⟨(InnerProductSpace.toDual ℝ H).symm ζ, ?_, ?_⟩
        · rw [mem_clarkeGradSubdiff_iff, innerSL_toDual_symm]; exact hζ
        · change innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ζ) u = ζ u
          rw [innerSL_toDual_symm]
      · rintro ⟨ξ, hξ, rfl⟩; exact ⟨innerSL ℝ ξ, hξ, rfl⟩
    rw [himg]
  exact ⟨hdir_eq, hsSup_clarke⟩

/-- The Clarke directional derivative of `y ↦ ⟪gradient φ y, u⟫_ℝ` in direction `u` equals
`secondOrderSymmMax φ x u`. -/
theorem clarkeDirDeriv_inner_gradient_eq [FiniteDimensional ℝ H]
    {D : Set H} {φ : H → ℝ} (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (u : H) :
    TauCeti.clarkeDirDeriv (fun y ↦ ⟪gradient φ y, u⟫_ℝ) x u = secondOrderSymmMax φ x u :=
  (clarkeDirDeriv_inner_gradient_eq_secondOrderSymmMax hφ hx u).1

/-- The support maximum of the Clarke gradient subdifferential of `y ↦ ⟪gradient φ y, u⟫_ℝ` in
direction `u` equals `secondOrderSymmMax φ x u`. -/
theorem sSup_inner_clarkeGradSubdiff_eq_secondOrderSymmMax [FiniteDimensional ℝ H]
    {D : Set H} {φ : H → ℝ} (hφ : IsC11On D φ) {x : H} (hx : x ∈ D) (u : H) :
    sSup ((fun ξ ↦ ⟪ξ, u⟫_ℝ) '' clarkeGradSubdiff (fun y ↦ ⟪gradient φ y, u⟫_ℝ) x) =
      secondOrderSymmMax φ x u :=
  (clarkeDirDeriv_inner_gradient_eq_secondOrderSymmMax hφ hx u).2

end SecondOrderSymmMax

/-! ### Part 3: Nonsmooth Second-Order Taylor's Formula -/

section TaylorAndParabolic

variable [FiniteDimensional ℝ H]

/-- Nonsmooth second-order Taylor's formula (Huy–Tuyen): for `φ ∈ C^{1,1}(D)` and `a, b : H`
with `segment ℝ a b ⊆ D`, there exist `ξ ∈ openSegment ℝ a b` and
`zStar ∈ secondOrderSymmetricSubdiff φ ξ (b - a)` such that
`φ b - φ a - ⟪gradient φ a, b - a⟫_ℝ = (1 / 2 : ℝ) * ⟪zStar, b - a⟫_ℝ`. -/
theorem IsC11On.exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor {D : Set H}
    {φ : H → ℝ} (hφ : IsC11On D φ) {a b : H} (hseg : segment ℝ a b ⊆ D) :
    ∃ ξ ∈ openSegment ℝ a b, ∃ zStar ∈ secondOrderSymmetricSubdiff φ ξ (b - a),
      φ b - φ a - ⟪gradient φ a, b - a⟫_ℝ = (1 / 2 : ℝ) * ⟪zStar, b - a⟫_ℝ := by
  by_cases hab : a = b
  · subst hab
    refine ⟨a, ?_, 0, ?_, by simp⟩
    · rw [openSegment_eq_image']; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp⟩
    · rw [sub_self, secondOrderSymmetricSubdiff_zero_right]; rfl
  · let u : H := b - a
    let γ : ℝ → H := fun t ↦ a + t • u
    let ψ : H → ℝ := fun x ↦ ⟪u, gradient φ x⟫_ℝ
    let Δ : ℝ := φ b - φ a - ⟪gradient φ a, u⟫_ℝ
    let Ψ : ℝ → ℝ := fun t ↦ φ b - φ (γ t) - (1 - t) * ψ (γ t) - (1 - t) ^ 2 * Δ
    have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := fun t ht ↦ by
      rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    have hγ_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ openSegment ℝ a b := fun t ht ↦ by
      rw [openSegment_eq_image']; exact ⟨t, ht, rfl⟩
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1) := by
      intro t ht
      have hxtD : γ t ∈ D := hseg (hγ_seg t ht)
      have hφ_c : ContinuousAt φ (γ t) :=
        (hφ.2.1.differentiableAt (hφ.1.mem_nhds hxtD)).continuousAt
      have hgrad_c : ContinuousAt (gradient φ) (γ t) :=
        locallyLipschitzOn_continuousAt hφ.1 hφ.2.2 hxtD
      have hψ_c : ContinuousAt (fun s ↦ ψ (γ s)) t :=
        (continuousAt_const.inner hgrad_c).comp hγ_cont.continuousAt
      have hc1 : ContinuousAt (fun s ↦ φ b - φ (γ s)) t :=
        continuousAt_const.sub (hφ_c.comp hγ_cont.continuousAt)
      have hc2 : ContinuousAt (fun s : ℝ ↦ (1 - s) * ψ (γ s)) t :=
        (continuousAt_const.sub continuousAt_id).mul hψ_c
      have hc3 : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ 2 * Δ) t :=
        ((continuousAt_const.sub continuousAt_id).pow 2).mul continuousAt_const
      exact ((hc1.sub hc2).sub hc3).continuousWithinAt
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ, ψ, γ, Δ, u]
    have hΨ1 : Ψ 1 = 0 := by simp [Ψ, γ, u]
    obtain ⟨t₁, ht₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hΨ_cont
    obtain ⟨t₂, ht₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hΨ_cont
    have hextr : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, IsLocalMin Ψ t₀ ∨ IsLocalMax Ψ t₀ := by
      by_cases h₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1
      · exact ⟨t₁, h₁, Or.inl (hmin₁.isLocalMin (Icc_mem_nhds h₁.1 h₁.2))⟩
      by_cases h₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1
      · exact ⟨t₂, h₂, Or.inr (hmax₂.isLocalMax (Icc_mem_nhds h₂.1 h₂.2))⟩
      have hval₁ : Ψ t₁ = 0 := by
        rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
        · exact hΨ0
        · rw [le_antisymm ht₁.2 (not_lt.1 fun hlt ↦ h₁ ⟨ht₁_pos, hlt⟩), hΨ1]
      have hval₂ : Ψ t₂ = 0 := by
        rcases eq_or_lt_of_le ht₂.1 with rfl | ht₂_pos
        · exact hΨ0
        · rw [le_antisymm ht₂.2 (not_lt.1 fun hlt ↦ h₂ ⟨ht₂_pos, hlt⟩), hΨ1]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
      filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
      exact (hval₂ ▸ hmax₂ ⟨by norm_num, by norm_num⟩).trans (hval₁ ▸ hmin₁ ht)
    obtain ⟨t₀, ht₀, hloc⟩ := hextr
    let ξ : H := γ t₀
    have hξ_open : ξ ∈ openSegment ℝ a b := hγ_open t₀ ht₀
    have hξD : ξ ∈ D := hseg (hγ_seg t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
    let c : ℝ := 1 - t₀
    have hc_pos : 0 < c := sub_pos.2 ht₀.2
    let S : ℝ → ℝ := fun t ↦ φ b - φ (γ t) + (t - t₀) * ψ (γ t) - (1 - t) ^ 2 * Δ
    have hγ_deriv : HasDerivAt γ u t₀ := by
      simpa [γ, one_smul] using ((hasDerivAt_id t₀).smul_const u).const_add a
    have hφγ_deriv : HasDerivAt (fun t ↦ φ (γ t)) (ψ ξ) t₀ := by
      have hf := (hasFDerivAt_gradient_of_differentiableAt
        (hφ.2.1.differentiableAt (hφ.1.mem_nhds hξD))).comp_hasDerivAt t₀ hγ_deriv
      change HasDerivAt (fun t ↦ φ (γ t)) ⟪gradient φ ξ, u⟫_ℝ t₀ at hf
      rwa [real_inner_comm] at hf
    have hprod_deriv : HasDerivAt (fun t ↦ (t - t₀) * ψ (γ t)) (ψ ξ) t₀ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
      have hgrad_c : ContinuousAt (gradient φ) (γ t₀) :=
        locallyLipschitzOn_continuousAt hφ.1 hφ.2.2 hξD
      have hψ_c : ContinuousAt ψ (γ t₀) := continuousAt_const.inner hgrad_c
      have hψ_cont : ContinuousAt (fun t ↦ ψ (γ t)) t₀ := hψ_c.comp (hγ_cont.continuousAt)
      rw [hasDerivAt_iff_tendsto_slope] at h1 ⊢
      have hslope : slope (fun s ↦ (s - t₀) * ψ (γ s)) t₀ =
          fun t ↦ slope (fun s : ℝ ↦ s - t₀) t₀ t * ψ (γ t) := by
        ext t; simp [slope, vsub_eq_sub, sub_zero, mul_assoc]
      rw [hslope]; simpa [one_mul, ξ] using h1.mul (hψ_cont.tendsto.mono_left nhdsWithin_le_nhds)
    have hpow_deriv : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 * Δ) (-2 * c * Δ) t₀ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t₀ :=
        ((hasDerivAt_const t₀ (1 : ℝ)).sub (hasDerivAt_id t₀)).congr_deriv (by ring)
      exact (((hasDerivAt_pow 2 (1 - t₀)).comp t₀ hlin).mul_const Δ).congr_deriv
        (by dsimp [c]; ring)
    have hS_deriv : HasDerivAt S (2 * c * Δ) t₀ := by
      have htot := (((hasDerivAt_const t₀ (φ b)).sub hφγ_deriv).add hprod_deriv).sub hpow_deriv
      convert htot using 1; ring
    have hS_fderiv : HasFDerivAt S ((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) t₀ :=
      hS_deriv.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun t ↦ by simp [mul_comm])
    have hγ_strict : HasStrictFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight u) t₀ := by
      simpa [γ] using ((hasStrictFDerivAt_id t₀).smul_const u).const_add a
    have hL_adj : ContinuousLinearMap.adjoint ((ContinuousLinearMap.id ℝ ℝ).smulRight u) =
        innerSL ℝ u := by
      ext w; refine ext_inner_right ℝ fun s ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]; simp [real_inner_smul_right, real_inner_comm]
    have hψ_lip : IsLocallyLipschitzAt ψ ξ := isLocallyLipschitzAt_inner_gradient hφ hξD u
    rcases hloc with hmin | hmax
    · have h0 : (0 : ℝ →L[ℝ] ℝ) ∈ frechetSubdiff (fun t ↦ (Ψ t : EReal)) t₀ :=
        zero_mem_frechetSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (by
          filter_upwards [hmin] with t ht; exact EReal.coe_le_coe_iff.2 ht)
      have hdecomp : (fun t ↦ (Ψ t : EReal)) =
          fun t ↦ ((-c * ψ (γ t) : ℝ) : EReal) + (S t : EReal) := by
        ext t; rw [← EReal.coe_add]; congr 1; dsimp [Ψ, S, c]; ring
      rw [hdecomp, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hS_fderiv, zero_sub] at h0
      have h1 : -(((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) 1) ∈
          innerLimitingSubdiff (fun t ↦ ((c * (-ψ (γ t)) : ℝ) : EReal)) t₀ := by
        rw [mem_innerLimitingSubdiff_iff, show (fun t ↦ ((c * (-ψ (γ t)) : ℝ) : EReal)) =
            fun t ↦ ((-c * ψ (γ t) : ℝ) : EReal) by ext t; simp [mul_neg, neg_mul],
          show innerSL ℝ (-(((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) 1)) =
            -((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) from
            ContinuousLinearMap.ext fun t ↦ by simp [mul_comm]]
        exact frechetSubdiff_subset_limitingSubdiff _ t₀ h0
      rw [innerLimitingSubdiff_coe_smul_pos hc_pos, Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne']
        at h1
      obtain ⟨w, hw, hweq⟩ := innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
        (f := fun y ↦ -ψ y) (G := γ) hψ_lip.neg hγ_strict h1
      refine ⟨ξ, hξ_open, -w, innerUpperSubdiff_subset_innerSymmetricSubdiff _ ξ ?_, ?_⟩
      · rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff, neg_neg]
        change w ∈ innerLimitingSubdiff (fun y ↦ ((-ψ y : ℝ) : EReal)) ξ; exact hw
      · have hval : ⟪w, u⟫_ℝ = -2 * Δ := by
          have h1' : ContinuousLinearMap.adjoint ((ContinuousLinearMap.id ℝ ℝ).smulRight u) w =
              c⁻¹ • -(((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) 1) := hweq
          rw [hL_adj, innerSL_apply_apply, real_inner_comm] at h1'
          have h2 : c⁻¹ • -(((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) 1) = -2 * Δ := by
            rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_one,
              inv_mul_eq_div]; field_simp [hc_pos.ne']
          rwa [h2] at h1'
        rw [inner_neg_left, hval]; ring
    · have h0 : (0 : ℝ →L[ℝ] ℝ) ∈ frechetSubdiff (fun t ↦ ((-Ψ t : ℝ) : EReal)) t₀ :=
        zero_mem_frechetSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (by
          filter_upwards [hmax] with t ht; exact EReal.coe_le_coe_iff.2 (neg_le_neg ht))
      have hdecomp : (fun t ↦ ((-Ψ t : ℝ) : EReal)) =
          fun t ↦ ((c * ψ (γ t) : ℝ) : EReal) + (((-S) t : ℝ) : EReal) := by
        ext t; rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; dsimp [Ψ, S, c]; ring
      rw [hdecomp, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hS_fderiv.neg, sub_neg_eq_add,
        zero_add] at h0
      have h1 : (((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) 1) ∈
          innerLimitingSubdiff (fun t ↦ ((c * ψ (γ t) : ℝ) : EReal)) t₀ := by
        rw [mem_innerLimitingSubdiff_iff, show innerSL ℝ (((2 * c * Δ) •
            ContinuousLinearMap.id ℝ ℝ) 1) = ((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) from
            ContinuousLinearMap.ext fun t ↦ by simp [mul_comm]]
        exact frechetSubdiff_subset_limitingSubdiff _ t₀ h0
      rw [innerLimitingSubdiff_coe_smul_pos hc_pos, Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne']
        at h1
      obtain ⟨zStar, hzStar, hzeq⟩ := innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
        (f := ψ) (G := γ) hψ_lip hγ_strict h1
      refine ⟨ξ, hξ_open, zStar, innerLimitingSubdiff_subset_innerSymmetricSubdiff _ ξ hzStar, ?_⟩
      have hval : ⟪zStar, u⟫_ℝ = 2 * Δ := by
        have h1' : ContinuousLinearMap.adjoint ((ContinuousLinearMap.id ℝ ℝ).smulRight u) zStar =
            c⁻¹ • (((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) 1) := hzeq
        rw [hL_adj, innerSL_apply_apply, real_inner_comm] at h1'
        have h2 : c⁻¹ • (((2 * c * Δ) • ContinuousLinearMap.id ℝ ℝ) 1) = 2 * Δ := by
          rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_one,
            inv_mul_eq_div]; field_simp [hc_pos.ne']
        rwa [h2] at h1'
      linarith

/-- Global nonsmooth second-order Taylor's formula for `φ ∈ C^{1,1}(H)`. -/
theorem IsC11.exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor {φ : H → ℝ}
    (hφ : IsC11 φ) (a b : H) :
    ∃ ξ ∈ openSegment ℝ a b, ∃ zStar ∈ secondOrderSymmetricSubdiff φ ξ (b - a),
      φ b - φ a - ⟪gradient φ a, b - a⟫_ℝ = (1 / 2 : ℝ) * ⟪zStar, b - a⟫_ℝ :=
  (hφ.isC11On isOpen_univ).exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor
    (Set.subset_univ _)

/-- Parabolic second-order limit lemma: if `φ ∈ C^{1,1}(D)`, `x₀ ∈ D`,
`⟪gradient φ x₀, u⟫_ℝ = 0`, `0 < t k → 0`, and `w k → v`, then along a subsequence
`(φ(x₀ + t_{σ(k)} u + ½ t_{σ(k)}^2 w_{σ(k)}) - φ(x₀)) / (½ t_{σ(k)}^2)` converges to
`⟪gradient φ x₀, v⟫_ℝ + ⟪ξ, u⟫_ℝ` for some `ξ ∈ secondOrderSymmetricSubdiff φ x₀ u`. -/
theorem IsC11On.exists_subseq_tendsto_parabolic_secondOrderSymmetricSubdiff {D : Set H}
    {φ : H → ℝ} (hφ : IsC11On D φ) {x₀ u v : H} (hx : x₀ ∈ D) (hu : ⟪gradient φ x₀, u⟫_ℝ = 0)
    {t : ℕ → ℝ} {w : ℕ → H} (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 v)) :
    ∃ (σ : ℕ → ℕ) (ξ : H), StrictMono σ ∧ ξ ∈ secondOrderSymmetricSubdiff φ x₀ u ∧
      Tendsto (fun k ↦ (φ (x₀ + t (σ k) • u + (1 / 2 * (t (σ k)) ^ 2) • w (σ k)) - φ x₀) /
        (1 / 2 * (t (σ k)) ^ 2)) atTop (𝓝 (⟪gradient φ x₀, v⟫_ℝ + ⟪ξ, u⟫_ℝ)) := by
  obtain ⟨U, hU, hUD, hU_bdd⟩ :=
    exists_nhds_isBounded_biUnion_secondOrderSymmetricSubdiff hφ hx u
  obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 hU
  let y : ℕ → H := fun k ↦ x₀ + t k • u
  let x : ℕ → H := fun k ↦ y k + (1 / 2 * (t k) ^ 2) • w k
  have hy_lim : Tendsto y atTop (𝓝 x₀) := by
    simpa [y, zero_smul, add_zero] using tendsto_const_nhds.add (ht0.smul_const u)
  have hx_lim : Tendsto x atTop (𝓝 x₀) := by
    have ht2 : Tendsto (fun k ↦ 1 / 2 * (t k) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (ht0.pow 2))
    simpa [x, zero_smul, add_zero] using hy_lim.add (ht2.smul hw)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((hy_lim.eventually (Metric.ball_mem_nhds x₀ hR)).and
      (hx_lim.eventually (Metric.ball_mem_nhds x₀ hR)))
  have hstep (n : ℕ) : ∃ γ η ξn : H,
      γ ∈ segment ℝ (y (n + K₀)) (x (n + K₀)) ∧
      η ∈ openSegment ℝ x₀ (y (n + K₀)) ∧
      ξn ∈ secondOrderSymmetricSubdiff φ η u ∧
      (φ (x (n + K₀)) - φ x₀) / (1 / 2 * (t (n + K₀)) ^ 2) =
        ⟪gradient φ γ, w (n + K₀)⟫_ℝ + ⟪ξn, u⟫_ℝ := by
    let k := n + K₀
    obtain ⟨hyB, hxB⟩ := hK₀ k (Nat.le_add_left K₀ n)
    have hseg1 : segment ℝ x₀ (y k) ⊆ D := fun z hz ↦ hUD (hR_ball
      ((convex_ball x₀ R).segment_subset (Metric.mem_ball_self hR) hyB hz))
    have hseg2 : segment ℝ (y k) (x k) ⊆ D := fun z hz ↦ hUD (hR_ball
      ((convex_ball x₀ R).segment_subset hyB hxB hz))
    obtain ⟨η, hη_open, ζ, hζ, hTaylor⟩ :=
      hφ.exists_mem_openSegment_secondOrderSymmetricSubdiff_taylor hseg1
    have hηD : η ∈ D := hseg1 (openSegment_subset_segment ℝ x₀ (y k) hη_open)
    have hsub1 : y k - x₀ = t k • u := by simp [y]
    rw [hsub1, real_inner_smul_right, hu, mul_zero, sub_zero] at hTaylor
    rw [hsub1, secondOrderSymmetricSubdiff_smul_right hφ hηD (t k) u] at hζ
    obtain ⟨ξn, hξn, hζeq⟩ := Set.mem_smul_set.1 hζ
    have hTaylor1 : φ (y k) - φ x₀ = (1 / 2 * (t k) ^ 2) * ⟪ξn, u⟫_ℝ := by
      rw [hTaylor, ← hζeq, real_inner_smul_left, real_inner_smul_right]; ring
    let g_line : ℝ → ℝ := fun s ↦ φ (y k + s • (x k - y k))
    have hg_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g_line
        ⟪gradient φ (y k + s • (x k - y k)), x k - y k⟫_ℝ s := fun s hs ↦ by
      have hs_mem : y k + s • (x k - y k) ∈ segment ℝ (y k) (x k) := by
        rw [segment_eq_image']; exact ⟨s, hs, rfl⟩
      have hl : HasDerivAt (fun r : ℝ ↦ y k + r • (x k - y k)) (x k - y k) s := by
        simpa using ((hasDerivAt_id s).smul_const (x k - y k)).const_add (y k)
      exact (hasFDerivAt_gradient_of_differentiableAt
        (hφ.2.1.differentiableAt (hφ.1.mem_nhds (hseg2 hs_mem)))).comp_hasDerivAt s hl
    have hg_cont : ContinuousOn g_line (Set.Icc 0 1) := fun s hs ↦
      (hg_diff s hs).continuousAt.continuousWithinAt
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_hasDerivAt_eq_slope g_line
      (fun s ↦ ⟪gradient φ (y k + s • (x k - y k)), x k - y k⟫_ℝ) zero_lt_one hg_cont
      fun s hs ↦ hg_diff s ⟨hs.1.le, hs.2.le⟩
    let γ : H := y k + s₀ • (x k - y k)
    have hγ_seg : γ ∈ segment ℝ (y k) (x k) := by
      rw [segment_eq_image']; exact ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩, rfl⟩
    have hsub2 : x k - y k = (1 / 2 * (t k) ^ 2) • w k := by simp [x]
    have hMVT : φ (x k) - φ (y k) = (1 / 2 * (t k) ^ 2) * ⟪gradient φ γ, w k⟫_ℝ := by
      have h1 : g_line 1 - g_line 0 = ⟪gradient φ γ, x k - y k⟫_ℝ := by
        have := hs₀_eq; rw [sub_zero, div_one] at this; exact this.symm
      rw [show g_line 1 = φ (x k) by simp [g_line], show g_line 0 = φ (y k) by simp [g_line],
        hsub2, real_inner_smul_right] at h1; exact h1
    have hpos_half : (0 : ℝ) < 1 / 2 * (t k) ^ 2 := by have := ht_pos k; positivity
    refine ⟨γ, η, ξn, hγ_seg, hη_open, hξn, ?_⟩
    rw [show φ (x k) - φ x₀ = (φ (x k) - φ (y k)) + (φ (y k) - φ x₀) by ring, hMVT, hTaylor1,
      ← mul_add, mul_div_cancel_left₀ _ hpos_half.ne']
  choose γ η ξn hγ_seg hη_open hξn heq using hstep
  obtain ⟨M, hM⟩ := hU_bdd.subset_closedBall 0
  have hξ_cb (n : ℕ) : ξn n ∈ Metric.closedBall (0 : H) M := by
    have hηB : η n ∈ Metric.ball x₀ R := (convex_ball x₀ R).segment_subset
      (Metric.mem_ball_self hR) (hK₀ (n + K₀) (Nat.le_add_left K₀ n)).1
      (openSegment_subset_segment ℝ x₀ (y (n + K₀)) (hη_open n))
    exact hM (Set.mem_iUnion₂.2 ⟨η n, hR_ball hηB, hξn n⟩)
  obtain ⟨ξ, _, τ, hτ_mono, hξ_lim⟩ := (isCompact_closedBall (0 : H) M).tendsto_subseq hξ_cb
  have hseg_dist_le : ∀ {p q z : H}, z ∈ segment ℝ p q → dist z p ≤ dist q p := fun {p q z} hz ↦ by
    rw [segment_eq_image'] at hz; obtain ⟨s, hs, rfl⟩ := hz
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hη_lim : Tendsto η atTop (𝓝 x₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦
      hseg_dist_le (openSegment_subset_segment ℝ x₀ (y (n + K₀)) (hη_open n)))
      (by simpa [dist_self] using (tendsto_iff_dist_tendsto_zero.1
        (hy_lim.comp (tendsto_add_atTop_nat K₀))))
  have hξ_mem : ξ ∈ secondOrderSymmetricSubdiff φ x₀ u :=
    mem_secondOrderSymmetricSubdiff_of_tendsto hφ hx (hη_lim.comp hτ_mono.tendsto_atTop)
      hξ_lim (fun m ↦ hξn (τ m))
  have hγ_lim : Tendsto γ atTop (𝓝 x₀) := by
    have hy0 : Tendsto (fun n ↦ dist (y (n + K₀)) x₀) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (hy_lim.comp (tendsto_add_atTop_nat K₀))
    have hx0 : Tendsto (fun n ↦ dist (x (n + K₀)) x₀) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (hx_lim.comp (tendsto_add_atTop_nat K₀))
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using hy0.add (hx0.add hy0))
    have htri := dist_triangle (γ n) (y (n + K₀)) x₀
    have hseg_dist : dist (γ n) (y (n + K₀)) ≤ dist (x (n + K₀)) (y (n + K₀)) :=
      hseg_dist_le (hγ_seg n)
    have hxy := dist_triangle (x (n + K₀)) x₀ (y (n + K₀))
    rw [dist_comm x₀ (y (n + K₀))] at hxy; linarith
  have hgrad_γ : Tendsto (fun m ↦ gradient φ (γ (τ m))) atTop (𝓝 (gradient φ x₀)) :=
    (locallyLipschitzOn_continuousAt hφ.1 hφ.2.2 hx).tendsto.comp
      (hγ_lim.comp hτ_mono.tendsto_atTop)
  let σ : ℕ → ℕ := fun m ↦ τ m + K₀
  have hσ_mono : StrictMono σ := fun _ _ hab ↦ Nat.add_lt_add_right (hτ_mono hab) K₀
  refine ⟨σ, ξ, hσ_mono, hξ_mem, ?_⟩
  have hlim_rhs : Tendsto (fun m ↦ ⟪gradient φ (γ (τ m)), w (σ m)⟫_ℝ + ⟪ξn (τ m), u⟫_ℝ) atTop
      (𝓝 (⟪gradient φ x₀, v⟫_ℝ + ⟪ξ, u⟫_ℝ)) :=
    (hgrad_γ.inner (hw.comp hσ_mono.tendsto_atTop)).add (hξ_lim.inner tendsto_const_nhds)
  exact hlim_rhs.congr fun m ↦ by simpa [x, y, σ, add_assoc] using (heq (τ m)).symm

/-- **Parabolic strict-descent corollary**: under `φ ∈ C^{1,1}(D)`, `x₀ ∈ D`,
`⟪gradient φ x₀, u⟫_ℝ = 0`, `0 < t k → 0`, `w k → v`, and
`⟪gradient φ x₀, v⟫_ℝ + secondOrderSymmMax φ x₀ u < 0`, eventually
`φ (x₀ + t k • u + (1 / 2 * (t k) ^ 2) • w k) < φ x₀`. -/
theorem IsC11On.eventually_lt_of_parabolic_lt_zero {D : Set H} {φ : H → ℝ} (hφ : IsC11On D φ)
    {x₀ u v : H} (hx : x₀ ∈ D) (hu : ⟪gradient φ x₀, u⟫_ℝ = 0) {t : ℕ → ℝ} {w : ℕ → H}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 v))
    (hlt : ⟪gradient φ x₀, v⟫_ℝ + secondOrderSymmMax φ x₀ u < 0) :
    ∀ᶠ k in atTop, φ (x₀ + t k • u + (1 / 2 * (t k) ^ 2) • w k) < φ x₀ := by
  by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨ρ, hρ_mono, hρ⟩ := extraction_of_frequently_atTop hnot
  obtain ⟨σ, ξ, _, hξ_mem, hlim⟩ :=
    hφ.exists_subseq_tendsto_parabolic_secondOrderSymmetricSubdiff hx hu
      (fun k ↦ ht_pos (ρ k)) (ht0.comp hρ_mono.tendsto_atTop) (hw.comp hρ_mono.tendsto_atTop)
  have hnn : ∀ k, 0 ≤ (φ (x₀ + t (ρ (σ k)) • u + (1 / 2 * (t (ρ (σ k))) ^ 2) • w (ρ (σ k))) -
      φ x₀) / (1 / 2 * (t (ρ (σ k))) ^ 2) := fun k ↦ by
    have hle : φ x₀ ≤ φ (x₀ + t (ρ (σ k)) • u + (1 / 2 * (t (ρ (σ k))) ^ 2) • w (ρ (σ k))) :=
      not_lt.1 (hρ (σ k))
    have hpos : 0 < 1 / 2 * (t (ρ (σ k))) ^ 2 := by have := ht_pos (ρ (σ k)); positivity
    exact div_nonneg (sub_nonneg.2 hle) hpos.le
  linarith [ge_of_tendsto' hlim hnn, inner_le_secondOrderSymmMax_of_mem hφ hx hξ_mem]

end TaylorAndParabolic

/-! ### Part 4: $C^{1,1} \setminus C^2$ Witnesses -/

section SecondOrderWitnesses

/-- Asymmetric quadratic `C^{1,1} \ C^2` test function
`φ(t) = (max 0 t)^2 + (1 / 2) * (max 0 (-t))^2` on `ℝ`. -/
noncomputable def asymQuad (t : ℝ) : ℝ :=
  (max 0 t) ^ 2 + (1 / 2 : ℝ) * (max 0 (-t)) ^ 2

/-- Definitional unfolding of `VariationalAnalysis.asymQuad`. -/
theorem asymQuad_def (t : ℝ) :
    asymQuad t = (max 0 t) ^ 2 + (1 / 2 : ℝ) * (max 0 (-t)) ^ 2 := rfl

/-- Evaluation of `VariationalAnalysis.asymQuad`. -/
@[simp, grind =]
theorem asymQuad_apply (t : ℝ) :
    asymQuad t = (max 0 t) ^ 2 + (1 / 2 : ℝ) * (max 0 (-t)) ^ 2 := rfl

/-- Exact gradient formula `gradient asymQuad t = 2 * max 0 t - max 0 (-t)`. -/
theorem gradient_asymQuad (t : ℝ) :
    gradient asymQuad t = 2 * max 0 t - max 0 (-t) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := hasDerivAt_posPartSq t
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 (-s)) ^ 2) (-max 0 (-t)) t := by
    have hcomp := ((hasDerivAt_posPartSq (-t)).comp t (hasDerivAt_id t).neg).const_mul (1 / 2 : ℝ)
    convert hcomp using 1
    · ext s; rfl
    · ring
  have htot := h1.add h2
  change HasDerivAt asymQuad (2 * max 0 t - max 0 (-t)) t at htot
  rw [gradient]
  have hfd : fderiv ℝ asymQuad t = (2 * max 0 t - max 0 (-t)) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_; rw [htot.hasFDerivAt.fderiv]; simp [mul_comm]
  rw [hfd, map_smul]
  have hid : (InnerProductSpace.toDual ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) = 1 :=
    (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq.2 (ContinuousLinearMap.ext fun v ↦ by simp)
  rw [hid, smul_eq_mul, mul_one]

/-- `asymQuad` belongs to `IsC11` on `ℝ`, while `gradient asymQuad` is not differentiable at `0`.
-/
theorem isC11_asymQuad : IsC11 asymQuad ∧ ¬ DifferentiableAt ℝ (gradient asymQuad) 0 := by
  have hgrad : gradient asymQuad = fun t ↦ 2 * max 0 t - max 0 (-t) := funext gradient_asymQuad
  refine ⟨⟨fun t ↦ ?_, ?_⟩, ?_⟩
  · exact ((hasDerivAt_posPartSq t).add
      (((hasDerivAt_posPartSq (-t)).comp t (hasDerivAt_id t).neg).const_mul
        (1 / 2 : ℝ))).differentiableAt
  · rw [hgrad]
    exact (LipschitzWith.of_dist_le_mul (K := ⟨2, by norm_num⟩) fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      change |2 * max 0 a - max 0 (-a) - (2 * max 0 b - max 0 (-b))| ≤ (2 : ℝ) * |a - b|
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonneg.2 ha),
          max_eq_right (neg_nonneg.2 hb), show 2 * 0 - -a - (2 * 0 - -b) = a - b by ring]
        nlinarith [abs_nonneg (a - b)]
      · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonneg.2 ha),
          max_eq_left (neg_nonpos.2 hb), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonpos.2 ha),
          max_eq_right (neg_nonneg.2 hb), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonpos.2 ha),
          max_eq_left (neg_nonpos.2 hb)]
        simp only [sub_zero]
        rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul, abs_of_pos two_pos]).locallyLipschitz
  · rw [hgrad]; intro hd
    have hderiv := hd.hasDerivAt
    have hev_r : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • ((2 * max 0 (0 + t) - max 0 (-(0 + t))) -
        (2 * max 0 0 - max 0 (-0))) = (2 : ℝ) :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        rw [zero_add, max_eq_right ht.le, max_eq_left (neg_nonpos.2 ht.le), neg_zero, max_self,
          smul_eq_mul]; field_simp [ht.ne']; ring
    have hev_l : ∀ᶠ t : ℝ in 𝓝[<] 0, t⁻¹ • ((2 * max 0 (0 + t) - max 0 (-(0 + t))) -
        (2 * max 0 0 - max 0 (-0))) = (1 : ℝ) :=
      eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ by
        rw [zero_add, max_eq_left ht.le, max_eq_right (neg_nonneg.2 ht.le), neg_zero, max_self,
          smul_eq_mul]; field_simp [ht.ne]; ring
    have h1 : deriv (fun t : ℝ ↦ 2 * max 0 t - max 0 (-t)) 0 = 2 :=
      tendsto_nhds_unique (hderiv.tendsto_slope_zero_right.congr' hev_r) tendsto_const_nhds
    have h2 : deriv (fun t : ℝ ↦ 2 * max 0 t - max 0 (-t)) 0 = 1 :=
      tendsto_nhds_unique (hderiv.tendsto_slope_zero_left.congr' hev_l) tendsto_const_nhds
    linarith

private lemma hasDerivAt_halfMulAbs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) |t| t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hloc : (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) =ᶠ[𝓝 t] fun s ↦ -(1 / 2 : ℝ) * s ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
        change (1 / 2 : ℝ) * s * |s| = -(1 / 2 : ℝ) * s ^ 2; rw [abs_of_neg hs]; ring
    exact (((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq hloc).congr_deriv
      (by rw [abs_of_neg ht]; ring)
  · rw [abs_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_abs]
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) * |h| * |h| ≤ |h| * |h| := by nlinarith [abs_nonneg h]
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hloc : (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        change (1 / 2 : ℝ) * s * |s| = (1 / 2 : ℝ) * s ^ 2; rw [abs_of_pos hs]; ring
    exact (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq hloc).congr_deriv
      (by rw [abs_of_pos ht]; ring)

/-- Exact second-order symmetric subdifferential of `asymQuad` at `0` in direction `1`:
`secondOrderSymmetricSubdiff asymQuad 0 1 = Set.Icc 1 2` and
`secondOrderSymmMax asymQuad 0 1 = 2`. -/
theorem secondOrderSymmetricSubdiff_asymQuad_zero :
    secondOrderSymmetricSubdiff asymQuad 0 1 = Set.Icc (1 : ℝ) 2 ∧
      secondOrderSymmMax asymQuad 0 1 = 2 := by
  have hgrad : gradient asymQuad = fun t ↦ 2 * max 0 t - max 0 (-t) := funext gradient_asymQuad
  have heq : (fun y : ℝ ↦ (⟪(1 : ℝ), gradient asymQuad y⟫_ℝ : EReal)) =
      fun y ↦ ((2 * max 0 y - max 0 (-y) : ℝ) : EReal) := by
    ext y; rw [hgrad]; simp
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ 2 * max 0 t - max 0 (-t)) := by
    have hlin : ∀ t : ℝ, 2 * max 0 t - max 0 (-t) = t + max 0 t := fun t ↦ by
      rcases le_total t 0 with ht | ht
      · rw [max_eq_left ht, max_eq_right (neg_nonneg.2 ht)]; ring
      · rw [max_eq_right ht, max_eq_left (neg_nonpos.2 ht)]; ring
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    change 2 * max 0 (a * x + b * y) - max 0 (-(a * x + b * y)) ≤
      a * (2 * max 0 x - max 0 (-x)) + b * (2 * max 0 y - max 0 (-y))
    rw [hlin x, hlin y, hlin (a * x + b * y)]
    have hmax : max 0 (a * x + b * y) ≤ a * max 0 x + b * max 0 y :=
      max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
    linarith
  have hsub : secondOrderSymmetricSubdiff asymQuad 0 1 = Set.Icc (1 : ℝ) 2 := by
    have hcl : clarkeGradSubdiff (fun t : ℝ ↦ 2 * max 0 t - max 0 (-t)) 0 = Set.Icc (1 : ℝ) 2 := by
      ext g
      rw [mem_clarkeGradSubdiff_iff, clarkeSubdiff_eq_subdifferential_of_convexOn hconv
        (by fun_prop), TauCeti.mem_subdifferential_coe_iff]
      simp only [max_self, mul_zero, neg_zero, sub_zero, LinearMap.flip_apply,
        topDualPairing_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, Set.mem_Icc]
      constructor
      · intro hg
        have h1 := hg 1; have h2 := hg (-1)
        simp only [max_eq_right zero_le_one, mul_one, sub_zero,
          max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), neg_neg] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hg1, hg2⟩ y
        rcases le_total y 0 with hy | hy
        · rw [max_eq_left hy, max_eq_right (neg_nonneg.2 hy)]; nlinarith
        · rw [max_eq_right hy, max_eq_left (neg_nonpos.2 hy)]; nlinarith
    have hlip : IsLocallyLipschitzAt (fun t : ℝ ↦ 2 * max 0 t - max 0 (-t)) 0 := by
      have hL := isC11_asymQuad.1.2 0
      rw [hgrad] at hL
      obtain ⟨K, U, hU, hlu⟩ := hL
      exact ⟨(K : ℝ), K.coe_nonneg, U, hU, hlu.dist_le_mul⟩
    rw [secondOrderSymmetricSubdiff_def, heq]
    refine Set.Subset.antisymm ?_ ?_
    · rw [← hcl]; exact innerSymmetricSubdiff_coe_subset_clarkeGradSubdiff hlip
    · intro g hg
      refine innerLimitingSubdiff_subset_innerSymmetricSubdiff _ 0 ?_
      rw [mem_innerLimitingSubdiff_iff]
      refine frechetSubdiff_subset_limitingSubdiff _ 0 ?_
      rw [mem_frechetSubdiff_coe_iff]; intro ε hε
      refine Filter.eventually_of_mem univ_mem fun y _ ↦ ?_
      simp only [max_self, neg_zero, mul_zero, sub_zero, Real.norm_eq_abs, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial]
      rcases le_total y 0 with hy | hy
      · rw [max_eq_left hy, max_eq_right (neg_nonneg.2 hy), abs_of_nonpos hy]
        nlinarith [hg.1, hg.2]
      · rw [max_eq_right hy, max_eq_left (neg_nonpos.2 hy), abs_of_nonneg hy]
        nlinarith [hg.1, hg.2]
  refine ⟨hsub, ?_⟩
  rw [secondOrderSymmMax_def, hsub]
  refine le_antisymm (csSup_le ⟨(2 : ℝ), ⟨2, ⟨by norm_num, by norm_num⟩, by simp⟩⟩ ?_)
    (le_csSup ?_ ⟨2, ⟨by norm_num, by norm_num⟩, by simp⟩)
  · rintro _ ⟨ξ, ⟨_, h2⟩, rfl⟩; simpa using h2
  · exact ⟨2, by rintro _ ⟨ξ, ⟨_, h2⟩, rfl⟩; simpa using h2⟩

/-- Two-dimensional $C^{1,1} \setminus C^2$ saddle witness
`Φ(x) = (1 / 2) * x 0 * |x 0| - (1 / 2) * x 1 * |x 1|` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def saddleC11 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * x 0 * |x 0| - (1 / 2 : ℝ) * x 1 * |x 1|

/-- Definitional unfolding of `VariationalAnalysis.saddleC11`. -/
theorem saddleC11_def (x : EuclideanSpace ℝ (Fin 2)) :
    saddleC11 x = (1 / 2 : ℝ) * x 0 * |x 0| - (1 / 2 : ℝ) * x 1 * |x 1| := rfl

/-- Evaluation of `VariationalAnalysis.saddleC11`. -/
@[simp, grind =]
theorem saddleC11_apply (x : EuclideanSpace ℝ (Fin 2)) :
    saddleC11 x = (1 / 2 : ℝ) * x 0 * |x 0| - (1 / 2 : ℝ) * x 1 * |x 1| := rfl

/-- Exact gradient formula `gradient saddleC11 x = WithLp.toLp 2 ![|x 0|, -|x 1|]`. -/
theorem gradient_saddleC11 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient saddleC11 x = WithLp.toLp 2 ![|x 0|, -|x 1|] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * y 0 * |y 0|)
      (|x 0| • p0) x := by
    have h0 := (hasDerivAt_halfMulAbs (x 0)).hasFDerivAt.comp x p0.hasFDerivAt
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [p0, mul_comm]
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * y 1 * |y 1|)
      (|x 1| • p1) x := by
    have h1 := (hasDerivAt_halfMulAbs (x 1)).hasFDerivAt.comp x p1.hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [p1, mul_comm]
  have htot : HasFDerivAt saddleC11 (innerSL ℝ (WithLp.toLp 2 ![|x 0|, -|x 1|])) x := by
    refine (hf0.sub hf1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [sub_apply, smul_apply, smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [p0, p1, smul_eq_mul]; ring
  rw [gradient, htot.fderiv, ← toDual_eq_innerSL, LinearIsometryEquiv.symm_apply_apply]

/-- `saddleC11` belongs to `IsC11`, while `gradient saddleC11` is not differentiable at `0`. -/
theorem isC11_saddleC11 :
    IsC11 saddleC11 ∧ ¬ DifferentiableAt ℝ (gradient saddleC11) 0 := by
  have hgrad : gradient saddleC11 = fun x ↦ WithLp.toLp 2 ![|x 0|, -|x 1|] :=
    funext gradient_saddleC11
  refine ⟨⟨fun x ↦ ?_, ?_⟩, ?_⟩
  · let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    exact (((hasDerivAt_halfMulAbs (x 0)).hasFDerivAt.comp x p0.hasFDerivAt).sub
      ((hasDerivAt_halfMulAbs (x 1)).hasFDerivAt.comp x p1.hasFDerivAt)).differentiableAt
  · rw [hgrad]
    refine (LipschitzWith.of_dist_le_mul (K := ⟨2, by norm_num⟩) fun a b ↦ ?_).locallyLipschitz
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
    have h0 : |a 0| - |b 0| ≤ ‖a - b‖ := (abs_sub_abs_le_abs_sub (a 0) (b 0)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) (0 : Fin 2))
    have h0' : |b 0| - |a 0| ≤ ‖a - b‖ := (abs_sub_abs_le_abs_sub (b 0) (a 0)).trans
      (by simpa [Real.norm_eq_abs, abs_sub_comm] using PiLp.norm_apply_le (a - b) (0 : Fin 2))
    have h1 : |a 1| - |b 1| ≤ ‖a - b‖ := (abs_sub_abs_le_abs_sub (a 1) (b 1)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) (1 : Fin 2))
    have h1' : |b 1| - |a 1| ≤ ‖a - b‖ := (abs_sub_abs_le_abs_sub (b 1) (a 1)).trans
      (by simpa [Real.norm_eq_abs, abs_sub_comm] using PiLp.norm_apply_le (a - b) (1 : Fin 2))
    have ha0 : |(|a 0| - |b 0|)| ≤ ‖a - b‖ := abs_le.2 ⟨by linarith, by linarith⟩
    have ha1 : |(|a 1| - |b 1|)| ≤ ‖a - b‖ := abs_le.2 ⟨by linarith, by linarith⟩
    have hs0 : (|a 0| - |b 0|) ^ 2 ≤ ‖a - b‖ ^ 2 := by
      rw [← sq_abs (|a 0| - |b 0|)]; exact sq_le_sq' (by linarith [abs_nonneg (|a 0| - |b 0|)]) ha0
    have hs1 : (-|a 1| - -|b 1|) ^ 2 ≤ ‖a - b‖ ^ 2 := by
      rw [show -|a 1| - -|b 1| = -(|a 1| - |b 1|) by ring, neg_sq, ← sq_abs (|a 1| - |b 1|)]
      exact sq_le_sq' (by linarith [abs_nonneg (|a 1| - |b 1|)]) ha1
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsqrt : Real.sqrt ((|a 0| - |b 0|) ^ 2 + (-|a 1| - -|b 1|) ^ 2) ≤
        Real.sqrt ((2 : ℝ) ^ 2 * ‖a - b‖ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_; nlinarith [norm_nonneg (a - b)]
    rwa [Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · intro hd
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    have hγ0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ]
    have hγ : DifferentiableAt ℝ γ 0 := by
      have h1 : γ = fun t ↦ t • WithLp.toLp 2 ![(1 : ℝ), 0] := by
        ext t i; fin_cases i <;> simp [γ]
      rw [h1]; exact (differentiableAt_id).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hcomp1 : DifferentiableAt ℝ (fun t : ℝ ↦ gradient saddleC11 (γ t)) 0 :=
      (hγ0 ▸ hd : DifferentiableAt ℝ (gradient saddleC11) (γ 0)).comp 0 hγ
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ p0 (gradient saddleC11 (γ t))) 0 :=
      p0.differentiableAt.comp 0 hcomp1
    have heq : (fun t : ℝ ↦ p0 (gradient saddleC11 (γ t))) = fun t ↦ |t| := by
      ext t; rw [hgrad]; simp [p0, γ]
    rw [heq] at hcomp
    have hderiv := hcomp.hasDerivAt
    have hr := hderiv.tendsto_slope_zero_right
    have hl := hderiv.tendsto_slope_zero_left
    have h1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
      tendsto_nhds_unique (hr.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        simp [abs_of_pos ht, smul_eq_mul, ht.ne'])) tendsto_const_nhds
    have h2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
      tendsto_nhds_unique (hl.congr' (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ by
        simp [abs_of_neg ht, smul_eq_mul, ht.ne])) tendsto_const_nhds
    linarith

/-- Exact second-order symmetric subdifferential of `-asymQuad` at `0` in direction `1`:
`secondOrderSymmetricSubdiff (-asymQuad) 0 1 = Set.Icc (-2) (-1)`. -/
theorem secondOrderSymmetricSubdiff_neg_asymQuad_zero :
    secondOrderSymmetricSubdiff (-asymQuad) 0 1 = Set.Icc (-2 : ℝ) (-1) := by
  have hneg : secondOrderSymmetricSubdiff (-asymQuad) 0 1 =
      -(secondOrderSymmetricSubdiff asymQuad 0 1) := by
    have h1 := secondOrderSymmetricSubdiff_smul_left (isC11_asymQuad.1.isC11On isOpen_univ)
      (Set.mem_univ (0 : ℝ)) (-1) 1
    have hfn : (fun y ↦ (-1 : ℝ) * asymQuad y) = -asymQuad := by ext y; simp
    rw [hfn] at h1
    rw [h1]; ext x; simp
  rw [hneg, secondOrderSymmetricSubdiff_asymQuad_zero.1]
  ext x; simp only [Set.mem_neg, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- At `0` in direction `e2 1 1`, `secondOrderSymmetricSubdiff saddleC11 0 (e2 1 1)` equals
`innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0`, hence is nonconvex and strictly
contained in `clarkeGradSubdiff (fun x ↦ ⟪e2 1 1, gradient saddleC11 x⟫_ℝ) 0`. -/
theorem secondOrderSymmetricSubdiff_saddleC11_zero :
    secondOrderSymmetricSubdiff saddleC11 0 (e2 1 1) =
      innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 ∧
    ¬ Convex ℝ (secondOrderSymmetricSubdiff saddleC11 0 (e2 1 1)) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ secondOrderSymmetricSubdiff saddleC11 0 (e2 1 1) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      clarkeGradSubdiff (fun x ↦ ⟪e2 1 1, gradient saddleC11 x⟫_ℝ) 0 := by
  have heq : (fun x ↦ ⟪e2 1 1, gradient saddleC11 x⟫_ℝ) = saddleCusp := by
    ext x
    rw [gradient_saddleC11, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e2_def, saddleCusp_apply, sub_eq_add_neg]
  have hsub : secondOrderSymmetricSubdiff saddleC11 0 (e2 1 1) =
      innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 := by
    rw [secondOrderSymmetricSubdiff_def]
    congr 1; ext x; exact congrArg Real.toEReal (congrFun heq x)
  have hw := innerSymmetricSubdiff_saddleCusp_zero_strict_and_nonconvex
  refine ⟨hsub, ?_, ?_, ?_⟩
  · rw [hsub]; exact hw.2.2.2.2.2.2
  · rw [hsub]; exact hw.2.2.2.2.1
  · rw [heq]; exact hw.2.2.2.2.2.1

end SecondOrderWitnesses

end C11AndSecondOrder

end VariationalAnalysis
