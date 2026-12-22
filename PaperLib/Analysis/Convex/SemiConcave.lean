/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Semi-Concavity, Semi-Convexity, Alexandrov `T₂` Expansion, and `C^{1,1}` Monge–Ampère Area Formula

Finite-dimensional real inner product space theory of paraboloid semi-concavity and semi-convexity
built directly on `Mathlib` and `TauCeti`:

1. **Paraboloids, semi-concavity, and semi-convexity**: `TauCeti.IsSemiConcaveOn` and
   `TauCeti.IsSemiConvexOn`, algebra/closure rules, quadratic-shift convexity, and exact
   equivalences `TauCeti.isSemiConcaveOn_iff_convexOn` and `TauCeti.isSemiConvexOn_iff_convexOn`
   on open convex domains.
2. **Alexandrov a.e. `T₂` differentiability**: almost-everywhere second-order Taylor expansions
   for semi-convex (`TauCeti.IsSemiConvexOn.ae_existsUnique_isSymmetric_isLittleO`) and
   semi-concave (`TauCeti.IsSemiConcaveOn.ae_existsUnique_isSymmetric_isLittleO`) functions on open
   sets.
3. **`C¹` and `C^{1,1}` regularity and Monge–Ampère area formula**: differentiability, `C¹`
   continuity, local and global gradient Lipschitz bounds, a.e. second-order expansion, and the
   Aleksandrov Monge–Ampère determinant area formula
   `TauCeti.mongeAmpereMeasure_ite_apply_eq_setLIntegral_det_of_isSemiConcaveOn` for convex
   semi-concave functions.
4. **Non-vacuity and non-tautology witnesses**: explicit positive and negative witnesses for
   `IsSemiConcaveOn` and `IsSemiConvexOn` on arbitrary `[Nontrivial]` inner product spaces.

## Main declarations

* `TauCeti.IsSemiConcaveOn`, `TauCeti.isSemiConcaveOn_def`, `TauCeti.isSemiConcaveOn_iff`,
  `TauCeti.IsSemiConvexOn`, `TauCeti.isSemiConvexOn_def`, `TauCeti.isSemiConvexOn_iff`,
  `TauCeti.isSemiConvexOn_iff_exists`: paraboloid semi-concavity and semi-convexity.
* `TauCeti.IsSemiConcaveOn.convexOn_half_mul_norm_sq_sub`,
  `TauCeti.IsSemiConvexOn.convexOn_add_half_mul_norm_sq`,
  `TauCeti.isSemiConcaveOn_iff_convexOn`, `TauCeti.isSemiConvexOn_iff_convexOn`:
  equivalence with convexity of quadratic shifts.
* `TauCeti.IsSemiConvexOn.ae_existsUnique_isSymmetric_isLittleO`,
  `TauCeti.IsSemiConcaveOn.ae_existsUnique_isSymmetric_isLittleO`:
  Alexandrov a.e. `T₂` second-order Taylor expansion on open sets.
* `TauCeti.hasGradientAt_of_convexOn_of_paraboloid`,
  `TauCeti.contDiffOn_one_of_convexOn_of_differentiableOn`,
  `TauCeti.differentiableOn_of_convexOn_of_isSemiConcaveOn`,
  `TauCeti.eq_gradient_of_paraboloid`,
  `TauCeti.norm_gradient_sub_le_of_convexOn_of_paraboloid`,
  `TauCeti.lipschitzOnWith_gradient_of_convexOn_of_local_paraboloid`,
  `TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient`,
  `TauCeti.locallyLipschitzOn_gradient_of_convexOn_of_isSemiConcaveOn`:
  `C¹` and `C^{1,1}` regularity for convex semi-concave functions.
* `TauCeti.ae_differentiableAt_gradient_and_isLittleO_of_convexOn_of_isSemiConcaveOn`,
  `TauCeti.mongeAmpereMeasure_ite_apply_eq_setLIntegral_det_of_isSemiConcaveOn`:
  a.e. Hessian expansion and Monge–Ampère determinant area formula.
* `TauCeti.isSemiConcaveOn_norm_sq`, `TauCeti.not_isSemiConcaveOn_norm`,
  `TauCeti.isSemiConvexOn_norm_sq`, `TauCeti.not_isSemiConvexOn_neg_norm`:
  non-vacuity and non-tautology witnesses on `[Nontrivial E]`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

/-! ### Paraboloids, semi-concavity, and semi-convexity -/

section SemiConcaveBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K K' K₁ K₂ : ℝ} {Ω Ω' : Set E} {u v w : E → ℝ}

/-- A real function `w` on `Ω` is `K`-*semi-concave* if at every `x ∈ Ω` an upward paraboloid of
opening `K` touches `w` from above on `Ω`. -/
def IsSemiConcaveOn (K : ℝ) (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ p : E, ∀ y ∈ Ω, w y ≤ w x + ⟪p, y - x⟫ + (K / 2) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `IsSemiConcaveOn`. -/
theorem isSemiConcaveOn_def (K : ℝ) (Ω : Set E) (w : E → ℝ) :
    IsSemiConcaveOn K Ω w ↔
      ∀ x ∈ Ω, ∃ p : E, ∀ y ∈ Ω, w y ≤ w x + ⟪p, y - x⟫ + (K / 2) * ‖y - x‖ ^ 2 := Iff.rfl

@[simp, grind =]
theorem isSemiConcaveOn_iff :
    IsSemiConcaveOn K Ω w ↔
      ∀ x ∈ Ω, ∃ p : E, ∀ y ∈ Ω, w y ≤ w x + ⟪p, y - x⟫ + (K / 2) * ‖y - x‖ ^ 2 := Iff.rfl

/-- A real function `w` on `Ω` is `K`-*semi-convex* if `-w` is `K`-semi-concave on `Ω`. -/
def IsSemiConvexOn (K : ℝ) (Ω : Set E) (w : E → ℝ) : Prop := IsSemiConcaveOn K Ω (-w)

/-- Definitional unfolding of `IsSemiConvexOn`. -/
theorem isSemiConvexOn_def (K : ℝ) (Ω : Set E) (w : E → ℝ) :
    IsSemiConvexOn K Ω w ↔ IsSemiConcaveOn K Ω (-w) := Iff.rfl

@[simp, grind =]
theorem isSemiConvexOn_iff : IsSemiConvexOn K Ω w ↔ IsSemiConcaveOn K Ω (-w) := Iff.rfl

/-- Paraboloid characterization of `K`-semi-convexity. -/
theorem isSemiConvexOn_iff_exists :
    IsSemiConvexOn K Ω w ↔
      ∀ x ∈ Ω, ∃ p : E, ∀ y ∈ Ω, w x + ⟪p, y - x⟫ - (K / 2) * ‖y - x‖ ^ 2 ≤ w y := by
  simp only [isSemiConvexOn_iff, isSemiConcaveOn_iff, Pi.neg_apply]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨-p, fun y hy ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨-p, fun y hy ↦ ?_⟩⟩ <;> (have := hp y hy; rw [inner_neg_left] at *; linarith)

/-- Semi-concavity is monotone in `K`. -/
theorem IsSemiConcaveOn.mono (hw : IsSemiConcaveOn K Ω w) (hK : K ≤ K') :
    IsSemiConcaveOn K' Ω w := fun x hx ↦
  let ⟨p, hp⟩ := hw x hx; ⟨p, fun y hy ↦ (hp y hy).trans (by gcongr)⟩

/-- Semi-concavity restricts to subsets. -/
theorem IsSemiConcaveOn.subset (hw : IsSemiConcaveOn K Ω w) (hΩ : Ω' ⊆ Ω) :
    IsSemiConcaveOn K Ω' w := fun x hx ↦
  let ⟨p, hp⟩ := hw x (hΩ hx); ⟨p, fun y hy ↦ hp y (hΩ hy)⟩

/-- Semi-convexity is monotone in `K`. -/
theorem IsSemiConvexOn.mono (hw : IsSemiConvexOn K Ω w) (hK : K ≤ K') :
    IsSemiConvexOn K' Ω w := IsSemiConcaveOn.mono hw hK

/-- Semi-convexity restricts to subsets. -/
theorem IsSemiConvexOn.subset (hw : IsSemiConvexOn K Ω w) (hΩ : Ω' ⊆ Ω) :
    IsSemiConvexOn K Ω' w := IsSemiConcaveOn.subset hw hΩ

/-- Negating a semi-concave function yields a semi-convex function. -/
theorem IsSemiConcaveOn.neg (hw : IsSemiConcaveOn K Ω w) : IsSemiConvexOn K Ω (-w) := by
  simpa only [isSemiConvexOn_iff, neg_neg] using hw

/-- Negating a semi-convex function yields a semi-concave function. -/
theorem IsSemiConvexOn.neg (hw : IsSemiConvexOn K Ω w) : IsSemiConcaveOn K Ω (-w) := hw

/-- The sum of semi-concave functions is semi-concave with summed constants. -/
theorem IsSemiConcaveOn.add (hv : IsSemiConcaveOn K₁ Ω v) (hw : IsSemiConcaveOn K₂ Ω w) :
    IsSemiConcaveOn (K₁ + K₂) Ω (v + w) := fun x hx ↦ by
  obtain ⟨p₁, hp₁⟩ := hv x hx; obtain ⟨p₂, hp₂⟩ := hw x hx
  refine ⟨p₁ + p₂, fun y hy ↦ ?_⟩
  simp only [Pi.add_apply, inner_add_left]; linarith [hp₁ y hy, hp₂ y hy]

/-- The sum of semi-convex functions is semi-convex with summed constants. -/
theorem IsSemiConvexOn.add (hu : IsSemiConvexOn K₁ Ω u) (hw : IsSemiConvexOn K₂ Ω w) :
    IsSemiConvexOn (K₁ + K₂) Ω (u + w) := by
  rw [isSemiConvexOn_iff, neg_add]; exact IsSemiConcaveOn.add hu hw

/-- The difference of a semi-concave function and a semi-convex function is semi-concave. -/
theorem IsSemiConcaveOn.sub_isSemiConvexOn (hv : IsSemiConcaveOn K₁ Ω v)
    (hu : IsSemiConvexOn K₂ Ω u) : IsSemiConcaveOn (K₁ + K₂) Ω (v - u) :=
  sub_eq_add_neg v u ▸ hv.add hu.neg

/-- The difference of a semi-convex function and a semi-concave function is semi-convex. -/
theorem IsSemiConvexOn.sub_isSemiConcaveOn (hu : IsSemiConvexOn K₁ Ω u)
    (hv : IsSemiConcaveOn K₂ Ω v) : IsSemiConvexOn (K₁ + K₂) Ω (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Adding a constant preserves semi-concavity. -/
theorem IsSemiConcaveOn.const_add (hw : IsSemiConcaveOn K Ω w) (c : ℝ) :
    IsSemiConcaveOn K Ω (fun x ↦ c + w x) := fun x hx ↦
  let ⟨p, hp⟩ := hw x hx; ⟨p, fun y hy ↦ by linarith [hp y hy]⟩

/-- Scaling a semi-concave function by a nonnegative constant scales the opening constant. -/
theorem IsSemiConcaveOn.smul (hw : IsSemiConcaveOn K Ω w) {c : ℝ} (hc : 0 ≤ c) :
    IsSemiConcaveOn (c * K) Ω (fun x ↦ c * w x) := fun x hx ↦
  let ⟨p, hp⟩ := hw x hx; ⟨c • p, fun y hy ↦ by rw [real_inner_smul_left]; nlinarith [hp y hy]⟩

private theorem paraboloid_iff_quad_sub (K : ℝ) (w : E → ℝ) (x y p : E) :
    w y ≤ w x + ⟪p, y - x⟫ + (K / 2) * ‖y - x‖ ^ 2 ↔
      ((K / 2) * ‖x‖ ^ 2 - w x) + ⟪y - x, K • x - p⟫ ≤ (K / 2) * ‖y‖ ^ 2 - w y := by
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    have := norm_add_sq_real x (y - x); rw [add_sub_cancel] at this; linarith
  have hin : ⟪y - x, K • x - p⟫ = K * ⟪x, y - x⟫ - ⟪p, y - x⟫ := by
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_comm (y - x) x, real_inner_comm (y - x) p]
  rw [hnorm, hin]; constructor <;> intro h <;> linarith

/-- A `K`-semi-concave function on convex `Ω` makes `x ↦ (K / 2) * ‖x‖ ^ 2 - w x` convex. -/
theorem IsSemiConcaveOn.convexOn_half_mul_norm_sq_sub (hΩ : Convex ℝ Ω)
    (hw : IsSemiConcaveOn K Ω w) : ConvexOn ℝ Ω (fun x ↦ (K / 2) * ‖x‖ ^ 2 - w x) := by
  refine ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  obtain ⟨p, hp⟩ := hw z (hΩ hx hy ha hb hab)
  have hgx := (paraboloid_iff_quad_sub K w z x p).1 (hp x hx)
  have hgy := (paraboloid_iff_quad_sub K w z y p).1 (hp y hy)
  have hlin : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = z - (a + b) • z := by simp only [z]; module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hzero : a * ⟪x - z, K • z - p⟫ + b * ⟪y - z, K • z - p⟫ = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hlin, inner_zero_left]
  simp only [smul_eq_mul]
  have hsum : a * ((K / 2) * ‖z‖ ^ 2 - w z) + b * ((K / 2) * ‖z‖ ^ 2 - w z) =
      (K / 2) * ‖z‖ ^ 2 - w z := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hgx ha, mul_le_mul_of_nonneg_left hgy hb]

/-- A `K`-semi-convex function on convex `Ω` makes `x ↦ w x + (K / 2) * ‖x‖ ^ 2` convex. -/
theorem IsSemiConvexOn.convexOn_add_half_mul_norm_sq (hΩ : Convex ℝ Ω)
    (hw : IsSemiConvexOn K Ω w) : ConvexOn ℝ Ω (fun x ↦ w x + (K / 2) * ‖x‖ ^ 2) :=
  (IsSemiConcaveOn.convexOn_half_mul_norm_sq_sub hΩ hw).congr fun x _ ↦ by
    simp only [Pi.neg_apply, sub_neg_eq_add]; ring

/-- On an open convex subset of finite-dimensional `E`, `K`-semi-concavity of `w` is equivalent to
convexity of `x ↦ (K / 2) * ‖x‖ ^ 2 - w x`. -/
theorem isSemiConcaveOn_iff_convexOn [FiniteDimensional ℝ E] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) :
    IsSemiConcaveOn K Ω w ↔ ConvexOn ℝ Ω (fun x ↦ (K / 2) * ‖x‖ ^ 2 - w x) := by
  refine ⟨fun hw ↦ hw.convexOn_half_mul_norm_sq_sub hΩc, fun hconv x hx ↦ ?_⟩
  obtain ⟨q, hq⟩ := hconv.exists_forall_add_inner_le hΩo hx
  exact ⟨K • x - q, fun y hy ↦ (paraboloid_iff_quad_sub K w x y (K • x - q)).2
    (by simpa only [sub_sub_cancel] using hq y hy)⟩

/-- On an open convex subset of finite-dimensional `E`, `K`-semi-convexity of `w` is equivalent to
convexity of `x ↦ w x + (K / 2) * ‖x‖ ^ 2`. -/
theorem isSemiConvexOn_iff_convexOn [FiniteDimensional ℝ E] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) :
    IsSemiConvexOn K Ω w ↔ ConvexOn ℝ Ω (fun x ↦ w x + (K / 2) * ‖x‖ ^ 2) := by
  rw [isSemiConvexOn_iff, isSemiConcaveOn_iff_convexOn hΩo hΩc]
  exact iff_of_eq (congrArg (ConvexOn ℝ Ω) (funext fun x ↦ by simp only [Pi.neg_apply]; ring))

end SemiConcaveBasic

/-! ### Alexandrov a.e. second-order differentiability for semi-convex and semi-concave functions -/

section SemiConcaveAlexandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasGradientAt_half_mul_norm_sq (K : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ (K / 2) * ‖z‖ ^ 2) (K • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((HasFDerivAt.norm_sq (hasFDerivAt_id x)).const_mul (K / 2)).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, id_eq]; ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Alexandrov's theorem for semi-convex functions on open sets.** -/
theorem IsSemiConvexOn.ae_existsUnique_isSymmetric_isLittleO {K : ℝ} {Ω : Set E} {w : E → ℝ}
    (hΩ : IsOpen Ω) (hw : IsSemiConvexOn K Ω w) :
    ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ w x ∧ ∃! A : E →L[ℝ] E, A.IsSymmetric ∧
      (A + K • ContinuousLinearMap.id ℝ E).IsPositive ∧
      (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫ - ⟪A (x' - x), x' - x⟫ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
  choose r hr hrΩ using fun x : Ω ↦ Metric.isOpen_iff.1 hΩ x.val x.property
  obtain ⟨c, hc, hΩeq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : Ω ↦ ball x.val (r x))
    fun _ ↦ isOpen_ball
  have hΩsub : Ω ⊆ ⋃ x ∈ c, ball x.val (r x) := by
    rw [hΩeq]; exact fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  have hballs : ∀ x ∈ c, ∀ᵐ z ∂μ, z ∈ ball x.val (r x) →
      DifferentiableAt ℝ (fun y ↦ w y + (K / 2) * ‖y‖ ^ 2) z ∧
      ∃! B : E →L[ℝ] E, B.IsPositive ∧
        (fun x' ↦ (w x' + (K / 2) * ‖x'‖ ^ 2) - (w z + (K / 2) * ‖z‖ ^ 2) -
            ⟪∇ (fun y ↦ w y + (K / 2) * ‖y‖ ^ 2) z, x' - z⟫ - ⟪B (x' - z), x' - z⟫ / 2)
          =o[𝓝 z] fun x' ↦ ‖x' - z‖ ^ 2 := fun x _ ↦
    ((hw.subset (hrΩ x)).convexOn_add_half_mul_norm_sq
      (convex_ball x.val (r x))).ae_existsUnique_isPositive_isLittleO
  filter_upwards [(ae_ball_iff hc).2 hballs] with z hz hzΩ
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hΩsub hzΩ)
  obtain ⟨hdiff, B, ⟨hBpos, hBT⟩, -⟩ := hz x hx hzx
  have hq := hasGradientAt_half_mul_norm_sq K z
  have hwd : DifferentiableAt ℝ w z :=
    (hdiff.sub hq.differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  have hgrad : ∇ (fun y ↦ w y + (K / 2) * ‖y‖ ^ 2) z = ∇ w z + K • z :=
    HasGradientAt.gradient (by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact hwd.hasGradientAt.hasFDerivAt.add hq.hasFDerivAt)
  set A : E →L[ℝ] E := B - K • ContinuousLinearMap.id ℝ E
  have hAsym : A.IsSymmetric :=
    hBpos.isSymmetric.sub fun u v ↦ by simp [real_inner_smul_left, real_inner_smul_right]
  have hT : (fun x' ↦ w x' - w z - ⟪∇ w z, x' - z⟫ - ⟪A (x' - z), x' - z⟫ / 2)
      =o[𝓝 z] fun x' ↦ ‖x' - z‖ ^ 2 := by
    refine hBT.congr_left fun x' ↦ ?_
    have hnorm : ‖x'‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, x' - z⟫ + ‖x' - z‖ ^ 2 := by
      have := norm_add_sq_real z (x' - z); rw [add_sub_cancel] at this; linarith
    have hself : ⟪x' - z, x' - z⟫ = ‖x' - z‖ ^ 2 := real_inner_self_eq_norm_sq _
    simp only [A, hgrad, _root_.sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_sub_left, real_inner_smul_left, hself, hnorm]; ring
  exact ⟨hwd, A, ⟨hAsym, by simpa only [A, sub_add_cancel] using hBpos, hT⟩, fun A' hA' ↦
    eq_of_isSymmetric_of_isLittleO hA'.1 hAsym hA'.2.2 hT⟩

/-- **Alexandrov's theorem for semi-concave functions on open sets.** -/
theorem IsSemiConcaveOn.ae_existsUnique_isSymmetric_isLittleO {K : ℝ} {Ω : Set E} {w : E → ℝ}
    (hΩ : IsOpen Ω) (hw : IsSemiConcaveOn K Ω w) :
    ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ w x ∧ ∃! A : E →L[ℝ] E, A.IsSymmetric ∧
      (K • ContinuousLinearMap.id ℝ E - A).IsPositive ∧
      (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫ - ⟪A (x' - x), x' - x⟫ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
  filter_upwards [hw.neg.ae_existsUnique_isSymmetric_isLittleO (μ := μ) hΩ] with x hx hxΩ
  obtain ⟨hdiff, B, ⟨hBsym, hBpos, hBT⟩, -⟩ := hx hxΩ
  have hwd : DifferentiableAt ℝ w x := by simpa only [neg_neg] using hdiff.neg
  have hgrad : ∇ (-w) x = -∇ w x :=
    HasGradientAt.gradient (by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact hwd.hasGradientAt.hasFDerivAt.neg)
  have hnegBsym : (-B).IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe, _root_.neg_apply, inner_neg_left, inner_neg_right]
    exact congrArg Neg.neg (hBsym u v)
  have hT : (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫ - ⟪(-B) (x' - x), x' - x⟫ / 2)
      =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 :=
    hBT.neg_left.congr_left fun x' ↦ by
      simp only [Pi.neg_apply, hgrad, _root_.neg_apply, inner_neg_left]; ring
  exact ⟨hwd, -B, ⟨hnegBsym, by simpa only [sub_neg_eq_add, add_comm] using hBpos, hT⟩,
    fun A' hA' ↦ eq_of_isSymmetric_of_isLittleO hA'.1 hnegBsym hA'.2.2 hT⟩

end SemiConcaveAlexandrov

/-! ### `C^{1,1}` regularity and Monge–Ampère area formula for convex semi-concave functions -/

section ConvexSemiConcave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex function locally touched from above by a paraboloid at `x ∈ U` is differentiable at
`x` with gradient equal to the touching slope. -/
theorem hasGradientAt_of_convexOn_of_paraboloid {U : Set E} {u : E → ℝ} {x p : E} {K : ℝ}
    (hU : IsOpen U) (hu : ConvexOn ℝ U u) (hx : x ∈ U)
    (hpar : ∀ᶠ y in 𝓝 x, u y ≤ u x + ⟪p, y - x⟫ + (K / 2) * ‖y - x‖ ^ 2) :
    HasGradientAt u p x := by
  obtain ⟨q, hq⟩ := hu.exists_forall_add_inner_le hU hx
  have hqp : p = q := by
    by_contra hne
    set d := p - q
    have hd : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
    have hlim : Tendsto (fun t : ℝ ↦ x - t • d) (𝓝[>] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖d‖ ^ 2 ≤ (K / 2) * t * ‖d‖ ^ 2 := by
      filter_upwards [hlim.eventually (hpar.and (hU.eventually_mem hx)),
        self_mem_nhdsWithin] with t ⟨hp, htU⟩ (ht : 0 < t)
      have h1 := hq (x - t • d) htU; rw [sub_sub_cancel_left] at h1 hp
      have h2 : 0 ≤ ⟪p - q, -(t • d)⟫ + (K / 2) * ‖-(t • d)‖ ^ 2 := by
        rw [inner_sub_left, real_inner_comm (-(t • d)) q] at *; linarith
      simp only [d, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h2 ⊢
      exact le_of_mul_le_mul_left (by nlinarith) ht
    have hlim0 : Tendsto (fun t : ℝ ↦ (K / 2) * t * ‖d‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    linarith [ge_of_tendsto hlim0 hev]
  subst hqp; rw [hasGradientAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  set M := max K 0 + 1; have hM : 0 < M := by positivity
  filter_upwards [hpar, hU.eventually_mem hx,
    Metric.ball_mem_nhds x (show 0 < 2 * ε / M by positivity)] with y hy hyU hyB
  have hlo : 0 ≤ u y - u x - ⟪p, y - x⟫ := by
    have := hq y hyU; rw [real_inner_comm] at this; linarith
  have hKM : K ≤ M := (le_max_left K 0).trans (le_add_of_nonneg_right zero_le_one)
  have hy_norm : ‖y - x‖ ≤ 2 * ε / M := by rw [← dist_eq_norm]; exact (mem_ball.1 hyB).le
  rw [Real.norm_eq_abs, abs_of_nonneg hlo]
  calc u y - u x - ⟪p, y - x⟫ ≤ (M / 2) * ‖y - x‖ ^ 2 := by nlinarith [sq_nonneg ‖y - x‖]
    _ = (M / 2 * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ ε * ‖y - x‖ := by
      gcongr; exact (mul_le_mul_of_nonneg_left hy_norm (by positivity)).trans_eq (by field_simp)

/-- A convex function differentiable on an open subset `V ⊆ U` is `C¹` on `V`. -/
theorem contDiffOn_one_of_convexOn_of_differentiableOn {U V : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (hu : ConvexOn ℝ U u)
    (hd : DifferentiableOn ℝ u V) : ContDiffOn ℝ 1 u V := by
  classical
  set f : E → EReal := fun z ↦ if z ∈ U then (u z : EReal) else ⊤
  have hconv_f : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hu
  have hf_eq : ∀ z ∈ V, (fun z' ↦ (f z').toReal) =ᶠ[𝓝 z] u := fun z hz ↦
    eventually_of_mem (hU.mem_nhds (hVU hz)) fun z' hz' ↦ by simp [f, hz']
  have hgrad_cont : ContinuousOn (∇ u) V := fun x hx ↦ by
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε ↦ ?_)
    have hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤ :=
      eventually_of_mem (hU.mem_nhds (hVU hx)) fun z hz ↦ by simp [f, hz]
    have hgd : HasGradientAt (fun z' ↦ (f z').toReal) (∇ u x) x := by
      rw [← (hf_eq x hx).gradient_eq]
      exact (((hd x hx).differentiableAt (hV.mem_nhds hx)).congr_of_eventuallyEq
        (hf_eq x hx)).hasGradientAt
    obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.1
      ((eventually_subdifferentialNhds.1
        ((tendsto_snd_subdifferentialNhds hdom hgd).eventually
          (Metric.ball_mem_nhds (∇ u x) hε))).and (hV.eventually_mem hx))
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩; obtain ⟨hcl, hyV⟩ := hclose hy
    have hduy : DifferentiableAt ℝ (fun z' ↦ (f z').toReal) y :=
      ((hd y hyV).differentiableAt (hV.mem_nhds hyV)).congr_of_eventuallyEq (hf_eq y hyV)
    have hmem : ∇ u y ∈ subdifferential (innerₗ E) f y := by
      rw [← (hf_eq y hyV).gradient_eq]
      exact gradient_toReal_mem_subdifferential hconv_f ite_ne_bot (by simp [f, hVU hyV]) hduy
    exact hcl (∇ u y) hmem
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hV]
  refine ⟨hd, by simp, contDiffOn_zero.2 ?_⟩
  refine ContinuousOn.congr ((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn
    hgrad_cont) fun x hx ↦ ?_
  exact ((hd x hx).differentiableAt (hV.mem_nhds hx)).hasGradientAt.hasFDerivAt.fderiv

/-- A convex function that is `K`-semi-concave on open `V ⊆ U` is differentiable on `V`. -/
theorem differentiableOn_of_convexOn_of_isSemiConcaveOn {U V : Set E} {u : E → ℝ} {K : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (hu : ConvexOn ℝ U u)
    (hsemi : IsSemiConcaveOn K V u) : DifferentiableOn ℝ u V := fun x hx ↦
  let ⟨_, hp⟩ := hsemi x hx
  (hasGradientAt_of_convexOn_of_paraboloid hU hu (hVU hx)
    (eventually_of_mem (hV.mem_nhds hx) hp)).differentiableAt.differentiableWithinAt

/-- At a differentiability point, any upper paraboloid slope equals the gradient. -/
theorem eq_gradient_of_paraboloid {u : E → ℝ} {x p : E} {K : ℝ} (hd : DifferentiableAt ℝ u x)
    (hpar : ∀ᶠ y in 𝓝 x, u y ≤ u x + ⟪p, y - x⟫ + (K / 2) * ‖y - x‖ ^ 2) : p = ∇ u x := by
  by_contra hne; set d := p - ∇ u x
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hlim : Tendsto (fun t : ℝ ↦ x - t • d) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have hgrad := (hasGradientAt_iff_isLittleO.1 hd.hasGradientAt).bound
    (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖d‖ ^ 2 / 2 ≤ (K / 2) * t * ‖d‖ ^ 2 := by
    filter_upwards [hlim.eventually (hpar.and hgrad), self_mem_nhdsWithin] with t ⟨hp, hg⟩ ht
    have htpos : 0 < t := ht; rw [sub_sub_cancel_left] at hp hg
    have hg1 := (abs_le.1 (Real.norm_eq_abs _ ▸ hg)).1
    simp only [norm_neg, norm_smul, Real.norm_of_nonneg htpos.le, inner_neg_right,
      real_inner_smul_right] at hp hg1
    have hdiff : ⟪∇ u x, d⟫ - ⟪p, d⟫ = -‖d‖ ^ 2 := by
      rw [← inner_sub_left, ← neg_sub p, inner_neg_left, real_inner_self_eq_norm_sq]
    exact le_of_mul_le_mul_left (by nlinarith) htpos
  have hlim0 : Tendsto (fun t : ℝ ↦ (K / 2) * t * ‖d‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  linarith [ge_of_tendsto hlim0 hev]

/-- **Local Lipschitz bound for the gradient of a convex semi-concave function.** -/
theorem norm_gradient_sub_le_of_convexOn_of_paraboloid {U : Set E} {u : E → ℝ} {x y : E} {K : ℝ}
    (hU : IsOpen U) (hu : ConvexOn ℝ U u) (hK : 0 ≤ K) (hx : x ∈ U) (hy : y ∈ U)
    (hball : closedBall y ‖y - x‖ ⊆ U)
    (hpx : u y ≤ u x + ⟪∇ u x, y - x⟫ + (K / 2) * ‖y - x‖ ^ 2)
    (hpy : ∀ z ∈ closedBall y ‖y - x‖, u z ≤ u y + ⟪∇ u y, z - y⟫ + (K / 2) * ‖z - y‖ ^ 2)
    (hdx : DifferentiableAt ℝ u x) : ‖∇ u x - ∇ u y‖ ≤ K * ‖x - y‖ := by
  set d := ∇ u x - ∇ u y
  rcases eq_or_ne d 0 with hd0 | hd0
  · rw [hd0, norm_zero]; exact mul_nonneg hK (norm_nonneg _)
  rcases eq_or_ne x y with rfl | hxy
  · simp [d]
  have hxy_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set w := (‖y - x‖ / ‖d‖) • d
  have hw_norm : ‖w‖ = ‖y - x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd_pos.ne']
  have hyw_ball : y + w ∈ closedBall y ‖y - x‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw_norm]
  have hconv : u x + ⟪∇ u x, y + w - x⟫ ≤ u (y + w) := by
    classical
    have heq : (fun z ↦ (if z ∈ U then (u z : EReal) else ⊤).toReal) =ᶠ[𝓝 x] u :=
      eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by simp [hz]
    have hsub := gradient_toReal_mem_subdifferential (convexOn_iff_convex_epigraph_ite.1 hu)
      ite_ne_bot (by simp [hx]) (hdx.congr_of_eventuallyEq heq)
    rw [heq.gradient_eq] at hsub
    simpa only [innerₗ_apply_apply, real_inner_comm (y + w - x)] using
      (mem_subdifferential_ite_iff (innerₗ E) hx).1 hsub (y + w) (hball hyw_ball)
  have h2 := hpy (y + w) hyw_ball; rw [add_sub_cancel_left, hw_norm] at h2
  have hinner : ⟪d, w⟫ = ‖y - x‖ * ‖d‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  rw [show y + w - x = (y - x) + w by abel, inner_add_right] at hconv
  have hdw : ⟪d, w⟫ = ⟪∇ u x, w⟫ - ⟪∇ u y, w⟫ := inner_sub_left _ _ _
  rw [norm_sub_rev x y]; exact le_of_mul_le_mul_left (by nlinarith) hxy_pos

/-- **Lipschitz gradient on convex subsets with positive margin.** -/
theorem lipschitzOnWith_gradient_of_convexOn_of_local_paraboloid {U V S : Set E} {u : E → ℝ}
    {K δ : ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hS : Convex ℝ S) (hSV : S ⊆ V) (hVU : V ⊆ U) (hdiff : ∀ x ∈ V, DifferentiableAt ℝ u x)
    (hball : ∀ x ∈ V, closedBall x δ ⊆ U)
    (hpar : ∀ x ∈ V, ∀ z ∈ closedBall x δ, u z ≤ u x + ⟪∇ u x, z - x⟫ + (K / 2) * ‖z - x‖ ^ 2) :
    LipschitzOnWith K.toNNReal (∇ u) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal K hK, dist_eq_norm, dist_eq_norm]
  obtain ⟨N, hN⟩ := exists_nat_gt (‖y - x‖ / δ)
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hN; linarith [div_nonneg (norm_nonneg (y - x)) hδ.le]
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  set p : ℕ → E := fun k ↦ x + ((k : ℝ) / N) • (y - x)
  have hp_mem : ∀ k ≤ N, p k ∈ S := fun k hk ↦ hS.add_smul_sub_mem hx hy
    ⟨div_nonneg (Nat.cast_nonneg k) hNreal.le, (div_le_one hNreal).2 (Nat.cast_le.2 hk)⟩
  have hp_diff : ∀ k < N, p (k + 1) - p k = (N : ℝ)⁻¹ • (y - x) := fun k _ ↦ by
    simp only [p, add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; field_simp; ring
  have hp_step_norm : ∀ k < N, ‖p (k + 1) - p k‖ ≤ δ := fun k hk ↦ by
    rw [hp_diff k hk, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNreal.le), inv_mul_eq_div]
    exact ((div_lt_iff₀ hNreal).2 ((div_lt_iff₀ hδ).1 hN |>.trans_eq (mul_comm _ _))).le
  have hstep : ∀ k < N, ‖∇ u (p k) - ∇ u (p (k + 1))‖ ≤ K * ((N : ℝ)⁻¹ * ‖y - x‖) := fun k hk ↦ by
    have hkS := hp_mem k hk.le; have hk1S := hp_mem (k + 1) hk; have hle := hp_step_norm k hk
    have hlip := norm_gradient_sub_le_of_convexOn_of_paraboloid hU hu hK
      (hVU (hSV hkS)) (hVU (hSV hk1S))
      ((closedBall_subset_closedBall hle).trans (hball _ (hSV hk1S)))
      (hpar _ (hSV hkS) _ (by rw [mem_closedBall, dist_eq_norm]; exact hle))
      (fun z hz ↦ hpar _ (hSV hk1S) z (closedBall_subset_closedBall hle hz)) (hdiff _ (hSV hkS))
    rwa [norm_sub_rev (p k) (p (k + 1)), hp_diff k hk, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hNreal.le)] at hlip
  have htele : ∇ u x - ∇ u y = ∑ k ∈ Finset.range N, (∇ u (p k) - ∇ u (p (k + 1))) := by
    simpa [p, div_self hNreal.ne'] using (Finset.sum_range_sub' (fun k ↦ ∇ u (p k)) N).symm
  calc ‖∇ u x - ∇ u y‖ = ‖∑ k ∈ Finset.range N, (∇ u (p k) - ∇ u (p (k + 1)))‖ := by rw [htele]
    _ ≤ ∑ k ∈ Finset.range N, ‖∇ u (p k) - ∇ u (p (k + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, (K * ((N : ℝ)⁻¹ * ‖y - x‖)) :=
      Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.1 hk)
    _ = K * ‖x - y‖ := by simp [norm_sub_rev y x]; field_simp

/-- A differentiable function on convex `S` with `K`-Lipschitz gradient is `K`-semi-concave. -/
theorem isSemiConcaveOn_of_lipschitzOnWith_gradient {S : Set E} {u : E → ℝ} {K : ℝ≥0}
    (hS : Convex ℝ S) (hdiff : ∀ x ∈ S, DifferentiableAt ℝ u x)
    (hlip : LipschitzOnWith K (∇ u) S) : IsSemiConcaveOn (K : ℝ) S u := by
  intro x hx; refine ⟨∇ u x, fun y hy ↦ ?_⟩
  set v := y - x
  set g : ℝ → ℝ := fun t ↦
    ((K : ℝ) / 2) * t ^ 2 * ‖v‖ ^ 2 - (u (x + t • v) - u x - t * ⟪∇ u x, v⟫)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ S := fun t ht ↦ hS.add_smul_sub_mem hx hy ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((K : ℝ) * t * ‖v‖ ^ 2 - ⟪∇ u (x + t • v) - ∇ u x, v⟫) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hu_t : HasDerivAt (fun s : ℝ ↦ u (x + s • v)) ⟪∇ u (x + t • v), v⟫ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hdiff _ (hmem t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    have h1 : HasDerivAt (fun s : ℝ ↦ ((K : ℝ) / 2) * s ^ 2 * ‖v‖ ^ 2)
        ((K : ℝ) * t * ‖v‖ ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).const_mul ((K : ℝ) / 2)).mul_const (‖v‖ ^ 2)) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ u (x + s • v) - u x - s * ⟪∇ u x, v⟫)
        (⟪∇ u (x + t • v), v⟫ - ⟪∇ u x, v⟫) t := by
      have hsub := (hu_t.sub_const (u x)).sub ((hasDerivAt_id t).mul_const ⟪∇ u x, v⟫)
      rwa [one_mul] at hsub
    have h12 := h1.sub h2; rwa [← inner_sub_left] at h12
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht; rw [(hderiv t ht').deriv]
    have hdist := hlip.dist_le_mul (x + t • v) (hmem t ht') x hx
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht'.1] at hdist
    linarith [(real_inner_le_norm (∇ u (x + t • v) - ∇ u x) v).trans
      (by nlinarith [norm_nonneg v] : ‖∇ u (x + t • v) - ∇ u x‖ * ‖v‖ ≤ (K : ℝ) * t * ‖v‖ ^ 2)]
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [g, zero_pow two_ne_zero, mul_zero, zero_mul, zero_smul, add_zero, sub_self,
    one_pow, mul_one, one_smul, v, add_sub_cancel] at h01
  linarith

/-- If `u` is convex on open `U` and `K`-semi-concave on open `V ⊆ U`, then `∇ u` is locally
Lipschitz on `V`. -/
theorem locallyLipschitzOn_gradient_of_convexOn_of_isSemiConcaveOn {U V : Set E} {u : E → ℝ}
    {K : ℝ} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (hu : ConvexOn ℝ U u)
    (hsemi : IsSemiConcaveOn K V u) : LocallyLipschitzOn V (∇ u) := by
  have hsemi' : IsSemiConcaveOn (max K 0) V u := hsemi.mono (le_max_left K 0)
  have hdiff := differentiableOn_of_convexOn_of_isSemiConcaveOn hU hV hVU hu hsemi'
  have hpar : ∀ x ∈ V, ∀ z ∈ V, u z ≤ u x + ⟪∇ u x, z - x⟫ + (max K 0 / 2) * ‖z - x‖ ^ 2 := by
    intro x hx; obtain ⟨p, hp⟩ := hsemi' x hx
    rwa [← eq_gradient_of_paraboloid ((hdiff x hx).differentiableAt (hV.mem_nhds hx))
      (eventually_of_mem (hV.mem_nhds hx) hp)]
  intro x hx; obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.1 hV x hx
  refine ⟨(max K 0).toNNReal, ball x (r / 3),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), ?_⟩
  refine lipschitzOnWith_gradient_of_convexOn_of_local_paraboloid (V := ball x (r / 2))
    (K := max K 0) (δ := r / 3) hU hu (le_max_right K 0) (by positivity)
    (convex_ball x (r / 3)) (ball_subset_ball (by linarith))
    ((ball_subset_ball (by linarith)).trans (hballV.trans hVU))
    (fun z hz ↦ (hdiff z (hballV (ball_subset_ball (by linarith) hz))).differentiableAt
      (hV.mem_nhds (hballV (ball_subset_ball (by linarith) hz))))
    (fun z hz ↦ (closedBall_subset_ball' (by linarith [mem_ball.1 hz]) :
      closedBall z (r / 3) ⊆ ball x r).trans (hballV.trans hVU))
    fun z hz w hw ↦ hpar z (hballV (ball_subset_ball (by linarith) hz)) w
      (hballV (closedBall_subset_ball' (by linarith [mem_ball.1 hz]) hw))

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem addHaar_image_eq_zero_of_locallyLipschitzOn {V s : Set E} {f : E → E}
    (hf : LocallyLipschitzOn V f) (hsV : s ⊆ V) (hs : μ s = 0) : μ (f '' s) = 0 := by
  have hloc : ∀ y ∈ V, ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ K, LipschitzOnWith K f (V ∩ U) := fun y hy ↦ by
    obtain ⟨K, t, ht, hK⟩ := hf hy; obtain ⟨U, hU, hyU, hUt⟩ := mem_nhdsWithin.1 ht
    exact ⟨U, hU, hyU, K, hK.mono ((inter_comm V U).subset.trans hUt)⟩
  choose! U hU hyU K hK using hloc
  obtain ⟨c, hcV, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun y ↦ V ∩ U y) fun y hy ↦ inter_mem_nhdsWithin V ((hU y hy).mem_nhds (hyU y hy))
  have hsub : s ⊆ ⋃ y ∈ c, s ∩ (V ∩ U y) := fun x hx ↦
    let ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (hsV hx)); mem_iUnion₂.2 ⟨y, hy, hx, hxy⟩
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_iUnion₂]
  exact (measure_biUnion_null_iff hc).2 fun y hy ↦
    ((hK y (hcV hy)).mono inter_subset_right).addHaar_image_eq_zero μ μ le_rfl
      (measure_mono_null inter_subset_left hs)

/-- **Second-order Taylor expansion at a.e. point of a convex semi-concave function.** -/
theorem ae_differentiableAt_gradient_and_isLittleO_of_convexOn_of_isSemiConcaveOn
    {U V : Set E} {u : E → ℝ} {K : ℝ} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hu : ConvexOn ℝ U u) (hsemi : IsSemiConcaveOn K V u) :
    ∀ᵐ x ∂μ, x ∈ V → DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (∇ u) x ∧
      (fderiv ℝ (∇ u) x).IsPositive ∧
      (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫ - ⟪fderiv ℝ (∇ u) x (x' - x), x' - x⟫ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
  classical
  have hdiff := differentiableOn_of_convexOn_of_isSemiConcaveOn hU hV hVU hu hsemi
  have hlip := locallyLipschitzOn_gradient_of_convexOn_of_isSemiConcaveOn hU hV hVU hu hsemi
  filter_upwards [hlip.ae_differentiableAt_of_mem (μ := μ) hV] with x hx hxV
  have hdu : DifferentiableAt ℝ u x := (hdiff x hxV).differentiableAt (hV.mem_nhds hxV)
  have hdG : DifferentiableAt ℝ (∇ u) x := hx hxV
  have hpos : (fderiv ℝ (∇ u) x).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).1
      (hu.isPositive_of_hasFDerivAt_gradient (hU.mem_nhds (hVU hxV))
        (eventually_of_mem (hV.mem_nhds hxV) fun y hy ↦
          (hdiff y hy).differentiableAt (hV.mem_nhds hy)) hdG.hasFDerivAt)
  set f : E → EReal := fun z ↦ if z ∈ U then (u z : EReal) else ⊤
  have hf_eq : ∀ z ∈ V, (fun z' ↦ (f z').toReal) =ᶠ[𝓝 z] u := fun z hz ↦
    eventually_of_mem (hU.mem_nhds (hVU hz)) fun z' hz' ↦ by simp [f, hz']
  have hne : ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty :=
    eventually_nonempty_subdifferential (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot
      (eventually_of_mem (hU.mem_nhds (hVU hxV)) fun z hz ↦ by simp [hz])
  have hexp : ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential (innerₗ E) f x',
      ‖y' - ∇ u x - fderiv ℝ (∇ u) x (x' - x)‖ ≤ ε * ‖x' - x‖ := fun ε hε ↦ by
    filter_upwards [hdG.hasFDerivAt.isLittleO.bound hε, hV.mem_nhds hxV] with x' hx' hx'V y' hy'
    have hdu' : DifferentiableAt ℝ (fun z' ↦ (f z').toReal) x' :=
      ((hdiff x' hx'V).differentiableAt (hV.mem_nhds hx'V)).congr_of_eventuallyEq (hf_eq x' hx'V)
    have hy'eq : y' = ∇ u x' := by
      have := gradient_toReal_eq_of_mem_subdifferential hy'
        (eventually_of_mem (hU.mem_nhds (hVU hx'V)) fun z hz ↦ by simp [f, hz]) hdu'
      rw [(hf_eq x' hx'V).gradient_eq] at this; exact this.symm
    simpa only [hy'eq] using hx'
  have hT :=
    isLittleO_of_isLittleO_subdifferentialNhds hne (isLittleO_subdifferentialNhds_iff.2 hexp)
  refine ⟨hdu, hdG, hpos, hT.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hf_eq x hxV] with x' hx'; rw [hx', (hf_eq x hxV).eq_of_nhds]

/-- **Monge–Ampère area formula for convex semi-concave (`C^{1,1}`) functions.** -/
theorem mongeAmpereMeasure_ite_apply_eq_setLIntegral_det_of_isSemiConcaveOn {U V s : Set E}
    [DecidablePred (· ∈ U)] {u : E → ℝ} {K : ℝ} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hu : ConvexOn ℝ U u) (hsemi : IsSemiConcaveOn K V u) (hs : MeasurableSet s) (hsV : s ⊆ V) :
    mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) s =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ (∇ u) x).det ∂μ := by
  have hdiff := differentiableOn_of_convexOn_of_isSemiConcaveOn hU hV hVU hu hsemi
  have hlip := locallyLipschitzOn_gradient_of_convexOn_of_isSemiConcaveOn hU hV hVU hu hsemi
  set f : E → EReal := fun z ↦ if z ∈ U then (u z : EReal) else ⊤
  have hconv_f : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hu
  have hD : interior {x | f x ≠ ⊤} = U := by rw [setOf_ite_ne_top, hU.interior_eq]
  have hf_eq : ∀ z ∈ V, (fun z' ↦ (f z').toReal) =ᶠ[𝓝 z] u := fun z hz ↦
    eventually_of_mem (hU.mem_nhds (hVU hz)) fun z' hz' ↦ by simp [f, hz']
  have hsub_eq : ∀ z ∈ V, subdifferential (innerₗ E) f z = {∇ u z} := fun z hz ↦ by
    have hdu' : DifferentiableAt ℝ (fun z' ↦ (f z').toReal) z :=
      ((hdiff z hz).differentiableAt (hV.mem_nhds hz)).congr_of_eventuallyEq (hf_eq z hz)
    ext y; simp only [mem_singleton_iff]; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have := gradient_toReal_eq_of_mem_subdifferential hy
        (eventually_of_mem (hU.mem_nhds (hVU hz)) fun z' hz' ↦ by simp [f, hz']) hdu'
      rw [(hf_eq z hz).gradient_eq] at this; exact this.symm
    · rw [hy, ← (hf_eq z hz).gradient_eq]
      exact gradient_toReal_mem_subdifferential hconv_f ite_ne_bot (by simp [f, hVU hz]) hdu'
  have hnull : μ {x ∈ V | ¬DifferentiableAt ℝ (∇ u) x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hlip.ae_differentiableAt_of_mem (μ := μ) hV] with x hx ⟨hxV, hnd⟩
    exact hnd (hx hxV)
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hnull
  set t := s \ N; have ht_meas : MeasurableSet t := hs.diff hNmeas
  have ht_sub : t ⊆ V := sdiff_subset.trans hsV
  have hst_null : μ (s \ t) = 0 := measure_mono_null (fun x hx ↦ by
    by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩) hNzero
  have hgrad_null : μ (∇ u '' (s \ t)) = 0 :=
    addHaar_image_eq_zero_of_locallyLipschitzOn μ hlip (sdiff_subset.trans hsV) hst_null
  rw [mongeAmpereMeasure_apply μ hconv_f ite_ne_bot AbsolutelyContinuous.rfl hs, hD,
    inter_eq_left.2 (hsV.trans hVU)]
  have himg_s : subgradientImage (innerₗ E) f s = ∇ u '' s := by
    ext y; simp only [mem_subgradientImage_iff, mem_image]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ by
      rw [hsub_eq x (hsV hx), mem_singleton_iff, eq_comm]
  have hmeas_eq : μ (∇ u '' s) = μ (∇ u '' t) := by
    refine le_antisymm ?_ (measure_mono (image_mono sdiff_subset))
    calc μ (∇ u '' s) = μ (∇ u '' t ∪ ∇ u '' (s \ t)) := by
          rw [← image_union, union_sdiff_cancel sdiff_subset]
      _ ≤ μ (∇ u '' t) + μ (∇ u '' (s \ t)) := measure_union_le _ _
      _ = μ (∇ u '' t) := by rw [hgrad_null, add_zero]
  rw [himg_s, hmeas_eq]
  have hZ : MeasurableSet (t ∩ {x | (fderiv ℝ (∇ u) x).det ≠ 0}) :=
    ht_meas.inter ((measurableSet_singleton 0).compl.preimage
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (∇ u))))
  have hP : ∀ x ∈ t, subdifferential (innerₗ E) f x = {(∇ fun x' ↦ (f x').toReal) x} ∧
      (fderiv ℝ (∇ u) x).IsPositive ∧
      (fun p ↦ p.2 - (∇ fun x' ↦ (f x').toReal) x - fderiv ℝ (∇ u) x (p.1 - x))
        =o[subdifferentialNhds (innerₗ E) f x] fun p ↦ p.1 - x := by
    intro x hx; have hxV : x ∈ V := ht_sub hx
    have hdG : DifferentiableAt ℝ (∇ u) x := by by_contra hnd; exact hx.2 (hNsub ⟨hxV, hnd⟩)
    have hgrad_eq : (∇ fun x' ↦ (f x').toReal) x = ∇ u x := (hf_eq x hxV).gradient_eq
    refine ⟨by rw [hgrad_eq, hsub_eq x hxV], ?_, isLittleO_subdifferentialNhds_iff.2 fun ε hε ↦ ?_⟩
    · exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).1
        (hu.isPositive_of_hasFDerivAt_gradient (hU.mem_nhds (hVU hxV))
          (eventually_of_mem (hV.mem_nhds hxV) fun y hy ↦
            (hdiff y hy).differentiableAt (hV.mem_nhds hy)) hdG.hasFDerivAt)
    · filter_upwards [hdG.hasFDerivAt.isLittleO.bound hε, hV.mem_nhds hxV] with x' hx' hx'V y' hy'
      rw [hsub_eq x' hx'V, mem_singleton_iff] at hy'; simpa only [hy', hgrad_eq] using hx'
  have himg_t : (∇ fun x' ↦ (f x').toReal) '' t = ∇ u '' t :=
    image_congr fun x hx ↦ (hf_eq x (ht_sub hx)).gradient_eq
  have hcov := withDensity_image_gradient_eq_setLIntegral μ hconv_f hZ hP 1
  simp only [withDensity_one, Pi.one_apply, mul_one, himg_t] at hcov; rw [hcov]
  exact setLIntegral_congr
    (ae_eq_set.2 ⟨measure_mono_null (sdiff_eq_empty.2 sdiff_subset ▸ subset_rfl) measure_empty,
      hst_null⟩)

end ConvexSemiConcave

/-! ### Non-vacuity and non-tautology witnesses on `[Nontrivial E]` -/

section NonVacuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive witness: `x ↦ ‖x‖ ^ 2` is `2`-semi-concave on any subset `Ω ⊆ E`. -/
theorem isSemiConcaveOn_norm_sq (Ω : Set E) :
    IsSemiConcaveOn 2 Ω (fun x : E ↦ ‖x‖ ^ 2) := fun x _ ↦
  ⟨(2 : ℝ) • x, fun y _ ↦ by
    have h := norm_add_sq_real x (y - x)
    rw [add_sub_cancel] at h
    rw [real_inner_smul_left]
    linarith⟩

/-- Positive witness: `x ↦ ‖x‖ ^ 2` is `0`-semi-convex on any subset `Ω ⊆ E`. -/
theorem isSemiConvexOn_norm_sq (Ω : Set E) :
    IsSemiConvexOn 0 Ω (fun x : E ↦ ‖x‖ ^ 2) := by
  rw [isSemiConvexOn_iff_exists]
  intro x _
  refine ⟨(2 : ℝ) • x, fun y _ ↦ ?_⟩
  have h := norm_add_sq_real x (y - x)
  rw [add_sub_cancel] at h
  rw [real_inner_smul_left]
  nlinarith [sq_nonneg ‖y - x‖]

/-- Negative witness: on any nontrivial real inner product space `E`, `x ↦ ‖x‖` is not
`K`-semi-concave on `univ` for any `K : ℝ` (it has a downward-pointing corner at `0`). -/
theorem not_isSemiConcaveOn_norm [Nontrivial E] (K : ℝ) :
    ¬IsSemiConcaveOn K (univ : Set E) (fun x : E ↦ ‖x‖) := by
  intro h
  obtain ⟨p, hp⟩ := h 0 (mem_univ 0)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t : ℝ := (1 / (max K 0 + 1)) / ‖v‖
  have ht_pos : 0 < t := by positivity
  have h1 := hp (t • v) (mem_univ _)
  have h2 := hp (-(t • v)) (mem_univ _)
  simp only [norm_zero, sub_zero, zero_add, norm_neg, inner_neg_right, norm_smul,
    Real.norm_of_nonneg ht_pos.le] at h1 h2
  have hsum : 2 * (t * ‖v‖) ≤ K * (t * ‖v‖) ^ 2 := by linarith
  have htv : t * ‖v‖ = 1 / (max K 0 + 1) := div_mul_cancel₀ _ hv_pos.ne'
  rw [htv] at hsum
  have hden_pos : 0 < max K 0 + 1 := by positivity
  have hK_le : K ≤ max K 0 := le_max_left K 0
  have hmul := mul_le_mul_of_nonneg_right hsum (sq_nonneg (max K 0 + 1))
  have hsimp1 : 2 * (1 / (max K 0 + 1)) * (max K 0 + 1) ^ 2 = 2 * (max K 0 + 1) := by
    field_simp
  have hsimp2 : K * (1 / (max K 0 + 1)) ^ 2 * (max K 0 + 1) ^ 2 = K := by field_simp
  rw [hsimp1, hsimp2] at hmul
  linarith [le_max_right K 0]

/-- Negative witness: on any nontrivial real inner product space `E`, `x ↦ -‖x‖` is not
`K`-semi-convex on `univ` for any `K : ℝ`. -/
theorem not_isSemiConvexOn_neg_norm [Nontrivial E] (K : ℝ) :
    ¬IsSemiConvexOn K (univ : Set E) (fun x : E ↦ -‖x‖) := by
  rw [isSemiConvexOn_iff]
  simpa only [show -(fun x : E ↦ -‖x‖) = (fun x : E ↦ ‖x‖) from funext fun _ ↦ neg_neg _] using
    not_isSemiConcaveOn_norm (E := E) K

end NonVacuity

end TauCeti
