/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Functions of Bounded Curvature and Smooth Strongly Convex Interpolation

Coordinate-free theory of functions of bounded curvature (`Optimization.HasBoundedCurvature`),
their subgradient quadratic upper and lower bounds, the exact two-point smooth strongly convex
interpolation theorem of Taylor, Hendrickx, and Glineur, and the difference-of-convex descent
lemma of Abbaszadehpeivasti, de Klerk, and Zamani on arbitrary real inner product spaces.

## Main declarations

* `Optimization.HasBoundedCurvature`, `Optimization.hasBoundedCurvature_def`,
  `Optimization.hasBoundedCurvature_iff`: functions `f : E → ℝ` with minimum curvature `μ` and
  maximum curvature `L` on a real inner product space `E`.
* `Optimization.HasBoundedCurvature.strongConvexOn`,
  `Optimization.HasBoundedCurvature.convexOn_half_mul_norm_sq_sub`,
  `Optimization.HasBoundedCurvature.convexOn_sub_half_mul_norm_sq`,
  `Optimization.HasBoundedCurvature.mono`, `Optimization.HasBoundedCurvature.neg`,
  `Optimization.HasBoundedCurvature.comp_add_right`,
  `Optimization.HasBoundedCurvature.add_const`,
  `Optimization.hasBoundedCurvature_half_mul_norm_sq`,
  `Optimization.hasBoundedCurvature_neg_self_iff_hasLipschitzGrad`,
  `Optimization.hasBoundedCurvature_half_mul_norm_sq_sub_iff`,
  `Optimization.not_hasBoundedCurvature_half_mul_norm_sq_of_lt`,
  `Optimization.not_hasBoundedCurvature_half_mul_norm_sq_of_gt`: structural properties,
  Lipschitz-gradient bridge, and quadratic witnesses.
* `Optimization.HasBoundedCurvature.add_inner_add_half_le_of_mem_subdifferential`,
  `Optimization.HasBoundedCurvature.le_add_inner_add_half_of_mem_subdifferential`: subgradient
  quadratic lower and upper bounds without differentiability assumptions.
* `Optimization.pepInterpolationResidual`, `Optimization.pepInterpolationResidual_def`,
  `Optimization.IsBoundedCurvatureInterpolable`,
  `Optimization.HasBoundedCurvature.pepInterpolationResidual_nonpos`,
  `Optimization.isBoundedCurvatureInterpolable_iff`: exact smooth strongly convex interpolation
  characterization.
* `Optimization.sub_div_two_mul_norm_sub_sq_le_of_hasBoundedCurvature`: difference-of-convex
  descent lemma.

## References

* Hadi Abbaszadehpeivasti, Etienne de Klerk, Adrien Taylor, *On the convergence rate of the
  boosted Difference-of-Convex Algorithm (DCA)*, arXiv:2510.16569 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Optimization

section BoundedCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `f : E → ℝ` has minimum curvature `μ` and maximum curvature `L` on a real inner
product space `E` if both `x ↦ f x - (μ / 2) * ‖x‖ ^ 2` and `x ↦ (L / 2) * ‖x‖ ^ 2 - f x` are
convex on `Set.univ`. -/
@[expose]
def HasBoundedCurvature (μ L : ℝ) (f : E → ℝ) : Prop :=
  StrongConvexOn Set.univ μ f ∧ ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x)

/-- Defining formula for `Optimization.HasBoundedCurvature`. -/
theorem hasBoundedCurvature_def (μ L : ℝ) (f : E → ℝ) :
    HasBoundedCurvature μ L f =
      (StrongConvexOn Set.univ μ f ∧ ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x)) := rfl

/-- Characterization of `Optimization.HasBoundedCurvature`. -/
theorem hasBoundedCurvature_iff {μ L : ℝ} {f : E → ℝ} :
    HasBoundedCurvature μ L f ↔
      StrongConvexOn Set.univ μ f ∧ ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) :=
  Iff.rfl

private theorem convexOn_half_mul_norm_sq_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.univ : Set E) (fun x ↦ c / 2 * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 =
      (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
  rw [hdiff, hab, one_mul] at hsq
  have hc2 : 0 ≤ c / 2 := div_nonneg hc zero_le_two
  have hab_nonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
  calc
    c / 2 * ‖a • x + b • y‖ ^ 2 ≤ c / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc2
    _ = a * (c / 2 * ‖x‖ ^ 2) + b * (c / 2 * ‖y‖ ^ 2) := by ring

private theorem convexOn_inner_const_add (v : E) (c : ℝ) :
    ConvexOn ℝ (Set.univ : Set E) (fun x : E ↦ ⟪x, v⟫_ℝ + c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  have h1 : a * ⟪x, v⟫_ℝ + b * ⟪y, v⟫_ℝ + c =
      a * ⟪x, v⟫_ℝ + b * ⟪y, v⟫_ℝ + (a + b) * c := by
    rw [hab, one_mul]
  linarith [show a * ⟪x, v⟫_ℝ + b * ⟪y, v⟫_ℝ + (a + b) * c =
    a * (⟪x, v⟫_ℝ + c) + b * (⟪y, v⟫_ℝ + c) by ring]

namespace HasBoundedCurvature

/-- Lower curvature condition: `f` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn {μ L : ℝ} {f : E → ℝ} (hf : HasBoundedCurvature μ L f) :
    StrongConvexOn Set.univ μ f := hf.1

/-- Upper curvature condition: `x ↦ L / 2 * ‖x‖ ^ 2 - f x` is convex on `Set.univ`. -/
theorem convexOn_half_mul_norm_sq_sub {μ L : ℝ} {f : E → ℝ} (hf : HasBoundedCurvature μ L f) :
    ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) := hf.2

/-- Lower curvature shifted function `x ↦ f x - μ / 2 * ‖x‖ ^ 2` is convex on `Set.univ`. -/
theorem convexOn_sub_half_mul_norm_sq {μ L : ℝ} {f : E → ℝ} (hf : HasBoundedCurvature μ L f) :
    ConvexOn ℝ Set.univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex.1 hf.1

/-- Monotonicity of `HasBoundedCurvature` in the curvature interval `[μ, L] ⊆ [μ', L']`. -/
theorem mono {μ μ' L L' : ℝ} {f : E → ℝ} (hμ : μ' ≤ μ) (hL : L ≤ L')
    (hf : HasBoundedCurvature μ L f) : HasBoundedCurvature μ' L' f := by
  refine ⟨hf.1.mono hμ, ?_⟩
  have heq : (fun x : E ↦ L' / 2 * ‖x‖ ^ 2 - f x) =
      (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) + (fun x ↦ (L' - L) / 2 * ‖x‖ ^ 2) := by
    ext x
    simp only [Pi.add_apply]
    ring
  rw [heq]
  exact hf.2.add (convexOn_half_mul_norm_sq_of_nonneg (sub_nonneg.2 hL))

/-- Negation reverses and negates the curvature bounds: `-f` has bounded curvature `(-L, -μ)`. -/
theorem neg {μ L : ℝ} {f : E → ℝ} (hf : HasBoundedCurvature μ L f) :
    HasBoundedCurvature (-L) (-μ) (-f) := by
  refine ⟨strongConvexOn_iff_convex.2 ?_, ?_⟩
  · convert hf.2 using 2 with x
    simp only [Pi.neg_apply]
    ring
  · convert hf.convexOn_sub_half_mul_norm_sq using 2 with x
    simp only [Pi.neg_apply]
    ring

/-- Adding a constant preserves bounded curvature. -/
theorem add_const {μ L : ℝ} {f : E → ℝ} (hf : HasBoundedCurvature μ L f) (c : ℝ) :
    HasBoundedCurvature μ L (fun x ↦ f x + c) := by
  refine ⟨strongConvexOn_iff_convex.2 ?_, ?_⟩
  · have heq : (fun x : E ↦ (f x + c) - μ / 2 * ‖x‖ ^ 2) =
        (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) + fun _ ↦ c := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq]
    exact hf.convexOn_sub_half_mul_norm_sq.add (convexOn_const c convex_univ)
  · have heq : (fun x : E ↦ L / 2 * ‖x‖ ^ 2 - (f x + c)) =
        (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) + fun _ ↦ -c := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq]
    exact hf.2.add (convexOn_const (-c) convex_univ)

/-- Translation of the argument preserves bounded curvature. -/
theorem comp_add_right {μ L : ℝ} {f : E → ℝ} (hf : HasBoundedCurvature μ L f) (x₀ : E) :
    HasBoundedCurvature μ L (fun x ↦ f (x + x₀)) := by
  have hshift {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
      ConvexOn ℝ Set.univ (fun x ↦ φ (x + x₀)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hlin : (a • x + b • y) + x₀ = a • (x + x₀) + b • (y + x₀) := by
      calc
        (a • x + b • y) + x₀ = (a • x + b • y) + (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x + x₀) + b • (y + x₀) := by
          rw [add_smul, smul_add, smul_add]
          abel
    rw [hlin]
    exact hφ.2 (mem_univ _) (mem_univ _) ha hb hab
  refine ⟨strongConvexOn_iff_convex.2 ?_, ?_⟩
  · have heq : (fun x : E ↦ f (x + x₀) - μ / 2 * ‖x‖ ^ 2) =
        (fun x ↦ f (x + x₀) - μ / 2 * ‖x + x₀‖ ^ 2) +
          (fun x ↦ ⟪x, (μ • x₀)⟫_ℝ + μ / 2 * ‖x₀‖ ^ 2) := by
      ext x
      simp only [Pi.add_apply, norm_add_sq_real, real_inner_smul_right]
      ring
    rw [heq]
    exact (hshift hf.convexOn_sub_half_mul_norm_sq).add (convexOn_inner_const_add _ _)
  · have heq : (fun x : E ↦ L / 2 * ‖x‖ ^ 2 - f (x + x₀)) =
        (fun x ↦ L / 2 * ‖x + x₀‖ ^ 2 - f (x + x₀)) +
          (fun x ↦ ⟪x, ((-L) • x₀)⟫_ℝ + (-L) / 2 * ‖x₀‖ ^ 2) := by
      ext x
      simp only [Pi.add_apply, norm_add_sq_real, real_inner_smul_right]
      ring
    rw [heq]
    exact (hshift hf.2).add (convexOn_inner_const_add _ _)

end HasBoundedCurvature

/-- The quadratic function `x ↦ (c / 2) * ‖x‖ ^ 2` has exact curvature `(c, c)`. -/
theorem hasBoundedCurvature_half_mul_norm_sq (c : ℝ) :
    HasBoundedCurvature c c (fun x : E ↦ c / 2 * ‖x‖ ^ 2) := by
  refine ⟨strongConvexOn_iff_convex.2 ?_, ?_⟩ <;>
  · convert convexOn_const (0 : ℝ) convex_univ using 2 with x
    ring

/-- On a nontrivial real inner product space, `x ↦ (c / 2) * ‖x‖ ^ 2` cannot have minimum
curvature `μ > c`. -/
theorem not_hasBoundedCurvature_half_mul_norm_sq_of_lt [Nontrivial E] {c μ L : ℝ} (hμ : c < μ) :
    ¬ HasBoundedCurvature μ L (fun x : E ↦ c / 2 * ‖x‖ ^ 2) := by
  intro hf
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hconv := hf.convexOn_sub_half_mul_norm_sq
  have hmid := hconv.2 (mem_univ v) (mem_univ (-v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlin : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
    rw [smul_neg, ← sub_eq_add_neg, sub_self]
  rw [hlin] at hmid
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_self, norm_neg, smul_eq_mul] at hmid
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  nlinarith

/-- On a nontrivial real inner product space, `x ↦ (c / 2) * ‖x‖ ^ 2` cannot have maximum
curvature `L < c`. -/
theorem not_hasBoundedCurvature_half_mul_norm_sq_of_gt [Nontrivial E] {c μ L : ℝ} (hL : L < c) :
    ¬ HasBoundedCurvature μ L (fun x : E ↦ c / 2 * ‖x‖ ^ 2) := by
  intro hf
  have hneg := hf.neg
  have heq : (-(fun x : E ↦ c / 2 * ‖x‖ ^ 2)) = (fun x : E ↦ (-c) / 2 * ‖x‖ ^ 2) := by
    ext x; simp only [Pi.neg_apply]; ring
  rw [heq] at hneg
  exact not_hasBoundedCurvature_half_mul_norm_sq_of_lt (neg_lt_neg hL) hneg

/-- For a Fréchet differentiable function with gradient field `g` and `0 ≤ L`, membership in
`HasBoundedCurvature (-L) L f` is equivalent to `TauCeti.HasLipschitzGrad L f g`. -/
theorem hasBoundedCurvature_neg_self_iff_hasLipschitzGrad {L : ℝ} (hL : 0 ≤ L) {f : E → ℝ}
    {g : E → E} (hg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    HasBoundedCurvature (-L) L f ↔ TauCeti.HasLipschitzGrad L f g := by
  have hd_quad : ∀ z : E,
      HasFDerivAt (fun w : E ↦ L / 2 * ‖w‖ ^ 2) (innerSL ℝ (L • z)) z := by
    intro z
    have h1 : HasFDerivAt (fun w : E ↦ L * (‖w‖ ^ 2 / 2)) (L • innerSL ℝ (id z)) z :=
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt z).const_mul L
    have hquad_eq : (fun w : E ↦ L / 2 * ‖w‖ ^ 2) = (fun w : E ↦ L * (‖w‖ ^ 2 / 2)) := by
      ext w; ring
    rw [hquad_eq]
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, id_eq, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hd_high : ∀ z : E,
      HasFDerivAt (fun w : E ↦ L / 2 * ‖w‖ ^ 2 - f w) (innerSL ℝ (L • z - g z)) z := by
    intro z
    refine ((hd_quad z).sub (hg z)).congr_fderiv ?_
    ext v
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
  constructor
  · intro hf
    refine ⟨hL, hg, fun x y ↦ ?_⟩
    have hlow_conv : ConvexOn ℝ Set.univ (fun z ↦ f z + L / 2 * ‖z‖ ^ 2) := by
      convert hf.convexOn_sub_half_mul_norm_sq using 1
      ext z; ring
    have hd_low : ∀ z : E,
        HasFDerivAt (fun w : E ↦ f w + L / 2 * ‖w‖ ^ 2) (innerSL ℝ (g z + L • z)) z := by
      intro z
      refine ((hg z).add (hd_quad z)).congr_fderiv ?_
      ext v
      simp only [add_apply, innerSL_apply_apply, inner_add_left]
    have hub_high : ∀ u v : E,
        (L / 2 * ‖v‖ ^ 2 - f v) ≤ (L / 2 * ‖u‖ ^ 2 - f u) +
          ⟪L • u - g u, v - u⟫_ℝ + (2 * L) / 2 * ‖v - u‖ ^ 2 := by
      intro u v
      have h1 := hlow_conv.add_inner_le_of_hasFDerivAt
        (g := fun w ↦ g w + L • w) (hd_low u) v
      have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h1 ⊢
      rw [hnsq] at h1 ⊢
      linarith
    rcases hL.eq_or_lt with rfl | hLpos
    · have hlin : ∀ z : E, ⟪g x - g y, z⟫_ℝ ≤ 0 := by
        intro z
        have hz1 := hf.2.add_inner_le_of_hasFDerivAt
          (g := fun w ↦ (0 : ℝ) • w - g w) (hd_high x) (x + z)
        have hz2 := hlow_conv.add_inner_le_of_hasFDerivAt
          (g := fun w ↦ g w + (0 : ℝ) • w) (hd_low x) (x + z)
        simp only [zero_div, zero_mul, add_zero, zero_sub, zero_smul, add_sub_cancel_left,
          inner_neg_left] at hz1 hz2
        have hz3 := hf.2.add_inner_le_of_hasFDerivAt
          (g := fun w ↦ (0 : ℝ) • w - g w) (hd_high y) (y + z)
        have hz4 := hlow_conv.add_inner_le_of_hasFDerivAt
          (g := fun w ↦ g w + (0 : ℝ) • w) (hd_low y) (y + z)
        simp only [zero_div, zero_mul, add_zero, zero_sub, zero_smul, add_sub_cancel_left,
          inner_neg_left] at hz3 hz4
        have hxyz_eq : f (x + z) - f x = ⟪g x, z⟫_ℝ := by linarith
        have hyz_eq : f (y + z) - f y = ⟪g y, z⟫_ℝ := by linarith
        have hconv_mid : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (y + z)) =
            (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f (y + z) := by
          have ha := hf.2.2 (mem_univ x) (mem_univ (y + z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          have hb := hlow_conv.2 (mem_univ x) (mem_univ (y + z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simp only [zero_div, zero_mul, add_zero, zero_sub, smul_eq_mul] at ha hb
          linarith
        have hconv_mid2 : f ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x + z)) =
            (1 / 2 : ℝ) * f y + (1 / 2 : ℝ) * f (x + z) := by
          have ha := hf.2.2 (mem_univ y) (mem_univ (x + z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          have hb := hlow_conv.2 (mem_univ y) (mem_univ (x + z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simp only [zero_div, zero_mul, add_zero, zero_sub, smul_eq_mul] at ha hb
          linarith
        have hsame : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (y + z) =
            (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x + z) := by
          rw [smul_add, smul_add]
          abel
        rw [hsame, hconv_mid2] at hconv_mid
        rw [inner_sub_left]
        linarith
      have hsq := hlin (g x - g y)
      rw [real_inner_self_eq_norm_sq] at hsq
      have hnorm0 : ‖g x - g y‖ = 0 := by nlinarith [norm_nonneg (g x - g y)]
      simp [hnorm0]
    · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound
        (mul_pos two_pos hLpos) hf.2 hd_high hub_high x y
      have hsub : (L • x - g x) - (L • y - g y) = L • (x - y) - (g x - g y) := by
        rw [smul_sub]; abel
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hLpos.le,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (x - y) (g x - g y)] at hbh
      have hsq : ‖g x - g y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (g x - g y), mul_nonneg hLpos.le (norm_nonneg (x - y))]
  · intro hlip
    refine ⟨?_, ?_⟩
    · refine strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
        (fun x _ ↦ (hg x).hasFDerivWithinAt) |>.2 fun x _ y _ ↦ ?_
      have habs := (abs_le.1 (hlip.abs_sub_sub_inner_le y x)).1
      simp only [innerSL_apply_apply]
      linarith
    · refine convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
        (f' := fun x ↦ innerSL ℝ (L • x - g x)) (fun x _ ↦ (hd_high x).hasFDerivWithinAt) |>.2
        fun x _ y _ ↦ ?_
      have habs := (abs_le.1 (hlip.abs_sub_sub_inner_le y x)).2
      have hnsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real y (x - y)
      simp only [innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
      rw [hnsq]
      linarith

/-- For any `f : E → ℝ` and `L : ℝ`, `f` has bounded curvature `(-L, L)` if and only if
`x ↦ (L / 2) * ‖x‖ ^ 2 - f x` has bounded curvature `(0, 2 * L)`. -/
theorem hasBoundedCurvature_half_mul_norm_sq_sub_iff (L : ℝ) (f : E → ℝ) :
    HasBoundedCurvature 0 (2 * L) (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) ↔
      HasBoundedCurvature (-L) L f := by
  simp only [hasBoundedCurvature_iff, strongConvexOn_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨strongConvexOn_iff_convex.2 ?_, h1⟩
    convert h2 using 1
    ext x; ring
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    convert strongConvexOn_iff_convex.1 h1 using 1
    ext x; ring

/-! ### Subgradient quadratic bounds for functions of bounded curvature -/

private theorem inner_sub_smul_le_of_convexOn_sub_half_mul_norm_sq {c : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun x ↦ f x - c / 2 * ‖x‖ ^ 2)) {x g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) (y : E) :
    ⟪y - x, g - c • x⟫_ℝ ≤ (f y - c / 2 * ‖y‖ ^ 2) - (f x - c / 2 * ‖x‖ ^ 2) := by
  have hg_ineq : ∀ x' : E, f x + ⟪x' - x, g⟫_ℝ ≤ f x' := by
    simpa only [innerₗ_apply_apply] using
      (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hg
  set φ : E → ℝ := fun z ↦ f z - c / 2 * ‖z‖ ^ 2
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪y - x, g - c • x⟫_ℝ - (c * t / 2) * ‖y - x‖ ^ 2 ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hsec : φ (x + t • (y - x)) - φ x ≤ t * (φ y - φ x) := by
      have hc := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
      rw [hcomb] at hc
      simp only [smul_eq_mul] at hc
      linarith
    have hf_sub := hg_ineq (x + t • (y - x))
    rw [add_sub_cancel_left, real_inner_smul_left] at hf_sub
    have hnorm : ‖x + t • (y - x)‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫_ℝ + t ^ 2 * ‖y - x‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
      ring
    have hmul : t * (⟪y - x, g - c • x⟫_ℝ - (c * t / 2) * ‖y - x‖ ^ 2) ≤ t * (φ y - φ x) := by
      have hφ_expand : φ (x + t • (y - x)) - φ x =
          (f (x + t • (y - x)) - f x) - c * t * ⟪x, y - x⟫_ℝ - (c * t ^ 2 / 2) * ‖y - x‖ ^ 2 := by
        dsimp only [φ]
        rw [hnorm]
        ring
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm x (y - x)]
      linarith
    exact le_of_mul_le_mul_left hmul ht0
  have hlim : Tendsto (fun t : ℝ ↦ ⟪y - x, g - c • x⟫_ℝ - (c * t / 2) * ‖y - x‖ ^ 2) (𝓝[>] 0)
      (𝓝 (⟪y - x, g - c • x⟫_ℝ - (c * 0 / 2) * ‖y - x‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim hev
  simpa only [mul_zero, zero_div, zero_mul, sub_zero] using hle

namespace HasBoundedCurvature

/-- Quadratic subgradient lower bound for a function of bounded curvature:
if `f ∈ HasBoundedCurvature μ L` and `g ∈ ∂f(x)`, then
`f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `y : E`. -/
theorem add_inner_add_half_le_of_mem_subdifferential {μ L : ℝ} {f : E → ℝ}
    (hf : HasBoundedCurvature μ L f) {x g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) (y : E) :
    f x + ⟪g, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := inner_sub_smul_le_of_convexOn_sub_half_mul_norm_sq hf.convexOn_sub_half_mul_norm_sq hg y
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm x (y - x), real_inner_comm g (y - x)]
    at h
  rw [hnorm] at h
  linarith

/-- Quadratic subgradient upper bound for a function of bounded curvature:
if `f ∈ HasBoundedCurvature μ L` and `g ∈ ∂f(x)`, then
`f y ≤ f x + ⟪g, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2` for all `y : E`. -/
theorem le_add_inner_add_half_of_mem_subdifferential {μ L : ℝ} {f : E → ℝ}
    (hf : HasBoundedCurvature μ L f) {x g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) (y : E) :
    f y ≤ f x + ⟪g, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  have hg_ineq : ∀ x' : E, f x + ⟪x' - x, g⟫_ℝ ≤ f x' := by
    simpa only [innerₗ_apply_apply] using
      (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hg
  set φ : E → ℝ := fun z ↦ L / 2 * ‖z‖ ^ 2 - f z
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      ⟪L • x - g, y - x⟫_ℝ - (L * s / 2) * ‖y - x‖ ^ 2 ≤ φ y - φ x := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hs1 : 0 < s + 1 := by linarith
    have hs1_ne : s + 1 ≠ 0 := hs1.ne'
    have hcomb : (1 / (s + 1)) • (x - s • (y - x)) + (s / (s + 1)) • y = x := by
      have hvec : (1 : ℝ) • (x - s • (y - x)) + s • y = (s + 1) • x := by
        rw [one_smul, smul_sub, add_smul, one_smul]
        abel
      calc
        (1 / (s + 1)) • (x - s • (y - x)) + (s / (s + 1)) • y
          = (s + 1)⁻¹ • ((1 : ℝ) • (x - s • (y - x)) + s • y) := by
              rw [smul_add, ← mul_smul, ← mul_smul]
              simp only [one_div, mul_one, inv_mul_eq_div]
        _ = (s + 1)⁻¹ • ((s + 1) • x) := by rw [hvec]
        _ = x := inv_smul_smul₀ hs1_ne x
    have hconv := hf.2.2 (mem_univ (x - s • (y - x))) (mem_univ y)
      (by positivity : (0 : ℝ) ≤ 1 / (s + 1)) (by positivity : (0 : ℝ) ≤ s / (s + 1))
      (by field_simp; ring)
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hmul_conv : (s + 1) * φ x ≤ φ (x - s • (y - x)) + s * φ y := by
      have h1 := mul_le_mul_of_nonneg_left hconv hs1.le
      have hR : (s + 1) * (1 / (s + 1) * φ (x - s • (y - x)) + s / (s + 1) * φ y) =
          φ (x - s • (y - x)) + s * φ y := by
        field_simp
      dsimp only [φ] at h1 hR ⊢
      linarith
    have hf_sub := hg_ineq (x - s • (y - x))
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at hf_sub
    have hnorm : ‖x - s • (y - x)‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * s * ⟪x, y - x⟫_ℝ + s ^ 2 * ‖y - x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
      ring
    have hmul : s * (⟪L • x - g, y - x⟫_ℝ - (L * s / 2) * ‖y - x‖ ^ 2) ≤ s * (φ y - φ x) := by
      have hφ_expand : φ x - φ (x - s • (y - x)) =
          L * s * ⟪x, y - x⟫_ℝ - (L * s ^ 2 / 2) * ‖y - x‖ ^ 2 +
            (f (x - s • (y - x)) - f x) := by
        dsimp only [φ]
        rw [hnorm]
        ring
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm (y - x) g]
      rw [show s * (L * ⟪x, y - x⟫_ℝ - ⟪y - x, g⟫_ℝ - (L * s / 2) * ‖y - x‖ ^ 2) =
        L * s * ⟪x, y - x⟫_ℝ - s * ⟪y - x, g⟫_ℝ - (L * s ^ 2 / 2) * ‖y - x‖ ^ 2 by ring]
      have hsec : L * s * ⟪x, y - x⟫_ℝ - (L * s ^ 2 / 2) * ‖y - x‖ ^ 2 +
          f (x - s • (y - x)) - f x ≤ s * (φ y - φ x) := by
        linarith [hφ_expand, hmul_conv]
      linarith
    exact le_of_mul_le_mul_left hmul hs
  have hlim : Tendsto (fun s : ℝ ↦ ⟪L • x - g, y - x⟫_ℝ - (L * s / 2) * ‖y - x‖ ^ 2) (𝓝[>] 0)
      (𝓝 (⟪L • x - g, y - x⟫_ℝ - (L * 0 / 2) * ‖y - x‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim hev
  simp only [mul_zero, zero_div, zero_mul, sub_zero] at hle
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
  dsimp only [φ] at hle
  rw [inner_sub_left, real_inner_smul_left, hnorm] at hle
  linarith

end HasBoundedCurvature

/-! ### Smooth strongly convex interpolation (Taylor–Hendrickx–Glineur) -/

/-- Two-point interpolation residual `Q_{μ, L}((xᵢ, gᵢ, fᵢ), (xⱼ, gⱼ, fⱼ))` for the class of
functions of bounded curvature `(μ, L)` in the Taylor–Hendrickx–Glineur form (for `L ≠ 0`). -/
@[expose]
noncomputable def pepInterpolationResidual (μ L : ℝ) (xᵢ gᵢ : E) (fᵢ : ℝ)
    (xⱼ gⱼ : E) (fⱼ : ℝ) : ℝ :=
  1 / (2 * (1 - μ / L)) *
      (1 / L * ‖gᵢ - gⱼ‖ ^ 2 + μ * ‖xᵢ - xⱼ‖ ^ 2 - 2 * μ / L * ⟪gⱼ - gᵢ, xⱼ - xᵢ⟫_ℝ) -
    fᵢ + fⱼ + ⟪gⱼ, xᵢ - xⱼ⟫_ℝ

/-- Defining formula for `Optimization.pepInterpolationResidual`. -/
theorem pepInterpolationResidual_def (μ L : ℝ) (xᵢ gᵢ : E) (fᵢ : ℝ) (xⱼ gⱼ : E) (fⱼ : ℝ) :
    pepInterpolationResidual μ L xᵢ gᵢ fᵢ xⱼ gⱼ fⱼ =
      1 / (2 * (1 - μ / L)) *
          (1 / L * ‖gᵢ - gⱼ‖ ^ 2 + μ * ‖xᵢ - xⱼ‖ ^ 2 - 2 * μ / L * ⟪gⱼ - gᵢ, xⱼ - xᵢ⟫_ℝ) -
        fᵢ + fⱼ + ⟪gⱼ, xᵢ - xⱼ⟫_ℝ := rfl

private theorem pepInterpolationResidual_eq_shifted {μ L : ℝ} (hμL : μ < L) (hL0 : L ≠ 0)
    (xᵢ gᵢ : E) (fᵢ : ℝ) (xⱼ gⱼ : E) (fⱼ : ℝ) :
    pepInterpolationResidual μ L xᵢ gᵢ fᵢ xⱼ gⱼ fⱼ =
      1 / (2 * (L - μ)) * ‖(gᵢ - μ • xᵢ) - (gⱼ - μ • xⱼ)‖ ^ 2 -
        (fᵢ - μ / 2 * ‖xᵢ‖ ^ 2) + (fⱼ - μ / 2 * ‖xⱼ‖ ^ 2) +
          ⟪gⱼ - μ • xⱼ, xᵢ - xⱼ⟫_ℝ := by
  have hLM : L - μ ≠ 0 := sub_ne_zero.2 hμL.ne'
  have h1 : 1 - μ / L ≠ 0 := by
    rw [one_sub_div hL0]
    exact div_ne_zero hLM hL0
  have hsub : (gᵢ - μ • xᵢ) - (gⱼ - μ • xⱼ) = (gᵢ - gⱼ) - μ • (xᵢ - xⱼ) := by
    rw [smul_sub]; abel
  have hnorm_diff : ‖(gᵢ - μ • xᵢ) - (gⱼ - μ • xⱼ)‖ ^ 2 =
      ‖gᵢ - gⱼ‖ ^ 2 - 2 * μ * ⟪gᵢ - gⱼ, xᵢ - xⱼ⟫_ℝ + μ ^ 2 * ‖xᵢ - xⱼ‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hinner_flip : ⟪gⱼ - gᵢ, xⱼ - xᵢ⟫_ℝ = ⟪gᵢ - gⱼ, xᵢ - xⱼ⟫_ℝ := by
    rw [show gⱼ - gᵢ = -(gᵢ - gⱼ) by abel, show xⱼ - xᵢ = -(xᵢ - xⱼ) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
  have hnorm_xi : ‖xᵢ‖ ^ 2 = ‖xⱼ‖ ^ 2 + 2 * ⟪xⱼ, xᵢ - xⱼ⟫_ℝ + ‖xᵢ - xⱼ‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real xⱼ (xᵢ - xⱼ)
  rw [pepInterpolationResidual_def, hnorm_diff, hinner_flip, hnorm_xi]
  simp only [inner_sub_left, real_inner_smul_left]
  field_simp
  ring

/-- A family of point-subgradient-value triplets `{(x i, g i, fVal i)}_{i : ι}` is
`HasBoundedCurvature μ L`-interpolable if there exists `f : E → ℝ` with `HasBoundedCurvature μ L f`
such that `f (x i) = fVal i` and `g i ∈ ∂f(x i)` for every `i : ι`.

This global convex subdifferential formulation is intended for the convex regime `0 ≤ μ`. -/
@[expose]
def IsBoundedCurvatureInterpolable (μ L : ℝ) {ι : Type*} (x g : ι → E) (fVal : ι → ℝ) : Prop :=
  ∃ f : E → ℝ, HasBoundedCurvature μ L f ∧
    ∀ i : ι, f (x i) = fVal i ∧
      g i ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) (x i)

namespace HasBoundedCurvature

/-- Necessity of the two-point interpolation inequality: every function
`f ∈ HasBoundedCurvature μ L` (with `μ < L` and `L ≠ 0`) satisfies
`pepInterpolationResidual μ L xᵢ gᵢ (f xᵢ) xⱼ gⱼ (f xⱼ) ≤ 0` at all subgradient pairs. -/
theorem pepInterpolationResidual_nonpos {μ L : ℝ} (hμL : μ < L) (hL0 : L ≠ 0) {f : E → ℝ}
    (hf : HasBoundedCurvature μ L f) {xᵢ gᵢ xⱼ gⱼ : E}
    (hgᵢ : gᵢ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) xᵢ)
    (hgⱼ : gⱼ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) xⱼ) :
    pepInterpolationResidual μ L xᵢ gᵢ (f xᵢ) xⱼ gⱼ (f xⱼ) ≤ 0 := by
  rw [pepInterpolationResidual_eq_shifted hμL hL0]
  set M : ℝ := L - μ
  have hM : 0 < M := sub_pos.2 hμL
  set φ : E → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  set hᵢ : E := gᵢ - μ • xᵢ
  set hⱼ : E := gⱼ - μ • xⱼ
  have hφ : HasBoundedCurvature 0 M φ := by
    refine ⟨strongConvexOn_zero.2 hf.convexOn_sub_half_mul_norm_sq, ?_⟩
    convert hf.2 using 1
    ext z; dsimp only [φ, M]; ring
  have hhᵢ : hᵢ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) xᵢ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    have hlow := hf.add_inner_add_half_le_of_mem_subdifferential hgᵢ y
    have hnorm : ‖y‖ ^ 2 = ‖xᵢ‖ ^ 2 + 2 * ⟪xᵢ, y - xᵢ⟫_ℝ + ‖y - xᵢ‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real xᵢ (y - xᵢ)
    dsimp only [φ, hᵢ]
    simp only [innerₗ_apply_apply]
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm xᵢ (y - xᵢ),
      real_inner_comm gᵢ (y - xᵢ), hnorm]
    linarith
  have hhⱼ : hⱼ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) xⱼ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    have hlow := hf.add_inner_add_half_le_of_mem_subdifferential hgⱼ y
    have hnorm : ‖y‖ ^ 2 = ‖xⱼ‖ ^ 2 + 2 * ⟪xⱼ, y - xⱼ⟫_ℝ + ‖y - xⱼ‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real xⱼ (y - xⱼ)
    dsimp only [φ, hⱼ]
    simp only [innerₗ_apply_apply]
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm xⱼ (y - xⱼ),
      real_inner_comm gⱼ (y - xⱼ), hnorm]
    linarith
  set z : E := xᵢ - (1 / M) • (hᵢ - hⱼ)
  have hlow := hφ.add_inner_add_half_le_of_mem_subdifferential hhⱼ z
  have hhigh := hφ.le_add_inner_add_half_of_mem_subdifferential hhᵢ z
  have hzxᵢ : z - xᵢ = -((1 / M) • (hᵢ - hⱼ)) := by dsimp only [z]; abel
  have hzxⱼ : z - xⱼ = (xᵢ - xⱼ) - (1 / M) • (hᵢ - hⱼ) := by dsimp only [z]; abel
  have hznorm : ‖z - xᵢ‖ ^ 2 = (1 / M) ^ 2 * ‖hᵢ - hⱼ‖ ^ 2 := by
    rw [hzxᵢ, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hM.le), mul_pow]
  have h1 : ⟪hᵢ, z - xᵢ⟫_ℝ = -(1 / M) * ⟪hᵢ, hᵢ - hⱼ⟫_ℝ := by
    rw [hzxᵢ, inner_neg_right, real_inner_smul_right]; ring
  have h2 : ⟪hⱼ, z - xⱼ⟫_ℝ = ⟪hⱼ, xᵢ - xⱼ⟫_ℝ - (1 / M) * ⟪hⱼ, hᵢ - hⱼ⟫_ℝ := by
    rw [hzxⱼ, inner_sub_right, real_inner_smul_right]
  have h3 : ⟪hᵢ, hᵢ - hⱼ⟫_ℝ - ⟪hⱼ, hᵢ - hⱼ⟫_ℝ = ‖hᵢ - hⱼ‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hznorm, h1] at hhigh
  rw [h2] at hlow
  have hM0 : M ≠ 0 := hM.ne'
  have halg : -(1 / M) * ⟪hᵢ, hᵢ - hⱼ⟫_ℝ + M / 2 * ((1 / M) ^ 2 * ‖hᵢ - hⱼ‖ ^ 2) +
      (1 / M) * ⟪hⱼ, hᵢ - hⱼ⟫_ℝ = -(1 / (2 * M) * ‖hᵢ - hⱼ‖ ^ 2) := by
    have : ⟪hⱼ, hᵢ - hⱼ⟫_ℝ - ⟪hᵢ, hᵢ - hⱼ⟫_ℝ = -‖hᵢ - hⱼ‖ ^ 2 := by linarith
    calc
      -(1 / M) * ⟪hᵢ, hᵢ - hⱼ⟫_ℝ + M / 2 * ((1 / M) ^ 2 * ‖hᵢ - hⱼ‖ ^ 2) +
          (1 / M) * ⟪hⱼ, hᵢ - hⱼ⟫_ℝ
        = (1 / M) * (⟪hⱼ, hᵢ - hⱼ⟫_ℝ - ⟪hᵢ, hᵢ - hⱼ⟫_ℝ) +
            M / 2 * ((1 / M) ^ 2 * ‖hᵢ - hⱼ‖ ^ 2) := by ring
      _ = (1 / M) * (-‖hᵢ - hⱼ‖ ^ 2) + M / 2 * ((1 / M) ^ 2 * ‖hᵢ - hⱼ‖ ^ 2) := by rw [this]
      _ = -(1 / (2 * M) * ‖hᵢ - hⱼ‖ ^ 2) := by field_simp; ring
  dsimp only [φ] at hlow hhigh
  linarith

end HasBoundedCurvature

private theorem convexOn_sSup_range (κ : Type*) [Nonempty κ] (F : κ → E → ℝ)
    (hF : ∀ k : κ, ConvexOn ℝ Set.univ (F k))
    (hbdd : ∀ z : E, BddAbove (Set.range fun k : κ ↦ F k z)) :
    ConvexOn ℝ Set.univ (fun z : E ↦ sSup (Set.range fun k : κ ↦ F k z)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  have hk := (hF k).2 (mem_univ z₁) (mem_univ z₂) ht₁ ht₂ ht12
  simp only [smul_eq_mul] at hk ⊢
  have h1 : F k z₁ ≤ sSup (Set.range fun j : κ ↦ F j z₁) := le_csSup (hbdd z₁) ⟨k, rfl⟩
  have h2 : F k z₂ ≤ sSup (Set.range fun j : κ ↦ F j z₂) := le_csSup (hbdd z₂) ⟨k, rfl⟩
  nlinarith

/-- **Taylor–Hendrickx–Glineur interpolation theorem:** for `0 ≤ μ < L` and a nonempty
finite index type `ι`, a family `{(x i, g i, fVal i)}_{i : ι}` is
`HasBoundedCurvature μ L`-interpolable if and only if every pair `(i, j)` satisfies
`pepInterpolationResidual μ L (x i) (g i) (fVal i) (x j) (g j) (fVal j) ≤ 0`. -/
theorem isBoundedCurvatureInterpolable_iff {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {ι : Type*} [Finite ι] [Nonempty ι] (x g : ι → E) (fVal : ι → ℝ) :
    IsBoundedCurvatureInterpolable μ L x g fVal ↔
      ∀ i j : ι, pepInterpolationResidual μ L (x i) (g i) (fVal i) (x j) (g j) (fVal j) ≤ 0 := by
  have hL0 : L ≠ 0 := (hμ.trans_lt hμL).ne'
  constructor
  · rintro ⟨f, hf, hinterp⟩ i j
    rw [← (hinterp i).1, ← (hinterp j).1]
    exact hf.pepInterpolationResidual_nonpos hμL hL0 (hinterp i).2 (hinterp j).2
  · intro hres
    set M : ℝ := L - μ
    have hM : 0 < M := sub_pos.2 hμL
    have hM0 : M ≠ 0 := hM.ne'
    set h : ι → E := fun i ↦ g i - μ • x i
    set φVal : ι → ℝ := fun i ↦ fVal i - μ / 2 * ‖x i‖ ^ 2
    set a : ι → ℝ := fun i ↦ φVal i - 1 / (2 * M) * ‖h i‖ ^ 2
    set y : ι → E := fun i ↦ x i - (1 / M) • h i
    have ha_ineq : ∀ i j : ι, a j + ⟪h j, y i - y j⟫_ℝ ≤ a i := by
      intro i j
      have hrij := hres i j
      rw [pepInterpolationResidual_eq_shifted hμL hL0] at hrij
      have hyij : y i - y j = (x i - x j) - ((1 / M) • h i - (1 / M) • h j) := by
        dsimp only [y]; abel
      have hhj : ⟪h j, y i - y j⟫_ℝ =
          ⟪h j, x i - x j⟫_ℝ - (1 / M) * ⟪h j, h i - h j⟫_ℝ := by
        rw [hyij, inner_sub_right, ← smul_sub, real_inner_smul_right]
      have hnorm_hi : ‖h i‖ ^ 2 = ‖h j‖ ^ 2 + 2 * ⟪h j, h i - h j⟫_ℝ + ‖h i - h j‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real (h j) (h i - h j)
      dsimp only [a, φVal, h] at hrij hhj hnorm_hi ⊢
      rw [hhj, hnorm_hi]
      have hmul := mul_le_mul_of_nonneg_left hrij (by positivity : (0 : ℝ) ≤ 2 * M)
      have hident : 2 * M * (1 / (2 * M) * ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2 -
          (fVal i - μ / 2 * ‖x i‖ ^ 2) + (fVal j - μ / 2 * ‖x j‖ ^ 2) +
          ⟪g j - μ • x j, x i - x j⟫_ℝ) =
          ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2 -
            2 * M * (fVal i - μ / 2 * ‖x i‖ ^ 2) +
            2 * M * (fVal j - μ / 2 * ‖x j‖ ^ 2) +
            2 * M * ⟪g j - μ • x j, x i - x j⟫_ℝ := by
        field_simp
      rw [hident, mul_zero] at hmul
      have hgoal : 2 * M * ((fVal j - μ / 2 * ‖x j‖ ^ 2 - 1 / (2 * M) * ‖g j - μ • x j‖ ^ 2) +
          (⟪g j - μ • x j, x i - x j⟫_ℝ -
            1 / M * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ)) ≤
          2 * M * (fVal i - μ / 2 * ‖x i‖ ^ 2 -
            1 / (2 * M) * (‖g j - μ • x j‖ ^ 2 +
              2 * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ +
              ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2)) := by
        have hL1 : 2 * M * ((fVal j - μ / 2 * ‖x j‖ ^ 2 - 1 / (2 * M) * ‖g j - μ • x j‖ ^ 2) +
            (⟪g j - μ • x j, x i - x j⟫_ℝ -
              1 / M * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ)) =
            2 * M * (fVal j - μ / 2 * ‖x j‖ ^ 2) - ‖g j - μ • x j‖ ^ 2 +
              2 * M * ⟪g j - μ • x j, x i - x j⟫_ℝ -
              2 * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ := by
          field_simp; ring
        have hR1 : 2 * M * (fVal i - μ / 2 * ‖x i‖ ^ 2 -
            1 / (2 * M) * (‖g j - μ • x j‖ ^ 2 +
              2 * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ +
              ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2)) =
            2 * M * (fVal i - μ / 2 * ‖x i‖ ^ 2) - ‖g j - μ • x j‖ ^ 2 -
              2 * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ -
              ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2 := by
          field_simp; ring
        rw [hL1, hR1]
        linarith
      exact le_of_mul_le_mul_left hgoal (by positivity)
    set ψ : E → ℝ := fun w ↦ sSup (Set.range fun j : ι ↦ a j + ⟪h j, w - y j⟫_ℝ)
    have hψ_bdd : ∀ w : E, BddAbove (Set.range fun j : ι ↦ a j + ⟪h j, w - y j⟫_ℝ) := fun _ ↦
      (Set.finite_range _).bddAbove
    have hψ_le : ∀ (j : ι) (w : E), a j + ⟪h j, w - y j⟫_ℝ ≤ ψ w := fun j w ↦
      le_csSup (hψ_bdd w) ⟨j, rfl⟩
    have hψ_yi : ∀ i : ι, ψ (y i) = a i := by
      intro i
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
      · rintro _ ⟨j, rfl⟩
        exact ha_ineq i j
      · simpa only [sub_self, inner_zero_right, add_zero] using hψ_le i (y i)
    have hψ_conv : ConvexOn ℝ Set.univ ψ := by
      refine convexOn_sSup_range ι (fun j w ↦ a j + ⟪h j, w - y j⟫_ℝ) (fun j ↦ ?_) hψ_bdd
      convert convexOn_inner_const_add (h j) (a j - ⟪h j, y j⟫_ℝ) using 2 with w
      rw [inner_sub_right, real_inner_comm w (h j)]
      ring
    set φ : E → ℝ := fun z ↦ sInf (Set.range fun w : E ↦ ψ w + M / 2 * ‖z - w‖ ^ 2)
    have hφ_lower : ∀ (i : ι) (z w : E),
        φVal i + ⟪h i, z - x i⟫_ℝ ≤ ψ w + M / 2 * ‖z - w‖ ^ 2 := by
      intro i z w
      have h1 := hψ_le i w
      set d : E := w - (z - (1 / M) • h i)
      have hwy : w - y i = (z - x i) + d := by
        dsimp only [y, d]; abel
      have hzw : z - w = (1 / M) • h i - d := by
        dsimp only [d]; abel
      have hnorm_zw : ‖z - w‖ ^ 2 =
          (1 / M) ^ 2 * ‖h i‖ ^ 2 - 2 * (1 / M) * ⟪h i, d⟫_ℝ + ‖d‖ ^ 2 := by
        rw [hzw, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hM.le),
          real_inner_smul_left]
        ring
      have hinner_wy : ⟪h i, w - y i⟫_ℝ = ⟪h i, z - x i⟫_ℝ + ⟪h i, d⟫_ℝ := by
        rw [hwy, inner_add_right]
      dsimp only [a] at h1
      rw [hinner_wy] at h1
      rw [hnorm_zw]
      have hd_nonneg : 0 ≤ M / 2 * ‖d‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have halg : -(1 / (2 * M) * ‖h i‖ ^ 2) + ⟪h i, d⟫_ℝ +
          M / 2 * ((1 / M) ^ 2 * ‖h i‖ ^ 2 - 2 * (1 / M) * ⟪h i, d⟫_ℝ + ‖d‖ ^ 2) =
          M / 2 * ‖d‖ ^ 2 := by
        field_simp; ring
      linarith
    have hφ_bdd : ∀ z : E, BddBelow (Set.range fun w : E ↦ ψ w + M / 2 * ‖z - w‖ ^ 2) := by
      intro z
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨φVal i₀ + ⟪h i₀, z - x i₀⟫_ℝ, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact hφ_lower i₀ z w
    have hφ_subgrad : ∀ (i : ι) (z : E), φVal i + ⟪h i, z - x i⟫_ℝ ≤ φ z := by
      intro i z
      exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hφ_lower i z w)
    have hφ_val : ∀ i : ι, φ (x i) = φVal i := by
      intro i
      refine le_antisymm ?_ ?_
      · have hle := csInf_le (hφ_bdd (x i)) ⟨y i, rfl⟩
        have hxy : x i - y i = (1 / M) • h i := by dsimp only [y]; abel
        dsimp only [φ] at hle ⊢
        rw [hψ_yi i, hxy, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hM.le), mul_pow] at hle
        dsimp only [a] at hle
        have halg : φVal i - 1 / (2 * M) * ‖h i‖ ^ 2 + M / 2 * ((1 / M) ^ 2 * ‖h i‖ ^ 2) =
            φVal i := by
          field_simp; ring
        linarith
      · simpa only [sub_self, inner_zero_right, add_zero] using hφ_subgrad i (x i)
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
      simp only [smul_eq_mul]
      have heps : ∀ ε > 0, φ (t₁ • z₁ + t₂ • z₂) ≤ t₁ * φ z₁ + t₂ * φ z₂ + ε := by
        intro ε hε
        obtain ⟨_, ⟨w₁, rfl⟩, hw₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
          (lt_add_of_pos_right (φ z₁) (half_pos hε))
        obtain ⟨_, ⟨w₂, rfl⟩, hw₂⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
          (lt_add_of_pos_right (φ z₂) (half_pos hε))
        have hcomb : (t₁ • z₁ + t₂ • z₂) - (t₁ • w₁ + t₂ • w₂) =
            t₁ • (z₁ - w₁) + t₂ • (z₂ - w₂) := by
          rw [smul_sub, smul_sub]; abel
        have hnorm_comb : ‖t₁ • (z₁ - w₁) + t₂ • (z₂ - w₂)‖ ^ 2 ≤
            t₁ * ‖z₁ - w₁‖ ^ 2 + t₂ * ‖z₂ - w₂‖ ^ 2 := by
          have hcn := (convexOn_norm convex_univ).2 (mem_univ (z₁ - w₁)) (mem_univ (z₂ - w₂))
            ht₁ ht₂ ht12
          simp only [smul_eq_mul] at hcn
          have hsq : ‖t₁ • (z₁ - w₁) + t₂ • (z₂ - w₂)‖ ^ 2 ≤
              (t₁ * ‖z₁ - w₁‖ + t₂ * ‖z₂ - w₂‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcn 2
          have hdiff_sq : (t₁ * ‖z₁ - w₁‖ + t₂ * ‖z₂ - w₂‖) ^ 2 =
              (t₁ + t₂) * (t₁ * ‖z₁ - w₁‖ ^ 2 + t₂ * ‖z₂ - w₂‖ ^ 2) -
                t₁ * t₂ * (‖z₁ - w₁‖ - ‖z₂ - w₂‖) ^ 2 := by ring
          rw [hdiff_sq, ht12, one_mul] at hsq
          nlinarith [mul_nonneg ht₁ ht₂, sq_nonneg (‖z₁ - w₁‖ - ‖z₂ - w₂‖)]
        have hψw := hψ_conv.2 (mem_univ w₁) (mem_univ w₂) ht₁ ht₂ ht12
        simp only [smul_eq_mul] at hψw
        have hinf := csInf_le (hφ_bdd (t₁ • z₁ + t₂ • z₂)) ⟨t₁ • w₁ + t₂ • w₂, rfl⟩
        dsimp only [φ] at hinf ⊢
        rw [hcomb] at hinf
        have hM2 : 0 ≤ M / 2 := by positivity
        nlinarith
      by_contra hlt
      push Not at hlt
      have := heps ((φ (t₁ • z₁ + t₂ • z₂) - (t₁ * φ z₁ + t₂ * φ z₂)) / 2) (by linarith)
      linarith
    have hφ_upper : ConvexOn ℝ Set.univ (fun z ↦ M / 2 * ‖z‖ ^ 2 - φ z) := by
      have heq : (fun z : E ↦ M / 2 * ‖z‖ ^ 2 - φ z) =
          fun z ↦ sSup (Set.range fun w : E ↦ M * ⟪z, w⟫_ℝ - M / 2 * ‖w‖ ^ 2 - ψ w) := by
        ext z
        refine le_antisymm ?_ ?_
        · have hle_sub : M / 2 * ‖z‖ ^ 2 -
              sSup (Set.range fun u : E ↦ M * ⟪z, u⟫_ℝ - M / 2 * ‖u‖ ^ 2 - ψ u) ≤
              sInf (Set.range fun w : E ↦ ψ w + M / 2 * ‖z - w‖ ^ 2) := by
            refine le_csInf (Set.range_nonempty (fun w : E ↦ ψ w + M / 2 * ‖z - w‖ ^ 2)) ?_
            rintro _ ⟨w, rfl⟩
            have hle : M * ⟪z, w⟫_ℝ - M / 2 * ‖w‖ ^ 2 - ψ w ≤
                sSup (Set.range fun u : E ↦ M * ⟪z, u⟫_ℝ - M / 2 * ‖u‖ ^ 2 - ψ u) := by
              refine le_csSup ?_ ⟨w, rfl⟩
              obtain ⟨i₀⟩ := ‹Nonempty ι›
              refine ⟨M / 2 * ‖z‖ ^ 2 - (φVal i₀ + ⟪h i₀, z - x i₀⟫_ℝ), ?_⟩
              rintro _ ⟨u, rfl⟩
              have h1 := hφ_lower i₀ z u
              have hnorm_zw : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, u⟫_ℝ + ‖u‖ ^ 2 :=
                norm_sub_sq_real z u
              rw [hnorm_zw] at h1
              linarith
            have hnorm_zw : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real z w
            dsimp only
            rw [hnorm_zw]
            linarith
          dsimp only [φ]
          linarith
        · refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨w, rfl⟩
          have h1 := csInf_le (hφ_bdd z) ⟨w, rfl⟩
          dsimp only [φ] at h1 ⊢
          have hnorm_zw : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real z w
          rw [hnorm_zw] at h1
          linarith
      rw [heq]
      refine convexOn_sSup_range E
        (fun w z ↦ M * ⟪z, w⟫_ℝ - M / 2 * ‖w‖ ^ 2 - ψ w) (fun w ↦ ?_) (fun z ↦ ?_)
      · convert convexOn_inner_const_add (M • w) (-M / 2 * ‖w‖ ^ 2 - ψ w) using 2 with z
        rw [real_inner_smul_right]
        ring
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        refine ⟨M / 2 * ‖z‖ ^ 2 - (φVal i₀ + ⟪h i₀, z - x i₀⟫_ℝ), ?_⟩
        rintro _ ⟨u, rfl⟩
        have h1 := hφ_lower i₀ z u
        have hnorm_zw : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real z u
        rw [hnorm_zw] at h1
        linarith
    refine ⟨fun z ↦ φ z + μ / 2 * ‖z‖ ^ 2, ⟨strongConvexOn_iff_convex.2 ?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · convert hφ_conv using 1
      ext z; ring
    · convert hφ_upper using 1
      ext z; dsimp only [M]; ring
    · dsimp only
      rw [hφ_val i]
      dsimp only [φVal]
      ring
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      have h1 := hφ_subgrad i z
      rw [← hφ_val i] at h1
      have hnorm : ‖z‖ ^ 2 = ‖x i‖ ^ 2 + 2 * ⟪x i, z - x i⟫_ℝ + ‖z - x i‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real (x i) (z - x i)
      dsimp only [φVal, h] at h1 ⊢
      simp only [innerₗ_apply_apply]
      rw [inner_sub_left, real_inner_smul_left] at h1
      rw [real_inner_comm (g i) (z - x i), hnorm]
      have hquad_nonneg : 0 ≤ μ / 2 * ‖z - x i‖ ^ 2 := by positivity
      linarith [show μ / 2 * (‖x i‖ ^ 2 + 2 * ⟪x i, z - x i⟫_ℝ + ‖z - x i‖ ^ 2) =
        μ / 2 * ‖x i‖ ^ 2 + μ * ⟪x i, z - x i⟫_ℝ + μ / 2 * ‖z - x i‖ ^ 2 by ring]

/-! ### Difference-of-convex descent lemma (Abbaszadehpeivasti–de Klerk–Zamani) -/

/-- **Difference-of-convex descent lemma:** let `f₁ ∈ HasBoundedCurvature μ₁ L₁` and
`f₂ ∈ HasBoundedCurvature μ₂ L₂` with `μ₂ < L₁`, and assume `fStar ≤ f₁ y - f₂ y` for all
`y : E`. If `g₁ ∈ ∂f₁(x)` and `g₂ ∈ ∂f₂(x)`, then
`fStar ≤ (f₁ x - f₂ x) - 1 / (2 * (L₁ - μ₂)) * ‖g₁ - g₂‖ ^ 2`. -/
theorem sub_div_two_mul_norm_sub_sq_le_of_hasBoundedCurvature {μ₁ L₁ μ₂ L₂ fStar : ℝ}
    {f₁ f₂ : E → ℝ} (hf₁ : HasBoundedCurvature μ₁ L₁ f₁) (hf₂ : HasBoundedCurvature μ₂ L₂ f₂)
    (hL₁μ₂ : μ₂ < L₁) (hmin : ∀ y : E, fStar ≤ f₁ y - f₂ y) {x g₁ g₂ : E}
    (hg₁ : g₁ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f₁ z : EReal)) x)
    (hg₂ : g₂ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f₂ z : EReal)) x) :
    fStar ≤ (f₁ x - f₂ x) - 1 / (2 * (L₁ - μ₂)) * ‖g₁ - g₂‖ ^ 2 := by
  have hpos : 0 < L₁ - μ₂ := sub_pos.2 hL₁μ₂
  have hne : L₁ - μ₂ ≠ 0 := hpos.ne'
  set y : E := x - (1 / (L₁ - μ₂)) • (g₁ - g₂)
  have h1 := hf₁.le_add_inner_add_half_of_mem_subdifferential hg₁ y
  have h2 := hf₂.add_inner_add_half_le_of_mem_subdifferential hg₂ y
  have hyx : y - x = -((1 / (L₁ - μ₂)) • (g₁ - g₂)) := by dsimp only [y]; abel
  have hynorm : ‖y - x‖ ^ 2 = (1 / (L₁ - μ₂)) ^ 2 * ‖g₁ - g₂‖ ^ 2 := by
    rw [hyx, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hpos.le), mul_pow]
  have hyin : ⟪g₁ - g₂, y - x⟫_ℝ = -(1 / (L₁ - μ₂)) * ‖g₁ - g₂‖ ^ 2 := by
    rw [hyx, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hdiff_in : ⟪g₁, y - x⟫_ℝ - ⟪g₂, y - x⟫_ℝ = -(1 / (L₁ - μ₂)) * ‖g₁ - g₂‖ ^ 2 := by
    rw [← inner_sub_left, hyin]
  have hfy := hmin y
  rw [hynorm] at h1 h2
  have halg : -(1 / (L₁ - μ₂)) * ‖g₁ - g₂‖ ^ 2 +
      (L₁ - μ₂) / 2 * ((1 / (L₁ - μ₂)) ^ 2 * ‖g₁ - g₂‖ ^ 2) =
      -(1 / (2 * (L₁ - μ₂)) * ‖g₁ - g₂‖ ^ 2) := by
    field_simp; ring
  linarith

end BoundedCurvature

end Optimization
