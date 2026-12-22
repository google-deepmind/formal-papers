/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Hessian

/-!
# Convex Duality in General Norms and Adaptive Telescoping Sums

General-norm strong convexity and smoothness on real vector and inner product spaces, second-order
directional and Hessian criteria, global Kakade–Shalev-Shwartz–Tewari Fenchel duality, local
second-order Hessian duality, Legendre gradient inversion and Bregman divergence duality,
general-norm co-coercivity, and adaptive-step telescoping sum inequalities.

## Main declarations

* `TauCeti.IsStronglyConvexWrt`, `TauCeti.IsSmoothWrt`, `TauCeti.IsDualNormPair`: general-norm
  strong convexity, smoothness, dual-norm pairs, and Bregman/subgradient characterizations.
* `TauCeti.sub_sub_deriv_le_of_second_deriv_le`, `TauCeti.isSmoothWrt_of_second_fderiv_le`,
  `TauCeti.isStronglyConvexWrt_of_le_second_fderiv`, `TauCeti.isSmoothWrt_of_inner_hessian_le`,
  `TauCeti.isStronglyConvexWrt_of_le_inner_hessian`: second-order smoothness/strong convexity.
* `TauCeti.isStronglyConvexWrt_fenchelConjugate_of_isSmoothWrt`,
  `TauCeti.isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt`,
  `TauCeti.dual_norm_gradient_sub_sq_le_two_mul_bregman`,
  `TauCeti.bregmanDivergence_fenchelConjugate_gradient`,
  `TauCeti.le_inner_hessian_of_fenchelConjugate_hessian_le`: global/local Fenchel duality,
  Legendre gradient inversion, Bregman duality, and co-coercivity.
* `TauCeti.sum_mul_le_sub_of_step_bound`, `TauCeti.sum_div_add_sum_le_log`,
  `TauCeti.sum_div_sqrt_add_sum_le_two_sqrt`, `TauCeti.sqrt_sum_le_sum_div_sqrt_sum`: adaptive sums.
* `TauCeti.exists_isStronglyConvexWrt_and_not`, `TauCeti.exists_isSmoothWrt_and_not`,
  `TauCeti.exists_isDualNormPair_and_not`: nontrivial positive and negative witnesses.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace TauCeti

/-! ### Strong convexity, smoothness, and dual-norm pairs -/

section GeneralNormDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {s t : Set E} {p p₁ p₂ : E → ℝ} {σ σ₁ σ₂ c : ℝ} {f g : E → ℝ}

/-- `f : E → ℝ` is `σ`-strongly convex on `s` with respect to `p : E → ℝ` if `s` is convex and
`f (a • x + b • y) ≤ a * f x + b * f y - a * b * (σ / 2 * (p (x - y)) ^ 2)` on `s`. -/
def IsStronglyConvexWrt (s : Set E) (p : E → ℝ) (σ : ℝ) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ a * f x + b * f y - a * b * (σ / 2 * (p (x - y)) ^ 2)

/-- Defining formula of `TauCeti.IsStronglyConvexWrt`. -/
theorem isStronglyConvexWrt_def (s : Set E) (p : E → ℝ) (σ : ℝ) (f : E → ℝ) :
    IsStronglyConvexWrt s p σ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ a * f x + b * f y - a * b * (σ / 2 * (p (x - y)) ^ 2) :=
  Iff.rfl

/-- `simp`-normal unfolding of `TauCeti.IsStronglyConvexWrt`. -/
@[simp, grind =] theorem isStronglyConvexWrt_iff : IsStronglyConvexWrt s p σ f ↔
    Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ a * f x + b * f y - a * b * (σ / 2 * (p (x - y)) ^ 2) := Iff.rfl

/-- The domain of a strongly convex function is convex. -/
theorem IsStronglyConvexWrt.convex (hf : IsStronglyConvexWrt s p σ f) : Convex ℝ s := hf.1

/-- Zero-modulus strong convexity coincides with `ConvexOn`. -/
theorem isStronglyConvexWrt_zero_iff : IsStronglyConvexWrt s p 0 f ↔ ConvexOn ℝ s f := by
  simp [IsStronglyConvexWrt, ConvexOn, smul_eq_mul]

/-- A `σ`-strongly convex function with `σ ≥ 0` is convex on `s`. -/
theorem IsStronglyConvexWrt.convexOn (hf : IsStronglyConvexWrt s p σ f) (hσ : 0 ≤ σ) :
    ConvexOn ℝ s f :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have : 0 ≤ a * b * (σ / 2 * (p (x - y)) ^ 2) := by positivity
    simpa only [smul_eq_mul] using le_trans (hf.2 hx hy ha hb hab) (by linarith)⟩

/-- Lowering the strong convexity modulus preserves `TauCeti.IsStronglyConvexWrt`. -/
theorem IsStronglyConvexWrt.mono_modulus (hσ : σ₁ ≤ σ₂) (hf : IsStronglyConvexWrt s p σ₂ f) :
    IsStronglyConvexWrt s p σ₁ f :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ (hf.2 hx hy ha hb hab).trans <| by
    have : 0 ≤ a * b * (p (x - y)) ^ 2 := by positivity
    nlinarith⟩

/-- Shrinking the nonnegative gauge preserves `TauCeti.IsStronglyConvexWrt` for `σ ≥ 0`. -/
theorem IsStronglyConvexWrt.mono_norm (hσ : 0 ≤ σ) (hp : ∀ v, 0 ≤ p₁ v ∧ p₁ v ≤ p₂ v)
    (hf : IsStronglyConvexWrt s p₂ σ f) : IsStronglyConvexWrt s p₁ σ f :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ (hf.2 hx hy ha hb hab).trans <| by
    have hsq := sq_le_sq' (by linarith [(hp (x - y)).1, (hp (x - y)).2]) (hp (x - y)).2
    have : 0 ≤ a * b * (σ / 2) := by positivity
    nlinarith⟩

/-- Restricting `TauCeti.IsStronglyConvexWrt` to a convex subset preserves strong convexity. -/
theorem IsStronglyConvexWrt.subset (hf : IsStronglyConvexWrt s p σ f) (hts : t ⊆ s)
    (ht : Convex ℝ t) : IsStronglyConvexWrt t p σ f :=
  ⟨ht, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hts hx) (hts hy) ha hb hab⟩

/-- Adding two strongly convex functions with respect to the same gauge adds their moduli. -/
theorem IsStronglyConvexWrt.add (hf : IsStronglyConvexWrt s p σ₁ f)
    (hg : IsStronglyConvexWrt s p σ₂ g) :
    IsStronglyConvexWrt s p (σ₁ + σ₂) (fun x ↦ f x + g x) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦ by linarith [hf.2 hx hy ha hb hab, hg.2 hx hy ha hb hab]⟩

/-- Multiplying a `σ`-strongly convex function by `c ≥ 0` scales the modulus by `c`. -/
theorem IsStronglyConvexWrt.const_mul (hc : 0 ≤ c) (hf : IsStronglyConvexWrt s p σ f) :
    IsStronglyConvexWrt s p (c * σ) (fun x ↦ c * f x) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦ by
    linarith [mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc]⟩

/-- Pullback of strong convexity along a linear map `T : F →ₗ[ℝ] E`. -/
theorem IsStronglyConvexWrt.comp_linearMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hf : IsStronglyConvexWrt s p σ f) (T : F →ₗ[ℝ] E) :
    IsStronglyConvexWrt (T ⁻¹' s) (fun v ↦ p (T v)) σ (fun x ↦ f (T x)) :=
  ⟨hf.1.linear_preimage T, fun _ hx _ hy _ _ ha hb hab ↦ by
    simpa only [map_add, map_smul, map_sub] using hf.2 hx hy ha hb hab⟩

/-- First-order sufficient condition for `TauCeti.IsStronglyConvexWrt` with homogeneous `p`. -/
theorem isStronglyConvexWrt_of_tangent_le (hs : Convex ℝ s)
    (hp : ∀ (c : ℝ) (v : E), p (c • v) = |c| * p v) (ℓ : E → E →ₗ[ℝ] ℝ)
    (h : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → f x + ℓ x (y - x) + σ / 2 * (p (y - x)) ^ 2 ≤ f y) :
    IsStronglyConvexWrt s p σ f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y; have hz := hs hx hy ha hb hab
  have hxz : x - z = b • (x - y) := by
    simpa only [hab, one_smul] using (by module : (a + b) • x - (a • x + b • y) = b • (x - y))
  have hyz : y - z = (-a) • (x - y) := by
    simpa only [hab, one_smul] using (by module : (a + b) • y - (a • x + b • y) = (-a) • (x - y))
  have h1 := h hz hx; have h2 := h hz hy
  rw [hxz, hp b (x - y), abs_of_nonneg hb, map_smul, smul_eq_mul] at h1
  rw [hyz, hp (-a) (x - y), abs_neg, abs_of_nonneg ha, map_smul, smul_eq_mul] at h2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have halg : a * (f z + b * ℓ z (x - y) + σ / 2 * (b * p (x - y)) ^ 2) +
      b * (f z + (-a) * ℓ z (x - y) + σ / 2 * (a * p (x - y)) ^ 2) =
      (a + b) * f z + a * b * (a + b) * (σ / 2 * (p (x - y)) ^ 2) := by ring
  rw [halg, hab, one_mul, mul_one] at hcomb; linarith
end GeneralNormDefs

section NormedDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : Set E} {p q q₁ q₂ : E → ℝ} {σ L L₁ L₂ c : ℝ} {f g : E → ℝ} {f' : E →L[ℝ] ℝ} {x y : E}

/-- With the ambient norm `norm`, `TauCeti.IsStronglyConvexWrt` coincides with `StrongConvexOn`. -/
theorem isStronglyConvexWrt_norm_iff : IsStronglyConvexWrt s norm σ f ↔ StrongConvexOn s σ f := by
  simp [IsStronglyConvexWrt, StrongConvexOn, UniformConvexOn, smul_eq_mul]

/-- First-order necessary condition for `TauCeti.IsStronglyConvexWrt` via `HasFDerivWithinAt`. -/
theorem IsStronglyConvexWrt.add_add_le_of_hasFDerivWithinAt (hf : IsStronglyConvexWrt s p σ f)
    (hp_neg : ∀ v, p (-v) = p v) (hx : x ∈ s) (hy : y ∈ s) (hd : HasFDerivWithinAt f f' s x) :
    f x + f' (y - x) + σ / 2 * (p (y - x)) ^ 2 ≤ f y := by
  set φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hφ : HasDerivWithinAt φ (f' (y - x)) (Ioi 0) 0 :=
    HasDerivWithinAt.mono_of_mem_nhdsWithin (hd.hasLineDerivWithinAt (y - x)) <|
      mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun _ ht ↦ hf.1.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
      slope φ 0 t ≤ f y - f x - (1 - t) * (σ / 2 * (p (y - x)) ^ 2) := fun t ht ↦ by
    have hconv := hf.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module, ← neg_sub y x, hp_neg] at hconv
    simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]; rw [div_le_iff₀ ht.1]; nlinarith
  have hlim : Tendsto (fun t : ℝ ↦ f y - f x - (1 - t) * (σ / 2 * (p (y - x)) ^ 2)) (𝓝[>] 0)
      (𝓝 (f y - f x - (1 - 0) * (σ / 2 * (p (y - x)) ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  linarith [le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ)
    hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)]

/-- Bregman lower bound from `TauCeti.IsStronglyConvexWrt` at a point of differentiability. -/
theorem IsStronglyConvexWrt.bregmanDivergence_ge (hf : IsStronglyConvexWrt s p σ f)
    (hp_neg : ∀ v, p (-v) = p v) (hx : x ∈ s) (hy : y ∈ s) (hd : DifferentiableAt ℝ f y) :
    σ / 2 * (p (x - y)) ^ 2 ≤ bregmanDivergence f x y := by
  have h := hf.add_add_le_of_hasFDerivWithinAt hp_neg hy hx hd.hasFDerivAt.hasFDerivWithinAt
  rw [bregmanDivergence_def]; linarith

/-- First-order Bregman equivalence for `TauCeti.IsStronglyConvexWrt` on a convex set. -/
theorem isStronglyConvexWrt_iff_bregmanDivergence_ge (hs : Convex ℝ s)
    (hp : ∀ (c : ℝ) (v : E), p (c • v) = |c| * p v) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    IsStronglyConvexWrt s p σ f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → σ / 2 * (p (x - y)) ^ 2 ≤ bregmanDivergence f x y := by
  have hp_neg : ∀ v, p (-v) = p v := fun v ↦ by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hp (-1) v
  refine ⟨fun h _ hx _ hy ↦ h.bregmanDivergence_ge hp_neg hx hy (hf _ hy), fun h ↦
    isStronglyConvexWrt_of_tangent_le hs hp (fun x ↦ (fderiv ℝ f x : E →ₗ[ℝ] ℝ)) fun _ hx _ hy ↦ ?_⟩
  have hxy := h hy hx; rw [bregmanDivergence_def] at hxy; dsimp; linarith

/-- `f : E → ℝ` is `L`-smooth on `s` with respect to `q : E → ℝ` if `f` is Fréchet differentiable
on `s` and `bregmanDivergence f y x ≤ L / 2 * (q (y - x)) ^ 2` for all `x, y ∈ s`. -/
def IsSmoothWrt (s : Set E) (q : E → ℝ) (L : ℝ) (f : E → ℝ) : Prop :=
  (∀ x ∈ s, DifferentiableAt ℝ f x) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → bregmanDivergence f y x ≤ L / 2 * (q (y - x)) ^ 2

/-- Defining formula of `TauCeti.IsSmoothWrt`. -/
theorem isSmoothWrt_def (s : Set E) (q : E → ℝ) (L : ℝ) (f : E → ℝ) :
    IsSmoothWrt s q L f ↔
      (∀ x ∈ s, DifferentiableAt ℝ f x) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → bregmanDivergence f y x ≤ L / 2 * (q (y - x)) ^ 2 :=
  Iff.rfl

/-- `simp`-normal unfolding of `TauCeti.IsSmoothWrt`. -/
@[simp, grind =] theorem isSmoothWrt_iff : IsSmoothWrt s q L f ↔
    (∀ x ∈ s, DifferentiableAt ℝ f x) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → bregmanDivergence f y x ≤ L / 2 * (q (y - x)) ^ 2 := Iff.rfl

/-- Differentiability at any point of `s` for an `L`-smooth function on `s`. -/
theorem IsSmoothWrt.differentiableAt (hf : IsSmoothWrt s q L f) (hx : x ∈ s) :
    DifferentiableAt ℝ f x :=
  hf.1 x hx

/-- Bregman upper bound from `TauCeti.IsSmoothWrt` for points `x, y ∈ s`. -/
theorem IsSmoothWrt.bregmanDivergence_le (hf : IsSmoothWrt s q L f) (hx : x ∈ s) (hy : y ∈ s) :
    bregmanDivergence f y x ≤ L / 2 * (q (y - x)) ^ 2 :=
  hf.2 hx hy

/-- Restricting `TauCeti.IsSmoothWrt` to a subset preserves smoothness. -/
theorem IsSmoothWrt.subset (hf : IsSmoothWrt s q L f) (hts : t ⊆ s) : IsSmoothWrt t q L f :=
  ⟨fun x hx ↦ hf.1 x (hts hx), fun _ hx _ hy ↦ hf.2 (hts hx) (hts hy)⟩

/-- Enlarging the nonnegative gauge preserves `TauCeti.IsSmoothWrt` for `L ≥ 0`. -/
theorem IsSmoothWrt.mono_norm (hL : 0 ≤ L) (hq : ∀ v, 0 ≤ q₁ v ∧ q₁ v ≤ q₂ v)
    (hf : IsSmoothWrt s q₁ L f) : IsSmoothWrt s q₂ L f :=
  ⟨hf.1, fun x hx y hy ↦ (hf.2 hx hy).trans <| by
    have hsq := sq_le_sq' (by linarith [(hq (y - x)).1, (hq (y - x)).2]) (hq (y - x)).2
    nlinarith⟩

/-- Descent inequality for `TauCeti.IsSmoothWrt` in explicit `HasFDerivAt` form. -/
theorem IsSmoothWrt.apply_le_of_hasFDerivAt (hf : IsSmoothWrt s q L f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasFDerivAt f f' x) : f y ≤ f x + f' (y - x) + L / 2 * (q (y - x)) ^ 2 := by
  have hb := hf.2 hx hy; rw [hd.bregmanDivergence_eq] at hb; linarith

/-- Increasing the smoothness constant preserves `TauCeti.IsSmoothWrt`. -/
theorem IsSmoothWrt.mono_modulus (hL : L₁ ≤ L₂) (hf : IsSmoothWrt s q L₁ f) :
    IsSmoothWrt s q L₂ f :=
  ⟨hf.1, fun x hx y hy ↦ (hf.2 hx hy).trans <| by nlinarith [sq_nonneg (q (y - x))]⟩

/-- Adding two smooth functions adds their smoothness constants. -/
theorem IsSmoothWrt.add (hf : IsSmoothWrt s q L₁ f) (hg : IsSmoothWrt s q L₂ g) :
    IsSmoothWrt s q (L₁ + L₂) (fun x ↦ f x + g x) :=
  ⟨fun x hx ↦ (hf.1 x hx).add (hg.1 x hx), fun _ hx _ hy ↦ by
    rw [bregmanDivergence_add (hf.1 _ hx) (hg.1 _ hx)]; linarith [hf.2 hx hy, hg.2 hx hy]⟩

/-- Multiplying an `L`-smooth function by `c ≥ 0` scales the smoothness constant by `c`. -/
theorem IsSmoothWrt.const_mul (hc : 0 ≤ c) (hf : IsSmoothWrt s q L f) :
    IsSmoothWrt s q (c * L) (fun x ↦ c * f x) :=
  ⟨fun x hx ↦ (hf.1 x hx).const_mul c, fun _ hx _ hy ↦ by
    rw [bregmanDivergence_const_mul]; linarith [mul_le_mul_of_nonneg_left (hf.2 hx hy) hc]⟩

/-- Perturbing an `L`-smooth function by a continuous affine functional preserves `L`-smoothness. -/
theorem IsSmoothWrt.add_clm_add_const (hf : IsSmoothWrt s q L f) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsSmoothWrt s q L (fun x ↦ f x + ℓ x + c) :=
  ⟨fun x hx ↦ ((hf.1 x hx).add ℓ.differentiableAt).add_const c, fun _ hx _ hy ↦ by
    rw [bregmanDivergence_add_clm_add_const (hf.1 _ hx)]; exact hf.2 hx hy⟩
end NormedDefs

section DualNormPair
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E → ℝ}

/-- `p, q : E → ℝ` form a *dual-norm pair* on a real inner product space `E` if both are
nonnegative and absolutely homogeneous, satisfy `⟪x, v⟫_ℝ ≤ p x * q v`, and each recovers the dual
supremum of the other over the unit ball. -/
def IsDualNormPair (p q : E → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ v, 0 ≤ q v) ∧
    (∀ (c : ℝ) (x : E), p (c • x) = |c| * p x) ∧ (∀ (c : ℝ) (v : E), q (c • v) = |c| * q v) ∧
    (∀ x v, ⟪x, v⟫_ℝ ≤ p x * q v) ∧
    (∀ x, ∀ ε > 0, ∃ v, q v ≤ 1 ∧ p x - ε ≤ ⟪x, v⟫_ℝ) ∧
    (∀ v, ∀ ε > 0, ∃ x, p x ≤ 1 ∧ q v - ε ≤ ⟪x, v⟫_ℝ)

/-- Defining formula of `TauCeti.IsDualNormPair`. -/
theorem isDualNormPair_def (p q : E → ℝ) : IsDualNormPair p q ↔
    (∀ x, 0 ≤ p x) ∧ (∀ v, 0 ≤ q v) ∧
      (∀ (c : ℝ) (x : E), p (c • x) = |c| * p x) ∧ (∀ (c : ℝ) (v : E), q (c • v) = |c| * q v) ∧
      (∀ x v, ⟪x, v⟫_ℝ ≤ p x * q v) ∧
      (∀ x, ∀ ε > 0, ∃ v, q v ≤ 1 ∧ p x - ε ≤ ⟪x, v⟫_ℝ) ∧
      (∀ v, ∀ ε > 0, ∃ x, p x ≤ 1 ∧ q v - ε ≤ ⟪x, v⟫_ℝ) := Iff.rfl

/-- `simp`-normal unfolding of `TauCeti.IsDualNormPair`. -/
@[simp, grind =] theorem isDualNormPair_iff : IsDualNormPair p q ↔
    (∀ x, 0 ≤ p x) ∧ (∀ v, 0 ≤ q v) ∧
      (∀ (c : ℝ) (x : E), p (c • x) = |c| * p x) ∧ (∀ (c : ℝ) (v : E), q (c • v) = |c| * q v) ∧
      (∀ x v, ⟪x, v⟫_ℝ ≤ p x * q v) ∧
      (∀ x, ∀ ε > 0, ∃ v, q v ≤ 1 ∧ p x - ε ≤ ⟪x, v⟫_ℝ) ∧
      (∀ v, ∀ ε > 0, ∃ x, p x ≤ 1 ∧ q v - ε ≤ ⟪x, v⟫_ℝ) := Iff.rfl

/-- Nonnegativity of the left norm in a dual-norm pair. -/
theorem IsDualNormPair.nonneg_left (h : IsDualNormPair p q) (x : E) : 0 ≤ p x := h.1 x

/-- Nonnegativity of the right norm in a dual-norm pair. -/
theorem IsDualNormPair.nonneg_right (h : IsDualNormPair p q) (v : E) : 0 ≤ q v := h.2.1 v

/-- Absolute homogeneity of the left norm in a dual-norm pair. -/
theorem IsDualNormPair.smul_left (h : IsDualNormPair p q) (c : ℝ) (x : E) :
    p (c • x) = |c| * p x := h.2.2.1 c x

/-- Absolute homogeneity of the right norm in a dual-norm pair. -/
theorem IsDualNormPair.smul_right (h : IsDualNormPair p q) (c : ℝ) (v : E) :
    q (c • v) = |c| * q v := h.2.2.2.1 c v

/-- Generalized Hölder / Cauchy–Schwarz inequality for a dual-norm pair. -/
theorem IsDualNormPair.inner_le (h : IsDualNormPair p q) (x v : E) :
    ⟪x, v⟫_ℝ ≤ p x * q v := h.2.2.2.2.1 x v

/-- Dual-supremum approximation of the left norm over the right unit ball. -/
theorem IsDualNormPair.exists_dual_left (h : IsDualNormPair p q) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, q v ≤ 1 ∧ p x - ε ≤ ⟪x, v⟫_ℝ := h.2.2.2.2.2.1 x ε hε

/-- Dual-supremum approximation of the right norm over the left unit ball. -/
theorem IsDualNormPair.exists_dual_right (h : IsDualNormPair p q) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x ≤ 1 ∧ q v - ε ≤ ⟪x, v⟫_ℝ := h.2.2.2.2.2.2 v ε hε

/-- Symmetry of `TauCeti.IsDualNormPair`. -/
theorem IsDualNormPair.symm (h : IsDualNormPair p q) : IsDualNormPair q p :=
  ⟨h.nonneg_right, h.nonneg_left, h.smul_right, h.smul_left,
    fun v x ↦ by rw [real_inner_comm, mul_comm]; exact h.inner_le x v,
    fun v _ hε ↦ let ⟨x, hx, hle⟩ := h.exists_dual_right v hε; ⟨x, hx, by rwa [real_inner_comm]⟩,
    fun x _ hε ↦ let ⟨v, hv, hle⟩ := h.exists_dual_left x hε; ⟨v, hv, by rwa [real_inner_comm]⟩⟩

/-- Negation invariance of the left norm in a dual-norm pair. -/
theorem IsDualNormPair.neg_left (h : IsDualNormPair p q) (x : E) : p (-x) = p x := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using h.smul_left (-1) x

/-- Negation invariance of the right norm in a dual-norm pair. -/
theorem IsDualNormPair.neg_right (h : IsDualNormPair p q) (v : E) : q (-v) = q v := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using h.smul_right (-1) v

/-- Vanishing at zero of the left norm in a dual-norm pair. -/
theorem IsDualNormPair.map_zero_left (h : IsDualNormPair p q) : p 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using h.smul_left 0 0

/-- Vanishing at zero of the right norm in a dual-norm pair. -/
theorem IsDualNormPair.map_zero_right (h : IsDualNormPair p q) : q 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using h.smul_right 0 0

/-- Constructor for `TauCeti.IsDualNormPair` when the dual suprema are attained exactly. -/
theorem IsDualNormPair.of_exists_dual_eq (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ v, 0 ≤ q v)
    (hp_smul : ∀ (c : ℝ) (x : E), p (c • x) = |c| * p x)
    (hq_smul : ∀ (c : ℝ) (v : E), q (c • v) = |c| * q v) (hholder : ∀ x v, ⟪x, v⟫_ℝ ≤ p x * q v)
    (hp_att : ∀ x, ∃ v, q v ≤ 1 ∧ ⟪x, v⟫_ℝ = p x)
    (hq_att : ∀ v, ∃ x, p x ≤ 1 ∧ ⟪x, v⟫_ℝ = q v) : IsDualNormPair p q :=
  ⟨hp0, hq0, hp_smul, hq_smul, hholder,
    fun x ε hε ↦ let ⟨v, hv, heq⟩ := hp_att x; ⟨v, hv, by linarith⟩,
    fun v ε hε ↦ let ⟨x, hx, heq⟩ := hq_att v; ⟨x, hx, by linarith⟩⟩

/-- The ambient Hilbert norm is self-dual on any real inner product space. -/
theorem isDualNormPair_norm : IsDualNormPair (norm : E → ℝ) norm := by
  have hatt : ∀ x : E, ∃ v : E, ‖v‖ ≤ 1 ∧ ⟪x, v⟫_ℝ = ‖x‖ := fun x ↦ by
    by_cases hx : x = 0
    · exact ⟨0, by simp, by simp [hx]⟩
    · refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]
  exact IsDualNormPair.of_exists_dual_eq norm_nonneg norm_nonneg
    (fun c x ↦ by rw [norm_smul, Real.norm_eq_abs]) (fun c v ↦ by rw [norm_smul, Real.norm_eq_abs])
    real_inner_le_norm hatt fun v ↦ let ⟨x, hx, heq⟩ := hatt v; ⟨x, hx, by rwa [real_inner_comm]⟩

private lemma IsDualNormPair.mul_sq_le_of_forall_unit (hd : IsDualNormPair p q)
    {x : E} {c B : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ w : E, q w ≤ 1 → 0 ≤ ⟪x, w⟫_ℝ → c * ⟪x, w⟫_ℝ ^ 2 ≤ B) : c * (p x) ^ 2 ≤ B := by
  by_cases hp0 : p x = 0
  · simpa [hp0] using hstep 0 (by rw [hd.map_zero_right]; norm_num) (by simp)
  · have hlim : Tendsto (fun ε : ℝ ↦ c * (p x - ε) ^ 2) (𝓝[>] 0) (𝓝 (c * (p x) ^ 2)) :=
      ((by fun_prop : Continuous fun ε : ℝ ↦ c * (p x - ε) ^ 2).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim
      (mem_of_superset (Ioo_mem_nhdsGT (lt_of_le_of_ne (hd.nonneg_left x) (Ne.symm hp0)))
        fun ε hε ↦ ?_)
    obtain ⟨w, hw, hwin⟩ := hd.exists_dual_left x hε.1
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hε.2]) hwin) hc).trans
      (hstep w hw (by linarith [hε.2]))

/-- Subgradient quadratic lower bound for a strongly convex function, without differentiability. -/
theorem IsStronglyConvexWrt.subgradient_tangent_le {σ : ℝ} {f : E → ℝ} {x y : E}
    (hf : IsStronglyConvexWrt Set.univ p σ f) (hp_neg : ∀ v, p (-v) = p v)
    (hy : y ∈ subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) (z : E) :
    f x + ⟪y, z - x⟫_ℝ + σ / 2 * (p (z - x)) ^ 2 ≤ f z := by
  have hsub := (mem_subdifferential_coe_iff (innerₗ E) f).1 hy
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪y, z - x⟫_ℝ + (1 - t) * (σ / 2 * (p (z - x)) ^ 2) ≤ f z - f x := fun t ht ↦ by
    have hconv := hf.2 (mem_univ x) (mem_univ z) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hlin := hsub ((1 - t) • x + t • z)
    rw [show (1 - t) • x + t • z - x = t • (z - x) by module, innerₗ_apply_apply,
      real_inner_smul_left, real_inner_comm] at hlin
    rw [← neg_sub z x, hp_neg] at hconv; exact le_of_mul_le_mul_left (by nlinarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ ⟪y, z - x⟫_ℝ + (1 - t) * (σ / 2 * (p (z - x)) ^ 2)) (𝓝[>] 0)
      (𝓝 (⟪y, z - x⟫_ℝ + (1 - 0) * (σ / 2 * (p (z - x)) ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  linarith [le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)]
end DualNormPair

/-! ### Second-order smoothness and strong convexity criteria -/

section SecondOrder
/-- One-dimensional second-order Taylor upper bound on `[0, 1]`. -/
theorem sub_sub_deriv_le_of_second_deriv_le {g g' g'' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t)
    (hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' t) (Icc 0 1) t)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, g'' t ≤ C) : g 1 ≤ g 0 + g' 0 + C / 2 := by
  let φ : ℝ → ℝ := fun t ↦ g 0 + g' 0 * t + C / 2 * t ^ 2 - g t
  let φ' : ℝ → ℝ := fun t ↦ g' 0 + C * t - g' t
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht ↦
    ((by simpa using ((hasDerivAt_id t).const_mul (g' 0)).const_add (g 0) :
      HasDerivAt (fun r : ℝ ↦ g 0 + g' 0 * r) (g' 0) t).add
      (by convert (hasDerivAt_pow 2 t).const_mul (C / 2) using 1; push_cast; ring :
        HasDerivAt (fun r : ℝ ↦ C / 2 * r ^ 2) (C * t) t)).hasDerivWithinAt.sub (hg t ht)
  have hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ' (C - g'' t) (Icc 0 1) t := fun t ht ↦
    (by simpa using ((hasDerivAt_id t).const_mul C).const_add (g' 0) :
      HasDerivAt (fun r : ℝ ↦ g' 0 + C * r) C t).hasDerivWithinAt.sub (hg' t ht)
  have hφ'_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ' t ht).continuousWithinAt)
    (fun t ht ↦ (hφ' t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ sub_nonneg.2 (hC t (interior_subset ht))
  have h01 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ t ht).continuousWithinAt)
    (fun t ht ↦ (hφ t (interior_subset ht)).mono interior_subset) (fun t ht ↦ by
      simpa [φ'] using hφ'_mono (left_mem_Icc.2 zero_le_one) (interior_subset ht)
        (interior_subset ht).1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [φ] at h01; linarith

/-- One-dimensional second-order Taylor lower bound on `[0, 1]`. -/
theorem le_sub_sub_deriv_of_le_second_deriv {g g' g'' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t)
    (hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' t) (Icc 0 1) t)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, C ≤ g'' t) : g 0 + g' 0 + C / 2 ≤ g 1 := by
  linarith [sub_sub_deriv_le_of_second_deriv_le (g := fun t ↦ -g t) (g' := fun t ↦ -g' t)
    (g'' := fun t ↦ -g'' t) (C := -C) (fun t ht ↦ (hg t ht).neg) (fun t ht ↦ (hg' t ht).neg)
    (fun t ht ↦ neg_le_neg (hC t ht))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {p q : E → ℝ} {σ L : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
  {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}
private lemma hasDerivAt_line_second_fderiv (hs : Convex ℝ s)
    (hf' : ∀ z ∈ s, HasFDerivAt f (f' z) z) (hf'' : ∀ z ∈ s, HasFDerivAt f' (f'' z) z)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ ↦ f (AffineMap.lineMap x y r))
        (f' (AffineMap.lineMap x y t) (y - x)) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ ↦ f' (AffineMap.lineMap x y r) (y - x))
        (f'' (AffineMap.lineMap x y t) (y - x) (y - x)) (Icc 0 1) t) := by
  have hmaps := hs.mapsTo_lineMap hx hy
  refine ⟨fun t ht ↦ ((hf' _ (hmaps ht)).comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap).hasDerivWithinAt, fun t ht ↦ ?_⟩
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
    ((ContinuousLinearMap.apply ℝ ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t
      ((hf'' _ (hmaps ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap)).hasDerivWithinAt

/-- **Second-order smoothness criterion**: `f'' z h h ≤ L * (q h) ^ 2` ⇒ `IsSmoothWrt s q L f`. -/
theorem isSmoothWrt_of_second_fderiv_le (hs : Convex ℝ s)
    (hf' : ∀ z ∈ s, HasFDerivAt f (f' z) z) (hf'' : ∀ z ∈ s, HasFDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ s, ∀ h : E, f'' z h h ≤ L * (q h) ^ 2) : IsSmoothWrt s q L f := by
  refine ⟨fun x hx ↦ (hf' x hx).differentiableAt, fun x hx y hy ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasDerivAt_line_second_fderiv hs hf' hf'' hx hy
  have hle := sub_sub_deriv_le_of_second_deriv_le h1 h2 fun t ht ↦
    hbound _ (hs.mapsTo_lineMap hx hy ht) (y - x)
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at hle
  rw [(hf' x hx).bregmanDivergence_eq]; linarith

/-- **Second-order strong convexity criterion**: `σ * (p h) ^ 2 ≤ f'' z h h` ⇒ strong convexity. -/
theorem isStronglyConvexWrt_of_le_second_fderiv (hs : Convex ℝ s)
    (hp : ∀ (c : ℝ) (v : E), p (c • v) = |c| * p v)
    (hf' : ∀ z ∈ s, HasFDerivAt f (f' z) z) (hf'' : ∀ z ∈ s, HasFDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ s, ∀ h : E, σ * (p h) ^ 2 ≤ f'' z h h) : IsStronglyConvexWrt s p σ f := by
  refine isStronglyConvexWrt_of_tangent_le hs hp (fun z ↦ (f' z : E →ₗ[ℝ] ℝ)) fun x hx y hy ↦ ?_
  obtain ⟨h1, h2⟩ := hasDerivAt_line_second_fderiv hs hf' hf'' hx hy
  have hle := le_sub_sub_deriv_of_le_second_deriv h1 h2 fun t ht ↦
    hbound _ (hs.mapsTo_lineMap hx hy ht) (y - x)
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at hle
  dsimp; linarith
end SecondOrder

section InnerSecondOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Set E} {p q : E → ℝ} {σ L : ℝ} {f : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E}
/-- Second-order smoothness criterion in terms of gradient `g` and Hessian `H`. -/
theorem isSmoothWrt_of_inner_hessian_le (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : ∀ z ∈ s, HasFDerivAt g (H z) z)
    (hbound : ∀ z ∈ s, ∀ h : E, ⟪H z h, h⟫_ℝ ≤ L * (q h) ^ 2) : IsSmoothWrt s q L f :=
  isSmoothWrt_of_second_fderiv_le hs hf
    (fun z hz ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp z (hg z hz)) fun z hz h ↦ by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]; exact hbound z hz h

/-- Second-order strong convexity criterion in terms of gradient `g` and Hessian `H`. -/
theorem isStronglyConvexWrt_of_le_inner_hessian (hs : Convex ℝ s)
    (hp : ∀ (c : ℝ) (v : E), p (c • v) = |c| * p v)
    (hf : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : ∀ z ∈ s, HasFDerivAt g (H z) z)
    (hbound : ∀ z ∈ s, ∀ h : E, σ * (p h) ^ 2 ≤ ⟪H z h, h⟫_ℝ) : IsStronglyConvexWrt s p σ f :=
  isStronglyConvexWrt_of_le_second_fderiv hs hp hf
    (fun z hz ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp z (hg z hz)) fun z hz h ↦ by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]; exact hbound z hz h
end InnerSecondOrder

/-! ### Smoothness–strong-convexity duality, Legendre inversion, and local Hessian duality -/

section GlobalDuality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convex_epigraph_coe {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hf

private lemma convex_epigraph_of_eq_fenchelConjugate {f g : E → ℝ}
    (hg : ∀ θ, (g θ : EReal) = fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ) :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ p.2} := by
  simpa only [hg] using convex_epigraph_fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))

private lemma sq_mul_le_sq_of_le_one {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (t * r) ^ 2 ≤ t ^ 2 :=
  sq_le_sq' (by nlinarith) (mul_le_of_le_one_right ht hr1)

/-- **Smoothness-to-strong-convexity Fenchel duality** (Kakade–Shalev-Shwartz–Tewari): if `f` is
globally `L`-smooth wrt `q` (`0 < L`), `(p, q)` is a dual-norm pair, and `g` represents `f⋆` on
convex `s`, then `g` is `(1 / L)`-strongly convex on `s` wrt `p`. -/
theorem isStronglyConvexWrt_fenchelConjugate_of_isSmoothWrt {s : Set E} {p q : E → ℝ} {L : ℝ}
    {f g : E → ℝ} (hs : Convex ℝ s) (hd : IsDualNormPair p q) (hL : 0 < L)
    (hf : IsSmoothWrt Set.univ q L f)
    (hg : ∀ y ∈ s, (g y : EReal) = fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) y) :
    IsStronglyConvexWrt s p (1 / L) g := by
  refine ⟨hs, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  set y := a • y₁ + b • y₂; have hy := hs hy₁ hy₂ ha hb hab
  suffices h : a * b * (1 / L / 2) * (p (y₁ - y₂)) ^ 2 ≤ a * g y₁ + b * g y₂ - g y by linarith
  refine hd.mul_sq_le_of_forall_unit (by positivity) fun w hw hpos ↦ ?_
  set t := ⟪y₁ - y₂, w⟫_ℝ; set v := (t / L) • w
  have hle_ereal : (g y : EReal) ≤
      ((a * g y₁ + b * g y₂ - a * b * (1 / L / 2) * t ^ 2 : ℝ) : EReal) := by
    rw [hg y hy]; refine fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    set x₁ := x + b • v; set x₂ := x - a • v
    have hfy : ∀ z u, u ∈ s → ⟪z, u⟫_ℝ - f z ≤ g u := fun z u hu ↦ by
      have hsub := sub_le_fenchelConjugate (innerₗ E) (fun w ↦ (f w : EReal)) z u
      rwa [← hg u hu, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
    have hsm1 := hf.2 (mem_univ x) (mem_univ x₁); have hsm2 := hf.2 (mem_univ x) (mem_univ x₂)
    rw [bregmanDivergence_def, show x₁ - x = b • v by simp [x₁], map_smul, smul_eq_mul,
      hd.smul_right b v, abs_of_nonneg hb] at hsm1
    rw [bregmanDivergence_def, show x₂ - x = (-a) • v by simp [x₂, sub_eq_add_neg, neg_smul],
      map_smul, smul_eq_mul, hd.smul_right (-a) v, abs_neg, abs_of_nonneg ha] at hsm2
    have hcomb_f : a * f x₁ + b * f x₂ ≤ f x + a * b * (L / 2 * (q v) ^ 2) := by
      have hadd := add_le_add
        (mul_le_mul_of_nonneg_left hsm1 ha) (mul_le_mul_of_nonneg_left hsm2 hb)
      have hl : a * (f x₁ - f x - b * fderiv ℝ f x v) + b * (f x₂ - f x - (-a) * fderiv ℝ f x v) =
          a * f x₁ + b * f x₂ - (a + b) * f x := by ring
      have hr : a * (L / 2 * (b * q v) ^ 2) + b * (L / 2 * (a * q v) ^ 2) =
          a * b * (a + b) * (L / 2 * (q v) ^ 2) := by ring
      rw [hl, hr, hab, one_mul, mul_one] at hadd; linarith
    have hcomb_in : a * ⟪x₁, y₁⟫_ℝ + b * ⟪x₂, y₂⟫_ℝ = ⟪x, y⟫_ℝ + a * b * ⟪v, y₁ - y₂⟫_ℝ := by
      simp only [x₁, x₂, y, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have hv_in : ⟪v, y₁ - y₂⟫_ℝ = t ^ 2 / L := by
      simp only [v, t, inner_smul_left, RCLike.conj_to_real, real_inner_comm w (y₁ - y₂)]; ring
    have hqv_sq : (q v) ^ 2 ≤ (t / L) ^ 2 := by
      rw [hd.smul_right (t / L) w, abs_of_nonneg (div_nonneg hpos hL.le)]
      exact sq_mul_le_sq_of_le_one (div_nonneg hpos hL.le) (hd.nonneg_right w) hw
    have hquad : 1 / L / 2 * t ^ 2 ≤ ⟪v, y₁ - y₂⟫_ℝ - L / 2 * (q v) ^ 2 := by
      have : t ^ 2 / L - L / 2 * (t / L) ^ 2 = 1 / L / 2 * t ^ 2 := by field_simp [hL.ne']; ring
      nlinarith
    have hcomb_fy := add_le_add (mul_le_mul_of_nonneg_left (hfy x₁ y₁ hy₁) ha)
      (mul_le_mul_of_nonneg_left (hfy x₂ y₂ hy₂) hb)
    linarith [mul_le_mul_of_nonneg_left hquad (mul_nonneg ha hb)]
  rw [EReal.coe_le_coe_iff] at hle_ereal; linarith
end GlobalDuality

section CompleteDuality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p q f g : E → ℝ}

private lemma gradient_mem_subdifferential_coe (hf : ConvexOn ℝ Set.univ f)
    {x : E} (hd : DifferentiableAt ℝ f x) :
    ∇ f x ∈ subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := by
  have h := gradient_toReal_mem_subdifferential (convex_epigraph_coe hf)
    (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) (by simpa only [EReal.toReal_coe] using hd)
  simpa only [EReal.toReal_coe] using h

private lemma mem_subdifferential_of_gradient_fenchelConjugate
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hg : ∀ θ, (g θ : EReal) = fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    {y : E} (hg_diff : DifferentiableAt ℝ g y) :
    y ∈ subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) (∇ g y) := by
  have hbiconj := fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (f := fun z ↦ (f z : EReal))
    (convex_epigraph_coe hf_conv)
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc EReal.coe_strictMono.monotone)
    fun _ ↦ EReal.coe_ne_bot _
  have hmem_g : ∇ g y ∈ subdifferential (innerₗ E)
      (fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) y := by
    rw [← funext hg]
    have h := gradient_toReal_mem_subdifferential (convex_epigraph_of_eq_fenchelConjugate hg)
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (by simpa only [EReal.toReal_coe] using hg_diff)
    simpa only [EReal.toReal_coe] using h
  simpa only [flip_innerₗ, hbiconj] using
    mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) hmem_g

/-- **Legendre gradient inversion** (forward): on a real Hilbert space, if `f` is convex on `univ`,
`g` represents `f⋆` everywhere, `f` is differentiable at `x`, and `g` is differentiable at `∇ f x`,
then `∇ g (∇ f x) = x`. -/
theorem gradient_fenchelConjugate_comp_gradient (hf_conv : ConvexOn ℝ Set.univ f)
    (hg : ∀ θ, (g θ : EReal) = fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    {x : E} (hf_diff : DifferentiableAt ℝ f x) (hg_diff : DifferentiableAt ℝ g (∇ f x)) :
    ∇ g (∇ f x) = x := by
  have hmem_g : x ∈ subdifferential (innerₗ E)
      (fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) (∇ f x) := by
    simpa only [flip_innerₗ] using mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ E) (gradient_mem_subdifferential_coe hf_conv hf_diff)
  have hg_toReal : (fun θ ↦ (fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ).toReal) = g :=
    funext fun θ ↦ by rw [← hg θ, EReal.toReal_coe]
  have hgrad := gradient_toReal_eq_of_mem_subdifferential hmem_g
    (Eventually.of_forall fun θ ↦ by rw [← hg θ]; exact EReal.coe_ne_top _) (by rwa [hg_toReal])
  rwa [hg_toReal] at hgrad

/-- **Legendre gradient inversion** (reverse): on a real Hilbert space, if `f` is convex on `univ`
and lower semicontinuous, `g` represents `f⋆` everywhere, `g` is differentiable at `y`, and `f` is
differentiable at `∇ g y`, then `∇ f (∇ g y) = y`. -/
theorem gradient_comp_gradient_fenchelConjugate (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f)
    (hg : ∀ θ, (g θ : EReal) = fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    {y : E} (hg_diff : DifferentiableAt ℝ g y) (hf_diff : DifferentiableAt ℝ f (∇ g y)) :
    ∇ f (∇ g y) = y := by
  have hgrad := gradient_toReal_eq_of_mem_subdifferential
    (mem_subdifferential_of_gradient_fenchelConjugate hf_conv hf_lsc hg hg_diff)
    (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using hf_diff)
  simpa only [EReal.toReal_coe] using hgrad

/-- **Bregman divergence duality**: on a real Hilbert space, if `f` is convex on `univ`, `g`
represents `f⋆` everywhere, `f` is differentiable at `x` and `y`, and `g` is differentiable at
`∇ f y`, then `D_g(∇ f x, ∇ f y) = D_f(y, x)`. -/
theorem bregmanDivergence_fenchelConjugate_gradient (hf_conv : ConvexOn ℝ Set.univ f)
    (hg : ∀ θ, (g θ : EReal) = fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    {x y : E} (hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y)
    (hgy : DifferentiableAt ℝ g (∇ f y)) :
    bregmanDivergence g (∇ f x) (∇ f y) = bregmanDivergence f y x := by
  have hfy : ∀ z, DifferentiableAt ℝ f z → g (∇ f z) = ⟪z, ∇ f z⟫_ℝ - f z := fun z hz ↦ by
    have heq := (mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).1
      (gradient_mem_subdifferential_coe hf_conv hz)
    rw [← hg (∇ f z), ← EReal.coe_add, innerₗ_apply_apply, EReal.coe_eq_coe_iff] at heq; linarith
  rw [hgy.hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    hx.hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    hfy x hx, hfy y hy, gradient_fenchelConjugate_comp_gradient hf_conv hg hy hgy]
  simp only [InnerProductSpace.toDual_apply_apply, inner_sub_right]
  rw [real_inner_comm (∇ f x) y, real_inner_comm (∇ f x) x]; ring

/-- **Strong-convexity-to-smoothness Fenchel duality** (Kakade–Shalev-Shwartz–Tewari): if `f` is
`σ`-strongly convex wrt `p` (`0 < σ`) and l.s.c., `(p, q)` is a dual-norm pair, and `g` represents
`f⋆` and is everywhere differentiable, then `g` is `(1 / σ)`-smooth on `Set.univ` wrt `q`. -/
theorem isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt {σ : ℝ} (hd : IsDualNormPair p q)
    (hσ : 0 < σ) (hf : IsStronglyConvexWrt Set.univ p σ f) (hf_lsc : LowerSemicontinuous f)
    (hg : ∀ θ, (g θ : EReal) = fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hg_diff : ∀ θ, DifferentiableAt ℝ g θ) : IsSmoothWrt Set.univ q (1 / σ) g := by
  refine ⟨fun θ _ ↦ hg_diff θ, fun y₁ _ y₂ _ ↦ ?_⟩
  set x₁ := ∇ g y₁
  have hmem_f := mem_subdifferential_of_gradient_fenchelConjugate (hf.convexOn hσ.le) hf_lsc hg
    (hg_diff y₁)
  have hfy1 : f x₁ + g y₁ = ⟪x₁, y₁⟫_ℝ := by
    have heq := (mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).1 hmem_f
    rwa [← hg y₁, ← EReal.coe_add, innerₗ_apply_apply, EReal.coe_eq_coe_iff] at heq
  have hle_ereal : (g y₂ : EReal) ≤
      ((g y₁ + ⟪x₁, y₂ - y₁⟫_ℝ + 1 / σ / 2 * (q (y₂ - y₁)) ^ 2 : ℝ) : EReal) := by
    rw [hg y₂]; refine fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsc := hf.subgradient_tangent_le hd.neg_left hmem_f x
    have hholder := hd.inner_le (x - x₁) (y₂ - y₁)
    have hsq : 0 ≤ (σ * p (x - x₁) - q (y₂ - y₁)) ^ 2 / (2 * σ) := by positivity
    have hyoung : 1 / σ / 2 * (q (y₂ - y₁)) ^ 2 -
        (p (x - x₁) * q (y₂ - y₁) - σ / 2 * (p (x - x₁)) ^ 2) =
        (σ * p (x - x₁) - q (y₂ - y₁)) ^ 2 / (2 * σ) := by field_simp [hσ.ne']; ring
    have hinner : ⟪x, y₂⟫_ℝ - ⟪y₁, x - x₁⟫_ℝ =
        ⟪x₁, y₁⟫_ℝ + ⟪x₁, y₂ - y₁⟫_ℝ + ⟪x - x₁, y₂ - y₁⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_comm y₁ x, real_inner_comm y₁ x₁]; ring
    linarith
  rw [EReal.coe_le_coe_iff] at hle_ereal
  rw [(hg_diff y₁).hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply]; linarith

/-- **General-norm co-coercivity**: convex `L`-smooth `f` wrt `p` (`0 < L`) with dual-norm pair
`(p, q)` satisfies `(q (∇ f x - ∇ f y)) ^ 2 ≤ 2 * L * D_f(x, y)`. -/
theorem dual_norm_gradient_sub_sq_le_two_mul_bregman {L : ℝ} (hd : IsDualNormPair p q)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f) (hf_sm : IsSmoothWrt Set.univ p L f) (x y : E) :
    (q (∇ f x - ∇ f y)) ^ 2 ≤ 2 * L * bregmanDivergence f x y := by
  have hf_diff : Differentiable ℝ f := fun z ↦ hf_sm.1 z (mem_univ z)
  have hbreg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg hf_diff).1 hf_conv
  let h : E → ℝ := fun z ↦ f z + (innerSL ℝ (-∇ f y)) z + (⟪∇ f y, y⟫_ℝ - f y)
  have hh_eq : ∀ z, h z = bregmanDivergence f z y := fun z ↦ by
    rw [(hf_diff y).hasGradientAt.hasFDerivAt.bregmanDivergence_eq]
    simp only [h, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left,
      inner_sub_right]; ring
  have hh_sm : IsSmoothWrt Set.univ p L h := hf_sm.add_clm_add_const _ _
  have hh_grad : HasFDerivAt h (innerSL ℝ (∇ f x - ∇ f y)) x := by
    convert ((hf_diff x).hasGradientAt.hasFDerivAt.add
      (innerSL ℝ (-∇ f y)).hasFDerivAt).add_const (⟪∇ f y, y⟫_ℝ - f y) using 1
    ext v; simp only [add_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_sub_left, inner_neg_left]; ring
  suffices hs : 1 * (q (∇ f x - ∇ f y)) ^ 2 ≤ 2 * L * bregmanDivergence f x y by linarith
  refine hd.symm.mul_sq_le_of_forall_unit zero_le_one fun v hv hpos ↦ ?_
  set t := ⟪∇ f x - ∇ f y, v⟫_ℝ; set z := x - (t / L) • v
  have hdesc := hh_sm.apply_le_of_hasFDerivAt (mem_univ x) (mem_univ z) hh_grad
  rw [hh_eq z, hh_eq x, show z - x = (-(t / L)) • v by simp [z, sub_eq_add_neg, neg_smul],
    innerSL_apply_apply, inner_smul_right, hd.smul_left (-(t / L)) v, abs_neg,
    abs_of_nonneg (div_nonneg hpos hL.le)] at hdesc
  have hpv_sq := sq_mul_le_sq_of_le_one (div_nonneg hpos hL.le) (hd.nonneg_left v) hv
  have heq : -(t / L) * t + L / 2 * (t / L) ^ 2 = -(t ^ 2 / (2 * L)) := by field_simp [hL.ne']; ring
  have hstep : t ^ 2 / (2 * L) ≤ bregmanDivergence f x y := by nlinarith [hbreg_nn z y]
  have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ 2 * L by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
end CompleteDuality

section LocalHessianDuality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **Symmetric-operator Hessian duality**: symmetric PSD `A` with `⟪A v, v⟫_ℝ ≤ M * (q v) ^ 2`
(`0 < M`), dual-norm pair `(p, q)`, and `A (B x) = x` imply `(1 / M) * (p x) ^ 2 ≤ ⟪B x, x⟫_ℝ`. -/
theorem le_inner_of_inner_le_sq_of_rightInv {p q : E → ℝ} {M : ℝ} {A B : E →L[ℝ] E} {x : E}
    (hd : IsDualNormPair p q) (hM : 0 < M) (hA : (A : E →ₗ[ℝ] E).IsPositive)
    (hbound : ∀ v : E, ⟪A v, v⟫_ℝ ≤ M * (q v) ^ 2) (hinv : A (B x) = x) :
    (1 / M) * (p x) ^ 2 ≤ ⟪B x, x⟫_ℝ := by
  refine hd.mul_sq_le_of_forall_unit (by positivity) fun w hw hpos ↦ ?_
  set t := ⟪x, w⟫_ℝ; set v := (t / M) • w
  have hpsd : 0 ≤ ⟪A (B x - v), B x - v⟫_ℝ := hA.2 (B x - v)
  have hexp : ⟪A (B x - v), B x - v⟫_ℝ = ⟪B x, x⟫_ℝ - 2 * ⟪x, v⟫_ℝ + ⟪A v, v⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      show ⟪A v, B x⟫_ℝ = ⟪v, A (B x)⟫_ℝ from hA.1 v (B x), hinv,
      real_inner_comm x (B x), real_inner_comm v x]; ring
  have hv : 2 * ⟪x, v⟫_ℝ - M * (q v) ^ 2 ≤ ⟪B x, x⟫_ℝ := by linarith [hbound v]
  rw [show ⟪x, v⟫_ℝ = t / M * t from by simp [v, t, inner_smul_right],
    hd.smul_right (t / M) w, abs_of_nonneg (div_nonneg hpos hM.le)] at hv
  have hsq := sq_mul_le_sq_of_le_one (div_nonneg hpos hM.le) (hd.nonneg_right w) hw
  have heq : 2 * (t / M * t) - M * (t / M) ^ 2 = 1 / M * t ^ 2 := by field_simp [hM.ne']; ring
  nlinarith

/-- **Local second-order Hessian duality for Fenchel conjugates**: local Hessians `H_primal` of
convex `f` at `x` and `H_dual` of `f⋆` at `∇ f x` satisfy `⟪H_dual v, v⟫_ℝ ≤ M * (q v) ^ 2`
(`0 < M`) ⇒ `(1 / M) * (p v) ^ 2 ≤ ⟪H_primal v, v⟫_ℝ`. -/
theorem le_inner_hessian_of_fenchelConjugate_hessian_le [CompleteSpace E]
    {p q : E → ℝ} {M : ℝ} {f g : E → ℝ} {H_primal H_dual : E →L[ℝ] E} {x : E}
    (hd : IsDualNormPair p q) (hM : 0 < M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hg : ∀ θ, (g θ : EReal) = fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hf_diff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) (hH_primal : HasFDerivAt (∇ f) H_primal x)
    (hg_diff : ∀ᶠ θ in 𝓝 (∇ f x), DifferentiableAt ℝ g θ)
    (hH_dual : HasFDerivAt (∇ g) H_dual (∇ f x))
    (hbound : ∀ v : E, ⟪H_dual v, v⟫_ℝ ≤ M * (q v) ^ 2) (v : E) :
    (1 / M) * (p v) ^ 2 ≤ ⟪H_primal v, v⟫_ℝ := by
  have hg_conv : ConvexOn ℝ Set.univ g := by
    have hdom : {θ | (g θ : EReal) ≠ ⊤} = Set.univ := by ext θ; simp
    simpa only [hdom, (funext fun _ ↦ EReal.toReal_coe _ : (fun θ ↦ (g θ : EReal).toReal) = g)]
      using convexOn_toReal (convex_epigraph_of_eq_fenchelConjugate hg) fun _ ↦ EReal.coe_ne_bot _
  have hcomp_eq : (∇ g ∘ ∇ f) =ᶠ[𝓝 x] id := by
    filter_upwards [hf_diff, hH_primal.continuousAt.eventually hg_diff] with z hfz hgz
    exact gradient_fenchelConjugate_comp_gradient hf_conv hg hfz hgz
  have hid := ((hH_dual.comp x hH_primal).congr_of_eventuallyEq hcomp_eq.symm).unique
    (hasFDerivAt_id x)
  exact le_inner_of_inner_le_sq_of_rightInv hd hM
    (hg_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem hg_diff hH_dual) hbound
    (by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congr_arg (fun L : E →L[ℝ] E ↦ L v) hid)
end LocalHessianDuality

/-! ### Adaptive-step telescoping sum lemmas -/

section AdaptiveSums
variable {a₀ : ℝ} {a : ℕ → ℝ} {φ φ' w : ℝ → ℝ} {n : ℕ}

/-- General telescoping bound for partial sums from `(v - u) * w v ≤ φ v - φ u`. -/
theorem sum_mul_le_sub_of_step_bound (ha : ∀ i < n, 0 ≤ a i)
    (hstep : ∀ u v, a₀ ≤ u → u ≤ v → v ≤ a₀ + ∑ i ∈ Finset.range n, a i →
      (v - u) * w v ≤ φ v - φ u) :
    ∑ i ∈ Finset.range n, a i * w (a₀ + ∑ j ∈ Finset.range (i + 1), a j) ≤
      φ (a₀ + ∑ i ∈ Finset.range n, a i) - φ a₀ := by
  let S : ℕ → ℝ := fun k ↦ a₀ + ∑ j ∈ Finset.range k, a j
  have hS_step : ∀ i ∈ Finset.range n, a i * w (S (i + 1)) ≤ φ (S (i + 1)) - φ (S i) := by
    intro i hi; have hi_lt := Finset.mem_range.1 hi
    have hdiff : S (i + 1) - S i = a i := by simp only [S, Finset.sum_range_succ]; ring
    have h1 : a₀ ≤ S i := le_add_of_nonneg_right <|
      Finset.sum_nonneg fun j hj ↦ ha j (lt_trans (Finset.mem_range.1 hj) hi_lt)
    have h3 : S (i + 1) ≤ S n := add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_of_lt hi_lt)) fun j hj _ ↦ ha j (Finset.mem_range.1 hj)) a₀
    simpa only [hdiff] using hstep (S i) (S (i + 1)) h1 (by linarith [ha i hi_lt]) h3
  calc ∑ i ∈ Finset.range n, a i * w (S (i + 1))
      ≤ ∑ i ∈ Finset.range n, (φ (S (i + 1)) - φ (S i)) := Finset.sum_le_sum hS_step
    _ = φ (S n) - φ (S 0) := Finset.sum_range_sub (fun k ↦ φ (S k)) n
    _ = φ (a₀ + ∑ i ∈ Finset.range n, a i) - φ a₀ := by simp [S]

/-- Concave differentiable telescoping bound on `[a₀, a₀ + ∑_{i < n} a_i]`. -/
theorem sum_mul_deriv_le_sub_of_concaveOn (ha : ∀ i < n, 0 ≤ a i)
    (hφ : ConcaveOn ℝ (Icc a₀ (a₀ + ∑ i ∈ Finset.range n, a i)) φ)
    (hderiv : ∀ v ∈ Icc a₀ (a₀ + ∑ i ∈ Finset.range n, a i), HasDerivAt φ (φ' v) v) :
    ∑ i ∈ Finset.range n, a i * φ' (a₀ + ∑ j ∈ Finset.range (i + 1), a j) ≤
      φ (a₀ + ∑ i ∈ Finset.range n, a i) - φ a₀ := by
  refine sum_mul_le_sub_of_step_bound ha fun u v hu huv hv ↦ ?_
  have hsc := isStronglyConvexWrt_zero_iff (p := fun _ ↦ 0).2 hφ.neg
  have htan := hsc.add_add_le_of_hasFDerivWithinAt (fun _ ↦ rfl) ⟨hu.trans huv, hv⟩
    ⟨hu, huv.trans hv⟩ (hderiv v ⟨hu.trans huv, hv⟩).neg.hasFDerivAt.hasFDerivWithinAt
  simp only [ContinuousLinearMap.toSpanSingleton_apply, Pi.neg_apply, smul_eq_mul, zero_div, sq,
    zero_mul, add_zero] at htan; linarith

/-- **Adaptive logarithmic sum inequality** (`a₀ > 0`, `a ≥ 0`). -/
theorem sum_div_add_sum_le_log (ha₀ : 0 < a₀) (ha : ∀ i < n, 0 ≤ a i) :
    ∑ i ∈ Finset.range n, a i / (a₀ + ∑ j ∈ Finset.range (i + 1), a j) ≤
      Real.log (1 + (∑ i ∈ Finset.range n, a i) / a₀) := by
  have hstep := sum_mul_le_sub_of_step_bound (a₀ := a₀) (φ := Real.log) (w := fun t ↦ t⁻¹) ha
    fun u v hu huv _ ↦ by
      have hu_pos := lt_of_lt_of_le ha₀ hu; have hv_pos := lt_of_lt_of_le hu_pos huv
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hv_pos hu_pos)
      rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h1
      have : (v - u) * v⁻¹ = 1 - (v / u)⁻¹ := by field_simp [hu_pos.ne', hv_pos.ne']
      linarith
  have hsum_nn := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_range.1 hi)
  have hlog : Real.log (a₀ + ∑ i ∈ Finset.range n, a i) - Real.log a₀ =
      Real.log (1 + (∑ i ∈ Finset.range n, a i) / a₀) := by
    rw [← Real.log_div (by linarith) ha₀.ne']; congr 1; field_simp [ha₀.ne']
  simpa only [div_eq_mul_inv, hlog] using hstep

/-- Unit-offset specialization of `TauCeti.sum_div_add_sum_le_log`. -/
theorem sum_div_one_add_sum_le_log (ha : ∀ i < n, 0 ≤ a i) :
    ∑ i ∈ Finset.range n, a i / (1 + ∑ j ∈ Finset.range (i + 1), a j) ≤
      Real.log (1 + ∑ i ∈ Finset.range n, a i) := by
  simpa only [div_one] using sum_div_add_sum_le_log (a₀ := 1) zero_lt_one ha

/-- **Adaptive square-root sum inequality** (offset `a₀ ≥ 0`, `a ≥ 0`). -/
theorem sum_div_sqrt_add_sum_le_two_sqrt (ha₀ : 0 ≤ a₀) (ha : ∀ i < n, 0 ≤ a i) :
    ∑ i ∈ Finset.range n, a i / Real.sqrt (a₀ + ∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * (Real.sqrt (a₀ + ∑ i ∈ Finset.range n, a i) - Real.sqrt a₀) := by
  have hstep := sum_mul_le_sub_of_step_bound (a₀ := a₀)
    (φ := fun t ↦ 2 * Real.sqrt t) (w := fun t ↦ (Real.sqrt t)⁻¹) ha fun u v hu huv _ ↦ by
      have hu_nn := ha₀.trans hu; have hv_nn := hu_nn.trans huv
      by_cases hv0 : v = 0
      · simp [hv0, le_antisymm (hv0 ▸ huv) hu_nn]
      · have hdiff : v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
          nlinarith [Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
        have hfac : (Real.sqrt v + Real.sqrt u) * (Real.sqrt v)⁻¹ ≤ 2 := by
          rw [mul_inv_le_iff₀ (Real.sqrt_pos.2 (lt_of_le_of_ne hv_nn (Ne.symm hv0)))]
          linarith [Real.sqrt_le_sqrt huv]
        rw [hdiff, mul_assoc]
        linarith [mul_le_mul_of_nonneg_left hfac (sub_nonneg.2 (Real.sqrt_le_sqrt huv))]
  simpa only [div_eq_mul_inv, mul_sub] using hstep

/-- Zero-offset adaptive square-root sum inequality (McMahan–Streeter). -/
theorem sum_div_sqrt_sum_le_two_sqrt (ha : ∀ i < n, 0 ≤ a i) :
    ∑ i ∈ Finset.range n, a i / Real.sqrt (∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * Real.sqrt (∑ i ∈ Finset.range n, a i) := by
  simpa only [zero_add, Real.sqrt_zero, sub_zero] using
    sum_div_sqrt_add_sum_le_two_sqrt (a₀ := 0) le_rfl ha

/-- Matching lower bound: `√(∑_{i < n} a_i) ≤ ∑_{i < n} a_i / √(∑_{j ≤ i} a_j)` for `a ≥ 0`. -/
theorem sqrt_sum_le_sum_div_sqrt_sum (ha : ∀ i < n, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ Finset.range n, a i) ≤
      ∑ i ∈ Finset.range n, a i / Real.sqrt (∑ j ∈ Finset.range (i + 1), a j) := by
  set S := ∑ i ∈ Finset.range n, a i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_range.1 hi)
  by_cases hS0 : S = 0
  · rw [hS0, Real.sqrt_zero]; exact Finset.sum_nonneg fun i hi ↦ by
      exact div_nonneg (ha i (Finset.mem_range.1 hi)) (Real.sqrt_nonneg _)
  · have hsqrt_pos := Real.sqrt_pos.2 (lt_of_le_of_ne hS_nn (Ne.symm hS0))
    calc Real.sqrt S = ∑ i ∈ Finset.range n, a i / Real.sqrt S := by
          rw [← Finset.sum_div, eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt hS_nn]
      _ ≤ ∑ i ∈ Finset.range n, a i / Real.sqrt (∑ j ∈ Finset.range (i + 1), a j) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi_lt := Finset.mem_range.1 hi; have hai := ha i hi_lt
            by_cases hai0 : a i = 0
            · simp [hai0]
            · have hpart_pos : 0 < ∑ j ∈ Finset.range (i + 1), a j := by
                rw [Finset.sum_range_succ]; linarith [lt_of_le_of_ne hai (Ne.symm hai0),
                  Finset.sum_nonneg fun j hj ↦ ha j (lt_trans (Finset.mem_range.1 hj) hi_lt)]
              refine div_le_div_of_nonneg_left hai (Real.sqrt_pos.2 hpart_pos)
                (Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.succ_le_of_lt hi_lt))
                  fun j hj _ ↦ ha j (Finset.mem_range.1 hj))
end AdaptiveSums

/-! ### Positive and negative separation witnesses on nontrivial spaces -/

section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
/-- Positive and negative witnesses for `TauCeti.IsStronglyConvexWrt` on `[Nontrivial E]`. -/
theorem exists_isStronglyConvexWrt_and_not :
    (∃ f : E → ℝ, IsStronglyConvexWrt Set.univ norm 1 f) ∧
      (∃ f : E → ℝ, ¬ IsStronglyConvexWrt Set.univ norm 1 f) := by
  refine ⟨⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, ?_⟩, ⟨fun _ ↦ 0, fun h ↦ ?_⟩⟩
  · rw [isStronglyConvexWrt_iff_bregmanDivergence_ge convex_univ
      (fun c v ↦ by rw [norm_smul, Real.norm_eq_abs])
      (fun x _ ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)]
    intro _ _ _ _; rw [bregmanDivergence_half_norm_sq]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hb := h.bregmanDivergence_ge norm_neg (mem_univ v) (mem_univ 0) (differentiableAt_const _)
    simp only [bregmanDivergence_def, fderiv_const_apply, sub_zero, zero_apply, sub_self] at hb
    nlinarith [norm_pos_iff.2 hv]

/-- Positive and negative witnesses for `TauCeti.IsSmoothWrt` on `[Nontrivial E]`. -/
theorem exists_isSmoothWrt_and_not :
    (∃ f : E → ℝ, IsSmoothWrt Set.univ norm 1 f) ∧
      (∃ f : E → ℝ, ¬ IsSmoothWrt Set.univ norm 1 f) := by
  refine ⟨⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, ⟨fun x _ ↦ (hasFDerivAt_half_norm_sq x).differentiableAt,
    fun _ _ _ _ ↦ by rw [bregmanDivergence_half_norm_sq]⟩⟩, ⟨fun x ↦ ‖x‖ ^ 2, fun h ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hb := h.2 (mem_univ (0 : E)) (mem_univ v)
  have heq : (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by ext z; ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq, sub_zero] at hb
  nlinarith [norm_pos_iff.2 hv]

/-- Positive and negative witnesses for `TauCeti.IsDualNormPair` on `[Nontrivial E]`. -/
theorem exists_isDualNormPair_and_not :
    (∃ p q : E → ℝ, IsDualNormPair p q) ∧ (∃ p q : E → ℝ, ¬ IsDualNormPair p q) := by
  refine ⟨⟨norm, norm, isDualNormPair_norm⟩, ⟨norm, fun _ ↦ 0, fun h ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := h.inner_le v v; rw [real_inner_self_eq_norm_sq, mul_zero] at hle
  nlinarith [norm_pos_iff.2 hv]
end Witnesses

end TauCeti
