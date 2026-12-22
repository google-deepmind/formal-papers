/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# Relative Strong Convexity and Nonsmooth Bregman Proximity Operators

This module develops the coordinate-free theory of relative `ρ`-strong convexity of possibly
nonsmooth functions with respect to differentiable Bregman reference potentials on real inner
product spaces, together with constrained variational and three-point inequalities and minimizer
existence/uniqueness for nonsmooth Bregman proximity subproblems under standard Lean axioms.

## Main declarations

- `Optimization.IsRelativelyStronglyConvexOn`, `Optimization.isRelativelyStronglyConvexOn_def`,
  `Optimization.isRelativelyStronglyConvexOn_iff`,
  `Optimization.isRelativelyStronglyConvexOn_univ_iff`: subgradient definition of relative
  `ρ`-strong convexity on a subset `s ⊆ H` and its global subdifferential specialization on
  `Set.univ`.
- `Optimization.isRelativelyStronglyConvexOn_zero`,
  `Optimization.IsRelativelyStronglyConvexOn.mono`,
  `Optimization.IsRelativelyStronglyConvexOn.const_mul`: structural properties of relative strong
  convexity.
- `Optimization.isRelativelyStronglyConvexOn_of_convexOn_sub`,
  `Optimization.convexOn_sub_of_isRelativelyStronglyConvexOn`,
  `Optimization.isRelativelyStronglyConvexOn_of_isRelativelyWeaklyConvexOn_neg`,
  `Optimization.isRelativelyStronglyConvexOn_iff_isRelativelyWeaklyConvexOn_neg`,
  `Optimization.isRelativelyStronglyConvexOn_iff_bregmanDivergence_ge`,
  `Optimization.isRelativelyStronglyConvexOn_univ_iff_convexOn_sub`,
  `Optimization.strongConvexOn_iff_convexOn_sub_half_norm_sq`: equivalences between relative
  `ρ`-strong convexity, convexity of `f - ρ • ψ`, and Bregman divergence lower bounds, plus
  Euclidean specialization.
- `Optimization.nonsmoothBregmanProxObj`, `Optimization.nonsmoothBregmanProxObj_def`,
  `Optimization.nonsmoothBregmanProxObj_apply`, `Optimization.nonsmoothBregmanProxObj_self`:
  nonsmooth Bregman proximity objective `x ↦ f x + α * bregmanDivergence φ x a`.
- `Optimization.nonsmoothBregmanProxObj_variational_le`,
  `Optimization.nonsmoothBregmanProxObj_three_point_le`,
  `Optimization.nonsmoothBregmanProxObj_gradient_variational_le`: constrained variational and
  three-point Bregman proximity inequalities allowing distinct proximity and curvature kernels.
- `Optimization.existsUnique_isMinOn_nonsmoothBregmanProxObj`,
  `Optimization.nonsmoothBregmanProx`, `Optimization.nonsmoothBregmanProx_def`,
  `Optimization.nonsmoothBregmanProx_mem_of_exists`,
  `Optimization.isMinOn_nonsmoothBregmanProx_of_exists`: existence, uniqueness, and selector API
  for constrained nonsmooth Bregman proximity minimizers on proper real Hilbert spaces.
- `Optimization.isRelativelyStronglyConvexOn_mul_self`,
  `Optimization.not_isRelativelyStronglyConvexOn_mul_self_of_lt`: non-vacuity and modulus-sharpness
  theorems on nontrivial real Hilbert spaces.

## References

* Jintao Yu, Hongjin He, *A Triple-Bregman Balanced Primal-Dual Algorithm for Saddle Point
  Problems*, arXiv:2506.07117 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Optimization

section RelativeStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-valued function `f : H → ℝ` is `ρ`-strongly convex relative to a reference potential
`ψ : H → ℝ` on `s : Set H` if every constrained subgradient `ν` of `f` on `s` at `x ∈ s` satisfies
`f x + ⟪ν, y - x⟫_ℝ + ρ * bregmanDivergence ψ y x ≤ f y` for all `y ∈ s`. -/
def IsRelativelyStronglyConvexOn (s : Set H) (ρ : ℝ) (ψ f : H → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ ν : H, (∀ z ∈ s, f x + ⟪z - x, ν⟫_ℝ ≤ f z) →
    f x + ⟪ν, y - x⟫_ℝ + ρ * bregmanDivergence ψ y x ≤ f y

/-- Definitional unfolding of `IsRelativelyStronglyConvexOn`. -/
theorem isRelativelyStronglyConvexOn_def (s : Set H) (ρ : ℝ) (ψ f : H → ℝ) :
    IsRelativelyStronglyConvexOn s ρ ψ f =
      (∀ x ∈ s, ∀ y ∈ s, ∀ ν : H, (∀ z ∈ s, f x + ⟪z - x, ν⟫_ℝ ≤ f z) →
        f x + ⟪ν, y - x⟫_ℝ + ρ * bregmanDivergence ψ y x ≤ f y) := by
  rfl

/-- Logical characterization of `IsRelativelyStronglyConvexOn`. -/
@[simp, grind =]
theorem isRelativelyStronglyConvexOn_iff {s : Set H} {ρ : ℝ} {ψ f : H → ℝ} :
    IsRelativelyStronglyConvexOn s ρ ψ f ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ ν : H, (∀ z ∈ s, f x + ⟪z - x, ν⟫_ℝ ≤ f z) →
        f x + ⟪ν, y - x⟫_ℝ + ρ * bregmanDivergence ψ y x ≤ f y :=
  Iff.rfl

/-- On `Set.univ`, `IsRelativelyStronglyConvexOn` coincides with the subgradient characterization
over `TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x`. -/
theorem isRelativelyStronglyConvexOn_univ_iff {ρ : ℝ} {ψ f : H → ℝ} :
    IsRelativelyStronglyConvexOn Set.univ ρ ψ f ↔
      ∀ x y : H, ∀ ν ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x,
        f x + ⟪ν, y - x⟫_ℝ + ρ * bregmanDivergence ψ y x ≤ f y := by
  rw [isRelativelyStronglyConvexOn_iff]
  constructor
  · intro h x y ν hν
    rw [TauCeti.mem_subdifferential_coe_iff] at hν
    exact h x trivial y trivial ν fun z _ ↦ hν z
  · intro h x _ y _ ν hν
    apply h x y ν
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    exact hν z trivial

/-- Every function is `0`-strongly convex relative to any potential `ψ` on any subset `s`. -/
theorem isRelativelyStronglyConvexOn_zero (s : Set H) (ψ f : H → ℝ) :
    IsRelativelyStronglyConvexOn s 0 ψ f := by
  intro x _ y hy ν hν
  rw [zero_mul, add_zero, real_inner_comm]
  exact hν y hy

/-- Monotonicity of `IsRelativelyStronglyConvexOn` in the modulus `ρ` when `bregmanDivergence ψ` is
nonnegative on `s`. -/
theorem IsRelativelyStronglyConvexOn.mono {s : Set H} {ρ₁ ρ₂ : ℝ} {ψ f : H → ℝ}
    (hf : IsRelativelyStronglyConvexOn s ρ₂ ψ f) (hρ : ρ₁ ≤ ρ₂)
    (hψ : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ bregmanDivergence ψ y x) :
    IsRelativelyStronglyConvexOn s ρ₁ ψ f := by
  intro x hx y hy ν hν
  have h1 := hf x hx y hy ν hν
  have h2 : ρ₁ * bregmanDivergence ψ y x ≤ ρ₂ * bregmanDivergence ψ y x :=
    mul_le_mul_of_nonneg_right hρ (hψ x hx y hy)
  linarith

/-- Nonnegative scalar homogeneity of `IsRelativelyStronglyConvexOn`. -/
theorem IsRelativelyStronglyConvexOn.const_mul {s : Set H} {ρ c : ℝ} {ψ f : H → ℝ}
    (hf : IsRelativelyStronglyConvexOn s ρ ψ f) (hc : 0 ≤ c) :
    IsRelativelyStronglyConvexOn s (c * ρ) ψ (fun x ↦ c * f x) := by
  intro x hx y hy ν hν
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hy0 := hν y hy
    simp only [zero_mul, zero_add, add_zero] at hy0 ⊢
    rw [real_inner_comm]
    exact hy0
  · have hν' : ∀ z ∈ s, f x + ⟪z - x, c⁻¹ • ν⟫_ℝ ≤ f z := by
      intro z hz
      have hz0 := hν z hz
      rw [inner_smul_right]
      have hmul := mul_le_mul_of_nonneg_left hz0 (inv_nonneg.mpr hc_pos.le)
      have hne : c ≠ 0 := hc_pos.ne'
      calc
        f x + c⁻¹ * ⟪z - x, ν⟫_ℝ = c⁻¹ * (c * f x + ⟪z - x, ν⟫_ℝ) := by field_simp
        _ ≤ c⁻¹ * (c * f z) := hmul
        _ = f z := by field_simp
    have hbase := hf x hx y hy (c⁻¹ • ν) hν'
    rw [inner_smul_left, RCLike.conj_to_real] at hbase
    have hmul := mul_le_mul_of_nonneg_left hbase hc_pos.le
    have hne : c ≠ 0 := hc_pos.ne'
    dsimp only
    calc
      c * f x + ⟪ν, y - x⟫_ℝ + c * ρ * bregmanDivergence ψ y x
          = c * (f x + c⁻¹ * ⟪ν, y - x⟫_ℝ + ρ * bregmanDivergence ψ y x) := by field_simp
      _ ≤ c * f y := hmul

/-- If `f - ρ • ψ` is convex on a convex set `s` and `ψ` is Fréchet differentiable at every point
of `s`, then `f` is `ρ`-strongly convex relative to `ψ` on `s`. -/
theorem isRelativelyStronglyConvexOn_of_convexOn_sub {s : Set H} (hs : Convex ℝ s) {ρ : ℝ}
    {ψ f : H → ℝ} (hconv : ConvexOn ℝ s (fun x ↦ f x - ρ * ψ x))
    (hψ : ∀ x ∈ s, DifferentiableAt ℝ ψ x) :
    IsRelativelyStronglyConvexOn s ρ ψ f := by
  intro x hx y hy ν hν
  have hline : HasDerivAt (fun t : ℝ ↦ ψ (x + t • (y - x))) (fderiv ℝ ψ x (y - x)) 0 := by
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • (y - x)) := by
      simpa using (hψ x hx).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x) |>.const_add x
    exact h1.comp_hasDerivAt 0 h2
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (x + t • (y - x)) - ψ x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ ψ x (y - x))) := by
    simpa [sub_zero] using hline.tendsto_slope_zero_right
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f x + ⟪ν, y - x⟫_ℝ ≤
        f y - ρ * (ψ y - ψ x) + ρ * (t⁻¹ * (ψ (x + t • (y - x)) - ψ x)) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht1 ht0
    have ht_pos : 0 < t := ht0
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hut_eq : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hut_mem : x + t • (y - x) ∈ s := hut_eq ▸ hs hx hy h1t_nn ht_pos.le (sub_add_cancel 1 t)
    have hsub := hν (x + t • (y - x)) hut_mem
    have hdiff_ut : x + t • (y - x) - x = t • (y - x) := add_sub_cancel_left x _
    rw [hdiff_ut, inner_smul_left, RCLike.conj_to_real, real_inner_comm] at hsub
    have hcvx := hconv.2 hx hy h1t_nn ht_pos.le (sub_add_cancel 1 t)
    simp only [hut_eq, smul_eq_mul] at hcvx
    have hcomb : t * (f x + ⟪ν, y - x⟫_ℝ) ≤
        t * (f y - ρ * (ψ y - ψ x)) + ρ * (ψ (x + t • (y - x)) - ψ x) := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr ht_pos.le)
    have ht_ne : t ≠ 0 := ht_pos.ne'
    calc
      f x + ⟪ν, y - x⟫_ℝ = t⁻¹ * (t * (f x + ⟪ν, y - x⟫_ℝ)) := by field_simp
      _ ≤ t⁻¹ * (t * (f y - ρ * (ψ y - ψ x)) + ρ * (ψ (x + t • (y - x)) - ψ x)) := hdiv
      _ = f y - ρ * (ψ y - ψ x) + ρ * (t⁻¹ * (ψ (x + t • (y - x)) - ψ x)) := by
        field_simp
  have hlim_rhs : Tendsto
      (fun t : ℝ ↦ f y - ρ * (ψ y - ψ x) + ρ * (t⁻¹ * (ψ (x + t • (y - x)) - ψ x)))
      (𝓝[>] 0) (𝓝 (f y - ρ * (ψ y - ψ x) + ρ * fderiv ℝ ψ x (y - x))) :=
    tendsto_const_nhds.add (hlim.const_mul ρ)
  have hfinal := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hineq
  rw [bregmanDivergence_def]
  linarith

/-- Conversely, if `f` is `ρ`-strongly convex relative to `ψ` on a convex set `s` and admits a
constrained subgradient on `s` at every point of `s`, then `f - ρ • ψ` is convex on `s`. -/
theorem convexOn_sub_of_isRelativelyStronglyConvexOn {s : Set H} (hs : Convex ℝ s) {ρ : ℝ}
    {ψ f : H → ℝ} (hf : IsRelativelyStronglyConvexOn s ρ ψ f)
    (hsub : ∀ z ∈ s, ∃ ν : H, ∀ w ∈ s, f z + ⟪w - z, ν⟫_ℝ ≤ f w) :
    ConvexOn ℝ s (fun x ↦ f x - ρ * ψ x) := by
  refine ⟨hs, ?_⟩
  intro x₀ hx₀ x₁ hx₁ a b ha hb hab
  set z := a • x₀ + b • x₁
  have hz : z ∈ s := hs hx₀ hx₁ ha hb hab
  obtain ⟨ν, hν⟩ := hsub z hz
  have h0 := hf z hz x₀ hx₀ ν hν
  have h1 := hf z hz x₁ hx₁ ν hν
  simp only [bregmanDivergence_def] at h0 h1
  have hcomb : a • (x₀ - z) + b • (x₁ - z) = 0 := by
    calc
      a • (x₀ - z) + b • (x₁ - z) = (a • x₀ + b • x₁) - (a + b) • z := by
        rw [smul_sub, smul_sub, add_smul]
        abel
      _ = z - (1 : ℝ) • z := by rw [hab]
      _ = 0 := by rw [one_smul, sub_self]
  have hinner_zero : a * ⟪ν, x₀ - z⟫_ℝ + b * ⟪ν, x₁ - z⟫_ℝ = 0 := by
    calc
      a * ⟪ν, x₀ - z⟫_ℝ + b * ⟪ν, x₁ - z⟫_ℝ = ⟪ν, a • (x₀ - z) + b • (x₁ - z)⟫_ℝ := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = ⟪ν, (0 : H)⟫_ℝ := by rw [hcomb]
      _ = 0 := inner_zero_right ν
  have hfderiv_zero :
      a * fderiv ℝ ψ z (x₀ - z) + b * fderiv ℝ ψ z (x₁ - z) = 0 := by
    calc
      a * fderiv ℝ ψ z (x₀ - z) + b * fderiv ℝ ψ z (x₁ - z)
          = fderiv ℝ ψ z (a • (x₀ - z) + b • (x₁ - z)) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ = fderiv ℝ ψ z 0 := by rw [hcomb]
      _ = 0 := map_zero _
  have ha0 := mul_le_mul_of_nonneg_left h0 ha
  have hb1 := mul_le_mul_of_nonneg_left h1 hb
  have hfz : (a + b) * (f z - ρ * ψ z) = f z - ρ * ψ z := by rw [hab, one_mul]
  have hsum := add_le_add ha0 hb1
  have hlhs : a * (f z + ⟪ν, x₀ - z⟫_ℝ + ρ * (ψ x₀ - ψ z - fderiv ℝ ψ z (x₀ - z))) +
      b * (f z + ⟪ν, x₁ - z⟫_ℝ + ρ * (ψ x₁ - ψ z - fderiv ℝ ψ z (x₁ - z))) =
      (a + b) * (f z - ρ * ψ z) + (a * ⟪ν, x₀ - z⟫_ℝ + b * ⟪ν, x₁ - z⟫_ℝ) +
        a * ρ * ψ x₀ + b * ρ * ψ x₁ -
        ρ * (a * fderiv ℝ ψ z (x₀ - z) + b * fderiv ℝ ψ z (x₁ - z)) := by ring
  rw [hlhs, hfz, hinner_zero, hfderiv_zero] at hsum
  simp only [smul_eq_mul]
  have hrhs : a * (f x₀ - ρ * ψ x₀) + b * (f x₁ - ρ * ψ x₁) =
      a * f x₀ + b * f x₁ - a * ρ * ψ x₀ - b * ρ * ψ x₁ := by ring
  linarith

/-- Euclidean specialization: `f - ρ • (fun x ↦ (1 / 2) * ‖x‖ ^ 2)` is convex on `s` if and only
if `StrongConvexOn s ρ f`. -/
theorem strongConvexOn_iff_convexOn_sub_half_norm_sq {s : Set H} {ρ : ℝ} {f : H → ℝ} :
    StrongConvexOn s ρ f ↔ ConvexOn ℝ s (fun x ↦ f x - ρ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : H ↦ f x - ρ / 2 * ‖x‖ ^ 2) =
      (fun x : H ↦ f x - ρ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    ext x
    ring
  rw [hfun]

/-- On a convex set `s` where `ψ` and `f` are Fréchet differentiable, the first-order Bregman
lower bound `IsRelativelyWeaklyConvexOn s (-ρ) ψ f` implies `IsRelativelyStronglyConvexOn s ρ ψ f`.
-/
theorem isRelativelyStronglyConvexOn_of_isRelativelyWeaklyConvexOn_neg {s : Set H}
    (hs : Convex ℝ s) {ρ : ℝ} {ψ f : H → ℝ} (hψ : ∀ x ∈ s, DifferentiableAt ℝ ψ x)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (h : IsRelativelyWeaklyConvexOn s (-ρ) ψ f) :
    IsRelativelyStronglyConvexOn s ρ ψ f := by
  have hconv := (isRelativelyWeaklyConvexOn_iff_convexOn_add hs
    (fun x hx ↦ (hψ x hx).hasFDerivAt) (fun x hx ↦ (hf x hx).hasFDerivAt)).mp h
  have heq : (fun x ↦ -ρ * ψ x + f x) = fun x ↦ f x - ρ * ψ x := by ext x; ring
  rw [heq] at hconv
  exact isRelativelyStronglyConvexOn_of_convexOn_sub hs hconv hψ

end RelativeStrongConvexity

/-! ### Characterizations on real Hilbert spaces -/

section HilbertCharacterizations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a continuous convex function `f : H → ℝ` on a real Hilbert space `H` and a globally
differentiable potential `ψ : H → ℝ`, `f` is `ρ`-strongly convex relative to `ψ` on `Set.univ` if
and only if `f - ρ • ψ` is convex on `Set.univ`. -/
theorem isRelativelyStronglyConvexOn_univ_iff_convexOn_sub {ρ : ℝ} {ψ f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hψ : Differentiable ℝ ψ) :
    IsRelativelyStronglyConvexOn Set.univ ρ ψ f ↔
      ConvexOn ℝ Set.univ (fun x ↦ f x - ρ * ψ x) := by
  constructor
  · intro hrel
    refine convexOn_sub_of_isRelativelyStronglyConvexOn convex_univ hrel ?_
    intro z _
    obtain ⟨ℓ, hℓ⟩ :=
      hf_conv.exists_continuousLinearMap_add_le univ_mem (hf_cont.continuousAt (x := z))
    refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, fun w _ ↦ ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hℓ w trivial
  · intro hsub
    exact isRelativelyStronglyConvexOn_of_convexOn_sub convex_univ hsub fun x _ ↦ hψ x

/-- On a convex subset `s` of a real Hilbert space, for convex `f` with `ψ` and `f` Fréchet
differentiable on `s`, subgradient relative `ρ`-strong convexity `IsRelativelyStronglyConvexOn` is
equivalent to `IsRelativelyWeaklyConvexOn s (-ρ) ψ f`. -/
theorem isRelativelyStronglyConvexOn_iff_isRelativelyWeaklyConvexOn_neg {s : Set H}
    (hs : Convex ℝ s) {ρ : ℝ} {ψ f : H → ℝ} (hf_conv : ConvexOn ℝ s f)
    (hψ : ∀ x ∈ s, DifferentiableAt ℝ ψ x) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    IsRelativelyStronglyConvexOn s ρ ψ f ↔ IsRelativelyWeaklyConvexOn s (-ρ) ψ f := by
  refine ⟨fun hrel ↦ ?_, isRelativelyStronglyConvexOn_of_isRelativelyWeaklyConvexOn_neg hs hψ hf⟩
  have hsub : ∀ z ∈ s, ∃ ν : H, ∀ w ∈ s, f z + ⟪w - z, ν⟫_ℝ ≤ f w := by
    intro z hz
    refine ⟨∇ f z, fun w hw ↦ ?_⟩
    have hnn := bregmanDivergence_ge_half_mul_norm_sq (strongConvexOn_zero.mpr hf_conv) hw hz
      (hf z hz)
    simp only [zero_div, zero_mul, bregmanDivergence_def, ← inner_gradient_left] at hnn
    rw [real_inner_comm]
    linarith
  have hconv := convexOn_sub_of_isRelativelyStronglyConvexOn hs hrel hsub
  rw [isRelativelyWeaklyConvexOn_iff_convexOn_add hs (fun x hx ↦ (hψ x hx).hasFDerivAt)
    (fun x hx ↦ (hf x hx).hasFDerivAt)]
  have heq : (fun x ↦ -ρ * ψ x + f x) = fun x ↦ f x - ρ * ψ x := by ext x; ring
  rwa [heq]

/-- Bregman divergence lower-bound characterization of `IsRelativelyStronglyConvexOn` on a real
Hilbert space for convex differentiable `f` and differentiable `ψ` on a convex set `s`. -/
theorem isRelativelyStronglyConvexOn_iff_bregmanDivergence_ge {s : Set H} (hs : Convex ℝ s)
    {ρ : ℝ} {ψ f : H → ℝ} (hf_conv : ConvexOn ℝ s f)
    (hψ : ∀ x ∈ s, DifferentiableAt ℝ ψ x) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    IsRelativelyStronglyConvexOn s ρ ψ f ↔
      ∀ x ∈ s, ∀ y ∈ s, ρ * bregmanDivergence ψ x y ≤ bregmanDivergence f x y := by
  rw [isRelativelyStronglyConvexOn_iff_isRelativelyWeaklyConvexOn_neg hs hf_conv hψ hf,
    isRelativelyWeaklyConvexOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [bregmanDivergence_def f, neg_mul, neg_neg]

end HilbertCharacterizations

/-! ### Nonsmooth Bregman proximity objective and three-point inequality -/

section NonsmoothBregmanProx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonsmooth Bregman proximity objective `x ↦ f x + α * bregmanDivergence φ x a`. -/
noncomputable def nonsmoothBregmanProxObj (f φ : E → ℝ) (α : ℝ) (a x : E) : ℝ :=
  f x + α * bregmanDivergence φ x a

/-- Unapplied definitional equality for `nonsmoothBregmanProxObj`. -/
theorem nonsmoothBregmanProxObj_def (f φ : E → ℝ) (α : ℝ) (a : E) :
    nonsmoothBregmanProxObj f φ α a = fun x ↦ f x + α * bregmanDivergence φ x a := by
  rfl

/-- Pointwise evaluation of `nonsmoothBregmanProxObj`. -/
@[simp, grind =]
theorem nonsmoothBregmanProxObj_apply (f φ : E → ℝ) (α : ℝ) (a x : E) :
    nonsmoothBregmanProxObj f φ α a x = f x + α * bregmanDivergence φ x a := by
  rfl

/-- Evaluating `nonsmoothBregmanProxObj` at the anchor `a` yields `f a`. -/
@[grind =]
theorem nonsmoothBregmanProxObj_self (f φ : E → ℝ) (α : ℝ) (a : E) :
    nonsmoothBregmanProxObj f φ α a a = f a := by
  simp [nonsmoothBregmanProxObj]

/-- Constrained variational inequality for a minimizer `xStar ∈ X` of `nonsmoothBregmanProxObj`
when `f - ρ • ψ` is convex on `X` (allowing `ψ ≠ φ` and `ρ = 0` for ordinary convex `f`). -/
theorem nonsmoothBregmanProxObj_variational_le {X : Set E} (hX : Convex ℝ X) {f ψ φ : E → ℝ}
    {ρ α : ℝ} {a xStar x : E} (hxStar : xStar ∈ X) (hx : x ∈ X)
    (hmin : IsMinOn (nonsmoothBregmanProxObj f φ α a) X xStar)
    (hconv : ConvexOn ℝ X (fun z ↦ f z - ρ * ψ z))
    (hψ_diff : DifferentiableAt ℝ ψ xStar) (hφ_diff : DifferentiableAt ℝ φ xStar) :
    f xStar - f x + ρ * bregmanDivergence ψ x xStar ≤
      α * (fderiv ℝ φ xStar - fderiv ℝ φ a) (x - xStar) := by
  have hψ_line : HasDerivAt (fun t : ℝ ↦ ψ (xStar + t • (x - xStar)))
      (fderiv ℝ ψ xStar (x - xStar)) 0 := by
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ xStar) (xStar + (0 : ℝ) • (x - xStar)) := by
      simpa using hψ_diff.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x - xStar) |>.const_add xStar
    exact h1.comp_hasDerivAt 0 h2
  have hφ_line : HasDerivAt (fun t : ℝ ↦ φ (xStar + t • (x - xStar)))
      (fderiv ℝ φ xStar (x - xStar)) 0 := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ xStar) (xStar + (0 : ℝ) • (x - xStar)) := by
      simpa using hφ_diff.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x - xStar) |>.const_add xStar
    exact h1.comp_hasDerivAt 0 h2
  have hψ_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (xStar + t • (x - xStar)) - ψ xStar)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ ψ xStar (x - xStar))) := by
    simpa [sub_zero] using hψ_line.tendsto_slope_zero_right
  have hφ_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (xStar + t • (x - xStar)) - φ xStar)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ φ xStar (x - xStar))) := by
    simpa [sub_zero] using hφ_line.tendsto_slope_zero_right
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f xStar - f x + ρ * (ψ x - ψ xStar) -
          ρ * (t⁻¹ * (ψ (xStar + t • (x - xStar)) - ψ xStar)) ≤
        α * (t⁻¹ * (φ (xStar + t • (x - xStar)) - φ xStar) - fderiv ℝ φ a (x - xStar)) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht1 ht0
    have ht_pos : 0 < t := ht0
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hut_eq : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hut_mem : xStar + t • (x - xStar) ∈ X :=
      hut_eq ▸ hX hxStar hx h1t_nn ht_pos.le (sub_add_cancel 1 t)
    have hopt : nonsmoothBregmanProxObj f φ α a xStar ≤
        nonsmoothBregmanProxObj f φ α a (xStar + t • (x - xStar)) := hmin hut_mem
    simp only [nonsmoothBregmanProxObj_apply, bregmanDivergence_def] at hopt
    have hfderiv_lin : fderiv ℝ φ a (xStar + t • (x - xStar) - a) - fderiv ℝ φ a (xStar - a) =
        t * fderiv ℝ φ a (x - xStar) := by
      have hsub_eq : (xStar + t • (x - xStar) - a) - (xStar - a) = t • (x - xStar) := by abel
      rw [← map_sub, hsub_eq, map_smul, smul_eq_mul]
    have hcvx := hconv.2 hxStar hx h1t_nn ht_pos.le (sub_add_cancel 1 t)
    simp only [hut_eq, smul_eq_mul] at hcvx
    have hα_diff :
        α * (φ (xStar + t • (x - xStar)) - φ a -
            fderiv ℝ φ a (xStar + t • (x - xStar) - a)) -
          α * (φ xStar - φ a - fderiv ℝ φ a (xStar - a)) =
        α * (φ (xStar + t • (x - xStar)) - φ xStar - t * fderiv ℝ φ a (x - xStar)) := by
      have hinner_eq :
          φ (xStar + t • (x - xStar)) - φ a - fderiv ℝ φ a (xStar + t • (x - xStar) - a) -
            (φ xStar - φ a - fderiv ℝ φ a (xStar - a)) =
          φ (xStar + t • (x - xStar)) - φ xStar -
            (fderiv ℝ φ a (xStar + t • (x - xStar) - a) - fderiv ℝ φ a (xStar - a)) := by ring
      rw [← mul_sub, hinner_eq, hfderiv_lin]
    have hcvx_ring :
        (1 - t) * (f xStar - ρ * ψ xStar) + t * (f x - ρ * ψ x) =
          f xStar - ρ * ψ xStar - t * (f xStar - f x + ρ * (ψ x - ψ xStar)) := by ring
    have hmul_ineq :
        t * (f xStar - f x + ρ * (ψ x - ψ xStar)) -
            ρ * (ψ (xStar + t • (x - xStar)) - ψ xStar) ≤
          α * (φ (xStar + t • (x - xStar)) - φ xStar - t * fderiv ℝ φ a (x - xStar)) := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul_ineq (inv_nonneg.mpr ht_pos.le)
    have ht_ne : t ≠ 0 := ht_pos.ne'
    calc
      f xStar - f x + ρ * (ψ x - ψ xStar) -
            ρ * (t⁻¹ * (ψ (xStar + t • (x - xStar)) - ψ xStar))
          = t⁻¹ * (t * (f xStar - f x + ρ * (ψ x - ψ xStar)) -
              ρ * (ψ (xStar + t • (x - xStar)) - ψ xStar)) := by
        field_simp
      _ ≤ t⁻¹ * (α * (φ (xStar + t • (x - xStar)) - φ xStar -
            t * fderiv ℝ φ a (x - xStar))) := hdiv
      _ = α * (t⁻¹ * (φ (xStar + t • (x - xStar)) - φ xStar) -
            fderiv ℝ φ a (x - xStar)) := by
        field_simp
  have hlim_lhs : Tendsto
      (fun t : ℝ ↦ f xStar - f x + ρ * (ψ x - ψ xStar) -
        ρ * (t⁻¹ * (ψ (xStar + t • (x - xStar)) - ψ xStar)))
      (𝓝[>] 0) (𝓝 (f xStar - f x + ρ * (ψ x - ψ xStar) - ρ * fderiv ℝ ψ xStar (x - xStar))) :=
    tendsto_const_nhds.sub (hψ_lim.const_mul ρ)
  have hlim_rhs : Tendsto
      (fun t : ℝ ↦ α * (t⁻¹ * (φ (xStar + t • (x - xStar)) - φ xStar) -
        fderiv ℝ φ a (x - xStar)))
      (𝓝[>] 0) (𝓝 (α * (fderiv ℝ φ xStar (x - xStar) - fderiv ℝ φ a (x - xStar)))) :=
    (hφ_lim.sub tendsto_const_nhds).const_mul α
  have hfinal := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hineq
  rw [bregmanDivergence_def, sub_apply]
  linarith

/-- Constrained three-point Bregman inequality for a minimizer `xStar ∈ X` of
`nonsmoothBregmanProxObj` when `f - ρ • ψ` is convex on `X`. -/
theorem nonsmoothBregmanProxObj_three_point_le {X : Set E} (hX : Convex ℝ X) {f ψ φ : E → ℝ}
    {ρ α : ℝ} {a xStar x : E} (hxStar : xStar ∈ X) (hx : x ∈ X)
    (hmin : IsMinOn (nonsmoothBregmanProxObj f φ α a) X xStar)
    (hconv : ConvexOn ℝ X (fun z ↦ f z - ρ * ψ z))
    (hψ_diff : DifferentiableAt ℝ ψ xStar) (hφ_diff : DifferentiableAt ℝ φ xStar) :
    f xStar - f x + ρ * bregmanDivergence ψ x xStar ≤
      α * (bregmanDivergence φ x a - bregmanDivergence φ x xStar -
        bregmanDivergence φ xStar a) := by
  have hvar := nonsmoothBregmanProxObj_variational_le hX hxStar hx hmin hconv hψ_diff hφ_diff
  have h3 := bregmanDivergence_three_point φ x xStar a
  have h3' : (fderiv ℝ φ xStar - fderiv ℝ φ a) (x - xStar) =
      bregmanDivergence φ x a - bregmanDivergence φ x xStar - bregmanDivergence φ xStar a := by
    linarith
  rw [h3'] at hvar
  exact hvar

end NonsmoothBregmanProx

section HilbertProxGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz-gradient variational inequality for a constrained minimizer `xStar ∈ X` of
`nonsmoothBregmanProxObj` on a real Hilbert space `H`. -/
theorem nonsmoothBregmanProxObj_gradient_variational_le {X : Set H} (hX : Convex ℝ X)
    {f ψ φ : H → ℝ} {ρ α : ℝ} {a xStar x : H} (hxStar : xStar ∈ X) (hx : x ∈ X)
    (hmin : IsMinOn (nonsmoothBregmanProxObj f φ α a) X xStar)
    (hconv : ConvexOn ℝ X (fun z ↦ f z - ρ * ψ z))
    (hψ_diff : DifferentiableAt ℝ ψ xStar) (hφ_diff : DifferentiableAt ℝ φ xStar) :
    f xStar - f x + ρ * bregmanDivergence ψ x xStar ≤
      ⟪α • (∇ φ xStar - ∇ φ a), x - xStar⟫_ℝ := by
  have hvar := nonsmoothBregmanProxObj_variational_le hX hxStar hx hmin hconv hψ_diff hφ_diff
  rw [sub_apply, ← inner_gradient_left, ← inner_gradient_left, ← inner_sub_left] at hvar
  rw [inner_smul_left, RCLike.conj_to_real]
  exact hvar

end HilbertProxGradient

section HilbertProxExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_affine_minorant_on_closed_convex {X : Set H} (hX_ne : X.Nonempty)
    (hX_cl : IsClosed X) {f : H → ℝ} (hf_cvx : ConvexOn ℝ X f)
    (hf_lsc : LowerSemicontinuousOn f X) :
    ∃ (ℓ : H →L[ℝ] ℝ) (c : ℝ), ∀ x ∈ X, ℓ x + c ≤ f x := by
  classical
  let fExt : H → EReal := fun x ↦ if x ∈ X then (f x : EReal) else ⊤
  have hfExt_cvx : Convex ℝ {p : H × ℝ | fExt p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hf_cvx
  have hfExt_bot : ∀ x, fExt x ≠ ⊥ := TauCeti.ite_ne_bot
  have hfExt_lsc : LowerSemicontinuous fExt := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y using EReal.rec with
    | bot =>
      convert isClosed_empty
      ext x
      simp [fExt, hfExt_bot x]
    | coe r =>
      have hset : fExt ⁻¹' Set.Iic (r : EReal) = X ∩ f ⁻¹' Set.Iic r := by
        ext x
        by_cases hx : x ∈ X <;> simp [fExt, hx]
      obtain ⟨v, hv_cl, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf_lsc r
      rw [hset, hv_eq]
      exact hX_cl.inter hv_cl
    | top =>
      convert isClosed_univ
      ext x
      simp
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hlt : ((f x₀ - 1 : ℝ) : EReal) < fExt x₀ := by
    simp only [fExt, hx₀, ↓reduceIte, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨ℓ, c, hle, _⟩ := TauCeti.exists_affine_le_of_lt hfExt_cvx hfExt_lsc hfExt_bot hlt
  refine ⟨ℓ, c, ?_⟩
  intro x hx
  have hx0 := hle x
  simp only [fExt, hx, ↓reduceIte] at hx0
  exact EReal.coe_le_coe_iff.mp hx0

/-- Existence and uniqueness of the constrained minimizer of `nonsmoothBregmanProxObj f φ α a`
over a nonempty closed convex set `X` in a proper real Hilbert space `H` for convex lower
semicontinuous `f` and `m`-strongly convex continuous `φ` (`m > 0`, `α > 0`). -/
theorem existsUnique_isMinOn_nonsmoothBregmanProxObj [ProperSpace H] {X : Set H}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) {f φ : H → ℝ} {m α : ℝ}
    (a : H) (hf_cvx : ConvexOn ℝ X f) (hf_lsc : LowerSemicontinuousOn f X)
    (hφ_sc : StrongConvexOn X m φ) (hφ_cont : ContinuousOn φ X) (hm : 0 < m) (hα : 0 < α) :
    ∃! xStar : H, xStar ∈ X ∧ IsMinOn (nonsmoothBregmanProxObj f φ α a) X xStar := by
  let F : H → ℝ := nonsmoothBregmanProxObj f φ α a
  have hprox_sc0 := strongConvexOn_bregmanProxObj (0 : StrongDual ℝ H) a hφ_sc hα.le
  have hF_sc : StrongConvexOn X (α * m) F := by
    rw [strongConvexOn_iff_convex] at hprox_sc0 ⊢
    refine (hf_cvx.add hprox_sc0).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, bregmanProxObj_zero_left, F, nonsmoothBregmanProxObj_apply]
    ring
  have hF_strict : StrictConvexOn ℝ X F :=
    hF_sc.strictConvexOn (mul_pos hα hm)
  obtain ⟨ℓ₁, c₁, hmin_f⟩ := exists_affine_minorant_on_closed_convex hX_ne hX_cl hf_cvx hf_lsc
  have hφ_sub_cvx : ConvexOn ℝ X (fun x ↦ φ x - m / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hφ_sc
  have hφ_sub_lsc : LowerSemicontinuousOn (fun x ↦ φ x - m / 2 * ‖x‖ ^ 2) X :=
    (hφ_cont.sub (by fun_prop : Continuous (fun x : H ↦ m / 2 * ‖x‖ ^ 2)).continuousOn)
      |>.lowerSemicontinuousOn
  obtain ⟨ℓ₂, c₂, hmin_φ⟩ := exists_affine_minorant_on_closed_convex hX_ne hX_cl
    hφ_sub_cvx hφ_sub_lsc
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let S : Set H := {x ∈ X | F x ≤ F x₀}
  have hx₀_S : x₀ ∈ S := ⟨hx₀, le_rfl⟩
  have hF_lsc : LowerSemicontinuousOn F X := by
    have hbd_cont : ContinuousOn (fun x ↦ α * bregmanDivergence φ x a) X := by
      have hlin : Continuous (fun x : H ↦ φ a + fderiv ℝ φ a (x - a)) := by fun_prop
      have hdiff_cont : ContinuousOn (fun x ↦ φ x - (φ a + fderiv ℝ φ a (x - a))) X :=
        hφ_cont.sub hlin.continuousOn
      refine ((continuousOn_const (c := α)).mul hdiff_cont).congr fun x _ ↦ ?_
      simp only [Pi.mul_apply, bregmanDivergence_def]
      ring
    exact hf_lsc.add hbd_cont.lowerSemicontinuousOn
  have hS_cl : IsClosed S := by
    obtain ⟨v, hv_cl, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hF_lsc (F x₀)
    have hS_eq : S = X ∩ F ⁻¹' Set.Iic (F x₀) := rfl
    rw [hS_eq, hv_eq]
    exact hX_cl.inter hv_cl
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let K₁ : ℝ := ‖ℓ₁‖ + α * ‖ℓ₂‖ + α * ‖fderiv ℝ φ a‖
    let K₀ : ℝ := c₁ + α * c₂ - α * φ a + α * fderiv ℝ φ a a
    let R : ℝ := max 1 ((2 / (α * m)) * (K₁ + max 0 (F x₀ - K₀)))
    refine ⟨R, ?_⟩
    rintro x ⟨hxX, hxF⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hnorm1 : ‖x‖ ≤ 1
    · exact hnorm1.trans (le_max_left _ _)
    · push Not at hnorm1
      have hf_lb := hmin_f x hxX
      have hφ_lb := hmin_φ x hxX
      have hℓ₁ : -‖ℓ₁‖ * ‖x‖ ≤ ℓ₁ x := by
        have := abs_le.mp (ℓ₁.le_opNorm x)
        linarith
      have hℓ₂ : -‖ℓ₂‖ * ‖x‖ ≤ ℓ₂ x := by
        have := abs_le.mp (ℓ₂.le_opNorm x)
        linarith
      have hfda : -‖fderiv ℝ φ a‖ * ‖x‖ ≤ -(fderiv ℝ φ a x) := by
        have := abs_le.mp ((fderiv ℝ φ a).le_opNorm x)
        linarith
      have hφ_bd : α * (ℓ₂ x + c₂ + m / 2 * ‖x‖ ^ 2 - φ a - fderiv ℝ φ a (x - a)) ≤
          α * bregmanDivergence φ x a := by
        rw [bregmanDivergence_def]
        have : ℓ₂ x + c₂ + m / 2 * ‖x‖ ^ 2 ≤ φ x := by linarith
        exact mul_le_mul_of_nonneg_left (by linarith) hα.le
      have hquad : α * m / 2 * ‖x‖ ^ 2 - K₁ * ‖x‖ + K₀ ≤ F x := by
        have hlin_comb : -K₁ * ‖x‖ ≤ ℓ₁ x + α * ℓ₂ x - α * fderiv ℝ φ a x := by
          have h2 := mul_le_mul_of_nonneg_left hℓ₂ hα.le
          have h3 := mul_le_mul_of_nonneg_left hfda hα.le
          change -(‖ℓ₁‖ + α * ‖ℓ₂‖ + α * ‖fderiv ℝ φ a‖) * ‖x‖ ≤ _
          linarith
        have hsub_map : fderiv ℝ φ a (x - a) = fderiv ℝ φ a x - fderiv ℝ φ a a := map_sub _ _ _
        rw [hsub_map] at hφ_bd
        have hα_exp :
            α * (ℓ₂ x + c₂ + m / 2 * ‖x‖ ^ 2 - φ a - (fderiv ℝ φ a x - fderiv ℝ φ a a)) =
              α * m / 2 * ‖x‖ ^ 2 + α * ℓ₂ x - α * fderiv ℝ φ a x +
                (α * c₂ - α * φ a + α * fderiv ℝ φ a a) := by ring
        rw [hα_exp] at hφ_bd
        change α * m / 2 * ‖x‖ ^ 2 - K₁ * ‖x‖ +
            (c₁ + α * c₂ - α * φ a + α * fderiv ℝ φ a a) ≤
          f x + α * bregmanDivergence φ x a
        linarith
      have hpos_am : 0 < α * m := mul_pos hα hm
      have hnorm_pos : 0 < ‖x‖ := lt_trans zero_lt_one hnorm1
      have hsq : α * m / 2 * ‖x‖ ^ 2 ≤ K₁ * ‖x‖ + max 0 (F x₀ - K₀) := by
        have : F x₀ - K₀ ≤ max 0 (F x₀ - K₀) := le_max_right _ _
        linarith
      have hlin_x : α * m / 2 * ‖x‖ ^ 2 ≤ (K₁ + max 0 (F x₀ - K₀)) * ‖x‖ := by
        have h1 : max 0 (F x₀ - K₀) ≤ max 0 (F x₀ - K₀) * ‖x‖ :=
          le_mul_of_one_le_right (le_max_left 0 _) hnorm1.le
        linarith
      have hx_le : ‖x‖ ≤ (2 / (α * m)) * (K₁ + max 0 (F x₀ - K₀)) := by
        have hdiv := mul_le_mul_of_nonneg_right hlin_x (inv_nonneg.mpr hnorm_pos.le)
        have hx_ne : ‖x‖ ≠ 0 := hnorm_pos.ne'
        have hstep : α * m / 2 * ‖x‖ ≤ K₁ + max 0 (F x₀ - K₀) := by
          calc
            α * m / 2 * ‖x‖ = (α * m / 2 * ‖x‖ ^ 2) * ‖x‖⁻¹ := by field_simp
            _ ≤ ((K₁ + max 0 (F x₀ - K₀)) * ‖x‖) * ‖x‖⁻¹ := hdiv
            _ = K₁ + max 0 (F x₀ - K₀) := by field_simp
        have ham_ne : α * m ≠ 0 := hpos_am.ne'
        have hmul2 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 / (α * m))
        calc
          ‖x‖ = (2 / (α * m)) * (α * m / 2 * ‖x‖) := by field_simp
          _ ≤ (2 / (α * m)) * (K₁ + max 0 (F x₀ - K₀)) := hmul2
      exact hx_le.trans (le_max_right _ _)
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_cl hS_bdd
  have hF_lsc_S : LowerSemicontinuousOn F S := hF_lsc.mono fun x hx ↦ hx.1
  obtain ⟨xStar, hxStar_S, hmin_S⟩ := hF_lsc_S.exists_isMinOn ⟨x₀, hx₀_S⟩ hS_comp
  have hmin_X : IsMinOn F X xStar := by
    intro x hxX
    by_cases hxle : F x ≤ F x₀
    · exact hmin_S ⟨hxX, hxle⟩
    · push Not at hxle
      exact (hmin_S hx₀_S).trans hxle.le
  refine ⟨xStar, ⟨hxStar_S.1, hmin_X⟩, ?_⟩
  rintro y ⟨hyX, hmin_y⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ X :=
    hX_cvx hxStar_S.1 hyX (by norm_num) (by norm_num) (by norm_num)
  have hstrict := hF_strict.2 hxStar_S.1 hyX (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hle1 : F xStar ≤ F ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) := hmin_X hmid_mem
  have hle2 : F y ≤ F xStar := hmin_y hxStar_S.1
  have hle3 : F xStar ≤ F y := hmin_X hyX
  linarith

end HilbertProxExistence

section NonsmoothBregmanProxSelector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Constrained nonsmooth Bregman proximity selector returning a minimizer of
`nonsmoothBregmanProxObj f φ α a` on `X` when one exists, and `a` otherwise. -/
noncomputable def nonsmoothBregmanProx (X : Set H) (f φ : H → ℝ) (α : ℝ) (a : H) : H :=
  @dite H (∃ x ∈ X, IsMinOn (nonsmoothBregmanProxObj f φ α a) X x)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ a)

/-- Definitional unfolding of `nonsmoothBregmanProx`. -/
theorem nonsmoothBregmanProx_def (X : Set H) (f φ : H → ℝ) (α : ℝ) (a : H) :
    nonsmoothBregmanProx X f φ α a =
      @dite H (∃ x ∈ X, IsMinOn (nonsmoothBregmanProxObj f φ α a) X x)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ a) := by
  rfl

/-- `nonsmoothBregmanProx` lies in `X` whenever a constrained minimizer exists. -/
theorem nonsmoothBregmanProx_mem_of_exists {X : Set H} {f φ : H → ℝ} {α : ℝ} {a : H}
    (h : ∃ x ∈ X, IsMinOn (nonsmoothBregmanProxObj f φ α a) X x) :
    nonsmoothBregmanProx X f φ α a ∈ X := by
  rw [nonsmoothBregmanProx_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec h).1

/-- `nonsmoothBregmanProx` minimizes `nonsmoothBregmanProxObj` over `X` whenever a constrained
minimizer exists. -/
theorem isMinOn_nonsmoothBregmanProx_of_exists {X : Set H} {f φ : H → ℝ} {α : ℝ} {a : H}
    (h : ∃ x ∈ X, IsMinOn (nonsmoothBregmanProxObj f φ α a) X x) :
    IsMinOn (nonsmoothBregmanProxObj f φ α a) X (nonsmoothBregmanProx X f φ α a) := by
  rw [nonsmoothBregmanProx_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec h).2

end NonsmoothBregmanProxSelector

/-! ### Non-vacuity and modulus sharpness -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every differentiable potential `ψ` scaled by `ρ` is `ρ`-strongly convex relative to `ψ` on any
convex subset `s ⊆ H`. -/
theorem isRelativelyStronglyConvexOn_mul_self {s : Set H} (hs : Convex ℝ s) (ρ : ℝ)
    {ψ : H → ℝ} (hψ : ∀ x ∈ s, DifferentiableAt ℝ ψ x) :
    IsRelativelyStronglyConvexOn s ρ ψ (fun x ↦ ρ * ψ x) := by
  apply isRelativelyStronglyConvexOn_of_convexOn_sub hs _ hψ
  simpa [sub_self] using convexOn_const (0 : ℝ) hs

/-- Sharpness of the relative strong convexity modulus: on a nontrivial real Hilbert space `H`, for
any strictly convex globally differentiable potential `ψ : H → ℝ` and any `0 ≤ ρ < ρ'`, `ρ • ψ` is
not `ρ'`-strongly convex relative to `ψ` on `Set.univ`. -/
theorem not_isRelativelyStronglyConvexOn_mul_self_of_lt [CompleteSpace H] [Nontrivial H]
    {ψ : H → ℝ} (hψ_strict : StrictConvexOn ℝ Set.univ ψ) (hψ_diff : Differentiable ℝ ψ)
    {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < ρ') :
    ¬ IsRelativelyStronglyConvexOn Set.univ ρ' ψ (fun x ↦ ρ * ψ x) := by
  intro hrel
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have hpos : 0 < bregmanDivergence ψ y 0 :=
    (strictConvexOn_univ_iff_bregmanDivergence_pos hψ_diff).mp hψ_strict y 0 hy
  have hnonneg : ∀ z : H, 0 ≤ bregmanDivergence ψ z 0 :=
    fun z ↦ (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).mp hψ_strict.convexOn z 0
  have hsub : ∀ z ∈ (Set.univ : Set H),
      ρ * ψ 0 + ⟪z - 0, ρ • ∇ ψ 0⟫_ℝ ≤ ρ * ψ z := by
    rintro z -
    have hz := mul_le_mul_of_nonneg_left (hnonneg z) hρ
    rw [bregmanDivergence_def, sub_zero, ← inner_gradient_left] at hz
    rw [sub_zero, inner_smul_right, real_inner_comm]
    linarith
  have h1 := hrel 0 trivial y trivial (ρ • ∇ ψ 0) hsub
  rw [bregmanDivergence_def, sub_zero, ← inner_gradient_left, inner_smul_left,
    RCLike.conj_to_real] at h1
  have h2 : (ρ' - ρ) * bregmanDivergence ψ y 0 ≤ 0 := by
    rw [bregmanDivergence_def, sub_zero, ← inner_gradient_left]
    linarith
  have h3 : 0 < (ρ' - ρ) * bregmanDivergence ψ y 0 := mul_pos (sub_pos.mpr hlt) hpos
  linarith

end Witnesses

end Optimization
