/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Wave1D.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Causal Traveling Waves and Method-of-Images Reflection Operators in 1D

This module constructs causal $C^2$ cubic ramp profiles `Wave1D.posCube`, general $C^2$ d'Alembert
traveling waves `Wave1D.travelingWave`, one-sided causal characteristic waves
`Wave1D.rightCausalWave` and `Wave1D.leftCausalWave`, and method-of-images Neumann and Dirichlet
reflection operators `Wave1D.neumannReflect` and `Wave1D.dirichletReflect` on space-time
rectangles.

## Main declarations

* `Wave1D.posCube`, `Wave1D.hasDerivAt_posCube`, `Wave1D.deriv_posCube`, `Wave1D.contDiff_posCube`:
  the causal $C^2$ cubic ramp $s \mapsto (\max(s, 0))^3$ and its first and second derivatives.
* `Wave1D.travelingWave`, `Wave1D.contDiff_travelingWave`, `Wave1D.timeDerivWithin_travelingWave`,
  `Wave1D.spaceDerivWithin_travelingWave`, `Wave1D.isWave1DSolOn_travelingWave`: d'Alembert
  traveling wave decompositions $F(at - x) + G(at + x)$ and their intrinsic partial derivatives.
* `Wave1D.rightCausalWave`, `Wave1D.leftCausalWave`, `Wave1D.isWave1DSolOn_rightCausalWave`,
  `Wave1D.isWave1DSolOn_leftCausalWave`: characteristic waves emitted from a point $x_0$, with
  zero initial Cauchy data at $t = 0$ for causal profiles supported in $[0, \infty)$.
* `Wave1D.neumannReflect`, `Wave1D.dirichletReflect`, `Wave1D.isWave1DSolOn_neumannReflect`,
  `Wave1D.isWave1DSolOn_dirichletReflect`, `Wave1D.spaceDerivWithin_neumannReflect_self`,
  `Wave1D.dirichletReflect_self`: even and odd method-of-images reflection operators across $x_0$
  satisfying homogeneous Neumann ($\partial_x u(t, x_0) = 0$) and Dirichlet ($u(t, x_0) = 0$)
  conditions, together with finite-interval causal reflection builders on $[X_A, X_B]$.

## References

* Fei Wei, Anna Zhao, *A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for
  Wave Equation*, arXiv:2203.10477 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Wave1D

open Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Causal $C^2$ Cubic Ramp Profile -/

section PosCube

/-- Causal $C^2$ cubic ramp $s \mapsto (\max(s, 0))^3$. -/
@[expose] def posCube (s : ℝ) : ℝ :=
  (max s 0) ^ 3

/-- Definitional unfolding of `posCube`. -/
theorem posCube_def (s : ℝ) : posCube s = (max s 0) ^ 3 :=
  rfl

/-- `posCube` vanishes on $(-\infty, 0]$. -/
@[simp, grind =]
theorem posCube_of_nonpos {s : ℝ} (hs : s ≤ 0) : posCube s = 0 := by
  simp [posCube, max_eq_right hs]

/-- On $[0, \infty)$, `posCube s` equals $s^3$. -/
theorem posCube_of_nonneg {s : ℝ} (hs : 0 ≤ s) : posCube s = s ^ 3 := by
  simp [posCube, max_eq_left hs]

/-- `posCube` vanishes at $0$. -/
theorem posCube_zero : posCube 0 = 0 :=
  posCube_of_nonpos le_rfl

/-- `posCube` takes nonnegative values everywhere. -/
theorem posCube_nonneg (s : ℝ) : 0 ≤ posCube s := by
  rw [posCube_def]
  positivity

/-- `posCube s` is strictly positive whenever $0 < s$. -/
theorem posCube_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < posCube s := by
  rw [posCube_of_nonneg hs.le]
  exact pow_pos hs 3

/-- `posCube` is monotone increasing on $\mathbb{R}$. -/
theorem monotone_posCube : Monotone posCube := by
  intro s t hst
  rw [posCube_def, posCube_def]
  gcongr

private lemma hasDerivAt_posCube_zero : HasDerivAt posCube 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hnorm : Tendsto (fun t : ℝ ↦ ‖t‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ ‖t‖ ^ 2) := continuous_norm.pow 2
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm (fun t ↦ ?_) hnorm
  simp only [zero_add, posCube_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  have hm_nonneg : 0 ≤ max t 0 := le_max_right t 0
  have hm_le : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
  rw [posCube_def, abs_of_nonneg (pow_nonneg hm_nonneg 3)]
  have hpow : (max t 0) ^ 3 ≤ |t| ^ 3 := by gcongr
  by_cases ht : t = 0
  · subst ht
    simp
  · have hpos : 0 < |t| := abs_pos.mpr ht
    calc |t|⁻¹ * (max t 0) ^ 3 ≤ |t|⁻¹ * |t| ^ 3 := by gcongr
      _ = |t| ^ 2 := by field_simp [hpos.ne']

/-- Everywhere differentiability of `posCube` with derivative $3 (\max(s, 0))^2$. -/
theorem hasDerivAt_posCube (s : ℝ) : HasDerivAt posCube (3 * (max s 0) ^ 2) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have heq : posCube =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact posCube_of_nonpos hy.le
    rw [max_eq_right hlt.le]
    simpa using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
  · simpa using hasDerivAt_posCube_zero
  · have heq : posCube =ᶠ[𝓝 s] fun y ↦ y ^ 3 := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact posCube_of_nonneg hy.le
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    rw [max_eq_left hgt.le]
    exact hpow.congr_of_eventuallyEq heq

/-- Explicit first derivative of `posCube`. -/
@[simp, grind =]
theorem deriv_posCube (s : ℝ) : deriv posCube s = 3 * (max s 0) ^ 2 :=
  (hasDerivAt_posCube s).deriv

private lemma hasDerivAt_deriv_posCube_zero :
    HasDerivAt (fun y : ℝ ↦ 3 * (max y 0) ^ 2) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hnorm : Tendsto (fun t : ℝ ↦ 3 * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ 3 * ‖t‖) := continuous_const.mul continuous_norm
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm (fun t ↦ ?_) hnorm
  simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  have hm_nonneg : 0 ≤ max t 0 := le_max_right t 0
  have hm_le : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num), abs_of_nonneg (sq_nonneg (max t 0))]
  have hpow : (max t 0) ^ 2 ≤ |t| ^ 2 := by gcongr
  by_cases ht : t = 0
  · subst ht
    simp
  · have hpos : 0 < |t| := abs_pos.mpr ht
    calc |t|⁻¹ * (3 * (max t 0) ^ 2) ≤ |t|⁻¹ * (3 * |t| ^ 2) := by gcongr
      _ = 3 * |t| := by field_simp [hpos.ne']

private lemma hasDerivAt_three_mul_max_sq (s : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 3 * (max y 0) ^ 2) (6 * max s 0) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have heq : (fun y : ℝ ↦ 3 * (max y 0) ^ 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      simp [max_eq_right hy.le]
    rw [max_eq_right hlt.le]
    simpa using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
  · simpa using hasDerivAt_deriv_posCube_zero
  · have heq : (fun y : ℝ ↦ 3 * (max y 0) ^ 2) =ᶠ[𝓝 s] fun y ↦ 3 * y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      simp [max_eq_left hy.le]
    have hpow : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (6 * s) s := by
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      convert h2.const_mul 3 using 1
      ring
    rw [max_eq_left hgt.le]
    exact hpow.congr_of_eventuallyEq heq

/-- Everywhere differentiability of `deriv posCube` with derivative $6 \max(s, 0)$. -/
theorem hasDerivAt_deriv_posCube (s : ℝ) :
    HasDerivAt (deriv posCube) (6 * max s 0) s := by
  rw [funext deriv_posCube]
  exact hasDerivAt_three_mul_max_sq s

/-- `posCube` belongs to $C^2(\mathbb{R})$. -/
theorem contDiff_posCube : ContDiff ℝ 2 posCube := by
  have h1 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h1, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_posCube s).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have h0 : ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
  rw [h0, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_deriv_posCube s).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hd2 : deriv (deriv posCube) = fun s ↦ 6 * max s 0 :=
    funext fun s ↦ (hasDerivAt_deriv_posCube s).deriv
  rw [hd2, Nat.cast_zero, contDiff_zero]
  continuity

end PosCube

/-! ### 2. General $C^2$ d'Alembert Traveling Waves -/

section TravelingWave

/-- General d'Alembert traveling wave $(t, x) \mapsto F(at - x) + G(at + x)$ with speed $a$. -/
@[expose] def travelingWave (a : ℝ) (F G : ℝ → ℝ) (t x : ℝ) : ℝ :=
  F (a * t - x) + G (a * t + x)

/-- Definitional unfolding of `travelingWave`. -/
theorem travelingWave_def (a : ℝ) (F G : ℝ → ℝ) :
    travelingWave a F G = fun t x ↦ F (a * t - x) + G (a * t + x) :=
  rfl

/-- Pointwise evaluation of `travelingWave`. -/
@[simp, grind =]
theorem travelingWave_apply (a : ℝ) (F G : ℝ → ℝ) (t x : ℝ) :
    travelingWave a F G t x = F (a * t - x) + G (a * t + x) :=
  rfl

/-- Joint $C^n$ regularity of `travelingWave a F G` when `F` and `G` are $C^n$. -/
theorem contDiff_travelingWave {n : WithTop ℕ∞} {a : ℝ} {F G : ℝ → ℝ}
    (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (uncurry (travelingWave a F G)) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ F (a * p.1 - p.2)) :=
    hF.comp ((contDiff_const.mul contDiff_fst).sub contDiff_snd)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ G (a * p.1 + p.2)) :=
    hG.comp ((contDiff_const.mul contDiff_fst).add contDiff_snd)
  exact h1.add h2

/-- Global temporal derivative of `travelingWave a F G` for differentiable `F, G`. -/
theorem hasDerivAt_travelingWave_time {a : ℝ} {F G : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (t x : ℝ) :
    HasDerivAt (fun τ ↦ travelingWave a F G τ x)
      (a * deriv F (a * t - x) + a * deriv G (a * t + x)) t := by
  have h1 : HasDerivAt (fun τ ↦ a * τ - x) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).sub_const x
  have h2 : HasDerivAt (fun τ ↦ a * τ + x) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const x
  have hF1 : HasDerivAt (fun τ ↦ F (a * τ - x)) (a * deriv F (a * t - x)) t := by
    simpa [Function.comp_def, mul_comm] using (hF (a * t - x)).hasDerivAt.comp t h1
  have hG1 : HasDerivAt (fun τ ↦ G (a * τ + x)) (a * deriv G (a * t + x)) t := by
    simpa [Function.comp_def, mul_comm] using (hG (a * t + x)).hasDerivAt.comp t h2
  exact hF1.add hG1

/-- Global spatial derivative of `travelingWave a F G` for differentiable `F, G`. -/
theorem hasDerivAt_travelingWave_space {a : ℝ} {F G : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (t x : ℝ) :
    HasDerivAt (travelingWave a F G t)
      (-deriv F (a * t - x) + deriv G (a * t + x)) x := by
  have h1 : HasDerivAt (fun y ↦ a * t - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (a * t)
  have h2 : HasDerivAt (fun y ↦ a * t + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (a * t)
  have hF1 : HasDerivAt (fun y ↦ F (a * t - y)) (-deriv F (a * t - x)) x := by
    simpa [Function.comp_def] using (hF (a * t - x)).hasDerivAt.comp x h1
  have hG1 : HasDerivAt (fun y ↦ G (a * t + y)) (deriv G (a * t + x)) x := by
    simpa [Function.comp_def] using (hG (a * t + x)).hasDerivAt.comp x h2
  exact hF1.add hG1

/-- Intrinsic temporal derivative of `travelingWave a F G` on `I`. -/
theorem timeDerivWithin_travelingWave {a : ℝ} {F G : ℝ → ℝ} {I : Set ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (hI : UniqueDiffOn ℝ I)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    timeDerivWithin I (travelingWave a F G) t x =
      a * deriv F (a * t - x) + a * deriv G (a * t + x) := by
  rw [timeDerivWithin_def]
  exact (hasDerivAt_travelingWave_time hF hG t x).hasDerivWithinAt.derivWithin (hI t ht)

/-- Intrinsic spatial derivative of `travelingWave a F G` on `Ω`. -/
theorem spaceDerivWithin_travelingWave {a : ℝ} {F G : ℝ → ℝ} {Ω : Set ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (hΩ : UniqueDiffOn ℝ Ω)
    (t : ℝ) {x : ℝ} (hx : x ∈ Ω) :
    spaceDerivWithin Ω (travelingWave a F G) t x =
      -deriv F (a * t - x) + deriv G (a * t + x) := by
  rw [spaceDerivWithin_def]
  exact (hasDerivAt_travelingWave_space hF hG t x).hasDerivWithinAt.derivWithin (hΩ x hx)

/-- Every $C^2$ d'Alembert traveling wave solves the 1D wave equation on `I ×ˢ Ω`. -/
theorem isWave1DSolOn_travelingWave {a : ℝ} {F G : ℝ → ℝ} {I Ω : Set ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (travelingWave a F G) := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hF2 : Differentiable ℝ (deriv F) := fun s ↦ hF.differentiable_deriv_two s
  have hG2 : Differentiable ℝ (deriv G) := fun s ↦ hG.differentiable_deriv_two s
  refine isWave1DSolOn_of_contDiff (contDiff_travelingWave hF hG) (fun t x ↦ ?_) hI hΩ
  have ht_eq : (fun τ ↦ deriv (fun σ ↦ travelingWave a F G σ x) τ) =
      fun τ ↦ a * deriv F (a * τ - x) + a * deriv G (a * τ + x) :=
    funext fun τ ↦ (hasDerivAt_travelingWave_time hF1 hG1 τ x).deriv
  have hx_eq : deriv (travelingWave a F G t) =
      fun y ↦ -deriv F (a * t - y) + deriv G (a * t + y) :=
    funext fun y ↦ (hasDerivAt_travelingWave_space hF1 hG1 t y).deriv
  rw [ht_eq, hx_eq]
  have ht_lin1 : HasDerivAt (fun τ ↦ a * τ - x) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).sub_const x
  have ht_lin2 : HasDerivAt (fun τ ↦ a * τ + x) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const x
  have hdt1 : HasDerivAt (fun τ ↦ a * deriv F (a * τ - x))
      (a * (deriv (deriv F) (a * t - x) * a)) t := by
    simpa [Function.comp_def] using ((hF2 (a * t - x)).hasDerivAt.comp t ht_lin1).const_mul a
  have hdt2 : HasDerivAt (fun τ ↦ a * deriv G (a * τ + x))
      (a * (deriv (deriv G) (a * t + x) * a)) t := by
    simpa [Function.comp_def] using ((hG2 (a * t + x)).hasDerivAt.comp t ht_lin2).const_mul a
  have hdt : HasDerivAt (fun τ ↦ a * deriv F (a * τ - x) + a * deriv G (a * τ + x))
      (a * (deriv (deriv F) (a * t - x) * a) + a * (deriv (deriv G) (a * t + x) * a)) t :=
    hdt1.add hdt2
  have hx_lin1 : HasDerivAt (fun y ↦ a * t - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (a * t)
  have hx_lin2 : HasDerivAt (fun y ↦ a * t + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (a * t)
  have hdx1 := ((hF2 (a * t - x)).hasDerivAt.comp x hx_lin1).neg
  have hdx2 := (hG2 (a * t + x)).hasDerivAt.comp x hx_lin2
  have hdx : HasDerivAt (fun y ↦ -deriv F (a * t - y) + deriv G (a * t + y))
      (-(deriv (deriv F) (a * t - x) * -1) + deriv (deriv G) (a * t + x) * 1) x :=
    hdx1.add hdx2
  rw [hdt.deriv, hdx.deriv]
  ring

end TravelingWave

/-! ### 3. One-Sided Causal Characteristic Waves -/

section CausalWaves

/-- Right-going characteristic wave $(t, x) \mapsto \varphi(a t - (x - x_0))$ emitted at $x_0$. -/
@[expose] def rightCausalWave (a x₀ : ℝ) (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  φ (a * t - (x - x₀))

/-- Left-going characteristic wave $(t, x) \mapsto \varphi(a t - (x_0 - x))$ emitted at $x_0$. -/
@[expose] def leftCausalWave (a x₀ : ℝ) (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  φ (a * t - (x₀ - x))

/-- Definitional unfolding of `rightCausalWave`. -/
theorem rightCausalWave_def (a x₀ : ℝ) (φ : ℝ → ℝ) :
    rightCausalWave a x₀ φ = fun t x ↦ φ (a * t - (x - x₀)) :=
  rfl

/-- Pointwise evaluation of `rightCausalWave`. -/
@[simp, grind =]
theorem rightCausalWave_apply (a x₀ : ℝ) (φ : ℝ → ℝ) (t x : ℝ) :
    rightCausalWave a x₀ φ t x = φ (a * t - (x - x₀)) :=
  rfl

/-- Definitional unfolding of `leftCausalWave`. -/
theorem leftCausalWave_def (a x₀ : ℝ) (φ : ℝ → ℝ) :
    leftCausalWave a x₀ φ = fun t x ↦ φ (a * t - (x₀ - x)) :=
  rfl

/-- Pointwise evaluation of `leftCausalWave`. -/
@[simp, grind =]
theorem leftCausalWave_apply (a x₀ : ℝ) (φ : ℝ → ℝ) (t x : ℝ) :
    leftCausalWave a x₀ φ t x = φ (a * t - (x₀ - x)) :=
  rfl

/-- Expressing `rightCausalWave` as a `travelingWave` with zero left-going component. -/
theorem rightCausalWave_eq_travelingWave (a x₀ : ℝ) (φ : ℝ → ℝ) :
    rightCausalWave a x₀ φ = travelingWave a (fun s ↦ φ (s + x₀)) 0 := by
  ext t x
  simp only [rightCausalWave_apply, travelingWave_apply, Pi.zero_apply, add_zero]
  congr 1
  ring

/-- Expressing `leftCausalWave` as a `travelingWave` with zero right-going component. -/
theorem leftCausalWave_eq_travelingWave (a x₀ : ℝ) (φ : ℝ → ℝ) :
    leftCausalWave a x₀ φ = travelingWave a 0 (fun s ↦ φ (s - x₀)) := by
  ext t x
  simp only [leftCausalWave_apply, travelingWave_apply, Pi.zero_apply, zero_add]
  congr 1
  ring

/-- Joint $C^n$ regularity of `rightCausalWave a x₀ φ`. -/
theorem contDiff_rightCausalWave {n : WithTop ℕ∞} (a x₀ : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (uncurry (rightCausalWave a x₀ φ)) := by
  rw [rightCausalWave_eq_travelingWave]
  exact contDiff_travelingWave (hφ.comp (contDiff_id.add contDiff_const)) contDiff_const

/-- Joint $C^n$ regularity of `leftCausalWave a x₀ φ`. -/
theorem contDiff_leftCausalWave {n : WithTop ℕ∞} (a x₀ : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (uncurry (leftCausalWave a x₀ φ)) := by
  rw [leftCausalWave_eq_travelingWave]
  exact contDiff_travelingWave contDiff_const (hφ.comp (contDiff_id.sub contDiff_const))

/-- A $C^2$ right-going characteristic wave solves the 1D wave equation on `I ×ˢ Ω`. -/
theorem isWave1DSolOn_rightCausalWave {a x₀ : ℝ} {φ : ℝ → ℝ} {I Ω : Set ℝ}
    (hφ : ContDiff ℝ 2 φ) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (rightCausalWave a x₀ φ) := by
  rw [rightCausalWave_eq_travelingWave]
  exact isWave1DSolOn_travelingWave (hφ.comp (contDiff_id.add contDiff_const))
    contDiff_const hI hΩ

/-- A $C^2$ left-going characteristic wave solves the 1D wave equation on `I ×ˢ Ω`. -/
theorem isWave1DSolOn_leftCausalWave {a x₀ : ℝ} {φ : ℝ → ℝ} {I Ω : Set ℝ}
    (hφ : ContDiff ℝ 2 φ) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (leftCausalWave a x₀ φ) := by
  rw [leftCausalWave_eq_travelingWave]
  exact isWave1DSolOn_travelingWave contDiff_const
    (hφ.comp (contDiff_id.sub contDiff_const)) hI hΩ

private lemma deriv_comp_add_const {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (c s : ℝ) :
    deriv (fun y ↦ φ (y + c)) s = deriv φ (s + c) := by
  have h1 : HasDerivAt (fun y ↦ y + c) 1 s := by
    simpa using (hasDerivAt_id s).add_const c
  simpa [Function.comp_def] using ((hφ (s + c)).hasDerivAt.comp s h1).deriv

private lemma deriv_comp_sub_const {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (c s : ℝ) :
    deriv (fun y ↦ φ (y - c)) s = deriv φ (s - c) := by
  have h1 : HasDerivAt (fun y ↦ y - c) 1 s := by
    simpa using (hasDerivAt_id s).sub_const c
  simpa [Function.comp_def] using ((hφ (s - c)).hasDerivAt.comp s h1).deriv

/-- Intrinsic temporal derivative of `rightCausalWave a x₀ φ` on `I`. -/
theorem timeDerivWithin_rightCausalWave {a x₀ : ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hφ : Differentiable ℝ φ) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    timeDerivWithin I (rightCausalWave a x₀ φ) t x = a * deriv φ (a * t - (x - x₀)) := by
  have hF : Differentiable ℝ (fun s ↦ φ (s + x₀)) :=
    fun s ↦ (hφ (s + x₀)).comp s ((differentiableAt_id).add_const x₀)
  rw [rightCausalWave_eq_travelingWave,
    timeDerivWithin_travelingWave hF differentiable_zero hI ht x]
  have harg : a * t - x + x₀ = a * t - (x - x₀) := by ring
  simp [deriv_comp_add_const hφ, harg]

/-- Intrinsic spatial derivative of `rightCausalWave a x₀ φ` on `Ω`. -/
theorem spaceDerivWithin_rightCausalWave {a x₀ : ℝ} {φ : ℝ → ℝ} {Ω : Set ℝ}
    (hφ : Differentiable ℝ φ) (hΩ : UniqueDiffOn ℝ Ω) (t : ℝ) {x : ℝ} (hx : x ∈ Ω) :
    spaceDerivWithin Ω (rightCausalWave a x₀ φ) t x = -deriv φ (a * t - (x - x₀)) := by
  have hF : Differentiable ℝ (fun s ↦ φ (s + x₀)) :=
    fun s ↦ (hφ (s + x₀)).comp s ((differentiableAt_id).add_const x₀)
  rw [rightCausalWave_eq_travelingWave,
    spaceDerivWithin_travelingWave hF differentiable_zero hΩ t hx]
  have harg : a * t - x + x₀ = a * t - (x - x₀) := by ring
  simp [deriv_comp_add_const hφ, harg]

/-- Intrinsic temporal derivative of `leftCausalWave a x₀ φ` on `I`. -/
theorem timeDerivWithin_leftCausalWave {a x₀ : ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hφ : Differentiable ℝ φ) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    timeDerivWithin I (leftCausalWave a x₀ φ) t x = a * deriv φ (a * t - (x₀ - x)) := by
  have hG : Differentiable ℝ (fun s ↦ φ (s - x₀)) :=
    fun s ↦ (hφ (s - x₀)).comp s ((differentiableAt_id).sub_const x₀)
  rw [leftCausalWave_eq_travelingWave,
    timeDerivWithin_travelingWave differentiable_zero hG hI ht x]
  have harg : a * t + x - x₀ = a * t - (x₀ - x) := by ring
  simp [deriv_comp_sub_const hφ, harg]

/-- Intrinsic spatial derivative of `leftCausalWave a x₀ φ` on `Ω`. -/
theorem spaceDerivWithin_leftCausalWave {a x₀ : ℝ} {φ : ℝ → ℝ} {Ω : Set ℝ}
    (hφ : Differentiable ℝ φ) (hΩ : UniqueDiffOn ℝ Ω) (t : ℝ) {x : ℝ} (hx : x ∈ Ω) :
    spaceDerivWithin Ω (leftCausalWave a x₀ φ) t x = deriv φ (a * t - (x₀ - x)) := by
  have hG : Differentiable ℝ (fun s ↦ φ (s - x₀)) :=
    fun s ↦ (hφ (s - x₀)).comp s ((differentiableAt_id).sub_const x₀)
  rw [leftCausalWave_eq_travelingWave,
    spaceDerivWithin_travelingWave differentiable_zero hG hΩ t hx]
  have harg : a * t + x - x₀ = a * t - (x₀ - x) := by ring
  simp [deriv_comp_sub_const hφ, harg]

/-- Boundary trace of `rightCausalWave a x₀ φ` at the emission point $x = x_0$. -/
theorem rightCausalWave_self (a x₀ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    rightCausalWave a x₀ φ t x₀ = φ (a * t) := by
  simp [rightCausalWave]

/-- Boundary trace of `leftCausalWave a x₀ φ` at the emission point $x = x_0$. -/
theorem leftCausalWave_self (a x₀ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    leftCausalWave a x₀ φ t x₀ = φ (a * t) := by
  simp [leftCausalWave]

/-- Finite-speed causality for `rightCausalWave`: it vanishes whenever $a t \le x - x_0$. -/
theorem rightCausalWave_eq_zero_of_le {φ : ℝ → ℝ} (hφ : ∀ s ≤ 0, φ s = 0)
    {a x₀ t x : ℝ} (h : a * t ≤ x - x₀) :
    rightCausalWave a x₀ φ t x = 0 :=
  hφ _ (sub_nonpos.mpr h)

/-- Finite-speed causality for `leftCausalWave`: it vanishes whenever $a t \le x_0 - x$. -/
theorem leftCausalWave_eq_zero_of_le {φ : ℝ → ℝ} (hφ : ∀ s ≤ 0, φ s = 0)
    {a x₀ t x : ℝ} (h : a * t ≤ x₀ - x) :
    leftCausalWave a x₀ φ t x = 0 :=
  hφ _ (sub_nonpos.mpr h)

/-- `rightCausalWave` vanishes for all $t \le 0$ and $x_0 \le x$ when $0 \le a$. -/
theorem rightCausalWave_eq_zero_of_nonpos_time {φ : ℝ → ℝ} (hφ : ∀ s ≤ 0, φ s = 0)
    {a x₀ t x : ℝ} (ha : 0 ≤ a) (ht : t ≤ 0) (hx : x₀ ≤ x) :
    rightCausalWave a x₀ φ t x = 0 :=
  rightCausalWave_eq_zero_of_le hφ
    ((mul_nonpos_of_nonneg_of_nonpos ha ht).trans (sub_nonneg.mpr hx))

/-- `leftCausalWave` vanishes for all $t \le 0$ and $x \le x_0$ when $0 \le a$. -/
theorem leftCausalWave_eq_zero_of_nonpos_time {φ : ℝ → ℝ} (hφ : ∀ s ≤ 0, φ s = 0)
    {a x₀ t x : ℝ} (ha : 0 ≤ a) (ht : t ≤ 0) (hx : x ≤ x₀) :
    leftCausalWave a x₀ φ t x = 0 :=
  leftCausalWave_eq_zero_of_le hφ
    ((mul_nonpos_of_nonneg_of_nonpos ha ht).trans (sub_nonneg.mpr hx))

/-- Zero initial displacement at $t = 0$ on $[x_0, \infty)$ for `rightCausalWave`. -/
theorem rightCausalWave_zero_time {φ : ℝ → ℝ} (hφ : ∀ s ≤ 0, φ s = 0)
    (a : ℝ) {x₀ x : ℝ} (hx : x₀ ≤ x) :
    rightCausalWave a x₀ φ 0 x = 0 :=
  rightCausalWave_eq_zero_of_le hφ (by linarith)

/-- Zero initial displacement at $t = 0$ on $(-\infty, x_0]$ for `leftCausalWave`. -/
theorem leftCausalWave_zero_time {φ : ℝ → ℝ} (hφ : ∀ s ≤ 0, φ s = 0)
    (a : ℝ) {x₀ x : ℝ} (hx : x ≤ x₀) :
    leftCausalWave a x₀ φ 0 x = 0 :=
  leftCausalWave_eq_zero_of_le hφ (by linarith)

private lemma deriv_eq_zero_of_nonpos {φ : ℝ → ℝ} (hφ : ∀ s ≤ 0, φ s = 0)
    (hdiff : Differentiable ℝ φ) {s : ℝ} (hs : s ≤ 0) :
    deriv φ s = 0 := by
  have hw : HasDerivWithinAt φ 0 (Iic (0 : ℝ)) s :=
    (hasDerivWithinAt_const s (Iic (0 : ℝ)) 0).congr hφ (hφ s hs)
  rw [← (hdiff s).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic (0 : ℝ) s hs)]
  exact hw.derivWithin (uniqueDiffOn_Iic (0 : ℝ) s hs)

/-- Zero initial velocity at $t = 0$ on $[x_0, \infty)$ for `rightCausalWave`. -/
theorem timeDerivWithin_rightCausalWave_zero_time {a x₀ x : ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hφ : ∀ s ≤ 0, φ s = 0) (hdiff : Differentiable ℝ φ) (hI : UniqueDiffOn ℝ I)
    (h0 : (0 : ℝ) ∈ I) (hx : x₀ ≤ x) :
    timeDerivWithin I (rightCausalWave a x₀ φ) 0 x = 0 := by
  rw [timeDerivWithin_rightCausalWave hdiff hI h0 x,
    deriv_eq_zero_of_nonpos hφ hdiff (by linarith), mul_zero]

/-- Zero initial velocity at $t = 0$ on $(-\infty, x_0]$ for `leftCausalWave`. -/
theorem timeDerivWithin_leftCausalWave_zero_time {a x₀ x : ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hφ : ∀ s ≤ 0, φ s = 0) (hdiff : Differentiable ℝ φ) (hI : UniqueDiffOn ℝ I)
    (h0 : (0 : ℝ) ∈ I) (hx : x ≤ x₀) :
    timeDerivWithin I (leftCausalWave a x₀ φ) 0 x = 0 := by
  rw [timeDerivWithin_leftCausalWave hdiff hI h0 x,
    deriv_eq_zero_of_nonpos hφ hdiff (by linarith), mul_zero]

end CausalWaves

/-! ### 4. Neumann and Dirichlet Method-of-Images Reflection Operators -/

section ReflectionOperators

/-- Even (Neumann) method-of-images reflection of `w` across $x_0$:
$x \mapsto w(t, x) + w(t, 2 x_0 - x)$. -/
@[expose] def neumannReflect (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  w t x + w t (2 * x₀ - x)

/-- Odd (Dirichlet) method-of-images reflection of `w` across $x_0$:
$x \mapsto w(t, x) - w(t, 2 x_0 - x)$. -/
@[expose] def dirichletReflect (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  w t x - w t (2 * x₀ - x)

/-- Definitional unfolding of `neumannReflect`. -/
theorem neumannReflect_def (x₀ : ℝ) (w : ℝ → ℝ → ℝ) :
    neumannReflect x₀ w = fun t x ↦ w t x + w t (2 * x₀ - x) :=
  rfl

/-- Pointwise evaluation of `neumannReflect`. -/
@[simp, grind =]
theorem neumannReflect_apply (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) :
    neumannReflect x₀ w t x = w t x + w t (2 * x₀ - x) :=
  rfl

/-- Definitional unfolding of `dirichletReflect`. -/
theorem dirichletReflect_def (x₀ : ℝ) (w : ℝ → ℝ → ℝ) :
    dirichletReflect x₀ w = fun t x ↦ w t x - w t (2 * x₀ - x) :=
  rfl

/-- Pointwise evaluation of `dirichletReflect`. -/
@[simp, grind =]
theorem dirichletReflect_apply (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) :
    dirichletReflect x₀ w t x = w t x - w t (2 * x₀ - x) :=
  rfl

/-- Even reflection symmetry of `neumannReflect` across $x_0$. -/
theorem neumannReflect_symm (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) :
    neumannReflect x₀ w t (2 * x₀ - x) = neumannReflect x₀ w t x := by
  simp [neumannReflect, add_comm]

/-- Odd reflection antisymmetry of `dirichletReflect` across $x_0$. -/
theorem dirichletReflect_antisymm (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) :
    dirichletReflect x₀ w t (2 * x₀ - x) = -dirichletReflect x₀ w t x := by
  simp only [dirichletReflect_apply]
  ring_nf

/-- Value of `neumannReflect` at the reflection center $x = x_0$. -/
theorem neumannReflect_self (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    neumannReflect x₀ w t x₀ = 2 * w t x₀ := by
  simp only [neumannReflect_apply]
  ring_nf

/-- Homogeneous Dirichlet condition $u(t, x_0) = 0$ for `dirichletReflect` at $x = x_0$. -/
theorem dirichletReflect_self (x₀ : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    dirichletReflect x₀ w t x₀ = 0 := by
  simp only [dirichletReflect_apply]
  ring_nf

/-- `neumannReflect` preserves classical wave solutions when both `Ω` and `2 * x₀ - · '' Ω` lie
in `Ω'`. -/
theorem isWave1DSolOn_neumannReflect {a x₀ : ℝ} {I Ω Ω' : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsWave1DSolOn a I Ω' w) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω)
    (hΩ' : UniqueDiffOn ℝ Ω') (hsub : Ω ⊆ Ω') (hmap : MapsTo (2 * x₀ - ·) Ω Ω') :
    IsWave1DSolOn a I Ω (neumannReflect x₀ w) :=
  (hw.mono hI hI hΩ hΩ' Subset.rfl hsub).add (hw.comp_sub_space hI hΩ hΩ' hmap) hI hΩ

/-- `dirichletReflect` preserves classical wave solutions when both `Ω` and `2 * x₀ - · '' Ω`
lie in `Ω'`. -/
theorem isWave1DSolOn_dirichletReflect {a x₀ : ℝ} {I Ω Ω' : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsWave1DSolOn a I Ω' w) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω)
    (hΩ' : UniqueDiffOn ℝ Ω') (hsub : Ω ⊆ Ω') (hmap : MapsTo (2 * x₀ - ·) Ω Ω') :
    IsWave1DSolOn a I Ω (dirichletReflect x₀ w) :=
  (hw.mono hI hI hΩ hΩ' Subset.rfl hsub).sub (hw.comp_sub_space hI hΩ hΩ' hmap) hI hΩ

/-- Global-in-space specialization of `isWave1DSolOn_neumannReflect`. -/
theorem isWave1DSolOn_neumannReflect_of_univ {a x₀ : ℝ} {I Ω : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsWave1DSolOn a I univ w) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (neumannReflect x₀ w) :=
  isWave1DSolOn_neumannReflect hw hI hΩ uniqueDiffOn_univ (subset_univ Ω) (mapsTo_univ _ _)

/-- Global-in-space specialization of `isWave1DSolOn_dirichletReflect`. -/
theorem isWave1DSolOn_dirichletReflect_of_univ {a x₀ : ℝ} {I Ω : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsWave1DSolOn a I univ w) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (dirichletReflect x₀ w) :=
  isWave1DSolOn_dirichletReflect hw hI hΩ uniqueDiffOn_univ (subset_univ Ω) (mapsTo_univ _ _)

/-- Intrinsic spatial derivative of `neumannReflect x₀ w` on `Ω`. -/
theorem spaceDerivWithin_neumannReflect {x₀ : ℝ} {I Ω Ω' : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (uncurry w) (I ×ˢ Ω')) (hΩ : UniqueDiffOn ℝ Ω)
    (hΩ' : UniqueDiffOn ℝ Ω') (hsub : Ω ⊆ Ω') (hmap : MapsTo (2 * x₀ - ·) Ω Ω')
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω (neumannReflect x₀ w) t x =
      spaceDerivWithin Ω' w t x - spaceDerivWithin Ω' w t (2 * x₀ - x) := by
  have hw1 : ContDiffOn ℝ 2 (uncurry w) (I ×ˢ Ω) := hw.mono (prod_mono Subset.rfl hsub)
  have hw2 : ContDiffOn ℝ 2 (uncurry fun τ y ↦ w τ (2 * x₀ - y)) (I ×ˢ Ω) := by
    have hproj : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, 2 * x₀ - p.2)) (I ×ˢ Ω) :=
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
    exact hw.comp hproj fun ⟨τ, y⟩ ⟨hτ, hy⟩ ↦ ⟨hτ, hmap hy⟩
  change spaceDerivWithin Ω (w + fun τ y ↦ w τ (2 * x₀ - y)) t x = _
  rw [spaceDerivWithin_add hw1 hw2 hΩ ht hx,
    spaceDerivWithin_mono hw hΩ hΩ' hsub ht hx,
    spaceDerivWithin_comp_sub_space hw hΩ hΩ' hmap ht hx]
  ring

/-- Intrinsic spatial derivative of `dirichletReflect x₀ w` on `Ω`. -/
theorem spaceDerivWithin_dirichletReflect {x₀ : ℝ} {I Ω Ω' : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (uncurry w) (I ×ˢ Ω')) (hΩ : UniqueDiffOn ℝ Ω)
    (hΩ' : UniqueDiffOn ℝ Ω') (hsub : Ω ⊆ Ω') (hmap : MapsTo (2 * x₀ - ·) Ω Ω')
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω (dirichletReflect x₀ w) t x =
      spaceDerivWithin Ω' w t x + spaceDerivWithin Ω' w t (2 * x₀ - x) := by
  have hw1 : ContDiffOn ℝ 2 (uncurry w) (I ×ˢ Ω) := hw.mono (prod_mono Subset.rfl hsub)
  have hw2 : ContDiffOn ℝ 2 (uncurry fun τ y ↦ w τ (2 * x₀ - y)) (I ×ˢ Ω) := by
    have hproj : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, 2 * x₀ - p.2)) (I ×ˢ Ω) :=
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
    exact hw.comp hproj fun ⟨τ, y⟩ ⟨hτ, hy⟩ ↦ ⟨hτ, hmap hy⟩
  change spaceDerivWithin Ω (w - fun τ y ↦ w τ (2 * x₀ - y)) t x = _
  rw [spaceDerivWithin_sub hw1 hw2 hΩ ht hx,
    spaceDerivWithin_mono hw hΩ hΩ' hsub ht hx,
    spaceDerivWithin_comp_sub_space hw hΩ hΩ' hmap ht hx, sub_neg_eq_add]

/-- **Homogeneous Neumann boundary condition**: for `neumannReflect x₀ w`, the intrinsic spatial
derivative within `Ω` vanishes at the reflection center $x = x_0$. -/
theorem spaceDerivWithin_neumannReflect_self {x₀ : ℝ} {I Ω Ω' : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (uncurry w) (I ×ˢ Ω')) (hΩ : UniqueDiffOn ℝ Ω)
    (hΩ' : UniqueDiffOn ℝ Ω') (hsub : Ω ⊆ Ω') (hmap : MapsTo (2 * x₀ - ·) Ω Ω')
    {t : ℝ} (ht : t ∈ I) (hx₀ : x₀ ∈ Ω) :
    spaceDerivWithin Ω (neumannReflect x₀ w) t x₀ = 0 := by
  rw [spaceDerivWithin_neumannReflect hw hΩ hΩ' hsub hmap ht hx₀]
  have hx0 : 2 * x₀ - x₀ = x₀ := by ring
  rw [hx0, sub_self]

/-- Global $C^2$ specialization of `spaceDerivWithin_neumannReflect_self`. -/
theorem spaceDerivWithin_neumannReflect_self_of_contDiff {x₀ : ℝ} {Ω : Set ℝ}
    {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (uncurry w)) (hΩ : UniqueDiffOn ℝ Ω)
    {t : ℝ} (hx₀ : x₀ ∈ Ω) :
    spaceDerivWithin Ω (neumannReflect x₀ w) t x₀ = 0 :=
  spaceDerivWithin_neumannReflect_self (I := univ) (Ω' := univ) hw.contDiffOn hΩ
    uniqueDiffOn_univ (subset_univ Ω) (mapsTo_univ _ _) trivial hx₀

end ReflectionOperators

/-! ### 5. Bounded-Interval Causal Wave Reflection Builders -/

section BoundedIntervalReflection

/-- Right-going causal wave emitted from $X_A$ and Neumann-reflected at $X_B$ solves the 1D wave
equation on $I \times [X_A, X_B]$. -/
theorem isWave1DSolOn_neumannReflect_rightCausalWave {a X_A X_B : ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hAB : X_A < X_B) (hφ : ContDiff ℝ 2 φ) (hI : UniqueDiffOn ℝ I) :
    IsWave1DSolOn a I (Icc X_A X_B) (neumannReflect X_B (rightCausalWave a X_A φ)) :=
  isWave1DSolOn_neumannReflect_of_univ
    (isWave1DSolOn_rightCausalWave hφ hI uniqueDiffOn_univ) hI (uniqueDiffOn_Icc hAB)

/-- Zero initial displacement at $t = 0$ on $[X_A, X_B]$ for the Neumann-reflected right-going
causal wave. -/
theorem neumannReflect_rightCausalWave_zero_time {a X_A X_B x : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ s ≤ 0, φ s = 0) (hx : x ∈ Icc X_A X_B) :
    neumannReflect X_B (rightCausalWave a X_A φ) 0 x = 0 := by
  rw [neumannReflect_apply, rightCausalWave_zero_time hφ a hx.1,
    rightCausalWave_zero_time hφ a (by linarith [hx.1, hx.2]), add_zero]

/-- Zero initial velocity at $t = 0$ on $[X_A, X_B]$ for the Neumann-reflected right-going
causal wave. -/
theorem timeDerivWithin_neumannReflect_rightCausalWave_zero_time {a X_A X_B x : ℝ}
    {φ : ℝ → ℝ} {I : Set ℝ} (hφ : ∀ s ≤ 0, φ s = 0) (hdiff : Differentiable ℝ φ)
    (hI : UniqueDiffOn ℝ I) (h0 : (0 : ℝ) ∈ I) (hx : x ∈ Icc X_A X_B) :
    timeDerivWithin I (neumannReflect X_B (rightCausalWave a X_A φ)) 0 x = 0 := by
  rw [timeDerivWithin_def]
  have h1 : HasDerivWithinAt (fun τ ↦ rightCausalWave a X_A φ τ x)
      (timeDerivWithin I (rightCausalWave a X_A φ) 0 x) I 0 := by
    rw [timeDerivWithin_rightCausalWave hdiff hI h0 x]
    have hlin : HasDerivAt (fun τ ↦ a * τ - (x - X_A)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).sub_const (x - X_A)
    have hd := ((hdiff (a * 0 - (x - X_A))).hasDerivAt.comp (0 : ℝ) hlin).hasDerivWithinAt (s := I)
    simpa [rightCausalWave_apply, Function.comp_def, mul_comm] using hd
  have h2 : HasDerivWithinAt (fun τ ↦ rightCausalWave a X_A φ τ (2 * X_B - x))
      (timeDerivWithin I (rightCausalWave a X_A φ) 0 (2 * X_B - x)) I 0 := by
    rw [timeDerivWithin_rightCausalWave hdiff hI h0 (2 * X_B - x)]
    have hlin : HasDerivAt (fun τ ↦ a * τ - (2 * X_B - x - X_A)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).sub_const (2 * X_B - x - X_A)
    have hd := ((hdiff (a * 0 - (2 * X_B - x - X_A))).hasDerivAt.comp (0 : ℝ) hlin).hasDerivWithinAt
      (s := I)
    simpa [rightCausalWave_apply, Function.comp_def, mul_comm] using hd
  have hsum : derivWithin (fun τ ↦ neumannReflect X_B (rightCausalWave a X_A φ) τ x) I 0 =
      timeDerivWithin I (rightCausalWave a X_A φ) 0 x +
        timeDerivWithin I (rightCausalWave a X_A φ) 0 (2 * X_B - x) :=
    (h1.add h2).derivWithin (hI 0 h0)
  rw [hsum, timeDerivWithin_rightCausalWave_zero_time hφ hdiff hI h0 hx.1,
    timeDerivWithin_rightCausalWave_zero_time hφ hdiff hI h0 (by linarith [hx.1, hx.2]),
    add_zero]

/-- Exact homogeneous Neumann condition at $x = X_B$ for the Neumann-reflected right-going causal
wave on $[X_A, X_B]$. -/
theorem spaceDerivWithin_neumannReflect_rightCausalWave_right {a X_A X_B : ℝ} {φ : ℝ → ℝ}
    (hAB : X_A < X_B) (hφ : ContDiff ℝ 2 φ) (t : ℝ) :
    spaceDerivWithin (Icc X_A X_B) (neumannReflect X_B (rightCausalWave a X_A φ)) t X_B = 0 :=
  spaceDerivWithin_neumannReflect_self_of_contDiff
    (contDiff_rightCausalWave a X_A hφ) (uniqueDiffOn_Icc hAB) (right_mem_Icc.mpr hAB.le)

/-- Before the reflected wave returns to $X_A$ ($a t \le 2 (X_B - X_A)$), the boundary trace at
$x = X_A$ matches the emitted signal $\varphi(a t)$. -/
theorem neumannReflect_rightCausalWave_left_of_le {a X_A X_B t : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ s ≤ 0, φ s = 0) (ht : a * t ≤ 2 * (X_B - X_A)) :
    neumannReflect X_B (rightCausalWave a X_A φ) t X_A = φ (a * t) := by
  rw [neumannReflect_apply, rightCausalWave_self,
    rightCausalWave_eq_zero_of_le hφ (by linarith), add_zero]

/-- Left-going causal wave emitted from $X_B$ and Neumann-reflected at $X_A$ solves the 1D wave
equation on $I \times [X_A, X_B]$. -/
theorem isWave1DSolOn_neumannReflect_leftCausalWave {a X_A X_B : ℝ} {ψ : ℝ → ℝ} {I : Set ℝ}
    (hAB : X_A < X_B) (hψ : ContDiff ℝ 2 ψ) (hI : UniqueDiffOn ℝ I) :
    IsWave1DSolOn a I (Icc X_A X_B) (neumannReflect X_A (leftCausalWave a X_B ψ)) :=
  isWave1DSolOn_neumannReflect_of_univ
    (isWave1DSolOn_leftCausalWave hψ hI uniqueDiffOn_univ) hI (uniqueDiffOn_Icc hAB)

/-- Zero initial displacement at $t = 0$ on $[X_A, X_B]$ for the Neumann-reflected left-going
causal wave. -/
theorem neumannReflect_leftCausalWave_zero_time {a X_A X_B x : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ s ≤ 0, ψ s = 0) (hx : x ∈ Icc X_A X_B) :
    neumannReflect X_A (leftCausalWave a X_B ψ) 0 x = 0 := by
  rw [neumannReflect_apply, leftCausalWave_zero_time hψ a hx.2,
    leftCausalWave_zero_time hψ a (by linarith [hx.1, hx.2]), add_zero]

/-- Zero initial velocity at $t = 0$ on $[X_A, X_B]$ for the Neumann-reflected left-going
causal wave. -/
theorem timeDerivWithin_neumannReflect_leftCausalWave_zero_time {a X_A X_B x : ℝ}
    {ψ : ℝ → ℝ} {I : Set ℝ} (hψ : ∀ s ≤ 0, ψ s = 0) (hdiff : Differentiable ℝ ψ)
    (hI : UniqueDiffOn ℝ I) (h0 : (0 : ℝ) ∈ I) (hx : x ∈ Icc X_A X_B) :
    timeDerivWithin I (neumannReflect X_A (leftCausalWave a X_B ψ)) 0 x = 0 := by
  rw [timeDerivWithin_def]
  have h1 : HasDerivWithinAt (fun τ ↦ leftCausalWave a X_B ψ τ x)
      (timeDerivWithin I (leftCausalWave a X_B ψ) 0 x) I 0 := by
    rw [timeDerivWithin_leftCausalWave hdiff hI h0 x]
    have hlin : HasDerivAt (fun τ ↦ a * τ - (X_B - x)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).sub_const (X_B - x)
    have hd := ((hdiff (a * 0 - (X_B - x))).hasDerivAt.comp (0 : ℝ) hlin).hasDerivWithinAt (s := I)
    simpa [leftCausalWave_apply, Function.comp_def, mul_comm] using hd
  have h2 : HasDerivWithinAt (fun τ ↦ leftCausalWave a X_B ψ τ (2 * X_A - x))
      (timeDerivWithin I (leftCausalWave a X_B ψ) 0 (2 * X_A - x)) I 0 := by
    rw [timeDerivWithin_leftCausalWave hdiff hI h0 (2 * X_A - x)]
    have hlin : HasDerivAt (fun τ ↦ a * τ - (X_B - (2 * X_A - x))) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).sub_const (X_B - (2 * X_A - x))
    have hd :=
      ((hdiff (a * 0 - (X_B - (2 * X_A - x)))).hasDerivAt.comp (0 : ℝ) hlin).hasDerivWithinAt
        (s := I)
    simpa [leftCausalWave_apply, Function.comp_def, mul_comm] using hd
  have hsum : derivWithin (fun τ ↦ neumannReflect X_A (leftCausalWave a X_B ψ) τ x) I 0 =
      timeDerivWithin I (leftCausalWave a X_B ψ) 0 x +
        timeDerivWithin I (leftCausalWave a X_B ψ) 0 (2 * X_A - x) :=
    (h1.add h2).derivWithin (hI 0 h0)
  rw [hsum, timeDerivWithin_leftCausalWave_zero_time hψ hdiff hI h0 hx.2,
    timeDerivWithin_leftCausalWave_zero_time hψ hdiff hI h0 (by linarith [hx.1, hx.2]),
    add_zero]

/-- Exact homogeneous Neumann condition at $x = X_A$ for the Neumann-reflected left-going causal
wave on $[X_A, X_B]$. -/
theorem spaceDerivWithin_neumannReflect_leftCausalWave_left {a X_A X_B : ℝ} {ψ : ℝ → ℝ}
    (hAB : X_A < X_B) (hψ : ContDiff ℝ 2 ψ) (t : ℝ) :
    spaceDerivWithin (Icc X_A X_B) (neumannReflect X_A (leftCausalWave a X_B ψ)) t X_A = 0 :=
  spaceDerivWithin_neumannReflect_self_of_contDiff
    (contDiff_leftCausalWave a X_B hψ) (uniqueDiffOn_Icc hAB) (left_mem_Icc.mpr hAB.le)

/-- Before the reflected wave returns to $X_B$ ($a t \le 2 (X_B - X_A)$), the boundary trace at
$x = X_B$ matches the emitted signal $\psi(a t)$. -/
theorem neumannReflect_leftCausalWave_right_of_le {a X_A X_B t : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ s ≤ 0, ψ s = 0) (ht : a * t ≤ 2 * (X_B - X_A)) :
    neumannReflect X_A (leftCausalWave a X_B ψ) t X_B = ψ (a * t) := by
  rw [neumannReflect_apply, leftCausalWave_self,
    leftCausalWave_eq_zero_of_le hψ (by linarith), add_zero]

/-- Right-going causal wave emitted from $X_A$ and Dirichlet-reflected at $X_B$ solves the 1D wave
equation on $I \times [X_A, X_B]$. -/
theorem isWave1DSolOn_dirichletReflect_rightCausalWave {a X_A X_B : ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hAB : X_A < X_B) (hφ : ContDiff ℝ 2 φ) (hI : UniqueDiffOn ℝ I) :
    IsWave1DSolOn a I (Icc X_A X_B) (dirichletReflect X_B (rightCausalWave a X_A φ)) :=
  isWave1DSolOn_dirichletReflect_of_univ
    (isWave1DSolOn_rightCausalWave hφ hI uniqueDiffOn_univ) hI (uniqueDiffOn_Icc hAB)

/-- Exact homogeneous Dirichlet condition at $x = X_B$ for the Dirichlet-reflected right-going
causal wave. -/
theorem dirichletReflect_rightCausalWave_right (a X_A X_B : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    dirichletReflect X_B (rightCausalWave a X_A φ) t X_B = 0 :=
  dirichletReflect_self X_B (rightCausalWave a X_A φ) t

/-- Before the Dirichlet-reflected wave returns to $X_A$ ($a t \le 2 (X_B - X_A)$), the boundary
trace at $x = X_A$ matches $\varphi(a t)$. -/
theorem dirichletReflect_rightCausalWave_left_of_le {a X_A X_B t : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ s ≤ 0, φ s = 0) (ht : a * t ≤ 2 * (X_B - X_A)) :
    dirichletReflect X_B (rightCausalWave a X_A φ) t X_A = φ (a * t) := by
  rw [dirichletReflect_apply, rightCausalWave_self,
    rightCausalWave_eq_zero_of_le hφ (by linarith), sub_zero]

/-- Left-going causal wave emitted from $X_B$ and Dirichlet-reflected at $X_A$ solves the 1D wave
equation on $I \times [X_A, X_B]$. -/
theorem isWave1DSolOn_dirichletReflect_leftCausalWave {a X_A X_B : ℝ} {ψ : ℝ → ℝ} {I : Set ℝ}
    (hAB : X_A < X_B) (hψ : ContDiff ℝ 2 ψ) (hI : UniqueDiffOn ℝ I) :
    IsWave1DSolOn a I (Icc X_A X_B) (dirichletReflect X_A (leftCausalWave a X_B ψ)) :=
  isWave1DSolOn_dirichletReflect_of_univ
    (isWave1DSolOn_leftCausalWave hψ hI uniqueDiffOn_univ) hI (uniqueDiffOn_Icc hAB)

/-- Exact homogeneous Dirichlet condition at $x = X_A$ for the Dirichlet-reflected left-going
causal wave. -/
theorem dirichletReflect_leftCausalWave_left (a X_A X_B : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    dirichletReflect X_A (leftCausalWave a X_B ψ) t X_A = 0 :=
  dirichletReflect_self X_A (leftCausalWave a X_B ψ) t

/-- Before the Dirichlet-reflected wave returns to $X_B$ ($a t \le 2 (X_B - X_A)$), the boundary
trace at $x = X_B$ matches $\psi(a t)$. -/
theorem dirichletReflect_leftCausalWave_right_of_le {a X_A X_B t : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ s ≤ 0, ψ s = 0) (ht : a * t ≤ 2 * (X_B - X_A)) :
    dirichletReflect X_A (leftCausalWave a X_B ψ) t X_B = ψ (a * t) := by
  rw [dirichletReflect_apply, leftCausalWave_self,
    leftCausalWave_eq_zero_of_le hψ (by linarith), sub_zero]

end BoundedIntervalReflection

end Wave1D
