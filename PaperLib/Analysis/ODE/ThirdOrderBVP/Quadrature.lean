/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ThirdOrderBVP.Green
public import PaperLib.NumericalAnalysis.Quadrature.PiecewiseC2Trapezoid

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform $O(h^2)$ Trapezoidal Quadrature for Third-Order Green's Kernels

This module establishes uniform $O(h^2)$ composite trapezoidal quadrature error bounds for the
Green's kernel `ODE.ThirdOrderBVP.greenKernel` and its absolute value `|greenKernel B a t ·|` on
`[0, a]`:

1. **Uniform `C¹` and piecewise-`C²` kernel bounds**: for `0 ≤ a`, `s ↦ greenKernel B a t s` is
   globally `C¹` with continuous first `s`-derivative `ODE.ThirdOrderBVP.greenKernelDerivS B a t s`,
   uniformly bounded and Lipschitz on `[0, a]` independently of `t ∈ [0, a]`, and twice
   differentiable away from the diagonal seam `s = t` with uniformly bounded second derivative.
2. **Uniform `O(h²)` quadrature of `greenOp`**: applying
   `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2` with seam set `S = {t}`
   gives an error bound `C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2` uniform in `t ∈ [0, a]` and
   `ψ ∈ C²([0, a])`, along with a fixed-`ψ` compactness specialization.
3. **Uniform `O(h²)` quadrature of `|greenKernel| * ψ` and `|greenKernel|`**: on `[0, t]` and
   `[t, a]`, `greenKernel B a t ·` restricts to quadratic polynomials whose roots together with `t`
   yield at most `5` seam points, enabling
   `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2` for
   `|greenKernel B a t s| * ψ s`, `greenL1Norm B a t`, and `greenL1Bound B a`.
4. **Concrete example**: closed-form kernel, exact
   `greenL1Bound mixedDirichletNeumannBC 1 = 1 / 12`, and explicit `1 / 12 + 5 / (24 * N ^ 2)`
   composite quadrature upper bound for `mixedDirichletNeumannBC` on `[0, 1]`.

## Main declarations

* `ODE.ThirdOrderBVP.greenKernelDerivS`, `ODE.ThirdOrderBVP.hasDerivAt_greenKernel`,
  `ODE.ThirdOrderBVP.exists_uniform_bounds_greenKernel`
* `ODE.ThirdOrderBVP.exists_const_greenOp_sub_compositeTrapezoidal_le`,
  `ODE.ThirdOrderBVP.exists_const_greenOp_sub_compositeTrapezoidal_of_contDiffOn`
* `ODE.ThirdOrderBVP.exists_const_absGreen_mul_sub_compositeTrapezoidal_le`,
  `ODE.ThirdOrderBVP.exists_const_greenL1Norm_sub_compositeTrapezoidal_le`,
  `ODE.ThirdOrderBVP.exists_const_compositeTrapezoidal_abs_greenKernel_le`
* `ODE.ThirdOrderBVP.greenKernel_mixedDirichletNeumannBC`,
  `ODE.ThirdOrderBVP.greenL1Norm_mixedDirichletNeumannBC`,
  `ODE.ThirdOrderBVP.greenL1Bound_mixedDirichletNeumannBC`,
  `ODE.ThirdOrderBVP.compositeTrapezoidal_mixedDirichletNeumannBC_abs_greenKernel_le`

## References

* Dang Quang A, Dang Quang Long, *A unified approach to study the existence and numerical
  solution of functional differential equation*, arXiv:2101.09519 (2021) (source licensed under
  CC BY 4.0).
-/

namespace ODE.ThirdOrderBVP

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Global First `s`-Derivative and Uniform Kernel Bounds -/

/-- Global first `s`-derivative of `greenKernel B a t s`:
`(if s ≤ t then -(t - s) else 0) - ∑ k, dualBasis B a k t * (-(B k).α₁ * (a - s) - (B k).β₁)`. -/
@[expose] public noncomputable def greenKernelDerivS
    (B : Fin 3 → BoundaryFunctional) (a t s : ℝ) : ℝ :=
  (if s ≤ t then -(t - s) else 0) -
    ∑ k : Fin 3, dualBasis B a k t * (-(B k).α₁ * (a - s) - (B k).β₁)

/-- Definitional formula for `greenKernelDerivS`. -/
public lemma greenKernelDerivS_def (B : Fin 3 → BoundaryFunctional) (a t s : ℝ) :
    greenKernelDerivS B a t s =
      (if s ≤ t then -(t - s) else 0) -
        ∑ k : Fin 3, dualBasis B a k t * (-(B k).α₁ * (a - s) - (B k).β₁) := rfl

/-- Joint continuity of `(t, s) ↦ greenKernelDerivS B a t s` on `ℝ × ℝ`. -/
@[fun_prop]
public lemma continuous_greenKernelDerivS (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    Continuous (Function.uncurry (greenKernelDerivS B a)) := by
  have hfun : Function.uncurry (greenKernelDerivS B a) = fun p : ℝ × ℝ ↦
      (if p.2 ≤ p.1 then -(p.1 - p.2) else 0) -
        ∑ k : Fin 3, dualBasis B a k p.1 * (-(B k).α₁ * (a - p.2) - (B k).β₁) :=
    funext fun p ↦ greenKernelDerivS_def B a p.1 p.2
  rw [hfun]
  refine Continuous.sub ?_ ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_snd continuous_fst ?_
    intro p hp
    simp [hp]
  · simp_rw [Fin.sum_univ_three]
    fun_prop

private lemma hasDerivAt_rightResidual (F : BoundaryFunctional) (a s : ℝ) :
    HasDerivAt (rightResidual F a) (-F.α₁ * (a - s) - F.β₁) s := by
  have hfun : rightResidual F a =
      fun x ↦ F.α₁ * ((a - x) ^ 2 / 2) + F.β₁ * (a - x) + F.γ₁ :=
    funext (rightResidual_def F a)
  rw [hfun]
  have hsub : HasDerivAt (fun x : ℝ ↦ a - x) (-1) s := (hasDerivAt_id s).const_sub a
  have hsq : HasDerivAt (fun x : ℝ ↦ (a - x) ^ 2 / 2) (-(a - s)) s := by
    convert ((hsub.pow 2).div_const 2) using 1
    ring
  convert (((hsq.const_mul F.α₁).add (hsub.const_mul F.β₁)).add_const F.γ₁) using 1
  ring

private lemma hasDerivAt_truncQuad (t s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ if x ≤ t then (t - x) ^ 2 / 2 else 0)
      (if s ≤ t then -(t - s) else 0) s := by
  let H : ℝ → ℝ := fun x ↦ if x ≤ t then (t - x) ^ 2 / 2 else 0
  have hpoly : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (t - y) ^ 2 / 2) (-(t - x)) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ t - y) (-1) x := (hasDerivAt_id x).const_sub t
    convert ((hsub.pow 2).div_const 2) using 1
    ring
  rcases lt_trichotomy s t with hlt | hst | hgt
  · simp only [hlt.le, ↓reduceIte]
    refine (hpoly s).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    simp [hx.le]
  · subst hst
    simp only [le_rfl, ↓reduceIte, sub_self, neg_zero]
    have hIic : HasDerivWithinAt H 0 (Iic s) s := by
      have h0 : HasDerivWithinAt (fun y : ℝ ↦ (s - y) ^ 2 / 2) 0 (Iic s) s := by
        simpa [sub_self] using (hpoly s).hasDerivWithinAt
      exact h0.congr (fun y hy ↦ by simp [H, mem_Iic.mp hy]) (by simp [H])
    have hIci : HasDerivWithinAt H 0 (Ici s) s := by
      refine (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr (fun y hy ↦ ?_) ?_
      · rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hlt
        · simp [H]
        · simp [H, not_le.mpr hlt]
      · simp [H]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hIic.union hIci
  · simp only [not_le.mpr hgt, ↓reduceIte]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    simp [not_le.mpr hx]

/-- `s ↦ greenKernel B a t s` has global derivative `greenKernelDerivS B a t s` at every
`s : ℝ`. -/
public theorem hasDerivAt_greenKernel (B : Fin 3 → BoundaryFunctional) (a t s : ℝ) :
    HasDerivAt (fun x ↦ greenKernel B a t x) (greenKernelDerivS B a t s) s := by
  have hfun : (fun x ↦ greenKernel B a t x) = fun x ↦
      (if x ≤ t then (t - x) ^ 2 / 2 else 0) -
        ∑ k : Fin 3, dualBasis B a k t * rightResidual (B k) a x :=
    funext (greenKernel_def B a t)
  rw [hfun, greenKernelDerivS_def]
  refine (hasDerivAt_truncQuad t s).sub ?_
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_rightResidual (B k) a s).const_mul (dualBasis B a k t)

private lemma hasDerivAt_greenKernelDerivS_of_not_mem (B : Fin 3 → BoundaryFunctional)
    (a t u v : ℝ) (hnot : t ∉ Ioo u v) {s : ℝ} (hs : s ∈ Ioo u v) :
    HasDerivAt (greenKernelDerivS B a t)
      ((if v ≤ t then (1 : ℝ) else 0) - ∑ k : Fin 3, dualBasis B a k t * (B k).α₁) s := by
  have hfun : greenKernelDerivS B a t = fun x ↦
      (if x ≤ t then -(t - x) else 0) -
        ∑ k : Fin 3, dualBasis B a k t * (-(B k).α₁ * (a - x) - (B k).β₁) :=
    funext (greenKernelDerivS_def B a t)
  rw [hfun]
  have hsum : HasDerivAt
      (fun x ↦ ∑ k : Fin 3, dualBasis B a k t * (-(B k).α₁ * (a - x) - (B k).β₁))
      (∑ k : Fin 3, dualBasis B a k t * (B k).α₁) s := by
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun x ↦ dualBasis B a k t * (-(B k).α₁ * (a - x) - (B k).β₁))
          (dualBasis B a k t * (B k).α₁) s := fun k _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ a - x) (-1) s := (hasDerivAt_id s).const_sub a
      have hlin : HasDerivAt (fun x : ℝ ↦ -(B k).α₁ * (a - x) - (B k).β₁) (B k).α₁ s := by
        convert ((hsub.const_mul (-(B k).α₁)).sub_const (B k).β₁) using 1
        ring
      exact hlin.const_mul (dualBasis B a k t)
    simpa using HasDerivAt.fun_sum hk
  refine HasDerivAt.sub ?_ hsum
  by_cases hvt : v ≤ t
  · simp only [hvt, ↓reduceIte]
    have hlin : HasDerivAt (fun x : ℝ ↦ -(t - x)) 1 s := by
      simpa only [neg_sub] using (hasDerivAt_id' s).sub_const t
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    simp [hx.2.le.trans hvt]
  · simp only [hvt, ↓reduceIte]
    have htu : t ≤ u := by
      by_contra hlt
      exact hnot ⟨not_le.mp hlt, not_le.mp hvt⟩
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    simp [not_le.mpr (htu.trans_lt hx.1)]

/-- **Uniform `C¹` and piecewise-`C²` bounds** for `greenKernel B a t ·` (`0 ≤ a`):
there exist nonnegative constants `M₀G, M₁G, M₂G` independent of `t, s` such that for every
`t ∈ [0, a]`, `|greenKernel B a t s| ≤ M₀G`, `s ↦ greenKernel B a t s` is `M₁G`-Lipschitz on
`[0, a]`, and on every open subinterval `Ioo u v` (`u < v`, `Icc u v ⊆ Icc 0 a`) not containing
`t`, `s ↦ greenKernel B a t s` is twice differentiable with continuous second derivative and
`|gk' s| ≤ M₁G`, `|gk'' s| ≤ M₂G`. -/
public theorem exists_uniform_bounds_greenKernel (B : Fin 3 → BoundaryFunctional)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ M₀G M₁G M₂G : ℝ, 0 ≤ M₀G ∧ 0 ≤ M₁G ∧ 0 ≤ M₂G ∧
      ∀ t ∈ Icc 0 a,
        (∀ s ∈ Icc 0 a, |greenKernel B a t s| ≤ M₀G) ∧
        (∀ s₁ ∈ Icc 0 a, ∀ s₂ ∈ Icc 0 a,
          |greenKernel B a t s₁ - greenKernel B a t s₂| ≤ M₁G * |s₁ - s₂|) ∧
        (∀ u v : ℝ, u < v → Icc u v ⊆ Icc 0 a → t ∉ Ioo u v →
          ∃ gk' gk'' : ℝ → ℝ,
            (∀ s ∈ Ioo u v, HasDerivAt (fun x ↦ greenKernel B a t x) (gk' s) s) ∧
            (∀ s ∈ Ioo u v, HasDerivAt gk' (gk'' s) s) ∧
            ContinuousOn gk'' (Ioo u v) ∧
            (∀ s ∈ Ioo u v, |gk' s| ≤ M₁G) ∧
            (∀ s ∈ Ioo u v, |gk'' s| ≤ M₂G)) := by
  let K : Set (ℝ × ℝ) := Icc 0 a ×ˢ Icc 0 a
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), left_mem_Icc.mpr ha, left_mem_Icc.mpr ha⟩
  have hIcc_ne : (Icc (0 : ℝ) a).Nonempty := ⟨0, left_mem_Icc.mpr ha⟩
  obtain ⟨⟨t₀, s₀⟩, _, hmax₀⟩ :=
    hKc.exists_isMaxOn hKne (continuous_greenKernel B a).abs.continuousOn
  obtain ⟨⟨t₁, s₁⟩, _, hmax₁⟩ :=
    hKc.exists_isMaxOn hKne (continuous_greenKernelDerivS B a).abs.continuousOn
  let d2Bound : ℝ → ℝ := fun t ↦ 1 + ∑ k : Fin 3, |dualBasis B a k t| * |(B k).α₁|
  have hd2_cont : Continuous d2Bound := by
    simp only [d2Bound, Fin.sum_univ_three]
    fun_prop
  obtain ⟨t₂, _, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hd2_cont.continuousOn
  let M₀G : ℝ := |greenKernel B a t₀ s₀|
  let M₁G : ℝ := |greenKernelDerivS B a t₁ s₁|
  let M₂G : ℝ := d2Bound t₂
  have hM₀G : 0 ≤ M₀G := abs_nonneg _
  have hM₁G : 0 ≤ M₁G := abs_nonneg _
  have hM₂G : 0 ≤ M₂G := by
    dsimp [M₂G, d2Bound]
    positivity
  refine ⟨M₀G, M₁G, M₂G, hM₀G, hM₁G, hM₂G, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · intro s hs
    exact hmax₀ (mk_mem_prod ht hs)
  · intro x₁ hx₁ x₂ hx₂
    have hderiv : ∀ x ∈ Icc (0 : ℝ) a,
        HasDerivWithinAt (fun s ↦ greenKernel B a t s) (greenKernelDerivS B a t x)
          (Icc 0 a) x := fun x _ ↦ (hasDerivAt_greenKernel B a t x).hasDerivWithinAt
    have hbound : ∀ x ∈ Icc (0 : ℝ) a, ‖greenKernelDerivS B a t x‖ ≤ M₁G := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hmax₁ (mk_mem_prod ht hx)
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hbound hx₂ hx₁
  · intro u v _ hsub hnot
    let c₂ : ℝ := (if v ≤ t then (1 : ℝ) else 0) - ∑ k : Fin 3, dualBasis B a k t * (B k).α₁
    refine ⟨greenKernelDerivS B a t, fun _ ↦ c₂, ?_, ?_, continuousOn_const, ?_, ?_⟩
    · intro s _
      exact hasDerivAt_greenKernel B a t s
    · intro s hs
      exact hasDerivAt_greenKernelDerivS_of_not_mem B a t u v hnot hs
    · intro s hs
      exact hmax₁ (mk_mem_prod ht (hsub (Ioo_subset_Icc_self hs)))
    · intro s _
      have hc1 : |if v ≤ t then (1 : ℝ) else 0| ≤ 1 := by
        split_ifs <;> norm_num
      have hc2 : |c₂| ≤ 1 + ∑ k : Fin 3, |dualBasis B a k t| * |(B k).α₁| := by
        calc
          |c₂| ≤ |if v ≤ t then (1 : ℝ) else 0| +
                |∑ k : Fin 3, dualBasis B a k t * (B k).α₁| := abs_sub _ _
          _ ≤ 1 + ∑ k : Fin 3, |dualBasis B a k t * (B k).α₁| :=
                add_le_add hc1 (Finset.abs_sum_le_sum_abs _ _)
          _ = 1 + ∑ k : Fin 3, |dualBasis B a k t| * |(B k).α₁| := by
                simp only [abs_mul]
      exact hc2.trans (hmax₂ ht)

/-! ### 2. Uniform `O(h²)` Composite Trapezoidal Quadrature for `greenOp` -/

private lemma contDiffOn_Ioo_derivs {a u v : ℝ} (ha : 0 < a) (hsub : Icc u v ⊆ Icc 0 a)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) :
    (∀ x ∈ Ioo u v, HasDerivAt ψ (deriv ψ x) x) ∧
    (∀ x ∈ Ioo u v, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x) ∧
    ContinuousOn (deriv (deriv ψ)) (Ioo u v) ∧
    (∀ x ∈ Ioo u v, deriv ψ x = iteratedDerivWithin 1 ψ (Icc 0 a) x) ∧
    (∀ x ∈ Ioo u v, deriv (deriv ψ) x = iteratedDerivWithin 2 ψ (Icc 0 a) x) := by
  have hud : UniqueDiffOn ℝ (Icc 0 a) := uniqueDiffOn_Icc ha
  have hψ_open : ContDiffOn ℝ 2 ψ (Ioo u v) := hψ.mono (Ioo_subset_Icc_self.trans hsub)
  have h1 : DifferentiableOn ℝ ψ (Ioo u v) ∧ ContDiffOn ℝ 1 (deriv ψ) (Ioo u v) := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mp hψ_open
    exact ⟨h.1, h.2.2⟩
  have h2 : DifferentiableOn ℝ (deriv ψ) (Ioo u v) ∧
      ContinuousOn (deriv (deriv ψ)) (Ioo u v) := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mp h1.2
    exact ⟨h.1, h.2.2.continuousOn⟩
  refine ⟨?_, ?_, h2.2, ?_, ?_⟩
  · intro x hx
    exact (h1.1.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  · intro x hx
    exact (h2.1.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  · intro x hx
    have hnhds : Icc 0 a ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (Ioo_subset_Icc_self.trans hsub)
    have hcd1 : ContDiffAt ℝ 1 ψ x := (hψ.contDiffAt hnhds).of_le (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd1 (hsub (Ioo_subset_Icc_self hx)),
      iteratedDeriv_one]
  · intro x hx
    have hnhds : Icc 0 a ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (Ioo_subset_Icc_self.trans hsub)
    have hcd2 : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt hnhds
    rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd2 (hsub (Ioo_subset_Icc_self hx)),
      iteratedDeriv_eq_iterate]
    rfl

private lemma abs_integral_sub_compositeTrapezoidal_mul_le {a M₀g M₁g M₂g : ℝ}
    (ha : 0 < a) (hM₀g : 0 ≤ M₀g) (hM₁g : 0 ≤ M₁g) (hM₂g : 0 ≤ M₂g)
    {g : ℝ → ℝ} {S : Finset ℝ} {K : ℕ} (hcard : S.card ≤ K)
    (hg_bound : ∀ s ∈ Icc 0 a, |g s| ≤ M₀g)
    (hg_lip : ∀ s₁ ∈ Icc 0 a, ∀ s₂ ∈ Icc 0 a, |g s₁ - g s₂| ≤ M₁g * |s₁ - s₂|)
    (hg_c2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc 0 a → (∀ s ∈ S, s ∉ Ioo u v) →
      ∃ g' g'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v, HasDerivAt g (g' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt g' (g'' x) x) ∧
        ContinuousOn g'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |g' x| ≤ M₁g) ∧
        (∀ x ∈ Ioo u v, |g'' x| ≤ M₂g))
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) {M₀ψ M₁ψ M₂ψ : ℝ}
    (hM₀ψ : ∀ s ∈ Icc 0 a, |ψ s| ≤ M₀ψ)
    (hM₁ψ : ∀ s ∈ Icc 0 a, |iteratedDerivWithin 1 ψ (Icc 0 a) s| ≤ M₁ψ)
    (hM₂ψ : ∀ s ∈ Icc 0 a, |iteratedDerivWithin 2 ψ (Icc 0 a) s| ≤ M₂ψ)
    {N : ℕ} (hN : 0 < N) :
    |(∫ s in (0 : ℝ)..a, g s * ψ s) -
        compositeTrapezoidal (fun s ↦ g s * ψ s) 0 a N| ≤
      ((K : ℝ) * (M₀g + M₁g) / 4 + (M₂g + 2 * M₁g + M₀g) * a / 12) *
        (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha.le
  have hM₀ψ_nn : 0 ≤ M₀ψ := (abs_nonneg _).trans (hM₀ψ 0 h0)
  have hM₁ψ_nn : 0 ≤ M₁ψ := (abs_nonneg _).trans (hM₁ψ 0 h0)
  have hM₂ψ_nn : 0 ≤ M₂ψ := (abs_nonneg _).trans (hM₂ψ 0 h0)
  have hud : UniqueDiffOn ℝ (Icc 0 a) := uniqueDiffOn_Icc ha
  have hψ_diff : DifferentiableOn ℝ ψ (Icc 0 a) := by
    simpa only [iteratedDerivWithin_zero] using
      hψ.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) hud
  have hψ_lip : ∀ s₁ ∈ Icc 0 a, ∀ s₂ ∈ Icc 0 a, |ψ s₁ - ψ s₂| ≤ M₁ψ * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hbound : ∀ x ∈ Icc (0 : ℝ) a, ‖derivWithin ψ (Icc 0 a) x‖ ≤ M₁ψ := fun x hx ↦ by
      rw [Real.norm_eq_abs, ← iteratedDerivWithin_one]
      exact hM₁ψ x hx
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_derivWithin_le hψ_diff hbound hs₂ hs₁
  let L : ℝ := M₁g * M₀ψ + M₀g * M₁ψ
  let M₂ : ℝ := M₂g * M₀ψ + 2 * (M₁g * M₁ψ) + M₀g * M₂ψ
  have hL_nn : 0 ≤ L := by positivity
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hg_cont : ContinuousOn g (Icc 0 a) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    rcases hM₁g.eq_or_lt with h0g | hposg
    · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      have hlip := hg_lip y hy x hx
      rw [← h0g, zero_mul] at hlip
      exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hlip) hε
    · refine ⟨ε / M₁g, div_pos hε hposg, fun y hy hxy ↦ ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc
        |g y - g x| ≤ M₁g * |y - x| := hg_lip y hy x hx
        _ < M₁g * (ε / M₁g) := mul_lt_mul_of_pos_left hxy hposg
        _ = ε := mul_div_cancel₀ ε hposg.ne'
  have hf_cont : ContinuousOn (fun s ↦ g s * ψ s) (Icc 0 a) := hg_cont.mul hψ.continuousOn
  have hf_lip : ∀ s₁ ∈ Icc 0 a, ∀ s₂ ∈ Icc 0 a,
      |g s₁ * ψ s₁ - g s₂ * ψ s₂| ≤ L * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
    calc
      |g s₁ * ψ s₁ - g s₂ * ψ s₂|
          = |(g s₁ - g s₂) * ψ s₁ + g s₂ * (ψ s₁ - ψ s₂)| := by ring_nf
      _ ≤ |(g s₁ - g s₂) * ψ s₁| + |g s₂ * (ψ s₁ - ψ s₂)| := abs_add_le _ _
      _ = |g s₁ - g s₂| * |ψ s₁| + |g s₂| * |ψ s₁ - ψ s₂| := by rw [abs_mul, abs_mul]
      _ ≤ (M₁g * |s₁ - s₂|) * M₀ψ + M₀g * (M₁ψ * |s₁ - s₂|) :=
            add_le_add (mul_le_mul (hg_lip s₁ hs₁ s₂ hs₂) (hM₀ψ s₁ hs₁) (abs_nonneg _)
              (by positivity))
              (mul_le_mul (hg_bound s₂ hs₂) (hψ_lip s₁ hs₁ s₂ hs₂) (abs_nonneg _) hM₀g)
      _ = L * |s₁ - s₂| := by dsimp [L]; ring
  have hf_c2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc 0 a → (∀ s ∈ S, s ∉ Ioo u v) →
      ∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v, HasDerivAt (fun s ↦ g s * ψ s) (f' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
        ContinuousOn f'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |f'' x| ≤ M₂) := by
    intro u v huv hsub hdisj
    obtain ⟨g', g'', hg', hg'', hg''_cont, hg'_b, hg''_b⟩ := hg_c2 u v huv hsub hdisj
    obtain ⟨hψ1, hψ2, hψ2_cont, hd1_eq, hd2_eq⟩ := contDiffOn_Ioo_derivs ha hsub hψ
    let f' : ℝ → ℝ := fun x ↦ g' x * ψ x + g x * deriv ψ x
    let f'' : ℝ → ℝ := fun x ↦ g'' x * ψ x + 2 * (g' x * deriv ψ x) + g x * deriv (deriv ψ) x
    refine ⟨f', f'', ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact (hg' x hx).mul (hψ1 x hx)
    · intro x hx
      have hterm1 : HasDerivAt (fun y ↦ g' y * ψ y) (g'' x * ψ x + g' x * deriv ψ x) x :=
        (hg'' x hx).mul (hψ1 x hx)
      have hterm2 : HasDerivAt (fun y ↦ g y * deriv ψ y)
          (g' x * deriv ψ x + g x * deriv (deriv ψ) x) x :=
        (hg' x hx).mul (hψ2 x hx)
      convert hterm1.add hterm2 using 1
      dsimp [f'']
      ring
    · have hg_ioo : ContinuousOn g (Ioo u v) := fun x hx ↦
        (hg' x hx).continuousAt.continuousWithinAt
      have hg'_ioo : ContinuousOn g' (Ioo u v) := fun x hx ↦
        (hg'' x hx).continuousAt.continuousWithinAt
      have hψ_ioo : ContinuousOn ψ (Ioo u v) := fun x hx ↦
        (hψ1 x hx).continuousAt.continuousWithinAt
      have hψ'_ioo : ContinuousOn (deriv ψ) (Ioo u v) := fun x hx ↦
        (hψ2 x hx).continuousAt.continuousWithinAt
      exact ((hg''_cont.mul hψ_ioo).add (continuousOn_const.mul (hg'_ioo.mul hψ'_ioo))).add
        (hg_ioo.mul hψ2_cont)
    · intro x hx
      have hx_icc : x ∈ Icc 0 a := hsub (Ioo_subset_Icc_self hx)
      have hgx : |g x| ≤ M₀g := hg_bound x hx_icc
      have hg'x : |g' x| ≤ M₁g := hg'_b x hx
      have hg''x : |g'' x| ≤ M₂g := hg''_b x hx
      have hψx : |ψ x| ≤ M₀ψ := hM₀ψ x hx_icc
      have hψ'x : |deriv ψ x| ≤ M₁ψ := by rw [hd1_eq x hx]; exact hM₁ψ x hx_icc
      have hψ''x : |deriv (deriv ψ) x| ≤ M₂ψ := by rw [hd2_eq x hx]; exact hM₂ψ x hx_icc
      calc
        |f'' x|
            ≤ |g'' x * ψ x + 2 * (g' x * deriv ψ x)| + |g x * deriv (deriv ψ) x| :=
              abs_add_le _ _
        _ ≤ |g'' x * ψ x| + |2 * (g' x * deriv ψ x)| + |g x * deriv (deriv ψ) x| := by
              gcongr; exact abs_add_le _ _
        _ = |g'' x| * |ψ x| + 2 * (|g' x| * |deriv ψ x|) + |g x| * |deriv (deriv ψ) x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ M₂g * M₀ψ + 2 * (M₁g * M₁ψ) + M₀g * M₂ψ := by
              gcongr
  have hpiece := Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2
    ha.le hN hL_nn hM₂_nn hf_cont hf_lip hf_c2
  rw [sub_zero] at hpiece
  have hL_le : L ≤ (M₀g + M₁g) * (M₀ψ + M₁ψ + M₂ψ) := by
    dsimp [L]
    nlinarith
  have hM₂_le : M₂ ≤ (M₂g + 2 * M₁g + M₀g) * (M₀ψ + M₁ψ + M₂ψ) := by
    dsimp [M₂]
    nlinarith
  have hS_le : (S.card : ℝ) ≤ K := Nat.cast_le.mpr hcard
  have hcoeff : (S.card : ℝ) * L / 4 + M₂ * a / 12 ≤
      ((K : ℝ) * (M₀g + M₁g) / 4 + (M₂g + 2 * M₁g + M₀g) * a / 12) * (M₀ψ + M₁ψ + M₂ψ) := by
    have h1 : (S.card : ℝ) * L / 4 ≤ (K : ℝ) * ((M₀g + M₁g) * (M₀ψ + M₁ψ + M₂ψ)) / 4 := by
      have hk1 : (S.card : ℝ) * L ≤ (K : ℝ) * ((M₀g + M₁g) * (M₀ψ + M₁ψ + M₂ψ)) :=
        mul_le_mul hS_le hL_le hL_nn (Nat.cast_nonneg K)
      linarith
    have h2 : M₂ * a / 12 ≤ (M₂g + 2 * M₁g + M₀g) * (M₀ψ + M₁ψ + M₂ψ) * a / 12 := by
      have ha1 : M₂ * a ≤ (M₂g + 2 * M₁g + M₀g) * (M₀ψ + M₁ψ + M₂ψ) * a :=
        mul_le_mul_of_nonneg_right hM₂_le ha.le
      linarith
    linarith
  exact hpiece.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

private lemma exists_sup_bounds_contDiffOn {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) :
    ∃ M₀ψ M₁ψ M₂ψ : ℝ,
      (∀ s ∈ Icc 0 a, |ψ s| ≤ M₀ψ) ∧
      (∀ s ∈ Icc 0 a, |iteratedDerivWithin 1 ψ (Icc 0 a) s| ≤ M₁ψ) ∧
      (∀ s ∈ Icc 0 a, |iteratedDerivWithin 2 ψ (Icc 0 a) s| ≤ M₂ψ) := by
  have hud : UniqueDiffOn ℝ (Icc 0 a) := uniqueDiffOn_Icc ha
  have hne : (Icc (0 : ℝ) a).Nonempty := ⟨0, left_mem_Icc.mpr ha.le⟩
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn hne hψ.continuousOn.abs
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (hψ.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hud).abs
  obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn hne
    (hψ.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hud).abs
  exact ⟨|ψ s₀|, |iteratedDerivWithin 1 ψ (Icc 0 a) s₁|,
    |iteratedDerivWithin 2 ψ (Icc 0 a) s₂|, hs₀, hs₁, hs₂⟩

/-- **Uniform `O(h²)` composite trapezoidal quadrature for `greenOp B a ψ`**:
for `0 < a`, there exists a constant `C ≥ 0` depending only on `B` and `a` such that for all
`N > 0`, `t ∈ [0, a]`, and `ψ ∈ C²([0, a])` with `|ψ| ≤ M₀ψ`, `|ψ'| ≤ M₁ψ`, `|ψ''| ≤ M₂ψ` on
`[0, a]`,
`|greenOp B a ψ t - compositeTrapezoidal (fun s ↦ greenKernel B a t s * ψ s) 0 a N| ≤
  C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2`. -/
public theorem exists_const_greenOp_sub_compositeTrapezoidal_le (B : Fin 3 → BoundaryFunctional)
    {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ t ∈ Icc 0 a, ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 2 ψ (Icc 0 a) →
      ∀ M₀ψ M₁ψ M₂ψ : ℝ,
        (∀ s ∈ Icc 0 a, |ψ s| ≤ M₀ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 1 ψ (Icc 0 a) s| ≤ M₁ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 2 ψ (Icc 0 a) s| ≤ M₂ψ) →
        |greenOp B a ψ t -
            compositeTrapezoidal (fun s ↦ greenKernel B a t s * ψ s) 0 a N| ≤
          C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2 := by
  obtain ⟨M₀G, M₁G, M₂G, hM₀G, hM₁G, hM₂G, hker⟩ :=
    exists_uniform_bounds_greenKernel B ha.le
  let C : ℝ := (1 : ℕ) * (M₀G + M₁G) / 4 + (M₂G + 2 * M₁G + M₀G) * a / 12
  refine ⟨C, by positivity, ?_⟩
  intro N hN t ht ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ
  obtain ⟨hg_bound, hg_lip, hg_c2⟩ := hker t ht
  rw [greenOp_def]
  exact abs_integral_sub_compositeTrapezoidal_mul_le ha hM₀G hM₁G hM₂G
    (S := {t}) (K := 1) (by simp) hg_bound hg_lip
    (fun u v huv hsub hdisj ↦ hg_c2 u v huv hsub (hdisj t (Finset.mem_singleton_self t)))
    hψ hM₀ψ hM₁ψ hM₂ψ hN

/-- Fixed-`ψ` specialization of `exists_const_greenOp_sub_compositeTrapezoidal_le`: for `0 < a`
and `ψ ∈ C²([0, a])`, there exists `C ≥ 0` independent of `N` and `t ∈ [0, a]` such that
`|greenOp B a ψ t - compositeTrapezoidal (fun s ↦ greenKernel B a t s * ψ s) 0 a N| ≤
  C * (a / N) ^ 2`. -/
public theorem exists_const_greenOp_sub_compositeTrapezoidal_of_contDiffOn
    (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ t ∈ Icc 0 a,
      |greenOp B a ψ t -
          compositeTrapezoidal (fun s ↦ greenKernel B a t s * ψ s) 0 a N| ≤
        C * (a / N) ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_const_greenOp_sub_compositeTrapezoidal_le B ha
  obtain ⟨M₀ψ, M₁ψ, M₂ψ, hM₀ψ, hM₁ψ, hM₂ψ⟩ := exists_sup_bounds_contDiffOn ha hψ
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha.le
  have hsum_nn : 0 ≤ M₀ψ + M₁ψ + M₂ψ := by
    have h0' : 0 ≤ M₀ψ := (abs_nonneg _).trans (hM₀ψ 0 h0)
    have h1' : 0 ≤ M₁ψ := (abs_nonneg _).trans (hM₁ψ 0 h0)
    have h2' : 0 ≤ M₂ψ := (abs_nonneg _).trans (hM₂ψ 0 h0)
    linarith
  refine ⟨C₀ * (M₀ψ + M₁ψ + M₂ψ), mul_nonneg hC₀ hsum_nn, ?_⟩
  intro N hN t ht
  simpa only [mul_assoc] using hbound hN t ht ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ

/-! ### 3. Uniform `O(h²)` Composite Trapezoidal Quadrature for `|greenKernel|` -/

private noncomputable def quadRoots (A B C : ℝ) : Finset ℝ :=
  (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
    Polynomial.C C).roots.toFinset

private lemma card_quadRoots_le_two (A B C : ℝ) : (quadRoots A B C).card ≤ 2 := by
  let p : Polynomial ℝ :=
    Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  have hp_deg : p.natDegree ≤ 2 := by
    dsimp [p]
    have h1 : (Polynomial.C A * Polynomial.X ^ 2).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp
    have h2 : (Polynomial.C B * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp
    have h12 :
        (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h1 (h2.trans (by norm_num)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h12 (by simp))
  exact (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hp_deg)

private lemma quad_eq_or_pos_or_neg_of_disjoint_quadRoots {A B C u v : ℝ} (huv : u < v)
    (hdisj : ∀ s ∈ quadRoots A B C, s ∉ Ioo u v) :
    (∀ s ∈ Ioo u v, A * s ^ 2 + B * s + C = 0) ∨
      (∀ s ∈ Ioo u v, 0 < A * s ^ 2 + B * s + C) ∨
      (∀ s ∈ Ioo u v, A * s ^ 2 + B * s + C < 0) := by
  let p : Polynomial ℝ :=
    Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  let f : ℝ → ℝ := fun s ↦ A * s ^ 2 + B * s + C
  have heval : ∀ s : ℝ, p.eval s = f s := fun s ↦ by
    simp [p, f]
  by_cases hp : p = 0
  · refine Or.inl fun s _ ↦ ?_
    change f s = 0
    rw [← heval s, hp, Polynomial.eval_zero]
  · have hne : ∀ s ∈ Ioo u v, f s ≠ 0 := by
      intro s hs hzero
      have hroot : s ∈ p.roots :=
        (Polynomial.mem_roots hp).mpr (by rw [Polynomial.IsRoot, heval, hzero])
      exact hdisj s (Multiset.mem_toFinset.mpr hroot) hs
    have hf_cont : Continuous f := by
      dsimp [f]; fun_prop
    let m : ℝ := (u + v) / 2
    have hm_mem : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    rcases lt_or_gt_of_ne (hne m hm_mem) with hm_neg | hm_pos
    · refine Or.inr (Or.inr fun s hs ↦ ?_)
      by_contra hnot
      have hs_pos : 0 < f s := lt_of_le_of_ne (not_lt.mp hnot) (hne s hs).symm
      rcases lt_trichotomy m s with hms | hms_eq | hsm
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hms.le hf_cont.continuousOn
          ⟨hm_neg, hs_pos⟩
        exact hne x ⟨hm_mem.1.trans hx.1, hx.2.trans hs.2⟩ hx0
      · exact hne m hm_mem (by rw [hms_eq] at hm_neg; linarith)
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hsm.le hf_cont.continuousOn
          ⟨hm_neg, hs_pos⟩
        exact hne x ⟨hs.1.trans hx.1, hx.2.trans hm_mem.2⟩ hx0
    · refine Or.inr (Or.inl fun s hs ↦ ?_)
      by_contra hnot
      have hs_neg : f s < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hne s hs)
      rcases lt_trichotomy m s with hms | hms_eq | hsm
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hms.le hf_cont.continuousOn
          ⟨hs_neg, hm_pos⟩
        exact hne x ⟨hm_mem.1.trans hx.1, hx.2.trans hs.2⟩ hx0
      · exact hne m hm_mem (by rw [hms_eq] at hm_pos; linarith)
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hsm.le hf_cont.continuousOn
          ⟨hs_neg, hm_pos⟩
        exact hne x ⟨hs.1.trans hx.1, hx.2.trans hm_mem.2⟩ hx0

private lemma greenKernel_eq_quad_of_lt (B : Fin 3 → BoundaryFunctional) (a t s : ℝ)
    (hs : t < s) :
    greenKernel B a t s =
      (-∑ k : Fin 3, dualBasis B a k t * ((B k).α₁ / 2)) * s ^ 2 +
        (∑ k : Fin 3, dualBasis B a k t * ((B k).α₁ * a + (B k).β₁)) * s +
        (-∑ k : Fin 3, dualBasis B a k t *
          ((B k).α₁ * (a ^ 2 / 2) + (B k).β₁ * a + (B k).γ₁)) := by
  rw [greenKernel_def]
  simp only [not_le.mpr hs, ↓reduceIte, rightResidual_def, Fin.sum_univ_three]
  ring

private lemma greenKernel_eq_quad_of_le (B : Fin 3 → BoundaryFunctional) (a t s : ℝ)
    (hs : s ≤ t) :
    greenKernel B a t s =
      (1 / 2 + -∑ k : Fin 3, dualBasis B a k t * ((B k).α₁ / 2)) * s ^ 2 +
        (-t + ∑ k : Fin 3, dualBasis B a k t * ((B k).α₁ * a + (B k).β₁)) * s +
        (t ^ 2 / 2 + -∑ k : Fin 3, dualBasis B a k t *
          ((B k).α₁ * (a ^ 2 / 2) + (B k).β₁ * a + (B k).γ₁)) := by
  rw [greenKernel_def]
  simp only [hs, ↓reduceIte, rightResidual_def, Fin.sum_univ_three]
  ring

private lemma abs_c2_on_Ioo_of_quad_trichotomy {g gk' gk'' : ℝ → ℝ} {u v M₁g M₂g : ℝ}
    (hM₁g : 0 ≤ M₁g) (hM₂g : 0 ≤ M₂g)
    (hg' : ∀ x ∈ Ioo u v, HasDerivAt g (gk' x) x)
    (hg'' : ∀ x ∈ Ioo u v, HasDerivAt gk' (gk'' x) x)
    (hcont : ContinuousOn gk'' (Ioo u v))
    (hb1 : ∀ x ∈ Ioo u v, |gk' x| ≤ M₁g)
    (hb2 : ∀ x ∈ Ioo u v, |gk'' x| ≤ M₂g)
    (htri : (∀ x ∈ Ioo u v, g x = 0) ∨ (∀ x ∈ Ioo u v, 0 < g x) ∨ (∀ x ∈ Ioo u v, g x < 0)) :
    ∃ f' f'' : ℝ → ℝ,
      (∀ x ∈ Ioo u v, HasDerivAt (fun s ↦ |g s|) (f' x) x) ∧
      (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
      ContinuousOn f'' (Ioo u v) ∧
      (∀ x ∈ Ioo u v, |f' x| ≤ M₁g) ∧
      (∀ x ∈ Ioo u v, |f'' x| ≤ M₂g) := by
  rcases htri with hzero | hpos | hneg
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, continuousOn_const, ?_, ?_⟩
    · intro x hx
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hzero y hy, abs_zero]
    · intro x _
      exact hasDerivAt_const x (0 : ℝ)
    · intro _ _
      simpa [abs_zero] using hM₁g
    · intro _ _
      simpa [abs_zero] using hM₂g
  · refine ⟨gk', gk'', ?_, hg'', hcont, hb1, hb2⟩
    intro x hx
    refine (hg' x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact abs_of_pos (hpos y hy)
  · refine ⟨fun x ↦ -gk' x, fun x ↦ -gk'' x, ?_, ?_, hcont.neg, ?_, ?_⟩
    · intro x hx
      refine (hg' x hx).neg.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact abs_of_neg (hneg y hy)
    · intro x hx
      exact (hg'' x hx).neg
    · intro x hx
      simpa [abs_neg] using hb1 x hx
    · intro x hx
      simpa [abs_neg] using hb2 x hx

/-- **Uniform `O(h²)` composite trapezoidal quadrature for `∫ 0..a, |greenKernel B a t s| * ψ s`**:
for `0 < a`, there exists `C ≥ 0` depending only on `B` and `a` such that for all `N > 0`,
`t ∈ [0, a]`, and `ψ ∈ C²([0, a])` bounded with its first two derivatives by `M₀ψ, M₁ψ, M₂ψ`,
`|(∫ s in 0..a, |greenKernel B a t s| * ψ s) -
    compositeTrapezoidal (fun s ↦ |greenKernel B a t s| * ψ s) 0 a N| ≤
  C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2`. -/
public theorem exists_const_absGreen_mul_sub_compositeTrapezoidal_le
    (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ t ∈ Icc 0 a, ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 2 ψ (Icc 0 a) →
      ∀ M₀ψ M₁ψ M₂ψ : ℝ,
        (∀ s ∈ Icc 0 a, |ψ s| ≤ M₀ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 1 ψ (Icc 0 a) s| ≤ M₁ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 2 ψ (Icc 0 a) s| ≤ M₂ψ) →
        |(∫ s in (0 : ℝ)..a, |greenKernel B a t s| * ψ s) -
            compositeTrapezoidal (fun s ↦ |greenKernel B a t s| * ψ s) 0 a N| ≤
          C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2 := by
  obtain ⟨M₀G, M₁G, M₂G, hM₀G, hM₁G, hM₂G, hker⟩ :=
    exists_uniform_bounds_greenKernel B ha.le
  let C : ℝ := (5 : ℕ) * (M₀G + M₁G) / 4 + (M₂G + 2 * M₁G + M₀G) * a / 12
  refine ⟨C, by positivity, ?_⟩
  intro N hN t ht ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ
  obtain ⟨hg_bound, hg_lip, hg_c2⟩ := hker t ht
  let AR : ℝ := -∑ k : Fin 3, dualBasis B a k t * ((B k).α₁ / 2)
  let BR : ℝ := ∑ k : Fin 3, dualBasis B a k t * ((B k).α₁ * a + (B k).β₁)
  let CR : ℝ := -∑ k : Fin 3, dualBasis B a k t *
    ((B k).α₁ * (a ^ 2 / 2) + (B k).β₁ * a + (B k).γ₁)
  let AL : ℝ := 1 / 2 + AR
  let BL : ℝ := -t + BR
  let CL : ℝ := t ^ 2 / 2 + CR
  let S : Finset ℝ := insert t (quadRoots AL BL CL ∪ quadRoots AR BR CR)
  have hS_card : S.card ≤ 5 := by
    have hu : (quadRoots AL BL CL ∪ quadRoots AR BR CR).card ≤ 4 :=
      (Finset.card_union_le _ _).trans (add_le_add (card_quadRoots_le_two _ _ _)
        (card_quadRoots_le_two _ _ _))
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hu)
  have habs_bound : ∀ s ∈ Icc 0 a, |(|greenKernel B a t s|)| ≤ M₀G := fun s hs ↦ by
    simpa only [abs_abs] using hg_bound s hs
  have habs_lip : ∀ s₁ ∈ Icc 0 a, ∀ s₂ ∈ Icc 0 a,
      |(|greenKernel B a t s₁|) - (|greenKernel B a t s₂|)| ≤ M₁G * |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ ↦
      (abs_abs_sub_abs_le_abs_sub _ _).trans (hg_lip s₁ hs₁ s₂ hs₂)
  have habs_c2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc 0 a → (∀ s ∈ S, s ∉ Ioo u v) →
      ∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v, HasDerivAt (fun s ↦ |greenKernel B a t s|) (f' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
        ContinuousOn f'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |f' x| ≤ M₁G) ∧
        (∀ x ∈ Ioo u v, |f'' x| ≤ M₂G) := by
    intro u v huv hsub hdisj
    have hnot_t : t ∉ Ioo u v := hdisj t (Finset.mem_insert_self _ _)
    obtain ⟨gk', gk'', hgk', hgk'', hgk''_cont, hgk'b, hgk''b⟩ := hg_c2 u v huv hsub hnot_t
    by_cases hvt : v ≤ t
    · have hdisjL : ∀ s ∈ quadRoots AL BL CL, s ∉ Ioo u v := fun s hs ↦
        hdisj s (Finset.mem_insert_of_mem (Finset.mem_union_left _ hs))
      have htri := quad_eq_or_pos_or_neg_of_disjoint_quadRoots huv hdisjL
      have htri' : (∀ x ∈ Ioo u v, greenKernel B a t x = 0) ∨
          (∀ x ∈ Ioo u v, 0 < greenKernel B a t x) ∨
          (∀ x ∈ Ioo u v, greenKernel B a t x < 0) := by
        have hrew : ∀ x ∈ Ioo u v, greenKernel B a t x = AL * x ^ 2 + BL * x + CL :=
          fun x hx ↦ greenKernel_eq_quad_of_le B a t x (hx.2.le.trans hvt)
        rcases htri with h0 | hp | hn
        · exact Or.inl fun x hx ↦ by rw [hrew x hx]; exact h0 x hx
        · exact Or.inr (Or.inl fun x hx ↦ by rw [hrew x hx]; exact hp x hx)
        · exact Or.inr (Or.inr fun x hx ↦ by rw [hrew x hx]; exact hn x hx)
      exact abs_c2_on_Ioo_of_quad_trichotomy hM₁G hM₂G hgk' hgk'' hgk''_cont hgk'b hgk''b htri'
    · have htu : t ≤ u := by
        by_contra hlt
        exact hnot_t ⟨not_le.mp hlt, not_le.mp hvt⟩
      have hdisjR : ∀ s ∈ quadRoots AR BR CR, s ∉ Ioo u v := fun s hs ↦
        hdisj s (Finset.mem_insert_of_mem (Finset.mem_union_right _ hs))
      have htri := quad_eq_or_pos_or_neg_of_disjoint_quadRoots huv hdisjR
      have htri' : (∀ x ∈ Ioo u v, greenKernel B a t x = 0) ∨
          (∀ x ∈ Ioo u v, 0 < greenKernel B a t x) ∨
          (∀ x ∈ Ioo u v, greenKernel B a t x < 0) := by
        have hrew : ∀ x ∈ Ioo u v, greenKernel B a t x = AR * x ^ 2 + BR * x + CR :=
          fun x hx ↦ greenKernel_eq_quad_of_lt B a t x (htu.trans_lt hx.1)
        rcases htri with h0 | hp | hn
        · exact Or.inl fun x hx ↦ by rw [hrew x hx]; exact h0 x hx
        · exact Or.inr (Or.inl fun x hx ↦ by rw [hrew x hx]; exact hp x hx)
        · exact Or.inr (Or.inr fun x hx ↦ by rw [hrew x hx]; exact hn x hx)
      exact abs_c2_on_Ioo_of_quad_trichotomy hM₁G hM₂G hgk' hgk'' hgk''_cont hgk'b hgk''b htri'
  exact abs_integral_sub_compositeTrapezoidal_mul_le ha hM₀G hM₁G hM₂G hS_card
    habs_bound habs_lip habs_c2 hψ hM₀ψ hM₁ψ hM₂ψ hN

/-- **Uniform `O(h²)` composite trapezoidal quadrature for `greenL1Norm B a t`**:
for `0 < a`, there exists `C ≥ 0` independent of `N` and `t ∈ [0, a]` such that
`|greenL1Norm B a t - compositeTrapezoidal (fun s ↦ |greenKernel B a t s|) 0 a N| ≤
  C * (a / N) ^ 2`. -/
public theorem exists_const_greenL1Norm_sub_compositeTrapezoidal_le
    (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ t ∈ Icc 0 a,
      |greenL1Norm B a t -
          compositeTrapezoidal (fun s ↦ |greenKernel B a t s|) 0 a N| ≤
        C * (a / N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_const_absGreen_mul_sub_compositeTrapezoidal_le B ha
  refine ⟨C, hC, fun {N} hN t ht ↦ ?_⟩
  have h1 : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 a) := contDiffOn_const
  have hb0 : ∀ s ∈ Icc (0 : ℝ) a, |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
  have hb1 :
      ∀ s ∈ Icc (0 : ℝ) a, |iteratedDerivWithin 1 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 a) s| ≤ 0 :=
    fun _ _ ↦ by simp [iteratedDerivWithin_const]
  have hb2 :
      ∀ s ∈ Icc (0 : ℝ) a, |iteratedDerivWithin 2 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 a) s| ≤ 0 :=
    fun _ _ ↦ by simp [iteratedDerivWithin_const]
  have hspec := hbound hN t ht (fun _ ↦ (1 : ℝ)) h1 1 0 0 hb0 hb1 hb2
  simpa only [mul_one, add_zero, ← greenL1Norm_def] using hspec

/-- **Uniform `O(h²)` upper bound for `compositeTrapezoidal (|greenKernel B a t ·|) 0 a N` in
terms of `greenL1Bound B a`**: for `0 < a`, there exists `C ≥ 0` independent of `N` and
`t ∈ [0, a]` such that
`compositeTrapezoidal (fun s ↦ |greenKernel B a t s|) 0 a N ≤ greenL1Bound B a + C * (a / N) ^ 2`.
-/
public theorem exists_const_compositeTrapezoidal_abs_greenKernel_le
    (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ t ∈ Icc 0 a,
      compositeTrapezoidal (fun s ↦ |greenKernel B a t s|) 0 a N ≤
        greenL1Bound B a + C * (a / N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_const_greenL1Norm_sub_compositeTrapezoidal_le B ha
  refine ⟨C, hC, fun {N} hN t ht ↦ ?_⟩
  have h1 : -(C * (a / N) ^ 2) ≤
      greenL1Norm B a t - compositeTrapezoidal (fun s ↦ |greenKernel B a t s|) 0 a N :=
    (abs_le.mp (hbound hN t ht)).1
  have h2 : greenL1Norm B a t ≤ greenL1Bound B a := greenL1Norm_le_greenL1Bound B ht
  linarith

/-! ### 4. Concrete Example: `mixedDirichletNeumannBC` on `[0, 1]` -/

private lemma collocationMatrix_mixedDirichletNeumannBC_inv :
    (collocationMatrix mixedDirichletNeumannBC 1)⁻¹ =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => 1
        | 1, 1 => 1
        | 2, 1 => -1
        | 2, 2 => 1
        | _, _ => 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [collocationMatrix_apply, evalOn_quadBasis_zero, evalOn_quadBasis_one,
      evalOn_quadBasis_two, mixedDirichletNeumannBC_def]

/-- Explicit closed form of `greenKernel mixedDirichletNeumannBC 1 t s` on `ℝ`:
`(if s ≤ t then (t - s) ^ 2 / 2 else 0) - (t ^ 2 / 2) * (1 - s)`. -/
public theorem greenKernel_mixedDirichletNeumannBC (t s : ℝ) :
    greenKernel mixedDirichletNeumannBC 1 t s =
      (if s ≤ t then (t - s) ^ 2 / 2 else 0) - (t ^ 2 / 2) * (1 - s) := by
  rw [greenKernel_def, Fin.sum_univ_three]
  have hd0 : dualBasis mixedDirichletNeumannBC 1 0 t = 1 := by
    rw [dualBasis_eq, collocationMatrix_mixedDirichletNeumannBC_inv]; simp
  have hd1 : dualBasis mixedDirichletNeumannBC 1 1 t = t - t ^ 2 / 2 := by
    rw [dualBasis_eq, collocationMatrix_mixedDirichletNeumannBC_inv]; simp; ring
  have hd2 : dualBasis mixedDirichletNeumannBC 1 2 t = t ^ 2 / 2 := by
    rw [dualBasis_eq, collocationMatrix_mixedDirichletNeumannBC_inv]; simp
  have hr0 : rightResidual (mixedDirichletNeumannBC 0) 1 s = 0 := by
    simp [rightResidual_def, mixedDirichletNeumannBC_def]
  have hr1 : rightResidual (mixedDirichletNeumannBC 1) 1 s = 0 := by
    simp [rightResidual_def, mixedDirichletNeumannBC_def]
  have hr2 : rightResidual (mixedDirichletNeumannBC 2) 1 s = 1 - s := by
    simp [rightResidual_def, mixedDirichletNeumannBC_def]
  rw [hd0, hd1, hd2, hr0, hr1, hr2]
  ring

private lemma greenKernel_mixedDirichletNeumannBC_nonpos {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : greenKernel mixedDirichletNeumannBC 1 t s ≤ 0 := by
  rw [greenKernel_mixedDirichletNeumannBC]
  split_ifs with hst
  · have hfac : (t - s) ^ 2 / 2 - (t ^ 2 / 2) * (1 - s) = s * (s - t * (2 - t)) / 2 := by ring
    rw [hfac]
    have h2t : t ≤ t * (2 - t) := by
      nlinarith [ht.1, ht.2]
    have hneg : s - t * (2 - t) ≤ 0 := sub_nonpos.mpr (hst.trans h2t)
    have hmul : s * (s - t * (2 - t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 hneg
    linarith
  · have hnn : 0 ≤ (t ^ 2 / 2) * (1 - s) :=
      mul_nonneg (div_nonneg (sq_nonneg t) zero_le_two) (sub_nonneg.mpr hs.2)
    linarith

/-- Exact closed form of `greenL1Norm mixedDirichletNeumannBC 1 t` for `t ∈ [0, 1]`:
`t ^ 2 / 4 - t ^ 3 / 6`. -/
public theorem greenL1Norm_mixedDirichletNeumannBC {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    greenL1Norm mixedDirichletNeumannBC 1 t = t ^ 2 / 4 - t ^ 3 / 6 := by
  rw [greenL1Norm_def]
  have hcongr : ∫ s in (0 : ℝ)..1, |greenKernel mixedDirichletNeumannBC 1 t s| =
      ∫ s in (0 : ℝ)..1, (-greenKernel mixedDirichletNeumannBC 1 t s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact abs_of_nonpos (greenKernel_mixedDirichletNeumannBC_nonpos ht hs)
  have hneg : ∫ s in (0 : ℝ)..1, (-greenKernel mixedDirichletNeumannBC 1 t s) =
      -greenOp mixedDirichletNeumannBC 1 (fun _ ↦ 1) t := by
    rw [intervalIntegral.integral_neg, greenOp_def]
    simp only [mul_one]
  rw [hcongr, hneg, greenOp_mixedDirichletNeumannBC_const_one ht]
  ring

/-- Exact `L¹` Green's bound `greenL1Bound mixedDirichletNeumannBC 1 = 1 / 12` (attained at
`t = 1`). -/
public theorem greenL1Bound_mixedDirichletNeumannBC :
    greenL1Bound mixedDirichletNeumannBC 1 = 1 / 12 := by
  have hmax : ∀ t ∈ Icc (0 : ℝ) 1, greenL1Norm mixedDirichletNeumannBC 1 t ≤ 1 / 12 :=
    fun t ht ↦ by
      rw [greenL1Norm_mixedDirichletNeumannBC ht]
      have hdiff : 1 / 12 - (t ^ 2 / 4 - t ^ 3 / 6) = (1 - t) ^ 2 * (1 + 2 * t) / 12 := by ring
      have hnn : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) / 12 := by
        have h1 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 1 + 2 * t := by linarith [ht.1]
        positivity
      linarith
  have h1 : greenL1Norm mixedDirichletNeumannBC 1 1 = 1 / 12 := by
    rw [greenL1Norm_mixedDirichletNeumannBC (right_mem_Icc.mpr zero_le_one)]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [greenL1Bound_def]
    refine csSup_le ⟨1 / 12, 1, right_mem_Icc.mpr zero_le_one, h1⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hmax t ht
  · rw [← h1]
    exact greenL1Norm_le_greenL1Bound mixedDirichletNeumannBC (right_mem_Icc.mpr zero_le_one)

/-- Explicit composite trapezoidal bound for `mixedDirichletNeumannBC` on `[0, 1]`: for every
`N > 0` and `t ∈ [0, 1]`,
`compositeTrapezoidal (fun s ↦ |greenKernel mixedDirichletNeumannBC 1 t s|) 0 1 N ≤`
`  1 / 12 + 5 / (24 * N ^ 2)`. -/
public theorem compositeTrapezoidal_mixedDirichletNeumannBC_abs_greenKernel_le
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    compositeTrapezoidal (fun s ↦ |greenKernel mixedDirichletNeumannBC 1 t s|) 0 1 N ≤
      1 / 12 + 5 / (24 * (N : ℝ) ^ 2) := by
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ |greenKernel mixedDirichletNeumannBC 1 t x|)
        (-greenKernelDerivS mixedDirichletNeumannBC 1 t s) (Icc 0 1) s := fun s hs ↦ by
    have hpt : HasDerivWithinAt (fun x ↦ -greenKernel mixedDirichletNeumannBC 1 t x)
        (-greenKernelDerivS mixedDirichletNeumannBC 1 t s) (Icc 0 1) s :=
      (hasDerivAt_greenKernel mixedDirichletNeumannBC 1 t s).neg.hasDerivWithinAt
    exact hpt.congr (fun x hx ↦ abs_of_nonpos (greenKernel_mixedDirichletNeumannBC_nonpos ht hx))
      (abs_of_nonpos (greenKernel_mixedDirichletNeumannBC_nonpos ht hs))
  have hd_eq : ∀ s : ℝ,
      greenKernelDerivS mixedDirichletNeumannBC 1 t s =
        (if s ≤ t then -(t - s) else 0) + t ^ 2 / 2 := by
    intro s
    rw [greenKernelDerivS_def, Fin.sum_univ_three]
    have hd2 : dualBasis mixedDirichletNeumannBC 1 2 t = t ^ 2 / 2 := by
      rw [dualBasis_eq, collocationMatrix_mixedDirichletNeumannBC_inv]; simp
    rw [hd2]
    simp only [mixedDirichletNeumannBC_def, BoundaryFunctional.atZero_α₁,
      BoundaryFunctional.atZero_β₁, BoundaryFunctional.atRight_α₁, BoundaryFunctional.atRight_β₁,
      zero_mul, neg_zero, sub_zero, mul_zero, add_zero]
    ring
  have hd_bound : ∀ s ∈ Icc (0 : ℝ) 1, |-greenKernelDerivS mixedDirichletNeumannBC 1 t s| ≤ 1 / 2 :=
    fun s hs ↦ by
      rw [abs_neg, hd_eq s]
      split_ifs with hst
      · rw [abs_le]
        constructor
        · have hsq : 0 ≤ (1 - t) ^ 2 / 2 := by positivity
          nlinarith [hs.1]
        · nlinarith [hst, ht.1, ht.2]
      · rw [abs_of_nonneg (by positivity)]
        nlinarith [ht.1, ht.2]
  have hLip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      |(|greenKernel mixedDirichletNeumannBC 1 t s₁|) -
          (|greenKernel mixedDirichletNeumannBC 1 t s₂|)| ≤
        (1 / 2) * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
        (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hd_bound x hx) hs₂ hs₁
  have hcont : ContinuousOn (fun s ↦ |greenKernel mixedDirichletNeumannBC 1 t s|) (Icc 0 1) :=
    ((continuous_greenKernel mixedDirichletNeumannBC 1).comp
      (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hC2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc (0 : ℝ) 1 → t ∉ Ioo u v →
      ∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v,
          HasDerivAt (fun s ↦ |greenKernel mixedDirichletNeumannBC 1 t s|) (f' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
        ContinuousOn f'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |f'' x| ≤ 1) := by
    intro u v huv hsub hnot
    let c₂ : ℝ := if v ≤ t then -1 else 0
    refine ⟨fun x ↦ -greenKernelDerivS mixedDirichletNeumannBC 1 t x, fun _ ↦ c₂, ?_, ?_,
      continuousOn_const, ?_⟩
    · intro x hx
      refine (hasDerivAt_greenKernel mixedDirichletNeumannBC 1 t x).neg.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact abs_of_nonpos
        (greenKernel_mixedDirichletNeumannBC_nonpos ht (hsub (Ioo_subset_Icc_self hy)))
    · intro x hx
      have hds :=
        (hasDerivAt_greenKernelDerivS_of_not_mem mixedDirichletNeumannBC 1 t u v hnot hx).neg
      have hsum0 :
          (∑ k : Fin 3,
            dualBasis mixedDirichletNeumannBC 1 k t * (mixedDirichletNeumannBC k).α₁) = 0 := by
        simp [Fin.sum_univ_three, mixedDirichletNeumannBC_def]
      rw [hsum0, sub_zero] at hds
      convert hds using 1
      dsimp [c₂]
      split_ifs <;> norm_num
    · intro _ _
      dsimp [c₂]
      split_ifs <;> norm_num
  have htrap := Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_singleSeamC2
    (c := t) zero_le_one hN (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one hcont hLip hC2
  rw [← greenL1Norm_def] at htrap
  have hnorm_le : greenL1Norm mixedDirichletNeumannBC 1 t ≤ 1 / 12 := by
    rw [← greenL1Bound_mixedDirichletNeumannBC]
    exact greenL1Norm_le_greenL1Bound mixedDirichletNeumannBC ht
  have herr : (1 / 2 / 4 + 1 * (1 - 0) / 12) * ((1 - 0) / (N : ℝ)) ^ 2 =
      5 / (24 * (N : ℝ) ^ 2) := by ring
  linarith [(abs_le.mp htrap).1]

end ODE.ThirdOrderBVP
