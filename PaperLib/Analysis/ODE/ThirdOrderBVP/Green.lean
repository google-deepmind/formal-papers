/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ThirdOrderBVP.Boundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-Order Green's Kernel, Green's Operator, `L¹` Bounds, and BVP Equivalence

Domain-agnostic Green's function theory for the non-resonant two-point third-order boundary value
problem `u''' = ψ` on `[0, a]` (`0 < a`) subject to `B[u] = b` for
`B : Fin 3 → BoundaryFunctional`.

## Main declarations

* `ODE.ThirdOrderBVP.rightResidual`, `ODE.ThirdOrderBVP.greenKernel`,
  `ODE.ThirdOrderBVP.greenOp`: right-endpoint Taylor residual, Green's kernel `G(t, s)`, and
  integral Green's operator `ψ ↦ ∫ s in 0..a, G(t, s) ψ(s)`.
* `ODE.ThirdOrderBVP.greenL1Norm`, `ODE.ThirdOrderBVP.greenL1Bound`,
  `ODE.ThirdOrderBVP.continuous_greenKernel`, `ODE.ThirdOrderBVP.continuous_greenL1Norm`,
  `ODE.ThirdOrderBVP.abs_greenOp_le`: joint continuity of `G(t, s)`, continuity and attainment of
  the `L¹` operator norm `‖G(t, ·)‖₁`, and uniform sup-norm bound
  `|greenOp B a ψ t| ≤ greenL1Bound B a * M`.
* `ODE.ThirdOrderBVP.contDiffOn_three_greenOp`,
  `ODE.ThirdOrderBVP.iteratedDerivWithin_three_greenOp`,
  `ODE.ThirdOrderBVP.evalWithin_greenOp`,
  `ODE.ThirdOrderBVP.contDiffOn_greenOp_add_three`: `C³([0, a])` and `C^{n+3}([0, a])`
  regularity, `(greenOp B a ψ)''' = ψ` on `[0, a]`, and homogeneous boundary conditions.
* `ODE.ThirdOrderBVP.bvp_iff_eqOn_boundaryPoly_add_greenOp`: fundamental equivalence between the
  differential third-order BVP on `[0, a]` and the fixed-point representation
  `u = boundaryPoly B a b + greenOp B a ψ`.

## References

* Dang Quang A, Dang Quang Long, *A unified approach to study the existence and numerical
  solution of functional differential equation*, arXiv:2101.09519 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace ODE.ThirdOrderBVP

open Filter MeasureTheory Set

/-! ### 1. Right-Endpoint Residual, Green's Kernel, and Green's Operator -/

/-- Right-endpoint residual polynomial `(B k)[s ↦ (t - s)₊² / 2]` evaluated at `t = a`:
`F.α₁ * ((a - s) ^ 2 / 2) + F.β₁ * (a - s) + F.γ₁`. -/
noncomputable def rightResidual (F : BoundaryFunctional) (a s : ℝ) : ℝ :=
  F.α₁ * ((a - s) ^ 2 / 2) + F.β₁ * (a - s) + F.γ₁

/-- Definitional formula for `rightResidual`. -/
lemma rightResidual_def (F : BoundaryFunctional) (a s : ℝ) :
    rightResidual F a s = F.α₁ * ((a - s) ^ 2 / 2) + F.β₁ * (a - s) + F.γ₁ := rfl

/-- Continuity of `rightResidual F a` in `s`. -/
@[fun_prop]
lemma continuous_rightResidual (F : BoundaryFunctional) (a : ℝ) :
    Continuous (rightResidual F a) := by
  have hfun : rightResidual F a = fun s ↦ F.α₁ * ((a - s) ^ 2 / 2) + F.β₁ * (a - s) + F.γ₁ :=
    funext (rightResidual_def F a)
  rw [hfun]
  fun_prop

/-- Explicit Green's kernel on `[0, a] × [0, a]` associated with `B : Fin 3 → BoundaryFunctional`:
`(if s ≤ t then (t - s) ^ 2 / 2 else 0) - ∑ k, dualBasis B a k t * rightResidual (B k) a s`. -/
noncomputable def greenKernel (B : Fin 3 → BoundaryFunctional) (a t s : ℝ) : ℝ :=
  (if s ≤ t then (t - s) ^ 2 / 2 else 0) -
    ∑ k : Fin 3, dualBasis B a k t * rightResidual (B k) a s

/-- Definitional formula for `greenKernel`. -/
lemma greenKernel_def (B : Fin 3 → BoundaryFunctional) (a t s : ℝ) :
    greenKernel B a t s =
      (if s ≤ t then (t - s) ^ 2 / 2 else 0) -
        ∑ k : Fin 3, dualBasis B a k t * rightResidual (B k) a s := rfl

/-- Joint continuity of the Green's kernel `(t, s) ↦ greenKernel B a t s` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_greenKernel (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    Continuous (Function.uncurry (greenKernel B a)) := by
  have hfun : Function.uncurry (greenKernel B a) = fun p : ℝ × ℝ ↦
      (if p.2 ≤ p.1 then (p.1 - p.2) ^ 2 / 2 else 0) -
        ∑ k : Fin 3, dualBasis B a k p.1 * rightResidual (B k) a p.2 :=
    funext fun p ↦ greenKernel_def B a p.1 p.2
  rw [hfun]
  refine Continuous.sub ?_ ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_snd continuous_fst ?_
    intro p hp
    simp [hp]
  · simp_rw [Fin.sum_univ_three]
    fun_prop

private lemma continuous_greenKernel_left (B : Fin 3 → BoundaryFunctional) (a t : ℝ) :
    Continuous (fun s ↦ greenKernel B a t s) :=
  (continuous_greenKernel B a).comp (continuous_const.prodMk continuous_id)

private lemma intervalIntegrable_greenKernel_mul {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) (t : ℝ) :
    IntervalIntegrable (fun s ↦ greenKernel B a t s * ψ s) volume 0 a := by
  have hcont : ContinuousOn (fun s ↦ greenKernel B a t s * ψ s) (Icc 0 a) :=
    (continuous_greenKernel_left B a t).continuousOn.mul hψ
  exact (hcont.mono (uIcc_of_le ha).le).intervalIntegrable

/-- Integral Green's operator `(G ψ)(t) = ∫ s in (0 : ℝ)..a, greenKernel B a t s * ψ s`. -/
noncomputable def greenOp (B : Fin 3 → BoundaryFunctional) (a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..a, greenKernel B a t s * ψ s

/-- Definitional formula for `greenOp`. -/
lemma greenOp_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    greenOp B a ψ t = ∫ s in (0 : ℝ)..a, greenKernel B a t s * ψ s := rfl

/-- `greenOp` maps the zero function to zero. -/
@[simp, grind =]
lemma greenOp_zero (B : Fin 3 → BoundaryFunctional) (a t : ℝ) :
    greenOp B a 0 t = 0 := by
  simp [greenOp_def]

/-- `greenOp` maps the constant zero function to zero. -/
lemma greenOp_fun_zero (B : Fin 3 → BoundaryFunctional) (a t : ℝ) :
    greenOp B a (fun _ ↦ 0) t = 0 := by
  simp [greenOp_def]

/-- Scalar homogeneity of `greenOp`. -/
@[simp]
lemma greenOp_smul (B : Fin 3 → BoundaryFunctional) (a c : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    greenOp B a (c • ψ) t = c * greenOp B a ψ t := by
  simp only [greenOp_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun s ↦ greenKernel B a t s * (c * ψ s)) =
      fun s ↦ c * (greenKernel B a t s * ψ s) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]

/-- Constant-multiple homogeneity of `greenOp`. -/
lemma greenOp_const_mul (B : Fin 3 → BoundaryFunctional) (a c : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    greenOp B a (fun s ↦ c * ψ s) t = c * greenOp B a ψ t :=
  greenOp_smul B a c ψ t

/-- Negation law for `greenOp`. -/
@[simp]
lemma greenOp_neg (B : Fin 3 → BoundaryFunctional) (a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    greenOp B a (-ψ) t = -greenOp B a ψ t := by
  simpa using greenOp_smul B a (-1) ψ t

/-- Additivity of `greenOp` on continuous functions on `[0, a]` (`0 ≤ a`). -/
@[to_fun greenOp_fun_add]
lemma greenOp_add {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ (Icc 0 a)) (hψ₂ : ContinuousOn ψ₂ (Icc 0 a)) (t : ℝ) :
    greenOp B a (ψ₁ + ψ₂) t = greenOp B a ψ₁ t + greenOp B a ψ₂ t := by
  simp only [greenOp_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_greenKernel_mul ha hψ₁ t)
    (intervalIntegrable_greenKernel_mul ha hψ₂ t)

/-- Subtractivity of `greenOp` on continuous functions on `[0, a]` (`0 ≤ a`). -/
@[to_fun greenOp_fun_sub]
lemma greenOp_sub {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ (Icc 0 a)) (hψ₂ : ContinuousOn ψ₂ (Icc 0 a)) (t : ℝ) :
    greenOp B a (ψ₁ - ψ₂) t = greenOp B a ψ₁ t - greenOp B a ψ₂ t := by
  have hneg : ContinuousOn (-ψ₂) (Icc 0 a) := hψ₂.neg
  rw [sub_eq_add_neg, greenOp_add ha hψ₁ hneg t, greenOp_neg, sub_eq_add_neg]

/-- Congruence of `greenOp` for functions agreeing on `[0, a]` (`0 ≤ a`). -/
lemma greenOp_congr {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a) {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : EqOn ψ₁ ψ₂ (Icc 0 a)) (t : ℝ) :
    greenOp B a ψ₁ t = greenOp B a ψ₂ t := by
  simp only [greenOp_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ha] at hs
  rw [hEq hs]

/-! ### 2. `L¹` Kernel Norm, Supremum Bound, and Uniform Estimate -/

/-- `L¹` norm `∫ s in 0..a, |greenKernel B a t s|` of the Green's kernel slice at `t`. -/
noncomputable def greenL1Norm (B : Fin 3 → BoundaryFunctional) (a t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..a, |greenKernel B a t s|

/-- Definitional formula for `greenL1Norm`. -/
lemma greenL1Norm_def (B : Fin 3 → BoundaryFunctional) (a t : ℝ) :
    greenL1Norm B a t = ∫ s in (0 : ℝ)..a, |greenKernel B a t s| := rfl

/-- Uniform `L¹` kernel bound `sSup (greenL1Norm B a '' Icc 0 a)` on `[0, a]`. -/
noncomputable def greenL1Bound (B : Fin 3 → BoundaryFunctional) (a : ℝ) : ℝ :=
  sSup (greenL1Norm B a '' Icc 0 a)

/-- Definitional formula for `greenL1Bound`. -/
lemma greenL1Bound_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    greenL1Bound B a = sSup (greenL1Norm B a '' Icc 0 a) := rfl

/-- Continuity of `t ↦ greenL1Norm B a t` on `ℝ`. -/
@[fun_prop]
theorem continuous_greenL1Norm (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    Continuous (greenL1Norm B a) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let K : Set (ℝ × ℝ) := Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc 0 a
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  have hcont_abs : Continuous (fun p : ℝ × ℝ ↦ |greenKernel B a p.1 p.2|) :=
    (continuous_greenKernel B a).abs
  obtain ⟨M, hM⟩ :=
    (hKc.image_of_continuousOn hcont_abs.continuousOn).isBounded.subset_closedBall (0 : ℝ)
  have hbound : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), ∀ s ∈ uIcc 0 a,
      ‖|greenKernel B a t s|‖ ≤ M := fun t ht s hs ↦ by
    have hm := hM ⟨(t, s), ⟨Ioo_subset_Icc_self ht, hs⟩, rfl⟩
    simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_abs] using hm
  have h_eq : greenL1Norm B a = fun t ↦ ∫ s in (0 : ℝ)..a, |greenKernel B a t s| :=
    funext (greenL1Norm_def B a)
  rw [h_eq]
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact (continuous_greenKernel_left B a t).abs.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (a := t₀ - 1) (b := t₀ + 1) (by linarith) (by linarith)] with
      t ht
    exact Eventually.of_forall fun s hs ↦ hbound t ht s (uIoc_subset_uIcc hs)
  · exact Eventually.of_forall fun s _ ↦
      ((continuous_greenKernel B a).comp (continuous_id.prodMk continuous_const)).abs.continuousAt

/-- Nonnegativity of `greenL1Norm B a t` for `0 ≤ a`. -/
lemma greenL1Norm_nonneg (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    0 ≤ greenL1Norm B a t := by
  rw [greenL1Norm_def]
  exact intervalIntegral.integral_nonneg ha fun _ _ ↦ abs_nonneg _

/-- Existence of a maximizer `t ∈ [0, a]` attaining `greenL1Norm B a t = greenL1Bound B a`
for `0 ≤ a`. -/
theorem exists_greenL1Norm_eq_greenL1Bound (B : Fin 3 → BoundaryFunctional) {a : ℝ}
    (ha : 0 ≤ a) : ∃ t ∈ Icc 0 a, greenL1Norm B a t = greenL1Bound B a := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ha⟩
    (continuous_greenL1Norm B a).continuousOn
  refine ⟨t₀, ht₀, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨greenL1Norm B a t₀, ?_⟩ ⟨t₀, ht₀, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hmax ht
  · refine csSup_le ⟨greenL1Norm B a t₀, ⟨t₀, ht₀, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hmax ht

/-- Every `greenL1Norm B a t` for `t ∈ [0, a]` is bounded above by `greenL1Bound B a`. -/
theorem greenL1Norm_le_greenL1Bound (B : Fin 3 → BoundaryFunctional) {a t : ℝ}
    (ht : t ∈ Icc 0 a) : greenL1Norm B a t ≤ greenL1Bound B a := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩
    (continuous_greenL1Norm B a).continuousOn
  rw [greenL1Bound_def]
  refine le_csSup ⟨greenL1Norm B a t₀, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hmax hs

/-- Nonnegativity of `greenL1Bound B a` for `0 ≤ a`. -/
theorem greenL1Bound_nonneg (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ greenL1Bound B a :=
  (greenL1Norm_nonneg B ha 0).trans (greenL1Norm_le_greenL1Bound B (left_mem_Icc.mpr ha))

/-- Uniform pointwise `C⁰` estimate for `greenOp`: if `ψ` is continuous on `[0, a]` with
`∀ s ∈ Icc 0 a, |ψ s| ≤ M`, then `|greenOp B a ψ t| ≤ greenL1Bound B a * M` for `t ∈ [0, a]`. -/
theorem abs_greenOp_le {B : Fin 3 → BoundaryFunctional} {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) {M : ℝ} (hM : ∀ s ∈ Icc 0 a, |ψ s| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 a) :
    |greenOp B a ψ t| ≤ greenL1Bound B a * M := by
  have ha : 0 ≤ a := ht.1.trans ht.2
  have hM_nn : 0 ≤ M := (abs_nonneg (ψ t)).trans (hM t ht)
  have hfi : IntervalIntegrable (fun s ↦ greenKernel B a t s * ψ s) volume 0 a :=
    intervalIntegrable_greenKernel_mul ha hψ t
  have hint_norm : IntervalIntegrable (fun s ↦ |greenKernel B a t s| * M) volume 0 a :=
    ((continuous_greenKernel_left B a t).abs.mul continuous_const).intervalIntegrable 0 a
  have hbound : |greenOp B a ψ t| ≤ ∫ s in (0 : ℝ)..a, |greenKernel B a t s| * M := by
    rw [greenOp_def]
    refine (intervalIntegral.abs_integral_le_integral_abs ha).trans ?_
    refine intervalIntegral.integral_mono_on ha hfi.abs hint_norm fun s hs ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM s hs) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const, ← greenL1Norm_def] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (greenL1Norm_le_greenL1Bound B ht) hM_nn)

/-! ### 3. Integral Primitives and Differential Properties on `[0, a]` -/

private noncomputable def prim1 (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ψ s

private noncomputable def prim2 (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * (∫ s in (0 : ℝ)..t, ψ s) - ∫ s in (0 : ℝ)..t, s * ψ s

private noncomputable def prim3 (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t ^ 2 / 2) * (∫ s in (0 : ℝ)..t, ψ s) - t * (∫ s in (0 : ℝ)..t, s * ψ s) +
    (1 / 2) * (∫ s in (0 : ℝ)..t, s ^ 2 * ψ s)

private lemma hasDerivWithinAt_integral_Icc {a t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 a)) (ht : t ∈ Icc 0 a) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g t) (Icc 0 a) t := by
  have ht_fact : Fact (t ∈ Icc 0 a) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hg.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma hasDerivWithinAt_prim1 {a t : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) (ht : t ∈ Icc 0 a) :
    HasDerivWithinAt (prim1 ψ) (ψ t) (Icc 0 a) t :=
  hasDerivWithinAt_integral_Icc hψ ht

private lemma hasDerivWithinAt_prim2 {a t : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) (ht : t ∈ Icc 0 a) :
    HasDerivWithinAt (prim2 ψ) (prim1 ψ t) (Icc 0 a) t := by
  have h0 := hasDerivWithinAt_integral_Icc hψ ht
  have h1 := hasDerivWithinAt_integral_Icc (g := fun s ↦ s * ψ s) (continuousOn_id.mul hψ) ht
  change HasDerivWithinAt (fun x ↦ x * (∫ s in (0 : ℝ)..x, ψ s) - ∫ s in (0 : ℝ)..x, s * ψ s)
    (prim1 ψ t) (Icc 0 a) t
  rw [prim1]
  convert (((hasDerivAt_id' t).hasDerivWithinAt (s := Icc 0 a)).fun_mul h0).fun_sub h1 using 1
  ring

private lemma hasDerivWithinAt_prim3 {a t : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) (ht : t ∈ Icc 0 a) :
    HasDerivWithinAt (prim3 ψ) (prim2 ψ t) (Icc 0 a) t := by
  have h0 := hasDerivWithinAt_integral_Icc hψ ht
  have h1 := hasDerivWithinAt_integral_Icc (g := fun s ↦ s * ψ s) (continuousOn_id.mul hψ) ht
  have h2 :=
    hasDerivWithinAt_integral_Icc (g := fun s ↦ s ^ 2 * ψ s) ((continuousOn_id.pow 2).mul hψ) ht
  have hsq : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2) t (Icc 0 a) t := by
    convert ((hasDerivAt_pow 2 t).hasDerivWithinAt (s := Icc 0 a)).div_const 2 using 1
    ring
  change HasDerivWithinAt
    (fun x ↦ (x ^ 2 / 2) * (∫ s in (0 : ℝ)..x, ψ s) - x * (∫ s in (0 : ℝ)..x, s * ψ s) +
      (1 / 2) * (∫ s in (0 : ℝ)..x, s ^ 2 * ψ s))
    (prim2 ψ t) (Icc 0 a) t
  rw [prim2]
  convert ((hsq.fun_mul h0).fun_sub
    (((hasDerivAt_id' t).hasDerivWithinAt (s := Icc 0 a)).fun_mul h1)).fun_add
    (h2.const_mul (1 / 2)) using 1
  ring

private lemma contDiffOn_succ_of_hasDerivWithinAt {a : ℝ} (ha : 0 < a) {m : ℕ}
    {f f' : ℝ → ℝ} (hd : ∀ t ∈ Icc 0 a, HasDerivWithinAt f (f' t) (Icc 0 a) t)
    (hf' : ContDiffOn ℝ m f' (Icc 0 a)) :
    ContDiffOn ℝ (m + 1 : ℕ) f (Icc 0 a) := by
  have hud := uniqueDiffOn_Icc ha
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hud]
  refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, fun htop ↦ absurd htop WithTop.coe_ne_top,
    hf'.congr fun t ht ↦ (hd t ht).derivWithin (hud t ht)⟩

private lemma contDiffOn_prim3 {a : ℝ} (ha : 0 < a) {n : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ n ψ (Icc 0 a)) :
    ContDiffOn ℝ (n + 3 : ℕ) (prim3 ψ) (Icc 0 a) := by
  have hcont : ContinuousOn ψ (Icc 0 a) := hψ.continuousOn
  have hp1 : ContDiffOn ℝ (n + 1 : ℕ) (prim1 ψ) (Icc 0 a) :=
    contDiffOn_succ_of_hasDerivWithinAt ha (fun t ht ↦ hasDerivWithinAt_prim1 hcont ht) hψ
  have hp2 : ContDiffOn ℝ (n + 2 : ℕ) (prim2 ψ) (Icc 0 a) :=
    contDiffOn_succ_of_hasDerivWithinAt ha (fun t ht ↦ hasDerivWithinAt_prim2 hcont ht) hp1
  exact contDiffOn_succ_of_hasDerivWithinAt ha (fun t ht ↦ hasDerivWithinAt_prim3 hcont ht) hp2

private lemma iteratedDerivWithin_prim3 {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) {t : ℝ} (ht : t ∈ Icc 0 a) :
    iteratedDerivWithin 1 (prim3 ψ) (Icc 0 a) t = prim2 ψ t ∧
      iteratedDerivWithin 2 (prim3 ψ) (Icc 0 a) t = prim1 ψ t ∧
      iteratedDerivWithin 3 (prim3 ψ) (Icc 0 a) t = ψ t := by
  have hud := uniqueDiffOn_Icc ha
  have hd1 : EqOn (iteratedDerivWithin 1 (prim3 ψ) (Icc 0 a)) (prim2 ψ) (Icc 0 a) := by
    intro s hs
    rw [iteratedDerivWithin_one]
    exact (hasDerivWithinAt_prim3 hψ hs).derivWithin (hud s hs)
  have hd2 : EqOn (iteratedDerivWithin 2 (prim3 ψ) (Icc 0 a)) (prim1 ψ) (Icc 0 a) := by
    intro s hs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
      derivWithin_congr hd1 (hd1 hs)]
    exact (hasDerivWithinAt_prim2 hψ hs).derivWithin (hud s hs)
  have hd3 : EqOn (iteratedDerivWithin 3 (prim3 ψ) (Icc 0 a)) ψ (Icc 0 a) := by
    intro s hs
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ,
      derivWithin_congr hd2 (hd2 hs)]
    exact (hasDerivWithinAt_prim1 hψ hs).derivWithin (hud s hs)
  exact ⟨hd1 ht, hd2 ht, hd3 ht⟩

private lemma integral_heaviside_eq_prim3 {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ∫ s in (0 : ℝ)..a, (if s ≤ t then (t - s) ^ 2 / 2 else 0) * ψ s = prim3 ψ t := by
  let H : ℝ → ℝ := fun s ↦ if s ≤ t then (t - s) ^ 2 / 2 else 0
  have hH_cont : Continuous H := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro s hs
    simp [hs]
  have hHψ_cont : ContinuousOn (fun s ↦ H s * ψ s) (Icc 0 a) := hH_cont.continuousOn.mul hψ
  have h0t : IntervalIntegrable (fun s ↦ H s * ψ s) volume 0 t :=
    (hHψ_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hta : IntervalIntegrable (fun s ↦ H s * ψ s) volume t a :=
    (hHψ_cont.mono (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h0t hta]
  have hzero : ∫ s in t..a, H s * ψ s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht.2] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · simp [H]
    · simp [H, not_le.mpr hlt]
  have hleft : ∫ s in (0 : ℝ)..t, H s * ψ s = ∫ s in (0 : ℝ)..t, ((t - s) ^ 2 / 2) * ψ s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [H, hs.2]
  have hi0 : IntervalIntegrable ψ volume 0 t :=
    (hψ.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hi1 : IntervalIntegrable (fun s ↦ s * ψ s) volume 0 t :=
    ((continuousOn_id.mul hψ).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ s ^ 2 * ψ s) volume 0 t :=
    (((continuousOn_id.pow 2).mul hψ).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hexp : (fun s ↦ ((t - s) ^ 2 / 2) * ψ s) =
      fun s ↦ (t ^ 2 / 2) * ψ s - t * (s * ψ s) + (1 / 2) * (s ^ 2 * ψ s) :=
    funext fun s ↦ by ring
  rw [hzero, add_zero, hleft, hexp, intervalIntegral.integral_add
      ((hi0.const_mul (t ^ 2 / 2)).sub (hi1.const_mul t)) (hi2.const_mul (1 / 2)),
    intervalIntegral.integral_sub (hi0.const_mul (t ^ 2 / 2)) (hi1.const_mul t),
    intervalIntegral.integral_const_mul (t ^ 2 / 2) ψ,
    intervalIntegral.integral_const_mul t (fun s ↦ s * ψ s),
    intervalIntegral.integral_const_mul (1 / 2) (fun s ↦ s ^ 2 * ψ s)]
  rfl

private lemma greenOp_eqOn_prim3_sub {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) :
    EqOn (greenOp B a ψ)
      (fun t ↦ prim3 ψ t -
        ∑ k : Fin 3, (∫ s in (0 : ℝ)..a, rightResidual (B k) a s * ψ s) * dualBasis B a k t)
      (Icc 0 a) := by
  intro t ht
  have hH_cont : Continuous (fun s ↦ if s ≤ t then (t - s) ^ 2 / 2 else 0) := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro s hs
    simp [hs]
  have hHψ : IntervalIntegrable (fun s ↦ (if s ≤ t then (t - s) ^ 2 / 2 else 0) * ψ s)
      volume 0 a :=
    ((hH_cont.continuousOn.mul hψ).mono (uIcc_of_le ha).le).intervalIntegrable
  have hR_int : ∀ k : Fin 3, IntervalIntegrable
      (fun s ↦ dualBasis B a k t * (rightResidual (B k) a s * ψ s)) volume 0 a := fun k ↦
    ((((continuous_rightResidual (B k) a).continuousOn.mul hψ).const_mul _).mono
      (uIcc_of_le ha).le).intervalIntegrable
  have hsum_int : IntervalIntegrable
      (fun s ↦ ∑ k : Fin 3, dualBasis B a k t * (rightResidual (B k) a s * ψ s)) volume 0 a :=
    IntervalIntegrable.sum Finset.univ fun k _ ↦ hR_int k
  have hrew : (fun s ↦ greenKernel B a t s * ψ s) =
      fun s ↦ (if s ≤ t then (t - s) ^ 2 / 2 else 0) * ψ s -
        ∑ k : Fin 3, dualBasis B a k t * (rightResidual (B k) a s * ψ s) := by
    funext s
    rw [greenKernel_def, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only
  rw [greenOp_def, hrew, intervalIntegral.integral_sub hHψ hsum_int,
    integral_heaviside_eq_prim3 hψ ht,
    intervalIntegral.integral_finsetSum fun k _ ↦ hR_int k]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_comm]

/-- Higher regularity of `greenOp`: if `ψ ∈ C^n([0, a])` (`n : ℕ`) and `0 < a`, then
`greenOp B a ψ ∈ C^{n + 3}([0, a])`. -/
theorem contDiffOn_greenOp_add_three {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {n : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ n ψ (Icc 0 a)) :
    ContDiffOn ℝ (n + 3) (greenOp B a ψ) (Icc 0 a) := by
  have hsum_cd : ContDiff ℝ (n + 3 : ℕ)
      (fun t ↦ ∑ k : Fin 3,
        (∫ s in (0 : ℝ)..a, rightResidual (B k) a s * ψ s) * dualBasis B a k t) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_dualBasis B a k)
  exact ((contDiffOn_prim3 ha hψ).sub hsum_cd.contDiffOn).congr
    (greenOp_eqOn_prim3_sub ha.le hψ.continuousOn)

/-- `C³([0, a])` regularity of `greenOp B a ψ` for continuous `ψ` on `[0, a]` (`0 < a`). -/
theorem contDiffOn_three_greenOp {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) :
    ContDiffOn ℝ 3 (greenOp B a ψ) (Icc 0 a) := by
  simpa using contDiffOn_greenOp_add_three (n := 0) ha (contDiffOn_zero.mpr hψ)

/-- Exact third derivative identity `iteratedDerivWithin 3 (greenOp B a ψ) (Icc 0 a) t = ψ t`
for continuous `ψ` on `[0, a]` (`0 < a`). -/
theorem iteratedDerivWithin_three_greenOp {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) {t : ℝ} (ht : t ∈ Icc 0 a) :
    iteratedDerivWithin 3 (greenOp B a ψ) (Icc 0 a) t = ψ t := by
  have hud := uniqueDiffOn_Icc ha
  let c : Fin 3 → ℝ := fun k ↦ ∫ s in (0 : ℝ)..a, rightResidual (B k) a s * ψ s
  let tail : ℝ → ℝ := fun x ↦ ∑ k : Fin 3, c k * dualBasis B a k x
  have htail_cd : ContDiff ℝ 3 tail :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_dualBasis B a k)
  have hp3_cd : ContDiffOn ℝ 3 (prim3 ψ) (Icc 0 a) := by
    simpa using contDiffOn_prim3 (n := 0) ha (contDiffOn_zero.mpr hψ)
  have htail_d3 : iteratedDerivWithin 3 tail (Icc 0 a) t = 0 := by
    have hfun : tail = fun x ↦ ∑ k : Fin 3, c k * dualBasis B a k x := rfl
    rw [hfun, iteratedDerivWithin_fun_sum ht hud
      (fun k _ ↦ (contDiff_const.mul (contDiff_dualBasis B a k)).contDiffWithinAt)]
    simp only [iteratedDerivWithin_const_mul_field,
      iteratedDerivWithin_three_dualBasis B ha _ ht, mul_zero, Finset.sum_const_zero]
  rw [iteratedDerivWithin_congr (greenOp_eqOn_prim3_sub ha.le hψ) ht,
    show (fun x ↦ prim3 ψ x - tail x) = prim3 ψ - tail from rfl,
    iteratedDerivWithin_sub ht hud (hp3_cd t ht) (htail_cd.contDiffOn t ht),
    (iteratedDerivWithin_prim3 ha hψ ht).2.2, htail_d3, sub_zero]

/-- `greenOp B a ψ` satisfies homogeneous boundary conditions
`(B i).evalWithin a (greenOp B a ψ) = 0` for all `i : Fin 3` when `0 < a`, `IsNonresonant B a`,
and `ContinuousOn ψ (Icc 0 a)`. -/
theorem evalWithin_greenOp {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) (i : Fin 3) :
    (B i).evalWithin a (greenOp B a ψ) = 0 := by
  let c : Fin 3 → ℝ := fun k ↦ ∫ s in (0 : ℝ)..a, rightResidual (B k) a s * ψ s
  let tail : ℝ → ℝ := fun x ↦ ∑ k : Fin 3, c k * dualBasis B a k x
  have hp3_cd3 : ContDiffOn ℝ 3 (prim3 ψ) (Icc 0 a) := by
    simpa using contDiffOn_prim3 (n := 0) ha (contDiffOn_zero.mpr hψ)
  have hp3_cd : ContDiffOn ℝ 2 (prim3 ψ) (Icc 0 a) := hp3_cd3.of_le (by norm_num)
  have htail_cd : ContDiffOn ℝ 2 tail (Icc 0 a) :=
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_dualBasis B a k)).contDiffOn
  have hp3_eval : (B i).evalWithin a (prim3 ψ) = c i := by
    have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha.le
    have ha_mem : a ∈ Icc 0 a := right_mem_Icc.mpr ha.le
    have hAt0 := iteratedDerivWithin_prim3 ha hψ h0
    have hAta := iteratedDerivWithin_prim3 ha hψ ha_mem
    have hp0 : prim3 ψ 0 = 0 := by simp [prim3]
    have hp20 : prim2 ψ 0 = 0 := by simp [prim2]
    have hp10 : prim1 ψ 0 = 0 := by simp [prim1]
    have hi0 : IntervalIntegrable ψ volume 0 a := (hψ.mono (uIcc_of_le ha.le).le).intervalIntegrable
    have hi1 : IntervalIntegrable (fun s ↦ s * ψ s) volume 0 a :=
      ((continuousOn_id.mul hψ).mono (uIcc_of_le ha.le).le).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ s ^ 2 * ψ s) volume 0 a :=
      (((continuousOn_id.pow 2).mul hψ).mono (uIcc_of_le ha.le).le).intervalIntegrable
    have hp1a : prim1 ψ a = ∫ s in (0 : ℝ)..a, ψ s := rfl
    have hp2a : prim2 ψ a = ∫ s in (0 : ℝ)..a, (a - s) * ψ s := by
      rw [prim2, show (fun s ↦ (a - s) * ψ s) = fun s ↦ a * ψ s - s * ψ s from
        funext fun s ↦ by ring, intervalIntegral.integral_sub (hi0.const_mul a) hi1,
        intervalIntegral.integral_const_mul a ψ]
    have hp3a : prim3 ψ a = ∫ s in (0 : ℝ)..a, ((a - s) ^ 2 / 2) * ψ s := by
      rw [prim3, show (fun s ↦ ((a - s) ^ 2 / 2) * ψ s) =
          fun s ↦ (a ^ 2 / 2) * ψ s - a * (s * ψ s) + (1 / 2) * (s ^ 2 * ψ s) from
          funext fun s ↦ by ring,
        intervalIntegral.integral_add ((hi0.const_mul _).sub (hi1.const_mul _))
          (hi2.const_mul _),
        intervalIntegral.integral_sub (hi0.const_mul _) (hi1.const_mul _),
        intervalIntegral.integral_const_mul (a ^ 2 / 2) ψ,
        intervalIntegral.integral_const_mul a (fun s ↦ s * ψ s),
        intervalIntegral.integral_const_mul (1 / 2) (fun s ↦ s ^ 2 * ψ s)]
    have hj2 : IntervalIntegrable (fun s ↦ ((a - s) ^ 2 / 2) * ψ s) volume 0 a :=
      ((((continuousOn_const.sub continuousOn_id).pow 2).div_const 2 |>.mul hψ).mono
        (uIcc_of_le ha.le).le).intervalIntegrable
    have hj1 : IntervalIntegrable (fun s ↦ (a - s) * ψ s) volume 0 a :=
      (((continuousOn_const.sub continuousOn_id).mul hψ).mono
        (uIcc_of_le ha.le).le).intervalIntegrable
    rw [BoundaryFunctional.evalWithin_def, hAt0.1, hAt0.2.1, hAta.1, hAta.2.1,
      hp0, hp20, hp10, hp3a, hp2a, hp1a]
    simp only [mul_zero, zero_add, c]
    rw [← intervalIntegral.integral_const_mul (B i).α₁,
      ← intervalIntegral.integral_const_mul (B i).β₁,
      ← intervalIntegral.integral_const_mul (B i).γ₁,
      ← intervalIntegral.integral_add (hj2.const_mul (B i).α₁) (hj1.const_mul (B i).β₁),
      ← intervalIntegral.integral_add ((hj2.const_mul (B i).α₁).add (hj1.const_mul (B i).β₁))
        (hi0.const_mul (B i).γ₁)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [rightResidual_def]
    ring
  have htail_eval : (B i).evalWithin a tail = c i := by
    have hfun : tail = fun x ↦ ∑ k : Fin 3, c k * dualBasis B a k x := rfl
    rw [hfun, (B i).evalWithin_fun_sum ha
      (fun k _ ↦ (contDiff_const.mul (contDiff_dualBasis B a k)).contDiffOn)]
    simp only [BoundaryFunctional.evalWithin_const_mul, evalWithin_dualBasis ha hB,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [(B i).evalWithin_congr ha.le (greenOp_eqOn_prim3_sub ha.le hψ),
    show (fun x ↦ prim3 ψ x - tail x) = prim3 ψ - tail from rfl,
    (B i).evalWithin_sub ha hp3_cd htail_cd, hp3_eval, htail_eval, sub_self]

/-! ### 4. Fundamental Equivalence for the Third-Order Linear BVP -/

/-- **Fundamental equivalence** for the non-resonant third-order linear BVP on `[0, a]`:
for `0 < a`, `IsNonresonant B a`, and `ψ ∈ C⁰([0, a])`, a function `u` satisfies
`u ∈ C³([0, a])`, `u''' = ψ` on `[0, a]`, and `(B i).evalWithin a u = b i` for all `i`
if and only if `u t = boundaryPoly B a b t + greenOp B a ψ t` for all `t ∈ [0, a]`. -/
theorem bvp_iff_eqOn_boundaryPoly_add_greenOp {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (ha : 0 < a) (hB : IsNonresonant B a) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a))
    {b : Fin 3 → ℝ} {u : ℝ → ℝ} :
    (ContDiffOn ℝ 3 u (Icc 0 a) ∧
      (∀ t ∈ Icc 0 a, iteratedDerivWithin 3 u (Icc 0 a) t = ψ t) ∧
      (∀ i, (B i).evalWithin a u = b i)) ↔
      ∀ t ∈ Icc 0 a, u t = boundaryPoly B a b t + greenOp B a ψ t := by
  have hud := uniqueDiffOn_Icc ha
  let v : ℝ → ℝ := fun t ↦ boundaryPoly B a b t + greenOp B a ψ t
  have hv_cd : ContDiffOn ℝ 3 v (Icc 0 a) :=
    (contDiff_boundaryPoly B a b).contDiffOn.add (contDiffOn_three_greenOp ha hψ)
  have hv_ode : ∀ t ∈ Icc 0 a, iteratedDerivWithin 3 v (Icc 0 a) t = ψ t := fun t ht ↦ by
    rw [show v = boundaryPoly B a b + greenOp B a ψ from rfl,
      iteratedDerivWithin_add ht hud ((contDiff_boundaryPoly B a b).contDiffOn t ht)
        (contDiffOn_three_greenOp ha hψ t ht),
      iteratedDerivWithin_three_boundaryPoly B ha b ht,
      iteratedDerivWithin_three_greenOp ha hψ ht, zero_add]
  have hv_bc : ∀ i, (B i).evalWithin a v = b i := fun i ↦ by
    rw [show v = boundaryPoly B a b + greenOp B a ψ from rfl,
      (B i).evalWithin_add ha (contDiff_boundaryPoly B a b).contDiffOn
        ((contDiffOn_three_greenOp ha hψ).of_le (by norm_num)),
      evalWithin_boundaryPoly ha hB b i, evalWithin_greenOp ha hB hψ i, add_zero]
  constructor
  · rintro ⟨hu_cd, hu_ode, hu_bc⟩
    have hw_cd : ContDiffOn ℝ 3 (u - v) (Icc 0 a) := hu_cd.sub hv_cd
    have hw_ode : ∀ t ∈ Icc 0 a, iteratedDerivWithin 3 (u - v) (Icc 0 a) t = 0 := fun t ht ↦ by
      rw [iteratedDerivWithin_sub ht hud (hu_cd t ht) (hv_cd t ht), hu_ode t ht, hv_ode t ht,
        sub_self]
    have hw_bc : ∀ i, (B i).evalWithin a (u - v) = 0 := fun i ↦ by
      rw [(B i).evalWithin_sub ha (hu_cd.of_le (by norm_num)) (hv_cd.of_le (by norm_num)),
        hu_bc i, hv_bc i, sub_self]
    intro t ht
    have h0 := eqOn_zero_of_iteratedDerivWithin_three_eq_zero ha hB hw_cd hw_ode hw_bc t ht
    exact sub_eq_zero.mp h0
  · intro huv
    have heq : EqOn u v (Icc 0 a) := huv
    refine ⟨hv_cd.congr heq, fun t ht ↦ ?_, fun i ↦ ?_⟩
    · rw [iteratedDerivWithin_congr heq ht, hv_ode t ht]
    · rw [(B i).evalWithin_congr ha.le heq, hv_bc i]

/-! ### 5. Active Non-Vacuity Witness -/

/-- Active witness on `[0, 1]` for `mixedDirichletNeumannBC` (`u(0) = u'(0) = u'(1) = 0`) with
forcing `ψ ≡ 1`: `greenOp mixedDirichletNeumannBC 1 (fun _ ↦ 1) t = t ^ 3 / 6 - t ^ 2 / 4` for
`t ∈ [0, 1]`. -/
theorem greenOp_mixedDirichletNeumannBC_const_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    greenOp mixedDirichletNeumannBC 1 (fun _ ↦ 1) t = t ^ 3 / 6 - t ^ 2 / 4 := by
  let u : ℝ → ℝ := fun s ↦ s ^ 3 / 6 - s ^ 2 / 4
  have hu_cd : ContDiff ℝ 3 u :=
    ((contDiff_id.pow 3).div_const 6).sub ((contDiff_id.pow 2).div_const 4)
  have hu_ode : ∀ s ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 3 u (Icc 0 1) s = 1 := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hu_cd.contDiffAt hs]
    have hu_fun : u = (fun x : ℝ ↦ x ^ 3 / 6) - (fun x : ℝ ↦ x ^ 2 / 4) := rfl
    rw [hu_fun, iteratedDeriv_sub ((contDiff_id.pow 3).div_const 6).contDiffAt
      ((contDiff_id.pow 2).div_const 4).contDiffAt]
    simp [iteratedDeriv_div_const]
  have hu_bc : ∀ i : Fin 3, (mixedDirichletNeumannBC i).evalWithin 1 u = 0 := fun i ↦ by
    rw [(mixedDirichletNeumannBC i).evalWithin_eq_evalOn zero_lt_one hu_cd]
    have hd1 : ∀ x : ℝ, deriv u x = x ^ 2 / 2 - x / 2 := fun x ↦ by
      have h := (((hasDerivAt_pow 3 x).div_const 6).sub ((hasDerivAt_pow 2 x).div_const 4))
      exact (h.congr_deriv (by ring)).deriv
    have hd2 : ∀ x : ℝ, iteratedDeriv 2 u x = x - 1 / 2 := fun x ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv u = fun y : ℝ ↦ y ^ 2 / 2 - y / 2 from funext hd1]
      exact ((((hasDerivAt_pow 2 x).div_const 2).sub
        ((hasDerivAt_id x).div_const 2)).congr_deriv (by ring)).deriv
    fin_cases i <;>
      simp [BoundaryFunctional.evalOn_def, mixedDirichletNeumannBC_def, hd1, hd2, u]
  have hiff := (bvp_iff_eqOn_boundaryPoly_add_greenOp zero_lt_one
    isNonresonant_mixedDirichletNeumannBC (ψ := fun _ ↦ 1) continuousOn_const
    (b := fun _ ↦ 0) (u := u)).mp ⟨hu_cd.contDiffOn, hu_ode, hu_bc⟩ t ht
  have hbp0 : boundaryPoly mixedDirichletNeumannBC 1 (fun _ ↦ 0) t = 0 := by
    rw [boundaryPoly_def]
    simp
  rw [hbp0, zero_add] at hiff
  exact hiff.symm

end ODE.ThirdOrderBVP
