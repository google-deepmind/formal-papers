/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Singular First-Order ODEs: Solutions, Comparison Principles, and Monotone Limits

Foundational theory for the singular first-order ordinary differential equation
$$z'(\varphi) = h(\varphi) - c - \frac{q(\varphi)}{z(\varphi)}, \qquad z(\varphi) < 0, \qquad
  \varphi \in (\sigma_1, \sigma_2),$$
on compact intervals $[\sigma_1, \sigma_2]$:

1. **Solution predicate and API (`ODE.IsSingularFirstOrderNegSol`)**: `_def`,
   `@[simp, grind =] _iff`, projections, `(z² / 2)'` energy identity and integral forms,
   congruence, restriction, spatial shifts (`shift`, `translate`), and forcing/parameter shifts
   (`affine_shift`).
2. **Barrier comparisons, leftward non-crossing, and uniqueness at $\sigma_2$**: backward and
   forward barrier comparisons (`ODE.le_of_barrier_right`, `ODE.lt_on_Icc_of_barrier_left_of_lt`,
   `ODE.lt_on_Ioc_of_barrier_left`), right-endpoint uniqueness (`ODE.eqOn_Icc_of_right_eq`,
   `ODE.eqOn_Icc_of_right_zero`), and strict comparison in `c` and `z σ₂`
   (`ODE.le_on_Icc_of_right_le`, `ODE.lt_on_Ioc_of_right_lt`, `ODE.lt_on_Ioo_of_lt`,
   `ODE.lt_at_left_of_lt_of_neg`, `ODE.lt_on_Ico_of_lt_of_neg`).
3. **Monotone convergence and energy nonvanishing**: uniform Lipschitz continuity of `z_n²`, Dini
   uniform convergence on `[σ₁, σ₂]`, energy nonvanishing
   (`ODE.neg_on_Ioo_of_sq_div_two_integral_eq`), and monotone limit passage
   (`ODE.tendstoUniformlyOn_Icc_of_monotone_negSol`,
   `ODE.exists_tendstoUniformlyOn_Icc_of_monotone_negSol`).
4. **Polynomial benchmarks and sharpness counterexamples**: explicit solution witness and
   non-solution / sign-of-`q` sharpness counterexamples.

## Main declarations

* `ODE.IsSingularFirstOrderNegSol`, `ODE.isSingularFirstOrderNegSol_def`,
  `ODE.isSingularFirstOrderNegSol_iff`, `ODE.IsSingularFirstOrderNegSol.lt`,
  `ODE.IsSingularFirstOrderNegSol.continuousOn`, `ODE.IsSingularFirstOrderNegSol.neg_on_Ioo`,
  `ODE.IsSingularFirstOrderNegSol.nonpos_on_Icc`, `ODE.IsSingularFirstOrderNegSol.hasDerivAt`,
  `ODE.IsSingularFirstOrderNegSol.deriv_eq`,
  `ODE.IsSingularFirstOrderNegSol.hasDerivAt_sq_div_two`,
  `ODE.IsSingularFirstOrderNegSol.sq_div_two_sub_eq_integral`,
  `ODE.IsSingularFirstOrderNegSol.integral_eq_sub`, `ODE.IsSingularFirstOrderNegSol.congr_eqOn`,
  `ODE.IsSingularFirstOrderNegSol.restrict_Icc`, `ODE.IsSingularFirstOrderNegSol.shift`,
  `ODE.isSingularFirstOrderNegSol_shift_iff`, `ODE.IsSingularFirstOrderNegSol.translate`,
  `ODE.isSingularFirstOrderNegSol_translate_iff`, `ODE.IsSingularFirstOrderNegSol.affine_shift`,
  `ODE.isSingularFirstOrderNegSol_affine_shift_iff`.
* `ODE.le_of_barrier_right`, `ODE.IsSingularFirstOrderNegSol.le_of_barrier_right`,
  `ODE.IsSingularFirstOrderNegSol.ge_of_barrier_right`,
  `ODE.IsSingularFirstOrderNegSol.le_on_Icc_of_barrier_right`,
  `ODE.IsSingularFirstOrderNegSol.ge_on_Icc_of_barrier_right`,
  `ODE.lt_on_Icc_of_barrier_left_of_lt`, `ODE.lt_on_Ioc_of_barrier_left`,
  `ODE.eqOn_Icc_of_right_eq`, `ODE.eqOn_Icc_of_right_zero`, `ODE.le_on_Icc_of_right_le`,
  `ODE.lt_on_Ioc_of_right_lt`, `ODE.lt_on_Ioo_of_lt`, `ODE.lt_at_left_of_lt_of_neg`,
  `ODE.lt_on_Ico_of_lt_of_neg`.
* `ODE.continuousOn_and_sq_integral_of_monotone_negSol`,
  `ODE.neg_on_Ioo_of_sq_div_two_integral_eq`,
  `ODE.tendstoUniformlyOn_Icc_of_monotone_negSol`,
  `ODE.exists_tendstoUniformlyOn_Icc_of_monotone_negSol`.
* `ODE.isSingularFirstOrderNegSol_poly_witness`, `ODE.exists_isSingularFirstOrderNegSol_witness`,
  `ODE.not_isSingularFirstOrderNegSol_zero_const`,
  `ODE.not_isSingularFirstOrderNegSol_poly_wrong_c`,
  `ODE.exists_eqOn_Icc_right_zero_ne_of_neg_q`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Diffusion-convection reaction equations with
  sign-changing diffusivity and bistable reaction term*, arXiv:2107.10530 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace ODE

/-! ## 1. Solution Predicate and Core API -/

section SolutionPredicate

/-- A function `z : ℝ → ℝ` is a **negative solution** of the singular first-order ODE
`z'(φ) = h(φ) - c - q(φ) / z(φ)` on `(σ₁, σ₂)` if `σ₁ < σ₂`, `z` is continuous on `[σ₁, σ₂]`,
`z φ < 0` on `(σ₁, σ₂)`, and `HasDerivAt z (h φ - c - q φ / z φ) φ` for every `φ ∈ (σ₁, σ₂)`. -/
def IsSingularFirstOrderNegSol (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) (z : ℝ → ℝ) : Prop :=
  σ₁ < σ₂ ∧ ContinuousOn z (Icc σ₁ σ₂) ∧ (∀ φ ∈ Ioo σ₁ σ₂, z φ < 0) ∧
    ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt z (h φ - c - q φ / z φ) φ

/-- Defining equality for `ODE.IsSingularFirstOrderNegSol`. -/
theorem isSingularFirstOrderNegSol_def (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) (z : ℝ → ℝ) :
    IsSingularFirstOrderNegSol q h σ₁ σ₂ c z =
      (σ₁ < σ₂ ∧ ContinuousOn z (Icc σ₁ σ₂) ∧ (∀ φ ∈ Ioo σ₁ σ₂, z φ < 0) ∧
        ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt z (h φ - c - q φ / z φ) φ) := rfl

/-- Characterization of `ODE.IsSingularFirstOrderNegSol`. -/
@[simp, grind =]
theorem isSingularFirstOrderNegSol_iff {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ} :
    IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ↔
      σ₁ < σ₂ ∧ ContinuousOn z (Icc σ₁ σ₂) ∧ (∀ φ ∈ Ioo σ₁ σ₂, z φ < 0) ∧
        ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt z (h φ - c - q φ / z φ) φ := Iff.rfl

namespace IsSingularFirstOrderNegSol

variable {q q' h h' : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z z' : ℝ → ℝ}

theorem lt (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) : σ₁ < σ₂ := hz.1

theorem continuousOn (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) :
    ContinuousOn z (Icc σ₁ σ₂) := hz.2.1

theorem neg_on_Ioo (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ}
    (hφ : φ ∈ Ioo σ₁ σ₂) : z φ < 0 := hz.2.2.1 φ hφ

theorem ne_zero_on_Ioo (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ}
    (hφ : φ ∈ Ioo σ₁ σ₂) : z φ ≠ 0 := (hz.neg_on_Ioo hφ).ne

/-- Every negative solution on `(σ₁, σ₂)` is nonpositive on the closed interval `[σ₁, σ₂]`. -/
theorem nonpos_on_Icc (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ}
    (hφ : φ ∈ Icc σ₁ σ₂) : z φ ≤ 0 := by
  have hcl : φ ∈ closure (Ioo σ₁ σ₂) := by rwa [closure_Ioo hz.lt.ne]
  have hne : (𝓝[Ioo σ₁ σ₂] φ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto z (𝓝[Ioo σ₁ σ₂] φ) (𝓝 (z φ)) :=
    (hz.continuousOn φ hφ).mono_left (nhdsWithin_mono φ Ioo_subset_Icc_self)
  exact le_of_tendsto htend (eventually_mem_nhdsWithin.mono fun _ ht ↦ (hz.neg_on_Ioo ht).le)

theorem left_nonpos (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) : z σ₁ ≤ 0 :=
  hz.nonpos_on_Icc (left_mem_Icc.mpr hz.lt.le)

theorem right_nonpos (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) : z σ₂ ≤ 0 :=
  hz.nonpos_on_Icc (right_mem_Icc.mpr hz.lt.le)

theorem hasDerivAt (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ}
    (hφ : φ ∈ Ioo σ₁ σ₂) : HasDerivAt z (h φ - c - q φ / z φ) φ := hz.2.2.2 φ hφ

theorem differentiableAt (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ}
    (hφ : φ ∈ Ioo σ₁ σ₂) : DifferentiableAt ℝ z φ := (hz.hasDerivAt hφ).differentiableAt

theorem deriv_eq (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ}
    (hφ : φ ∈ Ioo σ₁ σ₂) : deriv z φ = h φ - c - q φ / z φ := (hz.hasDerivAt hφ).deriv

/-- Energy-derivative identity `(z² / 2)' = (h - c) * z - q` on `(σ₁, σ₂)`. -/
theorem hasDerivAt_sq_div_two (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ}
    (hφ : φ ∈ Ioo σ₁ σ₂) :
    HasDerivAt (fun t ↦ z t ^ 2 / 2) ((h φ - c) * z φ - q φ) φ := by
  have hz_ne : z φ ≠ 0 := hz.ne_zero_on_Ioo hφ
  refine (((hz.hasDerivAt hφ).pow 2).div_const 2).congr_deriv ?_
  field_simp [hz_ne]
  ring

/-- Integrated energy identity `z(b)² / 2 - z(a)² / 2 = ∫ t in a..b, ((h t - c) * z t - q t)`
for all `a ≤ b` in `[σ₁, σ₂]`, valid up to both endpoints `σ₁` and `σ₂`. -/
theorem sq_div_two_sub_eq_integral (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    {a b : ℝ} (ha : σ₁ ≤ a) (hab : a ≤ b) (hb : b ≤ σ₂) :
    z b ^ 2 / 2 - z a ^ 2 / 2 = ∫ t in a..b, ((h t - c) * z t - q t) := by
  have hsub : Icc a b ⊆ Icc σ₁ σ₂ := fun _ ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hF_cont : ContinuousOn (fun t ↦ z t ^ 2 / 2) (Icc a b) :=
    ((hz.continuousOn.mono hsub).pow 2).div_const 2
  have hg_cont : ContinuousOn (fun t ↦ (h t - c) * z t - q t) (Icc a b) :=
    (((hh.mono hsub).sub continuousOn_const).mul (hz.continuousOn.mono hsub)).sub (hq.mono hsub)
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivWithinAt (fun s ↦ z s ^ 2 / 2) ((h t - c) * z t - q t) (Ioi t) t := fun t ht ↦
    (hz.hasDerivAt_sq_div_two ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).hasDerivWithinAt
  rw [← uIcc_of_le hab] at hF_cont
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont
    (fun t ht ↦ by rw [min_eq_left hab, max_eq_right hab] at ht; exact hderiv t ht)
    (hg_cont.intervalIntegrable_of_Icc hab)).symm

/-- Integral equation on any compact interior subinterval `[a, b] ⊂ (σ₁, σ₂)`. -/
theorem integral_eq_sub (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    {a b : ℝ} (ha : σ₁ < a) (hab : a ≤ b) (hb : b < σ₂) :
    z b - z a = ∫ t in a..b, (h t - c - q t / z t) := by
  have hsub : Icc a b ⊆ Icc σ₁ σ₂ := fun _ ht ↦ ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hsub_oo : Icc a b ⊆ Ioo σ₁ σ₂ := fun _ ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hf_cont : ContinuousOn (fun t ↦ h t - c - q t / z t) (Icc a b) :=
    ((hh.mono hsub).sub continuousOn_const).sub
      ((hq.mono hsub).div (hz.continuousOn.mono hsub) fun t ht ↦ hz.ne_zero_on_Ioo (hsub_oo ht))
  have hz_cont : ContinuousOn z (uIcc a b) := by
    rw [uIcc_of_le hab]; exact hz.continuousOn.mono hsub
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right hz_cont (fun t ht ↦ ?_)
    (hf_cont.intervalIntegrable_of_Icc hab)).symm
  rw [min_eq_left hab, max_eq_right hab] at ht
  exact (hz.hasDerivAt ⟨ha.trans ht.1, ht.2.trans hb⟩).hasDerivWithinAt

/-- Congruence of `ODE.IsSingularFirstOrderNegSol` under pointwise agreement on `Ioo`/`Icc`. -/
theorem congr_eqOn (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z)
    (hq : EqOn q q' (Ioo σ₁ σ₂)) (hh : EqOn h h' (Ioo σ₁ σ₂)) (hzz' : EqOn z z' (Icc σ₁ σ₂)) :
    IsSingularFirstOrderNegSol q' h' σ₁ σ₂ c z' := by
  refine ⟨hz.lt, hz.continuousOn.congr hzz'.symm,
    fun φ hφ ↦ by rw [← hzz' (Ioo_subset_Icc_self hφ)]; exact hz.neg_on_Ioo hφ, fun φ hφ ↦ ?_⟩
  have hmem : Ioo σ₁ σ₂ ∈ 𝓝 φ := isOpen_Ioo.mem_nhds hφ
  refine (hz.hasDerivAt hφ).congr_of_eventuallyEq (Filter.mem_of_superset hmem fun t ht ↦
    (hzz' (Ioo_subset_Icc_self ht)).symm) |>.congr_deriv ?_
  rw [← hh hφ, ← hq hφ, ← hzz' (Ioo_subset_Icc_self hφ)]

/-- Restriction of a negative solution to a subinterval `[τ₁, τ₂] ⊆ [σ₁, σ₂]`. -/
theorem restrict_Icc (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {τ₁ τ₂ : ℝ}
    (hτ₁ : σ₁ ≤ τ₁) (hτ : τ₁ < τ₂) (hτ₂ : τ₂ ≤ σ₂) :
    IsSingularFirstOrderNegSol q h τ₁ τ₂ c z :=
  ⟨hτ, hz.continuousOn.mono (Icc_subset_Icc hτ₁ hτ₂),
    fun _ hφ ↦ hz.neg_on_Ioo ⟨hτ₁.trans_lt hφ.1, hφ.2.trans_le hτ₂⟩,
    fun _ hφ ↦ hz.hasDerivAt ⟨hτ₁.trans_lt hφ.1, hφ.2.trans_le hτ₂⟩⟩

/-- Spatial shift `φ ↦ z (φ + τ)` on `(σ₁ - τ, σ₂ - τ)`. -/
theorem shift (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (τ : ℝ) :
    IsSingularFirstOrderNegSol (fun φ ↦ q (φ + τ)) (fun φ ↦ h (φ + τ)) (σ₁ - τ) (σ₂ - τ) c
      (fun φ ↦ z (φ + τ)) := by
  have hmaps_Icc : MapsTo (fun φ : ℝ ↦ φ + τ) (Icc (σ₁ - τ) (σ₂ - τ)) (Icc σ₁ σ₂) :=
    fun _ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hmaps_Ioo : MapsTo (fun φ : ℝ ↦ φ + τ) (Ioo (σ₁ - τ) (σ₂ - τ)) (Ioo σ₁ σ₂) :=
    fun _ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  refine ⟨by linarith [hz.lt],
    hz.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps_Icc,
    fun φ hφ ↦ hz.neg_on_Ioo (hmaps_Ioo hφ), fun φ hφ ↦ ?_⟩
  simpa only [Function.comp_def, one_mul, mul_one] using
    (hz.hasDerivAt (hmaps_Ioo hφ)).comp φ ((hasDerivAt_id' φ).add_const τ)

/-- Spatial translation `φ ↦ z (φ - τ)` on `(σ₁ + τ, σ₂ + τ)`. -/
theorem translate (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (τ : ℝ) :
    IsSingularFirstOrderNegSol (fun φ ↦ q (φ - τ)) (fun φ ↦ h (φ - τ)) (σ₁ + τ) (σ₂ + τ) c
      (fun φ ↦ z (φ - τ)) := by
  have h1 := hz.shift (-τ)
  rw [show σ₁ - -τ = σ₁ + τ by ring, show σ₂ - -τ = σ₂ + τ by ring] at h1
  simpa only [sub_eq_add_neg] using h1

/-- Constant shift of `(h, c)` by `k`: `(h + k) - (c + k) = h - c`. -/
theorem affine_shift (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (k : ℝ) :
    IsSingularFirstOrderNegSol q (fun φ ↦ h φ + k) σ₁ σ₂ (c + k) z :=
  ⟨hz.lt, hz.continuousOn, hz.2.2.1, fun φ hφ ↦ (hz.hasDerivAt hφ).congr_deriv (by ring)⟩

end IsSingularFirstOrderNegSol

/-- Equivalence transferring `ODE.IsSingularFirstOrderNegSol` under `EqOn` agreement. -/
theorem isSingularFirstOrderNegSol_congr {q q' h h' : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z z' : ℝ → ℝ}
    (hq : EqOn q q' (Ioo σ₁ σ₂)) (hh : EqOn h h' (Ioo σ₁ σ₂)) (hzz' : EqOn z z' (Icc σ₁ σ₂)) :
    IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ↔ IsSingularFirstOrderNegSol q' h' σ₁ σ₂ c z' :=
  ⟨fun hz ↦ hz.congr_eqOn hq hh hzz', fun hz' ↦ hz'.congr_eqOn hq.symm hh.symm hzz'.symm⟩

/-- Shift invariance equivalence for `ODE.IsSingularFirstOrderNegSol`. -/
theorem isSingularFirstOrderNegSol_shift_iff {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ} (τ : ℝ) :
    IsSingularFirstOrderNegSol (fun φ ↦ q (φ + τ)) (fun φ ↦ h (φ + τ)) (σ₁ - τ) (σ₂ - τ) c
      (fun φ ↦ z (φ + τ)) ↔ IsSingularFirstOrderNegSol q h σ₁ σ₂ c z := by
  refine ⟨fun hshift ↦ ?_, fun hz ↦ hz.shift τ⟩
  have h1 := hshift.shift (-τ)
  rw [show σ₁ - τ - -τ = σ₁ by ring, show σ₂ - τ - -τ = σ₂ by ring] at h1
  simpa only [neg_add_cancel_right] using h1

/-- Translation invariance equivalence for `ODE.IsSingularFirstOrderNegSol`. -/
theorem isSingularFirstOrderNegSol_translate_iff {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ}
    (τ : ℝ) :
    IsSingularFirstOrderNegSol (fun φ ↦ q (φ - τ)) (fun φ ↦ h (φ - τ)) (σ₁ + τ) (σ₂ + τ) c
      (fun φ ↦ z (φ - τ)) ↔ IsSingularFirstOrderNegSol q h σ₁ σ₂ c z := by
  have h := isSingularFirstOrderNegSol_shift_iff (q := q) (h := h) (σ₁ := σ₁) (σ₂ := σ₂)
    (c := c) (z := z) (-τ)
  rw [show σ₁ - -τ = σ₁ + τ by ring, show σ₂ - -τ = σ₂ + τ by ring] at h
  simpa only [sub_eq_add_neg] using h

/-- Constant affine-shift invariance `(h + k, c + k)` for `ODE.IsSingularFirstOrderNegSol`. -/
theorem isSingularFirstOrderNegSol_affine_shift_iff {q h : ℝ → ℝ} {σ₁ σ₂ c k : ℝ} {z : ℝ → ℝ} :
    IsSingularFirstOrderNegSol q (fun φ ↦ h φ + k) σ₁ σ₂ (c + k) z ↔
      IsSingularFirstOrderNegSol q h σ₁ σ₂ c z := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz.affine_shift k⟩
  have h1 := hz.affine_shift (-k)
  rw [show c + k + -k = c by ring] at h1
  simpa only [add_neg_cancel_right] using h1

end SolutionPredicate

/-! ## 2. Barrier Comparison, Leftward Non-Crossing, and Right-Endpoint Uniqueness -/

section Comparison

/-- Core `sInf` crossing exclusion: if `d` is continuous on `[a, b]` with `d a > 0` and
`0 ≤ d' t` on `(a, b)` whenever `0 < d t`, then `d b > 0`. -/
theorem pos_of_left_pos_of_deriv_nonneg {a b : ℝ} {d d' : ℝ → ℝ}
    (hab : a < b) (hd_cont : ContinuousOn d (Icc a b))
    (hd_deriv : ∀ t ∈ Ioo a b, HasDerivAt d (d' t) t)
    (hd_nonneg : ∀ t ∈ Ioo a b, 0 < d t → 0 ≤ d' t) (ha : 0 < d a) : 0 < d b := by
  by_contra hb_le
  push Not at hb_le
  let S : Set ℝ := Icc a b ∩ d ⁻¹' Iic 0
  have hS_closed : IsClosed S := hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr hab.le, hb_le⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_gt : a < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
    have hd_le : d a ≤ 0 := heq ▸ htstar_mem.2
    linarith
  have hd_mono : MonotoneOn d (Icc a tstar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d') (convex_Icc a tstar)
      (hd_cont.mono (Icc_subset_Icc_right htstar_mem.1.2)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd_deriv t ⟨ht.1, ht.2.trans_le htstar_mem.1.2⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le htstar_mem.1.2⟩
      have hdt_pos : 0 < d t := by
        by_contra hle
        push Not at hle
        exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans htstar_mem.1.2⟩, hle⟩)
      exact hd_nonneg t ht_ab hdt_pos
  have hd_le : d a ≤ d tstar :=
    hd_mono (left_mem_Icc.mpr htstar_gt.le) (right_mem_Icc.mpr htstar_gt.le) htstar_gt.le
  have htstar_le : d tstar ≤ 0 := htstar_mem.2
  linarith

private lemma barrier_diff_nonneg {q h c y z y' z' : ℝ}
    (hy_neg : y < 0) (hz_neg : z < 0) (hq : 0 ≤ q) (hzy : z < y)
    (hy_ge : h - c - q / y ≤ y') (hz_le : z' ≤ h - c - q / z) : 0 ≤ y' - z' := by
  have hdiff_eq : (h - c - q / y) - (h - c - q / z) = q * (y - z) / (y * z) := by
    field_simp [hy_neg.ne, hz_neg.ne]
    ring
  have hq_nonneg : 0 ≤ q * (y - z) / (y * z) :=
    div_nonneg (mul_nonneg hq (sub_pos.mpr hzy).le) (mul_pos_of_neg_of_neg hy_neg hz_neg).le
  linarith

/-- **Backward barrier comparison on `[a, b]`**: if `y, z` are continuous on `[a, b]`, negative and
differentiable on `(a, b)`, `q ≥ 0` on `(a, b)`, `y' ≥ h - c - q / y` and `z' ≤ h - c - q / z`
on `(a, b)`, and `y b ≤ z b`, then `y φ ≤ z φ` for all `φ ∈ [a, b]`. -/
theorem le_of_barrier_right {q h : ℝ → ℝ} {a b c : ℝ} {y z y' z' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hz_cont : ContinuousOn z (Icc a b))
    (hy_neg : ∀ φ ∈ Ioo a b, y φ < 0) (hz_neg : ∀ φ ∈ Ioo a b, z φ < 0)
    (hy_deriv : ∀ φ ∈ Ioo a b, HasDerivAt y (y' φ) φ)
    (hz_deriv : ∀ φ ∈ Ioo a b, HasDerivAt z (z' φ) φ)
    (hq : ∀ φ ∈ Ioo a b, 0 ≤ q φ)
    (hy_ge : ∀ φ ∈ Ioo a b, h φ - c - q φ / y φ ≤ y' φ)
    (hz_le : ∀ φ ∈ Ioo a b, z' φ ≤ h φ - c - q φ / z φ)
    (hright : y b ≤ z b) :
    ∀ φ ∈ Icc a b, y φ ≤ z φ := by
  intro φ hφ
  rcases eq_or_lt_of_le hφ.2 with rfl | hφ_lt
  · exact hright
  by_contra hnot
  push Not at hnot
  have hIoo_sub : Ioo φ b ⊆ Ioo a b := Ioo_subset_Ioo_left hφ.1
  have hpos := pos_of_left_pos_of_deriv_nonneg hφ_lt
    ((hy_cont.sub hz_cont).mono (Icc_subset_Icc_left hφ.1))
    (fun t ht ↦ (hy_deriv t (hIoo_sub ht)).sub (hz_deriv t (hIoo_sub ht)))
    (fun t ht hdt ↦ barrier_diff_nonneg (hy_neg t (hIoo_sub ht)) (hz_neg t (hIoo_sub ht))
      (hq t (hIoo_sub ht)) (sub_pos.mp hdt) (hy_ge t (hIoo_sub ht)) (hz_le t (hIoo_sub ht)))
    (sub_pos.mpr hnot)
  dsimp only [Pi.sub_apply] at hpos
  linarith

namespace IsSingularFirstOrderNegSol

/-- Lower barrier comparison on a subinterval `[a, b] ⊆ [σ₁, σ₂]` from right-endpoint ordering. -/
theorem le_of_barrier_right {q h : ℝ → ℝ} {σ₁ σ₂ c a b : ℝ} {z y y' : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (ha : σ₁ ≤ a) (hb : b ≤ σ₂)
    (hy_cont : ContinuousOn y (Icc a b)) (hy_neg : ∀ φ ∈ Ioo a b, y φ < 0)
    (hy_deriv : ∀ φ ∈ Ioo a b, HasDerivAt y (y' φ) φ)
    (hq : ∀ φ ∈ Ioo a b, 0 ≤ q φ)
    (hy_ge : ∀ φ ∈ Ioo a b, h φ - c - q φ / y φ ≤ y' φ)
    (hright : y b ≤ z b) :
    ∀ φ ∈ Icc a b, y φ ≤ z φ :=
  ODE.le_of_barrier_right hy_cont (hz.continuousOn.mono (Icc_subset_Icc ha hb))
    hy_neg (fun _ hφ ↦ hz.neg_on_Ioo ⟨ha.trans_lt hφ.1, hφ.2.trans_le hb⟩)
    hy_deriv (fun _ hφ ↦ hz.hasDerivAt ⟨ha.trans_lt hφ.1, hφ.2.trans_le hb⟩)
    hq hy_ge (fun _ _ ↦ le_rfl) hright

/-- Upper barrier comparison on a subinterval `[a, b] ⊆ [σ₁, σ₂]` from right-endpoint ordering. -/
theorem ge_of_barrier_right {q h : ℝ → ℝ} {σ₁ σ₂ c a b : ℝ} {z y y' : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (ha : σ₁ ≤ a) (hb : b ≤ σ₂)
    (hy_cont : ContinuousOn y (Icc a b)) (hy_neg : ∀ φ ∈ Ioo a b, y φ < 0)
    (hy_deriv : ∀ φ ∈ Ioo a b, HasDerivAt y (y' φ) φ)
    (hq : ∀ φ ∈ Ioo a b, 0 ≤ q φ)
    (hy_le : ∀ φ ∈ Ioo a b, y' φ ≤ h φ - c - q φ / y φ)
    (hright : z b ≤ y b) :
    ∀ φ ∈ Icc a b, z φ ≤ y φ :=
  ODE.le_of_barrier_right (hz.continuousOn.mono (Icc_subset_Icc ha hb)) hy_cont
    (fun _ hφ ↦ hz.neg_on_Ioo ⟨ha.trans_lt hφ.1, hφ.2.trans_le hb⟩) hy_neg
    (fun _ hφ ↦ hz.hasDerivAt ⟨ha.trans_lt hφ.1, hφ.2.trans_le hb⟩) hy_deriv
    hq (fun _ _ ↦ le_rfl) hy_le hright

/-- Lower barrier comparison on the full interval `[σ₁, σ₂]` from `y σ₂ ≤ z σ₂`. -/
theorem le_on_Icc_of_barrier_right {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z y y' : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z)
    (hy_cont : ContinuousOn y (Icc σ₁ σ₂)) (hy_neg : ∀ φ ∈ Ioo σ₁ σ₂, y φ < 0)
    (hy_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt y (y' φ) φ)
    (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ)
    (hy_ge : ∀ φ ∈ Ioo σ₁ σ₂, h φ - c - q φ / y φ ≤ y' φ)
    (hright : y σ₂ ≤ z σ₂) :
    ∀ φ ∈ Icc σ₁ σ₂, y φ ≤ z φ :=
  hz.le_of_barrier_right le_rfl le_rfl hy_cont hy_neg hy_deriv hq hy_ge hright

/-- Upper barrier comparison on the full interval `[σ₁, σ₂]` from `z σ₂ ≤ y σ₂`. -/
theorem ge_on_Icc_of_barrier_right {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z y y' : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z)
    (hy_cont : ContinuousOn y (Icc σ₁ σ₂)) (hy_neg : ∀ φ ∈ Ioo σ₁ σ₂, y φ < 0)
    (hy_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt y (y' φ) φ)
    (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ)
    (hy_le : ∀ φ ∈ Ioo σ₁ σ₂, y' φ ≤ h φ - c - q φ / y φ)
    (hright : z σ₂ ≤ y σ₂) :
    ∀ φ ∈ Icc σ₁ σ₂, z φ ≤ y φ :=
  hz.ge_of_barrier_right le_rfl le_rfl hy_cont hy_neg hy_deriv hq hy_le hright

end IsSingularFirstOrderNegSol

/-- **Forward strict barrier comparison from `z a < y a`**: if `y' > h - c - q / y`,
`z' ≤ h - c - q / z`, `q ≥ 0`, and `z a < y a`, then `z φ < y φ` for all `φ ∈ [a, b]`. -/
theorem lt_on_Icc_of_barrier_left_of_lt {q h : ℝ → ℝ} {a b c : ℝ} {y z y' z' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hz_cont : ContinuousOn z (Icc a b))
    (hy_neg : ∀ φ ∈ Ioo a b, y φ < 0) (hz_neg : ∀ φ ∈ Ioo a b, z φ < 0)
    (hy_deriv : ∀ φ ∈ Ioo a b, HasDerivAt y (y' φ) φ)
    (hz_deriv : ∀ φ ∈ Ioo a b, HasDerivAt z (z' φ) φ)
    (hq : ∀ φ ∈ Ioo a b, 0 ≤ q φ)
    (hy_gt : ∀ φ ∈ Ioo a b, h φ - c - q φ / y φ < y' φ)
    (hz_le : ∀ φ ∈ Ioo a b, z' φ ≤ h φ - c - q φ / z φ)
    (hleft : z a < y a) :
    ∀ φ ∈ Icc a b, z φ < y φ := by
  intro φ hφ
  rcases eq_or_lt_of_le hφ.1 with rfl | ha_lt
  · exact hleft
  have hIoo_sub : Ioo a φ ⊆ Ioo a b := Ioo_subset_Ioo_right hφ.2
  have hpos := pos_of_left_pos_of_deriv_nonneg ha_lt
    ((hy_cont.sub hz_cont).mono (Icc_subset_Icc_right hφ.2))
    (fun t ht ↦ (hy_deriv t (hIoo_sub ht)).sub (hz_deriv t (hIoo_sub ht)))
    (fun t ht hdt ↦ barrier_diff_nonneg (hy_neg t (hIoo_sub ht)) (hz_neg t (hIoo_sub ht))
      (hq t (hIoo_sub ht)) (sub_pos.mp hdt) (hy_gt t (hIoo_sub ht)).le (hz_le t (hIoo_sub ht)))
    (sub_pos.mpr hleft)
  dsimp only [Pi.sub_apply] at hpos
  linarith

/-- **Forward strict barrier comparison from `z a ≤ y a`** when `z' < y'` right of `a`:
yields `z φ < y φ` for all `φ ∈ (a, b]`. -/
theorem lt_on_Ioc_of_barrier_left {q h : ℝ → ℝ} {a b c : ℝ} {y z y' z' : ℝ → ℝ}
    (hab : a < b) (hy_cont : ContinuousOn y (Icc a b)) (hz_cont : ContinuousOn z (Icc a b))
    (hy_neg : ∀ φ ∈ Ioo a b, y φ < 0) (hz_neg : ∀ φ ∈ Ioo a b, z φ < 0)
    (hy_deriv : ∀ φ ∈ Ioo a b, HasDerivAt y (y' φ) φ)
    (hz_deriv : ∀ φ ∈ Ioo a b, HasDerivAt z (z' φ) φ)
    (hq : ∀ φ ∈ Ioo a b, 0 ≤ q φ)
    (hy_gt : ∀ φ ∈ Ioo a b, h φ - c - q φ / y φ < y' φ)
    (hz_le : ∀ φ ∈ Ioo a b, z' φ ≤ h φ - c - q φ / z φ)
    (hleft : z a ≤ y a) (hright_deriv : ∀ᶠ φ in 𝓝[>] a, z' φ < y' φ) :
    ∀ φ ∈ Ioc a b, z φ < y φ := by
  rcases hleft.lt_or_eq with hlt | heq
  · exact fun φ hφ ↦ lt_on_Icc_of_barrier_left_of_lt hy_cont hz_cont hy_neg hz_neg
      hy_deriv hz_deriv hq hy_gt hz_le hlt φ (Ioc_subset_Icc_self hφ)
  · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hright_deriv
    let s : ℝ := min (a + δ / 2) ((a + b) / 2)
    have has : a < s := lt_min (by linarith) (by linarith)
    have hsb : s < b := (min_le_right _ _).trans_lt (by linarith)
    have hs_mem : ∀ t ∈ Ioo a s, z' t < y' t := fun t ht ↦
      hδ_sub ⟨by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
                 linarith [ht.2, min_le_left (a + δ / 2) ((a + b) / 2)], ht.1⟩
    have hsub_lt : ∀ t ∈ Ioc a s, z t < y t := fun t ht ↦ by
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ y r - z r)
        (fun r ↦ y' r - z' r) ht.1 ((hy_cont.sub hz_cont).mono (Icc_subset_Icc_right
          (ht.2.trans hsb.le))) (fun r hr ↦ (hy_deriv r ⟨hr.1, hr.2.trans_le
          (ht.2.trans hsb.le)⟩).sub (hz_deriv r ⟨hr.1, hr.2.trans_le (ht.2.trans hsb.le)⟩))
      have hpos : 0 < ((y t - z t) - (y a - z a)) / (t - a) := by
        rw [← hξ_eq]; exact sub_pos.mpr (hs_mem ξ ⟨hξ_mem.1, hξ_mem.2.trans_le ht.2⟩)
      have hsub_pos := (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp hpos
      linarith [heq]
    have hs_lt : z s < y s := hsub_lt s ⟨has, le_rfl⟩
    intro φ hφ
    rcases le_or_gt φ s with hle | hgt
    · exact hsub_lt φ ⟨hφ.1, hle⟩
    · have hIcc_sb : Icc s b ⊆ Icc a b := Icc_subset_Icc_left has.le
      have hIoo_sb : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left has.le
      exact lt_on_Icc_of_barrier_left_of_lt (hy_cont.mono hIcc_sb) (hz_cont.mono hIcc_sb)
        (fun t ht ↦ hy_neg t (hIoo_sb ht)) (fun t ht ↦ hz_neg t (hIoo_sb ht))
        (fun t ht ↦ hy_deriv t (hIoo_sb ht)) (fun t ht ↦ hz_deriv t (hIoo_sb ht))
        (fun t ht ↦ hq t (hIoo_sb ht)) (fun t ht ↦ hy_gt t (hIoo_sb ht))
        (fun t ht ↦ hz_le t (hIoo_sb ht)) hs_lt φ ⟨hgt.le, hφ.2⟩

/-- **Uniqueness from common right-endpoint value**: if `z₁` and `z₂` are negative solutions for
the same `c` with `0 ≤ q` on `(σ₁, σ₂)` and `z₁ σ₂ = z₂ σ₂`, then `z₁ = z₂` on `[σ₁, σ₂]`. -/
theorem eqOn_Icc_of_right_eq {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₂)
    (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ) (hright : z₁ σ₂ = z₂ σ₂) :
    EqOn z₁ z₂ (Icc σ₁ σ₂) := by
  let w : ℝ → ℝ := fun φ ↦ (z₁ φ - z₂ φ) ^ 2
  let w' : ℝ → ℝ := fun φ ↦
    2 * (z₁ φ - z₂ φ) * ((h φ - c - q φ / z₁ φ) - (h φ - c - q φ / z₂ φ))
  have hw_cont : ContinuousOn w (Icc σ₁ σ₂) := (hz₁.continuousOn.sub hz₂.continuousOn).pow 2
  have hw_mono : MonotoneOn w (Icc σ₁ σ₂) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := w') (convex_Icc σ₁ σ₂) hw_cont
      (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
    · rw [interior_Icc] at hφ
      have hd : HasDerivAt w (w' φ) φ := by
        have hsub := ((hz₁.hasDerivAt hφ).sub (hz₂.hasDerivAt hφ)).pow 2
        refine hsub.congr_deriv ?_
        dsimp only [w', Pi.sub_apply]
        ring
      exact hd.hasDerivWithinAt
    · rw [interior_Icc] at hφ
      have heq : w' φ = 2 * q φ * (z₁ φ - z₂ φ) ^ 2 / (z₁ φ * z₂ φ) := by
        dsimp only [w']; field_simp [hz₁.ne_zero_on_Ioo hφ, hz₂.ne_zero_on_Ioo hφ]; ring
      rw [heq]
      exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le (hq φ hφ)) (sq_nonneg _))
        (mul_pos_of_neg_of_neg (hz₁.neg_on_Ioo hφ) (hz₂.neg_on_Ioo hφ)).le
  intro φ hφ
  have hle : w φ ≤ w σ₂ := hw_mono hφ (right_mem_Icc.mpr hz₁.lt.le) hφ.2
  have hw_zero : w σ₂ = 0 := by simp [w, hright]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hw_zero) (sq_nonneg _)))

/-- **Uniqueness at `σ₂` with zero right-endpoint value**: two negative solutions for the same `c`
vanishing at `σ₂` (with `0 ≤ q` on `(σ₁, σ₂)`) coincide on `[σ₁, σ₂]`. -/
theorem eqOn_Icc_of_right_zero {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₂)
    (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ) (hz₁_zero : z₁ σ₂ = 0) (hz₂_zero : z₂ σ₂ = 0) :
    EqOn z₁ z₂ (Icc σ₁ σ₂) :=
  eqOn_Icc_of_right_eq hz₁ hz₂ hq (hz₁_zero.trans hz₂_zero.symm)

/-- **Weak monotonicity in `(c, z σ₂)`**: if `c₁ ≤ c₂` and `z₁ σ₂ ≤ z₂ σ₂` (with `0 ≤ q` on
`(σ₁, σ₂)`), then `z₁ φ ≤ z₂ φ` on `[σ₁, σ₂]`. -/
theorem le_on_Icc_of_right_le {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₁ z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₂ z₂)
    (hc : c₁ ≤ c₂) (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ) (hright : z₁ σ₂ ≤ z₂ σ₂) :
    ∀ φ ∈ Icc σ₁ σ₂, z₁ φ ≤ z₂ φ :=
  hz₂.le_on_Icc_of_barrier_right hz₁.continuousOn (fun _ hφ ↦ hz₁.neg_on_Ioo hφ)
    (fun _ hφ ↦ hz₁.hasDerivAt hφ) hq (fun _ _ ↦ by linarith) hright

/-- **Strict comparison on `(σ₁, σ₂]` from strict right-endpoint separation** when `c₁ ≤ c₂`
and `q` is continuous and nonnegative on `(σ₁, σ₂)`. -/
theorem lt_on_Ioc_of_right_lt {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₁ z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₂ z₂)
    (hc : c₁ ≤ c₂) (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ) (hq_cont : ContinuousOn q (Ioo σ₁ σ₂))
    (hright : z₁ σ₂ < z₂ σ₂) :
    ∀ φ ∈ Ioc σ₁ σ₂, z₁ φ < z₂ φ := by
  have hle := le_on_Icc_of_right_le hz₁ hz₂ hc hq hright.le
  intro φ hφ
  rcases eq_or_lt_of_le hφ.2 with rfl | hφ_lt
  · exact hright
  refine lt_of_le_of_ne (hle φ (Ioc_subset_Icc_self hφ)) fun heq ↦ ?_
  have hco : ∀ b ∈ Ioo φ σ₂, EqOn z₁ z₂ (Icc φ b) := fun b hb ↦ by
    have hIcc_oo : Icc φ b ⊆ Ioo σ₁ σ₂ := fun _ ht ↦ ⟨hφ.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    obtain ⟨tm, htm_mem, htm_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨φ, left_mem_Icc.mpr hb.1.le⟩ (hz₂.continuousOn.mono (Icc_subset_Icc hφ.1.le hb.2.le))
    let δ : ℝ := -(z₂ tm)
    have hδ_pos : 0 < δ := neg_pos.mpr (hz₂.neg_on_Ioo (hIcc_oo htm_mem))
    obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq_cont.mono hIcc_oo)
    let Q : ℝ := max Q₀ 0
    let K : ℝ := Q / δ ^ 2
    let d : ℝ → ℝ := z₂ - z₁
    have hd_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := φ) (b := b) (C := K)
      (E := d) ((hz₂.continuousOn.sub hz₁.continuousOn).mono (Icc_subset_Icc hφ.1.le hb.2.le))
      (fun t ht ↦ (hz₂.differentiableAt ⟨lt_trans hφ.1 ht.1, lt_trans ht.2 hb.2⟩).sub
        (hz₁.differentiableAt ⟨lt_trans hφ.1 ht.1, lt_trans ht.2 hb.2⟩))
      (by simp [d, heq]) (fun t ht ↦ sub_nonneg.mpr (hle t (Ioo_subset_Icc_self (hIcc_oo ht))))
      (fun t ht ↦ by
        have ht_oo : t ∈ Ioo σ₁ σ₂ := ⟨lt_trans hφ.1 ht.1, lt_trans ht.2 hb.2⟩
        have ht_cc : t ∈ Icc φ b := Ioo_subset_Icc_self ht
        rw [((hz₂.hasDerivAt ht_oo).sub (hz₁.hasDerivAt ht_oo)).deriv]
        have hmax : z₂ t ≤ z₂ tm := htm_max ht_cc
        have hle_t : z₁ t ≤ z₂ t := hle t (Ioo_subset_Icc_self ht_oo)
        have hz₁_le : z₁ t ≤ -δ := by dsimp [δ]; linarith
        have hz₂_le : z₂ t ≤ -δ := by dsimp [δ]; linarith
        have hmul_ge : δ ^ 2 ≤ z₁ t * z₂ t := by nlinarith [hδ_pos.le]
        have hq_le : q t ≤ Q := (le_abs_self _).trans
          ((by simpa [Real.norm_eq_abs] using hQ₀ t ht_cc : |q t| ≤ Q₀).trans (le_max_left _ _))
        have heq_d : (h t - c₂ - q t / z₂ t) - (h t - c₁ - q t / z₁ t) =
            (c₁ - c₂) + q t * d t / (z₁ t * z₂ t) := by
          field_simp [hz₁.ne_zero_on_Ioo ht_oo, hz₂.ne_zero_on_Ioo ht_oo]
          dsimp only [d, Pi.sub_apply]; ring
        rw [heq_d]
        have hdt_nonneg : 0 ≤ d t := sub_nonneg.mpr hle_t
        have hfrac_le : q t * d t / (z₁ t * z₂ t) ≤ K * d t := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (le_max_right Q₀ 0) hq_le (pow_pos hδ_pos 2) hmul_ge) hdt_nonneg
        linarith)
    intro t ht; have h0 := hd_zero ht; dsimp only [d, Pi.sub_apply] at h0; linarith
  have heq_Ico : ∀ t ∈ Ico φ σ₂, z₁ t = z₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · exact heq
    · exact hco ((t + σ₂) / 2) ⟨by linarith [ht.2], by linarith [ht.2]⟩ ⟨ht.1, by linarith [ht.2]⟩
  have hlim₁ : Tendsto z₁ (𝓝[Ioo φ σ₂] σ₂) (𝓝 (z₁ σ₂)) :=
    (hz₁.continuousOn σ₂ (right_mem_Icc.mpr hz₁.lt.le)).mono_left
      (nhdsWithin_mono σ₂ fun _ ht ↦ ⟨hφ.1.le.trans ht.1.le, ht.2.le⟩)
  have hlim₂ : Tendsto z₂ (𝓝[Ioo φ σ₂] σ₂) (𝓝 (z₂ σ₂)) :=
    (hz₂.continuousOn σ₂ (right_mem_Icc.mpr hz₂.lt.le)).mono_left
      (nhdsWithin_mono σ₂ fun _ ht ↦ ⟨hφ.1.le.trans ht.1.le, ht.2.le⟩)
  have hne : (𝓝[Ioo φ σ₂] σ₂).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hφ_lt]; infer_instance
  have heq_ev : z₁ =ᶠ[𝓝[Ioo φ σ₂] σ₂] z₂ :=
    eventually_mem_nhdsWithin.mono fun t (ht : t ∈ Ioo φ σ₂) ↦ heq_Ico t ⟨ht.1.le, ht.2⟩
  have hEq_lim : z₁ σ₂ = z₂ σ₂ := tendsto_nhds_unique (hlim₁.congr' heq_ev) hlim₂
  linarith

/-- **Strict comparison on `(σ₁, σ₂)` (leftward non-crossing)**: if `c₁ < c₂`, `z₁ σ₂ ≤ z₂ σ₂`,
and `0 ≤ q` on `(σ₁, σ₂)`, then `z₁ φ < z₂ φ` for every `φ ∈ (σ₁, σ₂)`. -/
theorem lt_on_Ioo_of_lt {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₁ z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₂ z₂)
    (hc : c₁ < c₂) (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ) (hright : z₁ σ₂ ≤ z₂ σ₂) :
    ∀ φ ∈ Ioo σ₁ σ₂, z₁ φ < z₂ φ := by
  have hle := le_on_Icc_of_right_le hz₁ hz₂ hc.le hq hright
  intro φ hφ
  refine lt_of_le_of_ne (hle φ (Ioo_subset_Icc_self hφ)) fun heq ↦ ?_
  let d : ℝ → ℝ := fun t ↦ z₁ t - z₂ t
  have hd_deriv : HasDerivAt d (c₂ - c₁) φ :=
    ((hz₁.hasDerivAt hφ).sub (hz₂.hasDerivAt hφ)).congr_deriv (by rw [heq]; ring)
  have hev : ∀ᶠ t in 𝓝[Ioo φ σ₂] φ, 0 < slope d φ t :=
    ((hasDerivAt_iff_tendsto_slope.mp hd_deriv).mono_left
      (nhdsWithin_mono φ fun _ (ht : _ ∈ Ioo φ σ₂) ↦ ht.1.ne')).eventually
      (Ioi_mem_nhds (sub_pos.mpr hc))
  have hne : (𝓝[Ioo φ σ₂] φ).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hφ.2]; infer_instance
  obtain ⟨t, ht_slope, ht_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have hslope_eq : slope d φ t = (z₁ t - z₂ t) / (t - φ) := by
    rw [slope_def_field, div_eq_inv_mul, mul_comm]; dsimp only [d]; rw [heq, sub_self, sub_zero]
    rw [div_eq_mul_inv]
  rw [hslope_eq] at ht_slope
  have hdt : 0 < z₁ t - z₂ t := (div_pos_iff_of_pos_right (sub_pos.mpr ht_mem.1)).mp ht_slope
  linarith [hle t ⟨(hφ.1.trans ht_mem.1).le, ht_mem.2.le⟩]

/-- **Strict separation at the left endpoint `σ₁`**: in the situation of `ODE.lt_on_Ioo_of_lt`,
if `q` is continuous on `[σ₁, σ₂]` and `z₁ σ₁ < 0`, then `z₁ σ₁ < z₂ σ₁`. -/
theorem lt_at_left_of_lt_of_neg {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₁ z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₂ z₂)
    (hc : c₁ < c₂) (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ) (hq_cont : ContinuousOn q (Icc σ₁ σ₂))
    (hright : z₁ σ₂ ≤ z₂ σ₂) (hz₁_neg : z₁ σ₁ < 0) :
    z₁ σ₁ < z₂ σ₁ := by
  have hlt_oo := lt_on_Ioo_of_lt hz₁ hz₂ hc hq hright
  have hle_left : z₁ σ₁ ≤ z₂ σ₁ := le_on_Icc_of_right_le hz₁ hz₂ hc.le hq hright σ₁
    (left_mem_Icc.mpr hz₁.lt.le)
  refine lt_of_le_of_ne hle_left fun heq ↦ ?_
  let d : ℝ → ℝ := fun t ↦ z₁ t - z₂ t
  let d' : ℝ → ℝ := fun t ↦ (c₂ - c₁) + q t * (z₁ t - z₂ t) / (z₁ t * z₂ t)
  have hlim_z₁ : Tendsto z₁ (𝓝[Ioo σ₁ σ₂] σ₁) (𝓝 (z₁ σ₁)) :=
    (hz₁.continuousOn σ₁ (left_mem_Icc.mpr hz₁.lt.le)).mono_left
      (nhdsWithin_mono σ₁ Ioo_subset_Icc_self)
  have hlim_z₂ : Tendsto z₂ (𝓝[Ioo σ₁ σ₂] σ₁) (𝓝 (z₂ σ₁)) :=
    (hz₂.continuousOn σ₁ (left_mem_Icc.mpr hz₂.lt.le)).mono_left
      (nhdsWithin_mono σ₁ Ioo_subset_Icc_self)
  have hlim_q : Tendsto q (𝓝[Ioo σ₁ σ₂] σ₁) (𝓝 (q σ₁)) :=
    (hq_cont σ₁ (left_mem_Icc.mpr hz₁.lt.le)).mono_left
      (nhdsWithin_mono σ₁ Ioo_subset_Icc_self)
  have hlim_d' : Tendsto d' (𝓝[Ioo σ₁ σ₂] σ₁) (𝓝 (c₂ - c₁)) := by
    have hmul_ne : z₁ σ₁ * z₂ σ₁ ≠ 0 := (mul_pos_of_neg_of_neg hz₁_neg (heq ▸ hz₁_neg)).ne'
    have hnum : Tendsto (fun t ↦ q t * (z₁ t - z₂ t)) (𝓝[Ioo σ₁ σ₂] σ₁) (𝓝 (q σ₁ * 0)) :=
      hlim_q.mul (by simpa [heq] using hlim_z₁.sub hlim_z₂)
    simpa [d', zero_div] using tendsto_const_nhds.add (hnum.div (hlim_z₁.mul hlim_z₂) hmul_ne)
  have hev : ∀ᶠ t in 𝓝[Ioo σ₁ σ₂] σ₁, 0 < d' t := hlim_d'.eventually (Ioi_mem_nhds (sub_pos.mpr hc))
  rw [nhdsWithin_Ioo_eq_nhdsGT hz₁.lt] at hev
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let b : ℝ := min (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)
  have hσb : σ₁ < b := lt_min (by linarith) (by linarith [hz₁.lt])
  have hb_lt : b < σ₂ := (min_le_right _ _).trans_lt (by linarith [hz₁.lt])
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope d d' hσb
    ((hz₁.continuousOn.sub hz₂.continuousOn).mono (Icc_subset_Icc_right hb_lt.le))
    (fun t ht ↦ by
      have ht_oo : t ∈ Ioo σ₁ σ₂ := ⟨ht.1, ht.2.trans hb_lt⟩
      refine ((hz₁.hasDerivAt ht_oo).sub (hz₂.hasDerivAt ht_oo)).congr_deriv ?_
      dsimp only [d']
      field_simp [hz₁.ne_zero_on_Ioo ht_oo, hz₂.ne_zero_on_Ioo ht_oo]
      ring)
  have hξ_pos : 0 < d' ξ := hδ_sub
    ⟨by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
        linarith [hξ_mem.2, min_le_left (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)], hξ_mem.1⟩
  have hdb_pos : 0 < d b := by
    have h := (div_pos_iff_of_pos_right (sub_pos.mpr hσb)).mp (hξ_eq ▸ hξ_pos)
    simpa [d, heq] using h
  linarith [sub_neg.mpr (hlt_oo b ⟨hσb, hb_lt⟩)]

/-- Strict comparison on `[σ₁, σ₂)` when `z₁ σ₁ < 0` and `c₁ < c₂`. -/
theorem lt_on_Ico_of_lt_of_neg {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₁ z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c₂ z₂)
    (hc : c₁ < c₂) (hq : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ) (hq_cont : ContinuousOn q (Icc σ₁ σ₂))
    (hright : z₁ σ₂ ≤ z₂ σ₂) (hz₁_neg : z₁ σ₁ < 0) :
    ∀ φ ∈ Ico σ₁ σ₂, z₁ φ < z₂ φ := fun φ hφ ↦ by
  rcases eq_or_lt_of_le hφ.1 with rfl | hlt
  · exact lt_at_left_of_lt_of_neg hz₁ hz₂ hc hq hq_cont hright hz₁_neg
  · exact lt_on_Ioo_of_lt hz₁ hz₂ hc hq hright φ ⟨hlt, hφ.2⟩

end Comparison

/-! ## 3. Monotone Convergence and Energy Nonvanishing -/

section MonotoneLimit

/-- Uniform bound on `|z φ₁ ^ 2 - z φ₂ ^ 2|` from `(z² / 2)' = (h - c) z - q`. -/
theorem abs_sq_sub_sq_le_of_energy_bound {q h : ℝ → ℝ} {σ₁ σ₂ c H Q M : ℝ}
    {z : ℝ → ℝ} (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hH : ∀ φ ∈ Icc σ₁ σ₂, |h φ - c| ≤ H) (hQ : ∀ φ ∈ Icc σ₁ σ₂, |q φ| ≤ Q)
    (hM : ∀ φ ∈ Icc σ₁ σ₂, -M ≤ z φ) :
    ∀ φ₁ ∈ Icc σ₁ σ₂, ∀ φ₂ ∈ Icc σ₁ σ₂,
      |z φ₁ ^ 2 - z φ₂ ^ 2| ≤ 2 * (H * M + Q) * |φ₁ - φ₂| := by
  intro φ₁ hφ₁ φ₂ hφ₂
  wlog hle : φ₁ ≤ φ₂ generalizing φ₁ φ₂
  · rw [abs_sub_comm (z φ₁ ^ 2), abs_sub_comm φ₁ φ₂]
    exact this φ₂ hφ₂ φ₁ hφ₁ (not_le.mp hle).le
  have hint_eq := hz.sq_div_two_sub_eq_integral hh hq hφ₁.1 hle hφ₂.2
  have hbound : ∀ t ∈ uIoc φ₁ φ₂, ‖(h t - c) * z t - q t‖ ≤ H * M + Q := fun t ht ↦ by
    have ht_cc : t ∈ Icc σ₁ σ₂ := by
      have ht' := uIoc_subset_uIcc ht
      rw [uIcc_of_le hle] at ht'
      exact ⟨hφ₁.1.trans ht'.1, ht'.2.trans hφ₂.2⟩
    have hzt : |z t| ≤ M := abs_le.mpr ⟨hM t ht_cc, (hz.nonpos_on_Icc ht_cc).trans (by
      have := (hM t ht_cc).trans (hz.nonpos_on_Icc ht_cc); linarith)⟩
    have hH_nn : 0 ≤ H := (abs_nonneg _).trans (hH t ht_cc)
    rw [Real.norm_eq_abs]
    calc |(h t - c) * z t - q t| ≤ |(h t - c) * z t| + |q t| := abs_sub _ _
      _ = |h t - c| * |z t| + |q t| := by rw [abs_mul]
      _ ≤ H * M + Q := add_le_add (mul_le_mul (hH t ht_cc) hzt (abs_nonneg _) hH_nn) (hQ t ht_cc)
  have hint_norm : |∫ t in φ₁..φ₂, ((h t - c) * z t - q t)| ≤ (H * M + Q) * |φ₂ - φ₁| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hsq : |z φ₁ ^ 2 - z φ₂ ^ 2| = 2 * |z φ₂ ^ 2 / 2 - z φ₁ ^ 2 / 2| := by
    rw [show z φ₁ ^ 2 - z φ₂ ^ 2 = -(2 * (z φ₂ ^ 2 / 2 - z φ₁ ^ 2 / 2)) by ring,
      abs_neg, abs_mul, abs_of_pos two_pos]
  rw [hsq, hint_eq, abs_sub_comm φ₁ φ₂]
  linarith

private lemma tendsto_integral_of_tendstoUniformlyOn {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF_cont : ∀ n, ContinuousOn (F n) (Icc a b))
    (hG_cont : ContinuousOn G (Icc a b)) (hUnif : TendstoUniformlyOn F G atTop (Icc a b)) :
    Tendsto (fun n ↦ ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, G t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (b - a + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnif η hη)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hF_int : IntervalIntegrable (F n) volume a b := (hF_cont n).intervalIntegrable_of_Icc hab
  have hG_int : IntervalIntegrable G volume a b := hG_cont.intervalIntegrable_of_Icc hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hF_int hG_int]
  have hbound : ∀ t ∈ uIoc a b, ‖F n t - G t‖ ≤ η := fun t ht ↦ by
    have ht_cc : t ∈ Icc a b := by simpa [uIcc_of_le hab] using uIoc_subset_uIcc ht
    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
    exact (hN n hn t ht_cc).le
  have hnorm : |∫ t in a..b, (F n t - G t)| ≤ η * |b - a| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hba : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
  rw [hba] at hnorm
  have hlt : η * (b - a) < ε := by
    dsimp only [η]
    calc (ε / (b - a + 1)) * (b - a) < (ε / (b - a + 1)) * (b - a + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
  linarith

/-- **Uniform convergence and energy identity for bounded monotone sequences of negative
solutions** (without assuming `z < 0` on `(σ₁, σ₂)` a priori): the pointwise limit `z` on
`[σ₁, σ₂]` is continuous and nonpositive on `[σ₁, σ₂]`, `z_n → z` uniformly on `[σ₁, σ₂]`, and
`z` satisfies the integrated energy identity up to both endpoints. -/
theorem continuousOn_and_sq_integral_of_monotone_negSol {q h : ℝ → ℝ} {σ₁ σ₂ c M : ℝ}
    {c_seq : ℕ → ℝ} {z_seq : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hc : Tendsto c_seq atTop (𝓝 c))
    (hz_sol : ∀ n, IsSingularFirstOrderNegSol q h σ₁ σ₂ (c_seq n) (z_seq n))
    (hmono : (∀ φ ∈ Icc σ₁ σ₂, Monotone (fun n ↦ z_seq n φ)) ∨
      (∀ φ ∈ Icc σ₁ σ₂, Antitone (fun n ↦ z_seq n φ)))
    (hM : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -M ≤ z_seq n φ)
    (hz_lim : ∀ φ ∈ Icc σ₁ σ₂, Tendsto (fun n ↦ z_seq n φ) atTop (𝓝 (z φ))) :
    ContinuousOn z (Icc σ₁ σ₂) ∧ TendstoUniformlyOn z_seq z atTop (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Icc σ₁ σ₂, z φ ≤ 0) ∧
      ∀ a b, σ₁ ≤ a → a ≤ b → b ≤ σ₂ →
        z b ^ 2 / 2 - z a ^ 2 / 2 = ∫ t in a..b, ((h t - c) * z t - q t) := by
  obtain ⟨H₀, hH₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto c_seq hc).subset_closedBall 0
  let C : ℝ := max R 0
  have hC_bd : ∀ n, |c_seq n| ≤ C := fun n ↦ by
    have hmem : |c_seq n| ≤ R := by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hR (mem_range_self n)
    exact hmem.trans (le_max_left _ _)
  let H : ℝ := max H₀ 0 + C
  let Q : ℝ := max Q₀ 0
  have hH_bd : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, |h φ - c_seq n| ≤ H := fun n φ hφ ↦ by
    have hhφ : |h φ| ≤ max H₀ 0 := (by simpa [Real.norm_eq_abs] using hH₀ φ hφ : |h φ| ≤ H₀).trans
      (le_max_left _ _)
    exact (abs_sub _ _).trans (add_le_add hhφ (hC_bd n))
  have hQ_bd : ∀ φ ∈ Icc σ₁ σ₂, |q φ| ≤ Q := fun φ hφ ↦
    (by simpa [Real.norm_eq_abs] using hQ₀ φ hφ : |q φ| ≤ Q₀).trans (le_max_left _ _)
  let L : ℝ := 2 * (H * M + Q)
  have hsq_lip : ∀ φ₁ ∈ Icc σ₁ σ₂, ∀ φ₂ ∈ Icc σ₁ σ₂,
      |z φ₁ ^ 2 - z φ₂ ^ 2| ≤ L * |φ₁ - φ₂| := fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
    have htend : Tendsto (fun n ↦ |z_seq n φ₁ ^ 2 - z_seq n φ₂ ^ 2|) atTop
        (𝓝 |z φ₁ ^ 2 - z φ₂ ^ 2|) :=
      (((hz_lim φ₁ hφ₁).pow 2).sub ((hz_lim φ₂ hφ₂).pow 2)).abs
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦
      abs_sq_sub_sq_le_of_energy_bound (hz_sol n) hh hq (hH_bd n) hQ_bd (hM n) φ₁ hφ₁ φ₂ hφ₂)
  have hz_nonpos : ∀ φ ∈ Icc σ₁ σ₂, z φ ≤ 0 := fun φ hφ ↦
    le_of_tendsto (hz_lim φ hφ) (Eventually.of_forall fun n ↦ (hz_sol n).nonpos_on_Icc hφ)
  have hz_sq_cont : ContinuousOn (fun φ ↦ z φ ^ 2) (Icc σ₁ σ₂) :=
    (LipschitzOnWith.of_dist_le' fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
      simpa only [Real.dist_eq] using hsq_lip φ₁ hφ₁ φ₂ hφ₂).continuousOn
  have hz_cont : ContinuousOn z (Icc σ₁ σ₂) := by
    refine hz_sq_cont.sqrt.neg.congr fun φ hφ ↦ ?_
    change z φ = -√(z φ ^ 2)
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (hz_nonpos φ hφ), neg_neg]
  have hz_unif : TendstoUniformlyOn z_seq z atTop (Icc σ₁ σ₂) := by
    rcases hmono with hinc | hdec
    · exact Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
        (fun n ↦ (hz_sol n).continuousOn) hinc hz_cont hz_lim
    · exact Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
        (fun n ↦ (hz_sol n).continuousOn) hdec hz_cont hz_lim
  refine ⟨hz_cont, hz_unif, hz_nonpos, fun a b ha hab hb ↦ ?_⟩
  have hsub : Icc a b ⊆ Icc σ₁ σ₂ := fun _ ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hF_unif : TendstoUniformlyOn (fun n t ↦ (h t - c_seq n) * z_seq n t - q t)
      (fun t ↦ (h t - c) * z t - q t) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let K_hc : ℝ := max H₀ 0 + |c| + 1
    let M_abs : ℝ := max M 0 + 1
    have hK_hc : 0 < K_hc := by positivity
    have hM_abs : 0 < M_abs := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hz_unif.mono hsub) (ε / (2 * K_hc)) (div_pos hε (by positivity)))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hc (ε / (2 * M_abs)) (div_pos hε (by positivity))
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
    have ht_cc := hsub ht
    have h1 : |h t - c| ≤ K_hc := by
      have hh_bd : |h t| ≤ max H₀ 0 :=
        (by simpa [Real.norm_eq_abs] using hH₀ t ht_cc : |h t| ≤ H₀).trans (le_max_left H₀ 0)
      calc |h t - c| ≤ |h t| + |c| := abs_sub _ _
        _ ≤ K_hc := by dsimp [K_hc]; linarith
    have h2 : |z_seq n t| ≤ M_abs := by
      have hzt := abs_le.mpr ⟨hM n t ht_cc, (hz_sol n).nonpos_on_Icc ht_cc |>.trans (by
        have := (hM n t ht_cc).trans ((hz_sol n).nonpos_on_Icc ht_cc); linarith)⟩
      have hM_le : M ≤ M_abs := (le_max_left M 0).trans (by dsimp [M_abs]; linarith)
      exact hzt.trans hM_le
    have hdz : |z t - z_seq n t| < ε / (2 * K_hc) := by
      simpa only [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn) t ht
    have hdc : |c_seq n - c| < ε / (2 * M_abs) := by
      simpa only [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [Real.dist_eq, show ((h t - c) * z t - q t) - ((h t - c_seq n) * z_seq n t - q t) =
        (h t - c) * (z t - z_seq n t) + (c_seq n - c) * z_seq n t by ring]
    calc |(h t - c) * (z t - z_seq n t) + (c_seq n - c) * z_seq n t|
      _ ≤ |h t - c| * |z t - z_seq n t| + |c_seq n - c| * |z_seq n t| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ K_hc * |z t - z_seq n t| + |c_seq n - c| * M_abs :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ < K_hc * (ε / (2 * K_hc)) + (ε / (2 * M_abs)) * M_abs :=
          add_lt_add (mul_lt_mul_of_pos_left hdz hK_hc) (mul_lt_mul_of_pos_right hdc hM_abs)
      _ = ε := by field_simp [hK_hc.ne', hM_abs.ne']; ring
  have hint_tend := tendsto_integral_of_tendstoUniformlyOn hab
    (fun n ↦ (((hh.mono hsub).sub continuousOn_const).mul
      ((hz_sol n).continuousOn.mono hsub)).sub (hq.mono hsub))
    ((((hh.mono hsub).sub continuousOn_const).mul (hz_cont.mono hsub)).sub (hq.mono hsub)) hF_unif
  have hlhs_tend : Tendsto (fun n ↦ z_seq n b ^ 2 / 2 - z_seq n a ^ 2 / 2) atTop
      (𝓝 (z b ^ 2 / 2 - z a ^ 2 / 2)) :=
    (((hz_lim b (hsub (right_mem_Icc.mpr hab))).pow 2).div_const 2).sub
      (((hz_lim a (hsub (left_mem_Icc.mpr hab))).pow 2).div_const 2)
  exact tendsto_nhds_unique
    (hlhs_tend.congr fun n ↦ (hz_sol n).sq_div_two_sub_eq_integral hh hq ha hab hb) hint_tend

/-- **Energy nonvanishing criterion**: if `z` is continuous and nonpositive on `[σ₁, σ₂]` and
satisfies the integrated energy identity `(z² / 2)' = (h - c) * z - q` with `q > 0` on
`(σ₁, σ₂)`, then `z φ < 0` for every `φ ∈ (σ₁, σ₂)`. -/
theorem neg_on_Ioo_of_sq_div_two_integral_eq {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hz_cont : ContinuousOn z (Icc σ₁ σ₂))
    (hz_nonpos : ∀ φ ∈ Ioo σ₁ σ₂, z φ ≤ 0)
    (hint : ∀ a b, σ₁ ≤ a → a ≤ b → b ≤ σ₂ →
      z b ^ 2 / 2 - z a ^ 2 / 2 = ∫ t in a..b, ((h t - c) * z t - q t)) :
    ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0 := by
  intro φ₀ hφ₀
  refine lt_of_le_of_ne (hz_nonpos φ₀ hφ₀) fun hz₀ ↦ ?_
  let g : ℝ → ℝ := fun t ↦ (h t - c) * z t - q t
  have hg_cont : ContinuousWithinAt g (Icc σ₁ σ₂) φ₀ :=
    (((hh φ₀ (Ioo_subset_Icc_self hφ₀)).sub continuousWithinAt_const).mul
      (hz_cont φ₀ (Ioo_subset_Icc_self hφ₀))).sub (hq φ₀ (Ioo_subset_Icc_self hφ₀))
  have hev : ∀ᶠ t in 𝓝[Icc σ₁ σ₂] φ₀, g t < 0 := by
    refine hg_cont.eventually (Iio_mem_nhds ?_)
    simp only [g, hz₀, mul_zero, zero_sub, neg_lt_zero]
    exact hq_pos φ₀ hφ₀
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hφ₀.1 hφ₀.2)] at hev
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev
  let φ₁ : ℝ := min (φ₀ + δ / 2) ((φ₀ + σ₂) / 2)
  have h01 : φ₀ < φ₁ := lt_min (by linarith) (by linarith [hφ₀.2])
  have h12 : φ₁ < σ₂ := (min_le_right _ _).trans_lt (by linarith [hφ₀.2])
  have hg_neg : ∀ t ∈ Icc φ₀ φ₁, g t < 0 := fun t ht ↦ hδ_sub (by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, min_le_left (φ₀ + δ / 2) ((φ₀ + σ₂) / 2)])
  have hsub : Icc φ₀ φ₁ ⊆ Icc σ₁ σ₂ := fun _ ht ↦ ⟨hφ₀.1.le.trans ht.1, ht.2.trans h12.le⟩
  have hg_cont_sub : ContinuousOn g (Icc φ₀ φ₁) :=
    (((hh.mono hsub).sub continuousOn_const).mul (hz_cont.mono hsub)).sub (hq.mono hsub)
  obtain ⟨tm, htm_mem, htm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨φ₀, left_mem_Icc.mpr h01.le⟩ hg_cont_sub
  have hint_le : ∫ t in φ₀..φ₁, g t ≤ ∫ _ in φ₀..φ₁, g tm :=
    intervalIntegral.integral_mono_on h01.le (hg_cont_sub.intervalIntegrable_of_Icc h01.le)
      intervalIntegrable_const fun t ht ↦ htm_max ht
  have hint_neg : ∫ t in φ₀..φ₁, g t < 0 := by
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    nlinarith [hg_neg tm htm_mem]
  have heq := hint φ₀ φ₁ hφ₀.1.le h01.le h12.le
  rw [hz₀] at heq
  nlinarith [sq_nonneg (z φ₁)]

/-- **Monotone convergence on `[σ₁, σ₂]`**: a monotone (increasing or decreasing) sequence `z_n`
of negative solutions with parameters `c_n → c`, uniformly bounded below (`-M ≤ z_n`), converging
pointwise on `[σ₁, σ₂]` to `z` with `z < 0` on `(σ₁, σ₂)`, converges uniformly on `[σ₁, σ₂]` to
a negative solution `z` for parameter `c`. -/
theorem tendstoUniformlyOn_Icc_of_monotone_negSol {q h : ℝ → ℝ} {σ₁ σ₂ c M : ℝ}
    {c_seq : ℕ → ℝ} {z_seq : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hc : Tendsto c_seq atTop (𝓝 c))
    (hz_sol : ∀ n, IsSingularFirstOrderNegSol q h σ₁ σ₂ (c_seq n) (z_seq n))
    (hmono : (∀ φ ∈ Icc σ₁ σ₂, Monotone (fun n ↦ z_seq n φ)) ∨
      (∀ φ ∈ Icc σ₁ σ₂, Antitone (fun n ↦ z_seq n φ)))
    (hM : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -M ≤ z_seq n φ)
    (hz_lim : ∀ φ ∈ Icc σ₁ σ₂, Tendsto (fun n ↦ z_seq n φ) atTop (𝓝 (z φ)))
    (hz_neg : ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0) :
    IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ TendstoUniformlyOn z_seq z atTop (Icc σ₁ σ₂) := by
  obtain ⟨hz_cont, hz_unif, -, -⟩ :=
    continuousOn_and_sq_integral_of_monotone_negSol hh hq hc hz_sol hmono hM hz_lim
  refine ⟨⟨hσ, hz_cont, hz_neg, fun φ hφ ↦ ?_⟩, hz_unif⟩
  let a : ℝ := (σ₁ + φ) / 2
  let b : ℝ := (φ + σ₂) / 2
  have ha : σ₁ < a := by dsimp [a]; linarith [hφ.1]
  have haφ : a < φ := by dsimp [a]; linarith [hφ.1]
  have hφb : φ < b := by dsimp [b]; linarith [hφ.2]
  have hb : b < σ₂ := by dsimp [b]; linarith [hφ.2]
  have hab : a ≤ b := (haφ.trans hφb).le
  have hsub_oo : Icc a b ⊆ Ioo σ₁ σ₂ := fun _ ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hsub_cc : Icc a b ⊆ Icc σ₁ σ₂ := hsub_oo.trans Ioo_subset_Icc_self
  obtain ⟨tm, htm_mem, htm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ (hz_cont.mono hsub_cc)
  let δ : ℝ := -(z tm) / 2
  have hδ_pos : 0 < δ := by have := hz_neg tm (hsub_oo htm_mem); dsimp [δ]; linarith
  have hz_le_neg : ∀ t ∈ Icc a b, z t ≤ -(2 * δ) := fun t ht ↦ by
    have h1 : z t ≤ z tm := htm_max ht
    have h2 : z tm = -(2 * δ) := by dsimp [δ]; ring
    linarith
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq.mono hsub_cc)
  let Q : ℝ := max Q₀ 0 + 1
  have hQ_pos : 0 < Q := by positivity
  have hQ_bd : ∀ t ∈ Icc a b, |q t| ≤ Q := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hQ₀ t ht : |q t| ≤ Q₀).trans
      (by dsimp [Q]; linarith [le_max_left Q₀ 0])
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hz_unif.mono hsub_cc) δ hδ_pos)
  have hzn_le : ∀ n ≥ N₀, ∀ t ∈ Icc a b, z_seq n t ≤ -δ := fun n hn t ht ↦ by
    have hdist : |z t - z_seq n t| < δ := by simpa only [Real.dist_eq] using hN₀ n hn t ht
    linarith [(abs_lt.mp hdist).1, hz_le_neg t ht]
  let F : ℕ → ℝ → ℝ := fun n t ↦ h t - c_seq n - q t / z_seq n t
  let G : ℝ → ℝ := fun t ↦ h t - c - q t / z t
  have hG_cont : ContinuousOn G (Icc a b) :=
    ((hh.mono hsub_cc).sub continuousOn_const).sub
      ((hq.mono hsub_cc).div (hz_cont.mono hsub_cc) fun t ht ↦ (hz_neg t (hsub_oo ht)).ne)
  have hF_unif : TendstoUniformlyOn F G atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hz_unif.mono hsub_cc) (ε * δ ^ 2 / (2 * Q)) (by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨max N₀ (max N₁ N₂), fun n hn t ht ↦ ?_⟩
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hznt : z_seq n t ≤ -δ := hzn_le n hn0 t ht
    have hzt : z t ≤ -δ := (hz_le_neg t ht).trans (by linarith)
    have hmul_ge : δ ^ 2 ≤ z_seq n t * z t := by nlinarith [hδ_pos.le]
    have hq_div : |q t / z t - q t / z_seq n t| ≤ Q * |z t - z_seq n t| / δ ^ 2 := by
      have heq : q t / z t - q t / z_seq n t = q t * (z_seq n t - z t) / (z_seq n t * z t) := by
        field_simp [(hz_neg t (hsub_oo ht)).ne, (hznt.trans_lt (neg_lt_zero.mpr hδ_pos)).ne]
      rw [heq, abs_div, abs_mul, abs_sub_comm (z_seq n t) (z t),
        abs_of_pos (lt_of_lt_of_le (pow_pos hδ_pos 2) hmul_ge)]
      exact div_le_div₀ (mul_nonneg hQ_pos.le (abs_nonneg (z t - z_seq n t)))
        (mul_le_mul_of_nonneg_right (hQ_bd t ht) (abs_nonneg _)) (pow_pos hδ_pos 2) hmul_ge
    have hdc : |c_seq n - c| < ε / 2 := by simpa only [Real.dist_eq] using hN₂ n hn2
    have hdz : |z t - z_seq n t| < ε * δ ^ 2 / (2 * Q) := by
      simpa only [Real.dist_eq] using hN₁ n hn1 t ht
    rw [Real.dist_eq, show G t - F n t = (c_seq n - c) - (q t / z t - q t / z_seq n t) by
      dsimp [F, G]; ring]
    calc |(c_seq n - c) - (q t / z t - q t / z_seq n t)|
      _ ≤ |c_seq n - c| + |q t / z t - q t / z_seq n t| := abs_sub _ _
      _ ≤ |c_seq n - c| + Q * |z t - z_seq n t| / δ ^ 2 := add_le_add le_rfl hq_div
      _ < ε / 2 + Q * (ε * δ ^ 2 / (2 * Q)) / δ ^ 2 :=
          add_lt_add hdc
            (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdz hQ_pos) (pow_pos hδ_pos 2))
      _ = ε := by field_simp [hQ_pos.ne', hδ_pos.ne']; ring
  have hz_int_eq : ∀ ψ ∈ Icc a b, z ψ - z a = ∫ t in a..ψ, G t := fun ψ hψ ↦ by
    have hsub_aψ : Icc a ψ ⊆ Icc a b := Icc_subset_Icc_right hψ.2
    have hF_unif_shift : TendstoUniformlyOn (fun n t ↦ F (n + N₀) t) G atTop (Icc a ψ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hF_unif.mono hsub_aψ) ε hε)
      refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
      exact hN (n + N₀) (hn.trans (Nat.le_add_right n N₀)) t ht
    have hF_tend : Tendsto (fun n ↦ ∫ t in a..ψ, F n t) atTop (𝓝 (∫ t in a..ψ, G t)) := by
      have hshift := tendsto_integral_of_tendstoUniformlyOn hψ.1
        (fun n ↦ ((hh.mono (hsub_aψ.trans hsub_cc)).sub continuousOn_const).sub
          ((hq.mono (hsub_aψ.trans hsub_cc)).div
            ((hz_sol (n + N₀)).continuousOn.mono (hsub_aψ.trans hsub_cc))
            fun t ht ↦ ((hzn_le (n + N₀) (Nat.le_add_left _ _) t
              (hsub_aψ ht)).trans_lt (neg_lt_zero.mpr hδ_pos)).ne))
        (hG_cont.mono hsub_aψ) hF_unif_shift
      exact (tendsto_add_atTop_iff_nat N₀).mp hshift
    have hlhs_tend : Tendsto (fun n ↦ z_seq n ψ - z_seq n a) atTop (𝓝 (z ψ - z a)) :=
      (hz_lim ψ (hsub_cc hψ)).sub (hz_lim a (hsub_cc (left_mem_Icc.mpr hab)))
    exact tendsto_nhds_unique
      (hlhs_tend.congr fun n ↦ (hz_sol n).integral_eq_sub hh hq ha hψ.1 (hψ.2.trans_lt hb))
      hF_tend
  have hprim : HasDerivAt (fun ψ ↦ z a + ∫ t in a..ψ, G t) (G φ) φ := by
    refine HasDerivAt.const_add _ (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_)
    · exact (hG_cont.mono (Icc_subset_Icc_right hφb.le)).intervalIntegrable_of_Icc haφ.le
    · exact ⟨Ioo a b, Ioo_mem_nhds haφ hφb,
        (hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    · exact hG_cont.continuousAt (Icc_mem_nhds haφ hφb)
  exact hprim.congr_of_eventuallyEq (Filter.mem_of_superset (Icc_mem_nhds haφ hφb)
    fun ψ hψ ↦ by change z ψ = z a + ∫ t in a..ψ, G t; linarith [hz_int_eq ψ hψ])

/-- **Monotone limit from `Ioo` pointwise convergence**: if `{z_n}` is monotone (increasing or
decreasing) on `[σ₁, σ₂]` and bounded below, converging pointwise on `(σ₁, σ₂)` to `z < 0`,
then extending `z` by the endpoint limits yields a negative solution `zbar` for `c` with
`z_n → zbar` uniformly on `[σ₁, σ₂]`. -/
theorem exists_tendstoUniformlyOn_Icc_of_monotone_negSol {q h : ℝ → ℝ} {σ₁ σ₂ c M : ℝ}
    {c_seq : ℕ → ℝ} {z_seq : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hc : Tendsto c_seq atTop (𝓝 c))
    (hz_sol : ∀ n, IsSingularFirstOrderNegSol q h σ₁ σ₂ (c_seq n) (z_seq n))
    (hmono : (∀ φ ∈ Icc σ₁ σ₂, Monotone (fun n ↦ z_seq n φ)) ∨
      (∀ φ ∈ Icc σ₁ σ₂, Antitone (fun n ↦ z_seq n φ)))
    (hM : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -M ≤ z_seq n φ)
    (hz_lim : ∀ φ ∈ Ioo σ₁ σ₂, Tendsto (fun n ↦ z_seq n φ) atTop (𝓝 (z φ)))
    (hz_neg : ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0) :
    ∃ zbar : ℝ → ℝ, EqOn zbar z (Ioo σ₁ σ₂) ∧ IsSingularFirstOrderNegSol q h σ₁ σ₂ c zbar ∧
      TendstoUniformlyOn z_seq zbar atTop (Icc σ₁ σ₂) := by
  have hlim_pt : ∀ φ ∈ Icc σ₁ σ₂, ∃ L, Tendsto (fun n ↦ z_seq n φ) atTop (𝓝 L) := fun φ hφ ↦ by
    rcases hmono with hinc | hdec
    · exact ⟨⨆ n, z_seq n φ, tendsto_atTop_ciSup (hinc φ hφ)
        ⟨0, by rintro _ ⟨n, rfl⟩; exact (hz_sol n).nonpos_on_Icc hφ⟩⟩
    · exact ⟨⨅ n, z_seq n φ, tendsto_atTop_ciInf (hdec φ hφ)
        ⟨-M, by rintro _ ⟨n, rfl⟩; exact hM n φ hφ⟩⟩
  classical
  choose L hL using hlim_pt
  let zbar : ℝ → ℝ := fun φ ↦ if hφoo : φ ∈ Ioo σ₁ σ₂ then z φ else
    if hφcc : φ ∈ Icc σ₁ σ₂ then L φ hφcc else 0
  have heq : EqOn zbar z (Ioo σ₁ σ₂) := fun φ hφ ↦ by simp only [zbar, hφ, ↓reduceDIte]
  have hlim_cc : ∀ φ ∈ Icc σ₁ σ₂, Tendsto (fun n ↦ z_seq n φ) atTop (𝓝 (zbar φ)) := fun φ hφ ↦ by
    by_cases hφoo : φ ∈ Ioo σ₁ σ₂
    · simp only [zbar, hφoo, ↓reduceDIte]; exact hz_lim φ hφoo
    · simp only [zbar, hφoo, ↓reduceDIte, hφ]; exact hL φ hφ
  obtain ⟨hzbar, hunif⟩ := tendstoUniformlyOn_Icc_of_monotone_negSol hσ hh hq hc hz_sol hmono hM
    hlim_cc fun φ hφ ↦ by rw [heq hφ]; exact hz_neg φ hφ
  exact ⟨zbar, heq, hzbar, hunif⟩

end MonotoneLimit

/-! ## 4. Concrete Polynomial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete polynomial negative solution `z(φ) = -φ(1 - φ)` on `(0, 1)` for `q(φ) = φ(1 - φ)`,
`h(φ) = 2φ`, and `c = 2`. -/
theorem isSingularFirstOrderNegSol_poly_witness :
    IsSingularFirstOrderNegSol (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 2
      (fun φ ↦ -(φ * (1 - φ))) := by
  refine ⟨zero_lt_one, (continuous_id.mul (continuous_const.sub continuous_id)).neg.continuousOn,
    fun φ hφ ↦ neg_neg_of_pos (mul_pos hφ.1 (sub_pos.mpr hφ.2)), fun φ hφ ↦ ?_⟩
  have hne : φ * (1 - φ) ≠ 0 := (mul_pos hφ.1 (sub_pos.mpr hφ.2)).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ -(t * (1 - t))) (2 * φ - 1) φ := by
    have h1 := ((hasDerivAt_id' φ).mul ((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id' φ))).neg
    exact h1.congr_deriv (by simp only [Pi.sub_apply]; ring)
  refine hd.congr_deriv ?_
  rw [div_neg, div_self hne]
  ring

/-- Joint non-vacuity witness satisfying all standing hypotheses (`h, q ∈ C⁰([σ₁, σ₂])`,
`q > 0` on `(σ₁, σ₂)`, `q σ₁ = q σ₂ = 0`) together with a negative solution vanishing at both
endpoints. -/
theorem exists_isSingularFirstOrderNegSol_witness :
    ∃ (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) (z : ℝ → ℝ),
      ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) ∧ q σ₁ = 0 ∧ q σ₂ = 0 ∧
      IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0 ∧ z σ₂ = 0 :=
  ⟨fun φ ↦ φ * (1 - φ), fun φ ↦ 2 * φ, 0, 1, 2, fun φ ↦ -(φ * (1 - φ)),
    (continuous_const.mul continuous_id).continuousOn,
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn,
    fun _ hφ ↦ mul_pos hφ.1 (sub_pos.mpr hφ.2), by norm_num, by norm_num,
    isSingularFirstOrderNegSol_poly_witness, by norm_num, by norm_num⟩

/-- Counterexample: the identically zero curve fails `ODE.IsSingularFirstOrderNegSol` because the
strict interior sign condition `z < 0` on `(0, 1)` fails. -/
theorem not_isSingularFirstOrderNegSol_zero_const :
    ¬ IsSingularFirstOrderNegSol (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 2 (fun _ ↦ 0) := by
  intro hz
  have hlt := hz.neg_on_Ioo (show (1 / 2 : ℝ) ∈ Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
  norm_num at hlt

/-- Counterexample: the polynomial profile `z(φ) = -φ(1 - φ)` solves the ODE only at `c = 2`, not
at `c = 0`. -/
theorem not_isSingularFirstOrderNegSol_poly_wrong_c :
    ¬ IsSingularFirstOrderNegSol (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 0
      (fun φ ↦ -(φ * (1 - φ))) := by
  intro hz
  have h12 : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hderiv1 : deriv (fun φ : ℝ ↦ -(φ * (1 - φ))) (1 / 2) = 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ -(t * (1 - t))) (2 * (1 / 2 : ℝ) - 1) (1 / 2) := by
      have h1 := ((hasDerivAt_id' (1 / 2 : ℝ)).mul
        ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 / 2 : ℝ)))).neg
      exact h1.congr_deriv (by norm_num)
    rw [hd.deriv]; norm_num
  have hderiv2 := hz.deriv_eq h12
  rw [hderiv1] at hderiv2
  norm_num at hderiv2

/-- Sharpness counterexample for `ODE.eqOn_Icc_of_right_zero`: when `q` is allowed to be negative
on `(0, 1)`, two distinct negative solutions `z₁(φ) = -(1 - φ)` and `z₂(φ) = -2(1 - φ)` can both
vanish at the right endpoint `σ₂ = 1` for the same parameter `c = 0`. -/
theorem exists_eqOn_Icc_right_zero_ne_of_neg_q :
    ∃ (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) (z₁ z₂ : ℝ → ℝ),
      ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, q φ < 0) ∧ q σ₂ = 0 ∧
      IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₁ ∧
      IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₂ ∧
      z₁ σ₂ = 0 ∧ z₂ σ₂ = 0 ∧ z₁ σ₁ ≠ z₂ σ₁ := by
  refine ⟨fun φ ↦ -2 * (1 - φ), fun _ ↦ 3, 0, 1, 0, fun φ ↦ -(1 - φ), fun φ ↦ -2 * (1 - φ),
    continuousOn_const, (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn,
    fun φ hφ ↦ by linarith [hφ.2], by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨zero_lt_one, (continuous_const.sub continuous_id).neg.continuousOn,
      fun φ hφ ↦ by linarith [hφ.2], fun φ hφ ↦ ?_⟩
    have hne : 1 - φ ≠ 0 := sub_ne_zero.mpr hφ.2.ne'
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 - t)) 1 φ :=
      (((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id' φ)).neg).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    field_simp [hne]; ring
  · refine ⟨zero_lt_one, (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn,
      fun φ hφ ↦ by linarith [hφ.2], fun φ hφ ↦ ?_⟩
    have hne : 1 - φ ≠ 0 := sub_ne_zero.mpr hφ.2.ne'
    have hd : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t)) 2 φ :=
      (((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id' φ)).const_mul (-2 : ℝ)).congr_deriv
        (by ring)
    refine hd.congr_deriv ?_
    field_simp [hne]; ring

end Witnesses

end ODE

end
