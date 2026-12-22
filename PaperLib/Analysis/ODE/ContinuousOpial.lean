/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Continuous-Time Opial Principle, Gelfand Weak Lifting, and Damped Integrating Factors

Continuous-time weak convergence principles, Gelfand-triple weak lifting and interpolation, and
infinite-dimensional 1D Banach/Hilbert AC calculus with damped integrating-factor inequalities.

## Main declarations

* `ODE.eq_of_tendsto_seq_toWeakSpace_of_exists_tendsto_norm_sub`,
  `ODE.exists_mem_tendsto_toWeakSpace_of_opial_ge`, `ODE.exists_mem_tendsto_toWeakSpace_of_opial`.
* `ContinuousLinearMap.exists_mem_tendsto_toWeakSpace_subseq_of_bounded`,
  `ContinuousLinearMap.tendsto_toWeakSpace_seq_of_injective_of_bounded`,
  `ContinuousLinearMap.tendsto_toWeakSpace_of_injective_of_bounded`,
  `ContinuousLinearMap.norm_le_sqrt_gelfandDual_mul_norm`,
  `ContinuousLinearMap.norm_le_inv_mul_gelfandDual_add_mul_norm`.
* `AbsolutelyContinuousOnInterval.inner`, `AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner`,
  `AbsolutelyContinuousOnInterval.integral_inner_deriv_eq_sub`,
  `AbsolutelyContinuousOnInterval.integral_eq_sub_of_intervalIntegrable`.
* `ODE.damped_deriv_le_of_ac_second_order`, `ODE.damped_deriv_eq_of_ac_banach`,
  `ODE.damped_deriv_eq_of_ac_banach_of_locallyIntegrableOn_deriv`,
  `ODE.norm_damped_deriv_le_of_ac_banach`, `ODE.intervalIntegral_exp_smul_swap`,
  `ODE.intervalIntegral_exp_mul_swap`, `ODE.intervalIntegral_norm_exp_smul_le`.
* `ODE.continuousOpial_inv_add_one_smul_witness`, `ODE.continuousOpial_real_witness`,
  `ODE.continuousOpial_sin_sharpness`, `ODE.damped_deriv_eq_exp_witness`.

## References

* Mounir Balti, Ramzi May, *Asymptotic for a semilinear hyperbolic equation with asymptotically
  vanishing damping term, convex potential, and integrable source*, arXiv:1608.08760 (2016)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Continuous-Time Opial's Lemma on Real Hilbert Spaces -/

namespace ODE

section ContinuousOpial

/-- Uniqueness of weak cluster points in `S` along diverging time sequences in a real inner
product space: if `‖x t - z‖` has a limit as `t → ∞` for every `z ∈ S`, and `x ∘ t₁`, `x ∘ t₂`
converge weakly to `z₁, z₂ ∈ S` along `t₁, t₂ → ∞`, then `z₁ = z₂`. -/
theorem eq_of_tendsto_seq_toWeakSpace_of_exists_tendsto_norm_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {x : ℝ → H}
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    {t₁ t₂ : ℕ → ℝ} (ht₁ : Tendsto t₁ atTop atTop) (ht₂ : Tendsto t₂ atTop atTop)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t₁ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t₂ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hnorm z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hnorm z₂ hz₂
  have hdiff : Tendsto (fun t ↦ ‖x t - z₁‖ ^ 2 - ‖x t - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) :
      ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have heq_of (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) (z : H)
      (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (x (s k))) atTop (𝓝 (toWeakSpace ℝ H z))) :
      l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z⟫_ℝ := by
    have hinner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (s k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ (z₁ - z₂))
    have hrhs : Tendsto (fun k ↦ ‖x (s k) - z₁‖ ^ 2 - ‖x (s k) - z₂‖ ^ 2)
        atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z⟫_ℝ)) :=
      (tendsto_const_nhds.sub (hinner.const_mul 2)).congr fun k ↦ (hid (x (s k))).symm
    exact tendsto_nhds_unique (hdiff.comp hs) hrhs
  have heq₁ := heq_of t₁ ht₁ z₁ hlim₁
  have heq₂ := heq_of t₂ ht₂ z₂ hlim₂
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Continuous-time Opial lemma on `[t₀, ∞)`: in a real Hilbert space `H`, if `S : Set H` is
nonempty, every weak cluster point of `x : ℝ → H` along diverging sequences `s : ℕ → ℝ` with
`∀ n, t₀ ≤ s n` lies in `S`, and `‖x t - z‖` converges as `t → ∞` for every `z ∈ S`, then `x t`
converges weakly as `t → ∞` to some point `z_inf ∈ S`. -/
theorem exists_mem_tendsto_toWeakSpace_of_opial_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hcluster : ∀ s : ℕ → ℝ, (∀ n, t₀ ≤ s n) → Tendsto s atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S)
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) :
    ∃ z_inf ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H z_inf)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hnorm z₀ hz₀
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hl₀.eventually (gt_mem_nhds (lt_add_one l₀)))
  set T₀ : ℝ := max t₀ T₁
  have hbdd : Bornology.IsBounded (x '' Ici T₀) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨l₀ + 1 + ‖z₀‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hsub : ‖x t - z₀‖ ≤ l₀ + 1 := (hT₁ t ((le_max_right t₀ T₁).trans ht)).le
    calc ‖x t‖ = ‖(x t - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x t - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ l₀ + 1 + ‖z₀‖ := add_le_add_left hsub ‖z₀‖
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' (x '' Ici T₀))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  let s₀ : ℕ → ℝ := fun n ↦ max T₀ (n : ℝ)
  have hs₀_ge : ∀ n, t₀ ≤ s₀ n := fun n ↦ (le_max_left t₀ T₁).trans (le_max_left T₀ _)
  have hs₀_top : Tendsto s₀ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right T₀ (n : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨z_inf, φ, hφ, hlim_sub⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun n ↦ x (s₀ n)) (fun n ↦ ⟨s₀ n, le_max_left T₀ _, rfl⟩)
  have hz_inf : z_inf ∈ S :=
    hcluster (s₀ ∘ φ) (fun k ↦ hs₀_ge (φ k)) (hs₀_top.comp hφ.tendsto_atTop) z_inf hlim_sub
  refine ⟨z_inf, hz_inf, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun n : ℕ ↦ hfreq (max T₀ (n : ℝ))
  have hs_t₀ : ∀ n, t₀ ≤ s n := fun n ↦
    (le_max_left t₀ T₁).trans ((le_max_left T₀ _).trans (hs_ge n))
  have hs_top : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right T₀ (n : ℝ)).trans (hs_ge n))
      tendsto_natCast_atTop_atTop
  obtain ⟨w, ψ, hψ, hlim_w⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun n ↦ x (s n)) (fun n ↦ ⟨s n, (le_max_left T₀ _).trans (hs_ge n), rfl⟩)
  have hw_mem : w ∈ S :=
    hcluster (s ∘ ψ) (fun k ↦ hs_t₀ (ψ k)) (hs_top.comp hψ.tendsto_atTop) w hlim_w
  have hw_eq : w = z_inf :=
    eq_of_tendsto_seq_toWeakSpace_of_exists_tendsto_norm_sub hnorm
      (hs_top.comp hψ.tendsto_atTop) (hs₀_top.comp hφ.tendsto_atTop)
      hw_mem hz_inf hlim_w hlim_sub
  have hf_lim : Tendsto (fun k ↦ f (x (s (ψ k)))) atTop (𝓝 (f z_inf)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hw_eq ▸ hlim_w) f
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hf_lim ε hε
  exact (hs_dist (ψ k)).not_gt (hk k le_rfl)

/-- Continuous-time Opial lemma on a real Hilbert space `H`: if `S : Set H` is nonempty, every
weak cluster point of `x : ℝ → H` along diverging sequences `s : ℕ → ℝ` lies in `S`, and
`‖x t - z‖` converges as `t → ∞` for every `z ∈ S`, then `x t` converges weakly as `t → ∞` to some
point `z_inf ∈ S`. -/
theorem exists_mem_tendsto_toWeakSpace_of_opial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hcluster : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S)
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) :
    ∃ z_inf ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H z_inf)) :=
  exists_mem_tendsto_toWeakSpace_of_opial_ge 0 hS
    (fun s _ hs_top z hz ↦ hcluster s hs_top z hz) hnorm

end ContinuousOpial

end ODE

/-! ### 2. Gelfand-Triple Weak Convergence Lifting and Automatic Interpolation -/

namespace ContinuousLinearMap

section WeakLifting

private lemma tendsto_toWeakSpace_map {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (ι : V →L[ℝ] H) {α : Type*} {l : Filter α}
    {u : α → V} {z : V}
    (hu : Tendsto (fun a ↦ toWeakSpace ℝ V (u a)) l (𝓝 (toWeakSpace ℝ V z))) :
    Tendsto (fun a ↦ toWeakSpace ℝ H (ι (u a))) l (𝓝 (toWeakSpace ℝ H (ι z))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  simpa only [comp_apply] using hu (f.comp ι)

/-- Subsequential weak lifting along a continuous linear map `ι : V →L[ℝ] H` out of a real
Hilbert space `V`: if `u : ℕ → V` is norm-bounded and `ι (u n)` converges weakly to `y : H`, then
there exist `z : V` with `ι z = y` and a subsequence of `u` converging weakly in `V` to `z`. -/
theorem exists_mem_tendsto_toWeakSpace_subseq_of_bounded
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) {u : ℕ → V} {y : H}
    (hu : Bornology.IsBounded (Set.range u))
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H (ι (u n))) atTop (𝓝 (toWeakSpace ℝ H y))) :
    ∃ z : V, ι z = y ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ V (u (φ k))) atTop (𝓝 (toWeakSpace ℝ V z)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ V '' Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu
  obtain ⟨z, φ, hφ, hsub⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
  have hιz : ι z = y := (toWeakSpace ℝ H).injective
    (tendsto_nhds_unique (tendsto_toWeakSpace_map ι hsub) (hlim.comp hφ.tendsto_atTop))
  exact ⟨z, hιz, φ, hφ, hsub⟩

/-- Full-sequence weak lifting along an injective continuous linear map `ι : V →L[ℝ] H` out of a
real Hilbert space `V`: if `u : ℕ → V` is norm-bounded and `ι (u n)` converges weakly to `y : H`,
then there exists `z : V` with `ι z = y` and `u n` converges weakly in `V` to `z`. -/
theorem tendsto_toWeakSpace_seq_of_injective_of_bounded
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (hι : Function.Injective ι) {u : ℕ → V} {y : H}
    (hu : Bornology.IsBounded (Set.range u))
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H (ι (u n))) atTop (𝓝 (toWeakSpace ℝ H y))) :
    ∃ z : V, ι z = y ∧
      Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V z)) := by
  obtain ⟨z, hιz, _⟩ := ι.exists_mem_tendsto_toWeakSpace_subseq_of_bounded hu hlim
  refine ⟨z, hιz, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨z', hιz', φ, -, hsub⟩ :=
    ι.exists_mem_tendsto_toWeakSpace_subseq_of_bounded
      (hu.subset (Set.range_comp_subset_range ν u)) (hlim.comp hν)
  have hz' : z' = z := hι (hιz'.trans hιz.symm)
  exact ⟨φ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz' ▸ hsub) f⟩

/-- Continuous-time weak lifting along an injective continuous linear map `ι : V →L[ℝ] H` out of
a real Hilbert space `V`: if `u : ℝ → V` is eventually norm-bounded as `t → ∞` and `ι (u t)`
converges weakly to `y : H` as `t → ∞`, then there exists `z : V` with `ι z = y` and `u t`
converges weakly in `V` to `z` as `t → ∞`. -/
theorem tendsto_toWeakSpace_of_injective_of_bounded
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (hι : Function.Injective ι) {u : ℝ → V} {y : H}
    (hu : ∃ M : ℝ, ∀ᶠ t in atTop, ‖u t‖ ≤ M)
    (hlim : Tendsto (fun t ↦ toWeakSpace ℝ H (ι (u t))) atTop (𝓝 (toWeakSpace ℝ H y))) :
    ∃ z : V, ι z = y ∧
      Tendsto (fun t ↦ toWeakSpace ℝ V (u t)) atTop (𝓝 (toWeakSpace ℝ V z)) := by
  obtain ⟨M, hM⟩ := hu
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hM
  let s₀ : ℕ → ℝ := fun n ↦ max T₀ (n : ℝ)
  have hs₀_top : Tendsto s₀ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right T₀ (n : ℝ)) tendsto_natCast_atTop_atTop
  have hbdd₀ : Bornology.IsBounded (Set.range (u ∘ s₀)) :=
    isBounded_iff_forall_norm_le.mpr
      ⟨M, by rintro _ ⟨n, rfl⟩; exact hT₀ (s₀ n) (le_max_left T₀ _)⟩
  obtain ⟨z, hιz, _⟩ :=
    ι.exists_mem_tendsto_toWeakSpace_subseq_of_bounded hbdd₀ (hlim.comp hs₀_top)
  refine ⟨z, hιz, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun n : ℕ ↦ hfreq (max T₀ (n : ℝ))
  have hs_top : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right T₀ (n : ℝ)).trans (hs_ge n))
      tendsto_natCast_atTop_atTop
  have hbdd_s : Bornology.IsBounded (Set.range (u ∘ s)) :=
    isBounded_iff_forall_norm_le.mpr
      ⟨M, by rintro _ ⟨n, rfl⟩; exact hT₀ (s n) ((le_max_left T₀ _).trans (hs_ge n))⟩
  obtain ⟨z', hιz', φ, -, hsub⟩ :=
    ι.exists_mem_tendsto_toWeakSpace_subseq_of_bounded hbdd_s (hlim.comp hs_top)
  have hz' : z' = z := hι (hιz'.trans hιz.symm)
  have hf_lim : Tendsto (fun k ↦ f (u (s (φ k)))) atTop (𝓝 (f z)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz' ▸ hsub) f
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hf_lim ε hε
  exact (hs_dist (φ k)).not_gt (hk k le_rfl)

end WeakLifting

section Interpolation

/-- Automatic geometric-mean Gelfand-triple interpolation inequality: for any continuous linear
map `ι : V →L[ℝ] H` into a real inner product space,
`‖ι v‖ ≤ Real.sqrt (‖ι.gelfandDual (ι v)‖ * ‖v‖)`. -/
theorem norm_le_sqrt_gelfandDual_mul_norm
    {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (v : V) :
    ‖ι v‖ ≤ Real.sqrt (‖ι.gelfandDual (ι v)‖ * ‖v‖) := by
  have hsq : ‖ι v‖ ^ 2 ≤ ‖ι.gelfandDual (ι v)‖ * ‖v‖ := by
    calc ‖ι v‖ ^ 2 = ⟪ι v, ι v⟫_ℝ := (real_inner_self_eq_norm_sq (ι v)).symm
      _ = ι.gelfandDual (ι v) v := (ι.gelfandDual_apply (ι v) v).symm
      _ ≤ ‖ι.gelfandDual (ι v) v‖ := Real.le_norm_self _
      _ ≤ ‖ι.gelfandDual (ι v)‖ * ‖v‖ := (ι.gelfandDual (ι v)).le_opNorm v
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Automatic Young-weighted Gelfand-triple interpolation inequality: for any continuous linear
map `ι : V →L[ℝ] H` into a real inner product space and any `ε > 0`,
`‖ι v‖ ≤ (4 * ε)⁻¹ * ‖ι.gelfandDual (ι v)‖ + ε * ‖v‖`. -/
theorem norm_le_inv_mul_gelfandDual_add_mul_norm
    {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (v : V) {ε : ℝ} (hε : 0 < ε) :
    ‖ι v‖ ≤ (4 * ε)⁻¹ * ‖ι.gelfandDual (ι v)‖ + ε * ‖v‖ := by
  set a : ℝ := ‖ι.gelfandDual (ι v)‖
  set b : ℝ := ‖v‖
  have hε_ne : ε ≠ 0 := hε.ne'
  have hsq_le : ‖ι v‖ ^ 2 ≤ ((4 * ε)⁻¹ * a + ε * b) ^ 2 := by
    have hsqrt := ι.norm_le_sqrt_gelfandDual_mul_norm v
    have h1 : ‖ι v‖ ^ 2 ≤ a * b :=
      (pow_le_pow_left₀ (norm_nonneg _) hsqrt 2).trans_eq
        (Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have h4 : 4 * (4 * ε)⁻¹ * ε * (a * b) = a * b := by field_simp
    nlinarith [sq_nonneg ((4 * ε)⁻¹ * a - ε * b)]
  have hrhs_nn : 0 ≤ (4 * ε)⁻¹ * a + ε * b := by positivity
  nlinarith [norm_nonneg (ι v)]

end Interpolation

end ContinuousLinearMap

/-! ### 3. General 1D Banach/Hilbert AC Calculus and Damped Integrating Factors -/

namespace AbsolutelyContinuousOnInterval

section InnerAndBanachFTC

/-- If `f, g : ℝ → H` are absolutely continuous on `[a, b]` in a real inner product space `H`,
then `t ↦ ⟪f t, g t⟫_ℝ` is absolutely continuous on `[a, b]`. -/
theorem inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪f t, g t⟫_ℝ) a b :=
  (hf.prodMk hg).comp_of_contDiffAt (φ := fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ)
    fun _ _ ↦ contDiff_inner.contDiffAt

/-- Almost-everywhere product rule for the real inner product along curves `f, g : ℝ → H` with
a.e. derivatives `f', g'`. -/
theorem ae_hasDerivAt_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f f' g g' : ℝ → H} {a b : ℝ}
    (hf' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t) :
    ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun s ↦ ⟪f s, g s⟫_ℝ) (⟪f' t, g t⟫_ℝ + ⟪f t, g' t⟫_ℝ) t := by
  filter_upwards [hf', hg'] with t ht ht' hmem
  simpa only [add_comm] using (ht hmem).inner ℝ (ht' hmem)

/-- Infinite-dimensional Hilbert fundamental theorem of calculus for the inner product of two
absolutely continuous curves: if `f, g : ℝ → H` are absolutely continuous on `[a, b]` with a.e.
derivatives `f', g'`, then
`∫ t in a..b, (⟪f' t, g t⟫_ℝ + ⟪f t, g' t⟫_ℝ) = ⟪f b, g b⟫_ℝ - ⟪f a, g a⟫_ℝ`. -/
theorem integral_inner_deriv_eq_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f f' g g' : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hf' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t) :
    ∫ t in a..b, (⟪f' t, g t⟫_ℝ + ⟪f t, g' t⟫_ℝ) = ⟪f b, g b⟫_ℝ - ⟪f a, g a⟫_ℝ := by
  rw [← (hf.inner hg).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_hasDerivAt_inner hf' hg'] with t ht hmem
  exact (ht hmem).deriv.symm

/-- Infinite-dimensional Banach fundamental theorem of calculus for absolutely continuous curves:
if `f : ℝ → E` is absolutely continuous on `uIcc a b` in a real Banach space `E`, `f'` is
interval integrable on `a..b`, and `HasDerivAt f (f' t) t` holds for a.e. `t ∈ uIoc a b`, then
`∫ t in a..b, f' t = f b - f a`. -/
theorem integral_eq_sub_of_intervalIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hf' : IntervalIntegrable f' volume a b)
    (hd : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t) :
    ∫ t in a..b, f' t = f b - f a := by
  let P : ℝ → E := fun x ↦ ∫ t in a..x, f' t
  have hP_ac : AbsolutelyContinuousOnInterval P a b :=
    hf'.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hdiff_zero : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (fun t ↦ f t - P t) 0 x := by
    filter_upwards [hd, hf'.ae_hasDerivAt_integral, volume.ae_ne (min a b)]
      with x hx₁ hx₂ hne hmem
    have hx_uIoc : x ∈ uIoc a b := ⟨lt_of_le_of_ne hmem.1 hne.symm, hmem.2⟩
    simpa only [sub_self] using (hx₁ hx_uIoc).fun_sub (hx₂ hmem a left_mem_uIcc)
  obtain ⟨C, hC⟩ := (hf.fun_sub hP_ac).const_of_ae_hasDerivAt_zero hdiff_zero
  have ha : f a = C := by
    simpa only [P, intervalIntegral.integral_same, sub_zero] using hC a left_mem_uIcc
  have hb : f b - P b = C := hC b right_mem_uIcc
  rw [← ha] at hb
  change P b = f b - f a
  rw [← hb, sub_sub_cancel]

end InnerAndBanachFTC

end AbsolutelyContinuousOnInterval

namespace ODE

section DampedIntegratingFactor

private lemma continuousOn_projIcc_comp {γ : ℝ → ℝ} {τ₀ t : ℝ} (ht : τ₀ ≤ t)
    (hγ : ContinuousOn γ (Ici τ₀)) :
    Continuous (fun u ↦ γ (Set.projIcc τ₀ t ht u)) :=
  (hγ.mono fun _ (hs : _ ∈ Icc τ₀ t) ↦ hs.1).comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun _ ↦ Subtype.mem _

private lemma exp_integral_projIcc_eq {γ : ℝ → ℝ} {τ₀ t s : ℝ} (ht : τ₀ ≤ t)
    (hs : s ∈ Icc τ₀ t) :
    Real.exp (∫ r in τ₀..s, γ (Set.projIcc τ₀ t ht r)) = Real.exp (∫ r in τ₀..s, γ r) :=
  congrArg Real.exp <| intervalIntegral.integral_congr fun _ hr ↦ by
    rw [Set.projIcc_of_mem ht (uIcc_subset_Icc (left_mem_Icc.mpr ht) hs hr)]

private lemma hasDerivAt_exp_integral_projIcc {γ : ℝ → ℝ} {τ₀ t : ℝ} (ht : τ₀ ≤ t)
    (hγ : ContinuousOn γ (Ici τ₀)) (u : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (∫ r in τ₀..s, γ (Set.projIcc τ₀ t ht r)))
      (Real.exp (∫ r in τ₀..u, γ (Set.projIcc τ₀ t ht r)) *
        γ (Set.projIcc τ₀ t ht u)) u := by
  have hc := continuousOn_projIcc_comp ht hγ
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable τ₀ u)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp

private lemma ac_exp_integral_projIcc {γ : ℝ → ℝ} {τ₀ t : ℝ} (ht : τ₀ ≤ t)
    (hγ : ContinuousOn γ (Ici τ₀)) :
    AbsolutelyContinuousOnInterval
      (fun s ↦ Real.exp (∫ r in τ₀..s, γ (Set.projIcc τ₀ t ht r))) τ₀ t := by
  have hc := continuousOn_projIcc_comp ht hγ
  have hcont_G : Continuous (fun s ↦ ∫ r in τ₀..s, γ (Set.projIcc τ₀ t ht r)) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) τ₀
  exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    (Real.continuous_exp.comp hcont_G).continuousOn countable_empty
    (fun u _ ↦ hasDerivAt_exp_integral_projIcc ht hγ u)
    (((Real.continuous_exp.comp hcont_G).mul hc).intervalIntegrable τ₀ t)

private lemma integral_sub_integral_Icc {γ : ℝ → ℝ} {a b s t : ℝ} (hab : a ≤ b)
    (hγ : IntervalIntegrable γ volume a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ r in a..s, γ r) - ∫ r in a..t, γ r = -∫ r in s..t, γ r := by
  have hsub := intervalIntegral.integral_interval_sub_left
    (hγ.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht)))
    (hγ.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ hs)))
  linarith

private lemma exp_neg_integral_mul_exp_integral_eq {γ : ℝ → ℝ} {τ₀ t s : ℝ} (ht : τ₀ ≤ t)
    (hγ : IntervalIntegrable γ volume τ₀ t) (hs : s ∈ Icc τ₀ t) :
    Real.exp (-∫ r in τ₀..t, γ r) * Real.exp (∫ r in τ₀..s, γ r) =
      Real.exp (-∫ r in s..t, γ r) := by
  rw [← Real.exp_add]
  congr 1
  linarith [integral_sub_integral_Icc ht hγ hs (right_mem_Icc.mpr ht)]

private lemma intervalIntegrable_Icc_of_locallyIntegrableOn {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {τ₀ t : ℝ}
    (ht : τ₀ ≤ t) (hf : LocallyIntegrableOn f (Ici τ₀)) :
    IntervalIntegrable f volume τ₀ t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (hf.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc)

/-- **Damped second-order integrating-factor comparison**: for `γ : ℝ → ℝ` continuous on
`Ici τ₀`, `p' : ℝ → ℝ` locally absolutely continuous on `[τ₀, ∞)`, `ρ : ℝ → ℝ` locally integrable
on `Ici τ₀`, and `deriv p' t + γ t * p' t ≤ ρ t` a.e. on `Ioi τ₀`, every `t ≥ τ₀` satisfies
`p' t ≤ Real.exp (-∫ s in τ₀..t, γ s) * p' τ₀ +`
`∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ρ s`. -/
theorem damped_deriv_le_of_ac_second_order
    {γ p' ρ : ℝ → ℝ} {τ₀ : ℝ}
    (hγ : ContinuousOn γ (Ici τ₀))
    (hp' : ∀ b > τ₀, AbsolutelyContinuousOnInterval p' τ₀ b)
    (hρ : LocallyIntegrableOn ρ (Ici τ₀))
    (hineq : ∀ᵐ t ∂volume.restrict (Ioi τ₀), deriv p' t + γ t * p' t ≤ ρ t)
    {t : ℝ} (ht : τ₀ ≤ t) :
    p' t ≤ Real.exp (-∫ s in τ₀..t, γ s) * p' τ₀ +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ρ s := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  have hp'ac := hp' t hlt
  let μ : ℝ → ℝ := fun u ↦ Real.exp (∫ r in τ₀..u, γ (Set.projIcc τ₀ t hlt.le r))
  have hμ_ac : AbsolutelyContinuousOnInterval μ τ₀ t := ac_exp_integral_projIcc hlt.le hγ
  have hw_ac : AbsolutelyContinuousOnInterval (fun u ↦ μ u * p' u) τ₀ t := hμ_ac.mul hp'ac
  have hγ_int : IntervalIntegrable γ volume τ₀ t :=
    (hγ.mono fun _ (hs : _ ∈ Icc τ₀ t) ↦ hs.1).intervalIntegrable_of_Icc hlt.le
  have hrhs_int : IntervalIntegrable (fun u ↦ μ u * ρ u) volume τ₀ t :=
    (intervalIntegrable_Icc_of_locallyIntegrableOn hlt.le hρ).continuousOn_mul hμ_ac.continuousOn
  have hae_le : ∀ᵐ u ∂volume.restrict (Icc τ₀ t),
      deriv (fun s ↦ μ s * p' s) u ≤ μ u * ρ u := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hae_diff : ∀ᵐ u ∂volume.restrict (Ioc τ₀ t), DifferentiableAt ℝ p' u := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact hp'ac.ae_differentiableAt.mono fun u hu humem ↦
        hu (uIoc_subset_uIcc (uIoc_of_le hlt.le ▸ humem))
    have hae_in : ∀ᵐ u ∂volume.restrict (Ioc τ₀ t), deriv p' u + γ u * p' u ≤ ρ u :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hineq
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_diff, hae_in]
      with u humem hdiff hu_ineq
    have hprod := (hasDerivAt_exp_integral_projIcc hlt.le hγ u).fun_mul hdiff.hasDerivAt
    have hγu : γ (Set.projIcc τ₀ t hlt.le u) = γ u := by
      rw [Set.projIcc_of_mem hlt.le (Ioc_subset_Icc_self humem)]
    rw [hprod.deriv, hγu]
    have hfac : μ u * γ u * p' u + μ u * deriv p' u = μ u * (deriv p' u + γ u * p' u) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hu_ineq (Real.exp_pos _).le
  have hint := intervalIntegral.integral_mono_ae_restrict hlt.le hw_ac.intervalIntegrable_deriv
    hrhs_int hae_le
  rw [hw_ac.integral_deriv_eq_sub, show μ τ₀ = 1 by simp [μ], one_mul] at hint
  have hμt : μ t = Real.exp (∫ r in τ₀..t, γ r) :=
    exp_integral_projIcc_eq hlt.le (right_mem_Icc.mpr hlt.le)
  have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hint)
    (Real.exp_pos (-∫ r in τ₀..t, γ r)).le
  have hcancel : Real.exp (-∫ r in τ₀..t, γ r) * (μ t * p' t) = p' t := by
    rw [hμt, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hcancel, mul_add, ← intervalIntegral.integral_const_mul] at hmul
  refine hmul.trans_eq (congrArg _ (intervalIntegral.integral_congr fun s hs ↦ ?_))
  have hsIcc : s ∈ Icc τ₀ t := uIcc_of_le hlt.le ▸ hs
  dsimp only [μ]
  rw [show Real.exp (-∫ r in τ₀..t, γ r) *
      (Real.exp (∫ r in τ₀..s, γ (Set.projIcc τ₀ t hlt.le r)) * ρ s) =
      (Real.exp (-∫ r in τ₀..t, γ r) *
        Real.exp (∫ r in τ₀..s, γ (Set.projIcc τ₀ t hlt.le r))) * ρ s by ring,
    exp_integral_projIcc_eq hlt.le hsIcc, exp_neg_integral_mul_exp_integral_eq hlt.le hγ_int hsIcc]

/-- **Damped Banach variation-of-constants formula**: in any real Banach space `E` (without
finite-dimensionality), if `γ : ℝ → ℝ` is continuous on `Ici τ₀`, `v : ℝ → E` is locally
absolutely continuous on `[τ₀, ∞)` with a.e. derivative `v'`, `ψ : ℝ → E` is locally integrable on
`Ici τ₀`, and `v' t + γ t • v t = ψ t` a.e. on `Ioi τ₀`, then for all `t ≥ τ₀`,
`v t = Real.exp (-∫ s in τ₀..t, γ s) • v τ₀ + ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) • ψ s`. -/
theorem damped_deriv_eq_of_ac_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → ℝ} {v v' ψ : ℝ → E} {τ₀ : ℝ}
    (hγ : ContinuousOn γ (Ici τ₀))
    (hv : ∀ b > τ₀, AbsolutelyContinuousOnInterval v τ₀ b)
    (hvv' : ∀ b > τ₀, ∀ᵐ t, t ∈ uIoc τ₀ b → HasDerivAt v (v' t) t)
    (hψ : LocallyIntegrableOn ψ (Ici τ₀))
    (heq : ∀ᵐ t ∂volume.restrict (Ioi τ₀), v' t + γ t • v t = ψ t)
    {t : ℝ} (ht : τ₀ ≤ t) :
    v t = Real.exp (-∫ s in τ₀..t, γ s) • v τ₀ +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) • ψ s := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  have hvac := hv t hlt
  let μ : ℝ → ℝ := fun u ↦ Real.exp (∫ r in τ₀..u, γ (Set.projIcc τ₀ t hlt.le r))
  have hμ_ac : AbsolutelyContinuousOnInterval μ τ₀ t := ac_exp_integral_projIcc hlt.le hγ
  have hw_ac : AbsolutelyContinuousOnInterval (fun u ↦ μ u • v u) τ₀ t := hμ_ac.smul hvac
  have hγ_int : IntervalIntegrable γ volume τ₀ t :=
    (hγ.mono fun _ (hs : _ ∈ Icc τ₀ t) ↦ hs.1).intervalIntegrable_of_Icc hlt.le
  have hrhs_int : IntervalIntegrable (fun u ↦ μ u • ψ u) volume τ₀ t :=
    (intervalIntegrable_Icc_of_locallyIntegrableOn hlt.le hψ).continuousOn_smul hμ_ac.continuousOn
  have hae_deriv : ∀ᵐ u, u ∈ uIoc τ₀ t →
      HasDerivAt (fun s ↦ μ s • v s) (μ u • ψ u) u := by
    have hae_eq : ∀ᵐ u, u ∈ uIoc τ₀ t → v' u + γ u • v u = ψ u := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hlt.le]
      exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self heq
    filter_upwards [hvv' t hlt, hae_eq] with u huv' hueq humem
    have humem' : u ∈ Ioc τ₀ t := uIoc_of_le hlt.le ▸ humem
    have hγu : γ (Set.projIcc τ₀ t hlt.le u) = γ u := by
      rw [Set.projIcc_of_mem hlt.le (Ioc_subset_Icc_self humem')]
    refine ((hasDerivAt_exp_integral_projIcc hlt.le hγ u).fun_smul (huv' humem)).congr_deriv ?_
    rw [hγu, ← hueq humem, smul_add, smul_smul, mul_comm (μ u) (γ u), add_comm]
  have hftc := hw_ac.integral_eq_sub_of_intervalIntegrable hrhs_int hae_deriv
  rw [show μ τ₀ = 1 by simp [μ], one_smul] at hftc
  have hμt : μ t = Real.exp (∫ r in τ₀..t, γ r) :=
    exp_integral_projIcc_eq hlt.le (right_mem_Icc.mpr hlt.le)
  have hmul := congrArg (Real.exp (-∫ r in τ₀..t, γ r) • ·) (eq_add_of_sub_eq' hftc.symm)
  have hcancel : Real.exp (-∫ r in τ₀..t, γ r) • (μ t • v t) = v t := by
    rw [hμt, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  rw [hcancel, smul_add, ← intervalIntegral.integral_smul] at hmul
  refine hmul.trans (congrArg _ (intervalIntegral.integral_congr fun s hs ↦ ?_))
  have hsIcc : s ∈ Icc τ₀ t := uIcc_of_le hlt.le ▸ hs
  dsimp only [μ]
  rw [smul_smul, exp_integral_projIcc_eq hlt.le hsIcc,
    exp_neg_integral_mul_exp_integral_eq hlt.le hγ_int hsIcc]

/-- Variant of `ODE.damped_deriv_eq_of_ac_banach` where `v'` (rather than `ψ`) is assumed locally
integrable on `Ici τ₀`. -/
theorem damped_deriv_eq_of_ac_banach_of_locallyIntegrableOn_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → ℝ} {v v' ψ : ℝ → E} {τ₀ : ℝ}
    (hγ : ContinuousOn γ (Ici τ₀))
    (hv : ∀ b > τ₀, AbsolutelyContinuousOnInterval v τ₀ b)
    (hv' : LocallyIntegrableOn v' (Ici τ₀))
    (hvv' : ∀ b > τ₀, ∀ᵐ t, t ∈ uIoc τ₀ b → HasDerivAt v (v' t) t)
    (heq : ∀ᵐ t ∂volume.restrict (Ioi τ₀), v' t + γ t • v t = ψ t)
    {t : ℝ} (ht : τ₀ ≤ t) :
    v t = Real.exp (-∫ s in τ₀..t, γ s) • v τ₀ +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) • ψ s := by
  have hv_cont : ContinuousOn v (Ici τ₀) := by
    intro s hs
    have hcs := ((hv (s + 1) (by linarith [mem_Ici.mp hs])).continuousOn).mono
      (show Ico τ₀ (s + 1) ⊆ uIcc τ₀ (s + 1) from Ico_subset_Icc_self.trans Icc_subset_uIcc)
    have hnh : Ico τ₀ (s + 1) ∈ 𝓝[Ici τ₀] s := by
      rw [show Ico τ₀ (s + 1) = Ici τ₀ ∩ Iio (s + 1) by ext u; simp [Ico, Ici, Iio]]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
    exact (hcs.continuousWithinAt ⟨mem_Ici.mp hs, by linarith⟩).mono_of_mem_nhdsWithin hnh
  have hsum_loc : LocallyIntegrableOn (fun s ↦ v' s + γ s • v s) (Ici τ₀) :=
    hv'.add ((hγ.smul hv_cont).locallyIntegrableOn measurableSet_Ici)
  have hae_Ici : (fun s ↦ v' s + γ s • v s) =ᵐ[volume.restrict (Ici τ₀)] ψ := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact heq
  have hψ_loc : LocallyIntegrableOn ψ (Ici τ₀) := by
    intro x hx
    obtain ⟨s, hs, hint⟩ := hsum_loc x hx
    exact ⟨s ∩ Ici τ₀, inter_mem hs self_mem_nhdsWithin,
      (hint.mono_set inter_subset_left).congr
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right hae_Ici)⟩
  exact damped_deriv_eq_of_ac_banach hγ hv hvv' hψ_loc heq ht

/-- Norm bound deduced from `ODE.damped_deriv_eq_of_ac_banach`: for all `t ≥ τ₀`,
`‖v t‖ ≤ Real.exp (-∫ s in τ₀..t, γ s) * ‖v τ₀‖ +`
`∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ‖ψ s‖`. -/
theorem norm_damped_deriv_le_of_ac_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → ℝ} {v v' ψ : ℝ → E} {τ₀ : ℝ}
    (hγ : ContinuousOn γ (Ici τ₀))
    (hv : ∀ b > τ₀, AbsolutelyContinuousOnInterval v τ₀ b)
    (hvv' : ∀ b > τ₀, ∀ᵐ t, t ∈ uIoc τ₀ b → HasDerivAt v (v' t) t)
    (hψ : LocallyIntegrableOn ψ (Ici τ₀))
    (heq : ∀ᵐ t ∂volume.restrict (Ioi τ₀), v' t + γ t • v t = ψ t)
    {t : ℝ} (ht : τ₀ ≤ t) :
    ‖v t‖ ≤ Real.exp (-∫ s in τ₀..t, γ s) * ‖v τ₀‖ +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ‖ψ s‖ := by
  rw [damped_deriv_eq_of_ac_banach hγ hv hvv' hψ heq ht]
  refine (norm_add_le _ _).trans ?_
  gcongr
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  · refine (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq ?_
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

end DampedIntegratingFactor

section TriangularFubini

/-- Triangular Fubini exchange for damped exponential kernels valued in a real normed space `E`:
for `a ≤ b`, `γ` interval integrable on `a..b`, and `ψ` integrable on `Icc a b`,
`∫ t in a..b, ∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s =`
`∫ s in a..b, (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) • ψ s`. -/
theorem intervalIntegral_exp_smul_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℝ} {ψ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : IntervalIntegrable γ volume a b) (hψ : IntegrableOn ψ (Icc a b)) :
    ∫ t in a..b, ∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s =
      ∫ s in a..b, (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) • ψ s := by
  by_cases hE : CompleteSpace E
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hE]
  let G : ℝ → ℝ := fun u ↦ ∫ r in a..u, γ r
  have hG : ContinuousOn G (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hγ
      left_mem_uIcc
  have hG_exp : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (G p.2 - G p.1)) (Icc a b ×ˢ Icc a b) :=
    Real.continuous_exp.comp_continuousOn
      ((hG.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ Icc a b ×ˢ Icc a b) ↦ hp.2)).sub
        (hG.comp continuous_fst.continuousOn (fun _ (hp : _ ∈ Icc a b ×ˢ Icc a b) ↦ hp.1)))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_exp
  let K : ℝ → ℝ → E := fun t s ↦ (Iio t).indicator (fun s ↦ Real.exp (G s - G t) • ψ s) s
  have hK_int : IntegrableOn K.uncurry (uIoc a b ×ˢ uIoc a b) := by
    rw [uIoc_of_le hab]
    have hψ_i : Integrable ψ (volume.restrict (Ioc a b)) := hψ.mono_set Ioc_subset_Icc_self
    have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioc a b)) :=
      (hG.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mono' ((integrable_const (max C 0)).mul_prod hψ_i.norm) ?_ ?_
    · have heq : K.uncurry = fun p : ℝ × ℝ ↦
          {q : ℝ × ℝ | q.2 < q.1}.indicator
            (fun q ↦ Real.exp (G q.2 - G q.1) • ψ q.2) p := by
        ext ⟨t, s⟩; simp [K, Set.indicator]
      rw [heq]
      refine ((Real.continuous_exp.comp_aestronglyMeasurable
          (hG_meas.comp_snd.sub hG_meas.comp_fst)).smul
        hψ_i.aestronglyMeasurable.comp_snd).indicator
        (measurableSet_lt measurable_snd measurable_fst)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      have hCp := hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
      dsimp only [Function.uncurry, K]
      by_cases hlt : p.2 < p.1
      · simp only [Set.indicator_of_mem (mem_Iio.mpr hlt), norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hCp
        exact mul_le_mul_of_nonneg_right (hCp.trans (le_max_left C 0)) (norm_nonneg _)
      · simp only [Set.indicator_of_notMem (mem_Iio.not.mpr hlt), norm_zero]
        exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hG_diff : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Real.exp (G s - G t) =
      Real.exp (-∫ r in s..t, γ r) := fun s hs t ht ↦
    congrArg Real.exp (integral_sub_integral_Icc hab hγ hs ht)
  have hleft : EqOn (fun t ↦ ∫ s in a..b, K t s)
      (fun t ↦ ∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s) (uIcc a b) := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have hset : Ioc a b ∩ Iio t = Ioo a t := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans ht.2⟩, h.2⟩⟩
    dsimp only
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le ht.1,
      setIntegral_indicator measurableSet_Iio, hset, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      by rw [hG_diff s ⟨hs.1.le, hs.2.le.trans ht.2⟩ t ht]
  have hright : EqOn (fun s ↦ ∫ t in a..b, K t s)
      (fun s ↦ (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) • ψ s) (uIcc a b) := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    have hKs : ∀ t, K t s = (Ioi s).indicator (fun t ↦ Real.exp (G s - G t)) t • ψ s := fun t ↦ by
      by_cases hst : s < t <;> simp [K, Set.indicator, hst]
    calc ∫ t in a..b, K t s
        = (∫ t in a..b, (Ioi s).indicator (fun t ↦ Real.exp (G s - G t)) t) • ψ s := by
          simp only [hKs, intervalIntegral.integral_smul_const]
      _ = (∫ t in s..b, Real.exp (G s - G t)) • ψ s := by
          rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioi,
            Ioc_inter_Ioi, sup_eq_right.mpr hs.1, ← intervalIntegral.integral_of_le hs.2]
      _ = (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) • ψ s := by
          congr 1
          exact intervalIntegral.integral_congr fun t ht ↦
            hG_diff s hs t (uIcc_subset_Icc hs ⟨hs.1.trans hs.2, le_rfl⟩ ht)
  rw [← intervalIntegral.integral_congr hleft, intervalIntegral_intervalIntegral_swap hK_int,
    intervalIntegral.integral_congr hright]

/-- Scalar triangular Fubini exchange for damped exponential kernels: for `a ≤ b`, `γ` interval
integrable on `a..b`, and `ρ` integrable on `Icc a b`,
`∫ t in a..b, ∫ s in a..t, Real.exp (-∫ r in s..t, γ r) * ρ s =`
`∫ s in a..b, (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) * ρ s`. -/
theorem intervalIntegral_exp_mul_swap
    {γ ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : IntervalIntegrable γ volume a b) (hρ : IntegrableOn ρ (Icc a b)) :
    ∫ t in a..b, ∫ s in a..t, Real.exp (-∫ r in s..t, γ r) * ρ s =
      ∫ s in a..b, (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) * ρ s := by
  simpa only [smul_eq_mul] using intervalIntegral_exp_smul_swap hab hγ hρ

/-- Banach-valued norm estimate after triangular Fubini exchange: for `a ≤ b`, `γ` interval
integrable on `a..b`, and `ψ : ℝ → E` integrable on `Icc a b`,
`∫ t in a..b, ‖∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s‖ ≤`
`∫ s in a..b, (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) * ‖ψ s‖`. -/
theorem intervalIntegral_norm_exp_smul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℝ} {ψ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : IntervalIntegrable γ volume a b) (hψ : IntegrableOn ψ (Icc a b)) :
    ∫ t in a..b, ‖∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s‖ ≤
      ∫ s in a..b, (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) * ‖ψ s‖ := by
  by_cases hE : CompleteSpace E
  swap
  · have h0 : (∫ t in a..b, ‖∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s‖) = 0 := by
      simp [intervalIntegral, integral_of_not_completeSpace hE]
    rw [h0]
    exact intervalIntegral.integral_nonneg hab fun s hs ↦ mul_nonneg
      (intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ (Real.exp_pos _).le) (norm_nonneg _)
  let G : ℝ → ℝ := fun u ↦ ∫ r in a..u, γ r
  have hG : ContinuousOn G (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hγ
      left_mem_uIcc
  have hGu : ContinuousOn G (uIcc a b) := uIcc_of_le hab ▸ hG
  have hexpGu : ContinuousOn (fun s ↦ Real.exp (G s)) (uIcc a b) :=
    Real.continuous_exp.comp_continuousOn hGu
  have hexpNegG : ContinuousOn (fun t ↦ Real.exp (-G t)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn hG.neg
  have hG_sub : ∀ t ∈ Icc a b, ∀ s ∈ uIcc a t, -G t + G s = -∫ r in s..t, γ r :=
    fun t ht s hs ↦ by
      linarith [integral_sub_integral_Icc hab hγ (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs) ht]
  have hψ_int : IntervalIntegrable ψ volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hψ
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in a..t, Real.exp (G s) • ψ s) (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
      (hψ_int.continuousOn_smul hexpGu) left_mem_uIcc
  have hleft_int : IntervalIntegrable
      (fun t ↦ ‖∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s‖) volume a b := by
    refine ((hexpNegG.smul hprim_cont).norm.congr fun t ht ↦ ?_).intervalIntegrable_of_Icc hab
    change ‖∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s‖ =
      ‖Real.exp (-G t) • ∫ s in a..t, Real.exp (G s) • ψ s‖
    rw [← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [smul_smul, ← Real.exp_add, hG_sub t ht s hs]
  have hprim_real : ContinuousOn (fun t ↦ ∫ s in a..t, Real.exp (G s) * ‖ψ s‖) (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
      (hψ_int.norm.continuousOn_mul hexpGu) left_mem_uIcc
  have hinner_int : IntervalIntegrable
      (fun t ↦ ∫ s in a..t, Real.exp (-∫ r in s..t, γ r) * ‖ψ s‖) volume a b := by
    refine ((hexpNegG.mul hprim_real).congr fun t ht ↦ ?_).intervalIntegrable_of_Icc hab
    simp only [Pi.mul_apply]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, hG_sub t ht s hs]
  calc ∫ t in a..b, ‖∫ s in a..t, Real.exp (-∫ r in s..t, γ r) • ψ s‖
      ≤ ∫ t in a..b, ∫ s in a..t, Real.exp (-∫ r in s..t, γ r) * ‖ψ s‖ := by
        refine intervalIntegral.integral_mono_on hab hleft_int hinner_int fun t ht ↦ ?_
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_eq ?_
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ = ∫ s in a..b, (∫ t in s..b, Real.exp (-∫ r in s..t, γ r)) * ‖ψ s‖ :=
        intervalIntegral_exp_mul_swap hab hγ hψ.norm

end TriangularFubini

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_add_two_pi_mul_nat (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c + (k : ℝ) * (2 * Real.pi)) atTop atTop :=
  tendsto_atTop_add_const_left atTop c
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))

/-- Positive non-vacuity witness for `ODE.exists_mem_tendsto_toWeakSpace_of_opial` in any real
Hilbert space `H`: for `v : H`, the curve `x t = (t + 1)⁻¹ • v` satisfies all hypotheses of
continuous-time Opial's lemma with `S = {0}` and converges weakly (and strongly) to `0 ∈ S`. -/
theorem continuousOpial_inv_add_one_smul_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v : H) :
    let x : ℝ → H := fun t ↦ (t + 1)⁻¹ • v
    let S : Set H := {(0 : H)}
    S.Nonempty ∧
      (∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : H,
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) ∧
      (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      (∃ z_inf ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H z_inf))) ∧
      (v ≠ 0 → x 0 ≠ x 1) := by
  intro x S
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun t : ℝ ↦ (t + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    simpa only [x, zero_smul] using hinv0.smul_const v
  have hcluster : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S := by
    intro s hs z hz
    have hw0 : Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
      ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp (hx0.comp hs)
    exact mem_singleton_iff.mpr ((toWeakSpace ℝ H).injective (tendsto_nhds_unique hz hw0))
  have hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) := by
    rintro z rfl
    exact ⟨0, by simpa only [sub_zero, norm_zero] using hx0.norm⟩
  refine ⟨singleton_nonempty 0, hcluster, hnorm,
    exists_mem_tendsto_toWeakSpace_of_opial (singleton_nonempty 0) hcluster hnorm, fun hv heq ↦ ?_⟩
  have hnorm_eq : ‖x 0‖ = ‖x 1‖ := congrArg norm heq
  simp only [x, zero_add, inv_one, one_smul, norm_smul, one_add_one_eq_two] at hnorm_eq
  rw [show ‖(2 : ℝ)⁻¹‖ = 2⁻¹ by norm_num] at hnorm_eq
  linarith [norm_pos_iff.mpr hv]

/-- Concrete real-line specialization of `ODE.continuousOpial_inv_add_one_smul_witness` with
`x t = (t + 1)⁻¹` and `S = {0}`. -/
theorem continuousOpial_real_witness :
    let x : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
    let S : Set ℝ := {(0 : ℝ)}
    S.Nonempty ∧
      (∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : ℝ,
        Tendsto (fun n ↦ toWeakSpace ℝ ℝ (x (s n))) atTop (𝓝 (toWeakSpace ℝ ℝ z)) → z ∈ S) ∧
      (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      (∃ z_inf ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ ℝ (x t)) atTop (𝓝 (toWeakSpace ℝ ℝ z_inf))) ∧
      x 0 ≠ x 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := continuousOpial_inv_add_one_smul_witness (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5 one_ne_zero⟩

/-- Sharpness counterexample for `ODE.exists_mem_tendsto_toWeakSpace_of_opial`: for any nonzero
vector `v ≠ 0` in a real inner product space `H`, the oscillatory curve `x t = Real.sin t • v`
and closed ball `S = Metric.closedBall 0 ‖v‖` satisfy the cluster-point hypothesis of continuous
Opial's lemma, yet fail the distance-convergence condition at `0 ∈ S` and fail to converge weakly
as `t → ∞`. -/
theorem continuousOpial_sin_sharpness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : H} (hv : v ≠ 0) :
    let x : ℝ → H := fun t ↦ Real.sin t • v
    let S : Set H := Metric.closedBall (0 : H) ‖v‖
    S.Nonempty ∧
      (∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : H,
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) ∧
      ¬ (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      ¬ ∃ z : H, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  intro x S
  have hS_ne : S.Nonempty := ⟨0, Metric.mem_closedBall_self (norm_nonneg v)⟩
  have hcluster : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S := by
    intro s _ z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_ne z 0 with rfl | hz_ne
    · simp [norm_nonneg]
    · have heval : Tendsto (fun n ↦ ⟪z, x (s n)⟫_ℝ) atTop (𝓝 ⟪z, z⟫_ℝ) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz) (innerSL ℝ z)
      have hbound : ∀ n, ⟪z, x (s n)⟫_ℝ ≤ ‖z‖ * ‖v‖ := fun n ↦ by
        calc ⟪z, x (s n)⟫_ℝ ≤ ‖z‖ * ‖x (s n)‖ := real_inner_le_norm _ _
          _ = ‖z‖ * (|Real.sin (s n)| * ‖v‖) := by simp only [x, norm_smul, Real.norm_eq_abs]
          _ ≤ ‖z‖ * (1 * ‖v‖) := by
            gcongr; exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
          _ = ‖z‖ * ‖v‖ := by rw [one_mul]
      have hsq : ‖z‖ * ‖z‖ ≤ ‖z‖ * ‖v‖ := by
        simpa only [real_inner_self_eq_norm_mul_norm] using
          le_of_tendsto heval (Eventually.of_forall hbound)
      exact le_of_mul_le_mul_left hsq (norm_pos_iff.mpr hz_ne)
  let t₁ : ℕ → ℝ := fun k ↦ (k : ℝ) * (2 * Real.pi)
  let t₂ : ℕ → ℝ := fun k ↦ Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
  have ht₁_top : Tendsto t₁ atTop atTop := by
    simpa only [t₁, zero_add] using tendsto_add_two_pi_mul_nat 0
  have ht₂_top : Tendsto t₂ atTop atTop := tendsto_add_two_pi_mul_nat (Real.pi / 2)
  have hx_t₁ : ∀ k, x (t₁ k) = 0 := fun k ↦ by
    have hsin : Real.sin (0 + (k : ℝ) * (2 * Real.pi)) = 0 := by
      simpa only [Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 k
    rw [zero_add] at hsin; simp [x, t₁, hsin]
  have hx_t₂ : ∀ k, x (t₂ k) = v := fun k ↦ by simp [x, t₂, Real.sin_add_nat_mul_two_pi]
  have hno_dist : ¬ (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) := fun h ↦ by
    obtain ⟨l, hl⟩ := h 0 (Metric.mem_closedBall_self (norm_nonneg v))
    have hl₁ : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 l) :=
      (hl.comp ht₁_top).congr fun k ↦ by simp [hx_t₁ k]
    have hl₂ : Tendsto (fun _ : ℕ ↦ ‖v‖) atTop (𝓝 l) :=
      (hl.comp ht₂_top).congr fun k ↦ by simp [hx_t₂ k]
    linarith [tendsto_nhds_unique tendsto_const_nhds hl₁,
      tendsto_nhds_unique tendsto_const_nhds hl₂, norm_pos_iff.mpr hv]
  have hno_weak : ¬ ∃ z : H, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop
      (𝓝 (toWeakSpace ℝ H z)) := by
    rintro ⟨z, hz⟩
    have hz₁ : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ H 0) atTop (𝓝 (toWeakSpace ℝ H z)) :=
      (hz.comp ht₁_top).congr fun k ↦ by simp [hx_t₁ k]
    have hz₂ : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ H v) atTop (𝓝 (toWeakSpace ℝ H z)) :=
      (hz.comp ht₂_top).congr fun k ↦ by simp [hx_t₂ k]
    exact hv ((toWeakSpace ℝ H).injective (tendsto_nhds_unique tendsto_const_nhds hz₂) |>.trans
      ((toWeakSpace ℝ H).injective (tendsto_nhds_unique tendsto_const_nhds hz₁)).symm)
  exact ⟨hS_ne, hcluster, hno_dist, hno_weak⟩

/-- Positive non-vacuity witness for `ODE.damped_deriv_eq_of_ac_banach` on any nontrivial real
Banach space `E`: for `w ≠ 0`, `v t = (t * Real.exp (-t)) • w` satisfies `v' t + v t = ψ t` with
nonzero forcing `ψ t = Real.exp (-t) • w` and reproduces the exact variation-of-constants integral
for all `t ≥ 0`. -/
theorem damped_deriv_eq_exp_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (w : E) (v v' ψ : ℝ → E),
      w ≠ 0 ∧ v 1 ≠ 0 ∧
      (∀ b > (0 : ℝ), AbsolutelyContinuousOnInterval v 0 b) ∧
      (∀ b > (0 : ℝ), ∀ᵐ t, t ∈ uIoc 0 b → HasDerivAt v (v' t) t) ∧
      LocallyIntegrableOn ψ (Ici 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), v' t + (1 : ℝ) • v t = ψ t) ∧
      ∀ t ≥ (0 : ℝ),
        v t = Real.exp (-∫ _ in (0 : ℝ)..t, (1 : ℝ)) • v 0 +
          ∫ s in (0 : ℝ)..t, Real.exp (-∫ _ in s..t, (1 : ℝ)) • ψ s := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : ℝ → E := fun t ↦ (t * Real.exp (-t)) • w
  let v' : ℝ → E := fun t ↦ ((1 - t) * Real.exp (-t)) • w
  let ψ : ℝ → E := fun t ↦ Real.exp (-t) • w
  have hd : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact (by convert (hasDerivAt_id' t).fun_mul hexp using 1; ring :
      HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t).smul_const w
  have hv_ac : ∀ b > (0 : ℝ), AbsolutelyContinuousOnInterval v 0 b := fun _ _ ↦
    ((contDiff_id.mul (Real.contDiff_exp.comp contDiff_neg)).smul
      contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have hvv' : ∀ b > (0 : ℝ), ∀ᵐ t, t ∈ uIoc 0 b → HasDerivAt v (v' t) t :=
    fun _ _ ↦ Eventually.of_forall fun t _ ↦ hd t
  have hψ_loc : LocallyIntegrableOn ψ (Ici 0) :=
    ((Real.continuous_exp.comp continuous_neg).smul
      continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ici
  have heq : ∀ᵐ t ∂volume.restrict (Ioi 0), v' t + (1 : ℝ) • v t = ψ t :=
    Eventually.of_forall fun t ↦ by
      dsimp only [v', v, ψ]; rw [one_smul, ← add_smul]; congr 1; ring
  have hv1 : v 1 ≠ 0 := fun h0 ↦
    hw ((smul_eq_zero_iff_right (mul_ne_zero one_ne_zero (Real.exp_pos (-1)).ne')).mp h0)
  exact ⟨w, v, v', ψ, hw, hv1, hv_ac, hvv', hψ_loc, heq, fun t ht ↦
    damped_deriv_eq_of_ac_banach continuousOn_const hv_ac hvv' hψ_loc heq ht⟩

end Witnesses

end ODE
