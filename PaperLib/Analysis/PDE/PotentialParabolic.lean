/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SobolevGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.SectorialCalculus.Generation
import PaperLib.Analysis.SectorialCalculus.ParabolicSmoothing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Kato–Rellich Bounded-Potential Parabolic Cauchy Problem on Whole-Space `L²`

This module establishes global well-posedness, instantaneous energy dissipation, weighted `L²`
decay, and time-primitive `W^{2,2}` regularity and energy identities for the linear parabolic
Cauchy problem
$$\partial_t u - \Delta_w u + V u = 0 \quad \text{on } (0, \infty), \qquad u(0) = u_0 \in L^2(E),$$
on a finite-dimensional real inner product space `E` equipped with Lebesgue measure `volume` and a
nonnegative bounded continuous potential `V : E →ᵇ ℝ` (`∀ x, 0 ≤ V x`), under standard Lean axioms.

Building on the whole-space Sobolev bridges, first Sobolev Green identity, and bounded-potential
multiplication operator from `PaperLib.Analysis.PDE.SobolevGreen`, we prove:

1. **Analytic semigroup generation and global classical well-posedness**: complexification of the
   dissipative symmetric realization of `Δ_w - V` on `W^{2,2}(E) ⊆ L²(E)`, Neumann-series resolvent
   construction at `c = 1 + 2 ‖V‖`, analytic `C₀`-semigroup generation, real-part invariance via
   complex-conjugation commutation, parabolic `W^{2,2}(E)` domain smoothing on `(0, ∞)`, and
   uniqueness of classical `L²(E)` solutions on `[0, ∞)`.
2. **Dissipation, weighted `L²` decay, and time-primitive `W^{2,2}(E)` energy identity**:
   instantaneous norm-squared dissipation `d/dt ‖u(t)‖² = -2 (‖∇_w u(t)‖² + ⟪V u(t), u(t)⟫)`,
   time-weighted bound `(1 + t) ‖u(t)‖² ≤ ‖u₀‖² + ∫₀ᵗ ‖u(s)‖² ds`, and unique `W^{2,2}(E)` lifting
   of the Bochner time primitive `v(t) = ∫₀ᵗ u(s) ds` satisfying `-Δ_w v + V v = u₀ - u(t)` and
   `∫₀ᵗ ‖u(s)‖² ds + (1/2) ‖∇_w v‖² + (1/2) ⟪V v, v⟫ = ⟪u₀, v⟫`.
3. **Gaussian strict-decay benchmark on `ℝ`**: for `V ≡ 1` and Gaussian initial datum `u₀ ≠ 0`,
   the classical solution satisfies strict `L²` decay `‖u(t)‖ < ‖u₀‖` for every `t > 0`.

## Main declarations

* `PotentialParabolic.IsClassicalSolution`, `PotentialParabolic.isClassicalSolution_iff`:
  classical `L²(E)` solution predicate for `∂_t u - Δ_w u + V u = 0` with `u(0) = u₀`.
* `PotentialParabolic.classicalSolution`, `PotentialParabolic.classicalSolutionH2`,
  `PotentialParabolic.w22ValueL2_classicalSolutionH2`,
  `PotentialParabolic.isClassicalSolution_classicalSolution`,
  `PotentialParabolic.exists_isClassicalSolution`,
  `PotentialParabolic.eqOn_of_isClassicalSolution`: canonical semigroup solution, `W^{2,2}(E)`
  spatial lift, global existence, and uniqueness on `[0, ∞)`.
* `PotentialParabolic.hasDerivAt_norm_sq`, `PotentialParabolic.weighted_norm_sq_le`,
  `PotentialParabolic.existsUnique_timePrimitive_w22`: instantaneous `L²` dissipation, weighted
  `L²` bound, and time-primitive `W^{2,2}(E)` regularity and integral energy identity.
* `PotentialParabolic.exists_real_gaussian_const_potential_strict_decay`: one-dimensional Gaussian
  strict-decay witness for constant positive potential.

## References

* Ryo Ikehata, *A role of potential on L^{2}-estimates for some evolution equations*,
  arXiv:2211.03389 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PotentialParabolic

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace SobolevGreen
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Real RealInnerProductSpace Topology

universe u

section BoundedPotentialParabolic

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Predicate characterizing a classical `L²(E)` solution of the whole-space bounded-potential
parabolic Cauchy problem `∂_t u - Δ_w u + V u = 0`, `u(0) = u₀`. -/
def IsClassicalSolution (V : E →ᵇ ℝ) (u₀ : Lp ℝ 2 (volume : Measure E))
    (u : ℝ → Lp ℝ 2 (volume : Measure E)) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ ContDiffOn ℝ 1 u (Set.Ioi 0) ∧
    ∃ uH2 : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2,
      ContinuousOn uH2 (Set.Ioi 0) ∧
      (∀ t > 0, w22ValueL2 (uH2 t) = u t) ∧
      ∀ t > 0, deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t) = 0

/-- Unfolding equivalence for `IsClassicalSolution`. -/
@[simp]
theorem isClassicalSolution_iff (V : E →ᵇ ℝ) (u₀ : Lp ℝ 2 (volume : Measure E))
    (u : ℝ → Lp ℝ 2 (volume : Measure E)) :
    IsClassicalSolution V u₀ u ↔
      ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ ContDiffOn ℝ 1 u (Set.Ioi 0) ∧
        ∃ uH2 : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2,
          ContinuousOn uH2 (Set.Ioi 0) ∧
          (∀ t > 0, w22ValueL2 (uH2 t) = u t) ∧
          ∀ t > 0, deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t) = 0 :=
  Iff.rfl

/-- The real partial linear operator `G_ℝ = Δ_w - V` on `L²(E)` with domain `range w22ValueL2`. -/
private def realParabolicGen (V : E →ᵇ ℝ) :
    Lp ℝ 2 (volume : Measure E) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure E) where
  domain := LinearMap.range (w22ValueL2 (E := E)).toLinearMap
  toFun := (w22LaplacianL2 (E := E) - (mulBoundedContL2 V).comp w22ValueL2).toLinearMap.comp
    (LinearEquiv.ofInjective (w22ValueL2 (E := E)).toLinearMap
      (injective_w22ValueL2 (E := E))).symm.toLinearMap

private lemma realParabolicGen_domain (V : E →ᵇ ℝ) :
    (realParabolicGen (E := E) V).domain = LinearMap.range (w22ValueL2 (E := E)).toLinearMap :=
  rfl

private lemma mem_realParabolicGen_domain (V : E →ᵇ ℝ)
    (v : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    w22ValueL2 v ∈ (realParabolicGen V).domain :=
  ⟨v, rfl⟩

private lemma realParabolicGen_apply_w22 (V : E →ᵇ ℝ)
    (v : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)
    (hv : w22ValueL2 v ∈ (realParabolicGen V).domain) :
    realParabolicGen V ⟨w22ValueL2 v, hv⟩ =
      w22LaplacianL2 v - mulBoundedContL2 V (w22ValueL2 v) := by
  have hsymm : (LinearEquiv.ofInjective (w22ValueL2 (E := E)).toLinearMap
      (injective_w22ValueL2 (E := E))).symm ⟨w22ValueL2 v, hv⟩ = v :=
    (LinearEquiv.ofInjective (w22ValueL2 (E := E)).toLinearMap
      (injective_w22ValueL2 (E := E))).symm_apply_apply v
  change (w22LaplacianL2 (E := E) - (mulBoundedContL2 V).comp w22ValueL2)
    ((LinearEquiv.ofInjective (w22ValueL2 (E := E)).toLinearMap
      (injective_w22ValueL2 (E := E))).symm ⟨w22ValueL2 v, hv⟩) = _
  rw [hsymm, sub_apply, ContinuousLinearMap.comp_apply]

private lemma realParabolicGen_symm (V : E →ᵇ ℝ) (x y : (realParabolicGen V).domain) :
    ⟪realParabolicGen V x, (y : Lp ℝ 2 volume)⟫_ℝ =
      ⟪(x : Lp ℝ 2 volume), realParabolicGen V y⟫_ℝ := by
  obtain ⟨u, hu⟩ := x.property
  obtain ⟨w, hw⟩ := y.property
  have hx : x = ⟨w22ValueL2 u, mem_realParabolicGen_domain V u⟩ := Subtype.ext hu.symm
  have hy : y = ⟨w22ValueL2 w, mem_realParabolicGen_domain V w⟩ := Subtype.ext hw.symm
  rw [hx, hy, realParabolicGen_apply_w22, realParabolicGen_apply_w22, inner_sub_left,
    inner_sub_right]
  dsimp only
  congr 1
  · have h1 := inner_neg_w22LaplacianL2_eq_grad u (w22ToW1p w)
    have h2 := inner_neg_w22LaplacianL2_eq_grad w (w22ToW1p u)
    rw [w1pValueL2_w22ToW1p, inner_neg_left] at h1 h2
    have hc1 := real_inner_comm (w1pGradL2 (w22ToW1p u)) (w1pGradL2 (w22ToW1p w))
    have hc2 := real_inner_comm (w22LaplacianL2 w) (w22ValueL2 u)
    linarith
  · exact inner_mulBoundedContL2 V (w22ValueL2 u) (w22ValueL2 w)

private lemma realParabolicGen_nonpos {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (x : (realParabolicGen V).domain) :
    ⟪realParabolicGen V x, (x : Lp ℝ 2 volume)⟫_ℝ ≤ 0 := by
  obtain ⟨u, hu⟩ := x.property
  have hx : x = ⟨w22ValueL2 u, mem_realParabolicGen_domain V u⟩ := Subtype.ext hu.symm
  rw [hx, realParabolicGen_apply_w22, inner_sub_left]
  dsimp only
  have h1 := inner_neg_w22LaplacianL2_eq_grad u (w22ToW1p u)
  rw [w1pValueL2_w22ToW1p, inner_neg_left, real_inner_self_eq_norm_sq] at h1
  have h2 := inner_mulBoundedContL2_self_nonneg hV (w22ValueL2 u)
  linarith [sq_nonneg ‖w1pGradL2 (w22ToW1p u)‖]

private lemma norm_smul_sub_complexifyL2_ge {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    {z : ℂ} (hz : 0 < z.re) (x : (realParabolicGen V).complexifyL2.domain) :
    ‖z‖ * ‖(x : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))))‖ ≤
      ‖z • (x : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E)))) -
        (realParabolicGen V).complexifyL2 x‖ := by
  set xv : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))) := x.val
  set Gx : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))) :=
    (realParabolicGen V).complexifyL2 x
  have hre_nonpos : (⟪Gx, xv⟫_ℂ).re ≤ 0 := by
    rw [WithLp.complexification_re_inner, LinearPMap.complexifyL2_apply_re,
      LinearPMap.complexifyL2_apply_im]
    exact add_nonpos (realParabolicGen_nonpos hV _) (realParabolicGen_nonpos hV _)
  have him_zero : (⟪Gx, xv⟫_ℂ).im = 0 := by
    dsimp only [xv]
    rw [WithLp.complexification_im_inner, LinearPMap.complexifyL2_apply_re,
      LinearPMap.complexifyL2_apply_im]
    have hsym := realParabolicGen_symm V
      ⟨x.val.ofLp.re, ((LinearPMap.mem_complexifyL2_domain _ _).mp x.property).1⟩
      ⟨x.val.ofLp.im, ((LinearPMap.mem_complexifyL2_domain _ _).mp x.property).2⟩
    dsimp only at hsym
    have hc := real_inner_comm (x.val.ofLp.re)
      (realParabolicGen V ⟨x.val.ofLp.im,
          ((LinearPMap.mem_complexifyL2_domain _ _).mp x.property).2⟩)
    linarith
  have hpair' : ⟪xv, z • xv - Gx⟫_ℂ = z * ((‖xv‖ ^ 2 : ℝ) : ℂ) - ⟪xv, Gx⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hGx_re : (⟪xv, Gx⟫_ℂ).re ≤ 0 := by
    rw [← inner_conj_symm xv Gx, Complex.conj_re]
    exact hre_nonpos
  have hGx_im : (⟪xv, Gx⟫_ℂ).im = 0 := by
    rw [← inner_conj_symm xv Gx, Complex.conj_im, him_zero, neg_zero]
  have hre_ge : z.re * ‖xv‖ ^ 2 ≤ (⟪xv, z • xv - Gx⟫_ℂ).re := by
    rw [hpair', Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    linarith
  have him_eq : (⟪xv, z • xv - Gx⟫_ℂ).im = z.im * ‖xv‖ ^ 2 := by
    rw [hpair', Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, hGx_im, sub_zero, mul_comm]
  have hnorm_ge : ‖z‖ * ‖xv‖ ^ 2 ≤ ‖⟪xv, z • xv - Gx⟫_ℂ‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, him_eq]
    have hsq1 : (z.re * ‖xv‖ ^ 2) ^ 2 ≤ (⟪xv, z • xv - Gx⟫_ℂ).re ^ 2 :=
      pow_le_pow_left₀ (by positivity) hre_ge 2
    nlinarith
  have hcs : ‖⟪xv, z • xv - Gx⟫_ℂ‖ ≤ ‖xv‖ * ‖z • xv - Gx‖ := norm_inner_le_norm xv _
  rcases eq_or_ne ‖xv‖ 0 with h0 | hne
  · rw [h0, mul_zero]; exact norm_nonneg _
  · have hxv_pos : 0 < ‖xv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hle : ‖z‖ * ‖xv‖ * ‖xv‖ ≤ ‖z • xv - Gx‖ * ‖xv‖ := by
      nlinarith [hnorm_ge, hcs]
    exact le_of_mul_le_mul_right hle hxv_pos

private lemma exists_real_resolvent_pos (V : E →ᵇ ℝ) :
    ∃ c > (0 : ℝ), ∃ R : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E),
      LinearPMap.IsResolventAt (realParabolicGen V) c R := by
  let c : ℝ := 1 + 2 * ‖V‖
  have hc : 0 < c := by positivity
  let R₀ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    h2ValueL2.comp ((TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E) hc).symm
      |>.toContinuousLinearMap.comp toWholeL2.symm.toLinearIsometry.toContinuousLinearMap)
  have hR₀_eq (f : Lp ℝ 2 (volume : Measure E)) :
      let u := (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E) hc).symm
        (toWholeL2.symm f)
      R₀ f = w22ValueL2 u.toWkp ∧ c • w22ValueL2 u.toWkp - w22LaplacianL2 u.toWkp = f := by
    intro u
    refine ⟨?_, ?_⟩
    · simp only [R₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
        h2ValueL2_apply, u]
    · have h1 := TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_apply_symm_apply
        (E := E) hc (toWholeL2.symm f)
      rw [TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
        TauCeti.LaplacianH2Space.laplacianCLM_apply, TauCeti.LaplacianH2Space.toL2CLM_apply] at h1
      have h2 := congrArg toWholeL2 h1
      rw [map_add, map_neg, map_smul, toWholeL2.apply_symm_apply] at h2
      rw [w22ValueL2_apply, w22LaplacianL2_apply, sub_eq_add_neg, add_comm]
      exact h2
  have hR₀_norm : ‖R₀‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    let u := (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E) hc).symm
      (toWholeL2.symm f)
    obtain ⟨hval, heq⟩ := hR₀_eq f
    change R₀ f = w22ValueL2 u.toWkp at hval
    change c • w22ValueL2 u.toWkp - w22LaplacianL2 u.toWkp = f at heq
    have hgrad := inner_neg_w22LaplacianL2_eq_grad u.toWkp (w22ToW1p u.toWkp)
    rw [w1pValueL2_w22ToW1p, real_inner_self_eq_norm_sq] at hgrad
    have hinner : c * ‖R₀ f‖ ^ 2 ≤ ⟪f, R₀ f⟫_ℝ := by
      rw [hval, ← heq, sub_eq_add_neg, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hgrad]
      linarith [sq_nonneg ‖w1pGradL2 (w22ToW1p u.toWkp)‖]
    have hcs := real_inner_le_norm f (R₀ f)
    rcases eq_or_ne ‖R₀ f‖ 0 with h0 | hne
    · rw [h0]; positivity
    · have hpos : 0 < ‖R₀ f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have h1 : c * ‖R₀ f‖ ≤ ‖f‖ := le_of_mul_le_mul_right (by nlinarith) hpos
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h1
  have hnorm_lt : ‖-((mulBoundedContL2 (E := E) V).comp R₀)‖ < 1 := by
    rw [norm_neg]
    calc ‖(mulBoundedContL2 (E := E) V).comp R₀‖
        ≤ ‖mulBoundedContL2 (E := E) V‖ * ‖R₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖V‖ * c⁻¹ := mul_le_mul (opNorm_mulBoundedContL2_le V) hR₀_norm (norm_nonneg _)
          (norm_nonneg V)
      _ < 1 := by
          rw [mul_inv_lt_iff₀ hc, one_mul]
          dsimp only [c]
          linarith [norm_nonneg V]
  let U := Units.oneSub (-((mulBoundedContL2 (E := E) V).comp R₀)) hnorm_lt
  let S : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) := ↑U⁻¹
  let R : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) := R₀.comp S
  have hsurj : Function.Surjective (fun x : (realParabolicGen V).domain ↦
      c • (x : Lp ℝ 2 volume) - realParabolicGen V x) := by
    intro f
    let g := S f
    let u := (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E) hc).symm
      (toWholeL2.symm g)
    obtain ⟨hval, heq⟩ := hR₀_eq g
    change R₀ g = w22ValueL2 u.toWkp at hval
    change c • w22ValueL2 u.toWkp - w22LaplacianL2 u.toWkp = g at heq
    refine ⟨⟨w22ValueL2 u.toWkp, by rw [realParabolicGen_domain]; exact ⟨u.toWkp, rfl⟩⟩, ?_⟩
    dsimp only
    rw [realParabolicGen_apply_w22]
    have hUg : g + mulBoundedContL2 V (R₀ g) = f := by
      have h1 : (U : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume) (S f) = f :=
        congrArg (fun T : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume ↦ T f) (Units.mul_inv U)
      simpa only [U, Units.val_oneSub, sub_neg_eq_add, add_apply,
        one_apply_eq_self, ContinuousLinearMap.comp_apply, g] using h1
    rw [hval] at hUg
    calc c • w22ValueL2 u.toWkp - (w22LaplacianL2 u.toWkp - mulBoundedContL2 V (w22ValueL2 u.toWkp))
        = (c • w22ValueL2 u.toWkp - w22LaplacianL2 u.toWkp) +
            mulBoundedContL2 V (w22ValueL2 u.toWkp) := by abel
      _ = g + mulBoundedContL2 V (w22ValueL2 u.toWkp) := by rw [heq]
      _ = f := hUg
  have hleft : ∀ x : (realParabolicGen V).domain,
      R (c • (x : Lp ℝ 2 volume) - realParabolicGen V x) = (x : Lp ℝ 2 volume) := by
    intro x
    obtain ⟨v, hv⟩ := x.property
    have hx : x = ⟨w22ValueL2 v, mem_realParabolicGen_domain V v⟩ := Subtype.ext hv.symm
    rw [hx, realParabolicGen_apply_w22]
    dsimp only
    set g := c • w22ValueL2 v - w22LaplacianL2 v
    have hR₀g : R₀ g = w22ValueL2 v := by
      have hg' : toWholeL2.symm g =
          TauCeti.LaplacianH2Space.negLaplacianAddConstCLM c
            (⟨v⟩ : TauCeti.LaplacianH2Space E) := by
        apply toWholeL2.injective
        rw [toWholeL2.apply_symm_apply, TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
          map_add, map_neg, map_smul, TauCeti.LaplacianH2Space.laplacianCLM_apply,
          TauCeti.LaplacianH2Space.toL2CLM_apply, ← w22ValueL2_apply, ← w22LaplacianL2_apply]
        dsimp only [g]; abel
      simp only [R₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
        hg', TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_symm_apply_apply, h2ValueL2_apply]
    have hUg : (U : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume) g =
        c • w22ValueL2 v - (w22LaplacianL2 v - mulBoundedContL2 V (w22ValueL2 v)) := by
      have h1 : (U : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume) g = g + mulBoundedContL2 V (R₀ g) := by
        simp [U]
      rw [h1, hR₀g]
      dsimp only [g]; abel
    have hSg : S (c • w22ValueL2 v - (w22LaplacianL2 v - mulBoundedContL2 V (w22ValueL2 v))) =
        g := by
      rw [← hUg]
      exact congrArg (fun T : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume ↦ T g) (Units.inv_mul U)
    rw [ContinuousLinearMap.comp_apply, hSg, hR₀g]
  exact ⟨c, hc, R,
    LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub.mpr ⟨hsurj, hleft⟩⟩

open TauCeti.Semigroups.StronglyContinuousSemigroup in
private lemma exists_parabolic_semigroup {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x) :
    ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup
        (WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E)))))
      (hS : S.IsComplexLinear),
      S.IsAnalyticSemigroup hS ∧ S.complexGenerator hS = (realParabolicGen V).complexifyL2 := by
  set G := (realParabolicGen V).complexifyL2
  have hdense : Dense (G.domain :
      Set (WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))))) := by
    rw [LinearPMap.dense_domain_complexifyL2_iff]
    change Dense (LinearMap.range (w22ValueL2 (E := E)).toLinearMap :
      Set (Lp ℝ 2 (volume : Measure E)))
    rw [LinearMap.coe_range]
    exact denseRange_w22ValueL2
  obtain ⟨c, hc, R, hR⟩ := exists_real_resolvent_pos V
  have hRc : LinearPMap.IsResolventAt G (c : ℂ) R.complexifyL2 := by
    rw [LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub]
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨xr, hxr⟩ := hR.smul_sub_surjective y.ofLp.re
      obtain ⟨xi, hxi⟩ := hR.smul_sub_surjective y.ofLp.im
      refine ⟨⟨WithLp.toLp 2 ⟨(xr : Lp ℝ 2 volume), (xi : Lp ℝ 2 volume)⟩,
        by simp [G, xr.property, xi.property]⟩, ?_⟩
      apply WithLp.ofLp_injective 2
      apply TauCeti.Complexification.ext
      · simpa only [G, WithLp.ofLp_sub, WithLp.ofLp_smul, TauCeti.Complexification.sub_re,
          TauCeti.Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
          sub_zero, WithLp.ofLp_toLp, LinearPMap.complexifyL2_apply_re] using hxr
      · simpa only [G, WithLp.ofLp_sub, WithLp.ofLp_smul, TauCeti.Complexification.sub_im,
          TauCeti.Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
          zero_add, WithLp.ofLp_toLp, LinearPMap.complexifyL2_apply_im] using hxi
    · apply WithLp.ofLp_injective 2
      apply TauCeti.Complexification.ext
      · simpa only [G, ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_re, WithLp.ofLp_sub, WithLp.ofLp_smul,
          TauCeti.Complexification.sub_re, TauCeti.Complexification.smul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_smul, sub_zero, LinearPMap.complexifyL2_apply_re] using
          hR.apply_smul_sub ⟨x.val.ofLp.re,
              ((LinearPMap.mem_complexifyL2_domain _ _).mp x.property).1⟩
      · simpa only [G, ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_im, WithLp.ofLp_sub, WithLp.ofLp_smul,
          TauCeti.Complexification.sub_im, TauCeti.Complexification.smul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_smul, zero_add, LinearPMap.complexifyL2_apply_im] using
          hR.apply_smul_sub ⟨x.val.ofLp.im,
              ((LinearPMap.mem_complexifyL2_domain _ _).mp x.property).2⟩
  refine exists_stronglyContinuousSemigroup_isAnalyticSemigroup_of_mem_resolventSet_re_gt
    (r₀ := 0) (z₀ := (c : ℂ)) hdense le_rfl hRc.mem_continuousResolventSet (by simpa using hc)
    ⟨1, ?_⟩
  intro z hz_res hz_re
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, smul_apply, norm_smul]
  have hR_at := LinearPMap.isResolventAt_resolvent hz_res
  let x : G.domain := ⟨G.resolvent z y, hR_at.mem_domain y⟩
  have heq :
      z • (x : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E)))) - G x = y :=
    hR_at.smul_sub_apply y
  simpa only [G, x, heq] using norm_smul_sub_complexifyL2_ge hV hz_re x

private def conjL2LIE :
    WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))) ≃ₗᵢ[ℝ]
      WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))) where
  toFun z := WithLp.toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
  invFun z := WithLp.toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
  left_inv z := by apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
  right_inv z := by apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
  map_add' z w := by
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext <;> simp [add_comm]
  map_smul' r z := by apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq]
    simp

private def conjL2CLM :
    WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))) ≃L[ℝ]
      WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E))) :=
  conjL2LIE.toContinuousLinearEquiv

@[simp]
private lemma conjL2CLM_re
    (z : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E)))) :
    (conjL2CLM z).ofLp.re = z.ofLp.re := rfl

@[simp]
private lemma conjL2CLM_im
    (z : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume : Measure E)))) :
    (conjL2CLM z).ofLp.im = -z.ofLp.im := rfl

private lemma parabolic_semigroup_im_zero {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (u₀ : Lp ℝ 2 (volume : Measure E)) (t : ℝ) :
    ((exists_parabolic_semigroup hV).choose.realOperator t
      (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))).ofLp.im = 0 := by
  set S := (exists_parabolic_semigroup hV).choose
  set hS := (exists_parabolic_semigroup hV).choose_spec.choose
  have hgen : S.complexGenerator hS = (realParabolicGen V).complexifyL2 :=
    (exists_parabolic_semigroup hV).choose_spec.choose_spec.2
  have hdom : ∀ x, conjL2CLM x ∈ S.domain ↔ x ∈ S.domain := fun x ↦ by
    rw [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS, hgen,
      LinearPMap.mem_complexifyL2_domain, ← S.mem_complexDomain_iff hS,
      ← S.complexGenerator_domain hS, hgen, LinearPMap.mem_complexifyL2_domain,
      conjL2CLM_re, conjL2CLM_im]
    exact and_congr_right fun _ ↦ Submodule.neg_mem_iff _
  have hcomm : ∀ (x : _) (hx : x ∈ S.generator.domain),
      S.generator
          ⟨conjL2CLM x, by rw [S.generator_domain, hdom, ← S.generator_domain]; exact hx⟩ =
        conjL2CLM (S.generator ⟨x, hx⟩) := fun x hx ↦ by
    have hx' : x ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]; exact hx
    have hcx' : conjL2CLM x ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, hdom, ← S.generator_domain]
      exact hx
    rw [← S.complexGenerator_apply hS ⟨conjL2CLM x, hcx'⟩,
      ← S.complexGenerator_apply hS ⟨x, hx'⟩]
    have h1 := LinearPMap.congr_fun hgen hcx' (by rwa [← hgen])
    have h2 := LinearPMap.congr_fun hgen hx' (by rwa [← hgen])
    rw [h1, h2]
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext
    · simp only [LinearPMap.complexifyL2_apply_re, conjL2CLM_re]
    · simp only [LinearPMap.complexifyL2_apply_im, conjL2CLM_im]
      have hsub : (⟨-x.ofLp.im,
          ((LinearPMap.mem_complexifyL2_domain _ _).mp (by rwa [← hgen])).2⟩ :
            (realParabolicGen V).domain) =
          -⟨x.ofLp.im, ((LinearPMap.mem_complexifyL2_domain _ _).mp (by rwa [← hgen])).2⟩ :=
        rfl
      rw [hsub, LinearPMap.map_neg]
  have hfix := S.map_comm_of_generator_comm conjL2CLM hdom hcomm t.toNNReal
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))
  have hconj_u0 : conjL2CLM (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀) := by
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext <;> simp
  rw [hconj_u0, ← S.realOperator_def] at hfix
  have him := congrArg (fun z ↦ z.ofLp.im) hfix
  rw [conjL2CLM_im] at him
  have h2 : (2 : ℝ) • ((S.realOperator t
      (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))).ofLp.im) = 0 := by
    rw [two_smul]
    calc (S.realOperator t (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))).ofLp.im +
          (S.realOperator t (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))).ofLp.im
        = -(S.realOperator t (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))).ofLp.im +
            (S.realOperator t (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))).ofLp.im := by
          nth_rw 1 [← him]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The canonical classical `L²(E)` solution of `∂_t u - Δ_w u + V u = 0`, `u(0) = u₀`,
constructed from the analytic semigroup generated by `Δ_w - V`. -/
def classicalSolution (V : E →ᵇ ℝ) (hV : ∀ x, 0 ≤ V x)
    (u₀ : Lp ℝ 2 (volume : Measure E)) (t : ℝ) : Lp ℝ 2 (volume : Measure E) :=
  WithLp.complexificationReCLM (Lp ℝ 2 (volume : Measure E))
    ((exists_parabolic_semigroup hV).choose.realOperator t
      (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀)))

private lemma classicalSolution_mem_range_w22 {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (u₀ : Lp ℝ 2 (volume : Measure E)) {t : ℝ} (ht : 0 < t) :
    classicalSolution V hV u₀ t ∈ LinearMap.range (w22ValueL2 (E := E)).toLinearMap := by
  set S := (exists_parabolic_semigroup hV).choose
  set hS := (exists_parabolic_semigroup hV).choose_spec.choose
  have hana : S.IsAnalyticSemigroup hS :=
    (exists_parabolic_semigroup hV).choose_spec.choose_spec.1
  have hgen : S.complexGenerator hS = (realParabolicGen V).complexifyL2 :=
    (exists_parabolic_semigroup hV).choose_spec.choose_spec.2
  obtain ⟨r, hba⟩ := (TauCeti.Semigroups.StronglyContinuousSemigroup.isAnalyticSemigroup_iff S hS)
    |>.mp hana
  have hmem_shift := hba.realOperator_mem_complexDomain ht
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀))
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_expShift S hS r,
    LinearPMap.subScalar_domain, S.expShift_realOperator_apply_of_nonneg r t ht.le] at hmem_shift
  have hmem : S.realOperator t (WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀)) ∈
      (S.complexGenerator hS).domain := by
    have hinv := (S.complexGenerator hS).domain.smul_mem
      (RCLike.ofReal (Real.exp (r * t)) : ℂ) hmem_shift
    rwa [← RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul] at hinv
  rw [hgen, LinearPMap.mem_complexifyL2_domain] at hmem
  simpa only [classicalSolution, WithLp.complexificationReCLM_apply, realParabolicGen_domain] using
    hmem.1

/-- The `W^{2,2}(E)` lift of `classicalSolution V hV u₀` for `t > 0` (and `0` for `t ≤ 0`). -/
def classicalSolutionH2 (V : E →ᵇ ℝ) (hV : ∀ x, 0 ≤ V x)
    (u₀ : Lp ℝ 2 (volume : Measure E)) (t : ℝ) : TauCeti.Wkp (volume : Measure E) ⊤ 2 2 :=
  if ht : 0 < t then (classicalSolution_mem_range_w22 hV u₀ ht).choose else 0

/-- For `t > 0`, `classicalSolutionH2 V hV u₀ t` projects to `classicalSolution V hV u₀ t` in
`L²(E)`. -/
theorem w22ValueL2_classicalSolutionH2 {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (u₀ : Lp ℝ 2 (volume : Measure E)) {t : ℝ} (ht : 0 < t) :
    w22ValueL2 (classicalSolutionH2 V hV u₀ t) = classicalSolution V hV u₀ t := by
  dsimp only [classicalSolutionH2]
  split_ifs
  exact (classicalSolution_mem_range_w22 hV u₀ ht).choose_spec

private lemma continuousOn_wkp_of_value_and_laplacian {u : ℝ → Lp ℝ 2 (volume : Measure E)}
    {uH2 : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2}
    (hu : ContinuousOn u (Set.Ioi 0))
    (hval : ∀ t > 0, w22ValueL2 (uH2 t) = u t)
    (hlap : ContinuousOn (fun t ↦ w22LaplacianL2 (uH2 t)) (Set.Ioi 0)) :
    ContinuousOn uH2 (Set.Ioi 0) := by
  obtain ⟨C, _, hbd⟩ :=
    TauCeti.Wkp.exists_norm_le_mul_sqrt_value_sq_add_laplacianL2_sq (E := E)
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hCpos : 0 < C + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.continuousWithinAt_iff.mp (hu t ht)
    (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.continuousWithinAt_iff.mp (hlap t ht)
    (ε / (2 * (C + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have hv := hB₁ hs (lt_of_lt_of_le hdist (min_le_left _ _))
  have hl := hB₂ hs (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [dist_eq_norm] at hv hl ⊢
  have hval_diff : ‖TauCeti.Wkp.value 2 (uH2 s - uH2 t)‖ = ‖u s - u t‖ := by
    rw [← toWholeL2.norm_map, ← w22ValueL2_apply, map_sub, hval s hs, hval t ht]
  have hlap_diff : ‖TauCeti.Wkp.laplacianL2 (uH2 s - uH2 t)‖ =
      ‖w22LaplacianL2 (uH2 s) - w22LaplacianL2 (uH2 t)‖ := by
    rw [← toWholeL2.norm_map, ← w22LaplacianL2_apply, map_sub]
  have hsqrt : Real.sqrt (‖u s - u t‖ ^ 2 +
      ‖w22LaplacianL2 (uH2 s) - w22LaplacianL2 (uH2 t)‖ ^ 2) ≤
      ‖u s - u t‖ + ‖w22LaplacianL2 (uH2 s) - w22LaplacianL2 (uH2 t)‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (u s - u t),
      norm_nonneg (w22LaplacianL2 (uH2 s) - w22LaplacianL2 (uH2 t))]
  calc ‖uH2 s - uH2 t‖
      ≤ C * Real.sqrt (‖TauCeti.Wkp.value 2 (uH2 s - uH2 t)‖ ^ 2 +
          ‖TauCeti.Wkp.laplacianL2 (uH2 s - uH2 t)‖ ^ 2) := hbd _
    _ ≤ (C + 1) * (‖u s - u t‖ + ‖w22LaplacianL2 (uH2 s) - w22LaplacianL2 (uH2 t)‖) := by
        rw [hval_diff, hlap_diff]
        exact mul_le_mul (by linarith) hsqrt (Real.sqrt_nonneg _) hCpos.le
    _ < (C + 1) * (ε / (2 * (C + 1)) + ε / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add hv hl) hCpos
    _ = ε := by field_simp [hCpos.ne']; ring

/-- Existence of classical solutions: `classicalSolution V hV u₀` satisfies `IsClassicalSolution`
for every bounded continuous `V ≥ 0` and every `u₀ ∈ L²(E)`. -/
theorem isClassicalSolution_classicalSolution {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (u₀ : Lp ℝ 2 (volume : Measure E)) :
    IsClassicalSolution V u₀ (classicalSolution V hV u₀) := by
  set S := (exists_parabolic_semigroup hV).choose
  set hS := (exists_parabolic_semigroup hV).choose_spec.choose
  have hgen : S.complexGenerator hS = (realParabolicGen V).complexifyL2 :=
    (exists_parabolic_semigroup hV).choose_spec.choose_spec.2
  set z₀ := WithLp.toLp 2 (TauCeti.Complexification.ofReal u₀)
  have hcont_Ici : ContinuousOn (classicalSolution V hV u₀) (Set.Ici 0) :=
    (WithLp.complexificationReCLM (Lp ℝ 2 (volume : Measure E))).continuous.comp_continuousOn
      (S.realOperator_continuousOn_Ici z₀)
  have hu0 : classicalSolution V hV u₀ 0 = u₀ := by
    rw [classicalSolution, S.realOperator_zero_apply, WithLp.complexificationReCLM_apply]
    simp
  have hmem_dom : ∀ t > 0, S.realOperator t z₀ ∈ S.domain := fun t ht ↦ by
    rw [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS, hgen,
      LinearPMap.mem_complexifyL2_domain]
    refine ⟨?_, ?_⟩
    · simpa only [classicalSolution, WithLp.complexificationReCLM_apply,
        realParabolicGen_domain] using classicalSolution_mem_range_w22 hV u₀ ht
    · rw [parabolic_semigroup_im_zero hV u₀ t]
      exact Submodule.zero_mem _
  have hderiv : ∀ t > 0,
      HasDerivAt (classicalSolution V hV u₀)
        (w22LaplacianL2 (classicalSolutionH2 V hV u₀ t) -
          mulBoundedContL2 V (classicalSolution V hV u₀ t)) t := fun t ht ↦ by
    let ε : ℝ := t / 2
    have hε : 0 < ε := half_pos ht
    have htε : 0 < t - ε := by dsimp only [ε]; linarith
    have hεt : ε < t := by dsimp only [ε]; linarith
    have hε_dom : S.realOperator ε z₀ ∈ S.domain := hmem_dom ε hε
    have hd_shift := S.realOperator_hasDerivWithinAt_Ici ⟨S.realOperator ε z₀, hε_dom⟩
      (t := t - ε) htε.le
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 (t - ε) :=
      Filter.mem_of_superset (Ioi_mem_nhds htε) Set.Ioi_subset_Ici_self
    have hd_at := hd_shift.hasDerivAt hnhds
    have hsub_d : HasDerivAt (fun s : ℝ ↦ s - ε) 1 t :=
      (hasDerivAt_id t).sub_const ε
    have hcomp := hd_at.scomp t hsub_d
    simp only [one_smul, Function.comp_def] at hcomp
    have hcongr : (fun s : ℝ ↦ S.realOperator (s - ε) (S.realOperator ε z₀)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ S.realOperator s z₀ := by
      filter_upwards [Ioi_mem_nhds hεt] with s hs
      have hsε : 0 ≤ s - ε := sub_nonneg.mpr (le_of_lt hs)
      rw [← S.realOperator_add_apply (s - ε) ε hsε hε.le, sub_add_cancel]
    have hd_z := hcomp.congr_of_eventuallyEq hcongr.symm
    have hd_re :=
      (WithLp.complexificationReCLM (Lp ℝ 2 (volume : Measure E))).hasFDerivAt.comp_hasDerivAt t
        hd_z
    refine hd_re.congr_deriv ?_
    have hst : S.realOperator (t - ε) (S.realOperator ε z₀) = S.realOperator t z₀ := by
      rw [← S.realOperator_add_apply (t - ε) ε htε.le hε.le, sub_add_cancel]
    have hst_dom : S.realOperator t z₀ ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]; exact hmem_dom t ht
    have hgen_eq : S.generator ⟨S.realOperator (t - ε) (S.realOperator ε z₀),
          by rw [S.generator_domain]; exact S.realOperator_mem_domain hε_dom⟩ =
        (realParabolicGen V).complexifyL2 ⟨S.realOperator t z₀, by rwa [← hgen]⟩ := by
      have h1 : S.generator ⟨S.realOperator (t - ε) (S.realOperator ε z₀),
            by rw [S.generator_domain]; exact S.realOperator_mem_domain hε_dom⟩ =
          S.complexGenerator hS ⟨S.realOperator t z₀, hst_dom⟩ := by
        rw [S.complexGenerator_apply hS]
        exact congrArg S.generator (Subtype.ext hst)
      rw [h1]
      exact LinearPMap.congr_fun hgen hst_dom (by rwa [← hgen])
    rw [hgen_eq, WithLp.complexificationReCLM_apply, LinearPMap.complexifyL2_apply_re]
    have hval := w22ValueL2_classicalSolutionH2 hV u₀ ht
    have hsub : (⟨(S.realOperator t z₀).ofLp.re,
        ((LinearPMap.mem_complexifyL2_domain _ _).mp (by rwa [← hgen])).1⟩ :
          (realParabolicGen V).domain) =
        ⟨w22ValueL2 (classicalSolutionH2 V hV u₀ t),
          mem_realParabolicGen_domain V (classicalSolutionH2 V hV u₀ t)⟩ := by
      apply Subtype.ext
      simpa only [classicalSolution, WithLp.complexificationReCLM_apply] using hval.symm
    rw [hsub, realParabolicGen_apply_w22, hval]
  have hderiv_cont : ContinuousOn (fun t ↦ deriv (classicalSolution V hV u₀) t) (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    let ε : ℝ := t / 2
    have hε : 0 < ε := half_pos ht_pos
    have htε : 0 < t - ε := by dsimp only [ε]; linarith
    have hεt : ε < t := by dsimp only [ε]; linarith
    have hε_dom : S.realOperator ε z₀ ∈ S.domain := hmem_dom ε hε
    let gε := S.generator ⟨S.realOperator ε z₀, by rw [S.generator_domain]; exact hε_dom⟩
    have hcont_orb : ContinuousAt (fun s : ℝ ↦
        WithLp.complexificationReCLM (Lp ℝ 2 (volume : Measure E))
          (S.realOperator (s - ε) gε)) t := by
      have h1 : ContinuousAt (fun r ↦ S.realOperator r gε) (t - ε) :=
        (S.realOperator_continuousOn_Ici gε).continuousAt
          (Filter.mem_of_superset (Ioi_mem_nhds htε) Set.Ioi_subset_Ici_self)
      have h2 : ContinuousAt (fun s : ℝ ↦ s - ε) t :=
        (continuous_id.sub continuous_const).continuousAt
      have h3 : ContinuousAt (fun s : ℝ ↦ S.realOperator (s - ε) gε) t :=
        ContinuousAt.comp (f := fun s : ℝ ↦ s - ε) (x := t) h1 h2
      exact ContinuousAt.comp (f := fun s : ℝ ↦ S.realOperator (s - ε) gε) (x := t)
        (WithLp.complexificationReCLM (Lp ℝ 2 (volume : Measure E))).continuous.continuousAt h3
    refine (hcont_orb.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hεt] with s hs
    have hsε : 0 < s - ε := sub_pos.mpr hs
    have hd_shift := S.realOperator_hasDerivWithinAt_Ici ⟨S.realOperator ε z₀, hε_dom⟩
      (t := s - ε) hsε.le
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 (s - ε) :=
      Filter.mem_of_superset (Ioi_mem_nhds hsε) Set.Ioi_subset_Ici_self
    have hsub_d : HasDerivAt (fun r : ℝ ↦ r - ε) 1 s :=
      (hasDerivAt_id s).sub_const ε
    have hd_at := (hd_shift.hasDerivAt hnhds).scomp s hsub_d
    simp only [one_smul, Function.comp_def] at hd_at
    have hcongr : (fun r : ℝ ↦ S.realOperator (r - ε) (S.realOperator ε z₀)) =ᶠ[𝓝 s]
        fun r : ℝ ↦ S.realOperator r z₀ := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      have hrε : 0 ≤ r - ε := sub_nonneg.mpr (le_of_lt hr)
      rw [← S.realOperator_add_apply (r - ε) ε hrε hε.le, sub_add_cancel]
    have hd_re : HasDerivAt (classicalSolution V hV u₀) _ s :=
      (WithLp.complexificationReCLM (Lp ℝ 2 (volume : Measure E))).hasFDerivAt.comp_hasDerivAt s
        (hd_at.congr_of_eventuallyEq hcongr.symm)
    rw [hd_re.deriv, S.realOperator_generator_map ⟨S.realOperator ε z₀, hε_dom⟩]
  have hC1 : ContDiffOn ℝ 1 (classicalSolution V hV u₀) (Set.Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)]
    refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, ?_⟩
    exact hderiv_cont.congr fun t ht ↦ derivWithin_of_isOpen isOpen_Ioi ht
  have hlap_cont : ContinuousOn (fun t ↦ w22LaplacianL2 (classicalSolutionH2 V hV u₀ t))
      (Set.Ioi 0) := by
    refine (hderiv_cont.add ((mulBoundedContL2 V).continuous.comp_continuousOn
      (hcont_Ici.mono Set.Ioi_subset_Ici_self))).congr fun t ht ↦ ?_
    change w22LaplacianL2 (classicalSolutionH2 V hV u₀ t) =
      deriv (classicalSolution V hV u₀) t + mulBoundedContL2 V (classicalSolution V hV u₀ t)
    rw [(hderiv t ht).deriv]
    abel
  have hH2_cont := continuousOn_wkp_of_value_and_laplacian
    (hcont_Ici.mono Set.Ioi_subset_Ici_self)
    (fun t ht ↦ w22ValueL2_classicalSolutionH2 hV u₀ ht) hlap_cont
  refine ⟨hcont_Ici, hu0, hC1, classicalSolutionH2 V hV u₀, hH2_cont,
    fun t ht ↦ w22ValueL2_classicalSolutionH2 hV u₀ ht, fun t ht ↦ ?_⟩
  rw [(hderiv t ht).deriv]
  abel

/-- Existence of a classical `L²(E)` solution for every bounded continuous `V ≥ 0` and
`u₀ ∈ L²(E)`. -/
theorem exists_isClassicalSolution {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (u₀ : Lp ℝ 2 (volume : Measure E)) :
    ∃ u : ℝ → Lp ℝ 2 (volume : Measure E), IsClassicalSolution V u₀ u :=
  ⟨classicalSolution V hV u₀, isClassicalSolution_classicalSolution hV u₀⟩

/-- Instantaneous `L²` norm-squared dissipation identity for any classical solution of
`∂_t u - Δ_w u + V u = 0`:
`d/dt ‖u(t)‖² = -2 (‖∇ u(t)‖² + ⟪V u(t), u(t)⟫)` for all `t > 0`. -/
theorem hasDerivAt_norm_sq {V : E →ᵇ ℝ}
    {u : ℝ → Lp ℝ 2 (volume : Measure E)}
    {uH2 : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2}
    (hC1 : ContDiffOn ℝ 1 u (Set.Ioi 0))
    (hval : ∀ t > 0, w22ValueL2 (uH2 t) = u t)
    (hpde : ∀ t > 0, deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t) = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2)
      (-2 * (‖w1pGradL2 (w22ToW1p (uH2 t))‖ ^ 2 + ⟪mulBoundedContL2 V (u t), u t⟫_ℝ)) t := by
  have hd : HasDerivAt u (deriv u t) t :=
    (hC1.differentiableOn_one.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hinner := hd.inner ℝ hd
  have hnorm_eq : (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ ⟪u s, u s⟫_ℝ :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (u s)).symm
  rw [hnorm_eq]
  refine hinner.congr_deriv ?_
  have hdu : deriv u t = w22LaplacianL2 (uH2 t) - mulBoundedContL2 V (u t) := by
    calc deriv u t
        = (deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t)) +
            (w22LaplacianL2 (uH2 t) - mulBoundedContL2 V (u t)) := by abel
      _ = w22LaplacianL2 (uH2 t) - mulBoundedContL2 V (u t) := by
            rw [hpde t ht, zero_add]
  have hgrad := inner_neg_w22LaplacianL2_eq_grad (uH2 t) (w22ToW1p (uH2 t))
  rw [w1pValueL2_w22ToW1p, hval t ht, inner_neg_left, real_inner_self_eq_norm_sq] at hgrad
  rw [real_inner_comm (deriv u t) (u t), hdu, inner_sub_left]
  linarith

/-- Uniqueness of classical `L²(E)` solutions on `[0, ∞)` when `0 ≤ V`. -/
theorem eqOn_of_isClassicalSolution {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    {u₀ : Lp ℝ 2 (volume : Measure E)} {u v : ℝ → Lp ℝ 2 (volume : Measure E)}
    (hu : IsClassicalSolution V u₀ u) (hv : IsClassicalSolution V u₀ v) :
    Set.EqOn u v (Set.Ici 0) := by
  obtain ⟨hu_cont, hu0, hu_C1, uH2, _, hu_val, hu_pde⟩ := hu
  obtain ⟨hv_cont, hv0, hv_C1, vH2, _, hv_val, hv_pde⟩ := hv
  let w := fun t ↦ u t - v t
  let wH2 := fun t ↦ uH2 t - vH2 t
  have hw_cont : ContinuousOn (fun t ↦ ‖w t‖ ^ 2) (Set.Ici 0) :=
    ((hu_cont.sub hv_cont).norm).pow 2
  have hw_C1 : ContDiffOn ℝ 1 w (Set.Ioi 0) := hu_C1.sub hv_C1
  have hw_val : ∀ t > 0, w22ValueL2 (wH2 t) = w t := fun t ht ↦ by
    dsimp only [wH2, w]; rw [map_sub, hu_val t ht, hv_val t ht]
  have hw_pde : ∀ t > 0, deriv w t - w22LaplacianL2 (wH2 t) + mulBoundedContL2 V (w t) = 0 := by
    intro t ht
    have hdu := (hu_C1.differentiableOn_one.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
    have hdv := (hv_C1.differentiableOn_one.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
    have hw_deriv : deriv w t = deriv u t - deriv v t := (hdu.sub hdv).deriv
    rw [hw_deriv]
    dsimp only [wH2, w]
    rw [map_sub, map_sub]
    calc (deriv u t - deriv v t) - (w22LaplacianL2 (uH2 t) - w22LaplacianL2 (vH2 t)) +
          (mulBoundedContL2 V (u t) - mulBoundedContL2 V (v t))
        = (deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t)) -
            (deriv v t - w22LaplacianL2 (vH2 t) + mulBoundedContL2 V (v t)) := by abel
      _ = 0 := by rw [hu_pde t ht, hv_pde t ht, sub_self]
  have hanti : AntitoneOn (fun t ↦ ‖w t‖ ^ 2) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ -2 * (‖w1pGradL2 (w22ToW1p (wH2 t))‖ ^ 2 + ⟪mulBoundedContL2 V (w t), w t⟫_ℝ))
      (convex_Ici 0) hw_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hasDerivAt_norm_sq hw_C1 hw_val hw_pde ht).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have h1 := sq_nonneg ‖w1pGradL2 (w22ToW1p (wH2 t))‖
      have h2 := inner_mulBoundedContL2_self_nonneg hV (w t)
      linarith
  intro t ht
  have hle : ‖w t‖ ^ 2 ≤ ‖w 0‖ ^ 2 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  have hw0 : w 0 = 0 := by dsimp only [w]; rw [hu0, hv0, sub_self]
  have hle0 : ‖w t‖ ^ 2 ≤ 0 := by simpa [hw0] using hle
  have hnorm0 : ‖w t‖ = 0 := by nlinarith [sq_nonneg ‖w t‖, norm_nonneg (w t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Weighted `L²` decay inequality for any classical solution of `∂_t u - Δ_w u + V u = 0` with
`0 ≤ V`: `(1 + t) * ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in 0..t, ‖u s‖ ^ 2` for all `t ≥ 0`. -/
theorem weighted_norm_sq_le {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    {u₀ : Lp ℝ 2 (volume : Measure E)} {u : ℝ → Lp ℝ 2 (volume : Measure E)}
    (hu : IsClassicalSolution V u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by
  obtain ⟨hu_cont, hu0, hu_C1, uH2, _, hu_val, hu_pde⟩ := hu
  let g : ℝ → ℝ := fun s ↦ (1 + s) * ‖u s‖ ^ 2 - ∫ r in (0 : ℝ)..s, ‖u r‖ ^ 2
  have hnorm_cont : ContinuousOn (fun s ↦ ‖u s‖ ^ 2) (Set.Ici 0) := (hu_cont.norm).pow 2
  have hprim_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, ‖u r‖ ^ 2) (Set.Icc 0 t) := by
    have hint : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Set.uIcc 0 t) volume := by
      rw [Set.uIcc_of_le ht]
      exact (hnorm_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    simpa only [Set.uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval hint
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((continuousOn_const.add continuousOn_id).mul
      (hnorm_cont.mono Set.Icc_subset_Ici_self)).sub hprim_cont
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt g
        ((1 + s) * (-2 * (‖w1pGradL2 (w22ToW1p (uH2 s))‖ ^ 2 +
          ⟪mulBoundedContL2 V (u s), u s⟫_ℝ))) s := by
    intro s hs
    have hd1 : HasDerivAt (fun r ↦ (1 + r) * ‖u r‖ ^ 2)
        (1 * ‖u s‖ ^ 2 + (1 + s) * (-2 * (‖w1pGradL2 (w22ToW1p (uH2 s))‖ ^ 2 +
          ⟪mulBoundedContL2 V (u s), u s⟫_ℝ))) s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s) |>.congr_deriv (zero_add 1)).mul
        (hasDerivAt_norm_sq hu_C1 hu_val hu_pde hs.1)
    have hint : IntervalIntegrable (fun r ↦ ‖u r‖ ^ 2) volume 0 s :=
      (hnorm_cont.mono (by rw [Set.uIcc_of_le hs.1.le]; exact Set.Icc_subset_Ici_self))
        |>.intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun r ↦ ‖u r‖ ^ 2) (𝓝 s) volume :=
      (hnorm_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs.1
    have hcs : ContinuousAt (fun r ↦ ‖u r‖ ^ 2) s :=
      (hnorm_cont.mono Set.Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds hs.1)
    have hd2 := intervalIntegral.integral_hasDerivAt_right hint hmeas hcs
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hanti : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ (1 + s) * (-2 * (‖w1pGradL2 (w22ToW1p (uH2 s))‖ ^ 2 +
        ⟪mulBoundedContL2 V (u s), u s⟫_ℝ)))
      (convex_Icc 0 t) hg_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hg_deriv s hs).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have h1 : 0 ≤ 1 + s := by linarith [hs.1]
      have h2 := sq_nonneg ‖w1pGradL2 (w22ToW1p (uH2 s))‖
      have h3 := inner_mulBoundedContL2_self_nonneg hV (u s)
      nlinarith
  have hle : g t ≤ g 0 := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hg0 : g 0 = ‖u₀‖ ^ 2 := by
    dsimp only [g]
    rw [add_zero, one_mul, hu0, intervalIntegral.integral_same, sub_zero]
  dsimp only [g] at hle
  linarith

private lemma timePrimitive_trunc_val_and_lap {V : E →ᵇ ℝ}
    {u : ℝ → Lp ℝ 2 (volume : Measure E)}
    {uH2 : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2}
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_C1 : ContDiffOn ℝ 1 u (Set.Ioi 0))
    (huH2_cont : ContinuousOn uH2 (Set.Ioi 0))
    (hu_val : ∀ t > 0, w22ValueL2 (uH2 t) = u t)
    (hu_pde : ∀ t > 0, deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t) = 0)
    {ε s : ℝ} (hε : 0 < ε) (hεs : ε ≤ s) :
    w22ValueL2 (∫ r in ε..s, uH2 r) = ∫ r in ε..s, u r ∧
      w22LaplacianL2 (∫ r in ε..s, uH2 r) =
        u s - u ε + mulBoundedContL2 V (∫ r in ε..s, u r) := by
  have hw_int : IntervalIntegrable uH2 volume ε s :=
    (huH2_cont.mono (by
      rw [Set.uIcc_of_le hεs]; intro r hr; exact lt_of_lt_of_le hε hr.1)).intervalIntegrable
  have hval : w22ValueL2 (∫ r in ε..s, uH2 r) = ∫ r in ε..s, u r := by
    rw [← (w22ValueL2 (E := E)).intervalIntegral_comp_comm hw_int]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hεs] at hr
    exact hu_val r (lt_of_lt_of_le hε hr.1)
  refine ⟨hval, ?_⟩
  rw [← (w22LaplacianL2 (E := E)).intervalIntegral_comp_comm hw_int]
  have hdu_int : IntervalIntegrable (deriv u) volume ε s := by
    have hdc : ContinuousOn (deriv u) (Set.Ioi 0) :=
      ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hu_C1).2.congr
        fun r hr ↦ (derivWithin_of_isOpen isOpen_Ioi hr).symm
    exact (hdc.mono (by
      rw [Set.uIcc_of_le hεs]; intro r hr; exact lt_of_lt_of_le hε hr.1)).intervalIntegrable
  have hu_sub : ContinuousOn u (Set.uIcc ε s) :=
    hu_cont.mono (by rw [Set.uIcc_of_le hεs]; intro r hr; exact le_trans hε.le hr.1)
  have hu_int : IntervalIntegrable u volume ε s := hu_sub.intervalIntegrable
  have hVu_int : IntervalIntegrable (fun r ↦ mulBoundedContL2 V (u r)) volume ε s :=
    ((mulBoundedContL2 V).continuous.comp_continuousOn hu_sub).intervalIntegrable
  have hc : ∫ r in ε..s, w22LaplacianL2 (uH2 r) =
      ∫ r in ε..s, (deriv u r + mulBoundedContL2 V (u r)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hεs] at hr
    have h := hu_pde r (lt_of_lt_of_le hε hr.1)
    calc w22LaplacianL2 (uH2 r)
        = (deriv u r + mulBoundedContL2 V (u r)) -
            (deriv u r - w22LaplacianL2 (uH2 r) + mulBoundedContL2 V (u r)) := by abel
      _ = deriv u r + mulBoundedContL2 V (u r) := by rw [h, sub_zero]
  rw [hc, intervalIntegral.integral_add hdu_int hVu_int,
    (mulBoundedContL2 V).intervalIntegral_comp_comm hu_int]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ by
      rw [Set.uIcc_of_le hεs] at hr
      exact (hu_C1.differentiableOn_one.differentiableAt
        (Ioi_mem_nhds (lt_of_lt_of_le hε hr.1))).hasDerivAt)
    hdu_int

private lemma timePrimitive_trunc_energy {V : E →ᵇ ℝ}
    {u : ℝ → Lp ℝ 2 (volume : Measure E)}
    {uH2 : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2}
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_C1 : ContDiffOn ℝ 1 u (Set.Ioi 0))
    (huH2_cont : ContinuousOn uH2 (Set.Ioi 0))
    (hu_val : ∀ t > 0, w22ValueL2 (uH2 t) = u t)
    (hu_pde : ∀ t > 0, deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t) = 0)
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) :
    let wε := ∫ s in ε..t, uH2 s
    (∫ s in ε..t, ‖u s‖ ^ 2) + (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p wε)‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪mulBoundedContL2 V (w22ValueL2 wε), w22ValueL2 wε⟫_ℝ =
      ⟪u ε, w22ValueL2 wε⟫_ℝ := by
  intro wε
  let W : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2 := fun s ↦ ∫ r in ε..s, uH2 r
  let Q : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p (W s))‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪mulBoundedContL2 V (w22ValueL2 (W s)), w22ValueL2 (W s)⟫_ℝ
  have hW_int : ∀ s ∈ Set.Icc ε t, IntervalIntegrable uH2 volume ε s := fun s hs ↦
    (huH2_cont.mono (by
      rw [Set.uIcc_of_le hs.1]; intro r hr; exact lt_of_lt_of_le hε hr.1)).intervalIntegrable
  have hW_deriv : ∀ s ∈ Set.Icc ε t, HasDerivAt W (uH2 s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right (hW_int s hs)
      (huH2_cont.stronglyMeasurableAtFilter isOpen_Ioi s (lt_of_lt_of_le hε hs.1))
      (huH2_cont.continuousAt (Ioi_mem_nhds (lt_of_lt_of_le hε hs.1)))
  have hQ_deriv : ∀ s ∈ Set.Icc ε t, HasDerivAt Q (⟪u ε - u s, u s⟫_ℝ) s := fun s hs ↦ by
    have hW_s := hW_deriv s hs
    have hG := ((w1pGradL2 (E := E)).comp (w22ToW1p (E := E))).hasFDerivAt.comp_hasDerivAt s hW_s
    have hVal := (w22ValueL2 (E := E)).hasFDerivAt.comp_hasDerivAt s hW_s
    have hVVal := ((mulBoundedContL2 V).comp (w22ValueL2 (E := E))).hasFDerivAt.comp_hasDerivAt
      s hW_s
    have hQ1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p (W r))‖ ^ 2)
        ⟪w1pGradL2 (w22ToW1p (W s)), w1pGradL2 (w22ToW1p (uH2 s))⟫_ℝ s := by
      have h := (hG.inner ℝ hG).const_mul (1 / 2 : ℝ)
      have heq : (fun r ↦ (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p (W r))‖ ^ 2) =
          fun r ↦ (1 / 2 : ℝ) *
            ⟪w1pGradL2 (w22ToW1p (W r)), w1pGradL2 (w22ToW1p (W r))⟫_ℝ :=
        funext fun r ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      refine h.congr_deriv ?_
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [real_inner_comm (w1pGradL2 (w22ToW1p (uH2 s)))]; ring
    have hQ2 : HasDerivAt
        (fun r ↦ (1 / 2 : ℝ) * ⟪mulBoundedContL2 V (w22ValueL2 (W r)), w22ValueL2 (W r)⟫_ℝ)
        ⟪mulBoundedContL2 V (w22ValueL2 (W s)), w22ValueL2 (uH2 s)⟫_ℝ s := by
      have h := (hVVal.inner ℝ hVal).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [inner_mulBoundedContL2 V (w22ValueL2 (uH2 s)) (w22ValueL2 (W s)),
        real_inner_comm (w22ValueL2 (uH2 s))]; ring
    refine (hQ1.add hQ2).congr_deriv ?_
    have hs0 : 0 < s := lt_of_lt_of_le hε hs.1
    rw [← inner_neg_w22LaplacianL2_eq_grad (W s) (w22ToW1p (uH2 s)), w1pValueL2_w22ToW1p,
      hu_val s hs0, ← inner_add_left]
    congr 1
    obtain ⟨hW_val_s, hW_lap_s⟩ :=
      timePrimitive_trunc_val_and_lap hu_cont hu_C1 huH2_cont hu_val hu_pde hε hs.1
    change w22ValueL2 (W s) = _ at hW_val_s
    change w22LaplacianL2 (W s) = _ at hW_lap_s
    rw [hW_lap_s, ← hW_val_s]; abel
  have hu_sub_t : ContinuousOn u (Set.uIcc ε t) :=
    hu_cont.mono (by rw [Set.uIcc_of_le hεt]; intro s hs; exact le_trans hε.le hs.1)
  have hint_q : IntervalIntegrable (fun s ↦ ⟪u ε - u s, u s⟫_ℝ) volume ε t :=
    (ContinuousOn.inner (𝕜 := ℝ) (continuousOn_const.sub hu_sub_t) hu_sub_t).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hQ_deriv s (by rwa [Set.uIcc_of_le hεt] at hs)) hint_q
  have hQε : Q ε = 0 := by simp [Q, W]
  have hQt : Q t = (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p wε)‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪mulBoundedContL2 V (w22ValueL2 wε), w22ValueL2 wε⟫_ℝ := rfl
  rw [hQε, sub_zero, hQt] at hftc
  have hsplit : (∫ s in ε..t, ⟪u ε - u s, u s⟫_ℝ) =
      ⟪u ε, ∫ s in ε..t, u s⟫_ℝ - ∫ s in ε..t, ‖u s‖ ^ 2 := by
    have hint1 : IntervalIntegrable (fun s ↦ ⟪u ε, u s⟫_ℝ) volume ε t :=
      (ContinuousOn.inner (𝕜 := ℝ) continuousOn_const hu_sub_t).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume ε t :=
      ((hu_sub_t.norm).pow 2).intervalIntegrable
    have hcongr : (∫ s in ε..t, ⟪u ε - u s, u s⟫_ℝ) =
        ∫ s in ε..t, (⟪u ε, u s⟫_ℝ - ‖u s‖ ^ 2) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2]
    congr 1
    exact (innerSL ℝ (u ε)).intervalIntegral_comp_comm hu_sub_t.intervalIntegrable
  have hw_val_t :=
    (timePrimitive_trunc_val_and_lap hu_cont hu_C1 huH2_cont hu_val hu_pde hε hεt).1
  change w22ValueL2 wε = _ at hw_val_t
  rw [hsplit, ← hw_val_t] at hftc
  linarith

private lemma exists_timePrimitive_w22_limit {V : E →ᵇ ℝ}
    {u₀ : Lp ℝ 2 (volume : Measure E)} {u : ℝ → Lp ℝ 2 (volume : Measure E)}
    {uH2 : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2}
    (hu_cont : ContinuousOn u (Set.Ici 0)) (hu0 : u 0 = u₀)
    (hu_C1 : ContDiffOn ℝ 1 u (Set.Ioi 0))
    (huH2_cont : ContinuousOn uH2 (Set.Ioi 0))
    (hu_val : ∀ t > 0, w22ValueL2 (uH2 t) = u t)
    (hu_pde : ∀ t > 0, deriv u t - w22LaplacianL2 (uH2 t) + mulBoundedContL2 V (u t) = 0)
    {t : ℝ} (ht_pos : 0 < t) :
    ∃ vH2 : TauCeti.Wkp (volume : Measure E) ⊤ 2 2,
      w22ValueL2 vH2 = (∫ s in (0 : ℝ)..t, u s) ∧
      -w22LaplacianL2 vH2 + mulBoundedContL2 V (∫ s in (0 : ℝ)..t, u s) = u₀ - u t ∧
      Tendsto (fun ε ↦ ∫ s in ε..t, uH2 s) (𝓝[>] (0 : ℝ)) (𝓝 vH2) := by
  let v : Lp ℝ 2 (volume : Measure E) := ∫ s in (0 : ℝ)..t, u s
  let w : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2 := fun ε ↦ ∫ s in ε..t, uH2 s
  let rhs : Lp ℝ 2 (volume : Measure E) := v - (u t - u₀ + mulBoundedContL2 V v)
  let cle := TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E) zero_lt_one
  let vH2 : TauCeti.Wkp (volume : Measure E) ⊤ 2 2 := (cle.symm (toWholeL2.symm rhs)).toWkp
  have hvH2_eq : w22ValueL2 vH2 - w22LaplacianL2 vH2 = rhs := by
    have h1 := TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_apply_symm_apply
      (E := E) zero_lt_one (toWholeL2.symm rhs)
    rw [TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply, one_smul,
      TauCeti.LaplacianH2Space.laplacianCLM_apply, TauCeti.LaplacianH2Space.toL2CLM_apply] at h1
    have h2 := congrArg toWholeL2 h1
    rw [map_add, map_neg, toWholeL2.apply_symm_apply] at h2
    rw [w22ValueL2_apply, w22LaplacianL2_apply, sub_eq_add_neg, add_comm]
    exact h2
  have hprim_lim : Tendsto (fun ε ↦ ∫ s in ε..t, u s) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    have hint : IntegrableOn u (Set.uIcc 0 t) volume := by
      rw [Set.uIcc_of_le ht_pos.le]
      exact (hu_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval_left hint
    rw [Set.uIcc_of_le ht_pos.le] at hc
    exact (hc 0 (Set.left_mem_Icc.mpr ht_pos.le)).mono_left
      (le_inf nhdsWithin_le_nhds (by
        rw [le_principal_iff]
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
        exact ⟨hε.1.le, hε.2.le⟩))
  have hu_lim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀) := by
    rw [← hu0]
    exact (hu_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hw_tendsto : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 vH2) := by
    let invF : Lp ℝ 2 (volume : Measure E) → TauCeti.Wkp (volume : Measure E) ⊤ 2 2 :=
      fun f ↦ TauCeti.LaplacianH2Space.toWkpCLE (cle.symm (toWholeL2.symm f))
    have hinv_cont : Continuous invF :=
      (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).continuous.comp
        (cle.symm.continuous.comp toWholeL2.symm.continuous)
    have hinv_apply (z : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
        invF (w22ValueL2 z - w22LaplacianL2 z) = z := by
      have hz : toWholeL2.symm (w22ValueL2 z - w22LaplacianL2 z) =
          TauCeti.LaplacianH2Space.negLaplacianAddConstCLM 1 ⟨z⟩ := by
        apply toWholeL2.injective
        rw [toWholeL2.apply_symm_apply, TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
          one_smul, map_add, map_neg, TauCeti.LaplacianH2Space.laplacianCLM_apply,
          TauCeti.LaplacianH2Space.toL2CLM_apply, ← w22ValueL2_apply, ← w22LaplacianL2_apply]
        abel
      dsimp only [invF]
      rw [hz, TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_symm_apply_apply,
        TauCeti.LaplacianH2Space.toWkpCLE_apply]
    have hinv_rhs : invF rhs = vH2 :=
      TauCeti.LaplacianH2Space.toWkpCLE_apply _
    have hrhs_lim : Tendsto (fun ε ↦ w22ValueL2 (w ε) - w22LaplacianL2 (w ε))
        (𝓝[>] (0 : ℝ)) (𝓝 rhs) := by
      have h1 : Tendsto (fun ε ↦ (∫ s in ε..t, u s) -
          (u t - u ε + mulBoundedContL2 V (∫ s in ε..t, u s))) (𝓝[>] (0 : ℝ)) (𝓝 rhs) :=
        hprim_lim.sub ((tendsto_const_nhds.sub hu_lim).add
          (((mulBoundedContL2 V).continuous.tendsto _).comp hprim_lim))
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      obtain ⟨h1', h2'⟩ :=
        timePrimitive_trunc_val_and_lap hu_cont hu_C1 huH2_cont hu_val hu_pde hε.1 hε.2.le
      change w22ValueL2 (w ε) = _ at h1'
      change w22LaplacianL2 (w ε) = _ at h2'
      rw [h1', h2']
    have hlim := (hinv_cont.tendsto rhs).comp hrhs_lim
    rw [hinv_rhs] at hlim
    exact hlim.congr' (Filter.Eventually.of_forall fun ε ↦ hinv_apply (w ε))
  have hv_val : w22ValueL2 vH2 = v := by
    have h1 := ((w22ValueL2 (E := E)).continuous.tendsto vH2).comp hw_tendsto
    have h1' : Tendsto (fun ε ↦ ∫ s in ε..t, u s) (𝓝[>] (0 : ℝ)) (𝓝 (w22ValueL2 vH2)) :=
      h1.congr' (by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
        exact (timePrimitive_trunc_val_and_lap hu_cont hu_C1 huH2_cont hu_val hu_pde
          hε.1 hε.2.le).1)
    exact tendsto_nhds_unique h1' hprim_lim
  have hv_pde : -w22LaplacianL2 vH2 + mulBoundedContL2 V v = u₀ - u t := by
    have h := hvH2_eq
    rw [hv_val] at h
    dsimp only [rhs] at h
    have hlap : w22LaplacianL2 vH2 = u t - u₀ + mulBoundedContL2 V v := by
      calc w22LaplacianL2 vH2 = v - (v - w22LaplacianL2 vH2) := by abel
        _ = v - (v - (u t - u₀ + mulBoundedContL2 V v)) := by rw [h]
        _ = u t - u₀ + mulBoundedContL2 V v := by abel
    rw [hlap]
    abel
  exact ⟨vH2, hv_val, hv_pde, hw_tendsto⟩

/-- **Time-primitive `W^{2,2}(E)` regularity and integral energy identity**: for any classical
solution `u` of `∂_t u - Δ_w u + V u = 0` and any `t ≥ 0`, the time primitive
`v(t) = ∫ s in 0..t, u s` admits a unique lift `vH2 ∈ W^{2,2}(E)` satisfying
`-Δ_w vH2 + V v(t) = u₀ - u(t)` and the energy identity
`(∫ s in 0..t, ‖u s‖ ^ 2) + (1 / 2) ‖∇ vH2‖ ^ 2 + (1 / 2) ⟪V v(t), v(t)⟫ = ⟪u₀, v(t)⟫`. -/
theorem existsUnique_timePrimitive_w22 {V : E →ᵇ ℝ}
    {u₀ : Lp ℝ 2 (volume : Measure E)} {u : ℝ → Lp ℝ 2 (volume : Measure E)}
    (hu : IsClassicalSolution V u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    let v : Lp ℝ 2 (volume : Measure E) := ∫ s in (0 : ℝ)..t, u s
    ∃! vH2 : TauCeti.Wkp (volume : Measure E) ⊤ 2 2,
      w22ValueL2 vH2 = v ∧
      -w22LaplacianL2 vH2 + mulBoundedContL2 V v = u₀ - u t ∧
      (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) + (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p vH2)‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪mulBoundedContL2 V v, v⟫_ℝ = ⟪u₀, v⟫_ℝ := by
  intro v
  obtain ⟨hu_cont, hu0, hu_C1, uH2, huH2_cont, hu_val, hu_pde⟩ := hu
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine ⟨0, ⟨?_, ?_, ?_⟩, fun y hy ↦ injective_w22ValueL2 ?_⟩
    · simp [v]
    · simp [v, hu0]
    · simp [v]
    · rw [hy.1, map_zero]; simp [v]
  obtain ⟨vH2, hv_val, hv_pde, hw_tendsto⟩ :=
    exists_timePrimitive_w22_limit hu_cont hu0 hu_C1 huH2_cont hu_val hu_pde ht_pos
  change w22ValueL2 vH2 = v at hv_val
  change -w22LaplacianL2 vH2 + mulBoundedContL2 V v = u₀ - u t at hv_pde
  have hv_energy : (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) +
      (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p vH2)‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪mulBoundedContL2 V v, v⟫_ℝ = ⟪u₀, v⟫_ℝ := by
    let w : ℝ → TauCeti.Wkp (volume : Measure E) ⊤ 2 2 := fun ε ↦ ∫ s in ε..t, uH2 s
    have hw_lim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 vH2) := hw_tendsto
    have hw_val_lim : Tendsto (fun ε ↦ w22ValueL2 (w ε)) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
      rw [← hv_val]
      exact ((w22ValueL2 (E := E)).continuous.tendsto vH2).comp hw_lim
    have hu_lim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀) := by
      rw [← hu0]
      exact (hu_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hint : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Set.uIcc 0 t) volume := by
      rw [Set.uIcc_of_le ht_pos.le]
      exact (((hu_cont.mono Set.Icc_subset_Ici_self).norm).pow 2).integrableOn_Icc
    have h1 : Tendsto (fun ε ↦ ∫ s in ε..t, ‖u s‖ ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval_left hint
      rw [Set.uIcc_of_le ht_pos.le] at hc
      exact (hc 0 (Set.left_mem_Icc.mpr ht_pos.le)).mono_left
        (le_inf nhdsWithin_le_nhds (by
          rw [le_principal_iff]
          filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
          exact ⟨hε.1.le, hε.2.le⟩))
    have hw1_lim : Tendsto (fun ε ↦ w22ToW1p (w ε)) (𝓝[>] (0 : ℝ)) (𝓝 (w22ToW1p vH2)) :=
      ((w22ToW1p (E := E)).continuous.tendsto vH2).comp hw_lim
    have hwg_lim : Tendsto (fun ε ↦ w1pGradL2 (w22ToW1p (w ε))) (𝓝[>] (0 : ℝ))
        (𝓝 (w1pGradL2 (w22ToW1p vH2))) :=
      ((w1pGradL2 (E := E)).continuous.tendsto (w22ToW1p vH2)).comp hw1_lim
    have h2 : Tendsto (fun ε ↦ (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p (w ε))‖ ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p vH2)‖ ^ 2)) :=
      ((hwg_lim.norm.pow 2).const_mul (1 / 2 : ℝ))
    have hwv_lim : Tendsto (fun ε ↦ mulBoundedContL2 V (w22ValueL2 (w ε))) (𝓝[>] (0 : ℝ))
        (𝓝 (mulBoundedContL2 V v)) :=
      ((mulBoundedContL2 V).continuous.tendsto v).comp hw_val_lim
    have h3 : Tendsto (fun ε ↦
        (1 / 2 : ℝ) * ⟪mulBoundedContL2 V (w22ValueL2 (w ε)), w22ValueL2 (w ε)⟫_ℝ) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * ⟪mulBoundedContL2 V v, v⟫_ℝ)) :=
      (Filter.Tendsto.inner (𝕜 := ℝ) hwv_lim hw_val_lim).const_mul (1 / 2 : ℝ)
    have hL_lim := (h1.add h2).add h3
    have hR_lim : Tendsto (fun ε ↦ ⟪u ε, w22ValueL2 (w ε)⟫_ℝ) (𝓝[>] (0 : ℝ)) (𝓝 ⟪u₀, v⟫_ℝ) :=
      Filter.Tendsto.inner (𝕜 := ℝ) hu_lim hw_val_lim
    have hL_eq_R : Tendsto (fun ε ↦ ⟪u ε, w22ValueL2 (w ε)⟫_ℝ) (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) + (1 / 2 : ℝ) * ‖w1pGradL2 (w22ToW1p vH2)‖ ^ 2 +
          (1 / 2 : ℝ) * ⟪mulBoundedContL2 V v, v⟫_ℝ)) :=
      hL_lim.congr' (by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
        exact timePrimitive_trunc_energy hu_cont hu_C1 huH2_cont hu_val hu_pde hε.1 hε.2.le)
    exact tendsto_nhds_unique hL_eq_R hR_lim
  exact ⟨vH2, ⟨hv_val, hv_pde, hv_energy⟩,
    fun y hy ↦ injective_w22ValueL2 (hy.1.trans hv_val.symm)⟩

/-- **Concrete non-vacuity witness on `E = ℝ`**: with constant potential `V = 1` and Gaussian
initial datum `u₀ = h2ValueL2 gaussianH2`, `u₀ ≠ 0` and the classical solution exhibits strict
`L²` norm decay `‖u t‖ < ‖u₀‖` for every `t > 0`. -/
theorem exists_real_gaussian_const_potential_strict_decay :
    let V : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ (1 : ℝ)
    let u₀ : Lp ℝ 2 (volume : Measure ℝ) := h2ValueL2 TauCeti.LaplacianH2Space.gaussianH2
    ∃ u : ℝ → Lp ℝ 2 (volume : Measure ℝ),
      IsClassicalSolution V u₀ u ∧ u₀ ≠ 0 ∧ ∀ t > 0, ‖u t‖ < ‖u₀‖ := by
  intro V u₀
  have hV : ∀ x : ℝ, 0 ≤ V x := fun _ ↦ zero_le_one
  have hu0_ne : u₀ ≠ 0 := fun h0 ↦
    TauCeti.LaplacianH2Space.gaussianH2_ne_zero (E := ℝ)
      (injective_h2ValueL2 (h0.trans (map_zero (h2ValueL2 (E := ℝ))).symm))
  refine ⟨classicalSolution V hV u₀, isClassicalSolution_classicalSolution hV u₀, hu0_ne, ?_⟩
  intro t ht
  obtain ⟨hcont, hu0, hC1, uH2, _, hval, hpde⟩ := isClassicalSolution_classicalSolution hV u₀
  have hVu : ∀ f : Lp ℝ 2 (volume : Measure ℝ), mulBoundedContL2 V f = f := fun f ↦ by
    apply Lp.ext
    filter_upwards [mulBoundedContL2_ae V f] with x hx
    simpa only [V, BoundedContinuousFunction.const_apply, one_mul] using hx
  let F : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * ‖classicalSolution V hV u₀ s‖ ^ 2
  have hf_cont : ContinuousOn F (Set.Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hcont.norm).pow 2)
  have hanti : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ -2 * Real.exp (2 * s) * ‖w1pGradL2 (w22ToW1p (uH2 s))‖ ^ 2)
      (convex_Ici 0) hf_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs
      have hd1 : HasDerivAt (fun r ↦ Real.exp (2 * r)) (2 * Real.exp (2 * s)) s :=
        ((HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' s)).exp).congr_deriv (by ring)
      have hd2 := hasDerivAt_norm_sq hC1 hval hpde hs
      refine (hd1.mul hd2).hasDerivWithinAt.congr_deriv ?_
      rw [hVu, real_inner_self_eq_norm_sq]
      ring
    · rw [interior_Ici] at hs
      have h1 := Real.exp_nonneg (2 * s)
      have h2 := sq_nonneg ‖w1pGradL2 (w22ToW1p (uH2 s))‖
      nlinarith
  have hle : F t ≤ F 0 := hanti (Set.mem_Ici.mpr le_rfl) ht.le ht.le
  dsimp only [F] at hle
  rw [mul_zero, Real.exp_zero, one_mul, hu0] at hle
  have hu0_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu0_ne
  have hexp_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hsq_lt : ‖classicalSolution V hV u₀ t‖ ^ 2 < ‖u₀‖ ^ 2 := by
    nlinarith [sq_nonneg ‖classicalSolution V hV u₀ t‖, sq_pos_of_pos hu0_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

end BoundedPotentialParabolic

end PotentialParabolic

end
