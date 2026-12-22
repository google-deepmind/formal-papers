/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tilt-Stable Local Minimizers and Second-Order Subdifferential Characterization

This module develops Poliquin–Rockafellar tilt stability of local minimizers on real inner
product and Hilbert spaces together with its exact second-order subdifferential calculus:

1. **Convex subdifferential agreement**: for any extended-real functional `φ : H → EReal` with
   convex real epigraph on a real inner product space `H`, `innerFrechetSubdiff φ x` and
   `innerLimitingSubdiff φ x` coincide with `TauCeti.subdifferential (innerₗ H) φ x`.
2. **Tilt-stable local minimizers**: `VariationalAnalysis.IsTiltStableMin`, unfolding API, local
   optimality, and Fermat subdifferential conditions.
3. **Moreau–Yosida second-order transformation and convex positive semidefiniteness**: exact
   equivalence between `innerSecondOrderSubdiff φ x v w` and
   `innerSecondOrderSubdiff (moreauEnvelope φ τ) (x + τ • v) v (w + τ • z)` for proper lower
   semicontinuous convex functionals (`τ > 0`), yielding positive semidefiniteness
   `0 ≤ ⟪z, w⟫_ℝ` for every `z ∈ innerSecondOrderSubdiff φ x v w`.
4. **$C^2$-perturbation sum rule**: for `f : H → ℝ` of class `C²` at `x` and arbitrary
   `g : H → EReal`, `u ∈ ∂²(f + g)(x, ∇f(x) + z)(w) ↔ u - ∇²f(x) w ∈ ∂²g(x, z)(w)`.
5. **Generalized Hessian characterization of tilt stability**: local lower-definiteness of
   `innerSecondOrderSubdiff φ` is necessary for tilt stability in any real Hilbert space and, in
   finite dimensions, both pointwise lower-definiteness at `(xBar, 0)` and local uniform
   lower-definiteness around `(xBar, 0)` characterize `IsTiltStableMin φ xBar`.
6. **Non-degenerate and sharpness witnesses**: quadratic smooth witness `(1 / 2) * ‖x‖ ^ 2`,
   nonsmooth convex witness `(1 / 2) * t ^ 2 + |t|` on `ℝ`, and flat-objective failure witness
   `fun _ ↦ 0` on nontrivial spaces.

## Main declarations

- `VariationalAnalysis.innerFrechetSubdiff_eq_subdifferential_of_convex`,
  `VariationalAnalysis.innerLimitingSubdiff_eq_subdifferential_of_convex`.
- `VariationalAnalysis.IsTiltStableMin`, `VariationalAnalysis.isTiltStableMin_def`,
  `VariationalAnalysis.isTiltStableMin_iff`, `VariationalAnalysis.IsTiltStableMin.ne_bot`,
  `VariationalAnalysis.IsTiltStableMin.ne_top`, `VariationalAnalysis.IsTiltStableMin.isLocalMin`,
  `VariationalAnalysis.IsTiltStableMin.zero_mem_innerLimitingSubdiff`,
  `VariationalAnalysis.IsTiltStableMin.zero_mem_subdifferential`.
- `VariationalAnalysis.mem_innerSecondOrderSubdiff_moreauEnvelope_iff`,
  `VariationalAnalysis.zero_le_inner_of_mem_innerSecondOrderSubdiff_of_convex`.
- `VariationalAnalysis.mem_innerSecondOrderSubdiff_add_coe_iff`.
- `VariationalAnalysis.exists_locally_lowerDefinite_of_isTiltStableMin`,
  `VariationalAnalysis.isTiltStableMin_of_lowerDefinite_innerSecondOrderSubdiff_at`,
  `VariationalAnalysis.isTiltStableMin_iff_locally_lowerDefinite_innerSecondOrderSubdiff`,
  `VariationalAnalysis.isTiltStableMin_iff_exists_lowerDefinite_innerSecondOrderSubdiff`.
- `VariationalAnalysis.isTiltStableMin_half_norm_sq`,
  `VariationalAnalysis.isTiltStableMin_half_norm_sq_add_abs_zero`,
  `VariationalAnalysis.not_isTiltStableMin_zero`.

## References

* Tran T. A. Nghia, Nghia V. Vo, Khoa V. H. Vu, *Nonsmooth Newton methods with effective
  subspaces for polyhedral regularization*, arXiv:2511.16514 (2025) (source licensed under CC0
  1.0).
-/

public section

open Filter Set
open PaperLib.Optimization.FirstOrder
open scoped Topology NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma ereal_sub_coe_eq_add_neg (a : EReal) (r : ℝ) :
    a - (r : EReal) = a + ((-r : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_add, sub_eq_add_neg]

private lemma ereal_sub_coe_le_sub_coe_iff (a d : EReal) (c b : ℝ) :
    a - (c : EReal) ≤ d - (b : EReal) ↔ a + ((b - c : ℝ) : EReal) ≤ d := by
  induction a with
  | bot => simp
  | top =>
    induction d with
    | bot => rw [ereal_sub_coe_eq_add_neg, ereal_sub_coe_eq_add_neg]; simp [-EReal.coe_sub]
    | top => simp
    | coe s => simp [← EReal.coe_sub]
  | coe s =>
    induction d with
    | bot => simp [← EReal.coe_sub, ← EReal.coe_add]
    | top => simp
    | coe t =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

private lemma sq_completion_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (a b : H) :
    κ / (1 + τ * κ) * ‖a‖ ^ 2 ≤ κ * ‖a - τ • b‖ ^ 2 + τ * ‖b‖ ^ 2 := by
  have hden : 0 < 1 + τ * κ := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hid : (κ * ‖a - τ • b‖ ^ 2 + τ * ‖b‖ ^ 2) * (1 + τ * κ) - κ * ‖a‖ ^ 2 =
      τ * ‖κ • a - (1 + τ * κ) • b‖ ^ 2 := by
    rw [norm_sub_sq_real a (τ • b), norm_sub_sq_real (κ • a) ((1 + τ * κ) • b),
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      norm_smul, Real.norm_of_nonneg hτ.le, Real.norm_of_nonneg hκ.le,
      Real.norm_of_nonneg hden.le]
    ring
  linarith [mul_nonneg hτ.le (sq_nonneg ‖κ • a - (1 + τ * κ) • b‖)]

private def shearCLE {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℝ) :
    (H × H) ≃L[ℝ] (H × H) :=
  { toFun := fun p ↦ (p.1 + t • p.2, p.2)
    map_add' := fun p q ↦ by ext <;> simp [smul_add]; abel
    map_smul' := fun c p ↦ by ext <;> simp [smul_add, smul_comm c t]
    invFun := fun p ↦ (p.1 - t • p.2, p.2)
    left_inv := fun p ↦ by ext <;> simp
    right_inv := fun p ↦ by ext <;> simp
    continuous_toFun :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).prodMk continuous_snd
    continuous_invFun :=
      (continuous_fst.sub (continuous_const.smul continuous_snd)).prodMk continuous_snd }

private lemma contDiff_moreauEnvelope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) : ContDiff ℝ 1 (TauCeti.moreauEnvelope φ τ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨TauCeti.differentiable_moreauEnvelope hφ hconv hlsc hτ, ?_⟩
  have hfd : fderiv ℝ (TauCeti.moreauEnvelope φ τ) =
      fun x ↦ innerSL ℝ (gradient (TauCeti.moreauEnvelope φ τ) x) := by
    ext x v
    have hg := TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc hτ x
    rw [← TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ x, hasGradientAt_iff_hasFDerivAt] at hg
    rw [hg.fderiv]; rfl
  rw [hfd]
  exact (innerSL ℝ).continuous.comp
    (TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hτ).continuous

private lemma gradient_moreauEnvelope_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {x v : H} (hv : v ∈ TauCeti.subdifferential (innerₗ H) φ x) :
    gradient (TauCeti.moreauEnvelope φ τ) (x + (τ : ℝ) • v) = v := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  have hprox : x = TauCeti.proximalMap φ τ (x + (τ : ℝ) • v) := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ]
    simpa [add_sub_cancel_left, inv_smul_smul₀ hτ_ne] using hv
  rw [TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ, ← hprox, add_sub_cancel_left,
    inv_smul_smul₀ hτ_ne]

/-! ### Part 1: Convex Subdifferential Agreement -/

section ConvexSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For an extended-real functional `φ : H → EReal` with convex real epigraph, the primal Fréchet
subdifferential `innerFrechetSubdiff φ x` agrees with the convex subdifferential
`TauCeti.subdifferential (innerₗ H) φ x`. -/
theorem innerFrechetSubdiff_eq_subdifferential_of_convex {φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (x : H) :
    innerFrechetSubdiff φ x = TauCeti.subdifferential (innerₗ H) φ x := by
  ext v
  rw [mem_innerFrechetSubdiff_iff, frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  simp only [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply, innerₗ_apply_apply,
    real_inner_comm]

/-- For an extended-real functional `φ : H → EReal` with convex real epigraph, the primal
Mordukhovich limiting subdifferential `innerLimitingSubdiff φ x` coincides with the convex
subdifferential `TauCeti.subdifferential (innerₗ H) φ x`. -/
theorem innerLimitingSubdiff_eq_subdifferential_of_convex {φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (x : H) :
    innerLimitingSubdiff φ x = TauCeti.subdifferential (innerₗ H) φ x := by
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · rcases hv with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
    have hmem' : ∀ n, η n ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip φ (u n) := fun n ↦
      frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv ▸ hmem n
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hbot, htop, fun y ↦ ?_⟩
    rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top]; exact le_top
    have hy_bot : φ y ≠ ⊥ :=
      TauCeti.apply_ne_bot_of_mem_subdifferential (topDualPairing ℝ H).flip (hmem' 0) y
    have hstep : ∀ n, (φ (u n)).toReal + η n (y - u n) ≤ (φ y).toReal := fun n ↦ by
      simpa only [LinearMap.flip_apply, topDualPairing_apply] using
        TauCeti.toReal_add_le_toReal_of_mem_subdifferential (topDualPairing ℝ H).flip (hmem' n)
          hy_top
    have heval : Tendsto (fun n ↦ η n (y - u n)) atTop (𝓝 ((innerSL ℝ v) (y - x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ v, y - x)).comp
        (hη.prodMk_nhds (tendsto_const_nhds.sub hu))
    have hlim : (φ x).toReal + ⟪v, y - x⟫_ℝ ≤ (φ y).toReal :=
      le_of_tendsto (hval.add heval) (Eventually.of_forall hstep)
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add,
      EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm]
    exact hlim
  · rw [← innerFrechetSubdiff_eq_subdifferential_of_convex hconv x]
    exact innerFrechetSubdiff_subset_innerLimitingSubdiff φ x

end ConvexSubdiff

/-! ### Part 2: Tilt-Stable Local Minimizers -/

section TiltStableDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `xBar : H` is a **tilt-stable local minimizer** of `φ : H → EReal` (Poliquin–Rockafellar
1998, Definition 1.1) if `φ xBar` is finite and there exist radii `γ > 0`, `δ > 0`, a mapping
`m : H → H`, and a Lipschitz constant `L : ℝ≥0` such that `m` is `L`-Lipschitz on `Metric.ball 0 δ`,
`m 0 = xBar`, and for every linear tilt `v ∈ Metric.ball 0 δ`, `m v` is the unique minimizer of
`z ↦ φ z - ⟪v, z⟫_ℝ` over `Metric.closedBall xBar γ`. -/
def IsTiltStableMin (φ : H → EReal) (xBar : H) : Prop :=
  φ xBar ≠ ⊥ ∧ φ xBar ≠ ⊤ ∧ ∃ γ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ (m : H → H) (L : ℝ≥0),
    LipschitzOnWith L m (Metric.ball 0 δ) ∧ m 0 = xBar ∧
    ∀ v ∈ Metric.ball 0 δ,
      {x ∈ Metric.closedBall xBar γ |
        IsMinOn (fun z ↦ φ z - (⟪v, z⟫_ℝ : EReal)) (Metric.closedBall xBar γ) x} = {m v}

/-- Definitional unfolding of `VariationalAnalysis.IsTiltStableMin`. -/
theorem isTiltStableMin_def (φ : H → EReal) (xBar : H) :
    IsTiltStableMin φ xBar =
      (φ xBar ≠ ⊥ ∧ φ xBar ≠ ⊤ ∧ ∃ γ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ (m : H → H) (L : ℝ≥0),
        LipschitzOnWith L m (Metric.ball 0 δ) ∧ m 0 = xBar ∧
        ∀ v ∈ Metric.ball 0 δ,
          {x ∈ Metric.closedBall xBar γ |
            IsMinOn (fun z ↦ φ z - (⟪v, z⟫_ℝ : EReal)) (Metric.closedBall xBar γ) x} = {m v}) :=
  (rfl)

/-- Characterization of `VariationalAnalysis.IsTiltStableMin`. -/
@[simp, grind =]
theorem isTiltStableMin_iff {φ : H → EReal} {xBar : H} :
    IsTiltStableMin φ xBar ↔
      φ xBar ≠ ⊥ ∧ φ xBar ≠ ⊤ ∧ ∃ γ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ (m : H → H) (L : ℝ≥0),
        LipschitzOnWith L m (Metric.ball 0 δ) ∧ m 0 = xBar ∧
        ∀ v ∈ Metric.ball 0 δ,
          {x ∈ Metric.closedBall xBar γ |
            IsMinOn (fun z ↦ φ z - (⟪v, z⟫_ℝ : EReal)) (Metric.closedBall xBar γ) x} = {m v} :=
  (Iff.rfl)

/-- A tilt-stable local minimizer never takes the value `⊥`. -/
theorem IsTiltStableMin.ne_bot {φ : H → EReal} {xBar : H} (h : IsTiltStableMin φ xBar) :
    φ xBar ≠ ⊥ := h.1

/-- A tilt-stable local minimizer never takes the value `⊤`. -/
theorem IsTiltStableMin.ne_top {φ : H → EReal} {xBar : H} (h : IsTiltStableMin φ xBar) :
    φ xBar ≠ ⊤ := h.2.1

/-- Every tilt-stable local minimizer is a local minimizer of `φ`. -/
theorem IsTiltStableMin.isLocalMin {φ : H → EReal} {xBar : H} (h : IsTiltStableMin φ xBar) :
    IsLocalMin φ xBar := by
  rcases h with ⟨_, _, γ, hγ, δ, hδ, m, _, _, hm0, hmin⟩
  have hmem : xBar ∈ {x ∈ Metric.closedBall xBar γ |
      IsMinOn (fun z ↦ φ z - (⟪(0 : H), z⟫_ℝ : EReal)) (Metric.closedBall xBar γ) x} := by
    rw [hmin 0 (Metric.mem_ball_self hδ), hm0, Set.mem_singleton_iff]
  have hmin0 : IsMinOn φ (Metric.closedBall xBar γ) xBar := by
    simpa only [inner_zero_left, EReal.coe_zero, sub_zero] using hmem.2
  exact hmin0.isLocalMin (Metric.closedBall_mem_nhds xBar hγ)

/-- First-order limiting Fermat condition for any tilt-stable local minimizer. -/
theorem IsTiltStableMin.zero_mem_innerLimitingSubdiff {φ : H → EReal} {xBar : H}
    (h : IsTiltStableMin φ xBar) : (0 : H) ∈ innerLimitingSubdiff φ xBar := by
  rw [mem_innerLimitingSubdiff_iff, map_zero]
  exact zero_mem_limitingSubdiff_of_isLocalMin h.ne_bot h.ne_top h.isLocalMin

/-- First-order convex Fermat condition: for a functional with convex epigraph, tilt stability at
`xBar` implies `0 ∈ TauCeti.subdifferential (innerₗ H) φ xBar`. -/
theorem IsTiltStableMin.zero_mem_subdifferential {φ : H → EReal} {xBar : H}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (h : IsTiltStableMin φ xBar) : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xBar := by
  rw [← innerLimitingSubdiff_eq_subdifferential_of_convex hconv xBar]
  exact h.zero_mem_innerLimitingSubdiff

end TiltStableDef

/-! ### Part 3: Moreau-Envelope Second-Order Transformation and Convex PSD -/

section MoreauSecondOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Moreau-envelope transformation of the second-order subdifferential**: for a proper, lower
semicontinuous, epigraph-convex functional `φ : H → EReal` on a real Hilbert space `H` and any
`τ > 0`, membership `z ∈ ∂²φ(x, v)(w)` is equivalent to
`z ∈ ∂²(e_τ φ)(x + τ • v, v)(w + τ • z)`. -/
theorem mem_innerSecondOrderSubdiff_moreauEnvelope_iff {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x v w z : H) :
    z ∈ innerSecondOrderSubdiff φ x v w ↔
      z ∈ innerSecondOrderSubdiff (fun u ↦ (TauCeti.moreauEnvelope φ τ u : EReal))
        (x + (τ : ℝ) • v) v (w + (τ : ℝ) • z) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  have hc1 := contDiff_moreauEnvelope hφ hconv hlsc hτ
  have hgraph : SetValuedMap.graph (innerLimitingSubdiff φ) =
      (shearCLE (H := H) (τ : ℝ)) ⁻¹'
        SetValuedMap.graph
          (innerLimitingSubdiff (fun u ↦ (TauCeti.moreauEnvelope φ τ u : EReal))) := by
    ext ⟨u, q⟩
    simp only [SetValuedMap.mem_graph_iff, Set.mem_preimage, shearCLE,
      ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      innerLimitingSubdiff_eq_subdifferential_of_convex hconv,
      innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt (hc1.contDiffAt),
      Set.mem_singleton_iff, TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ]
    constructor
    · intro hq
      have hprox : u = TauCeti.proximalMap φ τ (u + (τ : ℝ) • q) := by
        rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
          TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ]
        simpa [add_sub_cancel_left, inv_smul_smul₀ hτ_ne] using hq
      rw [← hprox, add_sub_cancel_left, inv_smul_smul₀ hτ_ne]
    · intro hq
      have hprox : u = TauCeti.proximalMap φ τ (u + (τ : ℝ) • q) := by
        have h1 : (τ : ℝ) • q = u + (τ : ℝ) • q - TauCeti.proximalMap φ τ (u + (τ : ℝ) • q) := by
          have := congrArg ((τ : ℝ) • ·) hq
          rwa [smul_inv_smul₀ hτ_ne] at this
        have h2 := sub_eq_iff_eq_add.1 h1.symm
        exact add_right_cancel (b := (τ : ℝ) • q) (by rwa [add_comm ((τ : ℝ) • q)] at h2)
      have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ
        (u + (τ : ℝ) • q)
      rw [← hprox] at hsub
      simpa [add_sub_cancel_left, inv_smul_smul₀ hτ_ne] using hsub
  have hcomp :
      ((innerSL ℝ z).comp (.fst ℝ H H) - (innerSL ℝ w).comp (.snd ℝ H H)).comp
        ((shearCLE (H := H) (τ : ℝ)).symm : (H × H) →L[ℝ] (H × H)) =
      (innerSL ℝ z).comp (.fst ℝ H H) - (innerSL ℝ (w + (τ : ℝ) • z)).comp (.snd ℝ H H) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    change ⟪z, a - (τ : ℝ) • b⟫_ℝ - ⟪w, b⟫_ℝ = ⟪z, a⟫_ℝ - ⟪w + (τ : ℝ) • z, b⟫_ℝ
    rw [inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [mem_innerSecondOrderSubdiff_iff, mem_innerLimitingCoderivative_iff,
    mem_limitingCoderivative_iff, hgraph,
    mem_limitingNormalCone_preimage_iff (shearCLE (H := H) (τ : ℝ)), hcomp]
  rfl

/-- **Convex positive semidefiniteness of `innerSecondOrderSubdiff`**: for a proper, lower
semicontinuous, epigraph-convex functional `φ : H → EReal` on a real Hilbert space `H`, every
`z ∈ innerSecondOrderSubdiff φ x v w` satisfies `0 ≤ ⟪z, w⟫_ℝ`. -/
theorem zero_le_inner_of_mem_innerSecondOrderSubdiff_of_convex {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {x v w z : H} (hz : z ∈ innerSecondOrderSubdiff φ x v w) :
    0 ≤ ⟪z, w⟫_ℝ := by
  have hstep : ∀ {τ : ℝ≥0}, 0 < τ → 0 ≤ ⟪z, w⟫_ℝ + (τ : ℝ) * ‖z‖ ^ 2 := fun {τ} hτ ↦ by
    have hz_e := (mem_innerSecondOrderSubdiff_moreauEnvelope_iff hφ hconv hlsc hτ x v w z).1 hz
    have hc1 := contDiff_moreauEnvelope hφ hconv hlsc hτ
    have hgraph_e :
        SetValuedMap.graph
            (innerLimitingSubdiff (fun u ↦ (TauCeti.moreauEnvelope φ τ u : EReal))) =
          {p : H × H | p.2 = gradient (TauCeti.moreauEnvelope φ τ) p.1} := by
      ext ⟨u, q⟩
      simp [SetValuedMap.mem_graph_iff,
        innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt (hc1.contDiffAt)]
    have hclosed : IsClosed
        (SetValuedMap.graph
          (innerLimitingSubdiff (fun u ↦ (TauCeti.moreauEnvelope φ τ u : EReal)))) := by
      rw [hgraph_e]
      exact isClosed_eq continuous_snd
        ((TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hτ).continuous.comp
          continuous_fst)
    have hv_eq : v = gradient (TauCeti.moreauEnvelope φ τ) (x + (τ : ℝ) • v) := by
      have hmem := mem_of_isClosed_of_nonempty_limitingNormalCone hclosed ⟨_, hz_e⟩
      rwa [hgraph_e] at hmem
    have hld := isLowerDefinite_innerSecondOrderSubdiff_of_strongConvexOn Filter.univ_mem
      (hc1.contDiffAt (x := x + (τ : ℝ) • v))
      (strongConvexOn_zero.2 (TauCeti.convexOn_moreauEnvelope hφ hconv hlsc hτ))
    have hz_e' : z ∈ innerSecondOrderSubdiff (fun u ↦ (TauCeti.moreauEnvelope φ τ u : EReal))
        (x + (τ : ℝ) • v) (gradient (TauCeti.moreauEnvelope φ τ) (x + (τ : ℝ) • v))
        (w + (τ : ℝ) • z) := by
      rwa [← hv_eq]
    have hineq := hld.apply hz_e'
    rw [zero_mul, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hineq
    exact hineq
  by_contra hlt
  push Not at hlt
  let t : ℝ := (-⟪z, w⟫_ℝ) / (2 * (‖z‖ ^ 2 + 1))
  have ht_pos : 0 < t := div_pos (neg_pos.2 hlt) (by positivity)
  have h0 := hstep (τ := ⟨t, ht_pos.le⟩) (NNReal.coe_pos.1 ht_pos)
  change 0 ≤ ⟪z, w⟫_ℝ + t * ‖z‖ ^ 2 at h0
  have hbd : t * ‖z‖ ^ 2 ≤ (-⟪z, w⟫_ℝ) / 2 := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [sq_nonneg ‖z‖]
  linarith

end MoreauSecondOrder

/-! ### Part 4: $C^2$-Perturbation Sum Rule -/

section SmoothSumRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mem_innerRegularCoderivative_shift_imp {F₁ F₂ : H → Set H} {G : H → H}
    {A : H →L[ℝ] H} {y ξ w u : H} (hG : HasFDerivAt G A y)
    (hshift : ∀ᶠ y' in 𝓝 y, ∀ ξ', ξ' ∈ F₁ y' ↔ ξ' - G y' ∈ F₂ y')
    (hu : u ∈ innerRegularCoderivative F₁ y (G y + ξ) w) :
    u - ContinuousLinearMap.adjoint A w ∈ innerRegularCoderivative F₂ y ξ w := by
  rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
    mem_frechetNormalCone_iff_exists_pos] at hu ⊢
  refine ⟨by simpa [add_sub_cancel_left] using (hshift.self_of_nhds (G y + ξ)).1 hu.1,
    fun ε hε ↦ ?_⟩
  let M : ℝ := ‖A‖ + 2
  have hM : 0 < M := by positivity
  let ε₁ : ℝ := min 1 (ε / (2 * (‖w‖ + 1)))
  have hε₁ : 0 < ε₁ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hu.2 (ε / (2 * M)) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hG.isLittleO.bound hε₁)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.1 hshift
  refine ⟨min δ₃ (min δ₂ (δ₁ / M)), lt_min hδ₃ (lt_min hδ₂ (div_pos hδ₁ hM)),
    fun ⟨y', ξ₂⟩ hmem₂ hnorm ↦ ?_⟩
  have hy'_le : ‖y' - y‖ ≤ ‖(y', ξ₂) - (y, ξ)‖ := norm_fst_le ((y', ξ₂) - (y, ξ))
  have hξ₂_le : ‖ξ₂ - ξ‖ ≤ ‖(y', ξ₂) - (y, ξ)‖ := norm_snd_le ((y', ξ₂) - (y, ξ))
  have hy'_δ₃ : y' ∈ Metric.ball y δ₃ := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]; exact hy'_le.trans_lt (hnorm.trans_le (min_le_left _ _))
  have hy'_δ₂ : y' ∈ Metric.ball y δ₂ := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]
    exact hy'_le.trans_lt (hnorm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hG_err : ‖G y' - G y - A (y' - y)‖ ≤ ε₁ * ‖y' - y‖ := hball₂ hy'_δ₂
  have hG_lip : ‖G y' - G y‖ ≤ (‖A‖ + 1) * ‖y' - y‖ := by
    have htri : ‖G y' - G y‖ ≤ ‖G y' - G y - A (y' - y)‖ + ‖A (y' - y)‖ := by
      simpa [sub_add_cancel] using norm_add_le (G y' - G y - A (y' - y)) (A (y' - y))
    have hε₁_le : ε₁ ≤ 1 := min_le_left _ _
    nlinarith [A.le_opNorm (y' - y), norm_nonneg (y' - y)]
  let ξ₁ : H := G y' + ξ₂
  have hmem₁ : (y', ξ₁) ∈ SetValuedMap.graph F₁ := by
    change ξ₁ ∈ F₁ y'
    rw [hball₃ hy'_δ₃ ξ₁]
    simpa [ξ₁] using hmem₂
  have hprod_le : ‖(y', ξ₁) - (y, G y + ξ)‖ ≤ M * ‖(y', ξ₂) - (y, ξ)‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖y' - y‖ ≤ M * ‖(y', ξ₂) - (y, ξ)‖
      have h1M : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg A]
      nlinarith [norm_nonneg ((y', ξ₂) - (y, ξ))]
    · change ‖ξ₁ - (G y + ξ)‖ ≤ M * ‖(y', ξ₂) - (y, ξ)‖
      have hsplit : ξ₁ - (G y + ξ) = (G y' - G y) + (ξ₂ - ξ) := by dsimp [ξ₁]; abel
      rw [hsplit]
      calc ‖(G y' - G y) + (ξ₂ - ξ)‖
          ≤ ‖G y' - G y‖ + ‖ξ₂ - ξ‖ := norm_add_le _ _
        _ ≤ (‖A‖ + 1) * ‖y' - y‖ + ‖ξ₂ - ξ‖ := add_le_add hG_lip le_rfl
        _ ≤ (‖A‖ + 1) * ‖(y', ξ₂) - (y, ξ)‖ + ‖(y', ξ₂) - (y, ξ)‖ := by gcongr
        _ = M * ‖(y', ξ₂) - (y, ξ)‖ := by dsimp [M]; ring
  have hprod_lt : ‖(y', ξ₁) - (y, G y + ξ)‖ < δ₁ := hprod_le.trans_lt <| by
    have hlt := hnorm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ hM, mul_comm] at hlt
  have hcone := hball₁ (y', ξ₁) hmem₁ hprod_lt
  change ⟪u, y' - y⟫_ℝ - ⟪w, ξ₁ - (G y + ξ)⟫_ℝ ≤
    ε / (2 * M) * ‖(y', ξ₁) - (y, G y + ξ)‖ at hcone
  change ⟪u - ContinuousLinearMap.adjoint A w, y' - y⟫_ℝ - ⟪w, ξ₂ - ξ⟫_ℝ ≤
    ε * ‖(y', ξ₂) - (y, ξ)‖
  have heval : ⟪u - ContinuousLinearMap.adjoint A w, y' - y⟫_ℝ - ⟪w, ξ₂ - ξ⟫_ℝ =
      (⟪u, y' - y⟫_ℝ - ⟪w, ξ₁ - (G y + ξ)⟫_ℝ) + ⟪w, G y' - G y - A (y' - y)⟫_ℝ := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
    have hsub : ξ₁ - (G y + ξ) - (G y' - G y - A (y' - y)) = ξ₂ - ξ + A (y' - y) := by
      dsimp [ξ₁]; abel
    have hin := congrArg (⟪w, ·⟫_ℝ) hsub
    rw [inner_sub_right, inner_add_right] at hin
    linarith
  rw [heval]
  have hterm1 : ε / (2 * M) * ‖(y', ξ₁) - (y, G y + ξ)‖ ≤ (ε / 2) * ‖(y', ξ₂) - (y, ξ)‖ :=
    (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by field_simp [hM.ne'])
  have hterm2 : ⟪w, G y' - G y - A (y' - y)⟫_ℝ ≤ (ε / 2) * ‖(y', ξ₂) - (y, ξ)‖ := by
    have hw_bd : ‖w‖ * ε₁ ≤ ε / 2 := by
      calc ‖w‖ * ε₁ ≤ ‖w‖ * (ε / (2 * (‖w‖ + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg w)
        _ ≤ (‖w‖ + 1) * (ε / (2 * (‖w‖ + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp [show ‖w‖ + 1 ≠ 0 by positivity]
    calc ⟪w, G y' - G y - A (y' - y)⟫_ℝ
        ≤ ‖w‖ * ‖G y' - G y - A (y' - y)‖ := real_inner_le_norm _ _
      _ ≤ ‖w‖ * (ε₁ * ‖y' - y‖) := mul_le_mul_of_nonneg_left hG_err (norm_nonneg w)
      _ = (‖w‖ * ε₁) * ‖y' - y‖ := by ring
      _ ≤ (ε / 2) * ‖(y', ξ₂) - (y, ξ)‖ :=
          mul_le_mul hw_bd hy'_le (norm_nonneg _) (by positivity)
  linarith

private lemma mem_innerLimitingCoderivative_shift_imp {F₁ F₂ : H → Set H} {G : H → H}
    {x ξ w u : H} (hG : ContDiffAt ℝ 1 G x)
    (hshift : ∀ᶠ y in 𝓝 x, ∀ ξ', ξ' ∈ F₁ y ↔ ξ' - G y ∈ F₂ y)
    (hu : u ∈ innerLimitingCoderivative F₁ x (G x + ξ) w) :
    u - ContinuousLinearMap.adjoint (fderiv ℝ G x) w ∈ innerLimitingCoderivative F₂ x ξ w := by
  rw [mem_innerLimitingCoderivative_iff_exists_seq] at hu ⊢
  rcases hu with ⟨xn, un, yn, wn, hmem, hxn, hyn, hwn, hun⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hxn.eventually ((hG.eventually (by decide)).and hshift.eventually_nhds))
  refine ⟨fun n ↦ xn (n + N),
    fun n ↦ un (n + N) - ContinuousLinearMap.adjoint (fderiv ℝ G (xn (n + N))) (wn (n + N)),
    fun n ↦ yn (n + N) - G (xn (n + N)), fun n ↦ wn (n + N), fun n ↦ ?_,
    hxn.comp (tendsto_add_atTop_nat N), ?_, hwn.comp (tendsto_add_atTop_nat N), ?_⟩
  · have hpair := hN (n + N) (Nat.le_add_left N n)
    have hmem_n : un (n + N) ∈ innerRegularCoderivative F₁ (xn (n + N))
        (G (xn (n + N)) + (yn (n + N) - G (xn (n + N)))) (wn (n + N)) := by
      simpa only [add_sub_cancel] using hmem (n + N)
    exact mem_innerRegularCoderivative_shift_imp
      (hpair.1.differentiableAt one_ne_zero).hasFDerivAt hpair.2 hmem_n
  · have hlim := (hyn.comp (tendsto_add_atTop_nat N)).sub
      ((hG.continuousAt.tendsto.comp hxn).comp (tendsto_add_atTop_nat N))
    simpa only [Function.comp_apply, add_sub_cancel_left] using hlim
  · have hfd : Tendsto (fun n ↦ fderiv ℝ G (xn (n + N))) atTop (𝓝 (fderiv ℝ G x)) :=
      ((hG.continuousAt_fderiv one_ne_zero).tendsto.comp hxn).comp (tendsto_add_atTop_nat N)
    have hadj : Tendsto
        (fun n ↦ ContinuousLinearMap.adjoint (fderiv ℝ G (xn (n + N)))) atTop
        (𝓝 (ContinuousLinearMap.adjoint (fderiv ℝ G x))) :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.tendsto _).comp hfd
    have happ := (isBoundedBilinearMap_apply.continuous.tendsto
      (ContinuousLinearMap.adjoint (fderiv ℝ G x), w)).comp
      (hadj.prodMk_nhds (hwn.comp (tendsto_add_atTop_nat N)))
    exact (hun.comp (tendsto_add_atTop_nat N)).sub happ

/-- **$C^2$-perturbation sum rule for `innerSecondOrderSubdiff`** (Mordukhovich 2006, Prop. 1.121):
if `f : H → ℝ` is `C²` at `x` and `g : H → EReal` is arbitrary, then
`u ∈ ∂²(f + g)(x, ∇f(x) + z)(w) ↔ u - ∇²f(x) w ∈ ∂²g(x, z)(w)`. -/
theorem mem_innerSecondOrderSubdiff_add_coe_iff {f : H → ℝ} {g : H → EReal} {x z w u : H}
    (hf : ContDiffAt ℝ 2 f x) :
    u ∈ innerSecondOrderSubdiff (fun y ↦ (f y : EReal) + g y) x (gradient f x + z) w ↔
      u - fderiv ℝ (gradient f) x w ∈ innerSecondOrderSubdiff g x z w := by
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient f) x :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.contDiffAt.comp x
      (hf.fderiv_right (m := 1) (by norm_num))
  have hadj : ContinuousLinearMap.adjoint (fderiv ℝ (gradient f) x) = fderiv ℝ (gradient f) x :=
    adjoint_fderiv_gradient_eq_of_contDiffAt hf
  have hshift : ∀ᶠ y in 𝓝 x, ∀ ξ',
      ξ' ∈ innerLimitingSubdiff (fun y' ↦ (f y' : EReal) + g y') y ↔
        ξ' - gradient f y ∈ innerLimitingSubdiff g y := by
    filter_upwards [(hf.of_le one_le_two).eventually (by decide)] with y hy ξ'
    have hfun : (fun y' ↦ (f y' : EReal) + g y') = fun y' ↦ g y' + (f y' : EReal) := by
      ext y'; exact add_comm _ _
    have hfd_y : fderiv ℝ f y = innerSL ℝ (gradient f y) := by
      have hg' := (hy.differentiableAt one_ne_zero).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg'
      rw [hg'.fderiv]; ext v; rfl
    rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff, hfun,
      mem_limitingSubdiff_add_coe_iff_of_contDiffAt hy, hfd_y, ← map_sub]
  constructor
  · intro hu
    have h := mem_innerLimitingCoderivative_shift_imp hgrad_c1 hshift hu
    rwa [hadj] at h
  · intro hu
    rw [mem_innerSecondOrderSubdiff_iff] at hu
    have hshift' : ∀ᶠ y in 𝓝 x, ∀ ξ',
        ξ' ∈ innerLimitingSubdiff g y ↔
          ξ' - (-gradient f y) ∈ innerLimitingSubdiff (fun y' ↦ (f y' : EReal) + g y') y := by
      filter_upwards [hshift] with y hy ξ'
      simpa only [add_sub_cancel_right, sub_neg_eq_add] using (hy (ξ' + gradient f y)).symm
    have hu' : u - fderiv ℝ (gradient f) x w ∈
        innerLimitingCoderivative (innerLimitingSubdiff g) x
          ((-gradient f x) + (gradient f x + z)) w := by
      simpa only [neg_add_cancel_left] using hu
    have h := mem_innerLimitingCoderivative_shift_imp hgrad_c1.neg hshift' hu'
    have hneg_fd : fderiv ℝ (fun y ↦ -gradient f y) x = -fderiv ℝ (gradient f) x :=
      fderiv_fun_neg (𝕜 := ℝ)
    rw [hneg_fd, map_neg, hadj, neg_apply, sub_neg_eq_add, sub_add_cancel] at h
    exact h

end SmoothSumRule

/-! ### Part 5: Characterization of Tilt Stability via Generalized Hessian -/

section TiltCharacterization

private lemma local_baillon_haddad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ψ : H → ℝ} {m : H → H} {δ₁ : ℝ} {L : ℝ≥0} (hδ₁ : 0 < δ₁)
    (hsub : ∀ v₁ ∈ Metric.ball (0 : H) δ₁, ∀ v₂ ∈ Metric.ball (0 : H) δ₁,
      ψ v₁ + ⟪m v₁, v₂ - v₁⟫_ℝ ≤ ψ v₂)
    (hLip : LipschitzOnWith L m (Metric.ball (0 : H) δ₁)) :
    ∀ v₁ ∈ Metric.ball (0 : H) (δ₁ / 3), ∀ v₂ ∈ Metric.ball (0 : H) (δ₁ / 3),
      ((L : ℝ) + 1)⁻¹ * ‖m v₁ - m v₂‖ ^ 2 ≤ ⟪v₁ - v₂, m v₁ - m v₂⟫_ℝ := by
  let M : ℝ := (L : ℝ) + 1
  have hM : 0 < M := by positivity
  have hgrad : ∀ v ∈ Metric.ball (0 : H) δ₁, HasGradientAt ψ (m v) v := fun v hv ↦ by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r, hr, hball_r⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hv)
    filter_upwards [Metric.ball_mem_nhds (0 : H) (lt_min hr (div_pos hc hM))] with h hh
    have hh_norm : ‖h‖ < min r (c / M) := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hvh : v + h ∈ Metric.ball (0 : H) δ₁ :=
      hball_r (Metric.mem_ball.2 (by
        rw [dist_eq_norm, add_sub_cancel_left]; exact hh_norm.trans_le (min_le_left _ _)))
    have hlow := hsub v hv (v + h) hvh
    have hupp := hsub (v + h) hvh v hv
    rw [add_sub_cancel_left] at hlow
    rw [show v - (v + h) = -h by abel, inner_neg_right] at hupp
    have hnonneg : 0 ≤ ψ (v + h) - ψ v - ⟪m v, h⟫_ℝ := by linarith
    have hlip_h : ‖m (v + h) - m v‖ ≤ L * ‖h‖ := by
      simpa [dist_eq_norm, add_sub_cancel_left] using hLip.dist_le_mul (v + h) hvh v hv
    have hle : ψ (v + h) - ψ v - ⟪m v, h⟫_ℝ ≤ M * ‖h‖ ^ 2 := by
      have h1 : ψ (v + h) - ψ v - ⟪m v, h⟫_ℝ ≤ ⟪m (v + h) - m v, h⟫_ℝ := by
        rw [inner_sub_left]; linarith
      have h2 := (real_inner_le_norm (m (v + h) - m v) h).trans
        (mul_le_mul_of_nonneg_right hlip_h (norm_nonneg h))
      dsimp [M]; nlinarith [sq_nonneg ‖h‖]
    have hMh : M * ‖h‖ ≤ c := by
      have hlt := (lt_div_iff₀ hM).1 (hh_norm.trans_le (min_le_right _ _))
      linarith [mul_comm ‖h‖ M]
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc ψ (v + h) - ψ v - ⟪m v, h⟫_ℝ ≤ M * ‖h‖ ^ 2 := hle
      _ = (M * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hMh (norm_nonneg h)
  have hdesc : ∀ v₁ ∈ Metric.ball (0 : H) δ₁, ∀ v₂ ∈ Metric.ball (0 : H) δ₁,
      ψ v₂ ≤ ψ v₁ + ⟪m v₁, v₂ - v₁⟫_ℝ + (M / 2) * ‖v₂ - v₁‖ ^ 2 := fun v₁ hv₁ v₂ hv₂ ↦ by
    let α : ℝ → ℝ := fun t ↦
      ψ (v₁ + t • (v₂ - v₁)) - (ψ v₁ + t * ⟪m v₁, v₂ - v₁⟫_ℝ + (M / 2) * t ^ 2 * ‖v₂ - v₁‖ ^ 2)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        v₁ + t • (v₂ - v₁) ∈ Metric.ball (0 : H) δ₁ := fun t ht ↦ by
      rw [show v₁ + t • (v₂ - v₁) = (1 - t) • v₁ + t • v₂ by
        rw [smul_sub, sub_smul, one_smul]; abel]
      exact (convex_ball (0 : H) δ₁) hv₁ hv₂ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt α
        (⟪m (v₁ + t • (v₂ - v₁)) - m v₁, v₂ - v₁⟫_ℝ - M * t * ‖v₂ - v₁‖ ^ 2) t := fun t ht ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ v₁ + s • (v₂ - v₁)) (v₂ - v₁) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (v₂ - v₁)).const_add v₁
      have hg_t : HasFDerivAt ψ (innerSL ℝ (m (v₁ + t • (v₂ - v₁)))) (v₁ + t • (v₂ - v₁)) :=
        (hasGradientAt_iff_hasFDerivAt.1 (hgrad _ (hseg t ht))).congr_fderiv (by ext w; rfl)
      have h2 : HasDerivAt
          (fun s : ℝ ↦ ψ v₁ + s * ⟪m v₁, v₂ - v₁⟫_ℝ + (M / 2) * s ^ 2 * ‖v₂ - v₁‖ ^ 2)
          (⟪m v₁, v₂ - v₁⟫_ℝ + M * t * ‖v₂ - v₁‖ ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ ψ v₁ + s * ⟪m v₁, v₂ - v₁⟫_ℝ) ⟪m v₁, v₂ - v₁⟫_ℝ t := by
          simpa using ((hasDerivAt_id' t).mul_const ⟪m v₁, v₂ - v₁⟫_ℝ).const_add (ψ v₁)
        have hb : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2 * ‖v₂ - v₁‖ ^ 2)
            (M * t * ‖v₂ - v₁‖ ^ 2) t := by
          convert (((hasDerivAt_pow 2 t).const_mul (M / 2)).mul_const (‖v₂ - v₁‖ ^ 2)) using 1
          ring
        exact ha.add hb
      exact ((hg_t.comp_hasDerivAt t hl).sub h2).congr_deriv (by
        simp only [innerSL_apply_apply, inner_sub_left]; ring)
    have hanti : AntitoneOn α (Set.Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have ht_icc := interior_subset ht
      rw [(hderiv t ht_icc).deriv]
      have hlip_t : ‖m (v₁ + t • (v₂ - v₁)) - m v₁‖ ≤ L * (t * ‖v₂ - v₁‖) := by
        simpa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_icc.1] using
          hLip.dist_le_mul (v₁ + t • (v₂ - v₁)) (hseg t ht_icc) v₁ hv₁
      have hcs := (real_inner_le_norm (m (v₁ + t • (v₂ - v₁)) - m v₁) (v₂ - v₁)).trans
        (mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _))
      dsimp [M]; nlinarith [ht_icc.1, sq_nonneg ‖v₂ - v₁‖]
    have h10 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    dsimp [α] at h10
    simp only [one_smul, add_sub_cancel, one_mul, one_pow, zero_smul, add_zero, zero_mul,
      zero_pow two_ne_zero, mul_zero, sub_self] at h10
    linarith
  have hhalf : ∀ v₁ ∈ Metric.ball (0 : H) (δ₁ / 3), ∀ v₂ ∈ Metric.ball (0 : H) (δ₁ / 3),
      (2 * M)⁻¹ * ‖m v₂ - m v₁‖ ^ 2 ≤ ψ v₂ - ψ v₁ - ⟪m v₁, v₂ - v₁⟫_ℝ := fun v₁ hv₁ v₂ hv₂ ↦ by
    have hv₁' : v₁ ∈ Metric.ball (0 : H) δ₁ := Metric.ball_subset_ball (by linarith) hv₁
    have hv₂' : v₂ ∈ Metric.ball (0 : H) δ₁ := Metric.ball_subset_ball (by linarith) hv₂
    let w : H := v₂ - M⁻¹ • (m v₂ - m v₁)
    have hw : w ∈ Metric.ball (0 : H) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right] at hv₁ hv₂ ⊢
      have hlip12 : ‖m v₂ - m v₁‖ ≤ L * ‖v₂ - v₁‖ := by
        simpa [dist_eq_norm] using hLip.dist_le_mul v₂ hv₂' v₁ hv₁'
      have hLM : M⁻¹ * (L : ℝ) ≤ 1 := by
        rw [inv_mul_le_iff₀ hM, mul_one]; dsimp [M]; linarith
      calc ‖w‖ ≤ ‖v₂‖ + ‖M⁻¹ • (m v₂ - m v₁)‖ := norm_sub_le _ _
        _ = ‖v₂‖ + M⁻¹ * ‖m v₂ - m v₁‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
        _ ≤ ‖v₂‖ + M⁻¹ * (L * ‖v₂ - v₁‖) := by gcongr
        _ = ‖v₂‖ + (M⁻¹ * (L : ℝ)) * ‖v₂ - v₁‖ := by ring
        _ ≤ ‖v₂‖ + 1 * (‖v₂‖ + ‖v₁‖) := by gcongr; exact norm_sub_le v₂ v₁
        _ < δ₁ := by linarith
    have h1 := hsub v₁ hv₁' w hw
    have h2 := hdesc v₂ hv₂' w hw
    rw [show w - v₁ = (v₂ - v₁) - M⁻¹ • (m v₂ - m v₁) by dsimp [w]; abel,
      inner_sub_right, real_inner_smul_right] at h1
    rw [show w - v₂ = -(M⁻¹ • (m v₂ - m v₁)) by dsimp [w]; abel,
      inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hM.le), mul_pow] at h2
    have hsq : M⁻¹ * ⟪m v₂, m v₂ - m v₁⟫_ℝ - M⁻¹ * ⟪m v₁, m v₂ - m v₁⟫_ℝ =
        M⁻¹ * ‖m v₂ - m v₁‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    have hcoeff : M⁻¹ - (M / 2) * (M⁻¹ ^ 2) = (2 * M)⁻¹ := by field_simp [hM.ne']; ring
    have hcomb : (M⁻¹ - (M / 2) * (M⁻¹ ^ 2)) * ‖m v₂ - m v₁‖ ^ 2 ≤
        ψ v₂ - ψ v₁ - ⟪m v₁, v₂ - v₁⟫_ℝ := by nlinarith [h1, h2, hsq]
    rwa [hcoeff] at hcomb
  intro v₁ hv₁ v₂ hv₂
  have h12 := hhalf v₁ hv₁ v₂ hv₂
  have h21 := hhalf v₂ hv₂ v₁ hv₁
  rw [norm_sub_rev (m v₂) (m v₁)] at h12
  have hsum_in : ⟪v₁ - v₂, m v₁ - m v₂⟫_ℝ = -(⟪m v₁, v₂ - v₁⟫_ℝ + ⟪m v₂, v₁ - v₂⟫_ℝ) := by
    rw [real_inner_comm (m v₁ - m v₂) (v₁ - v₂), inner_sub_left, inner_sub_right, inner_sub_right,
      inner_sub_right]
    ring
  have hcoeff : (2 * M)⁻¹ + (2 * M)⁻¹ = M⁻¹ := by field_simp [hM.ne']; ring
  have hres : M⁻¹ * ‖m v₁ - m v₂‖ ^ 2 ≤ ⟪v₁ - v₂, m v₁ - m v₂⟫_ℝ := by
    nlinarith [h12, h21, hsum_in, hcoeff]
  exact hres

private lemma tilt_subdiff_local_strongMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} {xBar : H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (htilt : IsTiltStableMin φ xBar) :
    ∃ δ₁ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ x₁ v₁ x₂ v₂ : H,
      v₁ ∈ TauCeti.subdifferential (innerₗ H) φ x₁ →
      v₂ ∈ TauCeti.subdifferential (innerₗ H) φ x₂ →
      v₁ ∈ Metric.ball (0 : H) (δ₁ / 3) → v₂ ∈ Metric.ball (0 : H) (δ₁ / 3) →
      κ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ := by
  rcases htilt with ⟨_, hxtop, γ, hγ, δ, hδ, m, L, hLip, hm0, hmin⟩
  let δ₁ : ℝ := min δ (γ / (2 * ((L : ℝ) + 1)))
  have hδ₁ : 0 < δ₁ := lt_min hδ (by positivity)
  have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
  have hm_ball : ∀ v ∈ Metric.ball (0 : H) δ₁, m v ∈ Metric.ball xBar (γ / 2) := fun v hv ↦ by
    have hv_norm : ‖v‖ < δ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    rw [Metric.mem_ball, ← hm0]
    have hd := hLip.dist_le_mul v (Metric.ball_subset_ball hδ₁_le hv) 0 (Metric.mem_ball_self hδ)
    rw [dist_zero_right] at hd
    have hv_lt : ‖v‖ < γ / (2 * ((L : ℝ) + 1)) := hv_norm.trans_le (min_le_right _ _)
    calc dist (m v) (m 0) ≤ (L : ℝ) * ‖v‖ := hd
      _ ≤ ((L : ℝ) + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
      _ < ((L : ℝ) + 1) * (γ / (2 * ((L : ℝ) + 1))) := mul_lt_mul_of_pos_left hv_lt (by positivity)
      _ = γ / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
  have hm_sub : ∀ v ∈ Metric.ball (0 : H) δ₁,
      v ∈ TauCeti.subdifferential (innerₗ H) φ (m v) := fun v hv ↦ by
    have hmv_min : IsMinOn (fun z ↦ φ z - (⟪v, z⟫_ℝ : EReal)) (Metric.closedBall xBar γ) (m v) := by
      have hmem : m v ∈ {x ∈ Metric.closedBall xBar γ |
          IsMinOn (fun z ↦ φ z - (⟪v, z⟫_ℝ : EReal)) (Metric.closedBall xBar γ) x} := by
        rw [hmin v (Metric.ball_subset_ball hδ₁_le hv), Set.mem_singleton_iff]
      exact hmem.2
    have hmv_top : φ (m v) ≠ ⊤ := by
      have hle := isMinOn_iff.1 hmv_min xBar (Metric.mem_closedBall_self hγ.le)
      intro htop
      rw [htop, ereal_sub_coe_eq_add_neg, EReal.top_add_coe] at hle
      have hbar_top : φ xBar - (⟪v, xBar⟫_ℝ : EReal) ≠ ⊤ := by
        rw [ereal_sub_coe_eq_add_neg]; exact EReal.add_ne_top hxtop (EReal.coe_ne_top _)
      exact hbar_top (top_le_iff.1 hle)
    let ψ_v : H → EReal := fun z ↦ φ z + ((innerₗ H z (-v) + 0 : ℝ) : EReal)
    have hψ_eq : ψ_v = fun z ↦ φ z - (⟪v, z⟫_ℝ : EReal) := by
      ext z
      simp only [ψ_v, innerₗ_apply_apply, inner_neg_right, add_zero, real_inner_comm v z]
      exact (ereal_sub_coe_eq_add_neg (φ z) ⟪v, z⟫_ℝ).symm
    have hψ_conv : Convex ℝ {p : H × ℝ | ψ_v p.1 ≤ (p.2 : EReal)} :=
      (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) (-v) 0).2 hconv
    have hmv_loc : IsLocalMin ψ_v (m v) := by
      rw [hψ_eq]
      exact hmv_min.isLocalMin
        (Metric.closedBall_mem_nhds_of_mem (Metric.ball_subset_ball (half_lt_self hγ).le
          (hm_ball v hv)))
    have h0_sub : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) ψ_v (m v) := by
      rw [← innerFrechetSubdiff_eq_subdifferential_of_convex hψ_conv, mem_innerFrechetSubdiff_iff,
        map_zero]
      exact zero_mem_frechetSubdiff_of_isLocalMin
        (by rw [hψ_eq]; dsimp only; rw [ereal_sub_coe_eq_add_neg]
            exact fun h ↦ (EReal.add_eq_bot_iff.1 h).elim (hφ.ne_bot _) (EReal.coe_ne_bot _))
        (by rw [hψ_eq]; dsimp only; rw [ereal_sub_coe_eq_add_neg]
            exact EReal.add_ne_top hmv_top (EReal.coe_ne_top _))
        hmv_loc
    simpa only [zero_sub, neg_neg] using
      (TauCeti.mem_subdifferential_add_affine_iff (innerₗ H) (-v) 0).1 h0_sub
  have hm_uniq : ∀ v ∈ Metric.ball (0 : H) δ₁, ∀ x : H,
      v ∈ TauCeti.subdifferential (innerₗ H) φ x → x = m v := fun v hv x hx ↦ by
    by_contra hne
    have hnorm_pos : 0 < ‖x - m v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    let t : ℝ := min (1 / 2) ((γ / 2) / ‖x - m v‖)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let z : H := (1 - t) • m v + t • x
    have hz_sub : v ∈ TauCeti.subdifferential (innerₗ H) φ z :=
      TauCeti.convex_setOf_mem_subdifferential (innerₗ H) hconv v (hm_sub v hv) hx
        (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) ht_pos.le (sub_add_cancel 1 t)
    have hz_cb : z ∈ Metric.closedBall xBar γ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hmv_lt : ‖m v - xBar‖ < γ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hm_ball v hv
      have ht_bd : t * ‖x - m v‖ ≤ γ / 2 := (le_div_iff₀ hnorm_pos).1 (min_le_right _ _)
      calc ‖z - xBar‖ ≤ ‖m v - xBar‖ + ‖t • (x - m v)‖ := by
            rw [show z - xBar = (m v - xBar) + t • (x - m v) by dsimp [z]; module]
            exact norm_add_le _ _
        _ = ‖m v - xBar‖ + t * ‖x - m v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ γ := by linarith
    have hz_min : IsMinOn (fun y ↦ φ y - (⟪v, y⟫_ℝ : EReal)) (Metric.closedBall xBar γ) z := by
      rw [isMinOn_iff]
      intro y _
      rw [ereal_sub_coe_le_sub_coe_iff]
      have h := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hz_sub y
      rwa [innerₗ_apply_apply, real_inner_comm, inner_sub_right] at h
    have hz_eq : z = m v := by
      have hmem : z ∈ {y ∈ Metric.closedBall xBar γ |
          IsMinOn (fun u ↦ φ u - (⟪v, u⟫_ℝ : EReal)) (Metric.closedBall xBar γ) y} :=
        ⟨hz_cb, hz_min⟩
      rwa [hmin v (Metric.ball_subset_ball hδ₁_le hv), Set.mem_singleton_iff] at hmem
    have hsmul : t • (x - m v) = 0 := by
      rw [← show z - m v = t • (x - m v) by dsimp [z]; module, hz_eq, sub_self]
    exact hne (sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_left ht_pos.ne'))
  let ψ : H → ℝ := fun v ↦ (TauCeti.fenchelConjugate (innerₗ H) φ v).toReal
  have hψ_sub : ∀ v₁ ∈ Metric.ball (0 : H) δ₁, ∀ v₂ ∈ Metric.ball (0 : H) δ₁,
      ψ v₁ + ⟪m v₁, v₂ - v₁⟫_ℝ ≤ ψ v₂ := fun v₁ hv₁ v₂ hv₂ ↦ by
    have hconj₁ : m v₁ ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) φ) v₁ := by
      simpa only [flip_innerₗ] using
        TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H)
          (hm_sub v₁ hv₁)
    simpa only [ψ, innerₗ_apply_apply, real_inner_comm] using
      TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hconj₁
        (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) (hm_sub v₂ hv₂))
  have hbh := local_baillon_haddad hδ₁ hψ_sub (hLip.mono (Metric.ball_subset_ball hδ₁_le))
  refine ⟨δ₁, hδ₁, ((L : ℝ) + 1)⁻¹, by positivity, fun x₁ v₁ x₂ v₂ hx₁ hx₂ hv₁ hv₂ ↦ ?_⟩
  rw [hm_uniq v₁ (Metric.ball_subset_ball (by linarith) hv₁) x₁ hx₁,
    hm_uniq v₂ (Metric.ball_subset_ball (by linarith) hv₂) x₂ hx₂]
  exact hbh v₁ hv₁ v₂ hv₂

/-- **Necessity of local generalized-Hessian lower-definiteness** on any real Hilbert space `H`:
if `xBar` is a tilt-stable local minimizer of a proper, lower semicontinuous, epigraph-convex
functional `φ : H → EReal`, then `innerSecondOrderSubdiff φ x v` is uniformly `κ`-lower-definite
(`κ > 0`) on a neighborhood of `(xBar, 0)` in the graph of `TauCeti.subdifferential (innerₗ H) φ`.
-/
theorem exists_locally_lowerDefinite_of_isTiltStableMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} {xBar : H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (htilt : IsTiltStableMin φ xBar) :
    ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ x v : H, v ∈ TauCeti.subdifferential (innerₗ H) φ x →
        ‖x - xBar‖ ≤ r → ‖v‖ ≤ r →
        IsLowerDefinite (innerSecondOrderSubdiff φ x v) κ := by
  obtain ⟨δ₁, hδ₁, κ, hκ, hmono⟩ := tilt_subdiff_local_strongMonotone hφ hconv htilt
  refine ⟨κ, hκ, δ₁ / 6, by positivity, fun x v hv _ hv_norm w z hz ↦ ?_⟩
  have hstep : ∀ n : ℕ,
      let t : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      κ * ‖w + t • z‖ ^ 2 ≤ (1 + t * κ) * (⟪z, w⟫_ℝ + t * ‖z‖ ^ 2) := fun n ↦ by
    let t : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    let τ : ℝ≥0 := ⟨t, ht_pos.le⟩
    have hτ : 0 < τ := NNReal.coe_pos.1 ht_pos
    have hτ_eq : (τ : ℝ) = t := rfl
    let g : H → ℝ := TauCeti.moreauEnvelope φ τ
    let y₀ : H := x + t • v
    let ε_τ : ℝ := t * (δ₁ / 6)
    have hε_τ : 0 < ε_τ := by positivity
    have hgrad_y₀ : gradient g y₀ = v := gradient_moreauEnvelope_add_smul hφ hconv hlsc hτ hv
    have hsc : StrongConvexOn (Metric.ball y₀ ε_τ) (κ / (1 + t * κ)) g := by
      rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt (convex_ball y₀ ε_τ)
        (g := gradient g) (fun y _ ↦ by
          rw [TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ y]
          exact TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc hτ y)]
      intro y₁ hy₁ y₂ hy₂
      have hv_ball : ∀ y ∈ Metric.ball y₀ ε_τ, gradient g y ∈ Metric.ball (0 : H) (δ₁ / 3) := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right]
        have hlip_g := (TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hτ).dist_le_mul
          y y₀
        rw [hgrad_y₀, NNReal.coe_inv, hτ_eq, dist_eq_norm, dist_eq_norm] at hlip_g
        have hy_lt : ‖y - y₀‖ < t * (δ₁ / 6) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have hdiff : ‖gradient g y - v‖ < δ₁ / 6 := calc
          ‖gradient g y - v‖ ≤ t⁻¹ * ‖y - y₀‖ := hlip_g
          _ < t⁻¹ * (t * (δ₁ / 6)) := mul_lt_mul_of_pos_left hy_lt (inv_pos.2 ht_pos)
          _ = δ₁ / 6 := by field_simp [ht_pos.ne']
        have htri : ‖gradient g y‖ ≤ ‖gradient g y - v‖ + ‖v‖ := by
          simpa [sub_add_cancel] using norm_add_le (gradient g y - v) v
        linarith
      let p₁ : H := TauCeti.proximalMap φ τ y₁
      let p₂ : H := TauCeti.proximalMap φ τ y₂
      have hp_sub : ∀ y, gradient g y ∈
          TauCeti.subdifferential (innerₗ H) φ (TauCeti.proximalMap φ τ y) := fun y ↦ by
        rw [TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ y]
        exact TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ y
      have hbh_p := hmono p₂ (gradient g y₂) p₁ (gradient g y₁)
        (hp_sub y₂) (hp_sub y₁) (hv_ball y₂ hy₂) (hv_ball y₁ hy₁)
      have hy_decomp : y₂ - y₁ = (p₂ - p₁) + t • (gradient g y₂ - gradient g y₁) := by
        have h1 : y₁ - p₁ = t • gradient g y₁ := by
          rw [TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ y₁, hτ_eq, smul_inv_smul₀ ht_pos.ne']
        have h2 : y₂ - p₂ = t • gradient g y₂ := by
          rw [TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ y₂, hτ_eq, smul_inv_smul₀ ht_pos.ne']
        rw [smul_sub, ← h1, ← h2]; abel
      have hsq := sq_completion_ineq hκ ht_pos (y₂ - y₁) (gradient g y₂ - gradient g y₁)
      rw [← show p₂ - p₁ = (y₂ - y₁) - t • (gradient g y₂ - gradient g y₁) by
        rw [hy_decomp]; abel] at hsq
      have hinner : ⟪gradient g y₂ - gradient g y₁, y₂ - y₁⟫_ℝ =
          ⟪gradient g y₂ - gradient g y₁, p₂ - p₁⟫_ℝ + t * ‖gradient g y₂ - gradient g y₁‖ ^ 2 := by
        rw [hy_decomp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
    have hld_g := isLowerDefinite_innerSecondOrderSubdiff_of_strongConvexOn
      (Metric.ball_mem_nhds y₀ hε_τ) ((contDiff_moreauEnvelope hφ hconv hlsc hτ).contDiffAt) hsc
    have hz_g := (mem_innerSecondOrderSubdiff_moreauEnvelope_iff hφ hconv hlsc hτ x v w z).1 hz
    have hz_g' : z ∈ innerSecondOrderSubdiff (fun u ↦ (g u : EReal)) y₀ (gradient g y₀)
        (w + t • z) := by
      rwa [hgrad_y₀]
    have hineq := hld_g.apply hz_g'
    have hden : 0 < 1 + t * κ := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hineq
    linarith
  have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hLHS : Tendsto (fun n : ℕ ↦ κ * ‖w + ((1 : ℝ) / ((n : ℝ) + 1)) • z‖ ^ 2) atTop
      (𝓝 (κ * ‖w‖ ^ 2)) := by
    simpa only [zero_smul, add_zero] using
      ((tendsto_const_nhds.add (ht0.smul_const z)).norm.pow 2).const_mul κ
  have hRHS : Tendsto
      (fun n : ℕ ↦ (1 + (1 : ℝ) / ((n : ℝ) + 1) * κ) *
        (⟪z, w⟫_ℝ + (1 : ℝ) / ((n : ℝ) + 1) * ‖z‖ ^ 2)) atTop (𝓝 ⟪z, w⟫_ℝ) := by
    simpa only [zero_mul, add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (ht0.mul_const κ)).mul
        ((tendsto_const_nhds (x := ⟪z, w⟫_ℝ)).add (ht0.mul_const (‖z‖ ^ 2)))
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hstep)

/-- **Pointwise sufficiency for tilt stability** in finite dimensions: if `φ : H → EReal` is
proper, lower semicontinuous, and epigraph-convex with `0 ∈ ∂φ(xBar)` and `∂²φ(xBar, 0)` is
`κ`-lower-definite for some `κ > 0`, then `xBar` is a tilt-stable local minimizer of `φ`. -/
theorem isTiltStableMin_of_lowerDefinite_innerSecondOrderSubdiff_at {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} {xBar : H} {κ : ℝ}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (h0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xBar)
    (hκ : 0 < κ) (hld : IsLowerDefinite (innerSecondOrderSubdiff φ xBar 0) κ) :
    IsTiltStableMin φ xBar := by
  let g : H → ℝ := TauCeti.moreauEnvelope φ 1
  have hgrad0 : gradient g xBar = 0 := by
    simpa only [NNReal.coe_one, smul_zero, add_zero] using
      gradient_moreauEnvelope_add_smul hφ hconv hlsc zero_lt_one h0
  have hc1 : ContDiffAt ℝ 1 g xBar := (contDiff_moreauEnvelope hφ hconv hlsc zero_lt_one).contDiffAt
  have hLip_g : LocallyLipschitzAt (gradient g) xBar :=
    (TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc zero_lt_one).locallyLipschitzAt
      xBar
  have hld_g : IsLowerDefinite
      (innerSecondOrderSubdiff (fun u ↦ (g u : EReal)) xBar (gradient g xBar)) (κ / (1 + κ)) := by
    intro d z hz
    rw [hgrad0] at hz
    have hz' : z ∈ innerSecondOrderSubdiff (fun u ↦ (g u : EReal))
        (xBar + ((1 : ℝ≥0) : ℝ) • (0 : H)) 0 ((d - z) + ((1 : ℝ≥0) : ℝ) • z) := by
      simpa only [NNReal.coe_one, smul_zero, add_zero, one_smul, sub_add_cancel] using hz
    have hdz := hld.apply
      ((mem_innerSecondOrderSubdiff_moreauEnvelope_iff hφ hconv hlsc zero_lt_one xBar 0 (d - z)
        z).2 hz')
    have hsq := sq_completion_ineq hκ zero_lt_one d z
    rw [one_mul, one_smul, one_mul] at hsq
    have hinner : ⟪z, d⟫_ℝ = ⟪z, d - z⟫_ℝ + ‖z‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    linarith
  have hsmr := isStronglyMetricallyRegularAround_gradient_of_isLowerDefinite hc1 hLip_g hld_g
    (div_pos hκ (by positivity))
  rw [hgrad0] at hsmr
  rcases hsmr with ⟨_, r, hr, r', hr', h, L, hLip_h, hh0, hright, huniq⟩
  let m : H → H := fun v ↦ h v - v
  let γ : ℝ := r / 2
  let δ : ℝ := min r' (min (r / 4) (r / (4 * ((L : ℝ) + 1))))
  have hγ : 0 < γ := half_pos hr
  have hδ : 0 < δ := lt_min hr' (lt_min (by positivity) (by positivity))
  have hδ_r' : δ ≤ r' := min_le_left _ _
  have hLip_m : LipschitzOnWith (L + 1) m (Metric.ball 0 δ) := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
    have hdh := hLip_h.dist_le_mul v₁ (Metric.ball_subset_ball hδ_r' hv₁) v₂
      (Metric.ball_subset_ball hδ_r' hv₂)
    rw [dist_eq_norm, dist_eq_norm] at hdh ⊢
    rw [show m v₁ - m v₂ = (h v₁ - h v₂) - (v₁ - v₂) by dsimp [m]; abel,
      NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hdh le_rfl)
  refine ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) h0,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h0, γ, hγ, δ, hδ, m, L + 1, hLip_m,
    by simp [m, hh0], fun v hv ↦ ?_⟩
  have hv_r' : v ∈ Metric.ball 0 r' := Metric.ball_subset_ball hδ_r' hv
  have hv_grad : gradient g (h v) = v := (Set.mem_singleton_iff.1 (hright v hv_r').2).symm
  have hprox_hv : TauCeti.proximalMap φ 1 (h v) = m v := by
    have h1 := TauCeti.gradient_moreauEnvelope hφ hconv hlsc zero_lt_one (h v)
    rw [hv_grad, NNReal.coe_one, inv_one, one_smul] at h1
    dsimp [m]
    calc TauCeti.proximalMap φ 1 (h v) = h v - (h v - TauCeti.proximalMap φ 1 (h v)) := by abel
      _ = h v - v := by rw [← h1]
  have hmv_sub : v ∈ TauCeti.subdifferential (innerₗ H) φ (m v) := by
    have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc zero_lt_one (h v)
    rw [hprox_hv, NNReal.coe_one, inv_one, one_smul] at hsub
    simpa [m] using hsub
  have hmv_glob : ∀ z : H, φ (m v) - (⟪v, m v⟫_ℝ : EReal) ≤ φ z - (⟪v, z⟫_ℝ : EReal) := fun z ↦ by
    rw [ereal_sub_coe_le_sub_coe_iff]
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hmv_sub z
    rwa [innerₗ_apply_apply, real_inner_comm, inner_sub_right] at hsub
  have hmv_cb : m v ∈ Metric.closedBall xBar γ := by
    rw [Metric.mem_closedBall, show xBar = m 0 by simp [m, hh0]]
    have hd := hLip_m.dist_le_mul v hv 0 (Metric.mem_ball_self hδ)
    rw [NNReal.coe_add, NNReal.coe_one, dist_zero_right] at hd
    have hv_lt : ‖v‖ < r / (4 * ((L : ℝ) + 1)) := by
      have h1 : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
      exact h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc dist (m v) (m 0) ≤ ((L : ℝ) + 1) * ‖v‖ := hd
      _ ≤ ((L : ℝ) + 1) * (r / (4 * ((L : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hv_lt.le (by positivity)
      _ = r / 4 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ γ := by dsimp [γ]; linarith
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_cb, hx_min⟩
    have hx_le := isMinOn_iff.1 hx_min (m v) hmv_cb
    have hx_glob : ∀ z : H, φ x - (⟪v, x⟫_ℝ : EReal) ≤ φ z - (⟪v, z⟫_ℝ : EReal) :=
      fun z ↦ hx_le.trans (hmv_glob z)
    have hx_top : φ x ≠ ⊤ := by
      intro htop
      rw [htop, ereal_sub_coe_eq_add_neg, EReal.top_add_coe] at hx_le
      have hne : φ (m v) - (⟪v, m v⟫_ℝ : EReal) ≠ ⊤ := by
        rw [ereal_sub_coe_eq_add_neg]
        exact EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hmv_sub)
          (EReal.coe_ne_top _)
      exact hne (top_le_iff.1 hx_le)
    have hx_sub : v ∈ TauCeti.subdifferential (innerₗ H) φ x := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hφ.ne_bot x, hx_top, fun z ↦ ?_⟩
      have h1 := (ereal_sub_coe_le_sub_coe_iff (φ x) (φ z) ⟪v, x⟫_ℝ ⟪v, z⟫_ℝ).1 (hx_glob z)
      rwa [innerₗ_apply_apply, real_inner_comm, inner_sub_right]
    have hgrad_xv : gradient g (x + v) = v := by
      simpa only [NNReal.coe_one, one_smul] using
        gradient_moreauEnvelope_add_smul hφ hconv hlsc zero_lt_one hx_sub
    have hxv_ball : x + v ∈ Metric.ball xBar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hx_norm : ‖x - xBar‖ ≤ r / 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx_cb
      have hv_norm : ‖v‖ < r / 4 := by
        have h1 : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
        exact h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      calc ‖x + v - xBar‖ = ‖(x - xBar) + v‖ := by congr 1; abel
        _ ≤ ‖x - xBar‖ + ‖v‖ := norm_add_le _ _
        _ < r := by linarith
    have hxv_eq := huniq (x + v) hxv_ball v hv_r' (Set.mem_singleton_iff.2 hgrad_xv.symm)
    dsimp [m]; rw [← hxv_eq, add_sub_cancel_right]
  · rintro rfl
    exact ⟨hmv_cb, isMinOn_iff.2 fun z _ ↦ hmv_glob z⟩

/-- **Poliquin–Rockafellar / Mordukhovich–Nghia local characterization of tilt stability**:
for a proper, lower semicontinuous, epigraph-convex functional `φ : H → EReal` on a
finite-dimensional real inner product space `H` with `0 ∈ ∂φ(xBar)`, `xBar` is a tilt-stable local
minimizer iff `innerSecondOrderSubdiff φ x v` is uniformly `κ`-lower-definite (`κ > 0`) for all
`(x, v)` in the subdifferential graph near `(xBar, 0)`. -/
theorem isTiltStableMin_iff_locally_lowerDefinite_innerSecondOrderSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} {xBar : H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (h0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xBar) :
    IsTiltStableMin φ xBar ↔
      ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ),
        ∀ x v : H, v ∈ TauCeti.subdifferential (innerₗ H) φ x →
          ‖x - xBar‖ ≤ r → ‖v‖ ≤ r →
          IsLowerDefinite (innerSecondOrderSubdiff φ x v) κ := by
  refine ⟨exists_locally_lowerDefinite_of_isTiltStableMin hφ hconv hlsc, ?_⟩
  rintro ⟨κ, hκ, r, hr, hloc⟩
  exact isTiltStableMin_of_lowerDefinite_innerSecondOrderSubdiff_at hφ hconv hlsc h0 hκ
    (hloc xBar 0 h0 (by simpa using hr.le) (by simpa using hr.le))

/-- **Pointwise generalized-Hessian characterization of tilt stability** in finite dimensions:
under the standing convex hypotheses with `0 ∈ ∂φ(xBar)`, `IsTiltStableMin φ xBar` holds iff
`innerSecondOrderSubdiff φ xBar 0` is `κ`-lower-definite for some `κ > 0`. -/
theorem isTiltStableMin_iff_exists_lowerDefinite_innerSecondOrderSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} {xBar : H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (h0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xBar) :
    IsTiltStableMin φ xBar ↔
      ∃ κ > (0 : ℝ), IsLowerDefinite (innerSecondOrderSubdiff φ xBar 0) κ := by
  rw [isTiltStableMin_iff_locally_lowerDefinite_innerSecondOrderSubdiff hφ hconv hlsc h0]
  refine ⟨fun ⟨κ, hκ, r, hr, hloc⟩ ↦
      ⟨κ, hκ, hloc xBar 0 h0 (by simpa using hr.le) (by simpa using hr.le)⟩,
    fun ⟨κ, hκ, hld⟩ ↦
      exists_locally_lowerDefinite_of_isTiltStableMin hφ hconv hlsc
        (isTiltStableMin_of_lowerDefinite_innerSecondOrderSubdiff_at hφ hconv hlsc h0 hκ hld)⟩

end TiltCharacterization

/-! ### Part 6: Non-Degenerate and Sharpness Witnesses -/

section Witnesses

/-- Smooth quadratic positive witness: `0` is a tilt-stable local minimizer of
`x ↦ (1 / 2) * ‖x‖ ^ 2` on any real inner product space `H`. -/
theorem isTiltStableMin_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsTiltStableMin (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) 0 := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, zero_lt_one, 1, zero_lt_one, id, 1,
    LipschitzWith.id.lipschitzOnWith, rfl, fun v hv ↦ ?_⟩
  have hv_cb : v ∈ Metric.closedBall (0 : H) 1 := Metric.ball_subset_closedBall hv
  have hquad : ∀ z : H, (1 / 2 : ℝ) * ‖z‖ ^ 2 - ⟪v, z⟫_ℝ =
      (1 / 2 : ℝ) * ‖z - v‖ ^ 2 + ((1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪v, v⟫_ℝ) := fun z ↦ by
    rw [norm_sub_sq_real z v, real_inner_comm z v, real_inner_self_eq_norm_sq]; ring
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, id_eq]
  constructor
  · rintro ⟨_, hmin⟩
    have hle := isMinOn_iff.1 hmin v hv_cb
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, hquad x] at hle
    have hsq : ‖x - v‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (x - v)])
      (norm_nonneg _)))
  · intro hx
    rw [hx]
    refine ⟨hv_cb, isMinOn_iff.2 fun z _ ↦ ?_⟩
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, hquad z]
    linarith [sq_nonneg ‖z - v‖]

/-- Nonsmooth convex positive witness: `0` is a tilt-stable local minimizer of
`t ↦ (1 / 2) * t ^ 2 + |t|` on `ℝ` (with constant solution mapping `m v = 0` on `(-1, 1)`). -/
theorem isTiltStableMin_half_norm_sq_add_abs_zero :
    IsTiltStableMin (fun t : ℝ ↦ (((1 / 2 : ℝ) * t ^ 2 + |t| : ℝ) : EReal)) 0 := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, zero_lt_one, 1, zero_lt_one, fun _ ↦ 0, 0,
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith, rfl, fun v hv ↦ ?_⟩
  have hv_lt : |v| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle := isMinOn_iff.1 hmin 0 (Metric.mem_closedBall_self zero_le_one)
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_zero_right] at hle
    simp only [zero_pow two_ne_zero, mul_zero, abs_zero, add_zero, sub_zero] at hle
    have hcs : ⟪v, x⟫_ℝ ≤ |v| * |x| := by
      simpa only [Real.norm_eq_abs] using real_inner_le_norm v x
    have hsq : (1 / 2 : ℝ) * x ^ 2 ≤ 0 := by nlinarith [abs_nonneg x]
    nlinarith [sq_nonneg x]
  · rintro rfl
    refine ⟨Metric.mem_closedBall_self zero_le_one, isMinOn_iff.2 fun z _ ↦ ?_⟩
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_zero_right]
    simp only [zero_pow two_ne_zero, mul_zero, abs_zero, add_zero, sub_zero]
    have hcs : ⟪v, z⟫_ℝ ≤ |v| * |z| := by
      simpa only [Real.norm_eq_abs] using real_inner_le_norm v z
    nlinarith [sq_nonneg z, abs_nonneg z]

/-- Sharpness witness on any nontrivial real inner product space: `0` is NOT a tilt-stable local
minimizer of the constant zero functional `fun _ ↦ 0`. -/
theorem not_isTiltStableMin_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] : ¬ IsTiltStableMin (fun _ : H ↦ (0 : EReal)) 0 := by
  rintro ⟨_, _, γ, hγ, δ, hδ, m, _, _, hm0, hmin⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  let x : H := (γ / (2 * ‖w‖)) • w
  have hx_ne : x ≠ 0 := smul_ne_zero (by positivity) hw
  have hx_cb : x ∈ Metric.closedBall (0 : H) γ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h : γ / (2 * ‖w‖) * ‖w‖ = γ / 2 := by field_simp [hw_pos.ne']
    linarith
  have hx_mem : x ∈ {y ∈ Metric.closedBall (0 : H) γ |
      IsMinOn (fun z ↦ (0 : EReal) - (⟪(0 : H), z⟫_ℝ : EReal)) (Metric.closedBall 0 γ) y} :=
    ⟨hx_cb, isMinOn_iff.2 fun _ _ ↦ by simp⟩
  rw [hmin 0 (Metric.mem_ball_self hδ), hm0, Set.mem_singleton_iff] at hx_mem
  exact hx_ne hx_mem

end Witnesses

end VariationalAnalysis
