/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.FirstOrder.BregmanMirror.RelativeSmooth
public import PaperLib.Optimization.FirstOrder.RelativeStrongConvexity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability

/-!
# Bregman Symmetry Coefficients, Dual Smoothness, Variance Decomposition, and Gain Bounds

This module develops quantitative asymmetry, dual smoothness, variance-bias decomposition, and
third-order conjugate gain estimates for Bregman divergences and Legendre mirror maps:

1. **Bregman symmetry coefficient** (`bregmanSymmetryCoeff`): nonnegativity, upper bound `≤ 1`,
   asymmetric Bregman ratio bounds, invariance under Legendre–Fenchel conjugation, and the exact
   value `1` for the Euclidean half-squared-norm potential.
2. **Relative strong convexity and radial boundary extensions** (`IsRelStronglyConvexOn`):
   factored onto `Optimization.IsRelativelyWeaklyConvexOn` with equivalence to convexity of
   `f - μ * ω` and canonical `Optimization.IsRelativelyStronglyConvexOn`, nonnegativity of
   `erealBregmanDiv` on `Γ₀(E)`, and radial extension of relative smoothness and relative strong
   convexity from `interior {z | ω z ≠ ⊤}` to the full effective domain `{z | ω z ≠ ⊤}`.
3. **Dragomir dual Bregman smoothness and dual midpoint convexity**: dual mirror-step divergence
   control under relative `L`-smoothness for `η * L ≤ 1`, left convexity of `D_{ω⋆}(·, v)`, and
   primal-right midpoint convexity along averaged dual steps.
4. **Pfau Bregman variance decomposition**: exact bias-variance splitting of Bregman divergences
   around finite uniform empirical means and Bochner probability expectations.
5. **Hessian-Lipschitz conjugate Bregman gain bound and sharpness**: global step-gain bound
   `D_H(q + t • v, q) ≤ t ^ 2 * (1 + M * L * (‖q - p‖ + |t - 1| * ‖v‖)) * D_H(p + v, p)`,
   bounded-step specialization for `|t| ≤ 1`, conjugate Hessian strong positivity from primal
   `L`-gradient Lipschitzness, and an explicit sharpness witness on `ℝ` showing failure of the
   bounded-step formula for large `t` when `|t - 1|` is omitted.

## Main declarations

- Symmetry coefficient: `PaperLib.Optimization.bregmanSymmetryCoeff`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_def`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_iff_eq_sInf`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_of_subsingleton`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_nonneg`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_le_one`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_mul_le`,
  `PaperLib.Optimization.le_inv_bregmanSymmetryCoeff_mul`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_coe_legendreConj`,
  `PaperLib.Optimization.bregmanSymmetryCoeff_halfNormSq`.
- Relative strong convexity & radial extensions: `PaperLib.Optimization.IsRelStronglyConvexOn`,
  `PaperLib.Optimization.isRelStronglyConvexOn_def`,
  `PaperLib.Optimization.isRelStronglyConvexOn_iff`,
  `PaperLib.Optimization.IsRelStronglyConvexOn.le_bregmanDivergence`,
  `PaperLib.Optimization.IsRelStronglyConvexOn.add_inner_add_le`,
  `PaperLib.Optimization.IsRelStronglyConvexOn.mono`,
  `PaperLib.Optimization.isRelStronglyConvexOn_self_one`,
  `PaperLib.Optimization.isRelStronglyConvexOn_zero_right`,
  `PaperLib.Optimization.isRelStronglyConvexOn_empty`,
  `PaperLib.Optimization.isRelSmoothOn_self_one`,
  `PaperLib.Optimization.isRelStronglyConvexOn_iff_convexOn_sub`,
  `PaperLib.Optimization.isRelStronglyConvexOn_iff_isRelativelyStronglyConvexOn`,
  `PaperLib.Optimization.erealBregmanDiv_nonneg_of_inGamma0`,
  `PaperLib.Optimization.erealBregmanDiv_le_mul_of_isRelSmoothOn`,
  `PaperLib.Optimization.mul_erealBregmanDiv_le_of_isRelStronglyConvexOn`.
- Dual Bregman smoothness & dual convexity:
  `PaperLib.Optimization.bregmanDivergence_legendreConj_sub_smul_le`,
  `PaperLib.Optimization.one_div_mul_bregmanDivergence_legendreConj_le`,
  `PaperLib.Optimization.convexOn_bregmanDivergence_legendreConj_left`,
  `PaperLib.Optimization.erealBregmanDiv_gradient_legendreConj_right`,
  `PaperLib.Optimization.erealBregmanDiv_gradient_legendreConj_sub`,
  `PaperLib.Optimization.erealBregmanDiv_dual_midpoint_le`.
- Pfau Bregman variance decomposition:
  `PaperLib.Optimization.fin_avg_bregmanDivergence_eq_add`,
  `PaperLib.Optimization.fin_avg_bregmanDivergence_mean_le_of_nonneg`,
  `PaperLib.Optimization.fin_avg_bregmanDivergence_mean_le`,
  `PaperLib.Optimization.integrable_bregmanDivergence_of_integrable`,
  `PaperLib.Optimization.integral_bregmanDivergence_eq_add`,
  `PaperLib.Optimization.integral_bregmanDivergence_mean_le_of_nonneg`,
  `PaperLib.Optimization.integral_bregmanDivergence_mean_le`.
- Hessian-Lipschitz gain bound & sharpness:
  `PaperLib.Optimization.bregmanDivergence_add_smul_le_of_hessian_lipschitz`,
  `PaperLib.Optimization.bregmanDivergence_add_smul_le_of_abs_le_one`,
  `PaperLib.Optimization.hessian_legendreConj_lower_bound_of_gradient_lipschitz`,
  `PaperLib.Optimization.exists_hessian_lipschitz_not_bounded_step_gain`.

## References

* Cheik Traoré, Peter Ochs, *Bregman Stochastic Proximal Point Algorithm with Variance
  Reduction*, arXiv:2510.16655 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open VariationalAnalysis (InGamma0 IsLegendre IsSupercoercive)
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Private Helpers -/

section PrivateHelpers

private lemma hasDerivAt_line_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u d : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ u + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add u

private lemma bregmanDivergence_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {H : E → ℝ} (hconv : ConvexOn ℝ s H)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hdiff : DifferentiableAt ℝ H y) :
    0 ≤ bregmanDivergence H x y := by
  have hslope_le : ∀ t ∈ Ioo (0 : ℝ) 1, t⁻¹ * (H (y + t • (x - y)) - H y) ≤ H x - H y := by
    intro t ht
    have hcomb : (1 - t) • y + t • x = y + t • (x - y) := by module
    have hle := hconv.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [hcomb, smul_eq_mul] at hle
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have hd : HasDerivAt (fun t : ℝ ↦ H (y + t • (x - y))) ((fderiv ℝ H y) (x - y)) 0 := by
    have hf0 : HasFDerivAt H (fderiv ℝ H y) (y + (0 : ℝ) • (x - y)) := by
      simpa using hdiff.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 (hasDerivAt_line_add_smul y (x - y) 0)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (H (y + t • (x - y)) - H y))
      (𝓝[>] 0) (𝓝 ((fderiv ℝ H y) (x - y))) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have htan : (fderiv ℝ H y) (x - y) ≤ H x - H y :=
    le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hslope_le)
  rw [bregmanDivergence_def]
  linarith

private lemma lineMap_mem_interior_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hD : Convex ℝ D) {x y : E} (hx : x ∈ D)
    (hy : y ∈ interior D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • y + t • x ∈ interior D := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [mem_interior]
  refine ⟨Metric.ball ((1 - t) • y + t • x) ((1 - t) * r), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos h1t hr)⟩
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  set z : E := y + (1 - t)⁻¹ • (w - ((1 - t) • y + t • x))
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - y = (1 - t)⁻¹ • (w - ((1 - t) • y + t • x)) by
      simp [z], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le), inv_mul_lt_iff₀ h1t]
    exact hw
  have hw_eq : (1 - t) • z + t • x = w := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [← hw_eq]
  exact hD (interior_subset (hball hz_ball)) hx h1t.le ht0 (sub_add_cancel 1 t)

private lemma continuousOn_erealBregmanDiv_lineMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → EReal} (hF : InGamma0 F) {x y : E}
    (hx : x ∈ {z : E | F z ≠ ⊤}) (hy : y ∈ {z : E | F z ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun u ↦ (F u).toReal) y) :
    ContinuousOn (fun t : ℝ ↦ erealBregmanDiv F ((1 - t) • y + t • x) y) (Icc 0 1) := by
  have heq : (fun t : ℝ ↦ erealBregmanDiv F ((1 - t) • y + t • x) y) =
      fun t : ℝ ↦ (F ((1 - t) • y + t • x)).toReal - (F y).toReal -
        ⟪gradient (fun u ↦ (F u).toReal) y, ((1 - t) • y + t • x) - y⟫_ℝ := by
    funext t
    exact erealBregmanDiv_eq_inner hdiff ((1 - t) • y + t • x)
  rw [heq]
  have hlin : Continuous (fun t : ℝ ↦
      ⟪gradient (fun u ↦ (F u).toReal) y, ((1 - t) • y + t • x) - y⟫_ℝ) :=
    continuous_const.inner
      ((((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).sub continuous_const)
  exact ((continuousOn_toReal_lineMap_of_inGamma0 hF hy hx).sub continuousOn_const).sub
    hlin.continuousOn

private lemma le_at_one_of_Ico {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hψ : ContinuousOn ψ (Icc 0 1)) (hle : ∀ t ∈ Ico (0 : ℝ) 1, φ t ≤ ψ t) :
    φ 1 ≤ ψ 1 := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact h1_mem
  have hφ_lim : Tendsto φ (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (φ 1)) :=
    (hφ 1 h1_mem).mono Ioo_subset_Icc_self
  have hψ_lim : Tendsto ψ (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (ψ 1)) :=
    (hψ 1 h1_mem).mono Ioo_subset_Icc_self
  exact le_of_tendsto_of_tendsto hφ_lim hψ_lim
    (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hle t (Ioo_subset_Ico_self ht))

private lemma continuous_hessian_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → ℝ} (hH : ContDiff ℝ 2 H) (d : E) :
    Continuous (fun z : E ↦ ⟪d, fderiv ℝ (gradient H) z d⟫_ℝ) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (innerSL ℝ d).continuous.continuousAt.comp <|
    (ContinuousLinearMap.apply ℝ E d).continuous.continuousAt.comp <|
      (hH.contDiffAt (x := z)).continuousAt_fderiv_gradient le_rfl

end PrivateHelpers

/-! ### Bregman Symmetry Coefficient -/

section BregmanSymmetryCoeff

section NormedDefs
variable {E : Type*} [NormedAddCommGroup E]

/-- The **Bregman symmetry coefficient** of `ω : E → EReal`, defined as the infimum of
`D_ω(x, y) / D_ω(y, x)` over all distinct pairs `x, y ∈ interior {z | ω z ≠ ⊤}` (defaulting to
`sInf ∅ = 0` when the interior contains fewer than two points). -/
@[expose]
noncomputable def bregmanSymmetryCoeff [NormedSpace ℝ E] (ω : E → EReal) : ℝ :=
  sInf {erealBregmanDiv ω x y / erealBregmanDiv ω y x |
    (x ∈ interior {z | ω z ≠ ⊤}) (y ∈ interior {z | ω z ≠ ⊤}) (_ : x ≠ y)}

/-- Definitional unfolding of `bregmanSymmetryCoeff`. -/
theorem bregmanSymmetryCoeff_def [NormedSpace ℝ E] (ω : E → EReal) :
    bregmanSymmetryCoeff ω =
      sInf {erealBregmanDiv ω x y / erealBregmanDiv ω y x |
        (x ∈ interior {z | ω z ≠ ⊤}) (y ∈ interior {z | ω z ≠ ⊤}) (_ : x ≠ y)} :=
  rfl

/-- Characterization of `bregmanSymmetryCoeff ω = c` via the `sInf` ratio set. -/
theorem bregmanSymmetryCoeff_iff_eq_sInf [NormedSpace ℝ E] {ω : E → EReal} {c : ℝ} :
    bregmanSymmetryCoeff ω = c ↔
      sInf {erealBregmanDiv ω x y / erealBregmanDiv ω y x |
        (x ∈ interior {z | ω z ≠ ⊤}) (y ∈ interior {z | ω z ≠ ⊤}) (_ : x ≠ y)} = c :=
  Iff.rfl

/-- On a subsingleton space, the off-diagonal ratio set is empty and `bregmanSymmetryCoeff`
evaluates to `0`. -/
@[simp]
theorem bregmanSymmetryCoeff_of_subsingleton [NormedSpace ℝ E] [Subsingleton E] (ω : E → EReal) :
    bregmanSymmetryCoeff ω = 0 := by
  rw [bregmanSymmetryCoeff_def]
  have hempty : {erealBregmanDiv ω x y / erealBregmanDiv ω y x |
      (x ∈ interior {z | ω z ≠ ⊤}) (y ∈ interior {z | ω z ≠ ⊤}) (_ : x ≠ y)} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨x, -, y, -, hxy, -⟩
    exact hxy (Subsingleton.elim x y)
  rw [hempty, Real.sInf_empty]

end NormedDefs

section FiniteDimSymmetry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ω : E → EReal}

private lemma erealBregmanDiv_pos_of_isLegendre (hω : InGamma0 ω) (hωL : IsLegendre ω)
    {x y : E} (hx : x ∈ {z : E | ω z ≠ ⊤}) (hy : y ∈ interior {z | ω z ≠ ⊤}) (hxy : x ≠ y) :
    0 < erealBregmanDiv ω x y :=
  lt_of_le_of_ne (erealBregmanDiv_nonneg_of_isLegendre hω hωL hx hy)
    (Ne.symm fun h0 ↦ hxy ((erealBregmanDiv_eq_zero_iff_of_isLegendre hω hωL hx hy).mp h0))

private lemma bddBelow_bregmanRatioSet (hω : InGamma0 ω) (hωL : IsLegendre ω) :
    BddBelow {erealBregmanDiv ω x y / erealBregmanDiv ω y x |
      (x ∈ interior {z | ω z ≠ ⊤}) (y ∈ interior {z | ω z ≠ ⊤}) (_ : x ≠ y)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, hx, y, hy, -, rfl⟩
  exact div_nonneg (erealBregmanDiv_nonneg_of_isLegendre hω hωL (interior_subset hx) hy)
    (erealBregmanDiv_nonneg_of_isLegendre hω hωL (interior_subset hy) hx)

/-- For any Legendre `ω ∈ Γ₀(E)`, `0 ≤ bregmanSymmetryCoeff ω`. -/
theorem bregmanSymmetryCoeff_nonneg (hω : InGamma0 ω) (hωL : IsLegendre ω) :
    0 ≤ bregmanSymmetryCoeff ω := by
  rw [bregmanSymmetryCoeff_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨x, hx, y, hy, -, rfl⟩
  exact div_nonneg (erealBregmanDiv_nonneg_of_isLegendre hω hωL (interior_subset hx) hy)
    (erealBregmanDiv_nonneg_of_isLegendre hω hωL (interior_subset hy) hx)

/-- For any Legendre `ω ∈ Γ₀(E)`, `bregmanSymmetryCoeff ω ≤ 1`. -/
theorem bregmanSymmetryCoeff_le_one (hω : InGamma0 ω) (hωL : IsLegendre ω) :
    bregmanSymmetryCoeff ω ≤ 1 := by
  rw [bregmanSymmetryCoeff_def]
  set S := {erealBregmanDiv ω x y / erealBregmanDiv ω y x |
    (x ∈ interior {z | ω z ≠ ⊤}) (y ∈ interior {z | ω z ≠ ⊤}) (_ : x ≠ y)}
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨_, x, hx, y, hy, hxy, rfl⟩
  · rw [hEmpty, Real.sInf_empty]
    exact zero_le_one
  · have hxy_pos := erealBregmanDiv_pos_of_isLegendre hω hωL (interior_subset hx) hy hxy
    have hyx_pos := erealBregmanDiv_pos_of_isLegendre hω hωL (interior_subset hy) hx hxy.symm
    have hbdd := bddBelow_bregmanRatioSet hω hωL
    rcases le_total (erealBregmanDiv ω x y) (erealBregmanDiv ω y x) with hle | hge
    · exact (csInf_le hbdd ⟨x, hx, y, hy, hxy, rfl⟩).trans ((div_le_one hyx_pos).mpr hle)
    · exact (csInf_le hbdd ⟨y, hy, x, hx, hxy.symm, rfl⟩).trans ((div_le_one hxy_pos).mpr hge)

/-- Asymmetric Bregman lower bound: for `x, y ∈ interior {z | ω z ≠ ⊤}`,
`bregmanSymmetryCoeff ω * D_ω(y, x) ≤ D_ω(x, y)`. -/
theorem bregmanSymmetryCoeff_mul_le (hω : InGamma0 ω) (hωL : IsLegendre ω) {x y : E}
    (hx : x ∈ interior {z | ω z ≠ ⊤}) (hy : y ∈ interior {z | ω z ≠ ⊤}) :
    bregmanSymmetryCoeff ω * erealBregmanDiv ω y x ≤ erealBregmanDiv ω x y := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hyx_pos := erealBregmanDiv_pos_of_isLegendre hω hωL (interior_subset hy) hx (Ne.symm hxy)
    rw [← le_div_iff₀ hyx_pos, bregmanSymmetryCoeff_def]
    exact csInf_le (bddBelow_bregmanRatioSet hω hωL) ⟨x, hx, y, hy, hxy, rfl⟩

/-- Inverse symmetry-coefficient upper bound: when `0 < bregmanSymmetryCoeff ω`,
`D_ω(y, x) ≤ (bregmanSymmetryCoeff ω)⁻¹ * D_ω(x, y)` on `interior {z | ω z ≠ ⊤}`. -/
theorem le_inv_bregmanSymmetryCoeff_mul (hω : InGamma0 ω) (hωL : IsLegendre ω)
    (hpos : 0 < bregmanSymmetryCoeff ω) {x y : E}
    (hx : x ∈ interior {z | ω z ≠ ⊤}) (hy : y ∈ interior {z | ω z ≠ ⊤}) :
    erealBregmanDiv ω y x ≤ (bregmanSymmetryCoeff ω)⁻¹ * erealBregmanDiv ω x y := by
  rw [le_inv_mul_iff₀ hpos]
  exact bregmanSymmetryCoeff_mul_le hω hωL hx hy

/-- **Conjugation invariance of the Bregman symmetry coefficient**: for a supercoercive Legendre
kernel `ω ∈ Γ₀(E)`, `bregmanSymmetryCoeff` of the extended-real lift of `legendreConj ω` equals
`bregmanSymmetryCoeff ω`. -/
theorem bregmanSymmetryCoeff_coe_legendreConj (hω : InGamma0 ω) (hωL : IsLegendre ω)
    (hωS : IsSupercoercive ω) :
    bregmanSymmetryCoeff (fun u ↦ (legendreConj ω u : EReal)) = bregmanSymmetryCoeff ω := by
  rw [bregmanSymmetryCoeff_def, bregmanSymmetryCoeff_def]
  congr 1
  have hint_conj : interior {z : E | (legendreConj ω z : EReal) ≠ ⊤} = univ := by
    rw [eq_univ_of_forall (s := {z : E | (legendreConj ω z : EReal) ≠ ⊤})
      (fun _ ↦ EReal.coe_ne_top _), interior_univ]
  have hdiv_conj : ∀ u v : E,
      erealBregmanDiv (fun z ↦ (legendreConj ω z : EReal)) u v =
        bregmanDivergence (legendreConj ω) u v := fun u v ↦ by
    rw [erealBregmanDiv_def]
    have hfun : (fun z : E ↦ ((legendreConj ω z : EReal)).toReal) = legendreConj ω :=
      funext fun z ↦ EReal.toReal_coe _
    rw [hfun]
  ext r
  simp only [hint_conj, mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    set x := gradient (legendreConj ω) v
    set y := gradient (legendreConj ω) u
    have hx : x ∈ interior {z | ω z ≠ ⊤} := gradient_legendreConj_mem_interior hω hωL hωS v
    have hy : y ∈ interior {z | ω z ≠ ⊤} := gradient_legendreConj_mem_interior hω hωL hωS u
    have hxy : x ≠ y := fun heq ↦ huv <| by
      have h1 := congrArg (gradient (fun z ↦ (ω z).toReal)) heq
      rwa [gradient_comp_gradient_legendreConj hω hωL hωS v,
        gradient_comp_gradient_legendreConj hω hωL hωS u, eq_comm] at h1
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    rw [hdiv_conj, hdiv_conj,
      erealBregmanDiv_eq_bregmanDivergence_legendreConj hω hωL hωS hx hy,
      erealBregmanDiv_eq_bregmanDivergence_legendreConj hω hωL hωS hy hx,
      gradient_comp_gradient_legendreConj hω hωL hωS u,
      gradient_comp_gradient_legendreConj hω hωL hωS v]
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    set u := gradient (fun z ↦ (ω z).toReal) y
    set v := gradient (fun z ↦ (ω z).toReal) x
    have huv : u ≠ v := fun heq ↦ hxy <| by
      have h1 := congrArg (gradient (legendreConj ω)) heq
      rwa [gradient_legendreConj_comp_gradient hω hωL hωS hy,
        gradient_legendreConj_comp_gradient hω hωL hωS hx, eq_comm] at h1
    refine ⟨u, v, huv, ?_⟩
    rw [hdiv_conj, hdiv_conj,
      erealBregmanDiv_eq_bregmanDivergence_legendreConj hω hωL hωS hx hy,
      erealBregmanDiv_eq_bregmanDivergence_legendreConj hω hωL hωS hy hx]

end FiniteDimSymmetry

/-- On any nontrivial real inner product space, the Euclidean quadratic kernel
`x ↦ ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)` has Bregman symmetry coefficient equal to `1`. -/
theorem bregmanSymmetryCoeff_halfNormSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    bregmanSymmetryCoeff (fun x : E ↦ ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) = 1 := by
  rw [bregmanSymmetryCoeff_def]
  have hint : interior {z : E | ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊤} = univ := by
    rw [eq_univ_of_forall (s := {z : E | ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊤})
      (fun _ ↦ EReal.coe_ne_top _), interior_univ]
  have hdiv : ∀ x y : E,
      erealBregmanDiv (fun z : E ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x y =
        (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [erealBregmanDiv_def]
    have hfun : (fun z : E ↦ (((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)).toReal) =
        fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := funext fun _ ↦ EReal.toReal_coe _
    rw [hfun, bregmanDivergence_half_norm_sq]
  have hset : {erealBregmanDiv (fun z : E ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x y /
      erealBregmanDiv (fun z : E ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) y x |
      (x ∈ interior {z : E | ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊤})
      (y ∈ interior {z : E | ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊤}) (_ : x ≠ y)} = {1} := by
    ext r
    simp only [hint, mem_univ, true_and, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      rw [hdiv, hdiv, norm_sub_rev y x]
      have hpos : 0 < (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
        have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        positivity
      exact div_self hpos.ne'
    · rintro rfl
      obtain ⟨x, y, hxy⟩ := exists_pair_ne E
      refine ⟨x, y, hxy, ?_⟩
      rw [hdiv, hdiv, norm_sub_rev y x]
      have hpos : 0 < (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
        have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        positivity
      exact div_self hpos.ne'
  rw [hset, csInf_singleton]

end BregmanSymmetryCoeff

/-! ### Relative Strong Convexity and Radial Boundary Extensions -/

section RelativeStrongConvexity

section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A potential `f : E → ℝ` is `μ`-relatively strongly convex with respect to a reference potential
`ω : E → ℝ` on `C : Set E` if `μ * D_ω(x, y) ≤ D_f(x, y)` for all `x, y ∈ C` (factored onto
`Optimization.IsRelativelyWeaklyConvexOn C (-μ) ω f`). -/
@[expose]
def IsRelStronglyConvexOn (ω : E → ℝ) (C : Set E) (μ : ℝ) (f : E → ℝ) : Prop :=
  _root_.Optimization.IsRelativelyWeaklyConvexOn C (-μ) ω f

/-- Definitional unfolding of `IsRelStronglyConvexOn`. -/
theorem isRelStronglyConvexOn_def (ω : E → ℝ) (C : Set E) (μ : ℝ) (f : E → ℝ) :
    IsRelStronglyConvexOn ω C μ f ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → μ * bregmanDivergence ω x y ≤ bregmanDivergence f x y := by
  rw [IsRelStronglyConvexOn, _root_.Optimization.isRelativelyWeaklyConvexOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [bregmanDivergence_def f, neg_mul, neg_neg]

/-- Equivalence characterization of `IsRelStronglyConvexOn`. -/
@[grind =]
theorem isRelStronglyConvexOn_iff {ω : E → ℝ} {C : Set E} {μ : ℝ} {f : E → ℝ} :
    IsRelStronglyConvexOn ω C μ f ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → μ * bregmanDivergence ω x y ≤ bregmanDivergence f x y :=
  isRelStronglyConvexOn_def ω C μ f

/-- Applying `IsRelStronglyConvexOn` at points `x, y ∈ C` yields `μ * D_ω(x, y) ≤ D_f(x, y)`. -/
theorem IsRelStronglyConvexOn.le_bregmanDivergence {ω f : E → ℝ} {C : Set E} {μ : ℝ}
    (hf : IsRelStronglyConvexOn ω C μ f) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    μ * bregmanDivergence ω x y ≤ bregmanDivergence f x y :=
  isRelStronglyConvexOn_iff.mp hf hx hy

/-- Decreasing the relative strong convexity modulus preserves `IsRelStronglyConvexOn` when the
reference Bregman divergence is nonnegative on `C`. -/
theorem IsRelStronglyConvexOn.mono {ω f : E → ℝ} {C : Set E} {μ₁ μ₂ : ℝ}
    (hf : IsRelStronglyConvexOn ω C μ₂ f) (hμ : μ₁ ≤ μ₂)
    (hω : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → 0 ≤ bregmanDivergence ω x y) :
    IsRelStronglyConvexOn ω C μ₁ f :=
  _root_.Optimization.IsRelativelyWeaklyConvexOn.mono_of_bregmanDivergence_nonneg hf
    (neg_le_neg hμ) fun _ hx _ hy ↦ hω hx hy

/-- Every potential `ω` is `1`-relatively strongly convex with respect to itself on any set `C`. -/
@[simp]
theorem isRelStronglyConvexOn_self_one (ω : E → ℝ) (C : Set E) :
    IsRelStronglyConvexOn ω C 1 ω :=
  isRelStronglyConvexOn_iff.mpr fun _ _ _ _ ↦ by rw [one_mul]

/-- The zero potential is `0`-relatively strongly convex with respect to any reference `ω`. -/
@[simp]
theorem isRelStronglyConvexOn_zero_right (ω : E → ℝ) (C : Set E) :
    IsRelStronglyConvexOn ω C 0 (0 : E → ℝ) :=
  isRelStronglyConvexOn_iff.mpr fun _ _ _ _ ↦ by rw [zero_mul, bregmanDivergence_def]; simp

/-- Any potential is vacuously `μ`-relatively strongly convex on the empty set. -/
@[simp]
theorem isRelStronglyConvexOn_empty (ω : E → ℝ) (μ : ℝ) (f : E → ℝ) :
    IsRelStronglyConvexOn ω ∅ μ f :=
  isRelStronglyConvexOn_iff.mpr fun _ hx ↦ False.elim hx

/-- On a convex set `C` where `ω` and `f` are Fréchet differentiable, `f` is `μ`-relatively
strongly convex with respect to `ω` if and only if `f - μ * ω` is convex on `C`. -/
theorem isRelStronglyConvexOn_iff_convexOn_sub {ω f : E → ℝ} {C : Set E} {μ : ℝ}
    (hC_conv : Convex ℝ C)
    (hω : ∀ x ∈ C, DifferentiableAt ℝ ω x) (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    IsRelStronglyConvexOn ω C μ f ↔ ConvexOn ℝ C (fun x ↦ f x - μ * ω x) := by
  rw [IsRelStronglyConvexOn,
    _root_.Optimization.isRelativelyWeaklyConvexOn_iff_convexOn_add hC_conv
      (fun x hx ↦ (hω x hx).hasFDerivAt) (fun x hx ↦ (hf x hx).hasFDerivAt)]
  have heq : (fun x ↦ -μ * ω x + f x) = fun x ↦ f x - μ * ω x := by ext x; ring
  rw [heq]

/-- Nonnegativity of `erealBregmanDiv` on `dom f` at any anchor `y ∈ dom f` where `(f ·).toReal`
is Fréchet differentiable. -/
theorem erealBregmanDiv_nonneg_of_inGamma0 {f : E → EReal} (hf : InGamma0 f) {x y : E}
    (hx : f x ≠ ⊤) (hy : f y ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) y) :
    0 ≤ erealBregmanDiv f x y := by
  rw [erealBregmanDiv_def]
  exact bregmanDivergence_nonneg_of_convexOn (TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot)
    hx hy hdiff

end NormedSpace

section HilbertSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every potential `ω` on a real Hilbert space is `1`-relatively smooth with respect to itself on
any set `C`. -/
theorem isRelSmoothOn_self_one (ω : E → ℝ) (C : Set E) :
    IsRelSmoothOn ω C 1 ω :=
  _root_.Optimization.isRelativelySmoothOn_self_one C ω

/-- First-order inner-product lower bound from `IsRelStronglyConvexOn` when `f` is differentiable
at the anchor `y`. -/
theorem IsRelStronglyConvexOn.add_inner_add_le {ω f : E → ℝ} {C : Set E} {μ : ℝ}
    (hf : IsRelStronglyConvexOn ω C μ f) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hdiff : DifferentiableAt ℝ f y) :
    f y + ⟪gradient f y, x - y⟫_ℝ + μ * bregmanDivergence ω x y ≤ f x := by
  have hle := hf.le_bregmanDivergence hx hy
  rw [hdiff.hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply] at hle
  linarith

/-- Bridge between first-order Bregman `IsRelStronglyConvexOn` and canonical subgradient
`Optimization.IsRelativelyStronglyConvexOn` on a real Hilbert space for convex differentiable
`f` and differentiable `ω` on a convex set `C`. -/
theorem isRelStronglyConvexOn_iff_isRelativelyStronglyConvexOn {ω f : E → ℝ} {C : Set E} {μ : ℝ}
    (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ C f)
    (hω : ∀ x ∈ C, DifferentiableAt ℝ ω x) (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    IsRelStronglyConvexOn ω C μ f ↔ _root_.Optimization.IsRelativelyStronglyConvexOn C μ ω f :=
  (_root_.Optimization.isRelativelyStronglyConvexOn_iff_isRelativelyWeaklyConvexOn_neg
    hC_conv hf_conv hω hf).symm

end HilbertSpace

section RadialExtensions
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial boundary extension of relative `L`-smoothness**: if `f, ω ∈ Γ₀(E)`, `ω` is Legendre,
`{z | ω z ≠ ⊤} ⊆ {z | f z ≠ ⊤}`, `f` is differentiable on `interior {z | ω z ≠ ⊤}`, and `f` is
`L`-smooth relative to `ω` on `interior {z | ω z ≠ ⊤}`, then `D_f(x, y) ≤ L * D_ω(x, y)` holds for
ALL `x ∈ {z | ω z ≠ ⊤}` and `y ∈ interior {z | ω z ≠ ⊤}`. -/
theorem erealBregmanDiv_le_mul_of_isRelSmoothOn {f ω : E → EReal} {L : ℝ}
    (hf : InGamma0 f) (hω : InGamma0 ω) (hωL : IsLegendre ω)
    (hdom : {z | ω z ≠ ⊤} ⊆ {z | f z ≠ ⊤})
    (hdiff_f : ∀ z ∈ interior {z | ω z ≠ ⊤}, DifferentiableAt ℝ (fun u ↦ (f u).toReal) z)
    (hsmooth : IsRelSmoothOn (fun u ↦ (ω u).toReal) (interior {z | ω z ≠ ⊤}) L
      (fun u ↦ (f u).toReal))
    {x y : E} (hx : x ∈ {z | ω z ≠ ⊤}) (hy : y ∈ interior {z | ω z ≠ ⊤}) :
    erealBregmanDiv f x y ≤ L * erealBregmanDiv ω x y := by
  have hcont_f := continuousOn_erealBregmanDiv_lineMap hf (hdom hx) (hdom (interior_subset hy))
    (hdiff_f y hy)
  have hcont_ω := continuousOn_erealBregmanDiv_lineMap hω hx (interior_subset hy)
    (differentiableAt_toReal_of_isLegendre hω hωL y hy)
  have hle_seg : ∀ t ∈ Ico (0 : ℝ) 1,
      erealBregmanDiv f ((1 - t) • y + t • x) y ≤
        L * erealBregmanDiv ω ((1 - t) • y + t • x) y := by
    intro t ht
    have hxt : (1 - t) • y + t • x ∈ interior {z | ω z ≠ ⊤} :=
      lineMap_mem_interior_of_convex (TauCeti.convex_setOf_ne_top hω.convex_epigraph) hx hy
        ht.1 ht.2
    rw [erealBregmanDiv_def, erealBregmanDiv_def]
    exact hsmooth.bregmanDivergence_le hxt hy (hdiff_f y hy)
  have h1 := le_at_one_of_Ico hcont_f (continuousOn_const.mul hcont_ω) hle_seg
  simpa using h1

/-- **Radial boundary extension of relative `μ`-strong convexity**: if `f, ω ∈ Γ₀(E)`, `ω` is
Legendre, `{z | ω z ≠ ⊤} ⊆ {z | f z ≠ ⊤}`, `f` is differentiable on `interior {z | ω z ≠ ⊤}`, and
`f` is `μ`-relatively strongly convex with respect to `ω` on `interior {z | ω z ≠ ⊤}`, then
`μ * D_ω(x, y) ≤ D_f(x, y)` holds for ALL `x ∈ {z | ω z ≠ ⊤}` and `y ∈ interior {z | ω z ≠ ⊤}`. -/
theorem mul_erealBregmanDiv_le_of_isRelStronglyConvexOn {f ω : E → EReal} {μ : ℝ}
    (hf : InGamma0 f) (hω : InGamma0 ω) (hωL : IsLegendre ω)
    (hdom : {z | ω z ≠ ⊤} ⊆ {z | f z ≠ ⊤})
    (hdiff_f : ∀ z ∈ interior {z | ω z ≠ ⊤}, DifferentiableAt ℝ (fun u ↦ (f u).toReal) z)
    (hstrong : IsRelStronglyConvexOn (fun u ↦ (ω u).toReal) (interior {z | ω z ≠ ⊤}) μ
      (fun u ↦ (f u).toReal))
    {x y : E} (hx : x ∈ {z | ω z ≠ ⊤}) (hy : y ∈ interior {z | ω z ≠ ⊤}) :
    μ * erealBregmanDiv ω x y ≤ erealBregmanDiv f x y := by
  have hcont_f := continuousOn_erealBregmanDiv_lineMap hf (hdom hx) (hdom (interior_subset hy))
    (hdiff_f y hy)
  have hcont_ω := continuousOn_erealBregmanDiv_lineMap hω hx (interior_subset hy)
    (differentiableAt_toReal_of_isLegendre hω hωL y hy)
  have hle_seg : ∀ t ∈ Ico (0 : ℝ) 1,
      μ * erealBregmanDiv ω ((1 - t) • y + t • x) y ≤
        erealBregmanDiv f ((1 - t) • y + t • x) y := by
    intro t ht
    have hxt : (1 - t) • y + t • x ∈ interior {z | ω z ≠ ⊤} :=
      lineMap_mem_interior_of_convex (TauCeti.convex_setOf_ne_top hω.convex_epigraph) hx hy
        ht.1 ht.2
    rw [erealBregmanDiv_def, erealBregmanDiv_def]
    exact hstrong.le_bregmanDivergence hxt hy
  have h1 := le_at_one_of_Ico (continuousOn_const.mul hcont_ω) hcont_f hle_seg
  simpa using h1

end RadialExtensions

end RelativeStrongConvexity

/-! ### Dragomir Dual Bregman Smoothness and Dual Midpoint Convexity -/

section DualBregmanSmoothness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Dragomir dual Bregman smoothness inequality**: for `f ∈ Γ₀(E)` that is `L`-smooth relative to
a supercoercive Legendre kernel `ω ∈ Γ₀(E)` on `C := interior {z | ω z ≠ ⊤}`, and any stepsize
`η ≥ 0` with `L ≥ 0` and `η * L ≤ 1`, for all `x, y ∈ C`,
`D_{ω⋆}(∇ω(x) - η • (∇f(x) - ∇f(y)), ∇ω(x)) ≤ η * D_f(x, y)`. -/
theorem bregmanDivergence_legendreConj_sub_smul_le {f ω : E → EReal} {L η : ℝ}
    (hf : InGamma0 f) (hω : InGamma0 ω) (hωL : IsLegendre ω) (hωS : IsSupercoercive ω)
    (hdom : {z | ω z ≠ ⊤} ⊆ {z | f z ≠ ⊤})
    (hdiff_f : ∀ z ∈ interior {z | ω z ≠ ⊤}, DifferentiableAt ℝ (fun u ↦ (f u).toReal) z)
    (hsmooth : IsRelSmoothOn (fun u ↦ (ω u).toReal) (interior {z | ω z ≠ ⊤}) L
      (fun u ↦ (f u).toReal))
    (hη0 : 0 ≤ η) (hL0 : 0 ≤ L) (hηL : η * L ≤ 1)
    {x y : E} (hx : x ∈ interior {z | ω z ≠ ⊤}) (hy : y ∈ interior {z | ω z ≠ ⊤}) :
    bregmanDivergence (legendreConj ω)
      (gradient (fun u ↦ (ω u).toReal) x -
        η • (gradient (fun u ↦ (f u).toReal) x - gradient (fun u ↦ (f u).toReal) y))
      (gradient (fun u ↦ (ω u).toReal) x) ≤ η * erealBregmanDiv f x y := by
  set g : E := gradient (fun u ↦ (f u).toReal) x - gradient (fun u ↦ (f u).toReal) y
  set u_x : E := gradient (fun u ↦ (ω u).toReal) x
  set u_plus : E := u_x - η • g
  set z : E := gradient (legendreConj ω) u_plus
  have hz : z ∈ interior {w : E | ω w ≠ ⊤} :=
    gradient_legendreConj_mem_interior hω hωL hωS u_plus
  have hgz : gradient (fun u ↦ (ω u).toReal) z = u_plus :=
    gradient_comp_gradient_legendreConj hω hωL hωS u_plus
  have hconj : bregmanDivergence (legendreConj ω) u_plus u_x = erealBregmanDiv ω x z := by
    rw [erealBregmanDiv_eq_bregmanDivergence_legendreConj hω hωL hωS hx hz, hgz]
  have hsymm : erealBregmanDiv ω x z + erealBregmanDiv ω z x = η * ⟪g, x - z⟫_ℝ := by
    have hdx := differentiableAt_toReal_of_isLegendre hω hωL x hx
    have hdz := differentiableAt_toReal_of_isLegendre hω hωL z hz
    have h1 := hdx.hasGradientAt.hasFDerivAt.bregmanDivergence_add_symm
      hdz.hasGradientAt.hasFDerivAt
    rw [ ← erealBregmanDiv_def, ← erealBregmanDiv_def, sub_apply,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← inner_sub_left, hgz] at h1
    have hsub_u : u_x - u_plus = η • g := by simp [u_plus]
    rw [h1]
    change ⟪u_x - u_plus, x - z⟫_ℝ = η * ⟪g, x - z⟫_ℝ
    rw [hsub_u, real_inner_smul_left]
  have h3pt : erealBregmanDiv f z y =
      erealBregmanDiv f z x + erealBregmanDiv f x y - ⟪g, x - z⟫_ℝ := by
    have h := erealBregmanDiv_three_point (hdiff_f x hx) (hdiff_f y hy) z
    have hneg : ⟪g, z - x⟫_ℝ = -⟪g, x - z⟫_ℝ := by
      rw [← neg_sub x z, inner_neg_right]
    linarith
  have hDf_zy : 0 ≤ erealBregmanDiv f z y :=
    erealBregmanDiv_nonneg_of_inGamma0 hf (hdom (interior_subset hz))
      (hdom (interior_subset hy)) (hdiff_f y hy)
  have hDω_zx : 0 ≤ erealBregmanDiv ω z x :=
    erealBregmanDiv_nonneg_of_isLegendre hω hωL (interior_subset hz) hx
  have hDf_zx : erealBregmanDiv f z x ≤ L * erealBregmanDiv ω z x := by
    rw [erealBregmanDiv_def, erealBregmanDiv_def]
    exact hsmooth.bregmanDivergence_le hz hx (hdiff_f x hx)
  rw [hconj]
  rcases eq_or_lt_of_le hL0 with rfl | hL_pos
  · rw [zero_mul] at hDf_zx
    nlinarith
  · have hmul1 : η * erealBregmanDiv f z x ≤ (η * L) * erealBregmanDiv ω z x := by
      linarith [mul_le_mul_of_nonneg_left hDf_zx hη0]
    have hmul2 : (η * L) * erealBregmanDiv ω z x ≤ erealBregmanDiv ω z x := by
      nlinarith
    have hpos_aux : 0 ≤ L * erealBregmanDiv ω z x := mul_nonneg hL_pos.le hDω_zx
    nlinarith

/-- Divided stepsize form of Dragomir's dual Bregman smoothness inequality: when `0 < L`,
`0 < η`, and `η ≤ 1 / L`,
`(1 / η) * D_{ω⋆}(∇ω(x) - η • (∇f(x) - ∇f(y)), ∇ω(x)) ≤ D_f(x, y)`. -/
theorem one_div_mul_bregmanDivergence_legendreConj_le {f ω : E → EReal} {L η : ℝ}
    (hf : InGamma0 f) (hω : InGamma0 ω) (hωL : IsLegendre ω) (hωS : IsSupercoercive ω)
    (hdom : {z | ω z ≠ ⊤} ⊆ {z | f z ≠ ⊤})
    (hdiff_f : ∀ z ∈ interior {z | ω z ≠ ⊤}, DifferentiableAt ℝ (fun u ↦ (f u).toReal) z)
    (hsmooth : IsRelSmoothOn (fun u ↦ (ω u).toReal) (interior {z | ω z ≠ ⊤}) L
      (fun u ↦ (f u).toReal))
    (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    {x y : E} (hx : x ∈ interior {z | ω z ≠ ⊤}) (hy : y ∈ interior {z | ω z ≠ ⊤}) :
    (1 / η) * bregmanDivergence (legendreConj ω)
      (gradient (fun u ↦ (ω u).toReal) x -
        η • (gradient (fun u ↦ (f u).toReal) x - gradient (fun u ↦ (f u).toReal) y))
      (gradient (fun u ↦ (ω u).toReal) x) ≤ erealBregmanDiv f x y := by
  have hmul : η * L ≤ 1 := (le_div_iff₀ hL).mp hηL
  have hle := bregmanDivergence_legendreConj_sub_smul_le hf hω hωL hωS hdom hdiff_f hsmooth
    hη.le hL.le hmul hx hy
  rw [one_div, inv_mul_le_iff₀ hη]
  exact hle

/-- For any supercoercive Legendre kernel `ω ∈ Γ₀(E)` and anchor `v : E`, the conjugate Bregman
divergence `u ↦ bregmanDivergence (legendreConj ω) u v` is convex on `Set.univ`. -/
theorem convexOn_bregmanDivergence_legendreConj_left {ω : E → EReal}
    (hω : InGamma0 ω) (hωL : IsLegendre ω) (hωS : IsSupercoercive ω) (v : E) :
    ConvexOn ℝ Set.univ (fun u ↦ bregmanDivergence (legendreConj ω) u v) := by
  have hdom_univ : {u : E | TauCeti.fenchelConjugate (innerₗ E) ω u ≠ ⊤} = univ :=
    eq_univ_of_forall (s := {u : E | TauCeti.fenchelConjugate (innerₗ E) ω u ≠ ⊤})
      (hω.isSupercoercive_iff_fenchelConjugate_ne_top.mp hωS)
  have hH_conv : ConvexOn ℝ Set.univ (legendreConj ω) := by
    have hc := TauCeti.convexOn_toReal hω.fenchelConjugate.convex_epigraph
      hω.fenchelConjugate.ne_bot
    have hfun : (fun u : E ↦ (TauCeti.fenchelConjugate (innerₗ E) ω u).toReal) =
        legendreConj ω := funext fun u ↦ (legendreConj_def ω u).symm
    rwa [hdom_univ, hfun] at hc
  have hdv := (differentiable_legendreConj_of_isLegendre hω hωL hωS v).hasFDerivAt
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have hH_le := hH_conv.2 (mem_univ u₁) (mem_univ u₂) ha hb hab
  simp only [hdv.bregmanDivergence_eq, smul_eq_mul] at hH_le ⊢
  have hsub : a • u₁ + b • u₂ - v = a • (u₁ - v) + b • (u₂ - v) := by
    calc
      a • u₁ + b • u₂ - v = a • u₁ + b • u₂ - (a + b) • v := by rw [hab, one_smul]
      _ = a • (u₁ - v) + b • (u₂ - v) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  have hv_split : legendreConj ω v = a * legendreConj ω v + b * legendreConj ω v := by
    linear_combination legendreConj ω v * hab.symm
  linarith

/-- Conjugate-divergence rewrite at a mirror-mapped right argument: for `x ∈ interior {z | ω z ≠ ⊤}`
and `u : E`, `D_ω(x, ∇ω⋆(u)) = D_{ω⋆}(u, ∇ω(x))`. -/
theorem erealBregmanDiv_gradient_legendreConj_right {ω : E → EReal}
    (hω : InGamma0 ω) (hωL : IsLegendre ω) (hωS : IsSupercoercive ω)
    {x : E} (hx : x ∈ interior {z | ω z ≠ ⊤}) (u : E) :
    erealBregmanDiv ω x (gradient (legendreConj ω) u) =
      bregmanDivergence (legendreConj ω) u (gradient (fun z ↦ (ω z).toReal) x) := by
  rw [erealBregmanDiv_eq_bregmanDivergence_legendreConj hω hωL hωS hx
    (gradient_legendreConj_mem_interior hω hωL hωS u),
    gradient_comp_gradient_legendreConj hω hωL hωS u]

/-- Shifted dual-step specialization of `erealBregmanDiv_gradient_legendreConj_right`:
`D_ω(x, ∇ω⋆(∇ω(x) - g)) = D_{ω⋆}(∇ω(x) - g, ∇ω(x))`. -/
theorem erealBregmanDiv_gradient_legendreConj_sub {ω : E → EReal}
    (hω : InGamma0 ω) (hωL : IsLegendre ω) (hωS : IsSupercoercive ω)
    {x : E} (hx : x ∈ interior {z | ω z ≠ ⊤}) (g : E) :
    erealBregmanDiv ω x
        (gradient (legendreConj ω) (gradient (fun z ↦ (ω z).toReal) x - g)) =
      bregmanDivergence (legendreConj ω)
        (gradient (fun z ↦ (ω z).toReal) x - g) (gradient (fun z ↦ (ω z).toReal) x) :=
  erealBregmanDiv_gradient_legendreConj_right hω hωL hωS hx _

/-- **Dual midpoint Bregman convexity**: for `x ∈ interior {z | ω z ≠ ⊤}` and `g₁, g₂ : E`,
averaging two dual steps `g₁, g₂` before applying `∇ω⋆` satisfies
`D_ω(x, x_mid) ≤ (1 / 2) * (D_ω(x, x₁) + D_ω(x, x₂))` alongside the conjugate rewrite
`D_ω(x, x₁) = D_{ω⋆}(∇ω(x) - g₁, ∇ω(x))`. -/
theorem erealBregmanDiv_dual_midpoint_le {ω : E → EReal}
    (hω : InGamma0 ω) (hωL : IsLegendre ω) (hωS : IsSupercoercive ω)
    {x : E} (hx : x ∈ interior {z | ω z ≠ ⊤}) (g₁ g₂ : E) :
    erealBregmanDiv ω x
        (gradient (legendreConj ω)
          (gradient (fun z ↦ (ω z).toReal) x - (2⁻¹ : ℝ) • (g₁ + g₂))) ≤
      (1 / 2 : ℝ) *
        (erealBregmanDiv ω x
            (gradient (legendreConj ω) (gradient (fun z ↦ (ω z).toReal) x - g₁)) +
          erealBregmanDiv ω x
            (gradient (legendreConj ω) (gradient (fun z ↦ (ω z).toReal) x - g₂))) ∧
    erealBregmanDiv ω x
        (gradient (legendreConj ω) (gradient (fun z ↦ (ω z).toReal) x - g₁)) =
      bregmanDivergence (legendreConj ω)
        (gradient (fun z ↦ (ω z).toReal) x - g₁) (gradient (fun z ↦ (ω z).toReal) x) := by
  refine ⟨?_, erealBregmanDiv_gradient_legendreConj_sub hω hωL hωS hx g₁⟩
  rw [erealBregmanDiv_gradient_legendreConj_sub hω hωL hωS hx,
    erealBregmanDiv_gradient_legendreConj_sub hω hωL hωS hx,
    erealBregmanDiv_gradient_legendreConj_sub hω hωL hωS hx]
  set u_x := gradient (fun z ↦ (ω z).toReal) x
  have hmid : u_x - (2⁻¹ : ℝ) • (g₁ + g₂) =
      (1 / 2 : ℝ) • (u_x - g₁) + (1 / 2 : ℝ) • (u_x - g₂) := by
    rw [one_div]
    module
  rw [hmid]
  have hconv := (convexOn_bregmanDivergence_legendreConj_left hω hωL hωS u_x).2
    (mem_univ (u_x - g₁)) (mem_univ (u_x - g₂)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  linarith

end DualBregmanSmoothness

/-! ### Pfau Bregman Variance Decomposition -/

section PfauBregmanVariance

section FiniteUniform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pfau Bregman variance decomposition (finite uniform average)**: for `n ≠ 0`, `H : E → ℝ`,
`u : Fin n → E`, and `v : E`, with empirical mean `μ_u := (n : ℝ)⁻¹ • ∑ i, u i`, if `H` is
differentiable at `v` and at `μ_u`, then
`(n : ℝ)⁻¹ * ∑ i, D_H(u i, v) = D_H(μ_u, v) + (n : ℝ)⁻¹ * ∑ i, D_H(u i, μ_u)`. -/
theorem fin_avg_bregmanDivergence_eq_add {n : ℕ} [NeZero n] {H : E → ℝ} (u : Fin n → E) (v : E)
    (hv : DifferentiableAt ℝ H v)
    (hmean : DifferentiableAt ℝ H ((n : ℝ)⁻¹ • ∑ i : Fin n, u i)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence H (u i) v =
      bregmanDivergence H ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) v +
        (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence H (u i) ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) := by
  set μ_u : E := (n : ℝ)⁻¹ • ∑ i : Fin n, u i
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hexp_w : ∀ (w : E) {f' : E →L[ℝ] ℝ}, HasFDerivAt H f' w →
      (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence H (u i) w =
        (n : ℝ)⁻¹ * (∑ i : Fin n, H (u i)) - H w - f' (μ_u - w) := by
    intro w f' hfw
    have hsum_eq : ∑ i : Fin n, bregmanDivergence H (u i) w =
        (∑ i : Fin n, H (u i)) - (n : ℝ) * H w - f' ((∑ i : Fin n, u i) - (n : ℝ) • w) := by
      simp_rw [hfw.bregmanDivergence_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← map_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have hsmul_sub : (n : ℝ)⁻¹ • ((∑ i : Fin n, u i) - (n : ℝ) • w) = μ_u - w := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have hf_mul : (n : ℝ)⁻¹ * f' ((∑ i : Fin n, u i) - (n : ℝ) • w) = f' (μ_u - w) := by
      rw [← smul_eq_mul, ← f'.map_smul, hsmul_sub]
    rw [hsum_eq, mul_sub, mul_sub, inv_mul_cancel_left₀ hn, hf_mul]
  rw [hexp_w v hv.hasFDerivAt, hexp_w μ_u hmean.hasFDerivAt, hv.hasFDerivAt.bregmanDivergence_eq,
    sub_self, map_zero, sub_zero]
  ring

/-- Finite-average Bregman variance upper bound when `0 ≤ D_H(μ_u, v)`. -/
theorem fin_avg_bregmanDivergence_mean_le_of_nonneg {n : ℕ} [NeZero n] {H : E → ℝ}
    (u : Fin n → E) (v : E) (hv : DifferentiableAt ℝ H v)
    (hmean : DifferentiableAt ℝ H ((n : ℝ)⁻¹ • ∑ i : Fin n, u i))
    (hnonneg : 0 ≤ bregmanDivergence H ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) v) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence H (u i) ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence H (u i) v := by
  linarith [fin_avg_bregmanDivergence_eq_add u v hv hmean]

/-- Finite-average Bregman variance upper bound for convex `H`: the empirical mean minimizes the
average right-anchor Bregman divergence. -/
theorem fin_avg_bregmanDivergence_mean_le {n : ℕ} [NeZero n] {H : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ H) (u : Fin n → E) (v : E)
    (hv : DifferentiableAt ℝ H v)
    (hmean : DifferentiableAt ℝ H ((n : ℝ)⁻¹ • ∑ i : Fin n, u i)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence H (u i) ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence H (u i) v :=
  fin_avg_bregmanDivergence_mean_le_of_nonneg u v hv hmean
    (bregmanDivergence_nonneg_of_convexOn hconv (mem_univ _) (mem_univ v) hv)

end FiniteUniform

section ProbabilityIntegral
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability of `ω ↦ bregmanDivergence H (X ω) v` under a probability measure when `X` and
`H ∘ X` are Bochner integrable and `H` is differentiable at `v`. -/
theorem integrable_bregmanDivergence_of_integrable {H : E → ℝ} {X : Ω → E} {v : E}
    (hX : Integrable X P) (hHX : Integrable (fun ω ↦ H (X ω)) P)
    (hv : DifferentiableAt ℝ H v) :
    Integrable (fun ω ↦ bregmanDivergence H (X ω) v) P := by
  have heq : (fun ω ↦ bregmanDivergence H (X ω) v) =
      fun ω ↦ (H (X ω) - H v) - (fderiv ℝ H v) (X ω - v) := by
    funext ω
    rw [hv.hasFDerivAt.bregmanDivergence_eq, hv.hasFDerivAt.fderiv]
  rw [heq]
  exact (hHX.sub (integrable_const (H v))).sub
    ((fderiv ℝ H v).integrable_comp (hX.sub (integrable_const v)))

variable [CompleteSpace E]

/-- **Pfau Bregman variance decomposition (Bochner probability expectation)**: on a probability
space `(Ω, P)`, if `X : Ω → E` and `H ∘ X` are integrable and `H` is differentiable at `v` and at
`𝔼[X] = ∫ ω, X ω ∂P`, then
`∫ ω, D_H(X ω, v) ∂P = D_H(𝔼[X], v) + ∫ ω, D_H(X ω, 𝔼[X]) ∂P`. -/
theorem integral_bregmanDivergence_eq_add {H : E → ℝ} {X : Ω → E} {v : E}
    (hX : Integrable X P) (hHX : Integrable (fun ω ↦ H (X ω)) P)
    (hv : DifferentiableAt ℝ H v)
    (hmean : DifferentiableAt ℝ H (∫ ω, X ω ∂P)) :
    ∫ ω, bregmanDivergence H (X ω) v ∂P =
      bregmanDivergence H (∫ ω, X ω ∂P) v +
        ∫ ω, bregmanDivergence H (X ω) (∫ ω', X ω' ∂P) ∂P := by
  set μX : E := ∫ ω, X ω ∂P
  have hexp_w : ∀ (w : E) (hw : DifferentiableAt ℝ H w),
      ∫ ω, bregmanDivergence H (X ω) w ∂P =
        (∫ ω, H (X ω) ∂P) - H w - (fderiv ℝ H w) (μX - w) := by
    intro w hw
    have hfun : (fun ω ↦ bregmanDivergence H (X ω) w) =
        fun ω ↦ (H (X ω) - H w) - (fderiv ℝ H w) (X ω - w) :=
      funext fun ω ↦ by rw [hw.hasFDerivAt.bregmanDivergence_eq, hw.hasFDerivAt.fderiv]
    have hint1 : Integrable (fun ω ↦ H (X ω) - H w) P := hHX.sub (integrable_const (H w))
    have hint_sub : Integrable (fun ω ↦ X ω - w) P := hX.sub (integrable_const w)
    have hint2 : Integrable (fun ω ↦ (fderiv ℝ H w) (X ω - w)) P :=
      (fderiv ℝ H w).integrable_comp hint_sub
    rw [hfun, integral_sub hint1 hint2, integral_sub hHX (integrable_const (H w)),
      (fderiv ℝ H w).integral_comp_comm hint_sub, integral_sub hX (integrable_const w)]
    simp [μX]
  rw [hexp_w v hv, hexp_w μX hmean, hv.hasFDerivAt.bregmanDivergence_eq,
    hv.hasFDerivAt.fderiv, sub_self, map_zero, sub_zero]
  ring

/-- Bochner Bregman variance upper bound when `0 ≤ D_H(𝔼[X], v)`. -/
theorem integral_bregmanDivergence_mean_le_of_nonneg {H : E → ℝ} {X : Ω → E} {v : E}
    (hX : Integrable X P) (hHX : Integrable (fun ω ↦ H (X ω)) P)
    (hv : DifferentiableAt ℝ H v)
    (hmean : DifferentiableAt ℝ H (∫ ω, X ω ∂P))
    (hnonneg : 0 ≤ bregmanDivergence H (∫ ω, X ω ∂P) v) :
    ∫ ω, bregmanDivergence H (X ω) (∫ ω', X ω' ∂P) ∂P ≤
      ∫ ω, bregmanDivergence H (X ω) v ∂P := by
  linarith [integral_bregmanDivergence_eq_add P hX hHX hv hmean]

/-- Bochner Bregman variance upper bound for convex `H`: the expectation `𝔼[X]` minimizes the
expected right-anchor Bregman divergence `v ↦ ∫ ω, D_H(X ω, v) ∂P`. -/
theorem integral_bregmanDivergence_mean_le {H : E → ℝ} (hconv : ConvexOn ℝ Set.univ H)
    {X : Ω → E} {v : E} (hX : Integrable X P) (hHX : Integrable (fun ω ↦ H (X ω)) P)
    (hv : DifferentiableAt ℝ H v)
    (hmean : DifferentiableAt ℝ H (∫ ω, X ω ∂P)) :
    ∫ ω, bregmanDivergence H (X ω) (∫ ω', X ω' ∂P) ∂P ≤
      ∫ ω, bregmanDivergence H (X ω) v ∂P :=
  integral_bregmanDivergence_mean_le_of_nonneg P hX hHX hv hmean
    (bregmanDivergence_nonneg_of_convexOn hconv (mem_univ _) (mem_univ v) hv)

end ProbabilityIntegral

end PfauBregmanVariance

/-! ### Hessian-Lipschitz Conjugate Bregman Gain Bound and Sharpness -/

section HessianLipschitzGain

section HilbertGain
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Hessian-Lipschitz Bregman step-gain bound**: if `H : E → ℝ` is `C²`, `(1 / L)`-strongly
convex (`0 < L`), and has `M`-Lipschitz Hessian (`0 ≤ M`), then for all `p, q, v : E` and `t : ℝ`,
`D_H(q + t • v, q) ≤ t ^ 2 * (1 + M * L * (‖q - p‖ + |t - 1| * ‖v‖)) * D_H(p + v, p)`. -/
theorem bregmanDivergence_add_smul_le_of_hessian_lipschitz {H : E → ℝ} {L M : ℝ}
    (hH : ContDiff ℝ 2 H) (hL : 0 < L) (hM : 0 ≤ M)
    (hstrong : ∀ u d : E, (1 / L) * ‖d‖ ^ 2 ≤ ⟪d, fderiv ℝ (gradient H) u d⟫_ℝ)
    (hlip : ∀ u w : E, ‖fderiv ℝ (gradient H) u - fderiv ℝ (gradient H) w‖ ≤ M * ‖u - w‖)
    (p q v : E) (t : ℝ) :
    bregmanDivergence H (q + t • v) q ≤
      t ^ 2 * (1 + M * L * (‖q - p‖ + |t - 1| * ‖v‖)) * bregmanDivergence H (p + v) p := by
  have hD_pv : bregmanDivergence H (p + v) p =
      ∫ s in (0 : ℝ)..1, (1 - s) * ⟪v, fderiv ℝ (gradient H) (p + s • v) v⟫_ℝ := by
    simpa using bregmanDivergence_eq_intervalIntegral_hessian isOpen_univ hH.contDiffOn p v 0 1
      fun _ _ ↦ mem_univ _
  have hD_qv : bregmanDivergence H (q + t • v) q =
      t ^ 2 * ∫ s in (0 : ℝ)..1,
        (1 - s) * ⟪v, fderiv ℝ (gradient H) (q + (s * t) • v) v⟫_ℝ := by
    have h1 := bregmanDivergence_eq_intervalIntegral_hessian isOpen_univ hH.contDiffOn q (t • v)
      0 1 fun _ _ ↦ mem_univ _
    simp only [one_smul, zero_smul, add_zero] at h1
    rw [h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_smul, ContinuousLinearMap.map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  set C_gain : ℝ := 1 + M * L * (‖q - p‖ + |t - 1| * ‖v‖)
  have hcont_p : Continuous (fun s : ℝ ↦
      (1 - s) * ⟪v, fderiv ℝ (gradient H) (p + s • v) v⟫_ℝ) :=
    (continuous_const.sub continuous_id).mul <|
      (continuous_hessian_quad hH v).comp
        (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_q : Continuous (fun s : ℝ ↦
      (1 - s) * ⟪v, fderiv ℝ (gradient H) (q + (s * t) • v) v⟫_ℝ) :=
    (continuous_const.sub continuous_id).mul <|
      (continuous_hessian_quad hH v).comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
  have hint_le : (∫ s in (0 : ℝ)..1,
        (1 - s) * ⟪v, fderiv ℝ (gradient H) (q + (s * t) • v) v⟫_ℝ) ≤
      C_gain * ∫ s in (0 : ℝ)..1, (1 - s) * ⟪v, fderiv ℝ (gradient H) (p + s • v) v⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one hcont_q.continuousOn.intervalIntegrable
      (continuous_const.mul hcont_p).continuousOn.intervalIntegrable fun s hs ↦ ?_
    set z₁ : E := q + (s * t) • v
    set z₂ : E := p + s • v
    have hz_diff : z₁ - z₂ = (q - p) + (s * (t - 1)) • v := by
      simp only [z₁, z₂]
      module
    have hz_norm : ‖z₁ - z₂‖ ≤ ‖q - p‖ + |t - 1| * ‖v‖ := by
      calc
        ‖z₁ - z₂‖ ≤ ‖q - p‖ + ‖(s * (t - 1)) • v‖ := by rw [hz_diff]; exact norm_add_le _ _
        _ = ‖q - p‖ + s * (|t - 1| * ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, mul_assoc]
        _ ≤ ‖q - p‖ + 1 * (|t - 1| * ‖v‖) := by
          gcongr
          exact hs.2
        _ = ‖q - p‖ + |t - 1| * ‖v‖ := by ring
    have hdiff_quad : ⟪v, fderiv ℝ (gradient H) z₁ v⟫_ℝ - ⟪v, fderiv ℝ (gradient H) z₂ v⟫_ℝ ≤
        M * (‖q - p‖ + |t - 1| * ‖v‖) * ‖v‖ ^ 2 := by
      rw [← inner_sub_right, ← sub_apply]
      calc
        ⟪v, (fderiv ℝ (gradient H) z₁ - fderiv ℝ (gradient H) z₂) v⟫_ℝ
            ≤ ‖v‖ * ‖(fderiv ℝ (gradient H) z₁ - fderiv ℝ (gradient H) z₂) v‖ :=
          real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖fderiv ℝ (gradient H) z₁ - fderiv ℝ (gradient H) z₂‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (gradient H) z₁ - fderiv ℝ (gradient H) z₂‖ * ‖v‖ ^ 2 := by ring
        _ ≤ (M * ‖z₁ - z₂‖) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hlip z₁ z₂) (sq_nonneg _)
        _ ≤ (M * (‖q - p‖ + |t - 1| * ‖v‖)) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_norm hM) (sq_nonneg _)
    have hv_sq : ‖v‖ ^ 2 ≤ L * ⟪v, fderiv ℝ (gradient H) z₂ v⟫_ℝ := by
      have hst := mul_le_mul_of_nonneg_left (hstrong z₂ v) hL.le
      rwa [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at hst
    have hK_nn : 0 ≤ M * (‖q - p‖ + |t - 1| * ‖v‖) := by positivity
    have hquad_le : ⟪v, fderiv ℝ (gradient H) z₁ v⟫_ℝ ≤
        C_gain * ⟪v, fderiv ℝ (gradient H) z₂ v⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left hv_sq hK_nn
      dsimp only [C_gain]
      linarith
    have hmul_s := mul_le_mul_of_nonneg_left hquad_le (sub_nonneg.mpr hs.2)
    linarith
  rw [hD_qv, hD_pv, mul_assoc]
  exact mul_le_mul_of_nonneg_left hint_le (sq_nonneg t)

/-- Bounded-stepsize specialization (`|t| ≤ 1`) of
`bregmanDivergence_add_smul_le_of_hessian_lipschitz`:
`D_H(q + t • v, q) ≤ t ^ 2 * (1 + 2 * M * L * (‖q - p‖ + ‖v‖)) * D_H(p + v, p)`. -/
theorem bregmanDivergence_add_smul_le_of_abs_le_one {H : E → ℝ} {L M : ℝ}
    (hH : ContDiff ℝ 2 H) (hL : 0 < L) (hM : 0 ≤ M)
    (hstrong : ∀ u d : E, (1 / L) * ‖d‖ ^ 2 ≤ ⟪d, fderiv ℝ (gradient H) u d⟫_ℝ)
    (hlip : ∀ u w : E, ‖fderiv ℝ (gradient H) u - fderiv ℝ (gradient H) w‖ ≤ M * ‖u - w‖)
    (p q v : E) {t : ℝ} (ht : |t| ≤ 1) :
    bregmanDivergence H (q + t • v) q ≤
      t ^ 2 * (1 + 2 * M * L * (‖q - p‖ + ‖v‖)) * bregmanDivergence H (p + v) p := by
  have hbase := bregmanDivergence_add_smul_le_of_hessian_lipschitz hH hL hM hstrong hlip p q v t
  have hD_nn : 0 ≤ bregmanDivergence H (p + v) p := by
    have hlow := half_mul_norm_sq_le_bregmanDivergence_of_le_hessian isOpen_univ convex_univ
      hH.contDiffOn (fun z _ d ↦ hstrong z d) (mem_univ (p + v)) (mem_univ p)
    exact le_trans (by positivity) hlow
  have ht1 : |t - 1| ≤ 2 := by
    calc
      |t - 1| = |t + (-1)| := rfl
      _ ≤ |t| + |-1| := abs_add_le t (-1)
      _ ≤ 1 + 1 := by rw [abs_neg, abs_one]; linarith
      _ = 2 := by norm_num
  have hterm : ‖q - p‖ + |t - 1| * ‖v‖ ≤ 2 * (‖q - p‖ + ‖v‖) := by
    have hv_le : |t - 1| * ‖v‖ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg v)
    linarith [norm_nonneg (q - p)]
  have hfac : 1 + M * L * (‖q - p‖ + |t - 1| * ‖v‖) ≤ 1 + 2 * M * L * (‖q - p‖ + ‖v‖) := by
    have hML : 0 ≤ M * L := mul_nonneg hM hL.le
    linarith [mul_le_mul_of_nonneg_left hterm hML]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac hD_nn) (sq_nonneg t)
  exact hbase.trans (by linarith)

end HilbertGain

/-- **Conjugate Hessian lower bound from global primal `L`-gradient Lipschitzness**: if
`ω ∈ Γ₀(E)` is Legendre and supercoercive with full effective domain on finite-dimensional `E`,
`gradient (ω ·).toReal` is globally `L`-Lipschitz (`0 < L`), and `legendreConj ω` is `C²`, then
`(1 / L) * ‖d‖ ^ 2 ≤ ⟪d, fderiv ℝ (gradient (legendreConj ω)) u d⟫_ℝ` for all `u, d : E`. -/
theorem hessian_legendreConj_lower_bound_of_gradient_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ω : E → EReal} {L : ℝ} (hω : InGamma0 ω) (hωL : IsLegendre ω) (hωS : IsSupercoercive ω)
    (hdom : ∀ x : E, ω x ≠ ⊤) (hL : 0 < L)
    (hlip_ω : ∀ x y : E,
      ‖gradient (fun z ↦ (ω z).toReal) x - gradient (fun z ↦ (ω z).toReal) y‖ ≤ L * ‖x - y‖)
    (hC2 : ContDiff ℝ 2 (legendreConj ω)) :
    ∀ u d : E, (1 / L) * ‖d‖ ^ 2 ≤ ⟪d, fderiv ℝ (gradient (legendreConj ω)) u d⟫_ℝ := by
  have hdom_univ : {z : E | ω z ≠ ⊤} = univ :=
    eq_univ_of_forall (s := {z : E | ω z ≠ ⊤}) hdom
  have hint_univ : interior {z : E | ω z ≠ ⊤} = univ := by
    rw [hdom_univ, interior_univ]
  have hω_conv : ConvexOn ℝ univ (fun z : E ↦ (ω z).toReal) := by
    have hc := TauCeti.convexOn_toReal hω.convex_epigraph hω.ne_bot
    rwa [hdom_univ] at hc
  have hω_fderiv : ∀ x : E, HasFDerivAt (fun z : E ↦ (ω z).toReal)
      (innerSL ℝ (gradient (fun z ↦ (ω z).toReal) x)) x := fun x ↦ by
    have hd := (differentiableAt_toReal_of_isLegendre hω hωL x
      (hint_univ ▸ mem_univ x)).hasGradientAt.hasFDerivAt
    convert hd using 1
    ext v
    simp
  have hcoco : ∀ x y : E,
      (1 / L) * ‖gradient (fun z ↦ (ω z).toReal) x - gradient (fun z ↦ (ω z).toReal) y‖ ^ 2 ≤
        ⟪gradient (fun z ↦ (ω z).toReal) x - gradient (fun z ↦ (ω z).toReal) y, x - y⟫_ℝ :=
    (baillon_haddad_iff hL hω_fderiv).mp ⟨hω_conv, hlip_ω⟩
  intro u d
  have hgH_diff : DifferentiableAt ℝ (gradient (legendreConj ω)) u :=
    ((hC2.contDiffAt (x := u)).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_line : HasDerivAt (fun s : ℝ ↦ gradient (legendreConj ω) (u + s • d))
      (fderiv ℝ (gradient (legendreConj ω)) u d) 0 := by
    have hf0 : HasFDerivAt (gradient (legendreConj ω))
        (fderiv ℝ (gradient (legendreConj ω)) u) (u + (0 : ℝ) • d) := by
      simpa using hgH_diff.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 (hasDerivAt_line_add_smul u d 0)
  have hlim_vec : Tendsto
      (fun s : ℝ ↦ s⁻¹ • (gradient (legendreConj ω) (u + s • d) - gradient (legendreConj ω) u))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (gradient (legendreConj ω)) u d)) := by
    simpa [slope_def_module] using hd_line.tendsto_slope_zero_right
  have hlim : Tendsto
      (fun s : ℝ ↦ ⟪d,
        s⁻¹ • (gradient (legendreConj ω) (u + s • d) - gradient (legendreConj ω) u)⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪d, fderiv ℝ (gradient (legendreConj ω)) u d⟫_ℝ) :=
    tendsto_const_nhds.inner hlim_vec
  refine ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  have hc := hcoco (gradient (legendreConj ω) (u + s • d)) (gradient (legendreConj ω) u)
  rw [gradient_comp_gradient_legendreConj hω hωL hωS (u + s • d),
    gradient_comp_gradient_legendreConj hω hωL hωS u, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hs.le, mul_pow, real_inner_smul_left] at hc
  have hdiv : (1 / L) * ‖d‖ ^ 2 ≤
      s⁻¹ * ⟪d, gradient (legendreConj ω) (u + s • d) - gradient (legendreConj ω) u⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr (sq_pos_of_pos hs).le)
    have hlhs : (s ^ 2)⁻¹ * (1 / L * (s ^ 2 * ‖d‖ ^ 2)) = (1 / L) * ‖d‖ ^ 2 := by
      field_simp [hs.ne']
    have hrhs : (s ^ 2)⁻¹ * (s *
        ⟪d, gradient (legendreConj ω) (u + s • d) - gradient (legendreConj ω) u⟫_ℝ) =
        s⁻¹ * ⟪d, gradient (legendreConj ω) (u + s • d) - gradient (legendreConj ω) u⟫_ℝ := by
      field_simp [hs.ne']
    linarith
  rwa [real_inner_smul_right]

section SharpnessWitness

private noncomputable def sharpCubicSqrt (w : ℝ) : ℝ :=
  w ^ 2 + (1 + w ^ 2) * Real.sqrt (1 + w ^ 2) / 3

private noncomputable def sharpCubicSqrtDeriv1 (w : ℝ) : ℝ :=
  2 * w + w * Real.sqrt (1 + w ^ 2)

private noncomputable def sharpCubicSqrtDeriv2 (w : ℝ) : ℝ :=
  2 + (1 + 2 * w ^ 2) / Real.sqrt (1 + w ^ 2)

private lemma hasDerivAt_sharpCubicSqrt (w : ℝ) :
    HasDerivAt sharpCubicSqrt (sharpCubicSqrtDeriv1 w) w := by
  unfold sharpCubicSqrt sharpCubicSqrtDeriv1
  have hpos : 0 < 1 + w ^ 2 := by positivity
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).const_add 1
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (2 * w / (2 * Real.sqrt (1 + w ^ 2))) w :=
    hpoly.sqrt hpos.ne'
  have hprod := (hpoly.mul hsqrt).div_const 3
  have hd_w2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * w) w := by
    simpa using hasDerivAt_pow 2 w
  refine (hd_w2.add hprod).congr_deriv ?_
  have hsq : Real.sqrt (1 + w ^ 2) * Real.sqrt (1 + w ^ 2) = 1 + w ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hne : Real.sqrt (1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  linear_combination -w * hsq

private lemma gradient_sharpCubicSqrt_eq :
    gradient sharpCubicSqrt = sharpCubicSqrtDeriv1 := by
  funext w
  have hg : HasGradientAt sharpCubicSqrt (sharpCubicSqrtDeriv1 w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasDerivAt_sharpCubicSqrt w).hasFDerivAt using 1
    ext
    simp
  exact hg.gradient

private lemma hasDerivAt_sharpCubicSqrtDeriv1 (w : ℝ) :
    HasDerivAt sharpCubicSqrtDeriv1 (sharpCubicSqrtDeriv2 w) w := by
  unfold sharpCubicSqrtDeriv1 sharpCubicSqrtDeriv2
  have hpos : 0 < 1 + w ^ 2 := by positivity
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).const_add 1
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (2 * w / (2 * Real.sqrt (1 + w ^ 2))) w :=
    hpoly.sqrt hpos.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 w := by
    simpa using (hasDerivAt_id w).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt (1 + x ^ 2))
      (1 * Real.sqrt (1 + w ^ 2) + w * (2 * w / (2 * Real.sqrt (1 + w ^ 2)))) w :=
    (hasDerivAt_id w).mul hsqrt
  refine (h1.add h2).congr_deriv ?_
  have hne : Real.sqrt (1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma hasDerivAt_sharpCubicSqrtDeriv2 (w : ℝ) :
    HasDerivAt sharpCubicSqrtDeriv2
      (w * (3 + 2 * w ^ 2) / ((1 + w ^ 2) * Real.sqrt (1 + w ^ 2))) w := by
  unfold sharpCubicSqrtDeriv2
  have hpos : 0 < 1 + w ^ 2 := by positivity
  have hne : Real.sqrt (1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x ^ 2) (4 * w) w := by
    have hpow : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (2 * ((2 : ℕ) * w ^ (2 - 1))) w :=
      (hasDerivAt_pow 2 w).const_mul 2
    refine (hpow.const_add 1).congr_deriv ?_
    push_cast
    ring
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).const_add 1
  have hden : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (2 * w / (2 * Real.sqrt (1 + w ^ 2))) w :=
    hpoly.sqrt hpos.ne'
  refine ((hnum.div hden hne).const_add 2).congr_deriv ?_
  rw [Real.sq_sqrt hpos.le]
  field_simp [hne, hpos.ne']
  rw [Real.sq_sqrt hpos.le]
  ring

/-- **Sharpness witness for the bounded-step gain formula**: there exist a `C²` potential
`H : ℝ → ℝ`, strong convexity parameter `L > 0`, Hessian Lipschitz constant `M ≥ 0`, points
`p, q, v : ℝ`, and a large stepsize `t : ℝ` satisfying all hypotheses of
`bregmanDivergence_add_smul_le_of_hessian_lipschitz` for which the bounded-`|t|` bound
`t ^ 2 * (1 + 2 * M * L * (‖q - p‖ + ‖v‖)) * D_H(p + v, p)` strictly underestimates
`D_H(q + t • v, q)` when `|t| ≤ 1` is omitted. -/
theorem exists_hessian_lipschitz_not_bounded_step_gain :
    ∃ (H : ℝ → ℝ) (L M : ℝ) (p q v : ℝ) (t : ℝ),
      ContDiff ℝ 2 H ∧ 0 < L ∧ 0 ≤ M ∧
      (∀ u d : ℝ, (1 / L) * ‖d‖ ^ 2 ≤ ⟪d, fderiv ℝ (gradient H) u d⟫_ℝ) ∧
      (∀ u w : ℝ, ‖fderiv ℝ (gradient H) u - fderiv ℝ (gradient H) w‖ ≤ M * ‖u - w‖) ∧
      t ^ 2 * (1 + 2 * M * L * (‖q - p‖ + ‖v‖)) * bregmanDivergence H (p + v) p <
        bregmanDivergence H (q + t • v) q := by
  refine ⟨sharpCubicSqrt, 1 / 3, 3, 0, 0, 1, 30, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold sharpCubicSqrt
    have hpoly : ContDiff ℝ 2 (fun w : ℝ ↦ 1 + w ^ 2) :=
      contDiff_const.add (contDiff_id.pow 2)
    have hsqrt : ContDiff ℝ 2 (fun w : ℝ ↦ Real.sqrt (1 + w ^ 2)) :=
      hpoly.sqrt fun w ↦ by positivity
    exact (contDiff_id.pow 2).add ((hpoly.mul hsqrt).div_const 3)
  · intro u d
    rw [gradient_sharpCubicSqrt_eq, (hasDerivAt_sharpCubicSqrtDeriv1 u).hasFDerivAt.fderiv]
    simp only [one_div, inv_inv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have hge1 : 1 ≤ (1 + 2 * u ^ 2) / Real.sqrt (1 + u ^ 2) := by
      rw [one_le_div (Real.sqrt_pos.mpr hpos)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]⟩
    have h3 : (3 : ℝ) ≤ sharpCubicSqrtDeriv2 u := by
      unfold sharpCubicSqrtDeriv2
      linarith
    nlinarith [sq_nonneg d]
  · intro u w
    rw [gradient_sharpCubicSqrt_eq,
      (hasDerivAt_sharpCubicSqrtDeriv1 u).hasFDerivAt.fderiv,
      (hasDerivAt_sharpCubicSqrtDeriv1 w).hasFDerivAt.fderiv]
    have hop : ‖ContinuousLinearMap.toSpanSingleton ℝ (sharpCubicSqrtDeriv2 u) -
        ContinuousLinearMap.toSpanSingleton ℝ (sharpCubicSqrtDeriv2 w)‖ ≤
        ‖sharpCubicSqrtDeriv2 u - sharpCubicSqrtDeriv2 w‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [← mul_sub, norm_mul, mul_comm]
    refine hop.trans ?_
    refine convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hasDerivAt_sharpCubicSqrtDeriv2 z).differentiableAt)
      (fun z _ ↦ ?_) (mem_univ w) (mem_univ u)
    rw [(hasDerivAt_sharpCubicSqrtDeriv2 z).deriv, Real.norm_eq_abs]
    have hpos : 0 < 1 + z ^ 2 := by positivity
    have hden_pos : 0 < (1 + z ^ 2) * Real.sqrt (1 + z ^ 2) :=
      mul_pos hpos (Real.sqrt_pos.mpr hpos)
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_mul,
      abs_of_pos (by positivity : 0 < 3 + 2 * z ^ 2)]
    have hz_le : |z| ≤ Real.sqrt (1 + z ^ 2) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    have hpoly_le : 3 + 2 * z ^ 2 ≤ 3 * (1 + z ^ 2) := by linarith [sq_nonneg z]
    have hm := mul_le_mul hz_le hpoly_le (by positivity) (Real.sqrt_nonneg _)
    linarith
  · have hbd0 : ∀ x : ℝ, bregmanDivergence sharpCubicSqrt x 0 =
        sharpCubicSqrt x - sharpCubicSqrt 0 := fun x ↦ by
      rw [(hasDerivAt_sharpCubicSqrt 0).hasFDerivAt.bregmanDivergence_eq]
      simp [sharpCubicSqrtDeriv1]
    rw [zero_add, zero_add, smul_eq_mul, mul_one, hbd0 1, hbd0 30]
    simp only [sub_self, norm_zero, zero_add, norm_one, sharpCubicSqrt]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt901 : 30 < Real.sqrt 901 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsqrt1 : Real.sqrt (1 + 0 ^ 2) = 1 := by norm_num
    rw [hsqrt1]
    norm_num
    linarith

end SharpnessWitness

end HessianLipschitzGain

end PaperLib.Optimization
