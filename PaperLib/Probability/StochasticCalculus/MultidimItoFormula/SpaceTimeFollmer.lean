module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Algebra.BigOperators.Fin

/-!
# Space-Time $C^{1,2}$ Calculus and Deterministic Multidimensional Föllmer–Itô Formula

This module develops space-time $C^{1,2}$ regularity on `ℝ × EuclideanSpace ℝ (Fin d)` and Föllmer's
deterministic pathwise multidimensional space-time Itô formula:

1. **Space-time $C^{1,2}$ predicate and coordinate partials**: `ProbabilityTheory.IsSpaceTimeC12`,
   `ProbabilityTheory.isSpaceTimeC12_iff`, `ContDiff.isSpaceTimeC12`, coordinate partials
   `ProbabilityTheory.spaceTimeTimeDeriv`, `ProbabilityTheory.spaceTimeGradCoord`, and
   `ProbabilityTheory.spaceTimeHessCoord`, joint continuity of all partials, and
   `ProbabilityTheory.exists_isSpaceTimeC12_not_contDiff2` showing $C^{1,2} \not\subseteq C^2$.
2. **Deterministic space-time Föllmer–Itô lemma**: polarization of `HasPathwiseQuadVarAlong`
   (`ProbabilityTheory.tendsto_weighted_covarSum_of_hasPathwiseQuadVarAlong`) and the full
   multidimensional space-time Föllmer–Itô expansion along vanishing-mesh partition families
   (`ProbabilityTheory.tendsto_spacetime_foellmer_ito_multidim`).

## Main declarations

* `ProbabilityTheory.IsSpaceTimeC12`, `ProbabilityTheory.isSpaceTimeC12_iff`,
  `ContDiff.isSpaceTimeC12`, `ProbabilityTheory.spaceTimeTimeDeriv`,
  `ProbabilityTheory.spaceTimeGradCoord`, `ProbabilityTheory.spaceTimeHessCoord`,
  `ProbabilityTheory.exists_isSpaceTimeC12_not_contDiff2`.
* `ProbabilityTheory.tendsto_weighted_covarSum_of_hasPathwiseQuadVarAlong`,
  `ProbabilityTheory.tendsto_spacetime_foellmer_ito_multidim`.

## References

* Bangyan Liao, Chenglei Yu, Yuchen Yang, Chuanrui Wang, Zhisheng Song, et al., *Path Integral
  Value Matching for Linear Quadratic Stochastic Optimal Control*, arXiv:2608.10777 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped Topology InnerProductSpace

/-! ### Section 1: Space-Time $C^{1,2}$ Predicate, Coordinate Partials, and Witness -/

namespace ProbabilityTheory

section SpaceTimeC12Defs

/-- Space-time $C^{1,2}$ regularity on `ℝ × EuclideanSpace ℝ (Fin d)`: `F t x` is once
differentiable in `t` with jointly continuous time derivative, and twice continuously Fréchet
differentiable in `x` with jointly continuous first and second spatial Fréchet derivatives. -/
@[expose] def IsSpaceTimeC12 {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, Differentiable ℝ (fun t ↦ F t x)) ∧
  Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ F s x) t) ∧
  (∀ t, ContDiff ℝ 2 (F t)) ∧
  Continuous (Function.uncurry fun t x ↦ fderiv ℝ (F t) x) ∧
  Continuous (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F t) y) x)

/-- Definitional equivalence for `ProbabilityTheory.IsSpaceTimeC12`. -/
@[simp, grind =]
theorem isSpaceTimeC12_iff {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSpaceTimeC12 F ↔
      (∀ x, Differentiable ℝ (fun t ↦ F t x)) ∧
      Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ F s x) t) ∧
      (∀ t, ContDiff ℝ 2 (F t)) ∧
      Continuous (Function.uncurry fun t x ↦ fderiv ℝ (F t) x) ∧
      Continuous (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F t) y) x) :=
  Iff.rfl

/-- Time partial derivative `∂_t F(t, x)` of a space-time function `F`. -/
@[expose] def spaceTimeTimeDeriv {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ F s x) t

/-- Definitional unfolding of `ProbabilityTheory.spaceTimeTimeDeriv`. -/
theorem spaceTimeTimeDeriv_def {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    spaceTimeTimeDeriv F = fun t x ↦ deriv (fun s ↦ F s x) t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.spaceTimeTimeDeriv`. -/
@[simp, grind =]
theorem spaceTimeTimeDeriv_apply {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimeTimeDeriv F t x = deriv (fun s ↦ F s x) t := rfl

/-- Coordinate spatial partial derivative `∂_{x_i} F(t, x)` along the `i`-th standard basis
vector `EuclideanSpace.single i 1`. -/
@[expose] def spaceTimeGradCoord {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (F t) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `ProbabilityTheory.spaceTimeGradCoord`. -/
theorem spaceTimeGradCoord_def {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    spaceTimeGradCoord F i = fun t x ↦ fderiv ℝ (F t) x (EuclideanSpace.single i 1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.spaceTimeGradCoord`. -/
@[simp, grind =]
theorem spaceTimeGradCoord_apply {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimeGradCoord F i t x = fderiv ℝ (F t) x (EuclideanSpace.single i 1) := rfl

/-- Second-order coordinate spatial partial derivative `∂_{x_j} ∂_{x_i} F(t, x)` along standard
basis vectors `EuclideanSpace.single i 1` and `EuclideanSpace.single j 1`. -/
@[expose] def spaceTimeHessCoord {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ (F t) y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single j 1)

/-- Definitional unfolding of `ProbabilityTheory.spaceTimeHessCoord`. -/
theorem spaceTimeHessCoord_def {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d) :
    spaceTimeHessCoord F i j = fun t x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (F t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.spaceTimeHessCoord`. -/
@[simp, grind =]
theorem spaceTimeHessCoord_apply {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimeHessCoord F i j t x =
      fderiv ℝ (fun y ↦ fderiv ℝ (F t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := rfl

/-- Under `IsSpaceTimeC12 F`, `spaceTimeHessCoord F i j t x` equals the bilinear second Fréchet
derivative evaluated at `(EuclideanSpace.single j 1, EuclideanSpace.single i 1)`. -/
theorem IsSpaceTimeC12.spaceTimeHessCoord_eq {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsSpaceTimeC12 F) (i j : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimeHessCoord F i j t x =
      fderiv ℝ (fun y ↦ fderiv ℝ (F t) y) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have hDF : Differentiable ℝ (fun y ↦ fderiv ℝ (F t) y) :=
    ((hF.2.2.1 t : ContDiff ℝ ((1 : ℕ) + 1) (F t)).fderiv_right le_rfl).differentiable
      one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hf : fderiv ℝ (fun y ↦ fderiv ℝ (F t) y (EuclideanSpace.single i 1)) x =
      ev.comp (fderiv ℝ (fun y ↦ fderiv ℝ (F t) y) x) :=
    (ev.hasFDerivAt.comp x (hDF x).hasFDerivAt).fderiv
  rw [spaceTimeHessCoord_apply, hf, ContinuousLinearMap.comp_apply]
  rfl

/-- Joint continuity of the time partial derivative under `IsSpaceTimeC12 F`. -/
theorem IsSpaceTimeC12.continuous_spaceTimeTimeDeriv {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F) :
    Continuous (Function.uncurry (spaceTimeTimeDeriv F)) :=
  hF.2.1

/-- Joint continuity of each coordinate gradient entry under `IsSpaceTimeC12 F`. -/
theorem IsSpaceTimeC12.continuous_spaceTimeGradCoord {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F) (i : Fin d) :
    Continuous (Function.uncurry (spaceTimeGradCoord F i)) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp hF.2.2.2.1

/-- Joint continuity of each coordinate Hessian entry under `IsSpaceTimeC12 F`. -/
theorem IsSpaceTimeC12.continuous_spaceTimeHessCoord {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F) (i j : Fin d) :
    Continuous (Function.uncurry (spaceTimeHessCoord F i j)) := by
  have heq : Function.uncurry (spaceTimeHessCoord F i j) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (F p.1) y) p.2
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    ext ⟨t, x⟩; exact hF.spaceTimeHessCoord_eq i j t x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single j 1)).continuous.comp hF.2.2.2.2)

/-- Joint continuity of `Function.uncurry F` under `IsSpaceTimeC12 F`. -/
theorem IsSpaceTimeC12.continuous {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsSpaceTimeC12 F) : Continuous (Function.uncurry F) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.closedBall x₀ 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ 1)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.2.1.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (t₀, x₀)
    ⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self zero_le_one⟩)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hx_cont⟩ := Metric.continuousAt_iff.mp
    ((hF.2.2.1 t₀).continuous.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  refine ⟨min (min 1 η) (ε / (2 * (M + 1))),
    lt_min (lt_min zero_lt_one hη) (div_pos hε (by positivity)), ?_⟩
  rintro ⟨t, x⟩ hdist
  have hdt : |t - t₀| < min (min 1 η) (ε / (2 * (M + 1))) :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  have hdx : dist x x₀ < min (min 1 η) (ε / (2 * (M + 1))) :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hdist)
  have hdt1 : |t - t₀| ≤ 1 := hdt.le.trans ((min_le_left (min 1 η) _).trans (min_le_left 1 η))
  have hdt_abs := abs_le.mp hdt1
  have hdx1 : dist x x₀ ≤ 1 := hdx.le.trans ((min_le_left (min 1 η) _).trans (min_le_left 1 η))
  have hdx_η : dist x x₀ < η := hdx.trans_le ((min_le_left (min 1 η) _).trans (min_le_right 1 η))
  have hdt_ε : |t - t₀| < ε / (2 * (M + 1)) := hdt.trans_le (min_le_right (min 1 η) _)
  have htime : |F t x - F t₀ x| ≤ M * |t - t₀| := by
    rcases lt_trichotomy t₀ t with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun s ↦ F s x) hlt
        (hF.1 x).continuous.continuousOn (hF.1 x).differentiableOn
      have hξ_mem : (ξ, x) ∈ K :=
        ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, Metric.mem_closedBall.mpr hdx1⟩
      have hξ_le : |deriv (fun s ↦ F s x) ξ| ≤ M := by
        simpa [Function.uncurry, Real.norm_eq_abs] using hM (ξ, x) hξ_mem
      rw [show F t x - F t₀ x = deriv (fun s ↦ F s x) ξ * (t - t₀) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')], abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      exact mul_le_mul_of_nonneg_right hξ_le (sub_nonneg.mpr hlt.le)
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun s ↦ F s x) hgt
        (hF.1 x).continuous.continuousOn (hF.1 x).differentiableOn
      have hξ_mem : (ξ, x) ∈ K :=
        ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, Metric.mem_closedBall.mpr hdx1⟩
      have hξ_le : |deriv (fun s ↦ F s x) ξ| ≤ M := by
        simpa [Function.uncurry, Real.norm_eq_abs] using hM (ξ, x) hξ_mem
      rw [show F t x - F t₀ x = -(deriv (fun s ↦ F s x) ξ * (t₀ - t)) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]; ring, abs_neg, abs_mul,
        abs_sub_comm t t₀, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      exact mul_le_mul_of_nonneg_right hξ_le (sub_nonneg.mpr hgt.le)
  have hspace : |F t₀ x - F t₀ x₀| < ε / 2 := by
    simpa [Real.dist_eq] using hx_cont hdx_η
  have htime_lt : M * |t - t₀| < ε / 2 := by
    calc M * |t - t₀| ≤ (M + 1) * |t - t₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hdt_ε (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  calc |F t x - F t₀ x₀|
      = |(F t x - F t₀ x) + (F t₀ x - F t₀ x₀)| := by ring_nf
    _ ≤ |F t x - F t₀ x| + |F t₀ x - F t₀ x₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (htime.trans htime_lt.le) hspace
    _ = ε := add_halves ε

/-- Separation witness on `d = 1`: `F t x = ∫ s in (0 : ℝ)..t, |s|` satisfies `IsSpaceTimeC12 F`
but is not jointly `ContDiff ℝ 2`. -/
theorem exists_isSpaceTimeC12_not_contDiff2 :
    ∃ F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsSpaceTimeC12 F ∧ ¬ ContDiff ℝ 2 (Function.uncurry F) := by
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ ∫ s in (0 : ℝ)..t, |s|
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, |u|) |t| t :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_abs.intervalIntegrable 0 t)
      (continuous_abs.stronglyMeasurableAtFilter _ _) continuous_abs.continuousAt
  refine ⟨F, ⟨fun _ t ↦ (hderiv t).differentiableAt, ?_, fun _ ↦ contDiff_const, ?_, ?_⟩, ?_⟩
  · have heq : (Function.uncurry fun t (x : EuclideanSpace ℝ (Fin 1)) ↦
        deriv (fun s ↦ F s x) t) = fun p ↦ |p.1| := by
      ext ⟨t, x⟩; exact (hderiv t).deriv
    rw [heq]; exact continuous_abs.comp continuous_fst
  · have heq : (Function.uncurry fun t (x : EuclideanSpace ℝ (Fin 1)) ↦
        fderiv ℝ (F t) x) = 0 := by
      ext ⟨t, x⟩ v; simp [F]
    rw [heq]; exact continuous_zero
  · have heq : (Function.uncurry fun t (x : EuclideanSpace ℝ (Fin 1)) ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (F t) y) x) = 0 := by
      ext ⟨t, x⟩ u v; simp [F]
    rw [heq]; exact continuous_zero
  · intro hC2
    have hg : ContDiff ℝ 2 (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, |s|) :=
      hC2.comp (contDiff_id.prodMk (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 1)))))
    have hd_eq : deriv (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, |s|) = abs := by
      ext t; exact (hderiv t).deriv
    have hdiff_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      rw [← hd_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0
        ((hg.fderiv_right le_rfl).differentiable one_ne_zero 0)
    have h1 : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ioi 0) 0 :=
      (hasDerivWithinAt_id 0 (Ioi 0)).congr (fun x hx ↦ abs_of_pos hx) (by simp)
    have h2 : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iio 0) 0 :=
      ((hasDerivWithinAt_id 0 (Iio 0)).neg).congr (fun x hx ↦ abs_of_neg hx) (by simp)
    have heq1 := h1.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
    have heq2 := hdiff_abs.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
    have heq3 := h2.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ))
    have heq4 := hdiff_abs.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ))
    linarith

end SpaceTimeC12Defs

end ProbabilityTheory

namespace ContDiff

open ProbabilityTheory

/-- Every jointly `C²` space-time function `F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` satisfies
`ProbabilityTheory.IsSpaceTimeC12 F`. -/
theorem isSpaceTimeC12 {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) : IsSpaceTimeC12 F := by
  let E := EuclideanSpace ℝ (Fin d)
  let G : ℝ × E → ℝ := Function.uncurry F
  have hG2 : ContDiff ℝ ((1 : ℕ) + 1) G := hF
  have hG_diff : Differentiable ℝ G := hG2.differentiable (by simp)
  let inr : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let Φ : (ℝ × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip inr
  have hf_eq (t : ℝ) (x : E) : fderiv ℝ (F t) x = Φ (fderiv ℝ G (t, x)) :=
    ((hG_diff.differentiableAt (x := (t, x))).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
  refine ⟨fun x t ↦ (hG_diff.comp (differentiable_id.prodMk (differentiable_const x))) t,
    ?_, fun t ↦ hF.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
  · have heq : (Function.uncurry fun t (x : E) ↦ deriv (fun s ↦ F s x) t) =
        fun p : ℝ × E ↦ fderiv ℝ G p ((1 : ℝ), (0 : E)) := by
      ext ⟨t, x⟩
      exact (HasFDerivAt.comp_hasDerivAt t (hG_diff.differentiableAt (x := (t, x))).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp
      (hG2.continuous_fderiv (by simp))
  · have heq : (Function.uncurry fun t (x : E) ↦ fderiv ℝ (F t) x) =
        fun p : ℝ × E ↦ Φ (fderiv ℝ G p) := by
      ext ⟨t, x⟩ v; exact DFunLike.congr_fun (hf_eq t x) v
    rw [heq]
    exact Φ.continuous.comp (hG2.continuous_fderiv (by simp))
  · have hDG1 : ContDiff ℝ 1 (fderiv ℝ G) := hG2.fderiv_right le_rfl
    have heq : (Function.uncurry fun t (x : E) ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F t) y) x) =
        fun p : ℝ × E ↦ Φ.comp ((fderiv ℝ (fderiv ℝ G) p).comp inr) := by
      ext ⟨t, x⟩ u v
      have hsub : HasFDerivAt (fun y : E ↦ fderiv ℝ G (t, y))
          ((fderiv ℝ (fderiv ℝ G) (t, x)).comp inr) x :=
        ((hDG1.differentiable one_ne_zero).differentiableAt (x := (t, x))).hasFDerivAt.comp x
          ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      have hcomp := (Φ.hasFDerivAt.comp x hsub).fderiv
      have hfun : (fun y : E ↦ fderiv ℝ (F t) y) = ⇑Φ ∘ fun y : E ↦ fderiv ℝ G (t, y) :=
        funext fun y ↦ hf_eq t y
      change ((fderiv ℝ (fun y : E ↦ fderiv ℝ (F t) y) x) u) v =
        ((Φ.comp ((fderiv ℝ (fderiv ℝ G) (t, x)).comp inr)) u) v
      rw [hfun, hcomp]
    rw [heq]
    have h1 : Continuous (fun p : ℝ × E ↦ (fderiv ℝ (fderiv ℝ G) p).comp inr) :=
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) (ℝ × E →L[ℝ] ℝ)).flip inr).continuous.comp
        (hDG1.continuous_fderiv one_ne_zero)
    exact (ContinuousLinearMap.compL ℝ E (ℝ × E →L[ℝ] ℝ) (E →L[ℝ] ℝ) Φ).continuous.comp h1

end ContDiff

/-! ### Section 2: Deterministic Space-Time Föllmer–Itô Lemma -/

namespace ProbabilityTheory

section DeterministicFoellmerIto

private lemma tendsto_leftRiemannSum_of_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) {κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k))
    (hτ_zero : ∀ k, τ k 0 = a) (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc))
      l (𝓝 (∫ s in a..b, g s)) := by
  have hint : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L : ℝ := b - a + 1
  have hL_pos : 0 < L := by linarith
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (2 * L))
    (div_pos hε (by positivity))
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hsplit : ∫ s in a..b, g s = ∑ i : Fin (N k), ∫ s in τ k i.castSucc..τ k i.succ, g s := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun j : ℕ ↦ if h : j < N k + 1 then τ k ⟨j, h⟩ else b) (n := N k)
      fun j hj ↦ hint.mono_set (by
        have hle : (if h : j < N k + 1 then τ k ⟨j, h⟩ else b) ≤
            (if h : j + 1 < N k + 1 then τ k ⟨j + 1, h⟩ else b) := by
          rw [dite_eq_left (Nat.lt_succ_of_lt hj), dite_eq_left (Nat.succ_lt_succ hj)]
          exact hτ_mono k (Fin.mk_le_mk.mpr (Nat.le_succ j))
        rw [uIcc_of_le hle, uIcc_of_le hab]
        exact Icc_subset_Icc
          (by rw [dite_eq_left (Nat.lt_succ_of_lt hj)]; exact (hmem k _).1)
          (by rw [dite_eq_left (Nat.succ_lt_succ hj)]; exact (hmem k _).2))
    have h0_eq : (if h : 0 < N k + 1 then τ k ⟨0, h⟩ else b) = a := by
      rw [dite_eq_left (Nat.zero_lt_succ (N k))]; exact hτ_zero k
    have hlast_eq : (if h : N k < N k + 1 then τ k ⟨N k, h⟩ else b) = b := by
      rw [dite_eq_left (Nat.lt_succ_self (N k))]; exact hτ_last k
    rw [h0_eq, hlast_eq] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left (Nat.lt_succ_of_lt i.isLt), dite_eq_left (Nat.succ_lt_succ i.isLt)]
    rfl
  rw [Real.dist_eq, hsplit, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (N k), (g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) -
          ∫ s in τ k i.castSucc..τ k i.succ, g s)|
      ≤ ∑ i : Fin (N k), |g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) -
          ∫ s in τ k i.castSucc..τ k i.succ, g s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (N k), (ε / (2 * L)) * (τ k i.succ - τ k i.castSucc) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : τ k i.castSucc ≤ τ k i.succ := hτ_mono k (Fin.castSucc_le_succ i)
        have hint_i : IntervalIntegrable g volume (τ k i.castSucc) (τ k i.succ) :=
          hint.mono_set (by
            rw [uIcc_of_le hle, uIcc_of_le hab]
            exact Icc_subset_Icc (hmem k i.castSucc).1 (hmem k i.succ).2)
        have hconst : g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) =
            ∫ _ in τ k i.castSucc..τ k i.succ, g (τ k i.castSucc) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        have hc_int : IntervalIntegrable (fun _ ↦ g (τ k i.castSucc)) volume
            (τ k i.castSucc) (τ k i.succ) := intervalIntegrable_const
        have hsub_int : ∫ s in τ k i.castSucc..τ k i.succ, (g (τ k i.castSucc) - g s) =
            (∫ _ in τ k i.castSucc..τ k i.succ, g (τ k i.castSucc)) -
            (∫ s in τ k i.castSucc..τ k i.succ, g s) :=
          intervalIntegral.integral_sub hc_int hint_i
        rw [hconst, ← hsub_int, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hle)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ ?_)
        rw [uIoc_of_le hle] at hs
        have hs_mem : s ∈ Icc a b := ⟨(hmem k i.castSucc).1.trans hs.1.le,
          hs.2.trans (hmem k i.succ).2⟩
        have hdist : dist (τ k i.castSucc) s ≤ η := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
          exact ((sub_le_sub_right hs.2 _).trans (hmesh k i)).trans hk.le
        simpa [Real.norm_eq_abs, Real.dist_eq] using hosc _ (hmem k i.castSucc) s hs_mem hdist
    _ = (ε / (2 * L)) * (b - a) := by
        rw [← Finset.mul_sum, Fin.sum_univ_succ_sub_castSucc, hτ_last k, hτ_zero k]
    _ ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity)
    _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε

private lemma second_order_lagrange_unit {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      g 1 - g 0 - deriv g 0 - (1 / 2) * deriv (deriv g) 0 =
        (1 / 2) * (deriv (deriv g) θ - deriv (deriv g) 0) := by
  obtain ⟨θ, hθ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one' ℝ)
    (hg.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) g (uIcc (0 : ℝ) 1))
  have htaylor : taylorWithinEval g 1 (uIcc (0 : ℝ) 1) 0 1 = g 0 + deriv g 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      pow_one, iteratedDerivWithin_one, smul_eq_mul, sub_zero]
    rw [Set.uIcc_of_le zero_le_one,
      ((hg.differentiable two_ne_zero) 0).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
  rw [htaylor] at hrem
  change g 1 - (g 0 + deriv g 0) =
    iteratedDeriv 2 g θ * (1 - 0) ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
  rw [uIoo_of_lt zero_lt_one] at hθ
  exact ⟨θ, hθ, by linarith⟩

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma exists_pos_spacetime_multidim_taylor_bound {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {a b R ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → t' - t ≤ δ →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ x' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖x' - x‖ ≤ δ →
      |F t' x' - F t x - spaceTimeTimeDeriv F t x * (t' - t) -
        ∑ i : Fin d, spaceTimeGradCoord F i t x * (x' i - x i) -
        (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j))| ≤
        ε * ((t' - t) + ‖x' - x‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set (ℝ × E) := Icc a b ×ˢ Metric.closedBall (0 : E) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
  let ε' : ℝ := ε / ((d : ℝ) + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hosc₁⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hF.continuous_spaceTimeTimeDeriv.continuousOn) ε' hε'
  have hex_hess : ∃ δ₂ > 0, ∀ (i j : Fin d), ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ δ₂ →
      |spaceTimeHessCoord F i j p.1 p.2 - spaceTimeHessCoord F i j q.1 q.2| ≤ ε' := by
    have hpair : ∀ ij : Fin d × Fin d, ∃ δ > 0, ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ δ →
        |spaceTimeHessCoord F ij.1 ij.2 p.1 p.2 -
          spaceTimeHessCoord F ij.1 ij.2 q.1 q.2| ≤ ε' := fun ij ↦
      Metric.uniformContinuousOn_iff_le.mp
        (hK.uniformContinuousOn_of_continuous
          (hF.continuous_spaceTimeHessCoord ij.1 ij.2).continuousOn) ε' hε'
    choose δ_ij hδ_ij_pos hosc_ij using hpair
    refine ⟨Finset.univ.fold min 1 δ_ij, ?_, fun i j p hp q hq hdist ↦ ?_⟩
    · have hlt : ∀ S : Finset (Fin d × Fin d), 0 < S.fold min 1 δ_ij := fun S ↦ by
        classical
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.fold_insert ha]; exact lt_min (hδ_ij_pos a) ih
      exact hlt Finset.univ
    · have hle : Finset.univ.fold min 1 δ_ij ≤ δ_ij (i, j) := by
        have hle_mem : ∀ S : Finset (Fin d × Fin d), ∀ x ∈ S, S.fold min 1 δ_ij ≤ δ_ij x := by
          classical
          intro S; induction S using Finset.induction with
          | empty => intro _ hx; exact absurd hx (Finset.notMem_empty _)
          | insert a s ha ih =>
            intro x hx; rw [Finset.fold_insert ha]
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih x hx')
        exact hle_mem Finset.univ (i, j) (Finset.mem_univ _)
      exact hosc_ij (i, j) p hp q hq (hdist.trans hle)
  obtain ⟨δ₂, hδ₂, hosc₂⟩ := hex_hess
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht t' ht' htt' hdt x hx x' hx' hdx ↦ ?_⟩
  have htime : |F t' x' - F t x' - spaceTimeTimeDeriv F t x * (t' - t)| ≤ ε' * (t' - t) := by
    rcases eq_or_lt_of_le htt' with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun s ↦ F s x') hlt
        (hF.1 x').continuous.continuousOn (hF.1 x').differentiableOn
      have hξ_mem : (ξ, x') ∈ K := ⟨⟨ht.1.trans hξ.1.le, hξ.2.le.trans ht'.2⟩, hx'⟩
      have hdist : dist (ξ, x') (t, x) ≤ δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1), dist_eq_norm]
        exact max_le ((sub_le_sub_right hξ.2.le t).trans (hdt.trans (min_le_left _ _)))
          (hdx.trans (min_le_left _ _))
      have ho := hosc₁ (ξ, x') hξ_mem (t, x) ⟨ht, hx⟩ hdist
      rw [Real.dist_eq] at ho
      rw [show F t' x' - F t x' = spaceTimeTimeDeriv F ξ x' * (t' - t) by
        rw [spaceTimeTimeDeriv_apply, hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
        ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr htt')]
      exact mul_le_mul_of_nonneg_right ho (sub_nonneg.mpr htt')
  have hspace : |F t x' - F t x - ∑ i : Fin d, spaceTimeGradCoord F i t x * (x' i - x i) -
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j))| ≤
      (1 / 2) * ε' * (d : ℝ) * ‖x' - x‖ ^ 2 := by
    let v : EuclideanSpace ℝ (Fin d) := x' - x
    let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ x + u • v
    let g : ℝ → ℝ := (F t) ∘ φ
    have hFt : ContDiff ℝ ((1 : ℕ) + 1) (F t) := hF.2.2.1 t
    have hg : ContDiff ℝ 2 g :=
      hFt.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hφ (u : ℝ) : HasDerivAt φ v u := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simpa only [φ, one_smul, id_eq] using
        (((hasDerivAt_id u).smul_const v).const_add x).tendsto_slope_zero
    have hdg (u : ℝ) : deriv g u = fderiv ℝ (F t) (φ u) v :=
      (HasFDerivAt.comp_hasDerivAt u
        ((hFt.differentiable (by simp)).differentiableAt (x := φ u)).hasFDerivAt
        (hφ u)).deriv
    let DF : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      fun y ↦ fderiv ℝ (F t) y
    have hDF : ContDiff ℝ 1 DF := hFt.fderiv_right le_rfl
    have hddg (u : ℝ) : deriv (deriv g) u = fderiv ℝ DF (φ u) v v := by
      have hsub : HasDerivAt (DF ∘ φ) (fderiv ℝ DF (φ u) v) u :=
        HasFDerivAt.comp_hasDerivAt u
          ((hDF.differentiable one_ne_zero).differentiableAt (x := φ u)).hasFDerivAt (hφ u)
      have hev := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt u hsub
      have hfun : deriv g = fun s ↦ (ContinuousLinearMap.apply ℝ ℝ v) ((DF ∘ φ) s) :=
        funext hdg
      rw [hfun]
      exact hev.deriv
    have hv_exp : v = ∑ i : Fin d, (x' i - x i) • EuclideanSpace.single i (1 : ℝ) :=
      euclideanSpace_eq_sum_single v
    have hdg0 : deriv g 0 = ∑ i : Fin d, spaceTimeGradCoord F i t x * (x' i - x i) := by
      rw [hdg 0]
      simp only [φ, zero_smul, add_zero]
      conv_lhs => rw [hv_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm, spaceTimeGradCoord_apply]
    have hddg_eq (u : ℝ) : deriv (deriv g) u = ∑ i : Fin d, ∑ j : Fin d,
        spaceTimeHessCoord F i j t (φ u) * ((x' i - x i) * (x' j - x j)) := by
      rw [hddg u]
      have h1 : (fderiv ℝ DF (φ u)) v =
          ∑ i : Fin d, (x' i - x i) • (fderiv ℝ DF (φ u)) (EuclideanSpace.single i (1 : ℝ)) := by
        conv_lhs => rw [hv_exp]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      have h_inner (i : Fin d) :
          ((x' i - x i) • (fderiv ℝ DF (φ u)) (EuclideanSpace.single i (1 : ℝ))) v =
            ∑ j : Fin d, spaceTimeHessCoord F j i t (φ u) * ((x' i - x i) * (x' j - x j)) := by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        conv_lhs => rw [hv_exp]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        change (x' i - x i) * ((x' j - x j) *
          (fderiv ℝ (fun y ↦ fderiv ℝ (F t) y) (φ u) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))) =
          spaceTimeHessCoord F j i t (φ u) * ((x' i - x i) * (x' j - x j))
        rw [← hF.spaceTimeHessCoord_eq j i t (φ u)]
        ring
      rw [h1, FunLike.coe_sum, Finset.sum_apply]
      simp_rw [h_inner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    obtain ⟨θ, hθ, hrem⟩ := second_order_lagrange_unit hg
    have hg1 : g 1 = F t x' := by simp [g, φ, v]
    have hg0 : g 0 = F t x := by simp [g, φ]
    have hφ0 : φ 0 = x := by simp [φ]
    rw [hg1, hg0, hdg0, hddg_eq 0, hddg_eq θ, hφ0] at hrem
    have hφ_mem : (t, φ θ) ∈ K := by
      refine ⟨ht, ?_⟩
      have hconv : φ θ = (1 - θ) • x + θ • x' := by
        simp only [φ, v, smul_sub, sub_smul, one_smul]; abel
      rw [hconv]
      exact (convex_closedBall (0 : E) R) hx hx' (sub_nonneg.mpr hθ.2.le) hθ.1.le (by ring)
    have hdist : dist (t, φ θ) (t, x) ≤ δ₂ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, show φ θ - x = θ • v by simp [φ]]
      refine max_le hδ₂.le ?_
      rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2.le).trans (hdx.trans (min_le_right _ _))
    have hhess_le (i j : Fin d) :
        |spaceTimeHessCoord F i j t (φ θ) - spaceTimeHessCoord F i j t x| ≤ ε' := by
      simpa [Real.dist_eq] using hosc₂ i j (t, φ θ) hφ_mem (t, x) ⟨ht, hx⟩ hdist
    have hamgm (i j : Fin d) :
        |(x' i - x i) * (x' j - x j)| ≤ (1 / 2) * ((x' i - x i) ^ 2 + (x' j - x j) ^ 2) := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x' i - x i| - |x' j - x j|),
        sq_abs (x' i - x i), sq_abs (x' j - x j)]
    have hnorm_sq : ∑ i : Fin d, (x' i - x i) ^ 2 = ‖x' - x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    have hsub_ij (i : Fin d) :
        (∑ j : Fin d, spaceTimeHessCoord F i j t (φ θ) * ((x' i - x i) * (x' j - x j)) -
         ∑ j : Fin d, spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j))) =
        ∑ j : Fin d, (spaceTimeHessCoord F i j t (φ θ) - spaceTimeHessCoord F i j t x) *
          ((x' i - x i) * (x' j - x j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
    rw [hrem, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.sum_sub_distrib]
    calc (1 / 2) * |∑ i : Fin d, (∑ j : Fin d,
            spaceTimeHessCoord F i j t (φ θ) * ((x' i - x i) * (x' j - x j)) -
            ∑ j : Fin d, spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j)))|
        ≤ (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
            |(spaceTimeHessCoord F i j t (φ θ) - spaceTimeHessCoord F i j t x) *
              ((x' i - x i) * (x' j - x j))| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (by norm_num)
          rw [hsub_ij i]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
            ε' * ((1 / 2) * ((x' i - x i) ^ 2 + (x' j - x j) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
          rw [abs_mul]
          exact mul_le_mul (hhess_le i j) (hamgm i j) (abs_nonneg _) hε'.le
      _ = (1 / 2) * ε' * (d : ℝ) * ‖x' - x‖ ^ 2 := by
          have h1 (i : Fin d) :
              ∑ j : Fin d, ((x' i - x i) ^ 2 + (x' j - x j) ^ 2) =
                (d : ℝ) * (x' i - x i) ^ 2 + ‖x' - x‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, hnorm_sq]
          have hpair_sum : ∑ i : Fin d, ∑ j : Fin d, ((x' i - x i) ^ 2 + (x' j - x j) ^ 2) =
              2 * (d : ℝ) * ‖x' - x‖ ^ 2 := by
            simp_rw [h1]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_sq, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hfac : ∑ i : Fin d, ∑ j : Fin d,
              ε' * ((1 / 2) * ((x' i - x i) ^ 2 + (x' j - x j) ^ 2)) =
              (ε' * (1 / 2)) * ∑ i : Fin d, ∑ j : Fin d,
                ((x' i - x i) ^ 2 + (x' j - x j) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hfac, hpair_sum]
          ring
  have hsplit : F t' x' - F t x - spaceTimeTimeDeriv F t x * (t' - t) -
      ∑ i : Fin d, spaceTimeGradCoord F i t x * (x' i - x i) -
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j)) =
      (F t' x' - F t x' - spaceTimeTimeDeriv F t x * (t' - t)) +
      (F t x' - F t x - ∑ i : Fin d, spaceTimeGradCoord F i t x * (x' i - x i) -
        (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j))) := by
    ring
  rw [hsplit]
  have hprod_nn : 0 ≤ ε' * (d : ℝ) * ‖x' - x‖ ^ 2 := by positivity
  have hd_le : (1 / 2 : ℝ) * ε' * (d : ℝ) * ‖x' - x‖ ^ 2 ≤ ε' * (d : ℝ) * ‖x' - x‖ ^ 2 := by
    nlinarith
  have hle1 : ε' * (t' - t) ≤ ε' * ((d : ℝ) + 1) * (t' - t) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sub_nonneg.mpr htt')
        (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])) hε'.le
  have hle2 : ε' * ((d : ℝ) * ‖x' - x‖ ^ 2) ≤ ε' * ((d : ℝ) + 1) * ‖x' - x‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hε'.le
  have hε'_eq : ε' * ((d : ℝ) + 1) = ε := by dsimp [ε']; field_simp
  calc |F t' x' - F t x' - spaceTimeTimeDeriv F t x * (t' - t) +
          (F t x' - F t x - ∑ i : Fin d, spaceTimeGradCoord F i t x * (x' i - x i) -
            1 / 2 * ∑ i : Fin d, ∑ j : Fin d,
              spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j)))|
      ≤ |F t' x' - F t x' - spaceTimeTimeDeriv F t x * (t' - t)| +
          |F t x' - F t x - ∑ i : Fin d, spaceTimeGradCoord F i t x * (x' i - x i) -
            1 / 2 * ∑ i : Fin d, ∑ j : Fin d,
              spaceTimeHessCoord F i j t x * ((x' i - x i) * (x' j - x j))| := abs_add_le _ _
    _ ≤ ε' * (t' - t) + (1 / 2) * ε' * (d : ℝ) * ‖x' - x‖ ^ 2 := add_le_add htime hspace
    _ ≤ ε' * (t' - t) + ε' * (d : ℝ) * ‖x' - x‖ ^ 2 := add_le_add_right hd_le (ε' * (t' - t))
    _ = ε' * (t' - t) + ε' * ((d : ℝ) * ‖x' - x‖ ^ 2) := by ring
    _ ≤ ε' * ((d : ℝ) + 1) * (t' - t) + ε' * ((d : ℝ) + 1) * ‖x' - x‖ ^ 2 := add_le_add hle1 hle2
    _ = ε' * ((d : ℝ) + 1) * ((t' - t) + ‖x' - x‖ ^ 2) := by ring
    _ = ε * ((t' - t) + ‖x' - x‖ ^ 2) := by rw [hε'_eq]

/-- Polarization of `HasPathwiseQuadVarAlong` for weighted cross-variation sums. -/
theorem tendsto_weighted_covarSum_of_hasPathwiseQuadVarAlong
    {X Y : ℝ → ℝ} {Vp Vm : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hp : HasPathwiseQuadVarAlong (X + Y) Vp a b l τ)
    (hm : HasPathwiseQuadVarAlong (X - Y) Vm a b l τ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
        ((X (τ k i.succ) - X (τ k i.castSucc)) * (Y (τ k i.succ) - Y (τ k i.castSucc))))
      l (𝓝 ((1 / 4) * ((∫ s in Ioc a b, h s ∂Vp.measure) -
        (∫ s in Ioc a b, h s ∂Vm.measure)))) := by
  have hsum : Tendsto (fun k ↦ (1 / 4) *
      ((∑ i : Fin (N k), h (τ k i.castSucc) *
          ((X + Y) (τ k i.succ) - (X + Y) (τ k i.castSucc)) ^ 2) -
       (∑ i : Fin (N k), h (τ k i.castSucc) *
          ((X - Y) (τ k i.succ) - (X - Y) (τ k i.castSucc)) ^ 2))) l
      (𝓝 ((1 / 4) * ((∫ s in Ioc a b, h s ∂Vp.measure) -
        (∫ s in Ioc a b, h s ∂Vm.measure)))) :=
    (((hasPathwiseQuadVarAlong_iff.mp hp).2.2.2.2 h hh).sub
      ((hasPathwiseQuadVarAlong_iff.mp hm).2.2.2.2 h hh)).const_mul (1 / 4)
  refine hsum.congr fun k ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **Deterministic multidimensional space-time $C^{1,2}$ Föllmer–Itô lemma**: for any
`F` satisfying `IsSpaceTimeC12 F`, any continuous path `X : ℝ → EuclideanSpace ℝ (Fin d)` on
`[a, b]`, and any vanishing-mesh partition family `τ` along which the coordinate sums and
differences `X · i ± X · j` have pathwise quadratic variations `Vplus i j` and `Vminus i j`,
the spatial Riemann–Itô sums converge along `l` to the Föllmer–Itô decomposition. -/
theorem tendsto_spacetime_foellmer_ito_multidim {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a ≤ b)
    (hX_cont : ContinuousOn X (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    {Vplus Vminus : Fin d → Fin d → StieltjesFunction ℝ}
    (hplus : ∀ i j, HasPathwiseQuadVarAlong (fun t ↦ X t i + X t j) (Vplus i j) a b l τ)
    (hminus : ∀ i j, HasPathwiseQuadVarAlong (fun t ↦ X t i - X t j) (Vminus i j) a b l τ) :
    Tendsto (fun k ↦ ∑ r : Fin (N k), ∑ i : Fin d,
        spaceTimeGradCoord F i (τ k r.castSucc) (X (τ k r.castSucc)) *
          (X (τ k r.succ) i - X (τ k r.castSucc) i)) l
      (𝓝 (F b (X b) - F a (X a) -
        (∫ s in a..b, spaceTimeTimeDeriv F s (X s)) -
        (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          (1 / 4) * ((∫ s in Ioc a b, spaceTimeHessCoord F i j s (X s) ∂(Vplus i j).measure) -
            (∫ s in Ioc a b, spaceTimeHessCoord F i j s (X s) ∂(Vminus i j).measure)))) := by
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  have hX_ball (s : ℝ) (hs : s ∈ Icc a b) :
      X s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR s hs)
  have ht_cont : ContinuousOn (fun s ↦ spaceTimeTimeDeriv F s (X s)) (Icc a b) :=
    hF.continuous_spaceTimeTimeDeriv.comp_continuousOn (continuous_id.continuousOn.prodMk hX_cont)
  have ht_riem := tendsto_leftRiemannSum_of_continuousOn hab ht_cont
    hτ_mono hτ_zero hτ_last hmesh hδ
  have hhess_lim (i j : Fin d) :
      Tendsto (fun k ↦ ∑ r : Fin (N k),
          spaceTimeHessCoord F i j (τ k r.castSucc) (X (τ k r.castSucc)) *
            ((X (τ k r.succ) i - X (τ k r.castSucc) i) *
             (X (τ k r.succ) j - X (τ k r.castSucc) j))) l
        (𝓝 ((1 / 4) *
          ((∫ s in Ioc a b, spaceTimeHessCoord F i j s (X s) ∂(Vplus i j).measure) -
           (∫ s in Ioc a b, spaceTimeHessCoord F i j s (X s) ∂(Vminus i j).measure)))) :=
    tendsto_weighted_covarSum_of_hasPathwiseQuadVarAlong (hplus i j) (hminus i j)
      ((hF.continuous_spaceTimeHessCoord i j).comp_continuousOn
        (continuous_id.continuousOn.prodMk hX_cont))
  have hhess_sum :
      Tendsto (fun k ↦ ∑ r : Fin (N k), ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F i j (τ k r.castSucc) (X (τ k r.castSucc)) *
            ((X (τ k r.succ) i - X (τ k r.castSucc) i) *
             (X (τ k r.succ) j - X (τ k r.castSucc) j))) l
        (𝓝 (∑ i : Fin d, ∑ j : Fin d, (1 / 4) *
          ((∫ s in Ioc a b, spaceTimeHessCoord F i j s (X s) ∂(Vplus i j).measure) -
           (∫ s in Ioc a b, spaceTimeHessCoord F i j s (X s) ∂(Vminus i j).measure)))) := by
    have h1 := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hhess_lim i j
    refine h1.congr fun k ↦ ?_
    have h2 (i : Fin d) :
        (∑ j : Fin d, ∑ r : Fin (N k),
          spaceTimeHessCoord F i j (τ k r.castSucc) (X (τ k r.castSucc)) *
            ((X (τ k r.succ) i - X (τ k r.castSucc) i) *
             (X (τ k r.succ) j - X (τ k r.castSucc) j))) =
        ∑ r : Fin (N k), ∑ j : Fin d,
          spaceTimeHessCoord F i j (τ k r.castSucc) (X (τ k r.castSucc)) *
            ((X (τ k r.succ) i - X (τ k r.castSucc) i) *
             (X (τ k r.succ) j - X (τ k r.castSucc) j)) := Finset.sum_comm
    simp_rw [h2]
    exact Finset.sum_comm
  let Q : ℝ := ∑ i : Fin d, (1 / 4) *
    ((Vplus i i b - Vplus i i a) - (Vminus i i b - Vminus i i a))
  have htot_norm :
      Tendsto (fun k ↦ ∑ r : Fin (N k), ‖X (τ k r.succ) - X (τ k r.castSucc)‖ ^ 2) l (𝓝 Q) := by
    have hcoord (i : Fin d) :
        Tendsto (fun k ↦ ∑ r : Fin (N k),
            (X (τ k r.succ) i - X (τ k r.castSucc) i) ^ 2) l
          (𝓝 ((1 / 4) * ((Vplus i i b - Vplus i i a) - (Vminus i i b - Vminus i i a)))) := by
      have h1 := ((hplus i i).tendsto_covariationSum_self hab).sub
        ((hminus i i).tendsto_covariationSum_self hab) |>.const_mul (1 / 4)
      refine h1.congr fun k ↦ ?_
      rw [covariationSum_self, covariationSum_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
    refine hsum.congr fun k ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  let rem (k : κ) : ℝ := ∑ r : Fin (N k),
    (F (τ k r.succ) (X (τ k r.succ)) - F (τ k r.castSucc) (X (τ k r.castSucc)) -
      spaceTimeTimeDeriv F (τ k r.castSucc) (X (τ k r.castSucc)) *
        (τ k r.succ - τ k r.castSucc) -
      ∑ i : Fin d, spaceTimeGradCoord F i (τ k r.castSucc) (X (τ k r.castSucc)) *
        (X (τ k r.succ) i - X (τ k r.castSucc) i) -
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        spaceTimeHessCoord F i j (τ k r.castSucc) (X (τ k r.castSucc)) *
          ((X (τ k r.succ) i - X (τ k r.castSucc) i) *
           (X (τ k r.succ) j - X (τ k r.castSucc) j)))
  have hrem_zero : Tendsto rem l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let L : ℝ := (b - a) + |Q| + 1
    have hL_pos : 0 < L := by positivity
    obtain ⟨η_F, hη_F, hbound⟩ := exists_pos_spacetime_multidim_taylor_bound hF
      (a := a) (b := b) (R := R) (div_pos hε (by positivity : (0 : ℝ) < 2 * L))
    obtain ⟨η_X, hη_X, hosc_X⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont) η_F hη_F
    filter_upwards [hδ.eventually (Iio_mem_nhds (lt_min hη_F hη_X)),
      htot_norm.eventually (Iio_mem_nhds (lt_add_one Q))] with k hk htot_k
    have hk_F : δ k ≤ η_F := hk.le.trans (min_le_left _ _)
    have hk_X : δ k ≤ η_X := hk.le.trans (min_le_right _ _)
    rw [Real.dist_eq, sub_zero]
    calc |rem k|
        ≤ ∑ r : Fin (N k), (ε / (2 * L)) * ((τ k r.succ - τ k r.castSucc) +
            ‖X (τ k r.succ) - X (τ k r.castSucc)‖ ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          have hdt_nn : 0 ≤ τ k r.succ - τ k r.castSucc :=
            sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ r))
          have hdist_t : dist (τ k r.succ) (τ k r.castSucc) ≤ η_X := by
            rw [Real.dist_eq, abs_of_nonneg hdt_nn]
            exact (hmesh k r).trans hk_X
          exact hbound _ (hmem k r.castSucc) _ (hmem k r.succ)
            (hτ_mono k (Fin.castSucc_le_succ r)) ((hmesh k r).trans hk_F)
            _ (hX_ball _ (hmem k r.castSucc)) _ (hX_ball _ (hmem k r.succ))
            (by simpa [dist_eq_norm] using hosc_X _ (hmem k r.succ) _ (hmem k r.castSucc) hdist_t)
      _ = (ε / (2 * L)) * ((b - a) + ∑ r : Fin (N k),
            ‖X (τ k r.succ) - X (τ k r.castSucc)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Fin.sum_univ_succ_sub_castSucc,
            hτ_last k, hτ_zero k]
      _ ≤ (ε / (2 * L)) * L :=
          mul_le_mul_of_nonneg_left (by dsimp [L]; linarith [le_abs_self Q]) (by positivity)
      _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
  have htel (k : κ) :
      (∑ r : Fin (N k), ∑ i : Fin d,
        spaceTimeGradCoord F i (τ k r.castSucc) (X (τ k r.castSucc)) *
          (X (τ k r.succ) i - X (τ k r.castSucc) i)) =
      F b (X b) - F a (X a) -
        (∑ r : Fin (N k),
          spaceTimeTimeDeriv F (τ k r.castSucc) (X (τ k r.castSucc)) *
            (τ k r.succ - τ k r.castSucc)) -
        (1 / 2) * (∑ r : Fin (N k), ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F i j (τ k r.castSucc) (X (τ k r.castSucc)) *
            ((X (τ k r.succ) i - X (τ k r.castSucc) i) *
             (X (τ k r.succ) j - X (τ k r.castSucc) j))) - rem k := by
    have hsum_F : ∑ r : Fin (N k),
        (F (τ k r.succ) (X (τ k r.succ)) - F (τ k r.castSucc) (X (τ k r.castSucc))) =
        F b (X b) - F a (X a) := by
      simpa only [hτ_last k, hτ_zero k] using
        Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ F (τ k j) (X (τ k j)))
    rw [← hsum_F]
    dsimp only [rem]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfn : (fun k ↦ ∑ r : Fin (N k), ∑ i : Fin d,
      spaceTimeGradCoord F i (τ k r.castSucc) (X (τ k r.castSucc)) *
        (X (τ k r.succ) i - X (τ k r.castSucc) i)) =
      fun k ↦ F b (X b) - F a (X a) -
        (∑ r : Fin (N k),
          spaceTimeTimeDeriv F (τ k r.castSucc) (X (τ k r.castSucc)) *
            (τ k r.succ - τ k r.castSucc)) -
        (1 / 2) * (∑ r : Fin (N k), ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F i j (τ k r.castSucc) (X (τ k r.castSucc)) *
            ((X (τ k r.succ) i - X (τ k r.castSucc) i) *
             (X (τ k r.succ) j - X (τ k r.castSucc) j))) - rem k :=
    funext htel
  rw [hfn]
  have hcomb := ((tendsto_const_nhds (x := F b (X b) - F a (X a))).sub ht_riem).sub
    (hhess_sum.const_mul (1 / 2)) |>.sub hrem_zero
  rw [sub_zero] at hcomb
  exact hcomb

end DeterministicFoellmerIto

end ProbabilityTheory

end
