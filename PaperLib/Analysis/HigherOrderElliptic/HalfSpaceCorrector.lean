/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceHardy
public import PaperLib.Analysis.HigherOrderElliptic.PoissonKernel
public import PaperLib.Analysis.HigherOrderElliptic.WholeSpaceMihlin

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Half-Space Poisson Boundary Corrector: Smoothness, PDE, and Boundary Traces

Given a strongly elliptic constant-coefficient operator `L_0` of order `2m` (`m ≥ 1`) on
`ℝ^{d+1}` and `μ > 0`, this module constructs `poissonCorrector hm hc μ v` for Schwartz
`v ∈ 𝓢(ℝ^{d+1}, ℂ)`. On `halfSpaceOpen d = {y | 0 < y_d}`, it is `C^∞` with coordinate
derivatives given under the tangential Fourier integral, solves `(L_0 + μ^{2m} I) K_μ v = 0`,
and matches the Dirichlet boundary traces `∂^α (v - K_μ v)(y', t) → 0` (`|α| < m`, `t → 0⁺`).

## Main declarations

* `sliceSchwartz`, `coordMultiDerivSchwartz`, `fourier_sliceSchwartz_zero_eq_integral`.
* `poissonIntegral`, `continuousOn_poissonIntegral_nonneg`, `poissonCorrector`.
* `contDiffOn_poissonCorrector`, `coordMultiDeriv_poissonCorrector_eq`,
  `poissonCorrector_ode_zero`, `tendsto_coordMultiDeriv_sub_poissonCorrector`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform NNReal Real SchwartzMap Topology

/-! ### 1. Schwartz Slice and Coordinate Multi-Derivative Operators -/

section SchwartzOps

private lemma antilipschitzWith_appendCoord (d : ℕ) (s : ℝ) :
    AntilipschitzWith 1 (fun y' : EuclideanSpace ℝ (Fin d) ↦ appendCoord y' s) := by
  intro y₁ y₂
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : appendCoord y₁ s - appendCoord y₂ s = appendCoord (y₁ - y₂) 0 := by
    ext k; refine Fin.lastCases (by simp [appendCoord_last])
      (fun i ↦ by simp [appendCoord_castSucc]) k
  rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_appendCoord]
  nlinarith

private lemma hasTemperateGrowth_appendCoord (d : ℕ) (s : ℝ) :
    Function.HasTemperateGrowth (fun y' : EuclideanSpace ℝ (Fin d) ↦ appendCoord y' s) := by
  have heq : (fun y' : EuclideanSpace ℝ (Fin d) ↦ appendCoord y' s) =
      fun y' ↦ appendCoordCLE d (y', 0) + appendCoordCLE d (0, s) := funext fun y' ↦ by
    ext k; refine Fin.lastCases (by simp [appendCoord_last])
      (fun i ↦ by simp [appendCoord_castSucc]) k
  rw [heq]
  have hlin : Function.HasTemperateGrowth
      (fun y' : EuclideanSpace ℝ (Fin d) ↦ appendCoordCLE d (y', 0)) :=
    ((appendCoordCLE d).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)).hasTemperateGrowth
  exact hlin.add (Function.HasTemperateGrowth.const _)

/-- Restricting a Schwartz function on `ℝ^{d+1}` to the horizontal slice `{y_d = s}`. -/
def sliceSchwartz (d : ℕ) (s : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_appendCoord d s)
    (antilipschitzWith_appendCoord d s)

@[simp]
theorem sliceSchwartz_apply (d : ℕ) (s : ℝ) (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (y' : EuclideanSpace ℝ (Fin d)) :
    sliceSchwartz d s v y' = v (appendCoord y' s) := by
  change (SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_appendCoord d s)
    (antilipschitzWith_appendCoord d s) v) y' = _
  rw [SchwartzMap.compCLMOfAntilipschitz_apply]; rfl

private def coordListDerivSchwartz {N : ℕ} :
    List (Fin N) → 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin N), ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | j :: js =>
    (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin N), ℂ)
      (EuclideanSpace.single j (1 : ℝ))).comp (coordListDerivSchwartz js)

private lemma coordListDerivSchwartz_apply {N : ℕ} (l : List (Fin N))
    (v : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (x : EuclideanSpace ℝ (Fin N)) :
    coordListDerivSchwartz l v x = TauCeti.coordinateDeriv l (v : _ → ℂ) x := by
  induction l generalizing x with
  | nil => simp [coordListDerivSchwartz, TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    simp only [coordListDerivSchwartz, ContinuousLinearMap.comp_apply,
      TauCeti.coordinateDeriv_cons]
    have hfun : (coordListDerivSchwartz js v : EuclideanSpace ℝ (Fin N) → ℂ) =
        TauCeti.coordinateDeriv js (v : _ → ℂ) := funext ih
    rw [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun]

/-- Coordinate multi-derivative `∂^α` as a continuous linear operator on `𝓢(ℝ^N, ℂ)`. -/
def coordMultiDerivSchwartz {N : ℕ} (α : MultiIndex N) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
  coordListDerivSchwartz (multiIndexCoordList α)

@[simp]
theorem coordMultiDerivSchwartz_apply {N : ℕ} (α : MultiIndex N)
    (v : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (x : EuclideanSpace ℝ (Fin N)) :
    coordMultiDerivSchwartz α v x = coordMultiDeriv α (v : _ → ℂ) x := by
  rw [coordMultiDeriv_def]; exact coordListDerivSchwartz_apply (multiIndexCoordList α) v x

private lemma fourier_coordListDerivSchwartz {N : ℕ} (l : List (Fin N))
    (v : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (ξ : EuclideanSpace ℝ (Fin N)) :
    𝓕 (coordListDerivSchwartz l v) ξ =
      (l.map fun i ↦ (2 * Real.pi * Complex.I) * (ξ i : ℂ)).prod * 𝓕 v ξ := by
  induction l with
  | nil => simp [coordListDerivSchwartz]
  | cons j js ih =>
    simp only [coordListDerivSchwartz, ContinuousLinearMap.comp_apply,
      LineDeriv.lineDerivOpCLM_apply]
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    have htg_in : Function.HasTemperateGrowth
        (fun x : EuclideanSpace ℝ (Fin N) ↦ inner ℝ x (EuclideanSpace.single j (1 : ℝ))) :=
      ((innerSL ℝ).flip (EuclideanSpace.single j (1 : ℝ))).hasTemperateGrowth
    rw [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg_in]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, Complex.real_smul, ih,
      List.map_cons, List.prod_cons]
    ring

/-- Fourier symbol identity for `coordMultiDerivSchwartz α`:
`𝓕 (∂^α v)(ξ) = (2π i)^{|α|} ξ^α 𝓕 v(ξ)`. -/
theorem fourier_coordMultiDerivSchwartz_apply {N : ℕ} (α : MultiIndex N)
    (v : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (ξ : EuclideanSpace ℝ (Fin N)) :
    𝓕 (coordMultiDerivSchwartz α v) ξ = coordFourierMonomial α ξ * 𝓕 v ξ := by
  rw [coordMultiDerivSchwartz, fourier_coordListDerivSchwartz]
  congr 1
  have hflat : ∀ l : List (Fin N),
      ((l.flatMap fun i ↦ List.replicate (α i) i).map
        fun i ↦ (2 * Real.pi * Complex.I) * (ξ i : ℂ)).prod =
      (2 * Real.pi * Complex.I) ^ (l.map α).sum * (l.map fun i ↦ (ξ i : ℂ) ^ (α i)).prod := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, mul_pow, ih, List.map_cons, List.sum_cons, List.prod_cons, pow_add]
      ring
  rw [multiIndexCoordList_def, hflat, coordFourierMonomial_def, monomialSymbol_def,
    MultiIndex.degree_def, ← Fin.sum_univ_def, ← Fin.prod_univ_def]
  simp [Complex.ofReal_prod, Complex.ofReal_pow]

theorem coordMultiDerivSchwartz_add {N : ℕ} (α β : MultiIndex N)
    (v : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    coordMultiDerivSchwartz (α + β) v =
      coordMultiDerivSchwartz α (coordMultiDerivSchwartz β v) := by
  ext x
  rw [coordMultiDerivSchwartz_apply, coordMultiDerivSchwartz_apply, coordMultiDeriv_def,
    coordMultiDeriv_def, show (coordMultiDerivSchwartz β v : EuclideanSpace ℝ (Fin N) → ℂ) =
      TauCeti.coordinateDeriv (multiIndexCoordList β) (v : _ → ℂ) from
      funext fun y ↦ by rw [coordMultiDerivSchwartz_apply, coordMultiDeriv_def],
    ← TauCeti.coordinateDeriv_append]
  have hperm : (multiIndexCoordList (α + β)).Perm
      (multiIndexCoordList α ++ multiIndexCoordList β) := by
    rw [List.perm_iff_count]; intro j
    rw [List.count_append, count_multiIndexCoordList, count_multiIndexCoordList,
      count_multiIndexCoordList, Pi.add_apply]
  exact coordinateDeriv_perm_eq hperm ((v.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))

private lemma one_add_pow_le_two_pow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ n ≤ (2 : ℝ) ^ n * (1 + r ^ n) := by
  have hm : 1 + r ≤ 2 * max 1 r := by
    have := le_max_left (1 : ℝ) r; have := le_max_right (1 : ℝ) r; linarith
  calc (1 + r) ^ n ≤ (2 * max 1 r) ^ n := pow_le_pow_left₀ (by positivity) hm n
    _ = (2 : ℝ) ^ n * (max 1 r) ^ n := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ n * (1 + r ^ n) := by
        gcongr
        rcases max_cases (1 : ℝ) r with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, one_pow]; linarith [pow_nonneg hr n]
        · rw [h]; linarith

theorem exists_slice_schwartz_bound {d : ℕ} (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, ∀ y' : EuclideanSpace ℝ (Fin d),
      ‖v (appendCoord y' s)‖ ≤ B * (1 + ‖y'‖) ^ (-(d + 1 : ℤ)) := by
  let C₀ := SchwartzMap.seminorm ℝ 0 0 v
  let C₁ := SchwartzMap.seminorm ℝ (d + 1) 0 v
  let B : ℝ := (2 : ℝ) ^ (d + 1) * (C₀ + C₁)
  refine ⟨B, by positivity, fun s y' ↦ ?_⟩
  have hle : ‖y'‖ ≤ ‖appendCoord y' s‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_appendCoord]; nlinarith
  have h1 : 1 + ‖y'‖ ≤ 1 + ‖appendCoord y' s‖ := by linarith
  have hpos : (0 : ℝ) < (1 + ‖y'‖) ^ (d + 1) := by positivity
  have h0 : ‖v (appendCoord y' s)‖ ≤ C₀ := by
    simpa [C₀, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 v (appendCoord y' s)
  have h2 : ‖appendCoord y' s‖ ^ (d + 1) * ‖v (appendCoord y' s)‖ ≤ C₁ := by
    simpa [C₁, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ (d + 1) 0 v (appendCoord y' s)
  have hmul : (1 + ‖y'‖) ^ (d + 1) * ‖v (appendCoord y' s)‖ ≤ B :=
    calc (1 + ‖y'‖) ^ (d + 1) * ‖v (appendCoord y' s)‖
        ≤ (1 + ‖appendCoord y' s‖) ^ (d + 1) * ‖v (appendCoord y' s)‖ := by gcongr
      _ ≤ (2 : ℝ) ^ (d + 1) * (1 + ‖appendCoord y' s‖ ^ (d + 1)) * ‖v (appendCoord y' s)‖ := by
          gcongr; exact one_add_pow_le_two_pow (d + 1) (norm_nonneg _)
      _ = (2 : ℝ) ^ (d + 1) * (‖v (appendCoord y' s)‖ +
            ‖appendCoord y' s‖ ^ (d + 1) * ‖v (appendCoord y' s)‖) := by ring
      _ ≤ (2 : ℝ) ^ (d + 1) * (C₀ + C₁) := by gcongr
  rw [show -(d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hmul

theorem integrable_inv_one_add_norm_pow (d : ℕ) :
    Integrable (fun y' : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y'‖) ^ (-(d + 1 : ℤ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h1 := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
    (r := ((d + 1 : ℕ) : ℝ)) (by simp)
  refine h1.congr (Eventually.of_forall fun y' ↦ ?_)
  dsimp only
  rw [← Real.rpow_intCast]
  congr 1; push_cast; ring

theorem norm_fourier_sliceSchwartz_le {d : ℕ} (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ∀ ξ' : EuclideanSpace ℝ (Fin d),
      ‖𝓕 (sliceSchwartz d s v) ξ'‖ ≤ M := by
  obtain ⟨B, _, hBv⟩ := exists_slice_schwartz_bound v
  let I : ℝ := ∫ y' : EuclideanSpace ℝ (Fin d), B * (1 + ‖y'‖) ^ (-(d + 1 : ℤ))
  refine ⟨max I 0, le_max_right I 0, fun s ξ' ↦ ?_⟩
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  calc ‖∫ y' : EuclideanSpace ℝ (Fin d),
          Real.fourierChar (-inner ℝ y' ξ') • sliceSchwartz d s v y'‖
      ≤ ∫ y' : EuclideanSpace ℝ (Fin d),
          ‖Real.fourierChar (-inner ℝ y' ξ') • sliceSchwartz d s v y'‖ :=
        norm_integral_le_integral_norm _
    _ ≤ I := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_inv_one_add_norm_pow d).const_mul B) (Eventually.of_forall fun y' ↦ ?_)
        dsimp only
        rw [Circle.norm_smul, sliceSchwartz_apply]
        exact hBv s y'
    _ ≤ max I 0 := le_max_left I 0

private lemma hasDerivAt_fourier_sliceSchwartz {d : ℕ}
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (ξ' : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ 𝓕 (sliceSchwartz d τ v) ξ')
      (𝓕 (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single (Fin.last d) 1) v)) ξ') s := by
  let dv := coordMultiDerivSchwartz (Pi.single (Fin.last d) 1) v
  obtain ⟨B, _, hBdv⟩ := exists_slice_schwartz_bound dv
  have heq : (fun τ : ℝ ↦ 𝓕 (sliceSchwartz d τ v) ξ') =
      fun τ ↦ ∫ y' : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-inner ℝ y' ξ') • v (appendCoord y' τ) := funext fun τ ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    exact integral_congr_ae (Eventually.of_forall fun y' ↦ by dsimp only; rw [sliceSchwartz_apply])
  have hrhs : 𝓕 (sliceSchwartz d s dv) ξ' =
      ∫ y' : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-inner ℝ y' ξ') • dv (appendCoord y' s) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    exact integral_congr_ae (Eventually.of_forall fun y' ↦ by dsimp only; rw [sliceSchwartz_apply])
  have hmeas_w : ∀ (w : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (τ : ℝ),
      AEStronglyMeasurable (fun y' : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-inner ℝ y' ξ') • w (appendCoord y' τ)) volume := fun w τ ↦ by
    have hfn : (fun y' : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-inner ℝ y' ξ') • w (appendCoord y' τ)) =
        fun y' ↦ Real.fourierChar (-inner ℝ y' ξ') • sliceSchwartz d τ w y' :=
      funext fun y' ↦ by rw [sliceSchwartz_apply]
    rw [hfn]
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
      (sliceSchwartz d τ w).continuous).aestronglyMeasurable
  rw [heq, hrhs]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s 1)
    (F := fun τ y' ↦ Real.fourierChar (-inner ℝ y' ξ') • v (appendCoord y' τ))
    (F' := fun τ y' ↦ Real.fourierChar (-inner ℝ y' ξ') • dv (appendCoord y' τ))
    (bound := fun y' ↦ B * (1 + ‖y'‖) ^ (-(d + 1 : ℤ)))
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun τ ↦ hmeas_w v τ)
    (by
      have h : Integrable (sliceSchwartz d s v) volume := (sliceSchwartz d s v).integrable
      refine h.norm.mono' (hmeas_w v s) (Eventually.of_forall fun y' ↦ ?_)
      simp only [Circle.norm_smul, sliceSchwartz_apply, le_rfl])
    (hmeas_w dv s)
    (Eventually.of_forall fun y' τ _ ↦ by rw [Circle.norm_smul]; exact hBdv τ y')
    ((integrable_inv_one_add_norm_pow d).const_mul B)
    (Eventually.of_forall fun y' τ _ ↦ ?_)).2
  have hline : HasDerivAt (fun τ' : ℝ ↦ appendCoord y' τ')
      (EuclideanSpace.single (Fin.last d) (1 : ℝ)) τ := by
    have hfn : (fun τ' : ℝ ↦ appendCoord y' τ') =
        fun τ' ↦ appendCoord y' 0 + τ' • EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
      funext τ'; ext k; refine Fin.lastCases (by simp [appendCoord_last])
        (fun i ↦ by simp [appendCoord_castSucc]) k
    rw [hfn]
    simpa using
      ((hasDerivAt_id τ).smul_const (EuclideanSpace.single (Fin.last d) (1 : ℝ))).const_add
        (appendCoord y' 0)
  have hdv : dv (appendCoord y' τ) =
      fderiv ℝ (v : _ → ℂ) (appendCoord y' τ) (EuclideanSpace.single (Fin.last d) 1) := by
    rw [show dv (appendCoord y' τ) = coordMultiDeriv (Pi.single (Fin.last d) 1) (v : _ → ℂ)
      (appendCoord y' τ) from coordMultiDerivSchwartz_apply _ v _, coordMultiDeriv_def,
      multiIndexCoordList_single_one, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [hdv]
  have hv_fd : HasFDerivAt (v : _ → ℂ) (fderiv ℝ (v : _ → ℂ) (appendCoord y' τ))
      (appendCoord y' τ) := ((v.smooth 1).differentiable one_ne_zero _).hasFDerivAt
  have hcomp : HasDerivAt (fun x : ℝ ↦ v (appendCoord y' x))
      (fderiv ℝ (v : _ → ℂ) (appendCoord y' τ) (EuclideanSpace.single (Fin.last d) 1)) τ :=
    hv_fd.comp_hasDerivAt τ hline
  simpa only [Circle.smul_def, smul_eq_mul] using
    hcomp.const_mul (Real.fourierChar (-inner ℝ y' ξ') : ℂ)

/-- Fundamental-theorem-of-calculus trace identity on `(0, ∞)` with exponential damping
`e^{-s ρ(ξ', μ)}`. -/
theorem fourier_sliceSchwartz_zero_eq_integral {d : ℕ}
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) {μ : ℝ} (hμ : 0 < μ)
    (ξ' : EuclideanSpace ℝ (Fin d)) :
    𝓕 (sliceSchwartz d 0 v) ξ' =
      ∫ s in Ioi (0 : ℝ),
        (Real.exp (-s * freqScale ξ' μ) : ℂ) *
          ((freqScale ξ' μ : ℂ) * 𝓕 (sliceSchwartz d s v) ξ' -
            𝓕 (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single (Fin.last d) 1) v)) ξ') := by
  let ρ : ℝ := freqScale ξ' μ
  have hρ : 0 < ρ := freqScale_pos_of_pos ξ' hμ
  let g : ℝ → ℂ := fun s ↦ (Real.exp (-s * ρ) : ℂ) * 𝓕 (sliceSchwartz d s v) ξ'
  let dv := coordMultiDerivSchwartz (Pi.single (Fin.last d) 1) v
  let g' : ℝ → ℂ := fun s ↦ -(Real.exp (-s * ρ) : ℂ) *
    ((ρ : ℂ) * 𝓕 (sliceSchwartz d s v) ξ' - 𝓕 (sliceSchwartz d s dv) ξ')
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g (g' s) s := fun s _ ↦ by
    have hexp_r : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ * ρ)) (-ρ * Real.exp (-s * ρ)) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -τ * ρ) (-ρ) s := by
        simpa using ((hasDerivAt_id s).neg.mul_const ρ)
      simpa [mul_comm] using hlin.exp
    have hexp_c : HasDerivAt (fun τ : ℝ ↦ (Real.exp (-τ * ρ) : ℂ))
        ((-(ρ : ℂ)) * (Real.exp (-s * ρ) : ℂ)) s := by
      simpa using hexp_r.ofReal_comp
    have hmul := hexp_c.mul (hasDerivAt_fourier_sliceSchwartz v ξ' s)
    convert hmul using 1
    simp only [g', dv]; ring
  obtain ⟨M₁, _, hbound₁⟩ := norm_fourier_sliceSchwartz_le v
  obtain ⟨M₂, _, hbound₂⟩ := norm_fourier_sliceSchwartz_le dv
  have hg'_int : IntegrableOn g' (Ioi (0 : ℝ)) volume := by
    have hcont : Continuous g' := by
      have h1 : Continuous (fun s : ℝ ↦ 𝓕 (sliceSchwartz d s v) ξ') :=
        continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_fourier_sliceSchwartz v ξ' s).continuousAt
      have h2 : Continuous (fun s : ℝ ↦ 𝓕 (sliceSchwartz d s dv) ξ') :=
        continuous_iff_continuousAt.2 fun s ↦
          (hasDerivAt_fourier_sliceSchwartz dv ξ' s).continuousAt
      exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).neg).mul
        ((continuous_const.mul h1).sub h2)
    have hdom : IntegrableOn (fun s : ℝ ↦ (ρ * M₁ + M₂) * Real.exp (-ρ * s)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hρ) 0).const_mul (ρ * M₁ + M₂)
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    simp only [g', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [show -s * ρ = -ρ * s by ring, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc ‖(ρ : ℂ) * 𝓕 (sliceSchwartz d s v) ξ' - 𝓕 (sliceSchwartz d s dv) ξ'‖
        ≤ ‖(ρ : ℂ) * 𝓕 (sliceSchwartz d s v) ξ'‖ + ‖𝓕 (sliceSchwartz d s dv) ξ'‖ := norm_sub_le _ _
      _ = ρ * ‖𝓕 (sliceSchwartz d s v) ξ'‖ + ‖𝓕 (sliceSchwartz d s dv) ξ'‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      _ ≤ ρ * M₁ + M₂ := add_le_add (mul_le_mul_of_nonneg_left (hbound₁ s ξ') hρ.le) (hbound₂ s ξ')
  have htend : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      (by
        have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-ρ * s)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hρ))
        simpa using h1.mul_const M₁)
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -s * ρ = -ρ * s by ring]
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_left (hbound₁ s ξ') (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend
  have h0 : g 0 = 𝓕 (sliceSchwartz d 0 v) ξ' := by simp [g]
  rw [h0, zero_sub] at hftc
  have hneg : ∫ s in Ioi (0 : ℝ), -g' s = 𝓕 (sliceSchwartz d 0 v) ξ' := by
    rw [integral_neg, hftc, neg_neg]
  simpa [g', dv] using hneg.symm

end SchwartzOps

/-! ### 2. Parametric Poisson Fourier Integral `poissonIntegral` -/

section PoissonIntegral

/-- Tangential inverse Fourier integral against the `r`-th normal derivative of the `j`-th Poisson
kernel symbol. -/
def poissonIntegral {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) (μ : ℝ)
    (j : Fin m) (r : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (y : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  let p := (appendCoordCLE d).symm y
  ∫ ξ' : EuclideanSpace ℝ (Fin d),
    Real.fourierChar (inner ℝ ξ' p.1) •
      (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) p.2 * g ξ')

theorem poissonIntegral_def {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) (μ : ℝ)
    (j : Fin m) (r : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    poissonIntegral hm hc μ j r g y =
      ∫ ξ' : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
          (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) * g ξ') := by
  simp only [poissonIntegral, appendCoordCLE_symm_snd]

private lemma hasTemperateGrowth_tangentialMonomial {d : ℕ} (k : Fin d → ℕ) (a : ℂ) :
    Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      a * ∏ i : Fin d, (ξ' i : ℂ) ^ (k i)) := by
  refine (Function.HasTemperateGrowth.const a).mul ?_
  have hprod : ∀ s : Finset (Fin d), Function.HasTemperateGrowth
      (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (ξ' i : ℂ) ^ (k i)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [Function.HasTemperateGrowth.const]
    | @insert i s hi ihs =>
      have heq : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ ∏ r ∈ insert i s, (ξ' r : ℂ) ^ (k r)) =
          fun ξ' ↦ (ξ' i : ℂ) ^ (k i) * ∏ r ∈ s, (ξ' r : ℂ) ^ (k r) :=
        funext fun ξ' ↦ Finset.prod_insert hi
      rw [heq]
      exact ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth.pow _).mul ihs
  exact hprod Finset.univ

private lemma exists_poly_bound_iteratedDeriv_poissonKernelSymbol {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (j : Fin m) (r : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (ξ' : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 ≤ t →
      ‖iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) t‖ ≤ C * (1 + ‖ξ'‖) ^ K := by
  obtain ⟨C₀, c₁, hC₀, hc₁, hbound⟩ := norm_iteratedDeriv_poissonKernelSymbol_le hm hc r
  let C_scale : ℝ := max (2 * Real.pi) μ
  have hC_scale : 0 < C_scale := lt_of_lt_of_le hμ (le_max_right _ _)
  refine ⟨C₀ * C_scale ^ r * μ ^ (-(j.val : ℤ)), r, by positivity, fun ξ' {t} ht ↦ ?_⟩
  have hρ_le : freqScale ξ' μ ≤ C_scale * (1 + ‖ξ'‖) := by
    have hsq : (freqScale ξ' μ) ^ 2 ≤ (C_scale * (1 + ‖ξ'‖)) ^ 2 := by
      rw [freqScale_sq, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h2π : 2 * Real.pi ≤ C_scale := le_max_left _ _
      have hμ_le : μ ≤ C_scale := le_max_right _ _
      have h1 : (2 * Real.pi * ‖ξ'‖) ^ 2 ≤ (C_scale * ‖ξ'‖) ^ 2 := by gcongr
      have h2 : μ ^ 2 ≤ C_scale ^ 2 := by gcongr
      nlinarith [norm_nonneg ξ', hC_scale]
    exact le_of_sq_le_sq hsq (by positivity)
  have hρ_pos : 0 < freqScale ξ' μ := freqScale_pos_of_pos ξ' hμ
  have hexp : Real.exp (-c₁ * t * freqScale ξ' μ) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have hnn : 0 ≤ c₁ * t * freqScale ξ' μ := by positivity
    linarith
  have hpow : (freqScale ξ' μ) ^ ((r : ℤ) - (j.val : ℤ)) ≤
      (C_scale * (1 + ‖ξ'‖)) ^ r * μ ^ (-(j.val : ℤ)) := by
    rw [zpow_sub₀ hρ_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, zpow_neg, zpow_natCast]
    exact mul_le_mul (pow_le_pow_left₀ hρ_pos.le hρ_le r)
      (inv_anti₀ (pow_pos hμ _) (pow_le_pow_left₀ hμ.le (le_freqScale_of_nonneg ξ' hμ.le) _))
      (by positivity) (by positivity)
  calc ‖iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) t‖
      ≤ C₀ * (freqScale ξ' μ) ^ ((r : ℤ) - (j.val : ℤ)) * Real.exp (-c₁ * t * freqScale ξ' μ) :=
        hbound ξ' hμ j ht
    _ ≤ C₀ * (freqScale ξ' μ) ^ ((r : ℤ) - (j.val : ℤ)) * 1 := by gcongr
    _ = C₀ * (freqScale ξ' μ) ^ ((r : ℤ) - (j.val : ℤ)) := mul_one _
    _ ≤ C₀ * ((C_scale * (1 + ‖ξ'‖)) ^ r * μ ^ (-(j.val : ℤ))) := by gcongr
    _ = C₀ * C_scale ^ r * μ ^ (-(j.val : ℤ)) * (1 + ‖ξ'‖) ^ r := by rw [mul_pow]; ring

private lemma integrable_poly_mul_schwartz {d : ℕ} (K : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ'‖) ^ K * ‖g ξ'‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let C₀ := SchwartzMap.seminorm ℝ 0 0 g
  let C₁ := SchwartzMap.seminorm ℝ (K + d + 1) 0 g
  let B : ℝ := (2 : ℝ) ^ (K + d + 1) * (C₀ + C₁)
  have hdom : Integrable (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      B * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ))) volume :=
    (integrable_inv_one_add_norm_pow d).const_mul B
  refine hdom.mono'
    (((continuous_const.add continuous_norm).pow K).mul g.continuous.norm).aestronglyMeasurable
    (Eventually.of_forall fun ξ' ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), show -(d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by
    push_cast; ring, zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hpow : (1 + ‖ξ'‖) ^ K * ‖g ξ'‖ * (1 + ‖ξ'‖) ^ (d + 1) =
      (1 + ‖ξ'‖) ^ (K + d + 1) * ‖g ξ'‖ := by
    rw [mul_right_comm, ← pow_add, add_assoc]
  rw [hpow]
  have h0 : ‖g ξ'‖ ≤ C₀ := by
    simpa [C₀, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 g ξ'
  have h1 : ‖ξ'‖ ^ (K + d + 1) * ‖g ξ'‖ ≤ C₁ := by
    simpa [C₁, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ (K + d + 1) 0 g ξ'
  calc (1 + ‖ξ'‖) ^ (K + d + 1) * ‖g ξ'‖
      ≤ (2 : ℝ) ^ (K + d + 1) * (1 + ‖ξ'‖ ^ (K + d + 1)) * ‖g ξ'‖ := by
        gcongr; exact one_add_pow_le_two_pow (K + d + 1) (norm_nonneg _)
    _ = (2 : ℝ) ^ (K + d + 1) * (‖g ξ'‖ + ‖ξ'‖ ^ (K + d + 1) * ‖g ξ'‖) := by ring
    _ ≤ B := by dsimp only [B]; gcongr

private lemma continuous_freqScale {d : ℕ} (μ : ℝ) :
    Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ freqScale ξ' μ) := by
  have heq : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ freqScale ξ' μ) =
      fun ξ' ↦ Real.sqrt (‖(2 * Real.pi : ℝ) • ξ'‖ ^ 2 + μ ^ 2) :=
    funext fun ξ' ↦ freqScale_def ξ' μ
  rw [heq]
  have h1 : Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi : ℝ) • ξ') :=
    ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).continuous
  exact Real.continuous_sqrt.comp ((h1.norm.pow 2).add continuous_const)

private lemma continuous_finset_sum_aux {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι) (F : ι → X → Y)
    (hF : ∀ i ∈ s, Continuous (F i)) : Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of `(ξ', t) ↦ ∂_t^r P_j(ξ', μ; t)` for `μ > 0`. -/
theorem continuous_iteratedDeriv_poissonKernelSymbol_joint {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (j : Fin m) (r : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      iteratedDeriv r (poissonKernelSymbol hm c hc q.1 μ j) q.2) := by
  let cc := poissonContourCenter hm c hc
  let R := poissonContourRadius hm c hc
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      iteratedDeriv r (poissonKernelSymbol hm c hc q.1 μ j) q.2) =
      fun q ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv (circleMap cc R) θ) *
            ((Complex.I * circleMap cc R θ * (freqScale q.1 μ : ℂ)) ^ r *
              ((freqScale q.1 μ : ℂ) ^ (-(j.val : ℤ)) *
                Complex.exp (Complex.I * (q.2 : ℂ) * circleMap cc R θ * (freqScale q.1 μ : ℂ)) *
                ((dualPoly m c (scaledFreqDir q.1 μ)
                  (scaledMuDir q.1 μ) j).eval (circleMap cc R θ) /
                (plusFactorPoly m c (scaledFreqDir q.1 μ) (scaledMuDir q.1 μ)).eval
                  (circleMap cc R θ)))) := by
    funext ⟨ξ', t⟩
    rw [iteratedDeriv_poissonKernelSymbol hm hc ξ' hμ j r t, circleIntegral]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [smul_eq_mul, cc, R, zpow_neg, zpow_natCast, div_eq_mul_inv, Complex.ofReal_mul,
      mul_inv]
    have hexp_arg : Complex.I * ((t : ℂ) * (freqScale ξ' μ : ℂ)) *
          circleMap (poissonContourCenter hm c hc) (poissonContourRadius hm c hc) θ =
        Complex.I * (t : ℂ) * circleMap (poissonContourCenter hm c hc)
          (poissonContourRadius hm c hc) θ * (freqScale ξ' μ : ℂ) := by ring
    rw [hexp_arg]; ring
  rw [heq]
  refine continuous_const.mul ?_
  obtain ⟨U, _, hU_sub, hU_cd⟩ :=
    exists_open_nhds_hemisphere_contDiffOn_plusFactorPoly_coeff hm hc
      (poissonContourC₀_pos hm hc) (poissonContour_root_bounds hm hc)
  have hρ_cont : Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ freqScale ξ' μ) :=
    continuous_freqScale μ
  have hη_cont : Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ scaledFreqDir ξ' μ) := by
    simp_rw [scaledFreqDir_def]
    exact (hρ_cont.inv₀ fun ξ' ↦ (freqScale_pos_of_pos ξ' hμ).ne').smul
      (((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).continuous)
  have hμ_cont : Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ scaledMuDir ξ' μ) := by
    simp_rw [scaledMuDir_def]
    exact (hρ_cont.inv₀ fun ξ' ↦ (freqScale_pos_of_pos ξ' hμ).ne').mul continuous_const
  have hcoeff_cont : ∀ k : ℕ, Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      (plusFactorPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ)).coeff k) := fun k ↦ by
    refine (hU_cd.2.2 k).continuousOn.comp_continuous (hη_cont.prodMk hμ_cont) fun ξ' ↦ ?_
    exact hU_sub ⟨norm_sq_scaledFreqDir_add_scaledMuDir_sq (freqScale_pos_of_pos ξ' hμ),
      scaledMuDir_nonneg ξ' hμ.le⟩
  have hplus_cont : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (plusFactorPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ)).eval
        (circleMap cc R q.2)) := by
    have heval : ∀ (ξ' : EuclideanSpace ℝ (Fin d)) (z : ℂ),
        (plusFactorPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ)).eval z =
          ∑ k ∈ Finset.range (m + 1),
            (plusFactorPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ)).coeff k * z ^ k := by
      intro ξ' z
      rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt
        (plusFactorPoly_natDegree hm hc (norm_sq_scaledFreqDir_add_scaledMuDir_sq
          (freqScale_pos_of_pos ξ' hμ))) (Nat.lt_succ_self m))]
    simp_rw [heval]
    exact continuous_finset_sum_aux _ _ fun k _ ↦
      ((hcoeff_cont k).comp (continuous_fst.comp continuous_fst)).mul
        ((continuous_circleMap cc R).comp continuous_snd |>.pow k)
  have hdual_cont : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (dualPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ) j).eval
        (circleMap cc R q.2)) := by
    have heval_d : ∀ (q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ),
        (dualPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ) j).eval
          (circleMap cc R q.2) =
        (-Complex.I) ^ j.val * ∑ s ∈ Finset.range (m - j.val),
          (plusFactorPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ)).coeff (j.val + 1 + s) *
            (circleMap cc R q.2) ^ s := fun q ↦ by
      rw [dualPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
        show Polynomial.eval (circleMap cc R q.2) _ = Polynomial.evalRingHom (circleMap cc R q.2) _
          from rfl, map_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      change Polynomial.eval _ _ = _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp_rw [heval_d]
    refine continuous_const.mul (continuous_finset_sum_aux _ _ fun s _ ↦ ?_)
    exact ((hcoeff_cont _).comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_circleMap cc R).comp continuous_snd |>.pow _)
  have hplus_ne : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ,
      (plusFactorPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ)).eval
        (circleMap cc R q.2) ≠ 0 := fun q ↦ by
    intro h0
    have hdvd := plusFactorPoly_dvd m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ)
    have hhs0 : (halfSpaceSymbolPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ)).eval
        (circleMap cc R q.2) = 0 := by
      rcases hdvd with ⟨Q, hQ⟩; rw [hQ, Polynomial.eval_mul, h0, zero_mul]
    have hrb := poissonContour_root_bounds hm hc (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ)
      (norm_sq_scaledFreqDir_add_scaledMuDir_sq (freqScale_pos_of_pos q.1.1 hμ))
      (scaledMuDir_nonneg q.1.1 hμ.le) (circleMap cc R q.2) hhs0
    have hsph : circleMap cc R q.2 ∈ Metric.sphere cc R :=
      circleMap_mem_sphere cc (poissonContourRadius_pos hm hc).le q.2
    have hsph' : circleMap cc R q.2 ∈ Metric.sphere
        (upperHalfPlaneCircleCenter (poissonContourR₀ hm c hc) (poissonContourC₀ hm c hc))
        (upperHalfPlaneCircleRadius (poissonContourR₀ hm c hc) (poissonContourC₀ hm c hc)) := by
      simpa only [cc, R, poissonContourCenter_def, poissonContourRadius_def] using hsph
    have hball : circleMap cc R q.2 ∈ Metric.ball cc R := by
      by_cases him : 0 < (circleMap cc R q.2).im
      · have hb := mem_upperHalfPlaneBall_of_bounds (poissonContourC₀_pos hm hc) hrb.1
          (by have := hrb.2; rwa [abs_of_pos him] at this)
        simpa only [cc, R, poissonContourCenter_def, poissonContourRadius_def] using hb
      · exact absurd (im_ge_of_mem_upperHalfPlaneClosedBall (Metric.sphere_subset_closedBall hsph'))
          (by linarith [poissonContourC₀_pos hm hc])
    rw [Metric.mem_sphere] at hsph; rw [Metric.mem_ball] at hball; linarith
  have hderiv_cm : Continuous (deriv (circleMap cc R)) := by
    have heq' : deriv (circleMap cc R) = fun θ : ℝ ↦ circleMap 0 R θ * Complex.I :=
      funext fun θ ↦ deriv_circleMap cc R θ
    rw [heq']; exact (continuous_circleMap 0 R).mul continuous_const
  have hint_cont : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      deriv (circleMap cc R) q.2 *
        ((Complex.I * circleMap cc R q.2 * (freqScale q.1.1 μ : ℂ)) ^ r *
          ((freqScale q.1.1 μ : ℂ) ^ (-(j.val : ℤ)) *
            Complex.exp (Complex.I * (q.1.2 : ℂ) * circleMap cc R q.2 * (freqScale q.1.1 μ : ℂ)) *
            ((dualPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ) j).eval
              (circleMap cc R q.2) /
            (plusFactorPoly m c (scaledFreqDir q.1.1 μ) (scaledMuDir q.1.1 μ)).eval
              (circleMap cc R q.2))))) := by
    have hρc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦ (freqScale q.1.1 μ : ℂ)) :=
      Complex.continuous_ofReal.comp (hρ_cont.comp (continuous_fst.comp continuous_fst))
    have hρc_ne : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ, (freqScale q.1.1 μ : ℂ) ≠ 0 :=
      fun q ↦ Complex.ofReal_ne_zero.2 (freqScale_pos_of_pos q.1.1 hμ).ne'
    refine (hderiv_cm.comp continuous_snd).mul ?_
    refine ((continuous_const.mul ((continuous_circleMap cc R).comp continuous_snd) |>.mul
      hρc).pow r).mul ?_
    refine ((hρc.zpow₀ _ (fun q ↦ Or.inl (hρc_ne q))).mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_snd.comp continuous_fst))).mul
          ((continuous_circleMap cc R).comp continuous_snd)).mul hρc))).mul
      (hdual_cont.div hplus_cont hplus_ne)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hint_cont 0
    (2 * Real.pi)

theorem continuousOn_poissonIntegral_nonneg {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (j : Fin m) (r : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ContinuousOn (poissonIntegral hm hc μ j r g)
      {y : EuclideanSpace ℝ (Fin (d + 1)) | 0 ≤ y (Fin.last d)} := by
  obtain ⟨C, K, _, hK⟩ := exists_poly_bound_iteratedDeriv_poissonKernelSymbol hm hc hμ j r
  have hpi : poissonIntegral hm hc μ j r g = fun y ↦
      ∫ ξ' : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
          (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) * g ξ') :=
    funext fun y ↦ poissonIntegral_def hm hc μ j r g y
  rw [hpi]
  refine continuousOn_of_dominated
    (F := fun y ξ' ↦ Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
      (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) * g ξ'))
    (bound := fun ξ' ↦ C * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖)) ?_ ?_ ?_ ?_
  · intro y _
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      (((continuous_iteratedDeriv_poissonKernelSymbol_joint hm hc hμ j r).comp
        (continuous_id.prodMk continuous_const)).mul g.continuous)).aestronglyMeasurable
  · intro y hy
    filter_upwards with ξ'
    rw [Circle.norm_smul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK ξ' hy) (norm_nonneg _)
  · exact (integrable_poly_mul_schwartz K g).const_mul C
  · filter_upwards with ξ'
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
          (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) * g ξ')) :=
      (Real.continuous_fourierChar.comp (continuous_const.inner
        (continuous_fst.comp (appendCoordCLE d).symm.continuous))).smul
        (((continuous_iteratedDeriv_poissonKernelSymbol_joint hm hc hμ j r).comp
          (continuous_const.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous)).mul
          continuous_const)
    exact hcont.continuousOn

private def coordMulSchwartz {d : ℕ} (i : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
    (2 * Real.pi * Complex.I) * (ξ' i : ℂ))

private lemma hasTemperateGrowth_coordMul {d : ℕ} (i : Fin d) :
    Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * Complex.I) * (ξ' i : ℂ)) :=
  (Function.HasTemperateGrowth.const _).mul
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth

private lemma coordMulSchwartz_apply {d : ℕ} (i : Fin d) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ' : EuclideanSpace ℝ (Fin d)) :
    coordMulSchwartz i g ξ' = (2 * Real.pi * Complex.I) * (ξ' i : ℂ) * g ξ' := by
  simp only [coordMulSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordMul i),
    smul_eq_mul]

private lemma integrable_poissonIntegral_integrand {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (j : Fin m) (r : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : 0 ≤ y (Fin.last d)) :
    Integrable (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
        (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) * g ξ'))
      volume := by
  obtain ⟨C, K, _, hK⟩ := exists_poly_bound_iteratedDeriv_poissonKernelSymbol hm hc hμ j r
  refine ((integrable_poly_mul_schwartz K g).const_mul C).mono'
    (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      (((continuous_iteratedDeriv_poissonKernelSymbol_joint hm hc hμ j r).comp
        (continuous_id.prodMk continuous_const)).mul g.continuous)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ' ↦ ?_)
  rw [Circle.norm_smul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK ξ' hy) (norm_nonneg _)

private lemma integrable_finset_sum_aux {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) (F : ι → E → ℂ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) (F : ι → E → ℂ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, (∑ i ∈ s, F i x) ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s _ fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma hasFDerivAt_poissonIntegral {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (j : Fin m) (r : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ∈ (halfSpaceOpen d : Set _)) :
    HasFDerivAt (poissonIntegral hm hc μ j r g)
      ((∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight
          (poissonIntegral hm hc μ j r (coordMulSchwartz i g) y)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).smulRight
          (poissonIntegral hm hc μ j (r + 1) g y)) y := by
  let F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℂ := fun z ξ' ↦
    Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm z).1) •
      (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d)) * g ξ')
  let F' : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℂ := fun z ξ' ↦
    (∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight
      (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm z).1) •
        (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d)) *
          coordMulSchwartz i g ξ'))) +
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).smulRight
      (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm z).1) •
        (iteratedDeriv (r + 1) (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d)) * g ξ'))
  obtain ⟨C₀, K₀, hC₀, hK₀⟩ := exists_poly_bound_iteratedDeriv_poissonKernelSymbol hm hc hμ j r
  obtain ⟨C₁, K₁, hC₁, hK₁⟩ :=
    exists_poly_bound_iteratedDeriv_poissonKernelSymbol hm hc hμ j (r + 1)
  let K : ℕ := max (K₀ + 1) K₁
  let B : ℝ := (d : ℝ) * (2 * Real.pi) * C₀ + C₁
  have hF_deriv : ∀ z ∈ (halfSpaceOpen d : Set _), ∀ ξ' : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun w ↦ F w ξ') (F' z ξ') z := fun z _ ξ' ↦ by
    let Lξ : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
      (innerSL ℝ ξ').comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (appendCoordCLE d).symm.toContinuousLinearMap)
    have he_eq : (fun w ↦ (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm w).1) : ℂ)) =
        fun w ↦ Complex.exp ((2 * Real.pi * Complex.I : ℂ) * (Lξ w : ℂ)) := funext fun w ↦ by
      rw [Real.fourierChar_apply]; congr 1; push_cast; simp [Lξ]; ring
    have he_fd : HasFDerivAt
        (fun w ↦ (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm w).1) : ℂ))
        (((Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm z).1) : ℂ) *
          (2 * Real.pi * Complex.I : ℂ)) • (Complex.ofRealCLM.comp Lξ)) z := by
      rw [he_eq]
      have harg : HasFDerivAt (fun w ↦ (2 * Real.pi * Complex.I : ℂ) * (Lξ w : ℂ))
          ((2 * Real.pi * Complex.I : ℂ) • (Complex.ofRealCLM.comp Lξ)) z := by
        simpa using ((Complex.ofRealCLM.comp Lξ).hasFDerivAt (x := z)).const_mul
          (2 * Real.pi * Complex.I : ℂ)
      have hexp := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp z harg
      refine hexp.congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, Real.fourierChar_apply]
      have harg_eq : (2 * Real.pi * Complex.I : ℂ) * (Lξ z : ℂ) =
          ((2 * Real.pi * inner ℝ ξ' ((appendCoordCLE d).symm z).1 : ℝ) : ℂ) * Complex.I := by
        push_cast; simp [Lξ]; ring
      rw [harg_eq]; ring
    have hP_d : HasDerivAt (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j))
        (iteratedDeriv (r + 1) (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d)))
        ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)) z) := by
      rw [iteratedDeriv_succ, EuclideanSpace.coe_proj]
      exact ((contDiff_iff_iteratedDeriv.1
        (contDiff_poissonKernelSymbol_t hm hc ξ' hμ j)).2 r (by simp) _).hasDerivAt
    have hP_fd : HasFDerivAt
        (fun w ↦ iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (w (Fin.last d)))
        ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).smulRight
          (iteratedDeriv (r + 1) (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d)))) z := by
      have hc := hP_d.hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).hasFDerivAt
      refine hc.congr_fderiv ?_
      ext h
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    have hmul := (he_fd.mul (hP_fd.mul_const (g ξ')))
    have hF_eq : (fun w ↦ F w ξ') = fun w ↦
        (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm w).1) : ℂ) *
          (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (w (Fin.last d)) * g ξ') :=
      funext fun w ↦ by simp [F, Circle.smul_def]
    rw [hF_eq]
    refine hmul.congr_fderiv ?_
    ext h
    simp only [F', add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, EuclideanSpace.coe_proj,
      Circle.smul_def, coordMulSchwartz_apply, Complex.real_smul, smul_eq_mul]
    have hinner : Lξ h = ∑ i : Fin d, ξ' i * h i.castSucc := by
      change inner ℝ ξ' ((appendCoordCLE d).symm h).1 = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h_eq := (appendCoordCLE d).apply_symm_apply h
      rw [appendCoordCLE_apply] at h_eq
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v i.castSucc) h_eq
      rw [appendCoord_castSucc] at hi
      rw [hi, mul_comm]
    rw [hinner, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    · ring
  have hbound : ∀ z ∈ (halfSpaceOpen d : Set _), ∀ ξ' : EuclideanSpace ℝ (Fin d),
      ‖F' z ξ'‖ ≤ B * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := fun z hz ξ' ↦ by
    have hz0 : 0 ≤ z (Fin.last d) := (mem_halfSpaceOpen_iff.1 hz).le
    have hle1 : (1 + ‖ξ'‖) ^ K₀ * ‖ξ'‖ ≤ (1 + ‖ξ'‖) ^ K := by
      have h1 : (1 + ‖ξ'‖) ^ K₀ * ‖ξ'‖ ≤ (1 + ‖ξ'‖) ^ (K₀ + 1) := by
        rw [pow_succ]; gcongr; linarith
      exact h1.trans (pow_le_pow_right₀ (by linarith [norm_nonneg ξ']) (le_max_left _ _))
    have hle2 : (1 + ‖ξ'‖) ^ K₁ ≤ (1 + ‖ξ'‖) ^ K :=
      pow_le_pow_right₀ (by linarith [norm_nonneg ξ']) (le_max_right _ _)
    refine (norm_add_le _ _).trans ?_
    have hsum : ‖∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight
        (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm z).1) •
          (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d)) *
            coordMulSchwartz i g ξ'))‖ ≤
        (d : ℝ) * (2 * Real.pi) * C₀ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin d, ‖(EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight _‖
          ≤ ∑ _i : Fin d, (2 * Real.pi) * C₀ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [ContinuousLinearMap.norm_smulRight_apply, Circle.norm_smul, norm_mul,
              coordMulSchwartz_apply, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
              mul_one, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
            have hproj : ‖(EuclideanSpace.proj i.castSucc :
                EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i.castSucc
            have hξi : |ξ' i| ≤ ‖ξ'‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ' i
            have hP := hK₀ ξ' hz0
            calc ‖(EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖ *
                  (‖iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d))‖ *
                    (2 * Real.pi * |ξ' i| * ‖g ξ'‖))
                ≤ 1 * (C₀ * (1 + ‖ξ'‖) ^ K₀ * (2 * Real.pi * ‖ξ'‖ * ‖g ξ'‖)) := by gcongr
              _ = 2 * Real.pi * C₀ * ((1 + ‖ξ'‖) ^ K₀ * ‖ξ'‖ * ‖g ξ'‖) := by ring
              _ ≤ 2 * Real.pi * C₀ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := by gcongr
        _ = (d : ℝ) * (2 * Real.pi) * C₀ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hlast : ‖(EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).smulRight
        (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm z).1) •
          (iteratedDeriv (r + 1) (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d)) *
            g ξ'))‖ ≤ C₁ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, Circle.norm_smul, norm_mul]
      have hproj : ‖(EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Fin.last d)
      calc ‖(EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖ *
            (‖iteratedDeriv (r + 1) (poissonKernelSymbol hm c hc ξ' μ j) (z (Fin.last d))‖ *
              ‖g ξ'‖)
          ≤ 1 * (C₁ * (1 + ‖ξ'‖) ^ K₁ * ‖g ξ'‖) := by gcongr; exact hK₁ ξ' hz0
        _ ≤ C₁ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := by rw [one_mul, mul_assoc]; gcongr
    calc _ ≤ (d : ℝ) * (2 * Real.pi) * C₀ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) +
            C₁ * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := add_le_add hsum hlast
      _ = B * ((1 + ‖ξ'‖) ^ K * ‖g ξ'‖) := by dsimp only [B]; ring
  have hF_meas : ∀ z, AEStronglyMeasurable (F z) volume := fun z ↦
    ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      (((continuous_iteratedDeriv_poissonKernelSymbol_joint hm hc hμ j r).comp
        (continuous_id.prodMk continuous_const)).mul g.continuous)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' y) volume := by
    have hcont : Continuous (F' y) := by
      refine (continuous_finset_sum_aux _ _ fun i _ ↦ ?_).add ?_
      · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℂ
          (EuclideanSpace.proj i.castSucc)).continuous.comp
          ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
            (((continuous_iteratedDeriv_poissonKernelSymbol_joint hm hc hμ j r).comp
              (continuous_id.prodMk continuous_const)).mul (coordMulSchwartz i g).continuous))
      · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℂ
          (EuclideanSpace.proj (Fin.last d))).continuous.comp
          ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
            (((continuous_iteratedDeriv_poissonKernelSymbol_joint hm hc hμ j (r + 1)).comp
              (continuous_id.prodMk continuous_const)).mul g.continuous))
    exact hcont.aestronglyMeasurable
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    ((halfSpaceOpen d).isOpen.mem_nhds hy)
    (Eventually.of_forall hF_meas)
    (integrable_poissonIntegral_integrand hm hc hμ j r g (mem_halfSpaceOpen_iff.1 hy).le)
    hF'_meas
    (Eventually.of_forall fun ξ' z hz ↦ hbound z hz ξ')
    ((integrable_poly_mul_schwartz K g).const_mul B)
    (Eventually.of_forall fun ξ' z hz ↦ hF_deriv z hz ξ')
  have hpi : (fun z ↦ ∫ ξ' : EuclideanSpace ℝ (Fin d), F z ξ') =
      poissonIntegral hm hc μ j r g :=
    funext fun z ↦ (poissonIntegral_def hm hc μ j r g z).symm
  rw [hpi] at hfd
  convert hfd using 1
  ext h
  rw [ContinuousLinearMap.integral_apply]
  · simp only [F', add_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj]
    let gi : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun i ξ' ↦
      Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
        (iteratedDeriv r (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) *
          coordMulSchwartz i g ξ')
    let gl : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ' ↦
      Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
        (iteratedDeriv (r + 1) (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) * g ξ')
    have hint_i : ∀ i : Fin d, Integrable (fun ξ' ↦ (h i.castSucc) • gi i ξ') volume := fun i ↦
      show Integrable ((h i.castSucc) • gi i) volume from
        (integrable_poissonIntegral_integrand hm hc hμ j r (coordMulSchwartz i g)
          (mem_halfSpaceOpen_iff.1 hy).le).smul (h i.castSucc)
    have hint_last : Integrable (fun ξ' ↦ (h (Fin.last d)) • gl ξ') volume :=
      show Integrable ((h (Fin.last d)) • gl) volume from
        (integrable_poissonIntegral_integrand hm hc hμ j (r + 1) g
          (mem_halfSpaceOpen_iff.1 hy).le).smul (h (Fin.last d))
    symm
    change ∫ ξ', ((∑ i : Fin d, h i.castSucc • gi i ξ') + h (Fin.last d) • gl ξ') = _
    rw [integral_add (integrable_finset_sum_aux _ _ fun i _ ↦ hint_i i) hint_last,
      integral_finset_sum_aux Finset.univ _ fun i _ ↦ hint_i i]
    simp only [gi, gl, integral_smul, poissonIntegral, appendCoordCLE_symm_snd]
  · exact ((integrable_poly_mul_schwartz K g).const_mul B).mono' hF'_meas
      (Eventually.of_forall fun ξ' ↦ hbound y hy ξ')

private lemma contDiffOn_poissonIntegral {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (j : Fin m) :
    ∀ (k r : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ContDiffOn ℝ k (poissonIntegral hm hc μ j r g) (halfSpaceOpen d : Set _) := by
  intro k; induction k with
  | zero =>
    intro r g
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (continuousOn_poissonIntegral_nonneg hm hc hμ j r g).mono fun y hy ↦
      (mem_halfSpaceOpen_iff.1 hy).le
  | succ k ih =>
    intro r g
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (halfSpaceOpen d).isOpen]
    refine ⟨fun y hy ↦
        (hasFDerivAt_poissonIntegral hm hc hμ j r g hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hfderiv_eq : EqOn (fderiv ℝ (poissonIntegral hm hc μ j r g))
        (fun y ↦ (∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight
            (poissonIntegral hm hc μ j r (coordMulSchwartz i g) y)) +
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).smulRight
            (poissonIntegral hm hc μ j (r + 1) g y)) (halfSpaceOpen d : Set _) :=
      fun y hy ↦ (hasFDerivAt_poissonIntegral hm hc hμ j r g hy).fderiv
    refine ContDiffOn.congr ?_ hfderiv_eq
    refine (ContDiffOn.sum fun i _ ↦ ?_).add ?_
    · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℂ
        (EuclideanSpace.proj i.castSucc)).contDiff.of_le le_top).comp_contDiffOn
        (ih r (coordMulSchwartz i g))
    · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℂ
        (EuclideanSpace.proj (Fin.last d))).contDiff.of_le le_top).comp_contDiffOn
        (ih (r + 1) g)

private lemma coordinateDeriv_poissonIntegral {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (j : Fin m) :
    ∀ (l : List (Fin (d + 1))) (r : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      {y : EuclideanSpace ℝ (Fin (d + 1))}, y ∈ (halfSpaceOpen d : Set _) →
      TauCeti.coordinateDeriv l (poissonIntegral hm hc μ j r g) y =
        poissonIntegral hm hc μ j (r + l.count (Fin.last d))
          (SchwartzMap.smulLeftCLM ℂ
            (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
              (2 * Real.pi * Complex.I) ^ (l.filter (· ≠ Fin.last d)).length *
                ∏ i : Fin d, (ξ' i : ℂ) ^ (l.count i.castSucc)) g) y := by
  intro l; induction l with
  | nil =>
    intro r g y _
    simp only [TauCeti.coordinateDeriv_nil, List.count_nil, add_zero, List.filter_nil,
      List.length_nil, pow_zero, Finset.prod_const_one, mul_one]
    congr 1; ext ξ'
    rw [SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const 1)]; simp
  | cons a l ih =>
    intro r g y hy
    have htg_l := hasTemperateGrowth_tangentialMonomial (fun i : Fin d ↦ l.count i.castSucc)
      ((2 * Real.pi * Complex.I) ^ (l.filter (· ≠ Fin.last d)).length)
    let g_l := SchwartzMap.smulLeftCLM ℂ
      (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * Complex.I) ^ (l.filter (· ≠ Fin.last d)).length *
          ∏ i : Fin d, (ξ' i : ℂ) ^ (l.count i.castSucc)) g
    have hev : TauCeti.coordinateDeriv l (poissonIntegral hm hc μ j r g) =ᶠ[𝓝 y]
        poissonIntegral hm hc μ j (r + l.count (Fin.last d)) g_l := by
      filter_upwards [(halfSpaceOpen d).isOpen.mem_nhds hy] with z hz
      exact ih r g hz
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq,
      (hasFDerivAt_poissonIntegral hm hc hμ j (r + l.count (Fin.last d)) g_l hy).fderiv]
    simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) a
    · have hsum0 : ∑ i : Fin d,
          (EuclideanSpace.single (Fin.last d) (1 : ℝ) i.castSucc) •
            poissonIntegral hm hc μ j (r + l.count (Fin.last d)) (coordMulSchwartz i g_l) y = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have h0 : EuclideanSpace.single (Fin.last d) (1 : ℝ) i.castSucc = 0 := by
            simp [Fin.castSucc_ne_last i]
          rw [h0, zero_smul]
      rw [hsum0, zero_add]
      have h1 : EuclideanSpace.single (Fin.last d) (1 : ℝ) (Fin.last d) = 1 := by simp
      rw [h1, one_smul]
      have hcnt_last : (Fin.last d :: l).count (Fin.last d) = l.count (Fin.last d) + 1 := by simp
      have hfilt : ((Fin.last d :: l).filter (· ≠ Fin.last d)).length =
          (l.filter (· ≠ Fin.last d)).length := by simp
      have hcnt_i : ∀ i : Fin d, (Fin.last d :: l).count i.castSucc = l.count i.castSucc :=
        fun i ↦ by simp [(Fin.castSucc_ne_last i).symm]
      rw [hcnt_last, ← add_assoc, hfilt]
      simp_rw [hcnt_i]
      dsimp only [g_l]
    · have hlast0 : (EuclideanSpace.single i₀.castSucc (1 : ℝ) (Fin.last d)) •
          poissonIntegral hm hc μ j (r + l.count (Fin.last d) + 1) g_l y = 0 := by
        have h0 : EuclideanSpace.single i₀.castSucc (1 : ℝ) (Fin.last d) = 0 := by
          simp [(Fin.castSucc_ne_last i₀).symm]
        rw [h0, zero_smul]
      have hsum_i₀ : ∑ i : Fin d,
          (EuclideanSpace.single i₀.castSucc (1 : ℝ) i.castSucc) •
            poissonIntegral hm hc μ j (r + l.count (Fin.last d)) (coordMulSchwartz i g_l) y =
          poissonIntegral hm hc μ j (r + l.count (Fin.last d)) (coordMulSchwartz i₀ g_l) y := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          have h0 : EuclideanSpace.single i₀.castSucc (1 : ℝ) i.castSucc = 0 := by
            simp [(Fin.castSucc_injective d).ne hi]
          rw [h0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hlast0, add_zero, hsum_i₀]
      have hcnt_last : (i₀.castSucc :: l).count (Fin.last d) = l.count (Fin.last d) := by
        simp [Fin.castSucc_ne_last i₀]
      rw [hcnt_last]
      congr 1; ext ξ'
      have htg_cons := hasTemperateGrowth_tangentialMonomial
        (fun i : Fin d ↦ (i₀.castSucc :: l).count i.castSucc)
        ((2 * Real.pi * Complex.I) ^ ((i₀.castSucc :: l).filter (· ≠ Fin.last d)).length)
      rw [coordMulSchwartz_apply,
        SchwartzMap.smulLeftCLM_apply_apply htg_l, SchwartzMap.smulLeftCLM_apply_apply htg_cons]
      simp only [smul_eq_mul, List.filter_cons, Fin.castSucc_ne_last i₀, ne_eq, not_false_eq_true,
        decide_true, ↓reduceIte, List.length_cons, pow_succ]
      have hprod_eq : ∏ i : Fin d, (ξ' i : ℂ) ^ ((i₀.castSucc :: l).count i.castSucc) =
          (ξ' i₀ : ℂ) * ∏ i : Fin d, (ξ' i : ℂ) ^ (l.count i.castSucc) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ (ξ' i : ℂ) ^ (l.count i.castSucc))
            (Finset.mem_univ i₀)]
        have h1 : (i₀.castSucc :: l).count i₀.castSucc = l.count i₀.castSucc + 1 := by simp
        rw [h1, pow_succ]
        have h2 : ∏ i ∈ Finset.univ.erase i₀,
              (ξ' i : ℂ) ^ ((i₀.castSucc :: l).count i.castSucc) =
            ∏ i ∈ Finset.univ.erase i₀, (ξ' i : ℂ) ^ (l.count i.castSucc) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hne : i.castSucc ≠ i₀.castSucc :=
              (Fin.castSucc_injective d).ne (Finset.ne_of_mem_erase hi)
            simp [hne.symm]
        rw [h2]; ring
      rw [hprod_eq]; ring

end PoissonIntegral

/-! ### 3. The Poisson Boundary Corrector: Smoothness, PDE, and Boundary Trace -/

section PoissonCorrector

/-- The half-space Poisson boundary corrector `K_μ v` for a Schwartz function
`v ∈ 𝓢(ℝ^{d+1}, ℂ)`. -/
def poissonCorrector {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) (μ : ℝ)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  ∑ j : Fin m,
    poissonIntegral hm hc μ j 0
      (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))) y

theorem poissonCorrector_def {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) (μ : ℝ)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    poissonCorrector hm hc μ v y =
      ∑ j : Fin m,
        ∫ ξ' : EuclideanSpace ℝ (Fin d),
          Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
            (poissonKernelSymbol hm c hc ξ' μ j (y (Fin.last d)) *
              𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v)) ξ')
                := by
  simp only [poissonCorrector, poissonIntegral, iteratedDeriv_zero, appendCoordCLE_symm_snd]

theorem poissonCorrector_add {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) {μ : ℝ} (hμ : 0 < μ)
    (v₁ v₂ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : 0 ≤ y (Fin.last d)) :
    poissonCorrector hm hc μ (v₁ + v₂) y =
      poissonCorrector hm hc μ v₁ y + poissonCorrector hm hc μ v₂ y := by
  simp only [poissonCorrector, map_add, FourierAdd.fourier_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [poissonIntegral, appendCoordCLE_symm_snd]
  rw [← integral_add (integrable_poissonIntegral_integrand hm hc hμ j 0 _ hy)
    (integrable_poissonIntegral_integrand hm hc hμ j 0 _ hy)]
  congr 1; funext ξ'; simp only [add_apply, mul_add, smul_add]

theorem poissonCorrector_smul {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) (μ : ℝ) (a : ℂ)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    poissonCorrector hm hc μ (a • v) y = a * poissonCorrector hm hc μ v y := by
  simp only [poissonCorrector, map_smul, FourierSMul.fourier_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [poissonIntegral, appendCoordCLE_symm_snd, smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext ξ'; simp only [Circle.smul_def]; ring

theorem contDiffOn_poissonCorrector {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) {μ : ℝ} (hμ : 0 < μ)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (k : ℕ) :
    ContDiffOn ℝ k (poissonCorrector hm hc μ v) (halfSpaceOpen d : Set _) := by
  have heq : poissonCorrector hm hc μ v = fun y ↦ ∑ j : Fin m,
      poissonIntegral hm hc μ j 0
        (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))) y := rfl
  rw [heq]
  exact ContDiffOn.sum fun j _ ↦ contDiffOn_poissonIntegral hm hc hμ j k 0 _

theorem coordMultiDeriv_poissonCorrector_eq {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (α : MultiIndex (d + 1)) {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ (halfSpaceOpen d : Set _)) :
    coordMultiDeriv α (poissonCorrector hm hc μ v) y =
      ∑ j : Fin m,
        poissonIntegral hm hc μ j (α (Fin.last d))
          (SchwartzMap.smulLeftCLM ℂ
            (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
              (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
                ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))
            (𝓕 (sliceSchwartz d 0
              (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v)))) y := by
  have hlin : ∀ (s : Finset (Fin m)) (F : Fin m → EuclideanSpace ℝ (Fin (d + 1)) → ℂ),
      (∀ j ∈ s, ContDiffOn ℝ (MultiIndex.degree α) (F j) (halfSpaceOpen d : Set _)) →
      coordMultiDeriv α (fun z ↦ ∑ j ∈ s, F j z) y = ∑ j ∈ s, coordMultiDeriv α (F j) y := by
    intro s F hF; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [coordMultiDeriv_def]
      clear hF
      have hzero : ∀ (l : List (Fin (d + 1))) (z : EuclideanSpace ℝ (Fin (d + 1))),
          TauCeti.coordinateDeriv l (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (0 : ℂ)) z = 0 := by
        intro l; induction l with
        | nil => intro z; simp [TauCeti.coordinateDeriv_nil]
        | cons a l ih =>
          intro z
          rw [TauCeti.coordinateDeriv_cons, show TauCeti.coordinateDeriv l
            (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (0 : ℂ)) = fun _ ↦ 0 from funext ih,
            fderiv_const_apply]; simp
      exact hzero (multiIndexCoordList α) y
    | @insert j s hj ih =>
      have hfn : (fun z ↦ ∑ k ∈ insert j s, F k z) = (F j) + (fun z ↦ ∑ k ∈ s, F k z) :=
        funext fun z ↦ Finset.sum_insert hj
      rw [hfn, coordMultiDeriv_add α
        ((hF j (Finset.mem_insert_self j s)).contDiffAt ((halfSpaceOpen d).isOpen.mem_nhds hy))
        ((ContDiffOn.sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)).contDiffAt
          ((halfSpaceOpen d).isOpen.mem_nhds hy)),
        ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk), Finset.sum_insert hj]
  rw [show poissonCorrector hm hc μ v = fun z ↦ ∑ j : Fin m, poissonIntegral hm hc μ j 0
      (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))) z from rfl,
    hlin _ _ fun j _ ↦ contDiffOn_poissonIntegral hm hc hμ j _ 0 _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordMultiDeriv_def, coordinateDeriv_poissonIntegral hm hc hμ j _ 0 _ hy, zero_add,
    count_multiIndexCoordList]
  have hfilt : ((multiIndexCoordList α).filter (· ≠ Fin.last d)).length =
      ∑ i : Fin d, α i.castSucc := by
    have hsum := List.length_eq_length_filter_add (l := multiIndexCoordList α)
      (fun k : Fin (d + 1) ↦ decide (k = Fin.last d))
    have hnot : (fun k : Fin (d + 1) ↦ !decide (k = Fin.last d)) =
        fun k : Fin (d + 1) ↦ decide (k ≠ Fin.last d) := funext fun k ↦ by simp
    rw [hnot] at hsum
    have hlen : (multiIndexCoordList α).length = MultiIndex.degree α := length_multiIndexCoordList α
    have hlast : ((multiIndexCoordList α).filter (· = Fin.last d)).length = α (Fin.last d) := by
      have hbeq : (fun k : Fin (d + 1) ↦ decide (k = Fin.last d)) =
          fun k : Fin (d + 1) ↦ (k == Fin.last d) :=
        funext fun k ↦ by by_cases h : k = Fin.last d <;> simp [h]
      rw [hbeq, ← List.count_eq_length_filter, count_multiIndexCoordList]
    have hdeg : MultiIndex.degree α = (∑ i : Fin d, α i.castSucc) + α (Fin.last d) := by
      rw [MultiIndex.degree_def, Fin.sum_univ_castSucc]
    omega
  rw [hfilt]
  simp_rw [count_multiIndexCoordList]

/-- Pointwise homogeneous elliptic equation `(L_0 + μ^{2m} I)(K_μ v) = 0` on `halfSpaceOpen d`. -/
theorem poissonCorrector_ode_zero {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) {μ : ℝ} (hμ : 0 < μ)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ∈ (halfSpaceOpen d : Set _)) :
    (-1 : ℂ) ^ m * ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * coordMultiDeriv α (poissonCorrector hm hc μ v) y +
      (μ : ℂ) ^ (2 * m) * poissonCorrector hm hc μ v y = 0 := by
  have hy0 : 0 ≤ y (Fin.last d) := (mem_halfSpaceOpen_iff.1 hy).le
  have hswap : (-1 : ℂ) ^ m * ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * coordMultiDeriv α (poissonCorrector hm hc μ v) y +
      (μ : ℂ) ^ (2 * m) * poissonCorrector hm hc μ v y =
      ∑ j : Fin m,
        ((-1 : ℂ) ^ m * ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
            c α * poissonIntegral hm hc μ j (α (Fin.last d))
              (SchwartzMap.smulLeftCLM ℂ
                (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
                  (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
                    ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))
                (𝓕 (sliceSchwartz d 0
                  (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v)))) y +
          (μ : ℂ) ^ (2 * m) * poissonIntegral hm hc μ j 0
            (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))) y)
              := by
    simp_rw [coordMultiDeriv_poissonCorrector_eq hm hc hμ v _ hy]
    rw [poissonCorrector, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    · rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let gj := 𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))
  let Fα : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin d) → ℂ := fun α ξ' ↦
    c α * (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
      (iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) (y (Fin.last d)) *
        ((2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
          (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) * gj ξ')))
  have hint_α : ∀ α ∈ multiIndicesEq (d + 1) (2 * m), Integrable (Fα α) volume := fun α _ ↦ by
    have htg := hasTemperateGrowth_tangentialMonomial (fun i : Fin d ↦ α i.castSucc)
      ((2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc))
    refine ((integrable_poissonIntegral_integrand hm hc hμ j (α (Fin.last d))
      (SchwartzMap.smulLeftCLM ℂ (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
          ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) gj) hy0).const_mul (c α)).congr
      (Eventually.of_forall fun ξ' ↦ ?_)
    dsimp only [Fα]; rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  have hint_0 : Integrable (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      (μ : ℂ) ^ (2 * m) * (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
        (poissonKernelSymbol hm c hc ξ' μ j (y (Fin.last d)) * gj ξ'))) volume := by
    simpa [iteratedDeriv_zero] using
      (integrable_poissonIntegral_integrand hm hc hμ j 0 gj hy0).const_mul ((μ : ℂ) ^ (2 * m))
  have hterm : ∀ α ∈ multiIndicesEq (d + 1) (2 * m),
      c α * poissonIntegral hm hc μ j (α (Fin.last d))
        (SchwartzMap.smulLeftCLM ℂ
          (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
            (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
              ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) gj) y =
      ∫ ξ', Fα α ξ' := fun α _ ↦ by
    have htg := hasTemperateGrowth_tangentialMonomial (fun i : Fin d ↦ α i.castSucc)
      ((2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc))
    simp only [Fα, poissonIntegral, appendCoordCLE_symm_snd,
      SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, integral_const_mul]
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ' ↦
    Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
      (((-1 : ℂ) ^ m * ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          c α * ((2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
            (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))) *
            iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j)
              (y (Fin.last d)) +
        (μ : ℂ) ^ (2 * m) * poissonKernelSymbol hm c hc ξ' μ j (y (Fin.last d))) * gj ξ')
  have hlhs : (-1 : ℂ) ^ m * ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * poissonIntegral hm hc μ j (α (Fin.last d))
          (SchwartzMap.smulLeftCLM ℂ
            (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
              (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
                ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) gj) y +
      (μ : ℂ) ^ (2 * m) * poissonIntegral hm hc μ j 0 gj y = ∫ ξ', G ξ' := by
    rw [Finset.sum_congr rfl hterm, ← integral_finset_sum_aux _ _ hint_α, ← integral_const_mul,
      show (μ : ℂ) ^ (2 * m) * poissonIntegral hm hc μ j 0 gj y =
        ∫ ξ' : EuclideanSpace ℝ (Fin d), (μ : ℂ) ^ (2 * m) *
          (Real.fourierChar (inner ℝ ξ' ((appendCoordCLE d).symm y).1) •
            (poissonKernelSymbol hm c hc ξ' μ j (y (Fin.last d)) * gj ξ')) from by
        simp only [poissonIntegral, iteratedDeriv_zero, appendCoordCLE_symm_snd,
          integral_const_mul],
      ← integral_add ((integrable_finset_sum_aux _ _ hint_α).const_mul _) hint_0]
    congr 1; funext ξ'
    simp only [Fα, G, Circle.smul_def, smul_eq_mul, add_mul, mul_add, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ by ring
    · ring
  rw [hlhs]
  have hzero : ∀ ξ' : EuclideanSpace ℝ (Fin d), G ξ' = 0 := fun ξ' ↦ by
    dsimp only [G]
    have hode := poissonKernelSymbol_ode hm hc ξ' hμ j (y (Fin.last d))
    simp_rw [← mul_assoc] at hode ⊢
    rw [hode, zero_mul, smul_zero]
  simp_rw [hzero, integral_zero]

/-- Vanishing Dirichlet boundary trace: for every multi-index `α` with `|α| < m` and every
`y' ∈ ℝ^d`, `∂^α (v - K_μ v)(y', t) → 0` as `t → 0⁺`. -/
theorem tendsto_coordMultiDeriv_sub_poissonCorrector {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α < m)
    (y' : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ coordMultiDeriv α (fun y ↦ v y - poissonCorrector hm hc μ v y)
        (appendCoord y' t)) (𝓝[>] 0) (𝓝 0) := by
  have hα_last : α (Fin.last d) < m := by
    have : α (Fin.last d) ≤ MultiIndex.degree α := by
      rw [MultiIndex.degree_def]
      exact Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  have happ_cont : Continuous (fun t : ℝ ↦ appendCoord y' t) := by
    have heq : (fun t : ℝ ↦ appendCoord y' t) = (appendCoordCLE d) ∘ (fun t : ℝ ↦ (y', t)) :=
      funext fun t ↦ (appendCoordCLE_apply (y', t)).symm
    rw [heq]
    exact (appendCoordCLE d).continuous.comp (continuous_const.prodMk continuous_id)
  have hv_tend : Tendsto (fun t : ℝ ↦ coordMultiDeriv α (v : _ → ℂ) (appendCoord y' t))
      (𝓝[>] 0) (𝓝 (coordMultiDeriv α (v : _ → ℂ) (appendCoord y' 0))) := by
    have hcont : Continuous (fun t : ℝ ↦ coordMultiDeriv α (v : _ → ℂ) (appendCoord y' t)) := by
      simp_rw [← coordMultiDerivSchwartz_apply]
      exact (coordMultiDerivSchwartz α v).continuous.comp happ_cont
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let mα : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ' ↦
    (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
      ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)
  let W : ℝ → ℂ := fun t ↦ ∑ j : Fin m,
    poissonIntegral hm hc μ j (α (Fin.last d))
      (SchwartzMap.smulLeftCLM ℂ mα
        (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))))
      (appendCoord y' t)
  have hw_tend : Tendsto W (𝓝[>] 0) (𝓝 (coordMultiDeriv α (v : _ → ℂ) (appendCoord y' 0))) := by
    have hcont_sum : ContinuousOn W (Ici (0 : ℝ)) := by
      have hsum_cont : ∀ (s : Finset (Fin m)) (F : Fin m → ℝ → ℂ),
          (∀ j ∈ s, ContinuousOn (F j) (Ici (0 : ℝ))) →
          ContinuousOn (fun t ↦ ∑ j ∈ s, F j t) (Ici (0 : ℝ)) := by
        intro s F hF; classical
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a s ha ih =>
          have hfn : (fun t ↦ ∑ j ∈ insert a s, F j t) = fun t ↦ F a t + ∑ j ∈ s, F j t :=
            funext fun t ↦ Finset.sum_insert ha
          rw [hfn]
          exact (hF a (Finset.mem_insert_self a s)).add
            (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
      refine hsum_cont Finset.univ _ fun j _ ↦ ?_
      exact (continuousOn_poissonIntegral_nonneg hm hc hμ j (α (Fin.last d)) _).comp
        happ_cont.continuousOn (fun t ht ↦ by simpa [appendCoord_last] using ht)
    have hval0 : W 0 = coordMultiDeriv α (v : _ → ℂ) (appendCoord y' 0) := by
      dsimp only [W]
      let j₀ : Fin m := ⟨α (Fin.last d), hα_last⟩
      have hterm0 : ∀ j : Fin m, j ≠ j₀ →
          poissonIntegral hm hc μ j (α (Fin.last d))
            (SchwartzMap.smulLeftCLM ℂ mα
              (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))))
            (appendCoord y' 0) = 0 := fun j hj ↦ by
        simp only [poissonIntegral, appendCoordCLE_symm_snd, appendCoord_last]
        have hne : α (Fin.last d) ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp_rw [iteratedDeriv_poissonKernelSymbol_zero hm hc _ hμ hα_last j,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul, smul_zero, integral_zero]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ hterm0 j hj)
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      let α' : MultiIndex d := fun i ↦ α i.castSucc
      let w₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
        sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j₀.val) v)
      have hfourier_eq : SchwartzMap.smulLeftCLM ℂ mα (𝓕 w₀) =
          𝓕 (coordMultiDerivSchwartz α' w₀) := by
        ext ξ'
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_tangentialMonomial _ _),
          smul_eq_mul, fourier_coordMultiDerivSchwartz_apply, coordFourierMonomial_def,
          monomialSymbol_def, MultiIndex.degree_def]
        simp [α', Complex.ofReal_prod, Complex.ofReal_pow]
      have hpi_eq : poissonIntegral hm hc μ j₀ (α (Fin.last d))
          (SchwartzMap.smulLeftCLM ℂ mα (𝓕 w₀)) (appendCoord y' 0) =
          coordMultiDerivSchwartz α' w₀ y' := by
        simp only [poissonIntegral, appendCoordCLE_symm_snd, appendCoord_last,
          iteratedDeriv_poissonKernelSymbol_zero hm hc _ hμ hα_last j₀, j₀, ↓reduceIte,
          one_mul, hfourier_eq]
        have hinv := (coordMultiDerivSchwartz α' w₀).continuous.fourierInv_fourier_eq
          (coordMultiDerivSchwartz α' w₀).integrable
          (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 (coordMultiDerivSchwartz α' w₀)).integrable)
        have h1 : (appendCoordCLE d).symm (appendCoord y' 0) = (y', 0) := by
          rw [← appendCoordCLE_apply (y', 0), (appendCoordCLE d).symm_apply_apply]
        rw [h1]
        have h2 : ∫ ξ' : EuclideanSpace ℝ (Fin d),
            Real.fourierChar (inner ℝ ξ' y') • (𝓕 (coordMultiDerivSchwartz α' w₀)) ξ' =
            𝓕⁻ (𝓕 (coordMultiDerivSchwartz α' w₀ : _ → ℂ)) y' := by
          rw [Real.fourierInv_eq, ← SchwartzMap.fourier_coe]
        rw [h2, hinv]
      rw [hpi_eq]
      have hslice_deriv : ∀ (l' : List (Fin d)) (u : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
          (z' : EuclideanSpace ℝ (Fin d)),
          TauCeti.coordinateDeriv l' (sliceSchwartz d 0 u : _ → ℂ) z' =
            TauCeti.coordinateDeriv (l'.map Fin.castSucc) (u : _ → ℂ) (appendCoord z' 0) := by
        intro l'; induction l' with
        | nil => intro u z'; simp [TauCeti.coordinateDeriv_nil]
        | cons i ls ih =>
          intro u z'
          simp only [List.map_cons, TauCeti.coordinateDeriv_cons]
          have hfun : TauCeti.coordinateDeriv ls (sliceSchwartz d 0 u : _ → ℂ) =
              (TauCeti.coordinateDeriv (ls.map Fin.castSucc) (u : _ → ℂ)) ∘
                (fun w' ↦ appendCoord w' 0) := funext (ih u)
          let ι : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
            (appendCoordCLE d).toContinuousLinearMap.comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)
          have hι_eq : (fun w' ↦ appendCoord w' 0) = ι :=
            funext fun w' ↦ by simp [ι, appendCoordCLE_apply]
          have hι_single : ι (EuclideanSpace.single i (1 : ℝ)) =
              EuclideanSpace.single i.castSucc (1 : ℝ) := by
            ext k; refine Fin.lastCases (by simp [ι, appendCoordCLE_apply, appendCoord_last,
              Fin.castSucc_ne_last i]) (fun r ↦ by
              simp [ι, appendCoordCLE_apply, appendCoord_castSucc, Fin.castSucc_inj]) k
          have hcd_u : DifferentiableAt ℝ
              (TauCeti.coordinateDeriv (ls.map Fin.castSucc) (u : _ → ℂ)) (ι z') := by
            have heq_u : TauCeti.coordinateDeriv (ls.map Fin.castSucc) (u : _ → ℂ) =
                (coordListDerivSchwartz (ls.map Fin.castSucc) u : _ → ℂ) :=
              funext fun x ↦ (coordListDerivSchwartz_apply _ u x).symm
            rw [heq_u]
            exact ((coordListDerivSchwartz (ls.map Fin.castSucc) u).smooth 1).differentiable
              one_ne_zero _
          rw [hfun, hι_eq, fderiv_comp z' hcd_u ι.differentiableAt,
            ContinuousLinearMap.comp_apply, ι.fderiv, hι_single]
          simp [ι, appendCoordCLE_apply]
      rw [coordMultiDerivSchwartz_apply, coordMultiDeriv_def, hslice_deriv]
      have hw0_eq : (coordMultiDerivSchwartz (Pi.single (Fin.last d) j₀.val) v : _ → ℂ) =
          TauCeti.coordinateDeriv (multiIndexCoordList (Pi.single (Fin.last d) j₀.val))
            (v : _ → ℂ) := funext fun x ↦ by rw [coordMultiDerivSchwartz_apply, coordMultiDeriv_def]
      rw [hw0_eq, ← TauCeti.coordinateDeriv_append, coordMultiDeriv_def]
      have hperm : ((multiIndexCoordList α').map Fin.castSucc ++
          multiIndexCoordList (Pi.single (Fin.last d) j₀.val)).Perm (multiIndexCoordList α) := by
        rw [List.perm_iff_count]; intro k
        rw [List.count_append, count_multiIndexCoordList, count_multiIndexCoordList]
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · have h0 : ((multiIndexCoordList α').map Fin.castSucc).count (Fin.last d) = 0 := by
            rw [List.count_eq_zero]; intro hmem
            rcases List.mem_map.1 hmem with ⟨i, _, hi⟩
            exact Fin.castSucc_ne_last i hi
          rw [h0, zero_add, Pi.single_eq_same]
        · rw [List.count_map_of_injective (multiIndexCoordList α') Fin.castSucc
              (Fin.castSucc_injective d) i,
            count_multiIndexCoordList, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
      exact coordinateDeriv_perm_eq hperm ((v.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
    rw [← hval0]
    exact (hcont_sum 0 (Set.mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hev : (fun t : ℝ ↦ coordMultiDeriv α (fun y ↦ v y - poissonCorrector hm hc μ v y)
        (appendCoord y' t)) =ᶠ[𝓝[>] 0]
      fun t ↦ coordMultiDeriv α (v : _ → ℂ) (appendCoord y' t) -
        ∑ j : Fin m,
          poissonIntegral hm hc μ j (α (Fin.last d))
            (SchwartzMap.smulLeftCLM ℂ
              (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
                (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
                  ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))
              (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v))))
            (appendCoord y' t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmem : appendCoord y' t ∈ (halfSpaceOpen d : Set _) := by
      simp [mem_halfSpaceOpen_iff, appendCoord_last, ht]
    have hfn : (fun y ↦ v y - poissonCorrector hm hc μ v y) =
        (v : _ → ℂ) - poissonCorrector hm hc μ v := rfl
    rw [hfn, coordMultiDeriv_sub α ((v.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
      ((contDiffOn_poissonCorrector hm hc hμ v (MultiIndex.degree α)).contDiffAt
        ((halfSpaceOpen d).isOpen.mem_nhds hmem)),
      coordMultiDeriv_poissonCorrector_eq hm hc hμ v α hmem]
  have hsub := hv_tend.sub hw_tend
  rw [sub_self] at hsub
  exact hsub.congr' hev.symm

end PoissonCorrector

end HigherOrderElliptic

end
