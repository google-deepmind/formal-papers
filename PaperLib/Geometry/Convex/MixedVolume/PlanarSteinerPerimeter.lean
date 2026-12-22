module

public import PaperLib.Geometry.Convex.MixedVolume.PlanarSupportApprox
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import TauCeti.Analysis.BoundedVariation.ParallelVolume

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Planar Mixed-Area Bilinearity, Steiner Formula, and Perimeter Equivalence

This module proves the smooth mixed-area integral formula for `C²_+` planar support bodies,
extends bilinearity (Minkowski additivity and nonnegative scaling homogeneity) of
`ConvexBody.planarMixedVolume` to arbitrary planar convex bodies by smooth approximation,
evaluates mixed area against closed disks in terms of `ConvexBody.cauchyPerimeter`, establishes
the planar Steiner polynomial area formula for outer parallel bodies, and identifies
`ConvexBody.cauchyPerimeter` with both the De Giorgi perimeter and the one-dimensional boundary
Euclidean Hausdorff measure for planar convex bodies with nonempty interior, under standard Lean
axioms.

## Main declarations

- `ConvexBody.planarMixedVolume_ofPlanarSupportFun`: integral formula for `planarMixedVolume` of
  two `C²_+` planar support bodies.
- `ConvexBody.planarMixedVolume_add_left`, `ConvexBody.planarMixedVolume_add_right`: Minkowski
  additivity of `ConvexBody.planarMixedVolume`.
- `ConvexBody.planarMixedVolume_smul_left`, `ConvexBody.planarMixedVolume_smul_right`: nonnegative
  scaling homogeneity of `ConvexBody.planarMixedVolume`.
- `ConvexBody.planarMixedVolume_closedBall_body`, `ConvexBody.planarMixedVolume_body_closedBall`:
  evaluation of planar mixed area against a closed disk via `ConvexBody.cauchyPerimeter`.
- `ConvexBody.measureReal_add_smul_closedBall_planar`: planar Steiner area formula for outer
  parallel bodies.
- `ConvexBody.cauchyPerimeter_eq_perimeter_toReal`,
  `ConvexBody.cauchyPerimeter_eq_euclideanHausdorffMeasure_frontier`: identification of planar
  Cauchy perimeter with De Giorgi perimeter and `1`-dimensional Euclidean Hausdorff measure of the
  frontier for convex bodies with nonempty interior.

## References

* Daoji Huang, June Huh, Daniel Soskin, Botong Wang, *Bounded ratios for Lorentzian matrices*,
  arXiv:2510.25030 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Pointwise Topology

namespace ConvexBody

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma eq_of_forall_innerSupportFun_planarDir_eq {K L : ConvexBody E₂}
    (h : ∀ θ : ℝ, K.innerSupportFun (planarDir θ) = L.innerSupportFun (planarDir θ)) :
    K = L := by
  refine eq_iff_supportFun_eq.mpr (funext fun f ↦ ?_)
  by_cases hf : f = 0
  · simp [hf]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let v : E₂ := (InnerProductSpace.toDual ℝ E₂).symm f
    have hv : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual ℝ E₂).symm.norm_map f
    obtain ⟨θ, hθ⟩ := exists_planarDir_of_norm_eq_one (u := ‖v‖⁻¹ • v) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hv ▸ hfn.le)),
        inv_mul_cancel₀ (hv ▸ hfn.ne')])
    have hf_eq : f = ‖v‖ • InnerProductSpace.toDual ℝ E₂ (planarDir θ) := by
      rw [hθ, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ (hv ▸ hfn.ne'), one_smul]
    rw [hf_eq, K.supportFun_smul_of_nonneg _ (norm_nonneg v),
      L.supportFun_smul_of_nonneg _ (norm_nonneg v),
      ← K.innerSupportFun_eq_supportFun_toDual, ← L.innerSupportFun_eq_supportFun_toDual, h θ]

private lemma ofPlanarSupportFun_add
    {h₁ : ℝ → ℝ} {hper₁ : ∀ θ, h₁ (θ + 2 * Real.pi) = h₁ θ} {hc2₁ : ContDiff ℝ 2 h₁}
    {hpos₁ : ∀ θ, 0 < h₁ θ} {hcurv₁ : ∀ θ, 0 < h₁ θ + deriv (deriv h₁) θ}
    {h₂ : ℝ → ℝ} {hper₂ : ∀ θ, h₂ (θ + 2 * Real.pi) = h₂ θ} {hc2₂ : ContDiff ℝ 2 h₂}
    {hpos₂ : ∀ θ, 0 < h₂ θ} {hcurv₂ : ∀ θ, 0 < h₂ θ + deriv (deriv h₂) θ} :
    ofPlanarSupportFun h₁ hper₁ hc2₁ hpos₁ hcurv₁ +
        ofPlanarSupportFun h₂ hper₂ hc2₂ hpos₂ hcurv₂ =
      ofPlanarSupportFun (fun θ ↦ h₁ θ + h₂ θ)
        (fun θ ↦ congrArg₂ (· + ·) (hper₁ θ) (hper₂ θ))
        (hc2₁.add hc2₂)
        (fun θ ↦ add_pos (hpos₁ θ) (hpos₂ θ))
        (fun θ ↦ by
          have hd₁ : Differentiable ℝ h₁ := hc2₁.differentiable (by norm_num)
          have hd₂ : Differentiable ℝ h₂ := hc2₂.differentiable (by norm_num)
          have hd'₁ : Differentiable ℝ (deriv h₁) :=
            (hc2₁.deriv' (n := 1)).differentiable (by norm_num)
          have hd'₂ : Differentiable ℝ (deriv h₂) :=
            (hc2₂.deriv' (n := 1)).differentiable (by norm_num)
          have hderiv : deriv (fun t ↦ h₁ t + h₂ t) = fun t ↦ deriv h₁ t + deriv h₂ t :=
            funext fun t ↦ deriv_fun_add (hd₁ t) (hd₂ t)
          rw [hderiv, deriv_fun_add (hd'₁ θ) (hd'₂ θ)]
          linarith [hcurv₁ θ, hcurv₂ θ]) := by
  refine eq_of_forall_innerSupportFun_planarDir_eq fun θ ↦ ?_
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
    ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_ofPlanarSupportFun_planarDir,
    innerSupportFun_ofPlanarSupportFun_planarDir,
    innerSupportFun_ofPlanarSupportFun_planarDir]

private lemma ofPlanarSupportFun_smul {c : ℝ} (hc : 0 < c)
    {h : ℝ → ℝ} {hper : ∀ θ, h (θ + 2 * Real.pi) = h θ} {hc2 : ContDiff ℝ 2 h}
    {hpos : ∀ θ, 0 < h θ} {hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ} :
    c • ofPlanarSupportFun h hper hc2 hpos hcurv =
      ofPlanarSupportFun (fun θ ↦ c * h θ)
        (fun θ ↦ congrArg (c * ·) (hper θ))
        (contDiff_const.mul hc2)
        (fun θ ↦ mul_pos hc (hpos θ))
        (fun θ ↦ by
          rw [deriv_const_mul_field' c, deriv_const_mul_field' c, ← mul_add]
          exact mul_pos hc (hcurv θ)) := by
  refine eq_of_forall_innerSupportFun_planarDir_eq fun θ ↦ ?_
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc.le,
    ← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_ofPlanarSupportFun_planarDir,
    innerSupportFun_ofPlanarSupportFun_planarDir]

private lemma translateBody_add_translateBody (v₁ v₂ : E₂) (K₁ K₂ : ConvexBody E₂) :
    K₁.translateBody v₁ + K₂.translateBody v₂ = (K₁ + K₂).translateBody (v₁ + v₂) := by
  apply ConvexBody.ext
  ext x
  simp only [coe_add, coe_translateBody, Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rw [← h]; abel⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
    exact ⟨v₁ + a, ⟨a, ha, rfl⟩, v₂ + b, ⟨b, hb, rfl⟩, by rw [← h]; abel⟩

private lemma smul_translateBody (c : ℝ) (v : E₂) (K : ConvexBody E₂) :
    c • K.translateBody v = (c • K).translateBody (c • v) := by
  apply ConvexBody.ext
  ext x
  simp only [coe_smul, coe_translateBody, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨c • a, ⟨a, ha, rfl⟩, by rw [← h, smul_add]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨v + a, ⟨a, ha, rfl⟩, by rw [← h, smul_add]⟩

private lemma zero_smul_convexBody (K : ConvexBody E₂) : (0 : ℝ) • K = 0 :=
  ConvexBody.ext (by rw [coe_smul, coe_zero]; exact Set.zero_smul_set K.nonempty)

private lemma closedBall_zero_one_eq_ofPlanarSupportFun :
    closedBall (0 : E₂) 1 zero_le_one =
      ofPlanarSupportFun (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ (rfl)) contDiff_const
        (fun _ ↦ zero_lt_one) (fun θ ↦ by simp) := by
  refine eq_of_forall_innerSupportFun_planarDir_eq fun θ ↦ ?_
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall, map_zero, zero_add, one_mul,
    LinearIsometryEquiv.norm_map, norm_planarDir, innerSupportFun_ofPlanarSupportFun_planarDir]

private lemma closedBall_eq_smul_translateBody (x₀ : E₂) {r : ℝ} (hr : 0 ≤ r) :
    closedBall x₀ r hr = (r • closedBall (0 : E₂) 1 zero_le_one).translateBody x₀ :=
  ConvexBody.ext (by
    rw [coe_closedBall, coe_translateBody, coe_smul, coe_closedBall,
      affinity_unitClosedBall hr x₀])

/-- Mixed area formula for two `C²_+` smooth planar support bodies. -/
theorem planarMixedVolume_ofPlanarSupportFun
    (h₁ : ℝ → ℝ) (hper₁ : ∀ θ, h₁ (θ + 2 * Real.pi) = h₁ θ) (hc2₁ : ContDiff ℝ 2 h₁)
    (hpos₁ : ∀ θ, 0 < h₁ θ) (hcurv₁ : ∀ θ, 0 < h₁ θ + deriv (deriv h₁) θ)
    (h₂ : ℝ → ℝ) (hper₂ : ∀ θ, h₂ (θ + 2 * Real.pi) = h₂ θ) (hc2₂ : ContDiff ℝ 2 h₂)
    (hpos₂ : ∀ θ, 0 < h₂ θ) (hcurv₂ : ∀ θ, 0 < h₂ θ + deriv (deriv h₂) θ) :
    planarMixedVolume
      (ofPlanarSupportFun h₁ hper₁ hc2₁ hpos₁ hcurv₁)
      (ofPlanarSupportFun h₂ hper₂ hc2₂ hpos₂ hcurv₂) =
      (1 / 2 : ℝ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (h₁ θ * h₂ θ - deriv h₁ θ * deriv h₂ θ) := by
  have hd₁ : Differentiable ℝ h₁ := hc2₁.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ h₂ := hc2₂.differentiable (by norm_num)
  have hcont₁ : Continuous h₁ := hc2₁.continuous
  have hcont₂ : Continuous h₂ := hc2₂.continuous
  have hcont₁' : Continuous (deriv h₁) := (hc2₁.deriv' (n := 1)).continuous
  have hcont₂' : Continuous (deriv h₂) := (hc2₂.deriv' (n := 1)).continuous
  have hderiv : ∀ θ : ℝ, deriv (fun t ↦ h₁ t + h₂ t) θ = deriv h₁ θ + deriv h₂ θ :=
    fun θ ↦ deriv_fun_add (hd₁ θ) (hd₂ θ)
  have hi₁₂ : IntervalIntegrable (fun θ ↦ (h₁ θ + h₂ θ) ^ 2 - (deriv h₁ θ + deriv h₂ θ) ^ 2)
      volume 0 (2 * Real.pi) :=
    (((hcont₁.add hcont₂).pow 2).sub ((hcont₁'.add hcont₂').pow 2)).intervalIntegrable 0 _
  have hi₁ : IntervalIntegrable (fun θ ↦ h₁ θ ^ 2 - deriv h₁ θ ^ 2) volume 0 (2 * Real.pi) :=
    ((hcont₁.pow 2).sub (hcont₁'.pow 2)).intervalIntegrable 0 _
  have hi₂ : IntervalIntegrable (fun θ ↦ h₂ θ ^ 2 - deriv h₂ θ ^ 2) volume 0 (2 * Real.pi) :=
    ((hcont₂.pow 2).sub (hcont₂'.pow 2)).intervalIntegrable 0 _
  rw [planarMixedVolume_def, ofPlanarSupportFun_add,
    measureReal_ofPlanarSupportFun (fun θ ↦ h₁ θ + h₂ θ),
    measureReal_ofPlanarSupportFun h₁, measureReal_ofPlanarSupportFun h₂]
  simp_rw [hderiv]
  have hcomb :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((h₁ θ + h₂ θ) ^ 2 - (deriv h₁ θ + deriv h₂ θ) ^ 2)) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (h₁ θ ^ 2 - deriv h₁ θ ^ 2)) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (h₂ θ ^ 2 - deriv h₂ θ ^ 2)) =
      2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h₁ θ * h₂ θ - deriv h₁ θ * deriv h₂ θ) := by
    rw [← intervalIntegral.integral_sub hi₁₂ hi₁,
      ← intervalIntegral.integral_sub (hi₁₂.sub hi₁) hi₂,
      ← intervalIntegral.integral_const_mul (2 : ℝ)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  have hlin : ∀ a b c : ℝ,
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * a - (1 / 2 : ℝ) * b - (1 / 2 : ℝ) * c) =
        (1 / 4 : ℝ) * (a - b - c) := fun _ _ _ ↦ by ring
  rw [hlin, hcomb]
  ring

/-- Minkowski additivity of `ConvexBody.planarMixedVolume` in the left argument. -/
theorem planarMixedVolume_add_left (K₁ K₂ L : ConvexBody E₂) :
    planarMixedVolume (K₁ + K₂) L = planarMixedVolume K₁ L + planarMixedVolume K₂ L := by
  obtain ⟨v₁, hv₁⟩ := K₁.nonempty
  obtain ⟨v₂, hv₂⟩ := K₂.nonempty
  obtain ⟨vL, hvL⟩ := L.nonempty
  let K₁' : ConvexBody E₂ := K₁.translateBody (-v₁)
  let K₂' : ConvexBody E₂ := K₂.translateBody (-v₂)
  let L' : ConvexBody E₂ := L.translateBody (-vL)
  have h0₁ : (0 : E₂) ∈ K₁' := by simpa [K₁'] using hv₁
  have h0₂ : (0 : E₂) ∈ K₂' := by simpa [K₂'] using hv₂
  have h0L : (0 : E₂) ∈ L' := by simpa [L'] using hvL
  obtain ⟨Aseq, hAseq, htA⟩ := exists_tendsto_ofPlanarSupportFun K₁' h0₁
  obtain ⟨Bseq, hBseq, htB⟩ := exists_tendsto_ofPlanarSupportFun K₂' h0₂
  obtain ⟨Cseq, hCseq, htC⟩ := exists_tendsto_ofPlanarSupportFun L' h0L
  have hseq_eq : ∀ m : ℕ,
      planarMixedVolume (Aseq m + Bseq m) (Cseq m) =
        planarMixedVolume (Aseq m) (Cseq m) + planarMixedVolume (Bseq m) (Cseq m) := by
    intro m
    obtain ⟨hA, hperA, hc2A, hposA, hcurvA, hAm⟩ := hAseq m
    obtain ⟨hB, hperB, hc2B, hposB, hcurvB, hBm⟩ := hBseq m
    obtain ⟨hC, hperC, hc2C, hposC, hcurvC, hCm⟩ := hCseq m
    rw [hAm, hBm, hCm, ofPlanarSupportFun_add,
      planarMixedVolume_ofPlanarSupportFun,
      planarMixedVolume_ofPlanarSupportFun,
      planarMixedVolume_ofPlanarSupportFun]
    have hdA : Differentiable ℝ hA := hc2A.differentiable (by norm_num)
    have hdB : Differentiable ℝ hB := hc2B.differentiable (by norm_num)
    have hcontA : Continuous hA := hc2A.continuous
    have hcontB : Continuous hB := hc2B.continuous
    have hcontC : Continuous hC := hc2C.continuous
    have hcontA' : Continuous (deriv hA) := (hc2A.deriv' (n := 1)).continuous
    have hcontB' : Continuous (deriv hB) := (hc2B.deriv' (n := 1)).continuous
    have hcontC' : Continuous (deriv hC) := (hc2C.deriv' (n := 1)).continuous
    have hderiv : ∀ θ : ℝ, deriv (fun t ↦ hA t + hB t) θ = deriv hA θ + deriv hB θ :=
      fun θ ↦ deriv_fun_add (hdA θ) (hdB θ)
    have hiAC : IntervalIntegrable (fun θ ↦ hA θ * hC θ - deriv hA θ * deriv hC θ)
        volume 0 (2 * Real.pi) :=
      ((hcontA.mul hcontC).sub (hcontA'.mul hcontC')).intervalIntegrable 0 _
    have hiBC : IntervalIntegrable (fun θ ↦ hB θ * hC θ - deriv hB θ * deriv hC θ)
        volume 0 (2 * Real.pi) :=
      ((hcontB.mul hcontC).sub (hcontB'.mul hcontC')).intervalIntegrable 0 _
    simp_rw [hderiv]
    rw [← mul_add, ← intervalIntegral.integral_add hiAC hiBC]
    refine congrArg ((1 / 2 : ℝ) * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    ring
  have htAB : Tendsto (fun m ↦ Aseq m + Bseq m) atTop (𝓝 (K₁' + K₂')) := htA.add htB
  have ht_lhs : Tendsto (fun m ↦ planarMixedVolume (Aseq m + Bseq m) (Cseq m)) atTop
      (𝓝 (planarMixedVolume (K₁' + K₂') L')) :=
    (continuous_planarMixedVolume.tendsto (K₁' + K₂', L')).comp (htAB.prodMk_nhds htC)
  have ht_rhs : Tendsto
      (fun m ↦ planarMixedVolume (Aseq m) (Cseq m) + planarMixedVolume (Bseq m) (Cseq m))
      atTop (𝓝 (planarMixedVolume K₁' L' + planarMixedVolume K₂' L')) :=
    ((continuous_planarMixedVolume.tendsto (K₁', L')).comp (htA.prodMk_nhds htC)).add
      ((continuous_planarMixedVolume.tendsto (K₂', L')).comp (htB.prodMk_nhds htC))
  have hprime : planarMixedVolume (K₁' + K₂') L' =
      planarMixedVolume K₁' L' + planarMixedVolume K₂' L' :=
    tendsto_nhds_unique (ht_lhs.congr hseq_eq) ht_rhs
  have h12 : planarMixedVolume (K₁' + K₂') L' = planarMixedVolume (K₁ + K₂) L := by
    dsimp only [K₁', K₂', L']
    rw [translateBody_add_translateBody, planarMixedVolume_translateBody_left,
      planarMixedVolume_translateBody_right]
  have h1 : planarMixedVolume K₁' L' = planarMixedVolume K₁ L := by
    dsimp only [K₁', L']
    rw [planarMixedVolume_translateBody_left, planarMixedVolume_translateBody_right]
  have h2 : planarMixedVolume K₂' L' = planarMixedVolume K₂ L := by
    dsimp only [K₂', L']
    rw [planarMixedVolume_translateBody_left, planarMixedVolume_translateBody_right]
  rw [← h12, ← h1, ← h2]
  exact hprime

/-- Minkowski additivity of `ConvexBody.planarMixedVolume` in the right argument. -/
theorem planarMixedVolume_add_right (K L₁ L₂ : ConvexBody E₂) :
    planarMixedVolume K (L₁ + L₂) = planarMixedVolume K L₁ + planarMixedVolume K L₂ := by
  rw [planarMixedVolume_comm, planarMixedVolume_add_left,
    planarMixedVolume_comm L₁ K, planarMixedVolume_comm L₂ K]

/-- Nonnegative scaling homogeneity of `ConvexBody.planarMixedVolume` in the left argument. -/
theorem planarMixedVolume_smul_left {c : ℝ} (hc : 0 ≤ c) (K L : ConvexBody E₂) :
    planarMixedVolume (c • K) L = c * planarMixedVolume K L := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul_convexBody, planarMixedVolume_zero_left, zero_mul]
  · obtain ⟨vK, hvK⟩ := K.nonempty
    obtain ⟨vL, hvL⟩ := L.nonempty
    let K' : ConvexBody E₂ := K.translateBody (-vK)
    let L' : ConvexBody E₂ := L.translateBody (-vL)
    have h0K : (0 : E₂) ∈ K' := by simpa [K'] using hvK
    have h0L : (0 : E₂) ∈ L' := by simpa [L'] using hvL
    obtain ⟨Aseq, hAseq, htA⟩ := exists_tendsto_ofPlanarSupportFun K' h0K
    obtain ⟨Bseq, hBseq, htB⟩ := exists_tendsto_ofPlanarSupportFun L' h0L
    have hseq_eq : ∀ m : ℕ,
        planarMixedVolume (c • Aseq m) (Bseq m) =
          c * planarMixedVolume (Aseq m) (Bseq m) := by
      intro m
      obtain ⟨hA, hperA, hc2A, hposA, hcurvA, hAm⟩ := hAseq m
      obtain ⟨hB, hperB, hc2B, hposB, hcurvB, hBm⟩ := hBseq m
      rw [hAm, hBm, ofPlanarSupportFun_smul hc_pos,
        planarMixedVolume_ofPlanarSupportFun, planarMixedVolume_ofPlanarSupportFun]
      simp_rw [deriv_const_mul_field' c]
      have hconst :
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (c * hA θ * hB θ - c * deriv hA θ * deriv hB θ) =
            c * ∫ θ in (0 : ℝ)..(2 * Real.pi), (hA θ * hB θ - deriv hA θ * deriv hB θ) := by
        rw [← intervalIntegral.integral_const_mul c]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        ring
      rw [hconst]
      ring
    have htcA : Tendsto (fun m ↦ c • Aseq m) atTop (𝓝 (c • K')) :=
      tendsto_const_nhds.smul htA
    have ht_lhs : Tendsto (fun m ↦ planarMixedVolume (c • Aseq m) (Bseq m)) atTop
        (𝓝 (planarMixedVolume (c • K') L')) :=
      (continuous_planarMixedVolume.tendsto (c • K', L')).comp (htcA.prodMk_nhds htB)
    have ht_rhs : Tendsto (fun m ↦ c * planarMixedVolume (Aseq m) (Bseq m)) atTop
        (𝓝 (c * planarMixedVolume K' L')) :=
      ((continuous_planarMixedVolume.tendsto (K', L')).comp (htA.prodMk_nhds htB)).const_mul c
    have hprime : planarMixedVolume (c • K') L' = c * planarMixedVolume K' L' :=
      tendsto_nhds_unique (ht_lhs.congr hseq_eq) ht_rhs
    have h_lhs : planarMixedVolume (c • K') L' = planarMixedVolume (c • K) L := by
      dsimp only [K', L']
      rw [smul_translateBody, planarMixedVolume_translateBody_left,
        planarMixedVolume_translateBody_right]
    have h_rhs : planarMixedVolume K' L' = planarMixedVolume K L := by
      dsimp only [K', L']
      rw [planarMixedVolume_translateBody_left, planarMixedVolume_translateBody_right]
    rw [← h_lhs, ← h_rhs]
    exact hprime

/-- Nonnegative scaling homogeneity of `ConvexBody.planarMixedVolume` in the right argument. -/
theorem planarMixedVolume_smul_right {c : ℝ} (hc : 0 ≤ c) (K L : ConvexBody E₂) :
    planarMixedVolume K (c • L) = c * planarMixedVolume K L := by
  rw [planarMixedVolume_comm, planarMixedVolume_smul_left hc, planarMixedVolume_comm]

private lemma planarMixedVolume_unitBall_body (A : ConvexBody E₂) :
    planarMixedVolume (closedBall (0 : E₂) 1 zero_le_one) A =
      (1 / 2 : ℝ) * A.cauchyPerimeter := by
  obtain ⟨vA, hvA⟩ := A.nonempty
  let A' : ConvexBody E₂ := A.translateBody (-vA)
  have h0A : (0 : E₂) ∈ A' := by simpa [A'] using hvA
  obtain ⟨Aseq, hAseq, htA⟩ := exists_tendsto_ofPlanarSupportFun A' h0A
  have hseq_eq : ∀ m : ℕ,
      planarMixedVolume (closedBall (0 : E₂) 1 zero_le_one) (Aseq m) =
        (1 / 2 : ℝ) * (Aseq m).cauchyPerimeter := by
    intro m
    obtain ⟨hA, hperA, hc2A, hposA, hcurvA, hAm⟩ := hAseq m
    rw [hAm, closedBall_zero_one_eq_ofPlanarSupportFun, planarMixedVolume_ofPlanarSupportFun,
      cauchyPerimeter_def]
    simp only [deriv_const', zero_mul, sub_zero, one_mul,
      innerSupportFun_ofPlanarSupportFun_planarDir]
  have ht_lhs : Tendsto (fun m ↦ planarMixedVolume (closedBall (0 : E₂) 1 zero_le_one) (Aseq m))
      atTop (𝓝 (planarMixedVolume (closedBall (0 : E₂) 1 zero_le_one) A')) :=
    (continuous_planarMixedVolume.tendsto (closedBall (0 : E₂) 1 zero_le_one, A')).comp
      (tendsto_const_nhds.prodMk_nhds htA)
  have ht_rhs : Tendsto (fun m ↦ (1 / 2 : ℝ) * (Aseq m).cauchyPerimeter) atTop
      (𝓝 ((1 / 2 : ℝ) * A'.cauchyPerimeter)) :=
    ((continuous_cauchyPerimeter.tendsto A').comp htA).const_mul (1 / 2 : ℝ)
  have hprime : planarMixedVolume (closedBall (0 : E₂) 1 zero_le_one) A' =
      (1 / 2 : ℝ) * A'.cauchyPerimeter :=
    tendsto_nhds_unique (ht_lhs.congr hseq_eq) ht_rhs
  dsimp only [A'] at hprime
  simpa only [planarMixedVolume_translateBody_right, cauchyPerimeter_translateBody] using hprime

/-- The planar mixed area of a closed disk of radius `r ≥ 0` and any convex body `A` equals
`(r / 2) * A.cauchyPerimeter`. -/
theorem planarMixedVolume_closedBall_body (x₀ : E₂) {r : ℝ} (hr : 0 ≤ r) (A : ConvexBody E₂) :
    planarMixedVolume (closedBall x₀ r hr) A = (r / 2 : ℝ) * A.cauchyPerimeter := by
  rw [closedBall_eq_smul_translateBody x₀ hr, planarMixedVolume_translateBody_left,
    planarMixedVolume_smul_left hr, planarMixedVolume_unitBall_body]
  ring

/-- The planar mixed area of any convex body `A` and a closed disk of radius `r ≥ 0` equals
`(r / 2) * A.cauchyPerimeter`. -/
theorem planarMixedVolume_body_closedBall (A : ConvexBody E₂) (x₀ : E₂) {r : ℝ} (hr : 0 ≤ r) :
    planarMixedVolume A (closedBall x₀ r hr) = (r / 2 : ℝ) * A.cauchyPerimeter := by
  rw [planarMixedVolume_comm, planarMixedVolume_closedBall_body]

/-- **Planar Steiner formula**: the area of the closed `t`-parallel body `A + t • B(0, 1)` for
`t ≥ 0` is `volume.real A + t * A.cauchyPerimeter + π * t ^ 2`. -/
theorem measureReal_add_smul_closedBall_planar (A : ConvexBody E₂) {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((A : Set E₂) + t • Metric.closedBall (0 : E₂) 1) =
      volume.real (A : Set E₂) + t * A.cauchyPerimeter + Real.pi * t ^ 2 := by
  let B : ConvexBody E₂ := closedBall (0 : E₂) t ht
  have hset : (A : Set E₂) + t • Metric.closedBall (0 : E₂) 1 =
      ((A + B : ConvexBody E₂) : Set E₂) := by
    simp only [B, coe_add, coe_closedBall, smul_unitClosedBall_of_nonneg ht]
  have hmix := planarMixedVolume_def A B
  have hAB : planarMixedVolume A B = (t / 2 : ℝ) * A.cauchyPerimeter :=
    planarMixedVolume_body_closedBall A 0 ht
  have hBB : volume.real (B : Set E₂) = Real.pi * t ^ 2 := by
    dsimp only [B]
    rw [← planarMixedVolume_self, planarMixedVolume_closedBall_self 0 ht]
  rw [hset]
  linarith

/-- For a planar convex body `A` with nonempty interior, `A.cauchyPerimeter` equals the real value
of its De Giorgi perimeter. -/
theorem cauchyPerimeter_eq_perimeter_toReal {A : ConvexBody E₂}
    (hAi : (interior (A : Set E₂)).Nonempty) :
    A.cauchyPerimeter =
      (TauCeti.perimeter volume (⊤ : TopologicalSpace.Opens E₂) (A : Set E₂)).toReal := by
  have h1 : HasDerivWithinAt
      (fun t : ℝ ↦ volume.real ((A : Set E₂) + t • Metric.closedBall (0 : E₂) 1))
      (TauCeti.perimeter volume (⊤ : TopologicalSpace.Opens E₂) (A : Set E₂)).toReal
      (Ici 0) 0 :=
    A.convex.hasDerivWithinAt_measureReal_add_smul_closedBall (μ := volume) A.isCompact hAi
  have hp : HasDerivAt
      (fun t : ℝ ↦ volume.real (A : Set E₂) + t * A.cauchyPerimeter + Real.pi * t ^ 2)
      A.cauchyPerimeter 0 := by
    refine (((hasDerivAt_const (0 : ℝ) (volume.real (A : Set E₂))).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const A.cauchyPerimeter)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul Real.pi)).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from (rfl), pow_one]
    ring
  have h2 : HasDerivWithinAt
      (fun t : ℝ ↦ volume.real ((A : Set E₂) + t • Metric.closedBall (0 : E₂) 1))
      A.cauchyPerimeter (Ici 0) 0 :=
    hp.hasDerivWithinAt.congr
      (fun t ht ↦ measureReal_add_smul_closedBall_planar A ht)
      (measureReal_add_smul_closedBall_planar A le_rfl)
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) h2 h1

/-- For a planar convex body `A` with nonempty interior, `A.cauchyPerimeter` equals the real
value of the `1`-dimensional Euclidean Hausdorff measure of its topological frontier. -/
theorem cauchyPerimeter_eq_euclideanHausdorffMeasure_frontier {A : ConvexBody E₂}
    (hAi : (interior (A : Set E₂)).Nonempty) :
    A.cauchyPerimeter = ((μHE[1] : Measure E₂) (frontier (A : Set E₂))).toReal := by
  have hper := A.convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hAi
  rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by decide] at hper
  exact (cauchyPerimeter_eq_perimeter_toReal hAi).trans (congrArg ENNReal.toReal hper)

end ConvexBody
