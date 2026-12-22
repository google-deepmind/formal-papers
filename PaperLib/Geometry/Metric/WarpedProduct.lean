/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.MetricSpace.GeodesicPath

/-!
# Metric Warped Products of Geodesic Spaces

This module develops the metric warped product $B \times_g F$ of geodesic metric spaces
$(B, d_B)$ and $(F, d_F)$ warped by a continuous positive function $g : B \to (0, \infty)$,
following Burago–Burago–Ivanov (§3.6.4), Alexander–Bishop (1998), and Chen (1999,
Proposition 3.1 and Lemma 3.2), proved unconditionally under standard Lean axioms.

Given a curve $\gamma = (\rho, m) : [0, 1] \to B \times F$, we extend its projections constantly
outside $[0, 1]$ via `Set.IccExtend` and define its warped speed
$\sqrt{g(\rho(t))^2 |m'|(t)^2 + |\rho'|(t)^2}$ using `TauCeti.metricDerivative`, its warped
length `Metric.warpedCurveLength`, and the infimal warped distance `Metric.warpedProdDist` over
Lipschitz curves on `unitInterval`.

## Main definitions

- `Metric.warpedCurveSpeed`: pointwise warped speed of a curve in `B × F`.
- `Metric.warpedCurveLength`: warped length of a curve in `B × F`, obtained by integrating
  `Metric.warpedCurveSpeed` over `[0, 1]`.
- `Metric.concatUnitInterval`: double-speed concatenation of two curves on `unitInterval`.
- `Metric.warpedProdDist`: infimal warped curve length over Lipschitz curves joining two points
  of `B × F`.
- `Metric.warpedProdMetricSpace`: genuine `MetricSpace (B × F)` structure whose distance is
  `Metric.warpedProdDist` and whose underlying topology is definitionally the product topology.

## Main results

- `Metric.intervalIntegrable_warpedCurveSpeed`, `Metric.dist_fst_le_warpedCurveLength_of_mem`,
  `Metric.mul_dist_snd_le_warpedCurveLength`, `Metric.warpedCurveLength_reverse`,
  `Metric.warpedCurveLength_concat`: integrability, base and fiber lower bounds, time-reversal
  invariance, and concatenation additivity of warped curve length.
- `Metric.warpedProdDist_nonneg`, `Metric.warpedProdDist_self`, `Metric.warpedProdDist_comm`,
  `Metric.warpedProdDist_triangle`, `Metric.warpedProdDist_eq_zero_iff`,
  `Metric.isOpen_iff_warpedProdDist`: metric axioms and product-topology equivalence for
  `Metric.warpedProdDist`.
- `Metric.warpedProdDist_same_snd`, `Metric.warpedProdDist_same_fst_le`,
  `Metric.warpedProdDist_same_fst_ge_of_lipschitzWith`: horizontal fiber isometry and vertical
  upper and quantitative Lipschitz lower bounds.
- `Metric.isGeodesicSpace_of_convex`, `Metric.isGeodesicSpace_Ioi_zero`,
  `Metric.warpedCurveLength_eq_deriv_Ioi`: geodesic structure of convex subsets and
  `Set.Ioi (0 : ℝ)`, and identification of the fiber metric derivative with the classical
  derivative.

## References

- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, American Mathematical Society, 2001, §3.6.4, doi:10.1090/gsm/033.
- S. B. Alexander and R. L. Bishop, *Warped products of Hadamard spaces*, Manuscripta
  Mathematica 96 (1998), 487–505, doi:10.1007/s002290050078.
- C.-H. Chen, *Warped products of metric spaces of curvature bounded from above*, Transactions of
  the American Mathematical Society 351 (1999), 4727–4740, doi:10.1090/s0002-9947-99-02154-6.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, 1999, doi:10.1007/978-3-662-12494-9.
* Luca Lombardini, Francesco Rossi, *Obstructions to extension of Wasserstein distances for
  variable masses*, arXiv:2112.04763 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval Interval

namespace Metric

/-! ### Private Metric-Derivative and Clamped-Extension Helpers -/

private lemma lipschitzWith_IccExtend {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0}
    {γ : unitInterval → X} (hγ : LipschitzWith K γ) :
    LipschitzWith K (Set.IccExtend zero_le_one γ) := by
  have h : Set.IccExtend zero_le_one γ = γ ∘ Set.projIcc 0 1 zero_le_one := by
    ext t; exact Set.IccExtend_apply zero_le_one γ t
  rw [h]
  simpa only [mul_one] using hγ.comp (LipschitzWith.projIcc zero_le_one)

private lemma lipschitzWith_IccExtend_fst {B F : Type*} [PseudoMetricSpace B] [PseudoMetricSpace F]
    {K : ℝ≥0} {γ : unitInterval → B × F} (hγ : LipschitzWith K γ) :
    LipschitzWith K (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) := by
  simpa only [one_mul] using lipschitzWith_IccExtend (LipschitzWith.prod_fst.comp hγ)

private lemma lipschitzWith_IccExtend_snd {B F : Type*} [PseudoMetricSpace B] [PseudoMetricSpace F]
    {K : ℝ≥0} {γ : unitInterval → B × F} (hγ : LipschitzWith K γ) :
    LipschitzWith K (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) := by
  simpa only [one_mul] using lipschitzWith_IccExtend (LipschitzWith.prod_snd.comp hγ)

private lemma metricDerivative_toReal_le_of_lipschitzWith {X : Type*} [PseudoEMetricSpace X]
    {K : ℝ≥0} {φ : ℝ → X} (hφ : LipschitzWith K φ) (t : ℝ) :
    (TauCeti.metricDerivative φ t).toReal ≤ (K : ℝ) :=
  ENNReal.toReal_le_of_le_ofReal K.coe_nonneg
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hφ.metricDerivative_le t)

private lemma metricDerivative_const {X : Type*} [PseudoEMetricSpace X] (x : X) (t : ℝ) :
    TauCeti.metricDerivative (fun _ : ℝ ↦ x) t = 0 :=
  nonpos_iff_eq_zero.mp <| by
    simpa only [ENNReal.coe_zero] using (LipschitzWith.const x).metricDerivative_le t

private lemma metricDerivative_congr_eventuallyEq {X : Type*} [PseudoEMetricSpace X]
    {γ₁ γ₂ : ℝ → X} {t : ℝ} (h : γ₁ =ᶠ[𝓝 t] γ₂) :
    TauCeti.metricDerivative γ₁ t = TauCeti.metricDerivative γ₂ t := by
  simp only [TauCeti.metricDerivative_def]
  have ht : γ₁ t = γ₂ t := h.self_of_nhds
  refine Filter.limsup_congr ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs, ht]

private lemma metricDerivative_comp_affine {X : Type*} [PseudoEMetricSpace X]
    {a : ℝ} (ha : a ≠ 0) (φ : ℝ → X) (b t : ℝ) :
    TauCeti.metricDerivative (fun r ↦ φ (a * r + b)) t =
      ‖a‖ₑ * TauCeti.metricDerivative φ (a * t + b) := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
  have he_apply (r : ℝ) : e r = a * r + b := rfl
  have ha0 : ‖a‖ₑ ≠ 0 := by simp [ha]
  have hatop : ‖a‖ₑ ≠ ⊤ := eNorm_ne_top
  have hed (s : ℝ) : edist (e s) (e t) = ‖a‖ₑ * edist s t := by
    rw [he_apply, he_apply, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub,
      show a * s + b - (a * t + b) = a * (s - t) by ring, eNorm_mul]
  have hquot (s : ℝ) :
      edist (φ (a * s + b)) (φ (a * t + b)) / edist s t =
        ‖a‖ₑ * (edist (φ (e s)) (φ (e t)) / edist (e s) (e t)) := by
    rw [hed s, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop), ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel ha0 hatop, one_mul]
    rfl
  rw [TauCeti.metricDerivative_def, TauCeti.metricDerivative_def]
  simp_rw [hquot]
  rw [ENNReal.limsup_const_mul_of_ne_top hatop, ← he_apply t, ← e.map_punctured_nhds_eq t]
  rfl

private lemma exists_geodesic_lipschitz {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (x y : X) :
    ∃ γ : unitInterval → X, LipschitzWith (dist x y).toNNReal γ ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨γ, hγ, h0, h1⟩ := TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths x y
  refine ⟨γ, LipschitzWith.of_dist_le_mul fun s t ↦ ?_, h0, h1⟩
  rw [(TauCeti.mem_geodesicPaths_iff.mp hγ) s t, h0, h1, Real.coe_toNNReal _ dist_nonneg,
    Subtype.dist_eq, Real.dist_eq, mul_comm]

/-! ### Warped Curve Speed, Length, Concatenation, and Distance -/

section BasicDefs

variable {B F : Type*} [PseudoMetricSpace B] [PseudoMetricSpace F]

/-- Pointwise warped speed of a curve `γ : unitInterval → B × F` at time `t : ℝ` with respect to a
warping function `g : B → ℝ`, computed from the metric derivatives of the clamped extensions of the
base and fiber projections. -/
@[expose]
noncomputable def warpedCurveSpeed (g : B → ℝ) (γ : unitInterval → B × F) (t : ℝ) : ℝ :=
  Real.sqrt
    (g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t) ^ 2 *
      (TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) t).toReal ^ 2 +
      (TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) t).toReal ^ 2)

/-- Definitional formula for `Metric.warpedCurveSpeed`. -/
theorem warpedCurveSpeed_def (g : B → ℝ) (γ : unitInterval → B × F) (t : ℝ) :
    warpedCurveSpeed g γ t =
      Real.sqrt
        (g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t) ^ 2 *
          (TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) t).toReal ^ 2 +
          (TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) t).toReal ^ 2) :=
  rfl

/-- The warped speed of any curve is nonnegative everywhere. -/
theorem warpedCurveSpeed_nonneg (g : B → ℝ) (γ : unitInterval → B × F) (t : ℝ) :
    0 ≤ warpedCurveSpeed g γ t :=
  Real.sqrt_nonneg _

/-- Warped length of a curve `γ : unitInterval → B × F` with respect to a warping function
`g : B → ℝ`, given by integrating `Metric.warpedCurveSpeed` over `[0, 1]`. -/
@[expose]
noncomputable def warpedCurveLength (g : B → ℝ) (γ : unitInterval → B × F) : ℝ :=
  ∫ t in (0 : ℝ)..1, warpedCurveSpeed g γ t

/-- Definitional formula for `Metric.warpedCurveLength`. -/
theorem warpedCurveLength_def (g : B → ℝ) (γ : unitInterval → B × F) :
    warpedCurveLength g γ = ∫ t in (0 : ℝ)..1, warpedCurveSpeed g γ t :=
  rfl

/-- Warped product distance between two points `p, q : B × F`, defined as the infimum of the warped
lengths of all Lipschitz curves `γ : unitInterval → B × F` joining `p` to `q`. -/
@[expose]
noncomputable def warpedProdDist (g : B → ℝ) (p q : B × F) : ℝ :=
  sInf {L : ℝ | ∃ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) ∧
    γ 0 = p ∧ γ 1 = q ∧ L = warpedCurveLength g γ}

/-- Definitional formula for `Metric.warpedProdDist`. -/
theorem warpedProdDist_def (g : B → ℝ) (p q : B × F) :
    warpedProdDist g p q =
      sInf {L : ℝ | ∃ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) ∧
        γ 0 = p ∧ γ 1 = q ∧ L = warpedCurveLength g γ} :=
  rfl

/-- Concatenation of two curves `γ₁, γ₂ : unitInterval → X`, traversing `γ₁` at double speed on
`[0, 1/2]` and `γ₂` at double speed on `[1/2, 1]`. -/
@[expose]
noncomputable def concatUnitInterval {X : Type*} (γ₁ γ₂ : unitInterval → X) (t : unitInterval) :
    X :=
  if (t : ℝ) ≤ 1 / 2 then Set.IccExtend zero_le_one γ₁ (2 * (t : ℝ))
  else Set.IccExtend zero_le_one γ₂ (2 * (t : ℝ) - 1)

/-- Definitional formula for `Metric.concatUnitInterval`. -/
theorem concatUnitInterval_def {X : Type*} (γ₁ γ₂ : unitInterval → X) (t : unitInterval) :
    concatUnitInterval γ₁ γ₂ t =
      if (t : ℝ) ≤ 1 / 2 then Set.IccExtend zero_le_one γ₁ (2 * (t : ℝ))
      else Set.IccExtend zero_le_one γ₂ (2 * (t : ℝ) - 1) :=
  rfl

/-- The concatenation of `γ₁` and `γ₂` starts at `γ₁ 0`. -/
@[simp]
theorem concatUnitInterval_zero {X : Type*} (γ₁ γ₂ : unitInterval → X) :
    concatUnitInterval γ₁ γ₂ 0 = γ₁ 0 := by
  rw [concatUnitInterval_def]
  split_ifs with h
  · rw [Icc.coe_zero, mul_zero, Set.IccExtend_left]; rfl
  · exfalso; norm_num at h

/-- The concatenation of `γ₁` and `γ₂` ends at `γ₂ 1`. -/
@[simp]
theorem concatUnitInterval_one {X : Type*} (γ₁ γ₂ : unitInterval → X) :
    concatUnitInterval γ₁ γ₂ 1 = γ₂ 1 := by
  rw [concatUnitInterval_def]
  split_ifs with h
  · exfalso; norm_num at h
  · rw [show (2 : ℝ) * ((1 : unitInterval) : ℝ) - 1 = 1 by norm_num, Set.IccExtend_right]; rfl

/-- Concatenating a `K₁`-Lipschitz curve and a `K₂`-Lipschitz curve with matching junction
`γ₁ 1 = γ₂ 0` produces a `(2 * max K₁ K₂)`-Lipschitz curve. -/
theorem lipschitzWith_concatUnitInterval {X : Type*} [PseudoMetricSpace X] {K₁ K₂ : ℝ≥0}
    {γ₁ γ₂ : unitInterval → X} (h₁ : LipschitzWith K₁ γ₁) (h₂ : LipschitzWith K₂ γ₂)
    (hjoin : γ₁ 1 = γ₂ 0) :
    LipschitzWith (2 * max K₁ K₂) (concatUnitInterval γ₁ γ₂) := by
  have he₁ := lipschitzWith_IccExtend h₁
  have he₂ := lipschitzWith_IccExtend h₂
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  wlog hst : (s : ℝ) ≤ (t : ℝ) generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t s (le_of_not_ge hst)
  have hdist_st : dist s t = (t : ℝ) - (s : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  rw [hdist_st, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_max,
    concatUnitInterval_def, concatUnitInterval_def]
  have hle₁ : (K₁ : ℝ) ≤ max (K₁ : ℝ) K₂ := le_max_left _ _
  have hle₂ : (K₂ : ℝ) ≤ max (K₁ : ℝ) K₂ := le_max_right _ _
  split_ifs with hs ht ht
  · have hd := he₁.dist_le_mul (2 * (s : ℝ)) (2 * (t : ℝ))
    rw [Real.dist_eq, show 2 * (s : ℝ) - 2 * (t : ℝ) = -2 * ((t : ℝ) - s) by ring,
      abs_mul, abs_neg, abs_two, abs_of_nonneg (sub_nonneg.mpr hst)] at hd
    nlinarith [sub_nonneg.mpr hst]
  · have hd₁ : dist (Set.IccExtend zero_le_one γ₁ (2 * (s : ℝ))) (γ₁ 1) ≤
        (K₁ : ℝ) * (1 - 2 * (s : ℝ)) := by
      have h := he₁.dist_le_mul (2 * (s : ℝ)) 1
      rw [Set.IccExtend_right zero_le_one γ₁, Real.dist_eq,
        abs_of_nonpos (by linarith), neg_sub] at h
      exact h
    have hd₂ : dist (γ₂ 0) (Set.IccExtend zero_le_one γ₂ (2 * (t : ℝ) - 1)) ≤
        (K₂ : ℝ) * (2 * (t : ℝ) - 1) := by
      have h := he₂.dist_le_mul 0 (2 * (t : ℝ) - 1)
      rw [Set.IccExtend_left zero_le_one γ₂, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (by linarith)] at h
      exact h
    have htri : dist (Set.IccExtend zero_le_one γ₁ (2 * (s : ℝ)))
        (Set.IccExtend zero_le_one γ₂ (2 * (t : ℝ) - 1)) ≤
        dist (Set.IccExtend zero_le_one γ₁ (2 * (s : ℝ))) (γ₁ 1) +
        dist (γ₂ 0) (Set.IccExtend zero_le_one γ₂ (2 * (t : ℝ) - 1)) := by
      rw [hjoin]; exact dist_triangle _ _ _
    nlinarith
  · linarith
  · have hd := he₂.dist_le_mul (2 * (s : ℝ) - 1) (2 * (t : ℝ) - 1)
    rw [Real.dist_eq, show 2 * (s : ℝ) - 1 - (2 * (t : ℝ) - 1) = -2 * ((t : ℝ) - s) by ring,
      abs_mul, abs_neg, abs_two, abs_of_nonneg (sub_nonneg.mpr hst)] at hd
    nlinarith [sub_nonneg.mpr hst]

end BasicDefs

/-! ### Curve Length Properties -/

section CurveProps

variable {B F : Type*} [PseudoMetricSpace B] [PseudoMetricSpace F]

private lemma warpedCurveSpeed_congr_affine (g : B → ℝ) {γ γ' : unitInterval → B × F}
    {a b t : ℝ} (ha : a ≠ 0)
    (h : Set.IccExtend zero_le_one γ =ᶠ[𝓝 t]
      fun r ↦ Set.IccExtend zero_le_one γ' (a * r + b)) :
    warpedCurveSpeed g γ t = |a| * warpedCurveSpeed g γ' (a * t + b) := by
  have h₁ : Set.IccExtend zero_le_one (Prod.fst ∘ γ) =ᶠ[𝓝 t]
      fun r ↦ Set.IccExtend zero_le_one (Prod.fst ∘ γ') (a * r + b) :=
    h.mono fun r hr ↦ congrArg Prod.fst hr
  have h₂ : Set.IccExtend zero_le_one (Prod.snd ∘ γ) =ᶠ[𝓝 t]
      fun r ↦ Set.IccExtend zero_le_one (Prod.snd ∘ γ') (a * r + b) :=
    h.mono fun r hr ↦ congrArg Prod.snd hr
  rw [warpedCurveSpeed_def, warpedCurveSpeed_def, h₁.self_of_nhds,
    metricDerivative_congr_eventuallyEq h₁, metricDerivative_congr_eventuallyEq h₂,
    metricDerivative_comp_affine ha, metricDerivative_comp_affine ha,
    ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]
  have hfac :
      g (Set.IccExtend zero_le_one (Prod.fst ∘ γ') (a * t + b)) ^ 2 *
          (|a| * (TauCeti.metricDerivative
            (Set.IccExtend zero_le_one (Prod.snd ∘ γ')) (a * t + b)).toReal) ^ 2 +
        (|a| * (TauCeti.metricDerivative
          (Set.IccExtend zero_le_one (Prod.fst ∘ γ')) (a * t + b)).toReal) ^ 2 =
      |a| ^ 2 * (g (Set.IccExtend zero_le_one (Prod.fst ∘ γ') (a * t + b)) ^ 2 *
          (TauCeti.metricDerivative
            (Set.IccExtend zero_le_one (Prod.snd ∘ γ')) (a * t + b)).toReal ^ 2 +
        (TauCeti.metricDerivative
          (Set.IccExtend zero_le_one (Prod.fst ∘ γ')) (a * t + b)).toReal ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

private lemma intervalIntegrable_warpedCurveSpeed_of_continuous_comp {g : B → ℝ} {K : ℝ≥0}
    {γ : unitInterval → B × F} (hgγ : Continuous fun t : unitInterval ↦ g (γ t).1)
    (hγ : LipschitzWith K γ) :
    IntervalIntegrable (warpedCurveSpeed g γ) volume 0 1 := by
  have hγ₁ := lipschitzWith_IccExtend_fst hγ
  have hγ₂ := lipschitzWith_IccExtend_snd hγ
  have hg_ext : Continuous fun t : ℝ ↦ g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t) :=
    hgγ.comp continuous_projIcc
  have hmeas : Measurable (warpedCurveSpeed g γ) :=
    Real.continuous_sqrt.measurable.comp <| Measurable.add
      ((hg_ext.measurable.pow_const 2).mul
        (hγ₂.continuous.measurable_metricDerivative.ennreal_toReal.pow_const 2))
      (hγ₁.continuous.measurable_metricDerivative.ennreal_toReal.pow_const 2)
  obtain ⟨M, hM⟩ := (isCompact_univ.image hgγ).isBounded.subset_closedBall (0 : ℝ)
  have hbound : ∀ t : ℝ, ‖warpedCurveSpeed g γ t‖ ≤ Real.sqrt (M ^ 2 * (K : ℝ) ^ 2 + (K : ℝ) ^ 2) :=
    fun t ↦ by
      rw [Real.norm_of_nonneg (warpedCurveSpeed_nonneg g γ t), warpedCurveSpeed_def]
      have hg_le : |g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t)| ≤ M := by
        have hmem : g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t) ∈ Metric.closedBall (0 : ℝ) M :=
          hM ⟨Set.projIcc 0 1 zero_le_one t, mem_univ _, rfl⟩
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hmem
      have hg_sq : g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg_le 2
      exact Real.sqrt_le_sqrt <| add_le_add
        (mul_le_mul hg_sq (pow_le_pow_left₀ ENNReal.toReal_nonneg
            (metricDerivative_toReal_le_of_lipschitzWith hγ₂ t) 2)
          (sq_nonneg _) (sq_nonneg _))
        (pow_le_pow_left₀ ENNReal.toReal_nonneg
          (metricDerivative_toReal_le_of_lipschitzWith hγ₁ t) 2)
  exact (intervalIntegrable_const (c := Real.sqrt (M ^ 2 * (K : ℝ) ^ 2 + (K : ℝ) ^ 2))).mono_fun'
    hmeas.aestronglyMeasurable (Eventually.of_forall hbound)

/-- The warped speed of a Lipschitz curve is interval-integrable on `[0, 1]` whenever the warping
function `g` is continuous. -/
theorem intervalIntegrable_warpedCurveSpeed {g : B → ℝ} {K : ℝ≥0} {γ : unitInterval → B × F}
    (hg : Continuous g) (hγ : LipschitzWith K γ) :
    IntervalIntegrable (warpedCurveSpeed g γ) volume 0 1 :=
  intervalIntegrable_warpedCurveSpeed_of_continuous_comp
    (hg.comp (continuous_fst.comp hγ.continuous)) hγ

/-- The warped length of any curve is nonnegative. -/
theorem warpedCurveLength_nonneg (g : B → ℝ) (γ : unitInterval → B × F) :
    0 ≤ warpedCurveLength g γ :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ warpedCurveSpeed_nonneg g γ t

private lemma ofReal_warpedCurveLength_eq_lintegral {g : B → ℝ} {K : ℝ≥0}
    {γ : unitInterval → B × F} (hg : Continuous g) (hγ : LipschitzWith K γ) :
    ENNReal.ofReal (warpedCurveLength g γ) =
      ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (warpedCurveSpeed g γ r) := by
  rw [warpedCurveLength_def, intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_warpedCurveSpeed hg hγ).1
      (Eventually.of_forall fun t ↦ warpedCurveSpeed_nonneg g γ t)]

/-- Along a Lipschitz curve `γ`, the base distance from `(γ 0).1` to `(γ t₀).1` at any parameter
`t₀ : unitInterval` is at most the warped length of `γ`. -/
theorem dist_fst_le_warpedCurveLength_of_mem {g : B → ℝ} {K : ℝ≥0} {γ : unitInterval → B × F}
    (hg : Continuous g) (hγ : LipschitzWith K γ) (t₀ : unitInterval) :
    dist (γ 0).1 (γ t₀).1 ≤ warpedCurveLength g γ := by
  have hγ₁ := lipschitzWith_IccExtend_fst hγ
  have hAC : AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) 0 1 :=
    hγ₁.lipschitzOnWith.absolutelyContinuousOnInterval
  have hed : edist (γ 0).1 (γ t₀).1 ≤
      ∫⁻ r in Ι (0 : ℝ) t₀,
        TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) r := by
    have h0 : Set.IccExtend zero_le_one (Prod.fst ∘ γ) 0 = (γ 0).1 :=
      Set.IccExtend_left zero_le_one (Prod.fst ∘ γ)
    have ht₀ : Set.IccExtend zero_le_one (Prod.fst ∘ γ) t₀ = (γ t₀).1 :=
      Set.IccExtend_val zero_le_one (Prod.fst ∘ γ) t₀
    rw [← h0, ← ht₀]
    exact hAC.edist_le_lintegral_metricDerivative (by simp)
      (by simpa only [uIcc_of_le zero_le_one] using t₀.property)
  have hsub : Ι (0 : ℝ) t₀ ⊆ Ioc (0 : ℝ) 1 := by
    rw [uIoc_of_le t₀.property.1]; exact Ioc_subset_Ioc_right t₀.property.2
  have hle : ENNReal.ofReal (dist (γ 0).1 (γ t₀).1) ≤ ENNReal.ofReal (warpedCurveLength g γ) := by
    rw [← edist_dist, ofReal_warpedCurveLength_eq_lintegral hg hγ]
    refine hed.trans ((lintegral_mono_set hsub).trans (lintegral_mono fun r ↦ ?_))
    have hne : TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) r ≠ ⊤ :=
      ((hγ₁.metricDerivative_le r).trans_lt ENNReal.coe_lt_top).ne
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [warpedCurveSpeed_def]
    calc
      (TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) r).toReal
          = Real.sqrt ((TauCeti.metricDerivative
              (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) r).toReal ^ 2) :=
        (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  exact (ENNReal.ofReal_le_ofReal_iff (warpedCurveLength_nonneg g γ)).mp hle

/-- Along a Lipschitz curve `γ`, the base distance between its endpoints is at most its warped
length. -/
theorem dist_fst_le_warpedCurveLength {g : B → ℝ} {K : ℝ≥0} {γ : unitInterval → B × F}
    (hg : Continuous g) (hγ : LipschitzWith K γ) :
    dist (γ 0).1 (γ 1).1 ≤ warpedCurveLength g γ :=
  dist_fst_le_warpedCurveLength_of_mem hg hγ 1

/-- If `g` is bounded below by `c ≥ 0` along the base projection of a Lipschitz curve `γ`, then
`c * dist (γ 0).2 (γ 1).2` is at most the warped length of `γ`. -/
theorem mul_dist_snd_le_warpedCurveLength {g : B → ℝ} {K : ℝ≥0} {γ : unitInterval → B × F}
    {c : ℝ} (hg : Continuous g) (hγ : LipschitzWith K γ) (hc : 0 ≤ c)
    (hg_ge : ∀ t : unitInterval, c ≤ g (γ t).1) :
    c * dist (γ 0).2 (γ 1).2 ≤ warpedCurveLength g γ := by
  have hγ₂ := lipschitzWith_IccExtend_snd hγ
  have hAC : AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) 0 1 :=
    hγ₂.lipschitzOnWith.absolutelyContinuousOnInterval
  have hed : edist (γ 0).2 (γ 1).2 ≤
      ∫⁻ r in Ioc (0 : ℝ) 1,
        TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) r := by
    have h0 : Set.IccExtend zero_le_one (Prod.snd ∘ γ) 0 = (γ 0).2 :=
      Set.IccExtend_left zero_le_one (Prod.snd ∘ γ)
    have h1 : Set.IccExtend zero_le_one (Prod.snd ∘ γ) 1 = (γ 1).2 :=
      Set.IccExtend_right zero_le_one (Prod.snd ∘ γ)
    rw [← h0, ← h1, ← uIoc_of_le zero_le_one]
    exact hAC.edist_le_lintegral_metricDerivative (by simp) (by simp)
  have hle :
      ENNReal.ofReal (c * dist (γ 0).2 (γ 1).2) ≤ ENNReal.ofReal (warpedCurveLength g γ) := by
    rw [ENNReal.ofReal_mul hc, ← edist_dist, ofReal_warpedCurveLength_eq_lintegral hg hγ]
    refine (mul_le_mul_right hed (ENNReal.ofReal c)).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun r ↦ ?_
    have hne : TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) r ≠ ⊤ :=
      ((hγ₂.metricDerivative_le r).trans_lt ENNReal.coe_lt_top).ne
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcr : c ≤ g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) r) :=
      hg_ge (Set.projIcc 0 1 zero_le_one r)
    rw [warpedCurveSpeed_def]
    calc
      c * (TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) r).toReal
          = Real.sqrt ((c * (TauCeti.metricDerivative
              (Set.IccExtend zero_le_one (Prod.snd ∘ γ)) r).toReal) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg hc ENNReal.toReal_nonneg)).symm
      _ ≤ Real.sqrt _ := by
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcr 2) (sq_nonneg _)) (sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (warpedCurveLength_nonneg g γ)).mp hle

private lemma escape_ball_curve_lower_bound {g : B → ℝ} {K : ℝ≥0} {γ : unitInterval → B × F}
    {δ c : ℝ} (hg : Continuous g) (hγ : LipschitzWith K γ) (hc : 0 ≤ c)
    (hball : ∀ x : B, dist x (γ 0).1 < δ → c ≤ g x) :
    min δ (c * dist (γ 0).2 (γ 1).2) ≤ warpedCurveLength g γ := by
  by_cases hesc : ∃ t₀ : unitInterval, δ ≤ dist (γ 0).1 (γ t₀).1
  · obtain ⟨t₀, ht₀⟩ := hesc
    exact (min_le_left _ _).trans (ht₀.trans (dist_fst_le_warpedCurveLength_of_mem hg hγ t₀))
  · push Not at hesc
    have hg_ge : ∀ t : unitInterval, c ≤ g (γ t).1 := fun t ↦
      hball (γ t).1 (by simpa only [dist_comm] using hesc t)
    exact (min_le_right _ _).trans (mul_dist_snd_le_warpedCurveLength hg hγ hc hg_ge)

/-- Reversing the parametrization of a curve via `unitInterval.symm` preserves its warped
length. -/
theorem warpedCurveLength_reverse (g : B → ℝ) (γ : unitInterval → B × F) :
    warpedCurveLength g (fun t ↦ γ (unitInterval.symm t)) = warpedCurveLength g γ := by
  have hspeed (t : ℝ) :
      warpedCurveSpeed g (fun s ↦ γ (unitInterval.symm s)) t = warpedCurveSpeed g γ (1 - t) := by
    have heq : Set.IccExtend zero_le_one (fun s ↦ γ (unitInterval.symm s)) =ᶠ[𝓝 t]
        fun r ↦ Set.IccExtend zero_le_one γ ((-1) * r + 1) :=
      Eventually.of_forall fun r ↦ by
        dsimp only
        rw [show (-1 : ℝ) * r + 1 = 1 - r by ring]
        exact congrArg γ (unitInterval.symm_projIcc r)
    have h := warpedCurveSpeed_congr_affine g (by norm_num : (-1 : ℝ) ≠ 0) heq
    simpa only [abs_neg, abs_one, one_mul, show (-1 : ℝ) * t + 1 = 1 - t by ring] using h
  rw [warpedCurveLength_def, warpedCurveLength_def]
  simp_rw [hspeed]
  rw [intervalIntegral.integral_comp_sub_left]
  norm_num

/-- Concatenating two Lipschitz curves `γ₁` and `γ₂` with matching junction `γ₁ 1 = γ₂ 0` adds
their warped lengths. -/
theorem warpedCurveLength_concat {g : B → ℝ} {K₁ K₂ : ℝ≥0} {γ₁ γ₂ : unitInterval → B × F}
    (hg : Continuous g) (h₁ : LipschitzWith K₁ γ₁) (h₂ : LipschitzWith K₂ γ₂)
    (hjoin : γ₁ 1 = γ₂ 0) :
    warpedCurveLength g (concatUnitInterval γ₁ γ₂) =
      warpedCurveLength g γ₁ + warpedCurveLength g γ₂ := by
  let γ := concatUnitInterval γ₁ γ₂
  have hint := intervalIntegrable_warpedCurveSpeed hg (lipschitzWith_concatUnitInterval h₁ h₂ hjoin)
  have hint₁ : IntervalIntegrable (warpedCurveSpeed g γ) volume 0 (1 / 2) :=
    hint.mono_set (uIcc_subset_uIcc (by simp) (by norm_num))
  have hint₂ : IntervalIntegrable (warpedCurveSpeed g γ) volume (1 / 2) 1 :=
    hint.mono_set (uIcc_subset_uIcc (by norm_num) (by simp))
  have hspeed₁ : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      warpedCurveSpeed g γ t = 2 * warpedCurveSpeed g γ₁ (2 * t) := fun t ht ↦ by
    have heq : Set.IccExtend zero_le_one γ =ᶠ[𝓝 t]
        fun r ↦ Set.IccExtend zero_le_one γ₁ (2 * r + 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      dsimp only [γ]
      rw [Set.IccExtend_of_mem zero_le_one _ ⟨hr.1.le, hr.2.le.trans (by norm_num)⟩,
        concatUnitInterval_def]
      simp only [hr.2.le, ↓reduceIte, add_zero]
    simpa only [abs_two, add_zero] using
      warpedCurveSpeed_congr_affine g (by norm_num : (2 : ℝ) ≠ 0) heq
  have hspeed₂ : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      warpedCurveSpeed g γ t = 2 * warpedCurveSpeed g γ₂ (2 * t - 1) := fun t ht ↦ by
    have heq : Set.IccExtend zero_le_one γ =ᶠ[𝓝 t]
        fun r ↦ Set.IccExtend zero_le_one γ₂ (2 * r + (-1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      dsimp only [γ]
      rw [Set.IccExtend_of_mem zero_le_one _ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1.le,
        hr.2.le⟩, concatUnitInterval_def]
      simp only [not_le.mpr hr.1, ↓reduceIte, ← sub_eq_add_neg]
    simpa only [abs_two, ← sub_eq_add_neg] using
      warpedCurveSpeed_congr_affine g (by norm_num : (2 : ℝ) ≠ 0) heq
  have hint_left : ∫ t in (0 : ℝ)..(1 / 2), warpedCurveSpeed g γ t = warpedCurveLength g γ₁ := by
    trans ∫ t in (0 : ℝ)..(1 / 2), 2 * warpedCurveSpeed g γ₁ (2 * t)
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with t hne ht
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact hspeed₁ t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    · rw [intervalIntegral.integral_const_mul]
      have hmul := intervalIntegral.smul_integral_comp_mul_left
        (f := warpedCurveSpeed g γ₁) (a := (0 : ℝ)) (b := 1 / 2) 2
      simp only [smul_eq_mul] at hmul
      rw [hmul, warpedCurveLength_def]; norm_num
  have hint_right : ∫ t in (1 / 2 : ℝ)..1, warpedCurveSpeed g γ t = warpedCurveLength g γ₂ := by
    trans ∫ t in (1 / 2 : ℝ)..1, 2 * warpedCurveSpeed g γ₂ (2 * t - 1)
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne (1 : ℝ)] with t hne ht
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      exact hspeed₂ t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    · rw [intervalIntegral.integral_const_mul]
      have hmul := intervalIntegral.smul_integral_comp_mul_sub
        (f := warpedCurveSpeed g γ₂) (a := (1 / 2 : ℝ)) (b := 1) 2 1
      simp only [smul_eq_mul] at hmul
      rw [hmul, warpedCurveLength_def]; norm_num
  rw [warpedCurveLength_def, ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
    hint_left, hint_right]

end CurveProps

/-! ### Warped Product Distance and Fiber Geometry -/

section WarpedDistBasic

variable {B F : Type*} [PseudoMetricSpace B] [PseudoMetricSpace F]

private lemma bddBelow_warpedLengthSet (g : B → ℝ) (p q : B × F) :
    BddBelow {L : ℝ | ∃ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) ∧
      γ 0 = p ∧ γ 1 = q ∧ L = warpedCurveLength g γ} :=
  ⟨0, by rintro _ ⟨γ, -, -, -, rfl⟩; exact warpedCurveLength_nonneg g γ⟩

/-- Any Lipschitz curve joining `p` to `q` provides an upper bound on `Metric.warpedProdDist`. -/
theorem warpedProdDist_le {g : B → ℝ} {p q : B × F} {K : ℝ≥0} {γ : unitInterval → B × F}
    (hγ : LipschitzWith K γ) (h0 : γ 0 = p) (h1 : γ 1 = q) :
    warpedProdDist g p q ≤ warpedCurveLength g γ :=
  csInf_le (bddBelow_warpedLengthSet g p q) ⟨γ, ⟨K, hγ⟩, h0, h1, rfl⟩

/-- The warped product distance is nonnegative. -/
theorem warpedProdDist_nonneg (g : B → ℝ) (p q : B × F) :
    0 ≤ warpedProdDist g p q :=
  Real.sInf_nonneg <| by rintro _ ⟨γ, -, -, -, rfl⟩; exact warpedCurveLength_nonneg g γ

/-- The warped product distance from a point to itself is zero. -/
@[simp]
theorem warpedProdDist_self (g : B → ℝ) (p : B × F) :
    warpedProdDist g p p = 0 := by
  refine le_antisymm ?_ (warpedProdDist_nonneg g p p)
  have hle := warpedProdDist_le (g := g) (γ := fun _ : unitInterval ↦ p)
    (LipschitzWith.const p) rfl rfl
  refine hle.trans_eq ?_
  rw [warpedCurveLength_def]
  have hzero : warpedCurveSpeed g (fun _ : unitInterval ↦ p) = fun _ ↦ 0 := by
    ext t
    have hext₁ : Set.IccExtend zero_le_one (Prod.fst ∘ fun _ : unitInterval ↦ p) =
        fun _ : ℝ ↦ p.1 := rfl
    have hext₂ : Set.IccExtend zero_le_one (Prod.snd ∘ fun _ : unitInterval ↦ p) =
        fun _ : ℝ ↦ p.2 := rfl
    simp only [warpedCurveSpeed_def, hext₁, hext₂, metricDerivative_const, ENNReal.toReal_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Real.sqrt_zero]
  rw [hzero, intervalIntegral.integral_zero]

/-- The warped product distance is symmetric. -/
theorem warpedProdDist_comm (g : B → ℝ) (p q : B × F) :
    warpedProdDist g p q = warpedProdDist g q p := by
  have hsymm : LipschitzWith 1 unitInterval.symm :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, sub_sub_sub_cancel_left,
        abs_sub_comm, NNReal.coe_one, one_mul]
  have hrev (a b : B × F) {L : ℝ}
      (hL : L ∈ {l : ℝ | ∃ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) ∧
        γ 0 = a ∧ γ 1 = b ∧ l = warpedCurveLength g γ}) :
      L ∈ {l : ℝ | ∃ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) ∧
        γ 0 = b ∧ γ 1 = a ∧ l = warpedCurveLength g γ} := by
    rcases hL with ⟨γ, ⟨K, hK⟩, h0, h1, rfl⟩
    refine ⟨γ ∘ unitInterval.symm, ⟨K, by simpa only [mul_one] using hK.comp hsymm⟩,
      ?_, ?_, (warpedCurveLength_reverse g γ).symm⟩
    · simpa only [Function.comp_apply, unitInterval.symm_zero] using h1
    · simpa only [Function.comp_apply, unitInterval.symm_one] using h0
  rw [warpedProdDist_def, warpedProdDist_def]
  exact congrArg sInf (Subset.antisymm (fun _ h ↦ hrev p q h) (fun _ h ↦ hrev q p h))

end WarpedDistBasic

section FiberBounds

variable {B F : Type*} [PseudoMetricSpace B] [PseudoMetricSpace F]

/-- Horizontal slices `B × {f₀}` embed isometrically into the warped product whenever `B` is
geodesic and `g` is continuous. -/
theorem warpedProdDist_same_snd [TauCeti.IsGeodesicSpace B] {g : B → ℝ} (hg : Continuous g)
    (b₁ b₂ : B) (f₀ : F) :
    warpedProdDist g (b₁, f₀) (b₂, f₀) = dist b₁ b₂ := by
  obtain ⟨γB, hγB_lip, hγB0, hγB1⟩ := exists_geodesic_lipschitz b₁ b₂
  let γ : unitInterval → B × F := fun t ↦ (γB t, f₀)
  have hγ_lip : LipschitzWith (dist b₁ b₂).toNNReal γ := by
    simpa only [max_eq_left zero_le] using hγB_lip.prodMk (LipschitzWith.const f₀)
  have h0 : γ 0 = (b₁, f₀) := Prod.ext hγB0 rfl
  have h1 : γ 1 = (b₂, f₀) := Prod.ext hγB1 rfl
  refine le_antisymm ?_ ?_
  · refine (warpedProdDist_le hγ_lip h0 h1).trans ?_
    have hint := intervalIntegrable_warpedCurveSpeed hg hγ_lip
    have hle : ∀ t : ℝ, warpedCurveSpeed g γ t ≤ dist b₁ b₂ := fun t ↦ by
      have hext₂ : Set.IccExtend zero_le_one (Prod.snd ∘ γ) = fun _ : ℝ ↦ f₀ := rfl
      have hmd₁ :=
        metricDerivative_toReal_le_of_lipschitzWith (lipschitzWith_IccExtend_fst hγ_lip) t
      rw [Real.coe_toNNReal _ dist_nonneg] at hmd₁
      rw [warpedCurveSpeed_def, hext₂, metricDerivative_const]
      simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add, Real.sqrt_sq ENNReal.toReal_nonneg]
      exact hmd₁
    rw [warpedCurveLength_def]
    calc
      ∫ t in (0 : ℝ)..1, warpedCurveSpeed g γ t
          ≤ ∫ _ in (0 : ℝ)..1, dist b₁ b₂ :=
        intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun t _ ↦ hle t
      _ = dist b₁ b₂ := by simp
  · refine le_csInf ⟨warpedCurveLength g γ, γ, ⟨_, hγ_lip⟩, h0, h1, rfl⟩ ?_
    rintro _ ⟨η, ⟨K, hK⟩, hη0, hη1, rfl⟩
    simpa only [hη0, hη1] using dist_fst_le_warpedCurveLength hg hK

/-- Vertical distance in a fiber `{b} × F` is at most `g b * dist f₁ f₂` whenever `F` is geodesic
and `0 ≤ g b`. -/
theorem warpedProdDist_same_fst_le [TauCeti.IsGeodesicSpace F] {g : B → ℝ} {b : B}
    (hgb : 0 ≤ g b) (f₁ f₂ : F) :
    warpedProdDist g (b, f₁) (b, f₂) ≤ g b * dist f₁ f₂ := by
  obtain ⟨γF, hγF_lip, hγF0, hγF1⟩ := exists_geodesic_lipschitz f₁ f₂
  let γ : unitInterval → B × F := fun t ↦ (b, γF t)
  have hγ_lip : LipschitzWith (dist f₁ f₂).toNNReal γ := by
    simpa only [max_eq_right zero_le] using (LipschitzWith.const b).prodMk hγF_lip
  have h0 : γ 0 = (b, f₁) := Prod.ext rfl hγF0
  have h1 : γ 1 = (b, f₂) := Prod.ext rfl hγF1
  refine (warpedProdDist_le hγ_lip h0 h1).trans ?_
  have hint : IntervalIntegrable (warpedCurveSpeed g γ) volume 0 1 :=
    intervalIntegrable_warpedCurveSpeed_of_continuous_comp
      (by dsimp only [γ]; exact continuous_const) hγ_lip
  have hle : ∀ t : ℝ, warpedCurveSpeed g γ t ≤ g b * dist f₁ f₂ := fun t ↦ by
    have hext₁ : Set.IccExtend zero_le_one (Prod.fst ∘ γ) = fun _ : ℝ ↦ b := rfl
    have hmd₂ :=
      metricDerivative_toReal_le_of_lipschitzWith (lipschitzWith_IccExtend_snd hγ_lip) t
    rw [Real.coe_toNNReal _ dist_nonneg] at hmd₂
    rw [warpedCurveSpeed_def, hext₁, metricDerivative_const]
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, ← mul_pow, Real.sqrt_sq (mul_nonneg hgb ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left hmd₂ hgb
  rw [warpedCurveLength_def]
  calc
    ∫ t in (0 : ℝ)..1, warpedCurveSpeed g γ t
        ≤ ∫ _ in (0 : ℝ)..1, g b * dist f₁ f₂ :=
      intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun t _ ↦ hle t
    _ = g b * dist f₁ f₂ := by simp

/-- Quantitative vertical distance lower bound when `g` is `L`-Lipschitz with `L > 0` and `F` is
geodesic. -/
theorem warpedProdDist_same_fst_ge_of_lipschitzWith [TauCeti.IsGeodesicSpace F] {g : B → ℝ}
    {L : ℝ≥0} (hg : LipschitzWith L g) (hL : 0 < (L : ℝ)) (b : B) (f₁ f₂ : F) :
    (g b / 2) * min (1 / (L : ℝ)) (dist f₁ f₂) ≤ warpedProdDist g (b, f₁) (b, f₂) := by
  by_cases hgb : 0 ≤ g b
  · obtain ⟨γF, hγF_lip, hγF0, hγF1⟩ := exists_geodesic_lipschitz f₁ f₂
    let γ₀ : unitInterval → B × F := fun t ↦ (b, γF t)
    have hγ₀_lip : LipschitzWith (dist f₁ f₂).toNNReal γ₀ := by
      simpa only [max_eq_right zero_le] using (LipschitzWith.const b).prodMk hγF_lip
    have hne :
        {l : ℝ | ∃ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) ∧
          γ 0 = (b, f₁) ∧ γ 1 = (b, f₂) ∧ l = warpedCurveLength g γ}.Nonempty :=
      ⟨warpedCurveLength g γ₀, γ₀, ⟨_, hγ₀_lip⟩, Prod.ext rfl hγF0, Prod.ext rfl hγF1, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨γ, ⟨K, hK⟩, h0, h1, rfl⟩
    have hball : ∀ x : B, dist x (γ 0).1 < g b / (2 * (L : ℝ)) → g b / 2 ≤ g x := fun x hx ↦ by
      rw [h0] at hx
      have hlip := hg.dist_le_mul x b
      rw [Real.dist_eq] at hlip
      have hmul : (L : ℝ) * dist x b ≤ g b / 2 := by
        have : (L : ℝ) * (g b / (2 * (L : ℝ))) = g b / 2 := by field_simp
        nlinarith
      linarith [(abs_sub_le_iff.mp (hlip.trans hmul)).2]
    have hlow := escape_ball_curve_lower_bound hg.continuous hK (by linarith) hball
    rw [h0, h1] at hlow
    have hfactor :
        (g b / 2) * min (1 / (L : ℝ)) (dist f₁ f₂) =
          min (g b / (2 * (L : ℝ))) ((g b / 2) * dist f₁ f₂) := by
      rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ g b / 2)]
      congr 1; ring
    exact hfactor.le.trans hlow
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (le_min (by positivity) dist_nonneg)).trans (warpedProdDist_nonneg g (b, f₁) (b, f₂))

end FiberBounds

/-! ### Metric Space Structure on the Warped Product -/

section GeodesicPseudoMetric

variable {B F : Type*} [PseudoMetricSpace B] [PseudoMetricSpace F]
  [TauCeti.IsGeodesicSpace B] [TauCeti.IsGeodesicSpace F]

/-- In a product of two geodesic spaces, any two points are joined by a Lipschitz curve on
`unitInterval`. -/
theorem exists_lipschitzWith_warpedProd (p q : B × F) :
    ∃ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) ∧ γ 0 = p ∧ γ 1 = q := by
  obtain ⟨γB, hB, hB0, hB1⟩ := exists_geodesic_lipschitz p.1 q.1
  obtain ⟨γF, hF, hF0, hF1⟩ := exists_geodesic_lipschitz p.2 q.2
  exact ⟨fun t ↦ (γB t, γF t), ⟨_, hB.prodMk hF⟩, Prod.ext hB0 hF0, Prod.ext hB1 hF1⟩

/-- A lower bound valid for the warped length of every Lipschitz curve joining `p` to `q` is also
a lower bound for `Metric.warpedProdDist g p q`. -/
theorem le_warpedProdDist {g : B → ℝ} {p q : B × F} {c : ℝ}
    (h : ∀ γ : unitInterval → B × F, (∃ K : ℝ≥0, LipschitzWith K γ) →
      γ 0 = p → γ 1 = q → c ≤ warpedCurveLength g γ) :
    c ≤ warpedProdDist g p q := by
  obtain ⟨γ₀, hK₀, h0, h1⟩ := exists_lipschitzWith_warpedProd p q
  refine le_csInf ⟨warpedCurveLength g γ₀, γ₀, hK₀, h0, h1, rfl⟩ ?_
  rintro _ ⟨γ, hK, hγ0, hγ1, rfl⟩
  exact h γ hK hγ0 hγ1

/-- The warped product distance satisfies the triangle inequality whenever `g` is continuous. -/
theorem warpedProdDist_triangle {g : B → ℝ} (hg : Continuous g) (p q r : B × F) :
    warpedProdDist g p r ≤ warpedProdDist g p q + warpedProdDist g q r := by
  suffices h : warpedProdDist g p r - warpedProdDist g q r ≤ warpedProdDist g p q by linarith
  refine le_warpedProdDist fun γ₁ ⟨K₁, hK₁⟩ h10 h11 ↦ ?_
  suffices h₂ : warpedProdDist g p r - warpedCurveLength g γ₁ ≤ warpedProdDist g q r by linarith
  refine le_warpedProdDist fun γ₂ ⟨K₂, hK₂⟩ h20 h21 ↦ ?_
  have hjoin : γ₁ 1 = γ₂ 0 := h11.trans h20.symm
  have hcat := warpedProdDist_le (g := g) (p := p) (q := r)
    (lipschitzWith_concatUnitInterval hK₁ hK₂ hjoin)
    (by simp [h10]) (by simp [h21])
  rw [warpedCurveLength_concat hg hK₁ hK₂ hjoin] at hcat
  linarith

/-- The base distance between the first projections is at most the warped product distance. -/
theorem dist_fst_le_warpedProdDist {g : B → ℝ} (hg : Continuous g) (p q : B × F) :
    dist p.1 q.1 ≤ warpedProdDist g p q :=
  le_warpedProdDist fun γ ⟨_, hK⟩ h0 h1 ↦ by
    simpa only [h0, h1] using dist_fst_le_warpedCurveLength hg hK

end GeodesicPseudoMetric

section GeodesicMetric

variable {B F : Type*} [MetricSpace B] [MetricSpace F]
  [TauCeti.IsGeodesicSpace B] [TauCeti.IsGeodesicSpace F]

private lemma exists_escape_ball_lower_bound {g : B → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ b, 0 < g b) (p : B × F) :
    ∃ δ > 0, ∀ q : B × F, min δ ((g p.1 / 2) * dist p.2 q.2) ≤ warpedProdDist g p q := by
  have hgb : 0 < g p.1 := hg_pos p.1
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (g p.1 / 2) (half_pos hgb)
  refine ⟨δ, hδ_pos, fun q ↦ le_warpedProdDist fun γ ⟨_, hK⟩ h0 h1 ↦ ?_⟩
  have hball : ∀ x : B, dist x (γ 0).1 < δ → g p.1 / 2 ≤ g x := fun x hx ↦ by
    rw [h0] at hx
    have hclose := hδ hx
    rw [Real.dist_eq] at hclose
    linarith [(abs_sub_lt_iff.mp hclose).2]
  simpa only [h0, h1] using escape_ball_curve_lower_bound hg_cont hK (half_pos hgb).le hball

/-- On a product of geodesic metric spaces with a continuous strictly positive warping function
`g`, the warped product distance vanishes if and only if the two points coincide. -/
theorem warpedProdDist_eq_zero_iff {g : B → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ b, 0 < g b)
    {p q : B × F} :
    warpedProdDist g p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ warpedProdDist_self g p⟩
  have hfst : p.1 = q.1 :=
    dist_le_zero.mp ((dist_fst_le_warpedProdDist hg_cont p q).trans_eq h)
  obtain ⟨δ, hδ_pos, hlower⟩ := exists_escape_ball_lower_bound hg_cont hg_pos p
  have hmin : min δ ((g p.1 / 2) * dist p.2 q.2) ≤ 0 := (hlower q).trans_eq h
  have hsnd_le : (g p.1 / 2) * dist p.2 q.2 ≤ 0 := by
    rcases le_total δ ((g p.1 / 2) * dist p.2 q.2) with hle | hle
    · rw [min_eq_left hle] at hmin; linarith
    · rwa [min_eq_right hle] at hmin
  exact Prod.ext hfst (dist_le_zero.mp (by nlinarith [half_pos (hg_pos p.1)]))

/-- The warped product distance induces the product topology on `B × F`. -/
theorem isOpen_iff_warpedProdDist {g : B → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ b, 0 < g b)
    (s : Set (B × F)) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q, warpedProdDist g p q < ε → q ∈ s := by
  rw [Metric.isOpen_iff]
  constructor
  · intro hs p hp
    obtain ⟨r, hr_pos, hr⟩ := hs p hp
    have hgb : 0 < g p.1 := hg_pos p.1
    obtain ⟨δ, hδ_pos, hlower⟩ := exists_escape_ball_lower_bound hg_cont hg_pos p
    refine ⟨min (min r δ) ((g p.1 / 2) * r),
      lt_min (lt_min hr_pos hδ_pos) (mul_pos (half_pos hgb) hr_pos), fun q hq ↦ hr ?_⟩
    rw [Metric.mem_ball, dist_comm, Prod.dist_eq]
    have hfst_lt : dist p.1 q.1 < r := (dist_fst_le_warpedProdDist hg_cont p q).trans_lt
      (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hmin_lt_δ : min δ ((g p.1 / 2) * dist p.2 q.2) < δ :=
      (hlower q).trans_lt (hq.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hmin_lt_fib : min δ ((g p.1 / 2) * dist p.2 q.2) < (g p.1 / 2) * r :=
      (hlower q).trans_lt (hq.trans_le (min_le_right _ _))
    have hfib : (g p.1 / 2) * dist p.2 q.2 < (g p.1 / 2) * r := by
      rcases le_total δ ((g p.1 / 2) * dist p.2 q.2) with hle | hle
      · rw [min_eq_left hle] at hmin_lt_δ; exact absurd hmin_lt_δ (lt_irrefl _)
      · rwa [min_eq_right hle] at hmin_lt_fib
    exact max_lt hfst_lt (lt_of_mul_lt_mul_left hfib (half_pos hgb).le)
  · intro hs p hp
    obtain ⟨ε, hε_pos, hε⟩ := hs p hp
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt 1 one_pos
    let M : ℝ := g p.1 + 1
    have hM_pos : 0 < M := by linarith [hg_pos p.1]
    let r : ℝ := min (min δ (ε / 2)) (ε / (2 * M))
    have hr_pos : 0 < r := lt_min (lt_min hδ_pos (half_pos hε_pos)) (by positivity)
    refine ⟨r, hr_pos, fun q hq ↦ hε q ?_⟩
    rw [Metric.mem_ball, dist_comm, Prod.dist_eq] at hq
    have hfst : dist p.1 q.1 < r := (le_max_left _ _).trans_lt hq
    have hsnd : dist p.2 q.2 < r := (le_max_right _ _).trans_lt hq
    have hgq_le : g q.1 ≤ M := by
      have hclose := hδ (by
        rw [dist_comm]; exact hfst.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at hclose
      linarith [(abs_sub_lt_iff.mp hclose).1]
    have hfst_half : dist p.1 q.1 < ε / 2 :=
      hfst.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hsnd_bound : g q.1 * dist p.2 q.2 < ε / 2 := by
      have hmul : g q.1 * dist p.2 q.2 < M * (ε / (2 * M)) :=
        (mul_le_mul_of_nonneg_right hgq_le dist_nonneg).trans_lt
          (mul_lt_mul_of_pos_left (hsnd.trans_le (min_le_right _ _)) hM_pos)
      have hsimp : M * (ε / (2 * M)) = ε / 2 := by field_simp
      linarith
    calc
      warpedProdDist g p q
          ≤ warpedProdDist g (p.1, p.2) (q.1, p.2) + warpedProdDist g (q.1, p.2) (q.1, q.2) :=
        warpedProdDist_triangle hg_cont p (q.1, p.2) q
      _ ≤ dist p.1 q.1 + g q.1 * dist p.2 q.2 := by
        rw [warpedProdDist_same_snd hg_cont p.1 q.1 p.2]
        exact add_le_add le_rfl (warpedProdDist_same_fst_le (hg_pos q.1).le p.2 q.2)
      _ < ε / 2 + ε / 2 := add_lt_add hfst_half hsnd_bound
      _ = ε := add_halves ε

/-- The warped product metric space structure on `B × F` for geodesic metric spaces `B` and `F` and
a continuous strictly positive warping function `g : B → ℝ`. Its underlying topology is
definitionally the product topology on `B × F`. -/
@[expose, instance_reducible]
noncomputable def warpedProdMetricSpace (g : B → ℝ) (hg_cont : Continuous g)
    (hg_pos : ∀ b, 0 < g b) : MetricSpace (B × F) :=
  MetricSpace.ofDistTopology
    (warpedProdDist g)
    (warpedProdDist_self g)
    (warpedProdDist_comm g)
    (warpedProdDist_triangle hg_cont)
    (isOpen_iff_warpedProdDist hg_cont hg_pos)
    (fun _ _ h ↦ (warpedProdDist_eq_zero_iff hg_cont hg_pos).mp h)

/-- The distance function of `Metric.warpedProdMetricSpace` is `Metric.warpedProdDist`. -/
@[simp]
theorem warpedProdMetricSpace_dist (g : B → ℝ) (hg_cont : Continuous g) (hg_pos : ∀ b, 0 < g b)
    (p q : B × F) :
    (warpedProdMetricSpace g hg_cont hg_pos).dist p q = warpedProdDist g p q :=
  rfl

end GeodesicMetric

/-! ### Positive Real Fibers and Classical Derivatives -/

section RealFiber

/-- Every convex subset of a real seminormed space is a geodesic space. -/
theorem isGeodesicSpace_of_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : TauCeti.IsGeodesicSpace s where
  exists_isGeodesicSegment x y := by
    refine ⟨fun t ↦ ⟨AffineMap.lineMap (x : E) (y : E) (Set.projIcc 0 1 zero_le_one t : ℝ),
      hs.lineMap_mem x.property y.property (Set.projIcc 0 1 zero_le_one t).property⟩, ?_, ?_, ?_⟩
    · apply Subtype.ext; simp only [Set.projIcc_left, AffineMap.lineMap_apply_zero]
    · apply Subtype.ext; simp only [Set.projIcc_right, AffineMap.lineMap_apply_one]
    · intro a ha b hb
      simp only [Subtype.dist_eq, Set.coe_projIcc, max_eq_right ha.1, min_eq_right ha.2,
        max_eq_right hb.1, min_eq_right hb.2, dist_lineMap_lineMap, Real.dist_eq]

/-- The open positive half-line `Set.Ioi (0 : ℝ)` is a geodesic metric space. -/
theorem isGeodesicSpace_Ioi_zero : TauCeti.IsGeodesicSpace (Set.Ioi (0 : ℝ)) :=
  isGeodesicSpace_of_convex (convex_Ioi (0 : ℝ))

/-- When the fiber is `Set.Ioi (0 : ℝ)`, the warped length of any Lipschitz curve `γ` agrees with
the integral computed using the classical derivative of the real-valued fiber coordinate. -/
theorem warpedCurveLength_eq_deriv_Ioi {B : Type*} [PseudoMetricSpace B] {g : B → ℝ} {K : ℝ≥0}
    {γ : unitInterval → B × Set.Ioi (0 : ℝ)} (hγ : LipschitzWith K γ) :
    warpedCurveLength g γ =
      ∫ t in (0 : ℝ)..1,
        Real.sqrt
          (g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t) ^ 2 *
            |deriv (Set.IccExtend zero_le_one (fun s ↦ ((γ s).2 : ℝ))) t| ^ 2 +
            (TauCeti.metricDerivative
              (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) t).toReal ^ 2) := by
  let m : ℝ → Set.Ioi (0 : ℝ) := Set.IccExtend zero_le_one (Prod.snd ∘ γ)
  let mℝ : ℝ → ℝ := Set.IccExtend zero_le_one (fun s ↦ ((γ s).2 : ℝ))
  have hm_eq : mℝ = Subtype.val ∘ m := rfl
  have hm_lip : LipschitzWith K mℝ := by
    rw [hm_eq]
    simpa only [one_mul] using
      isometry_subtypeVal.lipschitzWith.comp (lipschitzWith_IccExtend_snd hγ)
  have hm_AC : AbsolutelyContinuousOnInterval mℝ 0 1 :=
    hm_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [warpedCurveLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hm_AC.ae_differentiableAt] with t ht htmem
  have hdiff : DifferentiableAt ℝ mℝ t := ht (uIoc_subset_uIcc htmem)
  have hmd_eq : TauCeti.metricDerivative m t = ‖deriv mℝ t‖ₑ := by
    rw [← isometry_subtypeVal.metricDerivative_comp m t, ← hm_eq,
      hdiff.hasDerivAt.metricDerivative_eq]
  have hreal : (TauCeti.metricDerivative m t).toReal = |deriv mℝ t| := by
    rw [hmd_eq, toReal_eNorm, Real.norm_eq_abs]
  simp only [warpedCurveSpeed_def]
  change Real.sqrt
      (g (Set.IccExtend zero_le_one (Prod.fst ∘ γ) t) ^ 2 *
        (TauCeti.metricDerivative m t).toReal ^ 2 +
        (TauCeti.metricDerivative (Set.IccExtend zero_le_one (Prod.fst ∘ γ)) t).toReal ^ 2) = _
  rw [hreal]

end RealFiber

/-! ### Concrete Witness on `ℝ × Set.Ioi (0 : ℝ)` -/

section ConcreteWitness

private lemma lipschitzWith_one_add_abs : LipschitzWith 1 (fun x : ℝ ↦ 1 + |x|) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub]
    exact abs_abs_sub_abs_le_abs_sub x y

private lemma one_add_abs_pos (x : ℝ) : 0 < 1 + |x| := by
  linarith [abs_nonneg x]

/-- Non-degenerate concrete instantiation of `Metric.warpedProdMetricSpace` on
`ℝ × Set.Ioi (0 : ℝ)` with the `1`-Lipschitz positive warping function `g x = 1 + |x|`. -/
@[expose, instance_reducible]
noncomputable def warpedProdMetricSpaceRealIoiWitness :
    MetricSpace (ℝ × Set.Ioi (0 : ℝ)) :=
  @warpedProdMetricSpace ℝ (Set.Ioi (0 : ℝ)) _ _ _ isGeodesicSpace_Ioi_zero
    (fun x : ℝ ↦ 1 + |x|) (by fun_prop) (fun x ↦ by linarith [abs_nonneg x])

/-- Quantitative horizontal and vertical distance bounds on the warped half-plane
`ℝ × Set.Ioi (0 : ℝ)` with `g x = 1 + |x|`: horizontal distance `2` between `(0, 1)` and `(2, 1)`,
and vertical bounds `1 ≤ d((1, 1), (1, 2)) ≤ 2`. -/
theorem warpedProdDist_real_Ioi_witness :
    warpedProdDist (fun x : ℝ ↦ 1 + |x|)
        ((0 : ℝ), (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ)))
        ((2 : ℝ), (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ))) = 2 ∧
      1 ≤ warpedProdDist (fun x : ℝ ↦ 1 + |x|)
        ((1 : ℝ), (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ)))
        ((1 : ℝ), (⟨2, two_pos⟩ : Set.Ioi (0 : ℝ))) ∧
      warpedProdDist (fun x : ℝ ↦ 1 + |x|)
        ((1 : ℝ), (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ)))
        ((1 : ℝ), (⟨2, two_pos⟩ : Set.Ioi (0 : ℝ))) ≤ 2 := by
  have : TauCeti.IsGeodesicSpace (Set.Ioi (0 : ℝ)) := isGeodesicSpace_Ioi_zero
  let f₁ : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
  let f₂ : Set.Ioi (0 : ℝ) := ⟨2, two_pos⟩
  have hdist : dist f₁ f₂ = 1 := by norm_num [f₁, f₂, Subtype.dist_eq, Real.dist_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [warpedProdDist_same_snd lipschitzWith_one_add_abs.continuous]
    norm_num [Real.dist_eq]
  · have h := warpedProdDist_same_fst_ge_of_lipschitzWith
      lipschitzWith_one_add_abs (by norm_num) (1 : ℝ) f₁ f₂
    rw [hdist] at h; norm_num at h; exact h
  · have h := warpedProdDist_same_fst_le (g := fun x : ℝ ↦ 1 + |x|) (b := (1 : ℝ))
      (one_add_abs_pos 1).le f₁ f₂
    rw [hdist] at h; norm_num at h; exact h

end ConcreteWitness

end Metric
