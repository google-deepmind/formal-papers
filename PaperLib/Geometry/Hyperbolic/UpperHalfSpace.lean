/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

import all TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Upper Half-Space: Exact Distance, Volume, and Product Bounds

This module develops explicit Riemannian distance and volume formulas for the upper half-space
model `TauCeti.UpperHalfSpace E` of real hyperbolic space and its Riemannian products
`ℝ × TauCeti.UpperHalfSpace E` and `EuclideanSpace ℝ (Fin r) × TauCeti.UpperHalfSpace E`.

## Main results

* `PaperLib.Hyperbolic.UpperHalfSpace.isEmbedding_coe`,
  `PaperLib.Hyperbolic.UpperHalfSpace.continuous_coe`,
  `PaperLib.Hyperbolic.UpperHalfSpace.continuous_height`,
  `PaperLib.Hyperbolic.UpperHalfSpace.chartAt_source_eq_univ`:
  topological embedding, continuity of inclusion and height, and globality of charts on
  `TauCeti.UpperHalfSpace E`.
* `PaperLib.Hyperbolic.UpperHalfSpace.cosh_dist_eq`,
  `PaperLib.Hyperbolic.UpperHalfSpace.dist_eq_arcosh`:
  exact Riemannian distance formula
  `cosh (dist p q) = 1 + (‖p.fst - q.fst‖² + (height p - height q)²) / (2 * height p * height q)`
  for `MetricSpace.ofRiemannianMetric` on `TauCeti.UpperHalfSpace E`.
* `PaperLib.Hyperbolic.UpperHalfSpace.riemannianVolume_box_eq`,
  `PaperLib.Hyperbolic.UpperHalfSpace.riemannianVolume_box_le`,
  `PaperLib.Hyperbolic.UpperHalfSpace.riemannianVolume_box_fin2_le`:
  exact Riemannian volume and upper bounds of coordinate boxes in `TauCeti.UpperHalfSpace E`
  (`d = finrank ℝ E ≥ 1`) and `TauCeti.UpperHalfSpace (ℝ²)`.
* `PaperLib.Manifold.riemannianEDist_prod_left_le`,
  `PaperLib.Manifold.riemannianEDist_prod_right_le`,
  `PaperLib.Manifold.riemannianEDist_prod_le_add`:
  general two-sided Riemannian distance comparison on a product manifold `M × N`.
* `PaperLib.Hyperbolic.UpperHalfSpace.max_dist_le_dist_realProd`,
  `PaperLib.Hyperbolic.UpperHalfSpace.dist_realProd_le_add`,
  `PaperLib.Hyperbolic.UpperHalfSpace.max_dist_le_dist_euclideanProd`,
  `PaperLib.Hyperbolic.UpperHalfSpace.dist_euclideanProd_le_add`:
  two-sided metric bounds `max (dist x₁ x₂) (dist p₁ p₂) ≤ dist (x₁, p₁) (x₂, p₂) ≤ ...` for
  `MetricSpace.ofRiemannianMetric` on `ℝ × TauCeti.UpperHalfSpace E` and
  `EuclideanSpace ℝ (Fin r) × TauCeti.UpperHalfSpace E`.
* `PaperLib.Hyperbolic.UpperHalfSpace.riemannianVolume_realProd_box_eq`,
  `PaperLib.Hyperbolic.UpperHalfSpace.riemannianVolume_euclideanProd_box_eq`,
  `PaperLib.Hyperbolic.UpperHalfSpace.riemannianVolume_realProd_box_fin1_le`:
  Riemannian volume of coordinate boxes in `ℝ × TauCeti.UpperHalfSpace E` and
  `EuclideanSpace ℝ (Fin r) × TauCeti.UpperHalfSpace E`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer (2006),
  DOI `10.1007/978-0-387-47322-2`.
* R. Benedetti and C. Petronio, *Lectures on Hyperbolic Geometry*, Springer (1992),
  DOI `10.1007/978-3-642-58158-8`.
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer (1983),
  DOI `10.1007/978-1-4612-1146-4`.
* Benjamin Barrett, David Hume, Larry Guth, Elia Portnoy, *Thick embeddings of graphs into
  symmetric spaces via coarse geometry*, arXiv:2112.05305 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Bundle Manifold MeasureTheory Riemannian.Tensor Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

noncomputable section

namespace PaperLib

open TauCeti

/-! ### Topological and Measurable Instances on `UpperHalfSpace E` -/

namespace Hyperbolic.UpperHalfSpace

open TauCeti.UpperHalfSpace

section Instances

variable {E : Type*} [NormedAddCommGroup E]

/-- `UpperHalfSpace E` is second countable whenever `E` is. -/
scoped instance instSecondCountableTopology [SecondCountableTopology E] :
    SecondCountableTopology (TauCeti.UpperHalfSpace E) :=
  inferInstanceAs (SecondCountableTopology (upperHalfSpaceOpens E))

/-- The Borel measurable space on `UpperHalfSpace E`. -/
scoped instance instMeasurableSpace : MeasurableSpace (TauCeti.UpperHalfSpace E) :=
  borel (TauCeti.UpperHalfSpace E)

/-- `UpperHalfSpace E` carries its Borel `σ`-algebra. -/
scoped instance instBorelSpace : BorelSpace (TauCeti.UpperHalfSpace E) := ⟨rfl⟩

/-- The inclusion `UpperHalfSpace.coe` into `WithLp 2 (E × ℝ)` is a topological embedding. -/
theorem isEmbedding_coe :
    Topology.IsEmbedding (coe : TauCeti.UpperHalfSpace E → WithLp 2 (E × ℝ)) :=
  Topology.IsEmbedding.subtypeVal

/-- The inclusion `UpperHalfSpace.coe` into `WithLp 2 (E × ℝ)` is continuous. -/
theorem continuous_coe : Continuous (coe : TauCeti.UpperHalfSpace E → WithLp 2 (E × ℝ)) :=
  continuous_subtypeVal

/-- The height projection `UpperHalfSpace.height` is continuous. -/
theorem continuous_height : Continuous (height : TauCeti.UpperHalfSpace E → ℝ) :=
  (WithLp.continuous_snd 2 E ℝ).comp continuous_coe

/-- Every chart of `UpperHalfSpace E` is global (`source = univ`). -/
theorem chartAt_source_eq_univ (α : TauCeti.UpperHalfSpace E) :
    (chartAt (WithLp 2 (E × ℝ)) α).source = Set.univ := by
  change ((OpenPartialHomeomorph.refl (WithLp 2 (E × ℝ))).subtypeRestr
    ⟨(show upperHalfSpaceOpens E from α)⟩).source = Set.univ
  simp

/-- The standard Euclidean Riemannian metric on `ℝ` is continuous. -/
scoped instance instIsContinuousRiemannianBundleReal :
    IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)

/-- The standard Euclidean Riemannian metric on `EuclideanSpace ℝ (Fin r)` is continuous. -/
scoped instance instIsContinuousRiemannianBundleEuclideanSpace (r : ℕ) :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin r))
      (fun x : EuclideanSpace ℝ (Fin r) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) (n := ω)

end Instances

/-- Canonical basepoint `(0, 1)` of `UpperHalfSpace E`. -/
private def basePoint (E : Type*) [NormedAddCommGroup E] : TauCeti.UpperHalfSpace E :=
  mk (WithLp.toLp 2 (0, 1)) (show 0 < (WithLp.toLp 2 ((0 : E), (1 : ℝ))).snd by simp)

/-! ### Exact Hyperbolic Distance Formula -/

section Distance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a `C¹` curve `γ` in `UpperHalfSpace E`, `tangentSpaceCastModel` sends its velocity
`mfderiv γ t 1` to `deriv (coe ∘ γ) t`. -/
private theorem tangentSpaceCastModel_mfderiv_curve {γ : ℝ → UpperHalfSpace E} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t 1) = deriv (coe ∘ γ) t := by
  have hcast := hγ.tangentSpaceCastModel_mfderiv_apply (1 : TangentSpace 𝓘(ℝ, ℝ) t)
  have heq : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) t γ = coe ∘ γ := by
    ext s; simp [writtenInExtChartAt, chartAt_apply]
  rw [hcast, heq]; rfl

/-- Algebraic Cauchy–Schwarz bound used in the potential derivative estimate on `UpperHalfSpace E`.
-/
private theorem upperHalfSpace_potential_cs {x v : E} {y w : ℝ} (hy : 0 < y) :
    |2 * y * inner ℝ x v + (y ^ 2 - ‖x‖ ^ 2 - 1) * w| ^ 2 ≤
      ((‖x‖ ^ 2 + y ^ 2 + 1) ^ 2 - (2 * y) ^ 2) * (‖v‖ ^ 2 + w ^ 2) := by
  have h1 : |2 * y * inner ℝ x v + (y ^ 2 - ‖x‖ ^ 2 - 1) * w| ≤
      2 * y * ‖x‖ * ‖v‖ + |y ^ 2 - ‖x‖ ^ 2 - 1| * |w| := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_two, abs_of_pos hy, mul_assoc]
    gcongr; exact abs_real_inner_le_norm _ _
  have hsq2 : (2 * y * ‖x‖ * ‖v‖ + |y ^ 2 - ‖x‖ ^ 2 - 1| * |w|) ^ 2 ≤
      ((2 * y * ‖x‖) ^ 2 + (y ^ 2 - ‖x‖ ^ 2 - 1) ^ 2) * (‖v‖ ^ 2 + w ^ 2) := by
    have h := sq_nonneg (2 * y * ‖x‖ * |w| - |y ^ 2 - ‖x‖ ^ 2 - 1| * ‖v‖)
    nlinarith [h, sq_abs (y ^ 2 - ‖x‖ ^ 2 - 1), sq_abs w]
  rw [← show (2 * y * ‖x‖) ^ 2 + (y ^ 2 - ‖x‖ ^ 2 - 1) ^ 2 =
      (‖x‖ ^ 2 + y ^ 2 + 1) ^ 2 - (2 * y) ^ 2 by ring]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans hsq2

/-- Regularized distance potential `(‖x‖² + y² + 1) / (2 * y)` along a `C¹` curve satisfies
`|g'| ≤ ‖γ'‖ / y` and `arcosh (F(q) + ε) - arcosh (1 + ε) ≤ pathELength`. -/
private theorem arcosh_eps_le_pathELength {q : UpperHalfSpace E} {γ : ℝ → UpperHalfSpace E}
    (h0 : γ 0 = basePoint E) (h1 : γ 1 = q)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) 1 γ (Set.Icc 0 1))
    (htop : Manifold.pathELength 𝓘(ℝ, WithLp 2 (E × ℝ)) γ 0 1 ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Real.arcosh ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q) + ε) -
      Real.arcosh (1 + ε) ≤
      (Manifold.pathELength 𝓘(ℝ, WithLp 2 (E × ℝ)) γ 0 1).toReal := by
  let F : WithLp 2 (E × ℝ) → ℝ := fun z ↦ (‖z.fst‖ ^ 2 + z.snd ^ 2 + 1) / (2 * z.snd)
  have hF_ge_one : ∀ z : WithLp 2 (E × ℝ), 0 < z.snd → 1 ≤ F z := fun z hz ↦ by
    rw [show F z = (‖z.fst‖ ^ 2 + z.snd ^ 2 + 1) / (2 * z.snd) from rfl, one_le_div (by linarith)]
    nlinarith [sq_nonneg (z.snd - 1), sq_nonneg ‖z.fst‖]
  have hc_cd : ContDiffOn ℝ 1 (coe ∘ γ) (Set.Icc 0 1) := by
    have hcm := (contMDiff_coe.of_le (show (1 : ℕ∞ω) ≤ ω from le_top)).comp_contMDiffOn hγ
    rwa [contMDiffOn_iff_contDiffOn] at hcm
  let c : ℝ → WithLp 2 (E × ℝ) := coe ∘ γ
  let x : ℝ → E := fun t ↦ (c t).fst; let y : ℝ → ℝ := fun t ↦ (c t).snd
  let g : ℝ → ℝ := fun t ↦ Real.arcosh (F (c t) + ε)
  have hx_cd : ContDiffOn ℝ 1 x (Set.Icc 0 1) :=
    (WithLp.fstL 2 ℝ E ℝ).contDiff.comp_contDiffOn hc_cd
  have hy_cd : ContDiffOn ℝ 1 y (Set.Icc 0 1) :=
    (WithLp.sndL 2 ℝ E ℝ).contDiff.comp_contDiffOn hc_cd
  have hy_pos : ∀ t, 0 < y t := fun t ↦ height_pos (γ t)
  have hF_gt_one : ∀ t, 1 < F (c t) + ε := fun t ↦ by linarith [hF_ge_one (c t) (hy_pos t)]
  let F' : ℝ → ℝ := fun t ↦
    (2 * y t * inner ℝ (x t) (derivWithin x (Set.Icc 0 1) t) +
      (y t ^ 2 - ‖x t‖ ^ 2 - 1) * derivWithin y (Set.Icc 0 1) t) / (2 * y t ^ 2)
  let g' : ℝ → ℝ := fun t ↦ F' t / Real.sqrt ((F (c t) + ε) ^ 2 - 1)
  have hFc : ContinuousOn (fun t ↦ F (c t) + ε) (Set.Icc 0 1) :=
    (((((hx_cd.continuousOn.norm.pow 2).add (hy_cd.continuousOn.pow 2)).add
      continuousOn_const).div (continuousOn_const.mul hy_cd.continuousOn) fun t _ ↦
        mul_ne_zero two_ne_zero (hy_pos t).ne').add continuousOn_const)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    Real.continuousOn_arcosh.comp hFc fun t _ ↦ (hF_gt_one t).le
  have hg'_cont : ContinuousOn g' (Set.Icc 0 1) := by
    have hdx_c := hx_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hdy_c := hy_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hF'_c : ContinuousOn F' (Set.Icc 0 1) :=
      (((continuousOn_const.mul hy_cd.continuousOn).mul (hx_cd.continuousOn.inner hdx_c)).add
        ((((hy_cd.continuousOn.pow 2).sub (hx_cd.continuousOn.norm.pow 2)).sub
          continuousOn_const).mul hdy_c)).div
        (continuousOn_const.mul (hy_cd.continuousOn.pow 2)) fun t _ ↦
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hy_pos t).ne')
    exact hF'_c.div (((hFc.pow 2).sub continuousOn_const).sqrt) fun t _ ↦
      (Real.sqrt_pos.mpr (by nlinarith [hF_gt_one t])).ne'
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdx : HasDerivAt x (derivWithin x (Set.Icc 0 1) t) t :=
      ((hx_cd.differentiableOn one_ne_zero t htIcc).differentiableAt hnhds).hasDerivAt.congr_deriv
        (derivWithin_of_mem_nhds hnhds).symm
    have hdy : HasDerivAt y (derivWithin y (Set.Icc 0 1) t) t :=
      ((hy_cd.differentiableOn one_ne_zero t htIcc).differentiableAt hnhds).hasDerivAt.congr_deriv
        (derivWithin_of_mem_nhds hnhds).symm
    have hnormx : HasDerivAt (fun s ↦ ‖x s‖ ^ 2)
        (2 * inner ℝ (x t) (derivWithin x (Set.Icc 0 1) t)) t := by
      have h := HasDerivAt.inner ℝ hdx hdx
      simp only [real_inner_self_eq_norm_sq] at h
      exact h.congr_deriv (by rw [real_inner_comm (derivWithin x (Set.Icc 0 1) t) (x t)]; ring)
    have hF_deriv : HasDerivAt (fun s ↦ F (c s) + ε) (F' t) t := by
      have hy2 : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * derivWithin y (Set.Icc 0 1) t) t :=
        (hdy.pow 2).congr_deriv (by simp)
      have hnum : HasDerivAt (fun s ↦ ‖x s‖ ^ 2 + y s ^ 2 + 1)
          (2 * inner ℝ (x t) (derivWithin x (Set.Icc 0 1) t) +
            2 * y t * derivWithin y (Set.Icc 0 1) t) t := (hnormx.add hy2).add_const 1
      refine ((hnum.div (hdy.const_mul 2)
        (mul_ne_zero two_ne_zero (hy_pos t).ne')).add_const ε).congr_deriv ?_
      have hyt := (hy_pos t).ne'; dsimp only [F']; field_simp [hyt]; ring
    refine ((Real.hasDerivAt_arcosh (hF_gt_one t)).comp t hF_deriv).congr_deriv ?_
    dsimp only [g']; ring
  have hpw : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖g' t‖ₑ ≤ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t 1‖ₑ := fun t ht ↦ by
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t :=
      ((hγ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableWithinAt (by simp)).mdifferentiableAt hnhds
    have hc_diff : DifferentiableAt ℝ c t :=
      (hc_cd.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt hnhds
    have hdx_eq : derivWithin x (Set.Icc 0 1) t = (deriv c t).fst := by
      rw [derivWithin_of_mem_nhds hnhds]
      exact ((WithLp.fstL 2 ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hc_diff.hasDerivAt).deriv
    have hdy_eq : derivWithin y (Set.Icc 0 1) t = (deriv c t).snd := by
      rw [derivWithin_of_mem_nhds hnhds]
      exact ((WithLp.sndL 2 ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hc_diff.hasDerivAt).deriv
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_def, tangentSpaceCastModel_mfderiv_curve hmd]
    have hyt : 0 < y t := hy_pos t; have hsq_rad : 0 < (F (c t) + ε) ^ 2 - 1 := by
      nlinarith [hF_gt_one t]
    have hnorm_c : ‖deriv c t‖ ^ 2 = ‖(deriv c t).fst‖ ^ 2 + (deriv c t).snd ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 (deriv c t)
    have hcs : |2 * y t * inner ℝ (x t) (deriv c t).fst +
        (y t ^ 2 - ‖x t‖ ^ 2 - 1) * (deriv c t).snd| ^ 2 ≤
        ((‖x t‖ ^ 2 + y t ^ 2 + 1) ^ 2 - (2 * y t) ^ 2) * ‖deriv c t‖ ^ 2 := by
      rw [hnorm_c]; exact upperHalfSpace_potential_cs hyt
    have hF'_sq : F' t ^ 2 ≤ ((F (c t) + ε) ^ 2 - 1) * (‖deriv c t‖ / y t) ^ 2 := by
      have hF_sq : F' t ^ 2 ≤ (F (c t) ^ 2 - 1) * (‖deriv c t‖ / y t) ^ 2 := by
        dsimp only [F', F]
        rw [hdx_eq, hdy_eq, div_pow, div_pow, div_le_iff₀ (pow_pos (by positivity) 2), ← sq_abs]
        have h2 : (((‖x t‖ ^ 2 + y t ^ 2 + 1) ^ 2 / (2 * y t) ^ 2 - 1) *
            (‖deriv c t‖ / y t) ^ 2) * (2 * y t ^ 2) ^ 2 =
            ((‖x t‖ ^ 2 + y t ^ 2 + 1) ^ 2 - (2 * y t) ^ 2) * ‖deriv c t‖ ^ 2 := by
          field_simp [hyt.ne']
        change |2 * y t * inner ℝ (x t) (deriv c t).fst +
            (y t ^ 2 - ‖x t‖ ^ 2 - 1) * (deriv c t).snd| ^ 2 ≤ _
        rw [h2]; exact hcs
      exact hF_sq.trans (mul_le_mul_of_nonneg_right (by nlinarith [hF_ge_one (c t) hyt, hε])
        (sq_nonneg _))
    have hsq : |g' t| ^ 2 ≤ (‖deriv c t‖ / y t) ^ 2 := by
      rw [sq_abs]; dsimp only [g']; rw [div_pow, Real.sq_sqrt hsq_rad.le, div_le_iff₀ hsq_rad]
      linarith [hF'_sq]
    exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg (norm_nonneg _) hyt.le)).mp hsq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv
    (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hg0 : g 0 = Real.arcosh (1 + ε) := by
    dsimp only [g, c, F]
    rw [Function.comp_apply, h0, show (basePoint E : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, 1)
      from coe_mk _ _]; norm_num
  have hg1 : g 1 = Real.arcosh (F (q : WithLp 2 (E × ℝ)) + ε) := by
    dsimp only [g, c]; rw [Function.comp_apply, h1]
  have hint_Ioo : IntegrableOn g' (Set.Ioo 0 1) MeasureTheory.volume := by
    have h : IntegrableOn g' (Set.Ioc 0 1) MeasureTheory.volume :=
      (hg'_cont.intervalIntegrable_of_Icc zero_le_one).1
    rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at h
  have hle_enn : ENNReal.ofReal (g 1 - g 0) ≤
      Manifold.pathELength 𝓘(ℝ, WithLp 2 (E × ℝ)) γ 0 1 := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    exact ((ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (norm_integral_le_integral_norm g'))).trans_eq
      (ofReal_integral_norm_eq_lintegral_eNorm hint_Ioo)).trans
      (setLIntegral_mono' measurableSet_Ioo hpw)
  dsimp only [F] at hg1; rw [snd_coe] at hg1; rw [← hg1, ← hg0]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle_enn

/-- Lower bound for hyperbolic distance from `(0, 1)` to `q` via `arcosh (F + ε)` as `ε → 0⁺`. -/
private theorem arcosh_le_riemannianEDist_basePoint (q : UpperHalfSpace E) :
    ENNReal.ofReal (Real.arcosh
        ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q))) ≤
      Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (basePoint E) q := by
  apply Manifold.le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  by_cases htop : Manifold.pathELength 𝓘(ℝ, WithLp 2 (E × ℝ)) γ 0 1 = ⊤
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq_ge1 : 1 ≤ (‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q) := by
    rw [one_le_div (by linarith [height_pos q])]
    nlinarith [sq_nonneg (height q - 1), sq_nonneg ‖(q : WithLp 2 (E × ℝ)).fst‖]
  have hcont : ContinuousOn (fun ε : ℝ ↦ Real.arcosh
      ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q) + ε) -
      Real.arcosh (1 + ε)) (Set.Ici 0) :=
    (Real.continuousOn_arcosh.comp (continuous_const.add continuous_id').continuousOn
      fun ε hε ↦ show 1 ≤ _ + ε by linarith [hq_ge1, Set.mem_Ici.mp hε]).sub
      (Real.continuousOn_arcosh.comp (continuous_const.add continuous_id').continuousOn
      fun ε hε ↦ show 1 ≤ 1 + ε by linarith [Set.mem_Ici.mp hε])
  have htend : Filter.Tendsto (fun ε : ℝ ↦ Real.arcosh
      ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q) + ε) -
      Real.arcosh (1 + ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.arcosh ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) /
        (2 * height q)) - Real.arcosh 1)) := by
    simpa using (hcont 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  rw [Real.arcosh_zero, sub_zero] at htend
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun _ hε ↦
    arcosh_eps_le_pathELength h0 h1 hγ htop hε)

/-- Upper bound for hyperbolic distance from `(0, 1)` to `q` in the non-vertical case `q.fst ≠ 0`.
-/
private theorem riemannianEDist_basePoint_le_arcosh_of_ne_zero (q : UpperHalfSpace E)
    (hx0 : (q : WithLp 2 (E × ℝ)).fst ≠ 0) :
    Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (basePoint E) q ≤
      ENNReal.ofReal (Real.arcosh
        ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q))) := by
  set x := (q : WithLp 2 (E × ℝ)).fst; set t := height q; have ht : 0 < t := height_pos q
  set r := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hx0; set u : E := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  set c := (r ^ 2 + t ^ 2 - 1) / (2 * r); set R := Real.sqrt (c ^ 2 + 1)
  have hR2 : R ^ 2 = c ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  set s₀ := -Real.arsinh c; set s₁ := Real.arsinh ((r - c) / t); set L := s₁ - s₀
  have hrc : (r - c) ^ 2 + t ^ 2 = R ^ 2 := by
    rw [hR2]; dsimp only [c]; field_simp [hr.ne']; ring
  have hsinh0 : Real.sinh s₀ = -c := by simp [s₀]
  have hcosh0 : Real.cosh s₀ = R := by
    rw [show s₀ = -Real.arsinh c from rfl, Real.cosh_neg, Real.cosh_arsinh]; congr 1; ring
  have hsinh1 : Real.sinh s₁ = (r - c) / t := Real.sinh_arsinh _
  have hcosh1 : Real.cosh s₁ = R / t := by
    rw [Real.cosh_arsinh, show 1 + ((r - c) / t) ^ 2 = (R / t) ^ 2 by
      field_simp [ht.ne']; linarith [hrc], Real.sqrt_sq (div_nonneg hR.le ht.le)]
  have hL_pos : 0 < L := Real.sinh_pos_iff.mp (by
    rw [show L = s₁ - s₀ from rfl, Real.sinh_sub, hsinh1, hcosh0, hcosh1, hsinh0,
      show (r - c) / t * R - R / t * -c = R * r / t by field_simp [ht.ne']; ring]
    positivity)
  have hcoshL : Real.cosh L = (r ^ 2 + t ^ 2 + 1) / (2 * t) := by
    rw [show L = s₁ - s₀ from rfl, Real.cosh_sub, hcosh1, hcosh0, hsinh1, hsinh0,
      show R / t * R - (r - c) / t * -c = (1 + r * c) / t by field_simp [ht.ne']; nlinarith [hR2]]
    dsimp only [c]; field_simp [hr.ne', ht.ne']; ring
  let γ : ℝ → UpperHalfSpace E := fun τ ↦
    mk (WithLp.toLp 2 ((c + R * Real.tanh (s₀ + τ * L)) • u, R / Real.cosh (s₀ + τ * L)))
      (show 0 < (WithLp.toLp 2 ((c + R * Real.tanh (s₀ + τ * L)) • u,
        R / Real.cosh (s₀ + τ * L))).snd by simp [div_pos hR (Real.cosh_pos _)])
  have h0 : γ 0 = basePoint E := by
    apply ext_fst_height
    · simp only [γ, zero_mul, add_zero, coe_mk, WithLp.toLp_fst, basePoint,
        Real.tanh_eq_sinh_div_cosh, hsinh0, hcosh0]
      rw [show c + R * (-c / R) = 0 by field_simp [hR.ne']; ring, zero_smul]
    · simp [γ, basePoint, hcosh0, div_self hR.ne']
  have h1 : γ 1 = q := by
    apply ext_fst_height
    · simp only [γ, one_mul, show s₀ + L = s₁ by ring, coe_mk, WithLp.toLp_fst,
        Real.tanh_eq_sinh_div_cosh, hsinh1, hcosh1]
      rw [show c + R * ((r - c) / t / (R / t)) = r by field_simp [hR.ne', ht.ne']; ring,
        show r • u = x by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']]
    · simp only [γ, one_mul, show s₀ + L = s₁ by ring, height_mk, WithLp.toLp_snd, hcosh1]
      change R / (R / t) = t; field_simp [hR.ne', ht.ne']
  have hcoe : coe ∘ γ = fun τ : ℝ ↦
      WithLp.toLp 2 ((c + R * (Real.sinh (s₀ + τ * L) / Real.cosh (s₀ + τ * L))) • u,
        R / Real.cosh (s₀ + τ * L)) := by ext τ; simp [γ, Real.tanh_eq_sinh_div_cosh]
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) 1 γ := by
    rw [← contMDiff_coe_comp_iff, hcoe, contMDiff_iff_contDiff]
    have hlin : ContDiff ℝ 1 (fun τ : ℝ ↦ s₀ + τ * L) :=
      contDiff_const.add (contDiff_id.mul contDiff_const)
    have hch_ne : ∀ τ, Real.cosh (s₀ + τ * L) ≠ 0 := fun τ ↦ (Real.cosh_pos _).ne'
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
      (((contDiff_const.add (contDiff_const.mul ((Real.contDiff_sinh.comp hlin).div
        (Real.contDiff_cosh.comp hlin) hch_ne))).smul contDiff_const).prodMk
        (contDiff_const.div (Real.contDiff_cosh.comp hlin) hch_ne))
  refine (Manifold.riemannianEDist_le_pathELength hsmooth.contMDiffOn h0 h1 zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hvel : ∀ τ : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ τ 1‖ₑ =
      ENNReal.ofReal L := fun τ ↦ by
    set s := s₀ + τ * L
    rw [← ofReal_norm, norm_def,
      tangentSpaceCastModel_mfderiv_curve (hsmooth.mdifferentiableAt (by simp))]
    have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
    have hch_ne := hch_pos.ne'
    have hlin_d : HasDerivAt (fun τ' : ℝ ↦ s₀ + τ' * L) L τ :=
      (((hasDerivAt_id τ).mul_const L).const_add s₀).congr_deriv (by ring)
    have htanh_d : HasDerivAt
        (fun τ' : ℝ ↦ Real.sinh (s₀ + τ' * L) / Real.cosh (s₀ + τ' * L))
        (L / Real.cosh s ^ 2) τ := by
      refine (hlin_d.sinh.div hlin_d.cosh hch_ne).congr_deriv ?_
      have hcs2 := Real.cosh_sq_sub_sinh_sq s
      change (Real.cosh s * L * Real.cosh s - Real.sinh s * (Real.sinh s * L)) /
          Real.cosh s ^ 2 = L / Real.cosh s ^ 2
      field_simp [hch_ne]; nlinarith [hcs2]
    have hfst_d : HasDerivAt
        (fun τ' : ℝ ↦ (c + R * (Real.sinh (s₀ + τ' * L) / Real.cosh (s₀ + τ' * L))) • u)
        ((R * L / Real.cosh s ^ 2) • u) τ :=
      (((htanh_d.const_mul R).const_add c).congr_deriv (by ring)).smul_const u
    have hsnd_d : HasDerivAt (fun τ' : ℝ ↦ R / Real.cosh (s₀ + τ' * L))
        (-(R * L * Real.sinh s / Real.cosh s ^ 2)) τ := by
      refine ((hasDerivAt_const τ R).div hlin_d.cosh hch_ne).congr_deriv ?_
      field_simp [hch_ne]; ring
    have hder : HasDerivAt (coe ∘ γ)
        (WithLp.toLp 2 ((R * L / Real.cosh s ^ 2) • u,
          -(R * L * Real.sinh s / Real.cosh s ^ 2))) τ := by
      rw [hcoe]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp_hasDerivAt
        τ (hfst_d.prodMk hsnd_d)
    have hsq : ‖WithLp.toLp 2 ((R * L / Real.cosh s ^ 2) • u,
        -(R * L * Real.sinh s / Real.cosh s ^ 2))‖ ^ 2 = (L * (R / Real.cosh s)) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, hu, mul_one,
        Real.norm_eq_abs, sq_abs]
      field_simp [hch_ne]; nlinarith [Real.cosh_sq_sub_sinh_sq s]
    have hnorm : ‖WithLp.toLp 2 ((R * L / Real.cosh s ^ 2) • u,
        -(R * L * Real.sinh s / Real.cosh s ^ 2))‖ = L * (R / Real.cosh s) := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ((R * L / Real.cosh s ^ 2) • u,
          -(R * L * Real.sinh s / Real.cosh s ^ 2))),
        mul_nonneg hL_pos.le (div_nonneg hR.le hch_pos.le)]
    rw [hder.deriv, hnorm, show height (γ τ) = R / Real.cosh s from height_mk _ _,
      mul_div_cancel_right₀ _ (div_pos hR hch_pos).ne']
  rw [setLIntegral_congr_fun measurableSet_Icc fun τ _ ↦ hvel τ, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
    ← hcoshL, Real.arcosh_cosh hL_pos.le]

/-- Upper bound for hyperbolic distance from `(0, 1)` to `q` via explicit vertical/semicircular
geodesics. -/
private theorem riemannianEDist_basePoint_le_arcosh (q : UpperHalfSpace E) :
    Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (basePoint E) q ≤
      ENNReal.ofReal (Real.arcosh
        ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q))) := by
  by_cases hx0 : (q : WithLp 2 (E × ℝ)).fst = 0
  · set t := height q; have ht : 0 < t := height_pos q; set a := Real.log t
    let γ : ℝ → UpperHalfSpace E := fun τ ↦ mk (WithLp.toLp 2 (0, Real.exp (τ * a)))
      (show 0 < (WithLp.toLp 2 ((0 : E), Real.exp (τ * a))).snd by simp [Real.exp_pos])
    have h0 : γ 0 = basePoint E := by apply ext_fst_height <;> simp [γ, basePoint]
    have h1 : γ 1 = q := by
      apply ext_fst_height
      · dsimp only [γ]; rw [coe_mk, WithLp.toLp_fst]; exact hx0.symm
      · simp [γ, a, Real.exp_log ht, t]
    have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) 1 γ := by
      rw [← contMDiff_coe_comp_iff, show coe ∘ γ = fun τ : ℝ ↦ WithLp.toLp 2 ((0 : E),
        Real.exp (τ * a)) from rfl, contMDiff_iff_contDiff]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_const.prodMk ((contDiff_id.mul contDiff_const).exp))
    refine (Manifold.riemannianEDist_le_pathELength hsmooth.contMDiffOn h0 h1 zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hvel : ∀ τ : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ τ 1‖ₑ =
        ENNReal.ofReal |a| := fun τ ↦ by
      rw [← ofReal_norm, norm_def,
        tangentSpaceCastModel_mfderiv_curve (hsmooth.mdifferentiableAt (by simp))]
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (s * a)) (a * Real.exp (τ * a)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).mul_const a).exp
      have hder : HasDerivAt (coe ∘ γ) (WithLp.toLp 2 ((0 : E), a * Real.exp (τ * a))) τ :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp_hasDerivAt
          τ ((hasDerivAt_const τ (0 : E)).prodMk he)
      have hsq : ‖WithLp.toLp 2 ((0 : E), a * Real.exp (τ * a))‖ ^ 2 =
          (|a| * Real.exp (τ * a)) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, mul_pow, sq_abs]
      have hnorm : ‖WithLp.toLp 2 ((0 : E), a * Real.exp (τ * a))‖ = |a| * Real.exp (τ * a) := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), a * Real.exp (τ * a))),
          mul_nonneg (abs_nonneg a) (Real.exp_pos (τ * a)).le]
      rw [hder.deriv, hnorm, show height (γ τ) = Real.exp (τ * a) from height_mk _ _,
        mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    rw [setLIntegral_congr_fun measurableSet_Icc fun τ _ ↦ hvel τ, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hcosh : Real.cosh |a| = (‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + t ^ 2 + 1) / (2 * t) := by
      rw [Real.cosh_abs, Real.cosh_eq, Real.exp_neg, Real.exp_log ht, hx0, norm_zero]
      field_simp [ht.ne']; ring
    rw [← hcosh, Real.arcosh_cosh (abs_nonneg a)]
  · exact riemannianEDist_basePoint_le_arcosh_of_ne_zero q hx0

/-- Exact hyperbolic distance formula from the canonical basepoint `(0, 1)` to any point `q`. -/
private theorem cosh_dist_basePoint (q : UpperHalfSpace E) :
    let _ : MetricSpace (UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
    Real.cosh (dist (basePoint E) q) =
      (‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q) := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  dsimp only
  have heq : Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (basePoint E) q =
      ENNReal.ofReal (Real.arcosh
        ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q))) :=
    le_antisymm (riemannianEDist_basePoint_le_arcosh q) (arcosh_le_riemannianEDist_basePoint q)
  have hge1 : 1 ≤ (‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q) := by
    rw [one_le_div (by linarith [height_pos q])]
    nlinarith [sq_nonneg (height q - 1), sq_nonneg ‖(q : WithLp 2 (E × ℝ)).fst‖]
  have hdist : dist (basePoint E) q =
      Real.arcosh ((‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + height q ^ 2 + 1) / (2 * height q)) := by
    change (Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (basePoint E) q).toReal = _
    rw [heq, ENNReal.toReal_ofReal (Real.arcosh_nonneg hge1)]
  rw [hdist, Real.cosh_arcosh hge1]

/-- **Exact hyperbolic distance formula (`cosh` form).**
For `p, q : UpperHalfSpace E` equipped with its induced Riemannian metric,
`cosh (dist p q) = 1 + (‖p.fst - q.fst‖² + (height p - height q)²) / (2 * height p * height q)`. -/
theorem cosh_dist_eq (p q : UpperHalfSpace E) :
    let _ : MetricSpace (UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
    Real.cosh (dist p q) =
      1 + (‖(p : WithLp 2 (E × ℝ)).fst - (q : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
        (height p - height q) ^ 2) / (2 * height p * height q) := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  dsimp only
  have hp := height_pos p
  set c := (height p)⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  set Φ := similarity c hc (.refl ℝ E) (-(c • (p : WithLp 2 (E × ℝ)).fst))
  have hΦp : Φ p = basePoint E := by
    apply ext_fst_height
    · simp [Φ, basePoint]
    · simp [Φ, c, inv_mul_cancel₀ hp.ne', basePoint]
  rw [((IsometryClass.isometry Φ).dist_eq p q).symm, hΦp, cosh_dist_basePoint (Φ q)]
  have hfst : ((Φ q : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst =
      c • ((q : WithLp 2 (E × ℝ)).fst - (p : WithLp 2 (E × ℝ)).fst) := by
    simp [Φ, ← sub_eq_add_neg, smul_sub]
  rw [hfst, height_similarity_apply, norm_smul, Real.norm_of_nonneg hc.le, norm_sub_rev, mul_pow]
  simp only [c]
  field_simp [hp.ne', (height_pos q).ne']; ring

/-- **Exact hyperbolic distance formula (`arcosh` form).**
For `p, q : UpperHalfSpace E` equipped with its induced Riemannian metric,
`dist p q = arcosh (1 + (‖p.fst - q.fst‖² + (height p - height q)²) / (2 * height p * height q))`.
-/
theorem dist_eq_arcosh (p q : UpperHalfSpace E) :
    let _ : MetricSpace (UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
    dist p q =
      Real.arcosh (1 + (‖(p : WithLp 2 (E × ℝ)).fst - (q : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
        (height p - height q) ^ 2) / (2 * height p * height q)) := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  dsimp only; rw [← cosh_dist_eq p q, Real.arcosh_cosh dist_nonneg]

end Distance

/-! ### Riemannian Volume of Coordinate Boxes in `UpperHalfSpace E` -/

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Differential of the inverse global chart of `UpperHalfSpace E` is the identity in
`tangentSpaceCastModel` coordinates. -/
private theorem tangentSpaceCastModel_mfderiv_chartAt_symm (α : UpperHalfSpace E)
    {y : WithLp 2 (E × ℝ)} (hy : y ∈ (chartAt (WithLp 2 (E × ℝ)) α).target)
    (v : WithLp 2 (E × ℝ)) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) ((chartAt (WithLp 2 (E × ℝ)) α).symm y)
      (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
        (chartAt (WithLp 2 (E × ℝ)) α).symm y v) = v := by
  let e := chartAt (WithLp 2 (E × ℝ)) α
  have hmd : MDifferentiableAt 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) e.symm y :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (H := WithLp 2 (E × ℝ)) (x := α)
      (n := ∞)).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) y e.symm =ᶠ[𝓝 y]
      id := by
    filter_upwards [e.open_target.mem_nhds hy] with q hq
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, extChartAt_coe,
      modelWithCornersSelf_coe]
    change chartAt (WithLp 2 (E × ℝ)) (e.symm y) (e.symm q) = q
    rw [chartAt_apply]; exact e.right_inv hq
  have hcast := hmd.tangentSpaceCastModel_mfderiv_apply (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) y)
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hev.fderiv_eq, fderiv_id,
    ContinuousLinearMap.id_apply] at hcast
  exact hcast

/-- Exact 1D Lebesgue integral `∫⁻ t in Icc a b, ofReal (t ^ (d + 1))⁻¹ = ofReal ((a⁻ᵈ - b⁻ᵈ)/d)`
for `0 < a ≤ b` and `1 ≤ d`. -/
private theorem setLIntegral_inv_pow_Icc {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Icc a b, ENNReal.ofReal (t ^ (d + 1))⁻¹ ∂MeasureTheory.volume =
      ENNReal.ofReal (((a ^ d)⁻¹ - (b ^ d)⁻¹) / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (d + 1))⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ (continuous_pow (d + 1)).continuousOn fun t ht ↦
      pow_ne_zero (d + 1) (lt_of_lt_of_le ha ht.1).ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ (d + 1))⁻¹) MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -((d : ℝ) * s ^ d)⁻¹) (t ^ (d + 1))⁻¹ t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have htne : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    refine (((hasDerivAt_pow d t).const_mul (d : ℝ)).inv
      (mul_ne_zero hdpos.ne' (pow_ne_zero d htne))).neg.congr_deriv ?_
    have hpow : t ^ d = t ^ (d - 1) * t := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    have hpow1 : t ^ (d + 1) = t ^ (d - 1) * t ^ 2 := by rw [pow_succ, hpow]; ring
    rw [neg_div, neg_neg, hpow1, hpow]
    field_simp [hdpos.ne', htne, pow_ne_zero (d - 1) htne]
  have hftc : ∫ t in a..b, (t ^ (d + 1))⁻¹ = ((a ^ d)⁻¹ - (b ^ d)⁻¹) / (d : ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [hdpos.ne', pow_ne_zero d ha.ne', pow_ne_zero d (lt_of_lt_of_le ha hab).ne']; ring
  rw [← restrict_Ioc_eq_restrict_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint.1
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht ↦
        inv_nonneg.mpr (pow_nonneg (ha.trans ht.1).le _))),
    ← intervalIntegral.integral_of_le hab, hftc]

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- A box `WithLp.toLp 2 '' (S ×ˢ Icc a b)` in `WithLp 2 (E × ℝ)` is measurable when `S` is. -/
private theorem measurableSet_toLp_box {S : Set E} (hS : MeasurableSet S) (a b : ℝ) :
    MeasurableSet (WithLp.toLp 2 '' (S ×ˢ Set.Icc a b)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toHomeomorph.measurableEmbedding
    |>.measurableSet_image.mpr (hS.prod measurableSet_Icc)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every box `WithLp.toLp 2 '' (S ×ˢ Icc a b)` with `0 < a` lies in the chart target of
`basePoint E`. -/
private theorem subset_chartAt_target (S : Set E) {a b : ℝ} (ha : 0 < a) :
    WithLp.toLp 2 '' (S ×ˢ Set.Icc a b) ⊆
      (chartAt (WithLp 2 (E × ℝ)) (basePoint E)).target := by
  rintro y ⟨⟨x, t⟩, ⟨_, hht⟩, rfl⟩
  let e := chartAt (WithLp 2 (E × ℝ)) (basePoint E)
  have htpos : 0 < (WithLp.toLp 2 (x, t)).snd := lt_of_lt_of_le ha hht.1
  have hms := e.map_source (by rw [chartAt_source_eq_univ]; trivial :
    mk (WithLp.toLp 2 (x, t)) htpos ∈ e.source)
  have heq : e (mk (WithLp.toLp 2 (x, t)) htpos) = WithLp.toLp 2 (x, t) :=
    (chartAt_apply (basePoint E) _).trans (coe_mk _ _)
  rwa [heq] at hms

/-- Exact Lebesgue integral of `(y.snd ^ (d + 1))⁻¹` over a coordinate box in `WithLp 2 (E × ℝ)`.
-/
private theorem setLIntegral_toLp_box {S : Set E} (hS : MeasurableSet S) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 1 ≤ Module.finrank ℝ E) :
    ∫⁻ y in WithLp.toLp 2 '' (S ×ˢ Set.Icc a b),
        ENNReal.ofReal ((y.snd ^ (Module.finrank ℝ E + 1))⁻¹) ∂MeasureTheory.volume =
      MeasureTheory.volume S *
        ENNReal.ofReal (((a ^ Module.finrank ℝ E)⁻¹ - (b ^ Module.finrank ℝ E)⁻¹) /
          (Module.finrank ℝ E : ℝ)) := by
  let V := WithLp 2 (E × ℝ)
  have hmp := WithLp.volume_preserving_toLp E ℝ
  have hmeas_V : Measurable (fun y : V ↦
      ENNReal.ofReal ((y.snd ^ (Module.finrank ℝ E + 1))⁻¹)) := by fun_prop
  have htoLp : Measurable (WithLp.toLp 2 : E × ℝ → V) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.measurable
  have hpre : WithLp.toLp 2 ⁻¹' (WithLp.toLp 2 '' (S ×ˢ Set.Icc a b)) = S ×ˢ Set.Icc a b :=
    Set.preimage_image_eq _ (WithLp.equiv 2 (E × ℝ)).symm.injective
  rw [← hmp.map_eq, setLIntegral_map (measurableSet_toLp_box hS a b) hmeas_V htoLp, hpre,
    Measure.volume_eq_prod]
  change ∫⁻ z in S ×ˢ Set.Icc a b, ENNReal.ofReal ((z.2 ^ (Module.finrank ℝ E + 1))⁻¹)
      ∂(MeasureTheory.volume.prod MeasureTheory.volume) = _
  rw [setLIntegral_prod_symm _ (by fun_prop : Measurable fun z : E × ℝ ↦
      ENNReal.ofReal ((z.2 ^ (Module.finrank ℝ E + 1))⁻¹)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _
      (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (Module.finrank ℝ E + 1))⁻¹),
    mul_comm, setLIntegral_inv_pow_Icc hd ha hab]

/-- **Exact Riemannian volume of a coordinate box in `UpperHalfSpace E`.**
For any measurable `S ⊆ E`, `0 < a ≤ b`, and `d = Module.finrank ℝ E ≥ 1`,
the hyperbolic volume of `{(x, t) ∈ UpperHalfSpace E | x ∈ S ∧ t ∈ [a, b]}` is
`volume S * ENNReal.ofReal (((a ^ d)⁻¹ - (b ^ d)⁻¹) / d)`. -/
theorem riemannianVolume_box_eq {S : Set E} (hS : MeasurableSet S) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 1 ≤ Module.finrank ℝ E) :
    riemannianVolume 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
        {p : UpperHalfSpace E | (p : WithLp 2 (E × ℝ)).fst ∈ S ∧ height p ∈ Set.Icc a b} =
      MeasureTheory.volume S *
        ENNReal.ofReal (((a ^ Module.finrank ℝ E)⁻¹ - (b ^ Module.finrank ℝ E)⁻¹) /
          (Module.finrank ℝ E : ℝ)) := by
  let V := WithLp 2 (E × ℝ)
  let α := basePoint E; let e := chartAt V α; let bV := stdOrthonormalBasis ℝ V
  let A : Set (UpperHalfSpace E) := {p | (p : V).fst ∈ S ∧ height p ∈ Set.Icc a b}
  let s : Set V := WithLp.toLp 2 '' (S ×ˢ Set.Icc a b)
  have hs_meas : MeasurableSet s := measurableSet_toLp_box hS a b
  have hs_tgt : s ⊆ e.target := subset_chartAt_target S ha
  have hf_img : e.symm '' s = A := by
    ext p
    constructor
    · rintro ⟨y, ⟨⟨x, t⟩, ⟨hxS, hht⟩, rfl⟩, rfl⟩
      have hcoe : (e.symm (WithLp.toLp 2 (x, t)) : V) = WithLp.toLp 2 (x, t) := by
        change chartAt (WithLp 2 (E × ℝ)) α (e.symm (WithLp.toLp 2 (x, t))) = _
        exact e.right_inv (hs_tgt ⟨(x, t), ⟨hxS, hht⟩, rfl⟩)
      exact ⟨by simpa [hcoe] using hxS, by simpa [← snd_coe, hcoe] using hht⟩
    · rintro ⟨hpS, hph⟩
      refine ⟨(p : V), ⟨((p : V).fst, height p), ⟨hpS, hph⟩,
        (WithLp.ext_iff 2).2 (Prod.ext rfl rfl)⟩, ?_⟩
      change e.symm (chartAt (WithLp 2 (E × ℝ)) α p) = p
      exact e.left_inv (by rw [chartAt_source_eq_univ]; trivial)
  have hmd : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y := fun y hy ↦
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := α) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (hs_tgt hy))).mdifferentiableAt (by simp)
  have hjac : ∀ y ∈ s, riemannianJacobian (I := 𝓘(ℝ, V)) bV.toBasis e.symm y =
      (y.snd ^ (Module.finrank ℝ E + 1))⁻¹ := fun y hy ↦ by
    have hcoe : (e.symm y : V) = y := by
      change chartAt (WithLp 2 (E × ℝ)) α (e.symm y) = y; exact e.right_inv (hs_tgt hy)
    have hypos : 0 < y.snd := by rw [← hcoe, snd_coe]; exact height_pos (e.symm y)
    have hgram : Matrix.gram ℝ
          (fun i : Fin (Module.finrank ℝ V) ↦ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y (bV.toBasis i)) =
        ((y.snd ^ 2)⁻¹ : ℝ) • (1 : Matrix (Fin (Module.finrank ℝ V)) _ ℝ) := by
      ext i j
      rw [Matrix.gram_apply, inner_def,
        tangentSpaceCastModel_mfderiv_chartAt_symm α (hs_tgt hy),
        tangentSpaceCastModel_mfderiv_chartAt_symm α (hs_tgt hy),
        OrthonormalBasis.coe_toBasis, ← snd_coe, hcoe, orthonormal_iff_ite.mp bV.orthonormal i j]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, div_eq_inv_mul]
    have hdimV : Module.finrank ℝ V = Module.finrank ℝ E + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    rw [riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, hdimV, show ((y.snd ^ 2)⁻¹) ^ (Module.finrank ℝ E + 1) =
        ((y.snd ^ (Module.finrank ℝ E + 1))⁻¹) ^ 2 by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm],
      Real.sqrt_sq (inv_nonneg.mpr (pow_nonneg hypos.le _))]
  have hcov := bV.toBasis.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, V)) (M := UpperHalfSpace E) rfl hs_meas
    (e.symm.injOn.mono hs_tgt) hmd (fun _ ↦ 1)
  rw [hf_img, bV.addHaar_eq_volume] at hcov
  simp only [lintegral_const, Measure.restrict_apply_univ, mul_one, one_mul] at hcov
  rw [hcov, setLIntegral_congr_fun hs_meas fun y hy ↦ by rw [hjac y hy]]
  exact setLIntegral_toLp_box hS ha hab hd

/-- **Upper bound for the Riemannian volume of a coordinate box in `UpperHalfSpace E`.** -/
theorem riemannianVolume_box_le {S : Set E} (hS : MeasurableSet S) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 1 ≤ Module.finrank ℝ E) :
    riemannianVolume 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
        {p : UpperHalfSpace E | (p : WithLp 2 (E × ℝ)).fst ∈ S ∧ height p ∈ Set.Icc a b} ≤
      MeasureTheory.volume S *
        ENNReal.ofReal (1 / ((Module.finrank ℝ E : ℝ) * a ^ Module.finrank ℝ E)) := by
  rw [riemannianVolume_box_eq hS ha hab hd]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have hdpos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbpos : 0 < b ^ Module.finrank ℝ E := pow_pos (lt_of_lt_of_le ha hab) _
  rw [div_le_iff₀ hdpos, show 1 / ((Module.finrank ℝ E : ℝ) * a ^ Module.finrank ℝ E) *
      (Module.finrank ℝ E : ℝ) = (a ^ Module.finrank ℝ E)⁻¹ by
    field_simp [hdpos.ne', (pow_pos ha _).ne']]
  linarith [inv_pos.mpr hbpos]

/-- **Riemannian volume bound for coordinate boxes in `UpperHalfSpace (ℝ²)`.** -/
theorem riemannianVolume_box_fin2_le {v₁ v₂ w₁ w₂ a b : ℝ}
    (hv : v₁ ≤ v₂) (hw : w₁ ≤ w₂) (ha : 0 < a) (hab : a ≤ b) :
    riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
        {p | (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).fst 0 ∈ Set.Icc v₁ v₂ ∧
          (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).fst 1 ∈ Set.Icc w₁ w₂ ∧
          height p ∈ Set.Icc a b} ≤
      ENNReal.ofReal ((v₂ - v₁) * (w₂ - w₁) / (2 * a ^ 2)) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc v₁ v₂ ∧ x 1 ∈ Set.Icc w₁ w₂}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  have hvolS : MeasureTheory.volume S = ENNReal.ofReal ((v₂ - v₁) * (w₂ - w₁)) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    have hpre : S = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        (Set.univ.pi ![Set.Icc v₁ v₂, Set.Icc w₁ w₂]) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpi : MeasurableSet (Set.univ.pi ![Set.Icc v₁ v₂, Set.Icc w₁ w₂]) :=
      MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
    rw [hpre, hmp.measure_preimage hpi.nullMeasurableSet, MeasureTheory.volume_pi_pi,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hv)]
  have hle := riemannianVolume_box_le (E := EuclideanSpace ℝ (Fin 2)) hS_meas ha hab (by simp)
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, hvolS,
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw))] at hle
  simpa [S, div_eq_mul_inv, mul_assoc, and_assoc] using hle

end Volume

end Hyperbolic.UpperHalfSpace

/-! ### Riemannian Product Distance Comparison -/

namespace Manifold

open TauCeti.Manifold

section ProdDistance

open scoped TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Norm of a product tangent vector dominates the norm of its first component. -/
private theorem enorm_fst_le_enorm_prod (p : M × N) (v : TangentSpace (I.prod J) p) :
    ‖(tangentSpaceProdEquiv p v).1‖ₑ ≤ ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖(tangentSpaceProdEquiv p v).1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_tangentSpace_prod]
    linarith [real_inner_self_nonneg (x := (tangentSpaceProdEquiv p v).2)]
  nlinarith [norm_nonneg (tangentSpaceProdEquiv p v).1, norm_nonneg v]

/-- Norm of a product tangent vector dominates the norm of its second component. -/
private theorem enorm_snd_le_enorm_prod (p : M × N) (v : TangentSpace (I.prod J) p) :
    ‖(tangentSpaceProdEquiv p v).2‖ₑ ≤ ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖(tangentSpaceProdEquiv p v).2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_tangentSpace_prod]
    linarith [real_inner_self_nonneg (x := (tangentSpaceProdEquiv p v).1)]
  nlinarith [norm_nonneg (tangentSpaceProdEquiv p v).2, norm_nonneg v]

/-- First-factor Riemannian distance is bounded above by the product Riemannian distance. -/
theorem riemannianEDist_prod_left_le (p q : M × N) :
    riemannianEDist I p.1 q.1 ≤ riemannianEDist (I.prod J) p q := by
  apply le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  refine (riemannianEDist_le_pathELength ((contMDiff_fst.of_le le_top).comp_contMDiffOn hγ)
    (by simp [h0]) (by simp [h1]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod J) γ t :=
    ((hγ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hfst : mfderiv 𝓘(ℝ, ℝ) I (Prod.fst ∘ γ) t 1 =
      (tangentSpaceProdEquiv (γ t) (mfderiv 𝓘(ℝ, ℝ) (I.prod J) γ t 1)).1 := by
    have happ := congrArg (fun L ↦ L 1) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I.prod J) (I'' := I)
      (f := γ) (g := Prod.fst) (x := t)
      ((contMDiff_fst (n := 1)).mdifferentiableAt one_ne_zero) hmd)
    rw [happ, ContinuousLinearMap.comp_apply, mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
  rw [hfst]; exact enorm_fst_le_enorm_prod _ _

/-- Second-factor Riemannian distance is bounded above by the product Riemannian distance. -/
theorem riemannianEDist_prod_right_le (p q : M × N) :
    riemannianEDist J p.2 q.2 ≤ riemannianEDist (I.prod J) p q := by
  apply le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  refine (riemannianEDist_le_pathELength ((contMDiff_snd.of_le le_top).comp_contMDiffOn hγ)
    (by simp [h0]) (by simp [h1]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod J) γ t :=
    ((hγ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hsnd : mfderiv 𝓘(ℝ, ℝ) J (Prod.snd ∘ γ) t 1 =
      (tangentSpaceProdEquiv (γ t) (mfderiv 𝓘(ℝ, ℝ) (I.prod J) γ t 1)).2 := by
    have happ := congrArg (fun L ↦ L 1) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I.prod J) (I'' := J)
      (f := γ) (g := Prod.snd) (x := t)
      ((contMDiff_snd (n := 1)).mdifferentiableAt one_ne_zero) hmd)
    rw [happ, ContinuousLinearMap.comp_apply, mfderiv_snd, tangentSpaceProdEquiv_apply]; rfl
  rw [hsnd]; exact enorm_snd_le_enorm_prod _ _

/-- Along a horizontal slice `y = const`, product Riemannian distance is at most the first-factor
distance. -/
private theorem riemannianEDist_prod_mk_const_le (x₁ x₂ : M) (y : N) :
    riemannianEDist (I.prod J) (x₁, y) (x₂, y) ≤ riemannianEDist I x₁ x₂ := by
  apply le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  let γ' : ℝ → M × N := fun t ↦ (γ t, y)
  have hγ' : CMDiff[Set.Icc 0 1] 1 γ' := hγ.prodMk contMDiffOn_const
  refine (riemannianEDist_le_pathELength hγ'
    (show γ' 0 = (x₁, y) from Prod.ext h0 rfl)
    (show γ' 1 = (x₂, y) from Prod.ext h1 rfl) zero_le_one).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hvel : tangentSpaceProdEquiv (γ' t) (mfderiv 𝓘(ℝ, ℝ) (I.prod J) γ' t 1) =
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1, 0) := by
    have happ := congrArg (fun L ↦ L 1) (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J)
      (f := γ) (g := fun _ : ℝ ↦ y) (x := t) hmd (mdifferentiableAt_const (c := y)))
    simp only [mfderiv_const] at happ
    rw [tangentSpaceProdEquiv_apply, happ]; rfl
  rw [← ofReal_norm, ← ofReal_norm]
  congr 1
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangentSpace_prod, hvel,
    inner_zero_left, add_zero]

/-- Along a vertical slice `x = const`, product Riemannian distance is at most the second-factor
distance. -/
private theorem riemannianEDist_prod_const_mk_le (x : M) (y₁ y₂ : N) :
    riemannianEDist (I.prod J) (x, y₁) (x, y₂) ≤ riemannianEDist J y₁ y₂ := by
  apply le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  let γ' : ℝ → M × N := fun t ↦ (x, γ t)
  have hγ' : CMDiff[Set.Icc 0 1] 1 γ' := contMDiffOn_const.prodMk hγ
  refine (riemannianEDist_le_pathELength hγ'
    (show γ' 0 = (x, y₁) from Prod.ext rfl h0)
    (show γ' 1 = (x, y₂) from Prod.ext rfl h1) zero_le_one).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t :=
    ((hγ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hvel : tangentSpaceProdEquiv (γ' t) (mfderiv 𝓘(ℝ, ℝ) (I.prod J) γ' t 1) =
      (0, mfderiv 𝓘(ℝ, ℝ) J γ t 1) := by
    have happ := congrArg (fun L ↦ L 1) (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J)
      (f := fun _ : ℝ ↦ x) (g := γ) (x := t) (mdifferentiableAt_const (c := x)) hmd)
    simp only [mfderiv_const] at happ
    rw [tangentSpaceProdEquiv_apply, happ]; rfl
  rw [← ofReal_norm, ← ofReal_norm]
  congr 1
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangentSpace_prod, hvel,
    inner_zero_left, zero_add]

/-- Product Riemannian distance is bounded above by the sum of the factor Riemannian distances. -/
theorem riemannianEDist_prod_le_add (p q : M × N) :
    riemannianEDist (I.prod J) p q ≤ riemannianEDist I p.1 q.1 + riemannianEDist J p.2 q.2 :=
  (riemannianEDist_triangle (I := I.prod J) (x := p) (y := (q.1, p.2)) (z := q)).trans
    (add_le_add (riemannianEDist_prod_mk_const_le p.1 q.1 p.2)
      (riemannianEDist_prod_const_mk_le q.1 p.2 q.2))

end ProdDistance

end Manifold

/-! ### Riemannian Products `ℝ × UpperHalfSpace E` and `ℝʳ × UpperHalfSpace E` -/

namespace Hyperbolic.UpperHalfSpace

open TauCeti.UpperHalfSpace

section ProdBounds

open scoped TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem max_dist_le_dist_innerProd {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [IsContinuousRiemannianBundle G (fun x : G ↦ TangentSpace 𝓘(ℝ, G) x)]
    (x₁ x₂ : G) (p₁ p₂ : UpperHalfSpace E) :
    let _ : MetricSpace (G × UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (G × UpperHalfSpace E)
    max (dist x₁ x₂)
        (let _ : MetricSpace (UpperHalfSpace E) :=
          MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
         dist p₁ p₂) ≤
      dist (x₁, p₁) (x₂, p₂) := by
  have h1 : edist x₁ x₂ ≤
      Manifold.riemannianEDist (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (x₁, p₁) (x₂, p₂) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, G))]
    exact Manifold.riemannianEDist_prod_left_le (x₁, p₁) (x₂, p₂)
  have hne : Manifold.riemannianEDist (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ)))
      (x₁, p₁) (x₂, p₂) ≠ ⊤ := Manifold.riemannianEDist_ne_top _ _ _
  change max (dist x₁ x₂)
      (Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p₁ p₂).toReal ≤
    (Manifold.riemannianEDist (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (x₁, p₁) (x₂, p₂)).toReal
  refine max_le (by rw [dist_edist]; exact ENNReal.toReal_mono hne h1)
    (ENNReal.toReal_mono hne (Manifold.riemannianEDist_prod_right_le (x₁, p₁) (x₂, p₂)))

private theorem dist_innerProd_le_add {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [IsContinuousRiemannianBundle G (fun x : G ↦ TangentSpace 𝓘(ℝ, G) x)]
    (x₁ x₂ : G) (p₁ p₂ : UpperHalfSpace E) :
    let _ : MetricSpace (G × UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (G × UpperHalfSpace E)
    dist (x₁, p₁) (x₂, p₂) ≤
      dist x₁ x₂ +
        (let _ : MetricSpace (UpperHalfSpace E) :=
          MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
         dist p₁ p₂) := by
  have hle : Manifold.riemannianEDist (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (x₁, p₁) (x₂, p₂) ≤
      edist x₁ x₂ + Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p₁ p₂ := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, G))]
    exact Manifold.riemannianEDist_prod_le_add (x₁, p₁) (x₂, p₂)
  have hne1 : edist x₁ x₂ ≠ ⊤ := edist_ne_top _ _
  have hne2 : Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p₁ p₂ ≠ ⊤ :=
    Manifold.riemannianEDist_ne_top _ _ _
  change (Manifold.riemannianEDist (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ)))
      (x₁, p₁) (x₂, p₂)).toReal ≤
    dist x₁ x₂ + (Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p₁ p₂).toReal
  rw [dist_edist, ← ENNReal.toReal_add hne1 hne2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hle

/-- Lower bound for the Riemannian product distance on `ℝ × UpperHalfSpace E`:
`max (dist x₁ x₂) (dist p₁ p₂) ≤ dist (x₁, p₁) (x₂, p₂)`. -/
theorem max_dist_le_dist_realProd (x₁ x₂ : ℝ) (p₁ p₂ : UpperHalfSpace E) :
    let _ : MetricSpace (ℝ × UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (ℝ × UpperHalfSpace E)
    max (dist x₁ x₂)
        (let _ : MetricSpace (UpperHalfSpace E) :=
          MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
         dist p₁ p₂) ≤
      dist (x₁, p₁) (x₂, p₂) :=
  max_dist_le_dist_innerProd x₁ x₂ p₁ p₂

/-- Upper bound for the Riemannian product distance on `ℝ × UpperHalfSpace E`:
`dist (x₁, p₁) (x₂, p₂) ≤ dist x₁ x₂ + dist p₁ p₂`. -/
theorem dist_realProd_le_add (x₁ x₂ : ℝ) (p₁ p₂ : UpperHalfSpace E) :
    let _ : MetricSpace (ℝ × UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (ℝ × UpperHalfSpace E)
    dist (x₁, p₁) (x₂, p₂) ≤
      dist x₁ x₂ +
        (let _ : MetricSpace (UpperHalfSpace E) :=
          MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
         dist p₁ p₂) :=
  dist_innerProd_le_add x₁ x₂ p₁ p₂

/-- Lower bound for the Riemannian product distance on
`EuclideanSpace ℝ (Fin r) × UpperHalfSpace E`:
`max (dist x₁ x₂) (dist p₁ p₂) ≤ dist (x₁, p₁) (x₂, p₂)`. -/
theorem max_dist_le_dist_euclideanProd {r : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin r)) (p₁ p₂ : UpperHalfSpace E) :
    let _ : MetricSpace (EuclideanSpace ℝ (Fin r) × UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric
        (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, WithLp 2 (E × ℝ)))
        (EuclideanSpace ℝ (Fin r) × UpperHalfSpace E)
    max (dist x₁ x₂)
        (let _ : MetricSpace (UpperHalfSpace E) :=
          MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
         dist p₁ p₂) ≤
      dist (x₁, p₁) (x₂, p₂) :=
  max_dist_le_dist_innerProd x₁ x₂ p₁ p₂

/-- Upper bound for the Riemannian product distance on
`EuclideanSpace ℝ (Fin r) × UpperHalfSpace E`:
`dist (x₁, p₁) (x₂, p₂) ≤ dist x₁ x₂ + dist p₁ p₂`. -/
theorem dist_euclideanProd_le_add {r : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin r)) (p₁ p₂ : UpperHalfSpace E) :
    let _ : MetricSpace (EuclideanSpace ℝ (Fin r) × UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric
        (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, WithLp 2 (E × ℝ)))
        (EuclideanSpace ℝ (Fin r) × UpperHalfSpace E)
    dist (x₁, p₁) (x₂, p₂) ≤
      dist x₁ x₂ +
        (let _ : MetricSpace (UpperHalfSpace E) :=
          MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
         dist p₁ p₂) :=
  dist_innerProd_le_add x₁ x₂ p₁ p₂

section ProdVolume

variable [FiniteDimensional ℝ E]

private theorem riemannianJacobian_prod_chartAt_symm {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (bp : UpperHalfSpace E) (u : G) {y : WithLp 2 (E × ℝ)}
    (hy : y ∈ (chartAt (WithLp 2 (E × ℝ)) bp).target) :
    riemannianJacobian (I := 𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ)))
        ((stdOrthonormalBasis ℝ G).prod (stdOrthonormalBasis ℝ (WithLp 2 (E × ℝ)))).toBasis
        (fun z : WithLp 2 (G × WithLp 2 (E × ℝ)) ↦
          (z.fst, (chartAt (WithLp 2 (E × ℝ)) bp).symm z.snd))
        (WithLp.toLp 2 (u, y)) =
      (y.snd ^ (Module.finrank ℝ E + 1))⁻¹ := by
  let V := WithLp 2 (E × ℝ)
  let F := WithLp 2 (G × V)
  let e := chartAt V bp
  let Iprod := 𝓘(ℝ, G).prod 𝓘(ℝ, V)
  let o₁ := stdOrthonormalBasis ℝ G
  let o₂ := stdOrthonormalBasis ℝ V
  let o := o₁.prod o₂
  let f : F → G × UpperHalfSpace E := fun z ↦ (z.fst, e.symm z.snd)
  let z₀ : F := WithLp.toLp 2 (u, y)
  have he_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := bp) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hvel : ∀ v : F, Manifold.tangentSpaceProdEquiv (f z₀) (mfderiv 𝓘(ℝ, F) Iprod f z₀ v) =
      (v.fst, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y v.snd) := fun v ↦ by
    have hfst : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, G) (fun w : F ↦ w.fst) z₀ :=
      (WithLp.fstL 2 ℝ G V).differentiableAt.mdifferentiableAt
    have hsnd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) (fun w : F ↦ w.snd) z₀ :=
      (WithLp.sndL 2 ℝ G V).differentiableAt.mdifferentiableAt
    have hprod := mfderiv_prodMk (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, G)) (I'' := 𝓘(ℝ, V))
      (f := fun w : F ↦ w.fst) (g := fun w : F ↦ e.symm w.snd) (x := z₀) hfst (he_md.comp z₀ hsnd)
    rw [Manifold.tangentSpaceProdEquiv_apply, congrArg (fun L ↦ L v) hprod]
    refine Prod.ext ?_ ?_
    · change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (WithLp.fstL 2 ℝ G V) z₀ v = v.fst
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
    · have hcomp := mfderiv_comp (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (f := fun w : F ↦ w.snd) (g := e.symm) (x := z₀) he_md hsnd
      have hsnd_f : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) (WithLp.sndL 2 ℝ G V) z₀ v = v.snd := by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
      exact (congrArg (fun L ↦ L v) hcomp).trans
        (congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y) hsnd_f)
  have hcoe : (e.symm y : V) = y := by
    change chartAt (WithLp 2 (E × ℝ)) bp (e.symm y) = y; exact e.right_inv hy
  have hypos : 0 < y.snd := by rw [← hcoe, snd_coe]; exact height_pos (e.symm y)
  have hinner_vel (v w : F) :
      inner ℝ (mfderiv 𝓘(ℝ, F) Iprod f z₀ (v : TangentSpace 𝓘(ℝ, F) z₀))
        (mfderiv 𝓘(ℝ, F) Iprod f z₀ (w : TangentSpace 𝓘(ℝ, F) z₀)) =
      inner ℝ v.fst w.fst + inner ℝ v.snd w.snd / y.snd ^ 2 := by
    rw [Manifold.inner_tangentSpace_prod]
    have hv' := hvel v; have hw' := hvel w
    rw [congrArg Prod.fst hv', congrArg Prod.fst hw', congrArg Prod.snd hv', congrArg Prod.snd hw']
    refine congrArg (_ + ·) ?_
    exact (inner_def (e.symm y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y v.snd)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y w.snd)).trans (by
      rw [tangentSpaceCastModel_mfderiv_chartAt_symm bp hy,
        tangentSpaceCastModel_mfderiv_chartAt_symm bp hy, ← snd_coe, hcoe])
  have ho_inl : ∀ i : Fin (Module.finrank ℝ G), o (Sum.inl i) = WithLp.toLp 2 (o₁ i, (0 : V)) :=
    fun i ↦ by change (o₁.prod o₂) (Sum.inl i) = _; rw [OrthonormalBasis.prod_apply]; simp
  have ho_inr : ∀ i : Fin (Module.finrank ℝ V), o (Sum.inr i) = WithLp.toLp 2 ((0 : G), o₂ i) :=
    fun i ↦ by change (o₁.prod o₂) (Sum.inr i) = _; rw [OrthonormalBasis.prod_apply]; simp
  let d_diag : Fin (Module.finrank ℝ G) ⊕ Fin (Module.finrank ℝ V) → ℝ :=
    Sum.elim (fun _ ↦ 1) (fun _ ↦ (y.snd ^ 2)⁻¹)
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) Iprod f z₀ (o.toBasis i)) =
      Matrix.diagonal d_diag := by
    ext i j
    rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis]
    refine (hinner_vel (o i) (o j)).trans ?_
    cases i with
    | inl i1 => cases j with
      | inl j1 =>
        rw [ho_inl i1, ho_inl j1]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left, zero_div, add_zero,
          Matrix.diagonal_apply, Sum.inl.injEq, d_diag, Sum.elim_inl,
          orthonormal_iff_ite.mp o₁.orthonormal i1 j1]
      | inr j2 => simp [ho_inl, ho_inr, d_diag]
    | inr i2 => cases j with
      | inl j1 => simp [ho_inl, ho_inr, d_diag]
      | inr j2 =>
        rw [ho_inr i2, ho_inr j2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left, zero_add,
          Matrix.diagonal_apply, Sum.inr.injEq, d_diag, Sum.elim_inr,
          orthonormal_iff_ite.mp o₂.orthonormal i2 j2]
        split_ifs <;> simp
  have hdimV : Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [d_diag, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    one_pow, one_mul, Fintype.card_fin]
  rw [hdimV, show ((y.snd ^ 2)⁻¹) ^ (Module.finrank ℝ E + 1) =
      ((y.snd ^ (Module.finrank ℝ E + 1))⁻¹) ^ 2 by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm],
    Real.sqrt_sq (inv_nonneg.mpr (pow_nonneg hypos.le _))]

variable [MeasurableSpace E] [BorelSpace E]

private theorem riemannianVolume_prod_box_eq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    [IsContinuousRiemannianBundle G (fun x : G ↦ TangentSpace 𝓘(ℝ, G) x)]
    {U : Set G} (hU : MeasurableSet U) {S : Set E} (hS : MeasurableSet S)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : 1 ≤ Module.finrank ℝ E) :
    riemannianVolume (𝓘(ℝ, G).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (G × UpperHalfSpace E)
        {q : G × UpperHalfSpace E |
          q.1 ∈ U ∧ (q.2 : WithLp 2 (E × ℝ)).fst ∈ S ∧ height q.2 ∈ Set.Icc a b} =
      MeasureTheory.volume U * MeasureTheory.volume S *
        ENNReal.ofReal (((a ^ Module.finrank ℝ E)⁻¹ - (b ^ Module.finrank ℝ E)⁻¹) /
          (Module.finrank ℝ E : ℝ)) := by
  let V := WithLp 2 (E × ℝ)
  let F := WithLp 2 (G × V)
  let bp := basePoint E
  let e := chartAt V bp
  let o := (stdOrthonormalBasis ℝ G).prod (stdOrthonormalBasis ℝ V)
  let A : Set (G × UpperHalfSpace E) :=
    {q | q.1 ∈ U ∧ (q.2 : V).fst ∈ S ∧ height q.2 ∈ Set.Icc a b}
  let sV : Set V := WithLp.toLp 2 '' (S ×ˢ Set.Icc a b)
  let s : Set F := WithLp.toLp 2 '' (U ×ˢ sV)
  let f : F → G × UpperHalfSpace E := fun z ↦ (z.fst, e.symm z.snd)
  have hs_meas : MeasurableSet s :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ G V).symm.toHomeomorph.measurableEmbedding
      |>.measurableSet_image.mpr (hU.prod (measurableSet_toLp_box hS a b))
  have hsV_tgt : sV ⊆ e.target := subset_chartAt_target S ha
  have hf_img : f '' s = A := by
    ext ⟨u, p⟩
    constructor
    · rintro ⟨z, ⟨⟨u', y⟩, ⟨hu', ⟨⟨x, t⟩, ⟨hxS, hht⟩, rfl⟩⟩, rfl⟩, hfz⟩
      have hp : e.symm (WithLp.toLp 2 (x, t)) = p := congrArg Prod.snd hfz
      have hcoe : (p : V) = WithLp.toLp 2 (x, t) := by
        rw [← hp]
        change chartAt (WithLp 2 (E × ℝ)) bp (e.symm (WithLp.toLp 2 (x, t))) = _
        exact e.right_inv (hsV_tgt ⟨(x, t), ⟨hxS, hht⟩, rfl⟩)
      exact ⟨congrArg Prod.fst hfz ▸ hu', by simpa [hcoe] using hxS,
        by simpa [← snd_coe, hcoe] using hht⟩
    · rintro ⟨hu, hpS, hph⟩
      refine ⟨WithLp.toLp 2 (u, (p : V)), ⟨(u, (p : V)), ⟨hu, ⟨((p : V).fst, height p),
        ⟨hpS, hph⟩, (WithLp.ext_iff 2).2 (Prod.ext rfl rfl)⟩⟩, rfl⟩, Prod.ext rfl ?_⟩
      change e.symm (chartAt (WithLp 2 (E × ℝ)) bp p) = p
      exact e.left_inv (by rw [chartAt_source_eq_univ]; trivial)
  have hf_inj : InjOn f s := by
    rintro z₁ ⟨⟨u₁, y₁⟩, ⟨_, hy₁⟩, rfl⟩ z₂ ⟨⟨u₂, y₂⟩, ⟨_, hy₂⟩, rfl⟩ hfz
    have hu : u₁ = u₂ := congrArg Prod.fst hfz
    have hy : y₁ = y₂ := e.symm.injOn (hsV_tgt hy₁) (hsV_tgt hy₂) (congrArg Prod.snd hfz)
    subst hu hy; rfl
  have hf_mdiff : ∀ z ∈ s, MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, G).prod 𝓘(ℝ, V)) f z := by
    rintro z ⟨⟨u, y⟩, ⟨_, hy⟩, rfl⟩
    exact (WithLp.fstL 2 ℝ G V).differentiableAt.mdifferentiableAt.prodMk
      ((((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := bp) (n := ∞)).contMDiffAt
        (e.open_target.mem_nhds (hsV_tgt hy))).mdifferentiableAt (by simp)).comp
        (WithLp.toLp 2 (u, y)) (WithLp.sndL 2 ℝ G V).differentiableAt.mdifferentiableAt)
  have hcov := o.toBasis.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, G).prod 𝓘(ℝ, V)) (M := G × UpperHalfSpace E)
    (WithLp.linearEquiv 2 ℝ (G × V)).finrank_eq hs_meas hf_inj hf_mdiff (fun _ ↦ 1)
  rw [hf_img, o.addHaar_eq_volume] at hcov
  simp only [lintegral_const, Measure.restrict_apply_univ, mul_one, one_mul] at hcov
  rw [hcov, setLIntegral_congr_fun hs_meas
    (g := fun z : F ↦ ENNReal.ofReal ((z.snd.snd ^ (Module.finrank ℝ E + 1))⁻¹)) fun _ hz ↦ by
      rcases hz with ⟨⟨u, y⟩, ⟨_, hy⟩, rfl⟩; dsimp only at hy
      rw [show riemannianJacobian o.toBasis f (WithLp.toLp 2 (u, y)) =
          (y.snd ^ (Module.finrank ℝ E + 1))⁻¹ from
        riemannianJacobian_prod_chartAt_symm bp u (hsV_tgt hy)]; rfl]
  have hmp1 := WithLp.volume_preserving_toLp G V
  have hmeas_F : Measurable (fun z : F ↦
      ENNReal.ofReal ((z.snd.snd ^ (Module.finrank ℝ E + 1))⁻¹)) := by fun_prop
  have htoLp1 : Measurable (WithLp.toLp 2 : G × V → F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ G V).symm.continuous.measurable
  have hpre1 : WithLp.toLp 2 ⁻¹' s = U ×ˢ sV :=
    Set.preimage_image_eq _ (WithLp.equiv 2 (G × V)).symm.injective
  rw [← hmp1.map_eq, setLIntegral_map hs_meas hmeas_F htoLp1, hpre1, Measure.volume_eq_prod]
  change ∫⁻ y in U ×ˢ sV, ENNReal.ofReal ((y.2.snd ^ (Module.finrank ℝ E + 1))⁻¹)
      ∂(MeasureTheory.volume.prod MeasureTheory.volume) = _
  rw [setLIntegral_prod _ (by fun_prop : Measurable fun y : G × V ↦
      ENNReal.ofReal ((y.2.snd ^ (Module.finrank ℝ E + 1))⁻¹)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [setLIntegral_toLp_box hS ha hab hd]; ring

/-- **Exact Riemannian volume of a coordinate box in `ℝ × UpperHalfSpace E`.** -/
theorem riemannianVolume_realProd_box_eq {U : Set ℝ} (hU : MeasurableSet U)
    {S : Set E} (hS : MeasurableSet S) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd : 1 ≤ Module.finrank ℝ E) :
    riemannianVolume (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (E × ℝ))) (ℝ × UpperHalfSpace E)
        {q : ℝ × UpperHalfSpace E |
          q.1 ∈ U ∧ (q.2 : WithLp 2 (E × ℝ)).fst ∈ S ∧ height q.2 ∈ Set.Icc a b} =
      MeasureTheory.volume U * MeasureTheory.volume S *
        ENNReal.ofReal (((a ^ Module.finrank ℝ E)⁻¹ - (b ^ Module.finrank ℝ E)⁻¹) /
          (Module.finrank ℝ E : ℝ)) :=
  riemannianVolume_prod_box_eq hU hS ha hab hd

/-- **Exact Riemannian volume of a coordinate box in
`EuclideanSpace ℝ (Fin r) × UpperHalfSpace E`.** -/
theorem riemannianVolume_euclideanProd_box_eq {r : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin r))} (hU : MeasurableSet U)
    {S : Set E} (hS : MeasurableSet S) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd : 1 ≤ Module.finrank ℝ E) :
    riemannianVolume
        (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, WithLp 2 (E × ℝ)))
        (EuclideanSpace ℝ (Fin r) × UpperHalfSpace E)
        {q : EuclideanSpace ℝ (Fin r) × UpperHalfSpace E |
          q.1 ∈ U ∧ (q.2 : WithLp 2 (E × ℝ)).fst ∈ S ∧ height q.2 ∈ Set.Icc a b} =
      MeasureTheory.volume U * MeasureTheory.volume S *
        ENNReal.ofReal (((a ^ Module.finrank ℝ E)⁻¹ - (b ^ Module.finrank ℝ E)⁻¹) /
          (Module.finrank ℝ E : ℝ)) :=
  riemannianVolume_prod_box_eq hU hS ha hab hd

/-- **Riemannian volume bound for coordinate boxes in `ℝ × UpperHalfSpace (ℝ¹)`.** -/
theorem riemannianVolume_realProd_box_fin1_le
    {u₁ u₂ v₁ v₂ a b : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (ha : 0 < a) (hab : a ≤ b) :
    riemannianVolume
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
        (ℝ × UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
        {q | q.1 ∈ Set.Icc u₁ u₂ ∧
          (q.2 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0 ∈ Set.Icc v₁ v₂ ∧
          height q.2 ∈ Set.Icc a b} ≤
      ENNReal.ofReal ((u₂ - u₁) * (v₂ - v₁) * (a⁻¹ - b⁻¹)) := by
  set S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc v₁ v₂}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hvolS : MeasureTheory.volume S = ENNReal.ofReal (v₂ - v₁) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 1)
    have hpre : S = (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹'
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc v₁ v₂) := by
      ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_one]
    rw [hpre, hmp.measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  have heq := riemannianVolume_realProd_box_eq (E := EuclideanSpace ℝ (Fin 1))
    (U := Set.Icc u₁ u₂) measurableSet_Icc hS_meas ha hab (by simp)
  simp only [finrank_euclideanSpace_fin, pow_one, Nat.cast_one, div_one] at heq
  rw [Real.volume_Icc, hvolS, ← ENNReal.ofReal_mul (sub_nonneg.mpr hu),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))] at heq
  simpa only [S, Set.mem_ofPred_eq] using heq.le

end ProdVolume

end ProdBounds

end Hyperbolic.UpperHalfSpace

end PaperLib
