module

public import PaperLib.Geometry.Convex.MixedVolume.PlanarMixedArea
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Planar Support Bodies and the Area Formula

This module recovers a planar convex body `ConvexBody.ofPlanarSupportFun` from a positive
`2π`-periodic `C²` support function `h` satisfying the strict curvature condition `h + h'' > 0`,
establishes that its inner-product support function at `planarDir φ` equals `h φ`, and proves the
polar-Jacobian planar area formula.

## Main declarations

- `ConvexBody.ofPlanarSupportFun`, `ConvexBody.coe_ofPlanarSupportFun`,
  `ConvexBody.ofPlanarSupportFun_def`, `ConvexBody.mem_ofPlanarSupportFun`: construction of the
  planar convex body `{x | ∀ θ, ⟪x, planarDir θ⟫ ≤ h θ}` from a `C²₊` support function, together
  with carrier-set and membership API.
- `ConvexBody.innerSupportFun_ofPlanarSupportFun_planarDir`: evaluation of the inner-product
  support function of `ConvexBody.ofPlanarSupportFun h ...` at `planarDir φ` recovers `h φ`.
- `ConvexBody.measureReal_ofPlanarSupportFun`: planar area formula
  `volume.real (ofPlanarSupportFun h ...) = (1 / 2) * ∫ θ in 0..2π, (h θ ^ 2 - deriv h θ ^ 2)`.

## References

* Daoji Huang, June Huh, Daniel Soskin, Botong Wang, *Bounded ratios for Lorentzian matrices*,
  arXiv:2510.25030 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace ConvexBody

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def planarTan (θ : ℝ) : E₂ := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

private lemma planarTan_apply_zero (θ : ℝ) : planarTan θ 0 = -Real.sin θ := rfl

private lemma planarTan_apply_one (θ : ℝ) : planarTan θ 1 = Real.cos θ := rfl

private lemma inner_planarDir_planarDir (φ s : ℝ) :
    ⟪planarDir φ, planarDir s⟫ = Real.cos (s - φ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [Real.cos_sub]

private lemma inner_planarTan_planarDir (φ s : ℝ) :
    ⟪planarTan φ, planarDir s⟫ = Real.sin (s - φ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [planarTan_apply_zero, planarTan_apply_one, Real.sin_sub]
  ring

private lemma orthonormal_expand_planarDir (θ : ℝ) (w : E₂) :
    w = ⟪w, planarDir θ⟫ • planarDir θ + ⟪w, planarTan θ⟫ • planarTan θ := by
  have hi1 : ⟪w, planarDir θ⟫ = w 0 * Real.cos θ + w 1 * Real.sin θ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hi2 : ⟪w, planarTan θ⟫ = -w 0 * Real.sin θ + w 1 * Real.cos θ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [planarTan_apply_zero, planarTan_apply_one]; ring
  rw [hi1, hi2]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarDir_apply_zero, planarTan_apply_zero]
    linear_combination w 0 * (Real.cos_sq_add_sin_sq θ).symm
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarDir_apply_one, planarTan_apply_one]
    linear_combination w 1 * (Real.cos_sq_add_sin_sq θ).symm

private lemma exists_int_add_mul_two_pi_mem_Ico (a x : ℝ) :
    ∃ k : ℤ, x + (k : ℝ) * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) := by
  let k : ℤ := -⌊(x - a) / (2 * Real.pi)⌋
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) ≤ (x - a) / (2 * Real.pi) := Int.floor_le _
  have h2 : (x - a) / (2 * Real.pi) < (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi] at h1
  rw [div_lt_iff₀ h2pi] at h2
  refine ⟨k, ⟨?_, ?_⟩⟩ <;> simp only [k, Int.cast_neg] <;> linarith

private lemma periodic_deriv_two_pi {h : ℝ → ℝ} (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (θ : ℝ) : deriv h (θ + 2 * Real.pi) = deriv h θ := by
  have heq : (fun t ↦ h (t + 2 * Real.pi)) = h := funext hper
  rw [← deriv_comp_add_const h (2 * Real.pi) θ, heq]

private def supportPoint (h : ℝ → ℝ) (φ : ℝ) : E₂ :=
  h φ • planarDir φ + deriv h φ • planarTan φ

private lemma supportPoint_zero (h : ℝ → ℝ) (φ : ℝ) :
    supportPoint h φ 0 = h φ * Real.cos φ - deriv h φ * Real.sin φ := by
  simp [supportPoint, planarTan_apply_zero]; ring

private lemma supportPoint_one (h : ℝ → ℝ) (φ : ℝ) :
    supportPoint h φ 1 = h φ * Real.sin φ + deriv h φ * Real.cos φ := by
  simp [supportPoint, planarTan_apply_one]

private lemma hasDerivAt_planarDir (θ : ℝ) : HasDerivAt planarDir (planarTan θ) θ := by
  let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
  let e₁ : E₂ := WithLp.toLp 2 ![0, 1]
  have heq : planarDir = fun t ↦ Real.cos t • e₀ + Real.sin t • e₁ := by
    ext t i; fin_cases i <;> simp [e₀, e₁]
  rw [heq]
  refine (((Real.hasDerivAt_cos θ).smul_const e₀).add
    ((Real.hasDerivAt_sin θ).smul_const e₁)).congr_deriv ?_
  ext i; fin_cases i <;> simp [e₀, e₁, planarTan_apply_zero, planarTan_apply_one]

private lemma hasDerivAt_planarTan (θ : ℝ) : HasDerivAt planarTan (-planarDir θ) θ := by
  let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
  let e₁ : E₂ := WithLp.toLp 2 ![0, 1]
  have heq : planarTan = fun t ↦ (-Real.sin t) • e₀ + Real.cos t • e₁ := by
    ext t i; fin_cases i <;> simp [e₀, e₁, planarTan_apply_zero, planarTan_apply_one]
  rw [heq]
  refine (((Real.hasDerivAt_sin θ).neg.smul_const e₀).add
    ((Real.hasDerivAt_cos θ).smul_const e₁)).congr_deriv ?_
  ext i; fin_cases i <;> simp [e₀, e₁]

private lemma inner_supportPoint_planarDir (h : ℝ → ℝ) (φ s : ℝ) :
    ⟪supportPoint h φ, planarDir s⟫ = h φ * Real.cos (s - φ) + deriv h φ * Real.sin (s - φ) := by
  rw [supportPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_planarDir_planarDir, inner_planarTan_planarDir]

private lemma duhamel_gap_pos {h : ℝ → ℝ} (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hc2 : ContDiff ℝ 2 h) (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) (φ s : ℝ) :
    0 ≤ h s - ⟪supportPoint h φ, planarDir s⟫ ∧
      (⟪supportPoint h φ, planarDir s⟫ = h s ↔ ∃ k : ℤ, s = φ + (k : ℝ) * (2 * Real.pi)) := by
  have hd1 : Differentiable ℝ h := hc2.differentiable (by norm_num)
  have hc1_d : ContDiff ℝ 1 (deriv h) := hc2.deriv' (n := 1)
  have hd2 : Differentiable ℝ (deriv h) := hc1_d.differentiable (by norm_num)
  have hc_d2 : Continuous (deriv (deriv h)) := hc1_d.continuous_deriv le_rfl
  let F : ℝ → ℝ := fun u ↦ h u - (h φ * Real.cos (u - φ) + deriv h φ * Real.sin (u - φ))
  let F' : ℝ → ℝ := fun u ↦ deriv h u - (-h φ * Real.sin (u - φ) + deriv h φ * Real.cos (u - φ))
  have hF_eq : ∀ u, F u = h u - ⟪supportPoint h φ, planarDir u⟫ := fun u ↦ by
    rw [inner_supportPoint_planarDir]
  have hF_deriv : ∀ u, HasDerivAt F (F' u) u := fun u ↦ by
    have hsub : HasDerivAt (fun x ↦ x - φ) 1 u := (hasDerivAt_id u).sub_const φ
    have hcos := hsub.cos.congr_deriv (mul_one (-Real.sin (u - φ)))
    have hsin := hsub.sin.congr_deriv (mul_one (Real.cos (u - φ)))
    exact ((hd1 u).hasDerivAt.sub
      ((hcos.const_mul (h φ)).add (hsin.const_mul (deriv h φ)))).congr_deriv (by simp [F'])
  have hF'_deriv : ∀ u, HasDerivAt F'
      (deriv (deriv h) u + (h φ * Real.cos (u - φ) + deriv h φ * Real.sin (u - φ))) u :=
    fun u ↦ by
      have hsub : HasDerivAt (fun x ↦ x - φ) 1 u := (hasDerivAt_id u).sub_const φ
      have hcos := hsub.cos.congr_deriv (mul_one (-Real.sin (u - φ)))
      have hsin := hsub.sin.congr_deriv (mul_one (Real.cos (u - φ)))
      exact ((hd2 u).hasDerivAt.sub
        ((hsin.const_mul (-h φ)).add (hcos.const_mul (deriv h φ)))).congr_deriv (by ring)
  have hduhamel : ∀ (t u : ℝ),
      HasDerivAt (fun x ↦ F' x * Real.sin (t - x) + F x * Real.cos (t - x))
        ((h u + deriv (deriv h) u) * Real.sin (t - u)) u := fun t u ↦ by
    have hsub : HasDerivAt (fun x ↦ t - x) (-1) u := (hasDerivAt_id u).const_sub t
    exact (((hF'_deriv u).mul hsub.sin).add ((hF_deriv u).mul hsub.cos)).congr_deriv
      (by dsimp [F, F']; ring)
  have hF0 : F φ = 0 := by simp [F]
  have hF'0 : F' φ = 0 := by simp [F']
  have hpos_Icc : ∀ t ∈ Set.Icc (φ - Real.pi) (φ + Real.pi), 0 ≤ F t ∧ (F t = 0 ↔ t = φ) := by
    intro t ht
    rcases lt_trichotomy t φ with hlt | rfl | hgt
    · have hcont : Continuous fun u ↦ (h u + deriv (deriv h) u) * Real.sin (u - t) :=
        (hc2.continuous.add hc_d2).mul
          (Real.continuous_sin.comp (continuous_id.sub continuous_const))
      have hint : ∫ u in t..φ, (h u + deriv (deriv h) u) * Real.sin (t - u) = -F t := by
        simpa [hF0, hF'0] using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ F' x * Real.sin (t - x) + F x * Real.cos (t - x))
          (fun u _ ↦ hduhamel t u)
          (((hc2.continuous.add hc_d2).mul
            (Real.continuous_sin.comp
              (continuous_const.sub continuous_id))).intervalIntegrable t φ)
      have hint_pos : ∫ u in t..φ, (h u + deriv (deriv h) u) * Real.sin (u - t) = F t := by
        have hneg : (fun u ↦ (h u + deriv (deriv h) u) * Real.sin (u - t)) =
            fun u ↦ -((h u + deriv (deriv h) u) * Real.sin (t - u)) := by
          ext u; rw [show u - t = -(t - u) by ring, Real.sin_neg]; ring
        rw [hneg, intervalIntegral.integral_neg, hint, neg_neg]
      have hgt0 : 0 < F t := by
        rw [← hint_pos]
        refine intervalIntegral.integral_pos hlt hcont.continuousOn (fun u hu ↦
          mul_nonneg (hcurv u).le
            (Real.sin_nonneg_of_nonneg_of_le_pi (sub_pos.mpr hu.1).le (by linarith [ht.1, hu.2])))
          ⟨(t + φ) / 2, ⟨by linarith, by linarith⟩,
            mul_pos (hcurv _)
              (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1]))⟩
      exact ⟨hgt0.le, ⟨fun h0 ↦ absurd h0 hgt0.ne', fun h0 ↦ absurd h0 hlt.ne⟩⟩
    · simp [hF0]
    · have hcont : Continuous fun u ↦ (h u + deriv (deriv h) u) * Real.sin (t - u) :=
        (hc2.continuous.add hc_d2).mul
          (Real.continuous_sin.comp (continuous_const.sub continuous_id))
      have hint : ∫ u in φ..t, (h u + deriv (deriv h) u) * Real.sin (t - u) = F t := by
        simpa [hF0, hF'0] using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ F' x * Real.sin (t - x) + F x * Real.cos (t - x))
          (fun u _ ↦ hduhamel t u) (hcont.intervalIntegrable φ t)
      have hgt0 : 0 < F t := by
        rw [← hint]
        refine intervalIntegral.integral_pos hgt hcont.continuousOn (fun u hu ↦
          mul_nonneg (hcurv u).le
            (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.2) (by linarith [ht.2, hu.1])))
          ⟨(φ + t) / 2, ⟨by linarith, by linarith⟩,
            mul_pos (hcurv _)
              (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2]))⟩
      exact ⟨hgt0.le, ⟨fun h0 ↦ absurd h0 hgt0.ne', fun h0 ↦ absurd h0 hgt.ne'⟩⟩
  obtain ⟨k, hk⟩ := exists_int_add_mul_two_pi_mem_Ico (φ - Real.pi) s
  let t := s + (k : ℝ) * (2 * Real.pi)
  have ht_Icc : t ∈ Set.Icc (φ - Real.pi) (φ + Real.pi) :=
    ⟨hk.1, hk.2.le.trans_eq (by ring)⟩
  have hFt : F t = F s := by
    have hp : Function.Periodic F (2 * Real.pi) := fun u ↦ by
      rw [hF_eq, hF_eq, hper u, planarDir_add_two_pi u]
    simpa [t, mul_comm] using hp.int_mul k s
  have hpos_t := hpos_Icc t ht_Icc
  rw [hFt, hF_eq] at hpos_t
  refine ⟨hpos_t.1, ?_⟩
  simp only [sub_eq_zero] at hpos_t
  constructor
  · intro heq
    have hteq : t = φ := hpos_t.2.mp heq.symm
    refine ⟨-k, ?_⟩; simp only [t] at hteq; push_cast; linarith
  · rintro ⟨m, rfl⟩
    have hp : Function.Periodic F (2 * Real.pi) := fun u ↦ by
      rw [hF_eq, hF_eq, hper u, planarDir_add_two_pi u]
    have hF_m : F (φ + (m : ℝ) * (2 * Real.pi)) = F φ := by
      simpa [mul_comm] using hp.int_mul m φ
    rw [hF_eq] at hF_m
    linarith [hF_m, hF0]

private lemma ofPlanarSupportFun_props (h : ℝ → ℝ) (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hc2 : ContDiff ℝ 2 h) (hpos : ∀ θ, 0 < h θ) (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) :
    Convex ℝ {x : E₂ | ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ} ∧
      IsCompact {x : E₂ | ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ} ∧
      {x : E₂ | ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ}.Nonempty := by
  let S : Set E₂ := {x | ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ}
  have hS_eq : S = ⋂ θ : ℝ, {x : E₂ | ⟪x, planarDir θ⟫ ≤ h θ} := by ext x; simp [S]
  have hconv : Convex ℝ S := by
    rw [hS_eq]
    refine convex_iInter fun θ x hx y hy a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [hpos θ]
  have hcl : IsClosed S := by
    rw [hS_eq]
    exact isClosed_iInter fun θ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  obtain ⟨y, _, hy_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr (by positivity)⟩ hc2.continuous.continuousOn
  let M : ℝ := max (h y) 1
  have hM : ∀ θ : ℝ, h θ ≤ M := fun θ ↦ by
    obtain ⟨k, hk⟩ := exists_int_add_mul_two_pi_mem_Ico 0 θ
    have hper_k : h (θ + (k : ℝ) * (2 * Real.pi)) = h θ := by
      have hp : Function.Periodic h (2 * Real.pi) := hper
      simpa [mul_comm] using hp.int_mul k θ
    rw [← hper_k]
    exact (hy_max ⟨hk.1, hk.2.le.trans_eq (zero_add _)⟩).trans (le_max_left _ _)
  have hsub : S ⊆ Metric.closedBall (0 : E₂) M := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨θ, hθ⟩ := exists_planarDir_of_norm_eq_one (u := ‖x‖⁻¹ • x)
        (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne'])
      have h1 : ⟪x, planarDir θ⟫ = ‖x‖ := by
        rw [hθ, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hxn.ne', one_mul]
      exact h1 ▸ (hx θ).trans (hM θ)
  exact ⟨hconv,
    Metric.isCompact_of_isClosed_isBounded hcl (Metric.isBounded_closedBall.subset hsub),
    ⟨supportPoint h 0, fun s ↦ by linarith [(duhamel_gap_pos hper hc2 hcurv 0 s).1]⟩⟩

/-- Recover the planar convex body `K_h = {x | ∀ θ, ⟪x, planarDir θ⟫ ≤ h θ}` from a
`2π`-periodic `C²` positive support function `h` with strictly positive curvature `h + h'' > 0`. -/
def ofPlanarSupportFun (h : ℝ → ℝ) (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hc2 : ContDiff ℝ 2 h) (hpos : ∀ θ, 0 < h θ)
    (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) : ConvexBody E₂ where
  carrier := {x : E₂ | ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ}
  convex' := (ofPlanarSupportFun_props h hper hc2 hpos hcurv).1
  isCompact' := (ofPlanarSupportFun_props h hper hc2 hpos hcurv).2.1
  nonempty' := (ofPlanarSupportFun_props h hper hc2 hpos hcurv).2.2

/-- Underlying carrier set of `ConvexBody.ofPlanarSupportFun`. -/
@[simp]
theorem coe_ofPlanarSupportFun (h : ℝ → ℝ) (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hc2 : ContDiff ℝ 2 h) (hpos : ∀ θ, 0 < h θ)
    (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) :
    (ofPlanarSupportFun h hper hc2 hpos hcurv : Set E₂) =
      {x : E₂ | ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ} :=
  (rfl)

/-- Definitional unfolding of `ConvexBody.ofPlanarSupportFun`. -/
theorem ofPlanarSupportFun_def (h : ℝ → ℝ) (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hc2 : ContDiff ℝ 2 h) (hpos : ∀ θ, 0 < h θ)
    (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) :
    ofPlanarSupportFun h hper hc2 hpos hcurv =
      ⟨{x : E₂ | ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ},
        (coe_ofPlanarSupportFun h hper hc2 hpos hcurv ▸
          (ofPlanarSupportFun h hper hc2 hpos hcurv).convex),
        (coe_ofPlanarSupportFun h hper hc2 hpos hcurv ▸
          (ofPlanarSupportFun h hper hc2 hpos hcurv).isCompact),
        (coe_ofPlanarSupportFun h hper hc2 hpos hcurv ▸
          (ofPlanarSupportFun h hper hc2 hpos hcurv).nonempty)⟩ :=
  ConvexBody.ext (coe_ofPlanarSupportFun h hper hc2 hpos hcurv)

/-- Membership criterion for `ConvexBody.ofPlanarSupportFun`. -/
theorem mem_ofPlanarSupportFun {h : ℝ → ℝ} {hper : ∀ θ, h (θ + 2 * Real.pi) = h θ}
    {hc2 : ContDiff ℝ 2 h} {hpos : ∀ θ, 0 < h θ}
    {hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ} {x : E₂} :
    x ∈ ofPlanarSupportFun h hper hc2 hpos hcurv ↔ ∀ θ : ℝ, ⟪x, planarDir θ⟫ ≤ h θ := by
  rw [← SetLike.mem_coe, coe_ofPlanarSupportFun]; rfl

private lemma mem_ofPlanarSupportFun_supportPoint (h : ℝ → ℝ)
    (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ) (hc2 : ContDiff ℝ 2 h) (hpos : ∀ θ, 0 < h θ)
    (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) (φ : ℝ) :
    supportPoint h φ ∈ ofPlanarSupportFun h hper hc2 hpos hcurv :=
  mem_ofPlanarSupportFun.mpr fun s ↦ by linarith [(duhamel_gap_pos hper hc2 hcurv φ s).1]

/-- Evaluating the inner support function of `ofPlanarSupportFun h ...` at `planarDir φ` recovers
`h φ`. -/
theorem innerSupportFun_ofPlanarSupportFun_planarDir (h : ℝ → ℝ)
    (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ) (hc2 : ContDiff ℝ 2 h) (hpos : ∀ θ, 0 < h θ)
    (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) (φ : ℝ) :
    (ofPlanarSupportFun h hper hc2 hpos hcurv).innerSupportFun (planarDir φ) = h φ := by
  refine le_antisymm (innerSupportFun_le_iff.mpr fun x hx ↦ (mem_ofPlanarSupportFun.mp hx) φ) ?_
  have hval : ⟪supportPoint h φ, planarDir φ⟫ = h φ := by
    rw [inner_supportPoint_planarDir, sub_self, Real.cos_zero, Real.sin_zero]; ring
  exact hval ▸ (ofPlanarSupportFun h hper hc2 hpos hcurv).inner_le_innerSupportFun
    (planarDir φ) (mem_ofPlanarSupportFun_supportPoint h hper hc2 hpos hcurv φ)

private lemma eq_supportPoint_of_mem_of_inner_eq {h : ℝ → ℝ}
    {hper : ∀ θ, h (θ + 2 * Real.pi) = h θ} {hc2 : ContDiff ℝ 2 h} {hpos : ∀ θ, 0 < h θ}
    {hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ} {y : E₂} {θ : ℝ}
    (hy : y ∈ ofPlanarSupportFun h hper hc2 hpos hcurv) (hyeq : ⟪y, planarDir θ⟫ = h θ) :
    y = supportPoint h θ := by
  let g : ℝ → ℝ := fun s ↦ h s - ⟪y, planarDir s⟫
  have hmin : IsLocalMin g θ :=
    Filter.Eventually.of_forall fun s ↦ by
      dsimp [g]; linarith [hyeq, (mem_ofPlanarSupportFun.mp hy) s]
  have hinner : HasDerivAt (fun s ↦ ⟪y, planarDir s⟫) ⟪y, planarTan θ⟫ θ := by
    have heq : (fun s ↦ ⟪y, planarDir s⟫) = fun s ↦ y 0 * Real.cos s + y 1 * Real.sin s := by
      ext s; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
    rw [heq]
    refine (((Real.hasDerivAt_cos θ).const_mul (y 0)).add
      ((Real.hasDerivAt_sin θ).const_mul (y 1))).congr_deriv ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [planarTan_apply_zero, planarTan_apply_one]; ring
  have hd : HasDerivAt g (deriv h θ - ⟪y, planarTan θ⟫) θ :=
    (hc2.differentiable (by norm_num) θ).hasDerivAt.sub hinner
  have htan : ⟪y, planarTan θ⟫ = deriv h θ := by
    have h0 := hmin.hasDerivAt_eq_zero hd
    rw [sub_eq_zero] at h0
    exact h0.symm
  calc y = ⟪y, planarDir θ⟫ • planarDir θ + ⟪y, planarTan θ⟫ • planarTan θ :=
        orthonormal_expand_planarDir θ y
    _ = supportPoint h θ := by rw [hyeq, htan]; rfl

/-- Planar area formula for `C²_+` support bodies:
`volume.real (ofPlanarSupportFun h ...) = (1 / 2) * ∫ θ in 0..2π, (h θ ^ 2 - deriv h θ ^ 2)`. -/
theorem measureReal_ofPlanarSupportFun (h : ℝ → ℝ) (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hc2 : ContDiff ℝ 2 h) (hpos : ∀ θ, 0 < h θ)
    (hcurv : ∀ θ, 0 < h θ + deriv (deriv h) θ) :
    volume.real ((ofPlanarSupportFun h hper hc2 hpos hcurv : ConvexBody E₂) : Set E₂) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ ^ 2 - deriv h θ ^ 2) := by
  let K := ofPlanarSupportFun h hper hc2 hpos hcurv
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)
  let Φ : ℝ × ℝ → E₂ := fun p ↦ p.1 • supportPoint h p.2
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hΦ_inj : Set.InjOn Φ S := by
    rintro ⟨r₁, θ₁⟩ h1 ⟨r₂, θ₂⟩ h2 heq
    have haux : ∀ (a b α β : ℝ), 0 < a → a ≤ b →
        a • supportPoint h α = b • supportPoint h β →
        α ∈ Set.Ioo 0 (2 * Real.pi) → β ∈ Set.Ioo 0 (2 * Real.pi) → a = b ∧ α = β := by
      intro a b α β ha hab hsmul hα hβ
      have hγ : supportPoint h α = (b / a) • supportPoint h β := by
        simpa [smul_smul, inv_mul_cancel₀ ha.ne', div_eq_inv_mul] using
          congrArg (a⁻¹ • ·) hsmul
      have hle : (b / a) * h β ≤ h β := by
        have h1' := (mem_ofPlanarSupportFun.mp
          (mem_ofPlanarSupportFun_supportPoint h hper hc2 hpos hcurv α)) β
        have hval : ⟪supportPoint h α, planarDir β⟫ = (b / a) * h β := by
          rw [hγ, real_inner_smul_left, inner_supportPoint_planarDir, sub_self, Real.cos_zero,
            Real.sin_zero]; ring
        linarith
      have heq_ab : a = b :=
        le_antisymm hab ((div_le_one ha).mp ((mul_le_iff_le_one_left (hpos β)).mp hle))
      subst heq_ab; rw [div_self ha.ne', one_smul] at hγ
      obtain ⟨k, hk⟩ := (duhamel_gap_pos hper hc2 hcurv α β).2.mp (by
        rw [hγ, inner_supportPoint_planarDir, sub_self, Real.cos_zero, Real.sin_zero]; ring)
      have hk0 : k = 0 := by
        by_contra hk0
        rcases lt_or_gt_of_ne hk0 with hkl | hkg
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkl
          nlinarith [hα.1, hα.2, hβ.1, hβ.2, Real.pi_pos]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hkg
          nlinarith [hα.1, hα.2, hβ.1, hβ.2, Real.pi_pos]
      simp [hk, hk0]
    rcases le_total r₁ r₂ with hle | hle
    · obtain ⟨hr, hθ⟩ := haux r₁ r₂ θ₁ θ₂ h1.1.1 hle heq h1.2 h2.2; exact Prod.ext hr hθ
    · obtain ⟨hr, hθ⟩ := haux r₂ r₁ θ₂ θ₁ h2.1.1 hle heq.symm h2.2 h1.2
      exact Prod.ext hr.symm hθ.symm
  have hΦ_sub : Φ '' S ⊆ (K : Set E₂) := by
    rintro _ ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, _⟩, rfl⟩
    have h0K : (0 : E₂) ∈ K := mem_ofPlanarSupportFun.mpr fun s ↦ by simpa using (hpos s).le
    simpa [Φ, smul_zero, zero_add] using K.convex h0K
      (mem_ofPlanarSupportFun_supportPoint h hper hc2 hpos hcurv θ)
      (sub_nonneg.mpr hr1.le) hr0.le (sub_add_cancel 1 r)
  have h0int : (0 : E₂) ∈ interior (K : Set E₂) := by
    obtain ⟨θ₀, _, hθ₀_min⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
      ⟨0, left_mem_Icc.mpr (by positivity)⟩ hc2.continuous.continuousOn
    have hball_sub : Metric.closedBall (0 : E₂) (h θ₀) ⊆ (K : Set E₂) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [SetLike.mem_coe, mem_ofPlanarSupportFun]
      intro s
      obtain ⟨k, hk⟩ := exists_int_add_mul_two_pi_mem_Ico 0 s
      have hs_eq : h s = h (s + (k : ℝ) * (2 * Real.pi)) := by
        have hp : Function.Periodic h (2 * Real.pi) := hper
        simpa [mul_comm] using (hp.int_mul k s).symm
      calc ⟪x, planarDir s⟫ ≤ ‖x‖ * ‖planarDir s‖ := real_inner_le_norm x (planarDir s)
        _ = ‖x‖ := by rw [norm_planarDir, mul_one]
        _ ≤ h θ₀ := hx
        _ ≤ h s := hs_eq ▸ hθ₀_min ⟨hk.1, hk.2.le.trans_eq (zero_add _)⟩
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (hpos θ₀)) hball_sub)
  have hsub_null : (K : Set E₂) \ Φ '' S ⊆
      frontier (K : Set E₂) ∪ ((ℝ ∙ supportPoint h 0) : Set E₂) := by
    intro x ⟨hxK, hxS⟩
    by_cases hx_front : x ∈ frontier (K : Set E₂)
    · exact Or.inl hx_front
    · right
      have hx_int : x ∈ interior (K : Set E₂) := by
        by_contra hx_nint
        exact hx_front ⟨by rw [K.isClosed.closure_eq]; exact hxK, hx_nint⟩
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      · have hg_lt : gauge (K : Set E₂) x < 1 :=
          (gauge_lt_one_iff_mem_interior K.convex
            (mem_interior_iff_mem_nhds.mp h0int)).mpr hx_int
        have hg_pos : 0 < gauge (K : Set E₂) x := by
          obtain ⟨M, hM_pos, hM⟩ := K.isBounded.exists_pos_norm_le
          by_contra hg0
          have hg_eq0 : gauge (K : Set E₂) x = 0 :=
            le_antisymm (not_lt.mp hg0) (gauge_nonneg (s := (K : Set E₂)) x)
          let t : ℝ := 2 * M / ‖x‖
          have ht_pos : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hx0)
          have hgt : gauge (K : Set E₂) (t • x) < 1 := by
            rw [gauge_smul_of_nonneg ht_pos.le, smul_eq_mul, hg_eq0, mul_zero]
            exact zero_lt_one
          have htx_K : t • x ∈ (K : Set E₂) := setOfPred_gauge_lt_one_subset_self K.convex
            (interior_subset h0int)
            (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0int)) hgt
          have hnorm_tx : ‖t • x‖ = 2 * M := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le, show t = 2 * M / ‖x‖ from rfl,
              div_mul_cancel₀ _ (norm_pos_iff.mpr hx0).ne']
          linarith [hM (t • x) htx_K]
        let r : ℝ := gauge (K : Set E₂) x
        let y : E₂ := r⁻¹ • x
        have hy_gauge : gauge (K : Set E₂) y = 1 := by
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul,
            inv_mul_cancel₀ hg_pos.ne']
        have hy_K : y ∈ K := by
          change y ∈ (K : Set E₂); rw [← K.isClosed.closure_eq]
          exact (gauge_le_one_iff_mem_closure K.convex
            (mem_interior_iff_mem_nhds.mp h0int)).mp hy_gauge.le
        have hy_not_int : y ∉ interior (K : Set E₂) := by
          rw [← gauge_lt_one_iff_mem_interior K.convex (mem_interior_iff_mem_nhds.mp h0int),
            hy_gauge]
          exact lt_irrefl 1
        obtain ⟨f, hfy⟩ :=
          geometric_hahn_banach_open_point K.convex.interior isOpen_interior hy_not_int
        let v : E₂ := (InnerProductSpace.toDual ℝ E₂).symm f
        have hv0 : v ≠ 0 := fun hv ↦ by
          have hf0 : f = 0 := by simpa [v] using congrArg (InnerProductSpace.toDual ℝ E₂) hv
          have := hfy 0 h0int; simp [hf0] at this
        have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        obtain ⟨φ, hφ⟩ := exists_planarDir_of_norm_eq_one (u := ‖v‖⁻¹ • v)
          (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le),
            inv_mul_cancel₀ hv_norm.ne'])
        obtain ⟨k, hk⟩ := exists_int_add_mul_two_pi_mem_Ico 0 φ
        let θ : ℝ := φ + (k : ℝ) * (2 * Real.pi)
        have hθ_dir : planarDir θ = ‖v‖⁻¹ • v := by
          have hp : Function.Periodic planarDir (2 * Real.pi) := planarDir_add_two_pi
          have hper_k : planarDir (φ + (k : ℝ) * (2 * Real.pi)) = planarDir φ := by
            simpa [mul_comm] using hp.int_mul k φ
          rw [← hφ, ← hper_k]
        have hle_y : ∀ z ∈ K, ⟪z, planarDir θ⟫ ≤ ⟪y, planarDir θ⟫ := fun z hz ↦ by
          have hcl : (K : Set E₂) = closure (interior (K : Set E₂)) :=
            (K.isClosed.closure_eq.symm).trans
              (K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0int⟩).symm
          have hfz : f z ≤ f y := closure_minimal (fun w hw ↦ (hfy w hw).le)
            (isClosed_le f.continuous continuous_const) (hcl ▸ (hz : z ∈ (K : Set E₂)))
          have hfz' : ⟪z, v⟫ ≤ ⟪y, v⟫ := by
            calc ⟪z, v⟫ = f z := by
                  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
              _ ≤ f y := hfz
              _ = ⟪y, v⟫ := by
                  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply.symm
          rw [hθ_dir, real_inner_smul_right, real_inner_smul_right]
          exact mul_le_mul_of_nonneg_left hfz' (inv_nonneg.mpr hv_norm.le)
        have hy_eq : ⟪y, planarDir θ⟫ = h θ := by
          refine le_antisymm ((mem_ofPlanarSupportFun.mp hy_K) θ) ?_
          have h1 := hle_y (supportPoint h θ)
            (mem_ofPlanarSupportFun_supportPoint h hper hc2 hpos hcurv θ)
          have h2 : ⟪supportPoint h θ, planarDir θ⟫ = h θ := by
            rw [inner_supportPoint_planarDir, sub_self, Real.cos_zero, Real.sin_zero]; ring
          linarith
        have hx_eq : x = r • supportPoint h θ := by
          rw [← eq_supportPoint_of_mem_of_inner_eq hy_K hy_eq, smul_smul,
            mul_inv_cancel₀ hg_pos.ne', one_smul]
        have hθ0 : θ = 0 := by
          rcases hk.1.eq_or_lt with h0θ | hlt0
          · exact h0θ.symm
          · exact absurd
              ⟨(r, θ), ⟨⟨hg_pos, hg_lt⟩, hlt0, by simpa using hk.2⟩, hx_eq.symm⟩ hxS
        rw [hx_eq, hθ0]; exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  have hae : Φ '' S =ᵐ[volume] (K : Set E₂) := by
    refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hΦ_sub, measure_empty], ?_⟩
    have hnull1 : volume (frontier (K : Set E₂)) = 0 := K.convex.addHaar_frontier volume
    have hnull2 : volume ((ℝ ∙ supportPoint h 0 : Submodule ℝ E₂) : Set E₂) = 0 := by
      refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
      have hlt : Module.finrank ℝ (ℝ ∙ supportPoint h 0) ≤ 1 := by
        simpa using finrank_span_le_card ({supportPoint h 0} : Set E₂)
      have hdim : Module.finrank ℝ E₂ = 2 := finrank_euclideanSpace_fin
      rw [htop, finrank_top, hdim] at hlt; omega
    exact measure_mono_null hsub_null (measure_union_null hnull1 hnull2)
  let eME : (ℝ × ℝ) ≃ᵐ E₂ :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have mp_e : MeasurePreserving eME volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  let S_E2 : Set E₂ := eME '' S
  have hS_E2_meas : MeasurableSet S_E2 := eME.measurableEmbedding.measurableSet_image.mpr hS_meas
  let F : E₂ → E₂ := fun q ↦ q 0 • supportPoint h (q 1)
  have hF_comp : ∀ p : ℝ × ℝ, F (eME p) = Φ p := fun p ↦ by simp [F, Φ, eME]
  have hF_img : F '' S_E2 = Φ '' S := by
    rw [← Set.image_comp]; exact Set.image_congr fun p _ ↦ hF_comp p
  have hF_inj : Set.InjOn F S_E2 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
    rw [hF_comp, hF_comp] at heq
    exact congrArg eME (hΦ_inj hp hq heq)
  have hd1 : Differentiable ℝ h := hc2.differentiable (by norm_num)
  have hc1_d : ContDiff ℝ 1 (deriv h) := hc2.deriv' (n := 1)
  have hd2 : Differentiable ℝ (deriv h) := hc1_d.differentiable (by norm_num)
  have hc_d2 : Continuous (deriv (deriv h)) := hc1_d.continuous_deriv le_rfl
  let spDeriv : ℝ → E₂ := fun θ ↦ (h θ + deriv (deriv h) θ) • planarTan θ
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt (supportPoint h) (spDeriv θ) θ := fun θ ↦ by
    have hsp : supportPoint h = fun t ↦ h t • planarDir t + deriv h t • planarTan t :=
      funext fun _ ↦ rfl
    rw [hsp]
    refine (((hd1 θ).hasDerivAt.smul (hasDerivAt_planarDir θ)).add
      ((hd2 θ).hasDerivAt.smul (hasDerivAt_planarTan θ))).congr_deriv ?_
    ext i; fin_cases i <;>
      simp [spDeriv, planarTan_apply_zero, planarTan_apply_one] <;> ring
  let p₀ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hp₀ : ∀ q : E₂, p₀ q = q 0 := fun q ↦ PiLp.proj_apply 2 (fun _ : Fin 2 ↦ ℝ) 0 q
  have hp₁ : ∀ q : E₂, p₁ q = q 1 := fun q ↦ PiLp.proj_apply 2 (fun _ : Fin 2 ↦ ℝ) 1 q
  let F' : E₂ → E₂ →L[ℝ] E₂ := fun q ↦
    p₀.smulRight (supportPoint h (q 1)) + p₁.smulRight (q 0 • spDeriv (q 1))
  have hF_deriv : ∀ q : E₂, HasFDerivAt F (F' q) q := fun q ↦ by
    have hd_sp : HasFDerivAt (fun x : E₂ ↦ supportPoint h (x 1))
        (p₁.smulRight (spDeriv (q 1))) q := by
      have hcomp : HasFDerivAt (supportPoint h ∘ p₁) (p₁.smulRight (spDeriv (q 1))) q :=
        ((hγ_deriv (p₁ q)).hasFDerivAt.comp q p₁.hasFDerivAt).congr_fderiv (by
          ext v i
          simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hp₁])
      simpa only [Function.comp_def, hp₁] using hcomp
    have hsmul := p₀.hasFDerivAt.smul hd_sp
    have hFeq : (⇑p₀ • fun x : E₂ ↦ supportPoint h (x 1)) = F := by
      ext x i; simp [F, hp₀]
    rw [hFeq] at hsmul
    exact hsmul.congr_fderiv (by
      ext v i
      simp only [F', add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        hp₀, hp₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring)
  have hF'_det :
      ∀ q : E₂, (F' q).det = q 0 * h (q 1) * (h (q 1) + deriv (deriv h) (q 1)) := by
    intro q
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    change LinearMap.det (F' q : E₂ →ₗ[ℝ] E₂) = _
    rw [← LinearMap.det_toMatrix b (F' q : E₂ →ₗ[ℝ] E₂), Matrix.det_fin_two]
    have hm : ∀ i j : Fin 2, LinearMap.toMatrix b b (F' q : E₂ →ₗ[ℝ] E₂) i j =
        (F' q (b j)) i := fun i j ↦ by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]; rfl
    have hpb : ∀ i j : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) (b j) =
        if i = j then 1 else 0 := fun i j ↦ by
      rw [PiLp.proj_apply, ← EuclideanSpace.basisFun_repr,
        ← OrthonormalBasis.coe_toBasis_repr_apply, Basis.repr_self, Finsupp.single_apply]
    have hp00 : p₀ (b 0) = 1 := by simpa [p₀] using hpb 0 0
    have hp01 : p₀ (b 1) = 0 := by simpa [p₀] using hpb 0 1
    have hp10 : p₁ (b 0) = 0 := by simpa [p₁] using hpb 1 0
    have hp11 : p₁ (b 1) = 1 := by simpa [p₁] using hpb 1 1
    rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0]
    simp only [F', add_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hp00, hp01, hp10, hp11,
      one_mul, zero_mul, add_zero, zero_add,
      supportPoint_zero, supportPoint_one, spDeriv, planarTan_apply_zero, planarTan_apply_one]
    have hcs := Real.cos_sq_add_sin_sq (q 1)
    linear_combination q 0 * h (q 1) * (h (q 1) + deriv (deriv h) (q 1)) * hcs
  have hjac : volume.real (K : Set E₂) =
      ∫ q in S_E2, q 0 * h (q 1) * (h (q 1) + deriv (deriv h) (q 1)) := by
    have hvol : volume.real (K : Set E₂) = volume.real (F '' S_E2) := by
      rw [measureReal_def, ← measure_congr hae, ← hF_img, ← measureReal_def]
    have hconst : volume.real (F '' S_E2) = ∫ _ in F '' S_E2, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [hvol, hconst,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hS_E2_meas
        (fun q _ ↦ (hF_deriv q).hasFDerivWithinAt) hF_inj (fun _ ↦ (1 : ℝ))]
    refine setIntegral_congr_fun hS_E2_meas fun q hq ↦ ?_
    obtain ⟨p, hp, rfl⟩ := hq
    have hq0 : 0 < (eME p) 0 := hp.1.1
    simp only [smul_eq_mul, mul_one, hF'_det]
    rw [abs_of_pos (mul_pos (mul_pos hq0 (hpos _)) (hcurv _))]
  have hpull : ∫ q in S_E2, q 0 * h (q 1) * (h (q 1) + deriv (deriv h) (q 1)) =
      ∫ p in S, p.1 * (h p.2 * (h p.2 + deriv (deriv h) p.2)) := by
    rw [mp_e.setIntegral_image_emb eME.measurableEmbedding
      (fun q ↦ q 0 * h (q 1) * (h (q 1) + deriv (deriv h) (q 1))) S]
    refine setIntegral_congr_fun hS_meas fun p _ ↦ ?_
    simp [eME, mul_assoc]
  have hfub : ∫ p in S, p.1 * (h p.2 * (h p.2 + deriv (deriv h) p.2)) =
      (∫ r in Set.Ioo (0 : ℝ) 1, r) *
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), h θ * (h θ + deriv (deriv h) θ)) := by
    change ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        p.1 * (h p.2 * (h p.2 + deriv (deriv h) p.2)) ∂(volume.prod volume) = _
    exact MeasureTheory.setIntegral_prod_mul (fun r ↦ r) (fun θ ↦ h θ * (h θ +
      deriv (deriv h) θ)) _ _
  have hr_int : ∫ r in Set.Ioo (0 : ℝ) 1, r = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have hθ_int : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), h θ * (h θ + deriv (deriv h) θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ ^ 2 - deriv h θ ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
    have hsplit : (fun θ : ℝ ↦ h θ * (h θ + deriv (deriv h) θ)) =
        fun θ ↦ h θ ^ 2 + h θ * deriv (deriv h) θ := by ext θ; ring
    have hi1 : IntervalIntegrable (fun θ ↦ h θ ^ 2) volume 0 (2 * Real.pi) :=
      (hc2.continuous.pow 2).intervalIntegrable 0 _
    have hi2 : IntervalIntegrable (fun θ ↦ h θ * deriv (deriv h) θ) volume 0 (2 * Real.pi) :=
      (hc2.continuous.mul hc_d2).intervalIntegrable 0 _
    have hi3 : IntervalIntegrable (fun θ ↦ deriv h θ ^ 2) volume 0 (2 * Real.pi) :=
      (hc1_d.continuous.pow 2).intervalIntegrable 0 _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 2 * Real.pi) (u := h) (v := deriv h) (u' := deriv h)
      (v' := deriv (deriv h)) (fun x _ ↦ (hd1 x).hasDerivAt) (fun x _ ↦ (hd2 x).hasDerivAt)
      (hc1_d.continuous.intervalIntegrable 0 _) (hc_d2.intervalIntegrable 0 _)
    have hbdry : h (2 * Real.pi) * deriv h (2 * Real.pi) - h 0 * deriv h 0 = 0 := by
      have h0 := hper 0; have hd0 := periodic_deriv_two_pi hper 0
      rw [zero_add] at h0 hd0; rw [h0, hd0, sub_self]
    rw [hbdry, zero_sub] at hibp
    have hsq_eq : (fun θ ↦ deriv h θ * deriv h θ) = fun θ ↦ deriv h θ ^ 2 := by ext θ; ring
    rw [hsplit, intervalIntegral.integral_add hi1 hi2, hibp, hsq_eq, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hi1 hi3]
  rw [hjac, hpull, hfub, hr_int, hθ_int]

end ConvexBody
