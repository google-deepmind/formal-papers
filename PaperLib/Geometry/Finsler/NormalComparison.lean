module

public import PaperLib.Geometry.Finsler.Duality
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inverse Legendre Map, Normal Comparison, and All-Normal Volume Rigidity

Inverse Legendre map $\mathcal{L}_F^{-1}$ for Minkowski norms, envelope differentiability
$D(\tfrac{1}{2}(F^*)^2)_\xi = \langle \mathcal{L}_F^{-1}(\xi), \cdot \rangle$, pointwise
conormal, normal, contracted hypersurface volume, and flux comparisons for generalized
$(\alpha, \beta)$-metrics, and all-normal induced-volume rigidity for Busemann--Hausdorff and
Holmes--Thompson volume forms.

## Main declarations

- **Inverse Legendre map & envelope derivative**: `legendreInv`, `legendreInv_def`,
  `legendreInv_zero`, `IsMinkowskiNorm.legendreMap_zero`, `IsMinkowskiNorm.legendreMap_ne_zero`,
  `IsMinkowskiNorm.legendreMap_pos_smul`, `IsMinkowskiNorm.legendreInv_ne_zero`,
  `IsMinkowskiNorm.legendreMap_legendreInv`, `IsMinkowskiNorm.legendreInv_legendreMap`,
  `IsMinkowskiNorm.legendreInv_eq_iff`, `IsMinkowskiNorm.apply_legendreInv_eq_dualNorm`,
  `IsMinkowskiNorm.inner_legendreInv_self`, `IsMinkowskiNorm.legendreInv_pos_smul`,
  `IsMinkowskiNorm.continuousAt_legendreInv`, `IsMinkowskiNorm.hasFDerivAt_halfSq_dualNorm`,
  `IsMinkowskiNorm.hasFDerivAt_dualNorm`, `IsMinkowskiNorm.gradient_dualNorm`.
- **Pointwise normal, volume & flux comparison**: `abs_inner_inv_mulVec_sq_le`,
  `conormal_comparison`, `normal_comparison`, `induced_volume_contraction_of_mem_span`,
  `induced_volume_contraction`, `induced_volume_contraction_genAlphaBeta`, `flux_comparison`.
- **All-normal induced-volume rigidity**: `isMinkowskiNorm_eq_riemannianNorm_of_dualNorm_eq`,
  `all_normal_rigidity_busemannHausdorff`, `all_normal_rigidity_holmesThompson`,
  `all_normal_rigidity_exact_busemannHausdorff`, `all_normal_rigidity_exact_holmesThompson`.
- **Non-vacuity witnesses**: `legendreInv_riemannianNorm_one`,
  `all_normal_rigidity_busemannHausdorff_euclidean_witness`.

## References

* Yali Chen, *Hypersurface and Foliation Isoparametric Transfer for Generalized
  $(α,β)$-Metrics*, arXiv:2610.40128 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

/-! ### 1. Inverse Legendre Map and Dual-Norm Envelope Derivative -/

section LegendreInverse

variable {n : ℕ}

/-- The **inverse Legendre map** `ℒ_F⁻¹ : ℝⁿ → ℝⁿ` for a Minkowski norm `F`, sending `0 ↦ 0` and
every `ξ ≠ 0` to the unique `y ≠ 0` with `legendreMap F y = ξ`. -/
noncomputable def legendreInv (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  by
    classical
    exact if ξ = 0 then 0
      else if hex : ∃ y ≠ 0, legendreMap F y = ξ then Classical.choose hex else 0

theorem legendreInv_def (F : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv F ξ =
      (by
        classical
        exact if ξ = 0 then 0
          else if hex : ∃ y ≠ 0, legendreMap F y = ξ then Classical.choose hex else 0) := rfl

@[simp] theorem legendreInv_zero (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    legendreInv F 0 = 0 := by simp [legendreInv_def]

private lemma hasFDerivAt_halfSq_zero_of_bound {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 < C)
    (hfb : ∀ x, f x ≤ C * ‖x‖) :
    HasFDerivAt (halfSq f) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  have hK : 0 < (1 / 2 : ℝ) * C ^ 2 + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (div_pos hε hK)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  simp only [zero_add, halfSq_apply, hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, zero_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
  have h1 : 2⁻¹ * f x ^ 2 ≤ ((1 / 2 : ℝ) * C ^ 2 + 1) * ‖x‖ * ‖x‖ := by
    nlinarith [sq_nonneg (C * ‖x‖), hfb x, hf_nn x, sq_nonneg ‖x‖]
  have h2 : ((1 / 2 : ℝ) * C ^ 2 + 1) * ‖x‖ ≤ ε := by
    have := ((lt_div_iff₀ hK).mp hx).le; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))

@[simp] theorem IsMinkowskiNorm.legendreMap_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : legendreMap F 0 = 0 := by
  obtain ⟨_, c₂, hc₁, hle, hb⟩ := hF.exists_norm_bounds
  have hderiv := hasFDerivAt_halfSq_zero_of_bound hF.map_zero hF.nonneg
    (lt_of_lt_of_le hc₁ hle) fun x ↦ (hb x).2
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_legendreMap, hderiv.fderiv, zero_apply, inner_zero_left]

theorem IsMinkowskiNorm.legendreMap_ne_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    legendreMap F y ≠ 0 := fun h0 ↦ by
  have h := hF.inner_legendreMap_self hy; rw [h0, inner_zero_left] at h
  exact (sq_pos_of_pos (hF.pos_of_ne_zero hy)).ne h

theorem IsMinkowskiNorm.legendreMap_pos_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap F (t • y) = t • legendreMap F y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.legendreMap_zero]
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    t • ContinuousLinearMap.id ℝ _
  have hcomp : HasFDerivAt (fun u ↦ halfSq F (T u))
      ((fderiv ℝ (halfSq F) (t • y)).comp T) y :=
    ((hF.contDiffAt_halfSq (smul_ne_zero ht.ne' hy)).differentiableAt (by simp)).hasFDerivAt.comp
      y T.hasFDerivAt
  have heq : (fun u ↦ halfSq F (T u)) = fun u ↦ t ^ 2 * halfSq F u := funext fun u ↦ by
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, halfSq_apply, hF.smul_pos ht]; ring
  have hcomp2 : HasFDerivAt (fun u ↦ t ^ 2 * halfSq F u) (t ^ 2 • fderiv ℝ (halfSq F) y) y :=
    ((hF.contDiffAt_halfSq hy).differentiableAt (by simp)).hasFDerivAt.const_smul (t ^ 2)
  have hf_eq := (heq ▸ hcomp).unique hcomp2
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := DFunLike.congr_fun hf_eq w
  simp only [ContinuousLinearMap.comp_apply, T, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, ← inner_legendreMap] at hw
  rw [real_inner_smul_left]; nlinarith [ht]

theorem IsMinkowskiNorm.legendreInv_ne_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    legendreInv F ξ ≠ 0 := by
  classical
  have hex : ∃ y ≠ 0, legendreMap F y = ξ := hF.surjOn_legendreMap hξ
  rw [legendreInv_def, ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim), dite_eq_left hex]
  exact hex.choose_spec.1

theorem IsMinkowskiNorm.legendreMap_legendreInv {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreMap F (legendreInv F ξ) = ξ := by
  classical
  by_cases hξ : ξ = 0
  · subst hξ; simp [hF.legendreMap_zero]
  have hex : ∃ y ≠ 0, legendreMap F y = ξ := hF.surjOn_legendreMap hξ
  rw [legendreInv_def, ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim), dite_eq_left hex]
  exact hex.choose_spec.2

theorem IsMinkowskiNorm.legendreInv_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (y : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (legendreMap F y) = y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.legendreMap_zero]
  exact hF.injOn_legendreMap (hF.legendreInv_ne_zero (hF.legendreMap_ne_zero hy)) hy
    (hF.legendreMap_legendreInv _)

theorem IsMinkowskiNorm.legendreInv_eq_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ y : EuclideanSpace ℝ (Fin n)) :
    legendreInv F ξ = y ↔ legendreMap F y = ξ :=
  ⟨fun h ↦ h ▸ hF.legendreMap_legendreInv ξ, fun h ↦ h ▸ hF.legendreInv_legendreMap y⟩

theorem IsMinkowskiNorm.apply_legendreInv_eq_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    F (legendreInv F ξ) = dualNorm F ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [hF.map_zero]
  have h := hF.dualNorm_legendreMap (hF.legendreInv_ne_zero hξ)
  rw [hF.legendreMap_legendreInv] at h; exact h.symm

theorem IsMinkowskiNorm.inner_legendreInv_self {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, legendreInv F ξ⟫ = dualNorm F ξ ^ 2 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have h := hF.inner_legendreMap_self (hF.legendreInv_ne_zero hξ)
  rwa [hF.legendreMap_legendreInv, hF.apply_legendreInv_eq_dualNorm] at h

theorem IsMinkowskiNorm.legendreInv_pos_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (t • ξ) = t • legendreInv F ξ := by
  rw [hF.legendreInv_eq_iff, hF.legendreMap_pos_smul ht, hF.legendreMap_legendreInv]

/-- Continuity of `legendreInv F` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem IsMinkowskiNorm.continuousAt_legendreInv {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (legendreInv F) ξ := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := hF.exists_norm_bounds
  obtain ⟨d₁, d₂, hd₁, hle_d, hdb⟩ := hF.dualNorm_bounds
  have hK : 0 < d₂ / c₁ := div_pos (lt_of_lt_of_le hd₁ hle_d) hc₁
  have hnorm_inv : ∀ ζ, ‖legendreInv F ζ‖ ≤ (d₂ / c₁) * ‖ζ‖ := fun ζ ↦ by
    have h1 := (hb (legendreInv F ζ)).1; rw [hF.apply_legendreInv_eq_dualNorm] at h1
    have h3 : ‖legendreInv F ζ‖ ≤ c₁⁻¹ * (d₂ * ‖ζ‖) :=
      (le_inv_mul_iff₀' hc₁).mpr (by linarith [h1.trans (hdb ζ).2])
    linarith [show c₁⁻¹ * (d₂ * ‖ζ‖) = (d₂ / c₁) * ‖ζ‖ by ring]
  by_cases hξ : ξ = 0
  · subst hξ; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (d₂ / c₁), div_pos hε hK, fun {ζ} hζ ↦ ?_⟩
    rw [dist_zero_right] at hζ
    rw [legendreInv_zero, dist_zero_right]
    exact (hnorm_inv ζ).trans_lt
      ((mul_lt_mul_of_pos_left hζ hK).trans_eq (mul_div_cancel₀ _ hK.ne'))
  · by_contra hnc; rw [Metric.continuousAt_iff] at hnc; push Not at hnc
    obtain ⟨ε, hε, hseq⟩ := hnc
    choose ζ hζ_dist hζ_far using fun k : ℕ ↦ hseq (1 / (k + 1 : ℝ)) (by positivity)
    set R := (d₂ / c₁) * (‖ξ‖ + 1)
    have hmem : ∀ k, legendreInv F (ζ k) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd : ‖ζ k - ξ‖ < 1 := (hζ_dist k).trans_le
        (div_le_one_of_le₀ (by norm_cast; omega) (by positivity))
      exact (hnorm_inv (ζ k)).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le (ζ k) ξ]) hK.le)
    obtain ⟨z₀, _, φ, hφ_mono, hz_lim⟩ := (isCompact_closedBall 0 R).tendsto_subseq hmem
    have hζ_lim : Tendsto (fun k ↦ ζ (φ k)) atTop (𝓝 ξ) := by
      rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ (hζ_dist (φ k)).trans_le ?_⟩
      have hle_n : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hk.trans (hφ_mono.id_le k)) 1
      exact (one_div_le_one_div_of_le (by positivity) hle_n).trans hN.le
    have hFz_pos : 0 < F z₀ := by
      have hhalf : ‖ξ‖ / 2 < ‖ξ‖ := half_lt_self (norm_pos_iff.mpr hξ)
      have hge_ev : ∀ᶠ k in atTop, d₁ * (‖ξ‖ / 2) ≤ F (legendreInv F (ζ (φ k))) := by
        filter_upwards [hζ_lim.norm.eventually (lt_mem_nhds hhalf)] with k hk
        rw [hF.apply_legendreInv_eq_dualNorm]
        exact (mul_le_mul_of_nonneg_left hk.le hd₁.le).trans (hdb _).1
      exact lt_of_lt_of_le (mul_pos hd₁ (half_pos (norm_pos_iff.mpr hξ)))
        (ge_of_tendsto (hF.continuous.continuousAt.tendsto.comp hz_lim) hge_ev)
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, hF.map_zero] at hFz_pos; exact lt_irrefl 0 hFz_pos
    let D : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap
    have hfderiv_cont : ContinuousAt (fderiv ℝ (halfSq F)) z₀ :=
      ((hF.contDiffAt_halfSq hz₀_ne).fderiv_right (m := 0) (by simp)).continuousAt
    have hleg_cont : ContinuousAt (legendreMap F) z₀ := D.continuous.continuousAt.comp hfderiv_cont
    have hleg_lim : Tendsto (fun k ↦ legendreMap F (legendreInv F (ζ (φ k)))) atTop
        (𝓝 (legendreMap F z₀)) := hleg_cont.tendsto.comp hz_lim
    simp_rw [hF.legendreMap_legendreInv] at hleg_lim
    have hz₀_eq : z₀ = legendreInv F ξ :=
      hF.injOn_legendreMap hz₀_ne (hF.legendreInv_ne_zero hξ)
        ((tendsto_nhds_unique hleg_lim hζ_lim).trans (hF.legendreMap_legendreInv ξ).symm)
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (hz₀_eq ▸ hz_lim) ε hε).exists
    exact not_lt_of_ge (hζ_far (φ k)) hk

/-- **Envelope / Legendre Derivative Formula.** For any Minkowski norm `F`,
`HasFDerivAt (halfSq (dualNorm F)) (innerSL ℝ (legendreInv F ξ)) ξ`. -/
theorem IsMinkowskiNorm.hasFDerivAt_halfSq_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (halfSq (dualNorm F)) (innerSL ℝ (legendreInv F ξ)) ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : innerSL ℝ (legendreInv F 0) = (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      rw [legendreInv_zero]; exact _root_.map_zero (innerSL ℝ)
    rw [h0]
    obtain ⟨_, d₂, hd₁, hle, hdb⟩ := hF.dualNorm_bounds
    exact hasFDerivAt_halfSq_zero_of_bound (dualNorm_zero F) hF.dualNorm_nonneg
      (lt_of_lt_of_le hd₁ hle) fun x ↦ (hdb x).2
  · set y := legendreInv F ξ; have hy := hF.legendreInv_ne_zero hξ
    have hFy := hF.pos_of_ne_zero hy; have hleg := hF.legendreMap_legendreInv ξ
    have hdual_y : dualNorm F ξ = F y := (hF.apply_legendreInv_eq_dualNorm ξ).symm
    have hinner_y : ⟪ξ, y⟫ = F y ^ 2 := by rw [← hleg, hF.inner_legendreMap_self hy]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbound : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        ‖halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - (innerSL ℝ y) h‖ ≤
          ‖legendreInv F (ξ + h) - y‖ * ‖h‖ := by
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      filter_upwards [Metric.ball_mem_nhds 0 (div_pos (sq_pos_of_pos hFy) hyn)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hge0 : 0 ≤ F y + (F y)⁻¹ * ⟪h, y⟫ := by
        have hlt : -(F y ^ 2) < ⟪h, y⟫ := by
          linarith [(abs_lt.mp ((abs_real_inner_le_norm h y).trans_lt
            ((lt_div_iff₀ hyn).mp hh))).1]
        have hmul : 0 ≤ F y * (F y + (F y)⁻¹ * ⟪h, y⟫) := by
          rw [mul_add, ← sq, mul_inv_cancel_left₀ hFy.ne']; linarith
        exact nonneg_of_mul_nonneg_right hmul hFy
      have hlow : 0 ≤ halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - ⟪y, h⟫ := by
        have hw : F ((F y)⁻¹ • y) = 1 := by
          rw [hF.smul_pos (inv_pos.mpr hFy), inv_mul_cancel₀ hFy.ne']
        have hsup : F y + (F y)⁻¹ * ⟪h, y⟫ ≤ dualNorm F (ξ + h) := by
          have hle : ⟪ξ + h, (F y)⁻¹ • y⟫ ≤ dualNorm F (ξ + h) :=
            le_csSup (hF.dualNorm_bddAbove (ξ + h)) ⟨(F y)⁻¹ • y, hw, rfl⟩
          rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, hinner_y, sq,
            inv_mul_cancel_left₀ hFy.ne'] at hle
          exact hle
        have hsq := pow_le_pow_left₀ hge0 hsup 2
        rw [halfSq_apply, halfSq_apply, hdual_y, real_inner_comm h y]
        have hexp : (F y + (F y)⁻¹ * ⟪h, y⟫) ^ 2 =
            F y ^ 2 + 2 * ⟪h, y⟫ + ((F y)⁻¹ * ⟪h, y⟫) ^ 2 := by
          have hmul : F y * ((F y)⁻¹ * ⟪h, y⟫) = ⟪h, y⟫ := mul_inv_cancel_left₀ hFy.ne' _
          calc (F y + (F y)⁻¹ * ⟪h, y⟫) ^ 2
              = F y ^ 2 + 2 * (F y * ((F y)⁻¹ * ⟪h, y⟫)) + ((F y)⁻¹ * ⟪h, y⟫) ^ 2 := by ring
            _ = F y ^ 2 + 2 * ⟪h, y⟫ + ((F y)⁻¹ * ⟪h, y⟫) ^ 2 := by rw [hmul]
        nlinarith [sq_nonneg ((F y)⁻¹ * ⟪h, y⟫)]
      have hupp : halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - ⟪y, h⟫ ≤
          ‖legendreInv F (ξ + h) - y‖ * ‖h‖ := by
        set z := legendreInv F (ξ + h)
        have hconv : ⟪ξ, z - y⟫ ≤ halfSq F z - halfSq F y := by
          by_cases hzy : z = y
          · rw [hzy, sub_self, inner_zero_right, sub_self]
          · simpa [hleg] using (hF.inner_legendreMap_sub_lt hy hzy).le
        have hz_eq : halfSq (dualNorm F) (ξ + h) = ⟪ξ + h, z⟫ - halfSq F z := by
          rw [halfSq_apply, halfSq_apply, ← hF.apply_legendreInv_eq_dualNorm (ξ + h)]
          have hiz := hF.inner_legendreInv_self (ξ + h)
          rw [← hF.apply_legendreInv_eq_dualNorm (ξ + h)] at hiz; linarith
        have hy_eq : halfSq (dualNorm F) ξ = ⟪ξ, y⟫ - halfSq F y := by
          rw [halfSq_apply, halfSq_apply, hdual_y, hinner_y]; ring
        have hsub : halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - ⟪y, h⟫ =
            (⟪ξ, z - y⟫ - (halfSq F z - halfSq F y)) + ⟪z - y, h⟫ := by
          rw [hz_eq, hy_eq, inner_add_left, inner_sub_right, inner_sub_left, real_inner_comm h z,
            real_inner_comm h y, real_inner_comm y h]; ring
        rw [hsub]; linarith [real_inner_le_norm (z - y) h]
      rw [innerSL_apply_apply, Real.norm_of_nonneg hlow]; exact hupp
    have hlim : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖legendreInv F (ξ + h) - y‖)
        (𝓝 0) (𝓝 0) := by
      have hadd : ContinuousAt (fun h : EuclideanSpace ℝ (Fin n) ↦ ξ + h) 0 :=
        continuousAt_const.add continuousAt_id
      have hc0 : ContinuousAt (fun h : EuclideanSpace ℝ (Fin n) ↦ legendreInv F (ξ + h)) 0 :=
        (show ContinuousAt (legendreInv F) (ξ + 0) by
          simpa using hF.continuousAt_legendreInv ξ).comp hadd
      have hsub : ContinuousAt (fun h : EuclideanSpace ℝ (Fin n) ↦ legendreInv F (ξ + h) - y) 0 :=
        hc0.sub continuousAt_const
      simpa [y] using hsub.norm.tendsto
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [hbound, hlim.eventually (gt_mem_nhds hc)] with h hb1 hb2
    exact hb1.trans (mul_le_mul_of_nonneg_right hb2.le (norm_nonneg h))

/-- Fréchet derivative of `dualNorm F` at `ξ ≠ 0`:
`HasFDerivAt (dualNorm F) ((dualNorm F ξ)⁻¹ • innerSL ℝ (legendreInv F ξ)) ξ`. -/
theorem IsMinkowskiNorm.hasFDerivAt_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    HasFDerivAt (dualNorm F) ((dualNorm F ξ)⁻¹ • innerSL ℝ (legendreInv F ξ)) ξ := by
  have hpos := hF.dualNorm_pos_of_ne_zero hξ
  have h2_ne : 2 * halfSq (dualNorm F) ξ ≠ 0 := by
    rw [two_mul_halfSq]; exact pow_ne_zero 2 hpos.ne'
  have h2 : HasFDerivAt (fun ζ ↦ 2 * halfSq (dualNorm F) ζ)
      ((2 : ℝ) • innerSL ℝ (legendreInv F ξ)) ξ :=
    (hF.hasFDerivAt_halfSq_dualNorm ξ).const_mul (2 : ℝ)
  convert h2.sqrt h2_ne using 1
  · ext ζ; rw [two_mul_halfSq, Real.sqrt_sq (hF.dualNorm_nonneg ζ)]
  · ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, two_mul_halfSq,
      Real.sqrt_sq (hF.dualNorm_nonneg ξ)]
    field_simp [hpos.ne']

/-- **Gradient of the Dual Norm.** For `ξ ≠ 0`,
`gradient (dualNorm F) ξ = (dualNorm F ξ)⁻¹ • legendreInv F ξ`. -/
theorem IsMinkowskiNorm.gradient_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    gradient (dualNorm F) ξ = (dualNorm F ξ)⁻¹ • legendreInv F ξ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hF.hasFDerivAt_dualNorm hξ).fderiv,
    smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]

end LegendreInverse

/-! ### 2. Pointwise Conormal, Normal, Volume, and Flux Comparison -/

section NormalVolumeComparison

private lemma inv_transpose_eq_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (A⁻¹)ᵀ = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv]
  congr 1
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- Generalized Cauchy--Schwarz for `A⁻¹`: `⟪ξ, A⁻¹ b⟫² ≤ covectorNormSq A ξ * covectorNormSq A b`.
-/
theorem abs_inner_inv_mulVec_sq_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (ξ b : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫ ^ 2 ≤
      covectorNormSq A ξ * covectorNormSq A b := by
  have hAinv_symm := inv_transpose_eq_self hA
  have hinner : ⟪ξ, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫ =
      ⟪b, WithLp.toLp 2 (A⁻¹ *ᵥ ξ.ofLp)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm _ ξ.ofLp,
      dotProduct_mulVec, ← transpose_transpose A⁻¹, vecMul_transpose, transpose_transpose,
      hAinv_symm, WithLp.ofLp_toLp]
  rw [hinner, mul_comm]
  simpa only [WithLp.ofLp_toLp, dotProduct_mulVec_inv_mulVec_eq_covectorNormSq hA ξ] using
    sq_inner_le_covectorNormSq_mul_quad hA b (WithLp.toLp 2 (A⁻¹ *ᵥ ξ.ofLp))

private lemma covectorNormSq_ne_zero_of_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {νBar : EuclideanSpace ℝ (Fin n)} (hν : covectorNormSq A νBar = 1) : νBar ≠ 0 :=
  fun h0 ↦ by rw [h0, covectorNormSq_zero] at hν; norm_num at hν

private lemma inner_inv_mulVec_mem_Icc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {νBar : EuclideanSpace ℝ (Fin n)}
    (hν : covectorNormSq A νBar = 1) :
    ⟪νBar, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫ ∈
      Set.Icc (-Real.sqrt (covectorNormSq A b)) (Real.sqrt (covectorNormSq A b)) := by
  have hle := abs_inner_inv_mulVec_sq_le hA νBar b; rw [hν, one_mul] at hle
  exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle)

/-- **Conormal Comparison.** For an `α*`-unit conormal `νBar`, setting `ν = ψ(q, r)⁻¹ • νBar`
gives `F*(ν) = 1`. -/
theorem conormal_comparison {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b))
    {νBar : EuclideanSpace ℝ (Fin n)} (hν : covectorNormSq A νBar = 1) :
    let q := covectorNormSq A b
    let r := ⟪νBar, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫
    let ψ := genAlphaBetaDualProfile Φ q r
    dualNorm (alphaBetaNorm A b (Φ q)) (ψ⁻¹ • νBar) = 1 := by
  intro q r ψ; have hν_ne := covectorNormSq_ne_zero_of_eq_one hν
  have hF := isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA b hΦ
  have hψ_pos := genAlphaBetaDualProfile_pos hΦ (inner_inv_mulVec_mem_Icc hA b hν)
  have hνBar_dual : dualNorm (alphaBetaNorm A b (Φ q)) νBar = ψ := by
    rw [dualNorm_alphaBetaNorm hA b hΦ hν_ne, hν, Real.sqrt_one, one_mul, div_one]
  rw [hF.dualNorm_pos_smul (inv_pos.mpr hψ_pos), hνBar_dual, inv_mul_cancel₀ hψ_pos.ne']

/-- **Normal Vector Comparison.** For an `α*`-unit conormal `νBar` (`covectorNormSq A νBar = 1`)
and `ν = ψ(q, r)⁻¹ • νBar`, we have `ℒ_F⁻¹(ν) = ψ(q, r) • nBar + ψ_r(q, r) • B_top` where
`nBar = A⁻¹ νBar` and `B_top = A⁻¹ b - r • nBar`. -/
theorem normal_comparison {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b))
    {νBar : EuclideanSpace ℝ (Fin n)} (hν : covectorNormSq A νBar = 1) :
    let q := covectorNormSq A b
    let B := WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)
    let nBar := WithLp.toLp 2 (A⁻¹ *ᵥ νBar.ofLp)
    let r := ⟪νBar, B⟫
    let B_top := B - r • nBar
    let ψ := genAlphaBetaDualProfile Φ q r
    let ψ_r := deriv (genAlphaBetaDualProfile Φ q) r
    legendreInv (alphaBetaNorm A b (Φ q)) (ψ⁻¹ • νBar) = ψ • nBar + ψ_r • B_top := by
  intro q B nBar r B_top ψ ψ_r; have hν_ne := covectorNormSq_ne_zero_of_eq_one hν
  set F := alphaBetaNorm A b (Φ q)
  have hF := isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA b hΦ
  have hr_mem := inner_inv_mulVec_mem_Icc hA b hν
  rw [← image_primalDualR_Icc hΦ] at hr_mem; obtain ⟨s, hs, hrs⟩ := hr_mem
  have hψ_deriv : HasDerivAt (genAlphaBetaDualProfile Φ q) ψ_r r := by
    have hd := hasDerivAt_genAlphaBetaDualProfile hΦ hs
    rw [hrs] at hd
    have heq : ψ_r = -deriv (Φ q) s / (Φ q s * genAlphaBetaP Φ q s) := hd.deriv
    rw [heq]; exact hd
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
      (A⁻¹.mulVecLin.comp
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap
  have hL_symm : ∀ u v, ⟪L u, v⟫ = ⟪u, L v⟫ := fun u v ↦ by
    have hAinv := inv_transpose_eq_self hA
    change ⟪WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp), v⟫ = ⟪u, WithLp.toLp 2 (A⁻¹ *ᵥ v.ofLp)⟫
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_mulVec,
      ← transpose_transpose A⁻¹, vecMul_transpose, transpose_transpose, hAinv, WithLp.ofLp_toLp]
  have hcov_deriv : HasFDerivAt (covectorNormSq A) (2 • innerSL ℝ nBar) νBar := by
    have hcov : covectorNormSq A = fun ζ ↦ ⟪ζ, L ζ⟫ := funext fun ζ ↦ by
      rw [covectorNormSq_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        show (L ζ).ofLp = A⁻¹ *ᵥ ζ.ofLp from rfl, dotProduct_comm]
    rw [hcov]; convert (hasFDerivAt_id νBar).inner ℝ L.hasFDerivAt using 1
    · ext ζ; rfl
    · ext w
      change (2 • innerSL ℝ nBar) w = ⟪νBar, L w⟫ + ⟪w, L νBar⟫
      rw [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, ← hL_symm νBar w,
        real_inner_comm (L νBar) w]
      change 2 * ⟪nBar, w⟫ = ⟪nBar, w⟫ + ⟪nBar, w⟫; ring
  have hα_deriv : HasFDerivAt (fun ξ ↦ Real.sqrt (covectorNormSq A ξ))
      (innerSL ℝ nBar) νBar := by
    convert hcov_deriv.sqrt (by rw [hν]; exact one_ne_zero) using 1
    ext w
    simp only [hν, Real.sqrt_one, mul_one, one_div, smul_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hα_inv_deriv : HasFDerivAt (fun ξ ↦ (Real.sqrt (covectorNormSq A ξ))⁻¹)
      (-(innerSL ℝ nBar)) νBar := by
    have h1 := (hasDerivAt_inv (by rw [hν, Real.sqrt_one]; exact one_ne_zero)).comp_hasFDerivAt
      νBar hα_deriv
    convert h1 using 1
    · ext ξ; rfl
    · ext w
      change -⟪nBar, w⟫ = -(Real.sqrt (covectorNormSq A νBar) ^ 2)⁻¹ * ⟪nBar, w⟫
      rw [hν, Real.sqrt_one]; ring
  have hr_deriv : HasFDerivAt (fun ξ ↦ ⟪ξ, B⟫ / Real.sqrt (covectorNormSq A ξ))
      (innerSL ℝ B_top) νBar := by
    have hmul := (innerSL ℝ B).hasFDerivAt.mul hα_inv_deriv
    convert hmul using 1
    · ext ξ; change ⟪ξ, B⟫ / Real.sqrt (covectorNormSq A ξ) =
        ⟪B, ξ⟫ * (Real.sqrt (covectorNormSq A ξ))⁻¹
      rw [real_inner_comm, div_eq_mul_inv]
    · ext w
      change ⟪B_top, w⟫ = ⟪B, νBar⟫ * (-⟪nBar, w⟫) + (Real.sqrt (covectorNormSq A νBar))⁻¹ * ⟪B, w⟫
      simp only [B_top, r, hν, Real.sqrt_one, inv_one, one_mul, inner_sub_left,
        real_inner_smul_left, real_inner_comm νBar B]
      ring
  have hψ_comp : HasFDerivAt
      (fun ξ ↦ genAlphaBetaDualProfile Φ q (⟪ξ, B⟫ / Real.sqrt (covectorNormSq A ξ)))
      (ψ_r • innerSL ℝ B_top) νBar := by
    have hψ_deriv' : HasDerivAt (genAlphaBetaDualProfile Φ q) ψ_r
        (⟪νBar, B⟫ / Real.sqrt (covectorNormSq A νBar)) := by
      simpa only [hν, Real.sqrt_one, div_one] using hψ_deriv
    exact hψ_deriv'.comp_hasFDerivAt νBar hr_deriv
  have hdual_deriv : HasFDerivAt (dualNorm F)
      (innerSL ℝ (ψ • nBar + ψ_r • B_top)) νBar := by
    have hev : dualNorm F =ᶠ[𝓝 νBar] fun ξ ↦ Real.sqrt (covectorNormSq A ξ) *
        genAlphaBetaDualProfile Φ q
          (⟪ξ, B⟫ / Real.sqrt (covectorNormSq A ξ)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hν_ne] with ξ hξ
      exact dualNorm_alphaBetaNorm hA b hΦ hξ
    refine ((hα_deriv.mul hψ_comp).congr_of_eventuallyEq hev).congr_fderiv ?_
    ext w
    simp only [hν, Real.sqrt_one, div_one, one_smul, add_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
    ring
  have hgrad : gradient (dualNorm F) νBar = ψ • nBar + ψ_r • B_top := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, hdual_deriv.fderiv]; rfl
  have hψ_pos := genAlphaBetaDualProfile_pos hΦ (inner_inv_mulVec_mem_Icc hA b hν)
  have hνBar_dual : dualNorm F νBar = ψ := by
    rw [dualNorm_alphaBetaNorm hA b hΦ hν_ne, hν, Real.sqrt_one, one_mul, div_one]
  change legendreInv F (ψ⁻¹ • νBar) = ψ • nBar + ψ_r • B_top
  rw [hF.legendreInv_pos_smul (inv_pos.mpr hψ_pos)]
  calc ψ⁻¹ • legendreInv F νBar
      = (dualNorm F νBar)⁻¹ • legendreInv F νBar := by rw [hνBar_dual]
    _ = gradient (dualNorm F) νBar := (hF.gradient_dualNorm hν_ne).symm
    _ = ψ • nBar + ψ_r • B_top := hgrad

/-- **Contracted Hypersurface Volume Comparison (Span Form).** -/
theorem induced_volume_contraction_of_mem_span {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Ω : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (ρ ψ ψ_r : ℝ) (nBar B_top : E) (e : Fin m → E)
    (hB : B_top ∈ Submodule.span ℝ (Set.range e)) :
    (ρ • Ω) (Fin.cons (ψ • nBar + ψ_r • B_top) e) = (ρ * ψ) * Ω (Fin.cons nBar e) := by
  have hupd : ∀ u : E,
      Function.update (Fin.cons (0 : E) e : Fin (m + 1) → E) 0 u = Fin.cons u e := fun u ↦ by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have hvanish : Ω (Fin.cons B_top e) = 0 := by
    induction hB using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Ω.map_eq_zero_of_eq (Fin.cons (e i) e) (i := 0) (j := i.succ) (by simp)
        (Fin.succ_ne_zero i).symm
    | zero => exact Ω.map_coord_zero 0 (by simp)
    | add u v _ _ hu hv =>
      rw [← hupd (u + v), Ω.map_update_add, hupd u, hupd v, hu, hv, add_zero]
    | smul c u _ hu => rw [← hupd (c • u), Ω.map_update_smul, hupd u, hu, smul_zero]
  rw [smul_apply, smul_eq_mul, ← hupd (ψ • nBar + ψ_r • B_top),
    Ω.map_update_add, Ω.map_update_smul, hupd nBar,
    Ω.map_update_smul, hupd B_top, hvanish, smul_zero, add_zero,
    smul_eq_mul, mul_assoc]

/-- **Contracted Hypersurface Volume Comparison (Orthogonal Complement Form).** On an
`(m + 1)`-dimensional inner product space `E`, if `νBar ≠ 0`, `e : Fin m → E` is linearly
independent and orthogonal to `νBar`, and `⟪νBar, B_top⟫ = 0`, then contracting `ρ • Ω`
with `ψ • nBar + ψ_r • B_top` on `e` yields `(ρ * ψ) * Ω (Fin.cons nBar e)`. -/
theorem induced_volume_contraction {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = m + 1)
    (Ω : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (ρ ψ ψ_r : ℝ) (νBar nBar B_top : E)
    (hν : νBar ≠ 0) (e : Fin m → E) (he : LinearIndependent ℝ e)
    (he_orth : ∀ i, ⟪νBar, e i⟫ = 0) (hB_orth : ⟪νBar, B_top⟫ = 0) :
    (ρ • Ω) (Fin.cons (ψ • nBar + ψ_r • B_top) e) = (ρ * ψ) * Ω (Fin.cons nBar e) := by
  let K : Submodule ℝ E := Submodule.span ℝ {νBar}
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range e)
  have hK_rank : Module.finrank ℝ K = 1 := finrank_span_singleton hν
  have hK_orth_rank : Module.finrank ℝ Kᗮ = m := by
    have hsum := K.finrank_add_finrank_orthogonal; omega
  have hS_le : S ≤ Kᗮ := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩ v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_smul_left, he_orth i, mul_zero]
  have hS_eq : S = Kᗮ := Submodule.eq_of_le_of_finrank_eq hS_le
    (by rw [finrank_span_eq_card he, Fintype.card_fin, hK_orth_rank])
  have hB_mem : B_top ∈ S := by
    rw [hS_eq, Submodule.mem_orthogonal]; intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_smul_left, hB_orth, mul_zero]
  exact induced_volume_contraction_of_mem_span Ω ρ ψ ψ_r nBar B_top e hB_mem

/-- **Generalized $(\alpha, \beta)$ Induced Volume Contraction.** Combines `normal_comparison`
and `induced_volume_contraction` for `legendreInv (alphaBetaNorm A b (Φ q)) ν`. -/
theorem induced_volume_contraction_genAlphaBeta {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin (m + 1))) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b))
    (Ω : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (ρ : ℝ)
    {νBar : EuclideanSpace ℝ (Fin (m + 1))} (hν : covectorNormSq A νBar = 1)
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 1))) (he : LinearIndependent ℝ e)
    (he_orth : ∀ i, ⟪νBar, e i⟫ = 0) :
    let q := covectorNormSq A b
    let B := WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)
    let nBar := WithLp.toLp 2 (A⁻¹ *ᵥ νBar.ofLp)
    let r := ⟪νBar, B⟫
    let ψ := genAlphaBetaDualProfile Φ q r
    (ρ • Ω) (Fin.cons (legendreInv (alphaBetaNorm A b (Φ q)) (ψ⁻¹ • νBar)) e) =
      (ρ * ψ) * Ω (Fin.cons nBar e) := by
  intro q B nBar r ψ
  have hB_orth : ⟪νBar, B - r • nBar⟫ = 0 := by
    have h1 : ⟪νBar, nBar⟫ = 1 := by
      simpa only [nBar, inner_inv_mulVec_eq_covectorNormSq] using hν
    rw [inner_sub_right, real_inner_smul_right, h1, mul_one, sub_self]
  rw [normal_comparison hA b hΦ hν]
  exact induced_volume_contraction finrank_euclideanSpace_fin Ω ρ ψ
    (deriv (genAlphaBetaDualProfile Φ q) r) νBar nBar (B - r • nBar)
    (covectorNormSq_ne_zero_of_eq_one hν) e he he_orth hB_orth

/-- **Flux Comparison.** For `ν = ψ(q, r)⁻¹ • νBar`, `⟪ν, X⟫ * (ρ * ψ) = ρ * ⟪νBar, X⟫`. -/
theorem flux_comparison {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b))
    {νBar : EuclideanSpace ℝ (Fin n)} (hν : covectorNormSq A νBar = 1) (ρ : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) :
    let q := covectorNormSq A b
    let r := ⟪νBar, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫
    let ψ := genAlphaBetaDualProfile Φ q r
    ⟪ψ⁻¹ • νBar, X⟫ * (ρ * ψ) = ρ * ⟪νBar, X⟫ := by
  intro q r ψ
  have hψ_pos := genAlphaBetaDualProfile_pos hΦ (inner_inv_mulVec_mem_Icc hA b hν)
  rw [real_inner_smul_left]
  calc ψ⁻¹ * ⟪νBar, X⟫ * (ρ * ψ) = (ψ⁻¹ * ψ) * (ρ * ⟪νBar, X⟫) := by ring
    _ = ρ * ⟪νBar, X⟫ := by rw [inv_mul_cancel₀ hψ_pos.ne', one_mul]

end NormalVolumeComparison

/-! ### 3. All-Normal Induced-Volume Rigidity -/

section AllNormalRigidity

/-- **Dual-Norm Characterization of Conformal Riemannian Norms.** If a Minkowski norm `F`
has dual norm `F*(ξ) = c √(ξᵀ A⁻¹ ξ)` with `c > 0`, then `F(y) = c⁻¹ √(yᵀ A y)`. -/
theorem isMinkowskiNorm_eq_riemannianNorm_of_dualNorm_eq {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (hdual : ∀ ξ, dualNorm F ξ = c * Real.sqrt (covectorNormSq A ξ))
    (y : EuclideanSpace ℝ (Fin n)) : F y = c⁻¹ * riemannianNorm A y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.map_zero]
  have hFy := hF.pos_of_ne_zero hy; have hαy := riemannianNorm_pos hA hy
  have hupp : F y ≤ c⁻¹ * riemannianNorm A y := by
    set ξ := legendreMap F y
    have h2 := (le_abs_self _).trans
      (abs_inner_le_sqrt_covectorNormSq_mul_riemannianNorm hA ξ y)
    have h3 : c * Real.sqrt (covectorNormSq A ξ) = F y :=
      (hdual ξ).symm.trans (hF.dualNorm_legendreMap hy)
    have h4 : c * F y ^ 2 ≤ F y * riemannianNorm A y := by
      calc c * F y ^ 2 = c * ⟪ξ, y⟫ := by rw [hF.inner_legendreMap_self hy]
        _ ≤ c * (Real.sqrt (covectorNormSq A ξ) * riemannianNorm A y) :=
            mul_le_mul_of_nonneg_left h2 hc.le
        _ = (c * Real.sqrt (covectorNormSq A ξ)) * riemannianNorm A y := by ring
        _ = F y * riemannianNorm A y := by rw [h3]
    exact (le_inv_mul_iff₀' hc).mpr (by nlinarith)
  have hlow : c⁻¹ * riemannianNorm A y ≤ F y := by
    set ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ y.ofLp)
    have hcov : covectorNormSq A ξ = riemannianNorm A y ^ 2 := by
      rw [covectorNormSq_apply, WithLp.ofLp_toLp, mulVec_mulVec,
        Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec,
        dotProduct_comm, sq_riemannianNorm hA.posSemidef y]
    have hinner : ⟪ξ, y⟫ = riemannianNorm A y ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
        sq_riemannianNorm hA.posSemidef y]
    have hcs := hF.inner_le_dualNorm_mul ξ y
    rw [hinner, hdual ξ, hcov, Real.sqrt_sq hαy.le] at hcs
    exact (inv_mul_le_iff₀ hc).mpr (by nlinarith)
  exact le_antisymm hupp hlow

private lemma all_normal_rigidity_aux {n : ℕ} (hn : 2 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (σ : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (hσ_pos : 0 < σ F)
    (hσ_scale : ∀ k > 0, σ (fun y ↦ k * riemannianNorm A y) = k ^ n * σ (riemannianNorm A))
    (hσ_riem : σ (riemannianNorm A) = Real.sqrt A.det) {L : ℝ} (hL : 0 < L)
    (hvol : ∀ νBar : EuclideanSpace ℝ (Fin n),
      covectorNormSq A νBar = 1 → (σ F / Real.sqrt A.det) * dualNorm F νBar = L) :
    ∀ y, F y = L ^ ((1 : ℝ) / ((n : ℝ) - 1)) * riemannianNorm A y := by
  have hAdet : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA.det_pos
  set ρ := σ F / Real.sqrt A.det; have hρ : 0 < ρ := div_pos hσ_pos hAdet
  set c := L / ρ; have hc : 0 < c := div_pos hL hρ
  have hdual : ∀ ξ : EuclideanSpace ℝ (Fin n),
      dualNorm F ξ = c * Real.sqrt (covectorNormSq A ξ) := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; simp
    have hcov_pos := covectorNormSq_pos hA hξ
    set t := Real.sqrt (covectorNormSq A ξ); have ht := Real.sqrt_pos.mpr hcov_pos
    set νBar := t⁻¹ • ξ
    have hν : covectorNormSq A νBar = 1 := by
      rw [covectorNormSq_apply, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← covectorNormSq_apply A ξ]
      have ht_sq : t ^ 2 = covectorNormSq A ξ := Real.sq_sqrt hcov_pos.le
      calc t⁻¹ * (t⁻¹ * covectorNormSq A ξ) = (t⁻¹ * t) * (t⁻¹ * t) := by rw [← ht_sq]; ring
        _ = 1 := by rw [inv_mul_cancel₀ ht.ne', one_mul]
    have hν_dual : dualNorm F νBar = c :=
      (eq_div_iff hρ.ne').mpr (by linarith [hvol νBar hν])
    have hξ_eq : ξ = t • νBar := by
      rw [show t • νBar = (t * t⁻¹) • ξ from smul_smul t t⁻¹ ξ, mul_inv_cancel₀ ht.ne', one_smul]
    conv_lhs => rw [hξ_eq]
    rw [hF.dualNorm_pos_smul ht, hν_dual, mul_comm t c]
  have hF_eq := isMinkowskiNorm_eq_riemannianNorm_of_dualNorm_eq hF hA hc hdual
  set k := c⁻¹; have hk : 0 < k := inv_pos.mpr hc
  have hρ_eq : ρ = k ^ n := by
    rw [show ρ = σ F / Real.sqrt A.det from rfl, show F = fun y ↦ k * riemannianNorm A y from
      funext hF_eq, hσ_scale k hk, hσ_riem, mul_div_cancel_right₀ _ hAdet.ne']
  have hk_pow : k ^ (n - 1) = L := by
    have h1 : k * L = k ^ n := by
      have hk_def : k = k ^ n / L := by
        rw [← hρ_eq]; simp [k, c, inv_div]
      exact (eq_div_iff hL.ne').mp hk_def
    rw [show k ^ n = k * k ^ (n - 1) by rw [← pow_succ']; congr 1; omega] at h1
    exact (mul_left_cancel₀ hk.ne' h1).symm
  have hk_rpow : k = L ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : k ^ ((n : ℝ) - 1) = L := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n), Real.rpow_natCast]; exact hk_pow
    calc k = k ^ (1 : ℝ) := (Real.rpow_one k).symm
      _ = k ^ (((n : ℝ) - 1) * ((1 : ℝ) / ((n : ℝ) - 1))) := by
          rw [mul_one_div_cancel hn1.ne']
      _ = (k ^ ((n : ℝ) - 1)) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := Real.rpow_mul hk.le _ _
      _ = L ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by rw [h1]
  intro y; rw [hF_eq y, hk_rpow]

/-- **All-Normal Induced-Volume Rigidity (Busemann--Hausdorff).** For `n ≥ 2` and any Minkowski
norm `F` whose contracted BH hypersurface volume satisfies `dV_n^F = L dV_{\bar n}^α` in every
normal direction (`covectorNormSq A νBar = 1`) with `L > 0`, `F = L^{1/(n-1)} α`. -/
theorem all_normal_rigidity_busemannHausdorff {n : ℕ} (hn : 2 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {L : ℝ} (hL : 0 < L)
    (hvol : ∀ νBar : EuclideanSpace ℝ (Fin n),
      covectorNormSq A νBar = 1 →
      (busemannHausdorffSigma F / Real.sqrt A.det) * dualNorm F νBar = L) :
    ∀ y, F y = L ^ ((1 : ℝ) / ((n : ℝ) - 1)) * riemannianNorm A y :=
  all_normal_rigidity_aux hn hF hA busemannHausdorffSigma hF.busemannHausdorffSigma_pos
    (fun _ hk ↦ busemannHausdorffSigma_const_mul hk (isMinkowskiNorm_riemannianNorm hA))
    (busemannHausdorffSigma_riemannianNorm hA) hL hvol

/-- **All-Normal Induced-Volume Rigidity (Holmes--Thompson).** For `n ≥ 2` and any Minkowski
norm `F` whose contracted HT hypersurface volume satisfies `dV_n^F = L dV_{\bar n}^α` in every
normal direction (`covectorNormSq A νBar = 1`) with `L > 0`, `F = L^{1/(n-1)} α`. -/
theorem all_normal_rigidity_holmesThompson {n : ℕ} (hn : 2 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {L : ℝ} (hL : 0 < L)
    (hvol : ∀ νBar : EuclideanSpace ℝ (Fin n),
      covectorNormSq A νBar = 1 →
      (holmesThompsonSigma F / Real.sqrt A.det) * dualNorm F νBar = L) :
    ∀ y, F y = L ^ ((1 : ℝ) / ((n : ℝ) - 1)) * riemannianNorm A y :=
  all_normal_rigidity_aux hn hF hA holmesThompsonSigma hF.holmesThompsonSigma_pos
    (fun _ hk ↦ holmesThompsonSigma_const_mul hk (isMinkowskiNorm_riemannianNorm hA))
    (holmesThompsonSigma_riemannianNorm hA) hL hvol

/-- **Exact All-Normal Equality Rigidity (Busemann--Hausdorff).** If `dV_n^F = dV_{\bar n}^α`
for every normal direction (`L = 1`), then `F = α`. -/
theorem all_normal_rigidity_exact_busemannHausdorff {n : ℕ} (hn : 2 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hvol : ∀ νBar : EuclideanSpace ℝ (Fin n),
      covectorNormSq A νBar = 1 →
      (busemannHausdorffSigma F / Real.sqrt A.det) * dualNorm F νBar = 1) :
    ∀ y, F y = riemannianNorm A y := fun y ↦ by
  simpa using all_normal_rigidity_busemannHausdorff hn hF hA zero_lt_one hvol y

/-- **Exact All-Normal Equality Rigidity (Holmes--Thompson).** If `dV_n^F = dV_{\bar n}^α`
for every normal direction (`L = 1`), then `F = α`. -/
theorem all_normal_rigidity_exact_holmesThompson {n : ℕ} (hn : 2 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hvol : ∀ νBar : EuclideanSpace ℝ (Fin n),
      covectorNormSq A νBar = 1 →
      (holmesThompsonSigma F / Real.sqrt A.det) * dualNorm F νBar = 1) :
    ∀ y, F y = riemannianNorm A y := fun y ↦ by
  simpa using all_normal_rigidity_holmesThompson hn hF hA zero_lt_one hvol y

end AllNormalRigidity

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- For the standard Euclidean norm `riemannianNorm 1`, the inverse Legendre map is the identity. -/
theorem legendreInv_riemannianNorm_one {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv (riemannianNorm (1 : Matrix (Fin n) (Fin n) ℝ)) ξ = ξ := by
  have hF := isMinkowskiNorm_riemannianNorm (Matrix.PosDef.one (n := Fin n))
  rw [hF.legendreInv_eq_iff]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_legendreMap]
  have hhalf : halfSq (riemannianNorm (1 : Matrix (Fin n) (Fin n) ℝ)) =
      fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := funext fun z ↦ by
    rw [halfSq_apply, riemannianNorm_one]; ring
  have hderiv : HasFDerivAt (halfSq (riemannianNorm (1 : Matrix (Fin n) (Fin n) ℝ)))
      (innerSL ℝ ξ) ξ := by
    rw [hhalf]
    convert ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
    ext u; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hderiv.fderiv]; rfl

/-- Non-vacuity witness on `ℝ²`: `F = 2 • ‖·‖` satisfies the hypotheses of
`all_normal_rigidity_busemannHausdorff` with `L = 2` (since `2^(2-1) = 2`). -/
theorem all_normal_rigidity_busemannHausdorff_euclidean_witness :
    ∀ y : EuclideanSpace ℝ (Fin 2),
      2 * riemannianNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) y =
        (2 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) - 1)) *
          riemannianNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) y := by
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hR := isMinkowskiNorm_riemannianNorm hA
  have hF : IsMinkowskiNorm (fun y : EuclideanSpace ℝ (Fin 2) ↦
      2 * riemannianNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) y) := by
    have hΦ := (isRegularGenAlphaBetaProfile_const_one (covectorNormSq_nonneg hA 0)).const_mul
      (show (0 : ℝ) < 2 by norm_num)
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        2 * riemannianNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) y) =
        alphaBetaNorm 1 0 (fun _ ↦ 2 * 1) := funext fun y ↦ by
      by_cases hy : y = 0
      · subst hy; simp
      · rw [alphaBetaNorm_apply, ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]; ring
    rw [heq]; exact isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA 0 hΦ
  refine all_normal_rigidity_busemannHausdorff (by omega) hF hA (by norm_num) fun νBar hν ↦ ?_
  have hσ := busemannHausdorffSigma_const_mul (show (0 : ℝ) < 2 by norm_num) hR
  have hσR := busemannHausdorffSigma_riemannianNorm hA
  have hdual := dualNorm_const_mul (show (0 : ℝ) < 2 by norm_num) hR νBar
  have hdualR : dualNorm (riemannianNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)) νBar = 1 := by
    have h1 := hR.apply_legendreInv_eq_dualNorm νBar
    rw [legendreInv_riemannianNorm_one, riemannianNorm_one] at h1
    have hsq : ‖νBar‖ ^ 2 = 1 := by rwa [covectorNormSq_one] at hν
    have hnorm : ‖νBar‖ = 1 := by nlinarith [norm_nonneg νBar]
    linarith
  rw [hσ, hσR, Matrix.det_one, Real.sqrt_one, div_one, hdual, hdualR]
  norm_num

end Witnesses

end FinslerGeometry
