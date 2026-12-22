/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.Planar.Poisson
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Hörmander–Lindblad–IKTW Pointwise Decay Estimate for Planar Linear Waves

In two spatial dimensions `EuclideanSpace ℝ (Fin 2)`, solutions `wavePoisson2D f g t x` to the
homogeneous linear wave equation `∂ₜ² u - Δₓ u = 0` with compactly supported `C¹ × C⁰` Cauchy
data `(f, g)` supported inside `closedBall 0 k` (`k ≥ 1`) satisfy the sharp forward-light-cone
asymptotic

`|wavePoisson2D f g t x - D₁ * (t + ‖x‖ + 2 * k)^(-1/2) * (t - ‖x‖ + 2 * k)^(-1/2) * ∫ g|`
`  ≤ D₂ * (t + ‖x‖ + 2 * k)^(-1/2) * (t - ‖x‖ + 2 * k)^(-3/2)`

with `D₁ = (2π)⁻¹` uniformly on `{(x, t) : 0 ≤ t ∧ ‖x‖ ≤ t + k}`.

Following the three-region decomposition:

1. **Compact base region (`0 ≤ t ≤ 4 * k`)**: `closedBall 0 (5 * k) ×ˢ Icc 0 (4 * k)` is
   compact and `wavePoisson2D f g` is continuous (`PlanarWave.contDiff_wavePoisson2D`), while the
   weighted denominator `(t + ‖x‖ + 2 * k)^(1/2) * (t - ‖x‖ + 2 * k)^(3/2)` is bounded above.
2. **Light-cone strip (`4 * k ≤ t` and `t - ‖x‖ ≤ 2 * k`)**: rewriting `wavePoisson2D f 0 t x`
   and `wavePoisson2D 0 g t x` on `closedBall x t ∩ closedBall 0 k`, rotating coordinates along
   `‖x‖⁻¹ • x`, and integrating `(t² - (‖x‖ - u)² - v²)^(-1/2)` along the radial coordinate via
   the fundamental theorem of calculus yields an `O(t^(-1/2))` bound matching the decay weight.
3. **Deep interior region (`4 * k ≤ t` and `2 * k ≤ t - ‖x‖`)**: `closedBall 0 k ⊆ ball x t`, so
   the kernel difference `(t² - ‖x - y‖²)^(-1/2) - ((t + ‖x‖ + 2 * k)(t - ‖x‖ + 2 * k))^(-1/2)`
   decays as `O((t + ‖x‖ + 2 * k)^(-1/2) (t - ‖x‖ + 2 * k)^(-3/2))`, while the leading
   derivative integral `∫ fderiv ℝ f y (t⁻¹ • x) dy` vanishes by integration by parts
   (`TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport`).

## Main declarations

* `PlanarWave.abs_wavePoisson2D_sub_le_of_support_subset`: Hörmander–Lindblad–IKTW linear wave
  decay estimate with explicit constant `D₁ = (2π)⁻¹`.
* `PlanarWave.exists_abs_wavePoisson2D_sub_le_of_support_subset`: existential-constant (`∃ D₁ > 0,
  ∃ D₂ > 0, ...`) form of the linear wave decay estimate.
* `PlanarWave.abs_wavePoisson2D_sub_le_of_contDiffBump`,
  `PlanarWave.exists_wavePoisson2D_linearEstimate_witness`: concrete non-vacuity witnesses built
  from compactly supported `ContDiffBump` Cauchy data with `∫ g > 0`.

## References

* Masakazu Kato, Hiroyuki Takamura, Kyouhei Wakasa, *A revisit via slicing method on a quadratic
  semilinear wave equation in two space dimensions*, arXiv:2605.07290 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarWave

open TauCeti
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Preliminary bounds and closed-ball position representation -/

section Helpers

private lemma rpow_three_halves_eq {b : ℝ} (hb : 0 < b) :
    b ^ (3 / 2 : ℝ) = b * Real.sqrt b := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma fderiv_eq_zero_of_notMem_closedBall {f : EuclideanSpace ℝ (Fin 2) → ℝ} {k : ℝ}
    (hsupp : Function.support f ⊆ closedBall 0 k)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∉ closedBall 0 k) :
    fderiv ℝ f y = 0 := by
  have hev : f =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
    exact Function.notMem_support.mp fun h ↦ hz (hsupp h)
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

private lemma exists_bound_of_continuous_of_support_subset {F : Type*} [NormedAddCommGroup F]
    {h : EuclideanSpace ℝ (Fin 2) → F} {k : ℝ} (hh : Continuous h)
    (hsupp : Function.support h ⊆ closedBall 0 k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin 2), ‖h y‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) k)
    |>.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) k
  · exact (hC₀ y hy).trans (le_max_left _ _)
  · have hy0 : h y = 0 := Function.notMem_support.mp fun hmem ↦ hy (hsupp hmem)
    rw [hy0, norm_zero]
    exact le_max_right _ _

private lemma hasCompactSupport_of_support_subset_closedBall {F : Type*} [Zero F]
    {h : EuclideanSpace ℝ (Fin 2) → F} {k : ℝ}
    (hsupp : Function.support h ⊆ closedBall 0 k) :
    HasCompactSupport h :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 k) hsupp

private lemma wavePoisson2D_zero_right_eq_integral_closedBall {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin 2) → F)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D f (0 : EuclideanSpace ℝ (Fin 2) → F) t x =
      (2 * Real.pi)⁻¹ • (t⁻¹ • ∫ y in closedBall x t,
        (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ • (f y + fderiv ℝ f y (y - x))) := by
  let H : EuclideanSpace ℝ (Fin 2) → F := fun y ↦
    (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ • (f y + fderiv ℝ f y (y - x))
  have hcongr : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ +
        t • (0 : EuclideanSpace ℝ (Fin 2) → F) (x + t • ξ))) =
      fun ξ ↦ t⁻¹ • (t ^ 2 • H (x + t • ξ)) := by
    ext ξ
    have hsqrt : Real.sqrt (t ^ 2 - ‖x - (x + t • ξ)‖ ^ 2) = t * Real.sqrt (1 - ‖ξ‖ ^ 2) := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        ← mul_one_sub, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    have hderiv : t • fderiv ℝ f (x + t • ξ) ξ = fderiv ℝ f (x + t • ξ) ((x + t • ξ) - x) := by
      rw [add_sub_cancel_left, map_smul]
    rw [show (0 : EuclideanSpace ℝ (Fin 2) → F) = fun _ ↦ (0 : F) from rfl, smul_zero, add_zero,
      hderiv]
    simp only [H, hsqrt, mul_inv, smul_smul]
    congr 1
    field_simp [ht.ne']
  have hsmul_ball : t • ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
    ext z
    simp only [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht, mul_one]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addLeft x).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume x
  have hpre : e ⁻¹' ball x t = ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
    ext z
    simp [e, dist_eq_norm]
  have hball_eq_closed : (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (closedBall x t) =
      volume.restrict (ball x t) := by
    have hsplit : closedBall x t = ball x t ∪ sphere x t := by
      ext y
      simp [le_iff_lt_or_eq]
    rw [hsplit, Measure.restrict_union (disjoint_left.mpr fun y h1 h2 ↦
      (mem_ball.mp h1).ne (mem_sphere.mp h2)) isClosed_sphere.measurableSet,
      Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume x t), add_zero]
  have hchange : ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, t ^ 2 • H (x + t • ξ) =
      ∫ y in closedBall x t, H y := by
    rw [integral_smul,
      Measure.setIntegral_comp_smul_of_pos volume (fun z ↦ H (x + z)) (ball 0 1) ht,
      finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul,
      hsmul_ball, ← hpre]
    have he_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ H (x + z)) = fun z ↦ H (e z) := rfl
    rw [he_eq, hmp.setIntegral_preimage_emb e.measurableEmbedding H (ball x t), ← hball_eq_closed]
  rw [wavePoisson2D_def, hcongr, integral_smul, hchange]

end Helpers

/-! ### Region 1: compact base `0 ≤ t ≤ 4 * k` -/

section Region1

private lemma region1_bound {k : ℝ} (hk : 1 ≤ k) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      0 ≤ t → t ≤ 4 * k → ‖x‖ ≤ t + k →
      |wavePoisson2D f g t x -
        ((2 * Real.pi)⁻¹ / (Real.sqrt (t + ‖x‖ + 2 * k) * Real.sqrt (t - ‖x‖ + 2 * k))) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
        D / (Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ)) := by
  let K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 * k) ×ˢ Icc (0 : ℝ) (4 * k)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ wavePoisson2D f g p.2 p.1) :=
    (contDiff_wavePoisson2D (k := 0) hf (contDiff_zero.mpr hg)).continuous.comp continuous_swap
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  set C₁ : ℝ := max M₁ 0 + (2 * Real.pi)⁻¹ * |∫ y : EuclideanSpace ℝ (Fin 2), g y|
  set W : ℝ := Real.sqrt (11 * k) * ((6 * k) * Real.sqrt (6 * k))
  have hW_pos : 0 < W := by positivity
  refine ⟨max (C₁ * W) 1, by positivity, fun x t ht0 ht4 hxk ↦ ?_⟩
  have hmemK : (x, t) ∈ K := ⟨mem_closedBall_zero_iff.mpr (by linarith), ⟨ht0, ht4⟩⟩
  have hu : |wavePoisson2D f g t x| ≤ max M₁ 0 :=
    (hM₁ (x, t) hmemK).trans (le_max_left _ _)
  set a : ℝ := t + ‖x‖ + 2 * k
  set b : ℝ := t - ‖x‖ + 2 * k
  have ha_ge : 1 ≤ a := by linarith [norm_nonneg x]
  have hb_ge : 1 ≤ b := by linarith
  have ha_le : a ≤ 11 * k := by linarith
  have hb_le : b ≤ 6 * k := by linarith [norm_nonneg x]
  have hsqrt_ab : 1 ≤ Real.sqrt a * Real.sqrt b :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr ha_ge) (Real.one_le_sqrt.mpr hb_ge)
  have href : |((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
      ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
      (2 * Real.pi)⁻¹ * |∫ y : EuclideanSpace ℝ (Fin 2), g y| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact div_le_self (by positivity) hsqrt_ab
  have hlhs : |wavePoisson2D f g t x -
      ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
        ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤ C₁ :=
    (abs_sub _ _).trans (add_le_add hu href)
  have hden_pos : 0 < Real.sqrt a * b ^ (3 / 2 : ℝ) := by positivity
  have hden_le : Real.sqrt a * b ^ (3 / 2 : ℝ) ≤ W := by
    rw [rpow_three_halves_eq (by linarith)]
    refine mul_le_mul (Real.sqrt_le_sqrt ha_le)
      (mul_le_mul hb_le (Real.sqrt_le_sqrt hb_le) (Real.sqrt_nonneg _) (by positivity))
      (by positivity) (Real.sqrt_nonneg _)
  rw [le_div_iff₀ hden_pos]
  calc |wavePoisson2D f g t x -
        ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| * (Real.sqrt a * b ^ (3 / 2 : ℝ))
      ≤ C₁ * W := mul_le_mul hlhs hden_le hden_pos.le (by positivity)
    _ ≤ max (C₁ * W) 1 := le_max_left _ _

end Region1

/-! ### Region 2: light-cone strip `4 * k ≤ t` and `t - ‖x‖ ≤ 2 * k` -/

section Region2

private lemma integral_Icc_inv_sqrt_sub_sq_le {k t r v : ℝ} (hk : 1 ≤ k) (ht : 4 * k ≤ t)
    (hr_lo : t / 2 ≤ r) (hr_hi : r ≤ t + k) (htr : t - r ≤ 2 * k) (hv : v ∈ Icc (-k) k) :
    ∫ u in Icc (-k) k, (Real.sqrt (t ^ 2 - (r - u) ^ 2 - v ^ 2))⁻¹ ≤
      12 * Real.sqrt k / Real.sqrt t := by
  have ht_pos : 0 < t := by linarith
  have hk_pos : 0 < k := by linarith
  have hv_sq : v ^ 2 ≤ k ^ 2 := by nlinarith [hv.1, hv.2]
  have htv_pos : 0 < t ^ 2 - v ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (t ^ 2 - v ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr htv_pos
  let Φ : ℝ → ℝ := fun u ↦ t ^ 2 - (r - u) ^ 2 - v ^ 2
  let F : ℝ → ℝ := fun u ↦ (Real.sqrt (Φ u))⁻¹
  have hΦ_eq : ∀ u : ℝ, Φ u = s ^ 2 - (r - u) ^ 2 := fun u ↦ by
    dsimp only [Φ, s]
    rw [Real.sq_sqrt htv_pos.le]
    ring
  have hru_lo : ∀ u : ℝ, u ≤ k → t / 4 ≤ r - u := fun u hu ↦ by linarith
  rw [integral_Icc_eq_integral_Ioc]
  by_cases hΦk : Φ k ≤ 0
  · have hzero : ∀ u ∈ Ioc (-k) k, F u = 0 := fun u hu ↦ by
      have hru : r - k ≤ r - u := by linarith [hu.2]
      have hru_nonneg : 0 ≤ r - k := by linarith [hru_lo k le_rfl]
      have hsq : (r - k) ^ 2 ≤ (r - u) ^ 2 := by nlinarith
      have hle : Φ u ≤ 0 := by dsimp only [Φ]; linarith
      dsimp only [F]
      rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero]
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
    positivity
  · push Not at hΦk
    have hΦk' : (r - k) ^ 2 < s ^ 2 := by linarith [hΦ_eq k]
    have hrk_lt_s : r - k < s := by
      have h0 : 0 ≤ r - k := by linarith [hru_lo k le_rfl]
      nlinarith
    set a₀ : ℝ := max (-k) (r - s)
    have ha₀_ge : -k ≤ a₀ := le_max_left _ _
    have ha₀_lt : a₀ < k := max_lt (by linarith) (by linarith)
    have hF_left_zero : ∀ u ∈ Ioc (-k) a₀, F u = 0 := fun u hu ↦ by
      have ha₀_gt : -k < a₀ := hu.1.trans_le hu.2
      have ha₀_eq : a₀ = r - s := (max_choice (-k) (r - s)).resolve_left ha₀_gt.ne'
      have hus : s ≤ r - u := by linarith [hu.2]
      have hsq : s ^ 2 ≤ (r - u) ^ 2 := by nlinarith [hs_pos]
      have hle : Φ u ≤ 0 := by linarith [hΦ_eq u]
      dsimp only [F]
      rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero]
    have hF_left_int : IntegrableOn F (Ioc (-k) a₀) :=
      (integrableOn_zero (μ := volume) (s := Ioc (-k) a₀)).congr_fun
        (fun u hu ↦ (hF_left_zero u hu).symm) measurableSet_Ioc
    let G : ℝ → ℝ := fun u ↦ Real.sqrt (Φ u)
    let G' : ℝ → ℝ := fun u ↦ (r - u) * (Real.sqrt (Φ u))⁻¹
    have hG_cont : ContinuousOn G (Icc a₀ k) :=
      (Real.continuous_sqrt.comp (((continuous_const.sub
        ((continuous_const.sub continuous_id).pow 2))).sub continuous_const)).continuousOn
    have hΦ_pos_Ioo : ∀ u ∈ Ioo a₀ k, 0 < Φ u := fun u hu ↦ by
      have hu1 : r - s < u := (le_max_right _ _).trans_lt hu.1
      have hu2 : u < r := by linarith [hu.2, hru_lo k le_rfl]
      have hsq : (r - u) ^ 2 < s ^ 2 := by nlinarith [hs_pos]
      linarith [hΦ_eq u]
    have hG_deriv : ∀ u ∈ Ioo a₀ k, HasDerivAt G (G' u) u := fun u hu ↦ by
      have hΦpos := hΦ_pos_Ioo u hu
      have hsub : HasDerivAt (fun w : ℝ ↦ r - w) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub r
      have hsq : HasDerivAt (fun w : ℝ ↦ (r - w) ^ 2) (2 * (r - u) ^ 1 * (-1)) u :=
        hsub.pow 2
      have hΦd : HasDerivAt Φ (2 * (r - u)) u := by
        refine ((hsq.const_sub (t ^ 2)).sub_const (v ^ 2)).congr_deriv ?_
        ring
      refine (hΦd.sqrt hΦpos.ne').congr_deriv ?_
      have hsqrt_pos : 0 < Real.sqrt (Φ u) := Real.sqrt_pos.mpr hΦpos
      dsimp only [G']
      field_simp [hsqrt_pos.ne']
    have hG'_nonneg : ∀ u ∈ Ioo a₀ k, 0 ≤ G' u := fun u hu ↦
      mul_nonneg (by linarith [hu.2, hru_lo k le_rfl]) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hG'_int : IntegrableOn G' (Ioc a₀ k) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hG_cont hG_deriv hG'_nonneg
    have hG'_eval : ∫ u in Ioc a₀ k, G' u = G k - G a₀ := by
      have hint : IntervalIntegrable G' volume a₀ k :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀_lt.le).mpr hG'_int
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha₀_lt.le hG_cont
        hG_deriv hint
      rwa [intervalIntegral.integral_of_le ha₀_lt.le] at hftc
    have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioc a₀ k)) :=
      ((Real.continuous_sqrt.comp (((continuous_const.sub
        ((continuous_const.sub continuous_id).pow 2))).sub continuous_const)).measurable.inv)
        |>.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hF_le_G' : ∀ u ∈ Ioo a₀ k, F u ≤ (4 / t) * G' u := fun u hu ↦ by
      have hru : t / 4 ≤ r - u := hru_lo u hu.2.le
      have h1 : 1 ≤ (4 / t) * (r - u) := by
        rw [div_mul_eq_mul_div, one_le_div ht_pos]
        linarith
      have hF0 : 0 ≤ F u := inv_nonneg.mpr (Real.sqrt_nonneg _)
      calc F u = 1 * F u := (one_mul _).symm
        _ ≤ ((4 / t) * (r - u)) * F u := mul_le_mul_of_nonneg_right h1 hF0
        _ = (4 / t) * G' u := by dsimp only [F, G']; ring
    have hF_ae_le : ∀ᵐ u ∂volume.restrict (Ioc a₀ k), ‖F u‖ ≤ (4 / t) * G' u := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hF0 : 0 ≤ F u := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg hF0]
      exact hF_le_G' u hu
    have hF_right_int : IntegrableOn F (Ioc a₀ k) :=
      (hG'_int.const_mul (4 / t)).mono' hF_meas hF_ae_le
    have hF_right_le : ∫ u in Ioc a₀ k, F u ≤ (4 / t) * G k := by
      have hmono : ∫ u in Ioc a₀ k, F u ≤ ∫ u in Ioc a₀ k, (4 / t) * G' u := by
        refine setIntegral_mono_ae_restrict hF_right_int (hG'_int.const_mul (4 / t)) ?_
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hF_le_G' u hu
      rw [integral_const_mul, hG'_eval] at hmono
      refine hmono.trans ?_
      have hGa : 0 ≤ G a₀ := Real.sqrt_nonneg _
      nlinarith [show (0 : ℝ) ≤ 4 / t by positivity]
    have hGk_le : G k ≤ 3 * Real.sqrt k * Real.sqrt t := by
      have hΦ_bd : Φ k ≤ 9 * k * t := by
        have h1 : t ^ 2 - (r - k) ^ 2 = (t - r + k) * (t + r - k) := by ring
        have h2 : Φ k ≤ (t - r + k) * (t + r - k) := by
          dsimp only [Φ]
          linarith [sq_nonneg v]
        have h3 : (t - r + k) * (t + r - k) ≤ (3 * k) * (3 * t) := by
          refine mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        linarith
      calc G k = Real.sqrt (Φ k) := rfl
        _ ≤ Real.sqrt (9 * k * t) := Real.sqrt_le_sqrt hΦ_bd
        _ = 3 * Real.sqrt k * Real.sqrt t := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have hsplit : Ioc (-k) k = Ioc (-k) a₀ ∪ Ioc a₀ k :=
      (Ioc_union_Ioc_eq_Ioc ha₀_ge ha₀_lt.le).symm
    have hdisj : Disjoint (Ioc (-k) a₀) (Ioc a₀ k) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hF_left_int hF_right_int,
      setIntegral_eq_zero_of_forall_eq_zero hF_left_zero, zero_add]
    calc ∫ u in Ioc a₀ k, F u ≤ (4 / t) * G k := hF_right_le
      _ ≤ (4 / t) * (3 * Real.sqrt k * Real.sqrt t) := by gcongr
      _ = 12 * Real.sqrt k / Real.sqrt t := by
        have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        field_simp [ht_pos.ne', hsqrt_t.ne']
        rw [Real.sq_sqrt ht_pos.le]
        ring

private lemma setIntegral_inv_sqrt_inter_closedBall_le {k t : ℝ} (hk : 1 ≤ k) (ht : 4 * k ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} (htx : t - ‖x‖ ≤ 2 * k) (hx : ‖x‖ ≤ t + k) :
    ∫ y in closedBall x t ∩ closedBall 0 k, (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ ≤
      24 * k * Real.sqrt k / Real.sqrt t := by
  have ht_pos : 0 < t := by linarith
  have hr_lo : t / 2 ≤ ‖x‖ := by linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [e₀]
  let ω : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
  have hω : ω ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨R, hRe₀⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
    (𝕜 := ℝ) he₀ hω
  let Φ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    ((@MeasurableEquiv.finTwoArrow ℝ _).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans R.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    refine R.measurePreserving.comp ?_
    refine (PiLp.volume_preserving_toLp (Fin 2)).comp ?_
    exact (volume_preserving_finTwoArrow ℝ).symm
  have hΦ_apply : ∀ u v : ℝ, Φ (u, v) = R (WithLp.toLp 2 ![u, v]) := fun u v ↦ by
    dsimp only [Φ, MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv]
    apply congrArg R
    ext i
    fin_cases i <;> rfl
  have hΦ_norm_sq : ∀ u v : ℝ, ‖Φ (u, v)‖ ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    rw [hΦ_apply, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hΦ_inner : ∀ u v : ℝ, ⟪x, Φ (u, v)⟫ = ‖x‖ * u := fun u v ↦ by
    have hx_eq : x = R (‖x‖ • e₀) := by
      rw [map_smul, hRe₀]
      simp [ω, hx_pos.ne']
    conv_lhs => rw [hx_eq, hΦ_apply, R.inner_map_map]
    rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have hΦ_dist_sq : ∀ u v : ℝ, ‖x - Φ (u, v)‖ ^ 2 = (‖x‖ - u) ^ 2 + v ^ 2 := fun u v ↦ by
    rw [norm_sub_sq_real, hΦ_inner, hΦ_norm_sq]
    ring
  let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹
  have hK_nonneg : ∀ y, 0 ≤ K y := fun y ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hK_int_ball : IntegrableOn K (closedBall x t) := by
    simpa [K, smul_eq_mul, mul_one] using
      integrableOn_closedBall_inv_sqrt_smul (F := ℝ) ht_pos (x := x)
        (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  have hK_eq_ind : K = (closedBall x t).indicator K := by
    ext y
    by_cases hy : y ∈ closedBall x t
    · simp [hy]
    · simp only [indicator_of_notMem hy]
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
      have hle : t ^ 2 - ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
      dsimp only [K]
      rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero]
  have hK_int : Integrable K volume := by
    rw [hK_eq_ind, integrable_indicator_iff measurableSet_closedBall]
    exact hK_int_ball
  let S : Set (ℝ × ℝ) := Icc (-k) k ×ˢ Icc (-k) k
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) k ⊆ Φ '' S := by
    intro y hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    have hy_sq : (Φ.symm y).1 ^ 2 + (Φ.symm y).2 ^ 2 ≤ k ^ 2 := by
      have h1 : ‖Φ (Φ.symm y)‖ ^ 2 = (Φ.symm y).1 ^ 2 + (Φ.symm y).2 ^ 2 :=
        hΦ_norm_sq _ _
      rw [Φ.apply_symm_apply] at h1
      have hyn := mem_closedBall_zero_iff.mp hy
      nlinarith [norm_nonneg y]
    have h1 : |(Φ.symm y).1| ≤ k := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (Φ.symm y).2]
    have h2 : |(Φ.symm y).2| ≤ k := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (Φ.symm y).1]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hmono_set : ∫ y in closedBall x t ∩ closedBall 0 k, K y ≤ ∫ y in Φ '' S, K y :=
    setIntegral_mono_set hK_int.integrableOn (ae_of_all _ hK_nonneg)
      (ae_of_all _ fun _ hy ↦ hsub hy.2)
  have hpull : ∫ y in Φ '' S, K y = ∫ p in S, K (Φ p) := by
    have hpre : Φ ⁻¹' (Φ '' S) = S := Φ.preimage_image S
    rw [← hΦ_mp.setIntegral_preimage_emb Φ.measurableEmbedding K (Φ '' S), hpre]
  have hKΦ_int : IntegrableOn (fun p : ℝ × ℝ ↦ K (Φ p)) S :=
    ((hΦ_mp.integrable_comp_emb Φ.measurableEmbedding).mpr hK_int).integrableOn
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hKΦ_prod : IntegrableOn (fun p : ℝ × ℝ ↦ K (Φ p)) S (volume.prod volume) :=
    hvol ▸ hKΦ_int
  have hfubini : ∫ p in S, K (Φ p) =
      ∫ v in Icc (-k) k, ∫ u in Icc (-k) k, K (Φ (u, v)) := by
    rw [hvol, ← setIntegral_prod_swap (Icc (-k) k) (Icc (-k) k) (fun p ↦ K (Φ p))]
    exact setIntegral_prod (fun z : ℝ × ℝ ↦ K (Φ z.swap)) hKΦ_prod.swap
  have hint_v : IntegrableOn (fun v : ℝ ↦ ∫ u in Icc (-k) k, K (Φ (u, v))) (Icc (-k) k) := by
    have hKΦ_int' := hKΦ_prod
    rw [IntegrableOn, ← Measure.prod_restrict] at hKΦ_int'
    exact hKΦ_int'.swap.integral_prod_left
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ 12 * Real.sqrt k / Real.sqrt t) (Icc (-k) k) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hbound_v : ∀ v ∈ Icc (-k) k,
      ∫ u in Icc (-k) k, K (Φ (u, v)) ≤ 12 * Real.sqrt k / Real.sqrt t := fun v hv ↦ by
    have hcongr : (fun u ↦ K (Φ (u, v))) =
        fun u ↦ (Real.sqrt (t ^ 2 - (‖x‖ - u) ^ 2 - v ^ 2))⁻¹ := by
      ext u
      dsimp only [K]
      rw [hΦ_dist_sq u v]
      ring_nf
    rw [hcongr]
    exact integral_Icc_inv_sqrt_sub_sq_le hk ht hr_lo hx htx hv
  have houter : ∫ v in Icc (-k) k, ∫ u in Icc (-k) k, K (Φ (u, v)) ≤
      ∫ _ in Icc (-k) k, 12 * Real.sqrt k / Real.sqrt t :=
    setIntegral_mono_on hint_v hconst_int measurableSet_Icc hbound_v
  have hmeas_Icc : volume.real (Icc (-k) k) = 2 * k := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [setIntegral_const, hmeas_Icc, smul_eq_mul] at houter
  calc ∫ y in closedBall x t ∩ closedBall 0 k, K y
      ≤ ∫ y in Φ '' S, K y := hmono_set
    _ = ∫ p in S, K (Φ p) := hpull
    _ = ∫ v in Icc (-k) k, ∫ u in Icc (-k) k, K (Φ (u, v)) := hfubini
    _ ≤ (2 * k) * (12 * Real.sqrt k / Real.sqrt t) := houter
    _ = 24 * k * Real.sqrt k / Real.sqrt t := by ring

private lemma region2_bound {k M_f M_df M_g : ℝ} (hk : 1 ≤ k)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hsupp_f : Function.support f ⊆ closedBall 0 k)
    (hsupp_g : Function.support g ⊆ closedBall 0 k)
    (hMf : 0 ≤ M_f) (hMdf : 0 ≤ M_df) (hMg : 0 ≤ M_g)
    (hf_bd : ∀ y, |f y| ≤ M_f) (hdf_bd : ∀ y, ‖fderiv ℝ f y‖ ≤ M_df) (hg_bd : ∀ y, |g y| ≤ M_g) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      4 * k ≤ t → t - ‖x‖ ≤ 2 * k → ‖x‖ ≤ t + k →
      |wavePoisson2D f g t x -
        ((2 * Real.pi)⁻¹ / (Real.sqrt (t + ‖x‖ + 2 * k) * Real.sqrt (t - ‖x‖ + 2 * k))) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
        D / (Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ)) := by
  set C_ker : ℝ := (2 * Real.pi)⁻¹ * (M_f / (4 * k) + M_df + M_g) * (24 * k * Real.sqrt k)
  set C_ref : ℝ := (2 * Real.pi)⁻¹ * |∫ y : EuclideanSpace ℝ (Fin 2), g y|
  set C₂ : ℝ := C_ker + C_ref
  set W : ℝ := Real.sqrt 3 * (4 * k * Real.sqrt (4 * k))
  have hW_pos : 0 < W := by positivity
  refine ⟨max (C₂ * W) 1, by positivity, fun x t ht htx hxk ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹
  have hK_int_ball : IntegrableOn K (closedBall x t) := by
    simpa [K, smul_eq_mul, mul_one] using
      integrableOn_closedBall_inv_sqrt_smul (F := ℝ) ht_pos (x := x)
        (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  have hK_int_inter : IntegrableOn K (closedBall x t ∩ closedBall 0 k) :=
    hK_int_ball.mono_set inter_subset_left
  have hK_bound := setIntegral_inv_sqrt_inter_closedBall_le hk ht htx hxk
  have hsplit_wave : wavePoisson2D f g t x = wavePoisson2D f 0 t x + wavePoisson2D 0 g t x := by
    have hadd := wavePoisson2D_add hf
      (contDiff_const : ContDiff ℝ 1 (0 : EuclideanSpace ℝ (Fin 2) → ℝ))
      continuous_zero hg t x
    change wavePoisson2D (f + 0) (0 + g) t x =
      wavePoisson2D f 0 t x + wavePoisson2D 0 g t x at hadd
    rwa [add_zero, zero_add] at hadd
  have h_pos_bound : |wavePoisson2D f 0 t x| ≤
      (2 * Real.pi)⁻¹ * (M_f / (4 * k) + M_df) * (24 * k * Real.sqrt k / Real.sqrt t) := by
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      K y * (f y + fderiv ℝ f y (y - x))
    have hH_cont : Continuous fun y ↦ f y + fderiv ℝ f y (y - x) :=
      hf.continuous.add
        ((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_id.sub continuous_const))
    have hH_int_inter : IntegrableOn H (closedBall x t ∩ closedBall 0 k) := by
      refine (integrableOn_closedBall_inv_sqrt_smul (F := ℝ) ht_pos (x := x)
        hH_cont.continuousOn).mono_set inter_subset_left
    have hH_zero : ∀ y ∉ closedBall x t ∩ closedBall 0 k, H y = 0 := fun y hy ↦ by
      by_cases hyx : y ∈ closedBall x t
      · have hyk : y ∉ closedBall 0 k := fun hmem ↦ hy ⟨hyx, hmem⟩
        have hf0 : f y = 0 := Function.notMem_support.mp fun h ↦ hyk (hsupp_f h)
        have hdf0 : fderiv ℝ f y = 0 := fderiv_eq_zero_of_notMem_closedBall hsupp_f hyk
        simp [H, hf0, hdf0]
      · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hyx
        have hle : t ^ 2 - ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
        dsimp only [H, K]
        rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero, zero_mul]
    have hH_eq : ∫ y in closedBall x t, H y = ∫ y in closedBall x t ∩ closedBall 0 k, H y := by
      have h1 : ∫ y in closedBall x t, H y = ∫ y, H y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hH_zero y fun h ↦ hy h.1
      have h2 : ∫ y in closedBall x t ∩ closedBall 0 k, H y = ∫ y, H y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hH_zero
      rw [h1, h2]
    have hH_abs_le : ∀ y ∈ closedBall x t ∩ closedBall 0 k,
        t⁻¹ * |H y| ≤ (M_f / (4 * k) + M_df) * K y := fun y hy ↦ by
      have hyx : ‖x - y‖ ≤ t := by
        have h := mem_closedBall.mp hy.1
        rwa [dist_eq_norm, norm_sub_rev] at h
      have hK0 : 0 ≤ K y := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hlin : |f y + fderiv ℝ f y (y - x)| ≤ M_f + M_df * t := by
        calc |f y + fderiv ℝ f y (y - x)| ≤ |f y| + |fderiv ℝ f y (y - x)| := abs_add_le _ _
          _ ≤ M_f + ‖fderiv ℝ f y‖ * ‖y - x‖ := by
            gcongr
            · exact hf_bd y
            · rw [← Real.norm_eq_abs]
              exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_f + M_df * t := by
            gcongr
            · exact hdf_bd y
            · rwa [norm_sub_rev]
      have ht_inv : t⁻¹ * (M_f + M_df * t) ≤ M_f / (4 * k) + M_df := by
        rw [mul_add, mul_comm t⁻¹ M_f, ← div_eq_mul_inv, mul_comm t⁻¹ _, mul_assoc,
          mul_inv_cancel₀ ht_pos.ne', mul_one]
        gcongr
      calc t⁻¹ * |H y| = t⁻¹ * (K y * |f y + fderiv ℝ f y (y - x)|) := by
            rw [abs_mul, abs_of_nonneg hK0]
        _ = K y * (t⁻¹ * |f y + fderiv ℝ f y (y - x)|) := by ring
        _ ≤ K y * (t⁻¹ * (M_f + M_df * t)) := by gcongr
        _ ≤ K y * (M_f / (4 * k) + M_df) := by gcongr
        _ = (M_f / (4 * k) + M_df) * K y := by ring
    have hint_abs : |∫ y in closedBall x t ∩ closedBall 0 k, H y| ≤
        ∫ y in closedBall x t ∩ closedBall 0 k, |H y| :=
      abs_integral_le_integral_abs
    have hmono : t⁻¹ * ∫ y in closedBall x t ∩ closedBall 0 k, |H y| ≤
        (M_f / (4 * k) + M_df) * ∫ y in closedBall x t ∩ closedBall 0 k, K y := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (hH_int_inter.abs.const_mul t⁻¹)
        (hK_int_inter.const_mul _) (measurableSet_closedBall.inter measurableSet_closedBall)
        hH_abs_le
    rw [wavePoisson2D_zero_right_eq_integral_closedBall f ht_pos x]
    simp_rw [smul_eq_mul]
    simp only [H, K] at hH_eq hint_abs hmono ⊢
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
      abs_of_nonneg (inv_nonneg.mpr ht_pos.le), hH_eq]
    calc (2 * Real.pi)⁻¹ * (t⁻¹ * |∫ y in closedBall x t ∩ closedBall 0 k, H y|)
        ≤ (2 * Real.pi)⁻¹ * (t⁻¹ * ∫ y in closedBall x t ∩ closedBall 0 k, |H y|) := by gcongr
      _ ≤ (2 * Real.pi)⁻¹ * ((M_f / (4 * k) + M_df) *
          ∫ y in closedBall x t ∩ closedBall 0 k, K y) := by gcongr
      _ ≤ (2 * Real.pi)⁻¹ * ((M_f / (4 * k) + M_df) *
          (24 * k * Real.sqrt k / Real.sqrt t)) := by gcongr
      _ = (2 * Real.pi)⁻¹ * (M_f / (4 * k) + M_df) * (24 * k * Real.sqrt k / Real.sqrt t) := by
        ring
  have h_vel_bound : |wavePoisson2D 0 g t x| ≤
      (2 * Real.pi)⁻¹ * M_g * (24 * k * Real.sqrt k / Real.sqrt t) := by
    let Hg : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ K y * g y
    have hHg_int_inter : IntegrableOn Hg (closedBall x t ∩ closedBall 0 k) :=
      (integrableOn_closedBall_inv_sqrt_smul (F := ℝ) ht_pos (x := x)
        hg.continuousOn).mono_set inter_subset_left
    have hHg_zero : ∀ y ∉ closedBall x t ∩ closedBall 0 k, Hg y = 0 := fun y hy ↦ by
      by_cases hyx : y ∈ closedBall x t
      · have hyk : y ∉ closedBall 0 k := fun hmem ↦ hy ⟨hyx, hmem⟩
        have hg0 : g y = 0 := Function.notMem_support.mp fun h ↦ hyk (hsupp_g h)
        simp [Hg, hg0]
      · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hyx
        have hle : t ^ 2 - ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
        dsimp only [Hg, K]
        rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero, zero_mul]
    have hHg_eq : ∫ y in closedBall x t, Hg y = ∫ y in closedBall x t ∩ closedBall 0 k, Hg y := by
      have h1 : ∫ y in closedBall x t, Hg y = ∫ y, Hg y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hHg_zero y fun h ↦ hy h.1
      have h2 : ∫ y in closedBall x t ∩ closedBall 0 k, Hg y = ∫ y, Hg y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hHg_zero
      rw [h1, h2]
    have hmono : ∫ y in closedBall x t ∩ closedBall 0 k, |Hg y| ≤
        M_g * ∫ y in closedBall x t ∩ closedBall 0 k, K y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hHg_int_inter.abs (hK_int_inter.const_mul M_g)
        (measurableSet_closedBall.inter measurableSet_closedBall) fun y _ ↦ ?_
      have hK0 : 0 ≤ K y := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg hK0, mul_comm M_g]
      exact mul_le_mul_of_nonneg_left (hg_bd y) hK0
    rw [wavePoisson2D_zero_eq_integral_closedBall g ht_pos x]
    simp_rw [smul_eq_mul]
    simp only [Hg, K] at hHg_eq hmono ⊢
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹), hHg_eq]
    calc (2 * Real.pi)⁻¹ * |∫ y in closedBall x t ∩ closedBall 0 k, Hg y|
        ≤ (2 * Real.pi)⁻¹ * ∫ y in closedBall x t ∩ closedBall 0 k, |Hg y| := by
          gcongr
          exact abs_integral_le_integral_abs
      _ ≤ (2 * Real.pi)⁻¹ * (M_g * ∫ y in closedBall x t ∩ closedBall 0 k, K y) := by gcongr
      _ ≤ (2 * Real.pi)⁻¹ * (M_g * (24 * k * Real.sqrt k / Real.sqrt t)) := by gcongr
      _ = (2 * Real.pi)⁻¹ * M_g * (24 * k * Real.sqrt k / Real.sqrt t) := by ring
  set a : ℝ := t + ‖x‖ + 2 * k
  set b : ℝ := t - ‖x‖ + 2 * k
  have ha_ge_t : t ≤ a := by linarith [norm_nonneg x]
  have hb_ge_one : 1 ≤ b := by linarith
  have h_ref_bound : |((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
      ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤ C_ref / Real.sqrt t := by
    have hden_ge : Real.sqrt t ≤ Real.sqrt a * Real.sqrt b := by
      calc Real.sqrt t = Real.sqrt t * 1 := (mul_one _).symm
        _ ≤ Real.sqrt a * Real.sqrt b :=
          mul_le_mul (Real.sqrt_le_sqrt ha_ge_t) (Real.one_le_sqrt.mpr hb_ge_one)
            zero_le_one (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) (by positivity)), div_mul_eq_mul_div]
    dsimp only [C_ref]
    exact div_le_div_of_nonneg_left (by positivity) hsqrt_t_pos hden_ge
  have hlhs_le : |wavePoisson2D f g t x -
      ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
        ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤ C₂ / Real.sqrt t := by
    have hsum : (2 * Real.pi)⁻¹ * (M_f / (4 * k) + M_df) * (24 * k * Real.sqrt k / Real.sqrt t) +
        (2 * Real.pi)⁻¹ * M_g * (24 * k * Real.sqrt k / Real.sqrt t) = C_ker / Real.sqrt t := by
      dsimp only [C_ker]
      ring
    calc |wavePoisson2D f g t x -
          ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
            ∫ y : EuclideanSpace ℝ (Fin 2), g y|
        ≤ |wavePoisson2D f g t x| +
            |((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
              ∫ y : EuclideanSpace ℝ (Fin 2), g y| := abs_sub _ _
      _ ≤ (|wavePoisson2D f 0 t x| + |wavePoisson2D 0 g t x|) + C_ref / Real.sqrt t := by
          gcongr
          rw [hsplit_wave]
          exact abs_add_le _ _
      _ ≤ C_ker / Real.sqrt t + C_ref / Real.sqrt t := by
          gcongr
          linarith
      _ = C₂ / Real.sqrt t := by dsimp only [C₂]; ring
  have ha_le_3t : a ≤ 3 * t := by linarith
  have hb_le_4k : b ≤ 4 * k := by linarith
  have hden_pos : 0 < Real.sqrt a * b ^ (3 / 2 : ℝ) := by positivity
  have hden_le : Real.sqrt a * b ^ (3 / 2 : ℝ) ≤ W * Real.sqrt t := by
    rw [rpow_three_halves_eq (by linarith)]
    have ha_sqrt : Real.sqrt a ≤ Real.sqrt 3 * Real.sqrt t := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt ha_le_3t
    have hb_rpow : b * Real.sqrt b ≤ 4 * k * Real.sqrt (4 * k) :=
      mul_le_mul hb_le_4k (Real.sqrt_le_sqrt hb_le_4k) (Real.sqrt_nonneg _) (by positivity)
    calc Real.sqrt a * (b * Real.sqrt b)
        ≤ (Real.sqrt 3 * Real.sqrt t) * (4 * k * Real.sqrt (4 * k)) :=
          mul_le_mul ha_sqrt hb_rpow (by positivity) (by positivity)
      _ = W * Real.sqrt t := by dsimp only [W]; ring
  rw [le_div_iff₀ hden_pos]
  calc |wavePoisson2D f g t x -
        ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| * (Real.sqrt a * b ^ (3 / 2 : ℝ))
      ≤ (C₂ / Real.sqrt t) * (W * Real.sqrt t) :=
        mul_le_mul hlhs_le hden_le hden_pos.le (by positivity)
    _ = C₂ * W := by field_simp [hsqrt_t_pos.ne']
    _ ≤ max (C₂ * W) 1 := le_max_left _ _

end Region2

/-! ### Region 3: deep interior `4 * k ≤ t` and `2 * k ≤ t - ‖x‖` -/

section Region3

private lemma interior_kernel_bounds {k t : ℝ} (hk : 1 ≤ k) (ht : 4 * k ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} (htx : 2 * k ≤ t - ‖x‖)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) k) :
    let a : ℝ := t + ‖x‖ + 2 * k
    let b : ℝ := t - ‖x‖ + 2 * k
    let P : ℝ := a * b
    let Q : ℝ := t ^ 2 - ‖x - y‖ ^ 2
    P / 9 ≤ Q ∧
      (Real.sqrt Q)⁻¹ * t⁻¹ ≤ 6 / (Real.sqrt a * b ^ (3 / 2 : ℝ)) ∧
      |(Real.sqrt Q)⁻¹ - (Real.sqrt P)⁻¹| ≤ 24 * k / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
  intro a b P Q
  have ht_pos : 0 < t := by linarith
  have ha_pos : 0 < a := by linarith [norm_nonneg x]
  have hb_pos : 0 < b := by linarith
  have hP_pos : 0 < P := mul_pos ha_pos hb_pos
  have hy_norm : ‖y‖ ≤ k := mem_closedBall_zero_iff.mp hy
  have htri1 : ‖x - y‖ ≤ ‖x‖ + k := by
    have h := norm_sub_le x y
    linarith
  have htri2 : ‖x‖ - k ≤ ‖x - y‖ := by
    have h := norm_le_norm_sub_add x y
    linarith
  have hplus : a / 2 ≤ t + ‖x - y‖ := by linarith [norm_nonneg x]
  have hminus : b / 4 ≤ t - ‖x - y‖ := by linarith
  have hPQ : P / 9 ≤ Q := by
    have h8 : P / 8 ≤ Q := by
      have hfac : Q = (t + ‖x - y‖) * (t - ‖x - y‖) := by dsimp only [Q]; ring
      rw [hfac]
      calc P / 8 = (a / 2) * (b / 4) := by dsimp only [P]; ring
        _ ≤ (t + ‖x - y‖) * (t - ‖x - y‖) :=
          mul_le_mul hplus hminus (by positivity) (by positivity)
    linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hPQ
  have hsqrtP_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  have hsqrtQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
  have hsqrt_ab : Real.sqrt a * Real.sqrt b = Real.sqrt P :=
    (Real.sqrt_mul ha_pos.le b).symm
  have hsqrt_lb : Real.sqrt P / 3 ≤ Real.sqrt Q := by
    calc Real.sqrt P / 3 = Real.sqrt (P / 9) := by
          rw [Real.sqrt_div hP_pos.le, show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt hPQ
  have hinvQ_t : (Real.sqrt Q)⁻¹ * t⁻¹ ≤ 6 / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
    have hb_le_2t : b ≤ 2 * t := by linarith [norm_nonneg x]
    have ht_inv : t⁻¹ ≤ 2 / b := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht_pos hb_pos]
      linarith
    have hinvQ : (Real.sqrt Q)⁻¹ ≤ 3 / (Real.sqrt a * Real.sqrt b) := by
      rw [hsqrt_ab, inv_eq_one_div, div_le_div_iff₀ hsqrtQ_pos hsqrtP_pos]
      linarith
    rw [rpow_three_halves_eq hb_pos]
    calc (Real.sqrt Q)⁻¹ * t⁻¹ ≤ (3 / (Real.sqrt a * Real.sqrt b)) * (2 / b) :=
          mul_le_mul hinvQ ht_inv (by positivity) (by positivity)
      _ = 6 / (Real.sqrt a * (b * Real.sqrt b)) := by field_simp; ring
  have hdiff_PQ : |P - Q| ≤ 8 * k * a := by
    have hP_eq : P = t ^ 2 + 4 * k * t + 4 * k ^ 2 - ‖x‖ ^ 2 := by
      dsimp only [P, a, b]; ring
    have hPQ_eq : P - Q = 4 * k * t + 4 * k ^ 2 + (‖x - y‖ ^ 2 - ‖x‖ ^ 2) := by
      rw [hP_eq]; dsimp only [Q]; ring
    have hnorm_diff : |‖x - y‖ - ‖x‖| ≤ k := by
      calc |‖x - y‖ - ‖x‖| ≤ ‖(x - y) - x‖ := abs_norm_sub_norm_le _ _
        _ = ‖y‖ := by rw [sub_sub_cancel_left, norm_neg]
        _ ≤ k := hy_norm
    have hsq_diff : |‖x - y‖ ^ 2 - ‖x‖ ^ 2| ≤ k * (2 * ‖x‖ + k) := by
      rw [show ‖x - y‖ ^ 2 - ‖x‖ ^ 2 = (‖x - y‖ - ‖x‖) * (‖x - y‖ + ‖x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul hnorm_diff (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (by positivity)
    calc |P - Q| = |4 * k * t + 4 * k ^ 2 + (‖x - y‖ ^ 2 - ‖x‖ ^ 2)| := by rw [hPQ_eq]
      _ ≤ |4 * k * t + 4 * k ^ 2| + |‖x - y‖ ^ 2 - ‖x‖ ^ 2| := abs_add_le _ _
      _ = 4 * k * t + 4 * k ^ 2 + |‖x - y‖ ^ 2 - ‖x‖ ^ 2| := by
          rw [abs_of_nonneg (by positivity)]
      _ ≤ 4 * k * t + 4 * k ^ 2 + k * (2 * ‖x‖ + k) := by gcongr
      _ = k * (4 * t + 2 * ‖x‖ + 5 * k) := by ring
      _ ≤ k * (8 * (t + ‖x‖ + 2 * k)) := by
          gcongr
          linarith [norm_nonneg x]
      _ = 8 * k * a := by dsimp only [a]; ring
  have hker_diff : |(Real.sqrt Q)⁻¹ - (Real.sqrt P)⁻¹| ≤
      24 * k / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
    have hid : (Real.sqrt Q)⁻¹ - (Real.sqrt P)⁻¹ =
        (P - Q) / (Real.sqrt Q * Real.sqrt P * (Real.sqrt P + Real.sqrt Q)) := by
      have hsq : (Real.sqrt P - Real.sqrt Q) * (Real.sqrt P + Real.sqrt Q) = P - Q := by
        nlinarith [Real.sq_sqrt hP_pos.le, Real.sq_sqrt hQ_pos.le]
      field_simp [hsqrtQ_pos.ne', hsqrtP_pos.ne', (add_pos hsqrtP_pos hsqrtQ_pos).ne']
      linarith
    have hden_ge : (a * b * Real.sqrt a * Real.sqrt b) / 3 ≤
        Real.sqrt Q * Real.sqrt P * (Real.sqrt P + Real.sqrt Q) := by
      have h1 : Real.sqrt P ≤ Real.sqrt P + Real.sqrt Q := le_add_of_nonneg_right hsqrtQ_pos.le
      calc (a * b * Real.sqrt a * Real.sqrt b) / 3
          = (Real.sqrt P / 3) * Real.sqrt P * Real.sqrt P := by
            rw [show a * b * Real.sqrt a * Real.sqrt b = P * (Real.sqrt a * Real.sqrt b) by
              dsimp only [P]; ring, hsqrt_ab]
            have hsq : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP_pos.le
            nlinarith
        _ ≤ Real.sqrt Q * Real.sqrt P * (Real.sqrt P + Real.sqrt Q) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_lb hsqrtP_pos.le) h1
              hsqrtP_pos.le (by positivity)
    rw [hid, abs_div, abs_of_nonneg (mul_nonneg (mul_nonneg hsqrtQ_pos.le hsqrtP_pos.le)
      (add_pos hsqrtP_pos hsqrtQ_pos).le)]
    calc |P - Q| / (Real.sqrt Q * Real.sqrt P * (Real.sqrt P + Real.sqrt Q))
        ≤ (8 * k * a) / ((a * b * Real.sqrt a * Real.sqrt b) / 3) :=
          div_le_div₀ (by positivity) hdiff_PQ (by positivity) hden_ge
      _ = 24 * k / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
          rw [rpow_three_halves_eq hb_pos]
          field_simp [ha_pos.ne', hb_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne',
            (Real.sqrt_pos.mpr hb_pos).ne']
          ring
  exact ⟨hPQ, hinvQ_t, hker_diff⟩

private lemma region3_bound {k M_f M_df M_g : ℝ} (hk : 1 ≤ k)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hsupp_f : Function.support f ⊆ closedBall 0 k)
    (hsupp_g : Function.support g ⊆ closedBall 0 k)
    (hMdf : 0 ≤ M_df)
    (hf_bd : ∀ y, |f y| ≤ M_f) (hdf_bd : ∀ y, ‖fderiv ℝ f y‖ ≤ M_df) (hg_bd : ∀ y, |g y| ≤ M_g) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      4 * k ≤ t → 2 * k ≤ t - ‖x‖ →
      |wavePoisson2D f g t x -
        ((2 * Real.pi)⁻¹ / (Real.sqrt (t + ‖x‖ + 2 * k) * Real.sqrt (t - ‖x‖ + 2 * k))) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
        D / (Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ)) := by
  set V : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) k)
  set C₃ : ℝ := (2 * Real.pi)⁻¹ *
    (6 * M_f + 6 * M_df * k + 24 * k * M_df + 24 * k * M_g) * V
  refine ⟨max C₃ 1, by positivity, fun x t ht htx ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  set a : ℝ := t + ‖x‖ + 2 * k
  set b : ℝ := t - ‖x‖ + 2 * k
  set P : ℝ := a * b
  have ha_pos : 0 < a := by linarith [norm_nonneg x]
  have hb_pos : 0 < b := by linarith
  have hP_pos : 0 < P := mul_pos ha_pos hb_pos
  have hsqrtP_eq : Real.sqrt a * Real.sqrt b = Real.sqrt P := (Real.sqrt_mul ha_pos.le b).symm
  have hden_pos : 0 < Real.sqrt a * b ^ (3 / 2 : ℝ) := by positivity
  have hsub_ball : closedBall (0 : EuclideanSpace ℝ (Fin 2)) k ⊆ closedBall x t := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    have h := norm_sub_le x y
    have hy' := mem_closedBall_zero_iff.mp hy
    linarith
  have hcont_invQ : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹)
      (closedBall 0 k) := by
    refine ContinuousOn.inv₀ ?_ fun y hy ↦ ?_
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.sub continuous_id).norm.pow 2))).continuousOn
    · have hPQ := (interior_kernel_bounds hk ht htx hy).1
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hPQ)).ne'
  have hsplit_wave : wavePoisson2D f g t x = wavePoisson2D f 0 t x + wavePoisson2D 0 g t x := by
    have hadd := wavePoisson2D_add hf
      (contDiff_const : ContDiff ℝ 1 (0 : EuclideanSpace ℝ (Fin 2) → ℝ))
      continuous_zero hg t x
    change wavePoisson2D (f + 0) (0 + g) t x =
      wavePoisson2D f 0 t x + wavePoisson2D 0 g t x at hadd
    rwa [add_zero, zero_add] at hadd
  have hg_int_eq : ∫ y : EuclideanSpace ℝ (Fin 2), g y = ∫ y in closedBall 0 k, g y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      Function.notMem_support.mp fun h ↦ hy (hsupp_g h)).symm
  have h_vel_diff : |wavePoisson2D 0 g t x -
      ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
        ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
      (2 * Real.pi)⁻¹ * (24 * k * M_g) * V / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
    let Hg : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * g y
    let Hg₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (Real.sqrt P)⁻¹ * g y
    have hHg_zero : ∀ y ∉ closedBall 0 k, Hg y = 0 := fun y hy ↦ by
      simp [Hg, Function.notMem_support.mp fun h ↦ hy (hsupp_g h)]
    have hHg_eq : ∫ y in closedBall x t, Hg y = ∫ y in closedBall 0 k, Hg y := by
      have h1 : ∫ y in closedBall x t, Hg y = ∫ y, Hg y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
          hHg_zero y fun hmem ↦ hy (hsub_ball hmem)
      have h2 : ∫ y in closedBall 0 k, Hg y = ∫ y, Hg y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hHg_zero
      rw [h1, h2]
    have hHg_int : IntegrableOn Hg (closedBall 0 k) :=
      (hcont_invQ.mul hg.continuousOn).integrableOn_compact (isCompact_closedBall 0 k)
    have hHg₀_int : IntegrableOn Hg₀ (closedBall 0 k) :=
      (continuousOn_const.mul hg.continuousOn).integrableOn_compact (isCompact_closedBall 0 k)
    have href_eq : ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
        ∫ y : EuclideanSpace ℝ (Fin 2), g y =
        (2 * Real.pi)⁻¹ * ∫ y in closedBall 0 k, Hg₀ y := by
      rw [hsqrtP_eq, hg_int_eq]
      dsimp only [Hg₀]
      rw [integral_const_mul, div_eq_mul_inv, mul_assoc]
    have hsub_int : |∫ y in closedBall 0 k, (Hg y - Hg₀ y)| ≤
        (24 * k * M_g / (Real.sqrt a * b ^ (3 / 2 : ℝ))) * V := by
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun y hy ↦ ?_
      have hker : |(Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹| ≤
          24 * k / (Real.sqrt a * b ^ (3 / 2 : ℝ)) :=
        (interior_kernel_bounds hk ht htx hy).2.2
      rw [Real.norm_eq_abs, show Hg y - Hg₀ y =
          ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹) * g y by
        dsimp only [Hg, Hg₀]; ring, abs_mul]
      exact (mul_le_mul hker (hg_bd y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [wavePoisson2D_zero_eq_integral_closedBall g ht_pos x]
    simp_rw [smul_eq_mul]
    rw [show (fun y ↦ (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * g y) = Hg from rfl,
      hHg_eq, href_eq, ← mul_sub, ← integral_sub hHg_int hHg₀_int, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
    calc (2 * Real.pi)⁻¹ * |∫ y in closedBall 0 k, Hg y - Hg₀ y|
        ≤ (2 * Real.pi)⁻¹ * ((24 * k * M_g / (Real.sqrt a * b ^ (3 / 2 : ℝ))) * V) := by
          gcongr
      _ = (2 * Real.pi)⁻¹ * (24 * k * M_g) * V / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by ring
  have h_pos_bound : |wavePoisson2D f 0 t x| ≤
      (2 * Real.pi)⁻¹ * (6 * M_f + 6 * M_df * k + 24 * k * M_df) * V /
        (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
    let Hf : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      t⁻¹ * ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * (f y + fderiv ℝ f y (y - x)))
    let H₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      (Real.sqrt P)⁻¹ * t⁻¹ * fderiv ℝ f y x
    have hHf_zero : ∀ y ∉ closedBall 0 k, Hf y = 0 := fun y hy ↦ by
      have hf0 : f y = 0 := Function.notMem_support.mp fun h ↦ hy (hsupp_f h)
      have hdf0 : fderiv ℝ f y = 0 := fderiv_eq_zero_of_notMem_closedBall hsupp_f hy
      simp [Hf, hf0, hdf0]
    have hHf_eq : t⁻¹ * ∫ y in closedBall x t,
        (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * (f y + fderiv ℝ f y (y - x)) =
        ∫ y in closedBall 0 k, Hf y := by
      rw [← integral_const_mul]
      have h1 : ∫ y in closedBall x t, Hf y = ∫ y, Hf y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
          hHf_zero y fun hmem ↦ hy (hsub_ball hmem)
      have h2 : ∫ y in closedBall 0 k, Hf y = ∫ y, Hf y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hHf_zero
      rw [h1, h2]
    have hf_cpt : HasCompactSupport f := hasCompactSupport_of_support_subset_closedBall hsupp_f
    have hH₀_zero : ∀ y ∉ closedBall 0 k, H₀ y = 0 := fun y hy ↦ by
      simp [H₀, fderiv_eq_zero_of_notMem_closedBall hsupp_f hy]
    have hH₀_integral : ∫ y in closedBall 0 k, H₀ y = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hH₀_zero]
      dsimp only [H₀]
      rw [integral_const_mul, integral_fderiv_apply_eq_zero_of_hasCompactSupport hf hf_cpt x,
        mul_zero]
    have hHf_cont : ContinuousOn Hf (closedBall 0 k) :=
      (continuousOn_const.mul (hcont_invQ.mul (hf.continuous.continuousOn.add
        (((hf.continuous_fderiv one_ne_zero).clm_apply
          (continuous_id.sub continuous_const)).continuousOn))))
    have hH₀_cont : ContinuousOn H₀ (closedBall 0 k) :=
      continuousOn_const.mul
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have hHf_int : IntegrableOn Hf (closedBall 0 k) :=
      hHf_cont.integrableOn_compact (isCompact_closedBall 0 k)
    have hH₀_int : IntegrableOn H₀ (closedBall 0 k) :=
      hH₀_cont.integrableOn_compact (isCompact_closedBall 0 k)
    have hadd_eq : ∫ y in closedBall 0 k, Hf y = ∫ y in closedBall 0 k, (Hf y + H₀ y) := by
      rw [integral_add hHf_int hH₀_int, hH₀_integral, add_zero]
    have h_x_div_t : ‖t⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_le_one₀ ht_pos]
      linarith
    have hsum_bd : |∫ y in closedBall 0 k, (Hf y + H₀ y)| ≤
        ((6 * M_f + 6 * M_df * k + 24 * k * M_df) / (Real.sqrt a * b ^ (3 / 2 : ℝ))) * V := by
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun y hy ↦ ?_
      have hker1 : (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹ ≤
          6 / (Real.sqrt a * b ^ (3 / 2 : ℝ)) :=
        (interior_kernel_bounds hk ht htx hy).2.1
      have hker2 : |(Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹| ≤
          24 * k / (Real.sqrt a * b ^ (3 / 2 : ℝ)) :=
        (interior_kernel_bounds hk ht htx hy).2.2
      have hy_norm : ‖y‖ ≤ k := mem_closedBall_zero_iff.mp hy
      have hid : Hf y + H₀ y =
          ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * f y +
            ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * fderiv ℝ f y y -
            ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹) *
              fderiv ℝ f y (t⁻¹ • x) := by
        have hlin1 : fderiv ℝ f y (y - x) = fderiv ℝ f y y - fderiv ℝ f y x := by
          rw [map_sub]
        have hlin2 : fderiv ℝ f y (t⁻¹ • x) = t⁻¹ * fderiv ℝ f y x := by
          rw [map_smul, smul_eq_mul]
        dsimp only [Hf, H₀]
        rw [hlin1, hlin2]
        ring
      have ht1 : |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * f y| ≤
          (6 * M_f) / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (inv_nonneg.mpr ht_pos.le))]
        exact (mul_le_mul hker1 (hf_bd y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * fderiv ℝ f y y| ≤
          (6 * M_df * k) / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (inv_nonneg.mpr ht_pos.le))]
        have hfy : |fderiv ℝ f y y| ≤ M_df * k := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hdf_bd y) hy_norm
            (norm_nonneg _) hMdf)
        exact (mul_le_mul hker1 hfy (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have ht3 : |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹) *
          fderiv ℝ f y (t⁻¹ • x)| ≤ (24 * k * M_df) / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
        rw [abs_mul]
        have hfx : |fderiv ℝ f y (t⁻¹ • x)| ≤ M_df := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul (hdf_bd y) h_x_div_t (norm_nonneg _) hMdf).trans_eq (mul_one _))
        exact (mul_le_mul hker2 hfx (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [Real.norm_eq_abs, hid]
      calc |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * f y +
              ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * fderiv ℝ f y y -
              ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹) *
                fderiv ℝ f y (t⁻¹ • x)|
          ≤ |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * f y +
              ((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * fderiv ℝ f y y| +
              |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹) *
                fderiv ℝ f y (t⁻¹ • x)| := abs_sub _ _
        _ ≤ (|((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * f y| +
              |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ * t⁻¹) * fderiv ℝ f y y|) +
              |((Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ - (Real.sqrt P)⁻¹) *
                fderiv ℝ f y (t⁻¹ • x)| := by gcongr; exact abs_add_le _ _
        _ ≤ ((6 * M_f) / (Real.sqrt a * b ^ (3 / 2 : ℝ)) +
              (6 * M_df * k) / (Real.sqrt a * b ^ (3 / 2 : ℝ))) +
              (24 * k * M_df) / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by gcongr
        _ = (6 * M_f + 6 * M_df * k + 24 * k * M_df) / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
          ring
    rw [wavePoisson2D_zero_right_eq_integral_closedBall f ht_pos x]
    simp_rw [smul_eq_mul]
    rw [hHf_eq, hadd_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
    calc (2 * Real.pi)⁻¹ * |∫ y in closedBall 0 k, Hf y + H₀ y|
        ≤ (2 * Real.pi)⁻¹ * (((6 * M_f + 6 * M_df * k + 24 * k * M_df) /
            (Real.sqrt a * b ^ (3 / 2 : ℝ))) * V) := by gcongr
      _ = (2 * Real.pi)⁻¹ * (6 * M_f + 6 * M_df * k + 24 * k * M_df) * V /
            (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by ring
  calc |wavePoisson2D f g t x -
        ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y|
      = |wavePoisson2D f 0 t x + (wavePoisson2D 0 g t x -
          ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
            ∫ y : EuclideanSpace ℝ (Fin 2), g y)| := by rw [hsplit_wave, add_sub_assoc]
    _ ≤ |wavePoisson2D f 0 t x| + |wavePoisson2D 0 g t x -
          ((2 * Real.pi)⁻¹ / (Real.sqrt a * Real.sqrt b)) *
            ∫ y : EuclideanSpace ℝ (Fin 2), g y| := abs_add_le _ _
    _ ≤ (2 * Real.pi)⁻¹ * (6 * M_f + 6 * M_df * k + 24 * k * M_df) * V /
          (Real.sqrt a * b ^ (3 / 2 : ℝ)) +
        (2 * Real.pi)⁻¹ * (24 * k * M_g) * V / (Real.sqrt a * b ^ (3 / 2 : ℝ)) :=
        add_le_add h_pos_bound h_vel_diff
    _ = C₃ / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by dsimp only [C₃]; ring
    _ ≤ max C₃ 1 / (Real.sqrt a * b ^ (3 / 2 : ℝ)) := by
        exact div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le

end Region3

/-! ### Main linear wave decay estimate and non-vacuity witnesses -/

section MainEstimate

/-- **Hörmander–Lindblad–IKTW linear wave decay estimate** for planar waves with compactly
supported initial data: if `k ≥ 1`, `f ∈ C¹(ℝ², ℝ)`, and `g ∈ C⁰(ℝ², ℝ)` are supported inside
`closedBall 0 k`, then there exists `D₂ > 0` such that on the forward light cone
`0 ≤ t`, `‖x‖ ≤ t + k`,
`|wavePoisson2D f g t x - ((2π)⁻¹ / (√(t + ‖x‖ + 2k) * √(t - ‖x‖ + 2k))) * ∫ g| ≤`
`  D₂ / (√(t + ‖x‖ + 2k) * (t - ‖x‖ + 2k)^(3/2))`. -/
theorem abs_wavePoisson2D_sub_le_of_support_subset {k : ℝ} (hk : 1 ≤ k)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hsupp_f : Function.support f ⊆ closedBall 0 k)
    (hsupp_g : Function.support g ⊆ closedBall 0 k) :
    ∃ D₂ : ℝ, 0 < D₂ ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ t + k →
      |wavePoisson2D f g t x -
        ((2 * Real.pi)⁻¹ / (Real.sqrt (t + ‖x‖ + 2 * k) * Real.sqrt (t - ‖x‖ + 2 * k))) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
        D₂ / (Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ)) := by
  obtain ⟨M_f, hMf, hf_bd⟩ := exists_bound_of_continuous_of_support_subset hf.continuous hsupp_f
  have hsupp_df : Function.support (fderiv ℝ f) ⊆ closedBall 0 k := by
    intro y hy
    by_contra hnot
    exact hy (fderiv_eq_zero_of_notMem_closedBall hsupp_f hnot)
  obtain ⟨M_df, hMdf, hdf_bd⟩ :=
    exists_bound_of_continuous_of_support_subset (hf.continuous_fderiv one_ne_zero) hsupp_df
  obtain ⟨M_g, hMg, hg_bd⟩ := exists_bound_of_continuous_of_support_subset hg hsupp_g
  obtain ⟨D₁_reg, hD₁_pos, hreg1⟩ := region1_bound hk hf hg
  obtain ⟨D₂_reg, hD₂_pos, hreg2⟩ :=
    region2_bound hk hf hg hsupp_f hsupp_g hMf hMdf hMg hf_bd hdf_bd hg_bd
  obtain ⟨D₃_reg, hD₃_pos, hreg3⟩ :=
    region3_bound hk hf hg hsupp_f hsupp_g hMdf hf_bd hdf_bd hg_bd
  refine ⟨max D₁_reg (max D₂_reg D₃_reg), lt_of_lt_of_le hD₁_pos (le_max_left _ _),
    fun x t ht0 hxk ↦ ?_⟩
  have hden_pos : 0 < Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ) := by
    have h1 : 0 < t + ‖x‖ + 2 * k := by linarith [norm_nonneg x]
    have h2 : 0 < t - ‖x‖ + 2 * k := by linarith
    positivity
  rcases le_or_gt t (4 * k) with ht1 | ht1
  · exact (hreg1 x t ht0 ht1 hxk).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le)
  · rcases le_or_gt (t - ‖x‖) (2 * k) with htx | htx
    · exact (hreg2 x t ht1.le htx hxk).trans
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hden_pos.le)
    · exact (hreg3 x t ht1.le htx.le).trans
        (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hden_pos.le)

/-- Existential-constant form of `PlanarWave.abs_wavePoisson2D_sub_le_of_support_subset`, providing
positive constants `D₁ > 0` and `D₂ > 0` for compactly supported `C¹ × C⁰` planar wave data. -/
theorem exists_abs_wavePoisson2D_sub_le_of_support_subset {k : ℝ} (hk : 1 ≤ k)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hsupp_f : Function.support f ⊆ closedBall 0 k)
    (hsupp_g : Function.support g ⊆ closedBall 0 k) :
    ∃ D₁ > 0, ∃ D₂ > 0, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ t + k →
      |wavePoisson2D f g t x -
        (D₁ / (Real.sqrt (t + ‖x‖ + 2 * k) * Real.sqrt (t - ‖x‖ + 2 * k))) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
        D₂ / (Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ)) :=
  ⟨(2 * Real.pi)⁻¹, by positivity,
    abs_wavePoisson2D_sub_le_of_support_subset hk hf hg hsupp_f hsupp_g⟩

/-- Smooth bump instantiation of the Hörmander–Lindblad–IKTW linear wave decay estimate: for any
`ContDiffBump` pair `(b₁, b₂)` centered at `0` with outer radii at most `k ≥ 1`, taking `f = b₁`
and `g = b₂.normed volume` gives `∫ g = 1` and the decay estimate with simplified reference
term. -/
theorem abs_wavePoisson2D_sub_le_of_contDiffBump {k : ℝ} (hk : 1 ≤ k)
    (b₁ b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hb₁ : b₁.rOut ≤ k) (hb₂ : b₂.rOut ≤ k) :
    ∃ D₂ : ℝ, 0 < D₂ ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ t + k →
      |wavePoisson2D (b₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (b₂.normed volume) t x -
        (2 * Real.pi)⁻¹ / (Real.sqrt (t + ‖x‖ + 2 * k) * Real.sqrt (t - ‖x‖ + 2 * k))| ≤
        D₂ / (Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ)) := by
  have hf : ContDiff ℝ 1 (b₁ : EuclideanSpace ℝ (Fin 2) → ℝ) := b₁.contDiff
  have hg : Continuous (b₂.normed volume) := b₂.continuous_normed
  have hsupp_f : Function.support (b₁ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ closedBall 0 k := by
    rw [b₁.support_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall hb₁)
  have hsupp_g : Function.support (b₂.normed volume) ⊆ closedBall 0 k := by
    rw [b₂.support_normed_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall hb₂)
  simpa only [b₂.integral_normed, mul_one] using
    abs_wavePoisson2D_sub_le_of_support_subset hk hf hg hsupp_f hsupp_g

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist smooth compactly
supported functions `f, g` supported inside `closedBall 0 1` with `f 0 = 1` and `∫ g > 0`
jointly satisfying every hypothesis and conclusion of
`PlanarWave.abs_wavePoisson2D_sub_le_of_support_subset` at `k = 1`. -/
theorem exists_wavePoisson2D_linearEstimate_witness :
    ∃ f g : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 f ∧ Continuous g ∧
      Function.support f ⊆ closedBall 0 1 ∧ Function.support g ⊆ closedBall 0 1 ∧
      (0 : ℝ) < ∫ y : EuclideanSpace ℝ (Fin 2), g y ∧ f 0 = 1 ∧
      ∃ D₂ : ℝ, 0 < D₂ ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ t + 1 →
        |wavePoisson2D f g t x -
          ((2 * Real.pi)⁻¹ / (Real.sqrt (t + ‖x‖ + 2 * 1) * Real.sqrt (t - ‖x‖ + 2 * 1))) *
            ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
          D₂ / (Real.sqrt (t + ‖x‖ + 2 * 1) * (t - ‖x‖ + 2 * 1) ^ (3 / 2 : ℝ)) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hsupp_f : Function.support (b : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ closedBall 0 1 := by
    rw [b.support_eq]
    exact ball_subset_closedBall
  have hsupp_g : Function.support (b.normed volume) ⊆ closedBall 0 1 := by
    rw [b.support_normed_eq]
    exact ball_subset_closedBall
  refine ⟨b, b.normed volume, b.contDiff, b.continuous_normed, hsupp_f, hsupp_g,
    by rw [b.integral_normed]; positivity,
    b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),
    abs_wavePoisson2D_sub_le_of_support_subset le_rfl b.contDiff b.continuous_normed
      hsupp_f hsupp_g⟩

end MainEstimate

end PlanarWave

end
