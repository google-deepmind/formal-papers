module

public import PaperLib.Dynamics.Meromorphic.PoleTracts

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Koebe Distortion Geometry, Inverse Branches, and Pole-Series Exponents

This module establishes the quantitative geometric and analytic estimates on pole tracts of
functions in the Eremenko–Lyubich class $\mathcal{B}$, culminating in universal $t = 2$
summability and $[0, 2]$ bounds on all pole-series critical exponents:

1. The zero-avoidance threshold `Dynamics.zeroAvoidanceThreshold` ($R_{\mathrm{zero}}$) and Koebe
   quarter / growth / scale / modulus bounds (`Dynamics.ball_subset_poleTract`,
   `Dynamics.poleTract_subset_ball`, `Dynamics.poleScale_le_four_mul_norm`,
   `Dynamics.norm_sub_le_of_mem_poleTract_le`, `Dynamics.norm_mem_poleTract_bounds`, corresponding
   to Mayer–Urbański Lemma 3.2 and Equations (3.7)–(3.10)).
2. Two-sided forward derivative distortion (`Dynamics.norm_deriv_meroEval_bounds_on_poleTract`) and
   construction, disjointness, exhaustion, uniqueness, and derivative bounds of the $m_a$
   holomorphic inverse branches onto $U_f(a, R) \setminus \{a\}$ over any simply connected open
   subset $V \subseteq \{|w| > R\}$ (`Dynamics.exists_poleTract_inverse_branches` and
   `Dynamics.norm_deriv_inverse_branch_bounds`, Mayer–Urbański Equations (3.5), (3.11)–(3.12)).
3. Universal logarithmic area-integral summability
   `Dynamics.summable_poleScale_div_norm_mul_log_sq`
   ($\sum_{a \in \mathcal{P}(f) \setminus \{0\}} (\sigma_f(a) / (|a| \log |a|))^2 < \infty$),
   summability of `Dynamics.poleSeriesSummable` for $t \ge 2$ (`Dynamics.poleSeriesSummable_two`,
   `Dynamics.poleSeriesSummable_of_two_le`), upward exponent monotonicity
   (`Dynamics.poleSeriesSummable_mono_exponent`), and the $[0, 2]$ critical-exponent bounds
   (`Dynamics.poleSeriesCriticalExponentOn_mem_Icc`,
   `Dynamics.poleSeriesCriticalExponentLE_mem_Icc`,
   `Dynamics.poleSeriesCriticalExponent_mem_Icc`).

## Main declarations

* `Dynamics.zeroAvoidanceThreshold`, `Dynamics.zero_notMem_poleTract_zeroAvoidanceThreshold`
* `Dynamics.ball_subset_poleTract`, `Dynamics.poleTract_subset_ball`,
  `Dynamics.poleScale_le_four_mul_norm`, `Dynamics.norm_sub_le_of_mem_poleTract_le`,
  `Dynamics.norm_mem_poleTract_bounds`
* `Dynamics.norm_deriv_meroEval_bounds_on_poleTract`,
  `Dynamics.exists_poleTract_inverse_branches`, `Dynamics.norm_deriv_inverse_branch_bounds`
* `Dynamics.summable_poleScale_div_norm_mul_log_sq`, `Dynamics.poleSeriesSummable_two`,
  `Dynamics.poleSeriesSummable_of_two_le`, `Dynamics.poleSeriesSummable_mono_exponent`,
  `Dynamics.poleSeriesCriticalExponentOn_mem_Icc`,
  `Dynamics.poleSeriesCriticalExponentLE_mem_Icc`,
  `Dynamics.poleSeriesCriticalExponent_mem_Icc`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open Filter MeasureTheory Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal NNReal Real

/-! ### Section 2.4: Koebe Distortion Geometry and Zero-Avoidance Scale Bound -/

section KoebeGeometry

/-- The zero-avoidance threshold $R_{\mathrm{zero}}(f, R_0)$: equals $R_0$ when $0 \in
\mathcal{P}(f)$, and $\max(R_0, \|f_{\mathrm{nf}}(0)\|)$ otherwise. -/
noncomputable def zeroAvoidanceThreshold (f : ℂ → ℂ) (R₀ : ℝ) : ℝ :=
  if 0 < poleMultiplicity f 0 then R₀ else max R₀ ‖meroEval f 0‖

/-- Definitional formula for `Dynamics.zeroAvoidanceThreshold`. -/
theorem zeroAvoidanceThreshold_def (f : ℂ → ℂ) (R₀ : ℝ) :
    zeroAvoidanceThreshold f R₀ =
      if 0 < poleMultiplicity f 0 then R₀ else max R₀ ‖meroEval f 0‖ := by rfl

/-- Evaluation formula for `Dynamics.zeroAvoidanceThreshold`. -/
@[simp, grind =] theorem zeroAvoidanceThreshold_apply (f : ℂ → ℂ) (R₀ : ℝ) :
    zeroAvoidanceThreshold f R₀ =
      if 0 < poleMultiplicity f 0 then R₀ else max R₀ ‖meroEval f 0‖ := by rfl

/-- `R₀ ≤ zeroAvoidanceThreshold f R₀` always holds. -/
theorem le_zeroAvoidanceThreshold (f : ℂ → ℂ) (R₀ : ℝ) :
    R₀ ≤ zeroAvoidanceThreshold f R₀ := by
  rw [zeroAvoidanceThreshold_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- `zeroAvoidanceThreshold f R₀` is strictly positive whenever `R₀ > 0`. -/
theorem zeroAvoidanceThreshold_pos (f : ℂ → ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    0 < zeroAvoidanceThreshold f R₀ :=
  hR₀.trans_le (le_zeroAvoidanceThreshold f R₀)

private lemma isSchlicht_rescaled_tract {Φ : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball 0 r)) (hΦ_inj : InjOn Φ (Metric.ball 0 r))
    (hΦ_0 : Φ 0 = a) (hd0 : deriv Φ 0 ≠ 0) :
    Complex.IsSchlicht (fun ξ ↦ (Φ ((r : ℂ) * ξ) - a) / ((r : ℂ) * deriv Φ 0)) := by
  let c : ℂ := (r : ℂ) * deriv Φ 0
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc_ne : c ≠ 0 := mul_ne_zero hr_ne hd0
  have hmaps : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * ξ ∈ Metric.ball (0 : ℂ) r := fun ξ hξ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [mem_ball_zero_iff.mp hξ]
  have hhd0 : HasDerivAt (fun ξ : ℂ ↦ (Φ ((r : ℂ) * ξ) - a) / c) 1 0 := by
    have hd_in : HasDerivAt (fun ξ : ℂ ↦ (r : ℂ) * ξ) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have hd_Φ : HasDerivAt Φ (deriv Φ 0) ((r : ℂ) * 0) := by
      rw [mul_zero]; exact (hΦ_an 0 (mem_ball_self hr)).differentiableAt.hasDerivAt
    have hd_sub := (hd_Φ.comp 0 hd_in).sub_const a
    exact (hd_sub.div_const c).congr_deriv (by rw [mul_comm (deriv Φ 0)]; exact div_self hc_ne)
  refine Complex.isSchlicht_iff.mpr ⟨?_, ?_, ?_, hhd0.deriv⟩
  · intro ξ hξ
    have hd_in : DifferentiableAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) ξ :=
      differentiableAt_id.const_mul (r : ℂ)
    have hd_out := (hΦ_an _ (hmaps ξ hξ)).differentiableAt.comp ξ hd_in
    exact ((hd_out.sub_const a).div_const c).differentiableWithinAt
  · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
    have h1 := sub_eq_sub_iff_sub_eq_sub.mp ((div_left_inj₀ hc_ne).mp heq) |> fun _ ↦
      sub_left_inj.mp ((div_left_inj₀ hc_ne).mp heq)
    exact mul_left_cancel₀ hr_ne (hΦ_inj (hmaps ξ₁ hξ₁) (hmaps ξ₂ hξ₂) h1)
  · simp [hΦ_0]

/-- **Koebe one-quarter inner disk for pole tracts.** For `f ∈ B`, `R₀ > 0` with
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`, any pole `a ∈ meromorphicPoles f` of
multiplicity `m = poleMultiplicity f a`, and any `R ≥ R₀`,
`Metric.ball a (1 / 4 * R ^ (-1 / m) * poleScale f a) ⊆ poleTract f a R`. -/
theorem ball_subset_poleTract {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    Metric.ball a (1 / 4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) ⊆
      poleTract f a R := by
  set m := poleMultiplicity f a
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (mem_meromorphicPoles_iff.mp ha)
  obtain ⟨_, Φ, _, hΦ_an, _, _, _, hΦ_0, _, hΦ_norm, hbij, _⟩ :=
    exists_poleTract_biholomorphism hf hR₀ hS ha
  have hR_pos : 0 < R := hR₀.trans_le hR
  let r_R : ℝ := R ^ (-1 / (m : ℝ))
  have hrR_pos : 0 < r_R := Real.rpow_pos_of_pos hR_pos _
  have hrR_le : r_R ≤ R₀ ^ (-1 / (m : ℝ)) := by
    rcases eq_or_lt_of_le hR with rfl | hlt
    · exact le_rfl
    · exact (Real.rpow_lt_rpow_of_neg hR₀ hlt (div_neg_of_neg_of_pos (by norm_num) hm_pos)).le
  have hDR_sub : Metric.ball (0 : ℂ) r_R ⊆ Metric.ball 0 (R₀ ^ (-1 / (m : ℝ))) :=
    ball_subset_ball hrR_le
  have hbij_Φ := (hbij R hR).2
  have hd0_ne : deriv Φ 0 ≠ 0 :=
    norm_ne_zero_iff.mp (hΦ_norm ▸ (poleScale_pos hf.meromorphicOn ha).ne')
  have hsch := isSchlicht_rescaled_tract hrR_pos (hΦ_an.mono hDR_sub)
    (hbij_Φ.injOn) hΦ_0 hd0_ne
  let c : ℂ := (r_R : ℂ) * deriv Φ 0
  have hc_norm : ‖c‖ = r_R * poleScale f a := by
    dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrR_pos.le, hΦ_norm]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp
    (hc_norm ▸ mul_ne_zero hrR_pos.ne' (poleScale_pos hf.meromorphicOn ha).ne')
  intro z hz
  have hw_ball : (z - a) / c ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff, norm_div, hc_norm]
    rw [mem_ball, dist_eq_norm] at hz
    have hden_pos : 0 < r_R * poleScale f a :=
      mul_pos hrR_pos (poleScale_pos hf.meromorphicOn ha)
    exact (div_lt_iff₀ hden_pos).mpr (by linarith)
  obtain ⟨ξ, hξ, hξ_eq⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht hsch hw_ball
  dsimp only at hξ_eq
  have hz_eq : Φ ((r_R : ℂ) * ξ) = z := by
    have h1 := (div_left_inj₀ hc_ne).mp hξ_eq
    linear_combination h1
  have hu_mem : (r_R : ℂ) * ξ ∈ Metric.ball (0 : ℂ) r_R := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrR_pos.le]
    nlinarith [mem_ball_zero_iff.mp hξ]
  exact hz_eq ▸ hbij_Φ.mapsTo hu_mem

/-- **Koebe growth outer disk for pole tracts.** For `f ∈ B`, `R₀ > 0` with
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`, any pole `a ∈ meromorphicPoles f` of
multiplicity `m = poleMultiplicity f a`, and any `R ≥ 2 ^ m * R₀`,
`poleTract f a R ⊆ Metric.ball a (4 * R ^ (-1 / m) * poleScale f a)`. -/
theorem poleTract_subset_ball {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : (2 : ℝ) ^ poleMultiplicity f a * R₀ ≤ R) :
    poleTract f a R ⊆
      Metric.ball a (4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) := by
  set m := poleMultiplicity f a
  have hm_pos_nat : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hm_ne_r : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hR₀_le_R : R₀ ≤ R := (by nlinarith : R₀ ≤ (2 : ℝ) ^ m * R₀).trans hR
  have hR_pos : 0 < R := hR₀.trans_le hR₀_le_R
  obtain ⟨_, Φ, _, hΦ_an, _, _, _, hΦ_0, _, hΦ_norm, hbij, _⟩ :=
    exists_poleTract_biholomorphism hf hR₀ hS ha
  let r₀ : ℝ := R₀ ^ (-1 / (m : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hR₀ _
  have hd0_ne : deriv Φ 0 ≠ 0 :=
    norm_ne_zero_iff.mp (hΦ_norm ▸ (poleScale_pos hf.meromorphicOn ha).ne')
  have hsch := isSchlicht_rescaled_tract hr₀_pos hΦ_an (hbij R₀ le_rfl).2.injOn hΦ_0 hd0_ne
  let c : ℂ := (r₀ : ℂ) * deriv Φ 0
  have hc_norm : ‖c‖ = r₀ * poleScale f a := by
    dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, hΦ_norm]
  intro z hz
  obtain ⟨u, hu, rfl⟩ := (hbij R hR₀_le_R).2.surjOn hz
  have hu_lt : ‖u‖ < R ^ (-1 / (m : ℝ)) := mem_ball_zero_iff.mp hu
  have hrR_le_half : R ^ (-1 / (m : ℝ)) ≤ r₀ / 2 := by
    have hle1 : R ^ (-1 / (m : ℝ)) ≤ ((2 : ℝ) ^ m * R₀) ^ (-1 / (m : ℝ)) := by
      rcases eq_or_lt_of_le hR with rfl | hlt
      · exact le_rfl
      · exact (Real.rpow_lt_rpow_of_neg (by positivity) hlt
          (div_neg_of_neg_of_pos (by norm_num) hm_pos)).le
    have hpow2 : ((2 : ℝ) ^ m * R₀) ^ (-1 / (m : ℝ)) = r₀ / 2 := by
      rw [Real.mul_rpow (by positivity) hR₀.le, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul (by norm_num)]
      have hexp : (m : ℝ) * (-1 / (m : ℝ)) = -1 := by field_simp [hm_ne_r]
      rw [hexp, Real.rpow_neg_one]; dsimp [r₀]; ring
    exact hpow2 ▸ hle1
  let ξ : ℂ := u / (r₀ : ℂ)
  have hξ_norm : ‖ξ‖ = ‖u‖ / r₀ := by
    dsimp [ξ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
  have hξ_half : ‖ξ‖ < 1 / 2 := by
    rw [hξ_norm, div_lt_iff₀ hr₀_pos]; linarith
  have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith
  have hgrowth := (Complex.norm_bounds_of_isSchlicht hsch hξ_ball).2
  have hmul_ξ : (r₀ : ℂ) * ξ = u := mul_div_cancel₀ u (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
  rw [hmul_ξ, norm_div, hc_norm] at hgrowth
  have hc_pos : 0 < r₀ * poleScale f a := mul_pos hr₀_pos (poleScale_pos hf.meromorphicOn ha)
  have hsub_le : ‖Φ u - a‖ ≤ ‖ξ‖ / (1 - ‖ξ‖) ^ 2 * (r₀ * poleScale f a) :=
    (div_le_iff₀ hc_pos).mp hgrowth
  have h1_sub : 1 / 2 < 1 - ‖ξ‖ := by linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - ‖ξ‖) ^ 2 := by nlinarith
  have hquot_le : ‖ξ‖ / (1 - ‖ξ‖) ^ 2 ≤ 4 * ‖ξ‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg ξ]
  have h4u : ‖ξ‖ / (1 - ‖ξ‖) ^ 2 * (r₀ * poleScale f a) ≤ 4 * ‖u‖ * poleScale f a := by
    calc ‖ξ‖ / (1 - ‖ξ‖) ^ 2 * (r₀ * poleScale f a)
        ≤ 4 * ‖ξ‖ * (r₀ * poleScale f a) := mul_le_mul_of_nonneg_right hquot_le hc_pos.le
      _ = 4 * (‖u‖ / r₀ * r₀) * poleScale f a := by rw [hξ_norm]; ring
      _ = 4 * ‖u‖ * poleScale f a := by rw [div_mul_cancel₀ _ hr₀_pos.ne']
  rw [mem_ball, dist_eq_norm]
  exact (hsub_le.trans h4u).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) (poleScale_pos hf.meromorphicOn ha))

/-- For `f ∈ B`, `R₀ > 0` with `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`, and every
nonzero pole `a ∈ meromorphicPoles f` (`a ≠ 0`),
`(0 : ℂ) ∉ poleTract f a (zeroAvoidanceThreshold f R₀)`. -/
theorem zero_notMem_poleTract_zeroAvoidanceThreshold {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) (ha0 : a ≠ 0) :
    (0 : ℂ) ∉ poleTract f a (zeroAvoidanceThreshold f R₀) := by
  rw [zeroAvoidanceThreshold_def]
  split_ifs with h0p
  · intro h0_in
    have h0_mem : (0 : ℂ) ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr h0p
    exact Set.disjoint_left.mp (disjoint_poleTract hf hR₀ hS ha h0_mem ha0 le_rfl)
      h0_in (self_mem_poleTract h0_mem R₀)
  · intro h0_in
    have h0_W := poleTract_subset_meroExteriorPreimage f a _ h0_in
    rcases mem_meroExteriorPreimage_iff.mp h0_W with hp | hgt
    · exact h0p hp
    · exact (le_max_right R₀ ‖meroEval f 0‖).not_gt hgt

/-- **Zero-avoidance pole scale bound (Mayer–Urbański Equation (3.7)).** For every nonzero pole
`a ∈ meromorphicPoles f` (`a ≠ 0`) of `f ∈ B`,
`poleScale f a ≤ 4 * (zeroAvoidanceThreshold f R₀) ^ (1 / poleMultiplicity f a) * ‖a‖`. -/
theorem poleScale_le_four_mul_norm {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) (ha0 : a ≠ 0) :
    poleScale f a ≤
      4 * (zeroAvoidanceThreshold f R₀) ^ (1 / (poleMultiplicity f a : ℝ)) * ‖a‖ := by
  let Rz := zeroAvoidanceThreshold f R₀
  have hRz_le : R₀ ≤ Rz := le_zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := hR₀.trans_le hRz_le
  have h0_not_ball : (0 : ℂ) ∉
      Metric.ball a (1 / 4 * Rz ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) :=
    fun h0b ↦ zero_notMem_poleTract_zeroAvoidanceThreshold hf hR₀ hS ha ha0
      (ball_subset_poleTract hf hR₀ hS ha hRz_le h0b)
  rw [mem_ball, dist_zero_left, not_lt] at h0_not_ball
  have hrpow_pos : 0 < Rz ^ (1 / (poleMultiplicity f a : ℝ)) := Real.rpow_pos_of_pos hRz_pos _
  have hmul := mul_le_mul_of_nonneg_left h0_not_ball (by positivity :
    0 ≤ 4 * Rz ^ (1 / (poleMultiplicity f a : ℝ)))
  have hlhs : 4 * Rz ^ (1 / (poleMultiplicity f a : ℝ)) *
      (1 / 4 * Rz ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) = poleScale f a := by
    have hprod : Rz ^ (1 / (poleMultiplicity f a : ℝ)) *
        Rz ^ (-1 / (poleMultiplicity f a : ℝ)) = 1 := by
      rw [← Real.rpow_add hRz_pos]
      have hsum : 1 / (poleMultiplicity f a : ℝ) + (-1 / (poleMultiplicity f a : ℝ)) = 0 := by ring
      rw [hsum, Real.rpow_zero]
    calc 4 * Rz ^ (1 / (poleMultiplicity f a : ℝ)) *
          (1 / 4 * Rz ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a)
        = (Rz ^ (1 / (poleMultiplicity f a : ℝ)) * Rz ^ (-1 / (poleMultiplicity f a : ℝ))) *
            poleScale f a := by ring
      _ = poleScale f a := by rw [hprod, one_mul]
  rwa [hlhs] at hmul

/-- **Uniform relative diameter bound on truncated pole tracts (Mayer–Urbański Equation (3.9)).**
For any `M : ℕ`, every `R ≥ 2 ^ M * zeroAvoidanceThreshold f R₀`, every nonzero pole
`a ∈ meromorphicPolesLE f M` (`a ≠ 0`), and every `z ∈ poleTract f a R`,
`‖z - a‖ ≤ 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / M) * ‖a‖`. -/
theorem norm_sub_le_of_mem_poleTract_le {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} {a : ℂ}
    (ha : a ∈ meromorphicPolesLE f M) (ha0 : a ≠ 0) {R : ℝ}
    (hR : (2 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R) {z : ℂ} (hz : z ∈ poleTract f a R) :
    ‖z - a‖ ≤ 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / (M : ℝ)) * ‖a‖ := by
  obtain ⟨hm_pos, hm_le⟩ := mem_meromorphicPolesLE_iff.mp ha
  have ha_pole : a ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hm_pos
  set m := poleMultiplicity f a
  let Rz := zeroAvoidanceThreshold f R₀
  have hRz_le : R₀ ≤ Rz := le_zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := hR₀.trans_le hRz_le
  have h2m_le : (2 : ℝ) ^ m * R₀ ≤ R := by
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hm_le
    calc (2 : ℝ) ^ m * R₀ ≤ (2 : ℝ) ^ M * Rz := mul_le_mul hpow hRz_le hR₀.le (by positivity)
      _ ≤ R := hR
  have hR_pos : 0 < R := (by positivity : 0 < (2 : ℝ) ^ M * Rz).trans_le hR
  have hz_ball := poleTract_subset_ball hf hR₀ hS ha_pole h2m_le hz
  rw [mem_ball, dist_eq_norm] at hz_ball
  have hscale := poleScale_le_four_mul_norm hf hR₀ hS ha_pole ha0
  have hstep1 : 4 * R ^ (-1 / (m : ℝ)) * poleScale f a ≤
      16 * (Rz / R) ^ (1 / (m : ℝ)) * ‖a‖ := by
    calc 4 * R ^ (-1 / (m : ℝ)) * poleScale f a
        ≤ 4 * R ^ (-1 / (m : ℝ)) * (4 * Rz ^ (1 / (m : ℝ)) * ‖a‖) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 16 * (Rz ^ (1 / (m : ℝ)) * R ^ (-1 / (m : ℝ))) * ‖a‖ := by ring
      _ = 16 * (Rz / R) ^ (1 / (m : ℝ)) * ‖a‖ := by
          rw [Real.div_rpow hRz_pos.le hR_pos.le, neg_div, Real.rpow_neg hR_pos.le,
            ← div_eq_mul_inv]
  have hquot_le1 : Rz / R ≤ 1 := by
    rw [div_le_one hR_pos]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    nlinarith
  have hexp_le : 1 / (M : ℝ) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hm_pos) (Nat.cast_le.mpr hm_le)
  have hrpow_le : (Rz / R) ^ (1 / (m : ℝ)) ≤ (Rz / R) ^ (1 / (M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hRz_pos hR_pos) hquot_le1 hexp_le
  exact hz_ball.le.trans (hstep1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (norm_nonneg a)))

/-- **Uniform modulus comparison on truncated pole tracts (Mayer–Urbański Equation (3.10)).**
For `M ≥ 1` and `R ≥ 32 ^ M * zeroAvoidanceThreshold f R₀`, setting
`κ := (1 - 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / M))⁻¹`, one has `1 < κ ≤ 2`, and for every
nonzero pole `a ∈ meromorphicPolesLE f M` (`a ≠ 0`) and `z ∈ poleTract f a R`,
`‖z - a‖ ≤ 1 / 2 * ‖a‖` and `κ⁻¹ * ‖a‖ ≤ ‖z‖ ∧ ‖z‖ ≤ κ * ‖a‖`. -/
theorem norm_mem_poleTract_bounds {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M) {R : ℝ}
    (hR : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R) :
    let κ := (1 - 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / (M : ℝ)))⁻¹
    1 < κ ∧ κ ≤ 2 ∧
      ∀ a ∈ meromorphicPolesLE f M, a ≠ 0 → ∀ z ∈ poleTract f a R,
        ‖z - a‖ ≤ 1 / 2 * ‖a‖ ∧ κ⁻¹ * ‖a‖ ≤ ‖z‖ ∧ ‖z‖ ≤ κ * ‖a‖ := by
  let Rz := zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := zeroAvoidanceThreshold_pos f hR₀
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h2_le_32 : (2 : ℝ) ^ M * Rz ≤ R :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) M) hRz_pos.le).trans hR
  have hR_pos : 0 < R := (by positivity : 0 < (2 : ℝ) ^ M * Rz).trans_le h2_le_32
  let η : ℝ := 16 * (Rz / R) ^ (1 / (M : ℝ))
  have hη_pos : 0 < η := mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hRz_pos hR_pos) _)
  have hη_le_half : η ≤ 1 / 2 := by
    have hdiv_le : Rz / R ≤ ((32 : ℝ) ^ M)⁻¹ := by
      rw [div_le_iff₀ hR_pos, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]; exact hR
    have hrpow_le : (Rz / R) ^ (1 / (M : ℝ)) ≤ (((32 : ℝ) ^ M)⁻¹) ^ (1 / (M : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    have h32_eq : (((32 : ℝ) ^ M)⁻¹) ^ (1 / (M : ℝ)) = (32 : ℝ)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (32 : ℝ) M,
        ← Real.rpow_mul (by norm_num)]
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hexp : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp [hM_ne]
      rw [hexp, Real.rpow_one]
    rw [h32_eq] at hrpow_le
    dsimp [η]; linarith
  have h1_sub_pos : 0 < 1 - η := by linarith
  let κ : ℝ := (1 - η)⁻¹
  have h1_lt_κ : 1 < κ := (one_lt_inv₀ h1_sub_pos).mpr (by linarith)
  have hκ_le_2 : κ ≤ 2 := by
    dsimp [κ]; rw [inv_le_comm₀ h1_sub_pos (by norm_num)]; linarith
  refine ⟨h1_lt_κ, hκ_le_2, fun a ha ha0 z hz ↦ ?_⟩
  have hsub : ‖z - a‖ ≤ η * ‖a‖ :=
    norm_sub_le_of_mem_poleTract_le hf hR₀ hS ha ha0 h2_le_32 hz
  have hsub_half : ‖z - a‖ ≤ 1 / 2 * ‖a‖ :=
    hsub.trans (mul_le_mul_of_nonneg_right hη_le_half (norm_nonneg a))
  have hlow : κ⁻¹ * ‖a‖ ≤ ‖z‖ := by
    dsimp [κ]; rw [inv_inv]
    have htri : ‖a‖ - ‖z - a‖ ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le a (a - z)
      rw [sub_sub_cancel, norm_sub_rev] at h1; exact h1
    nlinarith [norm_nonneg a]
  have hhigh : ‖z‖ ≤ κ * ‖a‖ := by
    have htri : ‖z‖ ≤ ‖a‖ + ‖z - a‖ := by
      have h1 := norm_add_le a (z - a); rwa [add_sub_cancel] at h1
    have h1_plus_le : 1 + η ≤ κ := by
      dsimp [κ]; rw [← one_div, le_div_iff₀ h1_sub_pos]; nlinarith [sq_nonneg η]
    calc ‖z‖ ≤ (1 + η) * ‖a‖ := by nlinarith
      _ ≤ κ * ‖a‖ := mul_le_mul_of_nonneg_right h1_plus_le (norm_nonneg a)
  exact ⟨hsub_half, hlow, hhigh⟩

/-- For any `M ≥ 1`, the pole-tract modulus distortion factor
`κ_R = (1 - 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / M))⁻¹` tends to `1` as `R → +∞`. -/
theorem tendsto_poleTractModulusDistortion_atTop (f : ℂ → ℂ) (R₀ : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun R : ℝ ↦ (1 - 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / (M : ℝ)))⁻¹)
      atTop (𝓝 1) := by
  have hM_pos : 0 < 1 / (M : ℝ) := div_pos one_pos (Nat.cast_pos.mpr hM)
  have hdiv : Tendsto (fun R : ℝ ↦ zeroAvoidanceThreshold f R₀ / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrpow : Tendsto (fun R : ℝ ↦ (zeroAvoidanceThreshold f R₀ / R) ^ (1 / (M : ℝ)))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 / (M : ℝ)) = 0 := Real.zero_rpow hM_pos.ne'
    rw [← h0]
    exact (Real.continuousAt_rpow_const 0 (1 / (M : ℝ)) (Or.inr hM_pos.le)).tendsto.comp hdiv
  have hsub : Tendsto (fun R : ℝ ↦ 1 - 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / (M : ℝ)))
      atTop (𝓝 (1 - 16 * 0)) :=
    tendsto_const_nhds.sub (hrpow.const_mul 16)
  simpa using hsub.inv₀ (by norm_num)

/-- Positive witness for `zeroAvoidanceThreshold`: for `f = (· - 1)⁻¹`,
`1 ≤ zeroAvoidanceThreshold (fun z ↦ (z - 1)⁻¹) 1`. -/
theorem one_le_zeroAvoidanceThreshold_inv_sub_one :
    1 ≤ zeroAvoidanceThreshold (fun z : ℂ ↦ (z - 1)⁻¹) 1 :=
  le_zeroAvoidanceThreshold _ 1

/-- Negative witness for zero avoidance: `0 ∉ poleTract (fun z ↦ (z - 1)⁻¹) 1
(zeroAvoidanceThreshold (fun z ↦ (z - 1)⁻¹) 1)`. -/
theorem zero_notMem_poleTract_inv_sub_one :
    (0 : ℂ) ∉ poleTract (fun z : ℂ ↦ (z - 1)⁻¹) 1
      (zeroAvoidanceThreshold (fun z : ℂ ↦ (z - 1)⁻¹) 1) := by
  have hsub : closure (finiteSingularValues (fun z : ℂ ↦ (z - 1)⁻¹)) ⊆ Metric.ball 0 1 := by
    rw [finiteSingularValues_inv_sub_one, closure_singleton, singleton_subset_iff]
    exact mem_ball_self one_pos
  exact zero_notMem_poleTract_zeroAvoidanceThreshold inClassB_inv_sub_one one_pos hsub
    (by simp) one_ne_zero

end KoebeGeometry

/-! ### Section 2.5: Forward Derivative Distortion and Holomorphic Inverse Branches -/

section InverseBranches

/-- **Forward derivative distortion on pole tracts (Mayer–Urbański Equation (3.11)).**
For `f ∈ B`, `R₀ > 0` with `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`, any pole
`a ∈ meromorphicPoles f` of multiplicity `m = poleMultiplicity f a`, every `R ≥ 2 ^ m * R₀`, and
every `z ∈ poleTract f a R` with `z ≠ a`,
`(m / (12 * poleScale f a)) * ‖meroEval f z‖ ^ (1 + 1 / m) ≤ ‖deriv (meroEval f) z‖` and
`‖deriv (meroEval f) z‖ ≤ (12 * m / poleScale f a) * ‖meroEval f z‖ ^ (1 + 1 / m)`. -/
theorem norm_deriv_meroEval_bounds_on_poleTract {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : (2 : ℝ) ^ poleMultiplicity f a * R₀ ≤ R)
    {z : ℂ} (hz : z ∈ poleTract f a R) (hza : z ≠ a) :
    let m := poleMultiplicity f a
    (m : ℝ) / (12 * poleScale f a) * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) ≤
        ‖deriv (meroEval f) z‖ ∧
      ‖deriv (meroEval f) z‖ ≤
        12 * (m : ℝ) / poleScale f a * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) := by
  set m := poleMultiplicity f a
  have hm_pos_nat : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hm_ne : m ≠ 0 := hm_pos_nat.ne'
  have hm_ne_r : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hR₀_le_R : R₀ ≤ R := (by nlinarith : R₀ ≤ (2 : ℝ) ^ m * R₀).trans hR
  have hR_pos : 0 < R := hR₀.trans_le hR₀_le_R
  obtain ⟨Ψ, Φ, hΨ_an, hΦ_an, hleft, hright, _, hΦ_0, _, hΦ_norm, hbij, hspec⟩ :=
    exists_poleTract_biholomorphism hf hR₀ hS ha
  let r₀ : ℝ := R₀ ^ (-1 / (m : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hR₀ _
  have hd0_ne : deriv Φ 0 ≠ 0 :=
    norm_ne_zero_iff.mp (hΦ_norm ▸ (poleScale_pos hf.meromorphicOn ha).ne')
  have hsch := isSchlicht_rescaled_tract hr₀_pos hΦ_an (hbij R₀ le_rfl).2.injOn hΦ_0 hd0_ne
  let u : ℂ := Ψ z
  have hu_DR : u ∈ Metric.ball (0 : ℂ) (R ^ (-1 / (m : ℝ))) := (hbij R hR₀_le_R).1.mapsTo hz
  have hz_U₀ : z ∈ poleTract f a R₀ := antitone_poleTract f a hR₀_le_R hz
  have hΦu : Φ u = z := hright hz_U₀
  have hu0 : u ≠ 0 := fun h0 ↦ hza (by rw [← hΦu, h0, hΦ_0])
  have hu_D₀ : u ∈ Metric.ball (0 : ℂ) r₀ := (hbij R₀ le_rfl).1.mapsTo hz_U₀
  let ξ : ℂ := u / (r₀ : ℂ)
  have hξ_norm : ‖ξ‖ = ‖u‖ / r₀ := by
    dsimp [ξ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
  have hrR_le_half : R ^ (-1 / (m : ℝ)) ≤ r₀ / 2 := by
    have hle1 : R ^ (-1 / (m : ℝ)) ≤ ((2 : ℝ) ^ m * R₀) ^ (-1 / (m : ℝ)) := by
      rcases eq_or_lt_of_le hR with rfl | hlt
      · exact le_rfl
      · exact (Real.rpow_lt_rpow_of_neg (by positivity) hlt
          (div_neg_of_neg_of_pos (by norm_num) hm_pos)).le
    have hpow2 : ((2 : ℝ) ^ m * R₀) ^ (-1 / (m : ℝ)) = r₀ / 2 := by
      rw [Real.mul_rpow (by positivity) hR₀.le, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul (by norm_num)]
      have hexp : (m : ℝ) * (-1 / (m : ℝ)) = -1 := by field_simp [hm_ne_r]
      rw [hexp, Real.rpow_neg_one]; dsimp [r₀]; ring
    exact hpow2 ▸ hle1
  have hξ_half : ‖ξ‖ < 1 / 2 := by
    rw [hξ_norm, div_lt_iff₀ hr₀_pos]
    exact (mem_ball_zero_iff.mp hu_DR).trans_le (by linarith)
  have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hd_bounds := Complex.norm_deriv_bounds_of_isSchlicht hsch hξ_ball
  let h_sch : ℂ → ℂ := fun w ↦ (Φ ((r₀ : ℂ) * w) - a) / ((r₀ : ℂ) * deriv Φ 0)
  have hderiv_h : deriv h_sch ξ = deriv Φ u / deriv Φ 0 := by
    have hmul_ξ : (r₀ : ℂ) * ξ = u :=
      mul_div_cancel₀ u (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
    have hd_in : HasDerivAt (fun w : ℂ ↦ (r₀ : ℂ) * w) (r₀ : ℂ) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (r₀ : ℂ)
    have hd_Φ : HasDerivAt Φ (deriv Φ u) ((r₀ : ℂ) * ξ) := by
      rw [hmul_ξ]; exact (hΦ_an u hu_D₀).differentiableAt.hasDerivAt
    have hd_tot : HasDerivAt h_sch (deriv Φ u * (r₀ : ℂ) / ((r₀ : ℂ) * deriv Φ 0)) ξ :=
      ((hd_Φ.comp ξ hd_in).sub_const a).div_const ((r₀ : ℂ) * deriv Φ 0)
    rw [hd_tot.deriv]
    have hr₀_c_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
    field_simp [hr₀_c_ne, hd0_ne]
  change (1 - ‖ξ‖) / (1 + ‖ξ‖) ^ 3 ≤ ‖deriv h_sch ξ‖ ∧
    ‖deriv h_sch ξ‖ ≤ (1 + ‖ξ‖) / (1 - ‖ξ‖) ^ 3 at hd_bounds
  rw [hderiv_h, norm_div (deriv Φ u), hΦ_norm] at hd_bounds
  have hps_pos : 0 < poleScale f a := poleScale_pos hf.meromorphicOn ha
  have hlow_num : (1 : ℝ) / 12 ≤ (1 - ‖ξ‖) / (1 + ‖ξ‖) ^ 3 := by
    have h1 : (1 + ‖ξ‖) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (1 / 2 : ℝ) ≤ 1 - ‖ξ‖ := by linarith
    calc (1 : ℝ) / 12 ≤ (1 / 2) / (3 / 2) ^ 3 := by norm_num
      _ ≤ (1 - ‖ξ‖) / (1 + ‖ξ‖) ^ 3 :=
        div_le_div₀ (by linarith) h2 (by positivity) h1
  have hhigh_num : (1 + ‖ξ‖) / (1 - ‖ξ‖) ^ 3 ≤ 12 := by
    have h1 : (1 / 2 : ℝ) ^ 3 ≤ (1 - ‖ξ‖) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    calc (1 + ‖ξ‖) / (1 - ‖ξ‖) ^ 3 ≤ (3 / 2) / (1 / 2) ^ 3 :=
          div_le_div₀ (by norm_num) (by linarith) (by norm_num) h1
      _ = 12 := by norm_num
  have hΦ'_low : 1 / 12 * poleScale f a ≤ ‖deriv Φ u‖ :=
    (le_div_iff₀ hps_pos).mp (hlow_num.trans hd_bounds.1)
  have hΦ'_high : ‖deriv Φ u‖ ≤ 12 * poleScale f a :=
    (div_le_iff₀ hps_pos).mp (hd_bounds.2.trans hhigh_num)
  have hΦ'_pos : 0 < ‖deriv Φ u‖ := (by positivity : 0 < 1 / 12 * poleScale f a).trans_le hΦ'_low
  obtain ⟨hz_np, hz_meq⟩ := hspec z hz_U₀ hza
  have hev_comp : (fun w ↦ meroEval f (Φ w)) =ᶠ[𝓝 u] fun w ↦ (w ^ m)⁻¹ := by
    have hev_ne : ∀ᶠ w in 𝓝 u, w ∈ Metric.ball (0 : ℂ) r₀ ∧ w ≠ 0 :=
      Filter.inter_mem (isOpen_ball.mem_nhds hu_D₀) (isOpen_ne.mem_nhds hu0)
    filter_upwards [hev_ne] with w ⟨hwD, hw0⟩
    have hΦw_U₀ : Φ w ∈ poleTract f a R₀ := (hbij R₀ le_rfl).2.mapsTo hwD
    have hΦw_ne_a : Φ w ≠ a := fun heq ↦ hw0 (by rw [← hleft hwD, heq, ← hΦ_0,
      hleft (mem_ball_self hr₀_pos)])
    rw [(hspec (Φ w) hΦw_U₀ hΦw_ne_a).2, hleft hwD]
  have hd_lhs : HasDerivAt (fun w ↦ meroEval f (Φ w)) (deriv (meroEval f) z * deriv Φ u) u := by
    have hd_out : HasDerivAt (meroEval f) (deriv (meroEval f) z) (Φ u) := by
      rw [hΦu]; exact (analyticAt_meroEval hz_np).differentiableAt.hasDerivAt
    exact hd_out.comp u (hΦ_an u hu_D₀).differentiableAt.hasDerivAt
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ (w ^ m)⁻¹)
      (-(m * u ^ (m - 1)) / (u ^ m) ^ 2) u := by
    have hd_pow : HasDerivAt (fun w : ℂ ↦ w ^ m) (m * u ^ (m - 1)) u := hasDerivAt_pow m u
    exact hd_pow.inv (pow_ne_zero m hu0)
  have hd_eq : deriv (meroEval f) z * deriv Φ u = -(m : ℂ) / u ^ (m + 1) := by
    have h1 := (hd_lhs.congr_of_eventuallyEq hev_comp.symm).unique hd_rhs
    rw [h1]
    have hu_pow_ne : u ^ m ≠ 0 := pow_ne_zero m hu0
    have hpow_sub : u ^ (m - 1) * u = u ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos_nat]
    calc -(↑m * u ^ (m - 1)) / (u ^ m) ^ 2
        = -(↑m * (u ^ (m - 1) * u)) / ((u ^ m) ^ 2 * u) := by
          field_simp [hu0, hu_pow_ne]
      _ = -(↑m * u ^ m) / (u ^ m * (u ^ m * u)) := by rw [hpow_sub, sq, mul_assoc]
      _ = -(m : ℂ) / (u ^ m * u) := by field_simp [hu_pow_ne]
      _ = -(m : ℂ) / u ^ (m + 1) := by rw [pow_succ]
  have hnorm_prod : ‖deriv (meroEval f) z‖ * ‖deriv Φ u‖ = (m : ℝ) / ‖u‖ ^ (m + 1) := by
    have h := congrArg norm hd_eq
    simpa [norm_mul, norm_div, norm_pow] using h
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hpow_fz : ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) = (‖u‖ ^ (m + 1))⁻¹ := by
    have hfz_norm : ‖meroEval f z‖ = (‖u‖ ^ m)⁻¹ := by
      rw [hz_meq, norm_inv, norm_pow]
    rw [hfz_norm, Real.inv_rpow (by positivity), ← Real.rpow_natCast ‖u‖ m,
      ← Real.rpow_mul hu_pos.le]
    have hexp : (m : ℝ) * (1 + 1 / (m : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hm_ne_r]
    rw [hexp, Real.rpow_natCast]
  have hderiv_val : ‖deriv (meroEval f) z‖ =
      (m : ℝ) * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) / ‖deriv Φ u‖ := by
    rw [hpow_fz, ← div_eq_mul_inv]
    exact eq_div_of_mul_eq hΦ'_pos.ne' hnorm_prod
  rw [hderiv_val]
  refine ⟨?_, ?_⟩
  · calc (m : ℝ) / (12 * poleScale f a) * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ))
        = (m : ℝ) * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) / (12 * poleScale f a) := by ring
      _ ≤ (m : ℝ) * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) / ‖deriv Φ u‖ :=
          div_le_div_of_nonneg_left (by positivity) hΦ'_pos hΦ'_high
  · calc (m : ℝ) * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) / ‖deriv Φ u‖
        ≤ (m : ℝ) * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) / (1 / 12 * poleScale f a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hΦ'_low
      _ = 12 * (m : ℝ) / poleScale f a * ‖meroEval f z‖ ^ (1 + 1 / (m : ℝ)) := by ring

/-- **Derivative distortion for holomorphic inverse branches into a pole tract (Mayer–Urbański
Equation (3.12)).** Let `f ∈ B`, `R₀ > 0` with `closure (finiteSingularValues f) ⊆
Metric.ball 0 R₀`, `a ∈ meromorphicPoles f` of multiplicity `m = poleMultiplicity f a`,
`R ≥ 2 ^ m * R₀`, and let `V` be an open subset of `{w : ℂ | R < ‖w‖}`. For every map `g : ℂ → ℂ`
analytic on `V` such that `MapsTo g V (poleTract f a R)` and `∀ w ∈ V, meroEval f (g w) = w`, and
every `w ∈ V`, `poleScale f a / (12 * m * ‖w‖ ^ (1 + 1 / m)) ≤ ‖deriv g w‖` and
`‖deriv g w‖ ≤ 12 * poleScale f a / (m * ‖w‖ ^ (1 + 1 / m))`. -/
theorem norm_deriv_inverse_branch_bounds {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : (2 : ℝ) ^ poleMultiplicity f a * R₀ ≤ R)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_sub : V ⊆ {w : ℂ | R < ‖w‖})
    {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g V) (hg_maps : MapsTo g V (poleTract f a R))
    (hg_inv : ∀ w ∈ V, meroEval f (g w) = w) {w : ℂ} (hw : w ∈ V) :
    let m := poleMultiplicity f a
    poleScale f a / (12 * (m : ℝ) * ‖w‖ ^ (1 + 1 / (m : ℝ))) ≤ ‖deriv g w‖ ∧
      ‖deriv g w‖ ≤ 12 * poleScale f a / ((m : ℝ) * ‖w‖ ^ (1 + 1 / (m : ℝ))) := by
  intro m
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (mem_meromorphicPoles_iff.mp ha)
  have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hR_pos : 0 < R := (by positivity : 0 < (2 : ℝ) ^ m * R₀).trans_le hR
  have hw_pos : 0 < ‖w‖ := hR_pos.trans (hV_sub hw)
  have hgw_U : g w ∈ poleTract f a R := hg_maps hw
  have hgw_ne_a : g w ≠ a := by
    intro heq
    have h0 : meroEval f a = 0 :=
      meroEval_eq_zero_of_poleMultiplicity_pos (mem_meromorphicPoles_iff.mp ha)
    have hw0 : w = 0 := by rw [← hg_inv w hw, heq, h0]
    exact hw_pos.ne' (by simp [hw0])
  have hgw_np : poleMultiplicity f (g w) = 0 := by
    by_contra hpos
    have hmem : g w ∈ poleTract f a R ∩ meromorphicPoles f :=
      ⟨hgw_U, mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero hpos)⟩
    rw [poleTract_inter_meromorphicPoles hf hR₀ hS ha
      ((by nlinarith : R₀ ≤ (2 : ℝ) ^ m * R₀).trans hR), mem_singleton_iff] at hmem
    exact hgw_ne_a hmem
  have hd_comp : HasDerivAt (fun ζ ↦ meroEval f (g ζ))
      (deriv (meroEval f) (g w) * deriv g w) w :=
    (analyticAt_meroEval hgw_np).differentiableAt.hasDerivAt.comp w
      (hg_an w hw).differentiableAt.hasDerivAt
  have hev_id : (fun ζ ↦ meroEval f (g ζ)) =ᶠ[𝓝 w] id :=
    Filter.eventually_of_mem (hV_open.mem_nhds hw) hg_inv
  have hprod_one : deriv (meroEval f) (g w) * deriv g w = 1 :=
    (hd_comp.congr_of_eventuallyEq hev_id.symm).unique (hasDerivAt_id w)
  have hnorm_one : ‖deriv (meroEval f) (g w)‖ * ‖deriv g w‖ = 1 := by
    rw [← norm_mul, hprod_one, norm_one]
  obtain ⟨hf'_low, hf'_high⟩ :=
    norm_deriv_meroEval_bounds_on_poleTract hf hR₀ hS ha hR hgw_U hgw_ne_a
  rw [hg_inv w hw] at hf'_low hf'_high
  have hps_pos : 0 < poleScale f a := poleScale_pos hf.meromorphicOn ha
  have hrpow_pos : 0 < ‖w‖ ^ (1 + 1 / (m : ℝ)) := Real.rpow_pos_of_pos hw_pos _
  have hf'_pos : 0 < ‖deriv (meroEval f) (g w)‖ :=
    (by positivity : 0 < (m : ℝ) / (12 * poleScale f a) * ‖w‖ ^ (1 + 1 / (m : ℝ))).trans_le
      hf'_low
  have hg'_eq : ‖deriv g w‖ = ‖deriv (meroEval f) (g w)‖⁻¹ :=
    eq_inv_of_mul_eq_one_right hnorm_one
  rw [hg'_eq]
  refine ⟨?_, ?_⟩
  · have hinv := inv_anti₀ (by positivity) hf'_high
    dsimp only [m] at hinv ⊢
    convert hinv using 1
    field_simp [hps_pos.ne', hm_pos.ne', hrpow_pos.ne']
  · have hinv := inv_anti₀ (by positivity) hf'_low
    dsimp only [m] at hinv ⊢
    convert hinv using 1
    field_simp [hps_pos.ne', hm_pos.ne', hrpow_pos.ne']

/-- **Construction, disjointness, exhaustion, and uniqueness of the $m_a$ holomorphic inverse
branches into a pole tract (Mayer–Urbański Equation (3.5)).** For `f ∈ B`, `R₀ > 0` with
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`, any pole `a ∈ meromorphicPoles f` of
multiplicity `m = poleMultiplicity f a`, every `R ≥ R₀`, and every simply connected open subset
`V ⊆ {w : ℂ | R < ‖w‖}`, there exist `m` injective analytic maps `g : Fin m → ℂ → ℂ` on `V`
mapping `V` into `poleTract f a R \ {a}` with `meroEval f (g k w) = w`, pairwise disjoint images
whose union equals `poleTract f a R ∩ meroEval f ⁻¹' V`, and such that every continuous right
inverse on `V` into `poleTract f a R` agrees on `V` with a unique `g k`. -/
theorem exists_poleTract_inverse_branches {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_sc : IsSimplyConnected V)
    (hV_sub : V ⊆ {w : ℂ | R < ‖w‖}) :
    let m := poleMultiplicity f a
    ∃ g : Fin m → ℂ → ℂ,
      (∀ k : Fin m, AnalyticOnNhd ℂ (g k) V ∧ InjOn (g k) V ∧
        MapsTo (g k) V (poleTract f a R \ {a}) ∧ ∀ w ∈ V, meroEval f (g k w) = w) ∧
      Pairwise (fun k₁ k₂ : Fin m ↦ Disjoint (g k₁ '' V) (g k₂ '' V)) ∧
      poleTract f a R ∩ meroEval f ⁻¹' V = (⋃ k : Fin m, g k '' V) ∧
      (∀ h : ℂ → ℂ, ContinuousOn h V → MapsTo h V (poleTract f a R) →
        (∀ w ∈ V, meroEval f (h w) = w) → ∃! k : Fin m, EqOn h (g k) V) := by
  intro m
  have hm_pos : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_real_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hR_pos : 0 < R := hR₀.trans_le hR
  obtain ⟨Ψ, Φ, hΨ_an, hΦ_an, hleft, hright, hΨ_a, hΦ_0, _, _, hbij, hspec⟩ :=
    exists_poleTract_biholomorphism hf hR₀ hS ha
  obtain ⟨hbij_Ψ, hbij_Φ⟩ := hbij R hR
  have hV_ne_zero : ∀ w ∈ V, w ≠ 0 := fun w hw ↦
    norm_ne_zero_iff.mp (hR_pos.trans (hV_sub hw)).ne'
  have hinv_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) V := fun w hw ↦
    (differentiableAt_id.inv (hV_ne_zero w hw)).differentiableWithinAt
  have h0_not_img : (0 : ℂ) ∉ (fun w : ℂ ↦ w⁻¹) '' V := by
    rintro ⟨w, hw, hw0⟩; exact inv_ne_zero (hV_ne_zero w hw) hw0
  obtain ⟨ρ, hρ_diff, hρ_pow⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hV_sc hV_open hinv_diff h0_not_img hm_ne
  have hρ_an : AnalyticOnNhd ℂ ρ V := hρ_diff.analyticOnNhd hV_open
  have hρ_ne : ∀ w ∈ V, ρ w ≠ 0 := fun w hw h0 ↦ by
    have hp := hρ_pow hw
    dsimp only at hp
    rw [h0, zero_pow hm_ne] at hp
    exact inv_ne_zero (hV_ne_zero w hw) hp.symm
  have hρ_in_DR : ∀ w ∈ V, ρ w ∈ Metric.ball (0 : ℂ) (R ^ (-1 / (m : ℝ))) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have hw_gt : R < ‖w‖ := hV_sub hw
    have hpow_eq : ‖ρ w‖ ^ m = ‖w‖⁻¹ := by
      have hp := congrArg norm (hρ_pow hw)
      simpa [norm_pow, norm_inv] using hp
    have hpow_lt : ‖ρ w‖ ^ m < (R ^ (-1 / (m : ℝ))) ^ m := by
      have hrpow_m : (R ^ (-1 / (m : ℝ))) ^ m = R⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
        have hm_ne_r : (m : ℝ) ≠ 0 := hm_real_pos.ne'
        have hexp : -1 / (m : ℝ) * (m : ℝ) = -1 := by field_simp [hm_ne_r]
        rw [hexp, Real.rpow_neg_one]
      rw [hpow_eq, hrpow_m]
      exact inv_strictAnti₀ hR_pos hw_gt
    by_contra hge
    exact hpow_lt.not_ge (pow_le_pow_left₀ (by positivity) (not_lt.mp hge) m)
  let ω : Fin m → ℂ := fun k ↦
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))
  have hω_norm : ∀ k : Fin m, ‖ω k‖ = 1 := fun k ↦ by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (m : ℂ) =
        ((2 * Real.pi * (k.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [ω]; rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
  have hω_pow : ∀ k : Fin m, ω k ^ m = 1 := fun k ↦ by
    dsimp only [ω]
    rw [← Complex.exp_natCast_mul]
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) =
        ((k.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hm_c_ne]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hω_inj : Function.Injective ω := by
    intro k₁ k₂ heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have him : 2 * Real.pi * (k₁.val : ℝ) / (m : ℝ) =
        2 * Real.pi * (k₂.val : ℝ) / (m : ℝ) + (n : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hn
      have him1 : (2 * (Real.pi : ℂ) * Complex.I * (k₁.val : ℂ) / (m : ℂ)).im =
          2 * Real.pi * (k₁.val : ℝ) / (m : ℝ) := by
        have hrew : 2 * (Real.pi : ℂ) * Complex.I * (k₁.val : ℂ) / (m : ℂ) =
            ((2 * Real.pi * (k₁.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew]; simp
      have him2 : (2 * (Real.pi : ℂ) * Complex.I * (k₂.val : ℂ) / (m : ℂ) +
          (n : ℂ) * (2 * Real.pi * Complex.I)).im =
          2 * Real.pi * (k₂.val : ℝ) / (m : ℝ) + (n : ℝ) * (2 * Real.pi) := by
        have hrew : 2 * (Real.pi : ℂ) * Complex.I * (k₂.val : ℂ) / (m : ℂ) +
            (n : ℂ) * (2 * Real.pi * Complex.I) =
            ((2 * Real.pi * (k₂.val : ℝ) / (m : ℝ) + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
        rw [hrew]; simp
      rwa [him1, him2] at h1
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hrel_r : (k₁.val : ℝ) - (k₂.val : ℝ) = (n : ℝ) * (m : ℝ) := by
      have hdiv := congrArg (fun x : ℝ ↦ x * (m : ℝ) / (2 * Real.pi)) him
      field_simp [hm_real_pos.ne', h2pi_ne] at hdiv
      linarith
    have hrel_z : (k₁.val : ℤ) - (k₂.val : ℤ) = n * (m : ℤ) := by exact_mod_cast hrel_r
    have hk₁_lt : (k₁.val : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr k₁.isLt
    have hk₂_lt : (k₂.val : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr k₂.isLt
    have hn0 : n = 0 := by nlinarith
    subst hn0; simp at hrel_z; ext; omega
  let r₀ : ℝ := R₀ ^ (-1 / (m : ℝ))
  have hrR_le : R ^ (-1 / (m : ℝ)) ≤ r₀ := by
    rcases eq_or_lt_of_le hR with rfl | hlt
    · exact le_rfl
    · exact (Real.rpow_lt_rpow_of_neg hR₀ hlt (div_neg_of_neg_of_pos (by norm_num) hm_real_pos)).le
  have hDR_sub : Metric.ball (0 : ℂ) (R ^ (-1 / (m : ℝ))) ⊆ Metric.ball 0 r₀ :=
    ball_subset_ball hrR_le
  let g : Fin m → ℂ → ℂ := fun k w ↦ Φ (ω k * ρ w)
  have hωρ_DR : ∀ (k : Fin m) {w : ℂ}, w ∈ V → ω k * ρ w ∈ Metric.ball 0 (R ^ (-1 / (m : ℝ))) :=
    fun k {w} hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, hω_norm k, one_mul]
      exact mem_ball_zero_iff.mp (hρ_in_DR w hw)
  have hg_props : ∀ k : Fin m, AnalyticOnNhd ℂ (g k) V ∧ InjOn (g k) V ∧
      MapsTo (g k) V (poleTract f a R \ {a}) ∧ ∀ w ∈ V, meroEval f (g k w) = w := by
    intro k
    have hg_an : AnalyticOnNhd ℂ (g k) V :=
      DifferentiableOn.analyticOnNhd (fun w hw ↦
        ((hΦ_an _ (hDR_sub (hωρ_DR k hw))).differentiableAt.comp w
          ((hρ_an w hw).differentiableAt.const_mul (ω k))).differentiableWithinAt) hV_open
    have hg_maps : MapsTo (g k) V (poleTract f a R \ {a}) := fun w hw ↦ by
      refine ⟨hbij_Φ.mapsTo (hωρ_DR k hw), fun heq ↦ ?_⟩
      rw [mem_singleton_iff] at heq
      have h0 : ω k * ρ w = 0 := by
        rw [← hleft (hDR_sub (hωρ_DR k hw))]
        change Ψ (g k w) = 0
        rw [heq, hΨ_a]
      exact mul_ne_zero (norm_ne_zero_iff.mp (hω_norm k ▸ one_ne_zero)) (hρ_ne w hw) h0
    have hg_inv : ∀ w ∈ V, meroEval f (g k w) = w := fun w hw ↦ by
      have hmem := hg_maps hw
      have hU₀ := antitone_poleTract f a hR hmem.1
      rw [(hspec (g k w) hU₀ hmem.2).2]
      dsimp only [g]
      have hρw : ρ w ^ m = w⁻¹ := hρ_pow hw
      rw [hleft (hDR_sub (hωρ_DR k hw)), mul_pow, hω_pow k, one_mul, hρw, inv_inv]
    have hg_inj : InjOn (g k) V := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      rw [← hg_inv w₁ hw₁, ← hg_inv w₂ hw₂, heq]
    exact ⟨hg_an, hg_inj, hg_maps, hg_inv⟩
  have heq_exh : poleTract f a R ∩ meroEval f ⁻¹' V = (⋃ k : Fin m, g k '' V) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_image]
    refine ⟨fun ⟨hzU, hfzV⟩ ↦ ?_, ?_⟩
    · have hza : z ≠ a := fun hza_eq ↦
        hV_ne_zero _ hfzV
          (hza_eq ▸ meroEval_eq_zero_of_poleMultiplicity_pos (mem_meromorphicPoles_iff.mp ha))
      have hzU₀ := antitone_poleTract f a hR hzU
      have hpow_eq : Ψ z ^ m = ρ (meroEval f z) ^ m := by
        have h1 := (hspec z hzU₀ hza).2
        have h2 : ρ (meroEval f z) ^ m = (meroEval f z)⁻¹ := hρ_pow hfzV
        rw [h2, h1, inv_inv]
      let q : ℂ := Ψ z / ρ (meroEval f z)
      have hq_pow : q ^ m = 1 := by
        dsimp [q]; rw [div_pow, hpow_eq, div_self (pow_ne_zero m (hρ_ne _ hfzV))]
      have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hm_ne] at hq_pow; exact zero_ne_one hq_pow
      have hlog_exp : Complex.exp ((m : ℂ) * Complex.log q) = Complex.exp 0 := by
        rw [Complex.exp_zero, Complex.exp_natCast_mul, Complex.exp_log hq_ne, hq_pow]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hlog_exp
      rw [zero_add] at hn
      have hq_exp : q = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ)) := by
        have hdiv : Complex.log q = 2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ) := by
          apply mul_left_cancel₀ hm_c_ne
          rw [hn]; field_simp [hm_c_ne]
        rw [← Complex.exp_log hq_ne, hdiv]
      let r_mod : ℕ := (n % (m : ℤ)).toNat
      have hm_z_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
      have hmod_nonneg : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
      have hmod_lt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n hm_z_pos
      have hrmod_lt : r_mod < m := by
        have : (r_mod : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
        omega
      let k : Fin m := ⟨r_mod, hrmod_lt⟩
      have hq_ω : q = ω k := by
        rw [hq_exp]; dsimp only [ω, k]
        have hn_decomp : n = (m : ℤ) * (n / (m : ℤ)) + (r_mod : ℤ) := by
          have hr_eq : (r_mod : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
          rw [Int.emod_def] at hr_eq
          omega
        have harg : 2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ) =
            2 * Real.pi * Complex.I * (r_mod : ℂ) / (m : ℂ) +
              ((n / (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hn_c : (n : ℂ) = (m : ℂ) * ((n / (m : ℤ) : ℤ) : ℂ) + (r_mod : ℂ) := by
            exact_mod_cast hn_decomp
          rw [hn_c]; field_simp [hm_c_ne]; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hΨ_eq : Ψ z = ω k * ρ (meroEval f z) := by
        rw [← hq_ω]; dsimp [q]; exact (div_mul_cancel₀ _ (hρ_ne _ hfzV)).symm
      refine ⟨k, meroEval f z, hfzV, ?_⟩
      dsimp [g]; rw [← hΨ_eq, hright hzU₀]
    · rintro ⟨k, w, hwV, rfl⟩
      exact ⟨((hg_props k).2.2.1 hwV).1, by rw [(hg_props k).2.2.2 w hwV]; exact hwV⟩
  refine ⟨g, hg_props, ?_, heq_exh, ?_⟩
  · intro k₁ k₂ hk_ne
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have hw_eq : w₁ = w₂ := by
      rw [← (hg_props k₂).2.2.2 w₂ hw₂, heq, (hg_props k₁).2.2.2 w₁ hw₁]
    subst hw_eq
    have hu_eq : ω k₂ * ρ w₁ = ω k₁ * ρ w₁ :=
      hbij_Φ.injOn (hωρ_DR k₂ hw₁) (hωρ_DR k₁ hw₁) heq
    exact hk_ne (hω_inj (mul_right_cancel₀ (hρ_ne w₁ hw₁) hu_eq).symm)
  · intro h hh_cont hh_maps hh_inv
    obtain ⟨w₀, hw₀V⟩ := hV_sc.nonempty
    have hcov : ∀ w ∈ V, ∃ k : Fin m, h w = g k w := fun w hw ↦ by
      have hmem : h w ∈ poleTract f a R ∩ meroEval f ⁻¹' V :=
        ⟨hh_maps hw, by simp [hh_inv w hw, hw]⟩
      rw [heq_exh, mem_iUnion] at hmem
      obtain ⟨k, w', hw'V, heq_hw⟩ := hmem
      have hw'_eq : w' = w := by
        rw [← (hg_props k).2.2.2 w' hw'V, heq_hw, hh_inv w hw]
      subst hw'_eq
      exact ⟨k, heq_hw.symm⟩
    let q_map : ↥V → ↥(Set.range ω) := fun w ↦
      ⟨Ψ (h w.val) / ρ w.val, by
        obtain ⟨k, hk⟩ := hcov w.val w.property
        refine ⟨k, ?_⟩
        rw [hk]; dsimp [g]
        rw [hleft (hDR_sub (hωρ_DR k w.property)), mul_div_cancel_right₀ _
            (hρ_ne w.val w.property)]⟩
    have hq_cont : Continuous q_map := by
      refine Continuous.subtype_mk ?_ _
      have hΨh_cont : Continuous fun w : ↥V ↦ Ψ (h w.val) :=
        (hΨ_an.mono (antitone_poleTract f a hR)).continuousOn.comp_continuous
          (hh_cont.comp_continuous continuous_subtypeVal fun w ↦ w.property) fun w ↦ hh_maps
              w.property
      have hρ_cont : Continuous fun w : ↥V ↦ ρ w.val :=
        hρ_an.continuousOn.comp_continuous continuous_subtypeVal fun w ↦ w.property
      exact hΨh_cont.div hρ_cont fun w ↦ hρ_ne w.val w.property
    have : Finite ↥(Set.range ω) := Set.finite_range ω
    have : DiscreteTopology ↥(Set.range ω) := Finite.instDiscreteTopology
    have : PreconnectedSpace ↥V :=
      Subtype.preconnectedSpace hV_sc.isPathConnected.isConnected.isPreconnected
    have hq_loc : IsLocallyConstant q_map := fun s ↦ (isOpen_discrete s).preimage hq_cont
    have hq_const : ∀ w : ↥V, q_map w = q_map ⟨w₀, hw₀V⟩ := fun w ↦
      hq_loc.apply_eq_of_preconnectedSpace w ⟨w₀, hw₀V⟩
    obtain ⟨k₀, hk₀_eq⟩ := (q_map ⟨w₀, hw₀V⟩).property
    refine ⟨k₀, fun w hw ↦ ?_, fun k₁ hk₁ ↦ ?_⟩
    · have hqw : Ψ (h w) / ρ w = ω k₀ :=
        (congrArg Subtype.val (hq_const ⟨w, hw⟩)).trans hk₀_eq.symm
      have hΨ_eq : Ψ (h w) = ω k₀ * ρ w := by
        rw [← hqw]; exact (div_mul_cancel₀ _ (hρ_ne w hw)).symm
      dsimp [g]; rw [← hΨ_eq, hright (antitone_poleTract f a hR (hh_maps hw))]
    · have hw₀_eq : g k₁ w₀ = g k₀ w₀ := (hk₁ hw₀V).symm.trans (by
        have hqw : Ψ (h w₀) / ρ w₀ = ω k₀ := hk₀_eq.symm
        have hΨ_eq : Ψ (h w₀) = ω k₀ * ρ w₀ := by
          rw [← hqw]; exact (div_mul_cancel₀ _ (hρ_ne w₀ hw₀V)).symm
        dsimp [g]; rw [← hΨ_eq, hright (antitone_poleTract f a hR (hh_maps hw₀V))])
      have hu_eq : ω k₁ * ρ w₀ = ω k₀ * ρ w₀ :=
        hbij_Φ.injOn (hωρ_DR k₁ hw₀V) (hωρ_DR k₀ hw₀V) hw₀_eq
      exact hω_inj (mul_right_cancel₀ (hρ_ne w₀ hw₀V) hu_eq)

end InverseBranches

/-! ### Section 2.6: Polar Area-Integral Summability and Critical-Exponent Bounds -/

section CriticalExponentBounds

/-- **Universal logarithmic area-integral summability in class $\mathcal{B}$.** For every
`f ∈ B`, `∑_{a ∈ P(f) \ {0}} (poleScale f a / (‖a‖ * Real.log ‖a‖)) ^ 2` is summable. -/
theorem summable_poleScale_div_norm_mul_log_sq {f : ℂ → ℂ} (hf : InClassB f) :
    Summable fun a : ↥(meromorphicPoles f \ {0}) ↦
      (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ 2 := by
  obtain ⟨R_b, hRb_sub⟩ := hf.isBounded_closure_finiteSingularValues.subset_ball 0
  let R₀ : ℝ := max 1 R_b
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀ :=
    hRb_sub.trans (ball_subset_ball (le_max_right _ _))
  let Rz := zeroAvoidanceThreshold f R₀
  let R_star : ℝ := max Rz 2
  have hR₀_le_star : R₀ ≤ R_star := (le_zeroAvoidanceThreshold f R₀).trans (le_max_left _ _)
  have h1_le_star : 1 ≤ R_star := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
  have hstar_pos : 0 < R_star := lt_of_lt_of_le one_pos h1_le_star
  let r_fn : ℂ → ℝ := fun a ↦ poleScale f a / (8 * R_star)
  have hball_in_tract : ∀ a ∈ meromorphicPoles f, a ≠ 0 →
      Metric.ball a (r_fn a) ⊆ poleTract f a R_star ∧ r_fn a ≤ 1 / 2 * ‖a‖ := by
    intro a ha ha0
    have hm_pos : 0 < (poleMultiplicity f a : ℝ) :=
      Nat.cast_pos.mpr (mem_meromorphicPoles_iff.mp ha)
    have hrpow_ge : R_star⁻¹ ≤ R_star ^ (-1 / (poleMultiplicity f a : ℝ)) := by
      rw [← Real.rpow_neg_one]
      have hexp : (-1 : ℝ) ≤ -1 / (poleMultiplicity f a : ℝ) := by
        have h1_le_m : (1 : ℝ) ≤ (poleMultiplicity f a : ℝ) :=
          Nat.one_le_cast.mpr (mem_meromorphicPoles_iff.mp ha)
        rw [le_div_iff₀ hm_pos]; linarith
      exact Real.rpow_le_rpow_of_exponent_le h1_le_star hexp
    have hps_nonneg : 0 ≤ poleScale f a := (poleScale_pos hf.meromorphicOn ha).le
    have hr_le_quarter : 2 * r_fn a ≤
        1 / 4 * R_star ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a := by
      calc 2 * r_fn a = 1 / 4 * R_star⁻¹ * poleScale f a := by dsimp [r_fn]; ring
        _ ≤ 1 / 4 * R_star ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)) hps_nonneg
    have h2r_sub : Metric.ball a (2 * r_fn a) ⊆ poleTract f a R_star :=
      (ball_subset_ball hr_le_quarter).trans (ball_subset_poleTract hf hR₀_pos hS ha hR₀_le_star)
    have hr_pos : 0 < r_fn a := div_pos (poleScale_pos hf.meromorphicOn ha) (by positivity)
    have h0_not : (0 : ℂ) ∉ Metric.ball a (2 * r_fn a) := fun h0b ↦
      zero_notMem_poleTract_zeroAvoidanceThreshold hf hR₀_pos hS ha ha0
        (antitone_poleTract f a (le_max_left Rz 2) (h2r_sub h0b))
    rw [mem_ball, dist_zero_left, not_lt] at h0_not
    exact ⟨(ball_subset_ball (by linarith)).trans h2r_sub, by linarith⟩
  let P_ext : Set ℂ := {a ∈ meromorphicPoles f | 2 * Real.exp 1 ≤ ‖a‖}
  let w_wt : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((‖z‖ * Real.log ‖z‖) ^ 2)⁻¹
  have hw_meas : Measurable w_wt := by
    fun_prop
  let E : Set ℂ := {z : ℂ | Real.exp 1 ≤ ‖z‖}
  have hE_int_lt_top : ∫⁻ z in E, w_wt z < ⊤ := by
    let E_sh : ℕ → Set ℂ := fun k ↦
      {z : ℂ | Real.exp ((k + 1 : ℕ) : ℝ) ≤ ‖z‖ ∧ ‖z‖ < Real.exp ((k + 2 : ℕ) : ℝ)}
    have hE_sub : E ⊆ ⋃ k : ℕ, E_sh k := by
      intro z hz
      simp only [E, mem_ofPred] at hz
      have hz_pos : 0 < ‖z‖ := (Real.exp_pos 1).trans_le hz
      have h1_le_log : 1 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz_pos).mpr hz
      let k : ℕ := ⌊Real.log ‖z‖⌋₊ - 1
      have hk1 : (k + 1 : ℕ) = ⌊Real.log ‖z‖⌋₊ :=
        Nat.sub_add_cancel (Nat.floor_pos.mpr h1_le_log)
      rw [mem_iUnion]
      refine ⟨k, ?_, ?_⟩
      · rw [hk1, ← Real.le_log_iff_exp_le hz_pos]
        exact Nat.floor_le (by linarith)
      · have hk2 : ((k + 2 : ℕ) : ℝ) = (⌊Real.log ‖z‖⌋₊ : ℝ) + 1 := by
          have : k + 2 = (k + 1) + 1 := rfl
          rw [this, hk1]; push_cast; rfl
        rw [hk2, ← Real.log_lt_iff_lt_exp hz_pos]
        exact Nat.lt_floor_add_one (Real.log ‖z‖)
    have hsh_bound : ∀ k : ℕ,
        ∫⁻ z in E_sh k, w_wt z ≤
          ENNReal.ofReal (Real.pi * Real.exp 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
      intro k
      have hsub_ball : E_sh k ⊆ Metric.ball (0 : ℂ) (Real.exp ((k + 2 : ℕ) : ℝ)) :=
        fun z hz ↦ mem_ball_zero_iff.mpr hz.2
      have hpt : ∀ z ∈ E_sh k,
          w_wt z ≤ ENNReal.ofReal ((Real.exp ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
        intro z hz
        apply ENNReal.ofReal_le_ofReal
        have hexp_pos : 0 < Real.exp ((k + 1 : ℕ) : ℝ) := Real.exp_pos _
        have hz_pos : 0 < ‖z‖ := hexp_pos.trans_le hz.1
        have hlog_ge : ((k + 1 : ℕ) : ℝ) ≤ Real.log ‖z‖ := by
          rw [Real.le_log_iff_exp_le hz_pos]; exact hz.1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hprod_le : Real.exp ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ‖z‖ * Real.log ‖z‖ :=
          mul_le_mul hz.1 hlog_ge hk1_pos.le hz_pos.le
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hprod_le 2)
      have hmeas_Esh : MeasurableSet (E_sh k) :=
        (measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_lt continuous_norm.measurable measurable_const)
      calc ∫⁻ z in E_sh k, w_wt z
          ≤ ∫⁻ _ in E_sh k,
              ENNReal.ofReal ((Real.exp ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ :=
            setLIntegral_mono' hmeas_Esh hpt
        _ = ENNReal.ofReal ((Real.exp ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ *
              volume (E_sh k) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((Real.exp ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ *
              volume (Metric.ball (0 : ℂ) (Real.exp ((k + 2 : ℕ) : ℝ))) := by
            gcongr
        _ = ENNReal.ofReal (Real.pi * Real.exp 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [Complex.volume_ball]
            have hr_nonneg : 0 ≤ Real.exp ((k + 2 : ℕ) : ℝ) := (Real.exp_pos _).le
            have hpi_eq : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
              rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
            rw [hpi_eq, ← ENNReal.ofReal_pow hr_nonneg,
              ← ENNReal.ofReal_mul (sq_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hexp_sq1 : Real.exp ((k + 1 : ℕ) : ℝ) ^ 2 = Real.exp (2 * ((k + 1 : ℕ) : ℝ)) := by
              rw [← Real.exp_natCast_mul]; push_cast; rfl
            have hexp_sq2 : Real.exp ((k + 2 : ℕ) : ℝ) ^ 2 =
                Real.exp (2 * ((k + 1 : ℕ) : ℝ)) * Real.exp 2 := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add]
              congr 1; push_cast; ring
            have hexp_ne : Real.exp (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
            have hk_ne : ((k + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
            rw [mul_pow, hexp_sq1, hexp_sq2]
            field_simp [hexp_ne, hk_ne]
    have hsum_real : Summable (fun k : ℕ ↦
        Real.pi * Real.exp 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left (Real.pi * Real.exp 2)
    have htsum_lt : (∑' k : ℕ,
        ENNReal.ofReal (Real.pi * Real.exp 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    calc ∫⁻ z in E, w_wt z
        ≤ ∫⁻ z in ⋃ k : ℕ, E_sh k, w_wt z := lintegral_mono_set hE_sub
      _ ≤ ∑' k : ℕ, ∫⁻ z in E_sh k, w_wt z := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.pi * Real.exp 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
          tsum_le_tsum hsh_bound
      _ < ⊤ := htsum_lt
  have hterm_le : ∀ a : ↥P_ext,
      ENNReal.ofReal (Real.pi / (576 * R_star ^ 2) *
        (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ 2) ≤
        ∫⁻ z in Metric.ball (a : ℂ) (r_fn (a : ℂ)), w_wt z ∧
      Metric.ball (a : ℂ) (r_fn (a : ℂ)) ⊆ E := by
    rintro ⟨a, ha_pole, ha_ge⟩
    have ha_pos : 0 < ‖a‖ := (by positivity : 0 < 2 * Real.exp 1).trans_le ha_ge
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
    obtain ⟨_, hr_half⟩ := hball_in_tract a ha_pole ha0
    have hball_E : Metric.ball a (r_fn a) ⊆ E := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      have htri := norm_sub_norm_le a (a - z)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      simp only [E, mem_ofPred]
      linarith
    refine ⟨?_, hball_E⟩
    have hpt_low : ∀ z ∈ Metric.ball a (r_fn a),
        ENNReal.ofReal ((3 * ‖a‖ * Real.log ‖a‖) ^ 2)⁻¹ ≤ w_wt z := by
      intro z hz
      have hz_ge : Real.exp 1 ≤ ‖z‖ := hball_E hz
      apply ENNReal.ofReal_le_ofReal
      rw [mem_ball, dist_eq_norm] at hz
      have hz_pos : 0 < ‖z‖ := (Real.exp_pos 1).trans_le hz_ge
      have hlog_z_pos : 0 < Real.log ‖z‖ :=
        lt_of_lt_of_le one_pos ((Real.le_log_iff_exp_le hz_pos).mpr hz_ge)
      have hz_le_32 : ‖z‖ ≤ 3 / 2 * ‖a‖ := by
        have htri := norm_add_le a (z - a)
        rw [add_sub_cancel] at htri; linarith
      have ha_gt_32 : (3 / 2 : ℝ) < ‖a‖ := by
        have he1 : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
          linarith
        linarith
      have hz_lt_sq : ‖z‖ ≤ ‖a‖ ^ 2 := by nlinarith
      have hlog_le : Real.log ‖z‖ ≤ 2 * Real.log ‖a‖ := by
        calc Real.log ‖z‖ ≤ Real.log (‖a‖ ^ 2) := Real.log_le_log hz_pos hz_lt_sq
          _ = 2 * Real.log ‖a‖ := by rw [Real.log_pow]; norm_num
      have hprod_le : ‖z‖ * Real.log ‖z‖ ≤ 3 * ‖a‖ * Real.log ‖a‖ := by
        calc ‖z‖ * Real.log ‖z‖ ≤ (3 / 2 * ‖a‖) * (2 * Real.log ‖a‖) :=
              mul_le_mul hz_le_32 hlog_le hlog_z_pos.le (by positivity)
          _ = 3 * ‖a‖ * Real.log ‖a‖ := by ring
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hprod_le 2)
    have hr_nonneg : 0 ≤ r_fn a :=
      div_nonneg (poleScale_pos hf.meromorphicOn ha_pole).le (by positivity)
    calc ENNReal.ofReal (Real.pi / (576 * R_star ^ 2) *
            (poleScale f a / (‖a‖ * Real.log ‖a‖)) ^ 2)
        = ENNReal.ofReal ((3 * ‖a‖ * Real.log ‖a‖) ^ 2)⁻¹ *
            volume (Metric.ball a (r_fn a)) := by
          rw [Complex.volume_ball]
          have hpi_eq : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
            rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
          rw [hpi_eq, ← ENNReal.ofReal_pow hr_nonneg,
            ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [r_fn]
          have hlog_a_ne : Real.log ‖a‖ ≠ 0 := by
            have ha_gt1 : 1 < ‖a‖ := by
              have := Real.one_lt_exp_iff.mpr one_pos
              linarith
            exact (Real.log_pos ha_gt1).ne'
          field_simp [ha_pos.ne', hlog_a_ne, hstar_pos.ne']
          ring
      _ = ∫⁻ _ in Metric.ball a (r_fn a),
            ENNReal.ofReal ((3 * ‖a‖ * Real.log ‖a‖) ^ 2)⁻¹ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in Metric.ball a (r_fn a), w_wt z :=
          setLIntegral_mono' measurableSet_ball hpt_low
  let c_const : ℝ := Real.pi / (576 * R_star ^ 2)
  have hc_pos : 0 < c_const := div_pos Real.pi_pos (by positivity)
  let g_term : ℂ → ℝ := fun a ↦ (poleScale f a / (‖a‖ * Real.log ‖a‖)) ^ 2
  have hsum_Pext : Summable (fun a : ↥P_ext ↦ g_term a) := by
    have hfin_bound : ∀ s : Finset ↥P_ext,
        ∑ a ∈ s, c_const * g_term a ≤ (∫⁻ z in E, w_wt z).toReal := by
      intro s
      have hdisj : Set.Pairwise (↑s : Set ↥P_ext)
          fun a₁ a₂ ↦ Disjoint (Metric.ball (a₁ : ℂ) (r_fn a₁))
            (Metric.ball (a₂ : ℂ) (r_fn a₂)) := by
        intro a₁ _ a₂ _ hne
        have ha₁0 : (a₁ : ℂ) ≠ 0 :=
          norm_ne_zero_iff.mp ((by positivity : 0 < 2 * Real.exp 1).trans_le a₁.property.2).ne'
        have ha₂0 : (a₂ : ℂ) ≠ 0 :=
          norm_ne_zero_iff.mp ((by positivity : 0 < 2 * Real.exp 1).trans_le a₂.property.2).ne'
        exact (disjoint_poleTract hf hR₀_pos hS a₁.property.1 a₂.property.1
            (Subtype.coe_ne_coe.mpr hne)
          hR₀_le_star).mono (hball_in_tract a₁ a₁.property.1 ha₁0).1
              (hball_in_tract a₂ a₂.property.1 ha₂0).1
      have hle_enn : ENNReal.ofReal (∑ a ∈ s, c_const * g_term a) ≤ ∫⁻ z in E, w_wt z := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg hc_pos.le (sq_nonneg _)]
        calc ∑ a ∈ s, ENNReal.ofReal (c_const * g_term a)
            ≤ ∑ a ∈ s, ∫⁻ z in Metric.ball (a : ℂ) (r_fn a), w_wt z :=
              Finset.sum_le_sum fun a _ ↦ (hterm_le a).1
          _ = ∫⁻ z in ⋃ a ∈ s, Metric.ball (a : ℂ) (r_fn a), w_wt z :=
              (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball) w_wt).symm
          _ ≤ ∫⁻ z in E, w_wt z :=
              lintegral_mono_set (iUnion₂_subset fun a _ ↦ (hterm_le a).2)
      have htoReal := ENNReal.toReal_mono hE_int_lt_top.ne hle_enn
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ ↦
        mul_nonneg hc_pos.le (sq_nonneg _))] at htoReal
    have hsum_c : Summable (fun a : ↥P_ext ↦ c_const * g_term a) :=
      summable_of_sum_le (fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _)) hfin_bound
    exact (hsum_c.mul_left c_const⁻¹).congr fun a ↦ inv_mul_cancel_left₀ hc_pos.ne' (g_term a)
  have hfin_compl : ((meromorphicPoles f \ {0}) \ P_ext).Finite := by
    refine (finite_meromorphicPoles_inter_closedBall f (2 * Real.exp 1)).subset ?_
    rintro a ⟨⟨ha_p, _⟩, hnot_ext⟩
    refine ⟨ha_p, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hgt
    exact hnot_ext ⟨ha_p, le_of_lt (not_le.mp hgt)⟩
  let S_all : Set ℂ := meromorphicPoles f \ {0}
  have hPext_sub : P_ext ⊆ S_all := fun a ⟨ha_p, ha_ge⟩ ↦
    ⟨ha_p, norm_ne_zero_iff.mp ((by positivity : 0 < 2 * Real.exp 1).trans_le ha_ge).ne'⟩
  have hsum_Pext' : Summable (P_ext.indicator g_term) :=
    summable_subtype_iff_indicator.mp hsum_Pext
  have hsum_all_ind : Summable (S_all.indicator g_term) := by
    refine hsum_Pext'.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine hfin_compl.subset fun a ha_neq ↦ ?_
    by_cases ha_S : a ∈ S_all
    · refine ⟨ha_S, fun ha_ext ↦ ha_neq ?_⟩
      simp [Set.indicator_of_mem ha_S, Set.indicator_of_mem ha_ext]
    · exfalso; apply ha_neq
      have ha_not_ext : a ∉ P_ext := fun h ↦ ha_S (hPext_sub h)
      simp [Set.indicator_of_notMem ha_S, Set.indicator_of_notMem ha_not_ext]
  exact (summable_subtype_iff_indicator.mpr hsum_all_ind).congr fun _ ↦ rfl

/-- **Universal summability of `poleSeriesSummable` at `t = 2` in class $\mathcal{B}$.** For every
`f ∈ B`, every subset `S ⊆ meromorphicPoles f`, and every `μ ≥ 1`, `poleSeriesSummable f S μ 2`
holds. -/
theorem poleSeriesSummable_two {f : ℂ → ℂ} (hf : InClassB f) {S : Set ℂ}
    (hS : S ⊆ meromorphicPoles f) {μ : ℕ} (hμ : 1 ≤ μ) :
    poleSeriesSummable f S μ 2 := by
  refine poleSeriesSummable_mono_set ?_ hS
  rw [poleSeriesSummable_iff]
  have hμ_pos : 0 < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hlog_sum := summable_poleScale_div_norm_mul_log_sq hf
  let S₀ : Set ℂ := meromorphicPoles f \ {0}
  let S_far : Set ℂ := {a ∈ S₀ | 2 ≤ ‖a‖}
  have hfin_near : (S₀ \ S_far).Finite := by
    refine (finite_meromorphicPoles_inter_closedBall f 2).subset fun a ⟨haS₀, hnot⟩ ↦
      ⟨haS₀.1, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hgt; exact hnot ⟨haS₀, le_of_lt (not_le.mp hgt)⟩
  have hlog_far : Summable (fun a : ↥S_far ↦
      ((μ : ℝ) ^ 2) * (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ 2) :=
    ((hlog_sum.comp_injective
      (Set.inclusion_injective (sep_subset _ _))).congr fun _ ↦ rfl).mul_left _
  let u_term : ℂ → ℝ := fun a ↦ (poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))) ^ (2 : ℝ)
  have hpole_far : Summable (fun a : ↥S_far ↦ u_term a) := by
    refine Summable.of_nonneg_of_le
      (fun a ↦ Real.rpow_nonneg
        (div_nonneg (poleScale_nonneg f a) (Real.rpow_nonneg (norm_nonneg _) _)) _)
      (fun a ↦ ?_) hlog_far
    dsimp [u_term]; rw [Real.rpow_two]
    have ha_ge2 : 2 ≤ ‖(a : ℂ)‖ := a.property.2
    have ha_pos : 0 < ‖(a : ℂ)‖ := by linarith
    have hlog_pos : 0 < Real.log ‖(a : ℂ)‖ := Real.log_pos (by linarith)
    have hlog_le_rpow : Real.log ‖(a : ℂ)‖ ≤ (μ : ℝ) * ‖(a : ℂ)‖ ^ (1 / (μ : ℝ)) := by
      have h1 : Real.log (‖(a : ℂ)‖ ^ (1 / (μ : ℝ))) ≤ ‖(a : ℂ)‖ ^ (1 / (μ : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha_pos _)).trans (by linarith)
      rw [Real.log_rpow ha_pos, one_div, inv_mul_le_iff₀ hμ_pos] at h1
      simpa only [one_div] using h1
    have hbase_le : poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ)) ≤
        (μ : ℝ) * (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) := by
      rw [Real.rpow_add ha_pos, Real.rpow_one]
      have hps_nonneg : 0 ≤ poleScale f (a : ℂ) := poleScale_nonneg f a
      calc poleScale f (a : ℂ) / (‖(a : ℂ)‖ * ‖(a : ℂ)‖ ^ (1 / (μ : ℝ)))
          = (μ : ℝ) * poleScale f (a : ℂ) /
              (‖(a : ℂ)‖ * ((μ : ℝ) * ‖(a : ℂ)‖ ^ (1 / (μ : ℝ)))) := by
            field_simp [hμ_pos.ne', ha_pos.ne', (Real.rpow_pos_of_pos ha_pos (1 / (μ : ℝ))).ne']
        _ ≤ (μ : ℝ) * poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hlog_le_rpow ha_pos.le)
        _ = (μ : ℝ) * (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) := by ring
    calc (poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ 2
        ≤ ((μ : ℝ) * (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖))) ^ 2 :=
          pow_le_pow_left₀
            (div_nonneg (poleScale_nonneg f a) (Real.rpow_nonneg (norm_nonneg _) _)) hbase_le 2
      _ = (μ : ℝ) ^ 2 * (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ 2 :=
          mul_pow _ _ 2
  have hpole_far' : Summable (S_far.indicator u_term) :=
    summable_subtype_iff_indicator.mp hpole_far
  have hpole_all_ind : Summable (S₀.indicator u_term) := by
    refine hpole_far'.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine hfin_near.subset fun a ha_neq ↦ ?_
    by_cases ha_S₀ : a ∈ S₀
    · refine ⟨ha_S₀, fun ha_far ↦ ha_neq ?_⟩
      simp [Set.indicator_of_mem ha_S₀, Set.indicator_of_mem ha_far]
    · exfalso; apply ha_neq
      have ha_not_far : a ∉ S_far := fun h ↦ ha_S₀ h.1
      simp [Set.indicator_of_notMem ha_S₀, Set.indicator_of_notMem ha_not_far]
  exact (summable_subtype_iff_indicator.mpr hpole_all_ind).congr fun _ ↦ rfl

/-- **Upward exponent monotonicity of `poleSeriesSummable` for positive exponents.** Whenever
`0 < t₁ ≤ t₂` and `poleSeriesSummable f S μ t₁`, one has `poleSeriesSummable f S μ t₂`. -/
theorem poleSeriesSummable_mono_exponent {f : ℂ → ℂ} {S : Set ℂ} {μ : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (h : poleSeriesSummable f S μ t₁) :
    poleSeriesSummable f S μ t₂ := by
  rw [poleSeriesSummable_iff] at h ⊢
  let x : ↥(S \ {0}) → ℝ := fun a ↦ poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))
  have hx_nonneg : ∀ a, 0 ≤ x a := fun a ↦
    div_nonneg (poleScale_nonneg f a) (Real.rpow_nonneg (norm_nonneg _) _)
  have hlim : Tendsto (fun a : ↥(S \ {0}) ↦ x a ^ t₁) Filter.cofinite (𝓝 0) :=
    h.tendsto_cofinite_zero
  have hev_lt1 : ∀ᶠ a : ↥(S \ {0}) in Filter.cofinite, x a ^ t₁ < 1 :=
    hlim.eventually (gt_mem_nhds one_pos)
  let B_small : Set ↥(S \ {0}) := {a | x a ^ t₁ < 1}
  have hfin_compl : B_smallᶜ.Finite := Filter.eventually_cofinite.mp hev_lt1
  let v_term : ↥(S \ {0}) → ℝ := fun a ↦ x a ^ t₂
  have hsum_small : Summable (fun a : ↥B_small ↦ v_term a) := by
    have hsub1 : Summable (fun a : ↥B_small ↦ x a.val ^ t₁) :=
      (h.comp_injective Subtype.val_injective).congr fun _ ↦ rfl
    refine Summable.of_nonneg_of_le (fun a ↦ Real.rpow_nonneg (hx_nonneg a.val) _)
        (fun a ↦ ?_) hsub1
    dsimp [v_term]
    rcases eq_or_lt_of_le (hx_nonneg a.val) with h0 | hpos
    · rw [← h0, Real.zero_rpow ht₁.ne', Real.zero_rpow (ht₁.trans_le hle).ne']
    · have hx_le1 : x a.val ≤ 1 := by
        by_contra hgt
        have hge1 : 1 ≤ x a.val ^ t₁ := Real.one_le_rpow (le_of_lt (not_le.mp hgt)) ht₁.le
        exact a.property.not_ge hge1
      exact Real.rpow_le_rpow_of_exponent_ge hpos hx_le1 hle
  have hsum_small' : Summable (B_small.indicator v_term) :=
    summable_subtype_iff_indicator.mp hsum_small
  refine hsum_small'.congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine hfin_compl.subset fun a ha_neq ↦ ?_
  intro haB
  exact ha_neq (Set.indicator_of_mem haB _)

/-- For `f ∈ B`, `S ⊆ meromorphicPoles f`, `μ ≥ 1`, and every `t ≥ 2`, `poleSeriesSummable f S μ t`
holds. -/
theorem poleSeriesSummable_of_two_le {f : ℂ → ℂ} (hf : InClassB f) {S : Set ℂ}
    (hS : S ⊆ meromorphicPoles f) {μ : ℕ} (hμ : 1 ≤ μ) {t : ℝ} (ht : 2 ≤ t) :
    poleSeriesSummable f S μ t :=
  poleSeriesSummable_mono_exponent two_pos ht (poleSeriesSummable_two hf hS hμ)

/-- For `f ∈ B`, an infinite subset `S ⊆ meromorphicPoles f`, `μ ≥ 1`, and any `t ≤ 0`,
`¬ poleSeriesSummable f S μ t`. -/
theorem InClassB.not_poleSeriesSummable_of_nonpos {f : ℂ → ℂ} (hf : InClassB f) {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {μ : ℕ} (hμ : 1 ≤ μ)
    {t : ℝ} (ht : t ≤ 0) :
    ¬ poleSeriesSummable f S μ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_neg
  · exact not_poleSeriesSummable_zero_of_infinite f hS_inf μ
  · intro hsum_t
    have hsum2 : poleSeriesSummable f S μ 2 := poleSeriesSummable_two hf hS_sub hμ
    rw [poleSeriesSummable_iff] at hsum_t hsum2
    let x : ↥(S \ {0}) → ℝ := fun a ↦ poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))
    have hx_pos : ∀ a : ↥(S \ {0}), 0 < x a := fun a ↦
      div_pos (poleScale_pos hf.meromorphicOn (hS_sub a.property.1))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr a.property.2) _)
    have hev1 : ∀ᶠ a : ↥(S \ {0}) in Filter.cofinite, x a ^ (2 : ℝ) < 1 :=
      hsum2.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
    have hev2 : ∀ᶠ a : ↥(S \ {0}) in Filter.cofinite, x a ^ t < 1 :=
      hsum_t.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
    have : Infinite ↥(S \ {0}) := (hS_inf.sdiff (finite_singleton 0)).to_subtype
    obtain ⟨a, ha2, hat⟩ := (hev1.and hev2).exists
    have hxa_le1 : x a ≤ 1 := by
      by_contra hgt
      exact ha2.not_ge (Real.one_le_rpow (le_of_lt (not_le.mp hgt)) zero_le_two)
    exact hat.not_ge (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hx_pos a) hxa_le1 ht_neg.le)

/-- **Critical-exponent bounds for `poleSeriesCriticalExponentOn`.** If `f ∈ B`,
`S ⊆ meromorphicPoles f` is infinite, and `μ ≥ 1`, then
`0 ≤ poleSeriesCriticalExponentOn f S μ ≤ 2`. -/
theorem poleSeriesCriticalExponentOn_mem_Icc {f : ℂ → ℂ} (hf : InClassB f) {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {μ : ℕ} (hμ : 1 ≤ μ) :
    0 ≤ poleSeriesCriticalExponentOn f S μ ∧ poleSeriesCriticalExponentOn f S μ ≤ 2 := by
  rw [poleSeriesCriticalExponentOn_def]
  have hbdd : BddBelow {t : ℝ | poleSeriesSummable f S μ t} := by
    refine ⟨0, fun t ht ↦ ?_⟩
    by_contra hlt
    exact hf.not_poleSeriesSummable_of_nonpos hS_sub hS_inf hμ (le_of_lt (not_le.mp hlt)) ht
  have h2_mem : (2 : ℝ) ∈ {t : ℝ | poleSeriesSummable f S μ t} :=
    poleSeriesSummable_two hf hS_sub hμ
  exact ⟨le_csInf ⟨2, h2_mem⟩ fun t ht ↦ by
    by_contra hlt
    exact hf.not_poleSeriesSummable_of_nonpos hS_sub hS_inf hμ (le_of_lt (not_le.mp hlt)) ht,
    csInf_le hbdd h2_mem⟩

/-- Below `poleSeriesCriticalExponentOn f S μ`, `poleSeriesSummable f S μ t` fails. -/
theorem not_poleSeriesSummable_of_lt_criticalExponentOn {f : ℂ → ℂ} (hf : InClassB f) {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {μ : ℕ} (hμ : 1 ≤ μ) {t : ℝ}
    (ht : t < poleSeriesCriticalExponentOn f S μ) :
    ¬ poleSeriesSummable f S μ t := by
  intro hsum
  have hbdd : BddBelow {u : ℝ | poleSeriesSummable f S μ u} :=
    ⟨0, fun u hu ↦ by
      by_contra hlt
      exact hf.not_poleSeriesSummable_of_nonpos hS_sub hS_inf hμ (le_of_lt (not_le.mp hlt)) hu⟩
  rw [poleSeriesCriticalExponentOn_def] at ht
  exact ht.not_ge (csInf_le hbdd hsum)

/-- Above `poleSeriesCriticalExponentOn f S μ`, `poleSeriesSummable f S μ t` holds. -/
theorem poleSeriesSummable_of_gt_criticalExponentOn {f : ℂ → ℂ} (hf : InClassB f) {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {μ : ℕ} (hμ : 1 ≤ μ) {t : ℝ}
    (ht : poleSeriesCriticalExponentOn f S μ < t) :
    poleSeriesSummable f S μ t := by
  rw [poleSeriesCriticalExponentOn_def] at ht
  obtain ⟨u, hu_sum, hu_lt⟩ :=
    exists_lt_of_csInf_lt ⟨2, poleSeriesSummable_two hf hS_sub hμ⟩ ht
  have hu_pos : 0 < u := by
    by_contra hle
    exact hf.not_poleSeriesSummable_of_nonpos hS_sub hS_inf hμ (not_lt.mp hle) hu_sum
  exact poleSeriesSummable_mono_exponent hu_pos hu_lt.le hu_sum

/-- **Bounds on the truncated critical exponent $\delta_M(f)$:** if `f ∈ B` and
`meromorphicPolesLE f M` is infinite, then `0 ≤ poleSeriesCriticalExponentLE f M ≤ 2`. -/
theorem poleSeriesCriticalExponentLE_mem_Icc {f : ℂ → ℂ} (hf : InClassB f) {M : ℕ}
    (hinf : (meromorphicPolesLE f M).Infinite) :
    0 ≤ poleSeriesCriticalExponentLE f M ∧ poleSeriesCriticalExponentLE f M ≤ 2 := by
  rw [poleSeriesCriticalExponentLE_def]
  exact poleSeriesCriticalExponentOn_mem_Icc hf (meromorphicPolesLE_subset f M) hinf
    (poleMultiplicityLimsupLE_spec hinf).1

/-- **Bounds on the global critical exponent $\delta(f)$:** if `f ∈ B`, `meromorphicPoles f` is
infinite, and `{a ∈ meromorphicPoles f | B < poleMultiplicity f a}` is finite for some `B : ℕ`, then
`0 ≤ poleSeriesCriticalExponent f ≤ 2`. -/
theorem poleSeriesCriticalExponent_mem_Icc {f : ℂ → ℂ} (hf : InClassB f)
    (hinf : (meromorphicPoles f).Infinite) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    0 ≤ poleSeriesCriticalExponent f ∧ poleSeriesCriticalExponent f ≤ 2 := by
  rw [poleSeriesCriticalExponent_def]
  exact poleSeriesCriticalExponentOn_mem_Icc hf Subset.rfl hinf
    (one_le_maxPoleMultiplicityLimsup hinf hB).1

end CriticalExponentBounds

end Dynamics
