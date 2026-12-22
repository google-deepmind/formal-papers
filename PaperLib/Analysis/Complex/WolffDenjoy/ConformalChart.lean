/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.Complex.HyperbolicDomain
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Automorphism
import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Upper Half-Plane Sectors, Conformal Chart Rigidity, and Hyperbolic Disk Maps

Builds on `PaperLib.Analysis.Complex.AngularDerivative` and
`PaperLib.Analysis.Complex.HyperbolicDomain` to develop:

1. **Upper half-plane sectors & Cayley conformal-chart rigidity**:
   `Complex.uhpSector`, equivalence between approaching `cobounded ℂ` in `uhpSector c` and
   approaching `τ ∈ sphere 0 1` in `stolzRegion τ M` under `z ↦ I * (τ + z) / (τ - z)`, and
   affine rigidity `Complex.aut_uhp_eq_affine_of_tendsto_cobounded` (and its disc-to-UHP
   corollary).
2. **Hyperbolic disk self-maps, non-tangential orbit convergence, and extremal hyperbolic rate**:
   `Complex.IsHyperbolicDiskMap`, equivalence with `HasAngularDerivAt`, non-tangential orbit
   containment `Complex.uhp_orbit_sector_uniform` and
   `Complex.IsHyperbolicDiskMap.exists_stolzRegion_iterate`,
   `Complex.HasExtremalHyperbolicRateOn`, `Complex.HasExtremalHyperbolicRate`, basepoint and
   initial-point independence, and conformal-isometry transfer.

## Main declarations

- `Complex.uhpSector`, `Complex.uhpSector_def`, `Complex.mem_uhpSector_iff`,
  `Complex.tendsto_cayley_cobounded_uhpSector`,
  `Complex.tendsto_invCayley_nhdsWithin_stolzRegion`,
  `Complex.tendsto_cayley_uhpSector_iff_tendsto_stolzRegion`,
  `Complex.hasNontangentialLimit_iff_tendsto_uhpSector`.
- `Complex.aut_uhp_eq_affine_of_tendsto_cobounded`,
  `Complex.biholomorph_ball_uhp_eq_affine_cayley_of_tendsto_cobounded`.
- `Complex.IsHyperbolicDiskMap`, `Complex.isHyperbolicDiskMap_iff_hasAngularDerivAt`,
  `Complex.uhp_orbit_sector_uniform`, `Complex.IsHyperbolicDiskMap.exists_stolzRegion_iterate`.
- `Complex.HasExtremalHyperbolicRateOn`, `Complex.HasExtremalHyperbolicRate`,
  `Complex.hasExtremalHyperbolicRateOn_iff_forall`,
  `Complex.domainHyperbolicDist_eq_of_biholomorph`,
  `Complex.domainHyperbolicDist_upperHalfPlane_eq`,
  `Complex.hasExtremalHyperbolicRateOn_iff_of_biholomorph`.

## References

* Rahim Kargar, *Characterizations of extremal hyperbolic rates via Herglotz measures and
  Koenigs linearization*, arXiv:2608.18781 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ComplexConjugate ENNReal Manifold UpperHalfPlane

namespace Complex

/-! ### Section 1: Upper Half-Plane Sectors & Cayley Conformal-Chart Rigidity -/

section SectorsAndRigidity

/-- The non-tangential **upper half-plane sector** at infinity of aperture `c`:
`{w : ℂ | 0 < w.im ∧ |w.re| < c * w.im}`. -/
def uhpSector (c : ℝ) : Set ℂ :=
  {w : ℂ | 0 < w.im ∧ |w.re| < c * w.im}

/-- Defining formula for `Complex.uhpSector`. -/
theorem uhpSector_def (c : ℝ) :
    uhpSector c = {w : ℂ | 0 < w.im ∧ |w.re| < c * w.im} := by rfl

/-- Membership characterization for `Complex.uhpSector`. -/
@[simp, grind =]
theorem mem_uhpSector_iff {c : ℝ} {w : ℂ} :
    w ∈ uhpSector c ↔ 0 < w.im ∧ |w.re| < c * w.im := Iff.rfl

/-- Every sector `uhpSector c` is contained in the open upper half-plane `{w : ℂ | 0 < w.im}`. -/
theorem uhpSector_subset_upperHalfPlane (c : ℝ) :
    uhpSector c ⊆ {w : ℂ | 0 < w.im} := fun _ hw ↦ hw.1

/-- Monotonicity of `uhpSector` in the aperture parameter `c`. -/
theorem uhpSector_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) : uhpSector c₁ ⊆ uhpSector c₂ :=
  fun _ hw ↦ ⟨hw.1, hw.2.trans_le (mul_le_mul_of_nonneg_right hc hw.1.le)⟩

/-- Every sector `uhpSector c` is open in `ℂ`. -/
theorem isOpen_uhpSector (c : ℝ) : IsOpen (uhpSector c) := by
  have h1 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {w : ℂ | |w.re| < c * w.im} :=
    isOpen_lt (Complex.continuous_re.abs) (continuous_const.mul Complex.continuous_im)
  simpa only [uhpSector_def, Set.ofPred_and] using h1.inter h2

/-- Every sector `uhpSector c` is convex over `ℝ`. -/
theorem convex_uhpSector (c : ℝ) : Convex ℝ (uhpSector c) := by
  intro u hu v hv a b ha hb hab
  simp only [mem_uhpSector_iff, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul,
    Complex.add_re, Complex.re_ofReal_mul] at hu hv ⊢
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith]; linarith [hv.1]
    · nlinarith [hu.1, hv.1]
  · calc |a * u.re + b * v.re|
        ≤ |a * u.re| + |b * v.re| := abs_add_le _ _
      _ = a * |u.re| + b * |v.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (c * u.im) + b * (c * v.im) := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · rw [show b = 1 by linarith]; linarith [hv.2]
          · have h1 : a * |u.re| < a * (c * u.im) := mul_lt_mul_of_pos_left hu.2 ha_pos
            have h2 : b * |v.re| ≤ b * (c * v.im) := mul_le_mul_of_nonneg_left hv.2.le hb
            linarith
      _ = c * (a * u.im + b * v.im) := by ring

/-- Positive scaling preserves `uhpSector c`. -/
theorem pos_mul_mem_uhpSector {c r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ uhpSector c) :
    (r : ℂ) * w ∈ uhpSector c := by
  rw [mem_uhpSector_iff] at hw ⊢
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.mul_re, sub_zero, abs_mul, abs_of_pos hr]
  exact ⟨mul_pos hr hw.1, by nlinarith [hw.2]⟩

/-- Positive witness for `Complex.uhpSector`: `I ∈ uhpSector 1`. -/
theorem I_mem_uhpSector_one : I ∈ uhpSector 1 := by
  simp

/-- Negative witness for `Complex.uhpSector`: `1 + I ∉ uhpSector (1 / 2)`. -/
theorem one_add_I_notMem_uhpSector_half : (1 : ℂ) + I ∉ uhpSector (1 / 2) := by
  simp; norm_num

/-- For `c > 0`, the filter `cobounded ℂ ⊓ 𝓟 (uhpSector c)` is nontrivial. -/
theorem nhdsWithin_cobounded_uhpSector_neBot {c : ℝ} (hc : 0 < c) :
    (cobounded ℂ ⊓ 𝓟 (uhpSector c)).NeBot := by
  have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * I) atTop
      (cobounded ℂ ⊓ 𝓟 (uhpSector c)) := by
    refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
    · have hnorm : ∀ n : ℕ, ‖((n + 1 : ℝ) : ℂ) * I‖ = (n : ℝ) + 1 := fun n ↦ by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by positivity)]
      simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    · refine Eventually.of_forall fun n ↦ ?_
      rw [mem_uhpSector_iff]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simpa [hn] using mul_pos hc hn
  exact ht.neBot

/-- Along `cobounded ℂ ⊓ 𝓟 (uhpSector c)`, the imaginary part tends to `+∞`. -/
theorem tendsto_im_atTop_of_cobounded_uhpSector (c : ℝ) :
    Tendsto Complex.im (cobounded ℂ ⊓ 𝓟 (uhpSector c)) atTop := by
  rcases le_or_gt c 0 with hc0 | hc0
  · have hem : uhpSector c = ∅ := by
      ext w; simp only [mem_uhpSector_iff, mem_empty_iff_false, iff_false, not_and]
      intro hw hlt
      have : c * w.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hw.le
      linarith [abs_nonneg w.re]
    simp [hem]
  · refine tendsto_atTop.mpr fun R ↦ ?_
    have hbd : 0 < √(c ^ 2 + 1) := by positivity
    have h1 : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c),
        max R 0 * √(c ^ 2 + 1) ≤ ‖w‖ :=
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop (max R 0 * √(c ^ 2 + 1))).filter_mono
        inf_le_left
    have h2 : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c), w ∈ uhpSector c :=
      mem_inf_of_right (mem_principal_self _)
    filter_upwards [h1, h2] with w hle hw
    rw [mem_uhpSector_iff] at hw
    have hnorm_lt : ‖w‖ < √(c ^ 2 + 1) * w.im := by
      have hsq : ‖w‖ ^ 2 < (√(c ^ 2 + 1) * w.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
        have hre2 : w.re ^ 2 < (c * w.im) ^ 2 := by
          rw [← sq_abs w.re]
          exact sq_lt_sq' (by linarith [abs_nonneg w.re]) hw.2
        nlinarith [hw.1]
      exact (sq_lt_sq₀ (norm_nonneg w) (mul_nonneg hbd.le hw.1.le)).mp hsq
    have hle' : max R 0 * √(c ^ 2 + 1) < √(c ^ 2 + 1) * w.im := hle.trans_lt hnorm_lt
    have hlt : max R 0 < w.im := by
      rw [mul_comm (max R 0)] at hle'
      exact lt_of_mul_lt_mul_left hle' hbd.le
    exact (le_max_left R 0).trans hlt.le

private lemma im_cayley_rot {τ z : ℂ} (hτ : ‖τ‖ = 1) :
    (I * (τ + z) / (τ - z)).im = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hmul : τ * starRingEnd ℂ τ = 1 := by rw [Complex.mul_conj', hτ]; norm_num
  have h1 : I * (τ + z) / (τ - z) = I * ((τ + z) / (τ - z)) := by ring
  rw [h1, mul_im, I_re, zero_mul, I_im, one_mul, zero_add, div_re, Complex.normSq_eq_norm_sq,
    ← add_div]
  congr 1
  have hτ2 : τ.re ^ 2 + τ.im ^ 2 = 1 := by
    have := Complex.normSq_apply τ; rw [Complex.normSq_eq_norm_sq, hτ, one_pow] at this; nlinarith
  have hz2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    have := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at this; nlinarith
  simp only [add_re, add_im, sub_re, sub_im]
  nlinarith

private lemma cayley_rot_eq_one {τ z : ℂ} (hτ : ‖τ‖ = 1) :
    I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) = I * (τ + z) / (τ - z) := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hmul : τ * starRingEnd ℂ τ = 1 := by rw [Complex.mul_conj', hτ]; norm_num
  rw [← show τ * (1 + starRingEnd ℂ τ * z) = τ + z by linear_combination z * hmul,
    ← show τ * (1 - starRingEnd ℂ τ * z) = τ - z by linear_combination -z * hmul]
  field_simp [hτ0]

private lemma invCayley_rot_left {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ ball (0 : ℂ) 1) :
    τ * ((I * (τ + z) / (τ - z) - I) / (I * (τ + z) / (τ - z) + I)) = z := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hmul : τ * starRingEnd ℂ τ = 1 := by rw [Complex.mul_conj', hτ]; norm_num
  have hrot : starRingEnd ℂ τ * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτ, one_mul]
    exact mem_ball_zero_iff.mp hz
  have him : 0 < (I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z)).im :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hrot
  have hden : I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) + I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg him.le
  have h1z : 1 - starRingEnd ℂ τ * z ≠ 0 := fun h ↦ by
    have h1 : starRingEnd ℂ τ * z = 1 := (sub_eq_zero.mp h).symm
    simp [h1] at hrot
  rw [← cayley_rot_eq_one hτ]
  have hcalc : (I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) - I) /
      (I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) + I) =
      starRingEnd ℂ τ * z := by
    rw [div_eq_iff hden]; field_simp [h1z]; ring
  rw [hcalc, ← mul_assoc, hmul, one_mul]

private lemma cayley_rot_right {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : 0 < w.im) :
    I * (τ + τ * ((w - I) / (w + I))) / (τ - τ * ((w - I) / (w + I))) = w := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hwI : w + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw.le
  have hsub : τ - τ * ((w - I) / (w + I)) ≠ 0 := by
    rw [show τ - τ * ((w - I) / (w + I)) = τ * (2 * I / (w + I)) by field_simp [hwI]; ring]
    exact mul_ne_zero hτ0 (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hwI)
  rw [div_eq_iff hsub]
  field_simp [hwI]
  ring

private lemma invCayley_rot_mapsTo {τ : ℂ} (hτ : ‖τ‖ = 1) :
    MapsTo (fun w : ℂ ↦ τ * ((w - I) / (w + I))) {w : ℂ | 0 < w.im} (ball (0 : ℂ) 1) := by
  intro w hw
  rw [mem_ball_zero_iff, norm_mul, hτ, one_mul]
  exact mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hw)

private lemma cayley_rot_mapsTo {τ : ℂ} (hτ : ‖τ‖ = 1) :
    MapsTo (fun z : ℂ ↦ I * (τ + z) / (τ - z)) (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im} := by
  intro z hz
  change 0 < (I * (τ + z) / (τ - z)).im
  rw [im_cayley_rot hτ]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hτ]
  exact div_pos (by nlinarith [norm_nonneg z]) (pow_pos (norm_pos_iff.mpr hne) 2)

/-- Under the rotated Cayley chart `z ↦ I * (τ + z) / (τ - z)` (`‖τ‖ = 1`), approaching `τ`
within any Stolz region `stolzRegion τ M` (`M > 1`) pushes forward into
`cobounded ℂ ⊓ 𝓟 (uhpSector (2 * M))`. -/
theorem tendsto_cayley_cobounded_uhpSector {τ : ℂ} (hτ : ‖τ‖ = 1) {M : ℝ} (hM : 1 < M) :
    Tendsto (fun z : ℂ ↦ I * (τ + z) / (τ - z)) (𝓝[stolzRegion τ M] τ)
      (cobounded ℂ ⊓ 𝓟 (uhpSector (2 * M))) := by
  have hmul : starRingEnd ℂ τ * τ = 1 := by rw [Complex.conj_mul', hτ]; norm_num
  refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
  · have hrot : Tendsto (fun z : ℂ ↦ starRingEnd ℂ τ * z) (𝓝[stolzRegion τ M] τ) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun z : ℂ ↦ starRingEnd ℂ τ * z) :=
          continuous_const.mul continuous_id
        simpa [hmul] using (hcont.tendsto τ).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz h1
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_stolzRegion_iff.mp hz).1
        have hn : ‖starRingEnd ℂ τ * z‖ = ‖z‖ := by
          rw [norm_mul, Complex.norm_conj, hτ, one_mul]
        rw [h1, norm_one] at hn; linarith
    refine (TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.comp hrot).congr ?_
    intro z; exact cayley_rot_eq_one hτ
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mem_uhpSector_iff, im_cayley_rot hτ]
    obtain ⟨hz_ball, hz_stolz⟩ := mem_stolzRegion_iff.mp hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have hτz_ne : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hτ]
    have hτz_pos : 0 < ‖τ - z‖ := norm_pos_iff.mpr hτz_ne
    have him : 0 < (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 :=
      div_pos (by nlinarith [norm_nonneg z]) (pow_pos hτz_pos 2)
    refine ⟨him, ?_⟩
    have hre_le : |(I * (τ + z) / (τ - z)).re| ≤ ‖I * (τ + z) / (τ - z)‖ :=
      Complex.abs_re_le_norm _
    have hnorm_lt : ‖I * (τ + z) / (τ - z)‖ < 2 / ‖τ - z‖ := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul]
      refine div_lt_div_of_pos_right ?_ hτz_pos
      exact (norm_add_le τ z).trans_lt (by linarith)
    have hstolz : ‖τ - z‖ < M * (1 - ‖z‖ ^ 2) := by
      have h1 : M * (1 - ‖z‖) ≤ M * (1 - ‖z‖ ^ 2) := by
        have : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        exact mul_le_mul_of_nonneg_left this (by linarith)
      exact hz_stolz.trans_le h1
    have hbound : 2 / ‖τ - z‖ ≤ 2 * M * ((1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ hτz_pos (pow_pos hτz_pos 2)]
      nlinarith [mul_le_mul_of_nonneg_left hstolz.le (by positivity : (0 : ℝ) ≤ 2 * ‖τ - z‖)]
    exact (hre_le.trans_lt hnorm_lt).trans_le hbound

private lemma invCayley_stolz_bound {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : 0 < w.im)
    {M : ℝ} (hwI_lt : ‖w + I‖ < M * w.im) :
    ‖τ - τ * ((w - I) / (w + I))‖ < M * (1 - ‖τ * ((w - I) / (w + I))‖) := by
  set z : ℂ := τ * ((w - I) / (w + I))
  have hz_ball : z ∈ ball (0 : ℂ) 1 := invCayley_rot_mapsTo hτ hw
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz_ball)
  have hwI : w + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw.le
  have hτz : τ - z = τ * (2 * I / (w + I)) := by dsimp only [z]; field_simp [hwI]; ring
  have hnorm_τz : ‖τ - z‖ = 2 / ‖w + I‖ := by
    rw [hτz, norm_mul, hτ, one_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have h1z_sq : 1 - ‖z‖ ^ 2 = 4 * w.im / ‖w + I‖ ^ 2 := by
    have hcw : w = I * (τ + z) / (τ - z) := (cayley_rot_right hτ hw).symm
    have him := congrArg Complex.im hcw
    rw [im_cayley_rot hτ] at him
    have hnorm_τz2 : ‖τ - z‖ ^ 2 = 4 / ‖w + I‖ ^ 2 := by rw [hnorm_τz, div_pow]; norm_num
    rw [hnorm_τz2] at him
    rw [him]
    have hwI_pos : 0 < ‖w + I‖ ^ 2 := pow_pos (norm_pos_iff.mpr hwI) 2
    field_simp [hwI_pos.ne']
  have h1z_gt : 2 * w.im / ‖w + I‖ ^ 2 < 1 - ‖z‖ := by
    have hsq : 1 - ‖z‖ ^ 2 < 2 * (1 - ‖z‖) := by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
      nlinarith [norm_nonneg z]
    rw [h1z_sq, show 4 * w.im / ‖w + I‖ ^ 2 = 2 * (2 * w.im / ‖w + I‖ ^ 2) by ring] at hsq
    linarith
  have hwI_pos : 0 < ‖w + I‖ := norm_pos_iff.mpr hwI
  have hstep1 : 2 / ‖w + I‖ < (‖w + I‖ / w.im) * (1 - ‖z‖) := by
    have heq : 2 / ‖w + I‖ = (‖w + I‖ / w.im) * (2 * w.im / ‖w + I‖ ^ 2) := by
      field_simp [hw.ne', hwI_pos.ne']
    rw [heq]
    exact mul_lt_mul_of_pos_left h1z_gt (div_pos hwI_pos hw)
  rw [hnorm_τz]
  exact hstep1.trans (mul_lt_mul_of_pos_right (div_lt_iff₀ hw |>.mpr hwI_lt) h1z_pos)

/-- Under the inverse Cayley chart `w ↦ τ * ((w - I) / (w + I))` (`‖τ‖ = 1`), approaching
`cobounded ℂ` within `uhpSector c` pushes forward into `𝓝[stolzRegion τ (c + 2)] τ`. -/
theorem tendsto_invCayley_nhdsWithin_stolzRegion {τ : ℂ} (hτ : ‖τ‖ = 1) {c : ℝ} :
    Tendsto (fun w : ℂ ↦ τ * ((w - I) / (w + I))) (cobounded ℂ ⊓ 𝓟 (uhpSector c))
      (𝓝[stolzRegion τ (c + 2)] τ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hlim : Tendsto (fun w : ℂ ↦ (w - I) / (w + I)) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1) :=
      TauCeti.tendsto_sub_I_div_add_I_cobounded.mono_left inf_le_left
    simpa using hlim.const_mul τ
  · filter_upwards [mem_inf_of_right (mem_principal_self _),
      (tendsto_im_atTop_of_cobounded_uhpSector c).eventually_ge_atTop 1] with w hw hw1
    rw [mem_uhpSector_iff] at hw
    rw [mem_stolzRegion_iff]
    refine ⟨invCayley_rot_mapsTo hτ hw.1, invCayley_stolz_bound hτ hw.1 ?_⟩
    have h1 : ‖w‖ ≤ |w.re| + w.im := by
      have := Complex.norm_le_abs_re_add_abs_im w
      rwa [abs_of_pos hw.1] at this
    have h2 : ‖w + I‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w I
    linarith [hw.2]

/-- Equivalence between sector limits at infinity in `ℍ` and Stolz-region nontangential limits at
`τ ∈ sphere 0 1` under the rotated Cayley chart `z ↦ I * (τ + z) / (τ - z)`. -/
theorem tendsto_cayley_uhpSector_iff_tendsto_stolzRegion {E : Type*} [TopologicalSpace E]
    {F : ℂ → E} {τ : ℂ} (hτ : ‖τ‖ = 1) {L : E} :
    (∀ c > 0, Tendsto F (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 L)) ↔
      (∀ M > 1, Tendsto (fun z : ℂ ↦ F (I * (τ + z) / (τ - z)))
        (𝓝[stolzRegion τ M] τ) (𝓝 L)) := by
  constructor
  · intro hF M hM
    exact (hF (2 * M) (by positivity)).comp (tendsto_cayley_cobounded_uhpSector hτ hM)
  · intro hS c _
    have hcomp := (hS (c + 2) (by linarith)).comp (tendsto_invCayley_nhdsWithin_stolzRegion hτ)
    refine hcomp.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    exact congrArg F (cayley_rot_right hτ hw.1)

/-- Characterization of `Complex.HasNontangentialLimit` at `τ ∈ sphere 0 1` in terms of
upper half-plane sector limits at infinity via `w ↦ τ * ((w - I) / (w + I))`. -/
theorem hasNontangentialLimit_iff_tendsto_uhpSector {G : ℂ → ℂ} {τ L : ℂ} (hτ : ‖τ‖ = 1) :
    HasNontangentialLimit G τ L ↔
      ∀ c > 0, Tendsto (fun w : ℂ ↦ G (τ * ((w - I) / (w + I))))
        (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 L) := by
  rw [hasNontangentialLimit_iff]
  constructor
  · intro hG c _
    exact (hG (c + 2) (by linarith)).comp (tendsto_invCayley_nhdsWithin_stolzRegion hτ)
  · intro hU M hM
    have hcomp := (hU (2 * M) (by positivity)).comp (tendsto_cayley_cobounded_uhpSector hτ hM)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg G (invCayley_rot_left hτ (mem_stolzRegion_iff.mp hz).1)

/-- **Upper half-plane automorphism rigidity at infinity**: any biholomorphism `Φ` of
`{w : ℂ | 0 < w.im}` onto itself sending `cobounded ℂ ⊓ 𝓟 {w | 0 < w.im}` to `cobounded ℂ` has
the exact real-affine form `Φ w = a * w + b` with `0 < a` and `b : ℝ`. -/
theorem aut_uhp_eq_affine_of_tendsto_cobounded {Φ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | 0 < w.im})
    (hΦ_bij : BijOn Φ {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hΦ_inf : Tendsto Φ (cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.im}) (cobounded ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ w : ℂ, 0 < w.im → Φ w = (a : ℂ) * w + (b : ℂ) := by
  let Φinv : ℂ → ℂ := Function.invFunOn Φ {w : ℂ | 0 < w.im}
  have hΦinv_diff : DifferentiableOn ℂ Φinv {w : ℂ | 0 < w.im} := by
    have h := hΦ_diff.invFunOn UpperHalfPlane.isOpen_upperHalfPlaneSet hΦ_bij.injOn
    rwa [hΦ_bij.image_eq] at h
  have hmem_im : ∀ z : ℍ, (z : ℂ) ∈ Φ '' {w : ℂ | 0 < w.im} := fun z ↦
    hΦ_bij.image_eq.symm ▸ z.im_pos
  let φ : ℍ ≃ₜ ℍ :=
    { toFun := fun z ↦ ⟨Φ z, hΦ_bij.mapsTo z.im_pos⟩
      invFun := fun z ↦ ⟨Φinv z, Function.invFunOn_mem (hmem_im z)⟩
      left_inv := fun z ↦ UpperHalfPlane.ext (hΦ_bij.injOn.leftInvOn_invFunOn z.im_pos)
      right_inv := fun z ↦ UpperHalfPlane.ext <| by
        dsimp only [Φinv]; exact Function.invFunOn_eq (hmem_im z)
      continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        (hΦ_diff.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z ↦ z.im_pos)
      continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        (hΦinv_diff.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z ↦ z.im_pos) }
  have hφ_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := fun z ↦
    mdifferentiableAt_iff_target.mpr ⟨φ.continuous.continuousAt,
      UpperHalfPlane.mdifferentiableAt_iff.mpr
        ((hΦ_diff.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
            fun w hw ↦ by
              simp [Function.comp_apply, φ, UpperHalfPlane.ofComplex_apply_of_im_pos hw]))⟩
  have hφinv_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.symm := fun z ↦
    mdifferentiableAt_iff_target.mpr ⟨φ.symm.continuous.continuousAt,
      UpperHalfPlane.mdifferentiableAt_iff.mpr
        ((hΦinv_diff.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
            fun w hw ↦ by
              simp [Function.comp_apply, φ, UpperHalfPlane.ofComplex_apply_of_im_pos hw]))⟩
  obtain ⟨g, hg, -⟩ :=
    Fuchsian.existsUnique_psl_smul_eq_of_biholomorph_upperHalfPlane φ hφ_mdiff hφinv_mdiff
  induction g using QuotientGroup.induction_on with | H A =>
  have hA_eq : ∀ z : ℍ, ((A • z : ℍ) : ℂ) = Φ z := fun z ↦ by
    have hz := congrArg UpperHalfPlane.coe (hg z)
    rwa [UpperHalfPlane.pslMk_smul] at hz
  have hA10 : A 1 0 = 0 := by
    by_contra hc0
    let s : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ) * I
    have hs_tend : Tendsto s atTop (cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.im}) := by
      refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
      · have hnorm : ∀ n : ℕ, ‖s n‖ = (n : ℝ) + 1 := fun n ↦ by
          dsimp only [s]
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (by positivity)]
        simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      · exact Eventually.of_forall fun n ↦ by
          change 0 < (((n + 1 : ℝ) : ℂ) * I).im
          rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero]
          positivity
    have hΦs_inf : Tendsto (fun n ↦ ‖Φ (s n)‖) atTop atTop :=
      tendsto_norm_cobounded_atTop.comp (hΦ_inf.comp hs_tend)
    have hinv_cb : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa only [norm_inv, Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
    have hnum : Tendsto (fun n : ℕ ↦ (A 0 0 : ℂ) + (A 0 1 : ℂ) / s n) atTop (𝓝 (A 0 0 : ℂ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (A 0 1 : ℂ) / s n) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
          ((hinv_cb.const_mul (A 0 1 : ℂ)).comp (hs_tend.mono_right inf_le_left))
      simpa using tendsto_const_nhds.add hdiv
    have hden : Tendsto (fun n : ℕ ↦ (A 1 0 : ℂ) + (A 1 1 : ℂ) / s n) atTop (𝓝 (A 1 0 : ℂ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (A 1 1 : ℂ) / s n) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
          ((hinv_cb.const_mul (A 1 1 : ℂ)).comp (hs_tend.mono_right inf_le_left))
      simpa using tendsto_const_nhds.add hdiv
    have hlim : Tendsto (fun n : ℕ ↦ Φ (s n)) atTop (𝓝 ((A 0 0 : ℂ) / (A 1 0 : ℂ))) := by
      refine (hnum.div hden (Complex.ofReal_ne_zero.mpr hc0)).congr' ?_
      filter_upwards with n
      have hs_im : 0 < (s n).im := by
        dsimp only [s]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        positivity
      have hs0 : s n ≠ 0 := fun h ↦ by simp [h] at hs_im
      dsimp only [Pi.div_apply]
      rw [← hA_eq ⟨s n, hs_im⟩, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self_apply]
      field_simp [hs0]
    exact not_tendsto_atTop_of_tendsto_nhds hlim.norm hΦs_inf
  have hA_det : A 0 0 * A 1 1 = 1 := by
    have hd := A.det_coe; rw [Matrix.det_fin_two, hA10, mul_zero, sub_zero] at hd; exact hd
  have hA00 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hA_det
  refine ⟨A 0 0 ^ 2, A 0 0 * A 0 1, sq_pos_of_ne_zero hA00, fun w hw ↦ ?_⟩
  have heq := (UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero hA10 ⟨w, hw⟩).symm.trans
    (hA_eq ⟨w, hw⟩)
  push_cast
  exact heq.symm

/-- Any biholomorphism `ψ : ball 0 1 → {w : ℂ | 0 < w.im}` sending `𝓝[ball 0 1] τ`
(`τ ∈ sphere 0 1`) to `cobounded ℂ` has the exact form `ψ z = a * (I * (τ + z) / (τ - z)) + b`
with `0 < a`, `b : ℝ`. -/
theorem biholomorph_ball_uhp_eq_affine_cayley_of_tendsto_cobounded {ψ : ℂ → ℂ} {τ : ℂ}
    (hτ : τ ∈ sphere (0 : ℂ) 1) (hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_bij : BijOn ψ (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im})
    (hψ_inf : Tendsto ψ (𝓝[ball (0 : ℂ) 1] τ) (cobounded ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ψ z = (a : ℂ) * (I * (τ + z) / (τ - z)) + (b : ℂ) := by
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  let ι : ℂ → ℂ := fun w ↦ τ * ((w - I) / (w + I))
  have hι_diff : DifferentiableOn ℂ ι {w : ℂ | 0 < w.im} :=
    (differentiableOn_const τ).mul
      (TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le)
  have hι_bij : BijOn ι {w : ℂ | 0 < w.im} (ball (0 : ℂ) 1) :=
    ⟨invCayley_rot_mapsTo hτ_norm,
      fun w₁ hw₁ w₂ hw₂ heq ↦ by
        have := congrArg (fun z ↦ I * (τ + z) / (τ - z)) heq
        dsimp only [ι] at this
        rwa [cayley_rot_right hτ_norm hw₁, cayley_rot_right hτ_norm hw₂] at this,
      fun z hz ↦ ⟨I * (τ + z) / (τ - z), cayley_rot_mapsTo hτ_norm hz,
        invCayley_rot_left hτ_norm hz⟩⟩
  let Φ : ℂ → ℂ := ψ ∘ ι
  have hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | 0 < w.im} :=
    hψ_diff.comp hι_diff hι_bij.mapsTo
  have hΦ_bij : BijOn Φ {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := hψ_bij.comp hι_bij
  have hι_tend : Tendsto ι (cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.im}) (𝓝[ball (0 : ℂ) 1] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [ι] using (TauCeti.tendsto_sub_I_div_add_I_cobounded.mono_left inf_le_left).const_mul τ
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
      exact hι_bij.mapsTo hw
  obtain ⟨a, b, ha, hΦ_eq⟩ := aut_uhp_eq_affine_of_tendsto_cobounded hΦ_diff hΦ_bij
    (hψ_inf.comp hι_tend)
  refine ⟨a, b, ha, fun z hz ↦ ?_⟩
  have h := hΦ_eq (I * (τ + z) / (τ - z)) (cayley_rot_mapsTo hτ_norm hz)
  dsimp only [Φ, Function.comp_apply, ι] at h
  rwa [invCayley_rot_left hτ_norm hz] at h

end SectorsAndRigidity

/-! ### Section 2: Hyperbolic Disk Self-Maps, Non-Tangential Orbits, and Extremal Rate -/

section HyperbolicDiskAndExtremalRate

/-- A holomorphic self-map `g` of `ball 0 1` is a **hyperbolic disk self-map** with Denjoy–Wolff
point `τ ∈ sphere 0 1` and angular derivative `α ∈ (0, 1)` if `g` has no interior fixed point,
every orbit converges to `τ`, and `lowerDilationLim g τ = α`. -/
def IsHyperbolicDiskMap (g : ℂ → ℂ) (τ : ℂ) (α : ℝ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
  MapsTo g (ball 0 1) (ball 0 1) ∧
  (∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) ∧
  τ ∈ sphere (0 : ℂ) 1 ∧
  (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ g^[n] z) atTop (𝓝 τ)) ∧
  lowerDilationLim g τ = (α : EReal) ∧
  0 < α ∧
  α < 1

/-- Defining formula for `Complex.IsHyperbolicDiskMap`. -/
theorem isHyperbolicDiskMap_def (g : ℂ → ℂ) (τ : ℂ) (α : ℝ) :
    IsHyperbolicDiskMap g τ α ↔
      DifferentiableOn ℂ g (ball 0 1) ∧
      MapsTo g (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) ∧
      τ ∈ sphere (0 : ℂ) 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ g^[n] z) atTop (𝓝 τ)) ∧
      lowerDilationLim g τ = (α : EReal) ∧
      0 < α ∧
      α < 1 := Iff.rfl

/-- Characterization of `Complex.IsHyperbolicDiskMap`. -/
@[simp, grind =]
theorem isHyperbolicDiskMap_iff {g : ℂ → ℂ} {τ : ℂ} {α : ℝ} :
    IsHyperbolicDiskMap g τ α ↔
      DifferentiableOn ℂ g (ball 0 1) ∧
      MapsTo g (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) ∧
      τ ∈ sphere (0 : ℂ) 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ g^[n] z) atTop (𝓝 τ)) ∧
      lowerDilationLim g τ = (α : EReal) ∧
      0 < α ∧
      α < 1 := Iff.rfl

theorem IsHyperbolicDiskMap.differentiableOn {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : DifferentiableOn ℂ g (ball 0 1) := h.1

theorem IsHyperbolicDiskMap.mapsTo {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : MapsTo g (ball 0 1) (ball 0 1) := h.2.1

theorem IsHyperbolicDiskMap.ne_self {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : g z ≠ z := h.2.2.1 z hz

theorem IsHyperbolicDiskMap.mem_sphere {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : τ ∈ sphere (0 : ℂ) 1 := h.2.2.2.1

theorem IsHyperbolicDiskMap.tendsto_iterate {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ g^[n] z) atTop (𝓝 τ) := h.2.2.2.2.1 z hz

theorem IsHyperbolicDiskMap.lowerDilationLim_eq {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : lowerDilationLim g τ = (α : EReal) := h.2.2.2.2.2.1

theorem IsHyperbolicDiskMap.alpha_pos {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : 0 < α := h.2.2.2.2.2.2.1

theorem IsHyperbolicDiskMap.alpha_lt_one {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : α < 1 := h.2.2.2.2.2.2.2

theorem IsHyperbolicDiskMap.not_isEllipticAut {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : ¬ IsEllipticAut g := fun hell ↦ by
  obtain ⟨_, _, z, hz, hgz⟩ := isEllipticAut_iff.mp hell
  exact h.ne_self hz hgz

theorem IsHyperbolicDiskMap.tendstoLocallyUniformlyOn_iterate {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) :
    TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ τ) atTop (ball 0 1) := by
  obtain ⟨p, ⟨_, hconv, _, _⟩, _⟩ := denjoy_wolff h.differentiableOn h.mapsTo h.not_isEllipticAut
  have hp : p = τ := tendsto_nhds_unique (hconv.tendsto_at (mem_ball_self one_pos))
    (h.tendsto_iterate (mem_ball_self one_pos))
  rwa [← hp]

/-- Characterization of `Complex.IsHyperbolicDiskMap` via `HasAngularDerivAt g τ τ α` and
`α < 1`. -/
theorem isHyperbolicDiskMap_iff_hasAngularDerivAt {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1)) :
    IsHyperbolicDiskMap g τ α ↔ HasAngularDerivAt g τ τ (α : ℂ) ∧ α < 1 := by
  constructor
  · intro h
    refine ⟨?_, h.alpha_lt_one⟩
    have hτ : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp h.mem_sphere
    obtain ⟨_, η, _, _, hang, _, hcnorm⟩ :=
      julia_caratheodory_eq hg hmaps hτ h.lowerDilationLim_eq
    have hη_eq : η = τ := by
      have hnot := h.not_isEllipticAut
      obtain ⟨w, ⟨_, hconv, _, hbd⟩, _⟩ := denjoy_wolff hg hmaps hnot
      have hw : w = τ := tendsto_nhds_unique (hconv.tendsto_at (mem_ball_self one_pos))
        (h.tendsto_iterate (mem_ball_self one_pos))
      rw [hw] at hbd
      exact hang.hasNontangentialLimit.unique hτ (hbd h.mem_sphere).1
    rw [hη_eq] at hang
    rwa [show starRingEnd ℂ τ * τ * (α : ℂ) = (α : ℂ) by
      rw [Complex.conj_mul', hτ]; norm_num] at hang
  · rintro ⟨hang, hα1⟩
    have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
    obtain ⟨hα_pos, hα_eq⟩ := hang.eq_real_of_fixedPt hg hmaps
    have hα_pos' : 0 < α := by
      have hre := congrArg Complex.re hα_eq
      simp only [Complex.ofReal_re] at hre
      rw [hre]; exact hα_pos
    obtain ⟨_, hdil, _, _⟩ := hang.eq_mul_lowerDilationLim hg hmaps
    have hnorm_α : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_of_nonneg hα_pos'.le]
    rw [hnorm_α] at hdil
    have hnofix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z := fun z hz hgz ↦ by
      have hj := julia_lemma_of_hasAngularDerivAt hg hmaps hang z hz
      rw [hgz, hnorm_α] at hj
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hpos : 0 < ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) :=
        div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hτ])) 2)
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1)
      have hmul : 1 * (‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) ≤ α * (‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
        simpa using hj
      have hα_ge : 1 ≤ α := le_of_mul_le_mul_right hmul hpos
      linarith
    have hnot : ¬ IsEllipticAut g := fun hell ↦ by
      obtain ⟨_, _, z, hz, hgz⟩ := isEllipticAut_iff.mp hell; exact hnofix z hz hgz
    obtain ⟨w, ⟨hw_cl, hconv, _, _⟩, _⟩ := denjoy_wolff hg hmaps hnot
    have hw_eq : w = τ :=
      eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt hg hmaps hw_cl hconv hα1.le hang
    exact ⟨hg, hmaps, hnofix, mem_sphere_zero_iff_norm.mpr hτ,
      fun _ hz ↦ hw_eq ▸ hconv.tendsto_at hz, hdil, hα_pos', hα1⟩

theorem IsHyperbolicDiskMap.hasAngularDerivAt {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (h : IsHyperbolicDiskMap g τ α) : HasAngularDerivAt g τ τ (α : ℂ) :=
  ((isHyperbolicDiskMap_iff_hasAngularDerivAt h.differentiableOn h.mapsTo).mp h).1

/-- Uniform sector containment for forward orbits of a holomorphic self-map `f` of
`{w : ℂ | 0 < w.im}` satisfying `lam * w.im ≤ (f w).im` (`1 < lam`) on a set `S ⊆ uhpSector C_in`
whose initial step lengths are bounded by `D`. -/
theorem uhp_orbit_sector_uniform {f : ℂ → ℂ} {lam : ℝ}
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hstep_im : ∀ w : ℂ, 0 < w.im → lam * w.im ≤ (f w).im)
    {S : Set ℂ} (hS_uhp : S ⊆ {w : ℂ | 0 < w.im}) {C_in D : ℝ} (hC_in : 0 < C_in)
    (hS_sec : S ⊆ uhpSector C_in)
    (hS_dist : ∀ w : ℂ, ∀ hw : w ∈ S,
      dist (⟨f w, hf_maps (hS_uhp hw)⟩ : ℍ) ⟨w, hS_uhp hw⟩ ≤ D) :
    ∃ C₁ > 0, ∀ w ∈ S, ∀ k : ℕ, f^[k] w ∈ uhpSector C₁ := by
  set C₁ : ℝ := C_in + (Real.exp (max D 0) - 1) / (1 - lam⁻¹) + 1
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  have hlam_inv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ (Real.exp (max D 0) - 1) / (1 - lam⁻¹) :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (le_max_right D 0)))
        (sub_pos.mpr hlam_inv_lt).le
    linarith
  refine ⟨C₁, hC₁_pos, fun w₀ hw₀ n ↦ ?_⟩
  let w : ℕ → ℍ := fun k ↦ ⟨f^[k] w₀, hf_maps.iterate k (hS_uhp hw₀)⟩
  have him_le : ∀ {k m : ℕ}, k ≤ m → (w k).im ≤ lam⁻¹ ^ (m - k) * (w m).im := fun {k m} hkm ↦ by
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      have hk_step : (w m).im ≤ lam⁻¹ * (w (m + 1)).im := by
        have hst : lam * (w m).im ≤ (w (m + 1)).im := by
          simpa [w, Function.iterate_succ_apply'] using hstep_im _ (w m).im_pos
        have hmul := mul_le_mul_of_nonneg_left hst hlam_inv_pos.le
        rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at hmul
      rw [Nat.succ_sub hkm, pow_succ']
      calc (w k).im ≤ lam⁻¹ ^ (m - k) * (w m).im := ih
        _ ≤ lam⁻¹ ^ (m - k) * (lam⁻¹ * (w (m + 1)).im) :=
            mul_le_mul_of_nonneg_left hk_step (pow_nonneg hlam_inv_pos.le _)
        _ = lam⁻¹ * lam⁻¹ ^ (m - k) * (w (m + 1)).im := by ring
  have hdist_step : ∀ k : ℕ, dist (w (k + 1)) (w k) ≤ max D 0 := fun k ↦ by
    induction k with
    | zero => exact (hS_dist w₀ hw₀).trans (le_max_left D 0)
    | succ k ih =>
      have hsp := Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane hf_diff hf_maps
        (w (k + 1)) (w k)
      have h1 : (⟨f (w (k + 1) : ℂ), hf_maps (w (k + 1)).im_pos⟩ : ℍ) = w (k + 2) :=
        UpperHalfPlane.ext (Function.iterate_succ_apply' f (k + 1) w₀).symm
      have h2 : (⟨f (w k : ℂ), hf_maps (w k).im_pos⟩ : ℍ) = w (k + 1) :=
        UpperHalfPlane.ext (Function.iterate_succ_apply' f k w₀).symm
      rw [h1, h2] at hsp
      exact hsp.trans ih
  set E₁ : ℝ := Real.exp (max D 0) - 1
  have hE₁ : 0 ≤ E₁ := sub_nonneg.mpr (Real.one_le_exp (le_max_right D 0))
  have hre_step : ∀ k : ℕ, |(w (k + 1)).re - (w k).re| ≤ E₁ * (w k).im := fun k ↦ by
    have hcoe := UpperHalfPlane.dist_coe_le (w (k + 1)) (w k)
    have hre : |(w (k + 1)).re - (w k).re| ≤ dist (w (k + 1) : ℂ) (w k) := by
      rw [Complex.dist_eq]; simpa using Complex.abs_re_le_norm ((w (k + 1) : ℂ) - w k)
    exact hre.trans (hcoe.trans (by
      rw [mul_comm E₁]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr (hdist_step k)) 1)
        (w k).im_pos.le))
  have htel : |(w n).re| ≤ |(w 0).re| + ∑ k ∈ Finset.range n, |(w (k + 1)).re - (w k).re| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have htri : |(w (n + 1)).re| ≤ |(w n).re| + |(w (n + 1)).re - (w n).re| := by
        simpa [add_sub_cancel] using abs_add_le (w n).re ((w (n + 1)).re - (w n).re)
      linarith
  have h0_le : |(w 0).re| < C_in * (w n).im := by
    have hw_sec := (mem_uhpSector_iff.mp (hS_sec hw₀)).2
    have h0n : (w 0).im ≤ (w n).im := (him_le (Nat.zero_le n)).trans
      (mul_le_of_le_one_left (w n).im_pos.le (pow_le_one₀ hlam_inv_pos.le hlam_inv_lt.le))
    have hmul := mul_le_mul_of_nonneg_left h0n hC_in.le
    change |(w 0).re| < C_in * (w 0).im at hw_sec
    linarith
  have hsum_le : ∑ k ∈ Finset.range n, |(w (k + 1)).re - (w k).re| ≤
      (E₁ / (1 - lam⁻¹)) * (w n).im := by
    calc ∑ k ∈ Finset.range n, |(w (k + 1)).re - (w k).re|
        ≤ ∑ k ∈ Finset.range n, E₁ * (lam⁻¹ ^ (n - k) * (w n).im) :=
          Finset.sum_le_sum fun k hk ↦ (hre_step k).trans
            (mul_le_mul_of_nonneg_left (him_le (Finset.mem_range.mp hk).le) hE₁)
      _ = E₁ * (w n).im * ∑ k ∈ Finset.range n, lam⁻¹ ^ (n - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ E₁ * (w n).im * (1 / (1 - lam⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hE₁ (w n).im_pos.le)
          have hsum_pow : ∑ k ∈ Finset.range n, lam⁻¹ ^ (n - k) ≤
              ∑ k ∈ Finset.range (n + 1), lam⁻¹ ^ k := by
            have hrev : ∑ k ∈ Finset.range (n + 1), lam⁻¹ ^ k =
                ∑ k ∈ Finset.range (n + 1), lam⁻¹ ^ (n - k) := by
              simpa using (Finset.sum_range_reflect (fun k ↦ lam⁻¹ ^ k) (n + 1)).symm
            rw [hrev, Finset.sum_range_succ]
            linarith [pow_nonneg hlam_inv_pos.le (n - n)]
          refine hsum_pow.trans ?_
          calc ∑ k ∈ Finset.range (n + 1), lam⁻¹ ^ k
              = (lam⁻¹ ^ (n + 1) - 1) / (lam⁻¹ - 1) := geom_sum_eq hlam_inv_lt.ne (n + 1)
            _ = (1 - lam⁻¹ ^ (n + 1)) / (1 - lam⁻¹) := by
                rw [← neg_div_neg_eq, neg_sub, neg_sub]
            _ ≤ 1 / (1 - lam⁻¹) := div_le_div_of_nonneg_right
                (by linarith [pow_nonneg hlam_inv_pos.le (n + 1)])
                (sub_pos.mpr hlam_inv_lt).le
      _ = (E₁ / (1 - lam⁻¹)) * (w n).im := by ring
  rw [mem_uhpSector_iff]
  refine ⟨(w n).im_pos, ?_⟩
  change |(w n).re| < C₁ * (w n).im
  linarith [htel, h0_le, hsum_le, (w n).im_pos]

/-- **Non-tangential orbit convergence for hyperbolic disk maps**: every orbit `g^[n] z`
(`z ∈ ball 0 1`) lies inside a single Stolz region `stolzRegion τ M` (`M > 1`) for all `n : ℕ`. -/
theorem IsHyperbolicDiskMap.exists_stolzRegion_iterate {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hg : IsHyperbolicDiskMap g τ α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ M > 1, ∀ n : ℕ, g^[n] z ∈ stolzRegion τ M := by
  have hτ : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hg.mem_sphere
  let φ : ℂ → ℂ := fun u ↦ I * (τ + u) / (τ - u)
  let φinv : ℂ → ℂ := fun w ↦ τ * ((w - I) / (w + I))
  have hφ_im : ∀ u ∈ ball (0 : ℂ) 1, 0 < (φ u).im := fun u hu ↦ cayley_rot_mapsTo hτ hu
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := fun u hu ↦ by
    have hne : τ - u ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_ball_zero_iff.mp hu).ne (by rw [← h, hτ])
    exact (((differentiableAt_const τ).add differentiableAt_id).const_mul I |>.div
      ((differentiableAt_const τ).sub differentiableAt_id) hne).differentiableWithinAt
  have hφinv_diff : DifferentiableOn ℂ φinv {w : ℂ | 0 < w.im} :=
    (differentiableOn_const τ).mul
      (TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le)
  let f : ℂ → ℂ := φ ∘ g ∘ φinv
  have hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := fun w hw ↦
    hφ_im _ (hg.mapsTo (invCayley_rot_mapsTo hτ hw))
  have hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} :=
    hφ_diff.comp (hg.differentiableOn.comp hφinv_diff (invCayley_rot_mapsTo hτ))
      (hg.mapsTo.comp (invCayley_rot_mapsTo hτ))
  have hjulia := julia_lemma_of_hasAngularDerivAt hg.differentiableOn hg.mapsTo
    hg.hasAngularDerivAt
  have him_step : ∀ w : ℂ, 0 < w.im → α⁻¹ * w.im ≤ (f w).im := fun w hw ↦ by
    set u : ℂ := φinv w
    have hu : u ∈ ball (0 : ℂ) 1 := invCayley_rot_mapsTo hτ hw
    have hjk := hjulia u hu
    rw [Complex.norm_real, Real.norm_of_nonneg hg.alpha_pos.le] at hjk
    have hfw_eq : f w = φ (g u) := rfl
    have hw_eq : w = φ u := (cayley_rot_right hτ hw).symm
    have h1u : 0 < 1 - ‖u‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hu)
    have h1gu : 0 < 1 - ‖g u‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hg.mapsTo hu))
    have hp1 : 0 < ‖τ - u‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      (mem_ball_zero_iff.mp hu).ne (by rw [← h, hτ]))) 2
    have hp2 : 0 < ‖τ - g u‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      (mem_ball_zero_iff.mp (hg.mapsTo hu)).ne (by rw [← h, hτ]))) 2
    rw [hfw_eq, hw_eq]
    dsimp only [φ]
    rw [im_cayley_rot hτ, im_cayley_rot hτ, mul_div_assoc', div_le_div_iff₀ hp1 hp2]
    rw [mul_div_assoc', div_le_div_iff₀ h1gu h1u] at hjk
    calc α⁻¹ * (1 - ‖u‖ ^ 2) * ‖τ - g u‖ ^ 2
        = α⁻¹ * (‖τ - g u‖ ^ 2 * (1 - ‖u‖ ^ 2)) := by ring
      _ ≤ α⁻¹ * (α * ‖τ - u‖ ^ 2 * (1 - ‖g u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hjk (inv_pos.mpr hg.alpha_pos).le
      _ = (1 - ‖g u‖ ^ 2) * ‖τ - u‖ ^ 2 := by field_simp [hg.alpha_pos.ne']
  set w₀ : ℂ := φ z
  have hw₀_im : 0 < w₀.im := hφ_im z hz
  set C_in : ℝ := |w₀.re| / w₀.im + 1
  have hC_in : 0 < C_in := by positivity
  have hw₀_sec : {w₀} ⊆ uhpSector C_in := singleton_subset_iff.mpr <| by
    rw [mem_uhpSector_iff]; refine ⟨hw₀_im, ?_⟩
    dsimp only [C_in]; rw [add_mul, div_mul_cancel₀ _ hw₀_im.ne']; linarith
  have hα_inv : 1 < α⁻¹ := one_lt_inv₀ hg.alpha_pos |>.mpr hg.alpha_lt_one
  obtain ⟨C₁, hC₁_pos, hsec⟩ := uhp_orbit_sector_uniform hf_diff hf_maps hα_inv him_step
    (D := dist (⟨f w₀, hf_maps hw₀_im⟩ : ℍ) ⟨w₀, hw₀_im⟩)
    (singleton_subset_iff.mpr hw₀_im) hC_in hw₀_sec
    (fun w hw ↦ by obtain rfl := mem_singleton_iff.mp hw; rfl)
  have hfit : ∀ n : ℕ, f^[n] w₀ = φ (g^[n] z) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [f, Function.comp_apply, φinv, φ]
      rw [invCayley_rot_left hτ (hg.mapsTo.iterate n hz)]
  have him_ge : ∀ n : ℕ, w₀.im ≤ (φ (g^[n] z)).im := fun n ↦ by
    rw [← hfit n]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc w₀.im ≤ (f^[n] w₀).im := ih
        _ ≤ α⁻¹ * (f^[n] w₀).im := le_mul_of_one_le_left (hw₀_im.le.trans ih) hα_inv.le
        _ ≤ (f (f^[n] w₀)).im := him_step _ (hw₀_im.trans_le ih)
  set M : ℝ := C₁ + 1 + 1 / w₀.im + 1
  have hM : 1 < M := by have : 0 < 1 / w₀.im := one_div_pos.mpr hw₀_im; linarith
  refine ⟨M, hM, fun n ↦ ?_⟩
  have hgnz : g^[n] z ∈ ball (0 : ℂ) 1 := hg.mapsTo.iterate n hz
  rw [mem_stolzRegion_iff]
  refine ⟨hgnz, ?_⟩
  rw [← invCayley_rot_left hτ hgnz]
  refine invCayley_stolz_bound hτ (hφ_im _ hgnz) ?_
  have hsec_n := mem_uhpSector_iff.mp (hfit n ▸ hsec w₀ (mem_singleton w₀) n)
  have h1 : ‖φ (g^[n] z)‖ ≤ |(φ (g^[n] z)).re| + (φ (g^[n] z)).im := by
    have := Complex.norm_le_abs_re_add_abs_im (φ (g^[n] z))
    rwa [abs_of_pos hsec_n.1] at this
  have h2 : ‖φ (g^[n] z) + I‖ ≤ ‖φ (g^[n] z)‖ + 1 := by
    simpa using norm_add_le (φ (g^[n] z)) I
  have h1_le : 1 ≤ (1 / w₀.im) * (φ (g^[n] z)).im := by
    rw [one_div_mul_eq_div, le_div_iff₀ hw₀_im, one_mul]; exact him_ge n
  nlinarith [hsec_n.2, h1, h2, h1_le, hsec_n.1]

/-- `g` has an **extremal hyperbolic rate on `Ω`** with multiplier `α` if for some base point
`w ∈ Ω` and initial point `z ∈ Ω`, `(domainHyperbolicDist Ω (g^[n] z) w).toReal - n * log (1 / α)`
is uniformly bounded for all `n : ℕ`. -/
def HasExtremalHyperbolicRateOn (Ω : Set ℂ) (g : ℂ → ℂ) (α : ℝ) : Prop :=
  ∃ z ∈ Ω, ∃ w ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
    |(domainHyperbolicDist Ω (g^[n] z) w).toReal - n * Real.log (1 / α)| ≤ C

/-- Defining formula for `Complex.HasExtremalHyperbolicRateOn`. -/
theorem hasExtremalHyperbolicRateOn_def (Ω : Set ℂ) (g : ℂ → ℂ) (α : ℝ) :
    HasExtremalHyperbolicRateOn Ω g α ↔
      ∃ z ∈ Ω, ∃ w ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
        |(domainHyperbolicDist Ω (g^[n] z) w).toReal - n * Real.log (1 / α)| ≤ C := Iff.rfl

/-- Characterization of `Complex.HasExtremalHyperbolicRateOn`. -/
@[simp, grind =]
theorem hasExtremalHyperbolicRateOn_iff {Ω : Set ℂ} {g : ℂ → ℂ} {α : ℝ} :
    HasExtremalHyperbolicRateOn Ω g α ↔
      ∃ z ∈ Ω, ∃ w ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
        |(domainHyperbolicDist Ω (g^[n] z) w).toReal - n * Real.log (1 / α)| ≤ C := Iff.rfl

/-- `g` has an **extremal hyperbolic rate** on the open unit disc `ball 0 1` with multiplier `α`. -/
def HasExtremalHyperbolicRate (g : ℂ → ℂ) (α : ℝ) : Prop :=
  HasExtremalHyperbolicRateOn (ball (0 : ℂ) 1) g α

/-- Defining formula for `Complex.HasExtremalHyperbolicRate`. -/
theorem hasExtremalHyperbolicRate_def (g : ℂ → ℂ) (α : ℝ) :
    HasExtremalHyperbolicRate g α ↔ HasExtremalHyperbolicRateOn (ball (0 : ℂ) 1) g α := Iff.rfl

/-- Characterization of `Complex.HasExtremalHyperbolicRate`. -/
@[simp, grind =]
theorem hasExtremalHyperbolicRate_iff {g : ℂ → ℂ} {α : ℝ} :
    HasExtremalHyperbolicRate g α ↔ HasExtremalHyperbolicRateOn (ball (0 : ℂ) 1) g α := Iff.rfl

private lemma iterate_diffOn_set {g : ℂ → ℂ} {Ω : Set ℂ} (hg : DifferentiableOn ℂ g Ω)
    (hmaps : MapsTo g Ω Ω) : ∀ n : ℕ, DifferentiableOn ℂ (g^[n]) Ω
  | 0 => differentiableOn_id
  | n + 1 => by
    rw [Function.iterate_succ']; exact hg.comp (iterate_diffOn_set hg hmaps n) (hmaps.iterate n)

private lemma domainHyperbolicDist_ne_top_of_mem {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {u v : ℂ} (hu : u ∈ Ω) (hv : v ∈ Ω) : domainHyperbolicDist Ω u v ≠ ⊤ := by
  rw [domainHyperbolicDist_ne_top_iff hΩ.isHyperbolicOpen]
  exact ⟨hu, by rwa [hΩ.isPreconnected.connectedComponentIn hu]⟩

private lemma dist_diff_le_of_hyperbolicDomain {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω) (hmaps : MapsTo g Ω Ω)
    {z₁ z₂ w₁ w₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) (hw₁ : w₁ ∈ Ω) (hw₂ : w₂ ∈ Ω) (n : ℕ) :
    (domainHyperbolicDist Ω (g^[n] z₁) w₁).toReal -
      (domainHyperbolicDist Ω (g^[n] z₂) w₂).toReal ≤
      (domainHyperbolicDist Ω z₁ z₂).toReal + (domainHyperbolicDist Ω w₁ w₂).toReal := by
  have hgnz₁ : g^[n] z₁ ∈ Ω := hmaps.iterate n hz₁
  have hgnz₂ : g^[n] z₂ ∈ Ω := hmaps.iterate n hz₂
  have htri1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨domainHyperbolicDist_ne_top_of_mem hΩ hgnz₁ hgnz₂,
      domainHyperbolicDist_ne_top_of_mem hΩ hgnz₂ hw₁⟩)
    (domainHyperbolicDist_triangle Ω (g^[n] z₁) (g^[n] z₂) w₁)
  have htri2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨domainHyperbolicDist_ne_top_of_mem hΩ hgnz₂ hw₂,
      domainHyperbolicDist_ne_top_of_mem hΩ hw₂ hw₁⟩)
    (domainHyperbolicDist_triangle Ω (g^[n] z₂) w₂ w₁)
  have hsp := ENNReal.toReal_mono (domainHyperbolicDist_ne_top_of_mem hΩ hz₁ hz₂)
    (domainHyperbolicDist_map_le hΩ.isHyperbolicOpen hΩ.isHyperbolicOpen
      (iterate_diffOn_set hg hmaps n) (hmaps.iterate n) hz₁ z₂)
  rw [ENNReal.toReal_add (domainHyperbolicDist_ne_top_of_mem hΩ hgnz₁ hgnz₂)
      (domainHyperbolicDist_ne_top_of_mem hΩ hgnz₂ hw₁)] at htri1
  rw [ENNReal.toReal_add (domainHyperbolicDist_ne_top_of_mem hΩ hgnz₂ hw₂)
      (domainHyperbolicDist_ne_top_of_mem hΩ hw₂ hw₁)] at htri2
  rw [domainHyperbolicDist_comm Ω w₂ w₁] at htri2
  linarith

/-- **Basepoint and initial-point independence** of `HasExtremalHyperbolicRateOn` on any
hyperbolic domain `Ω`: existence for some pair `(z, w)` is equivalent to holding for every pair
`(z, w)` in `Ω`. -/
theorem hasExtremalHyperbolicRateOn_iff_forall {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω) (hmaps : MapsTo g Ω Ω) {α : ℝ} :
    HasExtremalHyperbolicRateOn Ω g α ↔
      ∀ z ∈ Ω, ∀ w ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
        |(domainHyperbolicDist Ω (g^[n] z) w).toReal - n * Real.log (1 / α)| ≤ C := by
  rw [hasExtremalHyperbolicRateOn_iff]
  constructor
  · rintro ⟨z₀, hz₀, w₀, hw₀, C, hC⟩ z hz w hw
    refine ⟨C + (domainHyperbolicDist Ω z z₀).toReal + (domainHyperbolicDist Ω w w₀).toReal,
      fun n ↦ ?_⟩
    have h1 := dist_diff_le_of_hyperbolicDomain hΩ hg hmaps hz hz₀ hw hw₀ n
    have h2 := dist_diff_le_of_hyperbolicDomain hΩ hg hmaps hz₀ hz hw₀ hw n
    rw [domainHyperbolicDist_comm Ω z₀ z, domainHyperbolicDist_comm Ω w₀ w] at h2
    have hn := abs_le.mp (hC n)
    rw [abs_le]
    constructor <;> linarith
  · intro h
    obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
    exact ⟨z₀, hz₀, z₀, hz₀, h z₀ hz₀ z₀ hz₀⟩

/-- Any biholomorphism `e : Ω₁ → Ω₂` between hyperbolic domains is an isometry for
`Complex.domainHyperbolicDist`. -/
theorem domainHyperbolicDist_eq_of_biholomorph {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsHyperbolicDomain Ω₁) (hΩ₂ : IsHyperbolicDomain Ω₂) {e : ℂ → ℂ}
    (he_diff : DifferentiableOn ℂ e Ω₁) (he_bij : BijOn e Ω₁ Ω₂)
    {u v : ℂ} (hu : u ∈ Ω₁) (hv : v ∈ Ω₁) :
    domainHyperbolicDist Ω₂ (e u) (e v) = domainHyperbolicDist Ω₁ u v := by
  let eInv : ℂ → ℂ := Function.invFunOn e Ω₁
  have heInv_diff : DifferentiableOn ℂ eInv Ω₂ := by
    have h := he_diff.invFunOn hΩ₁.isOpen he_bij.injOn
    rwa [he_bij.image_eq] at h
  have heInv_maps : MapsTo eInv Ω₂ Ω₁ := fun _ hw ↦
    Function.invFunOn_mem (show _ ∈ e '' Ω₁ from he_bij.image_eq.symm ▸ hw)
  have h1 := domainHyperbolicDist_map_le hΩ₁.isHyperbolicOpen hΩ₂.isHyperbolicOpen
    he_diff he_bij.mapsTo hu v
  have h2 := domainHyperbolicDist_map_le hΩ₂.isHyperbolicOpen hΩ₁.isHyperbolicOpen
    heInv_diff heInv_maps (he_bij.mapsTo hu) (e v)
  dsimp only [eInv] at h2
  rw [he_bij.injOn.leftInvOn_invFunOn hu, he_bij.injOn.leftInvOn_invFunOn hv] at h2
  exact le_antisymm h1 h2

/-- The open upper half-plane `{w : ℂ | 0 < w.im}` is a hyperbolic domain. -/
theorem isHyperbolicDomain_upperHalfPlane : IsHyperbolicDomain {w : ℂ | 0 < w.im} := by
  have hdisj : Disjoint {w : ℂ | 0 < w.im} (ball (-I) (1 / 2)) := by
    rw [Set.disjoint_left]
    intro w (hw : 0 < w.im) hw_ball
    rw [mem_ball_iff_norm] at hw_ball
    have h1 : |w.im + 1| ≤ ‖w - -I‖ := by
      simpa using Complex.abs_im_le_norm (w - -I)
    have h2 : w.im + 1 ≤ |w.im + 1| := le_abs_self _
    linarith
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := fun _ hu _ hv a b ha hb hab ↦ by
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at hu hv ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [show b = 1 by linarith]; linarith
    · nlinarith
  exact isHyperbolicDomain_of_disjoint_ball
    (isOpen_lt continuous_const Complex.continuous_im) (hconv.isConnected ⟨I, by simp⟩)
    (by norm_num) hdisj

/-- On the upper half-plane `{w : ℂ | 0 < w.im}`, `Complex.domainHyperbolicDist` agrees with
the Poincaré metric `dist` on `ℍ`. -/
theorem domainHyperbolicDist_upperHalfPlane_eq (u v : ℍ) :
    domainHyperbolicDist {w : ℂ | 0 < w.im} (u : ℂ) (v : ℂ) = ENNReal.ofReal (dist u v) := by
  let c : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  have hc_diff : DifferentiableOn ℂ c {w : ℂ | 0 < w.im} :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le
  rw [← domainHyperbolicDist_eq_of_biholomorph isHyperbolicDomain_upperHalfPlane
      isHyperbolicDomain_ball_zero_one hc_diff TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
      u.im_pos v.im_pos,
    domainHyperbolicDist_ball_zero_one
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo u.im_pos)
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo v.im_pos),
    Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley u v]

/-- Biholomorphic conjugation preserves `HasExtremalHyperbolicRateOn`. -/
theorem hasExtremalHyperbolicRateOn_iff_of_biholomorph {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsHyperbolicDomain Ω₁) (hΩ₂ : IsHyperbolicDomain Ω₂) {e g₁ g₂ : ℂ → ℂ}
    (he_diff : DifferentiableOn ℂ e Ω₁) (he_bij : BijOn e Ω₁ Ω₂)
    (hg₁ : MapsTo g₁ Ω₁ Ω₁) (hconj : ∀ z ∈ Ω₁, e (g₁ z) = g₂ (e z)) {α : ℝ} :
    HasExtremalHyperbolicRateOn Ω₁ g₁ α ↔ HasExtremalHyperbolicRateOn Ω₂ g₂ α := by
  have hit : ∀ (n : ℕ) {z : ℂ}, z ∈ Ω₁ → e (g₁^[n] z) = g₂^[n] (e z) := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hconj _ (hg₁.iterate n hz), ih hz]
  rw [hasExtremalHyperbolicRateOn_iff, hasExtremalHyperbolicRateOn_iff]
  constructor
  · rintro ⟨z, hz, w, hw, C, hC⟩
    refine ⟨e z, he_bij.mapsTo hz, e w, he_bij.mapsTo hw, C, fun n ↦ ?_⟩
    rw [← hit n hz, domainHyperbolicDist_eq_of_biholomorph hΩ₁ hΩ₂ he_diff he_bij
      (hg₁.iterate n hz) hw]
    exact hC n
  · rintro ⟨y, hy, v, hv, C, hC⟩
    obtain ⟨z, hz, rfl⟩ := he_bij.surjOn hy
    obtain ⟨w, hw, rfl⟩ := he_bij.surjOn hv
    refine ⟨z, hz, w, hw, C, fun n ↦ ?_⟩
    rw [← domainHyperbolicDist_eq_of_biholomorph hΩ₁ hΩ₂ he_diff he_bij
      (hg₁.iterate n hz) hw, hit n hz]
    exact hC n

/-- Positive witness for `IsHyperbolicDiskMap`: the hyperbolic Möbius automorphism
`z ↦ (1 + 3 * z) / (3 + z)` is a hyperbolic disk map at `τ = 1` with multiplier `1 / 2`. -/
theorem witness_isHyperbolicDiskMap :
    IsHyperbolicDiskMap (fun z : ℂ ↦ (1 + 3 * z) / (3 + z)) 1 (1 / 2) := by
  let g : ℂ → ℂ := fun z ↦ (1 + 3 * z) / (3 + z)
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h3z : (3 : ℂ) + z ≠ 0 := fun h0 ↦ by
      rw [eq_neg_of_add_eq_zero_right h0] at hz1; norm_num at hz1
    have hz_sq : z.re * z.re + z.im * z.im < 1 := by
      simpa [Complex.sq_norm, Complex.normSq_apply] using
        (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hz1
    rw [mem_ball_zero_iff, show g z = (1 + 3 * z) / (3 + z) from rfl, norm_div,
      div_lt_one (norm_pos_iff.mpr h3z), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, one_re, one_im]
    norm_num; nlinarith
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun z hz ↦ by
    have h3z : (3 : ℂ) + z ≠ 0 := fun h0 ↦ by
      have h1 := mem_ball_zero_iff.mp hz; rw [eq_neg_of_add_eq_zero_right h0] at h1; norm_num at h1
    exact ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_const (3 : ℂ)).mul
      differentiableAt_id)).div ((differentiableAt_const (3 : ℂ)).add differentiableAt_id) h3z
      |>.differentiableWithinAt
  have hang : HasAngularDerivAt g 1 1 ((1 / 2 : ℝ) : ℂ) := by
    rw [hasAngularDerivAt_iff, hasNontangentialLimit_iff]
    refine ⟨norm_one, norm_one, fun M _ ↦ ?_⟩
    have hval : (2 : ℂ) / (3 + 1) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hcont : Tendsto (fun z : ℂ ↦ (2 : ℂ) / (3 + z)) (𝓝 1) (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
      hval ▸ (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).tendsto
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_stolzRegion_iff.mp hz).1
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz1
    have h3z : (3 : ℂ) + z ≠ 0 := fun h0 ↦ by
      rw [eq_neg_of_add_eq_zero_right h0] at hz1; norm_num at hz1
    dsimp only [g]; field_simp [h1z, h3z]; ring
  exact (isHyperbolicDiskMap_iff_hasAngularDerivAt hg_diff hg_maps).mpr ⟨hang, by norm_num⟩

/-- Negative witness for `IsHyperbolicDiskMap`: the identity map is not a hyperbolic disk map. -/
theorem not_isHyperbolicDiskMap_id (τ : ℂ) (α : ℝ) : ¬ IsHyperbolicDiskMap id τ α := fun h ↦
  h.ne_self (mem_ball_self one_pos) rfl

/-- Negative witness for `HasExtremalHyperbolicRate`: the identity map on `ball 0 1` does not
have an extremal hyperbolic rate for any `α ∈ (0, 1)`. -/
theorem not_hasExtremalHyperbolicRate_id {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ HasExtremalHyperbolicRate id α := by
  rw [hasExtremalHyperbolicRate_iff, hasExtremalHyperbolicRateOn_iff]
  rintro ⟨z, hz, w, hw, C, hC⟩
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + (domainHyperbolicDist (ball 0 1) z w).toReal) /
    Real.log (1 / α))
  have hlt := (div_lt_iff₀ hlog).mp hn
  have hCn := (abs_le.mp (hC n)).1
  simp only [Function.iterate_id, id_eq] at hCn
  linarith

end HyperbolicDiskAndExtremalRate

end Complex

