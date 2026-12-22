module

public import PaperLib.Analysis.SemilinearEllipticSplitting.RadialUniqueness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Morse Index One and Orbital Uniqueness of Mass-Sphere Ground States

This module proves that any rescaled positive radial mass-sphere minimizer at frequency
$\lambda = 1$ has radial Morse index one (its linearized radial variation `radPhi` vanishes at most
once on $(0, \infty)$), and deduces the existence of a canonical centered positive strictly
decreasing $C^2$ radial mass-sphere minimizer together with full orbital uniqueness up to sign and
spatial translation.

## Main declarations

* `TauCeti.morseOne_of_rescaled_minimizer`: any frequency-$\lambda = 1$ radial mass-sphere minimizer
  satisfies the Kwong Morse-index-one non-oscillation property for `radPhi`.
* `TauCeti.exists_centered_radial_minimizer_and_orbital_uniqueness`: existence of a centered
  positive strictly-decreasing $C^2$ radial mass-sphere minimizer $(w, w_{\mathrm{rad}}, \lambda)$
  and uniqueness of all mass-sphere minimizers up to sign and spatial translation.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Radial Morse-index-one property of rescaled minimizers -/

section MorseIndexOne

private lemma setIntegral_top_eq_orb {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma restrict_top_ae_eq_orb {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume] g) : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_volume_of_restrict_top_orb {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma gExtDeriv_eq_of_pos {p y : ℝ} (hp : 2 < p) (hy : 0 < y) :
    gExtDeriv p y = 1 - (p - 1) * y ^ (p - 2) := by
  have hev : gExt p =ᶠ[𝓝 y] fun t : ℝ ↦ t - t ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact gExt_of_nonneg (le_of_lt ht)
  have hd1 : HasDerivAt (fun t : ℝ ↦ t - t ^ (p - 1)) (1 - (p - 1) * y ^ (p - 2)) y := by
    have hr := Real.hasDerivAt_rpow_const (x := y) (p := p - 1) (Or.inl hy.ne')
    rw [show p - 1 - 1 = p - 2 by ring] at hr
    exact (hasDerivAt_id y).sub hr
  exact (hasDerivAt_gExt hp y).unique (hd1.congr_of_eventuallyEq hev)

private lemma clamp_sub_le {a b x y : ℝ} (hxy : x ≤ y) :
    min (max y a) b - min (max x a) b ≤ y - x := by
  have hmax : max y a - max x a ≤ y - x := by
    have hle : max y a ≤ max x a + (y - x) :=
      max_le (by linarith [le_max_left x a]) (by linarith [le_max_right x a])
    linarith
  have hmin : min (max y a) b - (max y a - max x a) ≤ min (max x a) b :=
    le_min (by linarith [min_le_left (max y a) b])
      (by linarith [min_le_right (max y a) b, max_le_max_right a hxy])
  linarith

private lemma lipschitzWith_clamp_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    {K : ℝ≥0} (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt φ (φ' r) r)
    (hbd : ∀ r ∈ Ioo a b, |φ' r| ≤ K) :
    LipschitzWith K (fun r : ℝ ↦ φ (min (max r a) b)) := by
  have hlip_Icc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |φ u - φ v| ≤ K * |u - v| := by
    have hle : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |φ v - φ u| ≤ K * (v - u) := by
      intro u hu v hv huv
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
          (hcont.mono (Icc_subset_Icc hu.1 hv.2))
          (fun t ht ↦ hderiv t ⟨lt_of_le_of_lt hu.1 ht.1, lt_of_lt_of_le ht.2 hv.2⟩)
        have hc_in : c ∈ Ioo a b := ⟨lt_of_le_of_lt hu.1 hc.1, lt_of_lt_of_le hc.2 hv.2⟩
        have hdiff : φ v - φ u = φ' c * (v - u) := by
          have hne : v - u ≠ 0 := (sub_pos.mpr hlt).ne'
          field_simp [hne] at hslope; linarith
        rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right (hbd c hc_in) (sub_pos.mpr hlt).le
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm (φ u), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hle u hu v hv huv
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hle v hv u hu hvu
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hmem : ∀ r : ℝ, min (max r a) b ∈ Icc a b := fun r ↦
    ⟨le_min (le_max_right r a) hab, min_le_right _ _⟩
  have hc_abs : |min (max x a) b - min (max y a) b| ≤ |x - y| := by
    rcases le_total x y with hxy | hyx
    · have hmono : min (max x a) b ≤ min (max y a) b :=
        min_le_min_right b (max_le_max_right a hxy)
      rw [abs_sub_comm (min (max x a) b), abs_of_nonneg (sub_nonneg.mpr hmono),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact clamp_sub_le hxy
    · have hmono : min (max y a) b ≤ min (max x a) b :=
        min_le_min_right b (max_le_max_right a hyx)
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact clamp_sub_le hyx
  rw [Real.dist_eq, Real.dist_eq]
  exact (hlip_Icc _ (hmem x) _ (hmem y)).trans (mul_le_mul_of_nonneg_left hc_abs K.coe_nonneg)

private lemma radPhi_ibp_on {n : ℕ} {p α a b : ℝ} (hp : 2 < p) (hα : 0 ≤ α)
    (ha : 0 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf'_cont : ContinuousOn f' (Icc a b))
    (hf_deriv : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) :
    let hN : 1 ≤ n + 1 := Nat.succ_pos n
    ∫ r in a..b, r ^ n *
        (radPhi' (n + 1) hN hp α r * f' r +
          gExtDeriv p (radU (n + 1) hN hp α r) * radPhi (n + 1) hN hp α r * f r) =
      b ^ n * radPhi' (n + 1) hN hp α b * f b - a ^ n * radPhi' (n + 1) hN hp α a * f a := by
  intro hN
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  let H : ℝ → ℝ := fun r ↦ r ^ n * radPhi' (n + 1) hN hp α r * f r
  have hH_cont : ContinuousOn H (Icc a b) :=
    (((continuous_pow n).mul hφ.2.2.2.1).continuousOn).mul hf_cont
  have hH_deriv : ∀ r ∈ Ioo a b, HasDerivAt H
      (r ^ n * (radPhi' (n + 1) hN hp α r * f' r +
        gExtDeriv p (radU (n + 1) hN hp α r) * radPhi (n + 1) hN hp α r * f r)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ n * radPhi' (n + 1) hN hp α s)
        (r ^ n * (gExtDeriv p (radU (n + 1) hN hp α r) * radPhi (n + 1) hN hp α r)) r := by
      convert (hasDerivAt_pow n r).mul (hφ.2.2.2.2.2 r hr_pos) using 1
      cases n with
      | zero => simp
      | succ m =>
        have hcast : (((m + 1 + 1 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, show m + 1 - 1 = m from rfl]
        have hpow : r ^ (m + 1) = r ^ m * r := pow_succ r m
        rw [hpow]
        field_simp [hr_pos.ne']; ring
    convert hd1.mul (hf_deriv r hr) using 1
    ring
  have hcont_int : ContinuousOn (fun r : ℝ ↦ r ^ n *
      (radPhi' (n + 1) hN hp α r * f' r +
        gExtDeriv p (radU (n + 1) hN hp α r) * radPhi (n + 1) hN hp α r * f r)) (Icc a b) :=
    (continuous_pow n).continuousOn.mul
      ((hφ.2.2.2.1.continuousOn.mul hf'_cont).add
        ((((continuous_gExtDeriv hp).comp hu.2.2.1).mul hφ.2.2.1).continuousOn.mul hf_cont))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hH_cont hH_deriv
    (hcont_int.intervalIntegrable_of_Icc hab)

private lemma integral_Ioi_eq_intervalIntegral_of_supp {R : ℝ} (hR : 0 < R) {F : ℝ → ℝ}
    (hsupp : ∀ r : ℝ, R ≤ r → F r = 0) :
    (∫ r in Ioi (0 : ℝ), F r) = ∫ r in (0 : ℝ)..R, F r := by
  rw [intervalIntegral.integral_of_le hR.le,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  by_cases hr0 : 0 < r
  · by_cases hrR : r ≤ R
    · simp [Set.indicator, hr0, hrR]
    · have hnot : r ∉ Ioc 0 R := fun h ↦ hrR h.2
      rw [Set.indicator_of_mem hr0, Set.indicator_of_notMem hnot, hsupp r (le_of_not_ge hrR)]
  · have hnot : r ∉ Ioc 0 R := fun h ↦ hr0 h.1
    rw [Set.indicator_of_notMem hr0, Set.indicator_of_notMem hnot]

private lemma intervalIntegral_eq_zero_of_eq_zero_Ioo {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (h0 : ∀ r ∈ Ioo a b, F r = 0) : (∫ r in a..b, F r) = 0 := by
  have h : (∫ r in a..b, F r) = ∫ r in a..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with r hne hr
    rw [Set.uIoc_of_le hab] at hr
    exact h0 r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  simpa using h

private lemma exists_second_zero_radPhi {n : ℕ} {p α τ₁ r₂ : ℝ} (hp : 2 < p) (hα : 0 ≤ α)
    (hτ₁_pos : 0 < τ₁) (hφτ₁ : radPhi (n + 1) (Nat.succ_pos n) hp α τ₁ = 0)
    (hφ'τ₁ : radPhi' (n + 1) (Nat.succ_pos n) hp α τ₁ < 0)
    (hr₂ : τ₁ < r₂) (hφr₂ : radPhi (n + 1) (Nat.succ_pos n) hp α r₂ = 0) :
    ∃ τ₂ : ℝ, τ₁ < τ₂ ∧
      radPhi (n + 1) (Nat.succ_pos n) hp α τ₂ = 0 ∧
      0 < radPhi' (n + 1) (Nat.succ_pos n) hp α τ₂ ∧
      ∀ r ∈ Ioo τ₁ τ₂, radPhi (n + 1) (Nat.succ_pos n) hp α r < 0 := by
  let hN : 1 ≤ n + 1 := Nat.succ_pos n
  have hφ := radPhi_spec hN hp hα
  let φ := radPhi (n + 1) hN hp α
  let φ' := radPhi' (n + 1) hN hp α
  have hten := (hφ.2.2.2.2.1 τ₁ hτ₁_pos).tendsto_slope_zero_right
  have hev := hten.eventually (Iio_mem_nhds hφ'τ₁)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hball⟩ := hev
  set ε : ℝ := min (ε₀ / 2) ((r₂ - τ₁) / 2)
  have hε : 0 < ε := lt_min (half_pos hε₀) (half_pos (sub_pos.mpr hr₂))
  have hneg_near : ∀ r ∈ Ioo τ₁ (τ₁ + ε), φ r < 0 := fun r hr ↦ by
    have ht_pos : 0 < r - τ₁ := sub_pos.mpr hr.1
    have hdist : dist (r - τ₁) 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hr.2)
        ((min_le_left _ _).trans (half_lt_self hε₀).le)
    have hlt := hball hdist ht_pos
    simp only [smul_eq_mul, inv_mul_eq_div, add_sub_cancel, hφτ₁, sub_zero] at hlt
    have hmul := mul_neg_of_neg_of_pos hlt ht_pos
    rwa [div_mul_cancel₀ _ ht_pos.ne'] at hmul
  let Z : Set ℝ := {r : ℝ | τ₁ + ε ≤ r ∧ φ r = 0}
  have hZ_ne : Z.Nonempty := ⟨r₂,
    (add_le_add le_rfl (min_le_right (ε₀ / 2) ((r₂ - τ₁) / 2))).trans
      (show τ₁ + (r₂ - τ₁) / 2 ≤ r₂ by linarith only [hr₂]), hφr₂⟩
  have hZ_bdd : BddBelow Z := ⟨τ₁ + ε, fun _ hr ↦ hr.1⟩
  have hZ_closed : IsClosed Z := isClosed_Ici.inter (isClosed_eq hφ.2.2.1 continuous_const)
  set τ₂ : ℝ := sInf Z
  have hτ₂_mem : τ₂ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := (lt_add_of_pos_right τ₁ hε).trans_le hτ₂_mem.1
  have hne0 : ∀ r ∈ Ioo τ₁ τ₂, φ r ≠ 0 := fun r hr h0 ↦ by
    by_cases hle : r < τ₁ + ε
    · exact (hneg_near r ⟨hr.1, hle⟩).ne h0
    · exact not_lt.mpr (csInf_le hZ_bdd ⟨not_lt.mp hle, h0⟩) hr.2
  have hneg_Ioo : ∀ r ∈ Ioo τ₁ τ₂, φ r < 0 := fun r hr ↦ by
    by_contra hge
    have hpos : 0 < φ r := lt_of_le_of_ne (not_lt.mp hge) (hne0 r hr).symm
    let r₀ : ℝ := τ₁ + ε / 2
    have hr₀_gt : τ₁ < r₀ := lt_add_of_pos_right τ₁ (half_pos hε)
    have hr₀_lt : r₀ < τ₁ + ε := add_lt_add_of_le_of_lt le_rfl (half_lt_self hε)
    have hr₀_neg : φ r₀ < 0 := hneg_near r₀ ⟨hr₀_gt, hr₀_lt⟩
    rcases le_total r₀ r with hle | hle
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle hφ.2.2.1.continuousOn
        ⟨hr₀_neg.le, hpos.le⟩
      exact hne0 c ⟨lt_of_lt_of_le hr₀_gt hc.1, lt_of_le_of_lt hc.2 hr.2⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle hφ.2.2.1.continuousOn
        ⟨hr₀_neg.le, hpos.le⟩
      exact hne0 c ⟨lt_of_lt_of_le hr.1 hc.1,
        lt_of_le_of_lt hc.2 (lt_of_lt_of_le hr₀_lt hτ₂_mem.1)⟩ hc0
  have hφ'τ₂_nn : 0 ≤ φ' τ₂ := by
    refine ge_of_tendsto (hφ.2.2.2.2.1 τ₂ (hτ₁_pos.trans hτ₁_lt_τ₂)).tendsto_slope_zero_left ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨τ₂ - τ₁, sub_pos.mpr hτ₁_lt_τ₂, fun t ht ht_neg ↦ ?_⟩
    have ht_lt0 : t < 0 := ht_neg
    rw [Real.dist_eq, sub_zero, abs_of_neg ht_lt0] at ht
    have hmem : τ₂ + t ∈ Ioo τ₁ τ₂ := ⟨by linarith only [ht], by linarith only [ht_lt0]⟩
    simp only [smul_eq_mul, inv_mul_eq_div]
    change 0 ≤ (φ (τ₂ + t) - φ τ₂) / t
    rw [hτ₂_mem.2, sub_zero]
    exact (div_pos_of_neg_of_neg (hneg_Ioo (τ₂ + t) hmem) ht_lt0).le
  have hφ'τ₂_ne : φ' τ₂ ≠ 0 :=
    radPhi_deriv_ne_zero_of_zero hN hp hα (hτ₁_pos.trans hτ₁_lt_τ₂) hτ₂_mem.2
  exact ⟨τ₂, hτ₁_lt_τ₂, hτ₂_mem.2, lt_of_le_of_ne hφ'τ₂_nn hφ'τ₂_ne.symm, hneg_Ioo⟩

private lemma quadratic_neg_of_cross_pos {A B : ℝ} (hA : 0 < A) :
    let t : ℝ := -A / (|B| + 1)
    2 * t * A + t ^ 2 * B < 0 := by
  intro t
  have hden : 0 < |B| + 1 := by linarith [abs_nonneg B]
  have hBle : B ≤ |B| := le_abs_self B
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have h1 : 2 * t * A + t ^ 2 * B ≤ 2 * t * A + t ^ 2 * |B| := by nlinarith
  have h2 : 2 * t * A + t ^ 2 * |B| = -(A ^ 2 * (|B| + 2)) / (|B| + 1) ^ 2 := by
    dsimp only [t]; field_simp [hden.ne']; ring
  have h3 : -(A ^ 2 * (|B| + 2)) / (|B| + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hA, abs_nonneg B]) (sq_pos_of_pos hden)
  linarith

private lemma measurable_ite_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun r : ℝ ↦ if r ∈ Ioo a b then f r else 0) :=
  hf.ite measurableSet_Ioo measurable_const

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith : a - b ≤ 0)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma lipschitzWith_tent {τ₂ δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩
      (fun r : ℝ ↦ max (0 : ℝ) (1 - |r - τ₂| / δ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : |max (0 : ℝ) (1 - |x - τ₂| / δ) - max (0 : ℝ) (1 - |y - τ₂| / δ)| ≤
      |(1 - |x - τ₂| / δ) - (1 - |y - τ₂| / δ)| := abs_max_zero_sub_le _ _
  have h2 : |(1 - |x - τ₂| / δ) - (1 - |y - τ₂| / δ)| =
      δ⁻¹ * abs (|y - τ₂| - |x - τ₂|) := by
    have heq : (1 - |x - τ₂| / δ) - (1 - |y - τ₂| / δ) = δ⁻¹ * (|y - τ₂| - |x - τ₂|) := by
      field_simp [hδ.ne']; ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
  have h3 : abs (|y - τ₂| - |x - τ₂|) ≤ |x - y| := by
    calc abs (|y - τ₂| - |x - τ₂|) ≤ |(y - τ₂) - (x - τ₂)| := abs_abs_sub_abs_le _ _
      _ = |x - y| := by rw [show (y - τ₂) - (x - τ₂) = -(x - y) by ring, abs_neg]
  exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)))

private lemma hasDerivAt_tent {τ₂ δ r : ℝ} (hδ : 0 < δ)
    (h1 : r ≠ τ₂ - δ) (h2 : r ≠ τ₂) (h3 : r ≠ τ₂ + δ) :
    HasDerivAt (fun s : ℝ ↦ max (0 : ℝ) (1 - |s - τ₂| / δ))
      (if r ∈ Ioo (τ₂ - δ) τ₂ then δ⁻¹ else if r ∈ Ioo τ₂ (τ₂ + δ) then -δ⁻¹ else 0) r := by
  by_cases hlt1 : r < τ₂ - δ
  · have hev : (fun s : ℝ ↦ max (0 : ℝ) (1 - |s - τ₂| / δ)) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt1] with s hs
      have hs' : s < τ₂ - δ := hs
      have habs : |s - τ₂| = τ₂ - s := by rw [abs_of_neg (by linarith)]; ring
      rw [habs, max_eq_left]
      have : 1 ≤ (τ₂ - s) / δ := (one_le_div hδ).mpr (by linarith)
      linarith
    have hif : (if r ∈ Ioo (τ₂ - δ) τ₂ then δ⁻¹ else if r ∈ Ioo τ₂ (τ₂ + δ) then -δ⁻¹ else 0) =
        0 := by
      split_ifs with ha hb
      · linarith [ha.1]
      · linarith [hb.1]
      · rfl
    rw [hif]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at hlt1
    have hgt1 : τ₂ - δ < r := lt_of_le_of_ne hlt1 h1.symm
    by_cases hlt2 : r < τ₂
    · have hev : (fun s : ℝ ↦ max (0 : ℝ) (1 - |s - τ₂| / δ)) =ᶠ[𝓝 r]
          fun s ↦ 1 + (s - τ₂) / δ := by
        filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
        have habs : |s - τ₂| = -(s - τ₂) := abs_of_neg (by linarith [hs.2])
        rw [habs, neg_div, sub_neg_eq_add, max_eq_right]
        have : -1 ≤ (s - τ₂) / δ := (le_div_iff₀ hδ).mpr (by linarith [hs.1])
        linarith
      have hif : (if r ∈ Ioo (τ₂ - δ) τ₂ then δ⁻¹
          else if r ∈ Ioo τ₂ (τ₂ + δ) then -δ⁻¹ else 0) = δ⁻¹ := by
        have hmem : r ∈ Ioo (τ₂ - δ) τ₂ := ⟨hgt1, hlt2⟩
        simp only [hmem, ↓reduceIte]
      rw [hif]
      have h0 : HasDerivAt (fun s : ℝ ↦ (s - τ₂) / δ) δ⁻¹ r := by
        simpa only [one_div] using ((hasDerivAt_id' r).sub_const τ₂).div_const δ
      exact (h0.const_add 1).congr_of_eventuallyEq hev
    · push Not at hlt2
      have hgt2 : τ₂ < r := lt_of_le_of_ne hlt2 h2.symm
      by_cases hlt3 : r < τ₂ + δ
      · have hev : (fun s : ℝ ↦ max (0 : ℝ) (1 - |s - τ₂| / δ)) =ᶠ[𝓝 r]
            fun s ↦ 1 - (s - τ₂) / δ := by
          filter_upwards [Ioo_mem_nhds hgt2 hlt3] with s hs
          have habs : |s - τ₂| = s - τ₂ := abs_of_pos (by linarith [hs.1])
          rw [habs, max_eq_right]
          have : (s - τ₂) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [hs.2])
          linarith
        have hif : (if r ∈ Ioo (τ₂ - δ) τ₂ then δ⁻¹
            else if r ∈ Ioo τ₂ (τ₂ + δ) then -δ⁻¹ else 0) = -δ⁻¹ := by
          split_ifs with ha hb
          · linarith [ha.2]
          · rfl
          · exact absurd ⟨hgt2, hlt3⟩ hb
        rw [hif]
        have h0 : HasDerivAt (fun s : ℝ ↦ (s - τ₂) / δ) δ⁻¹ r := by
          simpa only [one_div] using ((hasDerivAt_id' r).sub_const τ₂).div_const δ
        exact (h0.const_sub 1).congr_of_eventuallyEq hev
      · push Not at hlt3
        have hgt3 : τ₂ + δ < r := lt_of_le_of_ne hlt3 h3.symm
        have hev : (fun s : ℝ ↦ max (0 : ℝ) (1 - |s - τ₂| / δ)) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt3] with s hs
          have hs' : τ₂ + δ < s := hs
          have habs : |s - τ₂| = s - τ₂ := abs_of_pos (by linarith)
          rw [habs, max_eq_left]
          have : 1 ≤ (s - τ₂) / δ := (one_le_div hδ).mpr (by linarith)
          linarith
        have hif : (if r ∈ Ioo (τ₂ - δ) τ₂ then δ⁻¹
            else if r ∈ Ioo τ₂ (τ₂ + δ) then -δ⁻¹ else 0) = 0 := by
          split_ifs with ha hb
          · linarith [ha.2]
          · linarith [hb.2]
          · rfl
        rw [hif]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma intervalIntegrable_pow_mul_bounded {n : ℕ} {R C₁ C₂ : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℝ → ℝ} (hm₁ : Measurable f₁) (hm₂ : Measurable f₂)
    (hb₁ : ∀ r, |f₁ r| ≤ C₁) (hb₂ : ∀ r, |f₂ r| ≤ C₂) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ n * (f₁ r * f₂ r)) volume 0 R := by
  have hC₁ : 0 ≤ C₁ := le_trans (abs_nonneg _) (hb₁ 0)
  have hC₂ : 0 ≤ C₂ := le_trans (abs_nonneg _) (hb₂ 0)
  refine IntervalIntegrable.mono_fun'
    (g := fun _ : ℝ ↦ R ^ n * (C₁ * C₂)) intervalIntegrable_const
    (((continuous_pow n).measurable.mul (hm₁.mul hm₂)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hR.le] at hr
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le n)]
  exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 n)
    (mul_le_mul (hb₁ r) (hb₂ r) (abs_nonneg _) hC₁) (by positivity) (by positivity)

private lemma intervalIntegrable_quad_piece {n : ℕ} {R C₁ C₂ : ℝ} (hR : 0 < R)
    {q f₁ f₁' f₂ f₂' : ℝ → ℝ} (hq : Continuous q)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hm₁ : Measurable f₁') (hm₂ : Measurable f₂')
    (hb₁ : ∀ r, |f₁' r| ≤ C₁) (hb₂ : ∀ r, |f₂' r| ≤ C₂) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ n * (f₁' r * f₂' r + q r * f₁ r * f₂ r)) volume 0 R := by
  have h1 := intervalIntegrable_pow_mul_bounded (n := n) hR hm₁ hm₂ hb₁ hb₂
  have h2 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (q r * f₁ r * f₂ r)) volume 0 R :=
    ((continuous_pow n).mul ((hq.mul hf₁).mul hf₂)).intervalIntegrable 0 R
  simpa only [mul_add] using h1.add h2

private lemma morse_quad_g₁_zero {n : ℕ} {p α τ₁ R : ℝ} (hp : 2 < p) (hα : 0 ≤ α)
    (hτ₁ : 0 < τ₁) (hτ₁R : τ₁ ≤ R)
    (hφτ₁ : radPhi (n + 1) (Nat.succ_pos n) hp α τ₁ = 0) :
    let hN : 1 ≤ n + 1 := Nat.succ_pos n
    let φ := radPhi (n + 1) hN hp α
    let φ' := radPhi' (n + 1) hN hp α
    let q : ℝ → ℝ := fun r ↦ gExtDeriv p (radU (n + 1) hN hp α r)
    let g₁ : ℝ → ℝ := fun r ↦ φ (min (max r 0) τ₁)
    let g₁' : ℝ → ℝ := fun r ↦ if r ∈ Ioo 0 τ₁ then φ' r else 0
    (∫ r in (0 : ℝ)..R, r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r)) = 0 := by
  intro hN φ φ' q g₁ g₁'
  have hφτ₁' : φ τ₁ = 0 := hφτ₁
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  have hq_cont : Continuous q := (continuous_gExtDeriv hp).comp hu.2.2.1
  have hzero_right : ∀ r : ℝ, τ₁ < r →
      r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r) = 0 := fun r hr ↦ by
    have hnot : r ∉ Ioo 0 τ₁ := fun h ↦ not_lt.mpr hr.le h.2
    have hclamp : min (max r 0) τ₁ = τ₁ := by
      rw [max_eq_left (by linarith), min_eq_right hr.le]
    simp only [g₁, g₁', hnot, ↓reduceIte, hclamp, hφτ₁', mul_zero, add_zero]
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r))
      volume 0 τ₁ := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ n * (φ' r * φ' r + q r * φ r * φ r)) (Icc 0 τ₁) :=
      ((continuous_pow n).mul ((hφ.2.2.2.1.mul hφ.2.2.2.1).add
        ((hq_cont.mul hφ.2.2.1).mul hφ.2.2.1))).continuousOn
    refine (hcont.intervalIntegrable_of_Icc hτ₁.le).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton τ₁))] with r hr hne
    rw [Set.uIoc_of_le hτ₁.le] at hr
    have hr_in : r ∈ Ioo 0 τ₁ := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    simp only [g₁, g₁', hr_in, ↓reduceIte, max_eq_left hr_in.1.le, min_eq_left hr_in.2.le]
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r))
      volume τ₁ R := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [Set.uIoc_of_le hτ₁R] at hr
    exact (hzero_right r hr.1).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral_eq_zero_of_eq_zero_Ioo hτ₁R (fun r hr ↦ hzero_right r hr.1), add_zero]
  have heq : (∫ r in (0 : ℝ)..τ₁, r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r)) =
      ∫ r in (0 : ℝ)..τ₁, r ^ n * (φ' r * φ' r + q r * φ r * φ r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ₁)] with r hne hr
    rw [Set.uIoc_of_le hτ₁.le] at hr
    have hr_in : r ∈ Ioo 0 τ₁ := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    simp only [g₁, g₁', hr_in, ↓reduceIte, max_eq_left hr_in.1.le, min_eq_left hr_in.2.le]
  rw [heq]
  have hibp := radPhi_ibp_on (n := n) hp hα le_rfl hτ₁.le
    hφ.2.2.1.continuousOn hφ.2.2.2.1.continuousOn (fun r hr ↦ hφ.2.2.2.2.1 r hr.1)
  rw [hibp, hφτ₁, hφ.2.1]; ring

private lemma morse_quad_g₂_zero {n : ℕ} {p α τ₁ τ₂ R : ℝ} (hp : 2 < p) (hα : 0 ≤ α)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂R : τ₂ ≤ R)
    (hφτ₁ : radPhi (n + 1) (Nat.succ_pos n) hp α τ₁ = 0)
    (hφτ₂ : radPhi (n + 1) (Nat.succ_pos n) hp α τ₂ = 0) :
    let hN : 1 ≤ n + 1 := Nat.succ_pos n
    let φ := radPhi (n + 1) hN hp α
    let φ' := radPhi' (n + 1) hN hp α
    let q : ℝ → ℝ := fun r ↦ gExtDeriv p (radU (n + 1) hN hp α r)
    let g₂ : ℝ → ℝ := fun r ↦ φ (min (max r τ₁) τ₂)
    let g₂' : ℝ → ℝ := fun r ↦ if r ∈ Ioo τ₁ τ₂ then φ' r else 0
    (∫ r in (0 : ℝ)..R, r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r)) = 0 := by
  intro hN φ φ' q g₂ g₂'
  have hφτ₁' : φ τ₁ = 0 := hφτ₁
  have hφτ₂' : φ τ₂ = 0 := hφτ₂
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  have hq_cont : Continuous q := (continuous_gExtDeriv hp).comp hu.2.2.1
  have h0_1 : ∀ r ∈ Ioo 0 τ₁, r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r) = 0 := fun r hr ↦ by
    have hnot : r ∉ Ioo τ₁ τ₂ := fun h ↦ not_lt.mpr hr.2.le h.1
    have hclamp : min (max r τ₁) τ₂ = τ₁ := by rw [max_eq_right hr.2.le, min_eq_left hτ₁₂.le]
    simp only [g₂, g₂', hnot, ↓reduceIte, hclamp, hφτ₁', mul_zero, add_zero]
  have h0_3 : ∀ r ∈ Ioo τ₂ R, r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r) = 0 := fun r hr ↦ by
    have hnot : r ∉ Ioo τ₁ τ₂ := fun h ↦ not_lt.mpr hr.1.le h.2
    have hclamp : min (max r τ₁) τ₂ = τ₂ := by
      rw [max_eq_left (by linarith [hr.1]), min_eq_right hr.1.le]
    simp only [g₂, g₂', hnot, ↓reduceIte, hclamp, hφτ₂', mul_zero, add_zero]
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r))
      volume 0 τ₁ := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton τ₁))] with r hr hne
    rw [Set.uIoc_of_le hτ₁.le] at hr
    exact (h0_1 r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩).symm
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r))
      volume τ₁ τ₂ := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ n * (φ' r * φ' r + q r * φ r * φ r)) (Icc τ₁ τ₂) :=
      ((continuous_pow n).mul ((hφ.2.2.2.1.mul hφ.2.2.2.1).add
        ((hq_cont.mul hφ.2.2.1).mul hφ.2.2.1))).continuousOn
    refine (hcont.intervalIntegrable_of_Icc hτ₁₂.le).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton τ₂))] with r hr hne
    rw [Set.uIoc_of_le hτ₁₂.le] at hr
    have hr_in : r ∈ Ioo τ₁ τ₂ := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    simp only [g₂, g₂', hr_in, ↓reduceIte, max_eq_left hr_in.1.le, min_eq_left hr_in.2.le]
  have hint3 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r))
      volume τ₂ R := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton R))] with r hr hne
    rw [Set.uIoc_of_le hτ₂R] at hr
    exact (h0_3 r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral_eq_zero_of_eq_zero_Ioo hτ₁.le h0_1,
    intervalIntegral_eq_zero_of_eq_zero_Ioo hτ₂R h0_3, zero_add, add_zero]
  have heq : (∫ r in τ₁..τ₂, r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r)) =
      ∫ r in τ₁..τ₂, r ^ n * (φ' r * φ' r + q r * φ r * φ r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ₂)] with r hne hr
    rw [Set.uIoc_of_le hτ₁₂.le] at hr
    have hr_in : r ∈ Ioo τ₁ τ₂ := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    simp only [g₂, g₂', hr_in, ↓reduceIte, max_eq_left hr_in.1.le, min_eq_left hr_in.2.le]
  rw [heq]
  have hibp := radPhi_ibp_on (n := n) hp hα hτ₁.le hτ₁₂.le
    hφ.2.2.1.continuousOn hφ.2.2.2.1.continuousOn (fun r hr ↦ hφ.2.2.2.2.1 r (by linarith [hr.1]))
  rw [hibp, hφτ₁, hφτ₂]; ring

private lemma morse_bilinear_g₂_tent {n : ℕ} {p α τ₁ τ₂ δ R : ℝ} (hp : 2 < p) (hα : 0 ≤ α)
    (hτ₁ : 0 < τ₁) (hδ : 0 < δ) (hτ₁_lt : τ₁ < τ₂ - δ) (hτ₂R : τ₂ ≤ R)
    (hφτ₂ : radPhi (n + 1) (Nat.succ_pos n) hp α τ₂ = 0) :
    let hN : 1 ≤ n + 1 := Nat.succ_pos n
    let φ := radPhi (n + 1) hN hp α
    let φ' := radPhi' (n + 1) hN hp α
    let q : ℝ → ℝ := fun r ↦ gExtDeriv p (radU (n + 1) hN hp α r)
    let g₂ : ℝ → ℝ := fun r ↦ φ (min (max r τ₁) τ₂)
    let g₂' : ℝ → ℝ := fun r ↦ if r ∈ Ioo τ₁ τ₂ then φ' r else 0
    let ζ : ℝ → ℝ := fun r ↦ max 0 (1 - |r - τ₂| / δ)
    let ζ' : ℝ → ℝ := fun r ↦
      if r ∈ Ioo (τ₂ - δ) τ₂ then δ⁻¹ else if r ∈ Ioo τ₂ (τ₂ + δ) then -δ⁻¹ else 0
    (∫ r in (0 : ℝ)..R, r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r)) = τ₂ ^ n * φ' τ₂ := by
  intro hN φ φ' q g₂ g₂' ζ ζ'
  change φ τ₂ = 0 at hφτ₂
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  have hq_cont : Continuous q := (continuous_gExtDeriv hp).comp hu.2.2.1
  have h0_1 : ∀ r ∈ Ioo 0 (τ₂ - δ), r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r) = 0 :=
    fun r hr ↦ by
      have hζ0 : ζ r = 0 := by
        dsimp only [ζ]
        rw [abs_of_neg (by linarith [hr.2]), max_eq_left]
        have : 1 ≤ -(r - τ₂) / δ := (one_le_div hδ).mpr (by linarith [hr.2])
        linarith
      have hζ'0 : ζ' r = 0 := by
        dsimp only [ζ']
        split_ifs with ha hb
        · linarith [hr.2, ha.1]
        · linarith [hr.2, hb.1]
        · rfl
      simp only [hζ0, hζ'0, mul_zero, add_zero]
  have h0_3 : ∀ r ∈ Ioo τ₂ R, r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r) = 0 := fun r hr ↦ by
    have hnot : r ∉ Ioo τ₁ τ₂ := fun h ↦ not_lt.mpr hr.1.le h.2
    have hclamp : min (max r τ₁) τ₂ = τ₂ := by
      rw [max_eq_left (by linarith [hr.1]), min_eq_right hr.1.le]
    simp only [g₂, g₂', hnot, ↓reduceIte, hclamp, hφτ₂, zero_mul, mul_zero, add_zero]
  have hζ_cont_mid : ContinuousOn ζ (Icc (τ₂ - δ) τ₂) :=
    (lipschitzWith_tent hδ).continuous.continuousOn
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r))
      volume 0 (τ₂ - δ) := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (τ₂ - δ)))] with r hr hne
    rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ τ₂ - δ)] at hr
    exact (h0_1 r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩).symm
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r))
      volume (τ₂ - δ) τ₂ := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ n * (φ' r * δ⁻¹ + q r * φ r * ζ r))
        (Icc (τ₂ - δ) τ₂) :=
      ((continuous_pow n).continuousOn).mul
        ((hφ.2.2.2.1.continuousOn.mul continuousOn_const).add
          (((hq_cont.mul hφ.2.2.1).continuousOn).mul hζ_cont_mid))
    refine (hcont.intervalIntegrable_of_Icc (by linarith)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton τ₂))] with r hr hne
    rw [Set.uIoc_of_le (by linarith : τ₂ - δ ≤ τ₂)] at hr
    have hr_in : r ∈ Ioo (τ₂ - δ) τ₂ := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hr_in2 : r ∈ Ioo τ₁ τ₂ := ⟨lt_trans hτ₁_lt hr_in.1, hr_in.2⟩
    simp only [g₂, g₂', ζ', hr_in, hr_in2, ↓reduceIte, max_eq_left hr_in2.1.le,
      min_eq_left hr_in2.2.le]
  have hint3 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r))
      volume τ₂ R := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton R))] with r hr hne
    rw [Set.uIoc_of_le hτ₂R] at hr
    exact (h0_3 r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral_eq_zero_of_eq_zero_Ioo (by linarith) h0_1,
    intervalIntegral_eq_zero_of_eq_zero_Ioo hτ₂R h0_3, zero_add, add_zero]
  have heq : (∫ r in (τ₂ - δ)..τ₂, r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r)) =
      ∫ r in (τ₂ - δ)..τ₂, r ^ n * (φ' r * δ⁻¹ + q r * φ r * ζ r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ₂)] with r hne hr
    rw [Set.uIoc_of_le (by linarith : τ₂ - δ ≤ τ₂)] at hr
    have hr_in : r ∈ Ioo (τ₂ - δ) τ₂ := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hr_in2 : r ∈ Ioo τ₁ τ₂ := ⟨lt_trans hτ₁_lt hr_in.1, hr_in.2⟩
    simp only [g₂, g₂', ζ', hr_in, hr_in2, ↓reduceIte, max_eq_left hr_in2.1.le,
      min_eq_left hr_in2.2.le]
  rw [heq]
  have hibp := radPhi_ibp_on (n := n) hp hα (by linarith : 0 ≤ τ₂ - δ)
    (by linarith : τ₂ - δ ≤ τ₂) (f := ζ) (f' := fun _ ↦ δ⁻¹)
    hζ_cont_mid continuousOn_const fun r hr ↦ by
      have hd := hasDerivAt_tent hδ hr.1.ne' hr.2.ne (by linarith [hr.2])
      simpa only [hr, ↓reduceIte] using hd
  have hζ_left : ζ (τ₂ - δ) = 0 := by
    dsimp only [ζ]
    rw [show τ₂ - δ - τ₂ = -δ by ring, abs_neg, abs_of_pos hδ, div_self hδ.ne', sub_self, max_self]
  have hζ_right : ζ τ₂ = 1 := by
    dsimp only [ζ]; rw [sub_self, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one]
  rw [hibp, hζ_left, hζ_right]; ring

private lemma exists_radial_test_neg_quad {n : ℕ} {p α r₁ r₂ : ℝ} (hp : 2 < p)
    (hα_pos : 0 < α) (hα_gr : α ∈ shootGround (n + 1) (Nat.succ_pos n) hp)
    (hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < radU (n + 1) (Nat.succ_pos n) hp α r)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hφr₁ : radPhi (n + 1) (Nat.succ_pos n) hp α r₁ = 0)
    (hφr₂ : radPhi (n + 1) (Nat.succ_pos n) hp α r₂ = 0) :
    let hN : 1 ≤ n + 1 := Nat.succ_pos n
    let u := radU (n + 1) hN hp α
    ∃ (R : ℝ) (Kh : ℝ≥0) (h h' : ℝ → ℝ) (S : Finset ℝ),
      0 < R ∧ LipschitzWith Kh h ∧ (∀ r : ℝ, R ≤ r → h r = 0) ∧
      Measurable h' ∧ (∀ r : ℝ, |h' r| ≤ Kh) ∧ (∀ r : ℝ, R ≤ r → h' r = 0) ∧
      (∀ r : ℝ, 0 < r → r ∉ S → HasDerivAt h (h' r) r) ∧
      (∫ r in (0 : ℝ)..R, r ^ n * (u r * h r)) = 0 ∧
      (∫ r in (0 : ℝ)..R, r ^ n * (h' r * h' r + gExtDeriv p (u r) * h r * h r)) < 0 := by
  intro hN u
  let φ := radPhi (n + 1) hN hp α
  let φ' := radPhi' (n + 1) hN hp α
  let q : ℝ → ℝ := fun r ↦ gExtDeriv p (u r)
  have hu := radU_spec hN hp hα_pos.le
  have hφ := radPhi_spec hN hp hα_pos.le
  have hq_cont : Continuous q := (continuous_gExtDeriv hp).comp hu.2.2.1
  obtain ⟨τ₁, hτ₁_pos, hφ_pos1, hφτ₁, hφ'τ₁⟩ :=
    exists_first_zero_radPhi_of_mem_shootGround hN hp hα_gr
  have hτ₁_le_r₁ : τ₁ ≤ r₁ := by
    by_contra hlt; push Not at hlt
    exact (hφ_pos1 r₁ ⟨hr₁.le, hlt⟩).ne' hφr₁
  obtain ⟨τ₂, hτ₁_lt_τ₂, hφτ₂, hφ'τ₂, _⟩ :=
    exists_second_zero_radPhi hp hα_pos.le hτ₁_pos hφτ₁ hφ'τ₁ (lt_of_le_of_lt hτ₁_le_r₁ hr₁₂) hφr₂
  set δ : ℝ := (τ₂ - τ₁) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hτ₁_lt_τ₂)
  set R : ℝ := τ₂ + δ + 1
  have hR : 0 < R := by dsimp only [R]; linarith
  have hτ₂_sub_gt : τ₁ < τ₂ - δ := by dsimp only [δ]; linarith
  let g₁ : ℝ → ℝ := fun r ↦ φ (min (max r 0) τ₁)
  let g₁' : ℝ → ℝ := fun r ↦ if r ∈ Ioo 0 τ₁ then φ' r else 0
  let g₂ : ℝ → ℝ := fun r ↦ φ (min (max r τ₁) τ₂)
  let g₂' : ℝ → ℝ := fun r ↦ if r ∈ Ioo τ₁ τ₂ then φ' r else 0
  let ζ : ℝ → ℝ := fun r ↦ max 0 (1 - |r - τ₂| / δ)
  let ζ' : ℝ → ℝ := fun r ↦
    if r ∈ Ioo (τ₂ - δ) τ₂ then δ⁻¹ else if r ∈ Ioo τ₂ (τ₂ + δ) then -δ⁻¹ else 0
  have hQ_g₁ : (∫ r in (0 : ℝ)..R, r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r)) = 0 :=
    morse_quad_g₁_zero hp hα_pos.le hτ₁_pos (by linarith) hφτ₁
  have hQ_g₂ : (∫ r in (0 : ℝ)..R, r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r)) = 0 :=
    morse_quad_g₂_zero hp hα_pos.le hτ₁_pos hτ₁_lt_τ₂ (by linarith) hφτ₁ hφτ₂
  have hB_g₂_ζ : (∫ r in (0 : ℝ)..R, r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r)) = τ₂ ^ n * φ' τ₂ :=
    morse_bilinear_g₂_tent hp hα_pos.le hτ₁_pos hδ hτ₂_sub_gt (by linarith) hφτ₂
  change φ τ₁ = 0 at hφτ₁
  change φ τ₂ = 0 at hφτ₂
  have hbound_φ' : ∃ Mφ' : ℝ, 0 ≤ Mφ' ∧ ∀ r ∈ Icc 0 R, |φ' r| ≤ Mφ' := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.2.2.2.1.continuousOn (s := Icc 0 R))
    exact ⟨max 0 M, le_max_left _ _, fun r hr ↦
      le_trans (by simpa [Real.norm_eq_abs] using hM r hr) (le_max_right _ _)⟩
  obtain ⟨Mφ', hMφ'_nn, hMφ'_bd⟩ := hbound_φ'
  have hg₁_lip : LipschitzWith ⟨Mφ', hMφ'_nn⟩ g₁ :=
    lipschitzWith_clamp_of_hasDerivAt hτ₁_pos.le hφ.2.2.1.continuousOn
      (fun r hr ↦ hφ.2.2.2.2.1 r hr.1)
      (fun r hr ↦ hMφ'_bd r ⟨hr.1.le, hr.2.le.trans (by linarith)⟩)
  have hg₂_lip : LipschitzWith ⟨Mφ', hMφ'_nn⟩ g₂ :=
    lipschitzWith_clamp_of_hasDerivAt hτ₁_lt_τ₂.le hφ.2.2.1.continuousOn
      (fun r hr ↦ hφ.2.2.2.2.1 r (by linarith [hr.1]))
      (fun r hr ↦ hMφ'_bd r ⟨by linarith [hr.1], hr.2.le.trans (by linarith)⟩)
  have hζ_lip : LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ ζ := lipschitzWith_tent hδ
  have hg₁'_meas : Measurable g₁' := measurable_ite_Ioo hφ.2.2.2.1.measurable
  have hg₂'_meas : Measurable g₂' := measurable_ite_Ioo hφ.2.2.2.1.measurable
  have hζ'_meas : Measurable ζ' :=
    measurable_const.ite measurableSet_Ioo (measurable_const.ite measurableSet_Ioo measurable_const)
  have hg₁'_bd : ∀ r : ℝ, |g₁' r| ≤ Mφ' := fun r ↦ by
    dsimp only [g₁']; split_ifs with hr
    · exact hMφ'_bd r ⟨hr.1.le, hr.2.le.trans (by linarith)⟩
    · simp [hMφ'_nn]
  have hg₂'_bd : ∀ r : ℝ, |g₂' r| ≤ Mφ' := fun r ↦ by
    dsimp only [g₂']; split_ifs with hr
    · exact hMφ'_bd r ⟨by linarith [hr.1], hr.2.le.trans (by linarith)⟩
    · simp [hMφ'_nn]
  have hζ'_bd : ∀ r : ℝ, |ζ' r| ≤ δ⁻¹ := fun r ↦ by
    dsimp only [ζ']; split_ifs
    · rw [abs_of_pos (inv_pos.mpr hδ)]
    · rw [abs_neg, abs_of_pos (inv_pos.mpr hδ)]
    · rw [abs_zero]; exact inv_nonneg.mpr hδ.le
  set A : ℝ := τ₂ ^ n * φ' τ₂
  have hA_pos : 0 < A := mul_pos (pow_pos (by linarith) n) hφ'τ₂
  set B : ℝ := ∫ r in (0 : ℝ)..R, r ^ n * (ζ' r * ζ' r + q r * ζ r * ζ r)
  set t : ℝ := -A / (|B| + 1)
  let h₂ : ℝ → ℝ := fun r ↦ g₂ r + t * ζ r
  let h₂' : ℝ → ℝ := fun r ↦ g₂' r + t * ζ' r
  have hint_Q_g₁ := intervalIntegrable_quad_piece (n := n) hR hq_cont hg₁_lip.continuous
    hg₁_lip.continuous hg₁'_meas hg₁'_meas hg₁'_bd hg₁'_bd
  have hint_Q_g₂ := intervalIntegrable_quad_piece (n := n) hR hq_cont hg₂_lip.continuous
    hg₂_lip.continuous hg₂'_meas hg₂'_meas hg₂'_bd hg₂'_bd
  have hint_B_g₂_ζ := intervalIntegrable_quad_piece (n := n) hR hq_cont hg₂_lip.continuous
    hζ_lip.continuous hg₂'_meas hζ'_meas hg₂'_bd hζ'_bd
  have hint_Q_ζ := intervalIntegrable_quad_piece (n := n) hR hq_cont hζ_lip.continuous
    hζ_lip.continuous hζ'_meas hζ'_meas hζ'_bd hζ'_bd
  have hQ_h₂ : (∫ r in (0 : ℝ)..R, r ^ n * (h₂' r * h₂' r + q r * h₂ r * h₂ r)) < 0 := by
    have hsplit : (fun r : ℝ ↦ r ^ n * (h₂' r * h₂' r + q r * h₂ r * h₂ r)) =
        fun r ↦ r ^ n * (g₂' r * g₂' r + q r * g₂ r * g₂ r) +
          (2 * t) * (r ^ n * (g₂' r * ζ' r + q r * g₂ r * ζ r)) +
          t ^ 2 * (r ^ n * (ζ' r * ζ' r + q r * ζ r * ζ r)) := by
      ext r; dsimp only [h₂, h₂']; ring
    rw [hsplit,
      intervalIntegral.integral_add (hint_Q_g₂.add (hint_B_g₂_ζ.const_mul _))
        (hint_Q_ζ.const_mul _),
      intervalIntegral.integral_add hint_Q_g₂ (hint_B_g₂_ζ.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hQ_g₂, hB_g₂_ζ, zero_add]
    have hneg := quadratic_neg_of_cross_pos (B := B) hA_pos
    change 2 * t * A + t ^ 2 * B < 0 at hneg
    linarith
  set I₁ : ℝ := ∫ r in (0 : ℝ)..R, r ^ n * u r * g₁ r
  set I₂ : ℝ := ∫ r in (0 : ℝ)..R, r ^ n * u r * h₂ r
  have hI₁_pos : 0 < I₁ := by
    have hcont_I₁ : Continuous (fun r : ℝ ↦ r ^ n * u r * g₁ r) :=
      ((continuous_pow n).mul hu.2.2.1).mul hg₁_lip.continuous
    have hpart2 : (∫ r in τ₁..R, r ^ n * u r * g₁ r) = 0 :=
      intervalIntegral_eq_zero_of_eq_zero_Ioo (by linarith) fun r hr ↦ by
        have hclamp : min (max r 0) τ₁ = τ₁ := by
          rw [max_eq_left (by linarith [hr.1]), min_eq_right hr.1.le]
        simp only [g₁, hclamp, hφτ₁, mul_zero]
    dsimp only [I₁]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_I₁.intervalIntegrable 0 τ₁) (hcont_I₁.intervalIntegrable τ₁ R),
      hpart2, add_zero]
    refine intervalIntegral.integral_pos hτ₁_pos hcont_I₁.continuousOn ?_ ?_
    · intro r hr
      have hclamp : min (max r 0) τ₁ = r := by rw [max_eq_left hr.1.le, min_eq_left hr.2]
      have hφ_nn : 0 ≤ g₁ r := by
        dsimp only [g₁]; rw [hclamp]
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · rw [hφτ₁]
        · exact (hφ_pos1 r ⟨hr.1.le, hlt⟩).le
      exact mul_nonneg (mul_nonneg (pow_nonneg hr.1.le n) (hu_pos r hr.1.le).le) hφ_nn
    · refine ⟨τ₁ / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hclamp : min (max (τ₁ / 2) 0) τ₁ = τ₁ / 2 := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      dsimp only [g₁]; rw [hclamp]
      exact mul_pos (mul_pos (pow_pos (half_pos hτ₁_pos) n) (hu_pos _ (by linarith)))
        (hφ_pos1 _ ⟨by linarith, by linarith⟩)
  let h : ℝ → ℝ := fun r ↦ I₂ * g₁ r - I₁ * h₂ r
  let h' : ℝ → ℝ := fun r ↦ I₂ * g₁' r - I₁ * h₂' r
  have hdisj_val : ∀ r : ℝ, 0 < r → g₁ r * h₂ r = 0 := fun r hr ↦ by
    by_cases hlt : r < τ₁
    · have h1 : g₂ r = 0 := by
        dsimp only [g₂]; rw [max_eq_right hlt.le, min_eq_left hτ₁_lt_τ₂.le, hφτ₁]
      have h2 : ζ r = 0 := by
        dsimp only [ζ]; rw [abs_of_neg (by linarith), max_eq_left]
        have : 1 ≤ -(r - τ₂) / δ := (one_le_div hδ).mpr (by linarith)
        linarith
      simp [h₂, h1, h2]
    · push Not at hlt
      have h1 : g₁ r = 0 := by
        dsimp only [g₁]; rw [max_eq_left hr.le, min_eq_right hlt, hφτ₁]
      simp [h1]
  have hdisj_deriv : ∀ r : ℝ, 0 < r → g₁' r * h₂' r = 0 := fun r _ ↦ by
    by_cases hlt : r < τ₁
    · have h1 : g₂' r = 0 := by
        dsimp only [g₂']
        split_ifs with ha
        · linarith [ha.1]
        · rfl
      have h2 : ζ' r = 0 := by
        dsimp only [ζ']
        split_ifs with ha hb
        · linarith [ha.1]
        · linarith [hb.1]
        · rfl
      simp [h₂', h1, h2]
    · push Not at hlt
      have h1 : g₁' r = 0 := by
        dsimp only [g₁']
        split_ifs with ha
        · linarith [ha.2]
        · rfl
      simp [h1]
  have hh_supp : ∀ r : ℝ, R ≤ r → h r = 0 := fun r hr ↦ by
    have h1 : g₁ r = 0 := by
      dsimp only [g₁]; rw [max_eq_left (by linarith), min_eq_right (by linarith), hφτ₁]
    have h2 : g₂ r = 0 := by
      dsimp only [g₂]; rw [max_eq_left (by linarith), min_eq_right (by linarith), hφτ₂]
    have h3 : ζ r = 0 := by
      dsimp only [ζ]; rw [abs_of_pos (by linarith), max_eq_left]
      have : 1 ≤ (r - τ₂) / δ := (one_le_div hδ).mpr (by linarith)
      linarith
    simp [h, h₂, h1, h2, h3]
  have hh'_supp : ∀ r : ℝ, R ≤ r → h' r = 0 := fun r hr ↦ by
    have h1 : g₁' r = 0 := by
      dsimp only [g₁']
      split_ifs with ha
      · linarith [ha.2]
      · rfl
    have h2 : g₂' r = 0 := by
      dsimp only [g₂']
      split_ifs with ha
      · linarith [ha.2]
      · rfl
    have h3 : ζ' r = 0 := by
      dsimp only [ζ']
      split_ifs with ha hb
      · linarith [ha.2]
      · linarith [hb.2]
      · rfl
    simp [h', h₂', h1, h2, h3]
  set Kh : ℝ≥0 := ⟨|I₂| * Mφ' + |I₁| * (Mφ' + |t| * δ⁻¹), by positivity⟩
  have hh_lip : LipschitzWith Kh h := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hg₁_lip.dist_le_mul x y
    have h2 := hg₂_lip.dist_le_mul x y
    have h3 := hζ_lip.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 h3 ⊢
    have hdiff : h x - h y = I₂ * (g₁ x - g₁ y) - I₁ * ((g₂ x - g₂ y) + t * (ζ x - ζ y)) := by
      dsimp only [h, h₂]; ring
    rw [hdiff]
    calc |I₂ * (g₁ x - g₁ y) - I₁ * ((g₂ x - g₂ y) + t * (ζ x - ζ y))|
        ≤ |I₂ * (g₁ x - g₁ y)| + |I₁ * ((g₂ x - g₂ y) + t * (ζ x - ζ y))| := abs_sub _ _
      _ ≤ |I₂| * |g₁ x - g₁ y| + |I₁| * (|g₂ x - g₂ y| + |t| * |ζ x - ζ y|) := by
          rw [abs_mul, abs_mul]
          have htri := abs_add_le (g₂ x - g₂ y) (t * (ζ x - ζ y))
          rw [abs_mul] at htri
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htri (abs_nonneg _))
      _ ≤ (Kh : ℝ) * |x - y| := by
          have h1' : |I₂| * |g₁ x - g₁ y| ≤ |I₂| * (Mφ' * |x - y|) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          have h3' : |t| * |ζ x - ζ y| ≤ |t| * (δ⁻¹ * |x - y|) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          have h23' : |I₁| * (|g₂ x - g₂ y| + |t| * |ζ x - ζ y|) ≤
              |I₁| * (Mφ' * |x - y| + |t| * (δ⁻¹ * |x - y|)) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 h3') (abs_nonneg _)
          calc |I₂| * |g₁ x - g₁ y| + |I₁| * (|g₂ x - g₂ y| + |t| * |ζ x - ζ y|)
              ≤ |I₂| * (Mφ' * |x - y|) + |I₁| * (Mφ' * |x - y| + |t| * (δ⁻¹ * |x - y|)) :=
                add_le_add h1' h23'
            _ = (|I₂| * Mφ' + |I₁| * (Mφ' + |t| * δ⁻¹)) * |x - y| := by ring
  have hh'_meas : Measurable h' :=
    (measurable_const.mul hg₁'_meas).sub
      (measurable_const.mul (hg₂'_meas.add (measurable_const.mul hζ'_meas)))
  have hh'_bd : ∀ r : ℝ, |h' r| ≤ Kh := fun r ↦ by
    change |I₂ * g₁' r - I₁ * (g₂' r + t * ζ' r)| ≤ |I₂| * Mφ' + |I₁| * (Mφ' + |t| * δ⁻¹)
    calc |I₂ * g₁' r - I₁ * (g₂' r + t * ζ' r)|
        ≤ |I₂| * |g₁' r| + |I₁| * (|g₂' r| + |t| * |ζ' r|) := by
          calc _ ≤ |I₂ * g₁' r| + |I₁ * (g₂' r + t * ζ' r)| := abs_sub _ _
            _ = |I₂| * |g₁' r| + |I₁| * |g₂' r + t * ζ' r| := by rw [abs_mul, abs_mul]
            _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (by simpa [abs_mul] using abs_add_le (g₂' r) (t * ζ' r)) (abs_nonneg _))
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hg₁'_bd r) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left
            (add_le_add (hg₂'_bd r) (mul_le_mul_of_nonneg_left (hζ'_bd r) (abs_nonneg _)))
            (abs_nonneg _))
  let S : Finset ℝ := {τ₁, τ₂ - δ, τ₂, τ₂ + δ}
  have hh_deriv : ∀ r : ℝ, 0 < r → r ∉ S → HasDerivAt h (h' r) r := by
    intro r hr hnotS
    have hne1 : r ≠ τ₁ := fun heq ↦ hnotS (by simp [S, heq])
    have hne2 : r ≠ τ₂ - δ := fun heq ↦ hnotS (by simp [S, heq])
    have hne3 : r ≠ τ₂ := fun heq ↦ hnotS (by simp [S, heq])
    have hne4 : r ≠ τ₂ + δ := fun heq ↦ hnotS (by simp [S, heq])
    have hd1 : HasDerivAt g₁ (g₁' r) r := by
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hev : g₁ =ᶠ[𝓝 r] φ := by
          filter_upwards [Ioo_mem_nhds hr hlt] with s hs
          dsimp only [g₁]; rw [max_eq_left hs.1.le, min_eq_left hs.2.le]
        have hmem : r ∈ Ioo 0 τ₁ := ⟨hr, hlt⟩
        have hval : g₁' r = φ' r := by simp only [g₁', hmem, ↓reduceIte]
        rw [hval]; exact (hφ.2.2.2.2.1 r hr).congr_of_eventuallyEq hev
      · have hev : g₁ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          have hs' : τ₁ < s := hs
          dsimp only [g₁]; rw [max_eq_left (by linarith), min_eq_right hs'.le, hφτ₁]
        have hval : g₁' r = 0 := by
          dsimp only [g₁']
          split_ifs with ha
          · linarith [ha.2]
          · rfl
        rw [hval]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    have hd2 : HasDerivAt g₂ (g₂' r) r := by
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have hev : g₂ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt1] with s hs
          have hs' : s < τ₁ := hs
          dsimp only [g₂]; rw [max_eq_right hs'.le, min_eq_left hτ₁_lt_τ₂.le, hφτ₁]
        have hval : g₂' r = 0 := by
          dsimp only [g₂']
          split_ifs with ha
          · linarith [ha.1]
          · rfl
        rw [hval]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
      · rcases lt_or_gt_of_ne hne3 with hlt2 | hgt2
        · have hev : g₂ =ᶠ[𝓝 r] φ := by
            filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
            dsimp only [g₂]; rw [max_eq_left hs.1.le, min_eq_left hs.2.le]
          have hmem : r ∈ Ioo τ₁ τ₂ := ⟨hgt1, hlt2⟩
          have hval : g₂' r = φ' r := by simp only [g₂', hmem, ↓reduceIte]
          rw [hval]; exact (hφ.2.2.2.2.1 r hr).congr_of_eventuallyEq hev
        · have hev : g₂ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt2] with s hs
            have hs' : τ₂ < s := hs
            dsimp only [g₂]; rw [max_eq_left (by linarith), min_eq_right hs'.le, hφτ₂]
          have hval : g₂' r = 0 := by
            dsimp only [g₂']
            split_ifs with ha
            · linarith [ha.2]
            · rfl
          rw [hval]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    have hd3 : HasDerivAt ζ (ζ' r) r := hasDerivAt_tent hδ hne2 hne3 hne4
    exact (hd1.const_mul I₂).sub ((hd2.add (hd3.const_mul t)).const_mul I₁)
  have horth_1d : (∫ r in (0 : ℝ)..R, r ^ n * (u r * h r)) = 0 := by
    have hfun : (fun r : ℝ ↦ r ^ n * (u r * h r)) =
        fun r ↦ I₂ * (r ^ n * u r * g₁ r) - I₁ * (r ^ n * u r * h₂ r) := by
      ext r; dsimp only [h]; ring
    have hc1 : Continuous (fun r : ℝ ↦ r ^ n * u r * g₁ r) :=
      ((continuous_pow n).mul hu.2.2.1).mul hg₁_lip.continuous
    have hc2 : Continuous (fun r : ℝ ↦ r ^ n * u r * h₂ r) :=
      ((continuous_pow n).mul hu.2.2.1).mul
        (hg₂_lip.continuous.add (continuous_const.mul hζ_lip.continuous))
    rw [hfun, intervalIntegral.integral_sub ((hc1.intervalIntegrable 0 R).const_mul I₂)
        ((hc2.intervalIntegrable 0 R).const_mul I₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change I₂ * I₁ - I₁ * I₂ = 0
    ring
  have hQ_h_neg : (∫ r in (0 : ℝ)..R, r ^ n * (h' r * h' r + q r * h r * h r)) < 0 := by
    have hh₂'_meas : Measurable h₂' := hg₂'_meas.add (measurable_const.mul hζ'_meas)
    have hh₂'_bd : ∀ r : ℝ, |h₂' r| ≤ Mφ' + |t| * δ⁻¹ := fun r ↦ by
      calc |g₂' r + t * ζ' r| ≤ |g₂' r| + |t * ζ' r| := abs_add_le _ _
        _ = |g₂' r| + |t| * |ζ' r| := by rw [abs_mul]
        _ ≤ Mφ' + |t| * δ⁻¹ := by nlinarith [hg₂'_bd r, hζ'_bd r, abs_nonneg t]
    have hh₂_cont : Continuous h₂ := hg₂_lip.continuous.add (continuous_const.mul hζ_lip.continuous)
    have hint_Q_h₂ := intervalIntegrable_quad_piece (n := n) hR hq_cont hh₂_cont hh₂_cont
      hh₂'_meas hh₂'_meas hh₂'_bd hh₂'_bd
    have hae : (∫ r in (0 : ℝ)..R, r ^ n * (h' r * h' r + q r * h r * h r)) =
        ∫ r in (0 : ℝ)..R,
          (I₂ ^ 2 * (r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r)) +
            I₁ ^ 2 * (r ^ n * (h₂' r * h₂' r + q r * h₂ r * h₂ r))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with r hr
      rw [Set.uIoc_of_le hR.le] at hr
      have hd1 := hdisj_val r hr.1
      have hd2 := hdisj_deriv r hr.1
      dsimp only [h, h']
      calc r ^ n * ((I₂ * g₁' r - I₁ * h₂' r) * (I₂ * g₁' r - I₁ * h₂' r) +
            q r * (I₂ * g₁ r - I₁ * h₂ r) * (I₂ * g₁ r - I₁ * h₂ r))
          = I₂ ^ 2 * (r ^ n * (g₁' r * g₁' r + q r * g₁ r * g₁ r)) +
            I₁ ^ 2 * (r ^ n * (h₂' r * h₂' r + q r * h₂ r * h₂ r)) -
            2 * I₁ * I₂ * r ^ n * (g₁' r * h₂' r + q r * (g₁ r * h₂ r)) := by ring
        _ = _ := by rw [hd1, hd2, mul_zero, add_zero, mul_zero, sub_zero]
    rw [hae, intervalIntegral.integral_add (hint_Q_g₁.const_mul _) (hint_Q_h₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hQ_g₁, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hI₁_pos) hQ_h₂
  exact ⟨R, Kh, h, h', S, hR, hh_lip, hh_supp, hh'_meas, hh'_bd, hh'_supp, hh_deriv,
    horth_1d, hQ_h_neg⟩

private lemma l2_inner_radial_eq_zero {n : ℕ} {R : ℝ} (hR : 0 < R)
    {v ψ : H₀¹(⊤Ω[n + 1])} {v_rad u h : ℝ → ℝ}
    (hv_ae : (W1p.value (v : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] fun x ↦ v_rad ‖x‖)
    (hψ_val : (W1p.value (ψ : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] fun x ↦ h ‖x‖)
    (hv_eq : ∀ r : ℝ, 0 ≤ r → v_rad r = u r)
    (hh_supp : ∀ r : ℝ, R ≤ r → h r = 0)
    (horth_1d : (∫ r in (0 : ℝ)..R, r ^ n * (u r * h r)) = 0) :
    ⟪W1p.value (v : H¹(⊤Ω[n + 1])), W1p.value (ψ : H¹(⊤Ω[n + 1]))⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def, setIntegral_top_eq_orb]
  have hae : (fun x : ℝ^[n + 1] ↦ ⟪W1p.value (v : H¹(⊤Ω[n + 1])) x,
        W1p.value (ψ : H¹(⊤Ω[n + 1])) x⟫_ℝ) =ᵐ[volume] fun x ↦ u ‖x‖ * h ‖x‖ := by
    filter_upwards [hv_ae, hψ_val] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm, hv_eq ‖x‖ (norm_nonneg x)]
  rw [integral_congr_ae hae, radial_integral_eq (fun r ↦ u r * h r),
    integral_Ioi_eq_intervalIntegral_of_supp hR
      (fun r hr ↦ by rw [hh_supp r hr, mul_zero, mul_zero]),
    horth_1d, mul_zero]

private lemma quad_form_radial_eq {n : ℕ} {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    {Kh : ℝ≥0} {ψ : H₀¹(⊤Ω[n + 1])} {v_rad u h h' : ℝ → ℝ}
    (hv_eq : ∀ r : ℝ, 0 ≤ r → v_rad r = u r)
    (hu_cont : Continuous u) (hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < u r)
    (hh_lip : LipschitzWith Kh h) (hh_supp : ∀ r : ℝ, R ≤ r → h r = 0)
    (hh'_meas : Measurable h') (hh'_bd : ∀ r : ℝ, |h' r| ≤ Kh)
    (hh'_supp : ∀ r : ℝ, R ≤ r → h' r = 0)
    (hψ_val : (W1p.value (ψ : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] fun x ↦ h ‖x‖)
    (hψ_grad : (W1p.gradient (ψ : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ^[n + 1]) =ᵐ[volume]
      fun x ↦ (h' ‖x‖ / ‖x‖) • x) :
    ‖W1p.gradient (ψ : H¹(⊤Ω[n + 1]))‖ ^ 2 +
        1 * ‖W1p.value (ψ : H¹(⊤Ω[n + 1]))‖ ^ 2 -
        (p - 1) * ∫ x : ℝ^[n + 1], (v_rad ‖x‖) ^ (p - 2) * (h ‖x‖) ^ 2 =
      ((n + 1 : ℕ) : ℝ) * volume.real (ball (0 : ℝ^[n + 1]) 1) *
        ∫ r in (0 : ℝ)..R, r ^ n * (h' r * h' r + gExtDeriv p (u r) * h r * h r) := by
  let ω : ℝ := ((n + 1 : ℕ) : ℝ) * volume.real (ball (0 : ℝ^[n + 1]) 1)
  have hgrad_sq : ‖W1p.gradient (ψ : H¹(⊤Ω[n + 1]))‖ ^ 2 =
      ω * ∫ r in (0 : ℝ)..R, r ^ n * (h' r) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, setIntegral_top_eq_orb]
    have hae : (fun x : ℝ^[n + 1] ↦ ⟪W1p.gradient (ψ : H¹(⊤Ω[n + 1])) x,
          W1p.gradient (ψ : H¹(⊤Ω[n + 1])) x⟫_ℝ) =ᵐ[volume] fun x ↦ (h' ‖x‖) ^ 2 := by
      filter_upwards [hψ_grad,
        compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ^[n + 1]))] with x hx hne
      rw [hx, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (norm_pos_iff.mpr hne), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne), sq_abs]
    rw [integral_congr_ae hae, radial_integral_eq (fun r ↦ (h' r) ^ 2),
      integral_Ioi_eq_intervalIntegral_of_supp hR
        (fun r hr ↦ by rw [hh'_supp r hr, sq, mul_zero, mul_zero])]
  have hval_sq : ‖W1p.value (ψ : H¹(⊤Ω[n + 1]))‖ ^ 2 =
      ω * ∫ r in (0 : ℝ)..R, r ^ n * (h r) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, setIntegral_top_eq_orb]
    have hae : (fun x : ℝ^[n + 1] ↦ ⟪W1p.value (ψ : H¹(⊤Ω[n + 1])) x,
          W1p.value (ψ : H¹(⊤Ω[n + 1])) x⟫_ℝ) =ᵐ[volume] fun x ↦ (h ‖x‖) ^ 2 := by
      filter_upwards [hψ_val] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, radial_integral_eq (fun r ↦ (h r) ^ 2),
      integral_Ioi_eq_intervalIntegral_of_supp hR
        (fun r hr ↦ by rw [hh_supp r hr, sq, mul_zero, mul_zero])]
  have hpot_eq : (∫ x : ℝ^[n + 1], (v_rad ‖x‖) ^ (p - 2) * (h ‖x‖) ^ 2) =
      ω * ∫ r in (0 : ℝ)..R, r ^ n * ((u r) ^ (p - 2) * (h r) ^ 2) := by
    have hae : (fun x : ℝ^[n + 1] ↦ (v_rad ‖x‖) ^ (p - 2) * (h ‖x‖) ^ 2) =ᵐ[volume]
        fun x ↦ (u ‖x‖) ^ (p - 2) * (h ‖x‖) ^ 2 :=
      Eventually.of_forall fun x ↦ by dsimp only; rw [hv_eq ‖x‖ (norm_nonneg x)]
    rw [integral_congr_ae hae,
      radial_integral_eq (fun r ↦ (u r) ^ (p - 2) * (h r) ^ 2),
      integral_Ioi_eq_intervalIntegral_of_supp hR
        (fun r hr ↦ by rw [hh_supp r hr, sq, mul_zero, mul_zero, mul_zero])]
  have hint_h'2 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (h' r) ^ 2) volume 0 R := by
    simpa only [sq] using
      intervalIntegrable_pow_mul_bounded (n := n) hR hh'_meas hh'_meas hh'_bd hh'_bd
  have hint_h2 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * (h r) ^ 2) volume 0 R :=
    ((continuous_pow n).mul (hh_lip.continuous.pow 2)).intervalIntegrable 0 R
  have hint_uh2 : IntervalIntegrable (fun r : ℝ ↦ r ^ n * ((u r) ^ (p - 2) * (h r) ^ 2))
      volume 0 R := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ n * ((u r) ^ (p - 2) * (h r) ^ 2)) (Icc 0 R) :=
      ((continuous_pow n).continuousOn).mul
        (((hu_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))).mul
          (hh_lip.continuous.pow 2).continuousOn)
    exact hcont.intervalIntegrable_of_Icc hR.le
  rw [hgrad_sq, hval_sq, hpot_eq, one_mul,
    show ω * (∫ r in (0 : ℝ)..R, r ^ n * (h' r) ^ 2) +
        ω * (∫ r in (0 : ℝ)..R, r ^ n * (h r) ^ 2) -
        (p - 1) * (ω * ∫ r in (0 : ℝ)..R, r ^ n * ((u r) ^ (p - 2) * (h r) ^ 2)) =
      ω * ((∫ r in (0 : ℝ)..R, r ^ n * (h' r) ^ 2) +
        (∫ r in (0 : ℝ)..R, r ^ n * (h r) ^ 2) -
        (p - 1) * ∫ r in (0 : ℝ)..R, r ^ n * ((u r) ^ (p - 2) * (h r) ^ 2)) by ring]
  congr 1
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_h'2 hint_h2,
    ← intervalIntegral.integral_sub (hint_h'2.add hint_h2) (hint_uh2.const_mul (p - 1))]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hR.le] at hr
  rw [gExtDeriv_eq_of_pos hp (hu_pos r hr.1)]; ring

/-- **Radial Morse-index-one property**: for every positive strictly-decreasing $C^2$ radial
mass-sphere minimizer at frequency $\lambda = 1$, the linearized radial variation `radPhi` has at
most one positive zero on $(0, \infty)$. -/
theorem morseOne_of_rescaled_minimizer {n : ℕ} {p ρ' : ℝ}
    (hp : IsMassSubcritical (n + 1) p) (hρ' : 0 < ρ') {v : H₀¹(⊤Ω[n + 1])}
    {v_rad : ℝ → ℝ} (hv_sph : v ∈ massSphere ⊤Ω[n + 1] ρ')
    (hv_min : autonomousEnergy ⊤Ω[n + 1] p v =
      sInf (autonomousEnergy ⊤Ω[n + 1] p '' massSphere ⊤Ω[n + 1] ρ'))
    (hv_sol : IsAutonomousLimitSol p 1 v)
    (hv_c2 : ContDiff ℝ 2 v_rad) (hv_pos : ∀ r : ℝ, 0 ≤ r → 0 < v_rad r)
    (hv_anti : StrictAntiOn v_rad (Ici 0)) (hv_d0 : deriv v_rad 0 = 0)
    (hv_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv v_rad) r) - (((n + 1 : ℕ) : ℝ) - 1) / r * deriv v_rad r + v_rad r =
        (v_rad r) ^ (p - 1))
    (hv_ae : (W1p.value (v : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] fun x ↦ v_rad ‖x‖) :
    let hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
    ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      radPhi (n + 1) (Nat.succ_pos n) hp2 (v_rad 0) r₁ = 0 →
      radPhi (n + 1) (Nat.succ_pos n) hp2 (v_rad 0) r₂ ≠ 0 := by
  intro hp2 r₁ r₂ hr₁ hr₁₂ hφr₁ hφr₂
  let hN : 1 ≤ n + 1 := Nat.succ_pos n
  have hα_pos : 0 < v_rad 0 := hv_pos 0 le_rfl
  obtain ⟨hα_gr, hv_eq_u⟩ :=
    radialGround_eq_radU hN hp2 hv_c2 hv_pos hv_anti hv_d0 hv_ode
  have hu := radU_spec hN hp2 hα_pos.le
  have hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < radU (n + 1) hN hp2 (v_rad 0) r := fun r hr ↦ by
    rw [← (hv_eq_u r hr).1]; exact hv_pos r hr
  obtain ⟨R, Kh, h, h', S, hR, hh_lip, hh_supp, hh'_meas, hh'_bd, hh'_supp, hh_deriv,
      horth_1d, hQ_h_neg⟩ :=
    exists_radial_test_neg_quad hp2 hα_pos hα_gr hu_pos hr₁ hr₁₂ hφr₁ hφr₂
  obtain ⟨ψ, hψ_val, hψ_grad⟩ :=
    exists_w1p0_radial_of_lipschitz hR hh_lip hh_supp hh'_meas hh'_bd hh'_supp hh_deriv
  have horth := l2_inner_radial_eq_zero hR hv_ae hψ_val (fun r hr ↦ (hv_eq_u r hr).1)
    hh_supp horth_1d
  have hQ_eq := quad_form_radial_eq hp2 hR (fun r hr ↦ (hv_eq_u r hr).1) hu.2.2.1 hu_pos
    hh_lip hh_supp hh'_meas hh'_bd hh'_supp hψ_val hψ_grad
  have hω_pos : 0 < ((n + 1 : ℕ) : ℝ) * volume.real (ball (0 : ℝ^[n + 1]) 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : ℝ^[n + 1]) zero_lt_one).ne'
        measure_ball_lt_top.ne)
  have hM_h : ∀ x : ℝ^[n + 1], |h ‖x‖| ≤ (Kh : ℝ) * R := fun x ↦ by
    by_cases hx : ‖x‖ < R
    · have h1 := hh_lip.dist_le_mul ‖x‖ R
      rw [Real.dist_eq, Real.dist_eq, hh_supp R le_rfl, sub_zero,
        abs_of_neg (by linarith : ‖x‖ - R < 0)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) Kh.coe_nonneg)
    · rw [hh_supp ‖x‖ (not_lt.mp hx), abs_zero]; positivity
  have h2nd := secondVariation_nonneg_of_minimizer hp hρ' hv_sph hv_min hv_sol
    (hv_c2.continuous.comp continuous_norm) (fun x ↦ hv_pos ‖x‖ (norm_nonneg x)) hv_ae horth hψ_val
    hR (mul_nonneg Kh.coe_nonneg hR.le) hM_h (fun x hx ↦ hh_supp ‖x‖ hx)
  dsimp only [Function.comp_apply] at h2nd
  have hQ_neg := hQ_eq.trans_lt (mul_neg_of_pos_of_neg hω_pos hQ_h_neg)
  linarith

end MorseIndexOne

/-! ### Centered positive radial minimizer and orbital uniqueness -/

section OrbitalUniqueness

private lemma gradient_comp_add_const {N : ℕ} {g : ℝ^[N] → ℝ} (hg : ContDiff ℝ 2 g) (y x : ℝ^[N]) :
    ∇ (fun z : ℝ^[N] ↦ g (z + y)) x = ∇ g (x + y) :=
  HasGradientAt.gradient
    ((hasFDerivAt_comp_add_right y).mpr (hg.differentiable (by norm_num) (x + y)).hasGradientAt)

private lemma neg_c2_rep_of_minimizer {N : ℕ} {p lam : ℝ} {u : H₀¹(⊤Ω[N])} {g : ℝ^[N] → ℝ}
    (hgu : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g)
    (hgrad : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x) :
    ((W1p.value ((-u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ -g x) ∧
    ((W1p.gradient ((-u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      ∇ (fun x ↦ -g x)) ∧
    (∀ x : ℝ^[N], -(Δ (fun z ↦ -g z) x) + lam * (-g x) = |-g x| ^ (p - 2) * (-g x)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hneg_v : (W1p.value ((-u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ -W1p.value (u : H¹(⊤Ω[N])) x :=
      ae_eq_volume_of_restrict_top_orb
        (W1p.value_neg_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2) (u : H¹(⊤Ω[N])))
    filter_upwards [hneg_v, hgu] with x h1 h2; rw [h1, h2]
  · have hneg_g : (W1p.gradient ((-u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ -W1p.gradient (u : H¹(⊤Ω[N])) x :=
      ae_eq_volume_of_restrict_top_orb
        (W1p.gradient_neg_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2) (u : H¹(⊤Ω[N])))
    filter_upwards [hneg_g, hgrad] with x h1 h2
    rw [h1, h2]
    exact (TauCeti.gradient_neg (f := g) (x := x)).symm
  · intro x
    have hlap : Δ (fun z ↦ -g z) x = -(Δ g x) := by
      rw [← Pi.neg_def, congrFun InnerProductSpace.laplacian_neg x, Pi.neg_apply]
    rw [hlap, abs_neg]
    linarith [hpde x]

private lemma exists_centered_pos_radial_of_pos_minimizer {N : ℕ} {p ρ lam : ℝ}
    (hN : 1 ≤ N) (hp2 : 2 < p) (hlam : 0 < lam) {u : H₀¹(⊤Ω[N])} {g : ℝ^[N] → ℝ}
    (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))
    (hsol : IsAutonomousLimitSol p lam u) (hg_c2 : ContDiff ℝ 2 g)
    (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hgu : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g)
    (hgrad : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x)
    (hdecay : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ (y : ℝ^[N]) (u₀ : H₀¹(⊤Ω[N])) (u_rad : ℝ → ℝ),
      u₀ = W1p0.translateUniv (-y) u ∧
      u₀ ∈ massSphere ⊤Ω[N] ρ ∧
      autonomousEnergy ⊤Ω[N] p u₀ = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
      IsAutonomousLimitSol p lam u₀ ∧
      ContDiff ℝ 2 u_rad ∧ ContDiff ℝ 2 (fun x : ℝ^[N] ↦ u_rad ‖x‖) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < u_rad r) ∧ StrictAntiOn u_rad (Ici 0) ∧ deriv u_rad 0 = 0 ∧
      (∀ r : ℝ, 0 < r →
        -(deriv (deriv u_rad) r) - ((N : ℝ) - 1) / r * deriv u_rad r + lam * u_rad r =
          (u_rad r) ^ (p - 1)) ∧
      ((W1p.value (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ u_rad ‖x‖) ∧
      ((W1p.gradient (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        ∇ (fun x : ℝ^[N] ↦ u_rad ‖x‖)) := by
  obtain ⟨y, u_rad, hrad_eq, hrad_c2, hrad_vec_c2, hrad_pos, hrad_anti, hrad_d0, _, hrad_ode⟩ :=
    exists_radial_profile_of_c2_pos_sol hN hp2 hlam hg_c2 hg_pos hpde hdecay
  let u₀ : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-y) u
  have hmp := (measurePreserving_sub_right (volume : Measure ℝ^[N]) (-y)).quasiMeasurePreserving
  have hval0 : (W1p.value (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ u_rad ‖x‖ := by
    have h1 := W1p0.value_translateUniv_ae (-y) u
    have h2 := hmp.ae_eq_comp hgu
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hrad_eq, sub_neg_eq_add, add_sub_cancel_right]
  have hgrad0 : (W1p.gradient (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      ∇ (fun x : ℝ^[N] ↦ u_rad ‖x‖) := by
    have h1 := W1p0.gradient_translateUniv_ae (-y) u
    have h2 := hmp.ae_eq_comp hgrad
    have hfun : (fun z : ℝ^[N] ↦ u_rad ‖z‖) = fun z ↦ g (z + y) := by
      ext z; rw [hrad_eq, add_sub_cancel_right]
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, sub_neg_eq_add, hfun, gradient_comp_add_const hg_c2 y x]
  exact ⟨y, u₀, u_rad, rfl,
    (translateUniv_mem_massSphere_iff (-y)).mpr hu_sph,
    (autonomousEnergy_translateUniv (-y) p u).trans hu_min,
    hsol.translateUniv (-y), hrad_c2, hrad_vec_c2, hrad_pos, hrad_anti, hrad_d0,
    hrad_ode, hval0, hgrad0⟩

private lemma exists_centered_pos_radial_of_minimizer {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) {u : H₀¹(⊤Ω[N])}
    (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ)) :
    ∃ (y : ℝ^[N]) (u₀ : H₀¹(⊤Ω[N])) (u_rad : ℝ → ℝ) (lam : ℝ),
      (u₀ = W1p0.translateUniv (-y) u ∨ u₀ = W1p0.translateUniv (-y) (-u)) ∧
      u₀ ∈ massSphere ⊤Ω[N] ρ ∧
      autonomousEnergy ⊤Ω[N] p u₀ = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
      IsAutonomousLimitSol p lam u₀ ∧ 0 < lam ∧
      ContDiff ℝ 2 u_rad ∧ ContDiff ℝ 2 (fun x : ℝ^[N] ↦ u_rad ‖x‖) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < u_rad r) ∧ StrictAntiOn u_rad (Ici 0) ∧ deriv u_rad 0 = 0 ∧
      (∀ r : ℝ, 0 < r →
        -(deriv (deriv u_rad) r) - ((N : ℝ) - 1) / r * deriv u_rad r + lam * u_rad r =
          (u_rad r) ^ (p - 1)) ∧
      ((W1p.value (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ u_rad ‖x‖) ∧
      ((W1p.gradient (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        ∇ (fun x : ℝ^[N] ↦ u_rad ‖x‖)) := by
  have hsub := isMassSubcritical_iff.mp hp
  rcases hsub with ⟨hN, hp2, _⟩
  have hsd :=
    PaperLib.Analysis.SemilinearEllipticSplitting.sign_definite_c2_rep_of_minimizer hp hρ hu_sph
      hu_min
  rcases hsd with ⟨lam, g, hlam, hsol, hg_c2, hgu, hgrad, hpde, hdecay, hsign⟩
  rcases hsign with hg_pos | hg_neg
  · have hc := exists_centered_pos_radial_of_pos_minimizer hN hp2 hlam hu_sph hu_min hsol hg_c2
      hg_pos hgu hgrad hpde hdecay
    rcases hc with ⟨y, u₀, u_rad, hdef, hsph, hmin, hsol0, hc2, hvc2, hpos, hanti, hd0, hode, hval,
      hgr⟩
    exact ⟨y, u₀, u_rad, lam, Or.inl hdef, hsph, hmin, hsol0, hlam, hc2, hvc2, hpos, hanti, hd0,
      hode, hval, hgr⟩
  · have hneg := neg_c2_rep_of_minimizer hgu hgrad hpde
    rcases hneg with ⟨hval_neg, hgrad_neg, hpde_neg⟩
    have hc := exists_centered_pos_radial_of_pos_minimizer hN hp2 hlam
      (neg_mem_massSphere_iff.mpr hu_sph) ((autonomousEnergy_neg ⊤Ω[N] p u).trans hu_min)
      hsol.neg hg_c2.neg (fun x ↦ neg_pos.mpr (hg_neg x)) hval_neg hgrad_neg hpde_neg
      (by simpa using hdecay.neg)
    rcases hc with ⟨y, u₀, u_rad, hdef, hsph, hmin, hsol0, hc2, hvc2, hpos, hanti, hd0, hode, hval,
      hgr⟩
    exact ⟨y, u₀, u_rad, lam, Or.inr hdef, hsph, hmin, hsol0, hlam, hc2, hvc2, hpos, hanti, hd0,
      hode, hval, hgr⟩

private lemma untranslate_eq_of_translate_neg {N : ℕ} {y : ℝ^[N]} {v w : H₀¹(⊤Ω[N])}
    (h : W1p0.translateUniv (-y) v = w) : v = W1p0.translateUniv y w := by
  have happ := congrArg (W1p0.translateUniv y) h
  have hcancel : W1p0.translateUniv y (W1p0.translateUniv (-y) v) = v := by
    simpa only [W1p0.translateUniv_symm] using (W1p0.translateUniv y).apply_symm_apply v
  exact hcancel.symm.trans happ

private lemma centered_radial_eq_of_minimizers {n : ℕ} {p ρ lam_u lam_w : ℝ}
    (hp : IsMassSubcritical (n + 1) p) (hρ : 0 < ρ)
    (hlam_u : 0 < lam_u) (hlam_w : 0 < lam_w)
    {u₀ w : H₀¹(⊤Ω[n + 1])} {u_rad w_rad : ℝ → ℝ}
    (hu₀_sph : u₀ ∈ massSphere ⊤Ω[n + 1] ρ)
    (hu₀_min : autonomousEnergy ⊤Ω[n + 1] p u₀ =
      sInf (autonomousEnergy ⊤Ω[n + 1] p '' massSphere ⊤Ω[n + 1] ρ))
    (hu₀_sol : IsAutonomousLimitSol p lam_u u₀)
    (hu_c2 : ContDiff ℝ 2 u_rad) (hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < u_rad r)
    (hu_anti : StrictAntiOn u_rad (Ici 0)) (hu_d0 : deriv u_rad 0 = 0)
    (hu_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv u_rad) r) - (((n + 1 : ℕ) : ℝ) - 1) / r * deriv u_rad r +
        lam_u * u_rad r = (u_rad r) ^ (p - 1))
    (hu_val : (W1p.value (u₀ : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] fun x ↦ u_rad ‖x‖)
    (hw_sph : w ∈ massSphere ⊤Ω[n + 1] ρ)
    (hw_min : autonomousEnergy ⊤Ω[n + 1] p w =
      sInf (autonomousEnergy ⊤Ω[n + 1] p '' massSphere ⊤Ω[n + 1] ρ))
    (hw_sol : IsAutonomousLimitSol p lam_w w)
    (hw_c2 : ContDiff ℝ 2 w_rad) (hw_pos : ∀ r : ℝ, 0 ≤ r → 0 < w_rad r)
    (hw_anti : StrictAntiOn w_rad (Ici 0)) (hw_d0 : deriv w_rad 0 = 0)
    (hw_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv w_rad) r) - (((n + 1 : ℕ) : ℝ) - 1) / r * deriv w_rad r +
        lam_w * w_rad r = (w_rad r) ^ (p - 1))
    (hw_val : (W1p.value (w : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) :
    u₀ = w := by
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have hrw := rescaled_minimizer_lam_one hp hρ hlam_w hw_sph hw_min hw_sol hw_c2 hw_pos hw_anti
    hw_d0 hw_ode hw_val
  rcases hrw with ⟨hρw', hvw_sph, hvw_min, hvw_sol, hvw_c2, hvw_pos, hvw_anti, hvw_d0, hvw_ode,
    hvw_ae⟩
  have hru := rescaled_minimizer_lam_one hp hρ hlam_u hu₀_sph hu₀_min hu₀_sol hu_c2 hu_pos hu_anti
    hu_d0 hu_ode hu_val
  rcases hru with ⟨hρu', hvu_sph, hvu_min, hvu_sol, hvu_c2, hvu_pos, hvu_anti, hvu_d0, hvu_ode,
    hvu_ae⟩
  have hm_w := morseOne_of_rescaled_minimizer hp hρw' hvw_sph hvw_min hvw_sol hvw_c2 hvw_pos
    hvw_anti hvw_d0 hvw_ode hvw_ae
  have hm_u := morseOne_of_rescaled_minimizer hp hρu' hvu_sph hvu_min hvu_sol hvu_c2 hvu_pos
    hvu_anti hvu_d0 hvu_ode hvu_ae
  have hv_rad_eq := radialGround_unique_of_morseOne (Nat.succ_pos n) hp2 hvu_c2 hvu_pos hvu_anti
    hvu_d0 hvu_ode hm_u hvw_c2 hvw_pos hvw_anti hvw_d0 hvw_ode hm_w
  let vu : H₀¹(⊤Ω[n + 1]) := lam_u ^ (-(1 / (p - 2))) •
    W1p0.dilateUniv (N := n + 1) (√lam_u)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hlam_u)) u₀
  let vw : H₀¹(⊤Ω[n + 1]) := lam_w ^ (-(1 / (p - 2))) •
    W1p0.dilateUniv (N := n + 1) (√lam_w)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hlam_w)) w
  have hnorm_eq : ‖W1p.value (vu : H¹(⊤Ω[n + 1]))‖ = ‖W1p.value (vw : H¹(⊤Ω[n + 1]))‖ := by
    have hae : (W1p.value (vu : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume]
        (W1p.value (vw : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) := by
      filter_upwards [hvu_ae, hvw_ae] with x h1 h2
      rw [h1, h2]; exact hv_rad_eq ‖x‖ (norm_nonneg x)
    exact congrArg norm (Lp.ext (restrict_top_ae_eq_orb hae))
  have hvu_norm : ‖W1p.value (vu : H¹(⊤Ω[n + 1]))‖ =
      lam_u ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2)) * ρ := mem_massSphere_iff.mp hvu_sph
  have hvw_norm : ‖W1p.value (vw : H¹(⊤Ω[n + 1]))‖ =
      lam_w ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2)) * ρ := mem_massSphere_iff.mp hvw_sph
  have hρ'_eq : lam_u ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2)) * ρ =
      lam_w ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2)) * ρ :=
    hvu_norm.symm.trans (hnorm_eq.trans hvw_norm)
  have hexp_ne : (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2)) ≠ 0 := by
    have h4 := hp.four_sub_dim_mul_sub_two_pos
    have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2
    have hlt : ((n + 1 : ℕ) : ℝ) / 4 < 1 / (p - 2) := by
      rw [div_lt_div_iff₀ (by norm_num) hp2_pos]; linarith
    linarith
  have hlam_eq : lam_u = lam_w := by
    have hpow : lam_u ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2)) =
        lam_w ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2)) :=
      mul_right_cancel₀ hρ.ne' hρ'_eq
    calc lam_u = lam_u ^ (1 : ℝ) := (Real.rpow_one lam_u).symm
      _ = (lam_u ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2))) ^
            (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2))⁻¹ := by
          rw [← Real.rpow_mul hlam_u.le, mul_inv_cancel₀ hexp_ne]
      _ = (lam_w ^ (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2))) ^
            (((n + 1 : ℕ) : ℝ) / 4 - 1 / (p - 2))⁻¹ := by rw [hpow]
      _ = lam_w := by rw [← Real.rpow_mul hlam_w.le, mul_inv_cancel₀ hexp_ne, Real.rpow_one]
  have hu_rad_eq : ∀ r : ℝ, 0 ≤ r → u_rad r = w_rad r := fun r hr ↦ by
    have hsr : 0 ≤ √lam_w * r := mul_nonneg (Real.sqrt_nonneg _) hr
    have hEq := hv_rad_eq (√lam_w * r) hsr
    rw [hlam_eq] at hEq
    have hinv : (√lam_w)⁻¹ * (√lam_w * r) = r := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hlam_w).ne', one_mul]
    rw [hinv] at hEq
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hlam_w _).ne' hEq
  refine W1p0.ext_value (Lp.ext (restrict_top_ae_eq_orb ?_))
  filter_upwards [hu_val, hw_val] with x h1 h2
  rw [h1, h2, hu_rad_eq ‖x‖ (norm_nonneg x)]

/-- **Existence of a centered positive radial minimizer and full orbital uniqueness**:
for every mass-subcritical pair $(N, p)$ and mass $\rho > 0$, there exists a centered positive
strictly-decreasing $C^2$ radial minimizer $(w, w_{\mathrm{rad}}, \lambda_\infty)$ on
$S_\rho(\mathbb{R}^N)$ such that every minimizer $u \in S_\rho(\mathbb{R}^N)$ satisfies
$u = \pm \tau_y w$ for some $y \in \mathbb{R}^N$. -/
theorem exists_centered_radial_minimizer_and_orbital_uniqueness {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ) (lam_inf : ℝ),
      w ∈ massSphere ⊤Ω[N] ρ ∧
      IsAutonomousLimitSol p lam_inf w ∧ 0 < lam_inf ∧
      autonomousEnergy ⊤Ω[N] p w = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
      (∀ u ∈ massSphere ⊤Ω[N] ρ, autonomousEnergy ⊤Ω[N] p u = autonomousEnergy ⊤Ω[N] p w →
        ∃ y : ℝ^[N], u = W1p0.translateUniv y w ∨ u = -W1p0.translateUniv y w) ∧
      ContDiff ℝ 2 w_rad ∧
      ContDiff ℝ 2 (fun x : ℝ^[N] ↦ w_rad ‖x‖) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      deriv w_rad 0 = 0 ∧
      (∀ r : ℝ, 0 < r →
        -(deriv (deriv w_rad) r) - ((N : ℝ) - 1) / r * deriv w_rad r + lam_inf * w_rad r =
          (w_rad r) ^ (p - 1)) ∧
      ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      ((W1p.gradient (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        ∇ (fun x : ℝ^[N] ↦ w_rad ‖x‖)) := by
  have hmin0 := exists_massSphere_minimizer hp hρ
  rcases hmin0 with ⟨w_init, hw_init_sph, hw_init_min⟩
  have hcw := exists_centered_pos_radial_of_minimizer hp hρ hw_init_sph hw_init_min
  rcases hcw with ⟨_, w, w_rad, lam_inf, _, hw_sph, hw_min, hw_sol, hlam_inf, hw_c2, hw_vec_c2,
    hw_pos, hw_anti, hw_d0, hw_ode, hw_val, hw_grad⟩
  refine ⟨w, w_rad, lam_inf, hw_sph, hw_sol, hlam_inf, hw_min, ?_, hw_c2, hw_vec_c2, hw_pos,
    hw_anti, hw_d0, hw_ode, hw_val, hw_grad⟩
  intro u hu_sph hu_eq_E
  have hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) := hu_eq_E.trans hw_min
  have hcu := exists_centered_pos_radial_of_minimizer hp hρ hu_sph hu_min
  rcases hcu with ⟨y, u₀, u_rad, lam_u, hu₀_def, hu₀_sph, hu₀_min, hu₀_sol, hlam_u, hu_c2, _,
    hu_pos, hu_anti, hu_d0, hu_ode, hu_val, _⟩
  cases N with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 (isMassSubcritical_iff.mp hp).1)
  | succ n =>
    have hu₀_eq_w := centered_radial_eq_of_minimizers hp hρ hlam_u hlam_inf hu₀_sph hu₀_min hu₀_sol
      hu_c2 hu_pos hu_anti hu_d0 hu_ode hu_val hw_sph hw_min hw_sol hw_c2 hw_pos hw_anti hw_d0
      hw_ode hw_val
    rcases hu₀_def with hdef | hdef
    · exact ⟨y, Or.inl (untranslate_eq_of_translate_neg (hdef.symm.trans hu₀_eq_w))⟩
    · have hneg : -u = W1p0.translateUniv y w :=
        untranslate_eq_of_translate_neg (hdef.symm.trans hu₀_eq_w)
      exact ⟨y, Or.inr (by simpa using congrArg Neg.neg hneg)⟩

end OrbitalUniqueness

end TauCeti
