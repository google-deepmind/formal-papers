module

public import PaperLib.Analysis.Asymptotics.KaramataInverse

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Karamata Uniform Integral Extraction Theorem

This module proves the Karamata Uniform Integral Extraction Theorem (both for sequences of kernels
$g_N$ under uniform power-moment ratio bounds and for fixed kernels $g$ in the classical Karamata
1962 form) for slowly and regularly varying functions at $0^+$ and $+\infty$, together with a
sharpness counterexample showing that the uniform moment-ratio bound cannot be weakened to
pointwise finiteness in $N$.

## Main declarations

- `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_integral_mul_seq`,
  `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_integral_mul_seq_of_cutoff`,
  `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_integral_mul`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_integral_mul_seq`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_integral_mul_seq_of_cutoff`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_integral_mul`:
  uniform and classical Karamata integral extraction theorems for slowly varying functions at
  $0^+$ and $+\infty$.
- `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_integral_mul_seq`,
  `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_integral_mul_seq_of_cutoff`,
  `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_integral_mul`,
  `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_integral_mul_of_nonneg`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_integral_mul_seq`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_integral_mul_seq_of_cutoff`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_integral_mul`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_integral_mul_of_nonpos`:
  regularly varying integral extraction theorems at $0^+$ and $+\infty$.
- `Asymptotics.exists_not_isEquivalent_integral_mul_seq_without_uniform_bound`:
  sharpness counterexample demonstrating that pointwise finiteness of power moments in $N$ does
  not suffice without a uniform moment-ratio bound.

## Source correspondence

- Karamata (1962), *Some theorems concerning slowly varying functions*, Tech. Summary Report 369,
  Mathematics Research Center, Theorem 3; Bingham, Goldie, and Teugels (1987), *Regular
  Variation*, Cambridge University Press, Chapter 1.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Private Filter Engines for Uniform Integral Extraction -/

private lemma integrableOn_Ioi_of_moment_bounds {g : ℝ → ℝ} {a η₁ η₂ : ℝ}
    (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hlow : IntegrableOn (fun t ↦ t ^ (-η₁) * g t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ η₂ * g t) (Ioi a) volume) :
    IntegrableOn g (Ioi 0) volume := by
  have h1 : IntegrableOn g (Ioc 0 a) volume := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 a)) := by
      refine (((measurable_id.pow_const η₁).aestronglyMeasurable).mul
        hlow.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [Pi.mul_apply, id_eq]
      rw [← mul_assoc, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, one_mul]
    refine (hlow.norm.const_mul (a ^ η₁)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht.1 (-η₁)), Real.norm_eq_abs]
    have hle : 1 ≤ a ^ η₁ * t ^ (-η₁) := by
      rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos ht.1 η₁)).mpr
        (Real.rpow_le_rpow ht.1.le ht.2 hη₁.le)
    calc |g t| = 1 * |g t| := (one_mul _).symm
      _ ≤ (a ^ η₁ * t ^ (-η₁)) * |g t| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = a ^ η₁ * (t ^ (-η₁) * |g t|) := by ring
  have h2 : IntegrableOn g (Ioi a) volume := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioi a)) := by
      refine (((measurable_id.pow_const (-η₂)).aestronglyMeasurable).mul
        hhigh.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [Pi.mul_apply, id_eq]
      rw [← mul_assoc, ← Real.rpow_add (ha.trans ht), neg_add_cancel, Real.rpow_zero, one_mul]
    refine (hhigh.norm.const_mul (a ^ (-η₂))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ha.trans ht
    rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht0 η₂), Real.norm_eq_abs]
    have hle : 1 ≤ a ^ (-η₂) * t ^ η₂ := by
      rw [Real.rpow_neg ha.le, inv_mul_eq_div]
      exact (one_le_div (Real.rpow_pos_of_pos ha η₂)).mpr
        (Real.rpow_le_rpow ha.le ht.le hη₂.le)
    calc |g t| = 1 * |g t| := (one_mul _).symm
      _ ≤ (a ^ (-η₂) * t ^ η₂) * |g t| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = a ^ (-η₂) * (t ^ η₂ * |g t|) := by ring
  have hunion : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
  rw [hunion]
  exact h1.union h2

private lemma ratio_upper_region_bound {L : ℝ → ℝ} {x₀ x t M δ η₂ : ℝ}
    (hx₀ : 0 < x₀) (hx : x ∈ Ioc 0 x₀) (ht : 0 < t)
    (hLx : 0 < L x) (hLx₀ : 0 < L x₀) (hδ_le : δ ≤ η₂ / 2) (hM : 0 ≤ M)
    (hpot : L x₀ / L x ≤ 2 * (x₀ / x) ^ δ)
    (hLxt : |L (x * t)| ≤ M * (x * t) ^ (η₂ / 2)) :
    |L (x * t)| / L x ≤ (2 * M * x₀ ^ (η₂ / 2) / L x₀) * t ^ (η₂ / 2) := by
  have hinv_Lx : (L x)⁻¹ ≤ (2 / L x₀) * (x₀ / x) ^ δ := by
    rw [inv_eq_one_div, div_le_iff₀ hLx]
    have h1 := (div_le_iff₀ hLx).mp hpot
    have h2 := (div_le_div_iff_of_pos_right hLx₀).mpr h1
    linarith [div_self hLx₀.ne',
      show 2 * (x₀ / x) ^ δ * L x / L x₀ = 2 / L x₀ * (x₀ / x) ^ δ * L x by ring]
  have hpow : (x * t) ^ (η₂ / 2) * (x₀ / x) ^ δ ≤ x₀ ^ (η₂ / 2) * t ^ (η₂ / 2) := by
    rw [Real.mul_rpow hx.1.le ht.le, Real.div_rpow hx₀.le hx.1.le, div_eq_mul_inv (x₀ ^ δ),
      show (x ^ δ)⁻¹ = x ^ (-δ) from (Real.rpow_neg hx.1.le δ).symm]
    have hx_comb : x ^ (η₂ / 2) * x ^ (-δ) ≤ x₀ ^ (η₂ / 2 - δ) := by
      rw [← Real.rpow_add hx.1, ← sub_eq_add_neg]
      exact Real.rpow_le_rpow hx.1.le hx.2 (sub_nonneg.mpr hδ_le)
    have hx₀_eq : x₀ ^ δ * x₀ ^ (η₂ / 2 - δ) = x₀ ^ (η₂ / 2) := by
      rw [← Real.rpow_add hx₀, add_sub_cancel]
    calc x ^ (η₂ / 2) * t ^ (η₂ / 2) * (x₀ ^ δ * x ^ (-δ))
        = x₀ ^ δ * (x ^ (η₂ / 2) * x ^ (-δ)) * t ^ (η₂ / 2) := by ring
      _ ≤ x₀ ^ δ * x₀ ^ (η₂ / 2 - δ) * t ^ (η₂ / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx_comb (Real.rpow_nonneg hx₀.le δ))
            (Real.rpow_nonneg ht.le _)
      _ = x₀ ^ (η₂ / 2) * t ^ (η₂ / 2) := by rw [hx₀_eq]
  calc |L (x * t)| / L x = |L (x * t)| * (L x)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (M * (x * t) ^ (η₂ / 2)) * ((2 / L x₀) * (x₀ / x) ^ δ) :=
        mul_le_mul hLxt hinv_Lx (inv_nonneg.mpr hLx.le)
          (mul_nonneg hM (Real.rpow_nonneg (mul_pos hx.1 ht).le _))
    _ = (2 * M / L x₀) * ((x * t) ^ (η₂ / 2) * (x₀ / x) ^ δ) := by ring
    _ ≤ (2 * M / L x₀) * (x₀ ^ (η₂ / 2) * t ^ (η₂ / 2)) :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg (by linarith) hLx₀.le)
    _ = (2 * M * x₀ ^ (η₂ / 2) / L x₀) * t ^ (η₂ / 2) := by ring

private lemma integrableOn_mul_atZero_of_bounds {L g : ℝ → ℝ} {x₀ x a η₁ η₂ M : ℝ}
    (hmeas : Measurable L) (hx₀ : 0 < x₀) (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hx : x ∈ Ioc 0 x₀) (hx_le : x ≤ x₀ / max a 1) (hM : 0 ≤ M)
    (hg_nonneg : ∀ t > 0, 0 ≤ g t)
    (hlow : IntegrableOn (fun t ↦ t ^ (-η₁) * g t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ η₂ * g t) (Ioi a) volume)
    (hpos : ∀ u ∈ Ioc 0 x₀, 0 < L u)
    (hpot : ∀ u ∈ Ioc 0 x₀, ∀ v ∈ Ioc 0 x₀,
      L v / L u ≤ 2 * max ((v / u) ^ min (η₁ / 4) (η₂ / 4))
        ((v / u) ^ (-min (η₁ / 4) (η₂ / 4))))
    (hup : ∀ t > 0, x₀ ≤ x * t → g t = 0 ∨ |L (x * t)| ≤ M * (x * t) ^ (η₂ / 2)) :
    IntegrableOn (fun t ↦ L (x * t) * g t) (Ioi 0) volume := by
  let δ : ℝ := min (η₁ / 4) (η₂ / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hLx : 0 < L x := hpos x hx
  have hLx₀ : 0 < L x₀ := hpos x₀ ⟨hx₀, le_rfl⟩
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    integrableOn_Ioi_of_moment_bounds ha hη₁ hη₂ hlow hhigh
  have h1 : IntegrableOn (fun t ↦ L (x * t) * g t) (Ioc 0 a) volume := by
    let K₁ : ℝ := 2 * L x * max 1 (a ^ (δ + η₁))
    refine (hlow.const_mul K₁).mono'
      (((hmeas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mul
        (hg_int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hxt_le : x * t ≤ x₀ := by
      have hta : t ≤ max a 1 := ht.2.trans (le_max_left a 1)
      calc x * t ≤ (x₀ / max a 1) * max a 1 :=
            mul_le_mul hx_le hta ht.1.le (div_pos hx₀ (lt_of_lt_of_le ha (le_max_left a 1))).le
        _ = x₀ := div_mul_cancel₀ x₀ (lt_of_lt_of_le ha (le_max_left a 1)).ne'
    have hxt_mem : x * t ∈ Ioc 0 x₀ := ⟨mul_pos hx.1 ht.1, hxt_le⟩
    have hstep := hpot x hx (x * t) hxt_mem
    rw [mul_div_cancel_left₀ t hx.1.ne'] at hstep
    have hmax_le : max (t ^ δ) (t ^ (-δ)) ≤ max 1 (a ^ (δ + η₁)) * t ^ (-η₁) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · rw [max_rpow_eq_of_le_one ht.1 ht1 hδ]
        have hpow : t ^ (-δ) ≤ t ^ (-η₁) :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 ht1
            (by dsimp only [δ]; linarith [min_le_left (η₁ / 4) (η₂ / 4)])
        calc t ^ (-δ) ≤ 1 * t ^ (-η₁) := by linarith
          _ ≤ max 1 (a ^ (δ + η₁)) * t ^ (-η₁) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _)
      · rw [max_rpow_eq_of_one_le ht1.le hδ]
        have hpow : t ^ δ = t ^ (δ + η₁) * t ^ (-η₁) := by
          rw [← Real.rpow_add ht.1, add_neg_cancel_right]
        rw [hpow]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow ht.1.le ht.2 (by linarith)).trans (le_max_right _ _))
          (Real.rpow_nonneg ht.1.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos (x * t) hxt_mem),
      abs_of_nonneg (hg_nonneg t ht.1)]
    have hLxt_le : L (x * t) ≤ 2 * L x * (max 1 (a ^ (δ + η₁)) * t ^ (-η₁)) := by
      have h1' : L (x * t) / L x ≤ 2 * max (t ^ δ) (t ^ (-δ)) := hstep
      have h2' := (div_le_iff₀ hLx).mp h1'
      nlinarith [mul_le_mul_of_nonneg_left hmax_le (mul_pos two_pos hLx).le]
    calc L (x * t) * g t ≤ (2 * L x * (max 1 (a ^ (δ + η₁)) * t ^ (-η₁))) * g t :=
          mul_le_mul_of_nonneg_right hLxt_le (hg_nonneg t ht.1)
      _ = K₁ * (t ^ (-η₁) * g t) := by dsimp only [K₁]; ring
  have h2 : IntegrableOn (fun t ↦ L (x * t) * g t) (Ioi a) volume := by
    let K_up : ℝ := 2 * M * x₀ ^ (η₂ / 2) / L x₀
    have hK_nonneg : 0 ≤ K_up := by dsimp only [K_up]; positivity
    let K₂ : ℝ := L x * (2 + K_up) * max 1 (a ^ (-η₂ - δ))
    refine (hhigh.const_mul K₂).mono'
      (((hmeas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mul
        (hg_int.mono_set (Ioi_subset_Ioi ha.le)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ha.trans ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg t ht0)]
    have h_factor : ∀ p : ℝ, p ∈ Icc (-δ) (η₂ / 2) →
        t ^ p ≤ max 1 (a ^ (-η₂ - δ)) * t ^ η₂ := fun p hp ↦ by
      have hp_sub : p - η₂ ≤ 0 := by linarith [hp.2]
      have hsplit : t ^ p = t ^ (p - η₂) * t ^ η₂ := by
        rw [← Real.rpow_add ht0, sub_add_cancel]
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le η₂)
      rcases le_or_gt 1 t with ht1 | ht1
      · exact (Real.rpow_le_one_of_one_le_of_nonpos ht1 hp_sub).trans (le_max_left _ _)
      · have ha_lt1 : a < 1 := ht.trans ht1
        have h1 : t ^ (p - η₂) ≤ a ^ (p - η₂) :=
          Real.rpow_le_rpow_of_nonpos ha ht.le hp_sub
        have h2 : a ^ (p - η₂) ≤ a ^ (-η₂ - δ) :=
          Real.rpow_le_rpow_of_exponent_ge ha ha_lt1.le (by linarith [hp.1])
        exact (h1.trans h2).trans (le_max_right _ _)
    by_cases hgt0 : g t = 0
    · rw [hgt0, mul_zero, mul_zero, mul_zero]
    · rcases lt_or_ge (x * t) x₀ with hxt_lt | hxt_ge
      · have hxt_mem : x * t ∈ Ioc 0 x₀ := ⟨mul_pos hx.1 ht0, hxt_lt.le⟩
        rw [abs_of_pos (hpos (x * t) hxt_mem)]
        have hstep : L (x * t) / L x ≤ 2 * max (t ^ δ) (t ^ (-δ)) := by
          simpa only [mul_div_cancel_left₀ t hx.1.ne'] using hpot x hx (x * t) hxt_mem
        have hmax_le : max (t ^ δ) (t ^ (-δ)) ≤ max 1 (a ^ (-η₂ - δ)) * t ^ η₂ :=
          max_le
            (h_factor δ ⟨by linarith,
              by dsimp only [δ]; linarith [min_le_right (η₁ / 4) (η₂ / 4)]⟩)
            (h_factor (-δ) ⟨le_rfl, by linarith⟩)
        have hLxt : L (x * t) ≤ L x * (2 + K_up) * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂) := by
          have h1' := (div_le_iff₀ hLx).mp hstep
          calc L (x * t) ≤ 2 * max (t ^ δ) (t ^ (-δ)) * L x := h1'
            _ ≤ 2 * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂) * L x :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le two_pos.le) hLx.le
            _ = 2 * (L x * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂)) := by ring
            _ ≤ (2 + K_up) * (L x * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂)) :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (mul_nonneg hLx.le (mul_nonneg (zero_le_one.trans (le_max_left _ _))
                    (Real.rpow_nonneg ht0.le η₂)))
            _ = L x * (2 + K_up) * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂) := by ring
        calc L (x * t) * g t
            ≤ (L x * (2 + K_up) * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂)) * g t :=
              mul_le_mul_of_nonneg_right hLxt (hg_nonneg t ht0)
          _ = K₂ * (t ^ η₂ * g t) := by dsimp only [K₂]; ring
      · have hLxt_up := (hup t ht0 hxt_ge).resolve_left hgt0
        have hpot_x₀ : L x₀ / L x ≤ 2 * (x₀ / x) ^ δ := by
          have h := hpot x hx x₀ ⟨hx₀, le_rfl⟩
          rwa [max_rpow_eq_of_one_le ((one_le_div hx.1).mpr hx.2) hδ] at h
        have hrat : |L (x * t)| / L x ≤ K_up * t ^ (η₂ / 2) :=
          ratio_upper_region_bound hx₀ hx ht0 hLx hLx₀
            (by dsimp only [δ]; linarith [min_le_right (η₁ / 4) (η₂ / 4)]) hM hpot_x₀ hLxt_up
        have hpow_le := h_factor (η₂ / 2) ⟨by linarith, le_rfl⟩
        have hLxt : |L (x * t)| ≤ L x * (2 + K_up) * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂) := by
          have h1' := (div_le_iff₀ hLx).mp hrat
          calc |L (x * t)| ≤ K_up * t ^ (η₂ / 2) * L x := h1'
            _ ≤ K_up * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂) * L x :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nonneg) hLx.le
            _ = K_up * (L x * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂)) := by ring
            _ ≤ (2 + K_up) * (L x * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂)) :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (mul_nonneg hLx.le (mul_nonneg (zero_le_one.trans (le_max_left _ _))
                    (Real.rpow_nonneg ht0.le η₂)))
            _ = L x * (2 + K_up) * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂) := by ring
        calc |L (x * t)| * g t
            ≤ (L x * (2 + K_up) * (max 1 (a ^ (-η₂ - δ)) * t ^ η₂)) * g t :=
              mul_le_mul_of_nonneg_right hLxt (hg_nonneg t ht0)
          _ = K₂ * (t ^ η₂ * g t) := by dsimp only [K₂]; ring
  rw [(Ioc_union_Ioi_eq_Ioi ha.le).symm]
  exact h1.union h2

private lemma pointwise_upper_diff_bound {L g : ℝ → ℝ} {x₀ x S M δ η₁ η₂ : ℝ}
    (hx₀ : 0 < x₀) (hS_pos : 0 < S) (hS_1 : 1 < S) (hx : x ∈ Ioc 0 x₀) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδ_eq : δ = min (η₁ / 4) (η₂ / 4)) (hη₂ : 0 < η₂)
    (hpos : ∀ u ∈ Ioc 0 x₀, 0 < L u)
    (hpot : ∀ u ∈ Ioc 0 x₀, ∀ v ∈ Ioc 0 x₀,
      L v / L u ≤ 2 * max ((v / u) ^ δ) ((v / u) ^ (-δ)))
    (hup : ∀ t > 0, x₀ ≤ x * t → g t = 0 ∨ |L (x * t)| ≤ M * (x * t) ^ (η₂ / 2))
    (hgn : ∀ t > 0, 0 ≤ g t) {t : ℝ} (ht : t ∈ Ioi S) :
    let K_up : ℝ := 2 * M * x₀ ^ (η₂ / 2) / L x₀
    let β : ℝ := min (η₂ - δ) (η₂ / 2)
    ‖(L (x * t) - L x) * g t‖ ≤ ((3 + K_up) * L x * S ^ (-β)) * (t ^ η₂ * g t) := by
  intro K_up β
  have ht1 : 1 < t := hS_1.trans ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hLx : 0 < L x := hpos x hx
  have hLx₀ : 0 < L x₀ := hpos x₀ ⟨hx₀, le_rfl⟩
  have hK_up_nonneg : 0 ≤ K_up := div_nonneg (by positivity) hLx₀.le
  have hβ_pos : 0 < β :=
    lt_min (by subst hδ_eq; linarith [min_le_right (η₁ / 4) (η₂ / 4)]) (half_pos hη₂)
  by_cases hgt0 : g t = 0
  · rw [hgt0, mul_zero, norm_zero, mul_zero, mul_zero]
  · have hrat_le : |L (x * t)| / L x ≤ (2 + K_up) * t ^ (η₂ - β) := by
      rcases lt_or_ge (x * t) x₀ with hxt_lt | hxt_ge
      · have hxt_mem : x * t ∈ Ioc 0 x₀ := ⟨mul_pos hx.1 ht0, hxt_lt.le⟩
        rw [abs_of_pos (hpos (x * t) hxt_mem)]
        have hstep := hpot x hx (x * t) hxt_mem
        rw [mul_div_cancel_left₀ t hx.1.ne', max_rpow_eq_of_one_le ht1.le hδ] at hstep
        have hpow : t ^ δ ≤ t ^ (η₂ - β) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le
            (by dsimp only [β]; linarith [min_le_left (η₂ - δ) (η₂ / 2)])
        calc L (x * t) / L x ≤ 2 * t ^ δ := hstep
          _ ≤ (2 + K_up) * t ^ (η₂ - β) :=
              mul_le_mul (by linarith) hpow (Real.rpow_nonneg ht0.le _) (by positivity)
      · have hLxt_up := (hup t ht0 hxt_ge).resolve_left hgt0
        have hpot_x₀ : L x₀ / L x ≤ 2 * (x₀ / x) ^ δ := by
          have h := hpot x hx x₀ ⟨hx₀, le_rfl⟩
          rwa [max_rpow_eq_of_one_le ((one_le_div hx.1).mpr hx.2) hδ] at h
        have hrat : |L (x * t)| / L x ≤ K_up * t ^ (η₂ / 2) :=
          ratio_upper_region_bound hx₀ hx ht0 hLx hLx₀
            (by subst hδ_eq; linarith [min_le_right (η₁ / 4) (η₂ / 4)]) hM hpot_x₀ hLxt_up
        have hpow : t ^ (η₂ / 2) ≤ t ^ (η₂ - β) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le
            (by dsimp only [β]; linarith [min_le_right (η₂ - δ) (η₂ / 2)])
        calc |L (x * t)| / L x ≤ K_up * t ^ (η₂ / 2) := hrat
          _ ≤ (2 + K_up) * t ^ (η₂ - β) :=
              mul_le_mul (by linarith) hpow (Real.rpow_nonneg ht0.le _) (by positivity)
    have hone_le : 1 ≤ t ^ (η₂ - β) :=
      Real.one_le_rpow ht1.le (by dsimp only [β]; linarith [min_le_right (η₂ - δ) (η₂ / 2)])
    have habs : |L (x * t) - L x| ≤ (3 + K_up) * L x * t ^ (η₂ - β) := by
      have h1' := (div_le_iff₀ hLx).mp hrat_le
      have htri : |L (x * t) - L x| ≤ |L (x * t)| + L x := by
        simpa [abs_of_pos hLx] using abs_sub (L (x * t)) (L x)
      nlinarith
    have hpow_S : t ^ (η₂ - β) ≤ S ^ (-β) * t ^ η₂ := by
      have hsplit : t ^ (η₂ - β) = t ^ (-β) * t ^ η₂ := by rw [← Real.rpow_add ht0]; ring_nf
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hS_pos ht.le (neg_nonpos.mpr hβ_pos.le))
        (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgn t ht0)]
    calc |L (x * t) - L x| * g t
        ≤ ((3 + K_up) * L x * (S ^ (-β) * t ^ η₂)) * g t :=
          mul_le_mul_of_nonneg_right
            (habs.trans (mul_le_mul_of_nonneg_left hpow_S (by positivity))) (hgn t ht0)
      _ = ((3 + K_up) * L x * S ^ (-β)) * (t ^ η₂ * g t) := by ring

private lemma isEquivalent_integral_mul_atZero_of_filter {ι : Type*} {l : Filter ι}
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L) (hmeas : Measurable L)
    {x : ι → ℝ} (hx : Tendsto x l (𝓝[>] (0 : ℝ)))
    {g : ι → ℝ → ℝ} (hg_nonneg : ∀ᶠ i in l, ∀ t > 0, 0 ≤ g i t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ (-η₁) * g i t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g i t ≤ C * ∫ t in Ioi 0, g i t)
    (hmom_high : ∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ η₂ * g i t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g i t ≤ C * ∫ t in Ioi 0, g i t)
    (h_upper : ∀ x₁ > 0, ∃ M ≥ 0, ∀ᶠ i in l, ∀ t > 0,
      x₁ ≤ x i * t → g i t = 0 ∨ |L (x i * t)| ≤ M * (x i * t) ^ (η₂ / 2)) :
    (∀ᶠ i in l, IntegrableOn (fun t ↦ L (x i * t) * g i t) (Ioi 0) volume) ∧
      ((fun i ↦ ∫ t in Ioi 0, L (x i * t) * g i t) ~[l]
        (fun i ↦ L (x i) * ∫ t in Ioi 0, g i t)) := by
  let δ : ℝ := min (η₁ / 4) (η₂ / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨x₀, hx₀, hpos, hpot⟩ := hL.exists_potter_bound hmeas one_lt_two hδ
  obtain ⟨M, hM, hup_ev⟩ := h_upper x₀ hx₀
  have hx_mem : ∀ᶠ i in l, x i ∈ Ioc 0 x₀ ∧ x i ≤ x₀ / max a 1 := by
    filter_upwards [hx.eventually (Ioo_mem_nhdsGT
      (lt_min hx₀ (div_pos hx₀ (lt_of_lt_of_le ha (le_max_left a 1)))))] with i hi
    exact ⟨⟨hi.1, hi.2.le.trans (min_le_left _ _)⟩, hi.2.le.trans (min_le_right _ _)⟩
  have hint_ev : ∀ᶠ i in l, IntegrableOn (fun t ↦ L (x i * t) * g i t) (Ioi 0) volume := by
    filter_upwards [hx_mem, hg_nonneg, hmom_low, hmom_high, hup_ev] with i hxi hgn hml hmh hup
    exact integrableOn_mul_atZero_of_bounds hmeas hx₀ ha hη₁ hη₂ hxi.1 hxi.2 hM hgn
      hml.1 hmh.1 hpos hpot hup
  refine ⟨hint_ev, ?_⟩
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  let C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  have hη₁_sub : 0 < η₁ - δ := by dsimp only [δ]; linarith [min_le_left (η₁ / 4) (η₂ / 4)]
  have hr_lim : Tendsto (fun r : ℝ ↦ 3 * C' * r ^ (η₁ - δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r ^ (η₁ - δ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hη₁_sub.ne'] using
        (Real.continuousAt_rpow_const 0 (η₁ - δ) (Or.inr hη₁_sub.le)).tendsto
    simpa only [mul_zero] using (h0.mono_left nhdsWithin_le_nhds).const_mul (3 * C')
  obtain ⟨r, hr_lt, hr_small⟩ :=
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min ha zero_lt_one))).and
      (hr_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)))).exists
  have hr_pos : 0 < r := hr_lt.1
  have hr_a : r < a := hr_lt.2.trans_le (min_le_left a 1)
  have hr_1 : r < 1 := hr_lt.2.trans_le (min_le_right a 1)
  let K_up : ℝ := 2 * M * x₀ ^ (η₂ / 2) / L x₀
  have hK_up_nonneg : 0 ≤ K_up := div_nonneg (by positivity) (hpos x₀ ⟨hx₀, le_rfl⟩).le
  have hS_exp : 0 < min (η₂ - δ) (η₂ / 2) :=
    lt_min (by dsimp only [δ]; linarith [min_le_right (η₁ / 4) (η₂ / 4)]) (half_pos hη₂)
  have hS_lim : Tendsto (fun S : ℝ ↦ (3 + K_up) * C' * S ^ (-min (η₂ - δ) (η₂ / 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hS_exp).const_mul ((3 + K_up) * C')
  obtain ⟨S, hS_gt, hS_small⟩ :=
    ((eventually_gt_atTop (max a 1)).and
      (hS_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)))).exists
  have hS_a : a < S := (le_max_left a 1).trans_lt hS_gt
  have hS_1 : 1 < S := (le_max_right a 1).trans_lt hS_gt
  have hS_pos : 0 < S := zero_lt_one.trans hS_1
  have h_uct := Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div hmeas hr_pos (b := S)) (ε / 3) (by linarith)
  filter_upwards [hx_mem, hx.eventually h_uct, hg_nonneg, hmom_low, hmom_high, hup_ev, hint_ev]
    with i hxi huct hgn hml hmh hup hint_Lg
  have hLx : 0 < L (x i) := hpos (x i) hxi.1
  have hg_int : IntegrableOn (g i) (Ioi 0) volume :=
    integrableOn_Ioi_of_moment_bounds ha hη₁ hη₂ hml.1 hmh.1
  have hIg_nonneg : 0 ≤ ∫ t in Ioi 0, g i t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hgn t ht
  have hC_low : ∫ t in Ioc 0 a, t ^ (-η₁) * g i t ≤ C' * ∫ t in Ioi 0, g i t :=
    hml.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (by dsimp only [C']; linarith)) hIg_nonneg)
  have hC_high : ∫ t in Ioi a, t ^ η₂ * g i t ≤ C' * ∫ t in Ioi 0, g i t :=
    hmh.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (by dsimp only [C']; linarith)) hIg_nonneg)
  let diff : ℝ → ℝ := fun t ↦ (L (x i * t) - L (x i)) * g i t
  have hdiff_int : IntegrableOn diff (Ioi 0) volume :=
    (hint_Lg.sub (hg_int.const_mul (L (x i)))).congr_fun
      (fun t _ ↦ by dsimp only [diff, Pi.sub_apply]; ring) measurableSet_Ioi
  have hsub_eq : (∫ t in Ioi 0, L (x i * t) * g i t) - L (x i) * ∫ t in Ioi 0, g i t =
      ∫ t in Ioi 0, diff t := by
    rw [← MeasureTheory.integral_const_mul (L (x i)),
      ← integral_sub hint_Lg (hg_int.const_mul (L (x i)))]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [diff]; ring
  have hnorm_split : ∫ t in Ioi 0, ‖diff t‖ =
      (∫ t in Ioc 0 r, ‖diff t‖) + (∫ t in Ioc r S, ‖diff t‖) + ∫ t in Ioi S, ‖diff t‖ := by
    have hu1 : Ioc (0 : ℝ) S = Ioc 0 r ∪ Ioc r S :=
      (Ioc_union_Ioc_eq_Ioc hr_pos.le (hr_1.trans hS_1).le).symm
    have hu2 : Ioi (0 : ℝ) = Ioc 0 S ∪ Ioi S := (Ioc_union_Ioi_eq_Ioi hS_pos.le).symm
    have hd1 : Disjoint (Ioc 0 r) (Ioc r S) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hd2 : Disjoint (Ioc 0 S) (Ioi S) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [hu2, setIntegral_union hd2 measurableSet_Ioi
      (hdiff_int.mono_set Ioc_subset_Ioi_self).norm
      (hdiff_int.mono_set (Ioi_subset_Ioi hS_pos.le)).norm,
      hu1, setIntegral_union hd1 measurableSet_Ioc
      (hdiff_int.mono_set Ioc_subset_Ioi_self).norm
      (hdiff_int.mono_set fun _ (ht : _ ∈ Ioc r S) ↦ hr_pos.trans ht.1).norm]
  have hbound_low : ∫ t in Ioc 0 r, ‖diff t‖ ≤
      (ε / 3) * (L (x i) * ∫ t in Ioi 0, g i t) := by
    have hpt : ∀ t ∈ Ioc 0 r, ‖diff t‖ ≤
        (3 * L (x i) * r ^ (η₁ - δ)) * (t ^ (-η₁) * g i t) := fun t ht ↦ by
      have hxt_mem : x i * t ∈ Ioc 0 x₀ :=
        ⟨mul_pos hxi.1.1 ht.1,
         (mul_le_mul_of_nonneg_left (ht.2.trans hr_1.le) hxi.1.1.le).trans
           (by simpa using hxi.1.2)⟩
      have hstep := hpot (x i) hxi.1 (x i * t) hxt_mem
      rw [mul_div_cancel_left₀ t hxi.1.1.ne',
        max_rpow_eq_of_le_one ht.1 (ht.2.trans hr_1.le) hδ] at hstep
      have hLxt_le : L (x i * t) ≤ 2 * L (x i) * t ^ (-δ) := by
        have h1' := (div_le_iff₀ hLx).mp hstep; linarith
      have ht_one : 1 ≤ t ^ (-δ) := by
        rw [Real.rpow_neg ht.1.le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos ht.1 δ) |>.mpr
          (Real.rpow_le_one ht.1.le (ht.2.trans hr_1.le) hδ.le)
      have habs : |L (x i * t) - L (x i)| ≤ 3 * L (x i) * t ^ (-δ) := by
        have hpos_xt : 0 < L (x i * t) := hpos (x i * t) hxt_mem
        rw [abs_le]; constructor <;> nlinarith
      have hpow : t ^ (-δ) ≤ r ^ (η₁ - δ) * t ^ (-η₁) := by
        have hsplit : t ^ (-δ) = t ^ (η₁ - δ) * t ^ (-η₁) := by
          rw [← Real.rpow_add ht.1]; ring_nf
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow ht.1.le ht.2 hη₁_sub.le) (Real.rpow_nonneg ht.1.le _)
      dsimp only [diff]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgn t ht.1)]
      calc |L (x i * t) - L (x i)| * g i t
          ≤ (3 * L (x i) * (r ^ (η₁ - δ) * t ^ (-η₁))) * g i t :=
            mul_le_mul_of_nonneg_right
              (habs.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (hgn t ht.1)
        _ = (3 * L (x i) * r ^ (η₁ - δ)) * (t ^ (-η₁) * g i t) := by ring
    have hmono := setIntegral_mono_on (hdiff_int.mono_set Ioc_subset_Ioi_self).norm
      ((hml.1.mono_set (Ioc_subset_Ioc_right hr_a.le)).const_mul (3 * L (x i) * r ^ (η₁ - δ)))
      measurableSet_Ioc hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hsub_a : ∫ t in Ioc 0 r, t ^ (-η₁) * g i t ≤ ∫ t in Ioc 0 a, t ^ (-η₁) * g i t :=
      setIntegral_mono_set hml.1
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (hgn t ht.1))
        (Eventually.of_forall (Ioc_subset_Ioc_right hr_a.le))
    calc ∫ t in Ioc 0 r, ‖diff t‖
        ≤ (3 * L (x i) * r ^ (η₁ - δ)) * (C' * ∫ t in Ioi 0, g i t) :=
          hmono.trans ((mul_le_mul_of_nonneg_left hsub_a (by positivity)).trans
            (mul_le_mul_of_nonneg_left hC_low (by positivity)))
      _ = (3 * C' * r ^ (η₁ - δ)) * (L (x i) * ∫ t in Ioi 0, g i t) := by ring
      _ ≤ (ε / 3) * (L (x i) * ∫ t in Ioi 0, g i t) :=
          mul_le_mul_of_nonneg_right (mem_Iio.mp hr_small).le (mul_nonneg hLx.le hIg_nonneg)
  have hbound_mid : ∫ t in Ioc r S, ‖diff t‖ ≤
      (ε / 3) * (L (x i) * ∫ t in Ioi 0, g i t) := by
    have hpt : ∀ t ∈ Ioc r S, ‖diff t‖ ≤ (ε / 3 * L (x i)) * g i t := fun t ht ↦ by
      have ht0 : 0 < t := hr_pos.trans ht.1
      have hd := huct t ⟨ht.1.le, ht.2⟩
      rw [Real.dist_eq, abs_sub_comm, mul_comm t (x i), div_sub_one hLx.ne',
        abs_div, abs_of_pos hLx] at hd
      dsimp only [diff]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgn t ht0)]
      exact mul_le_mul_of_nonneg_right (((div_lt_iff₀ hLx).mp hd).le) (hgn t ht0)
    have hmono := setIntegral_mono_on
      (hdiff_int.mono_set fun _ (ht : _ ∈ Ioc r S) ↦ hr_pos.trans ht.1).norm
      ((hg_int.mono_set fun _ (ht : _ ∈ Ioc r S) ↦ hr_pos.trans ht.1).const_mul (ε / 3 * L (x i)))
      measurableSet_Ioc hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hsub_0 : ∫ t in Ioc r S, g i t ≤ ∫ t in Ioi 0, g i t :=
      setIntegral_mono_set hg_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hgn t ht)
        (Eventually.of_forall fun t ht ↦ hr_pos.trans ht.1)
    calc ∫ t in Ioc r S, ‖diff t‖
        ≤ (ε / 3 * L (x i)) * ∫ t in Ioi 0, g i t :=
          hmono.trans (mul_le_mul_of_nonneg_left hsub_0 (by positivity))
      _ = (ε / 3) * (L (x i) * ∫ t in Ioi 0, g i t) := by ring
  have hbound_high : ∫ t in Ioi S, ‖diff t‖ ≤
      (ε / 3) * (L (x i) * ∫ t in Ioi 0, g i t) := by
    let β : ℝ := min (η₂ - δ) (η₂ / 2)
    have hpt : ∀ t ∈ Ioi S, ‖diff t‖ ≤
        ((3 + K_up) * L (x i) * S ^ (-β)) * (t ^ η₂ * g i t) := fun t ht ↦
      pointwise_upper_diff_bound hx₀ hS_pos hS_1 hxi.1 hM hδ rfl hη₂ hpos hpot hup hgn ht
    have hmono := setIntegral_mono_on (hdiff_int.mono_set (Ioi_subset_Ioi hS_pos.le)).norm
      ((hmh.1.mono_set (Ioi_subset_Ioi hS_a.le)).const_mul
        ((3 + K_up) * L (x i) * S ^ (-β))) measurableSet_Ioi hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hsub_a : ∫ t in Ioi S, t ^ η₂ * g i t ≤ ∫ t in Ioi a, t ^ η₂ * g i t :=
      setIntegral_mono_set hmh.1
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (ha.trans ht).le _) (hgn t (ha.trans ht)))
        (Eventually.of_forall (Ioi_subset_Ioi hS_a.le))
    calc ∫ t in Ioi S, ‖diff t‖
        ≤ ((3 + K_up) * L (x i) * S ^ (-β)) * (C' * ∫ t in Ioi 0, g i t) :=
          hmono.trans ((mul_le_mul_of_nonneg_left hsub_a (by positivity)).trans
            (mul_le_mul_of_nonneg_left hC_high (by positivity)))
      _ = ((3 + K_up) * C' * S ^ (-β)) * (L (x i) * ∫ t in Ioi 0, g i t) := by ring
      _ ≤ (ε / 3) * (L (x i) * ∫ t in Ioi 0, g i t) :=
          mul_le_mul_of_nonneg_right (mem_Iio.mp hS_small).le (mul_nonneg hLx.le hIg_nonneg)
  dsimp only [Pi.sub_apply]
  rw [hsub_eq, Real.norm_eq_abs (L (x i) * _), abs_of_nonneg (mul_nonneg hLx.le hIg_nonneg)]
  calc ‖∫ t in Ioi 0, diff t‖
      ≤ ∫ t in Ioi 0, ‖diff t‖ := norm_integral_le_integral_norm _
    _ = (∫ t in Ioc 0 r, ‖diff t‖) + (∫ t in Ioc r S, ‖diff t‖) + ∫ t in Ioi S, ‖diff t‖ :=
        hnorm_split
    _ ≤ ε * (L (x i) * ∫ t in Ioi 0, g i t) := by linarith

private lemma integrableOn_and_integral_inv_image {h : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hpos : ∀ x ∈ s, 0 < x) :
    (IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹ * h x⁻¹) s volume ↔
      IntegrableOn h ((Inv.inv : ℝ → ℝ) '' s) volume) ∧
    ∫ x in s, (x ^ 2)⁻¹ * h x⁻¹ = ∫ u in (Inv.inv : ℝ → ℝ) '' s, h u := by
  have hd : ∀ x ∈ s, HasDerivWithinAt (Inv.inv : ℝ → ℝ) (-(x ^ 2)⁻¹) s x :=
    fun x hx ↦ (hasDerivAt_inv (hpos x hx).ne').hasDerivWithinAt
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd inv_injective.injOn (g := h)
  have h2 := integral_image_eq_integral_abs_deriv_smul hs hd inv_injective.injOn (g := h)
  have hc : EqOn (fun x : ℝ ↦ (x ^ 2)⁻¹ * h x⁻¹) (fun x : ℝ ↦ |-(x ^ 2)⁻¹| • h x⁻¹) s :=
    fun x hx ↦ by
      simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos (hpos x hx))]
  exact ⟨(integrableOn_congr_fun hc hs).trans h1.symm,
    (setIntegral_congr_fun hs hc).trans h2.symm⟩

private lemma inv_image_sets {a : ℝ} (ha : 0 < a) :
    (Inv.inv : ℝ → ℝ) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) ∧
    (Inv.inv : ℝ → ℝ) '' Ioi a⁻¹ = Ioo (0 : ℝ) a ∧
    (Inv.inv : ℝ → ℝ) '' Ioo (0 : ℝ) a⁻¹ = Ioi a := by
  refine ⟨?_, ?_, ?_⟩
  · ext u; exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ inv_pos.mpr hs, fun hu ↦ ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩⟩
  · ext u; refine ⟨?_, fun ⟨hu0, hua⟩ ↦ ⟨u⁻¹, inv_strictAnti₀ hu0 hua, inv_inv u⟩⟩
    rintro ⟨s, hs, rfl⟩
    have hs0 : 0 < s := (inv_pos.mpr ha).trans hs
    exact ⟨inv_pos.mpr hs0, (inv_lt_comm₀ ha hs0).mp hs⟩
  · ext u
    refine ⟨?_, fun hu ↦ ⟨u⁻¹, ⟨inv_pos.mpr (ha.trans hu), inv_strictAnti₀ ha hu⟩, inv_inv u⟩⟩
    rintro ⟨s, hs, rfl⟩; exact (lt_inv_comm₀ ha hs.1).mpr hs.2

private lemma isEquivalent_integral_mul_atTop_of_filter {ι : Type*} {l : Filter ι}
    {L : ℝ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L)
    {x : ι → ℝ} (hx : Tendsto x l atTop)
    {g : ι → ℝ → ℝ} (hg_nonneg : ∀ᶠ i in l, ∀ t > 0, 0 ≤ g i t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ (-η₁) * g i t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g i t ≤ C * ∫ t in Ioi 0, g i t)
    (hmom_high : ∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ η₂ * g i t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g i t ≤ C * ∫ t in Ioi 0, g i t)
    (h_lower : ∀ T₁ > 0, ∃ M ≥ 0, ∀ᶠ i in l, ∀ t > 0,
      x i * t ≤ T₁ → g i t = 0 ∨ |L (x i * t)| ≤ M * (x i * t) ^ (-η₁ / 2)) :
    (∀ᶠ i in l, IntegrableOn (fun t ↦ L (x i * t) * g i t) (Ioi 0) volume) ∧
      ((fun i ↦ ∫ t in Ioi 0, L (x i * t) * g i t) ~[l]
        (fun i ↦ L (x i) * ∫ t in Ioi 0, g i t)) := by
  obtain ⟨himg0, himg_hi, himg_lo⟩ := inv_image_sets ha
  let ℓ : ℝ → ℝ := fun u ↦ L u⁻¹
  have hℓ : IsSlowlyVaryingAtZero ℓ := isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hL
  let y : ι → ℝ := fun i ↦ (x i)⁻¹
  have hy : Tendsto y l (𝓝[>] (0 : ℝ)) := tendsto_inv_atTop_nhdsGT_zero.comp hx
  let G : ι → ℝ → ℝ := fun i s ↦ (s ^ 2)⁻¹ * g i s⁻¹
  have hG_nonneg : ∀ᶠ i in l, ∀ s > 0, 0 ≤ G i s :=
    hg_nonneg.mono fun i hi s hs ↦
      mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (hi s⁻¹ (inv_pos.mpr hs))
  have hI0 : ∀ h : ℝ → ℝ,
      (IntegrableOn (fun s ↦ (s ^ 2)⁻¹ * h s⁻¹) (Ioi 0) volume ↔ IntegrableOn h (Ioi 0) volume) ∧
      ∫ s in Ioi (0 : ℝ), (s ^ 2)⁻¹ * h s⁻¹ = ∫ t in Ioi (0 : ℝ), h t := fun h ↦ by
    simpa only [himg0] using integrableOn_and_integral_inv_image (h := h) measurableSet_Ioi
      (fun _ hs ↦ hs)
  have hG_low : ∀ᶠ i in l, IntegrableOn (fun s ↦ s ^ (-η₂) * G i s) (Ioc 0 a⁻¹) volume ∧
      ∫ s in Ioc 0 a⁻¹, s ^ (-η₂) * G i s ≤ C * ∫ s in Ioi 0, G i s := by
    filter_upwards [hmom_high] with i hi
    have hcov := integrableOn_and_integral_inv_image (h := fun t ↦ t ^ η₂ * g i t)
      (s := Ioo (0 : ℝ) a⁻¹) measurableSet_Ioo (fun _ hs ↦ hs.1)
    rw [himg_lo, ← integrableOn_Ioc_iff_integrableOn_Ioo, ← integral_Ioc_eq_integral_Ioo] at hcov
    have hc : EqOn (fun s ↦ s ^ (-η₂) * G i s)
        (fun s ↦ (s ^ 2)⁻¹ * ((s⁻¹) ^ η₂ * g i s⁻¹)) (Ioc 0 a⁻¹) := fun s hs ↦ by
      dsimp only [G]; rw [Real.inv_rpow hs.1.le, ← Real.rpow_neg hs.1.le]; ring
    exact ⟨(hcov.1.mpr hi.1).congr_fun hc.symm measurableSet_Ioc,
      by rw [setIntegral_congr_fun measurableSet_Ioc hc, hcov.2, (hI0 (g i)).2]; exact hi.2⟩
  have hG_high : ∀ᶠ i in l, IntegrableOn (fun s ↦ s ^ η₁ * G i s) (Ioi a⁻¹) volume ∧
      ∫ s in Ioi a⁻¹, s ^ η₁ * G i s ≤ C * ∫ s in Ioi 0, G i s := by
    filter_upwards [hmom_low] with i hi
    have hcov := integrableOn_and_integral_inv_image (h := fun t ↦ t ^ (-η₁) * g i t)
      (s := Ioi a⁻¹) measurableSet_Ioi (fun _ hs ↦ (inv_pos.mpr ha).trans hs)
    rw [himg_hi, ← integrableOn_Ioc_iff_integrableOn_Ioo, ← integral_Ioc_eq_integral_Ioo] at hcov
    have hc : EqOn (fun s ↦ s ^ η₁ * G i s)
        (fun s ↦ (s ^ 2)⁻¹ * ((s⁻¹) ^ (-η₁) * g i s⁻¹)) (Ioi a⁻¹) := fun s hs ↦ by
      have hs0 : 0 < s := (inv_pos.mpr ha).trans hs
      dsimp only [G]; rw [Real.inv_rpow hs0.le, Real.rpow_neg hs0.le, inv_inv]; ring
    exact ⟨(hcov.1.mpr hi.1).congr_fun hc.symm measurableSet_Ioi,
      by rw [setIntegral_congr_fun measurableSet_Ioi hc, hcov.2, (hI0 (g i)).2]; exact hi.2⟩
  have hG_up : ∀ x₁ > 0, ∃ M ≥ 0, ∀ᶠ i in l, ∀ s > 0,
      x₁ ≤ y i * s → G i s = 0 ∨ |ℓ (y i * s)| ≤ M * (y i * s) ^ (η₁ / 2) := fun x₁ hx₁ ↦ by
    obtain ⟨M, hM, h_ev⟩ := h_lower x₁⁻¹ (inv_pos.mpr hx₁)
    refine ⟨M, hM, (hx.eventually (eventually_gt_atTop (0 : ℝ))).and h_ev |>.mono
      fun i ⟨hxi, hli⟩ s hs hys ↦ ?_⟩
    have h_id : (y i * s)⁻¹ = x i * s⁻¹ := by dsimp only [y]; rw [mul_inv_rev, inv_inv, mul_comm]
    have hxt : x i * s⁻¹ ≤ x₁⁻¹ := h_id ▸ inv_anti₀ hx₁ hys
    rcases hli s⁻¹ (inv_pos.mpr hs) hxt with hg0 | hL_le
    · exact Or.inl (by dsimp only [G]; rw [hg0, mul_zero])
    · refine Or.inr ?_
      have h_pow : (x i * s⁻¹) ^ (-η₁ / 2) = (y i * s) ^ (η₁ / 2) := by
        rw [← h_id, show -η₁ / 2 = -(η₁ / 2) by ring,
          Real.rpow_neg (inv_pos.mpr (mul_pos (inv_pos.mpr hxi) hs)).le,
          Real.inv_rpow (mul_pos (inv_pos.mpr hxi) hs).le, inv_inv]
      dsimp only [ℓ]; rwa [h_id, ← h_pow]
  obtain ⟨hint_G, heq_G⟩ := isEquivalent_integral_mul_atZero_of_filter hℓ
    (hmeas.comp measurable_inv) hy hG_nonneg (inv_pos.mpr ha) hη₂ hη₁ hG_low hG_high hG_up
  have hcongr_LG : ∀ i, EqOn (fun s ↦ ℓ (y i * s) * G i s)
      (fun s ↦ (s ^ 2)⁻¹ * (L (x i * s⁻¹) * g i s⁻¹)) (Ioi 0) := fun i s _ ↦ by
    dsimp only [ℓ, y, G]; rw [mul_inv_rev, inv_inv, mul_comm s⁻¹ (x i)]; ring
  refine ⟨hint_G.mono fun i hiG ↦
      (hI0 _).1.mp (hiG.congr_fun (hcongr_LG i) measurableSet_Ioi),
    (heq_G.congr_left ?_).congr_right ?_⟩
  · exact Eventually.of_forall fun i ↦ by
      dsimp only
      exact (setIntegral_congr_fun measurableSet_Ioi (hcongr_LG i)).trans
        (hI0 fun t ↦ L (x i * t) * g i t).2
  · exact Eventually.of_forall fun i ↦ by dsimp only [ℓ, y]; rw [inv_inv, (hI0 (g i)).2]

/-! ### 3. Public Karamata Uniform and Classical Integral Extraction Theorems -/

private lemma abs_le_rpow_of_bddAbove_Ici {L : ℝ → ℝ} {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp : 0 < p)
    (hbdd : BddAbove ((fun v ↦ |L v|) '' Ici x₁)) :
    ∃ M ≥ 0, ∀ v ≥ x₁, |L v| ≤ M * v ^ p := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 0 * x₁ ^ (-p), by positivity, fun v hv ↦ ?_⟩
  have h1 : |L v| ≤ max B 0 := (hB (mem_image_of_mem _ hv)).trans (le_max_left B 0)
  have h2 : 1 ≤ x₁ ^ (-p) * v ^ p := by
    rw [Real.rpow_neg hx₁.le, inv_mul_eq_div]
    exact (one_le_div (Real.rpow_pos_of_pos hx₁ p)).mpr (Real.rpow_le_rpow hx₁.le hv hp.le)
  calc |L v| ≤ max B 0 * 1 := by linarith
    _ ≤ max B 0 * (x₁ ^ (-p) * v ^ p) := mul_le_mul_of_nonneg_left h2 (le_max_right B 0)
    _ = (max B 0 * x₁ ^ (-p)) * v ^ p := by ring

private lemma abs_le_rpow_neg_of_bddAbove_Ioc {L : ℝ → ℝ} {T₁ η₁ : ℝ}
    (hbdd : BddAbove ((fun u ↦ u ^ (η₁ / 2) * |L u|) '' Ioc 0 T₁)) :
    ∃ M ≥ 0, ∀ u ∈ Ioc 0 T₁, |L u| ≤ M * u ^ (-η₁ / 2) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 0, le_max_right B 0, fun u hu ↦ ?_⟩
  have h1 : u ^ (η₁ / 2) * |L u| ≤ max B 0 :=
    (hB (mem_image_of_mem _ hu)).trans (le_max_left B 0)
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu.1.le (-η₁ / 2))
  have hcancel : u ^ (η₁ / 2) * |L u| * u ^ (-η₁ / 2) = |L u| := by
    calc u ^ (η₁ / 2) * |L u| * u ^ (-η₁ / 2)
        = (u ^ (η₁ / 2) * u ^ (-η₁ / 2)) * |L u| := by ring
      _ = |L u| := by
          rw [← Real.rpow_add hu.1, show η₁ / 2 + -η₁ / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rwa [hcancel] at hmul

end Asymptotics

public section

namespace Asymptotics

/-- Uniform Karamata Integral Extraction Theorem at $0^+$ for slowly varying functions bounded on
every upper half-line $[x_1, \infty)$ ($x_1 > 0$): if $L$ is Borel measurable and slowly varying at
$0^+$, $x_N \to 0^+$, $g_N \ge 0$ on $(0, \infty)$, and $g_N$ satisfies uniform negative- and
positive-moment ratio bounds at some split $a > 0$, then $t \mapsto L(x_N t) g_N(t)$ is eventually
integrable on $(0, \infty)$ and
$\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_integral_mul_seq {L : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hmeas : Measurable L)
    (hbdd : ∀ x₁ > 0, BddAbove ((fun u ↦ |L u|) '' Ici x₁))
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ)))
    {g : ℕ → ℝ → ℝ} (hg_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ g N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (-η₁) * g N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g N t ≤ C * ∫ t in Ioi 0, g N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ η₂ * g N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g N t ≤ C * ∫ t in Ioi 0, g N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ L (x N * t) * g N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
        (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) := by
  refine isEquivalent_integral_mul_atZero_of_filter hL hmeas hx hg_nonneg ha hη₁ hη₂
    hmom_low hmom_high fun x₁ hx₁ ↦ ?_
  obtain ⟨M, hM, hbound⟩ := abs_le_rpow_of_bddAbove_Ici hx₁ (half_pos hη₂) (hbdd x₁ hx₁)
  exact ⟨M, hM, Eventually.of_forall fun N t _ hxt ↦ Or.inr (hbound _ hxt)⟩

/-- Cutoff form of the Uniform Karamata Integral Extraction Theorem at $0^+$: if $g_N(t) = 0$
whenever $x_N t > R$ (for some $R > 0$) and $L$ is bounded on compact subintervals of $(0, R]$,
then $\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_integral_mul_seq_of_cutoff {L : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hmeas : Measurable L)
    {R : ℝ} (hbdd : ∀ x₁ ∈ Ioc 0 R, BddAbove ((fun u ↦ |L u|) '' Icc x₁ R))
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ)))
    {g : ℕ → ℝ → ℝ} (hg_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ g N t)
    (hcut : ∀ᶠ N in atTop, ∀ t > 0, R < x N * t → g N t = 0)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (-η₁) * g N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g N t ≤ C * ∫ t in Ioi 0, g N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ η₂ * g N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g N t ≤ C * ∫ t in Ioi 0, g N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ L (x N * t) * g N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
        (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) := by
  refine isEquivalent_integral_mul_atZero_of_filter hL hmeas hx hg_nonneg ha hη₁ hη₂
    hmom_low hmom_high fun x₁ hx₁ ↦ ?_
  rcases lt_or_ge R x₁ with hRx₁ | hx₁R
  · exact ⟨0, le_rfl, hcut.mono fun N hN t ht hxt ↦ Or.inl (hN t ht (hRx₁.trans_le hxt))⟩
  · obtain ⟨B, hB⟩ := hbdd x₁ ⟨hx₁, hx₁R⟩
    refine ⟨max B 0 * x₁ ^ (-(η₂ / 2)), by positivity, hcut.mono fun N hN t ht hxt ↦ ?_⟩
    rcases lt_or_ge R (x N * t) with hRxt | hxtR
    · exact Or.inl (hN t ht hRxt)
    · refine Or.inr ?_
      have h1 : |L (x N * t)| ≤ max B 0 :=
        (hB (mem_image_of_mem _ ⟨hxt, hxtR⟩)).trans (le_max_left B 0)
      have h2 : 1 ≤ x₁ ^ (-(η₂ / 2)) * (x N * t) ^ (η₂ / 2) := by
        rw [Real.rpow_neg hx₁.le, inv_mul_eq_div]
        exact (one_le_div (Real.rpow_pos_of_pos hx₁ _)).mpr
          (Real.rpow_le_rpow hx₁.le hxt (half_pos hη₂).le)
      calc |L (x N * t)| ≤ max B 0 * 1 := by linarith
        _ ≤ max B 0 * (x₁ ^ (-(η₂ / 2)) * (x N * t) ^ (η₂ / 2)) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right B 0)
        _ = (max B 0 * x₁ ^ (-(η₂ / 2))) * (x N * t) ^ (η₂ / 2) := by ring

/-- Classical ($N$-independent) Karamata Integral Extraction Theorem at $0^+$ for slowly varying
$L$ bounded on every $[x_1, \infty)$ ($x_1 > 0$): for $g \ge 0$ with $\int_0^\infty g > 0$ and
finite power moments near $0^+$ and $+\infty$,
$\int_0^\infty L(x t) g(t)\,\mathrm{d}t \sim L(x) \int_0^\infty g(t)\,\mathrm{d}t$ as
$x \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_integral_mul {L g : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hmeas : Measurable L)
    (hbdd : ∀ x₁ > 0, BddAbove ((fun u ↦ |L u|) '' Ici x₁))
    (hg_nonneg : ∀ t > 0, 0 ≤ g t) (hg_pos : 0 < ∫ t in Ioi 0, g t)
    {a η₁ η₂ : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hlow : IntegrableOn (fun t ↦ t ^ (-η₁) * g t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ η₂ * g t) (Ioi a) volume) :
    (∀ᶠ x in 𝓝[>] (0 : ℝ), IntegrableOn (fun t ↦ L (x * t) * g t) (Ioi 0) volume) ∧
      ((fun x ↦ ∫ t in Ioi 0, L (x * t) * g t) ~[𝓝[>] (0 : ℝ)]
        (fun x ↦ L x * ∫ t in Ioi 0, g t)) := by
  let c₁ : ℝ := (∫ t in Ioc 0 a, t ^ (-η₁) * g t) / ∫ t in Ioi 0, g t
  let c₂ : ℝ := (∫ t in Ioi a, t ^ η₂ * g t) / ∫ t in Ioi 0, g t
  refine isEquivalent_integral_mul_atZero_of_filter (C := max c₁ c₂) hL hmeas tendsto_id
    (Eventually.of_forall fun _ ↦ hg_nonneg) ha hη₁ hη₂
    (Eventually.of_forall fun _ ↦ ⟨hlow, by
      have h := mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hg_pos.le
      rwa [div_mul_cancel₀ _ hg_pos.ne'] at h⟩)
    (Eventually.of_forall fun _ ↦ ⟨hhigh, by
      have h := mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hg_pos.le
      rwa [div_mul_cancel₀ _ hg_pos.ne'] at h⟩)
    fun x₁ hx₁ ↦ ?_
  obtain ⟨M, hM, hbound⟩ := abs_le_rpow_of_bddAbove_Ici hx₁ (half_pos hη₂) (hbdd x₁ hx₁)
  exact ⟨M, hM, Eventually.of_forall fun _ _ _ hxt ↦ Or.inr (hbound _ hxt)⟩

/-- Uniform Karamata Integral Extraction Theorem at $+\infty$ for slowly varying functions bounded
on $(0, T_1]$ (or bounded by $M u^{-\eta_1 / 2}$ near $0^+$): if $L$ is Borel measurable and
slowly varying at $+\infty$, $x_N \to +\infty$, $g_N \ge 0$ on $(0, \infty)$, and $g_N$ satisfies
uniform negative- and positive-moment ratio bounds at $a > 0$, then
$\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$. -/
theorem IsSlowlyVarying.isEquivalent_integral_mul_seq {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {g : ℕ → ℝ → ℝ} (hg_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ g N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hbdd : ∀ T₁ > 0, BddAbove ((fun u ↦ u ^ (η₁ / 2) * |L u|) '' Ioc 0 T₁))
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (-η₁) * g N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g N t ≤ C * ∫ t in Ioi 0, g N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ η₂ * g N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g N t ≤ C * ∫ t in Ioi 0, g N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ L (x N * t) * g N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
        (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) := by
  refine isEquivalent_integral_mul_atTop_of_filter hL hmeas hx hg_nonneg ha hη₁ hη₂
    hmom_low hmom_high fun T₁ hT₁ ↦ ?_
  obtain ⟨M, hM, hbound⟩ := abs_le_rpow_neg_of_bddAbove_Ioc (hbdd T₁ hT₁)
  exact ⟨M, hM, (hx.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hxN _ ht hxt ↦
    Or.inr (hbound _ ⟨mul_pos hxN ht, hxt⟩)⟩

/-- Cutoff form of the Uniform Karamata Integral Extraction Theorem at $+\infty$: if $g_N(t) = 0$
whenever $x_N t < r_0$ (for some $r_0 > 0$) and $L$ is bounded on compact subintervals of
$[r_0, \infty)$, then
$\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$. -/
theorem IsSlowlyVarying.isEquivalent_integral_mul_seq_of_cutoff {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L)
    {r₀ : ℝ} (hbdd : ∀ T₁ ≥ r₀, BddAbove ((fun u ↦ |L u|) '' Icc r₀ T₁))
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {g : ℕ → ℝ → ℝ} (hg_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ g N t)
    (hcut : ∀ᶠ N in atTop, ∀ t > 0, x N * t < r₀ → g N t = 0)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (-η₁) * g N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g N t ≤ C * ∫ t in Ioi 0, g N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ η₂ * g N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g N t ≤ C * ∫ t in Ioi 0, g N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ L (x N * t) * g N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
        (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) := by
  refine isEquivalent_integral_mul_atTop_of_filter hL hmeas hx hg_nonneg ha hη₁ hη₂
    hmom_low hmom_high fun T₁ hT₁ ↦ ?_
  rcases lt_or_ge T₁ r₀ with hTr | hrT
  · exact ⟨0, le_rfl, hcut.mono fun N hN t ht hxt ↦ Or.inl (hN t ht (hxt.trans_lt hTr))⟩
  · obtain ⟨B, hB⟩ := hbdd T₁ hrT
    refine ⟨max B 0 * T₁ ^ (η₁ / 2),
      mul_nonneg (le_max_right B 0) (Real.rpow_nonneg hT₁.le _),
      (hx.eventually (eventually_gt_atTop (0 : ℝ))).and hcut |>.mono fun N ⟨hxN, hN⟩ t ht hxt ↦ ?_⟩
    rcases lt_or_ge (x N * t) r₀ with hxtr | hrxt
    · exact Or.inl (hN t ht hxtr)
    · refine Or.inr ?_
      have hxt_pos : 0 < x N * t := mul_pos hxN ht
      have h1 : |L (x N * t)| ≤ max B 0 :=
        (hB (mem_image_of_mem _ ⟨hrxt, hxt⟩)).trans (le_max_left B 0)
      have h2 : 1 ≤ T₁ ^ (η₁ / 2) * (x N * t) ^ (-η₁ / 2) := by
        rw [show -η₁ / 2 = -(η₁ / 2) by ring, Real.rpow_neg hxt_pos.le, ← div_eq_mul_inv]
        exact (one_le_div (Real.rpow_pos_of_pos hxt_pos _)).mpr
          (Real.rpow_le_rpow hxt_pos.le hxt (half_pos hη₁).le)
      calc |L (x N * t)| ≤ max B 0 * 1 := by linarith
        _ ≤ max B 0 * (T₁ ^ (η₁ / 2) * (x N * t) ^ (-η₁ / 2)) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right B 0)
        _ = (max B 0 * T₁ ^ (η₁ / 2)) * (x N * t) ^ (-η₁ / 2) := by ring

/-- Classical ($N$-independent) Karamata Integral Extraction Theorem at $+\infty$ (Karamata 1962,
Theorem 3): if $L$ is Borel measurable and slowly varying at $+\infty$, $g \ge 0$ on $(0, \infty)$
with $\int_0^\infty g > 0$, $u \mapsto u^{\eta_1 / 2} |L(u)|$ is bounded on $(0, T_1]$ for every
$T_1 > 0$, and $g$ has finite negative and positive power moments at $a > 0$, then
$\int_0^\infty L(x t) g(t)\,\mathrm{d}t \sim L(x) \int_0^\infty g(t)\,\mathrm{d}t$ as
$x \to +\infty$. -/
theorem IsSlowlyVarying.isEquivalent_integral_mul {L g : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L)
    (hg_nonneg : ∀ t > 0, 0 ≤ g t) (hg_pos : 0 < ∫ t in Ioi 0, g t)
    {a η₁ η₂ : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hbdd : ∀ T₁ > 0, BddAbove ((fun u ↦ u ^ (η₁ / 2) * |L u|) '' Ioc 0 T₁))
    (hlow : IntegrableOn (fun t ↦ t ^ (-η₁) * g t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ η₂ * g t) (Ioi a) volume) :
    (∀ᶠ x in atTop, IntegrableOn (fun t ↦ L (x * t) * g t) (Ioi 0) volume) ∧
      ((fun x ↦ ∫ t in Ioi 0, L (x * t) * g t) ~[atTop]
        (fun x ↦ L x * ∫ t in Ioi 0, g t)) := by
  let c₁ : ℝ := (∫ t in Ioc 0 a, t ^ (-η₁) * g t) / ∫ t in Ioi 0, g t
  let c₂ : ℝ := (∫ t in Ioi a, t ^ η₂ * g t) / ∫ t in Ioi 0, g t
  refine isEquivalent_integral_mul_atTop_of_filter (C := max c₁ c₂) hL hmeas tendsto_id
    (Eventually.of_forall fun _ ↦ hg_nonneg) ha hη₁ hη₂
    (Eventually.of_forall fun _ ↦ ⟨hlow, by
      have h := mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hg_pos.le
      rwa [div_mul_cancel₀ _ hg_pos.ne'] at h⟩)
    (Eventually.of_forall fun _ ↦ ⟨hhigh, by
      have h := mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hg_pos.le
      rwa [div_mul_cancel₀ _ hg_pos.ne'] at h⟩)
    fun T₁ hT₁ ↦ ?_
  obtain ⟨M, hM, hbound⟩ := abs_le_rpow_neg_of_bddAbove_Ioc (hbdd T₁ hT₁)
  exact ⟨M, hM, (eventually_gt_atTop (0 : ℝ)).mono fun _ hx _ ht hxt ↦
    Or.inr (hbound _ ⟨mul_pos hx ht, hxt⟩)⟩

private lemma rpow_cancel_integral_equiv {ι : Type*} {l : Filter ι}
    {φ : ℝ → ℝ} {ρ : ℝ} {x : ι → ℝ} {f : ι → ℝ → ℝ}
    (hx_pos : ∀ᶠ i in l, 0 < x i)
    (heq : (∀ᶠ i in l, IntegrableOn (fun t ↦ ((x i * t) ^ (-ρ) * φ (x i * t)) *
        (t ^ ρ * f i t)) (Ioi 0) volume) ∧
      ((fun i ↦ ∫ t in Ioi 0, ((x i * t) ^ (-ρ) * φ (x i * t)) * (t ^ ρ * f i t)) ~[l]
        (fun i ↦ ((x i) ^ (-ρ) * φ (x i)) * ∫ t in Ioi 0, t ^ ρ * f i t))) :
    (∀ᶠ i in l, IntegrableOn (fun t ↦ φ (x i * t) * f i t) (Ioi 0) volume) ∧
      ((fun i ↦ ∫ t in Ioi 0, φ (x i * t) * f i t) ~[l]
        (fun i ↦ φ (x i) * ∫ t in Ioi 0, t ^ ρ * f i t)) := by
  have hid : ∀ {u t : ℝ}, 0 < u → 0 < t →
      u ^ ρ * ((u * t) ^ (-ρ) * φ (u * t) * (t ^ ρ * (1 : ℝ))) = φ (u * t) := fun {u t} hu ht ↦ by
    rw [Real.mul_rpow hu.le ht.le]
    have huc : u ^ ρ * u ^ (-ρ) = 1 := by rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
    have htc : t ^ (-ρ) * t ^ ρ = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    calc u ^ ρ * (u ^ (-ρ) * t ^ (-ρ) * φ (u * t) * (t ^ ρ * 1))
        = (u ^ ρ * u ^ (-ρ)) * (t ^ (-ρ) * t ^ ρ) * φ (u * t) := by ring
      _ = φ (u * t) := by rw [huc, htc, one_mul, one_mul]
  have hcongr : ∀ {i : ι}, 0 < x i →
      EqOn (fun t ↦ (x i) ^ ρ * (((x i * t) ^ (-ρ) * φ (x i * t)) * (t ^ ρ * f i t)))
        (fun t ↦ φ (x i * t) * f i t) (Ioi 0) := fun {i} hxi t ht ↦ by
    calc (x i) ^ ρ * (((x i * t) ^ (-ρ) * φ (x i * t)) * (t ^ ρ * f i t))
        = ((x i) ^ ρ * ((x i * t) ^ (-ρ) * φ (x i * t) * (t ^ ρ * 1))) * f i t := by ring
      _ = φ (x i * t) * f i t := by rw [hid hxi ht]
  refine ⟨?_, ?_⟩
  · filter_upwards [hx_pos, heq.1] with i hxi hiL
    exact IntegrableOn.congr_fun (hiL.const_mul ((x i) ^ ρ)) (hcongr hxi) measurableSet_Ioi
  · refine (((IsEquivalent.refl (u := fun i ↦ (x i) ^ ρ)).mul heq.2).congr_left ?_).congr_right ?_
    · filter_upwards [hx_pos] with i hxi
      change (x i) ^ ρ * (∫ t in Ioi 0, ((x i * t) ^ (-ρ) * φ (x i * t)) * (t ^ ρ * f i t)) = _
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (hcongr hxi)
    · filter_upwards [hx_pos] with i hxi
      change (x i) ^ ρ * (((x i) ^ (-ρ) * φ (x i)) * ∫ t in Ioi 0, t ^ ρ * f i t) = _
      have huc : (x i) ^ ρ * (x i) ^ (-ρ) = 1 := by
        rw [← Real.rpow_add hxi, add_neg_cancel, Real.rpow_zero]
      calc (x i) ^ ρ * ((x i) ^ (-ρ) * φ (x i) * ∫ t in Ioi 0, t ^ ρ * f i t)
          = ((x i) ^ ρ * (x i) ^ (-ρ)) * (φ (x i) * ∫ t in Ioi 0, t ^ ρ * f i t) := by ring
        _ = φ (x i) * ∫ t in Ioi 0, t ^ ρ * f i t := by rw [huc, one_mul]

private lemma rpow_moment_bounds_seq {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    {ρ a η₁ η₂ C : ℝ} (ha : 0 < a)
    (hmom_low : ∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f i t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (ρ - η₁) * f i t ≤ C * ∫ t in Ioi 0, t ^ ρ * f i t)
    (hmom_high : ∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f i t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ (ρ + η₂) * f i t ≤ C * ∫ t in Ioi 0, t ^ ρ * f i t) :
    (∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ (-η₁) * (t ^ ρ * f i t)) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * (t ^ ρ * f i t) ≤ C * ∫ t in Ioi 0, t ^ ρ * f i t) ∧
    (∀ᶠ i in l, IntegrableOn (fun t ↦ t ^ η₂ * (t ^ ρ * f i t)) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * (t ^ ρ * f i t) ≤ C * ∫ t in Ioi 0, t ^ ρ * f i t) := by
  refine ⟨hmom_low.mono fun i hi ↦ ?_, hmom_high.mono fun i hi ↦ ?_⟩
  · have hc : EqOn (fun t ↦ t ^ (-η₁) * (t ^ ρ * f i t))
        (fun t ↦ t ^ (ρ - η₁) * f i t) (Ioc 0 a) :=
      fun t ht ↦ by dsimp only; rw [← mul_assoc, ← Real.rpow_add ht.1]; ring_nf
    exact ⟨hi.1.congr_fun hc.symm measurableSet_Ioc,
      (setIntegral_congr_fun measurableSet_Ioc hc).trans_le hi.2⟩
  · have hc : EqOn (fun t ↦ t ^ η₂ * (t ^ ρ * f i t))
        (fun t ↦ t ^ (ρ + η₂) * f i t) (Ioi a) :=
      fun t ht ↦ by dsimp only; rw [← mul_assoc, ← Real.rpow_add (ha.trans ht)]; ring_nf
    exact ⟨hi.1.congr_fun hc.symm measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi hc).trans_le hi.2⟩

private lemma bddAbove_rpow_neg_mul_Ici {φ : ℝ → ℝ} {ρ x₁ : ℝ} (hx₁ : 0 < x₁)
    (hbdd : BddAbove ((fun u ↦ u ^ (-ρ) * |φ u|) '' Ici x₁)) :
    BddAbove ((fun u ↦ |u ^ (-ρ) * φ u|) '' Ici x₁) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hx₁.trans_le hu) (-ρ))]
  exact hB (mem_image_of_mem _ hu)

private lemma bddAbove_rpow_neg_mul_Icc {φ : ℝ → ℝ} {ρ a b : ℝ} (ha : 0 < a)
    (hbdd : BddAbove ((fun u ↦ |φ u|) '' Icc a b)) :
    BddAbove ((fun u ↦ |u ^ (-ρ) * φ u|) '' Icc a b) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (ContinuousOn.rpow_const (p := -ρ) continuousOn_id fun u (hu : u ∈ Icc a b) ↦
      Or.inl (ha.trans_le hu.1).ne')).bddAbove
  refine ⟨max M 0 * max B 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ha.trans_le hu.1) (-ρ))]
  exact mul_le_mul ((hM (mem_image_of_mem _ hu)).trans (le_max_left M 0))
    ((hB (mem_image_of_mem _ hu)).trans (le_max_left B 0)) (abs_nonneg _) (le_max_right M 0)

private lemma bddAbove_rpow_sub_mul_Ioc {φ : ℝ → ℝ} {ρ δ T₁ : ℝ}
    (hbdd : BddAbove ((fun u ↦ u ^ (δ - ρ) * |φ u|) '' Ioc 0 T₁)) :
    BddAbove ((fun u ↦ u ^ δ * |u ^ (-ρ) * φ u|) '' Ioc 0 T₁) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 (-ρ)), ← mul_assoc,
    ← Real.rpow_add hu.1, ← sub_eq_add_neg]
  exact hB (mem_image_of_mem _ hu)

/-- Uniform Karamata Integral Extraction Theorem at $0^+$ for regularly varying functions $\varphi$
of index $\rho \in \mathbb{R}$ such that $u \mapsto u^{-\rho} |\varphi(u)|$ is bounded on every
$[x_1, \infty)$ ($x_1 > 0$): if $x_N \to 0^+$, $f_N \ge 0$ on $(0, \infty)$, and $t^\rho f_N(t)$
satisfies uniform power-moment ratio bounds at $a > 0$, then
$\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \sim
\varphi(x_N) \int_0^\infty t^\rho f_N(t)\,\mathrm{d}t$. -/
theorem IsRegularlyVaryingAtZero.isEquivalent_integral_mul_seq {φ : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVaryingAtZero φ ρ) (hmeas : Measurable φ)
    (hbdd : ∀ x₁ > 0, BddAbove ((fun u ↦ u ^ (-ρ) * |φ u|) '' Ici x₁))
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ)))
    {f : ℕ → ℝ → ℝ} (hf_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ f N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (ρ - η₁) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ (ρ + η₂) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ φ (x N * t) * f N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) ~[atTop]
        (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ ρ * f N t)) := by
  obtain ⟨hgl, hgh⟩ := rpow_moment_bounds_seq ha hmom_low hmom_high
  exact rpow_cancel_integral_equiv (hx.eventually self_mem_nhdsWithin) <|
    (isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul.mp hφ)
      |>.isEquivalent_integral_mul_seq ((measurable_id.pow_const (-ρ)).mul hmeas)
        (fun x₁ hx₁ ↦ bddAbove_rpow_neg_mul_Ici hx₁ (hbdd x₁ hx₁))
        hx (hf_nonneg.mono fun _ hN t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le ρ) (hN t ht))
        ha hη₁ hη₂ hgl hgh

/-- Cutoff form of the Uniform Karamata Integral Extraction Theorem at $0^+$ for regularly varying
functions $\varphi$ of index $\rho \in \mathbb{R}$: if $f_N(t) = 0$ whenever $x_N t > R$ and
$\varphi$ is bounded on compact subintervals of $(0, R]$, then
$\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \sim
\varphi(x_N) \int_0^\infty t^\rho f_N(t)\,\mathrm{d}t$. -/
theorem IsRegularlyVaryingAtZero.isEquivalent_integral_mul_seq_of_cutoff {φ : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVaryingAtZero φ ρ) (hmeas : Measurable φ)
    {R : ℝ} (hbdd : ∀ x₁ ∈ Ioc 0 R, BddAbove ((fun u ↦ |φ u|) '' Icc x₁ R))
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ)))
    {f : ℕ → ℝ → ℝ} (hf_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ f N t)
    (hcut : ∀ᶠ N in atTop, ∀ t > 0, R < x N * t → f N t = 0)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (ρ - η₁) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ (ρ + η₂) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ φ (x N * t) * f N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) ~[atTop]
        (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ ρ * f N t)) := by
  obtain ⟨hgl, hgh⟩ := rpow_moment_bounds_seq ha hmom_low hmom_high
  exact rpow_cancel_integral_equiv (hx.eventually self_mem_nhdsWithin) <|
    (isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul.mp hφ)
      |>.isEquivalent_integral_mul_seq_of_cutoff ((measurable_id.pow_const (-ρ)).mul hmeas)
        (fun x₁ hx₁ ↦ bddAbove_rpow_neg_mul_Icc hx₁.1 (hbdd x₁ hx₁))
        hx (hf_nonneg.mono fun _ hN t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le ρ) (hN t ht))
        (hcut.mono fun _ hN t ht hR ↦ by rw [hN t ht hR, mul_zero]) ha hη₁ hη₂ hgl hgh

/-- Classical ($N$-independent) Karamata Integral Extraction Theorem at $0^+$ for regularly varying
functions $\varphi$ of index $\rho \in \mathbb{R}$ with $u \mapsto u^{-\rho} |\varphi(u)|$ bounded
on $[x_1, \infty)$ ($x_1 > 0$). -/
theorem IsRegularlyVaryingAtZero.isEquivalent_integral_mul {φ f : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVaryingAtZero φ ρ) (hmeas : Measurable φ)
    (hbdd : ∀ x₁ > 0, BddAbove ((fun u ↦ u ^ (-ρ) * |φ u|) '' Ici x₁))
    (hf_nonneg : ∀ t > 0, 0 ≤ f t) (hf_pos : 0 < ∫ t in Ioi 0, t ^ ρ * f t)
    {a η₁ η₂ : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hlow : IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f t) (Ioi a) volume) :
    (∀ᶠ x in 𝓝[>] (0 : ℝ), IntegrableOn (fun t ↦ φ (x * t) * f t) (Ioi 0) volume) ∧
      ((fun x ↦ ∫ t in Ioi 0, φ (x * t) * f t) ~[𝓝[>] (0 : ℝ)]
        (fun x ↦ φ x * ∫ t in Ioi 0, t ^ ρ * f t)) := by
  exact rpow_cancel_integral_equiv (f := fun _ ↦ f) self_mem_nhdsWithin <|
    (isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul.mp hφ)
      |>.isEquivalent_integral_mul ((measurable_id.pow_const (-ρ)).mul hmeas)
        (fun x₁ hx₁ ↦ bddAbove_rpow_neg_mul_Ici hx₁ (hbdd x₁ hx₁))
        (fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le ρ) (hf_nonneg t ht)) hf_pos ha hη₁ hη₂
        (hlow.congr_fun (fun t ht ↦ by dsimp only; rw [← mul_assoc, ← Real.rpow_add ht.1]; ring_nf)
          measurableSet_Ioc)
        (hhigh.congr_fun (fun t ht ↦ by
          dsimp only; rw [← mul_assoc, ← Real.rpow_add (ha.trans ht)]; ring_nf) measurableSet_Ioi)

/-- Specialization of `IsRegularlyVaryingAtZero.isEquivalent_integral_mul` for index $\rho \ge 0$
when $\varphi$ itself is bounded on $[x_1, \infty)$ for every $x_1 > 0$ (e.g., when $\varphi$ is
antitone on $(0, \infty)$). -/
theorem IsRegularlyVaryingAtZero.isEquivalent_integral_mul_of_nonneg {φ f : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVaryingAtZero φ ρ) (hmeas : Measurable φ) (hρ : 0 ≤ ρ)
    (hbdd : ∀ x₁ > 0, BddAbove ((fun u ↦ |φ u|) '' Ici x₁))
    (hf_nonneg : ∀ t > 0, 0 ≤ f t) (hf_pos : 0 < ∫ t in Ioi 0, t ^ ρ * f t)
    {a η₁ η₂ : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hlow : IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f t) (Ioi a) volume) :
    (∀ᶠ x in 𝓝[>] (0 : ℝ), IntegrableOn (fun t ↦ φ (x * t) * f t) (Ioi 0) volume) ∧
      ((fun x ↦ ∫ t in Ioi 0, φ (x * t) * f t) ~[𝓝[>] (0 : ℝ)]
        (fun x ↦ φ x * ∫ t in Ioi 0, t ^ ρ * f t)) := by
  refine hφ.isEquivalent_integral_mul hmeas (fun x₁ hx₁ ↦ ?_) hf_nonneg hf_pos ha hη₁ hη₂ hlow hhigh
  obtain ⟨B, hB⟩ := hbdd x₁ hx₁
  refine ⟨x₁ ^ (-ρ) * max B 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx₁ hu (neg_nonpos.mpr hρ))
    ((hB (mem_image_of_mem _ hu)).trans (le_max_left B 0))
    (abs_nonneg _) (Real.rpow_nonneg hx₁.le _)

/-- Uniform Karamata Integral Extraction Theorem at $+\infty$ for regularly varying functions
$\varphi$ of index $\rho \in \mathbb{R}$: if $x_N \to +\infty$, $f_N \ge 0$ on $(0, \infty)$,
$u \mapsto u^{\eta_1 / 2 - \rho} |\varphi(u)|$ is bounded on $(0, T_1]$ for every $T_1 > 0$, and
$t^\rho f_N(t)$ satisfies uniform power-moment ratio bounds at $a > 0$, then
$\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \sim
\varphi(x_N) \int_0^\infty t^\rho f_N(t)\,\mathrm{d}t$. -/
theorem IsRegularlyVarying.isEquivalent_integral_mul_seq {φ : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVarying φ ρ) (hmeas : Measurable φ)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {f : ℕ → ℝ → ℝ} (hf_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ f N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hbdd : ∀ T₁ > 0, BddAbove ((fun u ↦ u ^ (η₁ / 2 - ρ) * |φ u|) '' Ioc 0 T₁))
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (ρ - η₁) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ (ρ + η₂) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ φ (x N * t) * f N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) ~[atTop]
        (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ ρ * f N t)) := by
  obtain ⟨hgl, hgh⟩ := rpow_moment_bounds_seq ha hmom_low hmom_high
  exact rpow_cancel_integral_equiv (hx.eventually (eventually_gt_atTop (0 : ℝ))) <|
    (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hφ)
      |>.isEquivalent_integral_mul_seq ((measurable_id.pow_const (-ρ)).mul hmeas) hx
        (hf_nonneg.mono fun _ hN t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le ρ) (hN t ht))
        ha hη₁ hη₂ (fun T₁ hT₁ ↦ bddAbove_rpow_sub_mul_Ioc (hbdd T₁ hT₁)) hgl hgh

/-- Cutoff form of the Uniform Karamata Integral Extraction Theorem at $+\infty$ for regularly
varying functions $\varphi$ of index $\rho \in \mathbb{R}$: if $f_N(t) = 0$ whenever $x_N t < r_0$
($r_0 > 0$) and $\varphi$ is bounded on compact subintervals of $[r_0, \infty)$, then
$\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \sim
\varphi(x_N) \int_0^\infty t^\rho f_N(t)\,\mathrm{d}t$. -/
theorem IsRegularlyVarying.isEquivalent_integral_mul_seq_of_cutoff {φ : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVarying φ ρ) (hmeas : Measurable φ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hbdd : ∀ T₁ ≥ r₀, BddAbove ((fun u ↦ |φ u|) '' Icc r₀ T₁))
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {f : ℕ → ℝ → ℝ} (hf_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ f N t)
    (hcut : ∀ᶠ N in atTop, ∀ t > 0, x N * t < r₀ → f N t = 0)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (ρ - η₁) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ (ρ + η₂) * f N t ≤ C * ∫ t in Ioi 0, t ^ ρ * f N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ φ (x N * t) * f N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) ~[atTop]
        (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ ρ * f N t)) := by
  obtain ⟨hgl, hgh⟩ := rpow_moment_bounds_seq ha hmom_low hmom_high
  exact rpow_cancel_integral_equiv (hx.eventually (eventually_gt_atTop (0 : ℝ))) <|
    (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hφ)
      |>.isEquivalent_integral_mul_seq_of_cutoff ((measurable_id.pow_const (-ρ)).mul hmeas)
        (fun T₁ hT₁ ↦ bddAbove_rpow_neg_mul_Icc hr₀ (hbdd T₁ hT₁))
        hx (hf_nonneg.mono fun _ hN t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le ρ) (hN t ht))
        (hcut.mono fun _ hN t ht hR ↦ by rw [hN t ht hR, mul_zero]) ha hη₁ hη₂ hgl hgh

/-- Classical ($N$-independent) Karamata Integral Extraction Theorem at $+\infty$ (Karamata 1962,
Theorem 3) for regularly varying functions $\varphi$ of index $\rho \in \mathbb{R}$: if $f \ge 0$
on $(0, \infty)$ with $\int_0^\infty t^\rho f(t)\,\mathrm{d}t > 0$,
$u \mapsto u^{\eta_1 / 2 - \rho} |\varphi(u)|$ is bounded on $(0, T_1]$ for every $T_1 > 0$, and
$t^{\rho - \eta_1} f(t)$ on $(0, a]$ and $t^{\rho + \eta_2} f(t)$ on $(a, \infty)$ are integrable,
then $\int_0^\infty \varphi(x t) f(t)\,\mathrm{d}t \sim
\varphi(x) \int_0^\infty t^\rho f(t)\,\mathrm{d}t$ as $x \to +\infty$. -/
theorem IsRegularlyVarying.isEquivalent_integral_mul {φ f : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVarying φ ρ) (hmeas : Measurable φ)
    (hf_nonneg : ∀ t > 0, 0 ≤ f t) (hf_pos : 0 < ∫ t in Ioi 0, t ^ ρ * f t)
    {a η₁ η₂ : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hbdd : ∀ T₁ > 0, BddAbove ((fun u ↦ u ^ (η₁ / 2 - ρ) * |φ u|) '' Ioc 0 T₁))
    (hlow : IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f t) (Ioi a) volume) :
    (∀ᶠ x in atTop, IntegrableOn (fun t ↦ φ (x * t) * f t) (Ioi 0) volume) ∧
      ((fun x ↦ ∫ t in Ioi 0, φ (x * t) * f t) ~[atTop]
        (fun x ↦ φ x * ∫ t in Ioi 0, t ^ ρ * f t)) := by
  exact rpow_cancel_integral_equiv (f := fun _ ↦ f) (eventually_gt_atTop (0 : ℝ)) <|
    (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hφ)
      |>.isEquivalent_integral_mul ((measurable_id.pow_const (-ρ)).mul hmeas)
        (fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le ρ) (hf_nonneg t ht)) hf_pos ha hη₁ hη₂
        (fun T₁ hT₁ ↦ bddAbove_rpow_sub_mul_Ioc (hbdd T₁ hT₁))
        (hlow.congr_fun (fun t ht ↦ by dsimp only; rw [← mul_assoc, ← Real.rpow_add ht.1]; ring_nf)
          measurableSet_Ioc)
        (hhigh.congr_fun (fun t ht ↦ by
          dsimp only; rw [← mul_assoc, ← Real.rpow_add (ha.trans ht)]; ring_nf) measurableSet_Ioi)

/-- Specialization of `IsRegularlyVarying.isEquivalent_integral_mul` for index $\rho \le 0$ when
$\varphi$ itself is bounded on $(0, T_1]$ for every $T_1 > 0$ (e.g., tail probabilities
$\varphi(x) = \mathbb{P}(X > x) \in [0, 1]$ regularly varying of index $-\alpha \le 0$). -/
theorem IsRegularlyVarying.isEquivalent_integral_mul_of_nonpos {φ f : ℝ → ℝ} {ρ : ℝ}
    (hφ : IsRegularlyVarying φ ρ) (hmeas : Measurable φ) (hρ : ρ ≤ 0)
    (hbdd : ∀ T₁ > 0, BddAbove ((fun u ↦ |φ u|) '' Ioc 0 T₁))
    (hf_nonneg : ∀ t > 0, 0 ≤ f t) (hf_pos : 0 < ∫ t in Ioi 0, t ^ ρ * f t)
    {a η₁ η₂ : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hlow : IntegrableOn (fun t ↦ t ^ (ρ - η₁) * f t) (Ioc 0 a) volume)
    (hhigh : IntegrableOn (fun t ↦ t ^ (ρ + η₂) * f t) (Ioi a) volume) :
    (∀ᶠ x in atTop, IntegrableOn (fun t ↦ φ (x * t) * f t) (Ioi 0) volume) ∧
      ((fun x ↦ ∫ t in Ioi 0, φ (x * t) * f t) ~[atTop]
        (fun x ↦ φ x * ∫ t in Ioi 0, t ^ ρ * f t)) := by
  refine hφ.isEquivalent_integral_mul hmeas hf_nonneg hf_pos ha hη₁ hη₂ (fun T₁ hT₁ ↦ ?_)
    hlow hhigh
  obtain ⟨B, hB⟩ := hbdd T₁ hT₁
  have hexp : 0 ≤ η₁ / 2 - ρ := by linarith
  refine ⟨T₁ ^ (η₁ / 2 - ρ) * max B 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mul_le_mul (Real.rpow_le_rpow hu.1.le hu.2 hexp)
    ((hB (mem_image_of_mem _ hu)).trans (le_max_left B 0))
    (abs_nonneg _) (Real.rpow_nonneg hT₁.le _)

/-! ### 4. Sharpness Counterexample: Uniform Moment-Ratio Bound Cannot Be Dropped -/

private lemma isSlowlyVaryingAtZero_inv_one_add_abs_log :
    IsSlowlyVaryingAtZero (fun u : ℝ ↦ (1 + |Real.log u|)⁻¹) := by
  have h1 : IsSlowlyVarying (fun x : ℝ ↦ 1 + Real.log x) :=
    (isSlowlyVarying_const zero_lt_one).add isSlowlyVarying_log
  have h2 : IsSlowlyVarying (fun x : ℝ ↦ (1 + |Real.log x|)⁻¹) := by
    refine h1.inv.congr ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [abs_of_nonneg (Real.log_nonneg hx)]
  refine (isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp h2).congr ?_
  exact Eventually.of_forall fun u ↦ by simp [Real.log_inv]

/-- Sharpness of the uniform moment-ratio bound in
`IsSlowlyVaryingAtZero.isEquivalent_integral_mul_seq`:
there exist a Borel measurable slowly varying function $L$ at $0^+$ with $0 < L(u) \le 1$
everywhere, a sequence $x_N = (N + 1)^{-1} \to 0^+$, and compactly supported kernels $g_N \ge 0$
such that $\int_0^\infty g_N > 0$ and $\int_0^a t^{-\eta} g_N(t)\,\mathrm{d}t < \infty$ and
$\int_a^\infty t^\eta g_N(t)\,\mathrm{d}t < \infty$ hold pointwise for every $N \in \mathbb{N}$,
$a > 0$, and $\eta > 0$, yet $x_N t \le 2$ on the support of $g_N$ and
$\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \not\sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$
as $N \to \infty$ (concentrating bump $g_N = \mathbf{1}_{[\mathrm{e}^{-(N+1)^2},
2\mathrm{e}^{-(N+1)^2}]}$). -/
theorem exists_not_isEquivalent_integral_mul_seq_without_uniform_bound :
    ∃ (L : ℝ → ℝ) (x : ℕ → ℝ) (g : ℕ → ℝ → ℝ),
      IsSlowlyVaryingAtZero L ∧ Measurable L ∧ (∀ u, 0 < L u ∧ L u ≤ 1) ∧
      (∀ N, 0 < x N) ∧ Tendsto x atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ N t, 0 ≤ g N t) ∧
      (∀ N, IntegrableOn (g N) (Ioi 0) volume ∧ 0 < ∫ t in Ioi 0, g N t) ∧
      (∀ N, ∀ t > 0, 2 < x N * t → g N t = 0) ∧
      (∀ N, ∀ a > (0 : ℝ), ∀ η > (0 : ℝ),
        IntegrableOn (fun t ↦ t ^ (-η) * g N t) (Ioc 0 a) volume ∧
        IntegrableOn (fun t ↦ t ^ η * g N t) (Ioi a) volume) ∧
      ¬ ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
          (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) := by
  let L : ℝ → ℝ := fun u ↦ (1 + |Real.log u|)⁻¹
  let x : ℕ → ℝ := fun N ↦ ((N + 1 : ℕ) : ℝ)⁻¹
  let b : ℕ → ℝ := fun N ↦ Real.exp (-(((N + 1 : ℕ) : ℝ) ^ 2))
  let g : ℕ → ℝ → ℝ := fun N ↦ (Icc (b N) (2 * b N)).indicator (fun _ ↦ 1)
  have hL_meas : Measurable L :=
    (measurable_const.add (continuous_abs.measurable.comp Real.measurable_log)).inv
  refine ⟨L, x, g, isSlowlyVaryingAtZero_inv_one_add_abs_log, hL_meas, fun u ↦ ?_, fun N ↦ ?_,
    ?_, fun N t ↦ ?_, fun N ↦ ?_, fun N t _ hxt ↦ ?_, fun N a _ η _ ↦ ?_, ?_⟩
  · have hpos : 0 < 1 + |Real.log u| := by linarith [abs_nonneg (Real.log u)]
    exact ⟨inv_pos.mpr hpos, inv_le_one_of_one_le₀ (by linarith [abs_nonneg (Real.log u)])⟩
  · exact inv_pos.mpr (by positivity)
  · refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Eventually.of_forall fun N ↦ inv_pos.mpr (by positivity)⟩
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  · exact indicator_nonneg (fun _ _ ↦ zero_le_one) t
  · have hb_pos : 0 < b N := Real.exp_pos _
    have hsub : Icc (b N) (2 * b N) ⊆ Ioi (0 : ℝ) := fun t ht ↦ hb_pos.trans_le ht.1
    have hint : IntegrableOn (g N) (Ioi 0) volume :=
      (continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc).integrableOn
    have heval : ∫ t in Ioi 0, g N t = b N := by
      dsimp only [g]
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    exact ⟨hint, heval ▸ hb_pos⟩
  · have hb_le_one : b N ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hx_le_one : x N ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos N)
    dsimp only [g]
    refine Set.indicator_of_notMem (fun ht ↦ ?_) _
    have hle : x N * t ≤ 2 := by
      calc x N * t ≤ 1 * (2 * b N) :=
            mul_le_mul hx_le_one ht.2 ((Real.exp_pos _).le.trans ht.1) zero_le_one
        _ ≤ 2 * 1 := by linarith
        _ = 2 := mul_one 2
    linarith
  · have hb_pos : 0 < b N := Real.exp_pos _
    have h_ind_int : ∀ p : ℝ, Integrable (fun t ↦
        (Icc (b N) (2 * b N)).indicator (fun u ↦ u ^ p) t) volume := fun p ↦ by
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Icc (b N) (2 * b N)) :=
        ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hb_pos.trans_le hu.1).ne'
      exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hcongr : ∀ p : ℝ, (fun t ↦ t ^ p * g N t) =
        fun t ↦ (Icc (b N) (2 * b N)).indicator (fun u ↦ u ^ p) t := fun p ↦ by
      ext t; dsimp only [g]
      by_cases ht : t ∈ Icc (b N) (2 * b N) <;> simp [ht]
    exact ⟨by rw [hcongr (-η)]; exact (h_ind_int (-η)).integrableOn,
      by rw [hcongr η]; exact (h_ind_int η).integrableOn⟩
  · intro heq
    have hrhs_ne : ∀ᶠ N in atTop, L (x N) * ∫ t in Ioi 0, g N t ≠ 0 := by
      refine Eventually.of_forall fun N ↦ mul_ne_zero ?_ ?_
      · exact inv_ne_zero (by positivity [abs_nonneg (Real.log (x N))])
      · have hb_pos : 0 < b N := Real.exp_pos _
        have hsub : Icc (b N) (2 * b N) ⊆ Ioi (0 : ℝ) := fun t ht ↦ hb_pos.trans_le ht.1
        have heval : ∫ t in Ioi 0, g N t = b N := by
          dsimp only [g]
          rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
            setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
        exact (heval ▸ hb_pos).ne'
    have hlim1 := (isEquivalent_iff_tendsto_one hrhs_ne).mp heq
    obtain ⟨N, hN_ge, hN_gt⟩ := ((eventually_ge_atTop 3).and
      (hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
    have hb_pos : 0 < b N := Real.exp_pos _
    have hx_pos : 0 < x N := inv_pos.mpr (by positivity)
    have hsub : Icc (b N) (2 * b N) ⊆ Ioi (0 : ℝ) := fun t ht ↦ hb_pos.trans_le ht.1
    have heval_g : ∫ t in Ioi 0, g N t = b N := by
      dsimp only [g]
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    -- Pointwise bound on `t ∈ Icc (b N) (2 * b N)`: `L(x_N * t) ≤ ((N + 1)^2)⁻¹`
    have hL_pt : ∀ t ∈ Icc (b N) (2 * b N),
        L (x N * t) ≤ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun t ht ↦ by
      have ht_pos : 0 < t := hb_pos.trans_le ht.1
      have hN1 : (4 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ N + 1)
      have hx_le : x N ≤ 1 / 4 := by
        dsimp only [x]; rw [one_div]; exact inv_anti₀ (by norm_num) hN1
      have hxt_le : x N * t ≤ b N := by
        calc x N * t ≤ (1 / 4) * (2 * b N) := mul_le_mul hx_le ht.2 ht_pos.le (by norm_num)
          _ ≤ b N := by linarith
      have hlog_le : Real.log (x N * t) ≤ -(((N + 1 : ℕ) : ℝ) ^ 2) := by
        calc Real.log (x N * t) ≤ Real.log (b N) := Real.log_le_log (mul_pos hx_pos ht_pos) hxt_le
          _ = -(((N + 1 : ℕ) : ℝ) ^ 2) := Real.log_exp _
      have habs_ge : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + |Real.log (x N * t)| := by
        have := le_neg_of_le_neg hlog_le
        linarith [neg_le_abs (Real.log (x N * t))]
      exact inv_anti₀ (by positivity) habs_ge
    have h_int_Lg : ∫ t in Ioi 0, L (x N * t) * g N t ≤ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * b N := by
      have heq_ind : (fun t ↦ L (x N * t) * g N t) =
          (Icc (b N) (2 * b N)).indicator (fun t ↦ L (x N * t)) := by
        ext t; dsimp only [g]
        by_cases ht : t ∈ Icc (b N) (2 * b N) <;> simp [ht]
      have hint_ind : IntegrableOn (fun t ↦ L (x N * t)) (Icc (b N) (2 * b N)) volume := by
        refine ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ))
          (Icc (b N) (2 * b N))).integrableOn_Icc).mono'
          ((hL_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
        have hpos_t : 0 < 1 + |Real.log (x N * t)| := by linarith [abs_nonneg (Real.log (x N * t))]
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_t)]
        exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg (Real.log (x N * t))])
      rw [heq_ind, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
      have hmono := setIntegral_mono_on hint_ind
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)
          (Icc (b N) (2 * b N))).integrableOn_Icc) measurableSet_Icc hL_pt
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), show 2 * b N - b N = b N by ring,
        mul_comm (b N) ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)] at hmono
      exact hmono
    -- Lower bound on `L(x_N)`: since `1 + log(N + 1) ≤ N + 1` for `N ≥ 3`, `L(x_N) ≥ (N + 1)⁻¹`
    have hLx_ge : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ L (x N) := by
      dsimp only [L, x]
      have h1le : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
      rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg h1le)]
      refine inv_anti₀ (by positivity [Real.log_nonneg h1le]) ?_
      have hlog_lt := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ))
      linarith
    have hrat_le : (∫ t in Ioi 0, L (x N * t) * g N t) / (L (x N) * ∫ t in Ioi 0, g N t) ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ := by
      rw [heval_g]
      have hLx_pos : 0 < L (x N) := (inv_pos.mpr (by positivity)).trans_le hLx_ge
      rw [div_le_iff₀ (mul_pos hLx_pos hb_pos)]
      have h1 : (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * b N ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (L (x N) * b N) := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hLx_ge hb_pos.le)
          (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ)))
        have hsq : ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ)⁻¹ * b N) =
            (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * b N := by rw [sq, mul_inv]; ring
        rwa [hsq] at hmul
      exact h_int_Lg.trans h1
    have hN_inv : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ N + 1))
    dsimp only [Pi.div_apply] at hN_gt
    linarith [mem_Ioi.mp hN_gt]

end Asymptotics
