module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Sequential.InformationBound

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Higher-Order Pinsker Refinements and Variance-Sensitive Binary Bounds

This module develops two sharp non-asymptotic refinements of Pinsker's inequality for binary
relative entropy and general probability-measure Kullback–Leibler divergence:

1. **Massart's variance-sensitive rational binary lower bound**
   (`InformationTheory.massartKLBound`), evaluating the Bernoulli variance proxy at the asymmetric
   convex combination `(p + 2 * q) / 3`, together with its strict inequality off the diagonal
   (`p ≠ q`), dominance over classical binary Pinsker `2 * (p - q) ^ 2`, and event data-processing
   contraction against `InformationTheory.klDiv`.
2. **Fedotov–Harremoës–Topsøe's eighth-order refined Pinsker inequality**
   (`InformationTheory.fedotovPinskerPoly`), proving
   `2 * (p - q) ^ 2 + 4 / 9 * (p - q) ^ 4 + 32 / 135 * (p - q) ^ 6 + 7072 / 42525 * (p - q) ^ 8 ≤
   binaryKLDiv p q`, event and total-variation contractions
   `1 / 2 * V ^ 2 + 1 / 36 * V ^ 4 + 1 / 270 * V ^ 6 + 221 / 340200 * V ^ 8 ≤ klDiv μ ν` for
   `V = tvDist μ ν`, sharpness of the eighth-degree coefficient `7072 / 42525`, and a concrete
   Bernoulli witness on `Bool`.

## Main declarations

* `InformationTheory.binaryKL_eq_ofReal_binaryKLDiv`,
  `InformationTheory.toReal_binaryKL_eq_binaryKLDiv`: interior bridge between `binaryKL` on
  `unitInterval` and `binaryKLDiv` on `ℝ`.
* `InformationTheory.massartKLBound`, `InformationTheory.massartKLBound_def`,
  `InformationTheory.massartKLBound_self`, `InformationTheory.massartKLBound_one_sub`,
  `InformationTheory.massartKLBound_nonneg`, `InformationTheory.massartKLBound_pos_of_ne`,
  `InformationTheory.two_mul_sq_sub_le_massartKLBound`: Massart's rational binary lower bound and
  its algebraic and positivity properties.
* `InformationTheory.massartKLBound_lt_binaryKLDiv`,
  `InformationTheory.massartKLBound_le_binaryKLDiv`,
  `InformationTheory.ofReal_massartKLBound_le_binaryKL`,
  `InformationTheory.ofReal_massartKLBound_measureReal_le_klDiv`,
  `InformationTheory.massartKLBound_measureReal_le_toReal_klDiv`: strict and non-strict Massart
  binary relative-entropy bounds and measurable-event contractions.
* `InformationTheory.fedotovPinskerPoly`, `InformationTheory.fedotovPinskerPoly_def`,
  `InformationTheory.fedotovPinskerPoly_zero`, `InformationTheory.fedotovPinskerPoly_neg`,
  `InformationTheory.fedotovPinskerPoly_abs`, `InformationTheory.fedotovPinskerPoly_nonneg`,
  `InformationTheory.two_mul_sq_le_fedotovPinskerPoly`,
  `InformationTheory.strictMonoOn_fedotovPinskerPoly`,
  `InformationTheory.monotoneOn_fedotovPinskerPoly`: Fedotov–Harremoës–Topsøe octic polynomial.
* `InformationTheory.fedotovPinskerPoly_sub_le_binaryKLDiv`,
  `InformationTheory.ofReal_fedotovPinskerPoly_sub_le_binaryKL`,
  `InformationTheory.ofReal_fedotovPinskerPoly_measureReal_sub_le_klDiv`,
  `InformationTheory.fedotovPinskerPoly_measureReal_sub_le_toReal_klDiv`,
  `InformationTheory.ofReal_fedotovPinskerPoly_half_tvDist_le_klDiv`,
  `InformationTheory.ofReal_fedotovPinsker_tvDist_le_klDiv`,
  `InformationTheory.fedotovPinsker_tvDist_le_toReal_klDiv`: eighth-order refined Pinsker
  inequalities in binary, event, and total-variation forms.
* `InformationTheory.exists_lt_fedotovPinskerPoly_of_gt`,
  `InformationTheory.exists_bernoulliMeasure_refinedPinsker_witness`: sharpness of the octic
  coefficient `7072 / 42525` and concrete Bernoulli witness on `Bool`.

## References

* Henry W J Reeve, *A short proof of the Dvoretzky--Kiefer--Wolfowitz--Massart inequality*,
  arXiv:2403.16651 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Interior bridge between `binaryKL` and `binaryKLDiv` -/

section BinaryBridge

/-- For `p, q : unitInterval` with `0 < (q : ℝ) < 1`, `binaryKL p q` equals
`ENNReal.ofReal (binaryKLDiv p q)`. -/
theorem binaryKL_eq_ofReal_binaryKLDiv (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryKL p q = ENNReal.ofReal (binaryKLDiv p q) := by
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1, binaryKLDiv_def]

/-- For `p, q : unitInterval` with `0 < (q : ℝ) < 1`, the real value `(binaryKL p q).toReal`
equals `binaryKLDiv p q`. -/
theorem toReal_binaryKL_eq_binaryKLDiv (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (binaryKL p q).toReal = binaryKLDiv p q := by
  rw [binaryKL_eq_ofReal_binaryKLDiv p hq0 hq1,
    ENNReal.toReal_ofReal (binaryKLDiv_nonneg ⟨p.property.1, p.property.2⟩ ⟨hq0, hq1⟩)]

end BinaryBridge

/-! ### Massart's variance-sensitive rational binary lower bound -/

section MassartBound

/-- Massart's variance-sensitive rational binary lower bound
`(p - q) ^ 2 / (2 * ((p + 2 * q) / 3) * (1 - (p + 2 * q) / 3))` on `binaryKLDiv p q`, evaluating
the Bernoulli variance denominator at the convex combination `(p + 2 * q) / 3` (taking value `0`
at `(0, 0)` and `(1, 1)` by field division). -/
noncomputable def massartKLBound (p q : ℝ) : ℝ :=
  (p - q) ^ 2 / (2 * ((p + 2 * q) / 3) * (1 - (p + 2 * q) / 3))

/-- Definitional formula for `massartKLBound`. -/
theorem massartKLBound_def (p q : ℝ) :
    massartKLBound p q =
      (p - q) ^ 2 / (2 * ((p + 2 * q) / 3) * (1 - (p + 2 * q) / 3)) := by rfl

@[simp, grind =]
theorem massartKLBound_self (p : ℝ) : massartKLBound p p = 0 := by
  simp [massartKLBound_def]

/-- Reflection invariance of `massartKLBound` under `(p, q) ↦ (1 - p, 1 - q)`. -/
theorem massartKLBound_one_sub (p q : ℝ) :
    massartKLBound (1 - p) (1 - q) = massartKLBound p q := by
  rw [massartKLBound_def, massartKLBound_def]
  congr 1 <;> ring

/-- Nonnegativity of `massartKLBound p q` for `p, q ∈ Set.Icc 0 1`. -/
theorem massartKLBound_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ massartKLBound p q := by
  rw [massartKLBound_def]
  refine div_nonneg (sq_nonneg _) (mul_nonneg ?_ ?_)
  · linarith [hp.1, hq.1]
  · linarith [hp.2, hq.2]

private lemma massartMean_mem_Ioo {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hne : p ≠ q) : (p + 2 * q) / 3 ∈ Set.Ioo 0 1 := by
  refine ⟨?_, ?_⟩
  · rcases hp.1.eq_or_lt with rfl | hp0
    · have hq0 : 0 < q := lt_of_le_of_ne hq.1 (fun h ↦ hne h)
      linarith
    · linarith [hq.1]
  · rcases hp.2.eq_or_lt with rfl | hp1
    · have hq1 : q < 1 := lt_of_le_of_ne hq.2 hne.symm
      linarith
    · linarith [hq.2]

/-- Strict positivity of `massartKLBound p q` for distinct `p, q ∈ Set.Icc 0 1`. -/
theorem massartKLBound_pos_of_ne {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hne : p ≠ q) : 0 < massartKLBound p q := by
  have hm := massartMean_mem_Ioo hp hq hne
  rw [massartKLBound_def]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (mul_pos (mul_pos (by norm_num) hm.1) (sub_pos.mpr hm.2))

/-- Massart's rational lower bound dominates classical binary Pinsker `2 * (p - q) ^ 2` for all
`p, q ∈ Set.Icc 0 1`. -/
theorem two_mul_sq_sub_le_massartKLBound {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    2 * (p - q) ^ 2 ≤ massartKLBound p q := by
  rcases eq_or_ne p q with rfl | hne
  · simp
  · have hm := massartMean_mem_Ioo hp hq hne
    set m := (p + 2 * q) / 3
    have hden_pos : 0 < 2 * m * (1 - m) := mul_pos (mul_pos (by norm_num) hm.1) (sub_pos.mpr hm.2)
    rw [massartKLBound_def, le_div_iff₀ hden_pos]
    have hden_le : 2 * m * (1 - m) ≤ 1 / 2 := by nlinarith [sq_nonneg (m - 1 / 2)]
    nlinarith [sq_nonneg (p - q)]

private lemma massartKLBound_lt_binaryKLDiv_one_left {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    massartKLBound 1 q < binaryKLDiv 1 q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
  have h2q : 0 < 1 + 2 * q := by linarith [hq.1]
  have hbm : massartKLBound 1 q = 9 * (1 - q) / (4 * (1 + 2 * q)) := by
    rw [massartKLBound_def,
      show 2 * ((1 + 2 * q) / 3) * (1 - (1 + 2 * q) / 3) = 4 * (1 + 2 * q) * (1 - q) / 9 by ring]
    field_simp [h1q, h2q.ne']
  rw [hbm, binaryKLDiv_one_left]
  let g : ℝ → ℝ := fun x ↦ -Real.log x - 9 * (1 - x) / (4 * (1 + 2 * x))
  have hg_deriv : ∀ x ∈ Set.Icc q 1,
      HasDerivAt g (-((4 * x - 11 / 8) ^ 2 + 135 / 64) / (4 * x * (1 + 2 * x) ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := hq.1.trans_le hx.1
    have hx2 : 0 < 1 + 2 * x := by linarith
    have hd1 : HasDerivAt (fun u ↦ -Real.log u) (-x⁻¹) x := (Real.hasDerivAt_log hx0.ne').neg
    have hd2 : HasDerivAt (fun u ↦ 9 * (1 - u)) (-9) x :=
      (((hasDerivAt_id x).const_sub 1).const_mul 9).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun u ↦ 4 * (1 + 2 * u)) 8 x :=
      ((((hasDerivAt_id x).const_mul 2).const_add 1).const_mul 4).congr_deriv (by ring)
    have hquot := hd2.div hd3 (mul_pos (by norm_num : (0 : ℝ) < 4) hx2).ne'
    refine (hd1.sub hquot).congr_deriv ?_
    field_simp [hx0.ne', hx2.ne']
    ring
  have hanti : StrictAntiOn g (Set.Icc q 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc q 1)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hx0 : 0 < x := hq.1.trans hx.1
    have hx2 : 0 < 1 + 2 * x := by linarith
    have hnum : 0 < (4 * x - 11 / 8) ^ 2 + 135 / 64 := by positivity
    have hden : 0 < 4 * x * (1 + 2 * x) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden
  have hlt : g 1 < g q := hanti ⟨le_rfl, hq.2.le⟩ ⟨hq.2.le, le_rfl⟩ hq.2
  dsimp [g] at hlt
  linarith [Real.log_one]

private lemma massartKLBound_lt_binaryKLDiv_of_lt_of_lt_one {z q : ℝ}
    (hz : z ∈ Set.Ioo 0 1) (hq0 : 0 < q) (hqz : q < z) :
    massartKLBound z q < binaryKLDiv z q := by
  set η := z - q
  have hη_pos : 0 < η := sub_pos.mpr hqz
  let f : ℝ → ℝ := fun t ↦ binaryKLDiv z (z - t) - massartKLBound z (z - t)
  have hf_deriv : ∀ t ∈ Set.Icc 0 η, HasDerivAt f
      (t ^ 3 * ((4 * t + 21 / 8 * (1 - 2 * z)) ^ 2 + 9 / 64 * (15 + 4 * z * (1 - z))) /
        ((3 * z - 2 * t) ^ 2 * (3 + 2 * t - 3 * z) ^ 2 * (z - t) * (1 + t - z))) t := by
    intro t ht
    have hzt : 0 < z - t := by dsimp [η] at ht; linarith [ht.2]
    have h1zt : 0 < 1 + t - z := by linarith [hz.2, ht.1]
    have h3z : 0 < 3 * z - 2 * t := by linarith [ht.1]
    have h31z : 0 < 3 + 2 * t - 3 * z := by linarith [hz.2, ht.1]
    have hf_eq : ∀ u, z - u ≠ 0 → 1 - (z - u) ≠ 0 →
        f u = z * Real.log z - z * Real.log (z - u) +
          (1 - z) * Real.log (1 - z) - (1 - z) * Real.log (1 + u - z) -
          9 * u ^ 2 / (2 * (3 * z - 2 * u) * (3 + 2 * u - 3 * z)) := by
      intro u hu1 hu2
      dsimp [f]
      rw [binaryKLDiv_def, massartKLBound_def, Real.log_div hz.1.ne' hu1,
        Real.log_div (sub_pos.mpr hz.2).ne' hu2, show 1 - (z - u) = 1 + u - z by ring]
      have hden_eq : 2 * ((z + 2 * (z - u)) / 3) * (1 - (z + 2 * (z - u)) / 3) =
          2 * (3 * z - 2 * u) * (3 + 2 * u - 3 * z) / 9 := by ring
      rw [show z - (z - u) = u by ring, hden_eq, div_div_eq_mul_div]
      ring
    let F : ℝ → ℝ := fun u ↦ z * Real.log z - z * Real.log (z - u) +
      (1 - z) * Real.log (1 - z) - (1 - z) * Real.log (1 + u - z) -
      9 * u ^ 2 / (2 * (3 * z - 2 * u) * (3 + 2 * u - 3 * z))
    have hlog1 : HasDerivAt (fun u ↦ z * Real.log (z - u)) (z * (-(z - t)⁻¹)) t := by
      have hsub : HasDerivAt (fun u ↦ z - u) (-1) t :=
        ((hasDerivAt_id t).const_sub z).congr_deriv (by ring)
      exact ((hsub.log hzt.ne').const_mul z).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun u ↦ (1 - z) * Real.log (1 + u - z))
        ((1 - z) * (1 + t - z)⁻¹) t := by
      have hadd : HasDerivAt (fun u ↦ 1 + u - z) 1 t :=
        (((hasDerivAt_id t).const_add 1).sub_const z).congr_deriv (by ring)
      exact ((hadd.log h1zt.ne').const_mul (1 - z)).congr_deriv (by ring)
    have hnum_d : HasDerivAt (fun u ↦ 9 * u ^ 2) (18 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul 9).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun u ↦ 2 * (3 * z - 2 * u) * (3 + 2 * u - 3 * z))
        (24 * z - 16 * t - 12) t := by
      have hd_a : HasDerivAt (fun u ↦ 2 * (3 * z - 2 * u)) (-4) t :=
        ((((hasDerivAt_id t).const_mul 2).const_sub (3 * z)).const_mul 2).congr_deriv (by ring)
      have hd_b : HasDerivAt (fun u ↦ 3 + 2 * u - 3 * z) 2 t :=
        ((((hasDerivAt_id t).const_mul 2).const_add 3).sub_const (3 * z)).congr_deriv (by ring)
      exact (hd_a.mul hd_b).congr_deriv (by ring)
    have hden_ne : 2 * (3 * z - 2 * t) * (3 + 2 * t - 3 * z) ≠ 0 := by positivity
    have hF_deriv : HasDerivAt F
        (t ^ 3 * ((4 * t + 21 / 8 * (1 - 2 * z)) ^ 2 + 9 / 64 * (15 + 4 * z * (1 - z))) /
          ((3 * z - 2 * t) ^ 2 * (3 + 2 * t - 3 * z) ^ 2 * (z - t) * (1 + t - z))) t := by
      have hmain := (((hasDerivAt_const t (z * Real.log z)).sub hlog1).add
        (hasDerivAt_const t ((1 - z) * Real.log (1 - z)))).sub hlog2
      refine (hmain.sub (hnum_d.div hden_d hden_ne)).congr_deriv ?_
      have h1 : 0 - z * -(z - t)⁻¹ + 0 - (1 - z) * (1 + t - z)⁻¹ =
          z / (z - t) - (1 - z) / (1 + t - z) := by ring
      change (0 - z * -(z - t)⁻¹ + 0 - (1 - z) * (1 + t - z)⁻¹) -
          (18 * t * (2 * (3 * z - 2 * t) * (3 + 2 * t - 3 * z)) -
            9 * t ^ 2 * (24 * z - 16 * t - 12)) /
            (2 * (3 * z - 2 * t) * (3 + 2 * t - 3 * z)) ^ 2 = _
      rw [h1, div_sub_div _ _ hzt.ne' h1zt.ne',
        div_sub_div _ _ (mul_ne_zero hzt.ne' h1zt.ne') (pow_ne_zero 2 hden_ne),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hzt.ne' h1zt.ne') (pow_ne_zero 2 hden_ne))
          (by positivity)]
      ring
    refine hF_deriv.congr_of_eventuallyEq ?_
    have hev1 : ∀ᶠ u in nhds t, 0 < z - u :=
      (continuous_const.sub continuous_id).continuousAt.eventually (Ioi_mem_nhds hzt)
    have hev2 : ∀ᶠ u in nhds t, 0 < 1 - (z - u) :=
      (continuous_const.sub (continuous_const.sub continuous_id)).continuousAt.eventually
        (Ioi_mem_nhds (by dsimp; linarith))
    filter_upwards [hev1, hev2] with u hu1 hu2 using hf_eq u hu1.ne' hu2.ne'
  have hmono : StrictMonoOn f (Set.Icc 0 η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 η)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hf_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have hz0 : 0 < z := hz.1
    have ht0 : 0 < t := ht.1
    have hzt : 0 < z - t := by dsimp [η] at ht; linarith [ht.2]
    have h1zt : 0 < 1 + t - z := by linarith [hz.2, ht.1]
    have h3z : 0 < 3 * z - 2 * t := by linarith
    have h31z : 0 < 3 + 2 * t - 3 * z := by linarith [hz.2]
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have hquad : 0 < (4 * t + 21 / 8 * (1 - 2 * z)) ^ 2 + 9 / 64 * (15 + 4 * z * (1 - z)) := by
      positivity
    have hnum : 0 < t ^ 3 *
        ((4 * t + 21 / 8 * (1 - 2 * z)) ^ 2 + 9 / 64 * (15 + 4 * z * (1 - z))) :=
      mul_pos (pow_pos ht0 3) hquad
    have hden : 0 < (3 * z - 2 * t) ^ 2 * (3 + 2 * t - 3 * z) ^ 2 * (z - t) * (1 + t - z) := by
      positivity
    exact div_pos hnum hden
  have hlt : f 0 < f η := hmono ⟨le_rfl, hη_pos.le⟩ ⟨hη_pos.le, le_rfl⟩ hη_pos
  have hf0 : f 0 = 0 := by simp [f]
  have hfη : f η = binaryKLDiv z q - massartKLBound z q := by
    dsimp [f, η]; rw [sub_sub_cancel]
  linarith

/-- **Strict Massart binary relative-entropy lower bound**: for `p ∈ Set.Icc 0 1` and
`q ∈ Set.Ioo 0 1` with `p ≠ q`, `massartKLBound p q < binaryKLDiv p q`. -/
theorem massartKLBound_lt_binaryKLDiv {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hne : p ≠ q) : massartKLBound p q < binaryKLDiv p q := by
  have haux : ∀ {a b : ℝ}, a ∈ Set.Icc 0 1 → b ∈ Set.Ioo 0 1 → b < a →
      massartKLBound a b < binaryKLDiv a b := by
    intro a b ha hb hba
    rcases ha.2.eq_or_lt with rfl | ha1
    · exact massartKLBound_lt_binaryKLDiv_one_left hb
    · exact massartKLBound_lt_binaryKLDiv_of_lt_of_lt_one ⟨hb.1.trans hba, ha1⟩ hb.1 hba
  rcases lt_or_gt_of_ne hne with hpq | hqp
  · rw [← massartKLBound_one_sub p q, ← binaryKLDiv_one_sub p q]
    exact haux ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩
      ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩ (by linarith)
  · exact haux hp hq hqp

/-- **Massart's variance-sensitive rational binary lower bound**: for all `p ∈ Set.Icc 0 1` and
`q ∈ Set.Ioo 0 1`, `massartKLBound p q ≤ binaryKLDiv p q`. -/
theorem massartKLBound_le_binaryKLDiv {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    massartKLBound p q ≤ binaryKLDiv p q := by
  rcases eq_or_ne p q with rfl | hne
  · simp
  · exact (massartKLBound_lt_binaryKLDiv hp hq hne).le

private lemma ofReal_le_binaryKL_of_le_binaryKLDiv {B : ℝ → ℝ → ℝ}
    (hdiag : ∀ x : ℝ, B x x ≤ 0)
    (hle : ∀ {a b : ℝ}, a ∈ Set.Icc 0 1 → b ∈ Set.Ioo 0 1 → B a b ≤ binaryKLDiv a b)
    (p q : unitInterval) : ENNReal.ofReal (B p q) ≤ binaryKL p q := by
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · rw [show q = 0 from Subtype.ext hq0.symm, binaryKL_zero_right]
    split_ifs with hp0
    · subst hp0; exact (ENNReal.ofReal_eq_zero.mpr (hdiag _)).le
    · exact le_top
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
    · rw [show q = 1 from Subtype.ext hq1, binaryKL_one_right]
      split_ifs with hp1
      · subst hp1; exact (ENNReal.ofReal_eq_zero.mpr (hdiag _)).le
      · exact le_top
    · rw [binaryKL_eq_ofReal_binaryKLDiv p hq0 hq1]
      exact ENNReal.ofReal_le_ofReal (hle ⟨p.property.1, p.property.2⟩ ⟨hq0, hq1⟩)

/-- Extended-nonnegative form of Massart's rational binary lower bound on `unitInterval`:
`ENNReal.ofReal (massartKLBound p q) ≤ binaryKL p q` for all `p, q : unitInterval`. -/
theorem ofReal_massartKLBound_le_binaryKL (p q : unitInterval) :
    ENNReal.ofReal (massartKLBound p q) ≤ binaryKL p q :=
  ofReal_le_binaryKL_of_le_binaryKLDiv (fun x ↦ (massartKLBound_self x).le)
    massartKLBound_le_binaryKLDiv p q

/-- **Massart event data-processing contraction (`ℝ≥0∞` form)**: for any probability measures
`μ, ν` and any measurable event `s`, `ENNReal.ofReal (massartKLBound (μ.real s) (ν.real s))` is at
most `klDiv μ ν`. -/
theorem ofReal_massartKLBound_measureReal_le_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (massartKLBound (μ.real s) (ν.real s)) ≤ klDiv μ ν :=
  (ofReal_massartKLBound_le_binaryKL ⟨μ.real s, by simp⟩ ⟨ν.real s, by simp⟩).trans
    (binaryKL_measureReal_le_klDiv μ ν hs)

/-- **Massart event data-processing contraction (`ℝ` form)**: for probability measures `μ, ν` with
`klDiv μ ν ≠ ∞` and any measurable event `s`,
`massartKLBound (μ.real s) (ν.real s) ≤ (klDiv μ ν).toReal`. -/
theorem massartKLBound_measureReal_le_toReal_klDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) (hfin : klDiv μ ν ≠ ∞) :
    massartKLBound (μ.real s) (ν.real s) ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_massartKLBound_measureReal_le_klDiv μ ν hs)

end MassartBound

/-! ### Fedotov–Harremoës–Topsøe eighth-order refined Pinsker inequality -/

section FedotovPinsker

/-- The Fedotov–Harremoës–Topsøe octic Pinsker polynomial
`2 * η ^ 2 + 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + 7072 / 42525 * η ^ 8`. -/
noncomputable def fedotovPinskerPoly (η : ℝ) : ℝ :=
  2 * η ^ 2 + 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + 7072 / 42525 * η ^ 8

/-- Definitional formula for `fedotovPinskerPoly`. -/
theorem fedotovPinskerPoly_def (η : ℝ) :
    fedotovPinskerPoly η =
      2 * η ^ 2 + 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + 7072 / 42525 * η ^ 8 := by rfl

@[simp, grind =]
theorem fedotovPinskerPoly_zero : fedotovPinskerPoly 0 = 0 := by
  norm_num [fedotovPinskerPoly_def]

@[simp, grind =]
theorem fedotovPinskerPoly_neg (η : ℝ) : fedotovPinskerPoly (-η) = fedotovPinskerPoly η := by
  rw [fedotovPinskerPoly_def, fedotovPinskerPoly_def]; ring

/-- Even symmetry `fedotovPinskerPoly |η| = fedotovPinskerPoly η`. -/
theorem fedotovPinskerPoly_abs (η : ℝ) : fedotovPinskerPoly |η| = fedotovPinskerPoly η := by
  rcases abs_choice η with h | h <;> simp [h]

/-- Nonnegativity of `fedotovPinskerPoly η` for all `η : ℝ`. -/
theorem fedotovPinskerPoly_nonneg (η : ℝ) : 0 ≤ fedotovPinskerPoly η := by
  rw [fedotovPinskerPoly_def]; positivity

/-- Dominance over the classical quadratic Pinsker term `2 * η ^ 2 ≤ fedotovPinskerPoly η`. -/
theorem two_mul_sq_le_fedotovPinskerPoly (η : ℝ) : 2 * η ^ 2 ≤ fedotovPinskerPoly η := by
  rw [fedotovPinskerPoly_def]; linarith [
    show (0 : ℝ) ≤ 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + 7072 / 42525 * η ^ 8 by positivity]

/-- Strict monotonicity of `fedotovPinskerPoly` on `Set.Ici 0`. -/
theorem strictMonoOn_fedotovPinskerPoly : StrictMonoOn fedotovPinskerPoly (Set.Ici 0) := by
  intro a ha b hb hab
  rw [fedotovPinskerPoly_def, fedotovPinskerPoly_def]
  linarith [pow_lt_pow_left₀ hab ha (by norm_num : 2 ≠ 0),
    pow_lt_pow_left₀ hab ha (by norm_num : 4 ≠ 0),
    pow_lt_pow_left₀ hab ha (by norm_num : 6 ≠ 0),
    pow_lt_pow_left₀ hab ha (by norm_num : 8 ≠ 0)]

/-- Monotonicity of `fedotovPinskerPoly` on `Set.Ici 0`. -/
theorem monotoneOn_fedotovPinskerPoly : MonotoneOn fedotovPinskerPoly (Set.Ici 0) :=
  strictMonoOn_fedotovPinskerPoly.monotoneOn

private noncomputable def fedotovPsi (t : ℝ) : ℝ :=
  Real.log ((Real.exp (2 * t) - 1) / (2 * t)) + 2 * t / (Real.exp (2 * t) - 1) - 1

private noncomputable def fedotovTilt (η : ℝ) : ℝ :=
  2 * η + 8 / 9 * η ^ 3 + 32 / 45 * η ^ 5 + 28288 / 42525 * η ^ 7

private lemma variational_cgf_le_binaryKLDiv {p q t : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) (ht : 0 < t) :
    2 * t * (p - q) - fedotovPsi t ≤ binaryKLDiv p q := by
  have hq0 : 0 < q := hq.1
  have hexp_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hexp_sub : 0 < Real.exp (2 * t) - 1 := sub_pos.mpr hexp_gt
  set D := 1 - q + q * Real.exp (2 * t)
  have hD_eq : D = 1 + q * (Real.exp (2 * t) - 1) := by dsimp [D]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  set s := q * Real.exp (2 * t) / D
  have hs0 : 0 < s := div_pos (mul_pos hq.1 (Real.exp_pos _)) hD_pos
  have hs1 : s < 1 := by
    dsimp [s]; rw [div_lt_one hD_pos]; dsimp [D]; linarith [hq.2]
  have hkl_nonneg : 0 ≤ binaryKLDiv p s := binaryKLDiv_nonneg hp ⟨hs0, hs1⟩
  have h1s_eq : 1 - s = (1 - q) / D := by
    dsimp [s]; field_simp [hD_pos.ne']; dsimp [D]; ring
  have hdiff : binaryKLDiv p q - binaryKLDiv p s = 2 * t * p - Real.log D := by
    rw [binaryKLDiv_def, binaryKLDiv_def, h1s_eq]
    have hp_term : p * Real.log (p / q) - p * Real.log (p / s) =
        p * (2 * t - Real.log D) := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · have hps : p / s ≠ 0 := div_ne_zero hp0 hs0.ne'
        have hpq : p / q ≠ 0 := div_ne_zero hp0 hq.1.ne'
        rw [← mul_sub, ← Real.log_div hpq hps,
          show (p / q) / (p / s) = Real.exp (2 * t) / D by
            dsimp [s]; field_simp [hp0, hq.1.ne', hD_pos.ne'],
          Real.log_div (Real.exp_pos _).ne' hD_pos.ne', Real.log_exp]
    have h1p_term : (1 - p) * Real.log ((1 - p) / (1 - q)) -
        (1 - p) * Real.log ((1 - p) / ((1 - q) / D)) = -(1 - p) * Real.log D := by
      rcases eq_or_ne p 1 with rfl | hp1
      · simp
      · have h1p0 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
        have h1q0 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
        rw [← mul_sub, ← Real.log_div (div_ne_zero h1p0 h1q0)
          (div_ne_zero h1p0 (div_ne_zero h1q0 hD_pos.ne')),
          show ((1 - p) / (1 - q)) / ((1 - p) / ((1 - q) / D)) = D⁻¹ by
            field_simp [h1p0, h1q0, hD_pos.ne'],
          Real.log_inv]
        ring
    linarith
  set u := 2 * t * D / (Real.exp (2 * t) - 1)
  have hu_pos : 0 < u := div_pos (mul_pos (by linarith) hD_pos) hexp_sub
  have hlog_u := Real.log_le_sub_one_of_pos hu_pos
  have hlog_split : Real.log u = Real.log D - Real.log ((Real.exp (2 * t) - 1) / (2 * t)) := by
    have h2t : 2 * t ≠ 0 := by linarith
    rw [show u = D / ((Real.exp (2 * t) - 1) / (2 * t)) by
      dsimp [u]; field_simp [h2t, hexp_sub.ne'],
      Real.log_div hD_pos.ne' (div_pos hexp_sub (by linarith)).ne']
  have hu_expand : u = 2 * t / (Real.exp (2 * t) - 1) + 2 * t * q := by
    dsimp [u]; rw [hD_eq]; field_simp [hexp_sub.ne']
  rw [hlog_split, hu_expand] at hlog_u
  rw [fedotovPsi]
  linarith

private lemma exp_two_mul_add_nonneg_of_deriv {P Q P' Q' : ℝ → ℝ}
    (hP : ∀ x, HasDerivAt P (P' x) x) (hQ : ∀ x, HasDerivAt Q (Q' x) x)
    (h0 : P 0 + Q 0 = 0)
    (hderiv : ∀ x ≥ 0, 0 ≤ Real.exp (2 * x) * (2 * P x + P' x) + Q' x)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (2 * t) * P t + Q t := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (2 * x) * P x + Q x
  have hg_deriv : ∀ x, HasDerivAt g (Real.exp (2 * x) * (2 * P x + P' x) + Q' x) x := fun x ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (2 * u)) (Real.exp (2 * x) * 2) x :=
      (Real.hasDerivAt_exp (2 * x)).comp x (by simpa using (hasDerivAt_id x).const_mul 2)
    exact ((hexp.mul (hP x)).add (hQ x)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hg_deriv x).deriv]; exact hderiv x (interior_subset hx)
  have hg0 : g 0 = 0 := by dsimp [g]; simp [h0]
  exact hg0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

private def deg5 (a₅ a₄ a₃ a₂ a₁ a₀ x : ℝ) : ℝ :=
  a₅ * x ^ 5 + a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀

private lemma hasDerivAt_deg5 (a₅ a₄ a₃ a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (deg5 a₅ a₄ a₃ a₂ a₁ a₀)
      (5 * a₅ * x ^ 4 + 4 * a₄ * x ^ 3 + 3 * a₃ * x ^ 2 + 2 * a₂ * x + a₁) x := by
  unfold deg5
  exact (((((((hasDerivAt_pow 5 x).const_mul a₅).add ((hasDerivAt_pow 4 x).const_mul a₄)).add
    ((hasDerivAt_pow 3 x).const_mul a₃)).add ((hasDerivAt_pow 2 x).const_mul a₂)).add
    ((hasDerivAt_id x).const_mul a₁)).add (hasDerivAt_const x a₀)).congr_deriv (by ring)

private lemma langevin_c4_le_coth_sub_inv {t : ℝ} (ht : 0 < t) :
    (315 * t + 14 * t ^ 3) / (945 + 105 * t ^ 2 + t ^ 4) ≤
      (Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) - 1 / t := by
  have hf5 : ∀ x ≥ 0, 0 ≤ Real.exp (2 * x) * deg5 32 (-80) 160 (-240) 240 (-120) x +
      deg5 0 0 0 0 0 120 x := fun x hx ↦
    exp_two_mul_add_nonneg_of_deriv (hasDerivAt_deg5 32 (-80) 160 (-240) 240 (-120))
      (hasDerivAt_deg5 0 0 0 0 0 120) (by norm_num [deg5])
      (fun u hu ↦ by
        rw [show Real.exp (2 * u) * (2 * deg5 32 (-80) 160 (-240) 240 (-120) u +
          (5 * 32 * u ^ 4 + 4 * (-80) * u ^ 3 + 3 * 160 * u ^ 2 + 2 * (-240) * u + 240)) +
          (5 * 0 * u ^ 4 + 4 * 0 * u ^ 3 + 3 * 0 * u ^ 2 + 2 * 0 * u + 0) =
          64 * u ^ 5 * Real.exp (2 * u) by unfold deg5; ring]
        positivity) hx
  have hf4 : ∀ x ≥ 0, 0 ≤ Real.exp (2 * x) * deg5 16 (-80) 240 (-480) 600 (-360) x +
      deg5 0 0 0 0 120 360 x := fun x hx ↦
    exp_two_mul_add_nonneg_of_deriv (hasDerivAt_deg5 16 (-80) 240 (-480) 600 (-360))
      (hasDerivAt_deg5 0 0 0 0 120 360) (by norm_num [deg5])
      (fun u hu ↦ by convert hf5 u hu using 1; unfold deg5; ring) hx
  have hf3 : ∀ x ≥ 0, 0 ≤ Real.exp (2 * x) * deg5 8 (-60) 240 (-600) 900 (-630) x +
      deg5 0 0 0 60 360 630 x := fun x hx ↦
    exp_two_mul_add_nonneg_of_deriv (hasDerivAt_deg5 8 (-60) 240 (-600) 900 (-630))
      (hasDerivAt_deg5 0 0 0 60 360 630) (by norm_num [deg5])
      (fun u hu ↦ by convert hf4 u hu using 1; unfold deg5; ring) hx
  have hf2 : ∀ x ≥ 0, 0 ≤ Real.exp (2 * x) * deg5 4 (-40) 200 (-600) 1050 (-840) x +
      deg5 0 0 20 180 630 840 x := fun x hx ↦
    exp_two_mul_add_nonneg_of_deriv (hasDerivAt_deg5 4 (-40) 200 (-600) 1050 (-840))
      (hasDerivAt_deg5 0 0 20 180 630 840) (by norm_num [deg5])
      (fun u hu ↦ by convert hf3 u hu using 1; unfold deg5; ring) hx
  have hf1 : ∀ x ≥ 0, 0 ≤ Real.exp (2 * x) * deg5 2 (-25) 150 (-525) 1050 (-945) x +
      deg5 0 5 60 315 840 945 x := fun x hx ↦
    exp_two_mul_add_nonneg_of_deriv (hasDerivAt_deg5 2 (-25) 150 (-525) 1050 (-945))
      (hasDerivAt_deg5 0 5 60 315 840 945) (by norm_num [deg5])
      (fun u hu ↦ by convert hf2 u hu using 1; unfold deg5; ring) hx
  have hf0 : 0 ≤ Real.exp (2 * t) * deg5 1 (-15) 105 (-420) 945 (-945) t +
      deg5 1 15 105 420 945 945 t :=
    exp_two_mul_add_nonneg_of_deriv (hasDerivAt_deg5 1 (-15) 105 (-420) 945 (-945))
      (hasDerivAt_deg5 1 15 105 420 945 945) (by norm_num [deg5])
      (fun u hu ↦ by convert hf1 u hu using 1; unfold deg5; ring) ht.le
  have hexp_sub : 0 < Real.exp (2 * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hD_pos : 0 < 945 + 105 * t ^ 2 + t ^ 4 := by positivity
  have hdiff_eq : ((Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) - 1 / t) -
      (315 * t + 14 * t ^ 3) / (945 + 105 * t ^ 2 + t ^ 4) =
      (Real.exp (2 * t) * deg5 1 (-15) 105 (-420) 945 (-945) t + deg5 1 15 105 420 945 945 t) /
      (t * (Real.exp (2 * t) - 1) * (945 + 105 * t ^ 2 + t ^ 4)) := by
    unfold deg5; field_simp [ht.ne', hexp_sub.ne', hD_pos.ne']; ring
  linarith [show 0 ≤ ((Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) - 1 / t) -
      (315 * t + 14 * t ^ 3) / (945 + 105 * t ^ 2 + t ^ 4) from
    hdiff_eq ▸ div_nonneg hf0 (by positivity)]

private lemma hasDerivAt_fedotovPsi {t : ℝ} (ht : 0 < t) :
    HasDerivAt fedotovPsi
      (t * (1 - ((Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) - 1 / t) ^ 2)) t := by
  have hexp_sub : 0 < Real.exp (2 * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have h2t : 0 < 2 * t := by linarith
  have hd_exp : HasDerivAt (fun u ↦ Real.exp (2 * u) - 1) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using
      ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).sub_const 1
  have hd_2t : HasDerivAt (fun u ↦ 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hd_log := (Real.hasDerivAt_log (div_pos hexp_sub h2t).ne').comp t (hd_exp.div hd_2t h2t.ne')
  refine ((hd_log.add (hd_2t.div hd_exp hexp_sub.ne')).sub_const 1).congr_deriv ?_
  field_simp [ht.ne', hexp_sub.ne']; ring

private lemma fedotovPsi_deriv_le_pade {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 ≤ 26) :
    t * (1 - ((Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) - 1 / t) ^ 2) ≤
      t * (4725 + 735 * t ^ 2 + 17 * t ^ 4) / (4725 + 1260 * t ^ 2 + 87 * t ^ 4) := by
  set c4 := (315 * t + 14 * t ^ 3) / (945 + 105 * t ^ 2 + t ^ 4)
  have hsq : c4 ^ 2 ≤ ((Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) - 1 / t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (langevin_c4_le_coth_sub_inv ht) 2
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) ht.le).trans ?_
  set D := 945 + 105 * t ^ 2 + t ^ 4
  set N := 315 * t + 14 * t ^ 3
  set B := 4725 + 1260 * t ^ 2 + 87 * t ^ 4
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have h1c4 : 1 - c4 ^ 2 = (D ^ 2 - N ^ 2) / D ^ 2 := by dsimp [c4, D, N]; field_simp [hD_pos.ne']
  rw [h1c4, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hD_pos 2) hB_pos]
  have hid : D ^ 2 * (4725 + 735 * t ^ 2 + 17 * t ^ 4) - (D ^ 2 - N ^ 2) * B =
      t ^ 10 * (1827 - 70 * t ^ 2) := by dsimp [D, N, B]; ring
  nlinarith [ht, hid, mul_nonneg (by positivity : 0 ≤ t ^ 10) (by linarith : 0 ≤ 1827 - 70 * t ^ 2)]

private lemma fedotovTilt_pade_le_two_mul {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    fedotovTilt η * (4725 + 735 * fedotovTilt η ^ 2 + 17 * fedotovTilt η ^ 4) /
        (4725 + 1260 * fedotovTilt η ^ 2 + 87 * fedotovTilt η ^ 4) ≤ 2 * η := by
  set T := fedotovTilt η
  have hB_pos : 0 < 4725 + 1260 * T ^ 2 + 87 * T ^ 4 := by positivity
  rw [div_le_iff₀ hB_pos]
  have hexp : 2 * η * (4725 + 1260 * T ^ 2 + 87 * T ^ 4) -
      T * (4725 + 735 * T ^ 2 + 17 * T ^ 4) =
      765440 / 243 * η ^ 9 + 309942272 / 127575 * η ^ 11 + 2317778944 / 1148175 * η ^ 13 +
      92514254848 / 51667875 * η ^ 15 + 9052909862912 / 5425126875 * η ^ 17 +
      38680653725696 / 48826141875 * η ^ 19 + 233111067557888 / 732392128125 * η ^ 21 +
      4413789738893312 / 230703520359375 * η ^ 23 -
      (133319427503423488 / 692110561078125 * η ^ 25 +
        4736763568140058624 / 31144975248515625 * η ^ 27 +
        292778466694613958656 / 3270222401094140625 * η ^ 29 +
        236038274082169421824 / 5886400321969453125 * η ^ 31 +
        348343629864169897984 / 29432001609847265625 * η ^ 33 +
        307935768799926189817856 / 139066207606528330078125 * η ^ 35) := by
    dsimp [T]; unfold fedotovTilt; ring
  have hpow : ∀ k : ℕ, 9 ≤ k → η ^ k ≤ η ^ 9 := fun k hk ↦ pow_le_pow_of_le_one hη0.le hη1 hk
  linarith [pow_nonneg hη0.le 9, pow_nonneg hη0.le 11, pow_nonneg hη0.le 13, pow_nonneg hη0.le 15,
    pow_nonneg hη0.le 17, pow_nonneg hη0.le 19, pow_nonneg hη0.le 21, pow_nonneg hη0.le 23,
    hpow 25 (by omega), hpow 27 (by omega), hpow 29 (by omega), hpow 31 (by omega),
    hpow 33 (by omega), hpow 35 (by omega)]

private lemma fedotovPsi_le_of_lt_half {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    fedotovPsi t ≤ 2 * t / (1 - 2 * t) := by
  set u := 2 * t
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : 0 < 1 - u := by dsimp [u]; linarith
  have hexp_ge : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hexp_pos : 0 < Real.exp u - 1 := hu0.trans_le hexp_ge
  have hquot_le_one : u / (Real.exp u - 1) ≤ 1 := (div_le_one hexp_pos).mpr hexp_ge
  have h1_sub_le : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hprod_le : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u
        ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_right h1_sub_le (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_sub_le : (Real.exp u - 1) / u ≤ 1 / (1 - u) := by
    rw [div_le_div_iff₀ hu0 hu1]; nlinarith
  have hlog_le : Real.log ((Real.exp u - 1) / u) ≤ Real.log (1 / (1 - u)) :=
    Real.log_le_log (div_pos hexp_pos hu0) hexp_sub_le
  have hlog_bound : Real.log (1 / (1 - u)) ≤ u / (1 - u) := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos hu1)
    have hsub : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [hu1.ne']; ring
    linarith
  rw [fedotovPsi]
  change Real.log ((Real.exp u - 1) / u) + u / (Real.exp u - 1) - 1 ≤ u / (1 - u)
  linarith

private lemma fedotovPinskerPoly_le_variational {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    fedotovPinskerPoly η ≤ 2 * fedotovTilt η * η - fedotovPsi (fedotovTilt η) := by
  let G : ℝ → ℝ := fun x ↦ 2 * fedotovTilt x * x - fedotovPsi (fedotovTilt x) - fedotovPinskerPoly x
  have hT_deriv : ∀ x, HasDerivAt fedotovTilt
      (2 + 8 / 3 * x ^ 2 + 32 / 9 * x ^ 4 + 198016 / 42525 * x ^ 6) x := fun x ↦ by
    unfold fedotovTilt
    exact (((((hasDerivAt_id x).const_mul 2).add
      ((hasDerivAt_pow 3 x).const_mul (8 / 9 : ℝ))).add
      ((hasDerivAt_pow 5 x).const_mul (32 / 45 : ℝ))).add
      ((hasDerivAt_pow 7 x).const_mul (28288 / 42525 : ℝ))).congr_deriv (by ring)
  have hP_deriv : ∀ x, HasDerivAt fedotovPinskerPoly (2 * fedotovTilt x) x := fun x ↦ by
    rw [funext fedotovPinskerPoly_def]; unfold fedotovTilt
    exact (((((hasDerivAt_pow 2 x).const_mul 2).add
      ((hasDerivAt_pow 4 x).const_mul (4 / 9 : ℝ))).add
      ((hasDerivAt_pow 6 x).const_mul (32 / 135 : ℝ))).add
      ((hasDerivAt_pow 8 x).const_mul (7072 / 42525 : ℝ))).congr_deriv (by ring)
  have hT_pos : ∀ x > 0, 0 < fedotovTilt x := fun x hx ↦ by unfold fedotovTilt; positivity
  have hT_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, fedotovTilt x ≤ 5 := fun x hx ↦ by
    unfold fedotovTilt
    linarith [hx.2, pow_le_one₀ hx.1 hx.2 (n := 3), pow_le_one₀ hx.1 hx.2 (n := 5),
      pow_le_one₀ hx.1 hx.2 (n := 7)]
  have hG_deriv_nonneg : ∀ ε > 0, ε ≤ η → G ε ≤ G η := fun ε hε0 hεη ↦ by
    have hG_hd : ∀ x ∈ Set.Icc ε η, HasDerivAt G
        ((2 + 8 / 3 * x ^ 2 + 32 / 9 * x ^ 4 + 198016 / 42525 * x ^ 6) *
          (2 * x - fedotovTilt x *
            (1 - ((Real.exp (2 * fedotovTilt x) + 1) / (Real.exp (2 * fedotovTilt x) - 1) -
              1 / fedotovTilt x) ^ 2))) x := fun x hx ↦ by
      have hd_prod : HasDerivAt (fun u ↦ 2 * fedotovTilt u * u)
          (2 * (2 + 8 / 3 * x ^ 2 + 32 / 9 * x ^ 4 + 198016 / 42525 * x ^ 6) * x +
            2 * fedotovTilt x) x :=
        (((hT_deriv x).const_mul 2).mul (hasDerivAt_id x)).congr_deriv (by dsimp; ring)
      exact ((hd_prod.sub ((hasDerivAt_fedotovPsi (hT_pos x (hε0.trans_le hx.1))).comp x
        (hT_deriv x))).sub (hP_deriv x)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc ε η)
      (fun x hx ↦ (hG_hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hG_hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) ⟨le_rfl, hεη⟩ ⟨hεη, le_rfl⟩ hεη
    rw [interior_Icc] at hx
    rw [(hG_hd x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hx_pos : 0 < x := hε0.trans hx.1
    have hx_le1 : x ≤ 1 := hx.2.le.trans hη1
    have hTx_pos : 0 < fedotovTilt x := hT_pos x hx_pos
    have hTx_sq : fedotovTilt x ^ 2 ≤ 26 := by nlinarith [hT_le x ⟨hx_pos.le, hx_le1⟩]
    have hpade := (fedotovPsi_deriv_le_pade hTx_pos hTx_sq).trans
      (fedotovTilt_pade_le_two_mul hx_pos hx_le1)
    exact mul_nonneg (by positivity) (by linarith)
  have hG_nn : 0 ≤ G η := by
    by_contra hneg; push Not at hneg
    set ε := min (η / 2) (min (1 / 40) (-G η / 48))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    have hε_le_η : ε ≤ η := (min_le_left _ _).trans (by linarith)
    have hε_le_40 : ε ≤ 1 / 40 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_le_G : ε ≤ -G η / 48 := (min_le_right _ _).trans (min_le_right _ _)
    have hε1 : ε ≤ 1 := hε_le_40.trans (by norm_num)
    have hTε_le : fedotovTilt ε ≤ 5 * ε := by
      unfold fedotovTilt
      linarith [pow_le_of_le_one hε_pos.le hε1 (by norm_num : 3 ≠ 0),
        pow_le_of_le_one hε_pos.le hε1 (by norm_num : 5 ≠ 0),
        pow_le_of_le_one hε_pos.le hε1 (by norm_num : 7 ≠ 0)]
    have hTε_pos : 0 < fedotovTilt ε := hT_pos ε hε_pos
    have hTε_lt : fedotovTilt ε < 1 / 2 := by linarith
    have hpsi_le : fedotovPsi (fedotovTilt ε) ≤ 14 * ε := by
      have hden : 0 < 1 - 2 * fedotovTilt ε := by linarith
      exact (fedotovPsi_le_of_lt_half hTε_pos hTε_lt).trans ((div_le_iff₀ hden).mpr (by nlinarith))
    have hpoly_le : fedotovPinskerPoly ε ≤ 4 * ε := by
      rw [fedotovPinskerPoly_def]
      linarith [pow_le_of_le_one hε_pos.le hε1 (by norm_num : 2 ≠ 0),
        pow_le_of_le_one hε_pos.le hε1 (by norm_num : 4 ≠ 0),
        pow_le_of_le_one hε_pos.le hε1 (by norm_num : 6 ≠ 0),
        pow_le_of_le_one hε_pos.le hε1 (by norm_num : 8 ≠ 0)]
    have hGε_ge : -24 * ε ≤ G ε := by
      dsimp [G]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hTε_pos.le) hε_pos.le]
    linarith [hG_deriv_nonneg ε hε_pos hε_le_η]
  dsimp [G] at hG_nn
  linarith

/-- **Fedotov–Harremoës–Topsøe eighth-order refined Pinsker inequality (binary `ℝ` form)**:
for all `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`,
`fedotovPinskerPoly (p - q) ≤ binaryKLDiv p q`. -/
theorem fedotovPinskerPoly_sub_le_binaryKLDiv {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    fedotovPinskerPoly (p - q) ≤ binaryKLDiv p q := by
  have haux : ∀ {a b : ℝ}, a ∈ Set.Icc 0 1 → b ∈ Set.Ioo 0 1 → b < a →
      fedotovPinskerPoly (a - b) ≤ binaryKLDiv a b := by
    intro a b ha hb hba
    set η := a - b
    have hη0 : 0 < η := sub_pos.mpr hba
    have hη1 : η ≤ 1 := by dsimp [η]; linarith [ha.2, hb.1]
    have hT_pos : 0 < fedotovTilt η := by unfold fedotovTilt; positivity
    exact (fedotovPinskerPoly_le_variational hη0 hη1).trans
      (variational_cgf_le_binaryKLDiv ha hb hT_pos)
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rw [show p - q = -((1 - p) - (1 - q)) by ring, fedotovPinskerPoly_neg,
      ← binaryKLDiv_one_sub p q]
    exact haux ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩
      ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩ (by linarith)
  · simp
  · exact haux hp hq hqp

/-- **Fedotov–Harremoës–Topsøe eighth-order refined Pinsker inequality (`unitInterval` form)**:
for all `p, q : unitInterval`, `ENNReal.ofReal (fedotovPinskerPoly (p - q)) ≤ binaryKL p q`. -/
theorem ofReal_fedotovPinskerPoly_sub_le_binaryKL (p q : unitInterval) :
    ENNReal.ofReal (fedotovPinskerPoly ((p : ℝ) - q)) ≤ binaryKL p q :=
  ofReal_le_binaryKL_of_le_binaryKLDiv (B := fun a b ↦ fedotovPinskerPoly (a - b))
    (fun x ↦ by simp) fedotovPinskerPoly_sub_le_binaryKLDiv p q

/-- **Fedotov–Harremoës–Topsøe measurable-event contraction (`ℝ≥0∞` form)**: for any probability
measures `μ, ν` and any measurable event `s`,
`ENNReal.ofReal (fedotovPinskerPoly (μ.real s - ν.real s)) ≤ klDiv μ ν`. -/
theorem ofReal_fedotovPinskerPoly_measureReal_sub_le_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (fedotovPinskerPoly (μ.real s - ν.real s)) ≤ klDiv μ ν :=
  (ofReal_fedotovPinskerPoly_sub_le_binaryKL ⟨μ.real s, by simp⟩ ⟨ν.real s, by simp⟩).trans
    (binaryKL_measureReal_le_klDiv μ ν hs)

/-- **Fedotov–Harremoës–Topsøe measurable-event contraction (`ℝ` form)**: for probability
measures `μ, ν` with `klDiv μ ν ≠ ∞` and any measurable event `s`,
`fedotovPinskerPoly (μ.real s - ν.real s) ≤ (klDiv μ ν).toReal`. -/
theorem fedotovPinskerPoly_measureReal_sub_le_toReal_klDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) (hfin : klDiv μ ν ≠ ∞) :
    fedotovPinskerPoly (μ.real s - ν.real s) ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (ofReal_fedotovPinskerPoly_measureReal_sub_le_klDiv μ ν hs)

/-- **Fedotov–Harremoës–Topsøe total-variation bound via `fedotovPinskerPoly`**: for any
probability measures `μ, ν`, `ENNReal.ofReal (fedotovPinskerPoly (tvDist μ ν / 2)) ≤ klDiv μ ν`. -/
theorem ofReal_fedotovPinskerPoly_half_tvDist_le_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (fedotovPinskerPoly (tvDist μ ν / 2)) ≤ klDiv μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have htv := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub (μ := μ) hs.measurableSet,
    probReal_compl_eq_one_sub (μ := ν) hs.measurableSet] at htv
  have hhalf : tvDist μ ν / 2 = -(μ.real s - ν.real s) := by linarith
  rw [hhalf, fedotovPinskerPoly_neg]
  exact ofReal_fedotovPinskerPoly_measureReal_sub_le_klDiv μ ν hs.measurableSet

/-- **Fedotov–Harremoës–Topsøe eighth-order refined Pinsker inequality (total-variation form)**:
for any probability measures `μ` and `ν` with `V = tvDist μ ν`,
`ENNReal.ofReal (1 / 2 * V ^ 2 + 1 / 36 * V ^ 4 + 1 / 270 * V ^ 6 + 221 / 340200 * V ^ 8) ≤
klDiv μ ν`. -/
theorem ofReal_fedotovPinsker_tvDist_le_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (1 / 2 * tvDist μ ν ^ 2 + 1 / 36 * tvDist μ ν ^ 4 +
      1 / 270 * tvDist μ ν ^ 6 + 221 / 340200 * tvDist μ ν ^ 8) ≤ klDiv μ ν := by
  have heq : 1 / 2 * tvDist μ ν ^ 2 + 1 / 36 * tvDist μ ν ^ 4 +
      1 / 270 * tvDist μ ν ^ 6 + 221 / 340200 * tvDist μ ν ^ 8 =
      fedotovPinskerPoly (tvDist μ ν / 2) := by
    rw [fedotovPinskerPoly_def]; ring
  rw [heq]
  exact ofReal_fedotovPinskerPoly_half_tvDist_le_klDiv μ ν

/-- Real-valued total-variation form of the Fedotov–Harremoës–Topsøe eighth-order refined Pinsker
inequality for probability measures `μ` and `ν` with `klDiv μ ν ≠ ∞`. -/
theorem fedotovPinsker_tvDist_le_toReal_klDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    1 / 2 * tvDist μ ν ^ 2 + 1 / 36 * tvDist μ ν ^ 4 +
      1 / 270 * tvDist μ ν ^ 6 + 221 / 340200 * tvDist μ ν ^ 8 ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_fedotovPinsker_tvDist_le_klDiv μ ν)

/-! ### Sharpness of the octic coefficient `7072 / 42525` and Bernoulli witness -/

private noncomputable def logTaylor8 (x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6 + x ^ 7 / 7 - x ^ 8 / 8

private lemma abs_log_one_add_sub_logTaylor8_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - logTaylor8 x| ≤ 2 / 9 * |x| ^ 9 := by
  have hx_bounds := abs_le.mp hx
  let φ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - logTaylor8 u
  have hφ_hd : ∀ u > (-1 : ℝ), HasDerivAt φ (u ^ 8 / (1 + u)) u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith
    have hd_log : HasDerivAt (fun w ↦ Real.log (1 + w)) (1 / (1 + u)) u :=
      (((hasDerivAt_id u).const_add 1).log h1u.ne').congr_deriv (by dsimp)
    have hd_poly : HasDerivAt logTaylor8
        (1 - u + u ^ 2 - u ^ 3 + u ^ 4 - u ^ 5 + u ^ 6 - u ^ 7) u := by
      unfold logTaylor8
      exact ((((((((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 3 u).div_const 3)).sub ((hasDerivAt_pow 4 u).div_const 4)).add
        ((hasDerivAt_pow 5 u).div_const 5)).sub ((hasDerivAt_pow 6 u).div_const 6)).add
        ((hasDerivAt_pow 7 u).div_const 7)).sub ((hasDerivAt_pow 8 u).div_const 8)).congr_deriv
        (by ring)
    refine (hd_log.sub hd_poly).congr_deriv ?_
    field_simp [h1u.ne']
    ring
  let ψ : ℝ → ℝ := fun u ↦ 2 / 9 * u ^ 9 - φ u
  have hψ_hd : ∀ u > (-1 : ℝ), HasDerivAt ψ (2 * u ^ 8 - u ^ 8 / (1 + u)) u := fun u hu ↦ by
    have hd9 : HasDerivAt (fun w ↦ 2 / 9 * w ^ 9) (2 * u ^ 8) u :=
      ((hasDerivAt_pow 9 u).const_mul (2 / 9 : ℝ)).congr_deriv (by ring)
    exact hd9.sub (hφ_hd u hu)
  have hφ_mono : MonotoneOn φ (Set.Icc (-1 / 2) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) (1 / 2))
      (fun u hu ↦ (hφ_hd u (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu ↦
        (hφ_hd u (by linarith [(interior_subset hu).1])).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu
        rw [(hφ_hd u (by linarith [hu.1])).deriv]
        exact div_nonneg (by positivity) (by linarith [hu.1])
  have hψ_mono : MonotoneOn ψ (Set.Icc (-1 / 2) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) (1 / 2))
      (fun u hu ↦ (hψ_hd u (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu ↦
        (hψ_hd u (by linarith [(interior_subset hu).1])).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu
        rw [(hψ_hd u (by linarith [hu.1])).deriv]
        have h1u : 1 / 2 ≤ 1 + u := by linarith [hu.1]
        have h1u_pos : 0 < 1 + u := by linarith
        rw [sub_nonneg, div_le_iff₀ h1u_pos]
        have hu8 : 0 ≤ u ^ 8 := by positivity
        nlinarith
  have hφ0 : φ 0 = 0 := by simp [φ, logTaylor8]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hx_mem : x ∈ Set.Icc (-1 / 2) (1 / 2) := ⟨by linarith, hx_bounds.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rcases le_or_gt 0 x with hx0 | hx0
  · have h_lo : 0 ≤ φ x := hφ0 ▸ hφ_mono h0_mem hx_mem hx0
    have h_hi : 0 ≤ ψ x := hψ0 ▸ hψ_mono h0_mem hx_mem hx0
    rw [abs_of_nonneg hx0, abs_of_nonneg h_lo]
    dsimp [ψ] at h_hi
    linarith
  · have h_hi : φ x ≤ 0 := hφ0 ▸ hφ_mono hx_mem h0_mem hx0.le
    have h_lo : ψ x ≤ 0 := hψ0 ▸ hψ_mono hx_mem h0_mem hx0.le
    rw [abs_of_neg hx0, abs_of_nonpos h_hi, Odd.neg_pow (by decide : Odd 9)]
    dsimp [ψ] at h_lo
    linarith

/-- **Sharpness of the Fedotov–Harremoës–Topsøe octic coefficient `7072 / 42525`**: for every real
`c > 7072 / 42525`, there exist `p, q ∈ Set.Ioo 0 1` such that `binaryKLDiv p q <
2 * (p - q) ^ 2 + 4 / 9 * (p - q) ^ 4 + 32 / 135 * (p - q) ^ 6 + c * (p - q) ^ 8`. -/
theorem exists_lt_fedotovPinskerPoly_of_gt {c : ℝ} (hc : 7072 / 42525 < c) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      binaryKLDiv p q <
        2 * (p - q) ^ 2 + 4 / 9 * (p - q) ^ 4 + 32 / 135 * (p - q) ^ 6 + c * (p - q) ^ 8 := by
  set δ := c - 7072 / 42525
  have hδ : 0 < δ := sub_pos.mpr hc
  set η := min (1 / 4 : ℝ) (δ / 230)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le4 : η ≤ 1 / 4 := min_le_left _ _
  have hη_leδ : η ≤ δ / 230 := min_le_right _ _
  have hη_le1 : η ≤ 1 := hη_le4.trans (by norm_num)
  set u := 2 / 3 * η - 8 / 135 * η ^ 3
  set v := -(1 / 3 * η) - 8 / 135 * η ^ 3
  set p := 1 / 2 + u
  set q := 1 / 2 + v
  have hη3_le : η ^ 3 ≤ 1 / 16 * η := by
    nlinarith [hη_pos, hη_le4, show η ^ 2 ≤ 1 / 16 by nlinarith]
  have hu_abs : |2 * u| ≤ 2 * η := abs_le.mpr ⟨by dsimp [u]; linarith [pow_pos hη_pos 3],
    by dsimp [u]; linarith [pow_pos hη_pos 3]⟩
  have hv_abs : |2 * v| ≤ η := abs_le.mpr ⟨by dsimp [v]; linarith [pow_pos hη_pos 3],
    by dsimp [v]; linarith [pow_pos hη_pos 3]⟩
  have hu_half : |2 * u| ≤ 1 / 2 := hu_abs.trans (by linarith)
  have hv_half : |2 * v| ≤ 1 / 2 := hv_abs.trans (by linarith)
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [p]; linarith [(abs_le.mp hu_half).1], by dsimp [p]; linarith [(abs_le.mp hu_half).2]⟩
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [q]; linarith [(abs_le.mp hv_half).1], by dsimp [q]; linarith [(abs_le.mp hv_half).2]⟩
  have hpq_sub : p - q = η := by dsimp [p, q, u, v]; ring
  have hlog_pq : Real.log (p / q) ≤
      logTaylor8 (2 * u) - logTaylor8 (2 * v) + 2 / 9 * |2 * u| ^ 9 + 2 / 9 * |2 * v| ^ 9 := by
    have hdiv : p / q = (1 + 2 * u) / (1 + 2 * v) := by dsimp [p, q]; field_simp [hq_mem.1.ne']
    rw [hdiv, Real.log_div (by linarith [(abs_le.mp hu_half).1])
      (by linarith [(abs_le.mp hv_half).1])]
    linarith [(abs_le.mp (abs_log_one_add_sub_logTaylor8_le hu_half)).2,
      (abs_le.mp (abs_log_one_add_sub_logTaylor8_le hv_half)).1]
  have hlog_1pq : Real.log ((1 - p) / (1 - q)) ≤
      logTaylor8 (-(2 * u)) - logTaylor8 (-(2 * v)) +
        2 / 9 * |2 * u| ^ 9 + 2 / 9 * |2 * v| ^ 9 := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq_mem.2
    have hdiv : (1 - p) / (1 - q) = (1 + -(2 * u)) / (1 + -(2 * v)) := by
      dsimp [p, q]; field_simp [h1q.ne']; ring
    rw [hdiv, Real.log_div (by linarith [(abs_le.mp hu_half).2])
      (by linarith [(abs_le.mp hv_half).2])]
    have hb1 := (abs_le.mp (abs_log_one_add_sub_logTaylor8_le ((abs_neg (2 * u)).symm ▸ hu_half))).2
    have hb2 := (abs_le.mp (abs_log_one_add_sub_logTaylor8_le ((abs_neg (2 * v)).symm ▸ hv_half))).1
    rw [abs_neg] at hb1 hb2; linarith
  have hrem9 : 2 / 9 * |2 * u| ^ 9 + 2 / 9 * |2 * v| ^ 9 ≤ 114 * η ^ 9 := by
    linarith [pow_le_pow_left₀ (abs_nonneg _) hu_abs 9, pow_le_pow_left₀ (abs_nonneg _) hv_abs 9,
      show (2 * η) ^ 9 = 512 * η ^ 9 by ring]
  have hpoly_id : p * (logTaylor8 (2 * u) - logTaylor8 (2 * v)) +
      (1 - p) * (logTaylor8 (-(2 * u)) - logTaylor8 (-(2 * v))) - fedotovPinskerPoly η =
      -(26624 / 382725 * η ^ 10) + 8192 / 164025 * η ^ 12 - 131072 / 36905625 * η ^ 14 +
        262144 / 199290375 * η ^ 16 + 33554432 / 6053445140625 * η ^ 20 := by
    rw [fedotovPinskerPoly_def]; dsimp [p, u, v]; unfold logTaylor8; ring
  have hpoly_le : p * (logTaylor8 (2 * u) - logTaylor8 (2 * v)) +
      (1 - p) * (logTaylor8 (-(2 * u)) - logTaylor8 (-(2 * v))) ≤ fedotovPinskerPoly η + η ^ 9 := by
    linarith [hpoly_id, pow_nonneg hη_pos.le 9, pow_nonneg hη_pos.le 10, pow_nonneg hη_pos.le 14,
      pow_le_pow_of_le_one hη_pos.le hη_le1 (by omega : 9 ≤ 12),
      pow_le_pow_of_le_one hη_pos.le hη_le1 (by omega : 9 ≤ 16),
      pow_le_pow_of_le_one hη_pos.le hη_le1 (by omega : 9 ≤ 20)]
  have hkl_le : binaryKLDiv p q ≤ fedotovPinskerPoly η + 115 * η ^ 9 := by
    rw [binaryKLDiv_def]
    have hcomb : p * (2 / 9 * |2 * u| ^ 9 + 2 / 9 * |2 * v| ^ 9) +
        (1 - p) * (2 / 9 * |2 * u| ^ 9 + 2 / 9 * |2 * v| ^ 9) =
        2 / 9 * |2 * u| ^ 9 + 2 / 9 * |2 * v| ^ 9 := by ring
    linarith [mul_le_mul_of_nonneg_left hlog_pq hp_mem.1.le,
      mul_le_mul_of_nonneg_left hlog_1pq (sub_pos.mpr hp_mem.2).le]
  have hstrict : fedotovPinskerPoly η + 115 * η ^ 9 <
      2 * η ^ 2 + 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + c * η ^ 8 := by
    rw [fedotovPinskerPoly_def]
    have hmul : (115 * η) * η ^ 8 < δ * η ^ 8 :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hη_pos 8)
    dsimp [δ] at hmul
    linarith [show 115 * η ^ 9 = (115 * η) * η ^ 8 by ring]
  exact ⟨p, hp_mem, q, hq_mem, hpq_sub.symm ▸ hkl_le.trans_lt hstrict⟩

/-- Concrete Bernoulli witness on `Bool` simultaneously exhibiting strictly positive total
variation, finite relative entropy, strict Massart dominance over classical Pinsker on `{true}`,
strict Massart lower bound below `(klDiv μ ν).toReal`, and strict eighth-order Fedotov–Harremoës–
Topsøe improvement over classical Pinsker `1 / 2 * tvDist μ ν ^ 2`. -/
theorem exists_bernoulliMeasure_refinedPinsker_witness :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < tvDist μ ν ∧ klDiv μ ν < ∞ ∧
      2 * (μ.real {true} - ν.real {true}) ^ 2 < massartKLBound (μ.real {true}) (ν.real {true}) ∧
      massartKLBound (μ.real {true}) (ν.real {true}) < (klDiv μ ν).toReal ∧
      1 / 2 * tvDist μ ν ^ 2 <
        1 / 2 * tvDist μ ν ^ 2 + 1 / 36 * tvDist μ ν ^ 4 +
          1 / 270 * tvDist μ ν ^ 6 + 221 / 340200 * tvDist μ ν ^ 8 ∧
      1 / 2 * tvDist μ ν ^ 2 + 1 / 36 * tvDist μ ν ^ 4 +
        1 / 270 * tvDist μ ν ^ 6 + 221 / 340200 * tvDist μ ν ^ 8 ≤ (klDiv μ ν).toReal := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let ν : Measure Bool := bernoulliMeasure true false q
  have hμ_true : μ.real {true} = 3 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hν_true : ν.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hkl_fin : klDiv μ ν ≠ ∞ := binaryKL_def p q ▸
    binaryKL_ne_top_of_pos_of_lt_one p (q := q) (by norm_num [q]) (by norm_num [q])
  have hkl_real : (klDiv μ ν).toReal = binaryKLDiv (3 / 4) (1 / 2) := by
    rw [← binaryKL_def, toReal_binaryKL_eq_binaryKLDiv p (q := q) (by norm_num [q])
      (by norm_num [q])]
  have htv_pos : 0 < tvDist μ ν := by
    have habs := abs_measureReal_sub_le_tvDist (μ := μ) (ν := ν) (measurableSet_singleton true)
    rw [hμ_true, hν_true] at habs; norm_num at habs; linarith
  refine ⟨μ, ν, inferInstance, inferInstance, htv_pos, hkl_fin.lt_top, ?_, ?_, ?_,
    fedotovPinsker_tvDist_le_toReal_klDiv hkl_fin⟩
  · rw [hμ_true, hν_true, massartKLBound_def]; norm_num
  · rw [hμ_true, hν_true, hkl_real]
    exact massartKLBound_lt_binaryKLDiv ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  · linarith [pow_pos htv_pos 4, pow_pos htv_pos 6, pow_pos htv_pos 8]

end FedotovPinsker

end InformationTheory
