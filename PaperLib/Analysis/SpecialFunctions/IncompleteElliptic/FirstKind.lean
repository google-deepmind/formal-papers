module

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Incomplete Elliptic Integral of the First Kind

This module develops the real-variable foundations of Legendre's incomplete elliptic integral
of the first kind in trigonometric form,
$$F(\phi, k) = \int_0^{\phi} \frac{\mathrm{d}\theta}{\sqrt{1 - k^2 \sin^2\theta}},$$
including symmetry, boundary evaluations, connection to `Real.completeEllipticK`, positivity
and monotonicity in the amplitude $\phi$ when $k^2 \sin^2\theta < 1$, and the half-angle
cosine reciprocal integral identity
$\int_0^\phi (\cos\theta)^{-1/2}\,\mathrm{d}\theta = 2 F(\phi / 2, \sqrt{2})$.

## Main declarations

* `Real.incompleteEllipticF`, `Real.incompleteEllipticF_def`: incomplete elliptic integral of the
  first kind in Legendre trigonometric form.
* `Real.incompleteEllipticF_zero_left`, `Real.incompleteEllipticF_neg_right`,
  `Real.incompleteEllipticF_abs_right`, `Real.incompleteEllipticF_zero_right`,
  `Real.incompleteEllipticF_pi_div_two`: boundary evaluations, modulus parity, and equality
  $F(\pi / 2, k) = K(k)$.
* `Real.incompleteEllipticF_nonneg`, `Real.incompleteEllipticF_pos`,
  `Real.incompleteEllipticF_mono_left`: nonnegativity, strict positivity, and monotonicity in the
  amplitude $\phi$ on sub-singular intervals.
* `Real.integral_inv_sqrt_cos_eq_two_mul_incompleteEllipticF`,
  `Real.intervalIntegrable_inv_sqrt_cos_pi_div_two`,
  `Real.incompleteEllipticF_pi_div_four_sqrt_two_pos`: half-angle reduction of
  $\int_0^\phi (\cos\theta)^{-1/2}\,\mathrm{d}\theta$ to $2 F(\phi / 2, \sqrt{2})$ and
  positivity at $(\pi / 4, \sqrt{2})$.

## References

* Antonio J. Bárcenas-Luque, Mark G. Blyth, *The Moffatt-Pukhnachev flow: a new twist on an old
  problem*, arXiv:2508.21525 (2025) (source licensed under CC BY 4.0).
-/

open MeasureTheory Set intervalIntegral

namespace Real

/-! ### Definition, symmetry, and special evaluations -/

/-- Legendre's incomplete elliptic integral of the first kind in trigonometric form:
$$F(\phi, k) = \int_0^{\phi} \frac{\mathrm{d}\theta}{\sqrt{1 - k^2 \sin^2\theta}}.$$ -/
@[expose] public noncomputable def incompleteEllipticF (φ k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Unfolding identity for `Real.incompleteEllipticF`. -/
public theorem incompleteEllipticF_def (φ k : ℝ) :
    incompleteEllipticF φ k =
      ∫ θ in (0 : ℝ)..φ, (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ :=
  rfl

@[simp, grind =]
public theorem incompleteEllipticF_zero_left (k : ℝ) : incompleteEllipticF 0 k = 0 := by
  simp [incompleteEllipticF_def]

@[simp, grind =]
public theorem incompleteEllipticF_neg_right (φ k : ℝ) :
    incompleteEllipticF φ (-k) = incompleteEllipticF φ k := by
  simp only [incompleteEllipticF_def, neg_sq]

@[simp, grind =]
public theorem incompleteEllipticF_abs_right (φ k : ℝ) :
    incompleteEllipticF φ |k| = incompleteEllipticF φ k := by
  simp only [incompleteEllipticF_def, sq_abs]

@[simp, grind =]
public theorem incompleteEllipticF_zero_right (φ : ℝ) : incompleteEllipticF φ 0 = φ := by
  simp [incompleteEllipticF_def]

@[simp, grind =]
public theorem incompleteEllipticF_pi_div_two (k : ℝ) :
    incompleteEllipticF (Real.pi / 2) k = completeEllipticK k := by
  rw [incompleteEllipticF_def, completeEllipticK_def]

/-! ### Positivity and monotonicity on sub-singular intervals -/

private lemma continuousOn_inv_sqrt_elliptic {s : Set ℝ} {k : ℝ}
    (hk : ∀ θ ∈ s, 0 < 1 - k ^ 2 * Real.sin θ ^ 2) :
    ContinuousOn (fun θ ↦ (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) s := by
  refine ContinuousOn.inv₀ ?_ ?_
  · exact (continuous_const.sub (continuous_const.mul
      (Real.continuous_sin.pow 2))).sqrt.continuousOn
  · intro θ hθ
    exact ne_of_gt (Real.sqrt_pos.mpr (hk θ hθ))

private lemma intervalIntegrable_inv_sqrt_elliptic {a b k : ℝ}
    (hk : ∀ θ ∈ uIcc a b, 0 < 1 - k ^ 2 * Real.sin θ ^ 2) :
    IntervalIntegrable (fun θ ↦ (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) volume a b :=
  (continuousOn_inv_sqrt_elliptic hk).intervalIntegrable

/-- Nonnegativity of `Real.incompleteEllipticF` for `0 ≤ φ`. -/
public theorem incompleteEllipticF_nonneg {φ k : ℝ} (hφ : 0 ≤ φ) :
    0 ≤ incompleteEllipticF φ k := by
  rw [incompleteEllipticF_def]
  exact intervalIntegral.integral_nonneg hφ fun θ _ ↦
    inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Strict positivity of `Real.incompleteEllipticF` when `0 < φ` and `k^2 sin^2 θ < 1` on
`[0, φ]`. -/
public theorem incompleteEllipticF_pos {φ k : ℝ} (hφ : 0 < φ)
    (hk : ∀ θ ∈ Icc (0 : ℝ) φ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2) :
    0 < incompleteEllipticF φ k := by
  rw [incompleteEllipticF_def]
  refine intervalIntegral.integral_pos hφ (continuousOn_inv_sqrt_elliptic hk) ?_ ?_
  · intro θ _
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · refine ⟨0, left_mem_Icc.mpr hφ.le, ?_⟩
    simp

/-- Monotonicity of `Real.incompleteEllipticF` in the amplitude argument `φ` on sub-singular
intervals. -/
public theorem incompleteEllipticF_mono_left {φ₁ φ₂ k : ℝ} (h₀ : 0 ≤ φ₁) (h₁₂ : φ₁ ≤ φ₂)
    (hk : ∀ θ ∈ Icc (0 : ℝ) φ₂, 0 < 1 - k ^ 2 * Real.sin θ ^ 2) :
    incompleteEllipticF φ₁ k ≤ incompleteEllipticF φ₂ k := by
  rw [incompleteEllipticF_def, incompleteEllipticF_def]
  have hk' : ∀ θ ∈ uIcc (0 : ℝ) φ₂, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
    rwa [uIcc_of_le (h₀.trans h₁₂)]
  exact intervalIntegral.integral_mono_interval le_rfl h₀ h₁₂
    (ae_of_all _ fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    (intervalIntegrable_inv_sqrt_elliptic hk')

/-! ### Half-angle cosine integral identity -/

private lemma one_sub_two_sin_sq_half (θ : ℝ) :
    1 - (Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2 = Real.cos θ := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsin : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := Real.cos_sq' (θ / 2)
    have harg : 2 * (θ / 2) = θ := by ring
    rw [harg] at h2
    linarith
  rw [hsq, hcos]

/-- Half-angle reduction of the reciprocal square-root cosine integral to Legendre's incomplete
elliptic integral of the first kind at modulus `√2`:
$$\int_0^\phi \frac{\mathrm{d}\theta}{\sqrt{\cos\theta}} =
  2 F\!\left(\frac{\phi}{2}, \sqrt{2}\right).$$ -/
public theorem integral_inv_sqrt_cos_eq_two_mul_incompleteEllipticF (φ : ℝ) :
    ∫ θ in (0 : ℝ)..φ, (Real.sqrt (Real.cos θ))⁻¹ =
      2 * incompleteEllipticF (φ / 2) (Real.sqrt 2) := by
  have hfun : (fun θ ↦ (Real.sqrt (Real.cos θ))⁻¹) =
      fun θ ↦ (Real.sqrt (1 - (Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2))⁻¹ := by
    ext θ
    rw [one_sub_two_sin_sq_half]
  rw [hfun, incompleteEllipticF_def]
  have hsub := intervalIntegral.integral_comp_div
    (fun u ↦ (Real.sqrt (1 - (Real.sqrt 2) ^ 2 * Real.sin u ^ 2))⁻¹)
    (a := (0 : ℝ)) (b := φ) (c := (2 : ℝ)) (by norm_num)
  simpa using hsub

/-- Interval integrability of `(√(cos θ))⁻¹` on `[0, π / 2]`. -/
public theorem intervalIntegrable_inv_sqrt_cos_pi_div_two :
    IntervalIntegrable (fun θ ↦ (Real.sqrt (Real.cos θ))⁻¹) volume 0 (Real.pi / 2) := by
  have hdom : IntervalIntegrable (fun θ ↦ (Real.sqrt (Real.pi / 2 - θ))⁻¹ *
      (Real.sqrt (2 / Real.pi))⁻¹) volume 0 (Real.pi / 2) := by
    have hshift := (intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi / 2)
      (r := (-1 : ℝ) / 2) (by norm_num)).comp_sub_left (Real.pi / 2)
    have hsub1 : Real.pi / 2 - (0 : ℝ) = Real.pi / 2 := sub_zero _
    have hsub2 : Real.pi / 2 - Real.pi / 2 = 0 := sub_self _
    rw [hsub1, hsub2] at hshift
    have hcongr : Set.EqOn (fun x : ℝ ↦ (Real.pi / 2 - x) ^ ((-1 : ℝ) / 2))
        (fun x ↦ (Real.sqrt (Real.pi / 2 - x))⁻¹) (uIoc (Real.pi / 2) 0) := by
      intro x hx
      dsimp only
      rw [uIoc_of_ge (by positivity)] at hx
      have hnonneg : 0 ≤ Real.pi / 2 - x := sub_nonneg.mpr hx.2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnonneg]
      congr 1
      norm_num
    exact (hshift.congr hcongr).symm.mul_const _
  refine hdom.mono_fun ?_ ?_
  · exact (Real.measurable_cos.sqrt.inv).aestronglyMeasurable
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by positivity)]
    refine ae_of_all _ fun θ hθ ↦ ?_
    by_cases hpi : θ = Real.pi / 2
    · subst hpi
      simp
    · have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hpi
      have hsub_pos : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ_lt
      have hsub_le : Real.pi / 2 - θ ≤ Real.pi / 2 := by linarith [hθ.1]
      have hcos_ge : (2 / Real.pi) * (Real.pi / 2 - θ) ≤ Real.cos θ := by
        have hsin := Real.mul_le_sin hsub_pos.le hsub_le
        rwa [Real.sin_pi_div_two_sub] at hsin
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
      have hmul : Real.sqrt (Real.pi / 2 - θ) * Real.sqrt (2 / Real.pi) =
          Real.sqrt ((Real.pi / 2 - θ) * (2 / Real.pi)) :=
        (Real.sqrt_mul hsub_pos.le (2 / Real.pi)).symm
      rw [← mul_inv, hmul, inv_le_inv₀ (Real.sqrt_pos.mpr hcos_pos)
        (Real.sqrt_pos.mpr (mul_pos hsub_pos (by positivity)))]
      exact Real.sqrt_le_sqrt (by linarith)

/-- Strict positivity of `F(π / 4, √2)`. -/
public theorem incompleteEllipticF_pi_div_four_sqrt_two_pos :
    0 < incompleteEllipticF (Real.pi / 4) (Real.sqrt 2) := by
  have hpi4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  rw [← hpi4]
  have hid := integral_inv_sqrt_cos_eq_two_mul_incompleteEllipticF (Real.pi / 2)
  have hsub1 : uIcc (0 : ℝ) (Real.pi / 4) ⊆ uIcc 0 (Real.pi / 2) := by
    rw [uIcc_of_le (by positivity), uIcc_of_le (by positivity)]
    exact Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have hsub2 : uIcc (Real.pi / 4) (Real.pi / 2) ⊆ uIcc 0 (Real.pi / 2) := by
    rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le (by positivity)]
    exact Icc_subset_Icc_left (by positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_sqrt_cos_pi_div_two.mono_set hsub1)
    (intervalIntegrable_inv_sqrt_cos_pi_div_two.mono_set hsub2)
  have hpos1 : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 4), (Real.sqrt (Real.cos θ))⁻¹ := by
    refine intervalIntegral.integral_pos (by positivity) ?_ ?_ ?_
    · refine ContinuousOn.inv₀ Real.continuous_cos.sqrt.continuousOn ?_
      intro θ hθ
      exact ne_of_gt (Real.sqrt_pos.mpr (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩))
    · intro θ _
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · refine ⟨0, left_mem_Icc.mpr (by positivity), ?_⟩
      simp
  have hnonneg2 : 0 ≤ ∫ θ in (Real.pi / 4)..(Real.pi / 2), (Real.sqrt (Real.cos θ))⁻¹ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

end Real
