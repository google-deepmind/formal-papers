module

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlikeExtremal

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Second Hankel Determinants, Fekete–Szegő Bounds, and Fourth Coefficient of Strongly Starlike Maps

Establishes sharp coefficient, Fekete–Szegő, and second-order Hankel determinant bounds for the
class $\mathcal{S}^*_\alpha$ (`Complex.IsStronglyStarlikeOfOrder α`) for $0 < \alpha \le 1$,
together with explicit sharpness witnesses under standard Lean axioms:

1. **Fekete–Szegő functional $|a_3 - a_2^2| \le \alpha$** (Cho–Kowalczyk–Lecko–Śmiarowska, 2017),
   sharp for `Complex.stronglyStarlikeSymExtremal α`.
2. **Second Taylor Hankel determinant $|H_{2,1}(f)| = |a_2 a_4 - a_3^2| \le \alpha^2$**
   (Cho–Kowalczyk–Lecko–Śmiarowska, 2017), sharp for `Complex.stronglyStarlikeSymExtremal α`.
3. **Second logarithmic Hankel determinant $|H_{2,1}(F_f / 2)| \le \alpha^2 / 4$**
   (Kowalczyk–Lecko, 2023), sharp for `Complex.stronglyStarlikeSymExtremal α`.
4. **Sharp two-branch fourth coefficient bound $|a_4| \le B_4(\alpha)$** (Ma–Owa, 1993), sharp for
   the 3-symmetric Carathéodory power map when $\alpha \le \sqrt{2/17}$ and for
   `Complex.stronglyStarlikeAsymExtremal α` when $\alpha \ge \sqrt{2/17}$.

## Main declarations

- `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_three_sub_sq_le`,
  `Complex.norm_taylorCoeff_three_sub_sq_stronglyStarlikeSymExtremal`.
- `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_two_mul_four_sub_sq_le`,
  `Complex.norm_taylorCoeff_two_mul_four_sub_sq_stronglyStarlikeSymExtremal`.
- `Complex.IsStronglyStarlikeOfOrder.norm_logHankelDet_two_one_le`,
  `Complex.norm_logHankelDet_two_one_stronglyStarlikeSymExtremal`.
- `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_four_le`,
  `Complex.exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_four_eq_first`,
  `Complex.norm_taylorCoeff_four_stronglyStarlikeAsymExtremal`.

## References

* Pradip Das, Nabadwip Sarkar, *Directional Coefficient Inequalities for Strongly Starlike
  Mappings in Complex Banach Spaces*, arXiv:2610.20849 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Private rotational reduction and polynomial extremal inequalities -/

section Helpers

private lemma isNormalizedAnalytic_stronglyStarlikeIntegralKernel {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (α : ℝ) :
    IsNormalizedAnalytic (stronglyStarlikeIntegralKernel p α) := by
  let ψ : ℂ → ℂ := dslope (fun t ↦ p t ^ (α : ℂ)) 0
  let L : ℂ → ℂ := fun z ↦ Complex.wedgeIntegral 0 z ψ
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hu_diff : DifferentiableOn ℂ (fun t ↦ p t ^ (α : ℂ)) (Metric.ball 0 1) :=
    hp_diff.cpow_const fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hp.re_pos ht))
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hu_diff
  have hL_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (ψ z) z := fun z hz ↦
    hψ_diff.isConservativeOn.hasDerivAt_wedgeIntegral hψ_diff.continuousOn hz
  have hL0 : L 0 = 0 := by simp [L, Complex.wedgeIntegral]
  have hf_eq : stronglyStarlikeIntegralKernel p α = fun z ↦ z * Complex.exp (L z) := by
    ext z; exact stronglyStarlikeIntegralKernel_apply p α z
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (stronglyStarlikeIntegralKernel p α)
        (1 * Complex.exp (L z) + z * (Complex.exp (L z) * ψ z)) z := fun z hz ↦ by
    rw [hf_eq]
    exact (hasDerivAt_id z).mul (hL_deriv z hz).cexp
  refine isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦ (hf_deriv z hz).differentiableAt
    |>.differentiableWithinAt, ?_, ?_⟩
  · simp [stronglyStarlikeIntegralKernel_apply]
  · rw [(hf_deriv 0 (mem_ball_self one_pos)).deriv]
    simp [hL0]

private lemma exists_unit_conj_stronglyStarlike {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ∃ (u : ℂ) (g p : ℂ → ℂ),
      ‖u‖ = 1 ∧
      g = (fun z ↦ u⁻¹ * f (u * z)) ∧
      IsNormalizedAnalytic g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0) ∧
      IsNormalizedCaratheodory p ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized g z = p z ^ (α : ℂ)) ∧
      (taylorCoeffZero p 1).im = 0 ∧
      0 ≤ (taylorCoeffZero p 1).re ∧
      (taylorCoeffZero p 1).re ≤ 2 := by
  let a₂ : ℂ := taylorCoeffZero f 2
  let u : ℂ := if a₂ = 0 then 1 else (‖a₂‖ : ℂ) / a₂
  have hu : ‖u‖ = 1 := by
    by_cases ha : a₂ = 0
    · simp [u, ha]
    · simp only [u, ha, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg a₂)]
      exact div_self (norm_ne_zero_iff.mpr ha)
  have hua : u * a₂ = (‖a₂‖ : ℂ) := by
    by_cases ha : a₂ = 0
    · simp [u, ha]
    · simp only [u, ha, ↓reduceIte]
      exact div_mul_cancel₀ _ ha
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hg : IsStronglyStarlikeOfOrder α g := hf.conj_unit hu
  obtain ⟨hg_norm, hd, p, hp, heq⟩ :=
    (isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mp hg
  have hg2 : taylorCoeffZero g 2 = (α : ℂ) * taylorCoeffZero p 1 :=
    (taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hg_norm hd hp heq).1
  have hg2' : taylorCoeffZero g 2 = u * a₂ := by
    simpa [g, a₂] using hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 1
  have hp1_eq : taylorCoeffZero p 1 = ((‖a₂‖ / α : ℝ) : ℂ) := by
    have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα₀.ne'
    have hmul : (α : ℂ) * taylorCoeffZero p 1 = (‖a₂‖ : ℂ) := by
      rw [← hg2, hg2', hua]
    push_cast
    exact eq_div_of_mul_eq hαc (by rw [mul_comm]; exact hmul)
  have him : (taylorCoeffZero p 1).im = 0 := by
    rw [hp1_eq, ofReal_im]
  have hre0 : 0 ≤ (taylorCoeffZero p 1).re := by
    rw [hp1_eq, ofReal_re]
    exact div_nonneg (norm_nonneg a₂) hα₀.le
  obtain ⟨t₁, _, _, ht₁, _, _, hp1_t, _, _⟩ := hp.exists_coeff_one_two_three_repr
  have hnorm_p1 : ‖taylorCoeffZero p 1‖ ≤ 2 := by
    rw [taylorCoeffZero_one, hp1_t, norm_mul, Complex.norm_ofNat]
    linarith
  have hre2 : (taylorCoeffZero p 1).re ≤ 2 := (re_le_norm _).trans hnorm_p1
  exact ⟨u, g, p, hu, rfl, hg_norm, hd, hp, heq, him, hre0, hre2⟩

private lemma norm_libera_quartic_poly_le {α c κ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) (hκ : |κ| ≤ 9) {x z : ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖(κ : ℂ) * (c : ℂ) ^ 4 + 6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x -
        3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2 +
        24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z‖ ≤ 144 := by
  let r : ℝ := ‖x‖
  have hr₀ : 0 ≤ r := norm_nonneg x
  have hr₁ : r ≤ 1 := hx
  have hc4 : 0 ≤ 4 - c ^ 2 := by nlinarith
  have hc12 : 0 ≤ 12 + c ^ 2 := by positivity
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h4c : (4 - (c : ℂ) ^ 2 : ℂ) = ((4 - c ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h12c : (12 + (c : ℂ) ^ 2 : ℂ) = ((12 + c ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hnorm4 : ‖(κ : ℂ) * (c : ℂ) ^ 4‖ = |κ| * c ^ 4 := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hc₀]
  have hnormx : ‖6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x‖ =
      6 * α * c ^ 2 * (4 - c ^ 2) * r := by
    rw [h4c]
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hα₀, Real.norm_of_nonneg hc₀, Real.norm_of_nonneg hc4, r]
  have hnormx2 : ‖3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2‖ =
      3 * (4 - c ^ 2) * (12 + c ^ 2) * r ^ 2 := by
    rw [h4c, h12c]
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hc4, Real.norm_of_nonneg hc12, r]
  have hnormz : ‖24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - r ^ 2 : ℝ) : ℂ) * z‖ ≤
      24 * c * (4 - c ^ 2) * (1 - r ^ 2) := by
    rw [h4c]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hc₀,
      Real.norm_of_nonneg hc4, Real.norm_of_nonneg hr2]
    exact mul_le_of_le_one_right (by positivity) hz
  have htri :
      ‖(κ : ℂ) * (c : ℂ) ^ 4 + 6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x -
          3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2 +
          24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z‖ ≤
        |κ| * c ^ 4 + 6 * α * c ^ 2 * (4 - c ^ 2) * r +
          3 * (4 - c ^ 2) * (12 + c ^ 2) * r ^ 2 + 24 * c * (4 - c ^ 2) * (1 - r ^ 2) := by
    have ht1 := norm_add_le
      ((κ : ℂ) * (c : ℂ) ^ 4 + 6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x -
        3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2)
      (24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z)
    have ht2 := norm_sub_le
      ((κ : ℂ) * (c : ℂ) ^ 4 + 6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x)
      (3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2)
    have ht3 := norm_add_le ((κ : ℂ) * (c : ℂ) ^ 4)
      (6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x)
    rw [hnorm4, hnormx] at ht3
    rw [hnormx2] at ht2
    linarith [hnormz]
  have hdiff :
      144 - (|κ| * c ^ 4 + 6 * α * c ^ 2 * (4 - c ^ 2) * r +
          3 * (4 - c ^ 2) * (12 + c ^ 2) * r ^ 2 +
          24 * c * (4 - c ^ 2) * (1 - r ^ 2)) =
        (9 - |κ|) * c ^ 4 + 6 * (1 - α * r) * c ^ 2 * (4 - c ^ 2) +
          3 * (4 - c ^ 2) * (2 - c) * (6 - c) * (1 - r ^ 2) := by
    ring
  have h1 : 0 ≤ (9 - |κ|) * c ^ 4 := mul_nonneg (sub_nonneg.mpr hκ) (pow_nonneg hc₀ 4)
  have h2 : 0 ≤ 6 * (1 - α * r) * c ^ 2 * (4 - c ^ 2) := by
    have har : α * r ≤ 1 := by
      calc α * r ≤ 1 * 1 := mul_le_mul hα₁ hr₁ hr₀ zero_le_one
        _ = 1 := one_mul 1
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr har)) (sq_nonneg c))
      hc4
  have h3 : 0 ≤ 3 * (4 - c ^ 2) * (2 - c) * (6 - c) * (1 - r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc4) (by linarith))
      (by linarith)) hr2
  linarith

private lemma stronglyStarlikeFourthCoeffBound_eq_mul_max {α : ℝ} (hα : 0 ≤ α) :
    stronglyStarlikeFourthCoeffBound α = (2 * α / 3) * max 1 ((1 + 17 * α ^ 2) / 3) := by
  rw [stronglyStarlikeFourthCoeffBound_def]
  have hsq : (Real.sqrt (2 / 17)) ^ 2 = 2 / 17 := Real.sq_sqrt (by norm_num)
  have hrt : 0 ≤ Real.sqrt (2 / 17) := Real.sqrt_nonneg _
  split_ifs with h
  · have hle : α ^ 2 ≤ 2 / 17 := by nlinarith
    rw [max_eq_left (by linarith)]
    ring
  · have hlt : Real.sqrt (2 / 17) < α := lt_of_not_ge h
    have hlt2 : 2 / 17 < α ^ 2 := by nlinarith
    rw [max_eq_right (by linarith)]
    ring

private lemma maOwa_choiKimSugawaY_bound_otherwise {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hr₀ : 0 < r) (hr₁ : r < 1) (hα_lo : 4 ≤ 7 * α ^ 2) :
    let A := (1 + 17 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))
    let B := 5 * α * r
    let C := -r
    (1 - r ^ 2) * choiKimSugawaR A B C ≤ (1 + 17 * α ^ 2) / 3 := by
  intro A B C
  let M : ℝ := (1 + 17 * α ^ 2) / 3
  have hu : 0 < 1 - r ^ 2 := by nlinarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hM_ge : 25 / 7 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hC_neg : C < 0 := by dsimp [C]; linarith
  have habsA : |A| = A := abs_of_pos hA_pos
  have habsB : |B| = 5 * α * r := abs_of_pos (by dsimp [B]; positivity)
  have habsC : |C| = r := by dsimp [C]; rw [abs_neg, abs_of_pos hr₀]
  rw [choiKimSugawaR_def]
  split_ifs with hR1 hR2
  · rw [habsA, habsB, habsC]
    have hident :
        M - (1 - r ^ 2) * (A + 5 * α * r - r) =
          (1 - r) * (M + ((17 * α ^ 2 - 15 * α + 4) / 3) * (r + r ^ 2)) := by
      dsimp [A, M]
      field_simp [hu.ne']
      ring
    have hq : 0 ≤ (17 * α ^ 2 - 15 * α + 4) / 3 := by
      have hsq : 0 ≤ 17 * (α - 15 / 34) ^ 2 + 47 / 68 := by positivity
      linarith
    have hnonneg : 0 ≤ (1 - r) * (M + ((17 * α ^ 2 - 15 * α + 4) / 3) * (r + r ^ 2)) :=
      mul_nonneg (by linarith) (add_nonneg hM_pos.le (mul_nonneg hq (by positivity)))
    dsimp [M] at hident hnonneg
    linarith
  · rw [habsA, habsB, habsC]
    have hpoly : r ^ 2 * (1 - r ^ 2) ^ 2 ≤ 4 / 27 := by
      have hid : 4 / 27 - r ^ 2 * (1 - r ^ 2) ^ 2 =
          (1 - 3 * r ^ 2) ^ 2 * (4 - 3 * r ^ 2) / 27 := by ring
      have h4 : 0 ≤ 4 - 3 * r ^ 2 := by nlinarith
      have hnn : 0 ≤ (1 - 3 * r ^ 2) ^ 2 * (4 - 3 * r ^ 2) / 27 := by positivity
      linarith
    have hsq_le : (r * (1 - r ^ 2)) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
      have : (r * (1 - r ^ 2)) ^ 2 = r ^ 2 * (1 - r ^ 2) ^ 2 := by ring
      linarith
    have hr1r2_le : r * (1 - r ^ 2) ≤ 2 / 5 := by
      have hnn : 0 ≤ r * (1 - r ^ 2) := mul_nonneg hr₀.le hu.le
      nlinarith
    have h5a : 5 * α + 1 ≤ 6 := by linarith
    have hle1 : (1 - r ^ 2) * (-A + 5 * α * r + r) ≤ (1 - r ^ 2) * (5 * α * r + r) := by
      nlinarith [hu, hA_pos]
    have hle2 : (1 - r ^ 2) * (5 * α * r + r) = (5 * α + 1) * (r * (1 - r ^ 2)) := by ring
    have hle3 : (5 * α + 1) * (r * (1 - r ^ 2)) ≤ 6 * (2 / 5) :=
      mul_le_mul h5a hr1r2_le (by positivity) (by norm_num)
    linarith
  · rw [habsA, habsC]
    have h4AC : 4 * A * C < 0 := mul_neg_of_pos_of_neg (by positivity) hC_neg
    have hrad : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
      have hdiv : B ^ 2 / (4 * A * C) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) h4AC.le
      linarith
    let u : ℝ := 1 - r ^ 2
    let L : ℝ := 1 + (M - 1) * r ^ 2
    let k : ℝ := 25 * α ^ 2 / (4 * M)
    have hM1 : 0 < M - 1 := by linarith
    have hk1 : 0 ≤ k - 1 := by
      dsimp [k]
      rw [sub_nonneg, one_le_div (by positivity)]
      dsimp [M]
      linarith
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hL_le : L ≤ M := by
      dsimp [L]
      have hdiffL : M - (1 + (M - 1) * r ^ 2) = (M - 1) * (1 - r ^ 2) := by ring
      nlinarith
    have hsq_eq :
        ((1 - r ^ 2) * (A + r) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 =
          L ^ 2 * (1 + (k - 1) * u) := by
      rw [mul_pow, Real.sq_sqrt hrad]
      dsimp [A, B, C, L, k, u, M]
      have hden : (1 + 17 * α ^ 2) ≠ 0 := by positivity
      field_simp [hu.ne', hr₀.ne', hden]
      ring
    have hdiff_sq :
        M ^ 2 - L ^ 2 * (1 + (k - 1) * u) = u * ((M - 1) * (M + L) - (k - 1) * L ^ 2) := by
      have hML : M - L = (M - 1) * u := by dsimp [L, u]; ring
      linear_combination (M + L) * hML
    have h2m : 0 ≤ 2 * (M - 1) - (k - 1) * M := by
      have h4k : (k - 1) * M = 25 * α ^ 2 / 4 - M := by
        dsimp [k]; field_simp [hM_pos.ne']
      rw [h4k]
      dsimp [M]
      linarith
    have hfac : 0 ≤ (M - 1) * (M + L) - (k - 1) * L ^ 2 := by
      have hML2 : 2 * L ≤ M + L := by linarith
      have hkL : (k - 1) * L ^ 2 ≤ (k - 1) * M * L := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_le hL_pos.le) hk1
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hML2 hM1.le]
    have hsq_le : ((1 - r ^ 2) * (A + r) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 ≤ M ^ 2 := by
      rw [hsq_eq]
      have : 0 ≤ u * ((M - 1) * (M + L) - (k - 1) * L ^ 2) := mul_nonneg hu.le hfac
      linarith [hdiff_sq]
    rw [← mul_assoc]
    exact (abs_le_of_sq_le_sq' hsq_le hM_pos.le).2

private lemma maOwa_choiKimSugawaY_bound {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (1 - r ^ 2) *
        choiKimSugawaY ((1 + 17 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))) (5 * α * r) (-r) ≤
      max 1 ((1 + 17 * α ^ 2) / 3) := by
  rcases hr₀.eq_or_lt with rfl | hr_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, mul_one, zero_div, neg_zero]
    rw [choiKimSugawaY_of_mul_nonneg_of_lt (by norm_num) (by norm_num)]
    norm_num
  · let A : ℝ := (1 + 17 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))
    let B : ℝ := 5 * α * r
    let C : ℝ := -r
    let M : ℝ := (1 + 17 * α ^ 2) / 3
    let D : ℝ := (4 / 3) * (1 + 17 * α ^ 2) * r ^ 2
    have hM_def : M = (1 + 17 * α ^ 2) / 3 := rfl
    have hu : 0 < 1 - r ^ 2 := by nlinarith
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hC_neg : C < 0 := by dsimp [C]; linarith
    have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA_pos hC_neg
    have habsA : |A| = A := abs_of_pos hA_pos
    have habsB : |B| = 5 * α * r := abs_of_pos (by dsimp [B]; positivity)
    have habsC : |C| = r := by dsimp [C]; rw [abs_neg, abs_of_pos hr_pos]
    have hD : -4 * A * C * (C ^ (-2 : ℤ) - 1) = D := by
      have hzpow : C ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by
        dsimp [C]; rw [zpow_neg, zpow_ofNat, neg_sq]
      rw [hzpow]; dsimp [A, C, D]; field_simp [hu.ne', hr_pos.ne']
    have hlo_of_DB : D ≤ B ^ 2 → 4 ≤ 7 * α ^ 2 := fun hDB ↦ by
      have hsub : 0 ≤ (7 * α ^ 2 - 4) * r ^ 2 := by
        have : (7 * α ^ 2 - 4) * r ^ 2 = 3 * (B ^ 2 - D) := by dsimp [B, D]; ring
        linarith
      linarith [nonneg_of_mul_nonneg_left hsub (sq_pos_of_pos hr_pos)]
    change (1 - r ^ 2) * choiKimSugawaY A B C ≤ max 1 M
    by_cases h1 : D ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)
    · rw [choiKimSugawaY_of_mul_neg_of_first hAC (by rw [hD]; exact h1.1) h1.2, habsA, habsC]
      have hα_lo := hlo_of_DB h1.1
      have hM_ge : 25 / 7 ≤ M := by linarith [hM_def]
      have hB2 : B ^ 2 ≤ 4 * (1 - r) ^ 2 := by
        have hlt : 5 * α * r < 2 * (1 - r) := by rw [← habsB, ← habsC]; exact h1.2
        have hnn : 0 ≤ 5 * α * r := by positivity
        nlinarith [show B = 5 * α * r from rfl]
      have hdiv : B ^ 2 / (4 * (1 - r)) ≤ 1 - r := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hle : (1 - r ^ 2) * (1 - A + B ^ 2 / (4 * (1 - r))) ≤ 2 := by
        have h1_le : 1 - A + B ^ 2 / (4 * (1 - r)) ≤ 2 := by linarith
        nlinarith [hu]
      exact hle.trans ((by linarith [hM_ge] : (2 : ℝ) ≤ M).trans (le_max_right _ _))
    · by_cases h2 : B ^ 2 < min (4 * (1 + |C|) ^ 2) D
      · rw [choiKimSugawaY_of_mul_neg_of_second hAC (by rw [hD]; exact h2), habsA, habsC]
        have hBD : B ^ 2 < D := (lt_min_iff.mp h2).2
        have hα_hi : 7 * α ^ 2 < 4 := by
          have hsub : 0 < (4 - 7 * α ^ 2) * r ^ 2 := by
            have : (4 - 7 * α ^ 2) * r ^ 2 = 3 * (D - B ^ 2) := by dsimp [B, D]; ring
            linarith
          linarith [pos_of_mul_pos_left hsub (sq_nonneg r)]
        have hprod :
            (1 - r ^ 2) * (1 + A + B ^ 2 / (4 * (1 + r))) =
              (1 - r ^ 2) + M * r ^ 3 + (1 - r) * 25 * α ^ 2 * r ^ 2 / 4 := by
          dsimp [A, B, M]; field_simp [hu.ne', (by linarith : 1 + r ≠ 0)]; ring
        rw [hprod]
        by_cases hM1 : M ≤ 1
        · have h25 : 25 / 4 * α ^ 2 ≤ 1 := by linarith [hM_def]
          have hdiff :
              1 - ((1 - r ^ 2) + M * r ^ 3 + (1 - r) * 25 * α ^ 2 * r ^ 2 / 4) =
                r ^ 2 * ((1 - M) * r + (1 - 25 / 4 * α ^ 2) * (1 - r)) := by ring
          have hnn : 0 ≤ r ^ 2 * ((1 - M) * r + (1 - 25 / 4 * α ^ 2) * (1 - r)) :=
            mul_nonneg (sq_nonneg r) (add_nonneg (mul_nonneg (by linarith) hr_pos.le)
              (mul_nonneg (by linarith) (by linarith)))
          exact (by linarith : (1 - r ^ 2) + M * r ^ 3 + (1 - r) * 25 * α ^ 2 * r ^ 2 / 4 ≤ 1)
            |>.trans (le_max_left _ _)
        · have hM_gt : 1 < M := lt_of_not_ge hM1
          have hdiff :
              M - ((1 - r ^ 2) + M * r ^ 3 + (1 - r) * 25 * α ^ 2 * r ^ 2 / 4) =
                (1 - r) * ((M - 1) + (M - 1) * r + ((4 - 7 * α ^ 2) / 12) * r ^ 2) := by
            dsimp [M]; ring
          have hnn :
              0 ≤ (1 - r) * ((M - 1) + (M - 1) * r + ((4 - 7 * α ^ 2) / 12) * r ^ 2) :=
            mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith [hM_def])
              (mul_nonneg (by linarith [hM_def]) hr_pos.le))
              (mul_nonneg (by linarith [hM_def]) (sq_nonneg r)))
          exact (by linarith [hM_def] :
              (1 - r ^ 2) + M * r ^ 3 + (1 - r) * 25 * α ^ 2 * r ^ 2 / 4 ≤ M)
            |>.trans (le_max_right _ _)
      · rw [choiKimSugawaY_of_mul_neg_of_otherwise hAC (by rw [hD]; exact h1)
          (by rw [hD]; exact not_lt.mp h2)]
        have hmin : min (4 * (1 + |C|) ^ 2) D ≤ B ^ 2 := not_lt.mp h2
        have hα_lo : 4 ≤ 7 * α ^ 2 := by
          rcases le_or_gt D (4 * (1 + |C|) ^ 2) with hmin_eq | hmin_eq
          · exact hlo_of_DB (by rwa [min_eq_right hmin_eq] at hmin)
          · have h4B : 4 * (1 + |C|) ^ 2 ≤ B ^ 2 := by rwa [min_eq_left hmin_eq.le] at hmin
            rw [habsC] at h4B
            have h16 : 16 * r ^ 2 ≤ 25 * α ^ 2 * r ^ 2 := by
              have hle : 16 * r ^ 2 ≤ 4 * (1 + r) ^ 2 := by nlinarith
              have hBsq : B ^ 2 = 25 * α ^ 2 * r ^ 2 := by dsimp [B]; ring
              linarith
            linarith [nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (25 * α ^ 2 - 16) * r ^ 2)
              (sq_pos_of_pos hr_pos)]
        exact (maOwa_choiKimSugawaY_bound_otherwise hα₀ hα₁ hr_pos hr₁ hα_lo).trans
          (le_max_right _ _)

end Helpers

/-! ### Fekete–Szegő functional on `Complex.IsStronglyStarlikeOfOrder` -/

section FeketeSzego

/-- **Fekete–Szegő theorem for $\mathcal{S}^*_\alpha$** (Cho, Kowalczyk, Lecko, and Śmiarowska,
2017): for every $0 < \alpha \le 1$ and $f \in \mathcal{S}^*_\alpha$,
`|taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2| ≤ α`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_three_sub_sq_le {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤ α := by
  obtain ⟨hf_norm, hd, p, hp, heq⟩ :=
    (isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mp hf
  obtain ⟨ha2, ha3, _⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hf_norm hd hp heq
  have hfs := hp.norm_feketeSzego_le ((α + 1 : ℂ) / 2)
  have hmax : 2 * max (1 : ℝ) ‖2 * ((α + 1 : ℂ) / 2) - 1‖ = 2 := by
    have hmid : 2 * ((α + 1 : ℂ) / 2) - 1 = (α : ℂ) := by ring
    rw [hmid, Complex.norm_real, Real.norm_of_nonneg hα₀.le, max_eq_left hα₁, mul_one]
  rw [hmax, ← taylorCoeffZero_one p, ← taylorCoeffZero_two p] at hfs
  have hid : taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 =
      ((α : ℂ) / 2) * (taylorCoeffZero p 2 - ((α + 1 : ℂ) / 2) * taylorCoeffZero p 1 ^ 2) := by
    rw [ha2, ha3]
    ring
  rw [hid, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hα₀.le, Complex.norm_ofNat]
  calc α / 2 * ‖taylorCoeffZero p 2 - ((α + 1 : ℂ) / 2) * taylorCoeffZero p 1 ^ 2‖
      ≤ α / 2 * 2 := mul_le_mul_of_nonneg_left hfs (by positivity)
    _ = α := by ring

/-- Sharpness of the Fekete–Szegő bound on $\mathcal{S}^*_\alpha$ at
`Complex.stronglyStarlikeSymExtremal α`. -/
theorem norm_taylorCoeff_three_sub_sq_stronglyStarlikeSymExtremal {α : ℝ} (hα : 0 ≤ α) :
    ‖taylorCoeffZero (stronglyStarlikeSymExtremal α) 3 -
        taylorCoeffZero (stronglyStarlikeSymExtremal α) 2 ^ 2‖ = α := by
  obtain ⟨ha2, ha3, _, _⟩ := taylorCoeffZero_two_to_five_stronglyStarlikeSymExtremal α
  rw [ha2, ha3]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Complex.norm_real,
    Real.norm_of_nonneg hα]

end FeketeSzego

/-! ### Second Taylor and logarithmic Hankel determinants on `Complex.IsStronglyStarlikeOfOrder` -/

section SecondHankel

private lemma libera_hankel_repr {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f) :
    ∃ (u : ℂ) (g : ℂ → ℂ) (c : ℝ) (x z : ℂ),
      ‖u‖ = 1 ∧ g = (fun z ↦ u⁻¹ * f (u * z)) ∧
      IsNormalizedAnalytic g ∧ 0 ≤ c ∧ c ≤ 2 ∧ ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      144 * (taylorCoeffZero g 2 * taylorCoeffZero g 4 - taylorCoeffZero g 3 ^ 2) / (α : ℂ) ^ 2 =
        (4 - 13 * (α : ℂ) ^ 2) * (c : ℂ) ^ 4 +
          6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x -
          3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2 +
          24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z ∧
      576 * logHankelDet g 2 1 / (α : ℂ) ^ 2 =
        (4 - (α : ℂ) ^ 2) * (c : ℂ) ^ 4 +
          6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x -
          3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2 +
          24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  obtain ⟨u, g, p, hu, hg_eq, hg_norm, hd, hp, heq, him, hc0, hc2⟩ :=
    exists_unit_conj_stronglyStarlike hα₀ hα₁ hf
  let c : ℝ := (taylorCoeffZero p 1).re
  have hc1 : taylorCoeffZero p 1 = (c : ℂ) := by
    rw [← re_add_im (taylorCoeffZero p 1), him, ofReal_zero, zero_mul, add_zero]
  have him_d : (deriv p 0).im = 0 := by rwa [← taylorCoeffZero_one p]
  obtain ⟨x, z, hx, hz, h2, h3⟩ := hp.exists_liberaZlotkiewicz_repr_of_im_zero him_d
  rw [← taylorCoeffZero_one p, ← taylorCoeffZero_two p, hc1] at h2
  rw [← taylorCoeffZero_one p, ← taylorCoeffZero_three p, hc1] at h3
  have hc2_eq : taylorCoeffZero p 2 = ((c : ℂ) ^ 2 + (4 - (c : ℂ) ^ 2) * x) / 2 := by
    linear_combination h2 / 2
  have hc3_eq : taylorCoeffZero p 3 =
      ((c : ℂ) ^ 3 + 2 * (4 - (c : ℂ) ^ 2) * (c : ℂ) * x -
        (c : ℂ) * (4 - (c : ℂ) ^ 2) * x ^ 2 +
        2 * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z) / 4 := by
    linear_combination h3 / 4
  obtain ⟨ha2, ha3, ha4⟩ :=
    taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hg_norm hd hp heq
  have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα₀.ne'
  have hHankel1 :
      144 * (taylorCoeffZero g 2 * taylorCoeffZero g 4 - taylorCoeffZero g 3 ^ 2) / (α : ℂ) ^ 2 =
        (4 - 13 * (α : ℂ) ^ 2) * (c : ℂ) ^ 4 +
          6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x -
          3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2 +
          24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
    rw [ha2, ha3, ha4, hc1, hc2_eq, hc3_eq]
    field_simp [hαc]
    ring
  have hHankel2 :
      576 * logHankelDet g 2 1 / (α : ℂ) ^ 2 =
        (4 - (α : ℂ) ^ 2) * (c : ℂ) ^ 4 +
          6 * (α : ℂ) * (c : ℂ) ^ 2 * (4 - (c : ℂ) ^ 2) * x -
          3 * (4 - (c : ℂ) ^ 2) * (12 + (c : ℂ) ^ 2) * x ^ 2 +
          24 * (c : ℂ) * (4 - (c : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
    rw [hg_norm.logHankelDet_two_one_eq_taylorCoeffZero]
    have hsplit :
        576 * ((1 / 48 : ℂ) * (taylorCoeffZero g 2 ^ 4 - 12 * taylorCoeffZero g 3 ^ 2 +
            12 * taylorCoeffZero g 2 * taylorCoeffZero g 4)) / (α : ℂ) ^ 2 =
          12 * taylorCoeffZero g 2 ^ 4 / (α : ℂ) ^ 2 +
            144 * (taylorCoeffZero g 2 * taylorCoeffZero g 4 -
              taylorCoeffZero g 3 ^ 2) / (α : ℂ) ^ 2 := by
      ring
    rw [hsplit, hHankel1, ha2, hc1]
    field_simp [hαc]
    ring
  exact ⟨u, g, c, x, z, hu, hg_eq, hg_norm, hc0, hc2, hx, hz, hHankel1, hHankel2⟩

/-- **Second Taylor Hankel determinant bound for $\mathcal{S}^*_\alpha$** (Cho, Kowalczyk, Lecko,
and Śmiarowska, 2017): for every $0 < \alpha \le 1$ and $f \in \mathcal{S}^*_\alpha$,
`|taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2| ≤ α ^ 2`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_two_mul_four_sub_sq_le {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2‖ ≤ α ^ 2 := by
  obtain ⟨u, g, c, x, z, hu, hg_eq, _, hc0, hc2, hx, hz, hHankel1, _⟩ :=
    libera_hankel_repr hα₀ hα₁ hf
  have hnorm_inv :
      ‖taylorCoeffZero g 2 * taylorCoeffZero g 4 - taylorCoeffZero g 3 ^ 2‖ =
        ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2‖ := by
    rw [hg_eq, hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 1,
      hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 2,
      hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 3]
    have hfac :
        (u ^ 1 * taylorCoeffZero f 2) * (u ^ 3 * taylorCoeffZero f 4) -
            (u ^ 2 * taylorCoeffZero f 3) ^ 2 =
          u ^ 4 * (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2) := by
      ring
    rw [hfac, norm_mul, norm_pow, hu, one_pow, one_mul]
  have hκ : |4 - 13 * α ^ 2| ≤ 9 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hcast : (4 - 13 * (α : ℂ) ^ 2 : ℂ) = ((4 - 13 * α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h144 :
      ‖144 * (taylorCoeffZero g 2 * taylorCoeffZero g 4 - taylorCoeffZero g 3 ^ 2) /
          (α : ℂ) ^ 2‖ ≤ 144 := by
    rw [hHankel1, hcast]
    exact norm_libera_quartic_poly_le hα₀.le hα₁ hc0 hc2 hκ hx hz
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hα₀.le, hnorm_inv] at h144
  have hmul :
      144 * ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2‖ ≤
        144 * α ^ 2 := by
    exact (div_le_iff₀ (sq_pos_of_pos hα₀)).mp h144
  linarith

/-- Sharpness of the second Taylor Hankel determinant bound on $\mathcal{S}^*_\alpha$ at
`Complex.stronglyStarlikeSymExtremal α`. -/
theorem norm_taylorCoeff_two_mul_four_sub_sq_stronglyStarlikeSymExtremal (α : ℝ) :
    ‖taylorCoeffZero (stronglyStarlikeSymExtremal α) 2 *
        taylorCoeffZero (stronglyStarlikeSymExtremal α) 4 -
        taylorCoeffZero (stronglyStarlikeSymExtremal α) 3 ^ 2‖ = α ^ 2 := by
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_two_to_five_stronglyStarlikeSymExtremal α
  rw [ha2, ha3, ha4]
  simp only [zero_mul, zero_sub, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Second logarithmic Hankel determinant bound for $\mathcal{S}^*_\alpha$** (Kowalczyk and
Lecko, 2023): for every $0 < \alpha \le 1$ and $f \in \mathcal{S}^*_\alpha$,
`|logHankelDet f 2 1| ≤ α ^ 2 / 4`. -/
theorem IsStronglyStarlikeOfOrder.norm_logHankelDet_two_one_le {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ‖logHankelDet f 2 1‖ ≤ α ^ 2 / 4 := by
  obtain ⟨u, g, c, x, z, hu, hg_eq, _, hc0, hc2, hx, hz, _, hHankel2⟩ :=
    libera_hankel_repr hα₀ hα₁ hf
  have hnorm_inv : ‖logHankelDet g 2 1‖ = ‖logHankelDet f 2 1‖ := by
    rw [hg_eq, hf.isNormalizedAnalytic.logHankelDet_conj_unit_two_one hu, norm_mul, norm_pow, hu,
      one_pow, one_mul]
  have hκ : |4 - α ^ 2| ≤ 9 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hcast : (4 - (α : ℂ) ^ 2 : ℂ) = ((4 - α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h144 : ‖576 * logHankelDet g 2 1 / (α : ℂ) ^ 2‖ ≤ 144 := by
    rw [hHankel2, hcast]
    exact norm_libera_quartic_poly_le hα₀.le hα₁ hc0 hc2 hκ hx hz
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hα₀.le, hnorm_inv] at h144
  have hmul : 576 * ‖logHankelDet f 2 1‖ ≤ 144 * α ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hα₀)).mp h144
  linarith

/-- Sharpness of the second logarithmic Hankel determinant bound on $\mathcal{S}^*_\alpha$ at
`Complex.stronglyStarlikeSymExtremal α`. -/
theorem norm_logHankelDet_two_one_stronglyStarlikeSymExtremal (α : ℝ) :
    ‖logHankelDet (stronglyStarlikeSymExtremal α) 2 1‖ = α ^ 2 / 4 := by
  have hnorm : IsNormalizedAnalytic (stronglyStarlikeSymExtremal α) := by
    rw [stronglyStarlikeSymExtremal_def]
    exact isNormalizedAnalytic_stronglyStarlikeIntegralKernel
      isNormalizedCaratheodory_stronglyStarlikeSymKernel α
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_two_to_five_stronglyStarlikeSymExtremal α
  rw [hnorm.logHankelDet_two_one_eq_taylorCoeffZero, ha2, ha3, ha4]
  have hval : ((1 / 48 : ℂ) * ((0 : ℂ) ^ 4 - 12 * (α : ℂ) ^ 2 + 12 * 0 * 0)) =
      -((α ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end SecondHankel

/-! ### Sharp two-branch fourth coefficient bound of Ma and Owa (1993) -/

section FourthCoeff

/-- **Ma–Owa fourth coefficient bound for $\mathcal{S}^*_\alpha$** (Ma and Owa, 1993): for every
$0 < \alpha \le 1$ and $f \in \mathcal{S}^*_\alpha$,
`|taylorCoeffZero f 4| ≤ stronglyStarlikeFourthCoeffBound α`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_four_le {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 4‖ ≤ stronglyStarlikeFourthCoeffBound α := by
  obtain ⟨u, g, p, hu, hg_eq, hg_norm, hd, hp, heq, him, hc0, hc2⟩ :=
    exists_unit_conj_stronglyStarlike hα₀ hα₁ hf
  have hnorm_a4 : ‖taylorCoeffZero g 4‖ = ‖taylorCoeffZero f 4‖ := by
    rw [hg_eq, hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 3, norm_mul, norm_pow, hu,
      one_pow, one_mul]
  obtain ⟨t₁, t₂, t₃, _, _, ht₂, ht₃, _, hp1, hp2, hp3, _⟩ := hp.exists_coeff_one_to_four_repr
  let r : ℝ := t₁.re
  have ht1_im : t₁.im = 0 := by
    have := congrArg Complex.im hp1
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at this
    linarith
  have ht1_real : t₁ = (r : ℂ) := by
    have := (re_add_im t₁).symm; simpa [r, ht1_im] using this
  have h2re : 2 * r = (taylorCoeffZero p 1).re := by
    have := congrArg Complex.re hp1; simpa [r] using this.symm
  have hr₀ : 0 ≤ r := by linarith
  have hr₁ : r ≤ 1 := by linarith
  have ht1_conj : starRingEnd ℂ t₁ = (r : ℂ) := by rw [ht1_real, conj_ofReal]
  have ht1_norm_sq : ‖t₁‖ ^ 2 = r ^ 2 := by
    rw [ht1_real, Complex.norm_real, Real.norm_of_nonneg hr₀]
  obtain ⟨_, _, ha4⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hg_norm hd hp heq
  let u₂ : ℂ := ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃
  have hu2_norm : ‖u₂‖ ≤ 1 - ‖t₂‖ ^ 2 := by
    have h1t2 : 0 ≤ 1 - ‖t₂‖ ^ 2 := by nlinarith [norm_nonneg t₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t2]
    exact mul_le_of_le_one_right h1t2 ht₃
  have hscaled :
      (3 / (2 * (α : ℂ))) * taylorCoeffZero g 4 =
        (((1 + 17 * α ^ 2) / 3 : ℝ) : ℂ) * (r : ℂ) ^ 3 +
          ((1 - r ^ 2 : ℝ) : ℂ) * (u₂ + (5 * α * r : ℝ) * t₂ - (r : ℝ) * t₂ ^ 2) := by
    rw [ha4, hp1, hp2, hp3, ht1_conj, ht1_norm_sq, ht1_real]
    have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα₀.ne'
    dsimp [u₂]; push_cast; field_simp [hαc]; ring
  have hnorm_scaled : ‖(3 / (2 * (α : ℂ))) * taylorCoeffZero g 4‖ ≤
      max 1 ((1 + 17 * α ^ 2) / 3) := by
    rcases hr₁.eq_or_lt with hr_eq | hr_lt
    · have hval :
          (3 / (2 * (α : ℂ))) * taylorCoeffZero g 4 =
            (((1 + 17 * α ^ 2) / 3 : ℝ) : ℂ) := by
        rw [hscaled, hr_eq]; norm_num
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact le_max_right _ _
    · let A : ℝ := (1 + 17 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))
      let B : ℝ := 5 * α * r
      let C : ℝ := -r
      have hu_pos : 0 < 1 - r ^ 2 := by nlinarith
      have huc : (1 - (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hu_pos.ne'
      have hfactor :
          (3 / (2 * (α : ℂ))) * taylorCoeffZero g 4 =
            ((1 - r ^ 2 : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2 + u₂) := by
        rw [hscaled]; dsimp [A, B, C]; push_cast; field_simp [huc]; ring
      have htri :
          ‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2 + u₂‖ ≤
            ‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + 1 - ‖t₂‖ ^ 2 := by
        have := norm_add_le ((A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2) u₂
        linarith
      have hY := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C
        (mem_closedBall_zero_iff.mpr ht₂)
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      calc (1 - r ^ 2) * ‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2 + u₂‖
          ≤ (1 - r ^ 2) * choiKimSugawaY A B C :=
            mul_le_mul_of_nonneg_left (htri.trans hY) hu_pos.le
        _ ≤ max 1 ((1 + 17 * α ^ 2) / 3) := maOwa_choiKimSugawaY_bound hα₀ hα₁ hr₀ hr_lt
  simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hα₀.le, hnorm_a4] at hnorm_scaled
  rw [stronglyStarlikeFourthCoeffBound_eq_mul_max hα₀.le]
  calc ‖taylorCoeffZero f 4‖
      = (2 * α / 3) * (3 / (2 * α) * ‖taylorCoeffZero f 4‖) := by field_simp [hα₀.ne']
    _ ≤ (2 * α / 3) * max 1 ((1 + 17 * α ^ 2) / 3) :=
        mul_le_mul_of_nonneg_left hnorm_scaled (by positivity)

/-- Sharpness of the first branch $2 \alpha / 3$ of `Complex.stronglyStarlikeFourthCoeffBound` on
$\mathcal{S}^*_\alpha$ for $0 < \alpha \le \sqrt{2/17}$, realized by
`logDerivNormalized f z = ((1 + z^3)/(1 - z^3)) ^ α`. -/
theorem exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_four_eq_first {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ Real.sqrt (2 / 17)) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧ ‖taylorCoeffZero f 4‖ = 2 * α / 3 := by
  have hα_le_one : α ≤ 1 := by
    have hsq : (Real.sqrt (2 / 17)) ^ 2 = 2 / 17 := Real.sq_sqrt (by norm_num)
    exact hα₁.trans (by nlinarith [Real.sqrt_nonneg (2 / 17)])
  let p : ℂ → ℂ := fun z ↦ (1 + z ^ 3) / (1 - z ^ 3)
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_cayleyKernel_cube
  obtain ⟨f, hf, hlog⟩ := exists_isStronglyStarlikeOfOrder_eq_cpow hα₀ hα_le_one hp
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 3) 0 := by fun_prop
  have hev : (fun z : ℂ ↦ (1 - z ^ 3) * p z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + z ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hz_ne : 1 - z ^ 3 ≠ 0 := fun h0 ↦ by
      have hn : ‖z ^ 3‖ = 1 := by rw [show z ^ 3 = 1 by linear_combination -h0, norm_one]
      have : ‖z‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
      rw [norm_pow] at hn; linarith
    simp [p, mul_div_cancel₀ _ hz_ne]
  have hp0 : taylorCoeffZero p 0 = 1 := by simp [taylorCoeffZero_zero, p]
  have hD0 : (1 - (0 : ℂ) ^ 3) = 1 := by norm_num
  have hpoly (s : ℂ) (k : ℕ) : taylorCoeffZero (fun z : ℂ ↦ 1 + s * z ^ 3) k =
      if k = 0 then 1 else if k = 3 then s else 0 := by
    refine taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z : ℂ ↦ 1 + s * z ^ 3)
      (a := fun m : ℕ ↦ if m = 0 then (1 : ℂ) else if m = 3 then s else 0) (fun z _ ↦ ?_) k
    have hfin : ∑ m ∈ Finset.range 4,
        (if m = 0 then (1 : ℂ) else if m = 3 then s else 0) * z ^ m = 1 + s * z ^ 3 := by
      simp [Finset.sum_range_succ]
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hm0 : m ≠ 0 := by omega
    have hm3 : m ≠ 3 := by omega
    simp [hm0, hm3]
  have hD_coeff : ∀ k : ℕ, taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 3) k =
      if k = 0 then 1 else if k = 3 then -1 else 0 := fun k ↦ by
    simpa [sub_eq_add_neg] using hpoly (-1) k
  have hN : ∀ n : ℕ, taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 3) n =
      if n = 0 then 1 else if n = 3 then 1 else 0 := fun n ↦ by
    simpa using hpoly 1 n
  have hrec := fun n ↦ taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hp_an hD0 hev n
  have hc1 : taylorCoeffZero p 1 = 0 := by
    have hr := hrec 1
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton, hN 1, hD_coeff 1] at hr
    simpa using hr
  have hc2 : taylorCoeffZero p 2 = 0 := by
    have hr := hrec 2
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide), hN 2] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hD_coeff, hp0, hc1] at hr
    simpa using hr
  have hc3 : taylorCoeffZero p 3 = 2 := by
    have hr := hrec 3
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hN 3] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hD_coeff, hp0, hc1, hc2] at hr
    norm_num at hr
    linear_combination hr
  have ha4 := (taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hf.isNormalizedAnalytic
    (fun z hz ↦ hf.dslope_ne_zero hz) hp hlog).2.2
  rw [hc1, hc2, hc3] at ha4
  have ha4_val : taylorCoeffZero f 4 = ((2 * α / 3 : ℝ) : ℂ) := by
    rw [ha4]; push_cast; ring
  refine ⟨f, hf, ?_⟩
  rw [ha4_val, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Sharpness of the second branch $2 \alpha (1 + 17 \alpha^2) / 9$ of
`Complex.stronglyStarlikeFourthCoeffBound` at `Complex.stronglyStarlikeAsymExtremal α`. -/
theorem norm_taylorCoeff_four_stronglyStarlikeAsymExtremal {α : ℝ} (hα : 0 ≤ α) :
    ‖taylorCoeffZero (stronglyStarlikeAsymExtremal α) 4‖ = 2 * α * (1 + 17 * α ^ 2) / 9 := by
  obtain ⟨_, _, ha4, _⟩ := taylorCoeffZero_two_to_five_stronglyStarlikeAsymExtremal α
  have hcast :
      taylorCoeffZero (stronglyStarlikeAsymExtremal α) 4 =
        ((2 * α * (1 + 17 * α ^ 2) / 9 : ℝ) : ℂ) := by
    rw [ha4]; push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end FourthCoeff

end Complex
