module

public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlikeExtremal

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax

/-!
# Sharp Third Hankel Bound $|a_2 a_3 - a_4|$ for Strongly Starlike Functions

Proves the sharp three-branch upper bound of Cho, Kowalczyk, Kwon, Lecko, and Sim (2017)
on $|a_2 a_3 - a_4|$ over the class $\mathcal{S}^*_\alpha$
(`Complex.IsStronglyStarlikeOfOrder`) for every order $\alpha \in (0, 1]$, together with explicit
sharpness constructions in all three regimes: the $3$-fold symmetric cubic Carathéodory map
$(1 + z^3)/(1 - z^3)$ for $0 < \alpha \le \alpha_0$, the interior real-parameter Carathéodory
kernel $(1 - z^2)/(1 - 2 r_* z + z^2)$ for $\alpha_0 < \alpha < (2 + \sqrt{34})/10$, and the
asymmetric extremal `Complex.stronglyStarlikeAsymExtremal` for $(2 + \sqrt{34})/10 \le \alpha \le
1$.

## Main declarations

- `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_two_mul_three_sub_four_le`: sharp upper
  bound `‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤
  stronglyStarlikeThirdHankelBound α` for `0 < α ≤ 1` and `IsStronglyStarlikeOfOrder α f`.
- `Complex.exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_le_choAlphaZero`: sharpness in the
  first regime `0 < α ≤ choAlphaZero`.
- `Complex.exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_choAlphaZero_lt`: sharpness in the
  middle regime `choAlphaZero < α < (2 + Real.sqrt 34) / 10`.
- `Complex.norm_taylorCoeff_two_mul_three_sub_four_stronglyStarlikeAsymExtremal` and
  `Complex.exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_break_le`: sharpness in the upper
  regime `(2 + Real.sqrt 34) / 10 ≤ α ≤ 1`.
- `Complex.exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_two_mul_three_sub_four_eq`: bundled
  sharpness theorem across the entire range `0 < α ≤ 1`.

## References

* Pradip Das, Nabadwip Sarkar, *Directional Coefficient Inequalities for Strongly Starlike
  Mappings in Complex Banach Spaces*, arXiv:2610.20849 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Algebraic threshold inequalities and the Choi–Kim–Sugawa reduction -/

section ThresholdAlgebra

private noncomputable def thirdHankelScaledBound (α : ℝ) : ℝ :=
  (3 / (2 * α)) * stronglyStarlikeThirdHankelBound α

private lemma thirdHankelScaledBound_of_le_choAlphaZero {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ choAlphaZero) :
    thirdHankelScaledBound α = 1 := by
  rw [thirdHankelScaledBound, stronglyStarlikeThirdHankelBound_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hα h]
  field_simp [hα₀.ne']

private lemma thirdHankelScaledBound_of_choAlphaZero_lt {α : ℝ} (hα₀ : choAlphaZero < α)
    (hα₁ : α < (2 + Real.sqrt 34) / 10) :
    thirdHankelScaledBound α =
      ((2 * α + 1) / 3) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) := by
  have hnot : ¬ α ≤ choAlphaZero := not_le.mpr hα₀
  have hpos : 0 < α := choAlphaZero_mem_Ioo.1.trans hα₀
  rw [thirdHankelScaledBound, stronglyStarlikeThirdHankelBound_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hα₁ h]
  field_simp [hpos.ne']
  ring

private lemma thirdHankelScaledBound_of_break_le {α : ℝ}
    (hα : (2 + Real.sqrt 34) / 10 ≤ α) :
    thirdHankelScaledBound α = (10 * α ^ 2 - 1) / 3 := by
  have hlt1 : choAlphaZero < α := choAlphaZero_lt_break.2.1.trans_le hα
  have hpos : 0 < α := choAlphaZero_mem_Ioo.1.trans hlt1
  have hnot1 : ¬ α ≤ choAlphaZero := not_le.mpr hlt1
  have hnot2 : ¬ α < (2 + Real.sqrt 34) / 10 := not_lt.mpr hα
  rw [thirdHankelScaledBound, stronglyStarlikeThirdHankelBound_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
  field_simp [hpos.ne']
  ring

private lemma choPoly_factor {α : ℝ} :
    16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 =
      (α - choAlphaZero) *
        (16 * (α ^ 2 + α * choAlphaZero + choAlphaZero ^ 2) +
          69 * (α + choAlphaZero) - 15) := by
  linear_combination choAlphaZero_poly

private lemma choPoly_sign_of_le {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ choAlphaZero) :
    16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 ≤ 0 := by
  have hlo : (11 / 20 : ℝ) < choAlphaZero := choAlphaZero_bounds.1
  have hpos : 0 < 16 * (α ^ 2 + α * choAlphaZero + choAlphaZero ^ 2) +
      69 * (α + choAlphaZero) - 15 := by nlinarith
  rw [choPoly_factor]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) hpos.le

private lemma choPoly_pos_of_lt {α : ℝ} (hα : choAlphaZero < α) :
    0 < 16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 := by
  have hlo : (11 / 20 : ℝ) < choAlphaZero := choAlphaZero_bounds.1
  have h0 : 0 ≤ α := (choAlphaZero_mem_Ioo.1.trans hα).le
  have hpos : 0 < 16 * (α ^ 2 + α * choAlphaZero + choAlphaZero ^ 2) +
      69 * (α + choAlphaZero) - 15 := by nlinarith
  rw [choPoly_factor]
  exact mul_pos (sub_pos.mpr hα) hpos

private lemma sqrt34_bounds : (58 / 10 : ℝ) < Real.sqrt 34 ∧ Real.sqrt 34 < 59 / 10 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma ten_sq_sub_four_sub_three_neg {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < (2 + Real.sqrt 34) / 10) :
    10 * α ^ 2 - 4 * α - 3 < 0 := by
  have hsq : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have h1 : 10 * α - 2 < Real.sqrt 34 := by linarith
  have h2 : (10 * α - 2) ^ 2 < 34 := by
    rcases le_or_gt (10 * α - 2) 0 with hle | hpos
    · have hge : -(Real.sqrt 34) < 10 * α - 2 := by linarith [sqrt34_bounds.1]
      nlinarith
    · nlinarith [sqrt34_bounds.1]
  nlinarith

private lemma ten_sq_sub_four_sub_three_nonneg {α : ℝ} (hα : (2 + Real.sqrt 34) / 10 ≤ α) :
    0 ≤ 10 * α ^ 2 - 4 * α - 3 := by
  have hsq : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 34 ≤ 10 * α - 2 := by linarith
  have hpos : 0 ≤ Real.sqrt 34 := Real.sqrt_nonneg 34
  nlinarith

private lemma one_le_thirdHankelScaledBound {α : ℝ} (hα₀ : 0 < α) :
    1 ≤ thirdHankelScaledBound α := by
  rcases le_or_gt α choAlphaZero with hle | hgt
  · rw [thirdHankelScaledBound_of_le_choAlphaZero hα₀ hle]
  · rcases lt_or_ge α ((2 + Real.sqrt 34) / 10) with hlt | hge
    · rw [thirdHankelScaledBound_of_choAlphaZero_lt hgt hlt]
      have hα_lt : α < 1 := hlt.trans choAlphaZero_lt_break.2.2
      have hden : 0 < (1 - α) * (5 * α + 2) := mul_pos (sub_pos.mpr hα_lt) (by linarith)
      have hpoly : 0 < 16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 := choPoly_pos_of_lt hgt
      have hsq_le : (1 : ℝ) ^ 2 ≤
          (((2 * α + 1) / 3) *
            Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))) ^ 2 := by
        rw [one_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hden.le),
          div_pow, div_mul_div_comm, one_le_div (by positivity)]
        linear_combination hpoly
      exact le_of_sq_le_sq hsq_le (by positivity)
    · rw [thirdHankelScaledBound_of_break_le hge]
      have hlo : (78 / 100 : ℝ) < α := by linarith [sqrt34_bounds.1]
      nlinarith

private lemma ten_sq_sub_one_div_three_le_thirdHankelScaledBound {α : ℝ} (hα₀ : 0 < α) :
    (10 * α ^ 2 - 1) / 3 ≤ thirdHankelScaledBound α := by
  rcases le_or_gt α choAlphaZero with hle | hgt
  · have hlt : α < 14 / 25 := hle.trans_lt choAlphaZero_bounds.2
    have h1 : (10 * α ^ 2 - 1) / 3 ≤ 1 := by nlinarith
    exact h1.trans_eq (thirdHankelScaledBound_of_le_choAlphaZero hα₀ hle).symm
  · rcases lt_or_ge α ((2 + Real.sqrt 34) / 10) with hlt | hge
    · rw [thirdHankelScaledBound_of_choAlphaZero_lt hgt hlt]
      rcases le_or_gt (10 * α ^ 2 - 1) 0 with hneg | hpos
      · have hnonneg : 0 ≤ ((2 * α + 1) / 3) *
            Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) := by positivity
        linarith
      · have hα_lt : α < 1 := hlt.trans choAlphaZero_lt_break.2.2
        have hden : 0 < (1 - α) * (5 * α + 2) := mul_pos (sub_pos.mpr hα_lt) (by linarith)
        have hsq_le : ((10 * α ^ 2 - 1) / 3) ^ 2 ≤
            (((2 * α + 1) / 3) *
              Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hden.le),
            div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
          have hid :
              9 * (2 * (2 * α + 1) ^ 3 - (1 - α) * (5 * α + 2) * (10 * α ^ 2 - 1) ^ 2) =
                9 * α * (5 * α + 1) * (10 * α ^ 2 - 4 * α - 3) ^ 2 := by ring
          have hpos_id : 0 ≤ 9 * α * (5 * α + 1) * (10 * α ^ 2 - 4 * α - 3) ^ 2 := by positivity
          linarith
        exact le_of_sq_le_sq hsq_le (by positivity)
    · rw [thirdHankelScaledBound_of_break_le hge]

private lemma middle_branch_le_thirdHankelScaledBound_of_lt_break {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < (2 + Real.sqrt 34) / 10) :
    ((2 * α + 1) / 3) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) ≤
      thirdHankelScaledBound α := by
  rcases le_or_gt α choAlphaZero with hle | hgt
  · rw [thirdHankelScaledBound_of_le_choAlphaZero hα₀ hle]
    have hα_lt : α < 1 := hα₁.trans choAlphaZero_lt_break.2.2
    have hden : 0 < (1 - α) * (5 * α + 2) := mul_pos (sub_pos.mpr hα_lt) (by linarith)
    have hpoly : 16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 ≤ 0 :=
      choPoly_sign_of_le hα₀.le hle
    have hsq_le :
        (((2 * α + 1) / 3) *
          Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [one_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hden.le),
        div_pow, div_mul_div_comm, div_le_one (by positivity)]
      linear_combination hpoly
    exact le_of_sq_le_sq hsq_le zero_le_one
  · rw [thirdHankelScaledBound_of_choAlphaZero_lt hgt hα₁]

private lemma cubic_P1_le_thirdHankelScaledBound {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (2 * α + 1) * r - (2 * (1 - α) * (5 * α + 2) / 3) * r ^ 3 ≤
      thirdHankelScaledBound α := by
  let D : ℝ := 2 * (1 - α) * (5 * α + 2) / 3
  change (2 * α + 1) * r - D * r ^ 3 ≤ thirdHankelScaledBound α
  rcases lt_or_ge α ((2 + Real.sqrt 34) / 10) with hlt | hge
  · have hα_lt : α < 1 := hlt.trans choAlphaZero_lt_break.2.2
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    rcases le_or_gt ((2 * α + 1) * r - D * r ^ 3) 0 with hneg | hpos
    · exact hneg.trans (zero_le_one.trans (one_le_thirdHankelScaledBound hα₀))
    · have hDr : D * r ^ 2 ≤ 2 * α + 1 := by
        by_contra hgt
        have hgt' : 2 * α + 1 < D * r ^ 2 := not_le.mp hgt
        have hr_pos : 0 < r := lt_of_le_of_ne hr₀ fun h0 ↦ by subst h0; linarith
        have : (2 * α + 1) * r - D * r ^ 3 = r * ((2 * α + 1) - D * r ^ 2) := by ring
        nlinarith
      have hfac :
          4 * (2 * α + 1) ^ 3 - 27 * D * ((2 * α + 1) * r - D * r ^ 3) ^ 2 =
            (4 * (2 * α + 1) - 3 * D * r ^ 2) * (2 * α + 1 - 3 * D * r ^ 2) ^ 2 := by ring
      have hdiff_nonneg :
          0 ≤ (4 * (2 * α + 1) - 3 * D * r ^ 2) * (2 * α + 1 - 3 * D * r ^ 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hmid_sq :
          ((2 * α + 1) * r - D * r ^ 3) ^ 2 ≤
            (((2 * α + 1) / 3) *
              Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))) ^ 2 := by
        have hden : 0 < (1 - α) * (5 * α + 2) := mul_pos (sub_pos.mpr hα_lt) (by linarith)
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hden.le), div_pow, div_mul_div_comm]
        have heq_rhs :
            (2 * α + 1) ^ 2 * (2 * (2 * α + 1)) / ((3 : ℝ) ^ 2 * ((1 - α) * (5 * α + 2))) =
              4 * (2 * α + 1) ^ 3 / (27 * D) := by
          dsimp only [D]
          field_simp [hden.ne']
          ring
        rw [heq_rhs, le_div_iff₀ (by positivity)]
        linarith
      exact (le_of_sq_le_sq hmid_sq (by positivity)).trans
        (middle_branch_le_thirdHankelScaledBound_of_lt_break hα₀ hlt)
  · rw [thirdHankelScaledBound_of_break_le hge]
    have hD_nonneg : 0 ≤ D := by
      dsimp only [D]
      have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
      have h2 : 0 ≤ 5 * α + 2 := by linarith
      positivity
    have hslope : 0 ≤ (2 * α + 1) - 3 * D := by
      dsimp only [D]
      linarith [ten_sq_sub_four_sub_three_nonneg hge]
    have hsum : 1 + r + r ^ 2 ≤ 3 := by nlinarith
    have hdiff :
        (10 * α ^ 2 - 1) / 3 - ((2 * α + 1) * r - D * r ^ 3) =
          (1 - r) * ((2 * α + 1) - D * (1 + r + r ^ 2)) := by dsimp only [D]; ring
    have hge_diff : 0 ≤ (1 - r) * ((2 * α + 1) - D * (1 + r + r ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hr₁) (by nlinarith)
    linarith

private lemma interior_P2_le_thirdHankelScaledBound {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (h10 : 1 < 10 * α ^ 2) (hr₀ : 0 ≤ r) (hr₁ : 2 * α * r < 2 * (1 - r)) :
    1 - (1 - α ^ 2) * r ^ 2 + ((13 * α ^ 2 - 1) / 3) * r ^ 3 ≤
      thirdHankelScaledBound α := by
  let P2 : ℝ → ℝ := fun x ↦ 1 - (1 - α ^ 2) * x ^ 2 + ((13 * α ^ 2 - 1) / 3) * x ^ 3
  change P2 r ≤ thirdHankelScaledBound α
  rcases le_or_gt (((13 * α ^ 2 - 1) / 3) * r - (1 - α ^ 2)) 0 with hle | hgt
  · have hP2_le : P2 r ≤ 1 := by
      dsimp only [P2]
      have : P2 r - 1 = r ^ 2 * (((13 * α ^ 2 - 1) / 3) * r - (1 - α ^ 2)) := by ring
      nlinarith [sq_nonneg r]
    exact hP2_le.trans (one_le_thirdHankelScaledBound hα₀)
  · let r0 : ℝ := 1 / (1 + α)
    have h1α : 0 < 1 + α := by linarith
    have hr0_pos : 0 < r0 := div_pos one_pos h1α
    have hr0_le : r0 ≤ 1 := div_le_one_of_le₀ (by linarith) h1α.le
    have hr_lt_r0 : r < r0 := by rw [lt_div_iff₀ h1α]; linarith
    have hP2_mono : P2 r ≤ P2 r0 := by
      dsimp only [P2]
      have h13 : 0 < (13 * α ^ 2 - 1) / 3 := by linarith
      have hr2 : r ^ 2 ≤ r0 ^ 2 := by nlinarith
      have hlin : ((13 * α ^ 2 - 1) / 3) * r ≤ ((13 * α ^ 2 - 1) / 3) * r0 := by nlinarith
      have h1 : 0 ≤ r0 ^ 2 * (((13 * α ^ 2 - 1) / 3) * r0 - (1 - α ^ 2)) -
          r ^ 2 * (((13 * α ^ 2 - 1) / 3) * r - (1 - α ^ 2)) := by
        nlinarith [sq_nonneg r, sq_nonneg r0]
      linarith
    have hP2_eq_P1 :
        P2 r0 = (2 * α + 1) * r0 - (2 * (1 - α) * (5 * α + 2) / 3) * r0 ^ 3 := by
      dsimp only [P2, r0]; field_simp [h1α.ne']; ring
    exact hP2_mono.trans (hP2_eq_P1 ▸
      cubic_P1_le_thirdHankelScaledBound hα₀ hα₁ hr0_pos.le hr0_le)

private lemma upper_regime_bound {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (h10 : 1 < 10 * α ^ 2)
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    (1 - r ^ 2) *
        choiKimSugawaY ((1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))) (2 * α * r) (-r) ≤
      thirdHankelScaledBound α := by
  let A : ℝ := (1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))
  let B : ℝ := 2 * α * r
  let C : ℝ := -r
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hA_neg : A < 0 := div_neg_of_neg_of_pos (by nlinarith [pow_pos hr₀ 3]) (by positivity)
  have hAC : 0 ≤ A * C := (mul_pos_of_neg_of_neg hA_neg (by linarith)).le
  have habsA : |A| = (10 * α ^ 2 - 1) * r ^ 3 / (3 * (1 - r ^ 2)) := by
    rw [abs_of_neg hA_neg]; dsimp only [A]; ring
  have habsB : |B| = 2 * α * r := abs_of_pos (by positivity)
  have habsC : |C| = r := by dsimp only [C]; rw [abs_neg, abs_of_pos hr₀]
  rcases le_or_gt (2 * (1 - |C|)) |B| with hge | hlt
  · rw [choiKimSugawaY_of_mul_nonneg_of_ge hAC hge, habsA, habsB, habsC]
    have heq :
        (1 - r ^ 2) * ((10 * α ^ 2 - 1) * r ^ 3 / (3 * (1 - r ^ 2)) + 2 * α * r + r) =
          (2 * α + 1) * r - (2 * (1 - α) * (5 * α + 2) / 3) * r ^ 3 := by
      field_simp [h1r2.ne']; ring
    rw [heq]
    exact cubic_P1_le_thirdHankelScaledBound hα₀ hα₁ hr₀.le hr₁.le
  · rw [choiKimSugawaY_of_mul_nonneg_of_lt hAC hlt, habsA, habsC]
    have h1r : 0 < 1 - r := sub_pos.mpr hr₁
    have heq :
        (1 - r ^ 2) *
            (1 + (10 * α ^ 2 - 1) * r ^ 3 / (3 * (1 - r ^ 2)) + B ^ 2 / (4 * (1 - r))) =
          1 - (1 - α ^ 2) * r ^ 2 + ((13 * α ^ 2 - 1) / 3) * r ^ 3 := by
      dsimp only [B]
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      field_simp [h1r2.ne', h1r.ne']; ring
    rw [heq]
    exact interior_P2_le_thirdHankelScaledBound hα₀ hα₁ h10 hr₀.le
      (by simpa [habsB, habsC] using hlt)

private lemma lower_regime_R3_bound {α r : ℝ} (hα₀ : 0 < α) (h10 : 10 * α ^ 2 < 1)
    (hr₀ : 0 < r) (hr₁ : r < 1)
    (hmin : min (4 * (1 + r) ^ 2) (4 * (1 - 10 * α ^ 2) * r ^ 2 / 3) ≤ 4 * α ^ 2 * r ^ 2)
    (hR2 : r * (2 * α * r - 4 * ((1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2)))) <
      ((1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))) * (2 * α * r)) :
    (1 - r ^ 2) *
        (((1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2)) + r) *
          Real.sqrt (1 - (2 * α * r) ^ 2 /
            (4 * ((1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))) * (-r)))) ≤ 1 := by
  let k : ℝ := (1 - 10 * α ^ 2) / 3
  let u : ℝ := 1 - r ^ 2
  have hu_pos : 0 < u := by dsimp only [u]; nlinarith
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  have hk_lt_one : k < 1 := by dsimp only [k]; nlinarith
  have hB_lt_left : 4 * α ^ 2 * r ^ 2 < 4 * (1 + r) ^ 2 := by
    have hα_lt : α < 1 := by nlinarith
    nlinarith
  have hle_mid : 4 * (1 - 10 * α ^ 2) * r ^ 2 / 3 ≤ 4 * α ^ 2 * r ^ 2 := by
    rcases min_cases (4 * (1 + r) ^ 2) (4 * (1 - 10 * α ^ 2) * r ^ 2 / 3) with h | h <;> linarith
  have hk_le_sq : k ≤ α ^ 2 := by dsimp only [k]; nlinarith [mul_pos hr₀ hr₀]
  have h13 : 1 ≤ 13 * α ^ 2 := by dsimp only [k] at hk_le_sq; linarith
  have hα_lo : (11 / 40 : ℝ) < α := by nlinarith
  have hα_hi : α < 1 / 3 := by nlinarith
  have hk_le_13 : k ≤ 1 / 13 := by dsimp only [k]; linarith
  have hA_eq : (1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2)) = k * r ^ 3 / u := by
    dsimp only [k, u]; field_simp [hu_pos.ne']
  have hR2_u : α * u < (2 + α) * k * (1 - u) := by
    rw [hA_eq] at hR2
    have hmul : 2 * r ^ 2 * (α * u - (2 + α) * k * r ^ 2) < 0 := by
      have hid : 2 * r ^ 2 * (α * u - (2 + α) * k * r ^ 2) =
          u * (r * (2 * α * r - 4 * (k * r ^ 3 / u)) - k * r ^ 3 / u * (2 * α * r)) := by
        field_simp [hu_pos.ne']; ring
      rw [hid]
      exact mul_neg_of_pos_of_neg hu_pos (sub_neg.mpr hR2)
    have hsub : α * u - (2 + α) * k * r ^ 2 < 0 := by
      nlinarith [mul_pos hr₀ hr₀]
    have hr2_eq : r ^ 2 = 1 - u := by dsimp only [u]; ring
    linarith
  have hden_pos : 0 < α + (2 + α) * k := by positivity
  have hu_lt : u < (2 + α) * k / (α + (2 + α) * k) := by
    rw [lt_div_iff₀ hden_pos]; linarith
  let A : ℝ := k * r ^ 3 / u
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hrad_eq :
      1 - (2 * α * r) ^ 2 / (4 * A * (-r)) = 1 + α ^ 2 * u / (k * r ^ 2) := by
    dsimp only [A]; field_simp [hr₀.ne', hu_pos.ne', hk_pos.ne']; ring
  have hrad_pos : 0 < 1 + α ^ 2 * u / (k * r ^ 2) := by positivity
  have hfront_eq : (1 - r ^ 2) * (A + r) = r * (k * (1 - u) + u) := by
    dsimp only [A]
    have hr2_eq : r ^ 2 = 1 - u := by dsimp only [u]; ring
    change u * (k * r ^ 3 / u + r) = r * (k * (1 - u) + u)
    field_simp [hu_pos.ne']
    rw [hr2_eq]
  have hsq_eq :
      ((1 - r ^ 2) * (A + r)) ^ 2 * (1 - (2 * α * r) ^ 2 / (4 * A * (-r))) =
        (k + (1 - k) * u) ^ 2 * (1 + (α ^ 2 - k) / k * u) := by
    rw [hrad_eq, hfront_eq]
    have hr2_eq : r ^ 2 = 1 - u := by dsimp only [u]; ring
    field_simp [hr₀.ne', hk_pos.ne']
    rw [hr2_eq]
    ring
  have hfac1_lt : k + (1 - k) * u < 320 / 429 := by
    have h1k : 0 < 1 - k := sub_pos.mpr hk_lt_one
    have hbound : k + (1 - k) * u < k + (1 - k) * ((2 + α) * k / (α + (2 + α) * k)) := by
      gcongr
    have hid :
        k + (1 - k) * ((2 + α) * k / (α + (2 + α) * k)) =
          2 * k * (1 + α) / (α + (2 + α) * k) := by
      field_simp [hden_pos.ne']; ring
    have hnum : 2 * k * (1 + α) < 8 / 39 := by nlinarith only [hk_pos, hk_le_13, hα_lo, hα_hi]
    have hden_gt : (11 / 40 : ℝ) < α + (2 + α) * k := by
      have : 0 < (2 + α) * k := by positivity
      linarith only [hα_lo, this]
    have hdiv : 2 * k * (1 + α) / (α + (2 + α) * k) < (8 / 39 : ℝ) / (11 / 40) := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      nlinarith only [hnum, hden_gt]
    linarith only [hbound, hid, hdiv, show (8 / 39 : ℝ) / (11 / 40) = 320 / 429 by norm_num]
  have hfac2_lt : 1 + (α ^ 2 - k) / k * u < 16 / 9 := by
    have hcoef : 0 ≤ (α ^ 2 - k) / k := div_nonneg (sub_nonneg.mpr hk_le_sq) hk_pos.le
    have hbound :
        1 + (α ^ 2 - k) / k * u ≤
          1 + (α ^ 2 - k) / k * ((2 + α) * k / (α + (2 + α) * k)) := by
      gcongr
    have hid :
        1 + (α ^ 2 - k) / k * ((2 + α) * k / (α + (2 + α) * k)) =
          α * (1 + α) ^ 2 / (α + (2 + α) * k) := by
      field_simp [hk_pos.ne', hden_pos.ne']; ring
    have h1 : (1 + α) ^ 2 < 16 / 9 := by nlinarith only [hα₀, hα_hi]
    have h2 : 0 ≤ (2 + α) * k := by positivity
    have hnum : α * (1 + α) ^ 2 < (α + (2 + α) * k) * (16 / 9) := by
      calc α * (1 + α) ^ 2 < α * (16 / 9) := mul_lt_mul_of_pos_left h1 hα₀
        _ ≤ (α + (2 + α) * k) * (16 / 9) := by linarith only [h2]
    have hdiv : α * (1 + α) ^ 2 / (α + (2 + α) * k) < 16 / 9 :=
      (div_lt_iff₀ hden_pos).mpr (by linarith only [hnum])
    linarith only [hbound, hid, hdiv]
  have hfac1_nonneg : 0 ≤ k + (1 - k) * u :=
    add_nonneg hk_pos.le (mul_nonneg (sub_nonneg.mpr hk_lt_one.le) hu_pos.le)
  have hfac2_nonneg : 0 ≤ 1 + (α ^ 2 - k) / k * u :=
    add_nonneg zero_le_one (mul_nonneg (div_nonneg (sub_nonneg.mpr hk_le_sq) hk_pos.le) hu_pos.le)
  have hsq_le :
      ((1 - r ^ 2) * (A + r) * Real.sqrt (1 - (2 * α * r) ^ 2 / (4 * A * (-r)))) ^ 2 ≤
        (1 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by rw [hrad_eq]; exact hrad_pos.le), hsq_eq]
    have h1_sq : (k + (1 - k) * u) ^ 2 < (320 / 429) ^ 2 :=
      pow_lt_pow_left₀ hfac1_lt hfac1_nonneg (by decide)
    have hprod : (k + (1 - k) * u) ^ 2 * (1 + (α ^ 2 - k) / k * u) ≤
        (320 / 429 : ℝ) ^ 2 * (16 / 9) :=
      mul_le_mul h1_sq.le hfac2_lt.le hfac2_nonneg (by positivity)
    linarith only [hprod, show (320 / 429 : ℝ) ^ 2 * (16 / 9) < 1 by norm_num]
  have hres := le_of_sq_le_sq hsq_le zero_le_one
  simpa [A, hA_eq, mul_assoc] using hres

private lemma lower_regime_bound {α r : ℝ} (hα₀ : 0 < α) (h10 : 10 * α ^ 2 ≤ 1)
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    (1 - r ^ 2) *
        choiKimSugawaY ((1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))) (2 * α * r) (-r) ≤ 1 := by
  let A : ℝ := (1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))
  let B : ℝ := 2 * α * r
  let C : ℝ := -r
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hα_lt_half : α < 1 / 2 := by nlinarith
  have h2α1_le : (1 - r ^ 2) * (2 * α + 1) * r ≤ 1 := by
    have hrr : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
    have heq : (1 - r ^ 2) * (2 * α + 1) * r = (r * (1 - r)) * (1 + r) * (2 * α + 1) := by ring
    rw [heq]
    calc (r * (1 - r)) * (1 + r) * (2 * α + 1)
        ≤ (1 / 4) * (1 + r) * (2 * α + 1) := by gcongr
      _ ≤ (1 / 4) * 2 * 2 := by gcongr <;> linarith
      _ = 1 := by norm_num
  have habsB : |B| = 2 * α * r := abs_of_pos (by positivity)
  have habsC : |C| = r := by dsimp only [C]; rw [abs_neg, abs_of_pos hr₀]
  rcases eq_or_lt_of_le h10 with h10_eq | h10_lt
  · have hA0 : A = 0 := by dsimp only [A]; rw [h10_eq]; ring
    have hAC : 0 ≤ A * C := by rw [hA0, zero_mul]
    rcases le_or_gt (2 * (1 - |C|)) |B| with hge | hlt
    · rw [choiKimSugawaY_of_mul_nonneg_of_ge hAC hge, hA0, abs_zero, habsB, habsC]
      have heq : (1 - r ^ 2) * (0 + 2 * α * r + r) = (1 - r ^ 2) * (2 * α + 1) * r := by ring
      rw [heq]; exact h2α1_le
    · rw [choiKimSugawaY_of_mul_nonneg_of_lt hAC hlt, hA0, abs_zero, habsC]
      have heq : (1 - r ^ 2) * (1 + 0 + B ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 * (1 - α ^ 2 * (1 + r)) := by
        dsimp only [B]
        have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        field_simp [h1r.ne']; ring
      rw [heq]; nlinarith [sq_nonneg r]
  · have hA_pos : 0 < A := div_pos (by nlinarith [pow_pos hr₀ 3]) (by positivity)
    have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA_pos (by linarith)
    have habsA : |A| = A := abs_of_pos hA_pos
    have hzpow : C ^ (-2 : ℤ) - 1 = (1 - r ^ 2) / r ^ 2 := by
      have : C ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by
        dsimp only [C]
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, neg_sq]
      rw [this]; field_simp [hr₀.ne']
    have h4AC : -4 * A * C * (C ^ (-2 : ℤ) - 1) = 4 * (1 - 10 * α ^ 2) * r ^ 2 / 3 := by
      rw [hzpow]; dsimp only [A, C]; field_simp [hr₀.ne', h1r2.ne']
    by_cases hY1 : -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)
    · rw [choiKimSugawaY_of_mul_neg_of_first hAC hY1.1 hY1.2, habsA, habsC]
      have heq : (1 - r ^ 2) * (1 - A + B ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 * (1 - α ^ 2 - α ^ 2 * r + ((1 - 10 * α ^ 2) / 3) * r) := by
        dsimp only [A, B]; field_simp [h1r2.ne', h1r.ne']; ring
      rw [heq]; nlinarith [sq_nonneg r]
    · by_cases hY2 : B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1))
      · rw [choiKimSugawaY_of_mul_neg_of_second hAC hY2, habsA, habsC]
        have heq : (1 - r ^ 2) * (1 + A + B ^ 2 / (4 * (1 + r))) =
            1 - r ^ 2 * (1 - α ^ 2 * (1 - r) - ((1 - 10 * α ^ 2) / 3) * r) := by
          dsimp only [A, B]
          have h1pr : 0 < 1 + r := by linarith
          field_simp [h1r2.ne', h1pr.ne']; ring
        rw [heq]; nlinarith [sq_nonneg r]
      · have hmin : min (4 * (1 + r) ^ 2) (4 * (1 - 10 * α ^ 2) * r ^ 2 / 3) ≤
            4 * α ^ 2 * r ^ 2 := by
          have hnot := not_lt.mp hY2
          have hBsq : B ^ 2 = 4 * α ^ 2 * r ^ 2 := by dsimp only [B]; ring
          rw [habsC, h4AC, hBsq] at hnot
          exact hnot
        rw [choiKimSugawaY_of_mul_neg_of_otherwise hAC hY1 (not_lt.mp hY2)]
        have hnoR1 : |A * B| < |C| * (|B| + 4 * |A|) := by
          rw [abs_mul A B, habsA, habsB, habsC]; nlinarith
        rcases le_or_gt |A * B| (|C| * (|B| - 4 * |A|)) with hR2 | hR3
        · rw [choiKimSugawaR_of_le_second hAC hR2, habsA, habsB, habsC]
          have hle : (1 - r ^ 2) * (-A + 2 * α * r + r) ≤ (1 - r ^ 2) * (2 * α + 1) * r := by
            have : (1 - r ^ 2) * (-A + 2 * α * r + r) =
                (1 - r ^ 2) * (2 * α + 1) * r - (1 - r ^ 2) * A := by ring
            nlinarith
          exact hle.trans h2α1_le
        · rw [choiKimSugawaR_of_otherwise hnoR1 hR3, habsA, habsC]
          have hR3' : r * (2 * α * r - 4 * A) < A * (2 * α * r) := by
            rw [abs_mul A B, habsA, habsB, habsC] at hR3; exact hR3
          exact lower_regime_R3_bound hα₀ h10_lt hr₀ hr₁ hmin hR3'

end ThresholdAlgebra

/-! ### Main third-order Hankel inequality on $\mathcal{S}^*_\alpha$ -/

section ThirdHankelUpperBound

/-- Sharp three-branch upper bound of Cho–Kowalczyk–Kwon–Lecko–Sim: for every `0 < α ≤ 1` and
every strongly starlike function `f` of order `α`, the third-order Hankel-type functional
`|a₂ a₃ - a₄|` is bounded above by `Complex.stronglyStarlikeThirdHankelBound α`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_two_mul_three_sub_four_le {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤
      stronglyStarlikeThirdHankelBound α := by
  let a₂ : ℂ := taylorCoeffZero f 2
  have hex : ∃ u : ℂ, ‖u‖ = 1 ∧ u * a₂ = (‖a₂‖ : ℂ) := by
    by_cases ha₂ : a₂ = 0
    · refine ⟨1, norm_one, ?_⟩; simp [ha₂]
    · refine ⟨(‖a₂‖ : ℂ) / a₂, ?_, div_mul_cancel₀ _ ha₂⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr ha₂)]
  obtain ⟨u, hu, hua₂⟩ := hex
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hg : IsStronglyStarlikeOfOrder α g := hf.conj_unit hu
  have hnorm_eq :
      ‖taylorCoeffZero g 2 * taylorCoeffZero g 3 - taylorCoeffZero g 4‖ =
        ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ := by
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 1,
      hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 2,
      hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 3]
    have halg : (u ^ 1 * taylorCoeffZero f 2) * (u ^ 2 * taylorCoeffZero f 3) -
        u ^ 3 * taylorCoeffZero f 4 =
        u ^ 3 * (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4) := by ring
    rw [halg, norm_mul, norm_pow, hu, one_pow, one_mul]
  rw [← hnorm_eq]
  obtain ⟨hg_norm, hgd, p, hp, hlog⟩ :=
    (isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mp hg
  obtain ⟨hb2, hb3, hb4⟩ :=
    taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hg_norm hgd hp hlog
  obtain ⟨t₁, t₂, t₃, _, ht₁, ht₂, ht₃, _, hc1, hc2, hc3, _⟩ :=
    hp.exists_coeff_one_to_four_repr
  have hg2 : taylorCoeffZero g 2 = (‖a₂‖ : ℂ) := by
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 1, pow_one]; exact hua₂
  let r : ℝ := ‖a₂‖ / (2 * α)
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have ht₁_eq : t₁ = (r : ℂ) := by
    have h2α : (2 * (α : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα₀.ne')
    have heq : (2 * (α : ℂ)) * t₁ = (‖a₂‖ : ℂ) := by
      calc (2 * (α : ℂ)) * t₁ = (α : ℂ) * (2 * t₁) := by ring
        _ = (α : ℂ) * taylorCoeffZero p 1 := by rw [hc1]
        _ = taylorCoeffZero g 2 := hb2.symm
        _ = (‖a₂‖ : ℂ) := hg2
    calc t₁ = (2 * (α : ℂ))⁻¹ * ((2 * (α : ℂ)) * t₁) := by rw [inv_mul_cancel_left₀ h2α]
      _ = (2 * (α : ℂ))⁻¹ * (‖a₂‖ : ℂ) := by rw [heq]
      _ = (r : ℂ) := by dsimp only [r]; push_cast; ring
  have hr₁ : r ≤ 1 := by
    have hnt : ‖t₁‖ = r := by rw [ht₁_eq, Complex.norm_real, Real.norm_of_nonneg hr₀]
    linarith
  let u₂ : ℂ := ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃
  have hu₂ : ‖u₂‖ ≤ 1 - ‖t₂‖ ^ 2 := by
    dsimp only [u₂]
    have hnonneg : 0 ≤ 1 - ‖t₂‖ ^ 2 := by nlinarith [norm_nonneg t₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact mul_le_of_le_one_right hnonneg ht₃
  have hconj : starRingEnd ℂ t₁ = (r : ℂ) := by rw [ht₁_eq, Complex.conj_ofReal]
  have hnorm_t1 : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - (r : ℂ) ^ 2 := by
    have : ‖t₁‖ = r := by rw [ht₁_eq, Complex.norm_real, Real.norm_of_nonneg hr₀]
    rw [this]; push_cast; rfl
  have hrepr :
      taylorCoeffZero g 2 * taylorCoeffZero g 3 - taylorCoeffZero g 4 =
        -(2 * (α : ℂ) / 3) *
          ((((1 - 10 * α ^ 2) / 3 * r ^ 3 : ℝ) : ℂ) +
            ((1 - r ^ 2 : ℝ) : ℂ) * (u₂ + (2 * α * r : ℝ) * t₂ - (r : ℝ) * t₂ ^ 2)) := by
    rw [hb2, hb3, hb4, hc1, hc2, hc3, hconj, hnorm_t1, ht₁_eq]
    dsimp only [u₂]
    push_cast
    ring
  have hnorm_expr :
      ‖taylorCoeffZero g 2 * taylorCoeffZero g 3 - taylorCoeffZero g 4‖ =
        (2 * α / 3) *
          ‖(((1 - 10 * α ^ 2) / 3 * r ^ 3 : ℝ) : ℂ) +
            ((1 - r ^ 2 : ℝ) : ℂ) * (u₂ + (2 * α * r : ℝ) * t₂ - (r : ℝ) * t₂ ^ 2)‖ := by
    rw [hrepr, norm_mul, norm_neg]
    have hcoeff : ‖(2 * (α : ℂ) / 3)‖ = 2 * α / 3 := by
      have : (2 * (α : ℂ) / 3) = ((2 * α / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcoeff]
  rw [hnorm_expr]
  have htarget :
      stronglyStarlikeThirdHankelBound α = (2 * α / 3) * thirdHankelScaledBound α := by
    rw [thirdHankelScaledBound]; field_simp [hα₀.ne']
  rw [htarget]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_lt_of_le hr₁ with hr1 | hr_lt
  · rw [hr1]
    simp only [one_pow, mul_one, sub_self, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt (10 * α ^ 2) 1 with h10 | h10
    · have h1 : |(1 - 10 * α ^ 2) / 3| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg α]
      exact h1.trans (one_le_thirdHankelScaledBound hα₀)
    · rw [abs_of_neg (by linarith), show -((1 - 10 * α ^ 2) / 3) = (10 * α ^ 2 - 1) / 3 by ring]
      exact ten_sq_sub_one_div_three_le_thirdHankelScaledBound hα₀
  · rcases eq_or_lt_of_le hr₀ with hr0 | hr_pos
    · rw [← hr0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Complex.ofReal_zero, sub_zero, Complex.ofReal_one, zero_mul, add_zero, one_mul, zero_add]
      have h1 : ‖u₂‖ ≤ 1 := hu₂.trans (by nlinarith [norm_nonneg t₂])
      exact h1.trans (one_le_thirdHankelScaledBound hα₀)
    · let A : ℝ := (1 - 10 * α ^ 2) * r ^ 3 / (3 * (1 - r ^ 2))
      let B : ℝ := 2 * α * r
      let C : ℝ := -r
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
      have hid :
          (((1 - 10 * α ^ 2) / 3 * r ^ 3 : ℝ) : ℂ) +
              ((1 - r ^ 2 : ℝ) : ℂ) * (u₂ + (2 * α * r : ℝ) * t₂ - (r : ℝ) * t₂ ^ 2) =
            ((1 - r ^ 2 : ℝ) : ℂ) * (((A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2) + u₂) := by
        dsimp only [A, B, C]
        push_cast
        have h1r2c : (1 - (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r2.ne'
        field_simp [h1r2c]; ring
      have hnorm_step :
          ‖(((1 - 10 * α ^ 2) / 3 * r ^ 3 : ℝ) : ℂ) +
              ((1 - r ^ 2 : ℝ) : ℂ) * (u₂ + (2 * α * r : ℝ) * t₂ - (r : ℝ) * t₂ ^ 2)‖ ≤
            (1 - r ^ 2) * choiKimSugawaY A B C := by
        rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r2.le]
        refine mul_le_mul_of_nonneg_left ?_ h1r2.le
        have hY := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C
          (mem_closedBall_zero_iff.mpr ht₂)
        have htri := norm_add_le ((A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2) u₂
        linarith
      refine hnorm_step.trans ?_
      rcases le_or_gt (10 * α ^ 2) 1 with h10 | h10
      · exact (lower_regime_bound hα₀ h10 hr_pos hr_lt).trans (one_le_thirdHankelScaledBound hα₀)
      · exact upper_regime_bound hα₀ hα₁ h10 hr_pos hr_lt

end ThirdHankelUpperBound

/-! ### Sharpness across all three branches -/

section Sharpness

private lemma taylorCoeffZero_cubic_poly (a₀ a₁ a₂ a₃ : ℂ) (k : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ a₀ + a₁ * z + a₂ * z ^ 2 + a₃ * z ^ 3) k =
      if k = 0 then a₀ else if k = 1 then a₁ else if k = 2 then a₂
      else if k = 3 then a₃ else 0 := by
  let c : ℕ → ℂ := fun m ↦
    if m = 0 then a₀ else if m = 1 then a₁ else if m = 2 then a₂ else if m = 3 then a₃ else 0
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := c) (fun z _ ↦ ?_) k
  have hfin : ∑ m ∈ Finset.range 4, c m * z ^ m = a₀ + a₁ * z + a₂ * z ^ 2 + a₃ * z ^ 3 := by
    simp [c, Finset.sum_range_succ]
  rw [← hfin]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  simp only [Finset.mem_range, not_lt] at hm
  simp [c, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega]

private lemma taylorCoeffZero_cayleyKernel_cube :
    let p : ℂ → ℂ := fun z ↦ (1 + z ^ 3) / (1 - z ^ 3)
    taylorCoeffZero p 1 = 0 ∧ taylorCoeffZero p 2 = 0 ∧ taylorCoeffZero p 3 = 2 := by
  intro p
  have hp := isNormalizedCaratheodory_cayleyKernel_cube
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hev : (fun z : ℂ ↦ (1 - z ^ 3) * p z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + z ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hz_ne : 1 - z ^ 3 ≠ 0 := fun h0 ↦ by
      have h1 : z ^ 3 = 1 := by linear_combination -h0
      have hn : ‖z ^ 3‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at hn
      linarith [pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide : 3 ≠ 0)]
    simp [p, mul_div_cancel₀ _ hz_ne]
  have hp0 : taylorCoeffZero p 0 = 1 := by simp [taylorCoeffZero_zero, p]
  have hD : ∀ k, taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 3) k =
      if k = 0 then 1 else if k = 3 then -1 else 0 := fun k ↦ by
    have h := taylorCoeffZero_cubic_poly 1 0 0 (-1) k
    have heq : (fun z : ℂ ↦ (1 : ℂ) + 0 * z + 0 * z ^ 2 + (-1) * z ^ 3) = fun z ↦ 1 - z ^ 3 := by
      ext z; ring
    rw [heq] at h; rw [h]; split_ifs <;> simp <;> omega
  have hN : ∀ k, taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 3) k =
      if k = 0 then 1 else if k = 3 then 1 else 0 := fun k ↦ by
    have h := taylorCoeffZero_cubic_poly 1 0 0 1 k
    have heq : (fun z : ℂ ↦ (1 : ℂ) + 0 * z + 0 * z ^ 2 + 1 * z ^ 3) = fun z ↦ 1 + z ^ 3 := by
      ext z; ring
    rw [heq] at h; rw [h]; split_ifs <;> simp <;> omega
  have hrec := fun n ↦ taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 3) 0) hp_an (by norm_num) hev n
  have hc1 : taylorCoeffZero p 1 = 0 := by
    have hr := hrec 1
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton, hN 1, hD 1] at hr
    simpa using hr
  have hc2 : taylorCoeffZero p 2 = 0 := by
    have hr := hrec 2
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide), hN 2] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hD, hp0, hc1] at hr
    norm_num at hr; exact hr
  have hc3 : taylorCoeffZero p 3 = 2 := by
    have hr := hrec 3
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hN 3] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hD, hp0, hc1, hc2] at hr
    norm_num at hr; linear_combination hr
  exact ⟨hc1, hc2, hc3⟩

/-- Sharpness of the first branch of `Complex.stronglyStarlikeThirdHankelBound`: for every
`0 < α ≤ choAlphaZero`, the `3`-fold symmetric strongly starlike map associated with
`(1 + z ^ 3) / (1 - z ^ 3)` attains `‖a₂ a₃ - a₄‖ = 2 * α / 3`. -/
theorem exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_le_choAlphaZero
    {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ choAlphaZero) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧
      ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ = 2 * α / 3 := by
  have hα₁ : α ≤ 1 := hα.trans choAlphaZero_mem_Ioo.2.le
  let p : ℂ → ℂ := fun z ↦ (1 + z ^ 3) / (1 - z ^ 3)
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_cayleyKernel_cube
  obtain ⟨f, hf, hlog⟩ := exists_isStronglyStarlikeOfOrder_eq_cpow hα₀ hα₁ hp
  obtain ⟨h2, h3, h4⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow
    hf.isNormalizedAnalytic (fun _ hz ↦ hf.dslope_ne_zero hz) hp hlog
  obtain ⟨c1, c2, c3⟩ := taylorCoeffZero_cayleyKernel_cube
  have hval : taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
      -((2 * α / 3 : ℝ) : ℂ) := by
    rw [h2, h3, h4, c1, c2, c3]; push_cast; ring
  refine ⟨f, hf, ?_⟩
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma isNormalizedCaratheodory_chebyshev_kernel {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    IsNormalizedCaratheodory (fun z : ℂ ↦ (1 - z ^ 2) / (1 - 2 * (r : ℂ) * z + z ^ 2)) := by
  let ω : ℂ → ℂ := fun z ↦ z * ((r : ℂ) - z) / (1 - (r : ℂ) * z)
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (r : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hnorm : ‖(r : ℂ) * z‖ = 1 := by
      have : (r : ℂ) * z = 1 := by linear_combination -h0
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀] at hnorm
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (differentiableOn_id.mul (differentiableOn_const _ |>.sub differentiableOn_id)).div
      (differentiableOn_const 1 |>.sub (differentiableOn_id.const_mul _)) hden_ne
  have hω_0 : ω 0 = 0 := by simp [ω]
  have hω_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖ := fun z hz ↦ by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hdiff_sq :
        ‖1 - (r : ℂ) * z‖ ^ 2 - ‖(r : ℂ) - z‖ ^ 2 = (1 - r ^ 2) * (1 - ‖z‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hpos : 0 < ‖1 - (r : ℂ) * z‖ ^ 2 - ‖(r : ℂ) - z‖ ^ 2 := by
      rw [hdiff_sq]; exact mul_pos (by nlinarith) (by nlinarith [norm_nonneg z])
    have hle : ‖(r : ℂ) - z‖ ≤ ‖1 - (r : ℂ) * z‖ :=
      le_of_sq_le_sq (by linarith) (norm_nonneg _)
    dsimp only [ω]; rw [norm_div, norm_mul, mul_div_assoc]
    exact mul_le_of_le_one_right (norm_nonneg z) (div_le_one_of_le₀ hle (norm_nonneg _))
  have hp_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - z ^ 2) / (1 - 2 * (r : ℂ) * z + z ^ 2) = (1 + ω z) / (1 - ω z) := fun z hz ↦ by
    have hd : 1 - (r : ℂ) * z ≠ 0 := hden_ne z hz
    have hd' : 1 - z * (r : ℂ) ≠ 0 := by rw [mul_comm]; exact hd
    dsimp only [ω]
    have hadd : 1 + z * ((r : ℂ) - z) / (1 - (r : ℂ) * z) =
        (1 - z ^ 2) / (1 - (r : ℂ) * z) := by
      field_simp [hd, hd']; ring
    have hsub : 1 - z * ((r : ℂ) - z) / (1 - (r : ℂ) * z) =
        (1 - 2 * (r : ℂ) * z + z ^ 2) / (1 - (r : ℂ) * z) := by
      field_simp [hd, hd']; ring
    rw [hadd, hsub, div_div_div_cancel_right₀ hd]
  exact isNormalizedCaratheodory_iff_exists_schwarz.mpr ⟨ω, hω_diff, hω_0, hω_norm, hp_eq⟩

private lemma taylorCoeffZero_chebyshev_kernel {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    let p : ℂ → ℂ := fun z ↦ (1 - z ^ 2) / (1 - 2 * (r : ℂ) * z + z ^ 2)
    taylorCoeffZero p 1 = 2 * (r : ℂ) ∧ taylorCoeffZero p 2 = 4 * (r : ℂ) ^ 2 - 2 ∧
      taylorCoeffZero p 3 = 8 * (r : ℂ) ^ 3 - 6 * (r : ℂ) := by
  intro p
  have hp := isNormalizedCaratheodory_chebyshev_kernel hr₀ hr₁
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hev : (fun z : ℂ ↦ (1 - 2 * (r : ℂ) * z + z ^ 2) * p z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 1 - z ^ 2 := by
    have h1 : ContinuousAt (fun z : ℂ ↦ 1 - 2 * (r : ℂ) * z + z ^ 2) 0 := by fun_prop
    have hne : (1 - 2 * (r : ℂ) * (0 : ℂ) + (0 : ℂ) ^ 2) ≠ 0 := by norm_num
    filter_upwards [h1.eventually_ne hne] with z hz_ne
    simp [p, mul_div_cancel₀ _ hz_ne]
  have hp0 : taylorCoeffZero p 0 = 1 := by simp [taylorCoeffZero_zero, p]
  have hD : ∀ k, taylorCoeffZero (fun z : ℂ ↦ 1 - 2 * (r : ℂ) * z + z ^ 2) k =
      if k = 0 then 1 else if k = 1 then -2 * (r : ℂ) else if k = 2 then 1 else 0 := fun k ↦ by
    have h := taylorCoeffZero_cubic_poly 1 (-2 * (r : ℂ)) 1 0 k
    have heq : (fun z : ℂ ↦ (1 : ℂ) + (-2 * (r : ℂ)) * z + 1 * z ^ 2 + 0 * z ^ 3) =
        fun z ↦ 1 - 2 * (r : ℂ) * z + z ^ 2 := by ext z; ring
    rw [heq] at h; rw [h]; split_ifs <;> simp
  have hN : ∀ k, taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) k =
      if k = 0 then 1 else if k = 2 then -1 else 0 := fun k ↦ by
    have h := taylorCoeffZero_cubic_poly 1 0 (-1) 0 k
    have heq : (fun z : ℂ ↦ (1 : ℂ) + 0 * z + (-1) * z ^ 2 + 0 * z ^ 3) = fun z ↦ 1 - z ^ 2 := by
      ext z; ring
    rw [heq] at h; rw [h]; split_ifs <;> simp; omega
  have hrec := fun n ↦ taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - 2 * (r : ℂ) * z + z ^ 2) 0) hp_an
    (by norm_num) hev n
  have hc1 : taylorCoeffZero p 1 = 2 * (r : ℂ) := by
    have hr := hrec 1
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton, hN 1, hD 1] at hr
    simpa [hp0] using hr
  have hc2 : taylorCoeffZero p 2 = 4 * (r : ℂ) ^ 2 - 2 := by
    have hr := hrec 2
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide), hN 2] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hD, hp0, hc1] at hr
    norm_num at hr; linear_combination hr
  have hc3 : taylorCoeffZero p 3 = 8 * (r : ℂ) ^ 3 - 6 * (r : ℂ) := by
    have hr := hrec 3
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hN 3] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hD, hp0, hc1, hc2] at hr
    norm_num at hr; linear_combination hr
  exact ⟨hc1, hc2, hc3⟩

/-- Sharpness of the second branch of `Complex.stronglyStarlikeThirdHankelBound`: for every
`choAlphaZero < α < (2 + √34) / 10`, the Chebyshev–Carathéodory extremal realizes
`‖a₂ a₃ - a₄‖ = (2 * α * (2 * α + 1) / 9) * √(2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))`. -/
theorem exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_choAlphaZero_lt
    {α : ℝ} (hα₀ : choAlphaZero < α) (hα₁ : α < (2 + Real.sqrt 34) / 10) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧
      ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ =
        (2 * α * (2 * α + 1) / 9) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) := by
  have hpos : 0 < α := choAlphaZero_mem_Ioo.1.trans hα₀
  have hlt1 : α < 1 := hα₁.trans choAlphaZero_lt_break.2.2
  have hden : 0 < (1 - α) * (5 * α + 2) := mul_pos (sub_pos.mpr hlt1) (by linarith)
  have hrad_pos : 0 < (2 * α + 1) / (2 * (1 - α) * (5 * α + 2)) := by positivity
  have hrad_lt_one : (2 * α + 1) / (2 * (1 - α) * (5 * α + 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [ten_sq_sub_four_sub_three_neg hpos hα₁]
  let r : ℝ := Real.sqrt ((2 * α + 1) / (2 * (1 - α) * (5 * α + 2)))
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hrad_lt_one)
  have hr_sq : r ^ 2 = (2 * α + 1) / (2 * (1 - α) * (5 * α + 2)) := Real.sq_sqrt hrad_pos.le
  let p : ℂ → ℂ := fun z ↦ (1 - z ^ 2) / (1 - 2 * (r : ℂ) * z + z ^ 2)
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_chebyshev_kernel hr₀ hr₁
  obtain ⟨f, hf, hlog⟩ := exists_isStronglyStarlikeOfOrder_eq_cpow hpos hlt1.le hp
  obtain ⟨h2, h3, h4⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow
    hf.isNormalizedAnalytic (fun _ hz ↦ hf.dslope_ne_zero hz) hp hlog
  obtain ⟨c1, c2, c3⟩ := taylorCoeffZero_chebyshev_kernel hr₀ hr₁
  have hreal :
      taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
        (((4 * α * (2 * α + 1) / 9) * r : ℝ) : ℂ) := by
    have hcoeff_eq :
        (2 * (1 - α) * (5 * α + 2) / 3) * r ^ 3 = ((2 * α + 1) / 3) * r := by
      have hsq' : (2 * (1 - α) * (5 * α + 2) / 3) * r ^ 2 = (2 * α + 1) / 3 := by
        rw [hr_sq]; field_simp [hden.ne']
      calc (2 * (1 - α) * (5 * α + 2) / 3) * r ^ 3
          = ((2 * (1 - α) * (5 * α + 2) / 3) * r ^ 2) * r := by ring
        _ = ((2 * α + 1) / 3) * r := by rw [hsq']
    have halg :
        (2 * α / 3) * ((2 * α + 1) * r - (2 * (1 - α) * (5 * α + 2) / 3) * r ^ 3) =
          (4 * α * (2 * α + 1) / 9) * r := by
      rw [hcoeff_eq]; ring
    have hcalc :
        taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
          ((((2 * α / 3) *
            ((2 * α + 1) * r - (2 * (1 - α) * (5 * α + 2) / 3) * r ^ 3) : ℝ)) : ℂ) := by
      rw [h2, h3, h4, c1, c2, c3]; push_cast; ring
    rw [hcalc, halg]
  have hsqrt_rel : Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) = 2 * r := by
    have heq : 2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)) =
        2 ^ 2 * ((2 * α + 1) / (2 * (1 - α) * (5 * α + 2))) := by
      have hden2 : 2 * (1 - α) * (5 * α + 2) ≠ 0 := by positivity
      field_simp [hden.ne', hden2]
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨f, hf, ?_⟩
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsqrt_rel]; ring

/-- Exact evaluation of `‖a₂ a₃ - a₄‖` for the asymmetric extremal
`Complex.stronglyStarlikeAsymExtremal α` when `(2 + √34) / 10 ≤ α`. -/
theorem norm_taylorCoeff_two_mul_three_sub_four_stronglyStarlikeAsymExtremal {α : ℝ}
    (hα : (2 + Real.sqrt 34) / 10 ≤ α) :
    ‖taylorCoeffZero (stronglyStarlikeAsymExtremal α) 2 *
          taylorCoeffZero (stronglyStarlikeAsymExtremal α) 3 -
        taylorCoeffZero (stronglyStarlikeAsymExtremal α) 4‖ =
      2 * α * (10 * α ^ 2 - 1) / 9 := by
  obtain ⟨h2, h3, h4, _⟩ := taylorCoeffZero_two_to_five_stronglyStarlikeAsymExtremal α
  have hval :
      taylorCoeffZero (stronglyStarlikeAsymExtremal α) 2 *
          taylorCoeffZero (stronglyStarlikeAsymExtremal α) 3 -
        taylorCoeffZero (stronglyStarlikeAsymExtremal α) 4 =
        ((2 * α * (10 * α ^ 2 - 1) / 9 : ℝ) : ℂ) := by
    rw [h2, h3, h4]; push_cast; ring
  have hα_lo : (78 / 100 : ℝ) < α := by linarith [sqrt34_bounds.1]
  have hnonneg : 0 ≤ 2 * α * (10 * α ^ 2 - 1) / 9 := by nlinarith
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- Sharpness of the third branch of `Complex.stronglyStarlikeThirdHankelBound`: for every
`(2 + √34) / 10 ≤ α ≤ 1`, `Complex.stronglyStarlikeAsymExtremal α` belongs to
`Complex.IsStronglyStarlikeOfOrder α` and attains `2 * α * (10 * α ^ 2 - 1) / 9`. -/
theorem exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_break_le
    {α : ℝ} (hα₀ : (2 + Real.sqrt 34) / 10 ≤ α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧
      ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ =
        2 * α * (10 * α ^ 2 - 1) / 9 := by
  have hpos : 0 < α := choAlphaZero_mem_Ioo.1.trans (choAlphaZero_lt_break.2.1.trans_le hα₀)
  exact ⟨stronglyStarlikeAsymExtremal α,
    isStronglyStarlikeOfOrder_stronglyStarlikeAsymExtremal hpos hα₁,
    norm_taylorCoeff_two_mul_three_sub_four_stronglyStarlikeAsymExtremal hα₀⟩

/-- Bundled sharpness of `Complex.stronglyStarlikeThirdHankelBound` for all `0 < α ≤ 1`: there
exists a function `f ∈ Complex.IsStronglyStarlikeOfOrder α` attaining
`‖a₂ a₃ - a₄‖ = Complex.stronglyStarlikeThirdHankelBound α`. -/
theorem exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_two_mul_three_sub_four_eq {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧
      ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ =
        stronglyStarlikeThirdHankelBound α := by
  rw [stronglyStarlikeThirdHankelBound_def]
  split_ifs with h1 h2
  · exact
      exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_le_choAlphaZero
        hα₀ h1
  · exact
      exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_choAlphaZero_lt
        (not_le.mp h1) h2
  · exact
      exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_break_le
        (not_lt.mp h2) hα₁

end Sharpness

end Complex
