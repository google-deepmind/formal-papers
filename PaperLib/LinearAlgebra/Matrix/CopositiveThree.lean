module

public import PaperLib.Optimization.Conic.StandardQuadratic.StrictCopositive

/-!
# Analytic Copositivity Criteria for $3 \times 3$ Symmetric Matrices

Reusable analytic necessary and sufficient conditions for copositivity and strict copositivity of
$3 \times 3$ symmetric real matrices (extending `Matrix.IsCopositive` and
`PaperLib.Matrix.IsStrictlyCopositive` from `PaperLib.Optimization.Conic.StandardQuadratic`):

* `Matrix.isCopositive_three_iff` and `Matrix.isStrictlyCopositive_three_iff`: the
  Simpson–Spector / Hadeler / Nadler / Chang–Sederberg / Andersson–Chang–Elfving analytic
  necessary and sufficient conditions for (strict) copositivity of $3 \times 3$ symmetric real
  matrices.
* `Matrix.coposThreeWitness`: concrete $3 \times 3$ symmetric matrix witness separating copositivity
  from strict copositivity.

## Main declarations

* `Matrix.isCopositive_three_iff`, `Matrix.isStrictlyCopositive_three_iff`.
* `Matrix.coposThreeWitness`, `Matrix.coposThreeWitness_def`, `Matrix.isSymm_coposThreeWitness`,
  `Matrix.isCopositive_coposThreeWitness`, `Matrix.not_isStrictlyCopositive_coposThreeWitness`.

## References

* Min Li, Yisheng Song, *Strict Copositivity for a Class of 3rd Order Symmetric Tensors*,
  arXiv:2410.08750 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

section ThreeByThreeHelpers

private lemma quadForm_three_eq {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (x : Fin 3 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + M 1 1 * x 1 ^ 2 + M 2 2 * x 2 ^ 2 +
        2 * M 0 1 * x 0 * x 1 + 2 * M 0 2 * x 0 * x 2 + 2 * M 1 2 * x 1 * x 2 := by
  have h10 : M 1 0 = M 0 1 := (hM.apply 1 0).symm
  have h20 : M 2 0 = M 0 2 := (hM.apply 2 0).symm
  have h21 : M 2 1 = M 1 2 := (hM.apply 2 1).symm
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

private lemma diag_nonneg_of_isCopositive {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsCopositive) (i : Fin 3) : 0 ≤ M i i := by
  have h := hM (Pi.single i 1) fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma diag_pos_of_isStrictlyCopositive {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : PaperLib.Matrix.IsStrictlyCopositive M) (i : Fin 3) : 0 < M i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := fun e ↦ by
    have hi := congrFun e i; simp at hi
  have h := hM (Pi.single i 1) (fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]) hne
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma offDiag_pair_nonneg_of_copos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ a * u ^ 2 + b * v ^ 2 + 2 * c * u * v) :
    0 ≤ c + Real.sqrt (a * b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · by_contra hc; simp only [zero_mul, Real.sqrt_zero, add_zero, not_le] at hc
    have hneg : 0 < (-b - 1) / (2 * c) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hq := hquad ((-b - 1) / (2 * c)) 1 hneg.le zero_le_one
    have hmul : 2 * c * ((-b - 1) / (2 * c)) = -b - 1 := by
      have hc0 : c ≠ 0 := hc.ne
      field_simp [hc0]
    nlinarith
  · rcases hb.eq_or_lt with rfl | hb_pos
    · by_contra hc; simp only [mul_zero, Real.sqrt_zero, add_zero, not_le] at hc
      have hneg : 0 < (-a - 1) / (2 * c) := div_pos_of_neg_of_neg (by linarith) (by linarith)
      have hq := hquad 1 ((-a - 1) / (2 * c)) zero_le_one hneg.le
      have hmul : 2 * c * ((-a - 1) / (2 * c)) = -a - 1 := by
        have hc0 : c ≠ 0 := hc.ne
        field_simp [hc0]
      nlinarith
    · set sa := Real.sqrt a
      set sb := Real.sqrt b
      have hsa : 0 < sa := Real.sqrt_pos.mpr ha_pos
      have hsb : 0 < sb := Real.sqrt_pos.mpr hb_pos
      have hsa2 : sa ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hsb2 : sb ^ 2 = b := Real.sq_sqrt hb_pos.le
      have hq := hquad sb sa hsb.le hsa.le
      have hid : a * sb ^ 2 + b * sa ^ 2 + 2 * c * sb * sa =
          2 * sa * sb * (c + Real.sqrt (a * b)) := by
        have hsq : Real.sqrt (a * b) = sa * sb := Real.sqrt_mul ha_pos.le b
        rw [hsq, ← hsa2, ← hsb2]
        ring
      rw [hid] at hq
      exact nonneg_of_mul_nonneg_right hq (by positivity)

private lemma offDiag_pair_pos_of_strict_copos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hquad : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≠ 0 ∨ v ≠ 0 →
      0 < a * u ^ 2 + b * v ^ 2 + 2 * c * u * v) :
    0 < c + Real.sqrt (a * b) := by
  set sa := Real.sqrt a
  set sb := Real.sqrt b
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha
  have hsb : 0 < sb := Real.sqrt_pos.mpr hb
  have hsa2 : sa ^ 2 = a := Real.sq_sqrt ha.le
  have hsb2 : sb ^ 2 = b := Real.sq_sqrt hb.le
  have hq := hquad sb sa hsb.le hsa.le (Or.inl hsb.ne')
  have hid : a * sb ^ 2 + b * sa ^ 2 + 2 * c * sb * sa =
      2 * sa * sb * (c + Real.sqrt (a * b)) := by
    have hsq : Real.sqrt (a * b) = sa * sb := Real.sqrt_mul ha.le b
    rw [hsq, ← hsa2, ← hsb2]
    ring
  rw [hid] at hq
  exact pos_of_mul_pos_right hq (by positivity)

private lemma disc_three_pos_of_all_lt_one_neg_prod {a b c : ℝ}
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1)
    (hK : 0 ≤ a + b + c + 1)
    (hcab : c < a * b) (hbac : b < a * c) (habc : a < b * c) :
    0 < 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
  set D : ℝ := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
  by_cases ha_neg : 0 ≤ a
  · by_cases hb_neg : 0 ≤ b
    · have hc_pos : 0 < c := by nlinarith
      have h1c : 0 < 1 - c ^ 2 := by nlinarith
      have ha_pos : 0 < a := by nlinarith [mul_pos hc_pos (show 0 < 1 from zero_lt_one)]
      nlinarith [mul_pos (mul_pos ha_pos (show 0 < b by nlinarith)) h1c,
        show D = (1 - c ^ 2) - (a - b * c) ^ 2 - b ^ 2 * (1 - c ^ 2) by simp only [D]; ring]
    · by_cases hc_neg : 0 ≤ c
      · have ha_pos : 0 < a := by
          have : b * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hb_neg).le hc_neg
          nlinarith
        nlinarith [show D = (1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2 by simp only [D]; ring,
          mul_pos (show 0 < 1 - a ^ 2 by nlinarith) (show 0 < 1 - b ^ 2 by nlinarith)]
      · set v := -b; set w := -c
        have hid : D = ((1 + a) ^ 2 - (v + w) ^ 2) + 2 * (1 + a) * (v * w - a) := by
          simp only [D, v, w]; ring
        rw [hid]
        have h1 : 0 ≤ (1 + a) ^ 2 - (v + w) ^ 2 := by
          nlinarith [show v + w ≤ 1 + a by linarith, show 0 ≤ 1 + a + v + w by linarith]
        have h1a : 0 < 1 + a := by linarith
        have hvw : 0 < v * w - a := by simp only [v, w]; nlinarith
        have h2 : 0 < 2 * (1 + a) * (v * w - a) := by positivity
        linarith
  · by_cases hb_neg : 0 ≤ b
    · by_cases hc_neg : 0 ≤ c
      · have ha_neg' : a < 0 := not_le.mp ha_neg
        have hc_pos : 0 < c := by
          have : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_neg'.le hb_neg
          nlinarith
        have h1c : 0 < 1 - c ^ 2 := by nlinarith
        have hb_pos : 0 < b := by
          have : a * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_neg'.le hc_neg
          nlinarith
        nlinarith [show D = (1 - a ^ 2) * (1 - c ^ 2) - (b - a * c) ^ 2 by simp only [D]; ring,
          mul_pos (show 0 < 1 - a ^ 2 by nlinarith) h1c]
      · set u := -a; set w := -c
        have hid : D = ((1 + b) ^ 2 - (u + w) ^ 2) + 2 * (1 + b) * (u * w - b) := by
          simp only [D, u, w]; ring
        rw [hid]
        have h1 : 0 ≤ (1 + b) ^ 2 - (u + w) ^ 2 := by
          nlinarith [show u + w ≤ 1 + b by linarith, show 0 ≤ 1 + b + u + w by linarith]
        have h1b : 0 < 1 + b := by linarith
        have huw : 0 < u * w - b := by simp only [u, w]; nlinarith
        have h2 : 0 < 2 * (1 + b) * (u * w - b) := by positivity
        linarith
    · by_cases hc_neg : 0 ≤ c
      · set u := -a; set v := -b
        have hid : D = ((1 + c) ^ 2 - (u + v) ^ 2) + 2 * (1 + c) * (u * v - c) := by
          simp only [D, u, v]; ring
        rw [hid]
        have h1 : 0 ≤ (1 + c) ^ 2 - (u + v) ^ 2 := by
          nlinarith [show u + v ≤ 1 + c by linarith, show 0 ≤ 1 + c + u + v by linarith]
        have h1c : 0 < 1 + c := by linarith
        have huv : 0 < u * v - c := by simp only [u, v]; nlinarith
        have h2 : 0 < 2 * (1 + c) * (u * v - c) := by positivity
        linarith
      · set u := -a; set v := -b; set w := -c
        have hid : D = (1 - (u + v + w) ^ 2) + 2 * (u * v * (1 - w) + u * w + v * w) := by
          simp only [D, u, v, w]; ring
        rw [hid]
        have h1 : 0 ≤ 1 - (u + v + w) ^ 2 := by
          nlinarith [show u + v + w ≤ 1 by linarith, show 0 ≤ 1 + u + v + w by linarith]
        have hu : 0 < u := by linarith
        have hv : 0 < v := by linarith
        have hw : 0 < w := by linarith
        have h1w : 0 < 1 - w := by linarith
        have h2 : 0 < 2 * (u * v * (1 - w) + u * w + v * w) := by positivity
        linarith

private lemma disc_cases_of_delta_nonneg {a b c : ℝ}
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1)
    (hδ : 0 ≤ a + b + c + 1 + Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c))) :
    0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 ∨
      (0 ≤ a + b + c + 1 ∧ (a * b ≤ c ∨ a * c ≤ b ∨ b * c ≤ a)) := by
  set D : ℝ := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
  by_cases hD : 0 ≤ D
  · exact Or.inl hD
  · push Not at hD
    have hK : 0 ≤ a + b + c + 1 := by
      by_contra hK; push Not at hK
      have hsqrt : -(a + b + c + 1) ≤ Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) := by linarith
      have hsq : (-(a + b + c + 1)) ^ 2 ≤
          (Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c))) ^ 2 := by nlinarith
      have hprod_nonneg : 0 ≤ 2 * (1 + a) * (1 + b) * (1 + c) := by
        have ha0 : 0 ≤ 1 + a := by linarith
        have hb0 : 0 ≤ 1 + b := by linarith
        have hc0 : 0 ≤ 1 + c := by linarith
        positivity
      rw [Real.sq_sqrt hprod_nonneg] at hsq
      nlinarith [show D = 2 * (1 + a) * (1 + b) * (1 + c) - (a + b + c + 1) ^ 2 by
        simp only [D]; ring]
    refine Or.inr ⟨hK, ?_⟩
    by_contra hno; push Not at hno
    exact absurd (disc_three_pos_of_all_lt_one_neg_prod ha hb hc ha1 hb1 hc1 hK
      hno.1 hno.2.1 hno.2.2) (not_lt.mpr hD.le)

private lemma disc_cases_of_delta_pos {a b c : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hc : -1 < c)
    (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1)
    (hδ : 0 < a + b + c + 1 + Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c))) :
    0 < 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 ∨
      (0 ≤ a + b + c + 1 ∧ (a * b ≤ c ∨ a * c ≤ b ∨ b * c ≤ a)) := by
  set D : ℝ := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
  by_cases hD : 0 < D
  · exact Or.inl hD
  · push Not at hD
    have hK : 0 ≤ a + b + c + 1 := by
      by_contra hK; push Not at hK
      have hsqrt : -(a + b + c + 1) < Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) := by linarith
      have hsq : (-(a + b + c + 1)) ^ 2 <
          (Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c))) ^ 2 := by nlinarith
      have hprod_nonneg : 0 ≤ 2 * (1 + a) * (1 + b) * (1 + c) := by
        have ha0 : 0 ≤ 1 + a := by linarith
        have hb0 : 0 ≤ 1 + b := by linarith
        have hc0 : 0 ≤ 1 + c := by linarith
        positivity
      rw [Real.sq_sqrt hprod_nonneg] at hsq
      nlinarith [show D = 2 * (1 + a) * (1 + b) * (1 + c) - (a + b + c + 1) ^ 2 by
        simp only [D]; ring]
    refine Or.inr ⟨hK, ?_⟩
    by_contra hno; push Not at hno
    exact absurd (disc_three_pos_of_all_lt_one_neg_prod ha.le hb.le hc.le ha1 hb1 hc1 hK
      hno.1 hno.2.1 hno.2.2) (not_lt.mpr hD)

private lemma norm_three_nonneg_of_ge_one {a b c y0 y1 y2 : ℝ}
    (hb : -1 ≤ b) (hc : -1 ≤ c) (ha1 : 1 ≤ a)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    0 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 := by
  have hid : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 =
      (y0 + y1 - y2) ^ 2 + 2 * (a - 1) * y0 * y1 + 2 * (b + 1) * y0 * y2 +
        2 * (c + 1) * y1 * y2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (y0 + y1 - y2), mul_nonneg hy0 hy1, mul_nonneg hy0 hy2,
    mul_nonneg hy1 hy2]

private lemma norm_three_pos_of_ge_one {a b c y0 y1 y2 : ℝ}
    (hb : -1 < b) (hc : -1 < c) (ha1 : 1 ≤ a)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hne : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) :
    0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 := by
  have hid : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 =
      (y0 + y1 - y2) ^ 2 + 2 * (a - 1) * y0 * y1 + 2 * (b + 1) * y0 * y2 +
        2 * (c + 1) * y1 * y2 := by ring
  rw [hid]
  have hge : 0 ≤ (y0 + y1 - y2) ^ 2 + 2 * (a - 1) * y0 * y1 + 2 * (b + 1) * y0 * y2 +
      2 * (c + 1) * y1 * y2 := by
    nlinarith [sq_nonneg (y0 + y1 - y2), mul_nonneg hy0 hy1, mul_nonneg hy0 hy2,
      mul_nonneg hy1 hy2]
  refine lt_of_le_of_ne hge (fun heq ↦ ?_)
  have heq' := heq.symm
  have hsq : 0 ≤ (y0 + y1 - y2) ^ 2 := sq_nonneg _
  have h01 : 0 ≤ 2 * (a - 1) * y0 * y1 := by nlinarith [mul_nonneg hy0 hy1]
  have h02 : 0 ≤ 2 * (b + 1) * y0 * y2 := by nlinarith [mul_nonneg hy0 hy2]
  have h12 : 0 ≤ 2 * (c + 1) * y1 * y2 := by nlinarith [mul_nonneg hy1 hy2]
  have hsq0 : (y0 + y1 - y2) ^ 2 = 0 := by linarith
  have h02_0 : 2 * (b + 1) * y0 * y2 = 0 := by linarith
  have h12_0 : 2 * (c + 1) * y1 * y2 = 0 := by linarith
  have hlin : y0 + y1 - y2 = 0 := sq_eq_zero_iff.mp hsq0
  rcases eq_or_ne y2 0 with rfl | hy2_ne
  · rcases hne with h0 | h1 | h2
    · exact h0 (by linarith)
    · exact h1 (by linarith)
    · exact h2 rfl
  · have hy0_0 : y0 = 0 := by
      have hm : (2 * (b + 1)) * (y0 * y2) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by linarith))).resolve_right hy2_ne
    have hy1_0 : y1 = 0 := by
      have hm : (2 * (c + 1)) * (y1 * y2) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by linarith))).resolve_right hy2_ne
    exact hy2_ne (by linarith)

private lemma norm_three_nonneg_of_disc_nonneg {a b c y0 y1 y2 : ℝ}
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c) (hc1 : c < 1)
    (hD : 0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    0 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 := by
  set D : ℝ := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
  by_cases ha_eq : a = -1
  · subst ha_eq
    have hbc : b + c = 0 := by nlinarith [show D = -(b + c) ^ 2 by simp only [D]; ring]
    have hid : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * (-1) * y0 * y1 + 2 * b * y0 * y2 +
        2 * c * y1 * y2 = (y0 - y1 - c * y2) ^ 2 + (1 - c ^ 2) * y2 ^ 2 := by
      rw [show b = -c by linarith]; ring
    rw [hid]
    have h1c : 0 ≤ 1 - c ^ 2 := by
      have h1 : 0 ≤ (1 - c) * (1 + c) := mul_nonneg (sub_nonneg.mpr hc1.le) (by linarith)
      linarith
    nlinarith [sq_nonneg (y0 - y1 - c * y2), mul_nonneg h1c (sq_nonneg y2)]
  · by_cases ha1 : a < 1
    · have h1a : 0 < 1 - a ^ 2 := by
        have : -1 < a := lt_of_le_of_ne ha (Ne.symm ha_eq)
        nlinarith
      have hid : (1 - a ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 +
          2 * b * y0 * y2 + 2 * c * y1 * y2) =
          (1 - a ^ 2) * (y0 + a * y1 + b * y2) ^ 2 +
            ((1 - a ^ 2) * y1 + (c - a * b) * y2) ^ 2 + D * y2 ^ 2 := by
        simp only [D]; ring
      have hquad_ge : 0 ≤ (1 - a ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 +
          2 * b * y0 * y2 + 2 * c * y1 * y2) := by
        rw [hid]
        have hsq1 : 0 ≤ (1 - a ^ 2) * (y0 + a * y1 + b * y2) ^ 2 :=
          mul_nonneg h1a.le (sq_nonneg _)
        have hsq2 : 0 ≤ ((1 - a ^ 2) * y1 + (c - a * b) * y2) ^ 2 := sq_nonneg _
        have hsq3 : 0 ≤ D * y2 ^ 2 := mul_nonneg hD (sq_nonneg _)
        linarith
      exact nonneg_of_mul_nonneg_right hquad_ge h1a
    · push Not at ha1
      exact norm_three_nonneg_of_ge_one hb hc ha1 hy0 hy1 hy2

private lemma norm_three_nonneg_of_cond {a b c : ℝ}
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (hδ : 0 ≤ a + b + c + 1 + Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)))
    {y0 y1 y2 : ℝ} (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    0 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 := by
  by_cases ha1 : 1 ≤ a
  · exact norm_three_nonneg_of_ge_one hb hc ha1 hy0 hy1 hy2
  by_cases hb1 : 1 ≤ b
  · have h := norm_three_nonneg_of_ge_one ha hc hb1 hy0 hy2 hy1
    linarith
  by_cases hc1 : 1 ≤ c
  · have h := norm_three_nonneg_of_ge_one ha hb hc1 hy1 hy2 hy0
    linarith
  push Not at ha1 hb1 hc1
  rcases disc_cases_of_delta_nonneg ha hb hc ha1 hb1 hc1 hδ with hD | ⟨_, hc_ge | hb_ge | ha_ge⟩
  · exact norm_three_nonneg_of_disc_nonneg ha hb hc hc1 hD hy0 hy1 hy2
  · have hid : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 =
        (y0 + a * y1 + b * y2) ^ 2 + (1 - a ^ 2) * y1 ^ 2 + 2 * (c - a * b) * y1 * y2 +
          (1 - b ^ 2) * y2 ^ 2 := by ring
    rw [hid]
    have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
    nlinarith [sq_nonneg (y0 + a * y1 + b * y2), mul_nonneg h1a (sq_nonneg y1),
      mul_nonneg h1b (sq_nonneg y2), mul_nonneg hy1 hy2]
  · have hid : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 =
        (y1 + a * y0 + c * y2) ^ 2 + (1 - a ^ 2) * y0 ^ 2 + 2 * (b - a * c) * y0 * y2 +
          (1 - c ^ 2) * y2 ^ 2 := by ring
    rw [hid]
    have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
    nlinarith [sq_nonneg (y1 + a * y0 + c * y2), mul_nonneg h1a (sq_nonneg y0),
      mul_nonneg h1c (sq_nonneg y2), mul_nonneg hy0 hy2]
  · have hid : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 =
        (y2 + b * y0 + c * y1) ^ 2 + (1 - b ^ 2) * y0 ^ 2 + 2 * (a - b * c) * y0 * y1 +
          (1 - c ^ 2) * y1 ^ 2 := by ring
    rw [hid]
    have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
    have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
    nlinarith [sq_nonneg (y2 + b * y0 + c * y1), mul_nonneg h1b (sq_nonneg y0),
      mul_nonneg h1c (sq_nonneg y1), mul_nonneg hy0 hy1]

private lemma norm_three_pos_of_quad_compl {a b c y0 y1 y2 : ℝ}
    (ha1 : a < 1) (ha_neg : -1 < a) (hb1 : b < 1) (hb_neg : -1 < b)
    (hc_ge : a * b ≤ c) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hne : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) :
    0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 := by
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have h1b : 0 < 1 - b ^ 2 := by nlinarith
  have hid : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 =
      (y0 + a * y1 + b * y2) ^ 2 + (1 - a ^ 2) * y1 ^ 2 + 2 * (c - a * b) * y1 * y2 +
        (1 - b ^ 2) * y2 ^ 2 := by ring
  rw [hid]
  have hge : 0 ≤ (y0 + a * y1 + b * y2) ^ 2 + (1 - a ^ 2) * y1 ^ 2 +
      2 * (c - a * b) * y1 * y2 + (1 - b ^ 2) * y2 ^ 2 := by
    nlinarith [sq_nonneg (y0 + a * y1 + b * y2), mul_nonneg h1a.le (sq_nonneg y1),
      mul_nonneg h1b.le (sq_nonneg y2), mul_nonneg hy1 hy2]
  refine lt_of_le_of_ne hge (fun heq ↦ ?_)
  have heq' := heq.symm
  have hsq : 0 ≤ (y0 + a * y1 + b * y2) ^ 2 := sq_nonneg _
  have hy1_sq : 0 ≤ (1 - a ^ 2) * y1 ^ 2 := mul_nonneg h1a.le (sq_nonneg y1)
  have hy2_sq : 0 ≤ (1 - b ^ 2) * y2 ^ 2 := mul_nonneg h1b.le (sq_nonneg y2)
  have h12 : 0 ≤ 2 * (c - a * b) * y1 * y2 := by nlinarith [mul_nonneg hy1 hy2]
  have hy1_0 : y1 = 0 := by
    have : (1 - a ^ 2) * y1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left h1a.ne')
  have hy2_0 : y2 = 0 := by
    have : (1 - b ^ 2) * y2 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left h1b.ne')
  subst hy1_0 hy2_0
  have hy0_0 : y0 = 0 := by
    nlinarith [sq_eq_zero_iff.mp (by linarith : (y0 + a * 0 + b * 0) ^ 2 = 0)]
  rcases hne with h0 | h1 | h2 <;> contradiction

private lemma norm_three_pos_of_cond {a b c : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hc : -1 < c)
    (hδ : 0 < a + b + c + 1 + Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)))
    {y0 y1 y2 : ℝ} (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hne : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) :
    0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2 := by
  by_cases ha1 : 1 ≤ a
  · exact norm_three_pos_of_ge_one hb hc ha1 hy0 hy1 hy2 hne
  by_cases hb1 : 1 ≤ b
  · have h := norm_three_pos_of_ge_one ha hc hb1 hy0 hy2 hy1 (by tauto)
    linarith
  by_cases hc1 : 1 ≤ c
  · have h := norm_three_pos_of_ge_one ha hb hc1 hy1 hy2 hy0 (by tauto)
    linarith
  push Not at ha1 hb1 hc1
  set D : ℝ := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  rcases disc_cases_of_delta_pos ha hb hc ha1 hb1 hc1 hδ with hD | ⟨_, hc_ge | hb_ge | ha_ge⟩
  · have hid : (1 - a ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 +
        2 * b * y0 * y2 + 2 * c * y1 * y2) =
        (1 - a ^ 2) * (y0 + a * y1 + b * y2) ^ 2 +
          ((1 - a ^ 2) * y1 + (c - a * b) * y2) ^ 2 + D * y2 ^ 2 := by
      simp only [D]; ring
    have hrhs : 0 < (1 - a ^ 2) * (y0 + a * y1 + b * y2) ^ 2 +
        ((1 - a ^ 2) * y1 + (c - a * b) * y2) ^ 2 + D * y2 ^ 2 := by
      rcases eq_or_ne y2 0 with rfl | hy2_ne
      · rcases eq_or_ne y1 0 with rfl | hy1_ne
        · have hy0_ne : y0 ≠ 0 := by tauto
          have : 0 < (1 - a ^ 2) * y0 ^ 2 := mul_pos h1a (sq_pos_of_ne_zero hy0_ne)
          nlinarith
        · have : 0 < ((1 - a ^ 2) * y1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h1a.ne' hy1_ne)
          nlinarith [mul_nonneg h1a.le (sq_nonneg (y0 + a * y1))]
      · have : 0 < D * y2 ^ 2 := mul_pos hD (sq_pos_of_ne_zero hy2_ne)
        nlinarith [mul_nonneg h1a.le (sq_nonneg (y0 + a * y1 + b * y2)),
          sq_nonneg ((1 - a ^ 2) * y1 + (c - a * b) * y2)]
    rw [← hid] at hrhs
    exact pos_of_mul_pos_right hrhs h1a.le
  · exact norm_three_pos_of_quad_compl ha1 ha hb1 hb hc_ge hy0 hy1 hy2 hne
  · have h := norm_three_pos_of_quad_compl ha1 ha hc1 hc hb_ge hy1 hy0 hy2 (by tauto)
    linarith
  · have h := norm_three_pos_of_quad_compl hb1 hb hc1 hc ha_ge hy2 hy0 hy1 (by tauto)
    linarith

private lemma delta_nonneg_of_norm_copos {a b c : ℝ}
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (hcop : ∀ y0 y1 y2 : ℝ, 0 ≤ y0 → 0 ≤ y1 → 0 ≤ y2 →
      0 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2) :
    0 ≤ a + b + c + 1 + Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) := by
  by_cases hK : 0 ≤ a + b + c + 1
  · linarith [Real.sqrt_nonneg (2 * (1 + a) * (1 + b) * (1 + c))]
  · push Not at hK
    have hc1 : c < 1 := by linarith
    by_cases hc_eq : c = -1
    · subst hc_eq
      have hab : a + b < 0 := by linarith
      have hy0 : 0 ≤ -(a + b) := by linarith
      have hval := hcop (-(a + b)) 1 1 hy0 zero_le_one zero_le_one
      have hid : (-(a + b)) ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 * a * (-(a + b)) * 1 +
          2 * b * (-(a + b)) * 1 + 2 * (-1) * 1 * 1 = -(a + b) ^ 2 := by ring
      rw [hid] at hval
      nlinarith [sq_pos_of_neg hab]
    · have h1c : 0 < 1 - c ^ 2 := by
        have : -1 < c := lt_of_le_of_ne hc (Ne.symm hc_eq)
        nlinarith
      have hbc_a : 0 ≤ b * c - a := by
        have : 0 ≤ (1 + b) * (1 + c) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hac_b : 0 ≤ a * c - b := by
        have : 0 ≤ (1 + a) * (1 + c) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hval := hcop (1 - c ^ 2) (b * c - a) (a * c - b) h1c.le hbc_a hac_b
      set D := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
      have hid : (1 - c ^ 2) ^ 2 + (b * c - a) ^ 2 + (a * c - b) ^ 2 +
          2 * a * (1 - c ^ 2) * (b * c - a) + 2 * b * (1 - c ^ 2) * (a * c - b) +
          2 * c * (b * c - a) * (a * c - b) = (1 - c ^ 2) * D := by
        simp only [D]; ring
      rw [hid] at hval
      have hD : 0 ≤ D := nonneg_of_mul_nonneg_right hval h1c
      have hsq : (-(a + b + c + 1)) ^ 2 ≤ 2 * (1 + a) * (1 + b) * (1 + c) := by
        nlinarith [show 2 * (1 + a) * (1 + b) * (1 + c) - (a + b + c + 1) ^ 2 = D by
          simp only [D]; ring]
      have hsqrt : -(a + b + c + 1) ≤ Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) := by
        calc -(a + b + c + 1) ≤ Real.sqrt ((-(a + b + c + 1)) ^ 2) := by
              rw [Real.sqrt_sq (by linarith)]
          _ ≤ Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) := Real.sqrt_le_sqrt hsq
      linarith

private lemma delta_pos_of_norm_strict_copos {a b c : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hc : -1 < c)
    (hcop : ∀ y0 y1 y2 : ℝ, 0 ≤ y0 → 0 ≤ y1 → 0 ≤ y2 → y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0 →
      0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * a * y0 * y1 + 2 * b * y0 * y2 + 2 * c * y1 * y2) :
    0 < a + b + c + 1 + Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) := by
  have hprod_pos : 0 < 2 * (1 + a) * (1 + b) * (1 + c) := by
    have ha0 : 0 < 1 + a := by linarith
    have hb0 : 0 < 1 + b := by linarith
    have hc0 : 0 < 1 + c := by linarith
    positivity
  by_cases hK : 0 ≤ a + b + c + 1
  · linarith [Real.sqrt_pos.mpr hprod_pos]
  · push Not at hK
    have hc1 : c < 1 := by linarith
    have h1c : 0 < 1 - c ^ 2 := by nlinarith
    have hbc_a : 0 ≤ b * c - a := by
      have : 0 ≤ (1 + b) * (1 + c) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hac_b : 0 ≤ a * c - b := by
      have : 0 ≤ (1 + a) * (1 + c) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hval := hcop (1 - c ^ 2) (b * c - a) (a * c - b) h1c.le hbc_a hac_b (Or.inl h1c.ne')
    set D := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
    have hid : (1 - c ^ 2) ^ 2 + (b * c - a) ^ 2 + (a * c - b) ^ 2 +
        2 * a * (1 - c ^ 2) * (b * c - a) + 2 * b * (1 - c ^ 2) * (a * c - b) +
        2 * c * (b * c - a) * (a * c - b) = (1 - c ^ 2) * D := by
      simp only [D]; ring
    rw [hid] at hval
    have hD : 0 < D := pos_of_mul_pos_right hval h1c.le
    have hsq : (-(a + b + c + 1)) ^ 2 < 2 * (1 + a) * (1 + b) * (1 + c) := by
      nlinarith [show 2 * (1 + a) * (1 + b) * (1 + c) - (a + b + c + 1) ^ 2 = D by
        simp only [D]; ring]
    have hsqrt : -(a + b + c + 1) < Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) := by
      calc -(a + b + c + 1) = Real.sqrt ((-(a + b + c + 1)) ^ 2) :=
            (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c)) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

private lemma quadForm_nonneg_of_diag0_zero {d0 d1 d2 c01 c02 c12 x0 x1 x2 : ℝ}
    (hd0 : d0 = 0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hc01 : 0 ≤ c01) (hc02 : 0 ≤ c02)
    (hc12 : 0 ≤ c12 + Real.sqrt d1 * Real.sqrt d2)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    0 ≤ d0 * x0 ^ 2 + d1 * x1 ^ 2 + d2 * x2 ^ 2 +
      2 * c01 * x0 * x1 + 2 * c02 * x0 * x2 + 2 * c12 * x1 * x2 := by
  set s1 := Real.sqrt d1
  set s2 := Real.sqrt d2
  have hs1 : s1 ^ 2 = d1 := Real.sq_sqrt hd1
  have hs2 : s2 ^ 2 = d2 := Real.sq_sqrt hd2
  have hid : d0 * x0 ^ 2 + d1 * x1 ^ 2 + d2 * x2 ^ 2 +
      2 * c01 * x0 * x1 + 2 * c02 * x0 * x2 + 2 * c12 * x1 * x2 =
      (s1 * x1 - s2 * x2) ^ 2 + 2 * c01 * (x0 * x1) + 2 * c02 * (x0 * x2) +
        2 * (c12 + s1 * s2) * (x1 * x2) := by
    linear_combination x0 ^ 2 * hd0 - x1 ^ 2 * hs1 - x2 ^ 2 * hs2
  rw [hid]
  nlinarith [sq_nonneg (s1 * x1 - s2 * x2), mul_nonneg hx0 hx1,
    mul_nonneg hx0 hx2, mul_nonneg hx1 hx2]

private lemma div_sqrt_mul_cancel {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (m / (Real.sqrt a * Real.sqrt b)) * (Real.sqrt a * Real.sqrt b) = m :=
  div_mul_cancel₀ m (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)).ne'

private lemma delta_three_norm_eq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hm0 : 0 < M 0 0) (hm1 : 0 < M 1 1) (hm2 : 0 < M 2 2) :
    let s0 := Real.sqrt (M 0 0)
    let s1 := Real.sqrt (M 1 1)
    let s2 := Real.sqrt (M 2 2)
    let a := M 0 1 / (s0 * s1)
    let b := M 0 2 / (s0 * s2)
    let c := M 1 2 / (s1 * s2)
    M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) *
        (M 0 2 + Real.sqrt (M 0 0 * M 2 2)) * (M 1 2 + Real.sqrt (M 1 1 * M 2 2))) =
      (s0 * s1 * s2) * (a + b + c + 1 + Real.sqrt (2 * (1 + a) * (1 + b) * (1 + c))) := by
  dsimp only
  have hs0 : 0 < Real.sqrt (M 0 0) := Real.sqrt_pos.mpr hm0
  have hs1 : 0 < Real.sqrt (M 1 1) := Real.sqrt_pos.mpr hm1
  have hs2 : 0 < Real.sqrt (M 2 2) := Real.sqrt_pos.mpr hm2
  have ha_eq : M 0 1 = M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) *
      (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) := (div_sqrt_mul_cancel hm0 hm1).symm
  have hb_eq : M 0 2 = M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2)) *
      (Real.sqrt (M 0 0) * Real.sqrt (M 2 2)) := (div_sqrt_mul_cancel hm0 hm2).symm
  have hc_eq : M 1 2 = M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2)) *
      (Real.sqrt (M 1 1) * Real.sqrt (M 2 2)) := (div_sqrt_mul_cancel hm1 hm2).symm
  have hprod : 2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) * (M 0 2 + Real.sqrt (M 0 0 * M 2 2)) *
      (M 1 2 + Real.sqrt (M 1 1 * M 2 2)) =
      (Real.sqrt (M 0 0) * Real.sqrt (M 1 1) * Real.sqrt (M 2 2)) ^ 2 *
        (2 * (1 + M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1))) *
          (1 + M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2))) *
          (1 + M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2)))) := by
    rw [Real.sqrt_mul hm0.le (M 1 1), Real.sqrt_mul hm0.le (M 2 2), Real.sqrt_mul hm1.le (M 2 2)]
    field_simp [hs0.ne', hs1.ne', hs2.ne']; ring
  have hm012 : Real.sqrt (M 0 0 * M 1 1 * M 2 2) =
      Real.sqrt (M 0 0) * Real.sqrt (M 1 1) * Real.sqrt (M 2 2) := by
    rw [Real.sqrt_mul (mul_nonneg hm0.le hm1.le), Real.sqrt_mul hm0.le]
  rw [hm012, hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ha_eq, hb_eq, hc_eq]
  field_simp [hs0.ne', hs1.ne', hs2.ne']

private lemma quadForm_three_norm_eq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hm0 : 0 < M 0 0) (hm1 : 0 < M 1 1) (hm2 : 0 < M 2 2) (x0 x1 x2 : ℝ) :
    let s0 := Real.sqrt (M 0 0)
    let s1 := Real.sqrt (M 1 1)
    let s2 := Real.sqrt (M 2 2)
    let a := M 0 1 / (s0 * s1)
    let b := M 0 2 / (s0 * s2)
    let c := M 1 2 / (s1 * s2)
    M 0 0 * x0 ^ 2 + M 1 1 * x1 ^ 2 + M 2 2 * x2 ^ 2 +
      2 * M 0 1 * x0 * x1 + 2 * M 0 2 * x0 * x2 + 2 * M 1 2 * x1 * x2 =
      (s0 * x0) ^ 2 + (s1 * x1) ^ 2 + (s2 * x2) ^ 2 +
        2 * a * (s0 * x0) * (s1 * x1) + 2 * b * (s0 * x0) * (s2 * x2) +
        2 * c * (s1 * x1) * (s2 * x2) := by
  dsimp only
  have hs0 : Real.sqrt (M 0 0) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hs1 : Real.sqrt (M 1 1) ≠ 0 := (Real.sqrt_pos.mpr hm1).ne'
  have hs2 : Real.sqrt (M 2 2) ≠ 0 := (Real.sqrt_pos.mpr hm2).ne'
  have hm0_eq : M 0 0 = Real.sqrt (M 0 0) ^ 2 := (Real.sq_sqrt hm0.le).symm
  have hm1_eq : M 1 1 = Real.sqrt (M 1 1) ^ 2 := (Real.sq_sqrt hm1.le).symm
  have hm2_eq : M 2 2 = Real.sqrt (M 2 2) ^ 2 := (Real.sq_sqrt hm2.le).symm
  conv_lhs => rw [hm0_eq, hm1_eq, hm2_eq]
  field_simp [hs0, hs1, hs2]

private lemma neg_one_le_div_sqrt_mul {m0 m1 m01 : ℝ} (hm0 : 0 < m0) (hm1 : 0 < m1)
    (h : 0 ≤ m01 + Real.sqrt (m0 * m1)) :
    -1 ≤ m01 / (Real.sqrt m0 * Real.sqrt m1) := by
  have hs0 : 0 < Real.sqrt m0 := Real.sqrt_pos.mpr hm0
  have hs1 : 0 < Real.sqrt m1 := Real.sqrt_pos.mpr hm1
  have h1 : 0 ≤ (1 + m01 / (Real.sqrt m0 * Real.sqrt m1)) * (Real.sqrt m0 * Real.sqrt m1) := by
    have heq : (1 + m01 / (Real.sqrt m0 * Real.sqrt m1)) * (Real.sqrt m0 * Real.sqrt m1) =
        m01 + Real.sqrt (m0 * m1) := by
      rw [Real.sqrt_mul hm0.le]; field_simp [hs0.ne', hs1.ne']; ring
    linarith
  linarith [nonneg_of_mul_nonneg_left h1 (mul_pos hs0 hs1)]

private lemma neg_one_lt_div_sqrt_mul {m0 m1 m01 : ℝ} (hm0 : 0 < m0) (hm1 : 0 < m1)
    (h : 0 < m01 + Real.sqrt (m0 * m1)) :
    -1 < m01 / (Real.sqrt m0 * Real.sqrt m1) := by
  have hs0 : 0 < Real.sqrt m0 := Real.sqrt_pos.mpr hm0
  have hs1 : 0 < Real.sqrt m1 := Real.sqrt_pos.mpr hm1
  have h1 : 0 < (1 + m01 / (Real.sqrt m0 * Real.sqrt m1)) * (Real.sqrt m0 * Real.sqrt m1) := by
    have heq : (1 + m01 / (Real.sqrt m0 * Real.sqrt m1)) * (Real.sqrt m0 * Real.sqrt m1) =
        m01 + Real.sqrt (m0 * m1) := by
      rw [Real.sqrt_mul hm0.le]; field_simp [hs0.ne', hs1.ne']; ring
    linarith
  linarith [pos_of_mul_pos_left h1 (mul_pos hs0 hs1).le]

private lemma quadForm_div_sqrt_eq {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hm0 : 0 < M 0 0) (hm1 : 0 < M 1 1) (hm2 : 0 < M 2 2) (y0 y1 y2 : ℝ) :
    let s0 := Real.sqrt (M 0 0)
    let s1 := Real.sqrt (M 1 1)
    let s2 := Real.sqrt (M 2 2)
    let v : Fin 3 → ℝ := ![y0 / s0, y1 / s1, y2 / s2]
    v ⬝ᵥ (M *ᵥ v) = y0 ^ 2 + y1 ^ 2 + y2 ^ 2 +
      2 * (M 0 1 / (s0 * s1)) * y0 * y1 + 2 * (M 0 2 / (s0 * s2)) * y0 * y2 +
      2 * (M 1 2 / (s1 * s2)) * y1 * y2 := by
  dsimp only
  have hs0 : Real.sqrt (M 0 0) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hs1 : Real.sqrt (M 1 1) ≠ 0 := (Real.sqrt_pos.mpr hm1).ne'
  have hs2 : Real.sqrt (M 2 2) ≠ 0 := (Real.sqrt_pos.mpr hm2).ne'
  rw [quadForm_three_eq hM]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [quadForm_three_norm_eq hm0 hm1 hm2, mul_div_cancel₀ y0 hs0, mul_div_cancel₀ y1 hs1,
    mul_div_cancel₀ y2 hs2]

private lemma delta_nonneg_from_copos_pos {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hcop : M.IsCopositive) (hm0 : 0 < M 0 0) (hm1 : 0 < M 1 1) (hm2 : 0 < M 2 2)
    (hα : 0 ≤ M 0 1 + Real.sqrt (M 0 0 * M 1 1))
    (hβ : 0 ≤ M 0 2 + Real.sqrt (M 0 0 * M 2 2))
    (hγ : 0 ≤ M 1 2 + Real.sqrt (M 1 1 * M 2 2)) :
    0 ≤ M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) *
        (M 0 2 + Real.sqrt (M 0 0 * M 2 2)) * (M 1 2 + Real.sqrt (M 1 1 * M 2 2))) := by
  have hs0 : 0 < Real.sqrt (M 0 0) := Real.sqrt_pos.mpr hm0
  have hs1 : 0 < Real.sqrt (M 1 1) := Real.sqrt_pos.mpr hm1
  have hs2 : 0 < Real.sqrt (M 2 2) := Real.sqrt_pos.mpr hm2
  have hnorm_cop : ∀ y0 y1 y2 : ℝ, 0 ≤ y0 → 0 ≤ y1 → 0 ≤ y2 →
      0 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * (M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1))) *
        y0 * y1 + 2 * (M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2))) * y0 * y2 +
        2 * (M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2))) * y1 * y2 := by
    intro y0 y1 y2 hy0 hy1 hy2
    rw [← quadForm_div_sqrt_eq hM hm0 hm1 hm2 y0 y1 y2]
    exact hcop _ (fun i ↦ by
      fin_cases i <;> simp [div_nonneg, hy0, hy1, hy2, hs0.le, hs1.le, hs2.le])
  have hδ_norm := delta_nonneg_of_norm_copos (neg_one_le_div_sqrt_mul hm0 hm1 hα)
    (neg_one_le_div_sqrt_mul hm0 hm2 hβ) (neg_one_le_div_sqrt_mul hm1 hm2 hγ) hnorm_cop
  have hδ_eq := delta_three_norm_eq hm0 hm1 hm2
  dsimp only at hδ_eq
  rw [hδ_eq]
  exact mul_nonneg (by positivity) hδ_norm

private lemma quadForm_nonneg_from_cond_pos {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hm0 : 0 < M 0 0) (hm1 : 0 < M 1 1) (hm2 : 0 < M 2 2)
    (hα : 0 ≤ M 0 1 + Real.sqrt (M 0 0 * M 1 1))
    (hβ : 0 ≤ M 0 2 + Real.sqrt (M 0 0 * M 2 2))
    (hγ : 0 ≤ M 1 2 + Real.sqrt (M 1 1 * M 2 2))
    (hδ : 0 ≤ M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) *
        (M 0 2 + Real.sqrt (M 0 0 * M 2 2)) * (M 1 2 + Real.sqrt (M 1 1 * M 2 2))))
    {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hs0 : 0 < Real.sqrt (M 0 0) := Real.sqrt_pos.mpr hm0
  have hs1 : 0 < Real.sqrt (M 1 1) := Real.sqrt_pos.mpr hm1
  have hs2 : 0 < Real.sqrt (M 2 2) := Real.sqrt_pos.mpr hm2
  have hδ_eq := delta_three_norm_eq hm0 hm1 hm2
  dsimp only at hδ_eq
  have hδ_norm : 0 ≤ M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) +
      M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2)) +
      M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2)) + 1 +
      Real.sqrt (2 * (1 + M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1))) *
        (1 + M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2))) *
        (1 + M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2)))) :=
    nonneg_of_mul_nonneg_right (hδ_eq ▸ hδ) (by positivity)
  rw [quadForm_three_eq hM, quadForm_three_norm_eq hm0 hm1 hm2]
  exact norm_three_nonneg_of_cond (neg_one_le_div_sqrt_mul hm0 hm1 hα)
    (neg_one_le_div_sqrt_mul hm0 hm2 hβ) (neg_one_le_div_sqrt_mul hm1 hm2 hγ) hδ_norm
    (mul_nonneg hs0.le (hx 0)) (mul_nonneg hs1.le (hx 1)) (mul_nonneg hs2.le (hx 2))

private lemma delta_pos_from_strict_copos_pos {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hcop : PaperLib.Matrix.IsStrictlyCopositive M) (hm0 : 0 < M 0 0) (hm1 : 0 < M 1 1)
    (hm2 : 0 < M 2 2)
    (hα : 0 < M 0 1 + Real.sqrt (M 0 0 * M 1 1))
    (hβ : 0 < M 0 2 + Real.sqrt (M 0 0 * M 2 2))
    (hγ : 0 < M 1 2 + Real.sqrt (M 1 1 * M 2 2)) :
    0 < M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) *
        (M 0 2 + Real.sqrt (M 0 0 * M 2 2)) * (M 1 2 + Real.sqrt (M 1 1 * M 2 2))) := by
  have hs0 : 0 < Real.sqrt (M 0 0) := Real.sqrt_pos.mpr hm0
  have hs1 : 0 < Real.sqrt (M 1 1) := Real.sqrt_pos.mpr hm1
  have hs2 : 0 < Real.sqrt (M 2 2) := Real.sqrt_pos.mpr hm2
  have hnorm_cop : ∀ y0 y1 y2 : ℝ, 0 ≤ y0 → 0 ≤ y1 → 0 ≤ y2 → y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0 →
      0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + 2 * (M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1))) *
        y0 * y1 + 2 * (M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2))) * y0 * y2 +
        2 * (M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2))) * y1 * y2 := by
    intro y0 y1 y2 hy0 hy1 hy2 hne
    rw [← quadForm_div_sqrt_eq hM hm0 hm1 hm2 y0 y1 y2]
    refine hcop _ (fun i ↦ by fin_cases i <;> simp [div_nonneg, hy0, hy1, hy2, hs0.le, hs1.le,
      hs2.le]) fun e ↦ ?_
    rcases hne with h0 | h1 | h2
    · exact h0 ((div_eq_zero_iff.mp (congrFun e 0)).resolve_right hs0.ne')
    · exact h1 ((div_eq_zero_iff.mp (congrFun e 1)).resolve_right hs1.ne')
    · exact h2 ((div_eq_zero_iff.mp (congrFun e 2)).resolve_right hs2.ne')
  have hδ_norm := delta_pos_of_norm_strict_copos (neg_one_lt_div_sqrt_mul hm0 hm1 hα)
    (neg_one_lt_div_sqrt_mul hm0 hm2 hβ) (neg_one_lt_div_sqrt_mul hm1 hm2 hγ) hnorm_cop
  have hδ_eq := delta_three_norm_eq hm0 hm1 hm2
  dsimp only at hδ_eq
  rw [hδ_eq]
  exact mul_pos (by positivity) hδ_norm

private lemma quadForm_pos_from_cond_pos {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hm0 : 0 < M 0 0) (hm1 : 0 < M 1 1) (hm2 : 0 < M 2 2)
    (hα : 0 < M 0 1 + Real.sqrt (M 0 0 * M 1 1))
    (hβ : 0 < M 0 2 + Real.sqrt (M 0 0 * M 2 2))
    (hγ : 0 < M 1 2 + Real.sqrt (M 1 1 * M 2 2))
    (hδ : 0 < M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) *
        (M 0 2 + Real.sqrt (M 0 0 * M 2 2)) * (M 1 2 + Real.sqrt (M 1 1 * M 2 2))))
    {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0) :
    0 < x ⬝ᵥ (M *ᵥ x) := by
  have hs0 : 0 < Real.sqrt (M 0 0) := Real.sqrt_pos.mpr hm0
  have hs1 : 0 < Real.sqrt (M 1 1) := Real.sqrt_pos.mpr hm1
  have hs2 : 0 < Real.sqrt (M 2 2) := Real.sqrt_pos.mpr hm2
  have hδ_eq := delta_three_norm_eq hm0 hm1 hm2
  dsimp only at hδ_eq
  have hδ_norm : 0 < M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1)) +
      M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2)) +
      M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2)) + 1 +
      Real.sqrt (2 * (1 + M 0 1 / (Real.sqrt (M 0 0) * Real.sqrt (M 1 1))) *
        (1 + M 0 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 2 2))) *
        (1 + M 1 2 / (Real.sqrt (M 1 1) * Real.sqrt (M 2 2)))) :=
    pos_of_mul_pos_right (hδ_eq ▸ hδ) (by positivity)
  have hy_ne : Real.sqrt (M 0 0) * x 0 ≠ 0 ∨ Real.sqrt (M 1 1) * x 1 ≠ 0 ∨
      Real.sqrt (M 2 2) * x 2 ≠ 0 := by
    by_contra hno; push Not at hno
    exact hne (funext fun i ↦ by
      fin_cases i
      · exact (mul_eq_zero.mp hno.1).resolve_left hs0.ne'
      · exact (mul_eq_zero.mp hno.2.1).resolve_left hs1.ne'
      · exact (mul_eq_zero.mp hno.2.2).resolve_left hs2.ne')
  rw [quadForm_three_eq hM, quadForm_three_norm_eq hm0 hm1 hm2]
  exact norm_three_pos_of_cond (neg_one_lt_div_sqrt_mul hm0 hm1 hα)
    (neg_one_lt_div_sqrt_mul hm0 hm2 hβ) (neg_one_lt_div_sqrt_mul hm1 hm2 hγ) hδ_norm
    (mul_nonneg hs0.le (hx 0)) (mul_nonneg hs1.le (hx 1)) (mul_nonneg hs2.le (hx 2)) hy_ne

end ThreeByThreeHelpers

/-- **Copositivity criterion for `3 × 3` symmetric real matrices**
(Simpson–Spector, Hadeler, Nadler, Chang–Sederberg, Andersson–Chang–Elfving):
a symmetric matrix `M : Matrix (Fin 3) (Fin 3) ℝ` is copositive if and only if
`0 ≤ M 0 0`, `0 ≤ M 1 1`, `0 ≤ M 2 2`, `0 ≤ α`, `0 ≤ β`, `0 ≤ γ`, and `0 ≤ δ`, where
`α = M 0 1 + √(M 0 0 * M 1 1)`, `β = M 0 2 + √(M 0 0 * M 2 2)`, `γ = M 1 2 + √(M 1 1 * M 2 2)`,
and `δ = M 0 1 * √(M 2 2) + M 0 2 * √(M 1 1) + M 1 2 * √(M 0 0) + √(M 0 0 * M 1 1 * M 2 2) +
√(2 * α * β * γ)`. -/
theorem isCopositive_three_iff {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    let δ := M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * α * β * γ)
    M.IsCopositive ↔
      0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 2 2 ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ := by
  dsimp only
  set α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
  set β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
  set γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
  constructor
  · intro hcop
    have hm0 : 0 ≤ M 0 0 := diag_nonneg_of_isCopositive hcop 0
    have hm1 : 0 ≤ M 1 1 := diag_nonneg_of_isCopositive hcop 1
    have hm2 : 0 ≤ M 2 2 := diag_nonneg_of_isCopositive hcop 2
    have hα : 0 ≤ α := offDiag_pair_nonneg_of_copos hm0 hm1 fun u v hu hv ↦ by
      let w : Fin 3 → ℝ := ![u, v, 0]
      have hw0 : w 0 = u := rfl
      have hw1 : w 1 = v := rfl
      have hw2 : w 2 = 0 := rfl
      have h := hcop w (fun i ↦ by fin_cases i <;> simp [w, hu, hv])
      rw [quadForm_three_eq hM, hw0, hw1, hw2] at h
      linarith
    have hβ : 0 ≤ β := offDiag_pair_nonneg_of_copos hm0 hm2 fun u v hu hv ↦ by
      let w : Fin 3 → ℝ := ![u, 0, v]
      have hw0 : w 0 = u := rfl
      have hw1 : w 1 = 0 := rfl
      have hw2 : w 2 = v := rfl
      have h := hcop w (fun i ↦ by fin_cases i <;> simp [w, hu, hv])
      rw [quadForm_three_eq hM, hw0, hw1, hw2] at h
      linarith
    have hγ : 0 ≤ γ := offDiag_pair_nonneg_of_copos hm1 hm2 fun u v hu hv ↦ by
      let w : Fin 3 → ℝ := ![0, u, v]
      have hw0 : w 0 = 0 := rfl
      have hw1 : w 1 = u := rfl
      have hw2 : w 2 = v := rfl
      have h := hcop w (fun i ↦ by fin_cases i <;> simp [w, hu, hv])
      rw [quadForm_three_eq hM, hw0, hw1, hw2] at h
      linarith
    refine ⟨hm0, hm1, hm2, hα, hβ, hγ, ?_⟩
    rcases hm0.eq_or_lt with hm0_0 | hm0_pos
    · have hm0' : M 0 0 = 0 := hm0_0.symm
      have h01 : 0 ≤ M 0 1 := by simpa [α, hm0'] using hα
      have h02 : 0 ≤ M 0 2 := by simpa [β, hm0'] using hβ
      have hs1_0 : 0 ≤ Real.sqrt (M 1 1) := Real.sqrt_nonneg _
      have hs2_0 : 0 ≤ Real.sqrt (M 2 2) := Real.sqrt_nonneg _
      have hsqrt_0 : 0 ≤ Real.sqrt (2 * α * β * γ) := Real.sqrt_nonneg _
      simp only [hm0', zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      nlinarith [mul_nonneg h01 hs2_0, mul_nonneg h02 hs1_0]
    rcases hm1.eq_or_lt with hm1_0 | hm1_pos
    · have hm1' : M 1 1 = 0 := hm1_0.symm
      have h01 : 0 ≤ M 0 1 := by simpa [α, hm1'] using hα
      have h12 : 0 ≤ M 1 2 := by simpa [γ, hm1'] using hγ
      have hs0_0 : 0 ≤ Real.sqrt (M 0 0) := Real.sqrt_nonneg _
      have hs2_0 : 0 ≤ Real.sqrt (M 2 2) := Real.sqrt_nonneg _
      have hsqrt_0 : 0 ≤ Real.sqrt (2 * α * β * γ) := Real.sqrt_nonneg _
      simp only [hm1', mul_zero, zero_mul, Real.sqrt_zero]
      nlinarith [mul_nonneg h01 hs2_0, mul_nonneg h12 hs0_0]
    rcases hm2.eq_or_lt with hm2_0 | hm2_pos
    · have hm2' : M 2 2 = 0 := hm2_0.symm
      have h02 : 0 ≤ M 0 2 := by simpa [β, hm2'] using hβ
      have h12 : 0 ≤ M 1 2 := by simpa [γ, hm2'] using hγ
      have hs0_0 : 0 ≤ Real.sqrt (M 0 0) := Real.sqrt_nonneg _
      have hs1_0 : 0 ≤ Real.sqrt (M 1 1) := Real.sqrt_nonneg _
      have hsqrt_0 : 0 ≤ Real.sqrt (2 * α * β * γ) := Real.sqrt_nonneg _
      simp only [hm2', mul_zero, Real.sqrt_zero]
      nlinarith [mul_nonneg h02 hs1_0, mul_nonneg h12 hs0_0]
    exact delta_nonneg_from_copos_pos hM hcop hm0_pos hm1_pos hm2_pos hα hβ hγ
  · rintro ⟨hm0, hm1, hm2, hα, hβ, hγ, hδ⟩ x hx
    rcases hm0.eq_or_lt with hm0_0 | hm0_pos
    · have hm0' : M 0 0 = 0 := hm0_0.symm
      have h01 : 0 ≤ M 0 1 := by simpa [α, hm0'] using hα
      have h02 : 0 ≤ M 0 2 := by simpa [β, hm0'] using hβ
      have h12 : 0 ≤ M 1 2 + Real.sqrt (M 1 1) * Real.sqrt (M 2 2) := by
        simpa [γ, Real.sqrt_mul hm1] using hγ
      rw [quadForm_three_eq hM]
      exact quadForm_nonneg_of_diag0_zero hm0' hm1 hm2 h01 h02 h12 (hx 0) (hx 1) (hx 2)
    rcases hm1.eq_or_lt with hm1_0 | hm1_pos
    · have hm1' : M 1 1 = 0 := hm1_0.symm
      have h01 : 0 ≤ M 0 1 := by simpa [α, hm1'] using hα
      have h12 : 0 ≤ M 1 2 := by simpa [γ, hm1'] using hγ
      have h02 : 0 ≤ M 0 2 + Real.sqrt (M 0 0) * Real.sqrt (M 2 2) := by
        simpa [β, Real.sqrt_mul hm0] using hβ
      rw [quadForm_three_eq hM]
      linarith [quadForm_nonneg_of_diag0_zero hm1' hm0 hm2 h01 h12 h02 (hx 1) (hx 0) (hx 2)]
    rcases hm2.eq_or_lt with hm2_0 | hm2_pos
    · have hm2' : M 2 2 = 0 := hm2_0.symm
      have h02 : 0 ≤ M 0 2 := by simpa [β, hm2'] using hβ
      have h12 : 0 ≤ M 1 2 := by simpa [γ, hm2'] using hγ
      have h01 : 0 ≤ M 0 1 + Real.sqrt (M 0 0) * Real.sqrt (M 1 1) := by
        simpa [α, Real.sqrt_mul hm0] using hα
      rw [quadForm_three_eq hM]
      linarith [quadForm_nonneg_of_diag0_zero hm2' hm0 hm1 h02 h12 h01 (hx 2) (hx 0) (hx 1)]
    exact quadForm_nonneg_from_cond_pos hM hm0_pos hm1_pos hm2_pos hα hβ hγ hδ hx

/-- **Strict copositivity criterion for `3 × 3` symmetric real matrices**
(Simpson–Spector, Hadeler, Nadler, Chang–Sederberg, Andersson–Chang–Elfving):
a symmetric matrix `M : Matrix (Fin 3) (Fin 3) ℝ` is strictly copositive if and only if
`0 < M 0 0`, `0 < M 1 1`, `0 < M 2 2`, `0 < α`, `0 < β`, `0 < γ`, and `0 < δ`. -/
theorem isStrictlyCopositive_three_iff {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    let δ := M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * α * β * γ)
    PaperLib.Matrix.IsStrictlyCopositive M ↔
      0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M 2 2 ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ := by
  dsimp only
  constructor
  · intro hcop
    have hm0 : 0 < M 0 0 := diag_pos_of_isStrictlyCopositive hcop 0
    have hm1 : 0 < M 1 1 := diag_pos_of_isStrictlyCopositive hcop 1
    have hm2 : 0 < M 2 2 := diag_pos_of_isStrictlyCopositive hcop 2
    have hα : 0 < M 0 1 + Real.sqrt (M 0 0 * M 1 1) :=
      offDiag_pair_pos_of_strict_copos hm0 hm1 fun u v hu hv huv ↦ by
        let w : Fin 3 → ℝ := ![u, v, 0]
        have hw0 : w 0 = u := rfl
        have hw1 : w 1 = v := rfl
        have hw2 : w 2 = 0 := rfl
        have hne : w ≠ 0 := fun e ↦ by
          rcases huv with hu0 | hv0
          · exact hu0 (hw0 ▸ congrFun e 0)
          · exact hv0 (hw1 ▸ congrFun e 1)
        have h := hcop w (fun i ↦ by fin_cases i <;> simp [w, hu, hv]) hne
        rw [quadForm_three_eq hM, hw0, hw1, hw2] at h
        linarith
    have hβ : 0 < M 0 2 + Real.sqrt (M 0 0 * M 2 2) :=
      offDiag_pair_pos_of_strict_copos hm0 hm2 fun u v hu hv huv ↦ by
        let w : Fin 3 → ℝ := ![u, 0, v]
        have hw0 : w 0 = u := rfl
        have hw1 : w 1 = 0 := rfl
        have hw2 : w 2 = v := rfl
        have hne : w ≠ 0 := fun e ↦ by
          rcases huv with hu0 | hv0
          · exact hu0 (hw0 ▸ congrFun e 0)
          · exact hv0 (hw2 ▸ congrFun e 2)
        have h := hcop w (fun i ↦ by fin_cases i <;> simp [w, hu, hv]) hne
        rw [quadForm_three_eq hM, hw0, hw1, hw2] at h
        linarith
    have hγ : 0 < M 1 2 + Real.sqrt (M 1 1 * M 2 2) :=
      offDiag_pair_pos_of_strict_copos hm1 hm2 fun u v hu hv huv ↦ by
        let w : Fin 3 → ℝ := ![0, u, v]
        have hw0 : w 0 = 0 := rfl
        have hw1 : w 1 = u := rfl
        have hw2 : w 2 = v := rfl
        have hne : w ≠ 0 := fun e ↦ by
          rcases huv with hu0 | hv0
          · exact hu0 (hw1 ▸ congrFun e 1)
          · exact hv0 (hw2 ▸ congrFun e 2)
        have h := hcop w (fun i ↦ by fin_cases i <;> simp [w, hu, hv]) hne
        rw [quadForm_three_eq hM, hw0, hw1, hw2] at h
        linarith
    exact ⟨hm0, hm1, hm2, hα, hβ, hγ,
      delta_pos_from_strict_copos_pos hM hcop hm0 hm1 hm2 hα hβ hγ⟩
  · rintro ⟨hm0, hm1, hm2, hα, hβ, hγ, hδ⟩ x hx hne
    exact quadForm_pos_from_cond_pos hM hm0 hm1 hm2 hα hβ hγ hδ hx hne

section MatrixWitness

/-- Symmetric `3 × 3` copositive matrix `![![1, -1, 1], ![-1, 1, -1], ![1, -1, 1]]`
that is not strictly copositive (`δ = 0`, vanishing along `![1, 1, 0]`). -/
def coposThreeWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1
    | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1

/-- Definitional expansion of `Matrix.coposThreeWitness`. -/
theorem coposThreeWitness_def :
    coposThreeWitness = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1
      | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1) := by rfl

/-- `coposThreeWitness` is symmetric. -/
theorem isSymm_coposThreeWitness : coposThreeWitness.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `coposThreeWitness` is copositive. -/
theorem isCopositive_coposThreeWitness : coposThreeWitness.IsCopositive := by
  have hiff := isCopositive_three_iff isSymm_coposThreeWitness
  dsimp only at hiff
  rw [hiff]
  have hm0 : coposThreeWitness 0 0 = 1 := rfl
  have hm1 : coposThreeWitness 1 1 = 1 := rfl
  have hm2 : coposThreeWitness 2 2 = 1 := rfl
  have hm01 : coposThreeWitness 0 1 = -1 := rfl
  have hm02 : coposThreeWitness 0 2 = 1 := rfl
  have hm12 : coposThreeWitness 1 2 = -1 := rfl
  simp only [hm0, hm1, hm2, hm01, hm02, hm12]
  norm_num [Real.sqrt_one]

/-- `coposThreeWitness` is not strictly copositive (`x = ![1, 1, 0]` gives `0`). -/
theorem not_isStrictlyCopositive_coposThreeWitness :
    ¬ PaperLib.Matrix.IsStrictlyCopositive coposThreeWitness := by
  intro h
  have hne : (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) ≠ 0 := fun e ↦ by
    have h0 := congrFun e 0; norm_num at h0
  have hpos := h ![1, 1, 0] (fun i ↦ by fin_cases i <;> norm_num) hne
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hpos
  have h00 : coposThreeWitness 0 0 = 1 := rfl
  have h01 : coposThreeWitness 0 1 = -1 := rfl
  have h10 : coposThreeWitness 1 0 = -1 := rfl
  have h11 : coposThreeWitness 1 1 = 1 := rfl
  simp only [h00, h01, h10, h11, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
  norm_num at hpos

end MatrixWitness

end Matrix
