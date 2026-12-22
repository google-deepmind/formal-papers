module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import PaperLib.Analysis.BanachLocalTheory.KoenigSchuettFourier
public import PaperLib.Analysis.BooleanFunction.SpectralCalculus

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp $L^1$ Khintchine Inequality of König, Schütt, and Tomczak-Jaegermann

This module proves the sharp $L^1$ Khintchine inequality of König, Schütt, and
Tomczak-Jaegermann (1999) under standard Lean axioms: for every finite real family
`a : ι → ℝ` normalized by `∑ i, a i ^ 2 = 1`,
`|rademacherMomentKhintchine 1 a - √(2 / π)| ≤ (1 - √(2 / π)) * max_i |a i|`.

The Fourier--cosine integral representations and small-coordinate tail bounds are developed in
`PaperLib.Analysis.BanachLocalTheory.KoenigSchuettFourier`; this module supplies the
real-space conditioning bounds for large coordinates, combines both regimes into the main
inequalities, proves the unnormalized homogeneous form, numerical constant bound, and sharpness
witness at standard basis vectors, and bridges the result to degree-one Walsh sums on the
Boolean hypercube.

## Main declarations

- `TauCeti.one_div_five_lt_one_sub_sqrt_two_div_pi`: numerical lower bound `1 / 5 < 1 - √(2 / π)`.
- `TauCeti.abs_rademacherMoment_one_sub_sqrt_two_div_pi_le_of_isMax`,
  `TauCeti.koenig_schuett_tomczak_jaegermann`,
  `TauCeti.koenig_schuett_tomczak_jaegermann_fin`: main König--Schütt--Tomczak-Jaegermann
  inequalities on finite unit vectors.
- `TauCeti.abs_rademacherMoment_one_sub_sqrt_two_div_pi_mul_le`: unnormalized homogeneous form.
- `TauCeti.abs_rademacherMoment_one_single_sub_sqrt_two_div_pi`: sharpness witness at a standard
  basis vector `Pi.single i₀ (1 : ℝ)`.
- `BooleanFunction.abs_cubeExpect_abs_sum_walshChar_singleton_sub_sqrt_two_div_pi_le_of_isMax`,
  `BooleanFunction.koenig_schuett_tomczak_jaegermann_cube`,
  `BooleanFunction.koenig_schuett_tomczak_jaegermann_cube_fin`: Boolean hypercube bridge for
  degree-one Walsh sums.

## References

* Ehud Friedgut, GIl Kalai, Assaf Naor, *FKN, first proof, rewritten*, arXiv:2105.03246 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Real
open scoped BigOperators

namespace TauCeti

/-! ### Section 1: Numerical constant bounds and real-space conditioning -/

private lemma sqrt_two_div_pi_gt : (7978 / 10000 : ℝ) < √(2 / π) := by
  rw [lt_sqrt (by norm_num)]; have := pi_lt_d4; rw [lt_div_iff₀ pi_pos]; nlinarith

private lemma sqrt_two_div_pi_lt : √(2 / π) < (7979 / 10000 : ℝ) := by
  rw [sqrt_lt' (by norm_num)]; have := pi_gt_d4; rw [div_lt_iff₀ pi_pos]; nlinarith

/-- Numerical constant lower bound `1 / 5 < 1 - √(2 / π)`. -/
theorem one_div_five_lt_one_sub_sqrt_two_div_pi : (1 : ℝ) / 5 < 1 - Real.sqrt (2 / Real.pi) := by
  linarith [sqrt_two_div_pi_lt]

private lemma abs_add_add_abs_sub_div_two (y x : ℝ) :
    (|y + x| + |y - x|) / 2 = |x| + max 0 (|y| - |x|) := by
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (|b + a| + |b - a|) / 2 = a + max 0 (b - a) := by
    intro a b ha hb
    rcases le_or_gt b a with hba | hba
    · rw [max_eq_left (sub_nonpos.2 hba), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_right (sub_pos.2 hba).le, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; ring
  have heven_x (w u : ℝ) : |w + (-u)| + |w - (-u)| = |w + u| + |w - u| := by
    rw [← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  have heven_y (u v : ℝ) : |(-u) + v| + |(-u) - v| = |u + v| + |u - v| := by
    rw [← abs_neg ((-u) + v), ← abs_neg ((-u) - v), neg_add, neg_neg, neg_sub, sub_neg_eq_add,
      add_comm v u, ← sub_eq_add_neg, add_comm]
  have hy : |y + x| + |y - x| = |(|y|) + (|x|)| + |(|y|) - (|x|)| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, ← heven_y (-y) x, neg_neg]
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, ← heven_x y (-x), neg_neg]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, ← heven_x (-y) (-x), neg_neg, ← heven_y (-y) x,
        neg_neg]
  rw [hy, hnonneg |x| |y| (abs_nonneg x) (abs_nonneg y)]

private lemma rademacherMoment_one_eq_add_expect_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (k : ι) :
    rademacherMomentKhintchine 1 a =
      |a k| + 𝔼 ε : {i : ι // i ≠ k} → ℤˣ, max 0 (|∑ i, (ε i : ℝ) * a i.val| - |a k|) := by
  let e : (ι → ℤˣ) ≃ (ℤˣ × ({i : ι // i ≠ k} → ℤˣ)) :=
    { toFun := fun ε ↦ (ε k, fun i ↦ ε i.val)
      invFun := fun p i ↦ if hi : i = k then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun ε ↦ by ext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun ⟨d, ε'⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.property]) }
  have hr1 : rademacherMomentKhintchine 1 a = 𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| := by
    rw [rademacherMoment_def_khintchine, inv_one, rpow_one]
    refine expect_congr rfl fun ε _ ↦ ?_
    simp only [rpow_one, Real.norm_eq_abs]; congr 1
    exact sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  have hsum (δ : ℤˣ) (ε' : {i : ι // i ≠ k} → ℤˣ) :
      ∑ i : ι, (e.symm (δ, ε') i : ℝ) * a i =
        (∑ i : {i : ι // i ≠ k}, (ε' i : ℝ) * a i.val) + (δ : ℝ) * a k := by
    rw [← add_sum_erase univ _ (mem_univ k), add_comm]
    congr 1
    · refine sum_bij (fun i hi ↦ ⟨i, (mem_erase.1 hi).1⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ ↦ ⟨i, mem_erase.2 ⟨hi, mem_univ _⟩, rfl⟩)
        (fun i hi ↦ by simp [e, (mem_erase.1 hi).1])
    · simp [e]
  rw [hr1, ← Fintype.expect_equiv e.symm _ _ fun _ ↦ rfl, ← univ_product_univ, expect_product,
    expect_comm]
  have hexp (ε' : {i : ι // i ≠ k} → ℤˣ) :
      (𝔼 δ : ℤˣ, |∑ i : ι, (e.symm (δ, ε') i : ℝ) * a i|) =
        |a k| + max 0 (|∑ i : {i : ι // i ≠ k}, (ε' i : ℝ) * a i.val| - |a k|) := by
    have h2 : (𝔼 δ : ℤˣ, |∑ i : ι, (e.symm (δ, ε') i : ℝ) * a i|) =
        (|(∑ i, (ε' i : ℝ) * a i.val) + a k| + |(∑ i, (ε' i : ℝ) * a i.val) - a k|) / 2 := by
      have hne : (1 : ℤˣ) ≠ -1 := by decide
      rw [Fintype.expect_eq_sum_div_card, Fintype.card, univ_units_int, sum_pair hne, card_pair hne]
      simp only [hsum, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg,
        neg_one_mul, ← sub_eq_add_neg]; norm_num
    rw [h2, abs_add_add_abs_sub_div_two]
  rw [expect_congr rfl fun ε' _ ↦ hexp ε', expect_add_distrib, expect_const univ_nonempty]

private lemma kst_large_m_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (k : ι) (hm : (2 / 3 : ℝ) ≤ |a k|) :
    √(2 / π) - rademacherMomentKhintchine 1 a ≤ (1 - √(2 / π)) * |a k| := by
  have hle : |a k| ≤ rademacherMomentKhintchine 1 a := by
    rw [rademacherMoment_one_eq_add_expect_max a k]
    exact le_add_of_nonneg_right (expect_nonneg fun _ _ ↦ le_max_left _ _)
  have hc := sqrt_two_div_pi_lt; nlinarith

private lemma kst_large_m_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) (k : ι) (hm : (23 / 50 : ℝ) ≤ |a k|) :
    rademacherMomentKhintchine 1 a - √(2 / π) ≤ (1 - √(2 / π)) * |a k| := by
  set m := |a k|
  have hm_pos : 0 < m := by linarith
  have hm_le1 : m ≤ 1 := by
    have hsq : m ^ 2 ≤ 1 := by
      rw [show m ^ 2 = a k ^ 2 from sq_abs _]
      exact (single_le_sum (f := fun i ↦ a i ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ k)).trans_eq ha
    nlinarith [abs_nonneg (a k)]
  have hmax (y : ℝ) : max 0 (|y| - m) ≤ y ^ 2 / (4 * m) := by
    rw [max_le_iff]; refine ⟨by positivity, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (|y| - 2 * m), sq_abs y]
  have hvar : (𝔼 ε : {i : ι // i ≠ k} → ℤˣ, (∑ i, (ε i : ℝ) * a i.val) ^ 2) = 1 - m ^ 2 := by
    have hsq := expect_norm_sum_units_smul_sq ℝ (fun i : {i : ι // i ≠ k} ↦ a i.val)
    have hlhs : (𝔼 ε : {i : ι // i ≠ k} → ℤˣ, ‖∑ i, ε i • a i.val‖ ^ 2) =
        𝔼 ε : {i : ι // i ≠ k} → ℤˣ, (∑ i, (ε i : ℝ) * a i.val) ^ 2 :=
      expect_congr rfl fun ε _ ↦ by
        simp only [Real.norm_eq_abs, sq_abs]; congr 2
        funext i; simp [Units.smul_def, zsmul_eq_mul]
    have hrhs : ∑ i : {i : ι // i ≠ k}, ‖a i.val‖ ^ 2 = ∑ i ∈ univ.erase k, a i ^ 2 := by
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact sum_bij (fun i _ ↦ i.val) (fun i _ ↦ mem_erase.2 ⟨i.property, mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (mem_erase.1 hi).1⟩, mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hlhs, hrhs] at hsq
    have had := add_sum_erase univ (fun i ↦ a i ^ 2) (mem_univ k)
    rw [ha] at had; rw [hsq, show m ^ 2 = a k ^ 2 from sq_abs _]; linarith
  have hE : rademacherMomentKhintchine 1 a ≤ m + (1 - m ^ 2) / (4 * m) := by
    rw [rademacherMoment_one_eq_add_expect_max a k]; refine add_le_add le_rfl ?_
    calc (𝔼 ε : {i : ι // i ≠ k} → ℤˣ, max 0 (|∑ i, (ε i : ℝ) * a i.val| - m))
        ≤ 𝔼 ε : {i : ι // i ≠ k} → ℤˣ, (∑ i, (ε i : ℝ) * a i.val) ^ 2 / (4 * m) :=
          expect_le_expect fun ε _ ↦ hmax _
      _ = (1 - m ^ 2) / (4 * m) := by rw [← expect_div, hvar]
  have hc := sqrt_two_div_pi_gt
  have hgoal : m + (1 - m ^ 2) / (4 * m) - √(2 / π) ≤ (1 - √(2 / π)) * m := by
    rw [← sub_nonneg]
    have hid : (1 - √(2 / π)) * m - (m + (1 - m ^ 2) / (4 * m) - √(2 / π)) =
        (1 - m) * ((4 * √(2 / π) - 1) * m - 1) / (4 * m) := by field_simp [hm_pos.ne']; ring
    rw [hid]; refine div_nonneg (mul_nonneg (sub_nonneg.2 hm_le1) ?_) (by positivity); nlinarith
  linarith

/-! ### Section 2: Main König--Schütt--Tomczak-Jaegermann theorems -/

/-- **König--Schütt--Tomczak-Jaegermann $L^1$ Khintchine inequality (maximizer form).** For every
finite real unit vector `a : ι → ℝ` (`∑ i, a i ^ 2 = 1`) and maximizer `k : ι` with
`∀ i, |a i| ≤ |a k|`,
`|rademacherMomentKhintchine 1 a - √(2 / π)| ≤ (1 - √(2 / π)) * |a k|`. -/
theorem abs_rademacherMoment_one_sub_sqrt_two_div_pi_le_of_isMax
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    {k : ι} (hk : ∀ i, |a i| ≤ |a k|) :
    |rademacherMomentKhintchine 1 a - Real.sqrt (2 / Real.pi)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * |a k| := by
  have hm_pos : 0 < |a k| := by
    by_contra hm0; push Not at hm0
    have hall : ∀ i, a i = 0 := fun i ↦
      abs_eq_zero.1 (le_antisymm ((hk i).trans hm0) (abs_nonneg _))
    simp [hall] at ha
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (23 / 50 : ℝ) |a k| with hbig | hsmall
    · exact kst_large_m_upper_bound ha k hbig
    · exact kst_small_m_upper_bound ha hk hm_pos hsmall.le
  · rcases le_or_gt (2 / 3 : ℝ) |a k| with hbig | hsmall
    · exact kst_large_m_lower_bound k hbig
    · exact kst_small_m_lower_bound ha hk hm_pos hsmall.le

/-- **König--Schütt--Tomczak-Jaegermann $L^1$ Khintchine inequality.** For every nonempty finite
real unit vector `a : ι → ℝ` (`∑ i, a i ^ 2 = 1`),
`|rademacherMomentKhintchine 1 a - √(2 / π)| ≤ (1 - √(2 / π)) * max_i |a i|`. -/
theorem koenig_schuett_tomczak_jaegermann
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    |rademacherMomentKhintchine 1 a - Real.sqrt (2 / Real.pi)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i ↦ |a i|) univ_nonempty
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) = |a k| :=
    le_antisymm (sup'_le _ _ fun i hi ↦ hk i hi) (le_sup' (fun i ↦ |a i|) (mem_univ k))
  rw [hsup]
  exact abs_rademacherMoment_one_sub_sqrt_two_div_pi_le_of_isMax ha fun i ↦ hk i (mem_univ i)

/-- **König--Schütt--Tomczak-Jaegermann inequality on `Fin n` (`n ≥ 1`).** -/
theorem koenig_schuett_tomczak_jaegermann_fin
    {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∑ i : Fin n, a i ^ 2 = 1) :
    |rademacherMomentKhintchine 1 a - Real.sqrt (2 / Real.pi)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) :=
  koenig_schuett_tomczak_jaegermann ha

/-- **Unnormalized homogeneous König--Schütt--Tomczak-Jaegermann inequality.** For every finite
real family `a : ι → ℝ` over a nonempty index set,
`|rademacherMomentKhintchine 1 a - √(2 / π) * ‖a‖_2| ≤ (1 - √(2 / π)) * max_i |a i|`. -/
theorem abs_rademacherMoment_one_sub_sqrt_two_div_pi_mul_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ι → ℝ) :
    |rademacherMomentKhintchine 1 a - Real.sqrt (2 / Real.pi) * Real.sqrt (∑ i, a i ^ 2)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) := by
  by_cases ha0 : ∑ i, a i ^ 2 = 0
  · have hall : ∀ i, a i = 0 := fun i ↦ sq_eq_zero_iff.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 ha0 i (mem_univ i))
    have ha_eq : a = 0 := funext hall
    simp [ha_eq, rademacherMoment_zero_khintchine zero_lt_one]
  have hsum_pos : 0 < ∑ i, a i ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm ha0)
  set r : ℝ := √(∑ i, a i ^ 2)
  have hr_pos : 0 < r := sqrt_pos.2 hsum_pos
  set b : ι → ℝ := fun i ↦ r⁻¹ * a i
  have hb : ∑ i, b i ^ 2 = 1 := by
    have hsq : r ^ 2 = ∑ i, a i ^ 2 := sq_sqrt hsum_pos.le
    calc ∑ i, (r⁻¹ * a i) ^ 2 = (r ^ 2)⁻¹ * ∑ i, a i ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, a i ^ 2)⁻¹ * ∑ i, a i ^ 2 := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ hsum_pos.ne'
  have hk := koenig_schuett_tomczak_jaegermann hb
  have hmom : rademacherMomentKhintchine 1 b = r⁻¹ * rademacherMomentKhintchine 1 a := by
    have h := rademacherMoment_smul_khintchine (𝕜 := ℝ) zero_lt_one r⁻¹ a
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos)] at h
    exact h
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |b i|) =
      r⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) := by
    obtain ⟨k, _, hk_max⟩ := exists_max_image univ (fun i ↦ |a i|) univ_nonempty
    have h1 : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) = |a k| :=
      le_antisymm (sup'_le _ _ hk_max) (le_sup' (fun i ↦ |a i|) (mem_univ k))
    have h2 : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |b i|) = |b k| := by
      refine le_antisymm (sup'_le _ _ fun i hi ↦ ?_) (le_sup' (fun i ↦ |b i|) (mem_univ k))
      simp only [b, abs_mul, abs_of_pos (inv_pos.2 hr_pos)]
      exact mul_le_mul_of_nonneg_left (hk_max i hi) (by positivity)
    rw [h1, h2]; simp [b, abs_mul, abs_of_pos (inv_pos.2 hr_pos)]
  rw [hmom, hsup] at hk
  have hmul := mul_le_mul_of_nonneg_left hk hr_pos.le
  rw [← abs_of_pos hr_pos, ← abs_mul, abs_of_pos hr_pos] at hmul
  simpa only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_one,
    mul_left_comm r (1 - √(2 / π)), mul_comm r (√(2 / π))] using hmul

/-- **Sharpness witness in every dimension `n ≥ 1`.** A standard basis vector `Pi.single i₀ (1 : ℝ)`
attains exact equality `|R_1(e_{i₀}) - √(2 / π)| = (1 - √(2 / π)) * max_i |e_{i₀, i}|`. -/
theorem abs_rademacherMoment_one_single_sub_sqrt_two_div_pi
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (i₀ : ι) :
    |rademacherMomentKhintchine 1 (Pi.single i₀ (1 : ℝ)) - Real.sqrt (2 / Real.pi)| =
      (1 - Real.sqrt (2 / Real.pi)) *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Pi.single i₀ (1 : ℝ) i|) := by
  have hmom : rademacherMomentKhintchine 1 (Pi.single i₀ (1 : ℝ)) = 1 := by
    rw [rademacherMoment_def_khintchine, inv_one, rpow_one]
    have hpt (ε : ι → ℤˣ) : ‖∑ i, ε i • ((Pi.single i₀ (1 : ℝ) : ι → ℝ) i)‖ ^ (1 : ℝ) = 1 := by
      rw [rpow_one, Real.norm_eq_abs, sum_eq_single i₀
        (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
      simp only [Units.smul_def, zsmul_eq_mul, Pi.single_eq_same, mul_one]
      rcases Int.units_eq_one_or (ε i₀) with h | h <;> simp [h]
    simp_rw [hpt, expect_const univ_nonempty]
  have h1 : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Pi.single i₀ (1 : ℝ) i|) := by
    have hle := le_sup' (f := fun i : ι ↦ |Pi.single i₀ (1 : ℝ) i|) (Finset.mem_univ i₀)
    rwa [Pi.single_eq_same, abs_one] at hle
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Pi.single i₀ (1 : ℝ) i|) = 1 :=
    le_antisymm (sup'_le _ _ fun i _ ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hi]) h1
  have hc_lt := sqrt_two_div_pi_lt
  rw [hmom, hsup, mul_one, abs_of_pos (by linarith)]

end TauCeti

/-! ### Section 3: Boolean hypercube bridge -/

namespace BooleanFunction

open Finset
open scoped BigOperators BooleanFunction

private def boolUnitsEquiv : Bool ≃ ℤˣ where
  toFun b := if b then (-1 : ℤˣ) else 1
  invFun u := decide (u = -1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma boolSign_eq_boolUnitsEquiv (b : Bool) :
    CommunicationComplexity.boolSign b = ((boolUnitsEquiv b : ℤ) : ℝ) := by
  cases b <;> simp [boolUnitsEquiv, CommunicationComplexity.boolSign_false,
    CommunicationComplexity.boolSign_true]

private lemma cubeExpect_abs_sum_walshChar_singleton_eq_rademacherMoment
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    cubeExpect (fun x : ι → Bool ↦ |∑ i : ι, a i * walshChar {i} x|) =
      TauCeti.rademacherMomentKhintchine 1 a := by
  rw [cubeExpect_eq_expect, TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
  let e : (ι → Bool) ≃ (ι → ℤˣ) := Equiv.piCongrRight fun _ ↦ boolUnitsEquiv
  have heq_univ : (@Finset.univ (ι → Bool) instFintypeBoolCube) =
      (@Finset.univ (ι → Bool) Pi.instFintype) := by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  rw [heq_univ]
  refine Fintype.expect_equiv e _ _ fun x ↦ ?_
  simp only [Real.rpow_one, Real.norm_eq_abs]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [walshChar_singleton, boolSign_eq_boolUnitsEquiv, mul_comm, Units.smul_def, zsmul_eq_mul]
  rfl

/-- **Boolean hypercube König--Schütt--Tomczak-Jaegermann inequality (maximizer form).**
For every finite family `a : ι → ℝ` with `∑ i, a i ^ 2 = 1` and maximizer `k : ι`,
`|𝔼_x |∑ i, a_i χ_{i}(x)| - √(2 / π)| ≤ (1 - √(2 / π)) * |a k|`. -/
theorem abs_cubeExpect_abs_sum_walshChar_singleton_sub_sqrt_two_div_pi_le_of_isMax
    {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    {k : ι} (hk : ∀ i, |a i| ≤ |a k|) :
    |cubeExpect (fun x : ι → Bool ↦ |∑ i : ι, a i * walshChar {i} x|) - Real.sqrt (2 / Real.pi)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * |a k| := by
  classical
  rw [cubeExpect_abs_sum_walshChar_singleton_eq_rademacherMoment]
  exact TauCeti.abs_rademacherMoment_one_sub_sqrt_two_div_pi_le_of_isMax ha hk

/-- **Boolean hypercube König--Schütt--Tomczak-Jaegermann inequality.**
For every nonempty finite family `a : ι → ℝ` with `∑ i, a i ^ 2 = 1`,
`|𝔼_x |∑ i, a_i χ_{i}(x)| - √(2 / π)| ≤ (1 - √(2 / π)) * max_i |a i|`. -/
theorem koenig_schuett_tomczak_jaegermann_cube
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    |cubeExpect (fun x : ι → Bool ↦ |∑ i : ι, a i * walshChar {i} x|) - Real.sqrt (2 / Real.pi)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) := by
  classical
  rw [cubeExpect_abs_sum_walshChar_singleton_eq_rademacherMoment]
  exact TauCeti.koenig_schuett_tomczak_jaegermann ha

/-- **Boolean hypercube König--Schütt--Tomczak-Jaegermann inequality on `Fin n` (`n ≥ 1`).** -/
theorem koenig_schuett_tomczak_jaegermann_cube_fin
    {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∑ i : Fin n, a i ^ 2 = 1) :
    |cubeExpect (fun x : Fin n → Bool ↦ |∑ i : Fin n, a i * walshChar {i} x|) -
        Real.sqrt (2 / Real.pi)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) :=
  koenig_schuett_tomczak_jaegermann_cube ha

end BooleanFunction

end
