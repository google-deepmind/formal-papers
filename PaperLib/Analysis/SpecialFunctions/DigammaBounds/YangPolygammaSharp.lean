module

public import PaperLib.Analysis.SpecialFunctions.DigammaBounds.YangPolygamma

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp Yang Polygamma Enclosures and Best-Possible Constants

This module establishes the full sharp critical-parameter ordering
$$1/15 < 2/5 < a_3 < a_2 < a_1 < 4/5$$
for Yang's digamma approximant parameters `Real.yangCriticalA1`, `Real.yangCriticalA2`, and
`Real.yangCriticalA3`, proves the sharp trigamma and tetragamma enclosures on $(0, \infty)$ at
these critical parameters together with the full comparison chains against $a = 2/5$ and $a = 4/5$,
and characterizes $a_1$, $a_2$, and $a_3$ as the exact best-possible constants on $(1/15, \infty)$
for both strict and non-strict polygamma inequalities.

## Main declarations

- `Real.yangCriticalA1_bounds`, `Real.yangCriticalA2_bounds`, `Real.yangCriticalA3_bounds`,
  `Real.yangCriticalA_strict_chain`, `Real.yangTrigammaApprox_zero_yangCriticalA2`:
  strict bounds, ordering chain, and boundary value $\mathcal{L}_x(0, a_2) = \psi'(1)$.
- `Real.yangTrigammaApprox_a1_lt_polygamma_one`, `Real.polygamma_one_lt_yangTrigammaApprox_a2`,
  `Real.yangTetragammaApprox_a3_lt_polygamma_two`,
  `Real.polygamma_two_lt_yangTetragammaApprox_a1`, `Real.yangTrigammaApprox_chain`,
  `Real.yangTetragammaApprox_chain`: sharp trigamma and tetragamma inequalities and full chains
  on $(0, \infty)$.
- `Real.forall_yangTrigammaApprox_lt_polygamma_one_iff`,
  `Real.forall_yangTrigammaApprox_le_polygamma_one_iff`,
  `Real.forall_polygamma_one_lt_yangTrigammaApprox_iff`,
  `Real.forall_polygamma_one_le_yangTrigammaApprox_iff`,
  `Real.forall_yangTetragammaApprox_lt_polygamma_two_iff`,
  `Real.forall_yangTetragammaApprox_le_polygamma_two_iff`,
  `Real.forall_polygamma_two_lt_yangTetragammaApprox_iff`,
  `Real.forall_polygamma_two_le_yangTetragammaApprox_iff`: best-possible constant
  characterizations on $(1/15, \infty)$.

## References

* Tiehong Zhao, Miaokun Wang, *A lower bound for the beta function*, arXiv:2305.02754 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private algebraic and parameter helpers -/

private lemma yangCriticalA1_eq : yangCriticalA1 = (40 + 3 * sqrt 205) / 105 := rfl

private lemma yangCriticalA2_eq :
    yangCriticalA2 =
      (45 - 4 * Real.pi ^ 2 + 3 * sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405)) /
        (30 * (Real.pi ^ 2 - 9)) := rfl

private lemma yangSharp_c_strictMono {a₁ a₂ : ℝ} (ha₁ : 1 / 15 < a₁) (hlt : a₁ < a₂) :
    a₁ - 1 / (45 * a₁) < a₂ - 1 / (45 * a₂) := by
  have h1 : 0 < a₁ := by linarith
  have h2 : 0 < a₂ := by linarith
  have hdiff : (a₂ - 1 / (45 * a₂)) - (a₁ - 1 / (45 * a₁)) =
      (a₂ - a₁) * (45 * a₁ * a₂ + 1) / (45 * a₁ * a₂) := by
    field_simp [h1.ne', h2.ne']; ring
  rw [← sub_pos, hdiff]
  have hsub : 0 < a₂ - a₁ := sub_pos.mpr hlt
  positivity

private lemma yangSharp_c_gt {a : ℝ} (ha : 1 / 15 < a) : -4 / 15 < a - 1 / (45 * a) := by
  have ha0 : 0 < a := by linarith
  have hdiff : (a - 1 / (45 * a)) - (-4 / 15) = (15 * a - 1) * (3 * a + 1) / (45 * a) := by
    field_simp [ha0.ne']; ring
  rw [← sub_pos, hdiff]
  have h1 : 0 < 15 * a - 1 := by linarith
  have h2 : 0 < 3 * a + 1 := by linarith
  positivity

private lemma yangSharp_denom_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    0 < (x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45 := by
  have hc := yangSharp_c_gt ha
  nlinarith

private lemma yangSharp_lt_of_c_lt {a₁ a₂ : ℝ} (ha₁ : 1 / 15 < a₁) (ha₂ : 1 / 15 < a₂)
    (hc : a₁ - 1 / (45 * a₁) < a₂ - 1 / (45 * a₂)) : a₁ < a₂ := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact lt_irrefl _ hc
  · linarith [yangSharp_c_strictMono ha₂ hlt]

private lemma yangSharp_pi_sq_bounds :
    (98696 : ℝ) / 10000 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 98697 / 10000 := by
  have hlo : (3141592 : ℝ) / 1000000 < Real.pi := by linarith [pi_gt_d6]
  have hhi : Real.pi < 31416 / 10000 := by linarith [pi_lt_d4]
  constructor <;> nlinarith

private lemma yangSharp_a2_c :
    yangCriticalA2 - 1 / (45 * yangCriticalA2) =
      (45 - 4 * Real.pi ^ 2) / (15 * (Real.pi ^ 2 - 9)) := by
  obtain ⟨hpi_lo, _⟩ := yangSharp_pi_sq_bounds
  have hdisc : 0 < 4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 := by
    have : 4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 = (2 * Real.pi ^ 2 - 20) ^ 2 + 5 := by ring
    rw [this]; positivity
  have hsq : sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405) ^ 2 =
      4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 := sq_sqrt hdisc.le
  have hgt : 2 / 5 < sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405) := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    exact sqrt_lt_sqrt (by norm_num) (by nlinarith)
  rw [yangCriticalA2_eq]
  set S := sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405)
  have hpi9 : Real.pi ^ 2 - 9 ≠ 0 := by linarith
  have hN : 45 - 4 * Real.pi ^ 2 + 3 * S ≠ 0 := by linarith
  field_simp [hpi9, hN]
  have hexp : (45 - 4 * Real.pi ^ 2 + 3 * S) ^ 2 =
      (45 - 4 * Real.pi ^ 2) ^ 2 + 6 * (45 - 4 * Real.pi ^ 2) * S + 9 * S ^ 2 := by ring
  rw [hexp, hsq]; ring

private lemma yangSharp_a2_c_bounds :
    (423 : ℝ) / 1000 < yangCriticalA2 - 1 / (45 * yangCriticalA2) ∧
      yangCriticalA2 - 1 / (45 * yangCriticalA2) < 424 / 1000 := by
  rw [yangSharp_a2_c]
  obtain ⟨hlo, hhi⟩ := yangSharp_pi_sq_bounds
  have hden : 0 < 15 * (Real.pi ^ 2 - 9) := by linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> linarith

private lemma yangSharp_trigamma_zero_eq {a : ℝ} (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    yangTrigammaApprox 0 a = 15 * (3 * c + 1) / (2 * (15 * c + 4)) := by
  rw [yangTrigammaApprox_def]
  have hc := yangSharp_c_gt ha
  have h1 : 15 * (a - 1 / (45 * a)) + 4 ≠ 0 := by linarith
  have h2 := (yangSharp_denom_pos le_rfl ha).ne'
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero h2) (mul_ne_zero two_ne_zero h1)]; ring

private lemma yangSharp_tetragamma_zero_eq {a : ℝ} (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    yangTetragammaApprox 0 a = -15 * (45 * c ^ 2 + 36 * c + 10) / (2 * (15 * c + 4) ^ 2) := by
  rw [yangTetragammaApprox_def]
  have hc := yangSharp_c_gt ha
  have h1 : 15 * (a - 1 / (45 * a)) + 4 ≠ 0 := by linarith
  have h2 := (yangSharp_denom_pos le_rfl ha).ne'
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 h2))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1))]; ring

private lemma yangSharp_hasSum_tel {f : ℕ → ℝ} (hanti : ∀ k, f (k + 1) ≤ f k)
    (hlim : Tendsto f atTop (𝓝 0)) : HasSum (fun k ↦ f k - f (k + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ sub_nonneg.mpr (hanti k)]
  simp_rw [Finset.sum_range_sub' f]
  simpa using tendsto_const_nhds.sub hlim

private lemma yangSharp_polygamma_two_one_bounds :
    -24042 / 10000 < polygamma 2 1 ∧ polygamma 2 1 < -24004 / 10000 := by
  have hs := hasSum_polygamma_of_pos (by omega : 1 ≤ 2) zero_lt_one
  have hs' : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) (-polygamma 2 1 / 2) := by
    rw [show -polygamma 2 1 / 2 = -1 / 2 * polygamma 2 1 by ring]
    refine (hs.mul_left (-1 / 2)).congr_fun fun k ↦ ?_
    rw [Nat.factorial_two]; push_cast; ring
  have hsum16 : (12002 : ℝ) / 10000 < ∑ k ∈ Finset.range 16, 1 / ((k : ℝ) + 1) ^ 3 ∧
      ∑ k ∈ Finset.range 16, 1 / ((k : ℝ) + 1) ^ 3 < 120023 / 100000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hlo : (12002 : ℝ) / 10000 < -polygamma 2 1 / 2 :=
    lt_of_lt_of_le hsum16.1 (sum_le_hasSum (Finset.range 16) (fun k _ ↦ by positivity) hs')
  let f : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 16) * ((k : ℝ) + 17))
  have htel : HasSum (fun k ↦ f k - f (k + 1)) (1 / 544) := by
    have h := yangSharp_hasSum_tel (f := f) (fun k ↦ by
      dsimp only [f]
      exact one_div_le_one_div_of_le (by positivity)
        (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])) (by
      refine tendsto_const_nhds.div_atTop ?_
      refine Filter.tendsto_atTop_mono (fun N : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
      nlinarith [Nat.cast_nonneg (α := ℝ) N])
    exact (by dsimp only [f]; norm_num : f 0 = 1 / 544) ▸ h
  have htail_le := hasSum_le (fun k ↦ by
    dsimp only [f]
    have h1 : 0 < (((k + 16 : ℕ) : ℝ) + 1) ^ 3 := by positivity
    have h2 : 0 < 2 * ((k : ℝ) + 16) * ((k : ℝ) + 17) := by positivity
    have h3 : 0 < 2 * (((k + 1 : ℕ) : ℝ) + 16) * (((k + 1 : ℕ) : ℝ) + 17) := by positivity
    have heq : 1 / (2 * ((k : ℝ) + 16) * ((k : ℝ) + 17)) -
        1 / (2 * (((k + 1 : ℕ) : ℝ) + 16) * (((k + 1 : ℕ) : ℝ) + 17)) =
        1 / (((k : ℝ) + 16) * ((k : ℝ) + 17) * ((k : ℝ) + 18)) := by
      rw [div_sub_div _ _ h2.ne' h3.ne',
        div_eq_div_iff (mul_ne_zero h2.ne' h3.ne') (by positivity)]
      push_cast; ring
    rw [heq, div_le_div_iff₀ h1 (by positivity)]
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]) ((hasSum_nat_add_iff' 16).mpr hs') htel
  have hsplit := hs'.summable.sum_add_tsum_nat_add 16
  rw [hs'.tsum_eq] at hsplit
  constructor <;> linarith

private lemma yangSharp_a3_c_bounds :
    (380 : ℝ) / 1000 < yangCriticalA3 - 1 / (45 * yangCriticalA3) ∧
      yangCriticalA3 - 1 / (45 * yangCriticalA3) < 383 / 1000 := by
  have ha3 : 1 / 15 < yangCriticalA3 := existsUnique_yangCriticalA3.choose_spec.1.1
  have heq := yangSharp_tetragamma_zero_eq ha3
  dsimp only at heq
  rw [yangTetragammaApprox_zero_yangCriticalA3] at heq
  obtain ⟨hpsi_lo, hpsi_hi⟩ := yangSharp_polygamma_two_one_bounds
  set c := yangCriticalA3 - 1 / (45 * yangCriticalA3)
  have hc4 : 0 < 15 * c + 4 := by linarith [yangSharp_c_gt ha3]
  have hden : 0 < 2 * (15 * c + 4) ^ 2 := by positivity
  rw [heq, lt_div_iff₀ hden] at hpsi_lo
  rw [heq, div_lt_iff₀ hden] at hpsi_hi
  constructor
  · by_contra hle; push Not at hle
    have : 0 ≤ (380 / 1000 - c) * (c + 472 / 1000) := by nlinarith
    nlinarith
  · by_contra hle; push Not at hle
    have : 0 ≤ (c - 383 / 1000) * (c + 472 / 1000) := by nlinarith
    nlinarith

/-! ### Section 1: Parameter bounds and strict ordering chain -/

/-- Bounds $2/5 < a_1 < 4/5$ for `Real.yangCriticalA1`. -/
theorem yangCriticalA1_bounds : 2 / 5 < yangCriticalA1 ∧ yangCriticalA1 < 4 / 5 := by
  have h14 : (14 : ℝ) < sqrt 205 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h15 : sqrt 205 < 14 + 2 / 5 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 + 2 / 5)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [yangCriticalA1_eq]
  constructor <;> linarith

/-- Bounds $2/5 < a_2 < a_1$ for `Real.yangCriticalA2`. -/
theorem yangCriticalA2_bounds : 2 / 5 < yangCriticalA2 ∧ yangCriticalA2 < yangCriticalA1 := by
  obtain ⟨hc2_lo, hc2_hi⟩ := yangSharp_a2_c_bounds
  have ha2_gt : 1 / 15 < yangCriticalA2 := by
    by_contra hle; push Not at hle
    have hpos : 0 < yangCriticalA2 := by
      obtain ⟨hpi_lo, _⟩ := yangSharp_pi_sq_bounds
      have hgt : 2 / 5 < sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
        exact sqrt_lt_sqrt (by norm_num) (by nlinarith)
      rw [yangCriticalA2_eq]; exact div_pos (by linarith) (by linarith)
    have hsub : yangCriticalA2 - 1 / (45 * yangCriticalA2) - (-4 / 15) =
        (15 * yangCriticalA2 - 1) * (3 * yangCriticalA2 + 1) / (45 * yangCriticalA2) := by
      field_simp [hpos.ne']; ring
    have hneg : (15 * yangCriticalA2 - 1) * (3 * yangCriticalA2 + 1) /
        (45 * yangCriticalA2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  have ha1_gt : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
  have hc25 : (2 : ℝ) / 5 - 1 / (45 * (2 / 5)) = 31 / 90 := by norm_num
  refine ⟨yangSharp_lt_of_c_lt (by norm_num) ha2_gt (by linarith),
    yangSharp_lt_of_c_lt ha2_gt ha1_gt ?_⟩
  rw [yangCriticalA1_c]; linarith

/-- Bounds $2/5 < a_3 < a_2$ for `Real.yangCriticalA3`. -/
theorem yangCriticalA3_bounds : 2 / 5 < yangCriticalA3 ∧ yangCriticalA3 < yangCriticalA2 := by
  have ha3 : 1 / 15 < yangCriticalA3 := existsUnique_yangCriticalA3.choose_spec.1.1
  have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
  obtain ⟨hc3_lo, hc3_hi⟩ := yangSharp_a3_c_bounds
  obtain ⟨hc2_lo, _⟩ := yangSharp_a2_c_bounds
  have hc25 : (2 : ℝ) / 5 - 1 / (45 * (2 / 5)) = 31 / 90 := by norm_num
  exact ⟨yangSharp_lt_of_c_lt (by norm_num) ha3 (by linarith),
    yangSharp_lt_of_c_lt ha3 ha2 (by linarith)⟩

/-- Strict ordering chain $1/15 < 2/5 < a_3 < a_2 < a_1 < 4/5$. -/
theorem yangCriticalA_strict_chain :
    (1 : ℝ) / 15 < 2 / 5 ∧ 2 / 5 < yangCriticalA3 ∧ yangCriticalA3 < yangCriticalA2 ∧
      yangCriticalA2 < yangCriticalA1 ∧ yangCriticalA1 < 4 / 5 :=
  ⟨by norm_num, yangCriticalA3_bounds.1, yangCriticalA3_bounds.2,
    yangCriticalA2_bounds.2, yangCriticalA1_bounds.2⟩

/-- Boundary identity $\mathcal{L}_x(0, a_2) = \psi'(1)$. -/
@[simp]
theorem yangTrigammaApprox_zero_yangCriticalA2 :
    yangTrigammaApprox 0 yangCriticalA2 = polygamma 1 1 := by
  have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
  rw [yangSharp_trigamma_zero_eq ha2, yangSharp_a2_c, polygamma_one_one]
  obtain ⟨hpi_lo, _⟩ := yangSharp_pi_sq_bounds
  have hP : Real.pi ^ 2 - 9 ≠ 0 := by linarith
  field_simp [hP]; ring

/-! ### Private telescoping, shift-difference, and derivative helpers -/

private def yangSharpQ (T c : ℝ) : ℝ :=
  T ^ 4 + (2 * c - 2 / 3) * T ^ 3 + (c ^ 2 + 13 / 45) * T ^ 2 -
    (45 * c ^ 2 + 6 * c + 20) / 135 * T + (15 * c + 4) ^ 2 / 2025

private def yangSharpR (T c : ℝ) : ℝ :=
  let Q' := 4 * T ^ 3 + 3 * (2 * c - 2 / 3) * T ^ 2 + 2 * (c ^ 2 + 13 / 45) * T -
    (45 * c ^ 2 + 6 * c + 20) / 135
  15 * (21 * c - 16) * T ^ 2 * Q' + (15 * c + 4) ^ 2 * (yangSharpQ T c + T * Q')

private lemma yangSharpR_expand (T c : ℝ) :
    yangSharpR T c = 60 * (21 * c - 16) * T ^ 5 +
      5 * (603 * c ^ 2 - 294 * c + 112) * T ^ 4 +
      2 * (3645 * c ^ 3 - 180 * c ^ 2 - 15 * c - 272) / 3 * T ^ 3 +
      (30375 * c ^ 4 + 11475 * c ^ 3 + 13905 * c ^ 2 + 3060 * c + 2224) / 45 * T ^ 2 +
      (-2 * (15 * c + 4) ^ 2 * (45 * c ^ 2 + 6 * c + 20) / 135) * T +
      (15 * c + 4) ^ 4 / 2025 := by
  dsimp only [yangSharpR, yangSharpQ]; ring

private lemma yangSharpQ_eq_mul (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    let u0 := x ^ 2 + x + 1 / 3
    let u1 := (x + 1) ^ 2 + (x + 1) + 1 / 3
    let c := a - 1 / (45 * a)
    yangSharpQ ((x + 1) ^ 2) c = (u0 ^ 2 + c * u0 - 1 / 45) * (u1 ^ 2 + c * u1 - 1 / 45) := by
  dsimp only [yangSharpQ]; field_simp [ha]; ring

private lemma yangSharpQ_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    0 < yangSharpQ ((x + 1) ^ 2) (a - 1 / (45 * a)) := by
  rw [yangSharpQ_eq_mul x (by linarith : a ≠ 0)]
  exact mul_pos (yangSharp_denom_pos hx ha) (yangSharp_denom_pos (by linarith) ha)

private lemma yangSharp_delta1_eq_of_pos {x a : ℝ} (hx1 : 0 < x + 1) (ha : a ≠ 0)
    (hD0 : (x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45 ≠ 0)
    (hD1 : ((x + 1) ^ 2 + (x + 1) + 1 / 3) ^ 2 +
      (a - 1 / (45 * a)) * ((x + 1) ^ 2 + (x + 1) + 1 / 3) - 1 / 45 ≠ 0) :
    let c := a - 1 / (45 * a)
    let T := (x + 1) ^ 2
    (polygamma 1 (x + 1) - yangTrigammaApprox x a) -
        (polygamma 1 (x + 2) - yangTrigammaApprox (x + 1) a) =
      (15 * (21 * c - 16) * T + (15 * c + 4) ^ 2) / (2025 * T * yangSharpQ T c) := by
  have hk_ne : ∀ k : ℕ, x + 1 + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hshift := polygamma_add_one (by omega : 1 ≤ 1) hk_ne
  rw [show x + 1 + 1 = x + 2 by ring, pow_one, Nat.factorial_one] at hshift
  push_cast at hshift
  have hQ_eq := yangSharpQ_eq_mul x ha
  dsimp only at hQ_eq
  rw [yangTrigammaApprox_def, yangTrigammaApprox_def]
  rw [hshift]
  set c := a - 1 / (45 * a)
  set D0 := (x ^ 2 + x + 1 / 3) ^ 2 + c * (x ^ 2 + x + 1 / 3) - 1 / 45
  set D1 := ((x + 1) ^ 2 + (x + 1) + 1 / 3) ^ 2 + c * ((x + 1) ^ 2 + (x + 1) + 1 / 3) - 1 / 45
  have hlhs : polygamma 1 (x + 1) - (2 * x + 1) * (x ^ 2 + x + 1 / 3 + c) / (2 * D0) -
      (polygamma 1 (x + 1) + -1 * 1 / (x + 1) ^ 2 -
        (2 * (x + 1) + 1) * ((x + 1) ^ 2 + (x + 1) + 1 / 3 + c) / (2 * D1)) =
      ((2 * (x + 1) + 1) * ((x + 1) ^ 2 + (x + 1) + 1 / 3 + c) / (2 * D1) -
        (2 * x + 1) * (x ^ 2 + x + 1 / 3 + c) / (2 * D0)) + 1 / (x + 1) ^ 2 := by ring
  dsimp only
  rw [hlhs, hQ_eq, div_sub_div _ _ (mul_ne_zero two_ne_zero hD1) (mul_ne_zero two_ne_zero hD0),
    div_add_div _ _ (mul_ne_zero (mul_ne_zero two_ne_zero hD1) (mul_ne_zero two_ne_zero hD0))
      (pow_ne_zero 2 hx1.ne'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hD1)
      (mul_ne_zero two_ne_zero hD0)) (pow_ne_zero 2 hx1.ne'))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx1.ne')) (mul_ne_zero hD0 hD1))]
  ring

private lemma yangSharp_delta1_eq {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    let T := (x + 1) ^ 2
    (polygamma 1 (x + 1) - yangTrigammaApprox x a) -
        (polygamma 1 (x + 2) - yangTrigammaApprox (x + 1) a) =
      (15 * (21 * c - 16) * T + (15 * c + 4) ^ 2) / (2025 * T * yangSharpQ T c) :=
  yangSharp_delta1_eq_of_pos (by linarith) (by linarith) (yangSharp_denom_pos hx ha).ne'
    (yangSharp_denom_pos (by linarith) ha).ne'

private lemma yangSharp_hasDerivAt_polygamma_add_one (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ polygamma m (s + 1)) (polygamma (m + 1) (t + 1)) t := by
  have hd := (differentiableAt_polygamma m
    (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (t + 1) + (k : ℝ) ≠ 0))).hasDerivAt
  rw [← polygamma_succ] at hd
  have hcomp : HasDerivAt (fun s : ℝ ↦ polygamma m (s + 1)) (polygamma (m + 1) (t + 1) * 1) t :=
    hd.comp t ((hasDerivAt_id' t).add_const (1 : ℝ))
  rwa [mul_one] at hcomp

private lemma yangSharp_delta2_eq {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    let T := (x + 1) ^ 2
    (polygamma 2 (x + 1) - yangTetragammaApprox x a) -
        (polygamma 2 (x + 2) - yangTetragammaApprox (x + 1) a) =
      -(2 * (x + 1) * yangSharpR T c) / (2025 * T ^ 2 * yangSharpQ T c ^ 2) := by
  let c := a - 1 / (45 * a)
  let G₁ : ℝ → ℝ := fun t ↦ polygamma 1 (t + 1) - yangTrigammaApprox t a
  let Δ₁ : ℝ → ℝ := fun t ↦ G₁ t - G₁ (t + 1)
  have hd_G₁ (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt G₁ (polygamma 2 (t + 1) - yangTetragammaApprox t a) t :=
    (yangSharp_hasDerivAt_polygamma_add_one 1 ht).sub (hasDerivAt_yangTrigammaApprox ht ha)
  have hd_lhs : HasDerivAt Δ₁
      ((polygamma 2 (x + 1) - yangTetragammaApprox x a) -
        (polygamma 2 (x + 2) - yangTetragammaApprox (x + 1) a)) x := by
    have hd2 : HasDerivAt (fun t : ℝ ↦ G₁ (t + 1))
        (polygamma 2 (x + 2) - yangTetragammaApprox (x + 1) a) x := by
      have hc2 := (hd_G₁ (x + 1) (by linarith)).comp x ((hasDerivAt_id' x).add_const (1 : ℝ))
      exact hc2.congr_deriv (by simp [show x + 1 + 1 = x + 2 by ring])
    exact (hd_G₁ x hx).sub hd2
  let Rhs : ℝ → ℝ := fun t ↦
    let T := (t + 1) ^ 2
    (15 * (21 * c - 16) * T + (15 * c + 4) ^ 2) / (2025 * T * yangSharpQ T c)
  have hd_rhs : HasDerivAt Rhs
      (-(2 * (x + 1) * yangSharpR ((x + 1) ^ 2) c) /
        (2025 * ((x + 1) ^ 2) ^ 2 * yangSharpQ ((x + 1) ^ 2) c ^ 2)) x := by
    have hT : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2) (2 * (x + 1)) x :=
      (((hasDerivAt_id' x).add_const (1 : ℝ)).pow 2).congr_deriv (by ring)
    have hQ : HasDerivAt (fun t : ℝ ↦ yangSharpQ ((t + 1) ^ 2) c)
        ((4 * ((x + 1) ^ 2) ^ 3 + 3 * (2 * c - 2 / 3) * ((x + 1) ^ 2) ^ 2 +
          2 * (c ^ 2 + 13 / 45) * ((x + 1) ^ 2) - (45 * c ^ 2 + 6 * c + 20) / 135) *
          (2 * (x + 1))) x := by
      dsimp only [yangSharpQ]
      refine ((((hT.pow 4).add ((hT.pow 3).const_mul (2 * c - 2 / 3))).add
        ((hT.pow 2).const_mul (c ^ 2 + 13 / 45))).sub
        (hT.const_mul ((45 * c ^ 2 + 6 * c + 20) / 135))).add_const
        ((15 * c + 4) ^ 2 / 2025) |>.congr_deriv (by ring)
    have hQpos : 0 < yangSharpQ ((x + 1) ^ 2) c := yangSharpQ_pos hx ha
    have hx1 : 0 < x + 1 := by linarith
    have hden_ne : 2025 * ((x + 1) ^ 2 * yangSharpQ ((x + 1) ^ 2) c) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hx1.ne') hQpos.ne')
    have hquot := HasDerivAt.div
      ((hT.const_mul (15 * (21 * c - 16))).add_const ((15 * c + 4) ^ 2))
      ((hT.mul hQ).const_mul (2025 : ℝ)) hden_ne
    refine (hquot.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    · dsimp only [yangSharpR]
      simp only [Pi.mul_apply]
      rw [div_eq_div_iff (pow_ne_zero 2 hden_ne)
        (mul_ne_zero (mul_ne_zero (by norm_num : (2025 : ℝ) ≠ 0)
          (pow_ne_zero 2 (pow_ne_zero 2 hx1.ne'))) (pow_ne_zero 2 hQpos.ne'))]
      ring
    · change (15 * (21 * c - 16) * (t + 1) ^ 2 + (15 * c + 4) ^ 2) /
          (2025 * (t + 1) ^ 2 * yangSharpQ ((t + 1) ^ 2) c) =
        (15 * (21 * c - 16) * (t + 1) ^ 2 + (15 * c + 4) ^ 2) /
          (2025 * ((t + 1) ^ 2 * yangSharpQ ((t + 1) ^ 2) c))
      congr 1; rw [mul_assoc]
  have hD0_cont : Continuous (fun t : ℝ ↦
      (t ^ 2 + t + 1 / 3) ^ 2 + c * (t ^ 2 + t + 1 / 3) - 1 / 45) := by fun_prop
  have hD1_cont : Continuous (fun t : ℝ ↦
      ((t + 1) ^ 2 + (t + 1) + 1 / 3) ^ 2 + c * ((t + 1) ^ 2 + (t + 1) + 1 / 3) - 1 / 45) := by
    fun_prop
  have hev : Δ₁ =ᶠ[𝓝 x] Rhs := by
    filter_upwards [Ioi_mem_nhds (by linarith : -1 / 2 < x),
      (hD0_cont.isOpen_preimage _ isOpen_compl_singleton).mem_nhds (yangSharp_denom_pos hx ha).ne',
      (hD1_cont.isOpen_preimage _ isOpen_compl_singleton).mem_nhds
        (yangSharp_denom_pos (by linarith) ha).ne'] with t ht h0 h1
    dsimp only [Δ₁, G₁, Rhs]
    simpa only [show t + 1 + 1 = t + 2 by ring] using
      yangSharp_delta1_eq_of_pos (by linarith [mem_Ioi.mp ht]) (by linarith) h0 h1
  exact (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs

private lemma yangSharp_pos_of_step_pos {F : ℕ → ℝ}
    (hlim : Tendsto F atTop (𝓝 0)) (hstep : ∀ n : ℕ, 0 < F n - F (n + 1)) : 0 < F 0 := by
  have hsum (N : ℕ) : F 0 - F N = ∑ n ∈ Finset.range N, (F n - F (n + 1)) := by
    simpa using (Finset.sum_range_sub' F N).symm
  have hge (N : ℕ) (hN : 1 ≤ N) : F 0 - F 1 ≤ F 0 - F N := by
    rw [hsum N]; exact Finset.single_le_sum (fun n _ ↦ (hstep n).le) (Finset.mem_range.mpr hN)
  have hle : F 0 - F 1 ≤ F 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using tendsto_const_nhds.sub hlim)
      ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ hge N hN)
  linarith [hstep 0]

private lemma yangSharp_tendsto_inv_u (x : ℝ) :
    Tendsto (fun N : ℕ ↦ 1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  have hy : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' _ (by
    filter_upwards [hy.eventually_ge_atTop 0] with N hN; nlinarith) hy

private lemma yangSharp_tendsto_trigamma_nat (x : ℝ) {a : ℝ} (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ yangTrigammaApprox (x + N) a) atTop (𝓝 0) := by
  set c := a - 1 / (45 * a)
  have hy : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hinv_y : Tendsto (fun N : ℕ ↦ 1 / (x + (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hy
  have hinv_u := yangSharp_tendsto_inv_u x
  have hratio : Tendsto (fun N : ℕ ↦ (2 * (x + N) + 1) / ((x + N) ^ 2 + (x + N) + 1 / 3))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦ (2 * (1 / (x + N)) + (1 / (x + N)) ^ 2) /
        (1 + 1 / (x + N) + 1 / 3 * (1 / (x + N)) ^ 2)) atTop (𝓝 0) := by
      have h := ((hinv_y.const_mul 2).add (hinv_y.pow 2)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add hinv_y).add ((hinv_y.pow 2).const_mul (1 / 3)))
        (by norm_num)
      rw [show (2 * (0 : ℝ) + 0 ^ 2) / (1 + 0 + 1 / 3 * 0 ^ 2) = 0 by norm_num] at h
      exact h
    refine hlim.congr' ?_
    filter_upwards [hy.eventually_ge_atTop 1] with N hN
    have hy0 : x + (N : ℝ) ≠ 0 := by linarith
    have hu0 : (x + (N : ℝ)) ^ 2 + (x + N) + 1 / 3 ≠ 0 := by nlinarith
    field_simp [hy0, hu0]
  have hlim : Tendsto (fun N : ℕ ↦
      ((2 * (x + N) + 1) / ((x + N) ^ 2 + (x + N) + 1 / 3)) *
        (1 + c * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3))) /
        (2 * (1 + c * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) -
          1 / 45 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2))) atTop (𝓝 0) := by
    have h := (hratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv_u.const_mul c))).div
      (((((tendsto_const_nhds (x := (1 : ℝ))).add (hinv_u.const_mul c)).sub
        ((hinv_u.pow 2).const_mul (1 / 45)))).const_mul 2) (by norm_num)
    rw [show 0 * (1 + c * 0) / (2 * (1 + c * 0 - 1 / 45 * 0 ^ 2)) = (0 : ℝ) by ring] at h
    exact h
  refine hlim.congr' ?_
  filter_upwards [hy.eventually_ge_atTop 1] with N hN
  rw [yangTrigammaApprox_def]
  set u := (x + (N : ℝ)) ^ 2 + (x + N) + 1 / 3
  have hu0 : u ≠ 0 := by dsimp only [u]; nlinarith
  have hD0 : u ^ 2 + c * u - 1 / 45 ≠ 0 := (yangSharp_denom_pos (by linarith) ha).ne'
  have ha0 : a ≠ 0 := by linarith
  dsimp only [c] at hD0 ⊢
  field_simp [ha0, hu0, hD0]

private lemma yangSharp_tendsto_tetragamma_nat (x : ℝ) {a : ℝ} (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ yangTetragammaApprox (x + N) a) atTop (𝓝 0) := by
  set c := a - 1 / (45 * a)
  have hy : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hinv_u := yangSharp_tendsto_inv_u x
  let d : ℕ → ℝ := fun N ↦ 1 + c * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) -
    1 / 45 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2
  have hd : Tendsto d atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv_u.const_mul c)).sub
      ((hinv_u.pow 2).const_mul (1 / 45))
    rw [show 1 + c * 0 - 1 / 45 * 0 ^ 2 = (1 : ℝ) by ring] at h
    exact h
  have hnum : Tendsto (fun N : ℕ ↦
      2 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3) + c * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2) *
        d N - (4 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) -
          1 / 3 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2) *
        ((1 + c * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3))) ^ 2 +
          1 / 45 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2)) atTop (𝓝 0) := by
    have h1 := ((hinv_u.add ((hinv_u.pow 2).const_mul c)).const_mul 2).mul hd
    have h2 := ((hinv_u.const_mul 4).sub ((hinv_u.pow 2).const_mul (1 / 3))).mul
      ((((tendsto_const_nhds (x := (1 : ℝ))).add (hinv_u.const_mul c)).pow 2).add
        ((hinv_u.pow 2).const_mul (1 / 45)))
    have h := h1.sub h2
    rw [show 2 * (0 + c * 0 ^ 2) * 1 -
        (4 * 0 - 1 / 3 * 0 ^ 2) * ((1 + c * 0) ^ 2 + 1 / 45 * 0 ^ 2) = (0 : ℝ) by ring] at h
    exact h
  have hlim : Tendsto (fun N : ℕ ↦
      (2 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3) + c * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2) *
        d N - (4 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) -
          1 / 3 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2) *
        ((1 + c * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3))) ^ 2 +
          1 / 45 * (1 / ((x + N) ^ 2 + (x + N) + 1 / 3)) ^ 2)) / (2 * d N ^ 2)) atTop (𝓝 0) := by
    have hdiv := hnum.div ((hd.pow 2).const_mul 2) (by norm_num)
    simp only [zero_div] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [hy.eventually_ge_atTop 1] with N hN
  rw [yangTetragammaApprox_def]; dsimp only [d]
  set u := (x + (N : ℝ)) ^ 2 + (x + N) + 1 / 3
  have hu0 : u ≠ 0 := by dsimp only [u]; nlinarith
  have hD0 : u ^ 2 + c * u - 1 / 45 ≠ 0 := (yangSharp_denom_pos (by linarith) ha).ne'
  have ha0 : a ≠ 0 := by linarith
  dsimp only [c] at hD0 ⊢
  field_simp [ha0, hu0, hD0]

private lemma yangSharp_tendsto_G1_nat {x a : ℝ} (hx : 0 < x) (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ polygamma 1 (x + N + 1) - yangTrigammaApprox (x + N) a) atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ ↦ polygamma 1 (x + N + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (yangSharp_tendsto_trigamma_nat x (by norm_num))
      (fun N ↦ by simpa using (neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 < x + N + 1)).le)
      (fun N ↦ (polygamma_one_lt_yangTrigammaApprox_two_fifths
        (by linarith [Nat.cast_nonneg (α := ℝ) N])).le)
  simpa using hp.sub (yangSharp_tendsto_trigamma_nat x ha)

private lemma yangSharp_tendsto_G2_nat {x a : ℝ} (hx : 0 < x) (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ polygamma 2 (x + N + 1) - yangTetragammaApprox (x + N) a)
      atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ ↦ polygamma 2 (x + N + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (yangSharp_tendsto_tetragamma_nat x (by norm_num)) tendsto_const_nhds
      (fun N ↦ (yangTetragammaApprox_two_fifths_lt_polygamma_two
        (by linarith [Nat.cast_nonneg (α := ℝ) N])).le)
      (fun N ↦ by
        have hpos := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2)
          (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 < x + N + 1)
        linarith [show (-1 : ℝ) ^ (2 + 1) * polygamma 2 (x + N + 1) =
          -polygamma 2 (x + N + 1) by ring])
  simpa using hp.sub (yangSharp_tendsto_tetragamma_nat x ha)

private def yangSharpP (u c : ℝ) : ℝ :=
  675 * c ^ 3 * u - 225 * c ^ 3 + 2025 * c ^ 2 * u ^ 2 - 675 * c ^ 2 * u + 45 * c ^ 2 +
    2025 * c * u ^ 3 - 675 * c * u ^ 2 + 165 * c * u - 10 * c + 675 * u ^ 4 - 225 * u ^ 3 +
    180 * u ^ 2 - 15 * u + 1

private lemma yangSharpP_pos {u c : ℝ} (hu : 1 / 3 ≤ u) (hc : 19 / 50 ≤ c) :
    0 < yangSharpP u c := by
  set s := u - 1 / 3; set d := c - 19 / 50
  have hs : 0 ≤ s := sub_nonneg.mpr hu
  have hd : 0 ≤ d := sub_nonneg.mpr hc
  rw [show u = 1 / 3 + s by dsimp only [s]; ring, show c = 19 / 50 + d by dsimp only [d]; ring]
  dsimp only [yangSharpP]; ring_nf; positivity

private lemma yangSharp_hasDerivAt_tetragamma {t a : ℝ} (ht : 0 ≤ t) (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    let u := t ^ 2 + t + 1 / 3
    let D := u ^ 2 + c * u - 1 / 45
    HasDerivAt (fun s : ℝ ↦ yangTetragammaApprox s a)
      ((2 * t + 1) * (135 * yangSharpP u c / (45 * D) ^ 3)) t := by
  let c := a - 1 / (45 * a)
  let h : ℝ → ℝ := fun u ↦
    let D := u ^ 2 + c * u - 1 / 45
    (2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) / (2 * D ^ 2)
  set u := t ^ 2 + t + 1 / 3
  have hD : 0 < u ^ 2 + c * u - 1 / 45 := yangSharp_denom_pos ht ha
  have hD' : HasDerivAt (fun s : ℝ ↦ s ^ 2 + c * s - 1 / 45) (2 * u + c) u := by
    simpa using (((hasDerivAt_pow 2 u).add ((hasDerivAt_id' u).const_mul c)).sub_const (1 / 45))
  have huc : HasDerivAt (fun s : ℝ ↦ s + c) 1 u := (hasDerivAt_id' u).add_const c
  have h4u : HasDerivAt (fun s : ℝ ↦ 4 * s - 1 / 3) 4 u := by
    simpa using ((hasDerivAt_id' u).const_mul (4 : ℝ)).sub_const (1 / 3 : ℝ)
  have hnum := ((huc.const_mul 2).mul hD').sub (h4u.mul ((huc.pow 2).add_const (1 / 45)))
  have hden := (hD'.pow 2).const_mul 2
  have hdh : HasDerivAt h (135 * yangSharpP u c / (45 * (u ^ 2 + c * u - 1 / 45)) ^ 3) u := by
    refine (HasDerivAt.div hnum hden
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hD.ne'))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    dsimp only [yangSharpP]
    rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hD.ne')))
      (pow_ne_zero 3 (mul_ne_zero (by norm_num) hD.ne'))]
    clear_value u c
    ring
  have hu : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s + 1 / 3) (2 * t + 1) t := by
    simpa using ((hasDerivAt_pow 2 t).add (hasDerivAt_id' t)).add_const (1 / 3 : ℝ)
  have hcomp : HasDerivAt (h ∘ fun s : ℝ ↦ s ^ 2 + s + 1 / 3)
      ((135 * yangSharpP u c / (45 * (u ^ 2 + c * u - 1 / 45)) ^ 3) * (2 * t + 1)) t :=
    hdh.comp t hu
  exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma yangSharp_R_neg_on_a3_range {T c : ℝ} (hT : 51 / 50 ≤ T)
    (hc_lo : 380 / 1000 ≤ c) (hc_hi : c ≤ 383 / 1000) : yangSharpR T c < 0 := by
  have hmono : MonotoneOn (yangSharpR T) (Ici (380 / 1000)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (380 / 1000))
      (Continuous.continuousOn (by unfold yangSharpR yangSharpQ; fun_prop))
      (fun s _ ↦ (by unfold yangSharpR yangSharpQ; fun_prop :
        Differentiable ℝ (yangSharpR T)).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_)
    rw [interior_Ici] at hs
    have hQ : HasDerivAt (fun r : ℝ ↦ yangSharpQ T r)
        (2 * T ^ 3 + 2 * s * T ^ 2 - (90 * s + 6) / 135 * T + 30 * (15 * s + 4) / 2025) s := by
      unfold yangSharpQ
      have h3 := (((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const (2 / 3)).mul_const (T ^ 3)
      have h2 := ((hasDerivAt_pow 2 s).add_const (13 / 45 : ℝ)).mul_const (T ^ 2)
      have h1 := (((((hasDerivAt_pow 2 s).const_mul (45 : ℝ)).add
        ((hasDerivAt_id' s).const_mul (6 : ℝ))).add_const (20 : ℝ)).div_const (135 : ℝ)).mul_const T
      have h0 := ((((hasDerivAt_id' s).const_mul (15 : ℝ)).add_const (4 : ℝ)).pow 2).div_const 2025
      exact ((((hasDerivAt_const s (T ^ 4)).add h3).add h2).sub h1).add h0 |>.congr_deriv (by ring)
    have hQp : HasDerivAt (fun r : ℝ ↦ 4 * T ^ 3 + 3 * (2 * r - 2 / 3) * T ^ 2 +
        2 * (r ^ 2 + 13 / 45) * T - (45 * r ^ 2 + 6 * r + 20) / 135)
        (6 * T ^ 2 + 4 * s * T - (90 * s + 6) / 135) s := by
      have h2 := ((((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const (2 / 3)).const_mul
        (3 : ℝ)).mul_const (T ^ 2)
      have h1 := (((hasDerivAt_pow 2 s).add_const (13 / 45 : ℝ)).const_mul (2 : ℝ)).mul_const T
      have h0 := ((((hasDerivAt_pow 2 s).const_mul (45 : ℝ)).add
        ((hasDerivAt_id' s).const_mul (6 : ℝ))).add_const (20 : ℝ)).div_const (135 : ℝ)
      exact (((hasDerivAt_const s (4 * T ^ 3)).add h2).add h1).sub h0 |>.congr_deriv (by ring)
    have h1 := ((((hasDerivAt_id' s).const_mul (21 : ℝ)).sub_const (16 : ℝ)).const_mul
      (15 : ℝ)).mul_const (T ^ 2)
    have h2 := (((hasDerivAt_id' s).const_mul (15 : ℝ)).add_const (4 : ℝ)).pow 2
    have hd : HasDerivAt (yangSharpR T) _ s := (h1.mul hQp).add (h2.mul (hQ.add (hQp.const_mul T)))
    rw [hd.deriv]
    simp only [Pi.pow_apply]
    set w := T - 51 / 50; set d := s - 380 / 1000
    have hw : 0 ≤ w := sub_nonneg.mpr hT
    have hd_nn : 0 ≤ d := sub_nonneg.mpr hs.le
    dsimp only [yangSharpQ]
    rw [show T = 51 / 50 + w by dsimp only [w]; ring,
      show s = 380 / 1000 + d by dsimp only [d]; ring]
    ring_nf; positivity
  have hle : yangSharpR T c ≤ yangSharpR T (383 / 1000) := hmono hc_lo (by norm_num) hc_hi
  have htop : yangSharpR T (383 / 1000) < 0 := by
    set w := T - 51 / 50
    have hw : 0 ≤ w := sub_nonneg.mpr hT
    rw [show T = 51 / 50 + w by dsimp only [w]; ring]
    have hneg : 0 < -yangSharpR (51 / 50 + w) (383 / 1000) := by
      dsimp only [yangSharpR, yangSharpQ]; ring_nf; positivity
    linarith
  exact lt_of_le_of_lt hle htop

/-! ### Section 2: Sharp polygamma inequalities and comparison chains -/

/-- Sharp trigamma lower bound $\mathcal{L}_x(x, a_1) < \psi'(x + 1)$ for all $x > 0$. -/
theorem yangTrigammaApprox_a1_lt_polygamma_one {x : ℝ} (hx : 0 < x) :
    yangTrigammaApprox x yangCriticalA1 < polygamma 1 (x + 1) := by
  have ha1 : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
  have hpos := yangSharp_pos_of_step_pos (yangSharp_tendsto_G1_nat hx ha1) fun n ↦ by
    have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := yangSharp_delta1_eq hxn ha1
    dsimp only at hd
    rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
      show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring, hd, yangCriticalA1_c]
    have hQ := yangSharpQ_pos hxn ha1
    rw [yangCriticalA1_c] at hQ
    have hT : 0 < (x + (n : ℝ) + 1) ^ 2 := by positivity
    positivity
  simpa using hpos

/-- Sharp trigamma upper bound $\psi'(x + 1) < \mathcal{L}_x(x, a_2)$ for all $x > 0$. -/
theorem polygamma_one_lt_yangTrigammaApprox_a2 {x : ℝ} (hx : 0 < x) :
    polygamma 1 (x + 1) < yangTrigammaApprox x yangCriticalA2 := by
  have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
  obtain ⟨hc2_lo, hc2_hi⟩ := yangSharp_a2_c_bounds
  by_cases hx_ge : 1 / 200 ≤ x
  · have hpos := yangSharp_pos_of_step_pos
      (by simpa using (yangSharp_tendsto_G1_nat hx ha2).neg) fun n ↦ by
      have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd := yangSharp_delta1_eq hxn ha2
      dsimp only at hd
      rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
        show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring]
      have hstep : (x + (n : ℝ)).yangTrigammaApprox yangCriticalA2 - polygamma 1 (x + n + 1) -
          ((x + n + 1).yangTrigammaApprox yangCriticalA2 - polygamma 1 (x + n + 2)) =
          -((polygamma 1 (x + n + 1) - (x + n).yangTrigammaApprox yangCriticalA2) -
            (polygamma 1 (x + n + 2) - (x + n + 1).yangTrigammaApprox yangCriticalA2)) := by ring
      rw [hstep, hd]
      have hQ := yangSharpQ_pos hxn ha2
      set T := (x + (n : ℝ) + 1) ^ 2
      set c := yangCriticalA2 - 1 / (45 * yangCriticalA2)
      have hT : (201 / 200 : ℝ) ^ 2 ≤ T := by
        dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hnum_neg : 15 * (21 * c - 16) * T + (15 * c + 4) ^ 2 < 0 := by nlinarith
      linarith [div_neg_of_neg_of_pos hnum_neg (by positivity : 0 < 2025 * T * yangSharpQ T c)]
    simp only [Nat.cast_zero, add_zero] at hpos; linarith
  · push Not at hx_ge
    let G₁ : ℝ → ℝ := fun t ↦ polygamma 1 (t + 1) - yangTrigammaApprox t yangCriticalA2
    let G₁' : ℝ → ℝ := fun t ↦ polygamma 2 (t + 1) - yangTetragammaApprox t yangCriticalA2
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G₁ (G₁' t) t := fun t ht ↦
      (yangSharp_hasDerivAt_polygamma_add_one 1 ht).sub (hasDerivAt_yangTrigammaApprox ht ha2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G₁ G₁' hx
      (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt) (fun t ht ↦ hderiv t ht.1.le)
    have hpoly2_lt : polygamma 2 (ξ + 1) < -234 / 100 := by
      obtain ⟨η, hη, hslope3⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ polygamma 2 (s + 1))
        (fun s : ℝ ↦ polygamma 3 (s + 1)) hξ.1
        (fun s hs ↦ (yangSharp_hasDerivAt_polygamma_add_one 2 hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ yangSharp_hasDerivAt_polygamma_add_one 2 hs.1.le)
      have hη1 : 0 < η + 1 := by linarith [hη.1]
      have h3_le : polygamma 3 (η + 1) ≤ 12 := by
        have hs := hasSum_polygamma_of_pos (by omega : 1 ≤ 3) hη1
        have hs' : HasSum (fun k : ℕ ↦ 6 / (η + 1 + k) ^ 4) (polygamma 3 (η + 1)) := by
          refine hs.congr_fun fun k ↦ ?_
          rw [show (3 : ℕ).factorial = 6 by decide]; push_cast; ring
        have htel : HasSum (fun k : ℕ ↦ 6 / ((k : ℝ) + 1) - 6 / (((k + 1 : ℕ) : ℝ) + 1)) 6 := by
          simpa using yangSharp_hasSum_tel (f := fun k : ℕ ↦ 6 / ((k : ℝ) + 1)) (fun k ↦ by
            gcongr; linarith)
            (tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
        have htail_le := hasSum_le (fun k ↦ by
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have h1 : 0 < η + 1 + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          have heq : 6 / ((k : ℝ) + 1) - 6 / (((k + 1 : ℕ) : ℝ) + 1) =
              6 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            rw [div_sub_div _ _ (by positivity) (by positivity),
              div_eq_div_iff (by positivity) (by positivity)]
            push_cast; ring
          rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : ((k : ℝ) + 2) ^ 4 ≤ (η + 1 + ((k + 1 : ℕ) : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by push_cast; linarith [hη.1]) 4
          nlinarith [sq_nonneg ((k : ℝ) + 2), sq_nonneg ((k : ℝ) ^ 2)])
          ((hasSum_nat_add_iff' 1).mpr hs') htel
        simp only [Finset.sum_range_one, Nat.cast_zero, add_zero] at htail_le
        have h0 : 6 / (η + 1) ^ 4 ≤ 6 := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ (η + 1) ^ 4 := one_le_pow₀ (by linarith [hη.1])
          linarith
        linarith
      have hdiff_eq : polygamma 2 (ξ + 1) - polygamma 2 1 = polygamma 3 (η + 1) * ξ := by
        simpa using (div_eq_iff (sub_ne_zero.mpr hξ.1.ne')).mp hslope3.symm
      have h3_nn : 0 ≤ polygamma 3 (η + 1) := by
        have hp3 := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 3) hη1
        linarith [show (-1 : ℝ) ^ (3 + 1) * polygamma 3 (η + 1) = polygamma 3 (η + 1) by ring]
      have hξ_lt : ξ < 1 / 200 := hξ.2.trans hx_ge
      nlinarith [yangSharp_polygamma_two_one_bounds.2, hξ.1]
    have hyang_gt : -234 / 100 < yangTetragammaApprox ξ yangCriticalA2 := by
      have h0 : -234 / 100 < yangTetragammaApprox 0 yangCriticalA2 := by
        rw [yangSharp_tetragamma_zero_eq ha2]
        set c := yangCriticalA2 - 1 / (45 * yangCriticalA2)
        have hden : 0 < 2 * (15 * c + 4) ^ 2 := by positivity
        rw [div_lt_div_iff₀ (by norm_num) hden]; nlinarith
      have hmono : MonotoneOn (fun t : ℝ ↦ yangTetragammaApprox t yangCriticalA2) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht ↦ (yangSharp_hasDerivAt_tetragamma ht ha2).continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            rw [interior_Ici] at ht
            have hd := yangSharp_hasDerivAt_tetragamma ht.le ha2
            exact hd.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [interior_Ici] at ht
            rw [(yangSharp_hasDerivAt_tetragamma ht.le ha2).deriv]
            have hD := yangSharp_denom_pos ht.le ha2
            have hP := yangSharpP_pos (by nlinarith [ht.le] : 1 / 3 ≤ t ^ 2 + t + 1 / 3)
              (by linarith : 19 / 50 ≤ yangCriticalA2 - 1 / (45 * yangCriticalA2))
            have h2t : 0 ≤ 2 * t + 1 := by linarith [ht.le]
            positivity)
      exact lt_of_lt_of_le h0 (hmono le_rfl hξ.1.le hξ.1.le)
    have hdiff_eq : G₁ x - G₁ 0 = G₁' ξ * x := by
      simpa using (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp hslope.symm
    have hG₁_0 : G₁ 0 = 0 := by
      dsimp only [G₁]; rw [zero_add, yangTrigammaApprox_zero_yangCriticalA2, sub_self]
    have hmul : G₁' ξ * x < 0 := mul_neg_of_neg_of_pos (by dsimp only [G₁']; linarith) hx
    dsimp only [G₁] at hdiff_eq hG₁_0; linarith

/-- Sharp tetragamma lower bound $\mathcal{L}_{xx}(x, a_3) < \psi''(x + 1)$ for all $x > 0$. -/
theorem yangTetragammaApprox_a3_lt_polygamma_two {x : ℝ} (hx : 0 < x) :
    yangTetragammaApprox x yangCriticalA3 < polygamma 2 (x + 1) := by
  have ha3 : 1 / 15 < yangCriticalA3 := existsUnique_yangCriticalA3.choose_spec.1.1
  obtain ⟨hc3_lo, hc3_hi⟩ := yangSharp_a3_c_bounds
  by_cases hx_ge : 1 / 100 ≤ x
  · have hpos := yangSharp_pos_of_step_pos (yangSharp_tendsto_G2_nat hx ha3) fun n ↦ by
      have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd := yangSharp_delta2_eq hxn ha3
      dsimp only at hd
      rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
        show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring, hd]
      have hQ := yangSharpQ_pos hxn ha3
      have hT : 51 / 50 ≤ (x + (n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hR := yangSharp_R_neg_on_a3_range hT hc3_lo.le hc3_hi.le
      have hx1 : 0 < x + (n : ℝ) + 1 := by linarith
      exact div_pos (by nlinarith) (by positivity)
    simp only [Nat.cast_zero, add_zero] at hpos; linarith
  · push Not at hx_ge
    let c := yangCriticalA3 - 1 / (45 * yangCriticalA3)
    let G₂ : ℝ → ℝ := fun t ↦ polygamma 2 (t + 1) - yangTetragammaApprox t yangCriticalA3
    let L₃ : ℝ → ℝ := fun t ↦
      let u := t ^ 2 + t + 1 / 3
      (2 * t + 1) * (135 * yangSharpP u c / (45 * (u ^ 2 + c * u - 1 / 45)) ^ 3)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G₂ (polygamma 3 (t + 1) - L₃ t) t := fun t ht ↦
      (yangSharp_hasDerivAt_polygamma_add_one 2 ht).sub (yangSharp_hasDerivAt_tetragamma ht ha3)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G₂ (fun t ↦ polygamma 3 (t + 1) - L₃ t) hx
      (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt) (fun t ht ↦ hderiv t ht.1.le)
    have hξ_lt : ξ < 1 / 100 := hξ.2.trans hx_ge
    have hξ1 : 0 < ξ + 1 := by linarith [hξ.1]
    have hp3_gt : (6 : ℝ) < polygamma 3 (ξ + 1) := by
      have hs := hasSum_polygamma_of_pos (by omega : 1 ≤ 3) hξ1
      have hs' : HasSum (fun k : ℕ ↦ 6 / (ξ + 1 + k) ^ 4) (polygamma 3 (ξ + 1)) := by
        refine hs.congr_fun fun k ↦ ?_
        rw [show (3 : ℕ).factorial = 6 by decide]; push_cast; ring
      have hle2 := sum_le_hasSum (Finset.range 2) (fun k _ ↦ by positivity) hs'
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        add_zero, zero_add] at hle2
      have h0 : 6 / (101 / 100 : ℝ) ^ 4 ≤ 6 / (ξ + 1) ^ 4 := by gcongr; linarith
      have h1 : 6 / (201 / 100 : ℝ) ^ 4 ≤ 6 / (ξ + 1 + 1) ^ 4 := by gcongr; linarith
      have hnum : (6 : ℝ) < 6 / (101 / 100 : ℝ) ^ 4 + 6 / (201 / 100 : ℝ) ^ 4 := by norm_num
      linarith
    have hL3_lt : L₃ ξ < 6 := by
      dsimp only [L₃]
      set u := ξ ^ 2 + ξ + 1 / 3
      set D := u ^ 2 + c * u - 1 / 45
      have hD : 0 < D := yangSharp_denom_pos hξ.1.le ha3
      have hP : 0 < yangSharpP u c :=
        yangSharpP_pos (by dsimp only [u]; nlinarith [hξ.1]) (by linarith)
      have hstep1 : (2 * ξ + 1) * (135 * yangSharpP u c / (45 * D) ^ 3) ≤
          (51 / 50) * (135 * yangSharpP u c / (45 * D) ^ 3) := by
        have hfrac : 0 ≤ 135 * yangSharpP u c / (45 * D) ^ 3 := by positivity
        nlinarith
      have hstep2 : (51 / 50) * (135 * yangSharpP u c / (45 * D) ^ 3) < 6 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        set s := ξ ^ 2 + ξ; set d := c - 19 / 50
        have hs : 0 ≤ s := by dsimp only [s]; nlinarith [hξ.1]
        have hd : 0 ≤ d := by dsimp only [d]; linarith
        have hdiff : 0 < 6 * (45 * D) ^ 3 - 51 / 50 * (135 * yangSharpP u c) := by
          dsimp only [D, yangSharpP]
          rw [show u = 1 / 3 + s by dsimp only [u, s]; ring,
            show c = 19 / 50 + d by dsimp only [d]; ring]
          ring_nf; positivity
        linarith
      exact lt_of_le_of_lt hstep1 hstep2
    have hdiff_eq : G₂ x - G₂ 0 = (polygamma 3 (ξ + 1) - L₃ ξ) * x := by
      simpa using (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp hslope.symm
    have hG₂_0 : G₂ 0 = 0 := by
      dsimp only [G₂]; rw [zero_add, yangTetragammaApprox_zero_yangCriticalA3, sub_self]
    have hmul : 0 < (polygamma 3 (ξ + 1) - L₃ ξ) * x := mul_pos (by linarith) hx
    dsimp only [G₂] at hdiff_eq hG₂_0; linarith

/-- Sharp tetragamma upper bound $\psi''(x + 1) < \mathcal{L}_{xx}(x, a_1)$ for all $x > 0$. -/
theorem polygamma_two_lt_yangTetragammaApprox_a1 {x : ℝ} (hx : 0 < x) :
    polygamma 2 (x + 1) < yangTetragammaApprox x yangCriticalA1 := by
  have ha1 : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
  have hpos := yangSharp_pos_of_step_pos
    (by simpa using (yangSharp_tendsto_G2_nat hx ha1).neg) fun n ↦ by
    have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := yangSharp_delta2_eq hxn ha1
    dsimp only at hd
    rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
      show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring]
    have hstep : (x + (n : ℝ)).yangTetragammaApprox yangCriticalA1 - polygamma 2 (x + n + 1) -
        ((x + n + 1).yangTetragammaApprox yangCriticalA1 - polygamma 2 (x + n + 2)) =
        -((polygamma 2 (x + n + 1) - (x + n).yangTetragammaApprox yangCriticalA1) -
          (polygamma 2 (x + n + 2) - (x + n + 1).yangTetragammaApprox yangCriticalA1)) := by ring
    rw [hstep, hd, yangCriticalA1_c]
    have hQ := yangSharpQ_pos hxn ha1
    rw [yangCriticalA1_c] at hQ
    set T := (x + (n : ℝ) + 1) ^ 2
    set w := T - 1
    have hw : 0 ≤ w := by dsimp only [w, T]; nlinarith
    have hR : 0 < yangSharpR T (16 / 21) := by
      rw [show T = 1 + w by dsimp only [w]; ring]
      dsimp only [yangSharpR, yangSharpQ]; ring_nf; positivity
    have hx1 : 0 < x + (n : ℝ) + 1 := by linarith
    have hneg_div : -(2 * (x + (n : ℝ) + 1) * yangSharpR T (16 / 21)) /
        (2025 * T ^ 2 * yangSharpQ T (16 / 21) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    linarith
  simp only [Nat.cast_zero, add_zero] at hpos; linarith

/-- Full strict trigamma comparison chain on $(0, \infty)$:
$\mathcal{L}_x(x, 4/5) < \mathcal{L}_x(x, a_1) < \psi'(x + 1) < \mathcal{L}_x(x, a_2)
  < \mathcal{L}_x(x, 2/5)$. -/
theorem yangTrigammaApprox_chain {x : ℝ} (hx : 0 < x) :
    yangTrigammaApprox x (4 / 5) < yangTrigammaApprox x yangCriticalA1 ∧
      yangTrigammaApprox x yangCriticalA1 < polygamma 1 (x + 1) ∧
      polygamma 1 (x + 1) < yangTrigammaApprox x yangCriticalA2 ∧
      yangTrigammaApprox x yangCriticalA2 < yangTrigammaApprox x (2 / 5) := by
  have hanti := strictAntiOn_yangTrigammaApprox hx.le
  have ha1_mem : yangCriticalA1 ∈ Ioi (1 / 15) := by
    rw [mem_Ioi]; linarith [yangCriticalA1_bounds.1]
  have ha2_mem : yangCriticalA2 ∈ Ioi (1 / 15) := by
    rw [mem_Ioi]; linarith [yangCriticalA2_bounds.1]
  exact ⟨hanti ha1_mem (by norm_num) yangCriticalA1_bounds.2,
    yangTrigammaApprox_a1_lt_polygamma_one hx,
    polygamma_one_lt_yangTrigammaApprox_a2 hx,
    hanti (by norm_num) ha2_mem yangCriticalA2_bounds.1⟩

/-- Full strict tetragamma comparison chain on $(0, \infty)$:
$\mathcal{L}_{xx}(x, 2/5) < \mathcal{L}_{xx}(x, a_3) < \psi''(x + 1) < \mathcal{L}_{xx}(x, a_1)
  < \mathcal{L}_{xx}(x, 4/5)$. -/
theorem yangTetragammaApprox_chain {x : ℝ} (hx : 0 < x) :
    yangTetragammaApprox x (2 / 5) < yangTetragammaApprox x yangCriticalA3 ∧
      yangTetragammaApprox x yangCriticalA3 < polygamma 2 (x + 1) ∧
      polygamma 2 (x + 1) < yangTetragammaApprox x yangCriticalA1 ∧
      yangTetragammaApprox x yangCriticalA1 < yangTetragammaApprox x (4 / 5) := by
  have hmono := strictMonoOn_yangTetragammaApprox hx.le
  have ha1_mem : yangCriticalA1 ∈ Ioi (1 / 15) := by
    rw [mem_Ioi]; linarith [yangCriticalA1_bounds.1]
  have ha3_mem : yangCriticalA3 ∈ Ioi (1 / 15) := existsUnique_yangCriticalA3.choose_spec.1.1
  exact ⟨hmono (by norm_num) ha3_mem yangCriticalA3_bounds.1,
    yangTetragammaApprox_a3_lt_polygamma_two hx,
    polygamma_two_lt_yangTetragammaApprox_a1 hx,
    hmono ha1_mem (by norm_num) yangCriticalA1_bounds.2⟩

/-! ### Section 3: Best-possible constant characterizations on $(1/15, \infty)$ -/

private lemma exists_polygamma_one_lt_yangTrigammaApprox_of_lt_a1 {a : ℝ}
    (ha : 1 / 15 < a) (hlt : a < yangCriticalA1) :
    ∃ x > 0, polygamma 1 (x + 1) < yangTrigammaApprox x a := by
  set c := a - 1 / (45 * a)
  have hc_lt : c < 16 / 21 := by rw [← yangCriticalA1_c]; exact yangSharp_c_strictMono ha hlt
  have hlead : 0 < 15 * (16 - 21 * c) := by linarith
  set M := (15 * c + 4) ^ 2 / (15 * (16 - 21 * c))
  have hM : 0 ≤ M := by positivity
  refine ⟨M + 1, by linarith, ?_⟩
  have hpos := yangSharp_pos_of_step_pos
    (by simpa using (yangSharp_tendsto_G1_nat (by linarith : 0 < M + 1) ha).neg) fun n ↦ by
    have hxn : 0 ≤ M + 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := yangSharp_delta1_eq hxn ha
    dsimp only at hd
    rw [show M + 1 + ((n + 1 : ℕ) : ℝ) + 1 = M + 1 + n + 2 by push_cast; ring,
      show M + 1 + ((n + 1 : ℕ) : ℝ) = M + 1 + n + 1 by push_cast; ring]
    have hstep : (M + 1 + (n : ℝ)).yangTrigammaApprox a - polygamma 1 (M + 1 + n + 1) -
        ((M + 1 + n + 1).yangTrigammaApprox a - polygamma 1 (M + 1 + n + 2)) =
        -((polygamma 1 (M + 1 + n + 1) - (M + 1 + n).yangTrigammaApprox a) -
          (polygamma 1 (M + 1 + n + 2) - (M + 1 + n + 1).yangTrigammaApprox a)) := by ring
    rw [hstep, hd]
    have hQ := yangSharpQ_pos hxn ha
    set T := (M + 1 + (n : ℝ) + 1) ^ 2
    have hT_gt : M < T := by dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := mul_lt_mul_of_pos_right hT_gt hlead
    rw [show M * (15 * (16 - 21 * c)) = (15 * c + 4) ^ 2 from div_mul_cancel₀ _ hlead.ne'] at h1
    have hnum_neg : 15 * (21 * c - 16) * T + (15 * c + 4) ^ 2 < 0 := by linarith
    have hT_pos : 0 < T := by positivity
    linarith [div_neg_of_neg_of_pos hnum_neg (by positivity : 0 < 2025 * T * yangSharpQ T c)]
  simp only [Nat.cast_zero, add_zero] at hpos; linarith

private lemma yangSharpR_neg_of_large {c : ℝ} (hc_lt : c < 16 / 21) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, yangSharpR T c < 0 := by
  have hlead : 0 < 60 * (16 - 21 * c) := by linarith
  let A4 := 5 * (603 * c ^ 2 - 294 * c + 112)
  let A3 := 2 * (3645 * c ^ 3 - 180 * c ^ 2 - 15 * c - 272) / 3
  let A2 := (30375 * c ^ 4 + 11475 * c ^ 3 + 13905 * c ^ 2 + 3060 * c + 2224) / 45
  let A1 := -2 * (15 * c + 4) ^ 2 * (45 * c ^ 2 + 6 * c + 20) / 135
  let A0 := (15 * c + 4) ^ 4 / 2025
  let B := |A4| + |A3| + |A2| + |A1| + |A0|
  have hB : 0 ≤ B := by positivity
  refine ⟨B / (60 * (16 - 21 * c)) + 1, by linarith [div_nonneg hB hlead.le], fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (by linarith [div_nonneg hB hlead.le]) hT
  have hR_eq : yangSharpR T c =
      60 * (21 * c - 16) * T ^ 5 + A4 * T ^ 4 + A3 * T ^ 3 + A2 * T ^ 2 + A1 * T + A0 :=
    yangSharpR_expand T c
  have hB_eq : B = |A4| + |A3| + |A2| + |A1| + |A0| := rfl
  have hBT : B < 60 * (16 - 21 * c) * T := by
    have hlt' : B / (60 * (16 - 21 * c)) < T := by linarith
    have h := mul_lt_mul_of_pos_right hlt' hlead
    rwa [div_mul_cancel₀ _ hlead.ne', mul_comm] at h
  clear_value A4 A3 A2 A1 A0 B
  have h0 : A0 ≤ |A0| * T ^ 4 := by
    calc A0 ≤ |A0| * 1 := by rw [mul_one]; exact le_abs_self A0
      _ ≤ |A0| * T ^ 4 := by gcongr; exact one_le_pow₀ hT1
  have h1 : A1 * T ≤ |A1| * T ^ 4 := by
    calc A1 * T ≤ |A1| * T := by gcongr; exact le_abs_self A1
      _ ≤ |A1| * T ^ 4 := by gcongr; simpa using pow_le_pow_right₀ hT1 (by norm_num : 1 ≤ 4)
  have h2 : A2 * T ^ 2 ≤ |A2| * T ^ 4 := by
    calc A2 * T ^ 2 ≤ |A2| * T ^ 2 := by gcongr; exact le_abs_self A2
      _ ≤ |A2| * T ^ 4 := by gcongr; norm_num
  have h3 : A3 * T ^ 3 ≤ |A3| * T ^ 4 := by
    calc A3 * T ^ 3 ≤ |A3| * T ^ 3 := by gcongr; exact le_abs_self A3
      _ ≤ |A3| * T ^ 4 := by gcongr; norm_num
  have h4 : A4 * T ^ 4 ≤ |A4| * T ^ 4 := by gcongr; exact le_abs_self A4
  have hsum : A4 * T ^ 4 + A3 * T ^ 3 + A2 * T ^ 2 + A1 * T + A0 ≤ B * T ^ 4 := by
    rw [hB_eq, add_mul, add_mul, add_mul, add_mul]; linarith
  have hneg : T ^ 4 * (B - 60 * (16 - 21 * c) * T) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hfac : 60 * (21 * c - 16) * T ^ 5 + B * T ^ 4 =
      T ^ 4 * (B - 60 * (16 - 21 * c) * T) := by ring
  linarith

private lemma exists_yangTetragammaApprox_lt_polygamma_two_of_lt_a1 {a : ℝ}
    (ha : 1 / 15 < a) (hlt : a < yangCriticalA1) :
    ∃ x > 0, yangTetragammaApprox x a < polygamma 2 (x + 1) := by
  have hc_lt : a - 1 / (45 * a) < 16 / 21 := by
    rw [← yangCriticalA1_c]; exact yangSharp_c_strictMono ha hlt
  obtain ⟨T₀, hT₀, hR_neg⟩ := yangSharpR_neg_of_large hc_lt
  have hx : 0 < T₀ := by linarith
  refine ⟨T₀, hx, ?_⟩
  have hpos := yangSharp_pos_of_step_pos (yangSharp_tendsto_G2_nat hx ha) fun n ↦ by
    have hxn : 0 ≤ T₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := yangSharp_delta2_eq hxn ha
    dsimp only at hd
    rw [show T₀ + ((n + 1 : ℕ) : ℝ) + 1 = T₀ + n + 2 by push_cast; ring,
      show T₀ + ((n + 1 : ℕ) : ℝ) = T₀ + n + 1 by push_cast; ring, hd]
    have hQ := yangSharpQ_pos hxn ha
    have hT_ge : T₀ ≤ (T₀ + (n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hR := hR_neg ((T₀ + (n : ℝ) + 1) ^ 2) hT_ge
    have hx1 : 0 < T₀ + (n : ℝ) + 1 := by linarith
    exact div_pos (by nlinarith) (by positivity)
  simp only [Nat.cast_zero, add_zero] at hpos; linarith

private lemma exists_pos_of_continuousAt_zero_pos {f : ℝ → ℝ}
    (hf0 : 0 < f 0) (hcont : ContinuousAt f 0) : ∃ x > 0, 0 < f x := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := hcont.eventually (Ioi_mem_nhds hf0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε / 2, by linarith, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith

private lemma exists_yangTrigammaApprox_lt_polygamma_one_of_a2_lt {a : ℝ}
    (ha2_lt : yangCriticalA2 < a) :
    ∃ x > 0, yangTrigammaApprox x a < polygamma 1 (x + 1) := by
  have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
  have ha : 1 / 15 < a := ha2.trans ha2_lt
  obtain ⟨x, hx, hpos⟩ := exists_pos_of_continuousAt_zero_pos
    (f := fun t ↦ polygamma 1 (t + 1) - yangTrigammaApprox t a)
    (by rw [zero_add, ← yangTrigammaApprox_zero_yangCriticalA2]
        exact sub_pos.mpr (strictAntiOn_yangTrigammaApprox le_rfl ha2 ha ha2_lt))
    ((yangSharp_hasDerivAt_polygamma_add_one 1 le_rfl).sub
      (hasDerivAt_yangTrigammaApprox le_rfl ha)).continuousAt
  exact ⟨x, hx, sub_pos.mp hpos⟩

private lemma exists_polygamma_two_lt_yangTetragammaApprox_of_a3_lt {a : ℝ}
    (ha3_lt : yangCriticalA3 < a) :
    ∃ x > 0, polygamma 2 (x + 1) < yangTetragammaApprox x a := by
  have ha3 : 1 / 15 < yangCriticalA3 := existsUnique_yangCriticalA3.choose_spec.1.1
  have ha : 1 / 15 < a := ha3.trans ha3_lt
  obtain ⟨x, hx, hpos⟩ := exists_pos_of_continuousAt_zero_pos
    (f := fun t ↦ yangTetragammaApprox t a - polygamma 2 (t + 1))
    (by rw [zero_add, ← yangTetragammaApprox_zero_yangCriticalA3]
        exact sub_pos.mpr (strictMonoOn_yangTetragammaApprox le_rfl ha3 ha ha3_lt))
    ((yangSharp_hasDerivAt_tetragamma le_rfl ha).sub
      (yangSharp_hasDerivAt_polygamma_add_one 2 le_rfl)).continuousAt
  exact ⟨x, hx, sub_pos.mp hpos⟩

/-- Best-possible characterization for strict trigamma lower bounds on $(0, \infty)$:
$\mathcal{L}_x(x, a) < \psi'(x + 1)$ for all $x > 0$ if and only if $a_1 \le a$. -/
theorem forall_yangTrigammaApprox_lt_polygamma_one_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, yangTrigammaApprox x a < polygamma 1 (x + 1)) ↔ yangCriticalA1 ≤ a := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨x, hx, hbad⟩ := exists_polygamma_one_lt_yangTrigammaApprox_of_lt_a1 ha hlt
    linarith [h x hx]
  · have ha1 : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
    exact lt_of_le_of_lt ((strictAntiOn_yangTrigammaApprox hx.le).antitoneOn ha1 ha hle)
      (yangTrigammaApprox_a1_lt_polygamma_one hx)

/-- Best-possible characterization for non-strict trigamma lower bounds on $(0, \infty)$:
$\mathcal{L}_x(x, a) \le \psi'(x + 1)$ for all $x > 0$ if and only if $a_1 \le a$. -/
theorem forall_yangTrigammaApprox_le_polygamma_one_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, yangTrigammaApprox x a ≤ polygamma 1 (x + 1)) ↔ yangCriticalA1 ≤ a := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦
    ((forall_yangTrigammaApprox_lt_polygamma_one_iff ha).mpr hle x hx).le⟩
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, hbad⟩ := exists_polygamma_one_lt_yangTrigammaApprox_of_lt_a1 ha hlt
  linarith [h x hx]

/-- Best-possible characterization for strict trigamma upper bounds on $(0, \infty)$:
$\psi'(x + 1) < \mathcal{L}_x(x, a)$ for all $x > 0$ if and only if $a \le a_2$. -/
theorem forall_polygamma_one_lt_yangTrigammaApprox_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, polygamma 1 (x + 1) < yangTrigammaApprox x a) ↔ a ≤ yangCriticalA2 := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨x, hx, hbad⟩ := exists_yangTrigammaApprox_lt_polygamma_one_of_a2_lt hlt
    linarith [h x hx]
  · have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
    exact lt_of_lt_of_le (polygamma_one_lt_yangTrigammaApprox_a2 hx)
      ((strictAntiOn_yangTrigammaApprox hx.le).antitoneOn ha ha2 hle)

/-- Best-possible characterization for non-strict trigamma upper bounds on $(0, \infty)$:
$\psi'(x + 1) \le \mathcal{L}_x(x, a)$ for all $x > 0$ if and only if $a \le a_2$. -/
theorem forall_polygamma_one_le_yangTrigammaApprox_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, polygamma 1 (x + 1) ≤ yangTrigammaApprox x a) ↔ a ≤ yangCriticalA2 := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦
    ((forall_polygamma_one_lt_yangTrigammaApprox_iff ha).mpr hle x hx).le⟩
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, hbad⟩ := exists_yangTrigammaApprox_lt_polygamma_one_of_a2_lt hlt
  linarith [h x hx]

/-- Best-possible characterization for strict tetragamma lower bounds on $(0, \infty)$:
$\mathcal{L}_{xx}(x, a) < \psi''(x + 1)$ for all $x > 0$ if and only if $a \le a_3$. -/
theorem forall_yangTetragammaApprox_lt_polygamma_two_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, yangTetragammaApprox x a < polygamma 2 (x + 1)) ↔ a ≤ yangCriticalA3 := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨x, hx, hbad⟩ := exists_polygamma_two_lt_yangTetragammaApprox_of_a3_lt hlt
    linarith [h x hx]
  · have ha3 : 1 / 15 < yangCriticalA3 := existsUnique_yangCriticalA3.choose_spec.1.1
    exact lt_of_le_of_lt ((strictMonoOn_yangTetragammaApprox hx.le).monotoneOn ha ha3 hle)
      (yangTetragammaApprox_a3_lt_polygamma_two hx)

/-- Best-possible characterization for non-strict tetragamma lower bounds on $(0, \infty)$:
$\mathcal{L}_{xx}(x, a) \le \psi''(x + 1)$ for all $x > 0$ if and only if $a \le a_3$. -/
theorem forall_yangTetragammaApprox_le_polygamma_two_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, yangTetragammaApprox x a ≤ polygamma 2 (x + 1)) ↔ a ≤ yangCriticalA3 := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦
    ((forall_yangTetragammaApprox_lt_polygamma_two_iff ha).mpr hle x hx).le⟩
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, hbad⟩ := exists_polygamma_two_lt_yangTetragammaApprox_of_a3_lt hlt
  linarith [h x hx]

/-- Best-possible characterization for strict tetragamma upper bounds on $(0, \infty)$:
$\psi''(x + 1) < \mathcal{L}_{xx}(x, a)$ for all $x > 0$ if and only if $a_1 \le a$. -/
theorem forall_polygamma_two_lt_yangTetragammaApprox_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, polygamma 2 (x + 1) < yangTetragammaApprox x a) ↔ yangCriticalA1 ≤ a := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨x, hx, hbad⟩ := exists_yangTetragammaApprox_lt_polygamma_two_of_lt_a1 ha hlt
    linarith [h x hx]
  · have ha1 : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
    exact lt_of_lt_of_le (polygamma_two_lt_yangTetragammaApprox_a1 hx)
      ((strictMonoOn_yangTetragammaApprox hx.le).monotoneOn ha1 ha hle)

/-- Best-possible characterization for non-strict tetragamma upper bounds on $(0, \infty)$:
$\psi''(x + 1) \le \mathcal{L}_{xx}(x, a)$ for all $x > 0$ if and only if $a_1 \le a$. -/
theorem forall_polygamma_two_le_yangTetragammaApprox_iff {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, polygamma 2 (x + 1) ≤ yangTetragammaApprox x a) ↔ yangCriticalA1 ≤ a := by
  refine ⟨fun h ↦ ?_, fun hle x hx ↦
    ((forall_polygamma_two_lt_yangTetragammaApprox_iff ha).mpr hle x hx).le⟩
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, hbad⟩ := exists_yangTetragammaApprox_lt_polygamma_two_of_lt_a1 ha hlt
  linarith [h x hx]

end Real
