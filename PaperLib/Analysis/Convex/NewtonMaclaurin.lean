/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Maclaurin
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Hölder Equality Characterization and General Newton–Maclaurin Inequalities

Building directly on `PaperLib.Analysis.Convex.Maclaurin` (`Finset.esymmSum`) and
`Real.HolderConjugate`, this module establishes:

1. **Hölder equality characterization (`Real`)**: exact equality criteria for Hölder's inequality
   on finite sums of nonnegative reals (`Real.finset_sum_mul_eq_rpow_mul_rpow_iff`), its all-ones
   and power-sum specializations (`Real.finset_sum_eq_card_rpow_mul_sum_rpow_iff`,
   `Real.rpow_sum_eq_const_mul_sum_rpow_iff`, `Real.pow_sum_eq_const_mul_sum_pow_iff`), and a
   non-self-conjugate equality witness (`Real.finset_sum_mul_eq_rpow_mul_rpow_fin2_witness`).
2. **Zero-padding, Newton's inequality, and two-index Maclaurin (`Finset`)**: subset zero-padding
   and embedding invariance for `Finset.esymmSum` (`Finset.esymmSum_subset_of_zero`,
   `Finset.esymmSum_map`), **Newton's log-concavity inequality** (`Finset.newton_ineq_esymmSum`)
   for arbitrary real weights via Rolle's theorem on split real polynomials, the general `(j, k)`
   **Maclaurin symmetric-mean inequalities** (`Finset.maclaurin_ineq_esymmSum`,
   `Finset.maclaurin_ineq_esymmSum_rpow`) for `1 ≤ j ≤ k ≤ s.card`, and concrete signed/strict
   witnesses (`Finset.newton_ineq_esymmSum_signed_fin3_witness`,
   `Finset.maclaurin_ineq_esymmSum_fin3_witness`).

## Main declarations

* `Real.finset_sum_mul_eq_rpow_mul_rpow_iff`, `Real.finset_sum_eq_card_rpow_mul_sum_rpow_iff`,
  `Real.rpow_sum_eq_const_mul_sum_rpow_iff`, `Real.pow_sum_eq_const_mul_sum_pow_iff`,
  `Real.finset_sum_mul_eq_rpow_mul_rpow_fin2_witness`.
* `Finset.esymmSum_subset_of_zero`, `Finset.esymmSum_map`, `Finset.newton_ineq_esymmSum`,
  `Finset.maclaurin_ineq_esymmSum`, `Finset.maclaurin_ineq_esymmSum_rpow`,
  `Finset.newton_ineq_esymmSum_signed_fin3_witness`,
  `Finset.maclaurin_ineq_esymmSum_fin3_witness`.

## References

* Chunmeng Liu, Changjiang Bu, *A tensor's spectral bound on the clique number*,
  arXiv:2412.19481 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

/-! ### 1. Hölder's Inequality Equality Characterization -/

namespace Real

/-- **Equality characterization in Hölder's inequality** on a finite set of nonnegative reals:
for conjugate exponents `p` and `q`, equality
`∑ i ∈ s, x i * y i = (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q)` holds iff
`x ^ p` and `y ^ q` are non-trivially proportional on `s`. -/
theorem finset_sum_mul_eq_rpow_mul_rpow_iff {ι : Type*} (s : Finset ι) {p q : ℝ}
    (hpq : p.HolderConjugate q) {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, x i * y i =
        (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i ∈ s, a * x i ^ p = b * y i ^ q := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hxp_nn : ∀ i ∈ s, 0 ≤ x i ^ p := fun i hi ↦ rpow_nonneg (hx i hi) p
  have hyq_nn : ∀ i ∈ s, 0 ≤ y i ^ q := fun i hi ↦ rpow_nonneg (hy i hi) q
  have hSx_nn : 0 ≤ ∑ i ∈ s, x i ^ p := Finset.sum_nonneg hxp_nn
  have hSy_nn : 0 ≤ ∑ i ∈ s, y i ^ q := Finset.sum_nonneg hyq_nn
  constructor
  · intro heq
    rcases eq_or_lt_of_le hSx_nn with hSx0 | hSx_pos
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg hxp_nn).mp hSx0.symm
      exact ⟨1, 0, zero_le_one, le_rfl, Or.inl one_ne_zero, fun i hi ↦ by simp [hz i hi]⟩
    rcases eq_or_lt_of_le hSy_nn with hSy0 | hSy_pos
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg hyq_nn).mp hSy0.symm
      exact ⟨0, 1, le_rfl, zero_le_one, Or.inr one_ne_zero, fun i hi ↦ by simp [hz i hi]⟩
    set A : ℝ := (∑ i ∈ s, x i ^ p) ^ (1 / p)
    set B : ℝ := (∑ i ∈ s, y i ^ q) ^ (1 / q)
    have hA_pos : 0 < A := rpow_pos_of_pos hSx_pos _
    have hB_pos : 0 < B := rpow_pos_of_pos hSy_pos _
    have hAp : A ^ p = ∑ i ∈ s, x i ^ p := by
      rw [← rpow_mul hSx_nn, one_div_mul_cancel hp.ne', rpow_one]
    have hBq : B ^ q = ∑ i ∈ s, y i ^ q := by
      rw [← rpow_mul hSy_nn, one_div_mul_cancel hq.ne', rpow_one]
    let g : ι → ℝ := fun i ↦ (x i / A) ^ p / p + (y i / B) ^ q / q - (x i / A) * (y i / B)
    have hg_nn : ∀ i ∈ s, 0 ≤ g i := fun i hi ↦
      sub_nonneg.mpr (young_inequality_of_nonneg (div_nonneg (hx i hi) hA_pos.le)
        (div_nonneg (hy i hi) hB_pos.le) hpq)
    have hsum_x : ∑ i ∈ s, (x i / A) ^ p / p = 1 / p := by
      have hdiv : ∀ i ∈ s, (x i / A) ^ p / p = x i ^ p / (A ^ p * p) := fun i hi ↦ by
        rw [div_rpow (hx i hi) hA_pos.le, div_div]
      rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, hAp, div_mul_eq_div_mul_one_div,
        div_self hSx_pos.ne', one_mul]
    have hsum_y : ∑ i ∈ s, (y i / B) ^ q / q = 1 / q := by
      have hdiv : ∀ i ∈ s, (y i / B) ^ q / q = y i ^ q / (B ^ q * q) := fun i hi ↦ by
        rw [div_rpow (hy i hi) hB_pos.le, div_div]
      rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, hBq, div_mul_eq_div_mul_one_div,
        div_self hSy_pos.ne', one_mul]
    have hsum_xy : ∑ i ∈ s, (x i / A) * (y i / B) = 1 := by
      have hdiv : ∀ i ∈ s, (x i / A) * (y i / B) = (x i * y i) / (A * B) := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, heq, div_self (mul_pos hA_pos hB_pos).ne']
    have hsum_g : ∑ i ∈ s, g i = 0 := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_x, hsum_y, hsum_xy]
      linarith [hpq.one_div_add_one_div]
    have hg0 : ∀ i ∈ s, g i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hg_nn).mp hsum_g
    refine ⟨B ^ q, A ^ p, rpow_nonneg hB_pos.le _, rpow_nonneg hA_pos.le _,
      Or.inl (rpow_pos_of_pos hB_pos _).ne', fun i hi ↦ ?_⟩
    have hpow := (young_inequality_eq_iff_of_nonneg (div_nonneg (hx i hi) hA_pos.le)
      (div_nonneg (hy i hi) hB_pos.le) hpq).mp (sub_eq_zero.mp (hg0 i hi)).symm
    rw [div_rpow (hx i hi) hA_pos.le, div_rpow (hy i hi) hB_pos.le,
      div_eq_div_iff (rpow_pos_of_pos hA_pos p).ne' (rpow_pos_of_pos hB_pos q).ne'] at hpow
    linarith [hpow]
  · rintro ⟨a, b, ha, hb, hab, hrel⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (hab.resolve_left (not_not.mpr rfl)).symm
      have hy0 : ∀ i ∈ s, y i = 0 := fun i hi ↦ (rpow_eq_zero (hy i hi) hq.ne').mp
        ((mul_eq_zero.mp (by simpa using (hrel i hi).symm)).resolve_left hb_pos.ne')
      have hs1 : ∑ i ∈ s, x i * y i = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hy0 i hi]
      have hs2 : ∑ i ∈ s, y i ^ q = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hy0 i hi, zero_rpow hq.ne']
      rw [hs1, hs2, zero_rpow hpq.symm.one_div_ne_zero, mul_zero]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hx0 : ∀ i ∈ s, x i = 0 := fun i hi ↦ (rpow_eq_zero (hx i hi) hp.ne').mp
        ((mul_eq_zero.mp (by simpa using hrel i hi)).resolve_left ha_pos.ne')
      have hs1 : ∑ i ∈ s, x i * y i = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hx0 i hi]
      have hs2 : ∑ i ∈ s, x i ^ p = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hx0 i hi, zero_rpow hp.ne']
      rw [hs1, hs2, zero_rpow hpq.one_div_ne_zero, zero_mul]
    set c : ℝ := a / b
    have hc_pos : 0 < c := div_pos ha_pos hb_pos
    have hyq_eq : ∀ i ∈ s, y i ^ q = c * x i ^ p := fun i hi ↦ by
      calc y i ^ q = (b * y i ^ q) / b := (mul_div_cancel_left₀ _ hb_pos.ne').symm
        _ = (a * x i ^ p) / b := by rw [hrel i hi]
        _ = c * x i ^ p := by rw [mul_div_right_comm]
    have hy_eq : ∀ i ∈ s, y i = c ^ (1 / q) * x i ^ (p / q) := fun i hi ↦ by
      have h1 := congrArg (· ^ (1 / q)) (hyq_eq i hi)
      rwa [← rpow_mul (hy i hi), mul_one_div_cancel hq.ne', rpow_one,
        mul_rpow hc_pos.le (hxp_nn i hi), ← rpow_mul (hx i hi), mul_one_div] at h1
    have hxy_eq : ∀ i ∈ s, x i * y i = c ^ (1 / q) * x i ^ p := fun i hi ↦ by
      rw [hy_eq i hi, mul_left_comm]; congr 1
      have hxp1 : x i * x i ^ (p / q) = x i ^ (1 + p / q) := by
        rcases eq_or_lt_of_le (hx i hi) with h0 | hx_pos
        · rw [← h0, zero_mul, zero_rpow (by positivity)]
        · rw [rpow_add hx_pos, rpow_one]
      rw [hxp1, show 1 + p / q = p by rw [hpq.div_conj_eq_sub_one]; ring]
    rw [show ∑ i ∈ s, x i * y i = c ^ (1 / q) * ∑ i ∈ s, x i ^ p from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hxy_eq,
      show ∑ i ∈ s, y i ^ q = c * ∑ i ∈ s, x i ^ p from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hyq_eq,
      mul_rpow hc_pos.le hSx_nn, ← mul_assoc, mul_comm _ (c ^ (1 / q)), mul_assoc,
      ← rpow_add' hSx_nn (by positivity),
      show 1 / p + 1 / q = 1 by simpa using hpq.one_div_add_one_div, rpow_one]

/-- **All-ones equality characterization in Hölder's inequality**: equality
`∑ i ∈ s, y i = s.card ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q)` holds iff `y` is constant
on `s`. -/
theorem finset_sum_eq_card_rpow_mul_sum_rpow_iff {ι : Type*} (s : Finset ι) {p q : ℝ}
    (hpq : p.HolderConjugate q) {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, y i = (s.card : ℝ) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ↔
      ∀ i ∈ s, ∀ j ∈ s, y i = y j := by
  have hiff := finset_sum_mul_eq_rpow_mul_rpow_iff s hpq (x := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) hy
  simp only [one_mul, one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at hiff
  rw [hiff]
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    exact ⟨1, 0, zero_le_one, le_rfl, Or.inl one_ne_zero, by simp⟩
  · constructor
    · rintro ⟨a, b, ha, hb, hab, hrel⟩
      have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (hab.resolve_right (not_not.mpr rfl)).symm
          exact absurd (by simpa using hrel i₀ hi₀) ha_pos.ne'
        · exact hb_pos
      intro i hi j hj
      have hyiq : y i ^ q = a / b := by rw [eq_div_iff hb_pos.ne', mul_comm, ← hrel i hi]
      have hyjq : y j ^ q = a / b := by rw [eq_div_iff hb_pos.ne', mul_comm, ← hrel j hj]
      have hpow : (y i ^ q) ^ (1 / q) = (y j ^ q) ^ (1 / q) := by rw [hyiq, hyjq]
      rwa [← rpow_mul (hy i hi), ← rpow_mul (hy j hj),
        mul_one_div_cancel hpq.symm.ne_zero, rpow_one, rpow_one] at hpow
    · intro hconst
      exact ⟨y i₀ ^ q, 1, rpow_nonneg (hy i₀ hi₀) q, zero_le_one, Or.inr one_ne_zero,
        fun i hi ↦ by rw [one_mul, hconst i hi i₀ hi₀]⟩

/-- **Power-sum Hölder equality characterization**: for `1 < t` and nonnegative `y` on `s`,
`(∑ i ∈ s, y i) ^ t = s.card ^ (t - 1) * ∑ i ∈ s, y i ^ t` iff `y` is constant on `s`. -/
theorem rpow_sum_eq_const_mul_sum_rpow_iff {ι : Type*} (s : Finset ι) {t : ℝ} (ht : 1 < t)
    {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, y i) ^ t = (s.card : ℝ) ^ (t - 1) * ∑ i ∈ s, y i ^ t ↔
      ∀ i ∈ s, ∀ j ∈ s, y i = y j := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hpq : (t / (t - 1)).HolderConjugate t := (HolderConjugate.conjExponent ht).symm
  have hsum_nn : 0 ≤ ∑ i ∈ s, y i := Finset.sum_nonneg hy
  have hpow_nn : 0 ≤ ∑ i ∈ s, y i ^ t := Finset.sum_nonneg fun i hi ↦ rpow_nonneg (hy i hi) t
  have hcard_nn : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hexp : (t - 1) * (1 / t) = 1 / (t / (t - 1)) := by field_simp [ht_pos.ne', ht1]
  have hiff : (∑ i ∈ s, y i) ^ t = (s.card : ℝ) ^ (t - 1) * ∑ i ∈ s, y i ^ t ↔
      ∑ i ∈ s, y i = (s.card : ℝ) ^ (1 / (t / (t - 1))) * (∑ i ∈ s, y i ^ t) ^ (1 / t) := by
    constructor
    · intro h
      have h1 := congrArg (· ^ (1 / t)) h
      rwa [← rpow_mul hsum_nn, mul_one_div_cancel ht_pos.ne', rpow_one,
        mul_rpow (rpow_nonneg hcard_nn _) hpow_nn, ← rpow_mul hcard_nn, hexp] at h1
    · intro h
      have h1 := congrArg (· ^ t) h
      rwa [mul_rpow (rpow_nonneg hcard_nn _) (rpow_nonneg hpow_nn _), ← rpow_mul hcard_nn,
        ← rpow_mul hpow_nn, one_div_mul_cancel ht_pos.ne', rpow_one,
        show 1 / (t / (t - 1)) * t = t - 1 by field_simp [ht_pos.ne', ht1]] at h1
  exact hiff.trans (finset_sum_eq_card_rpow_mul_sum_rpow_iff s hpq hy)

/-- **Natural-exponent power-sum Hölder equality characterization**: for `2 ≤ t` and nonnegative
`y` on `s`, `(∑ i ∈ s, y i) ^ t = s.card ^ (t - 1) * ∑ i ∈ s, y i ^ t` iff `y` is constant
on `s`. -/
theorem pow_sum_eq_const_mul_sum_pow_iff {ι : Type*} (s : Finset ι) {t : ℕ} (ht : 2 ≤ t)
    {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, y i) ^ t = (s.card : ℝ) ^ (t - 1) * ∑ i ∈ s, y i ^ t ↔
      ∀ i ∈ s, ∀ j ∈ s, y i = y j := by
  have ht_real : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hcast : ((t : ℝ) - 1) = ((t - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  simpa only [rpow_natCast, hcast] using rpow_sum_eq_const_mul_sum_rpow_iff s ht_real hy

/-- Non-self-conjugate Hölder equality witness on `Fin 2`: at `p = 3`, `q = 3 / 2`, `x = ![1, 2]`,
and `y = ![1, 4]`, `x ^ p = y ^ q = ![1, 8]` achieves Hölder equality `∑ x_i y_i = 9`, whereas `x`
and `y` themselves are not linearly proportional. -/
theorem finset_sum_mul_eq_rpow_mul_rpow_fin2_witness :
    let p : ℝ := 3
    let q : ℝ := 3 / 2
    let x : Fin 2 → ℝ := ![(1 : ℝ), 2]
    let y : Fin 2 → ℝ := ![(1 : ℝ), 4]
    p.HolderConjugate q ∧
      ∑ i, x i * y i = (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q) ∧
      ¬ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : Fin 2, a * x i = b * y i := by
  intro p q x y
  have hpq : p.HolderConjugate q := by constructor <;> norm_num [p, q]
  refine ⟨hpq, ?_, ?_⟩
  · refine (finset_sum_mul_eq_rpow_mul_rpow_iff (Finset.univ : Finset (Fin 2)) hpq
      (x := x) (y := y) (fun i _ ↦ by fin_cases i <;> norm_num [x])
      (fun i _ ↦ by fin_cases i <;> norm_num [y])).mpr
      ⟨1, 1, zero_le_one, zero_le_one, Or.inl one_ne_zero, fun i _ ↦ ?_⟩
    fin_cases i
    · norm_num [p, q, x, y]
    · have h4 : (4 : ℝ) ^ q = 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← rpow_natCast (2 : ℝ) 2,
          ← rpow_mul (by norm_num)]
        norm_num [q]
      norm_num [p, x, y, h4]
  · rintro ⟨a, b, hab, h⟩
    have h0 := h 0
    have h1 := h 1
    norm_num [x, y] at h0 h1
    exact hab.elim (fun ha ↦ ha (by linarith)) (fun hb ↦ hb (by linarith))

end Real

/-! ### 2. Zero-Padding, Newton's Inequality, and Two-Index Maclaurin Inequalities -/

namespace Finset

section EsymmSumInvariance

/-- Restriction of `s.esymmSum k x` to a subset `t ⊆ s` when `x` vanishes outside `t`. -/
theorem esymmSum_subset_of_zero {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hts : t ⊆ s)
    (k : ℕ) {x : ι → ℝ} (hx : ∀ i ∈ s \ t, x i = 0) :
    s.esymmSum k x = t.esymmSum k x := by
  rw [esymmSum_def, esymmSum_def]
  refine (sum_subset (powersetCard_mono hts) fun u hu hnot ↦ ?_).symm
  have hne : ¬ u ⊆ t := fun hsub ↦ hnot (mem_powersetCard.mpr ⟨hsub, (mem_powersetCard.mp hu).2⟩)
  rcases not_subset.mp hne with ⟨i, hiu, hit⟩
  exact prod_eq_zero hiu (hx i (mem_sdiff.mpr ⟨(mem_powersetCard.mp hu).1 hiu, hit⟩))

/-- Invariance of `Finset.esymmSum` under injective index embeddings `f : ι₁ ↪ ι₂`. -/
theorem esymmSum_map {ι₁ ι₂ : Type*} (s : Finset ι₁) (f : ι₁ ↪ ι₂) (k : ℕ) (x : ι₂ → ℝ) :
    (s.map f).esymmSum k x = s.esymmSum k (x ∘ f) := by
  rw [esymmSum_def, esymmSum_def, powersetCard_map, sum_map]
  simp

end EsymmSumInvariance

section EsymmSumAlgebra

private lemma cast_choose_two (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.choose_two_right, Nat.cast_div n.even_mul_pred_self.two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    norm_num

private lemma two_mul_esymmSum_two {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    2 * s.esymmSum 2 x = (∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [esymmSum_of_gt (∅ : Finset ι) (by simp : (∅ : Finset ι).card < 2)]
  | insert a s ha ih =>
    rw [esymmSum_insert ha 1 x, esymmSum_one, mul_add, ih, sum_insert ha, sum_insert ha]; ring

private lemma esymmSum_card_sub_eq_prod_mul_esymmSum_inv {ι : Type*} (s : Finset ι)
    {k : ℕ} (hk : k ≤ s.card) {r : ι → ℝ} (hr : ∀ i ∈ s, r i ≠ 0) :
    s.esymmSum (s.card - k) r = (∏ i ∈ s, r i) * s.esymmSum k (fun i ↦ (r i)⁻¹) := by
  classical
  rw [esymmSum_def, esymmSum_def, mul_sum]
  refine sum_nbij (fun t ↦ s \ t) ?_ ?_ ?_ ?_
  · intro t ht; obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by
      rw [card_sdiff_of_subset hts, htc, Nat.sub_sub_self hk]⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : s \ (s \ t₁) = s \ (s \ t₂) := congrArg (s \ ·) heq
    rwa [sdiff_sdiff_eq_self (mem_powersetCard.mp ht₁).1,
      sdiff_sdiff_eq_self (mem_powersetCard.mp ht₂).1] at h1
  · intro u hu; obtain ⟨hus, huc⟩ := mem_powersetCard.mp hu
    exact ⟨s \ u, mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hus, huc]⟩,
      sdiff_sdiff_eq_self hus⟩
  · intro t ht; obtain ⟨hts, _⟩ := mem_powersetCard.mp ht
    have hprod : (∏ i ∈ s \ t, r i) * (∏ i ∈ t, r i) = ∏ i ∈ s, r i := prod_sdiff hts
    have ht0 : ∏ i ∈ t, r i ≠ 0 := prod_ne_zero_iff.mpr fun i hi ↦ hr i (hts hi)
    have hst0 : ∏ i ∈ s \ t, r i ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi ↦ hr i (sdiff_subset hi)
    rw [← hprod, prod_inv_distrib, mul_assoc]; field_simp [ht0, hst0]

private lemma esymmSum_two_div_le_esymmSum_one_sq {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card)
    (y : ι → ℝ) :
    s.esymmSum 2 y / (s.card.choose 2 : ℝ) ≤ (s.esymmSum 1 y / (s.card : ℝ)) ^ 2 := by
  have hn_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (by omega)
  have h2_le : (2 : ℝ) ≤ s.card := by exact_mod_cast hs
  have hn1_pos : (0 : ℝ) < (s.card : ℝ) - 1 := by linarith
  rw [esymmSum_one, cast_choose_two, div_pow, div_div_eq_mul_div]
  rw [mul_comm (s.esymmSum 2 y) 2,
    div_le_div_iff₀ (mul_pos hn_pos hn1_pos) (sq_pos_of_pos hn_pos)]
  nlinarith [two_mul_esymmSum_two s y, sq_sum_le_card_mul_sum_sq (s := s) (f := y)]

end EsymmSumAlgebra

section NewtonMaclaurin

open Polynomial

private lemma splits_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) : p.derivative.Splits := by
  by_cases hdeg : p.natDegree ≤ 1
  · exact Splits.of_natDegree_eq_zero (by have := natDegree_derivative_le p; omega)
  · have hd1 : 1 ≤ p.natDegree := by omega
    have hpne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hd1; omega
    have hderiv_deg : p.derivative.natDegree = p.natDegree - 1 := by
      have hne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
        rw [coeff_derivative, Nat.sub_add_cancel hd1]
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hpne)
          (by exact_mod_cast Nat.succ_ne_zero (p.natDegree - 1))
      exact le_antisymm (natDegree_derivative_le p) (le_natDegree_of_ne_zero hne)
    rw [splits_iff_card_roots]
    have h1 := p.card_roots_le_derivative
    have h2 : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
    exact le_antisymm (card_roots' p.derivative) (by omega)

private lemma newton_ineq_poly_base {p : ℝ[X]} (hp : p.Splits) (hd : 2 ≤ p.natDegree) :
    (p.coeff 0 / (p.natDegree.choose 0 : ℝ)) * (p.coeff 2 / (p.natDegree.choose 2 : ℝ)) ≤
      (p.coeff 1 / (p.natDegree.choose 1 : ℝ)) ^ 2 := by
  have hpne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hd; omega
  set d := p.natDegree
  by_cases h0 : (0 : ℝ) ∈ p.roots
  · have hp0 : p.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact (mem_roots hpne).mp h0
    simp only [hp0, zero_div, zero_mul]; exact sq_nonneg _
  · set L : List ℝ := p.roots.toList
    have hcard : p.roots.card = d := hp.natDegree_eq_card_roots.symm
    have hLlen : L.length = d := by rw [Multiset.length_toList, hcard]
    let r : Fin d → ℝ := fun i ↦ L[i.val]'(hLlen.symm ▸ i.isLt)
    have hr_ne : ∀ i : Fin d, r i ≠ 0 := fun i hi ↦
      h0 (hi ▸ Multiset.mem_toList.mp (List.getElem_mem (hLlen.symm ▸ i.isLt)))
    have hL_eq : L = (List.finRange d).map r :=
      List.ext_getElem (by rw [hLlen, List.length_map, List.length_finRange])
        fun i hi _ ↦ by simp [r]
    have hroots_esymm : ∀ k ≤ d, p.roots.esymm k = (univ : Finset (Fin d)).esymmSum k r := by
      intro k _; rw [esymmSum_eq_multiset_esymm]; congr 1
      rw [← Multiset.coe_toList p.roots, show p.roots.toList = L from rfl, hL_eq]; rfl
    have hcoeff : ∀ j ≤ d, p.coeff j =
        p.leadingCoeff * (-1 : ℝ) ^ (d - j) * (univ : Finset (Fin d)).esymmSum (d - j) r :=
      fun j hj ↦ by rw [coeff_eq_esymm_roots_of_card hcard hj, hroots_esymm _ (Nat.sub_le d j)]
    set P : ℝ := ∏ i : Fin d, r i
    let y : Fin d → ℝ := fun i ↦ (r i)⁻¹
    have hinv : ∀ j ≤ 2, (univ : Finset (Fin d)).esymmSum (d - j) r =
        P * (univ : Finset (Fin d)).esymmSum j y := fun j hj ↦ by
      simpa [P, y] using esymmSum_card_sub_eq_prod_mul_esymmSum_inv (univ : Finset (Fin d))
        (by simp; omega) fun i _ ↦ hr_ne i
    have hc0 : p.coeff 0 = p.leadingCoeff * (-1 : ℝ) ^ d * P := by
      have h := hcoeff 0 (Nat.zero_le d)
      rwa [Nat.sub_zero, show (univ : Finset (Fin d)).esymmSum d r = P by
        simpa [P] using esymmSum_card (univ : Finset (Fin d)) r] at h
    have hc1 : p.coeff 1 = p.leadingCoeff * (-1 : ℝ) ^ (d - 1) * P *
        (univ : Finset (Fin d)).esymmSum 1 y := by rw [hcoeff 1 (by omega), hinv 1 (by omega)]; ring
    have hc2 : p.coeff 2 = p.leadingCoeff * (-1 : ℝ) ^ (d - 2) * P *
        (univ : Finset (Fin d)).esymmSum 2 y := by rw [hcoeff 2 (by omega), hinv 2 (by omega)]; ring
    have hsign : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - 2) = ((-1 : ℝ) ^ (d - 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul, show d + (d - 2) = (d - 1) * 2 by omega]
    have hineq := esymmSum_two_div_le_esymmSum_one_sq (univ : Finset (Fin d)) (by simpa) y
    rw [show (univ : Finset (Fin d)).card = d by simp] at hineq
    have hscale := mul_le_mul_of_nonneg_left hineq
      (sq_nonneg (p.leadingCoeff * (-1 : ℝ) ^ (d - 1) * P))
    rw [hc0, hc1, hc2, Nat.choose_zero_right, Nat.cast_one, div_one, Nat.choose_one_right]
    calc (p.leadingCoeff * (-1 : ℝ) ^ d * P) *
          (p.leadingCoeff * (-1 : ℝ) ^ (d - 2) * P * (univ : Finset (Fin d)).esymmSum 2 y /
            (d.choose 2 : ℝ))
        = (p.leadingCoeff * (-1 : ℝ) ^ (d - 1) * P) ^ 2 *
            ((univ : Finset (Fin d)).esymmSum 2 y / (d.choose 2 : ℝ)) := by
          linear_combination ((p.leadingCoeff * P) ^ 2 *
            ((univ : Finset (Fin d)).esymmSum 2 y / (d.choose 2 : ℝ))) * hsign
      _ ≤ (p.leadingCoeff * (-1 : ℝ) ^ (d - 1) * P) ^ 2 *
            ((univ : Finset (Fin d)).esymmSum 1 y / (d : ℝ)) ^ 2 := hscale
      _ = (p.leadingCoeff * (-1 : ℝ) ^ (d - 1) * P * (univ : Finset (Fin d)).esymmSum 1 y /
            (d : ℝ)) ^ 2 := by ring

private lemma newton_ineq_poly : ∀ (m : ℕ), 1 ≤ m → ∀ (d : ℕ), m < d →
    ∀ (p : ℝ[X]), p.natDegree = d → p.Splits →
      (p.coeff (m - 1) / (d.choose (m - 1) : ℝ)) *
        (p.coeff (m + 1) / (d.choose (m + 1) : ℝ)) ≤
        (p.coeff m / (d.choose m : ℝ)) ^ 2 := by
  intro m hm1
  induction m with
  | zero => omega
  | succ m ih =>
    intro d hd p hdeg hp
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa [← hdeg] using newton_ineq_poly_base hp (by omega)
    · have hd1 : 1 ≤ d := by omega
      have hpne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
      have hderiv_deg : p.derivative.natDegree = d - 1 := by
        have hne : p.derivative.coeff (d - 1) ≠ 0 := by
          rw [coeff_derivative, Nat.sub_add_cancel hd1, ← hdeg]
          exact mul_ne_zero (leadingCoeff_ne_zero.mpr hpne)
            (by exact_mod_cast Nat.succ_ne_zero (d - 1))
        exact le_antisymm (hdeg ▸ natDegree_derivative_le p) (le_natDegree_of_ne_zero hne)
      have hstep := ih hm_pos (d - 1) (by omega) p.derivative hderiv_deg
        (splits_derivative_of_splits hp)
      have hscale : ∀ k : ℕ, 1 ≤ k → k ≤ d →
          p.derivative.coeff (k - 1) / ((d - 1).choose (k - 1) : ℝ) =
            (d : ℝ) * (p.coeff k / (d.choose k : ℝ)) := by
        intro k hk1 hkd
        rw [coeff_derivative, Nat.sub_add_cancel hk1,
          show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk1]
        have hch : (k : ℝ) * (d.choose k : ℝ) = (d : ℝ) * ((d - 1).choose (k - 1) : ℝ) := by
          exact_mod_cast (by
            have h := Nat.add_one_mul_choose_eq (d - 1) (k - 1)
            rw [Nat.sub_add_cancel hd1, Nat.sub_add_cancel hk1] at h; linarith :
            k * d.choose k = d * (d - 1).choose (k - 1))
        have hch1 : ((d - 1).choose (k - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hch2 : (d.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
        rw [div_eq_iff hch1]
        have h1 : (d : ℝ) * (p.coeff k / (d.choose k : ℝ)) * ((d - 1).choose (k - 1) : ℝ) =
            p.coeff k * ((d : ℝ) * ((d - 1).choose (k - 1) : ℝ)) / (d.choose k : ℝ) := by ring
        rw [h1, ← hch]; field_simp [hch2]
      have hs0 := hscale m hm_pos (by omega)
      have hs1 := hscale (m + 1) (by omega) (by omega)
      have hs2 := hscale (m + 2) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hs1
      rw [show m + 2 - 1 = m + 1 by omega] at hs2
      rw [hs0, hs1, hs2] at hstep
      have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hd1)
      have hrw1 : ((d : ℝ) * (p.coeff m / (d.choose m : ℝ))) *
          ((d : ℝ) * (p.coeff (m + 2) / (d.choose (m + 2) : ℝ))) =
          (d : ℝ) ^ 2 * ((p.coeff m / (d.choose m : ℝ)) *
            (p.coeff (m + 2) / (d.choose (m + 2) : ℝ))) := by ring
      have hrw2 : ((d : ℝ) * (p.coeff (m + 1) / (d.choose (m + 1) : ℝ))) ^ 2 =
          (d : ℝ) ^ 2 * (p.coeff (m + 1) / (d.choose (m + 1) : ℝ)) ^ 2 := by ring
      rw [hrw1, hrw2] at hstep; simp only [Nat.add_sub_cancel]
      exact le_of_mul_le_mul_left hstep hd_pos

/-- **Newton's inequality** for elementary symmetric sums (`Finset.esymmSum`): for `1 ≤ k < s.card`
and arbitrary real weights `x : ι → ℝ`,
`(s.esymmSum (k - 1) x / C(#s, k - 1)) * (s.esymmSum (k + 1) x / C(#s, k + 1)) ≤`
`(s.esymmSum k x / C(#s, k)) ^ 2`. -/
theorem newton_ineq_esymmSum {ι : Type*} (s : Finset ι) {k : ℕ} (hk1 : 1 ≤ k) (hks : k < s.card)
    (x : ι → ℝ) :
    (s.esymmSum (k - 1) x / (s.card.choose (k - 1) : ℝ)) *
        (s.esymmSum (k + 1) x / (s.card.choose (k + 1) : ℝ)) ≤
      (s.esymmSum k x / (s.card.choose k : ℝ)) ^ 2 := by
  set n := s.card
  let p : ℝ[X] := ∏ i ∈ s, (X + C (x i))
  have hdeg : p.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_add_C _)]; simp [n]
  have hp : p.Splits := Splits.prod fun i _ ↦ Splits.X_add_C (x i)
  have hcoeff : ∀ r ≤ n, p.coeff (n - r) = s.esymmSum r x := fun r _ ↦ by
    have hms : p = ((s.val.map fun i ↦ -x i).map fun a ↦ X - C a).prod := by
      rw [show p = (s.val.map fun i ↦ X + C (x i)).prod from Finset.prod_eq_multiset_prod _ _,
        Multiset.map_map]
      simp [sub_neg_eq_add]
    rw [hms, Multiset.prod_X_sub_C_coeff _ (by simp [n])]
    simp only [Multiset.card_map, card_val]
    rw [show n - (n - r) = r by omega, ← esymmSum_eq_multiset_esymm, esymmSum_def, mul_sum]
    exact sum_congr rfl fun t ht ↦ by
      rw [prod_neg, (mem_powersetCard.mp ht).2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
  have hnewt := newton_ineq_poly (n - k) (by omega) n (by omega) p hdeg hp
  rw [show n - k - 1 = n - (k + 1) by omega, show n - k + 1 = n - (k - 1) by omega,
    hcoeff (k + 1) (by omega), hcoeff (k - 1) (by omega), hcoeff k (by omega),
    Nat.choose_symm (by omega : k + 1 ≤ n), Nat.choose_symm (by omega : k - 1 ≤ n),
    Nat.choose_symm (by omega : k ≤ n)] at hnewt
  linarith

private lemma esymmSum_succ_eq_zero_of_esymmSum_eq_zero {ι : Type*} {s : Finset ι} {r : ℕ}
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) (hr : s.esymmSum r x = 0) :
    s.esymmSum (r + 1) x = 0 := by
  classical
  have hprod0 : ∀ t ∈ s.powersetCard r, ∏ i ∈ t, x i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun _ ht ↦
      prod_nonneg fun i hi ↦ hx i ((mem_powersetCard.mp ht).1 hi)).mp hr
  rw [esymmSum_def]
  refine sum_eq_zero fun u hu ↦ ?_
  obtain ⟨hus, huc⟩ := mem_powersetCard.mp hu
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < u.card)
  rw [← mul_prod_erase u x ha, hprod0 _ (mem_powersetCard.mpr ⟨(erase_subset a u).trans hus,
    by rw [card_erase_of_mem ha, huc]; omega⟩), mul_zero]

private lemma maclaurin_step_pow {ι : Type*} (s : Finset ι) {r : ℕ} (hr1 : 1 ≤ r)
    (hrs : r < s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (s.esymmSum (r + 1) x / (s.card.choose (r + 1) : ℝ)) ^ r ≤
      (s.esymmSum r x / (s.card.choose r : ℝ)) ^ (r + 1) := by
  let M : ℕ → ℝ := fun m ↦ s.esymmSum m x / (s.card.choose m : ℝ)
  have hM0 : M 0 = 1 := by simp [M]
  have hM_nn : ∀ m, 0 ≤ M m := fun m ↦ div_nonneg (esymmSum_nonneg s m hx) (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le (hM_nn r) with hMr0 | hMr_pos
  · have her : s.esymmSum r x = 0 := (div_eq_zero_iff.mp hMr0.symm).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hrs.le).ne')
    change M (r + 1) ^ r ≤ M r ^ (r + 1)
    rw [show M (r + 1) = 0 by simp [M, esymmSum_succ_eq_zero_of_esymmSum_eq_zero hx her], ← hMr0,
      zero_pow (by omega), zero_pow (by omega)]
  · have hM_pos : ∀ m ≤ r, 0 < M m := fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | _
      · rw [hM0]; exact zero_lt_one
      · by_contra! hle
        have hm0 : s.esymmSum m x = 0 :=
          (div_eq_zero_iff.mp (le_antisymm hle (hM_nn m))).resolve_right
            (Nat.cast_ne_zero.mpr (Nat.choose_pos (hm.trans hrs.le)).ne')
        have hzero : ∀ d, s.esymmSum (m + d) x = 0 := fun d ↦ by
          induction d with
          | zero => simpa using hm0
          | succ d ih => exact esymmSum_succ_eq_zero_of_esymmSum_eq_zero hx ih
        have hsr0 := hzero (r - m); rw [Nat.add_sub_of_le hm] at hsr0
        linarith [show M r = 0 by simp [M, hsr0]]
    have hratio_anti : ∀ m : ℕ, 1 ≤ m → m ≤ r → M (m + 1) / M m ≤ M m / M (m - 1) :=
      fun m hm1 hmr ↦ by
        rw [div_le_div_iff₀ (hM_pos m hmr) (hM_pos (m - 1) (by omega))]
        have hnewt := newton_ineq_esymmSum s hm1 (hmr.trans_lt hrs) x
        change M (m - 1) * M (m + 1) ≤ (M m) ^ 2 at hnewt; linarith [sq (M m)]
    have hratio_le : ∀ m : ℕ, 1 ≤ m → m ≤ r → M (r + 1) / M r ≤ M m / M (m - 1) :=
      fun m hm1 hmr ↦ by
        have hdesc : ∀ d : ℕ, m + d ≤ r → M (m + d + 1) / M (m + d) ≤ M m / M (m - 1) :=
          fun d ↦ by
            induction d with
            | zero => intro _; simpa using hratio_anti m hm1 hmr
            | succ d ih =>
              intro hmd; exact (hratio_anti (m + d + 1) (by omega) hmd).trans (ih (by omega))
        have h := hdesc (r - m) (Nat.add_sub_of_le hmr).le; rwa [Nat.add_sub_of_le hmr] at h
    have htele : ∀ m : ℕ, 1 ≤ m → m ≤ r → (M (r + 1) / M r) ^ m ≤ M m :=
      fun m hm1 hmr ↦ by
      induction m with
      | zero => omega
      | succ m' ih =>
        rcases Nat.eq_zero_or_pos m' with rfl | hm'1
        · simpa [hM0] using hratio_le 1 le_rfl hmr
        · rw [pow_succ]
          have h3 := mul_le_mul (ih hm'1 (by omega)) (hratio_le (m' + 1) (by omega) hmr)
            (div_nonneg (hM_nn (r + 1)) (hM_pos r le_rfl).le) (hM_pos m' (by omega)).le
          simpa [Nat.add_sub_cancel, mul_div_cancel₀ _ (hM_pos m' (by omega)).ne'] using h3
    have hpow := htele r hr1 le_rfl
    change (M (r + 1) / M r) ^ r ≤ M r at hpow
    rwa [div_pow, div_le_iff₀ (pow_pos (hM_pos r le_rfl) r), ← pow_succ'] at hpow

/-- **Maclaurin's inequality** (general two-index natural-power form): for `1 ≤ j ≤ k ≤ s.card`
and nonnegative `x : ι → ℝ`, `(s.esymmSum k x / C(#s, k)) ^ j ≤ (s.esymmSum j x / C(#s, j)) ^ k`. -/
theorem maclaurin_ineq_esymmSum {ι : Type*} (s : Finset ι) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hks : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (s.esymmSum k x / (s.card.choose k : ℝ)) ^ j ≤
      (s.esymmSum j x / (s.card.choose j : ℝ)) ^ k := by
  let M : ℕ → ℝ := fun m ↦ s.esymmSum m x / (s.card.choose m : ℝ)
  have hM_nn : ∀ m, 0 ≤ M m := fun m ↦ div_nonneg (esymmSum_nonneg s m hx) (Nat.cast_nonneg _)
  suffices hdesc : ∀ d : ℕ, j + d ≤ s.card → M (j + d) ^ j ≤ M j ^ (j + d) by
    have h := hdesc (k - j) (by rwa [Nat.add_sub_of_le hjk]); rwa [Nat.add_sub_of_le hjk] at h
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hjd
    have h1 : M (j + d + 1) ^ (j * (j + d)) ≤ M (j + d) ^ ((j + d + 1) * j) := by
      have hs := pow_le_pow_left₀ (pow_nonneg (hM_nn _) _)
        (maclaurin_step_pow s (by omega : 1 ≤ j + d) (by omega : j + d < s.card) hx) j
      change (M (j + d + 1) ^ (j + d)) ^ j ≤ (M (j + d) ^ (j + d + 1)) ^ j at hs
      simpa [← pow_mul, mul_comm] using hs
    have h2 : M (j + d) ^ (j * (j + d + 1)) ≤ M j ^ ((j + d) * (j + d + 1)) := by
      simpa [← pow_mul] using pow_le_pow_left₀ (pow_nonneg (hM_nn _) _) (ih (by omega)) (j + d + 1)
    have h3 : (M (j + d + 1) ^ j) ^ (j + d) ≤ (M j ^ (j + d + 1)) ^ (j + d) := by
      calc (M (j + d + 1) ^ j) ^ (j + d) = M (j + d + 1) ^ (j * (j + d)) := by rw [← pow_mul]
        _ ≤ M (j + d) ^ ((j + d + 1) * j) := h1
        _ = M (j + d) ^ (j * (j + d + 1)) := by rw [mul_comm]
        _ ≤ M j ^ ((j + d) * (j + d + 1)) := h2
        _ = (M j ^ (j + d + 1)) ^ (j + d) := by rw [← pow_mul, mul_comm]
    exact le_of_pow_le_pow_left₀ (by omega : j + d ≠ 0) (pow_nonneg (hM_nn _) _) h3

/-- **Maclaurin's inequality** (general two-index real-root form): for `1 ≤ j ≤ k ≤ s.card` and
nonnegative `x : ι → ℝ`,
`(s.esymmSum k x / C(#s, k)) ^ (1 / k : ℝ) ≤ (s.esymmSum j x / C(#s, j)) ^ (1 / j : ℝ)`. -/
theorem maclaurin_ineq_esymmSum_rpow {ι : Type*} (s : Finset ι) {j k : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k) (hks : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (s.esymmSum k x / (s.card.choose k : ℝ)) ^ (1 / (k : ℝ)) ≤
      (s.esymmSum j x / (s.card.choose j : ℝ)) ^ (1 / (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hj1.trans hjk)
  have hMk_nn : 0 ≤ s.esymmSum k x / (s.card.choose k : ℝ) :=
    div_nonneg (esymmSum_nonneg s k hx) (Nat.cast_nonneg _)
  have hMj_nn : 0 ≤ s.esymmSum j x / (s.card.choose j : ℝ) :=
    div_nonneg (esymmSum_nonneg s j hx) (Nat.cast_nonneg _)
  have hr := Real.rpow_le_rpow (pow_nonneg hMk_nn j) (maclaurin_ineq_esymmSum s hj1 hjk hks hx)
    (by positivity : (0 : ℝ) ≤ 1 / (j * k))
  rwa [← Real.rpow_natCast _ j, ← Real.rpow_mul hMk_nn, ← Real.rpow_natCast _ k,
    ← Real.rpow_mul hMj_nn,
    show (j : ℝ) * (1 / ((j : ℝ) * (k : ℝ))) = 1 / (k : ℝ) by field_simp [hj_pos.ne', hk_pos.ne'],
    show (k : ℝ) * (1 / ((j : ℝ) * (k : ℝ))) = 1 / (j : ℝ) by field_simp [hj_pos.ne', hk_pos.ne']]
    at hr

/-- Signed-weight witness for Newton's inequality on `Fin 3` at `k = 2`: on `x = ![-2, -2, 1]`,
where Maclaurin's inequality fails (`e₃ = 4 > -1 = M₁³`), Newton's inequality still holds strictly
with `(e₁ / 3) * (e₃ / 1) = -4 < 0 = (e₂ / 3) ^ 2`. -/
theorem newton_ineq_esymmSum_signed_fin3_witness :
    let s : Finset (Fin 3) := univ
    let x : Fin 3 → ℝ := ![-2, -2, 1]
    s.esymmSum 1 x = -3 ∧
      s.esymmSum 2 x = 0 ∧
      s.esymmSum 3 x = 4 ∧
      (s.esymmSum 1 x / (s.card.choose 1 : ℝ)) * (s.esymmSum 3 x / (s.card.choose 3 : ℝ)) <
        (s.esymmSum 2 x / (s.card.choose 2 : ℝ)) ^ 2 := by
  intro s x
  have he1 : s.esymmSum 1 x = -3 := by
    rw [esymmSum_one, Fin.sum_univ_three]
    norm_num [x]
  have he2 : s.esymmSum 2 x = 0 := by
    have h := two_mul_esymmSum_two s x
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    norm_num [x] at h
    linarith
  have he3 : s.esymmSum 3 x = 4 := by
    have h := esymmSum_card s x
    simp only [s, card_univ, Fintype.card_fin, Fin.prod_univ_three] at h
    rw [h]
    norm_num [x]
  refine ⟨he1, he2, he3, ?_⟩
  rw [he1, he2, he3]
  simp only [s, card_univ, Fintype.card_fin]
  norm_num [Nat.choose]

/-- Strict two-index Maclaurin witness on `Fin 3` at `(j, k) = (2, 3)`: on `x = ![1, 2, 3]`,
`(e₃ / C(3, 3)) ^ 2 = 36 < 1331 / 27 = (e₂ / C(3, 2)) ^ 3`. -/
theorem maclaurin_ineq_esymmSum_fin3_witness :
    let s : Finset (Fin 3) := univ
    let x : Fin 3 → ℝ := ![1, 2, 3]
    (∀ i, 0 < x i) ∧
      s.esymmSum 2 x = 11 ∧
      s.esymmSum 3 x = 6 ∧
      (s.esymmSum 3 x / (s.card.choose 3 : ℝ)) ^ 2 <
        (s.esymmSum 2 x / (s.card.choose 2 : ℝ)) ^ 3 := by
  intro s x
  have hx : ∀ i : Fin 3, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have he2 : s.esymmSum 2 x = 11 := by
    have h := two_mul_esymmSum_two s x
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    norm_num [x] at h
    linarith
  have he3 : s.esymmSum 3 x = 6 := by
    have h := esymmSum_card s x
    simp only [s, card_univ, Fintype.card_fin, Fin.prod_univ_three] at h
    rw [h]
    norm_num [x]
  refine ⟨hx, he2, he3, ?_⟩
  rw [he2, he3]
  simp only [s, card_univ, Fintype.card_fin]
  norm_num [Nat.choose]

end NewtonMaclaurin

end Finset
