module

public import PaperLib.NumberTheory.Transcendental.PeriodicSum.FourierLog
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.Okada
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.PartialFraction
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.SmoothDirichlet

import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Degree-Two and Degree-Three Rational Series Transcendence Criteria

Strict-sign non-vanishing for two-point periodic harmonic series, multiplicative-scaling
congruence reduction of `tijdemanPeriodicFun`, the Adhikari–Saradha–Shorey–Tijdeman (2001)
degree-two rational series transcendence criterion, three-point periodic harmonic non-vanishing,
and the Saradha–Tijdeman (2003) degree-three rational series transcendence theorem.

## Main declarations

- `PaperLib.NumberTheory.summable_inv_linear_sub_inv_linear`: summability of
  `n ↦ ((q : ℂ) * n + s₁)⁻¹ - ((q : ℂ) * n + s₂)⁻¹`.
- `PaperLib.NumberTheory.tsum_inv_linear_sub_inv_linear_ne_zero`,
  `PaperLib.NumberTheory.tsum_div_linear_sub_div_linear_ne_zero`: strict-sign non-vanishing of
  two-term rational series.
- `PaperLib.NumberTheory.periodicHarmonicSum_two_point_ne_zero`: non-vanishing of two-point
  periodic harmonic sums.
- `PaperLib.NumberTheory.periodicHarmonicSum_tijdemanPeriodicFun_comp_mul_eq`: congruence reduction
  of `periodicHarmonicSum (fun n ↦ tijdemanPeriodicFun q s A (k * n))` when `k.Coprime q`.
- `PaperLib.NumberTheory.tsum_div_linear_mul_linear_mem_adjoin_of_modEq`,
  `PaperLib.NumberTheory.isAlgebraic_tsum_div_linear_mul_linear_of_modEq`,
  `PaperLib.NumberTheory.transcendental_tsum_div_linear_mul_linear_iff`: the
  Adhikari–Saradha–Shorey–Tijdeman (2001) degree-two transcendence criterion.
- `PaperLib.NumberTheory.periodicHarmonicSum_three_point_ne_zero`: non-vanishing of three-point
  algebraic-valued periodic harmonic sums under cyclotomic irreducibility.
- `PaperLib.NumberTheory.transcendental_tsum_degThree_iff`,
  `PaperLib.NumberTheory.transcendental_tsum_degThree`: the Saradha–Tijdeman (2003) degree-three
  rational series transcendence criterion.

## References

* Pingzhi Yuan, Juan Li, *On the transcendence of some infinite sums*, arXiv:0909.2387 (2009)
  (source licensed under CC BY 3.0).
-/

public section

open Filter Polynomial
open scoped Topology

namespace PaperLib.NumberTheory

/-! ### Two-Term Rational Series, Two-Point Non-Vanishing, and Congruence Scaling -/

/-- Absolute summability of the difference of two reciprocals of arithmetic progressions
`((q : ℂ) * n + s₁)⁻¹ - ((q : ℂ) * n + s₂)⁻¹` for `0 < q` and `s₁, s₂ : ℤ`. -/
theorem summable_inv_linear_sub_inv_linear {q : ℕ} (hq : 0 < q) (s₁ s₂ : ℤ) :
    Summable (fun n : ℕ ↦
      ((q : ℂ) * (n : ℂ) + (s₁ : ℂ))⁻¹ - ((q : ℂ) * (n : ℂ) + (s₂ : ℂ))⁻¹) := by
  let S : ℕ := max s₁.natAbs s₂.natAbs
  let N₀ : ℕ := 2 * S + 1
  rw [← summable_nat_add_iff N₀]
  have hinv_sq : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine Summable.of_norm_bounded (hinv_sq.mul_left (4 * ‖(s₂ : ℂ) - (s₁ : ℂ)‖)) fun k ↦ ?_
  let n : ℕ := k + N₀
  have hlb : ∀ s : ℤ, s.natAbs ≤ S → ((k + 1 : ℝ) / 2) ≤ ‖(q : ℂ) * (n : ℂ) + (s : ℂ)‖ := by
    intro s hs
    have hqn : 2 * S + k + 1 ≤ q * n := by have := Nat.le_mul_of_pos_left n hq; omega
    have hge : (k + 1 : ℝ) / 2 ≤ ((q * n : ℕ) : ℝ) - (s.natAbs : ℝ) := by
      have : (2 * S + k + 1 : ℝ) ≤ ((q * n : ℕ) : ℝ) := by exact_mod_cast hqn
      have : (s.natAbs : ℝ) ≤ (S : ℝ) := by exact_mod_cast hs
      linarith
    have hc : (q : ℂ) * (n : ℂ) + (s : ℂ) = (((q : ℝ) * (n : ℝ) + (s : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
    have habs : |(s : ℝ)| = (s.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    refine hge.trans ?_
    rw [show ((q * n : ℕ) : ℝ) = (q : ℝ) * (n : ℝ) by push_cast; rfl, ← habs]
    exact le_trans (by linarith [neg_abs_le (s : ℝ)]) (le_abs_self _)
  have hpos_half : 0 < (k + 1 : ℝ) / 2 := by positivity
  have h1_ge := hlb s₁ (le_max_left _ _)
  have h2_ge := hlb s₂ (le_max_right _ _)
  have h1_ne : (q : ℂ) * (n : ℂ) + (s₁ : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (hpos_half.trans_le h1_ge).ne'
  have h2_ne : (q : ℂ) * (n : ℂ) + (s₂ : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (hpos_half.trans_le h2_ge).ne'
  change ‖((q : ℂ) * (n : ℂ) + (s₁ : ℂ))⁻¹ - ((q : ℂ) * (n : ℂ) + (s₂ : ℂ))⁻¹‖ ≤
    4 * ‖(s₂ : ℂ) - (s₁ : ℂ)‖ * ((k + 1 : ℝ) ^ 2)⁻¹
  have hsub : ((q : ℂ) * (n : ℂ) + (s₁ : ℂ))⁻¹ - ((q : ℂ) * (n : ℂ) + (s₂ : ℂ))⁻¹ =
      ((s₂ : ℂ) - (s₁ : ℂ)) /
        (((q : ℂ) * (n : ℂ) + (s₁ : ℂ)) * ((q : ℂ) * (n : ℂ) + (s₂ : ℂ))) := by
    rw [inv_sub_inv h1_ne h2_ne]; congr 1; ring
  rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
  have hprod_ge : ((k + 1 : ℝ) ^ 2) / 4 ≤
      ‖(q : ℂ) * (n : ℂ) + (s₁ : ℂ)‖ * ‖(q : ℂ) * (n : ℂ) + (s₂ : ℂ)‖ := by
    have hmul := mul_le_mul h1_ge h2_ge hpos_half.le (norm_nonneg _)
    linarith [show ((k + 1 : ℝ) / 2) * ((k + 1 : ℝ) / 2) = ((k + 1 : ℝ) ^ 2) / 4 by ring]
  have hinv_le : (‖(q : ℂ) * (n : ℂ) + (s₁ : ℂ)‖ * ‖(q : ℂ) * (n : ℂ) + (s₂ : ℂ)‖)⁻¹ ≤
      4 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
    have h := inv_anti₀ (by positivity : 0 < ((k + 1 : ℝ) ^ 2) / 4) hprod_ge
    rw [inv_div, div_eq_mul_inv] at h; linarith
  calc ‖(s₂ : ℂ) - (s₁ : ℂ)‖ *
        (‖(q : ℂ) * (n : ℂ) + (s₁ : ℂ)‖ * ‖(q : ℂ) * (n : ℂ) + (s₂ : ℂ)‖)⁻¹
    _ ≤ ‖(s₂ : ℂ) - (s₁ : ℂ)‖ * (4 * ((k + 1 : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
    _ = 4 * ‖(s₂ : ℂ) - (s₁ : ℂ)‖ * ((k + 1 : ℝ) ^ 2)⁻¹ := by ring

private lemma summable_real_inv_linear_sub_inv_linear {q r₁ r₂ : ℕ} (hq : 0 < q) :
    Summable (fun n : ℕ ↦
      ((q : ℝ) * (n : ℝ) + (r₁ : ℝ))⁻¹ - ((q : ℝ) * (n : ℝ) + (r₂ : ℝ))⁻¹) := by
  refine Complex.summable_ofReal.mp ?_
  convert summable_inv_linear_sub_inv_linear hq (r₁ : ℤ) (r₂ : ℤ) using 1
  ext n; push_cast; rfl

/-- Strict-sign non-vanishing of the two-term reciprocal linear series: for `0 < q` and distinct
positive integers `r₁, r₂`,
`∑' n : ℕ, (((q : ℂ) * n + r₁)⁻¹ - ((q : ℂ) * n + r₂)⁻¹) ≠ 0`. -/
theorem tsum_inv_linear_sub_inv_linear_ne_zero {q r₁ r₂ : ℕ} (hq : 0 < q)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hne : r₁ ≠ r₂) :
    (∑' n : ℕ, (((q : ℂ) * (n : ℂ) + (r₁ : ℂ))⁻¹ - ((q : ℂ) * (n : ℂ) + (r₂ : ℂ))⁻¹)) ≠ 0 := by
  have hreal_ne : ∀ {a b : ℕ}, 1 ≤ a → a < b →
      0 < ∑' n : ℕ, (((q : ℝ) * (n : ℝ) + (a : ℝ))⁻¹ - ((q : ℝ) * (n : ℝ) + (b : ℝ))⁻¹) := by
    intro a b ha hab
    refine (summable_real_inv_linear_sub_inv_linear hq).tsum_pos (fun n ↦ ?_) 0 ?_
    · refine sub_nonneg.mpr (inv_anti₀ (by positivity) ?_)
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
      linarith
    · refine sub_pos.mpr (inv_strictAnti₀ (by positivity) ?_)
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
  have hcast : (∑' n : ℕ,
      (((q : ℂ) * (n : ℂ) + (r₁ : ℂ))⁻¹ - ((q : ℂ) * (n : ℂ) + (r₂ : ℂ))⁻¹)) =
      (((∑' n : ℕ,
        (((q : ℝ) * (n : ℝ) + (r₁ : ℝ))⁻¹ - ((q : ℝ) * (n : ℝ) + (r₂ : ℝ))⁻¹)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hcast, ne_eq, Complex.ofReal_eq_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hreal_ne hr₁ hlt).ne'
  · rw [show (∑' n : ℕ, (((q : ℝ) * (n : ℝ) + (r₁ : ℝ))⁻¹ - ((q : ℝ) * (n : ℝ) + (r₂ : ℝ))⁻¹)) =
        -(∑' n : ℕ, (((q : ℝ) * (n : ℝ) + (r₂ : ℝ))⁻¹ - ((q : ℝ) * (n : ℝ) + (r₁ : ℝ))⁻¹)) by
      rw [← tsum_neg]; exact tsum_congr fun n ↦ by ring, neg_eq_zero]
    exact (hreal_ne hr₂ hgt).ne'

/-- Non-vanishing of the scaled two-term rational series
`∑' n : ℕ, (c / ((q : ℂ) * n + r₁) - c / ((q : ℂ) * n + r₂))` for `0 < q`, `c ≠ 0`, and distinct
positive integers `r₁, r₂`. -/
theorem tsum_div_linear_sub_div_linear_ne_zero {q r₁ r₂ : ℕ} (hq : 0 < q)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hne : r₁ ≠ r₂) {c : ℂ} (hc : c ≠ 0) :
    (∑' n : ℕ, (c / ((q : ℂ) * (n : ℂ) + (r₁ : ℂ)) -
      c / ((q : ℂ) * (n : ℂ) + (r₂ : ℂ)))) ≠ 0 := by
  have hrew : (fun n : ℕ ↦ c / ((q : ℂ) * (n : ℂ) + (r₁ : ℂ)) -
        c / ((q : ℂ) * (n : ℂ) + (r₂ : ℂ))) =
      fun n : ℕ ↦ c * (((q : ℂ) * (n : ℂ) + (r₁ : ℂ))⁻¹ -
        ((q : ℂ) * (n : ℂ) + (r₂ : ℂ))⁻¹) := by ext n; simp only [div_eq_mul_inv, mul_sub]
  rw [hrew, tsum_mul_left]
  exact mul_ne_zero hc (tsum_inv_linear_sub_inv_linear_ne_zero hq hr₁ hr₂ hne)

private lemma int_emod_eq_iff_of_mem_Icc {q a b : ℕ}
    (ha : a ∈ Finset.Icc 1 q) (hb : b ∈ Finset.Icc 1 q) :
    (a : ℤ) % (q : ℤ) = (b : ℤ) % (q : ℤ) ↔ a = b := by
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haq⟩
  rcases Finset.mem_Icc.mp hb with ⟨hb1, hbq⟩
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, sub_self, Int.zero_emod]
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
      omega
    · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
      omega
  have : (a : ℤ) - (b : ℤ) = 0 := by rw [hk, hk0, mul_zero]
  omega

/-- Evaluation of the two-point periodic harmonic sum
`periodicHarmonicSum (tijdemanPeriodicFun q ![(r₁ : ℤ), (r₂ : ℤ)] ![c, -c])` as
`∑' n : ℕ, (c / ((q : ℂ) * n + r₁) - c / ((q : ℂ) * n + r₂))`. -/
theorem periodicHarmonicSum_two_point_eq {q r₁ r₂ : ℕ} (hq : 0 < q)
    (hr₁ : r₁ ∈ Finset.Icc 1 q) (hr₂ : r₂ ∈ Finset.Icc 1 q) (c : ℂ) :
    periodicHarmonicSum (tijdemanPeriodicFun q ![(r₁ : ℤ), (r₂ : ℤ)] ![c, -c]) =
      ∑' n : ℕ, (c / ((q : ℂ) * (n : ℂ) + (r₁ : ℂ)) -
        c / ((q : ℂ) * (n : ℂ) + (r₂ : ℂ))) := by
  let s : Fin 2 → ℤ := ![(r₁ : ℤ), (r₂ : ℤ)]
  let A : Fin 2 → ℂ := ![c, -c]
  rw [periodicHarmonicSum_eq_tsum_block hq (tijdemanPeriodicFun_add_period q s A)
    (sum_tijdemanPeriodicFun_Icc_eq_zero hq s (by simp [A]))]
  refine tsum_congr fun n ↦ ?_
  simp_rw [tijdemanPeriodicFun_def, Finset.sum_div]
  rw [Finset.sum_comm, Fin.sum_univ_two]
  have hterm : ∀ (i : Fin 2) (r₀ : ℕ), r₀ ∈ Finset.Icc 1 q → s i = (r₀ : ℤ) →
      ∑ a ∈ Finset.Icc 1 q,
        (if (a : ℤ) % (q : ℤ) = s i % (q : ℤ) then A i else 0) / ((q * n + a : ℕ) : ℂ) =
      A i / ((q : ℂ) * (n : ℂ) + (r₀ : ℂ)) := fun i r₀ hr₀ hsi ↦ by
    rw [Finset.sum_eq_single r₀]
    · simp [hsi]
    · intro a ha hne
      have hmod : (a : ℤ) % (q : ℤ) ≠ s i % (q : ℤ) := by
        rw [hsi]; exact fun h ↦ hne ((int_emod_eq_iff_of_mem_Icc ha hr₀).mp h)
      simp [hmod]
    · exact fun h ↦ absurd hr₀ h
  rw [hterm 0 r₁ hr₁ rfl, hterm 1 r₂ hr₂ rfl]
  simp [A, sub_eq_add_neg, neg_div]

/-- **Two-point periodic harmonic non-vanishing**: for `1 < q`, distinct `r₁, r₂ ∈ Finset.Icc 1 q`,
and `c ≠ 0`, `periodicHarmonicSum (tijdemanPeriodicFun q ![(r₁ : ℤ), (r₂ : ℤ)] ![c, -c]) ≠ 0`. -/
theorem periodicHarmonicSum_two_point_ne_zero {q r₁ r₂ : ℕ} (hq : 1 < q)
    (hr₁ : r₁ ∈ Finset.Icc 1 q) (hr₂ : r₂ ∈ Finset.Icc 1 q) (hne : r₁ ≠ r₂)
    {c : ℂ} (hc : c ≠ 0) :
    periodicHarmonicSum (tijdemanPeriodicFun q ![(r₁ : ℤ), (r₂ : ℤ)] ![c, -c]) ≠ 0 := by
  rw [periodicHarmonicSum_two_point_eq (by omega : 0 < q) hr₁ hr₂ c]
  exact tsum_div_linear_sub_div_linear_ne_zero (by omega : 0 < q)
    (Finset.mem_Icc.mp hr₁).1 (Finset.mem_Icc.mp hr₂).1 hne hc

/-- Pointwise congruence scaling of `tijdemanPeriodicFun`: when `k.Coprime q` and
`(k : ℤ) * s' i ≡ s i [ZMOD q]` for every `i`, scaling the argument by `k` turns shifts `s` into
shifts `s'`. -/
theorem tijdemanPeriodicFun_comp_mul_eq {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q k : ℕ} (hk : k.Coprime q) {s s' : Fin m → ℤ}
    (hmod : ∀ i : Fin m, (k : ℤ) * s' i ≡ s i [ZMOD (q : ℤ)])
    (A : Fin m → F) (n : ℕ) :
    tijdemanPeriodicFun q s A (k * n) = tijdemanPeriodicFun q s' A n := by
  rw [tijdemanPeriodicFun_def, tijdemanPeriodicFun_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : ((k * n : ℕ) : ℤ) % (q : ℤ) = s i % (q : ℤ) ↔
      (n : ℤ) % (q : ℤ) = s' i % (q : ℤ) := by
    change ((k * n : ℕ) : ℤ) ≡ s i [ZMOD (q : ℤ)] ↔ (n : ℤ) ≡ s' i [ZMOD (q : ℤ)]
    rw [Nat.cast_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ (h.mul_left (k : ℤ)).trans (hmod i)⟩
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp (h.trans (hmod i).symm)
    have hbez := Int.gcd_eq_gcd_ab (k : ℤ) (q : ℤ)
    rw [show ((k : ℤ).gcd (q : ℤ) : ℤ) = 1 from
      by exact_mod_cast (by simpa [Int.gcd_natCast_natCast] using hk : (k : ℤ).gcd (q : ℤ) = 1)]
      at hbez
    exact Int.modEq_iff_dvd.mpr
      ⟨Int.gcdA (k : ℤ) (q : ℤ) * c + Int.gcdB (k : ℤ) (q : ℤ) * (s' i - (n : ℤ)), by
        linear_combination (s' i - (n : ℤ)) * hbez + Int.gcdA (k : ℤ) (q : ℤ) * hc⟩
  by_cases h : (n : ℤ) % (q : ℤ) = s' i % (q : ℤ)
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hiff.mpr h) hne,
      ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd (hiff.mp heq) h,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- Congruence reduction of `periodicHarmonicSum (fun n ↦ tijdemanPeriodicFun q s A (k * n))` for
`k.Coprime q` and shifts `s'` satisfying `(k : ℤ) * s' i ≡ s i [ZMOD q]`. -/
theorem periodicHarmonicSum_tijdemanPeriodicFun_comp_mul_eq {m : ℕ} {q k : ℕ}
    (hk : k.Coprime q) {s s' : Fin m → ℤ}
    (hmod : ∀ i : Fin m, (k : ℤ) * s' i ≡ s i [ZMOD (q : ℤ)])
    (A : Fin m → ℂ) :
    periodicHarmonicSum (fun n ↦ tijdemanPeriodicFun q s A (k * n)) =
      periodicHarmonicSum (tijdemanPeriodicFun q s' A) :=
  periodicHarmonicSum_congr fun n _ ↦ tijdemanPeriodicFun_comp_mul_eq hk hmod A n

/-! ### Degree-Two Criterion (Adhikari–Saradha–Shorey–Tijdeman, 2001) -/

private def shiftResNat (q : ℕ) (a : ℤ) : ℕ := ((a - 1) % (q : ℤ)).toNat + 1

private lemma shiftResNat_mem_Icc {q : ℕ} (hq : 0 < q) (a : ℤ) :
    shiftResNat q a ∈ Finset.Icc 1 q := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hlt : (a - 1) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have htoNat : (((a - 1) % (q : ℤ)).toNat : ℤ) = (a - 1) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  rw [Finset.mem_Icc, shiftResNat]
  exact ⟨by omega, by have : (((a - 1) % (q : ℤ)).toNat : ℤ) < (q : ℤ) := htoNat.symm ▸ hlt; omega⟩

private lemma shiftResNat_modEq {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (shiftResNat q a : ℤ) ≡ a [ZMOD (q : ℤ)] := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have htoNat : (((a - 1) % (q : ℤ)).toNat : ℤ) = (a - 1) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hdiv := Int.mul_ediv_add_emod (a - 1) (q : ℤ)
  have ha_eq : a = (q : ℤ) * ((a - 1) / (q : ℤ)) + (shiftResNat q a : ℤ) := by
    dsimp only [shiftResNat]; push_cast; omega
  rw [Int.ModEq]; conv_rhs => rw [ha_eq]
  rw [Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_right]

private lemma shiftResNat_eq_iff_modEq {q : ℕ} (hq : 0 < q) (a b : ℤ) :
    shiftResNat q a = shiftResNat q b ↔ a ≡ b [ZMOD (q : ℤ)] := by
  have h1 := shiftResNat_modEq hq a
  have h2 := shiftResNat_modEq hq b
  rw [← int_emod_eq_iff_of_mem_Icc (shiftResNat_mem_Icc hq a) (shiftResNat_mem_Icc hq b)]
  change (shiftResNat q a : ℤ) ≡ (shiftResNat q b : ℤ) [ZMOD (q : ℤ)] ↔ a ≡ b [ZMOD (q : ℤ)]
  exact ⟨fun h ↦ h1.symm.trans (h.trans h2), fun h ↦ h1.trans (h.trans h2.symm)⟩

private lemma tijdemanPeriodicFun_eq_shiftResNat {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ) (A : Fin m → F) (n : ℕ) :
    tijdemanPeriodicFun q s A n =
      tijdemanPeriodicFun q (fun i ↦ (shiftResNat q (s i) : ℤ)) A n := by
  rw [tijdemanPeriodicFun_def, tijdemanPeriodicFun_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (shiftResNat q (s i) : ℤ) % (q : ℤ) = s i % (q : ℤ) from shiftResNat_modEq hq (s i)]

private lemma transcendental_add_algebraic_iff {A S : ℂ} (hA : IsAlgebraic ℚ A) :
    Transcendental ℚ (A + S) ↔ Transcendental ℚ S :=
  ⟨fun h hS ↦ h (hA.add hS), fun h hAS ↦ h (by simpa using hAS.sub hA)⟩

private lemma tsum_div_linear_mul_linear_eq_decomp {q : ℕ} (hq : 0 < q) (α : ℂ)
    {s₁ s₂ : ℤ} (hs : s₁ ≠ s₂)
    (hne₁ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₁ ≠ 0)
    (hne₂ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₂ ≠ 0) :
    let s : Fin 2 → ℤ := ![s₁, s₂]
    let c : ℂ := α / ((s₂ : ℂ) - (s₁ : ℂ))
    (∑' n : ℕ, α / (((q : ℂ) * (n : ℂ) + (s₁ : ℂ)) * ((q : ℂ) * (n : ℂ) + (s₂ : ℂ)))) =
      tijdemanShift q s ![c, -c] +
        periodicHarmonicSum
          (tijdemanPeriodicFun q ![(shiftResNat q s₁ : ℤ), (shiftResNat q s₂ : ℤ)] ![c, -c]) := by
  let s : Fin 2 → ℤ := ![s₁, s₂]
  let c : ℂ := α / ((s₂ : ℂ) - (s₁ : ℂ))
  have hs_inj : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [s]
  have hne : ∀ (n : ℕ) (i : Fin 2), (q : ℤ) * (n : ℤ) + s i ≠ 0 := fun n i ↦ by
    fin_cases i; exacts [hne₁ n, hne₂ n]
  let P : ℂ[X] := Polynomial.C α
  have hP : P = 0 ∨ (2 ≤ 2 ∧ P.natDegree ≤ 2 - 2) := Or.inr ⟨le_rfl, by simp [P]⟩
  have hred := tsum_eval_div_prod_eq_tijdemanShift_add_periodicHarmonicSum hq hs_inj hne hP
  have hLHS : (∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin 2, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) =
      ∑' n : ℕ, α / (((q : ℂ) * (n : ℂ) + (s₁ : ℂ)) * ((q : ℂ) * (n : ℂ) + (s₂ : ℂ))) :=
    tsum_congr fun n ↦ by simp [P, s, Fin.prod_univ_two]
  have hcoeff : lagrangePartialFractionCoeff q s P = ![c, -c] := by
    refine (eq_lagrangePartialFractionCoeff_of_eq_sum hq hs_inj ?_).symm
    have hsub_ne : (s₂ : ℂ) - (s₁ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hs (Int.cast_injective h.symm)
    rw [Fin.sum_univ_two, show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton]
    simp only [P, s, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    rcases k with _ | _ | k
    · simp; field_simp [hsub_ne]; ring
    · simp
    · simp
  rw [← hLHS, hred, hcoeff]
  refine congrArg _ (periodicHarmonicSum_congr fun n _ ↦ ?_)
  rw [tijdemanPeriodicFun_eq_shiftResNat hq s ![c, -c] n]
  exact congrArg (fun u ↦ tijdemanPeriodicFun q u ![c, -c] n) (by ext i; fin_cases i <;> rfl)

/-- When `s₁ ≡ s₂ [ZMOD q]`, the degree-two rational series
`∑' n : ℕ, α / (((q : ℂ) * n + s₁) * ((q : ℂ) * n + s₂))` lies in the subfield `ℚ(α) ⊆ ℂ`. -/
theorem tsum_div_linear_mul_linear_mem_adjoin_of_modEq {q : ℕ} (hq : 0 < q) (α : ℂ)
    {s₁ s₂ : ℤ} (hs : s₁ ≠ s₂)
    (hne₁ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₁ ≠ 0)
    (hne₂ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₂ ≠ 0)
    (hmod : s₁ ≡ s₂ [ZMOD (q : ℤ)]) :
    (∑' n : ℕ, α / (((q : ℂ) * (n : ℂ) + (s₁ : ℂ)) * ((q : ℂ) * (n : ℂ) + (s₂ : ℂ)))) ∈
      IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
  rw [tsum_div_linear_mul_linear_eq_decomp hq α hs hne₁ hne₂]
  let c : ℂ := α / ((s₂ : ℂ) - (s₁ : ℂ))
  have hr_eq : shiftResNat q s₁ = shiftResNat q s₂ := (shiftResNat_eq_iff_modEq hq s₁ s₂).mpr hmod
  rw [hr_eq, periodicHarmonicSum_two_point_eq hq (shiftResNat_mem_Icc hq s₂)
    (shiftResNat_mem_Icc hq s₂) c, show (∑' _ : ℕ, (c / _ - c / _)) = (0 : ℂ) by simp, add_zero]
  refine IntermediateField.adjoin_le_iff.mpr ?_ (tijdemanShift_mem_adjoin q ![s₁, s₂] ![c, -c])
  rintro _ ⟨i, rfl⟩
  let K := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have hcK : c ∈ K := K.div_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
    (K.sub_mem (by simpa only [map_intCast] using K.algebraMap_mem (s₂ : ℚ))
      (by simpa only [map_intCast] using K.algebraMap_mem (s₁ : ℚ)))
  fin_cases i; exacts [hcK, K.neg_mem hcK]

/-- When `IsAlgebraic ℚ α` and `s₁ ≡ s₂ [ZMOD q]`, the degree-two rational series is algebraic
over `ℚ`. -/
theorem isAlgebraic_tsum_div_linear_mul_linear_of_modEq {q : ℕ} (hq : 0 < q) {α : ℂ}
    (hα : IsAlgebraic ℚ α) {s₁ s₂ : ℤ} (hs : s₁ ≠ s₂)
    (hne₁ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₁ ≠ 0)
    (hne₂ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₂ ≠ 0)
    (hmod : s₁ ≡ s₂ [ZMOD (q : ℤ)]) :
    IsAlgebraic ℚ
      (∑' n : ℕ, α / (((q : ℂ) * (n : ℂ) + (s₁ : ℂ)) * ((q : ℂ) * (n : ℂ) + (s₂ : ℂ)))) := by
  rw [tsum_div_linear_mul_linear_eq_decomp hq α hs hne₁ hne₂]
  let c : ℂ := α / ((s₂ : ℂ) - (s₁ : ℂ))
  have hr_eq : shiftResNat q s₁ = shiftResNat q s₂ := (shiftResNat_eq_iff_modEq hq s₁ s₂).mpr hmod
  rw [hr_eq, periodicHarmonicSum_two_point_eq hq (shiftResNat_mem_Icc hq s₂)
    (shiftResNat_mem_Icc hq s₂) c, show (∑' _ : ℕ, (c / _ - c / _)) = (0 : ℂ) by simp, add_zero]
  have hc_alg : IsAlgebraic ℚ c :=
    hα.mul ((isAlgebraic_intCast s₂).sub (isAlgebraic_intCast s₁)).inv
  refine isAlgebraic_tijdemanShift q ![s₁, s₂] fun i ↦ ?_
  fin_cases i; exacts [hc_alg, hc_alg.neg]

/-- **Degree-two transcendence criterion (Adhikari–Saradha–Shorey–Tijdeman, 2001)**: for `0 < q`,
nonzero algebraic `α`, and distinct integers `s₁, s₂` with `q * n + s₁ ≠ 0` and `q * n + s₂ ≠ 0`
for all `n : ℕ`, the series `∑' n : ℕ, α / ((q * n + s₁) * (q * n + s₂))` is transcendental over
`ℚ` if and only if `¬ s₁ ≡ s₂ [ZMOD q]`. -/
theorem transcendental_tsum_div_linear_mul_linear_iff {q : ℕ} (hq : 0 < q) {α : ℂ}
    (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) {s₁ s₂ : ℤ} (hs : s₁ ≠ s₂)
    (hne₁ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₁ ≠ 0)
    (hne₂ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₂ ≠ 0) :
    Transcendental ℚ
      (∑' n : ℕ, α / (((q : ℂ) * (n : ℂ) + (s₁ : ℂ)) * ((q : ℂ) * (n : ℂ) + (s₂ : ℂ)))) ↔
      ¬ s₁ ≡ s₂ [ZMOD (q : ℤ)] := by
  refine ⟨fun htr hmod ↦ htr (isAlgebraic_tsum_div_linear_mul_linear_of_modEq
    hq hα hs hne₁ hne₂ hmod), fun hnotmod ↦ ?_⟩
  have hq1 : 1 < q := by
    by_contra hle; obtain rfl : q = 1 := by omega
    exact hnotmod Int.modEq_one
  rw [tsum_div_linear_mul_linear_eq_decomp hq α hs hne₁ hne₂]
  let c : ℂ := α / ((s₂ : ℂ) - (s₁ : ℂ))
  have hc_ne : c ≠ 0 := div_ne_zero hα0 (sub_ne_zero.mpr fun h ↦ hs (Int.cast_injective h.symm))
  have hc_alg : IsAlgebraic ℚ c :=
    hα.mul ((isAlgebraic_intCast s₂).sub (isAlgebraic_intCast s₁)).inv
  have hA_alg : ∀ i : Fin 2, IsAlgebraic ℚ (![c, -c] i) := fun i ↦ by
    fin_cases i; exacts [hc_alg, hc_alg.neg]
  rw [transcendental_add_algebraic_iff (isAlgebraic_tijdemanShift q ![s₁, s₂] hA_alg)]
  have hr_ne : shiftResNat q s₁ ≠ shiftResNat q s₂ :=
    fun h ↦ hnotmod ((shiftResNat_eq_iff_modEq hq s₁ s₂).mp h)
  exact (eq_zero_or_transcendental_periodicHarmonicSum hq1
    (tijdemanPeriodicFun_add_period q _ _)
    (sum_tijdemanPeriodicFun_Icc_eq_zero hq _ (by simp))
    (fun a _ ↦ isAlgebraic_tijdemanPeriodicFun q _ hA_alg a)).resolve_left
    (periodicHarmonicSum_two_point_ne_zero hq1 (shiftResNat_mem_Icc hq s₁)
      (shiftResNat_mem_Icc hq s₂) hr_ne hc_ne)

/-! ### Three-Point Periodic Harmonic Non-Vanishing -/

private lemma tijdemanPeriodicFun_injective_apply {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q : ℕ} {r : Fin m → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hr_inj : Function.Injective r) (A : Fin m → F) (i : Fin m) :
    tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) A (r i) = A i := by
  rw [tijdemanPeriodicFun_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    exact absurd (hr_inj ((int_emod_eq_iff_of_mem_Icc (hr_mem i) (hr_mem j)).mp heq)) hji.symm
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma tijdemanPeriodicFun_injective_eq_zero {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q : ℕ} {r : Fin m → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q) (A : Fin m → F)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 q) (hnot : ∀ i, r i ≠ x) :
    tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) A x = 0 := by
  rw [tijdemanPeriodicFun_def]
  refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
  exact absurd ((int_emod_eq_iff_of_mem_Icc hx (hr_mem i)).mp heq).symm (hnot i)

private lemma periodicHarmonicSum_tijdemanPeriodicFun_div_gcd {m : ℕ} {q g : ℕ}
    (hq : 0 < q) (hg : 0 < g) (hdvd_q : g ∣ q)
    {r : Fin m → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q) (hdvd_r : ∀ i, g ∣ r i)
    {A : Fin m → ℂ} (hsumA : ∑ i : Fin m, A i = 0) :
    periodicHarmonicSum (tijdemanPeriodicFun (q / g) (fun i ↦ ((r i / g : ℕ) : ℤ)) A) =
      (g : ℂ) * periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) := by
  let q' : ℕ := q / g
  have hq_eq : g * q' = q := Nat.mul_div_cancel' hdvd_q
  have hq' : 0 < q' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq_eq; omega
  let r' : Fin m → ℕ := fun i ↦ r i / g
  have hr'_eq : ∀ i, g * r' i = r i := fun i ↦ Nat.mul_div_cancel' (hdvd_r i)
  have hr'_mem : ∀ i, r' i ∈ Finset.Icc 1 q' := fun i ↦ by
    rcases Finset.mem_Icc.mp (hr_mem i) with ⟨h1, h2⟩
    refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        have := hr'_eq i; rw [h0, mul_zero] at this; omega,
      Nat.le_of_mul_le_mul_left (by rw [hr'_eq i, hq_eq]; exact h2) hg⟩
  have hblock_eval : ∀ (q₀ : ℕ) (r₀ : Fin m → ℕ), (∀ i, r₀ i ∈ Finset.Icc 1 q₀) →
      ∀ n : ℕ, ∑ a ∈ Finset.Icc 1 q₀,
        tijdemanPeriodicFun q₀ (fun i ↦ (r₀ i : ℤ)) A a / ((q₀ * n + a : ℕ) : ℂ) =
      ∑ i : Fin m, A i / ((q₀ * n + r₀ i : ℕ) : ℂ) := fun q₀ r₀ hr₀ n ↦ by
    simp_rw [tijdemanPeriodicFun_def, Finset.sum_div]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (r₀ i)]
    · simp
    · intro a ha hne
      have hmod : (a : ℤ) % (q₀ : ℤ) ≠ (r₀ i : ℤ) % (q₀ : ℤ) :=
        fun h ↦ hne ((int_emod_eq_iff_of_mem_Icc ha (hr₀ i)).mp h)
      simp [hmod]
    · exact fun h ↦ absurd (hr₀ i) h
  rw [periodicHarmonicSum_eq_tsum_block hq (tijdemanPeriodicFun_add_period q _ A)
      (sum_tijdemanPeriodicFun_Icc_eq_zero hq _ hsumA),
    periodicHarmonicSum_eq_tsum_block hq' (tijdemanPeriodicFun_add_period q' _ A)
      (sum_tijdemanPeriodicFun_Icc_eq_zero hq' _ hsumA),
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hblock_eval q r hr_mem n, hblock_eval q' r' hr'_mem n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hden : ((q * n + r i : ℕ) : ℂ) = (g : ℂ) * ((q' * n + r' i : ℕ) : ℂ) := by
    rw [show q * n + r i = g * (q' * n + r' i) by rw [mul_add, ← mul_assoc, hq_eq, hr'_eq i],
      Nat.cast_mul]
  rw [hden, mul_div_assoc', mul_div_mul_left _ _ hgC]

private lemma exists_coprime_prog_fix_two_move_third {q d r₁ r₂ r₃ : ℕ}
    (hq : 0 < q) (hd_dvd_q : d ∣ q) (hd_r₁ : d ∣ r₁) (hd_r₂ : d ∣ r₂)
    (hcop_dr₃ : d.Coprime r₃) (htot : 2 ≤ q.totient / (q / d).totient) :
    ∃ k : ℕ, k.Coprime q ∧
      (k : ℤ) * (r₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD (q : ℤ)] ∧
      (k : ℤ) * (r₂ : ℤ) ≡ (r₂ : ℤ) [ZMOD (q : ℤ)] ∧
      ¬ (k : ℤ) * (r₃ : ℤ) ≡ (r₃ : ℤ) [ZMOD (q : ℤ)] := by
  let m : ℕ := q / d
  have hdm : d * m = q := Nat.mul_div_cancel' hd_dvd_q
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdm; omega
  have hm_dvd_q : m ∣ q := ⟨d, by rw [mul_comm, hdm]⟩
  have hqm : q / m = d := by rw [← hdm, Nat.mul_div_cancel _ hm_pos]
  let S : Finset ℕ := (Finset.range d).filter fun t ↦ (1 + t * m).Coprime q
  have hcard : S.card = q.totient / m.totient := by
    have hc := card_filter_range_coprime_add_mul_dvd hq hm_pos hm_dvd_q (Nat.coprime_one_left m)
    rwa [hqm] at hc
  have hcard_ge : 2 ≤ S.card := hcard ▸ htot
  have hne_sub : (S.erase 0).Nonempty := Finset.card_pos.mp <| by
    by_cases h0 : 0 ∈ S
    · rw [Finset.card_erase_of_mem h0]; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  obtain ⟨t, ht_er⟩ := hne_sub
  rcases Finset.mem_erase.mp ht_er with ⟨ht0, htS⟩
  rcases Finset.mem_filter.mp htS with ⟨ht_lt, hk_cop⟩
  replace ht_lt : t < d := Finset.mem_range.mp ht_lt
  have hdmZ : (d : ℤ) * (m : ℤ) = (q : ℤ) := by exact_mod_cast hdm
  have hfix : ∀ {r₀ : ℕ}, d ∣ r₀ →
      ((1 + t * m : ℕ) : ℤ) * (r₀ : ℤ) ≡ (r₀ : ℤ) [ZMOD (q : ℤ)] := by
    rintro _ ⟨u, rfl⟩
    refine Int.modEq_iff_dvd.mpr ⟨-((t : ℤ) * (u : ℤ)), ?_⟩
    push_cast; linear_combination -(t : ℤ) * (u : ℤ) * hdmZ
  refine ⟨1 + t * m, hk_cop, hfix hd_r₁, hfix hd_r₂, fun hmod₃ ↦ ?_⟩
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hmod₃
  have hdivN : q ∣ t * m * r₃ := Int.natCast_dvd_natCast.mp ⟨-z, by push_cast at hz ⊢; linarith⟩
  have hdm_dvd : m * d ∣ m * (t * r₃) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hdm.symm ▸ hdivN : d * m ∣ t * m * r₃)
  have hd_dvd_t : d ∣ t :=
    hcop_dr₃.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hm_pos hdm_dvd)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd_dvd_t
  omega

private lemma fin3_univ_eq {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    ({i₁, i₂, i₃} : Finset (Fin 3)) = Finset.univ :=
  Finset.eq_univ_of_card _ <| by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23, Fintype.card_fin]

private lemma fin3_cover_of_pairwise_ne {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (j : Fin 3) :
    j = i₁ ∨ j = i₂ ∨ j = i₃ := by
  have hj : j ∈ ({i₁, i₂, i₃} : Finset (Fin 3)) :=
    (fin3_univ_eq h12 h13 h23).symm ▸ Finset.mem_univ j
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hj

private lemma totient_ge_two_of_three_le {d : ℕ} (hd : 3 ≤ d) : 2 ≤ d.totient := by
  have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < d)
  omega

private lemma tijdemanPeriodicFun_mem_K {m : ℕ} {q : ℕ} {s : Fin m → ℤ} {A : Fin m → ℂ}
    {K : IntermediateField ℚ ℂ} (hAK : ∀ i, A i ∈ K) (a : ℕ) :
    tijdemanPeriodicFun q s A a ∈ K := by
  rw [tijdemanPeriodicFun_def]
  exact K.sum_mem fun i _ ↦ by split_ifs; exacts [hAK i, K.zero_mem]

private lemma three_point_move_one_contra {q : ℕ} (hq : 1 < q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0) (hAsum : ∑ i : Fin 3, A i = 0)
    (hAalg : ∀ i, IsAlgebraic ℚ (A i))
    {K : IntermediateField ℚ ℂ} (hAK : ∀ i, A i ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {k : ℕ} (hk : k.Coprime q)
    (hfix1 : (k : ℤ) * (r i₁ : ℤ) ≡ (r i₁ : ℤ) [ZMOD (q : ℤ)])
    (hfix2 : (k : ℤ) * (r i₂ : ℤ) ≡ (r i₂ : ℤ) [ZMOD (q : ℤ)])
    (hmove3 : ¬ (k : ℤ) * (r i₃ : ℤ) ≡ (r i₃ : ℤ) [ZMOD (q : ℤ)]) :
    False := by
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  let f : ℕ → ℂ := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A
  let kinv : ℕ := ((ZMod.unitOfCoprime k hk)⁻¹ : (ZMod q)ˣ).val.val
  let r₃' : ℕ := shiftResNat q ((kinv * r i₃ : ℕ) : ℤ)
  have hkr₃'_mod : (k : ℤ) * (r₃' : ℤ) ≡ (r i₃ : ℤ) [ZMOD (q : ℤ)] := by
    have hkinv_mul : (k : ZMod q) * (kinv : ZMod q) = 1 := by
      rw [show (k : ZMod q) = ((ZMod.unitOfCoprime k hk : (ZMod q)ˣ) : ZMod q) by
          rw [ZMod.coe_unitOfCoprime],
        show (kinv : ZMod q) = (((ZMod.unitOfCoprime k hk)⁻¹ : (ZMod q)ˣ) : ZMod q) by simp [kinv],
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hm2 : ((k * kinv : ℕ) : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr <|
      (ZMod.natCast_eq_natCast_iff (k * kinv) 1 q).mp (by push_cast; exact hkinv_mul)
    refine ((shiftResNat_modEq hq0 ((kinv * r i₃ : ℕ) : ℤ)).mul_left (k : ℤ)).trans ?_
    calc (k : ℤ) * ((kinv * r i₃ : ℕ) : ℤ)
      _ = ((k * kinv : ℕ) : ℤ) * (r i₃ : ℤ) := by push_cast; ring
      _ ≡ 1 * (r i₃ : ℤ) [ZMOD (q : ℤ)] := hm2.mul_right (r i₃ : ℤ)
      _ = (r i₃ : ℤ) := one_mul _
  let s' : Fin 3 → ℤ := fun j ↦ if j = i₃ then (r₃' : ℤ) else (r j : ℤ)
  have hs'_mod : ∀ j : Fin 3, (k : ℤ) * s' j ≡ (r j : ℤ) [ZMOD (q : ℤ)] := fun j ↦ by
    rcases fin3_cover_of_pairwise_ne h12 h13 h23 j with rfl | rfl | rfl
    · simpa [s', h13] using hfix1
    · simpa [s', h23] using hfix2
    · simpa [s'] using hkr₃'_mod
  have hcomp0 : periodicHarmonicSum (tijdemanPeriodicFun q s' A) = 0 := by
    rw [← periodicHarmonicSum_tijdemanPeriodicFun_comp_mul_eq hk hs'_mod A]
    exact periodicHarmonicSum_comp_mul_eq_zero hq hk (tijdemanPeriodicFun_add_period q _ A)
      (sum_tijdemanPeriodicFun_Icc_eq_zero hq0 _ hAsum)
      (fun a _ ↦ tijdemanPeriodicFun_mem_K hAK a)
      (fun a _ ↦ isAlgebraic_tijdemanPeriodicFun q _ hAalg a) hirr hzero
  have hdiff_eq : ∀ n : ℕ, f n - tijdemanPeriodicFun q s' A n =
      tijdemanPeriodicFun q ![(r i₃ : ℤ), (r₃' : ℤ)] ![A i₃, -A i₃] n := fun n ↦ by
    change tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A n - tijdemanPeriodicFun q s' A n = _
    rw [tijdemanPeriodicFun_def, tijdemanPeriodicFun_def, tijdemanPeriodicFun_def,
      ← Finset.sum_sub_distrib, Fin.sum_univ_two, Finset.sum_eq_single i₃]
    · change (if (n : ℤ) % (q : ℤ) = (r i₃ : ℤ) % (q : ℤ) then A i₃ else 0) -
          (if (n : ℤ) % (q : ℤ) = (if i₃ = i₃ then (r₃' : ℤ) else (r i₃ : ℤ)) % (q : ℤ) then A i₃
            else 0) =
        (if (n : ℤ) % (q : ℤ) = (r i₃ : ℤ) % (q : ℤ) then A i₃ else 0) +
          (if (n : ℤ) % (q : ℤ) = (r₃' : ℤ) % (q : ℤ) then -A i₃ else 0)
      simp only [↓reduceIte]; split_ifs <;> ring
    · intro j _ hji₃; simp [s', hji₃]
    · exact fun h ↦ absurd (Finset.mem_univ i₃) h
  have hsub0 : periodicHarmonicSum
      (tijdemanPeriodicFun q ![(r i₃ : ℤ), (r₃' : ℤ)] ![A i₃, -A i₃]) = 0 := by
    rw [periodicHarmonicSum_congr (fun n _ ↦ (hdiff_eq n).symm),
      periodicHarmonicSum_sub hq0 (tijdemanPeriodicFun_add_period q _ A)
        (tijdemanPeriodicFun_add_period q s' A) (sum_tijdemanPeriodicFun_Icc_eq_zero hq0 _ hAsum)
        (sum_tijdemanPeriodicFun_Icc_eq_zero hq0 s' hAsum),
      hzero, hcomp0, sub_zero]
  have hr₃'_ne : r i₃ ≠ r₃' := fun heq ↦ hmove3 (by rw [← heq] at hkr₃'_mod; exact hkr₃'_mod)
  exact periodicHarmonicSum_two_point_ne_zero hq (hr_mem i₃) (shiftResNat_mem_Icc hq0 _)
    hr₃'_ne (hAne i₃) hsub0

private lemma three_point_pair_gcd_contra {q : ℕ} (hq : 3 ≤ q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hgcd1 : ((r 0).gcd (r 1)).gcd ((r 2).gcd q) = 1)
    {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0) (hAsum : ∑ i : Fin 3, A i = 0)
    (hAalg : ∀ i, IsAlgebraic ℚ (A i))
    {K : IntermediateField ℚ ℂ} (hAK : ∀ i, A i ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (htot : 2 ≤ q.totient / (q / (((r i₁).gcd (r i₂)).gcd q)).totient) :
    False := by
  let d := ((r i₁).gcd (r i₂)).gcd q
  have hd_q : d ∣ q := Nat.gcd_dvd_right _ q
  have hd_1 : d ∣ r i₁ := (Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_left _ _)
  have hd_2 : d ∣ r i₂ := (Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_right _ _)
  have hcop_d3 : d.Coprime (r i₃) := Nat.eq_one_of_dvd_one <| by
    rw [← hgcd1]
    have hd_all : ∀ j : Fin 3, d.gcd (r i₃) ∣ r j := fun j ↦ by
      rcases fin3_cover_of_pairwise_ne h12 h13 h23 j with rfl | rfl | rfl
      · exact (Nat.gcd_dvd_left d _).trans hd_1
      · exact (Nat.gcd_dvd_left d _).trans hd_2
      · exact Nat.gcd_dvd_right d _
    exact Nat.dvd_gcd (Nat.dvd_gcd (hd_all 0) (hd_all 1))
      (Nat.dvd_gcd (hd_all 2) ((Nat.gcd_dvd_left d _).trans hd_q))
  obtain ⟨k, hk_cop, hk1, hk2, hk3⟩ :=
    exists_coprime_prog_fix_two_move_third (by omega : 0 < q) hd_q hd_1 hd_2 hcop_d3 htot
  exact three_point_move_one_contra (by omega : 1 < q) hr_mem hAne hAsum hAalg hAK hirr hzero
    h12 h13 h23 hk_cop hk1 hk2 hk3

private lemma three_point_pair_gcd_ge3_contra {q : ℕ} (hq : 3 ≤ q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hgcd1 : ((r 0).gcd (r 1)).gcd ((r 2).gcd q) = 1)
    {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0) (hAsum : ∑ i : Fin 3, A i = 0)
    (hAalg : ∀ i, IsAlgebraic ℚ (A i))
    {K : IntermediateField ℚ ℂ} (hAK : ∀ i, A i ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hd3 : 3 ≤ ((r i₁).gcd (r i₂)).gcd q) :
    False := by
  let d := ((r i₁).gcd (r i₂)).gcd q
  have hd_q : d ∣ q := Nat.gcd_dvd_right _ q
  have hle_tot : d.totient ≤ q.totient / (q / d).totient := by
    have := totient_div_ge_totient_div (Nat.div_dvd_of_dvd hd_q)
    rwa [Nat.div_div_self hd_q (by omega : q ≠ 0)] at this
  exact three_point_pair_gcd_contra hq hr_mem hgcd1 hAne hAsum hAalg hAK hirr hzero
    h12 h13 h23 (le_trans (totient_ge_two_of_three_le hd3) hle_tot)

private lemma three_point_no_unique_prime {q : ℕ} (hq : 1 < q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hr_inj : Function.Injective r) {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0)
    (hprimes : ∀ p ∈ q.primeFactors,
      ∑ x ∈ okadaNonUnits q,
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x p : ℂ) = 0)
    {p : ℕ} (hp : p ∈ q.primeFactors) (i : Fin 3)
    (hpi : p ∣ r i) (hpj : ∀ j : Fin 3, j ≠ i → ¬ p ∣ r j) :
    False := by
  have hq0 : 0 < q := by omega
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
  have hri_nonunit : r i ∈ okadaNonUnits q := by
    rcases Finset.mem_Icc.mp (hr_mem i) with ⟨h1, h2⟩
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq0) (Nat.dvd_gcd hpi hpq)
    have := hp_prime.two_le
    exact mem_okadaNonUnits.mpr ⟨h1, h2, by omega⟩
  have hsum_p := hprimes p hp
  rw [Finset.sum_eq_single (r i)] at hsum_p
  · rw [tijdemanPeriodicFun_injective_apply hr_mem hr_inj A i] at hsum_p
    have hw_pos := (okadaWeight_pos_iff (Finset.mem_Icc.mp (hr_mem i)).1 hp).mpr hpi
    exact hAne i ((mul_eq_zero.mp hsum_p).resolve_right (by exact_mod_cast hw_pos.ne'))
  · intro x hx hne_x
    have hxIcc : x ∈ Finset.Icc 1 q :=
      Finset.mem_Icc.mpr ⟨(mem_okadaNonUnits.mp hx).1, (mem_okadaNonUnits.mp hx).2.1⟩
    by_cases hrx : ∃ j : Fin 3, r j = x
    · obtain ⟨j, rfl⟩ := hrx
      have hw0 : okadaWeight q (r j) p = 0 := by
        by_contra hw_ne
        exact hpj j (fun h ↦ hne_x (congrArg r h))
          ((okadaWeight_pos_iff (Finset.mem_Icc.mp (hr_mem j)).1 hp).mp
            (lt_of_le_of_ne (okadaWeight_nonneg q (r j) p) (Ne.symm hw_ne)))
      rw [hw0, Rat.cast_zero, mul_zero]
    · push Not at hrx
      rw [tijdemanPeriodicFun_injective_eq_zero hr_mem A hxIcc hrx, zero_mul]
  · exact fun hnot ↦ absurd hri_nonunit hnot

private lemma three_point_rho_one_contra {q : ℕ} (hq : 3 ≤ q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hr_inj : Function.Injective r)
    (hgcd1 : ((r 0).gcd (r 1)).gcd ((r 2).gcd q) = 1)
    {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0) (hAsum : ∑ i : Fin 3, A i = 0)
    (hAalg : ∀ i, IsAlgebraic ℚ (A i))
    {K : IntermediateField ℚ ℂ} (hAK : ∀ i, A i ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0)
    (hprimes : ∀ p ∈ q.primeFactors,
      ∑ x ∈ okadaNonUnits q,
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x p : ℂ) = 0)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hnc1 : ¬ (r i₁).Coprime q) (hc3 : (r i₃).Coprime q) :
    False := by
  have hq0 : 0 < q := by omega
  let d := ((r i₁).gcd (r i₂)).gcd q
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hnc1
  have hpq_dvd : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right _ _)
  have hp_r1 : p ∣ r i₁ := hp_dvd.trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpq_dvd, hq0.ne'⟩
  have hp_r2 : p ∣ r i₂ := by
    by_contra hnot2
    refine three_point_no_unique_prime (by omega : 1 < q) hr_mem hr_inj hAne hprimes
      hpq i₁ hp_r1 fun j hj ↦ ?_
    rcases fin3_cover_of_pairwise_ne h12 h13 h23 j with rfl | rfl | rfl
    · exact absurd rfl hj
    · exact hnot2
    · exact fun h ↦ hp_prime.not_dvd_one (hc3 ▸ Nat.dvd_gcd h hpq_dvd)
  have hd_ge2 : 2 ≤ d := le_trans hp_prime.two_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq0) (Nat.dvd_gcd (Nat.dvd_gcd hp_r1 hp_r2) hpq_dvd))
  have hd_q : d ∣ q := Nat.gcd_dvd_right _ q
  rcases eq_or_lt_of_le hd_ge2 with hd2 | hd_gt2
  · have hd_eq2 : d = 2 := hd2.symm
    by_cases h4q : 4 ∣ q
    · have h2_qdiv2 : 2 ∣ q / 2 := by obtain ⟨u, hu⟩ := h4q; exact ⟨u, by omega⟩
      have htot2 : q.totient / (q / d).totient = 2 := by
        rw [hd_eq2]
        have hq_twice : q = 2 * (q / 2) := (Nat.mul_div_cancel' (hd_eq2 ▸ hd_q)).symm
        have htot_mul : q.totient = 2 * (q / 2).totient := by
          conv_lhs => rw [hq_twice]
          exact Nat.totient_mul_of_dvd h2_qdiv2
        rw [htot_mul, Nat.mul_div_cancel _ (Nat.totient_pos.mpr (by omega))]
      exact three_point_pair_gcd_contra hq hr_mem hgcd1 hAne hAsum hAalg hAK hirr hzero
        h12 h13 h23 (by change 2 ≤ q.totient / (q / d).totient; rw [htot2])
    · have h2q : 2 ∣ q := hd_eq2 ▸ hd_q
      have hv2_q : q.factorization 2 = 1 := by
        have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hq0.ne').mp h2q
        have : ¬ 2 ≤ q.factorization 2 := fun hle ↦
          h4q ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0.ne').mpr hle)
        omega
      have h2_r1 : 2 ∣ r i₁ := hd_eq2 ▸ (Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_left _ _)
      have h2_r2 : 2 ∣ r i₂ := hd_eq2 ▸ (Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_right _ _)
      have hw_eq : ∀ j : Fin 3, 2 ∣ r j → okadaWeight q (r j) 2 = 2 := fun j h2rj ↦ by
        have hrj_pos : 0 < r j := (Finset.mem_Icc.mp (hr_mem j)).1
        have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hrj_pos.ne').mp h2rj
        rw [okadaWeight_of_mem_fullValPrimes
          (mem_okadaFullValPrimes.mpr ⟨Nat.prime_two, h2q, hq0.ne', by omega⟩), hv2_q]
        norm_num
      have hmem_nu : ∀ j : Fin 3, 2 ∣ r j → r j ∈ okadaNonUnits q := fun j h2rj ↦ by
        rcases Finset.mem_Icc.mp (hr_mem j) with ⟨h1, h2⟩
        have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq0) (Nat.dvd_gcd h2rj h2q)
        exact mem_okadaNonUnits.mpr ⟨h1, h2, by omega⟩
      have hsum_2 := hprimes 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2q, hq0.ne'⟩)
      have hsub : ∑ x ∈ okadaNonUnits q,
            tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x 2 : ℂ) =
          ∑ x ∈ ({r i₁, r i₂} : Finset ℕ),
            tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x 2 : ℂ) := by
        refine (Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨hmem_nu i₁ h2_r1,
          Finset.singleton_subset_iff.mpr (hmem_nu i₂ h2_r2)⟩) fun x hx hnot ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hxIcc := Finset.mem_Icc.mpr
          ⟨(mem_okadaNonUnits.mp hx).1, (mem_okadaNonUnits.mp hx).2.1⟩
        have hnone : ∀ j : Fin 3, r j ≠ x := fun j ↦ by
          rcases fin3_cover_of_pairwise_ne h12 h13 h23 j with rfl | rfl | rfl
          · exact Ne.symm hnot.1
          · exact Ne.symm hnot.2
          · rintro rfl; have := (mem_okadaNonUnits.mp hx).2.2; rw [hc3] at this; omega
        rw [tijdemanPeriodicFun_injective_eq_zero hr_mem A hxIcc hnone, zero_mul]
      rw [hsub, Finset.sum_pair (fun h ↦ h12 (hr_inj h)),
        tijdemanPeriodicFun_injective_apply hr_mem hr_inj A i₁,
        tijdemanPeriodicFun_injective_apply hr_mem hr_inj A i₂,
        hw_eq i₁ h2_r1, hw_eq i₂ h2_r2] at hsum_2
      push_cast at hsum_2
      have hsum3 : A i₁ + A i₂ + A i₃ = 0 := by
        have hs := hAsum
        rw [← fin3_univ_eq h12 h13 h23, Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_pair h23] at hs
        linear_combination hs
      exact hAne i₃ (by linear_combination hsum3 - (1 / 2 : ℂ) * hsum_2)
  · exact three_point_pair_gcd_ge3_contra hq hr_mem hgcd1 hAne hAsum hAalg hAK hirr hzero
      h12 h13 h23 (by omega)

private lemma three_point_coprime_contradiction {q : ℕ} (hq : 3 ≤ q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hr_inj : Function.Injective r)
    (hgcd1 : ((r 0).gcd (r 1)).gcd ((r 2).gcd q) = 1)
    {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0) (hAsum : ∑ i : Fin 3, A i = 0)
    (hAalg : ∀ i, IsAlgebraic ℚ (A i))
    {K : IntermediateField ℚ ℂ} (hAK : ∀ i, A i ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0) :
    False := by
  have hq1 : 1 < q := by omega
  have hq0 : 0 < q := by omega
  let f : ℕ → ℂ := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A
  have hf_per := tijdemanPeriodicFun_add_period q (fun i ↦ (r i : ℤ)) A
  have hf_mean := sum_tijdemanPeriodicFun_Icc_eq_zero hq0 (fun i ↦ (r i : ℤ)) hAsum
  have hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K := fun a _ ↦ tijdemanPeriodicFun_mem_K hAK a
  have hhalg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a) :=
    fun a _ ↦ isAlgebraic_tijdemanPeriodicFun q _ hAalg a
  obtain ⟨_, hprimes⟩ :=
    (periodicHarmonicSum_eq_zero_iff_okada hq1 hf_per hf_mean hfK hhalg hirr).mp hzero
  have hrho2 : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (r i₁).Coprime q → (r i₂).Coprime q → ¬ (r i₃).Coprime q → False := by
    intro i₁ i₂ i₃ h12 h13 h23 hc1 hc2 hnc3
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hnc3
    have hpq_dvd : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right _ _)
    refine three_point_no_unique_prime hq1 hr_mem hr_inj hAne hprimes
      (Nat.mem_primeFactors.mpr ⟨hp_prime, hpq_dvd, hq0.ne'⟩) i₃
      (hp_dvd.trans (Nat.gcd_dvd_left _ _)) fun j hj ↦ ?_
    rcases fin3_cover_of_pairwise_ne h12 h13 h23 j with rfl | rfl | rfl
    · exact fun h ↦ hp_prime.not_dvd_one (hc1 ▸ Nat.dvd_gcd h hpq_dvd)
    · exact fun h ↦ hp_prime.not_dvd_one (hc2 ▸ Nat.dvd_gcd h hpq_dvd)
    · exact absurd rfl hj
  by_cases hc0 : (r 0).Coprime q <;> by_cases hc1 : (r 1).Coprime q <;>
    by_cases hc2 : (r 2).Coprime q
  · -- ρ = 3: all three coprime to q => Baker–Birch–Wirsing
    have hprop : ∀ x ∈ okadaProperDivisors q, f x = 0 := fun x hx ↦ by
      have hx_mem := Finset.mem_Icc.mpr
        ⟨(mem_okadaProperDivisors.mp hx).1, (mem_okadaProperDivisors.mp hx).2.1⟩
      have hxgcd := (mem_okadaProperDivisors.mp hx).2.2.1
      refine tijdemanPeriodicFun_injective_eq_zero hr_mem A hx_mem fun i hi ↦ ?_
      have hg1 : (r i).gcd q = 1 := by fin_cases i; exacts [hc0, hc1, hc2]
      rw [← hi, hg1] at hxgcd; omega
    exact periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors hq1 hf_per hf_mean hfK hhalg
      hirr ⟨r 0, by rw [tijdemanPeriodicFun_injective_apply hr_mem hr_inj A 0]; exact hAne 0⟩
      hprop hzero
  · exact hrho2 (by decide) (by decide) (by decide) hc0 hc1 hc2
  · exact hrho2 (by decide) (by decide) (by decide) hc0 hc2 hc1
  · exact three_point_rho_one_contra hq hr_mem hr_inj hgcd1 hAne hAsum hAalg hAK hirr hzero hprimes
      (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide) hc1 hc0
  · exact hrho2 (by decide) (by decide) (by decide) hc1 hc2 hc0
  · exact three_point_rho_one_contra hq hr_mem hr_inj hgcd1 hAne hAsum hAalg hAK hirr hzero hprimes
      (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide) hc0 hc1
  · exact three_point_rho_one_contra hq hr_mem hr_inj hgcd1 hAne hAsum hAalg hAK hirr hzero hprimes
      (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide) hc0 hc2
  · -- ρ = 0: none of r 0, r 1, r 2 is coprime to q
    have hpair_cop : ∀ (i₁ i₂ j₁ j₂ : Fin 3),
        ({i₁, i₂} ∪ {j₁, j₂} : Finset (Fin 3)) = Finset.univ →
        (((r i₁).gcd (r i₂)).gcd q).Coprime (((r j₁).gcd (r j₂)).gcd q) := by
      intro i₁ i₂ j₁ j₂ huniv
      refine Nat.eq_one_of_dvd_one ?_; rw [← hgcd1]
      have h1 := Nat.gcd_dvd_left (((r i₁).gcd (r i₂)).gcd q) (((r j₁).gcd (r j₂)).gcd q)
      have h2 := Nat.gcd_dvd_right (((r i₁).gcd (r i₂)).gcd q) (((r j₁).gcd (r j₂)).gcd q)
      have hall : ∀ k : Fin 3,
          (((r i₁).gcd (r i₂)).gcd q).gcd (((r j₁).gcd (r j₂)).gcd q) ∣ r k := fun k ↦ by
        have hk : k ∈ ({i₁, i₂} ∪ {j₁, j₂} : Finset (Fin 3)) := huniv.symm ▸ Finset.mem_univ k
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with (rfl | rfl) | (rfl | rfl)
        · exact h1.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        · exact h1.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
        · exact h2.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        · exact h2.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      exact Nat.dvd_gcd (Nat.dvd_gcd (hall 0) (hall 1))
        (Nat.dvd_gcd (hall 2) (h1.trans (Nat.gcd_dvd_right _ _)))
    have hex_dvd : ∀ i i₁ i₂ : Fin 3,
        i ≠ i₁ → i ≠ i₂ → i₁ ≠ i₂ → ¬ (r i).Coprime q →
        2 ≤ ((r i).gcd (r i₁)).gcd q ∨ 2 ≤ ((r i).gcd (r i₂)).gcd q := by
      intro i i₁ i₂ hi1 hi2 h12 hnc
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hnc
      have hp_q : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right _ _)
      have hp_ri : p ∣ r i := hp_dvd.trans (Nat.gcd_dvd_left _ _)
      have hp_or : p ∣ r i₁ ∨ p ∣ r i₂ := by
        by_contra hnot; push Not at hnot
        refine three_point_no_unique_prime hq1 hr_mem hr_inj hAne hprimes
          (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_q, hq0.ne'⟩) i hp_ri fun j hj ↦ ?_
        rcases fin3_cover_of_pairwise_ne hi1 hi2 h12 j with rfl | rfl | rfl
        · exact absurd rfl hj
        · exact hnot.1
        · exact hnot.2
      exact hp_or.imp
        (fun h1 ↦ le_trans hp_prime.two_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq0)
          (Nat.dvd_gcd (Nat.dvd_gcd hp_ri h1) hp_q)))
        (fun h2 ↦ le_trans hp_prime.two_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq0)
          (Nat.dvd_gcd (Nat.dvd_gcd hp_ri h2) hp_q)))
    let d₀₁ := ((r 0).gcd (r 1)).gcd q
    let d₀₂ := ((r 0).gcd (r 2)).gcd q
    let d₁₂ := ((r 1).gcd (r 2)).gcd q
    have hcop_not2 : ∀ {a b : ℕ}, a.Coprime b → 2 ≤ a → 2 ≤ b → 3 ≤ a ∨ 3 ≤ b := by
      intro a b hab ha hb; by_contra hlt; push Not at hlt
      rw [show a = 2 by omega, show b = 2 by omega] at hab; exact absurd hab (by decide)
    have hex_ge3 : 3 ≤ d₀₁ ∨ 3 ≤ d₀₂ ∨ 3 ≤ d₁₂ := by
      rcases hex_dvd 0 1 2 (by decide) (by decide) (by decide) hc0 with h01 | h02
      · rcases hex_dvd 2 0 1 (by decide) (by decide) (by decide) hc2 with h20 | h21
        · rcases hcop_not2 (hpair_cop 0 1 0 2 (by decide)) h01
            (by simpa [d₀₂, Nat.gcd_comm] using h20) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases hcop_not2 (hpair_cop 0 1 1 2 (by decide)) h01
            (by simpa [d₁₂, Nat.gcd_comm] using h21) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · rcases hex_dvd 1 0 2 (by decide) (by decide) (by decide) hc1 with h10 | h12
        · rcases hcop_not2 (hpair_cop 0 1 0 2 (by decide))
            (by simpa [d₀₁, Nat.gcd_comm] using h10) h02 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (hcop_not2 (hpair_cop 0 2 1 2 (by decide)) h02 h12)
    rcases hex_ge3 with h3_01 | h3_02 | h3_12
    · exact three_point_pair_gcd_ge3_contra hq hr_mem hgcd1 hAne hAsum hAalg hAK hirr hzero
        (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide) h3_01
    · exact three_point_pair_gcd_ge3_contra hq hr_mem hgcd1 hAne hAsum hAalg hAK hirr hzero
        (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide) h3_02
    · exact three_point_pair_gcd_ge3_contra hq hr_mem hgcd1 hAne hAsum hAalg hAK hirr hzero
        (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide) h3_12

/-- **Three-point periodic harmonic non-vanishing**: let `1 < q`, let `r : Fin 3 → ℕ` be injective
with `r i ∈ Finset.Icc 1 q`, and let `A : Fin 3 → ℂ` be algebraic-valued with `∀ i, A i ≠ 0` and
`∑ i, A i = 0`. If `Polynomial.cyclotomic q K` is irreducible over a subfield `K ⊆ ℂ` containing
`A 0, A 1, A 2` (in particular over `ℚ(A 0, A 1, A 2)`), then
`periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) ≠ 0`. -/
theorem periodicHarmonicSum_three_point_ne_zero_of_subfield {q : ℕ} (hq : 1 < q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hr_inj : Function.Injective r)
    {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0) (hAsum : ∑ i : Fin 3, A i = 0)
    (hAalg : ∀ i, IsAlgebraic ℚ (A i))
    {K : IntermediateField ℚ ℂ} (hAK : ∀ i, A i ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K)) :
    periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) ≠ 0 := by
  intro hzero
  have hq0 : 0 < q := by omega
  let g : ℕ := ((r 0).gcd (r 1)).gcd ((r 2).gcd q)
  have hg_q : g ∣ q := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_q hq0
  have hg_r : ∀ i : Fin 3, g ∣ r i := fun i ↦ by
    fin_cases i
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  let q' : ℕ := q / g
  let r' : Fin 3 → ℕ := fun i ↦ r i / g
  have hq_eq : g * q' = q := Nat.mul_div_cancel' hg_q
  have hr_eq : ∀ i, g * r' i = r i := fun i ↦ Nat.mul_div_cancel' (hg_r i)
  have hr'_inj : Function.Injective r' := fun i j hij ↦
    hr_inj (by rw [← hr_eq i, ← hr_eq j, hij])
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq_eq; omega
  have hr'_mem : ∀ i, r' i ∈ Finset.Icc 1 q' := fun i ↦ by
    rcases Finset.mem_Icc.mp (hr_mem i) with ⟨h1, h2⟩
    refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        have := hr_eq i; rw [h0, mul_zero] at this; omega,
      Nat.le_of_mul_le_mul_left (by rw [hr_eq i, hq_eq]; exact h2) hg_pos⟩
  have hq'_ge3 : 3 ≤ q' := by
    have hcard : (Finset.image r' Finset.univ).card ≤ (Finset.Icc 1 q').card :=
      Finset.card_le_card fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hr'_mem i
    rw [Finset.card_image_of_injective _ hr'_inj, Finset.card_univ, Fintype.card_fin,
      Nat.card_Icc] at hcard
    omega
  have hgcd1 : ((r' 0).gcd (r' 1)).gcd ((r' 2).gcd q') = 1 := by
    let u := ((r' 0).gcd (r' 1)).gcd ((r' 2).gcd q')
    have hu_dvd_g : g * u ∣ g := by
      refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ ?_)
      · rw [← hr_eq 0]
        exact Nat.mul_dvd_mul_left g ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      · rw [← hr_eq 1]
        exact Nat.mul_dvd_mul_left g ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      · rw [← hr_eq 2]
        exact Nat.mul_dvd_mul_left g ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      · rw [← hq_eq]
        exact Nat.mul_dvd_mul_left g ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left hg_pos (by simpa using hu_dvd_g))
  exact three_point_coprime_contradiction hq'_ge3 hr'_mem hr'_inj hgcd1 hAne hAsum hAalg hAK
    (cyclotomic_irreducible_of_dvd hq'_pos ⟨g, by rw [mul_comm, hq_eq]⟩ hirr)
    (by rw [periodicHarmonicSum_tijdemanPeriodicFun_div_gcd hq0 hg_pos hg_q hr_mem hg_r hAsum,
      hzero, mul_zero])

/-- **Three-point periodic harmonic non-vanishing** over `ℚ(A 0, A 1, A 2)`: for `1 < q`,
`r : Fin 3 → ℕ` injective with `r i ∈ Finset.Icc 1 q`, and algebraic `A : Fin 3 → ℂ` with
`∀ i, A i ≠ 0`, `∑ i, A i = 0`, and
`Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range A))` irreducible,
`periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) ≠ 0`. -/
theorem periodicHarmonicSum_three_point_ne_zero {q : ℕ} (hq : 1 < q)
    {r : Fin 3 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    (hr_inj : Function.Injective r)
    {A : Fin 3 → ℂ} (hAne : ∀ i, A i ≠ 0) (hAsum : ∑ i : Fin 3, A i = 0)
    (hAalg : ∀ i, IsAlgebraic ℚ (A i))
    (hirr : Irreducible (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range A)))) :
    periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) ≠ 0 :=
  periodicHarmonicSum_three_point_ne_zero_of_subfield hq hr_mem hr_inj hAne hAsum hAalg
    (fun i ↦ IntermediateField.subset_adjoin ℚ (Set.range A) ⟨i, rfl⟩) hirr

/-! ### Saradha–Tijdeman Degree-Three Theorem (2003) -/

private lemma tijdemanPeriodicFun_three_collapse_two {q : ℕ}
    {r : Fin 3 → ℕ} {A : Fin 3 → ℂ} (hsum : ∑ i : Fin 3, A i = 0)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hr12 : r i₁ = r i₂) (n : ℕ) :
    tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A n =
      tijdemanPeriodicFun q ![(r i₃ : ℤ), (r i₁ : ℤ)] ![A i₃, -A i₃] n := by
  have hs := hsum
  rw [← fin3_univ_eq h12 h13 h23, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hs
  rw [tijdemanPeriodicFun_def, tijdemanPeriodicFun_def, Fin.sum_univ_two,
    ← fin3_univ_eq h12 h13 h23, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hr12]
  change (if (n : ℤ) % (q : ℤ) = (r i₂ : ℤ) % (q : ℤ) then A i₁ else 0) +
      ((if (n : ℤ) % (q : ℤ) = (r i₂ : ℤ) % (q : ℤ) then A i₂ else 0) +
        (if (n : ℤ) % (q : ℤ) = (r i₃ : ℤ) % (q : ℤ) then A i₃ else 0)) =
    (if (n : ℤ) % (q : ℤ) = (r i₃ : ℤ) % (q : ℤ) then A i₃ else 0) +
      (if (n : ℤ) % (q : ℤ) = (r i₂ : ℤ) % (q : ℤ) then -A i₃ else 0)
  split_ifs <;> first | linear_combination hs | ring

private lemma tijdemanPeriodicFun_three_one_zero {q : ℕ}
    {r : Fin 3 → ℕ} {A : Fin 3 → ℂ} (hsum : ∑ i : Fin 3, A i = 0)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hA3 : A i₃ = 0) (n : ℕ) :
    tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A n =
      tijdemanPeriodicFun q ![(r i₁ : ℤ), (r i₂ : ℤ)] ![A i₁, -A i₁] n := by
  have hs := hsum
  rw [← fin3_univ_eq h12 h13 h23, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23, hA3, add_zero] at hs
  rw [tijdemanPeriodicFun_def, tijdemanPeriodicFun_def, Fin.sum_univ_two,
    ← fin3_univ_eq h12 h13 h23, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hA3]
  change (if (n : ℤ) % (q : ℤ) = (r i₁ : ℤ) % (q : ℤ) then A i₁ else 0) +
      ((if (n : ℤ) % (q : ℤ) = (r i₂ : ℤ) % (q : ℤ) then A i₂ else 0) +
        (if (n : ℤ) % (q : ℤ) = (r i₃ : ℤ) % (q : ℤ) then (0 : ℂ) else 0)) =
    (if (n : ℤ) % (q : ℤ) = (r i₁ : ℤ) % (q : ℤ) then A i₁ else 0) +
      (if (n : ℤ) % (q : ℤ) = (r i₂ : ℤ) % (q : ℤ) then -A i₁ else 0)
  split_ifs <;> first | linear_combination hs | ring

/-- **Saradha–Tijdeman degree-three theorem (2003)**: for `0 < q`, algebraic numbers `α, β` not
both zero, pairwise distinct integers `s : Fin 3 → ℤ` with `q * n + s i ≠ 0` for all `n : ℕ`, and
`Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β} : Set ℂ))` irreducible, the rational
series `∑' n : ℕ, (α * n + β) / ∏ i : Fin 3, (q * n + s i)` is transcendental over `ℚ` if and
only if:
1. `s 0, s 1, s 2` do not all lie in the same residue class modulo `q`;
2. if `α * s 2 = β * q`, then `¬ s 0 ≡ s 1 [ZMOD q]`;
3. if `α * s 1 = β * q`, then `¬ s 0 ≡ s 2 [ZMOD q]`;
4. if `α * s 0 = β * q`, then `¬ s 1 ≡ s 2 [ZMOD q]`. -/
theorem transcendental_tsum_degThree_iff {q : ℕ} (hq : 0 < q) {α β : ℂ}
    (hαβ : α ≠ 0 ∨ β ≠ 0) (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hirr : Irreducible (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β} : Set ℂ))))
    {s : Fin 3 → ℤ} (hs : Function.Injective s)
    (hne : ∀ (n : ℕ) (i : Fin 3), (q : ℤ) * (n : ℤ) + s i ≠ 0) :
    Transcendental ℚ (∑' n : ℕ,
      (α * (n : ℂ) + β) / ∏ i : Fin 3, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) ↔
      (¬ (s 0 ≡ s 1 [ZMOD (q : ℤ)] ∧ s 1 ≡ s 2 [ZMOD (q : ℤ)])) ∧
        (α * (s 2 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 1 [ZMOD (q : ℤ)]) ∧
        (α * (s 1 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 2 [ZMOD (q : ℤ)]) ∧
        (α * (s 0 : ℂ) = β * (q : ℂ) → ¬ s 1 ≡ s 2 [ZMOD (q : ℤ)]) := by
  let P : ℂ[X] := Polynomial.C α * Polynomial.X + Polynomial.C β
  have hP_le1 : P.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by compute_degree!) (by simp))
  have hP_deg : P = 0 ∨ (2 ≤ 3 ∧ P.natDegree ≤ 3 - 2) := Or.inr ⟨by omega, hP_le1⟩
  have hP_coeff : ∀ k : ℕ, IsAlgebraic ℚ (P.coeff k) := fun k ↦ by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    rcases k with _ | _ | k
    · simpa using hβ
    · simpa using hα
    · simp [isAlgebraic_zero]
  let A : Fin 3 → ℂ := lagrangePartialFractionCoeff q s P
  have hAsum : ∑ i : Fin 3, A i = 0 :=
    sum_lagrangePartialFractionCoeff_eq_zero_of_natDegree_le hq hs hP_deg
  have hAalg : ∀ i : Fin 3, IsAlgebraic ℚ (A i) := isAlgebraic_lagrangePartialFractionCoeff hP_coeff
  have hLHS : (∑' n : ℕ, (α * (n : ℂ) + β) / ∏ i : Fin 3, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) =
      ∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin 3, ((q : ℂ) * (n : ℂ) + (s i : ℂ)) :=
    tsum_congr fun n ↦ by simp [P]
  rw [hLHS, tsum_eval_div_prod_eq_tijdemanShift_add_periodicHarmonicSum hq hs hne hP_deg,
    transcendental_add_algebraic_iff (isAlgebraic_tijdemanShift q s hAalg)]
  let r : Fin 3 → ℕ := fun i ↦ shiftResNat q (s i)
  have hr_mem : ∀ i : Fin 3, r i ∈ Finset.Icc 1 q := fun i ↦ shiftResNat_mem_Icc hq (s i)
  have hr_iff : ∀ i j : Fin 3, r i = r j ↔ s i ≡ s j [ZMOD (q : ℤ)] :=
    fun i j ↦ shiftResNat_eq_iff_modEq hq (s i) (s j)
  rw [periodicHarmonicSum_congr fun n _ ↦ tijdemanPeriodicFun_eq_shiftResNat hq s A n]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hAi_zero_iff : ∀ i : Fin 3, A i = 0 ↔ α * (s i : ℂ) = β * (q : ℂ) := fun i ↦ by
    have hden : ∏ j ∈ Finset.univ.erase i, ((s j : ℂ) - (s i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun h ↦
        (Finset.mem_erase.mp hj).1 (hs (Int.cast_injective h))
    simp only [A, lagrangePartialFractionCoeff_def, div_eq_zero_iff, hden, or_false, P,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine ⟨fun h ↦ ?_, fun h ↦ by field_simp [hqC]; linear_combination -h⟩
    have hmul := congrArg (· * (q : ℂ)) h
    simp only [zero_mul, add_mul] at hmul
    rw [show α * (-(s i : ℂ) / (q : ℂ)) * (q : ℂ) = -α * (s i : ℂ) by field_simp [hqC]] at hmul
    linear_combination -hmul
  have hat_most_one_zero : ∀ i j : Fin 3, A i = 0 → A j = 0 → i = j := by
    intro i j hi hj; rw [hAi_zero_iff] at hi hj; by_contra hij
    have hα0 : α = 0 := (mul_eq_zero.mp (by linear_combination hi - hj :
      α * ((s i : ℂ) - (s j : ℂ)) = 0)).resolve_right
      (sub_ne_zero.mpr fun h ↦ hij (hs (Int.cast_injective h)))
    have hβ0 : β = 0 :=
      (mul_eq_zero.mp (by rw [hα0, zero_mul] at hi; exact hi.symm)).resolve_right hqC
    exact hαβ.elim (· hα0) (· hβ0)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β} : Set ℂ)
  have hAK : ∀ i : Fin 3, A i ∈ K := fun i ↦ by
    have hP_lt : P.degree < (3 : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : P.natDegree < 3))
    have hmem : A i ∈ IntermediateField.adjoin ℚ (Set.range P.coeff) :=
      (adjoin_range_lagrangePartialFractionCoeff_eq hq hs hP_lt) ▸
        IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    refine IntermediateField.adjoin_le_iff.mpr ?_ hmem
    rintro _ ⟨k, rfl⟩
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    rcases k with _ | _ | k
    · simpa using IntermediateField.subset_adjoin ℚ ({α, β} : Set ℂ) (by simp)
    · simpa using IntermediateField.subset_adjoin ℚ ({α, β} : Set ℂ) (by simp)
    · simp [K.zero_mem]
  have htr_zero_pair : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      Transcendental ℚ (periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A)) →
      α * (s i₃ : ℂ) = β * (q : ℂ) → ¬ s i₁ ≡ s i₂ [ZMOD (q : ℤ)] := by
    intro i₁ i₂ i₃ h12 h13 h23 htr hA3 hmod
    rw [periodicHarmonicSum_congr fun n _ ↦
        tijdemanPeriodicFun_three_one_zero hAsum h12 h13 h23 ((hAi_zero_iff i₃).mpr hA3) n,
      (hr_iff i₁ i₂).mpr hmod,
      periodicHarmonicSum_two_point_eq hq (hr_mem i₂) (hr_mem i₂) (A i₁)] at htr
    simp only [sub_self, tsum_zero] at htr
    exact htr isAlgebraic_zero
  constructor
  · intro htr
    refine ⟨?_, htr_zero_pair (by decide) (by decide) (by decide) htr,
      htr_zero_pair (by decide) (by decide) (by decide) htr,
      htr_zero_pair (by decide) (by decide) (by decide) htr⟩
    rintro ⟨h01, h12⟩
    have hr01 : r 0 = r 1 := (hr_iff 0 1).mpr h01
    have hr02 : r 0 = r 2 := (hr_iff 0 2).mpr (h01.trans h12)
    have hall : ∀ n : ℕ, tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A n = 0 := fun n ↦ by
      rw [tijdemanPeriodicFun_def, Fin.sum_univ_three]
      change (if (n : ℤ) % (q : ℤ) = (r 0 : ℤ) % (q : ℤ) then A 0 else 0) +
        (if (n : ℤ) % (q : ℤ) = (r 1 : ℤ) % (q : ℤ) then A 1 else 0) +
        (if (n : ℤ) % (q : ℤ) = (r 2 : ℤ) % (q : ℤ) then A 2 else 0) = 0
      rw [← hr01, ← hr02]
      have hs3 : A 0 + A 1 + A 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hAsum
      split_ifs; exacts [hs3, by ring]
    rw [periodicHarmonicSum_congr (fun n _ ↦ hall n), periodicHarmonicSum_zero] at htr
    exact htr isAlgebraic_zero
  · rintro ⟨hnot_all, hc2, hc1, hc0⟩
    have hq1 : 1 < q := by
      by_contra hle; obtain rfl : q = 1 := by omega
      exact hnot_all ⟨Int.modEq_one, Int.modEq_one⟩
    let f := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A
    suffices hne0 : periodicHarmonicSum f ≠ 0 by
      exact (eq_zero_or_transcendental_periodicHarmonicSum hq1
        (tijdemanPeriodicFun_add_period q _ A) (sum_tijdemanPeriodicFun_Icc_eq_zero hq _ hAsum)
        (fun a _ ↦ isAlgebraic_tijdemanPeriodicFun q _ hAalg a)).resolve_left hne0
    have hne_one_zero : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        A i₃ = 0 → r i₁ ≠ r i₂ → periodicHarmonicSum f ≠ 0 := by
      intro i₁ i₂ i₃ h12 h13 h23 hA3 hr12
      rw [periodicHarmonicSum_congr fun n _ ↦
        tijdemanPeriodicFun_three_one_zero hAsum h12 h13 h23 hA3 n]
      exact periodicHarmonicSum_two_point_ne_zero hq1 (hr_mem i₁) (hr_mem i₂) hr12
        (fun h ↦ h13 (hat_most_one_zero i₁ i₃ h hA3))
    have hne_collapse : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        (∀ i, A i ≠ 0) → r i₁ = r i₂ → r i₃ ≠ r i₁ → periodicHarmonicSum f ≠ 0 := by
      intro i₁ i₂ i₃ h12 h13 h23 hAne hr12 hr31
      rw [periodicHarmonicSum_congr fun n _ ↦
        tijdemanPeriodicFun_three_collapse_two hAsum h12 h13 h23 hr12 n]
      exact periodicHarmonicSum_two_point_ne_zero hq1 (hr_mem i₃) (hr_mem i₁) hr31 (hAne i₃)
    by_cases hexA0 : ∃ i : Fin 3, A i = 0
    · obtain ⟨i₀, hi₀⟩ := hexA0
      fin_cases i₀
      · exact hne_one_zero (by decide) (by decide) (by decide) hi₀
          (fun h ↦ hc0 ((hAi_zero_iff 0).mp hi₀) ((hr_iff 1 2).mp h))
      · exact hne_one_zero (by decide) (by decide) (by decide) hi₀
          (fun h ↦ hc1 ((hAi_zero_iff 1).mp hi₀) ((hr_iff 0 2).mp h))
      · exact hne_one_zero (by decide) (by decide) (by decide) hi₀
          (fun h ↦ hc2 ((hAi_zero_iff 2).mp hi₀) ((hr_iff 0 1).mp h))
    · push Not at hexA0
      by_cases hr01 : r 0 = r 1
      · exact hne_collapse (by decide) (by decide) (by decide) hexA0 hr01 fun h ↦
          hnot_all ⟨(hr_iff 0 1).mp hr01, (hr_iff 1 2).mp (hr01.symm.trans h.symm)⟩
      · by_cases hr02 : r 0 = r 2
        · exact hne_collapse (by decide) (by decide) (by decide) hexA0 hr02 (Ne.symm hr01)
        · by_cases hr12 : r 1 = r 2
          · exact hne_collapse (by decide) (by decide) (by decide) hexA0 hr12 hr01
          · have hr_inj : Function.Injective r := fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;>
                first | rfl | exact absurd hij hr01 | exact absurd hij hr02 |
                  exact absurd hij.symm hr01 | exact absurd hij hr12 |
                  exact absurd hij.symm hr02 | exact absurd hij.symm hr12
            exact periodicHarmonicSum_three_point_ne_zero_of_subfield
              hq1 hr_mem hr_inj hexA0 hAsum hAalg hAK hirr

/-- Forward implication of the **Saradha–Tijdeman degree-three theorem (2003)**. -/
theorem transcendental_tsum_degThree {q : ℕ} (hq : 0 < q) {α β : ℂ}
    (hαβ : α ≠ 0 ∨ β ≠ 0) (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hirr : Irreducible (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β} : Set ℂ))))
    {s : Fin 3 → ℤ} (hs : Function.Injective s)
    (hne : ∀ (n : ℕ) (i : Fin 3), (q : ℤ) * (n : ℤ) + s i ≠ 0)
    (hnot_all : ¬ (s 0 ≡ s 1 [ZMOD (q : ℤ)] ∧ s 1 ≡ s 2 [ZMOD (q : ℤ)]))
    (hc2 : α * (s 2 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 1 [ZMOD (q : ℤ)])
    (hc1 : α * (s 1 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 2 [ZMOD (q : ℤ)])
    (hc0 : α * (s 0 : ℂ) = β * (q : ℂ) → ¬ s 1 ≡ s 2 [ZMOD (q : ℤ)]) :
    Transcendental ℚ (∑' n : ℕ,
      (α * (n : ℂ) + β) / ∏ i : Fin 3, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) :=
  (transcendental_tsum_degThree_iff hq hαβ hα hβ hirr hs hne).mpr ⟨hnot_all, hc2, hc1, hc0⟩

end PaperLib.NumberTheory
