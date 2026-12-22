module

public import PaperLib.NumberTheory.GaussSum.HigherDedekindSum

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Rademacher's Cocycle Law, Dieter's Three-Term Relation, and Dedekind-Sum Equality Criteria

This module establishes Rademacher's cocycle composition law for `GaussSum.rademacherPhi` and
`GaussSum.rademacherPhiInt` on $\mathrm{SL}_2(\mathbb{Z})$, derives Dieter's three-term relation
for classical Dedekind sums, and proves Girstmair's integrality difference criterion, Rademacher's
vanishing lemma for $c^2 \equiv -1 \pmod{b}$, and the $2^r$ upper bound on equal Dedekind-sum
counts at square-free moduli.

## Main declarations

- `GaussSum.rademacherPhi_mul_T`, `GaussSum.rademacherPhi_mul_T_inv`,
  `GaussSum.rademacherPhi_mul_S`, `GaussSum.rademacherPhi_mul`, `GaussSum.rademacherPhiInt_mul`:
  generator shift laws and Rademacher's composition formula
  $\Phi(A B) = \Phi(A) + \Phi(B) - 3\,\mathrm{sign}\bigl(c(A)\,c(B)\,c(A B)\bigr)$ on
  $\mathrm{SL}_2(\mathbb{Z})$.
- `GaussSum.twelve_mul_dedekindSum_three_term`,
  `GaussSum.twelve_mul_dedekindSum_three_term_natAbs`: Dieter's three-term relation for
  $12\,s(A, B) = 12\,s(C, D) + 12\,s(R, Q) + \frac{B^2 + D^2 + Q^2}{B D Q} - 3$.
- `GaussSum.twelve_mul_dedekindSum_sub_mem_int_iff`: Jabuka–Robins–Wang / Girstmair integrality
  criterion $12\,s(c, b) - 12\,s(d, b) \in \mathbb{Z} \iff b \mid (c - d)(c d - 1)$.
- `GaussSum.dedekindSum_eq_zero_of_sq_modEq_neg_one`: Rademacher's vanishing criterion
  $c^2 \equiv -1 \pmod{b} \implies s(c, b) = 0$.
- `GaussSum.card_dedekindSum_eq_le_two_pow`: upper bound $N(c, b) \le 2^{\omega(b)}$ for
  square-free moduli $b$.

## References

* Kurt Girstmair, *On the equality of Dedekind sums*, arXiv:2102.06374 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix
open scoped MatrixGroups

namespace GaussSum

section PrivateHelpers

private lemma sl_det_eq_one (A : SL(2, ℤ)) : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact A.property

private lemma mul_T_entries (A : SL(2, ℤ)) :
    (A * ModularGroup.T : SL(2, ℤ)).val 0 0 = A.val 0 0 ∧
      (A * ModularGroup.T : SL(2, ℤ)).val 0 1 = A.val 0 0 + A.val 0 1 ∧
      (A * ModularGroup.T : SL(2, ℤ)).val 1 0 = A.val 1 0 ∧
      (A * ModularGroup.T : SL(2, ℤ)).val 1 1 = A.val 1 0 + A.val 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_T_inv_entries (A : SL(2, ℤ)) :
    (A * ModularGroup.T⁻¹ : SL(2, ℤ)).val 0 0 = A.val 0 0 ∧
      (A * ModularGroup.T⁻¹ : SL(2, ℤ)).val 0 1 = -A.val 0 0 + A.val 0 1 ∧
      (A * ModularGroup.T⁻¹ : SL(2, ℤ)).val 1 0 = A.val 1 0 ∧
      (A * ModularGroup.T⁻¹ : SL(2, ℤ)).val 1 1 = -A.val 1 0 + A.val 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_S_entries (A : SL(2, ℤ)) :
    (A * ModularGroup.S : SL(2, ℤ)).val 0 0 = A.val 0 1 ∧
      (A * ModularGroup.S : SL(2, ℤ)).val 0 1 = -A.val 0 0 ∧
      (A * ModularGroup.S : SL(2, ℤ)).val 1 0 = A.val 1 1 ∧
      (A * ModularGroup.S : SL(2, ℤ)).val 1 1 = -A.val 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_entries (A B : SL(2, ℤ)) :
    (A * B : SL(2, ℤ)).val 1 0 = A.val 1 0 * B.val 0 0 + A.val 1 1 * B.val 1 0 ∧
      (A * B : SL(2, ℤ)).val 1 1 = A.val 1 0 * B.val 0 1 + A.val 1 1 * B.val 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sign_mul_sign_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    (x.sign : ℚ) * (x.sign : ℚ) = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  · rw [Int.sign_eq_one_of_pos h]; norm_num

private lemma int_sign_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : x.sign * x.sign = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;>
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]

private lemma sign_cocycle_identity {c₂ d₂ c₃ d₃ : ℤ} (h₂ : c₂ ≠ 0 ∨ d₂ ≠ 0)
    (h₃ : c₃ ≠ 0 ∨ d₃ ≠ 0) :
    ((d₂ * c₃ - c₂ * d₃) * c₂ * c₃).sign + (c₃ * d₃).sign - (c₂ * d₂).sign =
      ((d₂ * c₃ - c₂ * d₃) * d₂ * d₃).sign := by
  set c₁ := d₂ * c₃ - c₂ * d₃
  rcases eq_or_ne c₂ 0 with rfl | hc₂
  · have hd₂ : d₂ ≠ 0 := h₂.resolve_left (by simp)
    have hc₁ : c₁ = d₂ * c₃ := by simp [c₁]
    simp only [mul_zero, zero_mul, Int.sign_zero, zero_add, sub_zero, hc₁, Int.sign_mul]
    linear_combination -(c₃.sign * d₃.sign) * int_sign_sq_of_ne_zero hd₂
  rcases eq_or_ne d₂ 0 with rfl | hd₂
  · have hc₁ : c₁ = -(c₂ * d₃) := by simp [c₁]
    simp only [mul_zero, Int.sign_zero, sub_zero, zero_mul, hc₁, Int.sign_mul, Int.sign_neg]
    linear_combination -(c₃.sign * d₃.sign) * int_sign_sq_of_ne_zero hc₂
  rcases eq_or_ne c₃ 0 with rfl | hc₃
  · have hd₃ : d₃ ≠ 0 := h₃.resolve_left (by simp)
    have hc₁ : c₁ = -(c₂ * d₃) := by simp [c₁]
    simp only [mul_zero, Int.sign_zero, zero_mul, add_zero, zero_sub, hc₁, Int.sign_mul,
      Int.sign_neg]
    linear_combination (c₂.sign * d₂.sign) * int_sign_sq_of_ne_zero hd₃
  rcases eq_or_ne d₃ 0 with rfl | hd₃
  · have hc₁ : c₁ = d₂ * c₃ := by simp [c₁]
    simp only [mul_zero, Int.sign_zero, add_zero, hc₁, Int.sign_mul]
    linear_combination (c₂.sign * d₂.sign) * int_sign_sq_of_ne_zero hc₃
  have hid1 : c₁ * d₂ * d₃ = (c₃ * d₃) * d₂ ^ 2 - (c₂ * d₂) * d₃ ^ 2 := by dsimp [c₁]; ring
  have hid2 : c₁ * c₂ * c₃ = (c₂ * d₂) * c₃ ^ 2 - (c₃ * d₃) * c₂ ^ 2 := by dsimp [c₁]; ring
  have hd₂_sq : 0 < d₂ ^ 2 := sq_pos_of_ne_zero hd₂
  have hd₃_sq : 0 < d₃ ^ 2 := sq_pos_of_ne_zero hd₃
  have hc₂_sq : 0 < c₂ ^ 2 := sq_pos_of_ne_zero hc₂
  have hc₃_sq : 0 < c₃ ^ 2 := sq_pos_of_ne_zero hc₃
  rcases lt_or_gt_of_ne (mul_ne_zero hc₂ hd₂) with hu | hu <;>
    rcases lt_or_gt_of_ne (mul_ne_zero hc₃ hd₃) with hv | hv
  · rw [Int.sign_eq_neg_one_of_neg hu, Int.sign_eq_neg_one_of_neg hv]
    have hpos : 0 < (c₂ * c₃) * (d₂ * d₃) := by nlinarith
    have hmul : (c₂ * c₃).sign = (d₂ * d₃).sign := by
      rcases lt_or_gt_of_ne (mul_ne_zero hc₂ hc₃) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (mul_ne_zero hd₂ hd₃) with h2 | h2
      · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]
      · nlinarith
      · nlinarith
      · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
    simp only [Int.sign_mul]
    have hmul' : c₂.sign * c₃.sign = d₂.sign * d₃.sign := by
      simpa only [Int.sign_mul] using hmul
    linear_combination c₁.sign * hmul'
  · have hpos : 0 < c₁ * d₂ * d₃ := by rw [hid1]; nlinarith
    have hneg : c₁ * c₂ * c₃ < 0 := by rw [hid2]; nlinarith
    rw [Int.sign_eq_neg_one_of_neg hneg, Int.sign_eq_one_of_pos hv,
      Int.sign_eq_neg_one_of_neg hu, Int.sign_eq_one_of_pos hpos]; ring
  · have hneg : c₁ * d₂ * d₃ < 0 := by rw [hid1]; nlinarith
    have hpos : 0 < c₁ * c₂ * c₃ := by rw [hid2]; nlinarith
    rw [Int.sign_eq_one_of_pos hpos, Int.sign_eq_neg_one_of_neg hv,
      Int.sign_eq_one_of_pos hu, Int.sign_eq_neg_one_of_neg hneg]; ring
  · rw [Int.sign_eq_one_of_pos hu, Int.sign_eq_one_of_pos hv]
    have hpos : 0 < (c₂ * c₃) * (d₂ * d₃) := by nlinarith
    have hmul : (c₂ * c₃).sign = (d₂ * d₃).sign := by
      rcases lt_or_gt_of_ne (mul_ne_zero hc₂ hc₃) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (mul_ne_zero hd₂ hd₃) with h2 | h2
      · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]
      · nlinarith
      · nlinarith
      · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
    simp only [Int.sign_mul]
    have hmul' : c₂.sign * c₃.sign = d₂.sign * d₃.sign := by
      simpa only [Int.sign_mul] using hmul
    linear_combination c₁.sign * hmul'

end PrivateHelpers

/-! ### 1. Rademacher's cocycle law on `SL(2, ℤ)` -/

section RademacherCocycle

/-- Right multiplication by $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ shifts
Rademacher's $\Phi$-function by $+1$: $\Phi(A T) = \Phi(A) + 1$ for all
$A \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem rademacherPhi_mul_T (A : SL(2, ℤ)) :
    rademacherPhi (A * ModularGroup.T) = rademacherPhi A + 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_T_entries A
  by_cases hc : A.val 1 0 = 0
  · have hdet : A.val 0 0 * A.val 1 1 = 1 := by
      have := sl_det_eq_one A; rw [hc, mul_zero, sub_zero] at this; exact this
    have hcT : (A * ModularGroup.T : SL(2, ℤ)).val 1 0 = 0 := by rw [h10, hc]
    rw [rademacherPhi_of_eq_zero hcT, rademacherPhi_of_eq_zero hc, h01, h11, hc, zero_add]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · rw [ha, hd]; push_cast; ring
    · rw [ha, hd]; push_cast; ring
  · have hcT : (A * ModularGroup.T : SL(2, ℤ)).val 1 0 ≠ 0 := by rw [h10]; exact hc
    have hcong : A.val 1 0 + A.val 1 1 ≡ A.val 1 1 [ZMOD ((A.val 1 0).natAbs : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(A.val 1 0).sign, by linear_combination Int.sign_mul_natAbs (A.val 1 0)⟩
    rw [rademacherPhi_of_ne_zero hcT, rademacherPhi_of_ne_zero hc, h00, h10, h11,
      TauCeti.dedekindSum_congr hcong]
    have hcQ : (A.val 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    push_cast; field_simp; ring

/-- Right multiplication by $T^{-1}$ shifts Rademacher's $\Phi$-function by $-1$:
$\Phi(A T^{-1}) = \Phi(A) - 1$ for all $A \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem rademacherPhi_mul_T_inv (A : SL(2, ℤ)) :
    rademacherPhi (A * ModularGroup.T⁻¹) = rademacherPhi A - 1 := by
  have h := rademacherPhi_mul_T (A * ModularGroup.T⁻¹)
  rw [mul_assoc, inv_mul_cancel, mul_one] at h
  linarith

/-- Right multiplication by $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ satisfies
$\Phi(A S) = \Phi(A) - 3\,\mathrm{sign}(c d)$ for every
$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem rademacherPhi_mul_S (A : SL(2, ℤ)) :
    rademacherPhi (A * ModularGroup.S) =
      rademacherPhi A - 3 * (((A.val 1 0 * A.val 1 1).sign : ℤ) : ℚ) := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_S_entries A
  by_cases hc : A.val 1 0 = 0
  · have hdet : A.val 0 0 * A.val 1 1 = 1 := by
      have := sl_det_eq_one A; rw [hc, mul_zero, sub_zero] at this; exact this
    have hcS : (A * ModularGroup.S : SL(2, ℤ)).val 1 0 ≠ 0 := by
      rw [h10]; rintro h0; simp [h0] at hdet
    rw [rademacherPhi_of_ne_zero hcS, rademacherPhi_of_eq_zero hc, h00, h10, h11, hc,
      neg_zero, Int.cast_zero, add_zero, zero_mul, Int.sign_zero, Int.cast_zero, mul_zero,
      sub_zero, TauCeti.dedekindSum_zero_left, mul_zero, sub_zero]
  by_cases hd : A.val 1 1 = 0
  · have hdet : -(A.val 0 1 * A.val 1 0) = 1 := by
      have := sl_det_eq_one A; rw [hd, mul_zero, zero_sub] at this; exact this
    have hcS : (A * ModularGroup.S : SL(2, ℤ)).val 1 0 = 0 := by rw [h10, hd]
    rw [rademacherPhi_of_eq_zero hcS, rademacherPhi_of_ne_zero hc, h01, h11, hd, Int.cast_zero,
      add_zero, mul_zero, Int.sign_zero, Int.cast_zero, mul_zero, sub_zero,
      TauCeti.dedekindSum_zero_left, mul_zero, sub_zero]
    push_cast; ring
  have hcS : (A * ModularGroup.S : SL(2, ℤ)).val 1 0 ≠ 0 := by rw [h10]; exact hd
  rw [rademacherPhi_of_ne_zero hcS, rademacherPhi_of_ne_zero hc, h00, h10, h11,
    TauCeti.dedekindSum_neg]
  set c := A.val 1 0
  set d := A.val 1 1
  have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hcop : Nat.Coprime c.natAbs d.natAbs := by
    rw [← Int.isCoprime_iff_nat_coprime]
    exact ⟨-A.val 0 1, A.val 0 0, by linear_combination sl_det_eq_one A⟩
  have hrec := dedekindSum_reciprocity_nat c.natAbs d.natAbs hc_pos hd_pos hcop
  have hs_c : TauCeti.dedekindSum c (d.natAbs : ℤ) =
      (c.sign : ℚ) * TauCeti.dedekindSum (c.natAbs : ℤ) (d.natAbs : ℤ) := by
    conv_lhs => rw [← Int.sign_mul_natAbs c]
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, neg_one_mul, TauCeti.dedekindSum_neg, Int.cast_neg,
        Int.cast_one, neg_one_mul]
    · rw [Int.sign_eq_one_of_pos hgt, one_mul, Int.cast_one, one_mul]
  have hs_d : TauCeti.dedekindSum d (c.natAbs : ℤ) =
      (d.sign : ℚ) * TauCeti.dedekindSum (d.natAbs : ℤ) (c.natAbs : ℤ) := by
    conv_lhs => rw [← Int.sign_mul_natAbs d]
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, neg_one_mul, TauCeti.dedekindSum_neg, Int.cast_neg,
        Int.cast_one, neg_one_mul]
    · rw [Int.sign_eq_one_of_pos hgt, one_mul, Int.cast_one, one_mul]
  have hsign_mul : ((c * d).sign : ℚ) = (c.sign : ℚ) * (d.sign : ℚ) := by
    rw [Int.sign_mul, Int.cast_mul]
  have hcd_eq : (c : ℚ) * (d : ℚ) =
      ((c.sign : ℚ) * (d.sign : ℚ)) * ((c.natAbs : ℚ) * (d.natAbs : ℚ)) := by
    have h1 : (c : ℚ) = (c.sign : ℚ) * (c.natAbs : ℚ) := by
      rw [← Int.cast_natCast]; exact_mod_cast (Int.sign_mul_natAbs c).symm
    have h2 : (d : ℚ) = (d.sign : ℚ) * (d.natAbs : ℚ) := by
      rw [← Int.cast_natCast]; exact_mod_cast (Int.sign_mul_natAbs d).symm
    rw [h1, h2]; ring
  have hsq_c : (c.natAbs : ℚ) ^ 2 = (c : ℚ) ^ 2 := by
    rw [← Int.cast_natCast]; exact_mod_cast Int.natAbs_sq c
  have hsq_d : (d.natAbs : ℚ) ^ 2 = (d : ℚ) ^ 2 := by
    rw [← Int.cast_natCast]; exact_mod_cast Int.natAbs_sq d
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hcaQ : (c.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hdaQ : (d.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsum_ded : 12 * (c : ℚ) * (d : ℚ) * ((d.sign : ℚ) * TauCeti.dedekindSum c (d.natAbs : ℤ) +
      (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ)) =
      (c : ℚ) ^ 2 + (d : ℚ) ^ 2 + 1 - 3 * ((c.sign : ℚ) * (d.sign : ℚ)) * (c : ℚ) * (d : ℚ) := by
    have hsc_sq : (c.sign : ℚ) * (c.sign : ℚ) = 1 := sign_mul_sign_of_ne_zero hc
    have hsd_sq : (d.sign : ℚ) * (d.sign : ℚ) = 1 := sign_mul_sign_of_ne_zero hd
    have hlhs : (d.sign : ℚ) * TauCeti.dedekindSum c (d.natAbs : ℤ) +
        (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ) =
        (c.sign : ℚ) * (d.sign : ℚ) *
          (TauCeti.dedekindSum (c.natAbs : ℤ) (d.natAbs : ℤ) +
            TauCeti.dedekindSum (d.natAbs : ℤ) (c.natAbs : ℤ)) := by
      rw [hs_c, hs_d]; ring
    have hcd_abs : (c.natAbs : ℚ) * (d.natAbs : ℚ) =
        ((c.sign : ℚ) * (d.sign : ℚ)) * ((c : ℚ) * (d : ℚ)) := by
      calc (c.natAbs : ℚ) * (d.natAbs : ℚ)
        _ = ((c.sign : ℚ) * (c.sign : ℚ)) * ((d.sign : ℚ) * (d.sign : ℚ)) *
              ((c.natAbs : ℚ) * (d.natAbs : ℚ)) := by rw [hsc_sq, hsd_sq, one_mul, one_mul]
        _ = ((c.sign : ℚ) * (d.sign : ℚ)) * ((c : ℚ) * (d : ℚ)) := by
            rw [hcd_eq]; ring
    calc 12 * (c : ℚ) * (d : ℚ) * ((d.sign : ℚ) * TauCeti.dedekindSum c (d.natAbs : ℤ) +
          (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ))
      _ = 12 * ((c : ℚ) * (d : ℚ)) * ((d.sign : ℚ) * TauCeti.dedekindSum c (d.natAbs : ℤ) +
            (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ)) := by ring
      _ = ((c.sign : ℚ) * (c.sign : ℚ)) * ((d.sign : ℚ) * (d.sign : ℚ)) *
            (12 * (c.natAbs : ℚ) * (d.natAbs : ℚ) *
              (TauCeti.dedekindSum (c.natAbs : ℤ) (d.natAbs : ℤ) +
                TauCeti.dedekindSum (d.natAbs : ℤ) (c.natAbs : ℤ))) := by
          rw [hlhs, hcd_eq]; ring
      _ = 1 * 1 * ((c.natAbs : ℚ) ^ 2 + (d.natAbs : ℚ) ^ 2 + 1 -
            3 * (c.natAbs : ℚ) * (d.natAbs : ℚ)) := by
          rw [hsc_sq, hsd_sq, hrec]
      _ = (c : ℚ) ^ 2 + (d : ℚ) ^ 2 + 1 -
            3 * ((c.sign : ℚ) * (d.sign : ℚ)) * (c : ℚ) * (d : ℚ) := by
          rw [hsq_c, hsq_d,
            show 3 * (c.natAbs : ℚ) * (d.natAbs : ℚ) =
              3 * ((c.natAbs : ℚ) * (d.natAbs : ℚ)) by ring,
            hcd_abs]
          ring
  have hdetQ : (A.val 0 0 : ℚ) * (d : ℚ) - (A.val 0 1 : ℚ) * (c : ℚ) = 1 := by
    exact_mod_cast sl_det_eq_one A
  have hmain : ((c : ℚ) * (d : ℚ)) * ((((A.val 0 1 : ℚ) + (-c : ℚ)) / (d : ℚ) -
      12 * (d.sign : ℚ) * (-TauCeti.dedekindSum c (d.natAbs : ℤ))) -
      (((A.val 0 0 : ℚ) + (d : ℚ)) / (c : ℚ) -
        12 * (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ) -
        3 * ((c.sign : ℚ) * (d.sign : ℚ)))) = 0 := by
    have hsplit : ((c : ℚ) * (d : ℚ)) * ((((A.val 0 1 : ℚ) + (-c : ℚ)) / (d : ℚ) -
        12 * (d.sign : ℚ) * (-TauCeti.dedekindSum c (d.natAbs : ℤ))) -
        (((A.val 0 0 : ℚ) + (d : ℚ)) / (c : ℚ) -
          12 * (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ) -
          3 * ((c.sign : ℚ) * (d.sign : ℚ)))) =
        ((c : ℚ) * ((A.val 0 1 : ℚ) - (c : ℚ)) - (d : ℚ) * ((A.val 0 0 : ℚ) + (d : ℚ))) +
          12 * (c : ℚ) * (d : ℚ) *
            ((d.sign : ℚ) * TauCeti.dedekindSum c (d.natAbs : ℤ) +
              (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ)) +
          3 * ((c.sign : ℚ) * (d.sign : ℚ)) * (c : ℚ) * (d : ℚ) := by
      field_simp; ring
    rw [hsplit, hsum_ded]
    linear_combination -hdetQ
  have hsub0 : (((A.val 0 1 : ℚ) + (-c : ℚ)) / (d : ℚ) -
        12 * (d.sign : ℚ) * (-TauCeti.dedekindSum c (d.natAbs : ℤ))) -
      (((A.val 0 0 : ℚ) + (d : ℚ)) / (c : ℚ) -
        12 * (c.sign : ℚ) * TauCeti.dedekindSum d (c.natAbs : ℤ) -
        3 * ((c.sign : ℚ) * (d.sign : ℚ))) = 0 :=
    mul_eq_zero.mp hmain |>.resolve_left (mul_ne_zero hcQ hdQ)
  rw [hsign_mul]
  push_cast at hsub0 ⊢
  linarith

private lemma rademacherPhi_mul_S_inv (A : SL(2, ℤ)) :
    rademacherPhi (A * ModularGroup.S⁻¹) =
      rademacherPhi A - 3 * (((A.val 1 0 * A.val 1 1).sign : ℤ) : ℚ) := by
  have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_S, Matrix.adjugate_fin_two]
  rw [hSinv, mul_neg, rademacherPhi_neg, rademacherPhi_mul_S]

private lemma sl_row1_ne_zero (A : SL(2, ℤ)) : A.val 1 0 ≠ 0 ∨ A.val 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  have hdet := sl_det_eq_one A
  rw [h.1, h.2, mul_zero, mul_zero, sub_zero] at hdet
  omega

/-- **Rademacher's cocycle composition law** on $\mathrm{SL}_2(\mathbb{Z})$: for all
$A, B \in \mathrm{SL}_2(\mathbb{Z})$,
$\Phi(A B) = \Phi(A) + \Phi(B) - 3\,\mathrm{sign}\bigl(c(A)\,c(B)\,c(A B)\bigr)$,
where $c(M) = M_{1, 0}$. -/
theorem rademacherPhi_mul (A B : SL(2, ℤ)) :
    rademacherPhi (A * B) = rademacherPhi A + rademacherPhi B -
      3 * (((A.val 1 0 * B.val 1 0 * (A * B).val 1 0).sign : ℤ) : ℚ) := by
  have hB : B ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top B
  have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_S, Matrix.adjugate_fin_two]
  induction hB using Subgroup.closure_induction_right with
  | one => simp [rademacherPhi_of_eq_zero]
  | mul_right x _ s hs ih =>
    rcases hs with rfl | rfl
    · rw [← mul_assoc, rademacherPhi_mul_S (A * x), rademacherPhi_mul_S x, ih]
      have hx_ne := sl_row1_ne_zero x
      have hAx_ne := sl_row1_ne_zero (A * x)
      have hc1 : A.val 1 0 = x.val 1 1 * (A * x).val 1 0 - x.val 1 0 * (A * x).val 1 1 := by
        obtain ⟨hc, hd⟩ := mul_entries A x
        have hdet := sl_det_eq_one x
        linear_combination -(A.val 1 0) * hdet - x.val 1 1 * hc + x.val 1 0 * hd
      have hsign := sign_cocycle_identity hx_ne hAx_ne
      rw [← hc1] at hsign
      have hsignQ : (((A.val 1 0 * x.val 1 0 * (A * x).val 1 0).sign : ℤ) : ℚ) +
          (((A * x).val 1 0 * (A * x).val 1 1).sign : ℚ) -
          ((x.val 1 0 * x.val 1 1).sign : ℚ) =
          (((A.val 1 0 * x.val 1 1 * (A * x).val 1 1).sign : ℤ) : ℚ) := by
        exact_mod_cast hsign
      have h10x : (x * ModularGroup.S : SL(2, ℤ)).val 1 0 = x.val 1 1 := (mul_S_entries x).2.2.1
      have h10Ax : (A * x * ModularGroup.S : SL(2, ℤ)).val 1 0 = (A * x).val 1 1 :=
        (mul_S_entries (A * x)).2.2.1
      rw [h10x, h10Ax]
      linear_combination -3 * hsignQ
    · rw [← mul_assoc, rademacherPhi_mul_T (A * x), rademacherPhi_mul_T x, ih]
      have h10x : (x * ModularGroup.T : SL(2, ℤ)).val 1 0 = x.val 1 0 := (mul_T_entries x).2.2.1
      have h10Ax : (A * x * ModularGroup.T : SL(2, ℤ)).val 1 0 = (A * x).val 1 0 :=
        (mul_T_entries (A * x)).2.2.1
      rw [h10x, h10Ax]
      ring
  | mul_inv_cancel x _ s hs ih =>
    rcases hs with rfl | rfl
    · rw [← mul_assoc, rademacherPhi_mul_S_inv (A * x), rademacherPhi_mul_S_inv x, ih]
      have hx_ne := sl_row1_ne_zero x
      have hAx_ne := sl_row1_ne_zero (A * x)
      have hc1 : A.val 1 0 = x.val 1 1 * (A * x).val 1 0 - x.val 1 0 * (A * x).val 1 1 := by
        obtain ⟨hc, hd⟩ := mul_entries A x
        have hdet := sl_det_eq_one x
        linear_combination -(A.val 1 0) * hdet - x.val 1 1 * hc + x.val 1 0 * hd
      have hsign := sign_cocycle_identity hx_ne hAx_ne
      rw [← hc1] at hsign
      have hsignQ : (((A.val 1 0 * x.val 1 0 * (A * x).val 1 0).sign : ℤ) : ℚ) +
          (((A * x).val 1 0 * (A * x).val 1 1).sign : ℚ) -
          ((x.val 1 0 * x.val 1 1).sign : ℚ) =
          (((A.val 1 0 * x.val 1 1 * (A * x).val 1 1).sign : ℤ) : ℚ) := by
        exact_mod_cast hsign
      have h10x : (x * ModularGroup.S⁻¹ : SL(2, ℤ)).val 1 0 = -x.val 1 1 := by
        rw [hSinv, mul_neg]
        change -(x * ModularGroup.S : SL(2, ℤ)).val 1 0 = -x.val 1 1
        rw [(mul_S_entries x).2.2.1]
      have h10Ax : (A * x * ModularGroup.S⁻¹ : SL(2, ℤ)).val 1 0 = -(A * x).val 1 1 := by
        rw [hSinv, mul_neg]
        change -(A * x * ModularGroup.S : SL(2, ℤ)).val 1 0 = -(A * x).val 1 1
        rw [(mul_S_entries (A * x)).2.2.1]
      rw [h10x, h10Ax, show A.val 1 0 * -x.val 1 1 * -(A * x).val 1 1 =
        A.val 1 0 * x.val 1 1 * (A * x).val 1 1 by ring]
      linear_combination -3 * hsignQ
    · rw [← mul_assoc, rademacherPhi_mul_T_inv (A * x), rademacherPhi_mul_T_inv x, ih]
      have h10x : (x * ModularGroup.T⁻¹ : SL(2, ℤ)).val 1 0 = x.val 1 0 :=
        (mul_T_inv_entries x).2.2.1
      have h10Ax : (A * x * ModularGroup.T⁻¹ : SL(2, ℤ)).val 1 0 = (A * x).val 1 0 :=
        (mul_T_inv_entries (A * x)).2.2.1
      rw [h10x, h10Ax]
      ring

/-- Integer-valued Rademacher cocycle composition law: for all $A, B \in \mathrm{SL}_2(\mathbb{Z})$,
$\Phi_{\mathbb{Z}}(A B) = \Phi_{\mathbb{Z}}(A) + \Phi_{\mathbb{Z}}(B) -
3\,\mathrm{sign}\bigl(c(A)\,c(B)\,c(A B)\bigr)$. -/
theorem rademacherPhiInt_mul (A B : SL(2, ℤ)) :
    rademacherPhiInt (A * B) = rademacherPhiInt A + rademacherPhiInt B -
      3 * (A.val 1 0 * B.val 1 0 * (A * B).val 1 0).sign := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [rademacherPhi_mul]

end RademacherCocycle

/-! ### 2. Dieter's three-term relation for Dedekind sums -/

section ThreeTermRelation

/-- **Dieter's three-term relation** for classical Dedekind sums: let $B, D \in \mathbb{N}$ be
positive, $A, C, j, k \in \mathbb{Z}$ satisfy $\gcd(A, B) = \gcd(C, D) = 1$,
$Q := A D - B C > 0$, $-C j + D k = 1$, and $R := A j - B k$. Then
$12\,s(A, B) = 12\,s(C, D) + 12\,s(R, Q) + \frac{B^2 + D^2 + Q^2}{B D Q} - 3$. -/
theorem twelve_mul_dedekindSum_three_term {B D : ℕ} (hB : 0 < B) (hD : 0 < D) {A C j k : ℤ}
    (hAB : IsCoprime A (B : ℤ)) (hjk : -C * j + (D : ℤ) * k = 1)
    (hQ : 0 < A * (D : ℤ) - (B : ℤ) * C) :
    12 * TauCeti.dedekindSum A (B : ℤ) =
      12 * TauCeti.dedekindSum C (D : ℤ) +
        12 * TauCeti.dedekindSum (A * j - (B : ℤ) * k) (A * (D : ℤ) - (B : ℤ) * C) +
        ((B : ℚ) ^ 2 + (D : ℚ) ^ 2 + ((A * (D : ℤ) - (B : ℤ) * C : ℤ) : ℚ) ^ 2) /
          ((B : ℚ) * (D : ℚ) * ((A * (D : ℤ) - (B : ℤ) * C : ℤ) : ℚ)) - 3 := by
  obtain ⟨y, x', hxy'⟩ := hAB
  set x := -x'
  have hxy : A * y - (B : ℤ) * x = 1 := by dsimp [x]; linear_combination hxy'
  set Q : ℤ := A * (D : ℤ) - (B : ℤ) * C
  set R : ℤ := A * j - (B : ℤ) * k
  let M₁ : SL(2, ℤ) := ⟨Matrix.of fun r s : Fin 2 ↦
    match r, s with | 0, 0 => A | 0, 1 => x | 1, 0 => (B : ℤ) | 1, 1 => y,
    by simp [Matrix.det_fin_two]; linear_combination hxy⟩
  let M₂ : SL(2, ℤ) := ⟨Matrix.of fun r s : Fin 2 ↦
    match r, s with | 0, 0 => C | 0, 1 => -k | 1, 0 => (D : ℤ) | 1, 1 => -j,
    by simp [Matrix.det_fin_two]; linear_combination hjk⟩
  let M₃ : SL(2, ℤ) := M₁⁻¹ * M₂
  have hM₁_mul : M₁ * M₃ = M₂ := by simp [M₃]
  have hM₁_inv : (M₁⁻¹ : SL(2, ℤ)).val = adjugate M₁.val := Matrix.SpecialLinearGroup.coe_inv M₁
  have hM₃_coe : M₃.val = (M₁⁻¹ : SL(2, ℤ)).val * M₂.val :=
    Matrix.SpecialLinearGroup.coe_mul M₁⁻¹ M₂
  have hM₃_10 : M₃.val 1 0 = Q := by
    rw [hM₃_coe, hM₁_inv]
    simp only [M₁, M₂, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hM₃_11 : M₃.val 1 1 = -R := by
    rw [hM₃_coe, hM₁_inv]
    simp only [M₁, M₂, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hM₃_00 : M₃.val 0 0 = y * C - x * (D : ℤ) := by
    rw [hM₃_coe, hM₁_inv]
    simp only [M₁, M₂, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hcoc := rademacherPhi_mul M₁ M₃
  rw [hM₁_mul] at hcoc
  have hM₁_pos : 0 < M₁.val 1 0 := Int.natCast_pos.mpr hB
  have hM₂_pos : 0 < M₂.val 1 0 := Int.natCast_pos.mpr hD
  have hM₃_pos : 0 < M₃.val 1 0 := by rw [hM₃_10]; exact hQ
  have hPhi₁ := rademacherPhi_of_pos_left hM₁_pos
  have hPhi₂ := rademacherPhi_of_pos_left hM₂_pos
  have hPhi₃ := rademacherPhi_of_pos hM₃_pos
  have hM₁_00 : M₁.val 0 0 = A := rfl
  have hM₁_10 : M₁.val 1 0 = (B : ℤ) := rfl
  have hM₁_11 : M₁.val 1 1 = y := rfl
  have hM₂_00 : M₂.val 0 0 = C := rfl
  have hM₂_10 : M₂.val 1 0 = (D : ℤ) := rfl
  have hM₂_11 : M₂.val 1 1 = -j := rfl
  rw [hM₁_00, hM₁_10, hM₁_11] at hPhi₁
  rw [hM₂_00, hM₂_10, hM₂_11] at hPhi₂
  rw [hM₃_00, hM₃_10, hM₃_11, TauCeti.dedekindSum_neg] at hPhi₃
  have hsign : (M₁.val 1 0 * M₃.val 1 0 * M₂.val 1 0).sign = 1 := by
    rw [hM₁_10, hM₃_10, hM₂_10]
    exact Int.sign_eq_one_of_pos (mul_pos (mul_pos (Int.natCast_pos.mpr hB) hQ)
      (Int.natCast_pos.mpr hD))
  rw [hsign, Int.cast_one, mul_one, hPhi₁, hPhi₂, hPhi₃] at hcoc
  have hBQ : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hQQ : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ.ne'
  have hxyQ : (A : ℚ) * (y : ℚ) - (B : ℚ) * (x : ℚ) = 1 := by exact_mod_cast hxy
  have hjkQ : -(C : ℚ) * (j : ℚ) + (D : ℚ) * (k : ℚ) = 1 := by exact_mod_cast hjk
  have hQ_def : (Q : ℚ) = (A : ℚ) * (D : ℚ) - (B : ℚ) * (C : ℚ) := by push_cast [Q]; rfl
  have hR_def : (R : ℚ) = (A : ℚ) * (j : ℚ) - (B : ℚ) * (k : ℚ) := by push_cast [R]; rfl
  have hnum : (D : ℚ) * (Q : ℚ) * ((A : ℚ) + (y : ℚ)) +
      (B : ℚ) * (D : ℚ) * ((y : ℚ) * (C : ℚ) - (x : ℚ) * (D : ℚ) - (R : ℚ)) -
      (B : ℚ) * (Q : ℚ) * ((C : ℚ) - (j : ℚ)) =
      (B : ℚ) ^ 2 + (D : ℚ) ^ 2 + (Q : ℚ) ^ 2 := by
    have h1 : (D : ℚ) * (Q : ℚ) * (A : ℚ) - (B : ℚ) * (Q : ℚ) * (C : ℚ) = (Q : ℚ) ^ 2 := by
      calc (D : ℚ) * (Q : ℚ) * (A : ℚ) - (B : ℚ) * (Q : ℚ) * (C : ℚ)
        _ = (Q : ℚ) * ((A : ℚ) * (D : ℚ) - (B : ℚ) * (C : ℚ)) := by ring
        _ = (Q : ℚ) ^ 2 := by rw [← hQ_def, sq]
    have h2 : (D : ℚ) * (Q : ℚ) * (y : ℚ) + (B : ℚ) * (D : ℚ) * ((y : ℚ) * (C : ℚ)) -
        (B : ℚ) * (D : ℚ) * ((x : ℚ) * (D : ℚ)) = (D : ℚ) ^ 2 := by
      calc (D : ℚ) * (Q : ℚ) * (y : ℚ) + (B : ℚ) * (D : ℚ) * ((y : ℚ) * (C : ℚ)) -
            (B : ℚ) * (D : ℚ) * ((x : ℚ) * (D : ℚ))
        _ = (D : ℚ) * (y : ℚ) * ((Q : ℚ) + (B : ℚ) * (C : ℚ)) -
              (B : ℚ) * (x : ℚ) * (D : ℚ) ^ 2 := by ring
        _ = (D : ℚ) ^ 2 * ((A : ℚ) * (y : ℚ) - (B : ℚ) * (x : ℚ)) := by
            rw [hQ_def]; ring
        _ = (D : ℚ) ^ 2 := by rw [hxyQ, mul_one]
    have h3 : -((B : ℚ) * (D : ℚ) * (R : ℚ)) + (B : ℚ) * (Q : ℚ) * (j : ℚ) = (B : ℚ) ^ 2 := by
      rw [hR_def, hQ_def]
      calc -((B : ℚ) * (D : ℚ) * ((A : ℚ) * (j : ℚ) - (B : ℚ) * (k : ℚ))) +
            (B : ℚ) * ((A : ℚ) * (D : ℚ) - (B : ℚ) * (C : ℚ)) * (j : ℚ)
        _ = (B : ℚ) ^ 2 * (-(C : ℚ) * (j : ℚ) + (D : ℚ) * (k : ℚ)) := by ring
        _ = (B : ℚ) ^ 2 := by rw [hjkQ, mul_one]
    linear_combination h1 + h2 + h3
  have hrat : ((A : ℚ) + (y : ℚ)) / (B : ℚ) +
      ((y : ℚ) * (C : ℚ) - (x : ℚ) * (D : ℚ) + (-R : ℚ)) / (Q : ℚ) -
      ((C : ℚ) + (-j : ℚ)) / (D : ℚ) =
      ((B : ℚ) ^ 2 + (D : ℚ) ^ 2 + (Q : ℚ) ^ 2) / ((B : ℚ) * (D : ℚ) * (Q : ℚ)) := by
    field_simp
    linear_combination hnum
  push_cast at hcoc hrat
  linarith

/-- **Dieter's three-term relation** (natural-number modulus variant for
$Q = (AD - BC).\mathrm{natAbs}$). -/
theorem twelve_mul_dedekindSum_three_term_natAbs {B D : ℕ} (hB : 0 < B) (hD : 0 < D)
    {A C j k : ℤ} (hAB : IsCoprime A (B : ℤ)) (hjk : -C * j + (D : ℤ) * k = 1)
    (hQ : 0 < A * (D : ℤ) - (B : ℤ) * C) :
    12 * TauCeti.dedekindSum A (B : ℤ) =
      12 * TauCeti.dedekindSum C (D : ℤ) +
        12 * TauCeti.dedekindSum (A * j - (B : ℤ) * k)
          (((A * (D : ℤ) - (B : ℤ) * C).natAbs : ℕ) : ℤ) +
        ((B : ℚ) ^ 2 + (D : ℚ) ^ 2 +
            (((A * (D : ℤ) - (B : ℤ) * C).natAbs : ℕ) : ℚ) ^ 2) /
          ((B : ℚ) * (D : ℚ) * (((A * (D : ℤ) - (B : ℤ) * C).natAbs : ℕ) : ℚ)) - 3 := by
  have h := twelve_mul_dedekindSum_three_term hB hD hAB hjk hQ
  have hQeq : (((A * (D : ℤ) - (B : ℤ) * C).natAbs : ℕ) : ℤ) = A * (D : ℤ) - (B : ℤ) * C :=
    Int.natAbs_of_nonneg hQ.le
  rw [hQeq]
  have hQeqQ : (((A * (D : ℤ) - (B : ℤ) * C).natAbs : ℕ) : ℚ) =
      ((A * (D : ℤ) - (B : ℤ) * C : ℤ) : ℚ) := by
    rw [← Int.cast_natCast, hQeq]
  rw [hQeqQ]
  exact h

end ThreeTermRelation

/-! ### 3. Integrality difference criterion, vanishing lemma, and square-free bound -/

section EqualityCriteria

/-- **Jabuka–Robins–Wang / Girstmair integrality criterion**: for $b > 0$ and integers $c, d$
coprime to $b$, $12\,s(c, b) - 12\,s(d, b) \in \mathbb{Z}$ if and only if
$b \mid (c - d)(c d - 1)$. -/
theorem twelve_mul_dedekindSum_sub_mem_int_iff {b : ℕ} (hb : 0 < b) {c d : ℤ}
    (hc : IsCoprime c (b : ℤ)) (hd : IsCoprime d (b : ℤ)) :
    (∃ m : ℤ,
        12 * TauCeti.dedekindSum c (b : ℤ) - 12 * TauCeti.dedekindSum d (b : ℤ) = (m : ℚ)) ↔
      (b : ℤ) ∣ (c - d) * (c * d - 1) := by
  obtain ⟨c', u₁, hc'⟩ := hc
  obtain ⟨d', u₂, hd'⟩ := hd
  have hcc' : c * c' ≡ 1 [ZMOD (b : ℤ)] := Int.modEq_iff_dvd.mpr ⟨u₁, by linear_combination -hc'⟩
  have hdd' : d * d' ≡ 1 [ZMOD (b : ℤ)] := Int.modEq_iff_dvd.mpr ⟨u₂, by linear_combination -hd'⟩
  obtain ⟨mc, hmc⟩ := exists_intCast_eq_twelve_mul_dedekindSum_sub_div hb hcc'
  obtain ⟨md, hmd⟩ := exists_intCast_eq_twelve_mul_dedekindSum_sub_div hb hdd'
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hdiff : 12 * TauCeti.dedekindSum c (b : ℤ) - 12 * TauCeti.dedekindSum d (b : ℤ) =
      (((c + c' - d - d' : ℤ) : ℚ) / (b : ℚ)) + ((mc - md : ℤ) : ℚ) := by
    rw [hmc, hmd]; push_cast; ring
  have hrat_iff :
      (∃ m : ℤ,
          12 * TauCeti.dedekindSum c (b : ℤ) - 12 * TauCeti.dedekindSum d (b : ℤ) = (m : ℚ)) ↔
      (b : ℤ) ∣ (c + c' - d - d') := by
    constructor
    · rintro ⟨m, hm⟩
      push_cast at hdiff
      have hdiv : (((c + c' - d - d' : ℤ) : ℚ) / (b : ℚ)) = ((m - (mc - md) : ℤ) : ℚ) := by
        push_cast; linarith [hdiff, hm]
      have hmulQ : ((c + c' - d - d' : ℤ) : ℚ) =
          (((b : ℤ) * (m - (mc - md)) : ℤ) : ℚ) := by
        have hmul' : ((c + c' - d - d' : ℤ) : ℚ) = (b : ℚ) * ((m - (mc - md) : ℤ) : ℚ) := by
          rw [← hdiv]; field_simp
        push_cast at hmul' ⊢
        exact hmul'
      exact ⟨m - (mc - md), Int.cast_injective (α := ℚ) hmulQ⟩
    · rintro ⟨q, hq⟩
      refine ⟨q + (mc - md), ?_⟩
      rw [hdiff, hq]
      push_cast; field_simp
  rw [hrat_iff]
  have hcong : c * d * (c + c' - d - d') ≡ (c - d) * (c * d - 1) [ZMOD (b : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨u₁ * d - u₂ * c, ?_⟩
    linear_combination -d * hc' + c * hd'
  have hcop_cd : IsCoprime (c * d) (b : ℤ) :=
    ⟨c' * d', u₁ * (d * d') + u₂, by linear_combination (d * d') * hc' + hd'⟩
  constructor
  · intro hdvd
    exact (Int.ModEq.dvd_iff hcong).mp (dvd_mul_of_dvd_right hdvd (c * d))
  · intro hdvd
    exact hcop_cd.symm.dvd_of_dvd_mul_left ((Int.ModEq.dvd_iff hcong).mpr hdvd)

/-- **Rademacher's vanishing lemma**: if $c^2 \equiv -1 \pmod{b}$, then $s(c, b) = 0$. -/
theorem dedekindSum_eq_zero_of_sq_modEq_neg_one {b : ℕ} {c : ℤ} (hc : c ^ 2 ≡ -1 [ZMOD (b : ℤ)]) :
    TauCeti.dedekindSum c (b : ℤ) = 0 := by
  have hinv : c * (-c) ≡ 1 [ZMOD (b : ℤ)] := by
    obtain ⟨k, hk⟩ := hc.symm.dvd
    exact Int.modEq_iff_dvd.mpr ⟨k, by linear_combination hk⟩
  have heq := TauCeti.dedekindSum_eq_of_mul_modEq_one hinv
  rw [TauCeti.dedekindSum_neg] at heq
  linarith

/-- **Girstmair's square-free upper bound**: for every square-free positive integer
$b = p_1 \cdots p_r$ and every $c \in \mathbb{Z}$, the number of coprime residues
$d \in \{1, \dots, b - 1\}$ with $s(d, b) = s(c, b)$ is at most $2^r$. -/
theorem card_dedekindSum_eq_le_two_pow {b : ℕ} (hb : Squarefree b) (c : ℤ) :
    ((Finset.Icc 1 (b - 1)).filter fun d : ℕ ↦
        Nat.Coprime d b ∧
          TauCeti.dedekindSum (d : ℤ) (b : ℤ) = TauCeti.dedekindSum c (b : ℤ)).card ≤
      2 ^ b.primeFactors.card := by
  set S := (Finset.Icc 1 (b - 1)).filter fun d : ℕ ↦
    Nat.Coprime d b ∧ TauCeti.dedekindSum (d : ℤ) (b : ℤ) = TauCeti.dedekindSum c (b : ℤ)
  rcases S.eq_empty_or_nonempty with hempty | ⟨d₀, hd₀⟩
  · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hd₀_mem := Finset.mem_filter.mp hd₀
  have hd₀_cop : IsCoprime (d₀ : ℤ) (b : ℤ) := Nat.Coprime.isCoprime hd₀_mem.2.1
  have hd₀_eq : TauCeti.dedekindSum (d₀ : ℤ) (b : ℤ) = TauCeti.dedekindSum c (b : ℤ) :=
    hd₀_mem.2.2
  have hb_prod : ∏ p ∈ b.primeFactors, p = b := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hb.ne_zero]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : b.factorization p = 1 := by
      have hle : b.factorization p ≤ 1 := hb.natFactorization_le_one p
      have hne : b.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization b ▸ hp)
      omega
    rw [hp1, pow_one]
  let f : ℕ → ∀ p : b.primeFactors, ZMod p.val := fun d p ↦ (d : ZMod p.val)
  have hf_inj : Set.InjOn f S := by
    intro d₁ hd₁ d₂ hd₂ hEq
    have h1 := Finset.mem_filter.mp hd₁
    have h2 := Finset.mem_filter.mp hd₂
    have h1_icc := Finset.mem_Icc.mp h1.1
    have h2_icc := Finset.mem_Icc.mp h2.1
    have hdvd_p : ∀ p ∈ b.primeFactors, (p : ℤ) ∣ (d₁ : ℤ) - (d₂ : ℤ) := by
      intro p hp
      have hfp : (d₁ : ZMod p) = (d₂ : ZMod p) := congr_fun hEq ⟨p, hp⟩
      have hfpZ : ((d₁ : ℤ) : ZMod p) = ((d₂ : ℤ) : ZMod p) := by simpa using hfp
      exact dvd_sub_comm.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub (d₁ : ℤ) (d₂ : ℤ) p).mp hfpZ)
    have hcop_pair : (b.primeFactors : Set ℕ).Pairwise fun p q ↦ IsCoprime (p : ℤ) (q : ℤ) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.isCoprime
    have hprod_dvd : (∏ p ∈ b.primeFactors, (p : ℤ)) ∣ (d₁ : ℤ) - (d₂ : ℤ) :=
      Finset.prod_dvd_of_coprime hcop_pair hdvd_p
    have hb_dvd : (b : ℤ) ∣ (d₁ : ℤ) - (d₂ : ℤ) := by
      have : (∏ p ∈ b.primeFactors, (p : ℤ)) = (b : ℤ) := by
        simpa [Int.cast_prod] using congrArg (Nat.cast : ℕ → ℤ) hb_prod
      rwa [this] at hprod_dvd
    obtain ⟨m, hm⟩ := hb_dvd
    have hd₁_le : (d₁ : ℤ) ≤ (b : ℤ) - 1 := by omega
    have hd₂_le : (d₂ : ℤ) ≤ (b : ℤ) - 1 := by omega
    have hd₁_ge : (1 : ℤ) ≤ (d₁ : ℤ) := by omega
    have hd₂_ge : (1 : ℤ) ≤ (d₂ : ℤ) := by omega
    have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb_pos
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero, sub_eq_zero] at hm
    exact Int.ofNat.inj hm
  have himg_sub : S.image f ⊆
      Fintype.piFinset fun p : b.primeFactors ↦
        ({(d₀ : ZMod p.val), (d₀ : ZMod p.val)⁻¹} : Finset (ZMod p.val)) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨d, hd, rfl⟩
    rw [Fintype.mem_piFinset]
    intro p
    have hd_mem := Finset.mem_filter.mp hd
    have hd_cop : IsCoprime (d : ℤ) (b : ℤ) := Nat.Coprime.isCoprime hd_mem.2.1
    have hd_eq : TauCeti.dedekindSum (d : ℤ) (b : ℤ) = TauCeti.dedekindSum (d₀ : ℤ) (b : ℤ) :=
      hd_mem.2.2.trans hd₀_eq.symm
    have hsub0 : (∃ m : ℤ, 12 * TauCeti.dedekindSum (d₀ : ℤ) (b : ℤ) -
        12 * TauCeti.dedekindSum (d : ℤ) (b : ℤ) = (m : ℚ)) := ⟨0, by rw [hd_eq]; ring⟩
    have hb_dvd := (twelve_mul_dedekindSum_sub_mem_int_iff hb_pos hd₀_cop hd_cop).mp hsub0
    have hp_dvd_b : (p.val : ℤ) ∣ (b : ℤ) := mod_cast Nat.dvd_of_mem_primeFactors p.property
    have hp_dvd := dvd_trans hp_dvd_b hb_dvd
    have hzmod :
        ((d₀ : ZMod p.val) - (d : ZMod p.val)) *
          ((d₀ : ZMod p.val) * (d : ZMod p.val) - 1) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p.val).mpr hp_dvd
    let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hzmod with h1 | h2
    · left; exact (sub_eq_zero.mp h1).symm
    · right
      have hmul : (d₀ : ZMod p.val) * (d : ZMod p.val) = 1 := sub_eq_zero.mp h2
      exact eq_inv_of_mul_eq_one_right hmul
  calc S.card
    _ = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Fintype.piFinset fun p : b.primeFactors ↦
          ({(d₀ : ZMod p.val), (d₀ : ZMod p.val)⁻¹} : Finset (ZMod p.val))).card :=
        Finset.card_le_card himg_sub
    _ = ∏ p : b.primeFactors,
          ({(d₀ : ZMod p.val), (d₀ : ZMod p.val)⁻¹} : Finset (ZMod p.val)).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _p : b.primeFactors, 2 := by
        gcongr with p
        exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 ^ b.primeFactors.card := by simp

end EqualityCriteria

end GaussSum
