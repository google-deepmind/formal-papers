/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

/-!
# Centered Residues, Balanced Radix Splitting, and Direct CRT

This module develops residue-number-system (RNS) and exact modular arithmetic infrastructure over
`ℤ`, proved unconditionally under standard Lean axioms:

1. Integer-cast bridges for Mathlib's symmetric centered residue `ZMod.valMinAbs`
   (`PaperLib.Int.valMinAbs_intCast_modEq`, `PaperLib.Int.valMinAbs_intCast_eq_self_of_bounds`,
   and `PaperLib.Int.valMinAbs_intCast_eq_self_of_abs_lt_half`);
2. Balanced radix splitting via core `Int.bdiv` and `Int.bmod`, general even-base digit and sum
   bounds (`PaperLib.Int.abs_bmod_le`, `PaperLib.Int.bmod_bounds_of_even`,
   `PaperLib.Int.bdiv_bounds_of_even`, `PaperLib.Int.abs_bdiv_le_of_even`,
   `PaperLib.Int.bdiv_bmod_bounds_of_even`, `PaperLib.Int.bdiv_bmod_bounds_of_even_of_abs_le`), and
   the exact Karatsuba product and inner-product identities (`PaperLib.Int.karatsuba_mul`,
   `PaperLib.Int.bdiv_bmod_karatsuba_mul`, and `PaperLib.Finset.sum_karatsuba_mul`);
3. Direct Chinese Remainder Theorem reconstruction for pairwise coprime positive moduli
   `m : Fin L → ℕ` (`PaperLib.Int.rnsProd`, `PaperLib.Int.rnsCofactor`,
   `PaperLib.Int.rnsInvCofactor`, `PaperLib.Int.directCrtWeight`, `PaperLib.Int.directCrtSum`,
   `PaperLib.Int.directCrtQuotExact`, `PaperLib.Int.directCrtRemExact`,
   `PaperLib.Int.directCrtSigned`, `PaperLib.Int.directCrtCorrected`), fractional quotient
   identities over characteristic-zero fields, floor-approximation stability, exact signed CRT
   recovery (`2 * |z| < rnsProd m`), RNS matrix multiplication, base-`B` modular digit reduction
   (`PaperLib.Int.sum_digits_modEq`, `PaperLib.Int.sum_digits_modEq_valMinAbs`), and radix-`R`
   carry propagation for batched CRT.

## Main definitions

* `PaperLib.Int.rnsProd`, `PaperLib.Int.rnsCofactor`, `PaperLib.Int.rnsInvCofactor`,
  `PaperLib.Int.directCrtWeight`, `PaperLib.Int.directCrtSum`, `PaperLib.Int.directCrtQuotExact`,
  `PaperLib.Int.directCrtRemExact`, `PaperLib.Int.directCrtSigned`,
  `PaperLib.Int.directCrtCorrected`: direct Chinese Remainder Theorem reconstruction operators.
* `PaperLib.Int.radixCarrySeq`, `PaperLib.Int.radixDigitSeq`, `PaperLib.Int.balancedCarrySeq`,
  `PaperLib.Int.balancedDigitSeq`: Euclidean and balanced radix carry and normalized digit
  sequences.

## Main results

* `PaperLib.Int.valMinAbs_intCast_modEq`, `PaperLib.Int.valMinAbs_intCast_eq_self_of_bounds`,
  `PaperLib.Int.valMinAbs_intCast_eq_self_of_abs_lt_half`.
* `PaperLib.Int.abs_bmod_le`, `PaperLib.Int.bmod_bounds_of_even`,
  `PaperLib.Int.bdiv_bounds_of_even`, `PaperLib.Int.abs_bdiv_le_of_even`,
  `PaperLib.Int.bdiv_bmod_bounds_of_even`, `PaperLib.Int.bdiv_bmod_bounds_of_even_of_abs_le`,
  `PaperLib.Int.karatsuba_mul`, `PaperLib.Int.bdiv_bmod_karatsuba_mul`,
  `PaperLib.Finset.sum_karatsuba_mul`.
* `PaperLib.Int.rnsCofactor_mul`, `PaperLib.Int.coprime_rnsCofactor_self`,
  `PaperLib.Int.directCrtSum_div_rnsProd_eq_sum_div`,
  `PaperLib.Int.directCrtQuotExact_eq_floor_sum_div`, `PaperLib.Int.directCrtQuotExact_lt`,
  `PaperLib.Int.directCrtCorrected_bounds`, `PaperLib.Int.directCrtCorrected_eq_directCrtRemExact`,
  `PaperLib.Int.abs_floor_sub_directCrtQuotExact_le_one`, `PaperLib.Int.directCrtRemExact_modEq`,
  `PaperLib.Int.directCrtSigned_modEq`, `PaperLib.Int.directCrtSigned_eq_of_abs_lt_half`,
  `PaperLib.Int.directCrtSigned_matrix_mul`, `PaperLib.Int.directCrtSigned_matrix_mul_valMinAbs`.
* `PaperLib.Int.sum_digits_modEq`, `PaperLib.Int.sum_digits_modEq_valMinAbs`,
  `PaperLib.Int.radix_carry_propagate`, `PaperLib.Int.radix_carry_propagate_ediv`,
  `PaperLib.Int.radix_carry_propagate_balanced`, `PaperLib.Int.directCrtSigned_radix_batch`.

## References

* D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*, 2nd ed.,
  Addison-Wesley, 1981, Section 4.3.2.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, doi:10.1017/cbo9781139856065.
* A. Karatsuba and Yu. Ofman, *Multiplication of many-digital numbers by automatic computers*,
  Dokl. Akad. Nauk SSSR **145** (1962), 293–294.
* Tomonori Kouya, *Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication
  on Intel AMX-INT8 and Arm SVE2-i8mm*, arXiv:2609.27831 (2026) (source licensed under CC BY
  4.0).

## Tags

residue number system, centered residue, Chinese remainder theorem, balanced radix, Karatsuba
-/

public section

namespace PaperLib

namespace Int

private theorem modEq_sum {ι : Type*} {s : Finset ι} {m : ℤ} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-! ### 1. Centered modulo bridges for `ZMod.valMinAbs` -/

/-- `(x : ZMod m).valMinAbs` is congruent to `x` modulo `m`. -/
theorem valMinAbs_intCast_modEq (x : ℤ) (m : ℕ) : (x : ZMod m).valMinAbs ≡ x [ZMOD m] :=
  (ZMod.intCast_eq_intCast_iff _ _ _).mp (ZMod.coe_valMinAbs (x : ZMod m))

/-- An integer in `(-(m : ℤ) / 2, (m : ℤ) / 2]` is fixed by `(· : ZMod m).valMinAbs`. -/
theorem valMinAbs_intCast_eq_self_of_bounds {z : ℤ} {m : ℕ}
    (hlo : -(m : ℤ) / 2 < z) (hhi : z ≤ (m : ℤ) / 2) : (z : ZMod m).valMinAbs = z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, neg_zero, _root_.Int.zero_ediv] at hlo hhi
    omega
  · have : NeZero m := ⟨hm.ne'⟩
    exact (ZMod.valMinAbs_spec (z : ZMod m) z).mpr ⟨rfl, by omega, by omega⟩

/-- Exact recovery `(z : ZMod m).valMinAbs = z` under the symmetric strict bound
`2 * |z| < m`. -/
theorem valMinAbs_intCast_eq_self_of_abs_lt_half {z : ℤ} {m : ℕ} (hz : 2 * |z| < m) :
    (z : ZMod m).valMinAbs = z := by
  have h1 := le_abs_self z
  have h2 := neg_le_abs z
  exact valMinAbs_intCast_eq_self_of_bounds (by omega) (by omega)

/-! ### 2. Balanced radix splitting (`Int.bdiv`/`Int.bmod`) and Karatsuba identity -/

/-- Absolute-value bound `|r.bmod B| ≤ B / 2` for positive bases `B`. -/
theorem abs_bmod_le {r : ℤ} {B : ℕ} (hB : 0 < B) : |r.bmod B| ≤ ((B / 2 : ℕ) : ℤ) := by
  have hlo := _root_.Int.le_bmod (x := r) hB
  have hhi := _root_.Int.bmod_le (x := r) hB
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Half-open interval bounds `-(B / 2) ≤ r.bmod B < B / 2` for positive even bases `B`. -/
theorem bmod_bounds_of_even {r : ℤ} {B : ℕ} (hB : 0 < B) (hBeven : Even B) :
    -((B / 2 : ℕ) : ℤ) ≤ r.bmod B ∧ r.bmod B < ((B / 2 : ℕ) : ℤ) := by
  rcases hBeven with ⟨k, rfl⟩
  have hlo := _root_.Int.le_bmod (x := r) hB
  have hlt := _root_.Int.bmod_lt (x := r) hB
  omega

/-- Interval bounds `-(H : ℤ) ≤ r.bdiv B ≤ H` for positive even bases `B` when
`r ∈ [-(H * B + B / 2), H * B + B / 2 - 1]`. -/
theorem bdiv_bounds_of_even {r : ℤ} {B H : ℕ} (hB : 0 < B) (hBeven : Even B)
    (hlo : -((H : ℤ) * B + (B / 2 : ℕ)) ≤ r) (hhi : r ≤ (H : ℤ) * B + (B / 2 : ℕ) - 1) :
    -(H : ℤ) ≤ r.bdiv B ∧ r.bdiv B ≤ H := by
  have hdecomp := _root_.Int.bdiv_add_bmod' r B
  have ⟨hmod_lo, hmod_hi⟩ := bmod_bounds_of_even (r := r) hB hBeven
  have hBpos : (0 : ℤ) < B := _root_.Int.natCast_pos.mpr hB
  have hBhalf : 2 * ((B / 2 : ℕ) : ℤ) = B := by rcases hBeven with ⟨k, rfl⟩; omega
  constructor <;> nlinarith

/-- Absolute-value bound `|r.bdiv B| ≤ H` for positive even bases `B` when
`r ∈ [-(H * B + B / 2), H * B + B / 2 - 1]`. -/
theorem abs_bdiv_le_of_even {r : ℤ} {B H : ℕ} (hB : 0 < B) (hBeven : Even B)
    (hlo : -((H : ℤ) * B + (B / 2 : ℕ)) ≤ r) (hhi : r ≤ (H : ℤ) * B + (B / 2 : ℕ) - 1) :
    |r.bdiv B| ≤ H :=
  abs_le.mpr (bdiv_bounds_of_even hB hBeven hlo hhi)

/-- Combined balanced digit and digit-sum bounds for positive even bases `B` when
`r ∈ [-(H * B + B / 2), H * B + B / 2 - 1]`. -/
theorem bdiv_bmod_bounds_of_even {r : ℤ} {B H : ℕ} (hB : 0 < B) (hBeven : Even B)
    (hlo : -((H : ℤ) * B + (B / 2 : ℕ)) ≤ r) (hhi : r ≤ (H : ℤ) * B + (B / 2 : ℕ) - 1) :
    |r.bmod B| ≤ ((B / 2 : ℕ) : ℤ) ∧ |r.bdiv B| ≤ H ∧
      |r.bmod B + r.bdiv B| ≤ ((B / 2 : ℕ) : ℤ) + H := by
  have hlow : |r.bmod B| ≤ ((B / 2 : ℕ) : ℤ) := abs_bmod_le hB
  have hhigh : |r.bdiv B| ≤ H := abs_bdiv_le_of_even hB hBeven hlo hhi
  exact ⟨hlow, hhigh, (abs_add_le _ _).trans (add_le_add hlow hhigh)⟩

/-- Combined balanced digit and digit-sum bounds under the symmetric range
`|r| ≤ H * B + B / 2 - 1` for positive even bases `B`. -/
theorem bdiv_bmod_bounds_of_even_of_abs_le {r : ℤ} {B H : ℕ} (hB : 0 < B) (hBeven : Even B)
    (hr : |r| ≤ (H : ℤ) * B + (B / 2 : ℕ) - 1) :
    |r.bmod B| ≤ ((B / 2 : ℕ) : ℤ) ∧ |r.bdiv B| ≤ H ∧
      |r.bmod B + r.bdiv B| ≤ ((B / 2 : ℕ) : ℤ) + H := by
  have ⟨hlo, hhi⟩ := abs_le.mp hr
  exact bdiv_bmod_bounds_of_even hB hBeven (by omega) hhi

/-- Exact three-product Karatsuba identity over any commutative ring. -/
theorem karatsuba_mul {R : Type*} [CommRing R] (B a₀ a₁ b₀ b₁ : R) :
    (a₀ + B * a₁) * (b₀ + B * b₁) =
      a₀ * b₀ + B * ((a₀ + a₁) * (b₀ + b₁) - a₀ * b₀ - a₁ * b₁) + B ^ 2 * (a₁ * b₁) := by
  ring

/-- Three-product Karatsuba multiplication identity applied to `Int.bmod` and `Int.bdiv`
balanced radix-`B` digits. -/
theorem bdiv_bmod_karatsuba_mul (B : ℕ) (x y : ℤ) :
    x * y =
      x.bmod B * y.bmod B +
        (B : ℤ) * ((x.bmod B + x.bdiv B) * (y.bmod B + y.bdiv B) -
          x.bmod B * y.bmod B - x.bdiv B * y.bdiv B) +
        (B : ℤ) ^ 2 * (x.bdiv B * y.bdiv B) := by
  conv_lhs =>
    rw [← _root_.Int.bmod_add_bdiv' x B, ← _root_.Int.bmod_add_bdiv' y B,
      mul_comm (x.bdiv B) (B : ℤ), mul_comm (y.bdiv B) (B : ℤ)]
  exact karatsuba_mul (B : ℤ) _ _ _ _

end Int

namespace Finset

/-- Exact Karatsuba decomposition for inner products over any commutative ring. -/
theorem sum_karatsuba_mul {ι R : Type*} [CommRing R] (s : _root_.Finset ι) (B : R)
    (a₀ a₁ b₀ b₁ : ι → R) :
    ∑ i ∈ s, (a₀ i + B * a₁ i) * (b₀ i + B * b₁ i) =
      (∑ i ∈ s, a₀ i * b₀ i) +
        B * ((∑ i ∈ s, (a₀ i + a₁ i) * (b₀ i + b₁ i)) -
          (∑ i ∈ s, a₀ i * b₀ i) - (∑ i ∈ s, a₁ i * b₁ i)) +
        B ^ 2 * (∑ i ∈ s, a₁ i * b₁ i) := by
  simp_rw [Int.karatsuba_mul, _root_.Finset.sum_add_distrib, ← _root_.Finset.mul_sum,
    _root_.Finset.sum_sub_distrib]

end Finset

namespace Int

/-! ### 3. Direct CRT for pairwise coprime moduli -/

/-- Product `M = ∏ ℓ, m ℓ` of an RNS modulus tuple `m : Fin L → ℕ`. -/
@[expose] def rnsProd {L : ℕ} (m : Fin L → ℕ) : ℕ := ∏ ℓ : Fin L, m ℓ

/-- RNS cofactor `M_ℓ = ∏ j ≠ ℓ, m j`. -/
@[expose] def rnsCofactor {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) : ℕ :=
  ∏ j ∈ _root_.Finset.univ.erase ℓ, m j

/-- Canonical modular inverse `γ_ℓ ∈ [0, m ℓ)` of `rnsCofactor m ℓ` modulo `m ℓ`
(defined as `0` when `m ℓ = 0`). -/
@[expose] def rnsInvCofactor {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) : ℕ :=
  if h : m ℓ = 0 then 0
  else
    let : NeZero (m ℓ) := ⟨h⟩
    ((rnsCofactor m ℓ : ZMod (m ℓ))⁻¹).val

/-- CRT basis weight `w_ℓ = rnsCofactor m ℓ * rnsInvCofactor m ℓ`. -/
@[expose] def directCrtWeight {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) : ℕ :=
  rnsCofactor m ℓ * rnsInvCofactor m ℓ

/-- Exact unreduced direct CRT sum `S = ∑ ℓ, ((u ℓ * γ_ℓ) % m ℓ) * M_ℓ`. -/
@[expose] def directCrtSum {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) : ℤ :=
  ∑ ℓ : Fin L, ((u ℓ * (rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ)) * (rnsCofactor m ℓ : ℤ)

/-- Exact CRT quotient `α = directCrtSum m u / rnsProd m`. -/
@[expose] def directCrtQuotExact {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) : ℤ :=
  directCrtSum m u / (rnsProd m : ℤ)

/-- Exact CRT remainder `directCrtSum m u % rnsProd m` in `[0, rnsProd m)`. -/
@[expose] def directCrtRemExact {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) : ℤ :=
  directCrtSum m u % (rnsProd m : ℤ)

/-- Signed centered CRT reconstruction `(directCrtRemExact m u : ZMod (rnsProd m)).valMinAbs`. -/
@[expose] def directCrtSigned {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) : ℤ :=
  (directCrtRemExact m u : ZMod (rnsProd m)).valMinAbs

/-- Approximate-quotient CRT correction using a single branch adjustment by `±rnsProd m`. -/
@[expose] def directCrtCorrected {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) (αhat : ℤ) : ℤ :=
  let M : ℤ := rnsProd m
  let raw := directCrtSum m u - αhat * M
  if raw < 0 then raw + M else if M ≤ raw then raw - M else raw

/-- Positivity of the modulus product `rnsProd m` when every modulus is positive. -/
theorem rnsProd_pos {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) : 0 < rnsProd m :=
  _root_.Finset.prod_pos fun ℓ _ ↦ hm ℓ

/-- Positivity of each cofactor `rnsCofactor m ℓ` when every modulus is positive. -/
theorem rnsCofactor_pos {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (ℓ : Fin L) :
    0 < rnsCofactor m ℓ := _root_.Finset.prod_pos fun j _ ↦ hm j

/-- Factorization identity `rnsCofactor m ℓ * m ℓ = rnsProd m`. -/
@[simp]
theorem rnsCofactor_mul {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) :
    rnsCofactor m ℓ * m ℓ = rnsProd m := by
  rw [mul_comm, rnsCofactor, rnsProd]
  exact _root_.Finset.mul_prod_erase _root_.Finset.univ m (_root_.Finset.mem_univ ℓ)

private theorem mul_rnsCofactor {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) :
    m ℓ * rnsCofactor m ℓ = rnsProd m := by rw [mul_comm, rnsCofactor_mul]

/-- Each modulus `m ℓ` divides `rnsProd m`. -/
theorem dvd_rnsProd {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) : m ℓ ∣ rnsProd m :=
  ⟨rnsCofactor m ℓ, (mul_rnsCofactor m ℓ).symm⟩

/-- Every modulus `m j` with `j ≠ ℓ` divides the cofactor `rnsCofactor m ℓ`. -/
theorem dvd_rnsCofactor {L : ℕ} (m : Fin L → ℕ) {j ℓ : Fin L} (hj : j ≠ ℓ) :
    m j ∣ rnsCofactor m ℓ :=
  _root_.Finset.dvd_prod_of_mem m (_root_.Finset.mem_erase.mpr ⟨hj, _root_.Finset.mem_univ j⟩)

/-- For pairwise coprime moduli, each cofactor `rnsCofactor m ℓ` is coprime to `m ℓ`. -/
theorem coprime_rnsCofactor_self {L : ℕ} {m : Fin L → ℕ}
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (ℓ : Fin L) :
    Nat.Coprime (rnsCofactor m ℓ) (m ℓ) :=
  Nat.coprime_prod_left_iff.mpr fun _ hj ↦ hcop (_root_.Finset.ne_of_mem_erase hj)

/-- Strict upper bound `rnsInvCofactor m ℓ < m ℓ` for positive moduli. -/
theorem rnsInvCofactor_lt {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (ℓ : Fin L) :
    rnsInvCofactor m ℓ < m ℓ := by
  have hne : m ℓ ≠ 0 := (hm ℓ).ne'
  let : NeZero (m ℓ) := ⟨hne⟩
  simpa [rnsInvCofactor, hne] using ZMod.val_lt ((rnsCofactor m ℓ : ZMod (m ℓ))⁻¹)

/-- Modular inverse property `rnsCofactor m ℓ * rnsInvCofactor m ℓ ≡ 1 [ZMOD m ℓ]`. -/
theorem mul_rnsInvCofactor_modEq {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (ℓ : Fin L) :
    (rnsCofactor m ℓ : ℤ) * (rnsInvCofactor m ℓ : ℤ) ≡ 1 [ZMOD m ℓ] := by
  have hne : m ℓ ≠ 0 := (hm ℓ).ne'
  let : NeZero (m ℓ) := ⟨hne⟩
  have hunit : IsUnit (rnsCofactor m ℓ : ZMod (m ℓ)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (coprime_rnsCofactor_self hcop ℓ)
  have hmul : (rnsCofactor m ℓ : ZMod (m ℓ)) * (rnsCofactor m ℓ : ZMod (m ℓ))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hunit
  have hnat : ((rnsCofactor m ℓ * rnsInvCofactor m ℓ : ℕ) : ZMod (m ℓ)) = (1 : ℕ) := by
    simp [rnsInvCofactor, hne, hmul]
  simpa [Nat.cast_mul] using
    _root_.Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hnat)

/-- Diagonal CRT basis weight congruence `directCrtWeight m ℓ ≡ 1 [ZMOD m ℓ]`. -/
theorem directCrtWeight_modEq_one {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (ℓ : Fin L) :
    (directCrtWeight m ℓ : ℤ) ≡ 1 [ZMOD m ℓ] := by
  simpa [directCrtWeight, Nat.cast_mul] using mul_rnsInvCofactor_modEq hm hcop ℓ

/-- Off-diagonal CRT basis weight congruence `directCrtWeight m ℓ ≡ 0 [ZMOD m j]` for `j ≠ ℓ`. -/
theorem directCrtWeight_modEq_zero {L : ℕ} (m : Fin L → ℕ) {j ℓ : Fin L} (hj : j ≠ ℓ) :
    (directCrtWeight m ℓ : ℤ) ≡ 0 [ZMOD m j] := by
  rw [_root_.Int.modEq_zero_iff_dvd]
  exact _root_.Int.natCast_dvd_natCast.mpr (dvd_trans (dvd_rnsCofactor m hj) (dvd_mul_right _ _))

/-- Nonnegativity of `PaperLib.Int.directCrtSum` for positive moduli. -/
theorem directCrtSum_nonneg {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) :
    0 ≤ directCrtSum m u :=
  _root_.Finset.sum_nonneg fun ℓ _ ↦
    mul_nonneg (_root_.Int.emod_nonneg _ (_root_.Int.natCast_pos.mpr (hm ℓ)).ne')
      (_root_.Int.natCast_nonneg _)

/-- Exact representation of `directCrtSum m u` as a sum of modulo-`rnsProd m` weighted terms. -/
theorem directCrtSum_eq_sum_mul_directCrtWeight_emod {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) :
    directCrtSum m u =
      ∑ ℓ : Fin L, (u ℓ * (directCrtWeight m ℓ : ℤ)) % (rnsProd m : ℤ) := by
  refine _root_.Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hMℓ : (0 : ℤ) < rnsCofactor m ℓ := _root_.Int.natCast_pos.mpr (rnsCofactor_pos hm ℓ)
  have hprod : (rnsProd m : ℤ) = (rnsCofactor m ℓ : ℤ) * (m ℓ : ℤ) := by
    exact_mod_cast (rnsCofactor_mul m ℓ).symm
  rw [directCrtWeight, Nat.cast_mul, ← mul_assoc, hprod,
    mul_comm ((u ℓ * (rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ)) (rnsCofactor m ℓ : ℤ),
    show u ℓ * (rnsCofactor m ℓ : ℤ) * (rnsInvCofactor m ℓ : ℤ) =
      (rnsCofactor m ℓ : ℤ) * (u ℓ * (rnsInvCofactor m ℓ : ℤ)) by ring]
  exact (_root_.Int.mul_emod_mul_of_pos _ _ hMℓ).symm

/-- Congruence of `directCrtSum m u` with the unreduced weighted sum modulo `rnsProd m`. -/
theorem directCrtSum_modEq_sum_mul_directCrtWeight {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) :
    directCrtSum m u ≡ ∑ ℓ : Fin L, u ℓ * (directCrtWeight m ℓ : ℤ) [ZMOD rnsProd m] := by
  rw [directCrtSum_eq_sum_mul_directCrtWeight_emod hm]
  exact modEq_sum fun ℓ _ ↦ _root_.Int.mod_modEq _ _

/-- Exact fractional quotient identity `directCrtSum m u / rnsProd m = ∑ ℓ, v_ℓ / m_ℓ` over any
characteristic-zero field `K`. -/
theorem directCrtSum_div_rnsProd_eq_sum_div {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : Fin L → ℤ) {K : Type*} [Field K] [CharZero K] :
    (directCrtSum m u : K) / (rnsProd m : K) =
      ∑ ℓ : Fin L, (((u ℓ * (rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ) : ℤ) : K) / (m ℓ : K) := by
  rw [directCrtSum, _root_.Int.cast_sum, _root_.Finset.sum_div]
  refine _root_.Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hMℓ_ne : (rnsCofactor m ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (rnsCofactor_pos hm ℓ).ne'
  have hprod : (rnsProd m : K) = (m ℓ : K) * (rnsCofactor m ℓ : K) := by
    exact_mod_cast (mul_rnsCofactor m ℓ).symm
  rw [_root_.Int.cast_mul, _root_.Int.cast_natCast, hprod]
  exact mul_div_mul_right _ _ hMℓ_ne

/-- Euclidean division decomposition relating `directCrtQuotExact` and `directCrtRemExact`. -/
@[simp]
theorem directCrtQuotExact_mul_add_rem {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) :
    (rnsProd m : ℤ) * directCrtQuotExact m u + directCrtRemExact m u = directCrtSum m u :=
  _root_.Int.mul_ediv_add_emod _ _

/-- Nonnegativity of `PaperLib.Int.directCrtRemExact` for positive moduli. -/
theorem directCrtRemExact_nonneg {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) :
    0 ≤ directCrtRemExact m u :=
  _root_.Int.emod_nonneg _ (_root_.Int.natCast_pos.mpr (rnsProd_pos hm)).ne'

/-- Strict upper bound `directCrtRemExact m u < rnsProd m` for positive moduli. -/
theorem directCrtRemExact_lt {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) :
    directCrtRemExact m u < rnsProd m :=
  _root_.Int.emod_lt_of_pos _ (_root_.Int.natCast_pos.mpr (rnsProd_pos hm))

/-- Nonnegativity of `PaperLib.Int.directCrtQuotExact` for positive moduli. -/
theorem directCrtQuotExact_nonneg {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) :
    0 ≤ directCrtQuotExact m u :=
  _root_.Int.ediv_nonneg (directCrtSum_nonneg hm u) (_root_.Int.natCast_nonneg _)

/-- Strict upper bound `directCrtQuotExact m u < L` for `L > 0` positive moduli. -/
theorem directCrtQuotExact_lt {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : Fin L → ℤ) : directCrtQuotExact m u < L := by
  have hM_pos : (0 : ℤ) < rnsProd m := _root_.Int.natCast_pos.mpr (rnsProd_pos hm)
  have hsum_lt : directCrtSum m u < ∑ _ℓ : Fin L, (rnsProd m : ℤ) := by
    refine _root_.Finset.sum_lt_sum_of_nonempty ⟨⟨0, hL⟩, _root_.Finset.mem_univ _⟩ fun ℓ _ ↦ ?_
    have hprod : (rnsProd m : ℤ) = (m ℓ : ℤ) * (rnsCofactor m ℓ : ℤ) := by
      exact_mod_cast (mul_rnsCofactor m ℓ).symm
    rw [hprod]
    exact mul_lt_mul_of_pos_right (_root_.Int.emod_lt_of_pos _ (_root_.Int.natCast_pos.mpr (hm ℓ)))
      (_root_.Int.natCast_pos.mpr (rnsCofactor_pos hm ℓ))
  rw [_root_.Finset.sum_const, _root_.Finset.card_fin, nsmul_eq_mul] at hsum_lt
  exact _root_.Int.ediv_lt_of_lt_mul hM_pos hsum_lt

/-- Exact floor formula for `directCrtQuotExact m u` over any strictly ordered floor field `K`. -/
theorem directCrtQuotExact_eq_floor_sum_div {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : Fin L → ℤ) {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] :
    directCrtQuotExact m u =
      ⌊∑ ℓ : Fin L, (((u ℓ * (rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ) : ℤ) : K) / (m ℓ : K)⌋ := by
  rw [← directCrtSum_div_rnsProd_eq_sum_div hm u]
  symm; rw [_root_.Int.floor_eq_iff]
  have hM_pos : (0 : K) < (rnsProd m : K) := Nat.cast_pos.mpr (rnsProd_pos hm)
  have hdecomp : (directCrtSum m u : K) =
      (directCrtQuotExact m u : K) * (rnsProd m : K) + (directCrtRemExact m u : K) := by
    exact_mod_cast (by linarith [directCrtQuotExact_mul_add_rem m u] :
      directCrtSum m u = directCrtQuotExact m u * (rnsProd m : ℤ) + directCrtRemExact m u)
  have hrem_nonneg : (0 : K) ≤ (directCrtRemExact m u : K) := by
    exact_mod_cast directCrtRemExact_nonneg hm u
  have hrem_lt : (directCrtRemExact m u : K) < (rnsProd m : K) := by
    exact_mod_cast directCrtRemExact_lt hm u
  exact ⟨by rw [le_div_iff₀ hM_pos]; linarith,
    by rw [div_lt_iff₀ hM_pos, add_mul, one_mul]; linarith⟩

/-- Floor stability: if `|a - b| < 1` in a strictly ordered floor ring, then
`|⌊a⌋ - ⌊b⌋| ≤ 1`. -/
theorem abs_floor_sub_floor_le_one_of_abs_sub_lt_one {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] {a b : K} (h : |a - b| < 1) :
    |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  rcases abs_sub_lt_iff.mp h with ⟨h1, h2⟩
  have hle : (⌊b⌋ : K) ≤ b := _root_.Int.floor_le b
  have hlt : b < (⌊b⌋ : K) + 1 := _root_.Int.lt_floor_add_one b
  have hlo_lt : ((⌊b⌋ - 1 : ℤ) : K) < a := by
    rw [_root_.Int.cast_sub, _root_.Int.cast_one]
    exact lt_of_le_of_lt (sub_le_sub_right hle 1)
      (sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact sub_lt_iff_lt_add.mp h2))
  have hhi_lt : a < ((⌊b⌋ + 2 : ℤ) : K) := by
    have ha2 : a < (⌊b⌋ : K) + 1 + 1 :=
      lt_trans (by rw [add_comm]; exact sub_lt_iff_lt_add.mp h1) (add_lt_add_left hlt 1)
    have h2eq : ((⌊b⌋ + 2 : ℤ) : K) = (⌊b⌋ : K) + 1 + 1 := by
      rw [_root_.Int.cast_add, add_assoc]; congr 1; norm_num
    exact h2eq ▸ ha2
  have hlo : ⌊b⌋ - 1 ≤ ⌊a⌋ := _root_.Int.le_floor.mpr hlo_lt.le
  have hhi : ⌊a⌋ < ⌊b⌋ + 2 := _root_.Int.floor_lt.mpr hhi_lt
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Any approximation `sApprox` within strictly less than `1` of the fractional CRT sum has floor
within `1` of `directCrtQuotExact m u`. -/
theorem abs_floor_sub_directCrtQuotExact_le_one {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : Fin L → ℤ) {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] {sApprox : K}
    (hs : |sApprox -
      ∑ ℓ : Fin L, (((u ℓ * (rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ) : ℤ) : K) / (m ℓ : K)| < 1) :
    |⌊sApprox⌋ - directCrtQuotExact m u| ≤ 1 := by
  rw [directCrtQuotExact_eq_floor_sum_div hm u (K := K)]
  exact abs_floor_sub_floor_le_one_of_abs_sub_lt_one hs

/-- Single-step quotient correction recovers `directCrtRemExact m u` whenever
`|αhat - directCrtQuotExact m u| ≤ 1`. -/
theorem directCrtCorrected_eq_directCrtRemExact {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : Fin L → ℤ) {αhat : ℤ} (hα : |αhat - directCrtQuotExact m u| ≤ 1) :
    directCrtCorrected m u αhat = directCrtRemExact m u := by
  have hrem_lo := directCrtRemExact_nonneg hm u
  have hrem_hi := directCrtRemExact_lt hm u
  have hα_abs := abs_le.mp hα
  have hdiff : αhat - directCrtQuotExact m u = -1 ∨
      αhat - directCrtQuotExact m u = 0 ∨ αhat - directCrtQuotExact m u = 1 := by omega
  have hraw : directCrtSum m u - αhat * (rnsProd m : ℤ) =
      directCrtRemExact m u - (αhat - directCrtQuotExact m u) * (rnsProd m : ℤ) := by
    linarith [directCrtQuotExact_mul_add_rem m u]
  dsimp only [directCrtCorrected]
  rw [hraw]
  rcases hdiff with h | h | h <;> rw [h]
  · simp only [neg_one_mul, sub_neg_eq_add]; split_ifs <;> linarith
  · simp only [zero_mul, sub_zero]; split_ifs <;> linarith
  · simp only [one_mul]; split_ifs <;> linarith

/-- Canonical range bounds `0 ≤ directCrtCorrected m u αhat < rnsProd m` under `±1` quotient
accuracy. -/
theorem directCrtCorrected_bounds {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : Fin L → ℤ) {αhat : ℤ} (hα : |αhat - directCrtQuotExact m u| ≤ 1) :
    0 ≤ directCrtCorrected m u αhat ∧ directCrtCorrected m u αhat < rnsProd m := by
  rw [directCrtCorrected_eq_directCrtRemExact hm u hα]
  exact ⟨directCrtRemExact_nonneg hm u, directCrtRemExact_lt hm u⟩

/-- Componentwise CRT congruence `directCrtSum m u ≡ u ℓ [ZMOD m ℓ]`. -/
theorem directCrtSum_modEq {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (u : Fin L → ℤ) (ℓ : Fin L) :
    directCrtSum m u ≡ u ℓ [ZMOD m ℓ] := by
  have h1 : directCrtSum m u ≡ ∑ j : Fin L, u j * (directCrtWeight m j : ℤ) [ZMOD m ℓ] :=
    (directCrtSum_modEq_sum_mul_directCrtWeight hm u).of_dvd
      (_root_.Int.natCast_dvd_natCast.mpr (dvd_rnsProd m ℓ))
  have h2 : ∑ j : Fin L, u j * (directCrtWeight m j : ℤ) ≡ u ℓ [ZMOD m ℓ] := by
    calc ∑ j : Fin L, u j * (directCrtWeight m j : ℤ)
        ≡ ∑ j : Fin L, (if j = ℓ then u ℓ else 0) [ZMOD m ℓ] := by
          refine modEq_sum fun j _ ↦ ?_
          by_cases hj : j = ℓ
          · subst hj
            simpa using _root_.Int.ModEq.mul_left (u j) (directCrtWeight_modEq_one hm hcop j)
          · simpa [hj] using
              _root_.Int.ModEq.mul_left (u j) (directCrtWeight_modEq_zero m (Ne.symm hj))
      _ = u ℓ := by simp
  exact h1.trans h2

/-- Componentwise CRT congruence `directCrtRemExact m u ≡ u ℓ [ZMOD m ℓ]`. -/
theorem directCrtRemExact_modEq {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (u : Fin L → ℤ) (ℓ : Fin L) :
    directCrtRemExact m u ≡ u ℓ [ZMOD m ℓ] :=
  ((_root_.Int.mod_modEq (directCrtSum m u) (rnsProd m)).of_dvd
    (_root_.Int.natCast_dvd_natCast.mpr (dvd_rnsProd m ℓ))).trans (directCrtSum_modEq hm hcop u ℓ)

/-- Componentwise CRT congruence `directCrtSigned m u ≡ u ℓ [ZMOD m ℓ]`. -/
theorem directCrtSigned_modEq {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (u : Fin L → ℤ) (ℓ : Fin L) :
    directCrtSigned m u ≡ u ℓ [ZMOD m ℓ] :=
  ((valMinAbs_intCast_modEq (directCrtRemExact m u) (rnsProd m)).of_dvd
    (_root_.Int.natCast_dvd_natCast.mpr (dvd_rnsProd m ℓ))).trans
      (directCrtRemExact_modEq hm hcop u ℓ)

private theorem prod_dvd_of_pairwise_coprime {ι : Type*} (s : _root_.Finset ι) {f : ι → ℕ}
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (f i) (f j))) {N : ℕ}
    (hdvd : ∀ i ∈ s, f i ∣ N) : (∏ i ∈ s, f i) ∣ N := by
  induction s using _root_.Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [_root_.Finset.prod_cons]
    have hca : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      (Nat.coprime_prod_left_iff.mpr fun j hj ↦ hcop (fun (h : j = a) ↦ ha (h ▸ hj))).symm
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (_root_.Finset.mem_cons_self a s))
      (ih fun i hi ↦ hdvd i (_root_.Finset.mem_cons_of_mem hi))

/-- Exact signed CRT recovery: if `2 * |z| < rnsProd m` and `u ℓ ≡ z [ZMOD m ℓ]` for all `ℓ`,
then `directCrtSigned m u = z`. -/
theorem directCrtSigned_eq_of_abs_lt_half {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) {u : Fin L → ℤ} {z : ℤ}
    (hz : 2 * |z| < rnsProd m) (hmod : ∀ ℓ, u ℓ ≡ z [ZMOD m ℓ]) :
    directCrtSigned m u = z := by
  have hdvd_nat : rnsProd m ∣ (directCrtSigned m u - z).natAbs := by
    refine prod_dvd_of_pairwise_coprime _root_.Finset.univ hcop fun ℓ _ ↦ ?_
    exact _root_.Int.natCast_dvd.mp (_root_.Int.modEq_iff_dvd.mp
      ((directCrtSigned_modEq hm hcop u ℓ).trans (hmod ℓ)).symm)
  have hmod_prod : directCrtSigned m u ≡ z [ZMOD rnsProd m] :=
    (_root_.Int.modEq_iff_dvd.mpr (_root_.Int.natCast_dvd.mpr hdvd_nat)).symm
  have hcast : (directCrtRemExact m u : ZMod (rnsProd m)) = (z : ZMod (rnsProd m)) := by
    rw [← ZMod.coe_valMinAbs (directCrtRemExact m u : ZMod (rnsProd m))]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod_prod
  rw [directCrtSigned, hcast, valMinAbs_intCast_eq_self_of_abs_lt_half hz]

/-- Exact RNS matrix multiplication via direct signed CRT reconstruction. -/
theorem directCrtSigned_matrix_mul {I K J : Type*} [Fintype K] {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (A : Matrix I K ℤ) (B : Matrix K J ℤ)
    (A_mod : Fin L → Matrix I K ℤ) (B_mod : Fin L → Matrix K J ℤ)
    (hA : ∀ ℓ i k, A_mod ℓ i k ≡ A i k [ZMOD m ℓ])
    (hB : ∀ ℓ k j, B_mod ℓ k j ≡ B k j [ZMOD m ℓ])
    (hbound : ∀ i j, 2 * |(A * B) i j| < rnsProd m) (i : I) (j : J) :
    directCrtSigned m (fun ℓ ↦ (A_mod ℓ * B_mod ℓ) i j) = (A * B) i j := by
  refine directCrtSigned_eq_of_abs_lt_half hm hcop (hbound i j) fun ℓ ↦ ?_
  simp only [Matrix.mul_apply]
  exact modEq_sum fun k _ ↦ (hA ℓ i k).mul (hB ℓ k j)

/-- Exact RNS matrix multiplication with `ZMod.valMinAbs` entry reductions. -/
theorem directCrtSigned_matrix_mul_valMinAbs {I K J : Type*} [Fintype K] {L : ℕ}
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (A : Matrix I K ℤ) (B : Matrix K J ℤ)
    (hbound : ∀ i j, 2 * |(A * B) i j| < rnsProd m) (i : I) (j : J) :
    directCrtSigned m
        (fun ℓ ↦
          (A.map (fun x ↦ (x : ZMod (m ℓ)).valMinAbs) *
            B.map (fun x ↦ (x : ZMod (m ℓ)).valMinAbs)) i j) =
      (A * B) i j :=
  directCrtSigned_matrix_mul hm hcop A B _ _
    (fun ℓ i k ↦ valMinAbs_intCast_modEq (A i k) (m ℓ))
    (fun ℓ k j ↦ valMinAbs_intCast_modEq (B k j) (m ℓ)) hbound i j

/-! ### 4. Base-`B` modular digit reduction and radix-`R` carry propagation -/

/-- Modular compatibility of base-`B` digit sums under congruent digits and bases. -/
theorem sum_digits_modEq {ι : Type*} (s : _root_.Finset ι) (d d' : ι → ℤ) (e : ι → ℕ)
    {B B' : ℤ} {m : ℕ} (hd : ∀ i ∈ s, d' i ≡ d i [ZMOD m]) (hB : B' ≡ B [ZMOD m]) :
    ∑ i ∈ s, d' i * B' ^ e i ≡ ∑ i ∈ s, d i * B ^ e i [ZMOD m] :=
  modEq_sum fun i hi ↦ (hd i hi).mul (hB.pow (e i))

/-- Centered `ZMod.valMinAbs` reduction of a base-`B` digit sum modulo `m`. -/
theorem sum_digits_modEq_valMinAbs {k : ℕ} (d : Fin k → ℤ) (B : ℤ) (m : ℕ) :
    ∑ i : Fin k, (d i : ZMod m).valMinAbs * ((B : ZMod m).valMinAbs) ^ (i : ℕ) ≡
      ∑ i : Fin k, d i * B ^ (i : ℕ) [ZMOD m] :=
  sum_digits_modEq _root_.Finset.univ d (fun i ↦ (d i : ZMod m).valMinAbs) Fin.val
    (fun i _ ↦ valMinAbs_intCast_modEq (d i) m) (valMinAbs_intCast_modEq B m)

/-- Exact telescoping radix-`R` carry-propagation identity for any step-compatible carry
sequence `a j + c j = d j + R * c (j + 1)`. -/
theorem radix_carry_propagate (R : ℤ) (a d c : ℕ → ℤ) (k : ℕ)
    (hstep : ∀ j < k, a j + c j = d j + R * c (j + 1)) :
    c 0 + ∑ j ∈ _root_.Finset.range k, a j * R ^ j =
      (∑ j ∈ _root_.Finset.range k, d j * R ^ j) + c k * R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep_k : a k + c k = d k + R * c (k + 1) := hstep k (Nat.lt_succ_self k)
    have hk := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    rw [_root_.Finset.sum_range_succ, _root_.Finset.sum_range_succ, ← add_assoc, hk]
    have hterm : c k * R ^ k + a k * R ^ k = d k * R ^ k + c (k + 1) * R ^ (k + 1) := by
      calc c k * R ^ k + a k * R ^ k = (a k + c k) * R ^ k := by ring
        _ = (d k + R * c (k + 1)) * R ^ k := by rw [hstep_k]
        _ = d k * R ^ k + c (k + 1) * R ^ (k + 1) := by ring
    linarith

/-- Euclidean radix-`R` carry sequence starting from `0`. -/
@[expose] def radixCarrySeq (R : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => (a j + radixCarrySeq R a j) / R

/-- Euclidean radix-`R` normalized digit sequence. -/
@[expose] def radixDigitSeq (R : ℤ) (a : ℕ → ℤ) (j : ℕ) : ℤ := (a j + radixCarrySeq R a j) % R

/-- Carry-propagation identity specialized to Euclidean radix-`R` normalization. -/
theorem radix_carry_propagate_ediv (R : ℤ) (a : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ _root_.Finset.range k, a j * R ^ j =
      (∑ j ∈ _root_.Finset.range k, radixDigitSeq R a j * R ^ j) +
        radixCarrySeq R a k * R ^ k := by
  have h := radix_carry_propagate R a (radixDigitSeq R a) (radixCarrySeq R a) k fun j _ ↦ by
    rw [radixDigitSeq, radixCarrySeq, add_comm ((a j + radixCarrySeq R a j) % R)]
    exact (_root_.Int.mul_ediv_add_emod (a j + radixCarrySeq R a j) R).symm
  simpa [radixCarrySeq] using h

/-- Canonical digit bounds `0 ≤ radixDigitSeq R a j < R` for positive radix `R`. -/
theorem radixDigitSeq_bounds {R : ℤ} (hR : 0 < R) (a : ℕ → ℤ) (j : ℕ) :
    0 ≤ radixDigitSeq R a j ∧ radixDigitSeq R a j < R :=
  ⟨_root_.Int.emod_nonneg _ hR.ne', _root_.Int.emod_lt_of_pos _ hR⟩

/-- Balanced radix-`B` carry sequence starting from `0`. -/
@[expose] def balancedCarrySeq (B : ℕ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => (a j + balancedCarrySeq B a j).bdiv B

/-- Balanced radix-`B` normalized digit sequence. -/
@[expose] def balancedDigitSeq (B : ℕ) (a : ℕ → ℤ) (j : ℕ) : ℤ :=
  (a j + balancedCarrySeq B a j).bmod B

/-- Carry-propagation identity specialized to balanced radix-`B` normalization. -/
theorem radix_carry_propagate_balanced (B : ℕ) (a : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ _root_.Finset.range k, a j * (B : ℤ) ^ j =
      (∑ j ∈ _root_.Finset.range k, balancedDigitSeq B a j * (B : ℤ) ^ j) +
        balancedCarrySeq B a k * (B : ℤ) ^ k := by
  have h := radix_carry_propagate (B : ℤ) a (balancedDigitSeq B a) (balancedCarrySeq B a) k
    fun j _ ↦ by
      rw [balancedDigitSeq, balancedCarrySeq, mul_comm (B : ℤ)]
      exact (_root_.Int.bmod_add_bdiv' (a j + balancedCarrySeq B a j) B).symm
  simpa [balancedCarrySeq] using h

/-- Balanced digit bounds `-(B / 2) ≤ balancedDigitSeq B a j < B / 2` for positive even `B`. -/
theorem balancedDigitSeq_bounds {B : ℕ} (hB : 0 < B) (hBeven : Even B) (a : ℕ → ℤ) (j : ℕ) :
    -((B / 2 : ℕ) : ℤ) ≤ balancedDigitSeq B a j ∧
      balancedDigitSeq B a j < ((B / 2 : ℕ) : ℤ) :=
  bmod_bounds_of_even hB hBeven

/-- Batched signed CRT reconstruction combined with radix-`R` carry propagation. -/
theorem directCrtSigned_radix_batch {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) (R : ℤ) (a d c : ℕ → ℤ) (k : ℕ)
    (hc0 : c 0 = 0) (hstep : ∀ j < k, a j + c j = d j + R * c (j + 1))
    (u : Fin L → ℤ) (hu : ∀ ℓ, u ℓ ≡ ∑ j ∈ _root_.Finset.range k, a j * R ^ j [ZMOD m ℓ])
    (hbound : 2 * |∑ j ∈ _root_.Finset.range k, a j * R ^ j| < rnsProd m) :
    directCrtSigned m u = (∑ j ∈ _root_.Finset.range k, d j * R ^ j) + c k * R ^ k := by
  have hcarry := radix_carry_propagate R a d c k hstep
  rw [hc0, zero_add] at hcarry
  exact hcarry ▸ directCrtSigned_eq_of_abs_lt_half hm hcop hbound hu

end Int

end PaperLib
