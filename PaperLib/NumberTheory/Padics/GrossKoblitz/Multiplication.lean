module

public import PaperLib.NumberTheory.Padics.MoritaProduct
public import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.RatCast

import Mathlib.Algebra.Order.Floor.BigOperators

/-!
# Teichmüller Multiplicative Characters, Hermite's Identity, and Morita's Multiplication Formula

Teichmüller unit lifts and multiplicative characters on `ZMod p`, cyclic enumeration of
`MulChar (ZMod p) R` over integral domains containing `ℤ_[p]`, canonical embedding
`PaperLib.PadicInt.GrossKoblitz.ofRat` of `p`-integral rationals into `ℤ_[p]`, Hermite's floor and
fractional-part sum identities on `ℚ`, and the Gauss--Morita multiplication formula for
`PadicInt.moritaGamma` at rational arguments with denominator `p - 1` together with its modulo-`1`
shifts and sextic/cubic ratio for `p > 3`.

## Main declarations

* `PaperLib.PadicInt.teichmullerUnits`, `PaperLib.PadicInt.teichmullerMulChar`: Henselian
  Teichmüller lift `(ZMod p)ˣ →* ℤ_[p]ˣ` and character `MulChar (ZMod p) ℤ_[p]`, with reduction,
  torsion, parity, quadratic-character bridge, and cyclic enumeration of `MulChar (ZMod p) R`.
* `PaperLib.PadicInt.GrossKoblitz.ofRat`: canonical embedding of `p`-integral rationals
  `{q : ℚ | ¬ p ∣ q.den}` into `ℤ_[p]`, with denominator preservation under ring operations,
  `Int.fract`, and coprime division.
* `PaperLib.Rat.sum_floor_add_div`, `PaperLib.Rat.sum_fract_add_div`: Hermite's floor and
  fractional-part sums on `ℚ`.
* `PaperLib.PadicInt.prod_moritaGamma_div_sub_one`,
  `PaperLib.PadicInt.moritaGamma_fract_mul_div_sub_one`,
  `PaperLib.PadicInt.moritaGamma_fract_neg_mul_div_sub_one`,
  `PaperLib.PadicInt.moritaGamma_sixth_mul_five_sixths_eq`: Gauss--Morita multiplication formula,
  modulo-`1` shifts, and sextic/cubic identity for `p > 3`.

## References

* Neelam Saikia, *Values of $p$-adic hypergeometric functions, and $p$-adic analogue of Kummer's
  linear identity*, arXiv:2301.10661 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Teichmüller Unit Lift and Multiplicative Character API -/

namespace PaperLib.PadicInt

open _root_.PadicInt

section Teichmuller

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Henselian Teichmüller unit lift `(ZMod p)ˣ →* ℤ_[p]ˣ`, sending each nonzero residue class
modulo `p` to the unique `(p - 1)`-st root of unity in `ℤ_[p]ˣ` reducing to it modulo `p`. -/
noncomputable def teichmullerUnits : (ZMod p)ˣ →* ℤ_[p]ˣ :=
  (TauCeti.teichmuller ℤ_[p]).comp (Units.mapEquiv residueField.symm.toMulEquiv).toMonoidHom

/-- Definitional unfolding of `PadicInt.teichmullerUnits`. -/
theorem teichmullerUnits_def : teichmullerUnits p =
    (TauCeti.teichmuller ℤ_[p]).comp (Units.mapEquiv residueField.symm.toMulEquiv).toMonoidHom := by
  rfl

/-- `PadicInt.teichmullerUnits p` is injective. -/
theorem teichmullerUnits_injective : Function.Injective (teichmullerUnits p) :=
  (TauCeti.teichmuller_injective ℤ_[p]).comp (Units.mapEquiv residueField.symm.toMulEquiv).injective

variable {p}

@[simp, grind =] theorem toZMod_teichmullerUnits (u : (ZMod p)ˣ) :
    ((teichmullerUnits p u : ℤ_[p]ˣ) : ℤ_[p]).toZMod = (u : ZMod p) := by
  have h := RingHom.congr_fun (toZMod_eq_residueField_comp_residue (p := p))
    ((teichmullerUnits p u : ℤ_[p]ˣ) : ℤ_[p])
  simpa [teichmullerUnits_def] using h

@[simp, grind =] theorem teichmullerUnits_pow_sub_one (u : (ZMod p)ˣ) :
    teichmullerUnits p u ^ (p - 1) = 1 := by
  rw [teichmullerUnits_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have h := TauCeti.teichmuller_pow_card_sub_one ℤ_[p]
    (Units.mapEquiv residueField.symm.toMulEquiv u)
  rwa [card_residueField p] at h

theorem teichmullerUnits_eq_iff {x : (ZMod p)ˣ} {u : ℤ_[p]ˣ} :
    teichmullerUnits p x = u ↔ u ^ (p - 1) = 1 ∧ (u : ℤ_[p]).toZMod = (x : ZMod p) := by
  rw [teichmullerUnits_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.teichmuller_eq_iff, card_residueField p]
  refine and_congr_right' ?_
  have h := RingHom.congr_fun (toZMod_eq_residueField_comp_residue (p := p)) (u : ℤ_[p])
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h
  exact ⟨fun hr ↦ by rw [h, hr]; simp, fun ht ↦ residueField.injective (by rw [← h, ht]; simp)⟩

@[simp] theorem teichmullerUnits_two (x : (ZMod 2)ˣ) : teichmullerUnits 2 x = 1 := by
  rw [Subsingleton.elim x 1, map_one]

@[simp] theorem teichmullerUnits_neg_one (hp2 : p ≠ 2) : teichmullerUnits p (-1) = -1 :=
  teichmullerUnits_eq_iff.mpr
    ⟨(Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one).neg_one_pow, by simp⟩

variable (p) in
/-- The Teichmüller multiplicative character `ω_p : MulChar (ZMod p) ℤ_[p]`, extending
`PadicInt.teichmullerUnits p` by zero at `0`. -/
noncomputable def teichmullerMulChar : MulChar (ZMod p) ℤ_[p] :=
  MulChar.ofUnitHom (teichmullerUnits p)

variable (p) in
/-- Definitional unfolding of `PadicInt.teichmullerMulChar`. -/
theorem teichmullerMulChar_def : teichmullerMulChar p = MulChar.ofUnitHom (teichmullerUnits p) := by
  rfl

private lemma teichmullerMulChar_eq_teichmullerChar :
    teichmullerMulChar p = ZMod.teichmullerChar p := by
  rw [teichmullerMulChar_def, teichmullerUnits_def, ZMod.teichmullerChar_def]

@[simp, grind =] theorem teichmullerMulChar_zero : teichmullerMulChar p 0 = 0 := by
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.teichmullerChar_zero p

@[simp, grind =] theorem teichmullerMulChar_coe_unit (u : (ZMod p)ˣ) :
    teichmullerMulChar p (u : ZMod p) = ((teichmullerUnits p u : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [teichmullerMulChar_def, MulChar.ofUnitHom_coe]

/-- On any nonzero `x : ZMod p`, `teichmullerMulChar p x` lifts via `Units.mk0 x hx`. -/
theorem teichmullerMulChar_of_ne_zero {x : ZMod p} (hx : x ≠ 0) :
    teichmullerMulChar p x = ((teichmullerUnits p (Units.mk0 x hx) : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [teichmullerMulChar_eq_teichmullerChar, teichmullerUnits_def]
  exact ZMod.teichmullerChar_apply_of_ne_zero hx

/-- Reducing `teichmullerMulChar p x` modulo `p` recovers `x` for all `x : ZMod p`. -/
@[simp, grind =] theorem toZMod_teichmullerMulChar (x : ZMod p) :
    (teichmullerMulChar p x).toZMod = x := by
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.toZMod_teichmullerChar x

/-- On any nonzero residue `x : ZMod p`, `teichmullerMulChar p x ^ (p - 1) = 1`. -/
theorem teichmullerMulChar_pow_sub_one {x : ZMod p} (hx : x ≠ 0) :
    teichmullerMulChar p x ^ (p - 1) = 1 := by
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.teichmullerChar_pow_sub_one hx

/-- Every value of `teichmullerMulChar p` equals its own `p`-th power in `ℤ_[p]`. -/
theorem teichmullerMulChar_pow_prime (x : ZMod p) :
    teichmullerMulChar p x ^ p = teichmullerMulChar p x := by
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.teichmullerChar_pow_prime x

/-- For an odd prime `p ≠ 2`, `teichmullerMulChar p (-1) = -1`. -/
theorem teichmullerMulChar_neg_one (hp2 : p ≠ 2) : teichmullerMulChar p (-1) = -1 := by
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.teichmullerChar_neg_one hp2

/-- **Quadratic character bridge**: for an odd prime `p ≠ 2` and every `x : ZMod p`,
`(teichmullerMulChar p ^ ((p - 1) / 2)) x = (quadraticChar (ZMod p) x : ℤ_[p])`. -/
theorem teichmullerMulChar_pow_half (hp2 : p ≠ 2) (x : ZMod p) :
    (teichmullerMulChar p ^ ((p - 1) / 2)) x = (quadraticChar (ZMod p) x : ℤ_[p]) := by
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.teichmullerChar_pow_half hp2 x

variable (p) in
/-- `teichmullerMulChar p` has exact multiplicative order `p - 1` in `MulChar (ZMod p) ℤ_[p]`. -/
theorem orderOf_teichmullerMulChar : orderOf (teichmullerMulChar p) = p - 1 := by
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.orderOf_teichmullerChar p

/-- Over any integral domain `R` admitting an injective ring homomorphism `ι : ℤ_[p] →+* R`, the
powers `j ↦ ((teichmullerMulChar p).ringHomComp ι) ^ (j : ℕ)` (`j : Fin (p - 1)`) biject onto
`MulChar (ZMod p) R`. -/
theorem bijective_teichmullerMulChar_pow {R : Type*} [CommRing R] [IsDomain R]
    {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) :
    Function.Bijective
      (fun j : Fin (p - 1) ↦ ((teichmullerMulChar p).ringHomComp ι) ^ (j : ℕ)) := by
  simp_rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.bijective_teichmullerChar_pow hι

/-- Over any integral domain `R` admitting an injective ring homomorphism `ι : ℤ_[p] →+* R`, the
inverse powers `j ↦ ((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)` (`j : Fin (p - 1)`) biject
onto `MulChar (ZMod p) R`. -/
theorem bijective_teichmullerMulChar_inv_pow {R : Type*} [CommRing R] [IsDomain R]
    {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) :
    Function.Bijective
      (fun j : Fin (p - 1) ↦ ((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)) := by
  simp_rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.bijective_teichmullerChar_inv_pow hι

/-- Reindexing a sum over `MulChar (ZMod p) R` as a sum over `Finset.range (p - 1)` along powers of
`(teichmullerMulChar p).ringHomComp ι`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_pow {R M : Type*} [CommRing R] [IsDomain R]
    [Fintype (MulChar (ZMod p) R)] [AddCommMonoid M] {ι : ℤ_[p] →+* R} (hι : Function.Injective ι)
    (F : MulChar (ZMod p) R → M) :
    ∑ χ : MulChar (ZMod p) R, F χ =
      ∑ j ∈ Finset.range (p - 1), F (((teichmullerMulChar p).ringHomComp ι) ^ j) := by
  simp_rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.sum_univ_mulChar_eq_sum_range_teichmuller_pow hι F

/-- Reindexing a sum over `MulChar (ZMod p) R` as a sum over `Finset.range (p - 1)` along inverse
powers `((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ j`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_inv_pow {R M : Type*} [CommRing R] [IsDomain R]
    [Fintype (MulChar (ZMod p) R)] [AddCommMonoid M] {ι : ℤ_[p] →+* R} (hι : Function.Injective ι)
    (F : MulChar (ZMod p) R → M) :
    ∑ χ : MulChar (ZMod p) R, F χ =
      ∑ j ∈ Finset.range (p - 1), F (((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ j) := by
  simp_rw [teichmullerMulChar_eq_teichmullerChar]
  exact ZMod.sum_univ_mulChar_eq_sum_range_teichmuller_inv_pow hι F

end Teichmuller

/-! ### 2. Canonical Embedding `PadicInt.GrossKoblitz.ofRat` of `p`-Integral Rationals -/

namespace GrossKoblitz

section OfRat

variable {p : ℕ} [hp : Fact p.Prime]

/-- Canonical embedding of a `p`-integral rational number `q : ℚ` (`¬ p ∣ q.den`) into `ℤ_[p]`. -/
noncomputable def ofRat (q : ℚ) (hq : ¬ p ∣ q.den) : ℤ_[p] :=
  ⟨(q : ℚ_[p]), Padic.norm_rat_le_one hq⟩

/-- Definitional unfolding of `PadicInt.GrossKoblitz.ofRat`. -/
theorem ofRat_def (q : ℚ) (hq : ¬ p ∣ q.den) :
    ofRat q hq = (⟨(q : ℚ_[p]), Padic.norm_rat_le_one hq⟩ : ℤ_[p]) := by rfl

@[simp, grind =] theorem coe_ofRat (q : ℚ) (hq : ¬ p ∣ q.den) :
    ((ofRat q hq : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p]) := by rfl

@[simp] theorem ofRat_inj {q₁ q₂ : ℚ} {h₁ : ¬ p ∣ q₁.den} {h₂ : ¬ p ∣ q₂.den} :
    ofRat q₁ h₁ = ofRat q₂ h₂ ↔ q₁ = q₂ := Subtype.ext_iff.trans Rat.cast_inj

private lemma norm_rat_le_one_iff {q : ℚ} : ‖(q : ℚ_[p])‖ ≤ 1 ↔ ¬ p ∣ q.den := by
  refine ⟨fun h hdvd ↦ ?_, Padic.norm_rat_le_one⟩
  have hlt := (PadicInt.norm_int_lt_one_iff_dvd (p := p) q.den).mpr
    (Int.natCast_dvd_natCast.mpr hdvd)
  rw [Int.cast_natCast] at hlt
  exact hlt.ne (PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q h))

/-- A natural number cast to `ℚ` has denominator `1`, hence not divisible by `p`. -/
theorem not_dvd_den_natCast (n : ℕ) : ¬ p ∣ (n : ℚ).den := Rat.den_natCast n ▸ hp.out.not_dvd_one

/-- An integer cast to `ℚ` has denominator `1`, hence not divisible by `p`. -/
theorem not_dvd_den_intCast (n : ℤ) : ¬ p ∣ (n : ℚ).den := Rat.den_intCast n ▸ hp.out.not_dvd_one

omit hp in
/-- Negating a `p`-integral rational preserves `¬ p ∣ den`. -/
theorem not_dvd_den_neg {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (-q).den := by rwa [Rat.neg_den]

/-- Adding two `p`-integral rationals preserves `¬ p ∣ den`. -/
theorem not_dvd_den_add {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ¬ p ∣ (q₁ + q₂).den := by
  rw [← norm_rat_le_one_iff (p := p), Rat.cast_add]; exact (ofRat q₁ h₁ + ofRat q₂ h₂).property

/-- Subtracting two `p`-integral rationals preserves `¬ p ∣ den`. -/
theorem not_dvd_den_sub {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ¬ p ∣ (q₁ - q₂).den := by rw [sub_eq_add_neg]; exact not_dvd_den_add h₁ (not_dvd_den_neg h₂)

/-- Multiplying two `p`-integral rationals preserves `¬ p ∣ den`. -/
theorem not_dvd_den_mul {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ¬ p ∣ (q₁ * q₂).den := by
  rw [← norm_rat_le_one_iff (p := p), Rat.cast_mul]; exact (ofRat q₁ h₁ * ofRat q₂ h₂).property

/-- Taking the fractional part `Int.fract q = q - ⌊q⌋` preserves `¬ p ∣ den`. -/
theorem not_dvd_den_fract {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (Int.fract q).den :=
  not_dvd_den_sub hq (not_dvd_den_intCast ⌊q⌋)

/-- Dividing a `p`-integral rational by `m : ℕ` with `¬ p ∣ m` preserves `¬ p ∣ den`. -/
theorem not_dvd_den_div_natCast {q : ℚ} (hq : ¬ p ∣ q.den) {m : ℕ} (hm : ¬ p ∣ m) :
    ¬ p ∣ (q / (m : ℚ)).den := by
  rw [← norm_rat_le_one_iff (p := p), Rat.cast_div, Rat.cast_natCast, norm_div]
  have hm1 : ‖(m : ℚ_[p])‖ = 1 := by
    simpa only [PadicInt.coe_natCast, PadicInt.norm_def] using
      (PadicInt.norm_natCast_eq_one_iff (p := p) (n := m)).mpr (hp.out.coprime_iff_not_dvd.mpr hm)
  rw [hm1, div_one]; exact Padic.norm_rat_le_one hq

/-- Dividing a `p`-integral rational by `p - 1` preserves `¬ p ∣ den`. -/
theorem not_dvd_den_div_prime_sub_one {q : ℚ} (hq : ¬ p ∣ q.den) :
    ¬ p ∣ (q / ((p : ℚ) - 1)).den := by
  rw [show ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) by rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]]
  refine not_dvd_den_div_natCast hq fun hdvd ↦ ?_
  have := hp.out.two_le; have := Nat.le_of_dvd (by omega) hdvd; omega

@[simp, grind =] theorem ofRat_zero (h : ¬ p ∣ (0 : ℚ).den := not_dvd_den_natCast 0) :
    ofRat (0 : ℚ) h = (0 : ℤ_[p]) := Subtype.ext (by simp)

@[simp, grind =] theorem ofRat_one (h : ¬ p ∣ (1 : ℚ).den := not_dvd_den_natCast 1) :
    ofRat (1 : ℚ) h = (1 : ℤ_[p]) := Subtype.ext (by simp)

@[simp, grind =] theorem ofRat_natCast (n : ℕ) (h : ¬ p ∣ (n : ℚ).den := not_dvd_den_natCast n) :
    ofRat (n : ℚ) h = (n : ℤ_[p]) := Subtype.ext (by simp)

@[simp, grind =] theorem ofRat_intCast (n : ℤ) (h : ¬ p ∣ (n : ℚ).den := not_dvd_den_intCast n) :
    ofRat (n : ℚ) h = (n : ℤ_[p]) := Subtype.ext (by simp)

theorem ofRat_neg {q : ℚ} (hq : ¬ p ∣ q.den) (hneg : ¬ p ∣ (-q).den := not_dvd_den_neg hq) :
    ofRat (-q) hneg = -ofRat q hq := Subtype.ext (by simp)

theorem ofRat_add {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den)
    (hadd : ¬ p ∣ (q₁ + q₂).den := not_dvd_den_add h₁ h₂) :
    ofRat (q₁ + q₂) hadd = ofRat q₁ h₁ + ofRat q₂ h₂ := Subtype.ext (by simp)

theorem ofRat_sub {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den)
    (hsub : ¬ p ∣ (q₁ - q₂).den := not_dvd_den_sub h₁ h₂) :
    ofRat (q₁ - q₂) hsub = ofRat q₁ h₁ - ofRat q₂ h₂ := Subtype.ext (by simp)

theorem ofRat_mul {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den)
    (hmul : ¬ p ∣ (q₁ * q₂).den := not_dvd_den_mul h₁ h₂) :
    ofRat (q₁ * q₂) hmul = ofRat q₁ h₁ * ofRat q₂ h₂ := Subtype.ext (by simp)

/-- Dividing by `m : ℕ` (`¬ p ∣ m`) in `ℚ` corresponds to multiplying by `((isUnit m).unit)⁻¹` in
`ℤ_[p]`. -/
theorem ofRat_div_natCast {q : ℚ} (hq : ¬ p ∣ q.den) {m : ℕ} (hm : ¬ p ∣ m)
    (hdiv : ¬ p ∣ (q / (m : ℚ)).den := not_dvd_den_div_natCast hq hm) :
    ofRat (q / (m : ℚ)) hdiv =
      ofRat q hq * ((((isUnit_natCast_iff.mpr hm).unit)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero p)
  set u : ℤ_[p]ˣ := (isUnit_natCast_iff.mpr hm).unit
  apply u.isUnit.mul_right_cancel
  rw [mul_assoc, Units.inv_mul, mul_one, (isUnit_natCast_iff.mpr hm).unit_spec,
    ← ofRat_natCast m, ← ofRat_mul]
  exact ofRat_inj.mpr (div_mul_cancel₀ q (Nat.cast_ne_zero.mpr hm0))

end OfRat

end GrossKoblitz

end PaperLib.PadicInt

/-! ### 3. Hermite's Floor and Fractional-Part Sum Identities on `ℚ` -/

namespace PaperLib.Rat

/-- **Hermite's floor identity on `ℚ`**: for every `x : ℚ` and positive `m : ℕ`,
`∑ h ∈ Finset.range m, ⌊x + h / m⌋ = ⌊m * x⌋`. -/
theorem sum_floor_add_div (x : ℚ) {m : ℕ} (_hm : 0 < m) :
    ∑ h ∈ Finset.range m, ⌊x + (h : ℚ) / m⌋ = ⌊(m : ℚ) * x⌋ :=
  Int.sum_floor_add_div x m

/-- **Hermite's fractional-part sum identity on `ℚ`**: for every `x : ℚ` and positive `m : ℕ`,
`∑ h ∈ Finset.range m, Int.fract (x + h / m) = Int.fract (m * x) + (m - 1) / 2`. -/
theorem sum_fract_add_div (x : ℚ) {m : ℕ} (hm : 0 < m) :
    ∑ h ∈ Finset.range m, Int.fract (x + (h : ℚ) / m) =
      Int.fract ((m : ℚ) * x) + ((m - 1 : ℚ) / 2) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_nat : (∑ h ∈ Finset.range m, (h : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    have h2q : ((∑ i ∈ Finset.range m, i) * 2 : ℚ) = ((m * (m - 1) : ℕ) : ℚ) := by
      exact_mod_cast Finset.sum_range_id_mul_two m
    rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at h2q; push_cast at h2q; linarith
  simp_rw [Int.fract]
  rw [Finset.sum_sub_distrib, ← Int.cast_sum, sum_floor_add_div x hm, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum_nat, ← div_eq_mul_inv]; field_simp; ring

end PaperLib.Rat

/-! ### 4. Gauss--Morita Multiplication Formula and Modulo-`1` Fractional-Part Shifts -/

namespace PaperLib.PadicInt

open _root_.PadicInt hiding ofRat ofRat_one ofRat_sub ofRat_natCast ofRat_mul

section MoritaMultiplication

open GrossKoblitz

variable {p : ℕ} [hp : Fact p.Prime]

private lemma moritaGamma_ofRat_congr {q₁ q₂ : ℚ} {h₁ : ¬ p ∣ q₁.den} {h₂ : ¬ p ∣ q₂.den}
    (hq : q₁ = q₂) : moritaGamma (ofRat q₁ h₁) = moritaGamma (ofRat q₂ h₂) :=
  congrArg moritaGamma (ofRat_inj.mpr hq)

private lemma ofRat_eq_padicInt_ofRat {q : ℚ} (hq : ¬ p ∣ q.den) :
    ofRat q hq = _root_.PadicInt.ofRat p q :=
  Subtype.ext (_root_.PadicInt.coe_ofRat hq).symm

private lemma prod_Ico_fract_div {t : ℕ} :
    ∏ h ∈ Finset.Ico 1 t, moritaGamma (_root_.PadicInt.ofRat p (Int.fract ((h : ℚ) / t))) =
      ∏ h ∈ Finset.Ico 1 t, moritaGamma (_root_.PadicInt.ofRat p ((h : ℚ) / t)) := by
  refine Finset.prod_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Ico] at hh
  have ht0 : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one ht0).mpr (by exact_mod_cast hh.2)⟩]

/-- **Gauss--Morita multiplication formula for `PadicInt.moritaGamma`** (unit-power form): for
`0 < m` with `¬ p ∣ m`, `r ≤ p - 1`, and `x = r / (p - 1) : ℚ`,
`∏ h ∈ range m, Γ_p((x + h) / m) = ω_p(m) ^ (r - (p - 1)) * Γ_p(x) * ∏ h ∈ Ico 1 m, Γ_p(h / m)`. -/
theorem prod_moritaGamma_div_sub_one {m r : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) (hr : r ≤ p - 1)
    (hx : ¬ p ∣ ((r : ℚ) / (p - 1)).den := not_dvd_den_div_prime_sub_one (not_dvd_den_natCast r))
    (hxm : ∀ h : ℕ, ¬ p ∣ ((((r : ℚ) / (p - 1)) + h) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_add hx (not_dvd_den_natCast h)) hm)
    (hhm : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) hm) :
    (∏ h ∈ Finset.range m, moritaGamma (ofRat ((((r : ℚ) / (p - 1)) + h) / m) (hxm h))) =
      (((teichmullerUnits p (ZMod.unitOfCoprime m (hp.out.coprime_iff_not_dvd.mpr hm).symm)) ^
          ((r : ℤ) - (p - 1 : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) *
        moritaGamma (ofRat ((r : ℚ) / (p - 1)) hx) *
        ∏ h ∈ Finset.Ico 1 m, moritaGamma (ofRat ((h : ℚ) / m) (hhm h)) := by
  simp_rw [ofRat_eq_padicInt_ofRat]
  set ωm : ℤ_[p]ˣ :=
    teichmullerUnits p (ZMod.unitOfCoprime m (hp.out.coprime_iff_not_dvd.mpr hm).symm)
  have hω1 : ωm ^ ((p - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, teichmullerUnits_pow_sub_one]
  have hexp : ((r : ℤ) - (p - 1 : ℤ)) = (r : ℤ) - ((p - 1 : ℕ) : ℤ) := by
    have := hp.out.one_lt.le
    omega
  have hω_eq : ((ωm ^ ((r : ℤ) - (p - 1 : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) =
      (ZMod.teichmullerChar p (m : ZMod p)) ^ r := by
    rw [hexp, zpow_sub, hω1, inv_one, mul_one, zpow_natCast, Units.val_pow_eq_pow_val,
      ← teichmullerMulChar_coe_unit, ZMod.coe_unitOfCoprime, teichmullerMulChar_eq_teichmullerChar]
  rw [hω_eq]
  exact _root_.PadicInt.moritaGamma_mul_prod_div hm0 hm hr

/-- Equivalent `teichmullerMulChar` form of `PadicInt.prod_moritaGamma_div_sub_one`. -/
theorem prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow {m r : ℕ} (hm0 : 0 < m)
    (hm : ¬ p ∣ m) (hr : r ≤ p - 1)
    (hx : ¬ p ∣ ((r : ℚ) / (p - 1)).den := not_dvd_den_div_prime_sub_one (not_dvd_den_natCast r))
    (hxm : ∀ h : ℕ, ¬ p ∣ ((((r : ℚ) / (p - 1)) + h) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_add hx (not_dvd_den_natCast h)) hm)
    (hhm : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) hm) :
    (∏ h ∈ Finset.range m, moritaGamma (ofRat ((((r : ℚ) / (p - 1)) + h) / m) (hxm h))) =
      (teichmullerMulChar p m) ^ r * moritaGamma (ofRat ((r : ℚ) / (p - 1)) hx) *
        ∏ h ∈ Finset.Ico 1 m, moritaGamma (ofRat ((h : ℚ) / m) (hhm h)) := by
  simp_rw [ofRat_eq_padicInt_ofRat]
  rw [teichmullerMulChar_eq_teichmullerChar]
  exact _root_.PadicInt.moritaGamma_mul_prod_div hm0 hm hr

/-- **Positive modulo-`1` fractional-part specialization** of Morita's multiplication formula: for
`0 < t` with `¬ p ∣ t` and `j ≤ p - 2`,
`(teichmullerMulChar p t) ^ (t * j) * Γ_p(⟨(t * j) / (p - 1)⟩) * ∏ h ∈ Ico 1 t, Γ_p(h / t) =
  ∏ h ∈ range t, Γ_p(⟨h / t + j / (p - 1)⟩)`. -/
theorem moritaGamma_fract_mul_div_sub_one {t j : ℕ} (ht0 : 0 < t) (ht : ¬ p ∣ t) (hj : j ≤ p - 2)
    (hfr : ¬ p ∣ (Int.fract ((t * j : ℚ) / (p - 1))).den := not_dvd_den_fract
      (not_dvd_den_div_prime_sub_one
        (not_dvd_den_mul (not_dvd_den_natCast t) (not_dvd_den_natCast j))))
    (hht : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / t).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) ht)
    (hrhs : ∀ h : ℕ, ¬ p ∣ (Int.fract ((h : ℚ) / t + (j : ℚ) / (p - 1))).den := fun h ↦
      not_dvd_den_fract (not_dvd_den_add (hht h)
        (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)))) :
    (teichmullerMulChar p t) ^ (t * j) *
        moritaGamma (ofRat (Int.fract ((t * j : ℚ) / (p - 1))) hfr) *
        (∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat ((h : ℚ) / t) (hht h))) =
      ∏ h ∈ Finset.range t,
        moritaGamma (ofRat (Int.fract ((h : ℚ) / t + (j : ℚ) / (p - 1))) (hrhs h)) := by
  simp_rw [ofRat_eq_padicInt_ofRat]
  have h := _root_.PadicInt.mccarthy_gamma_prod (p := p) hj ht0 ht
  rw [map_pow, ← teichmullerMulChar_eq_teichmullerChar, prod_Ico_fract_div] at h
  exact h

/-- **Negative modulo-`1` fractional-part specialization** of Morita's multiplication formula: for
`0 < t` with `¬ p ∣ t` and `j ≤ p - 2`,
`ω_p(t) ^ (-(t * j)) * Γ_p(⟨-(t * j) / (p - 1)⟩) * ∏ h ∈ Ico 1 t, Γ_p(h / t) =
  ∏ h ∈ Icc 1 t, Γ_p(⟨h / t - j / (p - 1)⟩)`. -/
theorem moritaGamma_fract_neg_mul_div_sub_one {t j : ℕ} (ht0 : 0 < t) (ht : ¬ p ∣ t)
    (hj : j ≤ p - 2)
    (hfr : ¬ p ∣ (Int.fract (-(t * j : ℚ) / (p - 1))).den := not_dvd_den_fract
      (not_dvd_den_div_prime_sub_one
        (not_dvd_den_neg (not_dvd_den_mul (not_dvd_den_natCast t) (not_dvd_den_natCast j)))))
    (hht : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / t).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) ht)
    (hrhs : ∀ h : ℕ, ¬ p ∣ (Int.fract ((h : ℚ) / t - (j : ℚ) / (p - 1))).den := fun h ↦
      not_dvd_den_fract (not_dvd_den_sub (hht h)
        (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)))) :
    (((teichmullerUnits p (ZMod.unitOfCoprime t (hp.out.coprime_iff_not_dvd.mpr ht).symm)) ^
        (-(t * j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) *
      moritaGamma (ofRat (Int.fract (-(t * j : ℚ) / (p - 1))) hfr) *
      (∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat ((h : ℚ) / t) (hht h))) =
      ∏ h ∈ Finset.Icc 1 t,
        moritaGamma (ofRat (Int.fract ((h : ℚ) / t - (j : ℚ) / (p - 1))) (hrhs h)) := by
  simp_rw [ofRat_eq_padicInt_ofRat]
  have h := _root_.PadicInt.mccarthy_gamma_prod_neg (p := p) hj ht0 ht
  set ut : (ZMod p)ˣ := ZMod.unitOfCoprime t (hp.out.coprime_iff_not_dvd.mpr ht).symm
  have hchar : ZMod.teichmullerChar p ((t : ZMod p) ^ (-(t * j : ℤ))) =
      (((teichmullerUnits p ut) ^ (-(t * j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) := by
    have ht_eq : ((t : ZMod p) ^ (-(t * j : ℤ))) =
        ((ut ^ (-(t * j : ℤ)) : (ZMod p)ˣ) : ZMod p) := by
      rw [Units.val_zpow_eq_zpow_val, ZMod.coe_unitOfCoprime]
    rw [ht_eq, ← teichmullerMulChar_eq_teichmullerChar, teichmullerMulChar_coe_unit, map_zpow]
  have hrange : Finset.range t = insert 0 (Finset.Ico 1 t) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hIcc : Finset.Icc 1 t = insert t (Finset.Ico 1 t) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht0.ne'
  have h0t : Int.fract (((0 : ℕ) : ℚ) / t - (j : ℚ) / (p - 1)) =
      Int.fract ((t : ℚ) / t - (j : ℚ) / (p - 1)) := by
    rw [Nat.cast_zero, zero_div, div_self ht_ne, zero_sub, show 1 - (j : ℚ) / (p - 1) =
      -((j : ℚ) / (p - 1)) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast]
  rw [hchar, prod_Ico_fract_div, hrange, Finset.prod_insert (by simp)] at h
  rw [h, hIcc, Finset.prod_insert (by simp), h0t]

private lemma not_dvd_six_of_three_lt (hp3 : 3 < p) : ¬ p ∣ 6 := fun hdvd ↦ by
  rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from hdvd) with h2 | h3
  · have := Nat.le_of_dvd (by omega) h2; omega
  · have := Nat.le_of_dvd (by omega) h3; omega

omit hp in
private lemma not_dvd_three_of_three_lt (hp3 : 3 < p) : ¬ p ∣ 3 := fun hd ↦ by
  have := Nat.le_of_dvd (by omega) hd; omega

/-- **Sextic/cubic identity for Morita's `p`-adic Gamma function**: for every prime `p > 3`,
`Γ_p(1 / 6) * Γ_p(5 / 6) = (3 / p) * (Γ_p(1 / 3) * Γ_p(2 / 3))` in `ℤ_[p]`. -/
theorem moritaGamma_sixth_mul_five_sixths_eq (hp3 : 3 < p)
    (h16 : ¬ p ∣ (1 / 6 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 1) (not_dvd_six_of_three_lt hp3))
    (h56 : ¬ p ∣ (5 / 6 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 5) (not_dvd_six_of_three_lt hp3))
    (h13 : ¬ p ∣ (1 / 3 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 1) (not_dvd_three_of_three_lt hp3))
    (h23 : ¬ p ∣ (2 / 3 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 2) (not_dvd_three_of_three_lt hp3)) :
    moritaGamma (ofRat (1 / 6) h16) * moritaGamma (ofRat (5 / 6) h56) =
      (quadraticChar (ZMod p) 3 : ℤ_[p]) *
        (moritaGamma (ofRat (1 / 3) h13) * moritaGamma (ofRat (2 / 3) h23)) := by
  rw [ofRat_eq_padicInt_ofRat h16, ofRat_eq_padicInt_ofRat h56,
    ofRat_eq_padicInt_ofRat h13, ofRat_eq_padicInt_ofRat h23]
  exact _root_.PadicInt.moritaGamma_sixth_mul_five_sixths_eq hp3

end MoritaMultiplication

/-! ### 5. Concrete `5`-adic Verification and Sharpness of `¬ p ∣ m` -/

section NonVacuityAndSharpness

open GrossKoblitz

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Concrete `5`-adic verification (`p = 5`, `m = 2`, `r = 2`)**: `Γ_5(1 / 4) * Γ_5(3 / 4)`
equals both `(teichmullerMulChar 5 2) ^ 2 * Γ_5(1 / 2) ^ 2` and `1`, with
`(teichmullerMulChar 5 2) ^ 2 = -1`. -/
theorem moritaGamma_five_fourth_mul_three_fourths
    (h14 : ¬ 5 ∣ (1 / 4 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (p := 5) (not_dvd_den_natCast 1) (m := 4) (by decide))
    (h34 : ¬ 5 ∣ (3 / 4 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (p := 5) (not_dvd_den_natCast 3) (m := 4) (by decide))
    (h12 : ¬ 5 ∣ (1 / 2 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (p := 5) (not_dvd_den_natCast 1) (m := 2) (by decide)) :
    moritaGamma (p := 5) (ofRat (1 / 4) h14) * moritaGamma (p := 5) (ofRat (3 / 4) h34) =
      (teichmullerMulChar 5 2) ^ 2 * moritaGamma (p := 5) (ofRat (1 / 2) h12) ^ 2 ∧
    (teichmullerMulChar 5 2) ^ 2 = (-1 : ℤ_[5]) ∧
    moritaGamma (p := 5) (ofRat (1 / 4) h14) * moritaGamma (p := 5) (ofRat (3 / 4) h34) = 1 := by
  have hmult := prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow (p := 5) (m := 2) (r := 2)
    (by decide) (by decide) (by decide)
  rw [show Finset.range 2 = {0, 1} by decide, show Finset.Ico 1 2 = {1} by decide,
    Finset.prod_pair (by decide), Finset.prod_singleton,
    moritaGamma_ofRat_congr (p := 5) (q₁ := (((2 : ℕ) : ℚ) / ((5 : ℕ) - 1) + (0 : ℕ)) / (2 : ℕ))
      (h₂ := h14) (by norm_num),
    moritaGamma_ofRat_congr (p := 5) (q₁ := (((2 : ℕ) : ℚ) / ((5 : ℕ) - 1) + (1 : ℕ)) / (2 : ℕ))
      (h₂ := h34) (by norm_num),
    moritaGamma_ofRat_congr (p := 5) (q₁ := ((2 : ℕ) : ℚ) / ((5 : ℕ) - 1))
      (h₂ := h12) (by norm_num),
    moritaGamma_ofRat_congr (p := 5) (q₁ := ((1 : ℕ) : ℚ) / (2 : ℕ)) (h₂ := h12) (by norm_num),
    Nat.cast_ofNat] at hmult
  have hω2 : (teichmullerMulChar 5 2) ^ 2 = (-1 : ℤ_[5]) := by
    have h := teichmullerMulChar_pow_half (p := 5) (by decide) 2
    rw [show (5 - 1) / 2 = 2 by decide, MulChar.pow_apply' _ (by decide)] at h
    rw [h, show quadraticChar (ZMod 5) 2 = -1 by decide, Int.cast_neg, Int.cast_one]
  have hrefl : moritaGamma (p := 5) (ofRat (1 / 4) h14) *
      moritaGamma (p := 5) (ofRat (3 / 4) h34) = 1 := by
    have hsub : 1 - ofRat (p := 5) (1 / 4) h14 = ofRat (3 / 4) h34 := by
      rw [← ofRat_one (p := 5), ← ofRat_sub]; exact ofRat_inj.mpr (by norm_num)
    rw [← hsub, moritaGamma_mul_one_sub (by decide)]
    have happr : (ofRat (p := 5) (1 / 4) h14).appr 1 = 4 := by
      rw [appr_eq_iff_norm_sub_le _ (by decide : 4 < 5 ^ 1), norm_le_pow_iff_mem_span_pow,
        pow_one, Ideal.mem_span_singleton]
      have h4 : ((4 : ℕ) : ℤ_[5]) * ofRat (1 / 4) h14 = 1 := by
        rw [← ofRat_natCast 4, ← ofRat_mul, ← ofRat_one]; exact ofRat_inj.mpr (by norm_num)
      refine ⟨ofRat (1 / 4) h14 - 1, ?_⟩; push_cast at h4 ⊢; linear_combination -h4
    rw [moritaReflectionRep_def, happr]; norm_num
  exact ⟨by linear_combination hmult, hω2, hrefl⟩

/-- **Sharpness of `¬ p ∣ m` in Morita's multiplication formula**: whenever `p ∣ m` and `1 ≤ r`,
`(teichmullerMulChar p m) ^ r = 0` while every product of `moritaGamma` values is a `p`-adic unit,
so no assignment of arguments in `ℤ_[p]` can satisfy the `(teichmullerMulChar p m) ^ r` identity. -/
theorem prod_moritaGamma_ne_teichmullerMulChar_pow_of_dvd {p m r : ℕ} [Fact p.Prime]
    (hm : p ∣ m) (hr : 1 ≤ r) (f : ℕ → ℤ_[p]) (z : ℤ_[p]) (g : ℕ → ℤ_[p]) :
    (∏ h ∈ Finset.range m, moritaGamma (f h)) ≠
      (teichmullerMulChar p m) ^ r * moritaGamma z * ∏ h ∈ Finset.Ico 1 m, moritaGamma (g h) := by
  have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hm
  rw [hm0, teichmullerMulChar_zero, zero_pow (by omega), zero_mul, zero_mul]
  exact Finset.prod_ne_zero_iff.mpr fun h _ ↦ (isUnit_moritaGamma (f h)).ne_zero
end NonVacuityAndSharpness
end PaperLib.PadicInt
end
