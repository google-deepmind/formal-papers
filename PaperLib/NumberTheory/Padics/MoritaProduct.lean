/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.MoritaGamma
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselian.Teichmuller.Basic
public import TauCeti.RingTheory.Henselian.Teichmuller.Character

import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

/-!
# Teichmüller Character, $p$-adic Rational Embedding, and Morita's Multiplication Formula

For any prime $p$, this module constructs the $p$-adic Teichmüller character
`ZMod.teichmullerChar p : MulChar (ZMod p) ℤ_[p]` via `TauCeti.teichmuller ℤ_[p]`, defines the
totalized rational embedding `PadicInt.ofRat p : ℚ → ℤ_[p]`, establishes Morita's $p$-adic Gamma
multiplication formula (`PadicInt.moritaGamma_mul_prod_div` and
`PadicInt.moritaGamma_mul_prod_div_zpow`), and deduces McCarthy's positive and negative $p$-adic
Gamma product identities (`PadicInt.mccarthy_gamma_prod` and `PadicInt.mccarthy_gamma_prod_neg`)
together with the sextic/cubic Gamma ratio `PadicInt.moritaGamma_sixth_mul_five_sixths_eq` for
primes $p > 3$.

## Main declarations

* `ZMod.teichmullerChar`: the Teichmüller multiplicative character `MulChar (ZMod p) ℤ_[p]`,
  with `ZMod.orderOf_teichmullerChar` (`orderOf (ZMod.teichmullerChar p) = p - 1`),
  `ZMod.teichmullerChar_pow_half` (quadratic-character bridge), cyclic character enumerations
  `ZMod.bijective_teichmullerChar_pow` / `ZMod.bijective_teichmullerChar_inv_pow`, and
  `ZMod.tendsto_natCast_pow_prime_pow_eq_teichmullerChar` (`n ^ (p ^ N) → ω(n)`).
* `PadicInt.ofRat`: the $p$-adic rational embedding
  `(q.num : ℤ_[p]) * Ring.inverse (q.den : ℤ_[p])`, with `PadicInt.algebraMap_ofRat`,
  `PadicInt.ofRat_add`, `PadicInt.ofRat_sub`, `PadicInt.ofRat_mul`, `PadicInt.ofRat_div`, and
  `PadicInt.isUnit_sub_one_natCast`.
* `PadicInt.moritaGamma_mul_prod_div`, `PadicInt.moritaGamma_mul_prod_div_zpow`: Morita's
  multiplication formula for $\Gamma_p$ at rational arguments $r / (p - 1)$ ($0 \le r \le p - 1$).
* `PadicInt.mccarthy_gamma_prod`, `PadicInt.mccarthy_gamma_prod_neg`: McCarthy's positive and
  negative fractional-part Gamma product lemmas.
* `PadicInt.moritaGamma_sixth_mul_five_sixths_eq`: sextic/cubic identity
  $\Gamma_p(1/6)\,\Gamma_p(5/6) = \bigl(\frac{3}{p}\bigr)\,\Gamma_p(1/3)\,\Gamma_p(2/3)$ for
  primes $p > 3$.

## References

* Sudhir Pujahari, Neelam Saikia, *Sato-Tate Distribution of $p$-adic hypergeometric functions*,
  arXiv:2207.10375 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace ZMod

section TeichmullerChar

/-- The Teichmüller multiplicative character `ω : MulChar (ZMod p) ℤ_[p]`, sending `0 ↦ 0` and
each unit `u : (ZMod p)ˣ` to its canonical `(p - 1)`-st root of unity lift in `ℤ_[p]` via
`TauCeti.teichmuller ℤ_[p]` and `PadicInt.residueField`. -/
noncomputable def teichmullerChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℤ_[p] :=
  MulChar.ofUnitHom <|
    (TauCeti.teichmuller ℤ_[p]).comp
      (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv).toMonoidHom

/-- Definitional unfolding of `ZMod.teichmullerChar`. -/
theorem teichmullerChar_def (p : ℕ) [Fact p.Prime] :
    teichmullerChar p =
      MulChar.ofUnitHom ((TauCeti.teichmuller ℤ_[p]).comp
        (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv).toMonoidHom) := by
  rfl

/-- Evaluation of `ZMod.teichmullerChar` on a unit `u : (ZMod p)ˣ`. -/
@[simp, grind =]
theorem teichmullerChar_unit {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    teichmullerChar p (u : ZMod p) =
      (TauCeti.teichmuller ℤ_[p]
        (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv u) : ℤ_[p]) := by
  rw [teichmullerChar_def, MulChar.ofUnitHom_coe]
  rfl

/-- The Teichmüller character vanishes at `0 : ZMod p`. -/
@[simp, grind =]
theorem teichmullerChar_zero (p : ℕ) [Fact p.Prime] : teichmullerChar p 0 = 0 :=
  MulChar.map_zero _

/-- Evaluation of `ZMod.teichmullerChar p` at any nonzero residue `a : ZMod p`. -/
theorem teichmullerChar_apply_of_ne_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    teichmullerChar p a =
      (TauCeti.teichmuller ℤ_[p]
        (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv
          (Units.mk0 a ha)) : ℤ_[p]) := by
  simpa only [Units.val_mk0] using teichmullerChar_unit (Units.mk0 a ha)

/-- For nonzero `a : ZMod p`, `ZMod.teichmullerChar p a` is a unit of `ℤ_[p]`. -/
theorem isUnit_teichmullerChar {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    IsUnit (teichmullerChar p a) := by
  rw [teichmullerChar_apply_of_ne_zero ha]
  exact Units.isUnit _

/-- Reduction modulo `p` of `ZMod.teichmullerChar p a` recovers `a : ZMod p`. -/
@[simp, grind =]
theorem toZMod_teichmullerChar {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    PadicInt.toZMod (teichmullerChar p a) = a := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [teichmullerChar_apply_of_ne_zero ha, PadicInt.toZMod_eq_residueField_comp_residue,
      RingHom.comp_apply, TauCeti.residue_teichmuller]
    simp

/-- For every nonzero `a : ZMod p`, `(teichmullerChar p a) ^ (p - 1) = 1` in `ℤ_[p]`. -/
theorem teichmullerChar_pow_sub_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    teichmullerChar p a ^ (p - 1) = 1 := by
  rw [teichmullerChar_apply_of_ne_zero ha, ← Units.val_pow_eq_pow_val]
  have hpow := TauCeti.teichmuller_pow_card_sub_one ℤ_[p]
    (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv (Units.mk0 a ha))
  rw [PadicInt.card_residueField] at hpow
  exact congrArg Units.val hpow

/-- In `MulChar (ZMod p) ℤ_[p]`, `(teichmullerChar p) ^ (p - 1) = 1`. -/
theorem teichmullerChar_pow_card_sub_one (p : ℕ) [Fact p.Prime] :
    teichmullerChar p ^ (p - 1) = 1 := by
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, teichmullerChar_pow_sub_one u.ne_zero]

/-- The Teichmüller character `ZMod.teichmullerChar p` has exact multiplicative order `p - 1`. -/
theorem orderOf_teichmullerChar (p : ℕ) [Fact p.Prime] :
    orderOf (ZMod.teichmullerChar p) = p - 1 := by
  have hp : p.Prime := Fact.out
  refine (orderOf_eq_iff (Nat.sub_pos_of_lt hp.one_lt)).mpr
    ⟨teichmullerChar_pow_card_sub_one p, fun m hm hm0 ↦ ?_⟩
  intro hpow
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgm : (teichmullerChar p (g : ZMod p)) ^ m = 1 := by
    have h1 := DFunLike.congr_fun hpow (g : ZMod p)
    rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h1
  have hmod : (g : ZMod p) ^ m = 1 := by
    have := congrArg PadicInt.toZMod hgm
    simpa only [map_pow, toZMod_teichmullerChar, map_one] using this
  have hunit : g ^ m = 1 := Units.ext (by simpa using hmod)
  have hdvd : p - 1 ∣ m := hord_g ▸ orderOf_dvd_of_pow_eq_one hunit
  exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le.mpr hm)

/-- Every value of `ZMod.teichmullerChar p` equals its own `p`-th power in `ℤ_[p]`. -/
theorem teichmullerChar_pow_prime {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    teichmullerChar p a ^ p = teichmullerChar p a := by
  have hp : p.Prime := Fact.out
  by_cases ha : a = 0
  · subst ha
    rw [teichmullerChar_zero, zero_pow hp.ne_zero]
  · calc teichmullerChar p a ^ p
        = teichmullerChar p a ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
      _ = teichmullerChar p a := by rw [pow_succ, teichmullerChar_pow_sub_one ha, one_mul]

/-- For an odd prime `p ≠ 2`, `ZMod.teichmullerChar p (-1) = -1`. -/
theorem teichmullerChar_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    teichmullerChar p (-1) = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hsq : teichmullerChar p (-1) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, MulChar.map_one]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exfalso
    have hmod := congrArg PadicInt.toZMod h1
    rw [toZMod_teichmullerChar, map_one] at hmod
    exact (Ring.neg_one_ne_one_of_char_ne_two hchar) hmod
  · exact h1

/-- **Quadratic character bridge**: for an odd prime `p ≠ 2` and every `a : ZMod p`,
`(teichmullerChar p ^ ((p - 1) / 2)) a = (quadraticChar (ZMod p) a : ℤ_[p])`. -/
theorem teichmullerChar_pow_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    (teichmullerChar p ^ ((p - 1) / 2)) a = (quadraticChar (ZMod p) a : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  have hgt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hhalf_pos : 0 < (p - 1) / 2 := by omega
  by_cases ha : a = 0
  · subst ha
    rw [MulChar.pow_apply' _ hhalf_pos.ne', teichmullerChar_zero,
      zero_pow hhalf_pos.ne', quadraticChar_zero, Int.cast_zero]
  · rw [MulChar.pow_apply' _ hhalf_pos.ne']
    set z : ℤ_[p] := teichmullerChar p a ^ ((p - 1) / 2)
    have hmul2 : (p - 1) / 2 * 2 = p - 1 :=
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one))
    have hz_sq : z ^ 2 = 1 := by
      rw [← pow_mul, hmul2, teichmullerChar_pow_sub_one ha]
    have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have hz_mod : PadicInt.toZMod z = PadicInt.toZMod (quadraticChar (ZMod p) a : ℤ_[p]) := by
      rw [map_pow, toZMod_teichmullerChar, map_intCast,
        quadraticChar_eq_pow_of_char_ne_two' hchar a, ZMod.card p,
        show p / 2 = (p - 1) / 2 by omega]
    have hne : (1 : ZMod p) ≠ (-1 : ZMod p) := (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
    rcases sq_eq_one_iff.mp hz_sq with hz1 | hz1 <;>
      rcases quadraticChar_dichotomy ha with hq1 | hq1
    · rw [hz1, hq1, Int.cast_one]
    · rw [hz1, hq1, Int.cast_neg, Int.cast_one, map_one, map_neg, map_one] at hz_mod
      exact (hne hz_mod).elim
    · rw [hz1, hq1, Int.cast_one, map_neg, map_one] at hz_mod
      exact (hne hz_mod.symm).elim
    · rw [hz1, hq1, Int.cast_neg, Int.cast_one]

/-- Over any integral domain `R` admitting an injective ring homomorphism `ι : ℤ_[p] →+* R`,
the powers `j ↦ ((teichmullerChar p).ringHomComp ι) ^ (j : ℕ)` (`j : Fin (p - 1)`) biject
onto `MulChar (ZMod p) R`. -/
theorem bijective_teichmullerChar_pow {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) :
    Function.Bijective
      (fun j : Fin (p - 1) ↦ ((teichmullerChar p).ringHomComp ι) ^ (j : ℕ)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (Fintype.card (ZMod p)ˣ) := ⟨by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    exact Nat.sub_ne_zero_of_lt hp.one_lt⟩
  let e := MulChar.equiv_rootsOfUnity (ZMod p) R
  let _ : Finite (MulChar (ZMod p) R) := Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype (MulChar (ZMod p) R) := Fintype.ofFinite _
  set ω : MulChar (ZMod p) R := (teichmullerChar p).ringHomComp ι
  have hord : orderOf ω = p - 1 := by
    rw [MulChar.orderOf_ringHomComp hι, orderOf_teichmullerChar]
  have hinj : Function.Injective (fun j : Fin (p - 1) ↦ ω ^ (j : ℕ)) := fun i j hij ↦ by
    ext
    have key : ∀ {a b : ℕ}, a ≤ b → b < p - 1 → ω ^ a = ω ^ b → a = b :=
      fun {a b} hab hblt heq ↦ by
        have h1 : ω ^ (b - a) = 1 := mul_right_cancel (b := ω ^ a)
          (by rw [← pow_add, Nat.sub_add_cancel hab, one_mul, heq])
        have h0 := Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_of_pow_eq_one h1) (by omega)
        omega
    rcases le_total i.val j.val with hle | hle
    · exact key hle j.isLt hij
    · exact (key hle i.isLt hij.symm).symm
  have hle1 : p - 1 ≤ Fintype.card (MulChar (ZMod p) R) := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hle2 : Fintype.card (MulChar (ZMod p) R) ≤ p - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv]
    exact (card_rootsOfUnity R (Fintype.card (ZMod p)ˣ)).trans_eq
      (by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp])
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin]; omega⟩

/-- Over any integral domain `R` admitting an injective ring homomorphism `ι : ℤ_[p] →+* R`,
the inverse powers `j ↦ ((teichmullerChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)` (`j : Fin (p - 1)`)
biject onto `MulChar (ZMod p) R`. -/
theorem bijective_teichmullerChar_inv_pow {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [IsDomain R] {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) :
    Function.Bijective
      (fun j : Fin (p - 1) ↦ ((teichmullerChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)) := by
  have hcomp : (fun j : Fin (p - 1) ↦ ((teichmullerChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)) =
      (Equiv.inv (MulChar (ZMod p) R)) ∘
        (fun j : Fin (p - 1) ↦ ((teichmullerChar p).ringHomComp ι) ^ (j : ℕ)) := by
    ext j : 1
    simp [inv_pow]
  exact hcomp ▸ (Equiv.inv _).bijective.comp (bijective_teichmullerChar_pow hι)

/-- Reindexing a sum over `MulChar (ZMod p) R` as a sum over `Finset.range (p - 1)` along powers
of `(teichmullerChar p).ringHomComp ι`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_pow {p : ℕ} [Fact p.Prime] {R M : Type*}
    [CommRing R] [IsDomain R] [Fintype (MulChar (ZMod p) R)] [AddCommMonoid M]
    {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) (F : MulChar (ZMod p) R → M) :
    ∑ χ : MulChar (ZMod p) R, F χ =
      ∑ j ∈ Finset.range (p - 1), F (((teichmullerChar p).ringHomComp ι) ^ j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_bijective _ (bijective_teichmullerChar_pow hι) _ _ fun _ ↦ rfl).symm

/-- Reindexing a sum over `MulChar (ZMod p) R` as a sum over `Finset.range (p - 1)` along
inverse powers `((teichmullerChar p).ringHomComp ι)⁻¹ ^ j`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_inv_pow {p : ℕ} [Fact p.Prime] {R M : Type*}
    [CommRing R] [IsDomain R] [Fintype (MulChar (ZMod p) R)] [AddCommMonoid M]
    {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) (F : MulChar (ZMod p) R → M) :
    ∑ χ : MulChar (ZMod p) R, F χ =
      ∑ j ∈ Finset.range (p - 1), F (((teichmullerChar p).ringHomComp ι)⁻¹ ^ j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_bijective _ (bijective_teichmullerChar_inv_pow hι) _ _ fun _ ↦ rfl).symm

/-- For any natural number `n` not divisible by `p`, the prime-power sequence
`(n : ℤ_[p]) ^ (p ^ N)` converges $p$-adically to `ZMod.teichmullerChar p (n : ZMod p)` as
`N → ∞`. -/
theorem tendsto_natCast_pow_prime_pow_eq_teichmullerChar {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : ¬ p ∣ n) :
    Filter.Tendsto (fun N : ℕ ↦ ((n : ℤ_[p]) ^ (p ^ N))) Filter.atTop
      (nhds (ZMod.teichmullerChar p (n : ZMod p))) := by
  have hp : p.Prime := Fact.out
  have hu : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr hn
  have hnz : (n : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hn
  let u : ℤ_[p]ˣ := hu.unit
  let ζ := (TauCeti.padicIntUnitsEquivProd p u).1
  let v := (TauCeti.padicIntUnitsEquivProd p u).2
  have huv : (ζ : ℤ_[p]ˣ) * (v : ℤ_[p]ˣ) = u := by
    simp [ζ, v]
  have hζ_eq : ((ζ : ℤ_[p]ˣ) : ℤ_[p]) = ZMod.teichmullerChar p (n : ZMod p) := by
    rw [teichmullerChar_apply_of_ne_zero hnz]
    congr 1
    rw [TauCeti.coe_padicIntUnitsEquivProd_apply_fst]
    congr 1
    ext
    change IsLocalRing.residue ℤ_[p] (n : ℤ_[p]) =
      (PadicInt.residueField (p := p)).symm (n : ZMod p)
    apply (PadicInt.residueField (p := p)).injective
    rw [RingEquiv.apply_symm_apply]
    change PadicInt.residueField.toRingHom (IsLocalRing.residue ℤ_[p] (n : ℤ_[p])) = (n : ZMod p)
    rw [← RingHom.comp_apply, ← PadicInt.toZMod_eq_residueField_comp_residue, map_natCast]
  have hζ_pow (N : ℕ) : ((ζ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ N) = ((ζ : ℤ_[p]ˣ) : ℤ_[p]) := by
    have hpow1 : ((ζ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) = 1 := by
      simpa [← Units.val_pow_eq_pow_val] using
        congrArg Units.val ((mem_rootsOfUnity (p - 1) (ζ : ℤ_[p]ˣ)).mp ζ.property)
    have hpos : 1 ≤ p ^ N := Nat.one_le_pow N p hp.pos
    obtain ⟨k, hk⟩ := Nat.sub_one_dvd_pow_sub_one p N
    have hexp : p ^ N = 1 + (p - 1) * k := by omega
    rw [hexp, pow_add, pow_one, pow_mul, hpow1, one_pow, mul_one]
  have hv_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ ((v : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ N)) Filter.atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ (p : ℝ) ^ (-((1 + N : ℕ) : ℤ)))
      (fun N ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · have hmem : (v : ℤ_[p]ˣ) ^ (p ^ N) ∈ TauCeti.unitsPrincipal p (1 + N) :=
        TauCeti.pow_pow_mem_unitsPrincipal one_pos v.property N
      have hnorm := TauCeti.mem_unitsPrincipal_iff_norm.mp hmem
      simpa only [Units.val_pow_eq_pow_val] using hnorm
    · have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
      have ht : Filter.Tendsto (fun N : ℕ ↦ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ N)
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_inv_lt).const_mul ((p : ℝ)⁻¹)
      refine ht.congr fun N ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
        zpow_neg, zpow_neg, zpow_one, zpow_natCast, inv_pow, mul_comm]
  have hlim :
      Filter.Tendsto (fun N : ℕ ↦ ((ζ : ℤ_[p]ˣ) : ℤ_[p]) * ((v : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ N))
        Filter.atTop (nhds (ZMod.teichmullerChar p (n : ZMod p))) := by
    simpa [hζ_eq] using (tendsto_const_nhds (x := ((ζ : ℤ_[p]ˣ) : ℤ_[p]))).mul hv_tendsto
  refine hlim.congr fun N ↦ ?_
  have hn_eq : (n : ℤ_[p]) = ((ζ : ℤ_[p]ˣ) : ℤ_[p]) * ((v : ℤ_[p]ˣ) : ℤ_[p]) := by
    simpa [u, IsUnit.unit_spec] using (congrArg Units.val huv).symm
  rw [hn_eq, mul_pow, hζ_pow N]

end TeichmullerChar

end ZMod

namespace PadicInt

section OfRat

/-- Totalized rational embedding `ℚ → ℤ_[p]`, defined as
`(q.num : ℤ_[p]) * Ring.inverse (q.den : ℤ_[p])`. Whenever `¬ p ∣ q.den`, this agrees with the
canonical embedding of `q` into `ℚ_[p]`. -/
noncomputable def ofRat (p : ℕ) [Fact p.Prime] (q : ℚ) : ℤ_[p] :=
  (q.num : ℤ_[p]) * Ring.inverse (q.den : ℤ_[p])

/-- Definitional unfolding of `PadicInt.ofRat`. -/
theorem ofRat_def (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ofRat p q = (q.num : ℤ_[p]) * Ring.inverse (q.den : ℤ_[p]) := by
  rfl

/-- For every prime `p`, `(p - 1 : ℕ)` is a unit in `ℤ_[p]`. -/
theorem isUnit_sub_one_natCast {p : ℕ} [Fact p.Prime] : IsUnit ((p - 1 : ℕ) : ℤ_[p]) :=
  isUnit_iff.mpr norm_natCast_p_sub_one

private lemma not_dvd_sub_one (p : ℕ) [Fact p.Prime] : ¬ p ∣ p - 1 :=
  isUnit_natCast_iff.mp (isUnit_sub_one_natCast (p := p))

/-- Coercion of `ofRat p q` to `ℚ_[p]` equals `(q : ℚ_[p])` whenever `¬ p ∣ q.den`. -/
@[simp, grind =]
theorem coe_ofRat {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    ((ofRat p q : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p]) := by
  have hunit : IsUnit (q.den : ℤ_[p]) := isUnit_natCast_iff.mpr hq
  rw [ofRat_def, coe_mul, coe_intCast]
  have hinv : ((Ring.inverse (q.den : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = (q.den : ℚ_[p])⁻¹ := by
    have hmul : (q.den : ℚ_[p]) * ((Ring.inverse (q.den : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 1 := by
      rw [← coe_natCast, ← coe_mul, Ring.mul_inverse_cancel _ hunit, coe_one]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hinv, ← div_eq_mul_inv]
  have hq' := congrArg ((↑) : ℚ → ℚ_[p]) (Rat.num_div_den q)
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hq'

/-- `algebraMap ℤ_[p] ℚ_[p] (ofRat p q) = (q : ℚ_[p])` whenever `¬ p ∣ q.den`. -/
theorem algebraMap_ofRat {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    algebraMap ℤ_[p] ℚ_[p] (ofRat p q) = (q : ℚ_[p]) := by
  rw [algebraMap_apply, coe_ofRat hq]

/-- `ofRat p` agrees with the natural-number cast on `ℕ`. -/
@[simp, grind =]
theorem ofRat_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) : ofRat p (n : ℚ) = (n : ℤ_[p]) := by
  apply PadicInt.ext
  rw [coe_ofRat (by simp [(Fact.out : p.Prime).not_dvd_one]), coe_natCast, Rat.cast_natCast]

/-- `ofRat p 0 = 0`. -/
@[simp, grind =]
theorem ofRat_zero (p : ℕ) [Fact p.Prime] : ofRat p 0 = 0 := by
  simpa only [Nat.cast_zero] using ofRat_natCast p 0

/-- `ofRat p 1 = 1`. -/
@[simp, grind =]
theorem ofRat_one (p : ℕ) [Fact p.Prime] : ofRat p 1 = 1 := by
  simpa only [Nat.cast_one] using ofRat_natCast p 1

/-- `ofRat p` agrees with the integer cast on `ℤ`. -/
@[simp, grind =]
theorem ofRat_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) : ofRat p (z : ℚ) = (z : ℤ_[p]) := by
  apply PadicInt.ext
  rw [coe_ofRat (by simp [(Fact.out : p.Prime).not_dvd_one]), coe_intCast, Rat.cast_intCast]

/-- `ofRat p` commutes with negation unconditionally. -/
@[simp, grind =]
theorem ofRat_neg (p : ℕ) [Fact p.Prime] (q : ℚ) : ofRat p (-q) = -ofRat p q := by
  simp [ofRat_def]

/-- `ofRat p` is additive on rationals whose denominators are not divisible by `p`. -/
theorem ofRat_add {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ofRat p (q₁ + q₂) = ofRat p q₁ + ofRat p q₂ := by
  have h₁₂ : ¬ p ∣ (q₁ + q₂).den := fun hdvd ↦
    ((Fact.out : p.Prime).dvd_mul.mp (hdvd.trans (Rat.add_den_dvd q₁ q₂))).elim h₁ h₂
  apply PadicInt.ext
  rw [coe_add, coe_ofRat h₁, coe_ofRat h₂, coe_ofRat h₁₂, Rat.cast_add]

/-- `ofRat p` is subtractive on rationals whose denominators are not divisible by `p`. -/
theorem ofRat_sub {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ofRat p (q₁ - q₂) = ofRat p q₁ - ofRat p q₂ := by
  rw [sub_eq_add_neg, ofRat_add h₁ (by simpa using h₂), ofRat_neg, sub_eq_add_neg]

/-- `ofRat p` is multiplicative on rationals whose denominators are not divisible by `p`. -/
theorem ofRat_mul {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ofRat p (q₁ * q₂) = ofRat p q₁ * ofRat p q₂ := by
  have h₁₂ : ¬ p ∣ (q₁ * q₂).den := fun hdvd ↦
    ((Fact.out : p.Prime).dvd_mul.mp (hdvd.trans (Rat.mul_den_dvd q₁ q₂))).elim h₁ h₂
  apply PadicInt.ext
  rw [coe_mul, coe_ofRat h₁, coe_ofRat h₂, coe_ofRat h₁₂, Rat.cast_mul]

/-- When `¬ p ∣ q.den` and `¬ p ∣ q.num.natAbs`, `ofRat p q` is a unit in `ℤ_[p]`. -/
theorem isUnit_ofRat {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hd : ¬ p ∣ q.den) (hn : ¬ p ∣ q.num.natAbs) : IsUnit (ofRat p q) := by
  rw [ofRat_def]
  have hnum : IsUnit (q.num : ℤ_[p]) :=
    isUnit_intCast_iff.mpr fun hdvd ↦ hn (Int.natCast_dvd.mp hdvd)
  have hden : IsUnit (q.den : ℤ_[p]) := isUnit_natCast_iff.mpr hd
  exact hnum.mul hden.ringInverse

/-- `ofRat p` sends quotients `q₁ / q₂` with `p`-coprime denominators and `p`-coprime numerator of
`q₂` to `ofRat p q₁ * Ring.inverse (ofRat p q₂)`. -/
theorem ofRat_div {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) (h₂n : ¬ p ∣ q₂.num.natAbs) :
    ofRat p (q₁ / q₂) = ofRat p q₁ * Ring.inverse (ofRat p q₂) := by
  have hu₂ : IsUnit (ofRat p q₂) := isUnit_ofRat h₂ h₂n
  have hnorm₂ : ‖(q₂ : ℚ_[p])‖ = 1 := by
    rw [← coe_ofRat h₂, norm_coe]
    exact isUnit_iff.mp hu₂
  have hnorm_div : ‖((q₁ / q₂ : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [Rat.cast_div, norm_div, hnorm₂, div_one]
    exact Padic.norm_rat_le_one h₁
  have hden_div : ¬ p ∣ (q₁ / q₂).den :=
    isUnit_natCast_iff.mp (PadicInt.isUnit_den (q₁ / q₂) hnorm_div)
  have hinv₂ : ((Ring.inverse (ofRat p q₂) : ℤ_[p]) : ℚ_[p]) = (q₂ : ℚ_[p])⁻¹ := by
    have hmul : (q₂ : ℚ_[p]) * ((Ring.inverse (ofRat p q₂) : ℤ_[p]) : ℚ_[p]) = 1 := by
      rw [← coe_ofRat h₂, ← coe_mul, Ring.mul_inverse_cancel _ hu₂, coe_one]
    exact eq_inv_of_mul_eq_one_right hmul
  apply PadicInt.ext
  rw [coe_mul, coe_ofRat h₁, coe_ofRat hden_div, hinv₂, Rat.cast_div, div_eq_mul_inv]

/-- Specialization of `PadicInt.ofRat_div` to division by a natural number not divisible by `p`. -/
theorem ofRat_div_natCast {p : ℕ} [Fact p.Prime] {q : ℚ} {n : ℕ}
    (hq : ¬ p ∣ q.den) (hn : ¬ p ∣ n) :
    ofRat p (q / n) = ofRat p q * Ring.inverse (n : ℤ_[p]) := by
  have hn_den : ¬ p ∣ (n : ℚ).den := by simp [(Fact.out : p.Prime).not_dvd_one]
  have hn_num : ¬ p ∣ (n : ℚ).num.natAbs := by simpa using hn
  simpa using ofRat_div hq hn_den hn_num

private lemma not_dvd_div_sub_one_den {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ¬ p ∣ ((r : ℚ) / (p - 1)).den := by
  have hp1 : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  rw [hp1]
  intro hdvd
  have hmul : ‖(((r : ℚ) / ((p - 1 : ℕ) : ℚ) : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div]
    have hden1 : ‖((p - 1 : ℕ) : ℚ_[p])‖ = 1 := by
      rw [← coe_natCast, norm_coe]
      exact norm_natCast_p_sub_one
    rw [hden1, div_one, ← coe_natCast, norm_coe]
    exact norm_le_one _
  exact (isUnit_natCast_iff.mp (PadicInt.isUnit_den _ hmul)) hdvd

private lemma ofRat_natCast_div_sub_one {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ofRat p ((r : ℚ) / (p - 1)) = (r : ℤ_[p]) * Ring.inverse ((p - 1 : ℕ) : ℤ_[p]) := by
  have hp1 : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  rw [hp1, ofRat_div_natCast (by simp [(Fact.out : p.Prime).not_dvd_one])
    (not_dvd_sub_one p), ofRat_natCast]

private lemma ofRat_div_sub_one_add_natCast_div {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hpn : ¬ p ∣ n) (r h : ℕ) :
    ofRat p (((r : ℚ) / (p - 1) + h) / n) =
      (ofRat p ((r : ℚ) / (p - 1)) + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p]) := by
  rw [ofRat_div_natCast _ hpn, ofRat_add (not_dvd_div_sub_one_den r)
    (by simp [(Fact.out : p.Prime).not_dvd_one]), ofRat_natCast]
  intro hdvd
  exact ((Fact.out : p.Prime).dvd_mul.mp
    (hdvd.trans (Rat.add_den_dvd ((r : ℚ) / (p - 1)) h))).elim
    (not_dvd_div_sub_one_den r) (by simp [(Fact.out : p.Prime).not_dvd_one])

end OfRat

section MoritaProduct

private noncomputable def prodIcoInv {p : ℕ} [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  ∏ h ∈ Finset.Ico 1 n, moritaGamma ((h : ℤ_[p]) * Ring.inverse (n : ℤ_[p]))

private lemma isUnit_prodIcoInv {p : ℕ} [Fact p.Prime] (n : ℕ) :
    IsUnit (prodIcoInv (p := p) n) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun _ _ ↦ isUnit_moritaGamma _

private noncomputable def moritaRatio {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) : ℤ_[p] :=
  (∏ h ∈ Finset.range n, moritaGamma ((x + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p]))) *
    Ring.inverse (moritaGamma x * prodIcoInv n)

private lemma isUnit_moritaGamma_mul_prodIcoInv {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    IsUnit (moritaGamma x * prodIcoInv (p := p) n) :=
  (isUnit_moritaGamma x).mul (isUnit_prodIcoInv n)

private lemma moritaRatio_mul_den {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    moritaRatio (p := p) n x * (moritaGamma x * prodIcoInv (p := p) n) =
      ∏ h ∈ Finset.range n, moritaGamma ((x + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p])) := by
  rw [moritaRatio, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_moritaGamma_mul_prodIcoInv n x),
    mul_one]

private lemma continuous_moritaRatio {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Continuous (moritaRatio (p := p) n) := by
  refine Continuous.mul ?_ (continuous_inverse.comp ?_)
  · exact continuous_finsetProd _ fun h _ ↦
      moritaGamma.continuous.comp ((continuous_id.add continuous_const).mul continuous_const)
  · exact moritaGamma.continuous.mul continuous_const

private lemma moritaRatio_zero {p : ℕ} [Fact p.Prime] {n : ℕ} (hn1 : 1 ≤ n) :
    moritaRatio (p := p) n 0 = 1 := by
  rw [moritaRatio]
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.prod_insert (by simp)]
  simp only [Nat.cast_zero, add_zero, zero_mul, moritaGamma_zero, one_mul, zero_add]
  exact Ring.mul_inverse_cancel _ (isUnit_prodIcoInv (p := p) n)

private lemma moritaRatio_one {p : ℕ} [Fact p.Prime] {n : ℕ} (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n) :
    moritaRatio (p := p) n 1 = 1 := by
  rw [moritaRatio]
  have hn_unit : IsUnit (n : ℤ_[p]) := isUnit_natCast_iff.mpr hpn
  have hprod :
      ∏ h ∈ Finset.range n, moritaGamma ((1 + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p])) =
        moritaGamma 1 * prodIcoInv n := by
    have hbij :
        ∏ h ∈ Finset.range n, moritaGamma ((1 + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p])) =
          ∏ k ∈ Finset.Ico 1 (n + 1), moritaGamma ((k : ℤ_[p]) * Ring.inverse (n : ℤ_[p])) := by
      refine Finset.prod_bij (fun h _ ↦ h + 1) (fun h hh ↦ by
        rw [Finset.mem_range] at hh
        rw [Finset.mem_Ico]
        omega) (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ?_) (fun h _ ↦ by push_cast; ring_nf)
      rw [Finset.mem_Ico] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hbij, hIco, Finset.prod_insert (by simp), Ring.mul_inverse_cancel _ hn_unit]
    rfl
  rw [hprod]
  exact Ring.mul_inverse_cancel _ (isUnit_moritaGamma_mul_prodIcoInv n 1)

private lemma moritaRatio_add_one {p : ℕ} [Fact p.Prime] {n : ℕ} (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n)
    (x : ℤ_[p]) :
    moritaRatio (p := p) n (x + 1) * (if IsUnit x then (n : ℤ_[p]) else 1) =
      moritaRatio (p := p) n x := by
  have hn_unit : IsUnit (n : ℤ_[p]) := isUnit_natCast_iff.mpr hpn
  let nInv := Ring.inverse (n : ℤ_[p])
  have hnInv_unit : IsUnit nInv := hn_unit.ringInverse
  have hprod_shift :
      (∏ h ∈ Finset.range n, moritaGamma (((x + 1) + (h : ℤ_[p])) * nInv)) *
          moritaGamma (x * nInv) =
        (∏ h ∈ Finset.range n, moritaGamma ((x + (h : ℤ_[p])) * nInv)) *
          moritaGamma (x * nInv + 1) := by
    have hbij :
        ∏ h ∈ Finset.range n, moritaGamma (((x + 1) + (h : ℤ_[p])) * nInv) =
          ∏ k ∈ Finset.Ico 1 (n + 1), moritaGamma ((x + (k : ℤ_[p])) * nInv) := by
      refine Finset.prod_bij (fun h _ ↦ h + 1) (fun h hh ↦ by
        rw [Finset.mem_range] at hh
        rw [Finset.mem_Ico]
        omega) (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ?_) (fun h _ ↦ by
        congr 2; push_cast; ring)
      rw [Finset.mem_Ico] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hbij, hIco, Finset.prod_insert (by simp)]
    conv_rhs => rw [hrange, Finset.prod_insert (by simp)]
    have hn_eq : (x + (n : ℤ_[p])) * nInv = x * nInv + 1 := by
      dsimp [nInv]
      rw [add_mul, Ring.mul_inverse_cancel _ hn_unit]
    rw [hn_eq, Nat.cast_zero, add_zero]
    ring
  have hden_x : IsUnit (moritaGamma x * prodIcoInv (p := p) n) :=
    isUnit_moritaGamma_mul_prodIcoInv n x
  have hden_x1 : IsUnit (moritaGamma (x + 1) * prodIcoInv (p := p) n) :=
    isUnit_moritaGamma_mul_prodIcoInv n (x + 1)
  have hunit_mul : IsUnit (x * nInv) ↔ IsUnit x :=
    ⟨fun h ↦ by
      have : x = (x * nInv) * (n : ℤ_[p]) := by
        dsimp [nInv]
        rw [mul_assoc, Ring.inverse_mul_cancel _ hn_unit, mul_one]
      exact this ▸ h.mul hn_unit, fun h ↦ h.mul hnInv_unit⟩
  let numX := ∏ h ∈ Finset.range n, moritaGamma ((x + (h : ℤ_[p])) * nInv)
  let numX1 := ∏ h ∈ Finset.range n, moritaGamma (((x + 1) + (h : ℤ_[p])) * nInv)
  have hnum_step : numX1 = if IsUnit x then -(x * nInv) * numX else -numX := by
    have h1 := hprod_shift
    change numX1 * moritaGamma (x * nInv) = numX * moritaGamma (x * nInv + 1) at h1
    rw [moritaGamma_add_one (x * nInv)] at h1
    by_cases hx : IsUnit x
    · have hxu : IsUnit (x * nInv) := hunit_mul.mpr hx
      simp only [hx, ↓reduceIte, hxu] at h1 ⊢
      exact (isUnit_moritaGamma (x * nInv)).mul_right_cancel (by linear_combination h1)
    · have hxu : ¬ IsUnit (x * nInv) := mt hunit_mul.mp hx
      simp only [hx, ↓reduceIte, hxu] at h1 ⊢
      exact (isUnit_moritaGamma (x * nInv)).mul_right_cancel (by linear_combination h1)
  have hm1 : moritaRatio (p := p) n (x + 1) * (moritaGamma (x + 1) * prodIcoInv n) = numX1 :=
    moritaRatio_mul_den n (x + 1)
  have hm0 : moritaRatio (p := p) n x * (moritaGamma x * prodIcoInv n) = numX :=
    moritaRatio_mul_den n x
  refine (hden_x1.mul hden_x).mul_right_cancel ?_
  by_cases hx : IsUnit x
  · simp only [hx, ↓reduceIte] at hnum_step ⊢
    have hgx1 : moritaGamma (x + 1) = -x * moritaGamma x := moritaGamma_add_one_of_isUnit hx
    have hn_mul : nInv * (n : ℤ_[p]) = 1 := Ring.inverse_mul_cancel _ hn_unit
    calc
      moritaRatio (p := p) n (x + 1) * (n : ℤ_[p]) *
          ((moritaGamma (x + 1) * prodIcoInv n) * (moritaGamma x * prodIcoInv n))
        = numX1 * (n : ℤ_[p]) * (moritaGamma x * prodIcoInv n) := by rw [← hm1]; ring
      _ = -x * (nInv * (n : ℤ_[p])) * numX * (moritaGamma x * prodIcoInv n) := by
          rw [hnum_step]; ring
      _ = (moritaGamma (x + 1) * prodIcoInv n) *
            (moritaRatio (p := p) n x * (moritaGamma x * prodIcoInv n)) := by
          rw [hn_mul, hgx1, hm0]; ring
      _ = moritaRatio (p := p) n x *
            ((moritaGamma (x + 1) * prodIcoInv n) * (moritaGamma x * prodIcoInv n)) := by ring
  · simp only [hx, ↓reduceIte] at hnum_step ⊢
    have hgx1 : moritaGamma (x + 1) = -moritaGamma x :=
      moritaGamma_add_one_of_dvd (not_isUnit_iff_dvd.mp hx)
    calc
      moritaRatio (p := p) n (x + 1) * 1 *
          ((moritaGamma (x + 1) * prodIcoInv n) * (moritaGamma x * prodIcoInv n))
        = numX1 * (moritaGamma x * prodIcoInv n) := by rw [← hm1]; ring
      _ = (-moritaGamma x * prodIcoInv n) * numX := by rw [hnum_step]; ring
      _ = moritaRatio (p := p) n x *
            ((moritaGamma (x + 1) * prodIcoInv n) * (moritaGamma x * prodIcoInv n)) := by
          rw [← hm0, hgx1]; ring

private lemma moritaRatio_natCast_mul_pow {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n) (m : ℕ) :
    moritaRatio (p := p) n (m : ℤ_[p]) *
        (n : ℤ_[p]) ^ ((Finset.range m).filter (fun k ↦ ¬ p ∣ k)).card = 1 := by
  induction m with
  | zero => simp [moritaRatio_zero hn1]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hstep := moritaRatio_add_one hn1 hpn (m : ℤ_[p])
    rw [Nat.cast_add, Nat.cast_one]
    by_cases hm : p ∣ m
    · have hnu : ¬ IsUnit (m : ℤ_[p]) := mt isUnit_natCast_iff.mp (not_not.mpr hm)
      simp only [hm, not_true_eq_false, ↓reduceIte, hnu] at hstep ⊢
      rw [mul_one] at hstep
      rwa [hstep]
    · have hu : IsUnit (m : ℤ_[p]) := isUnit_natCast_iff.mpr hm
      simp only [hm, not_false_eq_true, ↓reduceIte, hu] at hstep ⊢
      rw [Finset.card_insert_of_notMem (by simp), pow_succ', ← mul_assoc, hstep, ih]

private lemma card_filter_dvd_range {p m : ℕ} (hp : 0 < p) (hm : 1 ≤ m) :
    ((Finset.range m).filter (fun k ↦ p ∣ k)).card = (m - 1) / p + 1 := by
  rw [← Finset.card_range ((m - 1) / p + 1)]
  refine (Finset.card_bij (fun j _ ↦ j * p) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hp h) (fun k hk ↦ ?_)).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    have hle : j ≤ (m - 1) / p := Nat.lt_succ_iff.mp hj
    have hmul : j * p ≤ ((m - 1) / p) * p := Nat.mul_le_mul_right p hle
    have hdiv : ((m - 1) / p) * p ≤ m - 1 := by
      rw [mul_comm]
      exact Nat.mul_div_le (m - 1) p
    exact ⟨by omega, dvd_mul_left p j⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨j, rfl⟩ := hk.2
    refine ⟨j, Finset.mem_range.mpr ?_, by ring⟩
    have hmul : j * p ≤ m - 1 := by
      rw [mul_comm]
      omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr hmul)

private lemma card_filter_not_dvd_geomSum {p a N : ℕ} (hp : p.Prime)
    (hap : a < p) (hN : 1 ≤ N) :
    ((Finset.range (a * (∑ i ∈ Finset.range N, p ^ i) + 1)).filter (fun k ↦ ¬ p ∣ k)).card =
      a * p ^ (N - 1) := by
  set S := ∑ i ∈ Finset.range N, p ^ i
  set S' := ∑ i ∈ Finset.range (N - 1), p ^ i
  have hS_split : S = S' + p ^ (N - 1) := by
    dsimp [S, S']
    rw [← Nat.sub_add_cancel hN, Finset.sum_range_succ, Nat.add_sub_cancel]
  have hS_step : S = 1 + p * S' := by
    dsimp [S, S']
    rw [← Nat.sub_add_cancel hN, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ pow_succ' p i)
  have hm1 : 1 ≤ a * S + 1 := by omega
  have hpart := (Finset.range (a * S + 1)).card_filter_add_card_filter_not (fun k ↦ p ∣ k)
  rw [Finset.card_range, card_filter_dvd_range hp.pos hm1, Nat.add_sub_cancel] at hpart
  have hdiv : (a * S) / p = a * S' := by
    rw [hS_step, mul_add, mul_one, mul_left_comm a p S',
      Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hap, zero_add]
  rw [hdiv] at hpart
  have hsub : a * S = a * S' + a * p ^ (N - 1) := by rw [hS_split, mul_add]
  omega

private lemma inverse_pow_of_isUnit {R : Type*} [CommMonoidWithZero R] {x : R}
    (hx : IsUnit x) (k : ℕ) : Ring.inverse (x ^ k) = Ring.inverse x ^ k := by
  rw [← hx.unit_spec, ← Units.val_pow_eq_pow_val, Ring.inverse_unit, Ring.inverse_unit,
    ← inv_pow, Units.val_pow_eq_pow_val]

private lemma moritaRatio_ofRat_sub_one_eq_pow {p : ℕ} [Fact p.Prime] {n r : ℕ}
    (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n) (hr : r ≤ p - 1) :
    moritaRatio (p := p) n (ofRat p ((r : ℚ) / (p - 1))) =
      (ZMod.teichmullerChar p (n : ZMod p)) ^ r := by
  have hp : p.Prime := Fact.out
  have hnz : (n : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hpn
  have hω_unit : IsUnit (ZMod.teichmullerChar p (n : ZMod p)) :=
    ZMod.isUnit_teichmullerChar hnz
  have hω_pow : (ZMod.teichmullerChar p (n : ZMod p)) ^ (p - 1) = 1 :=
    ZMod.teichmullerChar_pow_sub_one hnz
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Nat.cast_zero, zero_div, ofRat_zero, moritaRatio_zero hn1, pow_zero]
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · have hq : (((p - 1 : ℕ) : ℚ) / (p - 1)) = 1 := by
      have hp1 : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub hp.pos, Nat.cast_one]
      rw [hp1, div_self (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt))]
    rw [hq, ofRat_one, moritaRatio_one hn1 hpn, hω_pow]
  -- Remaining case: `1 ≤ r ≤ p - 2`, so `a := p - 1 - r` satisfies `1 ≤ a ≤ p - 2 < p`.
  set a := p - 1 - r
  have hap : a < p := by omega
  let S : ℕ → ℕ := fun N ↦ ∑ i ∈ Finset.range N, p ^ i
  let m : ℕ → ℕ := fun N ↦ a * S N + 1
  let x := ofRat p ((r : ℚ) / (p - 1))
  have hm_tendsto : Filter.Tendsto (fun N : ℕ ↦ (m N : ℤ_[p])) Filter.atTop (nhds x) := by
    have hx_eq : ((p - 1 : ℕ) : ℤ_[p]) * x = (r : ℤ_[p]) := by
      dsimp [x]
      rw [ofRat_natCast_div_sub_one, mul_comm, mul_assoc,
        Ring.inverse_mul_cancel _ isUnit_sub_one_natCast, mul_one]
    have hm_id (N : ℕ) :
        (m N : ℤ_[p]) =
          x + (a : ℤ_[p]) * Ring.inverse ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ N := by
      refine isUnit_sub_one_natCast.mul_left_cancel ?_
      have hgeom : ((p - 1 : ℕ) : ℤ_[p]) * (S N : ℤ_[p]) = (p : ℤ_[p]) ^ N - 1 := by
        dsimp [S]
        rw [Nat.cast_sub hp.pos, Nat.cast_one, Nat.cast_sum]
        simp_rw [Nat.cast_pow]
        rw [mul_comm]
        exact geom_sum_mul (p : ℤ_[p]) N
      have hm_z : ((p - 1 : ℕ) : ℤ_[p]) * (m N : ℤ_[p]) =
          (a : ℤ_[p]) * ((p : ℤ_[p]) ^ N - 1) + ((p - 1 : ℕ) : ℤ_[p]) := by
        dsimp [m]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_add, mul_one, mul_left_comm, hgeom]
      have ha_z : (a : ℤ_[p]) = ((p - 1 : ℕ) : ℤ_[p]) - (r : ℤ_[p]) := by
        have hsum := congrArg (Nat.cast : ℕ → ℤ_[p]) (show a + r = p - 1 by omega)
        rw [Nat.cast_add] at hsum
        exact eq_sub_of_add_eq hsum
      have hcancel :
          ((p - 1 : ℕ) : ℤ_[p]) *
              ((a : ℤ_[p]) * Ring.inverse ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ N) =
            (a : ℤ_[p]) * (p : ℤ_[p]) ^ N := by
        calc
          ((p - 1 : ℕ) : ℤ_[p]) *
              ((a : ℤ_[p]) * Ring.inverse ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ N)
            = (((p - 1 : ℕ) : ℤ_[p]) * Ring.inverse ((p - 1 : ℕ) : ℤ_[p])) *
                ((a : ℤ_[p]) * (p : ℤ_[p]) ^ N) := by ring
          _ = 1 * ((a : ℤ_[p]) * (p : ℤ_[p]) ^ N) := by
              rw [Ring.mul_inverse_cancel _ isUnit_sub_one_natCast]
          _ = (a : ℤ_[p]) * (p : ℤ_[p]) ^ N := one_mul _
      rw [hm_z, mul_add, hx_eq, hcancel]
      calc
        (a : ℤ_[p]) * ((p : ℤ_[p]) ^ N - 1) + ((p - 1 : ℕ) : ℤ_[p])
          = (a : ℤ_[p]) * (p : ℤ_[p]) ^ N + (((p - 1 : ℕ) : ℤ_[p]) - (a : ℤ_[p])) := by ring
        _ = (r : ℤ_[p]) + (a : ℤ_[p]) * (p : ℤ_[p]) ^ N := by rw [ha_z]; ring
    have hp_pow_zero : Filter.Tendsto (fun N : ℕ ↦ (p : ℤ_[p]) ^ N) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_pow, norm_p]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))
    have hlim := (tendsto_const_nhds (x := x)).add
      ((tendsto_const_nhds (x := (a : ℤ_[p]) * Ring.inverse ((p - 1 : ℕ) : ℤ_[p]))).mul
        hp_pow_zero)
    rw [mul_zero, add_zero] at hlim
    exact hlim.congr fun N ↦ (hm_id N).symm
  have hlhs :
      Filter.Tendsto (fun N : ℕ ↦ moritaRatio (p := p) n (m N : ℤ_[p]))
        Filter.atTop (nhds (moritaRatio (p := p) n x)) :=
    ((continuous_moritaRatio n).tendsto x).comp hm_tendsto
  have hn_unit : IsUnit (n : ℤ_[p]) := isUnit_natCast_iff.mpr hpn
  let nInv := Ring.inverse (n : ℤ_[p])
  have hm_eval : ∀ N ≥ 1, moritaRatio (p := p) n (m N : ℤ_[p]) = (nInv ^ (p ^ (N - 1))) ^ a := by
    intro N hN
    have hcard := card_filter_not_dvd_geomSum hp hap hN
    have hprod := moritaRatio_natCast_mul_pow hn1 hpn (m N)
    change moritaRatio (p := p) n (m N : ℤ_[p]) *
        (n : ℤ_[p]) ^ ((Finset.range (a * S N + 1)).filter (fun k ↦ ¬ p ∣ k)).card = 1 at hprod
    rw [hcard, mul_comm a (p ^ (N - 1)), pow_mul] at hprod
    refine (hn_unit.pow (p ^ (N - 1) * a)).mul_right_cancel ?_
    calc
      moritaRatio (p := p) n (m N : ℤ_[p]) * (n : ℤ_[p]) ^ (p ^ (N - 1) * a)
        = moritaRatio (p := p) n (m N : ℤ_[p]) * ((n : ℤ_[p]) ^ (p ^ (N - 1))) ^ a := by
          rw [pow_mul]
      _ = 1 := hprod
      _ = (nInv * (n : ℤ_[p])) ^ (p ^ (N - 1) * a) := by
          dsimp [nInv]
          rw [Ring.inverse_mul_cancel _ hn_unit, one_pow]
      _ = (nInv ^ (p ^ (N - 1))) ^ a * (n : ℤ_[p]) ^ (p ^ (N - 1) * a) := by
          rw [mul_pow, ← pow_mul, mul_comm (p ^ (N - 1)) a, pow_mul]
  have hn_tend :
      Filter.Tendsto (fun N : ℕ ↦ ((n : ℤ_[p]) ^ (p ^ (N - 1)))) Filter.atTop
        (nhds (ZMod.teichmullerChar p (n : ZMod p))) :=
    (ZMod.tendsto_natCast_pow_prime_pow_eq_teichmullerChar hpn).comp
      (Filter.tendsto_sub_atTop_nat 1)
  have hinv_tend :
      Filter.Tendsto (fun N : ℕ ↦ (nInv ^ (p ^ (N - 1))) ^ a) Filter.atTop
        (nhds ((Ring.inverse (ZMod.teichmullerChar p (n : ZMod p))) ^ a)) := by
    have hc := ((continuous_pow a).comp continuous_inverse).continuousAt.tendsto.comp hn_tend
    refine hc.congr fun N ↦ ?_
    dsimp [Function.comp_apply, nInv]
    rw [inverse_pow_of_isUnit hn_unit]
  have hrhs :
      Filter.Tendsto (fun N : ℕ ↦ moritaRatio (p := p) n (m N : ℤ_[p]))
        Filter.atTop (nhds ((Ring.inverse (ZMod.teichmullerChar p (n : ZMod p))) ^ a)) :=
    hinv_tend.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (hm_eval N hN).symm⟩)
  have heq := tendsto_nhds_unique hlhs hrhs
  rw [heq]
  refine (hω_unit.pow a).mul_right_cancel ?_
  calc
    (Ring.inverse (ZMod.teichmullerChar p (n : ZMod p))) ^ a *
        (ZMod.teichmullerChar p (n : ZMod p)) ^ a
      = (Ring.inverse (ZMod.teichmullerChar p (n : ZMod p)) *
          ZMod.teichmullerChar p (n : ZMod p)) ^ a := (mul_pow _ _ _).symm
    _ = 1 := by rw [Ring.inverse_mul_cancel _ hω_unit, one_pow]
    _ = (ZMod.teichmullerChar p (n : ZMod p)) ^ (p - 1) := hω_pow.symm
    _ = (ZMod.teichmullerChar p (n : ZMod p)) ^ (r + a) := by congr 1; omega
    _ = (ZMod.teichmullerChar p (n : ZMod p)) ^ r *
          (ZMod.teichmullerChar p (n : ZMod p)) ^ a := pow_add _ r a

private lemma teichmullerChar_zpow_sub_eq_pow {p : ℕ} [Fact p.Prime] {n r : ℕ}
    (hpn : ¬ p ∣ n) :
    ZMod.teichmullerChar p ((n : ZMod p) ^ ((r : ℤ) - (p - 1))) =
      (ZMod.teichmullerChar p (n : ZMod p)) ^ r := by
  have hnz : (n : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hpn
  have hpow : (n : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hnz
  have hsub : (n : ZMod p) ^ ((r : ℤ) - ((p - 1 : ℕ) : ℤ)) = (n : ZMod p) ^ r := by
    rw [zpow_sub₀ hnz, zpow_natCast, zpow_natCast, hpow, div_one]
  have hcast : ((r : ℤ) - (p - 1)) = ((r : ℤ) - ((p - 1 : ℕ) : ℤ)) := by
    rw [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  rw [hcast, hsub, map_pow]

/-- **Morita's multiplication formula** (`ℤ_[p]`-ratio form): for any prime `p`, integer `n ≥ 1`
with `¬ p ∣ n`, and `0 ≤ r ≤ p - 1`, letting `x = PadicInt.ofRat p ((r : ℚ) / (p - 1))`,
`(∏ h ∈ Finset.range n, moritaGamma ((x + h) * Ring.inverse (n : ℤ_[p]))) * Ring.inverse
(moritaGamma x * ∏ h ∈ Finset.Ico 1 n, moritaGamma ((h : ℤ_[p]) * Ring.inverse (n : ℤ_[p]))) =
ZMod.teichmullerChar p ((n : ZMod p) ^ ((r : ℤ) - (p - 1)))`. -/
theorem moritaGamma_mul_prod_div_zpow {p : ℕ} [Fact p.Prime] {n r : ℕ}
    (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n) (hr : r ≤ p - 1) :
    (∏ h ∈ Finset.range n,
      moritaGamma ((ofRat p ((r : ℚ) / (p - 1)) + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p]))) *
      Ring.inverse (moritaGamma (ofRat p ((r : ℚ) / (p - 1))) *
        ∏ h ∈ Finset.Ico 1 n, moritaGamma ((h : ℤ_[p]) * Ring.inverse (n : ℤ_[p]))) =
      ZMod.teichmullerChar p ((n : ZMod p) ^ ((r : ℤ) - (p - 1))) := by
  rw [teichmullerChar_zpow_sub_eq_pow hpn]
  exact moritaRatio_ofRat_sub_one_eq_pow hn1 hpn hr

/-- **Morita's multiplication formula**: for any prime `p`, integer `n ≥ 1` with `¬ p ∣ n`, and
`0 ≤ r ≤ p - 1`, letting `x = PadicInt.ofRat p ((r : ℚ) / (p - 1))`,
`∏ h ∈ Finset.range n, moritaGamma (ofRat p (((r : ℚ) / (p - 1) + h) / n)) =
(ZMod.teichmullerChar p (n : ZMod p)) ^ r * moritaGamma x *
∏ h ∈ Finset.Ico 1 n, moritaGamma (ofRat p ((h : ℚ) / n))`. -/
theorem moritaGamma_mul_prod_div {p : ℕ} [Fact p.Prime] {n r : ℕ}
    (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n) (hr : r ≤ p - 1) :
    ∏ h ∈ Finset.range n, moritaGamma (ofRat p (((r : ℚ) / (p - 1) + h) / n)) =
      (ZMod.teichmullerChar p (n : ZMod p)) ^ r *
        moritaGamma (ofRat p ((r : ℚ) / (p - 1))) *
        ∏ h ∈ Finset.Ico 1 n, moritaGamma (ofRat p ((h : ℚ) / n)) := by
  have hratio := moritaRatio_ofRat_sub_one_eq_pow hn1 hpn hr
  let x := ofRat p ((r : ℚ) / (p - 1))
  have hmul :
      ∏ h ∈ Finset.range n, moritaGamma ((x + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p])) =
        (ZMod.teichmullerChar p (n : ZMod p)) ^ r * (moritaGamma x * prodIcoInv (p := p) n) := by
    rw [← moritaRatio_mul_den n x, hratio]
  have hlhs :
      ∏ h ∈ Finset.range n, moritaGamma (ofRat p (((r : ℚ) / (p - 1) + h) / n)) =
        ∏ h ∈ Finset.range n, moritaGamma ((x + (h : ℤ_[p])) * Ring.inverse (n : ℤ_[p])) :=
    Finset.prod_congr rfl fun h _ ↦ by rw [ofRat_div_sub_one_add_natCast_div hpn r h]
  have hrhs :
      ∏ h ∈ Finset.Ico 1 n, moritaGamma (ofRat p ((h : ℚ) / n)) = prodIcoInv (p := p) n :=
    Finset.prod_congr rfl fun h _ ↦ by
      rw [ofRat_div_natCast (by simp [(Fact.out : p.Prime).not_dvd_one]) hpn, ofRat_natCast]
  rw [hlhs, hrhs, hmul, mul_assoc]

end MoritaProduct

section McCarthyLemma

private lemma prod_range_cycShift {α : Type*} [CommMonoid α] (f : ℕ → α) {t m : ℕ}
    (hm : m ≤ t) :
    ∏ k ∈ Finset.range t, f (if k < m then k + (t - m) else k - m) =
      ∏ h ∈ Finset.range t, f h := by
  refine Finset.prod_bij (fun k _ ↦ if k < m then k + (t - m) else k - m)
    (fun k hk ↦ Finset.mem_range.mpr (by
      rw [Finset.mem_range] at hk
      split_ifs <;> omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      rw [Finset.mem_range] at hk₁ hk₂
      split_ifs at heq <;> omega)
    (fun h hh ↦ by
      rw [Finset.mem_range] at hh
      by_cases hlt : h < t - m
      · refine ⟨h + m, Finset.mem_range.mpr (by omega), ?_⟩
        simp [show ¬ h + m < m by omega]
      · refine ⟨h - (t - m), Finset.mem_range.mpr (by omega), ?_⟩
        simp [show h - (t - m) < m by omega]
        omega)
    (fun _ _ ↦ rfl)

private lemma prod_Ico_fract_div {p : ℕ} [Fact p.Prime] (t : ℕ) :
    ∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat p (Int.fract ((h : ℚ) / t))) =
      ∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat p ((h : ℚ) / t)) := by
  refine Finset.prod_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Ico] at hh
  have ht0 : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one ht0).mpr (by exact_mod_cast hh.2)⟩]

private lemma teichmullerChar_zpow_eq_pow {p : ℕ} [Fact p.Prime] {t r : ℕ} (hpt : ¬ p ∣ t)
    {m q : ℤ} (hm : m = ((p - 1 : ℕ) : ℤ) * q + r) :
    ZMod.teichmullerChar p ((t : ZMod p) ^ m) = (ZMod.teichmullerChar p (t : ZMod p)) ^ r := by
  have hnz : (t : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hpt
  have hpow : (t : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hnz
  rw [hm, zpow_add₀ hnz, zpow_mul, zpow_natCast, zpow_natCast, hpow, one_zpow, one_mul, map_pow]

private lemma div_sub_one_add_natCast_div_mem_Ico {p t r h : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hr : r < p - 1) (hh : h < t) :
    0 ≤ ((r : ℚ) / (p - 1) + h) / t ∧ ((r : ℚ) / (p - 1) + h) / t < 1 := by
  have hp1_rat : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  have hp1_pos : (0 : ℚ) < p - 1 := by
    rw [hp1_rat]
    exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have ht_pos : (0 : ℚ) < t := by exact_mod_cast ht
  have hr_lt : (r : ℚ) / (p - 1) < 1 :=
    (div_lt_one hp1_pos).mpr (by rw [hp1_rat]; exact_mod_cast hr)
  have hh_le : (h : ℚ) ≤ (t : ℚ) - 1 := by
    have h1 : h + 1 ≤ t := hh
    have h2 := (Nat.cast_le (α := ℚ)).mpr h1
    push_cast at h2
    linarith
  refine ⟨div_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) hp1_pos.le)
    (Nat.cast_nonneg _)) ht_pos.le, (div_lt_one ht_pos).mpr ?_⟩
  linarith

/-- **McCarthy's Gamma product lemma (positive shift)**: for any prime `p`, `j ≤ p - 2`, and
`t ≥ 1` with `¬ p ∣ t`,
`ω(t^(t*j)) * Γ_p(fract(t*j / (p - 1))) * ∏_{1 ≤ h < t} Γ_p(fract(h / t)) =
∏_{0 ≤ h < t} Γ_p(fract(h / t + j / (p - 1)))`. -/
theorem mccarthy_gamma_prod {p : ℕ} [Fact p.Prime] {j t : ℕ}
    (hj : j ≤ p - 2) (ht1 : 1 ≤ t) (hpt : ¬ p ∣ t) :
    ZMod.teichmullerChar p ((t : ZMod p) ^ (t * j)) *
        moritaGamma (ofRat p (Int.fract ((t * j : ℚ) / (p - 1)))) *
        ∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat p (Int.fract ((h : ℚ) / t))) =
      ∏ h ∈ Finset.range t,
        moritaGamma (ofRat p (Int.fract ((h : ℚ) / t + (j : ℚ) / (p - 1)))) := by
  have hp : p.Prime := Fact.out
  have hjm : j < p - 1 := by
    have := hp.two_le
    omega
  have hp1_rat : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  set q := (t * j) / (p - 1)
  set r := (t * j) % (p - 1)
  have hqt : q < t :=
    Nat.div_lt_of_lt_mul ((Nat.mul_lt_mul_of_pos_left hjm ht1).trans_eq (mul_comm t (p - 1)))
  have hr : r < p - 1 := Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt)
  have hta : t * j = q * (p - 1) + r := (Nat.div_add_mod' (t * j) (p - 1)).symm
  have hta_q : (t : ℚ) * (j : ℚ) = (q : ℚ) * ((p : ℚ) - 1) + (r : ℚ) := by
    have := congrArg (Nat.cast : ℕ → ℚ) hta
    push_cast [hp.pos] at this
    exact this
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
    rw [hp1_rat]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt)
  have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfract_ta : Int.fract ((t * j : ℚ) / (p - 1)) = (r : ℚ) / (p - 1) := by
    rw [hp1_rat, ← Nat.cast_mul, Int.fract_div_natCast_eq_div_natCast_mod]
  have hchar :
      ZMod.teichmullerChar p ((t : ZMod p) ^ (t * j)) =
        (ZMod.teichmullerChar p (t : ZMod p)) ^ r := by
    rw [← zpow_natCast]
    exact teichmullerChar_zpow_eq_pow hpt (q := (q : ℤ)) (by
      have := congrArg (Nat.cast : ℕ → ℤ) hta
      push_cast at this ⊢
      linarith)
  rw [hchar, hfract_ta, prod_Ico_fract_div t, ← moritaGamma_mul_prod_div ht1 hpt hr.le]
  rw [← prod_range_cycShift (fun h ↦ moritaGamma (ofRat p (((r : ℚ) / (p - 1) + h) / t)))
    (Nat.sub_le t q)]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  congr 2
  by_cases hlt : k < t - q
  · simp only [hlt, ↓reduceIte]
    have hlt_t : k + (t - (t - q)) < t := by omega
    have heq : (k : ℚ) / t + (j : ℚ) / (p - 1) =
        ((r : ℚ) / (p - 1) + ((k + (t - (t - q)) : ℕ) : ℚ)) / t := by
      have hkq : k + (t - (t - q)) = k + q := by rw [Nat.sub_sub_self hqt.le]
      rw [hkq, Nat.cast_add]
      field_simp [ht_ne, hp1_ne]
      linarith
    rw [heq, Int.fract_eq_self.mpr (div_sub_one_add_natCast_div_mem_Ico hp ht1 hr hlt_t)]
  · simp only [hlt, ↓reduceIte]
    have hlt_t : k - (t - q) < t := by omega
    have heq : (k : ℚ) / t + (j : ℚ) / (p - 1) =
        ((r : ℚ) / (p - 1) + ((k - (t - q) : ℕ) : ℚ)) / t + 1 := by
      have hle : t - q ≤ k := not_lt.mp hlt
      rw [Nat.cast_sub hle, Nat.cast_sub hqt.le]
      field_simp [ht_ne, hp1_ne]
      linarith
    rw [heq, Int.fract_add_one,
      Int.fract_eq_self.mpr (div_sub_one_add_natCast_div_mem_Ico hp ht1 hr hlt_t)]

/-- **McCarthy's Gamma product lemma (negative shift)**: for any prime `p`, `j ≤ p - 2`, and
`t ≥ 1` with `¬ p ∣ t`,
`ω(t^(-(t*j))) * Γ_p(fract(-(t*j) / (p - 1))) * ∏_{1 ≤ h < t} Γ_p(fract(h / t)) =
∏_{0 ≤ h < t} Γ_p(fract(h / t - j / (p - 1)))`. -/
theorem mccarthy_gamma_prod_neg {p : ℕ} [Fact p.Prime] {j t : ℕ}
    (hj : j ≤ p - 2) (ht1 : 1 ≤ t) (hpt : ¬ p ∣ t) :
    ZMod.teichmullerChar p ((t : ZMod p) ^ (-(t * j : ℤ))) *
        moritaGamma (ofRat p (Int.fract (-(t * j : ℚ) / (p - 1)))) *
        ∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat p (Int.fract ((h : ℚ) / t))) =
      ∏ h ∈ Finset.range t,
        moritaGamma (ofRat p (Int.fract ((h : ℚ) / t - (j : ℚ) / (p - 1)))) := by
  have hp : p.Prime := Fact.out
  have hjm : j < p - 1 := by
    have := hp.two_le
    omega
  have hp1_rat : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  set q₀ := (t * j) / (p - 1)
  set s := (t * j) % (p - 1)
  have hq₀t : q₀ < t :=
    Nat.div_lt_of_lt_mul ((Nat.mul_lt_mul_of_pos_left hjm ht1).trans_eq (mul_comm t (p - 1)))
  have hs : s < p - 1 := Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt)
  have hdiv0 : t * j = q₀ * (p - 1) + s := (Nat.div_add_mod' (t * j) (p - 1)).symm
  let q₁ := if s = 0 then q₀ else q₀ + 1
  let r := if s = 0 then 0 else p - 1 - s
  have hq₁t : q₁ ≤ t := by
    dsimp [q₁]
    split_ifs <;> omega
  have hr : r < p - 1 := by
    dsimp [r]
    split_ifs <;> omega
  have hta : t * j + r = q₁ * (p - 1) := by
    dsimp [q₁, r]
    split_ifs with hs0
    · rw [hs0, add_zero] at hdiv0
      omega
    · rw [add_mul, one_mul]
      omega
  have hta_q : (t : ℚ) * (j : ℚ) + (r : ℚ) = (q₁ : ℚ) * ((p : ℚ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) hta
    push_cast [hp.pos] at this
    exact this
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
    rw [hp1_rat]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt)
  have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfract_ta : Int.fract (-(t * j : ℚ) / (p - 1)) = (r : ℚ) / (p - 1) := by
    have heq : -(t * j : ℚ) / (p - 1) = (r : ℚ) / (p - 1) + ((-(q₁ : ℤ) : ℤ) : ℚ) := by
      field_simp [hp1_ne]
      push_cast
      linarith
    have hr_mem : 0 ≤ (r : ℚ) / (p - 1) ∧ (r : ℚ) / (p - 1) < 1 := by
      have hp1_pos : (0 : ℚ) < p - 1 := by
        rw [hp1_rat]
        exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
      exact ⟨div_nonneg (Nat.cast_nonneg _) hp1_pos.le,
        (div_lt_one hp1_pos).mpr (by rw [hp1_rat]; exact_mod_cast hr)⟩
    rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr hr_mem]
  have hchar :
      ZMod.teichmullerChar p ((t : ZMod p) ^ (-(t * j : ℤ))) =
        (ZMod.teichmullerChar p (t : ZMod p)) ^ r :=
    teichmullerChar_zpow_eq_pow hpt (q := -(q₁ : ℤ)) (by
      have := congrArg (Nat.cast : ℕ → ℤ) hta
      push_cast at this
      linarith)
  rw [hchar, hfract_ta, prod_Ico_fract_div t, ← moritaGamma_mul_prod_div ht1 hpt hr.le]
  rw [← prod_range_cycShift (fun h ↦ moritaGamma (ofRat p (((r : ℚ) / (p - 1) + h) / t))) hq₁t]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  congr 2
  by_cases hlt : k < q₁
  · simp only [hlt, ↓reduceIte]
    have hlt_t : k + (t - q₁) < t := by omega
    have heq : (k : ℚ) / t - (j : ℚ) / (p - 1) =
        ((r : ℚ) / (p - 1) + ((k + (t - q₁) : ℕ) : ℚ)) / t - 1 := by
      rw [Nat.cast_add, Nat.cast_sub hq₁t]
      field_simp [ht_ne, hp1_ne]
      linarith
    rw [heq, Int.fract_sub_one,
      Int.fract_eq_self.mpr (div_sub_one_add_natCast_div_mem_Ico hp ht1 hr hlt_t)]
  · simp only [hlt, ↓reduceIte]
    have hlt_t : k - q₁ < t := by omega
    have heq : (k : ℚ) / t - (j : ℚ) / (p - 1) =
        ((r : ℚ) / (p - 1) + ((k - q₁ : ℕ) : ℚ)) / t := by
      have hle : q₁ ≤ k := not_lt.mp hlt
      rw [Nat.cast_sub hle]
      field_simp [ht_ne, hp1_ne]
      linarith
    rw [heq, Int.fract_eq_self.mpr (div_sub_one_add_natCast_div_mem_Ico hp ht1 hr hlt_t)]

/-- **Sextic/cubic identity for Morita's `p`-adic Gamma function**: for every prime `p > 3`,
`Γ_p(1 / 6) * Γ_p(5 / 6) = (3 / p) * (Γ_p(1 / 3) * Γ_p(2 / 3))` in `ℤ_[p]`. -/
theorem moritaGamma_sixth_mul_five_sixths_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    moritaGamma (ofRat p (1 / 6)) * moritaGamma (ofRat p (5 / 6)) =
      (quadraticChar (ZMod p) 3 : ℤ_[p]) *
        (moritaGamma (ofRat p (1 / 3)) * moritaGamma (ofRat p (2 / 3))) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have ht3 : ¬ p ∣ 3 := fun hd ↦ by
    have := Nat.le_of_dvd (by omega) hd
    omega
  set j : ℕ := (p - 1) / 2
  have hj_pos : 0 < j := by omega
  have hj_mul : 2 * j = p - 1 := (mul_comm 2 j).trans
    (Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one)))
  have hj_div : (j : ℚ) / ((p : ℚ) - 1) = 1 / 2 := by
    have hj_ne_q : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    have h2j : (2 : ℚ) * (j : ℚ) = (p : ℚ) - 1 := by
      have hq : ((2 * j : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hj_mul
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hq
    rw [← h2j]
    field_simp
  have hspec := mccarthy_gamma_prod (p := p) (j := j) (t := 3) (by omega) (by omega) ht3
  rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide, show Finset.range 3 = {0, 1, 2} by decide,
    Finset.prod_pair (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide)] at hspec
  have h3_ne0 : (3 : ZMod p) ≠ 0 := fun h0 ↦ ht3 ((ZMod.natCast_eq_zero_iff 3 p).mp h0)
  have hω3 : ZMod.teichmullerChar p ((3 : ZMod p) ^ (3 * j)) =
      (quadraticChar (ZMod p) 3 : ℤ_[p]) := by
    have hpow : ZMod.teichmullerChar p ((3 : ZMod p) ^ (3 * j)) =
        ((ZMod.teichmullerChar p ^ j) 3) ^ 3 := by
      rw [map_pow, MulChar.pow_apply' _ hj_pos.ne', ← pow_mul, mul_comm]
    rw [hpow, ZMod.teichmullerChar_pow_half hp2 3, ← Int.cast_pow,
      show 3 = 2 + 1 by rfl, pow_add, pow_one, quadraticChar_sq_one h3_ne0, one_mul]
  have hfr3j : Int.fract (((3 : ℕ) * (j : ℚ)) / (p - 1)) = 1 / 2 := by
    rw [show ((3 : ℕ) * (j : ℚ)) / (p - 1) = 3 * ((j : ℚ) / (p - 1)) by push_cast; ring, hj_div,
      show (3 : ℚ) * (1 / 2) = 1 / 2 + (1 : ℤ) by norm_num, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hfr0 : Int.fract (((0 : ℕ) : ℚ) / (3 : ℕ) + (j : ℚ) / (p - 1)) = 1 / 2 := by
    rw [hj_div]
    norm_num
  have hfr1 : Int.fract (((1 : ℕ) : ℚ) / (3 : ℕ) + (j : ℚ) / (p - 1)) = 5 / 6 := by
    rw [hj_div, show ((1 : ℕ) : ℚ) / (3 : ℕ) + 1 / 2 = 5 / 6 by norm_num]
    exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hfr2 : Int.fract (((2 : ℕ) : ℚ) / (3 : ℕ) + (j : ℚ) / (p - 1)) = 1 / 6 := by
    rw [hj_div, show ((2 : ℕ) : ℚ) / (3 : ℕ) + 1 / 2 = 1 / 6 + (1 : ℤ) by norm_num,
      Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hfr13 : Int.fract (((1 : ℕ) : ℚ) / (3 : ℕ)) = 1 / 3 := by norm_num
  have hfr23 : Int.fract (((2 : ℕ) : ℚ) / (3 : ℕ)) = 2 / 3 := by norm_num
  simp only [Nat.cast_ofNat] at hspec hfr3j hfr0 hfr1 hfr2 hfr13 hfr23
  rw [hω3, hfr3j, hfr0, hfr1, hfr2, hfr13, hfr23] at hspec
  apply (isUnit_moritaGamma (ofRat p (1 / 2))).mul_left_cancel
  linear_combination -hspec

end McCarthyLemma

section Witnesses

-- Local primality witness `Fact (Nat.Prime 5)` for $5$-adic witnesses.
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Concrete witness (under standard Lean axioms) for Morita's multiplication formula at
-- `p = 5`, `n = 2`, `r = 1`.
private theorem moritaGamma_mul_prod_div_five_witness :
    orderOf (ZMod.teichmullerChar 5) = 4 ∧
    ZMod.teichmullerChar 5 (2 : ZMod 5) ≠ 1 ∧
    moritaGamma (ofRat 5 (1 / 8)) * moritaGamma (ofRat 5 (5 / 8)) =
      ZMod.teichmullerChar 5 (2 : ZMod 5) * moritaGamma (ofRat 5 (1 / 4)) *
        moritaGamma (ofRat 5 (1 / 2)) := by
  have hord : orderOf (ZMod.teichmullerChar 5) = 4 := ZMod.orderOf_teichmullerChar 5
  have hne : ZMod.teichmullerChar 5 (2 : ZMod 5) ≠ 1 := fun heq ↦ by
    have hmod := congrArg PadicInt.toZMod heq
    rw [ZMod.toZMod_teichmullerChar, map_one] at hmod
    revert hmod
    decide
  have hprod := moritaGamma_mul_prod_div (p := 5) (n := 2) (r := 1)
    (by decide) (by decide) (by decide)
  rw [Finset.prod_range_succ, Finset.prod_range_one, Nat.Ico_succ_singleton,
    Finset.prod_singleton] at hprod
  norm_num at hprod
  exact ⟨hord, hne, hprod⟩

-- Concrete witness (under standard Lean axioms) for McCarthy's Gamma product lemmas at
-- `p = 5`, `t = 2`, `j = 1`.
private theorem mccarthy_gamma_prod_five_witness :
    PadicInt.toZMod (moritaGamma (ofRat 5 (1 / 2))) = 3 ∧
    ZMod.teichmullerChar 5 ((2 : ZMod 5) ^ (2 : ℕ)) *
        moritaGamma (ofRat 5 (1 / 2)) * moritaGamma (ofRat 5 (1 / 2)) =
      moritaGamma (ofRat 5 (1 / 4)) * moritaGamma (ofRat 5 (3 / 4)) ∧
    ZMod.teichmullerChar 5 ((2 : ZMod 5) ^ (-2 : ℤ)) *
        moritaGamma (ofRat 5 (1 / 2)) * moritaGamma (ofRat 5 (1 / 2)) =
      moritaGamma (ofRat 5 (3 / 4)) * moritaGamma (ofRat 5 (1 / 4)) := by
  have hhalf : PadicInt.toZMod (moritaGamma (ofRat 5 (1 / 2))) = 3 := by
    have hdiff : ‖ofRat 5 (1 / 2) - ((3 : ℕ) : ℤ_[5])‖ ≤ ((5 : ℕ) : ℝ) ^ (-(1 : ℕ) : ℤ) := by
      rw [norm_le_pow_iff_mem_span_pow, pow_one, Ideal.mem_span_singleton]
      refine ⟨ofRat 5 (-1 / 2), ?_⟩
      apply PadicInt.ext
      change ((ofRat 5 (1 / 2) : ℤ_[5]) : ℚ_[5]) - ((3 : ℕ) : ℚ_[5]) =
        ((5 : ℕ) : ℚ_[5]) * ((ofRat 5 (-1 / 2) : ℤ_[5]) : ℚ_[5])
      rw [coe_ofRat (by norm_num), coe_ofRat (by norm_num)]
      norm_num
    have hlip := (norm_moritaGamma_sub_le (p := 5) (by decide) (ofRat 5 (1 / 2)) 3).trans hdiff
    rw [norm_le_pow_iff_mem_span_pow, pow_one, ← maximalIdeal_eq_span_p, ← ker_toZMod,
      RingHom.mem_ker, map_sub, sub_eq_zero] at hlip
    change toZMod (moritaGamma (ofRat 5 (1 / 2))) = 3
    rw [hlip]
    change toZMod (moritaGamma ((3 : ℕ) : ℤ_[5])) = 3
    rw [moritaGamma_natCast, moritaSeq_succ_of_not_dvd (by decide), moritaSeq_two,
      mul_one, Int.cast_neg, Int.cast_natCast, map_neg, map_natCast]
    decide
  have hpos := mccarthy_gamma_prod (p := 5) (j := 1) (t := 2)
    (by decide) (by decide) (by decide)
  have hneg := mccarthy_gamma_prod_neg (p := 5) (j := 1) (t := 2)
    (by decide) (by decide) (by decide)
  rw [Nat.Ico_succ_singleton, Finset.prod_singleton, Finset.prod_range_succ,
    Finset.prod_range_one] at hpos hneg
  norm_num at hpos hneg
  exact ⟨hhalf, hpos, hneg⟩

end Witnesses

end PadicInt
