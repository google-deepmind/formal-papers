module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Complement

import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Pow

/-!
# Semi-Primitive Roots Modulo `n` and the Lee–Kwon–Shin Decomposition

For `n : ℕ`, a unit `h : (ZMod n)ˣ` is a *semi-primitive root* (`PaperLib.ZMod.IsSemiPrimitiveRoot`)
if `2 * orderOf h = n.totient`, and an integer `h : ℤ` is a *semi-primitive root modulo `n`*
(`PaperLib.ZMod.IsSemiPrimitiveRootMod`) if it projects to a semi-primitive root in `(ZMod n)ˣ`.

Whenever `-1 ∉ Subgroup.zpowers h`, the cyclic subgroup `⟨h⟩` of order `n.totient / 2` and the
sign subgroup `{±1}` are internal complements in `(ZMod n)ˣ`, yielding an explicit group
isomorphism `(ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2))` (`unitsEquiv`) and
representing every unit as `± h ^ i` for `0 ≤ i < n.totient / 2`. Conversely, the theorem of
Lee, Kwon, and Shin (`exists_isSemiPrimitiveRoot_of_mulEquiv`) proves that whenever `(ZMod n)ˣ`
is abstractly isomorphic to `Multiplicative (ZMod 2 × ZMod (n.totient / 2))`, there exists a
semi-primitive root `h : (ZMod n)ˣ` avoiding `-1`, ruling out the `4 ∣ n.totient / 2` obstruction
via the cyclicity of the subgroup of squares modulo odd prime factors of `n`.

## Main declarations

- `PaperLib.ZMod.IsSemiPrimitiveRoot`, `PaperLib.ZMod.isSemiPrimitiveRoot_def`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.three_le`, `PaperLib.ZMod.IsSemiPrimitiveRoot.even_totient`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.totient_div_two_pos`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.orderOf_eq`,
  `PaperLib.ZMod.isSemiPrimitiveRoot_iff_orderOf_eq`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.pow_totient_div_two`.
- `PaperLib.ZMod.IsSemiPrimitiveRootMod`, `PaperLib.ZMod.isSemiPrimitiveRootMod_def`,
  `PaperLib.ZMod.isSemiPrimitiveRootMod_iff`,
  `PaperLib.ZMod.isSemiPrimitiveRootMod_iff_orderOf_eq`,
  `PaperLib.ZMod.IsSemiPrimitiveRootMod.three_le`,
  `PaperLib.ZMod.IsSemiPrimitiveRootMod.odd_of_even`,
  `PaperLib.ZMod.IsSemiPrimitiveRootMod.unit`, `PaperLib.ZMod.isSemiPrimitiveRootMod_congr`.
- `PaperLib.ZMod.IsSemiPrimitiveRoot.isComplement'_zpowers_neg_one`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.unitsEquiv`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.exists_pow_eq_or_neg_eq`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.set_univ_eq_pm_pow`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.univ_eq_image_pm_pow`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.neg_one_notMem_zpowers_of_odd`.
- `PaperLib.ZMod.isSemiPrimitiveRoot_neg_one_eight`,
  `PaperLib.ZMod.neg_one_mem_zpowers_neg_one_eight`,
  `PaperLib.ZMod.image_pm_pow_neg_one_eight_ne_univ`,
  `PaperLib.ZMod.isSemiPrimitiveRoot_neg_one_twelve`, `PaperLib.ZMod.isSemiPrimitiveRoot_two_seven`,
  `PaperLib.ZMod.isSemiPrimitiveRoot_two_fifteen`.
- `PaperLib.ZMod.exists_isSemiPrimitiveRoot_and_notMem_zpowers_of_mulEquiv`,
  `PaperLib.ZMod.exists_isSemiPrimitiveRoot_set_univ_of_mulEquiv`,
  `PaperLib.ZMod.exists_isSemiPrimitiveRoot_of_mulEquiv`.

## References

- K.-S. Lee, M. Kwon, M.-K. Kang, and G. Shin, *Semi-primitive root modulo `n`*, Honam Math. J.
  **33**(2), 181–186 (2011).
- K.-S. Lee, M. Kwon, and G. Shin, *Multiplicative groups of integers with semi-primitive roots
  modulo `n`*, Commun. Korean Math. Soc. **28**(1), 71–77 (2013).
* Bianca Sosnovski, *Semi-primitive roots and the discrete logarithm module $2^k$*,
  arXiv:2211.09163 (2022) (source licensed under CC BY 4.0).
-/

public section

open ZMod
open Multiplicative

namespace PaperLib.ZMod

/-! ### 1. Definitions and Basic Arithmetic Properties -/

/-- A unit `h : (ZMod n)ˣ` is a *semi-primitive root* if twice its multiplicative order equals
Euler's totient `n.totient`. -/
def IsSemiPrimitiveRoot {n : ℕ} (h : (ZMod n)ˣ) : Prop :=
  2 * orderOf h = n.totient

@[grind =]
theorem isSemiPrimitiveRoot_def {n : ℕ} {h : (ZMod n)ˣ} :
    IsSemiPrimitiveRoot h ↔ 2 * orderOf h = n.totient :=
  Iff.rfl

/-- An integer `h : ℤ` is a *semi-primitive root modulo `n`* if it reduces to a unit in
`(ZMod n)ˣ` that is a semi-primitive root. -/
def IsSemiPrimitiveRootMod (h : ℤ) (n : ℕ) : Prop :=
  ∃ u : (ZMod n)ˣ, (u : ZMod n) = h ∧ IsSemiPrimitiveRoot u

@[grind =]
theorem isSemiPrimitiveRootMod_def {h : ℤ} {n : ℕ} :
    IsSemiPrimitiveRootMod h n ↔ ∃ u : (ZMod n)ˣ, (u : ZMod n) = h ∧ IsSemiPrimitiveRoot u :=
  Iff.rfl

/-- Any modulus `n` admitting a semi-primitive root in `(ZMod n)ˣ` satisfies `3 ≤ n`. -/
theorem IsSemiPrimitiveRoot.three_le {n : ℕ} {h : (ZMod n)ˣ} (hh : IsSemiPrimitiveRoot h) :
    3 ≤ n := by
  have hpos : 0 < orderOf h := orderOf_pos h
  have htot : 2 ≤ n.totient := by
    have heq : 2 * orderOf h = n.totient := hh
    omega
  by_contra hlt
  push Not at hlt
  interval_cases n <;> simp_all

/-- Any modulus `n` admitting a semi-primitive root in `(ZMod n)ˣ` is nonzero. -/
theorem IsSemiPrimitiveRoot.ne_zero {n : ℕ} {h : (ZMod n)ˣ} (hh : IsSemiPrimitiveRoot h) :
    n ≠ 0 := by
  have h3 := hh.three_le
  omega

/-- If `(ZMod n)ˣ` admits a semi-primitive root, then `n.totient` is even. -/
theorem IsSemiPrimitiveRoot.even_totient {n : ℕ} {h : (ZMod n)ˣ} (hh : IsSemiPrimitiveRoot h) :
    Even n.totient :=
  ⟨orderOf h, by
    have heq : 2 * orderOf h = n.totient := hh
    omega⟩

/-- If `h : (ZMod n)ˣ` is a semi-primitive root, then `0 < n.totient / 2`. -/
theorem IsSemiPrimitiveRoot.totient_div_two_pos {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) : 0 < n.totient / 2 := by
  have hpos : 0 < orderOf h := orderOf_pos h
  have heq : 2 * orderOf h = n.totient := hh
  omega

/-- The multiplicative order of a semi-primitive root `h : (ZMod n)ˣ` equals `n.totient / 2`. -/
theorem IsSemiPrimitiveRoot.orderOf_eq {n : ℕ} {h : (ZMod n)ˣ} (hh : IsSemiPrimitiveRoot h) :
    orderOf h = n.totient / 2 := by
  have heq : 2 * orderOf h = n.totient := hh
  omega

/-- For `3 ≤ n`, a unit `h : (ZMod n)ˣ` is a semi-primitive root if and only if
`orderOf h = n.totient / 2`. -/
theorem isSemiPrimitiveRoot_iff_orderOf_eq {n : ℕ} (hn : 3 ≤ n) {h : (ZMod n)ˣ} :
    IsSemiPrimitiveRoot h ↔ orderOf h = n.totient / 2 := by
  obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < n)
  rw [isSemiPrimitiveRoot_def]
  omega

/-- Every semi-primitive root `h : (ZMod n)ˣ` satisfies `h ^ (n.totient / 2) = 1`. -/
theorem IsSemiPrimitiveRoot.pow_totient_div_two {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) : h ^ (n.totient / 2) = 1 := by
  rw [← hh.orderOf_eq, pow_orderOf_eq_one]

/-- Characterization of `IsSemiPrimitiveRootMod h n` by coprimality with `n` and order in
`ZMod n`. -/
theorem isSemiPrimitiveRootMod_iff {h : ℤ} {n : ℕ} :
    IsSemiPrimitiveRootMod h n ↔ IsCoprime h (n : ℤ) ∧ 2 * orderOf (h : ZMod n) = n.totient := by
  rw [isSemiPrimitiveRootMod_def]
  constructor
  · rintro ⟨u, hu, hh⟩
    have hisu : IsUnit (h : ZMod n) := hu ▸ u.isUnit
    have hcop : IsCoprime h (n : ℤ) :=
      isCoprime_comm.mp ((isUnit_intCast_iff_isCoprime h n).mp hisu)
    have hord : orderOf (h : ZMod n) = orderOf u := by
      rw [← hu]
      exact orderOf_units (y := u)
    exact ⟨hcop, hord ▸ hh⟩
  · rintro ⟨hcop, hord⟩
    refine ⟨unitOfIsCoprime h hcop, coe_unitOfIsCoprime h hcop, ?_⟩
    rw [isSemiPrimitiveRoot_def, ← orderOf_units (y := unitOfIsCoprime h hcop),
      coe_unitOfIsCoprime]
    exact hord

/-- For `3 ≤ n`, `IsSemiPrimitiveRootMod h n` holds iff `h` is coprime to `n` and `(h : ZMod n)`
has multiplicative order `n.totient / 2`. -/
theorem isSemiPrimitiveRootMod_iff_orderOf_eq {h : ℤ} {n : ℕ} (hn : 3 ≤ n) :
    IsSemiPrimitiveRootMod h n ↔
      IsCoprime h (n : ℤ) ∧ orderOf (h : ZMod n) = n.totient / 2 := by
  obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < n)
  rw [isSemiPrimitiveRootMod_iff]
  refine and_congr_right fun _ ↦ ?_
  omega

/-- If a unit `u : (ZMod n)ˣ` coerces to `(h : ZMod n)`, then `IsSemiPrimitiveRootMod h n` is
equivalent to `IsSemiPrimitiveRoot u`. -/
theorem isSemiPrimitiveRootMod_iff_of_coe_eq {n : ℕ} {u : (ZMod n)ˣ} {h : ℤ}
    (hu : (u : ZMod n) = h) :
    IsSemiPrimitiveRootMod h n ↔ IsSemiPrimitiveRoot u := by
  rw [isSemiPrimitiveRootMod_def]
  refine ⟨fun ⟨v, hv, hv_spr⟩ ↦ ?_, fun hu_spr ↦ ⟨u, hu, hu_spr⟩⟩
  have huv : v = u := Units.ext (hv.trans hu.symm)
  exact huv ▸ hv_spr

/-- Any integer semi-primitive root modulo `n` is coprime to `n`. -/
theorem IsSemiPrimitiveRootMod.isCoprime {h : ℤ} {n : ℕ} (hh : IsSemiPrimitiveRootMod h n) :
    IsCoprime h (n : ℤ) :=
  (isSemiPrimitiveRootMod_iff.mp hh).1

/-- Any modulus `n` admitting an integer semi-primitive root satisfies `3 ≤ n`. -/
theorem IsSemiPrimitiveRootMod.three_le {h : ℤ} {n : ℕ} (hh : IsSemiPrimitiveRootMod h n) :
    3 ≤ n := by
  obtain ⟨_, _, hu⟩ := hh
  exact hu.three_le

/-- If `n` is even, any integer semi-primitive root modulo `n` is odd. -/
theorem IsSemiPrimitiveRootMod.odd_of_even {h : ℤ} {n : ℕ} (hh : IsSemiPrimitiveRootMod h n)
    (hn : Even n) : Odd h := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro h2h
  obtain ⟨k, rfl⟩ := hn
  have h2n : (2 : ℤ) ∣ ((k + k : ℕ) : ℤ) := ⟨k, by push_cast; ring⟩
  have hisu : IsUnit (2 : ℤ) := hh.isCoprime.isUnit_of_dvd' h2h h2n
  rcases Int.isUnit_eq_one_or hisu with h1 | hm1 <;> omega

/-- The canonical unit in `(ZMod n)ˣ` associated to an integer semi-primitive root modulo `n`. -/
def IsSemiPrimitiveRootMod.unit {h : ℤ} {n : ℕ} (hh : IsSemiPrimitiveRootMod h n) : (ZMod n)ˣ :=
  unitOfIsCoprime h hh.isCoprime

theorem IsSemiPrimitiveRootMod.unit_def {h : ℤ} {n : ℕ} (hh : IsSemiPrimitiveRootMod h n) :
    hh.unit = unitOfIsCoprime h hh.isCoprime := by
  rfl

@[simp, grind =]
theorem IsSemiPrimitiveRootMod.coe_unit {h : ℤ} {n : ℕ} (hh : IsSemiPrimitiveRootMod h n) :
    ((hh.unit : (ZMod n)ˣ) : ZMod n) = h := by
  rfl

@[simp]
theorem IsSemiPrimitiveRootMod.isSemiPrimitiveRoot_unit {h : ℤ} {n : ℕ}
    (hh : IsSemiPrimitiveRootMod h n) : IsSemiPrimitiveRoot hh.unit :=
  (isSemiPrimitiveRootMod_iff_of_coe_eq hh.coe_unit).mp hh

/-- Being a semi-primitive root modulo `n` depends only on the residue class modulo `n`. -/
theorem isSemiPrimitiveRootMod_congr {h h' : ℤ} {n : ℕ} (hcong : h ≡ h' [ZMOD n]) :
    IsSemiPrimitiveRootMod h n ↔ IsSemiPrimitiveRootMod h' n := by
  have heq : (h : ZMod n) = (h' : ZMod n) := (intCast_eq_intCast_iff h h' n).mpr hcong
  simp only [isSemiPrimitiveRootMod_def, heq]

/-- Transfer `IsSemiPrimitiveRootMod` across an integer congruence modulo `n`. -/
theorem IsSemiPrimitiveRootMod.congr {h h' : ℤ} {n : ℕ} (hh : IsSemiPrimitiveRootMod h n)
    (hcong : h ≡ h' [ZMOD n]) : IsSemiPrimitiveRootMod h' n :=
  (isSemiPrimitiveRootMod_congr hcong).mp hh

/-! ### 2. Direct-Product Decomposition and Signed Power Enumeration -/

private lemma disjoint_zpowers_neg_one_of_notMem {G : Type*} [CommGroup G] [HasDistribNeg G]
    {h : G} (hneg : (-1 : G) ∉ Subgroup.zpowers h) :
    Disjoint (Subgroup.zpowers h) (Subgroup.zpowers (-1 : G)) := by
  refine Subgroup.disjoint_def.mpr fun hx hxneg ↦ ?_
  rw [Subgroup.mem_zpowers_iff] at hxneg
  obtain ⟨k, rfl⟩ := hxneg
  rcases Int.even_or_odd k with hev | hodd
  · exact hev.neg_one_zpow
  · exfalso
    rw [hodd.neg_one_zpow] at hx
    exact hneg hx

/-- If `h : (ZMod n)ˣ` is a semi-primitive root with `-1 ∉ Subgroup.zpowers h`, then the cyclic
subgroups generated by `h` and `-1` are internal complements in `(ZMod n)ˣ`. -/
theorem IsSemiPrimitiveRoot.isComplement'_zpowers_neg_one {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    (Subgroup.zpowers h).IsComplement' (Subgroup.zpowers (-1 : (ZMod n)ˣ)) := by
  have hn3 : 3 ≤ n := hh.three_le
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := nontrivial_iff.mpr (by omega)
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_
    (disjoint_zpowers_neg_one_of_notMem hneg)
  rw [Nat.card_zpowers, Nat.card_zpowers, Units.orderOf_neg_one, ringChar_zmod_n,
    ite_eq_right (by omega), Nat.card_eq_fintype_card, card_units_eq_totient, mul_comm]
  exact hh

private noncomputable def unitsSemiPrimitiveHom {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) :
    Multiplicative (ZMod 2 × ZMod (n.totient / 2)) →* (ZMod n)ˣ :=
  AddMonoidHom.toMultiplicativeLeft <|
    (ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul (-1)), by simp [← ofMul_zpow]⟩).coprod
    (ZMod.lift (n.totient / 2) ⟨zmultiplesHom _ (Additive.ofMul h), by
      simp only [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast,
        hh.pow_totient_div_two, ofMul_one]⟩)

private theorem unitsSemiPrimitiveHom_apply {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (x : ZMod 2 × ZMod (n.totient / 2)) :
    unitsSemiPrimitiveHom hh (ofAdd x) = (-1) ^ x.1.val * h ^ x.2.val := by
  have : NeZero (n.totient / 2) := ⟨hh.totient_div_two_pos.ne'⟩
  obtain ⟨s, k⟩ := x
  have hs : s = ((s.val : ℤ) : ZMod 2) := by simp
  have hk : k = ((k.val : ℤ) : ZMod (n.totient / 2)) := by simp
  conv_lhs => rw [hs, hk]
  simp only [unitsSemiPrimitiveHom, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd,
    AddMonoidHom.coprod_apply, ZMod.lift_coe, zmultiplesHom_apply]
  simp [-ZMod.natCast_val]

private theorem unitsSemiPrimitiveHom_injective {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    Function.Injective (unitsSemiPrimitiveHom hh) := by
  have : NeZero (n.totient / 2) := ⟨hh.totient_div_two_pos.ne'⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨⟨s, k⟩, rfl⟩ : ∃ y, ofAdd y = x := ⟨x.toAdd, rfl⟩
  rw [unitsSemiPrimitiveHom_apply] at hx
  obtain rfl | rfl := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) s
  · simp only [val_zero, pow_zero, one_mul] at hx
    rw [← orderOf_dvd_iff_pow_eq_one, hh.orderOf_eq] at hx
    simpa [← natCast_eq_zero_iff] using hx
  · rw [val_one'' (by decide), pow_one] at hx
    refine absurd ?_ hneg
    rw [eq_inv_of_mul_eq_one_left hx]
    exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _)

private theorem unitsSemiPrimitiveHom_bijective {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    Function.Bijective (unitsSemiPrimitiveHom hh) := by
  have hn3 : 3 ≤ n := hh.three_le
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n.totient / 2) := ⟨hh.totient_div_two_pos.ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).2
    ⟨unitsSemiPrimitiveHom_injective hh hneg, ?_⟩
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod (n.totient / 2))) =
      2 * (n.totient / 2) := by simp [ZMod.card]
  rw [hcard, card_units_eq_totient, ← hh.orderOf_eq]
  exact hh

/-- Group isomorphism `(ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2))` induced by a
semi-primitive root `h : (ZMod n)ˣ` satisfying `-1 ∉ Subgroup.zpowers h`, sending `-1` to `(1, 0)`
and `h` to `(0, 1)`. -/
noncomputable def IsSemiPrimitiveRoot.unitsEquiv {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    (ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2)) :=
  (MulEquiv.ofBijective _ (unitsSemiPrimitiveHom_bijective hh hneg)).symm

@[simp, grind =]
theorem IsSemiPrimitiveRoot.unitsEquiv_symm_apply {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h)
    (x : ZMod 2 × ZMod (n.totient / 2)) :
    (hh.unitsEquiv hneg).symm (ofAdd x) = (-1) ^ x.1.val * h ^ x.2.val := by
  rw [unitsEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply, unitsSemiPrimitiveHom_apply]

/-- The inverse of `IsSemiPrimitiveRoot.unitsEquiv` sends `(s, k)` (as natural number casts) to
`(-1) ^ s * h ^ k`. -/
theorem IsSemiPrimitiveRoot.unitsEquiv_symm_ofAdd_natCast {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) (s k : ℕ) :
    (hh.unitsEquiv hneg).symm (ofAdd ((s : ZMod 2), (k : ZMod (n.totient / 2)))) =
      (-1) ^ s * h ^ k := by
  rw [unitsEquiv_symm_apply, TauCeti.pow_val_natCast neg_one_sq,
    TauCeti.pow_val_natCast hh.pow_totient_div_two]

@[simp, grind =]
theorem IsSemiPrimitiveRoot.unitsEquiv_neg_one {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    hh.unitsEquiv hneg (-1) = ofAdd (1, 0) := by
  rw [← MulEquiv.eq_symm_apply, unitsEquiv_symm_apply, val_one'' (by decide)]
  simp

@[simp, grind =]
theorem IsSemiPrimitiveRoot.unitsEquiv_self {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    hh.unitsEquiv hneg h = ofAdd (0, 1) := by
  rw [← MulEquiv.eq_symm_apply, ← Nat.cast_zero,
    ← Nat.cast_one (R := ZMod (n.totient / 2)), unitsEquiv_symm_ofAdd_natCast]
  simp

/-- Every unit `u : (ZMod n)ˣ` equals `h ^ i` or `-(h ^ i)` for some `i < n.totient / 2` when `h`
is a semi-primitive root with `-1 ∉ Subgroup.zpowers h`. -/
theorem IsSemiPrimitiveRoot.exists_pow_eq_or_neg_eq {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) (u : (ZMod n)ˣ) :
    ∃ i < n.totient / 2, u = h ^ i ∨ u = -(h ^ i) := by
  have : NeZero (n.totient / 2) := ⟨hh.totient_div_two_pos.ne'⟩
  set x : ZMod 2 × ZMod (n.totient / 2) := (hh.unitsEquiv hneg u).toAdd
  have hu : u = (-1) ^ x.1.val * h ^ x.2.val := by
    simpa [x] using hh.unitsEquiv_symm_apply hneg x
  refine ⟨x.2.val, val_lt x.2, ?_⟩
  obtain hs0 | hs1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x.1
  · left
    simpa [hs0] using hu
  · right
    rw [hs1, val_one'' (by decide), pow_one, neg_one_mul] at hu
    exact hu

/-- Set-level enumeration of `(ZMod n)ˣ` as
`{h ^ i : i < n.totient / 2} ∪ {-(h ^ i) : i < n.totient / 2}` for a semi-primitive root `h` with
`-1 ∉ Subgroup.zpowers h` (requiring no `Fintype` instance). -/
theorem IsSemiPrimitiveRoot.set_univ_eq_pm_pow {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    (Set.univ : Set (ZMod n)ˣ) =
      (fun i ↦ h ^ i) '' Set.Iio (n.totient / 2) ∪
      (fun i ↦ -(h ^ i)) '' Set.Iio (n.totient / 2) := by
  ext u
  simp only [Set.mem_univ, Set.mem_union, Set.mem_image, Set.mem_Iio, true_iff]
  obtain ⟨i, hi, rfl | rfl⟩ := hh.exists_pow_eq_or_neg_eq hneg u
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

/-- Enumeration of `(ZMod n)ˣ` as
`{h ^ i : 0 ≤ i < n.totient / 2} ∪ {-(h ^ i) : 0 ≤ i < n.totient / 2}`
for a semi-primitive root `h` with `-1 ∉ Subgroup.zpowers h`. -/
theorem IsSemiPrimitiveRoot.univ_eq_image_pm_pow {n : ℕ} [Fintype (ZMod n)ˣ] {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hneg : -1 ∉ Subgroup.zpowers h) :
    (Finset.univ : Finset (ZMod n)ˣ) =
      (Finset.range (n.totient / 2)).image (fun i ↦ h ^ i) ∪
      (Finset.range (n.totient / 2)).image (fun i ↦ -(h ^ i)) := by
  ext u
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_range, true_iff]
  obtain ⟨i, hi, rfl | rfl⟩ := hh.exists_pow_eq_or_neg_eq hneg u
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

/-- When `n.totient / 2` is odd, every semi-primitive root `h : (ZMod n)ˣ` automatically satisfies
`-1 ∉ Subgroup.zpowers h`. -/
theorem IsSemiPrimitiveRoot.neg_one_notMem_zpowers_of_odd {n : ℕ} {h : (ZMod n)ˣ}
    (hh : IsSemiPrimitiveRoot h) (hodd : Odd (n.totient / 2)) :
    -1 ∉ Subgroup.zpowers h := by
  intro hmem
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  have h1 : (-1 : (ZMod n)ˣ) ^ (n.totient / 2) = 1 := by
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hh.pow_totient_div_two, one_zpow]
  rw [hodd.neg_one_pow] at h1
  have : Fact (2 < n) := ⟨hh.three_le⟩
  exact neg_one_ne_one (congrArg Units.val h1)

/-! ### 3. Boundary Counterexamples and Composite Witnesses -/

/-- At `n = 8` (`φ(8) = 4`), `-1 : (ZMod 8)ˣ` has order `2 = φ(8) / 2` and is a semi-primitive
root. -/
theorem isSemiPrimitiveRoot_neg_one_eight : IsSemiPrimitiveRoot (-1 : (ZMod 8)ˣ) := by
  rw [isSemiPrimitiveRoot_def, show orderOf (-1 : (ZMod 8)ˣ) = 2 from
    orderOf_eq_prime (by decide) (by decide)]
  decide

/-- For `h = -1 : (ZMod 8)ˣ`, `-1` belongs to `Subgroup.zpowers h`. -/
theorem neg_one_mem_zpowers_neg_one_eight :
    (-1 : (ZMod 8)ˣ) ∈ Subgroup.zpowers (-1 : (ZMod 8)ˣ) :=
  Subgroup.mem_zpowers _

/-- Sharpness of `-1 ∉ Subgroup.zpowers h`: at `n = 8`, `h = -1` is a semi-primitive root whose
signed powers `{± (-1) ^ i : i < 2}` fail to cover `(ZMod 8)ˣ`. -/
theorem image_pm_pow_neg_one_eight_ne_univ :
    (Finset.range (Nat.totient 8 / 2)).image (fun i ↦ (-1 : (ZMod 8)ˣ) ^ i) ∪
      (Finset.range (Nat.totient 8 / 2)).image (fun i ↦ -((-1 : (ZMod 8)ˣ) ^ i)) ≠
      Finset.univ := by
  decide

/-- At `n = 12` (`φ(12) = 4`), `-1 : (ZMod 12)ˣ` is likewise a semi-primitive root that fails to
avoid `-1`. -/
theorem isSemiPrimitiveRoot_neg_one_twelve : IsSemiPrimitiveRoot (-1 : (ZMod 12)ˣ) := by
  rw [isSemiPrimitiveRoot_def, show orderOf (-1 : (ZMod 12)ˣ) = 2 from
    orderOf_eq_prime (by decide) (by decide)]
  decide

/-- Odd half-totient witness (`n = 7`, `φ(7) / 2 = 3`): `2 : (ZMod 7)ˣ` is a semi-primitive root
avoiding `-1`. -/
theorem isSemiPrimitiveRoot_two_seven :
    IsSemiPrimitiveRoot (unitOfCoprime 2 (by decide) : (ZMod 7)ˣ) ∧
      (-1 : (ZMod 7)ˣ) ∉ Subgroup.zpowers (unitOfCoprime 2 (by decide) : (ZMod 7)ˣ) := by
  have hspr : IsSemiPrimitiveRoot (unitOfCoprime 2 (by decide) : (ZMod 7)ˣ) := by
    rw [isSemiPrimitiveRoot_def,
      show orderOf (unitOfCoprime 2 (by decide) : (ZMod 7)ˣ) = 3 from
        orderOf_eq_prime (by decide) (by decide)]
    decide
  exact ⟨hspr, hspr.neg_one_notMem_zpowers_of_odd (by decide)⟩

/-- Composite non-two-power witness (`n = 15`, `φ(15) / 2 = 4` even): `2 : (ZMod 15)ˣ` is a
semi-primitive root avoiding `-1`. -/
theorem isSemiPrimitiveRoot_two_fifteen :
    IsSemiPrimitiveRoot (unitOfCoprime 2 (by decide) : (ZMod 15)ˣ) ∧
      (-1 : (ZMod 15)ˣ) ∉ Subgroup.zpowers (unitOfCoprime 2 (by decide) : (ZMod 15)ˣ) := by
  set u2 : (ZMod 15)ˣ := unitOfCoprime 2 (by decide)
  have hord : orderOf u2 = 4 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm4 hm0 ↦ ?_⟩
    interval_cases m <;> decide
  refine ⟨by rw [isSemiPrimitiveRoot_def, hord]; decide, fun hmem ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hk4 : u2 ^ k = u2 ^ (k % 4).toNat := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 4]
    rw [zpow_add, zpow_mul, show u2 ^ (4 : ℤ) = 1 by decide,
      one_zpow, mul_one, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
  rw [hk4] at hk
  have hlt : (k % 4).toNat < 4 := by
    have h1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    omega
  set r := (k % 4).toNat
  interval_cases r <;> revert hk <;> decide

/-! ### 4. The Lee–Kwon–Shin Theorem -/

private lemma eq_one_or_eq_pow_half_of_mem_zpowers_of_sq_eq_one {G : Type*} [Group G] {z x : G}
    (hd : 0 < orderOf z) (hx : x ∈ Subgroup.zpowers z) (hx2 : x ^ 2 = 1) :
    x = 1 ∨ x = z ^ (orderOf z / 2) := by
  set d := orderOf z
  rw [Subgroup.mem_zpowers_iff] at hx
  obtain ⟨k, rfl⟩ := hx
  set i := (k % (d : ℤ)).toNat
  have hk_nonneg : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
  have hi_lt : i < d := by
    have hlt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k (by omega)
    omega
  have hzk : z ^ k = z ^ i := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k (d : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one,
      ← zpow_natCast, Int.toNat_of_nonneg hk_nonneg]
  have hdvd : d ∣ 2 * i := by
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    rw [pow_mul', ← hzk]
    exact hx2
  obtain ⟨c, hc⟩ := hdvd
  have hc01 : c = 0 ∨ c = 1 := by
    have h2 : d * c < d * 2 := by omega
    have hc_lt : c < 2 := Nat.lt_of_mul_lt_mul_left h2
    omega
  rcases hc01 with rfl | rfl
  · left
    have hi0 : i = 0 := by omega
    rw [hzk, hi0, pow_zero]
  · right
    have hi_half : i = d / 2 := by omega
    rw [hzk, hi_half]

private lemma not_isCyclic_multiplicative_two_prod_of_even {m : ℕ} (hm0 : m ≠ 0) (hmev : Even m) :
    ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod m)) := by
  have : NeZero m := ⟨hm0⟩
  intro hcyc
  rw [IsCyclic.iff_exponent_eq_card] at hcyc
  have hexp : Monoid.exponent (Multiplicative (ZMod 2 × ZMod m)) ∣ m := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
    obtain ⟨⟨s, t⟩, rfl⟩ : ∃ y, ofAdd y = x := ⟨x.toAdd, rfl⟩
    rw [← ofAdd_nsmul, Prod.smul_mk, ← Nat.cast_smul_eq_nsmul (ZMod 2),
      hmev.natCast_zmod_two, zero_smul, ← Nat.cast_smul_eq_nsmul (ZMod m),
      natCast_self, zero_smul]
    rfl
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod m)) = 2 * m := by
    rw [Nat.card_eq_fintype_card]
    simp [ZMod.card]
  rw [hcyc, hcard] at hexp
  have hle : 2 * m ≤ m := Nat.le_of_dvd (by omega) hexp
  omega

private lemma exists_two_odd_primes_dvd_of_not_isCyclic {n : ℕ} (hn3 : 3 ≤ n) (hnot4 : ¬ 4 ∣ n)
    (hncyc : ¬ IsCyclic (ZMod n)ˣ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  have hk_ex : ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ∣ n ∧ (n = k ∨ n = 2 * k) := by
    rcases n.even_or_odd with ⟨c, rfl⟩ | hodd
    · have hcodd : Odd c := by
        rw [← Nat.not_even_iff_odd]
        rintro ⟨d, rfl⟩
        exact hnot4 ⟨d, by omega⟩
      have hc3 : 3 ≤ c := by
        obtain ⟨t, rfl⟩ := hcodd
        omega
      exact ⟨c, hcodd, hc3, ⟨2, by ring⟩, Or.inr (by ring)⟩
    · exact ⟨n, hodd, hn3, dvd_rfl, Or.inl rfl⟩
  obtain ⟨k, hk_odd, hk3, hkn, hnk⟩ := hk_ex
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hp_odd : Odd p := hk_odd.of_dvd_nat hpk
  set a := k.factorization p
  have ha1 : 1 ≤ a := hp.factorization_pos_of_dvd (by omega) hpk
  have hpa_dvd : p ^ a ∣ k := Nat.ordProj_dvd k p
  have hquot_ne_one : k / p ^ a ≠ 1 := by
    intro hq1
    have hk_eq : k = p ^ a := by
      have hmul := Nat.div_mul_cancel hpa_dvd
      rw [hq1, one_mul] at hmul
      exact hmul.symm
    apply hncyc
    rw [isCyclic_units_iff]
    right; right; right; right
    refine ⟨p, a, hp, hp_odd, ha1, ?_⟩
    rcases hnk with rfl | rfl
    · exact Or.inl hk_eq
    · exact Or.inr (by rw [hk_eq])
  obtain ⟨q, hq, hq_div⟩ := Nat.exists_prime_and_dvd hquot_ne_one
  have hqk : q ∣ k := dvd_trans hq_div (Nat.div_dvd_of_dvd hpa_dvd)
  have hq_odd : Odd q := hk_odd.of_dvd_nat hqk
  have hpq_ne : p ≠ q := by
    rintro rfl
    have hcop : p.Coprime (k / p ^ a) := Nat.coprime_ordCompl hp (by omega)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_div)
  exact ⟨p, q, hp, hq, hp_odd, hq_odd, hpq_ne, dvd_trans hpk hkn, dvd_trans hqk hkn⟩

private lemma not_exists_sq_eq_neg_one_of_mulEquiv {n m : ℕ} (hn3 : 3 ≤ n) (hm0 : m ≠ 0)
    (hmev : Even m) (ψ : (ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod m))
    (u : (ZMod n)ˣ) (hu2 : u ^ 2 = -1) : False := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨hm0⟩
  have hnot4 : ¬ 4 ∣ n := by
    intro h4
    have hv : (unitsMap h4 u) ^ 2 = -1 := by
      rw [← map_pow, hu2, unitsMap_def, Units.map_neg_one]
    exact (by decide : ∀ v : (ZMod 4)ˣ, v ^ 2 ≠ -1) (unitsMap h4 u) hv
  have hncyc : ¬ IsCyclic (ZMod n)ˣ := by
    rw [ψ.isCyclic]
    exact not_isCyclic_multiplicative_two_prod_of_even hm0 hmev
  obtain ⟨p, q, hp, hq, hp_odd, hq_odd, hpq_ne, hpn, hqn⟩ :=
    exists_two_odd_primes_dvd_of_not_isCyclic hn3 hnot4 hncyc
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq_ne
  have hpq_dvd : p * q ∣ n := hpq.mul_dvd_of_dvd_of_dvd hpn hqn
  let crtEquiv : (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
    (Units.mapEquiv (chineseRemainder hpq).toMulEquiv).trans MulEquiv.prodUnits
  let f : (ZMod n)ˣ →* (ZMod p)ˣ × (ZMod q)ˣ :=
    crtEquiv.toMonoidHom.comp (unitsMap hpq_dvd)
  have hf_surj : Function.Surjective f :=
    crtEquiv.surjective.comp (unitsMap_surjective hpq_dvd)
  set g : (ZMod n)ˣ := ψ.symm (ofAdd ((0 : ZMod 2), (1 : ZMod m)))
  have hsq_mem (w : (ZMod n)ˣ) : w ^ 2 ∈ Subgroup.zpowers (g ^ 2) := by
    set s := (ψ w).toAdd.1
    set t := (ψ w).toAdd.2
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(t.val : ℤ), ?_⟩
    apply ψ.injective
    rw [zpow_natCast, map_pow, map_pow, MulEquiv.apply_symm_apply, map_pow ψ w]
    have hψw : ψ w = ofAdd (s, t) := rfl
    rw [hψw, sq, sq, ← ofAdd_add, ← ofAdd_add, Prod.mk_add_mk, Prod.mk_add_mk,
      ZModModule.add_self s, zero_add, ← ofAdd_nsmul, Prod.smul_mk, smul_zero]
    congr 2
    rw [nsmul_eq_mul, natCast_zmod_val, mul_add, mul_one]
  have hfu2 : (f u).1 ^ 2 = -1 ∧ (f u).2 ^ 2 = -1 := by
    have h1 : f (u ^ 2) = (-1, -1) := by
      rw [hu2]
      change crtEquiv (unitsMap hpq_dvd (-1)) = (-1, -1)
      rw [unitsMap_def, Units.map_neg_one]
      apply Prod.ext
      · apply Units.ext
        change (chineseRemainder hpq (-1 : ZMod (p * q))).1 = -1
        rw [map_neg, map_one]; rfl
      · apply Units.ext
        change (chineseRemainder hpq (-1 : ZMod (p * q))).2 = -1
        rw [map_neg, map_one]; rfl
    rw [map_pow] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  obtain ⟨w₁, hw₁⟩ := hf_surj ((f u).1, 1)
  obtain ⟨w₂, hw₂⟩ := hf_surj (1, (f u).2)
  set z : (ZMod p)ˣ × (ZMod q)ˣ := f (g ^ 2)
  have hz_pos : 0 < orderOf z := orderOf_pos z
  have hx₁_mem : ((-1 : (ZMod p)ˣ), (1 : (ZMod q)ˣ)) ∈ Subgroup.zpowers z := by
    have hw₁_sq := hsq_mem w₁
    rw [Subgroup.mem_zpowers_iff] at hw₁_sq ⊢
    obtain ⟨k, hk⟩ := hw₁_sq
    refine ⟨k, ?_⟩
    have hfk := congrArg f hk
    rw [map_zpow, map_pow f w₁, hw₁] at hfk
    exact hfk.trans (by ext <;> simp [hfu2.1])
  have hx₂_mem : ((1 : (ZMod p)ˣ), (-1 : (ZMod q)ˣ)) ∈ Subgroup.zpowers z := by
    have hw₂_sq := hsq_mem w₂
    rw [Subgroup.mem_zpowers_iff] at hw₂_sq ⊢
    obtain ⟨k, hk⟩ := hw₂_sq
    refine ⟨k, ?_⟩
    have hfk := congrArg f hk
    rw [map_zpow, map_pow f w₂, hw₂] at hfk
    exact hfk.trans (by ext <;> simp [hfu2.2])
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (hp_odd.ne_two_of_dvd_nat dvd_rfl).symm
  have hq_gt2 : 2 < q := lt_of_le_of_ne hq.two_le (hq_odd.ne_two_of_dvd_nat dvd_rfl).symm
  have hp_neg_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    have : Fact (2 < p) := ⟨hp_gt2⟩
    intro heq
    exact neg_one_ne_one (congrArg Units.val heq)
  have hq_neg_ne : (-1 : (ZMod q)ˣ) ≠ 1 := by
    have : Fact (2 < q) := ⟨hq_gt2⟩
    intro heq
    exact neg_one_ne_one (congrArg Units.val heq)
  have hx₁_eq := (eq_one_or_eq_pow_half_of_mem_zpowers_of_sq_eq_one hz_pos hx₁_mem
    (by ext <;> simp)).resolve_left (fun h ↦ hp_neg_ne (congrArg Prod.fst h))
  have hx₂_eq := (eq_one_or_eq_pow_half_of_mem_zpowers_of_sq_eq_one hz_pos hx₂_mem
    (by ext <;> simp)).resolve_left (fun h ↦ hq_neg_ne (congrArg Prod.snd h))
  exact hp_neg_ne (congrArg Prod.fst (hx₁_eq.trans hx₂_eq.symm))

private lemma orderOf_ofAdd_prod_one {m : ℕ} (hm0 : m ≠ 0) (s : ZMod 2)
    (hsm : m • s = 0) :
    orderOf (ofAdd (s, (1 : ZMod m))) = m := by
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero hm0)]
  refine ⟨?_, fun l hlm hl0 ↦ ?_⟩
  · rw [← ofAdd_nsmul, Prod.smul_mk, hsm, ← Nat.cast_smul_eq_nsmul (ZMod m),
      natCast_self, zero_smul]
    rfl
  · intro hl
    rw [← ofAdd_nsmul, Prod.smul_mk, ofAdd_eq_one, Prod.mk_eq_zero] at hl
    have hl2 := hl.2
    rw [nsmul_eq_mul, mul_one, natCast_eq_zero_iff] at hl2
    exact Nat.not_dvd_of_pos_of_lt hl0 hlm hl2

/-- **Lee–Kwon–Shin existence theorem**: if `(ZMod n)ˣ` is isomorphic to
`Multiplicative (ZMod 2 × ZMod (n.totient / 2))`, then `(ZMod n)ˣ` contains a semi-primitive root
`h` satisfying `-1 ∉ Subgroup.zpowers h`. -/
theorem exists_isSemiPrimitiveRoot_and_notMem_zpowers_of_mulEquiv {n : ℕ}
    (hiso : Nonempty ((ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2)))) :
    ∃ h : (ZMod n)ˣ, IsSemiPrimitiveRoot h ∧ -1 ∉ Subgroup.zpowers h := by
  obtain ⟨ψ⟩ := hiso
  set m := n.totient / 2
  have hfin_prod : Finite (ZMod 2 × ZMod m) :=
    Finite.of_equiv (ZMod n)ˣ (ψ.toEquiv.trans Multiplicative.toAdd)
  have hfin_m : Finite (ZMod m) :=
    Finite.of_injective (fun x : ZMod m ↦ ((0 : ZMod 2), x)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hm0 : m ≠ 0 := fun hm ↦ by
    rw [hm] at hfin_m
    exact not_finite (ZMod 0)
  have htot2 : 2 ≤ n.totient := by omega
  have hn3 : 3 ≤ n := by
    by_contra hlt
    push Not at hlt
    interval_cases n <;> simp_all
  have h2m : 2 * m = n.totient := by
    obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < n)
    omega
  have : NeZero m := ⟨hm0⟩
  have hneg_ne_one : (-1 : (ZMod n)ˣ) ≠ 1 := by
    have : Fact (2 < n) := ⟨hn3⟩
    intro heq
    exact neg_one_ne_one (congrArg Units.val heq)
  set a : ZMod 2 := (ψ (-1)).toAdd.1
  set b : ZMod m := (ψ (-1)).toAdd.2
  have hψ_neg : ψ (-1) = ofAdd (a, b) := rfl
  have hab_ne : (a, b) ≠ (0, 0) := by
    intro h0
    apply hneg_ne_one
    apply ψ.injective
    rw [hψ_neg, h0, map_one]
    rfl
  have hb_add : b + b = 0 := by
    have hsq : ψ ((-1 : (ZMod n)ˣ) ^ 2) = 1 := by simp
    rw [sq, map_mul, hψ_neg, ← ofAdd_add, Prod.mk_add_mk, ofAdd_eq_one, Prod.mk_eq_zero] at hsq
    exact hsq.2
  by_cases ha : a ≠ 0
  · set h : (ZMod n)ˣ := ψ.symm (ofAdd ((0 : ZMod 2), (1 : ZMod m)))
    have hord : orderOf h = m := by
      rw [MulEquiv.orderOf_eq]
      exact orderOf_ofAdd_prod_one hm0 0 (smul_zero m)
    refine ⟨h, by rw [isSemiPrimitiveRoot_def, hord, h2m], fun hmem ↦ ?_⟩
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hfk := congrArg ψ hk
    rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, Prod.smul_mk, zsmul_zero,
      hψ_neg] at hfk
    exact ha (Prod.mk.inj (toAdd.injective hfk)).1.symm
  · push Not at ha
    have hb0 : b ≠ 0 := fun hb ↦ hab_ne (Prod.ext ha hb)
    have h2bval : 2 * b.val = m :=
      ((neg_eq_self_iff b).mp (neg_eq_iff_add_eq_zero.mpr hb_add)).resolve_left hb0
    have hmev : Even m := ⟨b.val, by omega⟩
    have hb_eq : ((m / 2 : ℕ) : ZMod m) = b := by
      have hbval : m / 2 = b.val := by omega
      rw [hbval, natCast_zmod_val]
    by_cases h4m : 4 ∣ m
    · set r := m / 4
      have hb_2r : (r : ZMod m) + (r : ZMod m) = b := by
        rw [← hb_eq, ← Nat.cast_add]
        congr 1
        omega
      set u : (ZMod n)ˣ := ψ.symm (ofAdd ((0 : ZMod 2), (r : ZMod m)))
      have hu2 : u ^ 2 = -1 := by
        apply ψ.injective
        rw [sq, map_mul, MulEquiv.apply_symm_apply, ← ofAdd_add, Prod.mk_add_mk, zero_add,
          hb_2r, hψ_neg, ha]
      exact (not_exists_sq_eq_neg_one_of_mulEquiv hn3 hm0 hmev ψ u hu2).elim
    · set h : (ZMod n)ˣ := ψ.symm (ofAdd ((1 : ZMod 2), (1 : ZMod m)))
      have hord : orderOf h = m := by
        rw [MulEquiv.orderOf_eq]
        refine orderOf_ofAdd_prod_one hm0 1 ?_
        rw [← Nat.cast_smul_eq_nsmul (ZMod 2), hmev.natCast_zmod_two, zero_smul]
      refine ⟨h, by rw [isSemiPrimitiveRoot_def, hord, h2m], fun hmem ↦ ?_⟩
      rw [Subgroup.mem_zpowers_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      have hfk := congrArg ψ hk
      rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, Prod.smul_mk, hψ_neg, ha] at hfk
      have hprod := Prod.mk.inj (toAdd.injective hfk)
      have hk_ev : Even k := by
        rw [← intCast_eq_zero_iff_even]
        simpa [zsmul_eq_mul] using hprod.1
      have hk_sub : (m : ℤ) ∣ k - (m / 2 : ℕ) := by
        rw [← intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hb_eq, sub_eq_zero]
        simpa [zsmul_eq_mul] using hprod.2
      obtain ⟨c, hc⟩ := hk_ev
      obtain ⟨d, hd⟩ := hk_sub
      obtain ⟨t, ht⟩ := hmev
      set td : ℤ := (t : ℤ) * d
      have hmd : (m : ℤ) * d = 2 * td := by
        rw [ht]
        push_cast
        ring
      have h4m_int : (4 : ℤ) ∣ (m : ℤ) := ⟨c - td, by omega⟩
      exact h4m (Int.ofNat_dvd.mp h4m_int)

/-- **Lee–Kwon–Shin decomposition theorem (set form)**: if `(ZMod n)ˣ` is isomorphic to
`Multiplicative (ZMod 2 × ZMod (n.totient / 2))`, then there exists a semi-primitive root
`h : (ZMod n)ˣ` with `-1 ∉ Subgroup.zpowers h` such that `Set.univ : Set (ZMod n)ˣ` equals
`{h ^ i : i < n.totient / 2} ∪ {-(h ^ i) : i < n.totient / 2}`. -/
theorem exists_isSemiPrimitiveRoot_set_univ_of_mulEquiv {n : ℕ}
    (hiso : Nonempty ((ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2)))) :
    ∃ h : (ZMod n)ˣ, IsSemiPrimitiveRoot h ∧ -1 ∉ Subgroup.zpowers h ∧
      (Set.univ : Set (ZMod n)ˣ) =
        (fun i ↦ h ^ i) '' Set.Iio (n.totient / 2) ∪
        (fun i ↦ -(h ^ i)) '' Set.Iio (n.totient / 2) := by
  obtain ⟨h, hh, hneg⟩ := exists_isSemiPrimitiveRoot_and_notMem_zpowers_of_mulEquiv hiso
  exact ⟨h, hh, hneg, hh.set_univ_eq_pm_pow hneg⟩

/-- **Lee–Kwon–Shin decomposition theorem**: if `(ZMod n)ˣ` is isomorphic to
`Multiplicative (ZMod 2 × ZMod (n.totient / 2))`, then there exists a semi-primitive root
`h : (ZMod n)ˣ` with `-1 ∉ Subgroup.zpowers h` such that `(ZMod n)ˣ` equals the union of
`{h ^ i : i < n.totient / 2}` and `{-(h ^ i) : i < n.totient / 2}`. -/
theorem exists_isSemiPrimitiveRoot_of_mulEquiv {n : ℕ} [Fintype (ZMod n)ˣ]
    (hiso : Nonempty ((ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2)))) :
    ∃ h : (ZMod n)ˣ, IsSemiPrimitiveRoot h ∧ -1 ∉ Subgroup.zpowers h ∧
      (Finset.univ : Finset (ZMod n)ˣ) =
        (Finset.range (n.totient / 2)).image (fun i ↦ h ^ i) ∪
        (Finset.range (n.totient / 2)).image (fun i ↦ -(h ^ i)) := by
  obtain ⟨h, hh, hneg⟩ := exists_isSemiPrimitiveRoot_and_notMem_zpowers_of_mulEquiv hiso
  exact ⟨h, hh, hneg, hh.univ_eq_image_pm_pow hneg⟩

end PaperLib.ZMod
