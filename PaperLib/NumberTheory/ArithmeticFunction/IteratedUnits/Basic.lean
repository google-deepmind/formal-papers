module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Pow

/-!
# Primitive Root Units, Discrete Logarithms, and Second Units Modulo `n`

Let `n : ℕ` be a positive modulus (`[NeZero n]`). A unit `g : (ZMod n)ˣ` is a *primitive root unit*
(`PaperLib.ZMod.IsPrimitiveRootUnit n g`) when it generates the full unit group,
`Subgroup.zpowers g = ⊤`, equivalently when its multiplicative order equals Euler's totient
`n.totient` (`PaperLib.ZMod.isPrimitiveRootUnit_iff_orderOf_eq`).

Fixing a primitive root unit `g₁ : (ZMod n)ˣ` induces a canonical group isomorphism
`PaperLib.ZMod.unitsMulEquivOfGenerator hg₁ : Multiplicative (ZMod n.totient) ≃* (ZMod n)ˣ`
sending `Multiplicative.ofAdd 1` to `g₁`, and a discrete logarithm map
`PaperLib.ZMod.unitDlog hg₁ : (ZMod n)ˣ → ZMod n.totient` satisfying `g₁ ^ (unitDlog hg₁ a).val = a`
and `g₁ ^ (ZMod.cast (unitDlog hg₁ a) : ℤ) = a`. A unit `a : (ZMod n)ˣ` is itself a primitive
root unit if and only if `unitDlog hg₁ a` is a unit in `ZMod n.totient`
(`PaperLib.ZMod.isUnit_unitDlog_iff`), yielding
`PaperLib.ZMod.dlogUnit hg₁ ha : (ZMod n.totient)ˣ`.

Transporting the multiplication of `ZMod n.totient` back to `(ZMod n)ˣ` via `unitDlog hg₁` defines
the *second multiplication* `PaperLib.ZMod.secondMul hg₁ x y = x ^ (unitDlog hg₁ y).val`, for which
`unitDlog hg₁ (secondMul hg₁ x y) = unitDlog hg₁ x * unitDlog hg₁ y`. Restricting to primitive
root units gives the type of *second units* `PaperLib.ZMod.SecondUnits hg₁`, equipped with a
`CommGroup` structure (with identity `g₁` and multiplication `secondMul hg₁`), a canonical group
isomorphism `PaperLib.ZMod.secondUnitsMulEquiv hg₁ : SecondUnits hg₁ ≃* (ZMod n.totient)ˣ`,
cardinality `n.totient.totient`, and the cyclicity equivalence
`IsCyclic (SecondUnits hg₁) ↔ IsCyclic (ZMod n.totient)ˣ`.

## Main definitions

* `PaperLib.ZMod.IsPrimitiveRootUnit`: predicate characterizing primitive root units modulo `n`.
* `PaperLib.ZMod.unitsMulEquivOfGenerator`: canonical group isomorphism
  `Multiplicative (ZMod n.totient) ≃* (ZMod n)ˣ`.
* `PaperLib.ZMod.unitDlog`, `PaperLib.ZMod.dlogUnit`: discrete logarithm maps into
  `ZMod n.totient` and `(ZMod n.totient)ˣ`.
* `PaperLib.ZMod.secondMul`: transported second multiplication on `(ZMod n)ˣ`.
* `PaperLib.ZMod.SecondUnits`, `PaperLib.ZMod.secondUnitsEquiv`,
  `PaperLib.ZMod.secondUnitsMulEquiv`: the commutative group of second units modulo `n`.

## Main results

* `PaperLib.ZMod.isPrimitiveRootUnit_iff_orderOf_eq`,
  `PaperLib.ZMod.isCyclic_units_iff_exists_isPrimitiveRootUnit`,
  `PaperLib.ZMod.isPrimitiveRootUnit_zpow_iff`, `PaperLib.ZMod.isPrimitiveRootUnit_pow_iff`.
* `PaperLib.ZMod.pow_val_unitDlog`, `PaperLib.ZMod.zpow_unitDlog`,
  `PaperLib.ZMod.unitDlog_mul`, `PaperLib.ZMod.unitDlog_bijective`,
  `PaperLib.ZMod.isUnit_unitDlog_iff`, `PaperLib.ZMod.unitDlog_mul_unitDlog`.
* `PaperLib.ZMod.dlogUnit_mul_dlogUnit`, `PaperLib.ZMod.inv_dlogUnit`.
* `PaperLib.ZMod.unitDlog_secondMul`, `PaperLib.ZMod.secondMul_comm`,
  `PaperLib.ZMod.secondMul_assoc`, `PaperLib.ZMod.isPrimitiveRootUnit_secondMul_iff`.
* `PaperLib.ZMod.secondUnits_one_val`, `PaperLib.ZMod.secondUnits_mul_val`,
  `PaperLib.ZMod.mem_secondUnits_iff_exists_coprime`, `PaperLib.ZMod.card_secondUnits`,
  `PaperLib.ZMod.isCyclic_secondUnits_iff`.

## References

* C. F. Gauss, *Disquisitiones Arithmeticae*, Arts. 52–89.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 4.
* Jana Hamza, Mohammad EL Hindi, Seifeddine Kadri, Therrar Kadri, Yahya Awad, *Extending the
  ElGamal Cryptosystem to the Third Group of Units of $\Z_{n}$*, arXiv:2504.15202 (2025) (source
  licensed under CC0 1.0).
-/

public section

open ZMod

namespace PaperLib.ZMod

/-! ### 1. Primitive Root Units Modulo `n` -/

/-- A unit `g : (ZMod n)ˣ` is a *primitive root unit* if the cyclic subgroup it generates is
the entire group `(ZMod n)ˣ`. -/
def IsPrimitiveRootUnit (n : ℕ) (g : (ZMod n)ˣ) : Prop :=
  Subgroup.zpowers g = ⊤

/-- Unfolding characterization of `PaperLib.ZMod.IsPrimitiveRootUnit`. -/
theorem isPrimitiveRootUnit_def (n : ℕ) (g : (ZMod n)ˣ) :
    IsPrimitiveRootUnit n g ↔ Subgroup.zpowers g = ⊤ :=
  Iff.rfl

/-- A unit `g : (ZMod n)ˣ` is a primitive root unit if and only if every unit of `ZMod n` lies
in `Subgroup.zpowers g`. -/
theorem isPrimitiveRootUnit_iff_forall_mem_zpowers (n : ℕ) (g : (ZMod n)ˣ) :
    IsPrimitiveRootUnit n g ↔ ∀ x : (ZMod n)ˣ, x ∈ Subgroup.zpowers g :=
  Subgroup.eq_top_iff' (Subgroup.zpowers g)

/-- For a nonzero modulus `n`, a unit `g : (ZMod n)ˣ` is a primitive root unit if and only if
its multiplicative order equals `n.totient`. -/
theorem isPrimitiveRootUnit_iff_orderOf_eq {n : ℕ} [NeZero n] (g : (ZMod n)ˣ) :
    IsPrimitiveRootUnit n g ↔ orderOf g = n.totient := by
  refine ⟨fun hg => ?_, fun h => zpowers_eq_top_of_orderOf_eq_totient h⟩
  rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card, card_units_eq_totient]

/-- The multiplicative order of a primitive root unit `g : (ZMod n)ˣ` equals `n.totient`. -/
theorem IsPrimitiveRootUnit.orderOf_eq {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) : orderOf g = n.totient :=
  (isPrimitiveRootUnit_iff_orderOf_eq g).mp hg

/-- Raising a primitive root unit `g : (ZMod n)ˣ` to the power `n.totient` gives `1`. -/
theorem IsPrimitiveRootUnit.pow_totient_eq_one {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) : g ^ n.totient = 1 := by
  rw [← hg.orderOf_eq, pow_orderOf_eq_one]

/-- The unit group `(ZMod n)ˣ` is cyclic if and only if there exists a primitive root unit
modulo `n`. -/
theorem isCyclic_units_iff_exists_isPrimitiveRootUnit (n : ℕ) :
    IsCyclic (ZMod n)ˣ ↔ ∃ g : (ZMod n)ˣ, IsPrimitiveRootUnit n g :=
  isCyclic_iff_exists_zpowers_eq_top

/-- An integer power `g ^ k` of a primitive root unit `g : (ZMod n)ˣ` is a primitive root unit
if and only if `k` is coprime to `(n.totient : ℤ)`. -/
theorem isPrimitiveRootUnit_zpow_iff {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (k : ℤ) :
    IsPrimitiveRootUnit n (g ^ k) ↔ IsCoprime k (n.totient : ℤ) := by
  have hmem : Subgroup.zpowers (g ^ k) = ⊤ ↔ g ∈ Subgroup.zpowers (g ^ k) :=
    ⟨fun h => h ▸ Subgroup.mem_top g,
      fun h => top_le_iff.mp (hg.symm.trans_le (Subgroup.zpowers_le_of_mem h))⟩
  rw [isPrimitiveRootUnit_def, hmem, mem_zpowers_zpow_iff, hg.orderOf_eq,
    ← Int.isCoprime_iff_gcd_eq_one]

/-- A natural power `g ^ k` of a primitive root unit `g : (ZMod n)ˣ` is a primitive root unit
if and only if `k` is coprime to `n.totient`. -/
theorem isPrimitiveRootUnit_pow_iff {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (k : ℕ) :
    IsPrimitiveRootUnit n (g ^ k) ↔ Nat.Coprime k n.totient := by
  have hmem : Subgroup.zpowers (g ^ k) = ⊤ ↔ g ∈ Subgroup.zpowers (g ^ k) :=
    ⟨fun h => h ▸ Subgroup.mem_top g,
      fun h => top_le_iff.mp (hg.symm.trans_le (Subgroup.zpowers_le_of_mem h))⟩
  rw [isPrimitiveRootUnit_def, hmem, mem_zpowers_pow_iff, hg.orderOf_eq]

/-- The inverse of a primitive root unit is a primitive root unit. -/
theorem IsPrimitiveRootUnit.inv {n : ℕ} {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g) :
    IsPrimitiveRootUnit n g⁻¹ := by
  simpa [isPrimitiveRootUnit_def] using hg

/-- A unit's inverse is a primitive root unit if and only if the unit itself is one. -/
theorem isPrimitiveRootUnit_inv_iff (n : ℕ) (g : (ZMod n)ˣ) :
    IsPrimitiveRootUnit n g⁻¹ ↔ IsPrimitiveRootUnit n g := by
  simp [isPrimitiveRootUnit_def]

/-- Reduction modulo a divisor `m ∣ n` preserves primitive root units. -/
theorem IsPrimitiveRootUnit.unitsMap {m n : ℕ} [NeZero n] (hmn : m ∣ n) {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) : IsPrimitiveRootUnit m (ZMod.unitsMap hmn g) := by
  rw [isPrimitiveRootUnit_def, ← MonoidHom.map_zpowers, hg, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top]
  exact ZMod.unitsMap_surjective hmn

/-! ### 2. Multiplicative Equivalence from a Primitive Root Unit -/

/-- The canonical group isomorphism `Multiplicative (ZMod n.totient) ≃* (ZMod n)ˣ` induced by
a primitive root unit `g : (ZMod n)ˣ`, mapping `Multiplicative.ofAdd 1` to `g`. -/
noncomputable def unitsMulEquivOfGenerator {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) :
    Multiplicative (ZMod n.totient) ≃* (ZMod n)ˣ :=
  zmodMulEquivOfGenerator ((isPrimitiveRootUnit_iff_forall_mem_zpowers n g).mp hg)
    (by rw [Nat.card_eq_fintype_card, card_units_eq_totient])

/-- Applying `PaperLib.ZMod.unitsMulEquivOfGenerator hg` to `Multiplicative.ofAdd (i : ZMod
n.totient)` for `i : ℤ` yields `g ^ i`. -/
@[simp]
theorem unitsMulEquivOfGenerator_apply_ofAdd_intCast {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (i : ℤ) :
    unitsMulEquivOfGenerator hg (Multiplicative.ofAdd (i : ZMod n.totient)) = g ^ i :=
  zmodMulEquivOfGenerator_apply_ofAdd_intCast _ _ i

/-- Applying `PaperLib.ZMod.unitsMulEquivOfGenerator hg` to `Multiplicative.ofAdd (i : ZMod
n.totient)` for `i : ℕ` yields `g ^ i`. -/
@[simp]
theorem unitsMulEquivOfGenerator_apply_ofAdd_natCast {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (i : ℕ) :
    unitsMulEquivOfGenerator hg (Multiplicative.ofAdd (i : ZMod n.totient)) = g ^ i := by
  rw [← zpow_natCast, ← Int.cast_natCast, unitsMulEquivOfGenerator_apply_ofAdd_intCast]

/-- Applying `PaperLib.ZMod.unitsMulEquivOfGenerator hg` to `Multiplicative.ofAdd 1` yields `g`. -/
@[simp]
theorem unitsMulEquivOfGenerator_apply_ofAdd_one {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) :
    unitsMulEquivOfGenerator hg (Multiplicative.ofAdd 1) = g :=
  zmodMulEquivOfGenerator_apply_ofAdd_one _ _

/-- Applying `(PaperLib.ZMod.unitsMulEquivOfGenerator hg).symm` to `g ^ i` (`i : ℤ`) yields
`Multiplicative.ofAdd (i : ZMod n.totient)`. -/
@[simp]
theorem unitsMulEquivOfGenerator_symm_apply_zpow {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (i : ℤ) :
    (unitsMulEquivOfGenerator hg).symm (g ^ i) = Multiplicative.ofAdd (i : ZMod n.totient) :=
  zmodMulEquivOfGenerator_symm_apply_zpow _ _ i

/-- Applying `(PaperLib.ZMod.unitsMulEquivOfGenerator hg).symm` to `g ^ i` (`i : ℕ`) yields
`Multiplicative.ofAdd (i : ZMod n.totient)`. -/
@[simp]
theorem unitsMulEquivOfGenerator_symm_apply_pow {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (i : ℕ) :
    (unitsMulEquivOfGenerator hg).symm (g ^ i) = Multiplicative.ofAdd (i : ZMod n.totient) := by
  rw [← zpow_natCast, unitsMulEquivOfGenerator_symm_apply_zpow, Int.cast_natCast]

/-- Applying `(PaperLib.ZMod.unitsMulEquivOfGenerator hg).symm` to `g` yields `Multiplicative.ofAdd
1`. -/
@[simp]
theorem unitsMulEquivOfGenerator_symm_apply_generator {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) :
    (unitsMulEquivOfGenerator hg).symm g = Multiplicative.ofAdd 1 :=
  zmodMulEquivOfGenerator_symm_apply_generator _ _

/-! ### 3. Discrete Logarithm on `(ZMod n)ˣ` -/

/-- The discrete logarithm of `a : (ZMod n)ˣ` with respect to a primitive root unit
`g : (ZMod n)ˣ`, valued in `ZMod n.totient`. -/
noncomputable def unitDlog {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) : ZMod n.totient :=
  ((unitsMulEquivOfGenerator hg).symm a).toAdd

/-- Unfolding identity for `PaperLib.ZMod.unitDlog`. -/
theorem unitDlog_def {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) :
    unitDlog hg a = ((unitsMulEquivOfGenerator hg).symm a).toAdd :=
  by rfl

/-- Applying `Multiplicative.ofAdd` to `PaperLib.ZMod.unitDlog hg a` recovers
`(PaperLib.ZMod.unitsMulEquivOfGenerator hg).symm a`. -/
@[simp]
theorem ofAdd_unitDlog {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) :
    Multiplicative.ofAdd (unitDlog hg a) = (unitsMulEquivOfGenerator hg).symm a :=
  by rfl

/-- Raising the generator `g` to `(unitDlog hg a).val` recovers `a`. -/
@[simp]
theorem pow_val_unitDlog {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) :
    g ^ (unitDlog hg a).val = a := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  calc
    g ^ (unitDlog hg a).val
      = unitsMulEquivOfGenerator hg
          (Multiplicative.ofAdd ((unitDlog hg a).val : ZMod n.totient)) :=
          (unitsMulEquivOfGenerator_apply_ofAdd_natCast hg _).symm
    _ = unitsMulEquivOfGenerator hg (Multiplicative.ofAdd (unitDlog hg a)) := by
          rw [ZMod.natCast_zmod_val]
    _ = a := (unitsMulEquivOfGenerator hg).apply_symm_apply a

/-- Raising the generator `g` to the integer cast `(ZMod.cast (unitDlog hg a) : ℤ)` recovers
`a`. -/
@[simp]
theorem zpow_unitDlog {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) :
    g ^ (ZMod.cast (unitDlog hg a) : ℤ) = a := by
  calc
    g ^ (ZMod.cast (unitDlog hg a) : ℤ)
      = unitsMulEquivOfGenerator hg
          (Multiplicative.ofAdd ((ZMod.cast (unitDlog hg a) : ℤ) : ZMod n.totient)) :=
          (unitsMulEquivOfGenerator_apply_ofAdd_intCast hg _).symm
    _ = unitsMulEquivOfGenerator hg (Multiplicative.ofAdd (unitDlog hg a)) := by
          rw [ZMod.intCast_zmod_cast]
    _ = a := (unitsMulEquivOfGenerator hg).apply_symm_apply a

/-- Raising `g` to `((unitDlog hg a).val : ℤ)` recovers `a`. -/
theorem zpow_val_unitDlog {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) :
    g ^ ((unitDlog hg a).val : ℤ) = a := by
  simp

/-- The discrete logarithm sends multiplication in `(ZMod n)ˣ` to addition in `ZMod n.totient`. -/
@[simp]
theorem unitDlog_mul {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a b : (ZMod n)ˣ) :
    unitDlog hg (a * b) = unitDlog hg a + unitDlog hg b := by
  simp [unitDlog_def]

/-- The discrete logarithm of `1 : (ZMod n)ˣ` is `0`. -/
@[simp]
theorem unitDlog_one {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g) :
    unitDlog hg 1 = 0 := by
  simp [unitDlog_def]

/-- The discrete logarithm sends inversion in `(ZMod n)ˣ` to negation in `ZMod n.totient`. -/
@[simp]
theorem unitDlog_inv {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) :
    unitDlog hg a⁻¹ = -unitDlog hg a := by
  simp [unitDlog_def]

/-- The discrete logarithm sends division in `(ZMod n)ˣ` to subtraction in `ZMod n.totient`. -/
@[simp]
theorem unitDlog_div {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a b : (ZMod n)ˣ) :
    unitDlog hg (a / b) = unitDlog hg a - unitDlog hg b := by
  simp [unitDlog_def]

/-- Discrete logarithm of a natural power: `unitDlog hg (a ^ k) = k * unitDlog hg a`. -/
@[simp]
theorem unitDlog_pow {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) (k : ℕ) :
    unitDlog hg (a ^ k) = k * unitDlog hg a := by
  simp [unitDlog_def, nsmul_eq_mul]

/-- Discrete logarithm of an integer power: `unitDlog hg (a ^ k) = k * unitDlog hg a`. -/
@[simp]
theorem unitDlog_zpow {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) (k : ℤ) :
    unitDlog hg (a ^ k) = k * unitDlog hg a := by
  simp [unitDlog_def, zsmul_eq_mul]

/-- The discrete logarithm of the chosen generator `g` is `1`. -/
@[simp]
theorem unitDlog_generator {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g) :
    unitDlog hg g = 1 := by
  simp [unitDlog_def]

/-- The discrete logarithm of `g ^ k` (`k : ℕ`) with respect to `g` is `(k : ZMod n.totient)`. -/
theorem unitDlog_pow_generator {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (k : ℕ) :
    unitDlog hg (g ^ k) = k := by
  simp

/-- The discrete logarithm of `g ^ k` (`k : ℤ`) with respect to `g` is `(k : ZMod n.totient)`. -/
theorem unitDlog_zpow_generator {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (k : ℤ) :
    unitDlog hg (g ^ k) = k := by
  simp

/-- The discrete logarithm `PaperLib.ZMod.unitDlog hg : (ZMod n)ˣ → ZMod n.totient` is bijective. -/
theorem unitDlog_bijective {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g) :
    Function.Bijective (unitDlog hg) :=
  Multiplicative.toAdd.bijective.comp (unitsMulEquivOfGenerator hg).symm.bijective

/-- The discrete logarithm `PaperLib.ZMod.unitDlog hg : (ZMod n)ˣ → ZMod n.totient` is injective. -/
theorem unitDlog_injective {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g) :
    Function.Injective (unitDlog hg) :=
  (unitDlog_bijective hg).injective

/-- The discrete logarithm `PaperLib.ZMod.unitDlog hg : (ZMod n)ˣ → ZMod n.totient` is surjective.
-/
theorem unitDlog_surjective {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g) :
    Function.Surjective (unitDlog hg) :=
  (unitDlog_bijective hg).surjective

/-- Two units in `(ZMod n)ˣ` have equal discrete logarithms with respect to `g` if and only if
they are equal. -/
theorem unitDlog_eq_iff {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    {a b : (ZMod n)ˣ} :
    unitDlog hg a = unitDlog hg b ↔ a = b :=
  (unitDlog_injective hg).eq_iff

/-- A unit `a : (ZMod n)ˣ` is a primitive root unit if and only if `unitDlog hg a` is a unit
in `ZMod n.totient`. -/
@[simp]
theorem isUnit_unitDlog_iff {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (a : (ZMod n)ˣ) :
    IsUnit (unitDlog hg a) ↔ IsPrimitiveRootUnit n a := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  have hpow : g ^ (unitDlog hg a).val = a := pow_val_unitDlog hg a
  have hcast : ((unitDlog hg a).val : ZMod n.totient) = unitDlog hg a := ZMod.natCast_zmod_val _
  calc
    IsUnit (unitDlog hg a)
      ↔ IsUnit ((unitDlog hg a).val : ZMod n.totient) := by rw [hcast]
    _ ↔ Nat.Coprime (unitDlog hg a).val n.totient := ZMod.isUnit_iff_coprime _ _
    _ ↔ IsPrimitiveRootUnit n (g ^ (unitDlog hg a).val) :=
          (isPrimitiveRootUnit_pow_iff hg _).symm
    _ ↔ IsPrimitiveRootUnit n a := by rw [hpow]

/-- Change-of-base identity for discrete logarithms:
`unitDlog hg x = unitDlog hg a * unitDlog ha x`. -/
theorem unitDlog_mul_unitDlog {n : ℕ} [NeZero n] {g a : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (ha : IsPrimitiveRootUnit n a) (x : (ZMod n)ˣ) :
    unitDlog hg a * unitDlog ha x = unitDlog hg x := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  conv_rhs => rw [← pow_val_unitDlog ha x, unitDlog_pow, ZMod.natCast_zmod_val, mul_comm]

/-! ### 4. Unit-Valued Discrete Logarithm on Primitive Root Units -/

/-- When `a : (ZMod n)ˣ` is itself a primitive root unit, `PaperLib.ZMod.dlogUnit hg ha` packages
`PaperLib.ZMod.unitDlog hg a` as a unit in `(ZMod n.totient)ˣ`. -/
noncomputable def dlogUnit {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    {a : (ZMod n)ˣ} (ha : IsPrimitiveRootUnit n a) : (ZMod n.totient)ˣ :=
  ((isUnit_unitDlog_iff hg a).mpr ha).unit

/-- Coercing `PaperLib.ZMod.dlogUnit hg ha` to `ZMod n.totient` gives `PaperLib.ZMod.unitDlog hg a`.
-/
@[simp]
theorem coe_dlogUnit {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    {a : (ZMod n)ˣ} (ha : IsPrimitiveRootUnit n a) :
    (dlogUnit hg ha : ZMod n.totient) = unitDlog hg a :=
  IsUnit.unit_spec _

/-- Raising `g` to `(dlogUnit hg ha : ZMod n.totient).val` recovers `a`. -/
theorem pow_val_dlogUnit {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    {a : (ZMod n)ˣ} (ha : IsPrimitiveRootUnit n a) :
    g ^ (dlogUnit hg ha : ZMod n.totient).val = a := by
  rw [coe_dlogUnit, pow_val_unitDlog]

/-- The unit-valued discrete logarithm of the generator `g` with respect to itself is `1`. -/
@[simp]
theorem dlogUnit_generator {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g) :
    dlogUnit hg hg = 1 :=
  Units.ext (by simp)

/-- Injectivity of `PaperLib.ZMod.dlogUnit hg` on primitive root units. -/
theorem dlogUnit_injective {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    {a b : (ZMod n)ˣ} (ha : IsPrimitiveRootUnit n a) (hb : IsPrimitiveRootUnit n b)
    (h : dlogUnit hg ha = dlogUnit hg hb) :
    a = b := by
  apply unitDlog_injective hg
  simpa only [coe_dlogUnit] using congr_arg Units.val h

/-- Cocycle identity for `PaperLib.ZMod.dlogUnit`: `dlogUnit hg ha * dlogUnit ha hb = dlogUnit hg
hb`. -/
theorem dlogUnit_mul_dlogUnit {n : ℕ} [NeZero n] {g a b : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (ha : IsPrimitiveRootUnit n a) (hb : IsPrimitiveRootUnit n b) :
    dlogUnit hg ha * dlogUnit ha hb = dlogUnit hg hb :=
  Units.ext (by simpa [coe_dlogUnit] using unitDlog_mul_unitDlog hg ha b)

/-- Inversion identity for `PaperLib.ZMod.dlogUnit`: `(dlogUnit hg ha)⁻¹ = dlogUnit ha hg`. -/
theorem inv_dlogUnit {n : ℕ} [NeZero n] {g a : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (ha : IsPrimitiveRootUnit n a) :
    (dlogUnit hg ha)⁻¹ = dlogUnit ha hg :=
  inv_eq_of_mul_eq_one_right ((dlogUnit_mul_dlogUnit hg ha hg).trans (dlogUnit_generator hg))

/-! ### 5. Second Multiplication on `(ZMod n)ˣ` -/

/-- The *second multiplication* on `(ZMod n)ˣ` relative to a primitive root unit `g : (ZMod n)ˣ`,
defined by `secondMul hg x y = x ^ (unitDlog hg y).val`. Under `unitDlog hg`, this corresponds
to multiplication in `ZMod n.totient`. -/
noncomputable def secondMul {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (x y : (ZMod n)ˣ) : (ZMod n)ˣ :=
  x ^ (unitDlog hg y).val

/-- Unfolding identity for `PaperLib.ZMod.secondMul`. -/
theorem secondMul_def {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (x y : (ZMod n)ˣ) :
    secondMul hg x y = x ^ (unitDlog hg y).val :=
  by rfl

/-- Applying `PaperLib.ZMod.unitDlog hg` to `PaperLib.ZMod.secondMul hg x y` yields
`unitDlog hg x * unitDlog hg y`. -/
@[simp]
theorem unitDlog_secondMul {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (x y : (ZMod n)ˣ) :
    unitDlog hg (secondMul hg x y) = unitDlog hg x * unitDlog hg y := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  rw [secondMul_def, unitDlog_pow, ZMod.natCast_zmod_val, mul_comm]

/-- Commutativity of `PaperLib.ZMod.secondMul`. -/
theorem secondMul_comm {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (x y : (ZMod n)ˣ) :
    secondMul hg x y = secondMul hg y x := by
  apply unitDlog_injective hg
  simp [mul_comm]

/-- Associativity of `PaperLib.ZMod.secondMul`. -/
theorem secondMul_assoc {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (x y z : (ZMod n)ˣ) :
    secondMul hg (secondMul hg x y) z = secondMul hg x (secondMul hg y z) := by
  apply unitDlog_injective hg
  simp [mul_assoc]

/-- The chosen primitive root unit `g` is a right identity for `PaperLib.ZMod.secondMul hg`. -/
@[simp]
theorem secondMul_generator_right {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (x : (ZMod n)ˣ) :
    secondMul hg x g = x := by
  apply unitDlog_injective hg
  simp

/-- The chosen primitive root unit `g` is a left identity for `PaperLib.ZMod.secondMul hg`. -/
@[simp]
theorem secondMul_generator_left {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (y : (ZMod n)ˣ) :
    secondMul hg g y = y := by
  apply unitDlog_injective hg
  simp

/-- A second product `secondMul hg x y` is a primitive root unit if and only if both `x` and `y`
are primitive root units. -/
theorem isPrimitiveRootUnit_secondMul_iff {n : ℕ} [NeZero n] {g : (ZMod n)ˣ}
    (hg : IsPrimitiveRootUnit n g) (x y : (ZMod n)ˣ) :
    IsPrimitiveRootUnit n (secondMul hg x y) ↔
      IsPrimitiveRootUnit n x ∧ IsPrimitiveRootUnit n y := by
  rw [← isUnit_unitDlog_iff hg, unitDlog_secondMul, IsUnit.mul_iff, isUnit_unitDlog_iff,
    isUnit_unitDlog_iff]

/-- On natural powers of the generator `g`, `PaperLib.ZMod.secondMul hg (g ^ i) (g ^ j)` equals
`g ^ (i * j)`. -/
theorem secondMul_pow_generator {n : ℕ} [NeZero n] {g : (ZMod n)ˣ} (hg : IsPrimitiveRootUnit n g)
    (i j : ℕ) :
    secondMul hg (g ^ i) (g ^ j) = g ^ (i * j) := by
  apply unitDlog_injective hg
  simp [Nat.cast_mul]

/-! ### 6. The Group of Second Units `SecondUnits` -/

/-- The type of *second units* modulo `n` relative to a base primitive root unit `g₁ : (ZMod n)ˣ`,
consisting of all primitive root units in `(ZMod n)ˣ`. Under `PaperLib.ZMod.secondMul hg₁` with
identity `g₁`, this forms a commutative group isomorphic to `(ZMod n.totient)ˣ`. -/
@[ext]
structure SecondUnits {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) where
  /-- The underlying unit in `(ZMod n)ˣ`. -/
  val : (ZMod n)ˣ
  /-- Witness that `val` is a primitive root unit modulo `n`. -/
  isPrimitiveRoot : IsPrimitiveRootUnit n val

/-- Coercion from `PaperLib.ZMod.SecondUnits hg₁` to `(ZMod n)ˣ`. -/
instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁) :
    CoeOut (SecondUnits hg₁) (ZMod n)ˣ :=
  ⟨SecondUnits.val⟩

/-- Coercion from `PaperLib.ZMod.SecondUnits hg₁` to `ZMod n`. -/
instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁) :
    CoeOut (SecondUnits hg₁) (ZMod n) :=
  ⟨fun x => (x.val : ZMod n)⟩

/-- Decidable equality on `PaperLib.ZMod.SecondUnits hg₁`, inherited from `(ZMod n)ˣ`. -/
instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁) :
    DecidableEq (SecondUnits hg₁) :=
  fun x y => decidable_of_iff (x.val = y.val) SecondUnits.ext_iff.symm

/-- Finiteness instance on `PaperLib.ZMod.SecondUnits hg₁`. -/
noncomputable instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁) :
    Fintype (SecondUnits hg₁) :=
  Fintype.ofEquiv { a : (ZMod n)ˣ // orderOf a = n.totient }
    { toFun := fun x => ⟨x.val, (isPrimitiveRootUnit_iff_orderOf_eq x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (isPrimitiveRootUnit_iff_orderOf_eq x.val).mp x.isPrimitiveRoot⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The canonical bijection `PaperLib.ZMod.SecondUnits hg₁ ≃ (ZMod n.totient)ˣ` induced by
`PaperLib.ZMod.dlogUnit hg₁`. -/
noncomputable def secondUnitsEquiv {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) :
    SecondUnits hg₁ ≃ (ZMod n.totient)ˣ where
  toFun x := dlogUnit hg₁ x.isPrimitiveRoot
  invFun u :=
    ⟨g₁ ^ (u : ZMod n.totient).val,
      (isPrimitiveRootUnit_pow_iff hg₁ _).mpr (ZMod.val_coe_unit_coprime u)⟩
  left_inv x := SecondUnits.ext (pow_val_dlogUnit hg₁ x.isPrimitiveRoot)
  right_inv u := by
    let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
    ext
    simp [coe_dlogUnit]

/-- Commutative group structure on `PaperLib.ZMod.SecondUnits hg₁`, transferred from `(ZMod
n.totient)ˣ` along `PaperLib.ZMod.secondUnitsEquiv hg₁` so that `1`, `*`, `⁻¹`, `/`, `^ (k : ℕ)`,
and `^ (k : ℤ)` are all definitionally aligned. -/
noncomputable instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁) :
    CommGroup (SecondUnits hg₁) :=
  (secondUnitsEquiv hg₁).commGroup

/-- The canonical group isomorphism `PaperLib.ZMod.SecondUnits hg₁ ≃* (ZMod n.totient)ˣ` sending a
second unit `x` to `PaperLib.ZMod.dlogUnit hg₁ x.isPrimitiveRoot`. -/
noncomputable def secondUnitsMulEquiv {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) :
    SecondUnits hg₁ ≃* (ZMod n.totient)ˣ :=
  (secondUnitsEquiv hg₁).mulEquiv

/-- The identity element of `PaperLib.ZMod.SecondUnits hg₁` has underlying unit `g₁`. -/
@[simp]
theorem secondUnits_one_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) :
    (1 : SecondUnits hg₁).val = g₁ :=
  TauCeti.pow_val_one hg₁.pow_totient_eq_one

/-- Multiplication in `PaperLib.ZMod.SecondUnits hg₁` agrees with `PaperLib.ZMod.secondMul hg₁` on
underlying units. -/
@[simp]
theorem secondUnits_mul_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (x y : SecondUnits hg₁) :
    (x * y).val = secondMul hg₁ x.val y.val := by
  change g₁ ^ ((dlogUnit hg₁ x.isPrimitiveRoot * dlogUnit hg₁ y.isPrimitiveRoot :
    (ZMod n.totient)ˣ) : ZMod n.totient).val = x.val ^ (unitDlog hg₁ y.val).val
  rw [Units.val_mul, coe_dlogUnit, coe_dlogUnit, TauCeti.pow_val_mul hg₁.pow_totient_eq_one,
    pow_val_unitDlog]

/-- Underlying unit of the inverse `x⁻¹` in `PaperLib.ZMod.SecondUnits hg₁`. -/
theorem secondUnits_inv_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (x : SecondUnits hg₁) :
    (x⁻¹).val =
      g₁ ^ (((dlogUnit hg₁ x.isPrimitiveRoot)⁻¹ : (ZMod n.totient)ˣ) : ZMod n.totient).val :=
  by rfl

/-- Underlying unit of the quotient `x / y` in `PaperLib.ZMod.SecondUnits hg₁`. -/
theorem secondUnits_div_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (x y : SecondUnits hg₁) :
    (x / y).val =
      g₁ ^ ((dlogUnit hg₁ x.isPrimitiveRoot / dlogUnit hg₁ y.isPrimitiveRoot :
        (ZMod n.totient)ˣ) : ZMod n.totient).val :=
  by rfl

/-- Underlying unit of a natural power `x ^ k` in `PaperLib.ZMod.SecondUnits hg₁`. -/
theorem secondUnits_pow_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (x : SecondUnits hg₁) (k : ℕ) :
    (x ^ k).val =
      g₁ ^ (((dlogUnit hg₁ x.isPrimitiveRoot) ^ k : (ZMod n.totient)ˣ) : ZMod n.totient).val :=
  by rfl

/-- Underlying unit of an integer power `x ^ k` in `PaperLib.ZMod.SecondUnits hg₁`. -/
theorem secondUnits_zpow_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (x : SecondUnits hg₁) (k : ℤ) :
    (x ^ k).val =
      g₁ ^ (((dlogUnit hg₁ x.isPrimitiveRoot) ^ k : (ZMod n.totient)ˣ) : ZMod n.totient).val :=
  by rfl

/-- Evaluating `PaperLib.ZMod.secondUnitsMulEquiv hg₁` at `x : SecondUnits hg₁` gives
`PaperLib.ZMod.dlogUnit hg₁ x.isPrimitiveRoot`. -/
@[simp]
theorem secondUnitsMulEquiv_apply {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (x : SecondUnits hg₁) :
    secondUnitsMulEquiv hg₁ x = dlogUnit hg₁ x.isPrimitiveRoot :=
  by rfl

/-- Evaluating `(PaperLib.ZMod.secondUnitsMulEquiv hg₁).symm` at `u : (ZMod n.totient)ˣ` produces
the second unit with underlying value `g₁ ^ (u : ZMod n.totient).val`. -/
@[simp]
theorem secondUnitsMulEquiv_symm_apply {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (u : (ZMod n.totient)ˣ) :
    ((secondUnitsMulEquiv hg₁).symm u).val = g₁ ^ (u : ZMod n.totient).val :=
  by rfl

/-- A unit `a : (ZMod n)ˣ` arises as the underlying value of a second unit in
`PaperLib.ZMod.SecondUnits hg₁` if and only if `a = g₁ ^ i` for some `i : ℕ` coprime to `n.totient`.
-/
theorem mem_secondUnits_iff_exists_coprime {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) (a : (ZMod n)ˣ) :
    (∃ x : SecondUnits hg₁, x.val = a) ↔ ∃ i : ℕ, Nat.Coprime i n.totient ∧ a = g₁ ^ i := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(unitDlog hg₁ x.val).val, ?_, (pow_val_unitDlog hg₁ x.val).symm⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, isUnit_unitDlog_iff]
    exact x.isPrimitiveRoot
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨g₁ ^ i, (isPrimitiveRootUnit_pow_iff hg₁ i).mpr hi⟩, rfl⟩

/-- The cardinality of `PaperLib.ZMod.SecondUnits hg₁` is the iterated totient `n.totient.totient`.
-/
@[simp]
theorem card_secondUnits {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) :
    Fintype.card (SecondUnits hg₁) = n.totient.totient := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  rw [Fintype.card_congr (secondUnitsMulEquiv hg₁).toEquiv, ZMod.card_units_eq_totient]

/-- The group of second units `PaperLib.ZMod.SecondUnits hg₁` is cyclic if and only if
`(ZMod n.totient)ˣ` is cyclic. -/
theorem isCyclic_secondUnits_iff {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) :
    IsCyclic (SecondUnits hg₁) ↔ IsCyclic (ZMod n.totient)ˣ :=
  (secondUnitsMulEquiv hg₁).isCyclic

/-! ### 7. Concrete Benchmark Instances -/

section Benchmarks

private lemma isPrimitiveRootUnit_of_pow_eq_one {m : ℕ} [NeZero m] (g : (ZMod m)ˣ)
    (hpow : g ^ m.totient = 1)
    (hne : ∀ d : Fin m.totient, d.val ∣ m.totient → g ^ d.val ≠ 1) :
    IsPrimitiveRootUnit m g := by
  rw [isPrimitiveRootUnit_iff_orderOf_eq]
  have hdvd : orderOf g ∣ m.totient := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf g ≤ m.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos m)) hdvd
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exact False.elim (hne ⟨orderOf g, h⟩ hdvd (pow_orderOf_eq_one g))

private def unitThreeModSeven : (ZMod 7)ˣ :=
  unitOfCoprime 3 (by decide)

private theorem isPrimitiveRootUnit_three_seven :
    IsPrimitiveRootUnit 7 unitThreeModSeven :=
  isPrimitiveRootUnit_of_pow_eq_one unitThreeModSeven (by decide) (by decide)

/-- Benchmark for `n = 7`: `3` is a primitive root unit modulo `7`, `SecondUnits` has cardinality
`φ(φ(7)) = 2`, and `SecondUnits` is cyclic. -/
theorem secondUnits_seven_benchmark :
    ∃ (g₁ : (ZMod 7)ˣ) (hg₁ : IsPrimitiveRootUnit 7 g₁),
      Fintype.card (SecondUnits hg₁) = 2 ∧ IsCyclic (SecondUnits hg₁) := by
  refine ⟨unitThreeModSeven, isPrimitiveRootUnit_three_seven, ?_, ?_⟩
  · simp only [card_secondUnits]
    decide
  · rw [isCyclic_secondUnits_iff, show Nat.totient 7 = 2 * 3 from rfl,
      isCyclic_units_two_mul_iff_of_odd 3 (by decide : Odd 3)]
    exact isCyclic_units_prime Nat.prime_three

private def unitThreeModSeventeen : (ZMod 17)ˣ :=
  unitOfCoprime 3 (by decide)

private theorem isPrimitiveRootUnit_three_seventeen :
    IsPrimitiveRootUnit 17 unitThreeModSeventeen :=
  isPrimitiveRootUnit_of_pow_eq_one unitThreeModSeventeen (by decide) (by decide)

/-- Benchmark for `n = 17`: `3` is a primitive root unit modulo `17`, `SecondUnits` has
cardinality `φ(φ(17)) = 8`, and `SecondUnits` is not cyclic since `(ZMod 16)ˣ` is not cyclic. -/
theorem secondUnits_seventeen_benchmark :
    ∃ (g₁ : (ZMod 17)ˣ) (hg₁ : IsPrimitiveRootUnit 17 g₁),
      Fintype.card (SecondUnits hg₁) = 8 ∧ ¬ IsCyclic (SecondUnits hg₁) := by
  refine ⟨unitThreeModSeventeen, isPrimitiveRootUnit_three_seventeen, ?_, ?_⟩
  · simp only [card_secondUnits]
    decide
  · rw [isCyclic_secondUnits_iff, show Nat.totient 17 = 2 ^ 4 from rfl,
      isCyclic_units_two_pow_iff]
    omega

end Benchmarks

end PaperLib.ZMod
