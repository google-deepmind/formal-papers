module

public import PaperLib.NumberTheory.ArithmeticFunction.IteratedUnits.Basic

import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Pow

/-!
# The Third Group of Units, Iterated Discrete Logarithms, and Three-Smooth Totient Towers

Let `n : ℕ` be a positive modulus (`[NeZero n]`), let `g₁ : (ZMod n)ˣ` be a primitive root unit
modulo `n`, and let `g₂ : (ZMod n.totient)ˣ` be a primitive root unit modulo `n.totient`.
Restricting `PaperLib.ZMod.SecondUnits hg₁` to those primitive root units `x : (ZMod n)ˣ` whose
unit-valued discrete logarithm `PaperLib.ZMod.dlogUnit hg₁ x.isPrimitiveRoot` is itself a primitive
root unit modulo `n.totient` defines the *third group of units*
`PaperLib.ZMod.ThirdUnits hg₁ hg₂`.

Transferring the group structure of `(ZMod n.totient.totient)ˣ` along the bijection
`PaperLib.ZMod.thirdUnitsEquivUnits hg₁ hg₂` equips `PaperLib.ZMod.ThirdUnits hg₁ hg₂` with a
`CommGroup` structure having identity `g₁ ^ (g₂ : ZMod n.totient).val`, cardinality
`n.totient.totient.totient`, and canonical group isomorphism
`PaperLib.ZMod.thirdUnitsMulEquivUnits hg₁ hg₂ : ThirdUnits hg₁ hg₂ ≃* (ZMod n.totient.totient)ˣ`.
When `(ZMod n.totient.totient)ˣ` is also cyclic with primitive root unit `g₃`, composing with
`(PaperLib.ZMod.unitsMulEquivOfGenerator hg₃).symm` yields the triple discrete logarithm isomorphism
`PaperLib.ZMod.thirdUnitsEquivZMod hg₁ hg₂ hg₃` onto
`Multiplicative (ZMod n.totient.totient.totient)` and additive homomorphism
`PaperLib.ZMod.thirdDlog hg₁ hg₂ hg₃`, with canonical generator
`PaperLib.ZMod.u3Generator hg₁ hg₂ hg₃`.

For `n = 3 ^ α` and `n = 2 * 3 ^ α` (`0 < α`), every iterated totient remains in
`{1, 2} ∪ {2 * 3 ^ m | m ≥ 1}`, so all three unit groups in the tower are cyclic.

## Main definitions

* `PaperLib.ZMod.ThirdUnits`, `PaperLib.ZMod.thirdUnitsEquivUnits`,
  `PaperLib.ZMod.thirdUnitsMulEquivUnits`: the commutative group of third units modulo `n`.
* `PaperLib.ZMod.thirdUnitsEquivZMod`, `PaperLib.ZMod.thirdDlog`: triply iterated discrete
  logarithm isomorphism and additive homomorphism.
* `PaperLib.ZMod.u3Generator`: canonical generator of `PaperLib.ZMod.ThirdUnits hg₁ hg₂`.

## Main results

* `PaperLib.ZMod.thirdUnits_one_val`, `PaperLib.ZMod.mem_thirdUnits_iff_exists_coprime`,
  `PaperLib.ZMod.card_thirdUnits`, `PaperLib.ZMod.isCyclic_thirdUnits_iff`.
* `PaperLib.ZMod.thirdUnitsEquivZMod_symm_apply`, `PaperLib.ZMod.thirdDlog_mul`,
  `PaperLib.ZMod.thirdDlog_bijective`, `PaperLib.ZMod.thirdUnits_mul_eq_symm_thirdDlog_add`,
  `PaperLib.ZMod.thirdUnits_pow_eq_symm_nsmul_thirdDlog`,
  `PaperLib.ZMod.thirdUnits_zpow_eq_symm_zsmul_thirdDlog`.
* `PaperLib.ZMod.u3Generator_val`, `PaperLib.ZMod.thirdDlog_u3Generator`,
  `PaperLib.ZMod.isPrimitiveRoot_u3Generator`, `PaperLib.ZMod.exists_generator_eq_u3Generator`,
  `PaperLib.ZMod.isUnit_thirdDlog_of_zpowers_eq_top`,
  `PaperLib.ZMod.thirdDlog_eq_one_of_zpowers_eq_top_of_totient_le_two`.
* `PaperLib.ZMod.isCyclic_units_three_pow`, `PaperLib.ZMod.isCyclic_units_totient_three_pow`,
  `PaperLib.ZMod.isCyclic_units_totient_totient_three_pow`,
  `PaperLib.ZMod.isCyclic_units_two_mul_three_pow`,
  `PaperLib.ZMod.isCyclic_units_totient_two_mul_three_pow`,
  `PaperLib.ZMod.isCyclic_units_totient_totient_two_mul_three_pow`.
* `PaperLib.ZMod.thirdUnits_eleven_benchmark`, `PaperLib.ZMod.thirdUnits_eighty_one_benchmark`.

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

private lemma neZero_totient {m : ℕ} [NeZero m] : NeZero m.totient :=
  ⟨(Nat.totient_pos.mpr (NeZero.pos m)).ne'⟩

private lemma dlogUnit_eq_of_eq_pow_val {m : ℕ} [NeZero m] {g : (ZMod m)ˣ}
    (hg : IsPrimitiveRootUnit m g) {a : (ZMod m)ˣ} (ha : IsPrimitiveRootUnit m a)
    (u : (ZMod m.totient)ˣ) (h : a = g ^ (u : ZMod m.totient).val) :
    dlogUnit hg ha = u := by
  let _ : NeZero m.totient := neZero_totient
  ext
  simp [coe_dlogUnit, h]

/-! ### 1. The Group of Third Units `ThirdUnits` -/

/-- The type of *third units* modulo `n` relative to primitive root units `g₁ : (ZMod n)ˣ`
and `g₂ : (ZMod n.totient)ˣ`, consisting of all primitive root units `val : (ZMod n)ˣ` whose
discrete logarithm `dlogUnit hg₁ isPrimitiveRoot_fst` is a primitive root unit modulo
`n.totient`. -/
@[ext]
structure ThirdUnits {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) where
  /-- The underlying unit in `(ZMod n)ˣ`. -/
  val : (ZMod n)ˣ
  /-- Witness that `val` is a primitive root unit modulo `n`. -/
  isPrimitiveRoot_fst : IsPrimitiveRootUnit n val
  /-- Witness that `dlogUnit hg₁ isPrimitiveRoot_fst` is a primitive root unit modulo
  `n.totient`. -/
  isPrimitiveRoot_snd : IsPrimitiveRootUnit n.totient (dlogUnit hg₁ isPrimitiveRoot_fst)

/-- Coercion from `PaperLib.ZMod.ThirdUnits hg₁ hg₂` to `(ZMod n)ˣ`. -/
instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁)
    {g₂ : (ZMod n.totient)ˣ} (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    CoeOut (ThirdUnits hg₁ hg₂) (ZMod n)ˣ :=
  ⟨ThirdUnits.val⟩

/-- Coercion from `PaperLib.ZMod.ThirdUnits hg₁ hg₂` to `ZMod n`. -/
instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁)
    {g₂ : (ZMod n.totient)ˣ} (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    CoeOut (ThirdUnits hg₁ hg₂) (ZMod n) :=
  ⟨fun x => (x.val : ZMod n)⟩

/-- Coercion from `PaperLib.ZMod.ThirdUnits hg₁ hg₂` to `PaperLib.ZMod.SecondUnits hg₁`. -/
instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁)
    {g₂ : (ZMod n.totient)ˣ} (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    CoeOut (ThirdUnits hg₁ hg₂) (SecondUnits hg₁) :=
  ⟨fun x => ⟨x.val, x.isPrimitiveRoot_fst⟩⟩

/-- Decidable equality on `PaperLib.ZMod.ThirdUnits hg₁ hg₂`, inherited from `(ZMod n)ˣ`. -/
instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁)
    {g₂ : (ZMod n.totient)ˣ} (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    DecidableEq (ThirdUnits hg₁ hg₂) :=
  fun x y => decidable_of_iff (x.val = y.val) ThirdUnits.ext_iff.symm

/-- The canonical bijection `PaperLib.ZMod.ThirdUnits hg₁ hg₂ ≃ (ZMod n.totient.totient)ˣ` induced
by iterated unit-valued discrete logarithms. -/
noncomputable def thirdUnitsEquivUnits {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    ThirdUnits hg₁ hg₂ ≃ (ZMod n.totient.totient)ˣ where
  toFun x := dlogUnit hg₂ x.isPrimitiveRoot_snd
  invFun u :=
    ⟨g₁ ^ ((g₂ ^ (u : ZMod n.totient.totient).val : (ZMod n.totient)ˣ) : ZMod n.totient).val,
      (isPrimitiveRootUnit_pow_iff hg₁ _).mpr (ZMod.val_coe_unit_coprime _),
      by
        let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
        have hdlog := dlogUnit_eq_of_eq_pow_val hg₁
          ((isPrimitiveRootUnit_pow_iff hg₁ _).mpr (ZMod.val_coe_unit_coprime
            (g₂ ^ (u : ZMod n.totient.totient).val)))
          (g₂ ^ (u : ZMod n.totient.totient).val) rfl
        rw [hdlog]
        exact (isPrimitiveRootUnit_pow_iff hg₂ _).mpr (ZMod.val_coe_unit_coprime u)⟩
  left_inv x := by
    let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
    ext
    simp [coe_dlogUnit]
  right_inv u := by
    let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
    exact dlogUnit_eq_of_eq_pow_val hg₂ _ u
      (dlogUnit_eq_of_eq_pow_val hg₁ _ (g₂ ^ (u : ZMod n.totient.totient).val) rfl)

/-- Finiteness instance on `PaperLib.ZMod.ThirdUnits hg₁ hg₂`. -/
noncomputable instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁)
    {g₂ : (ZMod n.totient)ˣ} (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    Fintype (ThirdUnits hg₁ hg₂) :=
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  let _ : NeZero n.totient.totient :=
    ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))).ne'⟩
  Fintype.ofEquiv (ZMod n.totient.totient)ˣ (thirdUnitsEquivUnits hg₁ hg₂).symm

/-- Commutative group structure on `PaperLib.ZMod.ThirdUnits hg₁ hg₂`, transferred from
`(ZMod n.totient.totient)ˣ` along `PaperLib.ZMod.thirdUnitsEquivUnits hg₁ hg₂`. -/
noncomputable instance {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁)
    {g₂ : (ZMod n.totient)ˣ} (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    CommGroup (ThirdUnits hg₁ hg₂) :=
  (thirdUnitsEquivUnits hg₁ hg₂).commGroup

/-- The canonical group isomorphism `PaperLib.ZMod.ThirdUnits hg₁ hg₂ ≃* (ZMod n.totient.totient)ˣ`
sending a third unit `x` to `PaperLib.ZMod.dlogUnit hg₂ x.isPrimitiveRoot_snd`. -/
noncomputable def thirdUnitsMulEquivUnits {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    ThirdUnits hg₁ hg₂ ≃* (ZMod n.totient.totient)ˣ :=
  (thirdUnitsEquivUnits hg₁ hg₂).mulEquiv

/-- The identity element of `PaperLib.ZMod.ThirdUnits hg₁ hg₂` has underlying unit
`g₁ ^ (g₂ : ZMod n.totient).val`. -/
@[simp]
theorem thirdUnits_one_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    (1 : ThirdUnits hg₁ hg₂).val = g₁ ^ (g₂ : ZMod n.totient).val := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  change g₁ ^ ((g₂ ^ (1 : ZMod n.totient.totient).val : (ZMod n.totient)ˣ) :
    ZMod n.totient).val = g₁ ^ (g₂ : ZMod n.totient).val
  rw [TauCeti.pow_val_one hg₂.pow_totient_eq_one]

/-- Evaluating `PaperLib.ZMod.thirdUnitsMulEquivUnits hg₁ hg₂` at `x : ThirdUnits hg₁ hg₂` gives
`PaperLib.ZMod.dlogUnit hg₂ x.isPrimitiveRoot_snd`. -/
@[simp]
theorem thirdUnitsMulEquivUnits_apply {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) (x : ThirdUnits hg₁ hg₂) :
    thirdUnitsMulEquivUnits hg₁ hg₂ x = dlogUnit hg₂ x.isPrimitiveRoot_snd :=
  by rfl

/-- Evaluating `(PaperLib.ZMod.thirdUnitsMulEquivUnits hg₁ hg₂).symm` at `u : (ZMod
n.totient.totient)ˣ` produces the third unit with underlying value `g₁ ^ ((g₂ ^ (u : ZMod
n.totient.totient).val : (ZMod n.totient)ˣ) : ZMod n.totient).val`. -/
@[simp]
theorem thirdUnitsMulEquivUnits_symm_apply {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) (u : (ZMod n.totient.totient)ˣ) :
    ((thirdUnitsMulEquivUnits hg₁ hg₂).symm u).val =
      g₁ ^ ((g₂ ^ (u : ZMod n.totient.totient).val : (ZMod n.totient)ˣ) :
        ZMod n.totient).val :=
  by rfl

/-- A unit `a : (ZMod n)ˣ` arises as the underlying value of a third unit in
`PaperLib.ZMod.ThirdUnits hg₁ hg₂` if and only if
`a = g₁ ^ ((g₂ ^ i : (ZMod n.totient)ˣ) : ZMod n.totient).val` for some `i : ℕ` coprime to
`n.totient.totient`. -/
theorem mem_thirdUnits_iff_exists_coprime {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) (a : (ZMod n)ˣ) :
    (∃ x : ThirdUnits hg₁ hg₂, x.val = a) ↔
      ∃ i : ℕ, Nat.Coprime i n.totient.totient ∧
        a = g₁ ^ ((g₂ ^ i : (ZMod n.totient)ˣ) : ZMod n.totient).val := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  let _ : NeZero n.totient.totient :=
    ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))).ne'⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(unitDlog hg₂ (dlogUnit hg₁ x.isPrimitiveRoot_fst)).val, ?_, ?_⟩
    · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, isUnit_unitDlog_iff]
      exact x.isPrimitiveRoot_snd
    · rw [pow_val_unitDlog hg₂ (dlogUnit hg₁ x.isPrimitiveRoot_fst), pow_val_dlogUnit]
  · rintro ⟨i, hi, rfl⟩
    have hfst : IsPrimitiveRootUnit n
        (g₁ ^ ((g₂ ^ i : (ZMod n.totient)ˣ) : ZMod n.totient).val) :=
      (isPrimitiveRootUnit_pow_iff hg₁ _).mpr (ZMod.val_coe_unit_coprime _)
    have hdlog : dlogUnit hg₁ hfst = g₂ ^ i :=
      dlogUnit_eq_of_eq_pow_val hg₁ hfst (g₂ ^ i) rfl
    refine ⟨⟨g₁ ^ ((g₂ ^ i : (ZMod n.totient)ˣ) : ZMod n.totient).val, hfst, ?_⟩, rfl⟩
    rw [hdlog]
    exact (isPrimitiveRootUnit_pow_iff hg₂ i).mpr hi

/-- The cardinality of `PaperLib.ZMod.ThirdUnits hg₁ hg₂` is the triply iterated totient
`n.totient.totient.totient`. -/
@[simp]
theorem card_thirdUnits {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    Fintype.card (ThirdUnits hg₁ hg₂) = n.totient.totient.totient := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  let _ : NeZero n.totient.totient :=
    ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))).ne'⟩
  rw [Fintype.card_congr (thirdUnitsMulEquivUnits hg₁ hg₂).toEquiv, ZMod.card_units_eq_totient]

/-- The group of third units `PaperLib.ZMod.ThirdUnits hg₁ hg₂` is cyclic if and only if
`(ZMod n.totient.totient)ˣ` is cyclic. -/
theorem isCyclic_thirdUnits_iff {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) :
    IsCyclic (ThirdUnits hg₁ hg₂) ↔ IsCyclic (ZMod n.totient.totient)ˣ :=
  (thirdUnitsMulEquivUnits hg₁ hg₂).isCyclic

/-! ### 2. Iterated Discrete Logarithm and Group Isomorphism -/

/-- The canonical group isomorphism
`PaperLib.ZMod.ThirdUnits hg₁ hg₂ ≃* Multiplicative (ZMod n.totient.totient.totient)` induced by
primitive root units `g₁`, `g₂`, and `g₃`. -/
noncomputable def thirdUnitsEquivZMod {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    ThirdUnits hg₁ hg₂ ≃* Multiplicative (ZMod n.totient.totient.totient) :=
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  let _ : NeZero n.totient.totient :=
    ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))).ne'⟩
  (thirdUnitsMulEquivUnits hg₁ hg₂).trans (unitsMulEquivOfGenerator hg₃).symm

/-- The triply iterated discrete logarithm on `PaperLib.ZMod.ThirdUnits hg₁ hg₂` with respect to
`g₁`, `g₂`, and `g₃`, valued in `ZMod n.totient.totient.totient`. -/
noncomputable def thirdDlog {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) :
    ZMod n.totient.totient.totient :=
  (thirdUnitsEquivZMod hg₁ hg₂ hg₃ x).toAdd

/-- Unfolding identity for `PaperLib.ZMod.thirdDlog`. -/
theorem thirdDlog_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) :
    thirdDlog hg₁ hg₂ hg₃ x = (thirdUnitsEquivZMod hg₁ hg₂ hg₃ x).toAdd :=
  by rfl

/-- Applying `Multiplicative.ofAdd` to `PaperLib.ZMod.thirdDlog hg₁ hg₂ hg₃ x` recovers
`PaperLib.ZMod.thirdUnitsEquivZMod hg₁ hg₂ hg₃ x`. -/
@[simp]
theorem ofAdd_thirdDlog {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) :
    Multiplicative.ofAdd (thirdDlog hg₁ hg₂ hg₃ x) = thirdUnitsEquivZMod hg₁ hg₂ hg₃ x :=
  by rfl

/-- Evaluating `PaperLib.ZMod.thirdUnitsEquivZMod hg₁ hg₂ hg₃` at `x : ThirdUnits hg₁ hg₂`. -/
@[simp]
theorem thirdUnitsEquivZMod_apply {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) :
    thirdUnitsEquivZMod hg₁ hg₂ hg₃ x =
      let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
      let _ : NeZero n.totient.totient :=
        ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))).ne'⟩
      (unitsMulEquivOfGenerator hg₃).symm (dlogUnit hg₂ x.isPrimitiveRoot_snd) :=
  by rfl

/-- Explicit nested-power formula for the underlying unit of
`(PaperLib.ZMod.thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm (Multiplicative.ofAdd k)`. -/
@[simp]
theorem thirdUnitsEquivZMod_symm_apply {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (k : ZMod n.totient.totient.totient) :
    ((thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm (Multiplicative.ofAdd k)).val =
      g₁ ^ ((g₂ ^ ((g₃ ^ k.val : (ZMod n.totient.totient)ˣ) :
        ZMod n.totient.totient).val : (ZMod n.totient)ˣ) : ZMod n.totient).val := by
  let _ : NeZero n.totient := neZero_totient
  let _ : NeZero n.totient.totient := neZero_totient
  let _ : NeZero n.totient.totient.totient := neZero_totient
  have hk : unitsMulEquivOfGenerator hg₃ (Multiplicative.ofAdd k) = g₃ ^ k.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    exact unitsMulEquivOfGenerator_apply_ofAdd_natCast hg₃ k.val
  change g₁ ^ ((g₂ ^ (unitsMulEquivOfGenerator hg₃ (Multiplicative.ofAdd k) :
    ZMod n.totient.totient).val : (ZMod n.totient)ˣ) : ZMod n.totient).val = _
  rw [hk]

/-- The iterated discrete logarithm sends multiplication in `PaperLib.ZMod.ThirdUnits hg₁ hg₂` to
addition in `ZMod n.totient.totient.totient`. -/
@[simp]
theorem thirdDlog_mul {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x y : ThirdUnits hg₁ hg₂) :
    thirdDlog hg₁ hg₂ hg₃ (x * y) = thirdDlog hg₁ hg₂ hg₃ x + thirdDlog hg₁ hg₂ hg₃ y := by
  simp only [thirdDlog_def, map_mul, toAdd_mul]

/-- The iterated discrete logarithm of `1 : PaperLib.ZMod.ThirdUnits hg₁ hg₂` is `0`. -/
@[simp]
theorem thirdDlog_one {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    thirdDlog hg₁ hg₂ hg₃ 1 = 0 := by
  simp only [thirdDlog_def, map_one, toAdd_one]

/-- The iterated discrete logarithm sends inversion in `PaperLib.ZMod.ThirdUnits hg₁ hg₂` to
negation in `ZMod n.totient.totient.totient`. -/
@[simp]
theorem thirdDlog_inv {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) :
    thirdDlog hg₁ hg₂ hg₃ x⁻¹ = -thirdDlog hg₁ hg₂ hg₃ x := by
  simp only [thirdDlog_def, map_inv, toAdd_inv]

/-- The iterated discrete logarithm sends division in `PaperLib.ZMod.ThirdUnits hg₁ hg₂` to
subtraction in `ZMod n.totient.totient.totient`. -/
@[simp]
theorem thirdDlog_div {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x y : ThirdUnits hg₁ hg₂) :
    thirdDlog hg₁ hg₂ hg₃ (x / y) = thirdDlog hg₁ hg₂ hg₃ x - thirdDlog hg₁ hg₂ hg₃ y := by
  simp only [thirdDlog_def, map_div, toAdd_div]

/-- Iterated discrete logarithm of a natural power:
`thirdDlog hg₁ hg₂ hg₃ (x ^ k) = k * thirdDlog hg₁ hg₂ hg₃ x`. -/
@[simp]
theorem thirdDlog_pow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) (k : ℕ) :
    thirdDlog hg₁ hg₂ hg₃ (x ^ k) = k * thirdDlog hg₁ hg₂ hg₃ x := by
  simp only [thirdDlog_def, map_pow, toAdd_pow, nsmul_eq_mul]

/-- Iterated discrete logarithm of an integer power:
`thirdDlog hg₁ hg₂ hg₃ (x ^ k) = k * thirdDlog hg₁ hg₂ hg₃ x`. -/
@[simp]
theorem thirdDlog_zpow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) (k : ℤ) :
    thirdDlog hg₁ hg₂ hg₃ (x ^ k) = k * thirdDlog hg₁ hg₂ hg₃ x := by
  simp only [thirdDlog_def, map_zpow, toAdd_zpow, zsmul_eq_mul]

/-- The iterated discrete logarithm `PaperLib.ZMod.thirdDlog hg₁ hg₂ hg₃` is bijective. -/
theorem thirdDlog_bijective {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    Function.Bijective (thirdDlog hg₁ hg₂ hg₃) :=
  Multiplicative.toAdd.bijective.comp (thirdUnitsEquivZMod hg₁ hg₂ hg₃).bijective

/-- The iterated discrete logarithm `PaperLib.ZMod.thirdDlog hg₁ hg₂ hg₃` is injective. -/
theorem thirdDlog_injective {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    Function.Injective (thirdDlog hg₁ hg₂ hg₃) :=
  (thirdDlog_bijective hg₁ hg₂ hg₃).injective

/-- The iterated discrete logarithm `PaperLib.ZMod.thirdDlog hg₁ hg₂ hg₃` is surjective. -/
theorem thirdDlog_surjective {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    Function.Surjective (thirdDlog hg₁ hg₂ hg₃) :=
  (thirdDlog_bijective hg₁ hg₂ hg₃).surjective

/-- Transported multiplication in `PaperLib.ZMod.ThirdUnits hg₁ hg₂` expressed via
`PaperLib.ZMod.thirdUnitsEquivZMod` and `PaperLib.ZMod.thirdDlog`. -/
theorem thirdUnits_mul_eq_symm_thirdDlog_add {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x y : ThirdUnits hg₁ hg₂) :
    x * y = (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm
      (Multiplicative.ofAdd (thirdDlog hg₁ hg₂ hg₃ x + thirdDlog hg₁ hg₂ hg₃ y)) := by
  rw [← thirdDlog_mul, ofAdd_thirdDlog, (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm_apply_apply]

/-- Natural powers in `PaperLib.ZMod.ThirdUnits hg₁ hg₂` expressed via
`PaperLib.ZMod.thirdUnitsEquivZMod` and `PaperLib.ZMod.thirdDlog`. -/
theorem thirdUnits_pow_eq_symm_nsmul_thirdDlog {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) (k : ℕ) :
    x ^ k = (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm
      (Multiplicative.ofAdd (k • thirdDlog hg₁ hg₂ hg₃ x)) := by
  rw [nsmul_eq_mul, ← thirdDlog_pow, ofAdd_thirdDlog,
    (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm_apply_apply]

/-- Integer powers in `PaperLib.ZMod.ThirdUnits hg₁ hg₂` expressed via
`PaperLib.ZMod.thirdUnitsEquivZMod` and `PaperLib.ZMod.thirdDlog`. -/
theorem thirdUnits_zpow_eq_symm_zsmul_thirdDlog {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) (k : ℤ) :
    x ^ k = (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm
      (Multiplicative.ofAdd (k • thirdDlog hg₁ hg₂ hg₃ x)) := by
  rw [zsmul_eq_mul, ← thirdDlog_zpow, ofAdd_thirdDlog,
    (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm_apply_apply]

/-- Inversion in `PaperLib.ZMod.ThirdUnits hg₁ hg₂` expressed via
`PaperLib.ZMod.thirdUnitsEquivZMod` and `PaperLib.ZMod.thirdDlog`. -/
theorem thirdUnits_inv_eq_symm_neg_thirdDlog {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) (x : ThirdUnits hg₁ hg₂) :
    x⁻¹ = (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm
      (Multiplicative.ofAdd (-thirdDlog hg₁ hg₂ hg₃ x)) := by
  rw [← thirdDlog_inv, ofAdd_thirdDlog, (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm_apply_apply]

/-! ### 3. Generator Characterization -/

/-- The canonical generator of `PaperLib.ZMod.ThirdUnits hg₁ hg₂` induced by primitive root units
`g₁`, `g₂`, and `g₃`, corresponding to `Multiplicative.ofAdd 1` under
`PaperLib.ZMod.thirdUnitsEquivZMod hg₁ hg₂ hg₃`. -/
noncomputable def u3Generator {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) : ThirdUnits hg₁ hg₂ :=
  (thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm (Multiplicative.ofAdd 1)

/-- The underlying unit of `PaperLib.ZMod.u3Generator hg₁ hg₂ hg₃` is
`g₁ ^ ((g₂ ^ (g₃ : ZMod n.totient.totient).val : (ZMod n.totient)ˣ) : ZMod n.totient).val`. -/
@[simp]
theorem u3Generator_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    (u3Generator hg₁ hg₂ hg₃).val =
      g₁ ^ ((g₂ ^ (g₃ : ZMod n.totient.totient).val : (ZMod n.totient)ˣ) :
        ZMod n.totient).val := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  let _ : NeZero n.totient.totient :=
    ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))).ne'⟩
  change ((thirdUnitsEquivZMod hg₁ hg₂ hg₃).symm (Multiplicative.ofAdd 1)).val = _
  rw [thirdUnitsEquivZMod_symm_apply, TauCeti.pow_val_one hg₃.pow_totient_eq_one]

/-- The iterated discrete logarithm of `PaperLib.ZMod.u3Generator hg₁ hg₂ hg₃` is `1`. -/
@[simp]
theorem thirdDlog_u3Generator {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    thirdDlog hg₁ hg₂ hg₃ (u3Generator hg₁ hg₂ hg₃) = 1 := by
  rw [thirdDlog_def, u3Generator, (thirdUnitsEquivZMod hg₁ hg₂ hg₃).apply_symm_apply,
    toAdd_ofAdd]

/-- `PaperLib.ZMod.u3Generator hg₁ hg₂ hg₃` generates the full group `PaperLib.ZMod.ThirdUnits hg₁
hg₂`. -/
theorem isPrimitiveRoot_u3Generator {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) :
    Subgroup.zpowers (u3Generator hg₁ hg₂ hg₃) = ⊤ := by
  let _ : NeZero n.totient := neZero_totient
  let _ : NeZero n.totient.totient := neZero_totient
  let _ : NeZero n.totient.totient.totient := neZero_totient
  rw [Subgroup.eq_top_iff']
  intro x
  refine ⟨(thirdDlog hg₁ hg₂ hg₃ x).val, ?_⟩
  apply thirdDlog_injective hg₁ hg₂ hg₃
  rw [thirdDlog_zpow, thirdDlog_u3Generator, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Every generator `g` of `PaperLib.ZMod.ThirdUnits hg₁ hg₂` is of the form
`PaperLib.ZMod.u3Generator hg₁ hg₂ hg₃` for a primitive root unit `g₃ : (ZMod n.totient.totient)ˣ`.
-/
theorem exists_generator_eq_u3Generator {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g : ThirdUnits hg₁ hg₂}
    (hg : Subgroup.zpowers g = ⊤) :
    ∃ (g₃ : (ZMod n.totient.totient)ˣ) (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃),
      g = u3Generator hg₁ hg₂ hg₃ := by
  let _ : NeZero n.totient := neZero_totient
  let _ : NeZero n.totient.totient := neZero_totient
  refine ⟨dlogUnit hg₂ g.isPrimitiveRoot_snd, ?_, ?_⟩
  · rw [isPrimitiveRootUnit_def, ← thirdUnitsMulEquivUnits_apply hg₁ hg₂]
    change Subgroup.zpowers ((thirdUnitsMulEquivUnits hg₁ hg₂).toMonoidHom g) = ⊤
    rw [← MonoidHom.map_zpowers, hg, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact (thirdUnitsMulEquivUnits hg₁ hg₂).surjective
  · ext
    rw [u3Generator_val, pow_val_dlogUnit, pow_val_dlogUnit]

/-- A generator `g` of `PaperLib.ZMod.ThirdUnits hg₁ hg₂` has unit iterated discrete logarithm
`thirdDlog hg₁ hg₂ hg₃ g` and satisfies
`g = u3Generator hg₁ hg₂ hg₃ ^ (thirdDlog hg₁ hg₂ hg₃ g).val`. -/
theorem isUnit_thirdDlog_of_zpowers_eq_top {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃) {g : ThirdUnits hg₁ hg₂}
    (hg : Subgroup.zpowers g = ⊤) :
    IsUnit (thirdDlog hg₁ hg₂ hg₃ g) ∧
      g = u3Generator hg₁ hg₂ hg₃ ^ (thirdDlog hg₁ hg₂ hg₃ g).val := by
  let _ : NeZero n.totient := neZero_totient
  let _ : NeZero n.totient.totient := neZero_totient
  let _ : NeZero n.totient.totient.totient := neZero_totient
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top (u3Generator hg₁ hg₂ hg₃))
  have hdr : thirdDlog hg₁ hg₂ hg₃ g * (r : ZMod n.totient.totient.totient) = 1 := by
    have h := congrArg (thirdDlog hg₁ hg₂ hg₃) hr
    rw [thirdDlog_zpow, thirdDlog_u3Generator, mul_comm] at h
    exact h
  refine ⟨isUnit_iff_exists_inv.mpr ⟨_, hdr⟩, ?_⟩
  apply thirdDlog_injective hg₁ hg₂ hg₃
  rw [thirdDlog_pow, thirdDlog_u3Generator, mul_one, ZMod.natCast_zmod_val]

private lemma zmod_eq_one_of_isUnit_of_le_two {m : ℕ} (hm0 : 0 < m) (hm2 : m ≤ 2)
    {x : ZMod m} (hx : IsUnit x) : x = 1 := by
  have h12 : m = 1 ∨ m = 2 := by omega
  rcases h12 with rfl | rfl
  · exact Subsingleton.elim _ _
  · revert x hx
    decide

/-- When `n.totient.totient.totient ≤ 2`, every generator `g` of `PaperLib.ZMod.ThirdUnits hg₁ hg₂`
has iterated discrete logarithm `1` and equals `PaperLib.ZMod.u3Generator hg₁ hg₂ hg₃`. -/
theorem thirdDlog_eq_one_of_zpowers_eq_top_of_totient_le_two {n : ℕ} [NeZero n]
    {g₁ : (ZMod n)ˣ} (hg₁ : IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : IsPrimitiveRootUnit n.totient.totient g₃)
    (hle : n.totient.totient.totient ≤ 2) {g : ThirdUnits hg₁ hg₂}
    (hg : Subgroup.zpowers g = ⊤) :
    thirdDlog hg₁ hg₂ hg₃ g = 1 ∧ g = u3Generator hg₁ hg₂ hg₃ := by
  have hpos : 0 < n.totient.totient.totient :=
    Nat.totient_pos.mpr (Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n)))
  obtain ⟨hunit, _⟩ := isUnit_thirdDlog_of_zpowers_eq_top hg₁ hg₂ hg₃ hg
  have hk : thirdDlog hg₁ hg₂ hg₃ g = 1 :=
    zmod_eq_one_of_isUnit_of_le_two hpos hle hunit
  exact ⟨hk, thirdDlog_injective hg₁ hg₂ hg₃ (hk.trans (thirdDlog_u3Generator hg₁ hg₂ hg₃).symm)⟩

/-! ### 4. Cyclicity of Three-Smooth Totient Towers -/

private lemma totient_two_mul_three_pow (α : ℕ) : (2 * 3 ^ α).totient = (3 ^ α).totient := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr (by decide : Odd 3).pow),
    show Nat.totient 2 = 1 from rfl, one_mul]

/-- For every `0 < α`, the unit group `(ZMod (3 ^ α))ˣ` is cyclic. -/
theorem isCyclic_units_three_pow (α : ℕ) (hα : 0 < α) : IsCyclic (ZMod (3 ^ α))ˣ := by
  rcases α with _ | α
  · omega
  · exact isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) (α + 1)

/-- For every `0 < α`, the unit group `(ZMod (3 ^ α).totient)ˣ` is cyclic. -/
theorem isCyclic_units_totient_three_pow (α : ℕ) (hα : 0 < α) :
    IsCyclic (ZMod (3 ^ α).totient)ˣ := by
  rw [Nat.totient_prime_pow Nat.prime_three hα, mul_comm, show 3 - 1 = 2 from rfl,
    isCyclic_units_two_mul_iff_of_odd _ (by decide : Odd 3).pow]
  exact isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) (α - 1)

/-- For every `0 < α`, the unit group `(ZMod (3 ^ α).totient.totient)ˣ` is cyclic. -/
theorem isCyclic_units_totient_totient_three_pow (α : ℕ) (hα : 0 < α) :
    IsCyclic (ZMod (3 ^ α).totient.totient)ˣ := by
  obtain rfl | hα2 : α = 1 ∨ 2 ≤ α := by omega
  · have h1 : Nat.totient (Nat.totient (3 ^ 1)) = 1 := rfl
    rw [h1]
    exact isCyclic_units_one
  · rw [Nat.totient_prime_pow Nat.prime_three hα, mul_comm, show 3 - 1 = 2 from rfl,
      totient_two_mul_three_pow]
    exact isCyclic_units_totient_three_pow (α - 1) (by omega)

/-- For every `0 < α`, the unit group `(ZMod (2 * 3 ^ α))ˣ` is cyclic. -/
theorem isCyclic_units_two_mul_three_pow (α : ℕ) (hα : 0 < α) :
    IsCyclic (ZMod (2 * 3 ^ α))ˣ := by
  rw [isCyclic_units_two_mul_iff_of_odd _ (by decide : Odd 3).pow]
  exact isCyclic_units_three_pow α hα

/-- For every `0 < α`, the unit group `(ZMod (2 * 3 ^ α).totient)ˣ` is cyclic. -/
theorem isCyclic_units_totient_two_mul_three_pow (α : ℕ) (hα : 0 < α) :
    IsCyclic (ZMod (2 * 3 ^ α).totient)ˣ := by
  rw [totient_two_mul_three_pow]
  exact isCyclic_units_totient_three_pow α hα

/-- For every `0 < α`, the unit group `(ZMod (2 * 3 ^ α).totient.totient)ˣ` is cyclic. -/
theorem isCyclic_units_totient_totient_two_mul_three_pow (α : ℕ) (hα : 0 < α) :
    IsCyclic (ZMod (2 * 3 ^ α).totient.totient)ˣ := by
  rw [totient_two_mul_three_pow]
  exact isCyclic_units_totient_totient_three_pow α hα

/-! ### 5. Concrete Benchmarks -/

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

/-- Benchmark for `n = 11`: `2`, `3`, and `3` are primitive root units modulo `11`, `10`, and `4`,
`ThirdUnits` has cardinality `φ(φ(φ(11))) = 2` and is cyclic, and `u3Generator` has value `7`
modulo `11`. -/
theorem thirdUnits_eleven_benchmark :
    ∃ (g₁ : (ZMod 11)ˣ) (hg₁ : IsPrimitiveRootUnit 11 g₁)
      (g₂ : (ZMod (11).totient)ˣ) (hg₂ : IsPrimitiveRootUnit (11).totient g₂)
      (g₃ : (ZMod (11).totient.totient)ˣ)
      (hg₃ : IsPrimitiveRootUnit (11).totient.totient g₃),
      Fintype.card (ThirdUnits hg₁ hg₂) = 2 ∧ IsCyclic (ThirdUnits hg₁ hg₂) ∧
        ((u3Generator hg₁ hg₂ hg₃ : ThirdUnits hg₁ hg₂) : ZMod 11) = 7 := by
  let g₁ : (ZMod 11)ˣ := unitOfCoprime 2 (by decide)
  let g₂ : (ZMod (11).totient)ˣ := unitOfCoprime 3 (by decide)
  let g₃ : (ZMod (11).totient.totient)ˣ := unitOfCoprime 3 (by decide)
  have hg₁ : IsPrimitiveRootUnit 11 g₁ :=
    isPrimitiveRootUnit_of_pow_eq_one g₁ (by decide) (by decide)
  have hg₂ : IsPrimitiveRootUnit (11).totient g₂ :=
    isPrimitiveRootUnit_of_pow_eq_one g₂ (by decide) (by decide)
  have hg₃ : IsPrimitiveRootUnit (11).totient.totient g₃ :=
    isPrimitiveRootUnit_of_pow_eq_one g₃ (by decide) (by decide)
  refine ⟨g₁, hg₁, g₂, hg₂, g₃, hg₃, ?_, ?_, ?_⟩
  · simp only [card_thirdUnits]
    decide
  · rw [isCyclic_thirdUnits_iff]
    exact isCyclic_units_four
  · dsimp only
    rw [u3Generator_val]
    decide

/-- Benchmark for `n = 81`: `2`, `5`, and `5` are primitive root units modulo `81`, `54`, and `18`,
`ThirdUnits` has cardinality `φ(φ(φ(81))) = 6` and is cyclic, and `u3Generator` has value `50`
modulo `81`. -/
theorem thirdUnits_eighty_one_benchmark :
    ∃ (g₁ : (ZMod 81)ˣ) (hg₁ : IsPrimitiveRootUnit 81 g₁)
      (g₂ : (ZMod (81).totient)ˣ) (hg₂ : IsPrimitiveRootUnit (81).totient g₂)
      (g₃ : (ZMod (81).totient.totient)ˣ)
      (hg₃ : IsPrimitiveRootUnit (81).totient.totient g₃),
      Fintype.card (ThirdUnits hg₁ hg₂) = 6 ∧ IsCyclic (ThirdUnits hg₁ hg₂) ∧
        ((u3Generator hg₁ hg₂ hg₃ : ThirdUnits hg₁ hg₂) : ZMod 81) = 50 := by
  let g₁ : (ZMod 81)ˣ := unitOfCoprime 2 (by decide)
  let g₂ : (ZMod (81).totient)ˣ := unitOfCoprime 5 (by decide)
  let g₃ : (ZMod (81).totient.totient)ˣ := unitOfCoprime 5 (by decide)
  have hg₁ : IsPrimitiveRootUnit 81 g₁ :=
    isPrimitiveRootUnit_of_pow_eq_one g₁ (by decide) (by decide)
  have hg₂ : IsPrimitiveRootUnit (81).totient g₂ :=
    isPrimitiveRootUnit_of_pow_eq_one g₂ (by decide) (by decide)
  have hg₃ : IsPrimitiveRootUnit (81).totient.totient g₃ :=
    isPrimitiveRootUnit_of_pow_eq_one g₃ (by decide) (by decide)
  refine ⟨g₁, hg₁, g₂, hg₂, g₃, hg₃, ?_, ?_, ?_⟩
  · simp only [card_thirdUnits]
    decide
  · rw [isCyclic_thirdUnits_iff, show Nat.totient (Nat.totient 81) = 2 * 3 ^ 2 from rfl,
      isCyclic_units_two_mul_iff_of_odd _ (by decide : Odd (3 ^ 2))]
    exact isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) 2
  · dsimp only
    rw [u3Generator_val]
    decide

end Benchmarks

end PaperLib.ZMod
