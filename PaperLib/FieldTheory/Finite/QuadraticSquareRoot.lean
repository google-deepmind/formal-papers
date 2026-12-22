module

public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Square Roots in Even-Degree Finite Field Extensions and Quadratic Quotient Algebras

This module develops reusable infrastructure for square roots in even-degree extensions of finite
fields, chosen square roots in fields, conditional quadratic target Galois fields, and canonical
degree-at-most-one representations in monic quadratic `AdjoinRoot` algebras:

1. **Universal square roots in even-degree finite field extensions
   (`FiniteField.isSquare_algebraMap_of_two_dvd_finrank`,
   `FiniteField.isSquare_ringHom_of_natCard_eq_pow`,
   `GaloisField.isSquare_intCast_two_mul`, `GaloisField.isSquare_ringHom_two_mul`)**:
   whenever `E / K` is an extension of finite fields with `2 ∣ Module.finrank K E`, every element
   of `K` becomes a square in `E`. In characteristic `2`, every element of `E` is already a square;
   when `Nat.card E = q ^ (2 * m)` is odd (`q = Nat.card K`), the factorization
   `q ^ (2 * m) - 1 = (q ^ m - 1) * (q ^ m + 1)` yields `(q - 1) ∣ (Nat.card E / 2)`, so every
   nonzero `x : K` satisfies `(algebraMap K E x) ^ (Nat.card E / 2) = 1`, contradicting Euler's
   criterion `TauCeti.FiniteField.pow_card_div_two_eq_neg_one` for nonsquares. This specializes to
   integer and natural casts in any even-degree `ZMod p`-algebra and in `GaloisField p (2 * l)`, as
   well as to arbitrary ring homomorphisms `GaloisField p l →+* GaloisField p (2 * l)`.
2. **Chosen square roots and conditional quadratic target fields (`FiniteField.fieldSqrt`,
   `FiniteField.QuadTargetField`)**:
   over any field `F`, `FiniteField.fieldSqrt x` selects a square root of `x` when `IsSquare x` and
   defaults to `0` otherwise, with a complete API (`fieldSqrt_sq`, `fieldSqrt_mul_self`,
   `fieldSqrt_zero`, `fieldSqrt_eq_zero_of_not_isSquare`, `fieldSqrt_ne_zero_iff`,
   `fieldSqrt_eq_or_eq_neg`, `isSquare_iff_fieldSqrt_sq_eq`). Given a prime `p`, exponent `l`, and
   decidable proposition `P`, `FiniteField.QuadTargetField p l P` packages the conditional finite
   field `GaloisField p (if P then l else 2 * l)` with canonical `Field`, `Finite`, `CharP`, and
   `Algebra (ZMod p)` instances, branch ring equivalences `equivOfPos` and `equivOfNeg`, exact
   cardinality and degree formulas, and conditional squareness transfer
   (`isSquare_intCast_of_imp`, `isSquare_natCast_of_imp`, `isSquare_neg_natCast_of_imp`).
3. **Degree-at-most-one representations in monic quadratic `AdjoinRoot` algebras
   (`AdjoinRoot.algebraMap_eq_zero_iff`, `AdjoinRoot.existsUnique_linear_rep`)**:
   over any commutative ring `K`, if `f : K[X]` is monic with `0 < f.natDegree`, then
   `algebraMap K (AdjoinRoot f) a = 0 ↔ a = 0`. When `f.natDegree = 2`, the power basis
   `{1, AdjoinRoot.root f}` yields a unique representation `a + b * AdjoinRoot.root f` for every
   element of `AdjoinRoot f`, with coordinate uniqueness (`linear_rep_eq_iff`,
   `linear_rep_eq_zero_iff`) and irrationality of the adjoined root over nontrivial base rings
   (`root_notMem_range_algebraMap`).
4. **Concrete `[Nontrivial]` witnesses**:
   verifies `¬ IsSquare (2 : ZMod 3)`, `IsSquare (2 : GaloisField 3 2)`, squaring and nonvanishing
   of `fieldSqrt (2 : GaloisField 3 2)`, both branches of `QuadTargetField 3 1` (cardinalities `9`
   and `3`), and `AdjoinRoot.root (X ^ 2 + 1) ∉ Set.range (algebraMap (ZMod 3) _)`.

## Main declarations

* `FiniteField.isSquare_algebraMap_of_two_dvd_finrank`,
  `FiniteField.isSquare_ringHom_of_natCard_eq_pow`,
  `FiniteField.isSquare_intCast_of_two_dvd_finrank`,
  `FiniteField.isSquare_natCast_of_two_dvd_finrank`,
  `FiniteField.isSquare_neg_natCast_of_two_dvd_finrank`: every element of the base field (and every
  integer or natural cast) is a square in any even-degree finite field extension.
* `GaloisField.isSquare_intCast_two_mul`, `GaloisField.isSquare_natCast_two_mul`,
  `GaloisField.isSquare_neg_natCast_two_mul`, `GaloisField.isSquare_ringHom_two_mul`:
  specializations to `GaloisField p (2 * l)` for `0 < l`.
* `FiniteField.fieldSqrt`, `FiniteField.fieldSqrt_def`, `FiniteField.fieldSqrt_mul_self`,
  `FiniteField.fieldSqrt_sq`, `FiniteField.fieldSqrt_zero`,
  `FiniteField.fieldSqrt_eq_zero_of_not_isSquare`, `FiniteField.fieldSqrt_ne_zero_iff`,
  `FiniteField.fieldSqrt_eq_or_eq_neg`, `FiniteField.isSquare_iff_fieldSqrt_sq_eq`: chosen field
  square root and its algebraic API.
* `FiniteField.QuadTargetField`, `FiniteField.QuadTargetField.equivOfPos`,
  `FiniteField.QuadTargetField.equivOfNeg`, `FiniteField.QuadTargetField.natCard_of_pos`,
  `FiniteField.QuadTargetField.natCard_of_neg`,
  `FiniteField.QuadTargetField.isSquare_intCast_of_imp`,
  `FiniteField.QuadTargetField.isSquare_natCast_of_imp`,
  `FiniteField.QuadTargetField.isSquare_neg_natCast_of_imp`: conditional quadratic target finite
  field, branch equivalences, cardinalities, and squareness transfer.
* `AdjoinRoot.algebraMap_eq_zero_iff`, `AdjoinRoot.linear_rep_eq_iff`,
  `AdjoinRoot.linear_rep_eq_zero_iff`, `AdjoinRoot.existsUnique_linear_rep`,
  `AdjoinRoot.root_notMem_range_algebraMap`: injectivity of `algebraMap` and unique linear
  representation in monic quadratic `AdjoinRoot` algebras.

## References

* Will Burstein, *Group Action Approaches in Erdos Quotient Set Problem*, arXiv:2402.17141
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### 1. Universal Square Roots in Even-Degree Finite Field Extensions -/

namespace FiniteField

private lemma sub_one_dvd_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    q - 1 ∣ q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨q * r + 1, ?_⟩
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    have h2 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q (by omega)
    zify [h1, hq, h2] at hr ⊢
    calc
      (q : ℤ) ^ (n + 1) - 1 = q * (q ^ n - 1) + (q - 1) := by ring
      _ = q * ((q - 1) * r) + (q - 1) := by rw [hr]
      _ = (q - 1) * (q * r + 1) := by ring

private lemma sub_one_dvd_pow_two_mul_div_two {q m : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hodd : Odd (q ^ (2 * m))) :
    q - 1 ∣ q ^ (2 * m) / 2 := by
  have hodd_q : Odd q := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    exact (Nat.not_even_iff_odd.mpr hodd) (h.pow_of_ne_zero (by omega))
  have hodd_qm : Odd (q ^ m) := hodd_q.pow
  have h2_dvd : 2 ∣ q ^ m + 1 := by
    rcases hodd_qm with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hq_dvd : q - 1 ∣ q ^ m - 1 := sub_one_dvd_pow_sub_one (by omega) m
  rcases hq_dvd with ⟨s, hs⟩
  rcases h2_dvd with ⟨k, hk⟩
  have h1_le_qm : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hprod : q ^ (2 * m) - 1 = (q ^ m - 1) * (q ^ m + 1) := by
    have hmul : (q ^ m - 1) * (q ^ m + 1) + 1 = q ^ (2 * m) := by
      zify [h1_le_qm]
      ring
    omega
  have hhalf : 2 * (q ^ (2 * m) / 2) = q ^ (2 * m) - 1 := by
    rcases hodd with ⟨t, ht⟩
    omega
  refine ⟨s * k, ?_⟩
  have hmul2 : 2 * (q ^ (2 * m) / 2) = 2 * ((q - 1) * (s * k)) := by
    calc
      2 * (q ^ (2 * m) / 2) = q ^ (2 * m) - 1 := hhalf
      _ = (q ^ m - 1) * (q ^ m + 1) := hprod
      _ = (q - 1) * s * (2 * k) := by rw [hs, hk]
      _ = 2 * ((q - 1) * (s * k)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul2

/-- In any even-degree extension `E / K` of finite fields (`2 ∣ Module.finrank K E`), every element
of `K` becomes a square in `E`. -/
theorem isSquare_algebraMap_of_two_dvd_finrank {K E : Type*} [Field K]
    [Field E] [Finite E] [Algebra K E] (h : 2 ∣ Module.finrank K E) (x : K) :
    IsSquare (algebraMap K E x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    exact IsSquare.zero
  by_contra hns
  have : Finite K := Finite.of_injective _ (algebraMap K E).injective
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  have hodd : Odd (Nat.card E) := TauCeti.FiniteField.odd_card_of_not_isSquare hns
  have hneg : (algebraMap K E x) ^ (Nat.card E / 2) = -1 :=
    TauCeti.FiniteField.pow_card_div_two_eq_neg_one hns
  have hchar : ringChar E ≠ 2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd
  have hne : (-1 : E) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  have hcardE : Nat.card E = Nat.card K ^ Module.finrank K E :=
    Module.natCard_eq_pow_finrank (K := K) (V := E)
  rcases h with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    have hpos : 0 < Module.finrank K E := Module.finrank_pos
    omega
  rw [hm] at hcardE
  have hodd_pow : Odd (Nat.card K ^ (2 * m)) := hcardE ▸ hodd
  obtain ⟨t, ht⟩ := sub_one_dvd_pow_two_mul_div_two (Finite.one_lt_card (α := K)) hm_pos hodd_pow
  have hone : (algebraMap K E x) ^ (Nat.card E / 2) = 1 := by
    rw [hcardE, ht, pow_mul, ← map_pow]
    have hflt : x ^ (Nat.card K - 1) = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    rw [hflt, map_one, one_pow]
  exact hne (hneg.symm.trans hone)

/-- If `f : K →+* E` is a ring homomorphism into a finite field `E` with
`Nat.card E = Nat.card K ^ d` for an even natural number `d`, then `f x` is a square in `E` for
every `x : K`. -/
theorem isSquare_ringHom_of_natCard_eq_pow {K E : Type*} [Field K] [Field E] [Finite E]
    (f : K →+* E) {d : ℕ} (hd : 2 ∣ d) (hcard : Nat.card E = Nat.card K ^ d) (x : K) :
    IsSquare (f x) := by
  have : Finite K := Finite.of_injective _ f.injective
  algebraize [f]
  have hfinrank : Module.finrank K E = d := by
    have hpow : Nat.card K ^ Module.finrank K E = Nat.card K ^ d :=
      (Module.natCard_eq_pow_finrank (K := K) (V := E)).symm.trans hcard
    exact Nat.pow_right_injective (Finite.one_lt_card (α := K)) hpow
  exact isSquare_algebraMap_of_two_dvd_finrank (K := K) (E := E) (hfinrank ▸ hd) x

/-- Every integer cast is a square in any finite field `E` of even degree over `ZMod p`. -/
theorem isSquare_intCast_of_two_dvd_finrank {E : Type*} [Field E] [Finite E]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    (h : 2 ∣ Module.finrank (ZMod p) E) (z : ℤ) :
    IsSquare (z : E) := by
  simpa only [map_intCast] using isSquare_algebraMap_of_two_dvd_finrank h (z : ZMod p)

/-- Every natural number cast is a square in any finite field `E` of even degree over `ZMod p`. -/
theorem isSquare_natCast_of_two_dvd_finrank {E : Type*} [Field E] [Finite E]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    (h : 2 ∣ Module.finrank (ZMod p) E) (n : ℕ) :
    IsSquare (n : E) := by
  simpa only [map_natCast] using isSquare_algebraMap_of_two_dvd_finrank h (n : ZMod p)

/-- Every negated natural number cast is a square in any finite field `E` of even degree over
`ZMod p`. -/
theorem isSquare_neg_natCast_of_two_dvd_finrank {E : Type*} [Field E] [Finite E]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    (h : 2 ∣ Module.finrank (ZMod p) E) (n : ℕ) :
    IsSquare (-(n : E)) := by
  simpa only [Int.cast_neg, Int.cast_natCast] using
    isSquare_intCast_of_two_dvd_finrank p h (-(n : ℤ))

end FiniteField

namespace GaloisField

/-- Every integer cast is a square in `GaloisField p (2 * l)` for `0 < l`. -/
theorem isSquare_intCast_two_mul (p l : ℕ) [Fact p.Prime] (hl : 0 < l) (z : ℤ) :
    IsSquare (z : GaloisField p (2 * l)) := by
  have hfin : Module.finrank (ZMod p) (GaloisField p (2 * l)) = 2 * l :=
    GaloisField.finrank p (by omega)
  exact FiniteField.isSquare_intCast_of_two_dvd_finrank p ⟨l, hfin⟩ z

/-- Every natural number cast is a square in `GaloisField p (2 * l)` for `0 < l`. -/
theorem isSquare_natCast_two_mul (p l : ℕ) [Fact p.Prime] (hl : 0 < l) (n : ℕ) :
    IsSquare (n : GaloisField p (2 * l)) := by
  simpa only [Int.cast_natCast] using isSquare_intCast_two_mul p l hl (n : ℤ)

/-- Every negated natural number cast is a square in `GaloisField p (2 * l)` for `0 < l`. -/
theorem isSquare_neg_natCast_two_mul (p l : ℕ) [Fact p.Prime] (hl : 0 < l) (n : ℕ) :
    IsSquare (-(n : GaloisField p (2 * l))) := by
  simpa only [Int.cast_neg, Int.cast_natCast] using isSquare_intCast_two_mul p l hl (-(n : ℤ))

/-- For any ring homomorphism `f : GaloisField p l →+* GaloisField p (2 * l)` with `0 < l`, every
element in the image of `f` is a square in `GaloisField p (2 * l)`. -/
theorem isSquare_ringHom_two_mul {p l : ℕ} [Fact p.Prime] (hl : 0 < l)
    (f : GaloisField p l →+* GaloisField p (2 * l)) (x : GaloisField p l) :
    IsSquare (f x) := by
  have hcard :
      Nat.card (GaloisField p (2 * l)) = Nat.card (GaloisField p l) ^ 2 := by
    rw [GaloisField.card p (2 * l) (by omega), GaloisField.card p l hl.ne', ← pow_mul, mul_comm]
  exact FiniteField.isSquare_ringHom_of_natCard_eq_pow f dvd_rfl hcard x

end GaloisField

/-! ### 2. Chosen Square Root and Conditional Quadratic Target Field -/

namespace FiniteField

section FieldSqrt

variable {F : Type*} [Field F]

/-- Chosen square root in a field `F`: returns an element `r` with `r * r = x` whenever
`IsSquare x`, and defaults to `0` when `x` is not a square. -/
noncomputable def fieldSqrt (x : F) : F :=
  @dite F (IsSquare x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `FiniteField.fieldSqrt`. -/
theorem fieldSqrt_def (x : F) :
    fieldSqrt x =
      @dite F (IsSquare x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- Multiplying `fieldSqrt x` by itself recovers `x` whenever `IsSquare x`. -/
theorem fieldSqrt_mul_self {x : F} (hx : IsSquare x) :
    fieldSqrt x * fieldSqrt x = x := by
  rw [fieldSqrt_def, dite_eq_left hx]
  exact hx.choose_spec.symm

/-- Squaring `fieldSqrt x` recovers `x` whenever `IsSquare x`. -/
theorem fieldSqrt_sq {x : F} (hx : IsSquare x) :
    fieldSqrt x ^ 2 = x := by
  rw [sq, fieldSqrt_mul_self hx]

/-- The chosen square root of `0` is `0`. -/
@[simp, grind =]
theorem fieldSqrt_zero : fieldSqrt (0 : F) = 0 := by
  have h := fieldSqrt_mul_self (IsSquare.zero (α := F))
  exact mul_self_eq_zero.mp h

/-- For a nonsquare `x`, `fieldSqrt x` defaults to `0`. -/
theorem fieldSqrt_eq_zero_of_not_isSquare {x : F} (hx : ¬ IsSquare x) :
    fieldSqrt x = 0 := by
  rw [fieldSqrt_def, dite_eq_right hx]

/-- For a square `x`, `fieldSqrt x = 0` if and only if `x = 0`. -/
theorem fieldSqrt_eq_zero_iff {x : F} (hx : IsSquare x) :
    fieldSqrt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← fieldSqrt_sq hx, h, zero_pow two_ne_zero]
  · rintro rfl
    exact fieldSqrt_zero

/-- For a square `x`, `fieldSqrt x ≠ 0` if and only if `x ≠ 0`. -/
theorem fieldSqrt_ne_zero_iff {x : F} (hx : IsSquare x) :
    fieldSqrt x ≠ 0 ↔ x ≠ 0 :=
  (fieldSqrt_eq_zero_iff hx).not

/-- If `y ^ 2 = x`, then `fieldSqrt x` equals `y` or `-y`. -/
theorem fieldSqrt_eq_or_eq_neg {x y : F} (hy : y ^ 2 = x) :
    fieldSqrt x = y ∨ fieldSqrt x = -y := by
  have hx : IsSquare x := ⟨y, by rw [← sq, hy]⟩
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ((fieldSqrt_sq hx).trans hy.symm)

/-- An element `x : F` is a square if and only if `fieldSqrt x ^ 2 = x`. -/
theorem isSquare_iff_fieldSqrt_sq_eq {x : F} :
    IsSquare x ↔ fieldSqrt x ^ 2 = x := by
  constructor
  · exact fieldSqrt_sq
  · intro h
    exact ⟨fieldSqrt x, by rw [← sq, h]⟩

end FieldSqrt

section QuadTargetField

/-- Conditional finite field equal to `GaloisField p l` when `P` holds and
`GaloisField p (2 * l)` otherwise. -/
def QuadTargetField (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] : Type :=
  GaloisField p (if P then l else 2 * l)

/-- Definitional characterization of `FiniteField.QuadTargetField`. -/
theorem QuadTargetField_def (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] :
    QuadTargetField p l P = GaloisField p (if P then l else 2 * l) := by
  rfl

namespace QuadTargetField

private noncomputable def galoisFieldEquivOfEq {p m n : ℕ} [Fact p.Prime] (h : m = n) :
    GaloisField p m ≃+* GaloisField p n :=
  h ▸ RingEquiv.refl (GaloisField p m)

/-- `QuadTargetField p l P` is inhabited. -/
noncomputable instance instInhabited (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] :
    Inhabited (QuadTargetField p l P) :=
  inferInstanceAs (Inhabited (GaloisField p (if P then l else 2 * l)))

/-- Field structure on `QuadTargetField p l P`. -/
noncomputable instance instField (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] :
    Field (QuadTargetField p l P) :=
  inferInstanceAs (Field (GaloisField p (if P then l else 2 * l)))

/-- Finiteness of `QuadTargetField p l P`. -/
instance instFinite (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] :
    Finite (QuadTargetField p l P) :=
  inferInstanceAs (Finite (GaloisField p (if P then l else 2 * l)))

/-- Characteristic `p` of `QuadTargetField p l P`. -/
instance instCharP (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] :
    CharP (QuadTargetField p l P) p :=
  inferInstanceAs (CharP (GaloisField p (if P then l else 2 * l)) p)

/-- Canonical `ZMod p`-algebra structure on `QuadTargetField p l P`. -/
noncomputable instance instAlgebraZMod (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] :
    Algebra (ZMod p) (QuadTargetField p l P) :=
  inferInstanceAs (Algebra (ZMod p) (GaloisField p (if P then l else 2 * l)))

/-- `QuadTargetField p l P` is finite-dimensional over `ZMod p`. -/
instance instFiniteDimensionalZMod (p l : ℕ) [Fact p.Prime] (P : Prop) [Decidable P] :
    Module.Finite (ZMod p) (QuadTargetField p l P) :=
  inferInstanceAs (Module.Finite (ZMod p) (GaloisField p (if P then l else 2 * l)))

/-- Canonical ring isomorphism `QuadTargetField p l P ≃+* GaloisField p l` when `P` holds. -/
noncomputable def equivOfPos (p l : ℕ) [Fact p.Prime] {P : Prop} [Decidable P] (hP : P) :
    QuadTargetField p l P ≃+* GaloisField p l :=
  galoisFieldEquivOfEq (ite_eq_left hP)

/-- Canonical ring isomorphism `QuadTargetField p l P ≃+* GaloisField p (2 * l)` when `¬ P`. -/
noncomputable def equivOfNeg (p l : ℕ) [Fact p.Prime] {P : Prop} [Decidable P] (hP : ¬ P) :
    QuadTargetField p l P ≃+* GaloisField p (2 * l) :=
  galoisFieldEquivOfEq (ite_eq_right hP)

/-- Degree of `QuadTargetField p l P` over `ZMod p` when `0 < l`. -/
theorem finrank (p l : ℕ) [Fact p.Prime] (hl : 0 < l) (P : Prop) [Decidable P] :
    Module.finrank (ZMod p) (QuadTargetField p l P) = if P then l else 2 * l := by
  have hne : (if P then l else 2 * l) ≠ 0 := by
    split_ifs <;> omega
  exact GaloisField.finrank p hne

/-- When `P` holds and `0 < l`, `QuadTargetField p l P` has degree `l` over `ZMod p`. -/
@[simp]
theorem finrank_of_pos (p l : ℕ) [Fact p.Prime] (hl : 0 < l) {P : Prop} [Decidable P]
    (hP : P) :
    Module.finrank (ZMod p) (QuadTargetField p l P) = l := by
  rw [finrank p l hl P, ite_eq_left hP]

/-- When `¬ P` and `0 < l`, `QuadTargetField p l P` has degree `2 * l` over `ZMod p`. -/
@[simp]
theorem finrank_of_neg (p l : ℕ) [Fact p.Prime] (hl : 0 < l) {P : Prop} [Decidable P]
    (hP : ¬ P) :
    Module.finrank (ZMod p) (QuadTargetField p l P) = 2 * l := by
  rw [finrank p l hl P, ite_eq_right hP]

/-- Cardinality of `QuadTargetField p l P` when `0 < l`. -/
theorem natCard (p l : ℕ) [Fact p.Prime] (hl : 0 < l) (P : Prop) [Decidable P] :
    Nat.card (QuadTargetField p l P) = if P then p ^ l else p ^ (2 * l) := by
  have hne : (if P then l else 2 * l) ≠ 0 := by
    split_ifs <;> omega
  change Nat.card (GaloisField p (if P then l else 2 * l)) = _
  rw [GaloisField.card p _ hne]
  split_ifs <;> rfl

/-- When `P` holds and `0 < l`, `QuadTargetField p l P` has cardinality `p ^ l`. -/
@[simp]
theorem natCard_of_pos (p l : ℕ) [Fact p.Prime] (hl : 0 < l) {P : Prop} [Decidable P]
    (hP : P) :
    Nat.card (QuadTargetField p l P) = p ^ l := by
  rw [natCard p l hl P, ite_eq_left hP]

/-- When `¬ P` and `0 < l`, `QuadTargetField p l P` has cardinality `p ^ (2 * l)`. -/
@[simp]
theorem natCard_of_neg (p l : ℕ) [Fact p.Prime] (hl : 0 < l) {P : Prop} [Decidable P]
    (hP : ¬ P) :
    Nat.card (QuadTargetField p l P) = p ^ (2 * l) := by
  rw [natCard p l hl P, ite_eq_right hP]

/-- If `P` implies that `(z : GaloisField p l)` is a square, then `(z : QuadTargetField p l P)` is
unconditionally a square (provided `0 < l`). -/
theorem isSquare_intCast_of_imp (p l : ℕ) [Fact p.Prime] (hl : 0 < l) {P : Prop} [Decidable P]
    (z : ℤ) (hP : P → IsSquare (z : GaloisField p l)) :
    IsSquare (z : QuadTargetField p l P) := by
  by_cases h : P
  · simpa only [map_intCast] using (hP h).map (equivOfPos p l h).symm
  · simpa only [map_intCast] using
      (GaloisField.isSquare_intCast_two_mul p l hl z).map (equivOfNeg p l h).symm

/-- If `P` implies that `(n : GaloisField p l)` is a square, then `(n : QuadTargetField p l P)` is
unconditionally a square (provided `0 < l`). -/
theorem isSquare_natCast_of_imp (p l : ℕ) [Fact p.Prime] (hl : 0 < l) {P : Prop} [Decidable P]
    (n : ℕ) (hP : P → IsSquare (n : GaloisField p l)) :
    IsSquare (n : QuadTargetField p l P) := by
  simpa only [Int.cast_natCast] using
    isSquare_intCast_of_imp p l hl (n : ℤ) (by simpa only [Int.cast_natCast] using hP)

/-- If `P` implies that `-(n : GaloisField p l)` is a square, then `-(n : QuadTargetField p l P)`
is unconditionally a square (provided `0 < l`). -/
theorem isSquare_neg_natCast_of_imp (p l : ℕ) [Fact p.Prime] (hl : 0 < l) {P : Prop} [Decidable P]
    (n : ℕ) (hP : P → IsSquare (-(n : GaloisField p l))) :
    IsSquare (-(n : QuadTargetField p l P)) := by
  simpa only [Int.cast_neg, Int.cast_natCast] using
    isSquare_intCast_of_imp p l hl (-(n : ℤ))
      (by simpa only [Int.cast_neg, Int.cast_natCast] using hP)

end QuadTargetField

end QuadTargetField

end FiniteField

/-! ### 3. Degree-at-Most-One Representation in Quadratic `AdjoinRoot` Algebras -/

namespace AdjoinRoot

section QuadraticRep

variable {K : Type*} [CommRing K]

/-- For a monic polynomial `f : K[X]` of positive degree, `algebraMap K (AdjoinRoot f)` has
trivial kernel: `algebraMap K (AdjoinRoot f) a = 0 ↔ a = 0`. -/
theorem algebraMap_eq_zero_iff {f : K[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) {a : K} :
    algebraMap K (AdjoinRoot f) a = 0 ↔ a = 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hdeg' : 0 < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf0]
    exact Nat.cast_pos.mpr hdeg
  have hinj : Function.Injective (algebraMap K (AdjoinRoot f)) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos hf hdeg'
  exact map_eq_zero_iff (algebraMap K (AdjoinRoot f)) hinj

private lemma linear_rep_eq_of_eq {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = 2)
    {a₁ b₁ a₂ b₂ : K}
    (h : algebraMap K (AdjoinRoot f) a₁ + algebraMap K (AdjoinRoot f) b₁ * AdjoinRoot.root f =
      algebraMap K (AdjoinRoot f) a₂ + algebraMap K (AdjoinRoot f) b₂ * AdjoinRoot.root f) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let pb := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = 2 := by simpa [pb] using hdeg
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let i₁ : Fin pb.dim := ⟨1, by omega⟩
  have hb₀ : pb.basis i₀ = 1 := by
    simp [pb, i₀]
  have hb₁ : pb.basis i₁ = AdjoinRoot.root f := by
    simp [pb, i₁]
  have hi₀₁ : i₀ ≠ i₁ := by
    intro heq
    have : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  have hsmul : ∀ u v : K,
      algebraMap K (AdjoinRoot f) u + algebraMap K (AdjoinRoot f) v * AdjoinRoot.root f =
        u • pb.basis i₀ + v • pb.basis i₁ := by
    intro u v
    rw [hb₀, hb₁, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [hsmul a₁ b₁, hsmul a₂ b₂] at h
  have hrepr := congrArg pb.basis.repr h
  simp only [map_add, map_smul, Module.Basis.repr_self] at hrepr
  have h0 := congrArg (fun g : Fin pb.dim →₀ K ↦ g i₀) hrepr
  have h1 := congrArg (fun g : Fin pb.dim →₀ K ↦ g i₁) hrepr
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi₀₁, Finsupp.single_eq_of_ne hi₀₁.symm,
    mul_one, mul_zero, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- Uniqueness of coordinates in the degree-at-most-one representation over a monic quadratic
`AdjoinRoot` algebra. -/
theorem linear_rep_eq_iff {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = 2)
    {a₁ b₁ a₂ b₂ : K} :
    algebraMap K (AdjoinRoot f) a₁ + algebraMap K (AdjoinRoot f) b₁ * AdjoinRoot.root f =
      algebraMap K (AdjoinRoot f) a₂ + algebraMap K (AdjoinRoot f) b₂ * AdjoinRoot.root f ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · exact linear_rep_eq_of_eq hf hdeg
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A linear combination `a + b * AdjoinRoot.root f` vanishes in `AdjoinRoot f` (for monic
quadratic `f`) if and only if `a = 0` and `b = 0`. -/
theorem linear_rep_eq_zero_iff {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = 2) {a b : K} :
    algebraMap K (AdjoinRoot f) a + algebraMap K (AdjoinRoot f) b * AdjoinRoot.root f = 0 ↔
      a = 0 ∧ b = 0 := by
  simpa only [map_zero, zero_mul, add_zero] using
    linear_rep_eq_iff hf hdeg (a₁ := a) (b₁ := b) (a₂ := 0) (b₂ := 0)

/-- Every element of `AdjoinRoot f` for a monic quadratic polynomial `f : K[X]` admits a unique
representation `algebraMap K (AdjoinRoot f) a + algebraMap K (AdjoinRoot f) b * AdjoinRoot.root f`
with `(a, b) : K × K`. -/
theorem existsUnique_linear_rep {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = 2)
    (x : AdjoinRoot f) :
    ∃! ab : K × K,
      x = algebraMap K (AdjoinRoot f) ab.1 +
        algebraMap K (AdjoinRoot f) ab.2 * AdjoinRoot.root f := by
  let pb := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = 2 := by simpa [pb] using hdeg
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let i₁ : Fin pb.dim := ⟨1, by omega⟩
  have hb₀ : pb.basis i₀ = 1 := by
    simp [pb, i₀]
  have hb₁ : pb.basis i₁ = AdjoinRoot.root f := by
    simp [pb, i₁]
  have hrep : x = algebraMap K (AdjoinRoot f) (pb.basis.repr x i₀) +
      algebraMap K (AdjoinRoot f) (pb.basis.repr x i₁) * AdjoinRoot.root f := by
    calc
      x = ∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i := (pb.basis.sum_repr x).symm
      _ = ∑ j : Fin 2,
            pb.basis.repr x ((finCongr hdim).symm j) • pb.basis ((finCongr hdim).symm j) := by
          exact Fintype.sum_equiv (finCongr hdim) _ _ (fun i ↦ by simp)
      _ = pb.basis.repr x i₀ • pb.basis i₀ + pb.basis.repr x i₁ • pb.basis i₁ := by
          rw [Fin.sum_univ_two]
          rfl
      _ = algebraMap K (AdjoinRoot f) (pb.basis.repr x i₀) +
            algebraMap K (AdjoinRoot f) (pb.basis.repr x i₁) * AdjoinRoot.root f := by
          rw [hb₀, hb₁, Algebra.smul_def, Algebra.smul_def, mul_one]
  refine ⟨(pb.basis.repr x i₀, pb.basis.repr x i₁), hrep, ?_⟩
  rintro ⟨u, v⟩ huv
  have ⟨hu, hv⟩ := (linear_rep_eq_iff hf hdeg).mp (huv.symm.trans hrep)
  exact Prod.ext hu hv

/-- Over a nontrivial commutative ring `K`, the adjoined root `AdjoinRoot.root f` of a monic
quadratic polynomial `f : K[X]` does not lie in the image of `algebraMap K (AdjoinRoot f)`. -/
theorem root_notMem_range_algebraMap [Nontrivial K] {f : K[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 2) :
    AdjoinRoot.root f ∉ Set.range (algebraMap K (AdjoinRoot f)) := by
  rintro ⟨a, ha⟩
  have h :
      algebraMap K (AdjoinRoot f) a + algebraMap K (AdjoinRoot f) 0 * AdjoinRoot.root f =
        algebraMap K (AdjoinRoot f) 0 + algebraMap K (AdjoinRoot f) 1 * AdjoinRoot.root f := by
    simpa [map_zero, map_one] using ha
  have ⟨_, h01⟩ := (linear_rep_eq_iff hf hdeg).mp h
  exact zero_ne_one h01

end QuadraticRep

end AdjoinRoot

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

namespace FiniteField

/-- Concrete negative witness: `2` is not a square in `ZMod 3`. -/
theorem not_isSquare_two_zmod_three : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- Concrete negative witness for `fieldSqrt`: `fieldSqrt (2 : ZMod 3) = 0`. -/
theorem fieldSqrt_two_zmod_three : fieldSqrt (2 : ZMod 3) = 0 :=
  fieldSqrt_eq_zero_of_not_isSquare not_isSquare_two_zmod_three

/-- Concrete positive witness: `2` becomes a square in the quadratic extension
`GaloisField 3 2`. -/
theorem isSquare_two_galoisField_three_two : IsSquare (2 : GaloisField 3 2) := by
  simpa using GaloisField.isSquare_natCast_two_mul 3 1 Nat.one_pos 2

/-- Concrete witness for `fieldSqrt`: the chosen square root of `2` in `GaloisField 3 2` squares
to `2`. -/
theorem fieldSqrt_two_galoisField_three_two_sq :
    fieldSqrt (2 : GaloisField 3 2) ^ 2 = 2 :=
  fieldSqrt_sq isSquare_two_galoisField_three_two

/-- Concrete nonvanishing witness: `fieldSqrt (2 : GaloisField 3 2) ≠ 0`. -/
theorem fieldSqrt_two_galoisField_three_two_ne_zero :
    fieldSqrt (2 : GaloisField 3 2) ≠ 0 := by
  rw [fieldSqrt_ne_zero_iff isSquare_two_galoisField_three_two]
  intro h2
  have h3 : (3 : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2).mp h2
  omega

/-- Concrete negative-branch witness for `QuadTargetField`: since `2` is not a square in `ZMod 3`,
`QuadTargetField 3 1 (∃ x : ZMod 3, x ^ 2 = 2)` passes to `GaloisField 3 2` of cardinality `9`. -/
theorem natCard_quadTargetField_three_one_two :
    Nat.card (QuadTargetField 3 1 (∃ x : ZMod 3, x ^ 2 = 2)) = 9 := by
  have hneg : ¬ (∃ x : ZMod 3, x ^ 2 = 2) := by
    rintro ⟨x, hx⟩
    exact not_isSquare_two_zmod_three ⟨x, by rw [← sq, hx]⟩
  rw [QuadTargetField.natCard_of_neg 3 1 Nat.one_pos hneg]
  norm_num

/-- Concrete positive-branch witness for `QuadTargetField`: since `1` is a square in `ZMod 3`,
`QuadTargetField 3 1 (∃ x : ZMod 3, x ^ 2 = 1)` stays at `GaloisField 3 1` of cardinality `3`. -/
theorem natCard_quadTargetField_three_one_one :
    Nat.card (QuadTargetField 3 1 (∃ x : ZMod 3, x ^ 2 = 1)) = 3 := by
  have hpos : ∃ x : ZMod 3, x ^ 2 = 1 := ⟨1, by norm_num⟩
  rw [QuadTargetField.natCard_of_pos 3 1 Nat.one_pos hpos]
  norm_num

/-- Concrete squareness witness on `QuadTargetField`: `2` is unconditionally a square in
`QuadTargetField 3 1 (∃ x : ZMod 3, x ^ 2 = 2)`. -/
theorem isSquare_two_quadTargetField_three_one :
    IsSquare (2 : QuadTargetField 3 1 (∃ x : ZMod 3, x ^ 2 = 2)) := by
  refine QuadTargetField.isSquare_natCast_of_imp 3 1 Nat.one_pos 2 ?_
  rintro ⟨x, hx⟩
  exact False.elim (not_isSquare_two_zmod_three ⟨x, by rw [← sq, hx]⟩)

end FiniteField

namespace AdjoinRoot

/-- Concrete witness for monic quadratic `AdjoinRoot` over `ZMod 3`: the adjoined root of
`X ^ 2 + 1` is not in the image of `ZMod 3`. -/
theorem root_notMem_range_algebraMap_zmod_three :
    AdjoinRoot.root (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]) ∉
      Set.range (algebraMap (ZMod 3) (AdjoinRoot (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]))) := by
  have hmonic : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
    simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_add_C (1 : ZMod 3) two_ne_zero
  have hdeg : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ZMod 3))
  exact root_notMem_range_algebraMap hmonic hdeg

end AdjoinRoot
