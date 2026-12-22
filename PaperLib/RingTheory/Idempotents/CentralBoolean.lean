module

public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.RingTheory.CentralIdempotent
public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

import TauCeti.Order.Atoms
import TauCeti.RingTheory.Idempotents.Matrix

/-!
# Peirce Shears, Abelian Rings, Central Boolean Algebras, and Block Decompositions

Absorption order and Peirce shears, five-way characterization of abelian rings, the Boolean algebra
`TauCeti.centralIdempotents R`, block idempotents, and Noetherian finite block decomposition.

## Main declarations

* `IsIdempotentElem.absorption_tfae`, `ZMod.isIdempotentElem_sub_not_mul_eq`,
  `IsIdempotentElem.leftShear`, `IsIdempotentElem.rightShear`, `IsIdempotentElem.leftShearUnit`,
  `IsIdempotentElem.rightShearUnit`, `IsIdempotentElem.leftShearUnit_inv_mul_mul`,
  `IsIdempotentElem.rightShearUnit_mul_mul_inv`, `IsIdempotentElem.span_singleton_rightShear`,
  `IsIdempotentElem.span_singleton_op_leftShear`.
* `Ring.IsIdempotentCentral`, `Ring.isIdempotentCentral_iff`, `Ring.isIdempotentCentral_tfae`,
  `Ring.IsIdempotentCentral.isDedekindFiniteMonoid`, `Ring.isIdempotentCentral_int_prod`,
  `Matrix.not_isIdempotentCentral_blockTriangular_fin_two_int`.
* `TauCeti.instBooleanAlgebraCentralIdempotents`,
  `TauCeti.centralIdempotentsOrderIsoCenterIdempotents`, `RingEquiv.centralIdempotentsOrderIso`,
  `TauCeti.centralIdempotentsIdealOrderEmbedding`, `Ring.IsBlockIdempotent`,
  `Ring.isBlockIdempotent_tfae`, `TauCeti.IsPrimitiveIdempotent.isBlockIdempotent_of_mem_center`,
  `Matrix.isBlockIdempotent_one_and_not_isPrimitiveIdempotent_fin_two_rat`.
* `CompleteOrthogonalIdempotents.injective_of_isBlockIdempotent`,
  `CompleteOrthogonalIdempotents.setOf_isBlockIdempotent_eq_range`,
  `TauCeti.centralIdempotentsOrderIsoFinset`,
  `CompleteOrthogonalIdempotents.card_centralIdempotents_of_isBlockIdempotent`,
  `TauCeti.finite_centralIdempotents_of_isNoetherianRing`,
  `Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent`,
  `Ring.exists_ringEquiv_pi_corner_of_isNoetherianRing`.
-/
@[expose] public section
/-! ### Noncommutative Absorption Characterizations and Peirce Shear Idempotents -/
namespace IsIdempotentElem
section Absorption
variable {R : Type*} [Ring R] {e f : R}
private theorem one_sub_mul_one_sub_eq_iff {p q : R} : (1 - q) * (1 - p) = 1 - q ↔ q * p = p := by
  rw [← sub_eq_zero, show (1 - q) * (1 - p) - (1 - q) = q * p - p by
    rw [mul_sub, mul_one, sub_mul, one_mul]; abel, sub_eq_zero]

private theorem one_sub_mul_one_sub_eq_right_iff {p q : R} :
    (1 - p) * (1 - q) = 1 - q ↔ p * q = p := by
  rw [← sub_eq_zero, show (1 - p) * (1 - q) - (1 - q) = p * q - p by
    rw [mul_sub, mul_one, sub_mul, one_mul]; abel, sub_eq_zero]

/-- Two-sided absorption `e * f = e ∧ f * e = e` against an idempotent `f` iff `f * e * f = e`. -/
theorem mul_eq_and_mul_eq_iff_mul_mul_eq (hf : IsIdempotentElem f) :
    e * f = e ∧ f * e = e ↔ f * e * f = e :=
  ⟨fun ⟨hef, hfe⟩ ↦ by rw [hfe, hef], fun h ↦
    ⟨by rw [← h, mul_assoc, hf.eq, h], by rw [← h, ← mul_assoc, ← mul_assoc, hf.eq, h]⟩⟩

/-- For idempotents `e, f : R`, `e * f = e ∧ f * e = e` iff `f - e` is an orthogonal idempotent. -/
theorem mul_eq_and_mul_eq_iff_isIdempotentElem_sub_and_mul_eq_zero (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : e * f = e ∧ f * e = e ↔
      IsIdempotentElem (f - e) ∧ e * (f - e) = 0 ∧ (f - e) * e = 0 :=
  ⟨fun ⟨hef, hfe⟩ ↦ ⟨he.sub hf hef hfe, by rw [mul_sub, hef, he.eq, sub_self],
    by rw [sub_mul, hfe, he.eq, sub_self]⟩, fun ⟨_, h1, h2⟩ ↦ by
    rw [mul_sub, he.eq, sub_eq_zero] at h1; rw [sub_mul, he.eq, sub_eq_zero] at h2; exact ⟨h1, h2⟩⟩

/-- For `p : S` and an idempotent `q : S` in a semiring, `S p ≤ S q` iff `p * q = p`. -/
theorem span_singleton_le_iff_mul_eq {S : Type*} [Semiring S] {p q : S} (hq : IsIdempotentElem q) :
    (Ideal.span {p} : Ideal S) ≤ Ideal.span {q} ↔ p * q = p := by
  rw [Ideal.span_singleton_le_iff_mem, TauCeti.mem_span_singleton_iff_mul_eq_self hq]

/-- For idempotents `e, f : R`, `e * f = e ∧ f * e = e` iff `R e ≤ R f ∧ R (1 - f) ≤ R (1 - e)`. -/
theorem mul_eq_and_mul_eq_iff_span_le (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    e * f = e ∧ f * e = e ↔ (Ideal.span {e} : Ideal R) ≤ Ideal.span {f} ∧
      (Ideal.span {1 - f} : Ideal R) ≤ Ideal.span {1 - e} := by
  rw [span_singleton_le_iff_mul_eq hf, span_singleton_le_iff_mul_eq he.one_sub,
    one_sub_mul_one_sub_eq_iff]

/-- `e * f = e ∧ f * e = e` holds iff `(1 - f) * (1 - e) = 1 - f ∧ (1 - e) * (1 - f) = 1 - f`. -/
theorem mul_eq_and_mul_eq_iff_one_sub_mul :
    e * f = e ∧ f * e = e ↔ (1 - f) * (1 - e) = 1 - f ∧ (1 - e) * (1 - f) = 1 - f := by
  rw [one_sub_mul_one_sub_eq_iff, one_sub_mul_one_sub_eq_right_iff, and_comm]

/-- **Five-Way Characterization of Noncommutative Idempotent Absorption** in a ring `R`. -/
theorem absorption_tfae (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    List.TFAE
      [e * f = e ∧ f * e = e, f * e * f = e,
       IsIdempotentElem (f - e) ∧ e * (f - e) = 0 ∧ (f - e) * e = 0,
       (Ideal.span {e} : Ideal R) ≤ Ideal.span {f} ∧
         (Ideal.span {1 - f} : Ideal R) ≤ Ideal.span {1 - e},
       (1 - f) * (1 - e) = 1 - f ∧ (1 - e) * (1 - f) = 1 - f] := by
  tfae_have 1 ↔ 2 := mul_eq_and_mul_eq_iff_mul_mul_eq hf
  tfae_have 1 ↔ 3 := he.mul_eq_and_mul_eq_iff_isIdempotentElem_sub_and_mul_eq_zero hf
  tfae_have 1 ↔ 4 := he.mul_eq_and_mul_eq_iff_span_le hf
  tfae_have 1 ↔ 5 := mul_eq_and_mul_eq_iff_one_sub_mul
  tfae_finish
end Absorption
section Shears
variable {R : Type*} [Ring R]
/-- The *left Peirce shear* `e + e * x * (1 - e)` of an element `e : R` along `x : R`. -/
def leftShear (e x : R) : R := e + e * x * (1 - e)

/-- The *right Peirce shear* `e + (1 - e) * x * e` of an element `e : R` along `x : R`. -/
def rightShear (e x : R) : R := e + (1 - e) * x * e

/-- Definitional unfolding of `IsIdempotentElem.leftShear`. -/
theorem leftShear_def (e x : R) : leftShear e x = e + e * x * (1 - e) := rfl

/-- Definitional unfolding of `IsIdempotentElem.rightShear`. -/
theorem rightShear_def (e x : R) : rightShear e x = e + (1 - e) * x * e := rfl

/-- Left Peirce shearing along `0` is the identity. -/
@[simp, grind =] theorem leftShear_zero_right (e : R) : leftShear e 0 = e := by simp [leftShear_def]

/-- Right Peirce shearing along `0` is the identity. -/
@[simp, grind =] theorem rightShear_zero_right (e : R) : rightShear e 0 = e := by
  rw [rightShear_def, mul_zero, zero_mul, add_zero]

/-- Left Peirce shearing `0` yields `0`. -/
@[simp, grind =] theorem leftShear_zero_left (x : R) : leftShear 0 x = 0 := by simp [leftShear_def]

/-- Right Peirce shearing `0` yields `0`. -/
@[simp, grind =] theorem rightShear_zero_left (x : R) : rightShear 0 x = 0 := by
  rw [rightShear_def, mul_zero, add_zero]

/-- Left Peirce shearing `1` yields `1`. -/
@[simp, grind =] theorem leftShear_one_left (x : R) : leftShear 1 x = 1 := by simp [leftShear_def]

/-- Right Peirce shearing `1` yields `1`. -/
@[simp, grind =] theorem rightShear_one_left (x : R) : rightShear 1 x = 1 := by
  rw [rightShear_def, sub_self, zero_mul, zero_mul, add_zero]

private theorem mul_one_sub_sq_zero {e : R} (he : IsIdempotentElem e) (x : R) :
    (e * x * (1 - e)) * (e * x * (1 - e)) = 0 :=
  (by simp only [mul_assoc] : _ = e * x * ((1 - e) * e) * x * (1 - e)).trans
    (by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul])

private theorem one_sub_mul_sq_zero {e : R} (he : IsIdempotentElem e) (x : R) :
    ((1 - e) * x * e) * ((1 - e) * x * e) = 0 :=
  (by simp only [mul_assoc] : _ = (1 - e) * x * (e * (1 - e)) * x * e).trans
    (by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul])

/-- For any idempotent `e : R` and `x : R`, `leftShear e x` is idempotent. -/
theorem isIdempotentElem_leftShear {e : R} (he : IsIdempotentElem e) (x : R) :
    IsIdempotentElem (leftShear e x) := by
  have h1 : e * (e * x * (1 - e)) = e * x * (1 - e) := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have h2 : e * x * (1 - e) * e = 0 := by rw [mul_assoc, he.one_sub_mul_self, mul_zero]
  rw [IsIdempotentElem, leftShear_def, add_mul, mul_add, mul_add, he.eq, h1, h2,
    mul_one_sub_sq_zero he x, add_zero, add_zero]

/-- For any idempotent `e : R` and `x : R`, `rightShear e x` is idempotent. -/
theorem isIdempotentElem_rightShear {e : R} (he : IsIdempotentElem e) (x : R) :
    IsIdempotentElem (rightShear e x) := by
  have h1 : e * ((1 - e) * x * e) = 0 := by
    rw [← mul_assoc, ← mul_assoc, he.mul_one_sub_self, zero_mul, zero_mul]
  have h2 : (1 - e) * x * e * e = (1 - e) * x * e := by rw [mul_assoc, he.eq]
  rw [IsIdempotentElem, rightShear_def, add_mul, mul_add, mul_add, he.eq, h1, h2,
    one_sub_mul_sq_zero he x, add_zero, add_zero]

/-- Left multiplication by `e` fixes `leftShear e x` when `e` is idempotent. -/
@[simp, grind =] theorem mul_leftShear {e : R} (he : IsIdempotentElem e) (x : R) :
    e * leftShear e x = leftShear e x := by
  rw [leftShear_def, mul_add, he.eq, ← mul_assoc, ← mul_assoc, he.eq]

/-- Right multiplication of `leftShear e x` by an idempotent `e` recovers `e`. -/
@[simp, grind =] theorem leftShear_mul {e : R} (he : IsIdempotentElem e) (x : R) :
    leftShear e x * e = e := by
  rw [leftShear_def, add_mul, he.eq, mul_assoc, he.one_sub_mul_self, mul_zero, add_zero]

/-- Right multiplication of `leftShear e x` by `1 - e` extracts `e * x * (1 - e)`. -/
@[simp, grind =] theorem leftShear_mul_one_sub {e : R} (he : IsIdempotentElem e) (x : R) :
    leftShear e x * (1 - e) = e * x * (1 - e) := by
  rw [leftShear_def, add_mul, he.mul_one_sub_self, zero_add, mul_assoc, he.one_sub.eq]

/-- Left multiplication of `rightShear e x` by an idempotent `e` recovers `e`. -/
@[simp, grind =] theorem mul_rightShear {e : R} (he : IsIdempotentElem e) (x : R) :
    e * rightShear e x = e := by
  rw [rightShear_def, mul_add, he.eq, ← mul_assoc, ← mul_assoc, he.mul_one_sub_self,
    zero_mul, zero_mul, add_zero]

/-- Right multiplication by `e` fixes `rightShear e x` when `e` is idempotent. -/
@[simp, grind =] theorem rightShear_mul {e : R} (he : IsIdempotentElem e) (x : R) :
    rightShear e x * e = rightShear e x := by
  rw [rightShear_def, add_mul, he.eq, mul_assoc, he.eq]

private theorem add_mul_sub_eq_one {y : R} (hy : y * y = 0) : (1 + y) * (1 - y) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, hy, sub_zero, sub_add_cancel]

private theorem sub_mul_add_eq_one {y : R} (hy : y * y = 0) : (1 - y) * (1 + y) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, hy, add_zero, add_sub_cancel_right]

/-- The unipotent *left Peirce shear unit* `1 + e * x * (1 - e)`. -/
def leftShearUnit {e : R} (he : IsIdempotentElem e) (x : R) : Rˣ :=
  ⟨1 + e * x * (1 - e), 1 - e * x * (1 - e), by exact add_mul_sub_eq_one (mul_one_sub_sq_zero he x),
    by exact sub_mul_add_eq_one (mul_one_sub_sq_zero he x)⟩

/-- The unipotent *right Peirce shear unit* `1 + (1 - e) * x * e`. -/
def rightShearUnit {e : R} (he : IsIdempotentElem e) (x : R) : Rˣ :=
  ⟨1 + (1 - e) * x * e, 1 - (1 - e) * x * e, by exact add_mul_sub_eq_one (one_sub_mul_sq_zero he x),
    by exact sub_mul_add_eq_one (one_sub_mul_sq_zero he x)⟩

/-- Underlying ring element of `IsIdempotentElem.leftShearUnit`. -/
@[simp, grind =] theorem val_leftShearUnit {e : R} (he : IsIdempotentElem e) (x : R) :
    (he.leftShearUnit x : R) = 1 + e * x * (1 - e) := rfl

/-- Underlying ring element of the inverse of `IsIdempotentElem.leftShearUnit`. -/
@[simp, grind =] theorem val_inv_leftShearUnit {e : R} (he : IsIdempotentElem e) (x : R) :
    (↑(he.leftShearUnit x)⁻¹ : R) = 1 - e * x * (1 - e) := rfl

/-- Underlying ring element of `IsIdempotentElem.rightShearUnit`. -/
@[simp, grind =] theorem val_rightShearUnit {e : R} (he : IsIdempotentElem e) (x : R) :
    (he.rightShearUnit x : R) = 1 + (1 - e) * x * e := rfl

/-- Underlying ring element of the inverse of `IsIdempotentElem.rightShearUnit`. -/
@[simp, grind =] theorem val_inv_rightShearUnit {e : R} (he : IsIdempotentElem e) (x : R) :
    (↑(he.rightShearUnit x)⁻¹ : R) = 1 - (1 - e) * x * e := rfl

/-- Conjugating `e` by `he.leftShearUnit x` yields `leftShear e x`. -/
theorem leftShearUnit_inv_mul_mul {e : R} (he : IsIdempotentElem e) (x : R) :
    (↑(he.leftShearUnit x)⁻¹ : R) * e * he.leftShearUnit x = leftShear e x := by
  rw [val_inv_leftShearUnit, val_leftShearUnit, leftShear_def, sub_mul, one_mul, mul_assoc,
    he.one_sub_mul_self, mul_zero, sub_zero, mul_add, mul_one, ← mul_assoc, ← mul_assoc, he.eq]

/-- Conjugating `e` by `(he.rightShearUnit x)⁻¹` yields `rightShear e x`. -/
theorem rightShearUnit_mul_mul_inv {e : R} (he : IsIdempotentElem e) (x : R) :
    (he.rightShearUnit x : R) * e * ↑(he.rightShearUnit x)⁻¹ = rightShear e x := by
  have h0 : e * ((1 - e) * x * e) = 0 := by
    rw [← mul_assoc, ← mul_assoc, he.mul_one_sub_self, zero_mul, zero_mul]
  rw [val_rightShearUnit, val_inv_rightShearUnit, rightShear_def, add_mul, one_mul, mul_assoc,
    he.eq, mul_sub, mul_one, add_mul, h0, one_sub_mul_sq_zero he x, zero_add, sub_zero]

/-- Right Peirce shearing preserves the principal left ideal `R e`. -/
@[simp] theorem span_singleton_rightShear {e : R} (he : IsIdempotentElem e) (x : R) :
    (Ideal.span {rightShear e x} : Ideal R) = Ideal.span {e} :=
  le_antisymm ((span_singleton_le_iff_mul_eq he).mpr (rightShear_mul he x))
    ((span_singleton_le_iff_mul_eq (he.isIdempotentElem_rightShear x)).mpr (mul_rightShear he x))

/-- Left Peirce shearing preserves the principal right ideal `e R` (spelled in `Rᵐᵒᵖ`). -/
@[simp] theorem span_singleton_op_leftShear {e : R} (he : IsIdempotentElem e) (x : R) :
    (Ideal.span {MulOpposite.op (leftShear e x)} : Ideal Rᵐᵒᵖ) =
      Ideal.span {MulOpposite.op e} := by
  have hop : MulOpposite.op (leftShear e x) =
      rightShear (MulOpposite.op e) (MulOpposite.op x) := by
    simp only [leftShear_def, rightShear_def, MulOpposite.op_add, MulOpposite.op_mul,
      MulOpposite.op_sub, MulOpposite.op_one, mul_assoc]
  exact hop ▸ span_singleton_rightShear (congrArg MulOpposite.op he.eq) (MulOpposite.op x)
end Shears
end IsIdempotentElem

/-- In `ZMod 2`, `e = 1` and `f = 0` are idempotents with `f - e` idempotent yet `e * f ≠ e`. -/
theorem ZMod.isIdempotentElem_sub_not_mul_eq :
    IsIdempotentElem (1 : ZMod 2) ∧ IsIdempotentElem (0 : ZMod 2) ∧
      IsIdempotentElem ((0 : ZMod 2) - 1) ∧ (1 : ZMod 2) * 0 ≠ 1 :=
  ⟨IsIdempotentElem.one, IsIdempotentElem.zero,
    show (0 - 1 : ZMod 2) * (0 - 1) = 0 - 1 by decide, by decide⟩
/-! ### Abelian (Idempotent-Central) Semirings and Rings -/
namespace Ring
/-- A unital semiring `R` is *abelian* (or *idempotent-central*) if every idempotent element of
`R` lies in `Subsemiring.center R`. -/
class IsIdempotentCentral (R : Type*) [Semiring R] : Prop where
  /-- Every idempotent element of `R` belongs to `Subsemiring.center R`. -/
  mem_center_of_isIdempotentElem : ∀ ⦃e : R⦄, IsIdempotentElem e → e ∈ Subsemiring.center R
section Semiring
variable {R S : Type*} [Semiring R] [Semiring S]
/-- Unfolding characterization of `Ring.IsIdempotentCentral`. -/
@[grind =] theorem isIdempotentCentral_iff :
    Ring.IsIdempotentCentral R ↔ ∀ ⦃e : R⦄, IsIdempotentElem e → e ∈ Subsemiring.center R :=
  ⟨fun h ↦ h.mem_center_of_isIdempotentElem, fun h ↦ ⟨h⟩⟩

/-- In an abelian semiring, every idempotent commutes with every element. -/
theorem IsIdempotentCentral.commute_of_isIdempotentElem [Ring.IsIdempotentCentral R] {e : R}
    (he : IsIdempotentElem e) (x : R) : Commute e x :=
  (Subsemiring.mem_center_iff.mp (IsIdempotentCentral.mem_center_of_isIdempotentElem he) x).symm

variable (R) in
/-- Every abelian semiring `R` is Dedekind-finite (`x * y = 1 → y * x = 1`). -/
theorem IsIdempotentCentral.isDedekindFiniteMonoid [Ring.IsIdempotentCentral R] :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {x y} hxy := by
    have hyx : IsIdempotentElem (y * x) := by
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc x y x, hxy, one_mul]
    calc y * x = (y * x) * 1 := (mul_one _).symm
      _ = (y * x) * (x * y) := by rw [hxy]
      _ = ((y * x) * x) * y := (mul_assoc (y * x) x y).symm
      _ = (x * y) * (x * y) := by
          rw [(IsIdempotentCentral.commute_of_isIdempotentElem hyx x).eq]; simp only [mul_assoc]
      _ = 1 := by rw [hxy, mul_one]

/-- Isomorphism invariance of `Ring.IsIdempotentCentral`. -/
theorem _root_.RingEquiv.isIdempotentCentral_iff (σ : R ≃+* S) :
    Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral S :=
  ⟨fun h ↦ ⟨fun {_} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ by
      simpa only [map_mul, σ.apply_symm_apply] using congrArg σ
        (@IsIdempotentCentral.commute_of_isIdempotentElem R _ h _
          (he.map σ.symm) (σ.symm g)).symm.eq⟩,
   fun h ↦ ⟨fun {_} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ by
      simpa only [map_mul, σ.symm_apply_apply] using congrArg σ.symm
        (@IsIdempotentCentral.commute_of_isIdempotentElem S _ h _ (he.map σ) (σ g)).symm.eq⟩⟩

/-- Every commutative semiring is abelian. -/
instance instIsIdempotentCentralOfCommSemiring (T : Type*) [CommSemiring T] :
    Ring.IsIdempotentCentral T := ⟨fun {_} _ ↦ Subsemiring.mem_center_iff.mpr fun g ↦ mul_comm g _⟩

/-- Binary products of abelian semirings are abelian. -/
instance instIsIdempotentCentralProd [Ring.IsIdempotentCentral R] [Ring.IsIdempotentCentral S] :
    Ring.IsIdempotentCentral (R × S) :=
  ⟨fun {_} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ Prod.ext
    ((IsIdempotentCentral.commute_of_isIdempotentElem (congrArg Prod.fst he.eq) g.1).symm.eq)
    ((IsIdempotentCentral.commute_of_isIdempotentElem (congrArg Prod.snd he.eq) g.2).symm.eq)⟩

/-- A binary product `R × S` of semirings is abelian iff both factors are abelian. -/
@[simp, grind =] theorem _root_.Prod.isIdempotentCentral_iff :
    Ring.IsIdempotentCentral (R × S) ↔ Ring.IsIdempotentCentral R ∧ Ring.IsIdempotentCentral S :=
  ⟨fun h ↦
    ⟨⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ congrArg Prod.fst <|
        Subsemiring.mem_center_iff.mp
          (h.mem_center_of_isIdempotentElem (Prod.ext he.eq (zero_mul 0) :
            IsIdempotentElem (e, (0 : S)))) (g, 0)⟩,
     ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ congrArg Prod.snd <|
        Subsemiring.mem_center_iff.mp
          (h.mem_center_of_isIdempotentElem (Prod.ext (zero_mul 0) he.eq :
            IsIdempotentElem ((0 : R), e))) (0, g)⟩⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Arbitrary indexed products of abelian semirings are abelian. -/
instance instIsIdempotentCentralPi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, Ring.IsIdempotentCentral (A i)] : Ring.IsIdempotentCentral (∀ i, A i) :=
  ⟨fun {_} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ funext fun i ↦
    (IsIdempotentCentral.commute_of_isIdempotentElem
      (Pi.isIdempotentElem_iff.mp he i) (g i)).symm.eq⟩

/-- An indexed product `∀ i, A i` of semirings is abelian iff every factor `A i` is abelian. -/
@[simp] theorem _root_.Pi.isIdempotentCentral_iff {ι : Type*} {A : ι → Type*}
    [∀ i, Semiring (A i)] :
    Ring.IsIdempotentCentral (∀ i, A i) ↔ ∀ i, Ring.IsIdempotentCentral (A i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ ?_⟩,
    fun _ ↦ inferInstance⟩
  have he' : IsIdempotentElem (Pi.single i e : ∀ j, A j) := Pi.isIdempotentElem_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Pi.single_eq_same] using he
    · simp only [Pi.single_eq_of_ne hj]; exact IsIdempotentElem.zero
  simpa only [Pi.mul_apply, Pi.single_eq_same] using congrFun
    (Subsemiring.mem_center_iff.mp (h.mem_center_of_isIdempotentElem he') (Pi.single i g)) i

/-- Opposite semirings of abelian semirings are abelian. -/
instance instIsIdempotentCentralMulOpposite [Ring.IsIdempotentCentral R] :
    Ring.IsIdempotentCentral Rᵐᵒᵖ :=
  ⟨fun {_} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ congrArg MulOpposite.op
    (IsIdempotentCentral.commute_of_isIdempotentElem
      (congrArg MulOpposite.unop he.eq) g.unop).eq⟩

/-- The opposite semiring `Rᵐᵒᵖ` is abelian iff `R` is abelian. -/
@[simp] theorem _root_.MulOpposite.isIdempotentCentral_iff :
    Ring.IsIdempotentCentral Rᵐᵒᵖ ↔ Ring.IsIdempotentCentral R :=
  ⟨fun h ↦ ⟨fun {_} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ congrArg MulOpposite.unop
      (Subsemiring.mem_center_iff.mp (h.mem_center_of_isIdempotentElem he.op)
        (MulOpposite.op g)).symm⟩, fun _ ↦ inferInstance⟩

/-- Every idempotent corner `e R e` of an abelian semiring `R` is again abelian. -/
instance instIsIdempotentCentralCorner [Ring.IsIdempotentCentral R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsIdempotentCentral he.Corner :=
  ⟨fun {_} hf ↦ Subsemiring.mem_center_iff.mpr fun g ↦ Subtype.ext <|
    (IsIdempotentCentral.commute_of_isIdempotentElem (congrArg Subtype.val hf.eq) g.val).symm.eq⟩
end Semiring
section Ring
variable {R : Type*} [Ring R]
/-- In an abelian ring `R`, every idempotent belongs to `Subring.center R`. -/
theorem IsIdempotentCentral.mem_subring_center [Ring.IsIdempotentCentral R] {e : R}
    (he : IsIdempotentElem e) : e ∈ Subring.center R :=
  Subring.mem_center_iff.mpr (Subsemiring.mem_center_iff.mp
    (IsIdempotentCentral.mem_center_of_isIdempotentElem he))

/-- In an abelian ring `R`, every idempotent belongs to `TauCeti.centralIdempotents R`. -/
theorem IsIdempotentCentral.mem_centralIdempotents [Ring.IsIdempotentCentral R] {e : R}
    (he : IsIdempotentElem e) : e ∈ TauCeti.centralIdempotents R :=
  TauCeti.mem_centralIdempotents.mpr ⟨he, IsIdempotentCentral.mem_subring_center he⟩

/-- **Five-Way Characterization of Abelian Rings** over an associative ring `R`. -/
theorem isIdempotentCentral_tfae :
    List.TFAE
      [Ring.IsIdempotentCentral R,
       ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → Commute e f,
       ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → IsIdempotentElem (e * f),
       ∀ e x : R, IsIdempotentElem e → e * x * (1 - e) = 0,
       ∀ e : R, IsIdempotentElem e → (Ideal.span {e} : Ideal R).IsTwoSided] := by
  tfae_have 1 → 2 := fun h e f he _ ↦ @IsIdempotentCentral.commute_of_isIdempotentElem R _ h e he f
  tfae_have 2 → 3 := fun h e f he hf ↦ he.mul_of_commute (h e f he hf) hf
  tfae_have 3 → 4 := fun h e x he ↦ by
    have hy : IsIdempotentElem (e * x * (1 - e)) := by
      simpa only [he.leftShear_mul_one_sub x] using
        h (IsIdempotentElem.leftShear e x) (1 - e) (he.isIdempotentElem_leftShear x) he.one_sub
    calc e * x * (1 - e) = e * x * ((1 - e) * e) * x * (1 - e) := by
          rw [← hy.eq]; simp only [mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  tfae_have 4 → 1 := fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun x ↦ by
    have h1 : e * x - e * x * e = 0 := by simpa only [mul_sub, mul_one] using h e x he
    have h2 : x * e - e * x * e = 0 := by
      simpa only [sub_sub_cancel, sub_mul, one_mul] using h (1 - e) x he.one_sub
    exact (sub_eq_zero.mp h2).trans (sub_eq_zero.mp h1).symm⟩
  tfae_have 1 → 5 := fun h e he ↦ ⟨fun {_} y ha ↦ by
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self he] at ha ⊢
    rw [mul_assoc, ← (@IsIdempotentCentral.commute_of_isIdempotentElem R _ h e he y).eq,
      ← mul_assoc, ha]⟩
  tfae_have 5 → 4 := fun h e x he ↦ by
    have hmem : e * x * (1 - e) ∈ (Ideal.span {e} : Ideal R) := by
      simpa only [mul_assoc] using @Ideal.IsTwoSided.mul_mem_of_left R _ _ (h e he) e (x * (1 - e))
        (Ideal.mem_span_singleton_self e)
    calc e * x * (1 - e) = e * x * (1 - e) * e :=
          ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hmem).symm
      _ = 0 := by rw [mul_assoc, he.one_sub_mul_self, mul_zero]
  tfae_finish

/-- `R` is abelian iff any two idempotents of `R` commute. -/
theorem isIdempotentCentral_iff_commute : Ring.IsIdempotentCentral R ↔
    ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → Commute e f :=
  (isIdempotentCentral_tfae (R := R)).out 1 2

/-- `R` is abelian iff the product of any two idempotents of `R` is idempotent. -/
theorem isIdempotentCentral_iff_isIdempotentElem_mul : Ring.IsIdempotentCentral R ↔
    ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → IsIdempotentElem (e * f) :=
  (isIdempotentCentral_tfae (R := R)).out 1 3

/-- `R` is abelian iff `e * x * (1 - e) = 0` for every idempotent `e` and every `x : R`. -/
theorem isIdempotentCentral_iff_mul_mul_one_sub_eq_zero :
    Ring.IsIdempotentCentral R ↔ ∀ e x : R, IsIdempotentElem e → e * x * (1 - e) = 0 :=
  (isIdempotentCentral_tfae (R := R)).out 1 4

/-- `R` is abelian iff every idempotent `e : R` generates a two-sided left ideal. -/
theorem isIdempotentCentral_iff_isTwoSided_span : Ring.IsIdempotentCentral R ↔
    ∀ e : R, IsIdempotentElem e → (Ideal.span {e} : Ideal R).IsTwoSided :=
  (isIdempotentCentral_tfae (R := R)).out 1 5

/-- Every semicommutative ring (hence every reduced, symmetric, or reversible ring) is abelian. -/
instance instIsIdempotentCentralOfIsSemicommutative [Ring.IsSemicommutative R] :
    Ring.IsIdempotentCentral R :=
  isIdempotentCentral_iff_mul_mul_one_sub_eq_zero.mpr fun _ x he ↦
    IsSemicommutative.mul_zero_insert he.mul_one_sub_self x

/-- Every local ring is abelian, since its only idempotents are `0` and `1`. -/
instance instIsIdempotentCentralOfIsLocalRing [IsLocalRing R] : Ring.IsIdempotentCentral R :=
  ⟨fun {_} he ↦ (IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he).elim
    (fun h ↦ h ▸ Subsemiring.zero_mem _) (fun h ↦ h ▸ Subsemiring.one_mem _)⟩

/-- Every subring of an abelian ring is abelian. -/
instance instIsIdempotentCentralSubring [Ring.IsIdempotentCentral R] (T : Subring R) :
    Ring.IsIdempotentCentral T :=
  ⟨fun {_} he ↦ Subsemiring.mem_center_iff.mpr fun g ↦ Subtype.ext <|
    (IsIdempotentCentral.commute_of_isIdempotentElem (congrArg Subtype.val he.eq) g.val).symm.eq⟩
end Ring

/-- `ℤ × ℤ` is a `[Nontrivial]` abelian ring. -/
theorem isIdempotentCentral_int_prod : Ring.IsIdempotentCentral (ℤ × ℤ) := inferInstance

/-- `ℤ × ℤ` is `[Nontrivial]`, abelian, and has a nontrivial idempotent `(1, 0)`. -/
theorem exists_nontrivial_idempotent_int_prod :
    Nontrivial (ℤ × ℤ) ∧ Ring.IsIdempotentCentral (ℤ × ℤ) ∧
      ∃ e : ℤ × ℤ, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 :=
  ⟨inferInstance, inferInstance, (1, 0), Prod.ext (mul_one 1) (mul_zero 0),
    fun h ↦ one_ne_zero (congrArg Prod.fst h), fun h ↦ zero_ne_one (congrArg Prod.snd h)⟩
end Ring

/-- The `[Nontrivial]` ring `Matrix.blockTriangularSubalgebra ℤ ℤ (id : Fin 2 → Fin 2)` of `2 × 2`
upper-triangular integer matrices is not abelian (`E₁₁ * E₁₂ * (1 - E₁₁) = E₁₂ ≠ 0`). -/
theorem Matrix.not_isIdempotentCentral_blockTriangular_fin_two_int :
    ¬ Ring.IsIdempotentCentral (Matrix.blockTriangularSubalgebra ℤ ℤ (id : Fin 2 → Fin 2)) := by
  intro hab
  let T₂ℤ := Matrix.blockTriangularSubalgebra ℤ ℤ (id : Fin 2 → Fin 2)
  let E₁₁ : T₂ℤ := ⟨Matrix.single 0 0 1, Matrix.blockTriangular_single (b := id) (by decide) 1⟩
  let E₁₂ : T₂ℤ := ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (b := id) (by decide) 1⟩
  have hzero := (Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero.mp hab) E₁₁ E₁₂
    (Subtype.ext (Matrix.isIdempotentElem_single_one 0))
  have hprod : E₁₁ * E₁₂ * (1 - E₁₁) = E₁₂ := Subtype.ext <| by
    change Matrix.single 0 0 (1 : ℤ) * Matrix.single 0 1 1 * (1 - Matrix.single 0 0 1) =
      Matrix.single 0 1 1
    rw [Matrix.single_mul_single_same, one_mul, mul_sub, mul_one,
      Matrix.single_mul_single_of_ne (h := (by decide : (1 : Fin 2) ≠ 0)), sub_zero]
  rw [hprod] at hzero
  exact one_ne_zero (α := ℤ) <| by
    simpa only [E₁₂, Matrix.single_apply_same, Subalgebra.coe_zero, Matrix.zero_apply] using
      congrFun (congrFun (congrArg Subtype.val hzero) 0) 1
/-! ### Boolean Algebra of Central Idempotents -/
namespace TauCeti
section BooleanAlgebra
variable {R : Type*} [Ring R]
/-- Central idempotents of `R` are closed under multiplication. -/
theorem mul_mem_centralIdempotents {e f : R} (he : e ∈ centralIdempotents R)
    (hf : f ∈ centralIdempotents R) : e * f ∈ centralIdempotents R := by
  rw [mem_centralIdempotents] at he hf ⊢
  exact ⟨he.1.mul_of_commute (Subring.mem_center_iff.mp he.2 f).symm hf.1,
    Subring.mul_mem _ he.2 hf.2⟩

/-- Central idempotents of `R` are closed under `e ↦ 1 - e`. -/
theorem one_sub_mem_centralIdempotents {e : R} (he : e ∈ centralIdempotents R) :
    1 - e ∈ centralIdempotents R := by
  rw [mem_centralIdempotents] at he ⊢
  exact ⟨he.1.one_sub, Subring.sub_mem _ (Subring.one_mem _) he.2⟩

/-- Central idempotents of `R` are closed under the Boolean join `e + f - e * f`. -/
theorem add_sub_mul_mem_centralIdempotents {e f : R} (he : e ∈ centralIdempotents R)
    (hf : f ∈ centralIdempotents R) : e + f - e * f ∈ centralIdempotents R := by
  rw [mem_centralIdempotents] at he hf ⊢
  exact ⟨he.1.add_sub_mul_of_commute (Subring.mem_center_iff.mp he.2 f).symm hf.1,
    Subring.sub_mem _ (Subring.add_mem _ he.2 hf.2) (Subring.mul_mem _ he.2 hf.2)⟩

/-- If `e, f` are central idempotents with `e * f = e`, then `f - e` is a central idempotent. -/
theorem sub_mem_centralIdempotents_of_mul_eq {e f : R} (he : e ∈ centralIdempotents R)
    (hf : f ∈ centralIdempotents R) (hef : e * f = e) : f - e ∈ centralIdempotents R := by
  have hfe : f * e = e := (mul_comm_of_mem_centralIdempotents he f).symm.trans hef
  rw [mem_centralIdempotents] at he hf ⊢
  exact ⟨he.1.sub hf.1 hef hfe, Subring.sub_mem _ hf.2 he.2⟩

/-- Orthogonal central idempotents have a central idempotent sum. -/
theorem add_mem_centralIdempotents_of_mul_eq_zero {e f : R} (he : e ∈ centralIdempotents R)
    (hf : f ∈ centralIdempotents R) (hef : e * f = 0) : e + f ∈ centralIdempotents R := by
  simpa only [hef, sub_zero] using add_sub_mul_mem_centralIdempotents he hf

/-- Any finite partial sum of an orthogonal family of central idempotents is central idempotent. -/
theorem sum_mem_centralIdempotents_of_orthogonal {I : Type*} {b : I → R}
    (hortho : OrthogonalIdempotents b) (hcent : ∀ i, b i ∈ centralIdempotents R) (s : Finset I) :
    (∑ i ∈ s, b i) ∈ centralIdempotents R :=
  mem_centralIdempotents.mpr ⟨hortho.isIdempotentElem_sum,
    Subring.sum_mem _ fun i _ ↦ (mem_centralIdempotents.mp (hcent i)).2⟩

private def toCenterIdempotent (a : centralIdempotents R) :
    {z : Subring.center R // IsIdempotentElem z} :=
  ⟨⟨a.val, (mem_centralIdempotents.mp a.property).2⟩,
    Subtype.ext (isIdempotentElem_of_mem_centralIdempotents a.property).eq⟩

/-- Canonical absorption order `e ≤ f ↔ e * f = e` on `TauCeti.centralIdempotents R`. -/
instance (priority := 10000) instLECentralIdempotents : LE (centralIdempotents R) where
  le a b := (a : R) * (b : R) = (a : R)

/-- Strict absorption order on `TauCeti.centralIdempotents R`. -/
instance (priority := 10000) instLTCentralIdempotents : LT (centralIdempotents R) where
  lt a b := a ≤ b ∧ ¬ b ≤ a

/-- Canonical partial order on `TauCeti.centralIdempotents R` given by `e ≤ f ↔ e * f = e`. -/
instance (priority := 10000) instPartialOrderCentralIdempotents :
    PartialOrder (centralIdempotents R) where
  le := instLECentralIdempotents.le
  lt := instLTCentralIdempotents.lt
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := (isIdempotentElem_of_mem_centralIdempotents a.property).eq
  le_trans a b c hab hbc := by
    calc (a : R) * (c : R) = ((a : R) * (b : R)) * (c : R) := by rw [hab]
      _ = (a : R) * ((b : R) * (c : R)) := mul_assoc _ _ _
      _ = (a : R) * (b : R) := by rw [hbc]
      _ = (a : R) := hab
  le_antisymm a b hab hba := Subtype.ext <|
    hab.symm.trans ((mul_comm_of_mem_centralIdempotents a.property b).trans hba)

/-- **Boolean Algebra of Central Idempotents** of an associative ring `R` under `e ≤ f ↔ e * f = e`,
`e ⊓ f = e * f`, `e ⊔ f = e + f - e * f`, `eᶜ = 1 - e`, `⊥ = 0`, and `⊤ = 1`. -/
instance (priority := 10000) instBooleanAlgebraCentralIdempotents :
    BooleanAlgebra (centralIdempotents R) where
  __ := instPartialOrderCentralIdempotents
  inf a b := ⟨(a : R) * (b : R), mul_mem_centralIdempotents a.property b.property⟩
  inf_le_left a b := by
    change ((a : R) * (b : R)) * (a : R) = (a : R) * (b : R)
    rw [mul_assoc, mul_comm_of_mem_centralIdempotents b.property, ← mul_assoc,
      (isIdempotentElem_of_mem_centralIdempotents a.property).eq]
  inf_le_right a b := by
    change ((a : R) * (b : R)) * (b : R) = (a : R) * (b : R)
    rw [mul_assoc, (isIdempotentElem_of_mem_centralIdempotents b.property).eq]
  le_inf a b c hab hac := by
    change (a : R) * ((b : R) * (c : R)) = (a : R); rw [← mul_assoc, hab, hac]
  sup a b := ⟨(a : R) +
      (b : R) - (a : R) * (b : R), add_sub_mul_mem_centralIdempotents a.property b.property⟩
  le_sup_left a b := show (a : R) * ((a : R) + (b : R) - (a : R) * (b : R)) = (a : R) by
    rw [mul_sub, mul_add, ← mul_assoc, (isIdempotentElem_of_mem_centralIdempotents a.property).eq,
      add_sub_cancel_right]
  le_sup_right a b := show (b : R) * ((a : R) + (b : R) - (a : R) * (b : R)) = (b : R) by
    rw [mul_sub, mul_add, ← mul_assoc, mul_comm_of_mem_centralIdempotents b.property
        (a : R), mul_assoc,
      (isIdempotentElem_of_mem_centralIdempotents b.property).eq, add_sub_cancel_left]
  sup_le a b c hac hbc := show ((a : R) + (b : R) - (a : R) * (b : R)) * (c : R) = _ by
    rw [sub_mul, add_mul, mul_assoc, hac, hbc]
  le_sup_inf a b c := by
    have hval : ((a : R) + (b : R) - (a : R) * (b : R)) *
        ((a : R) + (c : R) - (a : R) * (c : R)) =
        (a : R) + (b : R) * (c : R) - (a : R) * ((b : R) * (c : R)) :=
      congrArg (fun x : {z : Subring.center R // IsIdempotentElem z} ↦ (x.val : R))
        (sup_inf_left (toCenterIdempotent a) (toCenterIdempotent b) (toCenterIdempotent c)).symm
    change ((a : R) + (b : R) - (a : R) * (b : R)) * ((a : R) + (c : R) - (a : R) * (c : R)) *
      ((a : R) + (b : R) * (c : R) - (a : R) * ((b : R) * (c : R))) =
      ((a : R) + (b : R) - (a : R) * (b : R)) * ((a : R) + (c : R) - (a : R) * (c : R))
    rw [hval]
    exact (isIdempotentElem_of_mem_centralIdempotents
      (add_sub_mul_mem_centralIdempotents a.property
          (mul_mem_centralIdempotents b.property c.property))).eq
  top := ⟨1, one_mem_centralIdempotents⟩
  bot := ⟨0, zero_mem_centralIdempotents⟩
  le_top a := mul_one (a : R)
  bot_le a := zero_mul (a : R)
  compl a := ⟨1 - (a : R), one_sub_mem_centralIdempotents a.property⟩
  inf_compl_le_bot a := show ((a : R) * (1 - (a : R))) * 0 = (a : R) * (1 - (a : R)) by
    rw [mul_zero, (isIdempotentElem_of_mem_centralIdempotents a.property).mul_one_sub_self]
  top_le_sup_compl a := show 1 * ((a : R) + (1 - (a : R)) - (a : R) * (1 - (a : R))) = 1 by
    rw [one_mul, (isIdempotentElem_of_mem_centralIdempotents a.property).mul_one_sub_self, sub_zero,
      add_sub_cancel]
  sdiff a b := ⟨(a : R) * (1 - (b : R)),
    mul_mem_centralIdempotents a.property (one_sub_mem_centralIdempotents b.property)⟩
  sdiff_eq _ _ := rfl
  himp a b := ⟨1 - (a : R) * (1 - (b : R)),
    one_sub_mem_centralIdempotents
      (mul_mem_centralIdempotents a.property (one_sub_mem_centralIdempotents b.property))⟩
  himp_eq a b := Subtype.ext <| by
    change 1 - (a : R) * (1 - (b : R)) = (b : R) + (1 - (a : R)) - (b : R) * (1 - (a : R))
    rw [mul_sub, mul_one, mul_sub, mul_one, mul_comm_of_mem_centralIdempotents a.property
        (b : R)]; abel

/-- Characterization of the absorption order on `TauCeti.centralIdempotents R`. -/
@[simp, grind =] theorem centralIdempotents_le_iff (e f : centralIdempotents R) :
    e ≤ f ↔ (e : R) * (f : R) = (e : R) := Iff.rfl

/-- Underlying ring element of the meet `e ⊓ f` in `TauCeti.centralIdempotents R`. -/
@[simp, grind =] theorem coe_centralIdempotents_inf (e f : centralIdempotents R) :
    ((e ⊓ f : centralIdempotents R) : R) = (e : R) * (f : R) := rfl

/-- Underlying ring element of the join `e ⊔ f` in `TauCeti.centralIdempotents R`. -/
@[simp, grind =] theorem coe_centralIdempotents_sup (e f : centralIdempotents R) :
    ((e ⊔ f : centralIdempotents R) : R) = (e : R) + (f : R) - (e : R) * (f : R) := rfl

/-- Underlying ring element of the complement `eᶜ` in `TauCeti.centralIdempotents R`. -/
@[simp, grind =] theorem coe_centralIdempotents_compl (e : centralIdempotents R) :
    ((eᶜ : centralIdempotents R) : R) = 1 - (e : R) := rfl

/-- Underlying ring element of `⊥` in `TauCeti.centralIdempotents R`. -/
@[simp, grind =] theorem coe_centralIdempotents_bot : ((⊥ : centralIdempotents R) : R) = 0 := rfl

/-- Underlying ring element of `⊤` in `TauCeti.centralIdempotents R`. -/
@[simp, grind =] theorem coe_centralIdempotents_top : ((⊤ : centralIdempotents R) : R) = 1 := rfl

/-- Underlying ring element of the difference `e \ f` in `TauCeti.centralIdempotents R`. -/
@[simp, grind =] theorem coe_centralIdempotents_sdiff (e f : centralIdempotents R) :
    ((e \ f : centralIdempotents R) : R) = (e : R) * (1 - (f : R)) := rfl

/-- Two central idempotents are disjoint in `centralIdempotents R` iff their product is `0`. -/
theorem disjoint_centralIdempotents_iff {e f : centralIdempotents R} :
    Disjoint e f ↔ (e : R) * (f : R) = 0 := by
  rw [disjoint_iff, Subtype.ext_iff, coe_centralIdempotents_inf, coe_centralIdempotents_bot]

/-- The supremum of a `SupIndep` finite family in `centralIdempotents R` equals its sum in `R`. -/
theorem coe_finset_sup_centralIdempotents_of_supIndep {ι : Type*} {s : Finset ι}
    {f : ι → centralIdempotents R} (hs : s.SupIndep f) :
    ((s.sup f : centralIdempotents R) : R) = ∑ i ∈ s, (f i : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hdisj : Disjoint (f a) (s.sup f) := by
      simpa only [Finset.erase_insert has] using
        (Finset.supIndep_iff_disjoint_erase.mp hs) a (Finset.mem_insert_self a s)
    rw [Finset.sup_insert, Finset.sum_insert has, coe_centralIdempotents_sup,
      disjoint_centralIdempotents_iff.mp hdisj, sub_zero,
      ih (hs.subset (Finset.subset_insert a s))]

variable (R) in
/-- Canonical order isomorphism between `centralIdempotents R` and
`{a : Subring.center R // IsIdempotentElem a}`. -/
def centralIdempotentsOrderIsoCenterIdempotents :
    centralIdempotents R ≃o {a : Subring.center R // IsIdempotentElem a} where
  toFun e := ⟨⟨e.val, (mem_centralIdempotents.mp e.property).2⟩,
    Subtype.ext (isIdempotentElem_of_mem_centralIdempotents e.property).eq⟩
  invFun a := ⟨a.val.val, mem_centralIdempotents.mpr ⟨congrArg Subtype.val a.property.eq,
      a.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change (⟨(a : R), _⟩ : Subring.center R) * ⟨(b : R), _⟩ = ⟨(a : R), _⟩ ↔ a ≤ b
    rw [Subtype.ext_iff, centralIdempotents_le_iff]; rfl

/-- Underlying ring element of `TauCeti.centralIdempotentsOrderIsoCenterIdempotents`. -/
@[simp, grind =] theorem coe_centralIdempotentsOrderIsoCenterIdempotents_apply
    (e : centralIdempotents R) :
    (((centralIdempotentsOrderIsoCenterIdempotents R e).val : Subring.center R) : R) =
        (e : R) := rfl

/-- Underlying ring element of the inverse of
`TauCeti.centralIdempotentsOrderIsoCenterIdempotents`. -/
@[simp, grind =] theorem coe_centralIdempotentsOrderIsoCenterIdempotents_symm_apply
    (a : {z : Subring.center R // IsIdempotentElem z}) :
    (((centralIdempotentsOrderIsoCenterIdempotents R).symm a : centralIdempotents R) : R) =
      (a.val : R) := rfl

variable (R) in
/-- The principal left-ideal map `e ↦ R e` embeds `centralIdempotents R` into `Ideal R`. -/
def centralIdempotentsIdealOrderEmbedding : centralIdempotents R ↪o Ideal R where
  toFun e := Ideal.span {(e : R)}
  inj' a b h := le_antisymm
    ((IsIdempotentElem.span_singleton_le_iff_mul_eq
      (isIdempotentElem_of_mem_centralIdempotents b.property)).mp h.le)
    ((IsIdempotentElem.span_singleton_le_iff_mul_eq
      (isIdempotentElem_of_mem_centralIdempotents a.property)).mp h.ge)
  map_rel_iff' {a b} :=
    (IsIdempotentElem.span_singleton_le_iff_mul_eq
      (isIdempotentElem_of_mem_centralIdempotents b.property)).trans
          (centralIdempotents_le_iff a b).symm

/-- Evaluation formula for `TauCeti.centralIdempotentsIdealOrderEmbedding`. -/
@[simp, grind =] theorem centralIdempotentsIdealOrderEmbedding_apply (e : centralIdempotents R) :
    centralIdempotentsIdealOrderEmbedding R e = Ideal.span {(e : R)} := rfl

/-- Central idempotents of the corner ring `b R b` of a central idempotent `b` are precisely the
central idempotents `c` of `R` absorbed by `b` (`c * b = c`). -/
theorem mem_centralIdempotents_corner_iff {b : R} (hb : b ∈ centralIdempotents R)
    (c : (isIdempotentElem_of_mem_centralIdempotents hb).Corner) :
    c ∈ centralIdempotents (isIdempotentElem_of_mem_centralIdempotents hb).Corner ↔
      c.val ∈ centralIdempotents R ∧ c.val * b = c.val := by
  let hb_idem := isIdempotentElem_of_mem_centralIdempotents hb
  rw [mem_centralIdempotents]
  refine ⟨fun ⟨hcidem, hccent⟩ ↦ ⟨mem_centralIdempotents.mpr ⟨congrArg Subtype.val hcidem.eq,
    Subring.mem_center_iff.mpr fun x ↦ ?_⟩, hb_idem.corner_val_mul c⟩, fun ⟨hcR, _⟩ ↦
    ⟨Subtype.ext (isIdempotentElem_of_mem_centralIdempotents hcR).eq,
      Subring.mem_center_iff.mpr fun g ↦ Subtype.ext
        (mul_comm_of_mem_centralIdempotents hcR g.val).symm⟩⟩
  have hval : (hb_idem.compress x).val * c.val = c.val * (hb_idem.compress x).val :=
    congrArg Subtype.val (Subring.mem_center_iff.mp hccent (hb_idem.compress x))
  simp only [IsIdempotentElem.val_compress] at hval
  calc x * c.val = x * (b * c.val) := by rw [hb_idem.mul_corner_val c]
    _ = (b * x) * (b * c.val) := by
        rw [← mul_assoc x b c.val, mul_comm_of_mem_centralIdempotents hb x, hb_idem.mul_corner_val
            c]
    _ = b * x * b * c.val := by simp only [mul_assoc]
    _ = c.val * (b * x * b) := hval
    _ = (c.val * b) * (x * b) := by simp only [mul_assoc]
    _ = c.val * (b * x) := by
        rw [hb_idem.corner_val_mul c, mul_comm_of_mem_centralIdempotents hb x]
    _ = c.val * x := by rw [← mul_assoc c.val b x, hb_idem.corner_val_mul c]
end BooleanAlgebra
end TauCeti

namespace RingEquiv
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
/-- Every ring isomorphism `σ : R ≃+* S` induces an order isomorphism
`TauCeti.centralIdempotents R ≃o TauCeti.centralIdempotents S`. -/
def centralIdempotentsOrderIso (σ : R ≃+* S) :
    TauCeti.centralIdempotents R ≃o TauCeti.centralIdempotents S where
  toEquiv := σ.centralIdempotentsCongr
  map_rel_iff' {a b} := by
    change (σ.centralIdempotentsCongr a : S) * (σ.centralIdempotentsCongr b : S) =
      (σ.centralIdempotentsCongr a : S) ↔ (a : R) * (b : R) = (a : R)
    rw [coe_centralIdempotentsCongr_apply, coe_centralIdempotentsCongr_apply, ← map_mul,
      σ.injective.eq_iff]

/-- Underlying value of `RingEquiv.centralIdempotentsOrderIso`. -/
@[simp, grind =] theorem coe_centralIdempotentsOrderIso_apply (σ : R ≃+* S)
    (e : TauCeti.centralIdempotents R) :
    (σ.centralIdempotentsOrderIso e : S) = σ e := σ.coe_centralIdempotentsCongr_apply e

/-- Underlying value of the inverse of `RingEquiv.centralIdempotentsOrderIso`. -/
@[grind =] theorem coe_centralIdempotentsOrderIso_symm_apply (σ : R ≃+* S)
    (e : TauCeti.centralIdempotents S) :
    (σ.centralIdempotentsOrderIso.symm e : R) = σ.symm e :=
  σ.coe_centralIdempotentsCongr_symm_apply e

/-- The inverse of `σ.centralIdempotentsOrderIso` is `σ.symm.centralIdempotentsOrderIso`. -/
@[simp, grind =] theorem centralIdempotentsOrderIso_symm (σ : R ≃+* S) :
    σ.centralIdempotentsOrderIso.symm = σ.symm.centralIdempotentsOrderIso :=
  OrderIso.ext <| funext fun _ ↦ Subtype.ext <| by
    rw [coe_centralIdempotentsOrderIso_symm_apply, coe_centralIdempotentsOrderIso_apply]

/-- `RingEquiv.centralIdempotentsOrderIso` sends `RingEquiv.refl` to `OrderIso.refl`. -/
@[simp] theorem centralIdempotentsOrderIso_refl :
    (RingEquiv.refl R).centralIdempotentsOrderIso = OrderIso.refl _ :=
  OrderIso.ext <| funext fun _ ↦ Subtype.ext <| by simp

/-- `RingEquiv.centralIdempotentsOrderIso` respects composition of ring isomorphisms. -/
@[simp] theorem centralIdempotentsOrderIso_trans (σ : R ≃+* S) (τ : S ≃+* T) :
    (σ.trans τ).centralIdempotentsOrderIso =
      σ.centralIdempotentsOrderIso.trans τ.centralIdempotentsOrderIso :=
  OrderIso.ext <| funext fun _ ↦ Subtype.ext <| by simp
end RingEquiv
/-! ### Block Idempotents and Finite Complete Orthogonal Block Families -/
namespace Ring
section Block
variable {R S : Type*} [Ring R] [Ring S]
/-- An element `b : R` is a *block idempotent* (or *centrally primitive idempotent*) of `R` if
`b` is a nonzero central idempotent admitting no nontrivial orthogonal central splitting. -/
def IsBlockIdempotent (b : R) : Prop :=
  b ∈ TauCeti.centralIdempotents R ∧ b ≠ 0 ∧
    ∀ c₁ c₂ : R, c₁ ∈ TauCeti.centralIdempotents R → c₂ ∈ TauCeti.centralIdempotents R →
      c₁ * c₂ = 0 → c₁ + c₂ = b → c₁ = 0 ∨ c₂ = 0

/-- Definitional unfolding of `Ring.IsBlockIdempotent`. -/
theorem isBlockIdempotent_def (b : R) : Ring.IsBlockIdempotent b =
    (b ∈ TauCeti.centralIdempotents R ∧ b ≠ 0 ∧ ∀ c₁ c₂ : R, c₁ ∈ TauCeti.centralIdempotents R →
      c₂ ∈ TauCeti.centralIdempotents R → c₁ * c₂ = 0 → c₁ + c₂ = b → c₁ = 0 ∨ c₂ = 0) := rfl

/-- Unfolding equivalence for `Ring.IsBlockIdempotent`. -/
@[simp, grind =] theorem isBlockIdempotent_iff {b : R} : Ring.IsBlockIdempotent b ↔
    b ∈ TauCeti.centralIdempotents R ∧ b ≠ 0 ∧ ∀ c₁ c₂ : R, c₁ ∈ TauCeti.centralIdempotents R →
      c₂ ∈ TauCeti.centralIdempotents R → c₁ * c₂ = 0 → c₁ + c₂ = b → c₁ = 0 ∨ c₂ = 0 := Iff.rfl

/-- A block idempotent belongs to `TauCeti.centralIdempotents R`. -/
theorem IsBlockIdempotent.mem_centralIdempotents {b : R} (hb : Ring.IsBlockIdempotent b) :
    b ∈ TauCeti.centralIdempotents R := hb.1

/-- A block idempotent is idempotent. -/
theorem IsBlockIdempotent.isIdempotentElem {b : R} (hb : Ring.IsBlockIdempotent b) :
    IsIdempotentElem b := TauCeti.isIdempotentElem_of_mem_centralIdempotents hb.1

/-- A block idempotent is multiplicatively central in `R`. -/
theorem IsBlockIdempotent.isMulCentral {b : R} (hb : Ring.IsBlockIdempotent b) :
    IsMulCentral b := Semigroup.mem_center_iff.mpr
  (Subring.mem_center_iff.mp (TauCeti.mem_centralIdempotents.mp hb.1).2)

/-- A block idempotent is nonzero. -/
theorem IsBlockIdempotent.ne_zero {b : R} (hb : Ring.IsBlockIdempotent b) : b ≠ 0 := hb.2.1

/-- `0` is never a block idempotent. -/
theorem not_isBlockIdempotent_zero : ¬ Ring.IsBlockIdempotent (0 : R) :=
  fun h ↦ h.ne_zero rfl

/-- In any domain `R`, the identity `1` is a block idempotent. -/
theorem isBlockIdempotent_one_of_isDomain [IsDomain R] : Ring.IsBlockIdempotent (1 : R) :=
  ⟨TauCeti.one_mem_centralIdempotents, one_ne_zero, fun _ _ _ _ h12 _ ↦ mul_eq_zero.mp h12⟩

/-- In the product `R × S` of two nontrivial rings, `1` is a nonzero central idempotent that is not
a block idempotent, splitting orthogonally as `(1, 0) + (0, 1)`. -/
theorem not_isBlockIdempotent_one_prod [Nontrivial R] [Nontrivial S] :
    ¬ Ring.IsBlockIdempotent (1 : R × S) := fun h ↦ by
  have hc₁ : ((1 : R), (0 : S)) ∈ TauCeti.centralIdempotents (R × S) :=
    TauCeti.mem_centralIdempotents.mpr ⟨Prod.ext (mul_one 1) (mul_zero 0),
      Subring.mem_center_iff.mpr fun g ↦ Prod.ext (by simp) (by simp)⟩
  have hc₂ : ((0 : R), (1 : S)) ∈ TauCeti.centralIdempotents (R × S) :=
    TauCeti.mem_centralIdempotents.mpr ⟨Prod.ext (mul_zero 0) (mul_one 1),
      Subring.mem_center_iff.mpr fun g ↦ Prod.ext (by simp) (by simp)⟩
  rcases h.2.2 (1, 0) (0, 1) hc₁ hc₂ (Prod.ext (mul_zero 1) (zero_mul 1))
    (Prod.ext (add_zero 1) (zero_add 1)) with h1 | h2
  · exact one_ne_zero (α := R) (congrArg Prod.fst h1)
  · exact one_ne_zero (α := S) (congrArg Prod.snd h2)

/-- `b : R` is a block idempotent iff `b` is an atom of `TauCeti.centralIdempotents R`. -/
theorem isBlockIdempotent_iff_exists_isAtom {b : R} :
    Ring.IsBlockIdempotent b ↔
      ∃ hb : b ∈ TauCeti.centralIdempotents R,
        IsAtom (⟨b, hb⟩ : TauCeti.centralIdempotents R) := by
  refine ⟨fun ⟨hb, hb0, hsplit⟩ ↦ ⟨hb, isAtom_iff_le_of_ge.mpr
    ⟨fun hbot ↦ hb0 (congrArg Subtype.val hbot), fun c hc0 hcb ↦ ?_⟩⟩, fun ⟨hb, hatom⟩ ↦
    ⟨hb, fun hb0 ↦ hatom.1 (Subtype.ext hb0), fun c₁ c₂ hc₁ _ h12 hsum ↦ ?_⟩⟩
  · have hcb' : (c : R) * b = (c : R) := hcb
    have hortho : (c : R) * (b - (c : R)) = 0 := by
      rw [mul_sub, hcb', (TauCeti.isIdempotentElem_of_mem_centralIdempotents c.property).eq,
          sub_self]
    rcases hsplit (c : R) (b - (c : R)) c.property
      (TauCeti.sub_mem_centralIdempotents_of_mul_eq c.property hb hcb') hortho
      (add_sub_cancel (c : R) b) with hc_zero | hdiff_zero
    · exact absurd (Subtype.ext hc_zero) hc0
    · exact (Subtype.ext (sub_eq_zero.mp hdiff_zero).symm).ge
  · have hc₁b : c₁ * b = c₁ := by
      rw [← hsum, mul_add, (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).eq, h12,
        add_zero]
    have hle : (⟨c₁, hc₁⟩ : TauCeti.centralIdempotents R) ≤ ⟨b, hb⟩ := hc₁b
    rcases hatom.le_iff.mp hle with hbot | htop
    · exact Or.inl (congrArg Subtype.val hbot)
    · have hc₁eq : c₁ = b := congrArg Subtype.val htop
      exact Or.inr (add_left_cancel ((hc₁eq ▸ hsum).trans (add_zero b).symm))

/-- A central idempotent `b` is an atom of `TauCeti.centralIdempotents R` iff its corner ring
`b R b` is nontrivial and has central idempotents `{0, 1}`. -/
theorem isAtom_centralIdempotents_iff_corner_eq_pair {b : R}
    (hb : b ∈ TauCeti.centralIdempotents R) :
    IsAtom (⟨b, hb⟩ : TauCeti.centralIdempotents R) ↔
      Nontrivial (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).Corner ∧
        TauCeti.centralIdempotents
          (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).Corner = {0, 1} := by
  let hb_idem := TauCeti.isIdempotentElem_of_mem_centralIdempotents hb
  refine ⟨fun hatom ↦ ⟨⟨1, 0, fun h10 ↦ hatom.1 (Subtype.ext
    (congrArg (fun x : hb_idem.Corner ↦ x.val) h10))⟩,
    Set.eq_of_subset_of_subset (fun c hc ↦ ?_) fun c hc ↦ ?_⟩, fun ⟨hnt, hpair⟩ ↦ ?_⟩
  · obtain ⟨hcR, hcb⟩ := (TauCeti.mem_centralIdempotents_corner_iff hb c).mp hc
    have hle : (⟨c.val, hcR⟩ : TauCeti.centralIdempotents R) ≤ ⟨b, hb⟩ := hcb
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hatom.le_iff.mp hle with hbot | htop
    · exact Or.inl (Subtype.ext (congrArg (fun x : TauCeti.centralIdempotents R ↦ (x : R)) hbot))
    · exact Or.inr (Subtype.ext (congrArg (fun x : TauCeti.centralIdempotents R ↦ (x : R)) htop))
  · rcases hc with rfl | rfl
    · exact TauCeti.zero_mem_centralIdempotents
    · exact TauCeti.one_mem_centralIdempotents
  · have hb0 : b ≠ 0 := fun hb0 ↦ by
      have : Nontrivial hb_idem.Corner := hnt
      have h10 : (1 : hb_idem.Corner) = 0 :=
        Subtype.ext (by rw [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero, hb0])
      exact one_ne_zero h10
    rw [isAtom_iff_le_of_ge]
    refine ⟨fun hbot ↦ hb0 (congrArg Subtype.val hbot), fun c hc0 hcb ↦ ?_⟩
    have hcb' : (c : R) * b = (c : R) := hcb
    let c' : hb_idem.Corner := ⟨(c : R), (Subsemigroup.mem_corner_iff hb_idem).mpr
      ⟨(TauCeti.mul_comm_of_mem_centralIdempotents hb (c : R)).trans hcb', hcb'⟩⟩
    have hc'mem := (TauCeti.mem_centralIdempotents_corner_iff hb c').mpr ⟨c.property, hcb'⟩
    rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hc'mem
    rcases hc'mem with hc'0 | hc'1
    · have hc_zero : (c : R) = 0 := congrArg (fun x : hb_idem.Corner ↦ x.val) hc'0
      exact absurd (Subtype.ext hc_zero) hc0
    · have hc_eq : (c : R) = b := congrArg (fun x : hb_idem.Corner ↦ x.val) hc'1
      exact (Subtype.ext hc_eq).ge

/-- **Three-Way Characterization of Block Idempotents** in an associative ring `R`. -/
theorem isBlockIdempotent_tfae (b : R) : List.TFAE
    [Ring.IsBlockIdempotent b,
     ∃ hb : b ∈ TauCeti.centralIdempotents R, IsAtom (⟨b, hb⟩ : TauCeti.centralIdempotents R),
     ∃ hb : b ∈ TauCeti.centralIdempotents R,
       Nontrivial (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).Corner ∧
         TauCeti.centralIdempotents
           (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).Corner = {0, 1}] := by
  tfae_have 1 ↔ 2 := isBlockIdempotent_iff_exists_isAtom
  tfae_have 2 ↔ 3 := exists_congr fun hb ↦ isAtom_centralIdempotents_iff_corner_eq_pair hb
  tfae_finish

/-- Ring isomorphisms preserve block idempotents. -/
theorem IsBlockIdempotent.map (σ : R ≃+* S) {b : R} (hb : Ring.IsBlockIdempotent b) :
    Ring.IsBlockIdempotent (σ b) := by
  obtain ⟨hmem, hatom⟩ := isBlockIdempotent_iff_exists_isAtom.mp hb
  have heq : σ.centralIdempotentsOrderIso ⟨b, hmem⟩ = ⟨σ b, σ.map_mem_centralIdempotents hmem⟩ :=
    Subtype.ext (σ.coe_centralIdempotentsOrderIso_apply ⟨b, hmem⟩)
  exact isBlockIdempotent_iff_exists_isAtom.mpr ⟨σ.map_mem_centralIdempotents hmem,
    heq ▸ (σ.centralIdempotentsOrderIso.isAtom_iff ⟨b, hmem⟩).mpr hatom⟩

/-- A ring isomorphism `σ : R ≃+* S` preserves and reflects `Ring.IsBlockIdempotent`. -/
@[grind =] theorem _root_.RingEquiv.isBlockIdempotent_iff (σ : R ≃+* S) {b : R} :
    Ring.IsBlockIdempotent (σ b) ↔ Ring.IsBlockIdempotent b :=
  ⟨fun h ↦ σ.symm_apply_apply b ▸ h.map σ.symm, fun h ↦ h.map σ⟩

/-- For any central idempotent `c` and block idempotent `b`, either `c * b = 0` or `c * b = b`. -/
theorem IsBlockIdempotent.mul_eq_zero_or_eq {b c : R} (hb : Ring.IsBlockIdempotent b)
    (hc : c ∈ TauCeti.centralIdempotents R) : c * b = 0 ∨ c * b = b := by
  have hortho : (c * b) * ((1 - c) * b) = 0 := by
    calc (c * b) * ((1 - c) * b) = c * (b * (1 - c)) * b := by simp only [mul_assoc]
      _ = (c * (1 - c)) * b * b := by
          rw [TauCeti.mul_comm_of_mem_centralIdempotents hb.1 (1 - c)]; simp only [mul_assoc]
      _ = 0 := by
          rw [(TauCeti.isIdempotentElem_of_mem_centralIdempotents hc).mul_one_sub_self, zero_mul,
            zero_mul]
  refine (hb.2.2 (c * b) ((1 - c) * b) (TauCeti.mul_mem_centralIdempotents hc hb.1)
    (TauCeti.mul_mem_centralIdempotents (TauCeti.one_sub_mem_centralIdempotents hc) hb.1)
    hortho (by rw [← add_mul, add_sub_cancel, one_mul])).imp id fun h2 ↦ ?_
  rw [sub_mul, one_mul, sub_eq_zero] at h2; exact h2.symm
end Block
end Ring

/-- Every primitive idempotent lying in `Subring.center R` is a block idempotent of `R`. -/
theorem TauCeti.IsPrimitiveIdempotent.isBlockIdempotent_of_mem_center {R : Type*} [Ring R] {b : R}
    (hprim : TauCeti.IsPrimitiveIdempotent b) (hcent : b ∈ Subring.center R) :
    Ring.IsBlockIdempotent b :=
  ⟨TauCeti.mem_centralIdempotents.mpr ⟨hprim.isIdempotentElem, hcent⟩, hprim.ne_zero,
    fun c₁ _ hc₁ hc₂ h12 hsum ↦ hprim.eq_zero_or_eq_zero_of_add
      (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁)
      (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₂) h12
      ((TauCeti.mul_comm_of_mem_centralIdempotents hc₂ c₁).trans h12) hsum⟩
namespace Matrix
/-- In `Matrix (Fin 2) (Fin 2) ℚ`, the identity `1` is a block idempotent. -/
theorem isBlockIdempotent_one_fin_two_rat :
    Ring.IsBlockIdempotent (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨TauCeti.one_mem_centralIdempotents, one_ne_zero, fun c₁ _ hc₁ _ _ hsum ↦ ?_⟩
  rw [TauCeti.centralIdempotents_eq_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁
  exact hc₁.imp id fun h1 ↦ add_left_cancel ((h1 ▸ hsum).trans (add_zero _).symm)

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, the identity `1 = E₀₀ + E₁₁` is not a primitive idempotent. -/
theorem not_isPrimitiveIdempotent_one_fin_two_rat :
    ¬ TauCeti.IsPrimitiveIdempotent (1 : Matrix (Fin 2) (Fin 2) ℚ) := fun hprim ↦ by
  let E₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let E₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  have h01 : E₀ * E₁ = 0 := by dsimp [E₀, E₁]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h10 : E₁ * E₀ = 0 := by dsimp [E₀, E₁]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have hsum : E₀ + E₁ = 1 := by
    simpa only [Fin.sum_univ_two] using
      (Matrix.sum_single_one : (∑ i : Fin 2, Matrix.single i i (1 : ℚ)) = 1)
  rcases hprim.eq_zero_or_eq_zero_of_add (Matrix.isIdempotentElem_single_one 0)
    (Matrix.isIdempotentElem_single_one 1) h01 h10 hsum with h0 | h1
  · exact one_ne_zero (α := ℚ) (by simpa [E₀] using congrFun (congrFun h0 (0 : Fin 2)) (0 : Fin 2))
  · exact one_ne_zero (α := ℚ) (by simpa [E₁] using congrFun (congrFun h1 (1 : Fin 2)) (1 : Fin 2))

/-- Strict separation between block idempotents and primitive idempotents on
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem isBlockIdempotent_one_and_not_isPrimitiveIdempotent_fin_two_rat :
    Ring.IsBlockIdempotent (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ TauCeti.IsPrimitiveIdempotent (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨isBlockIdempotent_one_fin_two_rat, not_isPrimitiveIdempotent_one_fin_two_rat⟩
end Matrix
section BlockFamily
variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {b : I → R}
/-- Every finite complete orthogonal family of block idempotents is injective. -/
theorem CompleteOrthogonalIdempotents.injective_of_isBlockIdempotent
    (hb : CompleteOrthogonalIdempotents b) (hblock : ∀ i, Ring.IsBlockIdempotent (b i)) :
    Function.Injective b := fun i j hij ↦ by
  by_contra hne
  have h0 : b i * b j = 0 := hb.ortho hne
  rw [← hij, (hb.idem i).eq] at h0; exact (hblock i).ne_zero h0

/-- Order isomorphism `TauCeti.centralIdempotents R ≃o Finset I` induced by a finite complete
orthogonal family `b : I → R` of block idempotents (`c ↦ {i | c * b i = b i}`). -/
noncomputable def TauCeti.centralIdempotentsOrderIsoFinset
    (hb : CompleteOrthogonalIdempotents b) (hblock : ∀ i, Ring.IsBlockIdempotent (b i)) :
    TauCeti.centralIdempotents R ≃o Finset I := by
  classical
  exact
    { toFun := fun c ↦ Finset.univ.filter fun i ↦ (c : R) * b i = b i
      invFun := fun s ↦ ⟨∑ i ∈ s, b i, TauCeti.sum_mem_centralIdempotents_of_orthogonal
        hb.toOrthogonalIdempotents (fun i ↦ (hblock i).1) s⟩
      left_inv := fun c ↦ Subtype.ext <| by
        calc (∑ i ∈ Finset.univ.filter (fun i ↦ (c : R) * b i = b i), b i)
            = ∑ i ∈ Finset.univ, if (c : R) * b i = b i then b i else 0 := by rw [Finset.sum_filter]
          _ = ∑ i ∈ Finset.univ, (c : R) * b i := Finset.sum_congr rfl fun i _ ↦ by
              rcases (hblock i).mul_eq_zero_or_eq c.property with h0 | h1
              · simp [h0, (hblock i).ne_zero.symm]
              · simp [h1]
          _ = (c : R) := by rw [← Finset.mul_sum, hb.complete, mul_one]
      right_inv := fun s ↦ by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(TauCeti.mul_comm_of_mem_centralIdempotents (hblock j).1 _).symm]
        by_cases hj : j ∈ s
        · simp [hb.toOrthogonalIdempotents.mul_sum_of_mem hj, hj]
        · simp [hb.toOrthogonalIdempotents.mul_sum_of_notMem hj, (hblock j).ne_zero.symm, hj]
      map_rel_iff' := fun {c₁ c₂} ↦ by
        change (Finset.univ.filter fun i ↦ (c₁ : R) * b i = b i) ≤
          (Finset.univ.filter fun i ↦ (c₂ : R) * b i = b i) ↔ c₁ ≤ c₂
        simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
          TauCeti.centralIdempotents_le_iff]
        refine ⟨fun hsub ↦ ?_, fun hle i hi ↦ ?_⟩
        · calc (c₁ : R) * (c₂ : R) = ∑ i, (c₁ : R) * (c₂ : R) * b i := by
                rw [← Finset.mul_sum, hb.complete, mul_one]
            _ = ∑ i, (c₁ : R) * b i := Finset.sum_congr rfl fun i _ ↦ by
                rcases (hblock i).mul_eq_zero_or_eq c₁.property with h0 | h1
                · rw [mul_assoc, TauCeti.mul_comm_of_mem_centralIdempotents c₂.property (b i),
                    ← mul_assoc, h0, zero_mul]
                · rw [mul_assoc, hsub h1, h1]
            _ = (c₁ : R) := by rw [← Finset.mul_sum, hb.complete, mul_one]
        · calc (c₂ : R) * b i = (c₂ : R) * ((c₁ : R) * b i) := by rw [hi]
            _ = ((c₁ : R) * (c₂ : R)) * b i := by
                rw [← mul_assoc, TauCeti.mul_comm_of_mem_centralIdempotents c₂.property (c₁ : R)]
            _ = b i := by rw [hle, hi] }

/-- Membership characterization for `TauCeti.centralIdempotentsOrderIsoFinset`. -/
@[simp] theorem TauCeti.mem_centralIdempotentsOrderIsoFinset_iff
    (hb : CompleteOrthogonalIdempotents b) (hblock : ∀ i, Ring.IsBlockIdempotent (b i))
    (c : TauCeti.centralIdempotents R) (i : I) :
    i ∈ TauCeti.centralIdempotentsOrderIsoFinset hb hblock c ↔ (c : R) * b i = b i := by
  classical
  change i ∈ Finset.univ.filter (fun j ↦ (c : R) * b j = b j) ↔ (c : R) * b i = b i; simp

/-- Underlying ring element of the inverse of `TauCeti.centralIdempotentsOrderIsoFinset`. -/
@[simp] theorem TauCeti.coe_centralIdempotentsOrderIsoFinset_symm_apply
    (hb : CompleteOrthogonalIdempotents b) (hblock : ∀ i, Ring.IsBlockIdempotent (b i))
    (s : Finset I) :
    (((TauCeti.centralIdempotentsOrderIsoFinset hb hblock).symm s :
      TauCeti.centralIdempotents R) : R) = ∑ i ∈ s, b i := by classical rfl

/-- Given a finite complete orthogonal family `b : I → R` of block idempotents, the set of all
block idempotents of `R` equals `Set.range b` intrinsically. -/
theorem CompleteOrthogonalIdempotents.setOf_isBlockIdempotent_eq_range
    (hb : CompleteOrthogonalIdempotents b) (hblock : ∀ i, Ring.IsBlockIdempotent (b i)) :
    {x : R | Ring.IsBlockIdempotent x} = Set.range b := by
  classical
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hblock i⟩
  obtain ⟨hx_mem, hx_atom⟩ := Ring.isBlockIdempotent_iff_exists_isAtom.mp hx
  let Φ := TauCeti.centralIdempotentsOrderIsoFinset hb hblock
  have hs_atom : IsAtom (Φ ⟨x, hx_mem⟩) := (Φ.isAtom_iff ⟨x, hx_mem⟩).mpr hx_atom
  obtain ⟨i, hi_mem⟩ := Finset.ne_empty_iff_nonempty.mp hs_atom.1
  have hi : Φ ⟨x, hx_mem⟩ = {i} :=
    ((hs_atom.le_iff.mp (Finset.singleton_subset_iff.mpr hi_mem)).resolve_left
      (Finset.singleton_nonempty i).ne_empty).symm
  have hsymm : ((Φ.symm (Φ ⟨x, hx_mem⟩) : TauCeti.centralIdempotents R) : R) =
      ((Φ.symm {i} : TauCeti.centralIdempotents R) : R) :=
    congrArg (fun t ↦ ((Φ.symm t : TauCeti.centralIdempotents R) : R)) hi
  rw [OrderIso.symm_apply_apply] at hsymm
  have hsum : (((TauCeti.centralIdempotentsOrderIsoFinset hb hblock).symm {i} :
      TauCeti.centralIdempotents R) : R) = b i := by
    rw [TauCeti.coe_centralIdempotentsOrderIsoFinset_symm_apply, Finset.sum_singleton]
  exact ⟨i, hsum.symm.trans hsymm.symm⟩

/-- For a finite complete orthogonal family `b : I → R` of block idempotents,
`Nat.card (TauCeti.centralIdempotents R) = 2 ^ Fintype.card I`. -/
theorem CompleteOrthogonalIdempotents.card_centralIdempotents_of_isBlockIdempotent
    (hb : CompleteOrthogonalIdempotents b) (hblock : ∀ i, Ring.IsBlockIdempotent (b i)) :
    Nat.card (TauCeti.centralIdempotents R) = 2 ^ Fintype.card I := by
  classical
  rw [Nat.card_congr (TauCeti.centralIdempotentsOrderIsoFinset hb hblock).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_finset]
end BlockFamily
/-! ### Gabriel–Lam Finite Block Decomposition Over Left Noetherian Rings -/
section Noetherian
variable (R : Type*) [Ring R] [IsNoetherianRing R]
namespace TauCeti
/-- Over a left Noetherian ring `R`, `TauCeti.centralIdempotents R` satisfies `WellFoundedGT`. -/
instance instWellFoundedGTCentralIdempotents : WellFoundedGT (centralIdempotents R) :=
  (centralIdempotentsIdealOrderEmbedding R).wellFoundedGT

/-- Over a left Noetherian ring `R`, `TauCeti.centralIdempotents R` satisfies `WellFoundedLT`. -/
instance instWellFoundedLTCentralIdempotents : WellFoundedLT (centralIdempotents R) :=
  (OrderIso.compl (centralIdempotents R)).toOrderEmbedding.wellFoundedLT
end TauCeti
/-- **Gabriel–Lam Finite Block Decomposition**: every left Noetherian ring `R` admits a finite
complete orthogonal family `b : Fin n → R` of block idempotents. -/
theorem Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent :
    ∃ (n : ℕ) (b : Fin n → R),
      CompleteOrthogonalIdempotents b ∧ ∀ i, Ring.IsBlockIdempotent (b i) := by
  classical
  obtain ⟨s, hatom, hindep, hsup⟩ :=
    TauCeti.exists_finset_isAtom_sup_eq (⊤ : TauCeti.centralIdempotents R)
  let σ : s ≃ Fin s.card := s.equivFin
  let f : Fin s.card → TauCeti.centralIdempotents R := fun i ↦ (σ.symm i).val
  let b : Fin s.card → R := fun i ↦ (f i : R)
  have hortho : Pairwise (fun i j ↦ b i * b j = 0) := fun i j hij ↦
    TauCeti.disjoint_centralIdempotents_iff.mp <| hindep.pairwiseDisjoint (σ.symm i).property
      (σ.symm j).property fun heq ↦ hij (σ.symm.injective (Subtype.ext heq))
  have hcomplete : ∑ i, b i = 1 := by
    calc ∑ i, b i = ∑ x : s, ((x : s).val : R) :=
          Fintype.sum_equiv σ.symm _ (fun x : s ↦ (x.val : R)) fun _ ↦ rfl
      _ = ∑ c ∈ s, (c : R) := Finset.sum_coe_sort s fun c ↦ (c : R)
      _ = ((s.sup id : TauCeti.centralIdempotents R) : R) :=
          (TauCeti.coe_finset_sup_centralIdempotents_of_supIndep hindep).symm
      _ = 1 := congrArg (fun x : TauCeti.centralIdempotents R ↦ (x : R)) hsup
  exact ⟨s.card, b, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨hortho, hcomplete⟩,
    fun i ↦ Ring.isBlockIdempotent_iff_exists_isAtom.mpr ⟨(f i).property, hatom (f i)
        (σ.symm i).property⟩⟩

/-- In any left Noetherian ring `R`, `TauCeti.centralIdempotents R` is finite. -/
theorem TauCeti.finite_centralIdempotents_of_isNoetherianRing :
    Finite (TauCeti.centralIdempotents R) := by
  obtain ⟨_, b, hb, hblock⟩ := Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent R
  exact Finite.of_equiv (Finset _) (TauCeti.centralIdempotentsOrderIsoFinset hb hblock).symm.toEquiv

/-- Every left Noetherian ring `R` decomposes into a finite product `R ≃+* ∀ i : Fin n, bᵢ R bᵢ`
of nontrivial centrally indecomposable corner rings. -/
theorem Ring.exists_ringEquiv_pi_corner_of_isNoetherianRing :
    ∃ (n : ℕ) (b : Fin n → R) (hb : CompleteOrthogonalIdempotents b),
      (∀ i, Ring.IsBlockIdempotent (b i)) ∧
      (∀ i, Nontrivial (hb.idem i).Corner ∧
        TauCeti.centralIdempotents (hb.idem i).Corner = {0, 1}) ∧
      Nonempty (R ≃+* ∀ i, (hb.idem i).Corner) := by
  obtain ⟨n, b, hb, hblock⟩ := Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent R
  refine ⟨n, b, hb, hblock, fun i ↦ ?_,
    ⟨hb.ringEquivOfIsMulCentral fun i ↦ (hblock i).isMulCentral⟩⟩
  obtain ⟨hbi, hatom⟩ := Ring.isBlockIdempotent_iff_exists_isAtom.mp (hblock i)
  exact (Ring.isAtom_centralIdempotents_iff_corner_eq_pair hbi).mp hatom
end Noetherian

end
