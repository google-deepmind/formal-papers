module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.Algebra.Ring.Idempotent.Pair
public import TauCeti.RingTheory.Idempotents.Hom

import TauCeti.RingTheory.Idempotents.Conjugate
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Matrix

/-!
# Kaplansky--von Neumann Equivalence, Unit Conjugacy, and Kato's Intertwiner

Let `R` be an associative ring or semiring with identity `1`. Two elements `e, f : R` are
*Kaplansky--von Neumann equivalent* (`Ring.IsKaplanskyEquiv e f`) when there exist `a ∈ e R f` and
`b ∈ f R e` with `a * b = e` and `b * a = f`, and *unit-conjugate* (`Ring.AreUnitConjugate e f`)
when `(u : R) * e * ↑u⁻¹ = f` for some `u : Rˣ`. Over a ring `R`, the *Kato--Koliha intertwiner*
`Ring.katoIntertwiner e f` is `e * f + (1 - e) * (1 - f)`.

1. **Corner rings and strict converse**: reflexivity of `Ring.IsKaplanskyEquiv` characterizes
   idempotents (`Ring.isKaplanskyEquiv_self_iff`), `Ring.IsKaplanskyEquiv` is symmetric and
   transitive and maps along multiplicative homomorphisms, and explicit witnesses `(a, b)` induce
   `he.Corner ≃+* hf.Corner` via `c ↦ b * c * a` (`IsIdempotentElem.cornerRingEquivOfMul`,
   `Ring.IsKaplanskyEquiv.cornerRingEquiv`), whereas `(Matrix.single 0 0 1, 0)` and `(0, 1)` in
   `Matrix (Fin 2) (Fin 2) ℚ × ℚ` have isomorphic corners without being Kaplansky equivalent.
2. **Module-theoretic characterizations (`List.TFAE`)**: `IsIdempotentElem.isKaplanskyEquiv_tfae`
   relates `Ring.IsKaplanskyEquiv e f`, `∃ x y, x * y = e ∧ y * x = f`, `R e ≃ₗ[R] R f`, and
   `e R ≃ₗ[Rᵐᵒᵖ] f R`; `IsIdempotentElem.areUnitConjugate_tfae` relates `Ring.AreUnitConjugate e f`,
   `e ~ f ∧ 1 - e ~ 1 - f`, and `(R e ≃ₗ[R] R f) ∧ (R(1 - e) ≃ₗ[R] R(1 - f))`.
3. **Dedekind-finite rigidity vs unilateral shift**: `Ring.isKaplanskyEquiv_one_iff` proves
   `e ~ 1 ↔ e = 1` under `[IsDedekindFiniteMonoid R]`, while `Ring.natFinsuppShiftProj` in
   `Module.End ℚ (ℕ →₀ ℚ)` satisfies `natFinsuppShiftProj ~ 1` with `natFinsuppShiftProj ≠ 1`.
4. **Kato's intertwiner and Jacobson radical invariance**: `Ring.katoIntertwiner e f` intertwines
   `(e, f)` and `(1 - e, 1 - f)` with `u(e, f) * u(f, e) = 1 - (e - f) ^ 2 = u(f, e) * u(e, f)`,
   conjugating `f` to `e` whenever `1 - (e - f) ^ 2` is a unit (`IsIdempotentElem.katoUnit`), and
   lifting both `Ring.AreUnitConjugate` and `Ring.IsKaplanskyEquiv` modulo any two-sided ideal
   `I ≤ Ring.jacobson R`.

## Main declarations

* `Ring.IsKaplanskyEquiv`, `Ring.AreUnitConjugate`, `Ring.katoIntertwiner`
* `IsIdempotentElem.cornerRingEquivOfMul`, `Ring.IsKaplanskyEquiv.cornerRingEquiv`,
  `Ring.prodMatrixRatCornerRingEquiv`, `Ring.not_isKaplanskyEquiv_prodMatrixRat`
* `IsIdempotentElem.isKaplanskyEquiv_tfae`, `IsIdempotentElem.areUnitConjugate_tfae`,
  `IsIdempotentElem.areUnitConjugate_iff_isKaplanskyEquiv`
* `Ring.isKaplanskyEquiv_one_iff`, `Ring.natFinsuppRightShift`, `Ring.natFinsuppLeftShift`,
  `Ring.natFinsuppShiftProj`
* `IsIdempotentElem.katoIntertwiner_mul_swap`, `IsIdempotentElem.katoUnit`,
  `IsIdempotentElem.areUnitConjugate_of_isUnit_one_sub_sq`,
  `IsIdempotentElem.areUnitConjugate_of_isNilpotent_sub`,
  `IsIdempotentElem.areUnitConjugate_of_sub_mem_jacobson`
* `Ideal.Quotient.isUnit_mk_iff_of_le_jacobson`,
  `IsIdempotentElem.areUnitConjugate_quotient_mk_iff`,
  `IsIdempotentElem.isKaplanskyEquiv_quotient_mk_iff`

## References

* Mina Doostalizadeh, Ahmad Moussavi, Peter Danchev, *Unit Uniquely Clean Rings*,
  arXiv:2509.17573 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Kaplansky--von Neumann equivalence, unit conjugacy, and Kato's intertwiner -/

namespace Ring
section KaplanskyDefs

variable {R : Type*} [Semiring R]

/-- Two elements `e, f` of a semiring `R` are *Kaplansky--von Neumann equivalent* if there exist
`a, b : R` satisfying `e * a = a`, `a * f = a`, `f * b = b`, `b * e = b`, `a * b = e`, and
`b * a = f`. -/
def IsKaplanskyEquiv (e f : R) : Prop :=
  ∃ a b : R, e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = f

/-- Unfolding equivalence for `Ring.IsKaplanskyEquiv`. -/
@[simp, grind =] theorem isKaplanskyEquiv_iff {e f : R} :
    IsKaplanskyEquiv e f ↔
      ∃ a b : R, e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = f := by rfl

/-- An element `e` of a semiring `R` is Kaplansky--von Neumann equivalent to itself if and only if
`e` is idempotent. -/
theorem isKaplanskyEquiv_self_iff {e : R} : IsKaplanskyEquiv e e ↔ IsIdempotentElem e := by
  refine ⟨?_, fun he ↦ ⟨e, e, he.eq, he.eq, he.eq, he.eq, he.eq, he.eq⟩⟩
  rintro ⟨a, b, _, haf, _, _, hab, hba⟩
  rw [IsIdempotentElem]
  calc e * e = a * (b * a) * b := by rw [← hab]; simp only [mul_assoc]
    _ = e := by rw [hba, haf, hab]

/-- In any nontrivial semiring `R`, `0` and `1` are not Kaplansky--von Neumann equivalent. -/
theorem not_isKaplanskyEquiv_zero_one [Nontrivial R] : ¬ IsKaplanskyEquiv (0 : R) 1 := by
  rintro ⟨a, b, h0a, _, _, _, _, hba⟩
  rw [zero_mul] at h0a
  rw [← h0a, mul_zero] at hba
  exact zero_ne_one hba
end KaplanskyDefs
section UnitConjugateDefs

variable {R : Type*} [Monoid R]

/-- Two elements `e, f` of a monoid `R` are *unit-conjugate* if `(u : R) * e * ↑u⁻¹ = f` for some
unit `u : Rˣ`. -/
def AreUnitConjugate (e f : R) : Prop :=
  ∃ u : Rˣ, (u : R) * e * ↑u⁻¹ = f

/-- Unfolding equivalence for `Ring.AreUnitConjugate`. -/
@[simp, grind =] theorem areUnitConjugate_iff {e f : R} :
    AreUnitConjugate e f ↔ ∃ u : Rˣ, (u : R) * e * ↑u⁻¹ = f := by rfl

/-- Unit conjugacy `(u : R) * e * ↑u⁻¹ = f` is equivalent to `(↑v⁻¹ : R) * e * v = f`. -/
theorem areUnitConjugate_iff_exists_inv_mul_mul {e f : R} :
    AreUnitConjugate e f ↔ ∃ v : Rˣ, (↑v⁻¹ : R) * e * v = f :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by simpa using hu⟩, fun ⟨v, hv⟩ ↦ ⟨v⁻¹, by simpa using hv⟩⟩

/-- Unit conjugacy is reflexive on any monoid. -/
@[refl] theorem AreUnitConjugate.refl (e : R) : AreUnitConjugate e e := ⟨1, by simp⟩

/-- Unit conjugacy is symmetric on any monoid. -/
@[symm]
theorem AreUnitConjugate.symm {e f : R} (h : AreUnitConjugate e f) : AreUnitConjugate f e := by
  rcases h with ⟨u, rfl⟩
  refine ⟨u⁻¹, ?_⟩
  calc (↑u⁻¹ : R) * ((u : R) * e * ↑u⁻¹) * ↑(u⁻¹)⁻¹
      = ((↑u⁻¹ : R) * u) * e * ((↑u⁻¹ : R) * u) := by simp only [inv_inv, mul_assoc]
    _ = e := by simp

/-- Unit conjugacy is transitive on any monoid. -/
@[trans] theorem AreUnitConjugate.trans {e f g : R} (hef : AreUnitConjugate e f)
    (hfg : AreUnitConjugate f g) : AreUnitConjugate e g := by
  rcases hef with ⟨u, rfl⟩
  rcases hfg with ⟨v, rfl⟩
  exact ⟨v * u, by simp [mul_inv_rev, mul_assoc]⟩

/-- Any monoid homomorphism preserves unit conjugacy. -/
theorem AreUnitConjugate.map {S F : Type*} [Monoid S] [FunLike F R S] [MonoidHomClass F R S]
    (φ : F) {e f : R} (h : AreUnitConjugate e f) : AreUnitConjugate (φ e) (φ f) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨Units.map (φ : R →* S) u, by simp [map_mul]⟩

/-- An element unit-conjugate to `1` in a monoid equals `1`. -/
theorem AreUnitConjugate.eq_one_of_right {e : R} (h : AreUnitConjugate e 1) : e = 1 := by
  rcases h.symm with ⟨u, rfl⟩; simp

/-- `1` is unit-conjugate to `e` in a monoid only when `e = 1`. -/
theorem AreUnitConjugate.eq_one_of_left {e : R} (h : AreUnitConjugate 1 e) : e = 1 := by
  rcases h with ⟨u, rfl⟩; simp

/-- An element is unit-conjugate to `1` if and only if it equals `1`. -/
theorem areUnitConjugate_one_right {e : R} : AreUnitConjugate e 1 ↔ e = 1 :=
  ⟨AreUnitConjugate.eq_one_of_right, fun h ↦ h ▸ AreUnitConjugate.refl (1 : R)⟩

/-- `1` is unit-conjugate to an element if and only if that element equals `1`. -/
theorem areUnitConjugate_one_left {e : R} : AreUnitConjugate 1 e ↔ e = 1 :=
  ⟨AreUnitConjugate.eq_one_of_left, fun h ↦ h ▸ AreUnitConjugate.refl (1 : R)⟩

/-- In any nontrivial semiring `S`, `0` and `1` are not unit-conjugate. -/
theorem not_areUnitConjugate_zero_one {S : Type*} [Semiring S] [Nontrivial S] :
    ¬ AreUnitConjugate (0 : S) 1 := by
  rw [areUnitConjugate_one_right]; exact zero_ne_one
end UnitConjugateDefs
section KatoDefs

variable {R : Type*} [Ring R]

/-- The *Kato--Koliha intertwiner* `u(e, f) := e * f + (1 - e) * (1 - f)` in a ring `R`. -/
def katoIntertwiner (e f : R) : R :=
  e * f + (1 - e) * (1 - f)

/-- Definitional unfolding of `Ring.katoIntertwiner`. -/
theorem katoIntertwiner_def (e f : R) :
    katoIntertwiner e f = e * f + (1 - e) * (1 - f) := by rfl

/-- Replacing `(e, f)` by `(1 - e, 1 - f)` leaves `katoIntertwiner` invariant. -/
@[simp, grind =] theorem katoIntertwiner_one_sub (e f : R) :
    katoIntertwiner (1 - e) (1 - f) = katoIntertwiner e f := by
  simp only [katoIntertwiner_def, sub_sub_cancel, add_comm]

/-- Unital ring homomorphisms commute with `Ring.katoIntertwiner`. -/
theorem map_katoIntertwiner {S F : Type*} [Ring S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (e f : R) : φ (katoIntertwiner e f) = katoIntertwiner (φ e) (φ f) := by
  simp only [katoIntertwiner_def, map_add, map_mul, map_sub, map_one]
end KatoDefs
end Ring

/-! ### Symmetry, transitivity, and corner ring isomorphism for Kaplansky equivalence -/

namespace IsIdempotentElem
section Semiring

variable {R : Type*} [Semiring R] {e f : R}

/-- An idempotent `e` is Kaplansky--von Neumann equivalent to itself. -/
theorem isKaplanskyEquiv_self (he : IsIdempotentElem e) : Ring.IsKaplanskyEquiv e e :=
  Ring.isKaplanskyEquiv_self_iff.mpr he

/-- Explicit corner ring isomorphism `e R e ≃+* f R f` constructed from mutual Kaplansky--von
Neumann witnesses `a ∈ e R f` and `b ∈ f R e` with `a * b = e` and `b * a = f`: sends
`c ↦ b * c * a` with two-sided inverse `d ↦ a * d * b`. -/
def cornerRingEquivOfMul (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (a b : R)
    (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b) (hbe : b * e = b)
    (hab : a * b = e) (hba : b * a = f) : he.Corner ≃+* hf.Corner where
  toFun c := ⟨b * c.val * a, (Subsemigroup.mem_corner_iff hf).mpr
    ⟨by rw [← mul_assoc, ← mul_assoc, hfb], by rw [mul_assoc, haf]⟩⟩
  invFun d := ⟨a * d.val * b, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by rw [← mul_assoc, ← mul_assoc, hea], by rw [mul_assoc, hbe]⟩⟩
  left_inv c := Subtype.ext <| by
    calc a * (b * c.val * a) * b = (a * b) * c.val * (a * b) := by simp only [mul_assoc]
      _ = c.val := by rw [hab, he.mul_corner_val, he.corner_val_mul]
  right_inv d := Subtype.ext <| by
    calc b * (a * d.val * b) * a = (b * a) * d.val * (b * a) := by simp only [mul_assoc]
      _ = d.val := by rw [hba, hf.mul_corner_val, hf.corner_val_mul]
  map_mul' c₁ c₂ := Subtype.ext <| by
    calc b * (c₁ * c₂).val * a = b * (c₁.val * (a * b) * c₂.val) * a := by
          rw [hab, he.corner_val_mul]; rfl
      _ = (b * c₁.val * a) * (b * c₂.val * a) := by simp only [mul_assoc]
  map_add' c₁ c₂ := Subtype.ext <| by
    change b * (c₁.val + c₂.val) * a = b * c₁.val * a + b * c₂.val * a; rw [mul_add, add_mul]

/-- Underlying value of `IsIdempotentElem.cornerRingEquivOfMul`. -/
@[simp, grind =]
theorem val_cornerRingEquivOfMul_apply (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (a b : R) (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b) (hbe : b * e = b)
    (hab : a * b = e) (hba : b * a = f) (c : he.Corner) :
    (he.cornerRingEquivOfMul hf a b hea haf hfb hbe hab hba c).val = b * c.val * a := by rfl

/-- Underlying value of the inverse of `IsIdempotentElem.cornerRingEquivOfMul`. -/
@[simp, grind =]
theorem val_cornerRingEquivOfMul_symm_apply (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (a b : R) (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b) (hbe : b * e = b)
    (hab : a * b = e) (hba : b * a = f) (d : hf.Corner) :
    ((he.cornerRingEquivOfMul hf a b hea haf hfb hbe hab hba).symm d).val = a * d.val * b := by rfl
end Semiring
section Ring

variable {R : Type*} [Ring R] {e : R}

/-- The Kato--Koliha intertwiner of an idempotent `e` with itself equals `1`. -/
@[simp, grind =]
theorem katoIntertwiner_self (he : IsIdempotentElem e) : Ring.katoIntertwiner e e = 1 := by
  rw [Ring.katoIntertwiner_def, he.eq, he.one_sub.eq, add_sub_cancel]
end Ring
end IsIdempotentElem

namespace Ring.IsKaplanskyEquiv
section Semiring

variable {R : Type*} [Semiring R] {e f g : R}

/-- Kaplansky--von Neumann equivalence is symmetric. -/
@[symm] theorem symm (h : IsKaplanskyEquiv e f) : IsKaplanskyEquiv f e := by
  rcases h with ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩
  exact ⟨b, a, hfb, hbe, hea, haf, hba, hab⟩

/-- Kaplansky--von Neumann equivalence is transitive: `(a, b)` and `(c, d)` compose to
`(a * c, d * b)`. -/
@[trans] theorem trans (hef : IsKaplanskyEquiv e f) (hfg : IsKaplanskyEquiv f g) :
    IsKaplanskyEquiv e g := by
  rcases hef with ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩
  rcases hfg with ⟨c, d, _, hcg, hgd, hdf, hcd, hdc⟩
  refine ⟨a * c, d * b, by rw [← mul_assoc, hea], by rw [mul_assoc, hcg],
    by rw [← mul_assoc, hgd], by rw [mul_assoc, hbe], ?_, ?_⟩
  · calc a * c * (d * b) = a * (c * d) * b := by simp only [mul_assoc]
      _ = e := by rw [hcd, haf, hab]
  · calc d * b * (a * c) = d * (b * a) * c := by simp only [mul_assoc]
      _ = g := by rw [hba, hdf, hdc]

/-- If `e` and `f` are Kaplansky--von Neumann equivalent, then `e` is idempotent. -/
theorem isIdempotentElem_left (h : IsKaplanskyEquiv e f) : IsIdempotentElem e :=
  isKaplanskyEquiv_self_iff.mp (h.trans h.symm)

/-- If `e` and `f` are Kaplansky--von Neumann equivalent, then `f` is idempotent. -/
theorem isIdempotentElem_right (h : IsKaplanskyEquiv e f) : IsIdempotentElem f :=
  h.symm.isIdempotentElem_left

/-- Any multiplicative homomorphism preserves Kaplansky--von Neumann equivalence. -/
theorem map {S F : Type*} [Semiring S] [FunLike F R S] [MulHomClass F R S]
    (φ : F) (h : IsKaplanskyEquiv e f) : IsKaplanskyEquiv (φ e) (φ f) := by
  rcases h with ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩
  exact ⟨φ a, φ b, by rw [← map_mul, hea], by rw [← map_mul, haf],
    by rw [← map_mul, hfb], by rw [← map_mul, hbe],
    by rw [← map_mul, hab], by rw [← map_mul, hba]⟩

/-- Chosen witness `a ∈ e R f` extracted from `h : IsKaplanskyEquiv e f`. -/
noncomputable def leftWitness (h : IsKaplanskyEquiv e f) : R := h.choose

/-- Chosen inverse witness `b ∈ f R e` extracted from `h : IsKaplanskyEquiv e f`. -/
noncomputable def rightWitness (h : IsKaplanskyEquiv e f) : R := h.choose_spec.choose

/-- Witness specification for `Ring.IsKaplanskyEquiv.leftWitness` and
`Ring.IsKaplanskyEquiv.rightWitness`. -/
theorem leftWitness_spec (h : IsKaplanskyEquiv e f) :
    e * h.leftWitness = h.leftWitness ∧ h.leftWitness * f = h.leftWitness ∧
      f * h.rightWitness = h.rightWitness ∧ h.rightWitness * e = h.rightWitness ∧
      h.leftWitness * h.rightWitness = e ∧ h.rightWitness * h.leftWitness = f :=
  h.choose_spec.choose_spec

/-- Any `h : IsKaplanskyEquiv e f` induces a corner ring isomorphism `e R e ≃+* f R f`. -/
noncomputable def cornerRingEquiv (h : IsKaplanskyEquiv e f) :
    h.isIdempotentElem_left.Corner ≃+* h.isIdempotentElem_right.Corner :=
  h.isIdempotentElem_left.cornerRingEquivOfMul h.isIdempotentElem_right
    h.leftWitness h.rightWitness
    h.leftWitness_spec.1 h.leftWitness_spec.2.1
    h.leftWitness_spec.2.2.1 h.leftWitness_spec.2.2.2.1
    h.leftWitness_spec.2.2.2.2.1 h.leftWitness_spec.2.2.2.2.2

/-- Underlying value of `Ring.IsKaplanskyEquiv.cornerRingEquiv`. -/
@[simp, grind =] theorem val_cornerRingEquiv_apply (h : IsKaplanskyEquiv e f)
    (c : h.isIdempotentElem_left.Corner) :
    (h.cornerRingEquiv c).val = h.rightWitness * c.val * h.leftWitness := by rfl

/-- Underlying value of the inverse of `Ring.IsKaplanskyEquiv.cornerRingEquiv`. -/
@[simp, grind =] theorem val_cornerRingEquiv_symm_apply (h : IsKaplanskyEquiv e f)
    (d : h.isIdempotentElem_right.Corner) :
    (h.cornerRingEquiv.symm d).val = h.leftWitness * d.val * h.rightWitness := by rfl
end Semiring
end Ring.IsKaplanskyEquiv

/-! ### Strict converse counterexample: isomorphic corners without Kaplansky equivalence -/

namespace Ring
section ProdCounterexample

/-- The idempotent `(E₁₁, 0)` in the product ring `Matrix (Fin 2) (Fin 2) ℚ × ℚ`. -/
def prodMatrixRatLeftIdemp : Matrix (Fin 2) (Fin 2) ℚ × ℚ := (Matrix.single 0 0 1, 0)

/-- The idempotent `(0, 1)` in the product ring `Matrix (Fin 2) (Fin 2) ℚ × ℚ`. -/
def prodMatrixRatRightIdemp : Matrix (Fin 2) (Fin 2) ℚ × ℚ := (0, 1)

/-- Definitional unfolding of `Ring.prodMatrixRatLeftIdemp`. -/
theorem prodMatrixRatLeftIdemp_def :
    prodMatrixRatLeftIdemp = ((Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ), (0 : ℚ)) := by rfl

/-- Definitional unfolding of `Ring.prodMatrixRatRightIdemp`. -/
theorem prodMatrixRatRightIdemp_def :
    prodMatrixRatRightIdemp = ((0 : Matrix (Fin 2) (Fin 2) ℚ), (1 : ℚ)) := by rfl

/-- `prodMatrixRatLeftIdemp = (E₁₁, 0)` is idempotent in `Matrix (Fin 2) (Fin 2) ℚ × ℚ`. -/
theorem isIdempotentElem_prodMatrixRatLeftIdemp : IsIdempotentElem prodMatrixRatLeftIdemp := by
  rw [IsIdempotentElem, prodMatrixRatLeftIdemp_def, Prod.mk_mul_mk, zero_mul]
  exact Prod.ext (Matrix.isIdempotentElem_single_one (α := ℚ) (0 : Fin 2)).eq rfl

/-- `prodMatrixRatRightIdemp = (0, 1)` is idempotent in `Matrix (Fin 2) (Fin 2) ℚ × ℚ`. -/
theorem isIdempotentElem_prodMatrixRatRightIdemp : IsIdempotentElem prodMatrixRatRightIdemp := by
  simp [IsIdempotentElem, prodMatrixRatRightIdemp_def]

/-- Explicit ring isomorphism between the corners of `e = (E₁₁, 0)` and `f = (0, 1)` in
`Matrix (Fin 2) (Fin 2) ℚ × ℚ`, sending `c ↦ (0, c.1.1 0 0)` with inverse
`d ↦ (Matrix.single 0 0 d.1.2, 0)`. -/
def prodMatrixRatCornerRingEquiv :
    isIdempotentElem_prodMatrixRatLeftIdemp.Corner ≃+*
      isIdempotentElem_prodMatrixRatRightIdemp.Corner where
  toFun c := ⟨(0, c.val.1 0 0),
    (Subsemigroup.mem_corner_iff isIdempotentElem_prodMatrixRatRightIdemp).mpr
      ⟨by simp [prodMatrixRatRightIdemp_def], by simp [prodMatrixRatRightIdemp_def]⟩⟩
  invFun d := ⟨(Matrix.single 0 0 d.val.2, 0),
    (Subsemigroup.mem_corner_iff isIdempotentElem_prodMatrixRatLeftIdemp).mpr
      ⟨by simp [prodMatrixRatLeftIdemp_def], by simp [prodMatrixRatLeftIdemp_def]⟩⟩
  left_inv c := Subtype.ext <| by
    obtain ⟨hl, hr⟩ :=
      (Subsemigroup.mem_corner_iff isIdempotentElem_prodMatrixRatLeftIdemp).mp c.property
    have hfst : c.val.1 ∈ Subsemigroup.corner (Matrix.single (0 : Fin 2) 0 (1 : ℚ)) :=
      (Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one 0)).mpr
        ⟨congrArg Prod.fst hl, congrArg Prod.fst hr⟩
    have hsnd : c.val.2 = 0 := by
      simpa [prodMatrixRatLeftIdemp_def] using (congrArg Prod.snd hl).symm
    exact Prod.ext (Matrix.single_apply_eq_of_mem_corner hfst) hsnd.symm
  right_inv d := Subtype.ext <| by
    obtain ⟨hl, _⟩ :=
      (Subsemigroup.mem_corner_iff isIdempotentElem_prodMatrixRatRightIdemp).mp d.property
    have hfst : d.val.1 = 0 := by
      simpa [prodMatrixRatRightIdemp_def] using (congrArg Prod.fst hl).symm
    exact Prod.ext hfst.symm (by simp)
  map_mul' x y := Subtype.ext <| by
    obtain ⟨hlx, hrx⟩ :=
      (Subsemigroup.mem_corner_iff isIdempotentElem_prodMatrixRatLeftIdemp).mp x.property
    obtain ⟨hly, hry⟩ :=
      (Subsemigroup.mem_corner_iff isIdempotentElem_prodMatrixRatLeftIdemp).mp y.property
    have hx : Matrix.single (0 : Fin 2) 0 (x.val.1 0 0) = x.val.1 :=
      Matrix.single_apply_eq_of_mem_corner
        ((Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one 0)).mpr
          ⟨congrArg Prod.fst hlx, congrArg Prod.fst hrx⟩)
    have hy : Matrix.single (0 : Fin 2) 0 (y.val.1 0 0) = y.val.1 :=
      Matrix.single_apply_eq_of_mem_corner
        ((Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one 0)).mpr
          ⟨congrArg Prod.fst hly, congrArg Prod.fst hry⟩)
    rw [IsIdempotentElem.Corner.val_mul]
    refine Prod.ext (zero_mul 0).symm ?_
    change (x.val.1 * y.val.1) 0 0 = x.val.1 0 0 * y.val.1 0 0
    rw [← hx, ← hy]; simp
  map_add' x y := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.val_add]; exact Prod.ext (zero_add 0).symm rfl

/-- Underlying value of `Ring.prodMatrixRatCornerRingEquiv`. -/
@[simp, grind =] theorem val_prodMatrixRatCornerRingEquiv_apply
    (c : isIdempotentElem_prodMatrixRatLeftIdemp.Corner) :
    (prodMatrixRatCornerRingEquiv c).val = (0, c.val.1 0 0) := by rfl

/-- Underlying value of the inverse of `Ring.prodMatrixRatCornerRingEquiv`. -/
@[simp, grind =] theorem val_prodMatrixRatCornerRingEquiv_symm_apply
    (d : isIdempotentElem_prodMatrixRatRightIdemp.Corner) :
    (prodMatrixRatCornerRingEquiv.symm d).val = (Matrix.single 0 0 d.val.2, 0) := by rfl

/-- Although `e = (E₁₁, 0)` and `f = (0, 1)` have isomorphic corner rings in the nontrivial ring
`Matrix (Fin 2) (Fin 2) ℚ × ℚ`, they are not Kaplansky--von Neumann equivalent. -/
theorem not_isKaplanskyEquiv_prodMatrixRat :
    ¬ IsKaplanskyEquiv prodMatrixRatLeftIdemp prodMatrixRatRightIdemp := by
  rintro ⟨a, b, hea, haf, _, _, hab, _⟩
  have ha1 : a.1 = 0 := by simpa [prodMatrixRatRightIdemp_def] using (congrArg Prod.fst haf).symm
  have ha2 : a.2 = 0 := by simpa [prodMatrixRatLeftIdemp_def] using (congrArg Prod.snd hea).symm
  have ha0 : a = 0 := Prod.ext ha1 ha2
  rw [ha0, zero_mul] at hab
  have h := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℚ × ℚ ↦ x.1 0 0) hab
  simp [prodMatrixRatLeftIdemp_def] at h
end ProdCounterexample
end Ring

namespace Matrix
section MatrixWitnesses

variable {R : Type*} [Semiring R]

/-- In `Matrix (Fin 2) (Fin 2) R`, the diagonal idempotents `Matrix.single 0 0 1` and
`Matrix.single 1 1 1` are unit-conjugate via the swap involution matrix. -/
theorem areUnitConjugate_single_zero_one :
    Ring.AreUnitConjugate (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R))
      (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : R)) := by
  let P : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1 + Matrix.single 1 0 1
  have hP2 : P * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨P, P, hP2, hP2⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- In `Matrix (Fin 2) (Fin 2) R`, the diagonal idempotents `Matrix.single 0 0 1` and
`Matrix.single 1 1 1` are Kaplansky--von Neumann equivalent. -/
theorem isKaplanskyEquiv_single_zero_one :
    Ring.IsKaplanskyEquiv (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R))
      (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : R)) :=
  ⟨Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R),
    Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R),
    by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Over any nontrivial semiring `R`, `Matrix (Fin 2) (Fin 2) R` contains distinct idempotents that
are both unit-conjugate and Kaplansky--von Neumann equivalent. -/
theorem exists_distinct_areUnitConjugate_fin_two [Nontrivial R] :
    ∃ e f : Matrix (Fin 2) (Fin 2) R,
      IsIdempotentElem e ∧ IsIdempotentElem f ∧ e ≠ f ∧
        Ring.AreUnitConjugate e f ∧ Ring.IsKaplanskyEquiv e f :=
  ⟨Matrix.single 0 0 1, Matrix.single 1 1 1, Matrix.isIdempotentElem_single_one 0,
    Matrix.isIdempotentElem_single_one 1,
    fun h ↦ one_ne_zero (α := R) (by simpa using congrFun (congrFun h 0) 0),
    areUnitConjugate_single_zero_one, isKaplanskyEquiv_single_zero_one⟩

end MatrixWitnesses
end Matrix

/-! ### Four-way characterization of Kaplansky equivalence and three-way unit conjugacy -/

namespace IsIdempotentElem
section KaplanskyTFAE

variable {R : Type*} [Semiring R] {e f : R}

private lemma op_isIdempotentElem (he : IsIdempotentElem e) :
    IsIdempotentElem (MulOpposite.op e) := by
  simpa [IsIdempotentElem, ← MulOpposite.op_mul] using congrArg MulOpposite.op he.eq

/-- For idempotents `e, f` in a semiring `R`, `Ring.IsKaplanskyEquiv e f` holds if and only if
there exist `x, y : R` such that `x * y = e` and `y * x = f`. -/
theorem isKaplanskyEquiv_iff_exists_mul_eq (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Ring.IsKaplanskyEquiv e f ↔ ∃ x y : R, x * y = e ∧ y * x = f := by
  refine ⟨fun ⟨a, b, _, _, _, _, hab, hba⟩ ↦ ⟨a, b, hab, hba⟩, ?_⟩
  rintro ⟨x, y, hxy, hyx⟩
  refine ⟨e * x * f, f * y * e, by simp only [← mul_assoc, he.eq],
    by simp only [mul_assoc, hf.eq], by simp only [← mul_assoc, hf.eq],
    by simp only [mul_assoc, he.eq], ?_, ?_⟩
  · calc e * x * f * (f * y * e) = e * x * (f * f) * y * e := by simp only [mul_assoc]
      _ = e * x * (y * x) * y * e := by rw [hf.eq, ← hyx]
      _ = e * (x * y) * (x * y) * e := by simp only [mul_assoc]
      _ = e := by simp only [hxy, he.eq]
  · calc f * y * e * (e * x * f) = f * y * (e * e) * x * f := by simp only [mul_assoc]
      _ = f * y * (x * y) * x * f := by rw [he.eq, ← hxy]
      _ = f * (y * x) * (y * x) * f := by simp only [mul_assoc]
      _ = f := by simp only [hyx, hf.eq]

/-- Kaplansky--von Neumann equivalence of idempotents is invariant under `MulOpposite.op`. -/
theorem isKaplanskyEquiv_op_iff (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Ring.IsKaplanskyEquiv (MulOpposite.op e) (MulOpposite.op f) ↔ Ring.IsKaplanskyEquiv e f := by
  rw [(op_isIdempotentElem he).isKaplanskyEquiv_iff_exists_mul_eq (op_isIdempotentElem hf),
    he.isKaplanskyEquiv_iff_exists_mul_eq hf]
  exact ⟨fun ⟨x, y, hxy, hyx⟩ ↦ ⟨MulOpposite.unop y, MulOpposite.unop x,
      by simpa using congrArg MulOpposite.unop hxy, by simpa using congrArg MulOpposite.unop hyx⟩,
    fun ⟨x, y, hxy, hyx⟩ ↦ ⟨MulOpposite.op y, MulOpposite.op x,
      by rw [← MulOpposite.op_mul, hxy], by rw [← MulOpposite.op_mul, hyx]⟩⟩

/-- Right multiplication by mutual Kaplansky--von Neumann witnesses `a ∈ e R f` and `b ∈ f R e`
constructs an explicit left `R`-linear equivalence `(Ideal.span {e} : Ideal R) ≃ₗ[R] Ideal.span
{f}`. -/
def spanSingletonLinearEquivOfMul (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (a b : R) (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b) (hbe : b * e = b)
    (hab : a * b = e) (hba : b * a = f) : (Ideal.span {e} : Ideal R) ≃ₗ[R] Ideal.span {f} :=
  let a' : TauCeti.cornerSubmodule ℕ e f :=
    ⟨a, (TauCeti.mem_cornerSubmodule_iff (k := ℕ) he hf).mpr (by rw [hea, haf])⟩
  let b' : TauCeti.cornerSubmodule ℕ f e :=
    ⟨b, (TauCeti.mem_cornerSubmodule_iff (k := ℕ) hf he).mpr (by rw [hfb, hbe])⟩
  LinearEquiv.ofLinearMap (TauCeti.cornerToSpanSingletonHom a')
    (TauCeti.cornerToSpanSingletonHom b')
    (by
      ext y; obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.property
      simp only [LinearMap.comp_apply, TauCeti.coe_cornerToSpanSingletonHom_apply,
        LinearMap.id_apply]
      change (y : R) * b * a = y; rw [mul_assoc, hba, ← hr, mul_assoc, hf.eq])
    (by
      ext x; obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.property
      simp only [LinearMap.comp_apply, TauCeti.coe_cornerToSpanSingletonHom_apply,
        LinearMap.id_apply]
      change (x : R) * a * b = x; rw [mul_assoc, hab, ← hr, mul_assoc, he.eq])

/-- Underlying value of `IsIdempotentElem.spanSingletonLinearEquivOfMul`. -/
@[simp, grind =]
theorem coe_spanSingletonLinearEquivOfMul_apply (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f)
    (a b : R) (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b) (hbe : b * e = b)
    (hab : a * b = e) (hba : b * a = f) (x : Ideal.span {e}) :
    (he.spanSingletonLinearEquivOfMul hf a b hea haf hfb hbe hab hba x : R) = (x : R) * a :=
  TauCeti.coe_cornerToSpanSingletonHom_apply
    ⟨a, (TauCeti.mem_cornerSubmodule_iff (k := ℕ) he hf).mpr (by rw [hea, haf])⟩ x

/-- Underlying value of the inverse of `IsIdempotentElem.spanSingletonLinearEquivOfMul`. -/
@[simp, grind =] theorem coe_spanSingletonLinearEquivOfMul_symm_apply (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (a b : R) (hea : e * a = a) (haf : a * f = a)
    (hfb : f * b = b) (hbe : b * e = b) (hab : a * b = e) (hba : b * a = f) (y : Ideal.span {f}) :
    ((he.spanSingletonLinearEquivOfMul hf a b hea haf hfb hbe hab hba).symm y : R) = (y : R) * b :=
  TauCeti.coe_cornerToSpanSingletonHom_apply
    ⟨b, (TauCeti.mem_cornerSubmodule_iff (k := ℕ) hf he).mpr (by rw [hfb, hbe])⟩ y
end KaplanskyTFAE
section RingCharacterizations

variable {R : Type*} [Ring R] {e f : R}

/-- For idempotents `e, f` in a ring `R`, `Ring.IsKaplanskyEquiv e f` holds if and only if the
principal left ideals `R e` and `R f` are isomorphic as left `R`-modules. -/
theorem isKaplanskyEquiv_iff_nonempty_linearEquiv (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    Ring.IsKaplanskyEquiv e f ↔ Nonempty ((Ideal.span {e} : Ideal R) ≃ₗ[R] Ideal.span {f}) :=
  ⟨fun ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩ ↦
      ⟨he.spanSingletonLinearEquivOfMul hf a b hea haf hfb hbe hab hba⟩,
    fun ⟨φ⟩ ↦ he.exists_mul_eq_of_linearEquiv hf φ⟩

/-- For idempotents `e, f` in a ring `R`, `Ring.IsKaplanskyEquiv e f` holds if and only if the
principal right ideals `e R` and `f R` are isomorphic as right `R`-modules (`Rᵐᵒᵖ`-modules). -/
theorem isKaplanskyEquiv_iff_nonempty_op_linearEquiv (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    Ring.IsKaplanskyEquiv e f ↔
      Nonempty ((Ideal.span {MulOpposite.op e} : Ideal Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ]
        Ideal.span {MulOpposite.op f}) := by
  rw [← he.isKaplanskyEquiv_op_iff hf,
    (op_isIdempotentElem he).isKaplanskyEquiv_iff_nonempty_linearEquiv (op_isIdempotentElem hf)]

/-- **Four-way characterization of Kaplansky--von Neumann equivalence** for idempotents `e, f` in a
ring `R`: `e ~ f`, `∃ x y, x * y = e ∧ y * x = f`, `R e ≃ₗ[R] R f`, and `e R ≃ₗ[Rᵐᵒᵖ] f R`. -/
theorem isKaplanskyEquiv_tfae (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    List.TFAE
      [Ring.IsKaplanskyEquiv e f,
       ∃ x y : R, x * y = e ∧ y * x = f,
       Nonempty ((Ideal.span {e} : Ideal R) ≃ₗ[R] Ideal.span {f}),
       Nonempty ((Ideal.span {MulOpposite.op e} : Ideal Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ]
         Ideal.span {MulOpposite.op f})] := by
  tfae_have 1 ↔ 2 := he.isKaplanskyEquiv_iff_exists_mul_eq hf
  tfae_have 1 ↔ 3 := he.isKaplanskyEquiv_iff_nonempty_linearEquiv hf
  tfae_have 1 ↔ 4 := he.isKaplanskyEquiv_iff_nonempty_op_linearEquiv hf
  tfae_finish

/-- Unit conjugacy in a ring preserves complementary elements `1 - e` and `1 - f`. -/
theorem _root_.Ring.AreUnitConjugate.one_sub (h : Ring.AreUnitConjugate e f) :
    Ring.AreUnitConjugate (1 - e) (1 - f) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u, by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]⟩

/-- Unit-conjugate idempotents in a ring `R` are Kaplansky--von Neumann equivalent. -/
theorem isKaplanskyEquiv_of_areUnitConjugate (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : Ring.AreUnitConjugate e f) : Ring.IsKaplanskyEquiv e f := by
  rcases h with ⟨u, rfl⟩
  rw [he.isKaplanskyEquiv_iff_exists_mul_eq hf]
  refine ⟨e * ↑u⁻¹, (u : R) * e, ?_, ?_⟩
  · calc e * ↑u⁻¹ * ((u : R) * e) = e * ((↑u⁻¹ : R) * u) * e := by simp only [mul_assoc]
      _ = e := by simp [he.eq]
  · calc (u : R) * e * (e * ↑u⁻¹) = (u : R) * (e * e) * ↑u⁻¹ := by simp only [mul_assoc]
      _ = (u : R) * e * ↑u⁻¹ := by rw [he.eq]

/-- Idempotents `e, f` in a ring `R` are unit-conjugate if and only if `e ~ f` and
`1 - e ~ 1 - f`. -/
theorem areUnitConjugate_iff_isKaplanskyEquiv (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Ring.AreUnitConjugate e f ↔
      Ring.IsKaplanskyEquiv e f ∧ Ring.IsKaplanskyEquiv (1 - e) (1 - f) := by
  refine ⟨fun h ↦ ⟨he.isKaplanskyEquiv_of_areUnitConjugate hf h,
      he.one_sub.isKaplanskyEquiv_of_areUnitConjugate hf.one_sub h.one_sub⟩, ?_⟩
  rintro ⟨h1, h2⟩
  obtain ⟨φ⟩ := (he.isKaplanskyEquiv_iff_nonempty_linearEquiv hf).mp h1
  obtain ⟨ψ⟩ := (he.one_sub.isKaplanskyEquiv_iff_nonempty_linearEquiv hf.one_sub).mp h2
  exact Ring.areUnitConjugate_iff_exists_inv_mul_mul.mpr
    (he.exists_units_mul_mul_eq_of_linearEquiv hf φ ψ)

/-- Idempotents `e, f` in a ring `R` are unit-conjugate if and only if `R e ≃ₗ[R] R f` and
`R(1 - e) ≃ₗ[R] R(1 - f)`. -/
theorem areUnitConjugate_iff_nonempty_linearEquiv (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    Ring.AreUnitConjugate e f ↔
      Nonempty ((Ideal.span {e} : Ideal R) ≃ₗ[R] Ideal.span {f}) ∧
        Nonempty ((Ideal.span {1 - e} : Ideal R) ≃ₗ[R] Ideal.span {1 - f}) := by
  rw [he.areUnitConjugate_iff_isKaplanskyEquiv hf,
    he.isKaplanskyEquiv_iff_nonempty_linearEquiv hf,
    he.one_sub.isKaplanskyEquiv_iff_nonempty_linearEquiv hf.one_sub]

/-- **Three-way characterization of unit conjugacy** for idempotents `e, f` in a ring `R`. -/
theorem areUnitConjugate_tfae (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    List.TFAE
      [Ring.AreUnitConjugate e f,
       Ring.IsKaplanskyEquiv e f ∧ Ring.IsKaplanskyEquiv (1 - e) (1 - f),
       Nonempty ((Ideal.span {e} : Ideal R) ≃ₗ[R] Ideal.span {f}) ∧
         Nonempty ((Ideal.span {1 - e} : Ideal R) ≃ₗ[R] Ideal.span {1 - f})] := by
  tfae_have 1 ↔ 2 := he.areUnitConjugate_iff_isKaplanskyEquiv hf
  tfae_have 1 ↔ 3 := he.areUnitConjugate_iff_nonempty_linearEquiv hf
  tfae_finish

/-- Any element unit-conjugate to an idempotent `e` in a monoid is itself idempotent. -/
theorem of_areUnitConjugate {M : Type*} [Monoid M] {e' f' : M} (he' : IsIdempotentElem e')
    (h : Ring.AreUnitConjugate e' f') : IsIdempotentElem f' := by
  rcases h with ⟨u, rfl⟩
  rw [IsIdempotentElem]
  calc (u : M) * e' * ↑u⁻¹ * ((u : M) * e' * ↑u⁻¹)
      = (u : M) * e' * ((↑u⁻¹ : M) * u) * e' * ↑u⁻¹ := by simp only [mul_assoc]
    _ = (u : M) * e' * ↑u⁻¹ := by simp [mul_assoc, he'.eq]
end RingCharacterizations
end IsIdempotentElem

/-! ### Dedekind-finite rigidity versus unilateral shift equivalence -/

namespace Ring
section DedekindFinite

variable {R : Type*} [Semiring R] [IsDedekindFiniteMonoid R] {e : R}

/-- In any Dedekind-finite semiring `R`, `e` is Kaplansky--von Neumann equivalent to `1` iff
`e = 1`. -/
@[grind =] theorem isKaplanskyEquiv_one_iff : IsKaplanskyEquiv e 1 ↔ e = 1 :=
  ⟨fun ⟨_, _, _, _, _, _, hab, hba⟩ ↦ hab.symm.trans (mul_eq_one_symm hba),
    by rintro rfl; exact IsIdempotentElem.one.isKaplanskyEquiv_self⟩

/-- Symmetric form: in a Dedekind-finite semiring `R`, `1 ~ e ↔ e = 1`. -/
@[grind =] theorem one_isKaplanskyEquiv_iff : IsKaplanskyEquiv 1 e ↔ e = 1 :=
  ⟨fun h ↦ isKaplanskyEquiv_one_iff.mp h.symm,
    by rintro rfl; exact IsIdempotentElem.one.isKaplanskyEquiv_self⟩
end DedekindFinite
section UnilateralShift

/-- The unilateral right-shift operator `S : Module.End ℚ (ℕ →₀ ℚ)` sending `eₙ ↦ eₙ₊₁`. -/
noncomputable def natFinsuppRightShift : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ Nat.succ

/-- The unilateral left-shift operator `L : Module.End ℚ (ℕ →₀ ℚ)` sending `e₀ ↦ 0` and
`eₙ₊₁ ↦ eₙ`. -/
noncomputable def natFinsuppLeftShift : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun n : ℕ ↦ Nat.casesOn n 0 fun k ↦ Finsupp.lsingle k

/-- The unilateral shift range projection `P := S * L` in `Module.End ℚ (ℕ →₀ ℚ)`. -/
noncomputable def natFinsuppShiftProj : Module.End ℚ (ℕ →₀ ℚ) :=
  natFinsuppRightShift * natFinsuppLeftShift

/-- Definitional unfolding of `Ring.natFinsuppRightShift`. -/
theorem natFinsuppRightShift_def :
    natFinsuppRightShift = Finsupp.lmapDomain ℚ ℚ Nat.succ := by rfl

/-- Definitional unfolding of `Ring.natFinsuppLeftShift`. -/
theorem natFinsuppLeftShift_def :
    natFinsuppLeftShift =
      Finsupp.lsum ℚ fun n : ℕ ↦ Nat.casesOn n 0 fun k ↦ Finsupp.lsingle k := by rfl

/-- Definitional unfolding of `Ring.natFinsuppShiftProj`. -/
theorem natFinsuppShiftProj_def :
    natFinsuppShiftProj = natFinsuppRightShift * natFinsuppLeftShift := by rfl

/-- Action of `Ring.natFinsuppRightShift` on a basis vector `Finsupp.single n q`. -/
@[simp, grind =] theorem natFinsuppRightShift_single (n : ℕ) (q : ℚ) :
    natFinsuppRightShift (Finsupp.single n q) = Finsupp.single (n + 1) q := by
  simp [natFinsuppRightShift_def]

/-- `Ring.natFinsuppLeftShift` annihilates `Finsupp.single 0 q`. -/
@[simp, grind =] theorem natFinsuppLeftShift_single_zero (q : ℚ) :
    natFinsuppLeftShift (Finsupp.single 0 q) = 0 := by simp [natFinsuppLeftShift_def]

/-- Action of `Ring.natFinsuppLeftShift` on `Finsupp.single (n + 1) q`. -/
@[simp, grind =] theorem natFinsuppLeftShift_single_succ (n : ℕ) (q : ℚ) :
    natFinsuppLeftShift (Finsupp.single (n + 1) q) = Finsupp.single n q := by
  simp [natFinsuppLeftShift_def]

/-- `Ring.natFinsuppShiftProj` annihilates `Finsupp.single 0 q`. -/
@[simp, grind =] theorem natFinsuppShiftProj_single_zero (q : ℚ) :
    natFinsuppShiftProj (Finsupp.single 0 q) = 0 := by simp [natFinsuppShiftProj_def]

/-- `Ring.natFinsuppShiftProj` fixes `Finsupp.single (n + 1) q`. -/
@[simp, grind =] theorem natFinsuppShiftProj_single_succ (n : ℕ) (q : ℚ) :
    natFinsuppShiftProj (Finsupp.single (n + 1) q) = Finsupp.single (n + 1) q := by
  simp [natFinsuppShiftProj_def]

/-- The left shift is a left inverse to the right shift: `L * S = 1`. -/
@[simp, grind =] theorem natFinsuppLeftShift_mul_natFinsuppRightShift :
    natFinsuppLeftShift * natFinsuppRightShift = 1 := by
  apply Finsupp.lhom_ext'; intro n; ext q; simp

/-- The unilateral shift projection `P = S * L` is idempotent in `Module.End ℚ (ℕ →₀ ℚ)`. -/
theorem isIdempotentElem_natFinsuppShiftProj : IsIdempotentElem natFinsuppShiftProj := by
  rw [IsIdempotentElem, natFinsuppShiftProj_def]
  calc natFinsuppRightShift * natFinsuppLeftShift * (natFinsuppRightShift * natFinsuppLeftShift)
      = natFinsuppRightShift * (natFinsuppLeftShift * natFinsuppRightShift) *
          natFinsuppLeftShift := by simp only [mul_assoc]
    _ = natFinsuppRightShift * natFinsuppLeftShift := by
          rw [natFinsuppLeftShift_mul_natFinsuppRightShift, mul_one]

/-- The unilateral shift projection `P = S * L` is Kaplansky--von Neumann equivalent to `1` in
`Module.End ℚ (ℕ →₀ ℚ)`. -/
theorem isKaplanskyEquiv_natFinsuppShiftProj_one :
    Ring.IsKaplanskyEquiv natFinsuppShiftProj 1 := by
  rw [isIdempotentElem_natFinsuppShiftProj.isKaplanskyEquiv_iff_exists_mul_eq IsIdempotentElem.one]
  exact ⟨natFinsuppRightShift, natFinsuppLeftShift, rfl,
    natFinsuppLeftShift_mul_natFinsuppRightShift⟩

/-- `P = S * L` is strictly smaller than `1` because it kills `Finsupp.single 0 1`. -/
theorem natFinsuppShiftProj_ne_one : natFinsuppShiftProj ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun T : Module.End ℚ (ℕ →₀ ℚ) ↦ T (Finsupp.single 0 (1 : ℚ)) 0) h
  simp at h0

/-- In the nontrivial ring `Module.End ℚ (ℕ →₀ ℚ)`, `P = S * L` and `1` are not unit-conjugate. -/
theorem not_areUnitConjugate_natFinsuppShiftProj_one :
    ¬ AreUnitConjugate natFinsuppShiftProj 1 := by
  rw [areUnitConjugate_one_right]; exact natFinsuppShiftProj_ne_one
end UnilateralShift
end Ring

/-! ### Kato's intertwiner identity and Jacobson radical invariance -/

namespace IsIdempotentElem
section KatoIdentities

variable {R : Type*} [Ring R] {e f : R}

/-- Left multiplication by `e` on `Ring.katoIntertwiner e f` collapses to `e * f`. -/
theorem mul_katoIntertwiner (he : IsIdempotentElem e) (f : R) :
    e * Ring.katoIntertwiner e f = e * f := by
  rw [Ring.katoIntertwiner_def, mul_add, ← mul_assoc, he.eq, ← mul_assoc, he.mul_one_sub_self,
    zero_mul, add_zero]

/-- Right multiplication by `f` on `Ring.katoIntertwiner e f` collapses to `e * f`. -/
theorem katoIntertwiner_mul (e : R) (hf : IsIdempotentElem f) :
    Ring.katoIntertwiner e f * f = e * f := by
  rw [Ring.katoIntertwiner_def, add_mul, mul_assoc, hf.eq, mul_assoc, hf.one_sub_mul_self,
    mul_zero, add_zero]

/-- Intertwining equation: for idempotents `e, f`, `e * u(e, f) = u(e, f) * f`. -/
theorem mul_katoIntertwiner_eq_katoIntertwiner_mul (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    e * Ring.katoIntertwiner e f = Ring.katoIntertwiner e f * f := by
  rw [he.mul_katoIntertwiner f, katoIntertwiner_mul e hf]

/-- Left multiplication by `1 - e` on `Ring.katoIntertwiner e f` gives `(1 - e) * (1 - f)`. -/
theorem one_sub_mul_katoIntertwiner (he : IsIdempotentElem e) (f : R) :
    (1 - e) * Ring.katoIntertwiner e f = (1 - e) * (1 - f) := by
  rw [← Ring.katoIntertwiner_one_sub e f, he.one_sub.mul_katoIntertwiner (1 - f)]

/-- Right multiplication by `1 - f` on `Ring.katoIntertwiner e f` gives `(1 - e) * (1 - f)`. -/
theorem katoIntertwiner_mul_one_sub (e : R) (hf : IsIdempotentElem f) :
    Ring.katoIntertwiner e f * (1 - f) = (1 - e) * (1 - f) := by
  rw [← Ring.katoIntertwiner_one_sub e f, katoIntertwiner_mul (1 - e) hf.one_sub]

/-- Complementary intertwining equation: `(1 - e) * u(e, f) = u(e, f) * (1 - f)`. -/
theorem one_sub_mul_katoIntertwiner_eq (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (1 - e) * Ring.katoIntertwiner e f = Ring.katoIntertwiner e f * (1 - f) := by
  rw [he.one_sub_mul_katoIntertwiner f, katoIntertwiner_mul_one_sub e hf]

/-- **Kato's product identity**: `u(e, f) * u(f, e) = 1 - (e - f) ^ 2`. -/
theorem katoIntertwiner_mul_swap (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Ring.katoIntertwiner e f * Ring.katoIntertwiner f e = 1 - (e - f) ^ 2 := by
  rw [Ring.katoIntertwiner_def, Ring.katoIntertwiner_def, ← TauCeti.intertwiner_def,
    ← TauCeti.intertwiner_def]
  exact he.intertwiner_swap_mul_intertwiner hf

/-- Symmetric Kato product identity: `u(f, e) * u(e, f) = 1 - (e - f) ^ 2`. -/
theorem swap_mul_katoIntertwiner (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Ring.katoIntertwiner f e * Ring.katoIntertwiner e f = 1 - (e - f) ^ 2 := by
  rw [← neg_sub f e, neg_sq]
  exact hf.katoIntertwiner_mul_swap he

/-- Explicit unit of `Rˣ` with underlying element `Ring.katoIntertwiner e f` when
`hu : IsUnit (1 - (e - f) ^ 2)`, with inverse `Ring.katoIntertwiner f e * ↑hu.unit⁻¹`. -/
noncomputable def katoUnit (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : IsUnit (1 - (e - f) ^ 2)) : Rˣ where
  val := Ring.katoIntertwiner e f
  inv := Ring.katoIntertwiner f e * ↑hu.unit⁻¹
  val_inv := by rw [← mul_assoc, he.katoIntertwiner_mul_swap hf, IsUnit.mul_val_inv]
  inv_val := by
    have hsq : Commute (1 - (e - f) ^ 2) (Ring.katoIntertwiner f e) := by
      rw [Ring.katoIntertwiner_def]
      have hc : Commute (f * e + (1 - f) * (1 - e)) ((e - f) ^ 2) :=
        ((he.commute_sub_sq_right hf).mul_left (he.commute_sub_sq_left hf)).add_left
          (((Commute.one_left _).sub_left (he.commute_sub_sq_right hf)).mul_left
            ((Commute.one_left _).sub_left (he.commute_sub_sq_left hf)))
      exact (Commute.one_left _).sub_left hc.symm
    have hcomm : Ring.katoIntertwiner f e * ↑hu.unit⁻¹ =
        ↑hu.unit⁻¹ * Ring.katoIntertwiner f e := by
      symm
      rw [hu.unit.inv_mul_eq_iff_eq_mul, ← mul_assoc, IsUnit.unit_spec, hsq.eq,
        mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [hcomm, mul_assoc, he.swap_mul_katoIntertwiner hf, IsUnit.val_inv_mul]

/-- Underlying ring element of `IsIdempotentElem.katoUnit`. -/
@[simp, grind =] theorem val_katoUnit (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : IsUnit (1 - (e - f) ^ 2)) : (he.katoUnit hf hu : R) = Ring.katoIntertwiner e f := by rfl

/-- Underlying ring element of the inverse of `IsIdempotentElem.katoUnit`. -/
@[simp, grind =] theorem val_inv_katoUnit (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : IsUnit (1 - (e - f) ^ 2)) :
    (↑(he.katoUnit hf hu)⁻¹ : R) = Ring.katoIntertwiner f e * ↑hu.unit⁻¹ := by rfl

/-- Whenever `1 - (e - f) ^ 2` is a unit of `R`, `Ring.katoIntertwiner e f` is a unit of `R`. -/
theorem isUnit_katoIntertwiner (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : IsUnit (1 - (e - f) ^ 2)) : IsUnit (Ring.katoIntertwiner e f) := ⟨he.katoUnit hf hu, rfl⟩

/-- Conjugating `f` by `he.katoUnit hf hu` yields `e`: `u(e, f) * f * u(e, f)⁻¹ = e`. -/
theorem katoUnit_conj (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : IsUnit (1 - (e - f) ^ 2)) :
    (he.katoUnit hf hu : R) * f * ↑(he.katoUnit hf hu)⁻¹ = e := by
  calc (he.katoUnit hf hu : R) * f * ↑(he.katoUnit hf hu)⁻¹
      = e * Ring.katoIntertwiner e f * ↑(he.katoUnit hf hu)⁻¹ := by
          rw [val_katoUnit, he.mul_katoIntertwiner_eq_katoIntertwiner_mul hf]
    _ = e * ((he.katoUnit hf hu : R) * ↑(he.katoUnit hf hu)⁻¹) := by rw [mul_assoc, val_katoUnit]
    _ = e := by rw [Units.mul_inv, mul_one]

/-- Whenever `1 - (e - f) ^ 2` is a unit of `R`, `e` and `f` are unit-conjugate in `R`. -/
theorem areUnitConjugate_of_isUnit_one_sub_sq (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : IsUnit (1 - (e - f) ^ 2)) : Ring.AreUnitConjugate e f :=
  Ring.AreUnitConjugate.symm ⟨he.katoUnit hf hu, he.katoUnit_conj hf hu⟩

/-- Idempotents `e, f` with nilpotent difference `e - f` are unit-conjugate. -/
theorem areUnitConjugate_of_isNilpotent_sub (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hnil : IsNilpotent (e - f)) : Ring.AreUnitConjugate e f := by
  obtain ⟨n, hn⟩ := hnil
  have hsq : IsNilpotent ((e - f) ^ 2) :=
    ⟨n, by rw [← pow_mul, mul_comm, pow_mul, hn, zero_pow two_ne_zero]⟩
  exact he.areUnitConjugate_of_isUnit_one_sub_sq hf hsq.isUnit_one_sub

/-- Idempotents `e, f` with `e - f ∈ Ring.jacobson R` are unit-conjugate. -/
theorem areUnitConjugate_of_sub_mem_jacobson (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hJ : e - f ∈ Ring.jacobson R) : Ring.AreUnitConjugate e f := by
  have hu : IsUnit (1 + -(e - f) * (e - f)) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ) (-(e - f))
  have heq : 1 + -(e - f) * (e - f) = 1 - (e - f) ^ 2 := by noncomm_ring
  exact he.areUnitConjugate_of_isUnit_one_sub_sq hf (heq ▸ hu)
end KatoIdentities
end IsIdempotentElem

/-! ### Unit lifting and invariance of conjugacy and Kaplansky equivalence modulo `J(R)` -/

namespace Ideal.Quotient

/-- Units lift along `R ↠ R ⧸ I` whenever `I` is a two-sided ideal contained in `Ring.jacobson R`:
`Ideal.Quotient.mk I x` is a unit of `R ⧸ I` if and only if `x` is a unit of `R`. -/
theorem isUnit_mk_iff_of_le_jacobson {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {x : R} :
    IsUnit (Ideal.Quotient.mk I x) ↔ IsUnit x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.map (Ideal.Quotient.mk I)⟩
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑hx.unit⁻¹ : R ⧸ I)
  have hunit {z : R} (hz : Ideal.Quotient.mk I z = 1) : IsUnit z := by
    have hmem : 1 - z ∈ Ring.jacobson R :=
      hI (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hz, sub_self]))
    have h1 : 1 + -1 * (1 - z) = z := by rw [neg_one_mul, neg_sub, add_sub_cancel]
    exact h1 ▸ (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem) (-1)
  obtain ⟨u, hu⟩ := hunit (z := x * y) (by simp [hy])
  obtain ⟨v, hv⟩ := hunit (z := y * x) (by simp [hy])
  exact isUnit_iff_exists_and_exists.mpr
    ⟨⟨y * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩,
     ⟨↑v⁻¹ * y, by rw [mul_assoc, ← hv, Units.inv_mul]⟩⟩
end Ideal.Quotient

namespace IsIdempotentElem
section QuotientLifting

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided] {e f : R}

/-- **Invariance of unit conjugacy modulo `J(R)`**: for idempotents `e, f` in a ring `R` and any
two-sided ideal `I ≤ Ring.jacobson R`, `e` and `f` have unit-conjugate residues in `R ⧸ I` if and
only if `e` and `f` are unit-conjugate in `R`. -/
theorem areUnitConjugate_quotient_mk_iff (hI : I ≤ Ring.jacobson R)
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Ring.AreUnitConjugate (Ideal.Quotient.mk I e) (Ideal.Quotient.mk I f) ↔
      Ring.AreUnitConjugate e f := by
  refine ⟨?_, Ring.AreUnitConjugate.map (Ideal.Quotient.mk I)⟩
  rintro ⟨uQ, huQ⟩
  obtain ⟨v0, hv0⟩ := Ideal.Quotient.mk_surjective (uQ : R ⧸ I)
  have hv0_unit : IsUnit v0 :=
    (Ideal.Quotient.isUnit_mk_iff_of_le_jacobson hI).mp (hv0.symm ▸ uQ.isUnit)
  let v : Rˣ := hv0_unit.unit
  have hmk_v : Ideal.Quotient.mk I (v : R) = (uQ : R ⧸ I) := hv0
  have hmk_vinv : Ideal.Quotient.mk I (↑v⁻¹ : R) = (↑uQ⁻¹ : R ⧸ I) := by
    calc Ideal.Quotient.mk I (↑v⁻¹ : R)
        = (↑uQ⁻¹ : R ⧸ I) * uQ * Ideal.Quotient.mk I (↑v⁻¹ : R) := by simp
      _ = (↑uQ⁻¹ : R ⧸ I) * (Ideal.Quotient.mk I (v : R) * Ideal.Quotient.mk I (↑v⁻¹ : R)) := by
            rw [hmk_v, mul_assoc]
      _ = (↑uQ⁻¹ : R ⧸ I) := by rw [← map_mul, Units.mul_inv, map_one, mul_one]
  let f' : R := (v : R) * e * ↑v⁻¹
  have hef' : Ring.AreUnitConjugate e f' := ⟨v, rfl⟩
  have hff'_mem : f - f' ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    have hmk_f' : Ideal.Quotient.mk I f' = Ideal.Quotient.mk I f := by
      simp only [f', map_mul, hmk_vinv]; rw [show Ideal.Quotient.mk I (v : R) = uQ from hv0, huQ]
    rw [hmk_f', sub_self]
  exact hef'.trans
    (hf.areUnitConjugate_of_sub_mem_jacobson (he.of_areUnitConjugate hef') (hI hff'_mem)).symm

/-- **Invariance of Kaplansky--von Neumann equivalence modulo `J(R)`**: for idempotents `e, f` in a
ring `R` and any two-sided ideal `I ≤ Ring.jacobson R`, the residues of `e` and `f` in `R ⧸ I` are
Kaplansky--von Neumann equivalent if and only if `e` and `f` are Kaplansky--von Neumann equivalent
in `R`. -/
theorem isKaplanskyEquiv_quotient_mk_iff (hI : I ≤ Ring.jacobson R)
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Ring.IsKaplanskyEquiv (Ideal.Quotient.mk I e) (Ideal.Quotient.mk I f) ↔
      Ring.IsKaplanskyEquiv e f := by
  refine ⟨?_, Ring.IsKaplanskyEquiv.map (Ideal.Quotient.mk I)⟩
  rintro ⟨aQ, bQ, he_a, ha_f, hf_b, hb_e, habQ, hbaQ⟩
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective aQ
  obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective bQ
  let a : R := e * a0 * f
  let b : R := f * b0 * e
  have hea : e * a = a := by simp only [a, ← mul_assoc, he.eq]
  have haf : a * f = a := by simp only [a, mul_assoc, hf.eq]
  have hfb : f * b = b := by simp only [b, ← mul_assoc, hf.eq]
  have hbe : b * e = b := by simp only [b, mul_assoc, he.eq]
  have hmk_a : Ideal.Quotient.mk I a = Ideal.Quotient.mk I a0 := by
    simp only [a, map_mul, he_a, ha_f]
  have hmk_b : Ideal.Quotient.mk I b = Ideal.Quotient.mk I b0 := by
    simp only [b, map_mul, hf_b, hb_e]
  let abC : he.Corner := ⟨a * b,
    (Subsemigroup.mem_corner_iff he).mpr ⟨by rw [← mul_assoc, hea], by rw [mul_assoc, hbe]⟩⟩
  have hsub_mem : e - a * b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hmk_a, hmk_b, habQ, sub_self]
  have hdiff_jac : (1 - abC : he.Corner) ∈ Ring.jacobson he.Corner :=
    he.mem_jacobson_corner_iff.mpr (hI hsub_mem)
  have huC : IsUnit abC := by
    have hu1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hdiff_jac) (-1)
    have heq : (1 + -1 * (1 - abC) : he.Corner) = abC := Subtype.ext <| by
      simp only [Corner.val_add, Corner.val_mul, Corner.val_neg, Corner.val_sub, Corner.val_one]
      rw [neg_mul, mul_sub, he.eq, he.mul_corner_val abC, neg_sub, add_sub_cancel]
    exact heq ▸ hu1
  obtain ⟨u, hu⟩ := huC
  let w : R := (↑u⁻¹ : he.Corner).val
  have hwe : w * e = w := he.corner_val_mul ↑u⁻¹
  have habw : a * b * w = e := by
    have h := congrArg Subtype.val u.mul_inv; rwa [Corner.val_mul, hu, Corner.val_one] at h
  have hwab : w * (a * b) = e := by
    have h := congrArg Subtype.val u.inv_mul; rwa [Corner.val_mul, hu, Corner.val_one] at h
  let b' : R := b * w
  have hfb' : f * b' = b' := by simp only [b', ← mul_assoc, hfb]
  have hb'e : b' * e = b' := by simp only [b', mul_assoc, hwe]
  have hab' : a * b' = e := by rw [← mul_assoc, habw]
  have hb'a_idem : IsIdempotentElem (b' * a) := by
    rw [IsIdempotentElem]
    calc b' * a * (b' * a) = b' * (a * b') * a := by simp only [mul_assoc]
      _ = b' * a := by rw [hab', hb'e]
  have hdiff_idem : IsIdempotentElem (f - b' * a) := by
    rw [IsIdempotentElem]
    have hfb'a : f * (b' * a) = b' * a := by rw [← mul_assoc, hfb']
    have hb'af : b' * a * f = b' * a := by rw [mul_assoc, haf]
    have hcalc : (f - b' * a) * (f - b' * a) =
        f * f - f * (b' * a) - b' * a * f + b' * a * (b' * a) := by noncomm_ring
    rw [hcalc, hf.eq, hfb'a, hb'af, hb'a_idem.eq]; abel
  have hmk_we : Ideal.Quotient.mk I w = Ideal.Quotient.mk I e :=
    Ideal.Quotient.eq.mpr <| by
      rw [show w - e = w * (e - a * b) by rw [mul_sub, hwe, hwab]]
      exact I.mul_mem_left w hsub_mem
  have hdiff_mem_I : f - b' * a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    have hmk_b'a : Ideal.Quotient.mk I (b' * a) = Ideal.Quotient.mk I f := by
      calc Ideal.Quotient.mk I (b * w * a)
          = Ideal.Quotient.mk I b * Ideal.Quotient.mk I e * Ideal.Quotient.mk I a := by
              simp only [map_mul, hmk_we]
        _ = Ideal.Quotient.mk I (b * e * a) := by simp only [map_mul]
        _ = Ideal.Quotient.mk I f := by rw [hbe, map_mul, hmk_b, hmk_a, hbaQ]
    rw [hmk_b'a, sub_self]
  have hdiff_zero : f - b' * a = 0 :=
    hdiff_idem.eq_zero_of_mem_jacobson (hI hdiff_mem_I)
  exact ⟨a, b', hea, haf, hfb', hb'e, hab', (sub_eq_zero.mp hdiff_zero).symm⟩
end QuotientLifting
end IsIdempotentElem
