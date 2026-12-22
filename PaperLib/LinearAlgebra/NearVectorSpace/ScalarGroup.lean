module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod

/-!
# Scalar Groups, Left Near-Fields, and Distributive Division Subrings

Foundational multiplicative and near-field theory of scalar groups, left near-fields, and their
distributive division subrings:

1. **Scalar groups (`ScalarGroup`)**: a group with zero `(F, *, 1, 0)` equipped with a
   distinguished sign involution `signElem : F` such that the solution set of `x ^ 2 = 1` in `F`
   is `{1, signElem}` (allowing `signElem = 1` in characteristic `2`), together with the sign
   conjugation operator `ScalarGroup.signConj α = signElem * α`. We establish non-vanishing,
   involutivity, uniqueness of `signElem`, centrality `signElem * α = α * signElem`, product
   cancellation, preservation under multiplicative equivalences `F₁ ≃* F₂`, and the canonical
   zero-preserving equivalence `ScalarGroup.unitsMulEquivEquiv : (F₁ˣ ≃* F₂ˣ) ≃ (F₁ ≃* F₂)`
   induced by `Units.extendZeroMulEquiv`.
2. **Left near-fields (`LeftNearField`)**: types carrying an abelian group `(F, +, 0, -)`, a
   group with zero `(F, *, 1, 0)`, and left distributivity `α * (β + γ) = α * β + α * γ`,
   including the canonical instance `DivisionRing.toLeftNearField` on any division ring. We derive
   the unconditional sign laws, show that `(F, *, 1, 0, -1)` is a `ScalarGroup` with central
   `-1`, and deduce `HasDistribNeg F`.
3. **Distributive locus and right vector space structure**: we define the distributive predicate
   `LeftNearField.IsDistributiveElem`, the distributive set `LeftNearField.distributiveSet`, and
   the bundled subtype `LeftNearField.DistributiveSubring F` equipped with a canonical
   `DivisionRing` structure, prove its unit group embeds multiplicatively as
   `LeftNearField.distributiveUnitsSubgroup F`, show `distributiveSet D = Set.univ` with a ring
   equivalence `LeftNearField.distributiveSubringRingEquiv` for any division ring `D`, and equip
   `F` with a right `DistributiveSubring F`-vector space structure
   `Module (DistributiveSubring F)ᵐᵒᵖ F`.
4. **Benchmark checks and sharpness witnesses**: concrete nontrivial realizations on `ZMod 2`
   (`signElem = 1`), `ℚ` (`signElem = -1 ≠ 1`), the non-ring scalar group
   `WithZero (Multiplicative ℤ)`, and the non-scalar group with zero
   `WithZero (Multiplicative (ZMod 2 × ZMod 2))` where `x ^ 2 = 1` has four solutions.

## Main declarations

- `ScalarGroup`, `ScalarGroup.signConj`, `ScalarGroup.signConj_def`
- `ScalarGroup.sq_eq_one_iff'`, `ScalarGroup.signElem_sq`, `ScalarGroup.signElem_mul_self`,
  `ScalarGroup.signElem_ne_zero`, `ScalarGroup.signElem_inv`, `ScalarGroup.isUnit_signElem`,
  `ScalarGroup.eq_signElem_of_sq_eq_one_iff`, `ScalarGroup.signElem_mul_comm`,
  `ScalarGroup.signConj_signConj`, `ScalarGroup.signConj_zero`, `ScalarGroup.signConj_one`,
  `ScalarGroup.signConj_signElem`, `ScalarGroup.signConj_mul_signConj`,
  `ScalarGroup.signConj_mul`, `ScalarGroup.mul_signConj`, `ScalarGroup.signConj_eq_zero_iff`,
  `ScalarGroup.signConj_injective`, `ScalarGroup.signConj_bijective`
- `MulEquiv.map_zero_of_groupWithZero`, `MulEquiv.map_signElem`, `MulEquiv.map_signConj`,
  `Units.extendZeroMulEquiv`, `ScalarGroup.unitsMulEquivEquiv`
- `LeftNearField`, `DivisionRing.toLeftNearField`, `LeftNearField.toScalarGroup`,
  `LeftNearField.toHasDistribNeg`
- `LeftNearField.IsDistributiveElem`, `LeftNearField.distributiveSet`,
  `LeftNearField.DistributiveSubring`, `LeftNearField.DistributiveSubring.instDivisionRing`,
  `LeftNearField.distributiveUnitsSubgroup`, `LeftNearField.distributiveUnitsMulEquiv`,
  `LeftNearField.distributiveSubringRingEquiv`,
  `LeftNearField.instRightModuleDistributiveSubring`
- `ScalarGroup.zmodTwo_signElem_eq_one`, `ScalarGroup.zmodTwo_signConj_eq_id`,
  `ScalarGroup.rat_signElem_eq_neg_one`, `ScalarGroup.rat_signElem_ne_one`,
  `ScalarGroup.instWithZeroMultiplicativeInt`,
  `ScalarGroup.not_exists_signElem_withZero_zmodTwo_prod`,
  `ScalarGroup.not_exists_scalarGroup_withZero_zmodTwo_prod`

## References

* Leandro Boonzaaier, Sophie Marques, Daniella Moore, *Distributive decomposition of near-vector
  spaces*, arXiv:2407.17134 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Scalar groups and central sign involutions -/

/-- A scalar group is a group with zero `(F, *, 1, 0)` equipped with a distinguished sign
involution `signElem : F` such that `{1, signElem}` is the exact solution set of `x ^ 2 = 1`
in `F`. Note that `signElem = 1` is permitted (characteristic-`2` behavior). -/
class ScalarGroup (F : Type*) extends GroupWithZero F where
  /-- The distinguished sign involution in `F`. -/
  signElem : F
  /-- In a scalar group, `x ^ 2 = 1` if and only if `x = 1` or `x = signElem`. -/
  sq_eq_one_iff : ∀ x : F, x ^ 2 = 1 ↔ x = 1 ∨ x = signElem

namespace ScalarGroup

section Basic

variable {F : Type*} [ScalarGroup F]

/-- Sign conjugation `α ↦ signElem * α` in a scalar group `F`. -/
def signConj (α : F) : F :=
  signElem * α

/-- Definitional expansion of `ScalarGroup.signConj`. -/
theorem signConj_def (α : F) : signConj α = signElem * α :=
  rfl

/-- Implicit-argument version of `ScalarGroup.sq_eq_one_iff`. -/
theorem sq_eq_one_iff' {x : F} : x ^ 2 = 1 ↔ x = 1 ∨ x = signElem :=
  sq_eq_one_iff x

/-- The distinguished sign involution squares to `1`. -/
@[simp, grind =]
theorem signElem_sq : (signElem : F) ^ 2 = 1 :=
  (sq_eq_one_iff signElem).mpr (Or.inr rfl)

/-- Multiplying the distinguished sign involution by itself yields `1`. -/
@[simp, grind =]
theorem signElem_mul_self : (signElem : F) * signElem = 1 := by
  simpa [sq] using signElem_sq (F := F)

/-- The distinguished sign involution of a scalar group is nonzero. -/
@[simp]
theorem signElem_ne_zero : (signElem : F) ≠ 0 := by
  intro h
  have h1 := signElem_mul_self (F := F)
  simp [h] at h1

/-- The distinguished sign involution is its own multiplicative inverse. -/
@[simp, grind =]
theorem signElem_inv : (signElem : F)⁻¹ = signElem :=
  inv_eq_of_mul_eq_one_right (signElem_mul_self (F := F))

/-- The distinguished sign involution is a unit in `F`. -/
theorem isUnit_signElem : IsUnit (signElem : F) :=
  signElem_ne_zero.isUnit

/-- Any element `ε' : F` whose pair `{1, ε'}` equals `{x : F | x ^ 2 = 1}` equals `signElem`. -/
theorem eq_signElem_of_sq_eq_one_iff {ε' : F}
    (h : ∀ x : F, x ^ 2 = 1 ↔ x = 1 ∨ x = ε') : ε' = signElem := by
  rcases (sq_eq_one_iff ε').mp ((h ε').mpr (Or.inr rfl)) with rfl | rfl
  · rcases (h signElem).mp signElem_sq with h1 | h2
    · exact h1.symm
    · exact h2.symm
  · rfl

/-- The distinguished sign involution lies in the multiplicative center of `F`. -/
theorem signElem_mul_comm (α : F) : (signElem : F) * α = α * signElem := by
  by_cases hα : α = 0
  · simp [hα]
  · have hsq : (α⁻¹ * signElem * α) ^ 2 = 1 := by
      calc
        (α⁻¹ * signElem * α) ^ 2
            = (α⁻¹ * signElem * α) * (α⁻¹ * signElem * α) := sq _
        _ = α⁻¹ * signElem * (α * α⁻¹) * signElem * α := by simp only [mul_assoc]
        _ = α⁻¹ * (signElem * signElem) * α := by
          simp only [mul_inv_cancel₀ hα, mul_one, mul_assoc]
        _ = α⁻¹ * α := by simp
        _ = 1 := inv_mul_cancel₀ hα
    rcases (sq_eq_one_iff (α⁻¹ * signElem * α)).mp hsq with h1 | h2
    · have hε : (signElem : F) = 1 := by
        have hmul := congr_arg (fun z ↦ α * z * α⁻¹) h1
        simpa [mul_assoc, hα] using hmul
      simp [hε]
    · have hmul := congr_arg (fun z ↦ α * z) h2
      simpa [mul_assoc, hα] using hmul

/-- Sign conjugation is involutive. -/
@[simp, grind =]
theorem signConj_signConj (α : F) : signConj (signConj α) = α := by
  simp [signConj, ← mul_assoc]

/-- Sign conjugation fixes `0`. -/
@[simp, grind =]
theorem signConj_zero : signConj (0 : F) = 0 := by
  simp [signConj]

/-- Sign conjugation sends `1` to `signElem`. -/
@[simp, grind =]
theorem signConj_one : signConj (1 : F) = signElem := by
  simp [signConj]

/-- Sign conjugation sends `signElem` to `1`. -/
@[simp, grind =]
theorem signConj_signElem : signConj (signElem : F) = 1 := by
  simp [signConj]

/-- Sign conjugations cancel in products: `signConj α * signConj β = α * β`. -/
@[simp, grind =]
theorem signConj_mul_signConj (α β : F) : signConj α * signConj β = α * β := by
  rw [signConj_def, signConj_def, mul_assoc signElem α (signElem * β),
    ← mul_assoc α signElem β, ← signElem_mul_comm α, mul_assoc signElem α β,
    ← mul_assoc signElem signElem (α * β), signElem_mul_self, one_mul]

/-- Left sign conjugation factors out of a product. -/
theorem signConj_mul (α β : F) : signConj α * β = signConj (α * β) := by
  simp [signConj, mul_assoc]

/-- Right sign conjugation factors out of a product by centrality of `signElem`. -/
theorem mul_signConj (α β : F) : α * signConj β = signConj (α * β) := by
  calc
    α * signConj β = (α * signElem) * β := (mul_assoc _ _ _).symm
    _ = (signElem * α) * β := by rw [signElem_mul_comm]
    _ = signConj (α * β) := by simp [signConj, mul_assoc]

/-- Sign conjugation vanishes if and only if its argument vanishes. -/
@[simp]
theorem signConj_eq_zero_iff {α : F} : signConj α = 0 ↔ α = 0 := by
  simp [signConj]

/-- Sign conjugation is injective. -/
theorem signConj_injective : Function.Injective (signConj (F := F)) :=
  fun _ _ h ↦ by simpa using congr_arg signConj h

/-- Sign conjugation is bijective. -/
theorem signConj_bijective : Function.Bijective (signConj (F := F)) :=
  Function.Involutive.bijective signConj_signConj

end Basic

end ScalarGroup

/-! ### 2. Multiplicative isomorphisms between groups with zero and scalar groups -/

section MulEquivSection

/-- Every multiplicative equivalence between groups with zero maps `0` to `0`. -/
theorem MulEquiv.map_zero_of_groupWithZero {F₁ F₂ : Type*} [GroupWithZero F₁] [GroupWithZero F₂]
    (η : F₁ ≃* F₂) : η 0 = 0 :=
  map_zero η

/-- Every multiplicative equivalence between scalar groups preserves the distinguished sign
involution. -/
@[simp, grind =]
theorem MulEquiv.map_signElem {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂]
    (η : F₁ ≃* F₂) : η ScalarGroup.signElem = ScalarGroup.signElem := by
  rcases (ScalarGroup.sq_eq_one_iff (η ScalarGroup.signElem)).mp
      (by rw [← map_pow, ScalarGroup.signElem_sq, map_one]) with h1 | h2
  · have hε₁ : (ScalarGroup.signElem : F₁) = 1 := η.injective (h1.trans (map_one η).symm)
    have hε₂ : (ScalarGroup.signElem : F₂) = 1 := by
      rcases (ScalarGroup.sq_eq_one_iff (η.symm ScalarGroup.signElem)).mp
          (by rw [← map_pow, ScalarGroup.signElem_sq, map_one]) with hs1 | hs2
      · exact η.symm.injective (hs1.trans (map_one η.symm).symm)
      · exact η.symm.injective (by rw [hs2, hε₁, map_one])
    rw [h1, hε₂]
  · exact h2

/-- Every multiplicative equivalence between scalar groups commutes with sign conjugation. -/
@[simp, grind =]
theorem MulEquiv.map_signConj {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂]
    (η : F₁ ≃* F₂) (α : F₁) : η (ScalarGroup.signConj α) = ScalarGroup.signConj (η α) := by
  simp [ScalarGroup.signConj, map_mul]

namespace Units

variable {F₁ F₂ F₃ : Type*} [GroupWithZero F₁] [GroupWithZero F₂] [GroupWithZero F₃]

/-- Extend a multiplicative isomorphism of unit groups `F₁ˣ ≃* F₂ˣ` to a multiplicative
isomorphism `F₁ ≃* F₂` by sending `0 ↦ 0`. -/
noncomputable def extendZeroMulEquiv (η : F₁ˣ ≃* F₂ˣ) : F₁ ≃* F₂ := by
  classical
  refine
    { toFun := fun x ↦ if hx : x = 0 then 0 else (η (Units.mk0 x hx) : F₂)
      invFun := fun y ↦ if hy : y = 0 then 0 else (η.symm (Units.mk0 y hy) : F₁)
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_
      map_mul' := fun x y ↦ ?_ }
  · by_cases hx : x = 0
    · simp [hx]
    · have hne : (η (Units.mk0 x hx) : F₂) ≠ 0 := Units.ne_zero _
      simp [hx, hne]
  · by_cases hy : y = 0
    · simp [hy]
    · have hne : (η.symm (Units.mk0 y hy) : F₁) ≠ 0 := Units.ne_zero _
      simp [hy, hne]
  · by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp [hx, hy, hxy, ← Units.val_mul, ← map_mul]

/-- The zero-preserving extension of `η : F₁ˣ ≃* F₂ˣ` maps `0` to `0`. -/
theorem extendZeroMulEquiv_zero (η : F₁ˣ ≃* F₂ˣ) : extendZeroMulEquiv η 0 = 0 :=
  map_zero (extendZeroMulEquiv η)

/-- On nonzero elements `x : F₁`, `extendZeroMulEquiv η x` equals `(η (Units.mk0 x hx) : F₂)`. -/
@[simp]
theorem extendZeroMulEquiv_apply_of_ne_zero (η : F₁ˣ ≃* F₂ˣ) {x : F₁} (hx : x ≠ 0) :
    extendZeroMulEquiv η x = (η (Units.mk0 x hx) : F₂) := by
  classical
  change (if h : x = 0 then (0 : F₂) else (η (Units.mk0 x h) : F₂)) = _
  simp [hx]

/-- On a unit `u : F₁ˣ`, `extendZeroMulEquiv η (u : F₁)` equals `(η u : F₂)`. -/
theorem extendZeroMulEquiv_coe (η : F₁ˣ ≃* F₂ˣ) (u : F₁ˣ) :
    extendZeroMulEquiv η (u : F₁) = (η u : F₂) := by
  rw [extendZeroMulEquiv_apply_of_ne_zero η u.ne_zero, Units.mk0_val]

/-- The inverse of `extendZeroMulEquiv η` is `extendZeroMulEquiv η.symm`. -/
@[simp]
theorem extendZeroMulEquiv_symm (η : F₁ˣ ≃* F₂ˣ) :
    (extendZeroMulEquiv η).symm = extendZeroMulEquiv η.symm := by
  ext y
  by_cases hy : y = 0
  · simp [hy]
  · exact (extendZeroMulEquiv η).injective (by simp [hy])

/-- Extending the identity unit isomorphism yields the identity isomorphism on `F₁`. -/
@[simp]
theorem extendZeroMulEquiv_refl :
    extendZeroMulEquiv (MulEquiv.refl F₁ˣ) = MulEquiv.refl F₁ := by
  ext x
  by_cases hx : x = 0 <;> simp [hx]

/-- Zero-preserving extension preserves composition of unit-group isomorphisms. -/
@[simp]
theorem extendZeroMulEquiv_trans (η₁₂ : F₁ˣ ≃* F₂ˣ) (η₂₃ : F₂ˣ ≃* F₃ˣ) :
    (extendZeroMulEquiv η₁₂).trans (extendZeroMulEquiv η₂₃) =
      extendZeroMulEquiv (η₁₂.trans η₂₃) := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]

end Units

namespace ScalarGroup

/-- Canonical bijection `(F₁ˣ ≃* F₂ˣ) ≃ (F₁ ≃* F₂)` between unit-group isomorphisms and
multiplicative monoid isomorphisms of groups with zero. -/
noncomputable def unitsMulEquivEquiv {F₁ F₂ : Type*} [GroupWithZero F₁] [GroupWithZero F₂] :
    (F₁ˣ ≃* F₂ˣ) ≃ (F₁ ≃* F₂) where
  toFun := Units.extendZeroMulEquiv
  invFun := Units.mapEquiv
  left_inv η := by
    ext u
    simp
  right_inv η := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]

@[simp]
theorem unitsMulEquivEquiv_apply {F₁ F₂ : Type*} [GroupWithZero F₁] [GroupWithZero F₂]
    (η : F₁ˣ ≃* F₂ˣ) : unitsMulEquivEquiv η = Units.extendZeroMulEquiv η :=
  rfl

@[simp]
theorem unitsMulEquivEquiv_symm_apply {F₁ F₂ : Type*} [GroupWithZero F₁] [GroupWithZero F₂]
    (η : F₁ ≃* F₂) : unitsMulEquivEquiv.symm η = Units.mapEquiv η :=
  rfl

end ScalarGroup

end MulEquivSection

/-! ### 3. Left near-fields and their underlying scalar groups -/

/-- A left near-field is a type `F` equipped with an abelian group `(F, +, 0, -)`, a group with
zero `(F, *, 1, 0)`, and the left distributive law `α * (β + γ) = α * β + α * γ`. -/
class LeftNearField (F : Type*) extends AddCommGroup F, GroupWithZero F, LeftDistribClass F

/-- Every division ring `D` is canonically a left near-field. -/
instance (priority := 100) DivisionRing.toLeftNearField {D : Type*} [DivisionRing D] :
    LeftNearField D where
  left_distrib := LeftDistribClass.left_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  inv_zero := inv_zero
  mul_inv_cancel := @mul_inv_cancel₀ D _

namespace LeftNearField

section SignLaws

variable {F : Type*} [LeftNearField F]

/-- Right negation commutes with multiplication in a left near-field: `α * (-β) = -(α * β)`. -/
theorem mul_neg (α β : F) : α * (-β) = -(α * β) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← left_distrib, neg_add_cancel, mul_zero]

/-- Subtraction distributes over multiplication from the left in a left near-field:
`α * (β - γ) = α * β - α * γ`. -/
theorem mul_sub (α β γ : F) : α * (β - γ) = α * β - α * γ := by
  rw [sub_eq_add_neg, left_distrib, LeftNearField.mul_neg, ← sub_eq_add_neg]

/-- Multiplying on the right by `-1` negates any element of a left near-field. -/
theorem mul_neg_one (α : F) : α * (-1 : F) = -α := by
  rw [LeftNearField.mul_neg, mul_one]

/-- In any left near-field, `x ^ 2 = 1` if and only if `x = 1` or `x = -1`. -/
theorem sq_eq_one_iff {x : F} : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have hb : x * (1 + x) = 1 * (1 + x) := by
      calc
        x * (1 + x) = x * 1 + x * x := left_distrib x 1 x
        _ = x + x ^ 2 := by rw [mul_one, sq]
        _ = x + 1 := by rw [hx]
        _ = 1 + x := add_comm x 1
        _ = 1 * (1 + x) := (one_mul (1 + x)).symm
    by_cases h1x : 1 + x = 0
    · exact Or.inr (eq_neg_of_add_eq_zero_right h1x)
    · exact Or.inl (mul_right_cancel₀ h1x hb)
  · rintro (rfl | rfl)
    · simp
    · rw [sq, LeftNearField.mul_neg_one, neg_neg]

/-- The canonical scalar group underlying a left near-field `F`, with distinguished sign
involution `-1 : F`. -/
instance toScalarGroup : ScalarGroup F where
  signElem := -1
  sq_eq_one_iff _ := LeftNearField.sq_eq_one_iff

/-- In the scalar group of a left near-field, `ScalarGroup.signElem` equals `-1`. -/
@[simp, grind =]
theorem signElem_eq_neg_one : (ScalarGroup.signElem : F) = -1 :=
  rfl

/-- Multiplying on the left by `-1` negates any element of a left near-field. -/
theorem neg_one_mul (α : F) : (-1 : F) * α = -α := by
  rw [← signElem_eq_neg_one, ScalarGroup.signElem_mul_comm, signElem_eq_neg_one,
    LeftNearField.mul_neg_one]

/-- In the scalar group of a left near-field, `ScalarGroup.signConj` equals additive negation. -/
@[simp, grind =]
theorem signConj_eq_neg (α : F) : ScalarGroup.signConj α = -α := by
  rw [ScalarGroup.signConj_def, signElem_eq_neg_one, LeftNearField.neg_one_mul]

/-- Left negation commutes with multiplication in a left near-field: `(-α) * β = -(α * β)`. -/
theorem neg_mul (α β : F) : (-α) * β = -(α * β) := by
  rw [← LeftNearField.neg_one_mul α, mul_assoc, LeftNearField.neg_one_mul]

/-- Double negation cancels in a product in a left near-field: `(-α) * (-β) = α * β`. -/
theorem neg_mul_neg (α β : F) : (-α) * (-β) = α * β := by
  rw [LeftNearField.neg_mul, LeftNearField.mul_neg, neg_neg]

/-- Inversion commutes with negation in a left near-field: `(-α)⁻¹ = -α⁻¹`. -/
theorem neg_inv (α : F) : (-α)⁻¹ = -α⁻¹ := by
  by_cases hα : α = 0
  · simp [hα]
  · exact inv_eq_of_mul_eq_one_right (by rw [LeftNearField.neg_mul_neg, mul_inv_cancel₀ hα])

/-- Every left near-field satisfies distributive negation `HasDistribNeg`. -/
instance (priority := 100) toHasDistribNeg : HasDistribNeg F where
  neg_neg := neg_neg
  neg_mul := LeftNearField.neg_mul
  mul_neg := LeftNearField.mul_neg

end SignLaws

/-! ### 4. Distributive elements, distributive division ring, and right module action -/

section DistributiveElem

/-- An element `γ` is distributive in `(F, +, *)` if `(α + β) * γ = α * γ + β * γ` for all
`α, β : F`. -/
def IsDistributiveElem (F : Type*) [Add F] [Mul F] (γ : F) : Prop :=
  ∀ α β : F, (α + β) * γ = α * γ + β * γ

/-- Definitional formula for `LeftNearField.IsDistributiveElem`. -/
theorem isDistributiveElem_def (F : Type*) [Add F] [Mul F] (γ : F) :
    IsDistributiveElem F γ = ∀ α β : F, (α + β) * γ = α * γ + β * γ :=
  rfl

/-- Elementwise characterization of `LeftNearField.IsDistributiveElem`. -/
@[simp, grind =]
theorem isDistributiveElem_iff (F : Type*) [Add F] [Mul F] (γ : F) :
    IsDistributiveElem F γ ↔ ∀ α β : F, (α + β) * γ = α * γ + β * γ :=
  Iff.rfl

variable {F : Type*} [LeftNearField F]

/-- Zero is a distributive element of any left near-field. -/
theorem isDistributiveElem_zero : IsDistributiveElem F 0 := by
  intro α β
  simp

/-- One is a distributive element of any left near-field. -/
theorem isDistributiveElem_one : IsDistributiveElem F 1 := by
  intro α β
  simp

/-- Sums of distributive elements are distributive. -/
theorem IsDistributiveElem.add {γ₁ γ₂ : F}
    (h₁ : IsDistributiveElem F γ₁) (h₂ : IsDistributiveElem F γ₂) :
    IsDistributiveElem F (γ₁ + γ₂) := by
  intro α β
  calc
    (α + β) * (γ₁ + γ₂) = (α + β) * γ₁ + (α + β) * γ₂ := left_distrib _ _ _
    _ = (α * γ₁ + β * γ₁) + (α * γ₂ + β * γ₂) := by rw [h₁, h₂]
    _ = (α * γ₁ + α * γ₂) + (β * γ₁ + β * γ₂) := add_add_add_comm _ _ _ _
    _ = α * (γ₁ + γ₂) + β * (γ₁ + γ₂) := by rw [← left_distrib, ← left_distrib]

/-- Negatives of distributive elements are distributive. -/
theorem IsDistributiveElem.neg {γ : F} (h : IsDistributiveElem F γ) :
    IsDistributiveElem F (-γ) := by
  intro α β
  rw [_root_.mul_neg, _root_.mul_neg, _root_.mul_neg, h, neg_add]

/-- Differences of distributive elements are distributive. -/
theorem IsDistributiveElem.sub {γ₁ γ₂ : F}
    (h₁ : IsDistributiveElem F γ₁) (h₂ : IsDistributiveElem F γ₂) :
    IsDistributiveElem F (γ₁ - γ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Products of distributive elements are distributive. -/
theorem IsDistributiveElem.mul {γ₁ γ₂ : F}
    (h₁ : IsDistributiveElem F γ₁) (h₂ : IsDistributiveElem F γ₂) :
    IsDistributiveElem F (γ₁ * γ₂) := by
  intro α β
  calc
    (α + β) * (γ₁ * γ₂) = ((α + β) * γ₁) * γ₂ := (mul_assoc _ _ _).symm
    _ = (α * γ₁ + β * γ₁) * γ₂ := by rw [h₁]
    _ = (α * γ₁) * γ₂ + (β * γ₁) * γ₂ := h₂ _ _
    _ = α * (γ₁ * γ₂) + β * (γ₁ * γ₂) := by rw [mul_assoc, mul_assoc]

/-- Multiplicative inverses of distributive elements are distributive. -/
theorem IsDistributiveElem.inv {γ : F} (h : IsDistributiveElem F γ) :
    IsDistributiveElem F γ⁻¹ := by
  by_cases hγ : γ = 0
  · simp [hγ]
  · intro α β
    calc
      (α + β) * γ⁻¹ = ((α * γ⁻¹ * γ + β * γ⁻¹ * γ)) * γ⁻¹ := by
        simp only [inv_mul_cancel_right₀ hγ]
      _ = ((α * γ⁻¹ + β * γ⁻¹) * γ) * γ⁻¹ := by rw [h]
      _ = α * γ⁻¹ + β * γ⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hγ, mul_one]

/-- Quotients of distributive elements are distributive. -/
theorem IsDistributiveElem.div {γ₁ γ₂ : F}
    (h₁ : IsDistributiveElem F γ₁) (h₂ : IsDistributiveElem F γ₂) :
    IsDistributiveElem F (γ₁ / γ₂) := by
  rw [div_eq_mul_inv]
  exact h₁.mul h₂.inv

/-- Natural-number scalar multiples of distributive elements are distributive. -/
theorem IsDistributiveElem.nsmul {γ : F} (h : IsDistributiveElem F γ) (n : ℕ) :
    IsDistributiveElem F (n • γ) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [succ_nsmul] using ih.add h

/-- Integer scalar multiples of distributive elements are distributive. -/
theorem IsDistributiveElem.zsmul {γ : F} (h : IsDistributiveElem F γ) (k : ℤ) :
    IsDistributiveElem F (k • γ) := by
  cases k with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa [negSucc_zsmul] using (h.nsmul (n + 1)).neg

/-- Natural-number powers of distributive elements are distributive. -/
theorem IsDistributiveElem.pow {γ : F} (h : IsDistributiveElem F γ) (n : ℕ) :
    IsDistributiveElem F (γ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- Integer powers of distributive elements are distributive. -/
theorem IsDistributiveElem.zpow {γ : F} (h : IsDistributiveElem F γ) (k : ℤ) :
    IsDistributiveElem F (γ ^ k) := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h.pow n
  | negSucc n => simpa [zpow_negSucc] using (h.pow (n + 1)).inv

/-- Every natural scalar multiple `n • (1 : F)` of `1` is distributive in a left near-field. -/
theorem isDistributiveElem_nsmul_one (n : ℕ) : IsDistributiveElem F (n • (1 : F)) :=
  isDistributiveElem_one.nsmul n

/-- Every integer scalar multiple `k • (1 : F)` of `1` is distributive in a left near-field. -/
theorem isDistributiveElem_zsmul_one (k : ℤ) : IsDistributiveElem F (k • (1 : F)) :=
  isDistributiveElem_one.zsmul k

/-- When `R` is a `NonAssocSemiring`, every natural cast `(n : R)` is distributive. -/
theorem isDistributiveElem_natCast {R : Type*} [NonAssocSemiring R] (n : ℕ) :
    IsDistributiveElem R (n : R) :=
  fun α β ↦ add_mul α β (n : R)

/-- When `R` is a `NonAssocRing`, every integer cast `(k : R)` is distributive. -/
theorem isDistributiveElem_intCast {R : Type*} [NonAssocRing R] (k : ℤ) :
    IsDistributiveElem R (k : R) :=
  fun α β ↦ add_mul α β (k : R)

end DistributiveElem

/-- The distributive locus `F_{\mathfrak{d}}` of a left near-field `F`. -/
def distributiveSet (F : Type*) [LeftNearField F] : Set F :=
  {γ : F | IsDistributiveElem F γ}

/-- Membership in `distributiveSet F` characterizes distributive elements. -/
@[simp]
theorem mem_distributiveSet_iff {F : Type*} [LeftNearField F] {γ : F} :
    γ ∈ distributiveSet F ↔ IsDistributiveElem F γ :=
  Iff.rfl

/-- The distributive subring `F_{\mathfrak{d}}` of a left near-field `F`, represented as the
subtype of distributive elements `{γ : F // IsDistributiveElem F γ}`. -/
def DistributiveSubring (F : Type*) [LeftNearField F] : Type _ :=
  {γ : F // IsDistributiveElem F γ}

/-- Definitional expansion of `LeftNearField.DistributiveSubring`. -/
theorem distributiveSubring_def (F : Type*) [LeftNearField F] :
    DistributiveSubring F = {γ : F // IsDistributiveElem F γ} :=
  rfl

namespace DistributiveSubring

section

variable {F : Type*} [LeftNearField F]

/-- Canonical coercion from `DistributiveSubring F` to the ambient left near-field `F`. -/
instance : CoeOut (DistributiveSubring F) F :=
  ⟨Subtype.val⟩

/-- Two elements of `DistributiveSubring F` are equal when their ambient scalars in `F` agree. -/
@[ext]
theorem ext {x y : DistributiveSubring F} (h : (x : F) = y) : x = y :=
  Subtype.ext h

/-- Coercion from `DistributiveSubring F` to `F` is injective. -/
theorem coe_injective : Function.Injective ((↑) : DistributiveSubring F → F) :=
  Subtype.coe_injective

/-- Every element of `DistributiveSubring F` is distributive in `F`. -/
theorem coe_prop (x : DistributiveSubring F) : IsDistributiveElem F (x : F) :=
  x.property

/-- Additive zero element of `DistributiveSubring F`. -/
@[reducible] instance : Zero (DistributiveSubring F) :=
  ⟨⟨0, isDistributiveElem_zero⟩⟩

/-- Multiplicative identity element of `DistributiveSubring F`. -/
@[reducible] instance : One (DistributiveSubring F) :=
  ⟨⟨1, isDistributiveElem_one⟩⟩

/-- Addition on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Add (DistributiveSubring F) :=
  ⟨fun x y ↦ ⟨(x : F) + y, x.property.add y.property⟩⟩

/-- Additive negation on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Neg (DistributiveSubring F) :=
  ⟨fun x ↦ ⟨-(x : F), x.property.neg⟩⟩

/-- Subtraction on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Sub (DistributiveSubring F) :=
  ⟨fun x y ↦ ⟨(x : F) - y, x.property.sub y.property⟩⟩

/-- Multiplication on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Mul (DistributiveSubring F) :=
  ⟨fun x y ↦ ⟨(x : F) * y, x.property.mul y.property⟩⟩

/-- Multiplicative inverse on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Inv (DistributiveSubring F) :=
  ⟨fun x ↦ ⟨(x : F)⁻¹, x.property.inv⟩⟩

/-- Division on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Div (DistributiveSubring F) :=
  ⟨fun x y ↦ ⟨(x : F) / y, x.property.div y.property⟩⟩

/-- Natural-number scalar action on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : SMul ℕ (DistributiveSubring F) :=
  ⟨fun n x ↦ ⟨n • (x : F), x.property.nsmul n⟩⟩

/-- Integer scalar action on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : SMul ℤ (DistributiveSubring F) :=
  ⟨fun k x ↦ ⟨k • (x : F), x.property.zsmul k⟩⟩

/-- Natural-number power operation on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Pow (DistributiveSubring F) ℕ :=
  ⟨fun x n ↦ ⟨(x : F) ^ n, x.property.pow n⟩⟩

/-- Integer power operation on `DistributiveSubring F` inherited from `F`. -/
@[reducible] instance : Pow (DistributiveSubring F) ℤ :=
  ⟨fun x k ↦ ⟨(x : F) ^ k, x.property.zpow k⟩⟩

/-- Canonical natural-number cast into `DistributiveSubring F` given by `n • (1 : F)`. -/
@[reducible] instance : NatCast (DistributiveSubring F) :=
  ⟨fun n ↦ ⟨n • (1 : F), isDistributiveElem_one.nsmul n⟩⟩

/-- Canonical integer cast into `DistributiveSubring F` given by `k • (1 : F)`. -/
@[reducible] instance : IntCast (DistributiveSubring F) :=
  ⟨fun k ↦ ⟨k • (1 : F), isDistributiveElem_one.zsmul k⟩⟩

/-- The distributive subring `DistributiveSubring F` of any left near-field `F` is a division
ring under the induced operations. -/
instance instDivisionRing : DivisionRing (DistributiveSubring F) where
  add := (· + ·)
  add_assoc a b c := ext (add_assoc (a : F) b c)
  zero := 0
  zero_add a := ext (zero_add (a : F))
  add_zero a := ext (add_zero (a : F))
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_nsmul (a : F))
  nsmul_succ n a := ext (succ_nsmul (a : F) n)
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := ext (sub_eq_add_neg (a : F) b)
  zsmul := (· • ·)
  zsmul_zero' a := ext (zero_zsmul (a : F))
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n (a : F))
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n (a : F))
  neg_add_cancel a := ext (neg_add_cancel (a : F))
  add_comm a b := ext (add_comm (a : F) b)
  mul := (· * ·)
  left_distrib a b c := ext (left_distrib (a : F) b c)
  right_distrib a b c := ext (c.property (a : F) b)
  zero_mul a := ext (zero_mul (a : F))
  mul_zero a := ext (mul_zero (a : F))
  mul_assoc a b c := ext (mul_assoc (a : F) b c)
  one := 1
  one_mul a := ext (one_mul (a : F))
  mul_one a := ext (mul_one (a : F))
  npow n a := a ^ n
  npow_zero a := ext (pow_zero (a : F))
  npow_succ n a := ext (pow_succ (a : F) n)
  natCast := Nat.cast
  natCast_zero := ext (zero_nsmul (1 : F))
  natCast_succ n := ext (succ_nsmul (1 : F) n)
  intCast := Int.cast
  intCast_ofNat n := ext (natCast_zsmul (1 : F) n)
  intCast_negSucc n := ext (by
    change Int.negSucc n • (1 : F) = -((n + 1) • (1 : F))
    rw [negSucc_zsmul])
  inv := (·⁻¹)
  div := (· / ·)
  div_eq_mul_inv a b := ext (div_eq_mul_inv (a : F) b)
  zpow k a := a ^ k
  zpow_zero' a := ext (zpow_zero (a : F))
  zpow_succ' n a := ext (DivInvMonoid.zpow_succ' n (a : F))
  zpow_neg' n a := ext (DivInvMonoid.zpow_neg' n (a : F))
  exists_pair_ne :=
    ⟨0, 1, fun h ↦ zero_ne_one (α := F) (congrArg ((↑) : DistributiveSubring F → F) h)⟩
  inv_zero := ext inv_zero
  mul_inv_cancel a ha := ext (mul_inv_cancel₀ fun h ↦ ha (ext h))
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

@[simp, norm_cast]
theorem coe_zero : ((0 : DistributiveSubring F) : F) = 0 :=
  rfl

@[simp, norm_cast]
theorem coe_one : ((1 : DistributiveSubring F) : F) = 1 :=
  rfl

@[simp, norm_cast]
theorem coe_add (x y : DistributiveSubring F) : ((x + y : DistributiveSubring F) : F) = x + y :=
  rfl

@[simp, norm_cast]
theorem coe_neg (x : DistributiveSubring F) : ((-x : DistributiveSubring F) : F) = -x :=
  rfl

@[simp, norm_cast]
theorem coe_sub (x y : DistributiveSubring F) : ((x - y : DistributiveSubring F) : F) = x - y :=
  rfl

@[simp, norm_cast]
theorem coe_mul (x y : DistributiveSubring F) : ((x * y : DistributiveSubring F) : F) = x * y :=
  rfl

@[simp, norm_cast]
theorem coe_inv (x : DistributiveSubring F) : ((x⁻¹ : DistributiveSubring F) : F) = (x : F)⁻¹ :=
  rfl

@[simp, norm_cast]
theorem coe_div (x y : DistributiveSubring F) : ((x / y : DistributiveSubring F) : F) = x / y :=
  rfl

@[simp, norm_cast]
theorem coe_pow (x : DistributiveSubring F) (n : ℕ) :
    ((x ^ n : DistributiveSubring F) : F) = (x : F) ^ n :=
  rfl

@[simp, norm_cast]
theorem coe_zpow (x : DistributiveSubring F) (k : ℤ) :
    ((x ^ k : DistributiveSubring F) : F) = (x : F) ^ k :=
  rfl

/-- Coercion of a natural cast from `DistributiveSubring F` to `F` equals `n • (1 : F)`. -/
@[simp, norm_cast]
theorem coe_natCast (n : ℕ) : ((n : DistributiveSubring F) : F) = n • (1 : F) :=
  rfl

/-- Coercion of an integer cast from `DistributiveSubring F` to `F` equals `k • (1 : F)`. -/
@[simp, norm_cast]
theorem coe_intCast (k : ℤ) : ((k : DistributiveSubring F) : F) = k • (1 : F) :=
  rfl

/-- For a division ring `D`, coercing `(n : DistributiveSubring D)` to `D` equals `(n : D)`. -/
@[norm_cast]
theorem coe_natCast_of_divisionRing {D : Type*} [DivisionRing D] (n : ℕ) :
    ((n : DistributiveSubring D) : D) = (n : D) := by
  simp

/-- For a division ring `D`, coercing `(k : DistributiveSubring D)` to `D` equals `(k : D)`. -/
@[norm_cast]
theorem coe_intCast_of_divisionRing {D : Type*} [DivisionRing D] (k : ℤ) :
    ((k : DistributiveSubring D) : D) = (k : D) := by
  simp

/-- Coercion from `DistributiveSubring F` to `F` commutes with natural-number scalar action. -/
@[norm_cast]
theorem coe_nsmul (n : ℕ) (x : DistributiveSubring F) :
    ((n • x : DistributiveSubring F) : F) = n • (x : F) :=
  rfl

/-- Coercion from `DistributiveSubring F` to `F` commutes with integer scalar action. -/
@[norm_cast]
theorem coe_zsmul (k : ℤ) (x : DistributiveSubring F) :
    ((k • x : DistributiveSubring F) : F) = k • (x : F) :=
  rfl

end

end DistributiveSubring

/-- The multiplicative subgroup of distributive units in `Fˣ`. -/
def distributiveUnitsSubgroup (F : Type*) [LeftNearField F] : Subgroup Fˣ where
  carrier := {u : Fˣ | IsDistributiveElem F (u : F)}
  one_mem' := isDistributiveElem_one
  mul_mem' {u v} hu hv := by
    change IsDistributiveElem F ((u : F) * v)
    exact hu.mul hv
  inv_mem' {u} hu := by
    change IsDistributiveElem F ((u⁻¹ : Fˣ) : F)
    rw [Units.val_inv_eq_inv_val]
    exact hu.inv

@[simp]
theorem mem_distributiveUnitsSubgroup_iff {F : Type*} [LeftNearField F] {u : Fˣ} :
    u ∈ distributiveUnitsSubgroup F ↔ IsDistributiveElem F (u : F) :=
  Iff.rfl

/-- Multiplicative isomorphism between the unit group `(DistributiveSubring F)ˣ` and the
subgroup `distributiveUnitsSubgroup F ≤ Fˣ`. -/
def distributiveUnitsMulEquiv (F : Type*) [LeftNearField F] :
    (DistributiveSubring F)ˣ ≃* distributiveUnitsSubgroup F where
  toFun u :=
    ⟨⟨((u : DistributiveSubring F) : F), ((↑u⁻¹ : DistributiveSubring F) : F),
        show ((u : DistributiveSubring F) : F) * ((↑u⁻¹ : DistributiveSubring F) : F) = 1 from
          congrArg ((↑) : DistributiveSubring F → F) u.val_inv,
        show ((↑u⁻¹ : DistributiveSubring F) : F) * ((u : DistributiveSubring F) : F) = 1 from
          congrArg ((↑) : DistributiveSubring F → F) u.inv_val⟩,
      (u : DistributiveSubring F).property⟩
  invFun v :=
    ⟨⟨(v.val : F), v.property⟩, ⟨((v.val⁻¹ : Fˣ) : F),
      by rw [Units.val_inv_eq_inv_val]; exact v.property.inv⟩,
      DistributiveSubring.ext v.val.val_inv, DistributiveSubring.ext v.val.inv_val⟩
  left_inv u := Units.ext (DistributiveSubring.ext rfl)
  right_inv v := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

@[simp]
theorem coe_distributiveUnitsMulEquiv_apply {F : Type*} [LeftNearField F]
    (u : (DistributiveSubring F)ˣ) :
    ((distributiveUnitsMulEquiv F u : Fˣ) : F) = ((u : DistributiveSubring F) : F) :=
  rfl

@[simp]
theorem coe_distributiveUnitsMulEquiv_symm_apply {F : Type*} [LeftNearField F]
    (v : distributiveUnitsSubgroup F) :
    (((distributiveUnitsMulEquiv F).symm v : DistributiveSubring F) : F) = (v.val : F) :=
  rfl

theorem distributiveUnitsMulEquiv_symm_apply_coe {F : Type*} [LeftNearField F]
    (v : distributiveUnitsSubgroup F) :
    ((distributiveUnitsMulEquiv F).symm v : DistributiveSubring F) = ⟨(v.val : F), v.property⟩ :=
  rfl

/-- Every element of a division ring `D` is distributive. -/
theorem isDistributiveElem_of_divisionRing (D : Type*) [DivisionRing D] (γ : D) :
    IsDistributiveElem D γ :=
  fun α β ↦ add_mul α β γ

/-- In any division ring `D`, the distributive locus `distributiveSet D` is all of `D`. -/
@[simp]
theorem distributiveSet_eq_univ (D : Type*) [DivisionRing D] :
    distributiveSet D = Set.univ :=
  Set.eq_univ_iff_forall.mpr (isDistributiveElem_of_divisionRing D)

/-- For a division ring `D`, `DistributiveSubring D` is canonically ring-isomorphic to `D`. -/
def distributiveSubringRingEquiv (D : Type*) [DivisionRing D] : DistributiveSubring D ≃+* D where
  toFun x := x
  invFun γ := ⟨γ, isDistributiveElem_of_divisionRing D γ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem distributiveSubringRingEquiv_apply {D : Type*} [DivisionRing D]
    (x : DistributiveSubring D) : distributiveSubringRingEquiv D x = x :=
  rfl

@[simp]
theorem distributiveSubringRingEquiv_symm_apply {D : Type*} [DivisionRing D] (γ : D) :
    (distributiveSubringRingEquiv D).symm γ = ⟨γ, isDistributiveElem_of_divisionRing D γ⟩ :=
  rfl

/-- Every left near-field `F` is a right vector space over its distributive division subring
`DistributiveSubring F`, realized as a `Module (DistributiveSubring F)ᵐᵒᵖ F`. -/
instance instRightModuleDistributiveSubring {F : Type*} [LeftNearField F] :
    Module (DistributiveSubring F)ᵐᵒᵖ F where
  smul d α := α * (↑(MulOpposite.unop d) : F)
  one_smul α := mul_one α
  mul_smul d₁ d₂ α := by
    change α * ((↑(MulOpposite.unop d₂) : F) * ↑(MulOpposite.unop d₁)) =
      (α * (↑(MulOpposite.unop d₂) : F)) * (↑(MulOpposite.unop d₁) : F)
    rw [mul_assoc]
  smul_zero d := zero_mul (↑(MulOpposite.unop d) : F)
  smul_add d α β := (MulOpposite.unop d).property α β
  add_smul d₁ d₂ α := left_distrib α (↑(MulOpposite.unop d₁) : F) (↑(MulOpposite.unop d₂) : F)
  zero_smul α := mul_zero α

/-- Evaluation of the opposite-ring scalar action `MulOpposite.op d • α = α * (d : F)`. -/
@[simp, grind =]
theorem op_smul_eq_mul {F : Type*} [LeftNearField F] (d : DistributiveSubring F) (α : F) :
    MulOpposite.op d • α = α * (d : F) :=
  rfl

end LeftNearField

/-! ### 5. Concrete nontrivial benchmarks and sharpness witnesses -/

namespace ScalarGroup

/-- In the characteristic-`2` field `ZMod 2`, the distinguished sign involution equals `1`. -/
theorem zmodTwo_signElem_eq_one : (signElem : ZMod 2) = 1 := by
  decide

/-- In `ZMod 2`, sign conjugation is the identity map. -/
theorem zmodTwo_signConj_eq_id (α : ZMod 2) : signConj α = α := by
  simp [signConj]

/-- In `ℚ`, the distinguished sign involution equals `-1`. -/
theorem rat_signElem_eq_neg_one : (signElem : ℚ) = -1 :=
  rfl

/-- In `ℚ`, the distinguished sign involution is distinct from `1`. -/
theorem rat_signElem_ne_one : (signElem : ℚ) ≠ 1 := by
  rw [rat_signElem_eq_neg_one]
  decide

/-- `WithZero (Multiplicative ℤ)` forms a genuine non-ring scalar group with `signElem = 1`. -/
instance instWithZeroMultiplicativeInt : ScalarGroup (WithZero (Multiplicative ℤ)) where
  signElem := 1
  sq_eq_one_iff x := by
    induction x using WithZero.recZeroCoe with
    | zero =>
      simp only [zero_ne_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        or_self]
    | coe u =>
      constructor
      · intro hu
        have hmul : u ^ 2 = 1 := WithZero.coe_inj.mp (by simpa [WithZero.coe_pow] using hu)
        have hadd : (2 : ℤ) * Multiplicative.toAdd u = 0 := by
          have := congrArg Multiplicative.toAdd hmul
          simpa [toAdd_pow, two_mul] using this
        have hz : Multiplicative.toAdd u = 0 := by omega
        have hu1 : u = 1 := by
          apply Multiplicative.toAdd.injective
          simpa using hz
        exact Or.inl (by simp [hu1])
      · rintro (h | h) <;> simp [h]

/-- In `WithZero (Multiplicative (ZMod 2 × ZMod 2))`, the equation `x ^ 2 = 1` has four
solutions, so no element `ε` makes `{1, ε}` the full solution set. -/
theorem not_exists_signElem_withZero_zmodTwo_prod :
    ¬ ∃ ε : WithZero (Multiplicative (ZMod 2 × ZMod 2)),
      ∀ x : WithZero (Multiplicative (ZMod 2 × ZMod 2)), x ^ 2 = 1 ↔ x = 1 ∨ x = ε := by
  rintro ⟨ε, hε⟩
  let a : WithZero (Multiplicative (ZMod 2 × ZMod 2)) :=
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) : Multiplicative (ZMod 2 × ZMod 2))
  let b : WithZero (Multiplicative (ZMod 2 × ZMod 2)) :=
    (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) : Multiplicative (ZMod 2 × ZMod 2))
  have ha_sq : a ^ 2 = 1 := by
    rw [← WithZero.coe_one]
    change ((Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ^ 2 :
      Multiplicative (ZMod 2 × ZMod 2)) : WithZero (Multiplicative (ZMod 2 × ZMod 2))) = _
    congr 1
  have hb_sq : b ^ 2 = 1 := by
    rw [← WithZero.coe_one]
    change ((Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ^ 2 :
      Multiplicative (ZMod 2 × ZMod 2)) : WithZero (Multiplicative (ZMod 2 × ZMod 2))) = _
    congr 1
  have ha_ne_one : a ≠ 1 := by
    intro h
    have : ((1, 0) : ZMod 2 × ZMod 2) = (0, 0) :=
      Multiplicative.ofAdd.injective (WithZero.coe_inj.mp h)
    revert this
    decide
  have hb_ne_one : b ≠ 1 := by
    intro h
    have : ((0, 1) : ZMod 2 × ZMod 2) = (0, 0) :=
      Multiplicative.ofAdd.injective (WithZero.coe_inj.mp h)
    revert this
    decide
  have hab : a ≠ b := by
    intro h
    have : ((1, 0) : ZMod 2 × ZMod 2) = (0, 1) :=
      Multiplicative.ofAdd.injective (WithZero.coe_inj.mp h)
    revert this
    decide
  have haε : a = ε := ((hε a).mp ha_sq).resolve_left ha_ne_one
  have hbε : b = ε := ((hε b).mp hb_sq).resolve_left hb_ne_one
  exact hab (haε.trans hbε.symm)

/-- The canonical `GroupWithZero` structure on `WithZero (Multiplicative (ZMod 2 × ZMod 2))`
cannot extend to a `ScalarGroup`. -/
theorem not_exists_scalarGroup_withZero_zmodTwo_prod :
    ¬ ∃ s : ScalarGroup (WithZero (Multiplicative (ZMod 2 × ZMod 2))),
      s.toGroupWithZero =
        (inferInstance : GroupWithZero (WithZero (Multiplicative (ZMod 2 × ZMod 2)))) := by
  rintro ⟨s, hs⟩
  refine not_exists_signElem_withZero_zmodTwo_prod ⟨s.signElem, fun x ↦ ?_⟩
  have hiff := s.sq_eq_one_iff x
  have hpow : @HPow.hPow _ ℕ _ (@instHPow _ ℕ s.toGroupWithZero.toMonoid.toPow) =
      (· ^ · : WithZero (Multiplicative (ZMod 2 × ZMod 2)) → ℕ → _) :=
    congrArg (fun g : GroupWithZero _ ↦
      @HPow.hPow _ ℕ _ (@instHPow _ ℕ g.toMonoid.toPow)) hs
  have hone : @OfNat.ofNat _ 1 (@One.toOfNat1 _ s.toGroupWithZero.toOne) =
      (1 : WithZero (Multiplicative (ZMod 2 × ZMod 2))) :=
    congrArg (fun g : GroupWithZero _ ↦ @OfNat.ofNat _ 1 (@One.toOfNat1 _ g.toOne)) hs
  change @HPow.hPow _ ℕ _ (@instHPow _ ℕ s.toGroupWithZero.toMonoid.toPow) x 2 =
      @OfNat.ofNat _ 1 (@One.toOfNat1 _ s.toGroupWithZero.toOne) ↔
      x = @OfNat.ofNat _ 1 (@One.toOfNat1 _ s.toGroupWithZero.toOne) ∨ x = s.signElem at hiff
  rwa [hpow, hone] at hiff

end ScalarGroup
