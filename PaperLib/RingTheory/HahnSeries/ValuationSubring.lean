module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.HahnSeries.Multiplication
public import TauCeti.RingTheory.HahnSeries.Valuation

/-!
# Valuation Subrings, Maximal Ideals, and Residue Fields of Hahn Series

For a linearly ordered cancellative additive commutative monoid `Γ` and a coefficient semiring,
ring, or field `R`, this module develops the non-negative-exponent Hahn series subobjects
`R⟦Γ≥0⟧`, the strictly-positive-order ideal `𝔪_{Γ, R}`, the constant-term splitting, units, the
Jacobson radical, local ring permanence, residue field isomorphisms, and valuation subrings over
fields (`HahnSeries.nonnegSubsemiring`, `HahnSeries.nonnegSubring`, `HahnSeries.nonnegSubalgebra`,
`HahnSeries.constantCoeffRingHom`, `HahnSeries.posOrderIdeal`,
`HahnSeries.quotientPosOrderIdealRingEquiv`, `HahnSeries.isUnit_nonnegSubring_iff`,
`HahnSeries.mem_jacobson_nonnegSubring_iff`, `HahnSeries.isLocalRing_nonnegSubring_iff`,
`HahnSeries.residueFieldNonnegSubringRingEquiv`,
`HahnSeries.valuationSubring_toSubring_eq_nonnegSubring`, `HahnSeries.unitPart`,
`HahnSeries.existsUnique_mem_posOrderIdeal_principal_decomp`,
`HahnSeries.isField_nonnegSubring_iff`).

## Main declarations

- `HahnSeries.nonnegSubsemiring`, `HahnSeries.nonnegSubring`, `HahnSeries.nonnegSubalgebra`,
  `HahnSeries.constantCoeffSubsemiringHom`, `HahnSeries.constantCoeffRingHom`,
  `HahnSeries.constantCoeffAlgHom`, `HahnSeries.nonnegC`, `HahnSeries.posOrderIdeal`,
  `HahnSeries.quotientPosOrderIdealRingEquiv`
- `HahnSeries.isUnit_nonnegSubring_iff`, `HahnSeries.mem_jacobson_nonnegSubring_iff`,
  `HahnSeries.isLocalRing_nonnegSubring_iff`, `HahnSeries.maximalIdeal_nonnegSubring`,
  `HahnSeries.residueFieldNonnegSubringRingEquiv`, `HahnSeries.residueFieldNonnegSubringEquivField`
- `HahnSeries.valuationSubring_toSubring_eq_nonnegSubring`,
  `HahnSeries.nonnegSubringRingEquivValuationSubring`, `HahnSeries.unitPart`,
  `HahnSeries.single_order_mul_unitPart`,
  `HahnSeries.existsUnique_mem_posOrderIdeal_principal_decomp`,
  `HahnSeries.nonnegSubring_eq_top_iff`, `HahnSeries.isField_nonnegSubring_iff`
-/

@[expose] public section

open scoped WithZero

namespace HahnSeries


section OrderSupport

variable {Γ R : Type*} [Zero Γ] [LinearOrder Γ] [Zero R]

/-- Over a linearly ordered exponent type `Γ` with `0`, a Hahn series `x : R⟦Γ⟧` satisfies
`0 ≤ x.orderTop` if and only if every coefficient at a strictly negative exponent vanishes. -/
theorem zero_le_orderTop_iff_coeff_eq_zero {x : R⟦Γ⟧} :
    0 ≤ x.orderTop ↔ ∀ g < 0, x.coeff g = 0 := by
  rw [le_orderTop_iff_forall]
  exact ⟨fun h g hg ↦ h g (by exact_mod_cast hg), fun h g hg ↦ h g (by exact_mod_cast hg)⟩

/-- Over a linearly ordered exponent type `Γ` with `0`, a Hahn series `x : R⟦Γ⟧` satisfies
`0 ≤ x.orderTop` if and only if every exponent in `x.support` is non-negative. -/
theorem zero_le_orderTop_iff_support {x : R⟦Γ⟧} :
    0 ≤ x.orderTop ↔ ∀ g ∈ x.support, 0 ≤ g := by
  rw [zero_le_orderTop_iff_coeff_eq_zero]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · by_contra hlt
    exact (mem_support x g).mp hg (h g (lt_of_not_ge hlt))
  · by_contra hne
    exact not_le_of_gt hg (h g ((mem_support x g).mpr hne))

/-- Over a linearly ordered exponent type `Γ` with `0`, a Hahn series `x : R⟦Γ⟧` satisfies
`0 < x.orderTop` if and only if `x.coeff g = 0` for every `g ≤ 0`. -/
theorem zero_lt_orderTop_iff_coeff_eq_zero {x : R⟦Γ⟧} :
    0 < x.orderTop ↔ ∀ g ≤ 0, x.coeff g = 0 := by
  refine ⟨fun hx g hg ↦ coeff_eq_zero_of_lt_orderTop ((WithTop.coe_le_coe.mpr hg).trans_lt hx),
    fun h ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← order_eq_orderTop_of_ne_zero hx, WithTop.coe_pos]
    by_contra hle
    exact (coeff_order_eq_zero.not.mpr hx) (h x.order (le_of_not_gt hle))

/-- Over a linearly ordered exponent type `Γ` with `0`, a Hahn series `x : R⟦Γ⟧` satisfies
`0 < x.orderTop` if and only if every exponent in `x.support` is strictly positive. -/
theorem zero_lt_orderTop_iff_support {x : R⟦Γ⟧} :
    0 < x.orderTop ↔ ∀ g ∈ x.support, 0 < g := by
  rw [zero_lt_orderTop_iff_coeff_eq_zero]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · by_contra hle
    exact (mem_support x g).mp hg (h g (le_of_not_gt hle))
  · by_contra hne
    exact not_lt_of_ge hg (h g ((mem_support x g).mpr hne))

/-- For `x : R⟦Γ⟧` with `0 ≤ x.orderTop`, `0 < x.orderTop` holds iff `x.coeff 0 = 0`. -/
theorem orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg {x : R⟦Γ⟧} (hx : 0 ≤ x.orderTop) :
    0 < x.orderTop ↔ x.coeff 0 = 0 :=
  ⟨coeff_eq_zero_of_lt_orderTop, fun h0 ↦ lt_of_le_of_ne hx (orderTop_ne_of_coeff_eq_zero h0).symm⟩

/-- For `x : R⟦Γ⟧` with `0 ≤ x.orderTop`, `x.orderTop = 0` holds iff `x.coeff 0 ≠ 0`. -/
theorem orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg {x : R⟦Γ⟧} (hx : 0 ≤ x.orderTop) :
    x.orderTop = 0 ↔ x.coeff 0 ≠ 0 := by
  rw [← not_iff_not, not_ne_iff, ← orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg hx]
  exact ⟨fun h ↦ lt_of_le_of_ne hx (Ne.symm h), ne_of_gt⟩

/-- If `x.orderTop = 0`, then `x.leadingCoeff = x.coeff 0`. -/
theorem leadingCoeff_eq_coeff_zero_of_orderTop_eq_zero {x : R⟦Γ⟧} (hx : x.orderTop = 0) :
    x.leadingCoeff = x.coeff 0 := by
  have hx0 : x ≠ 0 := by rw [← orderTop_ne_top, hx]; exact WithTop.zero_ne_top
  have hord : x.order = 0 := WithTop.coe_injective <| by
    rw [order_eq_orderTop_of_ne_zero hx0, hx, WithTop.coe_zero]
  rw [leadingCoeff_eq, hord]

end OrderSupport

section OrderSurjective

variable {Γ R : Type*} [Zero Γ] [PartialOrder Γ] [Zero R] [One R] [NeZero (1 : R)]

/-- Every exponent `g : Γ` is realized as the order of a monomial in `R⟦Γ⟧` when `(1 : R) ≠ 0`. -/
theorem order_surjective : Function.Surjective (HahnSeries.order : R⟦Γ⟧ → Γ) :=
  fun g ↦ ⟨single g 1, order_single one_ne_zero⟩

end OrderSurjective


section NonnegSubsemiring

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

variable [NonUnitalNonAssocSemiring R] in
/-- If `x, y : R⟦Γ⟧` have non-negative order, then `(x * y).coeff 0 = x.coeff 0 * y.coeff 0`. -/
theorem coeff_zero_mul_of_nonneg {x y : R⟦Γ⟧} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  simpa using coeff_mul_add_of_forall_le
    (zero_le_orderTop_iff_support.mp hx) (zero_le_orderTop_iff_support.mp hy)

section Semiring

variable [Semiring R]

variable (Γ R) in
/-- The subsemiring `R⟦Γ≥0⟧` of Hahn series over `R` with non-negative `orderTop`. -/
noncomputable def nonnegSubsemiring : Subsemiring R⟦Γ⟧ where
  carrier := {x : R⟦Γ⟧ | 0 ≤ x.orderTop}
  zero_mem' := by simp
  one_mem' := zero_le_orderTop_one
  add_mem' {x y} hx hy := by
    change 0 ≤ (x + y).orderTop
    exact (le_min hx hy).trans min_orderTop_le_orderTop_add
  mul_mem' {x y} hx hy := by
    change 0 ≤ (x * y).orderTop
    exact (add_nonneg hx hy).trans orderTop_add_le_mul

/-- Carrier-set unfolding of `nonnegSubsemiring Γ R`. -/
theorem nonnegSubsemiring_def : (nonnegSubsemiring Γ R : Set R⟦Γ⟧) = {x | 0 ≤ x.orderTop} := rfl

/-- Membership characterization for `nonnegSubsemiring Γ R`. -/
@[simp, grind =] theorem mem_nonnegSubsemiring_iff {x : R⟦Γ⟧} :
    x ∈ nonnegSubsemiring Γ R ↔ 0 ≤ x.orderTop := Iff.rfl

/-- Membership in `nonnegSubsemiring Γ R` via non-negativity of support exponents. -/
theorem mem_nonnegSubsemiring_iff_support {x : R⟦Γ⟧} :
    x ∈ nonnegSubsemiring Γ R ↔ ∀ g ∈ x.support, 0 ≤ g := zero_le_orderTop_iff_support

/-- Membership in `nonnegSubsemiring Γ R` via vanishing negative-exponent coefficients. -/
theorem mem_nonnegSubsemiring_iff_coeff_eq_zero {x : R⟦Γ⟧} :
    x ∈ nonnegSubsemiring Γ R ↔ ∀ g < 0, x.coeff g = 0 := zero_le_orderTop_iff_coeff_eq_zero

/-- Every constant Hahn series `C r` belongs to `nonnegSubsemiring Γ R`. -/
theorem C_mem_nonnegSubsemiring (r : R) : C r ∈ nonnegSubsemiring Γ R :=
  zero_le_orderTop_single le_rfl r

/-- Every monomial `single g r` of non-negative exponent `0 ≤ g` belongs to
`nonnegSubsemiring Γ R`. -/
theorem single_mem_nonnegSubsemiring {g : Γ} (hg : 0 ≤ g) (r : R) :
    single g r ∈ nonnegSubsemiring Γ R := zero_le_orderTop_single hg r

/-- For `r ≠ 0`, `single g r` belongs to `nonnegSubsemiring Γ R` iff `0 ≤ g`. -/
theorem single_mem_nonnegSubsemiring_iff {g : Γ} {r : R} (hr : r ≠ 0) :
    single g r ∈ nonnegSubsemiring Γ R ↔ 0 ≤ g := by
  rw [mem_nonnegSubsemiring_iff, orderTop_single hr, ← WithTop.coe_zero, WithTop.coe_le_coe]

variable (Γ R) in
/-- The constant-term semiring homomorphism `nonnegSubsemiring Γ R →+* R` sending `x` to
`(x : R⟦Γ⟧).coeff 0`. -/
noncomputable def constantCoeffSubsemiringHom : nonnegSubsemiring Γ R →+* R where
  toFun x := (x : R⟦Γ⟧).coeff 0
  map_zero' := coeff_zero
  map_one' := by simp
  map_add' _ _ := coeff_add
  map_mul' x y := coeff_zero_mul_of_nonneg x.property y.property

/-- Definitional unfolding of `constantCoeffSubsemiringHom Γ R`. -/
theorem constantCoeffSubsemiringHom_def :
    ⇑(constantCoeffSubsemiringHom Γ R) = fun x : nonnegSubsemiring Γ R ↦ (x : R⟦Γ⟧).coeff 0 := rfl

/-- Evaluation of `constantCoeffSubsemiringHom Γ R` on `x : nonnegSubsemiring Γ R`. -/
@[simp, grind =] theorem constantCoeffSubsemiringHom_apply (x : nonnegSubsemiring Γ R) :
    constantCoeffSubsemiringHom Γ R x = (x : R⟦Γ⟧).coeff 0 := rfl

variable (Γ R) in
/-- The constant-series semiring homomorphism `R →+* nonnegSubsemiring Γ R` sending `r ↦ C r`. -/
noncomputable def nonnegSubsemiringC : R →+* nonnegSubsemiring Γ R :=
  C.codRestrict (nonnegSubsemiring Γ R) C_mem_nonnegSubsemiring

/-- Definitional unfolding of `nonnegSubsemiringC Γ R`. -/
theorem nonnegSubsemiringC_def (r : R) :
    nonnegSubsemiringC Γ R r = ⟨C r, C_mem_nonnegSubsemiring r⟩ := rfl

/-- Underlying Hahn series of `nonnegSubsemiringC Γ R r`. -/
@[simp, grind =] theorem coe_nonnegSubsemiringC (r : R) :
    ((nonnegSubsemiringC Γ R r : nonnegSubsemiring Γ R) : R⟦Γ⟧) = C r := rfl

/-- Applying `constantCoeffSubsemiringHom Γ R` to `nonnegSubsemiringC Γ R r` recovers `r`. -/
theorem constantCoeffSubsemiringHom_nonnegSubsemiringC (r : R) :
    constantCoeffSubsemiringHom Γ R (nonnegSubsemiringC Γ R r) = r := by simp

/-- `nonnegSubsemiringC Γ R` is a right inverse to `constantCoeffSubsemiringHom Γ R`. -/
theorem leftInverse_constantCoeffSubsemiringHom_nonnegSubsemiringC :
    Function.LeftInverse (constantCoeffSubsemiringHom Γ R) (nonnegSubsemiringC Γ R) :=
  constantCoeffSubsemiringHom_nonnegSubsemiringC

/-- The constant-term homomorphism `constantCoeffSubsemiringHom Γ R` is surjective. -/
theorem constantCoeffSubsemiringHom_surjective :
    Function.Surjective (constantCoeffSubsemiringHom Γ R) :=
  leftInverse_constantCoeffSubsemiringHom_nonnegSubsemiringC.surjective

end Semiring

end NonnegSubsemiring


section NonnegSubalgebra

variable {Γ A R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommSemiring A] [Semiring R] [Algebra A R]

variable (Γ A R) in
/-- The `A`-subalgebra `R⟦Γ≥0⟧` of Hahn series over an `A`-algebra `R` with non-negative
`orderTop`, equipped with the coefficientwise `A`-algebra structure. -/
noncomputable def nonnegSubalgebra : Subalgebra A R⟦Γ⟧ where
  __ := nonnegSubsemiring Γ R
  algebraMap_mem' a := by rw [algebraMap_apply]; exact C_mem_nonnegSubsemiring (algebraMap A R a)

/-- Carrier-set unfolding of `nonnegSubalgebra Γ A R`. -/
theorem nonnegSubalgebra_def : (nonnegSubalgebra Γ A R : Set R⟦Γ⟧) = {x | 0 ≤ x.orderTop} := rfl

/-- The underlying subsemiring of `nonnegSubalgebra Γ A R` is `nonnegSubsemiring Γ R`. -/
@[simp] theorem nonnegSubalgebra_toSubsemiring :
    (nonnegSubalgebra Γ A R).toSubsemiring = nonnegSubsemiring Γ R := rfl

/-- Membership characterization for `nonnegSubalgebra Γ A R`. -/
@[simp, grind =] theorem mem_nonnegSubalgebra_iff {x : R⟦Γ⟧} :
    x ∈ nonnegSubalgebra Γ A R ↔ 0 ≤ x.orderTop := Iff.rfl

/-- Membership in `nonnegSubalgebra Γ A R` via non-negativity of support exponents. -/
theorem mem_nonnegSubalgebra_iff_support {x : R⟦Γ⟧} :
    x ∈ nonnegSubalgebra Γ A R ↔ ∀ g ∈ x.support, 0 ≤ g := zero_le_orderTop_iff_support

/-- Membership in `nonnegSubalgebra Γ A R` via vanishing negative-exponent coefficients. -/
theorem mem_nonnegSubalgebra_iff_coeff_eq_zero {x : R⟦Γ⟧} :
    x ∈ nonnegSubalgebra Γ A R ↔ ∀ g < 0, x.coeff g = 0 := zero_le_orderTop_iff_coeff_eq_zero

/-- Every constant Hahn series `C r` belongs to `nonnegSubalgebra Γ A R`. -/
theorem C_mem_nonnegSubalgebra (r : R) : C r ∈ nonnegSubalgebra Γ A R :=
  C_mem_nonnegSubsemiring r

/-- Every monomial `single g r` of non-negative exponent `0 ≤ g` belongs to
`nonnegSubalgebra Γ A R`. -/
theorem single_mem_nonnegSubalgebra {g : Γ} (hg : 0 ≤ g) (r : R) :
    single g r ∈ nonnegSubalgebra Γ A R := single_mem_nonnegSubsemiring hg r

variable (Γ A R) in
/-- The constant-term `A`-algebra homomorphism `nonnegSubalgebra Γ A R →ₐ[A] R` sending `x` to
`(x : R⟦Γ⟧).coeff 0`. -/
noncomputable def constantCoeffAlgHom : nonnegSubalgebra Γ A R →ₐ[A] R where
  __ := constantCoeffSubsemiringHom Γ R
  commutes' a := by change (algebraMap A R⟦Γ⟧ a).coeff 0 = algebraMap A R a; simp [algebraMap_apply]

/-- Definitional unfolding of `constantCoeffAlgHom Γ A R`. -/
theorem constantCoeffAlgHom_def :
    ⇑(constantCoeffAlgHom Γ A R) = fun x : nonnegSubalgebra Γ A R ↦ (x : R⟦Γ⟧).coeff 0 := rfl

/-- Evaluation of `constantCoeffAlgHom Γ A R` on `x : nonnegSubalgebra Γ A R`. -/
@[simp, grind =] theorem constantCoeffAlgHom_apply (x : nonnegSubalgebra Γ A R) :
    constantCoeffAlgHom Γ A R x = (x : R⟦Γ⟧).coeff 0 := rfl

variable (Γ A R) in
/-- The constant-series `A`-algebra section `R →ₐ[A] nonnegSubalgebra Γ A R` sending `r ↦ C r`. -/
noncomputable def nonnegAlgC : R →ₐ[A] nonnegSubalgebra Γ A R where
  __ := C.codRestrict (nonnegSubalgebra Γ A R).toSubsemiring C_mem_nonnegSubalgebra
  commutes' _ := Subtype.ext rfl

/-- Definitional unfolding of `nonnegAlgC Γ A R`. -/
theorem nonnegAlgC_def (r : R) :
    nonnegAlgC Γ A R r = ⟨C r, C_mem_nonnegSubalgebra r⟩ := rfl

/-- Underlying Hahn series of `nonnegAlgC Γ A R r`. -/
@[simp, grind =] theorem coe_nonnegAlgC (r : R) :
    ((nonnegAlgC Γ A R r : nonnegSubalgebra Γ A R) : R⟦Γ⟧) = C r := rfl

/-- Applying `constantCoeffAlgHom Γ A R` to `nonnegAlgC Γ A R r` recovers `r`. -/
theorem constantCoeffAlgHom_nonnegAlgC (r : R) :
    constantCoeffAlgHom Γ A R (nonnegAlgC Γ A R r) = r := by simp

/-- `nonnegAlgC Γ A R` is a right inverse to `constantCoeffAlgHom Γ A R`. -/
theorem leftInverse_constantCoeffAlgHom_nonnegAlgC :
    Function.LeftInverse (constantCoeffAlgHom Γ A R) (nonnegAlgC Γ A R) :=
  constantCoeffAlgHom_nonnegAlgC

/-- The constant-term `A`-algebra homomorphism `constantCoeffAlgHom Γ A R` is surjective. -/
theorem constantCoeffAlgHom_surjective :
    Function.Surjective (constantCoeffAlgHom Γ A R) :=
  leftInverse_constantCoeffAlgHom_nonnegAlgC.surjective

end NonnegSubalgebra


section NonnegSubring

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [Ring R]

variable (Γ R) in
/-- The subring `R⟦Γ≥0⟧` of Hahn series over a ring `R` with non-negative `orderTop`. -/
noncomputable def nonnegSubring : Subring R⟦Γ⟧ where
  __ := nonnegSubsemiring Γ R
  neg_mem' {x} hx := by change 0 ≤ (-x).orderTop; rwa [orderTop_neg]

/-- Carrier-set unfolding of `nonnegSubring Γ R`. -/
theorem nonnegSubring_def : (nonnegSubring Γ R : Set R⟦Γ⟧) = {x | 0 ≤ x.orderTop} := rfl

/-- The underlying subsemiring of `nonnegSubring Γ R` is `nonnegSubsemiring Γ R`. -/
@[simp] theorem nonnegSubring_toSubsemiring :
    (nonnegSubring Γ R).toSubsemiring = nonnegSubsemiring Γ R := rfl

/-- Membership characterization for `nonnegSubring Γ R`. -/
@[simp, grind =] theorem mem_nonnegSubring_iff {x : R⟦Γ⟧} :
    x ∈ nonnegSubring Γ R ↔ 0 ≤ x.orderTop := Iff.rfl

/-- Membership in `nonnegSubring Γ R` is equivalent to non-negativity of all support exponents. -/
theorem mem_nonnegSubring_iff_support {x : R⟦Γ⟧} :
    x ∈ nonnegSubring Γ R ↔ ∀ g ∈ x.support, 0 ≤ g := zero_le_orderTop_iff_support

/-- Membership in `nonnegSubring Γ R` is equivalent to vanishing of all negative-exponent
coefficients. -/
theorem mem_nonnegSubring_iff_coeff_eq_zero {x : R⟦Γ⟧} :
    x ∈ nonnegSubring Γ R ↔ ∀ g < 0, x.coeff g = 0 := zero_le_orderTop_iff_coeff_eq_zero

/-- Every constant Hahn series `C r` belongs to `nonnegSubring Γ R`. -/
theorem C_mem_nonnegSubring (r : R) : C r ∈ nonnegSubring Γ R := C_mem_nonnegSubsemiring r

/-- Every monomial `single g r` of non-negative exponent `0 ≤ g` belongs to `nonnegSubring Γ R`. -/
theorem single_mem_nonnegSubring {g : Γ} (hg : 0 ≤ g) (r : R) :
    single g r ∈ nonnegSubring Γ R := single_mem_nonnegSubsemiring hg r

/-- For `r ≠ 0`, `single g r` belongs to `nonnegSubring Γ R` iff `0 ≤ g`. -/
theorem single_mem_nonnegSubring_iff {g : Γ} {r : R} (hr : r ≠ 0) :
    single g r ∈ nonnegSubring Γ R ↔ 0 ≤ g := single_mem_nonnegSubsemiring_iff hr

variable (Γ R) in
/-- The constant-term ring homomorphism `nonnegSubring Γ R →+* R` sending `x ↦ (x : R⟦Γ⟧).coeff 0`.
-/
noncomputable def constantCoeffRingHom : nonnegSubring Γ R →+* R :=
  constantCoeffSubsemiringHom Γ R

/-- Definitional unfolding of `constantCoeffRingHom Γ R`. -/
theorem constantCoeffRingHom_def :
    ⇑(constantCoeffRingHom Γ R) = fun x : nonnegSubring Γ R ↦ (x : R⟦Γ⟧).coeff 0 := rfl

/-- Evaluation of `constantCoeffRingHom Γ R` on `x : nonnegSubring Γ R`. -/
@[simp, grind =] theorem constantCoeffRingHom_apply (x : nonnegSubring Γ R) :
    constantCoeffRingHom Γ R x = (x : R⟦Γ⟧).coeff 0 := rfl

variable (Γ R) in
/-- The constant-series ring homomorphism `R →+* nonnegSubring Γ R` sending `r` to `C r`. -/
noncomputable def nonnegC : R →+* nonnegSubring Γ R :=
  C.codRestrict (nonnegSubring Γ R) C_mem_nonnegSubring

/-- Definitional unfolding of `nonnegC Γ R`. -/
theorem nonnegC_def (r : R) :
    nonnegC Γ R r = ⟨C r, C_mem_nonnegSubring r⟩ := rfl

/-- Underlying Hahn series of `nonnegC Γ R r`. -/
@[simp, grind =] theorem coe_nonnegC (r : R) :
    ((nonnegC Γ R r : nonnegSubring Γ R) : R⟦Γ⟧) = C r := rfl

/-- Applying `constantCoeffRingHom Γ R` to `nonnegC Γ R r` recovers `r`. -/
theorem constantCoeffRingHom_nonnegC (r : R) :
    constantCoeffRingHom Γ R (nonnegC Γ R r) = r := by simp

/-- `nonnegC Γ R` is a right inverse to `constantCoeffRingHom Γ R`. -/
theorem leftInverse_constantCoeffRingHom_nonnegC :
    Function.LeftInverse (constantCoeffRingHom Γ R) (nonnegC Γ R) :=
  constantCoeffRingHom_nonnegC

/-- Composition of `constantCoeffRingHom Γ R` with `nonnegC Γ R` is the identity on `R`. -/
@[simp] theorem constantCoeffRingHom_comp_nonnegC :
    (constantCoeffRingHom Γ R).comp (nonnegC Γ R) = RingHom.id R := by ext; simp

/-- The constant section `nonnegC Γ R` is injective. -/
theorem nonnegC_injective : Function.Injective (nonnegC Γ R) :=
  leftInverse_constantCoeffRingHom_nonnegC.injective

/-- The constant-term ring homomorphism `constantCoeffRingHom Γ R` is surjective. -/
theorem constantCoeffRingHom_surjective :
    Function.Surjective (constantCoeffRingHom Γ R) :=
  leftInverse_constantCoeffRingHom_nonnegC.surjective

end NonnegSubring


section PosOrderIdealAndUnits

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]

/-- If `z : R⟦Γ⟧` has strictly positive order, then the formal geometric series sum
`(SummableFamily.powers z).hsum` belongs to `nonnegSubring Γ R`. -/
theorem powers_hsum_mem_nonnegSubring {z : R⟦Γ⟧} (hz : 0 < z.orderTop) :
    (SummableFamily.powers z).hsum ∈ nonnegSubring Γ R := by
  rw [mem_nonnegSubring_iff_support]
  intro g hg
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (SummableFamily.support_hsum_subset hg)
  rw [SummableFamily.powers_of_orderTop_pos hz n] at hn
  exact mem_nonnegSubring_iff_support.mp
    (pow_mem (mem_nonnegSubring_iff.mpr (le_of_lt hz)) n) g hn

variable (Γ R) in
/-- The strictly-positive-order ideal `𝔪_{Γ, R} = ker (constantCoeffRingHom Γ R)` inside
`nonnegSubring Γ R`. -/
noncomputable def posOrderIdeal : Ideal (nonnegSubring Γ R) :=
  RingHom.ker (constantCoeffRingHom Γ R)

/-- Definitional unfolding of `posOrderIdeal Γ R`. -/
theorem posOrderIdeal_def :
    posOrderIdeal Γ R = RingHom.ker (constantCoeffRingHom Γ R) := rfl

/-- Membership characterization for `posOrderIdeal Γ R`. -/
@[simp, grind =] theorem mem_posOrderIdeal_iff {x : nonnegSubring Γ R} :
    x ∈ posOrderIdeal Γ R ↔ (x : R⟦Γ⟧).coeff 0 = 0 := Iff.rfl

/-- `x : nonnegSubring Γ R` belongs to `posOrderIdeal Γ R` iff `0 < (x : R⟦Γ⟧).orderTop`. -/
theorem mem_posOrderIdeal_iff_orderTop_pos {x : nonnegSubring Γ R} :
    x ∈ posOrderIdeal Γ R ↔ 0 < (x : R⟦Γ⟧).orderTop :=
  (orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg x.property).symm

/-- `x : nonnegSubring Γ R` belongs to `posOrderIdeal Γ R` iff every `g ∈ (x : R⟦Γ⟧).support`
satisfies `0 < g`. -/
theorem mem_posOrderIdeal_iff_support {x : nonnegSubring Γ R} :
    x ∈ posOrderIdeal Γ R ↔ ∀ g ∈ (x : R⟦Γ⟧).support, 0 < g :=
  mem_posOrderIdeal_iff_orderTop_pos.trans zero_lt_orderTop_iff_support

/-- Every monomial `single g r` of strictly positive exponent `0 < g` belongs to
`posOrderIdeal Γ R`. -/
theorem single_mem_posOrderIdeal {g : Γ} (hg : 0 < g) (r : R) :
    ⟨single g r, single_mem_nonnegSubring hg.le r⟩ ∈ posOrderIdeal Γ R := by
  rw [mem_posOrderIdeal_iff, coeff_single_of_ne hg.ne]

/-- For `0 ≤ g` and `r ≠ 0`, `single g r` belongs to `posOrderIdeal Γ R` iff `0 < g`. -/
theorem single_mem_posOrderIdeal_iff {g : Γ} (hg : 0 ≤ g) {r : R} (hr : r ≠ 0) :
    (⟨single g r, single_mem_nonnegSubring hg r⟩ : nonnegSubring Γ R) ∈ posOrderIdeal Γ R ↔
      0 < g := by
  rw [mem_posOrderIdeal_iff_orderTop_pos, orderTop_single hr, ← WithTop.coe_zero,
    WithTop.coe_lt_coe]

/-- A constant series `nonnegC Γ R r` lies in `posOrderIdeal Γ R` iff `r = 0`. -/
theorem nonnegC_mem_posOrderIdeal_iff {r : R} :
    nonnegC Γ R r ∈ posOrderIdeal Γ R ↔ r = 0 := by simp

/-- Subtracting `nonnegC Γ R (constantCoeffRingHom Γ R x)` from `x` lands in `posOrderIdeal Γ R`. -/
theorem sub_nonnegC_mem_posOrderIdeal (x : nonnegSubring Γ R) :
    x - nonnegC Γ R (constantCoeffRingHom Γ R x) ∈ posOrderIdeal Γ R := by simp

/-- Every `x : nonnegSubring Γ R` decomposes uniquely as `nonnegC Γ R r + m` with `r : R` and
`m ∈ posOrderIdeal Γ R`. -/
theorem existsUnique_eq_nonnegC_add_mem_posOrderIdeal (x : nonnegSubring Γ R) :
    ∃! p : R × nonnegSubring Γ R, p.2 ∈ posOrderIdeal Γ R ∧ x = nonnegC Γ R p.1 + p.2 := by
  refine ⟨(constantCoeffRingHom Γ R x, x - nonnegC Γ R (constantCoeffRingHom Γ R x)),
    ⟨sub_nonnegC_mem_posOrderIdeal x, (add_sub_cancel _ _).symm⟩, ?_⟩
  rintro ⟨r, m⟩ ⟨hm, hxm⟩
  have hr : r = constantCoeffRingHom Γ R x := by
    have h0 := congr_arg (constantCoeffRingHom Γ R) hxm
    rw [map_add, constantCoeffRingHom_nonnegC,
      show constantCoeffRingHom Γ R m = 0 from hm, add_zero] at h0
    exact h0.symm
  subst hr
  exact Prod.ext rfl (eq_sub_of_add_eq' hxm.symm)

variable (Γ R) in
/-- The canonical ring isomorphism `(nonnegSubring Γ R ⧸ posOrderIdeal Γ R) ≃+* R` induced by
`constantCoeffRingHom Γ R` and its explicit right inverse `nonnegC Γ R`. -/
noncomputable def quotientPosOrderIdealRingEquiv :
    (nonnegSubring Γ R ⧸ posOrderIdeal Γ R) ≃+* R :=
  RingHom.quotientKerEquivOfRightInverse
    (leftInverse_constantCoeffRingHom_nonnegC (Γ := Γ) (R := R))

/-- Definitional unfolding of `quotientPosOrderIdealRingEquiv Γ R`. -/
theorem quotientPosOrderIdealRingEquiv_def :
    quotientPosOrderIdealRingEquiv Γ R =
      RingHom.quotientKerEquivOfRightInverse
        (leftInverse_constantCoeffRingHom_nonnegC (Γ := Γ) (R := R)) := rfl

/-- Evaluation of `quotientPosOrderIdealRingEquiv Γ R` on a quotient class. -/
@[simp] theorem quotientPosOrderIdealRingEquiv_mk (x : nonnegSubring Γ R) :
    quotientPosOrderIdealRingEquiv Γ R (Ideal.Quotient.mk (posOrderIdeal Γ R) x) =
      (x : R⟦Γ⟧).coeff 0 := rfl

/-- Evaluation of the inverse of `quotientPosOrderIdealRingEquiv Γ R`. -/
@[simp] theorem quotientPosOrderIdealRingEquiv_symm_apply (r : R) :
    (quotientPosOrderIdealRingEquiv Γ R).symm r =
      Ideal.Quotient.mk (posOrderIdeal Γ R) (nonnegC Γ R r) := rfl

/-- An element `x : nonnegSubring Γ R` is a unit of `nonnegSubring Γ R` if and only if its
constant term `constantCoeffRingHom Γ R x` is a unit of `R`. -/
theorem isUnit_nonnegSubring_iff {x : nonnegSubring Γ R} :
    IsUnit x ↔ IsUnit (constantCoeffRingHom Γ R x) := by
  refine ⟨(constantCoeffRingHom Γ R).isUnit_map, fun hu ↦ ?_⟩
  let u : Rˣ := hu.unit
  have hu_val : (u : R) = (x : R⟦Γ⟧).coeff 0 := IsUnit.unit_spec hu
  let z : nonnegSubring Γ R := 1 - nonnegC Γ R (↑u⁻¹ : R) * x
  have hz_mem : z ∈ posOrderIdeal Γ R := by
    rw [mem_posOrderIdeal_iff]
    change constantCoeffRingHom Γ R (1 - nonnegC Γ R (↑u⁻¹ : R) * x) = 0
    rw [map_sub, map_one, map_mul, constantCoeffRingHom_nonnegC, constantCoeffRingHom_apply,
      ← hu_val, Units.inv_mul, sub_self]
  have hz_pos : 0 < (z : R⟦Γ⟧).orderTop := mem_posOrderIdeal_iff_orderTop_pos.mp hz_mem
  let w : nonnegSubring Γ R :=
    ⟨(SummableFamily.powers (z : R⟦Γ⟧)).hsum, powers_hsum_mem_nonnegSubring hz_pos⟩
  have hzw : (1 - z) * w = 1 := Subtype.ext (SummableFamily.one_sub_self_mul_hsum_powers hz_pos)
  rw [sub_sub_cancel 1 _] at hzw
  refine isUnit_iff_exists_inv.mpr ⟨nonnegC Γ R (↑u⁻¹ : R) * w, ?_⟩
  calc
    x * (nonnegC Γ R (↑u⁻¹ : R) * w) = (nonnegC Γ R (↑u⁻¹ : R) * x) * w := by ring
    _ = 1 := hzw

/-- A constant series `nonnegC Γ R r` is a unit in `nonnegSubring Γ R` iff `r` is a unit in `R`. -/
theorem isUnit_nonnegC_iff {r : R} : IsUnit (nonnegC Γ R r) ↔ IsUnit r := by
  rw [isUnit_nonnegSubring_iff, constantCoeffRingHom_nonnegC]

variable [Nontrivial R] in
/-- Over a nontrivial commutative ring `R`, `x : nonnegSubring Γ R` is a unit iff
`(x : R⟦Γ⟧).orderTop = 0 ∧ IsUnit (x : R⟦Γ⟧).leadingCoeff`. -/
theorem isUnit_nonnegSubring_iff_orderTop_eq_zero {x : nonnegSubring Γ R} :
    IsUnit x ↔ (x : R⟦Γ⟧).orderTop = 0 ∧ IsUnit (x : R⟦Γ⟧).leadingCoeff := by
  rw [isUnit_nonnegSubring_iff, constantCoeffRingHom_apply]
  refine ⟨fun hu ↦ ?_, fun ⟨hord, hlc⟩ ↦ ?_⟩
  · have hord : (x : R⟦Γ⟧).orderTop = 0 :=
      (orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg x.property).mpr hu.ne_zero
    exact ⟨hord, (leadingCoeff_eq_coeff_zero_of_orderTop_eq_zero hord).symm ▸ hu⟩
  · rwa [← leadingCoeff_eq_coeff_zero_of_orderTop_eq_zero hord]

/-- `constantCoeffRingHom Γ R` reflects units and is therefore a local ring homomorphism. -/
instance isLocalHom_constantCoeffRingHom : IsLocalHom (constantCoeffRingHom Γ R) where
  map_nonunit _ hx := isUnit_nonnegSubring_iff.mpr hx

/-- `nonnegC Γ R` reflects units and is therefore a local ring homomorphism. -/
instance isLocalHom_nonnegC : IsLocalHom (nonnegC Γ R) where
  map_nonunit _ hr := (isUnit_nonnegC_iff (Γ := Γ) (R := R)).mp hr

/-- `x : nonnegSubring Γ R` lies in `Ring.jacobson (nonnegSubring Γ R)` iff its constant
coefficient lies in `Ring.jacobson R`. -/
theorem mem_jacobson_nonnegSubring_iff {x : nonnegSubring Γ R} :
    x ∈ Ring.jacobson (nonnegSubring Γ R) ↔ constantCoeffRingHom Γ R x ∈ Ring.jacobson R := by
  rw [Ring.mem_jacobson_iff, Ring.mem_jacobson_iff]
  refine ⟨fun hx r ↦ by simpa [isUnit_nonnegSubring_iff] using hx (nonnegC Γ R r),
    fun hx y ↦ ?_⟩
  rw [isUnit_nonnegSubring_iff, map_add, map_mul, map_one]
  exact hx (constantCoeffRingHom Γ R y)

/-- `posOrderIdeal Γ R` is contained in `Ring.jacobson (nonnegSubring Γ R)`. -/
theorem posOrderIdeal_le_jacobson :
    posOrderIdeal Γ R ≤ Ring.jacobson (nonnegSubring Γ R) := fun x hx ↦ by
  rw [mem_jacobson_nonnegSubring_iff, show constantCoeffRingHom Γ R x = 0 from hx]
  exact zero_mem _

/-- Every principal perturbation `1 + x` with `x ∈ posOrderIdeal Γ R` is a unit of
`nonnegSubring Γ R`. -/
theorem isUnit_one_add_of_mem_posOrderIdeal {x : nonnegSubring Γ R}
    (hx : x ∈ posOrderIdeal Γ R) : IsUnit (1 + x) := by
  rw [isUnit_nonnegSubring_iff, map_add, map_one, show constantCoeffRingHom Γ R x = 0 from hx,
    add_zero]
  exact isUnit_one

/-- If `R` is a local commutative ring, then `nonnegSubring Γ R` is a local ring. -/
instance instIsLocalRingNonnegSubring [IsLocalRing R] : IsLocalRing (nonnegSubring Γ R) :=
  (constantCoeffRingHom Γ R).domain_isLocalRing

/-- `nonnegSubring Γ R` is a local ring if and only if `R` is a local ring. -/
theorem isLocalRing_nonnegSubring_iff : IsLocalRing (nonnegSubring Γ R) ↔ IsLocalRing R :=
  ⟨fun _ ↦ (nonnegC Γ R).domain_isLocalRing, fun _ ↦ inferInstance⟩

end PosOrderIdealAndUnits


section LocalCoeffRing

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R] [IsLocalRing R]

/-- Over a local commutative ring `R`, the maximal ideal of `nonnegSubring Γ R` is the preimage of
`IsLocalRing.maximalIdeal R` along `constantCoeffRingHom Γ R`. -/
theorem maximalIdeal_nonnegSubring :
    IsLocalRing.maximalIdeal (nonnegSubring Γ R) =
      (IsLocalRing.maximalIdeal R).comap (constantCoeffRingHom Γ R) :=
  (IsLocalRing.maximalIdeal_comap (constantCoeffRingHom Γ R)).symm

/-- `x ∈ IsLocalRing.maximalIdeal (nonnegSubring Γ R)` iff
`constantCoeffRingHom Γ R x ∈ IsLocalRing.maximalIdeal R`. -/
theorem mem_maximalIdeal_nonnegSubring_iff {x : nonnegSubring Γ R} :
    x ∈ IsLocalRing.maximalIdeal (nonnegSubring Γ R) ↔
      constantCoeffRingHom Γ R x ∈ IsLocalRing.maximalIdeal R := by
  rw [maximalIdeal_nonnegSubring, Ideal.mem_comap]

variable (Γ R) in
/-- Over a local commutative ring `R`, `constantCoeffRingHom Γ R` and `nonnegC Γ R` induce
mutually inverse ring isomorphisms between `IsLocalRing.ResidueField (nonnegSubring Γ R)` and
`IsLocalRing.ResidueField R`. -/
noncomputable def residueFieldNonnegSubringRingEquiv :
    IsLocalRing.ResidueField (nonnegSubring Γ R) ≃+* IsLocalRing.ResidueField R :=
  RingEquiv.ofRingHom
    (IsLocalRing.ResidueField.map (constantCoeffRingHom Γ R))
    (IsLocalRing.ResidueField.map (nonnegC Γ R))
    (RingHom.ext fun z ↦ by obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z; simp)
    (RingHom.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
        IsLocalRing.ResidueField.map_residue]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_nonnegSubring_iff]
      simp)

/-- Underlying ring homomorphism of `residueFieldNonnegSubringRingEquiv Γ R`. -/
theorem residueFieldNonnegSubringRingEquiv_def :
    (residueFieldNonnegSubringRingEquiv Γ R :
      IsLocalRing.ResidueField (nonnegSubring Γ R) →+* IsLocalRing.ResidueField R) =
      IsLocalRing.ResidueField.map (constantCoeffRingHom Γ R) := rfl

/-- Evaluation of `residueFieldNonnegSubringRingEquiv Γ R` on a residue class. -/
@[simp] theorem residueFieldNonnegSubringRingEquiv_residue (x : nonnegSubring Γ R) :
    residueFieldNonnegSubringRingEquiv Γ R (IsLocalRing.residue (nonnegSubring Γ R) x) =
      IsLocalRing.residue R ((x : R⟦Γ⟧).coeff 0) := rfl

/-- Evaluation of the inverse of `residueFieldNonnegSubringRingEquiv Γ R` on a residue class. -/
@[simp] theorem residueFieldNonnegSubringRingEquiv_symm_residue (r : R) :
    (residueFieldNonnegSubringRingEquiv Γ R).symm (IsLocalRing.residue R r) =
      IsLocalRing.residue (nonnegSubring Γ R) (nonnegC Γ R r) := rfl

end LocalCoeffRing

section FieldCoeffMonoid

variable {Γ K : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [Field K]

/-- Over a field `K`, the maximal ideal of `nonnegSubring Γ K` coincides with `posOrderIdeal Γ K`.
-/
theorem maximalIdeal_nonnegSubring_eq_posOrderIdeal :
    IsLocalRing.maximalIdeal (nonnegSubring Γ K) = posOrderIdeal Γ K := by
  rw [maximalIdeal_nonnegSubring, IsLocalRing.maximalIdeal_eq_bot]; rfl

variable (Γ K) in
/-- Over a field `K`, the residue field of `nonnegSubring Γ K` is canonically isomorphic to `K`
via constant-term evaluation. -/
noncomputable def residueFieldNonnegSubringEquivField :
    IsLocalRing.ResidueField (nonnegSubring Γ K) ≃+* K :=
  RingEquiv.ofRingHom
    (IsLocalRing.ResidueField.lift (constantCoeffRingHom Γ K))
    ((IsLocalRing.residue (nonnegSubring Γ K)).comp (nonnegC Γ K))
    (RingHom.ext fun k ↦ by simp)
    (RingHom.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
        IsLocalRing.ResidueField.lift_residue_apply]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        maximalIdeal_nonnegSubring_eq_posOrderIdeal]
      simp)

/-- Underlying ring homomorphism of `residueFieldNonnegSubringEquivField Γ K`. -/
theorem residueFieldNonnegSubringEquivField_def :
    (residueFieldNonnegSubringEquivField Γ K :
      IsLocalRing.ResidueField (nonnegSubring Γ K) →+* K) =
      IsLocalRing.ResidueField.lift (constantCoeffRingHom Γ K) := rfl

/-- Evaluation of `residueFieldNonnegSubringEquivField Γ K` on a residue class. -/
@[simp] theorem residueFieldNonnegSubringEquivField_residue (x : nonnegSubring Γ K) :
    residueFieldNonnegSubringEquivField Γ K (IsLocalRing.residue (nonnegSubring Γ K) x) =
      (x : K⟦Γ⟧).coeff 0 := rfl

/-- Evaluation of the inverse of `residueFieldNonnegSubringEquivField Γ K`. -/
@[simp] theorem residueFieldNonnegSubringEquivField_symm_apply (k : K) :
    (residueFieldNonnegSubringEquivField Γ K).symm k =
      IsLocalRing.residue (nonnegSubring Γ K) (nonnegC Γ K k) := rfl

end FieldCoeffMonoid


section ValuationSubringField

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- On `K⟦Γ⟧`, `HahnSeries.valuation Γ K x ≤ 1` holds if and only if `0 ≤ x.orderTop`. -/
theorem valuation_le_one_iff (x : K⟦Γ⟧) :
    HahnSeries.valuation Γ K x ≤ 1 ↔ 0 ≤ x.orderTop := by
  have h1 : (1 : Γᵐ⁰) = WithZero.exp (-(0 : Γ)) := by simp
  rw [h1, HahnSeries.valuation_le_exp_neg_iff, WithTop.coe_zero]

/-- On `K⟦Γ⟧`, `HahnSeries.valuation Γ K x = 1` holds if and only if `x.orderTop = 0`. -/
theorem valuation_eq_one_iff {x : K⟦Γ⟧} :
    HahnSeries.valuation Γ K x = 1 ↔ x.orderTop = 0 := by
  rw [le_antisymm_iff, valuation_le_one_iff]
  have h1 : (1 : Γᵐ⁰) = HahnSeries.valuation Γ K 1 := (map_one _).symm
  rw [h1, HahnSeries.valuation_le_valuation_iff, orderTop_one, eq_comm, le_antisymm_iff, and_comm]

/-- `x : K⟦Γ⟧` belongs to `(HahnSeries.valuation Γ K).valuationSubring` iff `0 ≤ x.orderTop`. -/
theorem mem_valuation_valuationSubring_iff (x : K⟦Γ⟧) :
    x ∈ (HahnSeries.valuation Γ K).valuationSubring ↔ 0 ≤ x.orderTop :=
  (Valuation.mem_valuationSubring_iff (HahnSeries.valuation Γ K) x).trans (valuation_le_one_iff x)

/-- Over a field `K` and a linearly ordered additive commutative group `Γ`, the valuation subring
of `HahnSeries.valuation Γ K` coincides as a subring of `K⟦Γ⟧` with `nonnegSubring Γ K`. -/
theorem valuationSubring_toSubring_eq_nonnegSubring :
    ((HahnSeries.valuation Γ K).valuationSubring).toSubring = nonnegSubring Γ K :=
  Subring.ext mem_valuation_valuationSubring_iff

variable (Γ K) in
/-- Canonical ring isomorphism between `nonnegSubring Γ K` and
`(HahnSeries.valuation Γ K).valuationSubring`. -/
noncomputable def nonnegSubringRingEquivValuationSubring :
    nonnegSubring Γ K ≃+* (HahnSeries.valuation Γ K).valuationSubring where
  toFun x := ⟨x.val, (mem_valuation_valuationSubring_iff x.val).mpr x.property⟩
  invFun x := ⟨x.val, (mem_valuation_valuationSubring_iff x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `nonnegSubringRingEquivValuationSubring Γ K`. -/
theorem nonnegSubringRingEquivValuationSubring_def (x : nonnegSubring Γ K) :
    nonnegSubringRingEquivValuationSubring Γ K x =
      ⟨x.val, (mem_valuation_valuationSubring_iff x.val).mpr x.property⟩ := rfl

/-- Underlying Hahn series of `nonnegSubringRingEquivValuationSubring Γ K x`. -/
@[simp] theorem nonnegSubringRingEquivValuationSubring_apply (x : nonnegSubring Γ K) :
    ((nonnegSubringRingEquivValuationSubring Γ K x :
      (HahnSeries.valuation Γ K).valuationSubring) : K⟦Γ⟧) = x := rfl

/-- Underlying Hahn series of `(nonnegSubringRingEquivValuationSubring Γ K).symm x`. -/
@[simp] theorem nonnegSubringRingEquivValuationSubring_symm_apply
    (x : (HahnSeries.valuation Γ K).valuationSubring) :
    (((nonnegSubringRingEquivValuationSubring Γ K).symm x : nonnegSubring Γ K) : K⟦Γ⟧) = x := rfl

/-- `nonnegSubring Γ K` is an integral domain. -/
instance instIsDomainNonnegSubring : IsDomain (nonnegSubring Γ K) := inferInstance

/-- For every `x : K⟦Γ⟧`, either `x ∈ nonnegSubring Γ K` or `x⁻¹ ∈ nonnegSubring Γ K`. -/
theorem mem_nonnegSubring_or_inv_mem (x : K⟦Γ⟧) :
    x ∈ nonnegSubring Γ K ∨ x⁻¹ ∈ nonnegSubring Γ K :=
  ((HahnSeries.valuation Γ K).valuationSubring.mem_or_inv_mem x).imp
    (mem_valuation_valuationSubring_iff x).mp (mem_valuation_valuationSubring_iff x⁻¹).mp

/-- `x : K⟦Γ⟧` satisfies `x ∈ nonnegSubring Γ K ∧ x⁻¹ ∈ nonnegSubring Γ K` iff `x = 0` or
`x.orderTop = 0` (guarding totalized `0⁻¹ = 0`; see `mem_nonnegSubring_and_inv_mem_iff`). -/
theorem mem_nonnegSubring_and_inv_mem_iff_eq_zero_or_orderTop_eq_zero {x : K⟦Γ⟧} :
    x ∈ nonnegSubring Γ K ∧ x⁻¹ ∈ nonnegSubring Γ K ↔ x = 0 ∨ x.orderTop = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or, mem_nonnegSubring_iff]
    have hsum : x.orderTop + x⁻¹.orderTop = 0 := by
      rw [← orderTop_mul, mul_inv_cancel₀ hx, orderTop_one]
    refine ⟨fun ⟨hx0, hinv0⟩ ↦ le_antisymm ?_ hx0, fun hord ↦ ?_⟩
    · have hle : x.orderTop + 0 ≤ x.orderTop + x⁻¹.orderTop := add_le_add_right hinv0 x.orderTop
      rwa [add_zero, hsum] at hle
    · rw [hord, zero_add] at hsum; rw [hord, hsum]; exact ⟨le_rfl, le_rfl⟩

/-- A nonzero `x : K⟦Γ⟧` satisfies `x ∈ nonnegSubring Γ K ∧ x⁻¹ ∈ nonnegSubring Γ K` iff
`x.orderTop = 0`. -/
theorem mem_nonnegSubring_and_inv_mem_iff {x : K⟦Γ⟧} (hx : x ≠ 0) :
    x ∈ nonnegSubring Γ K ∧ x⁻¹ ∈ nonnegSubring Γ K ↔ x.orderTop = 0 := by
  rw [mem_nonnegSubring_and_inv_mem_iff_eq_zero_or_orderTop_eq_zero]; simp [hx]

/-- `nonnegSubring Γ K` is a valuation ring. -/
instance instValuationRingNonnegSubring : ValuationRing (nonnegSubring Γ K) where
  cond' a b := by
    by_cases hb : (b : K⟦Γ⟧) = 0
    · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
    by_cases ha : (a : K⟦Γ⟧) = 0
    · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
    rcases mem_nonnegSubring_or_inv_mem ((a : K⟦Γ⟧) / (b : K⟦Γ⟧)) with hab | hba
    · exact ⟨⟨(a : K⟦Γ⟧) / (b : K⟦Γ⟧), hab⟩, Or.inr (Subtype.ext (mul_div_cancel₀ (a : K⟦Γ⟧) hb))⟩
    · rw [inv_div] at hba
      exact ⟨⟨(b : K⟦Γ⟧) / (a : K⟦Γ⟧), hba⟩, Or.inl (Subtype.ext (mul_div_cancel₀ (b : K⟦Γ⟧) ha))⟩

/-- The Hahn series field `K⟦Γ⟧` is the fraction field of `nonnegSubring Γ K`. -/
instance instIsFractionRingNonnegSubring : IsFractionRing (nonnegSubring Γ K) K⟦Γ⟧ where
  map_units := fun ⟨y, hy⟩ ↦
    (Units.mk0 (y : K⟦Γ⟧) fun h0 ↦ nonZeroDivisors.ne_zero hy (Subtype.ext h0)).isUnit
  surj z := by
    by_cases hz : z = 0
    · exact ⟨(0, 1), by simp [hz]⟩
    rcases mem_nonnegSubring_or_inv_mem z with hmem | hinv
    · exact ⟨(⟨z, hmem⟩, 1), mul_one z⟩
    · exact ⟨(1, ⟨⟨z⁻¹, hinv⟩, mem_nonZeroDivisors_iff_ne_zero.mpr fun hc ↦
        inv_ne_zero hz (congr_arg Subtype.val hc)⟩), mul_inv_cancel₀ hz⟩
  exists_of_eq hab := ⟨1, by simpa using Subtype.ext hab⟩

/-- The canonical unit part of `x : K⟦Γ⟧` in `(nonnegSubring Γ K)ˣ`, equal to
`single (-x.order) 1 * x` when `x ≠ 0` (with inverse `single x.order 1 * x⁻¹`) and `1` at `0`. -/
noncomputable def unitPart (x : K⟦Γ⟧) : (nonnegSubring Γ K)ˣ :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 1) fun hx ↦
    { val := ⟨single (-x.order) 1 * x, by
        rw [mem_nonnegSubring_iff, orderTop_mul, orderTop_single one_ne_zero,
          ← order_eq_orderTop_of_ne_zero hx, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]⟩
      inv := ⟨single x.order 1 * x⁻¹, by
        rw [mem_nonnegSubring_iff, orderTop_mul, orderTop_single one_ne_zero,
          order_eq_orderTop_of_ne_zero hx, ← orderTop_mul, mul_inv_cancel₀ hx, orderTop_one]⟩
      val_inv := Subtype.ext <| by
        calc (single (-x.order) (1 : K) * x) * (single x.order 1 * x⁻¹)
            = (single (-x.order) (1 : K) * single x.order 1) * (x * x⁻¹) := by ring
          _ = 1 := by
            rw [single_mul_single, neg_add_cancel, mul_one, single_zero_one, mul_inv_cancel₀ hx,
              mul_one]
      inv_val := Subtype.ext <| by
        calc (single x.order (1 : K) * x⁻¹) * (single (-x.order) 1 * x)
            = (single x.order (1 : K) * single (-x.order) 1) * (x⁻¹ * x) := by ring
          _ = 1 := by
            rw [single_mul_single, add_neg_cancel, mul_one, single_zero_one, inv_mul_cancel₀ hx,
              mul_one] }

/-- Definitional unfolding of the underlying Hahn series of `unitPart x`. -/
theorem unitPart_def (x : K⟦Γ⟧) :
    ((unitPart x : nonnegSubring Γ K) : K⟦Γ⟧) =
      @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 1)
        (fun _ ↦ single (-x.order) 1 * x) := by
  dsimp only [unitPart]
  split_ifs <;> rfl

/-- The unit part of `0 : K⟦Γ⟧` is `1`. -/
@[simp] theorem unitPart_zero : unitPart (0 : K⟦Γ⟧) = 1 := by classical simp [unitPart]

/-- For `x ≠ 0`, the underlying Hahn series of `unitPart x` is `single (-x.order) 1 * x`. -/
@[simp] theorem coe_unitPart_of_ne_zero {x : K⟦Γ⟧} (hx : x ≠ 0) :
    ((unitPart x : nonnegSubring Γ K) : K⟦Γ⟧) = single (-x.order) 1 * x := by
  classical simp [unitPart, hx]

/-- For `x ≠ 0`, the underlying Hahn series of `(unitPart x)⁻¹` is `single x.order 1 * x⁻¹`. -/
@[simp] theorem coe_unitPart_inv_of_ne_zero {x : K⟦Γ⟧} (hx : x ≠ 0) :
    ((((unitPart x)⁻¹ : (nonnegSubring Γ K)ˣ) : nonnegSubring Γ K) : K⟦Γ⟧) =
      single x.order 1 * x⁻¹ := by
  classical simp [unitPart, hx]

/-- For every `x : K⟦Γ⟧`, `unitPart x` has order `0`. -/
theorem orderTop_unitPart (x : K⟦Γ⟧) :
    ((unitPart x : nonnegSubring Γ K) : K⟦Γ⟧).orderTop = 0 :=
  (isUnit_nonnegSubring_iff_orderTop_eq_zero.mp (unitPart x).isUnit).1

/-- For `x ≠ 0`, the constant coefficient of `unitPart x` equals `x.leadingCoeff`. -/
theorem coeff_zero_unitPart {x : K⟦Γ⟧} (hx : x ≠ 0) :
    ((unitPart x : nonnegSubring Γ K) : K⟦Γ⟧).coeff 0 = x.leadingCoeff := by
  rw [← leadingCoeff_eq_coeff_zero_of_orderTop_eq_zero (orderTop_unitPart x),
    coe_unitPart_of_ne_zero hx, leadingCoeff_mul, leadingCoeff_of_single, one_mul]

/-- Evaluation of `constantCoeffRingHom Γ K` on `unitPart x` for `x ≠ 0`. -/
theorem constantCoeffRingHom_unitPart {x : K⟦Γ⟧} (hx : x ≠ 0) :
    constantCoeffRingHom Γ K (unitPart x) = x.leadingCoeff := coeff_zero_unitPart hx

/-- Every nonzero Hahn series `x : K⟦Γ⟧` factors as `single x.order 1 * unitPart x`. -/
theorem single_order_mul_unitPart {x : K⟦Γ⟧} (hx : x ≠ 0) :
    single x.order 1 * ((unitPart x : nonnegSubring Γ K) : K⟦Γ⟧) = x := by
  rw [coe_unitPart_of_ne_zero hx, ← mul_assoc, single_mul_single, add_neg_cancel, mul_one,
    single_zero_one, one_mul]

/-- Uniqueness of the monomial-unit factorization: if `x ≠ 0` and
`single g 1 * u = x` with `u : (nonnegSubring Γ K)ˣ`, then `g = x.order` and `u = unitPart x`. -/
theorem eq_order_and_eq_unitPart_of_mul_eq {x : K⟦Γ⟧} (hx : x ≠ 0) {g : Γ}
    {u : (nonnegSubring Γ K)ˣ} (h : single g 1 * ((u : nonnegSubring Γ K) : K⟦Γ⟧) = x) :
    g = x.order ∧ u = unitPart x := by
  have hu_ord : ((u : nonnegSubring Γ K) : K⟦Γ⟧).orderTop = 0 :=
    (isUnit_nonnegSubring_iff_orderTop_eq_zero.mp u.isUnit).1
  have hg : g = x.order := WithTop.coe_injective <| by
    calc (g : WithTop Γ)
        = (single g (1 : K)).orderTop + ((u : nonnegSubring Γ K) : K⟦Γ⟧).orderTop := by
          rw [orderTop_single one_ne_zero, hu_ord, add_zero]
      _ = x.orderTop := by rw [← orderTop_mul, h]
      _ = (x.order : WithTop Γ) := (order_eq_orderTop_of_ne_zero hx).symm
  subst hg
  refine ⟨rfl, Units.ext (Subtype.ext ?_)⟩
  rw [coe_unitPart_of_ne_zero hx]
  nth_rw 2 [← h]
  rw [← mul_assoc, single_mul_single, neg_add_cancel, mul_one, single_zero_one, one_mul]

/-- Principal-unit decomposition: every nonzero Hahn series `x : K⟦Γ⟧` writes as
`single x.order x.leadingCoeff * (1 + δ)` for a unique `δ ∈ posOrderIdeal Γ K`. -/
theorem existsUnique_mem_posOrderIdeal_principal_decomp {x : K⟦Γ⟧} (hx : x ≠ 0) :
    ∃! δ : nonnegSubring Γ K,
      δ ∈ posOrderIdeal Γ K ∧ x = single x.order x.leadingCoeff * (1 + (δ : K⟦Γ⟧)) := by
  have hlc : x.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hx
  let δ₀ : nonnegSubring Γ K := nonnegC Γ K x.leadingCoeff⁻¹ * (unitPart x : nonnegSubring Γ K) - 1
  have hδ₀_mem : δ₀ ∈ posOrderIdeal Γ K := by
    rw [mem_posOrderIdeal_iff]
    change constantCoeffRingHom Γ K
      (nonnegC Γ K x.leadingCoeff⁻¹ * (unitPart x : nonnegSubring Γ K) - 1) = 0
    rw [map_sub, map_mul, map_one, constantCoeffRingHom_nonnegC, constantCoeffRingHom_unitPart hx,
      inv_mul_cancel₀ hlc, sub_self]
  have hδ₀_eq : x = single x.order x.leadingCoeff * (1 + (δ₀ : K⟦Γ⟧)) := by
    have h1 : 1 + (δ₀ : K⟦Γ⟧) = single (-x.order) x.leadingCoeff⁻¹ * x := by
      calc 1 + (δ₀ : K⟦Γ⟧)
          = C x.leadingCoeff⁻¹ * ((unitPart x : nonnegSubring Γ K) : K⟦Γ⟧) :=
            add_sub_cancel 1 (C x.leadingCoeff⁻¹ * ((unitPart x : nonnegSubring Γ K) : K⟦Γ⟧))
        _ = single (-x.order) x.leadingCoeff⁻¹ * x := by
            rw [coe_unitPart_of_ne_zero hx, C_apply, ← mul_assoc, single_mul_single, zero_add,
              mul_one]
    rw [h1, ← mul_assoc, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hlc, single_zero_one,
      one_mul]
  refine ⟨δ₀, ⟨hδ₀_mem, hδ₀_eq⟩, ?_⟩
  rintro δ ⟨-, hδ_eq⟩
  apply Subtype.ext
  exact add_left_cancel (mul_left_cancel₀ (single_ne_zero hlc) (hδ_eq.symm.trans hδ₀_eq))

/-- The multiplicative Hahn valuation `HahnSeries.valuation Γ K : Valuation K⟦Γ⟧ Γᵐ⁰` is
surjective. -/
theorem valuation_surjective : Function.Surjective (HahnSeries.valuation Γ K) := by
  intro γ
  induction γ using WithZero.recZeroCoe with
  | zero => exact ⟨0, map_zero _⟩
  | coe g =>
    exact ⟨single (-Multiplicative.toAdd g) 1, by
      rw [HahnSeries.valuation_single _ one_ne_zero, neg_neg]; rfl⟩

/-- `nonnegSubring Γ K = ⊤` if and only if the value group `Γ` is trivial (`Subsingleton Γ`). -/
theorem nonnegSubring_eq_top_iff : nonnegSubring Γ K = ⊤ ↔ Subsingleton Γ := by
  refine ⟨fun htop ↦ ⟨fun a b ↦ ?_⟩, fun hΓ ↦ ?_⟩
  · have h0 : ∀ g : Γ, g = 0 := fun g ↦
      le_antisymm
        (neg_nonneg.mp ((single_mem_nonnegSubring_iff one_ne_zero).mp
          (htop.symm ▸ Subring.mem_top (single (-g) (1 : K)))))
        ((single_mem_nonnegSubring_iff one_ne_zero).mp
          (htop.symm ▸ Subring.mem_top (single g (1 : K))))
    rw [h0 a, h0 b]
  · ext x
    simp only [Subring.mem_top, iff_true, mem_nonnegSubring_iff_support]
    intro g _; rw [Subsingleton.elim 0 g]

/-- `nonnegSubring Γ K` is a field if and only if the value group `Γ` is trivial
(`Subsingleton Γ`). -/
theorem isField_nonnegSubring_iff : IsField (nonnegSubring Γ K) ↔ Subsingleton Γ := by
  refine ⟨fun hf ↦ ⟨fun a b ↦ ?_⟩, fun hΓ ↦ ?_⟩
  · have h0 : ∀ g : Γ, g = 0 := fun g ↦ by
      by_contra hg
      have habs : 0 < |g| := abs_pos.mpr hg
      let t : nonnegSubring Γ K := ⟨single |g| 1, single_mem_nonnegSubring habs.le 1⟩
      have ht_ne : t ≠ 0 := fun ht0 ↦ single_ne_zero one_ne_zero (congr_arg Subtype.val ht0)
      obtain ⟨u, htu⟩ := hf.mul_inv_cancel ht_ne
      have hc0 : IsUnit ((t : K⟦Γ⟧).coeff 0) :=
        isUnit_nonnegSubring_iff.mp (isUnit_iff_exists_inv.mpr ⟨u, htu⟩)
      rw [show (t : K⟦Γ⟧).coeff 0 = 0 from coeff_single_of_ne habs.ne] at hc0
      exact not_isUnit_zero hc0
    rw [h0 a, h0 b]
  · exact MulEquiv.isField (Field.toIsField K⟦Γ⟧)
      (((RingEquiv.subringCongr (nonnegSubring_eq_top_iff.mpr hΓ)).trans
        Subring.topEquiv).toMulEquiv)

end ValuationSubringField


section Witnesses

/-- Over `Γ = ℤ` and `K = ℚ`, `nonnegSubring ℤ ℚ` is strictly contained in `ℚ⟦ℤ⟧`. -/
theorem nonnegSubring_int_rat_lt_top : nonnegSubring ℤ ℚ < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem : single (-1 : ℤ) (1 : ℚ) ∈ nonnegSubring ℤ ℚ := htop ▸ Subring.mem_top _
    rw [single_mem_nonnegSubring_iff one_ne_zero] at hmem
    omega

/-- Over `Γ = ℤ` and `K = ℚ`, the strictly-positive-order ideal `posOrderIdeal ℤ ℚ` is nonzero. -/
theorem posOrderIdeal_int_rat_ne_bot : posOrderIdeal ℤ ℚ ≠ ⊥ := fun hbot ↦ by
  have ht_mem : (⟨single (1 : ℤ) (1 : ℚ), single_mem_nonnegSubring (by decide) 1⟩ :
      nonnegSubring ℤ ℚ) ∈ posOrderIdeal ℤ ℚ := single_mem_posOrderIdeal (by decide) 1
  rw [hbot, Ideal.mem_bot] at ht_mem
  exact single_ne_zero one_ne_zero (congr_arg Subtype.val ht_mem)

/-- Over `Γ = ℤ` and `K = ℚ`, `nonnegSubring ℤ ℚ` is a local ring. -/
theorem isLocalRing_nonnegSubring_int_rat : IsLocalRing (nonnegSubring ℤ ℚ) := inferInstance

/-- Over `Γ = ℤ` and `K = ℚ`, `nonnegSubring ℤ ℚ` is not a field. -/
theorem not_isField_nonnegSubring_int_rat : ¬ IsField (nonnegSubring ℤ ℚ) := by
  rw [isField_nonnegSubring_iff]; exact not_subsingleton ℤ

/-- Over `Γ = ℤ` and `R = ℤ`, `nonnegSubring ℤ ℤ` is not a local ring because `ℤ` is not local. -/
theorem not_isLocalRing_nonnegSubring_int_int : ¬ IsLocalRing (nonnegSubring ℤ ℤ) := by
  rw [isLocalRing_nonnegSubring_iff]
  intro hloc
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := (-2 : ℤ)) (b := (3 : ℤ)) (by decide) with
    h2 | h3 <;> rw [Int.isUnit_iff] at * <;> omega

end Witnesses

end HahnSeries
