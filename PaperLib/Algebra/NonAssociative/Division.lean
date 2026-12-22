module

public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

/-!
# Nonassociative Division Rings, Unital Nuclei, Inner Automorphisms, and Albert Isotopy

Foundational theory of unital nuclei and centers, inner automorphisms, left/right/two-sided
nonassociative division rings and algebras, and Albert isotopy over arbitrary nonassociative rings
and algebras, building directly on `NonAssocRing.leftNucleus`, `NonAssocRing.middleNucleus`,
`NonAssocRing.rightNucleus`, `NonAssocRing.nucleus`, `NonAssocRing.assocCenter` from
`PaperLib.Algebra.NonAssociative.Alternative` and `NonAssocRing.commCenter` from
`PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic`.

## Main declarations

- `NonUnitalAlgEquiv.instGroup`, `NonUnitalAlgEquiv.toLinearEquiv`: automorphism group structure
  on `A ≃ₙₐ[R] A` and underlying `R`-linear equivalence.
- `NonAssocRing.instRingLeftNucleus`, `NonAssocRing.instRingMiddleNucleus`,
  `NonAssocRing.instRingRightNucleus`, `NonAssocRing.instRingNucleus`,
  `NonAssocRing.instCommRingAssocCenter` (and `*Subalgebra` `Ring`/`CommRing`/`Algebra R`
  counterparts): unital associative (resp. commutative) ring and algebra structures on nuclei and
  the commutative-associative center, definitionally compatible with `NonUnitalRing` from
  `Alternative.lean`.
- `NonAssocRing.leftNucleusCongr`, `NonAssocRing.middleNucleusCongr`,
  `NonAssocRing.rightNucleusCongr`, `NonAssocRing.nucleusCongr`, `NonAssocRing.assocCenterCongr`,
  `NonAssocRing.commCenterCongr`: equivalence invariance of nuclei and centers under `RingEquiv`
  and `NonUnitalAlgEquiv`.
- `NonAssocRing.IsLeftInverse`, `NonAssocRing.IsRightInverse`, `NonAssocRing.IsTwoSidedInverse`,
  `NonAssocRing.inv_mem_nucleus`, `NonAssocRing.inv_mem_assocCenter`: one- and two-sided inverses
  in unital nonassociative rings, and closure of the nucleus and center under two-sided inverses
  with uniqueness of left and right inverses.
- `NonAssocRing.IsInnerAut`, `NonAssocRing.IsInnerAlgAut`, `NonAssocRing.IsInnerAut.conj`,
  `NonAssocRing.IsInnerAlgAut.conj`, `NonAssocRing.nucleusConjAut`,
  `NonAssocRing.nucleusInnerAutSubgroup`: inner automorphisms of unital nonassociative rings and
  algebras, closure under conjugation, and the normal subgroup of nuclear conjugations.
- `NonAssocRing.IsLeftDivisionRing`, `NonAssocRing.IsRightDivisionRing`,
  `NonAssocRing.IsDivisionRing`, `NonAssocRing.isDivisionRing_tfae`,
  `NonAssocRing.isDivisionRing_iff_noZeroDivisors`,
  `NonAssocRing.isDivisionRing_of_nonUnitalRing_right`,
  `NonAssocRing.isUnit_of_ne_zero_of_isRightDivisionRing`,
  `NonAssocRing.instIsDivisionRingOfDivisionRing`: one- and two-sided nonassociative division
  rings, equivalence invariance, `MulOpposite` duality, Schafer's finite-dimensional equivalence
  with absence of zero divisors, Bruck's lemma for associative one-sided division rings, and the
  bridge from Mathlib's `DivisionRing`.
- `NonAssocRing.Isotopy`, `NonAssocRing.AreIsotopic`, `NonUnitalAlgEquiv.toIsotopy`,
  `NonAssocRing.Isotopy.isDivisionRing_iff`: Albert isotopy as an equivalence relation on
  nonassociative algebras preserving one- and two-sided division algebras and absence of zero
  divisors.
- Concrete `[Nontrivial]` positive and negative witnesses on `ℚ`, `ℤ`, `Polynomial ℚ`, `ℍ[ℚ]`, and
  `ℚ × ℚ` demonstrating non-vacuity, non-tautology, and sharpness of finite-dimensionality in
  Schafer's theorem.
-/

@[expose] public section

open scoped Quaternion NonUnitalAlgEquiv

/-! ### Automorphism group and linear equivalence for `NonUnitalAlgEquiv` -/

namespace NonUnitalAlgEquiv

section AutGroup

variable {R A : Type*} [Add A] [Mul A] [SMul R A]

/-- Group structure on non-unital `R`-algebra automorphisms `A ≃ₙₐ[R] A`, with multiplication given
by composition `(f * g) x = f (g x)` matching `RingAut`. -/
instance instGroup : Group (A ≃ₙₐ[R] A) where
  mul g h := h.trans g
  one := NonUnitalAlgEquiv.refl R A
  inv := NonUnitalAlgEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := NonUnitalAlgEquiv.ext fun x ↦ f.symm_apply_apply x

@[simp, grind =] theorem one_apply_eq (x : A) : (1 : A ≃ₙₐ[R] A) x = x := rfl

@[simp] theorem coe_one_eq : ⇑(1 : A ≃ₙₐ[R] A) = id := rfl

@[simp, grind =] theorem mul_apply_eq (f g : A ≃ₙₐ[R] A) (x : A) : (f * g) x = f (g x) := rfl

@[simp, grind =] theorem inv_apply_eq (f : A ≃ₙₐ[R] A) (x : A) : f⁻¹ x = f.symm x := rfl

@[simp, grind =] theorem toRingEquiv_one : (1 : A ≃ₙₐ[R] A).toRingEquiv = (1 : RingAut A) := rfl

@[simp, grind =] theorem toRingEquiv_mul (f g : A ≃ₙₐ[R] A) :
    (f * g).toRingEquiv = f.toRingEquiv * g.toRingEquiv := rfl

@[simp, grind =] theorem toRingEquiv_inv (f : A ≃ₙₐ[R] A) : f⁻¹.toRingEquiv = (f.toRingEquiv)⁻¹ :=
  rfl

end AutGroup

section ToLinearEquiv

variable {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B] [Mul A] [Mul B]
  [Module R A] [Module R B]

/-- Underlying `R`-linear equivalence of a non-unital `R`-algebra equivalence. -/
def toLinearEquiv (e : A ≃ₙₐ[R] B) : A ≃ₗ[R] B where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := map_add e
  map_smul' := map_smul e

@[simp, grind =] theorem toLinearEquiv_apply (e : A ≃ₙₐ[R] B) (x : A) : e.toLinearEquiv x = e x :=
  rfl

@[simp, grind =] theorem toLinearEquiv_symm_apply (e : A ≃ₙₐ[R] B) (y : B) :
    e.toLinearEquiv.symm y = e.symm y := rfl

end ToLinearEquiv

end NonUnitalAlgEquiv

namespace NonAssocRing

/-! ### 1. Unital nuclei, center, equivalence invariance, and nuclear inverses -/

section UnitalNuclei

variable {A : Type*} [NonAssocRing A]

/-- In a unital nonassociative ring, the left nucleus is a unital associative ring. -/
instance instRingLeftNucleus : Ring (leftNucleus A) where
  __ := (inferInstance : NonUnitalRing (leftNucleus A))
  one := ⟨1, one_mem_leftNucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative ring, the middle nucleus is a unital associative ring. -/
instance instRingMiddleNucleus : Ring (middleNucleus A) where
  __ := (inferInstance : NonUnitalRing (middleNucleus A))
  one := ⟨1, one_mem_middleNucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative ring, the right nucleus is a unital associative ring. -/
instance instRingRightNucleus : Ring (rightNucleus A) where
  __ := (inferInstance : NonUnitalRing (rightNucleus A))
  one := ⟨1, one_mem_rightNucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative ring, the total nucleus is a unital associative ring. -/
instance instRingNucleus : Ring (nucleus A) where
  __ := (inferInstance : NonUnitalRing (nucleus A))
  one := ⟨1, one_mem_nucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative ring, the commutative-associative center is a unital commutative
associative ring. -/
instance instCommRingAssocCenter : CommRing (assocCenter A) where
  __ := (inferInstance : NonUnitalCommRing (assocCenter A))
  one := ⟨1, one_mem_assocCenter⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

@[simp, norm_cast, grind =] theorem coe_one_leftNucleus : ((1 : leftNucleus A) : A) = 1 := rfl

@[simp, norm_cast, grind =] theorem coe_one_middleNucleus : ((1 : middleNucleus A) : A) = 1 := rfl

@[simp, norm_cast, grind =] theorem coe_one_rightNucleus : ((1 : rightNucleus A) : A) = 1 := rfl

@[simp, norm_cast, grind =] theorem coe_one_nucleus : ((1 : nucleus A) : A) = 1 := rfl

@[simp, norm_cast, grind =] theorem coe_one_assocCenter : ((1 : assocCenter A) : A) = 1 := rfl

end UnitalNuclei

section UnitalNucleiSubalgebra

variable {R A : Type*} [CommRing R] [NonAssocRing A] [Module R A]

/-- In a unital nonassociative `R`-algebra, `leftNucleusSubalgebra R A` is a unital associative
ring. -/
instance instRingLeftNucleusSubalgebra [IsScalarTower R A A] :
    Ring (leftNucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalRing (leftNucleusSubalgebra R A))
  one := ⟨1, mem_leftNucleusSubalgebra_iff.mpr one_mem_leftNucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative `R`-algebra, `middleNucleusSubalgebra R A` is a unital associative
ring. -/
instance instRingMiddleNucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    Ring (middleNucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalRing (middleNucleusSubalgebra R A))
  one := ⟨1, mem_middleNucleusSubalgebra_iff.mpr one_mem_middleNucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative `R`-algebra, `rightNucleusSubalgebra R A` is a unital associative
ring. -/
instance instRingRightNucleusSubalgebra [SMulCommClass R A A] :
    Ring (rightNucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalRing (rightNucleusSubalgebra R A))
  one := ⟨1, mem_rightNucleusSubalgebra_iff.mpr one_mem_rightNucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative `R`-algebra, `nucleusSubalgebra R A` is a unital associative
ring. -/
instance instRingNucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    Ring (nucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalRing (nucleusSubalgebra R A))
  one := ⟨1, mem_nucleusSubalgebra_iff.mpr one_mem_nucleus⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

/-- In a unital nonassociative `R`-algebra, `assocCenterSubalgebra R A` is a unital commutative
associative ring. -/
instance instCommRingAssocCenterSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    CommRing (assocCenterSubalgebra R A) where
  __ := (inferInstance : NonUnitalCommRing (assocCenterSubalgebra R A))
  one := ⟨1, mem_assocCenterSubalgebra_iff.mpr one_mem_assocCenter⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)

@[simp, norm_cast]
theorem coe_one_leftNucleusSubalgebra [IsScalarTower R A A] :
    ((1 : leftNucleusSubalgebra R A) : A) = 1 := rfl

@[simp, norm_cast]
theorem coe_one_middleNucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    ((1 : middleNucleusSubalgebra R A) : A) = 1 := rfl

@[simp, norm_cast]
theorem coe_one_rightNucleusSubalgebra [SMulCommClass R A A] :
    ((1 : rightNucleusSubalgebra R A) : A) = 1 := rfl

@[simp, norm_cast]
theorem coe_one_nucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    ((1 : nucleusSubalgebra R A) : A) = 1 := rfl

@[simp, norm_cast]
theorem coe_one_assocCenterSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    ((1 : assocCenterSubalgebra R A) : A) = 1 := rfl

section AlgebraInstances

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- Unital associative `R`-algebra structure on `leftNucleusSubalgebra R A`. -/
instance instAlgebraLeftNucleusSubalgebra : Algebra R (leftNucleusSubalgebra R A) :=
  Algebra.ofModule (fun r x y ↦ Subtype.ext (smul_mul_assoc r x.val y.val))
    (fun r x y ↦ Subtype.ext (mul_smul_comm r x.val y.val))

/-- Unital associative `R`-algebra structure on `middleNucleusSubalgebra R A`. -/
instance instAlgebraMiddleNucleusSubalgebra : Algebra R (middleNucleusSubalgebra R A) :=
  Algebra.ofModule (fun r x y ↦ Subtype.ext (smul_mul_assoc r x.val y.val))
    (fun r x y ↦ Subtype.ext (mul_smul_comm r x.val y.val))

/-- Unital associative `R`-algebra structure on `rightNucleusSubalgebra R A`. -/
instance instAlgebraRightNucleusSubalgebra : Algebra R (rightNucleusSubalgebra R A) :=
  Algebra.ofModule (fun r x y ↦ Subtype.ext (smul_mul_assoc r x.val y.val))
    (fun r x y ↦ Subtype.ext (mul_smul_comm r x.val y.val))

/-- Unital associative `R`-algebra structure on `nucleusSubalgebra R A`. -/
instance instAlgebraNucleusSubalgebra : Algebra R (nucleusSubalgebra R A) :=
  Algebra.ofModule (fun r x y ↦ Subtype.ext (smul_mul_assoc r x.val y.val))
    (fun r x y ↦ Subtype.ext (mul_smul_comm r x.val y.val))

/-- Unital commutative associative `R`-algebra structure on `assocCenterSubalgebra R A`. -/
instance instAlgebraAssocCenterSubalgebra : Algebra R (assocCenterSubalgebra R A) :=
  Algebra.ofModule (fun r x y ↦ Subtype.ext (smul_mul_assoc r x.val y.val))
    (fun r x y ↦ Subtype.ext (mul_smul_comm r x.val y.val))

@[simp, grind =]
theorem coe_algebraMap_leftNucleusSubalgebra (r : R) :
    ((algebraMap R (leftNucleusSubalgebra R A) r) : A) = r • (1 : A) := rfl

@[simp, grind =]
theorem coe_algebraMap_middleNucleusSubalgebra (r : R) :
    ((algebraMap R (middleNucleusSubalgebra R A) r) : A) = r • (1 : A) := rfl

@[simp, grind =]
theorem coe_algebraMap_rightNucleusSubalgebra (r : R) :
    ((algebraMap R (rightNucleusSubalgebra R A) r) : A) = r • (1 : A) := rfl

@[simp, grind =]
theorem coe_algebraMap_nucleusSubalgebra (r : R) :
    ((algebraMap R (nucleusSubalgebra R A) r) : A) = r • (1 : A) := rfl

@[simp, grind =]
theorem coe_algebraMap_assocCenterSubalgebra (r : R) :
    ((algebraMap R (assocCenterSubalgebra R A) r) : A) = r • (1 : A) := rfl

end AlgebraInstances

end UnitalNucleiSubalgebra

section EquivInvariance

variable {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]

private lemma map_associator (e : A ≃+* B) (x y z : A) :
    e (associator x y z) = associator (e x) (e y) (e z) := by
  simp only [associator_apply, map_sub, map_mul]

/-- A ring equivalence preserves and reflects membership in `leftNucleus`. -/
@[grind =]
theorem mem_leftNucleus_map_iff (e : A ≃+* B) {a : A} :
    e a ∈ leftNucleus B ↔ a ∈ leftNucleus A := by
  simp only [mem_leftNucleus_iff]
  refine ⟨fun h x y ↦ e.injective ?_, fun h u v ↦ ?_⟩
  · rw [map_associator, map_zero, h (e x) (e y)]
  · obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
    rw [← map_associator, h x y, map_zero]

/-- A ring equivalence preserves and reflects membership in `middleNucleus`. -/
@[grind =]
theorem mem_middleNucleus_map_iff (e : A ≃+* B) {a : A} :
    e a ∈ middleNucleus B ↔ a ∈ middleNucleus A := by
  simp only [mem_middleNucleus_iff]
  refine ⟨fun h x y ↦ e.injective ?_, fun h u v ↦ ?_⟩
  · rw [map_associator, map_zero, h (e x) (e y)]
  · obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
    rw [← map_associator, h x y, map_zero]

/-- A ring equivalence preserves and reflects membership in `rightNucleus`. -/
@[grind =]
theorem mem_rightNucleus_map_iff (e : A ≃+* B) {a : A} :
    e a ∈ rightNucleus B ↔ a ∈ rightNucleus A := by
  simp only [mem_rightNucleus_iff]
  refine ⟨fun h x y ↦ e.injective ?_, fun h u v ↦ ?_⟩
  · rw [map_associator, map_zero, h (e x) (e y)]
  · obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
    rw [← map_associator, h x y, map_zero]

/-- A ring equivalence preserves and reflects membership in `nucleus`. -/
@[grind =]
theorem mem_nucleus_map_iff (e : A ≃+* B) {a : A} : e a ∈ nucleus B ↔ a ∈ nucleus A := by
  simp only [mem_nucleus_iff, mem_leftNucleus_map_iff, mem_middleNucleus_map_iff,
    mem_rightNucleus_map_iff]

/-- A ring equivalence preserves and reflects membership in `assocCenter`. -/
@[grind =]
theorem mem_assocCenter_map_iff (e : A ≃+* B) {c : A} :
    e c ∈ assocCenter B ↔ c ∈ assocCenter A := by
  simp only [mem_assocCenter_iff, mem_nucleus_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ e.injective ?_, fun h y ↦ ?_⟩
  · rw [map_mul, map_mul, h (e x)]
  · obtain ⟨x, rfl⟩ := e.surjective y; rw [← map_mul, ← map_mul, h x]

/-- Ring equivalence on left nuclei induced by a ring equivalence `e : A ≃+* B`. -/
def leftNucleusCongr (e : A ≃+* B) : leftNucleus A ≃+* leftNucleus B where
  toFun a := ⟨e a.val, (mem_leftNucleus_map_iff e).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (mem_leftNucleus_map_iff e.symm).mpr b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  map_mul' a₁ a₂ := Subtype.ext (map_mul e a₁.val a₂.val)
  map_add' a₁ a₂ := Subtype.ext (map_add e a₁.val a₂.val)

/-- Ring equivalence on middle nuclei induced by a ring equivalence `e : A ≃+* B`. -/
def middleNucleusCongr (e : A ≃+* B) : middleNucleus A ≃+* middleNucleus B where
  toFun a := ⟨e a.val, (mem_middleNucleus_map_iff e).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (mem_middleNucleus_map_iff e.symm).mpr b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  map_mul' a₁ a₂ := Subtype.ext (map_mul e a₁.val a₂.val)
  map_add' a₁ a₂ := Subtype.ext (map_add e a₁.val a₂.val)

/-- Ring equivalence on right nuclei induced by a ring equivalence `e : A ≃+* B`. -/
def rightNucleusCongr (e : A ≃+* B) : rightNucleus A ≃+* rightNucleus B where
  toFun a := ⟨e a.val, (mem_rightNucleus_map_iff e).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (mem_rightNucleus_map_iff e.symm).mpr b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  map_mul' a₁ a₂ := Subtype.ext (map_mul e a₁.val a₂.val)
  map_add' a₁ a₂ := Subtype.ext (map_add e a₁.val a₂.val)

/-- Ring equivalence on total nuclei induced by a ring equivalence `e : A ≃+* B`. -/
def nucleusCongr (e : A ≃+* B) : nucleus A ≃+* nucleus B where
  toFun a := ⟨e a.val, (mem_nucleus_map_iff e).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (mem_nucleus_map_iff e.symm).mpr b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  map_mul' a₁ a₂ := Subtype.ext (map_mul e a₁.val a₂.val)
  map_add' a₁ a₂ := Subtype.ext (map_add e a₁.val a₂.val)

/-- Ring equivalence on commutative-associative centers induced by `e : A ≃+* B`. -/
def assocCenterCongr (e : A ≃+* B) : assocCenter A ≃+* assocCenter B where
  toFun c := ⟨e c.val, (mem_assocCenter_map_iff e).mpr c.property⟩
  invFun d := ⟨e.symm d.val, (mem_assocCenter_map_iff e.symm).mpr d.property⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c.val)
  right_inv d := Subtype.ext (e.apply_symm_apply d.val)
  map_mul' c₁ c₂ := Subtype.ext (map_mul e c₁.val c₂.val)
  map_add' c₁ c₂ := Subtype.ext (map_add e c₁.val c₂.val)

@[simp, grind =] theorem coe_leftNucleusCongr_apply (e : A ≃+* B) (a : leftNucleus A) :
    ((leftNucleusCongr e a) : B) = e a := rfl

@[simp, grind =] theorem coe_leftNucleusCongr_symm_apply (e : A ≃+* B) (b : leftNucleus B) :
    (((leftNucleusCongr e).symm b) : A) = e.symm b := rfl

@[simp, grind =] theorem coe_middleNucleusCongr_apply (e : A ≃+* B) (a : middleNucleus A) :
    ((middleNucleusCongr e a) : B) = e a := rfl

@[simp, grind =] theorem coe_middleNucleusCongr_symm_apply (e : A ≃+* B) (b : middleNucleus B) :
    (((middleNucleusCongr e).symm b) : A) = e.symm b := rfl

@[simp, grind =] theorem coe_rightNucleusCongr_apply (e : A ≃+* B) (a : rightNucleus A) :
    ((rightNucleusCongr e a) : B) = e a := rfl

@[simp, grind =] theorem coe_rightNucleusCongr_symm_apply (e : A ≃+* B) (b : rightNucleus B) :
    (((rightNucleusCongr e).symm b) : A) = e.symm b := rfl

@[simp, grind =] theorem coe_nucleusCongr_apply (e : A ≃+* B) (a : nucleus A) :
    ((nucleusCongr e a) : B) = e a := rfl

@[simp, grind =] theorem coe_nucleusCongr_symm_apply (e : A ≃+* B) (b : nucleus B) :
    (((nucleusCongr e).symm b) : A) = e.symm b := rfl

@[simp, grind =] theorem coe_assocCenterCongr_apply (e : A ≃+* B) (c : assocCenter A) :
    ((assocCenterCongr e c) : B) = e c := rfl

@[simp, grind =] theorem coe_assocCenterCongr_symm_apply (e : A ≃+* B) (d : assocCenter B) :
    (((assocCenterCongr e).symm d) : A) = e.symm d := rfl

end EquivInvariance

section CommCenterEquiv

variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [NonUnitalNonAssocSemiring B] [Module R B]
  [SMulCommClass R B B] [IsScalarTower R B B]

/-- A ring equivalence preserves and reflects membership in `commCenter`. -/
@[grind =]
theorem mem_commCenter_map_iff (e : A ≃+* B) {c : A} :
    e c ∈ commCenter R B ↔ c ∈ commCenter R A := by
  simp only [mem_commCenter_iff]
  refine ⟨fun h x ↦ e.injective ?_, fun h y ↦ ?_⟩
  · rw [map_mul, map_mul, h (e x)]
  · obtain ⟨x, rfl⟩ := e.surjective y; rw [← map_mul, ← map_mul, h x]

/-- Linear equivalence on commutative centers induced by a non-unital `R`-algebra equivalence. -/
def commCenterCongr (e : A ≃ₙₐ[R] B) : commCenter R A ≃ₗ[R] commCenter R B where
  toFun c := ⟨e c.val, (mem_commCenter_map_iff (R := R) e.toRingEquiv).mpr c.property⟩
  invFun d := ⟨e.symm d.val, (mem_commCenter_map_iff (R := R) e.symm.toRingEquiv).mpr d.property⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c.val)
  right_inv d := Subtype.ext (e.apply_symm_apply d.val)
  map_add' c₁ c₂ := Subtype.ext (map_add e c₁.val c₂.val)
  map_smul' r c := Subtype.ext (map_smul e r c.val)

@[simp, grind =] theorem coe_commCenterCongr_apply (e : A ≃ₙₐ[R] B) (c : commCenter R A) :
    ((commCenterCongr e c) : B) = e c := rfl

@[simp, grind =] theorem coe_commCenterCongr_symm_apply (e : A ≃ₙₐ[R] B) (d : commCenter R B) :
    (((commCenterCongr e).symm d) : A) = e.symm d := rfl

end CommCenterEquiv

section Inverses

variable {A : Type*}

/-- `b` is a *left inverse* of `a` if `b * a = 1`. -/
def IsLeftInverse [MulOneClass A] (a b : A) : Prop := b * a = 1

/-- `b` is a *right inverse* of `a` if `a * b = 1`. -/
def IsRightInverse [MulOneClass A] (a b : A) : Prop := a * b = 1

/-- `b` is a *two-sided inverse* of `a` if `b * a = 1` and `a * b = 1`. -/
def IsTwoSidedInverse [MulOneClass A] (a b : A) : Prop := b * a = 1 ∧ a * b = 1

@[simp, grind =] theorem isLeftInverse_iff [MulOneClass A] {a b : A} :
    IsLeftInverse a b ↔ b * a = 1 := Iff.rfl

@[simp, grind =] theorem isRightInverse_iff [MulOneClass A] {a b : A} :
    IsRightInverse a b ↔ a * b = 1 := Iff.rfl

@[simp, grind =] theorem isTwoSidedInverse_iff [MulOneClass A] {a b : A} :
    IsTwoSidedInverse a b ↔ b * a = 1 ∧ a * b = 1 := Iff.rfl

/-- Symmetry of the two-sided inverse relation. -/
theorem IsTwoSidedInverse.symm [MulOneClass A] {a b : A} (h : IsTwoSidedInverse a b) :
    IsTwoSidedInverse b a := ⟨h.2, h.1⟩

/-- If `c` lies in the nucleus of a unital nonassociative ring `A` and `d` is a two-sided inverse
of `c`, then `d` also lies in `nucleus A`, and `d` is the unique left inverse and unique right
inverse of `c` in `A`. -/
theorem inv_mem_nucleus [NonAssocRing A] {c d : A} (hc : c ∈ nucleus A)
    (hcd : IsTwoSidedInverse c d) :
    d ∈ nucleus A ∧ (∀ b : A, IsLeftInverse c b → b = d) ∧
      (∀ b : A, IsRightInverse c b → b = d) := by
  obtain ⟨hdc, hcd'⟩ := hcd
  rw [mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc, mem_middleNucleus_iff_mul_assoc,
    mem_rightNucleus_iff_mul_assoc] at hc
  obtain ⟨hl, hm, hr⟩ := hc
  have hd_left : d ∈ leftNucleus A := mem_leftNucleus_iff_mul_assoc.mpr fun x y ↦ by
    have h1 : c * (d * x * y) = x * y := by rw [← hl (d * x) y, ← hl d x, hcd', one_mul]
    calc
      d * x * y = 1 * (d * x * y) := (one_mul _).symm
      _ = d * c * (d * x * y) := by rw [hdc]
      _ = d * (c * (d * x * y)) := hm d (d * x * y)
      _ = d * (x * y) := by rw [h1]
  have hd_right : d ∈ rightNucleus A := mem_rightNucleus_iff_mul_assoc.mpr fun x y ↦ by
    have h1 : x * (y * d) * c = x * y := by rw [hr x (y * d), hr y d, hdc, mul_one]
    calc
      x * y * d = x * (y * d) * c * d := by rw [h1]
      _ = x * (y * d) * (c * d) := hm (x * (y * d)) d
      _ = x * (y * d) := by rw [hcd', mul_one]
  have hd_mid : d ∈ middleNucleus A := mem_middleNucleus_iff_mul_assoc.mpr fun x y ↦ by
    have hx : x * d * c = x := by rw [hr x d, hdc, mul_one]
    have hy : c * (d * y) = y := by rw [← hl d y, hcd', one_mul]
    calc
      x * d * y = x * d * (c * (d * y)) := by rw [hy]
      _ = x * d * c * (d * y) := (hm (x * d) (d * y)).symm
      _ = x * (d * y) := by rw [hx]
  have huniq_left : ∀ b : A, IsLeftInverse c b → b = d := fun b hb ↦ by
    calc b = b * (c * d) := by rw [hcd', mul_one]
      _ = b * c * d := (hm b d).symm
      _ = d := by rw [hb, one_mul]
  have huniq_right : ∀ b : A, IsRightInverse c b → b = d := fun b hb ↦ by
    calc b = d * c * b := by rw [hdc, one_mul]
      _ = d * (c * b) := hm d b
      _ = d := by rw [hb, mul_one]
  exact ⟨mem_nucleus_iff.mpr ⟨hd_left, hd_mid, hd_right⟩, huniq_left, huniq_right⟩

/-- If `c` lies in the commutative-associative center of a unital nonassociative ring `A` and `d`
is a two-sided inverse of `c`, then `d` also lies in `assocCenter A`. -/
theorem inv_mem_assocCenter [NonAssocRing A] {c d : A} (hc : c ∈ assocCenter A)
    (hcd : IsTwoSidedInverse c d) : d ∈ assocCenter A := by
  obtain ⟨hc_nuc, hc_comm⟩ := mem_assocCenter_iff.mp hc
  have hd_nuc : d ∈ nucleus A := (inv_mem_nucleus hc_nuc hcd).1
  refine mem_assocCenter_iff.mpr ⟨hd_nuc, fun x ↦ ?_⟩
  have hdl := mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hd_nuc).1
  have hcl := mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hc_nuc).1
  have hcm := mem_middleNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hc_nuc).2.1
  calc
    d * x = d * (x * (c * d)) := by rw [hcd.2, mul_one]
    _ = d * (x * c * d) := by rw [hcm x d]
    _ = d * (c * x * d) := by rw [hc_comm x]
    _ = d * (c * (x * d)) := by rw [hcl x d]
    _ = d * c * (x * d) := (hdl c (x * d)).symm
    _ = x * d := by rw [hcd.1, one_mul]

end Inverses

/-! ### 2. Inner automorphisms of unital nonassociative algebras -/

section InnerAut

/-- A ring automorphism `f : A ≃+* A` of a unital nonassociative semiring is *inner* if there exist
`c, c_l : A` with `c ≠ 0`, `c_l * c = 1`, and `f x = (c_l * x) * c` for all `x : A`. -/
def IsInnerAut {A : Type*} [NonAssocSemiring A] (f : A ≃+* A) : Prop :=
  ∃ c c_l : A, c ≠ 0 ∧ c_l * c = 1 ∧ ∀ x : A, f x = (c_l * x) * c

/-- A non-unital `R`-algebra automorphism `f : A ≃ₙₐ[R] A` of a unital nonassociative `R`-algebra
is *inner* if there exist `c, c_l : A` with `c ≠ 0`, `c_l * c = 1`, and `f x = (c_l * x) * c` for
all `x : A`. -/
def IsInnerAlgAut {R A : Type*} [NonAssocSemiring A] [SMul R A] (f : A ≃ₙₐ[R] A) : Prop :=
  ∃ c c_l : A, c ≠ 0 ∧ c_l * c = 1 ∧ ∀ x : A, f x = (c_l * x) * c

@[simp, grind =] theorem isInnerAut_iff {A : Type*} [NonAssocSemiring A] {f : A ≃+* A} :
    IsInnerAut f ↔ ∃ c c_l : A, c ≠ 0 ∧ c_l * c = 1 ∧ ∀ x : A, f x = (c_l * x) * c := Iff.rfl

@[simp, grind =] theorem isInnerAlgAut_iff {R A : Type*} [NonAssocSemiring A] [SMul R A]
    {f : A ≃ₙₐ[R] A} :
    IsInnerAlgAut f ↔ ∃ c c_l : A, c ≠ 0 ∧ c_l * c = 1 ∧ ∀ x : A, f x = (c_l * x) * c := Iff.rfl

/-- An `R`-algebra automorphism is inner if and only if its underlying ring automorphism is
inner. -/
theorem isInnerAlgAut_iff_toRingEquiv {R A : Type*} [NonAssocSemiring A] [SMul R A]
    {f : A ≃ₙₐ[R] A} : IsInnerAlgAut f ↔ IsInnerAut f.toRingEquiv := Iff.rfl

/-- The identity ring automorphism of a nontrivial unital nonassociative semiring is inner. -/
theorem IsInnerAut.refl {A : Type*} [NonAssocSemiring A] [Nontrivial A] :
    IsInnerAut (RingEquiv.refl A) :=
  ⟨1, 1, one_ne_zero, one_mul 1, fun x ↦ by simp⟩

/-- The identity `R`-algebra automorphism of a nontrivial unital nonassociative algebra is inner. -/
theorem IsInnerAlgAut.refl {R A : Type*} [NonAssocSemiring A] [SMul R A] [Nontrivial A] :
    IsInnerAlgAut (NonUnitalAlgEquiv.refl R A) :=
  ⟨1, 1, one_ne_zero, one_mul 1, fun x ↦ by simp⟩

/-- Conjugating an inner ring automorphism by an arbitrary ring automorphism yields an inner
ring automorphism. -/
theorem IsInnerAut.conj {A : Type*} [NonAssocSemiring A] {f : RingAut A} (hf : IsInnerAut f)
    (g : RingAut A) : IsInnerAut (g * f * g⁻¹) := by
  obtain ⟨c, c_l, hc, hclc, hfx⟩ := hf
  refine ⟨g c, g c_l, fun hgc ↦ hc (g.injective (hgc.trans (map_zero g).symm)), ?_, fun x ↦ ?_⟩
  · rw [← map_mul, hclc, map_one]
  · simp only [RingAut.mul_apply, RingAut.inv_apply, hfx, map_mul, RingEquiv.apply_symm_apply]

/-- Conjugating an inner `R`-algebra automorphism by an arbitrary `R`-algebra automorphism yields
an inner `R`-algebra automorphism. -/
theorem IsInnerAlgAut.conj {R A : Type*} [NonAssocSemiring A] [SMul R A] {f : A ≃ₙₐ[R] A}
    (hf : IsInnerAlgAut f) (g : A ≃ₙₐ[R] A) : IsInnerAlgAut (g * f * g⁻¹) :=
  (isInnerAlgAut_iff_toRingEquiv.mp hf).conj g.toRingEquiv

end InnerAut

section NucleusConjAut

variable (R : Type*) {A : Type*} [CommRing R] [NonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Nuclear conjugation by `u` and `u⁻¹` cancel each other. -/
theorem nucleusConj_mul_cancel (u : (nucleus A)ˣ) (x : A) :
    ((u : nucleus A) : A) * ((((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) * x * ((u : nucleus A) : A)) *
      (((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) = x := by
  have hu := mem_nucleus_iff.mp (u : nucleus A).property
  have hiu := mem_nucleus_iff.mp (u⁻¹ : (nucleus A)ˣ).val.property
  have hmul : ((u : nucleus A) : A) * (((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) = 1 :=
    congrArg Subtype.val u.mul_inv
  have hl := mem_leftNucleus_iff_mul_assoc.mp hu.1
  have hri := mem_rightNucleus_iff_mul_assoc.mp hiu.2.2
  let a : A := (u : nucleus A)
  let b : A := ((u⁻¹ : (nucleus A)ˣ) : nucleus A)
  change a * (b * x * a) * b = x
  calc
    a * (b * x * a) * b = a * (b * x) * a * b := by rw [← hl (b * x) a]
    _ = a * (b * x) * (a * b) := hri (a * (b * x)) a
    _ = a * b * x * 1 := by rw [← hl b x, hmul]
    _ = x := by rw [hmul, one_mul, mul_one]

/-- Conjugation by a unit `u : (nucleus A)ˣ` of the nucleus, defined by
`x ↦ (↑u⁻¹ * x) * ↑u`, as a non-unital `R`-algebra automorphism of `A`. -/
def nucleusConjAut (u : (nucleus A)ˣ) : A ≃ₙₐ[R] A where
  toFun x := ((((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) * x) * ((u : nucleus A) : A)
  invFun x := (((u : nucleus A) : A) * x) * (((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A)
  left_inv x := nucleusConj_mul_cancel u x
  right_inv x := by simpa only [inv_inv] using nucleusConj_mul_cancel u⁻¹ x
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by
    have hu := mem_nucleus_iff.mp (u : nucleus A).property
    have hiu := mem_nucleus_iff.mp (u⁻¹ : (nucleus A)ˣ).val.property
    have hmul : ((u : nucleus A) : A) * (((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) = 1 :=
      congrArg Subtype.val u.mul_inv
    have hlu := mem_leftNucleus_iff_mul_assoc.mp hu.1
    have hmu := mem_middleNucleus_iff_mul_assoc.mp hu.2.1
    have hru := mem_rightNucleus_iff_mul_assoc.mp hu.2.2
    have hliu := mem_leftNucleus_iff_mul_assoc.mp hiu.1
    let a : A := ((u⁻¹ : (nucleus A)ˣ) : nucleus A)
    let b : A := (u : nucleus A)
    change a * (x * y) * b = (a * x * b) * (a * y * b)
    calc
      a * (x * y) * b = a * x * y * b := by rw [← hliu x y]
      _ = a * x * (y * b) := hru (a * x) y
      _ = a * x * (b * a * y * b) := by rw [hmul, one_mul]
      _ = a * x * (b * (a * y) * b) := by rw [hlu a y]
      _ = a * x * (b * (a * y * b)) := by rw [hlu (a * y) b]
      _ = (a * x * b) * (a * y * b) := (hmu (a * x) (a * y * b)).symm
  map_smul' r x := by rw [mul_smul_comm, smul_mul_assoc]

@[simp, grind =]
theorem nucleusConjAut_apply (u : (nucleus A)ˣ) (x : A) :
    nucleusConjAut R u x =
      ((((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) * x) * ((u : nucleus A) : A) := rfl

@[simp, grind =]
theorem nucleusConjAut_symm_apply (u : (nucleus A)ˣ) (x : A) :
    (nucleusConjAut R u).symm x =
      (((u : nucleus A) : A) * x) * (((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) := rfl

/-- Conjugation by `1 : (nucleus A)ˣ` is the identity automorphism. -/
@[simp, grind =]
theorem nucleusConjAut_one : nucleusConjAut R (1 : (nucleus A)ˣ) = 1 := by
  ext x
  simp only [nucleusConjAut_apply, inv_one, Units.val_one, coe_one_nucleus, one_mul, mul_one,
    NonUnitalAlgEquiv.one_apply_eq]

/-- Conjugation by a product `u * v` in `(nucleus A)ˣ` equals the reverse composition
`nucleusConjAut R v * nucleusConjAut R u`. -/
theorem nucleusConjAut_mul (u v : (nucleus A)ˣ) :
    nucleusConjAut R (u * v) = nucleusConjAut R v * nucleusConjAut R u := by
  ext x
  simp only [nucleusConjAut_apply, NonUnitalAlgEquiv.mul_apply_eq, mul_inv_rev, Units.val_mul,
    MulMemClass.coe_mul]
  have hu := mem_nucleus_iff.mp (u : nucleus A).property
  have hv := mem_nucleus_iff.mp (v : nucleus A).property
  have hiv := mem_nucleus_iff.mp (v⁻¹ : (nucleus A)ˣ).val.property
  have hliv := mem_leftNucleus_iff_mul_assoc.mp hiv.1
  have hru := mem_rightNucleus_iff_mul_assoc.mp hu.2.2
  have hrv := mem_rightNucleus_iff_mul_assoc.mp hv.2.2
  let au : A := ((u⁻¹ : (nucleus A)ˣ) : nucleus A)
  let av : A := ((v⁻¹ : (nucleus A)ˣ) : nucleus A)
  let bu : A := (u : nucleus A)
  let bv : A := (v : nucleus A)
  change av * au * x * (bu * bv) = av * (au * x * bu) * bv
  calc
    av * au * x * (bu * bv) = av * au * x * bu * bv := (hrv (av * au * x) bu).symm
    _ = av * (au * x) * bu * bv := by rw [hliv au x]
    _ = av * (au * x * bu) * bv := by rw [hliv (au * x) bu]

/-- Forward composition `(nucleusConjAut R u).trans (nucleusConjAut R v)` equals
`nucleusConjAut R (u * v)`. -/
@[simp, grind =]
theorem nucleusConjAut_trans (u v : (nucleus A)ˣ) :
    (nucleusConjAut R u).trans (nucleusConjAut R v) = nucleusConjAut R (u * v) :=
  (nucleusConjAut_mul R u v).symm

/-- Conjugation by `u⁻¹` is the inverse automorphism `(nucleusConjAut R u)⁻¹`. -/
@[simp, grind =]
theorem nucleusConjAut_inv (u : (nucleus A)ˣ) :
    nucleusConjAut R u⁻¹ = (nucleusConjAut R u)⁻¹ := by
  ext x
  simp only [nucleusConjAut_apply, inv_inv, NonUnitalAlgEquiv.inv_apply_eq,
    nucleusConjAut_symm_apply]

/-- Over a nontrivial unital nonassociative algebra, every nuclear conjugation `nucleusConjAut R u`
is an inner `R`-algebra automorphism. -/
theorem isInnerAlgAut_nucleusConjAut [Nontrivial A] (u : (nucleus A)ˣ) :
    IsInnerAlgAut (nucleusConjAut R u) := by
  have hmul : (((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A) * ((u : nucleus A) : A) = 1 :=
    congrArg Subtype.val u.inv_mul
  refine ⟨((u : nucleus A) : A), (((u⁻¹ : (nucleus A)ˣ) : nucleus A) : A), ?_, hmul, fun _ ↦ rfl⟩
  intro hu0
  rw [hu0, mul_zero] at hmul
  exact zero_ne_one hmul

variable (A)

/-- The subgroup of `A ≃ₙₐ[R] A` consisting of nuclear conjugations `nucleusConjAut R u` for
`u : (nucleus A)ˣ`. -/
def nucleusInnerAutSubgroup : Subgroup (A ≃ₙₐ[R] A) where
  carrier := {f : A ≃ₙₐ[R] A | ∃ u : (nucleus A)ˣ, nucleusConjAut R u = f}
  one_mem' := ⟨1, nucleusConjAut_one R⟩
  mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨v * u, nucleusConjAut_mul R v u⟩
  inv_mem' := by rintro _ ⟨u, rfl⟩; exact ⟨u⁻¹, nucleusConjAut_inv R u⟩

variable {R A}

@[simp, grind =]
theorem mem_nucleusInnerAutSubgroup_iff {f : A ≃ₙₐ[R] A} :
    f ∈ nucleusInnerAutSubgroup R A ↔ ∃ u : (nucleus A)ˣ, nucleusConjAut R u = f := Iff.rfl

/-- Every automorphism in `nucleusInnerAutSubgroup R A` is an inner `R`-algebra automorphism when
`A` is nontrivial. -/
theorem isInnerAlgAut_of_mem_nucleusInnerAutSubgroup [Nontrivial A] {f : A ≃ₙₐ[R] A}
    (hf : f ∈ nucleusInnerAutSubgroup R A) : IsInnerAlgAut f := by
  obtain ⟨u, rfl⟩ := hf
  exact isInnerAlgAut_nucleusConjAut R u

/-- The subgroup of nuclear conjugations is normal in the full `R`-algebra automorphism group
`A ≃ₙₐ[R] A`. -/
instance instNormalNucleusInnerAutSubgroup : (nucleusInnerAutSubgroup R A).Normal where
  conj_mem f hf g := by
    obtain ⟨u, rfl⟩ := hf
    let e : nucleus A ≃+* nucleus A := nucleusCongr g.toRingEquiv
    have he_one : e 1 = 1 := Subtype.ext (map_one g.toRingEquiv)
    let v : (nucleus A)ˣ :=
      { val := e u.val
        inv := e u.inv
        val_inv := by rw [← map_mul, u.val_inv, he_one]
        inv_val := by rw [← map_mul, u.inv_val, he_one] }
    refine ⟨v, ?_⟩
    ext x
    simp only [nucleusConjAut_apply, NonUnitalAlgEquiv.mul_apply_eq, NonUnitalAlgEquiv.inv_apply_eq,
      map_mul, NonUnitalAlgEquiv.apply_symm_apply]
    rfl

end NucleusConjAut

/-! ### 3. Left, right, and two-sided nonassociative division rings -/

section DivisionClasses

/-- A (not necessarily unital or associative) ring `A` is a *left division ring* if it is
nontrivial and left multiplication `(a * ·)` is bijective for every nonzero `a : A`. -/
class IsLeftDivisionRing (A : Type*) [NonUnitalNonAssocRing A] : Prop extends Nontrivial A where
  /-- Left multiplication by any nonzero element is bijective. -/
  bijective_mul_left : ∀ a : A, a ≠ 0 → Function.Bijective (a * ·)

/-- A (not necessarily unital or associative) ring `A` is a *right division ring* if it is
nontrivial and right multiplication `(· * a)` is bijective for every nonzero `a : A`. -/
class IsRightDivisionRing (A : Type*) [NonUnitalNonAssocRing A] : Prop extends Nontrivial A where
  /-- Right multiplication by any nonzero element is bijective. -/
  bijective_mul_right : ∀ a : A, a ≠ 0 → Function.Bijective (· * a)

/-- A (not necessarily unital or associative) ring `A` is a *division ring* if it is both a left
division ring and a right division ring. -/
class IsDivisionRing (A : Type*) [NonUnitalNonAssocRing A] : Prop extends
  IsLeftDivisionRing A, IsRightDivisionRing A

/-- Characterization of `NonAssocRing.IsLeftDivisionRing`. -/
theorem isLeftDivisionRing_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsLeftDivisionRing A ↔ Nontrivial A ∧ ∀ a : A, a ≠ 0 → Function.Bijective (a * ·) :=
  ⟨fun h ↦ ⟨h.toNontrivial, h.bijective_mul_left⟩,
    fun ⟨hnt, hbij⟩ ↦ { hnt with bijective_mul_left := hbij }⟩

/-- Characterization of `NonAssocRing.IsRightDivisionRing`. -/
theorem isRightDivisionRing_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsRightDivisionRing A ↔ Nontrivial A ∧ ∀ a : A, a ≠ 0 → Function.Bijective (· * a) :=
  ⟨fun h ↦ ⟨h.toNontrivial, h.bijective_mul_right⟩,
    fun ⟨hnt, hbij⟩ ↦ { hnt with bijective_mul_right := hbij }⟩

/-- Characterization of `NonAssocRing.IsDivisionRing` as the conjunction of left and right
division ring properties. -/
theorem isDivisionRing_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsDivisionRing A ↔ IsLeftDivisionRing A ∧ IsRightDivisionRing A :=
  ⟨fun h ↦ ⟨h.toIsLeftDivisionRing, h.toIsRightDivisionRing⟩, fun ⟨hl, hr⟩ ↦ { hl, hr with }⟩

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- In a left division ring, `a * x = b` has a unique solution for every `a ≠ 0`. -/
theorem IsLeftDivisionRing.existsUnique_mul_eq [IsLeftDivisionRing A] {a : A} (ha : a ≠ 0)
    (b : A) : ∃! x : A, a * x = b :=
  (IsLeftDivisionRing.bijective_mul_left a ha).existsUnique b

/-- In a right division ring, `x * a = b` has a unique solution for every `a ≠ 0`. -/
theorem IsRightDivisionRing.existsUnique_mul_eq [IsRightDivisionRing A] {a : A} (ha : a ≠ 0)
    (b : A) : ∃! x : A, x * a = b :=
  (IsRightDivisionRing.bijective_mul_right a ha).existsUnique b

/-- Every left division ring has no zero divisors. -/
instance (priority := 100) IsLeftDivisionRing.toNoZeroDivisors [IsLeftDivisionRing A] :
    NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr ((IsLeftDivisionRing.bijective_mul_left a ha).1 ?_)
      dsimp only
      rw [hab, mul_zero]

/-- Every right division ring has no zero divisors. -/
instance (priority := 100) IsRightDivisionRing.toNoZeroDivisors [IsRightDivisionRing A] :
    NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases hb : b = 0
    · exact Or.inr hb
    · refine Or.inl ((IsRightDivisionRing.bijective_mul_right b hb).1 ?_)
      dsimp only
      rw [hab, zero_mul]

/-- The opposite ring of a right division ring is a left division ring. -/
instance instIsLeftDivisionRingOp [IsRightDivisionRing A] : IsLeftDivisionRing Aᵐᵒᵖ where
  toNontrivial := inferInstance
  bijective_mul_left a ha := by
    have hunop : MulOpposite.unop a ≠ 0 := fun h ↦ ha (MulOpposite.unop_injective h)
    have hbij := IsRightDivisionRing.bijective_mul_right (MulOpposite.unop a) hunop
    have hcomp :
        (a * ·) = MulOpposite.opEquiv ∘ (· * MulOpposite.unop a) ∘ MulOpposite.opEquiv.symm := by
      ext x; simp [MulOpposite.op_mul]
    rw [hcomp]
    exact MulOpposite.opEquiv.bijective.comp (hbij.comp MulOpposite.opEquiv.symm.bijective)

/-- The opposite ring of a left division ring is a right division ring. -/
instance instIsRightDivisionRingOp [IsLeftDivisionRing A] : IsRightDivisionRing Aᵐᵒᵖ where
  toNontrivial := inferInstance
  bijective_mul_right a ha := by
    have hunop : MulOpposite.unop a ≠ 0 := fun h ↦ ha (MulOpposite.unop_injective h)
    have hbij := IsLeftDivisionRing.bijective_mul_left (MulOpposite.unop a) hunop
    have hcomp :
        (· * a) = MulOpposite.opEquiv ∘ (MulOpposite.unop a * ·) ∘ MulOpposite.opEquiv.symm := by
      ext x; simp [MulOpposite.op_mul]
    rw [hcomp]
    exact MulOpposite.opEquiv.bijective.comp (hbij.comp MulOpposite.opEquiv.symm.bijective)

/-- The opposite ring of a division ring is a division ring. -/
instance instIsDivisionRingOp [IsDivisionRing A] : IsDivisionRing Aᵐᵒᵖ where

@[simp]
theorem isLeftDivisionRing_op_iff : IsLeftDivisionRing Aᵐᵒᵖ ↔ IsRightDivisionRing A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hnt : Nontrivial A := @Equiv.nontrivial A Aᵐᵒᵖ MulOpposite.opEquiv h.toNontrivial
  refine { hnt with bijective_mul_right := fun a ha ↦ ?_ }
  have hop : MulOpposite.op a ≠ 0 := fun h0 ↦ ha (MulOpposite.op_injective h0)
  have hbij := h.bijective_mul_left (MulOpposite.op a) hop
  have hcomp :
      (· * a) = MulOpposite.opEquiv.symm ∘ (MulOpposite.op a * ·) ∘ MulOpposite.opEquiv := by
    ext x; simp
  rw [hcomp]
  exact MulOpposite.opEquiv.symm.bijective.comp (hbij.comp MulOpposite.opEquiv.bijective)

@[simp]
theorem isRightDivisionRing_op_iff : IsRightDivisionRing Aᵐᵒᵖ ↔ IsLeftDivisionRing A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hnt : Nontrivial A := @Equiv.nontrivial A Aᵐᵒᵖ MulOpposite.opEquiv h.toNontrivial
  refine { hnt with bijective_mul_left := fun a ha ↦ ?_ }
  have hop : MulOpposite.op a ≠ 0 := fun h0 ↦ ha (MulOpposite.op_injective h0)
  have hbij := h.bijective_mul_right (MulOpposite.op a) hop
  have hcomp :
      (a * ·) = MulOpposite.opEquiv.symm ∘ (· * MulOpposite.op a) ∘ MulOpposite.opEquiv := by
    ext x; simp
  rw [hcomp]
  exact MulOpposite.opEquiv.symm.bijective.comp (hbij.comp MulOpposite.opEquiv.bijective)

@[simp]
theorem isDivisionRing_op_iff : IsDivisionRing Aᵐᵒᵖ ↔ IsDivisionRing A := by
  rw [isDivisionRing_iff, isDivisionRing_iff, isLeftDivisionRing_op_iff,
    isRightDivisionRing_op_iff, and_comm]

end DivisionClasses

section DivisionEquivInvariance

variable {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]

private lemma mulEquiv_map_zero (e : A ≃* B) : e 0 = 0 := by
  calc
    e 0 = e (0 * e.symm 0) := by rw [zero_mul]
    _ = e 0 * e (e.symm 0) := map_mul e 0 (e.symm 0)
    _ = e 0 * 0 := by rw [e.apply_symm_apply]
    _ = 0 := mul_zero _

private lemma mulEquiv_isLeftDivisionRing (e : A ≃* B) [hA : IsLeftDivisionRing A] :
    IsLeftDivisionRing B where
  toNontrivial := @Equiv.nontrivial B A e.symm.toEquiv hA.toNontrivial
  bijective_mul_left b hb := by
    have ha : e.symm b ≠ 0 := fun h ↦ hb (by rw [← e.apply_symm_apply b, h, mulEquiv_map_zero])
    have hcomp : (b * ·) = e ∘ (e.symm b * ·) ∘ e.symm := by
      ext y; simp only [Function.comp_apply, map_mul, e.apply_symm_apply]
    rw [hcomp]
    exact e.bijective.comp ((hA.bijective_mul_left _ ha).comp e.symm.bijective)

private lemma mulEquiv_isRightDivisionRing (e : A ≃* B) [hA : IsRightDivisionRing A] :
    IsRightDivisionRing B where
  toNontrivial := @Equiv.nontrivial B A e.symm.toEquiv hA.toNontrivial
  bijective_mul_right b hb := by
    have ha : e.symm b ≠ 0 := fun h ↦ hb (by rw [← e.apply_symm_apply b, h, mulEquiv_map_zero])
    have hcomp : (· * b) = e ∘ (· * e.symm b) ∘ e.symm := by
      ext y; simp only [Function.comp_apply, map_mul, e.apply_symm_apply]
    rw [hcomp]
    exact e.bijective.comp ((hA.bijective_mul_right _ ha).comp e.symm.bijective)

/-- `IsLeftDivisionRing` transfers across multiplicative equivalences. -/
theorem isLeftDivisionRing_iff_of_mulEquiv (e : A ≃* B) :
    IsLeftDivisionRing A ↔ IsLeftDivisionRing B :=
  ⟨fun _ ↦ mulEquiv_isLeftDivisionRing e, fun _ ↦ mulEquiv_isLeftDivisionRing e.symm⟩

/-- `IsRightDivisionRing` transfers across multiplicative equivalences. -/
theorem isRightDivisionRing_iff_of_mulEquiv (e : A ≃* B) :
    IsRightDivisionRing A ↔ IsRightDivisionRing B :=
  ⟨fun _ ↦ mulEquiv_isRightDivisionRing e, fun _ ↦ mulEquiv_isRightDivisionRing e.symm⟩

/-- `IsDivisionRing` transfers across multiplicative equivalences. -/
theorem isDivisionRing_iff_of_mulEquiv (e : A ≃* B) :
    IsDivisionRing A ↔ IsDivisionRing B := by
  rw [isDivisionRing_iff, isDivisionRing_iff, isLeftDivisionRing_iff_of_mulEquiv e,
    isRightDivisionRing_iff_of_mulEquiv e]

/-- `IsLeftDivisionRing` transfers across ring equivalences. -/
theorem isLeftDivisionRing_iff_of_ringEquiv (e : A ≃+* B) :
    IsLeftDivisionRing A ↔ IsLeftDivisionRing B :=
  isLeftDivisionRing_iff_of_mulEquiv e.toMulEquiv

/-- `IsRightDivisionRing` transfers across ring equivalences. -/
theorem isRightDivisionRing_iff_of_ringEquiv (e : A ≃+* B) :
    IsRightDivisionRing A ↔ IsRightDivisionRing B :=
  isRightDivisionRing_iff_of_mulEquiv e.toMulEquiv

/-- `IsDivisionRing` transfers across ring equivalences. -/
theorem isDivisionRing_iff_of_ringEquiv (e : A ≃+* B) :
    IsDivisionRing A ↔ IsDivisionRing B :=
  isDivisionRing_iff_of_mulEquiv e.toMulEquiv

/-- `IsDivisionRing` transfers across non-unital `R`-algebra equivalences. -/
theorem isDivisionRing_iff_of_nonUnitalAlgEquiv {R : Type*} [SMul R A] [SMul R B]
    (e : A ≃ₙₐ[R] B) : IsDivisionRing A ↔ IsDivisionRing B :=
  isDivisionRing_iff_of_ringEquiv e.toRingEquiv

end DivisionEquivInvariance

section SchaferFiniteDimensional

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A] [FiniteDimensional F A]
  [Nontrivial A]

/-- **Schafer's finite-dimensional criterion (left)**: a nontrivial finite-dimensional
nonassociative `F`-algebra (with `[SMulCommClass F A A]`) is a left division ring if and only if
it has no zero divisors. -/
theorem isLeftDivisionRing_iff_noZeroDivisors [SMulCommClass F A A] :
    IsLeftDivisionRing A ↔ NoZeroDivisors A := by
  refine ⟨fun h ↦ @IsLeftDivisionRing.toNoZeroDivisors A _ h, fun hnz ↦ ⟨fun a ha ↦ ?_⟩⟩
  let L : A →ₗ[F] A := LinearMap.mulLeft F a
  have hinj : Function.Injective L := fun x y hxy ↦ by
    have hsub : a * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp ((hnz.eq_zero_or_eq_zero_of_mul_eq_zero hsub).resolve_left ha)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Schafer's finite-dimensional criterion (right)**: a nontrivial finite-dimensional
nonassociative `F`-algebra (with `[IsScalarTower F A A]`) is a right division ring if and only if
it has no zero divisors. -/
theorem isRightDivisionRing_iff_noZeroDivisors [IsScalarTower F A A] :
    IsRightDivisionRing A ↔ NoZeroDivisors A := by
  refine ⟨fun h ↦ @IsRightDivisionRing.toNoZeroDivisors A _ h, fun hnz ↦ ⟨fun a ha ↦ ?_⟩⟩
  let Rmap : A →ₗ[F] A := LinearMap.mulRight F a
  have hinj : Function.Injective Rmap := fun x y hxy ↦ by
    have hsub : (x - y) * a = 0 := by rw [sub_mul, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp ((hnz.eq_zero_or_eq_zero_of_mul_eq_zero hsub).resolve_right ha)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Schafer's finite-dimensional TFAE**: for a nontrivial finite-dimensional nonassociative
algebra over a field `F`, being a division ring, a left division ring, a right division ring, and
having no zero divisors are all equivalent. -/
theorem isDivisionRing_tfae [IsScalarTower F A A] [SMulCommClass F A A] :
    [IsDivisionRing A, IsLeftDivisionRing A, IsRightDivisionRing A, NoZeroDivisors A].TFAE := by
  have hl : IsLeftDivisionRing A ↔ NoZeroDivisors A :=
    isLeftDivisionRing_iff_noZeroDivisors (F := F)
  have hr : IsRightDivisionRing A ↔ NoZeroDivisors A :=
    isRightDivisionRing_iff_noZeroDivisors (F := F)
  tfae_have 1 ↔ 2 := by rw [isDivisionRing_iff, hl, hr, and_self]
  tfae_have 2 ↔ 3 := hl.trans hr.symm
  tfae_have 3 ↔ 4 := hr
  tfae_finish

/-- **Schafer's finite-dimensional equivalence**: a nontrivial finite-dimensional nonassociative
algebra over a field `F` is a division ring if and only if it has no zero divisors. -/
theorem isDivisionRing_iff_noZeroDivisors [IsScalarTower F A A] [SMulCommClass F A A] :
    IsDivisionRing A ↔ NoZeroDivisors A :=
  (isDivisionRing_tfae (F := F) (A := A)).out 1 4 (by rfl) (by rfl)

end SchaferFiniteDimensional

section BruckAndMathlibBridge

/-- **Bruck's lemma (non-unital associative form)**: every associative right division ring is a
two-sided division ring (and automatically possesses a two-sided identity). -/
theorem isDivisionRing_of_nonUnitalRing_right {A : Type*} [NonUnitalRing A]
    [hR : IsRightDivisionRing A] : IsDivisionRing A := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  obtain ⟨e, he_mul⟩ := (hR.bijective_mul_right a₀ ha₀).2 a₀
  dsimp only at he_mul
  have hmul_e : ∀ x : A, x * e = x := fun x ↦
    (hR.bijective_mul_right a₀ ha₀).1 (by dsimp only; rw [mul_assoc, he_mul])
  have he_mul_left : ∀ y : A, e * y = y := fun y ↦ by
    have h0 : a₀ * (e * y - y) = 0 := by rw [mul_sub, ← mul_assoc, hmul_e a₀, sub_self]
    exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero h0).resolve_left ha₀)
  refine { hR with bijective_mul_left := fun a ha ↦ ?_ }
  obtain ⟨b, hba⟩ := (hR.bijective_mul_right a ha).2 e
  dsimp only at hba
  have hab : a * b = e :=
    (hR.bijective_mul_right a ha).1 (by dsimp only; rw [mul_assoc, hba, hmul_e a, he_mul_left a])
  refine Function.bijective_iff_has_inverse.mpr ⟨(b * ·), fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [← mul_assoc, hba, he_mul_left]
  · simp only [← mul_assoc, hab, he_mul_left]

/-- **Bruck's lemma (left dual)**: every associative left division ring is a two-sided division
ring. -/
theorem isDivisionRing_of_nonUnitalRing_left {A : Type*} [NonUnitalRing A]
    [IsLeftDivisionRing A] : IsDivisionRing A :=
  isDivisionRing_op_iff.mp (isDivisionRing_of_nonUnitalRing_right (A := Aᵐᵒᵖ))

/-- **Bruck's lemma (unital associative form, units)**: in an associative unital right division
ring, every nonzero element is a unit. -/
theorem isUnit_of_ne_zero_of_isRightDivisionRing {A : Type*} [Ring A] [hR : IsRightDivisionRing A]
    {a : A} (ha : a ≠ 0) : IsUnit a := by
  obtain ⟨b, hba⟩ := (hR.bijective_mul_right a ha).2 1
  dsimp only at hba
  have hab : a * b = 1 :=
    (hR.bijective_mul_right a ha).1 (by dsimp only; rw [mul_assoc, hba, mul_one, one_mul])
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- **Bruck's lemma (unital associative form, left dual)**: in an associative unital left division
ring, every nonzero element is a unit. -/
theorem isUnit_of_ne_zero_of_isLeftDivisionRing {A : Type*} [Ring A] [hL : IsLeftDivisionRing A]
    {a : A} (ha : a ≠ 0) : IsUnit a := by
  obtain ⟨b, hab⟩ := (hL.bijective_mul_left a ha).2 1
  dsimp only at hab
  have hba : b * a = 1 :=
    (hL.bijective_mul_left a ha).1 (by dsimp only; rw [← mul_assoc, hab, one_mul, mul_one])
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- **Bruck's lemma (unital associative form)**: every associative unital right division ring is a
two-sided division ring. -/
theorem isDivisionRing_of_ring_right {A : Type*} [Ring A] [IsRightDivisionRing A] :
    IsDivisionRing A :=
  isDivisionRing_of_nonUnitalRing_right

/-- A nontrivial unital associative ring is a division ring in the sense of `IsDivisionRing` if and
only if every nonzero element is a unit. -/
theorem isDivisionRing_iff_forall_ne_zero_isUnit {A : Type*} [Ring A] [Nontrivial A] :
    IsDivisionRing A ↔ ∀ a : A, a ≠ 0 → IsUnit a := by
  refine ⟨fun h a ha ↦ @isUnit_of_ne_zero_of_isRightDivisionRing A _ h.toIsRightDivisionRing a ha,
    fun h ↦ ?_⟩
  refine
    { bijective_mul_left := fun a ha ↦ ?_
      bijective_mul_right := fun a ha ↦ ?_ }
  · obtain ⟨u, rfl⟩ := h a ha
    exact Function.bijective_iff_has_inverse.mpr
      ⟨((u⁻¹ : Aˣ) * ·), fun x ↦ by simp [← mul_assoc], fun x ↦ by simp [← mul_assoc]⟩
  · obtain ⟨u, rfl⟩ := h a ha
    exact Function.bijective_iff_has_inverse.mpr
      ⟨(· * (u⁻¹ : Aˣ)), fun x ↦ by simp [mul_assoc], fun x ↦ by simp [mul_assoc]⟩

/-- Every Mathlib `DivisionRing` satisfies `NonAssocRing.IsDivisionRing`. -/
instance (priority := 100) instIsDivisionRingOfDivisionRing {D : Type*} [DivisionRing D] :
    IsDivisionRing D :=
  isDivisionRing_iff_forall_ne_zero_isUnit.mpr fun _ ha ↦ Ne.isUnit ha

end BruckAndMathlibBridge

/-! ### 4. Albert isotopy of nonassociative algebras -/

section AlbertIsotopy

/-- An *Albert isotopy* between two nonassociative `R`-algebras `A` and `B` is a triple
`(left, right, out)` of `R`-linear equivalences `A ≃ₗ[R] B` satisfying
`out (x * y) = left x * right y` for all `x, y : A`. -/
@[ext]
structure Isotopy (R A B : Type*) [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Mul A] [Mul B] [Module R A] [Module R B] where
  /-- Left factor `R`-linear equivalence. -/
  left : A ≃ₗ[R] B
  /-- Right factor `R`-linear equivalence. -/
  right : A ≃ₗ[R] B
  /-- Output `R`-linear equivalence. -/
  out : A ≃ₗ[R] B
  /-- Isotopy multiplication law: `out (x * y) = left x * right y`. -/
  map_mul' : ∀ x y : A, out (x * y) = left x * right y

namespace Isotopy

variable {R A B C : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
  [Mul A] [Mul B] [Mul C] [Module R A] [Module R B] [Module R C]

/-- Evaluation form of the Albert isotopy identity `ι.out (x * y) = ι.left x * ι.right y`. -/
theorem map_mul (ι : Isotopy R A B) (x y : A) : ι.out (x * y) = ι.left x * ι.right y :=
  ι.map_mul' x y

variable (R A) in
/-- Reflexive (identity) Albert isotopy on `A`. -/
@[refl]
def refl : Isotopy R A A where
  left := LinearEquiv.refl R A
  right := LinearEquiv.refl R A
  out := LinearEquiv.refl R A
  map_mul' _ _ := rfl

@[simp, grind =] theorem refl_left : (refl R A).left = LinearEquiv.refl R A := rfl

@[simp, grind =] theorem refl_right : (refl R A).right = LinearEquiv.refl R A := rfl

@[simp, grind =] theorem refl_out : (refl R A).out = LinearEquiv.refl R A := rfl

/-- Inverse Albert isotopy `ι.symm : Isotopy R B A`. -/
@[symm]
def symm (ι : Isotopy R A B) : Isotopy R B A where
  left := ι.left.symm
  right := ι.right.symm
  out := ι.out.symm
  map_mul' x y := ι.out.injective <| by
    rw [LinearEquiv.apply_symm_apply, ι.map_mul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem symm_left (ι : Isotopy R A B) : ι.symm.left = ι.left.symm := rfl

@[simp, grind =] theorem symm_right (ι : Isotopy R A B) : ι.symm.right = ι.right.symm := rfl

@[simp, grind =] theorem symm_out (ι : Isotopy R A B) : ι.symm.out = ι.out.symm := rfl

@[simp, grind =] theorem symm_symm (ι : Isotopy R A B) : ι.symm.symm = ι := rfl

/-- Composition of Albert isotopies `ι₁ : Isotopy R A B` and `ι₂ : Isotopy R B C`. -/
@[trans]
def trans (ι₁ : Isotopy R A B) (ι₂ : Isotopy R B C) : Isotopy R A C where
  left := ι₁.left.trans ι₂.left
  right := ι₁.right.trans ι₂.right
  out := ι₁.out.trans ι₂.out
  map_mul' x y := by simp only [LinearEquiv.trans_apply, ι₁.map_mul, ι₂.map_mul]

@[simp, grind =] theorem trans_left (ι₁ : Isotopy R A B) (ι₂ : Isotopy R B C) :
    (ι₁.trans ι₂).left = ι₁.left.trans ι₂.left := rfl

@[simp, grind =] theorem trans_right (ι₁ : Isotopy R A B) (ι₂ : Isotopy R B C) :
    (ι₁.trans ι₂).right = ι₁.right.trans ι₂.right := rfl

@[simp, grind =] theorem trans_out (ι₁ : Isotopy R A B) (ι₂ : Isotopy R B C) :
    (ι₁.trans ι₂).out = ι₁.out.trans ι₂.out := rfl

end Isotopy

/-- Two nonassociative `R`-algebras `A` and `B` are *Albert isotopic* (`AreIsotopic R A B`) if
there exists an Albert isotopy `Isotopy R A B`. -/
def AreIsotopic (R A B : Type*) [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Mul A] [Mul B] [Module R A] [Module R B] : Prop :=
  Nonempty (Isotopy R A B)

@[simp, grind =]
theorem areIsotopic_iff {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Mul A] [Mul B] [Module R A] [Module R B] :
    AreIsotopic R A B ↔ Nonempty (Isotopy R A B) := Iff.rfl

/-- Albert isotopy is reflexive. -/
theorem AreIsotopic.refl (R A : Type*) [Semiring R] [AddCommMonoid A] [Mul A] [Module R A] :
    AreIsotopic R A A := ⟨Isotopy.refl R A⟩

/-- Albert isotopy is symmetric. -/
theorem AreIsotopic.symm {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Mul A] [Mul B] [Module R A] [Module R B] (h : AreIsotopic R A B) : AreIsotopic R B A :=
  h.map Isotopy.symm

/-- Albert isotopy is transitive. -/
theorem AreIsotopic.trans {R A B C : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] [Mul A] [Mul B] [Mul C] [Module R A] [Module R B] [Module R C]
    (h₁ : AreIsotopic R A B) (h₂ : AreIsotopic R B C) : AreIsotopic R A C :=
  let ⟨ι₁⟩ := h₁; let ⟨ι₂⟩ := h₂; ⟨ι₁.trans ι₂⟩

end AlbertIsotopy

end NonAssocRing

/-- Every non-unital `R`-algebra equivalence `e : A ≃ₙₐ[R] B` defines an Albert isotopy with
`left = right = out = e.toLinearEquiv`. -/
def NonUnitalAlgEquiv.toIsotopy {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Mul A] [Mul B] [Module R A] [Module R B] (e : A ≃ₙₐ[R] B) :
    NonAssocRing.Isotopy R A B where
  left := e.toLinearEquiv
  right := e.toLinearEquiv
  out := e.toLinearEquiv
  map_mul' := map_mul e

@[simp, grind =] theorem NonUnitalAlgEquiv.toIsotopy_left {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [AddCommMonoid B] [Mul A] [Mul B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) : e.toIsotopy.left = e.toLinearEquiv := rfl

@[simp, grind =] theorem NonUnitalAlgEquiv.toIsotopy_right {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [AddCommMonoid B] [Mul A] [Mul B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) : e.toIsotopy.right = e.toLinearEquiv := rfl

@[simp, grind =] theorem NonUnitalAlgEquiv.toIsotopy_out {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [AddCommMonoid B] [Mul A] [Mul B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) : e.toIsotopy.out = e.toLinearEquiv := rfl

/-- Isomorphic non-unital `R`-algebras are Albert isotopic. -/
theorem NonUnitalAlgEquiv.areIsotopic {R A B : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid B] [Mul A] [Mul B] [Module R A] [Module R B] (e : A ≃ₙₐ[R] B) :
    NonAssocRing.AreIsotopic R A B := ⟨e.toIsotopy⟩

namespace NonAssocRing

section IsotopyInvariance

variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [Module R A] [Module R B]

private lemma isotopy_isLeftDivisionRing (ι : Isotopy R A B) [hA : IsLeftDivisionRing A] :
    IsLeftDivisionRing B where
  toNontrivial := @Equiv.nontrivial B A ι.out.symm.toEquiv hA.toNontrivial
  bijective_mul_left b hb := by
    have ha : ι.left.symm b ≠ 0 := fun h ↦ hb (by rw [← ι.left.apply_symm_apply b, h, map_zero])
    have hcomp : (b * ·) = ι.out ∘ (ι.left.symm b * ·) ∘ ι.right.symm := by
      ext y; simp only [Function.comp_apply, ι.map_mul, LinearEquiv.apply_symm_apply]
    rw [hcomp]
    exact ι.out.bijective.comp ((hA.bijective_mul_left _ ha).comp ι.right.symm.bijective)

private lemma isotopy_isRightDivisionRing (ι : Isotopy R A B) [hA : IsRightDivisionRing A] :
    IsRightDivisionRing B where
  toNontrivial := @Equiv.nontrivial B A ι.out.symm.toEquiv hA.toNontrivial
  bijective_mul_right b hb := by
    have ha : ι.right.symm b ≠ 0 := fun h ↦ hb (by rw [← ι.right.apply_symm_apply b, h, map_zero])
    have hcomp : (· * b) = ι.out ∘ (· * ι.right.symm b) ∘ ι.left.symm := by
      ext y; simp only [Function.comp_apply, ι.map_mul, LinearEquiv.apply_symm_apply]
    rw [hcomp]
    exact ι.out.bijective.comp ((hA.bijective_mul_right _ ha).comp ι.left.symm.bijective)

private lemma isotopy_noZeroDivisors (ι : Isotopy R A B) [hA : NoZeroDivisors A] :
    NoZeroDivisors B where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have h0 : ι.left.symm x * ι.right.symm y = 0 := ι.out.injective <| by
      rw [ι.map_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy, map_zero]
    rcases hA.eq_zero_or_eq_zero_of_mul_eq_zero h0 with hx | hy
    · exact Or.inl (by rw [← ι.left.apply_symm_apply x, hx, map_zero])
    · exact Or.inr (by rw [← ι.right.apply_symm_apply y, hy, map_zero])

/-- Albert isotopy preserves and reflects `IsLeftDivisionRing`. -/
theorem Isotopy.isLeftDivisionRing_iff (ι : Isotopy R A B) :
    IsLeftDivisionRing A ↔ IsLeftDivisionRing B :=
  ⟨fun _ ↦ isotopy_isLeftDivisionRing ι, fun _ ↦ isotopy_isLeftDivisionRing ι.symm⟩

/-- Albert isotopy preserves and reflects `IsRightDivisionRing`. -/
theorem Isotopy.isRightDivisionRing_iff (ι : Isotopy R A B) :
    IsRightDivisionRing A ↔ IsRightDivisionRing B :=
  ⟨fun _ ↦ isotopy_isRightDivisionRing ι, fun _ ↦ isotopy_isRightDivisionRing ι.symm⟩

/-- Albert isotopy preserves and reflects `IsDivisionRing`. -/
theorem Isotopy.isDivisionRing_iff (ι : Isotopy R A B) :
    IsDivisionRing A ↔ IsDivisionRing B := by
  rw [NonAssocRing.isDivisionRing_iff, NonAssocRing.isDivisionRing_iff, ι.isLeftDivisionRing_iff,
    ι.isRightDivisionRing_iff]

/-- Albert isotopy preserves and reflects `NoZeroDivisors`. -/
theorem Isotopy.noZeroDivisors_iff (ι : Isotopy R A B) :
    NoZeroDivisors A ↔ NoZeroDivisors B :=
  ⟨fun _ ↦ isotopy_noZeroDivisors ι, fun _ ↦ isotopy_noZeroDivisors ι.symm⟩

/-- Isotopic algebras have the same `IsLeftDivisionRing` property. -/
theorem AreIsotopic.isLeftDivisionRing_iff (h : AreIsotopic R A B) :
    IsLeftDivisionRing A ↔ IsLeftDivisionRing B :=
  let ⟨ι⟩ := h; ι.isLeftDivisionRing_iff

/-- Isotopic algebras have the same `IsRightDivisionRing` property. -/
theorem AreIsotopic.isRightDivisionRing_iff (h : AreIsotopic R A B) :
    IsRightDivisionRing A ↔ IsRightDivisionRing B :=
  let ⟨ι⟩ := h; ι.isRightDivisionRing_iff

/-- Isotopic algebras have the same `IsDivisionRing` property. -/
theorem AreIsotopic.isDivisionRing_iff (h : AreIsotopic R A B) :
    IsDivisionRing A ↔ IsDivisionRing B :=
  let ⟨ι⟩ := h; ι.isDivisionRing_iff

/-- Isotopic algebras have the same `NoZeroDivisors` property. -/
theorem AreIsotopic.noZeroDivisors_iff (h : AreIsotopic R A B) :
    NoZeroDivisors A ↔ NoZeroDivisors B :=
  let ⟨ι⟩ := h; ι.noZeroDivisors_iff

end IsotopyInvariance

/-! ### 5. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness: `ℚ` is a nonassociative division ring. -/
theorem isDivisionRing_rat : IsDivisionRing ℚ := inferInstance

/-- Negative witness: `ℤ` is a nontrivial integral domain yet not a left division ring. -/
theorem not_isLeftDivisionRing_int : ¬ IsLeftDivisionRing ℤ := by
  intro h
  obtain ⟨x, hx⟩ := (h.bijective_mul_left 2 (by decide)).2 1
  dsimp only at hx
  omega

/-- Negative witness: `ℤ` is not a right division ring. -/
theorem not_isRightDivisionRing_int : ¬ IsRightDivisionRing ℤ := by
  intro h
  obtain ⟨x, hx⟩ := (h.bijective_mul_right 2 (by decide)).2 1
  dsimp only at hx
  omega

/-- Negative witness: `ℤ` is not a division ring. -/
theorem not_isDivisionRing_int : ¬ IsDivisionRing ℤ :=
  fun h ↦ not_isLeftDivisionRing_int h.toIsLeftDivisionRing

/-- Sharpness witness for Schafer's theorem: `Polynomial ℚ` is a nontrivial `ℚ`-algebra with no
zero divisors, yet not a left division ring (showing `[FiniteDimensional F A]` cannot be
dropped). -/
theorem not_isLeftDivisionRing_polynomial_rat : ¬ IsLeftDivisionRing (Polynomial ℚ) := by
  intro h
  obtain ⟨p, hp⟩ := (h.bijective_mul_left Polynomial.X Polynomial.X_ne_zero).2 1
  dsimp only at hp
  by_cases hp0 : p = 0
  · rw [hp0, mul_zero] at hp; exact zero_ne_one hp
  · have hdeg := congrArg Polynomial.natDegree hp
    rw [Polynomial.natDegree_X_mul hp0, Polynomial.natDegree_one] at hdeg
    omega

/-- Positive non-identity witness for `IsInnerAlgAut` and `IsInnerAut`: conjugation by `i` in the
rational quaternions `ℍ[ℚ]` is a non-identity inner `ℚ`-algebra automorphism. -/
theorem exists_isInnerAlgAut_ne_one_quaternion_rat :
    ∃ f : ℍ[ℚ] ≃ₙₐ[ℚ] ℍ[ℚ], IsInnerAlgAut f ∧ f ≠ 1 := by
  let iQ : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
  let negIQ : ℍ[ℚ] := ⟨0, -1, 0, 0⟩
  have hmem : ∀ q : ℍ[ℚ], q ∈ nucleus ℍ[ℚ] := fun q ↦ by
    rw [mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc, mem_middleNucleus_iff_mul_assoc,
      mem_rightNucleus_iff_mul_assoc]
    exact ⟨fun x y ↦ mul_assoc q x y, fun x y ↦ mul_assoc x q y, fun x y ↦ mul_assoc x y q⟩
  let u : (nucleus ℍ[ℚ])ˣ :=
    { val := ⟨iQ, hmem iQ⟩
      inv := ⟨negIQ, hmem negIQ⟩
      val_inv := Subtype.ext <| by ext <;> simp [iQ, negIQ]
      inv_val := Subtype.ext <| by ext <;> simp [iQ, negIQ] }
  refine ⟨nucleusConjAut ℚ u, isInnerAlgAut_nucleusConjAut ℚ u, fun h1 ↦ ?_⟩
  have hj := congrArg (fun f : ℍ[ℚ] ≃ₙₐ[ℚ] ℍ[ℚ] ↦ (f ⟨0, 0, 1, 0⟩).imJ) h1
  change (negIQ * (⟨0, 0, 1, 0⟩ : ℍ[ℚ]) * iQ).imJ = (1 : ℚ) at hj
  have hval : (negIQ * (⟨0, 0, 1, 0⟩ : ℍ[ℚ]) * iQ).imJ = -1 := by simp [iQ, negIQ]
  rw [hval] at hj
  norm_num at hj

/-- Negative witness for `IsInnerAut`: the coordinate swap on `ℚ × ℚ` is a ring automorphism that
is not inner. -/
theorem not_isInnerAut_prodSwap_rat : ¬ IsInnerAut (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ) := by
  rintro ⟨c, c_l, _, hclc, hfx⟩
  have h10 := hfx (1, 0)
  have hid : (c_l * (1, 0)) * c = (1, 0) := by rw [mul_comm c_l (1, 0), mul_assoc, hclc, mul_one]
  rw [hid] at h10
  have hfst := congrArg Prod.fst h10
  change (0 : ℚ) = 1 at hfst
  exact zero_ne_one hfst

/-- Negative witness for `IsInnerAlgAut`: the coordinate swap on `ℚ × ℚ` is a non-unital
`ℚ`-algebra automorphism that is not inner. -/
theorem exists_not_isInnerAlgAut_prod_rat :
    ∃ f : (ℚ × ℚ) ≃ₙₐ[ℚ] (ℚ × ℚ), ¬ IsInnerAlgAut f :=
  ⟨{ RingEquiv.prodComm with map_smul' := fun _ _ ↦ rfl },
    fun h ↦ not_isInnerAut_prodSwap_rat (isInnerAlgAut_iff_toRingEquiv.mp h)⟩

/-- Positive nontrivial witness for `Isotopy`: scaling the left factor by `2` and the right factor
by `2⁻¹` on `ℚ` yields an Albert isotopy that is not induced by an algebra isomorphism. -/
theorem exists_isotopy_ne_refl_rat : ∃ ι : Isotopy ℚ ℚ ℚ, ι.left ≠ ι.out := by
  let two : ℚˣ := Units.mk0 2 (by norm_num)
  refine ⟨⟨LinearEquiv.smulOfUnit two, LinearEquiv.smulOfUnit two⁻¹, LinearEquiv.refl ℚ ℚ,
    fun x y ↦ ?_⟩, fun h ↦ ?_⟩
  · change x * y = ((2 : ℚ) • x) * ((2 : ℚ)⁻¹ • y)
    simp only [smul_eq_mul]
    ring
  · have h1 := congrArg (fun e : ℚ ≃ₗ[ℚ] ℚ ↦ e 1) h
    change (2 : ℚ) • (1 : ℚ) = 1 at h1
    simp only [smul_eq_mul, mul_one] at h1
    norm_num at h1

/-- Negative witness for `AreIsotopic`: `ℚ` is not Albert isotopic to `ℚ × ℚ`, since `ℚ` is a
division ring whereas `ℚ × ℚ` has zero divisors. -/
theorem not_areIsotopic_rat_prod : ¬ AreIsotopic ℚ ℚ (ℚ × ℚ) := by
  intro h
  have hnz : NoZeroDivisors (ℚ × ℚ) :=
    (h.isDivisionRing_iff.mp isDivisionRing_rat).toIsLeftDivisionRing.toNoZeroDivisors
  have hprod : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = (0, 0) := by ext <;> simp
  rcases hnz.eq_zero_or_eq_zero_of_mul_eq_zero hprod with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

end Witnesses

end NonAssocRing

end
