module

public import PaperLib.Algebra.Dialgebra.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.NonAssoc.PreLie.Basic

/-!
# Left-Symmetric Dialgebras, Diassociative Algebras, and the Extended Loday Diagram

Theory of left-symmetric dialgebras (`LeftSymmetricDialgebraRing`),
Loday's diassociative algebras (`DiassociativeRing`), and the extended Loday diagram:
every diassociative algebra is a left-symmetric dialgebra, diagonal restriction (`dashv = vdash`)
recovers left pre-Lie and associative rings, the dialgebra commutator bracket
`x ⊣ y - y ⊢ x` yields a right Leibniz algebra, nilpotent dialgebras of index `≤ 3` are
diassociative, and both classes are closed under products, null dialgebras, quotients by
dialgebra ideals, and dialgebra equivalences.

## Main declarations
- `LeftSymmetricDialgebraRing`, `Prod.instLeftSymmetricDialgebraRing`,
  `NullDialgebra.instLeftSymmetricDialgebraRing`,
  `Submodule.Quotient.instLeftSymmetricDialgebraRing`
- `DiassociativeRing`, `DiassociativeRing.toLeftSymmetricDialgebraRing`,
  `Prod.instDiassociativeRing`, `NullDialgebra.instDiassociativeRing`,
  `Submodule.Quotient.instDiassociativeRing`
- `PreLieAsDialgebra`, `LeftPreLieRing.toLeftSymmetricDialgebraRing`,
  `LeftSymmetricDialgebraRing.toLeftPreLieRing`, `LeftSymmetricDialgebraRing.toLeftPreLieAlgebra`
- `AssocAsDialgebra`, `NonUnitalRing.toDiassociativeRing`, `DiassociativeRing.toNonUnitalRing`
- `DialgebraCommutator`, `DialgebraCommutator.instRightLeibnizRing`,
  `DialgebraCommutator.instRightLeibnizAlgebra`
- `LeftSymmetricDialgebraRing.diassociativeRingOfTripleZero`,
  `LeftSymmetricDialgebraRing.diassociativeRingOfPowerThree`,
  `LeftSymmetricDialgebraRing.leftSymmetricDialgebraRingOfEquiv`,
  `DiassociativeRing.diassociativeRingOfEquiv`, `DiassociativeRing.diassociative_iff_of_equiv`
- `DiassocWitness`, `LeftUnitVdash.not_leftSymmetricDialgebraRing`
-/

public section

universe u v

/-! ### 1. Left-symmetric dialgebras and closure properties -/

/-- A *left-symmetric dialgebra ring* (LSDA) is a dialgebra ring satisfying the four
left-symmetric dialgebra identities. -/
class LeftSymmetricDialgebraRing (A : Type*) extends DialgebraRing A where
  /-- Right inner interchange `x ⊣ (y ⊣ z) = x ⊣ (y ⊢ z)`. -/
  dashv_dashv_eq_dashv_vdash' : ∀ x y z : A, dashv x (dashv y z) = dashv x (vdash y z)
  /-- Left inner interchange `(x ⊢ y) ⊢ z = (x ⊣ y) ⊢ z`. -/
  vdash_vdash_eq_dashv_vdash' : ∀ x y z : A, vdash (vdash x y) z = vdash (dashv x y) z
  /-- Mixed left-symmetric associator identity. -/
  lsd_mixed' : ∀ x y z : A,
    dashv x (dashv y z) - dashv (dashv x y) z = vdash y (dashv x z) - dashv (vdash y x) z
  /-- Right-operation left-symmetric associator identity. -/
  lsd_vdash' : ∀ x y z : A,
    vdash x (vdash y z) - vdash (vdash x y) z = vdash y (vdash x z) - vdash (vdash y x) z

namespace LeftSymmetricDialgebraRing
section
open DialgebraRing
variable {A : Type*} [LeftSymmetricDialgebraRing A]
/-- Right inner interchange `x ⊣ (y ⊣ z) = x ⊣ (y ⊢ z)` in an LSDA. -/
theorem dashv_dashv_eq_dashv_vdash (x y z : A) : dashv x (dashv y z) = dashv x (vdash y z) :=
  dashv_dashv_eq_dashv_vdash' x y z

/-- Left inner interchange `(x ⊢ y) ⊢ z = (x ⊣ y) ⊢ z` in an LSDA. -/
theorem vdash_vdash_eq_dashv_vdash (x y z : A) : vdash (vdash x y) z = vdash (dashv x y) z :=
  vdash_vdash_eq_dashv_vdash' x y z

/-- Mixed left-symmetric associator identity in an LSDA. -/
theorem lsd_mixed (x y z : A) :
    dashv x (dashv y z) - dashv (dashv x y) z = vdash y (dashv x z) - dashv (vdash y x) z :=
  lsd_mixed' x y z

/-- Right-operation left-symmetric associator identity in an LSDA. -/
theorem lsd_vdash (x y z : A) :
    vdash x (vdash y z) - vdash (vdash x y) z = vdash y (vdash x z) - vdash (vdash y x) z :=
  lsd_vdash' x y z
end
end LeftSymmetricDialgebraRing

open LeftSymmetricDialgebraRing in
/-- Componentwise LSDA structure on `A × B`. -/
instance Prod.instLeftSymmetricDialgebraRing {A B : Type*} [LeftSymmetricDialgebraRing A]
    [LeftSymmetricDialgebraRing B] : LeftSymmetricDialgebraRing (A × B) where
  dashv_dashv_eq_dashv_vdash' _ _ _ :=
    Prod.ext (dashv_dashv_eq_dashv_vdash _ _ _) (dashv_dashv_eq_dashv_vdash _ _ _)
  vdash_vdash_eq_dashv_vdash' _ _ _ :=
    Prod.ext (vdash_vdash_eq_dashv_vdash _ _ _) (vdash_vdash_eq_dashv_vdash _ _ _)
  lsd_mixed' _ _ _ := Prod.ext (lsd_mixed _ _ _) (lsd_mixed _ _ _)
  lsd_vdash' _ _ _ := Prod.ext (lsd_vdash _ _ _) (lsd_vdash _ _ _)

/-- Every null dialgebra is an LSDA. -/
instance NullDialgebra.instLeftSymmetricDialgebraRing {A : Type*} [AddCommGroup A] :
    LeftSymmetricDialgebraRing (NullDialgebra A) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by simp
  lsd_mixed' _ _ _ := by simp
  lsd_vdash' _ _ _ := by simp

/-- Quotient of an LSDA by a two-sided dialgebra ideal is an LSDA. -/
instance Submodule.Quotient.instLeftSymmetricDialgebraRing {R A : Type*} [CommRing R]
    [LeftSymmetricDialgebraRing A] [DialgebraModule R A] (I : Submodule R A)
    [I.IsDialgebraIdeal] : LeftSymmetricDialgebraRing (A ⧸ I) where
  dashv_dashv_eq_dashv_vdash' q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_dashv, Submodule.Quotient.mk_vdash] using
      congrArg I.mkQ (LeftSymmetricDialgebraRing.dashv_dashv_eq_dashv_vdash x y z)
  vdash_vdash_eq_dashv_vdash' q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_dashv, Submodule.Quotient.mk_vdash] using
      congrArg I.mkQ (LeftSymmetricDialgebraRing.vdash_vdash_eq_dashv_vdash x y z)
  lsd_mixed' q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_dashv, Submodule.Quotient.mk_vdash, ← map_sub I.mkQ] using
      congrArg I.mkQ (LeftSymmetricDialgebraRing.lsd_mixed x y z)
  lsd_vdash' q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_vdash, ← map_sub I.mkQ] using
      congrArg I.mkQ (LeftSymmetricDialgebraRing.lsd_vdash x y z)

/-! ### 2. Diassociative rings and the inclusion into LSDA -/

/-- A *diassociative ring* (Loday's dialgebra) is a dialgebra ring satisfying Loday's five
associativity identities. -/
class DiassociativeRing (A : Type*) extends DialgebraRing A where
  /-- Associativity of `dashv`. -/
  dashv_assoc : ∀ x y z : A, dashv (dashv x y) z = dashv x (dashv y z)
  /-- Right inner interchange `x ⊣ (y ⊣ z) = x ⊣ (y ⊢ z)`. -/
  dashv_dashv_eq_dashv_vdash' : ∀ x y z : A, dashv x (dashv y z) = dashv x (vdash y z)
  /-- Mixed associativity `(x ⊢ y) ⊣ z = x ⊢ (y ⊣ z)`. -/
  vdash_dashv : ∀ x y z : A, dashv (vdash x y) z = vdash x (dashv y z)
  /-- Left inner interchange `(x ⊢ y) ⊢ z = (x ⊣ y) ⊢ z`. -/
  vdash_vdash_eq_dashv_vdash' : ∀ x y z : A, vdash (vdash x y) z = vdash (dashv x y) z
  /-- Associativity of `vdash`. -/
  vdash_assoc : ∀ x y z : A, vdash (vdash x y) z = vdash x (vdash y z)

/-- Every diassociative ring is a left-symmetric dialgebra ring. -/
instance (priority := 100) DiassociativeRing.toLeftSymmetricDialgebraRing (A : Type*)
    [DiassociativeRing A] : LeftSymmetricDialgebraRing A where
  dashv_dashv_eq_dashv_vdash' := DiassociativeRing.dashv_dashv_eq_dashv_vdash'
  vdash_vdash_eq_dashv_vdash' := DiassociativeRing.vdash_vdash_eq_dashv_vdash'
  lsd_mixed' x y z := by
    rw [DiassociativeRing.dashv_assoc x y z, DiassociativeRing.vdash_dashv y x z,
      sub_self, sub_self]
  lsd_vdash' x y z := by
    rw [DiassociativeRing.vdash_assoc x y z, DiassociativeRing.vdash_assoc y x z,
      sub_self, sub_self]

open DiassociativeRing in
/-- Componentwise diassociative ring structure on `A × B`. -/
instance Prod.instDiassociativeRing {A B : Type*} [DiassociativeRing A]
    [DiassociativeRing B] : DiassociativeRing (A × B) where
  dashv_assoc _ _ _ := Prod.ext (dashv_assoc _ _ _) (dashv_assoc _ _ _)
  dashv_dashv_eq_dashv_vdash' _ _ _ :=
    Prod.ext (dashv_dashv_eq_dashv_vdash' _ _ _) (dashv_dashv_eq_dashv_vdash' _ _ _)
  vdash_dashv _ _ _ := Prod.ext (vdash_dashv _ _ _) (vdash_dashv _ _ _)
  vdash_vdash_eq_dashv_vdash' _ _ _ :=
    Prod.ext (vdash_vdash_eq_dashv_vdash' _ _ _) (vdash_vdash_eq_dashv_vdash' _ _ _)
  vdash_assoc _ _ _ := Prod.ext (vdash_assoc _ _ _) (vdash_assoc _ _ _)

/-- Every null dialgebra is a diassociative ring. -/
instance NullDialgebra.instDiassociativeRing {A : Type*} [AddCommGroup A] :
    DiassociativeRing (NullDialgebra A) where
  dashv_assoc _ _ _ := by simp
  dashv_dashv_eq_dashv_vdash' _ _ _ := by simp
  vdash_dashv _ _ _ := by simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by simp
  vdash_assoc _ _ _ := by simp

/-- Quotient of a diassociative ring by a two-sided dialgebra ideal is diassociative. -/
instance Submodule.Quotient.instDiassociativeRing {R A : Type*} [CommRing R]
    [DiassociativeRing A] [DialgebraModule R A] (I : Submodule R A) [I.IsDialgebraIdeal] :
    DiassociativeRing (A ⧸ I) where
  dashv_assoc q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_dashv] using
      congrArg I.mkQ (DiassociativeRing.dashv_assoc x y z)
  dashv_dashv_eq_dashv_vdash' q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_dashv, Submodule.Quotient.mk_vdash] using
      congrArg I.mkQ (DiassociativeRing.dashv_dashv_eq_dashv_vdash' x y z)
  vdash_dashv q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_dashv, Submodule.Quotient.mk_vdash] using
      congrArg I.mkQ (DiassociativeRing.vdash_dashv x y z)
  vdash_vdash_eq_dashv_vdash' q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_dashv, Submodule.Quotient.mk_vdash] using
      congrArg I.mkQ (DiassociativeRing.vdash_vdash_eq_dashv_vdash' x y z)
  vdash_assoc q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simpa only [Submodule.Quotient.mk_vdash] using
      congrArg I.mkQ (DiassociativeRing.vdash_assoc x y z)

/-! ### 3. Extended Loday diagram: pre-Lie, associative, and right Leibniz bridges -/

/-- Type synonym viewing a non-associative ring `A` as a dialgebra with
`dashv = vdash = (· * ·)`. -/
@[expose] def PreLieAsDialgebra (A : Type v) : Type v := A

namespace PreLieAsDialgebra
/-- Wraps an element of `A` into `PreLieAsDialgebra A`. -/
@[expose] def of {A : Type v} (x : A) : PreLieAsDialgebra A := x

/-- Extracts the underlying element of `A` from `PreLieAsDialgebra A`. -/
@[expose] def toInner {A : Type v} (x : PreLieAsDialgebra A) : A := x

@[simp] theorem toInner_of {A : Type v} (x : A) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {A : Type v} (x : PreLieAsDialgebra A) : of (toInner x) = x := rfl

instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (PreLieAsDialgebra A) :=
  ‹Nontrivial A›

/-- Dialgebra ring structure on `PreLieAsDialgebra A` with `dashv = vdash = (· * ·)`. -/
instance instDialgebraRing {A : Type v} [NonUnitalNonAssocRing A] :
    DialgebraRing (PreLieAsDialgebra A) :=
  { toAddCommGroup := inferInstanceAs (AddCommGroup A),
    dashv := fun x y ↦ of (toInner x * toInner y), vdash := fun x y ↦ of (toInner x * toInner y),
    add_dashv := fun x y z ↦ congrArg of (add_mul (toInner x) (toInner y) (toInner z)),
    dashv_add := fun x y z ↦ congrArg of (mul_add (toInner x) (toInner y) (toInner z)),
    add_vdash := fun x y z ↦ congrArg of (add_mul (toInner x) (toInner y) (toInner z)),
    vdash_add := fun x y z ↦ congrArg of (mul_add (toInner x) (toInner y) (toInner z)) }

@[simp, grind =] theorem dashv_apply {A : Type v} [NonUnitalNonAssocRing A]
    (x y : PreLieAsDialgebra A) : toInner (DialgebraRing.dashv x y) = toInner x * toInner y := rfl

@[simp, grind =] theorem vdash_apply {A : Type v} [NonUnitalNonAssocRing A]
    (x y : PreLieAsDialgebra A) : toInner (DialgebraRing.vdash x y) = toInner x * toInner y := rfl

/-- `R`-dialgebra module structure on `PreLieAsDialgebra A`. -/
instance instDialgebraModule {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    DialgebraModule R (PreLieAsDialgebra A) :=
  { toModule := inferInstanceAs (Module R A),
    smul_dashv := fun r x y ↦ congrArg of (smul_mul_assoc r (toInner x) (toInner y)),
    dashv_smul := fun r x y ↦ congrArg of (mul_smul_comm r (toInner x) (toInner y)),
    smul_vdash := fun r x y ↦ congrArg of (smul_mul_assoc r (toInner x) (toInner y)),
    vdash_smul := fun r x y ↦ congrArg of (mul_smul_comm r (toInner x) (toInner y)) }

/-- A left pre-Lie ring `A` viewed as `PreLieAsDialgebra A` is an LSDA. -/
instance instLeftSymmetricDialgebraRing {A : Type v} [LeftPreLieRing A] :
    LeftSymmetricDialgebraRing (PreLieAsDialgebra A) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := rfl
  vdash_vdash_eq_dashv_vdash' _ _ _ := rfl
  lsd_mixed' x y z := by
    have h := congrArg Neg.neg (LeftPreLieRing.assoc_symm (toInner x) (toInner y) (toInner z))
    simp only [associator, neg_sub] at h; exact congrArg of h
  lsd_vdash' x y z := by
    have h := congrArg Neg.neg (LeftPreLieRing.assoc_symm (toInner x) (toInner y) (toInner z))
    simp only [associator, neg_sub] at h; exact congrArg of h

/-- Diagonal criterion: `PreLieAsDialgebra A` satisfies the LSDA identities iff `A` is left
pre-Lie. -/
theorem leftSymmetric_iff_assoc_symm {A : Type v} [NonUnitalNonAssocRing A] :
    (∀ x y z : PreLieAsDialgebra A,
      DialgebraRing.dashv x (DialgebraRing.dashv y z) -
          DialgebraRing.dashv (DialgebraRing.dashv x y) z =
        DialgebraRing.vdash y (DialgebraRing.dashv x z) -
          DialgebraRing.dashv (DialgebraRing.vdash y x) z) ↔
      ∀ x y z : A, associator x y z = associator y x z := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have h' := congrArg (fun w : PreLieAsDialgebra A ↦ -toInner w) (h (of x) (of y) (of z))
    change -(x * (y * z) - x * y * z) = -(y * (x * z) - y * x * z) at h'
    simpa [associator, neg_sub] using h'
  · have h' := congrArg Neg.neg (h (toInner x) (toInner y) (toInner z))
    simp only [associator, neg_sub] at h'; exact congrArg of h'
end PreLieAsDialgebra

/-- Every left pre-Lie ring yields a left-symmetric dialgebra via `PreLieAsDialgebra`. -/
@[expose, instance_reducible]
def LeftPreLieRing.toLeftSymmetricDialgebraRing (A : Type*) [LeftPreLieRing A] :
    LeftSymmetricDialgebraRing (PreLieAsDialgebra A) :=
  PreLieAsDialgebra.instLeftSymmetricDialgebraRing

/-- An LSDA whose two products coincide (`dashv = vdash`) restricts to a `LeftPreLieRing` with
multiplication `dashv`. -/
@[expose, instance_reducible]
def LeftSymmetricDialgebraRing.toLeftPreLieRing {A : Type*} [LeftSymmetricDialgebraRing A]
    (h : ∀ x y : A, DialgebraRing.dashv x y = DialgebraRing.vdash x y) :
    LeftPreLieRing A where
  mul := DialgebraRing.dashv
  left_distrib := DialgebraRing.dashv_add
  right_distrib := DialgebraRing.add_dashv
  zero_mul := DialgebraRing.zero_dashv
  mul_zero := DialgebraRing.dashv_zero
  assoc_symm' x y z := by
    have hm := congrArg Neg.neg (LeftSymmetricDialgebraRing.lsd_mixed x y z)
    change -(DialgebraRing.dashv x (DialgebraRing.dashv y z) -
        DialgebraRing.dashv (DialgebraRing.dashv x y) z) =
      -(DialgebraRing.vdash y (DialgebraRing.dashv x z) -
        DialgebraRing.dashv (DialgebraRing.vdash y x) z) at hm
    rw [neg_sub, neg_sub, ← h y (DialgebraRing.dashv x z), ← h y x] at hm
    exact hm

/-- An LSDA over `R` with equal products (`dashv = vdash`) restricts to a `LeftPreLieAlgebra R`. -/
@[expose, instance_reducible]
def LeftSymmetricDialgebraRing.toLeftPreLieAlgebra {R A : Type*} [CommRing R]
    [LeftSymmetricDialgebraRing A] [DialgebraModule R A]
    (h : ∀ x y : A, DialgebraRing.dashv x y = DialgebraRing.vdash x y) :
    @LeftPreLieAlgebra R _ A (LeftSymmetricDialgebraRing.toLeftPreLieRing h) :=
  let inst := LeftSymmetricDialgebraRing.toLeftPreLieRing h
  let smulAA : SMul A A := @instSMulOfMul A inst.toMul
  @LeftPreLieAlgebra.mk R _ A inst (inferInstanceAs (Module R A))
    (@IsScalarTower.mk R A A inferInstance smulAA inferInstance
      fun r x y ↦ DialgebraModule.smul_dashv r x y)
    (@SMulCommClass.mk R A A inferInstance smulAA
      fun r x y ↦ (DialgebraModule.dashv_smul r x y).symm)

/-- Type synonym viewing an associative non-unital ring `A` as a dialgebra with
`dashv = vdash = (· * ·)`. -/
@[expose] def AssocAsDialgebra (A : Type v) : Type v := A

namespace AssocAsDialgebra
/-- Wraps an element of `A` into `AssocAsDialgebra A`. -/
@[expose] def of {A : Type v} (x : A) : AssocAsDialgebra A := x

/-- Extracts the underlying element of `A` from `AssocAsDialgebra A`. -/
@[expose] def toInner {A : Type v} (x : AssocAsDialgebra A) : A := x

@[simp] theorem toInner_of {A : Type v} (x : A) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {A : Type v} (x : AssocAsDialgebra A) : of (toInner x) = x := rfl

instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (AssocAsDialgebra A) :=
  ‹Nontrivial A›

/-- Dialgebra ring structure on `AssocAsDialgebra A` with `dashv = vdash = (· * ·)`. -/
instance instDialgebraRing {A : Type v} [NonUnitalNonAssocRing A] :
    DialgebraRing (AssocAsDialgebra A) :=
  { toAddCommGroup := inferInstanceAs (AddCommGroup A),
    dashv := fun x y ↦ of (toInner x * toInner y), vdash := fun x y ↦ of (toInner x * toInner y),
    add_dashv := fun x y z ↦ congrArg of (add_mul (toInner x) (toInner y) (toInner z)),
    dashv_add := fun x y z ↦ congrArg of (mul_add (toInner x) (toInner y) (toInner z)),
    add_vdash := fun x y z ↦ congrArg of (add_mul (toInner x) (toInner y) (toInner z)),
    vdash_add := fun x y z ↦ congrArg of (mul_add (toInner x) (toInner y) (toInner z)) }

@[simp, grind =] theorem dashv_apply {A : Type v} [NonUnitalNonAssocRing A]
    (x y : AssocAsDialgebra A) : toInner (DialgebraRing.dashv x y) = toInner x * toInner y := rfl

@[simp, grind =] theorem vdash_apply {A : Type v} [NonUnitalNonAssocRing A]
    (x y : AssocAsDialgebra A) : toInner (DialgebraRing.vdash x y) = toInner x * toInner y := rfl

/-- `R`-dialgebra module structure on `AssocAsDialgebra A`. -/
instance instDialgebraModule {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    DialgebraModule R (AssocAsDialgebra A) :=
  { toModule := inferInstanceAs (Module R A),
    smul_dashv := fun r x y ↦ congrArg of (smul_mul_assoc r (toInner x) (toInner y)),
    dashv_smul := fun r x y ↦ congrArg of (mul_smul_comm r (toInner x) (toInner y)),
    smul_vdash := fun r x y ↦ congrArg of (smul_mul_assoc r (toInner x) (toInner y)),
    vdash_smul := fun r x y ↦ congrArg of (mul_smul_comm r (toInner x) (toInner y)) }

/-- A non-unital associative ring `A` viewed as `AssocAsDialgebra A` is diassociative. -/
instance instDiassociativeRing {A : Type v} [NonUnitalRing A] :
    DiassociativeRing (AssocAsDialgebra A) where
  dashv_assoc x y z := congrArg of (mul_assoc (toInner x) (toInner y) (toInner z))
  dashv_dashv_eq_dashv_vdash' _ _ _ := rfl
  vdash_dashv x y z := congrArg of (mul_assoc (toInner x) (toInner y) (toInner z))
  vdash_vdash_eq_dashv_vdash' _ _ _ := rfl
  vdash_assoc x y z := congrArg of (mul_assoc (toInner x) (toInner y) (toInner z))

/-- Diagonal criterion: `AssocAsDialgebra A` is associative for `dashv` iff `A` is associative. -/
theorem diassociative_iff_mul_assoc {A : Type v} [NonUnitalNonAssocRing A] :
    (∀ x y z : AssocAsDialgebra A,
      DialgebraRing.dashv (DialgebraRing.dashv x y) z =
        DialgebraRing.dashv x (DialgebraRing.dashv y z)) ↔
      ∀ x y z : A, (x * y) * z = x * (y * z) :=
  ⟨fun h x y z ↦ congrArg toInner (h (of x) (of y) (of z)),
    fun h x y z ↦ congrArg of (h (toInner x) (toInner y) (toInner z))⟩
end AssocAsDialgebra

/-- Every non-unital associative ring yields a diassociative ring via `AssocAsDialgebra`. -/
@[expose, instance_reducible]
def NonUnitalRing.toDiassociativeRing (A : Type*) [NonUnitalRing A] :
    DiassociativeRing (AssocAsDialgebra A) :=
  AssocAsDialgebra.instDiassociativeRing

/-- A diassociative ring whose two products coincide (`dashv = vdash`) restricts to a
`NonUnitalRing` with multiplication `dashv`. -/
@[expose, instance_reducible]
def DiassociativeRing.toNonUnitalRing {A : Type*} [DiassociativeRing A]
    (_h : ∀ x y : A, DialgebraRing.dashv x y = DialgebraRing.vdash x y) :
    NonUnitalRing A where
  mul := DialgebraRing.dashv
  left_distrib := DialgebraRing.dashv_add
  right_distrib := DialgebraRing.add_dashv
  zero_mul := DialgebraRing.zero_dashv
  mul_zero := DialgebraRing.dashv_zero
  mul_assoc := DiassociativeRing.dashv_assoc

/-- Type synonym equipping a dialgebra `A` with the commutator bracket
`⁅x, y⁆ = x ⊣ y - y ⊢ x`. -/
@[expose] def DialgebraCommutator (A : Type v) : Type v := A

namespace DialgebraCommutator
/-- Wraps an element of `A` into `DialgebraCommutator A`. -/
@[expose] def of {A : Type v} (x : A) : DialgebraCommutator A := x

/-- Extracts the underlying element of `A` from `DialgebraCommutator A`. -/
@[expose] def toInner {A : Type v} (x : DialgebraCommutator A) : A := x

@[simp] theorem toInner_of {A : Type v} (x : A) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {A : Type v} (x : DialgebraCommutator A) : of (toInner x) = x := rfl

instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (DialgebraCommutator A) :=
  ‹Nontrivial A›

instance instAddCommGroup {A : Type v} [AddCommGroup A] :
    AddCommGroup (DialgebraCommutator A) := inferInstanceAs (AddCommGroup A)

instance instModule {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A] :
    Module R (DialgebraCommutator A) := inferInstanceAs (Module R A)

@[simp] theorem toInner_add {A : Type v} [AddCommGroup A] (x y : DialgebraCommutator A) :
    toInner (x + y) = toInner x + toInner y := rfl

@[simp] theorem toInner_sub {A : Type v} [AddCommGroup A] (x y : DialgebraCommutator A) :
    toInner (x - y) = toInner x - toInner y := rfl

@[simp] theorem toInner_smul {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
    (r : R) (x : DialgebraCommutator A) : toInner (r • x) = r • toInner x := rfl

/-- The dialgebra commutator bracket `⁅x, y⁆ = x ⊣ y - y ⊢ x`. -/
instance instBracket {A : Type v} [DialgebraRing A] :
    Bracket (DialgebraCommutator A) (DialgebraCommutator A) :=
  ⟨fun x y ↦ of (DialgebraRing.dashv (toInner x) (toInner y) -
    DialgebraRing.vdash (toInner y) (toInner x))⟩

@[simp, grind =] theorem toInner_bracket {A : Type v} [DialgebraRing A]
    (x y : DialgebraCommutator A) :
    toInner ⁅x, y⁆ =
      DialgebraRing.dashv (toInner x) (toInner y) -
        DialgebraRing.vdash (toInner y) (toInner x) := rfl

private theorem dashv_sub {A : Type*} [DialgebraRing A] (a b c : A) :
    DialgebraRing.dashv a (b - c) = DialgebraRing.dashv a b - DialgebraRing.dashv a c := by
  rw [sub_eq_add_neg, DialgebraRing.dashv_add, DialgebraRing.dashv_neg, ← sub_eq_add_neg]

private theorem sub_dashv {A : Type*} [DialgebraRing A] (a b c : A) :
    DialgebraRing.dashv (a - b) c = DialgebraRing.dashv a c - DialgebraRing.dashv b c := by
  rw [sub_eq_add_neg, DialgebraRing.add_dashv, DialgebraRing.neg_dashv, ← sub_eq_add_neg]

private theorem vdash_sub {A : Type*} [DialgebraRing A] (a b c : A) :
    DialgebraRing.vdash a (b - c) = DialgebraRing.vdash a b - DialgebraRing.vdash a c := by
  rw [sub_eq_add_neg, DialgebraRing.vdash_add, DialgebraRing.vdash_neg, ← sub_eq_add_neg]

private theorem sub_vdash {A : Type*} [DialgebraRing A] (a b c : A) :
    DialgebraRing.vdash (a - b) c = DialgebraRing.vdash a c - DialgebraRing.vdash b c := by
  rw [sub_eq_add_neg, DialgebraRing.add_vdash, DialgebraRing.neg_vdash, ← sub_eq_add_neg]

/-- For any LSDA `A`, the commutator bracket `⁅x, y⁆ = x ⊣ y - y ⊢ x` makes `DialgebraCommutator A`
a right Leibniz ring. -/
instance instRightLeibnizRing {A : Type v} [LeftSymmetricDialgebraRing A] :
    RightLeibnizRing (DialgebraCommutator A) where
  add_lie x y z := by
    apply congrArg of; change toInner ⁅x + y, z⁆ = toInner (⁅x, z⁆ + ⁅y, z⁆)
    simp only [toInner_bracket, toInner_add, DialgebraRing.add_dashv, DialgebraRing.vdash_add]; abel
  lie_add x y z := by
    apply congrArg of; change toInner ⁅x, y + z⁆ = toInner (⁅x, y⁆ + ⁅x, z⁆)
    simp only [toInner_bracket, toInner_add, DialgebraRing.dashv_add, DialgebraRing.add_vdash]; abel
  lie_leibniz x y z := by
    apply congrArg of; change toInner ⁅x, ⁅y, z⁆⁆ = toInner (⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)
    simp only [toInner_bracket, toInner_sub, dashv_sub, sub_vdash, sub_dashv, vdash_sub]
    open LeftSymmetricDialgebraRing DialgebraRing in
    have h1 := lsd_mixed (toInner x) (toInner y) (toInner z)
    open LeftSymmetricDialgebraRing in
    have h2 := lsd_mixed (toInner x) (toInner z) (toInner y)
    open LeftSymmetricDialgebraRing in
    have h3 := lsd_vdash (toInner y) (toInner z) (toInner x)
    rw [LeftSymmetricDialgebraRing.dashv_dashv_eq_dashv_vdash (toInner x) (toInner z) (toInner y)]
      at h2
    rw [LeftSymmetricDialgebraRing.vdash_vdash_eq_dashv_vdash (toInner y) (toInner z) (toInner x)]
      at h3
    apply sub_eq_zero.mp
    open DialgebraRing in
    have hzero :
      (dashv x.toInner (dashv y.toInner z.toInner) - dashv (dashv x.toInner y.toInner) z.toInner -
        (vdash y.toInner (dashv x.toInner z.toInner) -
          dashv (vdash y.toInner x.toInner) z.toInner)) -
      (dashv x.toInner (vdash z.toInner y.toInner) - dashv (dashv x.toInner z.toInner) y.toInner -
        (vdash z.toInner (dashv x.toInner y.toInner) -
          dashv (vdash z.toInner x.toInner) y.toInner)) +
      ((vdash y.toInner (vdash z.toInner x.toInner) - vdash (dashv y.toInner z.toInner) x.toInner) -
        (vdash z.toInner (vdash y.toInner x.toInner) -
          vdash (vdash z.toInner y.toInner) x.toInner)) = 0 := by rw [h1, h2, h3]; abel
    rw [← hzero]; abel

open DialgebraModule in
/-- For any LSDA `A` over `R`, `DialgebraCommutator A` is a right Leibniz algebra over `R`. -/
instance instRightLeibnizAlgebra {R : Type u} {A : Type v} [CommRing R]
    [LeftSymmetricDialgebraRing A] [DialgebraModule R A] :
    RightLeibnizAlgebra R (DialgebraCommutator A) where
  smul_lie r x y := by
    apply congrArg of; change toInner ⁅r • x, y⁆ = toInner (r • ⁅x, y⁆)
    simp only [toInner_bracket, toInner_smul, smul_dashv, vdash_smul, smul_sub]
  lie_smul r x y := by
    apply congrArg of; change toInner ⁅x, r • y⁆ = toInner (r • ⁅x, y⁆)
    simp only [toInner_bracket, toInner_smul, dashv_smul, smul_vdash, smul_sub]
end DialgebraCommutator

/-! ### 4. Nilpotency implies diassociativity and equivalence transfer -/

namespace LeftSymmetricDialgebraRing

/-- Any dialgebra in which all triple products vanish is diassociative. -/
@[expose, instance_reducible]
def diassociativeRingOfTripleZero {A : Type*} [DialgebraRing A]
    (h1 : ∀ x y z : A, DialgebraRing.dashv (DialgebraRing.dashv x y) z = 0)
    (h2 : ∀ x y z : A, DialgebraRing.dashv x (DialgebraRing.dashv y z) = 0)
    (h3 : ∀ x y z : A, DialgebraRing.dashv x (DialgebraRing.vdash y z) = 0)
    (h4 : ∀ x y z : A, DialgebraRing.dashv (DialgebraRing.vdash x y) z = 0)
    (h5 : ∀ x y z : A, DialgebraRing.vdash x (DialgebraRing.dashv y z) = 0)
    (h6 : ∀ x y z : A, DialgebraRing.vdash (DialgebraRing.vdash x y) z = 0)
    (h7 : ∀ x y z : A, DialgebraRing.vdash (DialgebraRing.dashv x y) z = 0)
    (h8 : ∀ x y z : A, DialgebraRing.vdash x (DialgebraRing.vdash y z) = 0) :
    DiassociativeRing A where
  dashv_assoc x y z := (h1 x y z).trans (h2 x y z).symm
  dashv_dashv_eq_dashv_vdash' x y z := (h2 x y z).trans (h3 x y z).symm
  vdash_dashv x y z := (h4 x y z).trans (h5 x y z).symm
  vdash_vdash_eq_dashv_vdash' x y z := (h6 x y z).trans (h7 x y z).symm
  vdash_assoc x y z := (h6 x y z).trans (h8 x y z).symm

open DialgebraModule in
/-- Any dialgebra satisfying `power R A 3 = ⊥` is diassociative (and hence an LSDA). -/
@[expose, instance_reducible]
def diassociativeRingOfPowerThree {R A : Type*} [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] (h : power R A 3 = ⊥) : DiassociativeRing A :=
  let h1 : ∀ x : A, x ∈ power R A 1 := fun _ ↦ by rw [power_one]; exact Submodule.mem_top
  diassociativeRingOfTripleZero
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ dashv_mem_power (i := 2) (j := 1) (by omega)
      le_rfl (dashv_mem_power le_rfl le_rfl (h1 x) (h1 y)) (h1 z))
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ dashv_mem_power (i := 1) (j := 2) le_rfl
      (by omega) (h1 x) (dashv_mem_power le_rfl le_rfl (h1 y) (h1 z)))
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ dashv_mem_power (i := 1) (j := 2) le_rfl
      (by omega) (h1 x) (vdash_mem_power le_rfl le_rfl (h1 y) (h1 z)))
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ dashv_mem_power (i := 2) (j := 1) (by omega)
      le_rfl (vdash_mem_power le_rfl le_rfl (h1 x) (h1 y)) (h1 z))
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ vdash_mem_power (i := 1) (j := 2) le_rfl
      (by omega) (h1 x) (dashv_mem_power le_rfl le_rfl (h1 y) (h1 z)))
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ vdash_mem_power (i := 2) (j := 1) (by omega)
      le_rfl (vdash_mem_power le_rfl le_rfl (h1 x) (h1 y)) (h1 z))
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ vdash_mem_power (i := 2) (j := 1) (by omega)
      le_rfl (dashv_mem_power le_rfl le_rfl (h1 x) (h1 y)) (h1 z))
    (fun x y z ↦ (Submodule.mem_bot R).mp <| h ▸ vdash_mem_power (i := 1) (j := 2) le_rfl
      (by omega) (h1 x) (vdash_mem_power le_rfl le_rfl (h1 y) (h1 z)))

/-- Transfer of `LeftSymmetricDialgebraRing` along a `DialgebraEquiv`. -/
@[expose, instance_reducible]
def leftSymmetricDialgebraRingOfEquiv {R A B : Type*} [CommRing R]
    [LeftSymmetricDialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
    (e : DialgebraEquiv R A B) : LeftSymmetricDialgebraRing B where
  dashv_dashv_eq_dashv_vdash' x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, DialgebraEquiv.map_dashv,
      DialgebraEquiv.map_vdash] using dashv_dashv_eq_dashv_vdash (e.symm x) (e.symm y) (e.symm z)
  vdash_vdash_eq_dashv_vdash' x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, DialgebraEquiv.map_dashv,
      DialgebraEquiv.map_vdash] using vdash_vdash_eq_dashv_vdash (e.symm x) (e.symm y) (e.symm z)
  lsd_mixed' x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, map_sub, DialgebraEquiv.map_dashv,
      DialgebraEquiv.map_vdash] using lsd_mixed (e.symm x) (e.symm y) (e.symm z)
  lsd_vdash' x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, map_sub, DialgebraEquiv.map_vdash] using
      lsd_vdash (e.symm x) (e.symm y) (e.symm z)

end LeftSymmetricDialgebraRing

namespace DiassociativeRing

/-- Transfer of `DiassociativeRing` along a `DialgebraEquiv`. -/
@[expose, instance_reducible]
def diassociativeRingOfEquiv {R A B : Type*} [CommRing R] [DiassociativeRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
    (e : DialgebraEquiv R A B) : DiassociativeRing B where
  dashv_assoc x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, DialgebraEquiv.map_dashv] using
      dashv_assoc (e.symm x) (e.symm y) (e.symm z)
  dashv_dashv_eq_dashv_vdash' x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, DialgebraEquiv.map_dashv,
      DialgebraEquiv.map_vdash] using dashv_dashv_eq_dashv_vdash' (e.symm x) (e.symm y) (e.symm z)
  vdash_dashv x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, DialgebraEquiv.map_dashv,
      DialgebraEquiv.map_vdash] using vdash_dashv (e.symm x) (e.symm y) (e.symm z)
  vdash_vdash_eq_dashv_vdash' x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, DialgebraEquiv.map_dashv,
      DialgebraEquiv.map_vdash] using vdash_vdash_eq_dashv_vdash' (e.symm x) (e.symm y) (e.symm z)
  vdash_assoc x y z := e.symm.injective <| by
    simpa only [DialgebraEquiv.coe_toLinearEquiv, DialgebraEquiv.map_vdash] using
      vdash_assoc (e.symm x) (e.symm y) (e.symm z)

open DialgebraRing in
/-- Diassociativity is invariant under dialgebra equivalences between dialgebra rings. -/
theorem diassociative_iff_of_equiv {R A B : Type*} [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B] (e : DialgebraEquiv R A B) :
    (∀ x y z : A,
      dashv (dashv x y) z = dashv x (dashv y z) ∧ dashv x (dashv y z) = dashv x (vdash y z) ∧
      dashv (vdash x y) z = vdash x (dashv y z) ∧ vdash (vdash x y) z = vdash (dashv x y) z ∧
      vdash (vdash x y) z = vdash x (vdash y z)) ↔
    (∀ x y z : B,
      dashv (dashv x y) z = dashv x (dashv y z) ∧ dashv x (dashv y z) = dashv x (vdash y z) ∧
      dashv (vdash x y) z = vdash x (dashv y z) ∧ vdash (vdash x y) z = vdash (dashv x y) z ∧
      vdash (vdash x y) z = vdash x (vdash y z)) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rcases h (e.symm x) (e.symm y) (e.symm z) with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨e.symm.injective ?_, e.symm.injective ?_, e.symm.injective ?_,
      e.symm.injective ?_, e.symm.injective ?_⟩ <;>
      simpa only [DialgebraEquiv.coe_toLinearEquiv, e.symm.map_dashv, e.symm.map_vdash]
  · rcases h (e x) (e y) (e z) with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨e.injective ?_, e.injective ?_, e.injective ?_, e.injective ?_, e.injective ?_⟩ <;>
      simpa only [DialgebraEquiv.coe_toLinearEquiv, e.map_dashv, e.map_vdash]

end DiassociativeRing

/-! ### 5. Non-nilpotent diassociative witness and counterexample for `LeftUnitVdash` -/

/-- The 2-dimensional non-nilpotent diassociative (hence LSDA) dialgebra `S₁` over `K` on
`Fin 2 → K` with `(x ⊣ y) i = x i * y 0` and `(x ⊢ y) i = x 0 * y i`. -/
@[expose] def DiassocWitness (K : Type u) : Type u := Fin 2 → K

namespace DiassocWitness
/-- Wraps `Fin 2 → K` into `DiassocWitness K`. -/
@[expose] def of {K : Type u} (x : Fin 2 → K) : DiassocWitness K := x

/-- Extracts `Fin 2 → K` from `DiassocWitness K`. -/
@[expose] def toInner {K : Type u} (x : DiassocWitness K) : Fin 2 → K := x

@[simp] theorem toInner_of {K : Type u} (x : Fin 2 → K) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {K : Type u} (x : DiassocWitness K) : of (toInner x) = x := rfl

instance instNontrivial {K : Type u} [Nontrivial K] : Nontrivial (DiassocWitness K) :=
  inferInstanceAs (Nontrivial (Fin 2 → K))

/-- Dialgebra ring structure on `DiassocWitness K`. -/
instance instDialgebraRing {K : Type u} [CommRing K] : DialgebraRing (DiassocWitness K) :=
  { toAddCommGroup := inferInstanceAs (AddCommGroup (Fin 2 → K)),
    dashv := fun x y i ↦ toInner x i * toInner y 0,
    vdash := fun x y i ↦ toInner x 0 * toInner y i,
    add_dashv := fun x y z ↦ funext fun i ↦ add_mul (toInner x i) (toInner y i) (toInner z 0),
    dashv_add := fun x y z ↦ funext fun i ↦ mul_add (toInner x i) (toInner y 0) (toInner z 0),
    add_vdash := fun x y z ↦ funext fun i ↦ add_mul (toInner x 0) (toInner y 0) (toInner z i),
    vdash_add := fun x y z ↦ funext fun i ↦ mul_add (toInner x 0) (toInner y i) (toInner z i) }

@[simp, grind =] theorem dashv_apply {K : Type u} [CommRing K] (x y : DiassocWitness K)
    (i : Fin 2) : toInner (DialgebraRing.dashv x y) i = toInner x i * toInner y 0 := rfl

@[simp, grind =] theorem vdash_apply {K : Type u} [CommRing K] (x y : DiassocWitness K)
    (i : Fin 2) : toInner (DialgebraRing.vdash x y) i = toInner x 0 * toInner y i := rfl

@[simp] theorem toInner_zero {K : Type u} [CommRing K] : toInner (0 : DiassocWitness K) = 0 := rfl

/-- `K`-dialgebra module structure on `DiassocWitness K`. -/
instance instDialgebraModule {K : Type u} [CommRing K] : DialgebraModule K (DiassocWitness K) :=
  { toModule := inferInstanceAs (Module K (Fin 2 → K)),
    smul_dashv := fun r x y ↦ funext fun i ↦ mul_assoc r (toInner x i) (toInner y 0),
    dashv_smul := fun r x y ↦ funext fun i ↦ mul_left_comm (toInner x i) r (toInner y 0),
    smul_vdash := fun r x y ↦ funext fun i ↦ mul_assoc r (toInner x 0) (toInner y i),
    vdash_smul := fun r x y ↦ funext fun i ↦ mul_left_comm (toInner x 0) r (toInner y i) }

/-- `DiassocWitness K` is a diassociative ring (and hence an LSDA) over any `CommRing K`. -/
instance instDiassociativeRing {K : Type u} [CommRing K] :
    DiassociativeRing (DiassocWitness K) where
  dashv_assoc x y z := congrArg of <| funext fun i ↦ by
    change toInner (DialgebraRing.dashv (DialgebraRing.dashv x y) z) i =
      toInner (DialgebraRing.dashv x (DialgebraRing.dashv y z)) i; simp [mul_assoc]
  dashv_dashv_eq_dashv_vdash' x y z := congrArg of <| funext fun i ↦ by
    change toInner (DialgebraRing.dashv x (DialgebraRing.dashv y z)) i =
      toInner (DialgebraRing.dashv x (DialgebraRing.vdash y z)) i; simp
  vdash_dashv x y z := congrArg of <| funext fun i ↦ by
    change toInner (DialgebraRing.dashv (DialgebraRing.vdash x y) z) i =
      toInner (DialgebraRing.vdash x (DialgebraRing.dashv y z)) i; simp [mul_assoc]
  vdash_vdash_eq_dashv_vdash' x y z := congrArg of <| funext fun i ↦ by
    change toInner (DialgebraRing.vdash (DialgebraRing.vdash x y) z) i =
      toInner (DialgebraRing.vdash (DialgebraRing.dashv x y) z) i; simp
  vdash_assoc x y z := congrArg of <| funext fun i ↦ by
    change toInner (DialgebraRing.vdash (DialgebraRing.vdash x y) z) i =
      toInner (DialgebraRing.vdash x (DialgebraRing.vdash y z)) i; simp [mul_assoc]

/-- Over any nontrivial commutative ring `K`, `DiassocWitness K` is not nilpotent. -/
theorem not_isNilpotent {K : Type u} [CommRing K] [Nontrivial K] :
    ¬ DialgebraModule.IsNilpotent K (DiassocWitness K) := by
  rintro ⟨t, ht, hbot⟩
  let e₀ : DiassocWitness K := of ![1, 0]
  have hsq : DialgebraRing.vdash e₀ e₀ = e₀ := by
    apply congrArg of; funext i
    change toInner (DialgebraRing.vdash e₀ e₀) i = toInner e₀ i; fin_cases i <;> simp [e₀]
  have hmem : ∀ n, 1 ≤ n → e₀ ∈ DialgebraModule.power K (DiassocWitness K) n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => rw [DialgebraModule.power_one]; exact Submodule.mem_top
    | succ m ih =>
      rw [← hsq, show m + 1 + 1 = 1 + (m + 1) by omega]
      exact DialgebraModule.vdash_mem_power le_rfl (by omega)
        (by rw [DialgebraModule.power_one]; exact Submodule.mem_top) (ih (by omega))
  have h0 := congrArg (fun x : DiassocWitness K ↦ toInner x 0)
    ((Submodule.mem_bot K).mp (hbot ▸ hmem t ht))
  simp [e₀] at h0

/-- Over any nontrivial commutative ring `K`, `dashv ≠ vdash` on `DiassocWitness K`. -/
theorem dashv_ne_vdash {K : Type u} [CommRing K] [Nontrivial K] :
    (DialgebraRing.dashv : DiassocWitness K → DiassocWitness K → DiassocWitness K) ≠
      DialgebraRing.vdash := by
  intro h
  have h0 := congrArg (fun x : DiassocWitness K ↦ toInner x 1)
    (congrFun (congrFun h (of ![1, 0])) (of ![0, 1]))
  simp at h0

end DiassocWitness

/-- `LeftUnitVdash K` is not a left-symmetric dialgebra over any nontrivial commutative ring `K`
because `(e₀ ⊢ e₀) ⊢ e₀ = e₀ ≠ 0 = (e₀ ⊣ e₀) ⊢ e₀`. -/
theorem LeftUnitVdash.not_leftSymmetricDialgebraRing {K : Type u} [CommRing K] [Nontrivial K] :
    ∃ x y z : LeftUnitVdash K,
      DialgebraRing.vdash (DialgebraRing.vdash x y) z ≠
        DialgebraRing.vdash (DialgebraRing.dashv x y) z := by
  let e₀ : LeftUnitVdash K := LeftUnitVdash.of ![1, 0]
  refine ⟨e₀, e₀, e₀, fun h ↦ ?_⟩
  have h0 := congrArg (fun w : LeftUnitVdash K ↦ LeftUnitVdash.toInner w 0) h
  simp [e₀] at h0

end
