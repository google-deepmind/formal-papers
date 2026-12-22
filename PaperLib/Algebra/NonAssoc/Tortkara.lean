module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tortkara Algebras, Zinbiel Commutators, Metabelianity, and Nilpotency

Coordinate-free theory of anticommutative non-unital non-associative algebras over arbitrary
commutative rings (characteristic-free), covering Tortkara algebras, Dzhumadil'daev's Zinbiel
commutator theorem, metabelian algebras, lower central series nilpotency, isomorphism invariance
(including derivation Lie algebra `Module.finrank`), and separation witnesses.

## Main declarations

- `NonAssocAlg.IsAnticommutativeMul`, `NonAssocAlg.algJacobian`, `NonAssocAlg.IsLieAlg`,
  `NonAssocAlg.IsMalcevAlg`, `NonAssocAlg.IsTortkaraAlg`, `NonAssocAlg.IsLieAlg.isMalcevAlg`,
  `NonAssocAlg.MulBracket`, `NonAssocAlg.IsMalcevAlg.malcevRing`,
  `NonAssocAlg.IsMalcevAlg.malcevAlgebra`, `NonAssocAlg.IsLieAlg.lieRing`,
  `NonAssocAlg.IsLieAlg.lieAlgebra`, `NonAssocAlg.isMalcevAlg_malcevBracketRing`,
  `NonAssocAlg.isLieAlg_commutatorRing`
- `NonAssocAlg.IsMetabelianAlg`, `NonAssocAlg.mulSubmodule`, `NonAssocAlg.lowerCentralSubmodule`,
  `NonAssocAlg.lowerCentralSubmodule_antitone`,
  `NonAssocAlg.IsAnticommutativeMul.lowerCentralSubmodule_succ_eq_right`,
  `NonAssocAlg.IsNilpotentAlg`,
  `NonAssocAlg.isNilpotentAlg_iff_lowerCentralSubmodule_finrank_eq_bot`,
  `NonAssocAlg.IsAnticommutativeMul.finrank_lowerCentralSubmodule_one_le`,
  `NonAssocAlg.IsAnticommutativeMul.isNilpotentAlg_iff_lowerCentralSubmodule_finrank_sub_one_eq_bot`
- `NonAssocAlg.isAnticommutativeMul_iff_of_equiv`, `NonAssocAlg.isLieAlg_iff_of_equiv`,
  `NonAssocAlg.isMalcevAlg_iff_of_equiv`, `NonAssocAlg.isTortkaraAlg_iff_of_equiv`,
  `NonAssocAlg.isMetabelianAlg_iff_of_equiv`, `NonAssocAlg.lowerCentralSubmodule_map`,
  `NonAssocAlg.isNilpotentAlg_iff_of_equiv`, `NonAssocAlg.finrank_derivationLieAlgebra_congr`
- `NonAssocAlg.IsLieAlg.isTortkaraAlg_of_isMetabelianAlg`, `IsZinbielOp.algJacobian_commBracket`,
  `IsZinbielOp.tortkara_commBracket`, `IsZinbielOp.isTortkaraAlg_bilinAlg_commBracket`,
  `ZinbielAlgebra.isTortkaraAlg_bilinAlg_commBracket`
- `NonAssocAlg.heisenbergMul`, `NonAssocAlg.tortkaraNonMalcevMul`, `NonAssocAlg.lieNonTortkaraMul`
-/

@[expose] public section

namespace NonAssocAlg

/-! ### 1. Anticommutativity, Jacobian, Lie, Malcev, and Tortkara Algebras -/

section CorePredicates

/-- A multiplicative structure with `0` is *anticommutative* if `x * x = 0` for all `x`. -/
def IsAnticommutativeMul (A : Type*) [Mul A] [Zero A] : Prop := ∀ x : A, x * x = 0

theorem isAnticommutativeMul_def (A : Type*) [Mul A] [Zero A] :
    IsAnticommutativeMul A = ∀ x : A, x * x = 0 := rfl

@[simp, grind =] theorem isAnticommutativeMul_iff (A : Type*) [Mul A] [Zero A] :
    IsAnticommutativeMul A ↔ ∀ x : A, x * x = 0 := Iff.rfl

/-- Diagonal vanishing `x * x = 0` in an anticommutative multiplication. -/
theorem IsAnticommutativeMul.mul_self {A : Type*} [Mul A] [Zero A]
    (h : IsAnticommutativeMul A) (x : A) : x * x = 0 := h x

/-- Polarized anticommutativity `x * y + y * x = 0` in any anticommutative semiring. -/
theorem IsAnticommutativeMul.mul_add_swap {A : Type*} [NonUnitalNonAssocSemiring A]
    (h : IsAnticommutativeMul A) (x y : A) : x * y + y * x = 0 := by
  have hxy := h (x + y)
  rw [add_mul, mul_add, mul_add, h x, h y, zero_add, add_zero] at hxy; exact hxy

/-- Skew-symmetry `x * y = -(y * x)` in any anticommutative non-unital non-associative ring. -/
theorem IsAnticommutativeMul.mul_swap {A : Type*} [NonUnitalNonAssocRing A]
    (h : IsAnticommutativeMul A) (x y : A) : x * y = -(y * x) :=
  eq_neg_of_add_eq_zero_left (h.mul_add_swap x y)

/-- The Jacobian `J(x, y, z) = (x * y) * z + (y * z) * x + (z * x) * y` of an additive magma. -/
def algJacobian {A : Type*} [Add A] [Mul A] (x y z : A) : A :=
  (x * y) * z + (y * z) * x + (z * x) * y

theorem algJacobian_def {A : Type*} [Add A] [Mul A] :
    algJacobian (A := A) = fun x y z ↦ (x * y) * z + (y * z) * x + (z * x) * y := rfl

theorem algJacobian_apply {A : Type*} [Add A] [Mul A] (x y z : A) :
    algJacobian x y z = (x * y) * z + (y * z) * x + (z * x) * y := rfl

/-- Cyclic invariance `algJacobian y z x = algJacobian x y z`. -/
theorem algJacobian_cycle {A : Type*} [AddCommMonoid A] [Mul A] (x y z : A) :
    algJacobian y z x = algJacobian x y z := by simp only [algJacobian_apply]; abel

/-- Two-step cyclic invariance `algJacobian z x y = algJacobian x y z`. -/
theorem algJacobian_cycle_right {A : Type*} [AddCommMonoid A] [Mul A] (x y z : A) :
    algJacobian z x y = algJacobian x y z := (algJacobian_cycle z x y).symm

section SemiringJacobian
variable {A : Type*} [NonUnitalNonAssocSemiring A]
@[simp, grind =] theorem algJacobian_zero_left (y z : A) :
    algJacobian (0 : A) y z = 0 := by simp [algJacobian_apply]

@[simp, grind =] theorem algJacobian_zero_middle (x z : A) :
    algJacobian x (0 : A) z = 0 := by simp [algJacobian_apply]

@[simp, grind =] theorem algJacobian_zero_right (x y : A) :
    algJacobian x y (0 : A) = 0 := by simp [algJacobian_apply]

theorem algJacobian_add_left (x₁ x₂ y z : A) :
    algJacobian (x₁ + x₂) y z = algJacobian x₁ y z + algJacobian x₂ y z := by
  simp only [algJacobian_apply, add_mul, mul_add]; abel

theorem algJacobian_add_middle (x y₁ y₂ z : A) :
    algJacobian x (y₁ + y₂) z = algJacobian x y₁ z + algJacobian x y₂ z := by
  simp only [algJacobian_apply, add_mul, mul_add]; abel

theorem algJacobian_add_right (x y z₁ z₂ : A) :
    algJacobian x y (z₁ + z₂) = algJacobian x y z₁ + algJacobian x y z₂ := by
  simp only [algJacobian_apply, add_mul, mul_add]; abel
end SemiringJacobian

section ScalarJacobian
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
@[simp, grind =] theorem algJacobian_smul_left (r : R) (x y z : A) :
    algJacobian (r • x) y z = r • algJacobian x y z := by
  simp only [algJacobian_apply, smul_mul_assoc, mul_smul_comm, smul_add]

@[simp, grind =] theorem algJacobian_smul_middle (r : R) (x y z : A) :
    algJacobian x (r • y) z = r • algJacobian x y z := by
  simp only [algJacobian_apply, smul_mul_assoc, mul_smul_comm, smul_add]

@[simp, grind =] theorem algJacobian_smul_right (r : R) (x y z : A) :
    algJacobian x y (r • z) = r • algJacobian x y z := by
  simp only [algJacobian_apply, smul_mul_assoc, mul_smul_comm, smul_add]
end ScalarJacobian

section RingJacobian
variable {A : Type*} [NonUnitalNonAssocRing A]
@[simp, grind =] theorem algJacobian_neg_left (x y z : A) :
    algJacobian (-x) y z = -algJacobian x y z := by
  simp only [algJacobian_apply, neg_mul, mul_neg]; abel

@[simp, grind =] theorem algJacobian_neg_middle (x y z : A) :
    algJacobian x (-y) z = -algJacobian x y z := by
  simp only [algJacobian_apply, neg_mul, mul_neg]; abel

@[simp, grind =] theorem algJacobian_neg_right (x y z : A) :
    algJacobian x y (-z) = -algJacobian x y z := by
  simp only [algJacobian_apply, neg_mul, mul_neg]; abel

/-- Swapping the first two arguments negates `algJacobian` in any anticommutative algebra. -/
theorem IsAnticommutativeMul.algJacobian_swap_left (h : IsAnticommutativeMul A) (x y z : A) :
    algJacobian y x z = -algJacobian x y z := by
  simp only [algJacobian_apply]
  rw [h.mul_swap y x, neg_mul, h.mul_swap x z, neg_mul, h.mul_swap z y, neg_mul]; abel

/-- Swapping the last two arguments negates `algJacobian` in any anticommutative algebra. -/
theorem IsAnticommutativeMul.algJacobian_swap_right (h : IsAnticommutativeMul A) (x y z : A) :
    algJacobian x z y = -algJacobian x y z :=
  (algJacobian_cycle x z y).symm.trans <|
    (h.algJacobian_swap_left y z x).trans (congrArg Neg.neg (algJacobian_cycle x y z))

/-- Swapping the outer arguments negates `algJacobian` in any anticommutative algebra. -/
theorem IsAnticommutativeMul.algJacobian_swap_outer (h : IsAnticommutativeMul A) (x y z : A) :
    algJacobian z y x = -algJacobian x y z :=
  (algJacobian_cycle_right y x z).trans (h.algJacobian_swap_left x y z)

/-- Alternating law `algJacobian x x y = 0` in any anticommutative algebra. -/
theorem IsAnticommutativeMul.algJacobian_self_left (h : IsAnticommutativeMul A) (x y : A) :
    algJacobian x x y = 0 := by
  rw [algJacobian_apply, h x, zero_mul, zero_add, h.mul_swap y x, neg_mul, add_neg_cancel]

/-- Alternating law `algJacobian x y x = 0` in any anticommutative algebra. -/
theorem IsAnticommutativeMul.algJacobian_self_outer (h : IsAnticommutativeMul A) (x y : A) :
    algJacobian x y x = 0 := by rw [algJacobian_cycle x x y, h.algJacobian_self_left]

/-- Alternating law `algJacobian y x x = 0` in any anticommutative algebra. -/
theorem IsAnticommutativeMul.algJacobian_self_right (h : IsAnticommutativeMul A) (y x : A) :
    algJacobian y x x = 0 := by rw [← algJacobian_cycle y x x, h.algJacobian_self_left]
end RingJacobian

/-- A non-unital non-associative ring `A` is a *Lie algebra* if its multiplication is
anticommutative and satisfies `algJacobian x y z = 0`. -/
def IsLieAlg (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  IsAnticommutativeMul A ∧ ∀ x y z : A, algJacobian x y z = 0

theorem isLieAlg_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsLieAlg A = (IsAnticommutativeMul A ∧ ∀ x y z : A, algJacobian x y z = 0) := rfl

@[simp, grind =] theorem isLieAlg_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsLieAlg A ↔ IsAnticommutativeMul A ∧ ∀ x y z : A, algJacobian x y z = 0 := Iff.rfl

/-- A non-unital non-associative ring `A` is a *Malcev algebra* if its multiplication is
anticommutative and satisfies `algJacobian x y (x * z) = algJacobian x y z * x`. -/
def IsMalcevAlg (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  IsAnticommutativeMul A ∧ ∀ x y z : A, algJacobian x y (x * z) = algJacobian x y z * x

theorem isMalcevAlg_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsMalcevAlg A =
      (IsAnticommutativeMul A ∧ ∀ x y z : A, algJacobian x y (x * z) = algJacobian x y z * x) := rfl

@[simp, grind =] theorem isMalcevAlg_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsMalcevAlg A ↔
      IsAnticommutativeMul A ∧ ∀ x y z : A, algJacobian x y (x * z) = algJacobian x y z * x :=
  Iff.rfl

/-- A non-unital non-associative ring `A` is a *Tortkara algebra* if its multiplication is
anticommutative and satisfies `(a * b) * (c * b) = algJacobian a b c * b`. -/
def IsTortkaraAlg (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  IsAnticommutativeMul A ∧ ∀ a b c : A, (a * b) * (c * b) = algJacobian a b c * b

theorem isTortkaraAlg_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsTortkaraAlg A =
      (IsAnticommutativeMul A ∧ ∀ a b c : A, (a * b) * (c * b) = algJacobian a b c * b) := rfl

@[simp, grind =] theorem isTortkaraAlg_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsTortkaraAlg A ↔
      IsAnticommutativeMul A ∧ ∀ a b c : A, (a * b) * (c * b) = algJacobian a b c * b := Iff.rfl

/-- Every Lie algebra is a Malcev algebra. -/
theorem IsLieAlg.isMalcevAlg {A : Type*} [NonUnitalNonAssocRing A] (h : IsLieAlg A) :
    IsMalcevAlg A := ⟨h.1, fun x y z ↦ by rw [h.2 x y (x * z), h.2 x y z, zero_mul]⟩

end CorePredicates

/-! ### 2. Canonical Bridges with `MalcevRing`, `MalcevAlgebra`, `LieRing`, and `LieAlgebra` -/

section MalcevAndLieBridges

/-- Type synonym viewing a `NonUnitalNonAssocRing A` as an additive group equipped with bracket
`⁅x, y⁆ = x * y`, avoiding any `Bracket` diamond with `Ring.instBracket`. -/
def MulBracket (A : Type*) : Type _ := A

namespace MulBracket
/-- Wraps an element of `A` into `MulBracket A`. -/
def of {A : Type*} (x : A) : MulBracket A := x

/-- Unwraps an element of `MulBracket A` back to `A`. -/
def val {A : Type*} (x : MulBracket A) : A := x

@[simp, grind =] theorem val_of {A : Type*} (x : A) : val (of x) = x := rfl

@[simp, grind =] theorem of_val {A : Type*} (x : MulBracket A) : of (val x) = x := rfl

/-- Underlying `AddCommGroup` structure on `MulBracket A`. -/
instance instAddCommGroup {A : Type*} [NonUnitalNonAssocRing A] :
    AddCommGroup (MulBracket A) := inferInstanceAs (AddCommGroup A)

/-- Binary bracket `⁅x, y⁆ = x * y` on `MulBracket A`. -/
instance instBracket {A : Type*} [NonUnitalNonAssocRing A] :
    Bracket (MulBracket A) (MulBracket A) := ⟨fun x y ↦ of (val x * val y)⟩

/-- Underlying `Module R` structure on `MulBracket A`. -/
instance instModule {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    Module R (MulBracket A) := inferInstanceAs (Module R A)

@[simp, grind =] theorem lie_val {A : Type*} [NonUnitalNonAssocRing A] (x y : MulBracket A) :
    val ⁅x, y⁆ = val x * val y := rfl

@[simp, grind =] theorem malcevJacobian_val {A : Type*} [NonUnitalNonAssocRing A]
    (x y z : MulBracket A) : val (malcevJacobian x y z) = algJacobian (val x) (val y) (val z) :=
  rfl
end MulBracket

/-- Every `NonUnitalNonAssocRing` satisfying `IsMalcevAlg` yields a `MalcevRing (MulBracket A)`. -/
@[instance_reducible]
def IsMalcevAlg.malcevRing {A : Type*} [NonUnitalNonAssocRing A] (h : IsMalcevAlg A) :
    MalcevRing (MulBracket A) where
  add_lie x y z := add_mul (MulBracket.val x) (MulBracket.val y) (MulBracket.val z)
  lie_add x y z := mul_add (MulBracket.val x) (MulBracket.val y) (MulBracket.val z)
  lie_self x := h.1 (MulBracket.val x)
  malcev_jacobi x y z := h.2 (MulBracket.val x) (MulBracket.val y) (MulBracket.val z)

/-- Every `R`-algebra satisfying `IsMalcevAlg` yields a `MalcevAlgebra R (MulBracket A)`. -/
@[instance_reducible]
def IsMalcevAlg.malcevAlgebra {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (h : IsMalcevAlg A) :
    @MalcevAlgebra R (MulBracket A) _ h.malcevRing :=
  let _ : MalcevRing (MulBracket A) := h.malcevRing
  { toModule := MulBracket.instModule
    smul_lie := fun r x y ↦ smul_mul_assoc r (MulBracket.val x) (MulBracket.val y)
    lie_smul := fun r x y ↦ mul_smul_comm r (MulBracket.val x) (MulBracket.val y) }

/-- Every `NonUnitalNonAssocRing` satisfying `IsLieAlg` yields a `LieRing (MulBracket A)`. -/
@[instance_reducible]
def IsLieAlg.lieRing {A : Type*} [NonUnitalNonAssocRing A] (h : IsLieAlg A) :
    LieRing (MulBracket A) :=
  @MalcevRing.toLieRingOfJacobianEqZero (MulBracket A) h.isMalcevAlg.malcevRing fun x y z ↦
    h.2 (MulBracket.val x) (MulBracket.val y) (MulBracket.val z)

/-- Every `R`-algebra satisfying `IsLieAlg` yields a `LieAlgebra R (MulBracket A)`. -/
@[instance_reducible]
def IsLieAlg.lieAlgebra {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (h : IsLieAlg A) :
    @LieAlgebra R (MulBracket A) _ h.lieRing :=
  @MalcevAlgebra.toLieAlgebraOfJacobianEqZero R (MulBracket A) _ h.isMalcevAlg.malcevRing
    h.isMalcevAlg.malcevAlgebra fun x y z ↦
      h.2 (MulBracket.val x) (MulBracket.val y) (MulBracket.val z)

@[simp, grind =] theorem algJacobian_malcevBracketRing {M : Type*} [MalcevRing M]
    (x y z : MalcevBracketRing M) :
    algJacobian x y z =
      MalcevBracketRing.of (malcevJacobian x.toMalcev y.toMalcev z.toMalcev) := rfl

/-- Conversely, `MalcevBracketRing M` of any `MalcevRing M` satisfies `IsMalcevAlg`. -/
theorem isMalcevAlg_malcevBracketRing (M : Type*) [MalcevRing M] :
    IsMalcevAlg (MalcevBracketRing M) :=
  ⟨fun x ↦ by rw [MalcevBracketRing.mul_def, MalcevRing.lie_self]; rfl,
    fun x y z ↦ by
      rw [MalcevBracketRing.mul_def, algJacobian_malcevBracketRing, MalcevBracketRing.toMalcev_of,
        MalcevRing.malcev_jacobi_eq, algJacobian_malcevBracketRing, MalcevBracketRing.mul_def,
        MalcevBracketRing.toMalcev_of]⟩

/-- The commutator ring `CommutatorRing L` of any `LieRing L` satisfies `IsLieAlg`. -/
theorem isLieAlg_commutatorRing (L : Type*) [LieRing L] : IsLieAlg (CommutatorRing L) :=
  ⟨fun x ↦ lie_self x, fun x y z ↦ LieRing.malcevJacobian_eq_zero x y z⟩

end MalcevAndLieBridges

/-! ### 3. Metabelianity, Product Submodules, Lower Central Series, and Nilpotency -/

section MetabelianAndNilpotency

/-- A multiplicative structure with `0` is *metabelian* if `(x * y) * (z * w) = 0`. -/
def IsMetabelianAlg (A : Type*) [Mul A] [Zero A] : Prop :=
  ∀ x y z w : A, (x * y) * (z * w) = 0

theorem isMetabelianAlg_def (A : Type*) [Mul A] [Zero A] :
    IsMetabelianAlg A = ∀ x y z w : A, (x * y) * (z * w) = 0 := rfl

@[simp, grind =] theorem isMetabelianAlg_iff (A : Type*) [Mul A] [Zero A] :
    IsMetabelianAlg A ↔ ∀ x y z w : A, (x * y) * (z * w) = 0 := Iff.rfl

section SubmoduleProduct
variable (R : Type*) [CommSemiring R] {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]

/-- The `R`-submodule `I * J` spanned by all products `x * y` with `x ∈ I` and `y ∈ J`. -/
def mulSubmodule (I J : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y}

theorem mulSubmodule_def (I J : Submodule R A) :
    mulSubmodule R I J = Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y} := rfl
variable {R}

/-- Every product `x * y` with `x ∈ I` and `y ∈ J` belongs to `mulSubmodule R I J`. -/
theorem mul_mem_mulSubmodule {I J : Submodule R A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ mulSubmodule R I J := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- `mulSubmodule R I J ≤ K` iff every product `x * y` (`x ∈ I`, `y ∈ J`) lies in `K`. -/
theorem mulSubmodule_le_iff {I J K : Submodule R A} :
    mulSubmodule R I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K := by
  rw [mulSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

/-- Monotonicity of `mulSubmodule` in both arguments. -/
theorem mulSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R A} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    mulSubmodule R I₁ J₁ ≤ mulSubmodule R I₂ J₂ :=
  mulSubmodule_le_iff.mpr fun _ hx _ hy ↦ mul_mem_mulSubmodule (hI hx) (hJ hy)

@[simp, grind =] theorem mulSubmodule_bot_left (J : Submodule R A) :
    mulSubmodule R (⊥ : Submodule R A) J = ⊥ :=
  le_antisymm (mulSubmodule_le_iff.mpr fun x hx _ _ ↦ by
    rw [(Submodule.mem_bot R).mp hx, zero_mul]; exact Submodule.zero_mem ⊥) bot_le

@[simp, grind =] theorem mulSubmodule_bot_right (I : Submodule R A) :
    mulSubmodule R I (⊥ : Submodule R A) = ⊥ :=
  le_antisymm (mulSubmodule_le_iff.mpr fun _ _ y hy ↦ by
    rw [(Submodule.mem_bot R).mp hy, mul_zero]; exact Submodule.zero_mem ⊥) bot_le

/-- `mulSubmodule R I J = ⊥` iff `I` and `J` multiply identically to `0`. -/
theorem mulSubmodule_eq_bot_iff {I J : Submodule R A} :
    mulSubmodule R I J = ⊥ ↔ ∀ x ∈ I, ∀ y ∈ J, x * y = 0 := by
  rw [← le_bot_iff, mulSubmodule_le_iff]; simp only [Submodule.mem_bot]

/-- A non-unital non-associative `R`-algebra is metabelian iff `(A * A) * (A * A) = ⊥`. -/
theorem isMetabelianAlg_iff_mulSubmodule_top_eq_bot [IsScalarTower R A A] [SMulCommClass R A A] :
    IsMetabelianAlg A ↔
      mulSubmodule R (mulSubmodule R (⊤ : Submodule R A) ⊤) (mulSubmodule R ⊤ ⊤) = ⊥ := by
  rw [isMetabelianAlg_iff, mulSubmodule_eq_bot_iff]
  refine ⟨fun h u hu v hv ↦ ?_, fun h x y z w ↦ h (x * y)
    (mul_mem_mulSubmodule trivial trivial) (z * w) (mul_mem_mulSubmodule trivial trivial)⟩
  have hgen : ∀ a b : A, (a * b) * v = 0 := fun a b ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ (a * b) * w = 0) ?_ (mul_zero _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
      (fun _ _ _ hw ↦ by rw [mul_smul_comm, hw, smul_zero]) hv
    rintro _ ⟨z, _, w, _, rfl⟩; exact h a b z w
  refine Submodule.span_induction (p := fun w _ ↦ w * v = 0) ?_ (zero_mul _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    (fun _ _ _ hu' ↦ by rw [smul_mul_assoc, hu', smul_zero]) hu
  rintro _ ⟨a, _, b, _, rfl⟩; exact hgen a b
end SubmoduleProduct

/-- In an anticommutative algebra, `mulSubmodule R I J = mulSubmodule R J I`. -/
theorem IsAnticommutativeMul.mulSubmodule_comm {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (h : IsAnticommutativeMul A) (I J : Submodule R A) :
    mulSubmodule R I J = mulSubmodule R J I := by
  refine le_antisymm ?_ ?_ <;>
    exact mulSubmodule_le_iff.mpr fun x hx y hy ↦ by
      rw [h.mul_swap x y]; exact neg_mem (mul_mem_mulSubmodule hy hx)

section LowerCentral
variable (R : Type*) [CommSemiring R] (A : Type*) [NonUnitalNonAssocSemiring A] [Module R A]

/-- The lower central series of a non-unital non-associative `R`-algebra `A`:
`L 0 = ⊤` and `L (k + 1) = (L k * ⊤) ⊔ (⊤ * L k)`. -/
def lowerCentralSubmodule : ℕ → Submodule R A
  | 0 => ⊤
  | k + 1 =>
      mulSubmodule R (lowerCentralSubmodule k) ⊤ ⊔ mulSubmodule R ⊤ (lowerCentralSubmodule k)

@[simp, grind =] theorem lowerCentralSubmodule_zero : lowerCentralSubmodule R A 0 = ⊤ := rfl

theorem lowerCentralSubmodule_succ (k : ℕ) :
    lowerCentralSubmodule R A (k + 1) =
      mulSubmodule R (lowerCentralSubmodule R A k) ⊤ ⊔
        mulSubmodule R ⊤ (lowerCentralSubmodule R A k) := rfl

/-- Each term of the lower central series is contained in the previous one. -/
theorem lowerCentralSubmodule_succ_le (k : ℕ) :
    lowerCentralSubmodule R A (k + 1) ≤ lowerCentralSubmodule R A k := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
      rw [lowerCentralSubmodule_succ, lowerCentralSubmodule_succ]
      exact sup_le_sup (mulSubmodule_mono ih le_rfl) (mulSubmodule_mono le_rfl ih)

/-- The lower central series `k ↦ lowerCentralSubmodule R A k` is antitone. -/
theorem lowerCentralSubmodule_antitone : Antitone (lowerCentralSubmodule R A) :=
  antitone_nat_of_succ_le (lowerCentralSubmodule_succ_le R A)

/-- Once the lower central series reaches `⊥`, it remains `⊥` at all larger indices. -/
theorem lowerCentralSubmodule_eq_bot_of_le {m n : ℕ} (hmn : m ≤ n)
    (hm : lowerCentralSubmodule R A m = ⊥) : lowerCentralSubmodule R A n = ⊥ :=
  le_bot_iff.mp ((lowerCentralSubmodule_antitone R A hmn).trans hm.le)

/-- If two consecutive terms of the lower central series coincide, the series stabilizes. -/
theorem lowerCentralSubmodule_eq_of_eq_succ {k : ℕ}
    (hk : lowerCentralSubmodule R A (k + 1) = lowerCentralSubmodule R A k) :
    ∀ m : ℕ, k ≤ m → lowerCentralSubmodule R A m = lowerCentralSubmodule R A k := by
  intro m hm
  induction m with
  | zero => rw [Nat.le_zero.mp hm]
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · rw [lowerCentralSubmodule_succ, ih (Nat.le_of_lt_succ hlt), ← lowerCentralSubmodule_succ,
          hk]

/-- A non-unital non-associative `R`-algebra `A` is *nilpotent* if its lower central series
reaches `⊥` in finitely many steps. -/
def IsNilpotentAlg : Prop := ∃ m : ℕ, lowerCentralSubmodule R A m = ⊥

theorem isNilpotentAlg_def :
    IsNilpotentAlg R A = ∃ m : ℕ, lowerCentralSubmodule R A m = ⊥ := rfl

@[simp, grind =] theorem isNilpotentAlg_iff :
    IsNilpotentAlg R A ↔ ∃ m : ℕ, lowerCentralSubmodule R A m = ⊥ := Iff.rfl
end LowerCentral

section AnticommutativeLowerCentral
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- In an anticommutative algebra, `lowerCentralSubmodule R A (k + 1) = L k * ⊤`. -/
theorem IsAnticommutativeMul.lowerCentralSubmodule_succ_eq_right
    (h : IsAnticommutativeMul A) (k : ℕ) :
    lowerCentralSubmodule R A (k + 1) = mulSubmodule R (lowerCentralSubmodule R A k) ⊤ := by
  rw [lowerCentralSubmodule_succ, h.mulSubmodule_comm ⊤ (lowerCentralSubmodule R A k), sup_idem]

/-- In an anticommutative algebra, `lowerCentralSubmodule R A (k + 1) = ⊤ * L k`. -/
theorem IsAnticommutativeMul.lowerCentralSubmodule_succ_eq_left
    (h : IsAnticommutativeMul A) (k : ℕ) :
    lowerCentralSubmodule R A (k + 1) = mulSubmodule R ⊤ (lowerCentralSubmodule R A k) := by
  rw [h.lowerCentralSubmodule_succ_eq_right, h.mulSubmodule_comm]
end AnticommutativeLowerCentral

/-- A finite-dimensional non-unital non-associative algebra over a field `K` is nilpotent if and
only if its lower central series reaches `⊥` at step `Module.finrank K A`. -/
theorem isNilpotentAlg_iff_lowerCentralSubmodule_finrank_eq_bot {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [Module.Finite K A] :
    IsNilpotentAlg K A ↔ lowerCentralSubmodule K A (Module.finrank K A) = ⊥ := by
  refine ⟨?_, fun h ↦ ⟨Module.finrank K A, h⟩⟩
  rintro ⟨m, hm⟩; by_contra hne
  set n := Module.finrank K A
  have hbound : ∀ k : ℕ, k ≤ n → Module.finrank K (lowerCentralSubmodule K A k) + k ≤ n := by
    intro k hk
    induction k with
    | zero => rw [lowerCentralSubmodule_zero, add_zero, finrank_top]
    | succ k ih =>
        have hk' : k ≤ n := Nat.le_of_succ_le hk
        have hstep : lowerCentralSubmodule K A (k + 1) < lowerCentralSubmodule K A k := by
          refine lt_of_le_of_ne (lowerCentralSubmodule_succ_le K A k) fun heq ↦ hne ?_
          have hbot_k : lowerCentralSubmodule K A k = ⊥ :=
            (lowerCentralSubmodule_eq_of_eq_succ K A heq (max k m) (le_max_left k m)).symm.trans
              (lowerCentralSubmodule_eq_bot_of_le K A (le_max_right k m) hm)
          exact lowerCentralSubmodule_eq_bot_of_le K A hk' hbot_k
        have hlt := Submodule.finrank_lt_finrank_of_lt hstep
        have hih := ih hk'; omega
  exact hne (Submodule.finrank_eq_zero.mp (by have := hbound n le_rfl; omega))

/-- In a finite-dimensional nilpotent anticommutative algebra `A` over a field `K` with
`2 ≤ Module.finrank K A`, the derived submodule `A * A = lowerCentralSubmodule K A 1` has
codimension at least `2` (`Module.finrank K (lowerCentralSubmodule K A 1) + 2 ≤
Module.finrank K A`). -/
theorem IsAnticommutativeMul.finrank_lowerCentralSubmodule_one_le {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [Module.Finite K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (h : IsAnticommutativeMul A) (hnil : IsNilpotentAlg K A) (hn : 2 ≤ Module.finrank K A) :
    Module.finrank K (lowerCentralSubmodule K A 1) + 2 ≤ Module.finrank K A := by
  by_contra hlt
  obtain ⟨m, hm⟩ := hnil
  set L1 := lowerCentralSubmodule K A 1
  set n := Module.finrank K A
  have hle : Module.finrank K L1 ≤ n := Submodule.finrank_le L1
  have hcases : Module.finrank K L1 = n ∨ Module.finrank K L1 + 1 = n := by omega
  rcases hcases with htop | hcodim1
  · have h10 : lowerCentralSubmodule K A 1 = lowerCentralSubmodule K A 0 :=
      Submodule.eq_top_of_finrank_eq htop
    have hbot : (⊤ : Submodule K A) = ⊥ :=
      (lowerCentralSubmodule_eq_of_eq_succ K A h10 m (Nat.zero_le m)).symm.trans hm
    have h0 : Module.finrank K A = 0 := by rw [← finrank_top K A, hbot, finrank_bot]
    omega
  · have hne_top : L1 ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hcodim1; omega
    obtain ⟨e, he⟩ : ∃ e : A, e ∉ L1 := by
      by_contra hall
      exact hne_top (Submodule.eq_top_iff'.mpr fun x ↦
        Classical.byContradiction fun hx ↦ hall ⟨x, hx⟩)
    set S : Submodule K A := L1 ⊔ Submodule.span K ({e} : Set A)
    have hlt_sup : L1 < S :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        he (heq.symm ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton e)))
    have hfin_sup : Module.finrank K S = n := by
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt_sup
      have h2 := Submodule.finrank_le S
      omega
    have hsup_top : S = ⊤ := Submodule.eq_top_of_finrank_eq hfin_sup
    have hdecomp : ∀ x : A, ∃ u ∈ L1, ∃ a : K, u + a • e = x := by
      intro x
      have hx : x ∈ S := hsup_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
      exact ⟨u, hu, a, rfl⟩
    have hL1_le_L2 : L1 ≤ lowerCentralSubmodule K A 2 := by
      change lowerCentralSubmodule K A 1 ≤ lowerCentralSubmodule K A 2
      rw [h.lowerCentralSubmodule_succ_eq_right 0, lowerCentralSubmodule_zero, mulSubmodule_le_iff]
      intro x _ y _
      rcases hdecomp x with ⟨u, hu, a, rfl⟩
      rcases hdecomp y with ⟨v, hv, b, rfl⟩
      have hee : (a • e) * (b • e) = 0 := by
        rw [smul_mul_assoc, mul_smul_comm, h e, smul_zero, smul_zero]
      rw [add_mul, mul_add, mul_add, hee, add_zero, lowerCentralSubmodule_succ K A 1]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.mem_sup_left (mul_mem_mulSubmodule hu Submodule.mem_top)
      · exact Submodule.mem_sup_left (mul_mem_mulSubmodule hu Submodule.mem_top)
      · exact Submodule.mem_sup_right (mul_mem_mulSubmodule Submodule.mem_top hv)
    have h21 : lowerCentralSubmodule K A 2 = lowerCentralSubmodule K A 1 :=
      le_antisymm (lowerCentralSubmodule_succ_le K A 1) hL1_le_L2
    have hL1_bot : L1 = ⊥ :=
      (lowerCentralSubmodule_eq_of_eq_succ K A h21 (max 1 m) (le_max_left 1 m)).symm.trans
        (lowerCentralSubmodule_eq_bot_of_le K A (le_max_right 1 m) hm)
    rw [hL1_bot, finrank_bot] at hcodim1
    omega

/-- A finite-dimensional anticommutative algebra `A` over a field `K` with `2 ≤ Module.finrank K A`
is nilpotent if and only if its lower central series reaches `⊥` at step `Module.finrank K A - 1`.
-/
theorem IsAnticommutativeMul.isNilpotentAlg_iff_lowerCentralSubmodule_finrank_sub_one_eq_bot
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [Module.Finite K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (h : IsAnticommutativeMul A) (hn : 2 ≤ Module.finrank K A) :
    IsNilpotentAlg K A ↔ lowerCentralSubmodule K A (Module.finrank K A - 1) = ⊥ := by
  refine ⟨?_, fun hbot ↦ ⟨Module.finrank K A - 1, hbot⟩⟩
  intro hnil
  obtain ⟨m, hm⟩ := hnil
  by_contra hne
  set n := Module.finrank K A
  have hbound : ∀ j : ℕ, j + 1 ≤ n - 1 →
      Module.finrank K (lowerCentralSubmodule K A (j + 1)) + (j + 2) ≤ n := by
    intro j hj
    induction j with
    | zero => exact h.finrank_lowerCentralSubmodule_one_le ⟨m, hm⟩ hn
    | succ j ih =>
        have hj' : j + 1 ≤ n - 1 := Nat.le_of_succ_le hj
        have hstep :
            lowerCentralSubmodule K A (j + 1 + 1) < lowerCentralSubmodule K A (j + 1) := by
          refine lt_of_le_of_ne (lowerCentralSubmodule_succ_le K A (j + 1)) fun heq ↦ hne ?_
          have hbot_j : lowerCentralSubmodule K A (j + 1) = ⊥ :=
            (lowerCentralSubmodule_eq_of_eq_succ K A heq (max (j + 1) m)
              (le_max_left (j + 1) m)).symm.trans
              (lowerCentralSubmodule_eq_bot_of_le K A (le_max_right (j + 1) m) hm)
          exact lowerCentralSubmodule_eq_bot_of_le K A hj' hbot_j
        have hlt := Submodule.finrank_lt_finrank_of_lt hstep
        have hih := ih hj'
        omega
  have hfin0 : Module.finrank K (lowerCentralSubmodule K A (n - 1)) = 0 := by
    have hspec := hbound (n - 2) (by omega)
    have heq : n - 2 + 1 = n - 1 := by omega
    rw [heq] at hspec
    omega
  exact hne (Submodule.finrank_eq_zero.mp hfin0)

end MetabelianAndNilpotency

/-! ### 4. Isomorphism Invariance and Derivation Lie Algebra Dimension -/

section EquivInvariance

section RingEquivInvariance
variable {A B F : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [EquivLike F A B] [RingEquivClass F A B]

/-- Any ring equivalence preserves `algJacobian`. -/
theorem map_algJacobian (e : F) (x y z : A) :
    e (algJacobian x y z) = algJacobian (e x) (e y) (e z) := by
  simp only [algJacobian_apply, map_add, map_mul]

/-- Anticommutativity is invariant under ring equivalences (including `NonUnitalAlgEquiv`). -/
theorem isAnticommutativeMul_iff_of_equiv (e : F) :
    IsAnticommutativeMul A ↔ IsAnticommutativeMul B := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ EquivLike.injective e ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e y; rw [← map_mul, h x, map_zero]
  · rw [map_mul, h (e x), map_zero]

/-- The Lie algebra predicate is invariant under ring equivalences. -/
theorem isLieAlg_iff_of_equiv (e : F) : IsLieAlg A ↔ IsLieAlg B := by
  rw [isLieAlg_iff, isLieAlg_iff, isAnticommutativeMul_iff_of_equiv e]
  refine and_congr_right fun _ ↦ ⟨fun h x y z ↦ ?_, fun h x y z ↦ EquivLike.injective e ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x; obtain ⟨y, rfl⟩ := EquivLike.surjective e y
    obtain ⟨z, rfl⟩ := EquivLike.surjective e z; rw [← map_algJacobian e, h x y z, map_zero]
  · rw [map_algJacobian e, h (e x) (e y) (e z), map_zero]

/-- The Malcev algebra predicate is invariant under ring equivalences. -/
theorem isMalcevAlg_iff_of_equiv (e : F) : IsMalcevAlg A ↔ IsMalcevAlg B := by
  rw [isMalcevAlg_iff, isMalcevAlg_iff, isAnticommutativeMul_iff_of_equiv e]
  refine and_congr_right fun _ ↦ ⟨fun h x y z ↦ ?_, fun h x y z ↦ EquivLike.injective e ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x; obtain ⟨y, rfl⟩ := EquivLike.surjective e y
    obtain ⟨z, rfl⟩ := EquivLike.surjective e z
    rw [← map_mul, ← map_algJacobian e, h x y z, map_mul, map_algJacobian e]
  · rw [map_algJacobian e, map_mul, h (e x) (e y) (e z), ← map_algJacobian e, ← map_mul]

/-- The Tortkara algebra predicate is invariant under ring equivalences. -/
theorem isTortkaraAlg_iff_of_equiv (e : F) : IsTortkaraAlg A ↔ IsTortkaraAlg B := by
  rw [isTortkaraAlg_iff, isTortkaraAlg_iff, isAnticommutativeMul_iff_of_equiv e]
  refine and_congr_right fun _ ↦ ⟨fun h a b c ↦ ?_, fun h a b c ↦ EquivLike.injective e ?_⟩
  · obtain ⟨a, rfl⟩ := EquivLike.surjective e a; obtain ⟨b, rfl⟩ := EquivLike.surjective e b
    obtain ⟨c, rfl⟩ := EquivLike.surjective e c
    rw [← map_mul, ← map_mul, ← map_mul, h a b c, map_mul, map_algJacobian e]
  · rw [map_mul, map_mul, map_mul, h (e a) (e b) (e c), ← map_algJacobian e, ← map_mul]

/-- Metabelianity is invariant under ring equivalences. -/
theorem isMetabelianAlg_iff_of_equiv (e : F) : IsMetabelianAlg A ↔ IsMetabelianAlg B := by
  refine ⟨fun h x y z w ↦ ?_, fun h x y z w ↦ EquivLike.injective e ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x; obtain ⟨y, rfl⟩ := EquivLike.surjective e y
    obtain ⟨z, rfl⟩ := EquivLike.surjective e z; obtain ⟨w, rfl⟩ := EquivLike.surjective e w
    rw [← map_mul, ← map_mul, ← map_mul, h x y z w, map_zero]
  · rw [map_mul, map_mul, map_mul, h (e x) (e y) (e z) (e w), map_zero]
end RingEquivInvariance

section ModuleEquivInvariance
variable {R A B : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocSemiring B] [Module R B]

/-- Underlying `R`-linear equivalence of any `NonUnitalAlgEquivClass` isomorphism. -/
def linearEquivOfNonUnitalAlgEquiv {F : Type*} [EquivLike F A B]
    [AlgEquivClass F R A B] (e : F) : A ≃ₗ[R] B :=
  { EquivLike.toEquiv e with map_add' := map_add e, map_smul' := map_smul e }

@[simp, grind =] theorem linearEquivOfNonUnitalAlgEquiv_apply {F : Type*} [EquivLike F A B]
    [AlgEquivClass F R A B] (e : F) (x : A) :
    linearEquivOfNonUnitalAlgEquiv (R := R) e x = e x := rfl

/-- Multiplicative `R`-linear equivalences commute with `mulSubmodule`. -/
theorem mulSubmodule_map (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y)
    (I J : Submodule R A) :
    (mulSubmodule R I J).map e.toLinearMap =
      mulSubmodule R (I.map e.toLinearMap) (J.map e.toLinearMap) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
    intro x hx y hy
    change e (x * y) ∈ mulSubmodule R (I.map e.toLinearMap) (J.map e.toLinearMap)
    rw [he x y]; exact mul_mem_mulSubmodule ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · rw [mulSubmodule_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x * y, mul_mem_mulSubmodule hx hy, he x y⟩

/-- Multiplicative `R`-linear equivalences preserve every term of the lower central series. -/
theorem lowerCentralSubmodule_map (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) (k : ℕ) :
    (lowerCentralSubmodule R A k).map e.toLinearMap = lowerCentralSubmodule R B k := by
  have htop : Submodule.map e.toLinearMap ⊤ = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  induction k with
  | zero => exact htop
  | succ k ih =>
      rw [lowerCentralSubmodule_succ, lowerCentralSubmodule_succ, Submodule.map_sup,
        mulSubmodule_map e he, mulSubmodule_map e he, ih, htop]

/-- Nilpotency is invariant under multiplicative `R`-linear equivalences. -/
theorem isNilpotentAlg_iff_of_linearEquiv (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) :
    IsNilpotentAlg R A ↔ IsNilpotentAlg R B := by
  simp only [isNilpotentAlg_iff]
  refine exists_congr fun m ↦ ?_
  rw [← lowerCentralSubmodule_map e he m, Submodule.map_eq_bot_iff]

/-- Every `NonUnitalAlgEquivClass` isomorphism preserves each term of the lower central series. -/
theorem lowerCentralSubmodule_map_of_equiv {F : Type*} [EquivLike F A B]
    [AlgEquivClass F R A B] (e : F) (k : ℕ) :
    (lowerCentralSubmodule R A k).map (linearEquivOfNonUnitalAlgEquiv (R := R) e).toLinearMap =
      lowerCentralSubmodule R B k :=
  lowerCentralSubmodule_map (linearEquivOfNonUnitalAlgEquiv (R := R) e) (map_mul e) k

/-- Nilpotency is invariant under `NonUnitalAlgEquivClass` isomorphisms. -/
theorem isNilpotentAlg_iff_of_equiv {F : Type*} [EquivLike F A B]
    [AlgEquivClass F R A B] (e : F) : IsNilpotentAlg R A ↔ IsNilpotentAlg R B :=
  isNilpotentAlg_iff_of_linearEquiv (linearEquivOfNonUnitalAlgEquiv (R := R) e) (map_mul e)
end ModuleEquivInvariance

section DerivationFinrank
variable {R A B : Type*} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- Multiplicative `R`-linear equivalences preserve `Module.finrank` of
`TauCeti.derivationLieAlgebra`. -/
theorem finrank_derivationLieAlgebra_congr (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) :
    Module.finrank R (TauCeti.derivationLieAlgebra R A) =
      Module.finrank R (TauCeti.derivationLieAlgebra R B) :=
  (TauCeti.derivationLieAlgebraCongr e he).toLinearEquiv.finrank_eq

/-- Any `NonUnitalAlgEquivClass` isomorphism preserves `Module.finrank` of
`TauCeti.derivationLieAlgebra`. -/
theorem finrank_derivationLieAlgebra_eq_of_equiv {F : Type*} [EquivLike F A B]
    [AlgEquivClass F R A B] (e : F) :
    Module.finrank R (TauCeti.derivationLieAlgebra R A) =
      Module.finrank R (TauCeti.derivationLieAlgebra R B) :=
  finrank_derivationLieAlgebra_congr (linearEquivOfNonUnitalAlgEquiv (R := R) e) (map_mul e)
end DerivationFinrank

end EquivInvariance

/-! ### 5. Canonical Constructions of Tortkara Algebras -/

/-- Every metabelian Lie algebra is a Tortkara algebra. -/
theorem IsLieAlg.isTortkaraAlg_of_isMetabelianAlg {A : Type*} [NonUnitalNonAssocRing A]
    (hLie : IsLieAlg A) (hMet : IsMetabelianAlg A) : IsTortkaraAlg A :=
  ⟨hLie.1, fun a b c ↦ by rw [hMet a b c b, hLie.2 a b c, zero_mul]⟩

end NonAssocAlg

namespace IsZinbielOp
section ZinbielTortkara
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {prec : A →ₗ[R] A →ₗ[R] A}

/-- In any Zinbiel algebra `(A, prec)`, the commutator Jacobian simplifies to
`J(a, b, c) = prec a [c, b] + prec b [a, c] + prec c [b, a]`. -/
theorem algJacobian_commBracket (h : IsZinbielOp prec) (a b c : A) :
    LinearMap.commBracket prec (LinearMap.commBracket prec a b) c +
        LinearMap.commBracket prec (LinearMap.commBracket prec b c) a +
        LinearMap.commBracket prec (LinearMap.commBracket prec c a) b =
      prec a (LinearMap.commBracket prec c b) + prec b (LinearMap.commBracket prec a c) +
        prec c (LinearMap.commBracket prec b a) := by
  have hz := isZinbielOp_iff.mp h
  simp only [LinearMap.commBracket_apply, map_sub, LinearMap.sub_apply, hz, map_add]; abel

/-- **Dzhumadil'daev's theorem (element form)**: the commutator bracket `[x, y] = prec x y -
prec y x` of any Zinbiel operation satisfies the degree-four Tortkara identity
`[[a, b], [c, b]] = [J(a, b, c), b]` in arbitrary characteristic. -/
theorem tortkara_commBracket (h : IsZinbielOp prec) (a b c : A) :
    LinearMap.commBracket prec (LinearMap.commBracket prec a b)
        (LinearMap.commBracket prec c b) =
      LinearMap.commBracket prec
        (LinearMap.commBracket prec (LinearMap.commBracket prec a b) c +
          LinearMap.commBracket prec (LinearMap.commBracket prec b c) a +
          LinearMap.commBracket prec (LinearMap.commBracket prec c a) b)
        b := by
  have hz := isZinbielOp_iff.mp h
  rw [h.algJacobian_commBracket a b c]
  simp only [LinearMap.commBracket_apply, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, hz]
  abel

/-- **Dzhumadil'daev's theorem (bundled algebra form)**: for any Zinbiel operation `prec`, the
commutator algebra `LinearMap.BilinAlg (LinearMap.commBracket prec)` is a Tortkara algebra. -/
theorem isTortkaraAlg_bilinAlg_commBracket (h : IsZinbielOp prec) :
    NonAssocAlg.IsTortkaraAlg (LinearMap.BilinAlg (LinearMap.commBracket prec)) :=
  ⟨fun x ↦ by ext; exact LinearMap.commBracket_self prec x.val,
    fun a b c ↦ by ext; exact h.tortkara_commBracket a.val b.val c.val⟩
end ZinbielTortkara
end IsZinbielOp

namespace ZinbielAlgebra
/-- The commutator algebra `LinearMap.BilinAlg (LinearMap.commBracket Z.prec)` of any
`ZinbielAlgebra` is a Tortkara algebra. -/
theorem isTortkaraAlg_bilinAlg_commBracket {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (Z : ZinbielAlgebra R A) :
    NonAssocAlg.IsTortkaraAlg (LinearMap.BilinAlg (LinearMap.commBracket Z.prec)) :=
  Z.isZinbielOp.isTortkaraAlg_bilinAlg_commBracket
end ZinbielAlgebra

/-! ### 6. Characteristic-Free Separation and Non-Vacuity Witnesses -/

namespace NonAssocAlg
section Witnesses
variable (R : Type*) [CommRing R]

private def stdBasisVec {n : ℕ} (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
    (i : Fin n) : LinearMap.BilinAlg mul := ⟨fun j ↦ if j = i then 1 else 0⟩

private lemma isNilpotentAlg_of_shift {n : ℕ} (hn : 2 ≤ n)
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
    (hanti : IsAnticommutativeMul (LinearMap.BilinAlg mul))
    (h1 : ∀ x y : Fin n → R, ∀ i : Fin n, i.val < 2 → mul x y i = 0)
    (hstep : ∀ k : ℕ, 2 ≤ k → ∀ x y : Fin n → R,
      (∀ i : Fin n, i.val < k → x i = 0) → ∀ j : Fin n, j.val < k + 1 → mul x y j = 0) :
    IsNilpotentAlg R (LinearMap.BilinAlg mul) := by
  let S : ℕ → Submodule R (LinearMap.BilinAlg mul) := fun k ↦
    { carrier := {x | ∀ i : Fin n, i.val < k → x.val i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun r _ hx i hi ↦ by simp [hx i hi] }
  have hle : ∀ k : ℕ, 1 ≤ k → lowerCentralSubmodule R (LinearMap.BilinAlg mul) k ≤ S (k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        rw [hanti.lowerCentralSubmodule_succ_eq_right, mulSubmodule_le_iff]
        rcases k with _ | k
        · exact fun x _ y _ i hi ↦ h1 x.val y.val i hi
        · exact fun x hx y _ j hj ↦
            hstep (k + 2) (by omega) x.val y.val (ih (by omega) hx) j hj
  refine ⟨n - 1, le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot R).mpr ?_⟩
  ext i; exact hle (n - 1) (by omega) hx i (by have := i.isLt; omega)

/-- Three-dimensional Heisenberg multiplication on `Fin 3 → R` with `e₀ * e₁ = e₂ = -(e₁ * e₀)` and
all other basis products zero. -/
def heisenbergMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

@[simp, grind =] theorem heisenbergMul_apply (x y : Fin 3 → R) (i : Fin 3) :
    heisenbergMul R x y i = match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 := rfl

/-- The 3-dimensional Heisenberg algebra is anticommutative. -/
theorem isAnticommutativeMul_heisenberg :
    IsAnticommutativeMul (LinearMap.BilinAlg (heisenbergMul R)) := fun _ ↦ by
  ext i; fin_cases i <;> simp [heisenbergMul_apply]; ring

/-- The 3-dimensional Heisenberg algebra is a Lie algebra. -/
theorem isLieAlg_heisenberg : IsLieAlg (LinearMap.BilinAlg (heisenbergMul R)) :=
  ⟨isAnticommutativeMul_heisenberg R, fun _ _ _ ↦ by
    ext i; fin_cases i <;> simp [algJacobian_apply, heisenbergMul_apply]⟩

/-- The 3-dimensional Heisenberg algebra is metabelian. -/
theorem isMetabelianAlg_heisenberg : IsMetabelianAlg (LinearMap.BilinAlg (heisenbergMul R)) :=
  fun _ _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergMul_apply]

/-- The 3-dimensional Heisenberg algebra is Tortkara. -/
theorem isTortkaraAlg_heisenberg : IsTortkaraAlg (LinearMap.BilinAlg (heisenbergMul R)) :=
  (isLieAlg_heisenberg R).isTortkaraAlg_of_isMetabelianAlg (isMetabelianAlg_heisenberg R)

/-- The 3-dimensional Heisenberg algebra is Malcev. -/
theorem isMalcevAlg_heisenberg : IsMalcevAlg (LinearMap.BilinAlg (heisenbergMul R)) :=
  (isLieAlg_heisenberg R).isMalcevAlg

/-- The 3-dimensional Heisenberg algebra is nilpotent. -/
theorem isNilpotentAlg_heisenberg : IsNilpotentAlg R (LinearMap.BilinAlg (heisenbergMul R)) :=
  isNilpotentAlg_of_shift R (by omega) (heisenbergMul R) (isAnticommutativeMul_heisenberg R)
    (fun _ _ i hi ↦ by fin_cases i <;> first | rfl | simp at hi) fun k hk x y hx j _ ↦ by
      fin_cases j
      · rfl
      · rfl
      · simp [heisenbergMul_apply, hx 0 (by omega), hx 1 (by omega)]

/-- Over any nontrivial commutative ring `R`, the Heisenberg algebra has a nonzero product. -/
theorem exists_mul_ne_zero_heisenberg [Nontrivial R] :
    ∃ x y : LinearMap.BilinAlg (heisenbergMul R), x * y ≠ 0 := by
  refine ⟨stdBasisVec R (heisenbergMul R) 0, stdBasisVec R (heisenbergMul R) 1, fun h ↦ ?_⟩
  have h2 := congrArg (fun v : LinearMap.BilinAlg (heisenbergMul R) ↦ v.val 2) h
  simp only [LinearMap.BilinAlg.mul_val, heisenbergMul_apply, stdBasisVec,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply] at h2
  norm_num at h2

/-- Five-dimensional anticommutative multiplication on `Fin 5 → R` with nonzero basis products
`e₀ * e₁ = e₂`, `e₀ * e₂ = e₃`, and `e₁ * e₃ = e₄` (and their skew-symmetric counterparts). -/
def tortkaraNonMalcevMul : (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0
        | 3 => x 0 * y 2 - x 2 * y 0 | 4 => x 1 * y 3 - x 3 * y 1
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem tortkaraNonMalcevMul_apply (x y : Fin 5 → R) (i : Fin 5) :
    tortkaraNonMalcevMul R x y i = match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0
      | 3 => x 0 * y 2 - x 2 * y 0 | 4 => x 1 * y 3 - x 3 * y 1 := rfl

/-- The 5-dimensional witness `tortkaraNonMalcevMul R` is anticommutative. -/
theorem isAnticommutativeMul_tortkaraNonMalcev :
    IsAnticommutativeMul (LinearMap.BilinAlg (tortkaraNonMalcevMul R)) := fun _ ↦ by
  ext i; fin_cases i <;> simp [tortkaraNonMalcevMul_apply] <;> ring

/-- The 5-dimensional witness `tortkaraNonMalcevMul R` is metabelian. -/
theorem isMetabelianAlg_tortkaraNonMalcev :
    IsMetabelianAlg (LinearMap.BilinAlg (tortkaraNonMalcevMul R)) := fun _ _ _ _ ↦ by
  ext i; fin_cases i <;> simp [tortkaraNonMalcevMul_apply]

/-- The 5-dimensional witness `tortkaraNonMalcevMul R` is a Tortkara algebra. -/
theorem isTortkaraAlg_tortkaraNonMalcev :
    IsTortkaraAlg (LinearMap.BilinAlg (tortkaraNonMalcevMul R)) :=
  ⟨isAnticommutativeMul_tortkaraNonMalcev R, fun _ _ _ ↦ by
    ext i; fin_cases i <;> simp [algJacobian_apply, tortkaraNonMalcevMul_apply]; ring⟩

/-- The 5-dimensional witness `tortkaraNonMalcevMul R` is nilpotent. -/
theorem isNilpotentAlg_tortkaraNonMalcev :
    IsNilpotentAlg R (LinearMap.BilinAlg (tortkaraNonMalcevMul R)) :=
  isNilpotentAlg_of_shift R (by omega) (tortkaraNonMalcevMul R)
    (isAnticommutativeMul_tortkaraNonMalcev R)
    (fun _ _ i hi ↦ by fin_cases i <;> first | rfl | simp at hi) fun k hk x y hx j hj ↦ by
      fin_cases j
      · rfl
      · rfl
      · simp [tortkaraNonMalcevMul_apply, hx 0 (by omega), hx 1 (by omega)]
      · simp at hj; simp [tortkaraNonMalcevMul_apply, hx 0 (by omega), hx 2 (by omega)]
      · simp at hj; simp [tortkaraNonMalcevMul_apply, hx 1 (by omega), hx 3 (by omega)]

/-- Over any nontrivial commutative ring `R`, `tortkaraNonMalcevMul R` is not a Malcev algebra. -/
theorem not_isMalcevAlg_tortkaraNonMalcev [Nontrivial R] :
    ¬ IsMalcevAlg (LinearMap.BilinAlg (tortkaraNonMalcevMul R)) := by
  intro h
  have hm := congrArg (fun v : LinearMap.BilinAlg (tortkaraNonMalcevMul R) ↦ v.val 4)
    (h.2 (stdBasisVec R _ 0) (stdBasisVec R _ 1) (stdBasisVec R _ 1))
  simp only [algJacobian_apply, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
    tortkaraNonMalcevMul_apply, stdBasisVec] at hm
  norm_num at hm

/-- Over any nontrivial commutative ring `R`, `tortkaraNonMalcevMul R` is not a Lie algebra. -/
theorem not_isLieAlg_tortkaraNonMalcev [Nontrivial R] :
    ¬ IsLieAlg (LinearMap.BilinAlg (tortkaraNonMalcevMul R)) :=
  fun h ↦ not_isMalcevAlg_tortkaraNonMalcev R h.isMalcevAlg

/-- Six-dimensional nilpotent Lie multiplication on `Fin 6 → R` with nonzero basis products
`e₀ * e₁ = e₂`, `e₀ * e₂ = e₃`, `e₀ * e₃ = e₄`, `e₁ * e₂ = e₄`, `e₁ * e₄ = e₅`, and
`e₂ * e₃ = -e₅` (and their skew-symmetric counterparts). -/
def lieNonTortkaraMul : (Fin 6 → R) →ₗ[R] (Fin 6 → R) →ₗ[R] (Fin 6 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 | 3 => x 0 * y 2 - x 2 * y 0
        | 4 => (x 0 * y 3 - x 3 * y 0) + (x 1 * y 2 - x 2 * y 1)
        | 5 => (x 1 * y 4 - x 4 * y 1) - (x 2 * y 3 - x 3 * y 2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem lieNonTortkaraMul_apply (x y : Fin 6 → R) (i : Fin 6) :
    lieNonTortkaraMul R x y i = match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 | 3 => x 0 * y 2 - x 2 * y 0
      | 4 => (x 0 * y 3 - x 3 * y 0) + (x 1 * y 2 - x 2 * y 1)
      | 5 => (x 1 * y 4 - x 4 * y 1) - (x 2 * y 3 - x 3 * y 2) := rfl

/-- The 6-dimensional witness `lieNonTortkaraMul R` is anticommutative. -/
theorem isAnticommutativeMul_lieNonTortkara :
    IsAnticommutativeMul (LinearMap.BilinAlg (lieNonTortkaraMul R)) := fun _ ↦ by
  ext i; fin_cases i <;> simp [lieNonTortkaraMul_apply] <;> ring

/-- The 6-dimensional witness `lieNonTortkaraMul R` is a Lie algebra. -/
theorem isLieAlg_lieNonTortkara : IsLieAlg (LinearMap.BilinAlg (lieNonTortkaraMul R)) :=
  ⟨isAnticommutativeMul_lieNonTortkara R, fun _ _ _ ↦ by
    ext i; fin_cases i <;> simp [algJacobian_apply, lieNonTortkaraMul_apply] <;> ring⟩

/-- The 6-dimensional witness `lieNonTortkaraMul R` is a Malcev algebra. -/
theorem isMalcevAlg_lieNonTortkara : IsMalcevAlg (LinearMap.BilinAlg (lieNonTortkaraMul R)) :=
  (isLieAlg_lieNonTortkara R).isMalcevAlg

/-- The 6-dimensional witness `lieNonTortkaraMul R` is nilpotent. -/
theorem isNilpotentAlg_lieNonTortkara :
    IsNilpotentAlg R (LinearMap.BilinAlg (lieNonTortkaraMul R)) :=
  isNilpotentAlg_of_shift R (by omega) (lieNonTortkaraMul R)
    (isAnticommutativeMul_lieNonTortkara R)
    (fun _ _ i hi ↦ by fin_cases i <;> first | rfl | simp at hi) fun k hk x y hx j hj ↦ by
      fin_cases j
      · rfl
      · rfl
      · simp [lieNonTortkaraMul_apply, hx 0 (by omega), hx 1 (by omega)]
      · simp at hj; simp [lieNonTortkaraMul_apply, hx 0 (by omega), hx 2 (by omega)]
      · simp at hj; simp [lieNonTortkaraMul_apply, hx 0 (by omega), hx 1 (by omega),
          hx 2 (by omega), hx 3 (by omega)]
      · simp at hj; simp [lieNonTortkaraMul_apply, hx 1 (by omega), hx 2 (by omega),
          hx 3 (by omega), hx 4 (by omega)]

/-- Over any nontrivial commutative ring `R`, `lieNonTortkaraMul R` is not a Tortkara algebra. -/
theorem not_isTortkaraAlg_lieNonTortkara [Nontrivial R] :
    ¬ IsTortkaraAlg (LinearMap.BilinAlg (lieNonTortkaraMul R)) := by
  intro h
  have ht := congrArg (fun v : LinearMap.BilinAlg (lieNonTortkaraMul R) ↦ v.val 5)
    (h.2 (stdBasisVec R _ 2) (stdBasisVec R _ 0) (stdBasisVec R _ 1))
  simp only [algJacobian_apply, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
    lieNonTortkaraMul_apply, stdBasisVec] at ht
  norm_num at ht

/-- Over any nontrivial commutative ring `R`, `lieNonTortkaraMul R` is not metabelian. -/
theorem not_isMetabelianAlg_lieNonTortkara [Nontrivial R] :
    ¬ IsMetabelianAlg (LinearMap.BilinAlg (lieNonTortkaraMul R)) :=
  fun h ↦ not_isTortkaraAlg_lieNonTortkara R
    ((isLieAlg_lieNonTortkara R).isTortkaraAlg_of_isMetabelianAlg h)

end Witnesses
end NonAssocAlg
