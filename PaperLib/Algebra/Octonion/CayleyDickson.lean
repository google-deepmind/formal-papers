module

public import PaperLib.Algebra.NonAssociative.Structurable
public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Algebra.Octonion.CayleyDickson

import TauCeti.Algebra.Ring.Associator

/-!
# Cayley--Dickson Doubling Calculus, Ladder Criteria, Real Forms, and Octonion Structurability

General Cayley--Dickson doubling invariants, sharp algebraic criteria governing the loss of
commutativity, associativity, and alternativity along the Cayley--Dickson ladder, canonical
`StarRing` structure and bundled `RingEquiv` realization of Zorn's split octonions, separation of
split and compact octonion forms over linearly ordered commutative rings, and characteristic-free
Allison structurability of conic alternative and octonion algebras:

1. **General Cayley--Dickson doubling calculus
**:
   - Canonical base ring embedding `TauCeti.CayleyDickson.inl: A →+* CayleyDickson A`, imaginary
     slot injection `TauCeti.CayleyDickson.inr: A → CayleyDickson A`, and doubling generator
     `TauCeti.CayleyDickson.doublingUnit` ($\ell = \langle 0, 1 \rangle$) satisfying $\ell^2 = -1$,
     $\bar{\ell} = -\ell$, $\iota(b) \ell = \langle 0, b \rangle$, and unique decomposition
     $x = \iota(x_1) + \iota(x_2) \ell$.
   - Propagation of scalar-linear involutions (`PaperLib.StructurableAlgebra.IsLinearStar`) and
     right scalar commutativity (`SMulCommClass`) across `Quaternion`, `QuaternionAlgebra`, and
     `CayleyDickson`.
   - Relative Cayley--Dickson norm `TauCeti.CayleyDickson.cdNorm` and trace
     `TauCeti.CayleyDickson.cdTrace` over any commutative ring with involution, proving
     multiplicativity `cdNorm_mul`, `x + star x = inl (cdTrace x)`,
     `x * star x = star x * x = inl (cdNorm x)`, and the quadratic rank-two identity
     `mul_self_eq_cdTrace_sub_cdNorm`.
2. **Cayley--Dickson algebraic ladder criteria
**:
   - Exact commutativity criterion `TauCeti.CayleyDickson.forall_mul_comm_iff`: `CayleyDickson A`
     is commutative iff `A` is commutative and `star` on `A` is the identity.
   - Exact associativity criterion `TauCeti.CayleyDickson.forall_mul_assoc_iff`: `CayleyDickson A`
     is associative iff `A` is commutative and associative (hence `CayleyDickson ℍ[R]` is
     associative iff `(2: R) = 0`, `associative_mul_quaternion_iff`).
   - Retention of flexibility (`TauCeti.CayleyDickson.isFlexible_of_isAlternative_of_conic`,
     `instIsFlexibleCayleyDicksonOctonion`) and loss of both left and right alternativity at the
     `16`-dimensional sedenion step `CayleyDickson (Octonion R)` over any nontrivial commutative
     ring `R` (`not_isLeftAlternative_cayleyDickson_octonion`,
     `not_isRightAlternative_cayleyDickson_octonion`,
     `not_isAlternative_cayleyDickson_octonion`).
3. **Split Cayley--Dickson isomorphism and real-form separation
**:
   - Canonical `Star`, `StarRing`, and `PaperLib.StructurableAlgebra.IsLinearStar R` instances on
     `TauCeti.Octonion R` via octonion conjugation `conj`, together with bundled star-preserving
     `R`-algebra isomorphism `TauCeti.Octonion.cayleyDicksonRingEquiv:
     CayleyDickson ℍ[R,0,1,1] ≃+* Octonion R` commuting with `star`, scalar action, `norm`, and
     `trace`.
   - Over any linearly ordered commutative ring `R`, `CayleyDickson ℍ[R]` has no nonzero nilpotents
     (`TauCeti.CayleyDickson.mul_self_eq_zero_iff`) and only trivial idempotents `0` and `1`
     (`TauCeti.CayleyDickson.mul_self_eq_self_iff`), whereas `Octonion R` possesses nonzero square-
     zero elements and nontrivial idempotents; hence no non-unital ring homomorphism
     `Octonion R →ₙ+* CayleyDickson ℍ[R]` is injective
     (`TauCeti.Octonion.not_injective_nonUnitalRingHom_cayleyDickson_quaternion`) and
     `IsEmpty (Octonion R ≃+* CayleyDickson ℍ[R])`
     (`TauCeti.Octonion.isEmpty_ringEquiv_cayleyDickson_quaternion`).
4. **Allison structurability of octonion algebras**:
   - Characteristic-free master theorem
     `StructurableAlgebra.isStructurable_of_alternative_of_add_star_eq_smul_one`: every unital
     alternative `R`-algebra with `R`-linear involution whose trace `z + star z` lies in `R • 1`
     is structurable over `R`, together with equivalence transfer `RingEquiv.isStructurable_iff`.
   - Canonical instances `instIsStructurableOctonion`,
     `instIsStructurableCayleyDicksonQuaternion`, and
     `instIsStructurableCayleyDicksonSplitQuaternion` over every commutative ring `R`, plus exact
     identifications of `PaperLib.StructurableAlgebra.skewSubmodule` with the imaginary octonion
     submodules.

## Main declarations

- `TauCeti.CayleyDickson.inl`, `TauCeti.CayleyDickson.inr`, `TauCeti.CayleyDickson.doublingUnit`,
  `TauCeti.CayleyDickson.decomp_inl_doublingUnit`, `TauCeti.CayleyDickson.cdNorm`,
  `TauCeti.CayleyDickson.cdTrace`, `TauCeti.CayleyDickson.self_add_star_eq_cdTrace`,
  `TauCeti.CayleyDickson.self_mul_star_eq_cdNorm`, `TauCeti.CayleyDickson.star_mul_self_eq_cdNorm`
- `TauCeti.CayleyDickson.forall_mul_comm_iff`, `TauCeti.CayleyDickson.forall_mul_assoc_iff`,
  `TauCeti.CayleyDickson.isFlexible_of_isAlternative_of_conic`,
  `TauCeti.CayleyDickson.not_isLeftAlternative_cayleyDickson_octonion`,
  `TauCeti.CayleyDickson.not_isRightAlternative_cayleyDickson_octonion`,
  `TauCeti.CayleyDickson.not_isAlternative_cayleyDickson_octonion`
- `TauCeti.Octonion.instStar`, `TauCeti.Octonion.instStarRing`,
  `TauCeti.Octonion.instIsLinearStar`, `TauCeti.Octonion.cayleyDicksonRingEquiv`,
  `TauCeti.CayleyDickson.mul_self_eq_zero_iff`, `TauCeti.CayleyDickson.mul_self_eq_self_iff`,
  `TauCeti.Octonion.not_injective_nonUnitalRingHom_cayleyDickson_quaternion`,
  `TauCeti.Octonion.isEmpty_ringEquiv_cayleyDickson_quaternion`
- `StructurableAlgebra.isStructurable_of_alternative_of_add_star_eq_smul_one`,
  `RingEquiv.isStructurable_iff`, `instIsStructurableOctonion`,
  `instIsStructurableCayleyDicksonQuaternion`,
  `instIsStructurableCayleyDicksonSplitQuaternion`
-/

public section

open scoped Quaternion

/-! ### 1. Scalar-linear involutions on quaternion and Cayley--Dickson algebras -/

section LinearStarInstances

namespace Quaternion

/-- Hamilton's quaternion conjugation `star` commutes with compatible scalar actions. -/
instance instIsLinearStar {S R : Type*} [CommRing R] [Monoid S]
    [DistribMulAction S R] : PaperLib.StructurableAlgebra.IsLinearStar S ℍ[R] where
  star_smul := Quaternion.star_smul

end Quaternion

namespace QuaternionAlgebra

/-- Generalized quaternion conjugation `star` commutes with compatible scalar actions. -/
instance instIsLinearStar {S R : Type*} [CommRing R] [Monoid S]
    [DistribMulAction S R] [SMulCommClass S R R] {c₁ c₂ c₃ : R} :
    PaperLib.StructurableAlgebra.IsLinearStar S ℍ[R,c₁,c₂,c₃] where
  star_smul := QuaternionAlgebra.star_smul

end QuaternionAlgebra

namespace TauCeti.CayleyDickson

/-- Scalar linearity of `star` propagates from `A` to its Cayley--Dickson double
`CayleyDickson A`. -/
instance instIsLinearStar {R A : Type*} [Monoid R] [NonAssocRing A] [StarRing A]
    [DistribMulAction R A] [PaperLib.StructurableAlgebra.IsLinearStar R A] :
    PaperLib.StructurableAlgebra.IsLinearStar R (CayleyDickson A) where
  star_smul r x := by ext <;> simp

/-- Scalars commuting with `star` via `PaperLib.StructurableAlgebra.IsLinearStar R A` commute with
left multiplication in `CayleyDickson A` without requiring a `Star R` structure on `R`. -/
instance instSMulCommClassOfIsLinearStar {R A : Type*} [Monoid R] [NonAssocRing A] [StarRing A]
    [DistribMulAction R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [PaperLib.StructurableAlgebra.IsLinearStar R A] :
    SMulCommClass R (CayleyDickson A) (CayleyDickson A) where
  smul_comm r x y := by ext <;> simp [mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]

end TauCeti.CayleyDickson

end LinearStarInstances

/-! ### 2. General Cayley--Dickson doubling embeddings, doubling unit, and relative invariants -/

namespace TauCeti.CayleyDickson

section DoublingUnitAndInr

variable {R A : Type*}

/-- `CayleyDickson A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (CayleyDickson A) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨⟨⟨a, a⟩, ⟨b, a⟩, fun h ↦ hab (congrArg fst h)⟩⟩

/-- `CayleyDickson A` is nontrivial if and only if `A` is nontrivial. -/
@[simp, grind =] theorem nontrivial_iff : Nontrivial (CayleyDickson A) ↔ Nontrivial A := by
  refine ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hA
  rw [not_nontrivial_iff_subsingleton] at hA
  exact hxy (CayleyDickson.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Coordinate injection `a ↦ ⟨0, a⟩` into the second slot of `CayleyDickson A`. -/
def inr [Zero A] (a : A) : CayleyDickson A := ⟨0, a⟩

/-- Definitional unfolding of `TauCeti.CayleyDickson.inr`. -/
theorem inr_def [Zero A] (a : A) : inr a = ⟨0, a⟩ := by rfl

/-- First coordinate of the second-slot injection `inr a` is `0`. -/
@[simp, grind =] theorem inr_fst [Zero A] (a : A) : (inr a).fst = 0 := by rfl

/-- Second coordinate of the second-slot injection `inr a` is `a`. -/
@[simp, grind =] theorem inr_snd [Zero A] (a : A) : (inr a).snd = a := by rfl

/-- The second-coordinate injection `inr` is injective. -/
theorem inr_injective [Zero A] : Function.Injective (inr : A → CayleyDickson A) :=
  fun _ _ h ↦ congrArg snd h

/-- Injectivity equivalence `inr a = inr b ↔ a = b`. -/
@[simp, grind =] theorem inr_inj [Zero A] {a b : A} : inr a = inr b ↔ a = b :=
  inr_injective.eq_iff

/-- The second-slot injection `inr` maps `0` to `0`. -/
@[simp, grind =] theorem inr_zero [Zero A] : inr (0 : A) = 0 := by rfl

/-- `inr a = 0` if and only if `a = 0`. -/
@[simp, grind =] theorem inr_eq_zero [Zero A] {a : A} : inr a = 0 ↔ a = 0 := by
  rw [← inr_zero, inr_inj]

/-- The second-slot injection `inr` preserves addition. -/
@[simp, grind =] theorem inr_add [AddZeroClass A] (a b : A) : inr (a + b) = inr a + inr b := by
  ext <;> simp

/-- The second-slot injection `inr` preserves negation. -/
@[simp, grind =] theorem inr_neg [SubtractionMonoid A] (a : A) : inr (-a) = -inr a := by
  ext <;> simp

/-- The second-slot injection `inr` preserves subtraction. -/
@[simp, grind =] theorem inr_sub [SubtractionMonoid A] (a b : A) :
    inr (a - b) = inr a - inr b := by ext <;> simp

/-- The second-slot injection `inr` commutes with scalar multiplication. -/
@[simp, grind =] theorem inr_smul [Zero A] [SMulZeroClass R A] (r : R) (a : A) :
    inr (r • a) = r • inr a := by ext <;> simp

variable (A) in
/-- The canonical **doubling unit** $\ell \coloneqq \langle 0, 1 \rangle \in \mathrm{CD}(A)$. -/
def doublingUnit [Zero A] [One A] : CayleyDickson A := ⟨0, 1⟩

variable (A) in
/-- Definitional unfolding of `TauCeti.CayleyDickson.doublingUnit`. -/
theorem doublingUnit_def [Zero A] [One A] : doublingUnit A = ⟨0, 1⟩ := by rfl

variable (A) in
/-- `doublingUnit A` equals `inr 1`. -/
theorem doublingUnit_eq_inr_one [Zero A] [One A] : doublingUnit A = inr 1 := by rfl

/-- First coordinate of `doublingUnit A` is `0`. -/
@[simp, grind =] theorem doublingUnit_fst [Zero A] [One A] : (doublingUnit A).fst = 0 := by rfl

/-- Second coordinate of `doublingUnit A` is `1`. -/
@[simp, grind =] theorem doublingUnit_snd [Zero A] [One A] : (doublingUnit A).snd = 1 := by rfl

/-- Over any structure with distinct `0` and `1`, the doubling unit is nonzero. -/
theorem doublingUnit_ne_zero [Zero A] [One A] [NeZero (1 : A)] : doublingUnit A ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg snd h)

end DoublingUnitAndInr

section BaseEmbedding

variable {R A : Type*} [NonAssocRing A] [StarRing A]

/-- The canonical unital ring embedding $\iota \colon A \to \mathrm{CD}(A)$ sending
$a \mapsto \langle a, 0 \rangle$. -/
def inl : A →+* CayleyDickson A where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

/-- Definitional unfolding of `TauCeti.CayleyDickson.inl`. -/
theorem inl_def (a : A) : inl a = ⟨a, 0⟩ := by rfl

/-- First coordinate of the base embedding `inl a` is `a`. -/
@[simp, grind =] theorem inl_fst (a : A) : (inl a).fst = a := by rfl

/-- Second coordinate of the base embedding `inl a` is `0`. -/
@[simp, grind =] theorem inl_snd (a : A) : (inl a).snd = 0 := by rfl

/-- The canonical base embedding `inl : A →+* CayleyDickson A` is injective. -/
theorem inl_injective : Function.Injective (inl : A →+* CayleyDickson A) :=
  fun _ _ h ↦ congrArg fst h

/-- Injectivity equivalence `inl a = inl b ↔ a = b`. -/
@[simp, grind =] theorem inl_inj {a b : A} : inl a = inl b ↔ a = b := inl_injective.eq_iff

/-- The base embedding `inl` commutes with `star`. -/
@[simp, grind =] theorem star_inl (a : A) : star (inl a) = inl (star a) := by ext <;> simp

/-- Conjugating a second-slot injection negates it: `star (inr a) = -inr a`. -/
@[simp, grind =] theorem star_inr (a : A) : star (inr a) = -inr a := by ext <;> simp

/-- The base embedding `inl` commutes with scalar multiplication. -/
@[simp, grind =] theorem inl_smul [SMulZeroClass R A] (r : R) (a : A) :
    inl (r • a) = r • inl a := by ext <;> simp

/-- Conjugating the doubling unit negates it: $\bar{\ell} = -\ell$. -/
@[simp, grind =] theorem star_doublingUnit : star (doublingUnit A) = -doublingUnit A := by
  ext <;> simp

/-- The doubling generator squares to $-1$: $\ell^2 = -1$. -/
@[simp, grind =] theorem doublingUnit_mul_self : doublingUnit A * doublingUnit A = -1 := by
  ext <;> simp

/-- Right multiplication of a base element $\iota(b)$ by $\ell$ populates the second coordinate:
$\iota(b) \ell = \langle 0, b \rangle$. -/
theorem inl_mul_doublingUnit (b : A) : inl b * doublingUnit A = ⟨0, b⟩ := by ext <;> simp

/-- Right multiplication by `doublingUnit A` identifies `inl b * doublingUnit A` with `inr b`. -/
theorem inl_mul_doublingUnit_eq_inr (b : A) : inl b * doublingUnit A = inr b := by ext <;> simp

/-- Left multiplication by `doublingUnit A` conjugates a base element:
$\ell \iota(a) = \langle 0, \bar{a} \rangle$. -/
theorem doublingUnit_mul_inl (a : A) : doublingUnit A * inl a = inr (star a) := by ext <;> simp

/-- Graded multiplication rule $\iota(a) \cdot \mathrm{inr}(d) = \mathrm{inr}(d a)$. -/
theorem inl_mul_inr (a d : A) : inl a * inr d = inr (d * a) := by ext <;> simp

/-- Graded multiplication rule $\mathrm{inr}(b) \cdot \iota(c) = \mathrm{inr}(b \bar{c})$. -/
theorem inr_mul_inl (b c : A) : inr b * inl c = inr (b * star c) := by ext <;> simp

/-- Graded multiplication rule $\mathrm{inr}(b) \cdot \mathrm{inr}(d) = -\iota(\bar{d} b)$. -/
theorem inr_mul_inr (b d : A) : inr b * inr d = -inl (star d * b) := by ext <;> simp

/-- Coordinate decomposition of `x : CayleyDickson A` into `inl x.fst + inr x.snd`. -/
theorem decomp_inl_inr (x : CayleyDickson A) : x = inl x.fst + inr x.snd := by ext <;> simp

/-- **Canonical Cayley--Dickson doubling decomposition**: every $x \in \mathrm{CD}(A)$ writes as
$x = \iota(x_1) + \iota(x_2) \ell$. -/
theorem decomp_inl_doublingUnit (x : CayleyDickson A) :
    x = inl x.fst + inl x.snd * doublingUnit A := by
  rw [inl_mul_doublingUnit_eq_inr, ← decomp_inl_inr]

/-- Uniqueness of the decomposition $\iota(a) + \iota(b) \ell$ in `CayleyDickson A`. -/
theorem inl_add_inl_mul_doublingUnit_eq_iff {a₁ b₁ a₂ b₂ : A} :
    inl a₁ + inl b₁ * doublingUnit A = inl a₂ + inl b₂ * doublingUnit A ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  simp [CayleyDickson.ext_iff]

end BaseEmbedding

section RelativeNormAndTrace

variable {A : Type*} [CommRing A] [StarRing A]

/-- The **relative Cayley--Dickson norm** $N_{\mathrm{CD}}(a, b) = a \bar{a} + \bar{b} b \in A$
for a commutative ring `A` with involution. -/
def cdNorm (x : CayleyDickson A) : A := x.fst * star x.fst + star x.snd * x.snd

/-- Definitional unfolding of `TauCeti.CayleyDickson.cdNorm`. -/
theorem cdNorm_def (x : CayleyDickson A) :
    cdNorm x = x.fst * star x.fst + star x.snd * x.snd := by rfl

/-- The relative Cayley--Dickson norm of `0` is `0`. -/
@[simp, grind =] theorem cdNorm_zero : cdNorm (0 : CayleyDickson A) = 0 := by simp [cdNorm_def]

/-- The relative Cayley--Dickson norm of `1` is `1`. -/
@[simp, grind =] theorem cdNorm_one : cdNorm (1 : CayleyDickson A) = 1 := by simp [cdNorm_def]

/-- The relative Cayley--Dickson norm is invariant under `star`. -/
@[simp, grind =] theorem cdNorm_star (x : CayleyDickson A) : cdNorm (star x) = cdNorm x := by
  simp only [cdNorm_def, star_fst, star_snd, star_star, star_neg, neg_mul_neg]; ring

/-- The relative Cayley--Dickson norm is invariant under negation. -/
@[simp, grind =] theorem cdNorm_neg (x : CayleyDickson A) : cdNorm (-x) = cdNorm x := by
  simp [cdNorm_def]

/-- The relative Cayley--Dickson norm of `doublingUnit A` is `1`. -/
@[simp, grind =] theorem cdNorm_doublingUnit : cdNorm (doublingUnit A) = 1 := by simp [cdNorm_def]

/-- The relative Cayley--Dickson norm of `inl a` is `a * star a`. -/
@[simp, grind =] theorem cdNorm_inl (a : A) : cdNorm (inl a) = a * star a := by simp [cdNorm_def]

/-- The relative Cayley--Dickson norm of `inr b` is `star b * b`. -/
@[simp, grind =] theorem cdNorm_inr (b : A) : cdNorm (inr b) = star b * b := by simp [cdNorm_def]

/-- Every relative Cayley--Dickson norm is fixed by `star`. -/
@[simp, grind =] theorem star_cdNorm (x : CayleyDickson A) : star (cdNorm x) = cdNorm x := by
  simp only [cdNorm_def, star_add, star_mul, star_star]

/-- Over any commutative ring `A` with involution, the relative Cayley--Dickson norm is
multiplicative: $N_{\mathrm{CD}}(x y) = N_{\mathrm{CD}}(x) N_{\mathrm{CD}}(y)$. -/
@[simp, grind =]
theorem cdNorm_mul (x y : CayleyDickson A) : cdNorm (x * y) = cdNorm x * cdNorm y := by
  simp only [cdNorm_def, mul_fst, mul_snd, star_add, star_sub, star_mul, star_star]
  ring

/-- The **relative Cayley--Dickson trace** $T_{\mathrm{CD}}(a, b) = a + \bar{a} \in A$ for a
commutative ring `A` with involution. -/
def cdTrace (x : CayleyDickson A) : A := x.fst + star x.fst

/-- Definitional unfolding of `TauCeti.CayleyDickson.cdTrace`. -/
theorem cdTrace_def (x : CayleyDickson A) : cdTrace x = x.fst + star x.fst := by rfl

/-- The relative Cayley--Dickson trace of `0` is `0`. -/
@[simp, grind =] theorem cdTrace_zero : cdTrace (0 : CayleyDickson A) = 0 := by simp [cdTrace_def]

/-- The relative Cayley--Dickson trace of `1` is `2`. -/
@[simp, grind =] theorem cdTrace_one : cdTrace (1 : CayleyDickson A) = 2 := by
  simp [cdTrace_def, one_add_one_eq_two]

/-- The relative Cayley--Dickson trace is invariant under `star`. -/
@[simp, grind =] theorem cdTrace_star (x : CayleyDickson A) : cdTrace (star x) = cdTrace x := by
  simp only [cdTrace_def, star_fst, star_star, add_comm]

/-- The relative Cayley--Dickson trace preserves negation. -/
@[simp, grind =] theorem cdTrace_neg (x : CayleyDickson A) : cdTrace (-x) = -cdTrace x := by
  simp only [cdTrace_def, neg_fst, star_neg]; ring

/-- The relative Cayley--Dickson trace is additive. -/
@[simp, grind =] theorem cdTrace_add (x y : CayleyDickson A) :
    cdTrace (x + y) = cdTrace x + cdTrace y := by simp only [cdTrace_def, add_fst, star_add]; ring

/-- The relative Cayley--Dickson trace preserves subtraction. -/
@[simp, grind =] theorem cdTrace_sub (x y : CayleyDickson A) :
    cdTrace (x - y) = cdTrace x - cdTrace y := by simp only [cdTrace_def, sub_fst, star_sub]; ring

/-- The relative Cayley--Dickson trace of `doublingUnit A` is `0`. -/
@[simp, grind =] theorem cdTrace_doublingUnit : cdTrace (doublingUnit A) = 0 := by
  simp [cdTrace_def]

/-- The relative Cayley--Dickson trace of `inl a` is `a + star a`. -/
@[simp, grind =] theorem cdTrace_inl (a : A) : cdTrace (inl a) = a + star a := by rfl

/-- The relative Cayley--Dickson trace of `inr b` is `0`. -/
@[simp, grind =] theorem cdTrace_inr (b : A) : cdTrace (inr b) = 0 := by simp [cdTrace_def]

/-- Every relative Cayley--Dickson trace is fixed by `star`. -/
@[simp, grind =] theorem star_cdTrace (x : CayleyDickson A) : star (cdTrace x) = cdTrace x := by
  simp only [cdTrace_def, star_add, star_star, add_comm]

/-- Symmetry of the relative Cayley--Dickson trace on products:
$T_{\mathrm{CD}}(x y) = T_{\mathrm{CD}}(y x)$. -/
theorem cdTrace_mul_comm (x y : CayleyDickson A) : cdTrace (x * y) = cdTrace (y * x) := by
  simp only [cdTrace_def, mul_fst, star_sub, star_mul, star_star]
  ring

/-- In `CayleyDickson A` over a commutative ring `A` with involution,
$x + \bar{x} = \iota(T_{\mathrm{CD}}(x))$. -/
theorem self_add_star_eq_cdTrace (x : CayleyDickson A) : x + star x = inl (cdTrace x) := by
  ext <;> simp [cdTrace_def]

/-- Mirror form $\bar{x} + x = \iota(T_{\mathrm{CD}}(x))$ of `self_add_star_eq_cdTrace`. -/
theorem star_add_self_eq_cdTrace (x : CayleyDickson A) : star x + x = inl (cdTrace x) := by
  rw [add_comm, self_add_star_eq_cdTrace]

/-- In `CayleyDickson A` over a commutative ring `A` with involution,
$x \bar{x} = \iota(N_{\mathrm{CD}}(x))$. -/
theorem self_mul_star_eq_cdNorm (x : CayleyDickson A) : x * star x = inl (cdNorm x) := by
  ext <;> simp [cdNorm_def]

/-- In `CayleyDickson A` over a commutative ring `A` with involution,
$\bar{x} x = \iota(N_{\mathrm{CD}}(x))$. -/
theorem star_mul_self_eq_cdNorm (x : CayleyDickson A) : star x * x = inl (cdNorm x) := by
  ext
  · simp [cdNorm_def]; ring
  · simp

/-- Quadratic rank-two equation in `CayleyDickson A` over any commutative ring `A` with involution:
$x^2 = \iota(T_{\mathrm{CD}}(x)) x - \iota(N_{\mathrm{CD}}(x))$. -/
theorem mul_self_eq_cdTrace_sub_cdNorm (x : CayleyDickson A) :
    x * x = inl (cdTrace x) * x - inl (cdNorm x) := by
  ext <;> simp [cdTrace_def, cdNorm_def] <;> ring

end RelativeNormAndTrace

end TauCeti.CayleyDickson

/-! ### 3. Canonical `StarRing` on `TauCeti.Octonion R` and the Cayley--Dickson ladder -/

section StarMulAlternativity

/-- In any magma equipped with an anti-multiplicative involution `StarMul`, left alternativity is
equivalent to right alternativity. -/
theorem isLeftAlternative_iff_isRightAlternative_of_starMul {B : Type*} [Mul B] [StarMul B] :
    IsLeftAlternative B ↔ IsRightAlternative B := by
  rw [isLeftAlternative_iff, isRightAlternative_iff]
  refine ⟨fun h x y ↦ star_injective ?_, fun h x y ↦ star_injective ?_⟩
  · simpa only [star_mul] using (h (star y) (star x)).symm
  · simpa only [star_mul] using (h (star y) (star x)).symm

end StarMulAlternativity

namespace TauCeti.Octonion

section StarStructure

variable {R : Type*} [CommRing R]

/-- Canonical involution `star x = conj x` on Zorn's split octonions `TauCeti.Octonion R`. -/
instance instStar : Star (Octonion R) := ⟨fun x ↦ conj x⟩

/-- Definitional equality `star x = conj x` on `TauCeti.Octonion R`. -/
theorem star_def (x : Octonion R) : star x = conj x := by rfl

/-- Top-left scalar coordinate of `star x` is `x.b`. -/
@[simp, grind =] theorem star_a (x : Octonion R) : (star x).a = x.b := by rw [star_def, conj_a]

/-- Bottom-right scalar coordinate of `star x` is `x.a`. -/
@[simp, grind =] theorem star_b (x : Octonion R) : (star x).b = x.a := by rw [star_def, conj_b]

/-- Top-right vector coordinate of `star x` is `-x.v`. -/
@[simp, grind =] theorem star_v (x : Octonion R) : (star x).v = -x.v := by rw [star_def, conj_v]

/-- Bottom-left vector coordinate of `star x` is `-x.w`. -/
@[simp, grind =] theorem star_w (x : Octonion R) : (star x).w = -x.w := by rw [star_def, conj_w]

/-- `TauCeti.Octonion R` is a `StarRing` under octonion conjugation `conj`. -/
instance instStarRing : StarRing (Octonion R) where
  star_involutive := conj_conj
  star_mul := conj_mul
  star_add := map_add conj

/-- Octonion conjugation `star` on `TauCeti.Octonion R` is `R`-linear. -/
instance instIsLinearStar : PaperLib.StructurableAlgebra.IsLinearStar R (Octonion R) where
  star_smul := LinearMap.map_smul conj

/-- Octonion conjugation `star` preserves `Octonion.norm`. -/
@[simp, grind =] theorem norm_star (x : Octonion R) : norm (star x) = norm x := norm_conj x

/-- Octonion conjugation `star` preserves `Octonion.trace`. -/
theorem trace_star (x : Octonion R) : trace (star x) = trace x := trace_conj x

/-- Right norm identity `x * star x = norm x • 1` in `Octonion R`. -/
@[simp, grind =] theorem self_mul_star (x : Octonion R) : x * star x = norm x • 1 :=
  self_mul_conj x

/-- Left norm identity `star x * x = norm x • 1` in `Octonion R`. -/
@[simp, grind =] theorem star_mul_self (x : Octonion R) : star x * x = norm x • 1 :=
  conj_mul_self x

/-- In `Octonion R`, `x + star x` equals `trace x • 1`. -/
theorem self_add_star (x : Octonion R) : x + star x = trace x • 1 := add_conj x

/-- Mirror form `star x + x = trace x • 1` on `Octonion R`. -/
theorem star_add_self (x : Octonion R) : star x + x = trace x • 1 := by
  rw [add_comm, self_add_star]

/-- Expressing `star x` as `trace x • 1 - x` on `Octonion R`. -/
theorem star_eq_trace_smul_one_sub (x : Octonion R) :
    star x = trace x • (1 : Octonion R) - x := conj_eq_trace_smul_one_sub x

/-- An octonion is imaginary (`trace x = 0`) if and only if `star x = -x`. -/
theorem mem_imaginary_iff_star_eq_neg {x : Octonion R} :
    x ∈ imaginary R ↔ star x = -x := mem_imaginary_iff_conj_eq_neg

end StarStructure

end TauCeti.Octonion

namespace TauCeti.CayleyDickson

section LadderCriteria

variable {A : Type*} [NonAssocRing A] [StarRing A]

/-- **Kaplansky--Dickson commutativity criterion**: the Cayley--Dickson double `CayleyDickson A`
has commutative multiplication if and only if `A` is commutative and its involution `star` is the
identity. -/
theorem forall_mul_comm_iff :
    (∀ x y : CayleyDickson A, x * y = y * x) ↔
      (∀ a b : A, a * b = b * a) ∧ (∀ a : A, star a = a) := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_, fun a ↦ ?_⟩, fun ⟨hcomm, hstar⟩ x y ↦ ?_⟩
  · exact inl_injective (by rw [map_mul, map_mul, h (inl a) (inl b)])
  · have ha := congrArg snd (h (doublingUnit A) (inl a))
    simpa only [doublingUnit_mul_inl, inl_mul_doublingUnit_eq_inr, inr_snd] using ha
  · ext
    · simp only [mul_fst, hstar, hcomm x.fst y.fst, hcomm y.snd x.snd]
    · simp only [mul_snd, hstar, hcomm y.snd x.fst, hcomm x.snd y.fst, add_comm]

/-- Bundled `Std.Commutative` and `TrivialStar` form of `forall_mul_comm_iff`. -/
theorem commutative_mul_iff :
    Std.Commutative (· * · : CayleyDickson A → CayleyDickson A → CayleyDickson A) ↔
      Std.Commutative (· * · : A → A → A) ∧ TrivialStar A := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun ⟨⟨hc⟩, ⟨hs⟩⟩ ↦ ⟨forall_mul_comm_iff.mpr ⟨hc, hs⟩⟩⟩
  obtain ⟨hc, hs⟩ := forall_mul_comm_iff.mp h
  exact ⟨⟨hc⟩, ⟨hs⟩⟩

/-- **Kaplansky--Dickson associativity criterion**: the Cayley--Dickson double `CayleyDickson A`
is associative if and only if `A` is both commutative and associative. -/
theorem forall_mul_assoc_iff :
    (∀ x y z : CayleyDickson A, x * y * z = x * (y * z)) ↔
      (∀ a b : A, a * b = b * a) ∧ (∀ a b c : A, a * b * c = a * (b * c)) := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩, fun ⟨hcomm, hassoc⟩ x y z ↦ ?_⟩
  · have hab := congrArg snd (h (inl a) (inl b) (doublingUnit A))
    simpa only [← map_mul, inl_mul_doublingUnit_eq_inr, inl_mul_inr, inr_snd] using hab
  · exact inl_injective (by simp only [map_mul, h (inl a) (inl b) (inl c)])
  · let _ : CommRing A :=
      { (inferInstance : NonAssocRing A) with
        mul_assoc := hassoc
        mul_comm := hcomm }
    ext <;> simp only [mul_fst, mul_snd, star_add, star_sub, star_mul, star_star] <;> ring

/-- Bundled `Std.Associative` and `Std.Commutative` form of `forall_mul_assoc_iff`. -/
theorem associative_mul_iff :
    Std.Associative (· * · : CayleyDickson A → CayleyDickson A → CayleyDickson A) ↔
      Std.Commutative (· * · : A → A → A) ∧ Std.Associative (· * · : A → A → A) := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun ⟨⟨hc⟩, ⟨ha⟩⟩ ↦ ⟨forall_mul_assoc_iff.mpr ⟨hc, ha⟩⟩⟩
  obtain ⟨hc, ha⟩ := forall_mul_assoc_iff.mp h
  exact ⟨⟨hc⟩, ⟨ha⟩⟩

/-- **Retention of flexibility under Cayley--Dickson doubling**: if `A` is a unital alternative
`R`-algebra whose traces `a + star a` and norms `a * star a` lie in `R • 1`, then
`CayleyDickson A` is flexible. -/
theorem isFlexible_of_isAlternative_of_conic (R : Type*) [CommRing R]
    [IsAlternative A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (htr : ∀ a : A, ∃ r : R, a + star a = r • (1 : A))
    (hnm : ∀ a : A, ∃ s : R, a * star a = s • (1 : A)) :
    IsFlexible (CayleyDickson A) where
  flexible x y := by
    have hcomm_norm (a : A) : star a * a = a * star a := by
      obtain ⟨r, ha⟩ := htr a
      rw [eq_sub_of_add_eq' ha, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have hcancel_l (a u : A) : star a * (a * u) = star a * a * u := by
      obtain ⟨r, ha⟩ := htr a
      refine (sub_eq_zero.mp ?_).symm
      rw [← associator_apply, eq_sub_of_add_eq' ha, sub_eq_add_neg,
        TauCeti.associator_add_left, TauCeti.associator_smul_left, TauCeti.associator_one_left,
        smul_zero, zero_add, associator_apply, neg_mul, neg_mul, IsLeftAlternative.left_alt,
        neg_mul, sub_self]
    have hcancel_r (u a : A) : u * star a * a = u * (star a * a) := by
      obtain ⟨r, ha⟩ := htr a
      refine sub_eq_zero.mp ?_
      rw [← associator_apply, eq_sub_of_add_eq' ha, sub_eq_add_neg,
        TauCeti.associator_add_middle, TauCeti.associator_smul_middle,
        TauCeti.associator_one_middle, smul_zero, zero_add, associator_apply, mul_neg, neg_mul,
        IsRightAlternative.right_alt, neg_mul, mul_neg, sub_self]
    obtain ⟨ra, ha⟩ := htr x.fst
    obtain ⟨rc, hc⟩ := htr y.fst
    obtain ⟨rd, hd⟩ := htr y.snd
    obtain ⟨rbd, hbd⟩ := htr (star x.snd * y.snd)
    obtain ⟨nb, hnb⟩ := hnm x.snd
    have hsa : star x.fst = ra • (1 : A) - x.fst := eq_sub_of_add_eq' ha
    have hsc : star y.fst = rc • (1 : A) - y.fst := eq_sub_of_add_eq' hc
    have hsd : star y.snd = rd • (1 : A) - y.snd := eq_sub_of_add_eq' hd
    have hsbd : star y.snd * x.snd = rbd • (1 : A) - star x.snd * y.snd := by
      have h := eq_sub_of_add_eq' hbd
      rwa [star_mul, star_star] at h
    ext
    · simp only [mul_fst, mul_snd, star_add, star_mul, star_star, add_mul, mul_add,
        sub_mul, mul_sub]
      rw [IsFlexible.flexible x.fst y.fst, hcancel_l x.snd (star y.fst),
        hcancel_r (star y.fst) x.snd, hcomm_norm x.snd, hnb, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]
      have hassoc : x.fst * star y.snd * x.snd =
          x.fst * (star y.snd * x.snd) - associator (star x.snd) y.snd x.fst := by
        obtain ⟨rb, hb⟩ := htr x.snd
        have hsb : star x.snd = rb • (1 : A) - x.snd := eq_sub_of_add_eq' hb
        have heq : associator x.fst (star y.snd) x.snd =
            -associator (star x.snd) y.snd x.fst := by
          rw [hsd, hsb, sub_eq_add_neg, sub_eq_add_neg, TauCeti.associator_add_middle,
            TauCeti.associator_add_left, TauCeti.associator_smul_middle,
            TauCeti.associator_smul_left, TauCeti.associator_one_middle,
            TauCeti.associator_one_left, smul_zero, smul_zero, zero_add, zero_add]
          have hn1 : associator x.fst (-y.snd) x.snd = -associator x.fst y.snd x.snd := by
            simp only [associator_apply, mul_neg, neg_mul]; abel
          have hn2 : associator (-x.snd) y.snd x.fst = -associator x.snd y.snd x.fst := by
            simp only [associator_apply, neg_mul]; abel
          rw [hn1, hn2, associator_swap_outer x.fst y.snd x.snd, neg_neg]
        have happ := associator_apply x.fst (star y.snd) x.snd
        rw [heq] at happ
        rw [← sub_zero (x.fst * (star y.snd * x.snd) - _), ← sub_eq_zero.mpr happ]
        abel
      rw [hassoc, associator_apply, hsbd]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      abel
    · simp only [mul_fst, mul_snd, star_sub, star_mul, star_star, add_mul, mul_sub]
      rw [hsa, hsc]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
        smul_smul, mul_comm ra rc]
      abel

end LadderCriteria

section SedenionLadder

variable {R : Type*} [CommRing R]

/-- The Cayley--Dickson octonion double `CayleyDickson ℍ[R]` is associative if and only if
`(2 : R) = 0`. -/
theorem associative_mul_quaternion_iff :
    Std.Associative (· * · : CayleyDickson ℍ[R] → CayleyDickson ℍ[R] → CayleyDickson ℍ[R]) ↔
      (2 : R) = 0 := by
  rw [associative_mul_iff, and_iff_left ⟨mul_assoc⟩]
  refine ⟨fun h ↦ ?_, fun h2 ↦ ⟨fun p q ↦ ?_⟩⟩
  · have hij := congrArg QuaternionAlgebra.imK (h.comm ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
    simp only [Quaternion.imK_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub]
      at hij
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := congrArg (1 + ·) hij
      _ = 0 := add_neg_cancel 1
  · have hneg (v : R) : -v = v := by
      calc -v = v - 2 * v := by ring
        _ = v := by rw [h2, zero_mul, sub_zero]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, sub_eq_add_neg, hneg] <;> ring

variable (R) in
/-- The `16`-dimensional Cayley--Dickson sedenion algebra `CayleyDickson (Octonion R)` has
`R`-rank `16` over any commutative ring `R` satisfying `StrongRankCondition`. -/
theorem finrank_cayleyDickson_octonion [StrongRankCondition R] :
    Module.finrank R (CayleyDickson (Octonion R)) = 16 := by
  rw [finrank_eq, Octonion.finrank_eq_eight]

/-- Over every commutative ring `R`, the sedenion double `CayleyDickson (Octonion R)` is
flexible. -/
instance instIsFlexibleCayleyDicksonOctonion : IsFlexible (CayleyDickson (Octonion R)) :=
  isFlexible_of_isAlternative_of_conic R (fun a ↦ ⟨Octonion.trace a, Octonion.self_add_star a⟩)
    (fun a ↦ ⟨Octonion.norm a, Octonion.self_mul_star a⟩)

/-- **Loss of left alternativity at the sedenion step**: over any nontrivial commutative ring `R`,
the `16`-dimensional double `CayleyDickson (Octonion R)` is not left alternative. -/
theorem not_isLeftAlternative_cayleyDickson_octonion [Nontrivial R] :
    ¬ IsLeftAlternative (CayleyDickson (Octonion R)) := by
  intro h
  let x₀ : Octonion R := ⟨0, 0, ![1, 0, 0], 0⟩
  let y₀ : Octonion R := ⟨0, 0, 0, ![1, 0, 0]⟩
  let z₀ : Octonion R := ⟨0, 0, ![0, 1, 0], 0⟩
  have hx₀ : x₀ * x₀ = 0 := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [x₀]
  have hz₀ : z₀ * z₀ = 0 := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [z₀]
  have hsx₀ : star x₀ = -x₀ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [x₀]
  have hsy₀ : star y₀ = -y₀ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [y₀]
  have hsz₀ : star z₀ = -z₀ := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [z₀]
  let a : CayleyDickson (Octonion R) := ⟨z₀, x₀⟩
  let b : CayleyDickson (Octonion R) := ⟨y₀, 0⟩
  have haa : a * a = 0 := by ext <;> simp [a, hx₀, hz₀, hsx₀, hsz₀]
  have hab : (a * (a * b)).snd = -(x₀ * y₀ * z₀) + x₀ * (y₀ * z₀) := by
    simp [a, b, hsy₀, hsz₀]
  have heq := congrArg snd (h.left_alt a b)
  rw [haa, zero_mul, zero_snd, hab] at heq
  have hv := congrArg (fun w : Octonion R ↦ w.v 1) heq
  simp only [x₀, y₀, z₀, Octonion.add_v, Octonion.neg_v, Octonion.zero_v,
    Octonion.mul_v, Octonion.mul_a, Octonion.mul_b, Octonion.mul_w, mul_zero,
    Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty,
    mul_one, add_zero, zero_add, one_smul, zero_smul, smul_zero, Pi.zero_apply, Pi.add_apply,
    Pi.neg_apply, LinearMap.zero_apply, map_zero, sub_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hv
  exact one_ne_zero (neg_eq_zero.mp hv.symm)

/-- **Loss of right alternativity at the sedenion step**: over any nontrivial commutative ring `R`,
`CayleyDickson (Octonion R)` is not right alternative. -/
theorem not_isRightAlternative_cayleyDickson_octonion [Nontrivial R] :
    ¬ IsRightAlternative (CayleyDickson (Octonion R)) := by
  rw [← isLeftAlternative_iff_isRightAlternative_of_starMul]
  exact not_isLeftAlternative_cayleyDickson_octonion

/-- **Loss of alternativity at the sedenion step**: over any nontrivial commutative ring `R`,
`CayleyDickson (Octonion R)` is not alternative. -/
theorem not_isAlternative_cayleyDickson_octonion [Nontrivial R] :
    ¬ IsAlternative (CayleyDickson (Octonion R)) :=
  fun h ↦ not_isLeftAlternative_cayleyDickson_octonion h.toIsLeftAlternative

end SedenionLadder

end TauCeti.CayleyDickson

/-! ### 4. Bundled split Cayley--Dickson `RingEquiv` and separation of real octonion forms -/

namespace TauCeti.Octonion

section CayleyDicksonRingEquiv

variable (R : Type*) [CommRing R]

/-- **Zorn's split octonion Cayley--Dickson isomorphism** bundled as a `RingEquiv`:
`CayleyDickson ℍ[R,0,1,1] ≃+* Octonion R`, upgrading `TauCeti.Octonion.cayleyDicksonEquiv`. -/
def cayleyDicksonRingEquiv : CayleyDickson ℍ[R,0,1,1] ≃+* Octonion R where
  __ := cayleyDicksonEquiv R
  map_mul' := cayleyDicksonEquiv_mul

/-- Definitional agreement of `cayleyDicksonRingEquiv` with `cayleyDicksonEquiv`. -/
theorem cayleyDicksonRingEquiv_def :
    (cayleyDicksonRingEquiv R : CayleyDickson ℍ[R,0,1,1] → Octonion R) =
      cayleyDicksonEquiv R := by rfl

variable {R}

/-- Pointwise agreement of `cayleyDicksonRingEquiv R` with `cayleyDicksonEquiv R`. -/
theorem cayleyDicksonRingEquiv_apply (x : CayleyDickson ℍ[R,0,1,1]) :
    cayleyDicksonRingEquiv R x = cayleyDicksonEquiv R x := by rfl

/-- Pointwise agreement of `(cayleyDicksonRingEquiv R).symm` with `(cayleyDicksonEquiv R).symm`. -/
theorem cayleyDicksonRingEquiv_symm_apply (z : Octonion R) :
    (cayleyDicksonRingEquiv R).symm z = (cayleyDicksonEquiv R).symm z := by rfl

/-- Top-left scalar coordinate of `cayleyDicksonRingEquiv R x`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_apply_a (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonRingEquiv R x).a = x.fst.re + x.fst.imI := by
  rw [cayleyDicksonRingEquiv_apply, cayleyDicksonEquiv_apply_a]

/-- Bottom-right scalar coordinate of `cayleyDicksonRingEquiv R x`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_apply_b (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonRingEquiv R x).b = x.fst.re := by
  rw [cayleyDicksonRingEquiv_apply, cayleyDicksonEquiv_apply_b]

/-- Top-right vector coordinate of `cayleyDicksonRingEquiv R x`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_apply_v (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonRingEquiv R x).v =
      ![x.fst.imJ + x.fst.imK, x.snd.re + x.snd.imI, x.snd.imJ] := by
  rw [cayleyDicksonRingEquiv_apply, cayleyDicksonEquiv_apply_v]

/-- Bottom-left vector coordinate of `cayleyDicksonRingEquiv R x`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_apply_w (x : CayleyDickson ℍ[R,0,1,1]) :
    (cayleyDicksonRingEquiv R x).w =
      ![x.fst.imJ, -x.snd.re, x.snd.imJ + x.snd.imK] := by
  rw [cayleyDicksonRingEquiv_apply, cayleyDicksonEquiv_apply_w]

/-- First split-quaternion coordinate of `(cayleyDicksonRingEquiv R).symm z`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_symm_apply_fst (z : Octonion R) :
    ((cayleyDicksonRingEquiv R).symm z).fst = ⟨z.b, z.a - z.b, z.w 0, z.v 0 - z.w 0⟩ := by
  rw [cayleyDicksonRingEquiv_symm_apply, cayleyDicksonEquiv_symm_apply_fst]

/-- Second split-quaternion coordinate of `(cayleyDicksonRingEquiv R).symm z`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_symm_apply_snd (z : Octonion R) :
    ((cayleyDicksonRingEquiv R).symm z).snd =
      ⟨-z.w 1, z.v 1 + z.w 1, z.v 2, z.w 2 - z.v 2⟩ := by
  rw [cayleyDicksonRingEquiv_symm_apply, cayleyDicksonEquiv_symm_apply_snd]

/-- `cayleyDicksonRingEquiv` commutes with `star`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_map_star (x : CayleyDickson ℍ[R,0,1,1]) :
    cayleyDicksonRingEquiv R (star x) = star (cayleyDicksonRingEquiv R x) :=
  cayleyDicksonEquiv_star x

/-- `(cayleyDicksonRingEquiv R).symm` commutes with `star`. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_symm_map_star (z : Octonion R) :
    (cayleyDicksonRingEquiv R).symm (star z) = star ((cayleyDicksonRingEquiv R).symm z) :=
  cayleyDicksonEquiv_symm_conj z

/-- `cayleyDicksonRingEquiv` is `R`-linear on scalar multiples. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_map_smul (r : R) (x : CayleyDickson ℍ[R,0,1,1]) :
    cayleyDicksonRingEquiv R (r • x) = r • cayleyDicksonRingEquiv R x :=
  (cayleyDicksonEquiv R).map_smul r x

/-- `(cayleyDicksonRingEquiv R).symm` is `R`-linear on scalar multiples. -/
@[simp, grind =] theorem cayleyDicksonRingEquiv_symm_map_smul (r : R) (z : Octonion R) :
    (cayleyDicksonRingEquiv R).symm (r • z) = r • (cayleyDicksonRingEquiv R).symm z :=
  (cayleyDicksonEquiv R).symm.map_smul r z

/-- `cayleyDicksonRingEquiv` intertwines the split Cayley--Dickson norm and `Octonion.norm`. -/
@[simp, grind =] theorem norm_cayleyDicksonRingEquiv (x : CayleyDickson ℍ[R,0,1,1]) :
    norm (cayleyDicksonRingEquiv R x) = (x.fst * star x.fst).re + (x.snd * star x.snd).re :=
  norm_cayleyDicksonEquiv x

/-- `cayleyDicksonRingEquiv` intertwines the split Cayley--Dickson trace and `Octonion.trace`. -/
@[grind =] theorem trace_cayleyDicksonRingEquiv (x : CayleyDickson ℍ[R,0,1,1]) :
    trace (cayleyDicksonRingEquiv R x) = 2 * x.fst.re + x.fst.imI :=
  trace_cayleyDicksonEquiv x

end CayleyDicksonRingEquiv

end TauCeti.Octonion

/-- The Cayley--Dickson double `CayleyDickson ℍ[R,0,1,1]` of the split quaternions over any
commutative ring `R` is alternative. -/
instance instIsAlternativeCayleyDicksonSplitQuaternion {R : Type*} [CommRing R] :
    IsAlternative (TauCeti.CayleyDickson ℍ[R,0,1,1]) :=
  (TauCeti.Octonion.cayleyDicksonRingEquiv R).toMulEquiv.isAlternative_iff.mpr inferInstance

namespace TauCeti.CayleyDickson

section CompactOrderedForm

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over any linearly ordered commutative ring `R`, `CayleyDickson ℍ[R]` has no nonzero square-zero
elements: $x^2 = 0 \iff x = 0$. -/
theorem mul_self_eq_zero_iff {x : CayleyDickson ℍ[R]} : x * x = 0 ↔ x = 0 :=
  mul_self_eq_zero

/-- Over any linearly ordered commutative ring `R` (in particular over any linearly ordered field),
the only idempotents of `CayleyDickson ℍ[R]` are `0` and `1`. -/
@[simp] theorem mul_self_eq_self_iff {x : CayleyDickson ℍ[R]} : x * x = x ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have h0 : x * (x - 1) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
    exact (mul_eq_zero.mp h0).imp id sub_eq_zero.mp
  · rintro (rfl | rfl) <;> simp

end CompactOrderedForm

end TauCeti.CayleyDickson

namespace TauCeti.Octonion

section RealFormSeparation

/-- Over any nontrivial commutative ring `R`, Zorn's split octonion algebra `Octonion R` contains
a nonzero square-zero element $\langle 0, 0, e_0, 0 \rangle$. -/
private theorem exists_ne_zero_mul_self_eq_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ x : Octonion R, x ≠ 0 ∧ x * x = 0 := by
  refine ⟨⟨0, 0, Pi.single 0 1, 0⟩, fun h ↦ ?_, ?_⟩
  · have h0 := congrFun (congrArg v h) 0
    simp at h0
  · refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [cross_self]

/-- Over any nontrivial commutative ring `R`, `Octonion R` possesses a nontrivial idempotent
$e_1 = \langle 1, 0, 0, 0 \rangle \notin \{0, 1\}$. -/
theorem exists_idempotent_ne_zero_ne_one {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ e : Octonion R, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  refine ⟨⟨1, 0, 0, 0⟩, ?_, fun h0 ↦ one_ne_zero (congrArg a h0),
    fun h1 ↦ zero_ne_one (congrArg b h1)⟩
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

/-- **Non-embeddability of split octonions into compact octonions**: for any nontrivial commutative
ring `S` and any linearly ordered commutative ring `R`, no non-unital ring homomorphism
`Octonion S →ₙ+* CayleyDickson ℍ[R]` is injective. -/
theorem not_injective_nonUnitalRingHom_cayleyDickson_quaternion {S R : Type*} [CommRing S]
    [Nontrivial S] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : Octonion S →ₙ+* CayleyDickson ℍ[R]) : ¬ Function.Injective f := by
  intro hf
  obtain ⟨z, hz0, hzz⟩ := exists_ne_zero_mul_self_eq_zero (R := S)
  have hfz : f z * f z = 0 := by rw [← map_mul, hzz, map_zero]
  exact hz0 (hf ((CayleyDickson.mul_self_eq_zero_iff.mp hfz).trans (map_zero f).symm))

/-- **Separation of split and compact octonion forms**: over any linearly ordered commutative ring
`R`, `Octonion R` and `CayleyDickson ℍ[R]` are not isomorphic as rings. -/
theorem isEmpty_ringEquiv_cayleyDickson_quaternion (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] : IsEmpty (Octonion R ≃+* CayleyDickson ℍ[R]) :=
  ⟨fun e ↦ not_injective_nonUnitalRingHom_cayleyDickson_quaternion e.toNonUnitalRingHom
    e.injective⟩

/-- Symmetric `IsEmpty` form of `isEmpty_ringEquiv_cayleyDickson_quaternion`. -/
theorem isEmpty_cayleyDickson_quaternion_ringEquiv (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] : IsEmpty (CayleyDickson ℍ[R] ≃+* Octonion R) :=
  ⟨fun e ↦ (isEmpty_ringEquiv_cayleyDickson_quaternion R).false e.symm⟩

/-- In particular, the split real octonions `Octonion ℝ` and the compact division octonions
`DivisionOctonionReal = CayleyDickson ℍ[ℝ]` are non-isomorphic rings. -/
theorem isEmpty_ringEquiv_divisionOctonionReal :
    IsEmpty (Octonion ℝ ≃+* DivisionOctonionReal) :=
  isEmpty_ringEquiv_cayleyDickson_quaternion ℝ

end RealFormSeparation

end TauCeti.Octonion

/-! ### 5. Characteristic-free Allison structurability of conic alternative and octonion algebras -/

namespace StructurableAlgebra

open PaperLib.StructurableAlgebra

private lemma alt_triple_block {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]
    (a b c z : A) :
    2 • associator (a * b) c z - 2 • (associator a z b * c) -
      (z * a * b * c - z * (a * b * c)) + (a * (b * z) * c - a * b * (z * c)) = 0 := by
  have h1 : a * (b * z) * c - a * b * (z * c) =
      associator (a * b) z c - associator a b z * c := by
    simp only [associator_apply, sub_mul]; abel
  have h2 : associator (a * b) z c = -associator (a * b) c z :=
    associator_swap_right (a * b) c z
  have h3 : associator a b z = -associator a z b :=
    associator_swap_right a z b
  have h4 : z * a * b * c - z * (a * b * c) =
      associator z a b * c + associator z (a * b) c := by
    simp only [associator_apply, sub_mul]; abel
  have h5 : associator z a b = -associator a z b :=
    associator_swap_left a z b
  have h6 : associator z (a * b) c = associator (a * b) c z :=
    (associator_cycle_left z (a * b) c).symm
  rw [h1, h2, h3, h4, h5, h6]
  simp only [two_smul, neg_mul]
  abel

private lemma eq_zero_of_sub_blocks_eq_zero {G : Type*} [AddCommGroup G] {u b₁ b₂ b₃ : G}
    (hu : u - (b₁ + b₂ - b₃) = 0) (h₁ : b₁ = 0) (h₂ : b₂ = 0) (h₃ : b₃ = 0) : u = 0 := by
  rw [h₁, h₂, h₃, add_zero, sub_self, sub_zero] at hu
  exact hu

/-- **Characteristic-free structurability of alternative algebras with scalar trace**: every unital
alternative `R`-algebra `A` equipped with an `R`-linear involution `star` satisfying
`∀ z : A, ∃ r : R, z + star z = r • 1` is an Allison structurable algebra over `R`. -/
theorem isStructurable_of_alternative_of_add_star_eq_smul_one (R A : Type*) [CommRing R]
    [NonAssocRing A] [StarRing A] [IsAlternative A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] [IsLinearStar R A]
    (htr : ∀ z : A, ∃ r : R, z + star z = r • (1 : A)) :
    IsStructurable R A where
  lie_leftOp_tripleOp x y z := by
    obtain ⟨r, hz⟩ := htr z
    have hsz : star z = r • (1 : A) - z := eq_sub_of_add_eq' hz
    ext w
    suffices h : leftOp R z (tripleOp R x y w) - tripleOp R x y (leftOp R z w) -
        tripleOp R (leftOp R z x) y w + tripleOp R x (leftOp R (star z) y) w = 0 by
      simpa only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
        sub_eq_zero] using eq_of_sub_eq_zero (by rw [← h]; abel)
    simp only [leftOp_apply, tripleOp_apply, star_add, star_sub, star_mul, star_star]
    rw [hsz]
    simp only [add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub]
    have b₁ := alt_triple_block x (star y) w z
    have b₂ := alt_triple_block w (star y) x z
    have b₃ := alt_triple_block w (star x) y z
    simp only [associator_apply, two_smul, sub_mul] at b₁ b₂ b₃
    exact eq_zero_of_sub_blocks_eq_zero (by abel) b₁ b₂ b₃

end StructurableAlgebra

section RingEquivStructurable

variable {R A B : Type*} [CommRing R] [NonAssocRing A] [StarRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [NonAssocRing B] [StarRing B] [Module R B]
  [SMulCommClass R B B] [IsScalarTower R B B]

/-- Transfer of `PaperLib.StructurableAlgebra.IsStructurable` across an `R`-linear,
`star`-preserving ring equivalence `e : A ≃+* B`. -/
theorem RingEquiv.isStructurable_iff (e : A ≃+* B)
    (hsmul : ∀ (r : R) (x : A), e (r • x) = r • e x)
    (hstar : ∀ x : A, e (star x) = star (e x)) :
    PaperLib.StructurableAlgebra.IsStructurable R A ↔
      PaperLib.StructurableAlgebra.IsStructurable R B := by
  have hV (x y w : A) :
      e (PaperLib.StructurableAlgebra.tripleOp R x y w) =
        PaperLib.StructurableAlgebra.tripleOp R (e x) (e y) (e w) := by
    simp only [PaperLib.StructurableAlgebra.tripleOp_apply, map_sub, map_add, map_mul, hstar]
  have hT (z w : A) :
      e (PaperLib.StructurableAlgebra.leftOp R z w) =
        PaperLib.StructurableAlgebra.leftOp R (e z) (e w) := by
    rw [PaperLib.StructurableAlgebra.leftOp_def, PaperLib.StructurableAlgebra.leftOp_def,
      ← map_one e, hV]
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · have _ : PaperLib.StructurableAlgebra.IsLinearStar R B :=
      ⟨fun r y ↦ by
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [← hsmul, ← hstar, PaperLib.StructurableAlgebra.star_smul, hsmul, hstar]⟩
    refine { lie_leftOp_tripleOp := fun x y z ↦ ?_ }
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    ext w
    obtain ⟨w, rfl⟩ := e.surjective w
    have h := LinearMap.congr_fun (hA.lie_leftOp_tripleOp x y z) w
    simpa only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, map_sub,
      hT, hV, hstar] using congrArg e h
  · have _ : PaperLib.StructurableAlgebra.IsLinearStar R A :=
      ⟨fun r x ↦ e.injective
        (by rw [hstar, hsmul, PaperLib.StructurableAlgebra.star_smul, hsmul, hstar])⟩
    refine { lie_leftOp_tripleOp := fun x y z ↦ ?_ }
    ext w
    apply e.injective
    have h := LinearMap.congr_fun (hB.lie_leftOp_tripleOp (e x) (e y) (e z)) (e w)
    simpa only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, map_sub,
      hT, hV, hstar] using h

end RingEquivStructurable

section OctonionStructurable

variable {R : Type*} [CommRing R]

/-- **Allison structurability of Zorn's split octonion algebra**: `TauCeti.Octonion R` is a
structurable `R`-algebra over every commutative ring `R`. -/
instance instIsStructurableOctonion :
    PaperLib.StructurableAlgebra.IsStructurable R (TauCeti.Octonion R) :=
  StructurableAlgebra.isStructurable_of_alternative_of_add_star_eq_smul_one R
    (TauCeti.Octonion R) fun z ↦ ⟨TauCeti.Octonion.trace z, TauCeti.Octonion.self_add_star z⟩

/-- **Allison structurability of the Cayley--Dickson octonion algebra**:
`TauCeti.CayleyDickson ℍ[R]` is a structurable `R`-algebra over every commutative ring `R`. -/
instance instIsStructurableCayleyDicksonQuaternion :
    PaperLib.StructurableAlgebra.IsStructurable R (TauCeti.CayleyDickson ℍ[R]) :=
  StructurableAlgebra.isStructurable_of_alternative_of_add_star_eq_smul_one R
    (TauCeti.CayleyDickson ℍ[R]) fun z ↦
      ⟨TauCeti.CayleyDickson.trace z, TauCeti.CayleyDickson.self_add_star z⟩

/-- **Allison structurability of the split Cayley--Dickson octonion double**:
`TauCeti.CayleyDickson ℍ[R,0,1,1]` is a structurable `R`-algebra over every commutative ring `R`. -/
instance instIsStructurableCayleyDicksonSplitQuaternion :
    PaperLib.StructurableAlgebra.IsStructurable R (TauCeti.CayleyDickson ℍ[R,0,1,1]) :=
  (TauCeti.Octonion.cayleyDicksonRingEquiv R).isStructurable_iff
    TauCeti.Octonion.cayleyDicksonRingEquiv_map_smul
    TauCeti.Octonion.cayleyDicksonRingEquiv_map_star |>.mpr inferInstance

variable (R) in
/-- Over every commutative ring `R`, the skew-hermitian submodule of `TauCeti.Octonion R` coincides
with the `R`-submodule `TauCeti.Octonion.imaginary R` of trace-zero octonions. -/
@[simp]
theorem TauCeti.Octonion.skewSubmodule_eq_imaginary :
    PaperLib.StructurableAlgebra.skewSubmodule R (TauCeti.Octonion R) =
      TauCeti.Octonion.imaginary R := by
  ext x
  rw [PaperLib.StructurableAlgebra.mem_skewSubmodule_iff,
    TauCeti.Octonion.mem_imaginary_iff_star_eq_neg]

variable (R) in
/-- Over every commutative ring `R`, the skew-hermitian submodule of `TauCeti.CayleyDickson ℍ[R]`
coincides with the `R`-submodule `TauCeti.CayleyDickson.imaginary R` of trace-zero octonions. -/
@[simp]
theorem TauCeti.CayleyDickson.skewSubmodule_quaternion_eq_imaginary :
    PaperLib.StructurableAlgebra.skewSubmodule R (TauCeti.CayleyDickson ℍ[R]) =
      TauCeti.CayleyDickson.imaginary R := by
  ext x
  rw [PaperLib.StructurableAlgebra.mem_skewSubmodule_iff,
    TauCeti.CayleyDickson.mem_imaginary_iff_star_eq_neg]

end OctonionStructurable

end
