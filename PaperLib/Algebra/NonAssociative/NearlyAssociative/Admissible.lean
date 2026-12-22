module

public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import PaperLib.Algebra.NonAssociative.NearlyAssociative.Basic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs

/-!
# Lie-Admissibility, Jordan-Admissibility, and Solvability of Nearly Associative Algebras

Every nearly associative ring `A` (`(x * y) * z = y * (z * x)`) of arbitrary characteristic has
vanishing cyclic associator sum `associator x y z + associator z x y + associator y z x = 0`,
making `A` both Lie-admissible and Jordan-admissible without scalar-invertibility hypotheses. When
`2` is invertible in a commutative base ring `R`, this module introduces the normalized
skew-symmetrized algebra `NearlyAssociative.NormSkewAlg R A` (`⁅x, y⁆ = ⅟2 • (x * y - y * x)`)
and Lie-Poisson-Jordan admissibility under standard Lean axioms, proves that `NormSkewAlg R A` is a
solvable Lie algebra of derived length at most `3` while `NormSymAlg R A` is a commutative Jordan
algebra, characterizes flexibility by `A • A ⊆ Z(NormSkewAlg R A)` and by Lie-Poisson-Jordan
admissibility, and establishes the coupled Lie–Jordan characterization of nearly associative
algebras.

## Main declarations

- `NearlyAssociative.associator_cyclic_sum_eq_zero`,
  `NearlyAssociative.IsNearlyAssociative.toLieAdmissibleRing`,
  `NearlyAssociative.IsNearlyAssociative.toLieAdmissibleAlgebra`,
  `NearlyAssociative.IsNearlyAssociative.antiComm_jordan_sq`,
  `NearlyAssociative.IsNearlyAssociative.instIsJordanAdmissible`: characteristic-free Lie- and
  Jordan-admissibility.
- `NearlyAssociative.NormSkewAlg`, `NearlyAssociative.mul_eq_normSym_add_normSkew`,
  `NearlyAssociative.IsLiePoissonJordanAdmissible`,
  `NearlyAssociative.isLiePoissonJordanAdmissible_iff`: normalized skew carrier, polarization, and
  Lie-Poisson-Jordan admissibility.
- `NearlyAssociative.IsNearlyAssociative.associator_eq_two_smul_bracket`,
  `NearlyAssociative.IsNearlyAssociative.normSkew_jacobi`,
  `NearlyAssociative.IsNearlyAssociative.normSkewAlgLieRing`,
  `NearlyAssociative.IsNearlyAssociative.normSkewAlgLieAlgebra`,
  `NearlyAssociative.IsNearlyAssociative.isFlexible_iff_symm_mem_center`,
  `NearlyAssociative.IsNearlyAssociative.derivedSeries_three_eq_bot`,
  `NearlyAssociative.IsNearlyAssociative.isSolvable_normSkewAlg`,
  `NearlyAssociative.IsNearlyAssociative.instIsCommJordanNormSymAlg`,
  `NearlyAssociative.IsNearlyAssociative.associator_normSymAlg_eq`,
  `NearlyAssociative.IsNearlyAssociative.normSym_normSkew_add_eq_zero`,
  `NearlyAssociative.IsNearlyAssociative.isLiePoissonJordanAdmissible_of_isFlexible`,
  `NearlyAssociative.IsNearlyAssociative.isLiePoissonJordanAdmissible_iff_isFlexible`,
  `NearlyAssociative.isNearlyAssociative_iff_normSkewAlg_lie_and_symm`,
  `NearlyAssociative.SixDimNearlyAssoc.not_isLiePoissonJordanAdmissible`,
  `NearlyAssociative.SixDimNearlyAssoc.solvable_and_not_flexible_center`: Lie solvability,
  normalized Jordan-admissibility, coupled characterization, and separation over `ℚ`.

## References

* Elisabete Barreiro, Saïd Benayadi, Carla Rizzo, *Bialgebra theory for nearly associative
  algebras and LR-algebras: Equivalence, characterization, and LR-Yang-Baxter equation*,
  arXiv:2409.00390 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace NearlyAssociative

open PaperLib (NormSymAlg IsJordanAdmissible isJordanAdmissible_iff_isCommJordan_normSymAlg
  mul_eq_normSym_add_half_commutator)

/-! ### 1. Characteristic-free Lie- and Jordan-admissibility -/

/-- In any nearly associative ring `A`, the cyclic sum of associators vanishes identically:
`associator x y z + associator z x y + associator y z x = 0`. -/
theorem associator_cyclic_sum_eq_zero {A : Type*} [NonUnitalNonAssocRing A]
    [IsNearlyAssociative A] (x y z : A) :
    associator x y z + associator z x y + associator y z x = 0 := by
  rw [associator_apply, associator_apply, associator_apply, IsNearlyAssociative.nearly_assoc x y z,
    IsNearlyAssociative.nearly_assoc z x y, IsNearlyAssociative.nearly_assoc y z x]; abel

namespace IsNearlyAssociative

/-- Every nearly associative ring of arbitrary characteristic is Lie-admissible under the
commutator bracket `⁅x, y⁆ = x * y - y * x`. Defined as a reducible `abbrev` rather than a global
instance to avoid `CommRing → LieRing` diamonds (matching `Ring.instLieAdmissibleRing`). -/
abbrev toLieAdmissibleRing {A : Type*} [NonUnitalNonAssocRing A] [IsNearlyAssociative A] :
    LieAdmissibleRing A where
  assoc_def x y z :=
    (associator_cyclic_sum_eq_zero x y z).trans (associator_cyclic_sum_eq_zero y x z).symm

attribute [local instance] toLieAdmissibleRing in
/-- Every nearly associative `R`-algebra of arbitrary characteristic is a Lie-admissible
`R`-algebra under the commutator bracket. -/
abbrev toLieAdmissibleAlgebra {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [IsNearlyAssociative A] :
    LieAdmissibleAlgebra R A where

/-- Characteristic-free unscaled Jordan-admissibility identity in any nearly associative ring `A`:
`(x • y) • x² = x • (y • x²)` where `u • v = u * v + v * u` and `x² = x * x`. -/
theorem antiComm_jordan_sq {A : Type*} [NonUnitalNonAssocRing A] [IsNearlyAssociative A]
    (x y : A) :
    (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) =
      x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x := by
  have h1 : (x * y) * (x * x) = (x * x) * y * x := by
    rw [nearly_assoc x y (x * x), nearly_assoc x x x, ← nearly_assoc (x * x) y x]
  have h4 : (x * x) * (y * x) = x * (y * (x * x)) := by
    rw [← nearly_assoc x (x * x) y, ← nearly_assoc x x x, nearly_assoc (x * x) x y]
  simp only [add_mul, mul_add]
  rw [h1, nearly_assoc y x (x * x), ← nearly_assoc y (x * x) x, h4]; abel

/-- Every nearly associative ring of arbitrary characteristic is Jordan-admissible. -/
instance (priority := 100) instIsJordanAdmissible {A : Type*} [NonUnitalNonAssocRing A]
    [IsNearlyAssociative A] : IsJordanAdmissible A :=
  ⟨antiComm_jordan_sq⟩

end IsNearlyAssociative

/-! ### 2. Normalized skew-symmetrized algebra and polarization -/

/-- The *normalized skew-symmetrized algebra* `NormSkewAlg R A` of a nonassociative `R`-algebra `A`
when `2` is invertible in `R`, equipping the `R`-module `A` with the bracket
`⁅x, y⁆ = ⅟(2 : R) • (x * y - y * x)`. -/
@[expose] def NormSkewAlg : Type u → Type v → Type v := fun _ A ↦ A

namespace NormSkewAlg

variable {R A : Type*}

/-- Canonical bijection from `A` to `NormSkewAlg R A`. -/
@[expose] def toNormSkew (R : Type*) {A : Type*} : A ≃ NormSkewAlg R A := Equiv.refl A

/-- Canonical bijection from `NormSkewAlg R A` to `A`. -/
@[expose] def ofNormSkew {R A : Type*} : NormSkewAlg R A ≃ A := Equiv.refl _

/-- Unwrapping after wrapping in `NormSkewAlg R A` is the identity. -/
@[simp, grind =] theorem ofNormSkew_toNormSkew (a : A) : ofNormSkew (toNormSkew R a) = a := rfl

/-- Wrapping after unwrapping in `NormSkewAlg R A` is the identity. -/
@[simp, grind =] theorem toNormSkew_ofNormSkew (a : NormSkewAlg R A) :
    toNormSkew R (ofNormSkew a) = a := rfl

/-- Extensionality for `NormSkewAlg R A` via `ofNormSkew`. -/
@[ext] theorem ext {a b : NormSkewAlg R A} (h : ofNormSkew a = ofNormSkew b) : a = b := h

/-- `Nontrivial` transfers to `NormSkewAlg R A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (NormSkewAlg R A) := ‹Nontrivial A›

/-- `Subsingleton` transfers to `NormSkewAlg R A`. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (NormSkewAlg R A) := ‹Subsingleton A›

/-- Default inhabited witness on `NormSkewAlg R A`. -/
instance instInhabited [Inhabited A] : Inhabited (NormSkewAlg R A) := ‹Inhabited A›

/-- Additive commutative group structure on `NormSkewAlg R A` inherited from `A`. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (NormSkewAlg R A) := ‹AddCommGroup A›

/-- Scalar action on `NormSkewAlg R A` inherited from `A`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (NormSkewAlg R A) := ‹SMul S A›

/-- `Module` structure on `NormSkewAlg R A` inherited from `A`. -/
instance instModule {S : Type*} [Semiring S] [AddCommGroup A] [Module S A] :
    Module S (NormSkewAlg R A) := ‹Module S A›

/-- Normalized skew-symmetrized bracket `⁅x, y⁆ = ⅟(2 : R) • (x * y - y * x)` on
`NormSkewAlg R A`. -/
instance instBracket [CommRing R] [Invertible (2 : R)] [Sub A] [Mul A] [SMul R A] :
    Bracket (NormSkewAlg R A) (NormSkewAlg R A) :=
  ⟨fun a b ↦ toNormSkew R (⅟(2 : R) • (ofNormSkew a * ofNormSkew b - ofNormSkew b * ofNormSkew a))⟩

/-- Wrapping `0` into `NormSkewAlg R A`. -/
@[simp, grind =] theorem toNormSkew_zero [AddCommGroup A] : toNormSkew R (0 : A) = 0 := rfl

/-- Unwrapping `0` from `NormSkewAlg R A`. -/
@[simp, grind =] theorem ofNormSkew_zero [AddCommGroup A] :
    ofNormSkew (0 : NormSkewAlg R A) = 0 := rfl

/-- Wrapping addition into `NormSkewAlg R A`. -/
@[simp, grind =] theorem toNormSkew_add [AddCommGroup A] (a b : A) :
    toNormSkew R (a + b) = toNormSkew R a + toNormSkew R b := rfl

/-- Unwrapping addition from `NormSkewAlg R A`. -/
@[simp, grind =] theorem ofNormSkew_add [AddCommGroup A] (a b : NormSkewAlg R A) :
    ofNormSkew (a + b) = ofNormSkew a + ofNormSkew b := rfl

/-- Wrapping negation into `NormSkewAlg R A`. -/
@[simp, grind =] theorem toNormSkew_neg [AddCommGroup A] (a : A) :
    toNormSkew R (-a) = -toNormSkew R a := rfl

/-- Unwrapping negation from `NormSkewAlg R A`. -/
@[simp, grind =] theorem ofNormSkew_neg [AddCommGroup A] (a : NormSkewAlg R A) :
    ofNormSkew (-a) = -ofNormSkew a := rfl

/-- Wrapping subtraction into `NormSkewAlg R A`. -/
@[simp, grind =] theorem toNormSkew_sub [AddCommGroup A] (a b : A) :
    toNormSkew R (a - b) = toNormSkew R a - toNormSkew R b := rfl

/-- Unwrapping subtraction from `NormSkewAlg R A`. -/
@[simp, grind =] theorem ofNormSkew_sub [AddCommGroup A] (a b : NormSkewAlg R A) :
    ofNormSkew (a - b) = ofNormSkew a - ofNormSkew b := rfl

/-- Wrapping scalar multiplication into `NormSkewAlg R A`. -/
@[simp, grind =] theorem toNormSkew_smul {S : Type*} [SMul S A] (s : S) (a : A) :
    toNormSkew R (s • a) = s • toNormSkew R a := rfl

/-- Unwrapping scalar multiplication from `NormSkewAlg R A`. -/
@[simp, grind =] theorem ofNormSkew_smul {S : Type*} [SMul S A] (s : S) (a : NormSkewAlg R A) :
    ofNormSkew (s • a) = s • ofNormSkew a := rfl

/-- Explicit formula for the bracket on `NormSkewAlg R A`. -/
theorem bracket_def [CommRing R] [Invertible (2 : R)] [Sub A] [Mul A] [SMul R A]
    (a b : NormSkewAlg R A) :
    ⁅a, b⁆ =
      toNormSkew R (⅟(2 : R) • (ofNormSkew a * ofNormSkew b - ofNormSkew b * ofNormSkew a)) :=
  rfl

/-- Unwrapping a bracket in `NormSkewAlg R A` into the normalized commutator in `A`. -/
@[simp, grind =] theorem ofNormSkew_bracket [CommRing R] [Invertible (2 : R)] [Sub A] [Mul A]
    [SMul R A] (a b : NormSkewAlg R A) :
    ofNormSkew ⁅a, b⁆ = ⅟(2 : R) • (ofNormSkew a * ofNormSkew b - ofNormSkew b * ofNormSkew a) :=
  rfl

/-- Taking the bracket of wrapped elements in `NormSkewAlg R A` yields the wrapped normalized
commutator. -/
@[simp, grind =] theorem toNormSkew_bracket [CommRing R] [Invertible (2 : R)] [Sub A] [Mul A]
    [SMul R A] (a b : A) :
    ⁅toNormSkew R a, toNormSkew R b⁆ = toNormSkew R (⅟(2 : R) • (a * b - b * a)) := rfl

/-- `R`-linear equivalence `A ≃ₗ[R] NormSkewAlg R A`. -/
@[expose] def linearEquiv (R : Type*) [Semiring R] [AddCommGroup A] [Module R A] :
    A ≃ₗ[R] NormSkewAlg R A :=
  { toNormSkew R with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `NormSkewAlg.linearEquiv R`. -/
@[simp, grind =] theorem linearEquiv_apply [Semiring R] [AddCommGroup A] [Module R A] (a : A) :
    linearEquiv R a = toNormSkew R a := rfl

/-- Evaluation of the inverse of `NormSkewAlg.linearEquiv R`. -/
@[simp, grind =] theorem linearEquiv_symm_apply [Semiring R] [AddCommGroup A] [Module R A]
    (a : NormSkewAlg R A) : (linearEquiv R).symm a = ofNormSkew a := rfl

section BracketOps

variable [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A]

/-- Left additivity of the bracket on `NormSkewAlg R A`. -/
theorem add_bracket (a b c : NormSkewAlg R A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := ext <| by
  simp only [ofNormSkew_bracket, ofNormSkew_add, add_mul, mul_add, ← smul_add]; congr 1; abel

/-- Right additivity of the bracket on `NormSkewAlg R A`. -/
theorem bracket_add (a b c : NormSkewAlg R A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := ext <| by
  simp only [ofNormSkew_bracket, ofNormSkew_add, add_mul, mul_add, ← smul_add]; congr 1; abel

/-- The bracket on `NormSkewAlg R A` vanishes on equal arguments. -/
theorem bracket_self (a : NormSkewAlg R A) : ⁅a, a⁆ = 0 := ext <| by simp

/-- Skew-symmetry of the bracket on `NormSkewAlg R A`: `⁅a, b⁆ = -⁅b, a⁆`. -/
theorem bracket_skew (a b : NormSkewAlg R A) : ⁅a, b⁆ = -⁅b, a⁆ := ext <| by
  simp only [ofNormSkew_bracket, ofNormSkew_neg, ← smul_neg]; congr 1; abel

/-- Negation in the first argument of the bracket on `NormSkewAlg R A`. -/
theorem neg_bracket (a b : NormSkewAlg R A) : ⁅-a, b⁆ = -⁅a, b⁆ := ext <| by
  simp only [ofNormSkew_bracket, ofNormSkew_neg, neg_mul, mul_neg, ← smul_neg]; congr 1; abel

/-- Negation in the second argument of the bracket on `NormSkewAlg R A`. -/
theorem bracket_neg (a b : NormSkewAlg R A) : ⁅a, -b⁆ = -⁅a, b⁆ := ext <| by
  simp only [ofNormSkew_bracket, ofNormSkew_neg, neg_mul, mul_neg, ← smul_neg]; congr 1; abel

/-- Right `R`-linearity of the bracket on `NormSkewAlg R A`. -/
theorem bracket_smul [IsScalarTower R A A] [SMulCommClass R A A]
    (r : R) (a b : NormSkewAlg R A) : ⁅a, r • b⁆ = r • ⁅a, b⁆ := ext <| by
  simp only [ofNormSkew_bracket, ofNormSkew_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    smul_smul, mul_comm (⅟(2 : R)) r]

/-- Left `R`-linearity of the bracket on `NormSkewAlg R A`. -/
theorem smul_bracket [IsScalarTower R A A] [SMulCommClass R A A]
    (r : R) (a b : NormSkewAlg R A) : ⁅r • a, b⁆ = r • ⁅a, b⁆ := ext <| by
  simp only [ofNormSkew_bracket, ofNormSkew_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_smul, mul_comm (⅟(2 : R)) r]

end BracketOps

end NormSkewAlg

/-- Polarization of a nonassociative `R`-algebra product into `NormSymAlg R A` and
`NormSkewAlg R A` when `2` is invertible in `R`. -/
theorem mul_eq_normSym_add_normSkew (R : Type*) {A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (x y : A) :
    x * y =
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R y) +
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R y⁆ := by
  rw [NormSymAlg.ofNormSym_mul, NormSkewAlg.ofNormSkew_bracket]
  exact mul_eq_normSym_add_half_commutator x y

/-! ### 3. Lie-Poisson-Jordan admissibility -/

/-- A nonassociative `R`-algebra `A` (with `2` invertible in `R`) is *Lie-Poisson-Jordan
admissible* if `NormSkewAlg R A` is a Lie algebra, `A` is Jordan-admissible, and the bracket acts
as a derivation on `NormSymAlg R A`: `[x, y • z] = [x, y] • z + y • [x, z]`. -/
structure IsLiePoissonJordanAdmissible (R : Type u) (A : Type v) [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    Prop where
  /-- The normalized skew bracket satisfies the Leibniz (Jacobi) identity on `NormSkewAlg R A`. -/
  leibniz_lie : ∀ x y z : NormSkewAlg R A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆
  /-- The ring `A` is Jordan-admissible. -/
  toIsJordanAdmissible : IsJordanAdmissible A
  /-- The normalized skew bracket acts as a derivation on the normalized symmetrized product. -/
  lie_normSym_leibniz : ∀ x y z : A,
    NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R
        (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R y * NormSymAlg.toNormSym R z))⁆ =
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym R
          (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R y⁆) *
        NormSymAlg.toNormSym R z) +
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym R y * NormSymAlg.toNormSym R
        (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R z⁆))

namespace IsLiePoissonJordanAdmissible

variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Bundled `LieRing` structure on `NormSkewAlg R A` from `IsLiePoissonJordanAdmissible R A`. -/
abbrev normSkewAlgLieRing (h : IsLiePoissonJordanAdmissible R A) : LieRing (NormSkewAlg R A) :=
  { (inferInstance : AddCommGroup (NormSkewAlg R A)),
    (inferInstance : Bracket (NormSkewAlg R A) (NormSkewAlg R A)) with
    add_lie := NormSkewAlg.add_bracket, lie_add := NormSkewAlg.bracket_add,
    lie_self := NormSkewAlg.bracket_self, leibniz_lie := h.leibniz_lie }

/-- Bundled `LieAlgebra` structure on `NormSkewAlg R A` from `IsLiePoissonJordanAdmissible R A`. -/
abbrev normSkewAlgLieAlgebra (h : IsLiePoissonJordanAdmissible R A) :
    @LieAlgebra R (NormSkewAlg R A) _ (normSkewAlgLieRing h) :=
  @LieAlgebra.mk R (NormSkewAlg R A) _ (normSkewAlgLieRing h)
    (inferInstance : Module R (NormSkewAlg R A)) NormSkewAlg.bracket_smul

end IsLiePoissonJordanAdmissible

/-- Characterization of `IsLiePoissonJordanAdmissible R A` in terms of `LieRing`/`LieAlgebra`
structures on `NormSkewAlg R A`, `IsJordanAdmissible A`, and the Poisson-Jordan Leibniz law. -/
theorem isLiePoissonJordanAdmissible_iff (R A : Type*) [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsLiePoissonJordanAdmissible R A ↔
      (∃ instL : LieRing (NormSkewAlg R A),
        instL.toAddCommGroup = NormSkewAlg.instAddCommGroup ∧
        instL.toBracket = NormSkewAlg.instBracket ∧
        ∃ instA : @LieAlgebra R (NormSkewAlg R A) _ instL,
          HEq instA.toModule (NormSkewAlg.instModule : Module R (NormSkewAlg R A))) ∧
      IsJordanAdmissible A ∧
      (∀ x y z : A,
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R
            (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R y * NormSymAlg.toNormSym R z))⁆ =
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym R
              (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R y⁆) *
            NormSymAlg.toNormSym R z) +
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym R y * NormSymAlg.toNormSym R
            (NormSkewAlg.ofNormSkew
              ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R z⁆))) := by
  refine ⟨fun h ↦ ⟨⟨IsLiePoissonJordanAdmissible.normSkewAlgLieRing h, rfl, rfl,
    IsLiePoissonJordanAdmissible.normSkewAlgLieAlgebra h, HEq.rfl⟩,
    h.toIsJordanAdmissible, h.lie_normSym_leibniz⟩, ?_⟩
  rintro ⟨⟨instL, hg, hb, _, -⟩, hj, hleib⟩; refine ⟨fun x y z ↦ ?_, hj, hleib⟩
  have hlei := @LieRing.leibniz_lie (NormSkewAlg R A) instL x y z
  cases instL; dsimp at hg hb; subst hg hb; exact hlei

/-! ### 4. Solvability, Jordan-admissibility, and coupled characterization -/

private lemma four_mul_inv_two_sq {R : Type*} [CommRing R] [Invertible (2 : R)] :
    (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = 1 := by
  rw [show (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) by ring,
    mul_invOf_self, one_mul]

private lemma four_mul_inv_two {R : Type*} [CommRing R] [Invertible (2 : R)] :
    (4 : R) * ⅟(2 : R) = 2 := by
  rw [show (4 : R) * ⅟(2 : R) = 2 * (2 * ⅟(2 : R)) by ring, mul_invOf_self, mul_one]

private lemma inv_four_smul_eq_zero {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup A] [Module R A] {w : A} (h : (4 : R) • w = 0) : w = 0 := by
  have h' := congrArg ((⅟(2 : R) * ⅟(2 : R)) • ·) h
  rwa [smul_smul, mul_comm, four_mul_inv_two_sq, one_smul, smul_zero] at h'

section ScalingHelpers
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma four_smul_normSkew_bracket_eq (a b c d : A) :
    (4 : R) • (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R a, NormSkewAlg.toNormSkew R b⁆ *
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R c, NormSkewAlg.toNormSkew R d⁆) =
      (a * b - b * a) * (c * d - d * c) := by
  simp only [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew, smul_mul_assoc,
    mul_smul_comm, smul_smul, four_mul_inv_two_sq, one_smul]

private lemma four_smul_normSkew_iter_bracket (x y z : A) :
    (4 : R) • NormSkewAlg.ofNormSkew
        ⁅⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R y⁆, NormSkewAlg.toNormSkew R z⁆ =
      (x * y - y * x) * z - z * (x * y - y * x) := by
  simp only [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew, smul_mul_assoc,
    mul_smul_comm, ← smul_sub, smul_smul, four_mul_inv_two_sq, one_smul]

private lemma four_smul_normSym_associator (x y z : A) :
    (4 : R) • NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym R x)
        (NormSymAlg.toNormSym R y) (NormSymAlg.toNormSym R z)) =
      (x * y + y * x) * z + z * (x * y + y * x) -
        (x * (y * z + z * y) + (y * z + z * y) * x) := by
  simp only [associator_apply, NormSymAlg.ofNormSym_sub, NormSymAlg.ofNormSym_mul,
    NormSymAlg.ofNormSym_toNormSym, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub,
    smul_smul, four_mul_inv_two_sq, one_smul]
end ScalingHelpers

namespace IsNearlyAssociative

section AssociatorAndLie
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A]

/-- In a nearly associative `R`-algebra with `2` invertible, the associator is given by
`associator x y z = 2 • [y, z * x]` in `NormSkewAlg R A`. -/
theorem associator_eq_two_smul_bracket [IsNearlyAssociative A] (x y z : A) :
    associator x y z =
      (2 : R) • NormSkewAlg.ofNormSkew
        ⁅NormSkewAlg.toNormSkew R y, NormSkewAlg.toNormSkew R (z * x)⁆ := by
  rw [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
    NormSkewAlg.ofNormSkew_toNormSkew, smul_smul, mul_invOf_self, one_smul,
    associator_apply, nearly_assoc x y z, nearly_assoc z x y]

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- The normalized skew-symmetrized algebra `NormSkewAlg R A` of any nearly associative `R`-algebra
with `2` invertible satisfies the Jacobi identity `⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0`. -/
theorem normSkew_jacobi [IsNearlyAssociative A] (x y z : NormSkewAlg R A) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  set x' := NormSkewAlg.ofNormSkew x; set y' := NormSkewAlg.ofNormSkew y
  set z' := NormSkewAlg.ofNormSkew z
  apply NormSkewAlg.ext; rw [NormSkewAlg.ofNormSkew_zero]; apply inv_four_smul_eq_zero (R := R)
  rw [NormSkewAlg.ofNormSkew_add, NormSkewAlg.ofNormSkew_add, smul_add, smul_add,
    ← NormSkewAlg.toNormSkew_ofNormSkew x, ← NormSkewAlg.toNormSkew_ofNormSkew y,
    ← NormSkewAlg.toNormSkew_ofNormSkew z, four_smul_normSkew_iter_bracket,
    four_smul_normSkew_iter_bracket, four_smul_normSkew_iter_bracket]
  simp only [sub_mul, mul_sub]
  rw [nearly_assoc x' y' z', nearly_assoc y' x' z', nearly_assoc y' z' x',
    nearly_assoc z' y' x', nearly_assoc z' x' y', nearly_assoc x' z' y']; abel

/-- Every nearly associative `R`-algebra with `2` invertible induces a `LieRing` structure on
`NormSkewAlg R A`. -/
abbrev normSkewAlgLieRing [IsNearlyAssociative A] : LieRing (NormSkewAlg R A) :=
  { (inferInstance : AddCommGroup (NormSkewAlg R A)),
    (inferInstance : Bracket (NormSkewAlg R A) (NormSkewAlg R A)) with
    add_lie := NormSkewAlg.add_bracket, lie_add := NormSkewAlg.bracket_add,
    lie_self := NormSkewAlg.bracket_self,
    leibniz_lie := fun x y z ↦ by
      have h := normSkew_jacobi x y z
      rw [NormSkewAlg.bracket_skew x ⁅y, z⁆, NormSkewAlg.bracket_skew y ⁅x, z⁆,
        NormSkewAlg.bracket_skew x z, NormSkewAlg.neg_bracket, neg_neg, ← sub_eq_zero,
        ← neg_zero, ← h]; abel }

/-- Every nearly associative `R`-algebra with `2` invertible induces a `LieAlgebra R` structure on
`NormSkewAlg R A`. -/
abbrev normSkewAlgLieAlgebra [IsNearlyAssociative A] :
    @LieAlgebra R (NormSkewAlg R A) _ normSkewAlgLieRing :=
  @LieAlgebra.mk R (NormSkewAlg R A) _ normSkewAlgLieRing
    (inferInstance : Module R (NormSkewAlg R A)) NormSkewAlg.bracket_smul

scoped[NearlyAssociative] attribute [instance]
  IsNearlyAssociative.normSkewAlgLieRing IsNearlyAssociative.normSkewAlgLieAlgebra
end AssociatorAndLie

section SolvableAndJordan

open scoped NearlyAssociative

variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma associator_add_symm_eq_four_smul_bracket [IsNearlyAssociative A] (x y z : A) :
    associator x z y + associator y z x =
      (4 : R) • NormSkewAlg.ofNormSkew
        ⁅NormSkewAlg.toNormSkew R z, NormSkewAlg.toNormSkew R
          (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R y))⁆ := by
  rw [associator_eq_two_smul_bracket (R := R) x z y,
    associator_eq_two_smul_bracket (R := R) y z x, ← smul_add, ← NormSkewAlg.ofNormSkew_add,
    ← NormSkewAlg.bracket_add, ← NormSkewAlg.toNormSkew_add]
  simp only [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym,
    NormSkewAlg.toNormSkew_smul, NormSkewAlg.bracket_smul, NormSkewAlg.ofNormSkew_smul, smul_smul,
    four_mul_inv_two, add_comm (y * x)]

/-- A nearly associative `R`-algebra `A` (with `2` invertible) is flexible if and only if
`A • A ⊆ Z(NormSkewAlg R A)`. -/
theorem isFlexible_iff_symm_mem_center [IsNearlyAssociative A] :
    IsFlexible A ↔
      ∀ x y : A,
        NormSkewAlg.toNormSkew R
            (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R y)) ∈
          LieAlgebra.center R (NormSkewAlg R A) := by
  simp only [LieModule.mem_maxTrivSubmodule]
  refine ⟨fun hflex x y z ↦ ?_, fun hcenter ↦ ⟨fun x z ↦ sub_eq_zero.mp ?_⟩⟩
  · apply NormSkewAlg.ext; rw [NormSkewAlg.ofNormSkew_zero]; apply inv_four_smul_eq_zero (R := R)
    rw [← NormSkewAlg.toNormSkew_ofNormSkew z,
      ← associator_add_symm_eq_four_smul_bracket x y (NormSkewAlg.ofNormSkew z),
      associator_add_swap_outer]
  · rw [← associator_apply]
    have h0 := associator_add_symm_eq_four_smul_bracket (R := R) x x z
    rw [hcenter x x (NormSkewAlg.toNormSkew R z), NormSkewAlg.ofNormSkew_zero, smul_zero,
      ← two_smul R (associator x z x)] at h0
    have h' := congrArg (⅟(2 : R) • ·) h0
    rwa [invOf_smul_smul, smul_zero] at h'

private lemma mul_mul_mul_comm_right [IsNearlyAssociative A] (a b c d e : A) :
    (a * b) * (c * d) * e = (c * d) * (a * b) * e := by
  rw [nearly_assoc (a * b) (c * d) e, ← nearly_assoc b e a, ← nearly_assoc a (c * d) (b * e),
    ← nearly_assoc e (a * (c * d)) b, ← nearly_assoc d a c, ← nearly_assoc c e (d * a),
    nearly_assoc (c * e) (d * a) b, nearly_assoc d a (b * (c * e)), nearly_assoc b (c * e) d,
    nearly_assoc c e (d * b), ← nearly_assoc ((d * b) * c) a e, nearly_assoc d b c,
    nearly_assoc b (c * d) a]

private lemma double_bracket_mul_right [IsNearlyAssociative A] (a b c d e : A) :
    NormSkewAlg.ofNormSkew
        ⁅⁅NormSkewAlg.toNormSkew R a, NormSkewAlg.toNormSkew R b⁆,
          ⁅NormSkewAlg.toNormSkew R c, NormSkewAlg.toNormSkew R d⁆⁆ * e = 0 := by
  set u := NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R a, NormSkewAlg.toNormSkew R b⁆
  set v := NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R c, NormSkewAlg.toNormSkew R d⁆
  have h8_2 : (8 : R) * ⅟(2 : R) = 4 := by
    rw [show (8 : R) * ⅟(2 : R) = 4 * (2 * ⅟(2 : R)) by ring, mul_invOf_self, mul_one]
  have huv : (8 : R) • (NormSkewAlg.ofNormSkew
      ⁅NormSkewAlg.toNormSkew R u, NormSkewAlg.toNormSkew R v⁆ * e) = 0 := by
    rw [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
      NormSkewAlg.ofNormSkew_toNormSkew, smul_mul_assoc, smul_smul, h8_2, sub_mul, smul_sub,
      ← smul_mul_assoc (4 : R) (u * v) e, ← smul_mul_assoc (4 : R) (v * u) e,
      four_smul_normSkew_bracket_eq a b c d, four_smul_normSkew_bracket_eq c d a b]
    simp only [sub_mul, mul_sub]
    rw [mul_mul_mul_comm_right a b c d e, mul_mul_mul_comm_right a b d c e,
      mul_mul_mul_comm_right b a c d e, mul_mul_mul_comm_right b a d c e]; abel
  have h' := congrArg ((⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) • ·) huv
  have h8 : (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) * (8 : R) = 1 := by
    rw [show (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) * (8 : R) =
      (⅟(2 : R) * 2) * (⅟(2 : R) * 2) * (⅟(2 : R) * 2) by ring, invOf_mul_self, one_mul, one_mul]
  rwa [smul_smul, h8, one_smul, smul_zero] at h'

private lemma double_bracket_mul_left [IsNearlyAssociative A] (a b c d e : A) :
    e * NormSkewAlg.ofNormSkew
        ⁅⁅NormSkewAlg.toNormSkew R a, NormSkewAlg.toNormSkew R b⁆,
          ⁅NormSkewAlg.toNormSkew R c, NormSkewAlg.toNormSkew R d⁆⁆ = 0 := by
  have h := double_bracket_mul_right (R := R) (MulOpposite.op d) (MulOpposite.op c)
    (MulOpposite.op b) (MulOpposite.op a) (MulOpposite.op e)
  apply MulOpposite.op_injective; rw [MulOpposite.op_mul, MulOpposite.op_zero, ← h]
  simp only [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
    MulOpposite.op_smul, MulOpposite.op_sub, MulOpposite.op_mul]

private lemma double_bracket_mem_center [IsNearlyAssociative A] (a b c d : NormSkewAlg R A) :
    ⁅⁅a, b⁆, ⁅c, d⁆⁆ ∈ LieAlgebra.center R (NormSkewAlg R A) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro e; apply NormSkewAlg.ext
  rw [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_zero,
    ← NormSkewAlg.toNormSkew_ofNormSkew a, ← NormSkewAlg.toNormSkew_ofNormSkew b,
    ← NormSkewAlg.toNormSkew_ofNormSkew c, ← NormSkewAlg.toNormSkew_ofNormSkew d,
    ← NormSkewAlg.toNormSkew_ofNormSkew e,
    double_bracket_mul_left (R := R), double_bracket_mul_right (R := R), sub_zero, smul_zero]

/-- In any nearly associative `R`-algebra with `2` invertible, the third derived ideal of
`NormSkewAlg R A` vanishes: `derivedSeries R (NormSkewAlg R A) 3 = ⊥`. -/
theorem derivedSeries_three_eq_bot [IsNearlyAssociative A] :
    LieAlgebra.derivedSeries R (NormSkewAlg R A) 3 = ⊥ := by
  have h2 : LieAlgebra.derivedSeries R (NormSkewAlg R A) 2 ≤
      LieAlgebra.center R (NormSkewAlg R A) := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_le_iff]
    intro x hx y hy
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx hy
    induction hx using Submodule.span_induction generalizing y with
    | mem _ hxu =>
      rcases hxu with ⟨a, -, b, -, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ hyv => rcases hyv with ⟨c, -, d, -, rfl⟩; exact double_bracket_mem_center a b c d
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
      | smul r y' _ h₁ => rw [lie_smul]; exact SMulMemClass.smul_mem r h₁
    | zero => simp
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie]; exact add_mem (h₁ y hy) (h₂ y hy)
    | smul r x' _ h₁ => rw [smul_lie]; exact SMulMemClass.smul_mem r (h₁ y hy)
  rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def]
  exact (LieSubmodule.mono_lie le_top h2).trans_eq
    (LieModule.ideal_oper_maxTrivSubmodule_eq_bot R (NormSkewAlg R A) (NormSkewAlg R A) ⊤)

/-- The Lie algebra `NormSkewAlg R A` of any nearly associative `R`-algebra with `2` invertible is
solvable (of derived length at most `3`). -/
theorem isSolvable_normSkewAlg [IsNearlyAssociative A] :
    LieAlgebra.IsSolvable (NormSkewAlg R A) :=
  LieAlgebra.IsSolvable.mk (R := R) derivedSeries_three_eq_bot
scoped[NearlyAssociative] attribute [instance] IsNearlyAssociative.isSolvable_normSkewAlg

/-- Whenever `A` is a nearly associative `R`-algebra with `2` invertible in `R`, its normalized
symmetrized algebra `NormSymAlg R A` is a commutative Jordan `R`-algebra. -/
instance (priority := 100) instIsCommJordanNormSymAlg [IsNearlyAssociative A] :
    IsCommJordan (NormSymAlg R A) :=
  (isJordanAdmissible_iff_isCommJordan_normSymAlg R).mp inferInstance

/-- In any nearly associative `R`-algebra with `2` invertible, `Asso⁺(x, y, z) = [y, [z, x]]`. -/
theorem associator_normSymAlg_eq [IsNearlyAssociative A] (x y z : A) :
    NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym R x)
        (NormSymAlg.toNormSym R y) (NormSymAlg.toNormSym R z)) =
      NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R y,
        ⁅NormSkewAlg.toNormSkew R z, NormSkewAlg.toNormSkew R x⁆⁆ := by
  apply sub_eq_zero.mp; apply inv_four_smul_eq_zero (R := R)
  rw [smul_sub, four_smul_normSym_associator, NormSkewAlg.bracket_skew (NormSkewAlg.toNormSkew R y),
    NormSkewAlg.ofNormSkew_neg, smul_neg, four_smul_normSkew_iter_bracket, sub_neg_eq_add]
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  rw [nearly_assoc x y z, nearly_assoc y x z, nearly_assoc y z x, nearly_assoc z y x,
    nearly_assoc z x y, nearly_assoc x z y]; abel

/-- In any nearly associative `R`-algebra with `2` invertible,
`[x, y] • z + [x • y, z] + [x, z] • y + [x • z, y] = 0`. -/
theorem normSym_normSkew_add_eq_zero [IsNearlyAssociative A] (x y z : A) :
    NormSymAlg.ofNormSym (NormSymAlg.toNormSym R
        (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R y⁆) *
        NormSymAlg.toNormSym R z) +
      NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R (NormSymAlg.ofNormSym
        (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R y)), NormSkewAlg.toNormSkew R z⁆ +
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym R
        (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R z⁆) *
        NormSymAlg.toNormSym R y) +
      NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R (NormSymAlg.ofNormSym
        (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R z)),
        NormSkewAlg.toNormSkew R y⁆ = 0 := by
  apply inv_four_smul_eq_zero (R := R)
  simp only [NormSymAlg.ofNormSym_mul, NormSkewAlg.ofNormSkew_bracket,
    NormSymAlg.ofNormSym_toNormSym, NormSkewAlg.ofNormSkew_toNormSkew, smul_mul_assoc,
    mul_smul_comm, ← smul_sub, ← smul_add, smul_smul, four_mul_inv_two_sq, one_smul, sub_mul,
    mul_sub, add_mul, mul_add]; rw [nearly_assoc x y z, nearly_assoc x z y]; abel

/-- Every flexible nearly associative `R`-algebra with `2` invertible is Lie-Poisson-Jordan
admissible. -/
theorem isLiePoissonJordanAdmissible_of_isFlexible [IsNearlyAssociative A] [IsFlexible A] :
    IsLiePoissonJordanAdmissible R A where
  leibniz_lie := (@normSkewAlgLieRing R A _ _ _ _ _ _).leibniz_lie
  toIsJordanAdmissible := inferInstance
  lie_normSym_leibniz x y z := by
    simp only [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
      NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, smul_mul_assoc, mul_smul_comm,
      ← smul_sub, ← smul_add, smul_smul]
    exact congrArg ((⅟(2 : R) * ⅟(2 : R)) • ·)
      (PaperLib.IsFlexible.commutator_antiComm_leibniz x y z)

/-- A nearly associative `R`-algebra with `2` invertible is Lie-Poisson-Jordan admissible if and
only if it is flexible. -/
theorem isLiePoissonJordanAdmissible_iff_isFlexible [IsNearlyAssociative A] :
    IsLiePoissonJordanAdmissible R A ↔ IsFlexible A := by
  refine ⟨fun h ↦ ⟨fun y x ↦ ?_⟩, fun _ ↦ isLiePoissonJordanAdmissible_of_isFlexible⟩
  rw [nearly_assoc y x y]; apply sub_eq_zero.mp; apply inv_four_smul_eq_zero (R := R)
  have h0 := congrArg ((4 : R) • ·) (sub_eq_zero.mpr (h.lie_normSym_leibniz x y y))
  simp only [smul_zero, NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
    NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, ← smul_add, smul_smul, four_mul_inv_two_sq, one_smul,
    add_mul, mul_add, sub_mul, mul_sub] at h0
  rw [nearly_assoc y y x, nearly_assoc x y y, nearly_assoc y x y] at h0
  exact (show (4 : R) • (x * (y * y) - y * (x * y)) = _ by
    rw [show (4 : R) = 1 + 1 + (1 + 1) by ring, add_smul, add_smul, one_smul]; abel).trans h0
end SolvableAndJordan
end IsNearlyAssociative

/-! ### 5. Coupled Lie–Jordan characterization and six-dimensional separation -/

/-- A nonassociative `R`-algebra `A` with `2` invertible is nearly associative if and only if
`NormSkewAlg R A` satisfies the Jacobi identity, `Asso⁺(x, y, z) = [y, [z, x]]`, and
`[x, y] • z + [x • y, z] + [x, z] • y + [x • z, y] = 0`. -/
theorem isNearlyAssociative_iff_normSkewAlg_lie_and_symm (R : Type*) {A : Type*} [CommRing R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] :
    IsNearlyAssociative A ↔
      (∀ x y z : NormSkewAlg R A, ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0) ∧
      (∀ x y z : A,
        NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym R x)
          (NormSymAlg.toNormSym R y) (NormSymAlg.toNormSym R z)) =
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R y,
          ⁅NormSkewAlg.toNormSkew R z, NormSkewAlg.toNormSkew R x⁆⁆) ∧
      (∀ x y z : A,
        NormSymAlg.ofNormSym (NormSymAlg.toNormSym R
          (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R y⁆) *
          NormSymAlg.toNormSym R z) +
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R (NormSymAlg.ofNormSym
          (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R y)), NormSkewAlg.toNormSkew R z⁆ +
        NormSymAlg.ofNormSym (NormSymAlg.toNormSym R
          (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R x, NormSkewAlg.toNormSkew R z⁆) *
          NormSymAlg.toNormSym R y) +
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R (NormSymAlg.ofNormSym
          (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R z)),
          NormSkewAlg.toNormSkew R y⁆ = 0) := by
  refine ⟨fun _ ↦ ⟨IsNearlyAssociative.normSkew_jacobi,
    IsNearlyAssociative.associator_normSymAlg_eq,
    IsNearlyAssociative.normSym_normSkew_add_eq_zero⟩, ?_⟩
  rintro ⟨hjac, hasso, hcouple⟩; rw [isNearlyAssociative_iff]; intro x y z; rw [← sub_eq_zero]
  set sx := NormSymAlg.toNormSym R x; set sy := NormSymAlg.toNormSym R y
  set sz := NormSymAlg.toNormSym R z; set kx := NormSkewAlg.toNormSkew R x
  set ky := NormSkewAlg.toNormSkew R y; set kz := NormSkewAlg.toNormSkew R z
  set sxy := NormSymAlg.ofNormSym (sx * sy); set sxz := NormSymAlg.ofNormSym (sx * sz)
  set bxy := NormSkewAlg.ofNormSkew ⁅kx, ky⁆; set bxz := NormSkewAlg.ofNormSkew ⁅kx, kz⁆
  have h1 : (x * y) * z = NormSymAlg.ofNormSym (sx * sy * sz) +
      NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R sxy, kz⁆ +
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym R bxy * sz) +
      NormSkewAlg.ofNormSkew ⁅⁅kx, ky⁆, kz⁆ := by
    rw [mul_eq_normSym_add_normSkew R x y, add_mul, mul_eq_normSym_add_normSkew R sxy z,
      mul_eq_normSym_add_normSkew R bxy z, NormSymAlg.toNormSym_ofNormSym,
      NormSkewAlg.toNormSkew_ofNormSkew]; abel
  have h2 : y * (z * x) = NormSymAlg.ofNormSym (sy * (sz * sx)) +
      NormSkewAlg.ofNormSkew ⁅ky, NormSkewAlg.toNormSkew R (NormSymAlg.ofNormSym (sz * sx))⁆ +
      NormSymAlg.ofNormSym (sy * NormSymAlg.toNormSym R (NormSkewAlg.ofNormSkew ⁅kz, kx⁆)) +
      NormSkewAlg.ofNormSkew ⁅ky, ⁅kz, kx⁆⁆ := by
    rw [mul_eq_normSym_add_normSkew R z x, mul_add,
      mul_eq_normSym_add_normSkew R y (NormSymAlg.ofNormSym (sz * sx)),
      mul_eq_normSym_add_normSkew R y (NormSkewAlg.ofNormSkew ⁅kz, kx⁆),
      NormSymAlg.toNormSym_ofNormSym, NormSkewAlg.toNormSkew_ofNormSkew]; abel
  have ha : NormSymAlg.ofNormSym (sx * sy * sz) - NormSymAlg.ofNormSym (sy * (sz * sx)) =
      NormSkewAlg.ofNormSkew ⁅⁅ky, kz⁆, kx⁆ := by
    have h0 : NormSymAlg.ofNormSym (sx * sy * sz) - NormSymAlg.ofNormSym (sy * (sz * sx)) =
        -NormSymAlg.ofNormSym (associator sz sx sy) := by
      rw [associator_apply, NormSymAlg.ofNormSym_sub, mul_comm (sz * sx) sy, mul_comm sz (sx * sy)]
      abel
    rw [h0, hasso z x y, NormSkewAlg.bracket_skew kx ⁅ky, kz⁆, NormSkewAlg.ofNormSkew_neg, neg_neg]
  have hs1 : NormSkewAlg.ofNormSkew ⁅ky, NormSkewAlg.toNormSkew R
      (NormSymAlg.ofNormSym (sz * sx))⁆ =
      -NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R sxz, ky⁆ := by
    rw [mul_comm sz sx, NormSkewAlg.bracket_skew ky, NormSkewAlg.ofNormSkew_neg]
  have hs2 : NormSymAlg.ofNormSym (sy * NormSymAlg.toNormSym R (NormSkewAlg.ofNormSkew ⁅kz, kx⁆)) =
      -NormSymAlg.ofNormSym (NormSymAlg.toNormSym R bxz * sy) := by
    rw [mul_comm sy, NormSkewAlg.bracket_skew kz kx, NormSkewAlg.ofNormSkew_neg,
      NormSymAlg.toNormSym_neg, neg_mul, NormSymAlg.ofNormSym_neg]
  have hj1 : NormSkewAlg.ofNormSkew ⁅ky, ⁅kz, kx⁆⁆ = -NormSkewAlg.ofNormSkew ⁅⁅kz, kx⁆, ky⁆ := by
    rw [NormSkewAlg.bracket_skew ky ⁅kz, kx⁆, NormSkewAlg.ofNormSkew_neg]
  have hsum : (x * y) * z - y * (z * x) =
      (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R bxy * sz) +
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R sxy, kz⁆ +
        NormSymAlg.ofNormSym (NormSymAlg.toNormSym R bxz * sy) +
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R sxz, ky⁆) +
      NormSkewAlg.ofNormSkew (⁅⁅kx, ky⁆, kz⁆ + ⁅⁅ky, kz⁆, kx⁆ + ⁅⁅kz, kx⁆, ky⁆) := by
    calc (x * y) * z - y * (z * x) =
        (NormSymAlg.ofNormSym (sx * sy * sz) - NormSymAlg.ofNormSym (sy * (sz * sx))) +
          NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew R sxy, kz⁆ +
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym R bxy * sz) +
          NormSkewAlg.ofNormSkew ⁅⁅kx, ky⁆, kz⁆ -
          NormSkewAlg.ofNormSkew ⁅ky, NormSkewAlg.toNormSkew R (NormSymAlg.ofNormSym (sz * sx))⁆ -
          NormSymAlg.ofNormSym (sy * NormSymAlg.toNormSym R (NormSkewAlg.ofNormSkew ⁅kz, kx⁆)) -
          NormSkewAlg.ofNormSkew ⁅ky, ⁅kz, kx⁆⁆ := by rw [h1, h2]; abel
      _ = _ := by
        rw [ha, hs1, hs2, hj1, NormSkewAlg.ofNormSkew_add, NormSkewAlg.ofNormSkew_add]; abel
  rw [hsum, hcouple x y z, hjac kx ky kz, NormSkewAlg.ofNormSkew_zero, zero_add]

namespace SixDimNearlyAssoc

open scoped NearlyAssociative

/-- The six-dimensional nearly associative `ℚ`-algebra `SixDimNearlyAssoc` is not
Lie-Poisson-Jordan admissible, showing that flexibility cannot be omitted in
`IsNearlyAssociative.isLiePoissonJordanAdmissible_of_isFlexible`. -/
theorem not_isLiePoissonJordanAdmissible :
    ¬ IsLiePoissonJordanAdmissible ℚ SixDimNearlyAssoc :=
  mt (IsNearlyAssociative.isLiePoissonJordanAdmissible_iff_isFlexible (R := ℚ)).mp
    separation.2.2.2.1

/-- `NormSkewAlg ℚ SixDimNearlyAssoc` is a solvable Lie algebra over `ℚ`, yet the symmetric
product subspace `A • A` is not contained in its center `Z(NormSkewAlg ℚ SixDimNearlyAssoc)`. -/
theorem solvable_and_not_flexible_center :
    LieAlgebra.IsSolvable (NormSkewAlg ℚ SixDimNearlyAssoc) ∧
      ∃ x y : SixDimNearlyAssoc,
        NormSkewAlg.toNormSkew ℚ
            (NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℚ x * NormSymAlg.toNormSym ℚ y)) ∉
          LieAlgebra.center ℚ (NormSkewAlg ℚ SixDimNearlyAssoc) := by
  refine ⟨IsNearlyAssociative.isSolvable_normSkewAlg, ?_⟩
  by_contra! h
  exact separation.2.2.2.1 ((IsNearlyAssociative.isFlexible_iff_symm_mem_center (R := ℚ)).mpr h)

end SixDimNearlyAssoc

end NearlyAssociative

end
