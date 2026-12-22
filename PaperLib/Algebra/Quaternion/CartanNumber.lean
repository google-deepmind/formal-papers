module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cartan Numbers over a Commutative Ring

This module develops the four-dimensional non-commutative associative algebra of **Cartan numbers**
`QuaternionAlgebra.CartanNumber R` over an arbitrary commutative ring `R`, generated over `R` by
the three imaginary units `cartanI`, `cartanJ`, and `cartanK` subject to the multiplication rules
$$i^2 = 1, \quad j^2 = k^2 = 0, \quad i j = j, \quad j i = -j, \quad
  i k = -k, \quad k i = k, \quad j k = 1 + i, \quad k j = 1 - i.$$

The algebra carries a coordinatewise `R`-module and `R`-algebra structure (`Ring`, `Algebra`,
`Module.Free`, `Module.Finite`, and `cartan_finrank_eq_four` under `[StrongRankCondition R]`), a
conjugation anti-involution `star` (`StarRing`, `StarModule`, `IsStarNormal`), a functorial ring
homomorphism `cartanNumberMap` along `R →+* S` together with the canonical `ℝ`-algebra embedding
`cartanOfReal : CartanNumber ℝ →ₐ[ℝ] CartanNumber ℂ`, a multiplicative quadratic character
`cartanCharacter q = q.re ^ 2 - q.imI ^ 2 - 2 * q.imJ * q.imK` satisfying
`q * star q = star q * q = algebraMap R _ (cartanCharacter q)`, and canonical `2 × 2` matrix
algebra isomorphisms `cartanToMatrixAlgEquiv` (over `[CommRing R] [Invertible (2 : R)]`) and
`toMatrixField` (over `[Field K] [NeZero (2 : K)]`) intertwining `cartanCharacter` with
`Matrix.det` and `star` with `Matrix.adjugate`. All theorems are proved under the standard Lean
axioms.

## Main declarations

* `QuaternionAlgebra.CartanNumber`: four-component structure `q = re + imI · i + imJ · j + imK · k`
  over `R` with `AddCommGroup`, `Ring`, `Algebra`, `StarRing`, `StarModule`, `Module.Free`, and
  `Module.Finite` instances, imaginary units `CartanNumber.cartanI`, `CartanNumber.cartanJ`,
  `CartanNumber.cartanK`, and coordinate equivalence
  `CartanNumber.cartanEquivTuple : CartanNumber R ≃ₗ[R] (Fin 4 → R)`.
* `QuaternionAlgebra.CartanNumber.cartanNumberMap`, `QuaternionAlgebra.CartanNumber.cartanOfReal`:
  functorial ring homomorphism along `R →+* S` and canonical `ℝ`-algebra embedding
  `CartanNumber ℝ →ₐ[ℝ] CartanNumber ℂ`.
* `QuaternionAlgebra.CartanNumber.cartanCharacter`: multiplicative quadratic character
  `C(q) = q.re ^ 2 - q.imI ^ 2 - 2 * q.imJ * q.imK` satisfying `q * star q = star q * q = C(q)`.
* `QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv`,
  `QuaternionAlgebra.CartanNumber.toMatrixField`: `2 × 2` matrix algebra isomorphisms over
  `[CommRing R] [Invertible (2 : R)]` and `[Field K] [NeZero (2 : K)]`, intertwining
  `cartanCharacter` with `Matrix.det` and `star` with `Matrix.adjugate`.

## References

* Selime Beyza Özçevik, Abdullah Dertli, *Cartan Horadam Spinors*, arXiv:2512.07837 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace QuaternionAlgebra

open scoped Matrix

/-- A Cartan number `q = re + imI · i + imJ · j + imK · k` over `R`, with basis multiplication
rules `i² = 1`, `j² = k² = 0`, `i j = j`, `j i = -j`, `i k = -k`, `k i = k`, `j k = 1 + i`, and
`k j = 1 - i`. -/
@[ext]
structure CartanNumber (R : Type*) where
  /-- The scalar (`1`) coordinate of a Cartan number. -/
  re : R
  /-- The `i`-coordinate of a Cartan number. -/
  imI : R
  /-- The `j`-coordinate of a Cartan number. -/
  imJ : R
  /-- The `k`-coordinate of a Cartan number. -/
  imK : R

namespace CartanNumber

section Basic
variable {R : Type*}

@[simp, grind =]
theorem cartan_mk_eta (q : CartanNumber R) : ⟨q.re, q.imI, q.imJ, q.imK⟩ = q := rfl

/-- Equivalence between `CartanNumber R` and `Fin 4 → R` reading off `(re, imI, imJ, imK)`. -/
@[expose] def cartanEquivFn (R : Type*) : CartanNumber R ≃ (Fin 4 → R) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv _ := rfl
  right_inv v := by ext a; fin_cases a <;> rfl

/-- `CartanNumber R` is a subsingleton whenever `R` is a subsingleton. -/
instance instCartanSubsingleton [Subsingleton R] : Subsingleton (CartanNumber R) :=
  (cartanEquivFn R).subsingleton

/-- `CartanNumber R` is nontrivial whenever `R` is nontrivial. -/
instance instCartanNontrivial [Nontrivial R] : Nontrivial (CartanNumber R) :=
  (cartanEquivFn R).surjective.nontrivial

/-- The scalar part `q.re` of a Cartan number `q`. -/
@[expose] def cartanScalarPart (q : CartanNumber R) : R := q.re

theorem cartanScalarPart_def (q : CartanNumber R) : q.cartanScalarPart = q.re := rfl

@[simp, grind =]
theorem cartanScalarPart_eq_re (q : CartanNumber R) : q.cartanScalarPart = q.re := rfl
end Basic

section Zero
variable {R : Type*} [Zero R]

/-- Zero Cartan number `⟨0, 0, 0, 0⟩`. -/
instance instCartanZero : Zero (CartanNumber R) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Default `0` inhabitant of `CartanNumber R`. -/
instance instCartanInhabited : Inhabited (CartanNumber R) := ⟨0⟩

theorem cartan_zero_def : (0 : CartanNumber R) = ⟨0, 0, 0, 0⟩ := rfl

@[simp, grind =] theorem re_cartanZero : (0 : CartanNumber R).re = 0 := rfl

@[simp, grind =] theorem imI_cartanZero : (0 : CartanNumber R).imI = 0 := rfl

@[simp, grind =] theorem imJ_cartanZero : (0 : CartanNumber R).imJ = 0 := rfl

@[simp, grind =] theorem imK_cartanZero : (0 : CartanNumber R).imK = 0 := rfl

/-- The pure vector part `q.imI · i + q.imJ · j + q.imK · k` of a Cartan number `q`. -/
@[expose] def vectorPart (q : CartanNumber R) : CartanNumber R := ⟨0, q.imI, q.imJ, q.imK⟩

theorem vectorPart_def (q : CartanNumber R) : q.vectorPart = ⟨0, q.imI, q.imJ, q.imK⟩ := rfl

@[simp, grind =] theorem re_vectorPart (q : CartanNumber R) : q.vectorPart.re = 0 := rfl

@[simp, grind =] theorem imI_vectorPart (q : CartanNumber R) : q.vectorPart.imI = q.imI := rfl

@[simp, grind =] theorem imJ_vectorPart (q : CartanNumber R) : q.vectorPart.imJ = q.imJ := rfl

@[simp, grind =] theorem imK_vectorPart (q : CartanNumber R) : q.vectorPart.imK = q.imK := rfl
end Zero

section Units
variable {R : Type*} [Zero R] [One R]

/-- Unit Cartan number `⟨1, 0, 0, 0⟩`. -/
instance instCartanOne : One (CartanNumber R) := ⟨⟨1, 0, 0, 0⟩⟩

/-- The first imaginary Cartan unit `i = ⟨0, 1, 0, 0⟩` satisfying `i ^ 2 = 1`. -/
@[expose] def cartanI : CartanNumber R := ⟨0, 1, 0, 0⟩

/-- The second imaginary Cartan unit `j = ⟨0, 0, 1, 0⟩` satisfying `j ^ 2 = 0`. -/
@[expose] def cartanJ : CartanNumber R := ⟨0, 0, 1, 0⟩

/-- The third imaginary Cartan unit `k = ⟨0, 0, 0, 1⟩` satisfying `k ^ 2 = 0`. -/
@[expose] def cartanK : CartanNumber R := ⟨0, 0, 0, 1⟩

theorem cartan_one_def : (1 : CartanNumber R) = ⟨1, 0, 0, 0⟩ := rfl

theorem cartanI_def : (cartanI : CartanNumber R) = ⟨0, 1, 0, 0⟩ := rfl

theorem cartanJ_def : (cartanJ : CartanNumber R) = ⟨0, 0, 1, 0⟩ := rfl

theorem cartanK_def : (cartanK : CartanNumber R) = ⟨0, 0, 0, 1⟩ := rfl

@[simp, grind =] theorem re_cartanOne : (1 : CartanNumber R).re = 1 := rfl

@[simp, grind =] theorem imI_cartanOne : (1 : CartanNumber R).imI = 0 := rfl

@[simp, grind =] theorem imJ_cartanOne : (1 : CartanNumber R).imJ = 0 := rfl

@[simp, grind =] theorem imK_cartanOne : (1 : CartanNumber R).imK = 0 := rfl

@[simp, grind =] theorem re_cartanI : (cartanI : CartanNumber R).re = 0 := rfl

@[simp, grind =] theorem imI_cartanI : (cartanI : CartanNumber R).imI = 1 := rfl

@[simp, grind =] theorem imJ_cartanI : (cartanI : CartanNumber R).imJ = 0 := rfl

@[simp, grind =] theorem imK_cartanI : (cartanI : CartanNumber R).imK = 0 := rfl

@[simp, grind =] theorem re_cartanJ : (cartanJ : CartanNumber R).re = 0 := rfl

@[simp, grind =] theorem imI_cartanJ : (cartanJ : CartanNumber R).imI = 0 := rfl

@[simp, grind =] theorem imJ_cartanJ : (cartanJ : CartanNumber R).imJ = 1 := rfl

@[simp, grind =] theorem imK_cartanJ : (cartanJ : CartanNumber R).imK = 0 := rfl

@[simp, grind =] theorem re_cartanK : (cartanK : CartanNumber R).re = 0 := rfl

@[simp, grind =] theorem imI_cartanK : (cartanK : CartanNumber R).imI = 0 := rfl

@[simp, grind =] theorem imJ_cartanK : (cartanK : CartanNumber R).imJ = 0 := rfl

@[simp, grind =] theorem imK_cartanK : (cartanK : CartanNumber R).imK = 1 := rfl
end Units

section SMul
variable {S T R : Type*}

/-- Coordinatewise scalar action on `CartanNumber R`. -/
instance instCartanSMul [SMul S R] : SMul S (CartanNumber R) where
  smul s q := ⟨s • q.re, s • q.imI, s • q.imJ, s • q.imK⟩

/-- Scalar tower compatibility for coordinatewise scalar actions on `CartanNumber R`. -/
instance instCartanIsScalarTower [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (CartanNumber R) where smul_assoc s t _ := by ext <;> exact smul_assoc s t _

/-- Commuting coordinatewise scalar actions on `CartanNumber R`. -/
instance instCartanSMulCommClass [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (CartanNumber R) where smul_comm s t _ := by ext <;> exact smul_comm s t _

@[simp, grind =]
theorem re_cartanSMul [SMul S R] (s : S) (q : CartanNumber R) : (s • q).re = s • q.re := rfl

@[simp, grind =]
theorem imI_cartanSMul [SMul S R] (s : S) (q : CartanNumber R) : (s • q).imI = s • q.imI := rfl

@[simp, grind =]
theorem imJ_cartanSMul [SMul S R] (s : S) (q : CartanNumber R) : (s • q).imJ = s • q.imJ := rfl

@[simp, grind =]
theorem imK_cartanSMul [SMul S R] (s : S) (q : CartanNumber R) : (s • q).imK = s • q.imK := rfl
end SMul

section Algebra
variable {S R : Type*} [CommRing R]

/-- Coordinatewise addition on `CartanNumber R`. -/
instance instCartanAdd : Add (CartanNumber R) where
  add q p := ⟨q.re + p.re, q.imI + p.imI, q.imJ + p.imJ, q.imK + p.imK⟩

/-- Coordinatewise negation on `CartanNumber R`. -/
instance instCartanNeg : Neg (CartanNumber R) where neg q := ⟨-q.re, -q.imI, -q.imJ, -q.imK⟩

/-- Coordinatewise subtraction on `CartanNumber R`. -/
instance instCartanSub : Sub (CartanNumber R) where
  sub q p := ⟨q.re - p.re, q.imI - p.imI, q.imJ - p.imJ, q.imK - p.imK⟩

/-- Cartan multiplication generated by `i² = 1`, `j² = k² = 0`, `i j = j`, `j i = -j`,
`i k = -k`, `k i = k`, `j k = 1 + i`, and `k j = 1 - i`. -/
instance instCartanMul : Mul (CartanNumber R) where
  mul q p :=
    ⟨q.re * p.re + q.imI * p.imI + q.imJ * p.imK + q.imK * p.imJ,
      q.re * p.imI + q.imI * p.re + q.imJ * p.imK - q.imK * p.imJ,
      q.re * p.imJ + q.imI * p.imJ + q.imJ * p.re - q.imJ * p.imI,
      q.re * p.imK - q.imI * p.imK + q.imK * p.re + q.imK * p.imI⟩

/-- Natural-number cast into the scalar component of `CartanNumber R`. -/
instance instCartanNatCast : NatCast (CartanNumber R) where natCast n := ⟨n, 0, 0, 0⟩

/-- Integer cast into the scalar component of `CartanNumber R`. -/
instance instCartanIntCast : IntCast (CartanNumber R) where intCast z := ⟨z, 0, 0, 0⟩

@[simp, grind =]
theorem re_cartanAdd (q p : CartanNumber R) : (q + p).re = q.re + p.re := rfl

@[simp, grind =]
theorem imI_cartanAdd (q p : CartanNumber R) : (q + p).imI = q.imI + p.imI := rfl

@[simp, grind =]
theorem imJ_cartanAdd (q p : CartanNumber R) : (q + p).imJ = q.imJ + p.imJ := rfl

@[simp, grind =]
theorem imK_cartanAdd (q p : CartanNumber R) : (q + p).imK = q.imK + p.imK := rfl

@[simp, grind =] theorem re_cartanNeg (q : CartanNumber R) : (-q).re = -q.re := rfl

@[simp, grind =] theorem imI_cartanNeg (q : CartanNumber R) : (-q).imI = -q.imI := rfl

@[simp, grind =] theorem imJ_cartanNeg (q : CartanNumber R) : (-q).imJ = -q.imJ := rfl

@[simp, grind =] theorem imK_cartanNeg (q : CartanNumber R) : (-q).imK = -q.imK := rfl

@[simp, grind =]
theorem re_cartanSub (q p : CartanNumber R) : (q - p).re = q.re - p.re := rfl

@[simp, grind =]
theorem imI_cartanSub (q p : CartanNumber R) : (q - p).imI = q.imI - p.imI := rfl

@[simp, grind =]
theorem imJ_cartanSub (q p : CartanNumber R) : (q - p).imJ = q.imJ - p.imJ := rfl

@[simp, grind =]
theorem imK_cartanSub (q p : CartanNumber R) : (q - p).imK = q.imK - p.imK := rfl

theorem cartan_smul_def (r : R) (q : CartanNumber R) :
    r • q = ⟨r * q.re, r * q.imI, r * q.imJ, r * q.imK⟩ := rfl

@[simp, norm_cast, grind =]
theorem re_cartanNatCast (n : ℕ) : (n : CartanNumber R).re = n := rfl

@[simp, norm_cast, grind =]
theorem imI_cartanNatCast (n : ℕ) : (n : CartanNumber R).imI = 0 := rfl

@[simp, norm_cast, grind =]
theorem imJ_cartanNatCast (n : ℕ) : (n : CartanNumber R).imJ = 0 := rfl

@[simp, norm_cast, grind =]
theorem imK_cartanNatCast (n : ℕ) : (n : CartanNumber R).imK = 0 := rfl

@[simp, norm_cast, grind =]
theorem re_cartanIntCast (z : ℤ) : (z : CartanNumber R).re = z := rfl

@[simp, norm_cast, grind =]
theorem imI_cartanIntCast (z : ℤ) : (z : CartanNumber R).imI = 0 := rfl

@[simp, norm_cast, grind =]
theorem imJ_cartanIntCast (z : ℤ) : (z : CartanNumber R).imJ = 0 := rfl

@[simp, norm_cast, grind =]
theorem imK_cartanIntCast (z : ℤ) : (z : CartanNumber R).imK = 0 := rfl

@[simp, grind =] theorem re_cartanMul (q p : CartanNumber R) :
    (q * p).re = q.re * p.re + q.imI * p.imI + q.imJ * p.imK + q.imK * p.imJ := rfl

@[simp, grind =] theorem imI_cartanMul (q p : CartanNumber R) :
    (q * p).imI = q.re * p.imI + q.imI * p.re + q.imJ * p.imK - q.imK * p.imJ := rfl

@[simp, grind =] theorem imJ_cartanMul (q p : CartanNumber R) :
    (q * p).imJ = q.re * p.imJ + q.imI * p.imJ + q.imJ * p.re - q.imJ * p.imI := rfl

@[simp, grind =] theorem imK_cartanMul (q p : CartanNumber R) :
    (q * p).imK = q.re * p.imK - q.imI * p.imK + q.imK * p.re + q.imK * p.imI := rfl

/-- Abelian group structure on `CartanNumber R` under coordinatewise addition. -/
instance instCartanAddCommGroup : AddCommGroup (CartanNumber R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n q := n • q; nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z q := z • q; zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Associative unital ring structure on `CartanNumber R`. -/
instance instCartanRing : Ring (CartanNumber R) where
  __ := instCartanAddCommGroup
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

@[simp] theorem re_cartanOfNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : CartanNumber R).re = ofNat(n) := rfl

@[simp] theorem imI_cartanOfNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : CartanNumber R).imI = 0 := rfl

@[simp] theorem imJ_cartanOfNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : CartanNumber R).imJ = 0 := rfl

@[simp] theorem imK_cartanOfNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : CartanNumber R).imK = 0 := rfl

/-- Module structure on `CartanNumber R` over any semiring acting linearly on `R`. -/
instance instCartanModule [Semiring S] [Module S R] : Module S (CartanNumber R) where
  one_smul _ := by ext <;> exact one_smul S _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul S _

/-- `S`-algebra structure on `CartanNumber R` for any commutative `S`-algebra `R`, sending `s : S`
to `⟨algebraMap S R s, 0, 0, 0⟩`. -/
instance instCartanAlgebra [CommSemiring S] [Algebra S R] : Algebra S (CartanNumber R) where
  algebraMap :=
    { toFun s := ⟨algebraMap S R s, 0, 0, 0⟩, map_one' := by ext <;> simp
      map_mul' _ _ := by ext <;> simp, map_zero' := by ext <;> simp
      map_add' _ _ := by ext <;> simp }
  commutes' _ _ := by ext <;> simp [Algebra.commutes]
  smul_def' _ _ := by ext <;> simp [Algebra.smul_def]

theorem cartan_algebraMap_def (r : R) : algebraMap R (CartanNumber R) r = ⟨r, 0, 0, 0⟩ := rfl

@[simp, grind =] theorem re_cartanAlgebraMap [CommSemiring S] [Algebra S R] (s : S) :
    (algebraMap S (CartanNumber R) s).re = algebraMap S R s := rfl

@[simp, grind =] theorem imI_cartanAlgebraMap [CommSemiring S] [Algebra S R] (s : S) :
    (algebraMap S (CartanNumber R) s).imI = 0 := rfl

@[simp, grind =] theorem imJ_cartanAlgebraMap [CommSemiring S] [Algebra S R] (s : S) :
    (algebraMap S (CartanNumber R) s).imJ = 0 := rfl

@[simp, grind =] theorem imK_cartanAlgebraMap [CommSemiring S] [Algebra S R] (s : S) :
    (algebraMap S (CartanNumber R) s).imK = 0 := rfl

/-- The scalar algebra map `R →+* CartanNumber R` is injective. -/
theorem cartan_algebraMap_injective : Function.Injective (algebraMap R (CartanNumber R)) :=
  fun _ _ h ↦ congrArg re h

/-- Conjugation `q̄ = q.re - q.imI · i - q.imJ · j - q.imK · k` on `CartanNumber R`. -/
instance instCartanStar : Star (CartanNumber R) where
  star q := ⟨q.re, -q.imI, -q.imJ, -q.imK⟩

theorem cartan_star_def (q : CartanNumber R) : star q = ⟨q.re, -q.imI, -q.imJ, -q.imK⟩ := rfl

@[simp, grind =] theorem re_cartanStar (q : CartanNumber R) : (star q).re = q.re := rfl

@[simp, grind =] theorem imI_cartanStar (q : CartanNumber R) : (star q).imI = -q.imI := rfl

@[simp, grind =] theorem imJ_cartanStar (q : CartanNumber R) : (star q).imJ = -q.imJ := rfl

@[simp, grind =] theorem imK_cartanStar (q : CartanNumber R) : (star q).imK = -q.imK := rfl

/-- Cartan conjugation is an involutive ring anti-automorphism (`StarRing`). -/
instance instCartanStarRing : StarRing (CartanNumber R) where
  star_involutive _ := by ext <;> simp
  star_mul _ _ := by ext <;> simp <;> ring
  star_add _ _ := by ext <;> simp <;> ring

/-- `CartanNumber R` is a `StarModule` over any scalar monoid `S` with trivial star acting
distributively on `R` (in particular over `R` itself whenever `[Star R] [TrivialStar R]`). -/
instance instCartanStarModule [Monoid S] [DistribMulAction S R] [Star S] [TrivialStar S] :
    StarModule S (CartanNumber R) where star_smul _ _ := by ext <;> simp [smul_neg]

@[simp, grind =] theorem cartan_star_algebraMap (r : R) :
    star (algebraMap R (CartanNumber R) r) = algebraMap R (CartanNumber R) r := by ext <;> simp

variable (R) in
/-- Coordinate `R`-linear equivalence `CartanNumber R ≃ₗ[R] (Fin 4 → R)` sending `q` to
`![q.re, q.imI, q.imJ, q.imK]`. -/
@[expose] def cartanEquivTuple : CartanNumber R ≃ₗ[R] (Fin 4 → R) where
  __ := cartanEquivFn R
  map_add' _ _ := by ext a; fin_cases a <;> rfl
  map_smul' _ _ := by ext a; fin_cases a <;> rfl

@[simp, grind =]
theorem cartanEquivTuple_apply (q : CartanNumber R) :
    cartanEquivTuple R q = ![q.re, q.imI, q.imJ, q.imK] := rfl

@[simp, grind =]
theorem cartanEquivTuple_symm_apply (v : Fin 4 → R) :
    (cartanEquivTuple R).symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- `CartanNumber R` is a free `R`-module of rank `4`. -/
instance instCartanModuleFree : Module.Free R (CartanNumber R) :=
  .of_basis (.ofEquivFun (cartanEquivTuple R))

/-- `CartanNumber R` is a finitely generated `R`-module. -/
instance instCartanModuleFinite : Module.Finite R (CartanNumber R) :=
  .of_basis (.ofEquivFun (cartanEquivTuple R))

/-- Over any commutative ring `R` satisfying the strong rank condition, `CartanNumber R` has
`finrank` equal to `4`. -/
theorem cartan_finrank_eq_four [StrongRankCondition R] :
    Module.finrank R (CartanNumber R) = 4 := by
  rw [Module.finrank_eq_card_basis (.ofEquivFun (cartanEquivTuple R)), Fintype.card_fin]

@[simp, grind =] theorem cartanI_mul_i : (cartanI : CartanNumber R) * cartanI = 1 := by
  ext <;> simp

@[simp, grind =] theorem cartanI_sq : (cartanI : CartanNumber R) ^ 2 = 1 := by simp [sq]

@[simp, grind =] theorem cartanJ_mul_j : (cartanJ : CartanNumber R) * cartanJ = 0 := by
  ext <;> simp

@[simp, grind =] theorem cartanJ_sq : (cartanJ : CartanNumber R) ^ 2 = 0 := by simp [sq]

@[simp, grind =] theorem cartanK_mul_k : (cartanK : CartanNumber R) * cartanK = 0 := by
  ext <;> simp

@[simp, grind =] theorem cartanK_sq : (cartanK : CartanNumber R) ^ 2 = 0 := by simp [sq]

@[simp, grind =] theorem cartanI_mul_j : (cartanI : CartanNumber R) * cartanJ = cartanJ := by
  ext <;> simp

@[simp, grind =] theorem cartanJ_mul_i : (cartanJ : CartanNumber R) * cartanI = -cartanJ := by
  ext <;> simp

@[simp, grind =] theorem cartanI_mul_k : (cartanI : CartanNumber R) * cartanK = -cartanK := by
  ext <;> simp

@[simp, grind =] theorem cartanK_mul_i : (cartanK : CartanNumber R) * cartanI = cartanK := by
  ext <;> simp

@[simp, grind =] theorem cartanJ_mul_k : (cartanJ : CartanNumber R) * cartanK = 1 + cartanI := by
  ext <;> simp

@[simp, grind =] theorem cartanK_mul_j : (cartanK : CartanNumber R) * cartanJ = 1 - cartanI := by
  ext <;> simp

@[simp, grind =] theorem star_cartanI : star (cartanI : CartanNumber R) = -cartanI := by
  ext <;> simp

@[simp, grind =] theorem star_cartanJ : star (cartanJ : CartanNumber R) = -cartanJ := by
  ext <;> simp

@[simp, grind =] theorem star_cartanK : star (cartanK : CartanNumber R) = -cartanK := by
  ext <;> simp

/-- Expansion of any Cartan number in the standard basis `{1, i, j, k}`. -/
theorem eq_algebraMap_add_smul (q : CartanNumber R) :
    q = algebraMap R (CartanNumber R) q.re + q.imI • cartanI + q.imJ • cartanJ +
      q.imK • cartanK := by ext <;> simp

/-- Expansion of `⟨a, b, c, d⟩` in the standard basis `{1, i, j, k}`. -/
theorem mk_eq_algebraMap_add_smul (a b c d : R) :
    (⟨a, b, c, d⟩ : CartanNumber R) =
      algebraMap R (CartanNumber R) a + b • cartanI + c • cartanJ + d • cartanK := by
  ext <;> simp

/-- Decomposition of a Cartan number into its scalar and vector parts. -/
theorem eq_algebraMap_scalarPart_add_vectorPart (q : CartanNumber R) :
    q = algebraMap R (CartanNumber R) q.cartanScalarPart + q.vectorPart := by ext <;> simp

/-- Conjugation negates the vector part while fixing the scalar part. -/
theorem star_eq_algebraMap_scalarPart_sub_vectorPart (q : CartanNumber R) :
    star q = algebraMap R (CartanNumber R) q.cartanScalarPart - q.vectorPart := by ext <;> simp

/-- Whenever `2 ≠ 0` in `R`, multiplication in `CartanNumber R` is non-commutative (`i j ≠ j i`). -/
theorem i_mul_j_ne_j_mul_i (h2 : (2 : R) ≠ 0) :
    (cartanI : CartanNumber R) * cartanJ ≠ cartanJ * cartanI := by
  intro h
  have him : ((cartanI : CartanNumber R) * cartanJ).imJ =
      ((cartanJ : CartanNumber R) * cartanI).imJ := congrArg imJ h
  simp only [cartanI_mul_j, cartanJ_mul_i, imJ_cartanJ, imJ_cartanNeg] at him
  exact h2 (by linear_combination him)
end Algebra

section Map
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Functorial ring homomorphism `CartanNumber R →+* CartanNumber S` induced coordinatewise by a
ring homomorphism `f : R →+* S`. -/
@[expose] def cartanNumberMap (f : R →+* S) : CartanNumber R →+* CartanNumber S where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

theorem cartanNumberMap_def (f : R →+* S) (q : CartanNumber R) :
    cartanNumberMap f q = ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩ := rfl

@[simp, grind =] theorem re_cartanNumberMap (f : R →+* S) (q : CartanNumber R) :
    (cartanNumberMap f q).re = f q.re := rfl

@[simp, grind =] theorem imI_cartanNumberMap (f : R →+* S) (q : CartanNumber R) :
    (cartanNumberMap f q).imI = f q.imI := rfl

@[simp, grind =] theorem imJ_cartanNumberMap (f : R →+* S) (q : CartanNumber R) :
    (cartanNumberMap f q).imJ = f q.imJ := rfl

@[simp, grind =] theorem imK_cartanNumberMap (f : R →+* S) (q : CartanNumber R) :
    (cartanNumberMap f q).imK = f q.imK := rfl

@[simp, grind =] theorem cartanNumberMap_id (q : CartanNumber R) :
    cartanNumberMap (RingHom.id R) q = q := rfl

@[simp, grind =] theorem cartanNumberMap_comp (g : S →+* T) (f : R →+* S) (q : CartanNumber R) :
    cartanNumberMap (g.comp f) q = cartanNumberMap g (cartanNumberMap f q) := rfl

@[simp, grind =] theorem cartanNumberMap_star (f : R →+* S) (q : CartanNumber R) :
    cartanNumberMap f (star q) = star (cartanNumberMap f q) := by ext <;> simp

@[simp, grind =] theorem cartanNumberMap_i (f : R →+* S) :
    cartanNumberMap f (cartanI : CartanNumber R) = cartanI := by ext <;> simp

@[simp, grind =] theorem cartanNumberMap_j (f : R →+* S) :
    cartanNumberMap f (cartanJ : CartanNumber R) = cartanJ := by ext <;> simp

@[simp, grind =] theorem cartanNumberMap_k (f : R →+* S) :
    cartanNumberMap f (cartanK : CartanNumber R) = cartanK := by ext <;> simp

@[simp, grind =] theorem cartanNumberMap_algebraMap (f : R →+* S) (r : R) :
    cartanNumberMap f (algebraMap R (CartanNumber R) r) =
      algebraMap S (CartanNumber S) (f r) := by
  ext <;> simp

@[simp, grind =] theorem cartanNumberMap_smul (f : R →+* S) (r : R) (q : CartanNumber R) :
    cartanNumberMap f (r • q) = f r • cartanNumberMap f q := by ext <;> simp

/-- Canonical `ℝ`-algebra embedding `CartanNumber ℝ →ₐ[ℝ] CartanNumber ℂ` induced by `ℝ ↪ ℂ`. -/
@[expose] def cartanOfReal : CartanNumber ℝ →ₐ[ℝ] CartanNumber ℂ where
  __ := cartanNumberMap Complex.ofRealHom
  commutes' _ := by ext <;> simp

theorem cartanOfReal_def (q : CartanNumber ℝ) :
    cartanOfReal q = ⟨(q.re : ℂ), (q.imI : ℂ), (q.imJ : ℂ), (q.imK : ℂ)⟩ := rfl

@[simp, grind =] theorem re_cartanOfReal (q : CartanNumber ℝ) :
    (cartanOfReal q).re = (q.re : ℂ) := rfl

@[simp, grind =] theorem imI_cartanOfReal (q : CartanNumber ℝ) :
    (cartanOfReal q).imI = (q.imI : ℂ) := rfl

@[simp, grind =] theorem imJ_cartanOfReal (q : CartanNumber ℝ) :
    (cartanOfReal q).imJ = (q.imJ : ℂ) := rfl

@[simp, grind =] theorem imK_cartanOfReal (q : CartanNumber ℝ) :
    (cartanOfReal q).imK = (q.imK : ℂ) := rfl

@[simp, grind =] theorem cartanOfReal_i :
    cartanOfReal (cartanI : CartanNumber ℝ) = cartanI := by ext <;> simp

@[simp, grind =] theorem cartanOfReal_j :
    cartanOfReal (cartanJ : CartanNumber ℝ) = cartanJ := by ext <;> simp

@[simp, grind =] theorem cartanOfReal_k :
    cartanOfReal (cartanK : CartanNumber ℝ) = cartanK := by ext <;> simp

@[simp, grind =] theorem cartanOfReal_star (q : CartanNumber ℝ) :
    cartanOfReal (star q) = star (cartanOfReal q) := by ext <;> simp

/-- `CartanNumber.cartanOfReal` is injective. -/
theorem cartanOfReal_injective : Function.Injective cartanOfReal := fun _ _ h ↦
  CartanNumber.ext (Complex.ofReal_injective (congrArg re h))
    (Complex.ofReal_injective (congrArg imI h))
    (Complex.ofReal_injective (congrArg imJ h))
    (Complex.ofReal_injective (congrArg imK h))
end Map

section Character
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The quadratic character `C(q) = q.re ^ 2 - q.imI ^ 2 - 2 * q.imJ * q.imK` of a Cartan number,
characterized by `q * star q = star q * q = algebraMap R _ (cartanCharacter q)`. -/
@[expose] def cartanCharacter (q : CartanNumber R) : R :=
  q.re ^ 2 - q.imI ^ 2 - 2 * q.imJ * q.imK

theorem cartanCharacter_def (q : CartanNumber R) :
    cartanCharacter q = q.re ^ 2 - q.imI ^ 2 - 2 * q.imJ * q.imK := rfl

@[simp, grind =] theorem cartanCharacter_mk (a b c d : R) :
    cartanCharacter (⟨a, b, c, d⟩ : CartanNumber R) = a ^ 2 - b ^ 2 - 2 * c * d := rfl

@[simp, grind =] theorem cartanCharacter_zero :
    cartanCharacter (0 : CartanNumber R) = 0 := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_one :
    cartanCharacter (1 : CartanNumber R) = 1 := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_i :
    cartanCharacter (cartanI : CartanNumber R) = -1 := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_j :
    cartanCharacter (cartanJ : CartanNumber R) = 0 := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_k :
    cartanCharacter (cartanK : CartanNumber R) = 0 := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_star (q : CartanNumber R) :
    cartanCharacter (star q) = cartanCharacter q := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_neg (q : CartanNumber R) :
    cartanCharacter (-q) = cartanCharacter q := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_algebraMap (r : R) :
    cartanCharacter (algebraMap R (CartanNumber R) r) = r ^ 2 := by simp [cartanCharacter_def]

@[simp, grind =] theorem cartanCharacter_smul (r : R) (q : CartanNumber R) :
    cartanCharacter (r • q) = r ^ 2 * cartanCharacter q := by
  simp only [cartanCharacter_def, re_cartanSMul, imI_cartanSMul, imJ_cartanSMul, imK_cartanSMul,
    smul_eq_mul]
  ring

/-- Multiplying a Cartan number on the right by its conjugate yields its scalar character. -/
theorem cartan_mul_star_self (q : CartanNumber R) :
    q * star q = algebraMap R (CartanNumber R) (cartanCharacter q) := by
  rw [cartan_algebraMap_def, cartanCharacter_def]; ext <;> simp <;> ring

/-- Multiplying a Cartan number on the left by its conjugate yields its scalar character. -/
theorem cartan_star_mul_self (q : CartanNumber R) :
    star q * q = algebraMap R (CartanNumber R) (cartanCharacter q) := by
  rw [cartan_algebraMap_def, cartanCharacter_def]; ext <;> simp <;> ring

/-- Every Cartan number commutes with its Cartan conjugate (`q q̄ = q̄ q`). -/
theorem cartan_mul_star_comm (q : CartanNumber R) : q * star q = star q * q := by
  rw [cartan_mul_star_self, cartan_star_mul_self]

/-- Every Cartan number is star-normal (`IsStarNormal`). -/
instance instCartanIsStarNormal (q : CartanNumber R) : IsStarNormal q where
  star_comm_self := Commute.eq (cartan_mul_star_comm q).symm

/-- The Cartan character is multiplicative: `C(q * p) = C(q) * C(p)`. -/
@[simp, grind =] theorem cartanCharacter_mul (q p : CartanNumber R) :
    cartanCharacter (q * p) = cartanCharacter q * cartanCharacter p := by
  simp only [cartanCharacter_def, re_cartanMul, imI_cartanMul, imJ_cartanMul, imK_cartanMul]
  ring

@[simp, grind =] theorem cartanCharacter_map (f : R →+* S) (q : CartanNumber R) :
    cartanCharacter (cartanNumberMap f q) = f (cartanCharacter q) := by
  simp [cartanCharacter_def, map_ofNat]

@[simp, grind =] theorem cartanCharacter_ofReal (q : CartanNumber ℝ) :
    cartanCharacter (cartanOfReal q) = ((cartanCharacter q : ℝ) : ℂ) := by
  simp [cartanCharacter_def]
end Character

section MatrixIsomorphism
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- `R`-algebra isomorphism `CartanNumber R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R` over any commutative
ring in which `2` is invertible, mapping `1, i, j, k` to their canonical `2 × 2` matrix
generators. -/
@[expose] def cartanToMatrixAlgEquiv : CartanNumber R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun q := Matrix.of
    ![![q.re + q.imJ + ⅟(2 : R) * q.imK, q.imI - q.imJ + ⅟(2 : R) * q.imK],
      ![q.imI + q.imJ - ⅟(2 : R) * q.imK, q.re - q.imJ - ⅟(2 : R) * q.imK]]
  invFun M :=
    ⟨⅟(2 : R) * (M 0 0 + M 1 1), ⅟(2 : R) * (M 0 1 + M 1 0),
      ⅟(2 : R) * (⅟(2 : R) * (M 0 0 - M 0 1 + M 1 0 - M 1 1)),
      ⅟(2 : R) * (M 0 0 + M 0 1 - M 1 0 - M 1 1)⟩
  left_inv q := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
    ext <;> simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination q.re * h2
    · linear_combination q.imI * h2
    · linear_combination (q.imJ * (2 * ⅟(2 : R) + 1)) * h2
    · linear_combination (q.imK * (2 * ⅟(2 : R) + 1)) * h2
  right_inv M := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · linear_combination (⅟(2 : R) * M 0 0 - ⅟(2 : R) * M 1 1 + M 0 0) * h2
    · linear_combination (⅟(2 : R) * M 0 1 - ⅟(2 : R) * M 1 0 + M 0 1) * h2
    · linear_combination (-⅟(2 : R) * M 0 1 + ⅟(2 : R) * M 1 0 + M 1 0) * h2
    · linear_combination (-⅟(2 : R) * M 0 0 + ⅟(2 : R) * M 1 1 + M 1 1) * h2
  map_mul' q p := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, re_cartanMul, imI_cartanMul,
        imJ_cartanMul, imK_cartanMul]
    · linear_combination -(q.imJ * p.imK + q.imK * p.imJ) * h2
    · linear_combination -(q.imJ * p.imK - q.imK * p.imJ) * h2
    · linear_combination -(q.imJ * p.imK - q.imK * p.imJ) * h2
    · linear_combination -(q.imJ * p.imK + q.imK * p.imJ) * h2
  map_add' q p := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, re_cartanAdd, imI_cartanAdd, imJ_cartanAdd, imK_cartanAdd] <;> ring
  map_smul' r q := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

theorem cartanToMatrixAlgEquiv_def (q : CartanNumber R) :
    cartanToMatrixAlgEquiv q = Matrix.of
      ![![q.re + q.imJ + ⅟(2 : R) * q.imK, q.imI - q.imJ + ⅟(2 : R) * q.imK],
        ![q.imI + q.imJ - ⅟(2 : R) * q.imK, q.re - q.imJ - ⅟(2 : R) * q.imK]] := rfl

@[simp, grind =] theorem cartanToMatrixAlgEquiv_apply_zero_zero (q : CartanNumber R) :
    cartanToMatrixAlgEquiv q 0 0 = q.re + q.imJ + ⅟(2 : R) * q.imK := rfl

@[simp, grind =] theorem cartanToMatrixAlgEquiv_apply_zero_one (q : CartanNumber R) :
    cartanToMatrixAlgEquiv q 0 1 = q.imI - q.imJ + ⅟(2 : R) * q.imK := rfl

@[simp, grind =] theorem cartanToMatrixAlgEquiv_apply_one_zero (q : CartanNumber R) :
    cartanToMatrixAlgEquiv q 1 0 = q.imI + q.imJ - ⅟(2 : R) * q.imK := rfl

@[simp, grind =] theorem cartanToMatrixAlgEquiv_apply_one_one (q : CartanNumber R) :
    cartanToMatrixAlgEquiv q 1 1 = q.re - q.imJ - ⅟(2 : R) * q.imK := rfl

@[simp, grind =] theorem cartanToMatrixAlgEquiv_symm_apply (M : Matrix (Fin 2) (Fin 2) R) :
    cartanToMatrixAlgEquiv.symm M =
      ⟨⅟(2 : R) * (M 0 0 + M 1 1), ⅟(2 : R) * (M 0 1 + M 1 0),
        ⅟(2 : R) * (⅟(2 : R) * (M 0 0 - M 0 1 + M 1 0 - M 1 1)),
        ⅟(2 : R) * (M 0 0 + M 0 1 - M 1 0 - M 1 1)⟩ := rfl

/-- Under `cartanToMatrixAlgEquiv`, `1` maps to the `2 × 2` identity matrix. -/
theorem cartanToMatrixAlgEquiv_one :
    cartanToMatrixAlgEquiv (1 : CartanNumber R) = 1 := map_one cartanToMatrixAlgEquiv

/-- Under `cartanToMatrixAlgEquiv`, `i` maps to `[[0, 1], [1, 0]]`. -/
theorem cartanToMatrixAlgEquiv_i :
    cartanToMatrixAlgEquiv (cartanI : CartanNumber R) = Matrix.of ![![0, 1], ![1, 0]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Under `cartanToMatrixAlgEquiv`, `j` maps to `[[1, -1], [1, -1]]`. -/
theorem cartanToMatrixAlgEquiv_j :
    cartanToMatrixAlgEquiv (cartanJ : CartanNumber R) = Matrix.of ![![1, -1], ![1, -1]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Under `cartanToMatrixAlgEquiv`, `k` maps to `(1 / 2) • [[1, 1], [-1, -1]]`. -/
theorem cartanToMatrixAlgEquiv_k :
    cartanToMatrixAlgEquiv (cartanK : CartanNumber R) =
      ⅟(2 : R) • Matrix.of ![![1, 1], ![-1, -1]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- The determinant of the `2 × 2` matrix of `q` equals its Cartan character `C(q)`. -/
@[simp, grind =] theorem det_cartanToMatrixAlgEquiv (q : CartanNumber R) :
    (cartanToMatrixAlgEquiv q).det = cartanCharacter q := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  rw [Matrix.det_fin_two, cartanCharacter_def]
  simp only [cartanToMatrixAlgEquiv_apply_zero_zero, cartanToMatrixAlgEquiv_apply_zero_one,
    cartanToMatrixAlgEquiv_apply_one_zero, cartanToMatrixAlgEquiv_apply_one_one]
  linear_combination (-2 * q.imJ * q.imK) * h2

/-- The trace of the `2 × 2` matrix of `q` equals `2 * q.re`. -/
@[simp, grind =] theorem trace_cartanToMatrixAlgEquiv (q : CartanNumber R) :
    (cartanToMatrixAlgEquiv q).trace = 2 * q.re := by
  simp only [Matrix.trace, Fin.sum_univ_two, Fin.isValue, Matrix.diag_apply,
    cartanToMatrixAlgEquiv_apply_zero_zero, cartanToMatrixAlgEquiv_apply_one_one]; ring

/-- `cartanToMatrixAlgEquiv` intertwines Cartan conjugation with the `2 × 2` matrix adjugate. -/
theorem cartanToMatrixAlgEquiv_star (q : CartanNumber R) :
    cartanToMatrixAlgEquiv (star q) = (cartanToMatrixAlgEquiv q).adjugate := by
  rw [Matrix.adjugate_fin_two]; ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
end MatrixIsomorphism

section MatrixField
variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- `K`-algebra isomorphism `CartanNumber K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K` over any field of
characteristic different from `2`, written directly with `/ 2` matrix entries. -/
@[expose] def toMatrixField : CartanNumber K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K where
  toFun q := Matrix.of
    ![![q.re + q.imJ + q.imK / 2, q.imI - q.imJ + q.imK / 2],
      ![q.imI + q.imJ - q.imK / 2, q.re - q.imJ - q.imK / 2]]
  invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2,
    (M 0 0 - M 0 1 + M 1 0 - M 1 1) / 4, (M 0 0 + M 0 1 - M 1 0 - M 1 1) / 2⟩
  left_inv q := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    ext <;> simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      field_simp <;> ring
  right_inv M := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> field_simp <;> ring
  map_mul' q p := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, re_cartanMul, imI_cartanMul,
        imJ_cartanMul, imK_cartanMul] <;> field_simp <;> ring
  map_add' q p := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, re_cartanAdd, imI_cartanAdd, imJ_cartanAdd, imK_cartanAdd] <;> ring
  map_smul' r q := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

theorem toMatrixField_def (q : CartanNumber K) :
    toMatrixField q = Matrix.of
      ![![q.re + q.imJ + q.imK / 2, q.imI - q.imJ + q.imK / 2],
        ![q.imI + q.imJ - q.imK / 2, q.re - q.imJ - q.imK / 2]] := rfl

@[simp, grind =] theorem toMatrixField_apply_zero_zero (q : CartanNumber K) :
    toMatrixField q 0 0 = q.re + q.imJ + q.imK / 2 := rfl

@[simp, grind =] theorem toMatrixField_apply_zero_one (q : CartanNumber K) :
    toMatrixField q 0 1 = q.imI - q.imJ + q.imK / 2 := rfl

@[simp, grind =] theorem toMatrixField_apply_one_zero (q : CartanNumber K) :
    toMatrixField q 1 0 = q.imI + q.imJ - q.imK / 2 := rfl

@[simp, grind =] theorem toMatrixField_apply_one_one (q : CartanNumber K) :
    toMatrixField q 1 1 = q.re - q.imJ - q.imK / 2 := rfl

@[simp, grind =] theorem toMatrixField_symm_apply (M : Matrix (Fin 2) (Fin 2) K) :
    toMatrixField.symm M =
      ⟨(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2,
        (M 0 0 - M 0 1 + M 1 0 - M 1 1) / 4, (M 0 0 + M 0 1 - M 1 0 - M 1 1) / 2⟩ := rfl

/-- `toMatrixField` agrees with `cartanToMatrixAlgEquiv` whenever `[Invertible (2 : K)]` is
present. -/
theorem toMatrixField_eq_toMatrixAlgEquiv [Invertible (2 : K)] (q : CartanNumber K) :
    toMatrixField q = cartanToMatrixAlgEquiv q := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [invOf_eq_inv, div_eq_inv_mul]

@[simp, grind =] theorem det_toMatrixField (q : CartanNumber K) :
    (toMatrixField q).det = cartanCharacter q := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  rw [toMatrixField_eq_toMatrixAlgEquiv, det_cartanToMatrixAlgEquiv]

@[simp, grind =] theorem trace_toMatrixField (q : CartanNumber K) :
    (toMatrixField q).trace = 2 * q.re := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  rw [toMatrixField_eq_toMatrixAlgEquiv, trace_cartanToMatrixAlgEquiv]

/-- `toMatrixField` intertwines Cartan conjugation with the `2 × 2` matrix adjugate. -/
theorem toMatrixField_star (q : CartanNumber K) :
    toMatrixField (star q) = (toMatrixField q).adjugate := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  rw [toMatrixField_eq_toMatrixAlgEquiv, toMatrixField_eq_toMatrixAlgEquiv,
    cartanToMatrixAlgEquiv_star]
end MatrixField

end CartanNumber

end QuaternionAlgebra
