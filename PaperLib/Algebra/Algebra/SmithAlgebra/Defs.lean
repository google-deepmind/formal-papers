/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OreExtension.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.OreExtension.Triangular

import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Smith Algebras: Iterated Ore Construction, Universal Property, and Casimir Elements

Over an arbitrary commutative ring `R` and polynomial parameter `g : R[X]`, this module constructs
the Smith algebra `SmithAlgebra R g` as the twice-iterated Ore extension
`R[h][x; σ_x][y; σ_y, δ_y]` with `x * p(h) = p(h + 1) * x`, `y * p(h) = p(h - 1) * y`, and
`y * x - x * y = g(h)`, establishes its universal property for Smith triples, free-algebra
quotient presentation, and torus twist automorphisms, and constructs the backward difference
operator and central Casimir elements.

## Main definitions

* `PaperLib.Algebra.SmithAlgebra.IsSmithTriple`: Smith triple predicate in an `R`-algebra.
* `PaperLib.Algebra.SmithAlgebra.sigmaX`, `PaperLib.Algebra.SmithAlgebra.LowerBorel`,
  `PaperLib.Algebra.SmithAlgebra.sigmaY`, `PaperLib.Algebra.SmithAlgebra.deltaY`,
  `PaperLib.Algebra.SmithAlgebra`: iterated Ore construction `R[h][x; σ_x][y; σ_y, δ_y]`.
* `PaperLib.Algebra.SmithAlgebra.x`, `PaperLib.Algebra.SmithAlgebra.y`,
  `PaperLib.Algebra.SmithAlgebra.h`, `PaperLib.Algebra.SmithAlgebra.cartanHom`: generators and
  Cartan homomorphism.
* `PaperLib.Algebra.SmithAlgebra.liftAlgHom`, `PaperLib.Algebra.SmithAlgebra.liftAlgHomEquiv`,
  `PaperLib.Algebra.SmithAlgebra.relIdeal`, `PaperLib.Algebra.SmithAlgebra.freeAlgebraEquiv`:
  universal mapping property and three-generator free-algebra quotient presentation.
* `PaperLib.Algebra.SmithAlgebra.torusTwist`, `PaperLib.Algebra.SmithAlgebra.torusTwistHom`:
  torus twist automorphisms and action of `Rˣ`.
* `PaperLib.Algebra.SmithAlgebra.delta`, `PaperLib.Algebra.SmithAlgebra.casimir`: backward
  difference operator and Casimir elements.

## Main results

* `PaperLib.Algebra.SmithAlgebra.h_mul_y_sub_y_mul_h`,
  `PaperLib.Algebra.SmithAlgebra.h_mul_x_sub_x_mul_h`,
  `PaperLib.Algebra.SmithAlgebra.y_mul_x_sub_x_mul_y`,
  `PaperLib.Algebra.SmithAlgebra.isSmithTriple_x_y_h`: defining Smith relations.
* `PaperLib.Algebra.SmithAlgebra.adjoin_x_y_h`,
  `PaperLib.Algebra.SmithAlgebra.induction_generators`,
  `PaperLib.Algebra.SmithAlgebra.ringHom_ext`, `PaperLib.Algebra.SmithAlgebra.algHom_ext`,
  `PaperLib.Algebra.SmithAlgebra.algHom_ext_iff`: generation and extensionality.
* `PaperLib.Algebra.SmithAlgebra.sum_range_delta_comp`,
  `PaperLib.Algebra.SmithAlgebra.casimir_eq_y_mul_x_sub`,
  `PaperLib.Algebra.SmithAlgebra.casimir_mem_center`,
  `PaperLib.Algebra.SmithAlgebra.commute_casimir`,
  `PaperLib.Algebra.SmithAlgebra.torusTwist_casimir`: telescoping sum, Casimir centrality, and
  torus invariance.

## References

* S. P. Smith, *A class of algebras similar to the enveloping algebra of $\mathfrak{sl}(2)$*,
  Trans. Amer. Math. Soc. **322** (1990), no. 1, 285–314, DOI:10.2307/2001532.
* J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics 11, AMS (1996),
  DOI:10.1090/gsm/011.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, AMS (2001), DOI:10.1090/gsm/030.
* Vyacheslav Futorny, Samuel A. Lopes, Eduardo M. Mendonça, *Representations of Smith algebras
  which are free over the Cartan subalgebra*, arXiv:2308.07881 (2023) (source licensed under CC
  BY 4.0).

## Tags

Smith algebra, Ore extension, Casimir element, noncommutative algebra
-/

public section

noncomputable section

open Polynomial TauCeti

namespace PaperLib.Algebra

namespace SmithAlgebra

/-! ### 1. Smith triples -/

section SmithTriple

/-- A triple `(x', y', h')` in an `R`-algebra `A` is a Smith triple with parameter `g : R[X]` if
`h' * y' - y' * h' = y'`, `h' * x' - x' * h' = -x'`, and
`y' * x' - x' * y' = Polynomial.aeval h' g`. -/
@[expose]
def IsSmithTriple (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (g : R[X]) (x' y' h' : A) : Prop :=
  (h' * y' - y' * h' = y') ∧ (h' * x' - x' * h' = -x') ∧
    (y' * x' - x' * y' = Polynomial.aeval h' g)

/-- Definitional unfolding of `IsSmithTriple`. -/
theorem isSmithTriple_def (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (g : R[X]) (x' y' h' : A) :
    IsSmithTriple R g x' y' h' =
      ((h' * y' - y' * h' = y') ∧ (h' * x' - x' * h' = -x') ∧
        (y' * x' - x' * y' = Polynomial.aeval h' g)) :=
  rfl

/-- Characterization of `IsSmithTriple` as the conjunction of the three defining relations. -/
@[grind =]
theorem isSmithTriple_iff {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (g : R[X]) (x' y' h' : A) :
    IsSmithTriple R g x' y' h' ↔
      (h' * y' - y' * h' = y') ∧ (h' * x' - x' * h' = -x') ∧
        (y' * x' - x' * y' = Polynomial.aeval h' g) :=
  Iff.rfl

section Accessors

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {g : R[X]} {x' y' h' : A}

/-- The first defining relation `h' * y' - y' * h' = y'` of a Smith triple. -/
theorem IsSmithTriple.h_mul_y_sub (ht : IsSmithTriple R g x' y' h') :
    h' * y' - y' * h' = y' :=
  ht.1

/-- The second defining relation `h' * x' - x' * h' = -x'` of a Smith triple. -/
theorem IsSmithTriple.h_mul_x_sub (ht : IsSmithTriple R g x' y' h') :
    h' * x' - x' * h' = -x' :=
  ht.2.1

/-- The third defining relation `y' * x' - x' * y' = Polynomial.aeval h' g` of a Smith triple. -/
theorem IsSmithTriple.y_mul_x_sub (ht : IsSmithTriple R g x' y' h') :
    y' * x' - x' * y' = Polynomial.aeval h' g :=
  ht.2.2

/-- Any `R`-algebra homomorphism sends a Smith triple to a Smith triple. -/
theorem IsSmithTriple.map {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B)
    (ht : IsSmithTriple R g x' y' h') :
    IsSmithTriple R g (φ x') (φ y') (φ h') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_sub, ht.h_mul_y_sub]
  · rw [← map_mul, ← map_mul, ← map_sub, ht.h_mul_x_sub, map_neg]
  · rw [← map_mul, ← map_mul, ← map_sub, ht.y_mul_x_sub, Polynomial.aeval_algHom_apply]

/-- An injective `R`-algebra homomorphism reflects and preserves Smith triples. -/
theorem IsSmithTriple.map_iff {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B)
    (hφ : Function.Injective φ) :
    IsSmithTriple R g (φ x') (φ y') (φ h') ↔ IsSmithTriple R g x' y' h' := by
  refine ⟨fun ht ↦ ⟨hφ ?_, hφ ?_, hφ ?_⟩, fun ht ↦ ht.map φ⟩
  · simpa only [map_sub, map_mul] using ht.h_mul_y_sub
  · simpa only [map_sub, map_mul, map_neg] using ht.h_mul_x_sub
  · simpa only [map_sub, map_mul, Polynomial.aeval_algHom_apply] using ht.y_mul_x_sub

end Accessors

/-- An `R`-algebra equivalence preserves and reflects Smith triples. -/
@[simp, grind =]
theorem isSmithTriple_algEquiv_iff {R : Type*} [CommRing R] {A B : Type*}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] (e : A ≃ₐ[R] B)
    (g : R[X]) (x' y' h' : A) :
    IsSmithTriple R g (e x') (e y') (e h') ↔ IsSmithTriple R g x' y' h' :=
  IsSmithTriple.map_iff e.toAlgHom e.injective

end SmithTriple

/-! ### 2. Iterated Ore construction of the Smith algebra -/

section IteratedOre

variable (R : Type*) [CommRing R]

/-- The shift automorphism `X ↦ X + 1` of `R[X]`, twisting multiplication by `x`. -/
@[expose]
def sigmaX : R[X] →ₐ[R] R[X] := Polynomial.aeval (Polynomial.X + 1)

@[simp, grind =]
theorem sigmaX_X : sigmaX R Polynomial.X = Polynomial.X + 1 := Polynomial.aeval_X _

@[simp, grind =]
theorem sigmaX_C (a : R) : sigmaX R (Polynomial.C a) = Polynomial.C a := Polynomial.aeval_C _ a

private def sigmaXInv : R[X] →ₐ[R] R[X] := Polynomial.aeval (Polynomial.X - 1)

@[simp]
private theorem sigmaXInv_sigmaX (p : R[X]) : sigmaXInv R (sigmaX R p) = p :=
  DFunLike.congr_fun (Polynomial.algHom_ext <| by simp [sigmaXInv] :
    (sigmaXInv R).comp (sigmaX R) = AlgHom.id R _) p

@[simp]
private theorem sigmaX_sigmaXInv (p : R[X]) : sigmaX R (sigmaXInv R p) = p :=
  DFunLike.congr_fun (Polynomial.algHom_ext <| by simp [sigmaXInv] :
    (sigmaX R).comp (sigmaXInv R) = AlgHom.id R _) p

/-- `sigmaX` is injective. -/
theorem sigmaX_injective : Function.Injective (sigmaX R) :=
  Function.LeftInverse.injective (sigmaXInv_sigmaX R)

/-- `sigmaX` is bijective. -/
theorem sigmaX_bijective : Function.Bijective (sigmaX R) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨sigmaXInv R, sigmaXInv_sigmaX R, sigmaX_sigmaXInv R⟩

/-- The lower Borel algebra `R[h][x; σ_x]`, in which `x * h = (h + 1) * x`. -/
abbrev LowerBorel : Type _ :=
  OreExtension (sigmaX R) (0 : SigmaDerivation (sigmaX R))

/-- The shift automorphism `h ↦ h - 1`, `x ↦ x` of `LowerBorel R`, twisting multiplication
by `y`. -/
def sigmaY : LowerBorel R →ₐ[R] LowerBorel R :=
  OreExtension.liftAlgHom (OreExtension.CAlgHom.comp (sigmaXInv R)) OreExtension.X fun _ ↦ by
    simp [OreExtension.X_mul_C]

@[simp, grind =]
theorem sigmaY_C (p : R[X]) :
    sigmaY R (OreExtension.C p) = OreExtension.C (Polynomial.aeval (Polynomial.X - 1) p) := by
  rw [sigmaY, OreExtension.liftAlgHom_C, AlgHom.comp_apply, OreExtension.CAlgHom_eq_C]
  rfl

@[simp, grind =]
theorem sigmaY_X : sigmaY R OreExtension.X = OreExtension.X :=
  OreExtension.liftAlgHom_X _ _ _

private theorem sigmaY_C_inv (p : R[X]) :
    sigmaY R (OreExtension.C p) = OreExtension.C (sigmaXInv R p) :=
  sigmaY_C R p

private def sigmaYInv : LowerBorel R →ₐ[R] LowerBorel R :=
  OreExtension.liftAlgHom (OreExtension.CAlgHom.comp (sigmaX R)) OreExtension.X fun _ ↦ by
    simp [OreExtension.X_mul_C]

private theorem sigmaYInv_sigmaY (b : LowerBorel R) : sigmaYInv R (sigmaY R b) = b :=
  DFunLike.congr_fun (OreExtension.algHom_ext
    (fun _ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, sigmaY_C_inv, sigmaYInv,
        OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C, sigmaX_sigmaXInv])
    (by simp [sigmaYInv]) : (sigmaYInv R).comp (sigmaY R) = AlgHom.id R _) b

private theorem sigmaY_sigmaYInv (b : LowerBorel R) : sigmaY R (sigmaYInv R b) = b :=
  DFunLike.congr_fun (OreExtension.algHom_ext
    (fun _ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, sigmaYInv,
        OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C, sigmaY_C_inv, sigmaXInv_sigmaX])
    (by simp [sigmaYInv]) : (sigmaY R).comp (sigmaYInv R) = AlgHom.id R _) b

/-- `sigmaY` is injective. -/
theorem sigmaY_injective : Function.Injective (sigmaY R) :=
  Function.LeftInverse.injective (sigmaYInv_sigmaY R)

/-- `sigmaY` is bijective. -/
theorem sigmaY_bijective : Function.Bijective (sigmaY R) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨sigmaYInv R, sigmaYInv_sigmaY R, sigmaY_sigmaYInv R⟩

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp]
private lemma mat2_zero_zero {α : Type*} (a b c d : α) : mat2 a b c d 0 0 = a := rfl

@[simp]
private lemma mat2_zero_one {α : Type*} (a b c d : α) : mat2 a b c d 0 1 = b := by
  simp [mat2]

@[simp]
private lemma mat2_one_zero {α : Type*} (a b c d : α) : mat2 a b c d 1 0 = c := by
  simp [mat2]

@[simp]
private lemma mat2_one_one {α : Type*} (a b c d : α) : mat2 a b c d 1 1 = d := by
  simp [mat2]

private def diagMatrixHom : LowerBorel R →ₐ[R] Matrix (Fin 2) (Fin 2) (LowerBorel R) where
  toFun r := mat2 (sigmaY R r) 0 0 r
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' _ _ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  commutes' _ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]

@[simp]
private lemma diagMatrixHom_apply (r : LowerBorel R) :
    diagMatrixHom R r = mat2 (sigmaY R r) 0 0 r := rfl

private def triangularHom (g : R[X]) :
    LowerBorel R →ₐ[R] Matrix (Fin 2) (Fin 2) (LowerBorel R) :=
  OreExtension.liftAlgHom ((diagMatrixHom R).comp OreExtension.CAlgHom)
    (mat2 OreExtension.X (OreExtension.C g) 0 OreExtension.X)
    fun p ↦ Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
          Fin.sum_univ_two, AlgHom.comp_apply, OreExtension.CAlgHom_eq_C, diagMatrixHom_apply,
          sigmaY_C_inv, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
          SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, mul_zero, zero_mul, add_zero, zero_add,
          sigmaXInv_sigmaX]
      · rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
          sigmaX_sigmaXInv]
      · rw [← OreExtension.C_mul, ← OreExtension.C_mul, mul_comm p]
      · rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]

private theorem triangularHom_shape (g : R[X]) (r : LowerBorel R) :
    triangularHom R g r 0 0 = sigmaY R r ∧ triangularHom R g r 1 0 = 0 ∧
      triangularHom R g r 1 1 = r := by
  induction r using OreExtension.induction_on_mul with
  | C _ => simp [triangularHom, diagMatrixHom, mat2]
  | X => simp [triangularHom, mat2]
  | add _ _ hr hs => simp [hr.1, hr.2.1, hr.2.2, hs.1, hs.2.1, hs.2.2]
  | mul _ _ hr hs =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hr.1, hr.2.1, hr.2.2, hs.1, hs.2.1, hs.2.2]

/-- The skew derivation of the second Ore extension, vanishing on `R[h]` and sending `x` to
`g(h)`. -/
def deltaY (g : R[X]) : SigmaDerivation (sigmaY R) :=
  SigmaDerivation.ofMatrix (triangularHom R g) (fun r ↦ (triangularHom_shape R g r).1)
    (fun r ↦ (triangularHom_shape R g r).2.2)

@[simp, grind =]
theorem deltaY_C (g p : R[X]) : deltaY R g (OreExtension.C p) = 0 := by
  simp [deltaY, triangularHom, diagMatrixHom, mat2]

@[simp, grind =]
theorem deltaY_X (g : R[X]) : deltaY R g OreExtension.X = OreExtension.C g := by
  simp [deltaY, triangularHom, mat2]

end IteratedOre

end SmithAlgebra

/-- The Smith algebra `𝒮_R(g)` over a commutative ring `R` with parameter `g : R[X]`,
constructed as the twice-iterated Ore extension `R[h][x; σ_x][y; σ_y, δ_y]`. -/
abbrev SmithAlgebra (R : Type*) [CommRing R] (g : R[X]) : Type _ :=
  OreExtension (SmithAlgebra.sigmaY R) (SmithAlgebra.deltaY R g)

namespace SmithAlgebra

/-! ### 3. Generators, defining relations, and Cartan homomorphism -/

section Generators

variable (R : Type*) [CommRing R] (g : R[X])

/-- The generator `x` of `SmithAlgebra R g`. -/
@[expose]
def x : SmithAlgebra R g := OreExtension.C OreExtension.X

/-- The generator `y` of `SmithAlgebra R g`. -/
@[expose]
def y : SmithAlgebra R g := OreExtension.X

/-- The Cartan generator `h` of `SmithAlgebra R g`. -/
@[expose]
def h : SmithAlgebra R g := OreExtension.C (OreExtension.C Polynomial.X)

/-- Unfolding lemma for the generator `x`. -/
theorem x_def : x R g = OreExtension.C OreExtension.X := rfl

/-- Unfolding lemma for the generator `y`. -/
theorem y_def : y R g = OreExtension.X := rfl

/-- Unfolding lemma for the Cartan generator `h`. -/
theorem h_def : h R g = OreExtension.C (OreExtension.C Polynomial.X) := rfl

/-- The defining commutator `h * y - y * h = y`. -/
theorem h_mul_y_sub_y_mul_h : h R g * y R g - y R g * h R g = y R g := by
  have hyh : y R g * h R g = h R g * y R g - y R g := by
    rw [y_def, h_def, OreExtension.X_mul_C, sigmaY_C, Polynomial.aeval_X, deltaY_C, map_zero,
      add_zero]
    simp only [map_sub, OreExtension.C_one, ← h_def, sub_mul, one_mul]
  rw [hyh, sub_sub_cancel]

/-- The product relation `h * y = y * h + y`. -/
theorem h_mul_y : h R g * y R g = y R g * h R g + y R g := by
  calc h R g * y R g = (h R g * y R g - y R g * h R g) + y R g * h R g := (sub_add_cancel _ _).symm
    _ = y R g + y R g * h R g := by rw [h_mul_y_sub_y_mul_h]
    _ = y R g * h R g + y R g := add_comm _ _

/-- The skew commutation relation `y * h = h * y - y`. -/
theorem y_mul_h : y R g * h R g = h R g * y R g - y R g := by
  rw [h_mul_y]; abel

/-- The defining commutator `h * x - x * h = -x`. -/
theorem h_mul_x_sub_x_mul_h : h R g * x R g - x R g * h R g = -x R g := by
  have hlb : (OreExtension.X : LowerBorel R) * OreExtension.C Polynomial.X =
      OreExtension.C Polynomial.X * OreExtension.X + OreExtension.X := by
    rw [OreExtension.X_mul_C, sigmaX_X, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
      add_zero, map_add, OreExtension.C_one, add_mul, one_mul]
  have hC := congrArg (OreExtension.CAlgHom (σ := sigmaY R) (δ := deltaY R g)) hlb
  simp only [map_mul, map_add, OreExtension.CAlgHom_eq_C, ← x_def, ← h_def] at hC
  rw [hC]; abel

/-- The product relation `h * x = x * h - x`. -/
theorem h_mul_x : h R g * x R g = x R g * h R g - x R g := by
  calc h R g * x R g = (h R g * x R g - x R g * h R g) + x R g * h R g := (sub_add_cancel _ _).symm
    _ = -x R g + x R g * h R g := by rw [h_mul_x_sub_x_mul_h]
    _ = x R g * h R g - x R g := by rw [add_comm, ← sub_eq_add_neg]

/-- The skew commutation relation `x * h = h * x + x`. -/
theorem x_mul_h : x R g * h R g = h R g * x R g + x R g := by
  rw [h_mul_x]; abel

/-- The canonical Cartan homomorphism `R[X] →ₐ[R] SmithAlgebra R g` sending `X ↦ h`. -/
@[expose]
def cartanHom : R[X] →ₐ[R] SmithAlgebra R g := Polynomial.aeval (h R g)

/-- Definitional characterization of `cartanHom`. -/
theorem cartanHom_def : cartanHom R g = Polynomial.aeval (h R g) := rfl

@[simp, grind =]
theorem cartanHom_X : cartanHom R g Polynomial.X = h R g := Polynomial.aeval_X _

@[simp, grind =]
theorem cartanHom_C (a : R) :
    cartanHom R g (Polynomial.C a) = algebraMap R (SmithAlgebra R g) a :=
  Polynomial.aeval_C _ a

/-- `cartanHom R g p` agrees with the nested constant inclusion `OreExtension.C (OreExtension.C p)`.
-/
theorem cartanHom_apply_eq_C (p : R[X]) :
    cartanHom R g p = OreExtension.C (OreExtension.C p) := by
  let ι : R[X] →ₐ[R] SmithAlgebra R g :=
    (OreExtension.CAlgHom (σ := sigmaY R) (δ := deltaY R g)).comp
      (OreExtension.CAlgHom (σ := sigmaX R) (δ := 0))
  have heq : cartanHom R g = ι := Polynomial.algHom_ext <| by
    simp only [cartanHom_X, ι, AlgHom.comp_apply, OreExtension.CAlgHom_eq_C, ← h_def]
  have hp := DFunLike.congr_fun heq p
  simpa only [ι, AlgHom.comp_apply, OreExtension.CAlgHom_eq_C] using hp

/-- The defining commutator `y * x - x * y = Polynomial.aeval (h R g) g`. -/
theorem y_mul_x_sub_x_mul_y :
    y R g * x R g - x R g * y R g = Polynomial.aeval (h R g) g := by
  rw [y_def, x_def, OreExtension.X_mul_C, sigmaY_X, deltaY_X, ← x_def, ← y_def,
    add_sub_cancel_left, ← cartanHom_apply_eq_C, cartanHom_def]

/-- The product relation `y * x = x * y + Polynomial.aeval (h R g) g`. -/
theorem y_mul_x : y R g * x R g = x R g * y R g + Polynomial.aeval (h R g) g := by
  rw [← y_mul_x_sub_x_mul_y R g]; abel

/-- The reversed product relation `x * y = y * x - Polynomial.aeval (h R g) g`. -/
theorem x_mul_y : x R g * y R g = y R g * x R g - Polynomial.aeval (h R g) g := by
  rw [y_mul_x]; abel

/-- The canonical generators `(x, y, h)` form a Smith triple in `SmithAlgebra R g`. -/
theorem isSmithTriple_x_y_h : IsSmithTriple R g (x R g) (y R g) (h R g) :=
  ⟨h_mul_y_sub_y_mul_h R g, h_mul_x_sub_x_mul_h R g, y_mul_x_sub_x_mul_y R g⟩

end Generators

/-! ### 4. Generation, universal property, and free-algebra presentation -/

section Generation

variable (R : Type*) [CommRing R] (g : R[X])

/-- The generators `x`, `y`, `h` generate `SmithAlgebra R g` as an `R`-algebra. -/
theorem adjoin_x_y_h : Algebra.adjoin R {x R g, y R g, h R g} = ⊤ := by
  set S := Algebra.adjoin R {x R g, y R g, h R g}
  have hx : x R g ∈ S := Algebra.subset_adjoin (by simp)
  have hy : y R g ∈ S := Algebra.subset_adjoin (by simp)
  have hpoly : ∀ p : R[X],
      OreExtension.CAlgHom (σ := sigmaY R) (δ := deltaY R g)
        (OreExtension.CAlgHom (σ := sigmaX R) (δ := 0) p) ∈ S := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq => simpa only [map_add] using S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul, map_mul,
        AlgHom.map_algebraMap, AlgHom.map_algebraMap, map_pow, map_pow, OreExtension.CAlgHom_eq_C,
        OreExtension.CAlgHom_eq_C, ← h_def]
      exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem (Algebra.subset_adjoin (by simp)) n)
  have hlb : ∀ b : LowerBorel R,
      OreExtension.CAlgHom (σ := sigmaY R) (δ := deltaY R g) b ∈ S := fun b ↦ by
    induction b using OreExtension.induction_on_mul with
    | C p => simpa only [OreExtension.CAlgHom_eq_C] using hpoly p
    | X => simpa only [OreExtension.CAlgHom_eq_C, ← x_def] using hx
    | add _ _ hb₁ hb₂ => simpa only [map_add] using S.add_mem hb₁ hb₂
    | mul _ _ hb₁ hb₂ => simpa only [map_mul] using S.mul_mem hb₁ hb₂
  have htop : ∀ w : SmithAlgebra R g, w ∈ S := fun w ↦ by
    induction w using OreExtension.induction_on_mul with
    | C b => simpa only [← OreExtension.CAlgHom_eq_C] using hlb b
    | X => simpa only [← y_def] using hy
    | add _ _ hz₁ hz₂ => exact S.add_mem hz₁ hz₂
    | mul _ _ hz₁ hz₂ => exact S.mul_mem hz₁ hz₂
  ext z
  simp only [Algebra.mem_top, iff_true]
  exact htop z

/-- Induction principle on the generators `x`, `y`, `h` of `SmithAlgebra R g`. -/
@[elab_as_elim]
theorem induction_generators {P : SmithAlgebra R g → Prop}
    (hx : P (x R g)) (hy : P (y R g)) (hh : P (h R g))
    (halg : ∀ r : R, P (algebraMap R (SmithAlgebra R g) r))
    (hadd : ∀ a b, P a → P b → P (a + b)) (hmul : ∀ a b, P a → P b → P (a * b))
    (z : SmithAlgebra R g) : P z := by
  have hz : z ∈ Algebra.adjoin R {x R g, y R g, h R g} := by
    rw [adjoin_x_y_h]; exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem _ hm => rcases hm with rfl | rfl | rfl <;> assumption
  | algebraMap r => exact halg r
  | add a b _ _ ha hb => exact hadd a b ha hb
  | mul a b _ _ ha hb => exact hmul a b ha hb

/-- Two ring homomorphisms out of `SmithAlgebra R g` agreeing on constants and `x`, `y`, `h` are
equal. -/
theorem ringHom_ext {A : Type*} [Semiring A] {φ ψ : SmithAlgebra R g →+* A}
    (halg : ∀ r : R, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (hx : φ (x R g) = ψ (x R g)) (hy : φ (y R g) = ψ (y R g))
    (hh : φ (h R g) = ψ (h R g)) : φ = ψ := by
  ext z
  induction z using induction_generators R g with
  | hx => exact hx
  | hy => exact hy
  | hh => exact hh
  | halg r => exact halg r
  | hadd _ _ ha hb => rw [map_add, map_add, ha, hb]
  | hmul _ _ ha hb => rw [map_mul, map_mul, ha, hb]

end Generation

section Universal

private lemma mul_aeval_eq_aeval_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {z h' : A} (t : R) (hz : z * h' = (h' + algebraMap R A t) * z) (p : R[X]) :
    z * Polynomial.aeval h' p =
      Polynomial.aeval h' (Polynomial.aeval (Polynomial.X + Polynomial.C t) p) * z := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_add,
      AlgHom.map_algebraMap]
    rw [← mul_assoc z, ← Algebra.commutes r z, mul_assoc, (SemiconjBy.pow_right hz n).eq,
      mul_assoc]

private def liftLowerBorel (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (x' h' : A) (hhx : h' * x' - x' * h' = -x') : LowerBorel R →ₐ[R] A :=
  OreExtension.liftAlgHom (Polynomial.aeval h') x' fun p ↦ by
    have hxh : x' * h' = (h' + algebraMap R A 1) * x' := by
      calc x' * h' = h' * x' - (h' * x' - x' * h') := (sub_sub_cancel _ _).symm
        _ = h' * x' - (-x') := by rw [hhx]
        _ = (h' + algebraMap R A 1) * x' := by rw [map_one, add_mul, one_mul, sub_neg_eq_add]
    rw [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    simpa only [sigmaX, Polynomial.C_1] using mul_aeval_eq_aeval_mul 1 hxh p

/-- Every `R`-algebra homomorphism out of `SmithAlgebra R g` maps `(x, y, h)` to a Smith triple. -/
theorem isSmithTriple_of_algHom {R : Type*} [CommRing R] {g : R[X]} {A : Type*} [Ring A]
    [Algebra R A] (φ : SmithAlgebra R g →ₐ[R] A) :
    IsSmithTriple R g (φ (x R g)) (φ (y R g)) (φ (h R g)) :=
  (isSmithTriple_x_y_h R g).map φ

/-- Universal mapping property of `SmithAlgebra R g`: any Smith triple `(x', y', h')` in an
`R`-algebra `A` with parameter `g` determines a unique `R`-algebra homomorphism
`SmithAlgebra R g →ₐ[R] A`. -/
def liftAlgHom (R : Type*) [CommRing R] (g : R[X]) {A : Type*} [Ring A] [Algebra R A]
    (x' y' h' : A) (ht : IsSmithTriple R g x' y' h') : SmithAlgebra R g →ₐ[R] A :=
  OreExtension.liftAlgHom (liftLowerBorel R x' h' ht.h_mul_x_sub) y' fun b ↦ by
    have hyh : y' * h' = (h' + algebraMap R A (-1)) * y' := by
      calc y' * h' = h' * y' - (h' * y' - y' * h') := (sub_sub_cancel _ _).symm
        _ = h' * y' - y' := by rw [ht.h_mul_y_sub]
        _ = (h' + algebraMap R A (-1)) * y' := by
          rw [map_neg, map_one, add_mul, neg_mul, one_mul, sub_eq_add_neg]
    induction b using OreExtension.induction_on_mul with
    | C p =>
      simpa only [liftLowerBorel, OreExtension.liftAlgHom_C, sigmaY_C, deltaY_C, map_zero,
        add_zero, Polynomial.C_neg, Polynomial.C_1, sub_eq_add_neg] using
        mul_aeval_eq_aeval_mul (-1) hyh p
    | X =>
      simp only [liftLowerBorel, OreExtension.liftAlgHom_X, OreExtension.liftAlgHom_C, sigmaY_X,
        deltaY_X]
      rw [← ht.y_mul_x_sub]; abel
    | add _ _ hb₁ hb₂ => simp only [map_add, mul_add, add_mul, hb₁, hb₂]; abel
    | mul _ _ hb₁ hb₂ =>
      simp only [map_mul, SigmaDerivation.leibniz, map_add]
      rw [← mul_assoc, hb₁, add_mul, mul_assoc, hb₂, mul_add, ← mul_assoc]; abel

variable (R : Type*) [CommRing R] (g : R[X]) {A : Type*} [Ring A] [Algebra R A]

@[simp, grind =]
theorem liftAlgHom_x (x' y' h' : A) (ht : IsSmithTriple R g x' y' h') :
    liftAlgHom R g x' y' h' ht (x R g) = x' := by
  rw [x_def, liftAlgHom, OreExtension.liftAlgHom_C, liftLowerBorel, OreExtension.liftAlgHom_X]

@[simp, grind =]
theorem liftAlgHom_y (x' y' h' : A) (ht : IsSmithTriple R g x' y' h') :
    liftAlgHom R g x' y' h' ht (y R g) = y' := by
  rw [y_def, liftAlgHom, OreExtension.liftAlgHom_X]

@[simp, grind =]
theorem liftAlgHom_h (x' y' h' : A) (ht : IsSmithTriple R g x' y' h') :
    liftAlgHom R g x' y' h' ht (h R g) = h' := by
  rw [h_def, liftAlgHom, OreExtension.liftAlgHom_C, liftLowerBorel, OreExtension.liftAlgHom_C,
    Polynomial.aeval_X]

/-- Uniqueness of `R`-algebra homomorphisms out of `SmithAlgebra R g`. -/
@[ext]
theorem algHom_ext {φ ψ : SmithAlgebra R g →ₐ[R] A}
    (hx : φ (x R g) = ψ (x R g)) (hy : φ (y R g) = ψ (y R g))
    (hh : φ (h R g) = ψ (h R g)) : φ = ψ :=
  AlgHom.toRingHom_injective <|
    ringHom_ext R g (fun r ↦ by simp only [RingHom.coe_coe, AlgHom.commutes]) hx hy hh

/-- Universal mapping property equivalence identifying `SmithAlgebra R g →ₐ[R] A` with Smith
triples `(x', y', h')` in `A` with parameter `g`. -/
@[expose]
def liftAlgHomEquiv :
    { t : A × A × A // IsSmithTriple R g t.1 t.2.1 t.2.2 } ≃ (SmithAlgebra R g →ₐ[R] A) where
  toFun t := liftAlgHom R g t.val.1 t.val.2.1 t.val.2.2 t.property
  invFun φ := ⟨(φ (x R g), φ (y R g), φ (h R g)), isSmithTriple_of_algHom φ⟩
  left_inv _ := Subtype.ext <| Prod.ext (liftAlgHom_x R g _ _ _ _)
    (Prod.ext (liftAlgHom_y R g _ _ _ _) (liftAlgHom_h R g _ _ _ _))
  right_inv _ := algHom_ext R g (liftAlgHom_x R g _ _ _ _)
    (liftAlgHom_y R g _ _ _ _) (liftAlgHom_h R g _ _ _ _)

@[simp, grind =]
theorem liftAlgHomEquiv_apply (t : { t : A × A × A // IsSmithTriple R g t.1 t.2.1 t.2.2 }) :
    liftAlgHomEquiv R g t = liftAlgHom R g t.val.1 t.val.2.1 t.val.2.2 t.property :=
  rfl

@[simp, grind =]
theorem liftAlgHomEquiv_symm_apply (φ : SmithAlgebra R g →ₐ[R] A) :
    (liftAlgHomEquiv R g).symm φ = ⟨(φ (x R g), φ (y R g), φ (h R g)),
      isSmithTriple_of_algHom φ⟩ :=
  rfl

end Universal

section FreePresentation

variable (R : Type*) [CommRing R] (g : R[X])

/-- The two-sided defining ideal in `FreeAlgebra R (Fin 3)` generated by the three Smith
relations on `(X₀, X₁, X₂) ↔ (x, y, h)`. -/
@[expose]
def relIdeal : TwoSidedIdeal (FreeAlgebra R (Fin 3)) :=
  TwoSidedIdeal.span
    { FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 -
        FreeAlgebra.ι R 1,
      FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 +
        FreeAlgebra.ι R 0,
      FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 -
        Polynomial.aeval (FreeAlgebra.ι R 2) g }

/-- Unfolding lemma for `relIdeal`. -/
theorem relIdeal_def :
    relIdeal R g = TwoSidedIdeal.span
      { FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 -
          FreeAlgebra.ι R 1,
        FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 +
          FreeAlgebra.ι R 0,
        FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 -
          Polynomial.aeval (FreeAlgebra.ι R 2) g } :=
  rfl

private def freeToSmith : FreeAlgebra R (Fin 3) →ₐ[R] SmithAlgebra R g :=
  FreeAlgebra.lift R ![x R g, y R g, h R g]

private lemma relIdeal_le_ker :
    (relIdeal R g).ringCon ≤ RingCon.ker (freeToSmith R g).toRingHom := by
  have h0 : freeToSmith R g (FreeAlgebra.ι R 0) = x R g := by simp [freeToSmith]
  have h1 : freeToSmith R g (FreeAlgebra.ι R 1) = y R g := by simp [freeToSmith]
  have h2 : freeToSmith R g (FreeAlgebra.ι R 2) = h R g := by simp [freeToSmith]
  have hid : relIdeal R g ≤ TwoSidedIdeal.ker (freeToSmith R g).toRingHom := by
    rw [relIdeal_def, TwoSidedIdeal.span_le]
    intro r hr
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    change (freeToSmith R g) r = 0
    rcases hr with rfl | rfl | rfl
    · rw [map_sub, map_sub, map_mul, map_mul, h2, h1, h_mul_y_sub_y_mul_h, sub_self]
    · rw [map_add, map_sub, map_mul, map_mul, h2, h0, h_mul_x_sub_x_mul_h, neg_add_cancel]
    · rw [map_sub, map_sub, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, h1, h0, h2,
        y_mul_x_sub_x_mul_y, sub_self]
  intro a b hab
  exact (TwoSidedIdeal.ringCon_le_iff.mp hid) hab

private lemma isSmithTriple_mk_quot :
    IsSmithTriple R g
      ((relIdeal R g).ringCon.mkₐ R (FreeAlgebra.ι R 0))
      ((relIdeal R g).ringCon.mkₐ R (FreeAlgebra.ι R 1))
      ((relIdeal R g).ringCon.mkₐ R (FreeAlgebra.ι R 2)) := by
  let mk : FreeAlgebra R (Fin 3) →ₐ[R] (relIdeal R g).ringCon.Quotient :=
    (relIdeal R g).ringCon.mkₐ R
  let rels : Set (FreeAlgebra R (Fin 3)) :=
    { FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 -
        FreeAlgebra.ι R 1,
      FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 +
        FreeAlgebra.ι R 0,
      FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 -
        Polynomial.aeval (FreeAlgebra.ι R 2) g }
  have hmem : ∀ r ∈ rels, mk r = 0 := fun r hr ↦ by
    have h0 : (relIdeal R g).ringCon r 0 :=
      (TwoSidedIdeal.mem_iff _ r).mp (TwoSidedIdeal.subset_span hr)
    simpa only [mk, RingCon.mkₐ_apply, RingCon.coe_zero] using (RingCon.eq _).mpr h0
  have h1 : mk (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 -
      FreeAlgebra.ι R 1) = 0 := hmem _ (by simp [rels])
  have h2 : mk (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 +
      FreeAlgebra.ι R 0) = 0 := hmem _ (by simp [rels])
  have h3 : mk (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 - FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 -
      Polynomial.aeval (FreeAlgebra.ι R 2) g) = 0 := hmem _ (by simp [rels])
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_sub, map_mul] at h1
    exact sub_eq_zero.mp h1
  · simp only [map_add, map_sub, map_mul] at h2
    exact eq_neg_of_add_eq_zero_left h2
  · dsimp only [mk] at h3
    rw [map_sub, map_sub, map_mul, map_mul, ← Polynomial.aeval_algHom_apply] at h3
    exact sub_eq_zero.mp h3

/-- Canonical `R`-algebra isomorphism from the quotient of `FreeAlgebra R (Fin 3)` by `relIdeal R g`
to `SmithAlgebra R g`, sending `(X₀, X₁, X₂) ↦ (x, y, h)`. -/
def freeAlgebraEquiv : (relIdeal R g).ringCon.Quotient ≃ₐ[R] SmithAlgebra R g :=
  AlgEquiv.ofAlgHom
    (RingCon.liftₐ (relIdeal R g).ringCon (freeToSmith R g) (relIdeal_le_ker R g))
    (liftAlgHom R g
      ((relIdeal R g).ringCon.mkₐ R (FreeAlgebra.ι R 0))
      ((relIdeal R g).ringCon.mkₐ R (FreeAlgebra.ι R 1))
      ((relIdeal R g).ringCon.mkₐ R (FreeAlgebra.ι R 2))
      (isSmithTriple_mk_quot R g))
    (algHom_ext R g
      (by simp [freeToSmith])
      (by simp [freeToSmith])
      (by simp [freeToSmith]))
    (RingCon.Quotient.hom_extₐ <| FreeAlgebra.hom_ext <| funext fun i ↦ by
      fin_cases i <;> simp [freeToSmith])

@[simp, grind =]
theorem freeAlgebraEquiv_mk_zero :
    freeAlgebraEquiv R g
      ((FreeAlgebra.ι R 0 : FreeAlgebra R (Fin 3)) : (relIdeal R g).ringCon.Quotient) =
      x R g := by
  simp [freeAlgebraEquiv, freeToSmith]

@[simp, grind =]
theorem freeAlgebraEquiv_mk_one :
    freeAlgebraEquiv R g
      ((FreeAlgebra.ι R 1 : FreeAlgebra R (Fin 3)) : (relIdeal R g).ringCon.Quotient) =
      y R g := by
  simp [freeAlgebraEquiv, freeToSmith]

@[simp, grind =]
theorem freeAlgebraEquiv_mk_two :
    freeAlgebraEquiv R g
      ((FreeAlgebra.ι R 2 : FreeAlgebra R (Fin 3)) : (relIdeal R g).ringCon.Quotient) =
      h R g := by
  simp [freeAlgebraEquiv, freeToSmith]

@[simp, grind =]
theorem freeAlgebraEquiv_symm_x :
    (freeAlgebraEquiv R g).symm (x R g) =
      ((FreeAlgebra.ι R 0 : FreeAlgebra R (Fin 3)) : (relIdeal R g).ringCon.Quotient) :=
  liftAlgHom_x R g _ _ _ _

@[simp, grind =]
theorem freeAlgebraEquiv_symm_y :
    (freeAlgebraEquiv R g).symm (y R g) =
      ((FreeAlgebra.ι R 1 : FreeAlgebra R (Fin 3)) : (relIdeal R g).ringCon.Quotient) :=
  liftAlgHom_y R g _ _ _ _

@[simp, grind =]
theorem freeAlgebraEquiv_symm_h :
    (freeAlgebraEquiv R g).symm (h R g) =
      ((FreeAlgebra.ι R 2 : FreeAlgebra R (Fin 3)) : (relIdeal R g).ringCon.Quotient) :=
  liftAlgHom_h R g _ _ _ _

end FreePresentation

/-! ### 5. Torus twist automorphisms -/

section TorusTwist

variable (R : Type*) [CommRing R] (g : R[X])

private lemma isSmithTriple_torusTwist (μ : Rˣ) :
    IsSmithTriple R g ((μ : R) • x R g) (((μ⁻¹ : Rˣ) : R) • y R g) (h R g) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h_mul_y_sub_y_mul_h]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h_mul_x_sub_x_mul_h, smul_neg]
  · simp only [smul_mul_smul_comm, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel, Units.val_one,
      one_smul, y_mul_x_sub_x_mul_y]

/-- The torus twist `R`-algebra automorphism `φ_μ` of `SmithAlgebra R g` associated with a unit
`μ : Rˣ`, mapping `x ↦ μ • x`, `y ↦ μ⁻¹ • y`, and `h ↦ h`. -/
def torusTwist (μ : Rˣ) : SmithAlgebra R g ≃ₐ[R] SmithAlgebra R g :=
  AlgEquiv.ofAlgHom
    (liftAlgHom R g ((μ : R) • x R g) (((μ⁻¹ : Rˣ) : R) • y R g) (h R g)
      (isSmithTriple_torusTwist R g μ))
    (liftAlgHom R g (((μ⁻¹ : Rˣ) : R) • x R g) ((μ : R) • y R g) (h R g)
      (by simpa using isSmithTriple_torusTwist R g μ⁻¹))
    (algHom_ext R g (by simp [smul_smul]) (by simp [smul_smul]) (by simp))
    (algHom_ext R g (by simp [smul_smul]) (by simp [smul_smul]) (by simp))

@[simp, grind =]
theorem torusTwist_x (μ : Rˣ) : torusTwist R g μ (x R g) = (μ : R) • x R g :=
  liftAlgHom_x R g _ _ _ _

@[simp, grind =]
theorem torusTwist_y (μ : Rˣ) :
    torusTwist R g μ (y R g) = ((μ⁻¹ : Rˣ) : R) • y R g :=
  liftAlgHom_y R g _ _ _ _

@[simp, grind =]
theorem torusTwist_h (μ : Rˣ) : torusTwist R g μ (h R g) = h R g :=
  liftAlgHom_h R g _ _ _ _

@[simp, grind =]
theorem torusTwist_symm (μ : Rˣ) : (torusTwist R g μ).symm = torusTwist R g μ⁻¹ := by
  have hcmp :
      (torusTwist R g μ).toAlgHom.comp (torusTwist R g μ⁻¹).toAlgHom = AlgHom.id R _ :=
    algHom_ext R g (by simp [smul_smul]) (by simp [smul_smul]) (by simp)
  exact AlgEquiv.ext fun z ↦ (AlgEquiv.symm_apply_eq _).mpr (AlgHom.congr_fun hcmp z).symm

@[simp, grind =]
theorem torusTwist_one : torusTwist R g 1 = 1 :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext R g (by simp) (by simp) (by simp)

@[simp, grind =]
theorem torusTwist_mul (μ ν : Rˣ) :
    torusTwist R g (μ * ν) = torusTwist R g μ * torusTwist R g ν :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext R g
    (by simp [smul_smul, mul_comm]) (by simp [smul_smul, mul_comm]) (by simp)

/-- The torus twist group homomorphism `Rˣ →* (SmithAlgebra R g ≃ₐ[R] SmithAlgebra R g)`. -/
@[expose]
def torusTwistHom : Rˣ →* (SmithAlgebra R g ≃ₐ[R] SmithAlgebra R g) where
  toFun := torusTwist R g
  map_one' := torusTwist_one R g
  map_mul' := torusTwist_mul R g

@[simp]
theorem torusTwistHom_apply (μ : Rˣ) : torusTwistHom R g μ = torusTwist R g μ :=
  rfl

end TorusTwist

/-! ### 6. Backward difference operator and central Casimir elements -/

section DifferenceAndCasimir

/-- The backward difference operator `Δ : R[X] →ₗ[R] R[X]`, sending `u ↦ u(X - 1) - u(X)`. -/
@[expose]
def delta (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun u := u.comp (Polynomial.X - 1) - u
  map_add' u v := by simp only [Polynomial.add_comp]; abel
  map_smul' r u := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.C_comp, mul_sub]

/-- Definitional characterization of `delta`. -/
theorem delta_def (R : Type*) [CommRing R] :
    (delta R : R[X] → R[X]) = fun u ↦ u.comp (Polynomial.X - 1) - u :=
  rfl

@[simp, grind =]
theorem delta_apply {R : Type*} [CommRing R] (u : R[X]) :
    delta R u = u.comp (Polynomial.X - 1) - u :=
  rfl

/-- Characterization of `delta` via polynomial evaluation `Polynomial.aeval`. -/
theorem delta_apply_eq_aeval {R : Type*} [CommRing R] (u : R[X]) :
    delta R u = Polynomial.aeval (Polynomial.X - 1) u - u :=
  rfl

/-- Telescoping sum identity for the backward difference operator `delta`:
`∑_{r=0}^{n-1} Δ(v)(X - r) = v(X - n) - v(X)`. -/
theorem sum_range_delta_comp (R : Type*) [CommRing R] (v : R[X]) (n : ℕ) :
    (∑ r ∈ Finset.range n, (delta R v).comp (Polynomial.X - Polynomial.C (r : R))) =
      v.comp (Polynomial.X - Polynomial.C (n : R)) - v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, delta_apply, Polynomial.sub_comp, Polynomial.comp_assoc]
    have harg : (Polynomial.X - 1 : R[X]).comp (Polynomial.X - Polynomial.C (n : R)) =
        Polynomial.X - Polynomial.C ((n + 1 : ℕ) : R) := by
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, Nat.cast_succ,
        map_add, map_one]
      abel
    rw [harg]
    abel

/-- The Casimir element `z_u = x * y - u(h)` in `SmithAlgebra R g` attached to a polynomial
`u : R[X]`. -/
@[expose]
def casimir (R : Type*) [CommRing R] (g u : R[X]) : SmithAlgebra R g :=
  x R g * y R g - cartanHom R g u

/-- Unfolding lemma for the Casimir element `casimir R g u`. -/
theorem casimir_def (R : Type*) [CommRing R] (g u : R[X]) :
    casimir R g u = x R g * y R g - cartanHom R g u :=
  rfl

private lemma x_mul_cartanHom {R : Type*} [CommRing R] (g p : R[X]) :
    x R g * cartanHom R g p = cartanHom R g (p.comp (Polynomial.X + 1)) * x R g := by
  have hlb : (OreExtension.X : LowerBorel R) * OreExtension.C p =
      OreExtension.C (sigmaX R p) * OreExtension.X := by
    rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  have hC := congrArg (OreExtension.CAlgHom (σ := sigmaY R) (δ := deltaY R g)) hlb
  simp only [map_mul, OreExtension.CAlgHom_eq_C, ← x_def, ← cartanHom_apply_eq_C] at hC
  exact hC

private lemma y_mul_cartanHom {R : Type*} [CommRing R] (g p : R[X]) :
    y R g * cartanHom R g p = cartanHom R g (p.comp (Polynomial.X - 1)) * y R g := by
  rw [y_def, cartanHom_apply_eq_C, OreExtension.X_mul_C, sigmaY_C, deltaY_C, map_zero, add_zero,
    ← Polynomial.comp_eq_aeval, ← cartanHom_apply_eq_C, ← y_def]

/-- When `delta R u = g`, the Casimir element also equals `y * x - u(h - 1)`. -/
theorem casimir_eq_y_mul_x_sub {R : Type*} [CommRing R] {g u : R[X]} (hu : delta R u = g) :
    casimir R g u = y R g * x R g - cartanHom R g (u.comp (Polynomial.X - 1)) := by
  have hsub : cartanHom R g (u.comp (Polynomial.X - 1)) - cartanHom R g u =
      y R g * x R g - x R g * y R g := by
    calc cartanHom R g (u.comp (Polynomial.X - 1)) - cartanHom R g u
        = cartanHom R g (delta R u) := by rw [← map_sub, delta_apply]
      _ = Polynomial.aeval (h R g) g := by rw [hu, cartanHom_def]
      _ = y R g * x R g - x R g * y R g := (y_mul_x_sub_x_mul_y R g).symm
  rw [casimir_def, eq_sub_iff_add_eq]
  rw [eq_sub_iff_add_eq] at hsub
  calc x R g * y R g - cartanHom R g u + cartanHom R g (u.comp (Polynomial.X - 1))
      = x R g * y R g + (cartanHom R g (u.comp (Polynomial.X - 1)) - cartanHom R g u) := by abel
    _ = (cartanHom R g (u.comp (Polynomial.X - 1)) - cartanHom R g u) + x R g * y R g := by
      rw [add_comm]
    _ = y R g * x R g := hsub

/-- When `delta R u = g`, the Casimir element `casimir R g u` commutes with every element of
`SmithAlgebra R g`. -/
theorem commute_casimir {R : Type*} [CommRing R] {g u : R[X]} (hu : delta R u = g)
    (z : SmithAlgebra R g) : Commute (casimir R g u) z := by
  have hx : Commute (casimir R g u) (x R g) := by
    have hshift : x R g * cartanHom R g (u.comp (Polynomial.X - 1)) = cartanHom R g u * x R g := by
      rw [x_mul_cartanHom, Polynomial.comp_assoc]
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right,
        Polynomial.comp_X]
    rw [Commute, SemiconjBy]
    calc casimir R g u * x R g
        = (x R g * y R g - cartanHom R g u) * x R g := by rw [casimir_def]
      _ = x R g * (y R g * x R g) - cartanHom R g u * x R g := by rw [sub_mul, mul_assoc]
      _ = x R g * (y R g * x R g - cartanHom R g (u.comp (Polynomial.X - 1))) := by
        rw [← hshift, mul_sub]
      _ = x R g * casimir R g u := by rw [casimir_eq_y_mul_x_sub hu]
  have hy : Commute (casimir R g u) (y R g) := by
    rw [Commute, SemiconjBy]
    calc casimir R g u * y R g
        = (y R g * x R g - cartanHom R g (u.comp (Polynomial.X - 1))) * y R g := by
          rw [casimir_eq_y_mul_x_sub hu]
      _ = y R g * (x R g * y R g) - cartanHom R g (u.comp (Polynomial.X - 1)) * y R g := by
        rw [sub_mul, mul_assoc]
      _ = y R g * (x R g * y R g - cartanHom R g u) := by rw [← y_mul_cartanHom, mul_sub]
      _ = y R g * casimir R g u := by rw [casimir_def]
  have hh : Commute (casimir R g u) (h R g) := by
    have hxy : h R g * (x R g * y R g) = (x R g * y R g) * h R g := by
      calc h R g * (x R g * y R g) = (h R g * x R g) * y R g := (mul_assoc _ _ _).symm
        _ = (x R g * h R g - x R g) * y R g := by rw [h_mul_x]
        _ = x R g * (h R g * y R g) - x R g * y R g := by rw [sub_mul, mul_assoc]
        _ = x R g * (h R g * y R g - y R g) := by rw [mul_sub]
        _ = x R g * (y R g * h R g) := by rw [y_mul_h]
        _ = (x R g * y R g) * h R g := (mul_assoc _ _ _).symm
    have hcu : h R g * cartanHom R g u = cartanHom R g u * h R g := by
      rw [← cartanHom_X (R := R) (g := g), ← map_mul, mul_comm Polynomial.X u, map_mul]
    rw [Commute, SemiconjBy, casimir_def, sub_mul, mul_sub, hxy, hcu]
  induction z using induction_generators R g with
  | hx => exact hx
  | hy => exact hy
  | hh => exact hh
  | halg r => exact (Algebra.commutes r _).symm
  | hadd _ _ ha hb => exact ha.add_right hb
  | hmul _ _ ha hb => exact ha.mul_right hb

/-- When `delta R u = g`, the Casimir element `casimir R g u` lies in the center of
`SmithAlgebra R g`. -/
theorem casimir_mem_center {R : Type*} [CommRing R] {g u : R[X]} (hu : delta R u = g) :
    casimir R g u ∈ Subalgebra.center R (SmithAlgebra R g) :=
  Subalgebra.mem_center_iff.mpr fun z ↦ (commute_casimir hu z).symm.eq

/-- Every torus twist automorphism fixes the Casimir element `casimir R g u`. -/
theorem torusTwist_casimir (R : Type*) [CommRing R] (g u : R[X]) (μ : Rˣ) :
    torusTwist R g μ (casimir R g u) = casimir R g u := by
  rw [casimir_def, map_sub, map_mul, torusTwist_x, torusTwist_y, smul_mul_smul_comm,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, cartanHom_def,
    ← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, torusTwist_h]

end DifferenceAndCasimir

end SmithAlgebra

end PaperLib.Algebra
