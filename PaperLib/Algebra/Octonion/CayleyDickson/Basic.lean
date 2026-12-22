module

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.NonAssociative.Division
public import PaperLib.Algebra.NonAssociative.Structurable.CompositionTensor
public import PaperLib.Algebra.Octonion.CayleyDickson
public import PaperLib.Algebra.Star.VeryProper
public import Mathlib.Algebra.QuadraticAlgebra.Basic

import TauCeti.Algebra.Ring.Associator
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Scalar Involutions and Parameterized Cayley–Dickson Doubling

Over a commutative ring `R`, a unital nonassociative `R`-algebra `A` equipped with a `StarRing`
involution `star` carries a *scalar involution*
(`PaperLib.StructurableAlgebra.IsScalarInvolution R A`) if `star` is `R`-linear and every element
`x : A` has scalar trace `x + star x ∈ R • 1` and scalar norm `x * star x ∈ R • 1`.

This module develops the general theory of scalar involutions and the parameterized Cayley–Dickson
doubling construction `(A, γ)` for an arbitrary scalar `γ : R`:

1. **Scalar involutions (`PaperLib.StructurableAlgebra.IsScalarInvolution`)**:
   - Conjugate-commutativity `star x * x = x * star x`, the quadratic rank-two equation
     `x * x - t • x + n • 1 = 0`, unconditional power-associativity `IsPowerAssociative A` (proved
     by showing all `rightMulPow x k` lie in the commutative, associative subalgebra
     `Submodule.span R {1, x}`), equivalence of `IsConicAlternative R A` with
     `IsAlternative A ∧ IsScalarInvolution R A`, and explicit two-sided inverses
     `Ring.inverse n • star x` whenever `x * star x = n • 1` with `IsUnit n`.
   - Canonical instances for base rings with trivial involution, `QuadraticAlgebra R a b`,
     `ℍ[R,c₁,c₂,c₃]`, `TauCeti.CayleyDickson ℍ[R]`, `TauCeti.Octonion R`, and
     `TrivialStarWrapper R`, alongside negative witnesses on `Matrix (Fin 2) (Fin 2) ℚ` and
     `ℚ × ℚ`.
2. **Complementary API for `TrivialStarWrapper`**:
   - Cast/algebra simp lemmas, `Nontrivial` / `Subsingleton` characterizations, `Field` structure,
     bundled isomorphisms `ringEquivBase` and `equivBase`, and `IsScalarInvolution`.
3. **Parameterized Cayley–Dickson doubling (`PaperLib.CayleyDickson.Double R A γ`)**:
   - Multiplication `⟨a, b⟩ * ⟨c, d⟩ = ⟨a * c + γ • (star d * b), d * a + b * star c⟩` and
     involution `star ⟨a, b⟩ = ⟨star a, -b⟩` with `NonAssocRing`, `StarRing`, `IsLinearStar`,
     `SMulCommClass`, `IsScalarTower`, `linearEquivProd`, `finrank_eq`, `inl`, `inr`,
     `doublingUnit` (`doublingUnit * doublingUnit = γ • 1`), relative `γ`-norm `cdNorm`
     (multiplicative when `A` is commutative) and `cdTrace`, and the star/scalar-preserving
     isomorphism `Double.equivCayleyDickson : Double R A (-1) ≃+* TauCeti.CayleyDickson A`.
   - Inheritance of `IsScalarInvolution`, Schafer's characteristic-free preservation of flexibility
     (`PaperLib.CayleyDickson.IsFlexible.instDouble`, requiring only `[IsFlexible A]` and
     `[IsScalarInvolution R A]` with no invertibility of `2`),
     `PaperLib.CayleyDickson.IsPowerAssociative.instDouble`, exact commutativity and
     associativity criteria, and concrete witnesses over `ℚ`.

## Main declarations

- `PaperLib.StructurableAlgebra.IsScalarInvolution`,
  `PaperLib.StructurableAlgebra.isScalarInvolution_iff`,
  `PaperLib.StructurableAlgebra.IsScalarInvolution.star_mul_self_eq_mul_star`,
  `PaperLib.StructurableAlgebra.IsScalarInvolution.exists_sq_sub_smul_add_smul_eq_zero`,
  `PaperLib.StructurableAlgebra.IsScalarInvolution.rightMulPow_mem_span`,
  `PaperLib.StructurableAlgebra.isPowerAssociative_of_isScalarInvolution`,
  `PaperLib.StructurableAlgebra.isConicAlternative_iff_isAlternative_and_isScalarInvolution`,
  `PaperLib.StructurableAlgebra.isTwoSidedInverse_of_mul_star_eq_smul_one`
- `PaperLib.StructurableAlgebra.instIsScalarInvolutionSelf`,
  `PaperLib.StructurableAlgebra.instIsScalarInvolutionQuadraticAlgebra`,
  `PaperLib.StructurableAlgebra.instIsScalarInvolutionQuaternionAlgebra`,
  `PaperLib.StructurableAlgebra.instIsScalarInvolutionCayleyDicksonQuaternion`,
  `PaperLib.StructurableAlgebra.instIsScalarInvolutionOctonion`,
  `PaperLib.StructurableAlgebra.not_isScalarInvolution_matrixRat2`,
  `PaperLib.StructurableAlgebra.not_isScalarInvolution_prod_rat`
- `PaperLib.TrivialStarWrapper.instField`, `PaperLib.TrivialStarWrapper.ringEquivBase`,
  `PaperLib.TrivialStarWrapper.equivBase`, `PaperLib.TrivialStarWrapper.instIsScalarInvolution`
- `PaperLib.CayleyDickson.Double`, `PaperLib.CayleyDickson.Double.linearEquivProd`,
  `PaperLib.CayleyDickson.Double.finrank_eq`, `PaperLib.CayleyDickson.Double.inl`,
  `PaperLib.CayleyDickson.Double.inr`, `PaperLib.CayleyDickson.Double.doublingUnit`,
  `PaperLib.CayleyDickson.Double.equivCayleyDickson`, `PaperLib.CayleyDickson.Double.cdNorm`,
  `PaperLib.CayleyDickson.Double.cdTrace`, `PaperLib.CayleyDickson.Double.cdNorm_mul`
- `PaperLib.StructurableAlgebra.IsScalarInvolution.instDouble`,
  `PaperLib.CayleyDickson.IsFlexible.instDouble`,
  `PaperLib.CayleyDickson.IsPowerAssociative.instDouble`,
  `PaperLib.CayleyDickson.Double.forall_mul_comm_iff`,
  `PaperLib.CayleyDickson.Double.forall_mul_assoc_iff`

## References

- R. D. Schafer, *On the algebras formed by the Cayley--Dickson process*, Amer. J. Math. **76**
  (1954), 435--446. DOI: `10.2307/2372583`.
- K. McCrimmon, *Nonassociative algebras with scalar involution*, Pacific J. Math. **116**
  (1985), 85--109. DOI: `10.2140/pjm.1985.116.85`.
- R. Kunze and S. Scheinberg, *Alternative algebras having scalar involutions*, Pacific J. Math.
  **124** (1986), 159--172. DOI: `10.2140/pjm.1986.124.159`.
- B. N. Allison and J. R. Faulkner, *A Cayley--Dickson process for a class of structurable
  algebras*, Trans. Amer. Math. Soc. **283** (1984), 185--210.
  DOI: `10.1090/s0002-9947-1984-0735416-2`.
- T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer Monographs in Mathematics, Springer, 2000. DOI: `10.1007/978-3-662-12622-6`.
* Cristina Flaut, Diana Savin, *Some remarks regarding l elements defined in algebras obtained
  by the Cayley-Dickson process*, arXiv:1807.05601 (2018) (source licensed under CC BY 4.0).
-/

namespace PaperLib

public section

open scoped Quaternion

/-! ### 1. Scalar involutions and fundamental algebraic laws -/

namespace StructurableAlgebra

open _root_.StructurableAlgebra (IsConicAlternative not_isConicAlternative_matrixRat2)

/-- A unital nonassociative `R`-algebra `A` with `StarRing` involution `star` satisfies
`IsScalarInvolution R A` if `star` is `R`-linear and every element `x : A` has scalar trace
`x + star x ∈ R • 1` and scalar norm `x * star x ∈ R • 1`. -/
class IsScalarInvolution (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop extends
    IsLinearStar R A where
  /-- Every element has scalar trace `x + star x = t • 1`. -/
  exists_trace (x : A) : ∃ t : R, x + star x = t • (1 : A)
  /-- Every element has scalar norm `x * star x = n • 1`. -/
  exists_norm (x : A) : ∃ n : R, x * star x = n • (1 : A)

/-- Characterization of `IsScalarInvolution R A` by `R`-linearity of `star` together with scalar
trace and scalar norm existence. -/
theorem isScalarInvolution_iff (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsScalarInvolution R A ↔
      IsLinearStar R A ∧ (∀ x : A, ∃ t : R, x + star x = t • (1 : A)) ∧
        (∀ x : A, ∃ n : R, x * star x = n • (1 : A)) :=
  ⟨fun h ↦ ⟨h.toIsLinearStar, h.exists_trace, h.exists_norm⟩,
   fun ⟨hlin, htr, hnm⟩ ↦ { hlin with exists_trace := htr, exists_norm := hnm }⟩

namespace IsScalarInvolution

section SpanMem

variable (R : Type*) {A : Type*} [CommRing R] [NonAssocRing A] [Module R A]

private lemma mem_span_one_self_iff {x u : A} :
    u ∈ Submodule.span R {(1 : A), x} ↔ ∃ a b : R, u = a • (1 : A) + b • x := by
  refine ⟨fun hu ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hu
    · rintro y (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by module⟩
    · rintro r _ _ ⟨a, b, rfl⟩
      exact ⟨r * a, r * b, by module⟩
  · rw [hab]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end SpanMem

section SpanAux

variable (R : Type*) {A : Type*} [CommRing R] [NonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma linearComb_mul_linearComb {x : A} {t n : R} (hsq : x * x = t • x - n • (1 : A))
    (a₁ b₁ a₂ b₂ : R) :
    (a₁ • (1 : A) + b₁ • x) * (a₂ • (1 : A) + b₂ • x) =
      (a₁ * a₂ - b₁ * b₂ * n) • (1 : A) + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * t) • x := by
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hsq, smul_sub]
  module

end SpanAux

section Laws

variable (R : Type*) {A : Type*} [CommRing R] [NonAssocRing A] [StarRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarInvolution R A]

include R in
/-- In any algebra with scalar involution, every element commutes with its conjugate:
`star x * x = x * star x`. -/
theorem star_mul_self_eq_mul_star (x : A) : star x * x = x * star x := by
  obtain ⟨t, ht⟩ := IsScalarInvolution.exists_trace (R := R) x
  have hbar : star x = t • (1 : A) - x := eq_sub_of_add_eq' ht
  calc
    star x * x = (t • (1 : A) - x) * x := by rw [hbar]
    _ = t • x - x * x := by rw [sub_mul, smul_mul_assoc, one_mul]
    _ = x * (t • (1 : A) - x) := by rw [mul_sub, mul_smul_comm, mul_one]
    _ = x * star x := by rw [← hbar]

/-- **Rank-two quadratic equation**: in any algebra with scalar involution, every `x : A`
satisfies `x * x - t • x + n • 1 = 0` where `x + star x = t • 1` and `x * star x = n • 1`. -/
theorem exists_sq_sub_smul_add_smul_eq_zero (x : A) :
    ∃ t n : R, x + star x = t • (1 : A) ∧ x * star x = n • (1 : A) ∧
      x * x - t • x + n • (1 : A) = 0 := by
  obtain ⟨t, ht⟩ := IsScalarInvolution.exists_trace (R := R) x
  obtain ⟨n, hn⟩ := IsScalarInvolution.exists_norm (R := R) x
  refine ⟨t, n, ht, hn, ?_⟩
  have hbar : star x = t • (1 : A) - x := eq_sub_of_add_eq' ht
  have hmul : x * star x = t • x - x * x := by rw [hbar, mul_sub, mul_smul_comm, mul_one]
  rw [hn] at hmul
  rw [hmul]
  abel

private lemma exists_sq_eq_smul_sub_smul (x : A) :
    ∃ t n : R, x * x = t • x - n • (1 : A) := by
  obtain ⟨t, n, _, _, hsq⟩ := exists_sq_sub_smul_add_smul_eq_zero R x
  exact ⟨t, n, eq_sub_of_add_eq' (sub_eq_zero.mp (by rw [← hsq]; abel))⟩

private lemma span_one_self_mul_mem {x u v : A} (hu : u ∈ Submodule.span R {(1 : A), x})
    (hv : v ∈ Submodule.span R {(1 : A), x}) :
    u * v ∈ Submodule.span R {(1 : A), x} := by
  obtain ⟨t, n, hxsq⟩ := exists_sq_eq_smul_sub_smul R x
  obtain ⟨a₁, b₁, rfl⟩ := (mem_span_one_self_iff R).mp hu
  obtain ⟨a₂, b₂, rfl⟩ := (mem_span_one_self_iff R).mp hv
  rw [linearComb_mul_linearComb R hxsq]
  exact (mem_span_one_self_iff R).mpr ⟨_, _, rfl⟩

private lemma span_one_self_mul_comm {x u v : A} (hu : u ∈ Submodule.span R {(1 : A), x})
    (hv : v ∈ Submodule.span R {(1 : A), x}) : u * v = v * u := by
  obtain ⟨t, n, hxsq⟩ := exists_sq_eq_smul_sub_smul R x
  obtain ⟨a₁, b₁, rfl⟩ := (mem_span_one_self_iff R).mp hu
  obtain ⟨a₂, b₂, rfl⟩ := (mem_span_one_self_iff R).mp hv
  rw [linearComb_mul_linearComb R hxsq, linearComb_mul_linearComb R hxsq]
  congr 1 <;> congr 1 <;> ring

private lemma span_one_self_mul_assoc {x u v w : A} (hu : u ∈ Submodule.span R {(1 : A), x})
    (hv : v ∈ Submodule.span R {(1 : A), x}) (hw : w ∈ Submodule.span R {(1 : A), x}) :
    u * v * w = u * (v * w) := by
  obtain ⟨t, n, hxsq⟩ := exists_sq_eq_smul_sub_smul R x
  obtain ⟨a₁, b₁, rfl⟩ := (mem_span_one_self_iff R).mp hu
  obtain ⟨a₂, b₂, rfl⟩ := (mem_span_one_self_iff R).mp hv
  obtain ⟨a₃, b₃, rfl⟩ := (mem_span_one_self_iff R).mp hw
  rw [linearComb_mul_linearComb R hxsq a₁ b₁ a₂ b₂,
    linearComb_mul_linearComb R hxsq a₂ b₂ a₃ b₃,
    linearComb_mul_linearComb R hxsq _ _ a₃ b₃,
    linearComb_mul_linearComb R hxsq a₁ b₁ _ _]
  congr 1 <;> congr 1 <;> ring

/-- Every positive right-nested power `rightMulPow x k` lies in `Submodule.span R {1, x}`. -/
theorem rightMulPow_mem_span (x : A) (k : ℕ) :
    rightMulPow x k ∈ Submodule.span R {(1 : A), x} := by
  induction k with
  | zero =>
    rw [rightMulPow_zero]
    exact Submodule.subset_span (by simp)
  | succ k ih =>
    rw [rightMulPow_succ]
    exact span_one_self_mul_mem R (Submodule.subset_span (by simp)) ih

/-- Any two elements in `Submodule.span R {1, x}` commute. -/
theorem mul_comm_of_mem_span {x u v : A} (hu : u ∈ Submodule.span R {(1 : A), x})
    (hv : v ∈ Submodule.span R {(1 : A), x}) : u * v = v * u :=
  span_one_self_mul_comm R hu hv

end Laws

end IsScalarInvolution

/-- Every unital nonassociative `R`-algebra with a scalar involution is power-associative, because
every positive power of `x` lies in the commutative, associative `R`-subalgebra spanned by
`1` and `x`. -/
theorem isPowerAssociative_of_isScalarInvolution (R A : Type*) [CommRing R] [NonAssocRing A]
    [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsScalarInvolution R A] : IsPowerAssociative A where
  rightMulPow_mul x a b := by
    induction a with
    | zero => rw [rightMulPow_zero, zero_add, ← rightMulPow_succ]
    | succ a ih =>
      have hx : x ∈ Submodule.span R {(1 : A), x} := Submodule.subset_span (by simp)
      have ha : rightMulPow x a ∈ Submodule.span R {(1 : A), x} :=
        IsScalarInvolution.rightMulPow_mem_span R x a
      have hb : rightMulPow x b ∈ Submodule.span R {(1 : A), x} :=
        IsScalarInvolution.rightMulPow_mem_span R x b
      have hassoc : x * rightMulPow x a * rightMulPow x b =
          x * (rightMulPow x a * rightMulPow x b) :=
        IsScalarInvolution.span_one_self_mul_assoc R hx ha hb
      have heq : a + 1 + b + 1 = a + b + 1 + 1 := by omega
      rw [rightMulPow_succ, hassoc, ih, ← rightMulPow_succ, heq]

/-- A unital nonassociative `R`-algebra with `R`-linear involution is conic alternative if and only
if it is alternative and carries a scalar involution. -/
theorem isConicAlternative_iff_isAlternative_and_isScalarInvolution
    (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [IsLinearStar R A] :
    IsConicAlternative R A ↔ IsAlternative A ∧ IsScalarInvolution R A :=
  ⟨fun h ↦ ⟨h.isAlternative, { exists_trace := h.exists_trace, exists_norm := h.exists_norm }⟩,
   fun ⟨halt, hsc⟩ ↦ ⟨halt, hsc.exists_trace, hsc.exists_norm⟩⟩

/-- In any algebra with scalar involution, if `x * star x = n • 1` with `IsUnit n`, then
`Ring.inverse n • star x` is a two-sided inverse of `x`. -/
theorem isTwoSidedInverse_of_mul_star_eq_smul_one {R A : Type*} [CommRing R] [NonAssocRing A]
    [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsScalarInvolution R A] {x : A} {n : R} (hx : x * star x = n • (1 : A)) (hn : IsUnit n) :
    NonAssocRing.IsTwoSidedInverse x (Ring.inverse n • star x) := by
  rw [NonAssocRing.isTwoSidedInverse_iff]
  refine ⟨?_, ?_⟩
  · rw [smul_mul_assoc, IsScalarInvolution.star_mul_self_eq_mul_star R x, hx, smul_smul,
      Ring.inverse_mul_cancel n hn, one_smul]
  · rw [mul_smul_comm, hx, smul_smul, Ring.inverse_mul_cancel n hn, one_smul]

section ScalarInvolutionInstances

/-- Every commutative ring `R` equipped with the trivial `StarRing` involution carries a scalar
involution over itself. -/
instance instIsScalarInvolutionSelf (R : Type*) [CommRing R] [StarRing R] [TrivialStar R] :
    IsScalarInvolution R R where
  exists_trace x := ⟨2 * x, by simp [two_mul]⟩
  exists_norm x := ⟨x * x, by simp⟩

/-- Every Bourbaki quadratic algebra `QuadraticAlgebra R a b` carries a scalar involution over
`R`. -/
instance instIsScalarInvolutionQuadraticAlgebra {R : Type*} [CommRing R] (a b : R) :
    IsScalarInvolution R (QuadraticAlgebra R a b) where
  star_smul r z := map_smul (QuadraticAlgebra.starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _) r z
  exists_trace z := ⟨QuadraticAlgebra.trace z, by
    rw [← Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.algebraMap_trace_eq_add_star]⟩
  exists_norm z := ⟨QuadraticAlgebra.norm z, by
    rw [← Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.algebraMap_norm_eq_mul_star]⟩

/-- Every generalized quaternion algebra `ℍ[R,c₁,c₂,c₃]` carries a scalar involution over `R`. -/
instance instIsScalarInvolutionQuaternionAlgebra {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} :
    IsScalarInvolution R ℍ[R,c₁,c₂,c₃] where
  exists_trace x := ⟨2 * x.re + c₂ * x.imI, by
    rw [QuaternionAlgebra.self_add_star', ← QuaternionAlgebra.coe_algebraMap,
      Algebra.algebraMap_eq_smul_one]⟩
  exists_norm x := ⟨(x * star x).re, by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact QuaternionAlgebra.mul_star_eq_coe x⟩

/-- The Cayley–Dickson octonion double `TauCeti.CayleyDickson ℍ[R]` carries a scalar involution
over `R`. -/
instance instIsScalarInvolutionCayleyDicksonQuaternion (R : Type*) [CommRing R] :
    IsScalarInvolution R (TauCeti.CayleyDickson ℍ[R]) where
  exists_trace x := ⟨TauCeti.CayleyDickson.trace x, TauCeti.CayleyDickson.self_add_star x⟩
  exists_norm x := ⟨TauCeti.CayleyDickson.normSq x, TauCeti.CayleyDickson.self_mul_star x⟩

/-- Zorn's split octonion algebra `TauCeti.Octonion R` carries a scalar involution over `R`. -/
instance instIsScalarInvolutionOctonion (R : Type*) [CommRing R] :
    IsScalarInvolution R (TauCeti.Octonion R) where
  exists_trace x := ⟨TauCeti.Octonion.trace x, TauCeti.Octonion.self_add_star x⟩
  exists_norm x := ⟨TauCeti.Octonion.norm x, TauCeti.Octonion.self_mul_star x⟩

/-- Negative witness: `Matrix (Fin 2) (Fin 2) ℚ` with transpose involution does not carry a scalar
involution over `ℚ`. -/
theorem not_isScalarInvolution_matrixRat2 :
    ¬ IsScalarInvolution ℚ (Matrix (Fin 2) (Fin 2) ℚ) := fun h ↦
  not_isConicAlternative_matrixRat2
    ((isConicAlternative_iff_isAlternative_and_isScalarInvolution ℚ _).mpr ⟨inferInstance, h⟩)

/-- Negative witness: `ℚ × ℚ` with coordinatewise trivial involution does not carry a scalar
involution over `ℚ` (since `(1, 0) + star (1, 0) = (2, 0)` is not a scalar multiple of `(1, 1)`).
-/
theorem not_isScalarInvolution_prod_rat : ¬ IsScalarInvolution ℚ (ℚ × ℚ) := by
  intro h
  obtain ⟨t, ht⟩ := h.exists_trace ((1, 0) : ℚ × ℚ)
  have h1 := congrArg Prod.fst ht
  have h2 := congrArg Prod.snd ht
  norm_num at h1 h2
  linarith

end ScalarInvolutionInstances

end StructurableAlgebra

/-! ### 2. Complementary API and instances for `TrivialStarWrapper` -/

namespace TrivialStarWrapper

open PaperLib.TrivialStarWrapper (val mk ext)

section CastsAndOrder

variable {α : Type*}

/-- Natural-number casts on `TrivialStarWrapper α` agree coordinatewise with `α`. -/
@[simp, grind =] theorem val_natCast [CommRing α] (n : ℕ) :
    (n : PaperLib.TrivialStarWrapper α).val = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Natural-number literals on `TrivialStarWrapper α` agree coordinatewise with `α`. -/
@[simp] theorem val_ofNat [CommRing α] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : PaperLib.TrivialStarWrapper α).val = ofNat(n) :=
  val_natCast n

/-- Integer casts on `TrivialStarWrapper α` agree coordinatewise with `α`. -/
@[simp, grind =] theorem val_intCast [CommRing α] (z : ℤ) :
    (z : PaperLib.TrivialStarWrapper α).val = z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [Int.cast_negSucc]

/-- Algebra maps into `TrivialStarWrapper α` agree coordinatewise with `α`. -/
@[simp, grind =] theorem val_algebraMap {R : Type*} [CommSemiring R] [CommRing α] [Algebra R α]
    (r : R) : (algebraMap R (PaperLib.TrivialStarWrapper α) r).val = algebraMap R α r := rfl

/-- `TrivialStarWrapper α` is nontrivial whenever `α` is nontrivial. -/
instance instNontrivial [Nontrivial α] : Nontrivial (PaperLib.TrivialStarWrapper α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨⟨mk a, mk b, fun h ↦ hab (congrArg val h)⟩⟩

/-- `TrivialStarWrapper α` is nontrivial if and only if `α` is nontrivial. -/
@[grind =] theorem nontrivial_iff : Nontrivial (PaperLib.TrivialStarWrapper α) ↔ Nontrivial α :=
  ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ ⟨⟨x.val, y.val, fun h ↦ hxy (PaperLib.TrivialStarWrapper.ext h)⟩⟩,
   fun _ ↦ inferInstance⟩

/-- `TrivialStarWrapper α` is a subsingleton whenever `α` is a subsingleton. -/
instance instSubsingleton [Subsingleton α] : Subsingleton (PaperLib.TrivialStarWrapper α) :=
  ⟨fun _ _ ↦ PaperLib.TrivialStarWrapper.ext (Subsingleton.elim _ _)⟩

/-- `TrivialStarWrapper α` is a subsingleton if and only if `α` is a subsingleton. -/
@[grind =] theorem subsingleton_iff :
    Subsingleton (PaperLib.TrivialStarWrapper α) ↔ Subsingleton α :=
  ⟨fun _ ↦ ⟨fun a b ↦ congrArg val (Subsingleton.elim (mk a) (mk b))⟩,
   fun _ ↦ inferInstance⟩

end CastsAndOrder

section FieldStructure

/-- Multiplicative inverse on `TrivialStarWrapper α`. -/
instance instInv {α : Type*} [Inv α] : Inv (PaperLib.TrivialStarWrapper α) :=
  ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Division on `TrivialStarWrapper α`. -/
instance instDiv {α : Type*} [Div α] : Div (PaperLib.TrivialStarWrapper α) :=
  ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

/-- Integer powers on `TrivialStarWrapper α`. -/
instance instZPow {α : Type*} [Pow α ℤ] : Pow (PaperLib.TrivialStarWrapper α) ℤ :=
  ⟨fun x z ↦ ⟨x.val ^ z⟩⟩

/-- Nonnegative rational casts on `TrivialStarWrapper α`. -/
instance instNNRatCast {α : Type*} [NNRatCast α] :
    NNRatCast (PaperLib.TrivialStarWrapper α) :=
  ⟨fun q ↦ ⟨q⟩⟩

/-- Rational casts on `TrivialStarWrapper α`. -/
instance instRatCast {α : Type*} [RatCast α] : RatCast (PaperLib.TrivialStarWrapper α) :=
  ⟨fun q ↦ ⟨q⟩⟩

/-- Underlying coordinate of `x⁻¹` in `TrivialStarWrapper α`. -/
@[simp, grind =] theorem val_inv {α : Type*} [Inv α] (x : PaperLib.TrivialStarWrapper α) :
    x⁻¹.val = x.val⁻¹ := rfl

/-- Underlying coordinate of `x / y` in `TrivialStarWrapper α`. -/
@[simp, grind =] theorem val_div {α : Type*} [Div α] (x y : PaperLib.TrivialStarWrapper α) :
    (x / y).val = x.val / y.val := rfl

/-- Underlying coordinate of `x ^ z` in `TrivialStarWrapper α`. -/
@[simp, grind =] theorem val_zpow {α : Type*} [Pow α ℤ] (x : PaperLib.TrivialStarWrapper α)
    (z : ℤ) : (x ^ z).val = x.val ^ z := rfl

/-- Underlying coordinate of `(q : TrivialStarWrapper α)` for `q : ℚ≥0`. -/
@[simp, grind =] theorem val_nnratCast {α : Type*} [NNRatCast α] (q : ℚ≥0) :
    (q : PaperLib.TrivialStarWrapper α).val = q := rfl

/-- Underlying coordinate of `(q : TrivialStarWrapper α)` for `q : ℚ`. -/
@[simp, grind =] theorem val_ratCast {α : Type*} [RatCast α] (q : ℚ) :
    (q : PaperLib.TrivialStarWrapper α).val = q := rfl

/-- Field structure on `TrivialStarWrapper K` whenever `K` is a field, sharing `instCommRing`
and `instSMul` with zero instance diamonds. -/
instance instField {K : Type*} [Field K] : Field (PaperLib.TrivialStarWrapper K) where
  __ := (inferInstance : CommRing (PaperLib.TrivialStarWrapper K))
  __ := (inferInstance : Nontrivial (PaperLib.TrivialStarWrapper K))
  inv := Inv.inv
  div := Div.div
  zpow := fun z x ↦ x ^ z
  div_eq_mul_inv x y := PaperLib.TrivialStarWrapper.ext (div_eq_mul_inv x.val y.val)
  zpow_zero' x := PaperLib.TrivialStarWrapper.ext (zpow_zero x.val)
  zpow_succ' n x := PaperLib.TrivialStarWrapper.ext (DivInvMonoid.zpow_succ' n x.val)
  zpow_neg' n x := PaperLib.TrivialStarWrapper.ext (DivInvMonoid.zpow_neg' n x.val)
  mul_inv_cancel x hx :=
    PaperLib.TrivialStarWrapper.ext
      (mul_inv_cancel₀ (fun h ↦ hx (PaperLib.TrivialStarWrapper.ext h)))
  inv_zero := PaperLib.TrivialStarWrapper.ext inv_zero
  nnratCast := NNRat.cast
  nnratCast_def q := by ext; simp [NNRat.cast_def]
  nnqsmul := (· • ·)
  nnqsmul_def q x := PaperLib.TrivialStarWrapper.ext (NNRat.smul_def q x.val)
  ratCast := Rat.cast
  ratCast_def q := by ext; simp [Rat.cast_def]
  qsmul := (· • ·)
  qsmul_def q x := PaperLib.TrivialStarWrapper.ext (Rat.smul_def q x.val)

end FieldStructure

section EquivsAndScalarInvolution

variable (R : Type*) [CommRing R]

/-- Ring isomorphism between `TrivialStarWrapper R` and the underlying commutative ring `R`. -/
@[expose] def ringEquivBase : PaperLib.TrivialStarWrapper R ≃+* R where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `TrivialStarWrapper.ringEquivBase`. -/
theorem ringEquivBase_def :
    (ringEquivBase R : PaperLib.TrivialStarWrapper R → R) = val := rfl

/-- Forward evaluation of `TrivialStarWrapper.ringEquivBase`. -/
@[simp, grind =] theorem ringEquivBase_apply (x : PaperLib.TrivialStarWrapper R) :
    ringEquivBase R x = x.val := rfl

/-- Inverse evaluation of `TrivialStarWrapper.ringEquivBase`. -/
@[simp, grind =] theorem ringEquivBase_symm_apply (r : R) :
    (ringEquivBase R).symm r = mk r := rfl

/-- `R`-algebra isomorphism between `TrivialStarWrapper R` and `R`. -/
@[expose] def equivBase : PaperLib.TrivialStarWrapper R ≃ₐ[R] R where
  __ := ringEquivBase R
  map_smul' _ _ := rfl

/-- Definitional agreement of `TrivialStarWrapper.equivBase` with `ringEquivBase`. -/
theorem equivBase_def :
    (equivBase R : PaperLib.TrivialStarWrapper R ≃ₐ[R] R).toRingEquiv = ringEquivBase R := rfl

/-- Forward evaluation of `TrivialStarWrapper.equivBase`. -/
@[simp, grind =] theorem equivBase_apply (x : PaperLib.TrivialStarWrapper R) :
    equivBase R x = x.val := rfl

/-- Inverse evaluation of `TrivialStarWrapper.equivBase`. -/
@[simp, grind =] theorem equivBase_symm_apply (r : R) :
    (equivBase R).symm r = mk r := rfl

/-- `TrivialStarWrapper R` carries a canonical scalar involution over `R`. -/
instance instIsScalarInvolution :
    StructurableAlgebra.IsScalarInvolution R (PaperLib.TrivialStarWrapper R) where
  star_smul r x := by simp
  exists_trace x := ⟨2 * x.val, by ext; simp [Algebra.smul_def, two_mul]⟩
  exists_norm x := ⟨x.val * x.val, by ext; simp [Algebra.smul_def]⟩

end EquivsAndScalarInvolution

end TrivialStarWrapper

/-! ### 3. Parameterized Cayley–Dickson doubling `PaperLib.CayleyDickson.Double` -/

namespace CayleyDickson

/-- The **parameterized Cayley–Dickson double** `Double R A γ` of a ring with involution `A`
with doubling scalar `γ : R`, carrying ordered pairs `⟨fst, snd⟩` multiplied by
`⟨a, b⟩ * ⟨c, d⟩ = ⟨a * c + γ • (star d * b), d * a + b * star c⟩` and involution
`star ⟨a, b⟩ = ⟨star a, -b⟩`. -/
@[ext]
structure Double (R A : Type*) (γ : R) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `A`. -/
  snd : A

namespace Double

section AdditiveAndModule

variable {S T R A : Type*} {γ : R}

/-- Coordinatewise zero element on `Double R A γ`. -/
instance [Zero A] : Zero (Double R A γ) := ⟨⟨0, 0⟩⟩

@[simp, grind =] theorem zero_fst [Zero A] : (0 : Double R A γ).fst = 0 := rfl
@[simp, grind =] theorem zero_snd [Zero A] : (0 : Double R A γ).snd = 0 := rfl

/-- Default inhabitant `0` on `Double R A γ`. -/
instance [Zero A] : Inhabited (Double R A γ) := ⟨0⟩

/-- Multiplicative identity `⟨1, 0⟩` on `Double R A γ`. -/
instance [Zero A] [One A] : One (Double R A γ) := ⟨⟨1, 0⟩⟩

@[simp, grind =] theorem one_fst [Zero A] [One A] : (1 : Double R A γ).fst = 1 := rfl
@[simp, grind =] theorem one_snd [Zero A] [One A] : (1 : Double R A γ).snd = 0 := rfl

/-- Coordinatewise addition on `Double R A γ`. -/
instance [Add A] : Add (Double R A γ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

@[simp, grind =] theorem add_fst [Add A] (x y : Double R A γ) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem add_snd [Add A] (x y : Double R A γ) :
    (x + y).snd = x.snd + y.snd := rfl

/-- Coordinatewise additive identity laws on `Double R A γ`. -/
instance [AddZeroClass A] : AddZeroClass (Double R A γ) where
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp

/-- Coordinatewise negation on `Double R A γ`. -/
instance [Neg A] : Neg (Double R A γ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

@[simp, grind =] theorem neg_fst [Neg A] (x : Double R A γ) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem neg_snd [Neg A] (x : Double R A γ) : (-x).snd = -x.snd := rfl

/-- Coordinatewise subtraction on `Double R A γ`. -/
instance [Sub A] : Sub (Double R A γ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp, grind =] theorem sub_fst [Sub A] (x y : Double R A γ) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem sub_snd [Sub A] (x y : Double R A γ) :
    (x - y).snd = x.snd - y.snd := rfl

/-- Coordinatewise scalar action on `Double R A γ`. -/
instance [SMul S A] : SMul S (Double R A γ) := ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩

@[simp, grind =] theorem smul_fst [SMul S A] (s : S) (x : Double R A γ) :
    (s • x).fst = s • x.fst := rfl
@[simp, grind =] theorem smul_snd [SMul S A] (s : S) (x : Double R A γ) :
    (s • x).snd = s • x.snd := rfl

/-- Commuting scalar actions on `A` commute on `Double R A γ`. -/
instance [SMul S A] [SMul T A] [SMulCommClass S T A] :
    SMulCommClass S T (Double R A γ) where
  smul_comm s t x := Double.ext (smul_comm s t x.fst) (smul_comm s t x.snd)

/-- Scalar towers on `A` lift coordinatewise to `Double R A γ`. -/
instance [SMul S T] [SMul S A] [SMul T A] [IsScalarTower S T A] :
    IsScalarTower S T (Double R A γ) where
  smul_assoc s t x := Double.ext (smul_assoc s t x.fst) (smul_assoc s t x.snd)

/-- Coordinatewise `AddCommMonoid` structure on `Double R A γ`. -/
instance [AddCommMonoid A] : AddCommMonoid (Double R A γ) :=
  Function.Injective.addCommMonoid (fun x : Double R A γ ↦ (x.fst, x.snd))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `AddCommGroup` structure on `Double R A γ`. -/
instance [AddCommGroup A] : AddCommGroup (Double R A γ) :=
  Function.Injective.addCommGroup (fun x : Double R A γ ↦ (x.fst, x.snd))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `DistribMulAction` structure on `Double R A γ`. -/
instance [Monoid S] [AddCommMonoid A] [DistribMulAction S A] :
    DistribMulAction S (Double R A γ) :=
  Function.Injective.distribMulAction
    ⟨⟨fun x : Double R A γ ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) fun _ _ ↦ rfl

/-- Coordinatewise `Module` structure on `Double R A γ`. -/
instance [Semiring S] [AddCommMonoid A] [Module S A] : Module S (Double R A γ) :=
  Function.Injective.module S
    ⟨⟨fun x : Double R A γ ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) fun _ _ ↦ rfl

/-- Natural-number cast embedded in the first coordinate of `Double R A γ`. -/
instance [Zero A] [NatCast A] : NatCast (Double R A γ) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp, grind =] theorem natCast_fst [Zero A] [NatCast A] (n : ℕ) :
    (n : Double R A γ).fst = n := rfl
@[simp, grind =] theorem natCast_snd [Zero A] [NatCast A] (n : ℕ) :
    (n : Double R A γ).snd = 0 := rfl

/-- Integer cast embedded in the first coordinate of `Double R A γ`. -/
instance [Zero A] [IntCast A] : IntCast (Double R A γ) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp, grind =] theorem intCast_fst [Zero A] [IntCast A] (z : ℤ) :
    (z : Double R A γ).fst = z := rfl
@[simp, grind =] theorem intCast_snd [Zero A] [IntCast A] (z : ℤ) :
    (z : Double R A γ).snd = 0 := rfl

/-- Natural-number and integer casts embed into the first coordinate of `Double R A γ`. -/
instance [AddCommGroupWithOne A] : AddCommGroupWithOne (Double R A γ) where
  __ := (inferInstance : AddCommGroup (Double R A γ))
  one := 1
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]

@[simp] theorem ofNat_fst [AddCommGroupWithOne A] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Double R A γ).fst = ofNat(n) := rfl
@[simp] theorem ofNat_snd [AddCommGroupWithOne A] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Double R A γ).snd = 0 := rfl

/-- `Double R A γ` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (Double R A γ) :=
  let ⟨a, b, hab⟩ := exists_pair_ne A
  ⟨⟨⟨a, a⟩, ⟨b, a⟩, fun h ↦ hab (congrArg fst h)⟩⟩

/-- `Double R A γ` is nontrivial if and only if `A` is nontrivial. -/
@[grind =] theorem nontrivial_iff : Nontrivial (Double R A γ) ↔ Nontrivial A :=
  ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ by
    by_contra hA
    rw [not_nontrivial_iff_subsingleton] at hA
    exact hxy (Double.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)),
   fun _ ↦ inferInstance⟩

/-- `Double R A γ` is a subsingleton whenever `A` is a subsingleton. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (Double R A γ) :=
  ⟨fun _ _ ↦ Double.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- `Double R A γ` is a subsingleton if and only if `A` is a subsingleton. -/
@[grind =] theorem subsingleton_iff : Subsingleton (Double R A γ) ↔ Subsingleton A :=
  ⟨fun _ ↦ ⟨fun a b ↦ congrArg fst (Subsingleton.elim (⟨a, a⟩ : Double R A γ) ⟨b, a⟩)⟩,
   fun _ ↦ inferInstance⟩

variable (S) in
/-- Coordinate `S`-linear isomorphism `Double R A γ ≃ₗ[S] A × A` over any semiring `S` acting
on `A`. -/
@[expose] def linearEquivProd [Semiring S] [AddCommMonoid A] [Module S A] :
    Double R A γ ≃ₗ[S] A × A where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `Double.linearEquivProd`. -/
theorem linearEquivProd_def [Semiring S] [AddCommMonoid A] [Module S A] (x : Double R A γ) :
    linearEquivProd S x = (x.fst, x.snd) := rfl

/-- Forward evaluation of `Double.linearEquivProd`. -/
@[simp, grind =] theorem linearEquivProd_apply [Semiring S] [AddCommMonoid A] [Module S A]
    (x : Double R A γ) : linearEquivProd S x = (x.fst, x.snd) := rfl

/-- Inverse evaluation of `Double.linearEquivProd`. -/
@[simp, grind =] theorem linearEquivProd_symm_apply [Semiring S] [AddCommMonoid A] [Module S A]
    (p : A × A) : (linearEquivProd (R := R) (γ := γ) S).symm p = ⟨p.1, p.2⟩ := rfl

/-- `Double R A γ` is a free `S`-module whenever `A` is a free `S`-module. -/
instance [Semiring S] [AddCommMonoid A] [Module S A] [Module.Free S A] :
    Module.Free S (Double R A γ) :=
  Module.Free.of_equiv (linearEquivProd (R := R) (γ := γ) S).symm

/-- `Double R A γ` is a finite `S`-module whenever `A` is a finite `S`-module. -/
instance [Semiring S] [AddCommMonoid A] [Module S A] [Module.Finite S A] :
    Module.Finite S (Double R A γ) :=
  Module.Finite.equiv (linearEquivProd (R := R) (γ := γ) S).symm

variable (S R A γ) in
/-- **Doubling rank**: `Double R A γ` has twice the `S`-rank of `A`. -/
theorem finrank_eq [Semiring S] [StrongRankCondition S] [AddCommMonoid A] [Module S A]
    [Module.Free S A] :
    Module.finrank S (Double R A γ) = 2 * Module.finrank S A := by
  rw [(linearEquivProd (R := R) (γ := γ) S).finrank_eq, Module.finrank_prod_self]

end AdditiveAndModule

section MultiplicationAndStar

variable {S R A : Type*} {γ : R}

/-- Parameterized Cayley–Dickson product
`⟨a, b⟩ * ⟨c, d⟩ = ⟨a * c + γ • (star d * b), d * a + b * star c⟩`. -/
instance [Mul A] [Add A] [Star A] [SMul R A] : Mul (Double R A γ) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + γ • (star y.snd * x.snd), y.snd * x.fst + x.snd * star y.fst⟩⟩

@[simp, grind =] theorem mul_fst [Mul A] [Add A] [Star A] [SMul R A] (x y : Double R A γ) :
    (x * y).fst = x.fst * y.fst + γ • (star y.snd * x.snd) := rfl

@[simp, grind =] theorem mul_snd [Mul A] [Add A] [Star A] [SMul R A] (x y : Double R A γ) :
    (x * y).snd = y.snd * x.fst + x.snd * star y.fst := rfl

/-- Unital nonassociative ring structure on `Double R A γ`. -/
instance [Semiring R] [NonAssocRing A] [StarRing A] [Module R A] :
    NonAssocRing (Double R A γ) where
  __ := (inferInstance : AddCommGroupWithOne (Double R A γ))
  left_distrib x y z := by ext <;> simp [mul_add, add_mul, smul_add] <;> abel
  right_distrib x y z := by ext <;> simp [mul_add, add_mul, smul_add] <;> abel
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

/-- Cayley–Dickson involution `star ⟨a, b⟩ = ⟨star a, -b⟩` on `Double R A γ`. -/
instance [Star A] [Neg A] : Star (Double R A γ) := ⟨fun x ↦ ⟨star x.fst, -x.snd⟩⟩

@[simp, grind =] theorem star_fst [Star A] [Neg A] (x : Double R A γ) :
    (star x).fst = star x.fst := rfl
@[simp, grind =] theorem star_snd [Star A] [Neg A] (x : Double R A γ) :
    (star x).snd = -x.snd := rfl

/-- When `star` on `A` is `R`-linear, the involution `star ⟨a, b⟩ = ⟨star a, -b⟩` reverses
products in `Double R A γ`. -/
instance [Semiring R] [NonAssocRing A] [StarRing A] [Module R A]
    [StructurableAlgebra.IsLinearStar R A] : StarRing (Double R A γ) where
  star_involutive x := by ext <;> simp
  star_mul x y := by ext <;> simp [StarMul.star_mul, add_comm]
  star_add x y := by ext <;> simp [add_comm]

/-- Scalar-linearity of `star` propagates from `A` to `Double R A γ`. -/
instance instIsLinearStar [Monoid S] [NonAssocRing A] [StarRing A] [DistribMulAction S A]
    [StructurableAlgebra.IsLinearStar S A] :
    StructurableAlgebra.IsLinearStar S (Double R A γ) where
  star_smul s x := by ext <;> simp

/-- Compatible scalars `S` commute with right factors of multiplication in `Double R A γ`. -/
instance instSMulCommClassMul [Semiring R] [Monoid S] [NonAssocRing A] [StarRing A]
    [DistribMulAction R A] [DistribMulAction S A] [SMulCommClass S A A] [IsScalarTower S A A]
    [SMulCommClass R S A] [StructurableAlgebra.IsLinearStar S A] :
    SMulCommClass S (Double R A γ) (Double R A γ) where
  smul_comm s x y := by
    ext <;> simp [mul_smul_comm, smul_mul_assoc, smul_add, smul_comm γ s]

/-- Compatible scalars `S` associate with left factors of multiplication in `Double R A γ`. -/
instance instIsScalarTowerMul [Semiring R] [Monoid S] [NonAssocRing A] [StarRing A]
    [DistribMulAction R A] [DistribMulAction S A] [SMulCommClass S A A] [IsScalarTower S A A]
    [SMulCommClass R S A] :
    IsScalarTower S (Double R A γ) (Double R A γ) where
  smul_assoc s x y := by
    ext <;> simp [mul_smul_comm, smul_mul_assoc, smul_add, smul_comm γ s]

end MultiplicationAndStar

section EmbeddingsAndDoublingUnit

variable {S R A : Type*} {γ : R}

/-- Coordinate injection `a ↦ ⟨0, a⟩` into the second slot of `Double R A γ` as an additive
homomorphism. -/
@[expose] def inr [AddZeroClass A] : A →+ Double R A γ where
  toFun a := ⟨0, a⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Definitional unfolding of `Double.inr`. -/
theorem inr_def [AddZeroClass A] (a : A) : (inr a : Double R A γ) = ⟨0, a⟩ := rfl

@[simp, grind =] theorem inr_fst [AddZeroClass A] (a : A) :
    (inr a : Double R A γ).fst = 0 := rfl
@[simp, grind =] theorem inr_snd [AddZeroClass A] (a : A) :
    (inr a : Double R A γ).snd = a := rfl

/-- The second-slot injection `Double.inr` is injective. -/
theorem inr_injective [AddZeroClass A] : Function.Injective (inr : A →+ Double R A γ) :=
  fun _ _ h ↦ congrArg snd h

@[simp, grind =] theorem inr_inj [AddZeroClass A] {a b : A} :
    (inr a : Double R A γ) = inr b ↔ a = b := inr_injective.eq_iff

@[simp, grind =] theorem inr_eq_zero [AddZeroClass A] {a : A} :
    (inr a : Double R A γ) = 0 ↔ a = 0 := by rw [← map_zero inr, inr_inj]

@[simp, grind =] theorem star_inr [AddCommGroup A] [StarAddMonoid A] (a : A) :
    star (inr a : Double R A γ) = -inr a := by ext <;> simp

@[simp, grind =] theorem inr_smul [Monoid S] [AddCommMonoid A] [DistribMulAction S A]
    (s : S) (a : A) : (inr (s • a) : Double R A γ) = s • inr a := by ext <;> simp

variable (R A γ) in
/-- The canonical **doubling unit** `⟨0, 1⟩ : Double R A γ`. -/
@[expose] def doublingUnit [Zero A] [One A] : Double R A γ := ⟨0, 1⟩

variable (R A γ) in
/-- Definitional unfolding of `Double.doublingUnit`. -/
theorem doublingUnit_def [Zero A] [One A] : doublingUnit R A γ = ⟨0, 1⟩ := rfl

variable (R A γ) in
/-- `doublingUnit R A γ` equals `inr 1`. -/
theorem doublingUnit_eq_inr_one [AddZeroClass A] [One A] :
    doublingUnit R A γ = inr 1 := rfl

@[simp, grind =] theorem doublingUnit_fst [Zero A] [One A] :
    (doublingUnit R A γ).fst = 0 := rfl
@[simp, grind =] theorem doublingUnit_snd [Zero A] [One A] :
    (doublingUnit R A γ).snd = 1 := rfl

/-- Over any carrier with `1 ≠ 0`, `doublingUnit R A γ` is nonzero. -/
theorem doublingUnit_ne_zero [Zero A] [One A] [NeZero (1 : A)] :
    doublingUnit R A γ ≠ 0 := fun h ↦ one_ne_zero (congrArg snd h)

@[simp, grind =] theorem star_doublingUnit [AddCommGroup A] [StarAddMonoid A] [One A] :
    star (doublingUnit R A γ) = -doublingUnit R A γ := by ext <;> simp

section RingIdentities

variable [Semiring R] [NonAssocRing A] [StarRing A] [Module R A]

/-- Canonical unital ring embedding `a ↦ ⟨a, 0⟩` from `A` into `Double R A γ`. -/
@[expose] def inl : A →+* Double R A γ where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Definitional unfolding of `Double.inl`. -/
theorem inl_def (a : A) : (inl a : Double R A γ) = ⟨a, 0⟩ := rfl

@[simp, grind =] theorem inl_fst (a : A) : (inl a : Double R A γ).fst = a := rfl
@[simp, grind =] theorem inl_snd (a : A) : (inl a : Double R A γ).snd = 0 := rfl

/-- The canonical base embedding `Double.inl` is injective. -/
theorem inl_injective : Function.Injective (inl : A →+* Double R A γ) :=
  fun _ _ h ↦ congrArg fst h

@[simp, grind =] theorem inl_inj {a b : A} : (inl a : Double R A γ) = inl b ↔ a = b :=
  inl_injective.eq_iff

@[simp, grind =] theorem star_inl (a : A) : star (inl a : Double R A γ) = inl (star a) := by
  ext <;> simp

@[simp, grind =] theorem inl_smul [Monoid S] [DistribMulAction S A] (s : S) (a : A) :
    (inl (s • a) : Double R A γ) = s • inl a := by ext <;> simp

@[simp, grind =] theorem doublingUnit_mul_self :
    doublingUnit R A γ * doublingUnit R A γ = γ • (1 : Double R A γ) := by ext <;> simp

@[simp, grind =] theorem inl_mul_doublingUnit (b : A) :
    (inl b : Double R A γ) * doublingUnit R A γ = inr b := by ext <;> simp

@[simp, grind =] theorem doublingUnit_mul_inl (a : A) :
    doublingUnit R A γ * (inl a : Double R A γ) = inr (star a) := by ext <;> simp

@[simp, grind =] theorem inl_mul_inr (a d : A) :
    (inl a : Double R A γ) * inr d = inr (d * a) := by ext <;> simp

@[simp, grind =] theorem inr_mul_inl (b c : A) :
    (inr b : Double R A γ) * inl c = inr (b * star c) := by ext <;> simp

@[simp, grind =] theorem inr_mul_inr (b d : A) :
    (inr b : Double R A γ) * inr d = γ • inl (star d * b) := by ext <;> simp

/-- Coordinate decomposition `x = inl x.fst + inr x.snd` in `Double R A γ`. -/
theorem decomp_inl_inr (x : Double R A γ) : x = inl x.fst + inr x.snd := by ext <;> simp

/-- Canonical doubling decomposition `x = inl x.fst + inl x.snd * doublingUnit R A γ`. -/
theorem decomp_inl_doublingUnit (x : Double R A γ) :
    x = inl x.fst + inl x.snd * doublingUnit R A γ := by
  rw [inl_mul_doublingUnit, ← decomp_inl_inr]

end RingIdentities

end EmbeddingsAndDoublingUnit

section EquivCayleyDickson

variable (R A : Type*) [Ring R] [NonAssocRing A] [StarRing A] [Module R A]

/-- At `γ = -1`, the parameterized double `Double R A (-1)` is ring-isomorphic to
`TauCeti.CayleyDickson A`. -/
@[expose] def equivCayleyDickson : Double R A (-1 : R) ≃+* TauCeti.CayleyDickson A where
  toFun x := ⟨x.fst, x.snd⟩
  invFun y := ⟨y.fst, y.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp [sub_eq_add_neg]
  map_add' _ _ := rfl

/-- Definitional unfolding of `Double.equivCayleyDickson`. -/
theorem equivCayleyDickson_def (x : Double R A (-1 : R)) :
    equivCayleyDickson R A x = ⟨x.fst, x.snd⟩ := rfl

variable {R A}

@[simp, grind =] theorem equivCayleyDickson_apply (x : Double R A (-1 : R)) :
    equivCayleyDickson R A x = ⟨x.fst, x.snd⟩ := rfl

@[simp, grind =] theorem equivCayleyDickson_symm_apply (y : TauCeti.CayleyDickson A) :
    (equivCayleyDickson R A).symm y = ⟨y.fst, y.snd⟩ := rfl

@[grind =] theorem equivCayleyDickson_map_star (x : Double R A (-1 : R)) :
    equivCayleyDickson R A (star x) = star (equivCayleyDickson R A x) := rfl

@[grind =] theorem equivCayleyDickson_symm_map_star (y : TauCeti.CayleyDickson A) :
    (equivCayleyDickson R A).symm (star y) = star ((equivCayleyDickson R A).symm y) := rfl

@[grind =] theorem equivCayleyDickson_map_smul {S : Type*} [SMul S A] (s : S)
    (x : Double R A (-1 : R)) :
    equivCayleyDickson R A (s • x) = s • equivCayleyDickson R A x := rfl

@[grind =] theorem equivCayleyDickson_symm_map_smul {S : Type*} [SMul S A] (s : S)
    (y : TauCeti.CayleyDickson A) :
    (equivCayleyDickson R A).symm (s • y) = s • (equivCayleyDickson R A).symm y := rfl

@[grind =] theorem equivCayleyDickson_inl (a : A) :
    equivCayleyDickson R A (inl a) = TauCeti.CayleyDickson.inl a := by ext <;> simp

@[grind =] theorem equivCayleyDickson_inr (a : A) :
    equivCayleyDickson R A (inr a) = TauCeti.CayleyDickson.inr a := by ext <;> simp

@[grind =] theorem equivCayleyDickson_doublingUnit :
    equivCayleyDickson R A (doublingUnit R A (-1 : R)) =
      TauCeti.CayleyDickson.doublingUnit A := by ext <;> simp

end EquivCayleyDickson

section RelativeTrace

variable {R A : Type*} {γ : R} [CommRing A] [StarRing A]

/-- Relative `γ`-trace `cdTrace ⟨a, b⟩ = a + star a ∈ A` for `Double R A γ`. -/
@[expose] def cdTrace (x : Double R A γ) : A := x.fst + star x.fst

/-- Definitional unfolding of `Double.cdTrace`. -/
theorem cdTrace_def (x : Double R A γ) : cdTrace x = x.fst + star x.fst := rfl

@[simp, grind =] theorem cdTrace_zero : cdTrace (0 : Double R A γ) = 0 := by simp [cdTrace_def]
@[simp, grind =] theorem cdTrace_one : cdTrace (1 : Double R A γ) = 2 := by
  simp [cdTrace_def, one_add_one_eq_two]
@[simp, grind =] theorem cdTrace_star (x : Double R A γ) : cdTrace (star x) = cdTrace x := by
  simp only [cdTrace_def, star_fst, star_star, add_comm]
@[simp, grind =] theorem cdTrace_neg (x : Double R A γ) : cdTrace (-x) = -cdTrace x := by
  simp only [cdTrace_def, neg_fst, star_neg]; ring
@[simp, grind =] theorem cdTrace_add (x y : Double R A γ) :
    cdTrace (x + y) = cdTrace x + cdTrace y := by
  simp only [cdTrace_def, add_fst, star_add]; ring
@[simp, grind =] theorem cdTrace_sub (x y : Double R A γ) :
    cdTrace (x - y) = cdTrace x - cdTrace y := by
  simp only [cdTrace_def, sub_fst, star_sub]; ring
@[simp, grind =] theorem cdTrace_doublingUnit :
    cdTrace (doublingUnit R A γ) = 0 := by simp [cdTrace_def]
@[simp, grind =] theorem cdTrace_inr (b : A) : cdTrace (inr b : Double R A γ) = 0 := by
  simp [cdTrace_def]
@[simp, grind =] theorem star_cdTrace (x : Double R A γ) : star (cdTrace x) = cdTrace x := by
  simp only [cdTrace_def, star_add, star_star, add_comm]

section RelativeTraceRing

variable [Semiring R] [Module R A]

@[simp, grind =] theorem cdTrace_inl (a : A) :
    cdTrace (inl a : Double R A γ) = a + star a := rfl

/-- Symmetry of the relative trace on products: `cdTrace (x * y) = cdTrace (y * x)`. -/
theorem cdTrace_mul_comm [StructurableAlgebra.IsLinearStar R A] (x y : Double R A γ) :
    cdTrace (x * y) = cdTrace (y * x) := by
  simp only [cdTrace_def, mul_fst, star_add, StructurableAlgebra.star_smul, star_mul,
    star_star]
  have hcomm : γ • (star y.snd * x.snd) + γ • (star x.snd * y.snd) =
      γ • (star x.snd * y.snd) + γ • (star y.snd * x.snd) := add_comm _ _
  linear_combination hcomm + mul_comm x.fst y.fst + mul_comm (star y.fst) (star x.fst)

/-- In `Double R A γ` over a commutative ring `A`, `x + star x = inl (cdTrace x)`. -/
theorem self_add_star_eq_cdTrace (x : Double R A γ) : x + star x = inl (cdTrace x) := by
  ext <;> simp [cdTrace_def]

/-- Mirror form `star x + x = inl (cdTrace x)` of `self_add_star_eq_cdTrace`. -/
theorem star_add_self_eq_cdTrace (x : Double R A γ) : star x + x = inl (cdTrace x) := by
  rw [add_comm, self_add_star_eq_cdTrace]

end RelativeTraceRing

end RelativeTrace

section RelativeNorm

variable {R A : Type*} {γ : R} [Semiring R] [CommRing A] [StarRing A] [Module R A]

/-- Relative `γ`-norm `cdNorm ⟨a, b⟩ = a * star a - γ • (star b * b) ∈ A` for `Double R A γ`
over a commutative ring `A` with involution. -/
@[expose] def cdNorm (x : Double R A γ) : A := x.fst * star x.fst - γ • (star x.snd * x.snd)

/-- Definitional unfolding of `Double.cdNorm`. -/
theorem cdNorm_def (x : Double R A γ) :
    cdNorm x = x.fst * star x.fst - γ • (star x.snd * x.snd) := rfl

@[simp, grind =] theorem cdNorm_zero : cdNorm (0 : Double R A γ) = 0 := by simp [cdNorm_def]
@[simp, grind =] theorem cdNorm_one : cdNorm (1 : Double R A γ) = 1 := by simp [cdNorm_def]
@[simp, grind =] theorem cdNorm_star (x : Double R A γ) : cdNorm (star x) = cdNorm x := by
  simp only [cdNorm_def, star_fst, star_snd, star_star, star_neg, neg_mul_neg, mul_comm]
@[simp, grind =] theorem cdNorm_neg (x : Double R A γ) : cdNorm (-x) = cdNorm x := by
  simp [cdNorm_def]
@[simp, grind =] theorem cdNorm_doublingUnit :
    cdNorm (doublingUnit R A γ) = -(γ • (1 : A)) := by simp [cdNorm_def]
@[simp, grind =] theorem cdNorm_inl (a : A) :
    cdNorm (inl a : Double R A γ) = a * star a := by simp [cdNorm_def]
@[simp, grind =] theorem cdNorm_inr (b : A) :
    cdNorm (inr b : Double R A γ) = -(γ • (star b * b)) := by simp [cdNorm_def]
@[simp, grind =] theorem star_cdNorm [StructurableAlgebra.IsLinearStar R A]
    (x : Double R A γ) : star (cdNorm x) = cdNorm x := by
  simp only [cdNorm_def, star_sub, StructurableAlgebra.star_smul, star_mul, star_star]

/-- In `Double R A γ` over a commutative ring `A`, `x * star x = inl (cdNorm x)`. -/
theorem self_mul_star_eq_cdNorm (x : Double R A γ) : x * star x = inl (cdNorm x) := by
  ext <;> simp [cdNorm_def, sub_eq_add_neg, smul_neg]

/-- In `Double R A γ` over a commutative ring `A`, `star x * x = inl (cdNorm x)`. -/
theorem star_mul_self_eq_cdNorm (x : Double R A γ) : star x * x = inl (cdNorm x) := by
  ext
  · simp [cdNorm_def, sub_eq_add_neg, smul_neg]; ring
  · simp

/-- Quadratic rank-two identity `x * x = inl (cdTrace x) * x - inl (cdNorm x)` in
`Double R A γ` over a commutative ring `A`. -/
theorem mul_self_eq_cdTrace_sub_cdNorm (x : Double R A γ) :
    x * x = inl (cdTrace x) * x - inl (cdNorm x) := by
  ext <;> simp [cdTrace_def, cdNorm_def] <;> ring

end RelativeNorm

section RelativeNormMul

variable {R A : Type*} {γ : R} [Semiring R] [CommRing A] [StarRing A] [Module R A]
  [IsScalarTower R A A] [StructurableAlgebra.IsLinearStar R A]

/-- Multiplicativity of the relative `γ`-norm `cdNorm (x * y) = cdNorm x * cdNorm y` over any
commutative ring `A` with `R`-linear involution. -/
@[simp, grind =] theorem cdNorm_mul (x y : Double R A γ) :
    cdNorm (x * y) = cdNorm x * cdNorm y := by
  let g : A := γ • (1 : A)
  have hg (u : A) : γ • u = g * u := by
    calc
      γ • u = γ • (1 * u) := by rw [one_mul]
      _ = g * u := (smul_mul_assoc γ 1 u).symm
  have hsg : star g = g := by simp [g]
  simp only [cdNorm_def, mul_fst, mul_snd, star_add, star_mul, star_star, hg, hsg]
  ring

end RelativeNormMul

section EquivCayleyDicksonNormTrace

variable {R A : Type*} [Ring R] [CommRing A] [StarRing A] [Module R A]

/-- At `γ = -1`, `equivCayleyDickson` preserves the relative trace. -/
@[grind =] theorem cdTrace_equivCayleyDickson (x : Double R A (-1 : R)) :
    TauCeti.CayleyDickson.cdTrace (equivCayleyDickson R A x) = cdTrace x := by
  rw [TauCeti.CayleyDickson.cdTrace_def, cdTrace_def]
  rfl

/-- At `γ = -1`, `equivCayleyDickson` preserves the relative norm. -/
@[grind =] theorem cdNorm_equivCayleyDickson (x : Double R A (-1 : R)) :
    TauCeti.CayleyDickson.cdNorm (equivCayleyDickson R A x) = cdNorm x := by
  rw [TauCeti.CayleyDickson.cdNorm_def, cdNorm_def]
  simp [sub_eq_add_neg]

end EquivCayleyDicksonNormTrace

section CommutativityCriterion

variable {R A : Type*} {γ : R} [Semiring R] [NonAssocRing A] [StarRing A] [Module R A]

/-- **Commutativity criterion**: `Double R A γ` has commutative multiplication if and only if
`A` is commutative and `star` on `A` is the identity. -/
theorem forall_mul_comm_iff :
    (∀ x y : Double R A γ, x * y = y * x) ↔
      (∀ a b : A, a * b = b * a) ∧ (∀ a : A, star a = a) := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_, fun a ↦ ?_⟩, fun ⟨hcomm, hstar⟩ x y ↦ ?_⟩
  · have hab := h (inl a) (inl b)
    rw [← map_mul, ← map_mul] at hab
    exact inl_injective hab
  · have ha := congrArg snd (h (doublingUnit R A γ) (inl a : Double R A γ))
    simpa only [doublingUnit_mul_inl, inl_mul_doublingUnit, inr_snd] using ha
  · ext
    · simp only [mul_fst, hstar, hcomm x.fst y.fst, hcomm y.snd x.snd]
    · simp only [mul_snd, hstar, hcomm y.snd x.fst, hcomm x.snd y.fst, add_comm]

/-- Bundled `Std.Commutative` and `TrivialStar` form of `Double.forall_mul_comm_iff`. -/
theorem commutative_mul_iff :
    Std.Commutative (· * · : Double R A γ → Double R A γ → Double R A γ) ↔
      Std.Commutative (· * · : A → A → A) ∧ TrivialStar A :=
  ⟨fun ⟨h⟩ ↦ let ⟨hc, hs⟩ := forall_mul_comm_iff.mp h; ⟨⟨hc⟩, ⟨hs⟩⟩,
   fun ⟨⟨hc⟩, ⟨hs⟩⟩ ↦ ⟨forall_mul_comm_iff.mpr ⟨hc, hs⟩⟩⟩

end CommutativityCriterion

section AssociativityCriterion

variable {R A : Type*} {γ : R} [CommRing R] [NonAssocRing A] [StarRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [StructurableAlgebra.IsLinearStar R A]

private lemma double_mul_assoc_of_comm_assoc (hcomm : ∀ a b : A, a * b = b * a)
    (hassoc : ∀ a b c : A, a * b * c = a * (b * c)) (x y z : Double R A γ) :
    x * y * z = x * (y * z) := by
  have hc3 (u v w : A) : u * (v * w) = w * (u * v) := by
    rw [← hassoc, hcomm (u * v) w]
  have h1 : x.fst * y.fst * z.fst = x.fst * (y.fst * z.fst) := hassoc _ _ _
  have h2 : star y.snd * x.snd * z.fst = z.fst * star y.snd * x.snd := by
    rw [hcomm (star y.snd * x.snd) z.fst, ← hassoc]
  have h3 : star z.snd * (y.snd * x.fst) = x.fst * (star z.snd * y.snd) := hc3 _ _ _
  have h4 : star z.snd * (x.snd * star y.fst) = star y.fst * star z.snd * x.snd := by
    rw [hcomm x.snd (star y.fst), ← hassoc, hcomm (star z.snd) (star y.fst)]
  have h5 : z.snd * (x.fst * y.fst) = z.snd * y.fst * x.fst := by
    rw [hcomm x.fst y.fst, ← hassoc, hcomm (z.snd * y.fst) x.fst, hcomm z.snd y.fst]
  have h6 : z.snd * (star y.snd * x.snd) = x.snd * (star y.snd * z.snd) := by
    rw [← hassoc, hcomm z.snd (star y.snd), hcomm (star y.snd * z.snd) x.snd]
  have h7 : y.snd * x.fst * star z.fst = y.snd * star z.fst * x.fst := by
    rw [hassoc, hcomm x.fst (star z.fst), ← hassoc]
  have h8 : x.snd * star y.fst * star z.fst = x.snd * (star z.fst * star y.fst) := by
    rw [hassoc, hcomm (star y.fst) (star z.fst)]
  ext
  · simp only [mul_fst, mul_snd, star_add, star_mul, star_star, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_add]
    rw [h1, h2, h3, h4]; abel
  · simp only [mul_fst, mul_snd, star_add, StructurableAlgebra.star_smul, star_mul,
      star_star, add_mul, mul_add, mul_smul_comm]
    rw [h5, h6, h7, h8]; abel

/-- **Associativity criterion**: `Double R A γ` is associative if and only if `A` is both
commutative and associative. -/
theorem forall_mul_assoc_iff :
    (∀ x y z : Double R A γ, x * y * z = x * (y * z)) ↔
      (∀ a b : A, a * b = b * a) ∧ (∀ a b c : A, a * b * c = a * (b * c)) := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩,
    fun ⟨hcomm, hassoc⟩ ↦ double_mul_assoc_of_comm_assoc hcomm hassoc⟩
  · have hab := congrArg snd (h (inl a) (inl b) (doublingUnit R A γ))
    simpa only [← map_mul, inl_mul_doublingUnit, inl_mul_inr, inr_snd] using hab
  · have habc := h (inl a) (inl b) (inl c)
    simp only [← map_mul, inl_inj] at habc
    exact habc

/-- Bundled `Std.Associative` and `Std.Commutative` form of `Double.forall_mul_assoc_iff`. -/
theorem associative_mul_iff :
    Std.Associative (· * · : Double R A γ → Double R A γ → Double R A γ) ↔
      Std.Commutative (· * · : A → A → A) ∧ Std.Associative (· * · : A → A → A) :=
  ⟨fun ⟨h⟩ ↦ let ⟨hc, ha⟩ := forall_mul_assoc_iff.mp h; ⟨⟨hc⟩, ⟨ha⟩⟩,
   fun ⟨⟨hc⟩, ⟨ha⟩⟩ ↦ ⟨forall_mul_assoc_iff.mpr ⟨hc, ha⟩⟩⟩

end AssociativityCriterion

end Double

end CayleyDickson

/-! ### 4. Preservation of scalar involutions, flexibility, and power-associativity -/

section Preservation

open CayleyDickson

namespace StructurableAlgebra.IsScalarInvolution

/-- **Scalar-involution inheritance**: if `A` carries a scalar involution over `R`, then the
parameterized Cayley–Dickson double `Double R A γ` carries a scalar involution over `R`. -/
instance instDouble {R A : Type*} {γ : R} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarInvolution R A] :
    IsScalarInvolution R (Double R A γ) where
  exists_trace x := by
    obtain ⟨t, ht⟩ := IsScalarInvolution.exists_trace (R := R) x.fst
    refine ⟨t, ?_⟩
    ext <;> simp [ht]
  exists_norm x := by
    obtain ⟨n₁, hn₁⟩ := IsScalarInvolution.exists_norm (R := R) x.fst
    obtain ⟨n₂, hn₂⟩ := IsScalarInvolution.exists_norm (R := R) x.snd
    refine ⟨n₁ - γ * n₂, ?_⟩
    have hn₂' : star x.snd * x.snd = n₂ • (1 : A) := by
      rw [IsScalarInvolution.star_mul_self_eq_mul_star R x.snd, hn₂]
    ext
    · simp only [Double.mul_fst, Double.star_fst, Double.star_snd, star_neg, neg_mul, smul_neg,
        hn₁, hn₂', smul_smul, Double.smul_fst, Double.one_fst, sub_eq_add_neg]
      rw [add_smul, neg_smul]
    · simp

end StructurableAlgebra.IsScalarInvolution

section SchaferFlexibility

private lemma flexible_star_mul_mul {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsFlexible A]
    [StructurableAlgebra.IsScalarInvolution R A] (b w : A) :
    star b * (b * w) = (w * star b) * b := by
  obtain ⟨tb, htb⟩ := StructurableAlgebra.IsScalarInvolution.exists_trace (R := R) b
  obtain ⟨nb, hnb⟩ := StructurableAlgebra.IsScalarInvolution.exists_norm (R := R) b
  have hsb : star b = tb • (1 : A) - b := eq_sub_of_add_eq' htb
  have hnb' : star b * b = nb • (1 : A) := by
    rw [StructurableAlgebra.IsScalarInvolution.star_mul_self_eq_mul_star R b, hnb]
  have hassoc_l : star b * (b * w) = nb • w + associator b b w := by
    have ha : associator (star b) b w = -associator b b w := by
      rw [hsb, sub_eq_add_neg, TauCeti.associator_add_left, TauCeti.associator_smul_left,
        TauCeti.associator_one_left, smul_zero, zero_add]
      simp only [associator_apply, neg_mul]; abel
    have hdiff := associator_apply (star b) b w
    rw [hnb', smul_mul_assoc, one_mul, ha] at hdiff
    rw [eq_add_of_sub_eq' hdiff.symm]; abel
  have hassoc_r : (w * star b) * b = nb • w - associator w b b := by
    have ha : associator w (star b) b = -associator w b b := by
      rw [hsb, sub_eq_add_neg, TauCeti.associator_add_middle, TauCeti.associator_smul_middle,
        TauCeti.associator_one_middle, smul_zero, zero_add]
      simp only [associator_apply, neg_mul, mul_neg]; abel
    have hdiff := associator_apply w (star b) b
    rw [hnb', mul_smul_comm, mul_one, ha] at hdiff
    calc
      w * star b * b = nb • w + (w * star b * b - nb • w) := by abel
      _ = nb • w - associator w b b := by rw [← hdiff, sub_eq_add_neg]
  rw [hassoc_l, hassoc_r, associator_swap_outer w b b]
  abel

private lemma mul_add_mul_swap_scalar {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [StructurableAlgebra.IsScalarInvolution R A] (b d : A) :
    ∃ tb td c : R,
      star b = tb • (1 : A) - b ∧ star d = td • (1 : A) - d ∧
        b * d + d * b = td • b + tb • d + c • (1 : A) := by
  obtain ⟨tb, nb, htb, _, hsq_b⟩ :=
    StructurableAlgebra.IsScalarInvolution.exists_sq_sub_smul_add_smul_eq_zero R b
  obtain ⟨td, nd, htd, _, hsq_d⟩ :=
    StructurableAlgebra.IsScalarInvolution.exists_sq_sub_smul_add_smul_eq_zero R d
  obtain ⟨nbd, hnbd⟩ := StructurableAlgebra.IsScalarInvolution.exists_norm (R := R) (b + d)
  have htbd : (b + d) + star (b + d) = (tb + td) • (1 : A) := by
    rw [star_add, add_add_add_comm, htb, htd, add_smul]
  have hsbd : star (b + d) = (tb + td) • (1 : A) - (b + d) := eq_sub_of_add_eq' htbd
  have hsq_bd : (b + d) * (b + d) = (tb + td) • (b + d) - nbd • (1 : A) := by
    have hmul : (b + d) * star (b + d) = (tb + td) • (b + d) - (b + d) * (b + d) := by
      rw [hsbd, mul_sub, mul_smul_comm, mul_one]
    rw [hnbd] at hmul
    calc
      (b + d) * (b + d) = (tb + td) • (b + d) - ((tb + td) • (b + d) - (b + d) * (b + d)) := by
        abel
      _ = (tb + td) • (b + d) - nbd • (1 : A) := by rw [← hmul]
  refine ⟨tb, td, nb + nd - nbd, eq_sub_of_add_eq' htb, eq_sub_of_add_eq' htd, ?_⟩
  have hbb : b * b = tb • b - nb • (1 : A) := eq_sub_of_add_eq' (sub_eq_zero.mp (by
    rw [← hsq_b]; abel))
  have hdd : d * d = td • d - nd • (1 : A) := eq_sub_of_add_eq' (sub_eq_zero.mp (by
    rw [← hsq_d]; abel))
  have hexp : b * d + d * b = (b + d) * (b + d) - b * b - d * d := by
    rw [add_mul, mul_add, mul_add]; abel
  rw [hexp, hsq_bd, hbb, hdd]
  module

private lemma flexible_double_fst_cross {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsFlexible A]
    [StructurableAlgebra.IsScalarInvolution R A] (a b d : A) :
    (star d * b) * a + star b * (d * a) = a * (star b * d) + (a * star d) * b := by
  obtain ⟨tb, td, c, hsb, hsd, hsym⟩ := mul_add_mul_swap_scalar (R := R) b d
  have hassoc_bd : associator b d a + associator a d b = 0 := associator_add_swap_outer b d a
  have hcomm_sym : (b * d + d * b) * a - a * (b * d + d * b) =
      td • (b * a - a * b) + tb • (d * a - a * d) := by
    rw [hsym, add_mul, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    abel
  have hquad : (d * b) * a + b * (d * a) - a * (b * d) - (a * d) * b =
      (b * d + d * b) * a - a * (b * d + d * b) - (associator b d a + associator a d b) := by
    simp only [associator_apply, add_mul, mul_add]
    abel
  rw [hassoc_bd, sub_zero, hcomm_sym] at hquad
  have hlhs : (star d * b) * a + star b * (d * a) =
      td • (b * a) + tb • (d * a) - ((d * b) * a + b * (d * a)) := by
    rw [hsd, hsb]
    simp only [sub_mul, smul_mul_assoc, one_mul]
    abel
  have hrhs : a * (star b * d) + (a * star d) * b =
      td • (a * b) + tb • (a * d) - (a * (b * d) + (a * d) * b) := by
    rw [hsd, hsb]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  apply sub_eq_zero.mp
  rw [hlhs, hrhs]
  have hrearr : td • (b * a) + tb • (d * a) - ((d * b) * a + b * (d * a)) -
      (td • (a * b) + tb • (a * d) - (a * (b * d) + (a * d) * b)) =
      (td • (b * a - a * b) + tb • (d * a - a * d)) -
        ((d * b) * a + b * (d * a) - a * (b * d) - (a * d) * b) := by
    simp only [smul_sub]
    abel
  rw [hrearr, hquad, sub_self]

/-- **Schafer's characteristic-free flexibility preservation**: if `A` is flexible and carries a
scalar involution over `R`, then `Double R A γ` is flexible (with no invertibility hypothesis on
`2`). -/
instance CayleyDickson.IsFlexible.instDouble {R A : Type*} {γ : R} [CommRing R] [NonAssocRing A]
    [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsFlexible A]
    [StructurableAlgebra.IsScalarInvolution R A] : IsFlexible (Double R A γ) where
  flexible x y := by
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    obtain ⟨ta, hta⟩ := StructurableAlgebra.IsScalarInvolution.exists_trace (R := R) a
    obtain ⟨tc, htc⟩ := StructurableAlgebra.IsScalarInvolution.exists_trace (R := R) c
    have hsa : star a = ta • (1 : A) - a := eq_sub_of_add_eq' hta
    have hsc : star c = tc • (1 : A) - c := eq_sub_of_add_eq' htc
    ext
    · simp only [Double.mul_fst, Double.mul_snd, star_add, star_mul, star_star, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, smul_add]
      have hf1 : (a * c) * a = a * (c * a) := IsFlexible.flexible a c
      have hf2 : star b * (b * star c) = (star c * star b) * b :=
        flexible_star_mul_mul (R := R) b (star c)
      have hf3 : (star d * b) * a + star b * (d * a) = a * (star b * d) + (a * star d) * b :=
        flexible_double_fst_cross (R := R) a b d
      have hgamma : γ • ((star d * b) * a) + γ • (star b * (d * a)) =
          γ • (a * (star b * d)) + γ • ((a * star d) * b) := by
        rw [← smul_add, ← smul_add, hf3]
      calc
        a * c * a + γ • (star d * b * a) +
            (γ • (star b * (d * a)) + γ • (star b * (b * star c))) =
          a * c * a + (γ • (star d * b * a) + γ • (star b * (d * a))) +
            γ • (star b * (b * star c)) := by abel
        _ = a * (c * a) + (γ • (a * (star b * d)) + γ • (a * star d * b)) +
            γ • (star c * star b * b) := by rw [hf1, hgamma, hf2]
        _ = a * (c * a) + γ • (a * (star b * d)) +
            (γ • (star c * star b * b) + γ • (a * star d * b)) := by abel
    · simp only [Double.mul_fst, Double.mul_snd, star_add, StructurableAlgebra.star_smul,
        star_mul, star_star, add_mul, mul_add, mul_smul_comm]
      have hda : (d * a) * star a = (d * star a) * a := by
        simp only [hsa, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
      have hbc : b * (a * c) + (b * star c) * star a = (b * c) * a + b * (star a * star c) := by
        rw [hsa, hsc]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
        rw [smul_comm tc ta b]
        abel
      calc
        b * (a * c) + γ • (b * (star d * b)) + (d * a * star a + b * star c * star a) =
          (b * (a * c) + b * star c * star a) + d * a * star a + γ • (b * (star d * b)) := by abel
        _ = (b * c * a + b * (star a * star c)) + d * star a * a + γ • (b * (star d * b)) := by
          rw [hbc, hda]
        _ = b * c * a + d * star a * a + (b * (star a * star c) + γ • (b * (star d * b))) := by abel

end SchaferFlexibility

/-- Every parameterized Cayley–Dickson double of an algebra with scalar involution is
power-associative. -/
instance CayleyDickson.IsPowerAssociative.instDouble {R A : Type*} {γ : R} [CommRing R]
    [NonAssocRing A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [StructurableAlgebra.IsScalarInvolution R A] : IsPowerAssociative (Double R A γ) :=
  StructurableAlgebra.isPowerAssociative_of_isScalarInvolution R (Double R A γ)

end Preservation

/-! ### 5. Concrete Cayley–Dickson witnesses over `ℚ` -/

namespace CayleyDickson.Double

section RatWitnesses

/-- The complex-type double `Double ℚ ℚ (-1)` over `ℚ` is nontrivial, commutative, associative,
flexible, power-associative, and carries a scalar involution. -/
theorem rat_double_one_props :
    Nontrivial (Double ℚ ℚ (-1 : ℚ)) ∧
      Std.Commutative ((· * ·) : Double ℚ ℚ (-1 : ℚ) → Double ℚ ℚ (-1 : ℚ) → _) ∧
      Std.Associative ((· * ·) : Double ℚ ℚ (-1 : ℚ) → Double ℚ ℚ (-1 : ℚ) → _) ∧
      StructurableAlgebra.IsScalarInvolution ℚ (Double ℚ ℚ (-1 : ℚ)) ∧
      IsFlexible (Double ℚ ℚ (-1 : ℚ)) ∧
      IsPowerAssociative (Double ℚ ℚ (-1 : ℚ)) := by
  refine ⟨inferInstance, ?_, ?_, inferInstance, inferInstance, inferInstance⟩
  · exact commutative_mul_iff.mpr ⟨⟨mul_comm⟩, inferInstance⟩
  · exact associative_mul_iff.mpr ⟨⟨mul_comm⟩, ⟨mul_assoc⟩⟩

/-- The quaternion-type iterated double `Double ℚ (Double ℚ ℚ (-1)) (-1)` over `ℚ` is nontrivial,
associative, noncommutative, flexible, power-associative, and carries a scalar involution. -/
theorem rat_double_two_props :
    Nontrivial (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) ∧
      Std.Associative ((· * ·) :
        Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ) →
        Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ) → _) ∧
      ¬ Std.Commutative ((· * ·) :
        Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ) →
        Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ) → _) ∧
      StructurableAlgebra.IsScalarInvolution ℚ (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) ∧
      IsFlexible (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) ∧
      IsPowerAssociative (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) := by
  obtain ⟨_, hcomm1, hassoc1, _, _, _⟩ := rat_double_one_props
  refine ⟨inferInstance, associative_mul_iff.mpr ⟨hcomm1, hassoc1⟩, ?_,
    inferInstance, inferInstance, inferInstance⟩
  intro hcomm2
  have hstar := (commutative_mul_iff.mp hcomm2).2
  have hi : star (doublingUnit ℚ ℚ (-1 : ℚ)) = doublingUnit ℚ ℚ (-1 : ℚ) :=
    hstar.star_trivial _
  have hne := congrArg snd hi
  rw [star_snd, doublingUnit_snd] at hne
  norm_num at hne

/-- The octonion-type iterated double `Double ℚ (Double ℚ (Double ℚ ℚ (-1)) (-1)) (-1)` over `ℚ`
is nonassociative yet still flexible, power-associative, and endowed with a scalar involution. -/
theorem rat_double_three_props :
    ¬ Std.Associative ((· * ·) :
        Double ℚ (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) (-1 : ℚ) →
        Double ℚ (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) (-1 : ℚ) → _) ∧
      StructurableAlgebra.IsScalarInvolution ℚ
        (Double ℚ (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) (-1 : ℚ)) ∧
      IsFlexible (Double ℚ (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) (-1 : ℚ)) ∧
      IsPowerAssociative (Double ℚ (Double ℚ (Double ℚ ℚ (-1 : ℚ)) (-1 : ℚ)) (-1 : ℚ)) := by
  obtain ⟨_, _, hncomm2, _, _, _⟩ := rat_double_two_props
  refine ⟨fun hassoc3 ↦ hncomm2 (associative_mul_iff.mp hassoc3).1,
    inferInstance, inferInstance, inferInstance⟩

/-- Iterated parameterized doubling over `TrivialStarWrapper ℚ` at `γ = 2`: `Double ℚ
(TrivialStarWrapper ℚ) 2` carries a scalar involution, is flexible and power-associative, and
admits explicit two-sided inverses via `isTwoSidedInverse_of_mul_star_eq_smul_one`. -/
theorem rat_double_trivialStarWrapper_two_props :
    StructurableAlgebra.IsScalarInvolution ℚ (Double ℚ (PaperLib.TrivialStarWrapper ℚ) (2 : ℚ)) ∧
      IsFlexible (Double ℚ (PaperLib.TrivialStarWrapper ℚ) (2 : ℚ)) ∧
      IsPowerAssociative (Double ℚ (PaperLib.TrivialStarWrapper ℚ) (2 : ℚ)) ∧
      NonAssocRing.IsTwoSidedInverse
        (⟨1, 1⟩ : Double ℚ (PaperLib.TrivialStarWrapper ℚ) (2 : ℚ))
        (Ring.inverse (-1 : ℚ) •
          star (⟨1, 1⟩ : Double ℚ (PaperLib.TrivialStarWrapper ℚ) (2 : ℚ))) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  refine StructurableAlgebra.isTwoSidedInverse_of_mul_star_eq_smul_one (R := ℚ) ?_ (by simp)
  ext
  · simp
    norm_num
  · simp

end RatWitnesses

end CayleyDickson.Double

end -- public section

end PaperLib

