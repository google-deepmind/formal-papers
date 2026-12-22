module

public import PaperLib.Algebra.NonAssociative.FourAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Ideal
public import PaperLib.Algebra.NonAssoc.Tortkara

/-!
# Ideals, Quotients, Derived Algebras, and Metabelian $4$-Algebras

Ideal-theoretic and quotient foundations for $4$-algebras built directly on
`NonAssocAlgebra.Ideal`, `NonAssocAlgebra.squareSubmodule`, `NonAssocAlgebra.derivedSeries`, and
`NonAssocAlg.IsMetabelianAlg`: the square ideal $A^2$, the derived subalgebra, quotient
$4$-algebras, abelianization via $A / A^2$, bridge theorems for the metabelian identity
$(ab)(cd) = 0$ and its equivalence with $A^{(2)} = 0$, and explicit nontrivial metabelian and
non-metabelian $4$-algebra witnesses over $\mathbb{Q}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Derived ideal & subalgebra**: `FourAlgebra.isTwoSidedIdealSubmodule_squareSubmodule`,
  `FourAlgebra.squareIdeal`, `FourAlgebra.squareIdeal_def`,
  `FourAlgebra.toSubmodule_squareIdeal`, `FourAlgebra.mem_squareIdeal_iff`,
  `FourAlgebra.mul_mem_squareIdeal`, `FourAlgebra.squareIdeal_le_iff`,
  `FourAlgebra.derivedSubalgebra`, `FourAlgebra.derivedSubalgebra_def`,
  `FourAlgebra.mem_derivedSubalgebra_iff`, `FourAlgebra.derivedSubalgebra.instIsFourAlgebra`,
  `FourAlgebra.Ideal.instIsFourAlgebraSubtype`.
- **Quotient `4`-algebras & abelianization**: `FourAlgebra.instIsFourAlgebraQuotient`,
  `FourAlgebra.quotient_mul_eq_zero_iff_squareSubmodule_le`,
  `FourAlgebra.quotient_mul_eq_zero_iff_squareIdeal_le`,
  `FourAlgebra.quotient_squareIdeal_mul_eq_zero`,
  `FourAlgebra.isFourAlgebra_quotient_squareIdeal`,
  `FourAlgebra.quotientSquareIdealEquivAbelian`,
  `FourAlgebra.quotientSquareIdealEquivAbelian_apply`,
  `FourAlgebra.quotientSquareIdealEquivAbelian_symm_apply`,
  `FourAlgebra.squareIdeal_le_ker_of_mul_eq_zero`.
- **Metabelian `4`-algebras**: `FourAlgebra.IsMetabelianAlg.sq_sq_zero`,
  `FourAlgebra.isFourAlgebra_of_comm_of_isMetabelianAlg`,
  `FourAlgebra.isMetabelianAlg_iff_squareSubmodule_abelian`,
  `FourAlgebra.isMetabelianAlg_iff_derivedSubalgebra_mul_eq_zero`,
  `FourAlgebra.isMetabelianAlg_iff_derivedSeries_two_eq_bot`,
  `FourAlgebra.IsMetabelianAlg.isSolvable`, `FourAlgebra.isMetabelianAlg_abelianAlg`,
  `FourAlgebra.isMetabelianAlg_congr`, `FourAlgebra.IsMetabelianAlg.nonUnitalSubalgebra`,
  `FourAlgebra.IsMetabelianAlg.ideal`, `FourAlgebra.IsMetabelianAlg.quotient`,
  `FourAlgebra.isMetabelianAlg_quotient_squareIdeal`.
- **Concrete witnesses**: `FourAlgebra.nonMetabelianSixDimMul`,
  `FourAlgebra.nonMetabelianSixDimMul_apply`, `FourAlgebra.isFourAlgebra_nonMetabelianSixDim`,
  `FourAlgebra.not_isMetabelianAlg_nonMetabelianSixDim`, `FourAlgebra.metabelianTwoDimMul`,
  `FourAlgebra.metabelianTwoDimMul_apply`, `FourAlgebra.isFourAlgebra_metabelianTwoDim`,
  `FourAlgebra.isMetabelianAlg_metabelianTwoDim`, `FourAlgebra.exists_mul_ne_zero_metabelianTwoDim`.

## References

* G. Militaru, *Crossed products of 4-algebras. Applications*, arXiv:2204.09474 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace FourAlgebra

/-! ### 1. Square ideal and derived subalgebra -/

section SquareIdeal

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- The square submodule `A² = NonAssocAlgebra.squareSubmodule R A` is a two-sided `R`-algebra
ideal of `A`. -/
theorem isTwoSidedIdealSubmodule_squareSubmodule :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (NonAssocAlgebra.squareSubmodule R A) := by
  rw [← NonAssocAlgebra.lowerPower_two]
  exact NonAssocAlgebra.isTwoSidedIdealSubmodule_lowerPower R A 2

/-- The square (derived) two-sided ideal `A²` of a non-unital non-associative `R`-algebra `A`. -/
def squareIdeal : NonAssocAlgebra.Ideal R A :=
  ⟨NonAssocAlgebra.squareSubmodule R A, isTwoSidedIdealSubmodule_squareSubmodule R A⟩

/-- Definitional unfolding of `squareIdeal`. -/
theorem squareIdeal_def :
    squareIdeal R A =
      ⟨NonAssocAlgebra.squareSubmodule R A, isTwoSidedIdealSubmodule_squareSubmodule R A⟩ := by
  rfl

@[simp, grind =] theorem toSubmodule_squareIdeal :
    (squareIdeal R A).toSubmodule = NonAssocAlgebra.squareSubmodule R A := by rfl

variable {R A} in
@[simp, grind =] theorem mem_squareIdeal_iff {x : A} :
    x ∈ squareIdeal R A ↔ x ∈ NonAssocAlgebra.squareSubmodule R A := Iff.rfl

variable {R A} in
/-- Every product `x * y` belongs to `squareIdeal R A`. -/
theorem mul_mem_squareIdeal (x y : A) : x * y ∈ squareIdeal R A :=
  NonAssocAlgebra.mul_mem_squareSubmodule x y

variable {R A} in
/-- A two-sided ideal `I` contains `squareIdeal R A` iff it contains every product `x * y`. -/
theorem squareIdeal_le_iff {I : NonAssocAlgebra.Ideal R A} :
    squareIdeal R A ≤ I ↔ ∀ x y : A, x * y ∈ I := by
  rw [← NonAssocAlgebra.Ideal.toSubmodule_le_toSubmodule, toSubmodule_squareIdeal,
    NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  exact ⟨fun h x y ↦ h x Submodule.mem_top y Submodule.mem_top, fun h x _ y _ ↦ h x y⟩

/-- The derived non-unital `R`-subalgebra `A²` of `A`. -/
def derivedSubalgebra : NonUnitalSubalgebra R A :=
  (squareIdeal R A).toNonUnitalSubalgebra

/-- Definitional unfolding of `derivedSubalgebra`. -/
theorem derivedSubalgebra_def :
    derivedSubalgebra R A = (squareIdeal R A).toNonUnitalSubalgebra := by rfl

variable {R A} in
@[simp, grind =] theorem mem_derivedSubalgebra_iff {x : A} :
    x ∈ derivedSubalgebra R A ↔ x ∈ NonAssocAlgebra.squareSubmodule R A := Iff.rfl

variable {R A} in
/-- Every two-sided ideal `I` of a `4`-algebra `A` is itself a `4`-algebra. -/
instance Ideal.instIsFourAlgebraSubtype [IsFourAlgebra A] (I : NonAssocAlgebra.Ideal R A) :
    IsFourAlgebra I where
  mul_comm a b := Subtype.ext (IsFourAlgebra.mul_comm (a : A) (b : A))
  sq_sq_zero a := Subtype.ext (IsFourAlgebra.sq_sq_zero (a : A))

variable {R A} in
/-- The derived subalgebra `A²` of a `4`-algebra `A` is again a `4`-algebra. -/
instance derivedSubalgebra.instIsFourAlgebra [IsFourAlgebra A] :
    IsFourAlgebra (derivedSubalgebra R A) :=
  NonUnitalSubalgebra.instIsFourAlgebra (derivedSubalgebra R A)

end SquareIdeal

/-! ### 2. Quotient `4`-algebras and abelianization -/

section QuotientFourAlgebra

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The quotient `A ⧸ I` of a `4`-algebra `A` by any two-sided ideal `I` is a `4`-algebra. -/
instance instIsFourAlgebraQuotient [IsFourAlgebra A] (I : NonAssocAlgebra.Ideal R A) :
    IsFourAlgebra (A ⧸ I) where
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective x
    obtain ⟨b, rfl⟩ := I.mkQ_surjective y
    rw [← map_mul, ← map_mul, IsFourAlgebra.mul_comm]
  sq_sq_zero x := by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective x
    rw [← map_mul, ← map_mul, IsFourAlgebra.sq_sq_zero, map_zero]

/-- The quotient `A ⧸ I` has zero multiplication iff `NonAssocAlgebra.squareSubmodule R A ≤ I`. -/
theorem quotient_mul_eq_zero_iff_squareSubmodule_le (I : NonAssocAlgebra.Ideal R A) :
    (∀ x y : A ⧸ I, x * y = 0) ↔ NonAssocAlgebra.squareSubmodule R A ≤ I.toSubmodule := by
  rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  refine ⟨fun h a _ b _ ↦ ?_, fun h x y ↦ ?_⟩
  · exact NonAssocAlgebra.Ideal.mem_toSubmodule.mpr
      (NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mp (by rw [map_mul]; exact h (I.mkQ a) (I.mkQ b)))
  · obtain ⟨a, rfl⟩ := I.mkQ_surjective x
    obtain ⟨b, rfl⟩ := I.mkQ_surjective y
    rw [← map_mul, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff]
    exact NonAssocAlgebra.Ideal.mem_toSubmodule.mp (h a Submodule.mem_top b Submodule.mem_top)

/-- The quotient `A ⧸ I` has zero multiplication iff `squareIdeal R A ≤ I`. -/
theorem quotient_mul_eq_zero_iff_squareIdeal_le (I : NonAssocAlgebra.Ideal R A) :
    (∀ x y : A ⧸ I, x * y = 0) ↔ squareIdeal R A ≤ I := by
  rw [quotient_mul_eq_zero_iff_squareSubmodule_le, ← toSubmodule_squareIdeal,
    NonAssocAlgebra.Ideal.toSubmodule_le_toSubmodule]

/-- Multiplication in the abelianization quotient `A ⧸ squareIdeal R A` vanishes identically. -/
@[simp, grind =] theorem quotient_squareIdeal_mul_eq_zero (x y : A ⧸ squareIdeal R A) :
    x * y = 0 :=
  (quotient_mul_eq_zero_iff_squareIdeal_le (squareIdeal R A)).mpr le_rfl x y

/-- The quotient `A ⧸ squareIdeal R A` of any non-unital non-associative ring is an abelian
`4`-algebra. -/
theorem isFourAlgebra_quotient_squareIdeal : IsFourAlgebra (A ⧸ squareIdeal R A) where
  mul_comm x y := by rw [quotient_squareIdeal_mul_eq_zero, quotient_squareIdeal_mul_eq_zero]
  sq_sq_zero x := quotient_squareIdeal_mul_eq_zero (x * x) (x * x)

/-- Any non-unital `R`-algebra homomorphism into a zero-multiplication algebra vanishes on
`squareIdeal R A` (and hence factors through `(squareIdeal R A).liftQ`). -/
theorem squareIdeal_le_ker_of_mul_eq_zero {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    (f : A →ₙₐ[R] B) (hB : ∀ x y : B, x * y = 0) :
    squareIdeal R A ≤ NonAssocAlgebra.Ideal.ker f := by
  rw [squareIdeal_le_iff]
  intro x y
  rw [NonAssocAlgebra.Ideal.mem_ker, map_mul]
  exact hB (f x) (f y)

end QuotientFourAlgebra

section QuotientAbelianization

/-- Canonical non-unital `R`-algebra equivalence identifying `A ⧸ squareIdeal R A` with the
abelian `4`-algebra on the quotient `R`-module `A ⧸ (squareIdeal R A).toSubmodule`. -/
def quotientSquareIdealEquivAbelian (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] :
    (A ⧸ squareIdeal R A) ≃ₙₐ[R] AbelianAlg (A ⧸ (squareIdeal R A).toSubmodule) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    change (x * y : A ⧸ squareIdeal R A) = (0 : A ⧸ (squareIdeal R A).toSubmodule)
    exact quotient_squareIdeal_mul_eq_zero x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem quotientSquareIdealEquivAbelian_apply {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (x : A ⧸ squareIdeal R A) :
    quotientSquareIdealEquivAbelian R A x = x := by rfl

@[simp, grind =] theorem quotientSquareIdealEquivAbelian_symm_apply {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A]
    (x : AbelianAlg (A ⧸ (squareIdeal R A).toSubmodule)) :
    (quotientSquareIdealEquivAbelian R A).symm x = x := by rfl

end QuotientAbelianization

/-! ### 3. Metabelian algebras and solvability -/

section Metabelian

open NonAssocAlg (IsMetabelianAlg isMetabelianAlg_iff)

/-- Every metabelian magma satisfies `(a * a) * (a * a) = 0`. -/
theorem IsMetabelianAlg.sq_sq_zero {A : Type*} [Mul A] [Zero A] (h : IsMetabelianAlg A)
    (a : A) : (a * a) * (a * a) = 0 :=
  h a a a a

/-- Every commutative metabelian non-unital non-associative semiring is a `4`-algebra. -/
theorem isFourAlgebra_of_comm_of_isMetabelianAlg {A : Type*} [NonUnitalNonAssocSemiring A]
    (hcomm : ∀ a b : A, a * b = b * a) (hmet : IsMetabelianAlg A) : IsFourAlgebra A :=
  IsFourAlgebra.of_comm_sq_sq_zero hcomm (IsMetabelianAlg.sq_sq_zero hmet)

/-- An `R`-algebra `A` is metabelian iff its square submodule `A²` has zero multiplication. -/
theorem isMetabelianAlg_iff_squareSubmodule_abelian (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsMetabelianAlg A ↔
      ∀ x ∈ NonAssocAlgebra.squareSubmodule R A,
        ∀ y ∈ NonAssocAlgebra.squareSubmodule R A, x * y = 0 := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h a b c d ↦ ?_⟩
  · have hleft : ∀ c d : A, x * (c * d) = 0 := by
      intro c d
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, _, b, _, rfl⟩
        exact h a b c d
      | zero => exact zero_mul (c * d)
      | add u v _ _ hu hv => rw [add_mul, hu, hv, add_zero]
      | smul r u _ hu => rw [smul_mul_assoc, hu, smul_zero]
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨c, _, d, _, rfl⟩
      exact hleft c d
    | zero => exact mul_zero x
    | add u v _ _ hu hv => rw [mul_add, hu, hv, add_zero]
    | smul r u _ hu => rw [mul_smul_comm, hu, smul_zero]
  · exact h (a * b) (NonAssocAlgebra.mul_mem_squareSubmodule a b)
      (c * d) (NonAssocAlgebra.mul_mem_squareSubmodule c d)

/-- An `R`-algebra `A` is metabelian iff its derived subalgebra `derivedSubalgebra R A` has zero
multiplication. -/
theorem isMetabelianAlg_iff_derivedSubalgebra_mul_eq_zero (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsMetabelianAlg A ↔ ∀ x y : derivedSubalgebra R A, x * y = 0 := by
  rw [isMetabelianAlg_iff_squareSubmodule_abelian R A]
  refine ⟨fun h x y ↦ Subtype.ext (h x.val x.property y.val y.property), fun h x hx y hy ↦ ?_⟩
  exact congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩)

/-- An `R`-algebra `A` is metabelian iff its second derived submodule `A^{(2)}` vanishes. -/
theorem isMetabelianAlg_iff_derivedSeries_two_eq_bot (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsMetabelianAlg A ↔ NonAssocAlgebra.derivedSeries R A 2 = ⊥ := by
  rw [isMetabelianAlg_iff_squareSubmodule_abelian R A, NonAssocAlgebra.derivedSeries_succ,
    NonAssocAlgebra.derivedSeries_one, ← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  simp only [Submodule.mem_bot]

/-- Every metabelian `R`-algebra is solvable (of derived length at most `2`). -/
theorem IsMetabelianAlg.isSolvable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (h : IsMetabelianAlg A) :
    NonAssocAlgebra.IsSolvable R A :=
  ⟨2, (isMetabelianAlg_iff_derivedSeries_two_eq_bot R A).mp h⟩

/-- Every abelian algebra `AbelianAlg V` is metabelian. -/
theorem isMetabelianAlg_abelianAlg (V : Type*) [AddCommMonoid V] :
    IsMetabelianAlg (AbelianAlg V) :=
  fun _ _ _ _ ↦ rfl

/-- Metabelianity is invariant under non-unital algebra equivalence. -/
theorem isMetabelianAlg_congr {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    IsMetabelianAlg A ↔ IsMetabelianAlg B := by
  simp only [isMetabelianAlg_iff]
  refine ⟨fun h a b c d ↦ ?_, fun h a b c d ↦ e.injective ?_⟩
  · simpa [map_mul, map_zero, e.apply_symm_apply] using
      congrArg e (h (e.symm a) (e.symm b) (e.symm c) (e.symm d))
  · simpa [map_mul, map_zero] using h (e a) (e b) (e c) (e d)

/-- Every non-unital subalgebra of a metabelian algebra is metabelian. -/
theorem IsMetabelianAlg.nonUnitalSubalgebra {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : IsMetabelianAlg A)
    (S : NonUnitalSubalgebra R A) : IsMetabelianAlg S :=
  fun a b c d ↦ Subtype.ext (h a.val b.val c.val d.val)

/-- Every two-sided ideal of a metabelian algebra is metabelian. -/
theorem IsMetabelianAlg.ideal {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (h : IsMetabelianAlg A) (I : NonAssocAlgebra.Ideal R A) : IsMetabelianAlg I :=
  fun a b c d ↦ Subtype.ext (h a.val b.val c.val d.val)

/-- Every quotient `A ⧸ I` of a metabelian algebra is metabelian. -/
theorem IsMetabelianAlg.quotient {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (h : IsMetabelianAlg A) (I : NonAssocAlgebra.Ideal R A) :
    IsMetabelianAlg (A ⧸ I) := by
  intro x y z w
  obtain ⟨a, rfl⟩ := I.mkQ_surjective x
  obtain ⟨b, rfl⟩ := I.mkQ_surjective y
  obtain ⟨c, rfl⟩ := I.mkQ_surjective z
  obtain ⟨d, rfl⟩ := I.mkQ_surjective w
  rw [← map_mul, ← map_mul, ← map_mul, h a b c d, map_zero]

/-- The abelianization quotient `A ⧸ squareIdeal R A` of any non-associative ring is metabelian. -/
theorem isMetabelianAlg_quotient_squareIdeal (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : IsMetabelianAlg (A ⧸ squareIdeal R A) :=
  fun _ _ _ _ ↦ quotient_squareIdeal_mul_eq_zero _ _

end Metabelian

/-! ### 4. Concrete nontrivial positive and negative witnesses -/

section ConcreteWitnesses

open NonAssocAlg (IsMetabelianAlg)

private def nonMetabelianSixDimFun (x y : Fin 6 → ℚ) : Fin 6 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => x 0 * y 0
  | 3 => x 1 * y 1
  | 4 => x 0 * y 1 + x 1 * y 0
  | 5 => x 2 * y 3 + x 3 * y 2 - (1 / 2 : ℚ) * (x 4 * y 4)

/-- Bilinear multiplication on `Fin 6 → ℚ` with basis products `e₀² = e₂`, `e₁² = e₃`,
`e₀ e₁ = e₁ e₀ = e₄`, `e₂ e₃ = e₃ e₂ = e₅`, and `e₄² = -(1/2) e₅`, all other products zero.
This defines a `6`-dimensional non-metabelian `4`-algebra over `ℚ`. -/
def nonMetabelianSixDimMul :
    (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) :=
  LinearMap.mk₂ ℚ nonMetabelianSixDimFun
    (fun x₁ x₂ y ↦ by
      ext i; fin_cases i
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun, add_mul]
      · simp [nonMetabelianSixDimFun, add_mul]
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring)
    (fun r x y ↦ by
      ext i; fin_cases i
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring)
    (fun x y₁ y₂ ↦ by
      ext i; fin_cases i
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun, mul_add]
      · simp [nonMetabelianSixDimFun, mul_add]
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring)
    (fun r x y ↦ by
      ext i; fin_cases i
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun]
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring
      · simp [nonMetabelianSixDimFun]; ring)

@[simp, grind =] theorem nonMetabelianSixDimMul_apply (x y : Fin 6 → ℚ) :
    nonMetabelianSixDimMul x y =
      ![0, 0, x 0 * y 0, x 1 * y 1, x 0 * y 1 + x 1 * y 0,
        x 2 * y 3 + x 3 * y 2 - (1 / 2 : ℚ) * (x 4 * y 4)] := by
  ext i; fin_cases i <;> rfl

/-- The `6`-dimensional rational algebra `LinearMap.BilinAlg nonMetabelianSixDimMul` is a
`4`-algebra. -/
theorem isFourAlgebra_nonMetabelianSixDim :
    IsFourAlgebra (LinearMap.BilinAlg nonMetabelianSixDimMul) := by
  rw [isFourAlgebra_bilinAlg_iff, isFourAlgMul_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · ext i; fin_cases i
    · rfl
    · rfl
    · simp; ring
    · simp; ring
    · simp; ring
    · simp; ring
  · ext i; fin_cases i
    · rfl
    · rfl
    · simp
    · simp
    · simp
    · simp; ring

/-- Negative witness for `IsMetabelianAlg`: the `6`-dimensional `4`-algebra
`LinearMap.BilinAlg nonMetabelianSixDimMul` is not metabelian, since
`(e₀ * e₀) * (e₁ * e₁) = e₅ ≠ 0`. -/
theorem not_isMetabelianAlg_nonMetabelianSixDim :
    ¬ IsMetabelianAlg (LinearMap.BilinAlg nonMetabelianSixDimMul) := fun h ↦ by
  have h01 := h ⟨![1, 0, 0, 0, 0, 0]⟩ ⟨![1, 0, 0, 0, 0, 0]⟩
    ⟨![0, 1, 0, 0, 0, 0]⟩ ⟨![0, 1, 0, 0, 0, 0]⟩
  have h5 := congrFun (congrArg LinearMap.BilinAlg.val h01) 5
  simp at h5

/-- Bilinear multiplication on `Fin 2 → ℚ` given by `e₀² = e₁` and all other basis products zero.
This defines a nontrivial metabelian `4`-algebra over `ℚ` with nonzero multiplication. -/
def metabelianTwoDimMul :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x :=
    { toFun := fun y ↦ ![0, x 0 * y 0]
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring
  map_smul' r x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring

@[simp, grind =] theorem metabelianTwoDimMul_apply (x y : Fin 2 → ℚ) :
    metabelianTwoDimMul x y = ![0, x 0 * y 0] := by rfl

/-- Positive witness for `IsMetabelianAlg`: `LinearMap.BilinAlg metabelianTwoDimMul` is
metabelian. -/
theorem isMetabelianAlg_metabelianTwoDim :
    IsMetabelianAlg (LinearMap.BilinAlg metabelianTwoDimMul) := by
  intro a b c d
  ext i
  fin_cases i <;> simp

/-- `LinearMap.BilinAlg metabelianTwoDimMul` is a `4`-algebra. -/
theorem isFourAlgebra_metabelianTwoDim :
    IsFourAlgebra (LinearMap.BilinAlg metabelianTwoDimMul) :=
  isFourAlgebra_of_comm_of_isMetabelianAlg
    (fun a b ↦ by ext i; fin_cases i <;> simp; ring)
    isMetabelianAlg_metabelianTwoDim

/-- `LinearMap.BilinAlg metabelianTwoDimMul` has nonzero multiplication (`e₀ * e₀ = e₁ ≠ 0`). -/
theorem exists_mul_ne_zero_metabelianTwoDim :
    ∃ x y : LinearMap.BilinAlg metabelianTwoDimMul, x * y ≠ 0 := by
  refine ⟨⟨![1, 0]⟩, ⟨![1, 0]⟩, fun h ↦ ?_⟩
  have h1 := congrFun (congrArg LinearMap.BilinAlg.val h) 1
  simp at h1

end ConcreteWitnesses

end FourAlgebra
