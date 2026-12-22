module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Binary Lie Algebras, Modules, Ideals, and Binary Lie Superalgebras

Foundational theory of binary Lie algebras, binary Lie modules via split null extensions,
non-associative two-sided ideals, derived and solvable normal series, and binary Lie superalgebras
over arbitrary commutative rings:

1. **The binary Lie identity (`sblExpr`) and `IsBinaryLieAlgebra`**: the four-variable Koszul-signed
   expression `sblExpr`, its multilinearity, `IsBinaryLieAlgebra`, Gainov's identity when `2` is
   invertible, and the bridge from `LieRing` (`CommutatorRing`).
2. **Non-associative ideals, derived series, solvable normal series, and quotients**:
   `IsTwoSidedIdeal`, `mulSubmodule`, `derivedSeries`, `IsSolvable`, `IsAbelianSubmodule`,
   `HasSolvableNormalSeries`, `quotientNonUnitalNonAssocRing`, inheritance of `IsBinaryLieAlgebra`
   and `IsSolvable`, and pullback of solvable normal series.
3. **Split null extensions and binary Lie modules**: `SplitNullExt`, `IsBinaryLieModule`,
   `IsActionInvariant`, `quotAction`, `IsBinaryLieModule.quotient`, `IsIrreducibleModule`, and
   `exists_maximal_invariant_submodule`.
4. **Binary Lie superalgebras, graded ideals, Lie bridges, and even-odd modules**:
   `IsBinaryLieSuperalgebra`, parity skew-symmetry and eight-term expansions, `IsGradedIdeal`,
   `isGradedIdeal_sup_iff`, `IsSimpleSuperalgebra`, `IsLieSuperalgebra` with bridges to
   `LieSuperalgebra` and `IsBinaryLieSuperalgebra`, and the even binary Lie algebra / odd binary
   Lie module (`instIsBinaryLieAlgebraEvenPart`, `evenAct`, `isBinaryLieModule_evenAct`).

## Main declarations

- `BinaryLie.sblExpr`, `BinaryLie.IsBinaryLieAlgebra`, `BinaryLie.gainov_identity`,
  `BinaryLie.instIsBinaryLieAlgebraCommutatorRing`
- `BinaryLie.IsTwoSidedIdeal`, `BinaryLie.mulSubmodule`, `BinaryLie.derivedSeries`,
  `BinaryLie.IsSolvable`, `BinaryLie.IsAbelianSubmodule`, `BinaryLie.HasSolvableNormalSeries`,
  `BinaryLie.quotientNonUnitalNonAssocRing`, `BinaryLie.hasSolvableNormalSeries_of_quotient`
- `BinaryLie.SplitNullExt`, `BinaryLie.IsBinaryLieModule`, `BinaryLie.IsActionInvariant`,
  `BinaryLie.quotAction`, `BinaryLie.IsBinaryLieModule.quotient`,
  `BinaryLie.IsIrreducibleModule`, `BinaryLie.exists_maximal_invariant_submodule`
- `BinaryLie.IsBinaryLieSuperalgebra`, `BinaryLie.IsGradedIdeal`,
  `BinaryLie.isGradedIdeal_sup_iff`, `BinaryLie.IsSimpleSuperalgebra`,
  `BinaryLie.IsLieSuperalgebra`, `BinaryLie.IsLieSuperalgebra.toLieSuperalgebra`,
  `BinaryLie.IsLieSuperalgebra.toIsBinaryLieSuperalgebra`
- `BinaryLie.instIsBinaryLieAlgebraEvenPart`, `BinaryLie.evenAct`,
  `BinaryLie.isBinaryLieModule_evenAct`

## References

* Renato Fehlberg Júnior, Ivan Kaygorodov, *On the Kantor product, II*, arXiv:2201.00174 (2022)
  (source licensed under CC0 1.0).
-/

@[expose] public section

namespace BinaryLie

open Superalgebra

/-! ### 1. The four-variable binary Lie expression `sblExpr` -/

/-- The four-variable Koszul-signed binary Lie expression `SBL(x, y, z, t)` with parities
`i, j, k, l : ZMod 2`. -/
def sblExpr {S : Type*} [AddCommGroup S] [Mul S] (i j k l : ZMod 2) (x y z t : S) : S :=
  ((x * y) * z) * t - x * (y * (z * t)) +
    koszulSign i j • (y * ((x * z) * t) + y * (x * (z * t)) - (y * (x * z)) * t) +
    koszulSign k l • (x * ((y * t) * z) - ((x * y) * t) * z - (x * (y * t)) * z)

/-- Definitional unfolding of `sblExpr`. -/
theorem sblExpr_def {S : Type*} [AddCommGroup S] [Mul S] (i j k l : ZMod 2) :
    sblExpr (S := S) i j k l = fun x y z t ↦
      ((x * y) * z) * t - x * (y * (z * t)) +
        koszulSign i j • (y * ((x * z) * t) + y * (x * (z * t)) - (y * (x * z)) * t) +
        koszulSign k l • (x * ((y * t) * z) - ((x * y) * t) * z - (x * (y * t)) * z) := rfl

/-- Evaluation formula for `sblExpr`. -/
theorem sblExpr_apply {S : Type*} [AddCommGroup S] [Mul S] (i j k l : ZMod 2) (x y z t : S) :
    sblExpr i j k l x y z t =
      ((x * y) * z) * t - x * (y * (z * t)) +
        koszulSign i j • (y * ((x * z) * t) + y * (x * (z * t)) - (y * (x * z)) * t) +
        koszulSign k l • (x * ((y * t) * z) - ((x * y) * t) * z - (x * (y * t)) * z) := rfl

section SblMultilinear
variable {R S : Type*} [NonUnitalNonAssocRing S]

@[simp, grind =] theorem sblExpr_zero_1 (i j k l : ZMod 2) (y z t : S) :
    sblExpr i j k l 0 y z t = 0 := by simp [sblExpr_apply]

@[simp, grind =] theorem sblExpr_zero_2 (i j k l : ZMod 2) (x z t : S) :
    sblExpr i j k l x 0 z t = 0 := by simp [sblExpr_apply]

@[simp, grind =] theorem sblExpr_zero_3 (i j k l : ZMod 2) (x y t : S) :
    sblExpr i j k l x y 0 t = 0 := by simp [sblExpr_apply]

@[simp, grind =] theorem sblExpr_zero_4 (i j k l : ZMod 2) (x y z : S) :
    sblExpr i j k l x y z 0 = 0 := by simp [sblExpr_apply]

theorem sblExpr_add_1 (i j k l : ZMod 2) (x₁ x₂ y z t : S) :
    sblExpr i j k l (x₁ + x₂) y z t =
      sblExpr i j k l x₁ y z t + sblExpr i j k l x₂ y z t := by
  simp only [sblExpr_apply, add_mul, mul_add, smul_add, smul_sub]; abel

theorem sblExpr_add_2 (i j k l : ZMod 2) (x y₁ y₂ z t : S) :
    sblExpr i j k l x (y₁ + y₂) z t =
      sblExpr i j k l x y₁ z t + sblExpr i j k l x y₂ z t := by
  simp only [sblExpr_apply, add_mul, mul_add, smul_add, smul_sub]; abel

theorem sblExpr_add_3 (i j k l : ZMod 2) (x y z₁ z₂ t : S) :
    sblExpr i j k l x y (z₁ + z₂) t =
      sblExpr i j k l x y z₁ t + sblExpr i j k l x y z₂ t := by
  simp only [sblExpr_apply, add_mul, mul_add, smul_add, smul_sub]; abel

theorem sblExpr_add_4 (i j k l : ZMod 2) (x y z t₁ t₂ : S) :
    sblExpr i j k l x y z (t₁ + t₂) =
      sblExpr i j k l x y z t₁ + sblExpr i j k l x y z t₂ := by
  simp only [sblExpr_apply, add_mul, mul_add, smul_add, smul_sub]; abel

@[simp, grind =] theorem sblExpr_neg_1 (i j k l : ZMod 2) (x y z t : S) :
    sblExpr i j k l (-x) y z t = -sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, neg_mul, mul_neg, smul_add, smul_sub, smul_neg]; abel

@[simp, grind =] theorem sblExpr_neg_2 (i j k l : ZMod 2) (x y z t : S) :
    sblExpr i j k l x (-y) z t = -sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, neg_mul, mul_neg, smul_add, smul_sub, smul_neg]; abel

@[simp, grind =] theorem sblExpr_neg_3 (i j k l : ZMod 2) (x y z t : S) :
    sblExpr i j k l x y (-z) t = -sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, neg_mul, mul_neg, smul_add, smul_sub, smul_neg]; abel

@[simp, grind =] theorem sblExpr_neg_4 (i j k l : ZMod 2) (x y z t : S) :
    sblExpr i j k l x y z (-t) = -sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, neg_mul, mul_neg, smul_add, smul_sub, smul_neg]; abel

private lemma units_smul_comm_smul [Semiring R] [Module R S] (u : ℤˣ) (r : R) (x : S) :
    u • (r • x) = r • (u • x) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

section Smul
variable [Semiring R] [Module R S] [IsScalarTower R S S] [SMulCommClass R S S]

@[simp, grind =] theorem sblExpr_smul_1 (i j k l : ZMod 2) (r : R) (x y z t : S) :
    sblExpr i j k l (r • x) y z t = r • sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, units_smul_comm_smul]

@[simp, grind =] theorem sblExpr_smul_2 (i j k l : ZMod 2) (r : R) (x y z t : S) :
    sblExpr i j k l x (r • y) z t = r • sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, units_smul_comm_smul]

@[simp, grind =] theorem sblExpr_smul_3 (i j k l : ZMod 2) (r : R) (x y z t : S) :
    sblExpr i j k l x y (r • z) t = r • sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, units_smul_comm_smul]

@[simp, grind =] theorem sblExpr_smul_4 (i j k l : ZMod 2) (r : R) (x y z t : S) :
    sblExpr i j k l x y z (r • t) = r • sblExpr i j k l x y z t := by
  simp only [sblExpr_apply, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, units_smul_comm_smul]
end Smul
end SblMultilinear

/-! ### 2. Binary Lie algebras, Gainov's identity, and Lie ring bridge -/

/-- A non-unital non-associative ring `L` is a *binary Lie algebra* (or binary Lie ring) if its
multiplication is skew-symmetric and satisfies `sblExpr 0 0 0 0 x y z t = 0`. -/
class IsBinaryLieAlgebra (L : Type*) [NonUnitalNonAssocRing L] : Prop where
  /-- Skew-symmetry `x * y = -(y * x)`. -/
  mul_skew : ∀ x y : L, x * y = -(y * x)
  /-- Gainov's linearized binary Lie identity `sblExpr 0 0 0 0 x y z t = 0`. -/
  sbl_eq_zero : ∀ x y z t : L, sblExpr 0 0 0 0 x y z t = 0

@[simp, grind =] theorem isBinaryLieAlgebra_iff {L : Type*} [NonUnitalNonAssocRing L] :
    IsBinaryLieAlgebra L ↔
      (∀ x y : L, x * y = -(y * x)) ∧ (∀ x y z t : L, sblExpr 0 0 0 0 x y z t = 0) :=
  ⟨fun h ↦ ⟨h.mul_skew, h.sbl_eq_zero⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

section BinaryLieAlgebraBasic
variable {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]

/-- When `2` is invertible in `R`, every element of a binary Lie `R`-algebra satisfies
`x * x = 0`. -/
theorem mul_self_eq_zero {R : Type*} [Semiring R] [Invertible (2 : R)] [Module R L] (x : L) :
    x * x = 0 := by
  have h2 : (2 : R) • (x * x) = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [IsBinaryLieAlgebra.mul_skew x x]
    exact add_neg_cancel _
  rw [← one_smul R (x * x), ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]

/-- Gainov's two-variable binary Lie identity `((x * y) * y) * x + ((y * x) * x) * y = 0`. -/
theorem gainov_identity {R : Type*} [Semiring R] [Invertible (2 : R)] [Module R L] (x y : L) :
    ((x * y) * y) * x + ((y * x) * x) * y = 0 := by
  have h := IsBinaryLieAlgebra.sbl_eq_zero x y y x
  simp only [sblExpr_apply, koszulSign_zero_left, one_smul] at h
  have hxy : y * x = -(x * y) := IsBinaryLieAlgebra.mul_skew y x
  have hA : x * (y * (y * x)) = -(((x * y) * y) * x) := by
    rw [hxy, mul_neg, IsBinaryLieAlgebra.mul_skew y (x * y), neg_neg,
      IsBinaryLieAlgebra.mul_skew x ((x * y) * y)]
  have hB : y * ((x * y) * x) = ((y * x) * x) * y := by
    rw [IsBinaryLieAlgebra.mul_skew y ((x * y) * x), IsBinaryLieAlgebra.mul_skew x y, neg_mul,
      neg_mul, neg_neg]
  have hC : y * (x * (y * x)) = ((y * x) * x) * y := by
    rw [IsBinaryLieAlgebra.mul_skew x (y * x), mul_neg,
      IsBinaryLieAlgebra.mul_skew y ((y * x) * x), neg_neg]
  have hD : (y * (x * y)) * x = -(((x * y) * y) * x) := by
    rw [IsBinaryLieAlgebra.mul_skew y (x * y), neg_mul]
  have hE : x * ((y * x) * y) = ((x * y) * y) * x := by
    rw [IsBinaryLieAlgebra.mul_skew x ((y * x) * y), hxy, neg_mul, neg_mul, neg_neg]
  have hF : ((x * y) * x) * y = -(((y * x) * x) * y) := by
    rw [IsBinaryLieAlgebra.mul_skew x y, neg_mul, neg_mul]
  have hG : (x * (y * x)) * y = -(((y * x) * x) * y) := by
    rw [IsBinaryLieAlgebra.mul_skew x (y * x), neg_mul]
  rw [hA, hB, hC, hD, hE, hF, hG] at h
  set s : L := ((x * y) * y) * x + ((y * x) * x) * y
  have h4 : (2 : R) • ((2 : R) • s) = 0 := by
    rw [two_smul, two_smul]; convert h using 1; dsimp [s]; abel
  have h2 : (2 : R) • s = 0 := by
    rw [← one_smul R ((2 : R) • s), ← invOf_mul_self (2 : R), mul_smul, h4, smul_zero]
  rw [← one_smul R s, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]
end BinaryLieAlgebraBasic

/-- Every `LieRing` (viewed as `CommutatorRing L`) is a binary Lie algebra. -/
instance instIsBinaryLieAlgebraCommutatorRing {L : Type*} [LieRing L] :
    IsBinaryLieAlgebra (CommutatorRing L) where
  mul_skew x y := (lie_skew (L := L) x y).symm
  sbl_eq_zero x y z t := by
    change ⁅⁅⁅x, y⁆, z⁆, t⁆ - ⁅x, ⁅y, ⁅z, t⁆⁆⁆ +
        koszulSign 0 0 • (⁅y, ⁅⁅x, z⁆, t⁆⁆ + ⁅y, ⁅x, ⁅z, t⁆⁆⁆ - ⁅⁅y, ⁅x, z⁆⁆, t⁆) +
        koszulSign 0 0 • (⁅x, ⁅⁅y, t⁆, z⁆⁆ - ⁅⁅⁅x, y⁆, t⁆, z⁆ - ⁅⁅x, ⁅y, t⁆⁆, z⁆) = 0
    simp only [koszulSign_zero_left, one_smul]
    rw [leibniz_lie x y ⁅z, t⁆, leibniz_lie ⁅x, y⁆ z t, leibniz_lie y ⁅x, z⁆ t,
      leibniz_lie x ⁅y, t⁆ z, (lie_skew z ⁅⁅x, y⁆, t⁆).symm, (lie_skew ⁅y, t⁆ ⁅x, z⁆).symm]
    abel

/-! ### 3. Non-associative ideals, derived series, solvable normal series, and quotients -/

section NonAssocIdeals
variable (R : Type*) {L : Type*} [Semiring R] [NonUnitalNonAssocRing L] [Module R L]

/-- An `R`-submodule `I ≤ L` is a *two-sided ideal* if it is closed under left and right
multiplication by `L`. -/
def IsTwoSidedIdeal (I : Submodule R L) : Prop :=
  (∀ a : L, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : L, x * a ∈ I)

theorem isTwoSidedIdeal_def (I : Submodule R L) :
    IsTwoSidedIdeal R I =
      ((∀ a : L, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : L, x * a ∈ I)) := rfl

@[simp, grind =] theorem isTwoSidedIdeal_iff {I : Submodule R L} :
    IsTwoSidedIdeal R I ↔
      (∀ a : L, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : L, x * a ∈ I) := Iff.rfl

theorem isTwoSidedIdeal_bot : IsTwoSidedIdeal R (⊥ : Submodule R L) :=
  ⟨fun _ _ hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, mul_zero],
   fun _ hx _ ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, zero_mul]⟩

theorem isTwoSidedIdeal_top : IsTwoSidedIdeal R (⊤ : Submodule R L) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- Preimage of a two-sided ideal along a multiplicative linear map is a two-sided ideal. -/
theorem IsTwoSidedIdeal.comap {L' : Type*} [NonUnitalNonAssocRing L'] [Module R L']
    {f : L →ₗ[R] L'} (hf : ∀ x y : L, f (x * y) = f x * f y)
    {J : Submodule R L'} (hJ : IsTwoSidedIdeal R J) : IsTwoSidedIdeal R (J.comap f) :=
  ⟨fun a x hx ↦ by change f (a * x) ∈ J; rw [hf]; exact hJ.1 (f a) (f x) hx,
   fun x hx a ↦ by change f (x * a) ∈ J; rw [hf]; exact hJ.2 (f x) hx (f a)⟩

/-- Image of a two-sided ideal under a surjective multiplicative linear map is a two-sided ideal. -/
theorem IsTwoSidedIdeal.map {L' : Type*} [NonUnitalNonAssocRing L'] [Module R L']
    {f : L →ₗ[R] L'} (hf : ∀ x y : L, f (x * y) = f x * f y) (hsurj : Function.Surjective f)
    {I : Submodule R L} (hI : IsTwoSidedIdeal R I) : IsTwoSidedIdeal R (I.map f) := by
  refine ⟨fun a y hy ↦ ?_, fun y hy a ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := hsurj a; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨b * x, hI.1 b x hx, hf b x⟩
  · obtain ⟨b, rfl⟩ := hsurj a; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x * b, hI.2 x hx b, hf x b⟩
end NonAssocIdeals

section MulSubmodule
variable {R L : Type*} [Semiring R] [NonUnitalNonAssocRing L] [Module R L]

/-- The product submodule `I * J` spanned over `R` by all products `x * y` (`x ∈ I`, `y ∈ J`). -/
def mulSubmodule (I J : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ x ∈ I, ∃ y ∈ J, x * y = z}

theorem mulSubmodule_def (I J : Submodule R L) :
    mulSubmodule I J = Submodule.span R {z | ∃ x ∈ I, ∃ y ∈ J, x * y = z} := rfl

/-- Product of elements of `I` and `J` belongs to `mulSubmodule I J`. -/
theorem mul_mem_mulSubmodule {I J : Submodule R L} {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ mulSubmodule I J := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

@[simp, grind =] theorem mulSubmodule_le_iff {I J K : Submodule R L} :
    mulSubmodule I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K := by
  rw [mulSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

/-- Monotonicity of `mulSubmodule` in both arguments. -/
theorem mulSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R L} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    mulSubmodule I₁ J₁ ≤ mulSubmodule I₂ J₂ :=
  mulSubmodule_le_iff.mpr fun _ hx _ hy ↦ mul_mem_mulSubmodule (hI hx) (hJ hy)

/-- If `I` is a two-sided ideal, then `I * J ≤ I`. -/
theorem mulSubmodule_le_left_of_isTwoSidedIdeal {I J : Submodule R L} (hI : IsTwoSidedIdeal R I) :
    mulSubmodule I J ≤ I := mulSubmodule_le_iff.mpr fun x hx y _ ↦ hI.2 x hx y

/-- If `J` is a two-sided ideal, then `I * J ≤ J`. -/
theorem mulSubmodule_le_right_of_isTwoSidedIdeal {I J : Submodule R L} (hJ : IsTwoSidedIdeal R J) :
    mulSubmodule I J ≤ J := mulSubmodule_le_iff.mpr fun x _ y hy ↦ hJ.1 x y hy

/-- A submodule `I ≤ L` is *abelian* if `x * y = 0` for all `x, y ∈ I`. -/
def IsAbelianSubmodule (I : Submodule R L) : Prop := ∀ x ∈ I, ∀ y ∈ I, x * y = 0

theorem isAbelianSubmodule_def (I : Submodule R L) :
    IsAbelianSubmodule I = (∀ x ∈ I, ∀ y ∈ I, x * y = 0) := rfl

@[simp, grind =] theorem isAbelianSubmodule_iff {I : Submodule R L} :
    IsAbelianSubmodule I ↔ ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := Iff.rfl

theorem isAbelianSubmodule_iff_mulSubmodule_eq_bot {I : Submodule R L} :
    IsAbelianSubmodule I ↔ mulSubmodule I I = ⊥ := by
  rw [eq_bot_iff, mulSubmodule_le_iff, isAbelianSubmodule_iff]; simp only [Submodule.mem_bot]

/-- A multiplicative linear map preserves product submodules `mulSubmodule I J`. -/
theorem map_mulSubmodule {L' : Type*} [NonUnitalNonAssocRing L'] [Module R L']
    {f : L →ₗ[R] L'} (hf : ∀ x y : L, f (x * y) = f x * f y) (I J : Submodule R L) :
    (mulSubmodule I J).map f = mulSubmodule (I.map f) (J.map f) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
    intro x hx y hy; change f (x * y) ∈ mulSubmodule (I.map f) (J.map f)
    rw [hf]; exact mul_mem_mulSubmodule (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [mulSubmodule_le_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hf]; exact Submodule.mem_map_of_mem (mul_mem_mulSubmodule hx hy)
end MulSubmodule

section DerivedAndSolvable
variable (R L : Type*) [Semiring R] [NonUnitalNonAssocRing L] [Module R L]

/-- The derived series `L⁽⁰⁾ = ⊤`, `L⁽ⁿ⁺¹⁾ = mulSubmodule (L⁽ⁿ⁾) (L⁽ⁿ⁾)`. -/
def derivedSeries : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => mulSubmodule (derivedSeries n) (derivedSeries n)

@[simp, grind =] theorem derivedSeries_zero : derivedSeries R L 0 = ⊤ := rfl

@[simp, grind =] theorem derivedSeries_succ (n : ℕ) :
    derivedSeries R L (n + 1) = mulSubmodule (derivedSeries R L n) (derivedSeries R L n) := rfl

/-- The derived series is antitone (`derivedSeries R L (n + 1) ≤ derivedSeries R L n`). -/
theorem derivedSeries_antitone : Antitone (derivedSeries R L) :=
  antitone_nat_of_succ_le fun n ↦ by
    induction n with
    | zero => exact le_top
    | succ n ih => exact mulSubmodule_mono ih ih

/-- A non-unital non-associative `R`-algebra `L` is *solvable* if its derived series reaches `⊥`. -/
def IsSolvable : Prop := ∃ n : ℕ, derivedSeries R L n = ⊥

theorem isSolvable_def : IsSolvable R L = ∃ n : ℕ, derivedSeries R L n = ⊥ := rfl

@[simp, grind =] theorem isSolvable_iff : IsSolvable R L ↔ ∃ n : ℕ, derivedSeries R L n = ⊥ :=
  Iff.rfl

/-- A *solvable normal series* of `L` is an increasing chain of two-sided ideals
`⊥ = J 0 ≤ J 1 ≤ ⋯ ≤ J r = ⊤` with `J (k + 1) * J (k + 1) ≤ J k` for all `k < r`. -/
def HasSolvableNormalSeries : Prop :=
  ∃ (r : ℕ) (J : Fin (r + 1) → Submodule R L),
    J 0 = ⊥ ∧ J (Fin.last r) = ⊤ ∧ (∀ k, IsTwoSidedIdeal R (J k)) ∧ Monotone J ∧
      ∀ (k : Fin r), mulSubmodule (J k.succ) (J k.succ) ≤ J k.castSucc

theorem hasSolvableNormalSeries_def :
    HasSolvableNormalSeries R L =
      ∃ (r : ℕ) (J : Fin (r + 1) → Submodule R L),
        J 0 = ⊥ ∧ J (Fin.last r) = ⊤ ∧ (∀ k, IsTwoSidedIdeal R (J k)) ∧ Monotone J ∧
          ∀ (k : Fin r), mulSubmodule (J k.succ) (J k.succ) ≤ J k.castSucc := rfl

/-- Every subsingleton algebra trivially has a solvable normal series of length `0`. -/
theorem hasSolvableNormalSeries_of_subsingleton [Subsingleton L] : HasSolvableNormalSeries R L :=
  ⟨0, fun _ ↦ ⊥, rfl, Subsingleton.elim _ _, fun _ ↦ isTwoSidedIdeal_bot R,
    fun _ _ _ ↦ le_rfl, fun k ↦ k.elim0⟩
end DerivedAndSolvable

section QuotientAlg
variable {R L : Type*} [CommRing R] [NonUnitalNonAssocRing L] [Module R L]
variable [IsScalarTower R L L] [SMulCommClass R L L]

/-- The induced `R`-bilinear multiplication on the quotient `L ⧸ I` by a two-sided ideal `I`. -/
def quotientMulBilin {I : Submodule R L} (hI : IsTwoSidedIdeal R I) :
    (L ⧸ I) →ₗ[R] (L ⧸ I) →ₗ[R] (L ⧸ I) :=
  let mulMap : L →ₗ[R] L →ₗ[R] (L ⧸ I) :=
    LinearMap.mk₂ R (fun x y ↦ I.mkQ (x * y))
      (fun _ _ _ ↦ by rw [add_mul, map_add]) (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul])
      (fun _ _ _ ↦ by rw [mul_add, map_add]) (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul])
  I.liftQ (LinearMap.flip (I.liftQ mulMap.flip (fun y hy ↦ LinearMap.ext fun x ↦ by
    change I.mkQ (x * y) = 0; exact (Submodule.Quotient.mk_eq_zero I).mpr (hI.1 x y hy))))
    (fun x hx ↦ LinearMap.ext fun q ↦ by
      obtain ⟨y, rfl⟩ := I.mkQ_surjective q
      change I.mkQ (x * y) = 0; exact (Submodule.Quotient.mk_eq_zero I).mpr (hI.2 x hx y))

/-- Quotient `NonUnitalNonAssocRing` structure on `L ⧸ I` induced by a two-sided ideal `I`. -/
@[instance_reducible] def quotientNonUnitalNonAssocRing {I : Submodule R L}
    (hI : IsTwoSidedIdeal R I) : NonUnitalNonAssocRing (L ⧸ I) :=
  { (inferInstance : AddCommGroup (L ⧸ I)) with
    mul := fun a b ↦ quotientMulBilin hI a b
    left_distrib := fun a b c ↦ map_add (quotientMulBilin hI a) b c
    right_distrib := fun a b c ↦ by
      change quotientMulBilin hI (a + b) c = quotientMulBilin hI a c + quotientMulBilin hI b c
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun a ↦ by
      change quotientMulBilin hI 0 a = 0; rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun a ↦ map_zero (quotientMulBilin hI a) }

/-- Multiplication of cosets in the quotient `L ⧸ I` is induced by multiplication in `L`. -/
theorem quotient_mkQ_mul {I : Submodule R L} (hI : IsTwoSidedIdeal R I) (x y : L) :
    let _ := quotientNonUnitalNonAssocRing hI
    I.mkQ x * I.mkQ y = I.mkQ (x * y) := rfl

/-- Left scalar compatibility in the quotient `L ⧸ I`. -/
theorem quotient_isScalarTower {I : Submodule R L} (hI : IsTwoSidedIdeal R I) :
    let _ := quotientNonUnitalNonAssocRing hI
    IsScalarTower R (L ⧸ I) (L ⧸ I) := by
  let _ := quotientNonUnitalNonAssocRing hI
  refine ⟨fun r a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := I.mkQ_surjective a; obtain ⟨y, rfl⟩ := I.mkQ_surjective b
  change I.mkQ (r • x) * I.mkQ y = r • (I.mkQ x * I.mkQ y)
  rw [quotient_mkQ_mul hI, quotient_mkQ_mul hI, smul_mul_assoc, map_smul]

/-- Right scalar compatibility in the quotient `L ⧸ I`. -/
theorem quotient_smulCommClass {I : Submodule R L} (hI : IsTwoSidedIdeal R I) :
    let _ := quotientNonUnitalNonAssocRing hI
    SMulCommClass R (L ⧸ I) (L ⧸ I) := by
  let _ := quotientNonUnitalNonAssocRing hI
  refine ⟨fun r a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := I.mkQ_surjective a; obtain ⟨y, rfl⟩ := I.mkQ_surjective b
  change r • (I.mkQ x * I.mkQ y) = I.mkQ x * I.mkQ (r • y)
  rw [quotient_mkQ_mul hI, quotient_mkQ_mul hI, mul_smul_comm, map_smul]

/-- Any quotient of a binary Lie algebra by a two-sided ideal is a binary Lie algebra. -/
theorem quotient_isBinaryLieAlgebra [IsBinaryLieAlgebra L] {I : Submodule R L}
    (hI : IsTwoSidedIdeal R I) :
    let _ := quotientNonUnitalNonAssocRing hI
    IsBinaryLieAlgebra (L ⧸ I) := by
  let _ := quotientNonUnitalNonAssocRing hI
  refine ⟨fun a b ↦ ?_, fun a b c d ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective a; obtain ⟨y, rfl⟩ := I.mkQ_surjective b
    rw [quotient_mkQ_mul hI, quotient_mkQ_mul hI, ← map_neg I.mkQ, IsBinaryLieAlgebra.mul_skew x y]
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective a; obtain ⟨y, rfl⟩ := I.mkQ_surjective b
    obtain ⟨z, rfl⟩ := I.mkQ_surjective c; obtain ⟨t, rfl⟩ := I.mkQ_surjective d
    have hmul : ∀ u v : L, I.mkQ u * I.mkQ v = I.mkQ (u * v) := quotient_mkQ_mul hI
    simp only [sblExpr_apply, koszulSign_zero_left, one_smul, hmul]
    rw [← map_sub I.mkQ, ← map_add I.mkQ, ← map_sub I.mkQ, ← map_add I.mkQ,
      ← map_sub I.mkQ, ← map_sub I.mkQ, ← map_add I.mkQ]
    have hs := IsBinaryLieAlgebra.sbl_eq_zero x y z t
    simp only [sblExpr_apply, koszulSign_zero_left, one_smul] at hs
    rw [hs, map_zero]

/-- The image of the `n`-th derived submodule under `I.mkQ` is the `n`-th derived submodule of
`L ⧸ I`. -/
theorem map_derivedSeries_mkQ {I : Submodule R L} (hI : IsTwoSidedIdeal R I) (n : ℕ) :
    let _ := quotientNonUnitalNonAssocRing hI
    (derivedSeries R L n).map I.mkQ = derivedSeries R (L ⧸ I) n := by
  let _ := quotientNonUnitalNonAssocRing hI
  induction n with
  | zero => simp only [derivedSeries_zero, Submodule.map_top]; exact Submodule.range_mkQ I
  | succ n ih =>
    dsimp only
    rw [derivedSeries_succ R L, derivedSeries_succ R (L ⧸ I),
      map_mulSubmodule (quotient_mkQ_mul hI), ih]

/-- Any quotient of a solvable non-unital non-associative `R`-algebra is solvable. -/
theorem quotient_isSolvable {I : Submodule R L} (hI : IsTwoSidedIdeal R I) (hS : IsSolvable R L) :
    let _ := quotientNonUnitalNonAssocRing hI
    IsSolvable R (L ⧸ I) := by
  let _ := quotientNonUnitalNonAssocRing hI
  obtain ⟨n, hn⟩ := hS
  exact ⟨n, by rw [← map_derivedSeries_mkQ hI, hn, Submodule.map_bot]⟩

/-- If `I` is an abelian two-sided ideal of `L` and `L ⧸ I` has a solvable normal series, then `L`
has a solvable normal series. -/
theorem hasSolvableNormalSeries_of_quotient {I : Submodule R L} (hI : IsTwoSidedIdeal R I)
    (hAb : IsAbelianSubmodule I)
    (hQ : let _ := quotientNonUnitalNonAssocRing hI; HasSolvableNormalSeries R (L ⧸ I)) :
    HasSolvableNormalSeries R L := by
  let _ := quotientNonUnitalNonAssocRing hI
  obtain ⟨r, Jbar, h0, hlast, hId, hMono, hSq⟩ := hQ
  let J : Fin (r + 2) → Submodule R L := Fin.cons ⊥ (fun k ↦ (Jbar k).comap I.mkQ)
  refine ⟨r + 1, J, rfl, ?_, ?_, ?_, ?_⟩
  · change (Jbar (Fin.last r)).comap I.mkQ = ⊤; rw [hlast, Submodule.comap_top]
  · intro k
    refine Fin.cases (isTwoSidedIdeal_bot R) (fun j ↦ ?_) k
    exact (hId j).comap R (fun x y ↦ (quotient_mkQ_mul hI x y).symm)
  · intro a b hab
    refine Fin.cases (fun _ ↦ bot_le) (fun a' ↦ ?_) a hab
    refine Fin.cases (fun h ↦ by simp at h) (fun b' h ↦ ?_) b
    exact Submodule.comap_mono (hMono (Fin.succ_le_succ_iff.mp h))
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change mulSubmodule ((Jbar 0).comap I.mkQ) ((Jbar 0).comap I.mkQ) ≤ ⊥
      rw [h0, Submodule.comap_bot, Submodule.ker_mkQ]
      exact (isAbelianSubmodule_iff_mulSubmodule_eq_bot.mp hAb).le
    · change mulSubmodule ((Jbar j.succ).comap I.mkQ) ((Jbar j.succ).comap I.mkQ) ≤
        (Jbar j.castSucc).comap I.mkQ
      rw [mulSubmodule_le_iff]; intro x hx y hy
      change I.mkQ (x * y) ∈ Jbar j.castSucc
      rw [← quotient_mkQ_mul hI]; exact hSq j (mul_mem_mulSubmodule hx hy)
end QuotientAlg

/-! ### 4. Split null extensions and binary Lie modules -/

/-- The split null extension `L ⋉ V` for an `R`-bilinear action `act : L →ₗ[R] V →ₗ[R] V`, carried
by `L × V` with `(g, v) * (g', v') = (g * g', act g v' - act g' v)`. -/
def SplitNullExt {R L V : Type*} [CommRing R] [NonUnitalNonAssocRing L] [Module R L]
    [AddCommGroup V] [Module R V] (_act : L →ₗ[R] V →ₗ[R] V) : Type _ := L × V

namespace SplitNullExt
section Basic
variable {R L V : Type*} [CommRing R] [NonUnitalNonAssocRing L] [Module R L]
variable [AddCommGroup V] [Module R V] {act : L →ₗ[R] V →ₗ[R] V}

/-- Constructs an element of `SplitNullExt act` from `(g, v) : L × V`. -/
def mk (act : L →ₗ[R] V →ₗ[R] V) (g : L) (v : V) : SplitNullExt act := (g, v)

/-- First projection `SplitNullExt act → L`. -/
def fst (x : SplitNullExt act) : L := x.1

/-- Second projection `SplitNullExt act → V`. -/
def snd (x : SplitNullExt act) : V := x.2

@[simp, grind =] theorem fst_mk (g : L) (v : V) : fst (mk act g v) = g := rfl

@[simp, grind =] theorem snd_mk (g : L) (v : V) : snd (mk act g v) = v := rfl

@[ext] theorem ext {x y : SplitNullExt act} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  Prod.ext h1 h2

/-- Additive commutative group structure on `SplitNullExt act` inherited from `L × V`. -/
instance instAddCommGroup : AddCommGroup (SplitNullExt act) :=
  inferInstanceAs (AddCommGroup (L × V))

/-- `R`-module structure on `SplitNullExt act` inherited from `L × V`. -/
instance instModule : Module R (SplitNullExt act) := inferInstanceAs (Module R (L × V))

@[simp] theorem fst_zero : fst (0 : SplitNullExt act) = 0 := rfl

@[simp] theorem snd_zero : snd (0 : SplitNullExt act) = 0 := rfl

@[simp] theorem fst_add (x y : SplitNullExt act) : fst (x + y) = fst x + fst y := rfl

@[simp] theorem snd_add (x y : SplitNullExt act) : snd (x + y) = snd x + snd y := rfl

@[simp] theorem fst_neg (x : SplitNullExt act) : fst (-x) = -fst x := rfl

@[simp] theorem snd_neg (x : SplitNullExt act) : snd (-x) = -snd x := rfl

@[simp] theorem fst_sub (x y : SplitNullExt act) : fst (x - y) = fst x - fst y := rfl

@[simp] theorem snd_sub (x y : SplitNullExt act) : snd (x - y) = snd x - snd y := rfl

@[simp] theorem fst_smul (r : R) (x : SplitNullExt act) : fst (r • x) = r • fst x := rfl

@[simp] theorem snd_smul (r : R) (x : SplitNullExt act) : snd (r • x) = r • snd x := rfl

/-- Split null extension multiplication `(g, v) * (g', v') = (g * g', act g v' - act g' v)`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (SplitNullExt act) :=
  { (inferInstance : AddCommGroup (SplitNullExt act)) with
    mul := fun x y ↦ mk act (x.fst * y.fst) (act x.fst y.snd - act y.fst x.snd)
    left_distrib := fun x y z ↦ ext (mul_add _ _ _) (by
      change act x.fst (y.snd + z.snd) - act (y.fst + z.fst) x.snd =
        (act x.fst y.snd - act y.fst x.snd) + (act x.fst z.snd - act z.fst x.snd)
      simp only [map_add, LinearMap.add_apply]; abel)
    right_distrib := fun x y z ↦ ext (add_mul _ _ _) (by
      change act (x.fst + y.fst) z.snd - act z.fst (x.snd + y.snd) =
        (act x.fst z.snd - act z.fst x.snd) + (act y.fst z.snd - act z.fst y.snd)
      simp only [map_add, LinearMap.add_apply]; abel)
    zero_mul := fun x ↦ ext (zero_mul _) (by change act 0 x.snd - act x.fst 0 = 0; simp)
    mul_zero := fun x ↦ ext (mul_zero _) (by change act x.fst 0 - act 0 x.snd = 0; simp) }

@[simp, grind =] theorem fst_mul (x y : SplitNullExt act) : fst (x * y) = fst x * fst y := rfl

@[simp, grind =] theorem snd_mul (x y : SplitNullExt act) :
    snd (x * y) = act (fst x) (snd y) - act (fst y) (snd x) := rfl

/-- Left `R`-scalar compatibility for multiplication on `SplitNullExt act`. -/
instance instIsScalarTower [IsScalarTower R L L] :
    IsScalarTower R (SplitNullExt act) (SplitNullExt act) :=
  ⟨fun r x y ↦ ext (smul_mul_assoc r x.fst y.fst) (by
    change act (r • x.fst) y.snd - act y.fst (r • x.snd) =
      r • (act x.fst y.snd - act y.fst x.snd)
    simp only [map_smul, LinearMap.smul_apply, smul_sub])⟩

/-- Right `R`-scalar compatibility for multiplication on `SplitNullExt act`. -/
instance instSMulCommClass [SMulCommClass R L L] :
    SMulCommClass R (SplitNullExt act) (SplitNullExt act) :=
  ⟨fun r x y ↦ ext (mul_smul_comm r x.fst y.fst).symm (by
    change r • (act x.fst y.snd - act y.fst x.snd) =
      act x.fst (r • y.snd) - act (r • y.fst) x.snd
    simp only [map_smul, LinearMap.smul_apply, smul_sub])⟩
end Basic
end SplitNullExt

section BinaryLieModules
variable {R L V : Type*} [CommRing R] [NonUnitalNonAssocRing L] [Module R L]
variable [AddCommGroup V] [Module R V]

/-- `act : L →ₗ[R] V →ₗ[R] V` makes `V` a *binary Lie `L`-module* iff `SplitNullExt act` is a
binary Lie algebra. -/
def IsBinaryLieModule (act : L →ₗ[R] V →ₗ[R] V) : Prop := IsBinaryLieAlgebra (SplitNullExt act)

theorem isBinaryLieModule_def (act : L →ₗ[R] V →ₗ[R] V) :
    IsBinaryLieModule act = IsBinaryLieAlgebra (SplitNullExt act) := rfl

@[simp, grind =] theorem isBinaryLieModule_iff {act : L →ₗ[R] V →ₗ[R] V} :
    IsBinaryLieModule act ↔ IsBinaryLieAlgebra (SplitNullExt act) := Iff.rfl

/-- An `R`-submodule `U ≤ V` is *invariant* under `act` if `act a u ∈ U` for all `a : L` and
`u ∈ U`. -/
def IsActionInvariant (act : L →ₗ[R] V →ₗ[R] V) (U : Submodule R V) : Prop :=
  ∀ a : L, ∀ u ∈ U, act a u ∈ U

theorem isActionInvariant_def (act : L →ₗ[R] V →ₗ[R] V) (U : Submodule R V) :
    IsActionInvariant act U = (∀ a : L, ∀ u ∈ U, act a u ∈ U) := rfl

@[simp, grind =] theorem isActionInvariant_iff {act : L →ₗ[R] V →ₗ[R] V} {U : Submodule R V} :
    IsActionInvariant act U ↔ ∀ a : L, ∀ u ∈ U, act a u ∈ U := Iff.rfl

theorem isActionInvariant_bot (act : L →ₗ[R] V →ₗ[R] V) :
    IsActionInvariant act (⊥ : Submodule R V) := fun _ _ hu ↦ by
  rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero]

theorem isActionInvariant_top (act : L →ₗ[R] V →ₗ[R] V) :
    IsActionInvariant act (⊤ : Submodule R V) := fun _ _ _ ↦ trivial

/-- Induced action of `L` on `V ⧸ U` for an `act`-invariant submodule `U`. -/
def quotAction (act : L →ₗ[R] V →ₗ[R] V) {U : Submodule R V} (hU : IsActionInvariant act U) :
    L →ₗ[R] (V ⧸ U) →ₗ[R] (V ⧸ U) where
  toFun a := U.liftQ (U.mkQ.comp (act a)) fun u hu ↦ by
    change U.mkQ (act a u) = 0; exact (Submodule.Quotient.mk_eq_zero U).mpr (hU a u hu)
  map_add' a b := LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := U.mkQ_surjective q
    change U.mkQ (act (a + b) v) = U.mkQ (act a v) + U.mkQ (act b v)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' r a := LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := U.mkQ_surjective q
    change U.mkQ (act (r • a) v) = r • U.mkQ (act a v)
    rw [map_smul, LinearMap.smul_apply, map_smul]

@[simp, grind =] theorem quotAction_mk (act : L →ₗ[R] V →ₗ[R] V) {U : Submodule R V}
    (hU : IsActionInvariant act U) (a : L) (v : V) :
    quotAction act hU a (Submodule.Quotient.mk v) = Submodule.Quotient.mk (act a v) := rfl

@[simp] theorem quotAction_mkQ (act : L →ₗ[R] V →ₗ[R] V) {U : Submodule R V}
    (hU : IsActionInvariant act U) (a : L) (v : V) :
    quotAction act hU a (U.mkQ v) = U.mkQ (act a v) := rfl

/-- Any quotient of a binary Lie `L`-module by an invariant submodule is a binary Lie `L`-module. -/
theorem IsBinaryLieModule.quotient {act : L →ₗ[R] V →ₗ[R] V} (hM : IsBinaryLieModule act)
    {U : Submodule R V} (hU : IsActionInvariant act U) : IsBinaryLieModule (quotAction act hU) := by
  let _ : IsBinaryLieAlgebra (SplitNullExt act) := hM
  let π : SplitNullExt act →ₗ[R] SplitNullExt (quotAction act hU) :=
    { toFun := fun x ↦ SplitNullExt.mk (quotAction act hU) x.fst (U.mkQ x.snd)
      map_add' := fun _ _ ↦ SplitNullExt.ext rfl (map_add U.mkQ _ _)
      map_smul' := fun r _ ↦ SplitNullExt.ext rfl (map_smul U.mkQ r _) }
  have hπ_mul : ∀ x y : SplitNullExt act, π (x * y) = π x * π y := fun x y ↦
    SplitNullExt.ext rfl (by
      change U.mkQ (act x.fst y.snd - act y.fst x.snd) =
        quotAction act hU x.fst (U.mkQ y.snd) - quotAction act hU y.fst (U.mkQ x.snd)
      rw [map_sub, quotAction_mkQ, quotAction_mkQ])
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨v, hv⟩ := U.mkQ_surjective q.snd
    exact ⟨SplitNullExt.mk act q.fst v, SplitNullExt.ext rfl hv⟩
  refine ⟨fun a b ↦ ?_, fun a b c d ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hπ_surj a; obtain ⟨y, rfl⟩ := hπ_surj b
    rw [← hπ_mul, ← hπ_mul, ← map_neg π, IsBinaryLieAlgebra.mul_skew x y]
  · obtain ⟨x, rfl⟩ := hπ_surj a; obtain ⟨y, rfl⟩ := hπ_surj b
    obtain ⟨z, rfl⟩ := hπ_surj c; obtain ⟨t, rfl⟩ := hπ_surj d
    simp only [sblExpr_apply, koszulSign_zero_left, one_smul, ← hπ_mul]
    rw [← map_sub π, ← map_add π, ← map_sub π, ← map_add π, ← map_sub π, ← map_sub π, ← map_add π]
    have hs := IsBinaryLieAlgebra.sbl_eq_zero x y z t
    simp only [sblExpr_apply, koszulSign_zero_left, one_smul] at hs
    rw [hs, map_zero]

/-- An action `act : L →ₗ[R] V →ₗ[R] V` is *irreducible* if `V` is nontrivial and its only
`act`-invariant submodules are `⊥` and `⊤`. -/
def IsIrreducibleModule (act : L →ₗ[R] V →ₗ[R] V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule R V, IsActionInvariant act U → U = ⊥ ∨ U = ⊤

theorem isIrreducibleModule_def (act : L →ₗ[R] V →ₗ[R] V) :
    IsIrreducibleModule act =
      (Nontrivial V ∧ ∀ U : Submodule R V, IsActionInvariant act U → U = ⊥ ∨ U = ⊤) := rfl

@[simp, grind =] theorem isIrreducibleModule_iff {act : L →ₗ[R] V →ₗ[R] V} :
    IsIrreducibleModule act ↔
      Nontrivial V ∧ ∀ U : Submodule R V, IsActionInvariant act U → U = ⊥ ∨ U = ⊤ := Iff.rfl
end BinaryLieModules

/-- Every finite-dimensional nontrivial `L`-module `V` over a field `K` admits a proper invariant
submodule `W < ⊤` such that the quotient action on `V ⧸ W` is irreducible. -/
theorem exists_maximal_invariant_submodule {K L V : Type*} [Field K]
    [NonUnitalNonAssocRing L] [Module K L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (act : L →ₗ[K] V →ₗ[K] V) :
    ∃ (W : Submodule K V) (hW : IsActionInvariant act W),
      W < ⊤ ∧ IsIrreducibleModule (quotAction act hW) := by
  let S : Set (Submodule K V) := {U | IsActionInvariant act U ∧ U < ⊤}
  have hS : S.Nonempty := ⟨⊥, isActionInvariant_bot act, bot_lt_top⟩
  obtain ⟨W, ⟨hW_inv, hW_lt⟩, hW_max⟩ := (wellFounded_gt (α := Submodule K V)).has_min S hS
  refine ⟨W, hW_inv, hW_lt, Submodule.Quotient.nontrivial_iff.mpr hW_lt.ne, fun U hU ↦ ?_⟩
  let P : Submodule K V := U.comap W.mkQ
  have hP_inv : IsActionInvariant act P := fun a v hv ↦ by
    change W.mkQ (act a v) ∈ U; rw [← quotAction_mkQ act hW_inv]; exact hU a (W.mkQ v) hv
  have hW_le_P : W ≤ P := fun w hw ↦ by
    change W.mkQ w ∈ U
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw]
    exact zero_mem U
  by_cases hP_top : P = ⊤
  · right; rw [eq_top_iff]; intro q _; obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    have hv : v ∈ P := by rw [hP_top]; trivial
    exact hv
  · left
    have hPW : P = W := le_antisymm (by
      by_contra hnot
      exact hW_max P ⟨hP_inv, lt_top_iff_ne_top.mpr hP_top⟩
        (lt_of_le_of_ne hW_le_P (fun h ↦ hnot h.symm.le))) hW_le_P
    rw [eq_bot_iff]; intro q hq; obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hPW ▸ hq)

/-! ### 5. Binary Lie superalgebras, graded ideals, and simplicity -/

/-- A *binary Lie superalgebra* over a commutative ring `R` is an internally `ZMod 2`-graded
non-unital non-associative `R`-algebra `(S, 𝒮)` satisfying parity preservation, graded
skew-symmetry, and `sblExpr i j k l x y z t = 0` on homogeneous elements. -/
class IsBinaryLieSuperalgebra (R : Type*) {S : Type*} [CommRing R] [NonUnitalNonAssocRing S]
    [Module R S] [IsScalarTower R S S] [SMulCommClass R S S]
    (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮] : Prop where
  /-- Multiplication respects the `ZMod 2`-grading: `𝒮 i * 𝒮 j ⊆ 𝒮 (i + j)`. -/
  mul_mem_grading : ∀ ⦃i j : ZMod 2⦄ ⦃x y : S⦄, x ∈ 𝒮 i → y ∈ 𝒮 j → x * y ∈ 𝒮 (i + j)
  /-- Graded skew-symmetry: `x * y = -(koszulSign i j • (y * x))`. -/
  mul_skew :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : S⦄, x ∈ 𝒮 i → y ∈ 𝒮 j → x * y = -(koszulSign i j • (y * x))
  /-- Four-variable super binary Lie identity `sblExpr i j k l x y z t = 0`. -/
  sbl_eq_zero :
    ∀ ⦃i j k l : ZMod 2⦄ ⦃x y z t : S⦄,
      x ∈ 𝒮 i → y ∈ 𝒮 j → z ∈ 𝒮 k → t ∈ 𝒮 l → sblExpr i j k l x y z t = 0

section BinaryLieSuperRules
variable {R S : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
variable [IsScalarTower R S S] [SMulCommClass R S S]
variable {𝒮 : ZMod 2 → Submodule R S} [DirectSum.Decomposition 𝒮]
variable [IsBinaryLieSuperalgebra R 𝒮]

/-- Even-even multiplication is skew-symmetric: `a * b = -(b * a)`. -/
theorem mul_even_even {a b : S} (ha : a ∈ 𝒮 0) (hb : b ∈ 𝒮 0) : a * b = -(b * a) := by
  simpa using IsBinaryLieSuperalgebra.mul_skew (R := R) (𝒮 := 𝒮) ha hb

/-- Odd-even multiplication is skew-symmetric: `x * a = -(a * x)`. -/
theorem mul_odd_even {x a : S} (hx : x ∈ 𝒮 1) (ha : a ∈ 𝒮 0) : x * a = -(a * x) := by
  simpa using IsBinaryLieSuperalgebra.mul_skew (R := R) (𝒮 := 𝒮) hx ha

/-- Even-odd multiplication is skew-symmetric: `a * x = -(x * a)`. -/
theorem mul_even_odd {a x : S} (ha : a ∈ 𝒮 0) (hx : x ∈ 𝒮 1) : a * x = -(x * a) := by
  simpa using IsBinaryLieSuperalgebra.mul_skew (R := R) (𝒮 := 𝒮) ha hx

/-- Odd-odd multiplication is symmetric: `x * y = y * x`. -/
theorem mul_odd_odd {x y : S} (hx : x ∈ 𝒮 1) (hy : y ∈ 𝒮 1) : x * y = y * x := by
  simpa using IsBinaryLieSuperalgebra.mul_skew (R := R) (𝒮 := 𝒮) hx hy

/-- Expanded 8-term `sbl_eq_zero` for `(a, y, z, t)` with `a ∈ 𝒮 0` and `y, z, t ∈ 𝒮 1`. -/
theorem sbl_even_odd_odd_odd {a y z t : S} (ha : a ∈ 𝒮 0) (hy : y ∈ 𝒮 1) (hz : z ∈ 𝒮 1)
    (ht : t ∈ 𝒮 1) :
    ((a * y) * z) * t + a * ((z * t) * y) - ((a * z) * t) * y - (a * (z * t)) * y -
      ((a * z) * y) * t - a * ((y * t) * z) + ((a * y) * t) * z + (a * (y * t)) * z = 0 := by
  have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 := 𝒮) ha hy hz ht
  simp only [sblExpr_apply, koszulSign_zero_left, koszulSign_one_one, one_smul,
    Units.neg_smul] at h
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hzt : z * t ∈ 𝒮 0 := by
    simpa [h11] using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hz ht
  have haz : a * z ∈ 𝒮 1 := by
    simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) ha hz
  have hazt : (a * z) * t ∈ 𝒮 0 := by
    simpa [h11] using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) haz ht
  have hazt_a : a * (z * t) ∈ 𝒮 0 := by
    simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) ha hzt
  rw [mul_odd_even (𝒮 := 𝒮) hy hzt, mul_neg, mul_odd_even (𝒮 := 𝒮) hy hazt,
    mul_odd_even (𝒮 := 𝒮) hy hazt_a, mul_odd_odd (𝒮 := 𝒮) hy haz] at h
  convert h using 1; abel

/-- Expanded 8-term `sbl_eq_zero` for `(a, b, z, t)` with `a, b ∈ 𝒮 0` and `z, t ∈ 𝒮 1`. -/
theorem sbl_even_even_odd_odd {a b z t : S} (ha : a ∈ 𝒮 0) (hb : b ∈ 𝒮 0) (hz : z ∈ 𝒮 1)
    (ht : t ∈ 𝒮 1) :
    ((a * b) * z) * t - a * (b * (z * t)) + b * ((a * z) * t) + b * (a * (z * t)) -
      (b * (a * z)) * t - a * ((b * t) * z) + ((a * b) * t) * z + (a * (b * t)) * z = 0 := by
  have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 := 𝒮) ha hb hz ht
  simp only [sblExpr_apply, koszulSign_zero_left, koszulSign_one_one, one_smul,
    Units.neg_smul] at h
  convert h using 1; abel

/-- Expanded 8-term `sbl_eq_zero` for `(x, y, z, t)` with `x, y, z, t ∈ 𝒮 1`. -/
theorem sbl_odd_odd_odd_odd {x y z t : S} (hx : x ∈ 𝒮 1) (hy : y ∈ 𝒮 1) (hz : z ∈ 𝒮 1)
    (ht : t ∈ 𝒮 1) :
    ((x * y) * z) * t + ((z * t) * y) * x - ((x * z) * t) * y + ((z * t) * x) * y -
      ((x * z) * y) * t - ((y * t) * z) * x + ((x * y) * t) * z - ((y * t) * x) * z = 0 := by
  have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 := 𝒮) hx hy hz ht
  simp only [sblExpr_apply, koszulSign_one_one, Units.neg_smul, one_smul] at h
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hzt : z * t ∈ 𝒮 0 := by
    simpa [h11] using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hz ht
  have hyt : y * t ∈ 𝒮 0 := by
    simpa [h11] using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hy ht
  have hxz : x * z ∈ 𝒮 0 := by
    simpa [h11] using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hx hz
  have hzty : (z * t) * y ∈ 𝒮 1 := by
    simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hzt hy
  have hztx : (z * t) * x ∈ 𝒮 1 := by
    simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hzt hx
  have hxzt : (x * z) * t ∈ 𝒮 1 := by
    simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hxz ht
  have hytz : (y * t) * z ∈ 𝒮 1 := by
    simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hyt hz
  rw [mul_odd_even (𝒮 := 𝒮) hy hzt, mul_neg, mul_odd_odd (𝒮 := 𝒮) hx hzty,
    mul_odd_odd (𝒮 := 𝒮) hy hxzt, mul_odd_even (𝒮 := 𝒮) hx hzt, mul_neg,
    mul_odd_odd (𝒮 := 𝒮) hy hztx, mul_odd_even (𝒮 := 𝒮) hy hxz, neg_mul,
    mul_odd_odd (𝒮 := 𝒮) hx hytz, mul_odd_even (𝒮 := 𝒮) hx hyt, neg_mul] at h
  convert h using 1; abel
end BinaryLieSuperRules

section GradedIdealsAndSimplicity
variable (R : Type*) {S : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
variable (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]

/-- A *graded ideal* of `(S, 𝒮)` is a graded `R`-submodule that is also a two-sided ideal. -/
def IsGradedIdeal (I : Submodule R S) : Prop := IsGradedSubmodule 𝒮 I ∧ IsTwoSidedIdeal R I

theorem isGradedIdeal_def (I : Submodule R S) :
    IsGradedIdeal R 𝒮 I = (IsGradedSubmodule 𝒮 I ∧ IsTwoSidedIdeal R I) := rfl

@[simp, grind =] theorem isGradedIdeal_iff {I : Submodule R S} :
    IsGradedIdeal R 𝒮 I ↔ IsGradedSubmodule 𝒮 I ∧ IsTwoSidedIdeal R I := Iff.rfl

theorem isGradedIdeal_bot : IsGradedIdeal R 𝒮 ⊥ :=
  ⟨fun _ _ hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero], isTwoSidedIdeal_bot R⟩

theorem isGradedIdeal_top : IsGradedIdeal R 𝒮 ⊤ := ⟨fun _ _ _ ↦ trivial, isTwoSidedIdeal_top R⟩

/-- A superalgebra `(S, 𝒮)` is *simple* if `S * S ≠ 0` and its only graded ideals are `⊥`, `⊤`. -/
def IsSimpleSuperalgebra : Prop :=
  (∃ x y : S, x * y ≠ 0) ∧ ∀ I : Submodule R S, IsGradedIdeal R 𝒮 I → I = ⊥ ∨ I = ⊤

theorem isSimpleSuperalgebra_def :
    IsSimpleSuperalgebra R 𝒮 =
      ((∃ x y : S, x * y ≠ 0) ∧ ∀ I : Submodule R S, IsGradedIdeal R 𝒮 I → I = ⊥ ∨ I = ⊤) := rfl

@[simp, grind =] theorem isSimpleSuperalgebra_iff :
    IsSimpleSuperalgebra R 𝒮 ↔
      (∃ x y : S, x * y ≠ 0) ∧ ∀ I : Submodule R S, IsGradedIdeal R 𝒮 I → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Componentwise criterion for `I₀ ⊔ I₁` (`I₀ ≤ 𝒮 0`, `I₁ ≤ 𝒮 1`) in a binary Lie superalgebra to
be a graded ideal. -/
theorem isGradedIdeal_sup_iff [IsScalarTower R S S] [SMulCommClass R S S]
    [IsBinaryLieSuperalgebra R 𝒮] {I₀ I₁ : Submodule R S} (hI₀ : I₀ ≤ 𝒮 0) (hI₁ : I₁ ≤ 𝒮 1) :
    IsGradedIdeal R 𝒮 (I₀ ⊔ I₁) ↔
      (∀ a ∈ 𝒮 0, ∀ b ∈ I₀, a * b ∈ I₀) ∧ (∀ a ∈ 𝒮 0, ∀ y ∈ I₁, a * y ∈ I₁) ∧
      (∀ b ∈ I₀, ∀ x ∈ 𝒮 1, b * x ∈ I₁) ∧ (∀ x ∈ 𝒮 1, ∀ y ∈ I₁, x * y ∈ I₀) := by
  have hmem : ∀ {z : S}, z ∈ I₀ ⊔ I₁ ↔ proj 𝒮 0 z ∈ I₀ ∧ proj 𝒮 1 z ∈ I₁ := fun {z} ↦ by
    constructor
    · intro hz; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, map_add, proj_of_mem_same 𝒮 (hI₀ hu), proj_of_mem_ne 𝒮 (hI₁ hv) (by decide),
        add_zero, proj_of_mem_ne 𝒮 (hI₀ hu) (by decide), proj_of_mem_same 𝒮 (hI₁ hv), zero_add]
      exact ⟨hu, hv⟩
    · rintro ⟨h0, h1⟩; rw [← proj_zero_add_proj_one 𝒮 z]; exact Submodule.add_mem_sup h0 h1
  constructor
  · rintro ⟨_, hL, hR⟩
    refine ⟨fun a ha b hb ↦ ?_, fun a ha y hy ↦ ?_, fun b hb x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have hab : a * b ∈ 𝒮 0 := by
        simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) ha (hI₀ hb)
      simpa [proj_of_mem_same 𝒮 hab] using (hmem.mp (hL a b (Submodule.mem_sup_left hb))).1
    · have hay : a * y ∈ 𝒮 1 := by
        simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) ha (hI₁ hy)
      simpa [proj_of_mem_same 𝒮 hay] using (hmem.mp (hL a y (Submodule.mem_sup_right hy))).2
    · have hbx : b * x ∈ 𝒮 1 := by
        simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) (hI₀ hb) hx
      simpa [proj_of_mem_same 𝒮 hbx] using (hmem.mp (hR b (Submodule.mem_sup_left hb) x)).2
    · have hxy : x * y ∈ 𝒮 0 := by
        have := IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) hx (hI₁ hy)
        simpa [show (1 : ZMod 2) + 1 = 0 by decide] using this
      simpa [proj_of_mem_same 𝒮 hxy] using (hmem.mp (hL x y (Submodule.mem_sup_right hy))).1
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨fun i z hz ↦ ?_, ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := hmem.mp hz
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact Submodule.mem_sup_left h0
      · exact Submodule.mem_sup_right h1
    · intro s z hz; obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      rw [← proj_zero_add_proj_one 𝒮 s, add_mul, mul_add, mul_add]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
      · exact Submodule.mem_sup_left (h00 _ (proj_mem 𝒮 0 s) b hb)
      · exact Submodule.mem_sup_right (h01 _ (proj_mem 𝒮 0 s) y hy)
      · rw [mul_odd_even (𝒮 := 𝒮) (proj_mem 𝒮 1 s) (hI₀ hb)]
        exact neg_mem (Submodule.mem_sup_right (h10 b hb _ (proj_mem 𝒮 1 s)))
      · exact Submodule.mem_sup_left (h11 _ (proj_mem 𝒮 1 s) y hy)
    · intro z hz s; obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      rw [← proj_zero_add_proj_one 𝒮 s, add_mul, mul_add, mul_add]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
      · rw [mul_even_even (𝒮 := 𝒮) (hI₀ hb) (proj_mem 𝒮 0 s)]
        exact neg_mem (Submodule.mem_sup_left (h00 _ (proj_mem 𝒮 0 s) b hb))
      · exact Submodule.mem_sup_right (h10 b hb _ (proj_mem 𝒮 1 s))
      · rw [mul_odd_even (𝒮 := 𝒮) (hI₁ hy) (proj_mem 𝒮 0 s)]
        exact neg_mem (Submodule.mem_sup_right (h01 _ (proj_mem 𝒮 0 s) y hy))
      · rw [mul_odd_odd (𝒮 := 𝒮) (hI₁ hy) (proj_mem 𝒮 1 s)]
        exact Submodule.mem_sup_left (h11 _ (proj_mem 𝒮 1 s) y hy)
end GradedIdealsAndSimplicity

/-! ### 6. Multiplicative Lie superalgebras and bridge to binary Lie superalgebras -/

/-- A multiplicative *Lie superalgebra* structure on a `ZMod 2`-graded `NonUnitalNonAssocRing`
`(S, 𝒮)`: parity-preserving, graded skew-symmetric, and satisfying the cyclic super Jacobi
identity `(-1)^{ik}(x * y) * z + (-1)^{ji}(y * z) * x + (-1)^{kj}(z * x) * y = 0`. -/
class IsLieSuperalgebra (R : Type*) {S : Type*} [CommRing R] [NonUnitalNonAssocRing S]
    [Module R S] [IsScalarTower R S S] [SMulCommClass R S S]
    (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮] : Prop where
  /-- Multiplication respects the `ZMod 2`-grading. -/
  mul_mem_grading : ∀ ⦃i j : ZMod 2⦄ ⦃x y : S⦄, x ∈ 𝒮 i → y ∈ 𝒮 j → x * y ∈ 𝒮 (i + j)
  /-- Graded skew-symmetry. -/
  mul_skew :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : S⦄, x ∈ 𝒮 i → y ∈ 𝒮 j → x * y = -(koszulSign i j • (y * x))
  /-- Cyclic super Jacobi identity. -/
  mul_jacobi :
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : S⦄, x ∈ 𝒮 i → y ∈ 𝒮 j → z ∈ 𝒮 k →
      koszulSign i k • ((x * y) * z) + koszulSign j i • ((y * z) * x) +
        koszulSign k j • ((z * x) * y) = 0

section LieSuperBridge
variable {R S : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
variable [IsScalarTower R S S] [SMulCommClass R S S]
variable (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]

/-- Left-Leibniz form of the super Jacobi identity in an `IsLieSuperalgebra`. -/
theorem IsLieSuperalgebra.mul_leibniz [IsLieSuperalgebra R 𝒮] {i j k : ZMod 2} {x y z : S}
    (hx : x ∈ 𝒮 i) (hy : y ∈ 𝒮 j) (hz : z ∈ 𝒮 k) :
    x * (y * z) = (x * y) * z + koszulSign i j • (y * (x * z)) := by
  have hcyc :=
    congrArg (fun w ↦ koszulSign i k • w) (IsLieSuperalgebra.mul_jacobi (R := R) hx hy hz)
  simp only [smul_add, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hcyc
  have hu : ∀ (u : ℤˣ) (a b : S), (u • a) * b = u • (a * b) := fun u a b ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have h1 : (koszulSign i k * koszulSign j i) • ((y * z) * x) = -(x * (y * z)) := by
    rw [IsLieSuperalgebra.mul_skew (R := R) (IsLieSuperalgebra.mul_mem_grading (R := R) hy hz) hx,
      smul_neg, smul_smul]
    have hs : koszulSign i k * koszulSign j i * koszulSign (j + k) i = 1 := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
    rw [hs, one_smul]
  have h2 : (koszulSign i k * koszulSign k j) • ((z * x) * y) =
      koszulSign i j • (y * (x * z)) := by
    have hxz : x * z ∈ 𝒮 (i + k) := IsLieSuperalgebra.mul_mem_grading (R := R) hx hz
    rw [IsLieSuperalgebra.mul_skew (R := R) hz hx, neg_mul, hu,
      IsLieSuperalgebra.mul_skew (R := R) hxz hy, smul_neg, smul_neg, smul_neg, neg_neg,
      smul_smul, smul_smul]
    have hs : koszulSign i k * koszulSign k j * koszulSign k i * koszulSign (i + k) j =
        koszulSign i j := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
    rw [hs]
  rw [h1, h2] at hcyc
  exact eq_of_sub_eq_zero (by
    have : x * (y * z) - ((x * y) * z + koszulSign i j • (y * (x * z))) =
        -((x * y) * z + -(x * (y * z)) + koszulSign i j • (y * (x * z))) := by abel
    rw [this, hcyc, neg_zero])

/-- Bridge from `IsLieSuperalgebra R 𝒮` to `PaperLib.Algebra.LieSuperalgebra R 𝒮`. -/
@[instance_reducible] def IsLieSuperalgebra.toLieSuperalgebra [IsLieSuperalgebra R 𝒮] :
    LieSuperalgebra R 𝒮 where
  bracket := LinearMap.mk₂ R (fun x y ↦ x * y) add_mul smul_mul_assoc mul_add mul_smul_comm
  bracket_mem_grading := IsLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮)
  bracket_skew := IsLieSuperalgebra.mul_skew (R := R) (𝒮 := 𝒮)
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    change x * (y * z) = (x * y) * z + koszulSign i j • (y * (x * z))
    rw [← proj_zero_add_proj_one 𝒮 z]; simp only [mul_add, smul_add]
    rw [IsLieSuperalgebra.mul_leibniz 𝒮 hx hy (proj_mem 𝒮 0 z),
      IsLieSuperalgebra.mul_leibniz 𝒮 hx hy (proj_mem 𝒮 1 z)]
    abel

/-- Every multiplicative Lie superalgebra is a binary Lie superalgebra. -/
theorem IsLieSuperalgebra.toIsBinaryLieSuperalgebra [IsLieSuperalgebra R 𝒮] :
    IsBinaryLieSuperalgebra R 𝒮 where
  mul_mem_grading := IsLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮)
  mul_skew := IsLieSuperalgebra.mul_skew (R := R) (𝒮 := 𝒮)
  sbl_eq_zero := fun {i j k l x y z t} hx hy hz ht ↦ by
    have hxy := IsLieSuperalgebra.mul_mem_grading (R := R) hx hy
    have hxz := IsLieSuperalgebra.mul_mem_grading (R := R) hx hz
    have hzt := IsLieSuperalgebra.mul_mem_grading (R := R) hz ht
    have hyt := IsLieSuperalgebra.mul_mem_grading (R := R) hy ht
    have hxyt := IsLieSuperalgebra.mul_mem_grading (R := R) hxy ht
    have h1 := IsLieSuperalgebra.mul_leibniz 𝒮 hx hy hzt
    have h2 := IsLieSuperalgebra.mul_leibniz 𝒮 hxy hz ht
    have h3 := IsLieSuperalgebra.mul_skew (R := R) hz hxyt
    have h4 := IsLieSuperalgebra.mul_leibniz 𝒮 hy hxz ht
    have h5 := IsLieSuperalgebra.mul_leibniz 𝒮 hx hyt hz
    have h6 := IsLieSuperalgebra.mul_skew (R := R) hyt hxz
    have hs1 : koszulSign (i + j) k * koszulSign k (i + j + l) = koszulSign k l := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl <;>
        decide
    have hs2 : koszulSign k l * (koszulSign i (j + l) * koszulSign (j + l) (i + k)) =
        koszulSign i j * koszulSign j (i + k) := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl <;>
        decide
    rw [sblExpr_apply, h1, h2, h3, h4, h5, h6]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, hs1, hs2]; abel
end LieSuperBridge

/-! ### 7. Even part as a binary Lie algebra and odd part as a binary Lie module -/

section EvenOddModule
variable {R S : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
variable [IsScalarTower R S S] [SMulCommClass R S S]
variable (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]
variable [IsBinaryLieSuperalgebra R 𝒮]

/-- The even part `↥(𝒮 0)` carries a `NonUnitalNonAssocRing` structure by restricting `*`. -/
instance instNonUnitalNonAssocRingEvenPart : NonUnitalNonAssocRing ↥(𝒮 0) :=
  { (inferInstance : AddCommGroup ↥(𝒮 0)) with
    mul := fun a b ↦ ⟨(a : S) * (b : S), by
      simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) a.property b.property⟩
    left_distrib := fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)
    right_distrib := fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)
    zero_mul := fun _ ↦ Subtype.ext (zero_mul _)
    mul_zero := fun _ ↦ Subtype.ext (mul_zero _) }

@[simp, grind =] theorem coe_mul_evenPart (a b : ↥(𝒮 0)) :
    ((a * b : ↥(𝒮 0)) : S) = (a : S) * (b : S) := rfl

/-- Left `R`-scalar compatibility for multiplication on the even part `↥(𝒮 0)`. -/
instance instIsScalarTowerEvenPart : IsScalarTower R ↥(𝒮 0) ↥(𝒮 0) :=
  ⟨fun r a b ↦ Subtype.ext (smul_mul_assoc r (a : S) (b : S))⟩

/-- Right `R`-scalar compatibility for multiplication on the even part `↥(𝒮 0)`. -/
instance instSMulCommClassEvenPart : SMulCommClass R ↥(𝒮 0) ↥(𝒮 0) :=
  ⟨fun r a b ↦ Subtype.ext (mul_smul_comm r (a : S) (b : S)).symm⟩

/-- The even part `↥(𝒮 0)` of a binary Lie superalgebra is a binary Lie algebra. -/
instance instIsBinaryLieAlgebraEvenPart : IsBinaryLieAlgebra ↥(𝒮 0) where
  mul_skew a b := Subtype.ext (mul_even_even (𝒮 := 𝒮) a.property b.property)
  sbl_eq_zero a b c d := Subtype.ext <| by
    have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 :=
        𝒮) a.property b.property c.property d.property
    simpa only [sblExpr_apply, koszulSign_zero_left, one_smul, Submodule.coe_add,
      Submodule.coe_sub, coe_mul_evenPart, Submodule.coe_zero] using h

/-- Left multiplication of the even part `↥(𝒮 0)` on the odd part `↥(𝒮 1)`. -/
def evenAct : ↥(𝒮 0) →ₗ[R] ↥(𝒮 1) →ₗ[R] ↥(𝒮 1) :=
  LinearMap.mk₂ R
    (fun a x ↦ ⟨(a : S) * (x : S), by
      simpa using IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) a.property x.property⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

@[simp, grind =] theorem coe_evenAct (a : ↥(𝒮 0)) (x : ↥(𝒮 1)) :
    ((evenAct 𝒮 a x : ↥(𝒮 1)) : S) = (a : S) * (x : S) := rfl

private lemma sbl_splitNull_fst0 {L V : Type*} [NonUnitalNonAssocRing L] [Module R L]
    [AddCommGroup V] [Module R V] {act : L →ₗ[R] V →ₗ[R] V}
    {p₁ p₂ p₃ p₄ : SplitNullExt act}
    (hodd : (p₁.fst = 0 ∧ p₂.fst = 0) ∨ (p₁.fst = 0 ∧ p₃.fst = 0) ∨ (p₁.fst = 0 ∧ p₄.fst = 0) ∨
      (p₂.fst = 0 ∧ p₃.fst = 0) ∨ (p₂.fst = 0 ∧ p₄.fst = 0) ∨ (p₃.fst = 0 ∧ p₄.fst = 0)) :
    sblExpr 0 0 0 0 p₁ p₂ p₃ p₄ = 0 := by
  have hm : ∀ a b : SplitNullExt act, a.fst = 0 → b.fst = 0 → a * b = 0 :=
    fun _ _ ha hb ↦ SplitNullExt.ext (by simp [ha, hb]) (by simp [ha, hb])
  have hl : ∀ a b : SplitNullExt act, a.fst = 0 → (a * b).fst = 0 := fun _ _ ha ↦ by simp [ha]
  have hr : ∀ a b : SplitNullExt act, b.fst = 0 → (a * b).fst = 0 := fun _ _ hb ↦ by simp [hb]
  simp only [sblExpr_apply, koszulSign_zero_left, one_smul]
  rcases hodd with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
  · simp [hm _ _ h1 h2, hm _ _ h2 (hl _ _ (hl _ _ h1)), hm _ _ h2 (hl _ _ h1),
      hm _ _ h1 (hl _ _ (hl _ _ h2)), hm _ _ h1 (hl _ _ h2)]
  · simp [hm _ _ (hl _ _ h1) h3, hm _ _ h1 (hr _ _ (hl _ _ h3)), hm _ _ h1 h3,
      hm _ _ h1 (hl _ _ h3), hm _ _ (hl _ _ (hl _ _ h1)) h3, hm _ _ h1 (hr _ _ h3)]
  · simp [hm _ _ (hl _ _ (hl _ _ h1)) h4, hm _ _ h1 (hr _ _ (hr _ _ h4)),
      hm _ _ (hl _ _ h1) h4, hm _ _ (hr _ _ (hl _ _ h1)) h4, hm _ _ h1 (hr _ _ h4),
      hm _ _ h1 (hl _ _ (hr _ _ h4))]
  · simp [hm _ _ (hr _ _ h2) h3, hm _ _ h2 (hl _ _ h3), hm _ _ h2 (hl _ _ (hr _ _ h3)),
      hm _ _ h2 (hr _ _ h3), hm _ _ h2 (hr _ _ (hl _ _ h3)), hm _ _ (hl _ _ (hr _ _ h2)) h3,
      hm _ _ (hl _ _ h2) h3, hm _ _ (hr _ _ (hl _ _ h2)) h3]
  · simp [hm _ _ (hl _ _ (hr _ _ h2)) h4, hm _ _ h2 (hr _ _ h4), hm _ _ h2 (hr _ _ (hr _ _ h4)),
      hm _ _ (hr _ _ h2) h4, hm _ _ (hl _ _ h2) h4, hm _ _ h2 h4]
  · simp [hm _ _ (hr _ _ h3) h4, hm _ _ h3 h4, hm _ _ (hr _ _ (hr _ _ h3)) h4,
      hm _ _ (hr _ _ h4) h3, hm _ _ (hr _ _ (hr _ _ h4)) h3]

/-- The odd part `↥(𝒮 1)` of a binary Lie superalgebra is a binary Lie module over `↥(𝒮 0)`. -/
theorem isBinaryLieModule_evenAct : IsBinaryLieModule (evenAct 𝒮) := by
  refine ⟨fun u v ↦ SplitNullExt.ext (IsBinaryLieAlgebra.mul_skew u.fst v.fst) (by
    simp only [SplitNullExt.snd_mul, SplitNullExt.snd_neg]; abel), fun u v w q ↦ ?_⟩
  let e : ↥(𝒮 0) → SplitNullExt (evenAct 𝒮) := fun a ↦ SplitNullExt.mk (evenAct 𝒮) a 0
  let o : ↥(𝒮 1) → SplitNullExt (evenAct 𝒮) := fun x ↦ SplitNullExt.mk (evenAct 𝒮) 0 x
  have hsplit : ∀ p : SplitNullExt (evenAct 𝒮), p = e p.fst + o p.snd := fun p ↦
    SplitNullExt.ext (by simp [e, o]) (by simp [e, o])
  have hee : ∀ a b : ↥(𝒮 0), e a * e b = e (a * b) := fun _ _ ↦
    SplitNullExt.ext (by simp [e]) (by simp [e])
  have heo : ∀ a : ↥(𝒮 0), ∀ x : ↥(𝒮 1), e a * o x = o (evenAct 𝒮 a x) := fun _ _ ↦
    SplitNullExt.ext (by simp [e, o]) (by simp [e, o])
  have hoe : ∀ x : ↥(𝒮 1), ∀ a : ↥(𝒮 0), o x * e a = o (-(evenAct 𝒮 a x)) := fun _ _ ↦
    SplitNullExt.ext (by simp [e, o]) (by simp [e, o])
  have h_coe_o : ∀ (x : ↥(𝒮 1)) (a : ↥(𝒮 0)),
      ((-(evenAct 𝒮 a x) : ↥(𝒮 1)) : S) = (x : S) * (a : S) := fun x a ↦ by
    rw [Submodule.coe_neg, coe_evenAct, mul_odd_even (𝒮 := 𝒮) x.property a.property]
  have h_eeee : ∀ a b c d : ↥(𝒮 0), sblExpr 0 0 0 0 (e a) (e b) (e c) (e d) = 0 := fun a b c d ↦
    SplitNullExt.ext (IsBinaryLieAlgebra.sbl_eq_zero a b c d) (by simp [sblExpr_apply, e, hee])
  have h_eeeo : ∀ a b c : ↥(𝒮 0), ∀ t : ↥(𝒮 1), sblExpr 0 0 0 0 (e a) (e b) (e c) (o t) = 0 :=
    fun a b c t ↦ SplitNullExt.ext (by simp [sblExpr_apply, e, o, hee, heo, hoe]) (Subtype.ext <| by
      have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 :=
          𝒮) a.property b.property c.property t.property
      simp only [sblExpr_apply, koszulSign_zero_left, one_smul] at h ⊢
      simpa only [e, o, hee, heo, hoe, SplitNullExt.snd_add, SplitNullExt.snd_sub,
        SplitNullExt.snd_mk, SplitNullExt.snd_zero, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_zero, coe_evenAct, h_coe_o, coe_mul_evenPart] using h)
  have h_eeoe : ∀ a b : ↥(𝒮 0), ∀ z : ↥(𝒮 1), ∀ d : ↥(𝒮 0),
      sblExpr 0 0 0 0 (e a) (e b) (o z) (e d) = 0 :=
    fun a b z d ↦ SplitNullExt.ext (by simp [sblExpr_apply, e, o, hee, heo, hoe]) (Subtype.ext <| by
      have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 :=
          𝒮) a.property b.property z.property d.property
      simp only [sblExpr_apply, koszulSign_zero_right, one_smul] at h ⊢
      simpa only [e, o, hee, heo, hoe, SplitNullExt.snd_add, SplitNullExt.snd_sub,
        SplitNullExt.snd_mk, SplitNullExt.snd_zero, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_zero, coe_evenAct, h_coe_o, coe_mul_evenPart] using h)
  have h_eoee : ∀ a : ↥(𝒮 0), ∀ y : ↥(𝒮 1), ∀ c d : ↥(𝒮 0),
      sblExpr 0 0 0 0 (e a) (o y) (e c) (e d) = 0 :=
    fun a y c d ↦ SplitNullExt.ext (by simp [sblExpr_apply, e, o, hee, heo, hoe]) (Subtype.ext <| by
      have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 :=
          𝒮) a.property y.property c.property d.property
      simp only [sblExpr_apply, koszulSign_zero_left, one_smul] at h ⊢
      simpa only [e, o, hee, heo, hoe, SplitNullExt.snd_add, SplitNullExt.snd_sub,
        SplitNullExt.snd_mk, SplitNullExt.snd_zero, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_zero, coe_evenAct, h_coe_o, coe_mul_evenPart] using h)
  have h_oeee : ∀ x : ↥(𝒮 1), ∀ b c d : ↥(𝒮 0),
      sblExpr 0 0 0 0 (o x) (e b) (e c) (e d) = 0 :=
    fun x b c d ↦ SplitNullExt.ext (by simp [sblExpr_apply, e, o, hee, heo, hoe]) (Subtype.ext <| by
      have h := IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 :=
          𝒮) x.property b.property c.property d.property
      simp only [sblExpr_apply, koszulSign_zero_right, one_smul] at h ⊢
      simpa only [e, o, hee, heo, hoe, SplitNullExt.snd_add, SplitNullExt.snd_sub,
        SplitNullExt.snd_mk, SplitNullExt.snd_zero, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_zero, coe_evenAct, h_coe_o, coe_mul_evenPart] using h)
  rw [hsplit u, hsplit v, hsplit w, hsplit q]
  simp only [sblExpr_add_1, sblExpr_add_2, sblExpr_add_3, sblExpr_add_4,
    h_eeee, h_eeeo, h_eeoe, h_eoee, h_oeee]
  simp [sbl_splitNull_fst0, o]
end EvenOddModule

end BinaryLie
