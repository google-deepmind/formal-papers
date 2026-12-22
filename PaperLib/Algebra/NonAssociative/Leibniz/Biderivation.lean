module

public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Anti-Derivations, Biderivations, and Leibniz Ideals of Right Leibniz Algebras

This module develops Loday's theory of anti-derivations and biderivations for right Leibniz
algebras over arbitrary commutative rings, together with basic structural ideals and series:
the Leibniz kernel, left annihilator, derived series, symmetric Leibniz algebras, the Lie algebra
structure on right Leibniz derivations, the right derivation-module action on anti-derivations,
the right Leibniz algebra structure on biderivations, the canonical inner biderivation
homomorphism, and basis verification criteria.

## Main declarations

- `RightLeibnizAlgebra.IsSymmetric`, `RightLeibnizAlgebra.leibnizKernel`,
  `RightLeibnizAlgebra.leftAnnihilator`, `RightLeibnizAlgebra.derivedSeries`,
  `RightLeibnizAlgebra.IsSolvable`: symmetric Leibniz algebras, Leibniz kernel, left annihilator,
  and derived series.
- `RightLeibnizDerivation.instLieRing`, `RightLeibnizDerivation.instLieAlgebra`,
  `RightLeibnizAlgebra.innerDerivIdeal`: Lie algebra of derivations and its inner derivation
  ideal.
- `RightLeibnizAntiDerivation`, `RightLeibnizAlgebra.leftMul`,
  `RightLeibnizAlgebra.leftMulAntiDeriv`, `RightLeibnizAntiDerivation.map_lie_self`,
  `RightLeibnizAntiDerivation.leibnizKernel_le_ker`, `RightLeibnizAntiDerivation.lieDeriv`:
  anti-derivations, left adjoint anti-derivations, vanishing on the Leibniz kernel, and the
  right `RightLeibnizDerivation` action.
- `RightLeibnizBiderivation`, `RightLeibnizBiderivation.instRightLeibnizRing`,
  `RightLeibnizBiderivation.instRightLeibnizAlgebra`, `RightLeibnizAlgebra.innerBideriv`:
  biderivations as a right Leibniz algebra and the canonical inner biderivation morphism.
- `RightLeibnizDerivation.ofBasis`, `RightLeibnizAntiDerivation.ofBasis`,
  `RightLeibnizBiderivation.ofBasis`: basis criteria on a spanning/basis family.

## References

* Manuel Mancini, *Biderivations of low-dimensional Leibniz algebras*, arXiv:2209.07892 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### Leibniz kernel, left annihilator, symmetric Leibniz algebras, and derived series -/

namespace RightLeibnizAlgebra

section StructuralIdeals

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- A right Leibniz `R`-algebra is symmetric if it also satisfies the left Leibniz identity
`⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`. -/
def IsSymmetric : Prop :=
  have _ := ‹RightLeibnizAlgebra R A›
  ∀ x y z : A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆

/-- The Leibniz kernel `Leib(A) = span_R {⁅x, x⁆ | x ∈ A}` of a right Leibniz `R`-algebra. -/
def leibnizKernel : Submodule R A :=
  Submodule.span R (Set.range fun x : A ↦ ⁅x, x⁆)

/-- The left annihilator `Z_l(A) = {z ∈ A | ∀ x : A, ⁅z, x⁆ = 0}` of a right Leibniz algebra. -/
def leftAnnihilator : Submodule R A where
  carrier := {z : A | ∀ x : A, ⁅z, x⁆ = 0}
  zero_mem' x := RightLeibnizRing.zero_lie x
  add_mem' ha hb x := by rw [RightLeibnizRing.add_lie, ha x, hb x, add_zero]
  smul_mem' r z hz x := by rw [RightLeibnizAlgebra.smul_lie, hz x, smul_zero]

/-- The derived series of a right Leibniz `R`-algebra `A`, defined by `A⁰ = ⊤` and
`A^{k+1} = [A^k, A^k]`. -/
def derivedSeries : ℕ → Submodule R A
  | 0 => ⊤
  | k + 1 => bracketSubmodule R A (derivedSeries k) (derivedSeries k)

/-- A right Leibniz `R`-algebra is solvable if its derived series reaches `⊥`. -/
def IsSolvable : Prop :=
  ∃ k : ℕ, derivedSeries R A k = ⊥

/-- Definitional equality unfolding `RightLeibnizAlgebra.IsSymmetric`. -/
theorem isSymmetric_def :
    IsSymmetric R A = ∀ x y z : A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := rfl

/-- Characterization of symmetric right Leibniz algebras. -/
@[simp, grind =] theorem isSymmetric_iff :
    IsSymmetric R A ↔ ∀ x y z : A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := Iff.rfl

/-- Every Lie algebra is a symmetric right Leibniz algebra. -/
theorem isSymmetric_of_lieAlgebra {L : Type*} [LieRing L] [LieAlgebra R L] :
    IsSymmetric R L :=
  fun x y z ↦ leibniz_lie x y z

variable {R A}

/-- Definitional equality unfolding `RightLeibnizAlgebra.leibnizKernel`. -/
theorem leibnizKernel_def :
    leibnizKernel R A = Submodule.span R (Set.range fun x : A ↦ ⁅x, x⁆) := rfl

/-- Every diagonal bracket `⁅x, x⁆` belongs to `leibnizKernel R A`. -/
theorem lie_self_mem_leibnizKernel (x : A) : ⁅x, x⁆ ∈ leibnizKernel R A :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Every symmetrized bracket `⁅x, y⁆ + ⁅y, x⁆` belongs to `leibnizKernel R A`. -/
theorem lie_add_swap_mem_leibnizKernel (x y : A) :
    ⁅x, y⁆ + ⁅y, x⁆ ∈ leibnizKernel R A := by
  have h : ⁅x + y, x + y⁆ - ⁅x, x⁆ - ⁅y, y⁆ = ⁅x, y⁆ + ⁅y, x⁆ := by
    rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add]
    abel
  rw [← h]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (lie_self_mem_leibnizKernel (x + y))
    (lie_self_mem_leibnizKernel x)) (lie_self_mem_leibnizKernel y)

/-- The Leibniz kernel is contained in the right annihilator. -/
theorem leibnizKernel_le_rightAnnihilator : leibnizKernel R A ≤ rightAnnihilator R A := by
  rw [leibnizKernel_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact lie_self_mem_rightAnnihilator x

/-- Every element of `leibnizKernel R A` annihilates every element of `A` on the right. -/
theorem lie_eq_zero_of_mem_leibnizKernel {z : A} (hz : z ∈ leibnizKernel R A) (x : A) :
    ⁅x, z⁆ = 0 :=
  leibnizKernel_le_rightAnnihilator hz x

/-- `leibnizKernel R A` is closed under right multiplication by arbitrary elements of `A`. -/
theorem lie_mem_leibnizKernel_right {z : A} (hz : z ∈ leibnizKernel R A) (y : A) :
    ⁅z, y⁆ ∈ leibnizKernel R A := by
  change z ∈ Submodule.span R _ at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    have h1 : ⁅⁅x, x⁆, y⁆ = ⁅⁅x, y⁆, x⁆ + ⁅x, ⁅x, y⁆⁆ := RightLeibnizRing.lie_right_leibniz x x y
    rw [h1, add_comm]
    exact lie_add_swap_mem_leibnizKernel x ⁅x, y⁆
  | zero => rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

/-- `leibnizKernel R A` is closed under left multiplication by arbitrary elements of `A`. -/
theorem lie_mem_leibnizKernel_left (x : A) {z : A} (hz : z ∈ leibnizKernel R A) :
    ⁅x, z⁆ ∈ leibnizKernel R A := by
  rw [lie_eq_zero_of_mem_leibnizKernel hz x]
  exact Submodule.zero_mem _

/-- Any two elements of `leibnizKernel R A` have vanishing bracket. -/
theorem lie_eq_zero_of_mem_leibnizKernel_both {u v : A}
    (_hu : u ∈ leibnizKernel R A) (hv : v ∈ leibnizKernel R A) : ⁅u, v⁆ = 0 :=
  lie_eq_zero_of_mem_leibnizKernel hv u

/-- `leibnizKernel R A = ⊥` if and only if `A` has skew-vanishing diagonal brackets `⁅x, x⁆ = 0`. -/
theorem leibnizKernel_eq_bot_iff : leibnizKernel R A = ⊥ ↔ ∀ x : A, ⁅x, x⁆ = 0 := by
  rw [leibnizKernel_def, eq_bot_iff, Submodule.span_le]
  refine ⟨fun h x ↦ (Submodule.mem_bot R).mp (h ⟨x, rfl⟩), ?_⟩
  rintro h _ ⟨x, rfl⟩
  exact (Submodule.mem_bot R).mpr (h x)

@[simp] theorem mem_leftAnnihilator_iff {z : A} :
    z ∈ leftAnnihilator R A ↔ ∀ x : A, ⁅z, x⁆ = 0 := Iff.rfl

/-- The two-sided center equals the intersection `leftAnnihilator R A ⊓ rightAnnihilator R A`. -/
theorem center_eq_leftAnnihilator_inf_rightAnnihilator :
    center R A = leftAnnihilator R A ⊓ rightAnnihilator R A := by
  ext z; exact Iff.rfl

/-- In a symmetric right Leibniz algebra, `leftAnnihilator R A` is closed under right brackets. -/
theorem lie_mem_leftAnnihilator_right_of_isSymmetric (hsym : IsSymmetric R A)
    {z : A} (hz : z ∈ leftAnnihilator R A) (y : A) :
    ⁅z, y⁆ ∈ leftAnnihilator R A := fun x ↦ by
  have h1 := hsym z y x
  rw [hz ⁅y, x⁆, hz x, RightLeibnizRing.lie_zero, add_zero] at h1
  exact h1.symm

/-- In a symmetric right Leibniz algebra, `leftAnnihilator R A` is closed under left brackets. -/
theorem lie_mem_leftAnnihilator_left_of_isSymmetric (hsym : IsSymmetric R A)
    (y : A) {z : A} (hz : z ∈ leftAnnihilator R A) :
    ⁅y, z⁆ ∈ leftAnnihilator R A := fun x ↦ by
  have h1 := hsym y z x
  rw [hz x, hz ⁅y, x⁆, RightLeibnizRing.lie_zero, add_zero] at h1
  exact h1.symm

@[simp] theorem derivedSeries_zero : derivedSeries R A 0 = ⊤ := rfl

@[simp] theorem derivedSeries_succ (k : ℕ) :
    derivedSeries R A (k + 1) = bracketSubmodule R A (derivedSeries R A k) (derivedSeries R A k) :=
  rfl

/-- Each term of the derived series is contained in the previous term. -/
theorem derivedSeries_succ_le (k : ℕ) : derivedSeries R A (k + 1) ≤ derivedSeries R A k := by
  induction k with
  | zero => exact le_top
  | succ _ ih => exact bracketSubmodule_mono ih ih

/-- The derived series is antitone. -/
theorem derivedSeries_antitone : Antitone (derivedSeries R A) :=
  antitone_nat_of_succ_le derivedSeries_succ_le

/-- Every term of the derived series is contained in the corresponding term of the lower central
series. -/
theorem derivedSeries_le_lowerCentralSeries (k : ℕ) :
    derivedSeries R A k ≤ lowerCentralSeries R A k := by
  induction k with
  | zero => exact le_rfl
  | succ _ ih => exact bracketSubmodule_mono ih le_top

/-- Every nilpotent right Leibniz algebra is solvable. -/
theorem IsNilpotent.isSolvable (h : IsNilpotent R A) : IsSolvable R A := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, eq_bot_iff.mpr (hk ▸ derivedSeries_le_lowerCentralSeries k)⟩

end StructuralIdeals

end RightLeibnizAlgebra

/-! ### Lie algebra structure on `RightLeibnizDerivation` -/

namespace RightLeibnizDerivation

section LieStructure

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- `RightLeibnizDerivation R A` forms a Lie ring under `⁅D₁, D₂⁆ = D₁ ∘ D₂ - D₂ ∘ D₁`. -/
instance instLieRing : LieRing (RightLeibnizDerivation R A) where
  bracket D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap
      leibniz' := fun a b ↦ by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap, D₁.map_lie,
          D₂.map_lie, map_add, RightLeibnizRing.sub_lie, RightLeibnizRing.lie_sub]
        abel }
  add_lie _ _ _ := ext fun _ ↦ by
    simp only [add_apply, mk_apply, LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap,
      map_add]
    abel
  lie_add _ _ _ := ext fun _ ↦ by
    simp only [add_apply, mk_apply, LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap,
      map_add]
    abel
  lie_self _ := ext fun _ ↦ sub_self _
  leibniz_lie _ _ _ := ext fun _ ↦ by
    simp only [add_apply, mk_apply, LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap,
      map_sub]
    abel

@[simp] theorem bracket_apply (D₁ D₂ : RightLeibnizDerivation R A) (x : A) :
    ⁅D₁, D₂⁆ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

@[simp] theorem toLinearMap_bracket (D₁ D₂ : RightLeibnizDerivation R A) :
    (⁅D₁, D₂⁆).toLinearMap =
      D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap := rfl

/-- `RightLeibnizDerivation R A` forms a Lie `R`-algebra under the commutator bracket. -/
instance instLieAlgebra : LieAlgebra R (RightLeibnizDerivation R A) where
  lie_smul _ _ _ := ext fun _ ↦ by
    simp only [bracket_apply, smul_apply, map_smul, smul_sub]

/-- Commutator of a derivation `D` with the inner derivation `rightMulDeriv R A y`:
`⁅D, rightMulDeriv R A y⁆ = rightMulDeriv R A (D y)`. -/
@[simp] theorem bracket_rightMulDeriv (D : RightLeibnizDerivation R A) (y : A) :
    ⁅D, RightLeibnizAlgebra.rightMulDeriv R A y⁆ = RightLeibnizAlgebra.rightMulDeriv R A (D y) :=
  ext fun x ↦ by
    simp only [bracket_apply, RightLeibnizAlgebra.rightMulDeriv_apply, D.map_lie]
    abel

/-- Commutator of `rightMulDeriv R A y` with a derivation `D`:
`⁅rightMulDeriv R A y, D⁆ = -rightMulDeriv R A (D y)`. -/
@[simp] theorem rightMulDeriv_bracket (D : RightLeibnizDerivation R A) (y : A) :
    (⁅RightLeibnizAlgebra.rightMulDeriv R A y, D⁆ : RightLeibnizDerivation R A) =
      -RightLeibnizAlgebra.rightMulDeriv R A (D y) := by
  rw [← lie_skew, bracket_rightMulDeriv]

end LieStructure

end RightLeibnizDerivation

namespace RightLeibnizAlgebra

/-- The Lie ideal of inner derivations `{rightMulDeriv R A x | x ∈ A}` inside
`RightLeibnizDerivation R A`. -/
def innerDerivIdeal (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : LieIdeal R (RightLeibnizDerivation R A) where
  carrier := Set.range (rightMulDeriv R A)
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, RightLeibnizDerivation.ext fun z ↦ ?_⟩
    simp [RightLeibnizRing.lie_add]
  zero_mem' := ⟨0, RightLeibnizDerivation.ext fun z ↦ by simp⟩
  smul_mem' r := by
    rintro _ ⟨x, rfl⟩
    refine ⟨r • x, RightLeibnizDerivation.ext fun z ↦ ?_⟩
    simp [RightLeibnizAlgebra.lie_smul]
  lie_mem := by
    rintro D _ ⟨y, rfl⟩
    exact ⟨D y, (RightLeibnizDerivation.bracket_rightMulDeriv D y).symm⟩

@[simp] theorem mem_innerDerivIdeal_iff {R : Type u} {A : Type v} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] {D : RightLeibnizDerivation R A} :
    D ∈ innerDerivIdeal R A ↔ ∃ x : A, rightMulDeriv R A x = D := Iff.rfl

end RightLeibnizAlgebra

/-! ### Anti-derivations of right Leibniz algebras -/

/-- An `R`-linear anti-derivation of a right Leibniz `R`-algebra `A`: an `R`-linear endomorphism `D`
satisfying `D ⁅a, b⁆ = ⁅D a, b⁆ - ⁅D b, a⁆` for all `a, b ∈ A`. -/
structure RightLeibnizAntiDerivation (R : Type u) (A : Type v) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] extends A →ₗ[R] A where
  /-- The anti-derivation identity for the right Leibniz bracket. -/
  antiLeibniz' : ∀ a b : A, toLinearMap ⁅a, b⁆ = ⁅toLinearMap a, b⁆ - ⁅toLinearMap b, a⁆

namespace RightLeibnizAntiDerivation

section Basic

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

attribute [coe] RightLeibnizAntiDerivation.toLinearMap

/-- Coercion from a right Leibniz anti-derivation to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (RightLeibnizAntiDerivation R A) (A →ₗ[R] A) :=
  ⟨RightLeibnizAntiDerivation.toLinearMap⟩

/-- `FunLike` instance on `RightLeibnizAntiDerivation`. -/
instance instFunLike : FunLike (RightLeibnizAntiDerivation R A) A A where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `RightLeibnizAntiDerivation`. -/
instance instLinearMapClass : LinearMapClass (RightLeibnizAntiDerivation R A) R A A where
  map_add D x y := D.toLinearMap.map_add x y
  map_smulₛₗ D r x := D.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (D : RightLeibnizAntiDerivation R A) : D.toFun = ⇑D := rfl

@[simp, norm_cast] theorem coe_toLinearMap (D : RightLeibnizAntiDerivation R A) :
    ⇑(D : A →ₗ[R] A) = D := rfl

@[simp] theorem mk_apply (f : A →ₗ[R] A) (h) (x : A) :
    (⟨f, h⟩ : RightLeibnizAntiDerivation R A) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : A →ₗ[R] A) (h) :
    ((⟨f, h⟩ : RightLeibnizAntiDerivation R A) : A →ₗ[R] A) = f := rfl

/-- Evaluation of an anti-derivation on a bracket `⁅a, b⁆`. -/
@[simp] theorem map_lie (D : RightLeibnizAntiDerivation R A) (a b : A) :
    D ⁅a, b⁆ = ⁅D a, b⁆ - ⁅D b, a⁆ := D.antiLeibniz' a b

/-- Two anti-derivations are equal if they agree pointwise. -/
@[ext] theorem ext {D₁ D₂ : RightLeibnizAntiDerivation R A} (h : ∀ x, D₁ x = D₂ x) :
    D₁ = D₂ := DFunLike.ext D₁ D₂ h

/-- Every anti-derivation vanishes on diagonal brackets `⁅x, x⁆`. -/
theorem map_lie_self (D : RightLeibnizAntiDerivation R A) (x : A) :
    D ⁅x, x⁆ = 0 := by
  rw [map_lie, sub_self]

/-- Every anti-derivation vanishes on the Leibniz kernel `leibnizKernel R A`. -/
theorem leibnizKernel_le_ker (D : RightLeibnizAntiDerivation R A) :
    RightLeibnizAlgebra.leibnizKernel R A ≤ LinearMap.ker (D : A →ₗ[R] A) := by
  rw [RightLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, coe_toLinearMap, map_lie_self]

/-- The zero anti-derivation. -/
instance instZero : Zero (RightLeibnizAntiDerivation R A) := ⟨⟨0, fun _ _ ↦ by simp⟩⟩

/-- Pointwise sum of two anti-derivations. -/
instance instAdd : Add (RightLeibnizAntiDerivation R A) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap + D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.add_apply, coe_toLinearMap, map_lie, RightLeibnizRing.add_lie]
    abel⟩⟩

/-- Pointwise negation of an anti-derivation. -/
instance instNeg : Neg (RightLeibnizAntiDerivation R A) :=
  ⟨fun D ↦ ⟨-D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.neg_apply, coe_toLinearMap, map_lie, RightLeibnizRing.neg_lie]
    abel⟩⟩

/-- Pointwise difference of two anti-derivations. -/
instance instSub : Sub (RightLeibnizAntiDerivation R A) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap - D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.sub_apply, coe_toLinearMap, map_lie, RightLeibnizRing.sub_lie]
    abel⟩⟩

/-- `R`-scalar multiplication on anti-derivations. -/
instance instSMul : SMul R (RightLeibnizAntiDerivation R A) :=
  ⟨fun r D ↦ ⟨r • D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.smul_apply, coe_toLinearMap, map_lie, smul_sub,
      RightLeibnizAlgebra.smul_lie]⟩⟩

/-- `AddCommGroup` structure on `RightLeibnizAntiDerivation R A`. -/
instance instAddCommGroup : AddCommGroup (RightLeibnizAntiDerivation R A) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Module R` structure on `RightLeibnizAntiDerivation R A`. -/
instance instModule : Module R (RightLeibnizAntiDerivation R A) where
  one_smul _ := ext fun _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul R _

@[simp] theorem zero_apply (x : A) : (0 : RightLeibnizAntiDerivation R A) x = 0 := rfl

@[simp] theorem add_apply (D₁ D₂ : RightLeibnizAntiDerivation R A) (x : A) :
    (D₁ + D₂) x = D₁ x + D₂ x := rfl

@[simp] theorem neg_apply (D : RightLeibnizAntiDerivation R A) (x : A) : (-D) x = -D x := rfl

@[simp] theorem sub_apply (D₁ D₂ : RightLeibnizAntiDerivation R A) (x : A) :
    (D₁ - D₂) x = D₁ x - D₂ x := rfl

@[simp] theorem smul_apply (r : R) (D : RightLeibnizAntiDerivation R A) (x : A) :
    (r • D) x = r • D x := rfl

@[simp] theorem toLinearMap_zero : ((0 : RightLeibnizAntiDerivation R A) : A →ₗ[R] A) = 0 := rfl

@[simp] theorem toLinearMap_add (D₁ D₂ : RightLeibnizAntiDerivation R A) :
    ((D₁ + D₂ : _) : A →ₗ[R] A) = (D₁ : A →ₗ[R] A) + D₂ := rfl

@[simp] theorem toLinearMap_neg (D : RightLeibnizAntiDerivation R A) :
    ((-D : _) : A →ₗ[R] A) = -(D : A →ₗ[R] A) := rfl

@[simp] theorem toLinearMap_sub (D₁ D₂ : RightLeibnizAntiDerivation R A) :
    ((D₁ - D₂ : _) : A →ₗ[R] A) = (D₁ : A →ₗ[R] A) - D₂ := rfl

@[simp] theorem toLinearMap_smul (r : R) (D : RightLeibnizAntiDerivation R A) :
    ((r • D : _) : A →ₗ[R] A) = r • (D : A →ₗ[R] A) := rfl

/-- The commutator `[D, d] = D ∘ d - d ∘ D` of an anti-derivation `D` and a derivation `d` is
again an anti-derivation. -/
def lieDeriv (D : RightLeibnizAntiDerivation R A) (d : RightLeibnizDerivation R A) :
    RightLeibnizAntiDerivation R A where
  toLinearMap := D.toLinearMap.comp d.toLinearMap - d.toLinearMap.comp D.toLinearMap
  antiLeibniz' a b := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap,
      RightLeibnizDerivation.coe_toLinearMap, d.map_lie, D.map_lie, map_add, map_sub,
      RightLeibnizRing.sub_lie]
    abel

@[simp] theorem lieDeriv_apply (D : RightLeibnizAntiDerivation R A)
    (d : RightLeibnizDerivation R A) (x : A) :
    D.lieDeriv d x = D (d x) - d (D x) := rfl

@[simp] theorem toLinearMap_lieDeriv (D : RightLeibnizAntiDerivation R A)
    (d : RightLeibnizDerivation R A) :
    (D.lieDeriv d : A →ₗ[R] A) =
      (D : A →ₗ[R] A).comp (d : A →ₗ[R] A) - (d : A →ₗ[R] A).comp (D : A →ₗ[R] A) := rfl

/-- Right Lie-module identity `(D.lieDeriv d₁).lieDeriv d₂ - (D.lieDeriv d₂).lieDeriv d₁ =
D.lieDeriv ⁅d₁, d₂⁆`. -/
theorem lieDeriv_lieDeriv_sub (D : RightLeibnizAntiDerivation R A)
    (d₁ d₂ : RightLeibnizDerivation R A) :
    (D.lieDeriv d₁).lieDeriv d₂ - (D.lieDeriv d₂).lieDeriv d₁ = D.lieDeriv ⁅d₁, d₂⁆ :=
  ext fun x ↦ by
    simp only [sub_apply, lieDeriv_apply, RightLeibnizDerivation.bracket_apply, map_sub]
    abel

end Basic

end RightLeibnizAntiDerivation

namespace RightLeibnizAlgebra

section LeftMul

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Left multiplication `y ↦ ⁅x, y⁆` as an `R`-linear endomorphism of `A`. -/
def leftMul (x : A) : A →ₗ[R] A :=
  ⟨⟨fun y ↦ ⁅x, y⁆, fun y z ↦ RightLeibnizRing.lie_add x y z⟩,
    fun r y ↦ RightLeibnizAlgebra.lie_smul r x y⟩

/-- Left multiplication `y ↦ ⁅x, y⁆` bundled as a `RightLeibnizAntiDerivation R A`. -/
def leftMulAntiDeriv (x : A) : RightLeibnizAntiDerivation R A :=
  ⟨leftMul R A x, fun y z ↦ RightLeibnizRing.lie_leibniz x y z⟩

variable {R A}

@[simp] theorem leftMul_apply (x y : A) : leftMul R A x y = ⁅x, y⁆ := rfl

@[simp] theorem leftMulAntiDeriv_apply (x y : A) : leftMulAntiDeriv R A x y = ⁅x, y⁆ := rfl

@[simp] theorem toLinearMap_leftMulAntiDeriv (x : A) :
    (leftMulAntiDeriv R A x : A →ₗ[R] A) = leftMul R A x := rfl

/-- Commuting `leftMulAntiDeriv R A x` with a derivation `d` gives
`leftMulAntiDeriv R A (-d x)`. -/
@[simp] theorem leftMulAntiDeriv_lieDeriv (x : A) (d : RightLeibnizDerivation R A) :
    (leftMulAntiDeriv R A x).lieDeriv d = leftMulAntiDeriv R A (-d x) :=
  RightLeibnizAntiDerivation.ext fun y ↦ by
    simp only [RightLeibnizAntiDerivation.lieDeriv_apply, leftMulAntiDeriv_apply,
      RightLeibnizDerivation.map_lie, RightLeibnizRing.neg_lie]
    abel

end LeftMul

end RightLeibnizAlgebra

/-! ### Biderivations of right Leibniz algebras -/

/-- A biderivation of a right Leibniz `R`-algebra `A` is a pair `(der, antiDer)` consisting of a
derivation `der` and an anti-derivation `antiDer` satisfying `⁅x, der y⁆ = ⁅x, antiDer y⁆`
for all `x, y ∈ A`. -/
@[ext]
structure RightLeibnizBiderivation (R : Type u) (A : Type v) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] where
  /-- The derivation component `d` of the biderivation. -/
  der : RightLeibnizDerivation R A
  /-- The anti-derivation component `D` of the biderivation. -/
  antiDer : RightLeibnizAntiDerivation R A
  /-- Compatibility identity `⁅x, d y⁆ = ⁅x, D y⁆` for all `x, y ∈ A`. -/
  compat' : ∀ x y : A, ⁅x, der y⁆ = ⁅x, antiDer y⁆

namespace RightLeibnizBiderivation

section AlgebraicStructure

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Compatibility identity `⁅x, b.der y⁆ = ⁅x, b.antiDer y⁆` for a biderivation `b`. -/
@[simp] theorem compat (b : RightLeibnizBiderivation R A) (x y : A) :
    ⁅x, b.der y⁆ = ⁅x, b.antiDer y⁆ := b.compat' x y

/-- The zero biderivation `(0, 0)`. -/
instance instZero : Zero (RightLeibnizBiderivation R A) :=
  ⟨⟨0, 0, fun _ _ ↦ rfl⟩⟩

/-- Componentwise addition of biderivations. -/
instance instAdd : Add (RightLeibnizBiderivation R A) :=
  ⟨fun b₁ b₂ ↦ ⟨b₁.der + b₂.der, b₁.antiDer + b₂.antiDer, fun x y ↦ by
    simp only [RightLeibnizDerivation.add_apply, RightLeibnizAntiDerivation.add_apply,
      RightLeibnizRing.lie_add, compat]⟩⟩

/-- Componentwise negation of a biderivation. -/
instance instNeg : Neg (RightLeibnizBiderivation R A) :=
  ⟨fun b ↦ ⟨-b.der, -b.antiDer, fun x y ↦ by
    simp only [RightLeibnizDerivation.neg_apply, RightLeibnizAntiDerivation.neg_apply,
      RightLeibnizRing.lie_neg, compat]⟩⟩

/-- Componentwise subtraction of biderivations. -/
instance instSub : Sub (RightLeibnizBiderivation R A) :=
  ⟨fun b₁ b₂ ↦ ⟨b₁.der - b₂.der, b₁.antiDer - b₂.antiDer, fun x y ↦ by
    simp only [RightLeibnizDerivation.sub_apply, RightLeibnizAntiDerivation.sub_apply,
      RightLeibnizRing.lie_sub, compat]⟩⟩

/-- Componentwise `R`-scalar multiplication on biderivations. -/
instance instSMul : SMul R (RightLeibnizBiderivation R A) :=
  ⟨fun r b ↦ ⟨r • b.der, r • b.antiDer, fun x y ↦ by
    simp only [RightLeibnizDerivation.smul_apply, RightLeibnizAntiDerivation.smul_apply,
      RightLeibnizAlgebra.lie_smul, compat]⟩⟩

/-- The Loday right Leibniz bracket `⁅(d, D), (d', D')⁆ = (⁅d, d'⁆, D.lieDeriv d')` on
biderivations. -/
instance instBracket : Bracket (RightLeibnizBiderivation R A) (RightLeibnizBiderivation R A) where
  bracket b₁ b₂ :=
    { der := ⁅b₁.der, b₂.der⁆
      antiDer := b₁.antiDer.lieDeriv b₂.der
      compat' := fun x y ↦ by
        have h1 : ⁅x, b₁.der (b₂.der y)⁆ = ⁅x, b₁.antiDer (b₂.der y)⁆ := b₁.compat x (b₂.der y)
        have h2 : b₂.der ⁅x, b₁.der y⁆ = b₂.der ⁅x, b₁.antiDer y⁆ :=
          congrArg b₂.der (b₁.compat x y)
        rw [RightLeibnizDerivation.map_lie, RightLeibnizDerivation.map_lie] at h2
        have h3 : ⁅b₂.der x, b₁.der y⁆ = ⁅b₂.der x, b₁.antiDer y⁆ := b₁.compat (b₂.der x) y
        rw [← h3] at h2
        have h4 : ⁅x, b₂.der (b₁.der y)⁆ = ⁅x, b₂.der (b₁.antiDer y)⁆ := add_left_cancel h2
        simp only [RightLeibnizDerivation.bracket_apply, RightLeibnizAntiDerivation.lieDeriv_apply,
          RightLeibnizRing.lie_sub]
        rw [h1, h4] }

@[simp] theorem zero_der : (0 : RightLeibnizBiderivation R A).der = 0 := rfl

@[simp] theorem zero_antiDer : (0 : RightLeibnizBiderivation R A).antiDer = 0 := rfl

@[simp] theorem add_der (b₁ b₂ : RightLeibnizBiderivation R A) :
    (b₁ + b₂).der = b₁.der + b₂.der := rfl

@[simp] theorem add_antiDer (b₁ b₂ : RightLeibnizBiderivation R A) :
    (b₁ + b₂).antiDer = b₁.antiDer + b₂.antiDer := rfl

@[simp] theorem neg_der (b : RightLeibnizBiderivation R A) : (-b).der = -b.der := rfl

@[simp] theorem neg_antiDer (b : RightLeibnizBiderivation R A) :
    (-b).antiDer = -b.antiDer := rfl

@[simp] theorem sub_der (b₁ b₂ : RightLeibnizBiderivation R A) :
    (b₁ - b₂).der = b₁.der - b₂.der := rfl

@[simp] theorem sub_antiDer (b₁ b₂ : RightLeibnizBiderivation R A) :
    (b₁ - b₂).antiDer = b₁.antiDer - b₂.antiDer := rfl

@[simp] theorem smul_der (r : R) (b : RightLeibnizBiderivation R A) :
    (r • b).der = r • b.der := rfl

@[simp] theorem smul_antiDer (r : R) (b : RightLeibnizBiderivation R A) :
    (r • b).antiDer = r • b.antiDer := rfl

@[simp] theorem bracket_der (b₁ b₂ : RightLeibnizBiderivation R A) :
    ⁅b₁, b₂⁆.der = ⁅b₁.der, b₂.der⁆ := rfl

@[simp] theorem bracket_antiDer (b₁ b₂ : RightLeibnizBiderivation R A) :
    ⁅b₁, b₂⁆.antiDer = b₁.antiDer.lieDeriv b₂.der := rfl

/-- `AddCommGroup` structure on `RightLeibnizBiderivation R A`. -/
instance instAddCommGroup : AddCommGroup (RightLeibnizBiderivation R A) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `RightLeibnizRing` structure on `RightLeibnizBiderivation R A`. -/
instance instRightLeibnizRing : RightLeibnizRing (RightLeibnizBiderivation R A) where
  add_lie _ _ _ := by
    ext x
    · simp only [bracket_der, add_der, add_lie, RightLeibnizDerivation.add_apply]
    · simp only [bracket_antiDer, add_antiDer, RightLeibnizAntiDerivation.add_apply,
        RightLeibnizAntiDerivation.lieDeriv_apply, map_add]
      abel
  lie_add _ _ _ := by
    ext x
    · simp only [bracket_der, add_der, lie_add, RightLeibnizDerivation.add_apply]
    · simp only [bracket_antiDer, add_der, add_antiDer, RightLeibnizAntiDerivation.add_apply,
        RightLeibnizAntiDerivation.lieDeriv_apply, RightLeibnizDerivation.add_apply, map_add]
      abel
  lie_leibniz b₁ b₂ b₃ := by
    ext x
    · rw [sub_der, RightLeibnizDerivation.sub_apply]
      repeat rw [bracket_der]
      repeat rw [RightLeibnizDerivation.bracket_apply]
      repeat rw [map_sub]
      abel
    · rw [sub_antiDer, RightLeibnizAntiDerivation.sub_apply]
      repeat rw [bracket_antiDer]
      repeat rw [bracket_der]
      repeat rw [RightLeibnizAntiDerivation.lieDeriv_apply]
      repeat rw [RightLeibnizDerivation.bracket_apply]
      repeat rw [map_sub]
      abel

/-- `RightLeibnizAlgebra R` structure on `RightLeibnizBiderivation R A`. -/
instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (RightLeibnizBiderivation R A) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _
  smul_lie r b₁ b₂ := by
    ext x
    · simp only [bracket_der, smul_der, smul_lie]
    · simp only [bracket_antiDer, smul_antiDer, RightLeibnizAntiDerivation.smul_apply,
        RightLeibnizAntiDerivation.lieDeriv_apply, map_smul, smul_sub]
  lie_smul r b₁ b₂ := by
    ext x
    · simp only [bracket_der, smul_der, lie_smul]
    · simp only [bracket_antiDer, smul_der, smul_antiDer, RightLeibnizAntiDerivation.smul_apply,
        RightLeibnizAntiDerivation.lieDeriv_apply, RightLeibnizDerivation.smul_apply, map_smul,
        smul_sub]

/-- Projection from `RightLeibnizBiderivation R A` onto `RightLeibnizDerivation R A` as a
right Leibniz algebra homomorphism. -/
def derHom : RightLeibnizHom R (RightLeibnizBiderivation R A) (RightLeibnizDerivation R A) where
  toFun b := b.der
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' _ _ := rfl

@[simp] theorem derHom_apply (b : RightLeibnizBiderivation R A) : derHom b = b.der := rfl

end AlgebraicStructure

end RightLeibnizBiderivation

namespace RightLeibnizAlgebra

section InnerBideriv

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- The canonical inner biderivation homomorphism
`x ↦ (-rightMulDeriv R A x, leftMulAntiDeriv R A x)`
from `A` into `RightLeibnizBiderivation R A`. -/
def innerBideriv : RightLeibnizHom R A (RightLeibnizBiderivation R A) where
  toFun x :=
    { der := -rightMulDeriv R A x
      antiDer := leftMulAntiDeriv R A x
      compat' := fun y z ↦ by
        simp only [RightLeibnizDerivation.neg_apply, rightMulDeriv_apply,
          leftMulAntiDeriv_apply, RightLeibnizRing.lie_neg]
        have h := RightLeibnizRing.lie_lie_add_swap y z x
        rw [RightLeibnizRing.lie_add, add_comm] at h
        exact neg_eq_of_add_eq_zero_left h }
  map_add' x y := by
    ext z
    · simp only [RightLeibnizDerivation.neg_apply, rightMulDeriv_apply,
        RightLeibnizBiderivation.add_der, RightLeibnizDerivation.add_apply,
        RightLeibnizRing.lie_add]
      abel
    · simp only [leftMulAntiDeriv_apply, RightLeibnizBiderivation.add_antiDer,
        RightLeibnizAntiDerivation.add_apply, RightLeibnizRing.add_lie]
  map_smul' r x := by
    ext z
    · simp only [RightLeibnizDerivation.neg_apply, rightMulDeriv_apply,
        RightLeibnizBiderivation.smul_der, RightLeibnizDerivation.smul_apply,
        RightLeibnizAlgebra.lie_smul, smul_neg, RingHom.id_apply]
    · simp only [leftMulAntiDeriv_apply, RightLeibnizBiderivation.smul_antiDer,
        RightLeibnizAntiDerivation.smul_apply, RightLeibnizAlgebra.smul_lie, RingHom.id_apply]
  map_lie' x y := by
    ext z
    · simp only [RightLeibnizDerivation.neg_apply, rightMulDeriv_apply,
        RightLeibnizBiderivation.bracket_der, RightLeibnizDerivation.bracket_apply,
        RightLeibnizRing.lie_neg, RightLeibnizRing.neg_lie, RightLeibnizRing.lie_leibniz]
      abel
    · simp only [leftMulAntiDeriv_apply, RightLeibnizBiderivation.bracket_antiDer,
        RightLeibnizAntiDerivation.lieDeriv_apply, RightLeibnizDerivation.neg_apply,
        rightMulDeriv_apply, RightLeibnizRing.lie_neg]
      have hswap := RightLeibnizRing.lie_lie_add_swap x y z
      rw [RightLeibnizRing.lie_add] at hswap
      have hneg : ⁅x, ⁅y, z⁆⁆ = -⁅x, ⁅z, y⁆⁆ := eq_neg_of_add_eq_zero_left hswap
      rw [RightLeibnizRing.lie_right_leibniz, hneg]
      abel

variable {R A}

@[simp] theorem innerBideriv_apply_der (x : A) :
    (innerBideriv R A x).der = -rightMulDeriv R A x := rfl

@[simp] theorem innerBideriv_apply_antiDer (x : A) :
    (innerBideriv R A x).antiDer = leftMulAntiDeriv R A x := rfl

end InnerBideriv

end RightLeibnizAlgebra

/-! ### Basis criteria for derivations, anti-derivations, and biderivations -/

namespace RightLeibnizDerivation

/-- An `R`-linear endomorphism `f` is a right Leibniz derivation if and only if it satisfies the
Leibniz identity on all pairs of elements of a basis `b`. -/
def ofBasis {R : Type u} {A : Type v} {ι : Type w} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)
    (f : A →ₗ[R] A) (h : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), b j⁆ + ⁅b i, f (b j)⁆) :
    RightLeibnizDerivation R A where
  toLinearMap := f
  leibniz' x y := by
    have hx : ∀ j : ι, f ⁅x, b j⁆ = ⁅f x, b j⁆ + ⁅x, f (b j)⁆ := fun j ↦ by
      let lhs : A →ₗ[R] A := f.comp (RightLeibnizAlgebra.rightMul R A (b j))
      let rhs : A →ₗ[R] A :=
        (RightLeibnizAlgebra.rightMul R A (b j)).comp f +
          RightLeibnizAlgebra.rightMul R A (f (b j))
      exact LinearMap.congr_fun (b.ext (f₁ := lhs) (f₂ := rhs) fun i ↦ h i j) x
    let lhs₂ : A →ₗ[R] A := f.comp (RightLeibnizAlgebra.leftMul R A x)
    let rhs₂ : A →ₗ[R] A :=
      RightLeibnizAlgebra.leftMul R A (f x) +
        (RightLeibnizAlgebra.leftMul R A x).comp f
    exact LinearMap.congr_fun (b.ext (f₁ := lhs₂) (f₂ := rhs₂) fun j ↦ hx j) y

@[simp] theorem ofBasis_apply {R : Type u} {A : Type v} {ι : Type w} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)
    (f : A →ₗ[R] A)
    (h : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), b j⁆ + ⁅b i, f (b j)⁆) (x : A) :
    ofBasis b f h x = f x := rfl

end RightLeibnizDerivation

namespace RightLeibnizAntiDerivation

/-- An `R`-linear endomorphism `f` is a right Leibniz anti-derivation if and only if it satisfies
the anti-derivation identity on all pairs of elements of a basis `b`. -/
def ofBasis {R : Type u} {A : Type v} {ι : Type w} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)
    (f : A →ₗ[R] A) (h : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), b j⁆ - ⁅f (b j), b i⁆) :
    RightLeibnizAntiDerivation R A where
  toLinearMap := f
  antiLeibniz' x y := by
    have hx : ∀ j : ι, f ⁅x, b j⁆ = ⁅f x, b j⁆ - ⁅f (b j), x⁆ := fun j ↦ by
      let lhs : A →ₗ[R] A := f.comp (RightLeibnizAlgebra.rightMul R A (b j))
      let rhs : A →ₗ[R] A :=
        (RightLeibnizAlgebra.rightMul R A (b j)).comp f -
          RightLeibnizAlgebra.leftMul R A (f (b j))
      exact LinearMap.congr_fun (b.ext (f₁ := lhs) (f₂ := rhs) fun i ↦ h i j) x
    let lhs₂ : A →ₗ[R] A := f.comp (RightLeibnizAlgebra.leftMul R A x)
    let rhs₂ : A →ₗ[R] A :=
      RightLeibnizAlgebra.leftMul R A (f x) -
        (RightLeibnizAlgebra.rightMul R A x).comp f
    exact LinearMap.congr_fun (b.ext (f₁ := lhs₂) (f₂ := rhs₂) fun j ↦ hx j) y

@[simp] theorem ofBasis_apply {R : Type u} {A : Type v} {ι : Type w} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)
    (f : A →ₗ[R] A)
    (h : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), b j⁆ - ⁅f (b j), b i⁆) (x : A) :
    ofBasis b f h x = f x := rfl

end RightLeibnizAntiDerivation

namespace RightLeibnizBiderivation

/-- Constructs a `RightLeibnizBiderivation R A` from a derivation `d` and an anti-derivation `D`
whose compatibility condition `⁅b i, d (b j)⁆ = ⁅b i, D (b j)⁆` holds on all pairs of a
basis `b`. -/
def ofBasis {R : Type u} {A : Type v} {ι : Type w} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)
    (d : RightLeibnizDerivation R A) (D : RightLeibnizAntiDerivation R A)
    (h : ∀ i j : ι, ⁅b i, d (b j)⁆ = ⁅b i, D (b j)⁆) :
    RightLeibnizBiderivation R A where
  der := d
  antiDer := D
  compat' x y := by
    have hx : ∀ j : ι, ⁅x, d (b j)⁆ = ⁅x, D (b j)⁆ := fun j ↦ by
      let lhs : A →ₗ[R] A := RightLeibnizAlgebra.rightMul R A (d (b j))
      let rhs : A →ₗ[R] A := RightLeibnizAlgebra.rightMul R A (D (b j))
      exact LinearMap.congr_fun (b.ext (f₁ := lhs) (f₂ := rhs) fun i ↦ h i j) x
    let lhs₂ : A →ₗ[R] A := (RightLeibnizAlgebra.leftMul R A x).comp (d : A →ₗ[R] A)
    let rhs₂ : A →ₗ[R] A := (RightLeibnizAlgebra.leftMul R A x).comp (D : A →ₗ[R] A)
    exact LinearMap.congr_fun (b.ext (f₁ := lhs₂) (f₂ := rhs₂) fun j ↦ hx j) y

@[simp] theorem ofBasis_der {R : Type u} {A : Type v} {ι : Type w} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)
    (d : RightLeibnizDerivation R A) (D : RightLeibnizAntiDerivation R A)
    (h : ∀ i j : ι, ⁅b i, d (b j)⁆ = ⁅b i, D (b j)⁆) :
    (ofBasis b d D h).der = d := rfl

@[simp] theorem ofBasis_antiDer {R : Type u} {A : Type v} {ι : Type w} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)
    (d : RightLeibnizDerivation R A) (D : RightLeibnizAntiDerivation R A)
    (h : ∀ i j : ι, ⁅b i, d (b j)⁆ = ⁅b i, D (b j)⁆) :
    (ofBasis b d D h).antiDer = D := rfl

end RightLeibnizBiderivation
