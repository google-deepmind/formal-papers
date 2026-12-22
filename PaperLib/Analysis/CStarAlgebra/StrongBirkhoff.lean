/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Strong Birkhoff--James Orthogonality and the Stampfli--Magajna--Bhatia--Šemrl Theorem

This module develops Arambašić and Rajić's strong Birkhoff--James orthogonality and its mutual
symmetrization on right seminormed modules over algebras, general seminormed rings, complex
$C^*$-algebras, finite $\ell^\infty$ direct sums, and complex matrix algebras
$\mathrm{M}_n(\mathbb{C})$.

Given a right action of `A` on a seminormed additive group `E`,
`CStarModule.IsStrongBirkhoffOrthogonal A x y` asserts `‖x‖ ≤ ‖x + MulOpposite.op c • y‖` for all
`c : A`. Specializing to `A` acting on itself by right multiplication yields
`CStarAlgebra.IsStrongBirkhoffOrthogonal a b` (`∀ c : A, ‖a‖ ≤ ‖a + b * c‖`) and its symmetric
version `CStarAlgebra.IsMutualStrongBirkhoffOrthogonal a b`. On `Matrix n n ℂ` equipped with the
$\ell^2$-operator $C^*$-norm (`Matrix.Norms.L2Operator`) for `[Nonempty n]`, the strong
Stampfli--Magajna--Bhatia--Šemrl theorem characterizes `CStarAlgebra.IsStrongBirkhoffOrthogonal A B`
by the existence of a unit vector `x : EuclideanSpace ℂ n` attaining `‖toEuclideanLin A x‖ = ‖A‖`
and satisfying `Bᴴ *ᵥ (A *ᵥ x.ofLp) = 0`; when `A.rank = 1`, both strong and mutual strong
Birkhoff--James orthogonality collapse to `Aᴴ * B = 0`.

## Main declarations

* `CStarModule.IsStrongBirkhoffOrthogonal`, `CStarModule.IsMutualStrongBirkhoffOrthogonal`:
  strong and mutual strong Birkhoff--James orthogonality on right modules.
* `CStarAlgebra.IsStrongBirkhoffOrthogonal`, `CStarAlgebra.IsMutualStrongBirkhoffOrthogonal`:
  strong and mutual strong Birkhoff--James orthogonality on seminormed rings and $C^*$-algebras.
* `CStarAlgebra.IsStrongBirkhoffOrthogonal.isBirkhoffOrthogonal`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_self_iff`,
  `CStarAlgebra.IsStrongBirkhoffOrthogonal.eq_zero_of_isUnit`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_complex_iff`: implication to scalar Birkhoff--James
  orthogonality, self-orthogonality, unit annihilation, and characterization on `ℂ`.
* `CStarAlgebra.isStrongBirkhoffOrthogonal_smul_pos_iff`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_unitary_mul_iff`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_ringEquiv_iff`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_starAlgEquiv_iff`: invariance under positive real
  scalars, left/right unitary multiplication, isometric ring equivalences, and $*$-algebra
  equivalences.
* `CStarAlgebra.isStrongBirkhoffOrthogonal_pi_iff`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_prod_iff`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_piSingle_iff`,
  `CStarAlgebra.isStrongBirkhoffOrthogonal_piSingle_add_piSingle_iff`: characterizations on finite
  `Pi` and `Prod` types, single-summand embeddings, and two-coordinate block embeddings.
* `Matrix.isStrongBirkhoffOrthogonal_iff_exists_unit_norm_eq_and_conjTranspose_mulVec_eq_zero`,
  `Matrix.isStrongBirkhoffOrthogonal_iff_exists_unit_toEuclideanLin`: strong
  Stampfli--Magajna--Bhatia--Šemrl theorem on `Matrix n n ℂ`.
* `Matrix.isStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one`,
  `Matrix.isMutualStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one`:
  rank-one characterization on `Matrix n n ℂ`.
* `Matrix.exists_isStrongBirkhoffOrthogonal_and_not_symm_fin_two`: explicit asymmetry witness on
  `Matrix (Fin 2) (Fin 2) ℂ`.

## References

* Bojan Kuzma, Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^\ast$-algebras*, arXiv:2605.08096 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix
open MulOpposite Filter Topology

/-! ### Right-module strong Birkhoff--James orthogonality -/

namespace CStarModule

section Defs

variable (A : Type*) {E : Type*} [SeminormedAddCommGroup E] [SMul Aᵐᵒᵖ E]

/-- An element `x` in a seminormed right `A`-module `E` is **strongly Birkhoff--James orthogonal**
to `y` if `‖x‖ ≤ ‖x + MulOpposite.op c • y‖` for every `c : A`. -/
def IsStrongBirkhoffOrthogonal (x y : E) : Prop :=
  ∀ c : A, ‖x‖ ≤ ‖x + MulOpposite.op c • y‖

/-- Elements `x` and `y` in a seminormed right `A`-module `E` are **mutually strongly
Birkhoff--James orthogonal** if each is strongly Birkhoff--James orthogonal to the other. -/
def IsMutualStrongBirkhoffOrthogonal (x y : E) : Prop :=
  IsStrongBirkhoffOrthogonal A x y ∧ IsStrongBirkhoffOrthogonal A y x

variable {A}

/-- Defining characterization of `CStarModule.IsStrongBirkhoffOrthogonal`. -/
theorem isStrongBirkhoffOrthogonal_def {x y : E} :
    IsStrongBirkhoffOrthogonal A x y ↔ ∀ c : A, ‖x‖ ≤ ‖x + MulOpposite.op c • y‖ :=
  Iff.rfl

/-- Defining characterization of `CStarModule.IsMutualStrongBirkhoffOrthogonal`. -/
theorem isMutualStrongBirkhoffOrthogonal_def {x y : E} :
    IsMutualStrongBirkhoffOrthogonal A x y ↔
      IsStrongBirkhoffOrthogonal A x y ∧ IsStrongBirkhoffOrthogonal A y x :=
  Iff.rfl

/-- Zero is strongly Birkhoff--James orthogonal on the left to every module element. -/
@[simp, grind .]
theorem isStrongBirkhoffOrthogonal_zero_left (y : E) :
    IsStrongBirkhoffOrthogonal A (0 : E) y :=
  fun _ ↦ by simp

/-- Any module element of seminorm zero is strongly Birkhoff--James orthogonal to every element. -/
theorem isStrongBirkhoffOrthogonal_of_norm_eq_zero {x : E} (hx : ‖x‖ = 0) (y : E) :
    IsStrongBirkhoffOrthogonal A x y :=
  fun _ ↦ by simp [hx]

/-- Mutual strong Birkhoff--James orthogonality on right modules is symmetric. -/
theorem IsMutualStrongBirkhoffOrthogonal.symm {x y : E}
    (h : IsMutualStrongBirkhoffOrthogonal A x y) :
    IsMutualStrongBirkhoffOrthogonal A y x :=
  And.symm h

/-- Symmetry equivalence for `CStarModule.IsMutualStrongBirkhoffOrthogonal`. -/
theorem isMutualStrongBirkhoffOrthogonal_comm {x y : E} :
    IsMutualStrongBirkhoffOrthogonal A x y ↔ IsMutualStrongBirkhoffOrthogonal A y x :=
  and_comm

end Defs

section ZeroRight

variable (A : Type*) {E : Type*} [SeminormedAddCommGroup E] [SMulZeroClass Aᵐᵒᵖ E]

/-- Every module element is strongly Birkhoff--James orthogonal to zero. -/
@[simp, grind .]
theorem isStrongBirkhoffOrthogonal_zero_right (x : E) :
    IsStrongBirkhoffOrthogonal A x (0 : E) :=
  fun _ ↦ by simp

/-- Zero is mutually strongly Birkhoff--James orthogonal on the left to every module element. -/
@[simp, grind .]
theorem isMutualStrongBirkhoffOrthogonal_zero_left (y : E) :
    IsMutualStrongBirkhoffOrthogonal A (0 : E) y :=
  ⟨isStrongBirkhoffOrthogonal_zero_left y, isStrongBirkhoffOrthogonal_zero_right A y⟩

/-- Every module element is mutually strongly Birkhoff--James orthogonal to zero. -/
@[simp, grind .]
theorem isMutualStrongBirkhoffOrthogonal_zero_right (x : E) :
    IsMutualStrongBirkhoffOrthogonal A x (0 : E) :=
  ⟨isStrongBirkhoffOrthogonal_zero_right A x, isStrongBirkhoffOrthogonal_zero_left x⟩

end ZeroRight

end CStarModule

/-! ### Strong Birkhoff--James orthogonality on seminormed rings and $C^*$-algebras -/

namespace CStarAlgebra

section Mul

variable {A : Type*} [SeminormedAddCommGroup A] [Mul A]

/-- An element `a` in a seminormed type `A` with multiplication is **strongly Birkhoff--James
orthogonal** to `b` if `‖a‖ ≤ ‖a + b * c‖` for all `c : A`. -/
def IsStrongBirkhoffOrthogonal (a b : A) : Prop :=
  ∀ c : A, ‖a‖ ≤ ‖a + b * c‖

/-- Elements `a` and `b` are **mutually strongly Birkhoff--James orthogonal** if
`IsStrongBirkhoffOrthogonal a b` and `IsStrongBirkhoffOrthogonal b a`. -/
def IsMutualStrongBirkhoffOrthogonal (a b : A) : Prop :=
  IsStrongBirkhoffOrthogonal a b ∧ IsStrongBirkhoffOrthogonal b a

/-- Defining characterization of `CStarAlgebra.IsStrongBirkhoffOrthogonal`. -/
theorem isStrongBirkhoffOrthogonal_def {a b : A} :
    IsStrongBirkhoffOrthogonal a b ↔ ∀ c : A, ‖a‖ ≤ ‖a + b * c‖ :=
  Iff.rfl

/-- Defining characterization of `CStarAlgebra.IsMutualStrongBirkhoffOrthogonal`. -/
theorem isMutualStrongBirkhoffOrthogonal_def {a b : A} :
    IsMutualStrongBirkhoffOrthogonal a b ↔
      IsStrongBirkhoffOrthogonal a b ∧ IsStrongBirkhoffOrthogonal b a :=
  Iff.rfl

/-- Compatibility of `CStarModule.IsStrongBirkhoffOrthogonal A a b` with
`CStarAlgebra.IsStrongBirkhoffOrthogonal a b` when `A` acts on itself on the right. -/
@[simp]
theorem cstarModule_isStrongBirkhoffOrthogonal_iff {a b : A} :
    CStarModule.IsStrongBirkhoffOrthogonal A a b ↔ IsStrongBirkhoffOrthogonal a b :=
  Iff.rfl

/-- Compatibility of `CStarModule.IsMutualStrongBirkhoffOrthogonal A a b` with
`CStarAlgebra.IsMutualStrongBirkhoffOrthogonal a b` when `A` acts on itself on the right. -/
@[simp]
theorem cstarModule_isMutualStrongBirkhoffOrthogonal_iff {a b : A} :
    CStarModule.IsMutualStrongBirkhoffOrthogonal A a b ↔ IsMutualStrongBirkhoffOrthogonal a b :=
  Iff.rfl

/-- Zero is strongly Birkhoff--James orthogonal on the left to every element. -/
@[simp, grind .]
theorem isStrongBirkhoffOrthogonal_zero_left (b : A) :
    IsStrongBirkhoffOrthogonal (0 : A) b :=
  fun _ ↦ by simp

/-- Any element of seminorm zero is strongly Birkhoff--James orthogonal to every element. -/
theorem isStrongBirkhoffOrthogonal_of_norm_eq_zero {a : A} (ha : ‖a‖ = 0) (b : A) :
    IsStrongBirkhoffOrthogonal a b :=
  fun _ ↦ by simp [ha]

/-- Mutual strong Birkhoff--James orthogonality is symmetric. -/
theorem IsMutualStrongBirkhoffOrthogonal.symm {a b : A}
    (h : IsMutualStrongBirkhoffOrthogonal a b) :
    IsMutualStrongBirkhoffOrthogonal b a :=
  And.symm h

/-- Symmetry equivalence for `CStarAlgebra.IsMutualStrongBirkhoffOrthogonal`. -/
theorem isMutualStrongBirkhoffOrthogonal_comm {a b : A} :
    IsMutualStrongBirkhoffOrthogonal a b ↔ IsMutualStrongBirkhoffOrthogonal b a :=
  and_comm

/-- Isometric ring equivalences preserve and reflect `IsStrongBirkhoffOrthogonal`. -/
theorem isStrongBirkhoffOrthogonal_ringEquiv_iff {B : Type*} [SeminormedAddCommGroup B] [Mul B]
    (e : A ≃+* B) (he : Isometry e) {a b : A} :
    IsStrongBirkhoffOrthogonal (e a) (e b) ↔ IsStrongBirkhoffOrthogonal a b := by
  have hnorm : ∀ x : A, ‖e x‖ = ‖x‖ := fun x ↦ by
    simpa [dist_zero_right] using he.dist_eq x 0
  refine ⟨fun h c ↦ ?_, fun h d ↦ ?_⟩
  · have hc := h (e c)
    rwa [← map_mul, ← map_add, hnorm, hnorm] at hc
  · have hd := h (e.symm d)
    have hmul : e a + e b * d = e (a + b * e.symm d) := by
      rw [map_add, map_mul, RingEquiv.apply_symm_apply]
    rwa [hmul, hnorm, hnorm]

/-- Isometric ring equivalences preserve and reflect `IsMutualStrongBirkhoffOrthogonal`. -/
theorem isMutualStrongBirkhoffOrthogonal_ringEquiv_iff {B : Type*} [SeminormedAddCommGroup B]
    [Mul B] (e : A ≃+* B) (he : Isometry e) {a b : A} :
    IsMutualStrongBirkhoffOrthogonal (e a) (e b) ↔ IsMutualStrongBirkhoffOrthogonal a b := by
  simp only [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_ringEquiv_iff e he]

end Mul

section NonUnitalSeminormedRing

variable {A : Type*} [NonUnitalSeminormedRing A]

/-- Every element of a non-unital seminormed ring is strongly Birkhoff--James orthogonal to zero. -/
@[simp, grind .]
theorem isStrongBirkhoffOrthogonal_zero_right (a : A) :
    IsStrongBirkhoffOrthogonal a (0 : A) :=
  fun _ ↦ by simp

/-- Zero is mutually strongly Birkhoff--James orthogonal on the left to every element. -/
@[simp, grind .]
theorem isMutualStrongBirkhoffOrthogonal_zero_left (b : A) :
    IsMutualStrongBirkhoffOrthogonal (0 : A) b :=
  ⟨isStrongBirkhoffOrthogonal_zero_left b, isStrongBirkhoffOrthogonal_zero_right b⟩

/-- Every element is mutually strongly Birkhoff--James orthogonal to zero. -/
@[simp, grind .]
theorem isMutualStrongBirkhoffOrthogonal_zero_right (a : A) :
    IsMutualStrongBirkhoffOrthogonal a (0 : A) :=
  ⟨isStrongBirkhoffOrthogonal_zero_right a, isStrongBirkhoffOrthogonal_zero_left a⟩

@[simp]
theorem isStrongBirkhoffOrthogonal_neg_left {a b : A} :
    IsStrongBirkhoffOrthogonal (-a) b ↔ IsStrongBirkhoffOrthogonal a b := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (-c)
    have heq : -a + b * -c = -(a + b * c) := by rw [mul_neg, ← neg_add]
    rwa [norm_neg, heq, norm_neg] at hc
  · have hc := h (-c)
    have heq : -a + b * c = -(a + b * -c) := by simp [mul_neg, add_comm]
    rwa [norm_neg, heq, norm_neg]

@[simp]
theorem isStrongBirkhoffOrthogonal_neg_right {a b : A} :
    IsStrongBirkhoffOrthogonal a (-b) ↔ IsStrongBirkhoffOrthogonal a b := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · simpa using h (-c)
  · simpa [neg_mul, ← mul_neg] using h (-c)

@[simp]
theorem isMutualStrongBirkhoffOrthogonal_neg_left {a b : A} :
    IsMutualStrongBirkhoffOrthogonal (-a) b ↔ IsMutualStrongBirkhoffOrthogonal a b := by
  simp [isMutualStrongBirkhoffOrthogonal_def]

@[simp]
theorem isMutualStrongBirkhoffOrthogonal_neg_right {a b : A} :
    IsMutualStrongBirkhoffOrthogonal a (-b) ↔ IsMutualStrongBirkhoffOrthogonal a b := by
  simp [isMutualStrongBirkhoffOrthogonal_def]

end NonUnitalSeminormedRing

section ScalarImplication

/-- In a unital seminormed algebra over a semiring `𝕜`, strong Birkhoff--James orthogonality
implies scalar Birkhoff--James orthogonality over `𝕜`. -/
theorem IsStrongBirkhoffOrthogonal.isBirkhoffOrthogonal_of_scalar (𝕜 : Type*) [Semiring 𝕜]
    {A : Type*} [SeminormedRing A] [Module 𝕜 A] [SMulCommClass 𝕜 A A] {a b : A}
    (h : IsStrongBirkhoffOrthogonal a b) : NormedSpace.IsBirkhoffOrthogonal 𝕜 a b :=
  NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ by
    simpa only [mul_smul_comm, mul_one] using h (c • (1 : A))

/-- In a unital seminormed `ℂ`-module ring, strong Birkhoff--James orthogonality implies complex
scalar Birkhoff--James orthogonality `NormedSpace.IsBirkhoffOrthogonal ℂ a b`. -/
theorem IsStrongBirkhoffOrthogonal.isBirkhoffOrthogonal {A : Type*} [SeminormedRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] {a b : A} (h : IsStrongBirkhoffOrthogonal a b) :
    NormedSpace.IsBirkhoffOrthogonal ℂ a b :=
  h.isBirkhoffOrthogonal_of_scalar ℂ

end ScalarImplication

section NormedRing

variable {A : Type*} [NormedRing A]

/-- In a unital normed ring, an element is strongly Birkhoff--James orthogonal to itself if and
only if it is zero. -/
@[simp, grind =]
theorem isStrongBirkhoffOrthogonal_self_iff {a : A} :
    IsStrongBirkhoffOrthogonal a a ↔ a = 0 := by
  refine ⟨fun h ↦ norm_le_zero_iff.mp ?_, ?_⟩
  · simpa using h (-1)
  · rintro rfl
    exact isStrongBirkhoffOrthogonal_zero_left 0

/-- In a unital normed ring, an element is mutually strongly Birkhoff--James orthogonal to itself
if and only if it is zero. -/
@[simp, grind =]
theorem isMutualStrongBirkhoffOrthogonal_self_iff {a : A} :
    IsMutualStrongBirkhoffOrthogonal a a ↔ a = 0 := by
  simp [isMutualStrongBirkhoffOrthogonal_def]

/-- If `b` is strongly Birkhoff--James orthogonal to an element `a` admitting a right inverse `u`
(`a * u = 1`), then `b = 0`. -/
theorem IsStrongBirkhoffOrthogonal.eq_zero_of_mul_eq_one {a b u : A}
    (h : IsStrongBirkhoffOrthogonal b a) (hau : a * u = 1) : b = 0 := by
  have hle := h (-(u * b))
  rw [mul_neg, ← mul_assoc, hau, one_mul, add_neg_cancel, norm_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- In a normed ring, if `b` is strongly Birkhoff--James orthogonal to a unit `a`, then `b = 0`. -/
theorem IsStrongBirkhoffOrthogonal.eq_zero_of_isUnit {a b : A}
    (h : IsStrongBirkhoffOrthogonal b a) (ha : IsUnit a) : b = 0 := by
  rcases ha with ⟨u, rfl⟩
  exact h.eq_zero_of_mul_eq_one u.mul_inv

/-- If `a` and `b` are mutually strongly Birkhoff--James orthogonal and `b` is a unit, then
`a = 0`. -/
theorem IsMutualStrongBirkhoffOrthogonal.eq_zero_of_isUnit_right {a b : A}
    (h : IsMutualStrongBirkhoffOrthogonal a b) (hb : IsUnit b) : a = 0 :=
  h.1.eq_zero_of_isUnit hb

/-- If `a` and `b` are mutually strongly Birkhoff--James orthogonal and `a` is a unit, then
`b = 0`. -/
theorem IsMutualStrongBirkhoffOrthogonal.eq_zero_of_isUnit_left {a b : A}
    (h : IsMutualStrongBirkhoffOrthogonal a b) (ha : IsUnit a) : b = 0 :=
  h.2.eq_zero_of_isUnit ha

end NormedRing

section DivisionAndComplex

/-- Over a normed division ring, `a` is strongly Birkhoff--James orthogonal to `b` if and only if
`a = 0` or `b = 0`. -/
theorem isStrongBirkhoffOrthogonal_of_normedDivisionRing_iff {K : Type*} [NormedDivisionRing K]
    {a b : K} : IsStrongBirkhoffOrthogonal a b ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exact Or.inl (h.eq_zero_of_isUnit (IsUnit.mk0 b hb))
  · rintro (rfl | rfl) <;> simp

/-- Over a normed division ring, `a` and `b` are mutually strongly Birkhoff--James orthogonal if
and only if `a = 0` or `b = 0`. -/
theorem isMutualStrongBirkhoffOrthogonal_of_normedDivisionRing_iff {K : Type*}
    [NormedDivisionRing K] {a b : K} :
    IsMutualStrongBirkhoffOrthogonal a b ↔ a = 0 ∨ b = 0 := by
  rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_of_normedDivisionRing_iff,
    isStrongBirkhoffOrthogonal_of_normedDivisionRing_iff, or_comm (a := b = 0), and_self]

/-- On `ℂ`, strong Birkhoff--James orthogonality holds if and only if at least one argument is
zero. -/
theorem isStrongBirkhoffOrthogonal_complex_iff {a b : ℂ} :
    IsStrongBirkhoffOrthogonal a b ↔ a = 0 ∨ b = 0 :=
  isStrongBirkhoffOrthogonal_of_normedDivisionRing_iff

/-- On `ℂ`, mutual strong Birkhoff--James orthogonality holds if and only if at least one argument
is zero. -/
theorem isMutualStrongBirkhoffOrthogonal_complex_iff {a b : ℂ} :
    IsMutualStrongBirkhoffOrthogonal a b ↔ a = 0 ∨ b = 0 :=
  isMutualStrongBirkhoffOrthogonal_of_normedDivisionRing_iff

end DivisionAndComplex

section RealPosScaling

variable {A : Type*} [NonUnitalSeminormedRing A] [NormedSpace ℝ A] [SMulCommClass ℝ A A]

theorem isStrongBirkhoffOrthogonal_smul_real_left_iff {γ : ℝ} (hγ : 0 < γ) {a b : A} :
    IsStrongBirkhoffOrthogonal (γ • a) b ↔ IsStrongBirkhoffOrthogonal a b := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (γ • c)
    have heq : γ • a + b * (γ • c) = γ • (a + b * c) := by
      rw [mul_smul_comm, smul_add]
    rw [heq, norm_smul, norm_smul, Real.norm_of_nonneg hγ.le] at hc
    exact le_of_mul_le_mul_left hc hγ
  · have hc := h (γ⁻¹ • c)
    have heq : γ • a + b * c = γ • (a + b * (γ⁻¹ • c)) := by
      rw [smul_add, mul_smul_comm, smul_inv_smul₀ hγ_ne]
    rw [heq, norm_smul, norm_smul, Real.norm_of_nonneg hγ.le]
    exact mul_le_mul_of_nonneg_left hc hγ.le

variable [IsScalarTower ℝ A A]

theorem isStrongBirkhoffOrthogonal_smul_real_right_iff {δ : ℝ} (hδ : 0 < δ) {a b : A} :
    IsStrongBirkhoffOrthogonal a (δ • b) ↔ IsStrongBirkhoffOrthogonal a b := by
  have hδ_ne : δ ≠ 0 := hδ.ne'
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (δ⁻¹ • c)
    rwa [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hδ_ne] at hc
  · simpa only [smul_mul_assoc, ← mul_smul_comm] using h (δ • c)

/-- Scaling both arguments by positive real scalars preserves and reflects strong Birkhoff--James
orthogonality. -/
theorem isStrongBirkhoffOrthogonal_smul_pos_iff {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) {a b : A} :
    IsStrongBirkhoffOrthogonal (γ • a) (δ • b) ↔ IsStrongBirkhoffOrthogonal a b :=
  (isStrongBirkhoffOrthogonal_smul_real_left_iff hγ).trans
    (isStrongBirkhoffOrthogonal_smul_real_right_iff hδ)

/-- Scaling both arguments by positive real scalars preserves and reflects mutual strong
Birkhoff--James orthogonality. -/
theorem isMutualStrongBirkhoffOrthogonal_smul_pos_iff {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {a b : A} :
    IsMutualStrongBirkhoffOrthogonal (γ • a) (δ • b) ↔ IsMutualStrongBirkhoffOrthogonal a b := by
  rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_smul_pos_iff hγ hδ,
    isStrongBirkhoffOrthogonal_smul_pos_iff hδ hγ, isMutualStrongBirkhoffOrthogonal_def]

end RealPosScaling

section UnitaryAndStarAlgEquiv

section Unitary

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

@[simp]
theorem isStrongBirkhoffOrthogonal_unitary_mul_left_iff (u : unitary A) {a b : A} :
    IsStrongBirkhoffOrthogonal ((u : A) * a) ((u : A) * b) ↔ IsStrongBirkhoffOrthogonal a b := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h c
    rwa [mul_assoc (u : A) b c, ← mul_add, CStarRing.norm_coe_unitary_mul,
      CStarRing.norm_coe_unitary_mul] at hc
  · rw [mul_assoc (u : A) b c, ← mul_add, CStarRing.norm_coe_unitary_mul,
      CStarRing.norm_coe_unitary_mul]
    exact h c

@[simp]
theorem isStrongBirkhoffOrthogonal_mul_unitary_right_iff (v w : unitary A) {a b : A} :
    IsStrongBirkhoffOrthogonal (a * (v : A)) (b * (w : A)) ↔ IsStrongBirkhoffOrthogonal a b := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (star (w : A) * c * (v : A))
    have hmul : (b * (w : A)) * (star (w : A) * c * (v : A)) = (b * c) * (v : A) := by
      calc
        (b * (w : A)) * (star (w : A) * c * (v : A))
            = b * ((w : A) * star (w : A)) * c * (v : A) := by simp only [mul_assoc]
        _ = (b * c) * (v : A) := by rw [Unitary.mul_star_self_of_mem w.property, mul_one]
    rwa [hmul, ← add_mul, CStarRing.norm_mul_coe_unitary, CStarRing.norm_mul_coe_unitary] at hc
  · have hc := h ((w : A) * c * star (v : A))
    have hmul : (a + b * ((w : A) * c * star (v : A))) * (v : A) =
        a * (v : A) + (b * (w : A)) * c := by
      rw [add_mul]
      congr 1
      calc
        b * ((w : A) * c * star (v : A)) * (v : A)
            = (b * (w : A)) * c * (star (v : A) * (v : A)) := by simp only [mul_assoc]
        _ = (b * (w : A)) * c := by rw [Unitary.star_mul_self_of_mem v.property, mul_one]
    rwa [CStarRing.norm_mul_coe_unitary, ← hmul, CStarRing.norm_mul_coe_unitary]

/-- Simultaneous left and right multiplication by unitaries preserves and reflects strong
Birkhoff--James orthogonality. -/
theorem isStrongBirkhoffOrthogonal_unitary_mul_iff (u v w : unitary A) {a b : A} :
    IsStrongBirkhoffOrthogonal ((u : A) * a * (v : A)) ((u : A) * b * (w : A)) ↔
      IsStrongBirkhoffOrthogonal a b := by
  rw [isStrongBirkhoffOrthogonal_mul_unitary_right_iff v w,
    isStrongBirkhoffOrthogonal_unitary_mul_left_iff u]

/-- Simultaneous left and right multiplication by unitaries `u, v : unitary A` preserves and
reflects mutual strong Birkhoff--James orthogonality. -/
theorem isMutualStrongBirkhoffOrthogonal_unitary_mul_iff (u v : unitary A) {a b : A} :
    IsMutualStrongBirkhoffOrthogonal ((u : A) * a * (v : A)) ((u : A) * b * (v : A)) ↔
      IsMutualStrongBirkhoffOrthogonal a b := by
  simp only [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_unitary_mul_iff]

end Unitary

section StarAlgEquiv

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- $*$-algebra equivalences between (possibly non-unital) complex $C^*$-algebras preserve and
reflect `IsStrongBirkhoffOrthogonal`. -/
@[simp]
theorem isStrongBirkhoffOrthogonal_starAlgEquiv_iff (e : A ≃⋆ₐ[ℂ] B) {a b : A} :
    IsStrongBirkhoffOrthogonal (e a) (e b) ↔ IsStrongBirkhoffOrthogonal a b :=
  isStrongBirkhoffOrthogonal_ringEquiv_iff e.toRingEquiv
    (NonUnitalStarAlgHom.isometry e e.injective)

/-- $*$-algebra equivalences between (possibly non-unital) complex $C^*$-algebras preserve and
reflect `IsMutualStrongBirkhoffOrthogonal`. -/
@[simp]
theorem isMutualStrongBirkhoffOrthogonal_starAlgEquiv_iff (e : A ≃⋆ₐ[ℂ] B) {a b : A} :
    IsMutualStrongBirkhoffOrthogonal (e a) (e b) ↔ IsMutualStrongBirkhoffOrthogonal a b :=
  isMutualStrongBirkhoffOrthogonal_ringEquiv_iff e.toRingEquiv
    (NonUnitalStarAlgHom.isometry e e.injective)

end StarAlgEquiv

end UnitaryAndStarAlgEquiv

/-! ### Finite `Pi` and `Prod` characterizations and coordinate block embeddings -/

section PiAndProd

section Pi

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, NonUnitalSeminormedRing (A i)]

/-- On a nonempty finite $\ell^\infty$ product `∀ i : ι, A i`, `x` is strongly Birkhoff--James
orthogonal to `y` if and only if there is a norm-attaining coordinate `i` (`‖x i‖ = ‖x‖`) at which
`x i` is strongly Birkhoff--James orthogonal to `y i`. -/
theorem isStrongBirkhoffOrthogonal_pi_iff [Nonempty ι] {x y : ∀ i, A i} :
    IsStrongBirkhoffOrthogonal x y ↔
      ∃ i : ι, ‖x i‖ = ‖x‖ ∧ IsStrongBirkhoffOrthogonal (x i) (y i) := by
  constructor
  · intro h
    by_contra! hnot
    have hlt : ∀ i : ι, ∃ c : A i, ‖x i + y i * c‖ < ‖x‖ := by
      intro i
      rcases lt_or_eq_of_le (norm_le_pi_norm x i) with hxi | hxi
      · exact ⟨0, by simpa using hxi⟩
      · obtain ⟨c, hc⟩ : ∃ c : A i, ‖x i + y i * c‖ < ‖x i‖ := by
          simpa [IsStrongBirkhoffOrthogonal, not_forall, not_le] using hnot i hxi
        exact ⟨c, hc.trans_eq hxi⟩
    choose c hc using hlt
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖x i + y i * c i‖
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i ↦ ‖x i + y i * c i‖
    have hM_nonneg : 0 ≤ M := by
      dsimp [M]
      rw [hi₀]
      exact norm_nonneg _
    have hle_M : ‖x + y * c‖ ≤ M :=
      (pi_norm_le_iff_of_nonneg hM_nonneg).mpr fun i ↦
        Finset.le_sup' (fun j ↦ ‖x j + y j * c j‖) (Finset.mem_univ i)
    have hM_lt : M < ‖x‖ := by
      dsimp [M]
      rw [hi₀]
      exact hc i₀
    exact (hle_M.trans_lt hM_lt).not_ge (h c)
  · rintro ⟨i, hxi, hi⟩ c
    calc
      ‖x‖ = ‖x i‖ := hxi.symm
      _ ≤ ‖x i + y i * c i‖ := hi (c i)
      _ ≤ ‖x + y * c‖ := norm_le_pi_norm (x + y * c) i

/-- Mutual strong Birkhoff--James orthogonality characterization on a nonempty finite $\ell^\infty$
product `∀ i : ι, A i`. -/
theorem isMutualStrongBirkhoffOrthogonal_pi_iff [Nonempty ι] {x y : ∀ i, A i} :
    IsMutualStrongBirkhoffOrthogonal x y ↔
      (∃ i : ι, ‖x i‖ = ‖x‖ ∧ IsStrongBirkhoffOrthogonal (x i) (y i)) ∧
        ∃ j : ι, ‖y j‖ = ‖y‖ ∧ IsStrongBirkhoffOrthogonal (y j) (x j) := by
  rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_pi_iff,
    isStrongBirkhoffOrthogonal_pi_iff]

/-- Reindexing a finite product of non-unital seminormed rings along `σ : ι' ≃ ι` preserves and
reflects `IsStrongBirkhoffOrthogonal`. -/
@[simp]
theorem isStrongBirkhoffOrthogonal_piCongrLeft_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι)
    {x y : ∀ i', A (σ i')} :
    IsStrongBirkhoffOrthogonal (Equiv.piCongrLeft A σ x) (Equiv.piCongrLeft A σ y) ↔
      IsStrongBirkhoffOrthogonal x y := by
  let e : (∀ i', A (σ i')) ≃+* ∀ i, A i := RingEquiv.piCongrLeft A σ
  have he_app : ∀ (z : ∀ i', A (σ i')) (i' : ι'), e z (σ i') = z i' := fun z i' ↦
    Equiv.piCongrLeft_apply_apply A σ z i'
  have he : Isometry e := AddMonoidHomClass.isometry_of_norm e fun z ↦ by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ ?_
      obtain ⟨i', rfl⟩ := σ.surjective i
      rw [he_app z i']
      exact norm_le_pi_norm z i'
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (e z))).mpr fun i' ↦ ?_
      rw [← he_app z i']
      exact norm_le_pi_norm (e z) (σ i')
  exact isStrongBirkhoffOrthogonal_ringEquiv_iff e he

/-- Reindexing a finite product of non-unital seminormed rings along `σ : ι' ≃ ι` preserves and
reflects `IsMutualStrongBirkhoffOrthogonal`. -/
@[simp]
theorem isMutualStrongBirkhoffOrthogonal_piCongrLeft_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι)
    {x y : ∀ i', A (σ i')} :
    IsMutualStrongBirkhoffOrthogonal (Equiv.piCongrLeft A σ x) (Equiv.piCongrLeft A σ y) ↔
      IsMutualStrongBirkhoffOrthogonal x y := by
  simp only [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_piCongrLeft_iff]

section DecidableEq

variable [DecidableEq ι]

private lemma norm_piSingle (i : ι) (a : A i) : ‖Pi.single i a‖ = ‖a‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun k ↦ ?_
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Pi.single_eq_of_ne hk, norm_nonneg a]
  · simpa using norm_le_pi_norm (Pi.single i a) i

/-- Single-coordinate embedding `Pi.single i` preserves and reflects
`IsStrongBirkhoffOrthogonal`. -/
@[simp]
theorem isStrongBirkhoffOrthogonal_piSingle_iff (i : ι) {a b : A i} :
    IsStrongBirkhoffOrthogonal (Pi.single i a) (Pi.single i b) ↔
      IsStrongBirkhoffOrthogonal a b := by
  have hcomb : ∀ c : ∀ k, A k,
      Pi.single i a + Pi.single i b * c = Pi.single i (a + b * c i) := by
    intro c
    ext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  refine ⟨fun h c₀ ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (Pi.single i c₀)
    rwa [hcomb, Pi.single_eq_same, norm_piSingle, norm_piSingle] at hc
  · rw [hcomb, norm_piSingle, norm_piSingle]
    exact h (c i)

/-- Single-coordinate embedding `Pi.single i` preserves and reflects
`IsMutualStrongBirkhoffOrthogonal`. -/
@[simp]
theorem isMutualStrongBirkhoffOrthogonal_piSingle_iff (i : ι) {a b : A i} :
    IsMutualStrongBirkhoffOrthogonal (Pi.single i a) (Pi.single i b) ↔
      IsMutualStrongBirkhoffOrthogonal a b := by
  simp only [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_piSingle_iff]

/-- Elements supported in distinct coordinates `i ≠ j` of `∀ k, A k` are strongly Birkhoff--James
orthogonal. -/
theorem isStrongBirkhoffOrthogonal_piSingle_of_ne {i j : ι} (hij : i ≠ j) (a : A i) (b : A j) :
    IsStrongBirkhoffOrthogonal (Pi.single i a) (Pi.single j b) := by
  intro c
  rw [norm_piSingle]
  have hcoord : (Pi.single i a + Pi.single j b * c) i = a := by
    simp [Pi.single_eq_of_ne hij]
  calc
    ‖a‖ = ‖(Pi.single i a + Pi.single j b * c) i‖ := by rw [hcoord]
    _ ≤ ‖Pi.single i a + Pi.single j b * c‖ := norm_le_pi_norm _ i

/-- Elements supported in distinct coordinates `i ≠ j` of `∀ k, A k` are mutually strongly
Birkhoff--James orthogonal. -/
theorem isMutualStrongBirkhoffOrthogonal_piSingle_of_ne {i j : ι} (hij : i ≠ j) (a : A i)
    (b : A j) :
    IsMutualStrongBirkhoffOrthogonal (Pi.single i a) (Pi.single j b) :=
  ⟨isStrongBirkhoffOrthogonal_piSingle_of_ne hij a b,
    isStrongBirkhoffOrthogonal_piSingle_of_ne hij.symm b a⟩

private lemma norm_piSingle_add_piSingle {i j : ι} (hij : i ≠ j) (a : A i) (b : A j) :
    ‖Pi.single i a + Pi.single j b‖ = ‖(a, b)‖ := by
  rw [Prod.norm_def]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))).mpr fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [Pi.single_eq_of_ne hij.symm]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, norm_nonneg a]
  · refine max_le ?_ ?_
    · simpa [Pi.single_eq_of_ne hij] using norm_le_pi_norm (Pi.single i a + Pi.single j b) i
    · simpa [Pi.single_eq_of_ne hij.symm] using norm_le_pi_norm (Pi.single i a + Pi.single j b) j

/-- Two-coordinate block embedding `(a, b) ↦ Pi.single i a + Pi.single j b` for `i ≠ j` preserves
and reflects `IsStrongBirkhoffOrthogonal`. -/
theorem isStrongBirkhoffOrthogonal_piSingle_add_piSingle_iff {i j : ι} (hij : i ≠ j)
    {a₁ a₂ : A i} {b₁ b₂ : A j} :
    IsStrongBirkhoffOrthogonal (Pi.single i a₁ + Pi.single j b₁)
        (Pi.single i a₂ + Pi.single j b₂) ↔
      IsStrongBirkhoffOrthogonal (a₁, b₁) (a₂, b₂) := by
  have hmul : ∀ c : ∀ k, A k,
      (Pi.single i a₁ + Pi.single j b₁) + (Pi.single i a₂ + Pi.single j b₂) * c =
        Pi.single i (a₁ + a₂ * c i) + Pi.single j (b₁ + b₂ * c j) := by
    intro c
    ext k
    by_cases hki : k = i
    · subst hki
      simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [Pi.single_eq_of_ne hij.symm]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  refine ⟨fun h ⟨c₁, c₂⟩ ↦ ?_, fun h c ↦ ?_⟩
  · let c : ∀ k, A k := Pi.single i c₁ + Pi.single j c₂
    have hci : c i = c₁ := by simp [c, Pi.single_eq_of_ne hij]
    have hcj : c j = c₂ := by simp [c, Pi.single_eq_of_ne hij.symm]
    have hc := h c
    rw [hmul, hci, hcj, norm_piSingle_add_piSingle hij, norm_piSingle_add_piSingle hij] at hc
    exact hc
  · rw [hmul, norm_piSingle_add_piSingle hij, norm_piSingle_add_piSingle hij]
    exact h (c i, c j)

/-- Two-coordinate block embedding `(a, b) ↦ Pi.single i a + Pi.single j b` for `i ≠ j` preserves
and reflects `IsMutualStrongBirkhoffOrthogonal`. -/
theorem isMutualStrongBirkhoffOrthogonal_piSingle_add_piSingle_iff {i j : ι} (hij : i ≠ j)
    {a₁ a₂ : A i} {b₁ b₂ : A j} :
    IsMutualStrongBirkhoffOrthogonal (Pi.single i a₁ + Pi.single j b₁)
        (Pi.single i a₂ + Pi.single j b₂) ↔
      IsMutualStrongBirkhoffOrthogonal (a₁, b₁) (a₂, b₂) := by
  simp only [isMutualStrongBirkhoffOrthogonal_def,
    isStrongBirkhoffOrthogonal_piSingle_add_piSingle_iff hij]

end DecidableEq

end Pi

section Prod

variable {A B : Type*} [NonUnitalSeminormedRing A] [NonUnitalSeminormedRing B]

/-- Characterization of `IsStrongBirkhoffOrthogonal` on a binary product `A × B` with the
$\ell^\infty$ norm `‖(a, b)‖ = max ‖a‖ ‖b‖`. -/
theorem isStrongBirkhoffOrthogonal_prod_iff {x y : A × B} :
    IsStrongBirkhoffOrthogonal x y ↔
      (‖x.2‖ ≤ ‖x.1‖ ∧ IsStrongBirkhoffOrthogonal x.1 y.1) ∨
        (‖x.1‖ ≤ ‖x.2‖ ∧ IsStrongBirkhoffOrthogonal x.2 y.2) := by
  constructor
  · intro h
    by_contra! hnot
    obtain ⟨h1, h2⟩ := hnot
    have hc₁ : ∃ c₁ : A, ‖x.1 + y.1 * c₁‖ < ‖x‖ := by
      rw [Prod.norm_def]
      rcases lt_or_ge ‖x.1‖ ‖x.2‖ with hlt | hge
      · exact ⟨0, by simpa using hlt⟩
      · obtain ⟨c₁, hc₁⟩ : ∃ c₁ : A, ‖x.1 + y.1 * c₁‖ < ‖x.1‖ := by
          simpa [IsStrongBirkhoffOrthogonal, not_forall, not_le] using h1 hge
        exact ⟨c₁, hc₁.trans_le (le_max_left _ _)⟩
    have hc₂ : ∃ c₂ : B, ‖x.2 + y.2 * c₂‖ < ‖x‖ := by
      rw [Prod.norm_def]
      rcases lt_or_ge ‖x.2‖ ‖x.1‖ with hlt | hge
      · exact ⟨0, by simpa using hlt⟩
      · obtain ⟨c₂, hc₂⟩ : ∃ c₂ : B, ‖x.2 + y.2 * c₂‖ < ‖x.2‖ := by
          simpa [IsStrongBirkhoffOrthogonal, not_forall, not_le] using h2 hge
        exact ⟨c₂, hc₂.trans_le (le_max_right _ _)⟩
    obtain ⟨c₁, hc₁⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := hc₂
    have hmax : ‖x + y * (c₁, c₂)‖ < ‖x‖ := by
      rw [Prod.norm_def]
      exact max_lt hc₁ hc₂
    exact hmax.not_ge (h (c₁, c₂))
  · rintro (⟨hle, h1⟩ | ⟨hle, h2⟩) ⟨c₁, c₂⟩
    · rw [Prod.norm_def, max_eq_left hle, Prod.norm_def]
      exact (h1 c₁).trans (le_max_left _ _)
    · rw [Prod.norm_def, max_eq_right hle, Prod.norm_def]
      exact (h2 c₂).trans (le_max_right _ _)

/-- Explicit pair form of `isStrongBirkhoffOrthogonal_prod_iff`. -/
theorem isStrongBirkhoffOrthogonal_prod_mk_iff {a₁ a₂ : A} {b₁ b₂ : B} :
    IsStrongBirkhoffOrthogonal (a₁, b₁) (a₂, b₂) ↔
      (‖b₁‖ ≤ ‖a₁‖ ∧ IsStrongBirkhoffOrthogonal a₁ a₂) ∨
        (‖a₁‖ ≤ ‖b₁‖ ∧ IsStrongBirkhoffOrthogonal b₁ b₂) :=
  isStrongBirkhoffOrthogonal_prod_iff

/-- Characterization of `IsMutualStrongBirkhoffOrthogonal` on `A × B`. -/
theorem isMutualStrongBirkhoffOrthogonal_prod_iff {x y : A × B} :
    IsMutualStrongBirkhoffOrthogonal x y ↔
      ((‖x.2‖ ≤ ‖x.1‖ ∧ IsStrongBirkhoffOrthogonal x.1 y.1) ∨
        (‖x.1‖ ≤ ‖x.2‖ ∧ IsStrongBirkhoffOrthogonal x.2 y.2)) ∧
      ((‖y.2‖ ≤ ‖y.1‖ ∧ IsStrongBirkhoffOrthogonal y.1 x.1) ∨
        (‖y.1‖ ≤ ‖y.2‖ ∧ IsStrongBirkhoffOrthogonal y.2 x.2)) := by
  rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_prod_iff,
    isStrongBirkhoffOrthogonal_prod_iff]

end Prod

end PiAndProd

end CStarAlgebra

/-! ### Stampfli--Magajna--Bhatia--Šemrl theorem and rank-one criterion on `Matrix n n ℂ` -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

section NormAttainment

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma exists_mem_sphere_norm_toEuclideanCLM_eq (M : Matrix n n ℂ) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1, ‖toEuclideanCLM (𝕜 := ℂ) M x‖ = ‖M‖ := by
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) M
  let i₀ : n := Classical.arbitrary n
  let e₀ : EuclideanSpace ℂ n := EuclideanSpace.single i₀ 1
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
    simp [e₀]
  have hcont : Continuous (fun y : EuclideanSpace ℂ n ↦ ‖T y‖) := by fun_prop
  obtain ⟨x, hx_mem, hx_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMaxOn ⟨e₀, he₀⟩ hcont.continuousOn
  have hx_norm : ‖x‖ = 1 := by simpa using hx_mem
  refine ⟨x, hx_mem, le_antisymm ?_ ?_⟩
  · calc
      ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ = ‖M‖ := by rw [hx_norm, mul_one, l2_opNorm_toEuclideanCLM]
  · rw [← l2_opNorm_toEuclideanCLM]
    refine T.opNorm_le_bound (norm_nonneg (T x)) fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let u : EuclideanSpace ℂ n := (‖y‖⁻¹ : ℝ) • y
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hTu : ‖T u‖ ≤ ‖T x‖ := isMaxOn_iff.mp hx_max u hu_mem
      have hTu_eq : ‖T u‖ = ‖y‖⁻¹ * ‖T y‖ := by
        dsimp [u]
        rw [T.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
      rw [hTu_eq, inv_mul_le_iff₀ hy_pos, mul_comm] at hTu
      exact hTu

/-- **Stampfli--Magajna--Bhatia--Šemrl theorem (`toEuclideanLin` form)**: on `Matrix n n ℂ`
(`[Nonempty n]`) equipped with the $\ell^2$-operator norm, `A` is strongly Birkhoff--James
orthogonal to `B` if and only if there exists a unit vector `x : EuclideanSpace ℂ n` such that
`‖toEuclideanLin A x‖ = ‖A‖` and `toEuclideanLin (Bᴴ * A) x = 0`. -/
theorem isStrongBirkhoffOrthogonal_iff_exists_unit_toEuclideanLin {A B : Matrix n n ℂ} :
    CStarAlgebra.IsStrongBirkhoffOrthogonal A B ↔
      ∃ x : EuclideanSpace ℂ n,
        ‖x‖ = 1 ∧ ‖toEuclideanLin A x‖ = ‖A‖ ∧ toEuclideanLin (Bᴴ * A) x = 0 := by
  let TA := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let TB := toEuclideanCLM (n := n) (𝕜 := ℂ) B
  have hTA : ∀ y : EuclideanSpace ℂ n, TA y = toEuclideanLin A y := fun _ ↦ rfl
  have hTBA : ∀ y : EuclideanSpace ℂ n,
      ContinuousLinearMap.adjoint TB (TA y) = toEuclideanLin (Bᴴ * A) y := by
    intro y
    change (star (toEuclideanCLM (n := n) (𝕜 := ℂ) B) * toEuclideanCLM (n := n) (𝕜 := ℂ) A) y =
      toEuclideanCLM (n := n) (𝕜 := ℂ) (Bᴴ * A) y
    rw [← map_star, star_eq_conjTranspose, ← map_mul]
  constructor
  · intro hAB
    let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by positivity
    have ht_tendsto : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let M : ℕ → Matrix n n ℂ := fun k ↦ A + B * (-((t k : ℂ) • (Bᴴ * A)))
    have hM_choose : ∀ k : ℕ, ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1,
        ‖toEuclideanCLM (𝕜 := ℂ) (M k) x‖ = ‖M k‖ :=
      fun k ↦ exists_mem_sphere_norm_toEuclideanCLM_eq (M k)
    choose x hx_mem hx_eq using hM_choose
    have hx_norm : ∀ k : ℕ, ‖x k‖ = 1 := fun k ↦ by simpa using hx_mem k
    let W := toEuclideanCLM (n := n) (𝕜 := ℂ) (B * Bᴴ * A)
    have hM_apply : ∀ k : ℕ,
        toEuclideanCLM (𝕜 := ℂ) (M k) (x k) = TA (x k) - (t k : ℂ) • W (x k) := by
      intro k
      have hmat : M k = A - (t k : ℂ) • (B * Bᴴ * A) := by
        dsimp [M]
        rw [mul_neg, mul_smul_comm, ← mul_assoc, sub_eq_add_neg]
      rw [hmat, map_sub, map_smul]
      rfl
    have hinner : ∀ y : EuclideanSpace ℂ n,
        RCLike.re ⟪TA y, W y⟫_ℂ = ‖toEuclideanLin (Bᴴ * A) y‖ ^ 2 := by
      intro y
      have hWy : W y = TB (toEuclideanCLM (n := n) (𝕜 := ℂ) (Bᴴ * A) y) := by
        dsimp [W, TB]
        rw [mul_assoc, map_mul]
        rfl
      rw [hWy, ← ContinuousLinearMap.adjoint_inner_left, hTBA]
      change RCLike.re ⟪toEuclideanLin (Bᴴ * A) y, toEuclideanLin (Bᴴ * A) y⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hAx_le : ∀ k : ℕ, ‖TA (x k)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
      intro k
      have h1 : ‖TA (x k)‖ ≤ ‖A‖ := by
        calc
          ‖TA (x k)‖ ≤ ‖TA‖ * ‖x k‖ := TA.le_opNorm (x k)
          _ = ‖A‖ := by rw [hx_norm k, mul_one, l2_opNorm_toEuclideanCLM]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hWx_le : ∀ k : ℕ, ‖W (x k)‖ ^ 2 ≤ ‖W‖ ^ 2 := by
      intro k
      have h1 : ‖W (x k)‖ ≤ ‖W‖ := by
        calc
          ‖W (x k)‖ ≤ ‖W‖ * ‖x k‖ := W.le_opNorm (x k)
          _ = ‖W‖ := by rw [hx_norm k, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hexpand : ∀ k : ℕ,
        ‖A‖ ^ 2 ≤ ‖TA (x k)‖ ^ 2 - 2 * t k * ‖toEuclideanLin (Bᴴ * A) (x k)‖ ^ 2 +
          t k ^ 2 * ‖W‖ ^ 2 := by
      intro k
      have h1 : ‖A‖ ≤ ‖M k‖ := hAB (-((t k : ℂ) • (Bᴴ * A)))
      have h2 : ‖A‖ ^ 2 ≤ ‖toEuclideanCLM (𝕜 := ℂ) (M k) (x k)‖ ^ 2 := by
        rw [hx_eq k]
        exact pow_le_pow_left₀ (norm_nonneg A) h1 2
      rw [hM_apply k, norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← Complex.real_smul,
        RCLike.smul_re, hinner (x k), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (ht_pos k).le, mul_pow] at h2
      have hW_bound : t k ^ 2 * ‖W (x k)‖ ^ 2 ≤ t k ^ 2 * ‖W‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hWx_le k) (sq_nonneg (t k))
      linarith
    have hAx_lower : ∀ k : ℕ, ‖A‖ ^ 2 - t k ^ 2 * ‖W‖ ^ 2 ≤ ‖TA (x k)‖ ^ 2 := by
      intro k
      have hnonneg : 0 ≤ 2 * t k * ‖toEuclideanLin (Bᴴ * A) (x k)‖ ^ 2 :=
        mul_nonneg (mul_nonneg zero_le_two (ht_pos k).le) (sq_nonneg _)
      linarith [hexpand k]
    have hBAx_upper : ∀ k : ℕ, 2 * ‖toEuclideanLin (Bᴴ * A) (x k)‖ ^ 2 ≤ t k * ‖W‖ ^ 2 := by
      intro k
      have hmul : t k * (2 * ‖toEuclideanLin (Bᴴ * A) (x k)‖ ^ 2) ≤ t k * (t k * ‖W‖ ^ 2) := by
        linarith [hexpand k, hAx_le k]
      exact le_of_mul_le_mul_left hmul (ht_pos k)
    obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).tendsto_subseq hx_mem
    have htφ : Tendsto (t ∘ φ) atTop (𝓝 0) := ht_tendsto.comp hφ_mono.tendsto_atTop
    have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀_mem
    have hTA_cont : Continuous (fun y : EuclideanSpace ℂ n ↦ ‖TA y‖ ^ 2) := by fun_prop
    have hTA_lim : Tendsto (fun k ↦ ‖TA (x (φ k))‖ ^ 2) atTop (𝓝 (‖TA x₀‖ ^ 2)) :=
      (hTA_cont.tendsto x₀).comp hφ_lim
    have hlow_lim : Tendsto (fun k ↦ ‖A‖ ^ 2 - (t (φ k)) ^ 2 * ‖W‖ ^ 2) atTop (𝓝 (‖A‖ ^ 2)) := by
      simpa using tendsto_const_nhds.sub ((htφ.pow 2).mul_const (‖W‖ ^ 2))
    have hAx₀_ge : ‖A‖ ^ 2 ≤ ‖TA x₀‖ ^ 2 :=
      le_of_tendsto_of_tendsto hlow_lim hTA_lim (Eventually.of_forall fun k ↦ hAx_lower (φ k))
    have hAx₀_le : ‖TA x₀‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      le_of_tendsto hTA_lim (Eventually.of_forall fun k ↦ hAx_le (φ k))
    have hAx₀_eq : ‖toEuclideanLin A x₀‖ = ‖A‖ := by
      rw [← hTA x₀]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_antisymm hAx₀_le hAx₀_ge)
    let TBA := toEuclideanCLM (n := n) (𝕜 := ℂ) (Bᴴ * A)
    have hTBA_cont : Continuous (fun y : EuclideanSpace ℂ n ↦ 2 * ‖TBA y‖ ^ 2) := by fun_prop
    have hTBA_lim : Tendsto (fun k ↦ 2 * ‖TBA (x (φ k))‖ ^ 2) atTop (𝓝 (2 * ‖TBA x₀‖ ^ 2)) :=
      (hTBA_cont.tendsto x₀).comp hφ_lim
    have hup_lim : Tendsto (fun k ↦ t (φ k) * ‖W‖ ^ 2) atTop (𝓝 0) := by
      simpa using htφ.mul_const (‖W‖ ^ 2)
    have hTBA_le : 2 * ‖TBA x₀‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hTBA_lim hup_lim (Eventually.of_forall fun k ↦ hBAx_upper (φ k))
    have hTBA_zero : toEuclideanLin (Bᴴ * A) x₀ = 0 := by
      have hsq : ‖TBA x₀‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact ⟨x₀, hx₀_norm, hAx₀_eq, hTBA_zero⟩
  · rintro ⟨x, hx_norm, hAx_norm, hBAx⟩ C
    let TC := toEuclideanCLM (n := n) (𝕜 := ℂ) C
    have horth : ⟪TA x, TB (TC x)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hTBA x, hBAx, inner_zero_left]
    have hpyth : ‖A‖ ^ 2 ≤ ‖TA x + TB (TC x)‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, hTA x, hAx_norm]
      linarith [sq_nonneg ‖TB (TC x)‖]
    have hle : ‖A‖ ≤ ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (A + B * C) x‖ := by
      have hsum : toEuclideanCLM (n := n) (𝕜 := ℂ) (A + B * C) x = TA x + TB (TC x) := by
        rw [map_add, map_mul]
        rfl
      rw [hsum]
      nlinarith [norm_nonneg A, norm_nonneg (TA x + TB (TC x))]
    calc
      ‖A‖ ≤ ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (A + B * C) x‖ := hle
      _ ≤ ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (A + B * C)‖ * ‖x‖ :=
        (toEuclideanCLM (n := n) (𝕜 := ℂ) (A + B * C)).le_opNorm x
      _ = ‖A + B * C‖ := by rw [hx_norm, mul_one, l2_opNorm_toEuclideanCLM]

/-- **Stampfli--Magajna--Bhatia--Šemrl theorem (`mulVec` form)**: on `Matrix n n ℂ`
(`[Nonempty n]`) equipped with the $\ell^2$-operator norm, `A` is strongly Birkhoff--James
orthogonal to `B` if and only if there exists a unit vector `x : EuclideanSpace ℂ n` such that
`‖toEuclideanLin A x‖ = ‖A‖` and `Bᴴ *ᵥ (A *ᵥ x.ofLp) = 0`. -/
theorem
    isStrongBirkhoffOrthogonal_iff_exists_unit_norm_eq_and_conjTranspose_mulVec_eq_zero
    {A B : Matrix n n ℂ} :
    CStarAlgebra.IsStrongBirkhoffOrthogonal A B ↔
      ∃ x : EuclideanSpace ℂ n,
        ‖x‖ = 1 ∧ ‖toEuclideanLin A x‖ = ‖A‖ ∧ Bᴴ *ᵥ (A *ᵥ x.ofLp) = 0 := by
  rw [isStrongBirkhoffOrthogonal_iff_exists_unit_toEuclideanLin]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [mulVec_mulVec]
  change toEuclideanCLM (n := n) (𝕜 := ℂ) (Bᴴ * A) x = 0 ↔ (Bᴴ * A) *ᵥ x.ofLp = 0
  rw [← WithLp.ofLp_eq_zero, ofLp_toEuclideanCLM]

end NormAttainment

section RankOneAndConjugation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Whenever `Aᴴ * B = 0` on `Matrix n n ℂ`, `A` and `B` are mutually strongly Birkhoff--James
orthogonal. -/
theorem isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero {A B : Matrix n n ℂ}
    (h : Aᴴ * B = 0) : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal A B := by
  by_cases hn : Nonempty n
  · have hBA : Bᴴ * A = 0 := by
      calc
        Bᴴ * A = (Aᴴ * B)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        _ = 0 := by rw [h, conjTranspose_zero]
    obtain ⟨x, hx_mem, hx_norm⟩ := exists_mem_sphere_norm_toEuclideanCLM_eq A
    obtain ⟨y, hy_mem, hy_norm⟩ := exists_mem_sphere_norm_toEuclideanCLM_eq B
    refine ⟨isStrongBirkhoffOrthogonal_iff_exists_unit_toEuclideanLin.mpr
      ⟨x, by simpa using hx_mem, hx_norm, by simp [hBA]⟩,
      isStrongBirkhoffOrthogonal_iff_exists_unit_toEuclideanLin.mpr
        ⟨y, by simpa using hy_mem, hy_norm, by simp [h]⟩⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hA0 : A = 0 := Subsingleton.elim A 0
    subst hA0
    exact CStarAlgebra.isMutualStrongBirkhoffOrthogonal_zero_left B

/-- **Rank-one strong Birkhoff--James characterization**: if `A : Matrix n n ℂ` has rank `1`, then
`A` is strongly Birkhoff--James orthogonal to `B` if and only if `Aᴴ * B = 0`. -/
theorem isStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one
    {A B : Matrix n n ℂ} (hA : A.rank = 1) :
    CStarAlgebra.IsStrongBirkhoffOrthogonal A B ↔ Aᴴ * B = 0 := by
  have : Nonempty n := by
    by_contra h
    have : IsEmpty n := not_nonempty_iff.mp h
    have hA0 : A = 0 := Subsingleton.elim A 0
    simp [hA0] at hA
  refine ⟨fun hAB ↦ ?_,
    fun h0 ↦ (isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero h0).1⟩
  obtain ⟨x, -, hAx_norm, hBAx⟩ :=
    isStrongBirkhoffOrthogonal_iff_exists_unit_norm_eq_and_conjTranspose_mulVec_eq_zero.mp hAB
  have hA_ne : A ≠ 0 := by
    rintro rfl
    simp at hA
  have hv_ne : A *ᵥ x.ofLp ≠ 0 := by
    intro hv0
    have h0 : ‖toEuclideanLin A x‖ = 0 := by
      change ‖toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ = 0
      rw [norm_eq_zero, ← WithLp.ofLp_eq_zero, ofLp_toEuclideanCLM, hv0]
    exact hA_ne (norm_eq_zero.mp (hAx_norm.symm.trans h0))
  let w₀ : LinearMap.range A.mulVecLin := ⟨A *ᵥ x.ofLp, ⟨x.ofLp, rfl⟩⟩
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ hv_ne (congrArg Subtype.val h)
  have hspan := (finrank_eq_one_iff_of_ne_zero' w₀ hw₀_ne).mp (A.finrank_range_mulVecLin.trans hA)
  have hBA_zero : Bᴴ * A = 0 := by
    ext i j
    have hcol : ((Bᴴ * A) *ᵥ Pi.single j 1) i = 0 := by
      obtain ⟨c, hc⟩ := hspan ⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
      have hAz : A *ᵥ Pi.single j 1 = c • (A *ᵥ x.ofLp) :=
        (congrArg Subtype.val hc).symm
      rw [← mulVec_mulVec, hAz, mulVec_smul, hBAx, smul_zero, Pi.zero_apply]
    simpa [mulVec_single, mul_one] using hcol
  calc
    Aᴴ * B = (Bᴴ * A)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    _ = 0 := by rw [hBA_zero, conjTranspose_zero]

/-- **Rank-one mutual strong Birkhoff--James characterization**: if `A : Matrix n n ℂ` has rank
`1`, then `A` and `B` are mutually strongly Birkhoff--James orthogonal if and only if
`Aᴴ * B = 0`. -/
theorem isMutualStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one
    {A B : Matrix n n ℂ} (hA : A.rank = 1) :
    CStarAlgebra.IsMutualStrongBirkhoffOrthogonal A B ↔ Aᴴ * B = 0 :=
  ⟨fun h ↦ (isStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one hA).mp h.1,
    isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero⟩

/-- Entrywise complex conjugation `M.map (starRingEnd ℂ)` preserves and reflects strong
Birkhoff--James orthogonality on `Matrix n n ℂ`. -/
@[simp]
theorem isStrongBirkhoffOrthogonal_map_star_iff {A B : Matrix n n ℂ} :
    CStarAlgebra.IsStrongBirkhoffOrthogonal
        (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ)) ↔
      CStarAlgebra.IsStrongBirkhoffOrthogonal A B := by
  let conjEquiv : ℂ ≃+* ℂ :=
    { starRingEnd ℂ with
      invFun := starRingEnd ℂ
      left_inv := star_star
      right_inv := star_star }
  let e : Matrix n n ℂ ≃+* Matrix n n ℂ := RingEquiv.mapMatrix conjEquiv
  have he_apply : ∀ M : Matrix n n ℂ, e M = M.map (starRingEnd ℂ) := fun _ ↦ rfl
  have he_iso : Isometry e := AddMonoidHomClass.isometry_of_norm e fun M ↦ l2_opNorm_map_star M
  simpa [he_apply] using CStarAlgebra.isStrongBirkhoffOrthogonal_ringEquiv_iff e he_iso

/-- Entrywise complex conjugation `M.map (starRingEnd ℂ)` preserves and reflects mutual strong
Birkhoff--James orthogonality on `Matrix n n ℂ`. -/
@[simp]
theorem isMutualStrongBirkhoffOrthogonal_map_star_iff {A B : Matrix n n ℂ} :
    CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
        (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ)) ↔
      CStarAlgebra.IsMutualStrongBirkhoffOrthogonal A B := by
  simp only [CStarAlgebra.isMutualStrongBirkhoffOrthogonal_def,
    isStrongBirkhoffOrthogonal_map_star_iff]

end RankOneAndConjugation

section AsymmetryFinTwo

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, the identity matrix `1` is strongly Birkhoff--James orthogonal
to `Matrix.single 0 0 1`. -/
theorem isStrongBirkhoffOrthogonal_one_single_fin_two :
    CStarAlgebra.IsStrongBirkhoffOrthogonal (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.single 0 0 1) := by
  rw [isStrongBirkhoffOrthogonal_iff_exists_unit_norm_eq_and_conjTranspose_mulVec_eq_zero]
  refine ⟨EuclideanSpace.single 1 1, by simp, ?_, ?_⟩
  · change ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) 1 (EuclideanSpace.single 1 1)‖ =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖
    rw [map_one, one_apply_eq_self, norm_one]
    simp
  · ext i
    fin_cases i <;> simp [Matrix.single, mulVec, dotProduct]

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, `Matrix.single 0 0 1` is not strongly Birkhoff--James orthogonal
to the identity matrix `1`. -/
theorem not_isStrongBirkhoffOrthogonal_single_one_fin_two :
    ¬ CStarAlgebra.IsStrongBirkhoffOrthogonal
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) 1 := by
  intro h
  have h0 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) = 0 := h.eq_zero_of_isUnit isUnit_one
  have h00 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) 0 0 = 0 := by rw [h0]; rfl
  simp at h00

/-- Explicit asymmetry witness for strong Birkhoff--James orthogonality on
`Matrix (Fin 2) (Fin 2) ℂ` given by `1` and `Matrix.single 0 0 1`. -/
theorem exists_isStrongBirkhoffOrthogonal_and_not_symm_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      CStarAlgebra.IsStrongBirkhoffOrthogonal A B ∧
        ¬ CStarAlgebra.IsStrongBirkhoffOrthogonal B A :=
  ⟨1, Matrix.single 0 0 1, isStrongBirkhoffOrthogonal_one_single_fin_two,
    not_isStrongBirkhoffOrthogonal_single_one_fin_two⟩

end AsymmetryFinTwo

end Matrix
