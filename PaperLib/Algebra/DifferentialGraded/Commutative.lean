module

public import PaperLib.Algebra.Superalgebra.Defs
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Opposite
public import TauCeti.Algebra.Homology.DG.Algebra.TensorProduct
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

import PaperLib.Algebra.Superalgebra.Supercommutative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Graded-Commutative Differential Graded Algebras

This module develops the algebraic and homological structure of Koszul graded-commutative `ℤ`-graded
rings (`TauCeti.IsGradedCommutative`) and commutative differential graded `R`-algebras
(`TauCeti.IsCommDGAlgebra`) over arbitrary commutative rings `R`:

1. **Parity coarsening, even centrality, odd `2`-torsion, and even power derivatives**:
   `Superalgebra.IsSuperCommutative` on `TauCeti.parityGrading 𝒜`, centrality of even pieces and
   `CommRing ↥(𝒜 0)`, odd anticommutation, `2 • a ^ 2 = 0`, odd square-zero vanishing under
   invertible/unit or torsion-free `2`, and `d (a ^ (n + 1)) = (n + 1) • (a ^ n * d a)` on even `a`.
2. **Subalgebra, quotient, cohomology, and Koszul tensor closure**: inheritance along
   `Subalgebra.grading`, `GradedAlgebra.quotientPiece`, `IsDGAlgebra.cyclesDeg`,
   `IsDGAlgebra.cohomologyGrading`, and `TauCeti.gradedTensorGrading` on `𝒜 ᵍ⊗[R] ℬ`.
3. **Tensor multiplication characterization and Koszul-opposite self-duality**:
   `IsGradedCommutative` via unique `IsDGAlgebra.dgMulHom : (𝒜 ᵍ⊗[R] 𝒜, d_⊗) → (𝒜, d)` retracting
   both factor inclusions, and inverse `DGAlgHom`s `toGradedOppositeDGAlgHom` /
   `fromGradedOppositeDGAlgHom`.
4. **Nontrivial separation witnesses**: a nontrivial CDGA with `d ≠ 0` and nonzero degree-`1` piece,
   and the nontrivial DG algebra `(Matrix (Fin 2) (Fin 2) R, 0)` failing `IsGradedCommutative`.

## Main declarations

- `TauCeti.IsGradedCommutative`, `TauCeti.isGradedCommutative_iff`, `TauCeti.IsCommDGAlgebra`,
  `TauCeti.isCommDGAlgebra_def`, `TauCeti.isCommDGAlgebra_iff`.
- `TauCeti.instIsGradedCommutativeTrivialGrading`, `TauCeti.instIsSuperCommutativeParityGrading`,
  `TauCeti.IsGradedCommutative.commute_of_even`, `TauCeti.IsGradedCommutative.mem_center_of_even`,
  `TauCeti.instCommRingGradeZeroOfIsGradedCommutative`.
- `TauCeti.mul_comm_neg_of_odd`, `TauCeti.two_nsmul_sq_eq_zero_of_odd`,
  `TauCeti.sq_eq_zero_of_odd_of_invertible_two`, `TauCeti.sq_eq_zero_of_odd_of_isUnit_two`,
  `TauCeti.sq_eq_zero_of_odd_of_two_nsmul_eq_zero`, `TauCeti.sq_eq_zero_of_odd_of_isAddTorsionFree`,
  `TauCeti.IsDGAlgebra.map_pow_succ_of_even`.
- `TauCeti.instIsGradedCommutativeSubalgebraGrading`,
  `TauCeti.instIsGradedCommutativeQuotientPiece`,
  `TauCeti.IsDGAlgebra.instIsGradedCommutativeCyclesDeg`,
  `TauCeti.IsDGAlgebra.instIsGradedCommutativeCohomologyGrading`,
  `TauCeti.instIsGradedCommutativeGradedTensor`, `TauCeti.IsDGAlgebra.dgMulHom`,
  `TauCeti.IsDGAlgebra.isGradedCommutative_iff_exists_dgMulHom`,
  `TauCeti.IsDGAlgebra.toGradedOppositeDGAlgHom`, `TauCeti.IsDGAlgebra.fromGradedOppositeDGAlgHom`,
  `TauCeti.exists_nontrivial_isCommDGAlgebra_ne_zero`,
  `TauCeti.exists_nontrivial_isDGAlgebra_not_isGradedCommutative`.

## References

* Yin Li, *Aspherical Lagrangian submanifolds, Audin's conjecture and cyclic dilations*,
  arXiv:2308.05086 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace TauCeti

universe u

/-! ### Koszul graded commutativity and commutative differential graded algebras -/

/-- Koszul graded commutativity of a `ℤ`-indexed family `𝒜` of subsets in a ring `A`:
homogeneous elements `a ∈ 𝒜 p` and `b ∈ 𝒜 q` satisfy `a * b = (-1) ^ (p * q) • (b * a)`, where
`(-1) ^ (p * q)` is represented by `Int.negOnePow (p * q) : ℤˣ`. -/
class IsGradedCommutative {A σ : Type*} [Ring A] [SetLike σ A] (𝒜 : ℤ → σ) : Prop where
  /-- Homogeneous elements commute up to the multiplicative Koszul sign `(p * q).negOnePow`. -/
  mul_comm_koszul :
    ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a)

/-- Characterization of `IsGradedCommutative` by homogeneous Koszul commutation across all integer
bidegrees. -/
@[simp, grind =]
theorem isGradedCommutative_iff {A σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ℤ → σ} :
    IsGradedCommutative 𝒜 ↔
      ∀ (p q : ℤ) (a b : A), a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a) :=
  ⟨fun h _ _ _ _ ha hb ↦ h.mul_comm_koszul ha hb,
    fun h ↦ ⟨fun _ _ _ _ ha hb ↦ h _ _ _ _ ha hb⟩⟩

namespace IsGradedCommutative

section Ring

variable {A σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ℤ → σ}

/-- Homogeneous Koszul commutation written with `ℤ`-scalar multiplication. -/
theorem mul_comm_koszul_zsmul [IsGradedCommutative 𝒜] {p q : ℤ} {a b : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a * b = ((p * q).negOnePow : ℤ) • (b * a) := by
  rw [← Units.smul_def]; exact mul_comm_koszul ha hb

/-- Homogeneous Koszul commutation written with `(-1 : ℤˣ) ^ (p * q)`. -/
theorem mul_comm_koszul_uzpow [IsGradedCommutative 𝒜] {p q : ℤ} {a b : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a * b = ((-1 : ℤˣ) ^ (p * q)) • (b * a) := by
  rw [← Int.negOnePow_def]; exact mul_comm_koszul ha hb

/-- Pullback of `IsGradedCommutative` along an injective ring homomorphism that preserves
homogeneous pieces. -/
theorem of_injective {B σB F : Type*} [Ring B] [SetLike σB B] {ℬ : ℤ → σB}
    [IsGradedCommutative ℬ] [FunLike F A B] [RingHomClass F A B] (f : F)
    (hf : Function.Injective f) (hmem : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → f a ∈ ℬ p) :
    IsGradedCommutative 𝒜 where
  mul_comm_koszul _ _ _ _ ha hb := hf <| by
    rw [map_mul, mul_comm_koszul (hmem ha) (hmem hb), Units.smul_def, Units.smul_def, map_zsmul,
      map_mul]

/-- Pushforward of `IsGradedCommutative` along a ring homomorphism that surjects onto each target
homogeneous piece. -/
theorem of_surjective_mem [IsGradedCommutative 𝒜] {B σB F : Type*} [Ring B] [SetLike σB B]
    {ℬ : ℤ → σB} [FunLike F A B] [RingHomClass F A B] (f : F)
    (hsurj : ∀ ⦃p : ℤ⦄ ⦃x : B⦄, x ∈ ℬ p → ∃ a ∈ 𝒜 p, f a = x) :
    IsGradedCommutative ℬ where
  mul_comm_koszul _ _ _ _ hx hy := by
    obtain ⟨a, ha, rfl⟩ := hsurj hx
    obtain ⟨b, hb, rfl⟩ := hsurj hy
    rw [← map_mul, mul_comm_koszul ha hb, Units.smul_def, map_zsmul, map_mul, ← Units.smul_def]

/-- A homogeneous left factor of even degree commutes with every homogeneous right factor. -/
theorem mul_comm_of_even_left [IsGradedCommutative 𝒜] {p q : ℤ} (hp : Even p) {a b : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) : a * b = b * a := by
  rw [mul_comm_koszul ha hb, Int.negOnePow_even _ (hp.mul_right q), one_smul]

/-- A homogeneous right factor of even degree commutes with every homogeneous left factor. -/
theorem mul_comm_of_even_right [IsGradedCommutative 𝒜] {p q : ℤ} (hq : Even q) {a b : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) : a * b = b * a := by
  rw [mul_comm_koszul ha hb, Int.negOnePow_even _ (hq.mul_left p), one_smul]

/-- A homogeneous left factor of degree `1` commutes past a degree-`q` element with sign
`q.negOnePow`. -/
theorem mul_comm_of_mem_one_left [IsGradedCommutative 𝒜] {q : ℤ} {a b : A} (ha : a ∈ 𝒜 1)
    (hb : b ∈ 𝒜 q) : a * b = q.negOnePow • (b * a) := by
  simpa only [one_mul] using mul_comm_koszul ha hb

/-- A homogeneous right factor of degree `1` commutes past a degree-`p` element with sign
`p.negOnePow`. -/
theorem mul_comm_of_mem_one_right [IsGradedCommutative 𝒜] {p : ℤ} {a b : A} (ha : a ∈ 𝒜 p)
    (hb : b ∈ 𝒜 1) : a * b = p.negOnePow • (b * a) := by
  simpa only [mul_one] using mul_comm_koszul ha hb

end Ring

end IsGradedCommutative

section CommDGAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A **commutative differential graded algebra** (CDGA): an internally `ℤ`-graded `R`-algebra `𝒜`
equipped with an `R`-linear differential `d : A →ₗ[R] A` such that `(𝒜, d)` is a differential
graded `R`-algebra and `𝒜` is Koszul graded-commutative. -/
def IsCommDGAlgebra (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) : Prop :=
  IsDGAlgebra 𝒜 d ∧ IsGradedCommutative 𝒜

/-- Explicit definition of `IsCommDGAlgebra` as the conjunction of `IsDGAlgebra` and
`IsGradedCommutative`. -/
theorem isCommDGAlgebra_def (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) :
    IsCommDGAlgebra 𝒜 d = (IsDGAlgebra 𝒜 d ∧ IsGradedCommutative 𝒜) := rfl

/-- Unfolding equivalence for `IsCommDGAlgebra` into `IsDGAlgebra` and homogeneous Koszul
commutativity. -/
@[simp, grind =]
theorem isCommDGAlgebra_iff {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} :
    IsCommDGAlgebra 𝒜 d ↔ IsDGAlgebra 𝒜 d ∧
      ∀ (p q : ℤ) (a b : A), a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a) := by
  rw [isCommDGAlgebra_def, isGradedCommutative_iff]

/-- Underlying `IsDGAlgebra` structure of a commutative differential graded algebra. -/
theorem IsCommDGAlgebra.isDGAlgebra {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (h : IsCommDGAlgebra 𝒜 d) : IsDGAlgebra 𝒜 d := h.1

/-- Underlying `IsGradedCommutative` instance of a commutative differential graded algebra. -/
theorem IsCommDGAlgebra.isGradedCommutative {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (h : IsCommDGAlgebra 𝒜 d) : IsGradedCommutative 𝒜 := h.2

/-- Constructor pairing `IsDGAlgebra 𝒜 d` with typeclass `[IsGradedCommutative 𝒜]`. -/
theorem IsDGAlgebra.isCommDGAlgebra {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    [IsGradedCommutative 𝒜] {d : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 d) : IsCommDGAlgebra 𝒜 d :=
  ⟨hA, inferInstance⟩

/-- Any graded-commutative `ℤ`-graded `R`-algebra equipped with the zero differential is a
commutative differential graded `R`-algebra. -/
theorem isCommDGAlgebra_zero (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] [IsGradedCommutative 𝒜] :
    IsCommDGAlgebra 𝒜 (0 : A →ₗ[R] A) := ⟨isDGAlgebra_zero 𝒜, inferInstance⟩

end CommDGAlgebra

/-! ### Trivial grading, parity coarsening, even centrality, odd squares, and even powers -/

/-- Every commutative ring `B` equipped with its trivial `ℤ`-grading concentrated in degree `0`
over a scalar semiring `R` is Koszul graded-commutative. -/
instance instIsGradedCommutativeTrivialGrading (R B : Type*) [Semiring R] [CommRing B]
    [Module R B] : IsGradedCommutative (trivialGrading R B) where
  mul_comm_koszul _ _ a b ha _ := by
    rcases (mem_trivialGrading_iff R B).mp ha with rfl | rfl
    · simp [mul_comm a b]
    · simp

/-- Every commutative ring `R` equipped with its trivial grading and zero differential is a
commutative differential graded `R`-algebra. -/
theorem isCommDGAlgebra_trivialGrading (R : Type*) [CommRing R] :
    IsCommDGAlgebra (trivialGrading R R) (0 : R →ₗ[R] R) :=
  ⟨isDGAlgebra_trivialGrading R, inferInstance⟩

/-- Coarsening a Koszul graded-commutative `ℤ`-indexed `R`-submodule family `𝒜` in a ring `A`
modulo `2` to `TauCeti.parityGrading 𝒜` yields a supercommutative `ZMod 2`-indexed submodule
family. -/
theorem IsGradedCommutative.isSuperCommutative_parityGrading {R A : Type*} [Semiring R] [Ring A]
    [Module R A] {𝒜 : ℤ → Submodule R A} [IsGradedCommutative 𝒜] :
    Superalgebra.IsSuperCommutative (TauCeti.parityGrading 𝒜) :=
  Superalgebra.isSuperCommutative_parityGrading IsGradedCommutative.mul_comm_koszul

/-- Global `Superalgebra.IsSuperCommutative` instance on the parity coarsening
`TauCeti.parityGrading 𝒜` of a Koszul graded-commutative submodule family `𝒜`. -/
instance instIsSuperCommutativeParityGrading {R A : Type*} [Semiring R] [Ring A] [Module R A]
    (𝒜 : ℤ → Submodule R A) [IsGradedCommutative 𝒜] :
    Superalgebra.IsSuperCommutative (TauCeti.parityGrading 𝒜) :=
  IsGradedCommutative.isSuperCommutative_parityGrading

section EvenCentrality

/-- In an internally `ℤ`-graded Koszul-commutative ring `A = ⨁ p, 𝒜 p`, every homogeneous element
`a ∈ 𝒜 p` of even degree `p` commutes with every element `b : A`. -/
theorem IsGradedCommutative.commute_of_even {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubmonoidClass σ A] {𝒜 : ℤ → σ} [DirectSum.Decomposition 𝒜] [IsGradedCommutative 𝒜]
    {p : ℤ} (hp : Even p) {a : A} (ha : a ∈ 𝒜 p) (b : A) : Commute a b := by
  rw [Commute, SemiconjBy]
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous q b => exact IsGradedCommutative.mul_comm_of_even_left hp ha b.property
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

/-- Every degree-`0` homogeneous element in an internally `ℤ`-graded Koszul-commutative ring
commutes with every element of the ambient ring. -/
theorem IsGradedCommutative.commute_of_mem_zero {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubmonoidClass σ A] {𝒜 : ℤ → σ} [DirectSum.Decomposition 𝒜] [IsGradedCommutative 𝒜]
    {a : A} (ha : a ∈ 𝒜 0) (b : A) : Commute a b :=
  IsGradedCommutative.commute_of_even Even.zero ha b

/-- Every even-degree homogeneous element in an internally `ℤ`-graded Koszul-commutative ring lies
in the ring center `Subring.center A`. -/
theorem IsGradedCommutative.mem_subringCenter_of_even {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubmonoidClass σ A] {𝒜 : ℤ → σ} [DirectSum.Decomposition 𝒜] [IsGradedCommutative 𝒜]
    {p : ℤ} (hp : Even p) {a : A} (ha : a ∈ 𝒜 p) : a ∈ Subring.center A :=
  Subring.mem_center_iff.mpr fun b ↦ (IsGradedCommutative.commute_of_even hp ha b).symm.eq

/-- Every even-degree homogeneous element `a ∈ 𝒜 p` of an internally `ℤ`-graded Koszul-commutative
`R`-algebra lies in the algebra center `Subalgebra.center R A`. -/
theorem IsGradedCommutative.mem_center_of_even {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] [IsGradedCommutative 𝒜]
    {p : ℤ} (hp : Even p) {a : A} (ha : a ∈ 𝒜 p) : a ∈ Subalgebra.center R A :=
  Subalgebra.mem_center_iff.mpr fun b ↦ (IsGradedCommutative.commute_of_even hp ha b).symm.eq

/-- Every degree-`0` element of an internally `ℤ`-graded Koszul-commutative `R`-algebra lies in
`Subalgebra.center R A`. -/
theorem IsGradedCommutative.mem_center_of_mem_zero {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] [IsGradedCommutative 𝒜]
    {a : A} (ha : a ∈ 𝒜 0) : a ∈ Subalgebra.center R A :=
  IsGradedCommutative.mem_center_of_even Even.zero ha

/-- Canonical commutative ring structure on the degree-`0` piece `↥(𝒜 0)` of a Koszul
graded-commutative `ℤ`-graded ring, extending `SetLike.GradeZero.instRing 𝒜` without diamonds. -/
instance instCommRingGradeZeroOfIsGradedCommutative {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℤ → σ) [SetLike.GradedMonoid 𝒜] [IsGradedCommutative 𝒜] :
    CommRing ↥(𝒜 0) :=
  { SetLike.GradeZero.instRing 𝒜 with
    mul_comm := fun a b ↦
      Subtype.ext (IsGradedCommutative.mul_comm_of_even_left Even.zero a.property b.property) }

end EvenCentrality

section OddElements

/-- Any two odd-degree homogeneous elements `a ∈ 𝒜 p` and `b ∈ 𝒜 q` in a Koszul graded-commutative
ring anticommute: `a * b = -(b * a)`. -/
theorem mul_comm_neg_of_odd {A σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ℤ → σ}
    [IsGradedCommutative 𝒜] {p q : ℤ} (hp : Odd p) (hq : Odd q) {a b : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) : a * b = -(b * a) := by
  rw [IsGradedCommutative.mul_comm_koszul ha hb, Int.negOnePow_odd _ (hp.mul hq), Units.neg_smul,
    one_smul]

/-- Every odd-degree homogeneous element `a ∈ 𝒜 p` in a Koszul graded-commutative ring satisfies
`(2 : ℕ) • a ^ 2 = 0`. -/
theorem two_nsmul_sq_eq_zero_of_odd {A σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ℤ → σ}
    [IsGradedCommutative 𝒜] {p : ℤ} (hp : Odd p) {a : A} (ha : a ∈ 𝒜 p) :
    2 • a ^ 2 = 0 := by
  rw [two_nsmul, sq, add_eq_zero_iff_eq_neg]
  exact mul_comm_neg_of_odd hp hp ha ha

/-- Every odd-degree homogeneous element `a ∈ 𝒜 p` in a Koszul graded-commutative `R`-module ring
satisfies `(2 : R) • a ^ 2 = 0`. -/
theorem two_smul_sq_eq_zero_of_odd {R A : Type*} [Semiring R] [Ring A] [Module R A]
    {𝒜 : ℤ → Submodule R A} [IsGradedCommutative 𝒜] {p : ℤ} (hp : Odd p) {a : A} (ha : a ∈ 𝒜 p) :
    (2 : R) • a ^ 2 = 0 := by
  rw [ofNat_smul_eq_nsmul]; exact two_nsmul_sq_eq_zero_of_odd hp ha

/-- When `2` is invertible in the scalar semiring `R`, every odd-degree homogeneous element
`a ∈ 𝒜 p` satisfies `a ^ 2 = 0`. -/
theorem sq_eq_zero_of_odd_of_invertible_two {R A : Type*} [Semiring R] [Invertible (2 : R)]
    [Ring A] [Module R A] {𝒜 : ℤ → Submodule R A} [IsGradedCommutative 𝒜] {p : ℤ}
    (hp : Odd p) {a : A} (ha : a ∈ 𝒜 p) : a ^ 2 = 0 := by
  apply eq_zero_of_eq_neg_of_invertible_two (R := R)
  simpa only [sq] using mul_comm_neg_of_odd hp hp ha ha

/-- When `2` is a unit in the scalar semiring `R`, every odd-degree homogeneous element `a ∈ 𝒜 p`
satisfies `a ^ 2 = 0`. -/
theorem sq_eq_zero_of_odd_of_isUnit_two {R A : Type*} [Semiring R] [Ring A] [Module R A]
    {𝒜 : ℤ → Submodule R A} [IsGradedCommutative 𝒜] (h2 : IsUnit (2 : R)) {p : ℤ}
    (hp : Odd p) {a : A} (ha : a ∈ 𝒜 p) : a ^ 2 = 0 := by
  obtain ⟨_⟩ := h2.nonempty_invertible
  exact sq_eq_zero_of_odd_of_invertible_two (R := R) hp ha

/-- When `2` is invertible in the scalar semiring `R`, every odd-degree homogeneous element
`a ∈ 𝒜 p` is nilpotent. -/
theorem isNilpotent_of_odd_of_invertible_two {R A : Type*} [Semiring R] [Invertible (2 : R)]
    [Ring A] [Module R A] {𝒜 : ℤ → Submodule R A} [IsGradedCommutative 𝒜] {p : ℤ}
    (hp : Odd p) {a : A} (ha : a ∈ 𝒜 p) : IsNilpotent a :=
  ⟨2, sq_eq_zero_of_odd_of_invertible_two hp ha⟩

/-- When the ambient ring `A` has no nonzero `2`-torsion elements (`∀ x : A, 2 • x = 0 → x = 0`),
every odd-degree homogeneous element `a ∈ 𝒜 p` satisfies `a ^ 2 = 0`. -/
theorem sq_eq_zero_of_odd_of_two_nsmul_eq_zero {A σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ℤ → σ}
    [IsGradedCommutative 𝒜] (h2 : ∀ x : A, 2 • x = 0 → x = 0) {p : ℤ} (hp : Odd p) {a : A}
    (ha : a ∈ 𝒜 p) : a ^ 2 = 0 :=
  h2 (a ^ 2) (two_nsmul_sq_eq_zero_of_odd hp ha)

/-- When the ambient ring `A` is additively torsion-free (`[IsAddTorsionFree A]`), every odd-degree
homogeneous element `a ∈ 𝒜 p` satisfies `a ^ 2 = 0`. -/
theorem sq_eq_zero_of_odd_of_isAddTorsionFree {A σ : Type*} [Ring A] [IsAddTorsionFree A]
    [SetLike σ A] {𝒜 : ℤ → σ} [IsGradedCommutative 𝒜] {p : ℤ} (hp : Odd p) {a : A}
    (ha : a ∈ 𝒜 p) : a ^ 2 = 0 :=
  two_nsmul_eq_zero.mp (two_nsmul_sq_eq_zero_of_odd hp ha)

end OddElements

section EvenPowers

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] [IsGradedCommutative 𝒜] {d : A →ₗ[R] A}

/-- In a graded-commutative differential graded `R`-algebra `(𝒜, d)`, every homogeneous element
`a ∈ 𝒜 p` of even degree `p` satisfies the power derivative formula
`d (a ^ (n + 1)) = (n + 1) • (a ^ n * d a)` for all `n : ℕ`. -/
theorem IsDGAlgebra.map_pow_succ_of_even (hA : IsDGAlgebra 𝒜 d) {p : ℤ} (hp : Even p) {a : A}
    (ha : a ∈ 𝒜 p) (n : ℕ) :
    d (a ^ (n + 1)) = (n + 1) • (a ^ n * d a) := by
  have hcomm : Commute a (d a) := IsGradedCommutative.commute_of_even hp ha (d a)
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : a * a ^ (n + 1) = a ^ (n + 2) := (pow_succ' a (n + 1)).symm
    have hadd : (n + 1 + 1) • (a ^ (n + 1) * d a) =
        a ^ (n + 1) * d a + (n + 1) • (a ^ (n + 1) * d a) := by
      rw [add_nsmul, one_nsmul, add_comm]
    rw [← hpow, hA.leibniz ha (a ^ (n + 1)), Int.negOnePow_even _ hp, one_smul,
      (hcomm.pow_left (n + 1)).symm.eq, ih, mul_smul_comm, ← mul_assoc, ← pow_succ' a n, hadd]

/-- Power derivative formula `d (a ^ (n + 1)) = (n + 1) • (a ^ n * d a)` for `a ∈ 𝒜 0`. -/
theorem IsDGAlgebra.map_pow_succ_of_mem_zero (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : a ∈ 𝒜 0)
    (n : ℕ) : d (a ^ (n + 1)) = (n + 1) • (a ^ n * d a) :=
  hA.map_pow_succ_of_even Even.zero ha n

/-- Square derivative formula `d (a ^ 2) = 2 • (a * d a)` for even-degree homogeneous elements. -/
theorem IsDGAlgebra.map_sq_of_even (hA : IsDGAlgebra 𝒜 d) {p : ℤ} (hp : Even p) {a : A}
    (ha : a ∈ 𝒜 p) : d (a ^ 2) = 2 • (a * d a) := by
  simpa only [pow_one] using hA.map_pow_succ_of_even hp ha 1

end EvenPowers

/-! ### Subalgebra, quotient, cycle, cohomology, and Koszul tensor closure -/

section SubalgebraQuotientCohomology

/-- Every `R`-subalgebra `S` of a Koszul graded-commutative `R`-algebra `A` inherits
`IsGradedCommutative` for its induced piece family `S.grading 𝒜`. -/
instance instIsGradedCommutativeSubalgebraGrading {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (S : Subalgebra R A) (𝒜 : ℤ → Submodule R A) [IsGradedCommutative 𝒜] :
    IsGradedCommutative (S.grading 𝒜) :=
  IsGradedCommutative.of_injective S.val.toRingHom Subtype.val_injective
    fun {_ _} hx ↦ (Subalgebra.mem_grading_iff S 𝒜).mp hx

/-- For any two-sided ideal `I` in a Koszul graded-commutative `R`-algebra `A`, the descended
quotient piece family `GradedAlgebra.quotientPiece 𝒜 I` on `A ⧸ I` is Koszul graded-commutative. -/
instance instIsGradedCommutativeQuotientPiece {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [IsGradedCommutative 𝒜] (I : Ideal A) [I.IsTwoSided] :
    IsGradedCommutative (GradedAlgebra.quotientPiece 𝒜 I) :=
  IsGradedCommutative.of_surjective_mem (Ideal.Quotient.mk I)
    fun {_ _} hx ↦ (GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hx

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] [IsGradedCommutative 𝒜] {d : A →ₗ[R] A}

namespace IsDGAlgebra

/-- The cycle algebra `hA.cycles` of a graded-commutative differential graded `R`-algebra is
Koszul graded-commutative for its induced grading `hA.cyclesDeg`. -/
instance instIsGradedCommutativeCyclesDeg (hA : IsDGAlgebra 𝒜 d) :
    IsGradedCommutative hA.cyclesDeg :=
  inferInstanceAs (IsGradedCommutative (hA.cycles.grading 𝒜))

/-- The cohomology algebra `hA.Cohomology` of a graded-commutative differential graded `R`-algebra
is Koszul graded-commutative for `hA.cohomologyGrading`. -/
instance instIsGradedCommutativeCohomologyGrading (hA : IsDGAlgebra 𝒜 d) :
    IsGradedCommutative hA.cohomologyGrading :=
  instIsGradedCommutativeQuotientPiece hA.cyclesDeg hA.boundaries.asIdeal

end IsDGAlgebra

end SubalgebraQuotientCohomology

section GradedTensorClosure

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  [IsGradedCommutative 𝒜] [IsGradedCommutative ℬ]

private theorem gradedTensor_tmul_mul_tmul_comm {p₁ q₁ p₂ q₂ : ℤ} {a₁ a₂ : A} {b₁ b₂ : B}
    (ha₁ : a₁ ∈ 𝒜 p₁) (hb₁ : b₁ ∈ ℬ q₁) (ha₂ : a₂ ∈ 𝒜 p₂) (hb₂ : b₂ ∈ ℬ q₂) :
    ((a₁ ᵍ⊗ₜ[R] b₁) * (a₂ ᵍ⊗ₜ[R] b₂) : 𝒜 ᵍ⊗[R] ℬ) =
      (((p₁ + q₁) * (p₂ + q₂)).negOnePow : ℤ) • ((a₂ ᵍ⊗ₜ[R] b₂) * (a₁ ᵍ⊗ₜ[R] b₁)) := by
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a₁ ⟨b₁, hb₁⟩ ⟨a₂, ha₂⟩ b₂,
    GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a₂ ⟨b₂, hb₂⟩ ⟨a₁, ha₁⟩ b₁,
    ← Int.negOnePow_def, ← Int.negOnePow_def,
    IsGradedCommutative.mul_comm_koszul ha₁ ha₂, IsGradedCommutative.mul_comm_koszul hb₁ hb₂]
  simp only [negOnePow_smul_eq_negOnePowCast_smul (R := R), ← Int.cast_smul_eq_zsmul R,
    gradedTensor_smul_tmul, gradedTensor_tmul_smul, smul_smul, ← negOnePowCast_eq_intCast,
    ← negOnePowCast_add]
  have hexp : (q₁ * p₂ + (q₁ * q₂ + p₁ * p₂)).negOnePow =
      ((p₁ + q₁) * (p₂ + q₂) + q₂ * p₁).negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨-(p₁ * q₂), by ring⟩
  rw [negOnePowCast_eq_intCast, hexp, ← negOnePowCast_eq_intCast]

/-- The Koszul-signed graded tensor product `𝒜 ᵍ⊗[R] ℬ` of two graded-commutative `R`-algebras is
Koszul graded-commutative for its total-degree grading `TauCeti.gradedTensorGrading 𝒜 ℬ`. -/
instance instIsGradedCommutativeGradedTensor :
    IsGradedCommutative (gradedTensorGrading 𝒜 ℬ) where
  mul_comm_koszul m n x y hx hy := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    have key : x ∈ LinearMap.ker
        ((GradedTensorProduct.mulHom 𝒜 ℬ).flip y -
          (((m * n).negOnePow : ℤ) : R) • GradedTensorProduct.mulHom 𝒜 ℬ y) := by
      refine gradedTensorGrading_le 𝒜 ℬ (fun p₁ a₁ ha₁ b₁ hb₁ ↦ ?_) hx
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.flip_apply,
        LinearMap.smul_apply, ← GradedTensorProduct.mul_def, sub_eq_zero]
      have key_y : y ∈ LinearMap.ker
          (GradedTensorProduct.mulHom 𝒜 ℬ (a₁ ᵍ⊗ₜ[R] b₁) -
            (((m * n).negOnePow : ℤ) : R) •
              (GradedTensorProduct.mulHom 𝒜 ℬ).flip (a₁ ᵍ⊗ₜ[R] b₁)) := by
        refine gradedTensorGrading_le 𝒜 ℬ (fun p₂ a₂ ha₂ b₂ hb₂ ↦ ?_) hy
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.flip_apply, ← GradedTensorProduct.mul_def, sub_eq_zero,
          Int.cast_smul_eq_zsmul R]
        have hm : p₁ + (m - p₁) = m := by ring
        have hn : p₂ + (n - p₂) = n := by ring
        simpa only [hm, hn] using gradedTensor_tmul_mul_tmul_comm 𝒜 ℬ ha₁ hb₁ ha₂ hb₂
      simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.flip_apply, ← GradedTensorProduct.mul_def, sub_eq_zero] using key_y
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.flip_apply,
      LinearMap.smul_apply, ← GradedTensorProduct.mul_def, sub_eq_zero] using key

end GradedTensorClosure

/-- The Koszul-signed tensor product of two commutative differential graded `R`-algebras is a
commutative differential graded `R`-algebra. -/
theorem isCommDGAlgebra_gradedTensorGrading {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    (hA : IsCommDGAlgebra 𝒜 dA) (hB : IsCommDGAlgebra ℬ dB) :
    IsCommDGAlgebra (gradedTensorGrading 𝒜 ℬ) (dgTensorDifferential 𝒜 ℬ dA dB) := by
  let _ : IsGradedCommutative 𝒜 := hA.isGradedCommutative
  let _ : IsGradedCommutative ℬ := hB.isGradedCommutative
  exact ⟨isDGAlgebra_gradedTensorGrading hA.isDGAlgebra hB.isDGAlgebra, inferInstance⟩

/-! ### Koszul tensor multiplication characterization of graded commutativity -/

namespace IsDGAlgebra

section TensorMultiplication

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- In a graded-commutative differential graded `R`-algebra `(𝒜, d)`, multiplication descends to a
canonical morphism of differential graded `R`-algebras
`dgMulHom : (𝒜 ᵍ⊗[R] 𝒜, dgTensorDifferential 𝒜 𝒜 d d) → (𝒜, d)` sending `a ᵍ⊗ₜ b ↦ a * b`. -/
noncomputable def dgMulHom [IsGradedCommutative 𝒜] (hA : IsDGAlgebra 𝒜 d) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading hA hA) hA :=
  dgTensorLift (DGAlgHom.id hA) (DGAlgHom.id hA) fun i j a b ↦ by
    simpa only [DGAlgHom.id_apply, ← Int.negOnePow_def, mul_comm j i] using
      IsGradedCommutative.mul_comm_koszul a.property b.property

/-- Explicit definition of `dgMulHom` via `dgTensorLift`. -/
theorem dgMulHom_def [IsGradedCommutative 𝒜] (hA : IsDGAlgebra 𝒜 d) :
    hA.dgMulHom = dgTensorLift (DGAlgHom.id hA) (DGAlgHom.id hA) (fun i j a b ↦ by
      simpa only [DGAlgHom.id_apply, ← Int.negOnePow_def, mul_comm j i] using
        IsGradedCommutative.mul_comm_koszul a.property b.property) := rfl

/-- On pure tensors, `dgMulHom` evaluates as ring multiplication `a ᵍ⊗ₜ b ↦ a * b`. -/
@[simp, grind =]
theorem dgMulHom_tmul [IsGradedCommutative 𝒜] (hA : IsDGAlgebra 𝒜 d) (a b : A) :
    hA.dgMulHom (a ᵍ⊗ₜ[R] b) = a * b := by simp [dgMulHom]

/-- `dgMulHom` retracts the left tensor factor inclusion `dgTensorIncludeLeft`. -/
@[simp, grind =]
theorem dgMulHom_comp_includeLeft [IsGradedCommutative 𝒜] (hA : IsDGAlgebra 𝒜 d) :
    hA.dgMulHom.comp (dgTensorIncludeLeft hA hA) = DGAlgHom.id hA := by ext; simp

/-- `dgMulHom` retracts the right tensor factor inclusion `dgTensorIncludeRight`. -/
@[simp, grind =]
theorem dgMulHom_comp_includeRight [IsGradedCommutative 𝒜] (hA : IsDGAlgebra 𝒜 d) :
    hA.dgMulHom.comp (dgTensorIncludeRight hA hA) = DGAlgHom.id hA := by ext; simp

/-- Any differential graded algebra morphism `μ : (𝒜 ᵍ⊗[R] 𝒜, d_⊗) → (𝒜, d)` retracting both
factor inclusions evaluates on every pure tensor as ring multiplication `μ (a ᵍ⊗ₜ b) = a * b`. -/
theorem dgAlgHom_tmul_of_comp_include (hA : IsDGAlgebra 𝒜 d)
    (μ : DGAlgHom (isDGAlgebra_gradedTensorGrading hA hA) hA)
    (hL : μ.comp (dgTensorIncludeLeft hA hA) = DGAlgHom.id hA)
    (hR : μ.comp (dgTensorIncludeRight hA hA) = DGAlgHom.id hA) (a b : A) :
    μ (a ᵍ⊗ₜ[R] b) = a * b := by
  have ha : μ (a ᵍ⊗ₜ[R] (1 : A)) = a := by
    simpa only [DGAlgHom.comp_apply, dgTensorIncludeLeft_apply, DGAlgHom.id_apply] using
      DFunLike.congr_fun hL a
  have hb : μ ((1 : A) ᵍ⊗ₜ[R] b) = b := by
    simpa only [DGAlgHom.comp_apply, dgTensorIncludeRight_apply, DGAlgHom.id_apply] using
      DFunLike.congr_fun hR b
  rw [← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 𝒜 a b, map_mul, ha, hb]

/-- Uniqueness of the differential graded multiplication morphism: any `DGAlgHom` out of
`𝒜 ᵍ⊗[R] 𝒜` retracting both factor inclusions coincides with `hA.dgMulHom`. -/
theorem dgMulHom_unique [IsGradedCommutative 𝒜] (hA : IsDGAlgebra 𝒜 d)
    (μ : DGAlgHom (isDGAlgebra_gradedTensorGrading hA hA) hA)
    (hL : μ.comp (dgTensorIncludeLeft hA hA) = DGAlgHom.id hA)
    (hR : μ.comp (dgTensorIncludeRight hA hA) = DGAlgHom.id hA) :
    μ = hA.dgMulHom :=
  dgTensorAlgHom_ext (hL.trans hA.dgMulHom_comp_includeLeft.symm)
    (hR.trans hA.dgMulHom_comp_includeRight.symm)

/-- On a graded-commutative differential graded `R`-algebra `(𝒜, d)`, `hA.dgMulHom` is the unique
morphism `(𝒜 ᵍ⊗[R] 𝒜, d_⊗) → (𝒜, d)` retracting `dgTensorIncludeLeft` and
`dgTensorIncludeRight`. -/
theorem existsUnique_dgMulHom [IsGradedCommutative 𝒜] (hA : IsDGAlgebra 𝒜 d) :
    ∃! μ : DGAlgHom (isDGAlgebra_gradedTensorGrading hA hA) hA,
      μ.comp (dgTensorIncludeLeft hA hA) = DGAlgHom.id hA ∧
        μ.comp (dgTensorIncludeRight hA hA) = DGAlgHom.id hA :=
  ⟨hA.dgMulHom, ⟨hA.dgMulHom_comp_includeLeft, hA.dgMulHom_comp_includeRight⟩,
    fun μ ⟨hL, hR⟩ ↦ hA.dgMulHom_unique μ hL hR⟩

/-- **Koszul Tensor Multiplication Characterization**: a differential graded `R`-algebra `(𝒜, d)`
is Koszul graded-commutative if and only if there exists a morphism of differential graded
`R`-algebras `μ : (𝒜 ᵍ⊗[R] 𝒜, d_⊗) → (𝒜, d)` such that `μ ∘ ι₁ = id` and `μ ∘ ι₂ = id`. -/
theorem isGradedCommutative_iff_exists_dgMulHom (hA : IsDGAlgebra 𝒜 d) :
    IsGradedCommutative 𝒜 ↔
      ∃ μ : DGAlgHom (isDGAlgebra_gradedTensorGrading hA hA) hA,
        μ.comp (dgTensorIncludeLeft hA hA) = DGAlgHom.id hA ∧
          μ.comp (dgTensorIncludeRight hA hA) = DGAlgHom.id hA := by
  refine ⟨fun _ ↦ ⟨hA.dgMulHom, hA.dgMulHom_comp_includeLeft, hA.dgMulHom_comp_includeRight⟩, ?_⟩
  rintro ⟨μ, hL, hR⟩
  refine ⟨fun p q a b ha hb ↦ ?_⟩
  have ha_mu : μ (a ᵍ⊗ₜ[R] (1 : A)) = a := by
    simpa only [DGAlgHom.comp_apply, dgTensorIncludeLeft_apply, DGAlgHom.id_apply] using
      DFunLike.congr_fun hL a
  have hb_mu : μ ((1 : A) ᵍ⊗ₜ[R] b) = b := by
    simpa only [DGAlgHom.comp_apply, dgTensorIncludeRight_apply, DGAlgHom.id_apply] using
      DFunLike.congr_fun hR b
  have hcomm := congrArg μ (gradedTensor_tmul_one_mul_one_tmul_comm ha hb)
  rw [map_mul, Units.smul_def, map_zsmul, map_mul, ha_mu, hb_mu, ← Units.smul_def] at hcomm
  exact hcomm

end TensorMultiplication

end IsDGAlgebra

/-! ### Koszul-opposite self-duality of graded-commutative differential graded algebras -/

section GradedOppositeDuality

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece]

variable (G) in
/-- When `G.piece` is Koszul graded-commutative, `GradedOpposite.op G` preserves products of
arbitrary elements: `op G (a * b) = op G a * op G b`. -/
theorem GradedOpposite.op_mul_of_isGradedCommutative [IsGradedCommutative G.piece] (a b : A) :
    GradedOpposite.op G (a * b) = GradedOpposite.op G a * GradedOpposite.op G b := by
  induction a using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | @homogeneous p a =>
    induction b using DirectSum.Decomposition.inductionOn G.piece with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | @homogeneous q b =>
      have hop_zsmul (n : ℤ) (x : A) :
          GradedOpposite.op G (n • x) = n • GradedOpposite.op G x := by
        rw [← GradedOpposite.opLinearEquiv_apply, map_zsmul, GradedOpposite.opLinearEquiv_apply]
      rw [GradedOpposite.op_mul G a.property b.property, IsGradedCommutative.mul_comm_koszul
          b.property a.property,
        Units.smul_def (q * p).negOnePow, hop_zsmul, ← Units.smul_def, smul_smul, mul_comm q p,
        Int.units_mul_self, one_smul]

variable (G) in
/-- Canonical `R`-algebra equivalence `A ≃ₐ[R] GradedOpposite G` induced by `GradedOpposite.op G`
when `G.piece` is Koszul graded-commutative. -/
noncomputable def toGradedOppositeAlgEquiv [IsGradedCommutative G.piece] :
    A ≃ₐ[R] GradedOpposite G :=
  AlgEquiv.ofLinearEquiv (GradedOpposite.opLinearEquiv G) fun a b ↦ by
    simp only [GradedOpposite.opLinearEquiv_apply]
    exact GradedOpposite.op_mul_of_isGradedCommutative G a b

variable (G) in
/-- Explicit definition of `toGradedOppositeAlgEquiv`. -/
theorem toGradedOppositeAlgEquiv_def [IsGradedCommutative G.piece] :
    toGradedOppositeAlgEquiv G =
      AlgEquiv.ofLinearEquiv (GradedOpposite.opLinearEquiv G) (fun a b ↦ by
        simp only [GradedOpposite.opLinearEquiv_apply]
        exact GradedOpposite.op_mul_of_isGradedCommutative G a b) := rfl

variable (G) in
/-- Evaluation of `toGradedOppositeAlgEquiv G` as `GradedOpposite.op G`. -/
@[simp, grind =]
theorem toGradedOppositeAlgEquiv_apply [IsGradedCommutative G.piece] (a : A) :
    toGradedOppositeAlgEquiv G a = GradedOpposite.op G a :=
  GradedOpposite.opLinearEquiv_apply G a

variable (G) in
/-- Evaluation of `(toGradedOppositeAlgEquiv G).symm` as `GradedOpposite.unop G`. -/
@[simp, grind =]
theorem toGradedOppositeAlgEquiv_symm_apply [IsGradedCommutative G.piece] (x : GradedOpposite G) :
    (toGradedOppositeAlgEquiv G).symm x = GradedOpposite.unop G x :=
  GradedOpposite.opLinearEquiv_symm_apply G x

/-- When `G.piece` is Koszul graded-commutative, so is its Koszul-signed opposite
`(GradedOpposite.grading G).piece`. -/
instance instIsGradedCommutativeGradedOpposite [IsGradedCommutative G.piece] :
    IsGradedCommutative (GradedOpposite.grading G).piece :=
  IsGradedCommutative.of_injective (toGradedOppositeAlgEquiv G).symm.toRingHom
    (toGradedOppositeAlgEquiv G).symm.injective fun {p x} hx ↦ by
      change (toGradedOppositeAlgEquiv G).symm x ∈ G.piece p
      rw [toGradedOppositeAlgEquiv_symm_apply]; exact (GradedOpposite.mem_piece_iff G p x).mp hx

/-- The Koszul-signed opposite `GradedOpposite G` is graded-commutative if and only if `G.piece` is
graded-commutative. -/
theorem isGradedCommutative_gradedOpposite_iff :
    IsGradedCommutative (GradedOpposite.grading G).piece ↔ IsGradedCommutative G.piece := by
  refine ⟨fun hop ↦ ⟨fun p q a b ha hb ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hop_a : GradedOpposite.op G a ∈ (GradedOpposite.grading G).piece p :=
    (GradedOpposite.op_mem_piece_iff G p a).mpr ha
  have hop_b : GradedOpposite.op G b ∈ (GradedOpposite.grading G).piece q :=
    (GradedOpposite.op_mem_piece_iff G q b).mpr hb
  have key := hop.mul_comm_koszul hop_a hop_b
  rw [GradedOpposite.op_mul G ha hb, GradedOpposite.op_mul G hb ha, smul_smul, mul_comm q p,
    Int.units_mul_self, one_smul] at key
  have key_unop := congrArg (GradedOpposite.opLinearEquiv G).symm key.symm
  simpa only [Units.smul_def, map_zsmul, GradedOpposite.opLinearEquiv_symm_apply,
    GradedOpposite.unop_op] using key_unop

namespace IsDGAlgebra

variable [IsGradedCommutative G.piece] {d : A →ₗ[R] A}

/-- **Koszul-Opposite Self-Duality (forward morphism)**: on a graded-commutative differential
graded `R`-algebra `(G.piece, d)`, `a ↦ GradedOpposite.op G a` is a morphism of differential graded
`R`-algebras onto the Koszul-signed opposite `hA.gradedOpposite`. -/
noncomputable def toGradedOppositeDGAlgHom (hA : IsDGAlgebra G.piece d) :
    DGAlgHom hA hA.gradedOpposite where
  toGradedAlgHom :=
    { toAlgHom := (toGradedOppositeAlgEquiv G).toAlgHom
      map_mem := fun {p a} ha ↦ by
        change toGradedOppositeAlgEquiv G a ∈ (GradedOpposite.grading G).piece p
        rw [toGradedOppositeAlgEquiv_apply]; exact (GradedOpposite.op_mem_piece_iff G p a).mpr ha }
  map_d' a := by
    change GradedOpposite.differential G d (toGradedOppositeAlgEquiv G a) =
      toGradedOppositeAlgEquiv G (d a)
    simp

/-- Explicit definition of `toGradedOppositeDGAlgHom`. -/
theorem toGradedOppositeDGAlgHom_def (hA : IsDGAlgebra G.piece d) :
    hA.toGradedOppositeDGAlgHom =
      { toGradedAlgHom :=
          { toAlgHom := (toGradedOppositeAlgEquiv G).toAlgHom, map_mem := fun ha ↦ by
              change toGradedOppositeAlgEquiv G _ ∈ (GradedOpposite.grading G).piece _
              rw [toGradedOppositeAlgEquiv_apply]
              exact (GradedOpposite.op_mem_piece_iff G _ _).mpr ha }
        map_d' := fun a ↦ by
          change GradedOpposite.differential G d (toGradedOppositeAlgEquiv G a) =
            toGradedOppositeAlgEquiv G (d a); simp } := rfl

/-- Evaluation of `toGradedOppositeDGAlgHom` as `GradedOpposite.op G`. -/
@[simp, grind =]
theorem toGradedOppositeDGAlgHom_apply (hA : IsDGAlgebra G.piece d) (a : A) :
    hA.toGradedOppositeDGAlgHom a = GradedOpposite.op G a :=
  toGradedOppositeAlgEquiv_apply G a

/-- **Koszul-Opposite Self-Duality (inverse morphism)**: on a graded-commutative differential
graded `R`-algebra `(G.piece, d)`, `x ↦ GradedOpposite.unop G x` is the inverse morphism of
differential graded `R`-algebras from `hA.gradedOpposite` back to `hA`. -/
noncomputable def fromGradedOppositeDGAlgHom (hA : IsDGAlgebra G.piece d) :
    DGAlgHom hA.gradedOpposite hA where
  toGradedAlgHom :=
    { toAlgHom := (toGradedOppositeAlgEquiv G).symm.toAlgHom
      map_mem := fun {p x} hx ↦ by
        change (toGradedOppositeAlgEquiv G).symm x ∈ G.piece p
        rw [toGradedOppositeAlgEquiv_symm_apply]; exact (GradedOpposite.mem_piece_iff G p x).mp hx }
  map_d' x := by
    change d ((toGradedOppositeAlgEquiv G).symm x) =
      (toGradedOppositeAlgEquiv G).symm (GradedOpposite.differential G d x)
    simp

/-- Explicit definition of `fromGradedOppositeDGAlgHom`. -/
theorem fromGradedOppositeDGAlgHom_def (hA : IsDGAlgebra G.piece d) :
    hA.fromGradedOppositeDGAlgHom =
      { toGradedAlgHom :=
          { toAlgHom := (toGradedOppositeAlgEquiv G).symm.toAlgHom, map_mem := fun hx ↦ by
              change (toGradedOppositeAlgEquiv G).symm _ ∈ G.piece _
              rw [toGradedOppositeAlgEquiv_symm_apply]
              exact (GradedOpposite.mem_piece_iff G _ _).mp hx }
        map_d' := fun x ↦ by
          change d ((toGradedOppositeAlgEquiv G).symm x) =
            (toGradedOppositeAlgEquiv G).symm (GradedOpposite.differential G d x); simp } := rfl

/-- Evaluation of `fromGradedOppositeDGAlgHom` as `GradedOpposite.unop G`. -/
@[simp, grind =]
theorem fromGradedOppositeDGAlgHom_apply (hA : IsDGAlgebra G.piece d) (x : GradedOpposite G) :
    hA.fromGradedOppositeDGAlgHom x = GradedOpposite.unop G x :=
  toGradedOppositeAlgEquiv_symm_apply G x

/-- Left-inverse identity `fromGradedOppositeDGAlgHom ∘ toGradedOppositeDGAlgHom = id`. -/
@[simp, grind =]
theorem fromGradedOppositeDGAlgHom_comp_toGradedOppositeDGAlgHom (hA : IsDGAlgebra G.piece d) :
    hA.fromGradedOppositeDGAlgHom.comp hA.toGradedOppositeDGAlgHom = DGAlgHom.id hA := by ext; simp

/-- Right-inverse identity `toGradedOppositeDGAlgHom ∘ fromGradedOppositeDGAlgHom = id`. -/
@[simp, grind =]
theorem toGradedOppositeDGAlgHom_comp_fromGradedOppositeDGAlgHom (hA : IsDGAlgebra G.piece d) :
    hA.toGradedOppositeDGAlgHom.comp hA.fromGradedOppositeDGAlgHom =
      DGAlgHom.id hA.gradedOpposite := by ext; simp

/-- On a graded-commutative differential graded `R`-algebra, `hA.toGradedOppositeDGAlgHom` is
bijective. -/
theorem toGradedOppositeDGAlgHom_bijective (hA : IsDGAlgebra G.piece d) :
    Function.Bijective hA.toGradedOppositeDGAlgHom :=
  Function.bijective_iff_has_inverse.mpr
    ⟨hA.fromGradedOppositeDGAlgHom, fun a ↦ by simp, fun x ↦ by simp⟩

/-- On a graded-commutative differential graded `R`-algebra, `hA.fromGradedOppositeDGAlgHom` is
bijective. -/
theorem fromGradedOppositeDGAlgHom_bijective (hA : IsDGAlgebra G.piece d) :
    Function.Bijective hA.fromGradedOppositeDGAlgHom :=
  Function.bijective_iff_has_inverse.mpr
    ⟨hA.toGradedOppositeDGAlgHom, fun x ↦ by simp, fun a ↦ by simp⟩

end IsDGAlgebra

end GradedOppositeDuality

/-! ### Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses

private def cdgaWitnessSnd2 (R : Type u) [CommRing R] : TrivSqZeroExt R (R × R) →ₗ[R] R :=
  (LinearMap.snd R R R).comp (TrivSqZeroExt.sndHom R (R × R))

@[simp] private theorem cdgaWitnessSnd2_apply (R : Type u) [CommRing R]
    (z : TrivSqZeroExt R (R × R)) : cdgaWitnessSnd2 R z = z.snd.2 := rfl

private def cdgaWitnessInr2 (R : Type u) [CommRing R] : R →ₗ[R] TrivSqZeroExt R (R × R) :=
  (TrivSqZeroExt.inrHom R (R × R)).comp (LinearMap.inr R R R)

@[simp] private theorem cdgaWitnessInr2_apply (R : Type u) [CommRing R] (y : R) :
    cdgaWitnessInr2 R y = TrivSqZeroExt.inr (0, y) := rfl

private def cdgaWitnessDiff (R : Type u) [CommRing R] :
    TrivSqZeroExt R (R × R) →ₗ[R] TrivSqZeroExt R (R × R) :=
  (cdgaWitnessInr2 R).comp ((LinearMap.fst R R R).comp (TrivSqZeroExt.sndHom R (R × R)))

@[simp] private theorem cdgaWitnessDiff_apply (R : Type u) [CommRing R]
    (z : TrivSqZeroExt R (R × R)) : cdgaWitnessDiff R z = TrivSqZeroExt.inr (0, z.snd.1) := rfl

private def cdgaWitnessPiece (R : Type u) [CommRing R] (p : ℤ) :
    Submodule R (TrivSqZeroExt R (R × R)) :=
  if p = 0 then LinearMap.ker (cdgaWitnessSnd2 R)
  else if p = 1 then LinearMap.range (cdgaWitnessInr2 R) else ⊥

private theorem mem_cdgaWitnessPiece_zero {R : Type u} [CommRing R]
    {z : TrivSqZeroExt R (R × R)} : z ∈ cdgaWitnessPiece R 0 ↔ z.snd.2 = 0 := Iff.rfl

private theorem mem_cdgaWitnessPiece_one {R : Type u} [CommRing R]
    {z : TrivSqZeroExt R (R × R)} : z ∈ cdgaWitnessPiece R 1 ↔ z.fst = 0 ∧ z.snd.1 = 0 := by
  simp only [cdgaWitnessPiece, one_ne_zero, ↓reduceIte, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy]; exact ⟨rfl, rfl⟩,
    fun ⟨hf, hs⟩ ↦ ⟨z.snd.2, TrivSqZeroExt.ext hf.symm (Prod.ext hs.symm rfl)⟩⟩

private theorem cdgaWitnessPiece_eq_bot {R : Type u} [CommRing R] {p : ℤ} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) : cdgaWitnessPiece R p = ⊥ := by simp [cdgaWitnessPiece, hp0, hp1]

@[instance_reducible]
private noncomputable def gradedAlgebraCdgaWitnessPiece (R : Type u) [CommRing R] :
    GradedAlgebra (cdgaWitnessPiece R) := by
  let proj0 := (LinearMap.id - (cdgaWitnessInr2 R).comp (cdgaWitnessSnd2 R)).codRestrict
    (cdgaWitnessPiece R 0) fun _ ↦ mem_cdgaWitnessPiece_zero.mpr (by simp)
  let proj1 := ((cdgaWitnessInr2 R).comp (cdgaWitnessSnd2 R)).codRestrict
    (cdgaWitnessPiece R 1) fun _ ↦ mem_cdgaWitnessPiece_one.mpr ⟨rfl, rfl⟩
  let dec := (DirectSum.lof R ℤ (fun p ↦ ↥(cdgaWitnessPiece R p)) 0).comp proj0 +
    (DirectSum.lof R ℤ (fun p ↦ ↥(cdgaWitnessPiece R p)) 1).comp proj1
  have hdec : DirectSum.Decomposition (cdgaWitnessPiece R) :=
    DirectSum.Decomposition.ofLinearMap (cdgaWitnessPiece R) dec
      (LinearMap.ext fun _ ↦ by ext <;> simp [dec, proj0, proj1])
      (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rcases eq_or_ne p 0 with rfl | hp0
        · have hx2 := mem_cdgaWitnessPiece_zero.mp x.property
          have h0 : proj0 x.val = x := Subtype.ext (by ext <;> simp [proj0, hx2])
          have h1 : proj1 x.val = 0 := Subtype.ext (by ext <;> simp [proj1, hx2])
          simp [dec, h0, h1]
        · rcases eq_or_ne p 1 with rfl | hp1
          · obtain ⟨hf, hs1⟩ := mem_cdgaWitnessPiece_one.mp x.property
            have h0 : proj0 x.val = 0 := Subtype.ext (by ext <;> simp [proj0, hf, hs1])
            have h1 : proj1 x.val = x := Subtype.ext (by ext <;> simp [proj1, hf, hs1])
            simp [dec, h0, h1]
          · have hx0 : x = 0 :=
              Subtype.ext ((Submodule.eq_bot_iff _).mp
                  (cdgaWitnessPiece_eq_bot hp0 hp1) x.val x.property)
            subst hx0; simp)
  exact
    { one_mem := mem_cdgaWitnessPiece_zero.mpr rfl
      mul_mem := fun p q a b ha hb ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · rcases eq_or_ne q 0 with rfl | hq0
          · simp [mem_cdgaWitnessPiece_zero, mem_cdgaWitnessPiece_zero.mp ha,
              mem_cdgaWitnessPiece_zero.mp hb]
          · rcases eq_or_ne q 1 with rfl | hq1
            · obtain ⟨hbf, hbs1⟩ := mem_cdgaWitnessPiece_one.mp hb
              simp [mem_cdgaWitnessPiece_one, hbf, hbs1]
            · simp [(Submodule.eq_bot_iff _).mp (cdgaWitnessPiece_eq_bot hq0 hq1) b hb]
        · rcases eq_or_ne p 1 with rfl | hp1
          · obtain ⟨haf, has1⟩ := mem_cdgaWitnessPiece_one.mp ha
            rcases eq_or_ne q 0 with rfl | hq0
            · simp [mem_cdgaWitnessPiece_one, haf, has1]
            · rcases eq_or_ne q 1 with rfl | hq1
              · obtain ⟨hbf, _⟩ := mem_cdgaWitnessPiece_one.mp hb
                rw [show a * b = 0 by ext <;> simp [haf, hbf]]; exact zero_mem _
              · simp [(Submodule.eq_bot_iff _).mp (cdgaWitnessPiece_eq_bot hq0 hq1) b hb]
          · simp [(Submodule.eq_bot_iff _).mp (cdgaWitnessPiece_eq_bot hp0 hp1) a ha]
      __ := hdec }

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial commutative differential
graded `R`-algebra `(A, 𝒜, d)` with nonzero differential `d ≠ 0` and a nonzero degree-`1` element
(realized on the square-zero extension `A = R ⊕ (R × R)` with `d (r, (x, y)) = (0, (0, x))`). -/
theorem exists_nontrivial_isCommDGAlgebra_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (inst𝒜 : GradedAlgebra 𝒜) (d : A →ₗ[R] A),
      @IsCommDGAlgebra R A _ _ _ 𝒜 inst𝒜 d ∧ d ≠ 0 ∧ ∃ x ∈ 𝒜 1, x ≠ 0 := by
  let inst𝒜 : GradedAlgebra (cdgaWitnessPiece R) := gradedAlgebraCdgaWitnessPiece R
  let _ : GradedAlgebra (cdgaWitnessPiece R) := inst𝒜
  have hDG : IsDGAlgebra (cdgaWitnessPiece R) (cdgaWitnessDiff R) :=
    { map_mem := fun {p a} ha ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · exact mem_cdgaWitnessPiece_one.mpr ⟨rfl, rfl⟩
        · rcases eq_or_ne p 1 with rfl | hp1
          · rw [show cdgaWitnessDiff R a = 0 by ext <;> simp [(mem_cdgaWitnessPiece_one.mp ha).2]]
            exact zero_mem _
          · rw [(Submodule.eq_bot_iff _).mp (cdgaWitnessPiece_eq_bot hp0 hp1) a ha, map_zero]
            exact zero_mem _
      sq_zero := fun _ ↦ by ext <;> simp
      leibniz := fun {p a} ha b ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · ext <;> simp [add_comm, mul_comm]
        · rcases eq_or_ne p 1 with rfl | hp1
          · obtain ⟨haf, has1⟩ := mem_cdgaWitnessPiece_one.mp ha
            ext <;> simp [haf, has1, Int.negOnePow_one]
          · rw [(Submodule.eq_bot_iff _).mp (cdgaWitnessPiece_eq_bot hp0 hp1) a ha, zero_mul,
              map_zero]; simp }
  have hComm : IsGradedCommutative (cdgaWitnessPiece R) :=
    { mul_comm_koszul := fun p q a b ha hb ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp [mul_comm a b]
        · rcases eq_or_ne p 1 with rfl | hp1
          · rcases eq_or_ne q 0 with rfl | hq0
            · simp [mul_comm a b]
            · rcases eq_or_ne q 1 with rfl | hq1
              · obtain ⟨haf, _⟩ := mem_cdgaWitnessPiece_one.mp ha
                obtain ⟨hbf, _⟩ := mem_cdgaWitnessPiece_one.mp hb
                simp [show a * b = 0 by ext <;> simp [haf, hbf],
                  show b * a = 0 by ext <;> simp [haf, hbf]]
              · simp [(Submodule.eq_bot_iff _).mp (cdgaWitnessPiece_eq_bot hq0 hq1) b hb]
          · simp [(Submodule.eq_bot_iff _).mp (cdgaWitnessPiece_eq_bot hp0 hp1) a ha] }
  have hd_ne : cdgaWitnessDiff R ≠ 0 := fun hd0 ↦ by
    have hval := congrArg (fun z : TrivSqZeroExt R (R × R) ↦ z.snd.2)
      (LinearMap.congr_fun hd0 (TrivSqZeroExt.inr (1, 0)))
    simp at hval
  have hodd : ∃ x ∈ cdgaWitnessPiece R 1, x ≠ 0 :=
    ⟨TrivSqZeroExt.inr (0, 1), mem_cdgaWitnessPiece_one.mpr ⟨rfl, rfl⟩, fun h ↦
      one_ne_zero (α := R) (congrArg (fun z : TrivSqZeroExt R (R × R) ↦ z.snd.2) h)⟩
  exact ⟨TrivSqZeroExt R (R × R), inferInstance, inferInstance, inferInstance,
    cdgaWitnessPiece R, inst𝒜, cdgaWitnessDiff R, ⟨hDG, hComm⟩, hd_ne, hodd⟩

/-- Over every nontrivial commutative ring `R`, the `2 × 2` matrix algebra
`Matrix (Fin 2) (Fin 2) R` concentrated in degree `0` fails `IsGradedCommutative`, witnessed by the
elementary matrices `E₁₂` and `E₂₁`. -/
theorem not_isGradedCommutative_trivialGrading_matrix_fin_two (R : Type u) [CommRing R]
    [Nontrivial R] :
    ¬ IsGradedCommutative (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) := by
  intro hcomm
  let E₁₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E₂₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h₁₂ : E₁₂ ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 :=
    (mem_trivialGrading_iff R _).mpr (Or.inl rfl)
  have h₂₁ : E₂₁ ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 :=
    (mem_trivialGrading_iff R _).mpr (Or.inl rfl)
  have hmul := IsGradedCommutative.mul_comm_koszul h₁₂ h₂₁
  simp only [zero_mul, Int.negOnePow_zero, one_smul] at hmul
  have hentry := congrFun (congrFun hmul 0) 0
  simp [E₁₂, E₂₁, Matrix.mul_apply] at hentry

/-- Over every nontrivial commutative ring `R`, `(Matrix (Fin 2) (Fin 2) R, 0)` with its trivial
grading is a differential graded `R`-algebra that fails `IsCommDGAlgebra`. -/
theorem not_isCommDGAlgebra_trivialGrading_matrix_fin_two (R : Type u) [CommRing R]
    [Nontrivial R] :
    ¬ IsCommDGAlgebra (trivialGrading R (Matrix (Fin 2) (Fin 2) R))
        (0 : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R) :=
  fun h ↦ not_isGradedCommutative_trivialGrading_matrix_fin_two R h.isGradedCommutative

/-- Over every nontrivial commutative ring `R`, `Matrix (Fin 2) (Fin 2) R` equipped with its trivial
degree-`0` grading and zero differential is a nontrivial differential graded `R`-algebra that is
not Koszul graded-commutative. -/
theorem exists_nontrivial_isDGAlgebra_not_isGradedCommutative (R : Type u) [CommRing R]
    [Nontrivial R] :
    Nontrivial (Matrix (Fin 2) (Fin 2) R) ∧
      IsDGAlgebra (trivialGrading R (Matrix (Fin 2) (Fin 2) R))
        (0 : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R) ∧
      ¬ IsGradedCommutative (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) :=
  ⟨inferInstance, isDGAlgebra_zero _, not_isGradedCommutative_trivialGrading_matrix_fin_two R⟩

end SeparationWitnesses

end TauCeti
