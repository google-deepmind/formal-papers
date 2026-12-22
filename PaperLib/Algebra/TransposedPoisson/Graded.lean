module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Graded Transposed Poisson Algebras and the Unital Parity Dichotomy

This module develops `ℤ`-graded transposed Poisson algebras of arbitrary integer degree `k` over a
commutative ring `R`, following `TauCeti.IsGradedCommutative`, `TauCeti.IsGradedLieAlgebra`, and
`TauCeti.IsGradedDerivation`:

1. **Non-unital graded commutativity, graded transposed Leibniz, and graded half-derivations**:
   `TauCeti.IsNonUnitalGradedCommutative`, `TauCeti.IsGradedTransposedLeibniz`,
   `TauCeti.IsGradedTransposedPoisson`, and `TauCeti.IsGradedHalfDerivation`, showing left
   multiplication by homogeneous elements yields graded `1/2`-derivations.
2. **Sign forcing, half-derivation rigidity, and master parity identity**:
   graded skew-symmetry forces the shifted sign `(-1)^(r * (p + k))` (whereas the unshifted sign
   incurs a `(1 - (-1)^(k * r))` defect); absence of nontrivial graded `1/2`-derivations over a
   field of rank `> 1` forces zero multiplication; characteristic-free master parity identity and
   even-degree graded cyclic identity.
3. **Unital parity dichotomy, automatic Jacobi, and negative-odd rigidity**:
   unital reconstruction and parity split; even-degree bijection with `gradedDerivationSubmodule`
   via `evenDerivationBracket`; odd-degree bijection with `𝒜 k` via `oddElementBracket`; automatic
   graded Jacobi in both parities; and odd-degree / negative-odd rigidity.
4. **Nontrivial separation witnesses** on `ExteriorAlgebra R R` with
   `TauCeti.ExteriorAlgebra.integerGrading R R` at `k = 1` (positive) and `k = -1` (negative).

## Main declarations

- `TauCeti.IsNonUnitalGradedCommutative`, `TauCeti.IsGradedTransposedLeibniz`,
  `TauCeti.IsGradedTransposedPoisson`, `TauCeti.IsGradedHalfDerivation`,
  `TauCeti.IsGradedHalfDerivation.IsScalar`,
  `TauCeti.IsGradedTransposedLeibniz.isGradedHalfDerivation_mulLeft`.
- `TauCeti.gradedTransposedLeibniz_swap_iff`,
  `TauCeti.unshifted_transposedLeibniz_swap_defect`,
  `TauCeti.mul_eq_zero_of_isGradedHalfDerivation_isScalar`,
  `TauCeti.mul_eq_zero_of_isGradedHalfDerivation_isScalar_of_one_lt_finrank`,
  `TauCeti.IsGradedTransposedPoisson.master_parity_identity`,
  `TauCeti.IsGradedTransposedPoisson.cyclic_even`.
- `TauCeti.IsGradedTransposedLeibniz.unital_reconstruction`,
  `TauCeti.IsGradedTransposedLeibniz.unital_parity_split`,
  `TauCeti.evenDerivationBracket`, `TauCeti.isGradedTransposedPoisson_evenDerivationBracket`,
  `TauCeti.oddElementBracket`,
  `TauCeti.isGradedTransposedPoisson_oddElementBracket`,
  `TauCeti.gradedTransposedPoissonSubmodule`, `TauCeti.gradedEvenTransposedEquiv`,
  `TauCeti.gradedOddTransposedEquiv`,
  `TauCeti.isGradedTransposedPoisson_iff_eq_zero_of_odd_of_eq_bot`,
  `TauCeti.isGradedTransposedPoisson_iff_eq_zero_of_odd_of_neg`.
- `TauCeti.exists_nontrivial_isGradedTransposedPoisson_odd_one`,
  `TauCeti.not_isGradedTransposedPoisson_exterior_contractLeft_wronskian`,
  `TauCeti.exists_nontrivial_not_isGradedTransposedPoisson_neg_one`.
-/

@[expose] public section

open scoped DirectSum

namespace TauCeti

private lemma units_smul_mul_left' {A : Type*} [NonUnitalNonAssocRing A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma mul_units_smul_right' {A : Type*} [NonUnitalNonAssocRing A] (u : ℤˣ) (x y : A) :
    x * (u • y) = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma units_smul_nsmul_comm {M : Type*} [AddCommGroup M] (u : ℤˣ) (n : ℕ) (x : M) :
    u • (n • x) = n • (u • x) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma invOf_two_smul_eq_iff {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x y : M} : x = ⅟(2 : R) • y ↔ (2 : ℕ) • x = y := by
  have h2 : ∀ z : M, (2 : ℕ) • z = (2 : R) • z := fun z ↦ by
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat]
  exact ⟨fun h ↦ by rw [h, h2, smul_smul, mul_invOf_self, one_smul],
    fun h ↦ by rw [← h, h2, smul_smul, invOf_mul_self, one_smul]⟩

private lemma eq_of_two_nsmul_eq {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x y : M} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  have h2x : (2 : ℕ) • x = (2 : R) • x := by rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat]
  have h2y : (2 : ℕ) • y = (2 : R) • y := by rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat]
  rw [h2x, h2y] at h
  simpa only [smul_smul, invOf_mul_self, one_smul] using congrArg (⅟(2 : R) • ·) h

private lemma eq_zero_of_two_nsmul_eq_zero {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x : M} (h : (2 : ℕ) • x = 0) : x = 0 :=
  eq_of_two_nsmul_eq (R := R) (by simpa using h)

/-! ### 1. Non-unital graded commutativity and core graded transposed definitions -/

section CoreDefs

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Koszul graded commutativity of `𝒜 : ℤ → Submodule R A` in a not-necessarily-unital ring `A`:
`a * b = (-1)^(p * q) • (b * a)` for `a ∈ 𝒜 p`, `b ∈ 𝒜 q`. -/
class IsNonUnitalGradedCommutative (𝒜 : ℤ → Submodule R A) : Prop where
  /-- Homogeneous elements commute up to the Koszul sign `(p * q).negOnePow`. -/
  mul_comm_koszul :
    ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a)

/-- Characterization of `IsNonUnitalGradedCommutative` by homogeneous Koszul commutation. -/
theorem isNonUnitalGradedCommutative_iff {𝒜 : ℤ → Submodule R A} :
    IsNonUnitalGradedCommutative 𝒜 ↔
      ∀ (p q : ℤ) (a b : A), a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a) :=
  ⟨fun h _ _ _ _ ha hb ↦ h.mul_comm_koszul ha hb,
    fun h ↦ ⟨fun _ _ _ _ ha hb ↦ h _ _ _ _ ha hb⟩⟩

/-- Every unital Koszul graded-commutative `ℤ`-graded `R`-algebra is non-unitally graded
commutative. -/
instance instIsNonUnitalGradedCommutativeOfIsGradedCommutative {B : Type*} [Ring B] [Module R B]
    (ℬ : ℤ → Submodule R B) [IsGradedCommutative ℬ] : IsNonUnitalGradedCommutative ℬ where
  mul_comm_koszul {_ _ _ _} ha hb := IsGradedCommutative.mul_comm_koszul ha hb

/-- The **graded transposed Leibniz rule of degree `k`** for `B : A →ₗ[R] A →ₗ[R] A` on `(A, 𝒜)`:
`2 • (z * B x y) = B (z * x) y + (-1)^(r * (p + k)) • B x (z * y)` on homogeneous elements. -/
class IsGradedTransposedLeibniz (𝒜 : ℤ → Submodule R A) (k : ℤ)
    (B : A →ₗ[R] A →ₗ[R] A) : Prop where
  /-- Shifted-sign graded transposed Leibniz identity on homogeneous elements. -/
  transposed_leibniz : ∀ ⦃p q r : ℤ⦄ ⦃x y z : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → z ∈ 𝒜 r →
    (2 : ℕ) • (z * B x y) = B (z * x) y + (r * (p + k)).negOnePow • B x (z * y)

/-- Characterization of `IsGradedTransposedLeibniz` on homogeneous triples. -/
theorem isGradedTransposedLeibniz_iff {𝒜 : ℤ → Submodule R A} {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A} :
    IsGradedTransposedLeibniz 𝒜 k B ↔
      ∀ (p q r : ℤ) (x y z : A), x ∈ 𝒜 p → y ∈ 𝒜 q → z ∈ 𝒜 r →
        (2 : ℕ) • (z * B x y) = B (z * x) y + (r * (p + k)).negOnePow • B x (z * y) :=
  ⟨fun h _ _ _ _ _ _ hx hy hz ↦ h.transposed_leibniz hx hy hz,
    fun h ↦ ⟨fun _ _ _ _ _ _ hx hy hz ↦ h _ _ _ _ _ _ hx hy hz⟩⟩

/-- When `2` is invertible in `R`, the graded transposed Leibniz rule divides by `2`. -/
theorem IsGradedTransposedLeibniz.mul_bracket_eq_invOf_two [Invertible (2 : R)]
    {𝒜 : ℤ → Submodule R A} {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hB : IsGradedTransposedLeibniz 𝒜 k B) {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    z * B x y = ⅟(2 : R) • (B (z * x) y + (r * (p + k)).negOnePow • B x (z * y)) :=
  invOf_two_smul_eq_iff.mpr (hB.transposed_leibniz hx hy hz)

/-- The zero bilinear map satisfies `IsGradedTransposedLeibniz` of every degree `k`. -/
theorem isGradedTransposedLeibniz_zero (𝒜 : ℤ → Submodule R A) (k : ℤ) :
    IsGradedTransposedLeibniz 𝒜 k (0 : A →ₗ[R] A →ₗ[R] A) where
  transposed_leibniz {_ _ _ _ _ _} _ _ _ := by simp

/-- A **graded transposed Poisson algebra of degree `k`**: an internally `ℤ`-graded associative
algebra `(A, 𝒜)` equipped with a degree-`k` graded Lie bracket `B` satisfying
`IsGradedTransposedLeibniz 𝒜 k B`. -/
class IsGradedTransposedPoisson (𝒜 : ℤ → Submodule R A) (k : ℤ)
    (B : A →ₗ[R] A →ₗ[R] A) : Prop extends
    IsGradedLieAlgebra 𝒜 k B, IsGradedTransposedLeibniz 𝒜 k B

/-- Characterization of `IsGradedTransposedPoisson` as `IsGradedLieAlgebra` paired with
`IsGradedTransposedLeibniz`. -/
@[simp, grind =]
theorem isGradedTransposedPoisson_iff {𝒜 : ℤ → Submodule R A} {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A} :
    IsGradedTransposedPoisson 𝒜 k B ↔
      IsGradedLieAlgebra 𝒜 k B ∧ IsGradedTransposedLeibniz 𝒜 k B :=
  ⟨fun h ↦ ⟨h.toIsGradedLieAlgebra, h.toIsGradedTransposedLeibniz⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsGradedLieAlgebra := h₁, toIsGradedTransposedLeibniz := h₂ }⟩

/-- The zero bracket makes every `ℤ`-graded ring a graded transposed Poisson algebra of any
degree `k`. -/
theorem isGradedTransposedPoisson_zero (𝒜 : ℤ → Submodule R A) (k : ℤ) :
    IsGradedTransposedPoisson 𝒜 k (0 : A →ₗ[R] A →ₗ[R] A) :=
  isGradedTransposedPoisson_iff.mpr
    ⟨isGradedLieAlgebra_zero 𝒜 k, isGradedTransposedLeibniz_zero 𝒜 k⟩

end CoreDefs

section GradedHalfDerivation

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A **homogeneous graded `1/2`-derivation of degree `r`** on `(L, ℒ)` with a degree-`k`
bracket `B`: `φ (ℒ p) ⊆ ℒ (p + r)` and
`2 • φ (B x y) = B (φ x) y + (-1)^(r * (p + k)) • B x (φ y)` on `x ∈ ℒ p`, `y ∈ ℒ q`. -/
class IsGradedHalfDerivation (ℒ : ℤ → Submodule R L) (k r : ℤ)
    (B : L →ₗ[R] L →ₗ[R] L) (φ : L →ₗ[R] L) : Prop where
  /-- Degree shift by `r`. -/
  map_mem : ∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → φ x ∈ ℒ (p + r)
  /-- Shifted-sign graded `1/2`-derivation identity on homogeneous elements. -/
  map_bracket : ∀ ⦃p q : ℤ⦄ ⦃x y : L⦄, x ∈ ℒ p → y ∈ ℒ q →
    (2 : ℕ) • φ (B x y) = B (φ x) y + (r * (p + k)).negOnePow • B x (φ y)

/-- Characterization of `IsGradedHalfDerivation` by degree shift and bracket identity. -/
theorem isGradedHalfDerivation_iff {ℒ : ℤ → Submodule R L} {k r : ℤ}
    {B : L →ₗ[R] L →ₗ[R] L} {φ : L →ₗ[R] L} :
    IsGradedHalfDerivation ℒ k r B φ ↔
      (∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → φ x ∈ ℒ (p + r)) ∧
      (∀ ⦃p q : ℤ⦄ ⦃x y : L⦄, x ∈ ℒ p → y ∈ ℒ q →
        (2 : ℕ) • φ (B x y) = B (φ x) y + (r * (p + k)).negOnePow • B x (φ y)) :=
  ⟨fun h ↦ ⟨h.map_mem, h.map_bracket⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A graded `1/2`-derivation `φ : L →ₗ[R] L` is **trivial** (scalar) if `φ = κ • LinearMap.id`
for some `κ : R`. -/
def IsGradedHalfDerivation.IsScalar (φ : L →ₗ[R] L) : Prop :=
  ∃ κ : R, φ = κ • LinearMap.id

/-- Definitional unfolding of `IsGradedHalfDerivation.IsScalar`. -/
theorem IsGradedHalfDerivation.isScalar_def (φ : L →ₗ[R] L) :
    IsGradedHalfDerivation.IsScalar φ = (∃ κ : R, φ = κ • LinearMap.id) := rfl

/-- Characterization of `IsGradedHalfDerivation.IsScalar`. -/
theorem IsGradedHalfDerivation.isScalar_iff {φ : L →ₗ[R] L} :
    IsGradedHalfDerivation.IsScalar φ ↔ ∃ κ : R, φ = κ • LinearMap.id := Iff.rfl

/-- Every scalar endomorphism `κ • LinearMap.id` is a degree-`0` graded `1/2`-derivation. -/
theorem isGradedHalfDerivation_smul_id (ℒ : ℤ → Submodule R L) (k : ℤ)
    (B : L →ₗ[R] L →ₗ[R] L) (κ : R) :
    IsGradedHalfDerivation ℒ k 0 B (κ • (LinearMap.id : L →ₗ[R] L)) where
  map_mem {_ _} hx := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, add_zero]
    exact Submodule.smul_mem _ κ hx
  map_bracket {_ _ _ _} _ _ := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, zero_mul, Int.negOnePow_zero,
      one_smul, two_nsmul]

end GradedHalfDerivation

section MulLeftHalfDerivation

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A] [SMulCommClass R A A]

/-- In any algebra satisfying `IsGradedTransposedLeibniz 𝒜 k B` with `[SetLike.GradedMul 𝒜]`,
left multiplication `LinearMap.mulLeft R z` by `z ∈ 𝒜 r` is a degree-`r` graded
`1/2`-derivation. -/
theorem IsGradedTransposedLeibniz.isGradedHalfDerivation_mulLeft {𝒜 : ℤ → Submodule R A}
    [SetLike.GradedMul 𝒜] {k r : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hB : IsGradedTransposedLeibniz 𝒜 k B) {z : A} (hz : z ∈ 𝒜 r) :
    IsGradedHalfDerivation 𝒜 k r B (LinearMap.mulLeft R z) where
  map_mem {p x} hx := by
    rw [LinearMap.mulLeft_apply, add_comm p r]
    exact SetLike.mul_mem_graded hz hx
  map_bracket {_ _ _ _} hx hy := hB.transposed_leibniz hx hy hz

end MulLeftHalfDerivation

/-! ### 2. Sign forcing, half-derivation rigidity, and the master parity identity -/

section GeneralIdentities

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- **Sign forcing by graded skew-symmetry**: under degree-`k` graded skew-symmetry of `B`, the
shifted-sign graded transposed Leibniz identity holds for `(x, y, z)` iff it holds for
`(y, x, z)`. -/
theorem gradedTransposedLeibniz_swap_iff {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
    {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    {p q r : ℤ} {x y z : A} (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    ((2 : ℕ) • (z * B x y) = B (z * x) y + (r * (p + k)).negOnePow • B x (z * y)) ↔
      ((2 : ℕ) • (z * B y x) = B (z * y) x + (r * (q + k)).negOnePow • B y (z * x)) := by
  have forward : ∀ ⦃p' q' : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p' → b ∈ 𝒜 q' →
      (2 : ℕ) • (z * B a b) = B (z * a) b + (r * (p' + k)).negOnePow • B a (z * b) →
      (2 : ℕ) • (z * B b a) = B (z * b) a + (r * (q' + k)).negOnePow • B b (z * a) := by
    intro p' q' a b ha hb h
    have h1 := congrArg (fun t ↦ -(((p' + k) * (q' + k)).negOnePow • t)) h
    rw [units_smul_nsmul_comm, ← mul_units_smul_right', ← neg_nsmul, ← mul_neg, ← hskew ha hb] at h1
    rw [h1, hskew ha (SetLike.mul_mem_graded hz hb), hskew (SetLike.mul_mem_graded hz ha) hb]
    simp only [smul_add, smul_neg, neg_add, smul_smul]
    rw [negOnePow_mul_negOnePow_of_even (c := (p' + k) * (r + q' + k)) ⟨0, by ring⟩,
      negOnePow_mul_negOnePow_of_even (c := (p' + k) * (q' + k)) ⟨r * (q' + k), by ring⟩,
      add_comm]
  exact ⟨forward hx hy, forward hy hx⟩

/-- **Unshifted-sign discrepancy**: under degree-`k` graded skew-symmetry, assuming the naive
unshifted identity `2 • (z * B x y) = B (z * x) y + (-1)^(r * p) • B x (z * y)`, the swapped
`(y, x, z)` defect is a multiple of `1 - (-1)^(k * r)`. -/
theorem unshifted_transposedLeibniz_swap_defect {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
    {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    {p q r : ℤ} {x y z : A} (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r)
    (hunsh : (2 : ℕ) • (z * B x y) = B (z * x) y + (r * p).negOnePow • B x (z * y)) :
    (2 : ℕ) • (z * B y x) - (B (z * y) x + (r * q).negOnePow • B y (z * x)) =
      ((1 : ℤ) - ((k * r).negOnePow : ℤ)) •
        (((p + k) * (r + q + k)).negOnePow • B x (z * y)) +
      ((1 : ℤ) - ((k * r).negOnePow : ℤ)) •
        (-(((p + k) * (q + k)).negOnePow • B (z * x) y)) := by
  have h1 := congrArg (fun t ↦ -(((p + k) * (q + k)).negOnePow • t)) hunsh
  rw [units_smul_nsmul_comm, ← mul_units_smul_right', ← neg_nsmul, ← mul_neg, ← hskew hx hy] at h1
  rw [h1, hskew hx (SetLike.mul_mem_graded hz hy), hskew (SetLike.mul_mem_graded hz hx) hy]
  have hs1 : ((p + k) * (q + k)).negOnePow * (r * p).negOnePow =
      (k * r).negOnePow * ((p + k) * (r + q + k)).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨-(k * r), by ring⟩
  have hs2 : (r * q).negOnePow * ((r + p + k) * (q + k)).negOnePow =
      (k * r).negOnePow * ((p + k) * (q + k)).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨r * q, by ring⟩
  simp only [smul_add, smul_neg, neg_add, smul_smul, hs1, hs2, sub_zsmul, one_zsmul, neg_neg]
  rw [← Units.smul_def, ← Units.smul_def, ← smul_smul, ← smul_smul]
  abel

/-- **Master parity identity** (characteristic-free): in any graded transposed Poisson algebra
`(A, 𝒜, B)` of degree `k` with Koszul graded-commutative multiplication, homogeneous
`x ∈ 𝒜 p`, `y ∈ 𝒜 q`, `z ∈ 𝒜 r` satisfy
`2 • (x * B y z) - 2 • ((-1)^(p * q) • (y * B x z))`
`+ 2 • ((-1)^(p * r + (q + k) * (r + k)) • (z * B x y))`
`= (1 - (-1)^k) • ((-1)^(p * q + (p + k) * (r + k) + q * r) • B (z * y) x)`. -/
theorem IsGradedTransposedPoisson.master_parity_identity {𝒜 : ℤ → Submodule R A}
    [SetLike.GradedMul 𝒜] [IsNonUnitalGradedCommutative 𝒜] {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    [hP : IsGradedTransposedPoisson 𝒜 k B] {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    (2 : ℕ) • (x * B y z) - (2 : ℕ) • ((p * q).negOnePow • (y * B x z)) +
        (2 : ℕ) • ((p * r + (q + k) * (r + k)).negOnePow • (z * B x y)) =
      ((1 : ℤ) - (k.negOnePow : ℤ)) •
        ((p * q + (p + k) * (r + k) + q * r).negOnePow • B (z * y) x) := by
  have step : ∀ ⦃a b c : ℤ⦄ ⦃u v w : A⦄, u ∈ 𝒜 a → v ∈ 𝒜 b → w ∈ 𝒜 c →
      B (u * v) w = (2 : ℕ) • (u * B v w) + ((b + k) * (c + k)).negOnePow • B (u * w) v := by
    intro a b c u v w hu hv hw
    have htl := hP.transposed_leibniz hv hw hu
    rw [hP.skew (SetLike.mul_mem_graded hu hw) hv] at htl
    have hsign := negOnePow_mul_negOnePow_of_even (a := a * (b + k))
      (b := (a + c + k) * (b + k)) (c := (b + k) * (c + k)) ⟨a * (b + k), by ring⟩
    have htl' : (2 : ℕ) • (u * B v w) =
        B (u * v) w - ((b + k) * (c + k)).negOnePow • B (u * w) v := by
      simpa only [smul_neg, smul_smul, hsign, ← sub_eq_add_neg] using htl
    exact eq_add_of_sub_eq htl'.symm
  have h1 := step hx hy hz
  have h2 := step hz hx hy
  have h3 := step hy hx hz
  rw [IsNonUnitalGradedCommutative.mul_comm_koszul hx hz, LinearMap.map_smul_of_tower,
    LinearMap.smul_apply, h2] at h1
  rw [IsNonUnitalGradedCommutative.mul_comm_koszul hy hz, LinearMap.map_smul_of_tower,
    LinearMap.smul_apply] at h3
  have h1' : B (x * y) z = (2 : ℕ) • (x * B y z) +
      (2 : ℕ) • ((p * r + (q + k) * (r + k)).negOnePow • (z * B x y)) +
      (k.negOnePow * (p * q + (p + k) * (r + k) + q * r).negOnePow) • B (z * y) x := by
    rw [h1]
    simp only [smul_add, smul_smul, units_smul_nsmul_comm]
    have ha : ((q + k) * (r + k)).negOnePow * (p * r).negOnePow =
        (p * r + (q + k) * (r + k)).negOnePow := by rw [← Int.negOnePow_add, add_comm]
    have hb : ((q + k) * (r + k)).negOnePow * ((p * r).negOnePow * ((p + k) * (q + k)).negOnePow) =
        k.negOnePow * (p * q + (p + k) * (r + k) + q * r).negOnePow := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Int.mul_ediv_cancel' (by
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by ring⟩)
      exact ⟨q * k + k * (k - 1) / 2, by linarith⟩
    rw [ha, hb]; abel
  have h3' : B (x * y) z = (2 : ℕ) • ((p * q).negOnePow • (y * B x z)) +
      (p * q + (p + k) * (r + k) + q * r).negOnePow • B (z * y) x := by
    rw [IsNonUnitalGradedCommutative.mul_comm_koszul hx hy, LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, h3]
    simp only [smul_add, smul_smul, units_smul_nsmul_comm]
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, add_assoc]
  have hdiff : ((2 : ℕ) • (x * B y z) +
        (2 : ℕ) • ((p * r + (q + k) * (r + k)).negOnePow • (z * B x y)) +
        (k.negOnePow * (p * q + (p + k) * (r + k) + q * r).negOnePow) • B (z * y) x) -
      ((2 : ℕ) • ((p * q).negOnePow • (y * B x z)) +
        (p * q + (p + k) * (r + k) + q * r).negOnePow • B (z * y) x) = 0 := by
    rw [← h1', ← h3', sub_self]
  rw [sub_zsmul, one_zsmul, ← Units.smul_def, smul_smul]
  apply sub_eq_zero.mp; rw [← hdiff]; abel

/-- **Master parity identity** (with `2` invertible in `R`). -/
theorem IsGradedTransposedPoisson.master_parity_identity_invOf [Invertible (2 : R)]
    {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [IsNonUnitalGradedCommutative 𝒜] {k : ℤ}
    {B : A →ₗ[R] A →ₗ[R] A} [IsGradedTransposedPoisson 𝒜 k B] {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    x * B y z - (p * q).negOnePow • (y * B x z) +
        (p * r + (q + k) * (r + k)).negOnePow • (z * B x y) =
      ⅟(2 : R) • (((1 : ℤ) - (k.negOnePow : ℤ)) •
        ((p * q + (p + k) * (r + k) + q * r).negOnePow • B (z * y) x)) :=
  invOf_two_smul_eq_iff.mpr <| by
    simpa only [nsmul_add, nsmul_sub] using
      IsGradedTransposedPoisson.master_parity_identity (k := k) (B := B) hx hy hz

/-- **Even-degree graded cyclic identity** (characteristic-free `2 • (...) = 0` form). -/
theorem IsGradedTransposedPoisson.two_nsmul_cyclic_even {𝒜 : ℤ → Submodule R A}
    [SetLike.GradedMul 𝒜] [IsNonUnitalGradedCommutative 𝒜] {k : ℤ} (hk : Even k)
    {B : A →ₗ[R] A →ₗ[R] A} [hP : IsGradedTransposedPoisson 𝒜 k B] {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    (2 : ℕ) • ((p * r).negOnePow • (x * B y z) + (q * p).negOnePow • (y * B z x) +
        (r * q).negOnePow • (z * B x y)) = 0 := by
  have hm := IsGradedTransposedPoisson.master_parity_identity (k := k) (B := B) hx hy hz
  rw [Int.negOnePow_even _ hk, Units.val_one, sub_self, zero_zsmul] at hm
  have hm' := congrArg ((p * r).negOnePow • ·) hm
  rw [smul_zero] at hm'
  rw [hP.skew hx hz]
  obtain ⟨m, rfl⟩ := hk
  have hs1 : (p * r).negOnePow * (p * q).negOnePow =
      (q * p).negOnePow * ((p + (m + m)) * (r + (m + m))).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨-(m * (p + r + 2 * m)), by ring⟩
  have hs2 := negOnePow_mul_negOnePow_of_even (a := p * r)
    (b := p * r + (q + (m + m)) * (r + (m + m))) (c := r * q) ⟨p * r + m * (q + r + 2 * m), by ring⟩
  rw [nsmul_add, nsmul_add, ← hm']
  simp only [smul_add, smul_sub, units_smul_nsmul_comm, mul_neg, mul_units_smul_right', smul_neg,
    smul_smul, hs1, hs2]
  abel

/-- **Even-degree graded cyclic identity** (with `2` invertible in `R`). -/
theorem IsGradedTransposedPoisson.cyclic_even [Invertible (2 : R)] {𝒜 : ℤ → Submodule R A}
    [SetLike.GradedMul 𝒜] [IsNonUnitalGradedCommutative 𝒜] {k : ℤ} (hk : Even k)
    {B : A →ₗ[R] A →ₗ[R] A} [IsGradedTransposedPoisson 𝒜 k B] {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    (p * r).negOnePow • (x * B y z) + (q * p).negOnePow • (y * B z x) +
        (r * q).negOnePow • (z * B x y) = 0 :=
  eq_zero_of_two_nsmul_eq_zero (R := R)
    (IsGradedTransposedPoisson.two_nsmul_cyclic_even hk (B := B) hx hy hz)

end GeneralIdentities

section HalfDerivationRigidity

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A] [SMulCommClass K A A]

private lemma mul_eq_zero_of_mem_of_ne_zero {𝒜 : ℤ → Submodule K A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] {k : ℤ} {B : A →ₗ[K] A →ₗ[K] A} [hP : IsGradedTransposedPoisson 𝒜 k B]
    (hdim : 1 < Module.rank K A)
    (hscal : ∀ r (φ : A →ₗ[K] A), IsGradedHalfDerivation 𝒜 k r B φ →
      IsGradedHalfDerivation.IsScalar φ)
    {r : ℤ} (hr : r ≠ 0) {z : A} (hz : z ∈ 𝒜 r) (x : A) : z * x = 0 := by
  obtain ⟨κ, hκ⟩ := hscal r (LinearMap.mulLeft K z)
    (hP.toIsGradedTransposedLeibniz.isGradedHalfDerivation_mulLeft hz)
  have hne : Nontrivial A := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact (lt_trans zero_lt_one hdim).ne' (rank_subsingleton' K A)
  obtain ⟨u, hu0⟩ := exists_ne (0 : A)
  have hex : ∃ s : ℤ, ∃ w ∈ 𝒜 s, w ≠ 0 := by
    classical
    by_contra hall
    push Not at hall
    apply hu0
    rw [← DirectSum.sum_support_decompose 𝒜 u]
    exact Finset.sum_eq_zero fun s _ ↦ hall s _ (DirectSum.decompose 𝒜 u s).property
  obtain ⟨s, w, hw, hw0⟩ := hex
  have hzw : z * w = κ • w := by
    simpa only [LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hκ w
  have hzw0 : z * w = 0 := by
    have hd1 : (DirectSum.decompose 𝒜 (z * w) s : A) = z * w :=
      DirectSum.decompose_of_mem_same 𝒜 (by rw [hzw]; exact Submodule.smul_mem _ κ hw)
    have hd2 : (DirectSum.decompose 𝒜 (z * w) s : A) = 0 :=
      DirectSum.decompose_of_mem_ne 𝒜 (SetLike.mul_mem_graded hz hw) (by omega)
    rw [← hd1, hd2]
  have hκ0 : κ = 0 := by rw [hzw0] at hzw; exact (smul_eq_zero.mp hzw.symm).resolve_right hw0
  simpa only [LinearMap.mulLeft_apply, hκ0, zero_smul, LinearMap.zero_apply] using
    LinearMap.congr_fun hκ x

/-- **Absence of nontrivial graded `1/2`-derivations forces zero multiplication**: over a field `K`,
if `(A, 𝒜, B)` is a graded transposed Poisson algebra of degree `k` with Koszul graded-commutative
multiplication and `1 < Module.rank K A`, and every homogeneous graded `1/2`-derivation of `B` is
scalar, then `x * y = 0` for all `x, y : A`. -/
theorem mul_eq_zero_of_isGradedHalfDerivation_isScalar
    {𝒜 : ℤ → Submodule K A} [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [IsNonUnitalGradedCommutative 𝒜] {k : ℤ} {B : A →ₗ[K] A →ₗ[K] A}
    [hP : IsGradedTransposedPoisson 𝒜 k B] (hdim : 1 < Module.rank K A)
    (hscal : ∀ r (φ : A →ₗ[K] A), IsGradedHalfDerivation 𝒜 k r B φ →
      IsGradedHalfDerivation.IsScalar φ)
    (x y : A) : x * y = 0 := by
  have hmul_zero_of_hom : ∀ (p : ℤ) (z : A), z ∈ 𝒜 p → ∀ w : A, z * w = 0 := by
    intro p z hz
    by_cases hp : p = 0
    · subst hp; intro w
      obtain ⟨κ, hκ⟩ := hscal 0 (LinearMap.mulLeft K z)
        (hP.toIsGradedTransposedLeibniz.isGradedHalfDerivation_mulLeft hz)
      have hκ_eq : ∀ u : A, z * u = κ • u := fun u ↦ by
        simpa only [LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.id_apply] using
          LinearMap.congr_fun hκ u
      by_cases hz0 : z = 0
      · simp [hz0]
      · obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_rank hdim hz0
        have hκ0 : κ = 0 := by
          classical
          by_cases h0 : v ∈ 𝒜 0
          · obtain ⟨μ, hμ⟩ := hscal 0 (LinearMap.mulLeft K v)
              (hP.toIsGradedTransposedLeibniz.isGradedHalfDerivation_mulLeft h0)
            have hμ_eq : v * z = μ • z := by
              simpa only [LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.id_apply] using
                LinearMap.congr_fun hμ z
            have hcomm : z * v = v * z := by
              simpa only [zero_mul, Int.negOnePow_zero, one_smul] using
                IsNonUnitalGradedCommutative.mul_comm_koszul hz h0
            have hrel : κ • v - μ • z = 0 := by rw [← hκ_eq v, hcomm, hμ_eq, sub_self]
            exact ((Fintype.linearIndependent_iff.mp hv) (![-μ, κ])
              (by simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using hrel)) 1
          · have hex : ∃ s : ℤ, s ≠ 0 ∧ (DirectSum.decompose 𝒜 v s : A) ≠ 0 := by
              by_contra hall; push Not at hall; apply h0
              rw [← DirectSum.sum_support_decompose 𝒜 v]
              refine Submodule.sum_mem _ fun s _ ↦ ?_
              by_cases hs : s = 0
              · subst hs; exact (DirectSum.decompose 𝒜 v 0).property
              · rw [hall s hs]; exact zero_mem _
            obtain ⟨s, hs0, hvs0⟩ := hex
            set u := (DirectSum.decompose 𝒜 v s : A)
            have hu : u ∈ 𝒜 s := (DirectSum.decompose 𝒜 v s).property
            have hzu : z * u = 0 := by
              rw [IsNonUnitalGradedCommutative.mul_comm_koszul hz hu,
                mul_eq_zero_of_mem_of_ne_zero (k := k) (B := B) hdim hscal hs0 hu z, smul_zero]
            rw [hκ_eq u] at hzu
            exact (smul_eq_zero.mp hzu).resolve_right hvs0
        rw [hκ_eq w, hκ0, zero_smul]
    · exact mul_eq_zero_of_mem_of_ne_zero (k := k) (B := B) hdim hscal hp hz
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => rw [add_mul, ha, hb, add_zero]
  | @homogeneous p a => exact hmul_zero_of_hom p a a.property y

/-- Finite-rank corollary of `mul_eq_zero_of_isGradedHalfDerivation_isScalar`:
`1 < Module.finrank K A` suffices to force zero multiplication. -/
theorem mul_eq_zero_of_isGradedHalfDerivation_isScalar_of_one_lt_finrank
    {𝒜 : ℤ → Submodule K A} [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [IsNonUnitalGradedCommutative 𝒜] {k : ℤ} {B : A →ₗ[K] A →ₗ[K] A}
    [IsGradedTransposedPoisson 𝒜 k B] (hfin : 1 < Module.finrank K A)
    (hscal : ∀ r (φ : A →ₗ[K] A), IsGradedHalfDerivation 𝒜 k r B φ →
      IsGradedHalfDerivation.IsScalar φ)
    (x y : A) : x * y = 0 :=
  mul_eq_zero_of_isGradedHalfDerivation_isScalar (k := k) (B := B)
    (Module.one_lt_rank_of_one_lt_finrank hfin) hscal x y

end HalfDerivationRigidity

/-! ### 3. Unital parity dichotomy, automatic Jacobi, and negative-odd rigidity -/

section UnitalReconstruction

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- If `B` shifts degrees by `k`, then `B 1` shifts homogeneous degrees by `k`. -/
theorem IsGradedTransposedLeibniz.unital_bracket_one_mem {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hdeg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → B x y ∈ 𝒜 (p + q + k))
    {q : ℤ} {y : A} (hy : y ∈ 𝒜 q) : B 1 y ∈ 𝒜 (q + k) := by
  simpa only [zero_add] using hdeg (SetLike.one_mem_graded 𝒜) hy

/-- **Unital reconstruction formula**: in a unital `ℤ`-graded algebra with `1 ∈ 𝒜 0`, any
`IsGradedTransposedLeibniz 𝒜 k B` satisfies
`B z y = 2 • (z * B 1 y) - (-1)^(k * p) • B 1 (z * y)` for `z ∈ 𝒜 p`, `y ∈ 𝒜 q`. -/
theorem IsGradedTransposedLeibniz.unital_reconstruction {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hB : IsGradedTransposedLeibniz 𝒜 k B) {p q : ℤ} {z y : A}
    (hz : z ∈ 𝒜 p) (hy : y ∈ 𝒜 q) :
    B z y = (2 : ℕ) • (z * B 1 y) - (k * p).negOnePow • B 1 (z * y) := by
  have htl := hB.transposed_leibniz (SetLike.one_mem_graded 𝒜) hy hz
  rw [mul_one, zero_add, mul_comm p k] at htl
  exact eq_sub_of_add_eq htl.symm

/-- **Unital parity-split identity** (characteristic-free): if `B` is graded skew-symmetric of
degree `k` and satisfies `IsGradedTransposedLeibniz 𝒜 k B` on a unital Koszul graded-commutative
algebra, then for `z ∈ 𝒜 p`, `y ∈ 𝒜 q`:
`2 • (z * B 1 y) + 2 • ((-1)^((p + k) * (q + k)) • (y * B 1 z))`
`= (1 + (-1)^k) • ((-1)^(k * p) • B 1 (z * y))`. -/
theorem IsGradedTransposedLeibniz.unital_parity_split [IsGradedCommutative 𝒜]
    {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    (hB : IsGradedTransposedLeibniz 𝒜 k B) {p q : ℤ} {z y : A}
    (hz : z ∈ 𝒜 p) (hy : y ∈ 𝒜 q) :
    (2 : ℕ) • (z * B 1 y) + (2 : ℕ) • (((p + k) * (q + k)).negOnePow • (y * B 1 z)) =
      ((1 : ℤ) + (k.negOnePow : ℤ)) • ((k * p).negOnePow • B 1 (z * y)) := by
  have hzy := hB.unital_reconstruction hz hy
  have hyz := hB.unital_reconstruction hy hz
  have hcomm : y * z = (p * q).negOnePow • (z * y) := by
    simpa only [mul_comm q p] using IsGradedCommutative.mul_comm_koszul hy hz
  rw [hcomm, LinearMap.map_smul_of_tower] at hyz
  have hsum : B z y + ((p + k) * (q + k)).negOnePow • B y z = 0 := by
    rw [hskew hz hy, smul_neg, Int.negOnePow_smul_negOnePow_smul, add_neg_cancel]
  rw [hzy, hyz, smul_sub, units_smul_nsmul_comm, smul_smul, smul_smul, mul_assoc] at hsum
  have hexp : ((p + k) * (q + k)).negOnePow * ((k * q).negOnePow * (p * q).negOnePow) =
      k.negOnePow * (k * p).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Int.mul_ediv_cancel' (by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩)
    exact ⟨p * q + k * q + k * (k - 1) / 2, by linarith⟩
  rw [hexp] at hsum
  rw [add_zsmul, one_zsmul, ← Units.smul_def, smul_smul]
  exact sub_eq_zero.mp (by rw [← hsum]; abel)

end UnitalReconstruction

/-! ### 4. Even-degree bijection and automatic Jacobi -/

section EvenBracketDef

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The **even-derivation Wronskian bracket** `[x, y]_D = x * D y - D x * y` associated to an
`R`-linear endomorphism `D : A →ₗ[R] A`. -/
def evenDerivationBracket (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ x * D y - D x * y)
    (fun _ _ _ ↦ by simp only [add_mul, map_add]; abel)
    (fun _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_sub])
    (fun _ _ _ ↦ by simp only [mul_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul, smul_sub])

/-- Definitional formula for `evenDerivationBracket`. -/
theorem evenDerivationBracket_def (D : A →ₗ[R] A) :
    evenDerivationBracket D =
      LinearMap.mk₂ R (fun x y ↦ x * D y - D x * y)
        (fun _ _ _ ↦ by simp only [add_mul, map_add]; abel)
        (fun _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_sub])
        (fun _ _ _ ↦ by simp only [mul_add, map_add]; abel)
        (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul, smul_sub]) := rfl

/-- Evaluation of `evenDerivationBracket D x y` as `x * D y - D x * y`. -/
@[simp, grind =]
theorem evenDerivationBracket_apply (D : A →ₗ[R] A) (x y : A) :
    evenDerivationBracket D x y = x * D y - D x * y := rfl

/-- On homogeneous `x ∈ 𝒜 p`, `y ∈ 𝒜 q` with `Even k` and `IsGradedDerivation 𝒜 k D`,
`x * D y - (-1)^((p + k) * (q + k)) • (y * D x) = evenDerivationBracket D x y`. -/
theorem evenDerivationBracket_of_even_mem {𝒜 : ℤ → Submodule R A} [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Even k) {D : A →ₗ[R] A} (hD : IsGradedDerivation 𝒜 k D) {p q : ℤ} {x y : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) :
    x * D y - ((p + k) * (q + k)).negOnePow • (y * D x) = evenDerivationBracket D x y := by
  have hcomm := IsGradedCommutative.mul_comm_koszul (hD.map_mem hx) hy
  obtain ⟨m, rfl⟩ := hk
  have hsign : ((p + (m + m)) * q).negOnePow = ((p + (m + m)) * (q + (m + m))).negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨-((p + (m + m)) * m), by ring⟩
  rw [evenDerivationBracket_apply, hcomm, hsign]

end EvenBracketDef

section EvenBijection

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- An even-degree graded derivation `D` satisfies the unsigned Leibniz rule
`D (x * y) = D x * y + x * D y` for all `x, y : A`. -/
theorem IsGradedDerivation.mul_of_even {k : ℤ} (hk : Even k) {D : A →ₗ[R] A}
    (hD : IsGradedDerivation 𝒜 k D) (x y : A) :
    D (x * y) = D x * y + x * D y := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul, add_mul]; abel
  | @homogeneous p x => rw [hD.leibniz x.property y, Int.negOnePow_even _
      (hk.mul_right p), one_smul]

/-- **Even-derivation bracket is graded transposed Poisson** (characteristic-free): for any even
`k` and `IsGradedDerivation 𝒜 k D` on a unital Koszul graded-commutative `ℤ`-graded algebra,
`evenDerivationBracket D` satisfies `IsGradedTransposedPoisson 𝒜 k`. -/
theorem isGradedTransposedPoisson_evenDerivationBracket [IsGradedCommutative 𝒜] {k : ℤ}
    (hk : Even k) {D : A →ₗ[R] A} (hD : IsGradedDerivation 𝒜 k D) :
    IsGradedTransposedPoisson 𝒜 k (evenDerivationBracket D) := by
  have hdeg_parity : ∀ a b : ℤ, ((a + k) * (b + k)).negOnePow = (a * b).negOnePow := fun a b ↦ by
    obtain ⟨m, rfl⟩ := hk; exact (Int.negOnePow_eq_iff _ _).mpr ⟨m * (a + b + 2 * m), by ring⟩
  have hdeg_left : ∀ a b : ℤ, ((a + k) * b).negOnePow = (a * b).negOnePow := fun a b ↦ by
    obtain ⟨m, rfl⟩ := hk; exact (Int.negOnePow_eq_iff _ _).mpr ⟨m * b, by ring⟩
  have hD_bracket : ∀ x y : A, D (evenDerivationBracket D x y) = x * D (D y) - D (D x) * y := by
    intro x y; rw [evenDerivationBracket_apply, map_sub, hD.mul_of_even hk, hD.mul_of_even hk]; abel
  refine isGradedTransposedPoisson_iff.mpr ⟨⟨?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro p q x y hx hy
    rw [evenDerivationBracket_apply]
    have h1 : x * D y ∈ 𝒜 (p + q + k) := by
      rw [add_assoc]; exact SetLike.mul_mem_graded hx (hD.map_mem hy)
    have h2 : D x * y ∈ 𝒜 (p + q + k) := by
      rw [show p + q + k = (p + k) + q by ring]; exact SetLike.mul_mem_graded (hD.map_mem hx) hy
    exact sub_mem h1 h2
  · intro p q x y hx hy
    have h1 : x * D y = (p * q).negOnePow • (D y * x) := by
      rw [IsGradedCommutative.mul_comm_koszul hx (hD.map_mem hy), mul_comm p (q + k), hdeg_left,
        mul_comm]
    have h2 : D x * y = (p * q).negOnePow • (y * D x) := by
      rw [IsGradedCommutative.mul_comm_koszul (hD.map_mem hx) hy, hdeg_left]
    rw [evenDerivationBracket_apply, evenDerivationBracket_apply, hdeg_parity, h1, h2, smul_sub,
      smul_smul, smul_smul, Int.units_mul_self, one_smul, one_smul, neg_sub]
  · intro p q r x y z hx hy hz
    have hDx : D x ∈ 𝒜 (p + k) := hD.map_mem hx
    have hDy : D y ∈ 𝒜 (q + k) := hD.map_mem hy
    have hyx : y * x = (p * q).negOnePow • (x * y) := by
      rw [IsGradedCommutative.mul_comm_koszul hy hx, mul_comm q p]
    have hDyx : D y * x = (p * q).negOnePow • (x * D y) := by
      rw [IsGradedCommutative.mul_comm_koszul hDy hx, hdeg_left, mul_comm q p]
    have hDyDx : D y * D x = (p * q).negOnePow • (D x * D y) := by
      rw [IsGradedCommutative.mul_comm_koszul hDy hDx, hdeg_parity, mul_comm q p]
    have hyD2x : y * D (D x) = (p * q).negOnePow • (D (D x) * y) := by
      rw [IsGradedCommutative.mul_comm_koszul hy (hD.map_mem hDx), mul_comm q (p + k + k),
        hdeg_left, hdeg_left, mul_comm]
    rw [evenDerivationBracket_apply D x (evenDerivationBracket D y z),
      evenDerivationBracket_apply D (evenDerivationBracket D x y) z,
      evenDerivationBracket_apply D y (evenDerivationBracket D x z),
      hD_bracket y z, hD_bracket x y, hD_bracket x z,
      evenDerivationBracket_apply D y z, evenDerivationBracket_apply D x y,
      evenDerivationBracket_apply D x z, hdeg_parity]
    simp only [mul_sub, sub_mul, mul_assoc]
    have s1 : y * (x * D (D z)) = (p * q).negOnePow • (x * (y * D (D z))) := by
      rw [← mul_assoc, hyx, units_smul_mul_left', mul_assoc]
    have s2 : y * (D (D x) * z) = (p * q).negOnePow • (D (D x) * (y * z)) := by
      rw [← mul_assoc, hyD2x, units_smul_mul_left', mul_assoc]
    have s3 : D y * (x * D z) = (p * q).negOnePow • (x * (D y * D z)) := by
      rw [← mul_assoc, hDyx, units_smul_mul_left', mul_assoc]
    have s4 : D y * (D x * z) = (p * q).negOnePow • (D x * (D y * z)) := by
      rw [← mul_assoc, hDyDx, units_smul_mul_left', mul_assoc]
    rw [s1, s2, s3, s4]
    simp only [smul_sub, Int.negOnePow_smul_negOnePow_smul]
    abel
  · intro p q r x y z hx hy hz
    have hxz : x * z = (r * p).negOnePow • (z * x) := by
      rw [IsGradedCommutative.mul_comm_koszul hx hz, mul_comm p r]
    have hxDz : x * D z = (r * p).negOnePow • (D z * x) := by
      rw [IsGradedCommutative.mul_comm_koszul hx (hD.map_mem hz), mul_comm p (r + k), hdeg_left,
        mul_comm]
    have hDxz : D x * z = (r * p).negOnePow • (z * D x) := by
      rw [IsGradedCommutative.mul_comm_koszul (hD.map_mem hx) hz, hdeg_left, mul_comm p r]
    have hsign : (r * (p + k)).negOnePow = (r * p).negOnePow := by
      rw [mul_comm r (p + k), hdeg_left, mul_comm]
    rw [hsign, evenDerivationBracket_apply, evenDerivationBracket_apply,
      evenDerivationBracket_apply, hD.mul_of_even hk z x, hD.mul_of_even hk z y]
    simp only [mul_add, add_mul, mul_sub, mul_assoc, smul_add, smul_sub]
    have t1 : x * (D z * y) = (r * p).negOnePow • (D z * (x * y)) := by
      rw [← mul_assoc, hxDz, units_smul_mul_left', mul_assoc]
    have t2 : x * (z * D y) = (r * p).negOnePow • (z * (x * D y)) := by
      rw [← mul_assoc, hxz, units_smul_mul_left', mul_assoc]
    have t3 : D x * (z * y) = (r * p).negOnePow • (z * (D x * y)) := by
      rw [← mul_assoc, hDxz, units_smul_mul_left', mul_assoc]
    rw [t1, t2, t3]
    simp only [Int.negOnePow_smul_negOnePow_smul, two_nsmul]
    abel

/-- Under `[Invertible (2 : R)]` and `Even k`, any degree-`k` graded skew-symmetric bilinear map `B`
satisfying `IsGradedTransposedLeibniz 𝒜 k B` has `B 1` as a graded derivation of degree `k`. -/
theorem isGradedDerivation_bracket_one_of_even [Invertible (2 : R)] [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Even k) {B : A →ₗ[R] A →ₗ[R] A}
    (hdeg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → B x y ∈ 𝒜 (p + q + k))
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    (hB : IsGradedTransposedLeibniz 𝒜 k B) :
    IsGradedDerivation 𝒜 k (B 1) where
  map_mem {_ _} ha := IsGradedTransposedLeibniz.unital_bracket_one_mem hdeg ha
  leibniz {p a} ha b := by
    rw [Int.negOnePow_even _ (hk.mul_right p), one_smul]
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add, mul_add]; abel
    | @homogeneous q b =>
      have hps := hB.unital_parity_split hskew ha b.property
      rw [Int.negOnePow_even _ hk, Int.negOnePow_even _ (hk.mul_right p), Units.val_one, one_smul,
        show (1 : ℤ) + 1 = (2 : ℕ) by rfl, natCast_zsmul] at hps
      have hba : ((p + k) * (q + k)).negOnePow • (b.val * B 1 a) = B 1 a * b.val := by
        rw [IsGradedCommutative.mul_comm_koszul
          (IsGradedTransposedLeibniz.unital_bracket_one_mem hdeg ha) b.property]
        congr 1; obtain ⟨m, rfl⟩ := hk
        exact (Int.negOnePow_eq_iff _ _).mpr ⟨(p + (m + m)) * m, by ring⟩
      rw [hba, ← nsmul_add, add_comm] at hps
      exact (eq_of_two_nsmul_eq (R := R) hps).symm

/-- Under `[Invertible (2 : R)]` and `Even k`, any degree-`k` graded skew-symmetric bilinear map `B`
satisfying `IsGradedTransposedLeibniz 𝒜 k B` equals `evenDerivationBracket (B 1)`. -/
theorem eq_evenDerivationBracket_of_even [Invertible (2 : R)] [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Even k) {B : A →ₗ[R] A →ₗ[R] A}
    (hdeg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → B x y ∈ 𝒜 (p + q + k))
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    (hB : IsGradedTransposedLeibniz 𝒜 k B) :
    B = evenDerivationBracket (B 1) := by
  have hD := isGradedDerivation_bracket_one_of_even hk hdeg hskew hB
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun p z hz ↦ ?_
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun q y hy ↦ ?_
  rw [InternalGrading.ofDecomposition_piece] at hz hy
  rw [hB.unital_reconstruction hz hy, Int.negOnePow_even _ (hk.mul_right p), one_smul,
    hD.mul_of_even hk z y, evenDerivationBracket_apply, two_nsmul]
  abel

/-- **Automatic graded Jacobi in even degree**: under `[Invertible (2 : R)]` and `Even k`, any
degree-`k` graded skew-symmetric map satisfying `IsGradedTransposedLeibniz 𝒜 k B` automatically
satisfies `IsGradedTransposedPoisson 𝒜 k B`. -/
theorem isGradedTransposedPoisson_of_skew_of_even [Invertible (2 : R)] [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Even k) {B : A →ₗ[R] A →ₗ[R] A}
    (hdeg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → B x y ∈ 𝒜 (p + q + k))
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    (hB : IsGradedTransposedLeibniz 𝒜 k B) :
    IsGradedTransposedPoisson 𝒜 k B := by
  rw [eq_evenDerivationBracket_of_even hk hdeg hskew hB]
  exact isGradedTransposedPoisson_evenDerivationBracket hk
    (isGradedDerivation_bracket_one_of_even hk hdeg hskew hB)

end EvenBijection

/-! ### 5. Odd-degree bijection, automatic Jacobi, and negative-odd rigidity -/

section OddBijection

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The **odd-element bracket**
`[x, y]_θ = (x * (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 y) * θ`, evaluating on
homogeneous `y ∈ 𝒜 q` as `(-1)^q • ((x * y) * θ)`. -/
noncomputable def oddElementBracket (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] (θ : A) :
    A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ (x * (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 y) * θ)
    (fun _ _ _ ↦ by simp only [add_mul])
    (fun _ _ _ ↦ by simp only [smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_mul_assoc])

/-- Definitional formula for `oddElementBracket`. -/
theorem oddElementBracket_def (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] (θ : A) :
    oddElementBracket 𝒜 θ =
      LinearMap.mk₂ R (fun x y ↦ (x * (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 y) * θ)
        (fun _ _ _ ↦ by simp only [add_mul])
        (fun _ _ _ ↦ by simp only [smul_mul_assoc])
        (fun _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
        (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_mul_assoc]) := rfl

/-- Pointwise evaluation of `oddElementBracket 𝒜 θ x y`. -/
@[simp, grind =]
theorem oddElementBracket_apply (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (θ x y : A) :
    oddElementBracket 𝒜 θ x y =
      (x * (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 y) * θ := rfl

/-- On homogeneous `y ∈ 𝒜 q`, `oddElementBracket 𝒜 θ x y = q.negOnePow • ((x * y) * θ)`. -/
theorem oddElementBracket_of_mem {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    (θ : A) (x : A) {q : ℤ} {y : A} (hy : y ∈ 𝒜 q) :
    oddElementBracket 𝒜 θ x y = q.negOnePow • ((x * y) * θ) := by
  have hmem : y ∈ (InternalGrading.ofDecomposition 𝒜).piece q := by
    rw [InternalGrading.ofDecomposition_piece]; exact hy
  rw [oddElementBracket_apply, InternalGrading.koszulTwist_one_eq_negOnePow_smul _ hmem,
    mul_units_smul_right', units_smul_mul_left']

/-- Evaluating `oddElementBracket 𝒜 θ` at `(1, 1)` recovers `θ`. -/
@[grind =]
theorem oddElementBracket_one_one (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedOne 𝒜] (θ : A) :
    oddElementBracket 𝒜 θ 1 1 = θ := by
  rw [oddElementBracket_apply, InternalGrading.koszulTwist_ofDecomposition_one, one_mul, one_mul]

variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- When `2` is invertible in `R`, `Odd k`, and `θ ∈ 𝒜 k`, every iterated bracket
`oddElementBracket 𝒜 θ (oddElementBracket 𝒜 θ x y) z` vanishes identically. -/
theorem oddElementBracket_oddElementBracket [Invertible (2 : R)] [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Odd k) {θ : A} (hθ : θ ∈ 𝒜 k) (x y z : A) :
    oddElementBracket 𝒜 θ (oddElementBracket 𝒜 θ x y) z = 0 := by
  have hθ2 : θ * θ = 0 := by
    simpa only [sq] using sq_eq_zero_of_odd_of_invertible_two (R := R) hk hθ
  induction z using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv, add_zero]
  | @homogeneous r z =>
    rw [oddElementBracket_of_mem θ _ z.property, oddElementBracket_apply,
      mul_assoc (x * (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 y) θ z.val,
      IsGradedCommutative.mul_comm_koszul hθ z.property, mul_units_smul_right',
      units_smul_mul_left',
      mul_assoc (x * (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 y) (z.val * θ) θ,
      mul_assoc z.val θ θ, hθ2, mul_zero, mul_zero, smul_zero, smul_zero]

/-- **Odd-element bracket is graded transposed Poisson**: under `[Invertible (2 : R)]`, `Odd k`,
and `θ ∈ 𝒜 k`, `oddElementBracket 𝒜 θ` satisfies `IsGradedTransposedPoisson 𝒜 k`. -/
theorem isGradedTransposedPoisson_oddElementBracket [Invertible (2 : R)] [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Odd k) {θ : A} (hθ : θ ∈ 𝒜 k) :
    IsGradedTransposedPoisson 𝒜 k (oddElementBracket 𝒜 θ) := by
  refine isGradedTransposedPoisson_iff.mpr ⟨⟨?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro p q x y hx hy
    rw [oddElementBracket_of_mem θ x hy, Units.smul_def]
    exact zsmul_mem (SetLike.mul_mem_graded (SetLike.mul_mem_graded hx hy) hθ) _
  · intro p q x y hx hy
    rw [oddElementBracket_of_mem θ y hx, oddElementBracket_of_mem θ x hy,
      IsGradedCommutative.mul_comm_koszul hy hx, units_smul_mul_left', smul_smul, smul_smul]
    obtain ⟨m, rfl⟩ := hk
    have hsign := Int.negOnePow_eq_neg_of_odd_sub (a := p + q * p)
      (b := (p + (2 * m + 1)) * (q + (2 * m + 1)) + q)
      ⟨-(p * m + q * m + q + 2 * m * m + 2 * m + 1), by ring⟩
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, hsign, Units.neg_smul]
  · intro p q r x y z hx hy hz
    have hzero : ∀ a b c : A,
        oddElementBracket 𝒜 θ a (oddElementBracket 𝒜 θ b c) = 0 := by
      intro a b c
      induction c using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
      | @homogeneous s c =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, hu, hv, add_zero]
        | @homogeneous t b =>
          have hbc : oddElementBracket 𝒜 θ b c ∈ 𝒜 (t + s + k) := by
            rw [oddElementBracket_of_mem θ b c.property, Units.smul_def]
            exact zsmul_mem (SetLike.mul_mem_graded
                (SetLike.mul_mem_graded b.property c.property) hθ) _
          have hθ2 : θ * θ = 0 := by
            simpa only [sq] using sq_eq_zero_of_odd_of_invertible_two (R := R) hk hθ
          rw [oddElementBracket_of_mem θ a hbc, oddElementBracket_of_mem θ b c.property,
            mul_units_smul_right', units_smul_mul_left', mul_assoc, mul_assoc, hθ2, mul_zero,
            mul_zero, smul_zero, smul_zero]
    rw [hzero x y z, oddElementBracket_oddElementBracket hk hθ x y z, hzero y x z, smul_zero,
      add_zero]
  · intro p q r x y z hx hy hz
    rw [oddElementBracket_of_mem θ x hy, oddElementBracket_of_mem θ (z * x) hy,
      oddElementBracket_of_mem θ x (SetLike.mul_mem_graded hz hy), mul_units_smul_right',
      ← mul_assoc z (x * y) θ, ← mul_assoc z x y, smul_smul, ← mul_assoc x z y,
      IsGradedCommutative.mul_comm_koszul hx hz, units_smul_mul_left', units_smul_mul_left',
      smul_smul]
    obtain ⟨m, rfl⟩ := hk
    have hsign : (r * (p + (2 * m + 1))).negOnePow * (r + q).negOnePow * (p * r).negOnePow =
        q.negOnePow := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨r * p + r * m + r, by ring⟩
    rw [hsign, two_nsmul]

/-- Under `[Invertible (2 : R)]` and `Odd k`, any degree-`k` graded skew-symmetric bilinear map `B`
satisfying `IsGradedTransposedLeibniz 𝒜 k B` equals `oddElementBracket 𝒜 (B 1 1)`. -/
theorem eq_oddElementBracket_of_odd [Invertible (2 : R)] [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Odd k) {B : A →ₗ[R] A →ₗ[R] A}
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    (hB : IsGradedTransposedLeibniz 𝒜 k B) :
    B = oddElementBracket 𝒜 (B 1 1) := by
  have hD_hom : ∀ {q : ℤ} {y : A}, y ∈ 𝒜 q → B 1 y = q.negOnePow • (y * B 1 1) := by
    intro q y hy
    have hps := hB.unital_parity_split hskew (SetLike.one_mem_graded 𝒜) hy
    rw [Int.negOnePow_odd _ hk, Units.val_neg, Units.val_one, add_neg_cancel, zero_zsmul, one_mul,
      zero_add, ← nsmul_add] at hps
    have h0 := eq_zero_of_two_nsmul_eq_zero (R := R) hps
    have hsign : (k * (q + k)).negOnePow = -q.negOnePow := by
      obtain ⟨m, rfl⟩ := hk
      exact Int.negOnePow_eq_neg_of_odd_sub ⟨m * q + 2 * m * m + 2 * m, by ring⟩
    rw [hsign, Units.neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
    exact h0
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun p z hz ↦ ?_
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun q y hy ↦ ?_
  rw [InternalGrading.ofDecomposition_piece] at hz hy
  rw [hB.unital_reconstruction hz hy, hD_hom hy, hD_hom (SetLike.mul_mem_graded hz hy),
    oddElementBracket_of_mem (B 1 1) z hy, mul_units_smul_right', ← mul_assoc z y (B 1 1),
    smul_smul]
  have hsign : (k * p).negOnePow * (p + q).negOnePow = q.negOnePow := by
    obtain ⟨m, rfl⟩ := hk; exact negOnePow_mul_negOnePow_of_even ⟨m * p + p, by ring⟩
  rw [hsign, two_nsmul, add_sub_cancel_right]

/-- **Automatic graded Jacobi in odd degree**: under `[Invertible (2 : R)]` and `Odd k`, any
degree-`k` graded skew-symmetric map satisfying `IsGradedTransposedLeibniz 𝒜 k B` automatically
satisfies `IsGradedTransposedPoisson 𝒜 k B`. -/
theorem isGradedTransposedPoisson_of_skew_of_odd [Invertible (2 : R)] [IsGradedCommutative 𝒜]
    {k : ℤ} (hk : Odd k) {B : A →ₗ[R] A →ₗ[R] A}
    (hdeg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → B x y ∈ 𝒜 (p + q + k))
    (hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      B b a = -(((p + k) * (q + k)).negOnePow • B a b))
    (hB : IsGradedTransposedLeibniz 𝒜 k B) :
    IsGradedTransposedPoisson 𝒜 k B := by
  have hθ : B 1 1 ∈ 𝒜 k := by
    simpa only [zero_add] using hdeg (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded 𝒜)
  rw [eq_oddElementBracket_of_odd hk hskew hB]
  exact isGradedTransposedPoisson_oddElementBracket hk hθ

end OddBijection

/-! ### 6. Submodule of graded transposed Poisson brackets, linear equivalences, and rigidity -/

section SubmoduleAndEquivs

variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] [IsGradedCommutative 𝒜]

/-- Graded transposed Poisson brackets of a fixed degree `k` on a unital Koszul graded-commutative
algebra with `2` invertible in `R` are closed under addition. -/
theorem IsGradedTransposedPoisson.add {k : ℤ} {B₁ B₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsGradedTransposedPoisson 𝒜 k B₁) (h₂ : IsGradedTransposedPoisson 𝒜 k B₂) :
    IsGradedTransposedPoisson 𝒜 k (B₁ + B₂) := by
  have hdeg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → (B₁ + B₂) x y ∈ 𝒜 (p + q + k) :=
    fun _ _ _ _ hx hy ↦ add_mem (h₁.bracket_mem hx hy) (h₂.bracket_mem hx hy)
  have hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      (B₁ + B₂) b a = -(((p + k) * (q + k)).negOnePow • (B₁ + B₂) a b) := fun _ _ _ _ ha hb ↦ by
    simp only [LinearMap.add_apply, h₁.skew ha hb, h₂.skew ha hb, smul_add, neg_add]
  have htl : IsGradedTransposedLeibniz 𝒜 k (B₁ + B₂) := ⟨fun _ _ _ _ _ _ hx hy hz ↦ by
    simp only [LinearMap.add_apply, mul_add, h₁.transposed_leibniz hx hy hz,
      h₂.transposed_leibniz hx hy hz, smul_add]; abel⟩
  rcases Int.even_or_odd k with hk | hk
  · exact isGradedTransposedPoisson_of_skew_of_even hk hdeg hskew htl
  · exact isGradedTransposedPoisson_of_skew_of_odd hk hdeg hskew htl

/-- Graded transposed Poisson brackets of a fixed degree `k` on a unital Koszul graded-commutative
algebra with `2` invertible in `R` are closed under `R`-scalar multiplication. -/
theorem IsGradedTransposedPoisson.smul {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hB : IsGradedTransposedPoisson 𝒜 k B) (r : R) :
    IsGradedTransposedPoisson 𝒜 k (r • B) := by
  have hdeg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → (r • B) x y ∈ 𝒜 (p + q + k) :=
    fun _ _ _ _ hx hy ↦ Submodule.smul_mem _ r (hB.bracket_mem hx hy)
  have hskew : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
      (r • B) b a = -(((p + k) * (q + k)).negOnePow • (r • B) a b) := fun _ _ _ _ ha hb ↦ by
    simp only [LinearMap.smul_apply, hB.skew ha hb, smul_neg]; rw [smul_comm]
  have htl : IsGradedTransposedLeibniz 𝒜 k (r • B) := ⟨fun _ _ _ _ _ _ hx hy hz ↦ by
    simp only [LinearMap.smul_apply, mul_smul_comm]
    rw [smul_comm (2 : ℕ) r, hB.transposed_leibniz hx hy hz, smul_add, smul_comm r]⟩
  rcases Int.even_or_odd k with hk | hk
  · exact isGradedTransposedPoisson_of_skew_of_even hk hdeg hskew htl
  · exact isGradedTransposedPoisson_of_skew_of_odd hk hdeg hskew htl

variable (𝒜) in
/-- The `R`-submodule of all graded transposed Poisson brackets of degree `k` on a unital Koszul
graded-commutative `ℤ`-graded `R`-algebra `(A, 𝒜)` with `2` invertible in `R`. -/
def gradedTransposedPoissonSubmodule (k : ℤ) : Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {B | IsGradedTransposedPoisson 𝒜 k B}
  zero_mem' := isGradedTransposedPoisson_zero 𝒜 k
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hB := hB.smul r

variable (𝒜) in
/-- Definitional carrier equality for `gradedTransposedPoissonSubmodule`. -/
theorem gradedTransposedPoissonSubmodule_def (k : ℤ) :
    (gradedTransposedPoissonSubmodule 𝒜 k : Set (A →ₗ[R] A →ₗ[R] A)) =
      {B | IsGradedTransposedPoisson 𝒜 k B} := rfl

/-- Membership in `gradedTransposedPoissonSubmodule 𝒜 k` is equivalent to
`IsGradedTransposedPoisson 𝒜 k`. -/
@[simp, grind =]
theorem mem_gradedTransposedPoissonSubmodule {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A} :
    B ∈ gradedTransposedPoissonSubmodule 𝒜 k ↔ IsGradedTransposedPoisson 𝒜 k B := Iff.rfl

variable (𝒜) in
/-- **Even-degree linear isomorphism**: for `Even k` and `[Invertible (2 : R)]`,
`D ↦ evenDerivationBracket D` with inverse `B ↦ B 1` is an `R`-linear equivalence between
`gradedDerivationSubmodule 𝒜 k` and `gradedTransposedPoissonSubmodule 𝒜 k`. -/
def gradedEvenTransposedEquiv {k : ℤ} (hk : Even k) :
    gradedDerivationSubmodule 𝒜 k ≃ₗ[R] gradedTransposedPoissonSubmodule 𝒜 k where
  toFun D := ⟨evenDerivationBracket D.val, isGradedTransposedPoisson_evenDerivationBracket hk
      D.property⟩
  map_add' D₁ D₂ := by
    apply Subtype.ext; ext x y
    simp only [Submodule.coe_add, LinearMap.add_apply, evenDerivationBracket_apply, mul_add,
      add_mul]
    abel
  map_smul' r D := by
    apply Subtype.ext; ext x y
    simp only [SetLike.val_smul, LinearMap.smul_apply, evenDerivationBracket_apply, mul_smul_comm,
      smul_mul_assoc, smul_sub, RingHom.id_apply]
  invFun B := ⟨B.val 1, isGradedDerivation_bracket_one_of_even hk B.property.bracket_mem
      B.property.skew
    B.property.toIsGradedTransposedLeibniz⟩
  left_inv D := by
    apply Subtype.ext; ext y
    simp only [evenDerivationBracket_apply, one_mul, D.property.map_one, zero_mul, sub_zero]
  right_inv B := Subtype.ext
      (eq_evenDerivationBracket_of_even hk B.property.bracket_mem B.property.skew
    B.property.toIsGradedTransposedLeibniz).symm

/-- Coercion of `gradedEvenTransposedEquiv 𝒜 hk D` equals `evenDerivationBracket D`. -/
@[simp, grind =]
theorem coe_gradedEvenTransposedEquiv_apply {k : ℤ} (hk : Even k)
    (D : gradedDerivationSubmodule 𝒜 k) :
    ((gradedEvenTransposedEquiv 𝒜 hk D : gradedTransposedPoissonSubmodule 𝒜 k) :
      A →ₗ[R] A →ₗ[R] A) = evenDerivationBracket (D : A →ₗ[R] A) := rfl

/-- Coercion of `(gradedEvenTransposedEquiv 𝒜 hk).symm B` equals `B 1`. -/
@[simp, grind =]
theorem coe_gradedEvenTransposedEquiv_symm_apply {k : ℤ} (hk : Even k)
    (B : gradedTransposedPoissonSubmodule 𝒜 k) :
    (((gradedEvenTransposedEquiv 𝒜 hk).symm B : gradedDerivationSubmodule 𝒜 k) :
      A →ₗ[R] A) = (B : A →ₗ[R] A →ₗ[R] A) 1 := rfl

variable (𝒜) in
/-- **Odd-degree linear isomorphism**: for `Odd k` and `[Invertible (2 : R)]`,
`θ ↦ oddElementBracket 𝒜 θ` with inverse `B ↦ B 1 1` is an `R`-linear equivalence between
`𝒜 k` and `gradedTransposedPoissonSubmodule 𝒜 k`. -/
noncomputable def gradedOddTransposedEquiv {k : ℤ} (hk : Odd k) :
    𝒜 k ≃ₗ[R] gradedTransposedPoissonSubmodule 𝒜 k where
  toFun θ := ⟨oddElementBracket 𝒜 θ.val, isGradedTransposedPoisson_oddElementBracket hk θ.property⟩
  map_add' θ₁ θ₂ := by
    apply Subtype.ext; ext x y
    simp only [Submodule.coe_add, LinearMap.add_apply, oddElementBracket_apply, mul_add]
  map_smul' r θ := by
    apply Subtype.ext; ext x y
    simp only [SetLike.val_smul, LinearMap.smul_apply, oddElementBracket_apply, mul_smul_comm,
      RingHom.id_apply]
  invFun B := ⟨B.val 1 1, by
    simpa only [zero_add] using
      B.property.bracket_mem (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded 𝒜)⟩
  left_inv θ := Subtype.ext (oddElementBracket_one_one 𝒜 θ.val)
  right_inv B := Subtype.ext (eq_oddElementBracket_of_odd hk B.property.skew
    B.property.toIsGradedTransposedLeibniz).symm

/-- Coercion of `gradedOddTransposedEquiv 𝒜 hk θ` equals `oddElementBracket 𝒜 θ`. -/
@[simp, grind =]
theorem coe_gradedOddTransposedEquiv_apply {k : ℤ} (hk : Odd k) (θ : 𝒜 k) :
    ((gradedOddTransposedEquiv 𝒜 hk θ : gradedTransposedPoissonSubmodule 𝒜 k) :
      A →ₗ[R] A →ₗ[R] A) = oddElementBracket 𝒜 (θ : A) := rfl

/-- Coercion of `(gradedOddTransposedEquiv 𝒜 hk).symm B` equals `B 1 1`. -/
@[simp, grind =]
theorem coe_gradedOddTransposedEquiv_symm_apply {k : ℤ} (hk : Odd k)
    (B : gradedTransposedPoissonSubmodule 𝒜 k) :
    (((gradedOddTransposedEquiv 𝒜 hk).symm B : 𝒜 k) : A) = (B : A →ₗ[R] A →ₗ[R] A) 1 1 := rfl

variable (𝒜) in
/-- **Odd-degree rigidity**: when `2` is invertible in `R`, `Odd k`, and `𝒜 k = ⊥`, the only
graded transposed Poisson bracket of degree `k` on `(A, 𝒜)` is `0`. -/
theorem isGradedTransposedPoisson_iff_eq_zero_of_odd_of_eq_bot {k : ℤ} (hk : Odd k)
    (hbot : 𝒜 k = ⊥) (B : A →ₗ[R] A →ₗ[R] A) :
    IsGradedTransposedPoisson 𝒜 k B ↔ B = 0 := by
  refine ⟨fun hB ↦ ?_, fun h ↦ h ▸ isGradedTransposedPoisson_zero 𝒜 k⟩
  have h11 : B 1 1 = 0 := by
    have hmem : B 1 1 ∈ 𝒜 k := by
      simpa only [zero_add] using
        hB.bracket_mem (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded 𝒜)
    rwa [hbot, Submodule.mem_bot] at hmem
  rw [eq_oddElementBracket_of_odd hk hB.skew hB.toIsGradedTransposedLeibniz, h11]
  ext x y; simp [oddElementBracket_apply]

variable (𝒜) in
/-- **Negative-odd rigidity**: on a nonnegatively graded unital Koszul graded-commutative algebra
(`∀ p < 0, 𝒜 p = ⊥`) with `2` invertible in `R`, every odd negative degree `k < 0` admits only the
zero graded transposed Poisson bracket. -/
theorem isGradedTransposedPoisson_iff_eq_zero_of_odd_of_neg
    (hnonneg : ∀ p : ℤ, p < 0 → 𝒜 p = ⊥) {k : ℤ} (hk : Odd k) (hneg : k < 0)
    (B : A →ₗ[R] A →ₗ[R] A) :
    IsGradedTransposedPoisson 𝒜 k B ↔ B = 0 :=
  isGradedTransposedPoisson_iff_eq_zero_of_odd_of_eq_bot 𝒜 hk (hnonneg k hneg) B

end SubmoduleAndEquivs

/-! ### 7. Nontrivial positive and negative separation witnesses on `ExteriorAlgebra R R` -/

section Witnesses

/-- Koszul graded commutativity of `ExteriorAlgebra R M` for
`TauCeti.ExteriorAlgebra.integerGrading`. -/
instance instIsGradedCommutativeExteriorIntegerGrading (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : IsGradedCommutative (TauCeti.ExteriorAlgebra.integerGrading R M) where
  mul_comm_koszul p q a b ha hb := by
    rcases lt_or_ge p 0 with hp | hp
    · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at ha; simp [ha]
    rcases lt_or_ge q 0 with hq | hq
    · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hq, Submodule.mem_bot] at hb; simp [hb]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at ha hb
    rw [TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem ha hb, mul_comm n m]
    have hpow : (-1 : R) ^ (m * n) = (((((m : ℤ) * (n : ℤ)).negOnePow : ℤ)) : R) := by
      rw [← Nat.cast_mul, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one]
      push_cast; rfl
    rw [hpow, Int.cast_smul_eq_zsmul, ← Units.smul_def]

/-- **Positive separation witness (`k = 1`)**: over any nontrivial commutative ring `R` with `2`
invertible, `ExteriorAlgebra R R` with `TauCeti.ExteriorAlgebra.integerGrading R R` admits a
nonzero degree-`1` graded transposed Poisson bracket. -/
theorem exists_nontrivial_isGradedTransposedPoisson_odd_one (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    ∃ B : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R,
      IsGradedTransposedPoisson (TauCeti.ExteriorAlgebra.integerGrading R R) 1 B ∧ B ≠ 0 := by
  let θ : ExteriorAlgebra R R := _root_.ExteriorAlgebra.ι R (1 : R)
  have hθ : θ ∈ TauCeti.ExteriorAlgebra.integerGrading R R 1 :=
    TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (1 : R)
  refine ⟨oddElementBracket (TauCeti.ExteriorAlgebra.integerGrading R R) θ,
    isGradedTransposedPoisson_oddElementBracket odd_one hθ, fun h0 ↦ ?_⟩
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 1) 1
  rw [oddElementBracket_one_one, LinearMap.zero_apply, LinearMap.zero_apply] at h1
  exact one_ne_zero ((_root_.ExteriorAlgebra.ι_eq_zero_iff (R := R) (1 : R)).mp h1)

/-- **Negative separation witness (`k = -1`)**: over any nontrivial commutative ring `R` with `2`
invertible, the naive odd-derivation Wronskian `evenDerivationBracket (contractLeft LinearMap.id)`
on `ExteriorAlgebra R R` is nonzero and fails `IsGradedTransposedPoisson` of degree `-1`. -/
theorem not_isGradedTransposedPoisson_exterior_contractLeft_wronskian (R : Type*) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] :
    let D : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R :=
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R)) (LinearMap.id : Module.Dual R R)
    evenDerivationBracket D ≠ 0 ∧
      ¬ IsGradedTransposedPoisson (TauCeti.ExteriorAlgebra.integerGrading R R) (-1)
        (evenDerivationBracket D) := by
  intro D
  have hne : evenDerivationBracket D ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 1) (_root_.ExteriorAlgebra.ι R (1 : R))
    simp only [evenDerivationBracket_apply, one_mul, LinearMap.zero_apply, D,
      CliffordAlgebra.contractLeft_one, zero_mul, sub_zero, CliffordAlgebra.contractLeft_ι,
      LinearMap.id_apply, map_one] at h1
    exact (one_ne_zero : (1 : ExteriorAlgebra R R) ≠ 0) h1
  refine ⟨hne, fun hP ↦ hne ?_⟩
  exact (isGradedTransposedPoisson_iff_eq_zero_of_odd_of_neg
    (TauCeti.ExteriorAlgebra.integerGrading R R)
    (fun _ hp ↦ TauCeti.ExteriorAlgebra.integerGrading_of_neg hp)
    (by exact ⟨-1, by ring⟩) (by omega) _).mp hP

/-- Existential negative witness at `k = -1`: there exists a bilinear map on `ExteriorAlgebra R R`
that is not a degree-`-1` graded transposed Poisson bracket. -/
theorem exists_nontrivial_not_isGradedTransposedPoisson_neg_one (R : Type*) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] :
    ∃ B : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R,
      ¬ IsGradedTransposedPoisson (TauCeti.ExteriorAlgebra.integerGrading R R) (-1) B :=
  ⟨evenDerivationBracket
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R))
        (LinearMap.id : Module.Dual R R)),
    (not_isGradedTransposedPoisson_exterior_contractLeft_wronskian R).2⟩

end Witnesses

end TauCeti
