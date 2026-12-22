/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import TauCeti.Analysis.Normed.Algebra.Character.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Invertibility-Preserving Linear Maps and the Kaplansky–Aupetit Conjecture

This module develops the Layer 3 Banach-algebra theory of unital invertibility-preserving linear
maps, the Roitman–Sternfeld polynomial proof of the Gleason–Kahane–Żelazko theorem, the open
Kaplansky–Aupetit conjecture (`SatisfiesKaplanskyAupetit` and `KaplanskyAupetitConjecture`)
following the `Mathlib` `RiemannHypothesis` pattern (`PaperLib/CONJECTURES.md`), unconditional
theorems for commutative targets (both modulo the Jacobson radical and in the Jacobson-semisimple
case `Ring.jacobson B = ⊥`), and sharpness counterexamples on `2 × 2` complex matrices and complex
dual numbers:

1. **Unital invertibility-preserving linear maps and Jordan equivalences**
   (`LinearMap.IsUnitalInvertibilityPreserving`): algebraic API, identity/composition/`AlgHom`
   closure, spectral inclusion `spectrum R (T a) ⊆ spectrum R a`, scalar-field nonvanishing and
   spectral-selection characterizations, the four-way polarization/special-Jordan `List.TFAE`
   equivalence between `T (a ^ 2) = T a ^ 2`, `T (a * b + b * a) = T a * T b + T b * T a`,
   `T (a * b * a) = T a * T b * T a`, and
   `T (a * b * c + c * b * a) = T a * T b * T c + T c * T b * T a` when `IsUnit (2 : R)`, and the
   Herstein–Jacobson–Rickart dichotomy over `NoZeroDivisors B`.
2. **Self-contained Roitman–Sternfeld / Gleason–Kahane–Żelazko theorem**
   (`LinearMap.map_mul_of_isBounded_spectrum_ker`, `LinearMap.gleason_kahane_zelazko`,
   `LinearMap.IsUnitalInvertibilityPreserving.toAlgHomComplex`): a normalized complex-linear
   functional nonvanishing on units of an algebra with bounded spectra (in particular, any unital
   complex Banach algebra) is multiplicative, without assuming continuity.
3. **Canonical open Kaplansky–Aupetit conjecture (`Prop` predicates)**
   (`SatisfiesKaplanskyAupetit`, `KaplanskyAupetitConjecture`, `KaplanskyAupetitConjectureUniv`):
   proved under standard Lean axioms, `Prop` predicates with `_def`/`_iff` unfolding lemmas,
   Jordan-product and
   special-Jordan equivalences, conditional Herstein–Jacobson–Rickart dichotomy when `B` has no
   zero divisors, `AlgEquiv` invariance, and `ULift` universe transfer.
4. **Unconditional commutative target theorems**:
   - **Modulo the Jacobson radical**
     (`LinearMap.IsUnitalInvertibilityPreserving.sub_mul_mem_jacobson`,
     `LinearMap.IsUnitalInvertibilityPreserving.toQuotientJacobsonAlgHom`): for any unital complex
     Banach algebra `A` and commutative unital complex Banach algebra `B`, every unital
     invertibility-preserving linear map `T : A →ₗ[ℂ] B` satisfies
     `T (a * b) - T a * T b ∈ Ring.jacobson B` (without continuity or surjectivity).
   - **Jacobson-semisimple commutative target**
     (`LinearMap.IsUnitalInvertibilityPreserving.map_mul_of_jacobson_eq_bot`,
     `LinearMap.IsUnitalInvertibilityPreserving.toAlgHomOfJacobsonEqBot`,
     `satisfiesKaplanskyAupetit_of_comm`): when `Ring.jacobson B = ⊥`, `T` is multiplicative and
     `SatisfiesKaplanskyAupetit A B` holds unconditionally (including
     `SatisfiesKaplanskyAupetit A ℂ` and `SatisfiesKaplanskyAupetit ℂ ℂ`).
5. **Sharpness and non-vacuity witnesses**:
   - **Noncommutative sharpness on `Matrix (Fin 2) (Fin 2) ℂ`**
     (`matrix_fin_two_transpose_isJordan_and_not_map_mul`): `M₂(ℂ)` with its `ℓ^∞` operator
     Banach-algebra norm has `Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ) = ⊥`, and matrix
     transposition is a bijective unital invertibility-preserving `ℂ`-linear Jordan homomorphism
     (`T (M ^ 2) = T M ^ 2`) that is not multiplicative.
   - **Non-semisimple sharpness on `TrivSqZeroExt ℂ ℂ`**
     (`jacobson_trivSqZeroExt_complex_ne_bot`,
     `exists_bijective_isUnitalInvertibilityPreserving_not_map_sq_trivSqZeroExt`): complex dual
     numbers with the `ℓ¹` Banach-algebra norm have `Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥` and
     admit a bijective unital invertibility-preserving `ℂ`-linear map from `ℂ × ℂ` failing
     `T (a ^ 2) = T a ^ 2`.

## Main declarations

* `LinearMap.IsUnitalInvertibilityPreserving`,
  `LinearMap.isUnitalInvertibilityPreserving_def`,
  `LinearMap.isUnitalInvertibilityPreserving_iff`,
  `LinearMap.IsUnitalInvertibilityPreserving.id`,
  `LinearMap.IsUnitalInvertibilityPreserving.comp`,
  `AlgHom.toLinearMap_isUnitalInvertibilityPreserving`,
  `LinearMap.isUnitalInvertibilityPreserving_iff_spectrum_subset`,
  `LinearMap.isUnitalInvertibilityPreserving_field_iff`,
  `LinearMap.isUnitalInvertibilityPreserving_iff_forall_mem_spectrum`.
* `LinearMap.isJordanHom_tfae`, `LinearMap.isJordanHom_iff_map_mul_add_mul`,
  `LinearMap.isJordanHom_iff_map_mul_self`, `LinearMap.isJordanHom_iff_map_mul_comm`,
  `LinearMap.mul_or_mul_swap_of_map_sq`.
* `LinearMap.map_mul_of_isBounded_spectrum_ker`,
  `LinearMap.map_mul_of_isBounded_spectrum`,
  `LinearMap.gleason_kahane_zelazko`,
  `LinearMap.IsUnitalInvertibilityPreserving.map_mul_complex`,
  `LinearMap.IsUnitalInvertibilityPreserving.toAlgHomComplex`.
* `SatisfiesKaplanskyAupetit`, `satisfiesKaplanskyAupetit_def`,
  `satisfiesKaplanskyAupetit_iff`, `satisfiesKaplanskyAupetit_iff_map_mul_add_mul`,
  `satisfiesKaplanskyAupetit_iff_map_mul_self`,
  `SatisfiesKaplanskyAupetit.mul_or_mul_swap_of_noZeroDivisors`,
  `AlgEquiv.satisfiesKaplanskyAupetit_congr`,
  `KaplanskyAupetitConjectureUniv`, `kaplanskyAupetitConjectureUniv_def`,
  `kaplanskyAupetitConjectureUniv_iff`,
  `KaplanskyAupetitConjecture`, `kaplanskyAupetitConjecture_def`,
  `kaplanskyAupetitConjecture_iff`,
  `KaplanskyAupetitConjectureUniv.kaplanskyAupetitConjecture`.
* `LinearMap.IsUnitalInvertibilityPreserving.sub_mul_mem_jacobson`,
  `LinearMap.IsUnitalInvertibilityPreserving.sub_sq_mem_jacobson`,
  `LinearMap.IsUnitalInvertibilityPreserving.toQuotientJacobsonAlgHom`,
  `LinearMap.IsUnitalInvertibilityPreserving.map_mul_of_jacobson_eq_bot`,
  `LinearMap.IsUnitalInvertibilityPreserving.toAlgHomOfJacobsonEqBot`,
  `satisfiesKaplanskyAupetit_of_comm`,
  `satisfiesKaplanskyAupetit_complex_right`,
  `satisfiesKaplanskyAupetit_complex`.
* `matrix_fin_two_transpose_isJordan_and_not_map_mul`,
  `jacobson_trivSqZeroExt_complex_ne_bot`,
  `dualNumberPerturbLinearEquiv`,
  `exists_bijective_isUnitalInvertibilityPreserving_not_map_sq_trivSqZeroExt`.

## References

* Catalin Badea, *The Gleason--Kahane--Zelazko theorem: a gentle introduction*, arXiv:2610.39769
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Polynomial

/-! ### 1. Unital Invertibility-Preserving Linear Maps and Jordan Equivalences -/

namespace LinearMap

section InvertibilityPreserving

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [Ring C] [Algebra R C]

/-- An `R`-linear map `T : A →ₗ[R] B` between unital `R`-algebras is *unital and
invertibility-preserving* if `T 1 = 1` and `T` maps every unit of `A` to a unit of `B`. -/
def IsUnitalInvertibilityPreserving (T : A →ₗ[R] B) : Prop :=
  T 1 = 1 ∧ ∀ u : A, IsUnit u → IsUnit (T u)

/-- Definitional unfolding of `LinearMap.IsUnitalInvertibilityPreserving`. -/
theorem isUnitalInvertibilityPreserving_def (T : A →ₗ[R] B) :
    T.IsUnitalInvertibilityPreserving = (T 1 = 1 ∧ ∀ u : A, IsUnit u → IsUnit (T u)) := rfl

@[simp, grind =]
theorem isUnitalInvertibilityPreserving_iff (T : A →ₗ[R] B) :
    T.IsUnitalInvertibilityPreserving ↔ T 1 = 1 ∧ ∀ u : A, IsUnit u → IsUnit (T u) := Iff.rfl

/-- A unital invertibility-preserving linear map sends `1` to `1`. -/
theorem IsUnitalInvertibilityPreserving.map_one {T : A →ₗ[R] B}
    (hT : T.IsUnitalInvertibilityPreserving) : T 1 = 1 := hT.1

/-- A unital invertibility-preserving linear map sends units to units. -/
theorem IsUnitalInvertibilityPreserving.isUnit_map {T : A →ₗ[R] B}
    (hT : T.IsUnitalInvertibilityPreserving) {u : A} (hu : IsUnit u) : IsUnit (T u) := hT.2 u hu

/-- A unital invertibility-preserving linear map commutes with `algebraMap R`. -/
theorem IsUnitalInvertibilityPreserving.map_algebraMap {T : A →ₗ[R] B}
    (hT : T.IsUnitalInvertibilityPreserving) (r : R) :
    T (algebraMap R A r) = algebraMap R B r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hT.map_one, ← Algebra.algebraMap_eq_smul_one]

/-- If `T : A →ₗ[R] B` is unital and invertibility-preserving and `B` is nontrivial, then `A` is
nontrivial. -/
theorem IsUnitalInvertibilityPreserving.nontrivial_domain [Nontrivial B] {T : A →ₗ[R] B}
    (hT : T.IsUnitalInvertibilityPreserving) : Nontrivial A :=
  ⟨⟨1, 0, fun h10 ↦ one_ne_zero (hT.map_one.symm.trans ((congrArg T h10).trans (map_zero T)))⟩⟩

/-- The identity linear map on any unital `R`-algebra is unital and invertibility-preserving. -/
protected theorem IsUnitalInvertibilityPreserving.id :
    (LinearMap.id : A →ₗ[R] A).IsUnitalInvertibilityPreserving := ⟨rfl, fun _ hu ↦ hu⟩

/-- Composition of unital invertibility-preserving linear maps is unital and
invertibility-preserving. -/
theorem IsUnitalInvertibilityPreserving.comp {S : B →ₗ[R] C} {T : A →ₗ[R] B}
    (hS : S.IsUnitalInvertibilityPreserving) (hT : T.IsUnitalInvertibilityPreserving) :
    (S.comp T).IsUnitalInvertibilityPreserving :=
  ⟨by simp [hT.map_one, hS.map_one], fun _ hu ↦ hS.isUnit_map (hT.isUnit_map hu)⟩

/-- Every unital algebra homomorphism `Φ : A →ₐ[R] B` is unital and invertibility-preserving as an
`R`-linear map. -/
theorem _root_.AlgHom.toLinearMap_isUnitalInvertibilityPreserving (Φ : A →ₐ[R] B) :
    Φ.toLinearMap.IsUnitalInvertibilityPreserving :=
  ⟨map_one Φ, fun _ hu ↦ hu.map Φ.toRingHom⟩

/-- The zero linear map into a nontrivial algebra is not unital and invertibility-preserving. -/
theorem not_zero_isUnitalInvertibilityPreserving [Nontrivial B] :
    ¬ (0 : A →ₗ[R] B).IsUnitalInvertibilityPreserving := fun h ↦ zero_ne_one h.map_one

/-- On `ℂ × ℂ`, the midpoint functional `(z, w) ↦ (z + w) / 2` satisfies `φ 1 = 1` yet vanishes on
the unit `(1, -1)`, so it fails `IsUnitalInvertibilityPreserving`. -/
theorem exists_map_one_and_not_isUnitalInvertibilityPreserving_prod_complex :
    ∃ φ : (ℂ × ℂ) →ₗ[ℂ] ℂ, φ 1 = 1 ∧ ¬ φ.IsUnitalInvertibilityPreserving := by
  let φ : (ℂ × ℂ) →ₗ[ℂ] ℂ :=
    ((2 : ℂ)⁻¹ • LinearMap.fst ℂ ℂ ℂ) + ((2 : ℂ)⁻¹ • LinearMap.snd ℂ ℂ ℂ)
  refine ⟨φ, by simp [φ]; norm_num, fun h ↦ ?_⟩
  have hu : IsUnit ((1 : ℂ), (-1 : ℂ)) :=
    ⟨⟨(1, -1), (1, -1), by ext <;> norm_num, by ext <;> norm_num⟩, rfl⟩
  exact isUnit_iff_ne_zero.mp (h.isUnit_map hu) (by simp [φ])

/-- **Spectral inclusion characterization**: for a unital `R`-linear map `T : A →ₗ[R] B`
(`T 1 = 1`), `T` preserves invertibility if and only if `spectrum R (T a) ⊆ spectrum R a` for every
`a : A`. -/
theorem isUnitalInvertibilityPreserving_iff_spectrum_subset {T : A →ₗ[R] B} (h1 : T 1 = 1) :
    T.IsUnitalInvertibilityPreserving ↔ ∀ a : A, spectrum R (T a) ⊆ spectrum R a := by
  rw [isUnitalInvertibilityPreserving_iff]
  refine ⟨fun ⟨_, hunit⟩ a r hr ↦ ?_, fun hspec ↦ ⟨h1, fun u hu ↦ ?_⟩⟩
  · rw [spectrum.mem_iff] at hr ⊢
    intro ha
    have hmap : T (algebraMap R A r - a) = algebraMap R B r - T a := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, ← Algebra.algebraMap_eq_smul_one]
    exact hr (hmap ▸ hunit _ ha)
  · by_contra hnu
    have h0B : (0 : R) ∈ spectrum R (T u) := by
      rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]; exact hnu
    have h0A : (0 : R) ∈ spectrum R u := hspec u h0B
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at h0A
    exact h0A hu

end InvertibilityPreserving

section ScalarFieldPreserving

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- For a scalar-valued linear functional `φ : A →ₗ[K] K` over a field `K`,
`φ.IsUnitalInvertibilityPreserving` holds if and only if `φ 1 = 1` and `φ u ≠ 0` for all units
`u : A`. -/
theorem isUnitalInvertibilityPreserving_field_iff (φ : A →ₗ[K] K) :
    φ.IsUnitalInvertibilityPreserving ↔ φ 1 = 1 ∧ ∀ u : A, IsUnit u → φ u ≠ 0 := by
  simp_rw [isUnitalInvertibilityPreserving_iff, isUnit_iff_ne_zero]

/-- **Spectral-selection characterization**: over a field `K`, a linear functional
`φ : A →ₗ[K] K` is unital and invertibility-preserving if and only if `φ a ∈ spectrum K a` for
every `a : A`. -/
theorem isUnitalInvertibilityPreserving_iff_forall_mem_spectrum (φ : A →ₗ[K] K) :
    φ.IsUnitalInvertibilityPreserving ↔ ∀ a : A, φ a ∈ spectrum K a := by
  rw [isUnitalInvertibilityPreserving_field_iff]
  refine ⟨fun ⟨h1, hunit⟩ a ↦ ?_, fun hspec ↦ ?_⟩
  · rw [spectrum.mem_iff]
    intro hu
    have hzero : φ (algebraMap K A (φ a) - a) = 0 := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one, sub_self]
    exact hunit _ hu hzero
  · have hnt : Nontrivial A := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0 := hspec 0
      rw [spectrum.of_subsingleton] at h0
      exact Set.notMem_empty _ h0
    refine ⟨?_, fun u hu hzero ↦ ?_⟩
    · have hmem : φ 1 ∈ spectrum K (1 : A) := hspec 1
      rwa [spectrum.one_eq, Set.mem_singleton_iff] at hmem
    · have hmem : (0 : K) ∈ spectrum K u := hzero ▸ hspec u
      rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hmem
      exact hmem hu

end ScalarFieldPreserving

section JordanEquivalences

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

private lemma two_mul_aba_identity {S : Type*} [Ring S] (a b : S) :
    (2 : ℕ) • (a * b * a) =
      a * (a * b + b * a) + (a * b + b * a) * a - (a ^ 2 * b + b * a ^ 2) := by
  rw [two_nsmul, sq]; noncomm_ring

/-- **Polarization and special-Jordan equivalences**: for an `R`-linear map `T : A →ₗ[R] B` between
unital `R`-algebras satisfying `T 1 = 1` with `IsUnit (2 : R)`, the following four conditions are
equivalent:
1. `T` preserves squares: `∀ a, T (a ^ 2) = T a ^ 2`;
2. `T` preserves anticommutators: `∀ a b, T (a * b + b * a) = T a * T b + T b * T a`;
3. `T` preserves quadratic Jordan products: `∀ a b, T (a * b * a) = T a * T b * T a`;
4. `T` preserves symmetric triple products:
   `∀ a b c, T (a * b * c + c * b * a) = T a * T b * T c + T c * T b * T a`. -/
theorem isJordanHom_tfae {T : A →ₗ[R] B} (h1 : T 1 = 1) (h2 : IsUnit (2 : R)) :
    [ ∀ a : A, T (a ^ 2) = T a ^ 2,
      ∀ a b : A, T (a * b + b * a) = T a * T b + T b * T a,
      ∀ a b : A, T (a * b * a) = T a * T b * T a,
      ∀ a b c : A, T (a * b * c + c * b * a) = T a * T b * T c + T c * T b * T a ].TFAE := by
  rcases h2 with ⟨u2, hu2⟩
  have cancel_two : ∀ {x y : B}, (2 : ℕ) • x = (2 : ℕ) • y → x = y := fun {x y} hxy ↦ by
    have hsmul (z : B) : (2 : ℕ) • z = (u2 : R) • z := by rw [two_nsmul, ← two_smul R z, hu2]
    rw [hsmul x, hsmul y] at hxy
    simpa only [smul_smul, Units.inv_mul, one_smul] using congrArg (fun z : B ↦ (↑u2⁻¹ : R) • z) hxy
  tfae_have 1 → 2 := fun hsq a b ↦ by
    have hexpA : (a + b) ^ 2 = (a ^ 2 + b ^ 2) + (a * b + b * a) := by rw [sq]; noncomm_ring
    have hexpB : (T a + T b) ^ 2 = (T a ^ 2 + T b ^ 2) + (T a * T b + T b * T a) := by
      rw [sq]; noncomm_ring
    have h := hsq (a + b)
    rw [hexpA, map_add, map_add, hsq a, hsq b, map_add T a b, hexpB] at h
    exact add_left_cancel h
  tfae_have 2 → 3 := fun hanti a b ↦ by
    have hsq (x : A) : T (x ^ 2) = T x ^ 2 := cancel_two <| by
      have hxx := hanti x x
      rwa [← two_nsmul (x * x), map_nsmul, ← sq, ← two_nsmul (T x * T x), ← sq] at hxx
    apply cancel_two
    have hA := congrArg T (two_mul_aba_identity a b)
    rw [map_nsmul, map_sub, hanti a (a * b + b * a), hanti (a ^ 2) b, hanti a b, hsq a] at hA
    rw [hA, two_mul_aba_identity (T a) (T b)]
  tfae_have 3 → 4 := fun haba a b c ↦ by
    have hexpA : (a + c) * b * (a + c) = (a * b * a + c * b * c) + (a * b * c + c * b * a) := by
      simp only [add_mul, mul_add]; abel
    have hexpB : (T a + T c) * T b * (T a + T c) =
        (T a * T b * T a + T c * T b * T c) + (T a * T b * T c + T c * T b * T a) := by
      simp only [add_mul, mul_add]; abel
    have h := haba (a + c) b
    rw [hexpA, map_add, map_add, haba a b, haba c b, map_add T a c, hexpB] at h
    exact add_left_cancel h
  tfae_have 4 → 1 := fun htrip a ↦ cancel_two <| by
    have h := htrip a 1 a
    rwa [mul_one, h1, mul_one, ← two_nsmul (a * a), map_nsmul, ← sq,
      ← two_nsmul (T a * T a), ← sq] at h
  tfae_finish

/-- Over a commutative ring `R` in which `2` is invertible, a unital `R`-linear map `T : A →ₗ[R] B`
satisfies `T (a ^ 2) = T a ^ 2` for all `a` if and only if it preserves Jordan anticommutators
`T (a * b + b * a) = T a * T b + T b * T a` for all `a, b`. -/
theorem isJordanHom_iff_map_mul_add_mul {T : A →ₗ[R] B} (h1 : T 1 = 1) (h2 : IsUnit (2 : R)) :
    (∀ a : A, T (a ^ 2) = T a ^ 2) ↔ ∀ a b : A, T (a * b + b * a) = T a * T b + T b * T a :=
  (isJordanHom_tfae h1 h2).out 1 2

/-- Over a commutative ring `R` in which `2` is invertible, a unital `R`-linear map `T : A →ₗ[R] B`
satisfies `T (a ^ 2) = T a ^ 2` for all `a` if and only if `T (a * b * a) = T a * T b * T a` for
all `a, b : A`. -/
theorem isJordanHom_iff_map_mul_self {T : A →ₗ[R] B} (h1 : T 1 = 1) (h2 : IsUnit (2 : R)) :
    (∀ a : A, T (a ^ 2) = T a ^ 2) ↔ ∀ a b : A, T (a * b * a) = T a * T b * T a :=
  (isJordanHom_tfae h1 h2).out 1 3

private lemma forall_or_forall_of_sub_closed {G : Type*} [AddCommGroup G] {P Q : G → Prop}
    (hsubP : ∀ {x y}, P x → P y → P (x - y)) (hsubQ : ∀ {x y}, Q x → Q y → Q (x - y))
    (hor : ∀ x, P x ∨ Q x) : (∀ x, P x) ∨ (∀ x, Q x) := by
  by_contra! h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  rcases hor (x + y) with hPxy | hQxy
  · exact hx (by simpa [add_sub_cancel_right] using hsubP hPxy ((hor y).resolve_right hy))
  · exact hy (by simpa [add_sub_cancel_left] using hsubQ hQxy ((hor x).resolve_left hx))

/-- **Herstein–Jacobson–Rickart dichotomy** for unital square-preserving `R`-linear maps when
`IsUnit (2 : R)` and `NoZeroDivisors B`: `T` is either multiplicative or anti-multiplicative. -/
theorem mul_or_mul_swap_of_map_sq [NoZeroDivisors B] {T : A →ₗ[R] B} (h1 : T 1 = 1)
    (h2 : IsUnit (2 : R)) (hsq : ∀ a : A, T (a ^ 2) = T a ^ 2) :
    (∀ a b : A, T (a * b) = T a * T b) ∨ (∀ a b : A, T (a * b) = T b * T a) := by
  have haba := (isJordanHom_iff_map_mul_self h1 h2).mp hsq
  have htrip := ((isJordanHom_tfae h1 h2).out 1 4).mp hsq
  have hjr (a b : A) : (T (a * b) - T a * T b) * (T (a * b) - T b * T a) = 0 := by
    have htriple := htrip (a * b) b a
    have hlhs : T ((a * b) * b * a + a * b * (a * b)) =
        T a * (T b * T b) * T a + T (a * b) * T (a * b) := by
      rw [show (a * b) * b * a = a * b ^ 2 * a by rw [sq, mul_assoc a b b], ← sq (a * b),
        map_add, haba a (b ^ 2), hsq b, hsq (a * b), sq, sq]
    rw [hlhs] at htriple
    calc (T (a * b) - T a * T b) * (T (a * b) - T b * T a)
        = (T a * (T b * T b) * T a + T (a * b) * T (a * b)) -
            (T (a * b) * T b * T a + T a * T b * T (a * b)) := by
          simp only [sub_mul, mul_sub, mul_assoc]; abel
      _ = 0 := sub_eq_zero.mpr htriple
  have hpt (a : A) : (∀ b : A, T (a * b) = T a * T b) ∨ (∀ b : A, T (a * b) = T b * T a) :=
    forall_or_forall_of_sub_closed
      (fun hx hy ↦ by rw [mul_sub, map_sub, hx, hy, ← mul_sub, ← map_sub])
      (fun hx hy ↦ by rw [mul_sub, map_sub, hx, hy, ← sub_mul, ← map_sub])
      fun b ↦ (mul_eq_zero.mp (hjr a b)).imp sub_eq_zero.mp sub_eq_zero.mp
  exact forall_or_forall_of_sub_closed
    (fun hx hy b ↦ by rw [sub_mul, map_sub, hx b, hy b, ← sub_mul, ← map_sub])
    (fun hx hy b ↦ by rw [sub_mul, map_sub, hx b, hy b, ← mul_sub, ← map_sub]) hpt

end JordanEquivalences

section CommutativeJordanEquivalence

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Between commutative unital `R`-algebras with `IsUnit (2 : R)`, a unital `R`-linear map
preserves squares if and only if it is multiplicative. -/
theorem isJordanHom_iff_map_mul_comm {T : A →ₗ[R] B} (h1 : T 1 = 1) (h2 : IsUnit (2 : R)) :
    (∀ a : A, T (a ^ 2) = T a ^ 2) ↔ ∀ a b : A, T (a * b) = T a * T b := by
  rw [isJordanHom_iff_map_mul_add_mul h1 h2]
  rcases h2 with ⟨u2, hu2⟩
  refine ⟨fun hanti a b ↦ ?_, fun hmul a b ↦ by rw [map_add, hmul, hmul]⟩
  have h := hanti a b
  rw [mul_comm b a, ← two_nsmul, mul_comm (T b) (T a), ← two_nsmul, map_nsmul] at h
  have hsmul (z : B) : (2 : ℕ) • z = (u2 : R) • z := by rw [two_nsmul, ← two_smul R z, hu2]
  rw [hsmul, hsmul] at h
  simpa only [smul_smul, Units.inv_mul, one_smul] using congrArg (fun z : B ↦ (↑u2⁻¹ : R) • z) h

end CommutativeJordanEquivalence

/-! ### 2. Self-Contained Roitman–Sternfeld / Gleason–Kahane–Żelazko Theorem -/

section RoitmanSternfeldGKZ

private lemma commutator_sq_add_anticommutator_sq {S : Type*} [Ring S] (x y : S) :
    (x * y - y * x) ^ 2 + (x * y + y * x) ^ 2 = (2 : ℕ) • (x * (y * x * y) + (y * x * y) * x) := by
  rw [two_nsmul, sq, sq]; noncomm_ring

private lemma map_mul_of_map_sq_eq_zero_on_ker {K A : Type*} [CommRing K] [IsDomain K]
    [Ring A] [Algebra K A] (φ : A →ₗ[K] K) (h1 : φ 1 = 1) (h2 : IsUnit (2 : K))
    (hsq_ker : ∀ x : A, φ x = 0 → φ (x ^ 2) = 0) :
    ∀ a b : A, φ (a * b) = φ a * φ b := by
  rcases h2 with ⟨u2, hu2⟩
  have hsq (a : A) : φ (a ^ 2) = (φ a) ^ 2 := by
    have h0 := hsq_ker (a - φ a • (1 : A)) (by simp [h1])
    have hexp : (a - φ a • (1 : A)) ^ 2 = a ^ 2 - (2 * φ a) • a + (φ a ^ 2) • (1 : A) := by
      rw [sq, sub_mul, mul_sub, mul_sub, ← sq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_mul_assoc, one_mul, smul_smul, ← sq, two_mul, add_smul]
      abel
    rw [hexp, map_add, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one] at h0
    linear_combination h0
  have hjordan (a b : A) : φ (a * b + b * a) = 2 * φ a * φ b := by
    linear_combination (isJordanHom_iff_map_mul_add_mul h1 ⟨u2, hu2⟩).mp hsq a b
  have hker_mul (x y : A) (hx : φ x = 0) : φ (x * y) = 0 := by
    set s : A := x * y + y * x
    set c : A := x * y - y * x
    have hs : φ s = 0 := by rw [hjordan x y, hx, mul_zero, zero_mul]
    have hs2 : φ (s ^ 2) = 0 := by rw [hsq s, hs, sq, mul_zero]
    have hmap := congrArg φ (commutator_sq_add_anticommutator_sq x y)
    rw [map_add, map_nsmul, two_smul, ← two_mul, hjordan x (y * x * y), hx, mul_zero, zero_mul,
      mul_zero, hs2, add_zero] at hmap
    have hc : φ c = 0 := sq_eq_zero_iff.mp (hsq c ▸ hmap)
    have h2xy : (2 : K) * φ (x * y) = 0 := by
      have hm := congrArg φ (show s + c = (2 : K) • (x * y) by simp only [s, c, two_smul]; abel)
      rwa [map_add, map_smul, smul_eq_mul, hs, hc, add_zero, eq_comm] at hm
    exact (Units.mkOfMulEqOne (2 : K) (↑u2⁻¹ : K) (hu2 ▸ u2.val_inv)).mul_right_eq_zero.mp h2xy
  intro a b
  have h0 := hker_mul (a - φ a • (1 : A)) b (by simp [h1])
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul] at h0
  exact sub_eq_zero.mp h0

private noncomputable def roitmanPoly {A : Type*} [Ring A] [Algebra ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (x : A) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℂ) * (-1) ^ (n - k) * φ (x ^ (n - k))) * X ^ k

private lemma roitmanPoly_eval {A : Type*} [Ring A] [Algebra ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (x : A) (n : ℕ) (μ : ℂ) :
    (roitmanPoly φ x n).eval μ = φ ((algebraMap ℂ A μ - x) ^ n) := by
  have hbinom : (algebraMap ℂ A μ - x) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℂ) * (-1) ^ (n - k) * μ ^ k) • x ^ (n - k) := by
    rw [sub_eq_add_neg, Commute.add_pow (Algebra.commutes μ (-x))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, neg_eq_neg_one_mul,
      (Commute.neg_one_left x).mul_pow, smul_mul_assoc, one_mul]
    have hneg : ((-1 : A) ^ (n - k)) * x ^ (n - k) = ((-1 : ℂ) ^ (n - k)) • x ^ (n - k) := by
      rw [← map_one (algebraMap ℂ A), ← map_neg, ← map_pow, ← Algebra.smul_def]
    have hnat (y : A) : y * (n.choose k : A) = (n.choose k : ℂ) • y := by
      rw [← map_natCast (algebraMap ℂ A), ← Algebra.commutes, ← Algebra.smul_def]
    rw [hneg, hnat, smul_smul, smul_smul]; congr 1; ring
  rw [roitmanPoly, hbinom, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul]; ring

private lemma roitmanPoly_coeff {A : Type*} [Ring A] [Algebra ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (x : A) (n k : ℕ) :
    (roitmanPoly φ x n).coeff k =
      if k ≤ n then (n.choose k : ℂ) * (-1) ^ (n - k) * φ (x ^ (n - k)) else 0 := by
  rw [roitmanPoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · exact fun _ _ hjk ↦ ite_eq_right (Ne.symm hjk)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right fun h : k = j ↦ hk (h.symm ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma roitmanPoly_natDegree {A : Type*} [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (h1 : φ 1 = 1) (x : A) (n : ℕ) : (roitmanPoly φ x n).natDegree = n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [roitmanPoly_coeff, ite_eq_right (not_le.mpr hk)]
  · rw [roitmanPoly_coeff, ite_eq_left le_rfl]; simp [h1]

private lemma roitmanPoly_monic {A : Type*} [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (h1 : φ 1 = 1) (x : A) (n : ℕ) : (roitmanPoly φ x n).Monic := by
  rw [Monic, leadingCoeff, roitmanPoly_natDegree h1 x n, roitmanPoly_coeff, ite_eq_left le_rfl]
  simp [h1]

private lemma mem_spectrum_of_mem_roots_roitmanPoly {A : Type*} [Ring A] [Algebra ℂ A]
    {φ : A →ₗ[ℂ] ℂ} (hunit : ∀ u : A, IsUnit u → φ u ≠ 0) (x : A) (n : ℕ) {μ : ℂ}
    (hμ : μ ∈ (roitmanPoly φ x n).roots) : μ ∈ spectrum ℂ x := by
  have heval : (roitmanPoly φ x n).eval μ = 0 := isRoot_of_mem_roots hμ
  rw [roitmanPoly_eval] at heval
  exact fun hu ↦ hunit ((algebraMap ℂ A μ - x) ^ n) (hu.pow n) heval

private lemma multiset_sum_sq_add_two_mul_esymm_two (s : Multiset ℂ) :
    (s.map (· ^ 2)).sum + 2 * s.esymm 2 = s.sum ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a t ih =>
    have hes : (a ::ₘ t).esymm 2 = a * t.sum + t.esymm 2 := by
      rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add]
      have h1 : ((t.powersetCard 1).map (Multiset.cons a)).map Multiset.prod =
          t.map (fun b ↦ a * b) := by
        rw [Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
        exact Multiset.map_congr rfl fun b _ ↦ by simp
      rw [h1, Multiset.sum_map_mul_left, ← Multiset.esymm]; simp [add_comm]
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, hes]
    linear_combination ih

private lemma multiset_norm_sum_le_card_mul {s : Multiset ℂ} {B : ℝ}
    (hB : ∀ μ ∈ s, ‖μ‖ ≤ B) : ‖s.sum‖ ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [norm_add_le a t.sum, hB a (Multiset.mem_cons_self a t),
      ih fun μ hμ ↦ hB μ (Multiset.mem_cons_of_mem hμ)]

private lemma norm_map_sq_le_div_sub_one {A : Type*} [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (h1 : φ 1 = 1) (hunit : ∀ u : A, IsUnit u → φ u ≠ 0) {x : A} (hx : φ x = 0) {R : ℝ}
    (hspec : ∀ μ ∈ spectrum ℂ x, ‖μ‖ ≤ R) {n : ℕ} (hn : 2 ≤ n) :
    ‖φ (x ^ 2)‖ ≤ R ^ 2 / ((n : ℝ) - 1) := by
  have hsplit : (roitmanPoly φ x n).Splits := IsAlgClosed.splits _
  have hmonic : (roitmanPoly φ x n).Monic := roitmanPoly_monic h1 x n
  have hdeg : (roitmanPoly φ x n).natDegree = n := roitmanPoly_natDegree h1 x n
  have hcard : (roitmanPoly φ x n).roots.card = n := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  have hsum : (roitmanPoly φ x n).roots.sum = 0 := by
    have hnext := hsplit.nextCoeff_eq_neg_sum_roots_of_monic hmonic
    rw [nextCoeff, ite_eq_right (by omega : (roitmanPoly φ x n).natDegree ≠ 0), hdeg,
      roitmanPoly_coeff, ite_eq_left (Nat.sub_le n 1), show n - (n - 1) = 1 by omega,
      pow_one (-1 : ℂ), pow_one x, hx, mul_zero] at hnext
    exact neg_eq_zero.mp hnext.symm
  have hes : (roitmanPoly φ x n).roots.esymm 2 = (n.choose 2 : ℂ) * φ (x ^ 2) := by
    have hcoeff := Polynomial.coeff_eq_esymm_roots_of_splits hsplit (k := n - 2)
      (by rw [hdeg]; exact Nat.sub_le n 2)
    rw [hmonic.leadingCoeff, one_mul, hdeg, show n - (n - 2) = 2 by omega, roitmanPoly_coeff,
      ite_eq_left (Nat.sub_le n 2), show n - (n - 2) = 2 by omega, Nat.choose_symm hn] at hcoeff
    simpa using hcoeff.symm
  have hmom : ((roitmanPoly φ x n).roots.map (· ^ 2)).sum =
      -((n : ℂ) * ((n : ℂ) - 1)) * φ (x ^ 2) := by
    have hnewton := multiset_sum_sq_add_two_mul_esymm_two (roitmanPoly φ x n).roots
    rw [hsum, hes, zero_pow (by norm_num)] at hnewton
    have hchoose2 : (2 : ℂ) * (n.choose 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have hcast : ((2 * n.choose 2 : ℕ) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast; exact hcast
    linear_combination hnewton - φ (x ^ 2) * hchoose2
  have hnorm_sum : ‖((roitmanPoly φ x n).roots.map (· ^ 2)).sum‖ ≤ (n : ℝ) * R ^ 2 := by
    have hle := multiset_norm_sum_le_card_mul (s := (roitmanPoly φ x n).roots.map (· ^ 2))
      (B := R ^ 2) fun w hw ↦ by
        obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hw
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg μ)
          (hspec μ (mem_spectrum_of_mem_roots_roitmanPoly hunit x n hμ)) 2
    simpa [hcard] using hle
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlhs : ‖((roitmanPoly φ x n).roots.map (· ^ 2)).sum‖ =
      (n : ℝ) * ((n : ℝ) - 1) * ‖φ (x ^ 2)‖ := by
    rw [hmom, norm_mul, norm_neg, norm_mul, Complex.norm_natCast,
      show ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hn1_pos.le]
  rw [hlhs] at hnorm_sum; rw [le_div_iff₀ hn1_pos]; nlinarith

/-- **Roitman–Sternfeld bounded-spectrum GKZ theorem (kernel form)**: on any unital `ℂ`-algebra `A`,
if a `ℂ`-linear functional `φ : A →ₗ[ℂ] ℂ` satisfies `φ 1 = 1`, does not vanish on units, and every
`x ∈ ker φ` has bounded `spectrum ℂ x`, then `φ` is multiplicative. -/
theorem map_mul_of_isBounded_spectrum_ker {A : Type*} [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (h1 : φ 1 = 1) (hunit : ∀ u : A, IsUnit u → φ u ≠ 0)
    (hbdd : ∀ x : A, φ x = 0 → Bornology.IsBounded (spectrum ℂ x)) (a b : A) :
    φ (a * b) = φ a * φ b := by
  refine map_mul_of_map_sq_eq_zero_on_ker φ h1 (isUnit_iff_ne_zero.mpr two_ne_zero)
    (fun x hx ↦ ?_) a b
  obtain ⟨R, hR_spec⟩ := (hbdd x hx).subset_closedBall (0 : ℂ)
  have hspecR : ∀ μ ∈ spectrum ℂ x, ‖μ‖ ≤ R := fun μ hμ ↦
    mem_closedBall_zero_iff.mp (hR_spec hμ)
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  by_contra hpos
  push Not at hpos
  obtain ⟨m, hm⟩ := exists_nat_gt (R ^ 2 / ‖φ (x ^ 2)‖)
  have hn : 2 ≤ m + 2 := by omega
  have hden : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hmul := (le_div_iff₀ hden).mp (norm_map_sq_le_div_sub_one h1 hunit hx hspecR hn)
  have hm1 : (m : ℝ) < ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have h1' : R ^ 2 < (m : ℝ) * ‖φ (x ^ 2)‖ := (div_lt_iff₀ hpos).mp hm
  nlinarith

/-- **Roitman–Sternfeld bounded-spectrum GKZ theorem**: on any unital `ℂ`-algebra `A` in which every
element has bounded spectrum, every normalized `ℂ`-linear functional nonvanishing on units is
multiplicative. -/
theorem map_mul_of_isBounded_spectrum {A : Type*} [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (h1 : φ 1 = 1) (hunit : ∀ u : A, IsUnit u → φ u ≠ 0)
    (hbdd : ∀ a : A, Bornology.IsBounded (spectrum ℂ a)) (a b : A) :
    φ (a * b) = φ a * φ b :=
  map_mul_of_isBounded_spectrum_ker h1 hunit (fun x _ ↦ hbdd x) a b

/-- **Gleason–Kahane–Żelazko theorem**: on any unital complex Banach algebra `A`, a `ℂ`-linear
functional `φ : A →ₗ[ℂ] ℂ` (not assumed continuous) satisfying `φ 1 = 1` and `φ u ≠ 0` for all
units `u : A` is multiplicative. -/
theorem gleason_kahane_zelazko {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {φ : A →ₗ[ℂ] ℂ} (h1 : φ 1 = 1) (hunit : ∀ u : A, IsUnit u → φ u ≠ 0) (a b : A) :
    φ (a * b) = φ a * φ b :=
  map_mul_of_isBounded_spectrum h1 hunit (fun x ↦ spectrum.isBounded ℂ x) a b

/-- Dot-notation multiplicativity of a unital invertibility-preserving complex-linear functional on
a unital complex Banach algebra. -/
theorem IsUnitalInvertibilityPreserving.map_mul_complex {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {φ : A →ₗ[ℂ] ℂ}
    (hφ : φ.IsUnitalInvertibilityPreserving) (a b : A) :
    φ (a * b) = φ a * φ b := by
  obtain ⟨h1, hunit⟩ := (isUnitalInvertibilityPreserving_field_iff φ).mp hφ
  exact gleason_kahane_zelazko h1 hunit a b

/-- Bundle a unital invertibility-preserving complex-linear functional `φ : A →ₗ[ℂ] ℂ` on a unital
complex Banach algebra as an algebra homomorphism `A →ₐ[ℂ] ℂ`. -/
def IsUnitalInvertibilityPreserving.toAlgHomComplex {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {φ : A →ₗ[ℂ] ℂ} (hφ : φ.IsUnitalInvertibilityPreserving) : A →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap φ hφ.map_one hφ.map_mul_complex

@[simp, grind =]
theorem IsUnitalInvertibilityPreserving.toAlgHomComplex_apply {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {φ : A →ₗ[ℂ] ℂ}
    (hφ : φ.IsUnitalInvertibilityPreserving) (a : A) :
    hφ.toAlgHomComplex a = φ a := rfl

@[simp]
theorem IsUnitalInvertibilityPreserving.toLinearMap_toAlgHomComplex {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {φ : A →ₗ[ℂ] ℂ}
    (hφ : φ.IsUnitalInvertibilityPreserving) :
    hφ.toAlgHomComplex.toLinearMap = φ := rfl

end RoitmanSternfeldGKZ

end LinearMap

/-! ### 3. The Open Kaplansky–Aupetit Conjecture (`PaperLib/CONJECTURES.md` Pattern) -/

section KaplanskyAupetitConjecture

universe u v

/-- **Object-wise Kaplansky–Aupetit property**: a pair `(A, B)` of unital complex algebras satisfies
Kaplansky–Aupetit if, whenever `B` is Jacobson semisimple (`Ring.jacobson B = ⊥`), every surjective
unital invertibility-preserving `ℂ`-linear map `T : A →ₗ[ℂ] B` satisfies `T (a ^ 2) = T a ^ 2` for
all `a : A`. -/
def SatisfiesKaplanskyAupetit (A : Type u) (B : Type v)
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] : Prop :=
  Ring.jacobson B = ⊥ →
    ∀ T : A →ₗ[ℂ] B, Function.Surjective T → T.IsUnitalInvertibilityPreserving →
      ∀ a : A, T (a ^ 2) = T a ^ 2

/-- Definitional unfolding of `SatisfiesKaplanskyAupetit`. -/
theorem satisfiesKaplanskyAupetit_def (A : Type u) (B : Type v)
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] :
    SatisfiesKaplanskyAupetit A B =
      (Ring.jacobson B = ⊥ →
        ∀ T : A →ₗ[ℂ] B, Function.Surjective T → T.IsUnitalInvertibilityPreserving →
          ∀ a : A, T (a ^ 2) = T a ^ 2) := rfl

@[simp, grind =]
theorem satisfiesKaplanskyAupetit_iff (A : Type u) (B : Type v)
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] :
    SatisfiesKaplanskyAupetit A B ↔
      (Ring.jacobson B = ⊥ →
        ∀ T : A →ₗ[ℂ] B, Function.Surjective T → T.IsUnitalInvertibilityPreserving →
          ∀ a : A, T (a ^ 2) = T a ^ 2) := Iff.rfl

/-- `SatisfiesKaplanskyAupetit A B` is equivalent to preservation of the Jordan anticommutator
`T (a * b + b * a) = T a * T b + T b * T a` for all surjective unital invertibility-preserving
`ℂ`-linear maps when `Ring.jacobson B = ⊥`. -/
theorem satisfiesKaplanskyAupetit_iff_map_mul_add_mul (A : Type u) (B : Type v)
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] :
    SatisfiesKaplanskyAupetit A B ↔
      (Ring.jacobson B = ⊥ →
        ∀ T : A →ₗ[ℂ] B, Function.Surjective T → T.IsUnitalInvertibilityPreserving →
          ∀ a b : A, T (a * b + b * a) = T a * T b + T b * T a) := by
  rw [satisfiesKaplanskyAupetit_iff]
  exact imp_congr_right fun _ ↦ forall_congr' fun T ↦ imp_congr_right fun _ ↦
    imp_congr_right fun hT ↦
      LinearMap.isJordanHom_iff_map_mul_add_mul hT.map_one (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- `SatisfiesKaplanskyAupetit A B` is equivalent to preservation of the quadratic Jordan product
`T (a * b * a) = T a * T b * T a` for all surjective unital invertibility-preserving `ℂ`-linear maps
when `Ring.jacobson B = ⊥`. -/
theorem satisfiesKaplanskyAupetit_iff_map_mul_self (A : Type u) (B : Type v)
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] :
    SatisfiesKaplanskyAupetit A B ↔
      (Ring.jacobson B = ⊥ →
        ∀ T : A →ₗ[ℂ] B, Function.Surjective T → T.IsUnitalInvertibilityPreserving →
          ∀ a b : A, T (a * b * a) = T a * T b * T a) := by
  rw [satisfiesKaplanskyAupetit_iff]
  exact imp_congr_right fun _ ↦ forall_congr' fun T ↦ imp_congr_right fun _ ↦
    imp_congr_right fun hT ↦
      LinearMap.isJordanHom_iff_map_mul_self hT.map_one (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- Conditional Herstein–Jacobson–Rickart dichotomy: if `(A, B)` satisfies Kaplansky–Aupetit,
`Ring.jacobson B = ⊥`, and `B` has no zero divisors, then every surjective unital
invertibility-preserving `ℂ`-linear map `T : A →ₗ[ℂ] B` is either multiplicative or
anti-multiplicative. -/
theorem SatisfiesKaplanskyAupetit.mul_or_mul_swap_of_noZeroDivisors
    {A : Type u} {B : Type v}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [NoZeroDivisors B]
    (hKA : SatisfiesKaplanskyAupetit A B) (hjac : Ring.jacobson B = ⊥)
    {T : A →ₗ[ℂ] B} (hsurj : Function.Surjective T) (hT : T.IsUnitalInvertibilityPreserving) :
    (∀ a b : A, T (a * b) = T a * T b) ∨ (∀ a b : A, T (a * b) = T b * T a) :=
  LinearMap.mul_or_mul_swap_of_map_sq hT.map_one (isUnit_iff_ne_zero.mpr two_ne_zero)
    (hKA hjac T hsurj hT)

private lemma satisfiesKaplanskyAupetit_imp_algEquiv
    {A : Type u} {B : Type v} {A' : Type*} {B' : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [Ring A'] [Algebra ℂ A'] [Ring B'] [Algebra ℂ B']
    (eA : A ≃ₐ[ℂ] A') (eB : B ≃ₐ[ℂ] B') (hKA : SatisfiesKaplanskyAupetit A B) :
    SatisfiesKaplanskyAupetit A' B' := by
  intro hjac' T' hsurj' hT' a'
  have : RingHomSurjective eB.toRingHom := ⟨eB.surjective⟩
  have hjac : Ring.jacobson B = ⊥ :=
    Module.jacobson_eq_bot_of_injective eB.toRingHom.toSemilinearMap eB.injective hjac'
  let T : A →ₗ[ℂ] B := eB.symm.toLinearMap.comp (T'.comp eA.toLinearMap)
  have hsurj : Function.Surjective T := eB.symm.surjective.comp (hsurj'.comp eA.surjective)
  have hT : T.IsUnitalInvertibilityPreserving :=
    eB.symm.toAlgHom.toLinearMap_isUnitalInvertibilityPreserving.comp
      (hT'.comp eA.toAlgHom.toLinearMap_isUnitalInvertibilityPreserving)
  simpa [T, map_pow] using congrArg eB (hKA hjac T hsurj hT (eA.symm a'))

/-- Invariance of `SatisfiesKaplanskyAupetit` under unital `ℂ`-algebra isomorphisms `A ≃ₐ[ℂ] A'`
and `B ≃ₐ[ℂ] B'`. -/
theorem _root_.AlgEquiv.satisfiesKaplanskyAupetit_congr
    {A : Type u} {B : Type v} {A' : Type*} {B' : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [Ring A'] [Algebra ℂ A'] [Ring B'] [Algebra ℂ B']
    (eA : A ≃ₐ[ℂ] A') (eB : B ≃ₐ[ℂ] B') :
    SatisfiesKaplanskyAupetit A B ↔ SatisfiesKaplanskyAupetit A' B' :=
  ⟨satisfiesKaplanskyAupetit_imp_algEquiv eA eB,
    satisfiesKaplanskyAupetit_imp_algEquiv eA.symm eB.symm⟩

/-- **Universe-polymorphic Kaplansky–Aupetit Conjecture** ((under standard Lean axioms) open `Prop`
following the
`Mathlib` `RiemannHypothesis` pattern, `PaperLib/CONJECTURES.md`): for all unital complex Banach
algebras `A : Type u` and `B : Type v` with `Ring.jacobson B = ⊥`, every surjective unital
invertibility-preserving `ℂ`-linear map `T : A →ₗ[ℂ] B` satisfies `T (a ^ 2) = T a ^ 2`. -/
def KaplanskyAupetitConjectureUniv : Prop :=
  ∀ (A : Type u) (B : Type v)
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    SatisfiesKaplanskyAupetit A B

/-- Definitional unfolding of `KaplanskyAupetitConjectureUniv`. -/
theorem kaplanskyAupetitConjectureUniv_def :
    KaplanskyAupetitConjectureUniv.{u, v} =
      ∀ (A : Type u) (B : Type v)
        [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
        SatisfiesKaplanskyAupetit A B := rfl

/-- Equivalence unfolding of `KaplanskyAupetitConjectureUniv`. -/
@[grind =]
theorem kaplanskyAupetitConjectureUniv_iff :
    KaplanskyAupetitConjectureUniv.{u, v} ↔
      ∀ (A : Type u) (B : Type v)
        [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
        SatisfiesKaplanskyAupetit A B := Iff.rfl

/-- **Kaplansky–Aupetit Conjecture** (canonical universe-`0` open `Prop` statement): every pair of
`Type`-level unital complex Banach algebras `(A, B)` satisfies `SatisfiesKaplanskyAupetit A B`. -/
def KaplanskyAupetitConjecture : Prop :=
  KaplanskyAupetitConjectureUniv.{0, 0}

/-- Definitional unfolding of `KaplanskyAupetitConjecture`. -/
theorem kaplanskyAupetitConjecture_def :
    KaplanskyAupetitConjecture =
      ∀ (A B : Type)
        [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
        SatisfiesKaplanskyAupetit A B := rfl

/-- Equivalence unfolding of `KaplanskyAupetitConjecture`. -/
@[grind =]
theorem kaplanskyAupetitConjecture_iff :
    KaplanskyAupetitConjecture ↔
      ∀ (A B : Type)
        [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
        SatisfiesKaplanskyAupetit A B := Iff.rfl

/-- `KaplanskyAupetitConjectureUniv.{u, v}` at any pair of universe levels `(u, v)` implies the
`Type`-level `KaplanskyAupetitConjecture` via `ULift` Banach-algebra transport. -/
theorem KaplanskyAupetitConjectureUniv.kaplanskyAupetitConjecture
    (h : KaplanskyAupetitConjectureUniv.{u, v}) : KaplanskyAupetitConjecture :=
  fun A B _ _ _ _ _ _ ↦
    (AlgEquiv.satisfiesKaplanskyAupetit_congr
      (ULift.algEquiv (R := ℂ) (A := A) : ULift.{u} A ≃ₐ[ℂ] A)
      (ULift.algEquiv (R := ℂ) (A := B) : ULift.{v} B ≃ₐ[ℂ] B)).mp (h (ULift.{u} A) (ULift.{v} B))

end KaplanskyAupetitConjecture

/-! ### 4. Unconditional Commutative Target Theorems (Jacobson Radical & Semisimple) -/

namespace LinearMap

section CommutativeTarget

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- **Unconditional non-semisimple commutative target theorem**: if `A` is a unital complex Banach
algebra, `B` is a commutative unital complex Banach algebra, and `T : A →ₗ[ℂ] B` is unital and
invertibility-preserving (without assuming continuity or surjectivity), then
`T (a * b) - T a * T b ∈ Ring.jacobson B` for all `a, b : A`. -/
theorem IsUnitalInvertibilityPreserving.sub_mul_mem_jacobson {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) (a b : A) :
    T (a * b) - T a * T b ∈ Ring.jacobson B := by
  rw [TauCeti.Ring.mem_jacobson_iff_forall_algHom_apply_eq_zero]
  intro χ
  have hmul := (χ.toLinearMap_isUnitalInvertibilityPreserving.comp hT).map_mul_complex a b
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hmul
  rw [map_sub χ, map_mul χ, hmul, sub_self]

/-- Under the hypotheses of `sub_mul_mem_jacobson`, `T (a ^ 2) - T a ^ 2 ∈ Ring.jacobson B` for
every `a : A`. -/
theorem IsUnitalInvertibilityPreserving.sub_sq_mem_jacobson {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) (a : A) :
    T (a ^ 2) - T a ^ 2 ∈ Ring.jacobson B := by
  simpa only [sq] using hT.sub_mul_mem_jacobson a a

/-- Bundled algebra homomorphism `A →ₐ[ℂ] B ⧸ Ring.jacobson B` induced modulo the Jacobson radical
by any unital invertibility-preserving `ℂ`-linear map into a commutative unital complex Banach
algebra. -/
def IsUnitalInvertibilityPreserving.toQuotientJacobsonAlgHom {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) : A →ₐ[ℂ] B ⧸ Ring.jacobson B :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ ℂ (Ring.jacobson B)).toLinearMap.comp T)
    (by simp [hT.map_one]) fun a b ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        ← map_mul]
      exact Ideal.Quotient.eq.mpr (hT.sub_mul_mem_jacobson a b)

@[simp, grind =]
theorem IsUnitalInvertibilityPreserving.toQuotientJacobsonAlgHom_apply {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) (a : A) :
    hT.toQuotientJacobsonAlgHom a = Ideal.Quotient.mk (Ring.jacobson B) (T a) := rfl

/-- **Unconditional commutative Jacobson-semisimple theorem**: if `A` is a unital complex Banach
algebra, `B` is a commutative unital complex Banach algebra with `Ring.jacobson B = ⊥`, and
`T : A →ₗ[ℂ] B` is unital and invertibility-preserving (without assuming continuity or
surjectivity), then `T` is multiplicative: `T (a * b) = T a * T b` for all `a, b : A`. -/
theorem IsUnitalInvertibilityPreserving.map_mul_of_jacobson_eq_bot {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) (hjac : Ring.jacobson B = ⊥) (a b : A) :
    T (a * b) = T a * T b := by
  have hmem := hT.sub_mul_mem_jacobson a b
  rw [hjac, Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Bundled algebra homomorphism `A →ₐ[ℂ] B` produced unconditionally when `B` is commutative and
`Ring.jacobson B = ⊥`. -/
def IsUnitalInvertibilityPreserving.toAlgHomOfJacobsonEqBot {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) (hjac : Ring.jacobson B = ⊥) : A →ₐ[ℂ] B :=
  AlgHom.ofLinearMap T hT.map_one (hT.map_mul_of_jacobson_eq_bot hjac)

@[simp, grind =]
theorem IsUnitalInvertibilityPreserving.toAlgHomOfJacobsonEqBot_apply {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) (hjac : Ring.jacobson B = ⊥) (a : A) :
    hT.toAlgHomOfJacobsonEqBot hjac a = T a := rfl

@[simp]
theorem IsUnitalInvertibilityPreserving.toLinearMap_toAlgHomOfJacobsonEqBot {T : A →ₗ[ℂ] B}
    (hT : T.IsUnitalInvertibilityPreserving) (hjac : Ring.jacobson B = ⊥) :
    (hT.toAlgHomOfJacobsonEqBot hjac).toLinearMap = T := rfl

end CommutativeTarget

end LinearMap

section UnconditionalKaplanskyInstances

/-- **Unconditional Kaplansky–Aupetit theorem for commutative targets**: for every unital complex
Banach algebra `A` and every commutative unital complex Banach algebra `B`, the pair `(A, B)`
satisfies `SatisfiesKaplanskyAupetit A B` unconditionally. -/
theorem satisfiesKaplanskyAupetit_of_comm (A B : Type*)
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B] :
    SatisfiesKaplanskyAupetit A B := fun hjac _ _ hT a ↦ by
  rw [sq, hT.map_mul_of_jacobson_eq_bot hjac a a, ← sq]

/-- Positive witness: `(A, ℂ)` satisfies `SatisfiesKaplanskyAupetit` for every unital complex Banach
algebra `A` (`Ring.jacobson ℂ = ⊥`). -/
theorem satisfiesKaplanskyAupetit_complex_right (A : Type*)
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] :
    SatisfiesKaplanskyAupetit A ℂ :=
  satisfiesKaplanskyAupetit_of_comm A ℂ

/-- Positive witness on `[Nontrivial ℂ]` with active Jacobson-semisimplicity `Ring.jacobson ℂ = ⊥`:
`SatisfiesKaplanskyAupetit ℂ ℂ` holds unconditionally. -/
theorem satisfiesKaplanskyAupetit_complex :
    Ring.jacobson ℂ = ⊥ ∧ SatisfiesKaplanskyAupetit ℂ ℂ :=
  ⟨IsSemisimpleRing.jacobson_eq_bot ℂ, satisfiesKaplanskyAupetit_of_comm ℂ ℂ⟩

end UnconditionalKaplanskyInstances

/-! ### 5. Sharpness and Non-Vacuity Witnesses (`M₂(ℂ)` and Dual Numbers `ℂ[ε]/(ε²)`) -/

section MatrixTransposeSharpness

open scoped Matrix.Norms.Operator in
/-- **Noncommutative sharpness witness on `Matrix (Fin 2) (Fin 2) ℂ`** (equipped with its `ℓ^∞`
operator Banach-algebra norm):
1. `Matrix (Fin 2) (Fin 2) ℂ` is a nontrivial complete normed `ℂ`-algebra with
   `Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ) = ⊥`;
2. Matrix transposition `T = (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap` is
   bijective (hence surjective), unital, invertibility-preserving, and a Jordan homomorphism
   satisfying `T (M ^ 2) = T M ^ 2` and `T (M * N + N * M) = T M * T N + T N * T M` for all
   `M, N`;
3. Yet `T` is **not** multiplicative: `∃ M N, T (M * N) ≠ T M * T N`.
Thus Kaplansky–Aupetit cannot be strengthened from Jordan homomorphisms to algebra homomorphisms on
noncommutative Jacobson-semisimple Banach algebras. -/
theorem matrix_fin_two_transpose_isJordan_and_not_map_mul :
    let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap
    Nontrivial (Matrix (Fin 2) (Fin 2) ℂ) ∧
      CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) ∧
      Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ) = ⊥ ∧
      Function.Bijective T ∧
      T.IsUnitalInvertibilityPreserving ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ, T (M ^ 2) = T M ^ 2) ∧
      (∀ M N : Matrix (Fin 2) (Fin 2) ℂ, T (M * N + N * M) = T M * T N + T N * T M) ∧
      ∃ M N : Matrix (Fin 2) (Fin 2) ℂ, T (M * N) ≠ T M * T N := by
  let e := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ
  have h1 : e.toLinearMap 1 = 1 := Matrix.transpose_one
  have hunit : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, IsUnit M → IsUnit (e.toLinearMap M) := by
    rintro M ⟨U, rfl⟩
    exact ⟨⟨(U : Matrix (Fin 2) (Fin 2) ℂ).transpose, (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).transpose,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩, rfl⟩
  have hsq (M : Matrix (Fin 2) (Fin 2) ℂ) : e.toLinearMap (M ^ 2) = e.toLinearMap M ^ 2 :=
    Matrix.transpose_pow M 2
  have hanti :=
    (LinearMap.isJordanHom_iff_map_mul_add_mul h1 (isUnit_iff_ne_zero.mpr two_ne_zero)).mp hsq
  refine ⟨inferInstance, inferInstance, IsSemisimpleRing.jacobson_eq_bot (Matrix (Fin 2) (Fin 2) ℂ),
    e.bijective, ⟨h1, hunit⟩, hsq, hanti, ?_⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨M, N, fun hEq ↦ ?_⟩
  have h10 := congrFun (congrFun hEq 1) 0
  change (M * N) 0 1 = (M.transpose * N.transpose) 1 0 at h10
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, huniv,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Matrix.of_apply, M, N] at h10
  norm_num at h10

end MatrixTransposeSharpness

section DualNumbersRadicalSharpness

/-- The complex dual-number Banach algebra `TrivSqZeroExt ℂ ℂ` (equipped with its `ℓ¹`
Banach-algebra norm) is not Jacobson semisimple: `TrivSqZeroExt.inr 1` is a nonzero element of
`Ring.jacobson (TrivSqZeroExt ℂ ℂ)`. -/
theorem jacobson_trivSqZeroExt_complex_ne_bot :
    TrivSqZeroExt.inr (1 : ℂ) ∈ Ring.jacobson (TrivSqZeroExt ℂ ℂ) ∧
      Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥ := by
  have hmem : TrivSqZeroExt.inr (1 : ℂ) ∈ Ring.jacobson (TrivSqZeroExt ℂ ℂ) := by
    rw [TauCeti.Ring.mem_jacobson_iff_forall_algHom_apply_eq_zero]
    intro φ
    exact sq_eq_zero_iff.mp (by rw [sq, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero])
  refine ⟨hmem, fun hbot ↦ ?_⟩
  rw [hbot, Ideal.mem_bot] at hmem
  have hsnd := congrArg TrivSqZeroExt.snd hmem
  simp at hsnd

/-- Explicit `ℂ`-linear equivalence `(ℂ × ℂ) ≃ₗ[ℂ] TrivSqZeroExt ℂ ℂ` sending `(z, w)` to
`z + (w - z)ε`, with inverse `x ↦ (x.fst, x.fst + x.snd)`. -/
def dualNumberPerturbLinearEquiv : (ℂ × ℂ) ≃ₗ[ℂ] TrivSqZeroExt ℂ ℂ where
  toFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr (p.2 - p.1)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring
  invFun x := (x.fst, x.fst + x.snd)
  left_inv p := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Definitional formula for `dualNumberPerturbLinearEquiv` on `(z, w)`. -/
theorem dualNumberPerturbLinearEquiv_def (p : ℂ × ℂ) :
    dualNumberPerturbLinearEquiv p = TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr (p.2 - p.1) := rfl

@[simp, grind =]
theorem dualNumberPerturbLinearEquiv_apply (p : ℂ × ℂ) :
    dualNumberPerturbLinearEquiv p = TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr (p.2 - p.1) := rfl

@[simp, grind =]
theorem dualNumberPerturbLinearEquiv_symm_apply (x : TrivSqZeroExt ℂ ℂ) :
    dualNumberPerturbLinearEquiv.symm x = (x.fst, x.fst + x.snd) := rfl

/-- **Semisimplicity sharpness counterexample**: between the nontrivial commutative unital complex
Banach algebras `ℂ × ℂ` and `TrivSqZeroExt ℂ ℂ` (where `Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥`),
`dualNumberPerturbLinearEquiv.toLinearMap` is bijective (hence surjective), unital, and
invertibility-preserving, yet fails `T (a ^ 2) = T a ^ 2` at `a = (0, 1)`. Thus the hypothesis
`Ring.jacobson B = ⊥` in `SatisfiesKaplanskyAupetit` cannot be dropped even for commutative
targets. -/
theorem exists_bijective_isUnitalInvertibilityPreserving_not_map_sq_trivSqZeroExt :
    let T : (ℂ × ℂ) →ₗ[ℂ] TrivSqZeroExt ℂ ℂ := dualNumberPerturbLinearEquiv.toLinearMap
    Nontrivial (ℂ × ℂ) ∧
      Nontrivial (TrivSqZeroExt ℂ ℂ) ∧
      CompleteSpace (TrivSqZeroExt ℂ ℂ) ∧
      Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥ ∧
      Function.Bijective T ∧
      T.IsUnitalInvertibilityPreserving ∧
      ∃ a : ℂ × ℂ, T (a ^ 2) ≠ T a ^ 2 := by
  let T : (ℂ × ℂ) →ₗ[ℂ] TrivSqZeroExt ℂ ℂ := dualNumberPerturbLinearEquiv.toLinearMap
  have h1 : T 1 = 1 := by ext <;> simp [T]
  have hunit : ∀ u : ℂ × ℂ, IsUnit u → IsUnit (T u) := by
    intro u hu
    have hz : u.1 ≠ 0 := isUnit_iff_ne_zero.mp (Prod.isUnit_iff.mp hu).1
    let d : ℂ := u.2 - u.1
    let inv : TrivSqZeroExt ℂ ℂ :=
      TrivSqZeroExt.inl u.1⁻¹ + TrivSqZeroExt.inr (-(u.1⁻¹ * (u.1⁻¹ * d)))
    have hTu : T u = TrivSqZeroExt.inl u.1 + TrivSqZeroExt.inr d := rfl
    have hmul : (TrivSqZeroExt.inl u.1 + TrivSqZeroExt.inr d) * inv = 1 := by
      rw [add_mul, mul_add, mul_add, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr,
        TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr, add_zero, mul_inv_cancel₀ hz,
        TrivSqZeroExt.inl_one, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_assoc, ← TrivSqZeroExt.inr_add]
      have hzero : u.1 * -(u.1⁻¹ * (u.1⁻¹ * d)) + d * u.1⁻¹ = 0 := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hz, one_mul, mul_comm d, neg_add_cancel]
      rw [hzero, TrivSqZeroExt.inr_zero, add_zero]
    exact ⟨⟨T u, inv, hTu ▸ hmul, mul_comm inv (T u) ▸ hTu ▸ hmul⟩, rfl⟩
  refine ⟨inferInstance, inferInstance, inferInstance, jacobson_trivSqZeroExt_complex_ne_bot.2,
    dualNumberPerturbLinearEquiv.bijective, ⟨h1, hunit⟩, ((0 : ℂ), (1 : ℂ)), fun hEq ↦ ?_⟩
  have hsnd := congrArg TrivSqZeroExt.snd hEq
  rw [show ((0 : ℂ), (1 : ℂ)) ^ 2 = ((0 : ℂ), (1 : ℂ)) by ext <;> norm_num] at hsnd
  have hlhs : (T (0, 1)).snd = 1 := by simp [T]
  have hrhs : ((T (0, 1)) ^ 2).snd = 0 := by
    rw [show T (0, 1) = TrivSqZeroExt.inr (1 : ℂ) by ext <;> simp [T],
      sq, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.snd_zero]
  rw [hlhs, hrhs] at hsnd
  exact one_ne_zero hsnd

end DualNumbersRadicalSharpness
