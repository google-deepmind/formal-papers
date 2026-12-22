module

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.RegularSequence.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.Computability.RegularSequence.Closure
import PaperLib.Computability.RegularSequence.Convolution

/-!
# `k`-Regular Sequences: Compatibility Facade over `PaperLib.Computability.IsKRegular`

This module provides the `Computability.IsRegularSequence` compatibility interface backed directly
by the canonical predicate `PaperLib.Computability.IsKRegular` from
`PaperLib.Computability.RegularSequence.Basic`.

All definitions and theorems delegate directly to the canonical `PaperLib.Computability.IsKRegular`
API across `PaperLib.Computability.RegularSequence.Basic`,
`PaperLib.Computability.RegularSequence.Closure`, and
`PaperLib.Computability.RegularSequence.Convolution`:
- `Computability.IsRegularSequence k R a` is a transparent abbreviation for
  `PaperLib.Computability.IsKRegular R k a`, bridged by
  `PaperLib.Computability.isKRegular_iff_isRegularSequence`.
- Semiring-general functoriality and base constructions (`isRegularSequence_iff`,
  `isRegularSequence_iff_exists_finset_subset`, `isRegularSequence_one`, `isRegularSequence_const`,
  `isRegularSequence_zero`, `IsRegularSequence.of_isAutomatic`, `isRegularSequence_of_finite_ne`,
  `IsRegularSequence.comp_semilinear`, `IsRegularSequence.comp_linearMap`,
  `IsRegularSequence.map_ringHom`, `IsRegularSequence.neg`, `IsRegularSequence.const_smul`).
- Noetherian criteria, algebraic closure, radix-power invariance, shifts, affine decimations, and
  finite index modifications (`isRegularSequence_of_kernel_subset_fg`,
  `isRegularSequence_iff_exists_fg_kernel_subset`, `isRegularSequence_iff_exists_fg_invariant`,
  `IsRegularSequence.add`, `IsRegularSequence.sub`, `IsRegularSequence.finset_sum`,
  `isRegularSequence_pow_iff`, `IsRegularSequence.comp_add_one`,
  `IsRegularSequence.comp_add_right`, `IsRegularSequence.comp_add_left`,
  `IsRegularSequence.comp_mul_add`, `IsRegularSequence.comp_mul_left`,
  `IsRegularSequence.comp_mul_right`, `IsRegularSequence.shiftRightPad`,
  `isRegularSequence_shiftRightPad_iff`, `IsRegularSequence.of_finite_ne`,
  `isRegularSequence_congr_of_finite_ne`, `isRegularSequence_congr_of_eventually_eq`,
  `IsRegularSequence.comp_sub`, `isRegularSequence_comp_sub_iff`,
  `isRegularSequence_comp_add_right_iff`, `isRegularSequence_comp_add_left_iff`).
- Non-automatic witness (`isRegularSequence_natCastIntSeq`, `not_isAutomatic_natCastIntSeq`).

## Main declarations

- `Computability.IsRegularSequence`: compatibility abbreviation for
  `PaperLib.Computability.IsKRegular`.
- `PaperLib.Computability.isKRegular_iff_isRegularSequence`: definitional equivalence between
  `PaperLib.Computability.IsKRegular` and `Computability.IsRegularSequence`.

## References

* Antoine Renard, Michel Rigo, Markus A. Whiteland, *q-Parikh matrices and q-deformed binomial
  coefficients of words*, arXiv:2402.05657 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

open TauCeti

/-! ### Definition and semiring-general properties -/

section Definition

/-- A sequence `a : ℕ → M` with values in an `R`-module `M` is **`k`-regular** over `R` if its
`k`-kernel `TauCeti.kernel k a` spans a finitely generated `R`-submodule of `ℕ → M`.

This is a transparent compatibility abbreviation for `PaperLib.Computability.IsKRegular R k a`. -/
abbrev IsRegularSequence (k : ℕ) (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (a : ℕ → M) : Prop :=
  PaperLib.Computability.IsKRegular R k a

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Definitional unfolding of `IsRegularSequence`. -/
theorem isRegularSequence_iff {k : ℕ} {a : ℕ → M} :
    IsRegularSequence k R a ↔ (Submodule.span R (kernel k a)).FG :=
  Iff.rfl

/-- A sequence `a : ℕ → M` is `k`-regular over `R` if and only if some finite subset `s` of
`kernel k a` already spans `Submodule.span R (kernel k a)`. -/
theorem isRegularSequence_iff_exists_finset_subset {k : ℕ} {a : ℕ → M} :
    IsRegularSequence k R a ↔
      ∃ s : Finset (ℕ → M), (s : Set (ℕ → M)) ⊆ kernel k a ∧
        Submodule.span R (kernel k a) = Submodule.span R (s : Set (ℕ → M)) :=
  PaperLib.Computability.isKRegular_iff_exists_finset_subset

/-- In base `1`, every sequence `a : ℕ → M` is `1`-regular over `R`, since its `1`-kernel is `{a}`.
-/
theorem isRegularSequence_one (a : ℕ → M) : IsRegularSequence 1 R a :=
  PaperLib.Computability.isKRegular_of_le_one le_rfl a

/-- Any constant sequence `n ↦ c` is `k`-regular over `R` for every `k : ℕ`. -/
theorem isRegularSequence_const (k : ℕ) (c : M) :
    IsRegularSequence k R fun _ : ℕ ↦ c :=
  PaperLib.Computability.isKRegular_const k c

/-- The zero sequence is `k`-regular over `R` for every `k : ℕ`. -/
theorem isRegularSequence_zero (k : ℕ) : IsRegularSequence k R (0 : ℕ → M) :=
  PaperLib.Computability.isKRegular_zero k

/-- Every `k`-automatic sequence (`[NeZero k]`) taking values in `M` is `k`-regular over every
semiring `R` for which `M` is an `R`-module. -/
theorem IsRegularSequence.of_isAutomatic {k : ℕ} [NeZero k] {a : ℕ → M} (ha : IsAutomatic k a) :
    IsRegularSequence k R a :=
  PaperLib.Computability.IsAutomatic.isKRegular ha

/-- Every sequence agreeing with a constant outside a finite index set is `k`-regular over `R`
in every nonzero base `k`. -/
theorem isRegularSequence_of_finite_ne {k : ℕ} [NeZero k] (c : M) {a : ℕ → M}
    (hfin : {n : ℕ | a n ≠ c}.Finite) : IsRegularSequence k R a := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.isKRegular_of_finite_ne c hfin

end Definition

/-! ### Semilinear functoriality and non-Noetherian operations -/

section Functorial

variable {k : ℕ} {R S M P : Type*} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module S P]

/-- Post-composing a `k`-regular sequence `a : ℕ → M` with a semilinear map `f : M →ₛₗ[σ] P`
along any ring homomorphism `σ : R →+* S` yields a `k`-regular sequence over `S`. -/
theorem IsRegularSequence.comp_semilinear {σ : R →+* S} (f : M →ₛₗ[σ] P) {a : ℕ → M}
    (ha : IsRegularSequence k R a) : IsRegularSequence k S fun n ↦ f (a n) :=
  PaperLib.Computability.IsKRegular.comp_semilinear ha f

/-- Post-composing a `k`-regular sequence over `R` with an `R`-linear map preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_linearMap {P' : Type*} [AddCommMonoid P'] [Module R P']
    (f : M →ₗ[R] P') {a : ℕ → M} (ha : IsRegularSequence k R a) :
    IsRegularSequence k R fun n ↦ f (a n) :=
  PaperLib.Computability.IsKRegular.comp_semilinear ha f

/-- Pushing a `k`-regular sequence `a : ℕ → R` forward along a ring homomorphism `φ : R →+* S`
yields a `k`-regular sequence over `S`. -/
theorem IsRegularSequence.map_ringHom (φ : R →+* S) {a : ℕ → R}
    (ha : IsRegularSequence k R a) : IsRegularSequence k S fun n ↦ φ (a n) :=
  PaperLib.Computability.IsKRegular.map_ringHom ha φ

end Functorial

section RingOperations

variable {k : ℕ} {R M : Type*}

/-- Negating a `k`-regular sequence over a ring preserves `k`-regularity. -/
theorem IsRegularSequence.neg [Ring R] [AddCommGroup M] [Module R M] {a : ℕ → M}
    (ha : IsRegularSequence k R a) : IsRegularSequence k R fun n ↦ -a n :=
  PaperLib.Computability.IsKRegular.neg ha

/-- Scaling a `k`-regular sequence over a commutative semiring preserves `k`-regularity. -/
theorem IsRegularSequence.const_smul [CommSemiring R] [AddCommMonoid M] [Module R M] (c : R)
    {a : ℕ → M} (ha : IsRegularSequence k R a) : IsRegularSequence k R fun n ↦ c • a n :=
  PaperLib.Computability.IsKRegular.smul ha c

end RingOperations

/-! ### Noetherian criteria and algebraic closure -/

section Noetherian

variable {k : ℕ} {R M : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Over a Noetherian ring `R`, any sequence whose `k`-kernel lies inside a finitely generated
`R`-submodule of `ℕ → M` is `k`-regular. -/
theorem isRegularSequence_of_kernel_subset_fg {a : ℕ → M} {N : Submodule R (ℕ → M)}
    (hN : N.FG) (hsub : kernel k a ⊆ N) : IsRegularSequence k R a :=
  PaperLib.Computability.isKRegular_of_kernel_subset_fg hN hsub

/-- Over a Noetherian ring `R`, `a : ℕ → M` is `k`-regular if and only if its `k`-kernel is
contained in some finitely generated `R`-submodule of `ℕ → M`. -/
theorem isRegularSequence_iff_exists_fg_kernel_subset {a : ℕ → M} :
    IsRegularSequence k R a ↔
      ∃ N : Submodule R (ℕ → M), N.FG ∧ kernel k a ⊆ N :=
  PaperLib.Computability.isKRegular_iff_exists_fg_kernel_subset

/-- Over a Noetherian ring `R`, `a : ℕ → M` is `k`-regular if and only if it belongs to a
finitely generated `R`-submodule `N` of `ℕ → M` closed under all decimation maps
`b ↦ (n ↦ b (k * n + d))` (`d < k`). -/
theorem isRegularSequence_iff_exists_fg_invariant {a : ℕ → M} :
    IsRegularSequence k R a ↔
      ∃ N : Submodule R (ℕ → M), N.FG ∧ a ∈ N ∧
        ∀ b ∈ N, ∀ d < k, (fun n ↦ b (k * n + d)) ∈ N :=
  PaperLib.Computability.isKRegular_iff_exists_submodule_fg

/-- Over a Noetherian ring `R`, the pointwise sum of two `k`-regular sequences is `k`-regular. -/
theorem IsRegularSequence.add {a b : ℕ → M} (ha : IsRegularSequence k R a)
    (hb : IsRegularSequence k R b) : IsRegularSequence k R (a + b) :=
  PaperLib.Computability.IsKRegular.add_of_isNoetherianRing ha hb

/-- Over a Noetherian ring `R`, the pointwise difference of two `k`-regular sequences is
`k`-regular. -/
theorem IsRegularSequence.sub {a b : ℕ → M} (ha : IsRegularSequence k R a)
    (hb : IsRegularSequence k R b) : IsRegularSequence k R (a - b) :=
  PaperLib.Computability.IsKRegular.sub_of_isNoetherianRing ha hb

/-- Over a Noetherian ring `R`, any finite pointwise sum of `k`-regular sequences is `k`-regular.
-/
theorem IsRegularSequence.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → M)
    (hf : ∀ i ∈ s, IsRegularSequence k R (f i)) :
    IsRegularSequence k R (∑ i ∈ s, f i) :=
  PaperLib.Computability.IsKRegular.finset_sum_of_isNoetherianRing s hf

/-- Over a Noetherian ring `R`, a sequence `a : ℕ → M` is `k ^ m`-regular if and only if it is
`k`-regular (`[NeZero k]`, `0 < m`). -/
theorem isRegularSequence_pow_iff {k m : ℕ} [NeZero k] (hm : 0 < m) {a : ℕ → M} :
    IsRegularSequence (k ^ m) R a ↔ IsRegularSequence k R a :=
  PaperLib.Computability.isKRegular_pow_iff hm

end Noetherian

/-! ### Shifts, affine decimations, and finite modifications -/

section ShiftsAndDecimations

variable {k : ℕ} {R M : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Shifting a `k`-regular sequence forward by `1` preserves `k`-regularity. -/
theorem IsRegularSequence.comp_add_one {a : ℕ → M} (ha : IsRegularSequence k R a) :
    IsRegularSequence k R fun n ↦ a (n + 1) :=
  PaperLib.Computability.IsKRegular.comp_add_one_of_isNoetherianRing ha

/-- Shifting a `k`-regular sequence forward by `c` preserves `k`-regularity. -/
theorem IsRegularSequence.comp_add_right {a : ℕ → M} (ha : IsRegularSequence k R a) (c : ℕ) :
    IsRegularSequence k R fun n ↦ a (n + c) :=
  PaperLib.Computability.IsKRegular.comp_add_of_isNoetherianRing ha c

/-- Left-added index translation `n ↦ a (c + n)` preserves `k`-regularity. -/
theorem IsRegularSequence.comp_add_left {a : ℕ → M} (ha : IsRegularSequence k R a) (c : ℕ) :
    IsRegularSequence k R fun n ↦ a (c + n) :=
  PaperLib.Computability.IsKRegular.comp_add_left_of_isNoetherianRing ha c

/-- Precomposing a `k`-regular sequence with any affine map `n ↦ m * n + c` preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_mul_add {a : ℕ → M} (ha : IsRegularSequence k R a) (m c : ℕ) :
    IsRegularSequence k R fun n ↦ a (m * n + c) :=
  PaperLib.Computability.IsKRegular.comp_mul_add_of_isNoetherianRing ha m c

/-- Precomposing a `k`-regular sequence with left multiplication `n ↦ m * n` preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_mul_left {a : ℕ → M} (ha : IsRegularSequence k R a) (m : ℕ) :
    IsRegularSequence k R fun n ↦ a (m * n) :=
  PaperLib.Computability.IsKRegular.comp_mul_left ha m

/-- Precomposing a `k`-regular sequence with right multiplication `n ↦ n * m` preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_mul_right {a : ℕ → M} (ha : IsRegularSequence k R a) (m : ℕ) :
    IsRegularSequence k R fun n ↦ a (n * m) :=
  PaperLib.Computability.IsKRegular.comp_mul_right ha m

/-- Right-shifting and padding a `k`-regular sequence by `c` positions preserves `k`-regularity
in every nonzero base `k`. -/
theorem IsRegularSequence.shiftRightPad [NeZero k] {a : ℕ → M} (ha : IsRegularSequence k R a)
    (c : ℕ) (x₀ : M) : IsRegularSequence k R (TauCeti.shiftRightPad c x₀ a) := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.IsKRegular.shiftRightPad c x₀ ha

/-- In every nonzero base `k`, `shiftRightPad c x₀ a` is `k`-regular if and only if `a` is
`k`-regular. -/
@[simp]
theorem isRegularSequence_shiftRightPad_iff [NeZero k] (c : ℕ) (x₀ : M) {a : ℕ → M} :
    IsRegularSequence k R (shiftRightPad c x₀ a) ↔ IsRegularSequence k R a := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.isKRegular_shiftRightPad_iff c x₀

/-- Modifying a `k`-regular sequence on a finite set of indices preserves `k`-regularity in every
nonzero base `k`. -/
theorem IsRegularSequence.of_finite_ne [NeZero k] {a b : ℕ → M} (ha : IsRegularSequence k R a)
    (hfin : {n : ℕ | a n ≠ b n}.Finite) : IsRegularSequence k R b := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.IsKRegular.of_finite_ne ha hfin

/-- Two sequences differing at only finitely many indices are `k`-regular simultaneously in every
nonzero base `k`. -/
theorem isRegularSequence_congr_of_finite_ne [NeZero k] {a b : ℕ → M}
    (hfin : {n : ℕ | a n ≠ b n}.Finite) :
    IsRegularSequence k R a ↔ IsRegularSequence k R b := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.isKRegular_congr_of_finite_ne hfin

/-- Eventually equal sequences are `k`-regular simultaneously in every nonzero base `k`. -/
theorem isRegularSequence_congr_of_eventually_eq [NeZero k] {N : ℕ} {a b : ℕ → M}
    (heq : ∀ n, N ≤ n → a n = b n) :
    IsRegularSequence k R a ↔ IsRegularSequence k R b := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.isKRegular_congr_of_eventually_eq N heq

/-- Precomposing a `k`-regular sequence with truncating subtraction `n ↦ n - c` preserves
`k`-regularity in every nonzero base `k`. -/
theorem IsRegularSequence.comp_sub [NeZero k] {a : ℕ → M} (ha : IsRegularSequence k R a)
    (c : ℕ) : IsRegularSequence k R fun n ↦ a (n - c) := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.IsKRegular.comp_sub ha c

/-- In every nonzero base `k`, `n ↦ a (n - c)` is `k`-regular if and only if `a` is `k`-regular.
-/
@[simp]
theorem isRegularSequence_comp_sub_iff [NeZero k] (c : ℕ) {a : ℕ → M} :
    IsRegularSequence k R (fun n ↦ a (n - c)) ↔ IsRegularSequence k R a := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.isKRegular_comp_sub_iff c

/-- In every nonzero base `k`, `n ↦ a (n + c)` is `k`-regular if and only if `a` is `k`-regular.
-/
@[simp]
theorem isRegularSequence_comp_add_right_iff [NeZero k] (c : ℕ) {a : ℕ → M} :
    IsRegularSequence k R (fun n ↦ a (n + c)) ↔ IsRegularSequence k R a := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.isKRegular_comp_add_iff c

/-- In every nonzero base `k`, `n ↦ a (c + n)` is `k`-regular if and only if `a` is `k`-regular.
-/
@[simp]
theorem isRegularSequence_comp_add_left_iff [NeZero k] (c : ℕ) {a : ℕ → M} :
    IsRegularSequence k R (fun n ↦ a (c + n)) ↔ IsRegularSequence k R a := by
  have _ := NeZero.ne k
  exact PaperLib.Computability.isKRegular_comp_add_left_iff c

end ShiftsAndDecimations

/-! ### Non-automatic witness -/

section Witnesses

/-- The integer sequence `n ↦ (n : ℤ)` is `k`-regular over `ℤ` for every `k : ℕ`: its `k`-kernel
lies inside the `ℤ`-span of `n ↦ (n : ℤ)` and the constant sequence `1`. -/
theorem isRegularSequence_natCastIntSeq (k : ℕ) :
    IsRegularSequence k ℤ fun n : ℕ ↦ (n : ℤ) :=
  PaperLib.Computability.isKRegular_natCast_int k

/-- The sequence `n ↦ (n : ℤ)` has infinite range and is therefore not `k`-automatic in any
nonzero base `k`, showing that `k`-regular sequences strictly extend `k`-automatic sequences. -/
theorem not_isAutomatic_natCastIntSeq (k : ℕ) [NeZero k] :
    ¬ IsAutomatic k fun n : ℕ ↦ (n : ℤ) :=
  PaperLib.Computability.not_isAutomatic_natCast_int

end Witnesses

end Computability

section Bridge

open Computability (IsRegularSequence)

namespace PaperLib.Computability

/-- Equivalence between `PaperLib.Computability.IsKRegular` and
`Computability.IsRegularSequence`. -/
theorem isKRegular_iff_isRegularSequence {R : Type*} [Semiring R] {k : ℕ} {M : Type*}
    [AddCommMonoid M] [Module R M] {s : ℕ → M} :
    IsKRegular R k s ↔ IsRegularSequence k R s :=
  Iff.rfl

end PaperLib.Computability

end Bridge
