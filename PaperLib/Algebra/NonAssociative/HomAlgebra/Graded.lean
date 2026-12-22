/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.HomAlgebra.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Tactic.Ring

/-!
# $\mathbb{Z}$-Graded Hom-Algebras and Multiplicativity Criteria

This module develops the theory of $\mathbb{Z}$-graded Hom-algebras over arbitrary commutative
rings and establishes coordinate-free and basis-level criteria for multiplicativity under
homogeneous twisting endomorphisms. Given an internal direct-sum decomposition of an `R`-module
`A` into submodules `ℳ : ℤ → Submodule R A`, a bilinear product `B : A →ₗ[R] A →ₗ[R] A` is
$\mathbb{Z}$-graded if `B (ℳ m) (ℳ n) ⊆ ℳ (m + n)`, and a twisting map `α : Module.End R A` is
homogeneous of degree `k : ℤ` if `α (ℳ m) ⊆ ℳ (m + k)`. Comparing the homogeneous target pieces
`ℳ (m + n + 2 * k)` and `ℳ (m + n + k)` yields a sharp degree dichotomy between even twists
(`k = 0`) and nonzero-degree twists (`k ≠ 0`), complete characterizations of multiplicativity and
non-multiplicativity, structure-constant criteria in a rank-one homogeneous $\mathbb{Z}$-basis,
and a concrete non-abelian $\mathbb{Z}$-graded multiplicative Hom-Lie witness of twist degree
`k = 1` on `R × R`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `HomBracket.IsGradedBracket`, `HomBracket.RespectsGrading`, `HomBracket.IsHomogeneousOp`,
  `HomBracket.IsEvenOp`: $\mathbb{Z}$-graded bilinear brackets, grading-preserving operators,
  degree-`d` homogeneous endomorphisms (with closure under composition, zero, identity, addition,
  and scalar multiplication), and degree-`0` even endomorphisms.
- `HomBracket.bracketKer`: the zero locus `{(x, y) : B x y = 0}` of a bilinear product in `A × A`.
- `HomBracket.basisPiece`: the rank-one $\mathbb{Z}$-graded submodule family `m ↦ R ∙ (b m)`
  induced by a homogeneous $\mathbb{Z}$-basis `b : Module.Basis ℤ R A`.
- `HomBracket.twoTermGrading`, `HomBracket.shiftLieBracket`, `HomBracket.shiftTwist`: concrete
  two-dimensional $\mathbb{Z}$-graded alternating multiplicative Hom-Lie witness of degree `1` on
  `R × R`.

## Main results

- `HomBracket.IsHomogeneousOp.respectsGrading`,
  `HomBracket.bracketKer_inter_ker_twist_subset_multPairs`: homogeneous operators respect the
  grading, and pairs in `bracketKer B` with at least one coordinate in `ker α` lie in
  `HomBracket.multPairs B α`.
- `HomBracket.bracket_twist_mem`, `HomBracket.twist_bracket_mem`,
  `HomBracket.graded_inf_eq_bot_of_ne_zero`, `HomBracket.graded_inf_ite`: graded target inclusions
  into `ℳ (m + n + 2 * k)` and `ℳ (m + n + k)` and disjointness of distinct graded pieces.
- `HomBracket.isMultiplicative_iff_graded`, `HomBracket.not_isMultiplicative_iff_graded`,
  `HomBracket.isMultiplicative_iff_prod_subset_multPairs`,
  `HomBracket.not_isMultiplicative_iff_ssubset_graded`,
  `HomBracket.not_isMultiplicative_iff_diff_nonempty_graded`: reduction of multiplicativity and
  strict-inclusion characterizations to homogeneous components.
- `HomBracket.isMultiplicative_graded_dichotomy`,
  `HomBracket.isMultiplicative_iff_of_deg_ne_zero`,
  `HomBracket.isMultiplicative_iff_image2_eq_zero_of_deg_ne_zero`,
  `HomBracket.isMultiplicative_iff_range_ker_of_deg_ne_zero`,
  `HomBracket.not_isMultiplicative_iff_of_deg_ne_zero`,
  `HomBracket.isMultiplicative_tfae_of_deg_ne_zero`: the `k = 0` versus `k ≠ 0` degree dichotomy
  and four-way `List.TFAE` equivalence for nonzero-degree homogeneous twists.
- `HomBracket.instDecompositionBasisPiece`, `HomBracket.bracket_twist_basis`,
  `HomBracket.twist_bracket_basis`, `HomBracket.isMultiplicative_iff_basis`,
  `HomBracket.isMultiplicative_of_basis_iff_of_ne_zero`,
  `HomBracket.isMultiplicative_of_basis_iff_of_ne_zero_noZeroDivisors`,
  `HomBracket.isMultiplicative_of_basis_iff_of_zero`,
  `HomBracket.isMultiplicative_of_basis_iff_sub_eq_zero_of_zero`,
  `HomBracket.isMultiplicative_of_basis_iff_of_zero_noZeroDivisors`: rank-one homogeneous
  $\mathbb{Z}$-basis decomposition and scalar multiplicativity equations over commutative rings
  and domains.
- `HomBracket.eq_zero_of_isMultiplicative_of_surjective_of_deg_ne_zero`,
  `HomBracket.shiftLieBracket_shiftTwist_nonannihilating`: full bracket annihilation for
  surjective nonzero-degree twists versus the non-surjective two-dimensional witness with
  `B (α e₀) e₀ = e₁ ≠ 0`.

## References

- J. T. Hartwig, D. Larsson, and S. D. Silvestrov, *Deformations of Lie algebras using
  $\sigma$-derivations*, J. Algebra **295** (2006), no. 2, 314–361.
- A. Makhlouf and S. D. Silvestrov, *Hom-algebra structures*, J. Gen. Lie Theory Appl. **2**
  (2008), no. 2, 51–64.
- D. Yau, *Hom-algebras and homology*, J. Lie Theory **19** (2009), no. 2, 409–421.
* Ismail Laraiedh, Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and $q$-deformed
  $W(2,2)$ algebras*, arXiv:2304.00662 (2023) (source licensed under CC BY 4.0).

## Tags

Hom-algebra, Hom-Lie algebra, Z-graded module, multiplicativity, homogeneous operator
-/

public section

open scoped DirectSum

universe u v

namespace HomBracket

/-! ### $\mathbb{Z}$-graded brackets and homogeneous operators -/

section GradedDefs

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear product `B : A →ₗ[R] A →ₗ[R] A` is $\mathbb{Z}$-graded with respect to an
indexed family of submodules `ℳ : ℤ → Submodule R A` if `B x y ∈ ℳ (m + n)` whenever `x ∈ ℳ m`
and `y ∈ ℳ n`. -/
class IsGradedBracket (ℳ : ℤ → Submodule R A) (B : A →ₗ[R] A →ₗ[R] A) : Prop where
  /-- Degree additivity `x ∈ ℳ m → y ∈ ℳ n → B x y ∈ ℳ (m + n)` of the bilinear product. -/
  bracket_mem : ∀ {m n : ℤ} {x y : A}, x ∈ ℳ m → y ∈ ℳ n → B x y ∈ ℳ (m + n)

/-- Characterization of `HomBracket.IsGradedBracket`. -/
theorem isGradedBracket_iff {ℳ : ℤ → Submodule R A} {B : A →ₗ[R] A →ₗ[R] A} :
    IsGradedBracket ℳ B ↔ ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B x y ∈ ℳ (m + n) :=
  ⟨fun h _ _ _ hx _ hy ↦ h.bracket_mem hx hy, fun h ↦ ⟨fun hx hy ↦ h _ _ _ hx _ hy⟩⟩

/-- Propositional equality unfolding `HomBracket.IsGradedBracket`. -/
theorem isGradedBracket_def (ℳ : ℤ → Submodule R A) (B : A →ₗ[R] A →ₗ[R] A) :
    IsGradedBracket ℳ B = ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B x y ∈ ℳ (m + n) :=
  propext isGradedBracket_iff

/-- The zero `R`-bilinear map is $\mathbb{Z}$-graded for any family of submodules `ℳ`. -/
instance instIsGradedBracketZero (ℳ : ℤ → Submodule R A) :
    IsGradedBracket ℳ (0 : A →ₗ[R] A →ₗ[R] A) where
  bracket_mem _ _ := by simp

/-- An `R`-linear endomorphism `T : Module.End R A` respects the $\mathbb{Z}$-grading `ℳ` if every
graded piece `ℳ i` is mapped into some graded piece `ℳ j`. -/
@[expose]
def RespectsGrading (ℳ : ℤ → Submodule R A) (T : Module.End R A) : Prop :=
  ∀ i : ℤ, ∃ j : ℤ, ∀ x ∈ ℳ i, T x ∈ ℳ j

/-- Propositional equality unfolding `HomBracket.RespectsGrading`. -/
theorem respectsGrading_def (ℳ : ℤ → Submodule R A) (T : Module.End R A) :
    RespectsGrading ℳ T = ∀ i : ℤ, ∃ j : ℤ, ∀ x ∈ ℳ i, T x ∈ ℳ j := rfl

/-- Characterization of `HomBracket.RespectsGrading`. -/
theorem respectsGrading_iff {ℳ : ℤ → Submodule R A} {T : Module.End R A} :
    RespectsGrading ℳ T ↔ ∀ i : ℤ, ∃ j : ℤ, ∀ x ∈ ℳ i, T x ∈ ℳ j := Iff.rfl

/-- An `R`-linear endomorphism `T : Module.End R A` is homogeneous of degree `d : ℤ` with respect
to `ℳ : ℤ → Submodule R A` if `T` maps `ℳ m` into `ℳ (m + d)` for every `m : ℤ`. -/
class IsHomogeneousOp (ℳ : ℤ → Submodule R A) (T : Module.End R A) (d : ℤ) : Prop where
  /-- Degree-shift condition `x ∈ ℳ m → T x ∈ ℳ (m + d)`. -/
  map_mem : ∀ {m : ℤ} {x : A}, x ∈ ℳ m → T x ∈ ℳ (m + d)

/-- Characterization of `HomBracket.IsHomogeneousOp`. -/
theorem isHomogeneousOp_iff {ℳ : ℤ → Submodule R A} {T : Module.End R A} {d : ℤ} :
    IsHomogeneousOp ℳ T d ↔ ∀ m : ℤ, ∀ x ∈ ℳ m, T x ∈ ℳ (m + d) :=
  ⟨fun h _ _ hx ↦ h.map_mem hx, fun h ↦ ⟨fun hx ↦ h _ _ hx⟩⟩

/-- Propositional equality unfolding `HomBracket.IsHomogeneousOp`. -/
theorem isHomogeneousOp_def (ℳ : ℤ → Submodule R A) (T : Module.End R A) (d : ℤ) :
    IsHomogeneousOp ℳ T d = ∀ m : ℤ, ∀ x ∈ ℳ m, T x ∈ ℳ (m + d) :=
  propext isHomogeneousOp_iff

/-- Every homogeneous operator of degree `d` respects the $\mathbb{Z}$-grading `ℳ`. -/
theorem IsHomogeneousOp.respectsGrading {ℳ : ℤ → Submodule R A} {T : Module.End R A} {d : ℤ}
    (h : IsHomogeneousOp ℳ T d) : RespectsGrading ℳ T :=
  fun i ↦ ⟨i + d, fun _ hx ↦ h.map_mem hx⟩

/-- Composition of homogeneous operators adds their degrees: if `S` has degree `d₁` and `T` has
degree `d₂`, then `S.comp T` has degree `d₁ + d₂`. -/
theorem IsHomogeneousOp.comp {ℳ : ℤ → Submodule R A} {S T : Module.End R A} {d₁ d₂ : ℤ}
    (hS : IsHomogeneousOp ℳ S d₁) (hT : IsHomogeneousOp ℳ T d₂) :
    IsHomogeneousOp ℳ (S.comp T) (d₁ + d₂) where
  map_mem {m x} hx := by
    have hST : S (T x) ∈ ℳ (m + d₂ + d₁) := hS.map_mem (hT.map_mem hx)
    have heq : m + d₂ + d₁ = m + (d₁ + d₂) := by omega
    simpa only [LinearMap.comp_apply, heq] using hST

/-- The zero endomorphism is homogeneous of every integer degree `d`. -/
theorem IsHomogeneousOp.zero (ℳ : ℤ → Submodule R A) (d : ℤ) :
    IsHomogeneousOp ℳ (0 : Module.End R A) d where
  map_mem _ := by simp

attribute [instance] IsHomogeneousOp.zero

/-- The identity endomorphism is homogeneous of degree `0`. -/
theorem IsHomogeneousOp.id (ℳ : ℤ → Submodule R A) :
    IsHomogeneousOp ℳ (LinearMap.id : Module.End R A) 0 where
  map_mem hx := by simpa using hx

attribute [instance] IsHomogeneousOp.id

/-- The sum of two homogeneous operators of the same degree `d` is homogeneous of degree `d`. -/
theorem IsHomogeneousOp.add {ℳ : ℤ → Submodule R A} {S T : Module.End R A} {d : ℤ}
    (hS : IsHomogeneousOp ℳ S d) (hT : IsHomogeneousOp ℳ T d) :
    IsHomogeneousOp ℳ (S + T) d where
  map_mem hx := (ℳ _).add_mem (hS.map_mem hx) (hT.map_mem hx)

/-- Scalar multiplication by `r : R` preserves homogeneity of degree `d`. -/
theorem IsHomogeneousOp.smul {ℳ : ℤ → Submodule R A} {T : Module.End R A} {d : ℤ}
    (hT : IsHomogeneousOp ℳ T d) (r : R) :
    IsHomogeneousOp ℳ (r • T) d where
  map_mem hx := (ℳ _).smul_mem r (hT.map_mem hx)

/-- An `R`-linear endomorphism `T : Module.End R A` is even if it is homogeneous of degree `0`,
preserving every graded piece `ℳ m`. -/
@[expose]
def IsEvenOp (ℳ : ℤ → Submodule R A) (T : Module.End R A) : Prop :=
  IsHomogeneousOp ℳ T 0

/-- Propositional equality unfolding `HomBracket.IsEvenOp`. -/
theorem isEvenOp_def (ℳ : ℤ → Submodule R A) (T : Module.End R A) :
    IsEvenOp ℳ T = IsHomogeneousOp ℳ T 0 := rfl

/-- Characterization of `HomBracket.IsEvenOp` by piece-wise invariance `T (ℳ m) ⊆ ℳ m`. -/
theorem isEvenOp_iff {ℳ : ℤ → Submodule R A} {T : Module.End R A} :
    IsEvenOp ℳ T ↔ ∀ m : ℤ, ∀ x ∈ ℳ m, T x ∈ ℳ m := by
  simp [IsEvenOp, isHomogeneousOp_iff]

end GradedDefs

/-! ### Zero locus of the bracket -/

section MultiplicativityLocus

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- The zero locus `{p : A × A | B p.1 p.2 = 0}` of the bilinear multiplication `B` in `A × A`. -/
@[expose]
def bracketKer (B : A →ₗ[R] A →ₗ[R] A) : Set (A × A) :=
  {p | B p.1 p.2 = 0}

/-- Definitional equality for `HomBracket.bracketKer`. -/
theorem bracketKer_def (B : A →ₗ[R] A →ₗ[R] A) :
    bracketKer B = {p | B p.1 p.2 = 0} := rfl

/-- Membership in `HomBracket.bracketKer`. -/
@[simp, grind =]
theorem mem_bracketKer {B : A →ₗ[R] A →ₗ[R] A} {p : A × A} :
    p ∈ bracketKer B ↔ B p.1 p.2 = 0 := Iff.rfl

/-- Any pair `(x, y)` in the zero locus of `B` for which at least one coordinate lies in `ker α`
automatically belongs to the multiplicativity locus `multPairs B α`. -/
theorem bracketKer_inter_ker_twist_subset_multPairs
    (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    bracketKer B ∩
        ((LinearMap.ker α : Set A) ×ˢ Set.univ ∪ Set.univ ×ˢ (LinearMap.ker α : Set A)) ⊆
      multPairs B α := by
  rintro ⟨x, y⟩ ⟨hB, hker⟩
  rw [mem_bracketKer] at hB
  rw [mem_multPairs, hB, map_zero]
  rcases hker with ⟨hx, -⟩ | ⟨-, hy⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
    simp [hx]
  · rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
    simp [hy]

end MultiplicativityLocus

/-! ### Graded multiplicativity inclusions, homogeneous reduction, and degree dichotomy -/

section GradedInclusions

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- If `B` is $\mathbb{Z}$-graded and `α` is homogeneous of degree `k`, then `B (α x) (α y)` has
degree `m + n + 2 * k` for `x ∈ ℳ m` and `y ∈ ℳ n`. -/
theorem bracket_twist_mem {ℳ : ℤ → Submodule R A} {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {k m n : ℤ} {x y : A} [hB : IsGradedBracket ℳ B] [hα : IsHomogeneousOp ℳ α k]
    (hx : x ∈ ℳ m) (hy : y ∈ ℳ n) : B (α x) (α y) ∈ ℳ (m + n + 2 * k) := by
  have hmem : B (α x) (α y) ∈ ℳ ((m + k) + (n + k)) :=
    hB.bracket_mem (hα.map_mem hx) (hα.map_mem hy)
  have heq : (m + k) + (n + k) = m + n + 2 * k := by omega
  exact heq ▸ hmem

/-- If `B` is $\mathbb{Z}$-graded and `α` is homogeneous of degree `k`, then `α (B x y)` has
degree `m + n + k` for `x ∈ ℳ m` and `y ∈ ℳ n`. -/
theorem twist_bracket_mem {ℳ : ℤ → Submodule R A} {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {k m n : ℤ} {x y : A} [hB : IsGradedBracket ℳ B] [hα : IsHomogeneousOp ℳ α k]
    (hx : x ∈ ℳ m) (hy : y ∈ ℳ n) : α (B x y) ∈ ℳ (m + n + k) :=
  hα.map_mem (hB.bracket_mem hx hy)

/-- In an internal $\mathbb{Z}$-graded decomposition `ℳ`, the target pieces `ℳ (m + n + 2 * k)`
and `ℳ (m + n + k)` have trivial intersection whenever `k ≠ 0`. -/
theorem graded_inf_eq_bot_of_ne_zero (ℳ : ℤ → Submodule R A) [DirectSum.Decomposition ℳ]
    {m n k : ℤ} (hk : k ≠ 0) : ℳ (m + n + 2 * k) ⊓ ℳ (m + n + k) = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hx₁, hx₂⟩
  rw [Submodule.mem_bot]
  by_contra hx0
  have hdeg := DirectSum.degree_eq_of_mem_mem ℳ hx₁ hx₂ hx0
  omega

/-- Complete intersection formula for the graded target pieces `ℳ (m + n + 2 * k)` and
`ℳ (m + n + k)`: it equals `ℳ (m + n)` if `k = 0` and `⊥` if `k ≠ 0`. -/
theorem graded_inf_ite (ℳ : ℤ → Submodule R A) [DirectSum.Decomposition ℳ] (m n k : ℤ) :
    ℳ (m + n + 2 * k) ⊓ ℳ (m + n + k) = if k = 0 then ℳ (m + n) else ⊥ := by
  split_ifs with hk
  · subst hk
    simp
  · exact graded_inf_eq_bot_of_ne_zero ℳ hk

end GradedInclusions

section HomogeneousReduction

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

private theorem bilinear_eq_of_graded {ℳ : ℤ → Submodule R A} [DirectSum.Decomposition ℳ]
    {L₁ L₂ : A →ₗ[R] A →ₗ[R] A}
    (h : ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, L₁ x y = L₂ x y) : L₁ = L₂ :=
  DirectSum.decompose_lhom_ext ℳ fun m ↦ LinearMap.ext fun x ↦
    DirectSum.decompose_lhom_ext ℳ fun n ↦ LinearMap.ext fun y ↦ h m n x.val x.property y.val
        y.property

/-- On an internally $\mathbb{Z}$-graded module `A`, `(A, B, α)` is multiplicative if and only if
`B (α x) (α y) = α (B x y)` holds on all pairs of homogeneous elements `x ∈ ℳ m`, `y ∈ ℳ n`. -/
theorem isMultiplicative_iff_graded (ℳ : ℤ → Submodule R A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsMultiplicative B α ↔
      ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B (α x) (α y) = α (B x y) := by
  constructor
  · intro h _ _ x _ y _
    exact (h.map_bracket x y).symm
  · intro h
    have heq : B.compl₁₂ α α = B.compr₂ α := bilinear_eq_of_graded h
    exact ⟨fun x y ↦ (LinearMap.congr_fun (LinearMap.congr_fun heq x) y).symm⟩

/-- On an internally $\mathbb{Z}$-graded module `A`, `(A, B, α)` fails to be multiplicative if and
only if there exist homogeneous elements `x ∈ ℳ m` and `y ∈ ℳ n` with
`B (α x) (α y) ≠ α (B x y)`. -/
theorem not_isMultiplicative_iff_graded (ℳ : ℤ → Submodule R A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    ¬ IsMultiplicative B α ↔
      ∃ m n : ℤ, ∃ x ∈ ℳ m, ∃ y ∈ ℳ n, B (α x) (α y) ≠ α (B x y) := by
  rw [isMultiplicative_iff_graded ℳ]
  push Not
  rfl

/-- Set-inclusion form of the homogeneous multiplicativity criterion: `IsMultiplicative B α` holds
if and only if `(ℳ m : Set A) ×ˢ (ℳ n : Set A) ⊆ multPairs B α` for all `m, n : ℤ`. -/
theorem isMultiplicative_iff_prod_subset_multPairs (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsMultiplicative B α ↔
      ∀ m n : ℤ, ((ℳ m : Set A) ×ˢ (ℳ n : Set A)) ⊆ multPairs B α := by
  rw [isMultiplicative_iff_graded ℳ]
  refine forall₂_congr fun m n ↦ ?_
  constructor
  · rintro h ⟨x, y⟩ ⟨hx, hy⟩
    exact h x hx y hy
  · intro h x hx y hy
    exact @h (x, y) ⟨hx, hy⟩

/-- Strict-inclusion characterization of non-multiplicativity via `multPairs B α`:
`¬ IsMultiplicative B α` holds if and only if some homogeneous product `ℳ m ×ˢ ℳ n` strictly
contains its intersection with `multPairs B α`. -/
theorem not_isMultiplicative_iff_ssubset_graded (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    ¬ IsMultiplicative B α ↔
      ∃ m n : ℤ,
        (multPairs B α ∩ ((ℳ m : Set A) ×ˢ (ℳ n : Set A))) ⊂
          ((ℳ m : Set A) ×ˢ (ℳ n : Set A)) := by
  rw [isMultiplicative_iff_prod_subset_multPairs ℳ]
  push Not
  refine exists₂_congr fun m n ↦ ?_
  rw [ssubset_iff_subset_not_subset]
  exact ⟨fun h ↦ ⟨Set.inter_subset_right, fun hsub ↦ h (hsub.trans Set.inter_subset_left)⟩,
    fun ⟨_, hnsub⟩ hsub ↦ hnsub (Set.subset_inter hsub Set.Subset.rfl)⟩

/-- Set-difference characterization of non-multiplicativity on homogeneous components:
`¬ IsMultiplicative B α` holds if and only if `(ℳ m ×ˢ ℳ n) \ (multPairs B α ∩ (ℳ m ×ˢ ℳ n))`
is nonempty for some `m, n : ℤ`. -/
theorem not_isMultiplicative_iff_diff_nonempty_graded (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    ¬ IsMultiplicative B α ↔
      ∃ m n : ℤ,
        (((ℳ m : Set A) ×ˢ (ℳ n : Set A)) \
          (multPairs B α ∩ ((ℳ m : Set A) ×ˢ (ℳ n : Set A)))).Nonempty := by
  rw [not_isMultiplicative_iff_ssubset_graded ℳ]
  refine exists₂_congr fun m n ↦ ?_
  rw [ssubset_iff_subset_not_subset]
  constructor
  · rintro ⟨_, hnsub⟩
    by_contra hemp
    exact hnsub fun z hz ↦ by
      by_contra hzM
      exact hemp ⟨z, hz, hzM⟩
  · rintro ⟨z, hz, hzM⟩
    exact ⟨Set.inter_subset_right, fun hsub ↦ hzM (hsub hz)⟩

end HomogeneousReduction

section DegreeDichotomy

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

private theorem homogeneous_vanish_of_deg_ne_zero (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k]
    (hk : k ≠ 0) (hmult : IsMultiplicative B α) :
    ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B (α x) (α y) = 0 ∧ α (B x y) = 0 := by
  intro m n x hx y hy
  have heq : B (α x) (α y) = α (B x y) := (hmult.map_bracket x y).symm
  have hmem₁ : B (α x) (α y) ∈ ℳ (m + n + 2 * k) := bracket_twist_mem hx hy
  have hmem₂ : B (α x) (α y) ∈ ℳ (m + n + k) := heq.symm ▸ twist_bracket_mem hx hy
  have hbot : B (α x) (α y) ∈ (⊥ : Submodule R A) := by
    rw [← graded_inf_eq_bot_of_ne_zero ℳ hk]
    exact ⟨hmem₁, hmem₂⟩
  have hz : B (α x) (α y) = 0 := by simpa using hbot
  exact ⟨hz, heq.symm.trans hz⟩

/-- For a nonzero homogeneous twist degree `k ≠ 0`, `(A, B, α)` is multiplicative if and only if
both `B (α x) (α y) = 0` and `α (B x y) = 0` hold on all homogeneous elements `x ∈ ℳ m`,
`y ∈ ℳ n`. -/
theorem isMultiplicative_iff_of_deg_ne_zero (ℳ : ℤ → Submodule R A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k] (hk : k ≠ 0) :
    IsMultiplicative B α ↔
      ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B (α x) (α y) = 0 ∧ α (B x y) = 0 := by
  refine ⟨homogeneous_vanish_of_deg_ne_zero ℳ hk, fun h ↦ ?_⟩
  rw [isMultiplicative_iff_graded ℳ]
  intro m n x hx y hy
  exact (h m n x hx y hy).1.trans (h m n x hx y hy).2.symm

/-- Set-image formulation for `k ≠ 0`: `(A, B, α)` is multiplicative if and only if
`B (α (ℳ m)) (α (ℳ n)) = {0}` and `α (B (ℳ m) (ℳ n)) = {0}` for all `m, n : ℤ`. -/
theorem isMultiplicative_iff_image2_eq_zero_of_deg_ne_zero (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k] (hk : k ≠ 0) :
    IsMultiplicative B α ↔
      ∀ m n : ℤ,
        Set.image2 (fun x y ↦ B x y) (α '' (ℳ m : Set A)) (α '' (ℳ n : Set A)) = {0} ∧
          α '' Set.image2 (fun x y ↦ B x y) (ℳ m : Set A) (ℳ n : Set A) = {0} := by
  rw [isMultiplicative_iff_of_deg_ne_zero ℳ hk]
  refine forall₂_congr fun m n ↦ ?_
  constructor
  · intro h
    constructor
    · refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact Set.mem_singleton_iff.mpr (h x hx y hy).1
      · rintro _ rfl
        exact ⟨α 0, ⟨0, (ℳ m).zero_mem, rfl⟩, α 0, ⟨0, (ℳ n).zero_mem, rfl⟩, by simp⟩
    · refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact Set.mem_singleton_iff.mpr (h x hx y hy).2
      · rintro _ rfl
        exact ⟨B 0 0, ⟨0, (ℳ m).zero_mem, 0, (ℳ n).zero_mem, rfl⟩, by simp⟩
  · rintro ⟨h₁, h₂⟩ x hx y hy
    have hz₁ : B (α x) (α y) ∈ ({0} : Set A) := by
      rw [← h₁]
      exact ⟨α x, ⟨x, hx, rfl⟩, α y, ⟨y, hy, rfl⟩, rfl⟩
    have hz₂ : α (B x y) ∈ ({0} : Set A) := by
      rw [← h₂]
      exact ⟨B x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨Set.mem_singleton_iff.mp hz₁, Set.mem_singleton_iff.mp hz₂⟩

/-- Global kernel/self-annihilation characterization for `k ≠ 0`: `(A, B, α)` is multiplicative
if and only if `B x y ∈ ker α` and `B (α x) (α y) = 0` for all `x, y : A`. -/
theorem isMultiplicative_iff_range_ker_of_deg_ne_zero (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k] (hk : k ≠ 0) :
    IsMultiplicative B α ↔
      (∀ x y : A, B x y ∈ LinearMap.ker α) ∧ ∀ x y : A, B (α x) (α y) = 0 := by
  rw [isMultiplicative_iff_of_deg_ne_zero ℳ hk]
  constructor
  · intro h
    have h₁ : B.compr₂ α = 0 :=
      bilinear_eq_of_graded (ℳ := ℳ) fun m n x hx y hy ↦ (h m n x hx y hy).2
    have h₂ : B.compl₁₂ α α = 0 :=
      bilinear_eq_of_graded (ℳ := ℳ) fun m n x hx y hy ↦ (h m n x hx y hy).1
    exact ⟨fun x y ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun (LinearMap.congr_fun h₁ x) y),
      fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun h₂ x) y⟩
  · rintro ⟨hker, hann⟩ _ _ x _ y _
    exact ⟨hann x y, LinearMap.mem_ker.mp (hker x y)⟩

/-- Degree dichotomy for multiplicative $\mathbb{Z}$-graded Hom-algebras: if `(A, B, α)` is
multiplicative with `α` homogeneous of degree `k`, then either `k = 0` (`α` is even) or `k ≠ 0`
and both `B (α x) (α y) = 0` and `α (B x y) = 0` hold for all `x, y : A`. -/
theorem isMultiplicative_graded_dichotomy (ℳ : ℤ → Submodule R A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k] (hmult : IsMultiplicative B α) :
    k = 0 ∨ (k ≠ 0 ∧ ∀ x y : A, B (α x) (α y) = 0 ∧ α (B x y) = 0) := by
  obtain rfl | hk := eq_or_ne k 0
  · exact Or.inl rfl
  · obtain ⟨hker, hann⟩ := (isMultiplicative_iff_range_ker_of_deg_ne_zero ℳ hk).mp hmult
    exact Or.inr ⟨hk, fun x y ↦ ⟨hann x y, LinearMap.mem_ker.mp (hker x y)⟩⟩

/-- Negated homogeneous characterization of multiplicativity when `k ≠ 0`: `(A, B, α)` is not
multiplicative if and only if some homogeneous pair `x ∈ ℳ m`, `y ∈ ℳ n` satisfies
`B (α x) (α y) ≠ 0` or `α (B x y) ≠ 0`. -/
theorem not_isMultiplicative_iff_of_deg_ne_zero (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k] (hk : k ≠ 0) :
    ¬ IsMultiplicative B α ↔
      ∃ m n : ℤ, ∃ x ∈ ℳ m, ∃ y ∈ ℳ n, B (α x) (α y) ≠ 0 ∨ α (B x y) ≠ 0 := by
  rw [isMultiplicative_iff_of_deg_ne_zero ℳ hk]
  push Not
  refine exists₂_congr fun m n ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
    exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  tauto

/-- Four-way `List.TFAE` equivalence for multiplicativity of a $\mathbb{Z}$-graded Hom-algebra
whose twisting endomorphism `α` is homogeneous of nonzero degree `k ≠ 0`. -/
theorem isMultiplicative_tfae_of_deg_ne_zero (ℳ : ℤ → Submodule R A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k] (hk : k ≠ 0) :
    List.TFAE
      [IsMultiplicative B α,
       ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B (α x) (α y) = 0 ∧ α (B x y) = 0,
       ∀ m n : ℤ,
         Set.image2 (fun x y ↦ B x y) (α '' (ℳ m : Set A)) (α '' (ℳ n : Set A)) = {0} ∧
           α '' Set.image2 (fun x y ↦ B x y) (ℳ m : Set A) (ℳ n : Set A) = {0},
       (∀ x y : A, B x y ∈ LinearMap.ker α) ∧ ∀ x y : A, B (α x) (α y) = 0] := by
  refine List.tfae_of_forall (b := IsMultiplicative B α) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isMultiplicative_iff_of_deg_ne_zero ℳ hk).symm
  · exact (isMultiplicative_iff_image2_eq_zero_of_deg_ne_zero ℳ hk).symm
  · exact (isMultiplicative_iff_range_ker_of_deg_ne_zero ℳ hk).symm

/-- When `α` is homogeneous of nonzero degree `k ≠ 0` and surjective, multiplicativity of
`(A, B, α)` forces `B` to vanish identically (`B = 0`). -/
theorem eq_zero_of_isMultiplicative_of_surjective_of_deg_ne_zero (ℳ : ℤ → Submodule R A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {k : ℤ}
    [IsGradedBracket ℳ B] [IsHomogeneousOp ℳ α k] [hmult : IsMultiplicative B α]
    (hk : k ≠ 0) (hsurj : Function.Surjective α) : B = 0 := by
  obtain ⟨_, hann⟩ := (isMultiplicative_iff_range_ker_of_deg_ne_zero ℳ hk).mp hmult
  ext x y
  rcases hsurj x with ⟨x', rfl⟩
  rcases hsurj y with ⟨y', rfl⟩
  exact hann x' y'

end DegreeDichotomy

/-! ### Structure-constant multiplicativity criteria in a rank-one homogeneous $\mathbb{Z}$-basis -/

section HomogeneousBasis

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- The rank-one $\mathbb{Z}$-graded submodule family `m ↦ R ∙ (b m)` generated by a
$\mathbb{Z}$-indexed `R`-basis `b : Module.Basis ℤ R A`. -/
@[expose]
noncomputable def basisPiece (b : Module.Basis ℤ R A) (m : ℤ) : Submodule R A :=
  Submodule.span R {b m}

/-- Definitional equality for `HomBracket.basisPiece`. -/
theorem basisPiece_def (b : Module.Basis ℤ R A) (m : ℤ) :
    basisPiece b m = Submodule.span R {b m} := rfl

/-- Membership in `basisPiece b m` holds if and only if the element is a scalar multiple of
`b m`. -/
theorem mem_basisPiece_iff {b : Module.Basis ℤ R A} {m : ℤ} {x : A} :
    x ∈ basisPiece b m ↔ ∃ r : R, r • b m = x :=
  Submodule.mem_span_singleton

/-- Every basis vector `b m` belongs to its graded piece `basisPiece b m`. -/
theorem self_mem_basisPiece (b : Module.Basis ℤ R A) (m : ℤ) : b m ∈ basisPiece b m :=
  Submodule.subset_span rfl

/-- Canonical internal direct-sum decomposition of `A` into the rank-one submodules
`basisPiece b m = R ∙ (b m)` associated with `b : Module.Basis ℤ R A`. -/
noncomputable instance instDecompositionBasisPiece (b : Module.Basis ℤ R A) :
    DirectSum.Decomposition (basisPiece b) :=
  DirectSum.Decomposition.ofLinearMap (basisPiece b)
    (b.constr R fun m ↦
      DirectSum.lof R ℤ (fun i ↦ basisPiece b i) m ⟨b m, self_mem_basisPiece b m⟩)
    (b.ext fun m ↦ by simp)
    (DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
      have hsub :
          (⟨r • b m, hx⟩ : basisPiece b m) = r • ⟨b m, self_mem_basisPiece b m⟩ := rfl
      rw [hsub]
      simp only [LinearMap.comp_apply, map_smul, DirectSum.lof_eq_of,
        DirectSum.coeLinearMap_of, b.constr_basis, LinearMap.id_apply])

/-- Structure-constant expansion `B (b m) (b n) = c m n • b (m + n)` makes `B` a
$\mathbb{Z}$-graded bracket with respect to `basisPiece b`. -/
theorem isGradedBracket_basisPiece (b : Module.Basis ℤ R A) {B : A →ₗ[R] A →ₗ[R] A}
    {c : ℤ → ℤ → R} (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    IsGradedBracket (basisPiece b) B where
  bracket_mem {m n _ _} hx hy := by
    rcases mem_basisPiece_iff.mp hx with ⟨r, rfl⟩
    rcases mem_basisPiece_iff.mp hy with ⟨s, rfl⟩
    rw [mem_basisPiece_iff]
    refine ⟨r * s * c m n, ?_⟩
    rw [LinearMap.map_smul₂, map_smul, hB, smul_smul, smul_smul]

/-- Scalar shift expansion `α (b m) = a m • b (m + k)` makes `α` homogeneous of degree `k` with
respect to `basisPiece b`. -/
theorem isHomogeneousOp_basisPiece (b : Module.Basis ℤ R A) {α : Module.End R A}
    {a : ℤ → R} {k : ℤ} (hα : ∀ m : ℤ, α (b m) = a m • b (m + k)) :
    IsHomogeneousOp (basisPiece b) α k where
  map_mem {m _} hx := by
    rcases mem_basisPiece_iff.mp hx with ⟨r, rfl⟩
    rw [mem_basisPiece_iff]
    exact ⟨r * a m, by rw [map_smul, hα, smul_smul]⟩

/-- Evaluating `B (α (b m)) (α (b n))` on a homogeneous basis yields
`(a m * a n * c (m + k) (n + k)) • b (m + n + 2 * k)`. -/
theorem bracket_twist_basis (b : Module.Basis ℤ R A) {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {a : ℤ → R} {c : ℤ → ℤ → R} {k : ℤ}
    (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) (m n : ℤ) :
    B (α (b m)) (α (b n)) = (a m * a n * c (m + k) (n + k)) • b (m + n + 2 * k) := by
  have heq : (m + k) + (n + k) = m + n + 2 * k := by omega
  rw [hα m, hα n, LinearMap.map_smul₂, map_smul, hB, heq, smul_smul, smul_smul]

/-- Evaluating `α (B (b m) (b n))` on a homogeneous basis yields
`(c m n * a (m + n)) • b (m + n + k)`. -/
theorem twist_bracket_basis (b : Module.Basis ℤ R A) {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {a : ℤ → R} {c : ℤ → ℤ → R} {k : ℤ}
    (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) (m n : ℤ) :
    α (B (b m) (b n)) = (c m n * a (m + n)) • b (m + n + k) := by
  rw [hB m n, map_smul, hα (m + n), smul_smul]

private theorem smul_basis_eq_zero_iff {ι : Type*} (b : Module.Basis ι R A) (i : ι) (r : R) :
    r • b i = 0 ↔ r = 0 := by
  constructor
  · intro h
    have hcoord := congrArg (fun x ↦ b.repr x i) h
    simpa using hcoord
  · rintro rfl
    exact zero_smul R (b i)

private theorem smul_basis_eq_smul_basis_same_iff {ι : Type*} (b : Module.Basis ι R A) (i : ι)
    (r s : R) : r • b i = s • b i ↔ r = s := by
  rw [← sub_eq_zero, ← sub_smul, smul_basis_eq_zero_iff, sub_eq_zero]

/-- Given any `R`-basis `b : Module.Basis ι R A` of `A`, multiplicativity of `(A, B, α)` holds if
and only if `B (α (b m)) (α (b n)) = α (B (b m) (b n))` for all `m, n : ι`. -/
theorem isMultiplicative_iff_basis {ι : Type*} (b : Module.Basis ι R A)
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsMultiplicative B α ↔ ∀ m n : ι, B (α (b m)) (α (b n)) = α (B (b m) (b n)) := by
  constructor
  · intro h m n
    exact (h.map_bracket (b m) (b n)).symm
  · intro h
    have heq : B.compl₁₂ α α = B.compr₂ α := b.ext fun m ↦ b.ext fun n ↦ h m n
    exact ⟨fun x y ↦ (LinearMap.congr_fun (LinearMap.congr_fun heq x) y).symm⟩

/-- Structure-constant criterion for `k ≠ 0` in a rank-one homogeneous $\mathbb{Z}$-basis:
`IsMultiplicative B α` holds if and only if `a m * a n * c (m + k) (n + k) = 0` and
`c m n * a (m + n) = 0` in `R` for all `m, n : ℤ`. -/
theorem isMultiplicative_of_basis_iff_of_ne_zero (b : Module.Basis ℤ R A)
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {a : ℤ → R} {c : ℤ → ℤ → R} {k : ℤ}
    (hk : k ≠ 0) (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    IsMultiplicative B α ↔
      ∀ m n : ℤ, a m * a n * c (m + k) (n + k) = 0 ∧ c m n * a (m + n) = 0 := by
  rw [@isMultiplicative_iff_of_deg_ne_zero R A _ _ _ (basisPiece b) _ B α k
    (isGradedBracket_basisPiece b hB) (isHomogeneousOp_basisPiece b hα) hk]
  constructor
  · intro h m n
    obtain ⟨h₁, h₂⟩ := h m n (b m) (self_mem_basisPiece b m) (b n) (self_mem_basisPiece b n)
    rw [bracket_twist_basis b hα hB, smul_basis_eq_zero_iff] at h₁
    rw [twist_bracket_basis b hα hB, smul_basis_eq_zero_iff] at h₂
    exact ⟨h₁, h₂⟩
  · intro h m n x hx y hy
    rcases mem_basisPiece_iff.mp hx with ⟨r, rfl⟩
    rcases mem_basisPiece_iff.mp hy with ⟨s, rfl⟩
    obtain ⟨h₁, h₂⟩ := h m n
    constructor
    · rw [map_smul α r, map_smul α s, LinearMap.map_smul₂, map_smul,
        bracket_twist_basis b hα hB, h₁, zero_smul, smul_zero, smul_zero]
    · rw [LinearMap.map_smul₂, map_smul (B (b m)), map_smul α r, map_smul α s,
        twist_bracket_basis b hα hB, h₂, zero_smul, smul_zero, smul_zero]

/-- Domain (`[NoZeroDivisors R]`) specialization of `isMultiplicative_of_basis_iff_of_ne_zero`:
when `k ≠ 0` and `R` has no zero divisors, `(A, B, α)` is multiplicative if and only if
`c m n ≠ 0 → a (m + n) = 0` and `c (m + k) (n + k) ≠ 0 → a m = 0 ∨ a n = 0` for all `m, n : ℤ`. -/
theorem isMultiplicative_of_basis_iff_of_ne_zero_noZeroDivisors [NoZeroDivisors R]
    (b : Module.Basis ℤ R A) {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {a : ℤ → R} {c : ℤ → ℤ → R} {k : ℤ} (hk : k ≠ 0)
    (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    IsMultiplicative B α ↔
      ∀ m n : ℤ,
        (c m n ≠ 0 → a (m + n) = 0) ∧ (c (m + k) (n + k) ≠ 0 → a m = 0 ∨ a n = 0) := by
  rw [isMultiplicative_of_basis_iff_of_ne_zero b hk hα hB]
  refine forall₂_congr fun m n ↦ ?_
  simp only [mul_eq_zero]
  tauto

/-- Structure-constant criterion in the even case `k = 0`: `IsMultiplicative B α` holds if and
only if `a m * a n * c m n = c m n * a (m + n)` in `R` for all `m, n : ℤ`. -/
theorem isMultiplicative_of_basis_iff_of_zero (b : Module.Basis ℤ R A)
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {a : ℤ → R} {c : ℤ → ℤ → R} {k : ℤ}
    (hk : k = 0) (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    IsMultiplicative B α ↔ ∀ m n : ℤ, a m * a n * c m n = c m n * a (m + n) := by
  subst hk
  rw [isMultiplicative_iff_basis b]
  refine forall₂_congr fun m n ↦ ?_
  rw [bracket_twist_basis b hα hB, twist_bracket_basis b hα hB]
  simp only [mul_zero, add_zero, smul_basis_eq_smul_basis_same_iff]

/-- Factored scalar equation in the even case `k = 0`: `IsMultiplicative B α` holds if and only if
`c m n * (a m * a n - a (m + n)) = 0` for all `m, n : ℤ`. -/
theorem isMultiplicative_of_basis_iff_sub_eq_zero_of_zero (b : Module.Basis ℤ R A)
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {a : ℤ → R} {c : ℤ → ℤ → R} {k : ℤ}
    (hk : k = 0) (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    IsMultiplicative B α ↔ ∀ m n : ℤ, c m n * (a m * a n - a (m + n)) = 0 := by
  rw [isMultiplicative_of_basis_iff_of_zero b hk hα hB]
  refine forall₂_congr fun m n ↦ ?_
  have key : c m n * (a m * a n - a (m + n)) = a m * a n * c m n - c m n * a (m + n) := by ring
  rw [key, sub_eq_zero]

/-- Domain (`[NoZeroDivisors R]`) specialization in the even case `k = 0`: `(A, B, α)` is
multiplicative if and only if `c m n ≠ 0 → a m * a n = a (m + n)` for all `m, n : ℤ`. -/
theorem isMultiplicative_of_basis_iff_of_zero_noZeroDivisors [NoZeroDivisors R]
    (b : Module.Basis ℤ R A) {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {a : ℤ → R} {c : ℤ → ℤ → R} {k : ℤ} (hk : k = 0)
    (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    IsMultiplicative B α ↔ ∀ m n : ℤ, c m n ≠ 0 → a m * a n = a (m + n) := by
  rw [isMultiplicative_of_basis_iff_sub_eq_zero_of_zero b hk hα hB]
  refine forall₂_congr fun m n ↦ ?_
  rw [mul_eq_zero, sub_eq_zero]
  tauto

end HomogeneousBasis

/-! ### Concrete 2-dimensional $\mathbb{Z}$-graded multiplicative Hom-Lie witness at `k = 1` -/

section ConcreteWitness

variable (R : Type u) [CommRing R]

/-- Two-term $\mathbb{Z}$-grading on `R × R` concentrated in degrees `0` (`R × {0}`) and `1`
(`{0} × R`), with `⊥` in all other degrees. -/
@[expose]
def twoTermGrading (n : ℤ) : Submodule R (R × R) :=
  if n = 0 then LinearMap.range (LinearMap.inl R R R)
  else if n = 1 then LinearMap.range (LinearMap.inr R R R)
  else ⊥

/-- Definitional equality for `HomBracket.twoTermGrading`. -/
theorem twoTermGrading_def (n : ℤ) :
    twoTermGrading R n =
      if n = 0 then LinearMap.range (LinearMap.inl R R R)
      else if n = 1 then LinearMap.range (LinearMap.inr R R R)
      else ⊥ := rfl

/-- Degree-`0` piece `R × {0}` of `twoTermGrading R`. -/
@[simp, grind =]
theorem twoTermGrading_zero : twoTermGrading R 0 = LinearMap.range (LinearMap.inl R R R) := rfl

/-- Degree-`1` piece `{0} × R` of `twoTermGrading R`. -/
@[simp, grind =]
theorem twoTermGrading_one : twoTermGrading R 1 = LinearMap.range (LinearMap.inr R R R) := rfl

/-- Outside degrees `0` and `1`, `twoTermGrading R n` is the zero submodule `⊥`. -/
theorem twoTermGrading_of_ne {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    twoTermGrading R n = ⊥ := by
  simp [twoTermGrading, hn0, hn1]

/-- Internal direct-sum decomposition of `R × R` along `twoTermGrading R`. -/
instance instDecompositionTwoTermGrading : DirectSum.Decomposition (twoTermGrading R) :=
  let p₀ : (R × R) →ₗ[R] twoTermGrading R 0 :=
    LinearMap.codRestrict (twoTermGrading R 0)
      (LinearMap.inl R R R ∘ₗ LinearMap.fst R R R) fun x ↦ ⟨x.1, rfl⟩
  let p₁ : (R × R) →ₗ[R] twoTermGrading R 1 :=
    LinearMap.codRestrict (twoTermGrading R 1)
      (LinearMap.inr R R R ∘ₗ LinearMap.snd R R R) fun x ↦ ⟨x.2, rfl⟩
  DirectSum.Decomposition.ofLinearMap (twoTermGrading R)
    (DirectSum.lof R ℤ (fun n ↦ twoTermGrading R n) 0 ∘ₗ p₀ +
      DirectSum.lof R ℤ (fun n ↦ twoTermGrading R n) 1 ∘ₗ p₁)
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.lof_eq_of,
        DirectSum.coeLinearMap_of, LinearMap.id_apply]
      have h₀ : (p₀ x : R × R) = (x.1, 0) := rfl
      have h₁ : (p₁ x : R × R) = (0, x.2) := rfl
      rw [h₀, h₁]
      exact Prod.ext (add_zero x.1) (zero_add x.2))
    (DirectSum.linearMap_ext R fun n ↦ by
      obtain rfl | hn0 := eq_or_ne n 0
      · refine LinearMap.ext fun x ↦ ?_
        have hx2 : x.val.2 = 0 := by
          rcases x.property with ⟨r, hr⟩
          exact (congrArg Prod.snd hr).symm
        have hp₀ : p₀ x.val = x := Subtype.ext (Prod.ext rfl hx2.symm)
        have hp₁ : p₁ x.val = 0 := Subtype.ext (Prod.ext rfl hx2)
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of, LinearMap.id_apply]
        rw [hp₀, hp₁, map_zero, add_zero]
      · obtain rfl | hn1 := eq_or_ne n 1
        · refine LinearMap.ext fun x ↦ ?_
          have hx1 : x.val.1 = 0 := by
            rcases x.property with ⟨r, hr⟩
            exact (congrArg Prod.fst hr).symm
          have hp₀ : p₀ x.val = 0 := Subtype.ext (Prod.ext hx1 rfl)
          have hp₁ : p₁ x.val = x := Subtype.ext (Prod.ext hx1.symm rfl)
          simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.lof_eq_of,
            DirectSum.coeLinearMap_of, LinearMap.id_apply]
          rw [hp₀, hp₁, map_zero, zero_add]
        · exact LinearMap.ext fun x ↦ by
            have hx0 : x = 0 := Subtype.ext <| by
              simpa [twoTermGrading_of_ne R hn0 hn1] using x.property
            subst hx0
            simp)

/-- The alternating graded bilinear bracket `shiftLieBracket R (x₀, x₁) (y₀, y₁) =
(0, x₁ * y₀ - x₀ * y₁)` on `R × R`, satisfying `B e₁ e₀ = -B e₀ e₁ = e₁` and
`B e₀ e₀ = B e₁ e₁ = 0`. -/
@[expose]
def shiftLieBracket : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R
    (fun x y ↦ (0, x.2 * y.1 - x.1 * y.2))
    (fun x y z ↦ Prod.ext (by simp)
      (by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring))
    (fun r x y ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ring))
    (fun x y z ↦ Prod.ext (by simp)
      (by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring))
    (fun r x y ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ring))

/-- Coordinate evaluation of `shiftLieBracket R`. -/
@[simp, grind =]
theorem shiftLieBracket_apply (x y : R × R) :
    shiftLieBracket R x y = (0, x.2 * y.1 - x.1 * y.2) := rfl

/-- `shiftLieBracket R` is alternating in arbitrary characteristic: `B x x = 0` for all `x`. -/
theorem shiftLieBracket_self (x : R × R) : shiftLieBracket R x x = 0 :=
  Prod.ext rfl (by simp [mul_comm])

/-- Degree-`1` nilpotent shift operator `shiftTwist R (x₀, x₁) = (0, x₀)` sending `e₀ = (1, 0)`
to `e₁ = (0, 1)` and `e₁` to `0`. -/
@[expose]
def shiftTwist : Module.End R (R × R) where
  toFun x := (0, x.1)
  map_add' _ _ := Prod.ext (zero_add 0).symm rfl
  map_smul' _ _ := Prod.ext (by simp) rfl

/-- Coordinate evaluation of `shiftTwist R`. -/
@[simp, grind =]
theorem shiftTwist_apply (x : R × R) : shiftTwist R x = (0, x.1) := rfl

/-- `shiftLieBracket R` is $\mathbb{Z}$-graded with respect to `twoTermGrading R`. -/
theorem isGradedBracket_shiftLieBracket :
    IsGradedBracket (twoTermGrading R) (shiftLieBracket R) where
  bracket_mem {m n x y} hx hy := by
    by_cases hm : m = 0 ∨ m = 1
    · by_cases hn : n = 0 ∨ n = 1
      · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
        · rcases hx with ⟨r, rfl⟩
          rcases hy with ⟨s, rfl⟩
          have hz : shiftLieBracket R (LinearMap.inl R R R r) (LinearMap.inl R R R s) = 0 :=
            Prod.ext rfl (by simp)
          rw [hz]
          exact (twoTermGrading R _).zero_mem
        · rcases hx with ⟨r, rfl⟩
          rcases hy with ⟨s, rfl⟩
          exact ⟨-(r * s), by simp⟩
        · rcases hx with ⟨r, rfl⟩
          rcases hy with ⟨s, rfl⟩
          exact ⟨r * s, by simp⟩
        · rcases hx with ⟨r, rfl⟩
          rcases hy with ⟨s, rfl⟩
          have hz : shiftLieBracket R (LinearMap.inr R R R r) (LinearMap.inr R R R s) = 0 :=
            Prod.ext rfl (by simp)
          rw [hz]
          exact (twoTermGrading R _).zero_mem
      · push Not at hn
        rw [twoTermGrading_of_ne R hn.1 hn.2, Submodule.mem_bot] at hy
        subst hy
        rw [map_zero]
        exact (twoTermGrading R _).zero_mem
    · push Not at hm
      rw [twoTermGrading_of_ne R hm.1 hm.2, Submodule.mem_bot] at hx
      subst hx
      rw [map_zero, LinearMap.zero_apply]
      exact (twoTermGrading R _).zero_mem

attribute [instance] isGradedBracket_shiftLieBracket

/-- `shiftTwist R` is homogeneous of degree `1` with respect to `twoTermGrading R`. -/
theorem isHomogeneousOp_shiftTwist :
    IsHomogeneousOp (twoTermGrading R) (shiftTwist R) 1 where
  map_mem {m x} hx := by
    obtain rfl | hm0 := eq_or_ne m 0
    · rcases hx with ⟨r, rfl⟩
      exact ⟨r, rfl⟩
    · obtain rfl | hm1 := eq_or_ne m 1
      · rcases hx with ⟨r, rfl⟩
        change (0 : R × R) ∈ twoTermGrading R (1 + 1)
        exact (twoTermGrading R (1 + 1)).zero_mem
      · rw [twoTermGrading_of_ne R hm0 hm1, Submodule.mem_bot] at hx
        subst hx
        rw [map_zero]
        exact (twoTermGrading R (m + 1)).zero_mem

attribute [instance] isHomogeneousOp_shiftTwist

/-- `(R × R, shiftLieBracket R, shiftTwist R)` is a Hom-Lie algebra over `R`. -/
theorem isHomLie_shiftLieBracket_shiftTwist :
    IsHomLie (shiftLieBracket R) (shiftTwist R) where
  skew x y := Prod.ext (by simp) (by simp only [shiftLieBracket_apply, Prod.snd_neg]; ring)
  hom_jacobi x y z := Prod.ext (by simp) (by simp)

attribute [instance] isHomLie_shiftLieBracket_shiftTwist

/-- `(R × R, shiftLieBracket R, shiftTwist R)` is multiplicative (`α (B x y) = 0 = B (α x) (α y)`
for all `x, y`). -/
theorem isMultiplicative_shiftLieBracket_shiftTwist :
    IsMultiplicative (shiftLieBracket R) (shiftTwist R) where
  map_bracket x y := Prod.ext (by simp) (by simp)

attribute [instance] isMultiplicative_shiftLieBracket_shiftTwist

/-- Over any nontrivial commutative ring `R`, `(R × R, shiftLieBracket R, shiftTwist R)` is a
$\mathbb{Z}$-graded alternating multiplicative Hom-Lie algebra with degree-`1` homogeneous twist
whose image `α(A) = R e₁` self-annihilates (`B (α x) (α y) = 0`) yet fails to annihilate `A`
because `B (α e₀) e₀ = e₁ ≠ 0` and `B e₀ (α e₀) = -e₁ ≠ 0`. -/
theorem shiftLieBracket_shiftTwist_nonannihilating [Nontrivial R] :
    IsGradedBracket (twoTermGrading R) (shiftLieBracket R) ∧
      IsHomogeneousOp (twoTermGrading R) (shiftTwist R) 1 ∧
      IsHomLie (shiftLieBracket R) (shiftTwist R) ∧
      (∀ x : R × R, shiftLieBracket R x x = 0) ∧
      IsMultiplicative (shiftLieBracket R) (shiftTwist R) ∧
      shiftLieBracket R (shiftTwist R (1, 0)) (1, 0) = (0, 1) ∧
      shiftLieBracket R (shiftTwist R (1, 0)) (1, 0) ≠ 0 ∧
      shiftLieBracket R (1, 0) (shiftTwist R (1, 0)) ≠ 0 := by
  refine ⟨isGradedBracket_shiftLieBracket R, isHomogeneousOp_shiftTwist R,
    isHomLie_shiftLieBracket_shiftTwist R, shiftLieBracket_self R,
    isMultiplicative_shiftLieBracket_shiftTwist R, by simp, ?_, ?_⟩
  · intro h
    exact (one_ne_zero (α := R)) (by simpa using congrArg Prod.snd h)
  · intro h
    have hneg : (-1 : R) = 0 := by simpa using congrArg Prod.snd h
    exact (one_ne_zero (α := R)) (neg_eq_zero.mp hneg)

end ConcreteWitness

end HomBracket
