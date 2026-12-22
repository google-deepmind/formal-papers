module

public import PaperLib.Algebra.NonAssociative.LeftAlia.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Representations, Matched Pairs, and Semi-Direct Products of Left-Alia Algebras

This module develops the representation theory, matched pairs, and semi-direct products of left-Alia
(and right-Alia) algebras over an arbitrary commutative ring `R`:

1. **Representations, equivalence, and negative dual maps**: defines
   `PaperLib.LeftAlia.IsRepresentation`, `PaperLib.LeftAlia.IsRepEquiv`,
   `PaperLib.LeftAlia.negDualMap` (`(negDualMap l x u) v = -u (l x v)`), and
   `PaperLib.LeftAlia.evalDualAction` (pulling dual actions back along `Module.evalEquiv` on
   reflexive `R`-modules, including finitely generated free `R`-modules).
2. **Adjoint, Lie, dual, coadjoint, and right-Alia representations**: proves that `(leftMul μ,
   rightMul μ)` is a representation of any left-Alia algebra (and characterizes `IsLeftAlia`),
   proves that every Lie algebra representation `ρ` gives left-Alia representations `(ρ, -ρ)` and
   `(ρ, 2 • ρ)`, establishes closure under `(negDualMap l, negDualMap l - negDualMap r)` (yielding
   the coadjoint representation), and develops `IsRightAliaRepresentation` with its dual
   `(negDualMap r - negDualMap l, negDualMap r)`.
3. **Matched pairs and semi-direct products**: defines `PaperLib.LeftAlia.matchedPairBracket`,
   `PaperLib.LeftAlia.IsMatchedPair`, and `PaperLib.LeftAlia.IsMatchedPairCompat`, proves the
   characterization `PaperLib.LeftAlia.isMatchedPair_iff_reps_and_compat`, and specializes to
   `PaperLib.LeftAlia.semidirectBracket` to prove
   `PaperLib.LeftAlia.isRepresentation_iff_isLeftAlia_semidirect`.
4. **Nontrivial witnesses over `ℚ`**: supplies 3-dimensional positive and negative witnesses for
   `IsRepresentation` and `IsMatchedPair` over `ℚ`, showing that `IsMatchedPairCompat` is
   independent of the constituent algebra and representation axioms.

## Main declarations

- `PaperLib.LeftAlia.IsRepresentation`, `PaperLib.LeftAlia.isRepresentation_def`,
  `PaperLib.LeftAlia.isRepresentation_iff`, `PaperLib.LeftAlia.isRepresentation_zero`,
  `PaperLib.LeftAlia.IsRepEquiv`, `PaperLib.LeftAlia.isRepEquiv_refl`,
  `PaperLib.LeftAlia.IsRepEquiv.symm`, `PaperLib.LeftAlia.IsRepEquiv.trans`,
  `PaperLib.LeftAlia.IsRepEquiv.isRepresentation_iff`.
- `PaperLib.LeftAlia.negDualMap`, `PaperLib.LeftAlia.negDualMap_apply`,
  `PaperLib.LeftAlia.evalDualAction`, `PaperLib.LeftAlia.apply_evalDualAction`,
  `PaperLib.LeftAlia.evalDualAction_isRepEquiv`,
  `PaperLib.LeftAlia.isRepresentation_evalDualAction`,
  `PaperLib.LeftAlia.isRepresentation_evalDualAction_of_free`.
- `PaperLib.LeftAlia.IsLeftAlia.isRepresentation_adjoint`,
  `PaperLib.LeftAlia.isRepresentation_lie_neg`, `PaperLib.LeftAlia.isRepresentation_lie_two`,
  `PaperLib.LeftAlia.isRepresentation_lieModule_neg`,
  `PaperLib.LeftAlia.isRepresentation_lieModule_two`, `PaperLib.LeftAlia.leftMul_lieBracket`,
  `PaperLib.LeftAlia.rightMul_lieBracket`, `PaperLib.LeftAlia.IsRepresentation.dual`,
  `PaperLib.LeftAlia.IsLeftAlia.isRepresentation_coadjoint`,
  `PaperLib.LeftAlia.IsRightAliaRepresentation`,
  `PaperLib.LeftAlia.IsRightAliaRepresentation.dual`.
- `PaperLib.LeftAlia.matchedPairBracket`, `PaperLib.LeftAlia.IsMatchedPair`,
  `PaperLib.LeftAlia.IsMatchedPairCompat`, `PaperLib.LeftAlia.isMatchedPair_iff_reps_and_compat`,
  `PaperLib.LeftAlia.semidirectBracket`,
  `PaperLib.LeftAlia.isRepresentation_iff_isLeftAlia_semidirect`.
- `PaperLib.LeftAlia.isRepresentation_adjoint_witnessBracketRat`,
  `PaperLib.LeftAlia.isRepresentation_coadjoint_witnessBracketRat`,
  `PaperLib.LeftAlia.not_isRepresentation_leftMul_zero_witnessRat`,
  `PaperLib.LeftAlia.isMatchedPair_witnessRat`, `PaperLib.LeftAlia.not_isMatchedPair_incompatRat`.

## References

* Kang Chuangchuang, Liu Guilai, Wang Zhuo, Yu Shizhuo, *Manin triples and bialgebras of
  Left-Alia algebras associated to invariant theory*, arXiv:2403.05339 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.LeftAlia

/-! ### 1. Representations, equivalence, and negative dual maps -/

section RepresentationDefs

variable {R A B V V' V'' : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup V''] [Module R V'']

/-- A pair of `R`-linear maps `l, r : A →ₗ[R] Module.End R V` forms a *representation* of
`(A, μ)` on `V` if for all `x, y : A` and `v : V`,
`l (μ x y) v - l (μ y x) v = r x (r y v) - r y (r x v) + r y (l x v) - r x (l y v)`. -/
@[expose] def IsRepresentation (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, ∀ v : V,
    l (μ x y) v - l (μ y x) v = r x (r y v) - r y (r x v) + r y (l x v) - r x (l y v)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsRepresentation`. -/
theorem isRepresentation_def (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    IsRepresentation μ l r ↔
      ∀ x y : A, ∀ v : V,
        l (μ x y) v - l (μ y x) v = r x (r y v) - r y (r x v) + r y (l x v) - r x (l y v) :=
  Iff.rfl

@[grind =] theorem isRepresentation_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) :
    IsRepresentation μ l r ↔
      ∀ x y : A, ∀ v : V,
        l (μ x y) v - l (μ y x) v = r x (r y v) - r y (r x v) + r y (l x v) - r x (l y v) :=
  Iff.rfl

/-- The zero pair `(0, 0)` forms a representation of any `(A, μ)` on `V`. -/
theorem isRepresentation_zero (μ : A →ₗ[R] A →ₗ[R] A) :
    IsRepresentation μ (0 : A →ₗ[R] Module.End R V) 0 := fun _ _ _ ↦ by simp

/-- Two representations `(l, r, V)` and `(l', r', V')` of `A` are *equivalent* via an `R`-linear
isomorphism `φ : V ≃ₗ[R] V'` if `φ (l x v) = l' x (φ v)` and `φ (r x v) = r' x (φ v)` for all
`x : A` and `v : V`. -/
@[expose] def IsRepEquiv (l r : A →ₗ[R] Module.End R V) (l' r' : A →ₗ[R] Module.End R V')
    (φ : V ≃ₗ[R] V') : Prop :=
  (∀ x v, φ (l x v) = l' x (φ v)) ∧ (∀ x v, φ (r x v) = r' x (φ v))

/-- Definitional unfolding of `PaperLib.LeftAlia.IsRepEquiv`. -/
theorem isRepEquiv_def (l r : A →ₗ[R] Module.End R V) (l' r' : A →ₗ[R] Module.End R V')
    (φ : V ≃ₗ[R] V') :
    IsRepEquiv l r l' r' φ ↔
      (∀ x v, φ (l x v) = l' x (φ v)) ∧ (∀ x v, φ (r x v) = r' x (φ v)) := Iff.rfl

@[grind =] theorem isRepEquiv_iff (l r : A →ₗ[R] Module.End R V)
    (l' r' : A →ₗ[R] Module.End R V') (φ : V ≃ₗ[R] V') :
    IsRepEquiv l r l' r' φ ↔
      (∀ x v, φ (l x v) = l' x (φ v)) ∧ (∀ x v, φ (r x v) = r' x (φ v)) := Iff.rfl

/-- Every representation pair `(l, r)` is equivalent to itself via `LinearEquiv.refl R V`. -/
theorem isRepEquiv_refl (l r : A →ₗ[R] Module.End R V) :
    IsRepEquiv l r l r (LinearEquiv.refl R V) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of representation equivalence along `φ.symm`. -/
theorem IsRepEquiv.symm {l r : A →ₗ[R] Module.End R V} {l' r' : A →ₗ[R] Module.End R V'}
    {φ : V ≃ₗ[R] V'} (h : IsRepEquiv l r l' r' φ) : IsRepEquiv l' r' l r φ.symm :=
  ⟨fun x v' ↦ φ.injective (by rw [φ.apply_symm_apply, h.1 x (φ.symm v'), φ.apply_symm_apply]),
   fun x v' ↦ φ.injective (by rw [φ.apply_symm_apply, h.2 x (φ.symm v'), φ.apply_symm_apply])⟩

/-- Transitivity of representation equivalence along `φ.trans ψ`. -/
theorem IsRepEquiv.trans {l r : A →ₗ[R] Module.End R V} {l' r' : A →ₗ[R] Module.End R V'}
    {l'' r'' : A →ₗ[R] Module.End R V''} {φ : V ≃ₗ[R] V'} {ψ : V' ≃ₗ[R] V''}
    (h₁ : IsRepEquiv l r l' r' φ) (h₂ : IsRepEquiv l' r' l'' r'' ψ) :
    IsRepEquiv l r l'' r'' (φ.trans ψ) :=
  ⟨fun x v ↦ by simp only [LinearEquiv.trans_apply, h₁.1 x v, h₂.1 x (φ v)],
   fun x v ↦ by simp only [LinearEquiv.trans_apply, h₁.2 x v, h₂.2 x (φ v)]⟩

/-- Equivalent pairs of actions satisfy `IsRepresentation` simultaneously. -/
theorem IsRepEquiv.isRepresentation_iff {l r : A →ₗ[R] Module.End R V}
    {l' r' : A →ₗ[R] Module.End R V'} {φ : V ≃ₗ[R] V'} (h : IsRepEquiv l r l' r' φ)
    (μ : A →ₗ[R] A →ₗ[R] A) : IsRepresentation μ l r ↔ IsRepresentation μ l' r' := by
  refine ⟨fun hrep x y v' ↦ ?_, fun hrep x y v ↦ φ.injective ?_⟩
  · have h1 := congrArg φ (hrep x y (φ.symm v'))
    simp only [map_sub, map_add, h.1, h.2, φ.apply_symm_apply] at h1
    exact h1
  · simp only [map_sub, map_add, h.1, h.2]
    exact hrep x y (φ v)

/-- The *negative dual map* `A →ₗ[R] Module.End R (Module.Dual R V)` of
`l : A →ₗ[R] Module.End R V`, characterized by `(negDualMap l x u) v = -u (l x v)`. -/
@[expose] def negDualMap (l : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  -(Module.Dual.transpose ∘ₗ l)

/-- Definitional unfolding of `PaperLib.LeftAlia.negDualMap`. -/
theorem negDualMap_def (l : A →ₗ[R] Module.End R V) :
    negDualMap l = -(Module.Dual.transpose ∘ₗ l) := rfl

@[simp, grind =] theorem negDualMap_apply (l : A →ₗ[R] Module.End R V) (x : A)
    (u : Module.Dual R V) (v : V) : negDualMap l x u v = -u (l x v) := rfl

@[simp, grind =] theorem negDualMap_zero : negDualMap (0 : A →ₗ[R] Module.End R V) = 0 := by
  ext x u v; simp

@[simp, grind =] theorem negDualMap_add (l₁ l₂ : A →ₗ[R] Module.End R V) :
    negDualMap (l₁ + l₂) = negDualMap l₁ + negDualMap l₂ := by ext x u v; simp [add_comm]

@[simp, grind =] theorem negDualMap_sub (l₁ l₂ : A →ₗ[R] Module.End R V) :
    negDualMap (l₁ - l₂) = negDualMap l₁ - negDualMap l₂ := by
  ext x u v; simp [sub_eq_add_neg, add_comm]

@[simp, grind =] theorem negDualMap_neg (l : A →ₗ[R] Module.End R V) :
    negDualMap (-l) = -negDualMap l := by ext x u v; simp

@[simp, grind =] theorem negDualMap_smul (c : R) (l : A →ₗ[R] Module.End R V) :
    negDualMap (c • l) = c • negDualMap l := by ext x u v; simp

/-- Pull back a dual-space operator family `l : B →ₗ[R] Module.End R (Module.Dual R A)` onto `A`
along `Module.evalEquiv R A : A ≃ₗ[R] Module.Dual R (Module.Dual R A)`, characterized by
`f (evalDualAction l b x) = -(l b f) x` for all `f : Module.Dual R A`, `b : B`, and `x : A`. -/
@[expose] noncomputable def evalDualAction [Module.IsReflexive R A]
    (l : B →ₗ[R] Module.End R (Module.Dual R A)) : B →ₗ[R] Module.End R A :=
  (Module.evalEquiv R A).symm.conj.toLinearMap ∘ₗ negDualMap l

/-- Definitional unfolding of `PaperLib.LeftAlia.evalDualAction`. -/
theorem evalDualAction_def [Module.IsReflexive R A]
    (l : B →ₗ[R] Module.End R (Module.Dual R A)) :
    evalDualAction l = (Module.evalEquiv R A).symm.conj.toLinearMap ∘ₗ negDualMap l := rfl

/-- Pointwise evaluation formula for `PaperLib.LeftAlia.evalDualAction`. -/
theorem evalDualAction_apply [Module.IsReflexive R A]
    (l : B →ₗ[R] Module.End R (Module.Dual R A)) (b : B) (x : A) :
    evalDualAction l b x =
      (Module.evalEquiv R A).symm (negDualMap l b (Module.evalEquiv R A x)) := rfl

@[simp, grind =] theorem apply_evalDualAction [Module.IsReflexive R A]
    (l : B →ₗ[R] Module.End R (Module.Dual R A)) (b : B) (x : A) (f : Module.Dual R A) :
    f (evalDualAction l b x) = -(l b f) x := by
  rw [evalDualAction_apply, Module.apply_evalEquiv_symm_apply, negDualMap_apply]; rfl

@[simp, grind =] theorem evalDualAction_zero [Module.IsReflexive R A] :
    evalDualAction (0 : B →ₗ[R] Module.End R (Module.Dual R A)) = 0 := by
  rw [evalDualAction_def, negDualMap_zero, LinearMap.comp_zero]

@[simp, grind =] theorem evalDualAction_add [Module.IsReflexive R A]
    (l₁ l₂ : B →ₗ[R] Module.End R (Module.Dual R A)) :
    evalDualAction (l₁ + l₂) = evalDualAction l₁ + evalDualAction l₂ := by
  rw [evalDualAction_def, negDualMap_add, LinearMap.comp_add]; rfl

@[simp, grind =] theorem evalDualAction_sub [Module.IsReflexive R A]
    (l₁ l₂ : B →ₗ[R] Module.End R (Module.Dual R A)) :
    evalDualAction (l₁ - l₂) = evalDualAction l₁ - evalDualAction l₂ := by
  rw [evalDualAction_def, negDualMap_sub, LinearMap.comp_sub]; rfl

@[simp, grind =] theorem evalDualAction_neg [Module.IsReflexive R A]
    (l : B →ₗ[R] Module.End R (Module.Dual R A)) :
    evalDualAction (-l) = -evalDualAction l := by
  rw [evalDualAction_def, negDualMap_neg, LinearMap.comp_neg]; rfl

@[simp, grind =] theorem evalDualAction_smul [Module.IsReflexive R A]
    (c : R) (l : B →ₗ[R] Module.End R (Module.Dual R A)) :
    evalDualAction (c • l) = c • evalDualAction l := by
  rw [evalDualAction_def, negDualMap_smul, LinearMap.comp_smul]; rfl

/-- Equivalence between `(evalDualAction l, evalDualAction l - evalDualAction r)` on `A` and
`(negDualMap l, negDualMap l - negDualMap r)` on `Module.Dual R (Module.Dual R A)` via
`Module.evalEquiv R A`. -/
theorem evalDualAction_isRepEquiv [Module.IsReflexive R A]
    (l r : B →ₗ[R] Module.End R (Module.Dual R A)) :
    IsRepEquiv (evalDualAction l) (evalDualAction l - evalDualAction r)
      (negDualMap l) (negDualMap l - negDualMap r) (Module.evalEquiv R A) :=
  ⟨fun b x ↦ by simp only [evalDualAction_apply, LinearEquiv.apply_symm_apply],
   fun b x ↦ by
     simp only [LinearMap.sub_apply, map_sub, evalDualAction_apply, LinearEquiv.apply_symm_apply]⟩

end RepresentationDefs

/-! ### 2. Adjoint, Lie, dual, coadjoint, and right-Alia representations -/

section RepConstructions

variable {R A B V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]

/-- Every left-Alia algebra `(A, μ)` has an *adjoint representation* `(leftMul μ, rightMul μ)`
on `A`. -/
theorem IsLeftAlia.isRepresentation_adjoint {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) :
    IsRepresentation μ (leftMul μ) (rightMul μ) := by
  intro x y z
  simp only [leftMul_apply, rightMul_apply]
  apply sub_eq_zero.mp
  have hsub :
      (μ (μ x y) z - μ (μ y x) z) -
        (μ (μ z y) x - μ (μ z x) y + μ (μ x z) y - μ (μ y z) x) =
      (μ (μ x y) z + μ (μ y z) x + μ (μ z x) y) -
        (μ (μ y x) z + μ (μ z y) x + μ (μ x z) y) := by abel
  rw [hsub, hμ x y z, sub_self]

/-- An `R`-bilinear operation `μ` on `A` is left-Alia if and only if `(leftMul μ, rightMul μ)`
is a representation of `(A, μ)` on `A`. -/
theorem isLeftAlia_iff_isRepresentation_adjoint (μ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftAlia μ ↔ IsRepresentation μ (leftMul μ) (rightMul μ) := by
  refine ⟨IsLeftAlia.isRepresentation_adjoint, fun h x y z ↦ ?_⟩
  have hxyz := h x y z
  simp only [leftMul_apply, rightMul_apply] at hxyz
  apply sub_eq_zero.mp
  have hsub :
      (μ (μ x y) z + μ (μ y z) x + μ (μ z x) y) -
        (μ (μ y x) z + μ (μ z y) x + μ (μ x z) y) =
      (μ (μ x y) z - μ (μ y x) z) -
        (μ (μ z y) x - μ (μ z x) y + μ (μ x z) y - μ (μ y z) x) := by abel
  rw [hsub, hxyz, sub_self]

section LieRepresentations

variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Left multiplication of `lieBracket R L` agrees with `LieAlgebra.ad R L`. -/
theorem leftMul_lieBracket :
    leftMul (lieBracket R L) = (LieAlgebra.ad R L : L →ₗ[R] Module.End R L) := by
  ext x y; simp [leftMul_apply, lieBracket_apply, LieAlgebra.ad_apply]

/-- Right multiplication of `lieBracket R L` agrees with `-LieAlgebra.ad R L`. -/
theorem rightMul_lieBracket :
    rightMul (lieBracket R L) = -(LieAlgebra.ad R L : L →ₗ[R] Module.End R L) := by
  ext y x; simp [rightMul_apply, lieBracket_apply, LieAlgebra.ad_apply, lie_skew]

/-- A Lie algebra representation `ρ : L →ₗ[R] Module.End R V` induces the left-Alia
representation `(ρ, -ρ)` of `(L, lieBracket R L)` on `V`. -/
theorem isRepresentation_lie_neg (ρ : L →ₗ[R] Module.End R V)
    (hρ : ∀ x y : L, ∀ v : V, ρ ⁅x, y⁆ v = ρ x (ρ y v) - ρ y (ρ x v)) :
    IsRepresentation (lieBracket R L) ρ (-ρ) := by
  intro x y v
  simp only [lieBracket_apply]
  rw [← lie_skew y x, map_neg, LinearMap.neg_apply, sub_neg_eq_add, hρ x y v]
  simp only [LinearMap.neg_apply, map_neg]; abel

/-- A Lie algebra representation `ρ : L →ₗ[R] Module.End R V` induces the left-Alia
representation `(ρ, (2 : R) • ρ)` of `(L, lieBracket R L)` on `V`. -/
theorem isRepresentation_lie_two (ρ : L →ₗ[R] Module.End R V)
    (hρ : ∀ x y : L, ∀ v : V, ρ ⁅x, y⁆ v = ρ x (ρ y v) - ρ y (ρ x v)) :
    IsRepresentation (lieBracket R L) ρ ((2 : R) • ρ) := by
  intro x y v
  simp only [lieBracket_apply]
  rw [← lie_skew y x, map_neg, LinearMap.neg_apply, sub_neg_eq_add, hρ x y v, two_smul R ρ]
  simp only [LinearMap.add_apply, map_add]; abel

/-- Any `LieModule R L V` induces the left-Alia representation `(toEnd, -toEnd)` of
`(L, lieBracket R L)` on `V`. -/
theorem isRepresentation_lieModule_neg [LieRingModule L V] [LieModule R L V] :
    IsRepresentation (lieBracket R L) (LieModule.toEnd R L V : L →ₗ[R] Module.End R V)
      (-(LieModule.toEnd R L V : L →ₗ[R] Module.End R V)) :=
  isRepresentation_lie_neg _ fun x y v ↦ by simp

/-- Any `LieModule R L V` induces the left-Alia representation `(toEnd, (2 : R) • toEnd)` of
`(L, lieBracket R L)` on `V`. -/
theorem isRepresentation_lieModule_two [LieRingModule L V] [LieModule R L V] :
    IsRepresentation (lieBracket R L) (LieModule.toEnd R L V : L →ₗ[R] Module.End R V)
      ((2 : R) • (LieModule.toEnd R L V : L →ₗ[R] Module.End R V)) :=
  isRepresentation_lie_two _ fun x y v ↦ by simp

end LieRepresentations

/-- **Dual representation**: if `(l, r, V)` is a representation of `(A, μ)`, then
`(negDualMap l, negDualMap l - negDualMap r, Module.Dual R V)` is also a representation of
`(A, μ)`. -/
theorem IsRepresentation.dual {μ : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}
    (h : IsRepresentation μ l r) :
    IsRepresentation μ (negDualMap l) (negDualMap l - negDualMap r) := by
  intro x y u
  ext v
  have hdiff : ∀ (a b : A),
      (negDualMap l - negDualMap r) a ((negDualMap l - negDualMap r) b u) v -
        (negDualMap l - negDualMap r) a (negDualMap l b u) v =
      u (r b (r a v) - r b (l a v)) := fun a b ↦ by
    simp only [LinearMap.sub_apply, negDualMap_apply, map_sub]; abel
  have hrep := congrArg u (h x y v)
  simp only [map_sub, map_add] at hrep
  change negDualMap l (μ x y) u v - negDualMap l (μ y x) u v =
    (negDualMap l - negDualMap r) x ((negDualMap l - negDualMap r) y u) v -
      (negDualMap l - negDualMap r) y ((negDualMap l - negDualMap r) x u) v +
      (negDualMap l - negDualMap r) y (negDualMap l x u) v -
      (negDualMap l - negDualMap r) x (negDualMap l y u) v
  have hlhs : negDualMap l (μ x y) u v - negDualMap l (μ y x) u v =
      -(u (l (μ x y) v) - u (l (μ y x) v)) := by simp only [negDualMap_apply]; abel
  have hrhs :
      (negDualMap l - negDualMap r) x ((negDualMap l - negDualMap r) y u) v -
        (negDualMap l - negDualMap r) y ((negDualMap l - negDualMap r) x u) v +
        (negDualMap l - negDualMap r) y (negDualMap l x u) v -
        (negDualMap l - negDualMap r) x (negDualMap l y u) v =
      u (r y (r x v) - r y (l x v)) - u (r x (r y v) - r x (l y v)) := by
    rw [← hdiff x y, ← hdiff y x]; abel
  rw [hlhs, hrhs, hrep]
  simp only [map_sub]; abel

/-- **Coadjoint representation**: every left-Alia algebra `(A, μ)` acts on `Module.Dual R A`
via `(negDualMap (leftMul μ), negDualMap (leftMul μ) - negDualMap (rightMul μ))`. -/
theorem IsLeftAlia.isRepresentation_coadjoint {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) :
    IsRepresentation μ (negDualMap (leftMul μ))
      (negDualMap (leftMul μ) - negDualMap (rightMul μ)) :=
  hμ.isRepresentation_adjoint.dual

/-- If `(l, r)` is a representation of `(B, μ)` on `Module.Dual R A` and `A` is reflexive, then
`(evalDualAction l, evalDualAction l - evalDualAction r)` is a representation of `(B, μ)`
on `A`. -/
theorem isRepresentation_evalDualAction [Module.IsReflexive R A]
    {μ : B →ₗ[R] B →ₗ[R] B} {l r : B →ₗ[R] Module.End R (Module.Dual R A)}
    (h : IsRepresentation μ l r) :
    IsRepresentation μ (evalDualAction l) (evalDualAction l - evalDualAction r) :=
  (evalDualAction_isRepEquiv l r).isRepresentation_iff μ |>.mpr h.dual

/-- Specialization of `isRepresentation_evalDualAction` to a finitely generated free
`R`-module `A`. -/
theorem isRepresentation_evalDualAction_of_free [Module.Free R A] [Module.Finite R A]
    {μ : B →ₗ[R] B →ₗ[R] B} {l r : B →ₗ[R] Module.End R (Module.Dual R A)}
    (h : IsRepresentation μ l r) :
    IsRepresentation μ (evalDualAction l) (evalDualAction l - evalDualAction r) :=
  isRepresentation_evalDualAction h

/-- Coadjoint representation of a left-Alia algebra `(Module.Dual R A, μDual)` pulled back onto
a reflexive `R`-module `A` via `evalDualAction`. -/
theorem IsLeftAlia.isRepresentation_coadjoint_evalDualAction [Module.IsReflexive R A]
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hμ : IsLeftAlia μDual) :
    IsRepresentation μDual (evalDualAction (leftMul μDual))
      (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) :=
  isRepresentation_evalDualAction hμ.isRepresentation_adjoint

/-- Left multiplication of `μ.flip` equals right multiplication of `μ`. -/
theorem leftMul_flip (μ : A →ₗ[R] A →ₗ[R] A) : leftMul μ.flip = rightMul μ := rfl

/-- Right multiplication of `μ.flip` equals left multiplication of `μ`. -/
theorem rightMul_flip (μ : A →ₗ[R] A →ₗ[R] A) : rightMul μ.flip = leftMul μ := rfl

/-- A pair of `R`-linear maps `l, r : A →ₗ[R] Module.End R V` forms a *right-Alia
representation* of `(A, μ)` on `V` if for all `x, y : A` and `v : V`,
`r (μ x y) v - r (μ y x) v = l y (l x v) - l x (l y v) + l x (r y v) - l y (r x v)`. -/
@[expose] def IsRightAliaRepresentation (μ : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, ∀ v : V,
    r (μ x y) v - r (μ y x) v = l y (l x v) - l x (l y v) + l x (r y v) - l y (r x v)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsRightAliaRepresentation`. -/
theorem isRightAliaRepresentation_def (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    IsRightAliaRepresentation μ l r ↔
      ∀ x y : A, ∀ v : V,
        r (μ x y) v - r (μ y x) v = l y (l x v) - l x (l y v) + l x (r y v) - l y (r x v) :=
  Iff.rfl

@[grind =] theorem isRightAliaRepresentation_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) :
    IsRightAliaRepresentation μ l r ↔
      ∀ x y : A, ∀ v : V,
        r (μ x y) v - r (μ y x) v = l y (l x v) - l x (l y v) + l x (r y v) - l y (r x v) :=
  Iff.rfl

/-- Right-Alia representations of `(A, μ)` coincide with left-Alia representations of the
opposite algebra `(A, μ.flip)` with `(l, r)` swapped to `(r, l)`. -/
theorem isRightAliaRepresentation_iff_isRepresentation_flip (μ : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) :
    IsRightAliaRepresentation μ l r ↔ IsRepresentation μ.flip r l :=
  ⟨fun h x y v ↦ h y x v, fun h x y v ↦ h y x v⟩

/-- Every right-Alia algebra `(A, μ)` has an adjoint right-Alia representation
`(leftMul μ, rightMul μ)` on `A`. -/
theorem IsRightAlia.isRightAliaRepresentation_adjoint {μ : A →ₗ[R] A →ₗ[R] A}
    (hμ : IsRightAlia μ) : IsRightAliaRepresentation μ (leftMul μ) (rightMul μ) := by
  rw [isRightAliaRepresentation_iff_isRepresentation_flip]
  exact ((isRightAlia_iff_isLeftAlia_flip μ).mp hμ).isRepresentation_adjoint

/-- Dual of a right-Alia representation: if `(l, r, V)` is a right-Alia representation of
`(A, μ)`, then `(negDualMap r - negDualMap l, negDualMap r, Module.Dual R V)` is also a
right-Alia representation of `(A, μ)`. -/
theorem IsRightAliaRepresentation.dual {μ : A →ₗ[R] A →ₗ[R] A}
    {l r : A →ₗ[R] Module.End R V} (h : IsRightAliaRepresentation μ l r) :
    IsRightAliaRepresentation μ (negDualMap r - negDualMap l) (negDualMap r) := by
  rw [isRightAliaRepresentation_iff_isRepresentation_flip] at h ⊢
  exact h.dual

/-- Coadjoint right-Alia representation of a right-Alia algebra `(A, μ)`:
`(negDualMap (rightMul μ) - negDualMap (leftMul μ), negDualMap (rightMul μ), Module.Dual R A)`. -/
theorem IsRightAlia.isRightAliaRepresentation_coadjoint {μ : A →ₗ[R] A →ₗ[R] A}
    (hμ : IsRightAlia μ) :
    IsRightAliaRepresentation μ (negDualMap (rightMul μ) - negDualMap (leftMul μ))
      (negDualMap (rightMul μ)) :=
  hμ.isRightAliaRepresentation_adjoint.dual

end RepConstructions

/-! ### 3. Matched pairs and semi-direct products -/

section MatchedPairs

variable {R A B V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]

/-- The matched-pair bilinear bracket on `A × B` defined by
`[(x, a), (y, b)] = (μA x y + lB a y + rB b x, μB a b + lA x b + rA y a)`. -/
@[expose] def matchedPairBracket (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  LinearMap.mk₂ R
    (fun u v ↦
      (μA u.1 v.1 + lB u.2 v.1 + rB v.2 u.1, μB u.2 v.2 + lA u.1 v.2 + rA v.1 u.2))
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply] <;> abel)
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply] <;> abel)
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])

/-- Definitional unfolding of `PaperLib.LeftAlia.matchedPairBracket`. -/
theorem matchedPairBracket_def (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (u v : A × B) :
    matchedPairBracket μA μB lA rA lB rB u v =
      (μA u.1 v.1 + lB u.2 v.1 + rB v.2 u.1, μB u.2 v.2 + lA u.1 v.2 + rA v.1 u.2) := rfl

@[simp, grind =] theorem matchedPairBracket_apply (μA : A →ₗ[R] A →ₗ[R] A)
    (μB : B →ₗ[R] B →ₗ[R] B) (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    (x y : A) (a b : B) :
    matchedPairBracket μA μB lA rA lB rB (x, a) (y, b) =
      (μA x y + lB a y + rB b x, μB a b + lA x b + rA y a) := rfl

/-- Restriction of `matchedPairBracket` to `A × {0}` recovers `μA`. -/
theorem matchedPairBracket_inl_inl (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (x y : A) :
    matchedPairBracket μA μB lA rA lB rB (x, 0) (y, 0) = (μA x y, 0) := by simp

/-- Restriction of `matchedPairBracket` to `{0} × B` recovers `μB`. -/
theorem matchedPairBracket_inr_inr (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (a b : B) :
    matchedPairBracket μA μB lA rA lB rB (0, a) (0, b) = (0, μB a b) := by simp

/-- Mixed product `[(x, 0), (0, b)]` in `matchedPairBracket` equals `(rB b x, lA x b)`. -/
theorem matchedPairBracket_inl_inr (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (x : A) (b : B) :
    matchedPairBracket μA μB lA rA lB rB (x, 0) (0, b) = (rB b x, lA x b) := by simp

/-- Mixed product `[(0, a), (y, 0)]` in `matchedPairBracket` equals `(lB a y, rA y a)`. -/
theorem matchedPairBracket_inr_inl (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (a : B) (y : A) :
    matchedPairBracket μA μB lA rA lB rB (0, a) (y, 0) = (lB a y, rA y a) := by simp

/-- `(μA, μB, lA, rA, lB, rB)` forms a *matched pair of left-Alia algebras* if
`matchedPairBracket μA μB lA rA lB rB` satisfies `IsLeftAlia`. -/
@[expose] def IsMatchedPair (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) : Prop :=
  IsLeftAlia (matchedPairBracket μA μB lA rA lB rB)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsMatchedPair`. -/
theorem isMatchedPair_def (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPair μA μB lA rA lB rB ↔ IsLeftAlia (matchedPairBracket μA μB lA rA lB rB) :=
  Iff.rfl

@[simp, grind =] theorem isMatchedPair_iff (μA : A →ₗ[R] A →ₗ[R] A)
    (μB : B →ₗ[R] B →ₗ[R] B) (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPair μA μB lA rA lB rB ↔ IsLeftAlia (matchedPairBracket μA μB lA rA lB rB) :=
  Iff.rfl

/-- The directed matched-pair compatibility identity valued in `A`:
`rB a (μA x y - μA y x) =
  μA ((lB - rB) a y) x + μA ((rB - lB) a x) y + lB ((rA - lA) y a) x + lB ((lA - rA) x a) y`. -/
@[expose] def IsMatchedPairCompat (μA : A →ₗ[R] A →ₗ[R] A) (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) : Prop :=
  ∀ (x y : A) (a : B),
    rB a (μA x y - μA y x) =
      μA ((lB - rB) a y) x + μA ((rB - lB) a x) y +
        lB ((rA - lA) y a) x + lB ((lA - rA) x a) y

/-- Definitional unfolding of `PaperLib.LeftAlia.IsMatchedPairCompat`. -/
theorem isMatchedPairCompat_def (μA : A →ₗ[R] A →ₗ[R] A) (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPairCompat μA lA rA lB rB ↔
      ∀ (x y : A) (a : B),
        rB a (μA x y - μA y x) =
          μA ((lB - rB) a y) x + μA ((rB - lB) a x) y +
            lB ((rA - lA) y a) x + lB ((lA - rA) x a) y := Iff.rfl

@[grind =] theorem isMatchedPairCompat_iff (μA : A →ₗ[R] A →ₗ[R] A)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPairCompat μA lA rA lB rB ↔
      ∀ (x y : A) (a : B),
        rB a (μA x y - μA y x) =
          μA ((lB - rB) a y) x + μA ((rB - lB) a x) y +
            lB ((rA - lA) y a) x + lB ((lA - rA) x a) y := Iff.rfl

/-- `IsMatchedPairCompat` holds automatically when `lB = 0` and `rB = 0`. -/
theorem isMatchedPairCompat_zero_right (μA : A →ₗ[R] A →ₗ[R] A)
    (lA rA : A →ₗ[R] Module.End R B) : IsMatchedPairCompat μA lA rA 0 0 := fun _ _ _ ↦ by simp

/-- `IsMatchedPairCompat` holds automatically when `μA = 0`, `lA = 0`, and `rA = 0`. -/
theorem isMatchedPairCompat_zero_left (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPairCompat (0 : A →ₗ[R] A →ₗ[R] A) 0 0 lB rB := fun _ _ _ ↦ by simp

private theorem symJacobi_cycle {C : Type*} [AddCommGroup C] [Module R C]
    (μ : C →ₗ[R] C →ₗ[R] C) (u v w : C) : symJacobi μ v w u = symJacobi μ u v w := by
  simp only [symJacobi_apply]; abel

private theorem symJacobi_matchedPair_inl_inl_inl (μA : A →ₗ[R] A →ₗ[R] A)
    (μB : B →ₗ[R] B →ₗ[R] B) (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    (x y z : A) :
    symJacobi (matchedPairBracket μA μB lA rA lB rB) (x, 0) (y, 0) (z, 0) =
      (symJacobi μA x y z, 0) := by
  simp only [symJacobi_apply, matchedPairBracket_inl_inl]; ext <;> simp

private theorem symJacobi_matchedPair_inr_inr_inr (μA : A →ₗ[R] A →ₗ[R] A)
    (μB : B →ₗ[R] B →ₗ[R] B) (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    (a b c : B) :
    symJacobi (matchedPairBracket μA μB lA rA lB rB) (0, a) (0, b) (0, c) =
      (0, symJacobi μB a b c) := by
  simp only [symJacobi_apply, matchedPairBracket_inr_inr]; ext <;> simp

private theorem symJacobi_matchedPair_inl_inl_inr (μA : A →ₗ[R] A →ₗ[R] A)
    (μB : B →ₗ[R] B →ₗ[R] B) (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    (x y : A) (a : B) :
    symJacobi (matchedPairBracket μA μB lA rA lB rB) (x, 0) (y, 0) (0, a) =
      (rB a (μA x y - μA y x) -
          (μA ((lB - rB) a y) x + μA ((rB - lB) a x) y +
            lB ((rA - lA) y a) x + lB ((lA - rA) x a) y),
        (lA (μA x y) a - lA (μA y x) a) -
          (rA x (rA y a) - rA y (rA x a) + rA y (lA x a) - rA x (lA y a))) := by
  simp only [symJacobi_apply, matchedPairBracket_apply, map_zero, LinearMap.zero_apply,
    zero_add, add_zero, Prod.mk_sub_mk, sub_zero, Prod.mk_add_mk]
  ext <;> (simp only [LinearMap.sub_apply, map_sub]; abel)

private theorem symJacobi_matchedPair_inr_inr_inl (μA : A →ₗ[R] A →ₗ[R] A)
    (μB : B →ₗ[R] B →ₗ[R] B) (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    (a b : B) (x : A) :
    symJacobi (matchedPairBracket μA μB lA rA lB rB) (0, a) (0, b) (x, 0) =
      ((lB (μB a b) x - lB (μB b a) x) -
          (rB a (rB b x) - rB b (rB a x) + rB b (lB a x) - rB a (lB b x)),
        rA x (μB a b - μB b a) -
          (μB ((lA - rA) x b) a + μB ((rA - lA) x a) b +
            lA ((rB - lB) b x) a + lA ((lB - rB) a x) b)) := by
  simp only [symJacobi_apply, matchedPairBracket_apply, map_zero, LinearMap.zero_apply,
    zero_add, add_zero, Prod.mk_sub_mk, sub_zero, Prod.mk_add_mk]
  ext <;> (simp only [LinearMap.sub_apply, map_sub]; abel)

/-- **Matched-pair characterization**: for left-Alia algebras `(A, μA)` and `(B, μB)`,
`(μA, μB, lA, rA, lB, rB)` is a matched pair of left-Alia algebras if and only if `(lA, rA)` is a
representation of `A`, `(lB, rB)` is a representation of `B`, and both compatibility conditions
`IsMatchedPairCompat μA lA rA lB rB` and `IsMatchedPairCompat μB lB rB lA rA` hold. -/
theorem isMatchedPair_iff_reps_and_compat {μA : A →ₗ[R] A →ₗ[R] A} {μB : B →ₗ[R] B →ₗ[R] B}
    (hA : IsLeftAlia μA) (hB : IsLeftAlia μB)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPair μA μB lA rA lB rB ↔
      IsRepresentation μA lA rA ∧ IsRepresentation μB lB rB ∧
        IsMatchedPairCompat μA lA rA lB rB ∧ IsMatchedPairCompat μB lB rB lA rA := by
  rw [isMatchedPair_def, isLeftAlia_iff_symJacobi_eq_zero]
  set μ := matchedPairBracket μA μB lA rA lB rB
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨hrepA, hrepB, hcA, hcB⟩ u v w ↦ ?_⟩
  · intro x y a
    have hs := congrArg Prod.snd (h (x, 0) (y, 0) (0, a))
    rw [symJacobi_matchedPair_inl_inl_inr] at hs; exact sub_eq_zero.mp hs
  · intro a b x
    have hf := congrArg Prod.fst (h (0, a) (0, b) (x, 0))
    rw [symJacobi_matchedPair_inr_inr_inl] at hf; exact sub_eq_zero.mp hf
  · intro x y a
    have hf := congrArg Prod.fst (h (x, 0) (y, 0) (0, a))
    rw [symJacobi_matchedPair_inl_inl_inr] at hf; exact sub_eq_zero.mp hf
  · intro a b x
    have hs := congrArg Prod.snd (h (0, a) (0, b) (x, 0))
    rw [symJacobi_matchedPair_inr_inr_inl] at hs; exact sub_eq_zero.mp hs
  · have hAAA : ∀ x y z : A, symJacobi μ (x, 0) (y, 0) (z, 0) = 0 := fun x y z ↦ by
      rw [symJacobi_matchedPair_inl_inl_inl, (isLeftAlia_iff_symJacobi_eq_zero μA).mp hA x y z]; rfl
    have hBBB : ∀ a b c : B, symJacobi μ (0, a) (0, b) (0, c) = 0 := fun a b c ↦ by
      rw [symJacobi_matchedPair_inr_inr_inr, (isLeftAlia_iff_symJacobi_eq_zero μB).mp hB a b c]; rfl
    have hAAB : ∀ (x y : A) (a : B), symJacobi μ (x, 0) (y, 0) (0, a) = 0 := fun x y a ↦ by
      rw [symJacobi_matchedPair_inl_inl_inr]
      ext <;> dsimp only [Prod.fst_zero, Prod.snd_zero] <;> exact sub_eq_zero.mpr (by
        first | exact hcA x y a | exact hrepA x y a)
    have hBBA : ∀ (a b : B) (x : A), symJacobi μ (0, a) (0, b) (x, 0) = 0 := fun a b x ↦ by
      rw [symJacobi_matchedPair_inr_inr_inl]
      ext <;> dsimp only [Prod.fst_zero, Prod.snd_zero] <;> exact sub_eq_zero.mpr (by
        first | exact hrepB a b x | exact hcB a b x)
    have hsplit : ∀ p : A × B, p = (p.1, 0) + (0, p.2) := fun p ↦
      Prod.ext (add_zero p.1).symm (zero_add p.2).symm
    conv_lhs => rw [hsplit u, hsplit v, hsplit w]
    simp only [symJacobi_add_left, symJacobi_add_mid, symJacobi_add_right]
    have hABA : symJacobi μ (u.1, 0) (0, v.2) (w.1, 0) = 0 := by
      rw [symJacobi_cycle]; exact hAAB w.1 u.1 v.2
    have hBAA : symJacobi μ (0, u.2) (v.1, 0) (w.1, 0) = 0 := by
      rw [symJacobi_cycle, symJacobi_cycle]; exact hAAB v.1 w.1 u.2
    have hABB : symJacobi μ (u.1, 0) (0, v.2) (0, w.2) = 0 := by
      rw [symJacobi_cycle, symJacobi_cycle]; exact hBBA v.2 w.2 u.1
    have hBAB : symJacobi μ (0, u.2) (v.1, 0) (0, w.2) = 0 := by
      rw [symJacobi_cycle]; exact hBBA w.2 u.2 v.1
    rw [hAAA, hBBB, hAAB, hBBA, hABA, hBAA, hABB, hBAB]; simp

/-- Trivial zero actions form a matched pair of any two left-Alia algebras. -/
theorem isMatchedPair_zero {μA : A →ₗ[R] A →ₗ[R] A} {μB : B →ₗ[R] B →ₗ[R] B}
    (hA : IsLeftAlia μA) (hB : IsLeftAlia μB) :
    IsMatchedPair μA μB (0 : A →ₗ[R] Module.End R B) 0 (0 : B →ₗ[R] Module.End R A) 0 :=
  (isMatchedPair_iff_reps_and_compat hA hB 0 0 0 0).mpr
    ⟨isRepresentation_zero μA, isRepresentation_zero μB,
      isMatchedPairCompat_zero_right μA 0 0, isMatchedPairCompat_zero_right μB 0 0⟩

/-- The semi-direct product bracket on `A × V` associated to `μ : A →ₗ[R] A →ₗ[R] A` and
`l, r : A →ₗ[R] Module.End R V`, defined by `[(x, u), (y, v)]_d = (μ x y, l x v + r y u)`. -/
@[expose] def semidirectBracket (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  matchedPairBracket μ 0 l r 0 0

/-- Definitional unfolding of `PaperLib.LeftAlia.semidirectBracket`. -/
theorem semidirectBracket_def (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    semidirectBracket μ l r = matchedPairBracket μ 0 l r 0 0 := rfl

@[simp, grind =] theorem semidirectBracket_apply (μ : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) (x y : A) (u v : V) :
    semidirectBracket μ l r (x, u) (y, v) = (μ x y, l x v + r y u) := by
  simp [semidirectBracket_def]

/-- For a left-Alia algebra `(A, μ)`, `(l, r)` is a representation of `A` on `V` if and only if
`semidirectBracket μ l r` defines a left-Alia algebra structure on `A × V`. -/
theorem isRepresentation_iff_isLeftAlia_semidirect {μ : A →ₗ[R] A →ₗ[R] A} (hA : IsLeftAlia μ)
    (l r : A →ₗ[R] Module.End R V) :
    IsRepresentation μ l r ↔ IsLeftAlia (semidirectBracket μ l r) := by
  have hmp := isMatchedPair_iff_reps_and_compat hA (isLeftAlia_zero (R := R) (A := V)) l r 0 0
  rw [isMatchedPair_def, ← semidirectBracket_def] at hmp
  exact ⟨fun h ↦ hmp.mpr ⟨h, isRepresentation_zero 0,
      isMatchedPairCompat_zero_right μ l r, isMatchedPairCompat_zero_left l r⟩,
    fun h ↦ (hmp.mp h).1⟩

/-- If `(l, r)` is a representation of a left-Alia algebra `(A, μ)` on `V`, then
`semidirectBracket μ l r` makes `A × V` a left-Alia algebra. -/
theorem IsRepresentation.isLeftAlia_semidirect {μ : A →ₗ[R] A →ₗ[R] A} (hA : IsLeftAlia μ)
    {l r : A →ₗ[R] Module.End R V} (h : IsRepresentation μ l r) :
    IsLeftAlia (semidirectBracket μ l r) :=
  (isRepresentation_iff_isLeftAlia_semidirect hA l r).mp h

end MatchedPairs

/-! ### 4. Nontrivial positive and negative witnesses over `ℚ` -/

section Witnesses

private def e₀Rat : Fin 3 → ℚ := Pi.single (0 : Fin 3) (1 : ℚ)

private def e₁Rat : Fin 3 → ℚ := Pi.single (1 : Fin 3) (1 : ℚ)

private def e₂Rat : Fin 3 → ℚ := Pi.single (2 : Fin 3) (1 : ℚ)

/-- Adjoint representation of `witnessBracketRat` on `Fin 3 → ℚ`. -/
theorem isRepresentation_adjoint_witnessBracketRat :
    IsRepresentation witnessBracketRat (leftMul witnessBracketRat) (rightMul witnessBracketRat) :=
  isLeftAlia_witnessBracketRat.isRepresentation_adjoint

/-- Coadjoint representation of `witnessBracketRat` on `Module.Dual ℚ (Fin 3 → ℚ)`. -/
theorem isRepresentation_coadjoint_witnessBracketRat :
    IsRepresentation witnessBracketRat (negDualMap (leftMul witnessBracketRat))
      (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat)) :=
  isLeftAlia_witnessBracketRat.isRepresentation_coadjoint

/-- Semi-direct product left-Alia algebra on `(Fin 3 → ℚ) × Module.Dual ℚ (Fin 3 → ℚ)` formed
by the coadjoint representation of `witnessBracketRat`. -/
theorem isLeftAlia_semidirect_coadjoint_witnessBracketRat :
    IsLeftAlia (semidirectBracket witnessBracketRat (negDualMap (leftMul witnessBracketRat))
      (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat))) :=
  isRepresentation_coadjoint_witnessBracketRat.isLeftAlia_semidirect isLeftAlia_witnessBracketRat

/-- Negative witness for `IsRepresentation`: `(leftMul witnessBracketRat, 0)` fails to be a
representation of `(Fin 3 → ℚ, witnessBracketRat)`. -/
theorem not_isRepresentation_leftMul_zero_witnessRat :
    ¬ IsRepresentation witnessBracketRat (leftMul witnessBracketRat) 0 := by
  intro h
  have h1 := congrFun (h e₀Rat e₁Rat e₂Rat) 1
  simp [e₀Rat, e₁Rat, e₂Rat] at h1

/-- Canonical `ℚ`-linear isomorphism `(Fin 3 → ℚ) ≃ₗ[ℚ] Module.Dual ℚ (Fin 3 → ℚ)` induced by
the standard dot pairing. -/
@[expose] def dotDualEquivRat : (Fin 3 → ℚ) ≃ₗ[ℚ] Module.Dual ℚ (Fin 3 → ℚ) where
  toFun b :=
    { toFun := fun x ↦ b 0 * x 0 + b 1 * x 1 + b 2 * x 2
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  invFun u := fun k ↦ u (Pi.single k 1)
  left_inv b := by ext k; fin_cases k <;> simp
  right_inv u := by
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = x 0 • e₀Rat + x 1 • e₁Rat + x 2 • e₂Rat := by
      ext k; fin_cases k <;> simp [e₀Rat, e₁Rat, e₂Rat]
    change u (Pi.single 0 1) * x 0 + u (Pi.single 1 1) * x 1 + u (Pi.single 2 1) * x 2 = u x
    calc
      u (Pi.single 0 1) * x 0 + u (Pi.single 1 1) * x 1 + u (Pi.single 2 1) * x 2
          = u (x 0 • e₀Rat + x 1 • e₁Rat + x 2 • e₂Rat) := by
          simp only [map_add, map_smul, smul_eq_mul, e₀Rat, e₁Rat, e₂Rat]; ring
      _ = u x := by rw [← hx]
  map_add' a b := LinearMap.ext fun x ↦ by simp; ring
  map_smul' r a := LinearMap.ext fun x ↦ by simp; ring

@[simp, grind =] theorem dotDualEquivRat_apply (b x : Fin 3 → ℚ) :
    dotDualEquivRat b x = b 0 * x 0 + b 1 * x 1 + b 2 * x 2 := rfl

@[simp, grind =] theorem dotDualEquivRat_symm_apply (u : Module.Dual ℚ (Fin 3 → ℚ)) (k : Fin 3) :
    dotDualEquivRat.symm u k = u (Pi.single k 1) := rfl

/-- Explicit left coadjoint action of `witnessBracketRat` transported onto `Fin 3 → ℚ` via
`dotDualEquivRat`. -/
@[expose] def witnessCoadjointLeftRat : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x b k ↦
      if k = 0 then -(b 0 * x 0 + b 1 * (x 0 + x 1) + b 2 * (x 0 + x 2))
      else -(b 0 * (x 0 + x 1 + x 2) + b 1 * (x 1 + x 2) + b 2 * (x 1 + x 2)))
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)

@[simp, grind =] theorem witnessCoadjointLeftRat_apply (x b : Fin 3 → ℚ) (k : Fin 3) :
    witnessCoadjointLeftRat x b k =
      if k = 0 then -(b 0 * x 0 + b 1 * (x 0 + x 1) + b 2 * (x 0 + x 2))
      else -(b 0 * (x 0 + x 1 + x 2) + b 1 * (x 1 + x 2) + b 2 * (x 1 + x 2)) := rfl

/-- Explicit right coadjoint action of `witnessBracketRat` transported onto `Fin 3 → ℚ` via
`dotDualEquivRat`. -/
@[expose] def witnessCoadjointRightRat : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x b k ↦
      if k = 0 then b 0 * (x 1 + x 2) - b 1 * x 1 - b 2 * x 2
      else if k = 1 then -b 0 * x 0 + b 1 * x 0
      else -b 0 * x 0 + b 2 * x 0)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)

@[simp, grind =] theorem witnessCoadjointRightRat_apply (x b : Fin 3 → ℚ) (k : Fin 3) :
    witnessCoadjointRightRat x b k =
      if k = 0 then b 0 * (x 1 + x 2) - b 1 * x 1 - b 2 * x 2
      else if k = 1 then -b 0 * x 0 + b 1 * x 0
      else -b 0 * x 0 + b 2 * x 0 := rfl

/-- `dotDualEquivRat` intertwines `(witnessCoadjointLeftRat, witnessCoadjointRightRat)` with the
coadjoint representation of `witnessBracketRat`. -/
theorem witnessCoadjointRat_isRepEquiv :
    IsRepEquiv witnessCoadjointLeftRat witnessCoadjointRightRat
      (negDualMap (leftMul witnessBracketRat))
      (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat))
      dotDualEquivRat := by
  refine ⟨fun x b ↦ LinearMap.ext fun y ↦ ?_, fun x b ↦ LinearMap.ext fun y ↦ ?_⟩ <;>
    simp [LinearMap.sub_apply] <;> ring

/-- `(witnessCoadjointLeftRat, witnessCoadjointRightRat)` is a representation of
`witnessBracketRat` on `Fin 3 → ℚ`. -/
theorem isRepresentation_witnessCoadjointRat :
    IsRepresentation witnessBracketRat witnessCoadjointLeftRat witnessCoadjointRightRat :=
  (witnessCoadjointRat_isRepEquiv.isRepresentation_iff witnessBracketRat).mpr
    isRepresentation_coadjoint_witnessBracketRat

/-- Concrete 3-dimensional commutative left-Alia bracket on `Fin 3 → ℚ` given by
`[a, b] = ![a 0 * b 0, 0, 0]`. -/
@[expose] def witnessDualBracketRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun a b k ↦ if k = 0 then a 0 * b 0 else 0)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

@[simp, grind =] theorem witnessDualBracketRat_apply (a b : Fin 3 → ℚ) (k : Fin 3) :
    witnessDualBracketRat a b k = if k = 0 then a 0 * b 0 else 0 := rfl

/-- `witnessDualBracketRat` defines a nonzero left-Alia algebra on `Fin 3 → ℚ`. -/
theorem isLeftAlia_witnessDualBracketRat : IsLeftAlia witnessDualBracketRat :=
  isLeftAlia_of_comm fun a b ↦ by ext k; simp [mul_comm]

/-- Coadjoint left action of `witnessDualBracketRat` on `Fin 3 → ℚ`. -/
@[expose] def witnessDualCoadjointLeftRat : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun a x k ↦ if k = 0 then -(a 0 * x 0) else 0)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

@[simp, grind =] theorem witnessDualCoadjointLeftRat_apply (a x : Fin 3 → ℚ) (k : Fin 3) :
    witnessDualCoadjointLeftRat a x k = if k = 0 then -(a 0 * x 0) else 0 := rfl

/-- `(witnessDualCoadjointLeftRat, 0)` is a representation of `witnessDualBracketRat` on
`Fin 3 → ℚ`. -/
theorem isRepresentation_witnessDualCoadjointRat :
    IsRepresentation witnessDualBracketRat witnessDualCoadjointLeftRat 0 := by
  intro a b x; ext k; fin_cases k <;> simp; ring

/-- Positive witness of a nontrivial 3-dimensional matched pair of left-Alia algebras over `ℚ`,
with both brackets (`witnessBracketRat`, `witnessDualBracketRat`) and mutual actions
(`witnessCoadjointLeftRat`, `witnessCoadjointRightRat`, `witnessDualCoadjointLeftRat`) nonzero. -/
theorem isMatchedPair_witnessRat :
    IsMatchedPair witnessBracketRat witnessDualBracketRat
      witnessCoadjointLeftRat witnessCoadjointRightRat witnessDualCoadjointLeftRat 0 := by
  rw [isMatchedPair_iff_reps_and_compat isLeftAlia_witnessBracketRat
    isLeftAlia_witnessDualBracketRat]
  refine ⟨isRepresentation_witnessCoadjointRat, isRepresentation_witnessDualCoadjointRat, ?_, ?_⟩
  · intro x y a; ext k
    fin_cases k <;> simp [LinearMap.neg_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      witnessBracketRat_apply_zero, witnessBracketRat_apply_one,
      witnessBracketRat_apply_two] <;> ring
  · intro a b x; ext k
    fin_cases k <;> simp [LinearMap.neg_apply] <;> ring

/-- Nonzero witness checks for the components of `isMatchedPair_witnessRat`. -/
theorem witnessDual_nonzero_witnessRat :
    witnessDualBracketRat ≠ 0 ∧ witnessCoadjointLeftRat ≠ 0 ∧
      witnessCoadjointRightRat ≠ 0 ∧ witnessDualCoadjointLeftRat ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · have h0 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀Rat) e₀Rat) 0
    simp [e₀Rat] at h0
  · have h0 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀Rat) e₀Rat) 0
    simp [e₀Rat] at h0
  · have h0 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₁Rat) e₀Rat) 0
    simp [e₁Rat, e₀Rat] at h0
  · have h0 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀Rat) e₀Rat) 0
    simp [e₀Rat] at h0

/-- Concrete 3-dimensional commutative left-Alia bracket on `Fin 3 → ℚ` given by
`[a, b] = ![0, a 1 * b 1, 0]`, incompatible with `witnessBracketRat`. -/
@[expose] def incompatDualBracketRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun a b k ↦ if k = 1 then a 1 * b 1 else 0)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

@[simp, grind =] theorem incompatDualBracketRat_apply (a b : Fin 3 → ℚ) (k : Fin 3) :
    incompatDualBracketRat a b k = if k = 1 then a 1 * b 1 else 0 := rfl

/-- `incompatDualBracketRat` defines a left-Alia algebra on `Fin 3 → ℚ`. -/
theorem isLeftAlia_incompatDualBracketRat : IsLeftAlia incompatDualBracketRat :=
  isLeftAlia_of_comm fun a b ↦ by ext k; simp [mul_comm]

/-- Coadjoint left action of `incompatDualBracketRat` on `Fin 3 → ℚ`. -/
@[expose] def incompatDualCoadjointLeftRat : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun a x k ↦ if k = 1 then -(a 1 * x 1) else 0)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

@[simp, grind =] theorem incompatDualCoadjointLeftRat_apply (a x : Fin 3 → ℚ) (k : Fin 3) :
    incompatDualCoadjointLeftRat a x k = if k = 1 then -(a 1 * x 1) else 0 := rfl

/-- `(incompatDualCoadjointLeftRat, 0)` is a representation of `incompatDualBracketRat` on
`Fin 3 → ℚ`. -/
theorem isRepresentation_incompatDualCoadjointRat :
    IsRepresentation incompatDualBracketRat incompatDualCoadjointLeftRat 0 := by
  intro a b x; ext k; fin_cases k <;> simp; ring

/-- Negative witness for `IsMatchedPair`: all constituent left-Alia algebra and representation
hypotheses hold, yet `IsMatchedPairCompat` fails so the sextuple is not a matched pair. -/
theorem not_isMatchedPair_incompatRat :
    ¬ IsMatchedPair witnessBracketRat incompatDualBracketRat
      witnessCoadjointLeftRat witnessCoadjointRightRat incompatDualCoadjointLeftRat 0 := by
  rw [isMatchedPair_iff_reps_and_compat isLeftAlia_witnessBracketRat
    isLeftAlia_incompatDualBracketRat]
  rintro ⟨_, _, hcA, _⟩
  have h0 := congrFun (hcA e₁Rat e₂Rat e₁Rat) 0
  simp [e₁Rat, e₂Rat] at h0

/-- Applying `isRepresentation_evalDualAction_of_free` to the coadjoint representation of
`witnessBracketRat` yields a representation of `witnessBracketRat` back on `Fin 3 → ℚ`. -/
theorem isRepresentation_evalDualAction_coadjoint_witnessRat :
    IsRepresentation witnessBracketRat
      (evalDualAction (negDualMap (leftMul witnessBracketRat)))
      (evalDualAction (negDualMap (leftMul witnessBracketRat)) -
        evalDualAction (negDualMap (leftMul witnessBracketRat) -
          negDualMap (rightMul witnessBracketRat))) :=
  isRepresentation_evalDualAction_of_free isRepresentation_coadjoint_witnessBracketRat

end Witnesses

end PaperLib.LeftAlia
