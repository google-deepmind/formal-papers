module

public import PaperLib.Algebra.HomAlgebra.Representation

import Mathlib.Tactic.FinCases

/-!
# Matched Pairs and Bicrossed Products of Hom-Algebras

Coordinate-free matched-pair theory and bicrossed products on `A × B` over any commutative ring
`R` for commutative Hom-associative algebras, Hom-Lie algebras, transposed Hom-Poisson algebras,
Hom-pre-Lie algebras, and Hom-pre-Lie Poisson algebras, together with sub-adjacent matched-pair
reductions and nontrivial / hypothesis-sharpness witnesses.

## Main declarations

- `LinearMap.homBicrossedCommMul`, `LinearMap.homBicrossedLieBr`, `LinearMap.homBicrossedPreLie`,
  `LinearMap.commBracket_homBicrossedPreLie`: bicrossed product operations on `A × B` (paired
  with `LinearMap.homSemidirectAlpha`).
- `LinearMap.IsHomAssocMatchedPair`, `LinearMap.isCommHomAssociative_homBicrossedCommMul_iff`,
  `LinearMap.IsHomAssocMatchedPair.isCommHomAssociative_bicrossed`: matched pairs of commutative
  Hom-associative algebras.
- `LinearMap.IsHomLieMatchedPair`, `LinearMap.isHomLieBracket_homBicrossedLieBr_iff`,
  `LinearMap.IsHomLieMatchedPair.isHomLieBracket_bicrossed`: matched pairs of Hom-Lie algebras.
- `LinearMap.IsTransposedHomPoissonMatchedPair`,
  `LinearMap.isTransposedHomPoisson_homBicrossed_iff`,
  `LinearMap.IsTransposedHomPoissonMatchedPair.isTransposedHomPoisson_bicrossed`: matched pairs of
  transposed Hom-Poisson algebras.
- `LinearMap.IsHomPreLieMatchedPair`, `LinearMap.isHomPreLie_homBicrossedPreLie_iff`,
  `LinearMap.IsHomPreLieMatchedPair.isHomPreLie_bicrossed`,
  `LinearMap.IsHomPreLieMatchedPair.isHomLieMatchedPair_sub`: matched pairs of Hom-pre-Lie
  algebras and sub-adjacent Hom-Lie matched-pair reduction.
- `LinearMap.IsHomPreLiePoissonMatchedPair`, `LinearMap.isHomPreLiePoisson_homBicrossed_iff`,
  `LinearMap.IsHomPreLiePoissonMatchedPair.isHomPreLiePoisson_bicrossed`,
  `LinearMap.IsHomPreLiePoissonMatchedPair.isTransposedHomPoissonMatchedPair_sub`: matched pairs
  of Hom-pre-Lie Poisson algebras and sub-adjacent transposed Hom-Poisson matched-pair reduction.
- `LinearMap.matchedWitnessSA`, `LinearMap.matchedWitnessSB`, `LinearMap.matchedWitnessLA`,
  `LinearMap.matchedWitnessLB`, `LinearMap.isHomPreLiePoissonMatchedPair_witness`,
  `LinearMap.isTransposedHomPoissonMatchedPair_witness`, `LinearMap.matchedWitness_nontrivial`,
  `LinearMap.thpMatchedNeg_not_isTransposedHomPoissonRep`: nontrivial matched-pair witness and
  sharpness counterexample for `IsTransposedHomPoissonRep`.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras
  and bialgebras*, arXiv:2106.03277 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

/-! ### 1. Bicrossed Product Operations on `A × B` -/

section BicrossedOps
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Bicrossed product commutative multiplication on `A × B`:
`(x₁, a₁) · (x₂, a₂) = (μA x₁ x₂ + sB a₁ x₂ + sB a₂ x₁, μB a₁ a₂ + sA x₁ a₂ + sA x₂ a₁)`. -/
def homBicrossedCommMul (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (sA : A →ₗ[R] Module.End R B) (sB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  LinearMap.mk₂ R
    (fun p₁ p₂ ↦ (μA p₁.1 p₂.1 + sB p₁.2 p₂.1 + sB p₂.2 p₁.1,
      μB p₁.2 p₂.2 + sA p₁.1 p₂.2 + sA p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> (simp; abel))
    (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> (simp; abel))
    (fun _ _ _ ↦ by ext <;> simp [smul_add])

theorem homBicrossedCommMul_def (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (sA : A →ₗ[R] Module.End R B) (sB : B →ₗ[R] Module.End R A) (p₁ p₂ : A × B) :
    homBicrossedCommMul μA μB sA sB p₁ p₂ =
      (μA p₁.1 p₂.1 + sB p₁.2 p₂.1 + sB p₂.2 p₁.1,
        μB p₁.2 p₂.2 + sA p₁.1 p₂.2 + sA p₂.1 p₁.2) := rfl

@[simp, grind =] theorem homBicrossedCommMul_apply (μA : A →ₗ[R] A →ₗ[R] A)
    (μB : B →ₗ[R] B →ₗ[R] B) (sA : A →ₗ[R] Module.End R B) (sB : B →ₗ[R] Module.End R A)
    (p₁ p₂ : A × B) :
    homBicrossedCommMul μA μB sA sB p₁ p₂ =
      (μA p₁.1 p₂.1 + sB p₁.2 p₂.1 + sB p₂.2 p₁.1,
        μB p₁.2 p₂.2 + sA p₁.1 p₂.2 + sA p₂.1 p₁.2) := rfl

/-- Bicrossed product Hom-Lie bracket on `A × B`:
`[(x₁, a₁), (x₂, a₂)] = (brA x₁ x₂ + ρB a₁ x₂ - ρB a₂ x₁, brB a₁ a₂ + ρA x₁ a₂ - ρA x₂ a₁)`. -/
def homBicrossedLieBr (brA : A →ₗ[R] A →ₗ[R] A) (brB : B →ₗ[R] B →ₗ[R] B)
    (ρA : A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  LinearMap.mk₂ R
    (fun p₁ p₂ ↦ (brA p₁.1 p₂.1 + ρB p₁.2 p₂.1 - ρB p₂.2 p₁.1,
      brB p₁.2 p₂.2 + ρA p₁.1 p₂.2 - ρA p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> (simp; abel))
    (fun _ _ _ ↦ by ext <;> simp [smul_add, smul_sub])
    (fun _ _ _ ↦ by ext <;> (simp; abel))
    (fun _ _ _ ↦ by ext <;> simp [smul_add, smul_sub])

theorem homBicrossedLieBr_def (brA : A →ₗ[R] A →ₗ[R] A) (brB : B →ₗ[R] B →ₗ[R] B)
    (ρA : A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] Module.End R A) (p₁ p₂ : A × B) :
    homBicrossedLieBr brA brB ρA ρB p₁ p₂ =
      (brA p₁.1 p₂.1 + ρB p₁.2 p₂.1 - ρB p₂.2 p₁.1,
        brB p₁.2 p₂.2 + ρA p₁.1 p₂.2 - ρA p₂.1 p₁.2) := rfl

@[simp, grind =] theorem homBicrossedLieBr_apply (brA : A →ₗ[R] A →ₗ[R] A)
    (brB : B →ₗ[R] B →ₗ[R] B) (ρA : A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] Module.End R A)
    (p₁ p₂ : A × B) :
    homBicrossedLieBr brA brB ρA ρB p₁ p₂ =
      (brA p₁.1 p₂.1 + ρB p₁.2 p₂.1 - ρB p₂.2 p₁.1,
        brB p₁.2 p₂.2 + ρA p₁.1 p₂.2 - ρA p₂.1 p₁.2) := rfl

/-- Bicrossed product Hom-pre-Lie multiplication on `A × B`:
`(x₁, a₁) * (x₂, a₂) = (astA x₁ x₂ + lB a₁ x₂ + rB a₂ x₁, astB a₁ a₂ + lA x₁ a₂ + rA x₂ a₁)`. -/
def homBicrossedPreLie (astA : A →ₗ[R] A →ₗ[R] A) (astB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  LinearMap.mk₂ R
    (fun p₁ p₂ ↦ (astA p₁.1 p₂.1 + lB p₁.2 p₂.1 + rB p₂.2 p₁.1,
      astB p₁.2 p₂.2 + lA p₁.1 p₂.2 + rA p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> (simp; abel))
    (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> (simp; abel))
    (fun _ _ _ ↦ by ext <;> simp [smul_add])

theorem homBicrossedPreLie_def (astA : A →ₗ[R] A →ₗ[R] A) (astB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (p₁ p₂ : A × B) :
    homBicrossedPreLie astA astB lA rA lB rB p₁ p₂ =
      (astA p₁.1 p₂.1 + lB p₁.2 p₂.1 + rB p₂.2 p₁.1,
        astB p₁.2 p₂.2 + lA p₁.1 p₂.2 + rA p₂.1 p₁.2) := rfl

@[simp, grind =] theorem homBicrossedPreLie_apply (astA : A →ₗ[R] A →ₗ[R] A)
    (astB : B →ₗ[R] B →ₗ[R] B) (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    (p₁ p₂ : A × B) :
    homBicrossedPreLie astA astB lA rA lB rB p₁ p₂ =
      (astA p₁.1 p₂.1 + lB p₁.2 p₂.1 + rB p₂.2 p₁.1,
        astB p₁.2 p₂.2 + lA p₁.1 p₂.2 + rA p₂.1 p₁.2) := rfl

/-- The commutator bracket of a bicrossed Hom-pre-Lie multiplication equals the bicrossed Hom-Lie
bracket attached to the commutator brackets and difference representations `lA - rA`, `lB - rB`. -/
theorem commBracket_homBicrossedPreLie (astA : A →ₗ[R] A →ₗ[R] A) (astB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    commBracket (homBicrossedPreLie astA astB lA rA lB rB) =
      homBicrossedLieBr (commBracket astA) (commBracket astB) (lA - rA) (lB - rB) := by
  refine LinearMap.ext fun p₁ ↦ LinearMap.ext fun p₂ ↦ Prod.ext ?_ ?_ <;>
    simp only [commBracket_apply, homBicrossedPreLie_apply, homBicrossedLieBr_apply,
      LinearMap.sub_apply, Prod.fst_sub, Prod.snd_sub] <;>
    abel

end BicrossedOps

/-! ### 2. Matched-Pair Predicates and Bicrossed Product Equivalences -/

section MatchedPairs
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

section HomAssocMatched
/-- Matched pair predicate for commutative Hom-associative algebras `(μA, α)` and `(μB, β)`
with mutual bimodule actions `sA` and `sB`. -/
def IsHomAssocMatchedPair (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (sA : A →ₗ[R] Module.End R B) (sB : B →ₗ[R] Module.End R A) : Prop :=
  IsHomAssocBimodule μA α sA β ∧ IsHomAssocBimodule μB β sB α ∧
    (∀ x a b, sA (α x) (μB a b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
    (∀ x a b, μB (sA x a) (β b) + sA (sB a x) (β b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
    (∀ x y a, sB (β a) (μA x y) = μA (α x) (sB a y) + sB (sA y a) (α x)) ∧
    (∀ x y a, μA (sB a x) (α y) + sB (sA x a) (α y) = μA (α x) (sB a y) + sB (sA y a) (α x))

theorem isHomAssocMatchedPair_def (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (sA : A →ₗ[R] Module.End R B) (sB : B →ₗ[R] Module.End R A) :
    IsHomAssocMatchedPair μA μB α β sA sB =
      (IsHomAssocBimodule μA α sA β ∧ IsHomAssocBimodule μB β sB α ∧
        (∀ x a b, sA (α x) (μB a b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
        (∀ x a b, μB (sA x a) (β b) + sA (sB a x) (β b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
        (∀ x y a, sB (β a) (μA x y) = μA (α x) (sB a y) + sB (sA y a) (α x)) ∧
        (∀ x y a,
          μA (sB a x) (α y) + sB (sA x a) (α y) = μA (α x) (sB a y) + sB (sA y a) (α x))) := rfl

@[simp, grind =] theorem isHomAssocMatchedPair_iff {μA : A →ₗ[R] A →ₗ[R] A}
    {μB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA : A →ₗ[R] Module.End R B} {sB : B →ₗ[R] Module.End R A} :
    IsHomAssocMatchedPair μA μB α β sA sB ↔
      IsHomAssocBimodule μA α sA β ∧ IsHomAssocBimodule μB β sB α ∧
        (∀ x a b, sA (α x) (μB a b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
        (∀ x a b, μB (sA x a) (β b) + sA (sB a x) (β b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
        (∀ x y a, sB (β a) (μA x y) = μA (α x) (sB a y) + sB (sA y a) (α x)) ∧
        (∀ x y a,
          μA (sB a x) (α y) + sB (sA x a) (α y) = μA (α x) (sB a y) + sB (sA y a) (α x)) := Iff.rfl

/-- The zero mutual actions form a commutative Hom-associative matched pair. -/
theorem isHomAssocMatchedPair_zero (μA : A →ₗ[R] A →ₗ[R] A) (μB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B) :
    IsHomAssocMatchedPair μA μB α β
      (0 : A →ₗ[R] Module.End R B) (0 : B →ₗ[R] Module.End R A) :=
  ⟨isHomAssocBimodule_zero μA α β, isHomAssocBimodule_zero μB β α,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Equivalence characterizing commutative Hom-associativity of the bicrossed product
`homBicrossedCommMul μA μB sA sB` under equivariance of `sA` and `sB`. -/
theorem isCommHomAssociative_homBicrossedCommMul_iff {μA : A →ₗ[R] A →ₗ[R] A}
    {μB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA : A →ₗ[R] Module.End R B} {sB : B →ₗ[R] Module.End R A}
    (hA : IsCommHomAssociative μA α) (hB : IsCommHomAssociative μB β)
    (heqA : ∀ x : A, β ∘ₗ sA x = sA (α x) ∘ₗ β)
    (heqB : ∀ a : B, α ∘ₗ sB a = sB (β a) ∘ₗ α) :
    IsCommHomAssociative (homBicrossedCommMul μA μB sA sB) (homSemidirectAlpha α β) ↔
      IsHomAssocMatchedPair μA μB α β sA sB := by
  constructor
  · rintro ⟨_, hassoc⟩
    refine ⟨⟨fun x y ↦ ?_, heqA⟩, ⟨fun a b ↦ ?_, heqB⟩,
      fun x a b ↦ ?_, fun x a b ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_⟩
    · ext a; simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hassoc (x, 0) (y, 0) (0, a))
    · ext x; simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.fst (hassoc (0, a) (0, b) (x, 0))
    · simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hassoc (0, a) (0, b) (x, 0))
    · simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hassoc (0, a) (x, 0) (0, b))
    · simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.fst (hassoc (x, 0) (y, 0) (0, a))
    · simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.fst (hassoc (x, 0) (0, a) (y, 0))
  · rintro ⟨hsA, hsB, h1, h2, h3, h4⟩
    refine ⟨fun p₁ p₂ ↦ by ext <;> (simp [hA.comm p₁.1 p₂.1, hB.comm p₁.2 p₂.2]; abel),
      fun p₁ p₂ p₃ ↦ ?_⟩
    ext
    · simp only [homBicrossedCommMul_apply, homSemidirectAlpha_apply, map_add,
        LinearMap.add_apply]
      have d1 := h4 p₂.1 p₃.1 p₁.2
      have d2 := h4 p₁.1 p₃.1 p₂.2
      calc _ = μA (μA p₁.1 p₂.1) (α p₃.1) +
              (μA (sB p₁.2 p₂.1) (α p₃.1) + sB (sA p₂.1 p₁.2) (α p₃.1)) +
              (μA (sB p₂.2 p₁.1) (α p₃.1) + sB (sA p₁.1 p₂.2) (α p₃.1)) +
              sB (μB p₁.2 p₂.2) (α p₃.1) + sB (β p₃.2) (μA p₁.1 p₂.1) +
              sB (β p₃.2) (sB p₁.2 p₂.1) + sB (β p₃.2) (sB p₂.2 p₁.1) := by abel
        _ = _ := by
          rw [hA.assoc p₁.1 p₂.1 p₃.1, d1, d2, hsB.map_mul p₁.2 p₂.2 p₃.1,
            h3 p₁.1 p₂.1 p₃.2, h3 p₂.1 p₃.1 p₁.2, ← hsB.map_mul p₃.2 p₁.2 p₂.1,
            ← hsB.map_mul p₃.2 p₂.2 p₁.1, ← hsB.map_mul p₁.2 p₃.2 p₂.1,
            hB.comm p₃.2 p₁.2, hB.comm p₃.2 p₂.2]
          abel
    · simp only [homBicrossedCommMul_apply, homSemidirectAlpha_apply, map_add,
        LinearMap.add_apply]
      have d1 := h2 p₁.1 p₂.2 p₃.2
      have d2 := h2 p₂.1 p₁.2 p₃.2
      calc _ = μB (μB p₁.2 p₂.2) (β p₃.2) +
              (μB (sA p₁.1 p₂.2) (β p₃.2) + sA (sB p₂.2 p₁.1) (β p₃.2)) +
              (μB (sA p₂.1 p₁.2) (β p₃.2) + sA (sB p₁.2 p₂.1) (β p₃.2)) +
              sA (μA p₁.1 p₂.1) (β p₃.2) + sA (α p₃.1) (μB p₁.2 p₂.2) +
              sA (α p₃.1) (sA p₁.1 p₂.2) + sA (α p₃.1) (sA p₂.1 p₁.2) := by abel
        _ = _ := by
          rw [hB.assoc p₁.2 p₂.2 p₃.2, d1, d2, hsA.map_mul p₁.1 p₂.1 p₃.2,
            h1 p₃.1 p₁.2 p₂.2, h1 p₁.1 p₂.2 p₃.2, ← hsA.map_mul p₃.1 p₁.1 p₂.2,
            ← hsA.map_mul p₃.1 p₂.1 p₁.2, ← hsA.map_mul p₁.1 p₃.1 p₂.2,
            hA.comm p₃.1 p₁.1, hA.comm p₃.1 p₂.1]
          abel

/-- Forward bicrossed product construction for a matched pair of commutative Hom-associative
algebras. -/
theorem IsHomAssocMatchedPair.isCommHomAssociative_bicrossed {μA : A →ₗ[R] A →ₗ[R] A}
    {μB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA : A →ₗ[R] Module.End R B} {sB : B →ₗ[R] Module.End R A}
    (hm : IsHomAssocMatchedPair μA μB α β sA sB)
    (hA : IsCommHomAssociative μA α) (hB : IsCommHomAssociative μB β) :
    IsCommHomAssociative (homBicrossedCommMul μA μB sA sB) (homSemidirectAlpha α β) :=
  (isCommHomAssociative_homBicrossedCommMul_iff hA hB hm.1.equivariant hm.2.1.equivariant).mpr hm
end HomAssocMatched

section HomLieMatched
/-- Matched pair predicate for Hom-Lie algebras `(brA, α)` and `(brB, β)` with mutual
representations `ρA` and `ρB`. -/
def IsHomLieMatchedPair (brA : A →ₗ[R] A →ₗ[R] A) (brB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (ρA : A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] Module.End R A) : Prop :=
  IsHomLieRep brA α ρA β ∧ IsHomLieRep brB β ρB α ∧
    (∀ x y a, ρB (β a) (brA x y) =
      brA (ρB a x) (α y) + brA (α x) (ρB a y) + ρB (ρA y a) (α x) - ρB (ρA x a) (α y)) ∧
    (∀ x a b, ρA (α x) (brB a b) =
      brB (ρA x a) (β b) + brB (β a) (ρA x b) + ρA (ρB b x) (β a) - ρA (ρB a x) (β b))

theorem isHomLieMatchedPair_def (brA : A →ₗ[R] A →ₗ[R] A) (brB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (ρA : A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] Module.End R A) :
    IsHomLieMatchedPair brA brB α β ρA ρB =
      (IsHomLieRep brA α ρA β ∧ IsHomLieRep brB β ρB α ∧
        (∀ x y a, ρB (β a) (brA x y) =
          brA (ρB a x) (α y) + brA (α x) (ρB a y) + ρB (ρA y a) (α x) - ρB (ρA x a) (α y)) ∧
        (∀ x a b, ρA (α x) (brB a b) =
          brB (ρA x a) (β b) + brB (β a) (ρA x b) + ρA (ρB b x) (β a) - ρA (ρB a x) (β b))) :=
  rfl

@[simp, grind =] theorem isHomLieMatchedPair_iff {brA : A →ₗ[R] A →ₗ[R] A}
    {brB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {ρA : A →ₗ[R] Module.End R B} {ρB : B →ₗ[R] Module.End R A} :
    IsHomLieMatchedPair brA brB α β ρA ρB ↔
      IsHomLieRep brA α ρA β ∧ IsHomLieRep brB β ρB α ∧
        (∀ x y a, ρB (β a) (brA x y) =
          brA (ρB a x) (α y) + brA (α x) (ρB a y) + ρB (ρA y a) (α x) - ρB (ρA x a) (α y)) ∧
        (∀ x a b, ρA (α x) (brB a b) =
          brB (ρA x a) (β b) + brB (β a) (ρA x b) + ρA (ρB b x) (β a) - ρA (ρB a x) (β b)) :=
  Iff.rfl

/-- The zero mutual representations form a Hom-Lie matched pair. -/
theorem isHomLieMatchedPair_zero (brA : A →ₗ[R] A →ₗ[R] A) (brB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B) :
    IsHomLieMatchedPair brA brB α β
      (0 : A →ₗ[R] Module.End R B) (0 : B →ₗ[R] Module.End R A) :=
  ⟨isHomLieRep_zero brA α β, isHomLieRep_zero brB β α,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Equivalence characterizing Hom-Lie brackets on the bicrossed product
`homBicrossedLieBr brA brB ρA ρB` under equivariance of `ρA` and `ρB`. -/
theorem isHomLieBracket_homBicrossedLieBr_iff {brA : A →ₗ[R] A →ₗ[R] A}
    {brB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {ρA : A →ₗ[R] Module.End R B} {ρB : B →ₗ[R] Module.End R A}
    (hA : IsHomLieBracket brA α) (hB : IsHomLieBracket brB β)
    (heqA : ∀ x : A, β ∘ₗ ρA x = ρA (α x) ∘ₗ β)
    (heqB : ∀ a : B, α ∘ₗ ρB a = ρB (β a) ∘ₗ α) :
    IsHomLieBracket (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) ↔
      IsHomLieMatchedPair brA brB α β ρA ρB := by
  constructor
  · rintro ⟨_, hjac⟩
    refine ⟨⟨fun x y ↦ ?_, heqA⟩, ⟨fun a b ↦ ?_, heqB⟩, fun x y a ↦ ?_, fun x a b ↦ ?_⟩
    · ext a
      have h := congrArg Prod.snd (hjac (x, 0) (y, 0) (0, a))
      simp only [cyclicSum_apply, homSemidirectAlpha_apply, homBicrossedLieBr_apply, map_zero,
        LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        Prod.snd_add, Prod.snd_zero] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply]
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h]; abel)
    · ext x
      have h := congrArg Prod.fst (hjac (0, a) (0, b) (x, 0))
      simp only [cyclicSum_apply, homSemidirectAlpha_apply, homBicrossedLieBr_apply, map_zero,
        LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        Prod.fst_add, Prod.fst_zero] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply]
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h]; abel)
    · have h := congrArg Prod.fst (hjac (x, 0) (y, 0) (0, a))
      simp only [cyclicSum_apply, homSemidirectAlpha_apply, homBicrossedLieBr_apply, map_zero,
        LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        LinearMap.neg_apply, Prod.fst_add, Prod.fst_zero] at h
      rw [hA.skew (α y) (ρB a x)] at h
      exact eq_of_sub_eq_zero (by rw [← h]; abel)
    · have h := congrArg Prod.snd (hjac (0, a) (0, b) (x, 0))
      simp only [cyclicSum_apply, homSemidirectAlpha_apply, homBicrossedLieBr_apply, map_zero,
        LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        LinearMap.neg_apply, Prod.snd_add, Prod.snd_zero] at h
      rw [hB.skew (β b) (ρA x a)] at h
      exact eq_of_sub_eq_zero (by rw [← h]; abel)
  · rintro ⟨hρA, hρB, h1, h2⟩
    refine ⟨fun p₁ p₂ ↦ by ext <;> (simp [hA.skew p₁.1 p₂.1, hB.skew p₁.2 p₂.2]; abel),
      fun p₁ p₂ p₃ ↦ ?_⟩
    ext
    · simp only [cyclicSum_apply, homSemidirectAlpha_apply, homBicrossedLieBr_apply, map_add,
        map_sub, LinearMap.add_apply, LinearMap.sub_apply, Prod.fst_add, Prod.fst_zero]
      rw [h1 p₂.1 p₃.1 p₁.2, h1 p₃.1 p₁.1 p₂.2, h1 p₁.1 p₂.1 p₃.2,
        hρB.map_br p₂.2 p₃.2 p₁.1, hρB.map_br p₃.2 p₁.2 p₂.1, hρB.map_br p₁.2 p₂.2 p₃.1,
        hA.skew (α p₃.1) (ρB p₁.2 p₂.1), hA.skew (α p₁.1) (ρB p₂.2 p₃.1),
        hA.skew (α p₂.1) (ρB p₃.2 p₁.1), ← hA.jacobi p₁.1 p₂.1 p₃.1]
      abel
    · simp only [cyclicSum_apply, homSemidirectAlpha_apply, homBicrossedLieBr_apply, map_add,
        map_sub, LinearMap.add_apply, LinearMap.sub_apply, Prod.snd_add, Prod.snd_zero]
      rw [h2 p₁.1 p₂.2 p₃.2, h2 p₂.1 p₃.2 p₁.2, h2 p₃.1 p₁.2 p₂.2,
        hρA.map_br p₂.1 p₃.1 p₁.2, hρA.map_br p₃.1 p₁.1 p₂.2, hρA.map_br p₁.1 p₂.1 p₃.2,
        hB.skew (β p₃.2) (ρA p₁.1 p₂.2), hB.skew (β p₁.2) (ρA p₂.1 p₃.2),
        hB.skew (β p₂.2) (ρA p₃.1 p₁.2), ← hB.jacobi p₁.2 p₂.2 p₃.2]
      abel

/-- Forward bicrossed product construction for a matched pair of Hom-Lie algebras. -/
theorem IsHomLieMatchedPair.isHomLieBracket_bicrossed {brA : A →ₗ[R] A →ₗ[R] A}
    {brB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {ρA : A →ₗ[R] Module.End R B} {ρB : B →ₗ[R] Module.End R A}
    (hm : IsHomLieMatchedPair brA brB α β ρA ρB)
    (hA : IsHomLieBracket brA α) (hB : IsHomLieBracket brB β) :
    IsHomLieBracket (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) :=
  (isHomLieBracket_homBicrossedLieBr_iff hA hB hm.1.equivariant hm.2.1.equivariant).mpr hm
end HomLieMatched

section TransposedHomPoissonMatched
/-- Matched pair predicate for transposed Hom-Poisson algebras `(μA, brA, α)` and `(μB, brB, β)`
with mutual representations `(sA, ρA, β)` and `(sB, ρB, α)`. -/
def IsTransposedHomPoissonMatchedPair (μA brA : A →ₗ[R] A →ₗ[R] A)
    (μB brB : B →ₗ[R] B →ₗ[R] B) (α : Module.End R A) (β : Module.End R B)
    (sA ρA : A →ₗ[R] Module.End R B) (sB ρB : B →ₗ[R] Module.End R A) : Prop :=
  IsTransposedHomPoissonRep μA brA α sA ρA β ∧ IsTransposedHomPoissonRep μB brB β sB ρB α ∧
    IsHomAssocMatchedPair μA μB α β sA sB ∧ IsHomLieMatchedPair brA brB α β ρA ρB ∧
    (∀ x a b, (2 : ℕ) • sA (α x) (brB a b) =
      ρA (sB a x) (β b) + brB (sA x a) (β b) - ρA (sB b x) (β a) + brB (β a) (sA x b)) ∧
    (∀ x a b, (2 : ℕ) • μB (β a) (ρA x b) - (2 : ℕ) • sA (ρB b x) (β a) =
      brB (sA x a) (β b) + ρA (sB a x) (β b) + ρA (α x) (μB a b)) ∧
    (∀ x y a, (2 : ℕ) • sB (β a) (brA x y) =
      ρB (sA x a) (α y) + brA (sB a x) (α y) - ρB (sA y a) (α x) + brA (α x) (sB a y)) ∧
    (∀ x y a, (2 : ℕ) • μA (α x) (ρB a y) - (2 : ℕ) • sB (ρA y a) (α x) =
      brA (sB a x) (α y) + ρB (sA x a) (α y) + ρB (β a) (μA x y))

theorem isTransposedHomPoissonMatchedPair_def (μA brA : A →ₗ[R] A →ₗ[R] A)
    (μB brB : B →ₗ[R] B →ₗ[R] B) (α : Module.End R A) (β : Module.End R B)
    (sA ρA : A →ₗ[R] Module.End R B) (sB ρB : B →ₗ[R] Module.End R A) :
    IsTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB =
      (IsTransposedHomPoissonRep μA brA α sA ρA β ∧ IsTransposedHomPoissonRep μB brB β sB ρB α ∧
        IsHomAssocMatchedPair μA μB α β sA sB ∧ IsHomLieMatchedPair brA brB α β ρA ρB ∧
        (∀ x a b, (2 : ℕ) • sA (α x) (brB a b) =
          ρA (sB a x) (β b) + brB (sA x a) (β b) - ρA (sB b x) (β a) + brB (β a) (sA x b)) ∧
        (∀ x a b, (2 : ℕ) • μB (β a) (ρA x b) - (2 : ℕ) • sA (ρB b x) (β a) =
          brB (sA x a) (β b) + ρA (sB a x) (β b) + ρA (α x) (μB a b)) ∧
        (∀ x y a, (2 : ℕ) • sB (β a) (brA x y) =
          ρB (sA x a) (α y) + brA (sB a x) (α y) - ρB (sA y a) (α x) + brA (α x) (sB a y)) ∧
        (∀ x y a, (2 : ℕ) • μA (α x) (ρB a y) - (2 : ℕ) • sB (ρA y a) (α x) =
          brA (sB a x) (α y) + ρB (sA x a) (α y) + ρB (β a) (μA x y))) := rfl

@[simp, grind =] theorem isTransposedHomPoissonMatchedPair_iff {μA brA : A →ₗ[R] A →ₗ[R] A}
    {μB brB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA ρA : A →ₗ[R] Module.End R B} {sB ρB : B →ₗ[R] Module.End R A} :
    IsTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB ↔
      IsTransposedHomPoissonRep μA brA α sA ρA β ∧ IsTransposedHomPoissonRep μB brB β sB ρB α ∧
        IsHomAssocMatchedPair μA μB α β sA sB ∧ IsHomLieMatchedPair brA brB α β ρA ρB ∧
        (∀ x a b, (2 : ℕ) • sA (α x) (brB a b) =
          ρA (sB a x) (β b) + brB (sA x a) (β b) - ρA (sB b x) (β a) + brB (β a) (sA x b)) ∧
        (∀ x a b, (2 : ℕ) • μB (β a) (ρA x b) - (2 : ℕ) • sA (ρB b x) (β a) =
          brB (sA x a) (β b) + ρA (sB a x) (β b) + ρA (α x) (μB a b)) ∧
        (∀ x y a, (2 : ℕ) • sB (β a) (brA x y) =
          ρB (sA x a) (α y) + brA (sB a x) (α y) - ρB (sA y a) (α x) + brA (α x) (sB a y)) ∧
        (∀ x y a, (2 : ℕ) • μA (α x) (ρB a y) - (2 : ℕ) • sB (ρA y a) (α x) =
          brA (sB a x) (α y) + ρB (sA x a) (α y) + ρB (β a) (μA x y)) := Iff.rfl

/-- The zero mutual representations form a transposed Hom-Poisson matched pair. -/
theorem isTransposedHomPoissonMatchedPair_zero (μA brA : A →ₗ[R] A →ₗ[R] A)
    (μB brB : B →ₗ[R] B →ₗ[R] B) (α : Module.End R A) (β : Module.End R B) :
    IsTransposedHomPoissonMatchedPair μA brA μB brB α β
      (0 : A →ₗ[R] Module.End R B) (0 : A →ₗ[R] Module.End R B)
      (0 : B →ₗ[R] Module.End R A) (0 : B →ₗ[R] Module.End R A) :=
  ⟨isTransposedHomPoissonRep_zero μA brA α β, isTransposedHomPoissonRep_zero μB brB β α,
    isHomAssocMatchedPair_zero μA μB α β, isHomLieMatchedPair_zero brA brB α β,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Equivalence characterizing transposed Hom-Poisson algebras on the bicrossed product under
equivariance of `sA`, `ρA`, `sB`, and `ρB`. -/
theorem isTransposedHomPoisson_homBicrossed_iff {μA brA : A →ₗ[R] A →ₗ[R] A}
    {μB brB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA ρA : A →ₗ[R] Module.End R B} {sB ρB : B →ₗ[R] Module.End R A}
    (hA : IsTransposedHomPoisson μA brA α) (hB : IsTransposedHomPoisson μB brB β)
    (heqsA : ∀ x : A, β ∘ₗ sA x = sA (α x) ∘ₗ β)
    (heqρA : ∀ x : A, β ∘ₗ ρA x = ρA (α x) ∘ₗ β)
    (heqsB : ∀ a : B, α ∘ₗ sB a = sB (β a) ∘ₗ α)
    (heqρB : ∀ a : B, α ∘ₗ ρB a = ρB (β a) ∘ₗ α) :
    IsTransposedHomPoisson (homBicrossedCommMul μA μB sA sB)
        (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) ↔
      IsTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB := by
  constructor
  · rintro ⟨hμ, hbr, htl⟩
    have hAssoc := (isCommHomAssociative_homBicrossedCommMul_iff hA.1 hB.1 heqsA heqsB).mp hμ
    have hLie := (isHomLieBracket_homBicrossedLieBr_iff hA.2.1 hB.2.1 heqρA heqρB).mp hbr
    refine ⟨⟨hAssoc.1, hLie.1, fun x y ↦ ?_, fun x y ↦ ?_⟩,
      ⟨hAssoc.2.1, hLie.2.1, fun a b ↦ ?_, fun a b ↦ ?_⟩,
      hAssoc, hLie, fun x a b ↦ ?_, fun x a b ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_⟩
    · ext a
      have ht := congrArg Prod.snd (htl (x, 0) (y, 0) (0, a))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, Prod.smul_snd,
        Prod.snd_add] at ht
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply]
      rw [ht]; abel
    · ext a
      have ht := congrArg Prod.snd (htl (0, a) (y, 0) (x, 0))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        Prod.smul_snd, Prod.snd_add, smul_neg] at ht
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply]
      exact neg_inj.mp (by rw [ht]; abel)
    · ext x
      have ht := congrArg Prod.fst (htl (0, a) (0, b) (x, 0))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, Prod.smul_fst,
        Prod.fst_add] at ht
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply]
      rw [ht]; abel
    · ext x
      have ht := congrArg Prod.fst (htl (x, 0) (0, b) (0, a))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        Prod.smul_fst, Prod.fst_add, smul_neg] at ht
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply]
      exact neg_inj.mp (by rw [ht]; abel)
    · have ht := congrArg Prod.snd (htl (0, a) (0, b) (x, 0))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, Prod.smul_snd,
        Prod.snd_add] at ht
      rw [ht]; abel
    · have ht := congrArg Prod.snd (htl (x, 0) (0, b) (0, a))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        LinearMap.neg_apply, Prod.smul_snd, Prod.snd_add, smul_add, smul_neg] at ht
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr ht]; abel)
    · have ht := congrArg Prod.fst (htl (x, 0) (y, 0) (0, a))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, Prod.smul_fst,
        Prod.fst_add] at ht
      rw [ht]; abel
    · have ht := congrArg Prod.fst (htl (0, a) (y, 0) (x, 0))
      simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero, map_neg,
        LinearMap.neg_apply, Prod.smul_fst, Prod.fst_add, smul_add, smul_neg] at ht
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr ht]; abel)
  · rintro ⟨hrA, hrB, hAssoc, hLie, h1, h2, h3, h4⟩
    refine ⟨hAssoc.isCommHomAssociative_bicrossed hA.1 hB.1,
      hLie.isHomLieBracket_bicrossed hA.2.1 hB.2.1, fun p₁ p₂ p₃ ↦ ?_⟩
    ext
    · simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        Prod.smul_fst, Prod.fst_add, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        smul_add, smul_sub]
      have t0 := hA.transposedHomLeibniz p₁.1 p₂.1 p₃.1
      have t1 := hrB.two_nsmul_br_apply p₁.2 p₂.2 p₃.1
      have t2 := hrB.two_nsmul_mul_apply p₃.2 p₁.2 p₂.1
      have t3 := hrB.two_nsmul_mul_apply p₃.2 p₂.2 p₁.1
      have t4 := h3 p₁.1 p₂.1 p₃.2
      have e1 := h4 p₃.1 p₁.1 p₂.2
      have e2 := h4 p₃.1 p₂.1 p₁.2
      rw [hA.1.comm p₃.1 p₁.1, hA.2.1.skew (sB p₂.2 p₃.1) (α p₁.1)] at e1
      rw [hA.1.comm p₃.1 p₂.1] at e2
      calc _ = (2 : ℕ) • μA (α p₃.1) (brA p₁.1 p₂.1) +
              (2 : ℕ) • sB (β p₃.2) (ρB p₁.2 p₂.1) - (2 : ℕ) • sB (β p₃.2) (ρB p₂.2 p₁.1) +
              (2 : ℕ) • sB (β p₃.2) (brA p₁.1 p₂.1) + (2 : ℕ) • sB (brB p₁.2 p₂.2) (α p₃.1) +
              ((2 : ℕ) • μA (α p₃.1) (ρB p₁.2 p₂.1) -
                (2 : ℕ) • sB (ρA p₂.1 p₁.2) (α p₃.1)) -
              ((2 : ℕ) • μA (α p₃.1) (ρB p₂.2 p₁.1) -
                (2 : ℕ) • sB (ρA p₁.1 p₂.2) (α p₃.1)) := by abel
        _ = _ := by
          rw [t0, t1, t2, t3, t4, e1, e2, hA.1.comm p₃.1 p₁.1, hA.1.comm p₃.1 p₂.1,
            hB.1.comm p₃.2 p₁.2, hB.1.comm p₃.2 p₂.2]
          abel
    · simp only [homSemidirectAlpha_apply, homBicrossedLieBr_apply, homBicrossedCommMul_apply,
        Prod.smul_snd, Prod.snd_add, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        smul_add, smul_sub]
      have t0 := hB.transposedHomLeibniz p₁.2 p₂.2 p₃.2
      have t1 := hrA.two_nsmul_br_apply p₁.1 p₂.1 p₃.2
      have t2 := hrA.two_nsmul_mul_apply p₃.1 p₁.1 p₂.2
      have t3 := hrA.two_nsmul_mul_apply p₃.1 p₂.1 p₁.2
      have t4 := h1 p₃.1 p₁.2 p₂.2
      have e1 := h2 p₁.1 p₃.2 p₂.2
      have e2 := h2 p₂.1 p₃.2 p₁.2
      rw [hB.1.comm p₃.2 p₂.2] at e1
      rw [hB.1.comm p₃.2 p₁.2, hB.2.1.skew (sA p₂.1 p₃.2) (β p₁.2)] at e2
      calc _ = (2 : ℕ) • μB (β p₃.2) (brB p₁.2 p₂.2) +
              (2 : ℕ) • sA (α p₃.1) (ρA p₁.1 p₂.2) - (2 : ℕ) • sA (α p₃.1) (ρA p₂.1 p₁.2) +
              (2 : ℕ) • sA (α p₃.1) (brB p₁.2 p₂.2) + (2 : ℕ) • sA (brA p₁.1 p₂.1) (β p₃.2) +
              ((2 : ℕ) • μB (β p₃.2) (ρA p₁.1 p₂.2) -
                (2 : ℕ) • sA (ρB p₂.2 p₁.1) (β p₃.2)) -
              ((2 : ℕ) • μB (β p₃.2) (ρA p₂.1 p₁.2) -
                (2 : ℕ) • sA (ρB p₁.2 p₂.1) (β p₃.2)) := by abel
        _ = _ := by
          rw [t0, t1, t2, t3, t4, e1, e2, hA.1.comm p₃.1 p₁.1, hA.1.comm p₃.1 p₂.1,
            hB.1.comm p₃.2 p₁.2, hB.1.comm p₃.2 p₂.2]
          abel

/-- Forward bicrossed product construction for a matched pair of transposed Hom-Poisson algebras.
-/
theorem IsTransposedHomPoissonMatchedPair.isTransposedHomPoisson_bicrossed
    {μA brA : A →ₗ[R] A →ₗ[R] A} {μB brB : B →ₗ[R] B →ₗ[R] B}
    {α : Module.End R A} {β : Module.End R B}
    {sA ρA : A →ₗ[R] Module.End R B} {sB ρB : B →ₗ[R] Module.End R A}
    (hm : IsTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB)
    (hA : IsTransposedHomPoisson μA brA α) (hB : IsTransposedHomPoisson μB brB β) :
    IsTransposedHomPoisson (homBicrossedCommMul μA μB sA sB)
      (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) :=
  (isTransposedHomPoisson_homBicrossed_iff hA hB
    hm.1.isHomAssocBimodule.equivariant hm.1.isHomLieRep.equivariant
    hm.2.1.isHomAssocBimodule.equivariant hm.2.1.isHomLieRep.equivariant).mpr hm
end TransposedHomPoissonMatched

section HomPreLieMatched
/-- Matched pair predicate for Hom-pre-Lie algebras `(astA, α)` and `(astB, β)` with mutual
bimodules `(lA, rA, β)` and `(lB, rB, α)`. -/
def IsHomPreLieMatchedPair (astA : A →ₗ[R] A →ₗ[R] A) (astB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) : Prop :=
  IsHomPreLieBimodule astA α lA rA β ∧ IsHomPreLieBimodule astB β lB rB α ∧
    (∀ x a b, rA (α x) (commBracket astB a b) =
      rA (lB b x) (β a) - rA (lB a x) (β b) + astB (β a) (rA x b) - astB (β b) (rA x a)) ∧
    (∀ x a b, lA (α x) (astB a b) =
      astB ((lA - rA) x a) (β b) - lA ((lB - rB) a x) (β b) +
        astB (β a) (lA x b) + rA (rB b x) (β a)) ∧
    (∀ x y a, rB (β a) (commBracket astA x y) =
      rB (lA y a) (α x) - rB (lA x a) (α y) + astA (α x) (rB a y) - astA (α y) (rB a x)) ∧
    (∀ x y a, lB (β a) (astA x y) =
      astA ((lB - rB) a x) (α y) - lB ((lA - rA) x a) (α y) +
        astA (α x) (lB a y) + rB (rA y a) (α x))

theorem isHomPreLieMatchedPair_def (astA : A →ₗ[R] A →ₗ[R] A) (astB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsHomPreLieMatchedPair astA astB α β lA rA lB rB =
      (IsHomPreLieBimodule astA α lA rA β ∧ IsHomPreLieBimodule astB β lB rB α ∧
        (∀ x a b, rA (α x) (commBracket astB a b) =
          rA (lB b x) (β a) - rA (lB a x) (β b) + astB (β a) (rA x b) - astB (β b) (rA x a)) ∧
        (∀ x a b, lA (α x) (astB a b) =
          astB ((lA - rA) x a) (β b) - lA ((lB - rB) a x) (β b) +
            astB (β a) (lA x b) + rA (rB b x) (β a)) ∧
        (∀ x y a, rB (β a) (commBracket astA x y) =
          rB (lA y a) (α x) - rB (lA x a) (α y) + astA (α x) (rB a y) - astA (α y) (rB a x)) ∧
        (∀ x y a, lB (β a) (astA x y) =
          astA ((lB - rB) a x) (α y) - lB ((lA - rA) x a) (α y) +
            astA (α x) (lB a y) + rB (rA y a) (α x))) := rfl

@[simp, grind =] theorem isHomPreLieMatchedPair_iff {astA : A →ₗ[R] A →ₗ[R] A}
    {astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A} :
    IsHomPreLieMatchedPair astA astB α β lA rA lB rB ↔
      IsHomPreLieBimodule astA α lA rA β ∧ IsHomPreLieBimodule astB β lB rB α ∧
        (∀ x a b, rA (α x) (commBracket astB a b) =
          rA (lB b x) (β a) - rA (lB a x) (β b) + astB (β a) (rA x b) - astB (β b) (rA x a)) ∧
        (∀ x a b, lA (α x) (astB a b) =
          astB ((lA - rA) x a) (β b) - lA ((lB - rB) a x) (β b) +
            astB (β a) (lA x b) + rA (rB b x) (β a)) ∧
        (∀ x y a, rB (β a) (commBracket astA x y) =
          rB (lA y a) (α x) - rB (lA x a) (α y) + astA (α x) (rB a y) - astA (α y) (rB a x)) ∧
        (∀ x y a, lB (β a) (astA x y) =
          astA ((lB - rB) a x) (α y) - lB ((lA - rA) x a) (α y) +
            astA (α x) (lB a y) + rB (rA y a) (α x)) := Iff.rfl

/-- The zero mutual bimodules form a Hom-pre-Lie matched pair. -/
theorem isHomPreLieMatchedPair_zero (astA : A →ₗ[R] A →ₗ[R] A) (astB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B) :
    IsHomPreLieMatchedPair astA astB α β
      (0 : A →ₗ[R] Module.End R B) (0 : A →ₗ[R] Module.End R B)
      (0 : B →ₗ[R] Module.End R A) (0 : B →ₗ[R] Module.End R A) :=
  ⟨isHomPreLieBimodule_zero astA α β, isHomPreLieBimodule_zero astB β α,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

private lemma homAssociator_bicrossedPreLie_fst_eq {astA : A →ₗ[R] A →ₗ[R] A}
    {astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hA : IsHomPreLie astA α) (hbimB : IsHomPreLieBimodule astB β lB rB α)
    (h3 : ∀ (x y : A) (a : B),
      rB (β a) (commBracket astA x y) =
        rB (lA y a) (α x) - rB (lA x a) (α y) + astA (α x) (rB a y) - astA (α y) (rB a x))
    (h4 : ∀ (x y : A) (a : B),
      lB (β a) (astA x y) =
        astA ((lB - rB) a x) (α y) - lB ((lA - rA) x a) (α y) +
          astA (α x) (lB a y) + rB (rA y a) (α x))
    (p₁ p₂ p₃ : A × B) :
    (homAssociator (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β)
        p₁ p₂ p₃).1 =
      (homAssociator (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β)
        p₂ p₁ p₃).1 := by
  apply eq_of_sub_eq_zero
  simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
    Prod.fst_sub, map_add, LinearMap.add_apply]
  have ha := sub_eq_zero.mpr (hA p₁.1 p₂.1 p₃.1)
  have d1 := sub_eq_zero.mpr (hbimB.left_comm_apply p₁.2 p₂.2 p₃.1)
  have d2 := sub_eq_zero.mpr (hbimB.right_sub_apply p₁.2 p₃.2 p₂.1)
  have d3 := sub_eq_zero.mpr (hbimB.right_sub_apply p₂.2 p₃.2 p₁.1)
  have d4 := sub_eq_zero.mpr (h3 p₁.1 p₂.1 p₃.2)
  have d5 := sub_eq_zero.mpr (h4 p₂.1 p₃.1 p₁.2)
  have d6 := sub_eq_zero.mpr (h4 p₁.1 p₃.1 p₂.2)
  simp only [homAssociator_apply, commBracket_apply, map_sub,
    LinearMap.sub_apply] at ha d1 d2 d3 d4 d5 d6
  calc _ = (astA (astA p₁.1 p₂.1) (α p₃.1) - astA (α p₁.1) (astA p₂.1 p₃.1) -
              (astA (astA p₂.1 p₁.1) (α p₃.1) - astA (α p₂.1) (astA p₁.1 p₃.1))) +
            (lB (astB p₁.2 p₂.2) (α p₃.1) - lB (astB p₂.2 p₁.2) (α p₃.1) -
              (lB (β p₁.2) (lB p₂.2 p₃.1) - lB (β p₂.2) (lB p₁.2 p₃.1))) +
            (rB (β p₃.2) (lB p₁.2 p₂.1) - rB (β p₃.2) (rB p₁.2 p₂.1) -
              (lB (β p₁.2) (rB p₃.2 p₂.1) - rB (astB p₁.2 p₃.2) (α p₂.1))) -
            (rB (β p₃.2) (lB p₂.2 p₁.1) - rB (β p₃.2) (rB p₂.2 p₁.1) -
              (lB (β p₂.2) (rB p₃.2 p₁.1) - rB (astB p₂.2 p₃.2) (α p₁.1))) +
            (rB (β p₃.2) (astA p₁.1 p₂.1) - rB (β p₃.2) (astA p₂.1 p₁.1) -
              (rB (lA p₂.1 p₃.2) (α p₁.1) - rB (lA p₁.1 p₃.2) (α p₂.1) +
                astA (α p₁.1) (rB p₃.2 p₂.1) - astA (α p₂.1) (rB p₃.2 p₁.1))) -
            (lB (β p₁.2) (astA p₂.1 p₃.1) -
              (astA (lB p₁.2 p₂.1) (α p₃.1) - astA (rB p₁.2 p₂.1) (α p₃.1) -
                (lB (lA p₂.1 p₁.2) (α p₃.1) - lB (rA p₂.1 p₁.2) (α p₃.1)) +
                astA (α p₂.1) (lB p₁.2 p₃.1) + rB (rA p₃.1 p₁.2) (α p₂.1))) +
            (lB (β p₂.2) (astA p₁.1 p₃.1) -
              (astA (lB p₂.2 p₁.1) (α p₃.1) - astA (rB p₂.2 p₁.1) (α p₃.1) -
                (lB (lA p₁.1 p₂.2) (α p₃.1) - lB (rA p₁.1 p₂.2) (α p₃.1)) +
                astA (α p₁.1) (lB p₂.2 p₃.1) + rB (rA p₃.1 p₂.2) (α p₁.1))) := by abel
    _ = 0 := by rw [ha, d1, d2, d3, d4, d5, d6]; abel

private lemma homAssociator_bicrossedPreLie_snd_eq {astA : A →ₗ[R] A →ₗ[R] A}
    {astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hB : IsHomPreLie astB β) (hbimA : IsHomPreLieBimodule astA α lA rA β)
    (h1 : ∀ (x : A) (a b : B),
      rA (α x) (commBracket astB a b) =
        rA (lB b x) (β a) - rA (lB a x) (β b) + astB (β a) (rA x b) - astB (β b) (rA x a))
    (h2 : ∀ (x : A) (a b : B),
      lA (α x) (astB a b) =
        astB ((lA - rA) x a) (β b) - lA ((lB - rB) a x) (β b) +
          astB (β a) (lA x b) + rA (rB b x) (β a))
    (p₁ p₂ p₃ : A × B) :
    (homAssociator (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β)
        p₁ p₂ p₃).2 =
      (homAssociator (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β)
        p₂ p₁ p₃).2 := by
  apply eq_of_sub_eq_zero
  simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
    Prod.snd_sub, map_add, LinearMap.add_apply]
  have hb := sub_eq_zero.mpr (hB p₁.2 p₂.2 p₃.2)
  have d1 := sub_eq_zero.mpr (hbimA.left_comm_apply p₁.1 p₂.1 p₃.2)
  have d2 := sub_eq_zero.mpr (hbimA.right_sub_apply p₁.1 p₃.1 p₂.2)
  have d3 := sub_eq_zero.mpr (hbimA.right_sub_apply p₂.1 p₃.1 p₁.2)
  have d4 := sub_eq_zero.mpr (h1 p₃.1 p₁.2 p₂.2)
  have d5 := sub_eq_zero.mpr (h2 p₁.1 p₂.2 p₃.2)
  have d6 := sub_eq_zero.mpr (h2 p₂.1 p₁.2 p₃.2)
  simp only [homAssociator_apply, commBracket_apply, map_sub,
    LinearMap.sub_apply] at hb d1 d2 d3 d4 d5 d6
  calc _ = (astB (astB p₁.2 p₂.2) (β p₃.2) - astB (β p₁.2) (astB p₂.2 p₃.2) -
              (astB (astB p₂.2 p₁.2) (β p₃.2) - astB (β p₂.2) (astB p₁.2 p₃.2))) +
            (lA (astA p₁.1 p₂.1) (β p₃.2) - lA (astA p₂.1 p₁.1) (β p₃.2) -
              (lA (α p₁.1) (lA p₂.1 p₃.2) - lA (α p₂.1) (lA p₁.1 p₃.2))) +
            (rA (α p₃.1) (lA p₁.1 p₂.2) - rA (α p₃.1) (rA p₁.1 p₂.2) -
              (lA (α p₁.1) (rA p₃.1 p₂.2) - rA (astA p₁.1 p₃.1) (β p₂.2))) -
            (rA (α p₃.1) (lA p₂.1 p₁.2) - rA (α p₃.1) (rA p₂.1 p₁.2) -
              (lA (α p₂.1) (rA p₃.1 p₁.2) - rA (astA p₂.1 p₃.1) (β p₁.2))) +
            (rA (α p₃.1) (astB p₁.2 p₂.2) - rA (α p₃.1) (astB p₂.2 p₁.2) -
              (rA (lB p₂.2 p₃.1) (β p₁.2) - rA (lB p₁.2 p₃.1) (β p₂.2) +
                astB (β p₁.2) (rA p₃.1 p₂.2) - astB (β p₂.2) (rA p₃.1 p₁.2))) -
            (lA (α p₁.1) (astB p₂.2 p₃.2) -
              (astB (lA p₁.1 p₂.2) (β p₃.2) - astB (rA p₁.1 p₂.2) (β p₃.2) -
                (lA (lB p₂.2 p₁.1) (β p₃.2) - lA (rB p₂.2 p₁.1) (β p₃.2)) +
                astB (β p₂.2) (lA p₁.1 p₃.2) + rA (rB p₃.2 p₁.1) (β p₂.2))) +
            (lA (α p₂.1) (astB p₁.2 p₃.2) -
              (astB (lA p₂.1 p₁.2) (β p₃.2) - astB (rA p₂.1 p₁.2) (β p₃.2) -
                (lA (lB p₁.2 p₂.1) (β p₃.2) - lA (rB p₁.2 p₂.1) (β p₃.2)) +
                astB (β p₁.2) (lA p₂.1 p₃.2) + rA (rB p₃.2 p₂.1) (β p₁.2))) := by abel
    _ = 0 := by rw [hb, d1, d2, d3, d4, d5, d6]; abel

/-- Equivalence characterizing Hom-pre-Lie algebras on the bicrossed product
`homBicrossedPreLie astA astB lA rA lB rB` under equivariance of `lA`, `rA`, `lB`, and `rB`. -/
theorem isHomPreLie_homBicrossedPreLie_iff {astA : A →ₗ[R] A →ₗ[R] A}
    {astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hA : IsHomPreLie astA α) (hB : IsHomPreLie astB β)
    (heqlA : ∀ x : A, β ∘ₗ lA x = lA (α x) ∘ₗ β)
    (heqrA : ∀ x : A, β ∘ₗ rA x = rA (α x) ∘ₗ β)
    (heqlB : ∀ a : B, α ∘ₗ lB a = lB (β a) ∘ₗ α)
    (heqrB : ∀ a : B, α ∘ₗ rB a = rB (β a) ∘ₗ α) :
    IsHomPreLie (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β) ↔
      IsHomPreLieMatchedPair astA astB α β lA rA lB rB := by
  constructor
  · intro hpl
    refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_, heqlA, heqrA⟩,
      ⟨fun a b ↦ ?_, fun a b ↦ ?_, heqlB, heqrB⟩,
      fun x a b ↦ ?_, fun x a b ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_⟩
    · ext a
      have h := congrArg Prod.snd (hpl (x, 0) (y, 0) (0, a))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.snd_sub] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · ext a
      have h := congrArg Prod.snd (hpl (x, 0) (0, a) (y, 0))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.snd_sub] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · ext x
      have h := congrArg Prod.fst (hpl (0, a) (0, b) (x, 0))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.fst_sub] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · ext x
      have h := congrArg Prod.fst (hpl (0, a) (x, 0) (0, b))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.fst_sub] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · have h := congrArg Prod.snd (hpl (0, a) (0, b) (x, 0))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.snd_sub] at h
      simp only [commBracket_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · have h := congrArg Prod.snd (hpl (x, 0) (0, a) (0, b))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.snd_sub] at h
      simp only [LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr h]; abel)
    · have h := congrArg Prod.fst (hpl (x, 0) (y, 0) (0, a))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.fst_sub] at h
      simp only [commBracket_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · have h := congrArg Prod.fst (hpl (0, a) (x, 0) (y, 0))
      simp only [homAssociator_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.fst_sub] at h
      simp only [LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr h]; abel)
  · rintro ⟨hbimA, hbimB, h1, h2, h3, h4⟩ p₁ p₂ p₃
    exact Prod.ext (homAssociator_bicrossedPreLie_fst_eq hA hbimB h3 h4 p₁ p₂ p₃)
      (homAssociator_bicrossedPreLie_snd_eq hB hbimA h1 h2 p₁ p₂ p₃)

/-- Forward bicrossed product construction for a matched pair of Hom-pre-Lie algebras. -/
theorem IsHomPreLieMatchedPair.isHomPreLie_bicrossed {astA : A →ₗ[R] A →ₗ[R] A}
    {astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hm : IsHomPreLieMatchedPair astA astB α β lA rA lB rB)
    (hA : IsHomPreLie astA α) (hB : IsHomPreLie astB β) :
    IsHomPreLie (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β) :=
  (isHomPreLie_homBicrossedPreLie_iff hA hB hm.1.equivariant_left hm.1.equivariant_right
    hm.2.1.equivariant_left hm.2.1.equivariant_right).mpr hm

/-- Sub-adjacent Hom-Lie matched-pair reduction attached to a Hom-pre-Lie matched pair. -/
theorem IsHomPreLieMatchedPair.isHomLieMatchedPair_sub {astA : A →ₗ[R] A →ₗ[R] A}
    {astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hm : IsHomPreLieMatchedPair astA astB α β lA rA lB rB) :
    IsHomLieMatchedPair (commBracket astA) (commBracket astB) α β (lA - rA) (lB - rB) := by
  refine ⟨hm.1.isHomLieRep_sub, hm.2.1.isHomLieRep_sub, fun x y a ↦ ?_, fun x a b ↦ ?_⟩
  · have e1 := hm.2.2.2.2.2 x y a
    have e2 := hm.2.2.2.2.2 y x a
    have e3 := hm.2.2.2.2.1 x y a
    simp only [commBracket_apply, LinearMap.sub_apply, map_sub] at e1 e2 e3 ⊢
    calc _ = (lB (β a) (astA x y) - lB (β a) (astA y x)) -
            (rB (β a) (astA x y) - rB (β a) (astA y x)) := by abel
      _ = _ := by rw [e1, e2, e3]; abel
  · have e1 := hm.2.2.2.1 x a b
    have e2 := hm.2.2.2.1 x b a
    have e3 := hm.2.2.1 x a b
    simp only [commBracket_apply, LinearMap.sub_apply, map_sub] at e1 e2 e3 ⊢
    calc _ = (lA (α x) (astB a b) - lA (α x) (astB b a)) -
            (rA (α x) (astB a b) - rA (α x) (astB b a)) := by abel
      _ = _ := by rw [e1, e2, e3]; abel
end HomPreLieMatched

section HomPreLiePoissonMatched
/-- Matched pair predicate for Hom-pre-Lie Poisson algebras `(μA, astA, α)` and `(μB, astB, β)`
with mutual bimodules `(sA, lA, rA, β)` and `(sB, lB, rB, α)`. -/
def IsHomPreLiePoissonMatchedPair (μA astA : A →ₗ[R] A →ₗ[R] A)
    (μB astB : B →ₗ[R] B →ₗ[R] B) (α : Module.End R A) (β : Module.End R B)
    (sA lA rA : A →ₗ[R] Module.End R B) (sB lB rB : B →ₗ[R] Module.End R A) : Prop :=
  IsHomPreLiePoissonBimodule μA astA α sA lA rA β ∧
    IsHomPreLiePoissonBimodule μB astB β sB lB rB α ∧
    IsHomAssocMatchedPair μA μB α β sA sB ∧ IsHomPreLieMatchedPair astA astB α β lA rA lB rB ∧
    (∀ x a b, rA (α x) (μB a b) = μB (β a) (rA x b) + sA (lB b x) (β a)) ∧
    (∀ x a b, astB (sA x a) (β b) + lA (sB a x) (β b) = sA (α x) (astB a b)) ∧
    (∀ x a b, lA (sB a x) (β b) + astB (sA x a) (β b) = μB (β a) (lA x b) + sA (rB b x) (β a)) ∧
    (∀ x a b, sA (α x) (commBracket astB a b) =
      astB (β a) (sA x b) + rA (sB b x) (β a) - astB (β b) (sA x a) - rA (sB a x) (β b)) ∧
    (∀ x a b, μB ((lA - rA) x a) (β b) - sA ((lB - rB) a x) (β b) =
      lA (α x) (μB a b) - astB (β a) (sA x b) - rA (sB b x) (β a)) ∧
    (∀ x y a, rB (β a) (μA x y) = μA (α x) (rB a y) + sB (lA y a) (α x)) ∧
    (∀ x y a, astA (sB a x) (α y) + lB (sA x a) (α y) = sB (β a) (astA x y)) ∧
    (∀ x y a, lB (sA x a) (α y) + astA (sB a x) (α y) = μA (α x) (lB a y) + sB (rA y a) (α x)) ∧
    (∀ x y a, sB (β a) (commBracket astA x y) =
      astA (α x) (sB a y) + rB (sA y a) (α x) - astA (α y) (sB a x) - rB (sA x a) (α y)) ∧
    (∀ x y a, μA ((lB - rB) a x) (α y) - sB ((lA - rA) x a) (α y) =
      lB (β a) (μA x y) - astA (α x) (sB a y) - rB (sA y a) (α x))

theorem isHomPreLiePoissonMatchedPair_def (μA astA : A →ₗ[R] A →ₗ[R] A)
    (μB astB : B →ₗ[R] B →ₗ[R] B) (α : Module.End R A) (β : Module.End R B)
    (sA lA rA : A →ₗ[R] Module.End R B) (sB lB rB : B →ₗ[R] Module.End R A) :
    IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB =
      (IsHomPreLiePoissonBimodule μA astA α sA lA rA β ∧
        IsHomPreLiePoissonBimodule μB astB β sB lB rB α ∧
        IsHomAssocMatchedPair μA μB α β sA sB ∧
        IsHomPreLieMatchedPair astA astB α β lA rA lB rB ∧
        (∀ x a b, rA (α x) (μB a b) = μB (β a) (rA x b) + sA (lB b x) (β a)) ∧
        (∀ x a b, astB (sA x a) (β b) + lA (sB a x) (β b) = sA (α x) (astB a b)) ∧
        (∀ x a b,
          lA (sB a x) (β b) + astB (sA x a) (β b) = μB (β a) (lA x b) + sA (rB b x) (β a)) ∧
        (∀ x a b, sA (α x) (commBracket astB a b) =
          astB (β a) (sA x b) + rA (sB b x) (β a) - astB (β b) (sA x a) - rA (sB a x) (β b)) ∧
        (∀ x a b, μB ((lA - rA) x a) (β b) - sA ((lB - rB) a x) (β b) =
          lA (α x) (μB a b) - astB (β a) (sA x b) - rA (sB b x) (β a)) ∧
        (∀ x y a, rB (β a) (μA x y) = μA (α x) (rB a y) + sB (lA y a) (α x)) ∧
        (∀ x y a, astA (sB a x) (α y) + lB (sA x a) (α y) = sB (β a) (astA x y)) ∧
        (∀ x y a,
          lB (sA x a) (α y) + astA (sB a x) (α y) = μA (α x) (lB a y) + sB (rA y a) (α x)) ∧
        (∀ x y a, sB (β a) (commBracket astA x y) =
          astA (α x) (sB a y) + rB (sA y a) (α x) - astA (α y) (sB a x) - rB (sA x a) (α y)) ∧
        (∀ x y a, μA ((lB - rB) a x) (α y) - sB ((lA - rA) x a) (α y) =
          lB (β a) (μA x y) - astA (α x) (sB a y) - rB (sA y a) (α x))) := rfl

@[simp, grind =] theorem isHomPreLiePoissonMatchedPair_iff {μA astA : A →ₗ[R] A →ₗ[R] A}
    {μB astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA lA rA : A →ₗ[R] Module.End R B} {sB lB rB : B →ₗ[R] Module.End R A} :
    IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB ↔
      IsHomPreLiePoissonBimodule μA astA α sA lA rA β ∧
        IsHomPreLiePoissonBimodule μB astB β sB lB rB α ∧
        IsHomAssocMatchedPair μA μB α β sA sB ∧
        IsHomPreLieMatchedPair astA astB α β lA rA lB rB ∧
        (∀ x a b, rA (α x) (μB a b) = μB (β a) (rA x b) + sA (lB b x) (β a)) ∧
        (∀ x a b, astB (sA x a) (β b) + lA (sB a x) (β b) = sA (α x) (astB a b)) ∧
        (∀ x a b,
          lA (sB a x) (β b) + astB (sA x a) (β b) = μB (β a) (lA x b) + sA (rB b x) (β a)) ∧
        (∀ x a b, sA (α x) (commBracket astB a b) =
          astB (β a) (sA x b) + rA (sB b x) (β a) - astB (β b) (sA x a) - rA (sB a x) (β b)) ∧
        (∀ x a b, μB ((lA - rA) x a) (β b) - sA ((lB - rB) a x) (β b) =
          lA (α x) (μB a b) - astB (β a) (sA x b) - rA (sB b x) (β a)) ∧
        (∀ x y a, rB (β a) (μA x y) = μA (α x) (rB a y) + sB (lA y a) (α x)) ∧
        (∀ x y a, astA (sB a x) (α y) + lB (sA x a) (α y) = sB (β a) (astA x y)) ∧
        (∀ x y a,
          lB (sA x a) (α y) + astA (sB a x) (α y) = μA (α x) (lB a y) + sB (rA y a) (α x)) ∧
        (∀ x y a, sB (β a) (commBracket astA x y) =
          astA (α x) (sB a y) + rB (sA y a) (α x) - astA (α y) (sB a x) - rB (sA x a) (α y)) ∧
        (∀ x y a, μA ((lB - rB) a x) (α y) - sB ((lA - rA) x a) (α y) =
          lB (β a) (μA x y) - astA (α x) (sB a y) - rB (sA y a) (α x)) := Iff.rfl

/-- The zero mutual bimodules form a Hom-pre-Lie Poisson matched pair. -/
theorem isHomPreLiePoissonMatchedPair_zero (μA astA : A →ₗ[R] A →ₗ[R] A)
    (μB astB : B →ₗ[R] B →ₗ[R] B) (α : Module.End R A) (β : Module.End R B) :
    IsHomPreLiePoissonMatchedPair μA astA μB astB α β
      (0 : A →ₗ[R] Module.End R B) (0 : A →ₗ[R] Module.End R B) (0 : A →ₗ[R] Module.End R B)
      (0 : B →ₗ[R] Module.End R A) (0 : B →ₗ[R] Module.End R A) (0 : B →ₗ[R] Module.End R A) :=
  ⟨isHomPreLiePoissonBimodule_zero μA astA α β, isHomPreLiePoissonBimodule_zero μB astB β α,
    isHomAssocMatchedPair_zero μA μB α β, isHomPreLieMatchedPair_zero astA astB α β,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Equivalence characterizing Hom-pre-Lie Poisson algebras on the bicrossed product under
equivariance of `sA`, `lA`, `rA`, `sB`, `lB`, and `rB`. -/
theorem isHomPreLiePoisson_homBicrossed_iff {μA astA : A →ₗ[R] A →ₗ[R] A}
    {μB astB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA lA rA : A →ₗ[R] Module.End R B} {sB lB rB : B →ₗ[R] Module.End R A}
    (hA : IsHomPreLiePoisson μA astA α) (hB : IsHomPreLiePoisson μB astB β)
    (heqsA : ∀ x : A, β ∘ₗ sA x = sA (α x) ∘ₗ β)
    (heqlA : ∀ x : A, β ∘ₗ lA x = lA (α x) ∘ₗ β)
    (heqrA : ∀ x : A, β ∘ₗ rA x = rA (α x) ∘ₗ β)
    (heqsB : ∀ a : B, α ∘ₗ sB a = sB (β a) ∘ₗ α)
    (heqlB : ∀ a : B, α ∘ₗ lB a = lB (β a) ∘ₗ α)
    (heqrB : ∀ a : B, α ∘ₗ rB a = rB (β a) ∘ₗ α) :
    IsHomPreLiePoisson (homBicrossedCommMul μA μB sA sB)
        (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β) ↔
      IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB := by
  constructor
  · rintro ⟨hμ, hast, hc1, hc2⟩
    have hAssoc := (isCommHomAssociative_homBicrossedCommMul_iff hA.1 hB.1 heqsA heqsB).mp hμ
    have hPL := (isHomPreLie_homBicrossedPreLie_iff hA.2.1 hB.2.1
      heqlA heqrA heqlB heqrB).mp hast
    refine ⟨⟨hPL.1, hAssoc.1, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
        fun x y ↦ ?_⟩,
      ⟨hPL.2.1, hAssoc.2.1, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_,
        fun a b ↦ ?_⟩,
      hAssoc, hPL, fun x a b ↦ ?_, fun x a b ↦ ?_, fun x a b ↦ ?_, fun x a b ↦ ?_,
      fun x a b ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_,
      fun x y a ↦ ?_⟩
    · ext a; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.snd (hc1 (x, 0) (y, 0) (0, a))
    · ext a; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.snd (hc1 (0, a) (x, 0) (y, 0))
    · ext a; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.snd (hc1 (x, 0) (0, a) (y, 0))
    · ext a; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.snd (hc2 (x, 0) (y, 0) (0, a))
    · ext a; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.snd (hc2 (x, 0) (0, a) (y, 0))
    · ext x; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.fst (hc1 (0, a) (0, b) (x, 0))
    · ext x; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.fst (hc1 (x, 0) (0, a) (0, b))
    · ext x; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.fst (hc1 (0, a) (x, 0) (0, b))
    · ext x; simpa [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply]
        using congrArg Prod.fst (hc2 (0, a) (0, b) (x, 0))
    · ext x
      have h := congrArg Prod.fst (hc2 (x, 0) (0, a) (0, b))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.fst_sub] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr h]; abel)
    · simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hc1 (0, a) (0, b) (x, 0))
    · have h := congrArg Prod.snd (hc1 (x, 0) (0, a) (0, b))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at h
      exact h
    · have h := congrArg Prod.snd (hc1 (0, a) (x, 0) (0, b))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at h
      rw [add_comm] at h; exact h
    · have h := congrArg Prod.snd (hc2 (0, a) (0, b) (x, 0))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.snd_sub] at h
      simp only [commBracket_apply, map_sub]; rw [h]; abel
    · have h := congrArg Prod.snd (hc2 (x, 0) (0, a) (0, b))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.snd_sub] at h
      simp only [LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · simpa [homBicrossedCommMul_apply, homSemidirectAlpha_apply] using
        congrArg Prod.fst (hc1 (x, 0) (y, 0) (0, a))
    · have h := congrArg Prod.fst (hc1 (0, a) (x, 0) (y, 0))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at h
      exact h
    · have h := congrArg Prod.fst (hc1 (x, 0) (0, a) (y, 0))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at h
      rw [add_comm] at h; exact h
    · have h := congrArg Prod.fst (hc2 (x, 0) (y, 0) (0, a))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.fst_sub] at h
      simp only [commBracket_apply, map_sub]; rw [h]; abel
    · have h := congrArg Prod.fst (hc2 (0, a) (x, 0) (y, 0))
      simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.fst_sub] at h
      simp only [LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
  · rintro ⟨hbimA, hbimB, hAssoc, hPL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨hAssoc.isCommHomAssociative_bicrossed hA.1 hB.1,
      hPL.isHomPreLie_bicrossed hA.2.1 hB.2.1, fun p₁ p₂ p₃ ↦ ?_, fun p₁ p₂ p₃ ↦ ?_⟩
    · ext
      · simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
          map_add, LinearMap.add_apply]
        have e1 := h7 p₂.1 p₃.1 p₁.2
        have e2 := h8 p₁.1 p₃.1 p₂.2
        calc _ = astA (μA p₁.1 p₂.1) (α p₃.1) +
                (astA (sB p₁.2 p₂.1) (α p₃.1) + lB (sA p₂.1 p₁.2) (α p₃.1)) +
                (lB (sA p₁.1 p₂.2) (α p₃.1) + astA (sB p₂.2 p₁.1) (α p₃.1)) +
                lB (μB p₁.2 p₂.2) (α p₃.1) + rB (β p₃.2) (μA p₁.1 p₂.1) +
                rB (β p₃.2) (sB p₁.2 p₂.1) + rB (β p₃.2) (sB p₂.2 p₁.1) := by abel
          _ = _ := by
            rw [hA.2.2.1 p₁.1 p₂.1 p₃.1, e1, e2, hbimB.left_mul_apply p₁.2 p₂.2 p₃.1,
              h6 p₁.1 p₂.1 p₃.2, hbimB.right_comm_apply p₁.2 p₃.2 p₂.1,
              hbimB.right_act_apply p₂.2 p₃.2 p₁.1]
            abel
      · simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
          map_add, LinearMap.add_apply]
        have e1 := h2 p₁.1 p₂.2 p₃.2
        have e2 := h3 p₂.1 p₁.2 p₃.2
        calc _ = astB (μB p₁.2 p₂.2) (β p₃.2) +
                (astB (sA p₁.1 p₂.2) (β p₃.2) + lA (sB p₂.2 p₁.1) (β p₃.2)) +
                (lA (sB p₁.2 p₂.1) (β p₃.2) + astB (sA p₂.1 p₁.2) (β p₃.2)) +
                lA (μA p₁.1 p₂.1) (β p₃.2) + rA (α p₃.1) (μB p₁.2 p₂.2) +
                rA (α p₃.1) (sA p₁.1 p₂.2) + rA (α p₃.1) (sA p₂.1 p₁.2) := by abel
          _ = _ := by
            rw [hB.2.2.1 p₁.2 p₂.2 p₃.2, e1, e2, hbimA.left_mul_apply p₁.1 p₂.1 p₃.2,
              h1 p₃.1 p₁.2 p₂.2, hbimA.right_comm_apply p₁.1 p₃.1 p₂.2,
              hbimA.right_act_apply p₂.1 p₃.1 p₁.2]
            abel
    · ext
      · simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
          Prod.fst_sub, map_add, LinearMap.add_apply]
        have d0 := hA.2.2.2 p₁.1 p₂.1 p₃.1
        have d1 := hbimB.mul_comm_apply p₁.2 p₂.2 p₃.1
        have d2 := hbimB.mul_sub_apply p₁.2 p₃.2 p₂.1
        have d3 := hbimB.mul_sub_apply p₂.2 p₃.2 p₁.1
        have d4 := h9 p₁.1 p₂.1 p₃.2
        have d5 := h10 p₂.1 p₃.1 p₁.2
        have d6 := h10 p₁.1 p₃.1 p₂.2
        simp only [commBracket_apply, map_sub, LinearMap.sub_apply] at d1 d2 d3 d4 d5 d6
        calc _ = (μA (astA p₁.1 p₂.1) (α p₃.1) - μA (astA p₂.1 p₁.1) (α p₃.1)) +
                (sB (astB p₁.2 p₂.2) (α p₃.1) - sB (astB p₂.2 p₁.2) (α p₃.1)) +
                (sB (β p₃.2) (lB p₁.2 p₂.1) - sB (β p₃.2) (rB p₁.2 p₂.1)) -
                (sB (β p₃.2) (lB p₂.2 p₁.1) - sB (β p₃.2) (rB p₂.2 p₁.1)) +
                (sB (β p₃.2) (astA p₁.1 p₂.1) - sB (β p₃.2) (astA p₂.1 p₁.1)) +
                (μA (lB p₁.2 p₂.1) (α p₃.1) - μA (rB p₁.2 p₂.1) (α p₃.1) -
                  (sB (lA p₂.1 p₁.2) (α p₃.1) - sB (rA p₂.1 p₁.2) (α p₃.1))) -
                (μA (lB p₂.2 p₁.1) (α p₃.1) - μA (rB p₂.2 p₁.1) (α p₃.1) -
                  (sB (lA p₁.1 p₂.2) (α p₃.1) - sB (rA p₁.1 p₂.2) (α p₃.1))) := by abel
          _ = _ := by rw [d0, d1, d2, d3, d4, d5, d6]; abel
      · simp only [homBicrossedCommMul_apply, homBicrossedPreLie_apply, homSemidirectAlpha_apply,
          Prod.snd_sub, map_add, LinearMap.add_apply]
        have d0 := hB.2.2.2 p₁.2 p₂.2 p₃.2
        have d1 := hbimA.mul_comm_apply p₁.1 p₂.1 p₃.2
        have d2 := hbimA.mul_sub_apply p₁.1 p₃.1 p₂.2
        have d3 := hbimA.mul_sub_apply p₂.1 p₃.1 p₁.2
        have d4 := h4 p₃.1 p₁.2 p₂.2
        have d5 := h5 p₁.1 p₂.2 p₃.2
        have d6 := h5 p₂.1 p₁.2 p₃.2
        simp only [commBracket_apply, map_sub, LinearMap.sub_apply] at d1 d2 d3 d4 d5 d6
        calc _ = (μB (astB p₁.2 p₂.2) (β p₃.2) - μB (astB p₂.2 p₁.2) (β p₃.2)) +
                (sA (astA p₁.1 p₂.1) (β p₃.2) - sA (astA p₂.1 p₁.1) (β p₃.2)) +
                (sA (α p₃.1) (lA p₁.1 p₂.2) - sA (α p₃.1) (rA p₁.1 p₂.2)) -
                (sA (α p₃.1) (lA p₂.1 p₁.2) - sA (α p₃.1) (rA p₂.1 p₁.2)) +
                (sA (α p₃.1) (astB p₁.2 p₂.2) - sA (α p₃.1) (astB p₂.2 p₁.2)) +
                (μB (lA p₁.1 p₂.2) (β p₃.2) - μB (rA p₁.1 p₂.2) (β p₃.2) -
                  (sA (lB p₂.2 p₁.1) (β p₃.2) - sA (rB p₂.2 p₁.1) (β p₃.2))) -
                (μB (lA p₂.1 p₁.2) (β p₃.2) - μB (rA p₂.1 p₁.2) (β p₃.2) -
                  (sA (lB p₁.2 p₂.1) (β p₃.2) - sA (rB p₁.2 p₂.1) (β p₃.2))) := by abel
          _ = _ := by rw [d0, d1, d2, d3, d4, d5, d6]; abel

/-- Forward bicrossed product construction for a matched pair of Hom-pre-Lie Poisson algebras. -/
theorem IsHomPreLiePoissonMatchedPair.isHomPreLiePoisson_bicrossed
    {μA astA : A →ₗ[R] A →ₗ[R] A} {μB astB : B →ₗ[R] B →ₗ[R] B}
    {α : Module.End R A} {β : Module.End R B}
    {sA lA rA : A →ₗ[R] Module.End R B} {sB lB rB : B →ₗ[R] Module.End R A}
    (hm : IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB)
    (hA : IsHomPreLiePoisson μA astA α) (hB : IsHomPreLiePoisson μB astB β) :
    IsHomPreLiePoisson (homBicrossedCommMul μA μB sA sB)
      (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β) :=
  (isHomPreLiePoisson_homBicrossed_iff hA hB
    hm.1.isHomAssocBimodule.equivariant hm.1.isHomPreLieBimodule.equivariant_left
    hm.1.isHomPreLieBimodule.equivariant_right hm.2.1.isHomAssocBimodule.equivariant
    hm.2.1.isHomPreLieBimodule.equivariant_left hm.2.1.isHomPreLieBimodule.equivariant_right).mpr hm

/-- Sub-adjacent transposed Hom-Poisson matched-pair reduction attached to a Hom-pre-Lie Poisson
matched pair when `μA` and `μB` are symmetric. -/
theorem IsHomPreLiePoissonMatchedPair.isTransposedHomPoissonMatchedPair_sub
    {μA astA : A →ₗ[R] A →ₗ[R] A} {μB astB : B →ₗ[R] B →ₗ[R] B}
    {α : Module.End R A} {β : Module.End R B}
    {sA lA rA : A →ₗ[R] Module.End R B} {sB lB rB : B →ₗ[R] Module.End R A}
    (hm : IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB)
    (hμA : IsSymmMul μA) (hμB : IsSymmMul μB) :
    IsTransposedHomPoissonMatchedPair μA (commBracket astA) μB (commBracket astB)
      α β sA (lA - rA) sB (lB - rB) := by
  rcases hm with ⟨hbimA, hbimB, hAssoc, hPL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨hbimA.isTransposedHomPoissonRep_sub hμA, hbimB.isTransposedHomPoissonRep_sub hμB,
    hAssoc, hPL.isHomLieMatchedPair_sub, fun x a b ↦ ?_, fun x a b ↦ ?_,
    fun x y a ↦ ?_, fun x y a ↦ ?_⟩
  · have e1 := h2 x a b
    have e2 := h2 x b a
    have e3 := h4 x a b
    simp only [two_nsmul, commBracket_apply, LinearMap.sub_apply, map_sub] at e3 ⊢
    calc sA (α x) (astB a b) - sA (α x) (astB b a) +
          (sA (α x) (astB a b) - sA (α x) (astB b a))
        = (sA (α x) (astB a b) - sA (α x) (astB b a)) +
            (sA (α x) (astB a b) - sA (α x) (astB b a)) := rfl
      _ = _ := by nth_rw 2 [e3]; rw [← e1, ← e2]; abel
  · have e1 := h1 x a b
    have e2 := h3 x a b
    have e3 := h5 x b a
    rw [hμB.comm b a] at e3
    simp only [two_nsmul, commBracket_apply, LinearMap.sub_apply, map_sub] at e3 ⊢
    rw [hμB.comm (lA x b) (β a), hμB.comm (rA x b) (β a)] at e3
    calc (μB (β a) (lA x b) - μB (β a) (rA x b) + (μB (β a) (lA x b) - μB (β a) (rA x b))) -
          (sA (lB b x) (β a) - sA (rB b x) (β a) + (sA (lB b x) (β a) - sA (rB b x) (β a)))
        = (μB (β a) (lA x b) + sA (rB b x) (β a) - (μB (β a) (rA x b) + sA (lB b x) (β a))) +
          (μB (β a) (lA x b) - μB (β a) (rA x b) - (sA (lB b x) (β a) - sA (rB b x) (β a))) := by
          abel
      _ = _ := by rw [← e1, ← e2, e3]; abel
  · have e1 := h7 x y a
    have e2 := h7 y x a
    have e3 := h9 x y a
    simp only [two_nsmul, commBracket_apply, LinearMap.sub_apply, map_sub] at e3 ⊢
    calc sB (β a) (astA x y) - sB (β a) (astA y x) +
          (sB (β a) (astA x y) - sB (β a) (astA y x))
        = (sB (β a) (astA x y) - sB (β a) (astA y x)) +
            (sB (β a) (astA x y) - sB (β a) (astA y x)) := rfl
      _ = _ := by nth_rw 2 [e3]; rw [← e1, ← e2]; abel
  · have e1 := h6 x y a
    have e2 := h8 x y a
    have e3 := h10 y x a
    rw [hμA.comm y x] at e3
    simp only [two_nsmul, commBracket_apply, LinearMap.sub_apply, map_sub] at e3 ⊢
    rw [hμA.comm (lB a y) (α x), hμA.comm (rB a y) (α x)] at e3
    calc (μA (α x) (lB a y) - μA (α x) (rB a y) + (μA (α x) (lB a y) - μA (α x) (rB a y))) -
          (sB (lA y a) (α x) - sB (rA y a) (α x) + (sB (lA y a) (α x) - sB (rA y a) (α x)))
        = (μA (α x) (lB a y) + sB (rA y a) (α x) - (μA (α x) (rB a y) + sB (lA y a) (α x))) +
          (μA (α x) (lB a y) - μA (α x) (rB a y) - (sB (lA y a) (α x) - sB (rA y a) (α x))) := by
          abel
      _ = _ := by rw [← e1, ← e2, e3]; abel
end HomPreLiePoissonMatched

end MatchedPairs

/-! ### 3. Nontrivial Matched-Pair and Sharpness Witnesses over `[CommRing R] [Nontrivial R]` -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Mutual associative action `sA x a = (0, x₀ a₁, x₀ a₁ + x₀ a₂)` on `Fin 3 → R`. -/
def matchedWitnessSA : (Fin 3 → R) →ₗ[R] Module.End R (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x a i ↦ match i with | 0 => 0 | 1 => x 0 * a 1 | 2 => x 0 * a 1 + x 0 * a 2)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem matchedWitnessSA_def (x a : Fin 3 → R) :
    matchedWitnessSA R x a = fun i ↦ match i with
      | 0 => 0 | 1 => x 0 * a 1 | 2 => x 0 * a 1 + x 0 * a 2 := rfl

@[simp, grind =] theorem matchedWitnessSA_apply (x a : Fin 3 → R) (i : Fin 3) :
    matchedWitnessSA R x a i = match i with
      | 0 => 0 | 1 => x 0 * a 1 | 2 => x 0 * a 1 + x 0 * a 2 := rfl

/-- Mutual associative action `sB a x = (a₀ x₀, a₀ x₁, a₀ x₁ + a₀ x₂)` on `Fin 3 → R`. -/
def matchedWitnessSB : (Fin 3 → R) →ₗ[R] Module.End R (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun a x i ↦ match i with
      | 0 => a 0 * x 0 | 1 => a 0 * x 1 | 2 => a 0 * x 1 + a 0 * x 2)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem matchedWitnessSB_def (a x : Fin 3 → R) :
    matchedWitnessSB R a x = fun i ↦ match i with
      | 0 => a 0 * x 0 | 1 => a 0 * x 1 | 2 => a 0 * x 1 + a 0 * x 2 := rfl

@[simp, grind =] theorem matchedWitnessSB_apply (a x : Fin 3 → R) (i : Fin 3) :
    matchedWitnessSB R a x i = match i with
      | 0 => a 0 * x 0 | 1 => a 0 * x 1 | 2 => a 0 * x 1 + a 0 * x 2 := rfl

/-- Mutual left Hom-pre-Lie action `lA x a = (0, 0, x₀ a₁)` on `Fin 3 → R`. -/
def matchedWitnessLA : (Fin 3 → R) →ₗ[R] Module.End R (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x a i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * a 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem matchedWitnessLA_def (x a : Fin 3 → R) :
    matchedWitnessLA R x a = fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * a 1 := rfl

@[simp, grind =] theorem matchedWitnessLA_apply (x a : Fin 3 → R) (i : Fin 3) :
    matchedWitnessLA R x a i = match i with | 0 => 0 | 1 => 0 | 2 => x 0 * a 1 := rfl

/-- Mutual left Hom-pre-Lie action `lB a x = (0, 0, a₀ x₁)` on `Fin 3 → R`. -/
def matchedWitnessLB : (Fin 3 → R) →ₗ[R] Module.End R (Fin 3 → R) :=
  LinearMap.mk₂ R (fun a x i ↦ match i with | 0 => 0 | 1 => 0 | 2 => a 0 * x 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem matchedWitnessLB_def (a x : Fin 3 → R) :
    matchedWitnessLB R a x = fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => a 0 * x 1 := rfl

@[simp, grind =] theorem matchedWitnessLB_apply (a x : Fin 3 → R) (i : Fin 3) :
    matchedWitnessLB R a x i = match i with | 0 => 0 | 1 => 0 | 2 => a 0 * x 1 := rfl

/-- Concrete Hom-pre-Lie Poisson matched pair extending `repWitnessMul R`, `repWitnessAst R`, and
`repWitnessAlpha R` on both factors `(Fin 3 → R)` and `(Fin 3 → R)`. -/
theorem isHomPreLiePoissonMatchedPair_witness :
    IsHomPreLiePoissonMatchedPair (repWitnessMul R) (repWitnessAst R)
        (repWitnessMul R) (repWitnessAst R) (repWitnessAlpha R) (repWitnessAlpha R)
        (matchedWitnessSA R) (matchedWitnessLA R) 0
        (matchedWitnessSB R) (matchedWitnessLB R) 0 ∧
      IsHomPreLiePoisson
        (homBicrossedCommMul (repWitnessMul R) (repWitnessMul R)
          (matchedWitnessSA R) (matchedWitnessSB R))
        (homBicrossedPreLie (repWitnessAst R) (repWitnessAst R)
          (matchedWitnessLA R) 0 (matchedWitnessLB R) 0)
        (homSemidirectAlpha (repWitnessAlpha R) (repWitnessAlpha R)) := by
  have hrep := (isHomPreLiePoisson_repWitness R).1
  have hbic : IsHomPreLiePoisson
      (homBicrossedCommMul (repWitnessMul R) (repWitnessMul R)
        (matchedWitnessSA R) (matchedWitnessSB R))
      (homBicrossedPreLie (repWitnessAst R) (repWitnessAst R)
        (matchedWitnessLA R) 0 (matchedWitnessLB R) 0)
      (homSemidirectAlpha (repWitnessAlpha R) (repWitnessAlpha R)) := by
    refine ⟨⟨fun p₁ p₂ ↦ ?_, fun p₁ p₂ p₃ ↦ ?_⟩, fun p₁ p₂ p₃ ↦ ?_, fun p₁ p₂ p₃ ↦ ?_,
        fun p₁ p₂ p₃ ↦ ?_⟩
    · ext i <;> fin_cases i <;> (simp; ring)
    · ext i <;> fin_cases i <;> (simp; ring)
    · ext i <;> fin_cases i <;> simp [homAssociator_apply]
    · ext i <;> fin_cases i <;> simp <;> ring
    · ext i <;> fin_cases i <;> simp <;> ring
  have hm : IsHomPreLiePoissonMatchedPair (repWitnessMul R) (repWitnessAst R)
      (repWitnessMul R) (repWitnessAst R) (repWitnessAlpha R) (repWitnessAlpha R)
      (matchedWitnessSA R) (matchedWitnessLA R) 0
      (matchedWitnessSB R) (matchedWitnessLB R) 0 :=
    (isHomPreLiePoisson_homBicrossed_iff hrep hrep
      (fun x ↦ by ext a i; (fin_cases i <;> simp); ring)
      (fun x ↦ by ext a i; fin_cases i <;> simp)
      (fun _ ↦ by ext; simp)
      (fun a ↦ by ext x i; (fin_cases i <;> simp); ring)
      (fun a ↦ by ext x i; fin_cases i <;> simp)
      (fun _ ↦ by ext; simp)).mp hbic
  exact ⟨hm, hbic⟩

/-- Sub-adjacent transposed Hom-Poisson matched pair derived from
`isHomPreLiePoissonMatchedPair_witness`. -/
theorem isTransposedHomPoissonMatchedPair_witness :
    IsTransposedHomPoissonMatchedPair (repWitnessMul R) (commBracket (repWitnessAst R))
      (repWitnessMul R) (commBracket (repWitnessAst R)) (repWitnessAlpha R) (repWitnessAlpha R)
      (matchedWitnessSA R) (matchedWitnessLA R - 0)
      (matchedWitnessSB R) (matchedWitnessLB R - 0) :=
  (isHomPreLiePoissonMatchedPair_witness R).1.isTransposedHomPoissonMatchedPair_sub
    (isHomPreLiePoisson_repWitness R).1.1.isSymmMul
    (isHomPreLiePoisson_repWitness R).1.1.isSymmMul

/-- Over any nontrivial commutative ring `R`, all components of
`isHomPreLiePoissonMatchedPair_witness` are genuinely nontrivial: non-identity twists,
non-associative commutative products, nonzero commutator brackets, and nonzero mutual actions in
both directions. -/
theorem matchedWitness_nontrivial [Nontrivial R] :
    repWitnessAlpha R ≠ LinearMap.id ∧ ¬ IsAssociative (repWitnessMul R) ∧
      commBracket (repWitnessAst R) ≠ 0 ∧ matchedWitnessSA R ≠ 0 ∧ matchedWitnessSB R ≠ 0 ∧
      matchedWitnessLA R ≠ 0 ∧ matchedWitnessLB R ≠ 0 ∧
      commBracket (homBicrossedPreLie (repWitnessAst R) (repWitnessAst R)
        (matchedWitnessLA R) 0 (matchedWitnessLB R) 0) ≠ 0 := by
  have hbase := repWitness_nontrivial R
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → R := fun i ↦ if i = 1 then 1 else 0
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      fun h ↦ ?_⟩
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 1; simp [e₀, e₁] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₀) 0; simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 2; simp [e₀, e₁] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 2; simp [e₀, e₁] at hv
  · have hv := congrFun
      (congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h (e₀, 0)) (0, e₁))) 2
    simp [commBracket_apply, e₀, e₁] at hv

/-- **Negative witness (sharpness of `IsTransposedHomPoissonRep`)**: over any `[Nontrivial R]`,
`(dualNumMul R, dualNumBracket R, LinearMap.id)` and `(0, 0, LinearMap.id)` are transposed
Hom-Poisson algebras with a nontrivial Hom-Lie action `leftAction (dualNumBracket R) ≠ 0`,
satisfying `IsTransposedHomPoissonRep` on the second factor, `IsHomAssocMatchedPair`,
`IsHomLieMatchedPair`, and (by zero actions) the four matched-pair compatibility identities, yet
`IsTransposedHomPoissonRep` fails on the first factor and the bicrossed product fails
`IsTransposedHomPoisson`. -/
theorem thpMatchedNeg_not_isTransposedHomPoissonRep [Nontrivial R] :
    IsTransposedHomPoisson (dualNumMul R) (dualNumBracket R) LinearMap.id ∧
      IsTransposedHomPoisson (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) 0
        LinearMap.id ∧
      leftAction (dualNumBracket R) ≠ 0 ∧
      IsTransposedHomPoissonRep (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) 0
        LinearMap.id (0 : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R)) 0 LinearMap.id ∧
      IsHomAssocMatchedPair (dualNumMul R)
        (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) LinearMap.id LinearMap.id 0 0 ∧
      IsHomLieMatchedPair (dualNumBracket R)
        (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) LinearMap.id LinearMap.id
        (leftAction (dualNumBracket R)) 0 ∧
      ¬ IsTransposedHomPoissonRep (dualNumMul R) (dualNumBracket R) LinearMap.id
        0 (leftAction (dualNumBracket R)) LinearMap.id ∧
      ¬ IsTransposedHomPoisson
        (homBicrossedCommMul (dualNumMul R) 0 0 0)
        (homBicrossedLieBr (dualNumBracket R) 0 (leftAction (dualNumBracket R)) 0)
        (homSemidirectAlpha (LinearMap.id : Module.End R (Fin 2 → R)) LinearMap.id) := by
  have hrep := dualNum_regular_isTransposedHomPoissonRep R
  have htpA : IsTransposedHomPoisson (dualNumMul R) (dualNumBracket R) LinearMap.id := by
    have hμ : IsCommHomAssociative (dualNumMul R) LinearMap.id :=
      ⟨fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
        fun x y z ↦ by ext i; fin_cases i <;> simp <;> ring⟩
    have hD : IsHomDerivation (dualNumMul R) LinearMap.id (dualNumDeriv R) :=
      ⟨rfl, fun x y ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)⟩
    rw [dualNumBracket_def]; exact hμ.isTransposedHomPoisson_homWronskianBracket hD
  have htpB : IsTransposedHomPoisson
      (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) 0 LinearMap.id :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩, ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
      fun _ _ _ ↦ by simp⟩
  have hlie : IsHomLieMatchedPair (dualNumBracket R) 0 LinearMap.id LinearMap.id
      (leftAction (dualNumBracket R)) 0 :=
    ⟨hrep.isHomLieRep, isHomLieRep_zero 0 LinearMap.id LinearMap.id,
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  refine ⟨htpA, htpB, fun h0 ↦ ?_, isTransposedHomPoissonRep_zero 0 0 LinearMap.id LinearMap.id,
    isHomAssocMatchedPair_zero (dualNumMul R) 0 LinearMap.id LinearMap.id, hlie,
    fun hbad ↦ ?_, fun hbic ↦ ?_⟩
  · have hval := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h0 e₀) e₁) 1
    simp [e₀, e₁] at hval
  · have hval := congrFun (hbad.two_nsmul_mul_apply e₀ e₀ e₁) 1
    simp [e₀, e₁] at hval
  · have hgood := (isTransposedHomPoisson_homBicrossed_iff htpA htpB
      (fun _ ↦ by ext; simp) hrep.isHomLieRep.equivariant
      (fun _ ↦ by ext; simp) (fun _ ↦ by ext; simp)).mp hbic
    have hval := congrFun (hgood.1.two_nsmul_mul_apply e₀ e₀ e₁) 1
    simp [e₀, e₁] at hval
end Witnesses

end LinearMap
