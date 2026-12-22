module

public import PaperLib.Algebra.HomAlgebra.Coalgebra
public import PaperLib.Algebra.HomAlgebra.Representation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Manin Triples and Transposed Hom-Poisson Bialgebras

Coordinate-free Manin triples, standard Manin triples, Hom-Lie bialgebras, infinitesimal
Hom-bialgebras, transposed Hom-Poisson bialgebras, the simultaneous-invariance `3`-torsion
constraint, and nontrivial `3`-dimensional and `4`-dimensional involutive-twist bialgebra
witnesses over arbitrary commutative rings `R` and `ZMod 3`.

## Main declarations

- `LinearMap.IsInvariantHomBilinForm`, `LinearMap.IsHomManinTriple`,
  `LinearMap.stdManinBilinForm`, `LinearMap.stdManinBilinForm_isSymm`,
  `LinearMap.stdManinBilinForm_nondegenerate_of_injective_eval`,
  `LinearMap.stdManinBilinForm_nondegenerate`, `LinearMap.IsStdHomManinTriple`,
  `LinearMap.IsStdHomManinTriple.isHomManinTriple_of_injective_eval`,
  `LinearMap.IsStdHomManinTriple.isHomManinTriple`,
  `LinearMap.IsTransposedHomPoisson.three_nsmul_mul_br_eq_zero_of_invariant`,
  `LinearMap.IsTransposedHomPoisson.three_nsmul_mul_br_eq_zero_of_invariant_id`: invariant
  bilinear forms, Manin triples, standard Manin triples, and the `3`-torsion constraint.
- `LinearMap.IsHomLieBialgebra`, `LinearMap.IsCoboundaryHomLieBialgebra`,
  `LinearMap.IsInfinitesimalHomBialgebra`, `LinearMap.IsCoboundaryInfinitesimalHomBialgebra`,
  `LinearMap.IsTransposedHomPoissonBialgebra`,
  `LinearMap.IsTransposedHomPoissonBialgebra.isHomLieBialgebra_id`,
  `LinearMap.IsTransposedHomPoissonBialgebra.isInfinitesimalHomBialgebra_id`: Hom-Lie,
  infinitesimal, and transposed Hom-Poisson bialgebra predicates with zero lemmas.
- `LinearMap.bialgWitness0Mul`, `LinearMap.bialgWitness0Br`, `LinearMap.bialgWitness0Delta`,
  `LinearMap.bialgWitness0DeltaLie`, `LinearMap.isTransposedHomPoissonBialgebra_bialgWitness0`,
  `LinearMap.bialgWitness0_nontrivial`,
  `LinearMap.bialgWitnessTwistedMul`, `LinearMap.bialgWitnessTwistedBr`,
  `LinearMap.bialgWitnessTwistedDelta`, `LinearMap.bialgWitnessTwistedDeltaLie`,
  `LinearMap.bialgWitnessTwistedAlpha`, `LinearMap.bialgWitnessTwistedAlpha_comp_self`,
  `LinearMap.bijective_bialgWitnessTwistedAlpha`, `LinearMap.bialgWitnessTwistedAlpha_ne_id`,
  `LinearMap.isTransposedHomPoissonBialgebra_bialgWitnessTwisted`,
  `LinearMap.bialgWitnessTwisted_nontrivial`,
  `LinearMap.bialgWitness3Mul`, `LinearMap.bialgWitness3Br`, `LinearMap.bialgWitness3Delta`,
  `LinearMap.bialgWitness3DeltaLie`, `LinearMap.isTransposedHomPoissonBialgebra_bialgWitness3`:
  nontrivial `3`-dimensional and `4`-dimensional twisted bialgebra witnesses over commutative
  rings `R` and `ZMod 3`.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras
  and bialgebras*, arXiv:2106.03277 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

/-! ### 1. Invariant Bilinear Forms, Manin Triples, and Simultaneous-Invariance 3-Torsion -/

section ManinTriples
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A bilinear form `B` is *invariant* on `(μ, br, α)` if `B (μ x y) (α z) = B (α x) (μ y z)`
and `B (br x y) (α z) = B (α x) (br y z)` for all `x, y, z : A`. -/
def IsInvariantHomBilinForm (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) : Prop :=
  (∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z)) ∧
    (∀ x y z : A, B (br x y) (α z) = B (α x) (br y z))

theorem isInvariantHomBilinForm_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) :
    IsInvariantHomBilinForm μ br α B = ((∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z)) ∧
      (∀ x y z : A, B (br x y) (α z) = B (α x) (br y z))) := rfl

@[simp, grind =] theorem isInvariantHomBilinForm_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A} :
    IsInvariantHomBilinForm μ br α B ↔ (∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z)) ∧
      (∀ x y z : A, B (br x y) (α z) = B (α x) (br y z)) := Iff.rfl

/-- Associative multiplication invariance of `B`. -/
theorem IsInvariantHomBilinForm.mul_apply {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (hB : IsInvariantHomBilinForm μ br α B) (x y z : A) :
    B (μ x y) (α z) = B (α x) (μ y z) := hB.1 x y z

/-- Lie bracket invariance of `B`. -/
theorem IsInvariantHomBilinForm.br_apply {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (hB : IsInvariantHomBilinForm μ br α B) (x y z : A) :
    B (br x y) (α z) = B (α x) (br y z) := hB.2 x y z

/-- The zero bilinear form is invariant. -/
theorem isInvariantHomBilinForm_zero (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsInvariantHomBilinForm μ br α (0 : LinearMap.BilinForm R A) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `(μ, br, α, A₁, A₂, B)` is a *Manin triple of transposed Hom-Poisson algebras*. -/
def IsHomManinTriple (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (A₁ A₂ : Submodule R A) (B : LinearMap.BilinForm R A) : Prop :=
  IsTransposedHomPoisson μ br α ∧ B.IsSymm ∧ B.Nondegenerate ∧
    IsInvariantHomBilinForm μ br α B ∧ Submodule.IsHomSubalgebra μ br α A₁ ∧
    Submodule.IsHomSubalgebra μ br α A₂ ∧ IsCompl A₁ A₂ ∧
    (∀ x ∈ A₁, ∀ y ∈ A₁, B x y = 0) ∧ (∀ x ∈ A₂, ∀ y ∈ A₂, B x y = 0)

theorem isHomManinTriple_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (A₁ A₂ : Submodule R A) (B : LinearMap.BilinForm R A) :
    IsHomManinTriple μ br α A₁ A₂ B = (IsTransposedHomPoisson μ br α ∧ B.IsSymm ∧ B.Nondegenerate ∧
      IsInvariantHomBilinForm μ br α B ∧ Submodule.IsHomSubalgebra μ br α A₁ ∧
      Submodule.IsHomSubalgebra μ br α A₂ ∧ IsCompl A₁ A₂ ∧
      (∀ x ∈ A₁, ∀ y ∈ A₁, B x y = 0) ∧ (∀ x ∈ A₂, ∀ y ∈ A₂, B x y = 0)) := rfl

@[simp, grind =] theorem isHomManinTriple_iff {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {A₁ A₂ : Submodule R A} {B : LinearMap.BilinForm R A} :
    IsHomManinTriple μ br α A₁ A₂ B ↔ IsTransposedHomPoisson μ br α ∧ B.IsSymm ∧ B.Nondegenerate ∧
      IsInvariantHomBilinForm μ br α B ∧ Submodule.IsHomSubalgebra μ br α A₁ ∧
      Submodule.IsHomSubalgebra μ br α A₂ ∧ IsCompl A₁ A₂ ∧
      (∀ x ∈ A₁, ∀ y ∈ A₁, B x y = 0) ∧ (∀ x ∈ A₂, ∀ y ∈ A₂, B x y = 0) := Iff.rfl

variable (R A) in
/-- Canonical symmetric pairing `B_d (x, a) (y, b) = a y + b x` on `A × Module.Dual R A`. -/
def stdManinBilinForm : LinearMap.BilinForm R (A × Module.Dual R A) :=
  LinearMap.mk₂ R (fun p q ↦ p.2 q.1 + q.2 p.1)
    (fun _ _ _ ↦ by simp only [Prod.snd_add, Prod.fst_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

theorem stdManinBilinForm_def (p q : A × Module.Dual R A) :
    stdManinBilinForm R A p q = p.2 q.1 + q.2 p.1 := rfl

@[simp, grind =] theorem stdManinBilinForm_apply (p q : A × Module.Dual R A) :
    stdManinBilinForm R A p q = p.2 q.1 + q.2 p.1 := rfl

/-- `stdManinBilinForm R A` is symmetric. -/
theorem stdManinBilinForm_isSymm : (stdManinBilinForm R A).IsSymm :=
  ⟨fun p q ↦ by simp only [stdManinBilinForm_apply, add_comm]⟩

/-- `stdManinBilinForm R A` is nondegenerate whenever `Module.Dual.eval R A` is injective. -/
theorem stdManinBilinForm_nondegenerate_of_injective_eval
    (hinj : Function.Injective (Module.Dual.eval R A)) :
    (stdManinBilinForm R A).Nondegenerate := by
  have hsep : (stdManinBilinForm R A).SeparatingLeft := by
    rintro ⟨x, a⟩ h
    exact Prod.ext (hinj (LinearMap.ext fun b ↦ by simpa using h (0, b)))
      (LinearMap.ext fun y ↦ by simpa using h (y, 0))
  exact ⟨hsep, fun q hq ↦ hsep q fun p ↦ by rw [(stdManinBilinForm_isSymm).eq]; exact hq p⟩

/-- Over any field `K`, `stdManinBilinForm K A` is nondegenerate. -/
theorem stdManinBilinForm_nondegenerate {K : Type*} [Field K] [Module K A] :
    (stdManinBilinForm K A).Nondegenerate :=
  stdManinBilinForm_nondegenerate_of_injective_eval fun x₁ x₂ h ↦ by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K (x₁ - x₂)]
    intro φ; rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun h φ

/-- A *standard Manin triple* structure `(μD, brD, α ⊕ α*)` on `A × Module.Dual R A`. -/
def IsStdHomManinTriple (μA brA : A →ₗ[R] A →ₗ[R] A)
    (μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) (α : Module.End R A)
    (μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)) :
    Prop :=
  IsTransposedHomPoisson μD brD (homSemidirectAlpha α (Module.Dual.transpose α)) ∧
    IsHomPairHom μA brA α μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
      (LinearMap.inl R A (Module.Dual R A)) ∧
    IsHomPairHom μB brB (Module.Dual.transpose α) μD brD
      (homSemidirectAlpha α (Module.Dual.transpose α)) (LinearMap.inr R A (Module.Dual R A)) ∧
    IsInvariantHomBilinForm μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
      (stdManinBilinForm R A)

theorem isStdHomManinTriple_def (μA brA : A →ₗ[R] A →ₗ[R] A)
    (μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) (α : Module.End R A)
    (μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)) :
    IsStdHomManinTriple μA brA μB brB α μD brD =
      (IsTransposedHomPoisson μD brD (homSemidirectAlpha α (Module.Dual.transpose α)) ∧
        IsHomPairHom μA brA α μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
          (LinearMap.inl R A (Module.Dual R A)) ∧
        IsHomPairHom μB brB (Module.Dual.transpose α) μD brD
          (homSemidirectAlpha α (Module.Dual.transpose α)) (LinearMap.inr R A (Module.Dual R A)) ∧
        IsInvariantHomBilinForm μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
          (stdManinBilinForm R A)) := rfl

@[simp, grind =] theorem isStdHomManinTriple_iff {μA brA : A →ₗ[R] A →ₗ[R] A}
    {μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A} {α : Module.End R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)} :
    IsStdHomManinTriple μA brA μB brB α μD brD ↔
      IsTransposedHomPoisson μD brD (homSemidirectAlpha α (Module.Dual.transpose α)) ∧
        IsHomPairHom μA brA α μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
          (LinearMap.inl R A (Module.Dual R A)) ∧
        IsHomPairHom μB brB (Module.Dual.transpose α) μD brD
          (homSemidirectAlpha α (Module.Dual.transpose α)) (LinearMap.inr R A (Module.Dual R A)) ∧
        IsInvariantHomBilinForm μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
          (stdManinBilinForm R A) := Iff.rfl

private lemma isTransposedHomPoisson_of_inj_homPairHom {A₁ A₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    {f : A₁ →ₗ[R] A₂} (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f)
    (hinj : Function.Injective f) (h₂ : IsTransposedHomPoisson μ₂ br₂ α₂) :
    IsTransposedHomPoisson μ₁ br₁ α₁ := by
  refine ⟨⟨fun x y ↦ hinj ?_, fun x y z ↦ hinj ?_⟩,
      ⟨fun x y ↦ hinj ?_, fun x y z ↦ hinj ?_⟩, fun x y z ↦ hinj ?_⟩
  · simp only [hf.map_mul, h₂.1.comm (f x) (f y)]
  · simp only [hf.map_mul, hf.map_alpha, h₂.1.assoc (f x) (f y) (f z)]
  · simp only [hf.map_br, map_neg, h₂.2.1.skew (f x) (f y)]
  · simpa only [cyclicSum_apply, map_add, hf.map_br, hf.map_alpha, map_zero] using
      h₂.2.1.jacobi (f x) (f y) (f z)
  · simpa only [map_nsmul, map_add, hf.map_mul, hf.map_br, hf.map_alpha] using
      h₂.transposedHomLeibniz (f x) (f y) (f z)

/-- The first factor `(μA, brA, α)` of a standard Manin triple is transposed Hom-Poisson. -/
theorem IsStdHomManinTriple.isTransposedHomPoisson_left {μA brA : A →ₗ[R] A →ₗ[R] A}
    {μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A} {α : Module.End R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD) : IsTransposedHomPoisson μA brA α :=
  isTransposedHomPoisson_of_inj_homPairHom h.2.1 LinearMap.inl_injective h.1

/-- The dual factor `(μB, brB, α*)` of a standard Manin triple is transposed Hom-Poisson. -/
theorem IsStdHomManinTriple.isTransposedHomPoisson_right {μA brA : A →ₗ[R] A →ₗ[R] A}
    {μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A} {α : Module.End R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD) :
    IsTransposedHomPoisson μB brB (Module.Dual.transpose α) :=
  isTransposedHomPoisson_of_inj_homPairHom h.2.2.1 LinearMap.inr_injective h.1

private lemma isHomSubalgebra_range_of_homPairHom {A₁ A₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    {f : A₁ →ₗ[R] A₂} (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) :
    Submodule.IsHomSubalgebra μ₂ br₂ α₂ (LinearMap.range f) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact ⟨α₁ x, hf.map_alpha x⟩,
   by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨μ₁ x y, hf.map_mul x y⟩,
   by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨br₁ x y, hf.map_br x y⟩⟩

/-- Every standard Manin triple induces a Manin triple on `A × Module.Dual R A` whenever
`Module.Dual.eval R A` is injective. -/
theorem IsStdHomManinTriple.isHomManinTriple_of_injective_eval {μA brA : A →ₗ[R] A →ₗ[R] A}
    {μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A} {α : Module.End R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD)
    (hinj : Function.Injective (Module.Dual.eval R A)) :
    IsHomManinTriple μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
      (LinearMap.range (LinearMap.inl R A (Module.Dual R A)))
      (LinearMap.range (LinearMap.inr R A (Module.Dual R A))) (stdManinBilinForm R A) := by
  refine ⟨h.1, stdManinBilinForm_isSymm, stdManinBilinForm_nondegenerate_of_injective_eval hinj,
    h.2.2.2, isHomSubalgebra_range_of_homPairHom h.2.1,
    isHomSubalgebra_range_of_homPairHom h.2.2.1, ?_, ?_, ?_⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨Submodule.ext fun ⟨x, a⟩ ↦ ?_, Submodule.ext fun ⟨x, a⟩ ↦ ?_⟩
    · simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.inl_apply,
        LinearMap.inr_apply, Prod.ext_iff, Submodule.mem_bot]
      exact ⟨fun ⟨⟨x', hx', ha'⟩, ⟨a', h0, _⟩⟩ ↦ ⟨h0.symm, ha'.symm⟩,
        fun ⟨hx, ha⟩ ↦ ⟨⟨0, hx.symm, ha.symm⟩, ⟨0, hx.symm, ha.symm⟩⟩⟩
    · simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.inl_apply,
        LinearMap.inr_apply, Submodule.mem_top, iff_true]
      exact ⟨(x, 0), ⟨x, rfl⟩, (0, a), ⟨a, rfl⟩, by ext <;> simp⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; simp
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simp

/-- Every standard Manin triple on a reflexive module (in particular any finite free module)
induces a Manin triple on `A × Module.Dual R A`. -/
theorem IsStdHomManinTriple.isHomManinTriple [Module.IsReflexive R A]
    {μA brA : A →ₗ[R] A →ₗ[R] A}
    {μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A} {α : Module.End R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD) :
    IsHomManinTriple μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
      (LinearMap.range (LinearMap.inl R A (Module.Dual R A)))
      (LinearMap.range (LinearMap.inr R A (Module.Dual R A))) (stdManinBilinForm R A) :=
  h.isHomManinTriple_of_injective_eval (Module.evalEquiv R A).injective

/-- **Simultaneous-invariance torsion constraint**: if `(μ, br, α)` admits a nondegenerate
invariant bilinear form `B` for which `α` is `B`-self-adjoint and satisfies the centroid
identities `α (μ x y) = μ (α x) y` and `α (br x y) = br (α x) y`, and `2` is invertible in `R`,
then `(3 : ℕ) • μ (α z) (br x y) = 0` for all `x, y, z : A`. -/
theorem IsTransposedHomPoisson.three_nsmul_mul_br_eq_zero_of_invariant [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} (h : IsTransposedHomPoisson μ br α)
    {B : LinearMap.BilinForm R A} (hBnd : B.Nondegenerate)
    (hBinv : IsInvariantHomBilinForm μ br α B) (hαB : ∀ u v : A, B (α u) v = B u (α v))
    (hαμ : ∀ x y : A, α (μ x y) = μ (α x) y) (hαbr : ∀ x y : A, α (br x y) = br (α x) y)
    (x y z : A) : (3 : ℕ) • μ (α z) (br x y) = 0 := by
  have hαbrR : ∀ a b : A, α (br a b) = br a (α b) := fun a b ↦ by
    rw [h.2.1.skew a b, map_neg, hαbr b a, h.2.1.skew (α b) a, neg_neg]
  have h1 : ∀ u v w t : A, B (br (μ t u) (α v)) w = B (α t) (μ u (br v w)) := fun u v w t ↦ by
    rw [← hαbrR (μ t u) v, hαB, hBinv.br_apply (μ t u) v w, hαB (μ t u) (br v w),
      hBinv.mul_apply t u (br v w)]
  have h2 : ∀ u v w t : A, B (br (α u) (μ t v)) w = B (α t) (μ v (br w u)) := fun u v w t ↦ by
    rw [h.2.1.skew (α u) (μ t v), map_neg, LinearMap.neg_apply, h1 v u w t, h.2.1.skew u w,
      map_neg, map_neg, neg_neg]
  apply hBnd.1; intro w
  have hL : B ((2 : ℕ) • μ (α z) (br x y)) w = B (α z) (μ x (br y w) + μ y (br w x)) := by
    rw [h.transposedHomLeibniz x y z, map_add, LinearMap.add_apply, h1 x y w z, h2 x y w z, map_add]
  have hmid : B (μ (α z) (br x y)) w = B (α z) (μ w (br x y)) := by
    rw [← hαμ z (br x y), hαB, hBinv.mul_apply z (br x y) w, h.1.comm (br x y) w]
  have hR : B (α z) (μ x (br y w) + μ y (br w x)) = -B (μ (α z) (br x y)) w := by
    rw [hαB z _, map_add, hαμ x _, hαμ y _,
      eq_neg_of_add_eq_zero_left (h.cyclic_mul_apply x y w), map_neg, ← hαμ w (br x y),
      ← hαB z (μ w (br x y)), ← hmid]
  have h3 : B ((3 : ℕ) • μ (α z) (br x y)) w =
      B ((2 : ℕ) • μ (α z) (br x y)) w + B (μ (α z) (br x y)) w := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, map_add, LinearMap.add_apply]
  rw [h3, hL, hR, neg_add_cancel]

/-- Untwisted (`α = LinearMap.id`) specialization of
`LinearMap.IsTransposedHomPoisson.three_nsmul_mul_br_eq_zero_of_invariant`. -/
theorem IsTransposedHomPoisson.three_nsmul_mul_br_eq_zero_of_invariant_id [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedHomPoisson μ br LinearMap.id)
    {B : LinearMap.BilinForm R A} (hBnd : B.Nondegenerate)
    (hBinv : IsInvariantHomBilinForm μ br LinearMap.id B) (x y z : A) :
    (3 : ℕ) • μ z (br x y) = 0 :=
  h.three_nsmul_mul_br_eq_zero_of_invariant hBnd hBinv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) x y z

end ManinTriples

/-! ### 2. Hom-Lie, Infinitesimal, and Transposed Hom-Poisson Bialgebras -/

section Bialgebras
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- `(br, δ, α)` is a *Hom-Lie bialgebra*. -/
def IsHomLieBialgebra (br : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    Prop :=
  IsHomLieBracket br α ∧ IsHomCoLie δ α ∧ ∀ x y : A, δ (br x y) =
    (TensorProduct.map (br x) α + TensorProduct.map α (br x)) (δ y) -
      (TensorProduct.map (br y) α + TensorProduct.map α (br y)) (δ x)

theorem isHomLieBialgebra_def (br : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) :
    IsHomLieBialgebra br δ α = (IsHomLieBracket br α ∧ IsHomCoLie δ α ∧ ∀ x y : A, δ (br x y) =
      (TensorProduct.map (br x) α + TensorProduct.map α (br x)) (δ y) -
        (TensorProduct.map (br y) α + TensorProduct.map α (br y)) (δ x)) := rfl

@[simp, grind =] theorem isHomLieBialgebra_iff {br : A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A}
    {α : Module.End R A} :
    IsHomLieBialgebra br δ α ↔ IsHomLieBracket br α ∧ IsHomCoLie δ α ∧ ∀ x y : A, δ (br x y) =
      (TensorProduct.map (br x) α + TensorProduct.map α (br x)) (δ y) -
        (TensorProduct.map (br y) α + TensorProduct.map α (br y)) (δ x) := Iff.rfl

/-- Zero cobracket on a Hom-Lie algebra defines a Hom-Lie bialgebra. -/
theorem isHomLieBialgebra_zero {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hbr : IsHomLieBracket br α) : IsHomLieBialgebra br 0 α :=
  ⟨hbr, isHomCoLie_zero α, fun _ _ ↦ by simp⟩

/-- `(br, δ, α)` is a *coboundary Hom-Lie bialgebra*. -/
def IsCoboundaryHomLieBialgebra (br : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) : Prop :=
  IsHomLieBialgebra br δ α ∧ ∃ r : A ⊗[R] A, TensorProduct.map α α r = r ∧
    ∀ x : A, δ x = (TensorProduct.map (br x) α + TensorProduct.map α (br x)) r

theorem isCoboundaryHomLieBialgebra_def (br : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) :
    IsCoboundaryHomLieBialgebra br δ α = (IsHomLieBialgebra br δ α ∧
      ∃ r : A ⊗[R] A, TensorProduct.map α α r = r ∧
        ∀ x : A, δ x = (TensorProduct.map (br x) α + TensorProduct.map α (br x)) r) := rfl

@[simp, grind =] theorem isCoboundaryHomLieBialgebra_iff {br : A →ₗ[R] A →ₗ[R] A}
    {δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} :
    IsCoboundaryHomLieBialgebra br δ α ↔ IsHomLieBialgebra br δ α ∧
      ∃ r : A ⊗[R] A, TensorProduct.map α α r = r ∧
        ∀ x : A, δ x = (TensorProduct.map (br x) α + TensorProduct.map α (br x)) r := Iff.rfl

/-- Zero cobracket on a Hom-Lie algebra is coboundary (with `r = 0`). -/
theorem isCoboundaryHomLieBialgebra_zero {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hbr : IsHomLieBracket br α) : IsCoboundaryHomLieBialgebra br 0 α :=
  ⟨isHomLieBialgebra_zero hbr, 0, by simp, fun _ ↦ by simp⟩

/-- `(μ, Δ, α)` is an *infinitesimal Hom-bialgebra*. -/
def IsInfinitesimalHomBialgebra (μ : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) : Prop :=
  IsCommHomAssociative μ α ∧ IsHomCoassociative Δ α ∧ ∀ x y : A,
    Δ (μ x y) = TensorProduct.map (μ (α x)) α (Δ y) + TensorProduct.map α (μ (α y)) (Δ x)

theorem isInfinitesimalHomBialgebra_def (μ : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) :
    IsInfinitesimalHomBialgebra μ Δ α = (IsCommHomAssociative μ α ∧ IsHomCoassociative Δ α ∧
      ∀ x y : A, Δ (μ x y) =
        TensorProduct.map (μ (α x)) α (Δ y) + TensorProduct.map α (μ (α y)) (Δ x)) := rfl

@[simp, grind =] theorem isInfinitesimalHomBialgebra_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {Δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} :
    IsInfinitesimalHomBialgebra μ Δ α ↔ IsCommHomAssociative μ α ∧ IsHomCoassociative Δ α ∧
      ∀ x y : A, Δ (μ x y) =
        TensorProduct.map (μ (α x)) α (Δ y) + TensorProduct.map α (μ (α y)) (Δ x) := Iff.rfl

/-- Zero coproduct on a commutative Hom-associative algebra defines an infinitesimal Hom-bialgebra.
-/
theorem isInfinitesimalHomBialgebra_zero {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hμ : IsCommHomAssociative μ α) : IsInfinitesimalHomBialgebra μ 0 α :=
  ⟨hμ, isHomCoassociative_zero α, fun _ _ ↦ by simp⟩

/-- `(μ, Δ, α)` is a *coboundary infinitesimal Hom-bialgebra*. -/
def IsCoboundaryInfinitesimalHomBialgebra (μ : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) : Prop :=
  IsInfinitesimalHomBialgebra μ Δ α ∧ ∃ r : A ⊗[R] A, TensorProduct.map α α r = r ∧
    ∀ x : A, Δ x = (TensorProduct.map (μ x) α - TensorProduct.map α (μ x)) r

theorem isCoboundaryInfinitesimalHomBialgebra_def (μ : A →ₗ[R] A →ₗ[R] A)
    (Δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsCoboundaryInfinitesimalHomBialgebra μ Δ α = (IsInfinitesimalHomBialgebra μ Δ α ∧
      ∃ r : A ⊗[R] A, TensorProduct.map α α r = r ∧
        ∀ x : A, Δ x = (TensorProduct.map (μ x) α - TensorProduct.map α (μ x)) r) := rfl

@[simp, grind =] theorem isCoboundaryInfinitesimalHomBialgebra_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {Δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} :
    IsCoboundaryInfinitesimalHomBialgebra μ Δ α ↔ IsInfinitesimalHomBialgebra μ Δ α ∧
      ∃ r : A ⊗[R] A, TensorProduct.map α α r = r ∧
        ∀ x : A, Δ x = (TensorProduct.map (μ x) α - TensorProduct.map α (μ x)) r := Iff.rfl

/-- Zero coproduct on a commutative Hom-associative algebra is coboundary (with `r = 0`). -/
theorem isCoboundaryInfinitesimalHomBialgebra_zero {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hμ : IsCommHomAssociative μ α) : IsCoboundaryInfinitesimalHomBialgebra μ 0 α :=
  ⟨isInfinitesimalHomBialgebra_zero hμ, 0, by simp, fun _ ↦ by simp⟩

/-- `(μ, br, Δ, δ, α)` is a *transposed Hom-Poisson bialgebra* if `(μ, br, α)` is a transposed
Hom-Poisson algebra, `(Δ, δ, α)` is a transposed Hom-Poisson coalgebra, and the ten dualized
matched-pair compatibility equations hold. -/
def IsTransposedHomPoissonBialgebra (μ br : A →ₗ[R] A →ₗ[R] A) (Δ δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) : Prop :=
  IsTransposedHomPoisson μ br α ∧ IsTransposedHomPoissonCoalgebra Δ δ α ∧
    (∀ x y : A, TensorProduct.map α LinearMap.id (Δ (μ x y)) =
      TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
        TensorProduct.map (μ y) LinearMap.id (Δ (α x))) ∧
    (∀ x y : A, Δ (μ (α x) y) =
      TensorProduct.map α (μ x) (Δ y) + TensorProduct.map (α ∘ₗ μ y) LinearMap.id (Δ x)) ∧
    (∀ x y : A, ((LinearMap.id : Module.End R (A ⊗[R] A)) - (TensorProduct.comm R A A).toLinearMap)
      (TensorProduct.map (μ x) α (Δ y) + TensorProduct.map LinearMap.id (α ∘ₗ μ y) (Δ x)) = 0) ∧
    (∀ x y : A, TensorProduct.map LinearMap.id (μ (α y)) (Δ x) +
        TensorProduct.map (μ x) LinearMap.id (Δ (α y)) =
      TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
        TensorProduct.map (μ y) LinearMap.id (Δ (α x))) ∧
    (∀ x y : A, TensorProduct.map α LinearMap.id (δ (br x y)) =
      TensorProduct.map (br x) LinearMap.id (δ (α y)) +
        TensorProduct.map LinearMap.id (br (α x)) (δ y) -
        TensorProduct.map (br y) LinearMap.id (δ (α x)) -
        TensorProduct.map LinearMap.id (br (α y)) (δ x)) ∧
    (∀ x y : A, δ (br (α x) y) = (TensorProduct.map (br x) α + TensorProduct.map α (br x)) (δ y) -
      (TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A)) +
        TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y)) (δ x)) ∧
    (∀ x y : A, (2 : ℕ) • δ (μ (α x) y) =
      (TensorProduct.map (μ x) α + TensorProduct.map α (μ x)) (δ y) +
        (TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y) -
          TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A))) (Δ x)) ∧
    (∀ x y : A, Δ (br (α x) y) = TensorProduct.map (μ x) α (δ y) +
      (2 : ℕ) • TensorProduct.map (α ∘ₗ μ y) LinearMap.id (δ x) +
      TensorProduct.map LinearMap.id (α ∘ₗ br y) (Δ x) +
      (2 : ℕ) • TensorProduct.map α (br x) (Δ y)) ∧
    (∀ x y : A, (2 : ℕ) • TensorProduct.map α LinearMap.id (Δ (br x y)) =
      TensorProduct.map (μ y) LinearMap.id (δ (α x)) -
        TensorProduct.map (μ x) LinearMap.id (δ (α y)) +
        TensorProduct.map LinearMap.id (br (α x)) (Δ y) -
        TensorProduct.map LinearMap.id (br (α y)) (Δ x)) ∧
    (∀ x y : A, TensorProduct.map α LinearMap.id (δ (μ x y)) =
      (2 : ℕ) • TensorProduct.map LinearMap.id (μ (α x)) (δ y) -
        TensorProduct.map (μ x) LinearMap.id (δ (α y)) -
        TensorProduct.map LinearMap.id (br (α y)) (Δ x) -
        (2 : ℕ) • TensorProduct.map (br y) LinearMap.id (Δ (α x)))

theorem isTransposedHomPoissonBialgebra_def (μ br : A →ₗ[R] A →ₗ[R] A)
    (Δ δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsTransposedHomPoissonBialgebra μ br Δ δ α = (IsTransposedHomPoisson μ br α ∧
      IsTransposedHomPoissonCoalgebra Δ δ α ∧
      (∀ x y : A, TensorProduct.map α LinearMap.id (Δ (μ x y)) =
        TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
        TensorProduct.map (μ y) LinearMap.id (Δ (α x))) ∧
      (∀ x y : A, Δ (μ (α x) y) =
        TensorProduct.map α (μ x) (Δ y) + TensorProduct.map (α ∘ₗ μ y) LinearMap.id (Δ x)) ∧
      (∀ x y : A,
        ((LinearMap.id : Module.End R (A ⊗[R] A)) - (TensorProduct.comm R A A).toLinearMap)
        (TensorProduct.map (μ x) α (Δ y) + TensorProduct.map LinearMap.id (α ∘ₗ μ y) (Δ x)) = 0) ∧
      (∀ x y : A, TensorProduct.map LinearMap.id (μ (α y)) (Δ x) +
          TensorProduct.map (μ x) LinearMap.id (Δ (α y)) =
        TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
        TensorProduct.map (μ y) LinearMap.id (Δ (α x))) ∧
      (∀ x y : A, TensorProduct.map α LinearMap.id (δ (br x y)) =
        TensorProduct.map (br x) LinearMap.id (δ (α y)) +
        TensorProduct.map LinearMap.id (br (α x)) (δ y) -
          TensorProduct.map (br y) LinearMap.id (δ (α x)) -
        TensorProduct.map LinearMap.id (br (α y)) (δ x)) ∧
      (∀ x y : A, δ (br (α x) y) = (TensorProduct.map (br x) α + TensorProduct.map α (br x)) (δ y) -
        (TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A)) +
          TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y)) (δ x)) ∧
      (∀ x y : A, (2 : ℕ) • δ (μ (α x) y) =
        (TensorProduct.map (μ x) α + TensorProduct.map α (μ x)) (δ y) +
          (TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y) -
            TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A))) (Δ x)) ∧
      (∀ x y : A, Δ (br (α x) y) = TensorProduct.map (μ x) α (δ y) +
        (2 : ℕ) • TensorProduct.map (α ∘ₗ μ y) LinearMap.id (δ x) +
        TensorProduct.map LinearMap.id (α ∘ₗ br y) (Δ x) +
      (2 : ℕ) • TensorProduct.map α (br x) (Δ y)) ∧
      (∀ x y : A, (2 : ℕ) • TensorProduct.map α LinearMap.id (Δ (br x y)) =
        TensorProduct.map (μ y) LinearMap.id (δ (α x)) -
        TensorProduct.map (μ x) LinearMap.id (δ (α y)) +
          TensorProduct.map LinearMap.id (br (α x)) (Δ y) -
        TensorProduct.map LinearMap.id (br (α y)) (Δ x)) ∧
      (∀ x y : A, TensorProduct.map α LinearMap.id (δ (μ x y)) =
        (2 : ℕ) • TensorProduct.map LinearMap.id (μ (α x)) (δ y) -
          TensorProduct.map (μ x) LinearMap.id (δ (α y)) -
          TensorProduct.map LinearMap.id (br (α y)) (Δ x) -
          (2 : ℕ) • TensorProduct.map (br y) LinearMap.id (Δ (α x)))) := rfl

@[simp, grind =] theorem isTransposedHomPoissonBialgebra_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {Δ δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} :
    IsTransposedHomPoissonBialgebra μ br Δ δ α ↔ IsTransposedHomPoisson μ br α ∧
      IsTransposedHomPoissonCoalgebra Δ δ α ∧
      (∀ x y : A, TensorProduct.map α LinearMap.id (Δ (μ x y)) =
        TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
        TensorProduct.map (μ y) LinearMap.id (Δ (α x))) ∧
      (∀ x y : A, Δ (μ (α x) y) =
        TensorProduct.map α (μ x) (Δ y) + TensorProduct.map (α ∘ₗ μ y) LinearMap.id (Δ x)) ∧
      (∀ x y : A,
        ((LinearMap.id : Module.End R (A ⊗[R] A)) - (TensorProduct.comm R A A).toLinearMap)
        (TensorProduct.map (μ x) α (Δ y) + TensorProduct.map LinearMap.id (α ∘ₗ μ y) (Δ x)) = 0) ∧
      (∀ x y : A, TensorProduct.map LinearMap.id (μ (α y)) (Δ x) +
          TensorProduct.map (μ x) LinearMap.id (Δ (α y)) =
        TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
        TensorProduct.map (μ y) LinearMap.id (Δ (α x))) ∧
      (∀ x y : A, TensorProduct.map α LinearMap.id (δ (br x y)) =
        TensorProduct.map (br x) LinearMap.id (δ (α y)) +
        TensorProduct.map LinearMap.id (br (α x)) (δ y) -
          TensorProduct.map (br y) LinearMap.id (δ (α x)) -
        TensorProduct.map LinearMap.id (br (α y)) (δ x)) ∧
      (∀ x y : A, δ (br (α x) y) = (TensorProduct.map (br x) α + TensorProduct.map α (br x)) (δ y) -
        (TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A)) +
          TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y)) (δ x)) ∧
      (∀ x y : A, (2 : ℕ) • δ (μ (α x) y) =
        (TensorProduct.map (μ x) α + TensorProduct.map α (μ x)) (δ y) +
          (TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y) -
            TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A))) (Δ x)) ∧
      (∀ x y : A, Δ (br (α x) y) = TensorProduct.map (μ x) α (δ y) +
        (2 : ℕ) • TensorProduct.map (α ∘ₗ μ y) LinearMap.id (δ x) +
        TensorProduct.map LinearMap.id (α ∘ₗ br y) (Δ x) +
      (2 : ℕ) • TensorProduct.map α (br x) (Δ y)) ∧
      (∀ x y : A, (2 : ℕ) • TensorProduct.map α LinearMap.id (Δ (br x y)) =
        TensorProduct.map (μ y) LinearMap.id (δ (α x)) -
        TensorProduct.map (μ x) LinearMap.id (δ (α y)) +
          TensorProduct.map LinearMap.id (br (α x)) (Δ y) -
        TensorProduct.map LinearMap.id (br (α y)) (Δ x)) ∧
      (∀ x y : A, TensorProduct.map α LinearMap.id (δ (μ x y)) =
        (2 : ℕ) • TensorProduct.map LinearMap.id (μ (α x)) (δ y) -
          TensorProduct.map (μ x) LinearMap.id (δ (α y)) -
          TensorProduct.map LinearMap.id (br (α y)) (Δ x) -
          (2 : ℕ) • TensorProduct.map (br y) LinearMap.id (Δ (α x))) := Iff.rfl

/-- Zero coproducts `(0, 0)` on a transposed Hom-Poisson algebra define a transposed Hom-Poisson
bialgebra. -/
theorem isTransposedHomPoissonBialgebra_zero {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsTransposedHomPoisson μ br α) : IsTransposedHomPoissonBialgebra μ br 0 0 α :=
  ⟨h, isTransposedHomPoissonCoalgebra_zero α,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- In the untwisted case `α = LinearMap.id`, every transposed Hom-Poisson bialgebra restricts to
a Hom-Lie bialgebra on `(br, δ, id)`. -/
theorem IsTransposedHomPoissonBialgebra.isHomLieBialgebra_id {μ br : A →ₗ[R] A →ₗ[R] A}
    {Δ δ : A →ₗ[R] A ⊗[R] A} (h : IsTransposedHomPoissonBialgebra μ br Δ δ LinearMap.id) :
    IsHomLieBialgebra br δ LinearMap.id := by
  refine ⟨h.1.2.1, h.2.1.2.2.1, fun x y ↦ ?_⟩
  have h5 := h.2.2.2.2.2.2.1 x y
  simp only [TensorProduct.map_id, LinearMap.id_apply, LinearMap.add_apply] at h5 ⊢
  rw [h5]; abel

/-- In the untwisted case `α = LinearMap.id`, every transposed Hom-Poisson bialgebra restricts to
an infinitesimal Hom-bialgebra on `(μ, Δ, id)`. -/
theorem IsTransposedHomPoissonBialgebra.isInfinitesimalHomBialgebra_id
    {μ br : A →ₗ[R] A →ₗ[R] A} {Δ δ : A →ₗ[R] A ⊗[R] A}
    (h : IsTransposedHomPoissonBialgebra μ br Δ δ LinearMap.id) :
    IsInfinitesimalHomBialgebra μ Δ LinearMap.id := by
  refine ⟨h.1.1, h.2.1.2.1, fun x y ↦ ?_⟩
  have h1 := h.2.2.1 x y
  have hcocomm : ∀ z : A, (TensorProduct.comm R A A).toLinearMap (Δ z) = Δ z :=
    fun z ↦ LinearMap.congr_fun h.2.1.1 z
  have hm2 : (TensorProduct.comm R A A).toLinearMap (TensorProduct.map (μ y) LinearMap.id (Δ x)) =
      TensorProduct.map LinearMap.id (μ y) (Δ x) := by
    have hm : (TensorProduct.comm R A A).toLinearMap (TensorProduct.map (μ y) LinearMap.id (Δ x)) =
        TensorProduct.map LinearMap.id (μ y) ((TensorProduct.comm R A A).toLinearMap (Δ x)) :=
      (Δ x).inductionOn (fun a b ↦ by simp) (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])
    rw [hm, hcocomm x]
  have hswap : (TensorProduct.comm R A A).toLinearMap
      (TensorProduct.map LinearMap.id (μ x) (Δ y)) =
      TensorProduct.map (μ x) LinearMap.id (Δ y) := by
    have hm : (TensorProduct.comm R A A).toLinearMap (TensorProduct.map LinearMap.id (μ x) (Δ y)) =
        TensorProduct.map (μ x) LinearMap.id ((TensorProduct.comm R A A).toLinearMap (Δ y)) :=
      (Δ y).inductionOn (fun a b ↦ by simp) (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])
    rw [hm, hcocomm y]
  simp only [TensorProduct.map_id, LinearMap.id_apply] at h1 ⊢
  rw [← hcocomm (μ x y), h1, map_add, hswap, hm2, add_comm]

end Bialgebras

/-! ### 4. Nontrivial Bialgebra Witnesses over Commutative Rings and `ZMod 3` -/

section Witnesses

section CommRingWitnesses
variable (R : Type*) [CommRing R]

/-- Commutative multiplication `e₀ · e₀ = e₁` on `Fin 3 → R`. -/
def bialgWitness0Mul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem bialgWitness0Mul_def (x y : Fin 3 → R) :
    bialgWitness0Mul R x y = fun i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 := rfl

@[simp, grind =] theorem bialgWitness0Mul_apply (x y : Fin 3 → R) (i : Fin 3) :
    bialgWitness0Mul R x y i = match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 := rfl

/-- Lie bracket `{e₀, e₂} = e₂` on `Fin 3 → R`. -/
def bialgWitness0Br : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

theorem bialgWitness0Br_def (x y : Fin 3 → R) :
    bialgWitness0Br R x y = fun i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0 := rfl

@[simp, grind =] theorem bialgWitness0Br_apply (x y : Fin 3 → R) (i : Fin 3) :
    bialgWitness0Br R x y i = match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0 := rfl

/-- Comultiplication `Δ(e₀) = e₁ ⊗ₜ e₁` on `Fin 3 → R`. -/
noncomputable def bialgWitness0Delta : (Fin 3 → R) →ₗ[R] (Fin 3 → R) ⊗[R] (Fin 3 → R) :=
  (LinearMap.proj 0 : (Fin 3 → R) →ₗ[R] R).smulRight
    ((Pi.single (1 : Fin 3) (1 : R)) ⊗ₜ[R] (Pi.single (1 : Fin 3) (1 : R)))

theorem bialgWitness0Delta_def (x : Fin 3 → R) :
    bialgWitness0Delta R x = x 0 • ((Pi.single (1 : Fin 3) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 3) (1 : R))) := rfl

@[simp, grind =] theorem bialgWitness0Delta_apply (x : Fin 3 → R) :
    bialgWitness0Delta R x = x 0 • ((Pi.single (1 : Fin 3) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 3) (1 : R))) := rfl

/-- Cobracket `δ(e₂) = e₁ ⊗ₜ e₂ - e₂ ⊗ₜ e₁` on `Fin 3 → R`. -/
noncomputable def bialgWitness0DeltaLie : (Fin 3 → R) →ₗ[R] (Fin 3 → R) ⊗[R] (Fin 3 → R) :=
  (LinearMap.proj 2 : (Fin 3 → R) →ₗ[R] R).smulRight
    ((Pi.single (1 : Fin 3) (1 : R)) ⊗ₜ[R] (Pi.single (2 : Fin 3) (1 : R)) -
      (Pi.single (2 : Fin 3) (1 : R)) ⊗ₜ[R] (Pi.single (1 : Fin 3) (1 : R)))

theorem bialgWitness0DeltaLie_def (x : Fin 3 → R) :
    bialgWitness0DeltaLie R x = x 2 • ((Pi.single (1 : Fin 3) (1 : R)) ⊗ₜ[R]
      (Pi.single (2 : Fin 3) (1 : R)) - (Pi.single (2 : Fin 3) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 3) (1 : R))) := rfl

@[simp, grind =] theorem bialgWitness0DeltaLie_apply (x : Fin 3 → R) :
    bialgWitness0DeltaLie R x = x 2 • ((Pi.single (1 : Fin 3) (1 : R)) ⊗ₜ[R]
      (Pi.single (2 : Fin 3) (1 : R)) - (Pi.single (2 : Fin 3) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 3) (1 : R))) := rfl

/-- The `3`-dimensional untwisted witness over any commutative ring `R` is a transposed
Hom-Poisson bialgebra. -/
theorem isTransposedHomPoissonBialgebra_bialgWitness0 :
    IsTransposedHomPoissonBialgebra (bialgWitness0Mul R) (bialgWitness0Br R)
      (bialgWitness0Delta R) (bialgWitness0DeltaLie R) LinearMap.id := by
  have hmul0 : ∀ x : Fin 3 → R, bialgWitness0Mul R x (Pi.single 1 1) = 0 ∧
      bialgWitness0Mul R (Pi.single 1 1) x = 0 ∧ bialgWitness0Mul R x (Pi.single 2 1) = 0 ∧
      bialgWitness0Mul R (Pi.single 2 1) x = 0 := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  have hbr0 : ∀ x : Fin 3 → R, bialgWitness0Br R x (Pi.single 1 1) = 0 ∧
      bialgWitness0Br R (Pi.single 1 1) x = 0 ∧
      bialgWitness0Br R x (Pi.single 2 1) = x 0 • Pi.single 2 1 ∧
      bialgWitness0Br R (Pi.single 2 1) x = -(x 0 • Pi.single 2 1) := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  have htp : IsTransposedHomPoisson (bialgWitness0Mul R) (bialgWitness0Br R) LinearMap.id := by
    refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩ <;>
      ext i <;> fin_cases i <;> first | (simp; done) | (simp; ring)
  have hco : IsTransposedHomPoissonCoalgebra (bialgWitness0Delta R) (bialgWitness0DeltaLie R)
      LinearMap.id := by
    rw [← isTransposedHomPoisson_dualComulMul_iff]
    have hd1 (a b : Module.Dual R (Fin 3 → R)) (x : Fin 3 → R) :
        dualComulMul (bialgWitness0Delta R) a b x =
          x 0 * (a (Pi.single 1 1) * b (Pi.single 1 1)) := by
      simp [dualComulMul_apply]
    have hd2 (a b : Module.Dual R (Fin 3 → R)) (x : Fin 3 → R) :
        dualComulMul (bialgWitness0DeltaLie R) a b x =
          x 2 * (a (Pi.single 1 1) * b (Pi.single 2 1) -
            a (Pi.single 2 1) * b (Pi.single 1 1)) := by
      simp [dualComulMul_apply]
    refine ⟨⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_⟩ <;>
      apply LinearMap.ext <;> intro x
    · simp only [hd1, mul_comm]
    · simp only [Module.Dual.transpose_apply, hd1, Fin.isValue, Pi.single_eq_of_ne', ne_eq,
        one_ne_zero, not_false_eq_true, zero_mul, mul_zero]
    · simp only [LinearMap.neg_apply, hd2]; ring
    · simp only [cyclicSum_apply, LinearMap.add_apply, LinearMap.zero_apply,
        Module.Dual.transpose_apply, LinearMap.comp_id, hd2, Fin.isValue, Pi.single_eq_of_ne',
        ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_same, zero_mul, one_mul]
      ring
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.Dual.transpose_apply, hd1, hd2,
        Fin.isValue, Pi.single_eq_of_ne', ne_eq, one_ne_zero, Fin.reduceEq, not_false_eq_true,
        zero_mul, mul_zero, sub_self, smul_zero, add_zero]
  have dd0 (a b : Module.Dual R (Fin 3 → R)) (z : Fin 3 → R) :
      TensorProduct.dualDistrib R (Fin 3 → R) (Fin 3 → R) (a ⊗ₜ[R] b)
          (bialgWitness0Delta R z) =
        z 0 * (a (Pi.single 1 1) * b (Pi.single 1 1)) := by
    simp only [bialgWitness0Delta_apply, map_smul, TensorProduct.dualDistrib_apply, smul_eq_mul]
  have ddl0 (a b : Module.Dual R (Fin 3 → R)) (z : Fin 3 → R) :
      TensorProduct.dualDistrib R (Fin 3 → R) (Fin 3 → R) (a ⊗ₜ[R] b)
          (bialgWitness0DeltaLie R z) =
        z 2 * (a (Pi.single 1 1) * b (Pi.single 2 1) -
          a (Pi.single 2 1) * b (Pi.single 1 1)) := by
    simp only [bialgWitness0DeltaLie_apply, map_smul, map_sub, TensorProduct.dualDistrib_apply,
      smul_eq_mul]
  refine ⟨htp, hco, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x y <;> apply eq_of_dualDistrib_tmul_eq <;> intro a b
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_add, dualDistrib_map_right, dd0,
      bialgWitness0Mul_apply, LinearMap.comp_apply, (hmul0 x).1, (hmul0 y).1, map_zero, zero_mul,
      mul_zero, add_zero]
  · simp only [LinearMap.id_apply, LinearMap.comp_apply, map_add, dualDistrib_map_right, dd0,
      bialgWitness0Mul_apply, (hmul0 x).1, (hmul0 y).1, map_zero, zero_mul, mul_zero, add_zero]
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub,
      map_add,
      dualDistrib_comm_right, dualDistrib_map_right, dd0, LinearMap.comp_apply, (hmul0 x).1,
      (hmul0 y).1, map_zero, zero_mul, mul_zero, add_zero, sub_self]
  · simp only [LinearMap.id_apply, map_add, dualDistrib_map_right, dd0, LinearMap.comp_apply,
      (hmul0 x).1, (hmul0 y).1, map_zero, zero_mul, mul_zero]
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_sub, map_add, dualDistrib_map_right,
      ddl0, bialgWitness0Br_apply, LinearMap.comp_apply, (hbr0 x).1, (hbr0 y).1, (hbr0 x).2.2.1,
      (hbr0 y).2.2.1, map_zero, map_smul, smul_eq_mul]
    ring
  · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      dualDistrib_map_right, ddl0, bialgWitness0Br_apply, (hbr0 x).1, (hbr0 y).1, (hbr0 x).2.2.1,
      (hbr0 y).2.2.1, map_zero, map_smul, smul_eq_mul]
    ring
  · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_nsmul, map_add, map_sub, dualDistrib_map_right, ddl0, dd0, bialgWitness0Mul_apply,
      (hmul0 x).1, (hmul0 x).2.2.1, (hbr0 y).1, map_zero, zero_mul, mul_zero, sub_self, smul_zero,
      add_zero]
  · simp only [LinearMap.id_apply, LinearMap.comp_apply, map_add, map_nsmul, dualDistrib_map_right,
      dd0, ddl0, bialgWitness0Br_apply, (hmul0 x).1, (hmul0 x).2.2.1, (hmul0 y).1,
      (hmul0 y).2.2.1, (hbr0 x).1, (hbr0 y).1, map_zero, zero_mul, mul_zero, sub_self, smul_zero,
      add_zero]
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_nsmul, map_sub, map_add,
      dualDistrib_map_right, dd0, ddl0, bialgWitness0Br_apply, LinearMap.comp_apply, (hmul0 x).1,
      (hmul0 x).2.2.1, (hmul0 y).1, (hmul0 y).2.2.1, (hbr0 x).1, (hbr0 y).1, map_zero, zero_mul,
      mul_zero, sub_self, smul_zero, add_zero]
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_sub, map_nsmul,
      dualDistrib_map_right, ddl0, dd0, bialgWitness0Mul_apply, LinearMap.comp_apply, (hmul0 x).1,
      (hmul0 x).2.2.1, (hbr0 y).1, map_zero, zero_mul, mul_zero, smul_zero, sub_zero]

/-- All four operations of the `3`-dimensional witness are nonvanishing over `[Nontrivial R]`. -/
theorem bialgWitness0_nontrivial [Nontrivial R] :
    bialgWitness0Mul R ≠ 0 ∧ bialgWitness0Br R ≠ 0 ∧ bialgWitness0Delta R ≠ 0 ∧
      bialgWitness0DeltaLie R ≠ 0 := by
  let e₀ : Fin 3 → R := Pi.single 0 1
  let e₂ : Fin 3 → R := Pi.single 2 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₀) 1
    simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₂) 2
    simp [e₀, e₂] at hv
  · have hv := congrArg (TensorProduct.dualDistrib R (Fin 3 → R) (Fin 3 → R)
      ((LinearMap.proj 1 : Module.Dual R (Fin 3 → R)) ⊗ₜ[R] LinearMap.proj 1))
      (LinearMap.congr_fun h e₀)
    simp [e₀] at hv
  · have hv := congrArg (TensorProduct.dualDistrib R (Fin 3 → R) (Fin 3 → R)
      ((LinearMap.proj 1 : Module.Dual R (Fin 3 → R)) ⊗ₜ[R] LinearMap.proj 2))
      (LinearMap.congr_fun h e₂)
    simp [e₂] at hv

/-- Commutative multiplication `e₀ · e₀ = e₁` on `Fin 4 → R`. -/
def bialgWitnessTwistedMul : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun x y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem bialgWitnessTwistedMul_def (x y : Fin 4 → R) :
    bialgWitnessTwistedMul R x y = fun i ↦ match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => 0 := rfl

@[simp, grind =] theorem bialgWitnessTwistedMul_apply (x y : Fin 4 → R) (i : Fin 4) :
    bialgWitnessTwistedMul R x y i = match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => 0 := rfl

/-- Lie bracket `{e₀, e₂} = e₂` on `Fin 4 → R`. -/
def bialgWitnessTwistedBr : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun x y i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0 | 3 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

theorem bialgWitnessTwistedBr_def (x y : Fin 4 → R) :
    bialgWitnessTwistedBr R x y = fun i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0 | 3 => 0 := rfl

@[simp, grind =] theorem bialgWitnessTwistedBr_apply (x y : Fin 4 → R) (i : Fin 4) :
    bialgWitnessTwistedBr R x y i = match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0 | 3 => 0 := rfl

/-- Comultiplication `Δ(e₀) = e₁ ⊗ₜ e₁` on `Fin 4 → R`. -/
noncomputable def bialgWitnessTwistedDelta : (Fin 4 → R) →ₗ[R] (Fin 4 → R) ⊗[R] (Fin 4 → R) :=
  (LinearMap.proj 0 : (Fin 4 → R) →ₗ[R] R).smulRight
    ((Pi.single (1 : Fin 4) (1 : R)) ⊗ₜ[R] (Pi.single (1 : Fin 4) (1 : R)))

theorem bialgWitnessTwistedDelta_def (x : Fin 4 → R) :
    bialgWitnessTwistedDelta R x = x 0 • ((Pi.single (1 : Fin 4) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 4) (1 : R))) := rfl

@[simp, grind =] theorem bialgWitnessTwistedDelta_apply (x : Fin 4 → R) :
    bialgWitnessTwistedDelta R x = x 0 • ((Pi.single (1 : Fin 4) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 4) (1 : R))) := rfl

/-- Cobracket `δ(e₂) = e₁ ⊗ₜ e₂ - e₂ ⊗ₜ e₁` on `Fin 4 → R`. -/
noncomputable def bialgWitnessTwistedDeltaLie : (Fin 4 → R) →ₗ[R] (Fin 4 → R) ⊗[R] (Fin 4 → R) :=
  (LinearMap.proj 2 : (Fin 4 → R) →ₗ[R] R).smulRight
    ((Pi.single (1 : Fin 4) (1 : R)) ⊗ₜ[R] (Pi.single (2 : Fin 4) (1 : R)) -
      (Pi.single (2 : Fin 4) (1 : R)) ⊗ₜ[R] (Pi.single (1 : Fin 4) (1 : R)))

theorem bialgWitnessTwistedDeltaLie_def (x : Fin 4 → R) :
    bialgWitnessTwistedDeltaLie R x = x 2 • ((Pi.single (1 : Fin 4) (1 : R)) ⊗ₜ[R]
      (Pi.single (2 : Fin 4) (1 : R)) - (Pi.single (2 : Fin 4) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 4) (1 : R))) := rfl

@[simp, grind =] theorem bialgWitnessTwistedDeltaLie_apply (x : Fin 4 → R) :
    bialgWitnessTwistedDeltaLie R x = x 2 • ((Pi.single (1 : Fin 4) (1 : R)) ⊗ₜ[R]
      (Pi.single (2 : Fin 4) (1 : R)) - (Pi.single (2 : Fin 4) (1 : R)) ⊗ₜ[R]
      (Pi.single (1 : Fin 4) (1 : R))) := rfl

/-- Involutive twisting endomorphism `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` on `Fin 4 → R`. -/
def bialgWitnessTwistedAlpha : Module.End R (Fin 4 → R) where
  toFun x i := match i with | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => -x 3
  map_add' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem bialgWitnessTwistedAlpha_def (x : Fin 4 → R) :
    bialgWitnessTwistedAlpha R x = fun i ↦ match i with
      | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => -x 3 := rfl

@[simp, grind =] theorem bialgWitnessTwistedAlpha_apply (x : Fin 4 → R) (i : Fin 4) :
    bialgWitnessTwistedAlpha R x i = match i with
      | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => -x 3 := rfl

/-- `bialgWitnessTwistedAlpha R` is an involution (`α ∘ₗ α = id`). -/
theorem bialgWitnessTwistedAlpha_comp_self :
    bialgWitnessTwistedAlpha R ∘ₗ bialgWitnessTwistedAlpha R = LinearMap.id := by
  ext x i; fin_cases i <;> simp

/-- `bialgWitnessTwistedAlpha R` is bijective over every commutative ring `R`. -/
theorem bijective_bialgWitnessTwistedAlpha : Function.Bijective (bialgWitnessTwistedAlpha R) :=
  Function.Involutive.bijective fun x ↦
    LinearMap.congr_fun (bialgWitnessTwistedAlpha_comp_self R) x

/-- `bialgWitnessTwistedAlpha R` is distinct from `LinearMap.id` whenever `2` is invertible in a
nontrivial commutative ring `R`. -/
theorem bialgWitnessTwistedAlpha_ne_id [Invertible (2 : R)] [Nontrivial R] :
    bialgWitnessTwistedAlpha R ≠ LinearMap.id := by
  intro h
  have hv := congrFun (LinearMap.congr_fun h (Pi.single (3 : Fin 4) (1 : R))) 3
  simp only [bialgWitnessTwistedAlpha_apply, LinearMap.id_apply, Pi.single_eq_same] at hv
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by nth_rw 1 [← hv]
      _ = 0 := neg_add_cancel 1
  have h1 : (1 : R) = 0 := by simpa [h2] using (invOf_mul_self (2 : R)).symm
  exact one_ne_zero h1

/-- The `4`-dimensional involutive-twist witness is a transposed Hom-Poisson bialgebra over every
commutative ring `R`. -/
theorem isTransposedHomPoissonBialgebra_bialgWitnessTwisted :
    IsTransposedHomPoissonBialgebra (bialgWitnessTwistedMul R) (bialgWitnessTwistedBr R)
      (bialgWitnessTwistedDelta R) (bialgWitnessTwistedDeltaLie R)
      (bialgWitnessTwistedAlpha R) := by
  have hαe : bialgWitnessTwistedAlpha R (Pi.single 1 1) = Pi.single 1 1 ∧
      bialgWitnessTwistedAlpha R (Pi.single 2 1) = Pi.single 2 1 := by
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  have hmul0 : ∀ x : Fin 4 → R, bialgWitnessTwistedMul R x (Pi.single 1 1) = 0 ∧
      bialgWitnessTwistedMul R (Pi.single 1 1) x = 0 ∧
      bialgWitnessTwistedMul R x (Pi.single 2 1) = 0 ∧
      bialgWitnessTwistedMul R (Pi.single 2 1) x = 0 := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  have hbr0 : ∀ x : Fin 4 → R, bialgWitnessTwistedBr R x (Pi.single 1 1) = 0 ∧
      bialgWitnessTwistedBr R (Pi.single 1 1) x = 0 ∧
      bialgWitnessTwistedBr R x (Pi.single 2 1) = x 0 • Pi.single 2 1 ∧
      bialgWitnessTwistedBr R (Pi.single 2 1) x = -(x 0 • Pi.single 2 1) := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  have htp : IsTransposedHomPoisson (bialgWitnessTwistedMul R) (bialgWitnessTwistedBr R)
      (bialgWitnessTwistedAlpha R) := by
    refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩ <;>
      ext i <;> fin_cases i <;> first | (simp; done) | (simp; ring)
  have hco : IsTransposedHomPoissonCoalgebra (bialgWitnessTwistedDelta R)
      (bialgWitnessTwistedDeltaLie R) (bialgWitnessTwistedAlpha R) := by
    rw [← isTransposedHomPoisson_dualComulMul_iff]
    have hd1 (a b : Module.Dual R (Fin 4 → R)) (x : Fin 4 → R) :
        dualComulMul (bialgWitnessTwistedDelta R) a b x =
          x 0 * (a (Pi.single 1 1) * b (Pi.single 1 1)) := by
      simp [dualComulMul_apply]
    have hd2 (a b : Module.Dual R (Fin 4 → R)) (x : Fin 4 → R) :
        dualComulMul (bialgWitnessTwistedDeltaLie R) a b x =
          x 2 * (a (Pi.single 1 1) * b (Pi.single 2 1) -
            a (Pi.single 2 1) * b (Pi.single 1 1)) := by
      simp [dualComulMul_apply]
    refine ⟨⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_⟩ <;>
      apply LinearMap.ext <;> intro x
    · simp only [hd1, mul_comm]
    · simp only [Module.Dual.transpose_apply, hd1, Fin.isValue, Pi.single_eq_of_ne', ne_eq,
        one_ne_zero, not_false_eq_true, zero_mul, mul_zero]
    · simp only [LinearMap.neg_apply, hd2]; ring
    · simp only [cyclicSum_apply, LinearMap.add_apply, LinearMap.zero_apply,
        Module.Dual.transpose_apply, LinearMap.comp_apply, hd2, hαe.1, hαe.2, Fin.isValue,
        Pi.single_eq_of_ne', ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_same, zero_mul,
        one_mul]
      ring
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.Dual.transpose_apply, hd1, hd2,
        Fin.isValue, Pi.single_eq_of_ne', ne_eq, one_ne_zero, Fin.reduceEq, not_false_eq_true,
        zero_mul, mul_zero, sub_self, smul_zero, add_zero]
  have ddt (a b : Module.Dual R (Fin 4 → R)) (z : Fin 4 → R) :
      TensorProduct.dualDistrib R (Fin 4 → R) (Fin 4 → R) (a ⊗ₜ[R] b)
          (bialgWitnessTwistedDelta R z) =
        z 0 * (a (Pi.single 1 1) * b (Pi.single 1 1)) := by
    simp only [bialgWitnessTwistedDelta_apply, map_smul, TensorProduct.dualDistrib_apply,
      smul_eq_mul]
  have ddlt (a b : Module.Dual R (Fin 4 → R)) (z : Fin 4 → R) :
      TensorProduct.dualDistrib R (Fin 4 → R) (Fin 4 → R) (a ⊗ₜ[R] b)
          (bialgWitnessTwistedDeltaLie R z) =
        z 2 * (a (Pi.single 1 1) * b (Pi.single 2 1) -
          a (Pi.single 2 1) * b (Pi.single 1 1)) := by
    simp only [bialgWitnessTwistedDeltaLie_apply, map_smul, map_sub,
      TensorProduct.dualDistrib_apply, smul_eq_mul]
  refine ⟨htp, hco, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x y <;> apply eq_of_dualDistrib_tmul_eq <;> intro a b
  · simp only [map_add, dualDistrib_map_right, ddt, bialgWitnessTwistedMul_apply,
      bialgWitnessTwistedAlpha_apply, LinearMap.comp_apply, LinearMap.id_apply, hαe.1,
      (hmul0 _).1, map_zero, zero_mul, mul_zero, add_zero]
  · simp only [map_add, dualDistrib_map_right, ddt, bialgWitnessTwistedMul_apply,
      LinearMap.comp_apply, LinearMap.id_apply, hαe.1, (hmul0 _).1, map_zero, zero_mul, mul_zero,
      add_zero]
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub,
      map_add,
      dualDistrib_comm_right, dualDistrib_map_right, ddt, LinearMap.comp_apply, hαe.1,
      (hmul0 _).1, map_zero, zero_mul, mul_zero, add_zero, sub_self]
  · simp only [map_add, dualDistrib_map_right, ddt, bialgWitnessTwistedAlpha_apply,
      LinearMap.comp_apply, LinearMap.id_apply, (hmul0 _).1, map_zero, zero_mul, mul_zero]
  · simp only [map_sub, map_add, dualDistrib_map_right, ddlt, bialgWitnessTwistedBr_apply,
      bialgWitnessTwistedAlpha_apply, LinearMap.comp_apply, LinearMap.id_apply, hαe.1, hαe.2,
      (hbr0 _).1, (hbr0 _).2.2.1, map_zero, map_smul, smul_eq_mul]
    ring
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, map_add,
      dualDistrib_map_right, ddlt, bialgWitnessTwistedBr_apply, bialgWitnessTwistedAlpha_apply,
      hαe.1, hαe.2, (hbr0 _).1, (hbr0 _).2.2.1, map_zero, map_smul, smul_eq_mul]
    ring
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_nsmul, map_add, map_sub, dualDistrib_map_right, ddlt, ddt, bialgWitnessTwistedMul_apply,
      hαe.1, hαe.2, (hmul0 _).1, (hmul0 _).2.2.1, (hbr0 _).1, map_zero, zero_mul, mul_zero,
      sub_self, smul_zero, add_zero]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add, map_nsmul, dualDistrib_map_right,
      ddt, ddlt, bialgWitnessTwistedBr_apply, hαe.1, hαe.2, (hmul0 _).1, (hmul0 _).2.2.1,
      (hbr0 _).1, map_zero, zero_mul, mul_zero, sub_self, smul_zero, add_zero]
  · simp only [map_nsmul, map_sub, map_add, dualDistrib_map_right, ddt, ddlt,
      bialgWitnessTwistedBr_apply, bialgWitnessTwistedAlpha_apply, LinearMap.comp_apply,
      LinearMap.id_apply, hαe.1, (hmul0 _).1, (hmul0 _).2.2.1, (hbr0 _).1, map_zero, zero_mul,
      mul_zero, sub_self, smul_zero, add_zero]
  · simp only [map_sub, map_nsmul, dualDistrib_map_right, ddlt, ddt, bialgWitnessTwistedMul_apply,
      bialgWitnessTwistedAlpha_apply, LinearMap.comp_apply, LinearMap.id_apply, hαe.1, hαe.2,
      (hmul0 _).1, (hmul0 _).2.2.1, (hbr0 _).1, map_zero, zero_mul, mul_zero, smul_zero, sub_zero]

/-- All four operations of the `4`-dimensional twisted witness are nonvanishing over
`[Nontrivial R]`. -/
theorem bialgWitnessTwisted_nontrivial [Nontrivial R] :
    bialgWitnessTwistedMul R ≠ 0 ∧ bialgWitnessTwistedBr R ≠ 0 ∧ bialgWitnessTwistedDelta R ≠ 0 ∧
      bialgWitnessTwistedDeltaLie R ≠ 0 := by
  let e₀ : Fin 4 → R := Pi.single 0 1
  let e₂ : Fin 4 → R := Pi.single 2 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₀) 1
    simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₂) 2
    simp [e₀, e₂] at hv
  · have hv := congrArg (TensorProduct.dualDistrib R (Fin 4 → R) (Fin 4 → R)
      ((LinearMap.proj 1 : Module.Dual R (Fin 4 → R)) ⊗ₜ[R] LinearMap.proj 1))
      (LinearMap.congr_fun h e₀)
    simp [e₀] at hv
  · have hv := congrArg (TensorProduct.dualDistrib R (Fin 4 → R) (Fin 4 → R)
      ((LinearMap.proj 1 : Module.Dual R (Fin 4 → R)) ⊗ₜ[R] LinearMap.proj 2))
      (LinearMap.congr_fun h e₂)
    simp [e₂] at hv

end CommRingWitnesses


/-- Characteristic-3 multiplication `e₀ · e₀ = e₁` on `Fin 3 → ZMod 3`. -/
def bialgWitness3Mul : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
  LinearMap.mk₂ (ZMod 3) (fun x y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem bialgWitness3Mul_def (x y : Fin 3 → ZMod 3) :
    bialgWitness3Mul x y = fun i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 := rfl

@[simp, grind =] theorem bialgWitness3Mul_apply (x y : Fin 3 → ZMod 3) (i : Fin 3) :
    bialgWitness3Mul x y i = match i with | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 := rfl

/-- Characteristic-3 bracket `{e₀, e₁} = e₂` on `Fin 3 → ZMod 3`. -/
def bialgWitness3Br : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
  LinearMap.mk₂ (ZMod 3) (fun x y i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

theorem bialgWitness3Br_def (x y : Fin 3 → ZMod 3) :
    bialgWitness3Br x y = fun i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 := rfl

@[simp, grind =] theorem bialgWitness3Br_apply (x y : Fin 3 → ZMod 3) (i : Fin 3) :
    bialgWitness3Br x y i = match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 := rfl

/-- Characteristic-3 comultiplication `Δ(e₀) = e₂ ⊗ₜ e₂` on `Fin 3 → ZMod 3`. -/
noncomputable def bialgWitness3Delta :
    (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) ⊗[ZMod 3] (Fin 3 → ZMod 3) :=
  (LinearMap.proj 0 : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3).smulRight
    ((Pi.single (2 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3] (Pi.single (2 : Fin 3) (1 : ZMod 3)))

theorem bialgWitness3Delta_def (x : Fin 3 → ZMod 3) :
    bialgWitness3Delta x = x 0 • ((Pi.single (2 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3]
      (Pi.single (2 : Fin 3) (1 : ZMod 3))) := rfl

@[simp, grind =] theorem bialgWitness3Delta_apply (x : Fin 3 → ZMod 3) :
    bialgWitness3Delta x = x 0 • ((Pi.single (2 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3]
      (Pi.single (2 : Fin 3) (1 : ZMod 3))) := rfl

/-- Characteristic-3 cobracket `δ(e₀) = e₂ ⊗ₜ e₁ - e₁ ⊗ₜ e₂` on `Fin 3 → ZMod 3`. -/
noncomputable def bialgWitness3DeltaLie :
    (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) ⊗[ZMod 3] (Fin 3 → ZMod 3) :=
  (LinearMap.proj 0 : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3).smulRight
    ((Pi.single (2 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3] (Pi.single (1 : Fin 3) (1 : ZMod 3)) -
      (Pi.single (1 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3] (Pi.single (2 : Fin 3) (1 : ZMod 3)))

theorem bialgWitness3DeltaLie_def (x : Fin 3 → ZMod 3) :
    bialgWitness3DeltaLie x = x 0 • ((Pi.single (2 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3]
      (Pi.single (1 : Fin 3) (1 : ZMod 3)) - (Pi.single (1 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3]
      (Pi.single (2 : Fin 3) (1 : ZMod 3))) := rfl

@[simp, grind =] theorem bialgWitness3DeltaLie_apply (x : Fin 3 → ZMod 3) :
    bialgWitness3DeltaLie x = x 0 • ((Pi.single (2 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3]
      (Pi.single (1 : Fin 3) (1 : ZMod 3)) - (Pi.single (1 : Fin 3) (1 : ZMod 3)) ⊗ₜ[ZMod 3]
      (Pi.single (2 : Fin 3) (1 : ZMod 3))) := rfl

/-- The characteristic-3 `3`-dimensional witness is a transposed Poisson bialgebra. -/
theorem isTransposedHomPoissonBialgebra_bialgWitness3 :
    IsTransposedHomPoissonBialgebra bialgWitness3Mul bialgWitness3Br
      bialgWitness3Delta bialgWitness3DeltaLie LinearMap.id := by
  have hmul0 : ∀ x : Fin 3 → ZMod 3, bialgWitness3Mul x (Pi.single 1 1) = 0 ∧
      bialgWitness3Mul (Pi.single 1 1) x = 0 ∧ bialgWitness3Mul x (Pi.single 2 1) = 0 ∧
      bialgWitness3Mul (Pi.single 2 1) x = 0 := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  have hbr0 : ∀ x : Fin 3 → ZMod 3, bialgWitness3Br x (Pi.single 2 1) = 0 ∧
      bialgWitness3Br (Pi.single 2 1) x = 0 ∧
      bialgWitness3Br x (Pi.single 1 1) = x 0 • Pi.single 2 1 ∧
      bialgWitness3Br (Pi.single 1 1) x = -(x 0 • Pi.single 2 1) := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  have htp : IsTransposedHomPoisson bialgWitness3Mul bialgWitness3Br LinearMap.id := by
    refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩ <;>
      ext i <;> fin_cases i <;> first | (simp; done) | (simp; ring)
  have hco :
      IsTransposedHomPoissonCoalgebra bialgWitness3Delta bialgWitness3DeltaLie LinearMap.id := by
    rw [← isTransposedHomPoisson_dualComulMul_iff]
    have hd1 (a b : Module.Dual (ZMod 3) (Fin 3 → ZMod 3)) (x : Fin 3 → ZMod 3) :
        dualComulMul bialgWitness3Delta a b x = x 0 * (a (Pi.single 2 1) * b (Pi.single 2 1)) := by
      simp [dualComulMul_apply]
    have hd2 (a b : Module.Dual (ZMod 3) (Fin 3 → ZMod 3)) (x : Fin 3 → ZMod 3) :
        dualComulMul bialgWitness3DeltaLie a b x =
          x 0 * (a (Pi.single 2 1) * b (Pi.single 1 1) -
            a (Pi.single 1 1) * b (Pi.single 2 1)) := by
      simp [dualComulMul_apply]
    refine ⟨⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_⟩ <;>
      apply LinearMap.ext <;> intro x
    · simp only [hd1, mul_comm]
    · simp only [Module.Dual.transpose_apply, hd1, Fin.isValue, Pi.single_eq_of_ne', ne_eq,
        Fin.reduceEq, not_false_eq_true, zero_mul, mul_zero]
    · simp only [LinearMap.neg_apply, hd2]; ring
    · simp only [cyclicSum_apply, LinearMap.add_apply, LinearMap.zero_apply,
        Module.Dual.transpose_apply, hd2, Fin.isValue, Pi.single_eq_of_ne', ne_eq, Fin.reduceEq,
        not_false_eq_true, zero_mul, sub_self, mul_zero, add_zero]
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.Dual.transpose_apply, hd1, hd2,
        Fin.isValue, Pi.single_eq_of_ne', ne_eq, Fin.reduceEq, not_false_eq_true, zero_mul,
        sub_self, mul_zero, smul_zero, add_zero]
  have dd3 (a b : Module.Dual (ZMod 3) (Fin 3 → ZMod 3)) (z : Fin 3 → ZMod 3) :
      TensorProduct.dualDistrib (ZMod 3) (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) (a ⊗ₜ[ZMod 3] b)
          (bialgWitness3Delta z) =
        z 0 * (a (Pi.single 2 1) * b (Pi.single 2 1)) := by
    simp only [bialgWitness3Delta_apply, map_smul, TensorProduct.dualDistrib_apply, smul_eq_mul]
  have ddl3 (a b : Module.Dual (ZMod 3) (Fin 3 → ZMod 3)) (z : Fin 3 → ZMod 3) :
      TensorProduct.dualDistrib (ZMod 3) (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) (a ⊗ₜ[ZMod 3] b)
          (bialgWitness3DeltaLie z) =
        z 0 * (a (Pi.single 2 1) * b (Pi.single 1 1) -
          a (Pi.single 1 1) * b (Pi.single 2 1)) := by
    simp only [bialgWitness3DeltaLie_apply, map_smul, map_sub, TensorProduct.dualDistrib_apply,
      smul_eq_mul]
  refine ⟨htp, hco, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x y <;> apply eq_of_dualDistrib_tmul_eq <;> intro a b
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_add, dualDistrib_map_right, dd3,
      bialgWitness3Mul_apply, LinearMap.comp_apply, (hmul0 x).2.2.1, (hmul0 y).2.2.1, map_zero,
      zero_mul, mul_zero, add_zero]
  · simp only [LinearMap.id_apply, LinearMap.comp_apply, map_add, dualDistrib_map_right, dd3,
      bialgWitness3Mul_apply, (hmul0 x).2.2.1, (hmul0 y).2.2.1, map_zero, zero_mul, mul_zero,
      add_zero]
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub,
      map_add,
      dualDistrib_comm_right, dualDistrib_map_right, dd3, LinearMap.comp_apply, (hmul0 x).2.2.1,
      (hmul0 y).2.2.1, map_zero, zero_mul, mul_zero, add_zero, sub_self]
  · simp only [LinearMap.id_apply, map_add, dualDistrib_map_right, dd3, LinearMap.comp_apply,
      (hmul0 x).2.2.1, (hmul0 y).2.2.1, map_zero, zero_mul, mul_zero]
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_sub, map_add, dualDistrib_map_right,
      ddl3, bialgWitness3Br_apply, LinearMap.comp_apply, (hbr0 x).1, (hbr0 y).1, (hbr0 x).2.2.1,
      (hbr0 y).2.2.1, map_zero, map_smul, smul_eq_mul, zero_mul, mul_zero]
    ring
  · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      dualDistrib_map_right, ddl3, bialgWitness3Br_apply, (hbr0 x).1, (hbr0 y).1, (hbr0 x).2.2.1,
      (hbr0 y).2.2.1, map_zero, map_smul, smul_eq_mul, zero_mul, mul_zero]
    ring
  · simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_nsmul, map_add, map_sub, dualDistrib_map_right, ddl3, dd3, bialgWitness3Mul_apply,
      (hmul0 x).1, (hmul0 x).2.2.1, (hbr0 y).1, map_zero, zero_mul, mul_zero, sub_self, smul_zero,
      add_zero]
  · simp only [LinearMap.id_apply, LinearMap.comp_apply, map_add, map_nsmul, dualDistrib_map_right,
      dd3, ddl3, bialgWitness3Br_apply, (hmul0 x).1, (hmul0 x).2.2.1, (hmul0 y).1,
      (hmul0 y).2.2.1, (hbr0 x).1, (hbr0 y).1, map_zero, zero_mul, mul_zero, sub_self, smul_zero,
      add_zero]
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_nsmul, map_sub, map_add,
      dualDistrib_map_right, dd3, ddl3, bialgWitness3Br_apply, LinearMap.comp_apply, (hmul0 x).1,
      (hmul0 x).2.2.1, (hmul0 y).1, (hmul0 y).2.2.1, (hbr0 x).1, (hbr0 y).1, map_zero, zero_mul,
      mul_zero, sub_self, smul_zero, add_zero]
  · simp only [TensorProduct.map_id, LinearMap.id_apply, map_sub, map_nsmul,
      dualDistrib_map_right, ddl3, dd3, bialgWitness3Mul_apply, LinearMap.comp_apply, (hmul0 x).1,
      (hmul0 x).2.2.1, (hbr0 y).1, map_zero, zero_mul, mul_zero, smul_zero, sub_zero]


end Witnesses

end LinearMap
