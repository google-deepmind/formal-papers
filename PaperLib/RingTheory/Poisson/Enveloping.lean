/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Poisson.Module.Basic
public import PaperLib.RingTheory.Poisson.Polynomial.Darboux
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# Universal Enveloping Algebras of Poisson Algebras

Building on `PaperLib.RingTheory.Poisson.Module.Basic` and
`PaperLib.RingTheory.Poisson.Polynomial.Darboux`, this module constructs the associative
universal enveloping algebra `LinearMap.PoissonEnveloping B` of a commutative `R`-algebra `P`
equipped with an `R`-bilinear bracket `B : P →ₗ[R] P →ₗ[R] P`, proved under standard Lean axioms:

- Presentation of `B.PoissonEnveloping` as the quotient of `TensorAlgebra R (P × P)` by Umirbaev's
  five defining relations on the multiplicative generator map `B.poissonEnvelopingM : P →ₐ[R]
  B.PoissonEnveloping` and Hamiltonian generator map `B.poissonEnvelopingH : P →ₗ[R]
  B.PoissonEnveloping`.
- Universal property `B.poissonEnvelopingLift` and uniqueness `B.poissonEnveloping_algHom_ext` for
  compatible pairs `(f, g)` into any associative unital `R`-algebra, plus functoriality along
  Poisson algebra homomorphisms.
- Equivalence `B.poissonEnvelopingModuleEquiv` between left `B.PoissonEnveloping`-algebra actions
  extending the scalar `P`-action on a `P`-module `M` and Poisson module connections
  `{ conn : P →ₗ[R] Module.End R M // B.IsPoissonModule conn }`.
- Commutativity of `(0 : P →ₗ[R] P →ₗ[R] P).PoissonEnveloping` contrasted with non-commutativity
  and nontriviality of `(MvPolynomial.darbouxBracket R ι).PoissonEnveloping` over any nontrivial
  commutative ring `R` and nonempty index type `ι`.

## Main definitions

- `LinearMap.PoissonEnvelopingRel`, `LinearMap.PoissonEnveloping`: defining relations and the
  quotient `R`-algebra `RingQuot (PoissonEnvelopingRel B)`.
- `LinearMap.poissonEnvelopingM`, `LinearMap.poissonEnvelopingH`: canonical multiplicative and
  Hamiltonian generator maps into `B.PoissonEnveloping`.
- `LinearMap.IsPoissonEnvelopingPair`, `LinearMap.poissonEnvelopingLift`,
  `LinearMap.IsPoissonAlgHom.poissonEnvelopingMap`: compatible enveloping pairs, universal lift,
  and functorial map on Poisson algebra homomorphisms.
- `LinearMap.poissonEnvelopingModuleEquiv`: equivalence between `B.PoissonEnveloping`-module
  actions extending scalar multiplication and Poisson module connections.

## Main results

- `LinearMap.poissonEnvelopingH_bracket`, `LinearMap.poissonEnvelopingM_bracket`,
  `LinearMap.poissonEnvelopingH_mul`, `LinearMap.poissonEnvelopingH_one`,
  `LinearMap.poissonEnvelopingH_algebraMap`, `LinearMap.poissonEnveloping_induction`.
- `LinearMap.isPoissonEnvelopingPair_canonical`, `LinearMap.poissonEnveloping_algHom_ext`,
  `LinearMap.existsUnique_poissonEnveloping_algHom`,
  `PaperLib.LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_id`,
  `PaperLib.LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_comp`.
- `LinearMap.poissonEnveloping_mul_comm_zero`,
  `LinearMap.nontrivial_poissonEnveloping_darbouxBracket`,
  `LinearMap.exists_mul_ne_mul_poissonEnveloping_darbouxBracket`.

## References

- S. Q. Oh, *Poisson enveloping algebras*, Comm. Algebra **27** (1999), no. 5, 2181–2186,
  `doi:10.1080/00927879908826556`.
- U. Umirbaev, *Universal enveloping algebras and universal derivations of Poisson algebras*,
  J. Algebra **354** (2012), 77–94.
- C. Laurent-Gengoux, A. Pichereau, and P. Vanhaecke, *Poisson Structures*, Grundlehren Math.
  Wiss. **347**, Springer, 2013, `doi:10.1007/978-3-642-31090-4`.
* Ying Chen, Chuangchuang Kang, Jiafeng Lü, *Universal enveloping algebras of weighted
  differential Poisson algebras*, arXiv:2411.03046 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LinearMap

section EnvelopingPresentation

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Defining relations on `TensorAlgebra R (P × P)` for the universal enveloping algebra of
`(P, B)`, encoding the multiplicative homomorphism law on `M`, unitality `M 1 = 1`, the Lie
bracket law on `H`, the commutator action of `H` on `M`, and the Leibniz derivation law on `H`. -/
inductive PoissonEnvelopingRel (B : P →ₗ[R] P →ₗ[R] P) :
    TensorAlgebra R (P × P) → TensorAlgebra R (P × P) → Prop
  | mul_m (a b : P) :
      PoissonEnvelopingRel B (TensorAlgebra.ι R (a * b, (0 : P)))
        (TensorAlgebra.ι R (a, (0 : P)) * TensorAlgebra.ι R (b, (0 : P)))
  | one_m :
      PoissonEnvelopingRel B (TensorAlgebra.ι R ((1 : P), (0 : P))) 1
  | bracket_h (a b : P) :
      PoissonEnvelopingRel B (TensorAlgebra.ι R ((0 : P), B a b))
        (TensorAlgebra.ι R ((0 : P), a) * TensorAlgebra.ι R ((0 : P), b) -
          TensorAlgebra.ι R ((0 : P), b) * TensorAlgebra.ι R ((0 : P), a))
  | bracket_m (a b : P) :
      PoissonEnvelopingRel B (TensorAlgebra.ι R (B a b, (0 : P)))
        (TensorAlgebra.ι R ((0 : P), a) * TensorAlgebra.ι R (b, (0 : P)) -
          TensorAlgebra.ι R (b, (0 : P)) * TensorAlgebra.ι R ((0 : P), a))
  | mul_h (a b : P) :
      PoissonEnvelopingRel B (TensorAlgebra.ι R ((0 : P), a * b))
        (TensorAlgebra.ι R (a, (0 : P)) * TensorAlgebra.ι R ((0 : P), b) +
          TensorAlgebra.ι R (b, (0 : P)) * TensorAlgebra.ι R ((0 : P), a))

/-- The associative universal enveloping `R`-algebra of `(P, B)`, constructed as the quotient of
`TensorAlgebra R (P × P)` by `PoissonEnvelopingRel B`. -/
abbrev PoissonEnveloping (B : P →ₗ[R] P →ₗ[R] P) : Type _ :=
  RingQuot (PoissonEnvelopingRel B)

private def freeMGen : P →ₗ[R] TensorAlgebra R (P × P) :=
  (TensorAlgebra.ι R (M := P × P)).comp (LinearMap.inl R P P)

private def freeHGen : P →ₗ[R] TensorAlgebra R (P × P) :=
  (TensorAlgebra.ι R (M := P × P)).comp (LinearMap.inr R P P)

/-- The canonical `R`-algebra homomorphism `M : P →ₐ[R] B.PoissonEnveloping` sending `a ↦ M_a`. -/
def poissonEnvelopingM (B : P →ₗ[R] P →ₗ[R] P) : P →ₐ[R] B.PoissonEnveloping :=
  AlgHom.ofLinearMap
    ((RingQuot.mkAlgHom R (PoissonEnvelopingRel B)).toLinearMap.comp freeMGen)
    (by
      change RingQuot.mkAlgHom R (PoissonEnvelopingRel B) (TensorAlgebra.ι R ((1 : P), (0 : P))) = 1
      rw [RingQuot.mkAlgHom_rel R PoissonEnvelopingRel.one_m, map_one])
    (fun a b ↦ by
      change RingQuot.mkAlgHom R (PoissonEnvelopingRel B)
          (TensorAlgebra.ι R (a * b, (0 : P))) =
        RingQuot.mkAlgHom R (PoissonEnvelopingRel B) (TensorAlgebra.ι R (a, (0 : P))) *
          RingQuot.mkAlgHom R (PoissonEnvelopingRel B) (TensorAlgebra.ι R (b, (0 : P)))
      rw [← map_mul]
      exact RingQuot.mkAlgHom_rel R (PoissonEnvelopingRel.mul_m (B := B) a b))

/-- The canonical `R`-linear map `H : P →ₗ[R] B.PoissonEnveloping` sending `a ↦ H_a`. -/
def poissonEnvelopingH (B : P →ₗ[R] P →ₗ[R] P) : P →ₗ[R] B.PoissonEnveloping :=
  (RingQuot.mkAlgHom R (PoissonEnvelopingRel B)).toLinearMap.comp freeHGen

private theorem poissonEnvelopingM_eq_mk (B : P →ₗ[R] P →ₗ[R] P) (a : P) :
    B.poissonEnvelopingM a =
      RingQuot.mkAlgHom R (PoissonEnvelopingRel B) (TensorAlgebra.ι R (a, (0 : P))) := rfl

private theorem poissonEnvelopingH_eq_mk (B : P →ₗ[R] P →ₗ[R] P) (a : P) :
    B.poissonEnvelopingH a =
      RingQuot.mkAlgHom R (PoissonEnvelopingRel B) (TensorAlgebra.ι R ((0 : P), a)) := rfl

/-- Lie-homomorphism relation `H (B a b) = H a * H b - H b * H a` in `B.PoissonEnveloping`. -/
@[simp, grind =]
theorem poissonEnvelopingH_bracket (B : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    B.poissonEnvelopingH (B a b) =
      B.poissonEnvelopingH a * B.poissonEnvelopingH b -
        B.poissonEnvelopingH b * B.poissonEnvelopingH a := by
  have h := RingQuot.mkAlgHom_rel R (PoissonEnvelopingRel.bracket_h (B := B) a b)
  simpa only [poissonEnvelopingH_eq_mk, map_sub, map_mul] using h

/-- Commutator-action relation `M (B a b) = H a * M b - M b * H a` in `B.PoissonEnveloping`. -/
@[simp, grind =]
theorem poissonEnvelopingM_bracket (B : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    B.poissonEnvelopingM (B a b) =
      B.poissonEnvelopingH a * B.poissonEnvelopingM b -
        B.poissonEnvelopingM b * B.poissonEnvelopingH a := by
  have h := RingQuot.mkAlgHom_rel R (PoissonEnvelopingRel.bracket_m (B := B) a b)
  simpa only [poissonEnvelopingM_eq_mk, poissonEnvelopingH_eq_mk, map_sub, map_mul] using h

/-- Derivation relation `H (a * b) = M a * H b + M b * H a` in `B.PoissonEnveloping`. -/
@[simp, grind =]
theorem poissonEnvelopingH_mul (B : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    B.poissonEnvelopingH (a * b) =
      B.poissonEnvelopingM a * B.poissonEnvelopingH b +
        B.poissonEnvelopingM b * B.poissonEnvelopingH a := by
  have h := RingQuot.mkAlgHom_rel R (PoissonEnvelopingRel.mul_h (B := B) a b)
  simpa only [poissonEnvelopingM_eq_mk, poissonEnvelopingH_eq_mk, map_add, map_mul] using h

/-- In `B.PoissonEnveloping`, the Hamiltonian generator vanishes on `1`. -/
@[simp, grind =]
theorem poissonEnvelopingH_one (B : P →ₗ[R] P →ₗ[R] P) :
    B.poissonEnvelopingH 1 = 0 := by
  have h1 := B.poissonEnvelopingH_mul 1 1
  simp only [mul_one, map_one, one_mul] at h1
  calc B.poissonEnvelopingH 1
      = (B.poissonEnvelopingH 1 + B.poissonEnvelopingH 1) - B.poissonEnvelopingH 1 := by abel
    _ = B.poissonEnvelopingH 1 - B.poissonEnvelopingH 1 := by rw [← h1]
    _ = 0 := sub_self _

/-- In `B.PoissonEnveloping`, the Hamiltonian generator vanishes on scalars from `R`. -/
@[simp, grind =]
theorem poissonEnvelopingH_algebraMap (B : P →ₗ[R] P →ₗ[R] P) (r : R) :
    B.poissonEnvelopingH (algebraMap R P r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, B.poissonEnvelopingH_one, smul_zero]

/-- Structural induction principle for `B.PoissonEnveloping`, reducing properties of arbitrary
elements to scalars, `M`-generators, `H`-generators, products, and sums. -/
theorem poissonEnveloping_induction (B : P →ₗ[R] P →ₗ[R] P) {C : B.PoissonEnveloping → Prop}
    (hAlg : ∀ r : R, C (algebraMap R B.PoissonEnveloping r))
    (hM : ∀ a : P, C (B.poissonEnvelopingM a))
    (hH : ∀ a : P, C (B.poissonEnvelopingH a))
    (hMul : ∀ u v, C u → C v → C (u * v))
    (hAdd : ∀ u v, C u → C v → C (u + v))
    (u : B.PoissonEnveloping) : C u := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (PoissonEnvelopingRel B) u
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
    simpa only [AlgHom.commutes] using hAlg r
  | ι v =>
    have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
    rw [hv, map_add, map_add, ← poissonEnvelopingM_eq_mk, ← poissonEnvelopingH_eq_mk]
    exact hAdd (B.poissonEnvelopingM v.1) (B.poissonEnvelopingH v.2) (hM v.1) (hH v.2)
  | mul x y ihx ihy =>
    rw [map_mul]
    exact hMul _ _ ihx ihy
  | add x y ihx ihy =>
    rw [map_add]
    exact hAdd _ _ ihx ihy

end EnvelopingPresentation

section UniversalProperty

variable {R P Q A C : Type*} [CommRing R] [CommRing P] [Algebra R P]
  [CommRing Q] [Algebra R Q] [Ring A] [Algebra R A] [Ring C] [Algebra R C]

/-- Compatibility predicate for an `R`-algebra homomorphism `f : P →ₐ[R] A` and an `R`-linear map
`g : P →ₗ[R] A` into an associative `R`-algebra `A` with respect to an `R`-bilinear bracket `B`. -/
def IsPoissonEnvelopingPair (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A) : Prop :=
  (∀ a b : P, g (B a b) = g a * g b - g b * g a) ∧
    (∀ a b : P, f (B a b) = g a * f b - f b * g a) ∧
    (∀ a b : P, g (a * b) = f a * g b + f b * g a)

/-- Definitional unfolding of `IsPoissonEnvelopingPair`. -/
theorem isPoissonEnvelopingPair_def (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A) :
    B.IsPoissonEnvelopingPair f g =
      ((∀ a b : P, g (B a b) = g a * g b - g b * g a) ∧
        (∀ a b : P, f (B a b) = g a * f b - f b * g a) ∧
        (∀ a b : P, g (a * b) = f a * g b + f b * g a)) := by rfl

/-- Characterization of `IsPoissonEnvelopingPair`. -/
@[simp, grind =]
theorem isPoissonEnvelopingPair_iff (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A) :
    B.IsPoissonEnvelopingPair f g ↔
      (∀ a b : P, g (B a b) = g a * g b - g b * g a) ∧
        (∀ a b : P, f (B a b) = g a * f b - f b * g a) ∧
        (∀ a b : P, g (a * b) = f a * g b + f b * g a) := by rfl

private theorem IsPoissonEnvelopingPair.bracket_h {B : P →ₗ[R] P →ₗ[R] P} {f : P →ₐ[R] A}
    {g : P →ₗ[R] A} (hfg : B.IsPoissonEnvelopingPair f g) (a b : P) :
    g (B a b) = g a * g b - g b * g a :=
  hfg.1 a b

private theorem IsPoissonEnvelopingPair.bracket_m {B : P →ₗ[R] P →ₗ[R] P} {f : P →ₐ[R] A}
    {g : P →ₗ[R] A} (hfg : B.IsPoissonEnvelopingPair f g) (a b : P) :
    f (B a b) = g a * f b - f b * g a :=
  hfg.2.1 a b

private theorem IsPoissonEnvelopingPair.mul_h {B : P →ₗ[R] P →ₗ[R] P} {f : P →ₐ[R] A}
    {g : P →ₗ[R] A} (hfg : B.IsPoissonEnvelopingPair f g) (a b : P) :
    g (a * b) = f a * g b + f b * g a :=
  hfg.2.2 a b

/-- The canonical structure maps `(poissonEnvelopingM B, poissonEnvelopingH B)` form a compatible
enveloping pair. -/
theorem isPoissonEnvelopingPair_canonical (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsPoissonEnvelopingPair B.poissonEnvelopingM B.poissonEnvelopingH :=
  ⟨B.poissonEnvelopingH_bracket, B.poissonEnvelopingM_bracket, B.poissonEnvelopingH_mul⟩

/-- Composition with an `R`-algebra homomorphism `ψ : A →ₐ[R] C` preserves
`IsPoissonEnvelopingPair`. -/
theorem IsPoissonEnvelopingPair.comp_algHom {B : P →ₗ[R] P →ₗ[R] P}
    {f : P →ₐ[R] A} {g : P →ₗ[R] A} (hfg : B.IsPoissonEnvelopingPair f g) (ψ : A →ₐ[R] C) :
    B.IsPoissonEnvelopingPair (ψ.comp f) (ψ.toLinearMap.comp g) := by
  rcases hfg with ⟨hbrH, hbrM, hmulH⟩
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp [hbrH a b]
  · simp [hbrM a b]
  · simp [hmulH a b]

/-- Universal lift of a compatible pair `(f, g)` to an `R`-algebra homomorphism
`B.PoissonEnveloping →ₐ[R] A`. -/
def poissonEnvelopingLift (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A)
    (hfg : B.IsPoissonEnvelopingPair f g) : B.PoissonEnveloping →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨TensorAlgebra.lift R (f.toLinearMap.coprod g), by
      intro x y hrel
      rcases hrel with ⟨a, b⟩ | _ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · simp
      · simp
      · simp [hfg.bracket_h a b]
      · simp [hfg.bracket_m a b]
      · simp [hfg.mul_h a b]⟩

/-- Evaluation of `poissonEnvelopingLift` on an `M`-generator `B.poissonEnvelopingM a`. -/
@[simp, grind =]
theorem poissonEnvelopingLift_m (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A)
    (hfg : B.IsPoissonEnvelopingPair f g) (a : P) :
    B.poissonEnvelopingLift f g hfg (B.poissonEnvelopingM a) = f a := by
  rw [poissonEnvelopingM_eq_mk]
  change RingQuot.liftAlgHom R _
    (RingQuot.mkAlgHom R (PoissonEnvelopingRel B) (TensorAlgebra.ι R (a, (0 : P)))) = f a
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Evaluation of `poissonEnvelopingLift` on an `H`-generator `B.poissonEnvelopingH a`. -/
@[simp, grind =]
theorem poissonEnvelopingLift_h (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A)
    (hfg : B.IsPoissonEnvelopingPair f g) (a : P) :
    B.poissonEnvelopingLift f g hfg (B.poissonEnvelopingH a) = g a := by
  rw [poissonEnvelopingH_eq_mk]
  change RingQuot.liftAlgHom R _
    (RingQuot.mkAlgHom R (PoissonEnvelopingRel B) (TensorAlgebra.ι R ((0 : P), a))) = g a
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Composition of `poissonEnvelopingLift` with `B.poissonEnvelopingM` recovers `f`. -/
@[simp, grind =]
theorem poissonEnvelopingLift_comp_m (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A)
    (hfg : B.IsPoissonEnvelopingPair f g) :
    (B.poissonEnvelopingLift f g hfg).comp B.poissonEnvelopingM = f := by
  ext a
  exact B.poissonEnvelopingLift_m f g hfg a

/-- Composition of `poissonEnvelopingLift` with `B.poissonEnvelopingH` recovers `g`. -/
@[simp, grind =]
theorem poissonEnvelopingLift_comp_h (B : P →ₗ[R] P →ₗ[R] P) (f : P →ₐ[R] A) (g : P →ₗ[R] A)
    (hfg : B.IsPoissonEnvelopingPair f g) :
    (B.poissonEnvelopingLift f g hfg).toLinearMap.comp B.poissonEnvelopingH = g := by
  ext a
  exact B.poissonEnvelopingLift_h f g hfg a

/-- Two `R`-algebra homomorphisms out of `B.PoissonEnveloping` are equal if they agree on both
`M`-generators and `H`-generators. -/
theorem poissonEnveloping_algHom_ext {B : P →ₗ[R] P →ₗ[R] P}
    {φ₁ φ₂ : B.PoissonEnveloping →ₐ[R] A}
    (hm : ∀ a : P, φ₁ (B.poissonEnvelopingM a) = φ₂ (B.poissonEnvelopingM a))
    (hh : ∀ a : P, φ₁ (B.poissonEnvelopingH a) = φ₂ (B.poissonEnvelopingH a)) :
    φ₁ = φ₂ :=
  AlgHom.ext fun u ↦
    B.poissonEnveloping_induction (C := fun w ↦ φ₁ w = φ₂ w)
      (fun r ↦ by rw [AlgHom.commutes, AlgHom.commutes])
      hm hh
      (fun x y hx hy ↦ by rw [map_mul, map_mul, hx, hy])
      (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]) u

/-- Universal existence and uniqueness of `R`-algebra homomorphisms out of
`B.PoissonEnveloping`. -/
theorem existsUnique_poissonEnveloping_algHom (B : P →ₗ[R] P →ₗ[R] P)
    (f : P →ₐ[R] A) (g : P →ₗ[R] A) (hfg : B.IsPoissonEnvelopingPair f g) :
    ∃! φ : B.PoissonEnveloping →ₐ[R] A,
      φ.comp B.poissonEnvelopingM = f ∧ φ.toLinearMap.comp B.poissonEnvelopingH = g := by
  refine ⟨B.poissonEnvelopingLift f g hfg,
    ⟨B.poissonEnvelopingLift_comp_m f g hfg, B.poissonEnvelopingLift_comp_h f g hfg⟩, ?_⟩
  rintro φ ⟨hφm, hφh⟩
  refine poissonEnveloping_algHom_ext (fun a ↦ ?_) (fun a ↦ ?_)
  · simpa using AlgHom.congr_fun hφm a
  · simpa using LinearMap.congr_fun hφh a

/-- Functorial `R`-algebra homomorphism `B₁.PoissonEnveloping →ₐ[R] B₂.PoissonEnveloping` induced
by a Poisson algebra homomorphism `ψ : P →ₐ[R] Q`. -/
def IsPoissonAlgHom.poissonEnvelopingMap {B₁ : P →ₗ[R] P →ₗ[R] P} {B₂ : Q →ₗ[R] Q →ₗ[R] Q}
    {ψ : P →ₐ[R] Q} (hψ : IsPoissonAlgHom B₁ B₂ ψ) :
    B₁.PoissonEnveloping →ₐ[R] B₂.PoissonEnveloping :=
  B₁.poissonEnvelopingLift (B₂.poissonEnvelopingM.comp ψ)
    (B₂.poissonEnvelopingH.comp ψ.toLinearMap)
    ⟨fun a b ↦ by
      have hab := (isPoissonAlgHom_iff B₁ B₂ ψ).mp hψ a b
      simp [hab],
     fun a b ↦ by
      have hab := (isPoissonAlgHom_iff B₁ B₂ ψ).mp hψ a b
      simp [hab],
     fun a b ↦ by simp⟩

/-- Action of `hψ.poissonEnvelopingMap` on an `M`-generator `B₁.poissonEnvelopingM a`. -/
@[simp, grind =]
theorem IsPoissonAlgHom.poissonEnvelopingMap_m {B₁ : P →ₗ[R] P →ₗ[R] P} {B₂ : Q →ₗ[R] Q →ₗ[R] Q}
    {ψ : P →ₐ[R] Q} (hψ : IsPoissonAlgHom B₁ B₂ ψ) (a : P) :
    hψ.poissonEnvelopingMap (B₁.poissonEnvelopingM a) = B₂.poissonEnvelopingM (ψ a) :=
  B₁.poissonEnvelopingLift_m _ _ _ a

/-- Action of `hψ.poissonEnvelopingMap` on an `H`-generator `B₁.poissonEnvelopingH a`. -/
@[simp, grind =]
theorem IsPoissonAlgHom.poissonEnvelopingMap_h {B₁ : P →ₗ[R] P →ₗ[R] P} {B₂ : Q →ₗ[R] Q →ₗ[R] Q}
    {ψ : P →ₐ[R] Q} (hψ : IsPoissonAlgHom B₁ B₂ ψ) (a : P) :
    hψ.poissonEnvelopingMap (B₁.poissonEnvelopingH a) = B₂.poissonEnvelopingH (ψ a) :=
  B₁.poissonEnvelopingLift_h _ _ _ a

end UniversalProperty

end LinearMap

section EnvelopingFunctoriality

open LinearMap

namespace PaperLib.LinearMap

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Functoriality on the identity morphism: `(isPoissonAlgHom_id B).poissonEnvelopingMap` is the
identity `R`-algebra homomorphism on `B.PoissonEnveloping`. -/
theorem IsPoissonAlgHom.poissonEnvelopingMap_id (B : P →ₗ[R] P →ₗ[R] P) :
    (isPoissonAlgHom_id B).poissonEnvelopingMap = AlgHom.id R B.PoissonEnveloping :=
  poissonEnveloping_algHom_ext
    (fun a ↦ by simp)
    (fun a ↦ by simp)

/-- Functoriality on composition of Poisson algebra homomorphisms. -/
theorem IsPoissonAlgHom.poissonEnvelopingMap_comp {Q S : Type*} [CommRing Q] [Algebra R Q]
    [CommRing S] [Algebra R S] {B₁ : P →ₗ[R] P →ₗ[R] P} {B₂ : Q →ₗ[R] Q →ₗ[R] Q}
    {B₃ : S →ₗ[R] S →ₗ[R] S} {ψ : Q →ₐ[R] S} {φ : P →ₐ[R] Q}
    (hψ : IsPoissonAlgHom B₂ B₃ ψ) (hφ : IsPoissonAlgHom B₁ B₂ φ) :
    (hψ.comp hφ).poissonEnvelopingMap =
      hψ.poissonEnvelopingMap.comp hφ.poissonEnvelopingMap :=
  poissonEnveloping_algHom_ext
    (fun a ↦ by simp)
    (fun a ↦ by simp)

end PaperLib.LinearMap

end EnvelopingFunctoriality

namespace LinearMap

section ModuleCorrespondence

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

private theorem isPoissonEnvelopingPair_of_isPoissonModule {B : P →ₗ[R] P →ₗ[R] P} {M : Type*}
    [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) :
    B.IsPoissonEnvelopingPair (Algebra.lsmul R R M) conn := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ LinearMap.ext fun m ↦ ?_,
    fun a b ↦ LinearMap.ext fun m ↦ ?_⟩
  · rw [← Ring.lie_def]
    exact (hconn.commutator a b).symm
  · simp only [Algebra.lsmul_coe, LinearMap.sub_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply, hconn.leibniz_smul a b m, add_sub_cancel_right]
  · simp only [Algebra.lsmul_coe, LinearMap.add_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply, hconn.map_mul_apply a b m]

private theorem isPoissonModule_of_poissonEnvelopingRep {B : P →ₗ[R] P →ₗ[R] P} {M : Type*}
    [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    (ρ : B.PoissonEnveloping →ₐ[R] Module.End R M)
    (hρ : ∀ a : P, ρ (B.poissonEnvelopingM a) = Algebra.lsmul R R M a) :
    B.IsPoissonModule (ρ.toLinearMap.comp B.poissonEnvelopingH) := by
  rw [isPoissonModule_iff]
  refine ⟨fun a b m ↦ ?_, fun a b m ↦ ?_, fun a b m ↦ ?_⟩
  · rw [Ring.lie_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      B.poissonEnvelopingH_bracket, map_sub, map_mul, map_mul]
  · have hrel := congr_arg (fun u ↦ ρ u m) (B.poissonEnvelopingM_bracket a b)
    simp only [map_sub, map_mul, hρ, Algebra.lsmul_coe, LinearMap.sub_apply,
      Module.End.mul_eq_comp, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hrel ⊢
    calc ρ (B.poissonEnvelopingH a) (b • m)
        = (ρ (B.poissonEnvelopingH a) (b • m) - b • ρ (B.poissonEnvelopingH a) m) +
            b • ρ (B.poissonEnvelopingH a) m := by abel
      _ = B a b • m + b • ρ (B.poissonEnvelopingH a) m := by rw [← hrel]
  · have hrel := congr_arg (fun u ↦ ρ u m) (B.poissonEnvelopingH_mul a b)
    simpa only [map_add, map_mul, hρ, Algebra.lsmul_coe, LinearMap.add_apply,
      Module.End.mul_eq_comp, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using hrel

/-- Equivalence between `B.PoissonEnveloping`-representations on a `P`-module `M` extending the
scalar `P`-action on `M`-generators and Poisson module connections `B.IsPoissonModule conn`. -/
def poissonEnvelopingModuleEquiv (B : P →ₗ[R] P →ₗ[R] P) (M : Type*)
    [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M] :
    { ρ : B.PoissonEnveloping →ₐ[R] Module.End R M //
        ∀ a : P, ρ (B.poissonEnvelopingM a) = Algebra.lsmul R R M a } ≃
      { conn : P →ₗ[R] Module.End R M // B.IsPoissonModule conn } where
  toFun ρ :=
    ⟨ρ.val.toLinearMap.comp B.poissonEnvelopingH,
      isPoissonModule_of_poissonEnvelopingRep ρ.val ρ.property⟩
  invFun conn :=
    ⟨B.poissonEnvelopingLift (Algebra.lsmul R R M) conn.val
        (isPoissonEnvelopingPair_of_isPoissonModule conn.property),
      fun a ↦ B.poissonEnvelopingLift_m _ _ _ a⟩
  left_inv ρ :=
    Subtype.ext <| poissonEnveloping_algHom_ext
      (fun a ↦ by simp [ρ.property a])
      (fun a ↦ by simp)
  right_inv conn := by
    ext a m
    simp

/-- Evaluation of `B.poissonEnvelopingModuleEquiv M ρ` gives `ρ.1 (B.poissonEnvelopingH a) m`. -/
@[simp, grind =]
theorem poissonEnvelopingModuleEquiv_apply (B : P →ₗ[R] P →ₗ[R] P) {M : Type*}
    [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    (ρ : { ρ : B.PoissonEnveloping →ₐ[R] Module.End R M //
      ∀ a : P, ρ (B.poissonEnvelopingM a) = Algebra.lsmul R R M a })
    (a : P) (m : M) :
    (B.poissonEnvelopingModuleEquiv M ρ).val a m = ρ.val (B.poissonEnvelopingH a) m := by rfl

/-- Evaluation of `(B.poissonEnvelopingModuleEquiv M).symm conn` on an `H`-generator recovers
`conn.1 a`. -/
@[simp, grind =]
theorem poissonEnvelopingModuleEquiv_symm_apply_h (B : P →ₗ[R] P →ₗ[R] P) {M : Type*}
    [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    (conn : { conn : P →ₗ[R] Module.End R M // B.IsPoissonModule conn }) (a : P) :
    ((B.poissonEnvelopingModuleEquiv M).symm conn).val (B.poissonEnvelopingH a) = conn.val a :=
  B.poissonEnvelopingLift_h _ _ (isPoissonEnvelopingPair_of_isPoissonModule conn.property) a

/-- Evaluation of `(B.poissonEnvelopingModuleEquiv M).symm conn` on an `M`-generator recovers
left scalar multiplication `Algebra.lsmul R R M a`. -/
@[simp, grind =]
theorem poissonEnvelopingModuleEquiv_symm_apply_m (B : P →ₗ[R] P →ₗ[R] P) {M : Type*}
    [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    (conn : { conn : P →ₗ[R] Module.End R M // B.IsPoissonModule conn }) (a : P) :
    ((B.poissonEnvelopingModuleEquiv M).symm conn).val (B.poissonEnvelopingM a) =
      Algebra.lsmul R R M a :=
  B.poissonEnvelopingLift_m _ _ (isPoissonEnvelopingPair_of_isPoissonModule conn.property) a

end ModuleCorrespondence

section CommutativityBenchmarks

private theorem poissonEnvelopingM_mul_comm_zero {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] (a : P) (w : (0 : P →ₗ[R] P →ₗ[R] P).PoissonEnveloping) :
    (0 : P →ₗ[R] P →ₗ[R] P).poissonEnvelopingM a * w =
      w * (0 : P →ₗ[R] P →ₗ[R] P).poissonEnvelopingM a := by
  let B0 : P →ₗ[R] P →ₗ[R] P := 0
  refine B0.poissonEnveloping_induction
    (C := fun w ↦ B0.poissonEnvelopingM a * w = w * B0.poissonEnvelopingM a)
    (fun r ↦ (Algebra.commutes r (B0.poissonEnvelopingM a)).symm)
    (fun b ↦ by rw [← map_mul, mul_comm, map_mul])
    (fun b ↦ by
      have hb := B0.poissonEnvelopingM_bracket b a
      change B0.poissonEnvelopingM 0 =
        B0.poissonEnvelopingH b * B0.poissonEnvelopingM a -
          B0.poissonEnvelopingM a * B0.poissonEnvelopingH b at hb
      rw [map_zero] at hb
      exact (sub_eq_zero.mp hb.symm).symm)
    (fun x y hx hy ↦ by rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc])
    (fun x y hx hy ↦ by rw [mul_add, add_mul, hx, hy]) w

private theorem poissonEnvelopingH_mul_comm_zero {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] (a : P) (w : (0 : P →ₗ[R] P →ₗ[R] P).PoissonEnveloping) :
    (0 : P →ₗ[R] P →ₗ[R] P).poissonEnvelopingH a * w =
      w * (0 : P →ₗ[R] P →ₗ[R] P).poissonEnvelopingH a := by
  let B0 : P →ₗ[R] P →ₗ[R] P := 0
  refine B0.poissonEnveloping_induction
    (C := fun w ↦ B0.poissonEnvelopingH a * w = w * B0.poissonEnvelopingH a)
    (fun r ↦ (Algebra.commutes r (B0.poissonEnvelopingH a)).symm)
    (fun b ↦ (poissonEnvelopingM_mul_comm_zero b (B0.poissonEnvelopingH a)).symm)
    (fun b ↦ by
      have hb := B0.poissonEnvelopingH_bracket a b
      change B0.poissonEnvelopingH 0 =
        B0.poissonEnvelopingH a * B0.poissonEnvelopingH b -
          B0.poissonEnvelopingH b * B0.poissonEnvelopingH a at hb
      rw [map_zero] at hb
      exact sub_eq_zero.mp hb.symm)
    (fun x y hx hy ↦ by rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc])
    (fun x y hx hy ↦ by rw [mul_add, add_mul, hx, hy]) w

/-- When the bracket is identically zero, the Poisson universal enveloping algebra is
commutative. -/
theorem poissonEnveloping_mul_comm_zero {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (u v : (0 : P →ₗ[R] P →ₗ[R] P).PoissonEnveloping) :
    u * v = v * u :=
  (0 : P →ₗ[R] P →ₗ[R] P).poissonEnveloping_induction (C := fun w ↦ w * v = v * w)
    (fun r ↦ Algebra.commutes r v)
    (fun a ↦ poissonEnvelopingM_mul_comm_zero a v)
    (fun a ↦ poissonEnvelopingH_mul_comm_zero a v)
    (fun x y hx hy ↦ by rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc])
    (fun x y hx hy ↦ by rw [add_mul, mul_add, hx, hy]) u

/-- Over any nontrivial commutative ring `R`, the Poisson universal enveloping algebra of the
Darboux polynomial algebra `MvPolynomial (ι ⊕ ι) R` is nontrivial. -/
theorem nontrivial_poissonEnveloping_darbouxBracket (R ι : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (MvPolynomial.darbouxBracket R ι).PoissonEnveloping := by
  let P := MvPolynomial (ι ⊕ ι) R
  let B := MvPolynomial.darbouxBracket R ι
  have hB := MvPolynomial.isPoissonBracket_darbouxBracket R ι
  let ρ := (B.poissonEnvelopingModuleEquiv P).symm ⟨B, hB.isPoissonModule_self⟩
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have hact := congr_arg (fun u ↦ ρ.val u (1 : P)) h10
  simp only [map_one, map_zero, Module.End.one_eq_id, LinearMap.id_apply,
    LinearMap.zero_apply] at hact
  exact one_ne_zero hact

/-- Over any nontrivial commutative ring `R` and nonempty index type `ι`, the Poisson universal
enveloping algebra `(MvPolynomial.darbouxBracket R ι).PoissonEnveloping` is non-commutative:
specifically, `H_{q_i}` and `M_{p_i}` fail to commute because `[H_{q_i}, M_{p_i}] = 1 ≠ 0`. -/
theorem exists_mul_ne_mul_poissonEnveloping_darbouxBracket (R ι : Type*) [CommRing R]
    [Nontrivial R] [Nonempty ι] :
    ∃ u v : (MvPolynomial.darbouxBracket R ι).PoissonEnveloping, u * v ≠ v * u := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let B := MvPolynomial.darbouxBracket R ι
  have : Nontrivial B.PoissonEnveloping := nontrivial_poissonEnveloping_darbouxBracket R ι
  refine ⟨B.poissonEnvelopingH (MvPolynomial.X (Sum.inl i)),
    B.poissonEnvelopingM (MvPolynomial.X (Sum.inr i)), fun hcomm ↦ ?_⟩
  have hbr := B.poissonEnvelopingM_bracket (MvPolynomial.X (Sum.inl i))
    (MvPolynomial.X (Sum.inr i))
  rw [MvPolynomial.darbouxBracket_X_inl_X_inr_self, map_one, hcomm, sub_self] at hbr
  exact one_ne_zero hbr

end CommutativityBenchmarks

end LinearMap
