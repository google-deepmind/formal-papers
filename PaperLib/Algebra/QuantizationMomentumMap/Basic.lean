module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.Algebra.Lie.Derivation.Basic

import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Quantum Momentum Maps, Enveloping Lifts, and Invariant Centers

Given a Lie algebra `L` over a commutative ring `R`, a unital associative `R`-algebra `A`, and a
Lie algebra homomorphism `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` acting on `A` by
`R`-derivations, a **quantum momentum map** for `ρ` is a Lie algebra homomorphism `Φ : L →ₗ⁅R⁆ A`
(where `A` carries the commutator Lie bracket `⁅a, b⁆ = a * b - b * a`) whose adjoint commutators
reproduce the derivations `ρ x`:
`∀ (x : L) (a : A), Φ x * a - a * Φ x = (ρ x : Module.End R A) a`,
equivalently `(TauCeti.innerDerivation R).comp Φ = ρ`.

This module develops the foundational algebra of quantum momentum maps, the `L`-invariant
subalgebra `A^L` annihilated by `ρ`, functoriality under Lie pullbacks, surjective algebra
homomorphisms, algebra equivalences, and direct products, the commutative-target vanishing
obstruction together with nontrivial positive and negative separation witnesses over any
`[Nontrivial R]`, and the universal enveloping lift correspondence `U(L) →ₐ[R] A` inducing the
quantum Harish-Chandra center homomorphism `Z(U(L)) →ₐ[R] Z(A^L)`.

## Main declarations

- `LieHom.IsQuantumMomentumMap`: predicate stating that `Φ : L →ₗ⁅R⁆ A` implements the derivation
  action `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` by inner derivations.
- `LieHom.derivationInvariants`: the `R`-subalgebra `A^L` of elements annihilated by `ρ x` for all
  `x : L`.
- `LieHom.derivationProd`: componentwise derivation action of `L` on `A × B`.
- `LieHom.IsQuantumMomentumMap.eq_zero_of_commRing`,
  `LieHom.exists_isQuantumMomentumMap_commRing_iff`: vanishing obstruction for quantum momentum
  maps into commutative `R`-algebras.
- `LieHom.polynomialDerivativeAction`, `LieHom.matrixDiagZeroLieHom`: canonical `R`-derivation
  action `r ↦ r (d/dX)` on `Polynomial R` admitting no quantum momentum map, and canonical top-left
  diagonal Lie homomorphism `R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R` realizing a nonzero inner derivation
  action over any `[Nontrivial R]`.
- `AlgHom.IsEnvelopingMomentumMap`: predicate stating that
  `F : UniversalEnvelopingAlgebra R L →ₐ[R] A` restricts along `UniversalEnvelopingAlgebra.ι R` to
  a quantum momentum map for `ρ`.
- `AlgHom.IsEnvelopingMomentumMap.harishChandraCenterHom`: canonical `R`-algebra homomorphism
  `Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R]
    Subalgebra.center R ρ.derivationInvariants`.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieHom

section Basic

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- A Lie algebra homomorphism `Φ : L →ₗ⁅R⁆ A` into an associative `R`-algebra (equipped with its
commutator Lie bracket) is a **quantum momentum map** for a derivation action
`ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` if the commutator with `Φ x` equals `ρ x` for every
`x : L`. -/
def IsQuantumMomentumMap (Φ : L →ₗ⁅R⁆ A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) : Prop :=
  ∀ (x : L) (a : A), Φ x * a - a * Φ x = (ρ x : Module.End R A) a

/-- Definitional equality unfolding `LieHom.IsQuantumMomentumMap`. -/
theorem isQuantumMomentumMap_def (Φ : L →ₗ⁅R⁆ A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) :
    Φ.IsQuantumMomentumMap ρ =
      ∀ (x : L) (a : A), Φ x * a - a * Φ x = (ρ x : Module.End R A) a :=
  (rfl)

/-- Pointwise ring-commutator characterization of `LieHom.IsQuantumMomentumMap`. -/
@[grind =]
theorem isQuantumMomentumMap_iff {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {Φ : L →ₗ⁅R⁆ A} :
    Φ.IsQuantumMomentumMap ρ ↔
      ∀ (x : L) (a : A), Φ x * a - a * Φ x = (ρ x : Module.End R A) a :=
  Iff.rfl

/-- Characterization of `LieHom.IsQuantumMomentumMap` in terms of the commutator Lie bracket on
`A`. -/
theorem isQuantumMomentumMap_iff_lie {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {Φ : L →ₗ⁅R⁆ A} :
    Φ.IsQuantumMomentumMap ρ ↔ ∀ (x : L) (a : A), ⁅Φ x, a⁆ = (ρ x : Module.End R A) a :=
  Iff.rfl

/-- A Lie homomorphism `Φ : L →ₗ⁅R⁆ A` is a quantum momentum map for `ρ` if and only if composing
`Φ` with `TauCeti.innerDerivation R` recovers `ρ`. -/
theorem isQuantumMomentumMap_iff_innerDerivation_comp
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A} :
    Φ.IsQuantumMomentumMap ρ ↔ (TauCeti.innerDerivation R).comp Φ = ρ := by
  refine ⟨fun h ↦ ?_, fun h x a ↦ ?_⟩
  · ext x a
    simpa [LieRing.of_associative_ring_bracket] using h x a
  · rw [← h]
    simp [LieRing.of_associative_ring_bracket]

/-- Pointwise ring-commutator identity for a quantum momentum map. -/
theorem IsQuantumMomentumMap.mul_sub_mul {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {Φ : L →ₗ⁅R⁆ A} (hΦ : Φ.IsQuantumMomentumMap ρ) (x : L) (a : A) :
    Φ x * a - a * Φ x = (ρ x : Module.End R A) a :=
  hΦ x a

/-- Pointwise Lie-bracket identity for a quantum momentum map. -/
theorem IsQuantumMomentumMap.lie_eq {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {Φ : L →ₗ⁅R⁆ A} (hΦ : Φ.IsQuantumMomentumMap ρ) (x : L) (a : A) :
    ⁅Φ x, a⁆ = (ρ x : Module.End R A) a :=
  hΦ x a

/-- Factorization `(TauCeti.innerDerivation R).comp Φ = ρ` associated with a quantum momentum
map. -/
theorem IsQuantumMomentumMap.innerDerivation_comp
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) :
    (TauCeti.innerDerivation R).comp Φ = ρ :=
  isQuantumMomentumMap_iff_innerDerivation_comp.mp hΦ

/-- Every Lie algebra homomorphism `Φ : L →ₗ⁅R⁆ A` is tautologically a quantum momentum map for the
induced inner derivation action `(TauCeti.innerDerivation R).comp Φ`. -/
theorem isQuantumMomentumMap_innerDerivation_comp (Φ : L →ₗ⁅R⁆ A) :
    Φ.IsQuantumMomentumMap ((TauCeti.innerDerivation R).comp Φ) :=
  isQuantumMomentumMap_iff_innerDerivation_comp.mpr rfl

/-- A derivation action `ρ` admits a quantum momentum map if and only if `ρ` factors as a Lie
algebra homomorphism through `TauCeti.innerDerivation R`. -/
theorem exists_isQuantumMomentumMap_iff {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} :
    (∃ Φ : L →ₗ⁅R⁆ A, Φ.IsQuantumMomentumMap ρ) ↔
      ∃ Φ : L →ₗ⁅R⁆ A, (TauCeti.innerDerivation R).comp Φ = ρ :=
  exists_congr fun _ ↦ isQuantumMomentumMap_iff_innerDerivation_comp

/-- The `R`-subalgebra `A^L` of `L`-invariant elements of `A` annihilated by every derivation
`ρ x` (`x : L`). -/
def derivationInvariants (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) : Subalgebra R A where
  carrier := {a : A | ∀ x : L, (ρ x : Module.End R A) a = 0}
  mul_mem' {a b} ha hb x := TauCeti.derivationLieAlgebra.apply_mul_eq_zero (ha x) (hb x)
  one_mem' x := TauCeti.derivationLieAlgebra.apply_one_eq_zero (ρ x)
  add_mem' {a b} ha hb x := by
    change (ρ x : Module.End R A) (a + b) = 0
    rw [map_add, ha x, hb x, add_zero]
  zero_mem' x := map_zero (ρ x : Module.End R A)
  algebraMap_mem' r x := TauCeti.derivationLieAlgebra.map_algebraMap (ρ x) r

/-- Definitional characterization of the underlying carrier of `LieHom.derivationInvariants`. -/
theorem derivationInvariants_def (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) :
    (ρ.derivationInvariants : Set A) = {a : A | ∀ x : L, (ρ x : Module.End R A) a = 0} :=
  (rfl)

/-- Membership in `ρ.derivationInvariants` holds iff every derivation `ρ x` annihilates `a`. -/
@[simp, grind =]
theorem mem_derivationInvariants_iff {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {a : A} :
    a ∈ ρ.derivationInvariants ↔ ∀ x : L, (ρ x : Module.End R A) a = 0 :=
  Iff.rfl

/-- Infinitesimal `L`-equivariance of a quantum momentum map: `ρ x` sends `Φ y` to `Φ ⁅x, y⁆`. -/
theorem IsQuantumMomentumMap.apply_map_eq_map_lie
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (x y : L) :
    (ρ x : Module.End R A) (Φ y) = Φ ⁅x, y⁆ := by
  rw [← hΦ.lie_eq x (Φ y), ← Φ.map_lie x y]

/-- Any derivation action admitting a quantum momentum map vanishes identically on the center
`Subalgebra.center R A`. -/
theorem IsQuantumMomentumMap.apply_eq_zero_of_mem_center
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (x : L) {z : A} (hz : z ∈ Subalgebra.center R A) :
    (ρ x : Module.End R A) z = 0 := by
  rw [← hΦ.mul_sub_mul x z, Subalgebra.mem_center_iff.mp hz (Φ x), sub_self]

/-- Whenever `ρ` admits a quantum momentum map, the center of `A` is contained in the `L`-invariant
subalgebra `ρ.derivationInvariants`. -/
theorem IsQuantumMomentumMap.center_le_derivationInvariants
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) :
    Subalgebra.center R A ≤ ρ.derivationInvariants :=
  fun _ hz x ↦ hΦ.apply_eq_zero_of_mem_center x hz

/-- Under a quantum momentum map `Φ`, `Φ x` commutes with `a : A` if and only if `ρ x` annihilates
`a`. -/
theorem IsQuantumMomentumMap.commute_iff
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (x : L) (a : A) :
    Commute (Φ x) a ↔ (ρ x : Module.End R A) a = 0 := by
  rw [commute_iff_eq, ← sub_eq_zero, hΦ.mul_sub_mul x a]

/-- Quantum Noether conservation: every element of `ρ.derivationInvariants` commutes with the image
`Φ x` of every Lie algebra element `x : L`. -/
theorem IsQuantumMomentumMap.commute_of_mem_derivationInvariants
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (x : L) {a : A} (ha : a ∈ ρ.derivationInvariants) :
    Commute (Φ x) a :=
  (hΦ.commute_iff x a).mpr (ha x)

/-- Under a quantum momentum map `Φ`, an element `a : A` belongs to `ρ.derivationInvariants` if and
only if `Φ x` commutes with `a` for every `x : L`. -/
theorem IsQuantumMomentumMap.mem_derivationInvariants_iff_commute
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) {a : A} :
    a ∈ ρ.derivationInvariants ↔ ∀ x : L, Commute (Φ x) a :=
  mem_derivationInvariants_iff.trans <| forall_congr' fun x ↦ (hΦ.commute_iff x a).symm

end Basic

section Pullback

variable {R H L A : Type*} [CommRing R] [LieRing H] [LieAlgebra R H]
  [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- Pullback of a quantum momentum map along a Lie algebra homomorphism `ψ : H →ₗ⁅R⁆ L`. -/
theorem IsQuantumMomentumMap.comp_lieHom
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (ψ : H →ₗ⁅R⁆ L) :
    (Φ.comp ψ).IsQuantumMomentumMap (ρ.comp ψ) :=
  fun x a ↦ hΦ (ψ x) a

end Pullback

section Functoriality

variable {R L A B : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Pushforward of a quantum momentum map along a surjective `L`-equivariant `R`-algebra
homomorphism `f : A →ₐ[R] B`. -/
theorem IsQuantumMomentumMap.map_surjective
    {ρA : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {ρB : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ : L →ₗ⁅R⁆ A} (hΦ : Φ.IsQuantumMomentumMap ρA)
    {f : A →ₐ[R] B} (hf : Function.Surjective f)
    (hinter : ∀ (x : L) (a : A),
      f ((ρA x : Module.End R A) a) = (ρB x : Module.End R B) (f a)) :
    ((f : A →ₗ⁅R⁆ B).comp Φ).IsQuantumMomentumMap ρB := by
  intro x b
  obtain ⟨a, rfl⟩ := hf b
  rw [comp_apply, AlgHom.coe_toLieHom, ← map_mul, ← map_mul, ← map_sub, hΦ.mul_sub_mul x a,
    hinter x a]

/-- Equivalence of the quantum momentum map condition under an `R`-algebra isomorphism
`e : A ≃ₐ[R] B` and conjugated derivation action. -/
theorem isQuantumMomentumMap_algEquiv_iff
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A} (e : A ≃ₐ[R] B) :
    (e.toLieEquiv.toLieHom.comp Φ).IsQuantumMomentumMap
        ((TauCeti.derivationLieAlgebraCongr e.toLinearEquiv e.map_mul).toLieHom.comp ρ) ↔
      Φ.IsQuantumMomentumMap ρ := by
  have hcongr (x : L) (a : A) :
      (TauCeti.derivationLieAlgebraCongr e.toLinearEquiv e.map_mul (ρ x) : Module.End R B) (e a) =
        e ((ρ x : Module.End R A) a) := by
    rw [TauCeti.derivationLieAlgebraCongr_apply e.toLinearEquiv e.map_mul (ρ x) (e a)]
    simp
  refine ⟨fun h x a ↦ e.injective ?_, fun h ↦ ?_⟩
  · have hxa := h x (e a)
    rw [map_sub, map_mul, map_mul]
    simpa only [comp_apply, LieEquiv.coe_toLieHom, AlgEquiv.toLieEquiv_apply, hcongr x a] using hxa
  · refine h.map_surjective (f := (e : A →ₐ[R] B)) e.surjective fun x a ↦ ?_
    simp only [comp_apply, LieEquiv.coe_toLieHom, AlgEquiv.coe_toAlgHom, hcongr x a]

/-- Componentwise derivation action of `L` on the direct product algebra `A × B`. -/
def derivationProd (ρA : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (ρB : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B) :
    L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (A × B) where
  toFun x :=
    ⟨(ρA x : Module.End R A).prodMap (ρB x : Module.End R B),
      TauCeti.mem_derivationLieAlgebra.mpr fun p q ↦ by
        ext <;> simp [TauCeti.derivationLieAlgebra.leibniz]⟩
  map_add' x y := by
    ext p <;> simp
  map_smul' r x := by
    ext p <;> simp
  map_lie' {x y} := by
    ext p
    · have hA := congrArg (fun D : TauCeti.derivationLieAlgebra R A ↦ (D : Module.End R A) p.1)
        (ρA.map_lie x y)
      simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
        mul_apply_eq_comp] at hA ⊢
      exact hA
    · have hB := congrArg (fun D : TauCeti.derivationLieAlgebra R B ↦ (D : Module.End R B) p.2)
        (ρB.map_lie x y)
      simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
        mul_apply_eq_comp] at hB ⊢
      exact hB

/-- Definitional evaluation of `LieHom.derivationProd` as a product linear endomorphism. -/
theorem derivationProd_def (ρA : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (ρB : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B) (x : L) :
    (derivationProd ρA ρB x : Module.End R (A × B)) =
      (ρA x : Module.End R A).prodMap (ρB x : Module.End R B) :=
  (rfl)

/-- Componentwise action of `LieHom.derivationProd` on a pair `p : A × B`. -/
@[simp, grind =]
theorem coe_derivationProd_apply (ρA : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (ρB : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B) (x : L) (p : A × B) :
    (derivationProd ρA ρB x : Module.End R (A × B)) p =
      ((ρA x : Module.End R A) p.1, (ρB x : Module.End R B) p.2) :=
  (rfl)

/-- A product Lie homomorphism `ΦA.prod ΦB` is a quantum momentum map for `derivationProd ρA ρB`
if and only if both factors are quantum momentum maps. -/
@[simp, grind =]
theorem isQuantumMomentumMap_prod_iff
    {ρA : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {ρB : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {ΦA : L →ₗ⁅R⁆ A} {ΦB : L →ₗ⁅R⁆ B} :
    (ΦA.prod ΦB).IsQuantumMomentumMap (derivationProd ρA ρB) ↔
      ΦA.IsQuantumMomentumMap ρA ∧ ΦB.IsQuantumMomentumMap ρB := by
  refine ⟨fun h ↦ ⟨fun x a ↦ ?_, fun x b ↦ ?_⟩, fun ⟨hA, hB⟩ x p ↦ ?_⟩
  · exact congrArg Prod.fst (h x (a, 0))
  · exact congrArg Prod.snd (h x (0, b))
  · exact Prod.ext (hA x p.1) (hB x p.2)

end Functoriality

section CommutativeTarget

variable {R L B : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing B] [Algebra R B]

/-- Commutative-target obstruction: if a commutative `R`-algebra `B` admits a quantum momentum map
for `ρ`, then `ρ = 0`. -/
theorem IsQuantumMomentumMap.eq_zero_of_commRing
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B} {Φ : L →ₗ⁅R⁆ B}
    (hΦ : Φ.IsQuantumMomentumMap ρ) :
    ρ = 0 := by
  ext x b
  simpa [mul_comm (Φ x) b] using (hΦ.mul_sub_mul x b).symm

/-- Every Lie algebra homomorphism into a commutative `R`-algebra `B` is a quantum momentum map for
the zero derivation action `0`. -/
@[simp, grind =]
theorem isQuantumMomentumMap_zero_commRing (Φ : L →ₗ⁅R⁆ B) :
    Φ.IsQuantumMomentumMap (0 : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B) := by
  intro x b
  simp [mul_comm (Φ x) b]

/-- On a commutative `R`-algebra `B`, a Lie algebra homomorphism `Φ : L →ₗ⁅R⁆ B` is a quantum
momentum map for `ρ` if and only if `ρ = 0`. -/
theorem isQuantumMomentumMap_commRing_iff
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B} {Φ : L →ₗ⁅R⁆ B} :
    Φ.IsQuantumMomentumMap ρ ↔ ρ = 0 :=
  ⟨fun hΦ ↦ hΦ.eq_zero_of_commRing, fun hρ ↦ hρ ▸ isQuantumMomentumMap_zero_commRing Φ⟩

/-- A derivation action `ρ` on a commutative `R`-algebra `B` admits a quantum momentum map if and
only if `ρ = 0`. -/
theorem exists_isQuantumMomentumMap_commRing_iff
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B) :
    (∃ Φ : L →ₗ⁅R⁆ B, Φ.IsQuantumMomentumMap ρ) ↔ ρ = 0 :=
  ⟨fun ⟨_, hΦ⟩ ↦ hΦ.eq_zero_of_commRing, fun hρ ↦ ⟨0, isQuantumMomentumMap_commRing_iff.mpr hρ⟩⟩

end CommutativeTarget

section SeparationWitnesses

variable {R : Type*} [CommRing R]

private def spanSingletonLieHom {M : Type*} [LieRing M] [LieAlgebra R M] (y : M) :
    R →ₗ⁅R⁆ M where
  toLinearMap := LinearMap.toSpanSingleton R M y
  map_lie' {r s} := by
    simp [LieRing.of_associative_ring_bracket, mul_comm r s]

@[simp]
private theorem spanSingletonLieHom_apply {M : Type*} [LieRing M] [LieAlgebra R M]
    (y : M) (r : R) :
    spanSingletonLieHom y r = r • y :=
  rfl

/-- The `R`-derivation action `R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Polynomial R)` sending each
scalar `r : R` to `r` times formal differentiation `Polynomial.derivative'`. -/
noncomputable def polynomialDerivativeAction :
    R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Polynomial R) :=
  spanSingletonLieHom (TauCeti.derivationEquivDerivationLieAlgebra Polynomial.derivative')

/-- Definitional characterization of `LieHom.polynomialDerivativeAction` as an underlying map
`R → TauCeti.derivationLieAlgebra R (Polynomial R)`. -/
theorem polynomialDerivativeAction_def :
    (polynomialDerivativeAction : R → TauCeti.derivationLieAlgebra R (Polynomial R)) =
      fun r ↦ r • TauCeti.derivationEquivDerivationLieAlgebra Polynomial.derivative' :=
  (rfl)

/-- Evaluation of `LieHom.polynomialDerivativeAction` on a polynomial `p : Polynomial R` as scalar
multiplication of the formal derivative `Polynomial.derivative p`. -/
@[simp, grind =]
theorem coe_polynomialDerivativeAction_apply (r : R) (p : Polynomial R) :
    (polynomialDerivativeAction r : Module.End R (Polynomial R)) p =
      r • Polynomial.derivative p := by
  simp [polynomialDerivativeAction, TauCeti.derivationEquivDerivationLieAlgebra_apply]

/-- Over any nontrivial commutative ring `R`, `LieHom.polynomialDerivativeAction` is nonzero. -/
theorem polynomialDerivativeAction_ne_zero [Nontrivial R] :
    (polynomialDerivativeAction (R := R)) ≠ 0 := by
  intro h0
  have hX := congrArg
    (fun f : R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Polynomial R) ↦
      (f 1 : Module.End R (Polynomial R)) Polynomial.X) h0
  simp only [coe_polynomialDerivativeAction_apply, one_smul, Polynomial.derivative_X, zero_apply,
    ZeroMemClass.coe_zero, LinearMap.zero_apply] at hX
  exact one_ne_zero hX

/-- Over any nontrivial commutative ring `R`, `LieHom.polynomialDerivativeAction` on `Polynomial R`
admits **no** quantum momentum map `R →ₗ⁅R⁆ Polynomial R`. -/
theorem not_exists_isQuantumMomentumMap_polynomialDerivativeAction [Nontrivial R] :
    ¬ ∃ Φ : R →ₗ⁅R⁆ Polynomial R, Φ.IsQuantumMomentumMap polynomialDerivativeAction :=
  mt (exists_isQuantumMomentumMap_commRing_iff (polynomialDerivativeAction (R := R))).mp
    polynomialDerivativeAction_ne_zero

/-- Canonical Lie algebra homomorphism `R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R` sending `r` to the
top-left diagonal matrix `diag(r, 0)`. -/
def matrixDiagZeroLieHom : R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R where
  toFun r := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then r else 0
  map_add' r s := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' r s := by
    ext i j
    simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp
  map_lie' {r s} := by
    ext i j
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, mul_comm r s]

/-- Definitional characterization of `LieHom.matrixDiagZeroLieHom` as an underlying map
`R → Matrix (Fin 2) (Fin 2) R`. -/
theorem matrixDiagZeroLieHom_def :
    (matrixDiagZeroLieHom : R → Matrix (Fin 2) (Fin 2) R) =
      fun r ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then r else 0 :=
  (rfl)

/-- Entrywise evaluation of `LieHom.matrixDiagZeroLieHom`. -/
@[simp, grind =]
theorem matrixDiagZeroLieHom_apply (r : R) (i j : Fin 2) :
    matrixDiagZeroLieHom r i j = if i = 0 ∧ j = 0 then r else 0 :=
  (rfl)

/-- The Lie algebra homomorphism `LieHom.matrixDiagZeroLieHom` is a quantum momentum map for its
induced inner derivation action `(TauCeti.innerDerivation R).comp matrixDiagZeroLieHom`. -/
theorem isQuantumMomentumMap_matrixDiagZeroLieHom :
    (matrixDiagZeroLieHom (R := R)).IsQuantumMomentumMap
      ((TauCeti.innerDerivation R).comp matrixDiagZeroLieHom) :=
  isQuantumMomentumMap_innerDerivation_comp matrixDiagZeroLieHom

/-- Over any nontrivial commutative ring `R`, the inner derivation action induced by
`LieHom.matrixDiagZeroLieHom` on `Matrix (Fin 2) (Fin 2) R` is nonzero. -/
theorem innerDerivation_comp_matrixDiagZeroLieHom_ne_zero [Nontrivial R] :
    ((TauCeti.innerDerivation R).comp (matrixDiagZeroLieHom (R := R))) ≠ 0 := by
  intro h0
  let E₀₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hEntry := congrArg
    (fun f : R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Matrix (Fin 2) (Fin 2) R) ↦
      ((f 1 : Module.End R (Matrix (Fin 2) (Fin 2) R)) E₀₁) 0 1) h0
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [comp_apply, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply,
    LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    matrixDiagZeroLieHom_apply, E₀₁, Matrix.of_apply, zero_apply, ZeroMemClass.coe_zero,
    LinearMap.zero_apply, Matrix.zero_apply, and_self, ↓reduceIte, h01.symm, and_false,
    false_and, mul_one, mul_zero, add_zero, sub_zero] at hEntry
  exact one_ne_zero hEntry

/-- Over any nontrivial commutative ring `R`, the zero Lie algebra homomorphism
`0 : R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R` fails to be a quantum momentum map for
`(TauCeti.innerDerivation R).comp matrixDiagZeroLieHom`. -/
theorem not_isQuantumMomentumMap_zero_matrixDiagZeroLieHom [Nontrivial R] :
    ¬ (0 : R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R).IsQuantumMomentumMap
      ((TauCeti.innerDerivation R).comp matrixDiagZeroLieHom) := by
  intro h0
  refine innerDerivation_comp_matrixDiagZeroLieHom_ne_zero (R := R) ?_
  rw [← h0.innerDerivation_comp]
  ext r M
  simp

/-- Over any nontrivial commutative ring `R`, the polynomial algebra `Polynomial R` carries a
nonzero `R`-derivation action (generated by formal differentiation) admitting **no** quantum
momentum map. -/
theorem exists_not_exists_isQuantumMomentumMap_polynomial [Nontrivial R] :
    ∃ ρ : R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Polynomial R),
      ρ ≠ 0 ∧ ¬ ∃ Φ : R →ₗ⁅R⁆ Polynomial R, Φ.IsQuantumMomentumMap ρ :=
  ⟨polynomialDerivativeAction, polynomialDerivativeAction_ne_zero,
    not_exists_isQuantumMomentumMap_polynomialDerivativeAction⟩

/-- Over any nontrivial commutative ring `R`, `Matrix (Fin 2) (Fin 2) R` admits a quantum momentum
map implementing a **nonzero** derivation action of `R`. -/
theorem exists_nontrivial_isQuantumMomentumMap [Nontrivial R] :
    ∃ (ρ : R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Matrix (Fin 2) (Fin 2) R))
      (Φ : R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R),
      ρ ≠ 0 ∧ Φ.IsQuantumMomentumMap ρ :=
  ⟨(TauCeti.innerDerivation R).comp matrixDiagZeroLieHom, matrixDiagZeroLieHom,
    innerDerivation_comp_matrixDiagZeroLieHom_ne_zero, isQuantumMomentumMap_matrixDiagZeroLieHom⟩

/-- Non-tautology separation witness over any nontrivial commutative ring `R`: on
`Matrix (Fin 2) (Fin 2) R`, there exist a derivation action `ρ` admitting a quantum momentum map
and a Lie algebra homomorphism `Ψ` that is **not** a quantum momentum map for `ρ`. -/
theorem exists_nontrivial_not_isQuantumMomentumMap [Nontrivial R] :
    ∃ (ρ : R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Matrix (Fin 2) (Fin 2) R))
      (Φ Ψ : R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R),
      Φ.IsQuantumMomentumMap ρ ∧ ¬ Ψ.IsQuantumMomentumMap ρ :=
  ⟨(TauCeti.innerDerivation R).comp matrixDiagZeroLieHom, matrixDiagZeroLieHom, 0,
    isQuantumMomentumMap_matrixDiagZeroLieHom, not_isQuantumMomentumMap_zero_matrixDiagZeroLieHom⟩

end SeparationWitnesses

end LieHom

namespace AlgHom

section Enveloping

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- An `R`-algebra homomorphism `F : UniversalEnvelopingAlgebra R L →ₐ[R] A` is an **enveloping
momentum map** for `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` if its restriction along
`UniversalEnvelopingAlgebra.ι R` is a quantum momentum map for `ρ`. -/
def IsEnvelopingMomentumMap (F : UniversalEnvelopingAlgebra R L →ₐ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) : Prop :=
  ((F : UniversalEnvelopingAlgebra R L →ₗ⁅R⁆ A).comp
    (UniversalEnvelopingAlgebra.ι R)).IsQuantumMomentumMap ρ

/-- Definitional equality unfolding `AlgHom.IsEnvelopingMomentumMap`. -/
theorem isEnvelopingMomentumMap_def (F : UniversalEnvelopingAlgebra R L →ₐ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) :
    F.IsEnvelopingMomentumMap ρ =
      ((F : UniversalEnvelopingAlgebra R L →ₗ⁅R⁆ A).comp
        (UniversalEnvelopingAlgebra.ι R)).IsQuantumMomentumMap ρ :=
  (rfl)

/-- Pointwise ring-commutator characterization of `AlgHom.IsEnvelopingMomentumMap` on Lie
generators. -/
@[grind =]
theorem isEnvelopingMomentumMap_iff {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A} :
    F.IsEnvelopingMomentumMap ρ ↔
      ∀ (x : L) (a : A),
        F (UniversalEnvelopingAlgebra.ι R x) * a - a * F (UniversalEnvelopingAlgebra.ι R x) =
          (ρ x : Module.End R A) a :=
  Iff.rfl

/-- Under `UniversalEnvelopingAlgebra.lift R`, associative lifts are enveloping momentum maps if
and only if the underlying Lie homomorphism is a quantum momentum map. -/
@[simp, grind =]
theorem isEnvelopingMomentumMap_lift_iff (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (Φ : L →ₗ⁅R⁆ A) :
    (UniversalEnvelopingAlgebra.lift R Φ).IsEnvelopingMomentumMap ρ ↔
      Φ.IsQuantumMomentumMap ρ := by
  have hcomp : ((UniversalEnvelopingAlgebra.lift R Φ :
      UniversalEnvelopingAlgebra R L →ₗ⁅R⁆ A).comp (UniversalEnvelopingAlgebra.ι R)) = Φ :=
    (UniversalEnvelopingAlgebra.lift R).symm_apply_apply Φ
  rw [isEnvelopingMomentumMap_def, hcomp]

/-- The canonical inclusion `UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U(L)` is the universal
quantum momentum map for the adjoint inner derivation action on `U(L)`. -/
theorem isQuantumMomentumMap_universalEnvelopingAlgebra_ι :
    (UniversalEnvelopingAlgebra.ι R (L := L)).IsQuantumMomentumMap
      ((TauCeti.innerDerivation R).comp (UniversalEnvelopingAlgebra.ι R)) :=
  LieHom.isQuantumMomentumMap_innerDerivation_comp (UniversalEnvelopingAlgebra.ι R)

/-- An enveloping momentum map `F : U(L) →ₐ[R] A` intertwines the adjoint commutator action of
`UniversalEnvelopingAlgebra.ι R x` on `U(L)` with the derivation `ρ x` on `A`. -/
theorem IsEnvelopingMomentumMap.apply_map_eq_map_lie
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A}
    (hF : F.IsEnvelopingMomentumMap ρ) (x : L) (u : UniversalEnvelopingAlgebra R L) :
    (ρ x : Module.End R A) (F u) = F ⁅UniversalEnvelopingAlgebra.ι R x, u⁆ := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι R L with
  | ι y =>
    have hxy := LieHom.IsQuantumMomentumMap.apply_map_eq_map_lie hF x y
    simpa only [LieHom.comp_apply, AlgHom.coe_toLieHom, ← LieHom.map_lie] using hxy
  | algebraMap r =>
    have hcomm : ⁅UniversalEnvelopingAlgebra.ι R x,
        algebraMap R (UniversalEnvelopingAlgebra R L) r⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket, ← Algebra.commutes r, sub_self]
    rw [F.commutes r, TauCeti.derivationLieAlgebra.map_algebraMap, hcomm, map_zero]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, lie_add, map_add]
  | mul u v hu hv =>
    have hleib : ⁅UniversalEnvelopingAlgebra.ι R x, u * v⁆ =
        ⁅UniversalEnvelopingAlgebra.ι R x, u⁆ * v +
          u * ⁅UniversalEnvelopingAlgebra.ι R x, v⁆ := by
      simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]
      abel
    rw [map_mul, TauCeti.derivationLieAlgebra.leibniz, hu, hv, hleib, map_add, map_mul, map_mul]

/-- Under an enveloping momentum map `F : U(L) →ₐ[R] A`, the entire image of `U(L)` commutes with
every element of `ρ.derivationInvariants`. -/
theorem IsEnvelopingMomentumMap.commute_of_mem_derivationInvariants
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A}
    (hF : F.IsEnvelopingMomentumMap ρ) (u : UniversalEnvelopingAlgebra R L)
    {a : A} (ha : a ∈ ρ.derivationInvariants) :
    Commute (F u) a := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι R L with
  | ι x => exact LieHom.IsQuantumMomentumMap.commute_of_mem_derivationInvariants hF x ha
  | algebraMap r =>
    rw [F.commutes r]
    exact Algebra.commutes r a
  | add u v hu hv =>
    rw [map_add]
    exact hu.add_left hv
  | mul u v hu hv =>
    rw [map_mul]
    exact hu.mul_left hv

/-- Every central element of `U(L)` maps under an enveloping momentum map `F` into the `L`-invariant
subalgebra `ρ.derivationInvariants`. -/
theorem IsEnvelopingMomentumMap.map_mem_derivationInvariants_of_mem_center
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A}
    (hF : F.IsEnvelopingMomentumMap ρ) {z : UniversalEnvelopingAlgebra R L}
    (hz : z ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    F z ∈ ρ.derivationInvariants := by
  rw [LieHom.mem_derivationInvariants_iff]
  intro x
  rw [hF.apply_map_eq_map_lie x z, LieRing.of_associative_ring_bracket,
    Subalgebra.mem_center_iff.mp hz (UniversalEnvelopingAlgebra.ι R x), sub_self, map_zero]

/-- Every central element `z ∈ Z(U(L))` maps under an enveloping momentum map `F` to an element of
`ρ.derivationInvariants` lying in the center `Subalgebra.center R ρ.derivationInvariants`. -/
theorem IsEnvelopingMomentumMap.mem_center_derivationInvariants_of_mem_center
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A}
    (hF : F.IsEnvelopingMomentumMap ρ) {z : UniversalEnvelopingAlgebra R L}
    (hz : z ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    (⟨F z, hF.map_mem_derivationInvariants_of_mem_center hz⟩ : ρ.derivationInvariants) ∈
      Subalgebra.center R ρ.derivationInvariants :=
  Subalgebra.mem_center_iff.mpr fun b ↦
    Subtype.ext ((hF.commute_of_mem_derivationInvariants z b.property).symm.eq)

/-- Quantum Harish-Chandra center homomorphism induced by an enveloping momentum map `F`:
restriction of `F` from the center `Z(U(L))` into the center `Z(A^L)` of the `L`-invariant
subalgebra `ρ.derivationInvariants`. -/
def IsEnvelopingMomentumMap.harishChandraCenterHom
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A}
    (hF : F.IsEnvelopingMomentumMap ρ) :
    Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R]
      Subalgebra.center R ρ.derivationInvariants :=
  ((F.comp (Subalgebra.center R (UniversalEnvelopingAlgebra R L)).val).codRestrict
    ρ.derivationInvariants fun z ↦
      hF.map_mem_derivationInvariants_of_mem_center z.property).codRestrict
      (Subalgebra.center R ρ.derivationInvariants) fun z ↦
        Subalgebra.mem_center_iff.mpr fun b ↦
          Subtype.ext ((hF.commute_of_mem_derivationInvariants (z : UniversalEnvelopingAlgebra R L)
            b.property).symm.eq)

/-- Definitional characterization of `AlgHom.IsEnvelopingMomentumMap.harishChandraCenterHom`. -/
theorem IsEnvelopingMomentumMap.harishChandraCenterHom_def
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A}
    (hF : F.IsEnvelopingMomentumMap ρ) :
    hF.harishChandraCenterHom =
      ((F.comp (Subalgebra.center R (UniversalEnvelopingAlgebra R L)).val).codRestrict
        ρ.derivationInvariants
          fun z ↦ hF.map_mem_derivationInvariants_of_mem_center z.property).codRestrict
        (Subalgebra.center R ρ.derivationInvariants) fun z ↦
          Subalgebra.mem_center_iff.mpr fun b ↦
            Subtype.ext ((hF.commute_of_mem_derivationInvariants
              (z : UniversalEnvelopingAlgebra R L) b.property).symm.eq) :=
  (rfl)

/-- Coercion to `A` of `AlgHom.IsEnvelopingMomentumMap.harishChandraCenterHom`. -/
@[simp, grind =]
theorem IsEnvelopingMomentumMap.coe_harishChandraCenterHom_apply
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    {F : UniversalEnvelopingAlgebra R L →ₐ[R] A}
    (hF : F.IsEnvelopingMomentumMap ρ)
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    ((hF.harishChandraCenterHom z : ρ.derivationInvariants) : A) = F z :=
  (rfl)

end Enveloping

section EnvelopingWitnesses

variable {R : Type*} [CommRing R]

/-- The universal enveloping lift of `LieHom.matrixDiagZeroLieHom` is an enveloping momentum map for
the induced inner derivation action on `Matrix (Fin 2) (Fin 2) R`. -/
theorem isEnvelopingMomentumMap_lift_matrixDiagZeroLieHom :
    (UniversalEnvelopingAlgebra.lift R
        (LieHom.matrixDiagZeroLieHom (R := R))).IsEnvelopingMomentumMap
      ((TauCeti.innerDerivation R).comp LieHom.matrixDiagZeroLieHom) :=
  (isEnvelopingMomentumMap_lift_iff _ _).mpr LieHom.isQuantumMomentumMap_matrixDiagZeroLieHom

/-- Over any nontrivial commutative ring `R`, the universal enveloping lift of the zero Lie
homomorphism `0 : R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R` fails to be an enveloping momentum map for the
inner derivation action of `LieHom.matrixDiagZeroLieHom`. -/
theorem not_isEnvelopingMomentumMap_lift_zero_matrixDiagZeroLieHom [Nontrivial R] :
    ¬ (UniversalEnvelopingAlgebra.lift R
        (0 : R →ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R)).IsEnvelopingMomentumMap
      ((TauCeti.innerDerivation R).comp LieHom.matrixDiagZeroLieHom) := by
  rw [isEnvelopingMomentumMap_lift_iff]
  exact LieHom.not_isQuantumMomentumMap_zero_matrixDiagZeroLieHom

/-- Non-vacuity and non-tautology witness for `AlgHom.IsEnvelopingMomentumMap` over any nontrivial
commutative ring `R`: on `Matrix (Fin 2) (Fin 2) R`, there exist a nonzero derivation action `ρ`
and `R`-algebra homomorphisms `F, G : UniversalEnvelopingAlgebra R R →ₐ[R] Matrix (Fin 2) (Fin 2) R`
such that `F` is an enveloping momentum map for `ρ` and `G` is not. -/
theorem exists_nontrivial_isEnvelopingMomentumMap_and_not [Nontrivial R] :
    ∃ (ρ : R →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (Matrix (Fin 2) (Fin 2) R))
      (F G : UniversalEnvelopingAlgebra R R →ₐ[R] Matrix (Fin 2) (Fin 2) R),
      ρ ≠ 0 ∧ F.IsEnvelopingMomentumMap ρ ∧ ¬ G.IsEnvelopingMomentumMap ρ :=
  ⟨(TauCeti.innerDerivation R).comp LieHom.matrixDiagZeroLieHom,
    UniversalEnvelopingAlgebra.lift R LieHom.matrixDiagZeroLieHom,
    UniversalEnvelopingAlgebra.lift R 0,
    LieHom.innerDerivation_comp_matrixDiagZeroLieHom_ne_zero,
    isEnvelopingMomentumMap_lift_matrixDiagZeroLieHom,
    not_isEnvelopingMomentumMap_lift_zero_matrixDiagZeroLieHom⟩

end EnvelopingWitnesses

end AlgHom

end
