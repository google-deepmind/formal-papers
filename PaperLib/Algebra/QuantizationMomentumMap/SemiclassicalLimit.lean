module

public import PaperLib.Algebra.QuantizationMomentumMap.Basic
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.ZeroFiber

/-!
# Semiclassical Limits and PBW Deformation Quantization

Given a unital associative `R`-algebra `A`, a commutative `R`-algebra `P`, a central regular
deformation parameter `ħ ∈ Subalgebra.center R A` whose left multiplication `x ↦ ħ * x` is
injective, and a surjective `R`-algebra homomorphism `π : A →ₐ[R] P` with kernel
`RingHom.ker (π : A →+* P) = Ideal.span {ħ}`, Dirac's correspondence principle constructs a
canonical algebraic Poisson bracket on `P` by dividing associative commutators `a * b - b * a`
by `ħ` in `A` and reducing modulo `ħ`, while descending `ħ`-scaled quantum momentum maps to
classical comomentum maps on `P`.

This module develops:
- central-regular quantizations (`AlgHom.IsCentralRegularQuantization`), exact commutator
  division (`AlgHom.IsCentralRegularQuantization.commutatorDiv`), and element-scaled quantum
  momentum maps (`LinearMap.IsElementScaledQuantumMomentumMap`);
- the Dirac-Poisson semiclassical bracket
  (`AlgHom.IsCentralRegularQuantization.semiclassicalPoissonBracket`), its Poisson bracket laws,
  and uniqueness from quotient representatives;
- descent of `ħ`-annihilating derivation actions
  (`AlgHom.IsCentralRegularQuantization.semiclassicalAction`) and the semiclassical comomentum
  limit theorem (`AlgHom.IsCentralRegularQuantization.isClassicalComomentumMap_semiclassical`);
- unconditional PBW Rees quantum momentum structure on
  `TauCeti.UniversalEnvelopingAlgebra.reesAlgebra R L` via the coefficientwise adjoint derivation
  action (`TauCeti.UniversalEnvelopingAlgebra.reesAdjointAction`), together with the
  `[Module.Free R L]` zero-parameter specialization
  (`TauCeti.UniversalEnvelopingAlgebra.reesSpecializationZero R L`) recovering the
  Kirillov-Kostant-Souriau Lie-Poisson bracket, the adjoint derivation action, and
  `SymmetricAlgebra.ι R L`, plus `[Nontrivial R]` Heisenberg non-vacuity and separation witnesses.

## Main declarations

- `AlgHom.IsCentralRegularQuantization`: predicate stating that `ħ` is central and left-regular in
  `A` and `π : A →ₐ[R] P` is surjective with kernel `Ideal.span {ħ}`.
- `AlgHom.IsCentralRegularQuantization.commutatorDiv`: the unique `R`-bilinear exact commutator
  quotient `δ_ħ : A →ₗ[R] A →ₗ[R] A` satisfying `ħ * δ_ħ a b = a * b - b * a`.
- `LinearMap.IsElementScaledQuantumMomentumMap`: predicate for an `R`-linear map `Φ : L →ₗ[R] A`
  to be an `ħ`-scaled quantum momentum map for `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A`.
- `AlgHom.IsCentralRegularQuantization.semiclassicalPoissonBracket`: the Dirac-Poisson bracket on
  `P` characterized by `{π a, π b}_ħ = π (δ_ħ a b)`.
- `AlgHom.IsCentralRegularQuantization.semiclassicalAction`: descended Lie algebra action
  `L →ₗ⁅R⁆ Derivation R P P` of an `ħ`-annihilating derivation action on `A`.
- `AlgHom.IsCentralRegularQuantization.isClassicalComomentumMap_semiclassical`: semiclassical
  descent of an `ħ`-scaled quantum momentum map `Φ` to a classical comomentum map `π ∘ Φ`.
- `TauCeti.UniversalEnvelopingAlgebra.reesAdjointAction`: coefficientwise adjoint derivation action
  of `L` on `TauCeti.UniversalEnvelopingAlgebra.reesAlgebra R L`.
- `TauCeti.UniversalEnvelopingAlgebra.isElementScaledQuantumMomentumMap_reesGenerator`: the PBW
  Rees generator map `reesGenerator R L` is a `reesParameter R L`-scaled quantum momentum map.
- `TauCeti.UniversalEnvelopingAlgebra.isCentralRegularQuantization_reesSpecializationZero`,
  `semiclassicalPoissonBracket_reesSpecializationZero_eq_liePoissonBracket`,
  `semiclassicalAction_reesSpecializationZero_eq_lieModuleDerivation`:
  PBW semiclassical recovery of the Lie-Poisson algebra on `SymmetricAlgebra R L`.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LinearMap

section ElementScaledMomentumMap

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- An `R`-linear map `Φ : L →ₗ[R] A` into an associative `R`-algebra `A` is an `ħ`-scaled quantum
momentum map for a derivation action `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` if
`Φ x * Φ y - Φ y * Φ x = ħ * Φ ⁅x, y⁆` for all `x, y : L` and
`Φ x * a - a * Φ x = ħ * (ρ x : Module.End R A) a` for all `x : L` and `a : A`. -/
def IsElementScaledQuantumMomentumMap (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) (ħ : A) : Prop :=
  (∀ x y : L, Φ x * Φ y - Φ y * Φ x = ħ * Φ ⁅x, y⁆) ∧
    ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ * (ρ x : Module.End R A) a

/-- Definitional unfolding of `LinearMap.IsElementScaledQuantumMomentumMap`. -/
theorem isElementScaledQuantumMomentumMap_def (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) (ħ : A) :
    Φ.IsElementScaledQuantumMomentumMap ρ ħ =
      ((∀ x y : L, Φ x * Φ y - Φ y * Φ x = ħ * Φ ⁅x, y⁆) ∧
        ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ * (ρ x : Module.End R A) a) :=
  (rfl)

/-- Pointwise commutator characterization of `LinearMap.IsElementScaledQuantumMomentumMap`. -/
@[grind =]
theorem isElementScaledQuantumMomentumMap_iff {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : A} :
    Φ.IsElementScaledQuantumMomentumMap ρ ħ ↔
      (∀ x y : L, Φ x * Φ y - Φ y * Φ x = ħ * Φ ⁅x, y⁆) ∧
        ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ * (ρ x : Module.End R A) a :=
  Iff.rfl

/-- Scaled Lie-homomorphism commutator relation `Φ x * Φ y - Φ y * Φ x = ħ * Φ ⁅x, y⁆` of an
element-scaled quantum momentum map. -/
theorem IsElementScaledQuantumMomentumMap.mul_sub_mul_apply {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : A}
    (hΦ : Φ.IsElementScaledQuantumMomentumMap ρ ħ) (x y : L) :
    Φ x * Φ y - Φ y * Φ x = ħ * Φ ⁅x, y⁆ :=
  hΦ.1 x y

/-- Scaled inner-derivation commutator relation `Φ x * a - a * Φ x = ħ * (ρ x) a` of an
element-scaled quantum momentum map. -/
theorem IsElementScaledQuantumMomentumMap.mul_sub_mul_eq {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : A}
    (hΦ : Φ.IsElementScaledQuantumMomentumMap ρ ħ) (x : L) (a : A) :
    Φ x * a - a * Φ x = ħ * (ρ x : Module.End R A) a :=
  hΦ.2 x a

end ElementScaledMomentumMap

end LinearMap

namespace LieHom

section UnitElementScaled

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- Every quantum momentum map `Φ : L →ₗ⁅R⁆ A` is a `1`-scaled quantum momentum map when viewed as
an `R`-linear map `Φ.toLinearMap`. -/
theorem IsQuantumMomentumMap.isElementScaledQuantumMomentumMap_one
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) :
    Φ.toLinearMap.IsElementScaledQuantumMomentumMap ρ 1 := by
  refine LinearMap.isElementScaledQuantumMomentumMap_iff.mpr ⟨fun x y ↦ ?_, fun x a ↦ ?_⟩
  · simp [← LieRing.of_associative_ring_bracket, Φ.map_lie]
  · simpa only [LieHom.coe_toLinearMap, one_mul] using hΦ.mul_sub_mul x a

/-- At unit deformation element `ħ = 1`, the underlying `R`-linear map `Φ.toLinearMap` of a Lie
algebra homomorphism `Φ : L →ₗ⁅R⁆ A` is an element-scaled quantum momentum map if and only if `Φ`
is a quantum momentum map. -/
@[simp, grind =]
theorem isElementScaledQuantumMomentumMap_toLinearMap_one_iff
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A} :
    Φ.toLinearMap.IsElementScaledQuantumMomentumMap ρ 1 ↔ Φ.IsQuantumMomentumMap ρ := by
  refine ⟨fun hΦ ↦ isQuantumMomentumMap_iff.mpr fun x a ↦ ?_,
    fun hΦ ↦ hΦ.isElementScaledQuantumMomentumMap_one⟩
  simpa only [LieHom.coe_toLinearMap, one_mul] using hΦ.mul_sub_mul_eq x a

end UnitElementScaled

end LieHom

namespace AlgHom

section CentralRegularQuantization

variable {R A P : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing P] [Algebra R P]

/-- A surjective `R`-algebra homomorphism `π : A →ₐ[R] P` onto a commutative `R`-algebra `P` is a
**central-regular quantization** with deformation parameter `ħ : A` if `ħ` lies in the center of
`A`, left multiplication `x ↦ ħ * x` is injective on `A`, `π` is surjective, and
`RingHom.ker (π : A →+* P) = Ideal.span {ħ}`. -/
def IsCentralRegularQuantization (π : A →ₐ[R] P) (ħ : A) : Prop :=
  ħ ∈ Subalgebra.center R A ∧
    Function.Injective (fun x : A ↦ ħ * x) ∧
    Function.Surjective π ∧
    RingHom.ker (π : A →+* P) = Ideal.span {ħ}

/-- Definitional unfolding of `AlgHom.IsCentralRegularQuantization`. -/
theorem isCentralRegularQuantization_def (π : A →ₐ[R] P) (ħ : A) :
    π.IsCentralRegularQuantization ħ =
      (ħ ∈ Subalgebra.center R A ∧
        Function.Injective (fun x : A ↦ ħ * x) ∧
        Function.Surjective π ∧
        RingHom.ker (π : A →+* P) = Ideal.span {ħ}) :=
  (rfl)

/-- Equivalence characterizing `AlgHom.IsCentralRegularQuantization`. -/
@[grind =]
theorem isCentralRegularQuantization_iff {π : A →ₐ[R] P} {ħ : A} :
    π.IsCentralRegularQuantization ħ ↔
      ħ ∈ Subalgebra.center R A ∧
        Function.Injective (fun x : A ↦ ħ * x) ∧
        Function.Surjective π ∧
        RingHom.ker (π : A →+* P) = Ideal.span {ħ} :=
  Iff.rfl

namespace IsCentralRegularQuantization

/-- Centrality `ħ ∈ Subalgebra.center R A` of the deformation parameter. -/
theorem mem_center {π : A →ₐ[R] P} {ħ : A} (hπ : π.IsCentralRegularQuantization ħ) :
    ħ ∈ Subalgebra.center R A :=
  hπ.1

/-- The deformation parameter `ħ` commutes with every element of `A`. -/
theorem commute {π : A →ₐ[R] P} {ħ : A} (hπ : π.IsCentralRegularQuantization ħ) (a : A) :
    Commute ħ a :=
  (Subalgebra.mem_center_iff.mp hπ.mem_center a).symm

/-- Injectivity of left multiplication `x ↦ ħ * x` on `A`. -/
theorem mul_injective {π : A →ₐ[R] P} {ħ : A} (hπ : π.IsCentralRegularQuantization ħ) :
    Function.Injective (fun x : A ↦ ħ * x) :=
  hπ.2.1

/-- Surjectivity of the semiclassical specialization morphism `π : A →ₐ[R] P`. -/
theorem surjective {π : A →ₐ[R] P} {ħ : A} (hπ : π.IsCentralRegularQuantization ħ) :
    Function.Surjective π :=
  hπ.2.2.1

/-- Kernel identification `RingHom.ker (π : A →+* P) = Ideal.span {ħ}`. -/
theorem ker_eq {π : A →ₐ[R] P} {ħ : A} (hπ : π.IsCentralRegularQuantization ħ) :
    RingHom.ker (π : A →+* P) = Ideal.span {ħ} :=
  hπ.2.2.2

/-- The specialization morphism `π` annihilates the deformation parameter `ħ`. -/
@[simp, grind =]
theorem map_param_eq_zero {π : A →ₐ[R] P} {ħ : A} (hπ : π.IsCentralRegularQuantization ħ) :
    π ħ = 0 := by
  have hmem : ħ ∈ RingHom.ker (π : A →+* P) := by
    rw [hπ.ker_eq]
    exact Ideal.mem_span_singleton_self ħ
  exact hmem

/-- Under `π.IsCentralRegularQuantization ħ`, an element `a : A` specializes to `0` if and only if
it is a multiple `ħ * c` of `ħ`. -/
theorem eq_zero_iff_exists_mul {π : A →ₐ[R] P} {ħ : A} (hπ : π.IsCentralRegularQuantization ħ)
    {a : A} :
    π a = 0 ↔ ∃ c : A, a = ħ * c := by
  change a ∈ RingHom.ker (π : A →+* P) ↔ ∃ c : A, a = ħ * c
  rw [hπ.ker_eq, Ideal.mem_span_singleton']
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← hc, (hπ.commute c).eq]
  · rw [hc, (hπ.commute c).eq]

/-- Exact commutator division: for every `a, b : A`, there exists a unique `c : A` satisfying
`ħ * c = a * b - b * a`. -/
theorem existsUnique_mul_eq_commutator {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) :
    ∃! c : A, ħ * c = a * b - b * a := by
  have h0 : π (a * b - b * a) = 0 := by
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  obtain ⟨c, hc⟩ := hπ.eq_zero_iff_exists_mul.mp h0
  exact ⟨c, hc.symm, fun d hd ↦ hπ.mul_injective (hd.trans hc)⟩

private noncomputable def commutatorDivFun {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) : A :=
  Classical.choose (hπ.existsUnique_mul_eq_commutator a b).exists

private theorem mul_commutatorDivFun {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) :
    ħ * commutatorDivFun hπ a b = a * b - b * a :=
  Classical.choose_spec (hπ.existsUnique_mul_eq_commutator a b).exists

/-- The exact commutator quotient `δ_ħ : A →ₗ[R] A →ₗ[R] A` of a central-regular quantization,
sending `(a, b)` to the unique element `δ_ħ a b` satisfying `ħ * δ_ħ a b = a * b - b * a`. -/
noncomputable def commutatorDiv {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (commutatorDivFun hπ)
    (fun a₁ a₂ b ↦ hπ.mul_injective <| by
      dsimp only
      rw [mul_commutatorDivFun hπ (a₁ + a₂) b, mul_add ħ, mul_commutatorDivFun hπ a₁ b,
        mul_commutatorDivFun hπ a₂ b]
      noncomm_ring)
    (fun r a b ↦ hπ.mul_injective <| by
      dsimp only
      rw [mul_commutatorDivFun hπ (r • a) b, mul_smul_comm r ħ, mul_commutatorDivFun hπ a b,
        smul_sub, smul_mul_assoc, mul_smul_comm])
    (fun a b₁ b₂ ↦ hπ.mul_injective <| by
      dsimp only
      rw [mul_commutatorDivFun hπ a (b₁ + b₂), mul_add ħ, mul_commutatorDivFun hπ a b₁,
        mul_commutatorDivFun hπ a b₂]
      noncomm_ring)
    (fun r a b ↦ hπ.mul_injective <| by
      dsimp only
      rw [mul_commutatorDivFun hπ a (r • b), mul_smul_comm r ħ, mul_commutatorDivFun hπ a b,
        smul_sub, mul_smul_comm, smul_mul_assoc])

/-- Definitional characterization of `AlgHom.IsCentralRegularQuantization.commutatorDiv` via the
existence witness of `existsUnique_mul_eq_commutator`. -/
theorem commutatorDiv_def {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) :
    hπ.commutatorDiv a b =
      Classical.choose (hπ.existsUnique_mul_eq_commutator a b).exists :=
  (rfl)

/-- Defining multiplication law `ħ * hπ.commutatorDiv a b = a * b - b * a`. -/
@[simp, grind =]
theorem mul_commutatorDiv {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) :
    ħ * hπ.commutatorDiv a b = a * b - b * a :=
  mul_commutatorDivFun hπ a b

/-- Uniqueness characterization of `hπ.commutatorDiv a b`: `c = hπ.commutatorDiv a b` if and only
if `ħ * c = a * b - b * a`. -/
theorem eq_commutatorDiv_iff {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) {a b c : A} :
    c = hπ.commutatorDiv a b ↔ ħ * c = a * b - b * a :=
  ⟨fun hc ↦ hc ▸ hπ.mul_commutatorDiv a b,
    fun hc ↦ hπ.mul_injective (hc.trans (hπ.mul_commutatorDiv a b).symm)⟩

/-- Diagonal vanishing `hπ.commutatorDiv a a = 0`. -/
@[simp, grind =]
theorem commutatorDiv_self {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a : A) :
    hπ.commutatorDiv a a = 0 :=
  (hπ.eq_commutatorDiv_iff.mpr <| by rw [mul_zero, sub_self]).symm

/-- Skew-symmetry `hπ.commutatorDiv a b = -hπ.commutatorDiv b a`. -/
theorem commutatorDiv_skew {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) :
    hπ.commutatorDiv a b = -hπ.commutatorDiv b a :=
  (hπ.eq_commutatorDiv_iff.mpr <| by
    rw [mul_neg, hπ.mul_commutatorDiv b a, neg_sub]).symm

/-- Right Leibniz rule `hπ.commutatorDiv a (b * c) = hπ.commutatorDiv a b * c + b * ...` on `A`. -/
theorem commutatorDiv_mul_right {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b c : A) :
    hπ.commutatorDiv a (b * c) = hπ.commutatorDiv a b * c + b * hπ.commutatorDiv a c :=
  (hπ.eq_commutatorDiv_iff.mpr <| by
    rw [mul_add, ← mul_assoc, hπ.mul_commutatorDiv a b, ← mul_assoc, (hπ.commute b).eq,
      mul_assoc, hπ.mul_commutatorDiv a c]
    noncomm_ring).symm

/-- Left Leibniz rule `hπ.commutatorDiv (a * b) c = a * hπ.commutatorDiv b c + ...` on `A`. -/
theorem commutatorDiv_mul_left {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b c : A) :
    hπ.commutatorDiv (a * b) c = a * hπ.commutatorDiv b c + hπ.commutatorDiv a c * b :=
  (hπ.eq_commutatorDiv_iff.mpr <| by
    rw [mul_add, ← mul_assoc, (hπ.commute a).eq, mul_assoc, hπ.mul_commutatorDiv b c,
      ← mul_assoc, hπ.mul_commutatorDiv a c]
    noncomm_ring).symm

/-- Vanishing of `hπ.commutatorDiv` when the deformation parameter `ħ` is in the right slot. -/
@[simp, grind =]
theorem commutatorDiv_param_right {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a : A) :
    hπ.commutatorDiv a ħ = 0 :=
  (hπ.eq_commutatorDiv_iff.mpr <| by
    rw [mul_zero, (hπ.commute a).symm.eq, sub_self]).symm

/-- Vanishing of `hπ.commutatorDiv` when the deformation parameter `ħ` is in the left slot. -/
@[simp, grind =]
theorem commutatorDiv_param_left {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a : A) :
    hπ.commutatorDiv ħ a = 0 := by
  rw [hπ.commutatorDiv_skew, hπ.commutatorDiv_param_right, neg_zero]

/-- Exact Jacobi identity for `hπ.commutatorDiv` on `A`, proved by canceling `ħ` twice. -/
theorem commutatorDiv_jacobi {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b c : A) :
    hπ.commutatorDiv a (hπ.commutatorDiv b c) +
        hπ.commutatorDiv b (hπ.commutatorDiv c a) +
        hπ.commutatorDiv c (hπ.commutatorDiv a b) = 0 := by
  apply hπ.mul_injective
  apply hπ.mul_injective
  dsimp only
  have hstep (x y z : A) :
      ħ * (ħ * hπ.commutatorDiv x (hπ.commutatorDiv y z)) =
        x * (y * z - z * y) - (y * z - z * y) * x := by
    rw [hπ.mul_commutatorDiv, mul_sub, ← mul_assoc, (hπ.commute x).eq, mul_assoc,
      hπ.mul_commutatorDiv, ← mul_assoc, hπ.mul_commutatorDiv]
  rw [mul_zero, mul_zero, mul_add, mul_add, mul_add, mul_add, hstep a b c, hstep b c a, hstep c a b]
  noncomm_ring

private theorem quotKerEquiv_symm_apply_mk {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a : A) :
    (π.toLinearMap.quotKerEquivOfSurjective hπ.surjective).symm (π a) =
      (LinearMap.ker π.toLinearMap).mkQ a :=
  (π.toLinearMap.quotKerEquivOfSurjective hπ.surjective).symm_apply_eq.mpr rfl

private theorem commutatorDiv_mem_ker_right {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a : A) {b : A}
    (hb : b ∈ LinearMap.ker π.toLinearMap) :
    hπ.commutatorDiv a b ∈ LinearMap.ker π.toLinearMap := by
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hb ⊢
  obtain ⟨v, rfl⟩ := hπ.eq_zero_iff_exists_mul.mp hb
  rw [hπ.commutatorDiv_mul_right, hπ.commutatorDiv_param_right, zero_mul, zero_add]
  exact hπ.eq_zero_iff_exists_mul.mpr ⟨hπ.commutatorDiv a v, rfl⟩

private theorem commutatorDiv_mem_ker_left {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) {a : A}
    (ha : a ∈ LinearMap.ker π.toLinearMap) (b : A) :
    hπ.commutatorDiv a b ∈ LinearMap.ker π.toLinearMap := by
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha ⊢
  rw [hπ.commutatorDiv_skew, map_neg, neg_eq_zero]
  exact commutatorDiv_mem_ker_right hπ b ha

private noncomputable def semiclassicalPoissonRightFun {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a : A) : P →ₗ[R] P :=
  ((LinearMap.ker π.toLinearMap).liftQ (π.toLinearMap ∘ₗ hπ.commutatorDiv a) fun b hb ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact LinearMap.mem_ker.mp (commutatorDiv_mem_ker_right hπ a hb)) ∘ₗ
    (π.toLinearMap.quotKerEquivOfSurjective hπ.surjective).symm.toLinearMap

private theorem semiclassicalPoissonRightFun_mk {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) :
    semiclassicalPoissonRightFun hπ a (π b) = π (hπ.commutatorDiv a b) := by
  rw [semiclassicalPoissonRightFun, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    quotKerEquiv_symm_apply_mk hπ b, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]

private noncomputable def semiclassicalPoissonRight {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) : A →ₗ[R] P →ₗ[R] P where
  toFun := semiclassicalPoissonRightFun hπ
  map_add' a₁ a₂ := by
    ext g
    obtain ⟨b, rfl⟩ := hπ.surjective g
    simp [semiclassicalPoissonRightFun_mk]
  map_smul' r a := by
    ext g
    obtain ⟨b, rfl⟩ := hπ.surjective g
    simp [semiclassicalPoissonRightFun_mk]

/-- The Dirac-Poisson semiclassical `R`-bilinear bracket `{·, ·}_ħ : P →ₗ[R] P →ₗ[R] P` induced on
`P` by a central-regular quantization `π : A →ₐ[R] P`, sending `(π a, π b)` to
`π (hπ.commutatorDiv a b)`. -/
noncomputable def semiclassicalPoissonBracket {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) : P →ₗ[R] P →ₗ[R] P :=
  ((LinearMap.ker π.toLinearMap).liftQ (semiclassicalPoissonRight hπ) fun a ha ↦ by
      rw [LinearMap.mem_ker]
      ext g
      obtain ⟨b, rfl⟩ := hπ.surjective g
      simpa [semiclassicalPoissonRight, semiclassicalPoissonRightFun_mk] using
        commutatorDiv_mem_ker_left hπ ha b) ∘ₗ
    (π.toLinearMap.quotKerEquivOfSurjective hπ.surjective).symm.toLinearMap

/-- Evaluation of the Dirac-Poisson semiclassical bracket on images `π a` and `π b`. -/
@[simp, grind =]
theorem semiclassicalPoissonBracket_mk {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (a b : A) :
    hπ.semiclassicalPoissonBracket (π a) (π b) = π (hπ.commutatorDiv a b) := by
  have ha : hπ.semiclassicalPoissonBracket (π a) = semiclassicalPoissonRight hπ a := by
    rw [semiclassicalPoissonBracket, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      quotKerEquiv_symm_apply_mk hπ a, Submodule.mkQ_apply, Submodule.liftQ_apply]
  rw [ha]
  exact semiclassicalPoissonRightFun_mk hπ a b

/-- The Dirac-Poisson semiclassical bracket `hπ.semiclassicalPoissonBracket` is an algebraic
Poisson bracket on `P`. -/
theorem isPoissonBracket_semiclassicalPoissonBracket {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) :
    hπ.semiclassicalPoissonBracket.IsPoissonBracket := by
  refine LinearMap.isPoissonBracket_iff _ |>.mpr ⟨fun f ↦ ?_, fun f g k ↦ ?_, fun f g k ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hπ.surjective f
    rw [hπ.semiclassicalPoissonBracket_mk, hπ.commutatorDiv_self, map_zero]
  · obtain ⟨a, rfl⟩ := hπ.surjective f
    obtain ⟨b, rfl⟩ := hπ.surjective g
    obtain ⟨c, rfl⟩ := hπ.surjective k
    simp only [hπ.semiclassicalPoissonBracket_mk, ← map_add, hπ.commutatorDiv_jacobi, map_zero]
  · obtain ⟨a, rfl⟩ := hπ.surjective f
    obtain ⟨b, rfl⟩ := hπ.surjective g
    obtain ⟨c, rfl⟩ := hπ.surjective k
    rw [← map_mul, hπ.semiclassicalPoissonBracket_mk, hπ.semiclassicalPoissonBracket_mk,
      hπ.semiclassicalPoissonBracket_mk, hπ.commutatorDiv_mul_right, map_add, map_mul, map_mul]

/-- Uniqueness of the Dirac-Poisson semiclassical bracket: an `R`-bilinear map `B` on `P` equals
`hπ.semiclassicalPoissonBracket` if and only if `B (π a) (π b) = π (hπ.commutatorDiv a b)` for all
`a, b : A`. -/
theorem eq_semiclassicalPoissonBracket_iff {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) {B : P →ₗ[R] P →ₗ[R] P} :
    B = hπ.semiclassicalPoissonBracket ↔
      ∀ a b : A, B (π a) (π b) = π (hπ.commutatorDiv a b) := by
  refine ⟨fun hB a b ↦ hB ▸ hπ.semiclassicalPoissonBracket_mk a b, fun hB ↦ ?_⟩
  ext f g
  obtain ⟨a, rfl⟩ := hπ.surjective f
  obtain ⟨b, rfl⟩ := hπ.surjective g
  rw [hB a b, hπ.semiclassicalPoissonBracket_mk]

end IsCentralRegularQuantization

end CentralRegularQuantization

section SemiclassicalMomentumMap

variable {R L A P : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [Ring A] [Algebra R A] [CommRing P] [Algebra R P]

namespace IsCentralRegularQuantization

/-- If a derivation action `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` annihilates `ħ`, then
`RingHom.ker (π : A →+* P)` is `ρ(L)`-stable. -/
theorem apply_mem_ker_of_apply_param_eq_zero {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0) (x : L) {u : A}
    (hu : u ∈ RingHom.ker (π : A →+* P)) :
    (ρ x : Module.End R A) u ∈ RingHom.ker (π : A →+* P) := by
  change π ((ρ x : Module.End R A) u) = 0
  have hu0 : π u = 0 := hu
  obtain ⟨c, rfl⟩ := hπ.eq_zero_iff_exists_mul.mp hu0
  rw [TauCeti.derivationLieAlgebra.leibniz, hρħ x, zero_mul, zero_add]
  exact hπ.eq_zero_iff_exists_mul.mpr ⟨(ρ x : Module.End R A) c, rfl⟩

private noncomputable def semiclassicalActionLinear {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0) (x : L) : P →ₗ[R] P :=
  ((LinearMap.ker π.toLinearMap).liftQ (π.toLinearMap ∘ₗ (ρ x : Module.End R A)) fun u hu ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hu
      exact hπ.apply_mem_ker_of_apply_param_eq_zero hρħ x (RingHom.mem_ker.mpr hu)) ∘ₗ
    (π.toLinearMap.quotKerEquivOfSurjective hπ.surjective).symm.toLinearMap

private theorem semiclassicalActionLinear_mk {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0) (x : L) (a : A) :
    semiclassicalActionLinear hπ ρ hρħ x (π a) = π ((ρ x : Module.End R A) a) := by
  rw [semiclassicalActionLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    quotKerEquiv_symm_apply_mk hπ a, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]

private noncomputable def semiclassicalActionDerivation {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0) (x : L) :
    Derivation R P P :=
  Derivation.mk' (semiclassicalActionLinear hπ ρ hρħ x) fun f g ↦ by
    obtain ⟨a, rfl⟩ := hπ.surjective f
    obtain ⟨b, rfl⟩ := hπ.surjective g
    rw [← map_mul, semiclassicalActionLinear_mk, semiclassicalActionLinear_mk,
      semiclassicalActionLinear_mk, TauCeti.derivationLieAlgebra.leibniz, map_add, map_mul,
      map_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- The descended Lie algebra homomorphism `L →ₗ⁅R⁆ Derivation R P P` obtained from a derivation
action `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` annihilating `ħ`, characterized by
`hπ.semiclassicalAction ρ hρħ x (π a) = π ((ρ x : Module.End R A) a)`. -/
noncomputable def semiclassicalAction {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0) :
    L →ₗ⁅R⁆ Derivation R P P where
  toFun := semiclassicalActionDerivation hπ ρ hρħ
  map_add' x y := by
    ext f
    obtain ⟨a, rfl⟩ := hπ.surjective f
    simp [semiclassicalActionDerivation, semiclassicalActionLinear_mk]
  map_smul' r x := by
    ext f
    obtain ⟨a, rfl⟩ := hπ.surjective f
    simp [semiclassicalActionDerivation, semiclassicalActionLinear_mk]
  map_lie' {x y} := by
    ext f
    obtain ⟨a, rfl⟩ := hπ.surjective f
    have hxy := congrArg (fun D : TauCeti.derivationLieAlgebra R A ↦ (D : Module.End R A) a)
      (ρ.map_lie x y)
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp] at hxy
    have hder (z : L) (c : A) :
        semiclassicalActionDerivation hπ ρ hρħ z (π c) = π ((ρ z : Module.End R A) c) :=
      semiclassicalActionLinear_mk hπ ρ hρħ z c
    rw [Derivation.commutator_apply, hder ⁅x, y⁆ a, hder y a, hder x, hder x a, hder y, hxy,
      map_sub]

/-- Evaluation of the descended derivation action `hπ.semiclassicalAction` on `π a`. -/
@[simp, grind =]
theorem semiclassicalAction_apply_mk {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A)
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0) (x : L) (a : A) :
    hπ.semiclassicalAction ρ hρħ x (π a) = π ((ρ x : Module.End R A) a) :=
  semiclassicalActionLinear_mk hπ ρ hρħ x a

/-- Uniqueness of the descended derivation action: `ρ' = hπ.semiclassicalAction ρ hρħ` if and only
if `ρ' x (π a) = π ((ρ x : Module.End R A) a)` for all `x : L` and `a : A`. -/
theorem eq_semiclassicalAction_iff {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0)
    {ρ' : L →ₗ⁅R⁆ Derivation R P P} :
    ρ' = hπ.semiclassicalAction ρ hρħ ↔
      ∀ (x : L) (a : A), ρ' x (π a) = π ((ρ x : Module.End R A) a) := by
  refine ⟨fun h x a ↦ h ▸ hπ.semiclassicalAction_apply_mk ρ hρħ x a, fun h ↦ ?_⟩
  ext x f
  obtain ⟨a, rfl⟩ := hπ.surjective f
  rw [h x a, hπ.semiclassicalAction_apply_mk]

/-- Semiclassical limit of an element-scaled quantum momentum map: if `Φ : L →ₗ[R] A` is an
`ħ`-scaled quantum momentum map for `ρ` and `ρ` annihilates `ħ`, then `π.toLinearMap ∘ₗ Φ` is a
classical comomentum map for `hπ.semiclassicalPoissonBracket` and
`hπ.semiclassicalAction ρ hρħ`. -/
theorem isClassicalComomentumMap_semiclassical {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ)
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hρħ : ∀ x : L, (ρ x : Module.End R A) ħ = 0)
    {Φ : L →ₗ[R] A} (hΦ : Φ.IsElementScaledQuantumMomentumMap ρ ħ) :
    hπ.semiclassicalPoissonBracket.IsClassicalComomentumMap
      (hπ.semiclassicalAction ρ hρħ) (π.toLinearMap ∘ₗ Φ) := by
  refine (LinearMap.isClassicalComomentumMap_iff _ _ _).mpr ⟨fun x y ↦ ?_, fun x f ↦ ?_⟩
  · have hdiv : Φ ⁅x, y⁆ = hπ.commutatorDiv (Φ x) (Φ y) :=
      hπ.eq_commutatorDiv_iff.mpr (hΦ.mul_sub_mul_apply x y).symm
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      hπ.semiclassicalPoissonBracket_mk, ← hdiv]
  · obtain ⟨a, rfl⟩ := hπ.surjective f
    have hdiv : (ρ x : Module.End R A) a = hπ.commutatorDiv (Φ x) a :=
      hπ.eq_commutatorDiv_iff.mpr (hΦ.mul_sub_mul_eq x a).symm
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      hπ.semiclassicalPoissonBracket_mk, hπ.semiclassicalAction_apply_mk, ← hdiv]

end IsCentralRegularQuantization

end SemiclassicalMomentumMap

end AlgHom

namespace TauCeti.UniversalEnvelopingAlgebra

open Polynomial

section ReesQuantumMomentum

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

private noncomputable def mapCoeffsLinear {B : Type*} [Ring B] [Algebra R B]
    (f : Module.End R B) : B[X] →ₗ[R] B[X] where
  toFun p := p.sum fun n b ↦ Polynomial.monomial n (f b)
  map_add' p q :=
    Polynomial.sum_add_index p q (fun n b ↦ Polynomial.monomial n (f b))
      (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])
  map_smul' r p := by
    rw [Polynomial.sum_smul_index' p r _ (fun _ ↦ by simp), RingHom.id_apply, Polynomial.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_smul]

private theorem coeff_mapCoeffsLinear {B : Type*} [Ring B] [Algebra R B]
    (f : Module.End R B) (p : B[X]) (n : ℕ) :
    (mapCoeffsLinear R f p).coeff n = f (p.coeff n) := by
  classical
  change (p.sum fun b a ↦ Polynomial.monomial b (f a)).coeff n = f (p.coeff n)
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

private theorem mapCoeffsLinear_mul_of_derivation {B : Type*} [Ring B] [Algebra R B]
    (D : TauCeti.derivationLieAlgebra R B) (p q : B[X]) :
    mapCoeffsLinear R (D : Module.End R B) (p * q) =
      mapCoeffsLinear R (D : Module.End R B) p * q +
        p * mapCoeffsLinear R (D : Module.End R B) q := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, coeff_mapCoeffsLinear, map_sum,
    TauCeti.derivationLieAlgebra.leibniz, Finset.sum_add_distrib]

private theorem mapCoeffsLinear_ad_mem_reesAlgebra (x : L) (p : reesAlgebra R L) :
    mapCoeffsLinear R
        (LieAlgebra.ad R (_root_.UniversalEnvelopingAlgebra R L)
          (_root_.UniversalEnvelopingAlgebra.ι R x))
        (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)) ∈
      reesAlgebra R L := by
  rw [TauCeti.mem_coeffSubalgebra_iff]
  intro n
  rw [coeff_mapCoeffsLinear, LieAlgebra.ad_apply]
  have hp : (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff n ∈
      pbwFiltrationPrevious R L (n + 1) := by
    rw [pbwFiltrationPrevious_succ]
    exact TauCeti.mem_coeffSubalgebra_iff.mp p.property n
  have hlie := lie_ι_mem_pbwFiltrationPrevious R L x hp
  rwa [pbwFiltrationPrevious_succ] at hlie

private noncomputable def reesAdjointEnd (x : L) : Module.End R (reesAlgebra R L) :=
  LinearMap.codRestrict (reesAlgebra R L).toSubmodule
    ((mapCoeffsLinear R
        (LieAlgebra.ad R (_root_.UniversalEnvelopingAlgebra R L)
          (_root_.UniversalEnvelopingAlgebra.ι R x))).comp
      (reesAlgebra R L).val.toLinearMap)
    (mapCoeffsLinear_ad_mem_reesAlgebra R L x)

private theorem coe_reesAdjointEnd (x : L) (p : reesAlgebra R L) :
    (reesAdjointEnd R L x p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)) =
      mapCoeffsLinear R
        (LieAlgebra.ad R (_root_.UniversalEnvelopingAlgebra R L)
          (_root_.UniversalEnvelopingAlgebra.ι R x))
        (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)) :=
  (rfl)

private theorem coe_reesAdjointEnd_coeff (x : L) (p : reesAlgebra R L) (n : ℕ) :
    (reesAdjointEnd R L x p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff n =
      ⁅_root_.UniversalEnvelopingAlgebra.ι R x,
        (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff n⁆ := by
  rw [coe_reesAdjointEnd, coeff_mapCoeffsLinear, LieAlgebra.ad_apply]

/-- The coefficientwise PBW Rees adjoint derivation action
`L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (reesAlgebra R L)` extending the inner adjoint action
`u ↦ ⁅ι x, u⁆` on `UniversalEnvelopingAlgebra R L` degree by degree in the Rees parameter. -/
noncomputable def reesAdjointAction :
    L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (reesAlgebra R L) where
  toFun x :=
    ⟨reesAdjointEnd R L x, TauCeti.mem_derivationLieAlgebra.mpr fun p q ↦ by
      apply Subtype.ext
      have hmul := mapCoeffsLinear_mul_of_derivation R
        (TauCeti.innerDerivation R (_root_.UniversalEnvelopingAlgebra.ι R x))
        (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L))
        (q : Polynomial (_root_.UniversalEnvelopingAlgebra R L))
      rw [TauCeti.coe_innerDerivation] at hmul
      simpa only [Subalgebra.coe_add, Subalgebra.coe_mul, coe_reesAdjointEnd] using hmul⟩
  map_add' x y := by
    apply TauCeti.derivationLieAlgebra.ext
    intro p
    apply Subtype.ext
    ext n
    simp [coe_reesAdjointEnd_coeff, add_lie]
  map_smul' r x := by
    apply TauCeti.derivationLieAlgebra.ext
    intro p
    apply Subtype.ext
    ext n
    simp [coe_reesAdjointEnd_coeff]
  map_lie' {x y} := by
    apply TauCeti.derivationLieAlgebra.ext
    intro p
    apply Subtype.ext
    ext n
    have hjac := leibniz_lie (_root_.UniversalEnvelopingAlgebra.ι R x)
      (_root_.UniversalEnvelopingAlgebra.ι R y)
      ((p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff n)
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp, Subalgebra.coe_sub, Polynomial.coeff_sub,
      coe_reesAdjointEnd_coeff, LieHom.map_lie]
    exact eq_sub_of_add_eq hjac.symm

/-- Coefficientwise evaluation of `reesAdjointAction R L`: the `n`-th polynomial coefficient of
`(reesAdjointAction R L x) p` is `⁅ι x, p.coeff n⁆`. -/
@[simp, grind =]
theorem coe_reesAdjointAction_coeff (x : L) (p : reesAlgebra R L) (n : ℕ) :
    (((reesAdjointAction R L x : Module.End R (reesAlgebra R L)) p : reesAlgebra R L) :
        Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff n =
      ⁅_root_.UniversalEnvelopingAlgebra.ι R x,
        (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff n⁆ :=
  coe_reesAdjointEnd_coeff R L x p n

/-- The PBW Rees adjoint derivation action annihilates `reesParameter R L`. -/
@[simp, grind =]
theorem reesAdjointAction_reesParameter (x : L) :
    (reesAdjointAction R L x : Module.End R (reesAlgebra R L)) (reesParameter R L) = 0 := by
  apply Subtype.ext
  ext n
  rw [coe_reesAdjointAction_coeff, TauCeti.coeffSubalgebra.coe_X, Polynomial.coeff_X,
    ZeroMemClass.coe_zero, Polynomial.coeff_zero]
  split_ifs
  · rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self]
  · exact lie_zero _

/-- The PBW Rees adjoint derivation action is `L`-equivariant on `reesGenerator R L`. -/
@[simp, grind =]
theorem reesAdjointAction_reesGenerator (x y : L) :
    (reesAdjointAction R L x : Module.End R (reesAlgebra R L)) (reesGenerator R L y) =
      reesGenerator R L ⁅x, y⁆ := by
  apply Subtype.ext
  ext n
  rw [coe_reesAdjointAction_coeff, coe_reesGenerator, coe_reesGenerator,
    Polynomial.coeff_monomial, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact (_root_.UniversalEnvelopingAlgebra.ι R).map_lie x y |>.symm
  · exact lie_zero _

/-- Unconditional PBW Rees quantum momentum theorem: for any Lie `R`-algebra `L`, the linear Rees
generator map `reesGenerator R L : L →ₗ[R] reesAlgebra R L` is a `reesParameter R L`-scaled
quantum momentum map for `reesAdjointAction R L`. -/
theorem isElementScaledQuantumMomentumMap_reesGenerator :
    (reesGenerator R L).IsElementScaledQuantumMomentumMap
      (reesAdjointAction R L) (reesParameter R L) := by
  refine LinearMap.isElementScaledQuantumMomentumMap_iff.mpr
    ⟨reesGenerator_mul_sub_mul R L, fun x p ↦ ?_⟩
  apply Subtype.ext
  ext n
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, coe_reesGenerator,
    TauCeti.coeffSubalgebra.coe_X, Polynomial.coeff_sub]
  cases n with
  | zero =>
    simp [Polynomial.mul_coeff_zero, Polynomial.coeff_monomial]
  | succ m =>
    have hleft :
        (Polynomial.monomial 1 (_root_.UniversalEnvelopingAlgebra.ι R x) *
            (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L))).coeff (m + 1) =
          _root_.UniversalEnvelopingAlgebra.ι R x *
            (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff m := by
      rw [← Polynomial.C_mul_X_eq_monomial, mul_assoc, Polynomial.X_mul, ← mul_assoc,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
    have hright :
        ((p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)) *
            Polynomial.monomial 1 (_root_.UniversalEnvelopingAlgebra.ι R x)).coeff (m + 1) =
          (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).coeff m *
            _root_.UniversalEnvelopingAlgebra.ι R x := by
      rw [← Polynomial.C_mul_X_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C]
    rw [hleft, hright, Polynomial.X_mul, Polynomial.coeff_mul_X, coe_reesAdjointAction_coeff,
      LieRing.of_associative_ring_bracket]

end ReesQuantumMomentum

section ReesSemiclassicalSpecialization

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]

/-- For a Lie algebra `L` free as an `R`-module, `reesSpecializationZero R L` is a central-regular
quantization of `SymmetricAlgebra R L` with deformation parameter `reesParameter R L`. -/
theorem isCentralRegularQuantization_reesSpecializationZero :
    (reesSpecializationZero R L).IsCentralRegularQuantization (reesParameter R L) :=
  ⟨reesParameter_mem_center R L, reesParameter_mul_injective R L,
    reesSpecializationZero_surjective R L, ker_reesSpecializationZero R L⟩

variable {R L} in
/-- Uniqueness of the PBW zero specialization: any `R`-algebra homomorphism
`π : reesAlgebra R L →ₐ[R] SymmetricAlgebra R L` sending `reesParameter R L` to `0` and
`reesGenerator R L x` to `SymmetricAlgebra.ι R L x` equals `reesSpecializationZero R L`. -/
theorem eq_reesSpecializationZero_of_apply
    {π : reesAlgebra R L →ₐ[R] SymmetricAlgebra R L}
    (ht : π (reesParameter R L) = 0)
    (hj : ∀ x : L, π (reesGenerator R L x) = SymmetricAlgebra.ι R L x) :
    π = reesSpecializationZero R L := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_reesParameter_union_range_reesGenerator R L)
  rintro p (hp | ⟨x, rfl⟩)
  · obtain rfl := Set.mem_singleton_iff.mp hp
    rw [ht, reesSpecializationZero_reesParameter]
  · rw [hj x, reesSpecializationZero_reesGenerator]

/-- The semiclassical composite `(reesSpecializationZero R L).toLinearMap ∘ₗ reesGenerator R L`
coincides with the canonical symmetric-algebra inclusion `SymmetricAlgebra.ι R L`. -/
@[simp, grind =]
theorem reesSpecializationZero_comp_reesGenerator :
    (reesSpecializationZero R L).toLinearMap ∘ₗ reesGenerator R L = SymmetricAlgebra.ι R L := by
  ext x
  exact reesSpecializationZero_reesGenerator R L x

/-- PBW deformation quantization recovery of the Lie-Poisson bracket: for `L` free over `R`, the
Dirac-Poisson semiclassical bracket of `reesSpecializationZero R L` coincides with
`SymmetricAlgebra.liePoissonBracket R L`. -/
@[simp, grind =]
theorem semiclassicalPoissonBracket_reesSpecializationZero_eq_liePoissonBracket :
    (isCentralRegularQuantization_reesSpecializationZero R L).semiclassicalPoissonBracket =
      SymmetricAlgebra.liePoissonBracket R L := by
  let hπ := isCentralRegularQuantization_reesSpecializationZero R L
  have hcom := hπ.isClassicalComomentumMap_semiclassical
    (reesAdjointAction_reesParameter R L) (isElementScaledQuantumMomentumMap_reesGenerator R L)
  rw [reesSpecializationZero_comp_reesGenerator R L] at hcom
  exact SymmetricAlgebra.eq_liePoissonBracket_of_ι_ι
    hπ.isPoissonBracket_semiclassicalPoissonBracket hcom.apply_apply_eq_map_lie

/-- Under PBW zero specialization, the descended derivation action of `reesAdjointAction R L`
coincides with the adjoint derivation action `TauCeti.SymmetricAlgebra.lieModuleDerivation R L L`
on `SymmetricAlgebra R L`. -/
@[simp, grind =]
theorem semiclassicalAction_reesSpecializationZero_eq_lieModuleDerivation :
    (isCentralRegularQuantization_reesSpecializationZero R L).semiclassicalAction
        (reesAdjointAction R L) (reesAdjointAction_reesParameter R L) =
      TauCeti.SymmetricAlgebra.lieModuleDerivation R L L := by
  have hcom :=
    (isCentralRegularQuantization_reesSpecializationZero R L).isClassicalComomentumMap_semiclassical
      (reesAdjointAction_reesParameter R L) (isElementScaledQuantumMomentumMap_reesGenerator R L)
  rw [reesSpecializationZero_comp_reesGenerator R L,
    semiclassicalPoissonBracket_reesSpecializationZero_eq_liePoissonBracket R L] at hcom
  exact LieHom.ext fun x ↦ Derivation.ext fun f ↦ by
    rw [← hcom.apply_eq_action x f,
      (SymmetricAlgebra.isClassicalComomentumMap_ι (R := R) (L := L)).apply_eq_action x f]

end ReesSemiclassicalSpecialization

section HeisenbergWitnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Non-vacuity witness over any nontrivial commutative ring `R`: on the rank-`3` free Heisenberg
Lie algebra `TauCeti.heisenberg R`, the PBW zero specialization
`reesSpecializationZero R (TauCeti.heisenberg R)` is a central-regular quantization with a
**nonzero** Dirac-Poisson semiclassical bracket. -/
theorem semiclassicalPoissonBracket_heisenberg_ne_zero :
    (isCentralRegularQuantization_reesSpecializationZero R
      (TauCeti.heisenberg R)).semiclassicalPoissonBracket ≠ 0 := by
  rw [semiclassicalPoissonBracket_reesSpecializationZero_eq_liePoissonBracket]
  exact SymmetricAlgebra.liePoissonBracket_heisenberg_ne_zero R

/-- Non-tautology witness over any nontrivial commutative ring `R`: the identity algebra
endomorphism on `SymmetricAlgebra R (TauCeti.heisenberg R)` is **not** a central-regular
quantization at parameter `1`, since `RingHom.ker id = ⊥ ≠ ⊤ = Ideal.span {1}`. -/
theorem not_isCentralRegularQuantization_id_one_heisenberg :
    ¬ (AlgHom.id R (SymmetricAlgebra R (TauCeti.heisenberg R))).IsCentralRegularQuantization 1 := by
  intro h
  have h0 := h.map_param_eq_zero
  exact one_ne_zero h0

/-- Non-tautology witness over any nontrivial commutative ring `R`: the zero linear map into
`reesAlgebra R (TauCeti.heisenberg R)` is **not** a `reesParameter`-scaled quantum momentum map
for `reesAdjointAction R (TauCeti.heisenberg R)`. -/
theorem not_isElementScaledQuantumMomentumMap_zero_heisenberg :
    ¬ LinearMap.IsElementScaledQuantumMomentumMap
        (0 : TauCeti.heisenberg R →ₗ[R] reesAlgebra R (TauCeti.heisenberg R))
        (reesAdjointAction R (TauCeti.heisenberg R))
        (reesParameter R (TauCeti.heisenberg R)) := by
  intro h
  have hX := h.mul_sub_mul_eq (TauCeti.heisenbergX R)
    (reesGenerator R (TauCeti.heisenberg R) (TauCeti.heisenbergY R))
  simp only [LinearMap.zero_apply, zero_mul, mul_zero, sub_self, reesAdjointAction_reesGenerator,
    TauCeti.lie_heisenbergX_heisenbergY] at hX
  have hZ : reesGenerator R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R) = 0 :=
    reesParameter_mul_injective R (TauCeti.heisenberg R) (by simpa using hX.symm)
  have hspec := congrArg (reesSpecializationZero R (TauCeti.heisenberg R)) hZ
  rw [reesSpecializationZero_reesGenerator, map_zero, ← TauCeti.lie_heisenbergX_heisenbergY,
    ← SymmetricAlgebra.liePoissonBracket_ι_ι] at hspec
  exact SymmetricAlgebra.liePoissonBracket_heisenbergX_heisenbergY_ne_zero R hspec

end HeisenbergWitnesses

end TauCeti.UniversalEnvelopingAlgebra

end
