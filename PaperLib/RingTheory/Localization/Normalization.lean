module

public import TauCeti.RingTheory.Conductor
public import TauCeti.RingTheory.Node.Normalization

import Mathlib.RingTheory.Int.Basic
import TauCeti.RingTheory.Node.Conductor

/-!
# Relative Integral Closure, Stein Factorization, Normalization, and Conductor

This module develops Stein factorization through relative integral closures together with the
normalization, $\delta$-invariant, and conductor ideal of a commutative ring inside its total ring
of fractions:

1. **Stein factorization and relative integral closure**: Every $R$-algebra homomorphism
   $\varphi : B \toₐ[R] A$ from an integral $R$-algebra $B$ factors uniquely through
   $\mathrm{integralClosure}(R, A)$ (`AlgHom.codRestrictIntegralClosure`,
   `AlgHom.codRestrictIntegralClosureEquiv`). We establish elementwise idempotence of integral
   closure, characterizations of `IsIntegrallyClosedIn` and `Algebra.IsIntegral`
   (`AlgEquiv.integralClosureOfIsIntegral`), and non-integrality of polynomial algebras over
   nontrivial base rings (`Polynomial.not_isIntegral_algebra`).
2. **Normalization and the $\delta$-invariant**: For a commutative ring $A$, we model $A$ and its
   normalization $\widetilde{A} = \mathrm{integralClosure}(A, \mathrm{FractionRing}\,A)$ as
   $A$-submodules of $\mathrm{FractionRing}\,A$ (`Ring.algebraRangeSubmodule`,
   `Ring.normalizationSubmodule`), form $\widetilde{A}/A$ (`Ring.NormalizationQuotient`), and define
   the $\mathbb{N}_\infty$-valued $\delta$-invariant `Ring.deltaInvariant`, proving the
   unconditional equivalence `Ring.deltaInvariant_eq_zero_iff_isIntegrallyClosed` and finite-length
   guarded `ENat.toNat` compatibility lemmas.
3. **Conductor ideal and multiplicity**: Bridging to `TauCeti.Algebra.conductor`, we define
   `Ring.conductorIdeal`, identify it with $\mathrm{Ann}_A(\widetilde{A}/A)$ and
   $(A :_A \widetilde{A})$, prove `Ring.conductorIdeal_eq_top_iff_isIntegrallyClosed`, identify
   `Ring.conductorSubmodule` with `Ring.conductorIdealNormalization`, and define
   `Ring.NormalizationConductorQuotient` and `Ring.conductorMultiplicity`, separated on $\mathbb{Z}$
   and `TauCeti.NodeAlgebra ℚ 0`.

## Main declarations

* `AlgHom.codRestrictIntegralClosure`, `AlgHom.codRestrictIntegralClosureEquiv`,
  `AlgEquiv.integralClosureOfIsIntegral`
* `Ring.algebraRangeSubmodule`, `Ring.normalizationSubmodule`, `Ring.NormalizationQuotient`,
  `Ring.mkNormalizationQuotient`, `Ring.normalizationSubmoduleQuotEquiv`
* `Ring.deltaInvariant`, `Ring.deltaInvariant_eq_zero_iff_isIntegrallyClosed`
* `Ring.conductorIdeal`, `Ring.conductorSubmodule`, `Ring.conductorSubmoduleAsIdeal`,
  `Ring.conductorIdealNormalization`, `Ring.NormalizationConductorQuotient`,
  `Ring.conductorMultiplicity`
-/

@[expose] public section

namespace Subalgebra

section Semiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- For an $R$-subalgebra $S$ of $A$, `Subalgebra.val : S →ₐ[R] A` is injective. -/
theorem val_injective (S : Subalgebra R A) : Function.Injective S.val := Subtype.val_injective

/-- Post-composition with `S.val : S →ₐ[R] A` is injective on `B →ₐ[R] S`. -/
theorem val_comp_injective (S : Subalgebra R A) :
    Function.Injective (S.val.comp : (B →ₐ[R] S) → (B →ₐ[R] A)) :=
  fun _ _ h ↦ AlgHom.ext fun b ↦ Subtype.ext (AlgHom.congr_fun h b)

end Semiring

section CommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable (R A) in
/-- `integralClosure R A = ⊥` iff every $R$-integral element of $A$ lies in the range of
`algebraMap R A`. -/
theorem integralClosure_eq_bot_iff_mem_range :
    integralClosure R A = ⊥ ↔ ∀ a : A, IsIntegral R a → a ∈ Set.range (algebraMap R A) := by
  simp only [eq_bot_iff, le_iff_mem_imp_mem, mem_integralClosure_iff, Algebra.mem_bot]

variable (R A) in
/-- `integralClosure R A = ⊥` iff every $R$-integral element of $A$ is the image of some $r : R$. -/
theorem integralClosure_eq_bot_iff_exists :
    integralClosure R A = ⊥ ↔ ∀ a : A, IsIntegral R a → ∃ r : R, algebraMap R A r = a := by
  simp only [integralClosure_eq_bot_iff_mem_range, Set.mem_range]

variable (R A) in
/-- If $R$ is integrally closed in $A$, then `integralClosure R A = ⊥` without domain or
torsion-freeness assumptions. -/
theorem integralClosure_eq_bot_of_isIntegrallyClosedIn [IsIntegrallyClosedIn R A] :
    integralClosure R A = ⊥ :=
  (IsIntegrallyClosedIn.integralClosure_eq_bot_iff A
    (IsIntegralClosure.algebraMap_injective R R A)).mpr ‹_›

variable (R A) in
/-- Composing `(integralClosure R A).val` with `algebraMap R (integralClosure R A)` recovers
`algebraMap R A`. -/
theorem integralClosure_val_comp_algebraMap :
    (integralClosure R A).val.toRingHom.comp (algebraMap R (integralClosure R A)) =
      algebraMap R A := by
  ext r; rfl

variable (R A) in
/-- Composing `(integralClosure R A).val` with `Algebra.ofId R (integralClosure R A)` recovers
`Algebra.ofId R A`. -/
theorem integralClosure_val_comp_ofId :
    (integralClosure R A).val.comp (Algebra.ofId R (integralClosure R A)) = Algebra.ofId R A := by
  ext

@[simp, grind =] theorem integralClosure_val_algebraMap (r : R) :
    (integralClosure R A).val (algebraMap R (integralClosure R A) r) = algebraMap R A r := rfl

/-- Idempotence of relative integral closure: every $a \in A$ integral over `integralClosure R A`
lies in `integralClosure R A`. -/
theorem mem_integralClosure_of_isIntegral_integralClosure {a : A}
    (ha : IsIntegral (integralClosure R A) a) : a ∈ integralClosure R A :=
  (mem_integralClosure_iff R A).mpr (isIntegral_trans (A := integralClosure R A) a ha)

/-- $a \in A$ is integral over `integralClosure R A` iff $a \in \mathrm{integralClosure}(R, A)$. -/
theorem isIntegral_integralClosure_iff_mem {a : A} :
    IsIntegral (integralClosure R A) a ↔ a ∈ integralClosure R A :=
  ⟨mem_integralClosure_of_isIntegral_integralClosure, fun ha ↦
    IsIntegralClosure.isIntegral_iff.mpr ⟨(⟨a, ha⟩ : integralClosure R A), rfl⟩⟩

@[simp] theorem isIntegral_integralClosure_iff {a : A} :
    IsIntegral (integralClosure R A) a ↔ IsIntegral R a := by
  rw [isIntegral_integralClosure_iff_mem, mem_integralClosure_iff]

variable (R A) in
/-- `(integralClosure R A).val` is surjective iff `Algebra.IsIntegral R A`. -/
theorem surjective_val_integralClosure_iff :
    Function.Surjective (integralClosure R A).val ↔ Algebra.IsIntegral R A := by
  rw [← AlgHom.range_eq_top, Subalgebra.range_val, integralClosure_eq_top_iff]

variable (R A) in
/-- `(integralClosure R A).val` is bijective iff `Algebra.IsIntegral R A`. -/
theorem bijective_val_integralClosure_iff :
    Function.Bijective (integralClosure R A).val ↔ Algebra.IsIntegral R A := by
  rw [Function.Bijective, and_iff_right (val_injective (integralClosure R A)),
    surjective_val_integralClosure_iff]

end CommRing

end Subalgebra

/-- $R$ is integrally closed in $A$ iff `algebraMap R A` is injective and
`integralClosure R A = ⊥`. -/
theorem IsIntegrallyClosedIn.iff_integralClosure_eq_bot (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] :
    IsIntegrallyClosedIn R A ↔
      Function.Injective (algebraMap R A) ∧ integralClosure R A = ⊥ := by
  rw [isIntegrallyClosedIn_iff, Subalgebra.integralClosure_eq_bot_iff_exists]

/-- The structure homomorphism `algebraMap R (integralClosure R A)` is integral. -/
theorem RingHom.isIntegral_algebraMap_integralClosure (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] : (algebraMap R (integralClosure R A)).IsIntegral :=
  algebraMap_isIntegral_iff.mpr inferInstance

namespace AlgHom

variable {R A B C S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C] [CommRing S] [Algebra R S]

/-- Any $R$-algebra homomorphism $\varphi : B \toₐ[R] A$ from an integral $R$-algebra $B$ lands in
`integralClosure R A`. -/
theorem apply_mem_integralClosure [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) (b : B) :
    φ b ∈ integralClosure R A :=
  (mem_integralClosure_iff R A).mpr ((Algebra.IsIntegral.isIntegral (R := R) b).map φ)

/-- The range of $\varphi : B \toₐ[R] A$ for integral $B$ is contained in `integralClosure R A`. -/
theorem range_le_integralClosure [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) :
    φ.range ≤ integralClosure R A := by rintro _ ⟨b, rfl⟩; exact φ.apply_mem_integralClosure b

/-- Canonical Stein factorization lift restricting $\varphi : B \toₐ[R] A$ in codomain to
`integralClosure R A` when $B$ is integral over $R$. -/
def codRestrictIntegralClosure [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) :
    B →ₐ[R] integralClosure R A :=
  φ.codRestrict (integralClosure R A) φ.apply_mem_integralClosure

theorem codRestrictIntegralClosure_def [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) :
    φ.codRestrictIntegralClosure =
      φ.codRestrict (integralClosure R A) φ.apply_mem_integralClosure := rfl

@[simp, grind =]
theorem coe_codRestrictIntegralClosure_apply [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) (b : B) :
    (φ.codRestrictIntegralClosure b : A) = φ b := rfl

@[simp, grind =]
theorem val_comp_codRestrictIntegralClosure [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) :
    (integralClosure R A).val.comp φ.codRestrictIntegralClosure = φ := by ext; rfl

@[simp, grind =]
theorem injective_codRestrictIntegralClosure [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) :
    Function.Injective φ.codRestrictIntegralClosure ↔ Function.Injective φ :=
  ⟨fun h _ _ hxy ↦ h (Subtype.ext hxy), fun h _ _ hxy ↦ h (congrArg Subtype.val hxy)⟩

/-- Post-composition with `(integralClosure R A).val` is injective on
`B →ₐ[R] integralClosure R A`. -/
theorem val_comp_injective :
    Function.Injective
      ((integralClosure R A).val.comp : (B →ₐ[R] integralClosure R A) → (B →ₐ[R] A)) :=
  Subalgebra.val_comp_injective (integralClosure R A)

/-- Uniqueness of the Stein factorization lift into `integralClosure R A`. -/
theorem eq_codRestrictIntegralClosure_of_val_comp_eq [Algebra.IsIntegral R B]
    {φ : B →ₐ[R] A} {ψ : B →ₐ[R] integralClosure R A}
    (h : (integralClosure R A).val.comp ψ = φ) : ψ = φ.codRestrictIntegralClosure :=
  val_comp_injective (h.trans (val_comp_codRestrictIntegralClosure φ).symm)

/-- Universal property of Stein factorization: every $\varphi : B \toₐ[R] A$ from an integral
$R$-algebra $B$ factors uniquely through `integralClosure R A`. -/
theorem existsUnique_factor_integralClosure [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) :
    ∃! ψ : B →ₐ[R] integralClosure R A, (integralClosure R A).val.comp ψ = φ :=
  ⟨φ.codRestrictIntegralClosure, φ.val_comp_codRestrictIntegralClosure,
    fun _ h ↦ eq_codRestrictIntegralClosure_of_val_comp_eq h⟩

@[simp, grind =]
theorem codRestrictIntegralClosure_comp [Algebra.IsIntegral R B] [Algebra.IsIntegral R C]
    (φ : B →ₐ[R] A) (ψ : C →ₐ[R] B) :
    (φ.comp ψ).codRestrictIntegralClosure = φ.codRestrictIntegralClosure.comp ψ := by ext; rfl

@[simp, grind =] theorem mapIntegralClosure_comp_codRestrictIntegralClosure [Algebra.IsIntegral R B]
    (f : A →ₐ[R] S) (φ : B →ₐ[R] A) :
    f.mapIntegralClosure.comp φ.codRestrictIntegralClosure =
      (f.comp φ).codRestrictIntegralClosure := by ext; rfl

variable (R A B) in
/-- Canonical equivalence `(B →ₐ[R] integralClosure R A) ≃ (B →ₐ[R] A)` for an integral $R$-algebra
$B$. -/
def codRestrictIntegralClosureEquiv [Algebra.IsIntegral R B] :
    (B →ₐ[R] integralClosure R A) ≃ (B →ₐ[R] A) where
  toFun ψ := (integralClosure R A).val.comp ψ
  invFun φ := φ.codRestrictIntegralClosure
  left_inv _ := (eq_codRestrictIntegralClosure_of_val_comp_eq rfl).symm
  right_inv φ := φ.val_comp_codRestrictIntegralClosure

variable (R A B) in
theorem codRestrictIntegralClosureEquiv_def [Algebra.IsIntegral R B] :
    (codRestrictIntegralClosureEquiv R A B :
      (B →ₐ[R] integralClosure R A) → (B →ₐ[R] A)) = (integralClosure R A).val.comp := rfl

@[simp, grind =] theorem codRestrictIntegralClosureEquiv_apply [Algebra.IsIntegral R B]
    (ψ : B →ₐ[R] integralClosure R A) :
    codRestrictIntegralClosureEquiv R A B ψ = (integralClosure R A).val.comp ψ := rfl

@[simp, grind =]
theorem codRestrictIntegralClosureEquiv_symm_apply [Algebra.IsIntegral R B] (φ : B →ₐ[R] A) :
    (codRestrictIntegralClosureEquiv R A B).symm φ = φ.codRestrictIntegralClosure := rfl

end AlgHom

namespace AlgEquiv

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable (R A) in
/-- Canonical $R$-algebra isomorphism `integralClosure R A ≃ₐ[R] A` when $A$ is integral over
$R$. -/
def integralClosureOfIsIntegral [Algebra.IsIntegral R A] : integralClosure R A ≃ₐ[R] A :=
  AlgEquiv.ofAlgHom (integralClosure R A).val (AlgHom.id R A).codRestrictIntegralClosure
    (AlgHom.val_comp_codRestrictIntegralClosure (AlgHom.id R A))
    (AlgHom.val_comp_injective
      (by rw [← AlgHom.comp_assoc, AlgHom.val_comp_codRestrictIntegralClosure]; rfl))

variable (R A) in
theorem integralClosureOfIsIntegral_def [Algebra.IsIntegral R A] :
    (integralClosureOfIsIntegral R A).toAlgHom = (integralClosure R A).val := rfl

@[simp, grind =]
theorem integralClosureOfIsIntegral_apply [Algebra.IsIntegral R A] (x : integralClosure R A) :
    integralClosureOfIsIntegral R A x = (x : A) := rfl

@[simp, grind =] theorem integralClosureOfIsIntegral_symm_apply [Algebra.IsIntegral R A] (a : A) :
    (integralClosureOfIsIntegral R A).symm a = (AlgHom.id R A).codRestrictIntegralClosure a := rfl

end AlgEquiv

namespace Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring $R$, $X \in R[X]$ is not integral over $R$. -/
theorem not_isIntegral_X : ¬ IsIntegral R (X : R[X]) := by
  rintro ⟨p, hmonic, hp⟩
  rw [← aeval_def, aeval_X_left_apply] at hp
  exact hmonic.ne_zero hp

/-- Over a nontrivial commutative ring $R$, $X \notin \mathrm{integralClosure}(R, R[X])$. -/
theorem X_notMem_integralClosure : (X : R[X]) ∉ integralClosure R R[X] := by
  rw [mem_integralClosure_iff]; exact not_isIntegral_X

variable (R) in
/-- Over a nontrivial commutative ring $R$, `integralClosure R R[X]` is a proper subalgebra. -/
theorem integralClosure_ne_top : integralClosure R R[X] ≠ ⊤ := fun h ↦
  X_notMem_integralClosure (h ▸ Algebra.mem_top)

variable (R) in
/-- Over a nontrivial commutative ring $R$, $R[X]$ is not an integral $R$-algebra. -/
theorem not_isIntegral_algebra : ¬ Algebra.IsIntegral R R[X] := by
  rw [← integralClosure_eq_top_iff]; exact integralClosure_ne_top R

end Polynomial

namespace Int

/-- $\mathbb{Z}$ is integrally closed in itself. -/
theorem isIntegrallyClosedIn_self : IsIntegrallyClosedIn ℤ ℤ := inferInstance

/-- `integralClosure ℤ ℤ = ⊤`. -/
theorem integralClosure_self_eq_top : integralClosure ℤ ℤ = ⊤ :=
  integralClosure_eq_top_iff.mpr inferInstance

/-- `integralClosure ℤ ℤ = ⊥`. -/
theorem integralClosure_self_eq_bot : integralClosure ℤ ℤ = ⊥ :=
  Subalgebra.integralClosure_eq_bot_of_isIntegrallyClosedIn ℤ ℤ

/-- In $\mathbb{Z} \times \mathbb{Z}$, $(1, 0)$ is integral over $\mathbb{Z}$ outside the diagonal,
so `integralClosure ℤ (ℤ × ℤ) ≠ ⊥`. -/
theorem integralClosure_prod_ne_bot : integralClosure ℤ (ℤ × ℤ) ≠ ⊥ := by
  rw [Ne, Subalgebra.integralClosure_eq_bot_iff_exists, not_forall]
  refine ⟨(1, 0), fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := h (Algebra.IsIntegral.isIntegral (1, 0))
  exact one_ne_zero ((congrArg Prod.fst hr).symm.trans (congrArg Prod.snd hr))

/-- Non-tautology witness: $\mathbb{Z}$ is not integrally closed in
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem not_isIntegrallyClosedIn_prod : ¬ IsIntegrallyClosedIn ℤ (ℤ × ℤ) := by
  rw [IsIntegrallyClosedIn.iff_integralClosure_eq_bot]
  exact fun h ↦ integralClosure_prod_ne_bot h.2

end Int

namespace Ring

section NormalizationAndConductor

universe u

variable (A : Type u) [CommRing A]

/-- Image of $A$ inside `FractionRing A` as an $A$-submodule. -/
noncomputable def algebraRangeSubmodule : Submodule A (FractionRing A) :=
  LinearMap.range (Algebra.linearMap A (FractionRing A))

theorem algebraRangeSubmodule_def :
    algebraRangeSubmodule A = LinearMap.range (Algebra.linearMap A (FractionRing A)) := rfl

/-- `Ring.algebraRangeSubmodule A` agrees with `(1 : Submodule A (FractionRing A))`. -/
theorem algebraRangeSubmodule_eq_one :
    algebraRangeSubmodule A = (1 : Submodule A (FractionRing A)) := Submodule.one_eq_range.symm

variable {A} in
@[simp, grind =] theorem mem_algebraRangeSubmodule_iff {x : FractionRing A} :
    x ∈ algebraRangeSubmodule A ↔ x ∈ Set.range (algebraMap A (FractionRing A)) :=
  LinearMap.mem_range

/-- Normalization `integralClosure A (FractionRing A)` viewed as an $A$-submodule of
`FractionRing A`. -/
noncomputable def normalizationSubmodule : Submodule A (FractionRing A) :=
  (integralClosure A (FractionRing A)).toSubmodule

theorem normalizationSubmodule_def :
    normalizationSubmodule A = (integralClosure A (FractionRing A)).toSubmodule := rfl

variable {A} in
@[simp, grind =] theorem mem_normalizationSubmodule_iff {x : FractionRing A} :
    x ∈ normalizationSubmodule A ↔ IsIntegral A x := mem_integralClosure_iff A (FractionRing A)

/-- `Ring.algebraRangeSubmodule A` is contained in `Ring.normalizationSubmodule A`. -/
theorem algebraRangeSubmodule_le_normalizationSubmodule :
    algebraRangeSubmodule A ≤ normalizationSubmodule A := by
  rintro _ ⟨a, rfl⟩; exact isIntegral_algebraMap

/-- `Ring.normalizationSubmodule A = Ring.algebraRangeSubmodule A` iff `IsIntegrallyClosed A`. -/
@[simp, grind =] theorem normalizationSubmodule_eq_algebraRangeSubmodule_iff :
    normalizationSubmodule A = algebraRangeSubmodule A ↔ IsIntegrallyClosed A := by
  rw [le_antisymm_iff, and_iff_left (algebraRangeSubmodule_le_normalizationSubmodule A),
    le_iff_mem_imp_mem, isIntegrallyClosed_iff (FractionRing A)]
  simp only [mem_normalizationSubmodule_iff, mem_algebraRangeSubmodule_iff, Set.mem_range]

/-- The normalization quotient $A$-module $\widetilde{A}/A$. -/
abbrev NormalizationQuotient : Type u :=
  integralClosure A (FractionRing A) ⧸
    LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A)))

/-- Canonical $A$-linear quotient projection onto `Ring.NormalizationQuotient A`. -/
noncomputable def mkNormalizationQuotient :
    integralClosure A (FractionRing A) →ₗ[A] NormalizationQuotient A :=
  Submodule.mkQ (LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))))

theorem mkNormalizationQuotient_def :
    mkNormalizationQuotient A =
      Submodule.mkQ (LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A)))) :=
  rfl

@[simp, grind =] theorem mkNormalizationQuotient_apply (x : integralClosure A (FractionRing A)) :
    mkNormalizationQuotient A x = Submodule.Quotient.mk x := rfl

/-- `Ring.mkNormalizationQuotient A` is surjective. -/
theorem mkNormalizationQuotient_surjective : Function.Surjective (mkNormalizationQuotient A) :=
  Submodule.mkQ_surjective _

@[simp, grind =] theorem ker_mkNormalizationQuotient :
    LinearMap.ker (mkNormalizationQuotient A) =
      LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))) :=
  Submodule.ker_mkQ _

@[simp, grind =]
theorem range_mkNormalizationQuotient : LinearMap.range (mkNormalizationQuotient A) = ⊤ :=
  Submodule.range_mkQ _

@[grind =] theorem mkNormalizationQuotient_eq_zero_iff (x : integralClosure A (FractionRing A)) :
    mkNormalizationQuotient A x = 0 ↔
      x ∈ LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))) := by
  rw [mkNormalizationQuotient_apply, Submodule.Quotient.mk_eq_zero]

/-- Pulling back `Ring.algebraRangeSubmodule A` along `(Ring.normalizationSubmodule A).subtype`
yields the range of `Algebra.linearMap A (integralClosure A (FractionRing A))`. -/
theorem comap_algebraRangeSubmodule_eq_range :
    (algebraRangeSubmodule A).comap (normalizationSubmodule A).subtype =
      LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))) := by
  ext ⟨x, hx⟩
  simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_algebraRangeSubmodule_iff,
    Set.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩⟩

/-- Canonical $A$-linear equivalence between the submodule subquotient of
`Ring.normalizationSubmodule A` and `Ring.NormalizationQuotient A`. -/
noncomputable def normalizationSubmoduleQuotEquiv :
    (normalizationSubmodule A ⧸
      (algebraRangeSubmodule A).comap (normalizationSubmodule A).subtype) ≃ₗ[A]
      NormalizationQuotient A :=
  Submodule.quotEquivOfEq _ _ (comap_algebraRangeSubmodule_eq_range A)

theorem normalizationSubmoduleQuotEquiv_def :
    normalizationSubmoduleQuotEquiv A =
      Submodule.quotEquivOfEq _ _ (comap_algebraRangeSubmodule_eq_range A) := rfl

@[simp, grind =] theorem normalizationSubmoduleQuotEquiv_mk (x : normalizationSubmodule A) :
    normalizationSubmoduleQuotEquiv A (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

@[simp, grind =]
theorem normalizationSubmoduleQuotEquiv_symm_mk (x : integralClosure A (FractionRing A)) :
    (normalizationSubmoduleQuotEquiv A).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := rfl

/-- Unconditional characterization: `Ring.NormalizationQuotient A` is a subsingleton iff
`IsIntegrallyClosed A`. -/
theorem subsingleton_normalizationQuotient_iff :
    Subsingleton (NormalizationQuotient A) ↔ IsIntegrallyClosed A := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff, isIntegrallyClosed_iff (FractionRing A)]
  refine ⟨fun h x hx ↦ ?_, fun h ⟨x, hx⟩ _ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h (Submodule.mem_top : (⟨x, hx⟩ : integralClosure A (FractionRing A)) ∈ ⊤)
    exact ⟨a, congrArg Subtype.val ha⟩
  · obtain ⟨a, ha⟩ := h hx; exact ⟨a, Subtype.ext ha⟩

/-- If $A$ is integrally closed, `Ring.NormalizationQuotient A` is a subsingleton. -/
theorem subsingleton_normalizationQuotient [IsIntegrallyClosed A] :
    Subsingleton (NormalizationQuotient A) :=
  (subsingleton_normalizationQuotient_iff A).mpr ‹_›

/-- The $\delta$-invariant $\delta(A) = \ell_A(\widetilde{A}/A) \in \mathbb{N}_\infty$ of a
commutative ring $A$. -/
noncomputable def deltaInvariant : ℕ∞ := Module.length A (NormalizationQuotient A)

theorem deltaInvariant_def : deltaInvariant A = Module.length A (NormalizationQuotient A) := rfl

@[grind =] theorem deltaInvariant_ne_top_iff :
    deltaInvariant A ≠ ⊤ ↔ IsFiniteLength A (NormalizationQuotient A) := Module.length_ne_top_iff

/-- `Ring.deltaInvariant A = 0` iff `Ring.NormalizationQuotient A` is a subsingleton. -/
theorem deltaInvariant_eq_zero_iff :
    deltaInvariant A = 0 ↔ Subsingleton (NormalizationQuotient A) := Module.length_eq_zero_iff

/-- Unconditional vanishing criterion: `Ring.deltaInvariant A = 0` iff `IsIntegrallyClosed A`. -/
@[simp, grind =] theorem deltaInvariant_eq_zero_iff_isIntegrallyClosed :
    deltaInvariant A = 0 ↔ IsIntegrallyClosed A :=
  (deltaInvariant_eq_zero_iff A).trans (subsingleton_normalizationQuotient_iff A)

/-- For an integrally closed commutative ring $A$, `Ring.deltaInvariant A = 0`. -/
theorem deltaInvariant_eq_zero_of_isIntegrallyClosed [IsIntegrallyClosed A] :
    deltaInvariant A = 0 := (deltaInvariant_eq_zero_iff_isIntegrallyClosed A).mpr ‹_›

/-- Guarded `ENat.toNat` coercion: when `Ring.NormalizationQuotient A` has finite length,
`((Ring.deltaInvariant A).toNat : ℕ∞) = Ring.deltaInvariant A`. -/
@[simp, norm_cast, grind =]
theorem natCast_toNat_deltaInvariant (hfin : IsFiniteLength A (NormalizationQuotient A)) :
    ((deltaInvariant A).toNat : ℕ∞) = deltaInvariant A :=
  ENat.natCast_toNat ((deltaInvariant_ne_top_iff A).mpr hfin)

/-- Under `IsFiniteLength A (Ring.NormalizationQuotient A)`, `(Ring.deltaInvariant A).toNat = 0`
iff `IsIntegrallyClosed A`. -/
theorem toNat_deltaInvariant_eq_zero_iff (hfin : IsFiniteLength A (NormalizationQuotient A)) :
    (deltaInvariant A).toNat = 0 ↔ IsIntegrallyClosed A := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), natCast_toNat_deltaInvariant A hfin,
    deltaInvariant_eq_zero_iff_isIntegrallyClosed]

/-- The conductor ideal $\mathfrak{c} \subseteq A$ of $A$ in its normalization $\widetilde{A}$,
defined via `TauCeti.Algebra.conductor`. -/
noncomputable def conductorIdeal : Ideal A :=
  TauCeti.Algebra.conductor A (integralClosure A (FractionRing A))

theorem conductorIdeal_def :
    conductorIdeal A = TauCeti.Algebra.conductor A (integralClosure A (FractionRing A)) := rfl

/-- `Ring.conductorIdeal A` equals `Module.annihilator A (Ring.NormalizationQuotient A)`. -/
theorem conductorIdeal_eq_annihilator :
    conductorIdeal A = Module.annihilator A (NormalizationQuotient A) := by
  rw [conductorIdeal_def, TauCeti.Algebra.conductor_eq_annihilator]
  exact (Submodule.quotEquivOfEq _ _ Submodule.one_eq_range).annihilator_eq

@[simp, grind =] theorem mem_conductorIdeal_iff (a : A) :
    a ∈ conductorIdeal A ↔
      ∀ x : integralClosure A (FractionRing A),
        a • x ∈ LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))) := by
  rw [conductorIdeal_eq_annihilator, Module.mem_annihilator, Submodule.Quotient.forall]
  simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

/-- $a \in \mathrm{Ring.conductorIdeal}\,A$ iff
$a \cdot x \in \mathrm{Ring.algebraRangeSubmodule}\,A$ for all
$x \in \mathrm{Ring.normalizationSubmodule}\,A$. -/
theorem mem_conductorIdeal_iff_smul_mem_algebraRangeSubmodule (a : A) :
    a ∈ conductorIdeal A ↔
      ∀ x ∈ normalizationSubmodule A, a • x ∈ algebraRangeSubmodule A := by
  rw [mem_conductorIdeal_iff, ← comap_algebraRangeSubmodule_eq_range]
  exact ⟨fun ha x hx ↦ ha ⟨x, hx⟩, fun ha ⟨x, hx⟩ ↦ ha x hx⟩

/-- `Ring.conductorIdeal A` equals the colon ideal
`(Ring.algebraRangeSubmodule A).colon (Ring.normalizationSubmodule A)`. -/
theorem conductorIdeal_eq_colon :
    conductorIdeal A = (algebraRangeSubmodule A).colon (normalizationSubmodule A) := by
  ext a; rw [mem_conductorIdeal_iff_smul_mem_algebraRangeSubmodule, Submodule.mem_colon]; rfl

/-- `Ring.conductorIdeal A` is the largest ideal of $A$ carrying $\widetilde{A}$ into $A$. -/
theorem le_conductorIdeal_of_smul_mem_range (I : Ideal A)
    (hI : ∀ a ∈ I, ∀ x : integralClosure A (FractionRing A),
      a • x ∈ LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A)))) :
    I ≤ conductorIdeal A :=
  fun a ha ↦ (mem_conductorIdeal_iff A a).mpr (hI a ha)

/-- Unconditional unit-ideal criterion: `Ring.conductorIdeal A = ⊤` iff `IsIntegrallyClosed A`. -/
@[simp, grind =] theorem conductorIdeal_eq_top_iff_isIntegrallyClosed :
    conductorIdeal A = ⊤ ↔ IsIntegrallyClosed A := by
  rw [conductorIdeal_def, TauCeti.Algebra.conductor_eq_top_iff,
    isIntegrallyClosed_iff (FractionRing A)]
  refine ⟨fun h x hx ↦ ?_, fun h ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h ⟨x, hx⟩; exact ⟨a, congrArg Subtype.val ha⟩
  · obtain ⟨a, ha⟩ := h hx; exact ⟨a, Subtype.ext ha⟩

/-- For an integrally closed commutative ring $A$, `Ring.conductorIdeal A = ⊤`. -/
theorem conductorIdeal_eq_top_of_isIntegrallyClosed [IsIntegrallyClosed A] :
    conductorIdeal A = ⊤ := (conductorIdeal_eq_top_iff_isIntegrallyClosed A).mpr ‹_›

/-- Image of `Ring.conductorIdeal A` as an $A$-submodule of `integralClosure A (FractionRing A)`. -/
noncomputable def conductorSubmodule : Submodule A (integralClosure A (FractionRing A)) :=
  Submodule.map (Algebra.linearMap A (integralClosure A (FractionRing A))) (conductorIdeal A)

theorem conductorSubmodule_def :
    conductorSubmodule A =
      Submodule.map (Algebra.linearMap A (integralClosure A (FractionRing A)))
        (conductorIdeal A) := rfl

@[simp, grind =] theorem mem_conductorSubmodule_iff (x : integralClosure A (FractionRing A)) :
    x ∈ conductorSubmodule A ↔
      ∃ c ∈ conductorIdeal A, algebraMap A (integralClosure A (FractionRing A)) c = x :=
  Submodule.mem_map

/-- `Ring.conductorSubmodule A` lies in the range of `Algebra.linearMap A (integralClosure A _)`. -/
theorem conductorSubmodule_le_range_algebraMap :
    conductorSubmodule A ≤
      LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))) := by
  rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩

/-- Scalar multiplication by $c \in \mathrm{Ring.conductorIdeal}\,A$ sends $\widetilde{A}$ into
`Ring.conductorSubmodule A`. -/
theorem smul_mem_conductorSubmodule {c : A} (hc : c ∈ conductorIdeal A)
    (x : integralClosure A (FractionRing A)) : c • x ∈ conductorSubmodule A := by
  obtain ⟨b, hb⟩ := (mem_conductorIdeal_iff A c).mp hc x
  refine ⟨b, (mem_conductorIdeal_iff A b).mpr fun y ↦ ?_, hb⟩
  have hby : b • y = c • (x * y) := by
    rw [Algebra.smul_def, ← Algebra.linearMap_apply, hb, smul_mul_assoc]
  exact hby ▸ (mem_conductorIdeal_iff A c).mp hc (x * y)

/-- `Ring.conductorSubmodule A` is closed under multiplication by elements of $\widetilde{A}$. -/
theorem mul_mem_conductorSubmodule (x : integralClosure A (FractionRing A))
    {y : integralClosure A (FractionRing A)} (hy : y ∈ conductorSubmodule A) :
    x * y ∈ conductorSubmodule A := by
  rcases hy with ⟨c, hc, rfl⟩
  rw [Algebra.linearMap_apply, mul_comm, ← Algebra.smul_def]
  exact smul_mem_conductorSubmodule A hc x

/-- `Ring.conductorSubmodule A = ⊤` iff `IsIntegrallyClosed A`. -/
@[simp, grind =] theorem conductorSubmodule_eq_top_iff_isIntegrallyClosed :
    conductorSubmodule A = ⊤ ↔ IsIntegrallyClosed A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← subsingleton_normalizationQuotient_iff, Submodule.Quotient.subsingleton_iff]
    exact top_unique (h ▸ conductorSubmodule_le_range_algebraMap A)
  · rw [conductorSubmodule_def, (conductorIdeal_eq_top_iff_isIntegrallyClosed A).mpr h,
      Submodule.map_top]
    exact Submodule.Quotient.subsingleton_iff.mp ((subsingleton_normalizationQuotient_iff A).mpr h)

/-- For an integrally closed commutative ring $A$, `Ring.conductorSubmodule A = ⊤`. -/
theorem conductorSubmodule_eq_top_of_isIntegrallyClosed [IsIntegrallyClosed A] :
    conductorSubmodule A = ⊤ := (conductorSubmodule_eq_top_iff_isIntegrallyClosed A).mpr ‹_›

/-- `Ring.conductorSubmodule A` promoted to an ideal of `integralClosure A (FractionRing A)`. -/
noncomputable def conductorSubmoduleAsIdeal : Ideal (integralClosure A (FractionRing A)) where
  carrier := conductorSubmodule A
  add_mem' ha hb := (conductorSubmodule A).add_mem ha hb
  zero_mem' := (conductorSubmodule A).zero_mem
  smul_mem' x {_} hy := mul_mem_conductorSubmodule A x hy

@[simp, grind =]
theorem mem_conductorSubmoduleAsIdeal_iff (x : integralClosure A (FractionRing A)) :
    x ∈ conductorSubmoduleAsIdeal A ↔ x ∈ conductorSubmodule A := Iff.rfl

/-- Extended conductor ideal $\widetilde{\mathfrak{c}} = \mathfrak{c} \cdot \widetilde{A}$ in
`integralClosure A (FractionRing A)`. -/
noncomputable abbrev conductorIdealNormalization : Ideal (integralClosure A (FractionRing A)) :=
  Ideal.map (algebraMap A (integralClosure A (FractionRing A))) (conductorIdeal A)

theorem conductorIdealNormalization_def :
    conductorIdealNormalization A =
      Ideal.map (algebraMap A (integralClosure A (FractionRing A))) (conductorIdeal A) := rfl

variable {A} in
/-- Galois property of `Ring.conductorIdealNormalization` against ideal contraction. -/
theorem conductorIdealNormalization_le_iff {I : Ideal (integralClosure A (FractionRing A))} :
    conductorIdealNormalization A ≤ I ↔
      conductorIdeal A ≤ I.comap (algebraMap A (integralClosure A (FractionRing A))) :=
  Ideal.map_le_iff_le_comap

variable {A} in
/-- Elements of `Ring.conductorIdeal A` map into `Ring.conductorIdealNormalization A`. -/
theorem algebraMap_mem_conductorIdealNormalization {c : A} (hc : c ∈ conductorIdeal A) :
    algebraMap A (integralClosure A (FractionRing A)) c ∈ conductorIdealNormalization A :=
  Ideal.mem_map_of_mem _ hc

/-- Membership in `Ring.conductorIdealNormalization A` coincides with
`Ring.conductorSubmodule A`. -/
@[grind =] theorem mem_conductorIdealNormalization_iff (x : integralClosure A (FractionRing A)) :
    x ∈ conductorIdealNormalization A ↔ x ∈ conductorSubmodule A := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · exact (conductorIdealNormalization_le_iff (I := conductorSubmoduleAsIdeal A)).mpr
      (fun c hc ↦ ⟨c, hc, rfl⟩) hx
  · rintro ⟨c, hc, rfl⟩; exact algebraMap_mem_conductorIdealNormalization hc

/-- `Ring.conductorIdealNormalization A` coincides with `Ring.conductorSubmoduleAsIdeal A`. -/
theorem conductorIdealNormalization_eq_conductorSubmoduleAsIdeal :
    conductorIdealNormalization A = conductorSubmoduleAsIdeal A := by
  ext x; exact mem_conductorIdealNormalization_iff A x

/-- Restricting scalars of `Ring.conductorIdealNormalization A` recovers
`Ring.conductorSubmodule A`. -/
theorem restrictScalars_conductorIdealNormalization :
    (conductorIdealNormalization A).restrictScalars A = conductorSubmodule A := by
  ext x; exact mem_conductorIdealNormalization_iff A x

/-- `Ring.conductorSubmoduleAsIdeal A` is the largest ideal of `integralClosure A (FractionRing A)`
contained in the image of $A$. -/
theorem le_conductorSubmoduleAsIdeal_of_subset_range
    (I : Ideal (integralClosure A (FractionRing A)))
    (hI : (I : Set (integralClosure A (FractionRing A))) ⊆
      Set.range (algebraMap A (integralClosure A (FractionRing A)))) :
    I ≤ conductorSubmoduleAsIdeal A := by
  intro y hy
  obtain ⟨a, rfl⟩ := hI hy
  refine ⟨a, (mem_conductorIdeal_iff A a).mpr fun x ↦ ?_, rfl⟩
  obtain ⟨b, hb⟩ := hI (I.mul_mem_right x hy)
  exact ⟨b, hb.trans (Algebra.smul_def a x).symm⟩

/-- `Ring.conductorIdealNormalization A` is the largest ideal of
`integralClosure A (FractionRing A)` contained in the image of $A$. -/
theorem le_conductorIdealNormalization_of_subset_range
    (I : Ideal (integralClosure A (FractionRing A)))
    (hI : (I : Set (integralClosure A (FractionRing A))) ⊆
      Set.range (algebraMap A (integralClosure A (FractionRing A)))) :
    I ≤ conductorIdealNormalization A :=
  (conductorIdealNormalization_eq_conductorSubmoduleAsIdeal A).symm ▸
    le_conductorSubmoduleAsIdeal_of_subset_range A I hI

/-- `Ring.conductorIdealNormalization A = ⊤` iff `IsIntegrallyClosed A`. -/
theorem conductorIdealNormalization_eq_top_iff_isIntegrallyClosed :
    conductorIdealNormalization A = ⊤ ↔ IsIntegrallyClosed A := by
  rw [← conductorSubmodule_eq_top_iff_isIntegrallyClosed, eq_top_iff, eq_top_iff,
    le_iff_mem_imp_mem, le_iff_mem_imp_mem]
  simp only [Submodule.mem_top, mem_conductorIdealNormalization_iff, forall_const]

/-- For an integrally closed commutative ring $A$, `Ring.conductorIdealNormalization A = ⊤`. -/
theorem conductorIdealNormalization_eq_top_of_isIntegrallyClosed [IsIntegrallyClosed A] :
    conductorIdealNormalization A = ⊤ :=
  (conductorIdealNormalization_eq_top_iff_isIntegrallyClosed A).mpr ‹_›

/-- Normalization conductor quotient $A$-module $\widetilde{A}/\mathfrak{c}$. -/
abbrev NormalizationConductorQuotient : Type u :=
  integralClosure A (FractionRing A) ⧸ conductorSubmodule A

/-- `Ring.NormalizationConductorQuotient A` is a subsingleton iff `IsIntegrallyClosed A`. -/
theorem subsingleton_normalizationConductorQuotient_iff :
    Subsingleton (NormalizationConductorQuotient A) ↔ IsIntegrallyClosed A :=
  Submodule.Quotient.subsingleton_iff.trans (conductorSubmodule_eq_top_iff_isIntegrallyClosed A)

/-- For an integrally closed commutative ring $A$, `Ring.NormalizationConductorQuotient A` is a
subsingleton. -/
theorem subsingleton_normalizationConductorQuotient [IsIntegrallyClosed A] :
    Subsingleton (NormalizationConductorQuotient A) :=
  (subsingleton_normalizationConductorQuotient_iff A).mpr ‹_›

/-- Conductor multiplicity $c(A) = \ell_A(\widetilde{A}/\mathfrak{c}) \in \mathbb{N}_\infty$. -/
noncomputable def conductorMultiplicity : ℕ∞ :=
  Module.length A (NormalizationConductorQuotient A)

theorem conductorMultiplicity_def :
    conductorMultiplicity A = Module.length A (NormalizationConductorQuotient A) := rfl

@[grind =] theorem conductorMultiplicity_ne_top_iff :
    conductorMultiplicity A ≠ ⊤ ↔ IsFiniteLength A (NormalizationConductorQuotient A) :=
  Module.length_ne_top_iff

/-- `Ring.conductorMultiplicity A = 0` iff `Ring.NormalizationConductorQuotient A` is a
subsingleton. -/
theorem conductorMultiplicity_eq_zero_iff :
    conductorMultiplicity A = 0 ↔ Subsingleton (NormalizationConductorQuotient A) :=
  Module.length_eq_zero_iff

/-- Unconditional vanishing criterion: `Ring.conductorMultiplicity A = 0` iff
`IsIntegrallyClosed A`. -/
@[simp, grind =] theorem conductorMultiplicity_eq_zero_iff_isIntegrallyClosed :
    conductorMultiplicity A = 0 ↔ IsIntegrallyClosed A :=
  (conductorMultiplicity_eq_zero_iff A).trans (subsingleton_normalizationConductorQuotient_iff A)

/-- For an integrally closed commutative ring $A$, `Ring.conductorMultiplicity A = 0`. -/
theorem conductorMultiplicity_eq_zero_of_isIntegrallyClosed [IsIntegrallyClosed A] :
    conductorMultiplicity A = 0 :=
  (conductorMultiplicity_eq_zero_iff_isIntegrallyClosed A).mpr ‹_›

/-- Guarded `ENat.toNat` coercion for `Ring.conductorMultiplicity`. -/
@[simp, norm_cast, grind =] theorem natCast_toNat_conductorMultiplicity
    (hfin : IsFiniteLength A (NormalizationConductorQuotient A)) :
    ((conductorMultiplicity A).toNat : ℕ∞) = conductorMultiplicity A :=
  ENat.natCast_toNat ((conductorMultiplicity_ne_top_iff A).mpr hfin)

/-- Under `IsFiniteLength A (Ring.NormalizationConductorQuotient A)`,
`(Ring.conductorMultiplicity A).toNat = 0` iff `IsIntegrallyClosed A`. -/
theorem toNat_conductorMultiplicity_eq_zero_iff
    (hfin : IsFiniteLength A (NormalizationConductorQuotient A)) :
    (conductorMultiplicity A).toNat = 0 ↔ IsIntegrallyClosed A := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), natCast_toNat_conductorMultiplicity A hfin,
    conductorMultiplicity_eq_zero_iff_isIntegrallyClosed]

end NormalizationAndConductor

section Witnesses

open Polynomial
open scoped nonZeroDivisors

/-- Non-vacuity witness: the $\delta$-invariant of $\mathbb{Z}$ vanishes. -/
theorem deltaInvariant_int : deltaInvariant ℤ = 0 := deltaInvariant_eq_zero_of_isIntegrallyClosed ℤ

/-- Non-vacuity witness: the conductor ideal of $\mathbb{Z}$ is the unit ideal. -/
theorem conductorIdeal_int : conductorIdeal ℤ = ⊤ := conductorIdeal_eq_top_of_isIntegrallyClosed ℤ

/-- Non-vacuity witness: the conductor multiplicity of $\mathbb{Z}$ vanishes. -/
theorem conductorMultiplicity_int : conductorMultiplicity ℤ = 0 :=
  conductorMultiplicity_eq_zero_of_isIntegrallyClosed ℤ

private noncomputable def nodeNormalizationEquiv :
    { e : integralClosure (TauCeti.NodeAlgebra ℚ 0)
            (FractionRing (TauCeti.NodeAlgebra ℚ 0)) ≃+* (ℚ[X] × ℚ[X]) //
      ∀ a : TauCeti.NodeAlgebra ℚ 0,
        e (algebraMap (TauCeti.NodeAlgebra ℚ 0) _ a) = TauCeti.NodeAlgebra.branchMap ℚ a } := by
  let A := TauCeti.NodeAlgebra ℚ 0
  let F := FractionRing ℚ[X]
  let _ : Algebra A (ℚ[X] × ℚ[X]) := (TauCeti.NodeAlgebra.branchMap ℚ).toRingHom.toAlgebra
  let _ : Algebra A (F × F) := (TauCeti.NodeAlgebra.branchFractionMap ℚ F).toAlgebra
  let _ : Algebra (ℚ[X] × ℚ[X]) (F × F) :=
    ((algebraMap ℚ[X] F).prodMap (algebraMap ℚ[X] F)).toAlgebra
  have _ : IsScalarTower A (ℚ[X] × ℚ[X]) (F × F) :=
    IsScalarTower.of_algebraMap_eq' (TauCeti.NodeAlgebra.branchFractionMap_def ℚ F)
  have _ : IsFractionRing A (F × F) := TauCeti.NodeAlgebra.isFractionRing_branchFractionMap ℚ F
  have _ : IsIntegralClosure (ℚ[X] × ℚ[X]) A (F × F) :=
    TauCeti.NodeAlgebra.isIntegralClosure_branchFractionMap ℚ F
  let e := (IsLocalization.algEquiv A⁰ (FractionRing A) (F × F)).mapIntegralClosure.trans
    (IsIntegralClosure.equiv A (integralClosure A (F × F)) (F × F) (ℚ[X] × ℚ[X]))
  exact ⟨e.toRingEquiv, AlgEquiv.commutes e⟩

private lemma nodeValue_rat_surjective : Function.Surjective (TauCeti.NodeAlgebra.nodeValue ℚ) :=
  fun q ↦ ⟨algebraMap ℚ (TauCeti.NodeAlgebra ℚ 0) q, (TauCeti.NodeAlgebra.nodeValue ℚ).commutes q⟩

/-- The split nodal curve coordinate algebra `TauCeti.NodeAlgebra ℚ 0` is reduced. -/
theorem isReduced_nodeAlgebra_rat : IsReduced (TauCeti.NodeAlgebra ℚ 0) :=
  isReduced_of_injective (TauCeti.NodeAlgebra.branchMap ℚ)
    (TauCeti.NodeAlgebra.branchMap_injective ℚ)

/-- The split nodal curve coordinate algebra `TauCeti.NodeAlgebra ℚ 0` is Noetherian. -/
theorem isNoetherianRing_nodeAlgebra_rat : IsNoetherianRing (TauCeti.NodeAlgebra ℚ 0) :=
  Algebra.EssFiniteType.isNoetherianRing ℚ (TauCeti.NodeAlgebra ℚ 0)

/-- The normalization quotient of `TauCeti.NodeAlgebra ℚ 0` is nontrivial. -/
theorem nontrivial_normalizationQuotient_nodeAlgebra_rat :
    Nontrivial (NormalizationQuotient (TauCeti.NodeAlgebra ℚ 0)) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_normalizationQuotient_iff]
  exact TauCeti.NodeAlgebra.not_isIntegrallyClosed ℚ

/-- Exact $\delta$-invariant of the split nodal curve over $\mathbb{Q}$:
`Ring.deltaInvariant (TauCeti.NodeAlgebra ℚ 0) = 1`. -/
theorem deltaInvariant_nodeAlgebra_rat : deltaInvariant (TauCeti.NodeAlgebra ℚ 0) = 1 := by
  let A := TauCeti.NodeAlgebra ℚ 0
  let _ : Algebra A ℚ := (TauCeti.NodeAlgebra.nodeValue ℚ).toRingHom.toAlgebra
  obtain ⟨e, he⟩ := nodeNormalizationEquiv
  let f : integralClosure A (FractionRing A) →ₗ[A] ℚ :=
    { toFun := fun x ↦ TauCeti.NodeAlgebra.branchDifference ℚ (e x)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        rw [Algebra.smul_def, map_mul, he, TauCeti.NodeAlgebra.branchDifference_apply,
          RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, TauCeti.NodeAlgebra.branchDifference_apply]
        simp [mul_coeff_zero, mul_sub] }
  have hker : LinearMap.ker f =
      LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))) := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range, Algebra.linearMap_apply]
    change TauCeti.NodeAlgebra.branchDifference ℚ (e x) = 0 ↔ ∃ a : A, algebraMap A _ a = x
    rw [← LinearMap.mem_ker,
      (TauCeti.NodeAlgebra.exact_branchMap_branchDifference ℚ).linearMap_ker_eq]
    simp only [LinearMap.mem_range, AlgHom.toLinearMap_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, e.injective ((he a).trans ha)⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ (he a).symm⟩⟩
  have hsurj := (TauCeti.NodeAlgebra.branchDifference_surjective ℚ).comp e.surjective
  rw [deltaInvariant_def, ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivOfSurjective hsurj)).length_eq,
    Module.length_eq_of_surjective (R := ℚ) (S := A) nodeValue_rat_surjective]
  exact Module.length_eq_one ℚ ℚ

/-- Exact conductor ideal of `TauCeti.NodeAlgebra ℚ 0`: generated by the two coordinate classes. -/
theorem conductorIdeal_nodeAlgebra_rat :
    conductorIdeal (TauCeti.NodeAlgebra ℚ 0) =
      Ideal.span {TauCeti.NodeAlgebra.coord (0 : ℚ) 0, TauCeti.NodeAlgebra.coord (0 : ℚ) 1} := by
  obtain ⟨e, he⟩ := nodeNormalizationEquiv
  ext a
  rw [conductorIdeal_def, TauCeti.Algebra.mem_conductor_iff,
    ← TauCeti.NodeAlgebra.jacobianIdeal_def,
    ← TauCeti.NodeAlgebra.comap_branchConductor_eq_jacobianIdeal ℚ, Ideal.mem_comap,
    TauCeti.NodeAlgebra.mem_branchConductor_iff]
  refine ⟨fun ha q ↦ ?_, fun ha b ↦ ?_⟩
  · obtain ⟨c, hc⟩ := ha (e.symm q)
    have hc' := congrArg e hc
    rw [he, map_mul, he, e.apply_symm_apply] at hc'
    exact ⟨c, hc'⟩
  · obtain ⟨c, hc⟩ := ha (e b)
    exact ⟨c, e.injective (by rw [he, map_mul, he]; exact hc)⟩

/-- Exact conductor multiplicity of the split nodal curve over $\mathbb{Q}$:
`Ring.conductorMultiplicity (TauCeti.NodeAlgebra ℚ 0) = 2`. -/
theorem conductorMultiplicity_nodeAlgebra_rat :
    conductorMultiplicity (TauCeti.NodeAlgebra ℚ 0) = 2 := by
  let A := TauCeti.NodeAlgebra ℚ 0
  let _ : Algebra A ℚ := (TauCeti.NodeAlgebra.nodeValue ℚ).toRingHom.toAlgebra
  obtain ⟨e, he⟩ := nodeNormalizationEquiv
  let qEquiv := TauCeti.NodeAlgebra.branchConductorQuotientEquiv ℚ
  let f : integralClosure A (FractionRing A) →ₗ[A] ℚ × ℚ :=
    { toFun := fun x ↦ qEquiv (Ideal.Quotient.mk (TauCeti.NodeAlgebra.branchConductor ℚ) (e x))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun a x ↦ by
        rw [Algebra.smul_def, map_mul, he, TauCeti.NodeAlgebra.branchConductorQuotientEquiv_mk,
          RingHom.id_apply, Prod.smul_mk, Algebra.smul_def, Algebra.smul_def,
          RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          TauCeti.NodeAlgebra.branchConductorQuotientEquiv_mk]
        simp [mul_coeff_zero] }
  have hker : LinearMap.ker f = conductorSubmodule A := by
    ext x; rw [LinearMap.mem_ker]
    change qEquiv (Ideal.Quotient.mk (TauCeti.NodeAlgebra.branchConductor ℚ) (e x)) = 0 ↔
      x ∈ conductorSubmodule A
    rw [← map_zero qEquiv, qEquiv.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem,
      mem_conductorSubmodule_iff]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · obtain ⟨c, hc⟩ := (TauCeti.NodeAlgebra.mem_branchConductor_iff ℚ (e x)).mp hmem 1
      have hc' : e (algebraMap A _ c) = e x := by rw [he]; simpa using hc
      have hc_mem : c ∈ Ideal.comap (TauCeti.NodeAlgebra.branchMap ℚ).toRingHom
          (TauCeti.NodeAlgebra.branchConductor ℚ) := Ideal.mem_comap.mpr ((he c).symm ▸ hc' ▸ hmem)
      rw [TauCeti.NodeAlgebra.comap_branchConductor_eq_jacobianIdeal ℚ,
        TauCeti.NodeAlgebra.jacobianIdeal_def, ← conductorIdeal_nodeAlgebra_rat] at hc_mem
      exact ⟨c, hc_mem, e.injective hc'⟩
    · rintro ⟨c, hc, rfl⟩
      rw [conductorIdeal_nodeAlgebra_rat, ← TauCeti.NodeAlgebra.jacobianIdeal_def,
        ← TauCeti.NodeAlgebra.comap_branchConductor_eq_jacobianIdeal ℚ] at hc
      exact (he c).symm ▸ Ideal.mem_comap.mp hc
  have hsurj := (qEquiv.surjective.comp Ideal.Quotient.mk_surjective).comp e.surjective
  have hlenQ : Module.length A ℚ = 1 :=
    (Module.length_eq_of_surjective (R := ℚ) (S := A) nodeValue_rat_surjective).trans
      (Module.length_eq_one ℚ ℚ)
  rw [conductorMultiplicity_def, ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivOfSurjective hsurj)).length_eq, Module.length_prod, hlenQ]
  norm_num

/-- Non-tautology witness on `TauCeti.NodeAlgebra ℚ 0`: its $\delta$-invariant is nonzero. -/
theorem deltaInvariant_nodeAlgebra_rat_ne_zero : deltaInvariant (TauCeti.NodeAlgebra ℚ 0) ≠ 0 :=
  deltaInvariant_nodeAlgebra_rat ▸ one_ne_zero

/-- Non-tautology witness on `TauCeti.NodeAlgebra ℚ 0`: its conductor ideal is proper. -/
theorem conductorIdeal_nodeAlgebra_rat_ne_top : conductorIdeal (TauCeti.NodeAlgebra ℚ 0) ≠ ⊤ :=
  mt (conductorIdeal_eq_top_iff_isIntegrallyClosed _).mp
    (TauCeti.NodeAlgebra.not_isIntegrallyClosed ℚ)

/-- Non-tautology witness on `TauCeti.NodeAlgebra ℚ 0`: its conductor multiplicity is nonzero. -/
theorem conductorMultiplicity_nodeAlgebra_rat_ne_zero :
    conductorMultiplicity (TauCeti.NodeAlgebra ℚ 0) ≠ 0 :=
  conductorMultiplicity_nodeAlgebra_rat ▸ two_ne_zero

end Witnesses

end Ring
