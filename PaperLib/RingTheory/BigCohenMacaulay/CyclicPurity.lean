module

public import TauCeti.RingTheory.RegularLocalRing.Free

import Mathlib.RingTheory.LocalRing.Module

/-!
# Linearly Split, Universally Module-Injective, and Cyclically Pure Algebras

Let `R` be a commutative (semi)ring and `S` be an `R`-algebra with structure map `ι : R → S`.
This module develops three fundamental direct-summand and purity conditions on algebra extensions
and ring homomorphisms, together with their hierarchy, closure properties, unconditional
splitting criteria over fields and local rings, and concrete positive and negative witnesses.

1. **Linearly split algebras** (`Algebra.IsLinearlySplit R S`): `S` admits an `R`-linear
   retraction `φ : S →ₗ[R] R` satisfying `φ ∘ₗ Algebra.linearMap R S = LinearMap.id` (equivalently
   `φ 1 = 1`). Every linearly split algebra induces a canonical `R`-linear tensor retraction
   `Algebra.IsLinearlySplit.tensorRetraction R S M : S ⊗[R] M →ₗ[R] M` left-inverse to scalar
   extension `m ↦ (1 : S) ⊗ₜ[R] m` in every universe.
2. **Universally module-injective (pure) algebras** (`Algebra.IsPure R S`): over a commutative
   ring `R`, for every `R`-module `M`, scalar extension `m ↦ (1 : S) ⊗ₜ[R] m` is injective. Using
   colimits over finitely generated submodules (`Submodule.FG.exists_rTensor_fg_inclusion_eq`) and
   universe shrinking (`Module.Finite.small`), universal injectivity on finitely generated modules
   in the base universe `Type u` lifts automatically to arbitrary `R`-modules `M : Type w` in any
   universe `w` (`Algebra.IsPure.tmul_one_injective`).
3. **Cyclically pure ring homomorphisms** (`RingHom.IsCyclicallyPure f`): `f : R →+* S` satisfies
   `(I.map f).comap f = I` for every ideal `I` of `R`. We establish elementwise contraction,
   preservation of proper ideals, injectivity, closure under composition and left-factor
   reflection (`RingHom.IsCyclicallyPure.of_comp`), and the hierarchy
   `Algebra.IsLinearlySplit R S → Algebra.IsPure R S → (algebraMap R S).IsCyclicallyPure`, as
   well as purity and cyclic purity of faithfully flat algebras.
4. **Unconditional splitting criteria and concrete witnesses**: every injective algebra over a
   field is linearly split (`Field.isLinearlySplit_of_injective`); over any commutative local ring
   `(R, 𝔪)`, every free `R`-algebra `S` with `(1 : S) ∉ 𝔪 • ⊤` (in particular every nontrivial
   finite free `R`-algebra, and over a regular local ring every nontrivial finite `R`-algebra that
   is Cohen–Macaulay of full support dimension) is linearly split
   (`IsLocalRing.isLinearlySplit_of_free`, `IsLocalRing.isLinearlySplit_of_free_of_finite`,
   `IsRegularLocalRing.isLinearlySplit_of_isCohenMacaulay`); and `ℤ → ℤ[X]` vs `ℤ → ℚ` separate
   linear splitting, purity, and cyclic purity from flat injections on `[Nontrivial]` carriers.

## Main declarations

* `Algebra.IsLinearlySplit`, `Algebra.isLinearlySplit_iff`,
  `Algebra.isLinearlySplit_iff_forall_algebraMap`,
  `Algebra.isLinearlySplit_iff_exists_apply_one_eq_one`, `Algebra.IsLinearlySplit.retraction`,
  `Algebra.IsLinearlySplit.tensorRetraction`: linearly split algebras, chosen `R`-linear
  retractions, and base-changed tensor retractions `S ⊗[R] M →ₗ[R] M`.
* `Algebra.IsPure`, `Algebra.isPure_iff`, `Algebra.isPure_iff_fg`,
  `Algebra.IsPure.tmul_one_injective`, `Algebra.IsPure.lTensor_algebraLinearMap_injective`,
  `Algebra.IsPure.rTensor_algebraLinearMap_injective`: universally module-injective (pure)
  algebras and universe-polymorphic lifting from finitely generated modules.
* `RingHom.IsCyclicallyPure`, `RingHom.isCyclicallyPure_iff`,
  `RingHom.IsCyclicallyPure.le_comap_map_iff`, `RingHom.IsCyclicallyPure.mem_map_iff`,
  `RingHom.IsCyclicallyPure.map_ne_top_of_ne_top`, `RingHom.IsCyclicallyPure.injective`,
  `RingHom.IsCyclicallyPure.comp`, `RingHom.IsCyclicallyPure.of_comp`,
  `RingEquiv.isCyclicallyPure`: cyclically pure ring homomorphisms, contraction laws, and
  composition/reflection closure.
* `Algebra.IsLinearlySplit.isPure`, `Module.FaithfullyFlat.isPure`,
  `RingHom.IsCyclicallyPure.of_linearMap_retraction`,
  `Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap`,
  `Algebra.IsPure.isCyclicallyPure_algebraMap`,
  `Module.FaithfullyFlat.isCyclicallyPure_algebraMap`: the purity hierarchy and faithful-flatness
  bridges.
* `Field.isLinearlySplit_of_injective`, `IsLocalRing.isLinearlySplit_of_free`,
  `IsLocalRing.isLinearlySplit_of_free_of_finite`,
  `IsRegularLocalRing.isLinearlySplit_of_isCohenMacaulay`: unconditional linear-splitting
  theorems over fields, local rings, and regular local rings.
* `Polynomial.isLinearlySplit_int`, `Polynomial.isPure_int`,
  `Polynomial.isCyclicallyPure_algebraMap_int`, `Rat.not_isCyclicallyPure_algebraMap_int`,
  `Rat.not_isPure_int`, `Rat.not_isLinearlySplit_int`: concrete positive and negative witnesses
  on `[Nontrivial]` carriers.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-! ### Linearly split algebras -/

namespace Algebra

section Semiring

variable (R : Type u) (S : Type v) [CommSemiring R] [Semiring S] [Algebra R S]

/-- An `R`-algebra `S` is *linearly split* (or `R` is an `R`-module direct summand of `S`) if the
unit map `Algebra.linearMap R S : R →ₗ[R] S` admits an `R`-linear left inverse `S →ₗ[R] R`. -/
class IsLinearlySplit : Prop where
  /-- Existence of an `R`-linear retraction of `Algebra.linearMap R S`. -/
  exists_retraction : ∃ φ : S →ₗ[R] R, φ.comp (Algebra.linearMap R S) = LinearMap.id

/-- An `R`-algebra `S` is linearly split if and only if `Algebra.linearMap R S` admits an
`R`-linear left inverse `S →ₗ[R] R`. -/
@[simp, grind =]
theorem isLinearlySplit_iff :
    IsLinearlySplit R S ↔ ∃ φ : S →ₗ[R] R, φ.comp (Algebra.linearMap R S) = LinearMap.id :=
  ⟨fun h ↦ h.exists_retraction, fun h ↦ ⟨h⟩⟩

/-- An `R`-algebra `S` is linearly split if and only if some `R`-linear form `φ : S →ₗ[R] R`
satisfies `φ (algebraMap R S r) = r` for all `r : R`. -/
theorem isLinearlySplit_iff_forall_algebraMap :
    IsLinearlySplit R S ↔ ∃ φ : S →ₗ[R] R, ∀ r : R, φ (algebraMap R S r) = r := by
  rw [isLinearlySplit_iff]
  refine exists_congr fun φ ↦ ?_
  rw [LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_coe, id_eq]

variable {R S} in
/-- Any `R`-linear form `φ : S →ₗ[R] R` sending `1` to `1` witnesses `Algebra.IsLinearlySplit R S`,
since `φ (algebraMap R S r) = φ (r • 1) = r • φ 1 = r`. -/
theorem IsLinearlySplit.of_retraction_one (φ : S →ₗ[R] R) (h1 : φ 1 = 1) :
    IsLinearlySplit R S := by
  rw [isLinearlySplit_iff_forall_algebraMap]
  refine ⟨φ, fun r ↦ ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]

/-- An `R`-algebra `S` is linearly split if and only if there exists an `R`-linear map
`φ : S →ₗ[R] R` satisfying `φ 1 = 1`. -/
@[grind =]
theorem isLinearlySplit_iff_exists_apply_one_eq_one :
    IsLinearlySplit R S ↔ ∃ φ : S →ₗ[R] R, φ 1 = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, h1⟩ ↦ .of_retraction_one φ h1⟩
  obtain ⟨φ, hφ⟩ := (isLinearlySplit_iff_forall_algebraMap R S).mp h
  exact ⟨φ, by simpa using hφ 1⟩

namespace IsLinearlySplit

/-- Chosen `R`-linear retraction `S →ₗ[R] R` of a linearly split `R`-algebra `S`. -/
noncomputable def retraction [IsLinearlySplit R S] : S →ₗ[R] R :=
  (IsLinearlySplit.exists_retraction (R := R) (S := S)).choose

/-- Definitional unfolding of `Algebra.IsLinearlySplit.retraction`. -/
theorem retraction_def [IsLinearlySplit R S] :
    retraction R S = (IsLinearlySplit.exists_retraction (R := R) (S := S)).choose :=
  rfl

/-- The chosen retraction `retraction R S` is a left inverse to `Algebra.linearMap R S`. -/
@[simp, grind =]
theorem retraction_comp_algebraLinearMap [IsLinearlySplit R S] :
    (retraction R S).comp (Algebra.linearMap R S) = LinearMap.id :=
  (IsLinearlySplit.exists_retraction (R := R) (S := S)).choose_spec

/-- The chosen retraction `retraction R S` maps `algebraMap R S r` back to `r`. -/
@[simp, grind =]
theorem retraction_algebraMap [IsLinearlySplit R S] (r : R) :
    retraction R S (algebraMap R S r) = r :=
  DFunLike.congr_fun (retraction_comp_algebraLinearMap R S) r

/-- The chosen retraction `retraction R S` sends `1 : S` to `1 : R`. -/
@[simp, grind =]
theorem retraction_one [IsLinearlySplit R S] :
    retraction R S (1 : S) = 1 := by
  simpa using retraction_algebraMap R S 1

/-- The structure homomorphism `algebraMap R S` of a linearly split `R`-algebra is injective. -/
theorem algebraMap_injective [IsLinearlySplit R S] :
    Function.Injective (algebraMap R S) :=
  Function.LeftInverse.injective (retraction_algebraMap R S)

/-- Every commutative semiring is linearly split as an algebra over itself. -/
instance id : IsLinearlySplit R R :=
  .of_retraction_one LinearMap.id rfl

/-- Linear splitting is transitive along scalar towers of algebras. -/
theorem trans (A : Type v) (B : Type w) [CommSemiring A] [Semiring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [IsLinearlySplit R A] [IsLinearlySplit A B] :
    IsLinearlySplit R B := by
  refine .of_retraction_one ((retraction R A).comp ((retraction A B).restrictScalars R)) ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, retraction_one]

section TensorRetraction

variable [IsLinearlySplit R S] (M : Type w) [AddCommMonoid M] [Module R M]

/-- Canonical `R`-linear retraction `S ⊗[R] M →ₗ[R] M` sending `s ⊗ₜ m ↦ retraction R S s • m`. -/
noncomputable def tensorRetraction : (S ⊗[R] M) →ₗ[R] M :=
  (_root_.TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M (retraction R S))

/-- Definitional unfolding of `Algebra.IsLinearlySplit.tensorRetraction`. -/
theorem tensorRetraction_def :
    tensorRetraction R S M =
      (_root_.TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M (retraction R S)) :=
  rfl

/-- Action of `tensorRetraction R S M` on pure tensors `s ⊗ₜ[R] m`. -/
@[simp, grind =]
theorem tensorRetraction_tmul (s : S) (m : M) :
    tensorRetraction R S M (s ⊗ₜ[R] m) = retraction R S s • m := by
  simp only [tensorRetraction_def, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul]

/-- `tensorRetraction R S M` evaluates to `m` on `(1 : S) ⊗ₜ[R] m`. -/
@[grind =]
theorem tensorRetraction_one_tmul (m : M) :
    tensorRetraction R S M ((1 : S) ⊗ₜ[R] m) = m := by
  rw [tensorRetraction_tmul, retraction_one, one_smul]

/-- `tensorRetraction R S M` is a left inverse to scalar extension `m ↦ (1 : S) ⊗ₜ[R] m`. -/
theorem leftInverse_tensorRetraction :
    Function.LeftInverse (tensorRetraction R S M) (fun m : M ↦ (1 : S) ⊗ₜ[R] m) :=
  tensorRetraction_one_tmul R S M

/-- For a linearly split `R`-algebra `S` and any `R`-module `M`, scalar extension
`m ↦ (1 : S) ⊗ₜ[R] m` is injective. -/
theorem tmul_one_injective :
    Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m) :=
  (leftInverse_tensorRetraction R S M).injective

/-- For a linearly split `R`-algebra `S` and any `R`-module `M`, right-tensoring the unit map
`Algebra.linearMap R S` with `M` is injective. -/
theorem rTensor_algebraLinearMap_injective :
    Function.Injective (LinearMap.rTensor M (Algebra.linearMap R S)) := by
  have hcomp :
      ((retraction R S).rTensor M).comp ((Algebra.linearMap R S).rTensor M) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, retraction_comp_algebraLinearMap, LinearMap.rTensor_id]
  exact Function.LeftInverse.injective (DFunLike.congr_fun hcomp)

end TensorRetraction

end IsLinearlySplit

end Semiring

end Algebra

namespace AlgEquiv

variable {R : Type u} {A : Type v} {B : Type w} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]

/-- `Algebra.IsLinearlySplit` is invariant under `R`-algebra isomorphisms. -/
theorem isLinearlySplit_iff (e : A ≃ₐ[R] B) :
    Algebra.IsLinearlySplit R A ↔ Algebra.IsLinearlySplit R B := by
  rw [Algebra.isLinearlySplit_iff_exists_apply_one_eq_one,
    Algebra.isLinearlySplit_iff_exists_apply_one_eq_one]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.comp e.symm.toLinearMap, by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one, hφ]⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ.comp e.toLinearMap, by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one, hψ]⟩⟩

end AlgEquiv

/-! ### Universally module-injective (pure) algebras -/

namespace Algebra

section Ring

variable (R : Type u) (S : Type v) [CommRing R] [Ring S] [Algebra R S]

/-- An `R`-algebra `S` over a commutative ring `R` is *pure* (or *universally `R`-module
injective*) if for every `R`-module `M`, the scalar-extension map `M → S ⊗[R] M`,
`m ↦ (1 : S) ⊗ₜ[R] m`, is injective.

Just as `Module.Flat` tests tensor injectivity on modules in the base universe `Type u` and lifts
to all universes by direct limits of finitely generated submodules, `Algebra.IsPure R S` quantifies
over `M : Type u` and lifts to arbitrary `R`-modules `M : Type w` in
`Algebra.IsPure.tmul_one_injective`. -/
class IsPure : Prop where
  /-- Scalar extension `m ↦ 1 ⊗ₜ[R] m` is injective on every `R`-module in `Type u`. -/
  tmul_one_injective_univ ⦃M : Type u⦄ [AddCommGroup M] [Module R M] :
    Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m)

/-- An `R`-algebra `S` is pure if and only if scalar extension `m ↦ (1 : S) ⊗ₜ[R] m` is injective
on every `R`-module `M : Type u`. -/
@[simp, grind =]
theorem isPure_iff :
    IsPure R S ↔ ∀ ⦃M : Type u⦄ [AddCommGroup M] [Module R M],
      Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m) :=
  ⟨fun h ↦ h.tmul_one_injective_univ, fun h ↦ ⟨h⟩⟩

private lemma tmul_one_injective_iff_lTensor_injective
    (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m) ↔
      Function.Injective (LinearMap.lTensor M (Algebra.linearMap R S)) := by
  have hfun : (fun m : M ↦ (1 : S) ⊗ₜ[R] m) =
      (_root_.TensorProduct.comm R M S) ∘ LinearMap.lTensor M (Algebra.linearMap R S) ∘
        (_root_.TensorProduct.rid R M).symm := by
    ext m
    simp only [Function.comp_apply, _root_.TensorProduct.rid_symm_apply,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one, _root_.TensorProduct.comm_tmul]
  rw [hfun, EquivLike.comp_injective _ (_root_.TensorProduct.comm R M S),
    EquivLike.injective_comp (_root_.TensorProduct.rid R M).symm]

private lemma tmul_one_injective_iff_rTensor_injective
    (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m) ↔
      Function.Injective (LinearMap.rTensor M (Algebra.linearMap R S)) := by
  rw [tmul_one_injective_iff_lTensor_injective, LinearMap.lTensor_inj_iff_rTensor_inj]

/-- Universal module injectivity holds on arbitrary modules in every universe as soon as it holds
on finitely generated `R`-modules in `Type u`. -/
theorem IsPure.of_fg
    (hfg : ∀ ⦃M : Type u⦄ [AddCommGroup M] [Module R M] [Module.Finite R M],
      Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m)) :
    IsPure R S where
  tmul_one_injective_univ M _ _ := by
    rw [tmul_one_injective_iff_lTensor_injective R S M]
    intro x y hxy
    obtain ⟨M', hM'fg, hsub⟩ :=
      Submodule.exists_fg_le_subset_range_rTensor_subtype {x, y} (by simp)
    obtain ⟨x', rfl⟩ := hsub (.inl rfl)
    obtain ⟨y', rfl⟩ := hsub (.inr rfl)
    have heq1 : (M'.subtype.rTensor S) ((Algebra.linearMap R S).lTensor M' x') =
        (M'.subtype.rTensor S) ((Algebra.linearMap R S).lTensor M' y') := by
      simpa only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor] using hxy
    obtain ⟨N', hN'fg, hle, heq2⟩ := hM'fg.exists_rTensor_fg_inclusion_eq heq1
    have heq3 : (Algebra.linearMap R S).lTensor N' ((Submodule.inclusion hle).rTensor R x') =
        (Algebra.linearMap R S).lTensor N' ((Submodule.inclusion hle).rTensor R y') := by
      simpa only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor] using heq2
    have : Module.Finite R N' := Module.Finite.iff_fg.mpr hN'fg
    have hinjN' : Function.Injective ((Algebra.linearMap R S).lTensor N') :=
      (tmul_one_injective_iff_lTensor_injective R S N').mp (@hfg N' _ _ _)
    have heq4 := hinjN' heq3
    simpa only [← LinearMap.rTensor_comp_apply, Submodule.subtype_comp_inclusion] using
      congrArg (N'.subtype.rTensor R) heq4

/-- Characterization of `Algebra.IsPure R S` on finitely generated `R`-modules in `Type u`. -/
theorem isPure_iff_fg :
    IsPure R S ↔ ∀ ⦃M : Type u⦄ [AddCommGroup M] [Module R M] [Module.Finite R M],
      Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m) :=
  ⟨fun h M _ _ _ ↦ @IsPure.tmul_one_injective_univ R S _ _ _ h M _ _, IsPure.of_fg R S⟩

namespace IsPure

/-- If `S` is a pure `R`-algebra, then scalar extension `m ↦ (1 : S) ⊗ₜ[R] m` is injective for
every `R`-module `M : Type w` in any universe `w`. -/
theorem tmul_one_injective [IsPure R S] (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m) := by
  rw [tmul_one_injective_iff_lTensor_injective R S M]
  intro x y hxy
  obtain ⟨M', hM'fg, hsub⟩ :=
    Submodule.exists_fg_le_subset_range_rTensor_subtype {x, y} (by simp)
  obtain ⟨x', rfl⟩ := hsub (.inl rfl)
  obtain ⟨y', rfl⟩ := hsub (.inr rfl)
  have heq1 : (M'.subtype.rTensor S) ((Algebra.linearMap R S).lTensor M' x') =
      (M'.subtype.rTensor S) ((Algebra.linearMap R S).lTensor M' y') := by
    simpa only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor] using hxy
  obtain ⟨N', hN'fg, hle, heq2⟩ := hM'fg.exists_rTensor_fg_inclusion_eq heq1
  have heq3 : (Algebra.linearMap R S).lTensor N' ((Submodule.inclusion hle).rTensor R x') =
      (Algebra.linearMap R S).lTensor N' ((Submodule.inclusion hle).rTensor R y') := by
    simpa only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor] using heq2
  have : Module.Finite R N' := Module.Finite.iff_fg.mpr hN'fg
  have : Small.{u} N' := Module.Finite.small R N'
  let e : N' ≃ₗ[R] Shrink.{u} N' := (Shrink.linearEquiv R N').symm
  have hinjShrink : Function.Injective ((Algebra.linearMap R S).lTensor (Shrink.{u} N')) :=
    (tmul_one_injective_iff_lTensor_injective R S (Shrink.{u} N')).mp
      (@IsPure.tmul_one_injective_univ R S _ _ _ _ (Shrink.{u} N') _ _)
  have hcomm (z : N' ⊗[R] R) :
      (Algebra.linearMap R S).lTensor (Shrink.{u} N') (e.toLinearMap.rTensor R z) =
        e.toLinearMap.rTensor S ((Algebra.linearMap R S).lTensor N' z) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  have heqShrink :
      (Algebra.linearMap R S).lTensor (Shrink.{u} N')
        ((e.toLinearMap.rTensor R) ((Submodule.inclusion hle).rTensor R x')) =
      (Algebra.linearMap R S).lTensor (Shrink.{u} N')
        ((e.toLinearMap.rTensor R) ((Submodule.inclusion hle).rTensor R y')) := by
    rw [hcomm, hcomm, heq3]
  have heq4 : (Submodule.inclusion hle).rTensor R x' = (Submodule.inclusion hle).rTensor R y' :=
    (e.rTensor R).injective (hinjShrink heqShrink)
  simpa only [← LinearMap.rTensor_comp_apply, Submodule.subtype_comp_inclusion] using
    congrArg (N'.subtype.rTensor R) heq4

/-- If `S` is a pure `R`-algebra, then `LinearMap.lTensor M (Algebra.linearMap R S)` is injective
for every `R`-module `M`. -/
theorem lTensor_algebraLinearMap_injective [IsPure R S]
    (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.lTensor M (Algebra.linearMap R S)) :=
  (tmul_one_injective_iff_lTensor_injective R S M).mp (tmul_one_injective R S M)

/-- If `S` is a pure `R`-algebra, then `LinearMap.rTensor M (Algebra.linearMap R S)` is injective
for every `R`-module `M`. -/
theorem rTensor_algebraLinearMap_injective [IsPure R S]
    (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.rTensor M (Algebra.linearMap R S)) :=
  (tmul_one_injective_iff_rTensor_injective R S M).mp (tmul_one_injective R S M)

/-- The structure homomorphism `algebraMap R S` of a pure `R`-algebra is injective. -/
theorem algebraMap_injective [IsPure R S] :
    Function.Injective (algebraMap R S) := by
  intro r₁ r₂ hr
  apply tmul_one_injective R S R
  calc
    (1 : S) ⊗ₜ[R] r₁ = (1 : S) ⊗ₜ[R] (r₁ • (1 : R)) := by rw [smul_eq_mul, mul_one]
    _ = (r₁ • (1 : S)) ⊗ₜ[R] (1 : R) := by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = (algebraMap R S r₁) ⊗ₜ[R] (1 : R) := by rw [Algebra.algebraMap_eq_smul_one]
    _ = (algebraMap R S r₂) ⊗ₜ[R] (1 : R) := by rw [hr]
    _ = (r₂ • (1 : S)) ⊗ₜ[R] (1 : R) := by rw [Algebra.algebraMap_eq_smul_one]
    _ = (1 : S) ⊗ₜ[R] (r₂ • (1 : R)) := by rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    _ = (1 : S) ⊗ₜ[R] r₂ := by rw [smul_eq_mul, mul_one]

/-- Every commutative ring is pure as an algebra over itself. -/
instance id : IsPure R R where
  tmul_one_injective_univ M _ _ := IsLinearlySplit.tmul_one_injective R R M

/-- Purity is transitive along scalar towers of algebras over commutative rings. -/
theorem trans (A : Type v) (B : Type w) [CommRing A] [Ring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [IsPure R A] [IsPure A B] :
    IsPure R B where
  tmul_one_injective_univ M _ _ m₁ m₂ hm := by
    apply tmul_one_injective R A M
    apply tmul_one_injective A B (A ⊗[R] M)
    simpa only [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul] using
      congrArg (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A B M).symm hm

end IsPure

/-- Every `R`-linearly split algebra `S` over a commutative ring `R` is pure. -/
instance IsLinearlySplit.isPure [IsLinearlySplit R S] : IsPure R S where
  tmul_one_injective_univ _ _ _ := IsLinearlySplit.tmul_one_injective R S _

end Ring

end Algebra

namespace AlgEquiv

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [Ring A] [Ring B]
  [Algebra R A] [Algebra R B]

/-- `Algebra.IsPure` is invariant under `R`-algebra isomorphisms. -/
theorem isPure_iff (e : A ≃ₐ[R] B) :
    Algebra.IsPure R A ↔ Algebra.IsPure R B := by
  refine ⟨fun _ ↦ ⟨fun M _ _ m₁ m₂ hm ↦ ?_⟩, fun _ ↦ ⟨fun M _ _ m₁ m₂ hm ↦ ?_⟩⟩
  · apply Algebra.IsPure.tmul_one_injective R A M
    simpa only [LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, map_one] using
      congrArg (LinearMap.rTensor M e.symm.toLinearMap) hm
  · apply Algebra.IsPure.tmul_one_injective R B M
    simpa only [LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, map_one] using
      congrArg (LinearMap.rTensor M e.toLinearMap) hm

end AlgEquiv

namespace Module.FaithfullyFlat

/-- Every faithfully flat commutative `R`-algebra `S` is universally module-injective (pure). -/
instance isPure (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] :
    Algebra.IsPure R S where
  tmul_one_injective_univ M _ _ :=
    tensorProduct_mk_injective M

end Module.FaithfullyFlat

/-! ### Cyclically pure ring homomorphisms -/

namespace RingHom

section CommSemiring

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]

/-- A ring homomorphism `f : R →+* S` between commutative semirings is *cyclically pure* if every
ideal `I` of `R` equals the contraction `(I.map f).comap f` of its extension `I.map f` in `S`. -/
def IsCyclicallyPure (f : R →+* S) : Prop :=
  ∀ I : Ideal R, (I.map f).comap f = I

/-- Definitional unfolding of `RingHom.IsCyclicallyPure`. -/
theorem isCyclicallyPure_def (f : R →+* S) :
    f.IsCyclicallyPure = ∀ I : Ideal R, (I.map f).comap f = I :=
  rfl

/-- A ring homomorphism `f : R →+* S` is cyclically pure if and only if `(I.map f).comap f = I`
for every ideal `I` of `R`. -/
@[simp, grind =]
theorem isCyclicallyPure_iff {f : R →+* S} :
    f.IsCyclicallyPure ↔ ∀ I : Ideal R, (I.map f).comap f = I :=
  Iff.rfl

namespace IsCyclicallyPure

/-- For a cyclically pure homomorphism `f`, contracting the extended ideal `I.map f`
recovers `I`. -/
theorem comap_map_eq {f : R →+* S} (hf : f.IsCyclicallyPure) (I : Ideal R) :
    (I.map f).comap f = I :=
  hf I

/-- Under a cyclically pure homomorphism `f`, an ideal `J` of `R` satisfies `J ≤ (I.map f).comap f`
if and only if `J ≤ I`. -/
theorem le_comap_map_iff {f : R →+* S} (hf : f.IsCyclicallyPure) {I J : Ideal R} :
    J ≤ (I.map f).comap f ↔ J ≤ I := by
  rw [hf.comap_map_eq]

/-- Since `I ≤ (I.map f).comap f` always holds, `f` is cyclically pure if and only if
`(I.map f).comap f ≤ I` for every ideal `I` of `R`. -/
theorem iff_comap_map_le {f : R →+* S} :
    f.IsCyclicallyPure ↔ ∀ I : Ideal R, (I.map f).comap f ≤ I :=
  ⟨fun hf I ↦ (hf I).le, fun h I ↦ le_antisymm (h I) Ideal.le_comap_map⟩

/-- Elementwise characterization of cyclic purity: `f r ∈ I.map f ↔ r ∈ I`. -/
theorem mem_map_iff {f : R →+* S} (hf : f.IsCyclicallyPure) (I : Ideal R) (r : R) :
    f r ∈ I.map f ↔ r ∈ I := by
  rw [← Ideal.mem_comap, hf.comap_map_eq]

/-- Contrapositive elementwise non-membership under a cyclically pure homomorphism. -/
theorem notMem_map {f : R →+* S} (hf : f.IsCyclicallyPure) {I : Ideal R} {r : R}
    (hr : r ∉ I) : f r ∉ I.map f :=
  mt (hf.mem_map_iff I r).mp hr

/-- Under a cyclically pure homomorphism, every proper ideal of `R` extends to a proper ideal of
`S`. -/
theorem map_ne_top_of_ne_top {f : R →+* S} (hf : f.IsCyclicallyPure) {I : Ideal R}
    (hI : I ≠ ⊤) : I.map f ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one] at hI ⊢
  rw [← map_one f]
  exact hf.notMem_map hI

/-- A cyclically pure homomorphism makes `Ideal.comap f` surjective. -/
theorem comap_surjective {f : R →+* S} (hf : f.IsCyclicallyPure) :
    Function.Surjective (Ideal.comap f) :=
  fun I ↦ ⟨I.map f, hf I⟩

/-- A cyclically pure homomorphism makes `Ideal.map f` injective on ideals of `R`. -/
theorem map_injective {f : R →+* S} (hf : f.IsCyclicallyPure) :
    Function.Injective (Ideal.map f) := fun I J hIJ ↦ by
  rw [← hf I, ← hf J, hIJ]

variable (R) in
/-- The identity ring homomorphism on any commutative semiring is cyclically pure. -/
theorem id : (RingHom.id R).IsCyclicallyPure := fun I ↦ by
  rw [Ideal.map_id, Ideal.comap_id]

/-- Cyclic purity is closed under composition of ring homomorphisms. -/
theorem comp {T : Type w} [CommSemiring T] {g : S →+* T} {f : R →+* S}
    (hg : g.IsCyclicallyPure) (hf : f.IsCyclicallyPure) :
    (g.comp f).IsCyclicallyPure := fun I ↦ by
  rw [← Ideal.map_map, ← Ideal.comap_comap, hg (I.map f), hf I]

/-- Left-factor reflection of cyclic purity: if `g.comp f` is cyclically pure, then `f` is
cyclically pure. -/
theorem of_comp {T : Type w} [CommSemiring T] {g : S →+* T} {f : R →+* S}
    (hgf : (g.comp f).IsCyclicallyPure) : f.IsCyclicallyPure := by
  rw [iff_comap_map_le]
  intro I
  calc
    (I.map f).comap f ≤ (((I.map f).map g).comap g).comap f :=
      Ideal.comap_mono Ideal.le_comap_map
    _ = (I.map (g.comp f)).comap (g.comp f) := by
      rw [Ideal.map_map, Ideal.comap_comap]
    _ = I := hgf I

/-- If a commutative `R`-algebra `S` admits an `R`-linear form `φ : S →ₗ[R] R` sending `1` to `1`,
then `algebraMap R S` is cyclically pure. -/
theorem of_linearMap_retraction [Algebra R S] (φ : S →ₗ[R] R) (h1 : φ 1 = 1) :
    (algebraMap R S).IsCyclicallyPure := by
  rw [iff_comap_map_le]
  intro I r hr
  rw [Ideal.mem_comap, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map] at hr
  have hmem : φ (algebraMap R S r) ∈ (I • (⊤ : Submodule R S)).map φ :=
    Submodule.mem_map_of_mem hr
  have hmap_le : (I • (⊤ : Submodule R S)).map φ ≤ I := by
    rw [Submodule.map_smul'', Submodule.smul_le]
    intro a ha _ _
    simpa only [smul_eq_mul] using I.mul_mem_right _ ha
  have hφr : φ (algebraMap R S r) = r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  exact hφr ▸ hmap_le hmem

end IsCyclicallyPure

end CommSemiring

section CommRing

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Every cyclically pure ring homomorphism between commutative rings is injective. -/
theorem IsCyclicallyPure.injective {f : R →+* S} (hf : f.IsCyclicallyPure) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot, ← Ideal.map_bot (f := f)]
  exact hf ⊥

end CommRing

end RingHom

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]

/-- Every ring isomorphism between commutative semirings is cyclically pure. -/
theorem isCyclicallyPure (e : R ≃+* S) : e.toRingHom.IsCyclicallyPure := by
  have hcomp : (e.symm.toRingHom.comp e.toRingHom).IsCyclicallyPure := by
    rw [RingEquiv.symm_toRingHom_comp_toRingHom]
    exact RingHom.IsCyclicallyPure.id R
  exact .of_comp hcomp

end RingEquiv

/-! ### Purity hierarchy bridges -/

/-- Every `R`-linearly split commutative `R`-algebra has cyclically pure `algebraMap`. -/
theorem Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap (R : Type u) (S : Type v)
    [CommSemiring R] [CommSemiring S] [Algebra R S] [Algebra.IsLinearlySplit R S] :
    (algebraMap R S).IsCyclicallyPure :=
  .of_linearMap_retraction (Algebra.IsLinearlySplit.retraction R S)
    (Algebra.IsLinearlySplit.retraction_one R S)

/-- Every pure commutative `R`-algebra has cyclically pure `algebraMap`. -/
theorem Algebra.IsPure.isCyclicallyPure_algebraMap (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsPure R S] :
    (algebraMap R S).IsCyclicallyPure := by
  rw [RingHom.IsCyclicallyPure.iff_comap_map_le]
  intro I r hr
  rw [Ideal.mem_comap] at hr
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hr ⊢
  apply Algebra.IsPure.tmul_one_injective R S (R ⧸ I)
  dsimp only
  rw [_root_.TensorProduct.tmul_zero]
  apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.injective
  rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul]
  simpa [← Algebra.algebraMap_eq_smul_one] using hr

/-- Every faithfully flat commutative `R`-algebra has cyclically pure `algebraMap`. -/
theorem Module.FaithfullyFlat.isCyclicallyPure_algebraMap (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] :
    (algebraMap R S).IsCyclicallyPure :=
  Ideal.comap_map_eq_self_of_faithfullyFlat

/-! ### Unconditional linear-splitting theorems -/

/-- Over any field `K`, every `K`-algebra `S` (over a ring `S`) with injective structure map
`algebraMap K S` is `K`-linearly split. -/
theorem Field.isLinearlySplit_of_injective {K : Type u} {S : Type v} [Field K] [Ring S]
    [Algebra K S] (hinj : Function.Injective (algebraMap K S)) :
    Algebra.IsLinearlySplit K S := by
  have hker : LinearMap.ker (Algebra.linearMap K S) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  exact ⟨(Algebra.linearMap K S).exists_leftInverse_of_injective hker⟩

namespace IsLocalRing

/-- Over any commutative local ring `(R, 𝔪)`, if an `R`-algebra `S` is free as an `R`-module and
`(1 : S) ∉ 𝔪 • (⊤ : Submodule R S)`, then `S` is `R`-linearly split. -/
theorem isLinearlySplit_of_free {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
    [Ring S] [Algebra R S] [Module.Free R S]
    (hone : (1 : S) ∉ maximalIdeal R • (⊤ : Submodule R S)) :
    Algebra.IsLinearlySplit R S := by
  let b := Module.Free.chooseBasis R S
  have hex : ∃ i, b.repr (1 : S) i ∉ maximalIdeal R := by
    by_contra! hall
    apply hone
    rw [← b.linearCombination_repr (1 : S), Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun i _ ↦ ?_
    exact Submodule.smul_mem_smul (hall i) trivial
  obtain ⟨i₀, hi₀⟩ := hex
  have hu : IsUnit (b.repr (1 : S) i₀) := notMem_maximalIdeal.mp hi₀
  obtain ⟨u, hu_eq⟩ := hu
  refine .of_retraction_one ((LinearMap.mulLeft R (↑u⁻¹ : R)).comp (b.coord i₀)) ?_
  simp only [LinearMap.comp_apply, Module.Basis.coord_apply, ← hu_eq, LinearMap.mulLeft_apply,
    Units.inv_mul]

/-- Over any commutative local ring `(R, 𝔪)`, every nontrivial module-finite commutative
`R`-algebra `S` that is free as an `R`-module is `R`-linearly split. -/
theorem isLinearlySplit_of_free_of_finite (R : Type u) (S : Type v) [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S] [Nontrivial S] :
    Algebra.IsLinearlySplit R S := by
  refine isLinearlySplit_of_free fun hone ↦ ?_
  have hne : (⊤ : Submodule R S) ≠ maximalIdeal R • (⊤ : Submodule R S) := by
    intro htop
    have hbot : (⊤ : Submodule R S) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) ⊤ Module.Finite.fg_top
        htop.le (ringJacobson_eq_maximalIdeal R).ge
    exact top_ne_bot hbot
  apply hne
  rw [Ideal.smul_top_eq_map] at hone ⊢
  rw [Submodule.restrictScalars_mem, ← Ideal.eq_top_iff_one] at hone
  rw [hone, Submodule.restrictScalars_top]

end IsLocalRing

namespace IsRegularLocalRing

/-- Over a regular local ring `R`, every nontrivial module-finite commutative `R`-algebra `S` that
is Cohen–Macaulay as an `R`-module of full support dimension
`Module.supportDim R S = ringKrullDim R`
is finite free over `R` and hence `R`-linearly split. -/
theorem isLinearlySplit_of_isCohenMacaulay {R : Type u} {S : Type v}
    [CommRing R] [IsRegularLocalRing R] [Small.{v} R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Nontrivial S]
    (hCM : Module.IsCohenMacaulay R S) (hdim : Module.supportDim R S = ringKrullDim R) :
    Algebra.IsLinearlySplit R S := by
  have : Module.Free R S := TauCeti.IsRegularLocalRing.free_of_isCohenMacaulay S hCM hdim
  exact IsLocalRing.isLinearlySplit_of_free_of_finite R S

end IsRegularLocalRing

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

namespace Polynomial

open scoped Polynomial

/-- For any commutative semiring `R`, the polynomial algebra `R[X]` is `R`-linearly split via the
constant-term map `Polynomial.lcoeff R 0`. -/
instance isLinearlySplit (R : Type u) [CommSemiring R] :
    Algebra.IsLinearlySplit R R[X] :=
  .of_retraction_one (Polynomial.lcoeff R 0) (by simp only [Polynomial.lcoeff_apply,
    (AddMonoidAlgebra.coeff_one_zero (M := ℕ))])

/-- Positive witness on `[Nontrivial]` carriers: `ℤ[X]` is `ℤ`-linearly split. -/
theorem isLinearlySplit_int : Algebra.IsLinearlySplit ℤ ℤ[X] :=
  inferInstance

/-- Positive witness on `[Nontrivial]` carriers: `ℤ[X]` is a pure `ℤ`-algebra. -/
theorem isPure_int : Algebra.IsPure ℤ ℤ[X] :=
  inferInstance

/-- Positive witness on `[Nontrivial]` carriers: `algebraMap ℤ ℤ[X]` is cyclically pure. -/
theorem isCyclicallyPure_algebraMap_int : (algebraMap ℤ ℤ[X]).IsCyclicallyPure :=
  Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap ℤ ℤ[X]

end Polynomial

namespace Rat

/-- Negative witness on `[Nontrivial]` carriers: although `algebraMap ℤ ℚ` is injective and `ℚ` is
a flat `ℤ`-module, `algebraMap ℤ ℚ` is not cyclically pure because `(2ℚ) ∩ ℤ = ℤ ≠ 2ℤ`. -/
theorem not_isCyclicallyPure_algebraMap_int :
    ¬ (algebraMap ℤ ℚ).IsCyclicallyPure := by
  intro hpure
  have hmem : algebraMap ℤ ℚ 1 ∈ (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ ℚ) := by
    have h2 : (2 : ℚ) ∈ (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ ℚ) := by
      simpa using Ideal.mem_map_of_mem (algebraMap ℤ ℚ) (Ideal.mem_span_singleton_self (2 : ℤ))
    have hone : (1 : ℚ) = (2⁻¹ : ℚ) * (2 : ℚ) := by norm_num
    rw [map_one, hone]
    exact Ideal.mul_mem_left _ _ h2
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
    (hpure.mem_map_iff (Ideal.span {(2 : ℤ)}) 1).mp hmem
  rw [Ideal.mem_span_singleton] at h1
  exact Int.not_even_one (even_iff_two_dvd.mpr h1)

/-- Negative witness on `[Nontrivial]` carriers: `ℚ` is not a pure `ℤ`-algebra. -/
theorem not_isPure_int : ¬ Algebra.IsPure ℤ ℚ := fun hpure ↦
  not_isCyclicallyPure_algebraMap_int
    (@Algebra.IsPure.isCyclicallyPure_algebraMap ℤ ℚ _ _ _ hpure)

/-- Negative witness on `[Nontrivial]` carriers: `ℚ` is not `ℤ`-linearly split. -/
theorem not_isLinearlySplit_int : ¬ Algebra.IsLinearlySplit ℤ ℚ := fun hsplit ↦
  not_isCyclicallyPure_algebraMap_int
    (@Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap ℤ ℚ _ _ _ hsplit)

end Rat
