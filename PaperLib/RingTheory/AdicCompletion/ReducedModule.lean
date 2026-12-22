module

public import PaperLib.RingTheory.Depth.LocalCohomology
public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Ideal-Reduced and Ideal-Coreduced Modules and Their Characterizations

Develops ideal-reduced modules (`Module.IsIdealReduced`), reduced modules
(`Module.IsReducedModule`), ideal-coreduced modules (`Module.IsIdealCoreduced`), and coreduced
modules (`Module.IsCoreducedModule`) over commutative semirings and commutative rings, following
Lee--Zhou (2004) and Ssevviiri (2024). Over commutative semirings, we establish permanence under
linear equivalences, injective maps / submodules, surjective maps / quotients, and binary products,
positive-exponent stabilization of `(0 :_M I ^ k)` and `(I ^ k) • ⊤`, collapse of
`Ideal.powerTorsion`, and the self-module characterization `IsReducedModule R R ↔ IsReduced R`.
Over commutative rings, we connect reduced quotients `M ⧸ P` to `Submodule.IsSemiprime`, prove the
five-way homological and torsion characterization of `IsIdealReduced I M` (`isIdealReduced_tfae`),
prove unconditional collapse of `AdicCompletion I M` to `M ⧸ (I • ⊤) ≃ₗ[R] (R ⧸ I) ⊗[R] M` without
finite generation of `I`, prove the five-way characterization of `IsIdealCoreduced I M`
(`isIdealCoreduced_tfae`), and construct concrete arithmetic separating witnesses over `ℤ`,
`ℤ ⧸ Ideal.span {(4 : ℤ)}`, and `ZMod 6`.

## Main declarations

- `Module.IsIdealReduced`, `Module.IsReducedModule`, `Module.IsIdealCoreduced`,
  `Module.IsCoreducedModule`: ideal-relative and global reduced and coreduced module classes over
  `[CommSemiring R]`.
- `LinearEquiv.isIdealReduced_iff`, `LinearEquiv.isReducedModule_iff`,
  `LinearEquiv.isIdealCoreduced_iff`, `LinearEquiv.isCoreducedModule_iff`,
  `Module.IsIdealReduced.of_injective`, `Module.IsIdealReduced.submodule`,
  `Module.IsReducedModule.submodule`, `Module.IsIdealCoreduced.of_surjective`,
  `Module.IsIdealCoreduced.quotient`, `Module.IsCoreducedModule.quotient`: structural permanence.
- `Module.IsIdealReduced.torsionBySet_pow_eq`, `Module.IsIdealReduced.powerTorsion_eq_torsionBySet`,
  `Module.IsIdealReduced.smul_top_powerTorsion_eq_bot`, `Module.IsIdealCoreduced.pow_smul_top_eq`,
  `Module.isReducedModule_self_iff`, `Submodule.isSemiprime_iff_isReducedModule_quotient`:
  positive-power stabilization, self-module criterion, and semiprime submodule bridge.
- `Module.IsIdealReduced.powerTorsionEquivHomQuotient`, `Module.isIdealReduced_tfae`:
  canonical isomorphism `Γ_I(M) ≃ₗ[R] ((R ⧸ I) →ₗ[R] M)` and five-way `TFAE` characterization of
  `IsIdealReduced I M`.
- `Module.IsIdealCoreduced.isPrecomplete`,
  `Module.IsIdealCoreduced.adicCompletionEquivQuotient`,
  `Module.IsIdealCoreduced.adicCompletionEquivTensorQuotient`,
  `Module.IsIdealCoreduced.smul_top_adicCompletion_eq_bot`, `Module.isIdealCoreduced_tfae`:
  unconditional precompleteness, canonical isomorphisms
  `AdicCompletion I M ≃ₗ[R] M ⧸ (I • ⊤) ≃ₗ[R] (R ⧸ I) ⊗[R] M`, and five-way `TFAE`
  characterization of `IsIdealCoreduced I M` for arbitrary ideals `I`.
- `Module.not_isIdealCoreduced_span_two_int`,
  `Module.not_isIdealReduced_span_two_quotient_four_int`,
  `Module.isIdealReduced_span_three_zmod_six`, `Module.isIdealCoreduced_span_three_zmod_six`:
  concrete separating witnesses over `ℤ`, `ℤ ⧸ Ideal.span {(4 : ℤ)}`, and `ZMod 6`.

## References

* Sholastica Luambano, David Ssevviiri, *Locally prime modules*, arXiv:2602.18804 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace Module

/-! ### Ideal-reduced, reduced, ideal-coreduced, and coreduced modules over `[CommSemiring R]` -/

section GlobalClasses

/-- An `R`-module `M` over a commutative semiring `R` is *`I`-reduced* (Ssevviiri 2024) if every
element `m : M` annihilated by `I ^ 2` is annihilated by `I`. -/
class IsIdealReduced {R : Type*} [CommSemiring R] (I : Ideal R) (M : Type*) [AddCommMonoid M]
    [Module R M] : Prop where
  /-- Scalar annihilation by `I ^ 2` descends to scalar annihilation by `I`. -/
  smul_eq_zero_of_sq_mem : ∀ ⦃m : M⦄, (∀ a ∈ I ^ 2, a • m = 0) → ∀ a ∈ I, a • m = 0

/-- An `R`-module `M` over a commutative semiring `R` is *reduced* (Lee--Zhou 2004) if `M` is
`I`-reduced for every ideal `I : Ideal R`. -/
class IsReducedModule (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Every ideal `I` of `R` acts reducedly on `M`. -/
  isIdealReduced : ∀ I : Ideal R, IsIdealReduced I M

/-- An `R`-module `M` over a commutative semiring `R` is *`I`-coreduced* (Ssevviiri 2024) if
`I • (⊤ : Submodule R M) = (I ^ 2) • (⊤ : Submodule R M)`. -/
class IsIdealCoreduced {R : Type*} [CommSemiring R] (I : Ideal R) (M : Type*) [AddCommMonoid M]
    [Module R M] : Prop where
  /-- Stabilization of `I • ⊤` at `(I ^ 2) • ⊤`. -/
  smul_top_eq_sq_smul_top : I • (⊤ : Submodule R M) = (I ^ 2) • (⊤ : Submodule R M)

/-- An `R`-module `M` over a commutative semiring `R` is *coreduced* (Ssevviiri 2024) if `M` is
`I`-coreduced for every ideal `I : Ideal R`. -/
class IsCoreducedModule (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Every ideal `I` of `R` acts coreducedly on `M`. -/
  isIdealCoreduced : ∀ I : Ideal R, IsIdealCoreduced I M

/-- Definitional unfolding of `Module.IsReducedModule`. -/
theorem isReducedModule_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    IsReducedModule R M ↔ ∀ I : Ideal R, IsIdealReduced I M :=
  ⟨fun h ↦ h.isIdealReduced, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `Module.IsCoreducedModule`. -/
theorem isCoreducedModule_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    IsCoreducedModule R M ↔ ∀ I : Ideal R, IsIdealCoreduced I M :=
  ⟨fun h ↦ h.isIdealCoreduced, fun h ↦ ⟨h⟩⟩

end GlobalClasses

section CommSemiringExplicit

variable {R : Type*} [CommSemiring R]

/-- Definitional unfolding of `Module.IsIdealReduced`. -/
theorem isIdealReduced_def (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] :
    IsIdealReduced I M ↔ ∀ ⦃m : M⦄, (∀ a ∈ I ^ 2, a • m = 0) → ∀ a ∈ I, a • m = 0 :=
  ⟨fun h ↦ h.smul_eq_zero_of_sq_mem, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `Module.IsIdealCoreduced`. -/
theorem isIdealCoreduced_def (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] :
    IsIdealCoreduced I M ↔ I • (⊤ : Submodule R M) = (I ^ 2) • (⊤ : Submodule R M) :=
  ⟨fun h ↦ h.smul_top_eq_sq_smul_top, fun h ↦ ⟨h⟩⟩

/-- Every `R`-module is `⊥`-reduced. -/
instance IsIdealReduced.instBot (M : Type*) [AddCommMonoid M] [Module R M] :
    IsIdealReduced (⊥ : Ideal R) M where
  smul_eq_zero_of_sq_mem _ _ a ha := by rw [Ideal.mem_bot.mp ha, zero_smul]

/-- Every `R`-module is `⊤`-reduced. -/
instance IsIdealReduced.instTop (M : Type*) [AddCommMonoid M] [Module R M] :
    IsIdealReduced (⊤ : Ideal R) M where
  smul_eq_zero_of_sq_mem _ hm a ha := hm a (by rwa [Ideal.top_pow])

/-- Every subsingleton `R`-module is `I`-reduced for every ideal `I`. -/
instance IsIdealReduced.instOfSubsingleton (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M]
    [Subsingleton M] : IsIdealReduced I M where
  smul_eq_zero_of_sq_mem _ _ _ _ := Subsingleton.elim _ _

/-- Every subsingleton `R`-module is a reduced `R`-module. -/
instance IsReducedModule.instOfSubsingleton (M : Type*) [AddCommMonoid M] [Module R M]
    [Subsingleton M] : IsReducedModule R M where
  isIdealReduced _ := inferInstance

/-- Every `R`-module is `⊥`-coreduced. -/
instance IsIdealCoreduced.instBot (M : Type*) [AddCommMonoid M] [Module R M] :
    IsIdealCoreduced (⊥ : Ideal R) M where
  smul_top_eq_sq_smul_top := by simp

/-- Every `R`-module is `⊤`-coreduced. -/
instance IsIdealCoreduced.instTop (M : Type*) [AddCommMonoid M] [Module R M] :
    IsIdealCoreduced (⊤ : Ideal R) M where
  smul_top_eq_sq_smul_top := by rw [Ideal.top_pow]

/-- Every subsingleton `R`-module is `I`-coreduced for every ideal `I`. -/
instance IsIdealCoreduced.instOfSubsingleton (I : Ideal R) (M : Type*) [AddCommMonoid M]
    [Module R M] [Subsingleton M] : IsIdealCoreduced I M where
  smul_top_eq_sq_smul_top := Subsingleton.elim _ _

/-- Every subsingleton `R`-module is a coreduced `R`-module. -/
instance IsCoreducedModule.instOfSubsingleton (M : Type*) [AddCommMonoid M] [Module R M]
    [Subsingleton M] : IsCoreducedModule R M where
  isIdealCoreduced _ := inferInstance

end CommSemiringExplicit

section CommSemiringModule

variable {R : Type*} [CommSemiring R] {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M]

/-- Pointwise characterization of `Module.IsIdealReduced`. -/
@[simp, grind =]
theorem isIdealReduced_iff :
    IsIdealReduced I M ↔ ∀ ⦃m : M⦄, (∀ a ∈ I ^ 2, a • m = 0) → ∀ a ∈ I, a • m = 0 :=
  isIdealReduced_def I M

/-- In an `I`-reduced module, any element annihilated by `I ^ 2` is annihilated by `I`. -/
theorem IsIdealReduced.smul_eq_zero [IsIdealReduced I M] {m : M} (hm : ∀ a ∈ I ^ 2, a • m = 0)
    {a : R} (ha : a ∈ I) : a • m = 0 :=
  IsIdealReduced.smul_eq_zero_of_sq_mem hm a ha

/-- `Module.IsIdealReduced I M` holds if and only if `(0 :_M I ^ 2) ≤ (0 :_M I)`. -/
theorem isIdealReduced_iff_torsionBySet_le :
    IsIdealReduced I M ↔ Submodule.torsionBySet R M ↑(I ^ 2) ≤ Submodule.torsionBySet R M I := by
  rw [isIdealReduced_iff, le_iff_mem_imp_mem]
  simp only [Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe]

/-- `Module.IsIdealReduced I M` holds if and only if `(0 :_M I) = (0 :_M I ^ 2)`. -/
theorem isIdealReduced_iff_torsionBySet_eq :
    IsIdealReduced I M ↔ Submodule.torsionBySet R M I = Submodule.torsionBySet R M ↑(I ^ 2) := by
  rw [isIdealReduced_iff_torsionBySet_le]
  exact ⟨fun h ↦ le_antisymm
    (Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_self (by decide))) h,
    fun h ↦ h.symm.le⟩

/-- Idealwise characterization of `Module.IsReducedModule`. -/
@[simp, grind =]
theorem isReducedModule_iff : IsReducedModule R M ↔ ∀ J : Ideal R, IsIdealReduced J M :=
  isReducedModule_def R M

/-- Every reduced `R`-module is `J`-reduced for every ideal `J : Ideal R`. -/
instance IsReducedModule.instIsIdealReduced [IsReducedModule R M] (J : Ideal R) :
    IsIdealReduced J M :=
  IsReducedModule.isIdealReduced J

/-- Submodule-equality characterization of `Module.IsIdealCoreduced`. -/
@[simp, grind =]
theorem isIdealCoreduced_iff :
    IsIdealCoreduced I M ↔ I • (⊤ : Submodule R M) = (I ^ 2) • (⊤ : Submodule R M) :=
  isIdealCoreduced_def I M

/-- `Module.IsIdealCoreduced I M` holds if and only if `I • ⊤ ≤ (I ^ 2) • ⊤`. -/
theorem isIdealCoreduced_iff_smul_top_le :
    IsIdealCoreduced I M ↔ I • (⊤ : Submodule R M) ≤ (I ^ 2) • (⊤ : Submodule R M) := by
  rw [isIdealCoreduced_iff]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h (Submodule.smul_mono_left (Ideal.pow_le_self (by decide)))⟩

/-- Idealwise characterization of `Module.IsCoreducedModule`. -/
@[simp, grind =]
theorem isCoreducedModule_iff : IsCoreducedModule R M ↔ ∀ J : Ideal R, IsIdealCoreduced J M :=
  isCoreducedModule_def R M

/-- Every coreduced `R`-module is `J`-coreduced for every ideal `J : Ideal R`. -/
instance IsCoreducedModule.instIsIdealCoreduced [IsCoreducedModule R M] (J : Ideal R) :
    IsIdealCoreduced J M :=
  IsCoreducedModule.isIdealCoreduced J

/-- Any module annihilated by `I` (`I • ⊤ = ⊥`) is `I`-reduced. -/
theorem IsIdealReduced.of_smul_top_eq_bot (h : I • (⊤ : Submodule R M) = ⊥) :
    IsIdealReduced I M where
  smul_eq_zero_of_sq_mem m _ a ha := by
    have ham : a • m ∈ I • (⊤ : Submodule R M) := Submodule.smul_mem_smul ha Submodule.mem_top
    rwa [h, Submodule.mem_bot] at ham

/-- Any `I`-torsion-free module (`I.powerTorsion M = ⊥`) is `I`-reduced. -/
theorem IsIdealReduced.of_powerTorsion_eq_bot (h : I.powerTorsion M = ⊥) : IsIdealReduced I M where
  smul_eq_zero_of_sq_mem m hm a _ := by
    have hm0 : m ∈ I.powerTorsion M := Ideal.mem_powerTorsion_iff.mpr ⟨2, hm⟩
    rw [h, Submodule.mem_bot] at hm0; rw [hm0, smul_zero]

/-- For an idempotent ideal `I ^ 2 = I`, every `R`-module `M` is `I`-reduced. -/
theorem IsIdealReduced.of_sq_eq_self (h : I ^ 2 = I) : IsIdealReduced I M where
  smul_eq_zero_of_sq_mem _ hm a ha := hm a (h.symm ▸ ha)

/-- Any module annihilated by `I` (`I • ⊤ = ⊥`) is `I`-coreduced. -/
theorem IsIdealCoreduced.of_smul_top_eq_bot (h : I • (⊤ : Submodule R M) = ⊥) :
    IsIdealCoreduced I M :=
  isIdealCoreduced_iff_smul_top_le.mpr (h ▸ bot_le)

/-- Any `I`-divisible module (`I • ⊤ = ⊤`) is `I`-coreduced. -/
theorem IsIdealCoreduced.of_smul_top_eq_top (h : I • (⊤ : Submodule R M) = ⊤) :
    IsIdealCoreduced I M where
  smul_top_eq_sq_smul_top := by rw [sq, Submodule.mul_smul, h, h]

/-- For an idempotent ideal `I ^ 2 = I`, every `R`-module `M` is `I`-coreduced. -/
theorem IsIdealCoreduced.of_sq_eq_self (h : I ^ 2 = I) : IsIdealCoreduced I M where
  smul_top_eq_sq_smul_top := by rw [h]

/-! ### Permanence under linear maps, equivalences, submodules, and binary products -/

/-- `IsIdealReduced I` pulls back along any injective `R`-linear map. -/
theorem IsIdealReduced.of_injective {N : Type*} [AddCommMonoid N] [Module R N] [IsIdealReduced I N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) : IsIdealReduced I M where
  smul_eq_zero_of_sq_mem m hm a ha := hf <| by
    rw [map_zero, map_smul]
    exact IsIdealReduced.smul_eq_zero (fun b hb ↦ by rw [← map_smul, hm b hb, map_zero]) ha

/-- Every submodule of an `I`-reduced module is `I`-reduced. -/
instance IsIdealReduced.submodule [IsIdealReduced I M] (N : Submodule R M) : IsIdealReduced I N :=
  IsIdealReduced.of_injective N.subtype N.injective_subtype

/-- Every submodule of a reduced module is a reduced module. -/
instance IsReducedModule.submodule [IsReducedModule R M] (N : Submodule R M) :
    IsReducedModule R N where
  isIdealReduced _ := inferInstance

/-- `IsIdealCoreduced I` pushes forward along any surjective `R`-linear map. -/
theorem IsIdealCoreduced.of_surjective {N : Type*} [AddCommMonoid N] [Module R N]
    [IsIdealCoreduced I M] (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsIdealCoreduced I N where
  smul_top_eq_sq_smul_top := by
    have htop : (⊤ : Submodule R N) = (⊤ : Submodule R M).map f := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    rw [htop, ← Submodule.map_smul'', IsIdealCoreduced.smul_top_eq_sq_smul_top,
      Submodule.map_smul'']

end CommSemiringModule

end Module

namespace LinearEquiv

section CommSemiringModule

variable {R : Type*} [CommSemiring R] {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- An `R`-linear equivalence preserves and reflects `Module.IsIdealReduced`. -/
theorem isIdealReduced_iff (e : M ≃ₗ[R] N) :
    Module.IsIdealReduced I M ↔ Module.IsIdealReduced I N :=
  ⟨fun _ ↦ Module.IsIdealReduced.of_injective e.symm.toLinearMap e.symm.injective,
    fun _ ↦ Module.IsIdealReduced.of_injective e.toLinearMap e.injective⟩

/-- An `R`-linear equivalence preserves and reflects `Module.IsReducedModule`. -/
theorem isReducedModule_iff (e : M ≃ₗ[R] N) :
    Module.IsReducedModule R M ↔ Module.IsReducedModule R N :=
  ⟨fun h ↦ ⟨fun J ↦ (e.isIdealReduced_iff (I := J)).mp (h.isIdealReduced J)⟩,
    fun h ↦ ⟨fun J ↦ (e.isIdealReduced_iff (I := J)).mpr (h.isIdealReduced J)⟩⟩

/-- An `R`-linear equivalence preserves and reflects `Module.IsIdealCoreduced`. -/
theorem isIdealCoreduced_iff (e : M ≃ₗ[R] N) :
    Module.IsIdealCoreduced I M ↔ Module.IsIdealCoreduced I N :=
  ⟨fun _ ↦ Module.IsIdealCoreduced.of_surjective e.toLinearMap e.surjective,
    fun _ ↦ Module.IsIdealCoreduced.of_surjective e.symm.toLinearMap e.symm.surjective⟩

/-- An `R`-linear equivalence preserves and reflects `Module.IsCoreducedModule`. -/
theorem isCoreducedModule_iff (e : M ≃ₗ[R] N) :
    Module.IsCoreducedModule R M ↔ Module.IsCoreducedModule R N :=
  ⟨fun h ↦ ⟨fun J ↦ (e.isIdealCoreduced_iff (I := J)).mp (h.isIdealCoreduced J)⟩,
    fun h ↦ ⟨fun J ↦ (e.isIdealCoreduced_iff (I := J)).mpr (h.isIdealCoreduced J)⟩⟩

end CommSemiringModule

end LinearEquiv

namespace Module

section CommSemiringModule

variable {R : Type*} [CommSemiring R] {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M]

/-- Binary direct products of `I`-reduced modules are `I`-reduced. -/
instance IsIdealReduced.instProd {N : Type*} [AddCommMonoid N] [Module R N] [IsIdealReduced I M]
    [IsIdealReduced I N] : IsIdealReduced I (M × N) where
  smul_eq_zero_of_sq_mem _ hx _ ha := Prod.ext
    (IsIdealReduced.smul_eq_zero (fun b hb ↦ congrArg Prod.fst (hx b hb)) ha)
    (IsIdealReduced.smul_eq_zero (fun b hb ↦ congrArg Prod.snd (hx b hb)) ha)

/-- A binary product `M × N` is `I`-reduced if and only if both factors are `I`-reduced. -/
theorem isIdealReduced_prod_iff {N : Type*} [AddCommMonoid N] [Module R N] :
    IsIdealReduced I (M × N) ↔ IsIdealReduced I M ∧ IsIdealReduced I N :=
  ⟨fun _ ↦ ⟨IsIdealReduced.of_injective (LinearMap.inl R M N) LinearMap.inl_injective,
      IsIdealReduced.of_injective (LinearMap.inr R M N) LinearMap.inr_injective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Binary direct products of reduced modules are reduced. -/
instance IsReducedModule.instProd {N : Type*} [AddCommMonoid N] [Module R N] [IsReducedModule R M]
    [IsReducedModule R N] : IsReducedModule R (M × N) where
  isIdealReduced _ := inferInstance

/-- A binary product `M × N` is reduced if and only if both factors are reduced. -/
theorem isReducedModule_prod_iff {N : Type*} [AddCommMonoid N] [Module R N] :
    IsReducedModule R (M × N) ↔ IsReducedModule R M ∧ IsReducedModule R N :=
  ⟨fun h ↦ ⟨⟨fun J ↦ ((isIdealReduced_prod_iff (I := J)).mp (h.isIdealReduced J)).1⟩,
      ⟨fun J ↦ ((isIdealReduced_prod_iff (I := J)).mp (h.isIdealReduced J)).2⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

private lemma smul_top_prod {N : Type*} [AddCommMonoid N] [Module R N] (J : Ideal R) :
    J • (⊤ : Submodule R (M × N)) = (J • (⊤ : Submodule R M)).prod (J • (⊤ : Submodule R N)) := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr _ _ ↦
    ⟨Submodule.smul_mem_smul hr Submodule.mem_top, Submodule.smul_mem_smul hr Submodule.mem_top⟩) ?_
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have h₁ : (x₁, (0 : N)) ∈ J • (⊤ : Submodule R (M × N)) :=
    Submodule.smul_top_le_comap_smul_top J (LinearMap.inl R M N) hx₁
  have h₂ : ((0 : M), x₂) ∈ J • (⊤ : Submodule R (M × N)) :=
    Submodule.smul_top_le_comap_smul_top J (LinearMap.inr R M N) hx₂
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using add_mem h₁ h₂

/-- Binary direct products of `I`-coreduced modules are `I`-coreduced. -/
instance IsIdealCoreduced.instProd {N : Type*} [AddCommMonoid N] [Module R N] [IsIdealCoreduced I M]
    [IsIdealCoreduced I N] : IsIdealCoreduced I (M × N) where
  smul_top_eq_sq_smul_top := by
    rw [smul_top_prod, smul_top_prod,
      ← IsIdealCoreduced.smul_top_eq_sq_smul_top (I := I) (M := M),
      ← IsIdealCoreduced.smul_top_eq_sq_smul_top (I := I) (M := N)]

/-- A binary product `M × N` is `I`-coreduced if and only if both factors are `I`-coreduced. -/
theorem isIdealCoreduced_prod_iff {N : Type*} [AddCommMonoid N] [Module R N] :
    IsIdealCoreduced I (M × N) ↔ IsIdealCoreduced I M ∧ IsIdealCoreduced I N :=
  ⟨fun _ ↦ ⟨IsIdealCoreduced.of_surjective (LinearMap.fst R M N) LinearMap.fst_surjective,
      IsIdealCoreduced.of_surjective (LinearMap.snd R M N) LinearMap.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Binary direct products of coreduced modules are coreduced. -/
instance IsCoreducedModule.instProd {N : Type*} [AddCommMonoid N] [Module R N]
    [IsCoreducedModule R M] [IsCoreducedModule R N] : IsCoreducedModule R (M × N) where
  isIdealCoreduced _ := inferInstance

/-- A binary product `M × N` is coreduced if and only if both factors are coreduced. -/
theorem isCoreducedModule_prod_iff {N : Type*} [AddCommMonoid N] [Module R N] :
    IsCoreducedModule R (M × N) ↔ IsCoreducedModule R M ∧ IsCoreducedModule R N :=
  ⟨fun h ↦ ⟨⟨fun J ↦ ((isIdealCoreduced_prod_iff (I := J)).mp (h.isIdealCoreduced J)).1⟩,
      ⟨fun J ↦ ((isIdealCoreduced_prod_iff (I := J)).mp (h.isIdealCoreduced J)).2⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-! ### Positive-exponent stabilization and `powerTorsion` collapse -/

private lemma smul_eq_zero_of_pow_succ_mem [IsIdealReduced I M] :
    ∀ (n : ℕ) ⦃m : M⦄, (∀ a ∈ I ^ (n + 1), a • m = 0) → ∀ a ∈ I, a • m = 0
  | 0, _, hm, a, ha => hm a (by rwa [pow_one])
  | n + 1, m, hm, a, ha => by
    have hmul : I * I ≤ (⊥ : Submodule R M).colon {m} := by
      refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, mul_smul]
      exact smul_eq_zero_of_pow_succ_mem n (m := y • m)
        (fun z hz ↦ by
          rw [← mul_smul]; exact hm (z * y) (pow_succ I (n + 1) ▸ Ideal.mul_mem_mul hz hy))
        x hx
    exact IsIdealReduced.smul_eq_zero
      (fun z hz ↦ by
        have hz' := hmul (sq I ▸ hz)
        rwa [Submodule.mem_colon_singleton, Submodule.mem_bot] at hz') ha

/-- Positive-power stabilization for `I`-reduced modules: for every nonzero exponent `k ≠ 0`,
`(0 :_M I ^ k) = (0 :_M I)`. -/
theorem IsIdealReduced.torsionBySet_pow_eq [IsIdealReduced I M] {k : ℕ} (hk : k ≠ 0) :
    Submodule.torsionBySet R M ↑(I ^ k) = Submodule.torsionBySet R M I := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine le_antisymm ?_
    (Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_self (Nat.succ_ne_zero n)))
  intro m hm
  rw [Submodule.mem_torsionBySet_iff] at hm ⊢
  rintro ⟨a, ha⟩
  exact smul_eq_zero_of_pow_succ_mem n (fun b hb ↦ hm ⟨b, hb⟩) a ha

/-- Every `I`-reduced module is `I ^ k`-reduced for every `k : ℕ`. -/
theorem IsIdealReduced.pow [IsIdealReduced I M] (k : ℕ) : IsIdealReduced (I ^ k) M := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, Ideal.one_eq_top]; infer_instance
  · rw [isIdealReduced_iff_torsionBySet_eq, ← pow_mul, IsIdealReduced.torsionBySet_pow_eq hk,
      IsIdealReduced.torsionBySet_pow_eq (mul_ne_zero hk (by decide))]

/-- For an `I`-reduced module `M`, the `I`-power torsion submodule `I.powerTorsion M` collapses to
`Submodule.torsionBySet R M I`. -/
theorem IsIdealReduced.powerTorsion_eq_torsionBySet [IsIdealReduced I M] :
    I.powerTorsion M = Submodule.torsionBySet R M I := by
  refine le_antisymm ?_ (I.torsionBySet_le_powerTorsion M)
  rw [Ideal.powerTorsion_def, iSup_le_iff]
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · intro m hm
    rw [Submodule.mem_torsionBySet_iff] at hm
    have hm0 : m = 0 := by simpa only [one_smul] using hm ⟨1, by simp⟩
    exact hm0 ▸ zero_mem _
  · rw [IsIdealReduced.torsionBySet_pow_eq hn]

/-- In an `I`-reduced module `M`, `I • (⊤ : Submodule R (I.powerTorsion M)) = ⊥`. -/
theorem IsIdealReduced.smul_top_powerTorsion_eq_bot [IsIdealReduced I M] :
    I • (⊤ : Submodule R (I.powerTorsion M)) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  rintro a ha ⟨m, hm⟩ _
  rw [IsIdealReduced.powerTorsion_eq_torsionBySet, Submodule.mem_torsionBySet_iff] at hm
  exact (Submodule.mem_bot R).mpr (Subtype.ext (hm ⟨a, ha⟩))

/-- In an `I`-reduced module `M`, `I • I.powerTorsion M = ⊥`. -/
theorem IsIdealReduced.smul_powerTorsion_eq_bot [IsIdealReduced I M] :
    I • I.powerTorsion M = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  intro a ha m hm
  rw [IsIdealReduced.powerTorsion_eq_torsionBySet, Submodule.mem_torsionBySet_iff] at hm
  exact (Submodule.mem_bot R).mpr (hm ⟨a, ha⟩)

/-- For every `I`-reduced module `M`, `I.powerTorsion M` is `I`-coreduced. -/
instance IsIdealReduced.instIsIdealCoreducedPowerTorsion [IsIdealReduced I M] :
    IsIdealCoreduced I (I.powerTorsion M) :=
  IsIdealCoreduced.of_smul_top_eq_bot IsIdealReduced.smul_top_powerTorsion_eq_bot

private lemma pow_succ_smul_top_eq [IsIdealCoreduced I M] :
    ∀ n : ℕ, (I ^ (n + 1)) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M)
  | 0 => by rw [pow_one]
  | n + 1 => by
    rw [pow_succ', Submodule.mul_smul, pow_succ_smul_top_eq n, ← Submodule.mul_smul, ← sq,
      ← IsIdealCoreduced.smul_top_eq_sq_smul_top]

/-- Positive-power stabilization for `I`-coreduced modules: for every nonzero exponent `k ≠ 0`,
`(I ^ k) • ⊤ = I • ⊤`. -/
theorem IsIdealCoreduced.pow_smul_top_eq [IsIdealCoreduced I M] {k : ℕ} (hk : k ≠ 0) :
    (I ^ k) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact pow_succ_smul_top_eq n

/-- Every `I`-coreduced module is `I ^ k`-coreduced for every `k : ℕ`. -/
theorem IsIdealCoreduced.pow [IsIdealCoreduced I M] (k : ℕ) : IsIdealCoreduced (I ^ k) M := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, Ideal.one_eq_top]; infer_instance
  · rw [isIdealCoreduced_iff, ← pow_mul, IsIdealCoreduced.pow_smul_top_eq hk,
      IsIdealCoreduced.pow_smul_top_eq (mul_ne_zero hk (by decide))]

end CommSemiringModule

section SelfReduced

variable {R : Type*} [CommSemiring R]

/-- A commutative semiring `R` viewed as an `R`-module over itself is a reduced module if and only
if `R` is a reduced semiring. -/
theorem isReducedModule_self_iff : IsReducedModule R R ↔ IsReduced R := by
  refine ⟨fun h ↦ ⟨fun r ⟨n, hn⟩ ↦ ?_⟩, fun h ↦ ⟨fun I ↦ ⟨fun m hm a ha ↦ ?_⟩⟩⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero] at hn; rw [← mul_one r, hn, mul_zero]
    · have : IsIdealReduced (Ideal.span {r}) R := h.isIdealReduced _
      have h1 : (1 : R) ∈ Submodule.torsionBySet R R ↑((Ideal.span {r}) ^ n) := by
        rw [Ideal.span_singleton_pow, hn, Ideal.span_singleton_zero, Submodule.mem_torsionBySet_iff]
        rintro ⟨a, ha⟩; change a • (1 : R) = 0; rw [Ideal.mem_bot.mp ha, zero_smul]
      rw [IsIdealReduced.torsionBySet_pow_eq (I := Ideal.span {r}) hn0,
        Submodule.mem_torsionBySet_iff] at h1
      simpa only [smul_eq_mul, mul_one] using h1 ⟨r, Ideal.mem_span_singleton_self r⟩
  · rw [smul_eq_mul]
    have ha2 : (a ^ 2) * m = 0 := by
      simpa only [smul_eq_mul] using hm (a ^ 2) (Ideal.pow_mem_pow ha 2)
    refine h.eq_zero (a * m) ⟨2, ?_⟩
    have hmul : (a * m) ^ 2 = ((a ^ 2) * m) * m := by ring
    rw [hmul, ha2, zero_mul]

/-- Every reduced commutative semiring `R` is a reduced `R`-module over itself. -/
instance IsReducedModule.instSelf [IsReduced R] : IsReducedModule R R :=
  isReducedModule_self_iff.mpr ‹_›

end SelfReduced

/-! ### Quotients, semiprime submodule bridge, and 5-way characterizations over `[CommRing R]` -/

section CommRing

variable {R : Type*} [CommRing R]

private lemma smul_quotient_mk (I : Ideal R) (a r : R) :
    a • Ideal.Quotient.mk I r = Ideal.Quotient.mk I (a * r) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

section ImplicitModule

variable {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

/-- Every quotient of an `I`-coreduced module over a commutative ring is `I`-coreduced. -/
instance IsIdealCoreduced.quotient [IsIdealCoreduced I M] (N : Submodule R M) :
    IsIdealCoreduced I (M ⧸ N) :=
  IsIdealCoreduced.of_surjective N.mkQ (Submodule.mkQ_surjective N)

/-- Every quotient of a coreduced module over a commutative ring is coreduced. -/
instance IsCoreducedModule.quotient [IsCoreducedModule R M] (N : Submodule R M) :
    IsCoreducedModule R (M ⧸ N) where
  isIdealCoreduced _ := inferInstance

/-- If `M ⧸ P` is `I`-reduced and `I ^ 2 ≤ (P :_R M)`, then `I ≤ (P :_R M)`. -/
theorem IsIdealReduced.le_colon_univ_of_sq_le {P : Submodule R M} [IsIdealReduced I (M ⧸ P)]
    (h : I ^ 2 ≤ P.colon Set.univ) : I ≤ P.colon Set.univ := by
  intro a ha
  rw [Submodule.mem_colon_univ_iff]
  intro m
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  refine IsIdealReduced.smul_eq_zero (I := I) (m := Submodule.Quotient.mk (p := P) m)
    (fun b hb ↦ ?_) ha
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_colon_univ_iff.mp (h hb) m

end ImplicitModule

end CommRing

end Module

namespace Submodule

/-- Over a commutative ring `R`, a submodule `P` of an `R`-module `M` is semiprime if and only if
`P ≠ ⊤` and the quotient `M ⧸ P` is a reduced `R`-module. -/
theorem isSemiprime_iff_isReducedModule_quotient {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {P : Submodule R M} :
    P.IsSemiprime ↔ P ≠ ⊤ ∧ Module.IsReducedModule R (M ⧸ P) := by
  rw [Submodule.isSemiprime_iff, Module.isReducedModule_iff]
  refine and_congr_right fun _ ↦ ⟨fun h J ↦ ⟨fun y hy a ha ↦ ?_⟩, fun h r x hrx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine h ?_
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hy (a ^ 2) (Ideal.pow_mem_pow ha 2)
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    refine (h (Ideal.span {r})).smul_eq_zero (m := Submodule.Quotient.mk (p := P) x)
      (fun b hb ↦ ?_) (Ideal.mem_span_singleton_self r)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mul_smul]
    exact P.smul_mem c hrx

end Submodule

namespace Module

section CommRing

variable {R : Type*} [CommRing R]

section ImplicitModule

variable {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

private lemma smul_homQuotient_eq_zero {a : R} (ha : a ∈ I) (f : (R ⧸ I) →ₗ[R] M) : a • f = 0 := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.smul_apply, LinearMap.zero_apply, ← map_smul, smul_quotient_mk,
    (Ideal.Quotient.eq_zero_iff_mem).mpr (I.mul_mem_right r ha), map_zero]

private lemma smul_tensorQuotient_eq_zero {a : R} (ha : a ∈ I) (z : (R ⧸ I) ⊗[R] M) :
    a • z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul y m =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [TensorProduct.smul_tmul', smul_quotient_mk,
      (Ideal.Quotient.eq_zero_iff_mem).mpr (I.mul_mem_right r ha), TensorProduct.zero_tmul]
  | add _ _ hx hy => rw [smul_add, hx, hy, add_zero]

/-- For an `I`-coreduced module `M`, the kernel of `AdicCompletion.of I M` equals `I • ⊤`. -/
theorem IsIdealCoreduced.ker_of_adicCompletion [IsIdealCoreduced I M] :
    LinearMap.ker (AdicCompletion.of I M) = I • (⊤ : Submodule R M) := by
  ext m
  rw [LinearMap.mem_ker, AdicCompletion.ext_iff]
  refine ⟨fun h ↦ ?_, fun hm n ↦ ?_⟩
  · have h1 := h 1
    rwa [AdicCompletion.of_apply, AdicCompletion.val_zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, pow_one] at h1
  · rw [AdicCompletion.of_apply, AdicCompletion.val_zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
    · rwa [IsIdealCoreduced.pow_smul_top_eq hn]

/-- For an `I`-coreduced module `M` (over an arbitrary ideal `I`), the canonical map
`AdicCompletion.of I M : M →ₗ[R] AdicCompletion I M` is surjective. -/
theorem IsIdealCoreduced.of_surjective_adicCompletion [IsIdealCoreduced I M] :
    Function.Surjective (AdicCompletion.of I M) := by
  intro x
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (x.val 1)
  refine ⟨m, AdicCompletion.ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have : Subsingleton (M ⧸ (I ^ 0 • ⊤ : Submodule R M)) := by
      rw [Submodule.Quotient.subsingleton_iff, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Subsingleton.elim _ _
  · have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    obtain ⟨mn, hmn⟩ := Submodule.mkQ_surjective _ (x.val n)
    have hcompat : AdicCompletion.transitionMap I M h1n (x.val n) = x.val 1 := x.property h1n
    rw [← hmn, ← hm, AdicCompletion.transitionMap, Submodule.factorPow, Submodule.factor_mk,
      Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hcompat
    rw [pow_one, ← IsIdealCoreduced.pow_smul_top_eq (M := M) hn, ← Submodule.Quotient.eq] at hcompat
    rw [AdicCompletion.of_apply, Submodule.mkQ_apply, ← hmn, Submodule.mkQ_apply, hcompat]

/-- Every `I`-coreduced module is `I`-adically precomplete without finite generation of `I`. -/
theorem IsIdealCoreduced.isPrecomplete [IsIdealCoreduced I M] : IsPrecomplete I M :=
  AdicCompletion.of_surjective_iff.mp IsIdealCoreduced.of_surjective_adicCompletion

/-- For an `I`-coreduced module `M`, the ideal `I` annihilates `AdicCompletion I M`. -/
theorem IsIdealCoreduced.smul_top_adicCompletion_eq_bot [IsIdealCoreduced I M] :
    I • (⊤ : Submodule R (AdicCompletion I M)) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  intro a ha x _
  obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x
  rw [Submodule.mem_bot, ← map_smul, ← LinearMap.mem_ker, IsIdealCoreduced.ker_of_adicCompletion]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

/-- For every `I`-coreduced module `M`, `AdicCompletion I M` is `I`-reduced. -/
instance IsIdealCoreduced.instIsIdealReducedAdicCompletion [IsIdealCoreduced I M] :
    IsIdealReduced I (AdicCompletion I M) :=
  IsIdealReduced.of_smul_top_eq_bot IsIdealCoreduced.smul_top_adicCompletion_eq_bot

end ImplicitModule

/-! ### Canonical equivalences and five-way `TFAE` characterizations -/

/-- For an `I`-reduced module `M` over a commutative ring `R`, `I.powerTorsion M` is canonically
`R`-linearly isomorphic to `(R ⧸ I) →ₗ[R] M` via `r + I ↦ r • x` and evaluation at `1`. -/
@[expose]
noncomputable def IsIdealReduced.powerTorsionEquivHomQuotient (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [IsIdealReduced I M] :
    I.powerTorsion M ≃ₗ[R] ((R ⧸ I) →ₗ[R] M) :=
  LinearEquiv.ofEq (I.powerTorsion M) (Submodule.torsionBySet R M I)
    IsIdealReduced.powerTorsion_eq_torsionBySet ≪≫ₗ
    (I.quotientLinearMapEquivTorsionBySet M).symm

/-- Definitional unfolding of `IsIdealReduced.powerTorsionEquivHomQuotient`. -/
theorem IsIdealReduced.powerTorsionEquivHomQuotient_def (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [IsIdealReduced I M] :
    IsIdealReduced.powerTorsionEquivHomQuotient I M =
      (LinearEquiv.ofEq (I.powerTorsion M) (Submodule.torsionBySet R M I)
        IsIdealReduced.powerTorsion_eq_torsionBySet ≪≫ₗ
        (I.quotientLinearMapEquivTorsionBySet M).symm) :=
  rfl

/-- For an `I`-coreduced module `M` over a commutative ring `R`, level-`1` evaluation induces a
canonical `R`-linear isomorphism `AdicCompletion I M ≃ₗ[R] M ⧸ (I • ⊤)`. -/
@[expose]
noncomputable def IsIdealCoreduced.adicCompletionEquivQuotient (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [IsIdealCoreduced I M] :
    AdicCompletion I M ≃ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) :=
  LinearEquiv.ofLinearMap
    ((Submodule.quotEquivOfEq (I ^ 1 • (⊤ : Submodule R M)) (I • (⊤ : Submodule R M))
      (by rw [pow_one])).toLinearMap ∘ₗ AdicCompletion.eval I M 1)
    ((I • (⊤ : Submodule R M)).liftQ (AdicCompletion.of I M)
      (le_of_eq IsIdealCoreduced.ker_of_adicCompletion.symm))
    (LinearMap.ext fun y ↦ by obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y; simp)
    (LinearMap.ext fun x ↦ by
      obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x; simp)

/-- Definitional unfolding of `IsIdealCoreduced.adicCompletionEquivQuotient`. -/
theorem IsIdealCoreduced.adicCompletionEquivQuotient_def (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] :
    IsIdealCoreduced.adicCompletionEquivQuotient I M =
      LinearEquiv.ofLinearMap
        ((Submodule.quotEquivOfEq (I ^ 1 • (⊤ : Submodule R M)) (I • (⊤ : Submodule R M))
          (by rw [pow_one])).toLinearMap ∘ₗ AdicCompletion.eval I M 1)
        ((I • (⊤ : Submodule R M)).liftQ (AdicCompletion.of I M)
          (le_of_eq IsIdealCoreduced.ker_of_adicCompletion.symm))
        (LinearMap.ext fun y ↦ by obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y; simp)
        (LinearMap.ext fun x ↦ by
          obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x; simp) :=
  rfl

/-- For an `I`-coreduced module `M` over a commutative ring `R`, `AdicCompletion I M` is
canonically `R`-linearly isomorphic to `(R ⧸ I) ⊗[R] M` without finite generation of `I`. -/
@[expose]
noncomputable def IsIdealCoreduced.adicCompletionEquivTensorQuotient (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [IsIdealCoreduced I M] :
    AdicCompletion I M ≃ₗ[R] ((R ⧸ I) ⊗[R] M) :=
  IsIdealCoreduced.adicCompletionEquivQuotient I M ≪≫ₗ
    (TensorProduct.quotTensorEquivQuotSMul M I).symm

/-- Definitional unfolding of `IsIdealCoreduced.adicCompletionEquivTensorQuotient`. -/
theorem IsIdealCoreduced.adicCompletionEquivTensorQuotient_def (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [IsIdealCoreduced I M] :
    IsIdealCoreduced.adicCompletionEquivTensorQuotient I M =
      (IsIdealCoreduced.adicCompletionEquivQuotient I M ≪≫ₗ
        (TensorProduct.quotTensorEquivQuotSMul M I).symm) :=
  rfl

section EquivAPI

variable {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

/-- Evaluation of `IsIdealReduced.powerTorsionEquivHomQuotient I M x` on `Ideal.Quotient.mk I r`. -/
@[simp]
theorem IsIdealReduced.powerTorsionEquivHomQuotient_apply_mk [IsIdealReduced I M]
    (x : I.powerTorsion M) (r : R) :
    IsIdealReduced.powerTorsionEquivHomQuotient I M x (Ideal.Quotient.mk I r) = r • (x : M) := by
  simp [IsIdealReduced.powerTorsionEquivHomQuotient_def]

/-- Evaluation of `IsIdealReduced.powerTorsionEquivHomQuotient I M x` at `1 : R ⧸ I`. -/
@[simp]
theorem IsIdealReduced.powerTorsionEquivHomQuotient_apply_one [IsIdealReduced I M]
    (x : I.powerTorsion M) :
    IsIdealReduced.powerTorsionEquivHomQuotient I M x 1 = (x : M) := by
  rw [← map_one (Ideal.Quotient.mk I), IsIdealReduced.powerTorsionEquivHomQuotient_apply_mk,
    one_smul]

/-- Inverse of `IsIdealReduced.powerTorsionEquivHomQuotient I M` evaluates a linear map at `1`. -/
@[simp]
theorem IsIdealReduced.coe_powerTorsionEquivHomQuotient_symm_apply [IsIdealReduced I M]
    (f : (R ⧸ I) →ₗ[R] M) :
    ((IsIdealReduced.powerTorsionEquivHomQuotient I M).symm f : M) = f 1 := by
  simp [IsIdealReduced.powerTorsionEquivHomQuotient_def]

/-- `IsIdealReduced I M` holds if and only if `(R ⧸ I) →ₗ[R] M` and `(R ⧸ (I ^ 2)) →ₗ[R] M` are
`R`-linearly isomorphic. -/
theorem isIdealReduced_iff_nonempty_homQuotient_linearEquiv :
    IsIdealReduced I M ↔ Nonempty (((R ⧸ I) →ₗ[R] M) ≃ₗ[R] ((R ⧸ (I ^ 2)) →ₗ[R] M)) := by
  refine ⟨fun _ ↦ ⟨I.quotientLinearMapEquivTorsionBySet M ≪≫ₗ
      LinearEquiv.ofEq _ _ (isIdealReduced_iff_torsionBySet_eq.mp ‹_›) ≪≫ₗ
      ((I ^ 2).quotientLinearMapEquivTorsionBySet M).symm⟩,
    fun ⟨e⟩ ↦ ⟨fun m hm a ha ↦ ?_⟩⟩
  let x : Submodule.torsionBySet R M ↑(I ^ 2) :=
    ⟨m, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨b, hb⟩ ↦ hm b hb⟩
  let g : (R ⧸ (I ^ 2)) →ₗ[R] M := ((I ^ 2).quotientLinearMapEquivTorsionBySet M).symm x
  have hg1 : g 1 = m := by
    simpa only [g, LinearEquiv.apply_symm_apply] using
      (Ideal.coe_quotientLinearMapEquivTorsionBySet_apply (I ^ 2) M g).symm
  have hag : a • g = 0 := by
    rw [← e.apply_symm_apply g, ← map_smul, smul_homQuotient_eq_zero ha, map_zero]
  rw [← hg1, ← LinearMap.smul_apply, hag, LinearMap.zero_apply]

/-- `IsIdealReduced I M` holds if and only if `I.powerTorsion M` is `R`-linearly isomorphic to
`(R ⧸ I) →ₗ[R] M`. -/
theorem isIdealReduced_iff_nonempty_powerTorsion_linearEquiv :
    IsIdealReduced I M ↔ Nonempty (I.powerTorsion M ≃ₗ[R] ((R ⧸ I) →ₗ[R] M)) := by
  refine ⟨fun _ ↦ ⟨IsIdealReduced.powerTorsionEquivHomQuotient I M⟩,
    fun ⟨e⟩ ↦ ⟨fun m hm a ha ↦ ?_⟩⟩
  let x : I.powerTorsion M := ⟨m, Ideal.mem_powerTorsion_iff.mpr ⟨2, hm⟩⟩
  have hax : a • x = 0 := e.injective <| by rw [map_smul, map_zero, smul_homQuotient_eq_zero ha]
  exact congrArg Subtype.val hax

/-- `IsIdealReduced I M` holds if and only if `I • (⊤ : Submodule R (I.powerTorsion M)) = ⊥`. -/
theorem isIdealReduced_iff_smul_top_powerTorsion_eq_bot :
    IsIdealReduced I M ↔ I • (⊤ : Submodule R (I.powerTorsion M)) = ⊥ := by
  refine ⟨fun _ ↦ IsIdealReduced.smul_top_powerTorsion_eq_bot, fun h ↦ ⟨fun m hm a ha ↦ ?_⟩⟩
  let x : I.powerTorsion M := ⟨m, Ideal.mem_powerTorsion_iff.mpr ⟨2, hm⟩⟩
  have hmem : a • x ∈ I • (⊤ : Submodule R (I.powerTorsion M)) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  rw [h, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

/-- `IsIdealReduced I M` holds if and only if `I • I.powerTorsion M = ⊥`. -/
theorem isIdealReduced_iff_smul_powerTorsion_eq_bot :
    IsIdealReduced I M ↔ I • I.powerTorsion M = ⊥ := by
  refine ⟨fun _ ↦ IsIdealReduced.smul_powerTorsion_eq_bot, fun h ↦ ⟨fun m hm a ha ↦ ?_⟩⟩
  have ham : a • m ∈ I • I.powerTorsion M :=
    Submodule.smul_mem_smul ha (Ideal.mem_powerTorsion_iff.mpr ⟨2, hm⟩)
  rwa [h, Submodule.mem_bot] at ham

/-- Forward formula for `IsIdealCoreduced.adicCompletionEquivQuotient` via `AdicCompletion.eval`. -/
@[simp]
theorem IsIdealCoreduced.adicCompletionEquivQuotient_apply [IsIdealCoreduced I M]
    (x : AdicCompletion I M) :
    IsIdealCoreduced.adicCompletionEquivQuotient I M x =
      Submodule.quotEquivOfEq (I ^ 1 • (⊤ : Submodule R M)) (I • (⊤ : Submodule R M))
        (by rw [pow_one]) (AdicCompletion.eval I M 1 x) :=
  rfl

/-- Applying `IsIdealCoreduced.adicCompletionEquivQuotient I M` to `AdicCompletion.of I M m`
yields `Submodule.Quotient.mk m`. -/
theorem IsIdealCoreduced.adicCompletionEquivQuotient_of [IsIdealCoreduced I M] (m : M) :
    IsIdealCoreduced.adicCompletionEquivQuotient I M (AdicCompletion.of I M m) =
      Submodule.Quotient.mk m :=
  rfl

/-- Inverse evaluation of `IsIdealCoreduced.adicCompletionEquivQuotient I M` on a quotient class. -/
@[simp]
theorem IsIdealCoreduced.adicCompletionEquivQuotient_symm_apply_mk [IsIdealCoreduced I M] (m : M) :
    (IsIdealCoreduced.adicCompletionEquivQuotient I M).symm (Submodule.Quotient.mk m) =
      AdicCompletion.of I M m :=
  rfl

/-- `IsIdealCoreduced.adicCompletionEquivTensorQuotient` maps `AdicCompletion.of I M m` to
`1 ⊗ₜ[R] m`. -/
theorem IsIdealCoreduced.adicCompletionEquivTensorQuotient_of [IsIdealCoreduced I M] (m : M) :
    IsIdealCoreduced.adicCompletionEquivTensorQuotient I M (AdicCompletion.of I M m) =
      1 ⊗ₜ[R] m := by
  rw [IsIdealCoreduced.adicCompletionEquivTensorQuotient_def, LinearEquiv.trans_apply,
    IsIdealCoreduced.adicCompletionEquivQuotient_of, TensorProduct.quotTensorEquivQuotSMul_symm_mk]

/-- Inverse of `IsIdealCoreduced.adicCompletionEquivTensorQuotient` on a pure tensor
`(r + I) ⊗ₜ[R] m`. -/
@[simp]
theorem IsIdealCoreduced.adicCompletionEquivTensorQuotient_symm_tmul_mk [IsIdealCoreduced I M]
    (r : R) (m : M) :
    (IsIdealCoreduced.adicCompletionEquivTensorQuotient I M).symm
      (Ideal.Quotient.mk I r ⊗ₜ[R] m) = AdicCompletion.of I M (r • m) := by
  simp [IsIdealCoreduced.adicCompletionEquivTensorQuotient_def]

/-- Inverse of `IsIdealCoreduced.adicCompletionEquivTensorQuotient` on `1 ⊗ₜ[R] m`. -/
@[simp]
theorem IsIdealCoreduced.adicCompletionEquivTensorQuotient_symm_one_tmul [IsIdealCoreduced I M]
    (m : M) :
    (IsIdealCoreduced.adicCompletionEquivTensorQuotient I M).symm (1 ⊗ₜ[R] m) =
      AdicCompletion.of I M m := by
  rw [← map_one (Ideal.Quotient.mk I),
    IsIdealCoreduced.adicCompletionEquivTensorQuotient_symm_tmul_mk, one_smul]

/-- `IsIdealCoreduced I M` holds if and only if `(R ⧸ I) ⊗[R] M` and `(R ⧸ (I ^ 2)) ⊗[R] M` are
`R`-linearly isomorphic. -/
theorem isIdealCoreduced_iff_nonempty_tensorQuotient_linearEquiv :
    IsIdealCoreduced I M ↔ Nonempty (((R ⧸ I) ⊗[R] M) ≃ₗ[R] ((R ⧸ (I ^ 2)) ⊗[R] M)) := by
  refine ⟨fun h ↦ ⟨TensorProduct.quotTensorEquivQuotSMul M I ≪≫ₗ
      Submodule.quotEquivOfEq _ _ h.smul_top_eq_sq_smul_top ≪≫ₗ
      (TensorProduct.quotTensorEquivQuotSMul M (I ^ 2)).symm⟩,
    fun ⟨e⟩ ↦ isIdealCoreduced_iff_smul_top_le.mpr ?_⟩
  rw [Submodule.smul_le]
  intro a ha m _
  let e' : (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] (M ⧸ ((I ^ 2) • (⊤ : Submodule R M))) :=
    (TensorProduct.quotTensorEquivQuotSMul M I).symm ≪≫ₗ e ≪≫ₗ
      TensorProduct.quotTensorEquivQuotSMul M (I ^ 2)
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  let y : M ⧸ ((I ^ 2) • (⊤ : Submodule R M)) := Submodule.Quotient.mk m
  change a • y = 0
  have ha0 : a • e'.symm y = 0 := by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e'.symm y)
    rw [← hx, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  rw [← e'.apply_symm_apply y, ← map_smul, ha0, map_zero]

/-- `IsIdealCoreduced I M` holds if and only if `AdicCompletion I M` is `R`-linearly isomorphic to
`(R ⧸ I) ⊗[R] M`. -/
theorem isIdealCoreduced_iff_nonempty_adicCompletion_linearEquiv :
    IsIdealCoreduced I M ↔ Nonempty (AdicCompletion I M ≃ₗ[R] ((R ⧸ I) ⊗[R] M)) := by
  refine ⟨fun _ ↦ ⟨IsIdealCoreduced.adicCompletionEquivTensorQuotient I M⟩,
    fun ⟨e⟩ ↦ isIdealCoreduced_iff_smul_top_le.mpr ?_⟩
  rw [Submodule.smul_le]
  intro a ha m _
  have haof : a • AdicCompletion.of I M m = 0 := e.injective <| by
    rw [map_smul, map_zero, smul_tensorQuotient_eq_zero ha]
  have h2 := congrArg (fun u : AdicCompletion I M ↦ u.val 2) haof
  rwa [← map_smul, AdicCompletion.of_apply, AdicCompletion.val_zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h2

/-- `IsIdealCoreduced I M` holds if and only if `I • (⊤ : Submodule R (AdicCompletion I M)) = ⊥`. -/
theorem isIdealCoreduced_iff_smul_top_adicCompletion_eq_bot :
    IsIdealCoreduced I M ↔ I • (⊤ : Submodule R (AdicCompletion I M)) = ⊥ := by
  refine ⟨fun _ ↦ IsIdealCoreduced.smul_top_adicCompletion_eq_bot,
    fun h ↦ isIdealCoreduced_iff_smul_top_le.mpr ?_⟩
  rw [Submodule.smul_le]
  intro a ha m _
  have hmem : a • AdicCompletion.of I M m ∈ I • (⊤ : Submodule R (AdicCompletion I M)) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  rw [h, Submodule.mem_bot, ← map_smul] at hmem
  have h2 := congrArg (fun u : AdicCompletion I M ↦ u.val 2) hmem
  rwa [AdicCompletion.of_apply, AdicCompletion.val_zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h2

end EquivAPI

/-- Five-way characterization of `Module.IsIdealReduced I M` (Ssevviiri 2024). -/
theorem isIdealReduced_tfae (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    List.TFAE
      [ IsIdealReduced I M,
        Submodule.torsionBySet R M I = Submodule.torsionBySet R M ↑(I ^ 2),
        Nonempty (((R ⧸ I) →ₗ[R] M) ≃ₗ[R] ((R ⧸ (I ^ 2)) →ₗ[R] M)),
        Nonempty (I.powerTorsion M ≃ₗ[R] ((R ⧸ I) →ₗ[R] M)),
        I • (⊤ : Submodule R (I.powerTorsion M)) = ⊥ ] := by
  tfae_have 1 ↔ 2 := isIdealReduced_iff_torsionBySet_eq
  tfae_have 1 ↔ 3 := isIdealReduced_iff_nonempty_homQuotient_linearEquiv
  tfae_have 1 ↔ 4 := isIdealReduced_iff_nonempty_powerTorsion_linearEquiv
  tfae_have 1 ↔ 5 := isIdealReduced_iff_smul_top_powerTorsion_eq_bot
  tfae_finish

/-- Five-way characterization of `Module.IsIdealCoreduced I M` over an arbitrary ideal `I`
(Ssevviiri 2024). -/
theorem isIdealCoreduced_tfae (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    List.TFAE
      [ IsIdealCoreduced I M,
        I • (⊤ : Submodule R M) = (I ^ 2) • (⊤ : Submodule R M),
        Nonempty (((R ⧸ I) ⊗[R] M) ≃ₗ[R] ((R ⧸ (I ^ 2)) ⊗[R] M)),
        Nonempty (AdicCompletion I M ≃ₗ[R] ((R ⧸ I) ⊗[R] M)),
        I • (⊤ : Submodule R (AdicCompletion I M)) = ⊥ ] := by
  tfae_have 1 ↔ 2 := isIdealCoreduced_iff
  tfae_have 1 ↔ 3 := isIdealCoreduced_iff_nonempty_tensorQuotient_linearEquiv
  tfae_have 1 ↔ 4 := isIdealCoreduced_iff_nonempty_adicCompletion_linearEquiv
  tfae_have 1 ↔ 5 := isIdealCoreduced_iff_smul_top_adicCompletion_eq_bot
  tfae_finish

end CommRing

/-! ### Concrete separating witnesses over `ℤ`, `ℤ ⧸ Ideal.span {(4 : ℤ)}`, and `ZMod 6` -/

section Witnesses

/-- `ℤ` viewed as a `ℤ`-module over itself is a reduced `ℤ`-module. -/
theorem isReducedModule_int : IsReducedModule ℤ ℤ := inferInstance

private lemma span_two_sq_int : (Ideal.span {(2 : ℤ)}) ^ 2 = Ideal.span {(4 : ℤ)} := by
  rw [Ideal.span_singleton_pow]; norm_num

/-- `ℤ` is not `(2)`-coreduced (`(2) • ⊤ ≠ (2)^2 • ⊤` in `ℤ`). -/
theorem not_isIdealCoreduced_span_two_int : ¬ IsIdealCoreduced (Ideal.span {(2 : ℤ)}) ℤ := by
  rw [isIdealCoreduced_iff, span_two_sq_int]
  intro h
  have h2 : (2 : ℤ) ∈ (Ideal.span {(2 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ ℤ) := by
    simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (2 : ℤ))
        (Submodule.mem_top : (1 : ℤ) ∈ (⊤ : Submodule ℤ ℤ))
  rw [h, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h2
  omega

/-- `ℤ` is not a coreduced `ℤ`-module, separating `IsReducedModule` from `IsCoreducedModule`. -/
theorem not_isCoreducedModule_int : ¬ IsCoreducedModule ℤ ℤ :=
  fun h ↦ not_isIdealCoreduced_span_two_int (h.isIdealCoreduced _)

private lemma smul_top_span_four_quotient_four_eq_bot :
    (Ideal.span {(4 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  intro a ha y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Submodule.mem_bot, smul_quotient_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right x _ ha

/-- `ℤ ⧸ (4)` is `(4)`-reduced as a `ℤ`-module. -/
theorem isIdealReduced_span_four_quotient_four_int :
    IsIdealReduced (Ideal.span {(4 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
  IsIdealReduced.of_smul_top_eq_bot smul_top_span_four_quotient_four_eq_bot

/-- `ℤ ⧸ (4)` is `(4)`-coreduced as a `ℤ`-module. -/
theorem isIdealCoreduced_span_four_quotient_four_int :
    IsIdealCoreduced (Ideal.span {(4 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
  IsIdealCoreduced.of_smul_top_eq_bot smul_top_span_four_quotient_four_eq_bot

/-- `ℤ ⧸ (4)` is `(3)`-reduced as a `ℤ`-module. -/
theorem isIdealReduced_span_three_quotient_four_int :
    IsIdealReduced (Ideal.span {(3 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  refine ⟨fun y hy a _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h9 : (9 : ℤ) ∈ (Ideal.span {(3 : ℤ)}) ^ 2 := by
    rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  have hx9 := hy 9 h9
  rw [smul_quotient_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx9
  have hx4 : (4 : ℤ) ∣ x := by omega
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx4), smul_zero]

/-- `ℤ ⧸ (4)` is `(3)`-coreduced as a `ℤ`-module. -/
theorem isIdealCoreduced_span_three_quotient_four_int :
    IsIdealCoreduced (Ideal.span {(3 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  refine IsIdealCoreduced.of_smul_top_eq_top (eq_top_iff.mpr fun y _ ↦ ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmem : (3 : ℤ) • Ideal.Quotient.mk (Ideal.span {(4 : ℤ)}) (-x) ∈
      (Ideal.span {(3 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) :=
    Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 3) Submodule.mem_top
  have heq : (3 : ℤ) • Ideal.Quotient.mk (Ideal.span {(4 : ℤ)}) (-x) =
      Ideal.Quotient.mk (Ideal.span {(4 : ℤ)}) x := by
    rw [smul_quotient_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨-x, by ring⟩
  rwa [heq] at hmem

/-- `ℤ ⧸ (4)` is `(2)`-power torsion: `(2).powerTorsion (ℤ ⧸ (4)) = ⊤`. -/
theorem powerTorsion_span_two_quotient_four_eq_top :
    (Ideal.span {(2 : ℤ)}).powerTorsion (ℤ ⧸ Ideal.span {(4 : ℤ)}) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  refine Ideal.mem_powerTorsion_iff.mpr ⟨2, fun a ha ↦ ?_⟩
  rw [span_two_sq_int] at ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [smul_quotient_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right x _ ha

/-- `ℤ ⧸ (4)` is `(2)`-adically complete (`IsAdicComplete (Ideal.span {(2 : ℤ)}) (ℤ ⧸ (4))`). -/
theorem isAdicComplete_span_two_quotient_four_int :
    IsAdicComplete (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  have hsq : ((Ideal.span {(2 : ℤ)} : Ideal ℤ) ^ 2) •
      (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) = ⊥ := by
    rw [span_two_sq_int]; exact smul_top_span_four_quotient_four_eq_bot
  refine { haus' := fun x hx ↦ ?_, prec' := fun f hf ↦ ⟨f 2, fun n ↦ ?_⟩ }
  · have hx2 := hx 2; rwa [hsq, SModEq.bot] at hx2
  · rcases le_or_gt n 2 with hn | hn
    · exact hf hn
    · have h2n := hf (le_of_lt hn); rw [hsq, SModEq.bot] at h2n; rw [← h2n]; rfl

/-- `ℤ ⧸ (4)` is not `(2)`-reduced as a `ℤ`-module. -/
theorem not_isIdealReduced_span_two_quotient_four_int :
    ¬ IsIdealReduced (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  rw [isIdealReduced_iff]
  intro h
  have h1 : ∀ a ∈ (Ideal.span {(2 : ℤ)}) ^ 2, a • (1 : ℤ ⧸ Ideal.span {(4 : ℤ)}) = 0 := by
    intro a ha
    rw [span_two_sq_int] at ha
    rwa [← map_one (Ideal.Quotient.mk _), smul_quotient_mk, mul_one, Ideal.Quotient.eq_zero_iff_mem]
  have h2 := h h1 (2 : ℤ) (Ideal.mem_span_singleton_self 2)
  rw [← map_one (Ideal.Quotient.mk _), smul_quotient_mk, mul_one,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  omega

/-- `ℤ ⧸ (4)` is not `(2)`-coreduced as a `ℤ`-module. -/
theorem not_isIdealCoreduced_span_two_quotient_four_int :
    ¬ IsIdealCoreduced (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  rw [isIdealCoreduced_iff, span_two_sq_int, smul_top_span_four_quotient_four_eq_bot]
  intro h
  have hmem : (2 : ℤ) • (1 : ℤ ⧸ Ideal.span {(4 : ℤ)}) ∈
      (Ideal.span {(2 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) :=
    Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) Submodule.mem_top
  rw [h, Submodule.mem_bot, ← map_one (Ideal.Quotient.mk _), smul_quotient_mk, mul_one,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmem
  omega

/-- `ℤ ⧸ (4)` is not a reduced `ℤ`-module. -/
theorem not_isReducedModule_quotient_four_int :
    ¬ IsReducedModule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
  fun h ↦ not_isIdealReduced_span_two_quotient_four_int (h.isIdealReduced _)

/-- `ℤ ⧸ (4)` is not a coreduced `ℤ`-module. -/
theorem not_isCoreducedModule_quotient_four_int :
    ¬ IsCoreducedModule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
  fun h ↦ not_isIdealCoreduced_span_two_quotient_four_int (h.isIdealCoreduced _)

/-- `Ideal.span {(4 : ℤ)}` is not a semiprime `ℤ`-submodule of `ℤ`. -/
theorem not_isSemiprime_span_four_int :
    ¬ Submodule.IsSemiprime (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) := by
  rw [Submodule.isSemiprime_iff_isReducedModule_quotient]
  exact fun ⟨_, hred⟩ ↦ not_isReducedModule_quotient_four_int hred

private lemma cube_eq_self_zmod_six : ∀ x : ZMod 6, x ^ 3 = x := by decide

private lemma ideal_sq_eq_self_zmod_six (J : Ideal (ZMod 6)) : J ^ 2 = J := by
  refine le_antisymm (Ideal.pow_le_self (by decide)) fun x hx ↦ ?_
  have hx3 : x ^ 2 * x ∈ J ^ 2 := (J ^ 2).mul_mem_right x (Ideal.pow_mem_pow hx 2)
  have hcube : x ^ 2 * x = x := by rw [← pow_succ, cube_eq_self_zmod_six x]
  rwa [hcube] at hx3

/-- `ZMod 6` is a reduced `ZMod 6`-module over itself. -/
theorem isReducedModule_zmod_six : IsReducedModule (ZMod 6) (ZMod 6) :=
  ⟨fun J ↦ IsIdealReduced.of_sq_eq_self (ideal_sq_eq_self_zmod_six J)⟩

/-- `ZMod 6` is a coreduced `ZMod 6`-module over itself. -/
theorem isCoreducedModule_zmod_six : IsCoreducedModule (ZMod 6) (ZMod 6) :=
  ⟨fun J ↦ IsIdealCoreduced.of_sq_eq_self (ideal_sq_eq_self_zmod_six J)⟩

/-- `ZMod 6` is `(3)`-reduced as a `ZMod 6`-module. -/
theorem isIdealReduced_span_three_zmod_six :
    IsIdealReduced (Ideal.span {(3 : ZMod 6)}) (ZMod 6) :=
  isReducedModule_zmod_six.isIdealReduced _

/-- `ZMod 6` is `(3)`-coreduced as a `ZMod 6`-module. -/
theorem isIdealCoreduced_span_three_zmod_six :
    IsIdealCoreduced (Ideal.span {(3 : ZMod 6)}) (ZMod 6) :=
  isCoreducedModule_zmod_six.isIdealCoreduced _

/-- In `ZMod 6`, `(3) • ⊤ ≠ ⊥` (separating `IsIdealCoreduced` from `I • ⊤ = ⊥`). -/
theorem smul_top_span_three_zmod_six_ne_bot :
    (Ideal.span {(3 : ZMod 6)} : Ideal (ZMod 6)) • (⊤ : Submodule (ZMod 6) (ZMod 6)) ≠ ⊥ := by
  intro h
  have h3 : (3 : ZMod 6) ∈
      (Ideal.span {(3 : ZMod 6)} : Ideal (ZMod 6)) • (⊤ : Submodule (ZMod 6) (ZMod 6)) := by
    simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (3 : ZMod 6))
        (Submodule.mem_top : (1 : ZMod 6) ∈ (⊤ : Submodule (ZMod 6) (ZMod 6)))
  rw [h, Submodule.mem_bot] at h3
  exact (by decide : (3 : ZMod 6) ≠ 0) h3

/-- In `ZMod 6`, `(3) • ⊤ ≠ ⊤` (separating `IsIdealCoreduced` from `I • ⊤ = ⊤`). -/
theorem smul_top_span_three_zmod_six_ne_top :
    (Ideal.span {(3 : ZMod 6)} : Ideal (ZMod 6)) • (⊤ : Submodule (ZMod 6) (ZMod 6)) ≠ ⊤ := by
  intro h
  have h1 : (1 : ZMod 6) ∈
      (Ideal.span {(3 : ZMod 6)} : Ideal (ZMod 6)) • (⊤ : Submodule (ZMod 6) (ZMod 6)) := by
    rw [h]; exact Submodule.mem_top
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h1
  exact (by decide : ¬ ∃ c : ZMod 6, 1 = 3 * c) h1

/-- In `ZMod 6`, `(0 : (3)) ≠ ⊥` (separating `IsIdealReduced` from torsion-freeness). -/
theorem torsionBySet_span_three_zmod_six_ne_bot :
    Submodule.torsionBySet (ZMod 6) (ZMod 6) (Ideal.span {(3 : ZMod 6)}) ≠ ⊥ := by
  intro h
  have h2 : (2 : ZMod 6) ∈
      Submodule.torsionBySet (ZMod 6) (ZMod 6) (Ideal.span {(3 : ZMod 6)}) := by
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [smul_eq_mul, mul_assoc, (by decide : (3 : ZMod 6) * 2 = 0), mul_zero]
  rw [h, Submodule.mem_bot] at h2
  exact (by decide : (2 : ZMod 6) ≠ 0) h2

/-- In `ZMod 6`, `(0 : (3)) ≠ ⊤` (separating `IsIdealReduced` from `I`-annihilation). -/
theorem torsionBySet_span_three_zmod_six_ne_top :
    Submodule.torsionBySet (ZMod 6) (ZMod 6) (Ideal.span {(3 : ZMod 6)}) ≠ ⊤ := by
  intro h
  have h1 : (1 : ZMod 6) ∈
      Submodule.torsionBySet (ZMod 6) (ZMod 6) (Ideal.span {(3 : ZMod 6)}) := by
    rw [h]; exact Submodule.mem_top
  rw [Submodule.mem_torsionBySet_iff] at h1
  have h3 := h1 ⟨3, Ideal.mem_span_singleton_self 3⟩
  rw [smul_eq_mul, mul_one] at h3
  exact (by decide : (3 : ZMod 6) ≠ 0) h3

/-- In `ZMod 6`, `(3).powerTorsion (ZMod 6) ≠ ⊤` (showing `ZMod 6` is not `(3)`-torsion). -/
theorem powerTorsion_span_three_zmod_six_ne_top :
    (Ideal.span {(3 : ZMod 6)}).powerTorsion (ZMod 6) ≠ ⊤ := by
  have : IsIdealReduced (Ideal.span {(3 : ZMod 6)}) (ZMod 6) :=
    isIdealReduced_span_three_zmod_six
  rw [IsIdealReduced.powerTorsion_eq_torsionBySet]
  exact torsionBySet_span_three_zmod_six_ne_top

/-- `ZMod 6` is not `(3)`-adically Hausdorff. -/
theorem not_isHausdorff_span_three_zmod_six :
    ¬ IsHausdorff (Ideal.span {(3 : ZMod 6)}) (ZMod 6) := by
  rw [← AdicCompletion.of_injective_iff, ← LinearMap.ker_eq_bot]
  have : IsIdealCoreduced (Ideal.span {(3 : ZMod 6)}) (ZMod 6) :=
    isIdealCoreduced_span_three_zmod_six
  rw [IsIdealCoreduced.ker_of_adicCompletion]
  exact smul_top_span_three_zmod_six_ne_bot

/-- `ZMod 6` is not `(3)`-adically complete. -/
theorem not_isAdicComplete_span_three_zmod_six :
    ¬ IsAdicComplete (Ideal.span {(3 : ZMod 6)}) (ZMod 6) :=
  fun h ↦ not_isHausdorff_span_three_zmod_six h.toIsHausdorff

end Witnesses

end Module
