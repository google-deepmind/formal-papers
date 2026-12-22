/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import PaperLib.RingTheory.AdicCompletion.ReducedModule

import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Adic Completion–Power Torsion Adjunction and Matlis–Greenlees–May Equivalence

This module develops the module-level and categorical Greenlees–May adjunction between the
`I`-adic completion functor `Ideal.adicCompletionFunctor` (`Λ_I`) and the `I`-power torsion
functor `Ideal.powerTorsionFunctor` (`Γ_I`) restricted to `I`-coreduced and `I`-reduced modules,
together with the resulting unconditional module-level Matlis–Greenlees–May (MGM) equivalence. All
results are proved unconditionally over arbitrary commutative rings and ideals (requiring no
Noetherian, finite-generation, or weak proregularity hypotheses) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Module.toPowerTorsionHomLinearMap`, `Module.fromPowerTorsionHomLinearMap`,
  `Module.adicCompletionHomEquivPowerTorsionHom`: multi-universe `R`-linear hom-isomorphism
  `(AdicCompletion I M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] I.powerTorsion N)` for `I`-coreduced `M` and
  `I`-reduced `N`.
* `Module.toPowerTorsionAdicCompletion`, `Module.fromAdicCompletionPowerTorsion`: explicit
  module-level unit and counit `R`-linear maps.
* `Module.idealReducedObjProp`, `Module.idealCoreducedObjProp`,
  `Module.idealCoreducedCompleteObjProp`, `Module.idealReducedTorsionObjProp`: full-subcategory
  `ObjectProperty` predicates on `ModuleCat.{v} R`.
* `Ideal.adicCompletionFunctor`, `Ideal.toAdicCompletionNatTrans`,
  `Ideal.fromPowerTorsionNatTrans`: the covariant `I`-adic completion endofunctor on
  `ModuleCat.{v} R` and the canonical natural transformations `𝟭 ⟶ Λ_I` and `Γ_I ⟶ 𝟭`.
* `Ideal.powerTorsionFunctorToCoreduced`, `Ideal.adicCompletionFunctorToReduced`,
  `Ideal.adicCompletionCoreducedAdjunctionPowerTorsionReduced`,
  `Ideal.restrictAdicCompletionCoreducedAdjunction`: restricted functors `Λ_I^cor` and `Γ_I^red`,
  the categorical adjunction `Λ_I^cor ⊣ Γ_I^red`, and restriction along `Λ_I`/`Γ_I`-invariant full
  subcategories.
* `Ideal.adicCompletionFunctorToReducedTorsion`, `Ideal.powerTorsionFunctorToCoreducedComplete`,
  `Ideal.adicCompletionCoreducedCompleteAdjunctionReducedTorsion`,
  `Ideal.mgmCoreducedCompleteEquivReducedTorsion`: restricted functors, adjunction, and
  categorical equivalence `(Module.idealCoreducedCompleteObjProp I).FullSubcategory ≌
  (Module.idealReducedTorsionObjProp I).FullSubcategory`.

## Main results

* `Module.IsIdealCoreduced.apply_of_mem_powerTorsion`,
  `Module.IsIdealReduced.smul_top_le_ker_subtype_comp`: torsion containment and kernel bounds
  underpinning `Module.adicCompletionHomEquivPowerTorsionHom`.
* `Module.adicCompletionHomEquivPowerTorsionHom_naturality`,
  `Module.fromAdicCompletionPowerTorsion_comp_map_toPowerTorsionAdicCompletion`,
  `Module.map_fromAdicCompletionPowerTorsion_comp_toPowerTorsionAdicCompletion`: naturality and
  triangle identities for the module-level Greenlees–May adjunction.
* `Module.smul_top_eq_bot_iff_torsionBySet_eq_top`,
  `Module.isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot`,
  `Module.isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot`,
  `Module.isIdealReduced_and_powerTorsion_eq_top_iff_isIdealCoreduced_and_isAdicComplete`,
  `Module.isIdealReduced_and_powerTorsion_eq_top_tfae`,
  `Module.idealReducedTorsionObjProp_eq_idealCoreducedCompleteObjProp`: three-way MGM equivalence
  criteria showing that `IsIdealReduced I M ∧ I.powerTorsion M = ⊤`,
  `IsIdealCoreduced I M ∧ IsAdicComplete I M`, and `I • (⊤ : Submodule R M) = ⊥` coincide.
* `Module.bijective_toPowerTorsionAdicCompletion`,
  `Module.bijective_fromAdicCompletionPowerTorsion`,
  `Ideal.instIsIsoUnitAdicCompletionCoreducedCompleteAdjunction`,
  `Ideal.instIsIsoCounitAdicCompletionCoreducedCompleteAdjunction`: bijectivity and categorical
  invertibility of the unit and counit on the MGM subcategories.

## References

* J. P. C. Greenlees and J. P. May, *Derived functors of $I$-adic completion and local homology*,
  *J. Algebra* **149** (1992), no. 2, 438–453, DOI `10.1016/0021-8693(92)90026-i`.
* N. T. Cuong and T. T. Nam, *The $I$-adic completion and local homology for Artinian modules*,
  *Math. Proc. Cambridge Philos. Soc.* **131** (2001), no. 1, 61–72,
  DOI `10.1017/s0305004101005126`.
* M. Porta, L. Shaul, and A. Yekutieli, *On the homology of completion and torsion*,
  *Algebr. Represent. Theory* **17** (2014), no. 1, 31–67,
  DOI `10.1007/s10468-012-9385-8`.
* D. Ssevviiri, *Applications of reduced and coreduced modules I*, *Int. Electron. J. Algebra*
  **34** (2023), 1–16, DOI `10.24330/ieja.1299587`.
* Sholastica Luambano, David Ssevviiri, *Locally prime modules*, arXiv:2602.18804 (2026) (source
  licensed under CC BY 4.0).

## Tags

adic completion, power torsion, Greenlees–May adjunction, MGM equivalence, ideal-reduced,
ideal-coreduced
-/

public section

universe u v w v' w'

open CategoryTheory

/-! ### Module-level Greenlees–May hom-equivalence, unit, counit, and MGM criteria -/

namespace Module

section ModuleLevel

variable {R : Type u} [CommRing R]

/-- For an `I`-coreduced module `M`, any `R`-linear map `ψ : AdicCompletion I M →ₗ[R] N` sends
`AdicCompletion.of I M m` into `I.powerTorsion N`. -/
theorem IsIdealCoreduced.apply_of_mem_powerTorsion {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] {N : Type w} [AddCommGroup N] [Module R N]
    (ψ : AdicCompletion I M →ₗ[R] N) (m : M) :
    ψ (AdicCompletion.of I M m) ∈ I.powerTorsion N := by
  refine I.torsionBySet_le_powerTorsion N ?_
  rw [Submodule.mem_torsionBySet_iff]
  rintro ⟨a, ha⟩
  have ha0 : a • AdicCompletion.of I M m = 0 := by
    have hmem : a • AdicCompletion.of I M m ∈ I • (⊤ : Submodule R (AdicCompletion I M)) :=
      Submodule.smul_mem_smul ha Submodule.mem_top
    rwa [IsIdealCoreduced.smul_top_adicCompletion_eq_bot, Submodule.mem_bot] at hmem
  exact (ψ.map_smul a (AdicCompletion.of I M m)).symm.trans (by rw [ha0, map_zero])

/-- For an `I`-reduced module `N`, any `R`-linear map `φ : M →ₗ[R] I.powerTorsion N` vanishes on
`I • ⊤` after composing with `(I.powerTorsion N).subtype`. -/
theorem IsIdealReduced.smul_top_le_ker_subtype_comp {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] {N : Type w} [AddCommGroup N] [Module R N] [IsIdealReduced I N]
    (φ : M →ₗ[R] I.powerTorsion N) :
    I • (⊤ : Submodule R M) ≤ LinearMap.ker ((I.powerTorsion N).subtype ∘ₗ φ) := by
  rw [Submodule.smul_le]
  intro a ha m _
  rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, Submodule.coe_subtype]
  have hmem : a • φ m ∈ I • (⊤ : Submodule R (I.powerTorsion N)) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  rw [IsIdealReduced.smul_top_powerTorsion_eq_bot, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

/-- Forward `R`-linear map `(AdicCompletion I M →ₗ[R] N) →ₗ[R] (M →ₗ[R] I.powerTorsion N)` sending
`ψ` to `m ↦ ψ (AdicCompletion.of I M m)` when `M` is `I`-coreduced. -/
@[expose]
noncomputable def toPowerTorsionHomLinearMap (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] (N : Type w) [AddCommGroup N] [Module R N] :
    (AdicCompletion I M →ₗ[R] N) →ₗ[R] (M →ₗ[R] I.powerTorsion N) where
  toFun ψ := (ψ ∘ₗ AdicCompletion.of I M).codRestrict (I.powerTorsion N)
    (IsIdealCoreduced.apply_of_mem_powerTorsion ψ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse `R`-linear map `(M →ₗ[R] I.powerTorsion N) →ₗ[R] (AdicCompletion I M →ₗ[R] N)` factoring
`(I.powerTorsion N).subtype ∘ₗ φ` through `M ⧸ (I • ⊤) ≃ₗ[R] AdicCompletion I M`. -/
@[expose]
noncomputable def fromPowerTorsionHomLinearMap (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] (N : Type w) [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] :
    (M →ₗ[R] I.powerTorsion N) →ₗ[R] (AdicCompletion I M →ₗ[R] N) where
  toFun φ := ((I • (⊤ : Submodule R M)).liftQ ((I.powerTorsion N).subtype ∘ₗ φ)
    (IsIdealReduced.smul_top_le_ker_subtype_comp φ)) ∘ₗ
    (IsIdealCoreduced.adicCompletionEquivQuotient I M).toLinearMap
  map_add' _ _ := LinearMap.ext fun x ↦ by
    obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x
    rfl
  map_smul' _ _ := LinearMap.ext fun x ↦ by
    obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x
    rfl

/-- Module-level Greenlees–May hom-isomorphism (Ssevviiri 2023): for any `I`-coreduced `R`-module
`M` and any `I`-reduced `R`-module `N` (with no finiteness hypothesis on `I`), precomposition with
`AdicCompletion.of I M` induces an `R`-linear equivalence
`(AdicCompletion I M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] I.powerTorsion N)`. -/
@[expose]
noncomputable def adicCompletionHomEquivPowerTorsionHom (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] (N : Type w) [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] :
    (AdicCompletion I M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] I.powerTorsion N) :=
  LinearEquiv.ofLinearMap (toPowerTorsionHomLinearMap I M N) (fromPowerTorsionHomLinearMap I M N)
    (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl)
    (LinearMap.ext fun _ ↦ LinearMap.ext fun x ↦ by
      obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x
      rfl)

/-- Definitional unfolding of `Module.adicCompletionHomEquivPowerTorsionHom`. -/
theorem adicCompletionHomEquivPowerTorsionHom_def (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] (N : Type w) [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] :
    adicCompletionHomEquivPowerTorsionHom I M N =
      LinearEquiv.ofLinearMap (toPowerTorsionHomLinearMap I M N)
        (fromPowerTorsionHomLinearMap I M N)
        (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl)
        (LinearMap.ext fun _ ↦ LinearMap.ext fun x ↦ by
          obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x
          rfl) :=
  rfl

/-- Explicit subtype formula for `adicCompletionHomEquivPowerTorsionHom I M N ψ m`. -/
@[simp]
theorem adicCompletionHomEquivPowerTorsionHom_apply {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] (ψ : AdicCompletion I M →ₗ[R] N) (m : M) :
    adicCompletionHomEquivPowerTorsionHom I M N ψ m =
      ⟨ψ (AdicCompletion.of I M m), IsIdealCoreduced.apply_of_mem_powerTorsion ψ m⟩ :=
  rfl

/-- Pointwise evaluation of `adicCompletionHomEquivPowerTorsionHom I M N ψ m` inside `N`. -/
@[simp, grind =]
theorem coe_adicCompletionHomEquivPowerTorsionHom_apply {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] (ψ : AdicCompletion I M →ₗ[R] N) (m : M) :
    (adicCompletionHomEquivPowerTorsionHom I M N ψ m : N) = ψ (AdicCompletion.of I M m) :=
  rfl

/-- Composing `adicCompletionHomEquivPowerTorsionHom I M N ψ` with `(I.powerTorsion N).subtype`
equals `ψ ∘ₗ AdicCompletion.of I M`. -/
@[simp]
theorem subtype_comp_adicCompletionHomEquivPowerTorsionHom {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] [IsIdealCoreduced I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] (ψ : AdicCompletion I M →ₗ[R] N) :
    (I.powerTorsion N).subtype ∘ₗ adicCompletionHomEquivPowerTorsionHom I M N ψ =
      ψ ∘ₗ AdicCompletion.of I M :=
  rfl

/-- Pointwise action of `(adicCompletionHomEquivPowerTorsionHom I M N).symm φ` on
`AdicCompletion.of I M m`. -/
@[simp, grind =]
theorem adicCompletionHomEquivPowerTorsionHom_symm_of {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] (φ : M →ₗ[R] I.powerTorsion N) (m : M) :
    (adicCompletionHomEquivPowerTorsionHom I M N).symm φ (AdicCompletion.of I M m) = (φ m : N) :=
  rfl

/-- Precomposing `(adicCompletionHomEquivPowerTorsionHom I M N).symm φ` with
`AdicCompletion.of I M` recovers `(I.powerTorsion N).subtype ∘ₗ φ`. -/
@[simp]
theorem adicCompletionHomEquivPowerTorsionHom_symm_comp_of {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] [IsIdealCoreduced I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] (φ : M →ₗ[R] I.powerTorsion N) :
    (adicCompletionHomEquivPowerTorsionHom I M N).symm φ ∘ₗ AdicCompletion.of I M =
      (I.powerTorsion N).subtype ∘ₗ φ :=
  rfl

/-- Explicit factorization of `(adicCompletionHomEquivPowerTorsionHom I M N).symm φ` through
`IsIdealCoreduced.adicCompletionEquivQuotient I M`. -/
@[simp]
theorem adicCompletionHomEquivPowerTorsionHom_symm_apply {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] (φ : M →ₗ[R] I.powerTorsion N) (x : AdicCompletion I M) :
    (adicCompletionHomEquivPowerTorsionHom I M N).symm φ x =
      (I • (⊤ : Submodule R M)).liftQ ((I.powerTorsion N).subtype ∘ₗ φ)
        (IsIdealReduced.smul_top_le_ker_subtype_comp φ)
        (IsIdealCoreduced.adicCompletionEquivQuotient I M x) :=
  rfl

/-- Naturality of `adicCompletionHomEquivPowerTorsionHom` in both the `I`-coreduced source `M` and
the `I`-reduced target `N`. -/
theorem adicCompletionHomEquivPowerTorsionHom_naturality {I : Ideal R}
    {M' : Type v'} [AddCommGroup M'] [Module R M'] [IsIdealCoreduced I M']
    {M : Type v} [AddCommGroup M] [Module R M] [IsIdealCoreduced I M]
    {N : Type w} [AddCommGroup N] [Module R N] [IsIdealReduced I N]
    {N' : Type w'} [AddCommGroup N'] [Module R N'] [IsIdealReduced I N']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N') (ψ : AdicCompletion I M →ₗ[R] N) :
    adicCompletionHomEquivPowerTorsionHom I M' N'
        (g ∘ₗ ψ ∘ₗ (AdicCompletion.map I f).restrictScalars R) =
      (g.restrict fun _ hx ↦ I.map_powerTorsion_le g (Submodule.mem_map_of_mem hx)) ∘ₗ
        adicCompletionHomEquivPowerTorsionHom I M N ψ ∘ₗ f := by
  ext m'
  simp [AdicCompletion.map_of]

/-- Module-level unit `M →ₗ[R] I.powerTorsion (AdicCompletion I M)` of the Greenlees–May
adjunction for an `I`-coreduced module `M`. -/
@[expose]
noncomputable def toPowerTorsionAdicCompletion (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] :
    M →ₗ[R] I.powerTorsion (AdicCompletion I M) :=
  adicCompletionHomEquivPowerTorsionHom I M (AdicCompletion I M) LinearMap.id

/-- Definitional unfolding of `Module.toPowerTorsionAdicCompletion`. -/
theorem toPowerTorsionAdicCompletion_def (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    [IsIdealCoreduced I M] :
    toPowerTorsionAdicCompletion I M =
      adicCompletionHomEquivPowerTorsionHom I M (AdicCompletion I M) LinearMap.id :=
  rfl

/-- Evaluating `toPowerTorsionAdicCompletion I M m` in `AdicCompletion I M` gives
`AdicCompletion.of I M m`. -/
@[simp, grind =]
theorem coe_toPowerTorsionAdicCompletion_apply {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] (m : M) :
    (toPowerTorsionAdicCompletion I M m : AdicCompletion I M) = AdicCompletion.of I M m :=
  rfl

/-- Module-level counit `AdicCompletion I (I.powerTorsion N) →ₗ[R] N` of the Greenlees–May
adjunction for an `I`-reduced module `N`. -/
@[expose]
noncomputable def fromAdicCompletionPowerTorsion (I : Ideal R) (N : Type w) [AddCommGroup N]
    [Module R N] [IsIdealReduced I N] :
    AdicCompletion I (I.powerTorsion N) →ₗ[R] N :=
  (adicCompletionHomEquivPowerTorsionHom I (I.powerTorsion N) N).symm LinearMap.id

/-- Definitional unfolding of `Module.fromAdicCompletionPowerTorsion`. -/
theorem fromAdicCompletionPowerTorsion_def (I : Ideal R) (N : Type w) [AddCommGroup N]
    [Module R N] [IsIdealReduced I N] :
    fromAdicCompletionPowerTorsion I N =
      (adicCompletionHomEquivPowerTorsionHom I (I.powerTorsion N) N).symm LinearMap.id :=
  rfl

/-- Applying `fromAdicCompletionPowerTorsion I N` to `AdicCompletion.of I _ y` yields `(y : N)`. -/
@[simp, grind =]
theorem fromAdicCompletionPowerTorsion_of {I : Ideal R} {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealReduced I N] (y : I.powerTorsion N) :
    fromAdicCompletionPowerTorsion I N (AdicCompletion.of I (I.powerTorsion N) y) = (y : N) :=
  rfl

/-- Left module-level triangle identity for `toPowerTorsionAdicCompletion` and
`fromAdicCompletionPowerTorsion`. -/
@[simp]
theorem fromAdicCompletionPowerTorsion_comp_map_toPowerTorsionAdicCompletion (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] [IsIdealCoreduced I M] :
    fromAdicCompletionPowerTorsion I (AdicCompletion I M) ∘ₗ
      (AdicCompletion.map I (toPowerTorsionAdicCompletion I M)).restrictScalars R =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨m, rfl⟩ := IsIdealCoreduced.of_surjective_adicCompletion x
  simp [AdicCompletion.map_of]

/-- Right module-level triangle identity for `toPowerTorsionAdicCompletion` and
`fromAdicCompletionPowerTorsion`. -/
@[simp]
theorem map_fromAdicCompletionPowerTorsion_comp_toPowerTorsionAdicCompletion (I : Ideal R)
    (N : Type w) [AddCommGroup N] [Module R N] [IsIdealReduced I N] :
    ((fromAdicCompletionPowerTorsion I N).restrict fun _ hx ↦
        I.map_powerTorsion_le (fromAdicCompletionPowerTorsion I N)
          (Submodule.mem_map_of_mem hx)) ∘ₗ
      toPowerTorsionAdicCompletion I (I.powerTorsion N) =
      LinearMap.id := by
  ext y
  simp

/-! ### Module-level Matlis–Greenlees–May equivalence criteria -/

/-- `I • (⊤ : Submodule R M) = ⊥` holds if and only if `Submodule.torsionBySet R M I = ⊤`. -/
theorem smul_top_eq_bot_iff_torsionBySet_eq_top {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] :
    I • (⊤ : Submodule R M) = ⊥ ↔ Submodule.torsionBySet R M I = ⊤ := by
  rw [eq_bot_iff, Submodule.smul_le, eq_top_iff]
  refine ⟨fun h m _ ↦ (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦
      (Submodule.mem_bot R).mp (h a ha m Submodule.mem_top),
    fun h a ha m _ ↦ (Submodule.mem_bot R).mpr
      (((Submodule.mem_torsionBySet_iff _ _).mp (h Submodule.mem_top)) ⟨a, ha⟩)⟩

/-- An `R`-module `M` is both `I`-reduced and `I`-torsion (`I.powerTorsion M = ⊤`) if and only if
`I • (⊤ : Submodule R M) = ⊥`. -/
theorem isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] :
    (IsIdealReduced I M ∧ I.powerTorsion M = ⊤) ↔ I • (⊤ : Submodule R M) = ⊥ := by
  refine ⟨fun ⟨hred, htor⟩ ↦ ?_, fun hbot ↦ ⟨IsIdealReduced.of_smul_top_eq_bot hbot, ?_⟩⟩
  · have h := hred.smul_powerTorsion_eq_bot
    rwa [htor] at h
  · rw [eq_top_iff]
    exact (smul_top_eq_bot_iff_torsionBySet_eq_top.mp hbot).ge.trans
      (I.torsionBySet_le_powerTorsion M)

/-- An `R`-module `M` is both `I`-coreduced and `I`-adically complete (`IsAdicComplete I M`) if and
only if `I • (⊤ : Submodule R M) = ⊥`. -/
theorem isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] :
    (IsIdealCoreduced I M ∧ IsAdicComplete I M) ↔ I • (⊤ : Submodule R M) = ⊥ := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · rw [← IsIdealCoreduced.ker_of_adicCompletion, LinearMap.ker_eq_bot]
    exact AdicCompletion.of_injective I M
  · have hcor : IsIdealCoreduced I M := IsIdealCoreduced.of_smul_top_eq_bot hbot
    refine ⟨hcor, AdicCompletion.of_bijective_iff.mp ⟨?_,
      IsIdealCoreduced.of_surjective_adicCompletion⟩⟩
    rw [← LinearMap.ker_eq_bot, IsIdealCoreduced.ker_of_adicCompletion]
    exact hbot

/-- An `R`-module `M` is `I`-reduced and `I`-torsion if and only if `M` is `I`-coreduced and
`I`-adically complete. -/
theorem isIdealReduced_and_powerTorsion_eq_top_iff_isIdealCoreduced_and_isAdicComplete
    {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M] :
    (IsIdealReduced I M ∧ I.powerTorsion M = ⊤) ↔
      (IsIdealCoreduced I M ∧ IsAdicComplete I M) :=
  isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot.trans
    isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot.symm

/-- Three-way module-level Matlis–Greenlees–May equivalence characterization
(Ssevviiri 2023; Porta–Shaul–Yekutieli 2014). -/
theorem isIdealReduced_and_powerTorsion_eq_top_tfae (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    List.TFAE
      [ IsIdealReduced I M ∧ I.powerTorsion M = ⊤,
        IsIdealCoreduced I M ∧ IsAdicComplete I M,
        I • (⊤ : Submodule R M) = ⊥ ] := by
  tfae_have 1 ↔ 3 := isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot
  tfae_have 2 ↔ 3 := isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot
  tfae_finish

/-- When `M` is `I`-coreduced and `I`-adically complete, the unit `toPowerTorsionAdicCompletion I M`
is bijective. -/
theorem bijective_toPowerTorsionAdicCompletion {I : Ideal R} (M : Type v) [AddCommGroup M]
    [Module R M] [IsIdealCoreduced I M] [IsAdicComplete I M] :
    Function.Bijective (toPowerTorsionAdicCompletion I M) := by
  refine ⟨fun _ _ h ↦ AdicCompletion.of_injective I M (congrArg Subtype.val h), fun ⟨x, _⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := AdicCompletion.of_surjective I M x
  exact ⟨m, Subtype.ext rfl⟩

/-- When `N` is `I`-reduced and `I`-torsion (`I.powerTorsion N = ⊤`), the counit
`fromAdicCompletionPowerTorsion I N` is bijective. -/
theorem bijective_fromAdicCompletionPowerTorsion {I : Ideal R} {N : Type w} [AddCommGroup N]
    [Module R N] [IsIdealReduced I N] (htor : I.powerTorsion N = ⊤) :
    Function.Bijective (fromAdicCompletionPowerTorsion I N) := by
  have : IsAdicComplete I (I.powerTorsion N) :=
    (isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot.mpr
      IsIdealReduced.smul_top_powerTorsion_eq_bot).2
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun n ↦
    ⟨AdicCompletion.of I (I.powerTorsion N) ⟨n, htor ▸ Submodule.mem_top⟩, rfl⟩⟩
  obtain ⟨y₁, rfl⟩ := AdicCompletion.of_surjective I (I.powerTorsion N) x₁
  obtain ⟨y₂, rfl⟩ := AdicCompletion.of_surjective I (I.powerTorsion N) x₂
  exact congrArg (AdicCompletion.of I (I.powerTorsion N)) (Subtype.ext hx)

end ModuleLevel

/-! ### Full-subcategory `ObjectProperty` predicates on `ModuleCat` -/

section ObjProps

variable {R : Type u} [CommRing R]

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `I`-reduced `R`-modules. -/
@[expose]
def idealReducedObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealReduced I M

/-- Definitional unfolding of `Module.idealReducedObjProp`. -/
theorem idealReducedObjProp_def (I : Ideal R) :
    idealReducedObjProp.{u, v} I = fun M : ModuleCat.{v} R ↦ IsIdealReduced I M := rfl

/-- Evaluation of `Module.idealReducedObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealReducedObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealReducedObjProp I M ↔ IsIdealReduced I M := Iff.rfl

/-- Objects in `(idealReducedObjProp I).FullSubcategory` carry an `IsIdealReduced I` instance. -/
instance instIsIdealReducedFullSubcategoryObj {I : Ideal R}
    (N : (idealReducedObjProp.{u, v} I).FullSubcategory) : IsIdealReduced I N.obj :=
  N.property

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `I`-coreduced `R`-modules. -/
@[expose]
def idealCoreducedObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealCoreduced I M

/-- Definitional unfolding of `Module.idealCoreducedObjProp`. -/
theorem idealCoreducedObjProp_def (I : Ideal R) :
    idealCoreducedObjProp.{u, v} I = fun M : ModuleCat.{v} R ↦ IsIdealCoreduced I M := rfl

/-- Evaluation of `Module.idealCoreducedObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealCoreducedObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealCoreducedObjProp I M ↔ IsIdealCoreduced I M := Iff.rfl

/-- Objects in `(idealCoreducedObjProp I).FullSubcategory` carry an `IsIdealCoreduced I`
instance. -/
instance instIsIdealCoreducedFullSubcategoryObj {I : Ideal R}
    (M : (idealCoreducedObjProp.{u, v} I).FullSubcategory) : IsIdealCoreduced I M.obj :=
  M.property

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `R`-modules that are both `I`-coreduced
and `I`-adically complete. -/
@[expose]
def idealCoreducedCompleteObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealCoreduced I M ∧ IsAdicComplete I M

/-- Definitional unfolding of `Module.idealCoreducedCompleteObjProp`. -/
theorem idealCoreducedCompleteObjProp_def (I : Ideal R) :
    idealCoreducedCompleteObjProp.{u, v} I =
      fun M : ModuleCat.{v} R ↦ IsIdealCoreduced I M ∧ IsAdicComplete I M := rfl

/-- Evaluation of `Module.idealCoreducedCompleteObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealCoreducedCompleteObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealCoreducedCompleteObjProp I M ↔ IsIdealCoreduced I M ∧ IsAdicComplete I M := Iff.rfl

/-- Inclusion `idealCoreducedCompleteObjProp I ≤ idealCoreducedObjProp I`. -/
theorem idealCoreducedCompleteObjProp_le_idealCoreducedObjProp (I : Ideal R) :
    idealCoreducedCompleteObjProp.{u, v} I ≤ idealCoreducedObjProp.{u, v} I := fun _ h ↦ h.1

/-- Objects in `(idealCoreducedCompleteObjProp I).FullSubcategory` are `I`-coreduced. -/
instance instIsIdealCoreducedCoreducedCompleteObj {I : Ideal R}
    (M : (idealCoreducedCompleteObjProp.{u, v} I).FullSubcategory) : IsIdealCoreduced I M.obj :=
  M.property.1

/-- Objects in `(idealCoreducedCompleteObjProp I).FullSubcategory` are `I`-adically complete. -/
instance instIsAdicCompleteCoreducedCompleteObj {I : Ideal R}
    (M : (idealCoreducedCompleteObjProp.{u, v} I).FullSubcategory) : IsAdicComplete I M.obj :=
  M.property.2

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `R`-modules that are both `I`-reduced and
`I`-torsion (`I.powerTorsion M = ⊤`). -/
@[expose]
def idealReducedTorsionObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealReduced I M ∧ I.powerTorsion M = ⊤

/-- Definitional unfolding of `Module.idealReducedTorsionObjProp`. -/
theorem idealReducedTorsionObjProp_def (I : Ideal R) :
    idealReducedTorsionObjProp.{u, v} I =
      fun M : ModuleCat.{v} R ↦ IsIdealReduced I M ∧ I.powerTorsion M = ⊤ := rfl

/-- Evaluation of `Module.idealReducedTorsionObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealReducedTorsionObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealReducedTorsionObjProp I M ↔ IsIdealReduced I M ∧ I.powerTorsion M = ⊤ := Iff.rfl

/-- Inclusion `idealReducedTorsionObjProp I ≤ idealReducedObjProp I`. -/
theorem idealReducedTorsionObjProp_le_idealReducedObjProp (I : Ideal R) :
    idealReducedTorsionObjProp.{u, v} I ≤ idealReducedObjProp.{u, v} I := fun _ h ↦ h.1

/-- Objects in `(idealReducedTorsionObjProp I).FullSubcategory` are `I`-reduced. -/
instance instIsIdealReducedReducedTorsionObj {I : Ideal R}
    (N : (idealReducedTorsionObjProp.{u, v} I).FullSubcategory) : IsIdealReduced I N.obj :=
  N.property.1

/-- Equality of `ObjectProperty` predicates: `idealReducedTorsionObjProp I` and
`idealCoreducedCompleteObjProp I` coincide as predicates on `ModuleCat.{v} R`. -/
theorem idealReducedTorsionObjProp_eq_idealCoreducedCompleteObjProp (I : Ideal R) :
    idealReducedTorsionObjProp.{u, v} I = idealCoreducedCompleteObjProp.{u, v} I := by
  ext M
  exact isIdealReduced_and_powerTorsion_eq_top_iff_isIdealCoreduced_and_isAdicComplete

end ObjProps

end Module

/-! ### Categorical functors, Greenlees–May adjunction, and MGM equivalence -/

namespace Ideal

section AdicFunctor

variable {R : Type u} [CommRing R]

/-- The covariant `I`-adic completion endofunctor `Λ_I : ModuleCat.{v} R ⥤ ModuleCat.{v} R`. -/
@[expose]
noncomputable def adicCompletionFunctor (I : Ideal R) : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (AdicCompletion I M)
  map f := ModuleCat.ofHom ((AdicCompletion.map I f.hom).restrictScalars R)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    LinearMap.congr_fun (congrArg (LinearMap.restrictScalars R) (AdicCompletion.map_id I M)) x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (AdicCompletion.map_comp_apply I f.hom g.hom x).symm)

/-- Definitional unfolding of `Ideal.adicCompletionFunctor`. -/
theorem adicCompletionFunctor_def (I : Ideal R) :
    I.adicCompletionFunctor =
      { obj := fun M : ModuleCat.{v} R ↦ ModuleCat.of R (AdicCompletion I M)
        map := fun f ↦ ModuleCat.ofHom ((AdicCompletion.map I f.hom).restrictScalars R)
        map_id := fun M ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
          LinearMap.congr_fun
            (congrArg (LinearMap.restrictScalars R) (AdicCompletion.map_id I M)) x)
        map_comp := fun f g ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
          (AdicCompletion.map_comp_apply I f.hom g.hom x).symm) } :=
  rfl

/-- Object evaluation of `Ideal.adicCompletionFunctor`. -/
theorem adicCompletionFunctor_obj (I : Ideal R) (M : ModuleCat.{v} R) :
    I.adicCompletionFunctor.obj M = ModuleCat.of R (AdicCompletion I M) := rfl

/-- Underlying `R`-linear map of `I.adicCompletionFunctor.map f`. -/
@[simp]
theorem adicCompletionFunctor_map_hom (I : Ideal R) {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    (I.adicCompletionFunctor.map f).hom = (AdicCompletion.map I f.hom).restrictScalars R := rfl

/-- Pointwise action of `I.adicCompletionFunctor.map f` on `x : AdicCompletion I M`. -/
theorem adicCompletionFunctor_map_apply (I : Ideal R) {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (x : AdicCompletion I M) :
    (I.adicCompletionFunctor.map f) x = AdicCompletion.map I f.hom x := rfl

/-- Canonical natural transformation `η : 𝟭 (ModuleCat.{v} R) ⟶ I.adicCompletionFunctor` with
component `AdicCompletion.of I M` at `M`. -/
@[expose]
noncomputable def toAdicCompletionNatTrans (I : Ideal R) :
    𝟭 (ModuleCat.{v} R) ⟶ I.adicCompletionFunctor where
  app M := ModuleCat.ofHom (AdicCompletion.of I M)
  naturality _ _ f :=
    ModuleCat.hom_ext (LinearMap.ext fun m ↦ (AdicCompletion.map_of I f.hom m).symm)

/-- Definitional unfolding of `Ideal.toAdicCompletionNatTrans`. -/
theorem toAdicCompletionNatTrans_def (I : Ideal R) :
    (I.toAdicCompletionNatTrans : 𝟭 (ModuleCat.{v} R) ⟶ I.adicCompletionFunctor) =
      { app := fun M ↦ ModuleCat.ofHom (AdicCompletion.of I M)
        naturality := fun _ _ f ↦
          ModuleCat.hom_ext (LinearMap.ext fun m ↦ (AdicCompletion.map_of I f.hom m).symm) } :=
  rfl

/-- Underlying linear map of `(I.toAdicCompletionNatTrans).app M`. -/
@[simp]
theorem toAdicCompletionNatTrans_app_hom (I : Ideal R) (M : ModuleCat.{v} R) :
    ((I.toAdicCompletionNatTrans).app M).hom = AdicCompletion.of I M := rfl

/-- Pointwise evaluation of `(I.toAdicCompletionNatTrans).app M`. -/
theorem toAdicCompletionNatTrans_app_apply (I : Ideal R) (M : ModuleCat.{v} R) (m : M) :
    (I.toAdicCompletionNatTrans.app M) m = AdicCompletion.of I M m := rfl

end AdicFunctor

section SameUniverseAdjunction

variable {R : Type u} [CommRing R]

/-- Canonical natural transformation `ι : I.powerTorsionFunctor ⟶ 𝟭 (ModuleCat.{u} R)` with
component `(I.powerTorsion M).subtype` at `M`. -/
@[expose]
def fromPowerTorsionNatTrans (I : Ideal R) : I.powerTorsionFunctor ⟶ 𝟭 (ModuleCat.{u} R) where
  app M := ModuleCat.ofHom (I.powerTorsion M).subtype
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Definitional unfolding of `Ideal.fromPowerTorsionNatTrans`. -/
theorem fromPowerTorsionNatTrans_def (I : Ideal R) :
    I.fromPowerTorsionNatTrans =
      { app := fun M : ModuleCat.{u} R ↦ ModuleCat.ofHom (I.powerTorsion M).subtype
        naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) } := rfl

/-- Underlying linear map of `(I.fromPowerTorsionNatTrans).app M`. -/
@[simp]
theorem fromPowerTorsionNatTrans_app_hom (I : Ideal R) (M : ModuleCat.{u} R) :
    ((I.fromPowerTorsionNatTrans).app M).hom = (I.powerTorsion M).subtype := rfl

/-- Pointwise evaluation of `(I.fromPowerTorsionNatTrans).app M`. -/
theorem fromPowerTorsionNatTrans_app_apply (I : Ideal R) (M : ModuleCat.{u} R)
    (x : I.powerTorsion M) :
    (I.fromPowerTorsionNatTrans.app M) x = (x : M) := rfl

/-- Restriction of `I.powerTorsionFunctor` to a functor from `(Module.idealReducedObjProp I)` to
`(Module.idealCoreducedObjProp I)` via `ObjectProperty.lift`. -/
@[expose]
def powerTorsionFunctorToCoreduced (I : Ideal R) :
    (Module.idealReducedObjProp.{u, u} I).FullSubcategory ⥤
      (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory :=
  (Module.idealCoreducedObjProp.{u, u} I).lift
    ((Module.idealReducedObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
    fun N ↦ by change Module.IsIdealCoreduced I (I.powerTorsion N.obj); infer_instance

/-- Definitional unfolding of `Ideal.powerTorsionFunctorToCoreduced`. -/
theorem powerTorsionFunctorToCoreduced_def (I : Ideal R) :
    I.powerTorsionFunctorToCoreduced =
      (Module.idealCoreducedObjProp.{u, u} I).lift
        ((Module.idealReducedObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
        (fun N ↦ by change Module.IsIdealCoreduced I (I.powerTorsion N.obj); infer_instance) :=
  rfl

/-- Underlying `ModuleCat` object of `(I.powerTorsionFunctorToCoreduced.obj N)`. -/
@[simp]
theorem powerTorsionFunctorToCoreduced_obj_obj (I : Ideal R)
    (N : (Module.idealReducedObjProp.{u, u} I).FullSubcategory) :
    (I.powerTorsionFunctorToCoreduced.obj N).obj = I.powerTorsionFunctor.obj N.obj := rfl

/-- Underlying `ModuleCat` morphism of `I.powerTorsionFunctorToCoreduced.map g`. -/
@[simp]
theorem powerTorsionFunctorToCoreduced_map_hom (I : Ideal R)
    {N N' : (Module.idealReducedObjProp.{u, u} I).FullSubcategory} (g : N ⟶ N') :
    (I.powerTorsionFunctorToCoreduced.map g).hom = I.powerTorsionFunctor.map g.hom := rfl

/-- Restriction of `I.adicCompletionFunctor` to a functor from `(Module.idealCoreducedObjProp I)` to
`(Module.idealReducedObjProp I)` via `ObjectProperty.lift`. -/
@[expose]
noncomputable def adicCompletionFunctorToReduced (I : Ideal R) :
    (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory ⥤
      (Module.idealReducedObjProp.{u, u} I).FullSubcategory :=
  (Module.idealReducedObjProp.{u, u} I).lift
    ((Module.idealCoreducedObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
    fun M ↦ by change Module.IsIdealReduced I (AdicCompletion I M.obj); infer_instance

/-- Definitional unfolding of `Ideal.adicCompletionFunctorToReduced`. -/
theorem adicCompletionFunctorToReduced_def (I : Ideal R) :
    I.adicCompletionFunctorToReduced =
      (Module.idealReducedObjProp.{u, u} I).lift
        ((Module.idealCoreducedObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
        (fun M ↦ by change Module.IsIdealReduced I (AdicCompletion I M.obj); infer_instance) :=
  rfl

/-- Underlying `ModuleCat` object of `(I.adicCompletionFunctorToReduced.obj M)`. -/
@[simp]
theorem adicCompletionFunctorToReduced_obj_obj (I : Ideal R)
    (M : (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory) :
    (I.adicCompletionFunctorToReduced.obj M).obj = I.adicCompletionFunctor.obj M.obj := rfl

/-- Underlying `ModuleCat` morphism of `I.adicCompletionFunctorToReduced.map f`. -/
@[simp]
theorem adicCompletionFunctorToReduced_map_hom (I : Ideal R)
    {M M' : (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory} (f : M ⟶ M') :
    (I.adicCompletionFunctorToReduced.map f).hom = I.adicCompletionFunctor.map f.hom := rfl

/-- Categorical hom-set bijection `(Λ_I^cor(M) ⟶ N) ≃ (M ⟶ Γ_I^red(N))` between full subcategories
induced by `Module.adicCompletionHomEquivPowerTorsionHom`. -/
@[expose]
noncomputable def adicCompletionCoreducedHomEquiv (I : Ideal R)
    (M : (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory)
    (N : (Module.idealReducedObjProp.{u, u} I).FullSubcategory) :
    (I.adicCompletionFunctorToReduced.obj M ⟶ N) ≃
      (M ⟶ I.powerTorsionFunctorToCoreduced.obj N) where
  toFun ψ := ObjectProperty.homMk
    (ModuleCat.ofHom (Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj ψ.hom.hom))
  invFun φ := ObjectProperty.homMk
    (ModuleCat.ofHom ((Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj).symm φ.hom.hom))
  left_inv ψ := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    exact LinearMap.congr_fun
      ((Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj).symm_apply_apply ψ.hom.hom) x
  right_inv φ := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_))
    exact LinearMap.congr_fun
      ((Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj).apply_symm_apply φ.hom.hom) m

/-- Categorical Greenlees–May adjunction `Λ_I^cor ⊣ Γ_I^red` between `I`-coreduced modules and
`I`-reduced modules over an arbitrary commutative ring `R` and arbitrary ideal `I`
(Ssevviiri 2023). -/
noncomputable def adicCompletionCoreducedAdjunctionPowerTorsionReduced (I : Ideal R) :
    I.adicCompletionFunctorToReduced ⊣ I.powerTorsionFunctorToCoreduced :=
  Adjunction.mkOfHomEquiv
    { homEquiv := I.adicCompletionCoreducedHomEquiv
      homEquiv_naturality_left_symm := fun {M' M N} f g ↦ by
        refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
          fun (x : AdicCompletion I M'.obj) ↦ ?_))
        obtain ⟨m', rfl⟩ := Module.IsIdealCoreduced.of_surjective_adicCompletion (M := M'.obj) x
        change ((Module.adicCompletionHomEquivPowerTorsionHom I M'.obj N.obj).symm
          (g.hom.hom ∘ₗ f.hom.hom)) (AdicCompletion.of I M'.obj m') =
          ((Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj).symm g.hom.hom)
            (AdicCompletion.map I f.hom.hom (AdicCompletion.of I M'.obj m'))
        rw [AdicCompletion.map_of]
        rfl
      homEquiv_naturality_right := fun _ _ ↦
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)) }

/-- Underlying linear map of `adicCompletionCoreducedAdjunctionPowerTorsionReduced.homEquiv`. -/
@[simp]
theorem adicCompletionCoreducedAdjunctionPowerTorsionReduced_homEquiv_hom_hom (I : Ideal R)
    (M : (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory)
    (N : (Module.idealReducedObjProp.{u, u} I).FullSubcategory)
    (ψ : I.adicCompletionFunctorToReduced.obj M ⟶ N) :
    ((I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.homEquiv M N ψ).hom).hom =
      Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj ψ.hom.hom := by
  rw [adicCompletionCoreducedAdjunctionPowerTorsionReduced, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Underlying linear map of
`(adicCompletionCoreducedAdjunctionPowerTorsionReduced.homEquiv M N).symm`. -/
@[simp]
theorem adicCompletionCoreducedAdjunctionPowerTorsionReduced_homEquiv_symm_hom_hom (I : Ideal R)
    (M : (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory)
    (N : (Module.idealReducedObjProp.{u, u} I).FullSubcategory)
    (φ : M ⟶ I.powerTorsionFunctorToCoreduced.obj N) :
    (((I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.homEquiv M N).symm φ).hom).hom =
      (Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj).symm φ.hom.hom := by
  rw [adicCompletionCoreducedAdjunctionPowerTorsionReduced, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Underlying linear map of the unit of
`adicCompletionCoreducedAdjunctionPowerTorsionReduced` at `M`. -/
@[simp]
theorem adicCompletionCoreducedAdjunctionPowerTorsionReduced_unit_app_hom_hom (I : Ideal R)
    (M : (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory) :
    ((I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.unit.app M).hom).hom =
      Module.toPowerTorsionAdicCompletion I M.obj := by
  rw [adicCompletionCoreducedAdjunctionPowerTorsionReduced, Adjunction.mkOfHomEquiv_unit_app]
  rfl

/-- Pointwise formula for the unit of `adicCompletionCoreducedAdjunctionPowerTorsionReduced`. -/
theorem coe_adicCompletionCoreducedAdjunctionPowerTorsionReduced_unit_app_apply (I : Ideal R)
    (M : (Module.idealCoreducedObjProp.{u, u} I).FullSubcategory) (m : M.obj) :
    ((I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.unit.app M).hom m).val =
      AdicCompletion.of I M.obj m :=
  congrArg Subtype.val <| LinearMap.congr_fun
    (I.adicCompletionCoreducedAdjunctionPowerTorsionReduced_unit_app_hom_hom M) m

/-- Underlying linear map of the counit of
`adicCompletionCoreducedAdjunctionPowerTorsionReduced` at `N`. -/
@[simp]
theorem adicCompletionCoreducedAdjunctionPowerTorsionReduced_counit_app_hom_hom (I : Ideal R)
    (N : (Module.idealReducedObjProp.{u, u} I).FullSubcategory) :
    ((I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.counit.app N).hom).hom =
      Module.fromAdicCompletionPowerTorsion I N.obj := by
  rw [adicCompletionCoreducedAdjunctionPowerTorsionReduced, Adjunction.mkOfHomEquiv_counit_app]
  rfl

/-- Pointwise formula for the counit of `adicCompletionCoreducedAdjunctionPowerTorsionReduced` on
`AdicCompletion.of I _ y`. -/
theorem adicCompletionCoreducedAdjunctionPowerTorsionReduced_counit_app_of (I : Ideal R)
    (N : (Module.idealReducedObjProp.{u, u} I).FullSubcategory) (y : I.powerTorsion N.obj) :
    (I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.counit.app N).hom
      (AdicCompletion.of I (I.powerTorsion N.obj) y) = (y : N.obj) :=
  LinearMap.congr_fun
    (I.adicCompletionCoreducedAdjunctionPowerTorsionReduced_counit_app_hom_hom N)
    (AdicCompletion.of I (I.powerTorsion N.obj) y)

/-! ### Full-subcategory restriction helper and Matlis–Greenlees–May equivalence -/

/-- Natural isomorphism witnessing compatibility of `ObjectProperty.ιOfLE hP` with
`adicCompletionFunctorToReduced` and `Q.lift (P.ι ⋙ I.adicCompletionFunctor) hFQ`. -/
@[expose]
noncomputable def ιOfLECompAdicCompletionFunctorToReducedIso (I : Ideal R)
    {P Q : ObjectProperty (ModuleCat.{u} R)}
    (hP : P ≤ Module.idealCoreducedObjProp.{u, u} I)
    (hQ : Q ≤ Module.idealReducedObjProp.{u, u} I)
    (hFQ : ∀ M : P.FullSubcategory, Q (I.adicCompletionFunctor.obj M.obj)) :
    ObjectProperty.ιOfLE hP ⋙ I.adicCompletionFunctorToReduced ≅
      Q.lift (P.ι ⋙ I.adicCompletionFunctor) hFQ ⋙ ObjectProperty.ιOfLE hQ where
  hom := 𝟙 _
  inv := 𝟙 _

/-- Natural isomorphism witnessing compatibility of `ObjectProperty.ιOfLE hQ` with
`powerTorsionFunctorToCoreduced` and `P.lift (Q.ι ⋙ I.powerTorsionFunctor) hGP`. -/
@[expose]
def ιOfLECompPowerTorsionFunctorToCoreducedIso (I : Ideal R)
    {P Q : ObjectProperty (ModuleCat.{u} R)}
    (hP : P ≤ Module.idealCoreducedObjProp.{u, u} I)
    (hQ : Q ≤ Module.idealReducedObjProp.{u, u} I)
    (hGP : ∀ N : Q.FullSubcategory, P (I.powerTorsionFunctor.obj N.obj)) :
    ObjectProperty.ιOfLE hQ ⋙ I.powerTorsionFunctorToCoreduced ≅
      P.lift (Q.ι ⋙ I.powerTorsionFunctor) hGP ⋙ ObjectProperty.ιOfLE hP where
  hom := 𝟙 _
  inv := 𝟙 _

/-- Restriction of `adicCompletionCoreducedAdjunctionPowerTorsionReduced` along arbitrary full
subcategories `P ≤ Module.idealCoreducedObjProp I` and `Q ≤ Module.idealReducedObjProp I` preserved
by `Λ_I` and `Γ_I`. -/
noncomputable def restrictAdicCompletionCoreducedAdjunction (I : Ideal R)
    {P Q : ObjectProperty (ModuleCat.{u} R)}
    (hP : P ≤ Module.idealCoreducedObjProp.{u, u} I)
    (hQ : Q ≤ Module.idealReducedObjProp.{u, u} I)
    (hFQ : ∀ M : P.FullSubcategory, Q (I.adicCompletionFunctor.obj M.obj))
    (hGP : ∀ N : Q.FullSubcategory, P (I.powerTorsionFunctor.obj N.obj)) :
    Q.lift (P.ι ⋙ I.adicCompletionFunctor) hFQ ⊣
      P.lift (Q.ι ⋙ I.powerTorsionFunctor) hGP :=
  I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.restrictFullyFaithful
    (ObjectProperty.fullyFaithfulιOfLE hP)
    (ObjectProperty.fullyFaithfulιOfLE hQ)
    (I.ιOfLECompAdicCompletionFunctorToReducedIso hP hQ hFQ)
    (I.ιOfLECompPowerTorsionFunctorToCoreducedIso hP hQ hGP)

/-- Underlying linear map of the unit of `restrictAdicCompletionCoreducedAdjunction`. -/
@[simp]
theorem restrictAdicCompletionCoreducedAdjunction_unit_app_hom_hom (I : Ideal R)
    {P Q : ObjectProperty (ModuleCat.{u} R)}
    (hP : P ≤ Module.idealCoreducedObjProp.{u, u} I)
    (hQ : Q ≤ Module.idealReducedObjProp.{u, u} I)
    (hFQ : ∀ M : P.FullSubcategory, Q (I.adicCompletionFunctor.obj M.obj))
    (hGP : ∀ N : Q.FullSubcategory, P (I.powerTorsionFunctor.obj N.obj))
    (M : P.FullSubcategory) :
    (((I.restrictAdicCompletionCoreducedAdjunction hP hQ hFQ hGP).unit.app M).hom).hom =
      @Module.toPowerTorsionAdicCompletion R _ I M.obj _ _ (hP M.obj M.property) := by
  have : Module.IsIdealCoreduced I M.obj := hP M.obj M.property
  have h := congrArg (fun f ↦ f.hom.hom) <|
    I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.map_restrictFullyFaithful_unit_app
      (ObjectProperty.fullyFaithfulιOfLE hP)
      (ObjectProperty.fullyFaithfulιOfLE hQ)
      (I.ιOfLECompAdicCompletionFunctorToReducedIso hP hQ hFQ)
      (I.ιOfLECompPowerTorsionFunctorToCoreducedIso hP hQ hGP) M
  exact LinearMap.ext fun m ↦ Subtype.ext (congrArg Subtype.val (LinearMap.congr_fun h m))

/-- Underlying linear map of the counit of `restrictAdicCompletionCoreducedAdjunction`. -/
@[simp]
theorem restrictAdicCompletionCoreducedAdjunction_counit_app_hom_hom (I : Ideal R)
    {P Q : ObjectProperty (ModuleCat.{u} R)}
    (hP : P ≤ Module.idealCoreducedObjProp.{u, u} I)
    (hQ : Q ≤ Module.idealReducedObjProp.{u, u} I)
    (hFQ : ∀ M : P.FullSubcategory, Q (I.adicCompletionFunctor.obj M.obj))
    (hGP : ∀ N : Q.FullSubcategory, P (I.powerTorsionFunctor.obj N.obj))
    (N : Q.FullSubcategory) :
    (((I.restrictAdicCompletionCoreducedAdjunction hP hQ hFQ hGP).counit.app N).hom).hom =
      @Module.fromAdicCompletionPowerTorsion R _ I N.obj _ _ (hQ N.obj N.property) := by
  have : Module.IsIdealReduced I N.obj := hQ N.obj N.property
  have h0 := congrArg (fun f ↦ f.hom.hom) <|
    I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.map_restrictFullyFaithful_counit_app
      (ObjectProperty.fullyFaithfulιOfLE hP)
      (ObjectProperty.fullyFaithfulιOfLE hQ)
      (I.ιOfLECompAdicCompletionFunctorToReducedIso hP hQ hFQ)
      (I.ιOfLECompPowerTorsionFunctorToCoreducedIso hP hQ hGP) N
  refine LinearMap.ext fun (x : AdicCompletion I (I.powerTorsion N.obj)) ↦
    (LinearMap.congr_fun h0 x).trans ?_
  have hid : AdicCompletion.map I (LinearMap.id (R := R) (M := I.powerTorsion N.obj)) x = x := by
    rw [AdicCompletion.map_id]
    rfl
  exact (congrArg ((I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.counit.app
    ((ObjectProperty.ιOfLE hQ).obj N)).hom.hom) hid).trans
    (LinearMap.congr_fun
      (I.adicCompletionCoreducedAdjunctionPowerTorsionReduced_counit_app_hom_hom
        ((ObjectProperty.ιOfLE hQ).obj N)) x)

/-- Underlying linear map of `(restrictAdicCompletionCoreducedAdjunction).homEquiv`. -/
@[simp]
theorem restrictAdicCompletionCoreducedAdjunction_homEquiv_hom_hom (I : Ideal R)
    {P Q : ObjectProperty (ModuleCat.{u} R)}
    (hP : P ≤ Module.idealCoreducedObjProp.{u, u} I)
    (hQ : Q ≤ Module.idealReducedObjProp.{u, u} I)
    (hFQ : ∀ M : P.FullSubcategory, Q (I.adicCompletionFunctor.obj M.obj))
    (hGP : ∀ N : Q.FullSubcategory, P (I.powerTorsionFunctor.obj N.obj))
    (M : P.FullSubcategory) (N : Q.FullSubcategory)
    (ψ : (Q.lift (P.ι ⋙ I.adicCompletionFunctor) hFQ).obj M ⟶ N) :
    (((I.restrictAdicCompletionCoreducedAdjunction hP hQ hFQ hGP).homEquiv M N ψ).hom).hom =
      @Module.adicCompletionHomEquivPowerTorsionHom R _ I M.obj _ _ (hP M.obj M.property)
        N.obj _ _ (hQ N.obj N.property) ψ.hom.hom := by
  have : Module.IsIdealCoreduced I M.obj := hP M.obj M.property
  have : Module.IsIdealReduced I N.obj := hQ N.obj N.property
  have h := congrArg (fun f ↦ f.hom.hom) <|
    I.adicCompletionCoreducedAdjunctionPowerTorsionReduced.restrictFullyFaithful_homEquiv_apply
      (ObjectProperty.fullyFaithfulιOfLE hP)
      (ObjectProperty.fullyFaithfulιOfLE hQ)
      (I.ιOfLECompAdicCompletionFunctorToReducedIso hP hQ hFQ)
      (I.ιOfLECompPowerTorsionFunctorToCoreducedIso hP hQ hGP) ψ
  exact LinearMap.ext fun m ↦ Subtype.ext (congrArg Subtype.val (LinearMap.congr_fun h m))

/-- Restriction of `I.adicCompletionFunctor` to `(Module.idealCoreducedCompleteObjProp I)` landing
in `(Module.idealReducedTorsionObjProp I)`. -/
@[expose]
noncomputable def adicCompletionFunctorToReducedTorsion (I : Ideal R) :
    (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory ⥤
      (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory :=
  (Module.idealReducedTorsionObjProp.{u, u} I).lift
    ((Module.idealCoreducedCompleteObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
    fun M ↦ Module.isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot.mpr
      (Module.IsIdealCoreduced.smul_top_adicCompletion_eq_bot (M := M.obj))

/-- Definitional unfolding of `Ideal.adicCompletionFunctorToReducedTorsion`. -/
theorem adicCompletionFunctorToReducedTorsion_def (I : Ideal R) :
    I.adicCompletionFunctorToReducedTorsion =
      (Module.idealReducedTorsionObjProp.{u, u} I).lift
        ((Module.idealCoreducedCompleteObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
        (fun M ↦ Module.isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot.mpr
          (Module.IsIdealCoreduced.smul_top_adicCompletion_eq_bot (M := M.obj))) :=
  rfl

/-- Underlying `ModuleCat` object of `(I.adicCompletionFunctorToReducedTorsion.obj M)`. -/
@[simp]
theorem adicCompletionFunctorToReducedTorsion_obj_obj (I : Ideal R)
    (M : (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory) :
    (I.adicCompletionFunctorToReducedTorsion.obj M).obj = I.adicCompletionFunctor.obj M.obj := rfl

/-- Underlying `ModuleCat` morphism of `I.adicCompletionFunctorToReducedTorsion.map f`. -/
@[simp]
theorem adicCompletionFunctorToReducedTorsion_map_hom (I : Ideal R)
    {M M' : (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory} (f : M ⟶ M') :
    (I.adicCompletionFunctorToReducedTorsion.map f).hom = I.adicCompletionFunctor.map f.hom := rfl

/-- Restriction of `I.powerTorsionFunctor` to `(Module.idealReducedTorsionObjProp I)` landing in
`(Module.idealCoreducedCompleteObjProp I)`. -/
@[expose]
def powerTorsionFunctorToCoreducedComplete (I : Ideal R) :
    (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory ⥤
      (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory :=
  (Module.idealCoreducedCompleteObjProp.{u, u} I).lift
    ((Module.idealReducedTorsionObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
    fun N ↦ Module.isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot.mpr
      (Module.IsIdealReduced.smul_top_powerTorsion_eq_bot (M := N.obj))

/-- Definitional unfolding of `Ideal.powerTorsionFunctorToCoreducedComplete`. -/
theorem powerTorsionFunctorToCoreducedComplete_def (I : Ideal R) :
    I.powerTorsionFunctorToCoreducedComplete =
      (Module.idealCoreducedCompleteObjProp.{u, u} I).lift
        ((Module.idealReducedTorsionObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
        (fun N ↦ Module.isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot.mpr
          (Module.IsIdealReduced.smul_top_powerTorsion_eq_bot (M := N.obj))) :=
  rfl

/-- Underlying `ModuleCat` object of `(I.powerTorsionFunctorToCoreducedComplete.obj N)`. -/
@[simp]
theorem powerTorsionFunctorToCoreducedComplete_obj_obj (I : Ideal R)
    (N : (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory) :
    (I.powerTorsionFunctorToCoreducedComplete.obj N).obj = I.powerTorsionFunctor.obj N.obj := rfl

/-- Underlying `ModuleCat` morphism of `I.powerTorsionFunctorToCoreducedComplete.map g`. -/
@[simp]
theorem powerTorsionFunctorToCoreducedComplete_map_hom (I : Ideal R)
    {N N' : (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory} (g : N ⟶ N') :
    (I.powerTorsionFunctorToCoreducedComplete.map g).hom = I.powerTorsionFunctor.map g.hom := rfl

/-- Restriction of `adicCompletionCoreducedAdjunctionPowerTorsionReduced` along the fully faithful
full-subcategory inclusions `ObjectProperty.ιOfLE` to `I`-coreduced `I`-adically complete modules
and `I`-reduced `I`-torsion modules. -/
noncomputable def adicCompletionCoreducedCompleteAdjunctionReducedTorsion (I : Ideal R) :
    I.adicCompletionFunctorToReducedTorsion ⊣ I.powerTorsionFunctorToCoreducedComplete :=
  I.restrictAdicCompletionCoreducedAdjunction
    (Module.idealCoreducedCompleteObjProp_le_idealCoreducedObjProp I)
    (Module.idealReducedTorsionObjProp_le_idealReducedObjProp I)
    _ _

/-- Underlying linear map of the unit of
`adicCompletionCoreducedCompleteAdjunctionReducedTorsion` at `M`. -/
@[simp]
theorem adicCompletionCoreducedCompleteAdjunctionReducedTorsion_unit_app_hom_hom (I : Ideal R)
    (M : (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory) :
    ((I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.unit.app M).hom).hom =
      Module.toPowerTorsionAdicCompletion I M.obj :=
  I.restrictAdicCompletionCoreducedAdjunction_unit_app_hom_hom _ _ _ _ M

/-- Underlying linear map of the counit of
`adicCompletionCoreducedCompleteAdjunctionReducedTorsion` at `N`. -/
@[simp]
theorem adicCompletionCoreducedCompleteAdjunctionReducedTorsion_counit_app_hom_hom (I : Ideal R)
    (N : (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory) :
    ((I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.counit.app N).hom).hom =
      Module.fromAdicCompletionPowerTorsion I N.obj :=
  I.restrictAdicCompletionCoreducedAdjunction_counit_app_hom_hom _ _ _ _ N

/-- Underlying linear map of
`(adicCompletionCoreducedCompleteAdjunctionReducedTorsion.homEquiv M N)`. -/
@[simp]
theorem adicCompletionCoreducedCompleteAdjunctionReducedTorsion_homEquiv_hom_hom (I : Ideal R)
    (M : (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory)
    (N : (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory)
    (ψ : I.adicCompletionFunctorToReducedTorsion.obj M ⟶ N) :
    ((I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.homEquiv M N ψ).hom).hom =
      Module.adicCompletionHomEquivPowerTorsionHom I M.obj N.obj ψ.hom.hom :=
  I.restrictAdicCompletionCoreducedAdjunction_homEquiv_hom_hom _ _ _ _ M N ψ

/-- Every unit component of `adicCompletionCoreducedCompleteAdjunctionReducedTorsion` is an
isomorphism. -/
instance instIsIsoUnitAdicCompletionCoreducedCompleteAdjunction (I : Ideal R)
    (M : (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory) :
    IsIso (I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.unit.app M) := by
  rw [← ObjectProperty.isIso_hom_iff]
  have hbij : Function.Bijective
      ((I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.unit.app M).hom).hom := by
    rw [adicCompletionCoreducedCompleteAdjunctionReducedTorsion_unit_app_hom_hom]
    exact Module.bijective_toPowerTorsionAdicCompletion M.obj
  exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom

/-- Every counit component of `adicCompletionCoreducedCompleteAdjunctionReducedTorsion` is an
isomorphism. -/
instance instIsIsoCounitAdicCompletionCoreducedCompleteAdjunction (I : Ideal R)
    (N : (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory) :
    IsIso (I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.counit.app N) := by
  rw [← ObjectProperty.isIso_hom_iff]
  have hbij : Function.Bijective
      ((I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.counit.app N).hom).hom := by
    rw [adicCompletionCoreducedCompleteAdjunctionReducedTorsion_counit_app_hom_hom]
    exact Module.bijective_fromAdicCompletionPowerTorsion N.property.2
  exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom

/-- Unconditional module-level Matlis–Greenlees–May categorical equivalence between `I`-coreduced
`I`-adically complete `R`-modules and `I`-reduced `I`-torsion `R`-modules via `Λ_I` and `Γ_I`
(Ssevviiri 2023). -/
@[expose]
noncomputable def mgmCoreducedCompleteEquivReducedTorsion (I : Ideal R) :
    (Module.idealCoreducedCompleteObjProp.{u, u} I).FullSubcategory ≌
      (Module.idealReducedTorsionObjProp.{u, u} I).FullSubcategory :=
  I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.toEquivalence

/-- Definitional unfolding of `Ideal.mgmCoreducedCompleteEquivReducedTorsion`. -/
theorem mgmCoreducedCompleteEquivReducedTorsion_def (I : Ideal R) :
    I.mgmCoreducedCompleteEquivReducedTorsion =
      I.adicCompletionCoreducedCompleteAdjunctionReducedTorsion.toEquivalence := rfl

/-- The forward functor of `Ideal.mgmCoreducedCompleteEquivReducedTorsion` is
`I.adicCompletionFunctorToReducedTorsion`. -/
@[simp]
theorem mgmCoreducedCompleteEquivReducedTorsion_functor (I : Ideal R) :
    I.mgmCoreducedCompleteEquivReducedTorsion.functor =
      I.adicCompletionFunctorToReducedTorsion := rfl

/-- The inverse functor of `Ideal.mgmCoreducedCompleteEquivReducedTorsion` is
`I.powerTorsionFunctorToCoreducedComplete`. -/
@[simp]
theorem mgmCoreducedCompleteEquivReducedTorsion_inverse (I : Ideal R) :
    I.mgmCoreducedCompleteEquivReducedTorsion.inverse =
      I.powerTorsionFunctorToCoreducedComplete := rfl

end SameUniverseAdjunction

end Ideal
