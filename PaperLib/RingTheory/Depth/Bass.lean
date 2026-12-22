module

public import PaperLib.RingTheory.Depth.Grade
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.RingTheory.SimpleModule.Socle

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Socle, Local Bass Numbers, Module Type, Ischebeck's Theorem, and Bass's Formula

This module develops homological invariants of modules over commutative local rings and Noetherian
rings governed by $\mathrm{Ext}^i_R(\kappa, M)$, building on `PaperLib.RingTheory.Depth.Grade`
and `TauCeti.RingTheory.SimpleModule.Socle` (Rees's change-of-rings isomorphism and Gorenstein
local rings live in `PaperLib.RingTheory.Depth.Gorenstein`):

- **Socle and residue-field vector spaces**: over any local ring `(R, 𝔪)` with `κ = ResidueField R`,
  `TauCeti.socle R M = Submodule.torsionBySet R M 𝔪`, `(ResidueField R →ₗ[R] M) ≃ₗ[R] socle R M`,
  and `IsLocalRing.depth M = 0 ↔ socle R M ≠ ⊥`, with canonical `ResidueField R`-module structures
  on `socle R M` and `Ext (Shrink (R ⧸ 𝔪)) M i` (finite-dimensional for Noetherian `R`, finite `M`).
- **Local Bass numbers and module type**: defines `IsLocalRing.bassNumber` and
  `IsLocalRing.moduleType`, proves `R`-linear equivalence invariance, `bassNumber 0 M =
  finrank_κ (socle R M)`, `bassNumber i (M / x M) = bassNumber i M + bassNumber (i + 1) M`, and
  regular-quotient invariance of `moduleType`.
- **Injective dimension tests, Ischebeck's theorem, and Bass's formula**: prime-quotient criterion
  `HasInjectiveDimensionLT M n ↔ ∀ p ∈ Spec(R), Ext^n(R / p, M) = 0`, residue-field test
  `HasInjectiveDimensionLE M n ↔ ∀ i > n, bassNumber i M = 0`, Ischebeck's theorem, Bass's formula
  `injectiveDimension M = IsLocalRing.depth (ModuleCat.of R R)`, and witnesses over `ℚ`.

## Main declarations
- `TauCeti.socle_eq_torsionBySet_maximalIdeal`, `IsLocalRing.residueFieldHomEquivSocle`,
  `IsLocalRing.depth_eq_zero_iff_socle_ne_bot`, `IsLocalRing.bassNumber`, `IsLocalRing.moduleType`.
- `IsLocalRing.bassNumber_zero_eq_finrank_socle`, `IsLocalRing.bassNumber_quotSMulTop`,
  `IsLocalRing.moduleType_quotSMulTop`, `IsLocalRing.moduleType_quot_ofList_of_isWeaklyRegular`,
  `IsLocalRing.moduleType_eq_finrank_socle_quot_ofList`.
- `ModuleCat.subsingleton_ext_finite_iff_forall_prime`,
  `ModuleCat.hasInjectiveDimensionLT_iff_forall_prime`,
  `IsLocalRing.hasInjectiveDimensionLE_iff_forall_bassNumber_eq_zero`,
  `IsLocalRing.injectiveDimension_eq_sSup_bassNumber_ne_zero`,
  `IsLocalRing.injectiveDimension_quotSMulTop`, `IsLocalRing.ischebeck`,
  `IsLocalRing.injectiveDimension_eq_depth_self`.
-/

@[expose] public section

universe v w u
open CategoryTheory Abelian IsLocalRing RingTheory.Sequence Pointwise

/-! ### Socle identification and residue-field vector space structure -/

namespace TauCeti
section LocalSocle
variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- Over any local ring `(R, 𝔪)`, `socle R M = Submodule.torsionBySet R M (maximalIdeal R)`. -/
theorem socle_eq_torsionBySet_maximalIdeal :
    socle R M = Submodule.torsionBySet R M (maximalIdeal R) := by
  refine le_antisymm (socle_le fun S hS x hx ↦ ?_) ?_
  · rw [Submodule.mem_torsionBySet_iff]; rintro ⟨a, ha⟩
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    obtain rfl : m = maximalIdeal R := IsLocalRing.eq_maximalIdeal hm
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e ⟨x, hx⟩)
    have hax : a • (⟨x, hx⟩ : S) = 0 := e.injective <| by
      rw [map_smul, map_zero, ← hr, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, Ideal.Quotient.mk_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ ha)]
    exact congrArg Subtype.val hax
  · rw [le_socle_iff_isSemisimpleModule,
      ← (Submodule.torsionBySet_isTorsionBySet (R := R) (maximalIdeal R)).isSemisimpleModule_iff]
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
    exact IsSemisimpleRing.isSemisimpleModule

variable (R M) in
/-- Over a commutative local ring `(R, 𝔪)`, `TauCeti.socle R M` is annihilated by `𝔪`. -/
theorem isTorsionBySet_socle_maximalIdeal :
    Module.IsTorsionBySet R (socle R M) (maximalIdeal R) := fun ⟨x, hx⟩ ⟨a, ha⟩ ↦ by
  apply Subtype.ext; rw [socle_eq_torsionBySet_maximalIdeal] at hx
  exact (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨a, ha⟩

/-- Canonical `ResidueField R`-vector space structure on `TauCeti.socle R M`. -/
noncomputable instance instModuleResidueFieldSocle : Module (ResidueField R) (socle R M) :=
  (isTorsionBySet_socle_maximalIdeal R M).module

/-- Scalar tower `R → ResidueField R → TauCeti.socle R M`. -/
instance instIsScalarTowerResidueFieldSocle : IsScalarTower R (ResidueField R) (socle R M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Scalar action of `IsLocalRing.residue R r` on `socle R M` agrees with `r • x`. -/
@[simp] theorem residue_smul_socle (r : R) (x : socle R M) :
    IsLocalRing.residue R r • x = r • x := rfl

/-- Over a Noetherian local ring `R`, `socle R M` is finite over `ResidueField R` for finite `M`. -/
instance instFiniteResidueFieldSocle [IsNoetherianRing R] [Module.Finite R M] :
    Module.Finite (ResidueField R) (socle R M) :=
  have : Module.Finite R (socle R M) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  Module.Finite.of_restrictScalars_finite R (ResidueField R) (socle R M)
end LocalSocle
end TauCeti

namespace IsLocalRing
section SocleAndHom
variable {R : Type u} [CommRing R] [IsLocalRing R]

variable (R) in
/-- Evaluation at `1` gives `(ResidueField R →ₗ[R] M) ≃ₗ[R] TauCeti.socle R M`. -/
noncomputable def residueFieldHomEquivSocle (M : Type*) [AddCommGroup M] [Module R M] :
    (ResidueField R →ₗ[R] M) ≃ₗ[R] TauCeti.socle R M :=
  (Ideal.quotientLinearMapEquivTorsionBySet (maximalIdeal R) M).trans
    (LinearEquiv.ofEq _ _ (TauCeti.socle_eq_torsionBySet_maximalIdeal R M).symm)

variable (R) in
/-- Equational unfolding of `IsLocalRing.residueFieldHomEquivSocle`. -/
theorem residueFieldHomEquivSocle_def (M : Type*) [AddCommGroup M] [Module R M] :
    residueFieldHomEquivSocle R M =
      (Ideal.quotientLinearMapEquivTorsionBySet (maximalIdeal R) M).trans
        (LinearEquiv.ofEq _ _ (TauCeti.socle_eq_torsionBySet_maximalIdeal R M).symm) := rfl

/-- The underlying element of `residueFieldHomEquivSocle R M f` in `M` is `f 1`. -/
@[simp, grind =] theorem coe_residueFieldHomEquivSocle_apply {M : Type*} [AddCommGroup M]
    [Module R M] (f : ResidueField R →ₗ[R] M) : (residueFieldHomEquivSocle R M f : M) = f 1 :=
  Ideal.coe_quotientLinearMapEquivTorsionBySet_apply (maximalIdeal R) M f

/-- Applying `(residueFieldHomEquivSocle R M).symm x` to `residue R r` gives `r • (x : M)`. -/
@[simp, grind =] theorem residueFieldHomEquivSocle_symm_apply_residue {M : Type*} [AddCommGroup M]
    [Module R M] (x : TauCeti.socle R M) (r : R) :
    (residueFieldHomEquivSocle R M).symm x (residue R r) = r • (x : M) :=
  Ideal.quotientLinearMapEquivTorsionBySet_symm_apply_mk (maximalIdeal R) M
    ⟨x.val, TauCeti.socle_eq_torsionBySet_maximalIdeal R M ▸ x.property⟩ r

/-- Over any commutative local ring `R`, `depth (ModuleCat.of R M) = 0 ↔ TauCeti.socle R M ≠ ⊥`. -/
theorem depth_eq_zero_iff_socle_ne_bot [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M] :
    IsLocalRing.depth (ModuleCat.of R M) = 0 ↔ TauCeti.socle R M ≠ ⊥ := by
  rw [IsLocalRing.depth, Ideal.depth_eq_zero_iff_torsionBySet_ne_bot,
    TauCeti.socle_eq_torsionBySet_maximalIdeal]
end SocleAndHom

/-! ### `ResidueField` action on `Ext`, local Bass numbers, and module type -/

section BassDefs
variable {R : Type u} [CommRing R]

/-- For any ideal `I` of `R`, `Ext (Shrink (R ⧸ I)) M i` is annihilated by `I`. -/
theorem isTorsionBySet_ext_quotient [Small.{v} R] (I : Ideal R) (M : ModuleCat.{v} R) (i : ℕ) :
    Module.IsTorsionBySet R (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M i) I := fun x ⟨r, hr⟩ ↦ by
  have hann : r ∈ Module.annihilator R (ModuleCat.of R (Shrink.{v} (R ⧸ I))) := by
    rwa [(Shrink.linearEquiv R (R ⧸ I)).annihilator_eq, Ideal.annihilator_quotient]
  exact Ext.smul_eq_zero_of_mem_annihilator_left hann x
variable [IsLocalRing R]

private def linearMapExtendScalarsResidueField {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module (ResidueField R) V] [IsScalarTower R (ResidueField R) V]
    [Module R W] [Module (ResidueField R) W] [IsScalarTower R (ResidueField R) W]
    (f : V →ₗ[R] W) : V →ₗ[ResidueField R] W where
  toFun := f; map_add' := f.map_add
  map_smul' c v := by
    obtain ⟨r, rfl⟩ := residue_surjective c
    rw [RingHom.id_apply, ← ResidueField.algebraMap_eq, algebraMap_smul, algebraMap_smul,
      f.map_smul]

private def linearEquivExtendScalarsResidueField {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module (ResidueField R) V] [IsScalarTower R (ResidueField R) V]
    [Module R W] [Module (ResidueField R) W] [IsScalarTower R (ResidueField R) W]
    (e : V ≃ₗ[R] W) : V ≃ₗ[ResidueField R] W :=
  { e with map_smul' := (linearMapExtendScalarsResidueField e.toLinearMap).map_smul' }
variable [Small.{v} R]

/-- Canonical `ResidueField R`-module structure on `Ext (Shrink (R ⧸ maximalIdeal R)) M i`. -/
noncomputable instance instModuleResidueFieldExt (M : ModuleCat.{v} R) (i : ℕ) :
    Module (ResidueField R) (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) :=
  (isTorsionBySet_ext_quotient (maximalIdeal R) M i).module

/-- Scalar tower `R → ResidueField R → Ext (Shrink (R ⧸ maximalIdeal R)) M i`. -/
instance instIsScalarTowerResidueFieldExt (M : ModuleCat.{v} R) (i : ℕ) :
    IsScalarTower R (ResidueField R)
      (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Scalar action of `residue R r` on `Ext (Shrink (R ⧸ maximalIdeal R)) M i` agrees with
`r • x`. -/
@[simp] theorem residue_smul_ext {M : ModuleCat.{v} R} {i : ℕ} (r : R)
    (x : Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) :
    residue R r • x = r • x := rfl

/-- Over a Noetherian local ring `R`, `Ext (Shrink (R ⧸ 𝔪)) M i` is finite over `ResidueField R`. -/
instance instFiniteResidueFieldExt [IsNoetherianRing R] (M : ModuleCat.{v} R) [Module.Finite R M]
    (i : ℕ) : Module.Finite (ResidueField R)
      (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) :=
  have : Module.Finite R (Shrink.{v} (R ⧸ maximalIdeal R)) :=
    Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).symm
  have : Module.Finite R (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) := this
  Module.Finite.of_restrictScalars_finite R (ResidueField R) _

/-- The `i`-th local Bass number $\mu_i(\mathfrak{m}, M) := \dim_\kappa \mathrm{Ext}^i_R(\kappa, M)$
over `(R, 𝔪)` with `κ = ResidueField R`. -/
noncomputable def bassNumber (i : ℕ) (M : ModuleCat.{v} R) : ℕ :=
  Module.finrank (ResidueField R) (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i)

/-- Definitional unfolding of `IsLocalRing.bassNumber` as a `ResidueField R`-`finrank`. -/
theorem bassNumber_def (i : ℕ) (M : ModuleCat.{v} R) :
    bassNumber i M = Module.finrank (ResidueField R)
      (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) := rfl

/-- Every local Bass number of a subsingleton module is `0`. -/
@[simp] theorem bassNumber_of_subsingleton (i : ℕ) (M : ModuleCat.{v} R) [Subsingleton M] :
    bassNumber i M = 0 := by
  have : Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mp
      ((extFunctorObj _ i).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr ‹_›))
  exact Module.finrank_zero_of_subsingleton

/-- Isomorphic objects in `ModuleCat.{v} R` over a local ring `R` have equal Bass numbers. -/
theorem bassNumber_eq_of_iso (i : ℕ) {M N : ModuleCat.{v} R} (e : M ≅ N) :
    bassNumber i M = bassNumber i N := by
  let K₀ := ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))
  let eR : Ext K₀ M i ≃ₗ[R] Ext K₀ N i := ((linearExtFunctorObj R K₀ i).mapIso e).toLinearEquiv
  exact (linearEquivExtendScalarsResidueField eR).finrank_eq

private lemma bassNumber_uliftFunctor_obj [Small.{max v w} R] (i : ℕ) (M : ModuleCat.{v} R) :
    bassNumber i ((ModuleCat.uliftFunctor.{w} R).obj M) = bassNumber i M := by
  let F := ModuleCat.uliftFunctor.{w} R; let K₀ := ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))
  let K₁ := ModuleCat.of R (Shrink.{max v w} (R ⧸ maximalIdeal R))
  let e₁ : Ext K₀ M i ≃ₗ[R] Ext (F.obj K₀) (F.obj M) i :=
    LinearEquiv.ofBijective (F.mapExtLinearMap R K₀ M i)
      (Functor.mapExt_bijective_of_preservesProjectiveObjects F K₀ M i)
  let isoK : F.obj K₀ ≅ K₁ :=
    (ULift.moduleEquiv.trans ((Shrink.linearEquiv.{v, u} R (R ⧸ maximalIdeal R)).trans
      (Shrink.linearEquiv.{max v w, u} R (R ⧸ maximalIdeal R)).symm)).toModuleIso
  let e₂ : Ext (F.obj K₀) (F.obj M) i ≃ₗ[R] Ext K₁ (F.obj M) i :=
    (((linearExtFunctor R (ModuleCat.{max v w} R) i).mapIso isoK.symm.op).app
      (F.obj M)).toLinearEquiv
  exact (linearEquivExtendScalarsResidueField (e₁.trans e₂)).symm.finrank_eq

/-- Universe-polymorphic `R`-linear equivalence invariance of `IsLocalRing.bassNumber`. -/
theorem bassNumber_eq_of_linearEquiv [Small.{w} R] (i : ℕ) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    bassNumber i (ModuleCat.of R M) = bassNumber i (ModuleCat.of R N) := by
  have : Small.{max v w} R := small_lift R
  rw [← bassNumber_uliftFunctor_obj.{v, w} i (ModuleCat.of R M),
    ← bassNumber_uliftFunctor_obj.{w, v} i (ModuleCat.of R N)]
  exact bassNumber_eq_of_iso i
    (ULift.moduleEquiv.trans (e.trans ULift.moduleEquiv.symm)).toModuleIso

/-- The **type** $r(M) \in \mathbb{N}$ of an `R`-module `M` over `(R, 𝔪)`: `bassNumber t M` when
`IsLocalRing.depth M = (t : ℕ)`, and `0` when `IsLocalRing.depth M = ⊤`. -/
noncomputable def moduleType (M : ModuleCat.{v} R) : ℕ :=
  if IsLocalRing.depth M = ⊤ then 0 else bassNumber (IsLocalRing.depth M).toNat M

/-- Definitional unfolding of `IsLocalRing.moduleType` in terms of `depth` and `bassNumber`. -/
theorem moduleType_def (M : ModuleCat.{v} R) :
    moduleType M = if depth M = ⊤ then 0 else bassNumber (depth M).toNat M := rfl

/-- When `IsLocalRing.depth M = (t : ℕ)`, `moduleType M = bassNumber t M`. -/
theorem moduleType_eq_bassNumber_of_depth_eq {M : ModuleCat.{v} R} {t : ℕ} (h : depth M = t) :
    moduleType M = bassNumber t M := by simp [moduleType_def, h, ENat.natCast_ne_top]

/-- When `IsLocalRing.depth M = ⊤`, `moduleType M = 0`. -/
theorem moduleType_eq_zero_of_depth_eq_top {M : ModuleCat.{v} R} (h : depth M = ⊤) :
    moduleType M = 0 := by simp [moduleType_def, h]

/-- The module type of a subsingleton module is `0`. -/
@[simp] theorem moduleType_of_subsingleton (M : ModuleCat.{v} R) [Subsingleton M] :
    moduleType M = 0 := moduleType_eq_zero_of_depth_eq_top (depth_eq_top_of_subsingleton M)

/-- Isomorphic objects in `ModuleCat.{v} R` over a local ring `R` have equal `moduleType`. -/
theorem moduleType_eq_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N) : moduleType M = moduleType N := by
  rw [moduleType_def, moduleType_def, depth_eq_of_iso e]
  split_ifs <;> [rfl; exact bassNumber_eq_of_iso _ e]

/-- Universe-polymorphic `R`-linear equivalence invariance of `IsLocalRing.moduleType`. -/
theorem moduleType_eq_of_linearEquiv [Small.{w} R] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    moduleType (ModuleCat.of R M) = moduleType (ModuleCat.of R N) := by
  rw [moduleType_def, moduleType_def, depth_eq_of_linearEquiv e]
  split_ifs <;> [rfl; exact bassNumber_eq_of_linearEquiv _ e]

/-- Over any commutative local ring `R`, `bassNumber 0 M` equals the `ResidueField R`-dimension of
`TauCeti.socle R M`. -/
theorem bassNumber_zero_eq_finrank_socle (M : ModuleCat.{v} R) :
    bassNumber 0 M = Module.finrank (ResidueField R) (TauCeti.socle R M) := by
  let eR : Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M 0 ≃ₗ[R] TauCeti.socle R M :=
    ((Ext.linearEquiv₀ (R := R)).trans (ModuleCat.homLinearEquiv (S := R))).trans
      (((Shrink.linearEquiv R (R ⧸ maximalIdeal R)).arrowCongr
        (LinearEquiv.refl R M)).trans (residueFieldHomEquivSocle R M))
  exact (linearEquivExtendScalarsResidueField eR).finrank_eq
end BassDefs

/-! ### Bass-number characterizations, addition law, and quotient invariance of type -/

section BassProperties
variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R] [IsNoetherianRing R]

/-- Over a Noetherian local ring `R`, for finite `M`, `bassNumber i M = 0` iff
`Ext (Shrink (R ⧸ maximalIdeal R)) M i` is subsingleton. -/
theorem bassNumber_eq_zero_iff (i : ℕ) (M : ModuleCat.{v} R) [Module.Finite R M] :
    bassNumber i M = 0 ↔
      Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) :=
  Module.finrank_zero_iff

/-- Over a Noetherian local ring `R`, for finite `M`, `bassNumber i M ≠ 0` iff
`Ext (Shrink (R ⧸ maximalIdeal R)) M i` is nontrivial. -/
theorem bassNumber_ne_zero_iff (i : ℕ) (M : ModuleCat.{v} R) [Module.Finite R M] :
    bassNumber i M ≠ 0 ↔
      Nontrivial (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M i) := by
  rw [Ne, bassNumber_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- Over a Noetherian local ring `R`, `depth M = sSup {n | ∀ i < n, bassNumber i M = 0}` for
finitely generated `M`. -/
theorem depth_eq_sSup_bassNumber_eq_zero (M : ModuleCat.{v} R) [Module.Finite R M] :
    IsLocalRing.depth M = sSup {n : ℕ∞ | ∀ i : ℕ, i < n → bassNumber i M = 0} := by
  simp only [IsLocalRing.depth, Ideal.depth, ModuleCat.depth, bassNumber_eq_zero_iff]

/-- Over a Noetherian local ring `R`, for finite `M`, `moduleType M = 0 ↔ Subsingleton M`. -/
theorem moduleType_eq_zero_iff (M : ModuleCat.{v} R) [Module.Finite R M] :
    moduleType M = 0 ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ moduleType_of_subsingleton M⟩
  by_contra hM; rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp
    (mt (IsLocalRing.depth_eq_top_iff M).mp (not_subsingleton_iff_nontrivial.mpr hM))
  exact ((bassNumber_ne_zero_iff t M).mpr (((ModuleCat.depth_eq_iff _ M t).mp ht.symm).1))
    (moduleType_eq_bassNumber_of_depth_eq ht.symm ▸ h)

/-- Over a Noetherian local ring `R`, for finite `M`, `0 < moduleType M ↔ Nontrivial M`. -/
theorem moduleType_pos_iff (M : ModuleCat.{v} R) [Module.Finite R M] :
    0 < moduleType M ↔ Nontrivial M := by
  rw [Nat.pos_iff_ne_zero, Ne, moduleType_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- **Bass-number addition law.** Over a Noetherian local ring `(R, 𝔪)`, for finite `M` and
`M`-regular `x ∈ 𝔪`, `bassNumber i (QuotSMulTop x M) = bassNumber i M + bassNumber (i + 1) M`. -/
theorem bassNumber_quotSMulTop (i : ℕ) (M : ModuleCat.{v} R) [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    bassNumber i (ModuleCat.of R (QuotSMulTop x M)) =
      bassNumber i M + bassNumber (i + 1) M := by
  let K₀ := ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R)); let S := M.smulShortComplex x
  have hX₁ : S.X₁ = M := rfl; have hX₂ : S.X₂ = M := rfl
  have hX₃ : S.X₃ = ModuleCat.of R (QuotSMulTop x M) := rfl
  have _ : Module.Finite (ResidueField R) (Ext K₀ S.X₃ i) := by rw [hX₃]; infer_instance
  let gκ := linearMapExtendScalarsResidueField
    (Ext.postcompOfLinear (Ext.mk₀ S.g) R K₀ (add_zero i))
  let δκ := linearMapExtendScalarsResidueField
    (Ext.postcompOfLinear reg.smulShortComplex_shortExact.extClass R K₀ (rfl : i + 1 = i + 1))
  have hg_inj : Function.Injective gκ :=
    (maximalIdeal R).injective_postcomp_smulShortComplex_g M hx reg i
  have hδ_surj : Function.Surjective δκ :=
    (maximalIdeal R).surjective_postcomp_smulShortComplex_extClass M hx reg i
  have hker_eq : LinearMap.ker δκ = LinearMap.range gκ :=
    Submodule.ext fun z ↦ (maximalIdeal R).exact_postcomp_smulShortComplex M reg i z
  have hdim := LinearMap.finrank_range_add_finrank_ker δκ
  rw [LinearMap.range_eq_top.mpr hδ_surj, (Submodule.topEquiv (R := ResidueField R)).finrank_eq,
    hker_eq, (LinearEquiv.ofInjective gκ hg_inj).symm.finrank_eq] at hdim
  change bassNumber (i + 1) M + bassNumber i M = bassNumber i (ModuleCat.of R (QuotSMulTop x M))
    at hdim
  omega

/-- **Quotient invariance of module type.** Over a Noetherian local ring `(R, 𝔪)`, dividing a
finite `R`-module `M` by an `M`-regular `x ∈ 𝔪` preserves `moduleType`. -/
theorem moduleType_quotSMulTop (M : ModuleCat.{v} R) [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    moduleType (ModuleCat.of R (QuotSMulTop x M)) = moduleType M := by
  cases subsingleton_or_nontrivial M with
  | inl _ =>
    have : Subsingleton (QuotSMulTop x M) :=
      Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    rw [moduleType_of_subsingleton, moduleType_of_subsingleton]
  | inr hntr =>
    let Q := ModuleCat.of R (QuotSMulTop x M)
    have hshift : IsLocalRing.depth Q + 1 = IsLocalRing.depth M :=
      (maximalIdeal R).depth_quotSMulTop_succ_eq_depth M hx reg
    have hM_ne_top : IsLocalRing.depth M ≠ ⊤ :=
      mt (IsLocalRing.depth_eq_top_iff M).mp (not_subsingleton_iff_nontrivial.mpr hntr)
    obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (fun htop ↦
      hM_ne_top (by rw [← hshift, htop, top_add]) : IsLocalRing.depth Q ≠ ⊤)
    have hM_depth : IsLocalRing.depth M = (s + 1 : ℕ) := by rw [← hshift, ← hs, Nat.cast_succ]
    have hs_lt : (s : ℕ∞) < IsLocalRing.depth M := by
      rw [hM_depth]; exact_mod_cast Nat.lt_succ_self s
    rw [moduleType_eq_bassNumber_of_depth_eq hs.symm,
      moduleType_eq_bassNumber_of_depth_eq hM_depth, bassNumber_quotSMulTop s M hx reg,
      (bassNumber_eq_zero_iff s M).mpr (ModuleCat.subsingleton_ext_of_lt_depth hs_lt), zero_add]

/-- Over a Noetherian local ring `(R, 𝔪)`, dividing a finite `R`-module `M` by any weakly
`M`-regular sequence `rs` in `𝔪` preserves `moduleType`. -/
theorem moduleType_quot_ofList_of_isWeaklyRegular (M : ModuleCat.{v} R) [Module.Finite R M]
    (rs : List R) (reg : IsWeaklyRegular M rs) (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    moduleType (ModuleCat.of R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M))) = moduleType M := by
  induction rs generalizing M with
  | nil => exact moduleType_eq_of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp))
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isWeaklyRegular_cons_iff M r rs).mp reg
    obtain ⟨hr_mem, hrs_mem⟩ := List.forall_mem_cons.mp hmem
    rw [moduleType_eq_of_linearEquiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs),
      ih (ModuleCat.of R (QuotSMulTop r M)) hrs hrs_mem, moduleType_quotSMulTop M hr_mem hr]

/-- Over a Noetherian local ring `(R, 𝔪)`, for finite `M` and weakly `M`-regular `rs` in `𝔪` with
`(rs.length : ℕ∞) = IsLocalRing.depth M`, `moduleType M = finrank_κ (socle R (M ⧸ (rs) M))`. -/
theorem moduleType_eq_finrank_socle_quot_ofList (M : ModuleCat.{v} R) [Module.Finite R M]
    (rs : List R) (reg : IsWeaklyRegular M rs)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) (hlen : (rs.length : ℕ∞) = IsLocalRing.depth M) :
    moduleType M =
      Module.finrank (ResidueField R)
        (TauCeti.socle R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M))) := by
  let Q := ModuleCat.of R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M))
  have hadd : IsLocalRing.depth Q + rs.length = 0 + rs.length := by
    rw [zero_add]
    exact ((maximalIdeal R).depth_add_length_eq_depth_of_isWeaklyRegular M rs reg hmem).trans
      hlen.symm
  have hdQ : IsLocalRing.depth Q = (0 : ℕ) := le_antisymm
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top rs.length)).mp hadd.le) zero_le
  rw [← moduleType_quot_ofList_of_isWeaklyRegular M rs reg hmem,
    moduleType_eq_bassNumber_of_depth_eq hdQ, bassNumber_zero_eq_finrank_socle Q]
end BassProperties
end IsLocalRing

/-! ### Prime-quotient criterion for injective dimension over Noetherian rings -/

namespace ModuleCat
section PrimeQuotientCriterion
variable {R : Type u} [CommRing R] [Small.{v} R]

private noncomputable def extLinearEquivOfIsoLeft {X Y : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) (M : ModuleCat.{v} R) (k : ℕ) :
    Ext (ModuleCat.of R X) M k ≃ (Ext (ModuleCat.of R Y) M k) :=
  ((((linearExtFunctor R (ModuleCat.{v} R) k).mapIso e.toModuleIso.symm.op).app
    M).toLinearEquiv).toEquiv

variable [IsNoetherianRing R]

private lemma subsingleton_ext_of_forall_prime_ge (I₀ : Ideal R) (N M : ModuleCat.{v} R)
    [Module.Finite R N] (hann : I₀ ≤ Module.annihilator R N) (k : ℕ)
    (hprime : ∀ (p : Ideal R), p.IsPrime → I₀ ≤ p →
      Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ p))) M k)) :
    Subsingleton (Ext N M k) := by
  by_contra hnot; rw [not_subsingleton_iff_nontrivial] at hnot
  let S : Set (Submodule R N) :=
    {K : Submodule R N | Nontrivial (Ext (ModuleCat.of R (N ⧸ K)) M k)}
  have hbot : (⊥ : Submodule R N) ∈ S :=
    (extLinearEquivOfIsoLeft (Submodule.quotEquivOfEqBot (⊥ : Submodule R N) rfl) M
      k).nontrivial_congr.mpr hnot
  obtain ⟨K, hKS, hmax⟩ := wellFounded_gt.has_min S ⟨⊥, hbot⟩
  have _ : Nontrivial (Ext (ModuleCat.of R (N ⧸ K)) M k) := hKS
  have hNK_ntr : Nontrivial (N ⧸ K) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hzero : Limits.IsZero (Opposite.op (ModuleCat.of R (N ⧸ K))) :=
      (ModuleCat.isZero_iff_subsingleton.mpr hsub).op
    have : Subsingleton (Ext (ModuleCat.of R (N ⧸ K)) M k) :=
      AddCommGrpCat.isZero_of_iff_subsingleton.mp (((extFunctor.{v} k).map_isZero hzero).obj M)
    exact false_of_nontrivial_of_subsingleton (Ext (ModuleCat.of R (N ⧸ K)) M k)
  obtain ⟨p, hp_ass⟩ := associatedPrimes.nonempty R (N ⧸ K)
  have hI₀p : I₀ ≤ p := by
    obtain ⟨_, z, rfl⟩ := isAssociatedPrime_iff.mp hp_ass
    intro a ha; rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    induction z using Submodule.Quotient.induction_on with | H y => ?_
    rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.mp (hann ha) y,
      Submodule.Quotient.mk_zero]
  obtain ⟨hp_prime, f, hf_inj⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap p (N ⧸ K)).mp hp_ass
  let L : Submodule R (N ⧸ K) := LinearMap.range f; let K' : Submodule R N := L.comap K.mkQ
  have hKK' : K ≤ K' := fun x hx ↦ by
    change K.mkQ x ∈ L; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
    exact L.zero_mem
  have hlt : K < K' := lt_of_le_of_ne hKK' fun heq ↦ by
    have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
    obtain ⟨y, hy⟩ := K.mkQ_surjective (f 1)
    have hyK : y ∈ K := heq ▸ show K.mkQ y ∈ L by rw [hy]; exact ⟨1, rfl⟩
    have hf1 : f 1 = 0 := by
      rw [← hy, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hyK]
    exact one_ne_zero (hf_inj (hf1.trans f.map_zero.symm))
  have hK'_sub : Subsingleton (Ext (ModuleCat.of R (N ⧸ K')) M k) :=
    not_nontrivial_iff_subsingleton.mp fun hK'_ntr ↦ hmax K' hK'_ntr hlt
  have hmap_eq : Submodule.map K.mkQ K' = L :=
    Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
  let eQuot : ((N ⧸ K) ⧸ L) ≃ₗ[R] (N ⧸ K') :=
    (Submodule.quotEquivOfEq L (Submodule.map K.mkQ K') hmap_eq.symm).trans
      (Submodule.quotientQuotientEquivQuotient K K' hKK')
  have hQuotL_sub : Subsingleton (Ext (ModuleCat.of R ((N ⧸ K) ⧸ L)) M k) :=
    (extLinearEquivOfIsoLeft eQuot M k).subsingleton_congr.mpr hK'_sub
  let eL : Shrink.{v} (R ⧸ p) ≃ₗ[R] L :=
    (Shrink.linearEquiv R (R ⧸ p)).trans (LinearEquiv.ofInjective f hf_inj)
  have hL_sub : Subsingleton (Ext (ModuleCat.of R L) M k) :=
    (extLinearEquivOfIsoLeft eL M k).subsingleton_congr.mp (hprime p hp_prime hI₀p)
  let SC := LinearMap.shortComplexKer L.mkQ
  have hSC : SC.ShortExact := LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective L)
  have hX₁_sub : Subsingleton (Ext SC.X₁ M k) :=
    (extLinearEquivOfIsoLeft (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ L)) M
      k).subsingleton_congr.mpr hL_sub
  have zero3 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr hQuotL_sub
  have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr hX₁_sub
  have : Subsingleton (Ext (ModuleCat.of R (N ⧸ K)) M k) :=
    AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      (Ext.contravariant_sequence_exact₂' hSC M k)
      (zero3.eq_zero_of_src _) (zero1.eq_zero_of_tgt _)
  exact false_of_nontrivial_of_subsingleton (Ext (ModuleCat.of R (N ⧸ K)) M k)

/-- Over a Noetherian ring `R`, `Ext N M n` vanishes for all finite `N` iff
`Ext (Shrink (R ⧸ p)) M n` vanishes for all `p ∈ Spec(R)`. -/
theorem subsingleton_ext_finite_iff_forall_prime (M : ModuleCat.{v} R) (n : ℕ) :
    (∀ (N : ModuleCat.{v} R) [Module.Finite R N], Subsingleton (Ext N M n)) ↔
      ∀ p : PrimeSpectrum R,
        Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ p.asIdeal))) M n) := by
  refine ⟨fun h p ↦ ?_, fun h N _ ↦
    subsingleton_ext_of_forall_prime_ge ⊥ N M bot_le n fun p hp _ ↦ h ⟨p, hp⟩⟩
  have : Module.Finite R (Shrink.{v} (R ⧸ p.asIdeal)) :=
    Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ p.asIdeal)).symm
  exact @h (ModuleCat.of R (Shrink.{v} (R ⧸ p.asIdeal))) this

/-- **Prime-quotient criterion for injective dimension.** Over a Noetherian ring `R`, an arbitrary
`R`-module `M` satisfies `HasInjectiveDimensionLT M n` iff `Ext (Shrink (R ⧸ p)) M n` vanishes for
every prime `p ∈ Spec(R)`. -/
theorem hasInjectiveDimensionLT_iff_forall_prime (M : ModuleCat.{v} R) (n : ℕ) :
    HasInjectiveDimensionLT M n ↔
      ∀ p : PrimeSpectrum R,
        Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ p.asIdeal))) M n) := by
  refine ⟨fun h p ↦ HasInjectiveDimensionLT.subsingleton M n n le_rfl _, ?_⟩
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    match n with
    | 0 =>
      intro h0
      rw [hasInjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton]
      by_contra hntr; rw [not_subsingleton_iff_nontrivial] at hntr
      obtain ⟨p, hp_mem⟩ := associatedPrimes.nonempty R M
      obtain ⟨hp_prime, f, hf_inj⟩ :=
        (isAssociatedPrime_iff_exists_injective_linearMap p M).mp hp_mem
      have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
      have hhom_ntr : Nontrivial (R ⧸ p →ₗ[R] M) :=
        ⟨⟨f, 0, fun h ↦ one_ne_zero (hf_inj (by simpa using LinearMap.congr_fun h 1))⟩⟩
      have : Nontrivial (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ p))) M 0) :=
        ((Ext.addEquiv₀.trans ModuleCat.homAddEquiv).trans
          ((Shrink.linearEquiv R (R ⧸ p)).arrowCongr
            (LinearEquiv.refl R M)).toAddEquiv).nontrivial_congr.mpr hhom_ntr
      have := h0 ⟨p, hp_prime⟩
      exact false_of_nontrivial_of_subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ p))) M 0)
    | 1 =>
      intro h1
      rw [← injective_iff_hasInjectiveDimensionLT_one, ← Module.injective_iff_injective_object R M,
        ← Module.Baer.iff_injective]
      have hfin := (subsingleton_ext_finite_iff_forall_prime M 1).mpr h1
      intro I g
      let eI := Shrink.linearEquiv.{v, u} R I; let eR := Shrink.linearEquiv.{v, u} R R
      let eQ := Shrink.linearEquiv.{v, u} R (R ⧸ I)
      have hSE := ModuleCat.shortComplexOfConj_shortExact eI eR eQ I.subtype I.mkQ
        (LinearMap.exact_subtype_mkQ I) I.injective_subtype (Submodule.mkQ_surjective I)
      have : Module.Finite R (Shrink.{v} (R ⧸ I)) := Module.Finite.equiv eQ.symm
      have hsubQ : Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M 1) :=
        @hfin (ModuleCat.of R (Shrink.{v} (R ⧸ I))) this
      let g₀ : ModuleCat.of R (Shrink.{v} I) ⟶ M := ModuleCat.ofHom (g.comp eI.toLinearMap)
      obtain ⟨φ, hφ⟩ := Ext.contravariant_sequence_exact₁ hSE M (Ext.mk₀ g₀) (zero_add 1)
        (hsubQ.elim _ _)
      obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective φ
      have hcomm : (ModuleCat.shortComplexOfConj eI eR eQ I.subtype I.mkQ
          (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero).f ≫ ψ = g₀ :=
        Ext.homEquiv₀.symm.injective (by simpa using hφ)
      refine ⟨ψ.hom.comp eR.symm.toLinearMap, fun x hx ↦ ?_⟩
      have hx_eq := congrArg (fun k : ModuleCat.of R (Shrink.{v} I) ⟶ M ↦
        k.hom (eI.symm ⟨x, hx⟩)) hcomm
      dsimp only [ModuleCat.shortComplexOfConj, ModuleCat.shortComplexOfCompEqZero, g₀] at hx_eq
      simpa [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] using hx_eq
    | n + 2 =>
      intro hn2
      let ⟨E, hE_inj, f, hf_mono⟩ := EnoughInjectives.presentation M
      let S : ShortComplex (ModuleCat.{v} R) :=
        ModuleCat.shortComplexOfCompEqZero f.hom f.hom.range.mkQ
          f.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
      have exactS : S.ShortExact := ModuleCat.shortComplex_shortExact S
        f.hom.exact_map_mkQ_range ((ModuleCat.mono_iff_injective f).mp hf_mono)
        (Submodule.mkQ_surjective _)
      have hX₁ : S.X₁ = M := rfl; have hX₂ : S.X₂ = E := rfl
      have hX₃_prime : ∀ p : PrimeSpectrum R,
          Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ p.asIdeal))) S.X₃ (n + 1)) := by
        intro p
        let P := ModuleCat.of R (Shrink.{v} (R ⧸ p.asIdeal))
        have hM_sub : Subsingleton (Ext P S.X₁ (n + 2)) := hX₁ ▸ hn2 p
        have : Injective S.X₂ := hX₂ ▸ hE_inj
        refine subsingleton_of_forall_eq 0 fun y ↦ ?_
        obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ P exactS y (rfl : (n + 1) + 1 = n + 2)
          (hM_sub.elim _ _)
        rw [z.eq_zero_of_injective, Ext.zero_comp]
      exact hX₁ ▸ (exactS.hasInjectiveDimensionLT_X₃_iff n (hX₂ ▸ hE_inj)).mp
        (ih (n + 1) (Nat.lt_succ_self (n + 1)) S.X₃ hX₃_prime)

/-- Over a Noetherian ring `R`, `injectiveDimension M < (n : ℕ)` iff `Ext (Shrink (R ⧸ p)) M n`
vanishes for every prime `p ∈ Spec(R)`. -/
theorem injectiveDimension_lt_natCast_iff_forall_prime (M : ModuleCat.{v} R) (n : ℕ) :
    injectiveDimension M < (n : ℕ) ↔
      ∀ p : PrimeSpectrum R,
        Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ p.asIdeal))) M n) :=
  injectiveDimension_lt_iff.trans (hasInjectiveDimensionLT_iff_forall_prime M n)
end PrimeQuotientCriterion
end ModuleCat

/-! ### Residue-field test, Ischebeck's theorem, and Bass's formula over local rings -/

namespace IsLocalRing
section IschebeckAndBass
variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R] [IsNoetherianRing R]

private lemma subsingleton_ext_of_smulShortComplex_right (N M : ModuleCat.{v} R)
    [Module.Finite R N] [Module.Finite R M] {x : R} (hx : x ∈ maximalIdeal R)
    (reg : IsSMulRegular N x) (i : ℕ)
    (hQ : Subsingleton (Ext (ModuleCat.of R (QuotSMulTop x N)) M (i + 1))) :
    Subsingleton (Ext N M i) := by
  let S : ShortComplex (ModuleCat.{v} R) :=
    ShortComplex.mk (x • 𝟙 N) (ModuleCat.ofHom (x • (⊤ : Submodule R N)).mkQ)
      (N.smulShortComplex x).zero
  have hS_eq : N.smulShortComplex x = S := rfl
  have hSE : S.ShortExact := hS_eq ▸ reg.smulShortComplex_shortExact
  have hQ' : Subsingleton (Ext S.X₃ M (i + 1)) := hQ
  have hle : (⊤ : Submodule R (Ext N M i)) ≤ maximalIdeal R • ⊤ := by
    rintro e -
    obtain ⟨e₂, he₂⟩ := Ext.contravariant_sequence_exact₁ hSE M e (add_comm 1 i) (hQ'.elim _ _)
    have hmul : e = x • e₂ := by
      dsimp only [S] at e₂ he₂; rw [← he₂, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
    rw [hmul]; exact Submodule.smul_mem_smul hx Submodule.mem_top
  by_contra hntr; rw [not_subsingleton_iff_nontrivial] at hntr
  exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (IsLocalRing.maximalIdeal_le_jacobson _) (top_le_iff.mp hle).symm

/-- **Residue-field test for injective dimension.** Over a Noetherian local ring `(R, 𝔪)`, a
finite `R`-module `M` satisfies `HasInjectiveDimensionLE M n ↔ ∀ i > n, bassNumber i M = 0`. -/
theorem hasInjectiveDimensionLE_iff_forall_bassNumber_eq_zero (M : ModuleCat.{v} R)
    [Module.Finite R M] (n : ℕ) :
    HasInjectiveDimensionLE M n ↔ ∀ i > n, bassNumber i M = 0 := by
  refine ⟨fun h i hi ↦ (bassNumber_eq_zero_iff i M).mpr
    (HasInjectiveDimensionLT.subsingleton M (n + 1) i hi _), fun hbass ↦ ?_⟩
  rw [HasInjectiveDimensionLE, ModuleCat.hasInjectiveDimensionLT_iff_forall_prime]
  suffices hprime : ∀ J : Ideal R, J.IsPrime →
      ∀ i > n, Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ J))) M i) from
    fun p ↦ hprime p.asIdeal p.isPrime (n + 1) (Nat.lt_succ_self n)
  intro J
  refine wellFounded_gt.induction
    (C := fun J : Ideal R ↦ J.IsPrime →
      ∀ i > n, Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ J))) M i))
    J fun J ih hJ i hi ↦ ?_
  rcases eq_or_lt_of_le (IsLocalRing.le_maximalIdeal hJ.ne_top) with rfl | hlt
  · exact (bassNumber_eq_zero_iff i M).mp (hbass i hi)
  · obtain ⟨x, hx_max, hx_notJ⟩ := exists_mem_notMem_of_lt hlt
    let P := ModuleCat.of R (Shrink.{v} (R ⧸ J))
    have : Module.Finite R P :=
      show Module.Finite R (Shrink.{v} (R ⧸ J)) from
        Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ J)).symm
    have hregQ : IsSMulRegular (R ⧸ J) x := fun a b hab ↦ by
      obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b; dsimp only at hab
      rw [← Ideal.Quotient.algebraMap_eq, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, ← mul_sub] at hab
      exact Ideal.Quotient.eq.mpr ((hJ.mem_or_mem hab).resolve_left hx_notJ)
    have hregP : IsSMulRegular P x :=
      ((Shrink.linearEquiv R (R ⧸ J)).symm.isSMulRegular_congr x).mp hregQ
    have hannQ : J ⊔ Ideal.span {x} ≤ Module.annihilator R (QuotSMulTop x P) := by
      refine sup_le (fun a ha ↦ Module.mem_annihilator.mpr fun q ↦ ?_)
        ((Ideal.span_singleton_le_iff_mem _).mpr (QuotSMulTop.mem_annihilator P x))
      induction q using Submodule.Quotient.induction_on with | H y => ?_
      have hannP : a ∈ Module.annihilator R P := by
        rwa [(Shrink.linearEquiv R (R ⧸ J)).annihilator_eq, Ideal.annihilator_quotient]
      rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.mp hannP y,
        Submodule.Quotient.mk_zero]
    have hJ_lt : J < J ⊔ Ideal.span {x} := lt_of_le_of_ne le_sup_left fun heq ↦ hx_notJ <| by
      have hx_mem : x ∈ J ⊔ Ideal.span {x} :=
        Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
      rwa [← heq] at hx_mem
    exact subsingleton_ext_of_smulShortComplex_right P M hx_max hregP i
      (ModuleCat.subsingleton_ext_of_forall_prime_ge (J ⊔ Ideal.span {x})
        (ModuleCat.of R (QuotSMulTop x P)) M hannQ (i + 1)
        fun q hq hJq ↦ ih q (lt_of_lt_of_le hJ_lt hJq) hq (i + 1) (Nat.lt_succ_of_lt hi))

/-- Over a Noetherian local ring `R`, for finite `M`, `injectiveDimension M ≤ (n : ℕ)` iff
`∀ i > n, bassNumber i M = 0`. -/
theorem injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero (M : ModuleCat.{v} R)
    [Module.Finite R M] (n : ℕ) :
    injectiveDimension M ≤ (n : ℕ) ↔ ∀ i > n, bassNumber i M = 0 :=
  (injectiveDimension_le_iff M n).trans (hasInjectiveDimensionLE_iff_forall_bassNumber_eq_zero M n)

/-- Over a Noetherian local ring `R`, if a finite module `M` has `injectiveDimension M = (r : ℕ)`,
then `bassNumber r M ≠ 0`. -/
theorem bassNumber_ne_zero_of_injectiveDimension_eq_natCast (M : ModuleCat.{v} R)
    [Module.Finite R M] {r : ℕ} (hr : injectiveDimension M = r) : bassNumber r M ≠ 0 := by
  have hvan : ∀ i > r, bassNumber i M = 0 :=
    (injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero M r).mp hr.le
  rcases r with _ | r
  · intro hb0
    have htop : IsLocalRing.depth M = ⊤ := by
      rw [depth_eq_sSup_bassNumber_eq_zero]
      refine csSup_eq_top_of_top_mem fun i _ ↦ ?_
      rcases i with _ | i <;> [exact hb0; exact hvan (i + 1) (Nat.succ_pos i)]
    have hbot : injectiveDimension M = ⊥ := (injectiveDimension_eq_bot_iff M).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr ((IsLocalRing.depth_eq_top_iff M).mp htop))
    exact WithBot.bot_ne_coe (hbot.symm.trans hr)
  · intro hbr1
    have hle : injectiveDimension M ≤ (r : ℕ) := by
      rw [injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero]
      intro i hi
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt <;> [exact hbr1; exact hvan i hgt]
    rw [hr] at hle; exact (Nat.not_succ_le_self r) (by exact_mod_cast hle)

/-- Over a Noetherian local ring `R`, for finite `M`,
`injectiveDimension M = sSup {(i : WithBot ℕ∞) | bassNumber i M ≠ 0}`. -/
theorem injectiveDimension_eq_sSup_bassNumber_ne_zero (M : ModuleCat.{v} R) [Module.Finite R M] :
    injectiveDimension M = sSup {(i : WithBot ℕ∞) | (i : ℕ) (_ : bassNumber i M ≠ 0)} := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  rw [sSup_le_iff]
  cases d with
  | bot =>
    rw [le_bot_iff, injectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun hsub _ ⟨i, hi, _⟩ ↦ (hi (@bassNumber_of_subsingleton _ _ _ _ i M hsub)).elim,
      fun h ↦ ?_⟩
    have hall : ∀ i : ℕ, bassNumber i M = 0 := fun i ↦ by
      by_contra hne
      exact WithBot.bot_ne_coe (le_bot_iff.mp (h (i : WithBot ℕ∞) ⟨i, hne, rfl⟩)).symm
    have htop : IsLocalRing.depth M = ⊤ := by
      rw [depth_eq_sSup_bassNumber_eq_zero]; exact csSup_eq_top_of_top_mem fun i _ ↦ hall i
    exact (IsLocalRing.depth_eq_top_iff M).mp htop
  | coe e =>
    cases e with
    | top => change injectiveDimension M ≤ ⊤ ↔ _; simp
    | coe n =>
      change injectiveDimension M ≤ (n : ℕ) ↔ _
      rw [injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero]
      refine ⟨fun h _ ⟨i, hi_ne, h_eq⟩ ↦ ?_, fun h i hi ↦ ?_⟩
      · rw [← h_eq]
        have hle : i ≤ n := by by_contra hgt; exact hi_ne (h i (not_le.mp hgt))
        exact_mod_cast hle
      · by_contra hne
        exact (not_le_of_gt hi) (by exact_mod_cast h (i : WithBot ℕ∞) ⟨i, hne, rfl⟩)

/-- Over a Noetherian local ring `R`, if `M` is nontrivial and finite with
`injectiveDimension M ≠ ⊤`, there exists a unique `r : ℕ` with `injectiveDimension M = r`,
`bassNumber r M ≠ 0`, and `∀ i > r, bassNumber i M = 0`. -/
theorem existsUnique_injectiveDimension_eq_natCast (M : ModuleCat.{v} R) [Module.Finite R M]
    [Nontrivial M] (hfin : injectiveDimension M ≠ ⊤) :
    ∃! r : ℕ, injectiveDimension M = r ∧ bassNumber r M ≠ 0 ∧ ∀ i > r, bassNumber i M = 0 := by
  have hne_bot : injectiveDimension M ≠ ⊥ := by
    rw [Ne, injectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton,
      not_subsingleton_iff_nontrivial]; infer_instance
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
  obtain ⟨r, rfl⟩ := ENat.ne_top_iff_exists.mp (fun htop : e = ⊤ ↦ hfin (by rw [← he, htop]; rfl))
  have hr : injectiveDimension M = (r : ℕ) := he.symm
  exact ⟨r, ⟨hr, bassNumber_ne_zero_of_injectiveDimension_eq_natCast M hr,
    (injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero M r).mp hr.le⟩,
    fun s ⟨hs, _, _⟩ ↦ by exact_mod_cast hs.symm.trans hr⟩

/-- Over a Noetherian local ring `(R, 𝔪)`, quotienting a finite `R`-module `M` by an `M`-regular
`x ∈ 𝔪` preserves `injectiveDimension`. -/
theorem injectiveDimension_quotSMulTop (M : ModuleCat.{v} R) [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    injectiveDimension (ModuleCat.of R (QuotSMulTop x M)) = injectiveDimension M := by
  let Q := ModuleCat.of R (QuotSMulTop x M)
  refine eq_of_forall_ge_iff fun d ↦ ?_
  cases d with
  | bot =>
    simp only [le_bot_iff, injectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun hsubQ ↦ ?_, fun _ ↦
      Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)⟩
    by_contra hntrM; rw [not_subsingleton_iff_nontrivial] at hntrM
    have hsmul_eq : Ideal.span {x} • (⊤ : Submodule R M) = ⊤ := by
      rw [Submodule.ideal_span_singleton_smul]; exact Submodule.Quotient.subsingleton_iff.mp hsubQ
    have hle_jac : Ideal.span {x} ≤ (Module.annihilator R M).jacobson :=
      ((Ideal.span_singleton_le_iff_mem _).mpr hx).trans (IsLocalRing.maximalIdeal_le_jacobson _)
    exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator hle_jac hsmul_eq.symm
  | coe e =>
    cases e with
    | top => change injectiveDimension Q ≤ ⊤ ↔ injectiveDimension M ≤ ⊤; simp
    | coe n =>
      change injectiveDimension Q ≤ (n : ℕ) ↔ injectiveDimension M ≤ (n : ℕ)
      rw [injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero,
        injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero]
      refine ⟨fun h i hi ↦ ((Nat.add_eq_zero_iff.mp
        (bassNumber_quotSMulTop i M hx reg ▸ h i hi)).1), fun h i hi ↦ ?_⟩
      rw [bassNumber_quotSMulTop i M hx reg, h i hi, h (i + 1) (Nat.lt_succ_of_lt hi), add_zero]

/-- **Ischebeck's theorem.** Over a Noetherian local ring `(R, 𝔪)`, let `M` and `N` be finite
`R`-modules with `injectiveDimension M = (r : ℕ)` and `IsLocalRing.depth N = (t : ℕ)`. Then
`t ≤ r`, `Ext N M i` vanishes for `i > r - t`, and `Ext N M (r - t)` is nontrivial. -/
theorem ischebeck (M N : ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N]
    {r t : ℕ} (hr : injectiveDimension M = r) (ht : IsLocalRing.depth N = t) :
    t ≤ r ∧ (∀ i > r - t, Subsingleton (Ext N M i)) ∧ Nontrivial (Ext N M (r - t)) := by
  have hle_dim : HasInjectiveDimensionLE M r := (injectiveDimension_le_iff M r).mp hr.le
  have hbr : Nontrivial (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) M r) :=
    (bassNumber_ne_zero_iff r M).mp (bassNumber_ne_zero_of_injectiveDimension_eq_natCast M hr)
  induction t generalizing N with
  | zero =>
    refine ⟨Nat.zero_le r, fun i hi ↦ HasInjectiveDimensionLT.subsingleton M (r + 1) i
      (by omega) N, ?_⟩
    rw [Nat.sub_zero]
    have hmem : maximalIdeal R ∈ associatedPrimes R N :=
      (Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes
        (IsNoetherian.noetherian _)).mp (by simpa using ht)
    obtain ⟨_, φ, hφ_inj⟩ :=
      (isAssociatedPrime_iff_exists_injective_linearMap (maximalIdeal R) N).mp hmem
    let eK := Shrink.linearEquiv.{v, u} R (R ⧸ maximalIdeal R); let ψ := φ.comp eK.toLinearMap
    let S := ModuleCat.shortComplexOfCompEqZero ψ ψ.range.mkQ
      ψ.exact_map_mkQ_range.linearMap_comp_eq_zero
    have hSE : S.ShortExact := ModuleCat.shortComplex_shortExact S ψ.exact_map_mkQ_range
      (hφ_inj.comp eK.injective) (Submodule.mkQ_surjective _)
    have hX₁ : S.X₁ = ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R)) := rfl
    have hX₂ : S.X₂ = N := rfl
    have hX₃_sub := HasInjectiveDimensionLT.subsingleton M (r + 1) (r + 1) le_rfl S.X₃
    have hsurj : Function.Surjective
        (fun e : Ext S.X₂ M r ↦ (Ext.mk₀ S.f).comp e (zero_add r)) :=
      fun y ↦ Ext.contravariant_sequence_exact₁ hSE M y (add_comm 1 r) (hX₃_sub.elim _ _)
    have : Nontrivial (Ext S.X₁ M r) := hX₁ ▸ hbr
    exact hX₂ ▸ hsurj.nontrivial
  | succ t ih =>
    have h1_le : 1 ≤ (maximalIdeal R).depth N := by
      change 1 ≤ IsLocalRing.depth N; rw [ht]; exact_mod_cast Nat.succ_pos t
    obtain ⟨x, hx, reg⟩ := ((maximalIdeal R).one_le_depth_iff_exists_isSMulRegular N).mp h1_le
    let N' := ModuleCat.of R (QuotSMulTop x N)
    have hshift : IsLocalRing.depth N' + 1 = (t : ℕ∞) + 1 := by
      rw [← Nat.cast_succ, ← ht]; exact (maximalIdeal R).depth_quotSMulTop_succ_eq_depth N hx reg
    have ht' : IsLocalRing.depth N' = t := le_antisymm
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hshift.le)
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hshift.ge)
    obtain ⟨ht_le, hvan', hntr'⟩ := ih N' ht'
    have hvan_aux : ∀ i : ℕ, r < (t + 1) + i → Subsingleton (Ext N M i) := fun i hi ↦
      subsingleton_ext_of_smulShortComplex_right N M hx reg i (hvan' (i + 1) (by omega))
    let S : ShortComplex (ModuleCat.{v} R) :=
      ShortComplex.mk (x • 𝟙 N) (ModuleCat.ofHom (x • (⊤ : Submodule R N)).mkQ)
        (N.smulShortComplex x).zero
    have hS_eq : N.smulShortComplex x = S := rfl
    have hSE : S.ShortExact := hS_eq ▸ reg.smulShortComplex_shortExact
    have _ : Epi S.g := hS_eq ▸ inferInstance
    have ht1_le : t + 1 ≤ r := by
      by_contra hnot; obtain rfl : r = t := by omega
      have : Subsingleton (Ext S.X₂ M 0) := hvan_aux 0 (by omega)
      have hinj0 : Function.Injective ((Ext.mk₀ S.g).precomp M (zero_add 0)) :=
        Ext.precomp_mk₀_injective_of_epi M S.g
      have : Subsingleton (Ext N' M 0) := hinj0.subsingleton
      rw [Nat.sub_self] at hntr'; exact false_of_nontrivial_of_subsingleton (Ext N' M 0)
    refine ⟨ht1_le, fun i hi ↦ hvan_aux i (by omega), ?_⟩
    set k := r - (t + 1); have hk1 : k + 1 = r - t := by omega
    have hNk1 : Subsingleton (Ext S.X₂ M (k + 1)) := hvan_aux (k + 1) (by omega)
    have hsurj_δ : Function.Surjective (fun e : Ext N M k ↦ hSE.extClass.comp e (add_comm 1 k)) :=
      fun y ↦ Ext.contravariant_sequence_exact₃ hSE M y (hNk1.elim _ _) (add_comm 1 k)
    have : Nontrivial (Ext S.X₃ M (k + 1)) := hk1.symm ▸ hntr'
    exact hsurj_δ.nontrivial

/-- Over a Noetherian local ring `R`, for finite `M` and `N` with `injectiveDimension M = (r : ℕ)`
and `IsLocalRing.depth N = (t : ℕ)`, `t ≤ r`. -/
theorem depth_le_of_injectiveDimension_eq_natCast (M N : ModuleCat.{v} R) [Module.Finite R M]
    [Module.Finite R N] {r t : ℕ}
    (hr : injectiveDimension M = r) (ht : IsLocalRing.depth N = t) : t ≤ r :=
  (ischebeck M N hr ht).1

/-- Over a Noetherian local ring `R`, for finite `M` and `N` with `injectiveDimension M = (r : ℕ)`
and `IsLocalRing.depth N = (t : ℕ)`, `Ext N M i` vanishes for `i > r - t`. -/
theorem subsingleton_ext_of_gt_sub_of_injectiveDimension_eq (M N : ModuleCat.{v} R)
    [Module.Finite R M] [Module.Finite R N] {r t : ℕ}
    (hr : injectiveDimension M = r) (ht : IsLocalRing.depth N = t) {i : ℕ} (hi : i > r - t) :
    Subsingleton (Ext N M i) := (ischebeck M N hr ht).2.1 i hi

/-- Over a Noetherian local ring `R`, for finite `M` and `N` with `injectiveDimension M = (r : ℕ)`
and `IsLocalRing.depth N = (t : ℕ)`, `Ext N M (r - t)` is nontrivial. -/
theorem nontrivial_ext_sub_of_injectiveDimension_eq (M N : ModuleCat.{v} R)
    [Module.Finite R M] [Module.Finite R N] {r t : ℕ}
    (hr : injectiveDimension M = r) (ht : IsLocalRing.depth N = t) :
    Nontrivial (Ext N M (r - t)) := (ischebeck M N hr ht).2.2

/-- **Bass's injective-dimension formula.** Over a Noetherian local ring `R`, every nontrivial
finite `R`-module `M` with `injectiveDimension M ≠ ⊤` satisfies
`injectiveDimension M = IsLocalRing.depth (ModuleCat.of R R)`. -/
theorem injectiveDimension_eq_depth_self (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M]
    (hfin : injectiveDimension M ≠ ⊤) :
    injectiveDimension M = (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) := by
  obtain ⟨r, ⟨hr, _, _⟩, _⟩ := existsUnique_injectiveDimension_eq_natCast M hfin
  let N := ModuleCat.of R (Shrink.{v} R)
  have : Module.Finite R N :=
    show Module.Finite R (Shrink.{v} R) from Module.Finite.equiv (Shrink.linearEquiv R R).symm
  have hN_ntr : Nontrivial (Shrink.{v} R) := (equivShrink R).symm.nontrivial
  have : Module.Projective R (Shrink.{v} R) :=
    Module.Projective.of_equiv (Shrink.linearEquiv R R).symm
  have : Projective N := ModuleCat.projective_of_categoryTheory_projective N
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp
    (mt (IsLocalRing.depth_eq_top_iff N).mp (not_subsingleton_iff_nontrivial.mpr hN_ntr))
  obtain ⟨ht_le, _, hntr⟩ := ischebeck M N hr ht.symm
  have hrt_zero : r - t = 0 := by
    by_contra hne; obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne; rw [hj] at hntr
    have : Subsingleton (Ext N M (j + 1)) :=
      subsingleton_of_forall_eq 0 fun e ↦ e.eq_zero_of_projective
    exact false_of_nontrivial_of_subsingleton (Ext N M (j + 1))
  obtain rfl : r = t := by omega
  have hd : depth N = depth (ModuleCat.of R R) := (maximalIdeal R).depth_shrink
  rw [hr, ← hd, ← ht]; rfl
end IschebeckAndBass
/-! ### Concrete nontrivial witnesses over `ℚ` -/
/-- Over `ℚ`, the zeroth local Bass number of `ℚ` equals `1`. -/
theorem bassNumber_zero_rat : bassNumber 0 (ModuleCat.of ℚ ℚ) = 1 := by
  rw [bassNumber_zero_eq_finrank_socle]
  let e : TauCeti.socle ℚ ℚ ≃ₗ[ℚ] ResidueField ℚ :=
    ((LinearEquiv.ofEq _ _ TauCeti.socle_eq_top).trans (Submodule.topEquiv (R := ℚ) (M := ℚ))).trans
      (Submodule.quotEquivOfEqBot (maximalIdeal ℚ) maximalIdeal_eq_bot).symm
  rw [(linearEquivExtendScalarsResidueField e).finrank_eq]
  exact Module.finrank_self (ResidueField ℚ)

/-- Over `ℚ`, every higher local Bass number `bassNumber (i + 1) ℚ` vanishes. -/
theorem bassNumber_succ_rat (i : ℕ) : bassNumber (i + 1) (ModuleCat.of ℚ ℚ) = 0 := by
  rw [bassNumber_eq_zero_iff]; exact subsingleton_of_forall_eq 0 fun e ↦ e.eq_zero_of_projective

/-- Over `ℚ`, the module type of `ℚ` equals `1`. -/
theorem moduleType_rat : moduleType (ModuleCat.of ℚ ℚ) = 1 := by
  have hd : IsLocalRing.depth (ModuleCat.of ℚ ℚ) = (0 : ℕ) := by
    rw [IsLocalRing.depth, maximalIdeal_eq_bot]; exact Ideal.depth_bot_of_nontrivial _
  rw [moduleType_eq_bassNumber_of_depth_eq hd, bassNumber_zero_rat]

/-- Over `ℚ`, the module type of `Fin 2 → ℚ` equals `2`. -/
theorem moduleType_fin_two_rat : moduleType (ModuleCat.of ℚ (Fin 2 → ℚ)) = 2 := by
  have hd : IsLocalRing.depth (ModuleCat.of ℚ (Fin 2 → ℚ)) = (0 : ℕ) := by
    rw [IsLocalRing.depth, maximalIdeal_eq_bot]; exact Ideal.depth_bot_of_nontrivial _
  rw [moduleType_eq_bassNumber_of_depth_eq hd, bassNumber_zero_eq_finrank_socle]
  let eQ : ℚ ≃ₗ[ℚ] ResidueField ℚ :=
    (Submodule.quotEquivOfEqBot (maximalIdeal ℚ) maximalIdeal_eq_bot).symm
  let e : TauCeti.socle ℚ (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ResidueField ℚ) :=
    ((LinearEquiv.ofEq _ _ TauCeti.socle_eq_top).trans
      (Submodule.topEquiv (R := ℚ) (M := Fin 2 → ℚ))).trans (LinearEquiv.piCongrRight fun _ ↦ eQ)
  rw [(linearEquivExtendScalarsResidueField e).finrank_eq, Module.finrank_fin_fun]
end IsLocalRing
namespace ModuleCat
/-- Over `ℚ`, the injective dimension of `ℚ` equals `0`. -/
theorem injectiveDimension_rat : injectiveDimension (ModuleCat.of ℚ ℚ) = 0 := by
  have hfin : injectiveDimension (ModuleCat.of ℚ ℚ) ≠ ⊤ := by
    rw [injectiveDimension_ne_top_iff]; refine ⟨0, ?_⟩
    rw [IsLocalRing.hasInjectiveDimensionLE_iff_forall_bassNumber_eq_zero]
    intro i hi; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact IsLocalRing.bassNumber_succ_rat j
  rw [IsLocalRing.injectiveDimension_eq_depth_self (ModuleCat.of ℚ ℚ) hfin]
  have hd : IsLocalRing.depth (ModuleCat.of ℚ ℚ) = 0 := by
    rw [IsLocalRing.depth, IsLocalRing.maximalIdeal_eq_bot]; exact Ideal.depth_bot_of_nontrivial _
  rw [hd]; rfl
end ModuleCat
