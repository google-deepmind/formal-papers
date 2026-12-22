module

public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import PaperLib.RingTheory.SimpleModule.Socle
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Indecomposable
public import TauCeti.LinearAlgebra.Dual.Opposite.Basic
public import TauCeti.LinearAlgebra.Dual.Opposite.Injective
public import TauCeti.RingTheory.Idempotents.Primitive.Top

import TauCeti.RingTheory.Idempotents.Simple.Basic

/-!
# Nakayama's Socle Bijection, Cogenerator Theorem, and Eilenberg--Nakayama Symmetry

Over a left Artinian, left self-injective ring `R`, decomposing `1 = e₁ + ⋯ + eₙ` into primitive
orthogonal idempotents equips each indecomposable projective-injective left ideal `Ideal.span {eᵢ}`
with a simple essential socle `TauCeti.socle R (Ideal.span {eᵢ})`. Comparing simple tops and simple
socles via pigeonhole yields Nakayama's bijection between isomorphism classes of indecomposable
projective left `R`-modules and simple left `R`-modules. Consequently every simple left `R`-module
embeds into `R`, making `R` an injective cogenerator, forcing double-annihilator closure on all
left and right ideals, and establishing the Ikeda--Nakayama and Eilenberg--Nakayama five-way
characterization of quasi-Frobenius rings and the ideal-lattice order anti-isomorphism.

## Main declarations

* `TauCeti.IsIndecomposableModule.isSimpleModule_socle`, `TauCeti.nonempty_linearEquiv_iff_socle`.
* `Ring.IndecomposableProjectiveIsoClass`, `Ring.SimpleModuleIsoClass`, `Ring.nakayamaSocleEquiv`,
  `Ring.isSimpleModule_iff_exists_isPrimitiveIdempotent_socle`.
* `Ring.exists_injective_linearMap_of_isSimpleModule`, `Ring.exists_linearMap_apply_ne_zero`,
  `Ring.opDualEval_injective`, `Ring.exists_injective_linearMap_fin_pi`.
* `Ring.IsQuasiFrobenius.of_isArtinianRing_of_isLeftSelfInjective`, `Ring.isQuasiFrobenius_tfae`.
* `Ring.qfAnnihilatorOrderIso`, `Ring.minimalLeftIdealEquivMaximalRightIdeal`,
  `Ring.minimalRightIdealEquivMaximalLeftIdeal`.
-/

public section
open scoped Pointwise
universe u v v₁ v₂

/-! ### Uniformity and simple socles of indecomposable injective modules -/

namespace TauCeti
section IndecomposableInjective
variable {R : Type u} {Q : Type v} [Ring R] [AddCommGroup Q] [Module R Q]

section InjectiveOnly
variable [Module.Injective R Q]

/-- **Uniformity**: any two nonzero submodules of an indecomposable injective module intersect. -/
theorem IsIndecomposableModule.inf_ne_bot (hQ : IsIndecomposableModule R Q)
    {N₁ N₂ : Submodule R Q} (h₁ : N₁ ≠ ⊥) (h₂ : N₂ ≠ ⊥) : N₁ ⊓ N₂ ≠ ⊥ :=
  fun h12 ↦ h₂ (isEssential_iff.mp (hQ.isEssential_of_ne_bot h₁) N₂ h12)

/-- Any two simple submodules of an indecomposable injective module coincide. -/
theorem IsIndecomposableModule.eq_of_isSimpleModule (hQ : IsIndecomposableModule R Q)
    {S₁ S₂ : Submodule R Q} [IsSimpleModule R S₁] [IsSimpleModule R S₂] : S₁ = S₂ := by
  have ha₁ : IsAtom S₁ := isSimpleModule_iff_isAtom.mp ‹_›
  have ha₂ : IsAtom S₂ := isSimpleModule_iff_isAtom.mp ‹_›
  have hne : S₁ ⊓ S₂ ≠ ⊥ := hQ.inf_ne_bot ha₁.1 ha₂.1
  exact ((ha₁.le_iff.mp inf_le_left).resolve_left hne).symm.trans
    ((ha₂.le_iff.mp inf_le_right).resolve_left hne)

section ArtinianInjective
variable [IsArtinian R Q]

/-- **The socle of an Artinian indecomposable injective module is simple.** -/
theorem IsIndecomposableModule.isSimpleModule_socle (hQ : IsIndecomposableModule R Q) :
    IsSimpleModule R (socle R Q) := by
  have := hQ.nontrivial
  obtain ⟨S, hS_atom, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule R Q)).resolve_left top_ne_bot
  have hS : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS_atom
  exact le_antisymm (socle_le fun T hT ↦ le_of_eq
    (@IsIndecomposableModule.eq_of_isSimpleModule R Q _ _ _ _ hQ T S hT hS)) (le_socle hS) ▸ hS

/-- The socle of an Artinian indecomposable injective module `Q` is essential in `Q`. -/
theorem IsIndecomposableModule.isEssential_socle (hQ : IsIndecomposableModule R Q) :
    IsEssential (socle R Q) :=
  have := hQ.isSimpleModule_socle
  hQ.isEssential_of_ne_bot ((socle R Q).nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R _))

/-- For an Artinian indecomposable injective `Q`, `(socle R Q).subtype` is an injective envelope. -/
theorem IsIndecomposableModule.isInjectiveEnvelope_socle_subtype (hQ : IsIndecomposableModule R Q) :
    IsInjectiveEnvelope (socle R Q).subtype :=
  isInjectiveEnvelope_subtype_iff.mpr hQ.isEssential_socle

/-- In an Artinian indecomposable injective module `Q`, `IsSimpleModule R S ↔ S = socle R Q`. -/
theorem IsIndecomposableModule.isSimpleModule_iff_eq_socle (hQ : IsIndecomposableModule R Q)
    {S : Submodule R Q} : IsSimpleModule R S ↔ S = socle R Q :=
  ⟨fun hS ↦ @IsIndecomposableModule.eq_of_isSimpleModule R Q _ _ _ _ hQ S (socle R Q)
    hS hQ.isSimpleModule_socle, fun h ↦ h ▸ hQ.isSimpleModule_socle⟩
end ArtinianInjective
end InjectiveOnly

/-- **Socle classification of Artinian injective modules** in a shared universe `v`. -/
theorem nonempty_linearEquiv_iff_socle {Q₁ Q₂ : Type v} [AddCommGroup Q₁] [Module R Q₁]
    [AddCommGroup Q₂] [Module R Q₂] [Module.Injective R Q₁] [Module.Injective R Q₂]
    [IsArtinian R Q₁] [IsArtinian R Q₂] :
    Nonempty (Q₁ ≃ₗ[R] Q₂) ↔ Nonempty (socle R Q₁ ≃ₗ[R] socle R Q₂) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨socleEquiv e⟩, fun ⟨α⟩ ↦ ?_⟩
  have hs₁ : IsEssential (LinearMap.range (socle R Q₁).subtype) := by
    rw [Submodule.range_subtype]; exact TauCeti.isEssential_socle R Q₁
  let g : socle R Q₁ →ₗ[R] Q₂ := (socle R Q₂).subtype ∘ₗ α.toLinearMap
  obtain ⟨h, hh⟩ := Module.Injective.out (socle R Q₁).subtype (socle R Q₁).injective_subtype g
  have h_inj : Function.Injective h := hs₁.injective_of_injective_comp
    ((LinearMap.ext hh : h ∘ₗ (socle R Q₁).subtype = g) ▸
      (socle R Q₂).injective_subtype.comp α.injective)
  obtain ⟨σ, hσ⟩ := Module.Injective.out h h_inj LinearMap.id
  have hrange : IsEssential (LinearMap.range h) := (TauCeti.isEssential_socle R Q₂).mono fun y hy ↦
    ⟨(socle R Q₁).subtype (α.symm ⟨y, hy⟩), by simpa [g] using hh (α.symm ⟨y, hy⟩)⟩
  have hσ_inj : Function.Injective σ := hrange.injective_of_injective_comp
    (by rw [show σ ∘ₗ h = LinearMap.id from LinearMap.ext hσ]; exact Function.injective_id)
  exact ⟨LinearEquiv.ofBijective h ⟨h_inj, fun y ↦ ⟨σ y, hσ_inj (by simpa using hσ (σ y))⟩⟩⟩

/-- Cross-universe socle classification of Artinian injective modules under `[Small]` bounds. -/
theorem nonempty_linearEquiv_iff_socle_of_small {Q₁ : Type v₁} {Q₂ : Type v₂}
    [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂] [Module R Q₂] [Small.{v₁} R] [Small.{v₂} R]
    [Module.Injective R Q₁] [Module.Injective R Q₂] [IsArtinian R Q₁] [IsArtinian R Q₂] :
    Nonempty (Q₁ ≃ₗ[R] Q₂) ↔ Nonempty (socle R Q₁ ≃ₗ[R] socle R Q₂) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨socleEquiv e⟩, fun ⟨α⟩ ↦ ?_⟩
  have he₁ := isInjectiveEnvelope_subtype_iff.mpr (TauCeti.isEssential_socle R Q₁)
  obtain ⟨e, -⟩ := he₁.exists_linearEquiv
    ((isInjectiveEnvelope_subtype_iff.mpr (TauCeti.isEssential_socle R Q₂)).comp α.injective
      (by rw [LinearMap.range_eq_top.mpr α.surjective]; exact isEssential_top))
  exact ⟨e⟩
end IndecomposableInjective
end TauCeti

/-! ### Nakayama's socle bijection and cogenerator theorem -/

section IdempotentIdeals
variable {R : Type u} [Ring R]

/-- Over a left self-injective ring `R`, `Ideal.span {e}` is injective for any idempotent `e`. -/
theorem IsIdempotentElem.moduleInjective_span_singleton [Ring.IsLeftSelfInjective R]
    {e : R} (he : IsIdempotentElem e) : Module.Injective R (Ideal.span {e} : Ideal R) :=
  (Ring.IsLeftSelfInjective.baer_self.of_isIdempotentElem he
    fun _ ↦ TauCeti.mem_span_singleton_iff_mul_eq_self he).injective

private theorem nonempty_linearEquiv_span_singleton_iff_top [IsArtinianRing R] {e₁ e₂ : R}
    (h₁ : TauCeti.IsPrimitiveIdempotent e₁) (h₂ : TauCeti.IsPrimitiveIdempotent e₂) :
    Nonempty ((Ideal.span {e₁} : Ideal R) ≃ₗ[R] (Ideal.span {e₂} : Ideal R)) ↔
      Nonempty (((Ideal.span {e₁} : Ideal R) ⧸
          Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₁} : Ideal R))) ≃ₗ[R]
        ((Ideal.span {e₂} : Ideal R) ⧸
          Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₂} : Ideal R)))) := by
  let top (e : R) := (Ideal.span {e} : Ideal R) ⧸
    Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e} : Ideal R))
  have := h₁.isIdempotentElem.projective_span_singleton
  have := h₂.isIdempotentElem.projective_span_singleton
  have : IsSimpleModule R (top e₁) := h₁.isSimpleModule_quotient_jacobson_smul_top
  have : IsSimpleModule R (top e₂) := h₂.isSimpleModule_quotient_jacobson_smul_top
  have : Nontrivial (top e₂) := IsSimpleModule.nontrivial R _
  refine ⟨fun ⟨φ⟩ ↦ ⟨h₁.isIndecomposableModule.quotientJacobsonEquivOfSurjective _
    ((Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₂} : Ideal R))).mkQ ∘ₗ φ.toLinearMap)
    ((Submodule.mkQ_surjective _).comp φ.surjective)⟩, fun ⟨ψ⟩ ↦ ?_⟩
  obtain ⟨φ, -⟩ := (h₁.isIndecomposableModule.isProjectiveCover_of_surjective _
    (ψ.toLinearMap ∘ₗ (Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₁} : Ideal R))).mkQ)
    (ψ.surjective.comp (Submodule.mkQ_surjective _))).exists_linearEquiv
    (h₂.isProjectiveCover_of_surjective (Submodule.mkQ_surjective _))
  exact ⟨φ⟩

/-- **Classification of indecomposable projective modules** over any semiprimary ring `R`. -/
theorem CompleteOrthogonalIdempotents.exists_linearEquiv_span_singleton_of_isIndecomposableModule
    [IsSemiprimaryRing R] {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hP : TauCeti.IsIndecomposableModule R P) :
    ∃ i : ι, Nonempty (P ≃ₗ[R] (Ideal.span {e i} : Ideal R)) := by
  let S := P ⧸ Ring.jacobson R • (⊤ : Submodule R P)
  have : IsSimpleModule R S :=
    TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hP
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨i, f, hf⟩ := he.exists_surjective_of_isSimpleModule S
  have := (he.idem i).projective_span_singleton
  obtain ⟨φ, -⟩ := (TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent (P := P)
    IsSemiprimaryRing.isNilpotent).exists_linearEquiv
    ((hprim i).isIndecomposableModule.isProjectiveCover_of_surjective S f hf)
  exact ⟨i, ⟨φ⟩⟩

section ArtinianLeftSelfInjectiveIdeals
variable [IsArtinianRing R] [Ring.IsLeftSelfInjective R]

/-- Over left Artinian left self-injective `R`, `socle R (Ideal.span {e})` is simple. -/
theorem TauCeti.IsPrimitiveIdempotent.isSimpleModule_socle_span_singleton {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    IsSimpleModule R (TauCeti.socle R (Ideal.span {e} : Ideal R)) :=
  have := he.isIdempotentElem.moduleInjective_span_singleton
  he.isIndecomposableModule.isSimpleModule_socle

/-- Over left Artinian left self-injective `R`, `socle R (Ideal.span {e})` is essential. -/
theorem TauCeti.IsPrimitiveIdempotent.isEssential_socle_span_singleton {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsEssential (TauCeti.socle R (Ideal.span {e} : Ideal R)) :=
  have := he.isIdempotentElem.moduleInjective_span_singleton
  he.isIndecomposableModule.isEssential_socle

/-- Over left Artinian left self-injective `R`, `(socle R (R e)).subtype` is an injective hull. -/
theorem TauCeti.IsPrimitiveIdempotent.isInjectiveEnvelope_socle_span_singleton {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsInjectiveEnvelope (TauCeti.socle R (Ideal.span {e} : Ideal R)).subtype :=
  have := he.isIdempotentElem.moduleInjective_span_singleton
  he.isIndecomposableModule.isInjectiveEnvelope_socle_subtype

/-- Over left Artinian left self-injective `R`, `R e₁ ≃ₗ R e₂` iff their socles are isomorphic. -/
theorem IsIdempotentElem.nonempty_linearEquiv_span_singleton_iff_socle {e₁ e₂ : R}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) :
    Nonempty ((Ideal.span {e₁} : Ideal R) ≃ₗ[R] (Ideal.span {e₂} : Ideal R)) ↔
      Nonempty (TauCeti.socle R (Ideal.span {e₁} : Ideal R) ≃ₗ[R]
        TauCeti.socle R (Ideal.span {e₂} : Ideal R)) :=
  have := he₁.moduleInjective_span_singleton; have := he₂.moduleInjective_span_singleton
  TauCeti.nonempty_linearEquiv_iff_socle

/-- Over left Artinian left self-injective `R`, `R eᵢ ≃ₗ R eⱼ` iff their socles are isomorphic. -/
theorem CompleteOrthogonalIdempotents.nonempty_linearEquiv_span_singleton_iff_socle
    {ι : Type*} [Fintype ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e) (i j : ι) :
    Nonempty ((Ideal.span {e i} : Ideal R) ≃ₗ[R] (Ideal.span {e j} : Ideal R)) ↔
      Nonempty (TauCeti.socle R (Ideal.span {e i} : Ideal R) ≃ₗ[R]
        TauCeti.socle R (Ideal.span {e j} : Ideal R)) :=
  (he.idem i).nonempty_linearEquiv_span_singleton_iff_socle (he.idem j)

/-- Over left Artinian left self-injective `R`, every simple `S` is `≃ₗ` to some `socle (R eᵢ)`. -/
theorem CompleteOrthogonalIdempotents.exists_linearEquiv_socle_span_singleton_of_isSimpleModule
    {ι : Type*} [Fintype ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ i : ι, Nonempty (S ≃ₗ[R] TauCeti.socle R (Ideal.span {e i} : Ideal R)) := by
  classical
  let I (i : ι) : Ideal R := Ideal.span {e i}
  have : ∀ i, IsSimpleModule R (TauCeti.socle R (I i)) :=
    fun i ↦ (hprim i).isSimpleModule_socle_span_singleton
  have : ∀ i, Module.Projective R (I i) := fun i ↦ (he.idem i).projective_span_singleton
  let s : Setoid ι :=
    { r := fun i j ↦ Nonempty (I i ≃ₗ[R] I j)
      iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl R _⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩ }
  have hex : ∀ i : ι, ∃ k : ι, Nonempty
      (TauCeti.socle R (I i) ≃ₗ[R] (I k ⧸ Ring.jacobson R • (⊤ : Submodule R (I k)))) := fun i ↦ by
    obtain ⟨k, f, hf⟩ := he.exists_surjective_of_isSimpleModule (TauCeti.socle R (I i))
    have : Nontrivial (TauCeti.socle R (I i)) := IsSimpleModule.nontrivial R _
    exact ⟨k, ⟨((hprim k).isIndecomposableModule.quotientJacobsonEquivOfSurjective _ f hf).symm⟩⟩
  choose idx hidx using hex
  let φ : Quotient s → Quotient s := Quotient.map' idx fun i j hij ↦ by
    obtain ⟨α⟩ := (he.nonempty_linearEquiv_span_singleton_iff_socle i j).mp hij
    obtain ⟨β₁⟩ := hidx i; obtain ⟨β₂⟩ := hidx j
    exact (nonempty_linearEquiv_span_singleton_iff_top (hprim (idx i)) (hprim (idx j))).mpr
      ⟨β₁.symm.trans (α.trans β₂)⟩
  have hφ_inj : Function.Injective φ := Quotient.ind₂ fun i j hij ↦ Quotient.sound <| by
    obtain ⟨γ⟩ := (nonempty_linearEquiv_span_singleton_iff_top
      (hprim (idx i)) (hprim (idx j))).mp (Quotient.exact hij)
    obtain ⟨β₁⟩ := hidx i; obtain ⟨β₂⟩ := hidx j
    exact (he.nonempty_linearEquiv_span_singleton_iff_socle i j).mpr ⟨β₁.trans (γ.trans β₂.symm)⟩
  have : Finite (Quotient s) := Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
  obtain ⟨k, f, hf⟩ := he.exists_surjective_of_isSimpleModule S
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  let ψS := ((hprim k).isIndecomposableModule.quotientJacobsonEquivOfSurjective S f hf).symm
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.mp hφ_inj) (Quotient.mk'' k)
  obtain ⟨i, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨γ⟩ := (nonempty_linearEquiv_span_singleton_iff_top
    (hprim (idx i)) (hprim k)).mp (Quotient.exact hq)
  obtain ⟨β⟩ := hidx i; exact ⟨i, ⟨ψS.trans (γ.symm.trans β.symm)⟩⟩
end ArtinianLeftSelfInjectiveIdeals
end IdempotentIdeals

namespace Ring
section IsoClassDefs
variable (R : Type u) [Ring R]

/-- Isomorphism classes of indecomposable projective left `R`-modules in `Type u`. -/
@[expose] def IndecomposableProjectiveIsoClass : Type (u + 1) :=
  Quotient ((CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} R)).comap (Subtype.val :
    {P : ModuleCat.{u} R // Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P} →
      ModuleCat.{u} R))

theorem IndecomposableProjectiveIsoClass_def : IndecomposableProjectiveIsoClass R =
    Quotient ((CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} R)).comap (Subtype.val :
      {P : ModuleCat.{u} R // Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P} →
        ModuleCat.{u} R)) := by rfl

/-- The isomorphism class `[P]` of an indecomposable projective left `R`-module `P : Type u`. -/
def IndecomposableProjectiveIsoClass.mk (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : TauCeti.IsIndecomposableModule R P) :
    IndecomposableProjectiveIsoClass R := Quotient.mk'' ⟨ModuleCat.of R P, inferInstance, hP⟩

theorem IndecomposableProjectiveIsoClass.mk_def (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : TauCeti.IsIndecomposableModule R P) :
    IndecomposableProjectiveIsoClass.mk R P hP =
      Quotient.mk'' ⟨ModuleCat.of R P, inferInstance, hP⟩ := by rfl

/-- Isomorphism classes of simple left `R`-modules in `Type u`. -/
@[expose] def SimpleModuleIsoClass : Type (u + 1) :=
  Quotient ((CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} R)).comap
    (Subtype.val : {S : ModuleCat.{u} R // IsSimpleModule R S} → ModuleCat.{u} R))

theorem SimpleModuleIsoClass_def : SimpleModuleIsoClass R =
    Quotient ((CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} R)).comap
      (Subtype.val : {S : ModuleCat.{u} R // IsSimpleModule R S} → ModuleCat.{u} R)) := by rfl

/-- The isomorphism class `[S]` of a simple left `R`-module `S : Type u`. -/
def SimpleModuleIsoClass.mk (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    SimpleModuleIsoClass R := Quotient.mk'' ⟨ModuleCat.of R S, inferInstance⟩

theorem SimpleModuleIsoClass.mk_def (S : Type u) [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] :
    SimpleModuleIsoClass.mk R S = Quotient.mk'' ⟨ModuleCat.of R S, inferInstance⟩ := by rfl
end IsoClassDefs

section NakayamaBijection
variable {R : Type u} [Ring R]

@[simp, grind =] theorem IndecomposableProjectiveIsoClass.mk_eq_mk_iff {P₁ P₂ : Type u}
    [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁] [AddCommGroup P₂] [Module R P₂]
    [Module.Projective R P₂] (hP₁ : TauCeti.IsIndecomposableModule R P₁)
    (hP₂ : TauCeti.IsIndecomposableModule R P₂) :
    IndecomposableProjectiveIsoClass.mk R P₁ hP₁ = IndecomposableProjectiveIsoClass.mk R P₂ hP₂ ↔
      Nonempty (P₁ ≃ₗ[R] P₂) := by
  change Quotient.mk'' _ = Quotient.mk'' _ ↔ _; rw [Quotient.eq'']
  exact ⟨fun ⟨i⟩ ↦ ⟨i.toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩⟩

@[simp, grind =] theorem SimpleModuleIsoClass.mk_eq_mk_iff (S₁ S₂ : Type u) [AddCommGroup S₁]
    [Module R S₁] [IsSimpleModule R S₁] [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₂] :
    SimpleModuleIsoClass.mk R S₁ = SimpleModuleIsoClass.mk R S₂ ↔ Nonempty (S₁ ≃ₗ[R] S₂) := by
  change Quotient.mk'' _ = Quotient.mk'' _ ↔ _; rw [Quotient.eq'']
  exact ⟨fun ⟨i⟩ ↦ ⟨i.toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩⟩

section ArtinianOnly
variable [IsArtinianRing R]

/-- Over left Artinian `R`, every indecomposable projective `P` is `≃ₗ` to `R e` (`e` primitive). -/
theorem exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hP : TauCeti.IsIndecomposableModule R P) :
    ∃ e : R, TauCeti.IsPrimitiveIdempotent e ∧ Nonempty (P ≃ₗ[R] (Ideal.span {e} : Ideal R)) := by
  obtain ⟨_, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
  obtain ⟨i, hφ⟩ := he.exists_linearEquiv_span_singleton_of_isIndecomposableModule hprim hP
  exact ⟨e i, hprim i, hφ⟩

/-- Over left Artinian `R`, `P` is indecomposable projective iff `P ≃ₗ Ideal.span {e}`. -/
theorem projective_and_isIndecomposableModule_iff_exists_isPrimitiveIdempotent
    (P : Type v) [AddCommGroup P] [Module R P] :
    Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ↔
      ∃ e : R, TauCeti.IsPrimitiveIdempotent e ∧ Nonempty (P ≃ₗ[R] (Ideal.span {e} : Ideal R)) := by
  refine ⟨fun ⟨hp, hP⟩ ↦
    @exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule
      R _ _ P _ _ hp hP, fun ⟨e, he, ⟨φ⟩⟩ ↦ ?_⟩
  have := he.isIdempotentElem.projective_span_singleton
  exact ⟨Module.Projective.of_equiv φ.symm, he.isIndecomposableModule.of_linearEquiv φ.symm⟩

/-- Over a left Artinian ring `R`, `IndecomposableProjectiveIsoClass R` is finite. -/
instance instFiniteIndecomposableProjectiveIsoClass :
    Finite (IndecomposableProjectiveIsoClass R) := by
  obtain ⟨n, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
  have : ∀ i, Module.Projective R (Ideal.span {e i} : Ideal R) :=
    fun i ↦ (he.idem i).projective_span_singleton
  refine Finite.of_surjective (fun i : Fin n ↦ IndecomposableProjectiveIsoClass.mk R
    (Ideal.span {e i} : Ideal R) (hprim i).isIndecomposableModule) (Quotient.ind fun P ↦ ?_)
  obtain ⟨i, ⟨φ⟩⟩ :=
    @CompleteOrthogonalIdempotents.exists_linearEquiv_span_singleton_of_isIndecomposableModule
      R _ _ _ _ e he hprim P.val _ _ P.property.1 P.property.2
  exact ⟨i, Quotient.sound ⟨φ.symm.toModuleIso⟩⟩

/-- Over a left Artinian ring `R`, `SimpleModuleIsoClass R` is finite. -/
instance instFiniteSimpleModuleIsoClass : Finite (SimpleModuleIsoClass R) := by
  obtain ⟨n, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
  let top (i : Fin n) := (Ideal.span {e i} : Ideal R) ⧸
    Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e i} : Ideal R))
  have : ∀ i, IsSimpleModule R (top i) :=
    fun i ↦ (hprim i).isSimpleModule_quotient_jacobson_smul_top
  refine Finite.of_surjective (fun i ↦ SimpleModuleIsoClass.mk R (top i)) (Quotient.ind fun S ↦ ?_)
  have : IsSimpleModule R S.val := S.property; have : Nontrivial S.val :=
      IsSimpleModule.nontrivial R S.val
  obtain ⟨i, f, hf⟩ := he.exists_surjective_of_isSimpleModule S.val
  have := (he.idem i).projective_span_singleton
  exact ⟨i, Quotient.sound
    ⟨((hprim i).isIndecomposableModule.quotientJacobsonEquivOfSurjective S.val f hf).toModuleIso⟩⟩

section LeftSelfInjectiveBijection
variable [IsLeftSelfInjective R]

/-- Over left Artinian left self-injective `R`, every simple `S` is `≃ₗ socle (Ideal.span {e})`. -/
theorem exists_isPrimitiveIdempotent_linearEquiv_socle_of_isSimpleModule
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ e : R, TauCeti.IsPrimitiveIdempotent e ∧
      Nonempty (S ≃ₗ[R] TauCeti.socle R (Ideal.span {e} : Ideal R)) := by
  obtain ⟨_, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
  obtain ⟨i, hφ⟩ := he.exists_linearEquiv_socle_span_singleton_of_isSimpleModule hprim S
  exact ⟨e i, hprim i, hφ⟩

/-- Over left Artinian left self-injective `R`, `S` is simple iff `S ≃ₗ socle (Ideal.span {e})`. -/
theorem isSimpleModule_iff_exists_isPrimitiveIdempotent_socle
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsSimpleModule R M ↔ ∃ e : R, TauCeti.IsPrimitiveIdempotent e ∧
      Nonempty (M ≃ₗ[R] TauCeti.socle R (Ideal.span {e} : Ideal R)) := by
  refine ⟨fun hM ↦ @exists_isPrimitiveIdempotent_linearEquiv_socle_of_isSimpleModule
    R _ _ _ M _ _ hM, fun ⟨e, he, ⟨φ⟩⟩ ↦ ?_⟩
  have := he.isSimpleModule_socle_span_singleton; exact IsSimpleModule.congr φ

private theorem isArtinian_and_injective_of_projective {P : Type u} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : TauCeti.IsIndecomposableModule R P) :
    IsArtinian R P ∧ Module.Injective R P := by
  obtain ⟨e, he, ⟨φ⟩⟩ :=
    exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hP
  exact ⟨isArtinian_of_linearEquiv φ.symm, ((Module.Baer.of_injective
    he.isIdempotentElem.moduleInjective_span_singleton).of_equiv φ.symm).injective⟩

/-- Over left Artinian left self-injective `R`, indecomposable projective `P` has simple socle. -/
theorem isSimpleModule_socle_of_projective_of_isIndecomposableModule {P : Type u} [AddCommGroup P]
    [Module R P] [Module.Projective R P] (hP : TauCeti.IsIndecomposableModule R P) :
    IsSimpleModule R (TauCeti.socle R P) := by
  obtain ⟨_, _⟩ := isArtinian_and_injective_of_projective hP; exact hP.isSimpleModule_socle
end LeftSelfInjectiveBijection
end ArtinianOnly
end NakayamaBijection

section NakayamaSocleEquivExplicit
variable (R : Type u) [Ring R] [IsArtinianRing R] [IsLeftSelfInjective R]

/-- Map `[P] ↦ [socle R P]` on isomorphism classes over left Artinian left self-injective `R`. -/
def nakayamaSocleMap : IndecomposableProjectiveIsoClass R → SimpleModuleIsoClass R :=
  Quotient.map'
    (fun P ↦ ⟨ModuleCat.of R (TauCeti.socle R P.val),
      @isSimpleModule_socle_of_projective_of_isIndecomposableModule R _ _ _ P.val _ _ P.property.1
          P.property.2⟩)
    fun _ _ ⟨i⟩ ↦ ⟨(TauCeti.socleEquiv i.toLinearEquiv).toModuleIso⟩

theorem nakayamaSocleMap_def :
    nakayamaSocleMap R = (Quotient.map'
      (fun P ↦ ⟨ModuleCat.of R (TauCeti.socle R P.val),
        @isSimpleModule_socle_of_projective_of_isIndecomposableModule R _ _ _ P.val _ _
            P.property.1 P.property.2⟩)
      fun _ _ ⟨i⟩ ↦ ⟨(TauCeti.socleEquiv i.toLinearEquiv).toModuleIso⟩ :
      IndecomposableProjectiveIsoClass R → SimpleModuleIsoClass R) := by rfl

private theorem nakayamaSocleMap_bijective : Function.Bijective (nakayamaSocleMap R) := by
  constructor
  · intro q₁ q₂ h; refine Quotient.inductionOn₂ q₁ q₂ (fun P₁ P₂ h ↦ Quotient.sound ?_) h
    obtain ⟨hA₁, hI₁⟩ :=
        @isArtinian_and_injective_of_projective R _ _ _ P₁.val _ _ P₁.property.1 P₁.property.2
    obtain ⟨hA₂, hI₂⟩ :=
        @isArtinian_and_injective_of_projective R _ _ _ P₂.val _ _ P₂.property.1 P₂.property.2
    obtain ⟨α⟩ := Quotient.exact h
    obtain ⟨φ⟩ := (@TauCeti.nonempty_linearEquiv_iff_socle R _ P₁.val P₂.val _ _ _ _
      hI₁ hI₂ hA₁ hA₂).mpr ⟨α.toLinearEquiv⟩
    exact ⟨φ.toModuleIso⟩
  · intro q; refine Quotient.inductionOn q fun S ↦ ?_
    have : IsSimpleModule R S.val := S.property
    obtain ⟨e, he, ⟨φ⟩⟩ :=
      exists_isPrimitiveIdempotent_linearEquiv_socle_of_isSimpleModule (R := R) S.val
    have := he.isIdempotentElem.projective_span_singleton
    exact ⟨IndecomposableProjectiveIsoClass.mk R (Ideal.span {e} : Ideal R)
      he.isIndecomposableModule, Quotient.sound ⟨φ.symm.toModuleIso⟩⟩

/-- **Nakayama's socle bijection** `[P] ↦ [socle P]` over left Artinian left self-injective `R`. -/
noncomputable def nakayamaSocleEquiv :
    IndecomposableProjectiveIsoClass R ≃ SimpleModuleIsoClass R :=
  Equiv.ofBijective (nakayamaSocleMap R) (nakayamaSocleMap_bijective R)

theorem nakayamaSocleEquiv_def :
    (nakayamaSocleEquiv R : IndecomposableProjectiveIsoClass R → SimpleModuleIsoClass R) =
      nakayamaSocleMap R := by rfl

variable {R}
@[simp, grind =] theorem nakayamaSocleMap_mk (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : TauCeti.IsIndecomposableModule R P) :
    nakayamaSocleMap R (IndecomposableProjectiveIsoClass.mk R P hP) =
      @SimpleModuleIsoClass.mk R _ (TauCeti.socle R P) _ _
        (isSimpleModule_socle_of_projective_of_isIndecomposableModule hP) := by rfl

@[simp, grind =] theorem nakayamaSocleEquiv_mk (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : TauCeti.IsIndecomposableModule R P) :
    nakayamaSocleEquiv R (IndecomposableProjectiveIsoClass.mk R P hP) =
      @SimpleModuleIsoClass.mk R _ (TauCeti.socle R P) _ _
        (isSimpleModule_socle_of_projective_of_isIndecomposableModule hP) := by rfl

@[simp] theorem nakayamaSocleEquiv_symm_mk_eq_iff (S P : Type u) [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hP : TauCeti.IsIndecomposableModule R P) :
    (nakayamaSocleEquiv R).symm (SimpleModuleIsoClass.mk R S) =
      IndecomposableProjectiveIsoClass.mk R P hP ↔ Nonempty (TauCeti.socle R P ≃ₗ[R] S) := by
  have := isSimpleModule_socle_of_projective_of_isIndecomposableModule hP
  rw [Equiv.symm_apply_eq, eq_comm, nakayamaSocleEquiv_mk, SimpleModuleIsoClass.mk_eq_mk_iff]
end NakayamaSocleEquivExplicit

/-! ### Simple-module embedding, maximal left ideals, and cogenerator properties -/

section Cogenerator
variable (R : Type u) [Ring R] [IsArtinianRing R] [IsLeftSelfInjective R]

/-- Over left Artinian left self-injective `R`, every simple left `R`-module embeds into `R`. -/
theorem exists_injective_linearMap_of_isSimpleModule
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ f : S →ₗ[R] R, Function.Injective f := by
  obtain ⟨e, -, ⟨α⟩⟩ := exists_isPrimitiveIdempotent_linearEquiv_socle_of_isSimpleModule (R := R) S
  exact ⟨(Ideal.span {e} : Ideal R).subtype ∘ₗ
    (TauCeti.socle R (Ideal.span {e} : Ideal R)).subtype ∘ₗ α.toLinearMap,
    Subtype.val_injective.comp (Subtype.val_injective.comp α.injective)⟩

variable {R}

/-- Over left Artinian left self-injective `R`, maximal `𝔪` has `rightAnnihilator 𝔪 ≠ ⊥`. -/
theorem rightAnnihilator_ne_bot_of_isMaximal (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] :
    rightAnnihilator (𝔪 : Set R) ≠ ⊥ := by
  have : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  obtain ⟨f, hf⟩ := exists_injective_linearMap_of_isSimpleModule R (R ⧸ 𝔪)
  let c : R := f (Submodule.Quotient.mk 1)
  have hc0 : c ≠ 0 := fun h0 ↦ h𝔪.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr
    ((Submodule.Quotient.mk_eq_zero 𝔪).mp (hf (h0.trans f.map_zero.symm))))
  have hc_mem : c ∈ rightAnnihilator (𝔪 : Set R) := mem_rightAnnihilator.mpr fun x hx ↦ by
    have hx0 : (Submodule.Quotient.mk x : R ⧸ 𝔪) = 0 := (Submodule.Quotient.mk_eq_zero 𝔪).mpr hx
    calc x * c = f (x • Submodule.Quotient.mk 1) := by rw [f.map_smul, smul_eq_mul]
      _ = f (Submodule.Quotient.mk x) :=
        congrArg f ((Submodule.Quotient.mk_smul 𝔪 x 1).symm.trans (by rw [smul_eq_mul, mul_one]))
      _ = 0 := by rw [hx0, map_zero]
  exact fun hbot ↦ hc0 ((Submodule.mem_bot Rᵐᵒᵖ).mp (hbot ▸ hc_mem))

/-- Over left Artinian left self-injective `R`, maximal `𝔪` satisfies `ann_l (ann_r 𝔪) = 𝔪`. -/
theorem leftAnnihilator_rightAnnihilator_eq_of_isMaximal (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] :
    leftAnnihilator (rightAnnihilator (𝔪 : Set R) : Set R) = 𝔪 := by
  refine ((Ideal.isMaximal_def.mp h𝔪).le_iff_eq ?_).mp (le_leftAnnihilator_rightAnnihilator 𝔪)
  exact fun htop ↦ rightAnnihilator_ne_bot_of_isMaximal 𝔪 ((Submodule.eq_bot_iff _).mpr fun y hy ↦
    by simpa using mem_leftAnnihilator.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _) y hy)

variable (R)

/-- **Nakayama's cogenerator theorem** over left Artinian left self-injective `R`. -/
theorem exists_linearMap_apply_ne_zero {M : Type v} [AddCommGroup M] [Module R M]
    {m : M} (hm : m ≠ 0) : ∃ f : M →ₗ[R] R, f m ≠ 0 := by
  let g : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  have hker_ne : LinearMap.ker g ≠ ⊤ := fun htop ↦ hm <| by
    simpa [g] using LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ LinearMap.ker g)
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker g) hker_ne
  have : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  obtain ⟨ι, hι⟩ := exists_injective_linearMap_of_isSimpleModule R (R ⧸ 𝔪)
  let e : (R ⧸ LinearMap.ker g) ≃ₗ[R] LinearMap.range g := g.quotKerEquivRange
  let f₀ : LinearMap.range g →ₗ[R] R := ι ∘ₗ Submodule.factor hle ∘ₗ e.symm.toLinearMap
  have hm_mem : m ∈ LinearMap.range g := ⟨1, one_smul R m⟩
  have hf₀_ne : f₀ ⟨m, hm_mem⟩ ≠ 0 := by
    have hesymm : e.symm ⟨m, hm_mem⟩ = (LinearMap.ker g).mkQ 1 :=
      e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext (one_smul R m).symm)
    change ι (Submodule.factor hle (e.symm ⟨m, hm_mem⟩)) ≠ 0; rw [hesymm, Submodule.factor_mk]
    exact fun h0 ↦ h𝔪.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr
      ((Submodule.Quotient.mk_eq_zero 𝔪).mp (hι (h0.trans ι.map_zero.symm))))
  obtain ⟨f, hf⟩ := Module.Injective.extension_property R R (LinearMap.range g) M
    (LinearMap.range g).subtype (LinearMap.range g).injective_subtype f₀
  exact ⟨f, by rw [show f m = f₀ ⟨m, hm_mem⟩ from LinearMap.congr_fun hf ⟨m, hm_mem⟩]; exact hf₀_ne⟩

/-- `TauCeti.opDualEval R M` is injective over left Artinian left self-injective `R`. -/
theorem opDualEval_injective (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (TauCeti.opDualEval R M) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  by_contra hm0; obtain ⟨f, hf⟩ := exists_linearMap_apply_ne_zero R hm0
  have h0 := LinearMap.congr_fun hm f
  rw [TauCeti.opDualEval_apply, LinearMap.zero_apply] at h0; exact hf h0

/-- Over left Artinian left self-injective `R`, every finite `R`-module embeds into `Fin n → R`. -/
theorem exists_injective_linearMap_fin_pi (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : ∃ (n : ℕ) (f : M →ₗ[R] (Fin n → R)), Function.Injective f := by
  obtain ⟨N₀, ⟨n, F₀, hF₀⟩, hmin⟩ := WellFounded.has_min (inferInstance : IsArtinian R M)
    {N | ∃ (n : ℕ) (F : M →ₗ[R] (Fin n → R)), LinearMap.ker F = N} ⟨⊤, 0, 0, LinearMap.ker_zero⟩
  refine ⟨n, F₀, LinearMap.ker_eq_bot.mp ?_⟩
  by_contra hN₀
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN₀
  obtain ⟨f, hfx⟩ := exists_linearMap_apply_ne_zero R hx0
  let F₁ : M →ₗ[R] (Fin (n + 1) → R) :=
    LinearMap.pi (Fin.cons f fun i ↦ (LinearMap.proj i).comp F₀)
  have hker₁ : LinearMap.ker F₁ = N₀ ⊓ LinearMap.ker f := by
    ext y; simp only [LinearMap.mem_ker, Submodule.mem_inf, ← hF₀, F₁]
    exact ⟨fun hy ↦ ⟨funext fun i ↦ congr_fun hy i.succ, congr_fun hy 0⟩,
      fun ⟨hy₀, hyf⟩ ↦ funext fun j ↦ Fin.cases hyf (fun i ↦ congr_fun hy₀ i) j⟩
  exact hmin (LinearMap.ker F₁) ⟨n + 1, F₁, rfl⟩ (hker₁ ▸ lt_of_le_of_ne inf_le_left fun heq ↦
    hfx (LinearMap.mem_ker.mp ((heq.symm ▸ (hF₀ ▸ hxN) : x ∈ N₀ ⊓ LinearMap.ker f).2)))
end Cogenerator

/-! ### Ikeda--Nakayama and Eilenberg--Nakayama characterizations of quasi-Frobenius rings -/

section EilenbergNakayama
variable {R : Type u} [Ring R]

/-- **Every left Artinian, left self-injective ring is right Noetherian** (`Rᵐᵒᵖ`). -/
theorem isNoetherianRing_op_of_isArtinianRing_of_isLeftSelfInjective
    [IsArtinianRing R] [IsLeftSelfInjective R] : IsNoetherianRing Rᵐᵒᵖ := by
  let emb : {K : Submodule Rᵐᵒᵖ R // K.FG} ↪o (Ideal R)ᵒᵈ :=
    { toFun := fun K ↦ OrderDual.toDual (leftAnnihilator (K.val : Set R))
      inj' := fun K₁ K₂ h ↦ Subtype.ext <| by
        rw [← rightAnnihilator_leftAnnihilator_eq_of_fg K₁.property,
          ← rightAnnihilator_leftAnnihilator_eq_of_fg K₂.property, OrderDual.toDual.injective h]
      map_rel_iff' := fun {K₁ K₂} ↦ by
        change leftAnnihilator (K₂.val : Set R) ≤ leftAnnihilator (K₁.val : Set R) ↔ K₁.val ≤ K₂.val
        exact ⟨fun h ↦ rightAnnihilator_leftAnnihilator_eq_of_fg K₁.property ▸
          rightAnnihilator_leftAnnihilator_eq_of_fg K₂.property ▸ rightAnnihilator_anti h,
          fun h ↦ leftAnnihilator_anti h⟩ }
  have hwf : WellFounded (fun a b : {K : _ // Submodule.FG K} ↦ b < a) := emb.dual.wellFoundedLT
  have : IsNoetherian Rᵐᵒᵖ R := ⟨fun J ↦ by
    obtain ⟨K₀, hK₀J, hmax⟩ := WellFounded.has_min hwf {K | K.val ≤ J}
      ⟨⟨⊥, Submodule.fg_bot⟩, (bot_le : (⊥ : Submodule Rᵐᵒᵖ R) ≤ J)⟩
    have hJK₀ : J = K₀.val := le_antisymm (fun x hx ↦ by
      let K₁ : {K : Submodule Rᵐᵒᵖ R // K.FG} :=
        ⟨K₀.val ⊔ Submodule.span Rᵐᵒᵖ {x}, K₀.property.sup (Submodule.fg_span_singleton x)⟩
      have heq : K₀ = K₁ := eq_of_le_of_not_lt (Subtype.mk_le_mk.mpr le_sup_left)
        (hmax K₁ (sup_le hK₀J ((Submodule.span_singleton_le_iff_mem x J).mpr hx)))
      have hxK₁ : x ∈ K₁.val := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      rwa [← congrArg Subtype.val heq] at hxK₁) hK₀J
    exact hJK₀ ▸ K₀.property⟩
  exact isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ)

/-- Over left Artinian left self-injective `R`, `rightAnnihilator (leftAnnihilator J) = J`. -/
theorem rightAnnihilator_leftAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective
    [IsArtinianRing R] [IsLeftSelfInjective R] (J : Submodule Rᵐᵒᵖ R) :
    rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J := by
  have := isNoetherianRing_op_of_isArtinianRing_of_isLeftSelfInjective (R := R)
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  exact rightAnnihilator_leftAnnihilator_eq_of_fg (IsNoetherian.noetherian J)

/-- Over left Artinian left self-injective `R`, `leftAnnihilator (rightAnnihilator I) = I`. -/
theorem leftAnnihilator_rightAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective
    [IsArtinianRing R] [IsLeftSelfInjective R] (I : Ideal R) :
    leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I := by
  set L := leftAnnihilator (rightAnnihilator (I : Set R) : Set R)
  have hIL : I ≤ L := le_leftAnnihilator_rightAnnihilator I
  refine le_antisymm ?_ hIL; by_contra hnot
  have hne : Submodule.map I.mkQ L ≠ ⊥ := fun hbot ↦ hnot fun x hx ↦
    (Submodule.Quotient.mk_eq_zero I).mp
      ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hx))
  obtain ⟨T, hT_atom, hTL⟩ := (eq_bot_or_exists_atom_le (Submodule.map I.mkQ L)).resolve_left hne
  have : IsSimpleModule R T := isSimpleModule_iff_isAtom.mpr hT_atom
  obtain ⟨ι, hι⟩ := exists_injective_linearMap_of_isSimpleModule R T
  let K : Ideal R := T.comap I.mkQ
  have hKL : K ≤ L := fun x hx ↦ by
    obtain ⟨z, hzL, hzx⟩ := Submodule.mem_map.mp (hTL hx)
    exact sub_add_cancel x z ▸ L.add_mem (hIL ((Submodule.Quotient.eq I).mp hzx.symm)) hzL
  let q : K →ₗ[R] T := (I.mkQ ∘ₗ K.subtype).codRestrict T fun x ↦ x.property
  let φ : K →ₗ[R] R := ι ∘ₗ q
  obtain ⟨g, hg⟩ := IsLeftSelfInjective.baer_self K φ
  let c : R := g 1
  have hc_ann : c ∈ rightAnnihilator (I : Set R) := mem_rightAnnihilator.mpr fun y hy ↦ by
    have hy0 : I.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hy
    have hyK : y ∈ K := by change I.mkQ y ∈ T; rw [hy0]; exact T.zero_mem
    have hgy : g y = y * c := by simpa [c, smul_eq_mul] using g.map_smul y 1
    rw [← hgy, hg y hyK]; simp [φ, show q ⟨y, hyK⟩ = 0 from Subtype.ext hy0]
  obtain ⟨t, htT, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_atom.1
  obtain ⟨x, rfl⟩ := I.mkQ_surjective t
  have hφx : φ ⟨x, htT⟩ ≠ 0 := fun h0 ↦ ht0 (congrArg Subtype.val (hι (h0.trans ι.map_zero.symm)))
  have hgx : g x = x * c := by simpa [c, smul_eq_mul] using g.map_smul x 1
  exact hφx ((hg x htT).symm.trans (hgx.trans (mem_leftAnnihilator.mp (hKL htT) c hc_ann)))

/-- A two-sided Noetherian ring with double-annihilator closure on ideals is quasi-Frobenius. -/
theorem IsQuasiFrobenius.of_isNoetherianRing_of_double_annihilator
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J) :
    IsQuasiFrobenius R := by
  let e := annihilatorOrderIso hl hr
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  let embR : Submodule Rᵐᵒᵖ R ↪o (Ideal R)ᵒᵈ :=
    { toFun := fun J ↦ OrderDual.toDual (leftAnnihilator (J : Set R))
      inj' := fun J₁ J₂ h ↦ by rw [← hr J₁, ← hr J₂, OrderDual.toDual.injective h]
      map_rel_iff' := fun {J₁ J₂} ↦ by
        change leftAnnihilator (J₂ : Set R) ≤ leftAnnihilator (J₁ : Set R) ↔ J₁ ≤ J₂
        exact ⟨fun h ↦ hr J₁ ▸ hr J₂ ▸ rightAnnihilator_anti h, fun h ↦ leftAnnihilator_anti h⟩ }
  have : IsArtinian Rᵐᵒᵖ R := embR.wellFoundedLT
  exact
    { moduleInjective_self := moduleInjective_self_of_ikeda_nakayama (fun _ ↦ hr _)
        (rightAnnihilator_inf_of_double_annihilator hl hr)
      moduleInjective_op_self := moduleInjective_op_self_of_ikeda_nakayama (fun _ ↦ hl _)
        (leftAnnihilator_inf_of_double_annihilator hl hr)
      isArtinianRing := isArtinianRing_iff.mpr e.toOrderEmbedding.wellFoundedLT
      isArtinianRing_op := isArtinian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ) }

/-- **Eilenberg--Nakayama theorem (left)**: left Artinian left self-injective implies QF. -/
theorem IsQuasiFrobenius.of_isArtinianRing_of_isLeftSelfInjective
    [IsArtinianRing R] [IsLeftSelfInjective R] : IsQuasiFrobenius R :=
  have := isNoetherianRing_op_of_isArtinianRing_of_isLeftSelfInjective (R := R)
  of_isNoetherianRing_of_double_annihilator
    leftAnnihilator_rightAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective
    rightAnnihilator_leftAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective

/-- **Eilenberg--Nakayama theorem (right)**: right Artinian right self-injective implies QF. -/
theorem IsQuasiFrobenius.of_isArtinianRing_op_of_isRightSelfInjective
    [IsArtinianRing Rᵐᵒᵖ] [IsRightSelfInjective R] : IsQuasiFrobenius R :=
  isQuasiFrobenius_mulOpposite_iff.mp (of_isArtinianRing_of_isLeftSelfInjective (R := Rᵐᵒᵖ))

/-- **Eilenberg--Nakayama theorem**: two-sided Noetherian two-sided self-injective implies QF. -/
theorem IsQuasiFrobenius.of_isNoetherianRing_of_isSelfInjective
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] [IsSelfInjective R] : IsQuasiFrobenius R := by
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  exact of_isNoetherianRing_of_double_annihilator
    (fun I ↦ leftAnnihilator_rightAnnihilator_eq_of_fg (IsNoetherian.noetherian I))
    (fun J ↦ rightAnnihilator_leftAnnihilator_eq_of_fg (IsNoetherian.noetherian J))

/-- A ring `R` is quasi-Frobenius if and only if it is left Artinian and left self-injective. -/
theorem isQuasiFrobenius_iff_isArtinianRing_and_isLeftSelfInjective :
    IsQuasiFrobenius R ↔ IsArtinianRing R ∧ IsLeftSelfInjective R :=
  ⟨fun h ↦ ⟨h.isArtinianRing, h.toIsLeftSelfInjective⟩,
   fun ⟨hA, hI⟩ ↦ @IsQuasiFrobenius.of_isArtinianRing_of_isLeftSelfInjective R _ hA hI⟩

/-- A ring `R` is quasi-Frobenius if and only if it is right Artinian and right self-injective. -/
theorem isQuasiFrobenius_iff_isArtinianRing_op_and_isRightSelfInjective :
    IsQuasiFrobenius R ↔ IsArtinianRing Rᵐᵒᵖ ∧ IsRightSelfInjective R :=
  ⟨fun h ↦ ⟨h.isArtinianRing_op, h.toIsRightSelfInjective⟩,
   fun ⟨hA, hI⟩ ↦ @IsQuasiFrobenius.of_isArtinianRing_op_of_isRightSelfInjective R _ hA hI⟩

/-- A ring `R` is quasi-Frobenius iff it is two-sided Noetherian and two-sided self-injective. -/
theorem isQuasiFrobenius_iff_isNoetherianRing_and_isSelfInjective :
    IsQuasiFrobenius R ↔ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧ IsSelfInjective R :=
  ⟨fun h ↦ ⟨IsQuasiFrobenius.isNoetherianRing R, IsQuasiFrobenius.isNoetherianRing_op R,
    h.toIsSelfInjective⟩,
   fun ⟨hN, hNo, hS⟩ ↦ @IsQuasiFrobenius.of_isNoetherianRing_of_isSelfInjective R _ hN hNo hS⟩

/-- `R` is quasi-Frobenius iff it is two-sided Noetherian with double-annihilator closure. -/
theorem isQuasiFrobenius_iff_isNoetherianRing_and_double_annihilator :
    IsQuasiFrobenius R ↔ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
      (∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I) ∧
      (∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J) :=
  ⟨fun _ ↦ ⟨IsQuasiFrobenius.isNoetherianRing R, IsQuasiFrobenius.isNoetherianRing_op R,
    leftAnnihilator_rightAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective,
    rightAnnihilator_leftAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective⟩,
   fun ⟨hN, hNo, hl, hr⟩ ↦
    @IsQuasiFrobenius.of_isNoetherianRing_of_double_annihilator R _ hN hNo hl hr⟩
end EilenbergNakayama

/-- **Ikeda--Nakayama and Eilenberg--Nakayama five-way characterization of QF rings**. -/
theorem isQuasiFrobenius_tfae (R : Type u) [Ring R] :
    List.TFAE [IsQuasiFrobenius R, IsArtinianRing R ∧ IsLeftSelfInjective R,
      IsArtinianRing Rᵐᵒᵖ ∧ IsRightSelfInjective R,
      IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧ IsSelfInjective R,
      IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
        (∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I) ∧
        (∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J)] := by
  tfae_have 1 ↔ 2 := isQuasiFrobenius_iff_isArtinianRing_and_isLeftSelfInjective
  tfae_have 1 ↔ 3 := isQuasiFrobenius_iff_isArtinianRing_op_and_isRightSelfInjective
  tfae_have 1 ↔ 4 := isQuasiFrobenius_iff_isNoetherianRing_and_isSelfInjective
  tfae_have 1 ↔ 5 := isQuasiFrobenius_iff_isNoetherianRing_and_double_annihilator
  tfae_finish

/-! ### Order anti-isomorphism of left and right ideal lattices over quasi-Frobenius rings -/

section LatticeDuality
variable {R : Type u} [Ring R] [IsQuasiFrobenius R]

/-- Over a quasi-Frobenius ring, `leftAnnihilator (rightAnnihilator I) = I` for left ideals `I`. -/
@[simp, grind =] theorem leftAnnihilator_rightAnnihilator (I : Ideal R) :
    leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I :=
  leftAnnihilator_rightAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective I

/-- Over a quasi-Frobenius ring, `rightAnnihilator (leftAnnihilator J) = J` for right ideals `J`. -/
@[simp, grind =] theorem rightAnnihilator_leftAnnihilator (J : Submodule Rᵐᵒᵖ R) :
    rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J :=
  rightAnnihilator_leftAnnihilator_eq_of_isArtinianRing_of_isLeftSelfInjective J
end LatticeDuality

section LatticeDualityExplicit
variable (R : Type u) [Ring R] [IsQuasiFrobenius R]

/-- **Order anti-isomorphism of left and right ideal lattices over a quasi-Frobenius ring**. -/
def qfAnnihilatorOrderIso : Ideal R ≃o (Submodule Rᵐᵒᵖ R)ᵒᵈ :=
  annihilatorOrderIso leftAnnihilator_rightAnnihilator rightAnnihilator_leftAnnihilator

theorem qfAnnihilatorOrderIso_def : qfAnnihilatorOrderIso R =
    annihilatorOrderIso leftAnnihilator_rightAnnihilator rightAnnihilator_leftAnnihilator := by rfl

variable {R}
@[simp, grind =] theorem qfAnnihilatorOrderIso_apply (I : Ideal R) :
    qfAnnihilatorOrderIso R I = OrderDual.toDual (rightAnnihilator (I : Set R)) := by rfl

@[simp, grind =] theorem qfAnnihilatorOrderIso_symm_apply (J : (Submodule Rᵐᵒᵖ R)ᵒᵈ) :
    (qfAnnihilatorOrderIso R).symm J =
      leftAnnihilator ((OrderDual.ofDual J : Submodule Rᵐᵒᵖ R) : Set R) := by rfl

/-- Over a quasi-Frobenius ring, `rightAnnihilator` maps intersections (`⨅`) to sums (`⨆`). -/
theorem rightAnnihilator_iInf {ι : Sort*} (I : ι → Ideal R) :
    rightAnnihilator ((⨅ i, I i : Ideal R) : Set R) = ⨆ i, rightAnnihilator (I i : Set R) :=
  congrArg OrderDual.ofDual ((qfAnnihilatorOrderIso R).map_iInf I)

/-- Over a quasi-Frobenius ring, `leftAnnihilator` maps intersections (`⨅`) to sums (`⨆`). -/
theorem leftAnnihilator_iInf {ι : Sort*} (J : ι → Submodule Rᵐᵒᵖ R) :
    leftAnnihilator ((⨅ i, J i : Submodule Rᵐᵒᵖ R) : Set R) = ⨆ i, leftAnnihilator (J i : Set R) :=
  (qfAnnihilatorOrderIso R).symm.map_iSup fun i ↦ OrderDual.toDual (J i)

@[simp] theorem isCoatom_rightAnnihilator_iff (I : Ideal R) :
    IsCoatom (rightAnnihilator (I : Set R)) ↔ IsAtom I :=
  isAtom_dual_iff_isCoatom.symm.trans ((qfAnnihilatorOrderIso R).isAtom_iff I)

@[simp] theorem isAtom_rightAnnihilator_iff (I : Ideal R) :
    IsAtom (rightAnnihilator (I : Set R)) ↔ IsCoatom I :=
  isCoatom_dual_iff_isAtom.symm.trans ((qfAnnihilatorOrderIso R).isCoatom_iff I)

/-- Over a quasi-Frobenius ring, `IsAtom (rightAnnihilator I) ↔ I.IsMaximal`. -/
theorem isAtom_rightAnnihilator_iff_isMaximal (I : Ideal R) :
    IsAtom (rightAnnihilator (I : Set R)) ↔ I.IsMaximal :=
  (isAtom_rightAnnihilator_iff I).trans Ideal.isMaximal_def.symm

@[simp] theorem isCoatom_leftAnnihilator_iff (J : Submodule Rᵐᵒᵖ R) :
    IsCoatom (leftAnnihilator (J : Set R)) ↔ IsAtom J :=
  ((qfAnnihilatorOrderIso R).symm.isCoatom_iff (OrderDual.toDual J)).trans isCoatom_dual_iff_isAtom

/-- Over a quasi-Frobenius ring, `(leftAnnihilator J).IsMaximal ↔ IsAtom J`. -/
theorem isMaximal_leftAnnihilator_iff (J : Submodule Rᵐᵒᵖ R) :
    (leftAnnihilator (J : Set R)).IsMaximal ↔ IsAtom J :=
  Ideal.isMaximal_def.trans (isCoatom_leftAnnihilator_iff J)

@[simp] theorem isAtom_leftAnnihilator_iff (J : Submodule Rᵐᵒᵖ R) :
    IsAtom (leftAnnihilator (J : Set R)) ↔ IsCoatom J :=
  ((qfAnnihilatorOrderIso R).symm.isAtom_iff (OrderDual.toDual J)).trans isAtom_dual_iff_isCoatom

variable (R)
/-- **Minimal-left to maximal-right ideal bijection** over a quasi-Frobenius ring `R`. -/
def minimalLeftIdealEquivMaximalRightIdeal :
    {I : Ideal R // IsAtom I} ≃ {J : Submodule Rᵐᵒᵖ R // IsCoatom J} where
  toFun I := ⟨rightAnnihilator (I.val : Set R),
      (isCoatom_rightAnnihilator_iff I.val).mpr I.property⟩
  invFun J := ⟨leftAnnihilator (J.val : Set R), (isAtom_leftAnnihilator_iff J.val).mpr J.property⟩
  left_inv I := Subtype.ext (leftAnnihilator_rightAnnihilator I.val)
  right_inv J := Subtype.ext (rightAnnihilator_leftAnnihilator J.val)

theorem minimalLeftIdealEquivMaximalRightIdeal_def :
    (minimalLeftIdealEquivMaximalRightIdeal R : {I : Ideal R // IsAtom I} → _) = fun I ↦
      ⟨rightAnnihilator (I.val : Set R),
          (isCoatom_rightAnnihilator_iff I.val).mpr I.property⟩ := by rfl

/-- **Minimal-right to maximal-left ideal bijection** over a quasi-Frobenius ring `R`. -/
def minimalRightIdealEquivMaximalLeftIdeal :
    {J : Submodule Rᵐᵒᵖ R // IsAtom J} ≃ {I : Ideal R // I.IsMaximal} where
  toFun J := ⟨leftAnnihilator (J.val : Set R), (isMaximal_leftAnnihilator_iff J.val).mpr J.property⟩
  invFun I := ⟨rightAnnihilator (I.val : Set R),
      (isAtom_rightAnnihilator_iff_isMaximal I.val).mpr I.property⟩
  left_inv J := Subtype.ext (rightAnnihilator_leftAnnihilator J.val)
  right_inv I := Subtype.ext (leftAnnihilator_rightAnnihilator I.val)

theorem minimalRightIdealEquivMaximalLeftIdeal_def :
    (minimalRightIdealEquivMaximalLeftIdeal R : {J : Submodule Rᵐᵒᵖ R // IsAtom J} → _) = fun J ↦
      ⟨leftAnnihilator (J.val : Set R), (isMaximal_leftAnnihilator_iff J.val).mpr J.property⟩ :=
          by rfl

variable {R}
@[simp, grind =] theorem minimalLeftIdealEquivMaximalRightIdeal_apply
    (I : {I : Ideal R // IsAtom I}) :
    (minimalLeftIdealEquivMaximalRightIdeal R I : Submodule Rᵐᵒᵖ R) =
      rightAnnihilator (I.val : Set R) := by rfl

@[simp, grind =] theorem minimalLeftIdealEquivMaximalRightIdeal_symm_apply
    (J : {J : Submodule Rᵐᵒᵖ R // IsCoatom J}) :
    ((minimalLeftIdealEquivMaximalRightIdeal R).symm J : Ideal R) =
      leftAnnihilator (J.val : Set R) := by rfl

@[simp, grind =] theorem minimalRightIdealEquivMaximalLeftIdeal_apply
    (J : {J : Submodule Rᵐᵒᵖ R // IsAtom J}) :
    (minimalRightIdealEquivMaximalLeftIdeal R J : Ideal R) = leftAnnihilator (J.val : Set R) :=
        by rfl

@[simp, grind =] theorem minimalRightIdealEquivMaximalLeftIdeal_symm_apply
    (I : {I : Ideal R // I.IsMaximal}) :
    ((minimalRightIdealEquivMaximalLeftIdeal R).symm I : Submodule Rᵐᵒᵖ R) =
      rightAnnihilator (I.val : Set R) := by rfl
end LatticeDualityExplicit
end Ring

/-- Over a commutative Artinian self-injective ring `R`, `LinearMap.applyₗ` is injective on `M`. -/
theorem CommRing.injective_applyₗ_of_isArtinianRing_of_isLeftSelfInjective
    {R : Type u} [CommRing R] [IsArtinianRing R] [Ring.IsLeftSelfInjective R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] R) →ₗ[R] R) :=
  (injective_iff_map_eq_zero _).mpr fun m hm ↦ by
    by_contra hm0; obtain ⟨f, hf⟩ := Ring.exists_linearMap_apply_ne_zero R hm0
    exact hf (LinearMap.congr_fun hm f)

/-! ### Concrete nontrivial witnesses on `ZMod 4` and `Matrix (Fin 2) (Fin 2) ℚ` -/

namespace Ring
/-- In `ZMod 4`, `Ideal.span {2}` is both the unique minimal ideal and the unique maximal ideal. -/
theorem isAtom_span_two_zmod_four :
    IsAtom (Ideal.span {(2 : ZMod 4)}) ∧ (Ideal.span {(2 : ZMod 4)}).IsMaximal := by
  refine ⟨⟨fun hbot ↦ absurd ((Submodule.mem_bot (ZMod 4)).mp
    (hbot ▸ Ideal.mem_span_singleton_self (2 : ZMod 4))) (by decide),
    fun K hK ↦ (Submodule.eq_bot_iff K).mpr fun x hx ↦ ?_⟩,
    Ideal.isMaximal_def.mpr ⟨fun htop ↦ ?_, fun K hK ↦ (Ideal.eq_top_iff_one K).mpr ?_⟩⟩
  · have hx2 : x ∈ Ideal.span {(2 : ZMod 4)} := hK.le hx; rw [Ideal.mem_span_singleton'] at hx2
    have h02 : ∀ y : ZMod 4, (∃ a, a * 2 = y) → y = 0 ∨ y = 2 := by decide
    exact (h02 x hx2).resolve_right fun h ↦
      hK.ne (le_antisymm hK.le ((Ideal.span_singleton_le_iff_mem K).mpr (h ▸ hx)))
  · have h1 : (1 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton'] at h1; revert h1; decide
  · obtain ⟨x, hxK, hxnot⟩ := exists_mem_notMem_of_lt hK
    have hx0 : x ≠ (0 : ZMod 4) := fun e ↦ hxnot (e ▸ Submodule.zero_mem _)
    have hx2 : x ≠ (2 : ZMod 4) := fun e ↦ hxnot (e ▸ Ideal.mem_span_singleton_self (2 : ZMod 4))
    have h13 : ∀ y : ZMod 4, y ≠ 0 → y ≠ 2 → y * y = 1 := by decide
    exact h13 x hx0 hx2 ▸ K.mul_mem_left x hxK

/-- `Matrix.single 0 0 1` in `Matrix (Fin 2) (Fin 2) ℚ` is a primitive idempotent. -/
theorem isPrimitiveIdempotent_single_zero_rat_matrix :
    TauCeti.IsPrimitiveIdempotent (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) := by
  let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  have hE : IsIdempotentElem E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  have hE0 : E ≠ 0 := fun h ↦ by simpa [E] using congr_fun (congr_fun h 0) 0
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq hE hE0 fun F hF hEF hFE ↦ ?_
  have hentry : ∀ i j : Fin 2, (i ≠ 0 ∨ j ≠ 0) → F i j = 0 := fun i j hij ↦ by
    rcases hij with hi | hj
    · fin_cases i; · exact absurd rfl hi
      · simpa [E, Matrix.mul_apply] using (congr_fun (congr_fun hEF 1) j).symm
    · fin_cases j; · exact absurd rfl hj
      · simpa [E, Matrix.mul_apply] using (congr_fun (congr_fun hFE i) 1).symm
  have h00 : F 0 0 * (F 0 0 - 1) = 0 := by
    have h' : F 0 0 * F 0 0 = F 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hentry 0 1 (Or.inr (by decide))] using
        congr_fun (congr_fun hF.eq 0) 0
    linear_combination h'
  have hmat : ∀ c : ℚ, F 0 0 = c → F = c • E := fun c hc ↦ Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [E, hc, hentry 0 1 (Or.inr (by decide)),
      hentry 1 0 (Or.inl (by decide)), hentry 1 1 (Or.inl (by decide))]
  rcases mul_eq_zero.mp h00 with h0 | h1
  · exact Or.inl ((hmat 0 h0).trans (zero_smul _ _))
  · exact Or.inr ((hmat 1 (sub_eq_zero.mp h1)).trans (one_smul _ _))

/-- Noncommutative quasi-Frobenius double-annihilator witness on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem leftAnnihilator_rightAnnihilator_rat_matrix (I : Ideal (Matrix (Fin 2) (Fin 2) ℚ)) :
    leftAnnihilator (rightAnnihilator (I : Set (Matrix (Fin 2) (Fin 2) ℚ)) :
      Set (Matrix (Fin 2) (Fin 2) ℚ)) = I :=
  have := Matrix.isQuasiFrobenius (Fin 2) ℚ; leftAnnihilator_rightAnnihilator I
end Ring

/-- In `ZMod 4`, the unique simple submodule (and socle) of `ZMod 4` is `Ideal.span {2}`. -/
theorem TauCeti.socle_zmod_four : TauCeti.socle (ZMod 4) (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  have hInd : TauCeti.IsIndecomposableModule (ZMod 4) (ZMod 4) :=
    (TauCeti.isIndecomposableModule_self_iff (ZMod 4)).mpr ⟨inferInstance, fun e he ↦ by
      change e * e = e at he; revert e he; decide⟩
  exact ((hInd.isSimpleModule_iff_eq_socle (S := Ideal.span {(2 : ZMod 4)})).mp
    (isSimpleModule_iff_isAtom.mpr Ring.isAtom_span_two_zmod_four.1)).symm
end
