module

public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import PaperLib.RingTheory.Coherent.Descent

/-!
# Oka-Coherent Schemes, Locally Noetherian Collapse, Finite Pushforward, and Separation Witnesses

Building on `PaperLib.AlgebraicGeometry.Modules.Coherent.Basic`, this module characterizes
Oka-coherent schemes, specializes coherence to locally Noetherian schemes, establishes finite
pushforward permanence, and constructs explicit non-vacuity and separation witnesses:

- **Oka-coherent schemes and pullback permanence**: four-way `List.TFAE` characterization
  (`IsOkaCoherent.tfae`), identification of coherence with finite presentation on Oka-coherent
  schemes (`isCoherent_iff_isFinitePresentation`), and stability under pullback along arbitrary
  morphisms into an Oka-coherent source (`instIsCoherentPullbackObj`).
- **Locally Noetherian collapse and finite pushforward**: every locally Noetherian scheme is
  Oka-coherent, where coherence agrees with quasi-coherence plus finite type, finite presentation,
  and pseudo-coherence; pushforward along finite morphisms into locally Noetherian targets
  preserves coherence (`instIsCoherentPushforwardObjOfIsFinite`,
  `isCoherent_pushforward_of_isFinite`).
- **Concrete separation witnesses**: `Spec (MvPolynomial ℕ ℤ)` is Oka-coherent and not locally
  Noetherian; `Spec (TrivSqZeroExt ℤ (ℕ →₀ ℤ))` is not Oka-coherent (its structure sheaf is finite
  locally free and finitely presented yet not coherent); and `tilde (ℕ →₀ R)` on `Spec R` is
  quasi-coherent yet not of finite type for any nontrivial commutative ring `R`.

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.instIsCoherentOfIsOkaCoherent`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_iff_isFinitePresentation`,
  `AlgebraicGeometry.Scheme.IsOkaCoherent.tfae`.
- `AlgebraicGeometry.Scheme.Modules.instIsCoherentPullbackObjOfIsFinitePresentation`,
  `AlgebraicGeometry.Scheme.Modules.instIsCoherentPullbackObj`.
- `AlgebraicGeometry.Scheme.instIsOkaCoherentOfIsLocallyNoetherian`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_iff_isPseudoCoherent_of_isLocallyNoetherian`,
  `AlgebraicGeometry.Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_pushforward_of_isFinite`.
- `AlgebraicGeometry.Scheme.spec_mvPolynomial_nat_int_okaCoherent_not_locallyNoetherian`,
  `AlgebraicGeometry.Scheme.spec_trivSqZeroExt_int_finsupp_nat_not_isOkaCoherent_witness`,
  `AlgebraicGeometry.Scheme.Modules.tilde_finsupp_nat_quasicoherent_not_isFiniteType`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u

/-! ### Oka-coherent schemes, locally Noetherian collapse, and finite pushforward -/

namespace AlgebraicGeometry.Scheme

section OkaAndNoetherian

namespace Modules

/-- On an Oka-coherent scheme `X`, every finitely presented `𝒪_X`-module is coherent. -/
instance instIsCoherentOfIsOkaCoherent {X : Scheme.{u}} [X.IsOkaCoherent]
    (M : X.Modules) [M.IsFinitePresentation] : M.IsCoherent :=
  IsCoherent.of_iso (ρ_ M)

/-- On an Oka-coherent scheme `X`, an `𝒪_X`-module is coherent if and only if it is of finite
presentation. -/
theorem isCoherent_iff_isFinitePresentation {X : Scheme.{u}} [X.IsOkaCoherent]
    (M : X.Modules) : M.IsCoherent ↔ M.IsFinitePresentation :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end Modules

/-- A scheme `X` is Oka-coherent if and only if `Γ(X, U)` is a coherent commutative ring for every
affine open `U ⊆ X`. -/
theorem isOkaCoherent_iff_forall_isAffineOpen (X : Scheme.{u}) :
    X.IsOkaCoherent ↔ ∀ U : X.Opens, IsAffineOpen U → TauCeti.IsCoherentRing Γ(X, U) := by
  rw [isOkaCoherent_iff, Modules.isCoherent_iff_isQuasicoherent_and_forall_isAffineOpen]
  refine ⟨fun ⟨_, h⟩ U hU ↦ ?_, fun h ↦ ⟨inferInstance, fun U hU ↦ ?_⟩⟩
  · have hUcoh := h U hU
    let eUnit : Γ(𝟙_ X.Modules, U) ≃ₗ[Γ(X, U)] Γ(X, U) :=
      { AddEquiv.refl _ with
        map_smul' := fun r s ↦ Modules.unit_smul_eq_mul X U r s }
    exact TauCeti.isCoherentRing_iff.mpr (@Module.IsCoherent.of_equiv _ _ _ _ _ _ _ _ hUcoh eUnit)
  · have hRing : Module.IsCoherent Γ(X, U) Γ(X, U) := TauCeti.isCoherentRing_iff.mp (h U hU)
    let eUnit : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(𝟙_ X.Modules, U) :=
      { AddEquiv.refl _ with
        map_smul' := fun r s ↦ (Modules.unit_smul_eq_mul X U r s).symm }
    exact Module.IsCoherent.of_equiv eUnit

/-- A scheme `X` is Oka-coherent if and only if every finitely presented `𝒪_X`-module is
coherent. -/
theorem isOkaCoherent_iff_forall_isFinitePresentation (X : Scheme.{u}) :
    X.IsOkaCoherent ↔ ∀ M : X.Modules, M.IsFinitePresentation → M.IsCoherent := by
  refine ⟨fun _ M _ ↦ inferInstance, fun h ↦ (isOkaCoherent_iff X).mpr (h (𝟙_ X.Modules) ?_)⟩
  have hFLF : Modules.isFiniteLocallyFree X (𝟙_ X.Modules) :=
    @ObjectProperty.prop_unit X.Modules _ (Modules.instMonoidalCategory X)
      (Modules.isFiniteLocallyFree X) (Modules.isMonoidal_isFiniteLocallyFree X).toContainsUnit
  exact hFLF.2

/-- A scheme `X` is Oka-coherent if and only if every finite locally free `𝒪_X`-module is
coherent. -/
theorem isOkaCoherent_iff_forall_isFiniteLocallyFree (X : Scheme.{u}) :
    X.IsOkaCoherent ↔ ∀ M : X.Modules, Modules.isFiniteLocallyFree X M → M.IsCoherent := by
  refine ⟨fun _ M hM ↦ ?_, fun h ↦ (isOkaCoherent_iff X).mpr (h (𝟙_ X.Modules) ?_)⟩
  · have : M.IsFinitePresentation := hM.2
    infer_instance
  · exact @ObjectProperty.prop_unit X.Modules _ (Modules.instMonoidalCategory X)
      (Modules.isFiniteLocallyFree X) (Modules.isMonoidal_isFiniteLocallyFree X).toContainsUnit

/-- **Four-way characterization of Oka-coherent schemes**:
(a) `X` is Oka-coherent (`𝟙_ X.Modules` is coherent);
(b) `Γ(X, U)` is a coherent commutative ring for every affine open `U ⊆ X`;
(c) every finitely presented `𝒪_X`-module on `X` is coherent;
(d) every finite locally free `𝒪_X`-module on `X` is coherent. -/
theorem IsOkaCoherent.tfae (X : Scheme.{u}) :
    [X.IsOkaCoherent,
      ∀ U : X.Opens, IsAffineOpen U → TauCeti.IsCoherentRing Γ(X, U),
      ∀ M : X.Modules, M.IsFinitePresentation → M.IsCoherent,
      ∀ M : X.Modules, Modules.isFiniteLocallyFree X M → M.IsCoherent].TFAE := by
  tfae_have 1 ↔ 2 := isOkaCoherent_iff_forall_isAffineOpen X
  tfae_have 1 ↔ 3 := isOkaCoherent_iff_forall_isFinitePresentation X
  tfae_have 1 ↔ 4 := isOkaCoherent_iff_forall_isFiniteLocallyFree X
  tfae_finish

namespace Modules

/-- Pullback `(pullback f).obj F` of any finitely presented `𝒪_Y`-module `F` along any morphism
`f : X ⟶ Y` into an Oka-coherent source scheme `X` is coherent on `X`. -/
instance instIsCoherentPullbackObjOfIsFinitePresentation {X Y : Scheme.{u}} (f : X ⟶ Y)
    [X.IsOkaCoherent] (F : Y.Modules) [F.IsFinitePresentation] :
    ((pullback f).obj F).IsCoherent := by
  have : ((pullback f).obj F).IsFinitePresentation :=
    isFinitePresentation_pullback f F
  infer_instance

/-- Pullback `(pullback f).obj F` of any coherent `𝒪_Y`-module `F` along any morphism `f : X ⟶ Y`
into an Oka-coherent source scheme `X` is coherent on `X`. -/
theorem instIsCoherentPullbackObj {X Y : Scheme.{u}} (f : X ⟶ Y) [X.IsOkaCoherent]
    (F : Y.Modules) [F.IsCoherent] : ((pullback f).obj F).IsCoherent :=
  inferInstance

end Modules

/-- Every locally Noetherian scheme `X` is Oka-coherent. -/
instance instIsOkaCoherentOfIsLocallyNoetherian (X : Scheme.{u}) [IsLocallyNoetherian X] :
    X.IsOkaCoherent := by
  rw [isOkaCoherent_iff_forall_isAffineOpen]
  intro U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  infer_instance

namespace Modules

/-- On a locally Noetherian scheme `X`, an `𝒪_X`-module `M` is coherent if and only if `M` is
quasi-coherent and of finite type. -/
theorem isCoherent_iff_isQuasicoherent_and_isFiniteType {X : Scheme.{u}}
    [IsLocallyNoetherian X] (M : X.Modules) :
    M.IsCoherent ↔ M.IsQuasicoherent ∧ M.IsFiniteType := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hqc, hft⟩ ↦ ?_⟩
  have : M.IsFinitePresentation :=
    (M.isPseudoCoherent_iff_isFinitePresentation).mp
      (@isPseudoCoherent_of_isLocallyNoetherian X _ M hqc hft)
  infer_instance

/-- On a locally Noetherian scheme `X`, a quasi-coherent `𝒪_X`-module `M` is coherent if and only
if `M` is of finite type. -/
theorem isCoherent_iff_isFiniteType_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] (M : X.Modules) [M.IsQuasicoherent] :
    M.IsCoherent ↔ M.IsFiniteType := by
  rw [isCoherent_iff_isQuasicoherent_and_isFiniteType]
  exact and_iff_right inferInstance

/-- On a locally Noetherian scheme `X`, an `𝒪_X`-module `M` is coherent if and only if `M` is of
finite presentation. -/
theorem isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] (M : X.Modules) :
    M.IsCoherent ↔ M.IsFinitePresentation :=
  isCoherent_iff_isFinitePresentation M

/-- On a locally Noetherian scheme `X`, an `𝒪_X`-module `M` is coherent if and only if `M` is
pseudo-coherent. -/
theorem isCoherent_iff_isPseudoCoherent_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] (M : X.Modules) :
    M.IsCoherent ↔ M.IsPseudoCoherent := by
  rw [isCoherent_iff_isFinitePresentation, M.isPseudoCoherent_iff_isFinitePresentation]

/-- **Coherent pushforward along finite morphisms**: if `f : X ⟶ Y` is a finite morphism into a
locally Noetherian target `Y`, then for every quasi-coherent finite-type `𝒪_X`-module `M`, the
direct image `(pushforward f).obj M` is coherent on `Y`. -/
instance instIsCoherentPushforwardObjOfIsFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [IsLocallyNoetherian Y] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((pushforward f).obj M).IsCoherent :=
  inferInstance

/-- Specialization of `instIsCoherentPushforwardObjOfIsFinite` to a coherent `𝒪_X`-module `M`. -/
theorem isCoherent_pushforward_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [IsLocallyNoetherian Y] (M : X.Modules) [M.IsCoherent] :
    ((pushforward f).obj M).IsCoherent :=
  inferInstance

end Modules

end OkaAndNoetherian

/-! ### Concrete separation and non-vacuity witnesses -/

section SeparationWitnesses

/-- **Infinite-variable affine space witness**: `Spec (MvPolynomial ℕ ℤ)` is nonempty and
Oka-coherent, yet fails to be locally Noetherian. -/
theorem spec_mvPolynomial_nat_int_okaCoherent_not_locallyNoetherian :
    Nonempty (Spec (CommRingCat.of (MvPolynomial ℕ ℤ))) ∧
      (Spec (CommRingCat.of (MvPolynomial ℕ ℤ))).IsOkaCoherent ∧
      ¬ IsLocallyNoetherian (Spec (CommRingCat.of (MvPolynomial ℕ ℤ))) := by
  obtain ⟨hcoh, hnotNoeth⟩ := TauCeti.isCoherentRing_mvPolynomial_nat_int_and_not_noetherian
  refine ⟨inferInstance, (spec_of_isOkaCoherent_iff (MvPolynomial ℕ ℤ)).mpr hcoh, fun hLN ↦ ?_⟩
  have : IsNoetherianRing Γ(Spec (CommRingCat.of (MvPolynomial ℕ ℤ)), ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  exact hnotNoeth (isNoetherianRing_of_ringEquiv _
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ℕ ℤ))).commRingCatIsoToRingEquiv)

/-- **Square-zero extension non-Oka-coherent witness**: `Spec (TrivSqZeroExt ℤ (ℕ →₀ ℤ))` is
nonempty and fails to be Oka-coherent; its structure sheaf `𝟙_` is finitely presented and finite
locally free yet not coherent. -/
theorem spec_trivSqZeroExt_int_finsupp_nat_not_isOkaCoherent_witness :
    let X : Scheme.{0} := Spec (CommRingCat.of (TrivSqZeroExt ℤ (ℕ →₀ ℤ)))
    Nonempty X ∧
      ¬ X.IsOkaCoherent ∧
      (𝟙_ X.Modules).IsFinitePresentation ∧
      Modules.isFiniteLocallyFree X (𝟙_ X.Modules) ∧
      ¬ (𝟙_ X.Modules).IsCoherent := by
  intro X
  have hNontriv : Nontrivial (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) :=
    ⟨TrivSqZeroExt.inl 0, TrivSqZeroExt.inl 1, fun h ↦ by
      have h01 : (0 : ℤ) = 1 := congrArg TrivSqZeroExt.fst h
      omega⟩
  have hNotOka : ¬ X.IsOkaCoherent := by
    rw [spec_of_isOkaCoherent_iff (TrivSqZeroExt ℤ (ℕ →₀ ℤ))]
    exact TauCeti.not_isCoherentRing_trivSqZeroExt_int_finsupp_nat
  have hFLF : Modules.isFiniteLocallyFree X (𝟙_ X.Modules) :=
    @ObjectProperty.prop_unit X.Modules _ (Modules.instMonoidalCategory X)
      (Modules.isFiniteLocallyFree X) (Modules.isMonoidal_isFiniteLocallyFree X).toContainsUnit
  exact ⟨inferInstance, hNotOka, hFLF.2, hFLF, fun hCoh ↦ hNotOka ((isOkaCoherent_iff X).mpr hCoh)⟩

/-- **Infinite free sheaf witness**: over any nontrivial commutative ring `R`, the quasi-coherent
sheaf `tilde (ℕ →₀ R)` on `Spec R` fails to be of finite type, and therefore fails to be of finite
presentation or coherent. -/
theorem Modules.tilde_finsupp_nat_quasicoherent_not_isFiniteType (R : Type u) [CommRing R]
    [Nontrivial R] :
    let F : (Spec (CommRingCat.of R)).Modules :=
      tilde (ModuleCat.of (CommRingCat.of R) (ℕ →₀ R))
    F.IsQuasicoherent ∧ ¬ F.IsFiniteType ∧ ¬ F.IsFinitePresentation ∧ ¬ F.IsCoherent := by
  intro F
  have hNotFin : ¬ Module.Finite R (ℕ →₀ R) := by
    rintro ⟨s, hs⟩
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (s.biUnion Finsupp.support)
    have hvan : ∀ v ∈ (s : Set (ℕ →₀ R)),
        (FunLike.evalLinearMap R (ℕ →₀ R) i) v = 0 := fun v hv ↦ by
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hne⟩)
    have hker : (⊤ : Submodule R (ℕ →₀ R)) ≤
        LinearMap.ker (FunLike.evalLinearMap R (ℕ →₀ R) i) := by
      rw [← hs, Submodule.span_le]
      exact hvan
    have h10 : (1 : R) = 0 := by
      have hmem : Finsupp.single i (1 : R) ∈ (⊤ : Submodule R (ℕ →₀ R)) := Submodule.mem_top
      simpa using LinearMap.mem_ker.mp (hker hmem)
    exact one_ne_zero h10
  have hNotFT : ¬ F.IsFiniteType := by
    rw [ModuleCat.isFiniteType_tilde_iff]
    exact hNotFin
  refine ⟨inferInstance, hNotFT, fun hFP ↦ ?_, fun hCoh ↦ hNotFT hCoh.toIsFiniteType⟩
  exact hNotFT (@SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ F hFP)

end SeparationWitnesses

end AlgebraicGeometry.Scheme
