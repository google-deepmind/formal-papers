module

public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace

import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Affine
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.DominantPart
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Proper–Quasi-Affine Collapse, Finite-Scheme Rigidity, and Punctured Affine Models

Global regular functions on a connected reduced scheme universally closed over a field `K` form a
field (`AlgebraicGeometry.Scheme.isField_globalSections_of_isReduced_of_connectedSpace`). Combined
with naturality of `X.toSpecΓ` and open-immersion injectivity for quasi-affine targets, this forces
every `K`-morphism from a connected reduced universally closed `K`-scheme into a quasi-affine
`K`-scheme to contract `X` to a single closed point and factor scheme-theoretically through its
residue-field spectrum. Consequently, a `K`-scheme is proper and quasi-affine if and only if it is
finite over `Spec K`, and every integral locally-finite-type `K`-scheme that is proper and
quasi-affine collapses to dimension zero. Relative affine spaces `𝔸^n_K` and punctured affine spaces
`𝔸^n_K \ {0}` (equipped with algebraic Hartogs global-section bijectivity in dimension `n ≥ 2`)
furnish concrete separation models distinguishing proper, affine, and quasi-affine `K`-schemes
across dimensions `0`, `1`, and `≥ 2`.

## Main declarations

* `Scheme.subsingleton_range_of_universallyClosed_of_isQuasiAffine`,
  `Scheme.existsUnique_range_eq_singleton_and_lift_fromSpecResidueField`,
  `Scheme.existsUnique_range_eq_singleton_and_lift_fromSpecResidueField_over`,
  `Scheme.comp_section_comp_eq_of_universallyClosed_of_isQuasiAffine`,
  `Scheme.existsUnique_algHom_specMap_eq_of_universallyClosed`,
  `Scheme.existsUnique_const_homOfVector_eq_of_universallyClosed`:
  constancy, residue-field factorization, `K`-point factorization, and `Spec A` / `𝔸(ι; Spec K)`
  specializations.
* `Scheme.isIso_toSpecΓ_of_universallyClosed_of_isQuasiAffine`,
  `Scheme.isIso_toSpecΓ_of_isProper_of_isQuasiAffine`,
  `Scheme.isAffine_of_isProper_of_isQuasiAffine`,
  `Scheme.tfae_isProper_isQuasiAffine_isFinite`, `Scheme.isProper_and_isQuasiAffine_iff_isFinite`,
  `Scheme.isProper_and_isAffine_iff_isFinite`:
  equivalence of proper quasi-affine, proper affine, and finite morphisms into affine schemes.
* `Scheme.tfae_isProper_isQuasiAffine_zero_dim`,
  `Scheme.isProper_and_isQuasiAffine_iff_trdeg_toNat_eq_zero`,
  `Scheme.isProper_and_isQuasiAffine_iff_topologicalKrullDim_eq_zero`,
  `Scheme.isProper_and_isQuasiAffine_iff_subsingleton`,
  `Scheme.not_isQuasiAffine_of_isProper_of_topologicalKrullDim_pos`:
  zero-dimensional collapse and positive-dimension proper–quasi-affine obstruction.
* `Spec.mvPolynomialIsoAffineSpace`, `Spec.smoothOfRelativeDimension_mvPolynomial`,
  `Spec.geometricallyIntegral_mvPolynomial`, `Spec.topologicalKrullDim_mvPolynomial`,
  `Spec.varietyDim_mvPolynomial`, `Spec.isProper_mvPolynomial_iff`,
  `AffineSpace.topologicalKrullDim_fin`, `AffineSpace.varietyDim_fin`,
  `AffineSpace.isProper_fin_iff`:
  separation invariants on `Spec (MvPolynomial (Fin n) K)` and `𝔸(ULift (Fin n); Spec K)`.
* `PuncturedAffineSpace.nontrivial_left`, `PuncturedAffineSpace.isIntegral_left`,
  `PuncturedAffineSpace.isQuasiAffine_left`, `PuncturedAffineSpace.smoothOfRelativeDimension_hom`,
  `PuncturedAffineSpace.geometricallyIntegral_hom`, `PuncturedAffineSpace.topologicalKrullDim_left`,
  `PuncturedAffineSpace.varietyDim_left`, `PuncturedAffineSpace.not_isProper_hom`,
  `PuncturedAffineSpace.bijective_presheaf_map_leTop_of_two_le`,
  `PuncturedAffineSpace.isIso_toAffineSpace_appTop_of_two_le`,
  `PuncturedAffineSpace.not_isAffine_left_of_two_le`, `PuncturedAffineSpace.isAffine_left_fin_one`:
  punctured affine space models, Hartogs global-section rigidity, non-affineness for `n ≥ 2`, and
  affineness for `n = 1`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry
namespace Scheme
/-! ### Part 1: Proper-to-quasi-affine constancy and residue-field factorization -/

section ConstancyExplicit
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- Any morphism `φ : X ⟶ Y` from a reduced connected scheme universally closed over `K` into a
quasi-affine scheme `Y` has subsingleton set-theoretic range. -/
theorem subsingleton_range_of_universallyClosed_of_isQuasiAffine
    [IsReduced X] [ConnectedSpace X] (fX : X ⟶ Spec (.of K)) [UniversallyClosed fX]
    [Y.IsQuasiAffine] (φ : X ⟶ Y) :
    (Set.range φ).Subsingleton := by
  let _ : X.Over (Spec (.of K)) := ⟨fX⟩
  have : UniversallyClosed (X ↘ Spec (.of K)) := ‹UniversallyClosed fX›
  have hField : IsField Γ(X, ⊤) := X.isField_globalSections_of_isReduced_of_connectedSpace K
  let _ : Field Γ(X, ⊤) := hField.toField
  have : Subsingleton (Spec Γ(X, ⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(X, ⊤)))
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  apply Y.toSpecΓ.isOpenEmbedding.injective
  have hnat := congrArg (fun m : X ⟶ Spec Γ(Y, ⊤) ↦ (m : X → Spec Γ(Y, ⊤)))
    (Scheme.toSpecΓ_naturality φ)
  have h₁ := congrFun hnat x₁; have h₂ := congrFun hnat x₂
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at h₁ h₂
  rw [h₁, h₂, Subsingleton.elim (X.toSpecΓ x₁) (X.toSpecΓ x₂)]

/-- Any `K`-morphism `φ : X ⟶ Y` (`φ ≫ fY = fX`) from a scheme universally closed over `Spec K` into
a quasi-affine scheme `Y` over `Spec K` is universally closed. -/
theorem universallyClosed_of_universallyClosed_of_isQuasiAffine
    (fX : X ⟶ Spec (.of K)) [UniversallyClosed fX] [Y.IsQuasiAffine]
    (fY : Y ⟶ Spec (.of K)) {φ : X ⟶ Y} (hφ : φ ≫ fY = fX) :
    UniversallyClosed φ := by
  have : UniversallyClosed (φ ≫ fY) := hφ.symm ▸ ‹UniversallyClosed fX›
  exact UniversallyClosed.of_comp_of_isSeparated φ fY

/-- If `X` is reduced and `φ : X ⟶ Y` maps `X` into a closed point `y₀ ∈ Y`, then `φ` factors
uniquely through the closed immersion `Y.fromSpecResidueField y₀ : Spec κ(y₀) ⟶ Y`. -/
theorem existsUnique_lift_fromSpecResidueField_of_range_subset
    [IsReduced X] {φ : X ⟶ Y} {y₀ : Y} (hy₀ : IsClosed {y₀}) (hφ : Set.range φ ⊆ {y₀}) :
    ∃! g : X ⟶ Spec (Y.residueField y₀), g ≫ Y.fromSpecResidueField y₀ = φ := by
  have : IsClosedImmersion (Y.fromSpecResidueField y₀) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy₀
  have hker : (Y.fromSpecResidueField y₀).ker ≤ φ.ker := by
    rw [← Scheme.IdealSheafData.map_bot φ, ← X.nilradical_eq_bot,
      ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal, Closeds.closure_le]
    have hsupp : φ '' (⊤ : Closeds X) ⊆ {y₀} := by rwa [Closeds.coe_top, Set.image_univ]
    exact hsupp.trans ((Scheme.range_fromSpecResidueField y₀).symm.subset.trans
      (Y.fromSpecResidueField y₀).range_subset_ker_support)
  refine ⟨IsClosedImmersion.lift (Y.fromSpecResidueField y₀) φ hker,
    IsClosedImmersion.lift_fac _ _ _, fun g hg ↦ ?_⟩
  rw [← cancel_mono (Y.fromSpecResidueField y₀), hg, IsClosedImmersion.lift_fac]

/-- **Proper-to-quasi-affine constancy and residue-field factorization** (explicit morphism form):
`φ` has a unique closed image point `y₀ ∈ Y` and factors uniquely through `Spec κ(y₀) ⟶ Y`. -/
theorem existsUnique_range_eq_singleton_and_lift_fromSpecResidueField
    [IsReduced X] [ConnectedSpace X] (fX : X ⟶ Spec (.of K)) [UniversallyClosed fX]
    [Y.IsQuasiAffine] (fY : Y ⟶ Spec (.of K)) (φ : X ⟶ Y) (hφ : φ ≫ fY = fX) :
    ∃! y₀ : Y, Set.range φ = {y₀} ∧ IsClosed {y₀} ∧
      ∃! g : X ⟶ Spec (Y.residueField y₀), g ≫ Y.fromSpecResidueField y₀ = φ := by
  have hsub := subsingleton_range_of_universallyClosed_of_isQuasiAffine fX φ
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hrange : Set.range φ = {φ x₀} := hsub.eq_singleton_of_mem ⟨x₀, rfl⟩
  have : UniversallyClosed φ :=
    universallyClosed_of_universallyClosed_of_isQuasiAffine fX fY hφ
  have hclosed : IsClosed {φ x₀} := hrange ▸ φ.isClosedMap.isClosed_range
  refine ⟨φ x₀, ⟨hrange, hclosed,
    existsUnique_lift_fromSpecResidueField_of_range_subset hclosed hrange.subset⟩,
    fun y ⟨hy, _, _⟩ ↦ Set.singleton_eq_singleton_iff.mp (hy.symm.trans hrange)⟩

/-- If `X` is a connected reduced scheme universally closed over `K` with a `K`-rational point
`σ : Spec K ⟶ X` (`σ ≫ fX = 𝟙 (Spec K)`), then every `K`-morphism `φ : X ⟶ Y` into a quasi-affine
`K`-scheme `Y` equals `fX ≫ (σ ≫ φ)`. -/
theorem comp_section_comp_eq_of_universallyClosed_of_isQuasiAffine
    [IsReduced X] [ConnectedSpace X] (fX : X ⟶ Spec (.of K)) [UniversallyClosed fX]
    [Y.IsQuasiAffine] (fY : Y ⟶ Spec (.of K)) (φ : X ⟶ Y) (hφ : φ ≫ fY = fX)
    (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ fX = 𝟙 (Spec (.of K))) :
    fX ≫ (σ ≫ φ) = φ := by
  obtain ⟨y₀, ⟨_, _, g, hg, _⟩, _⟩ :=
    existsUnique_range_eq_singleton_and_lift_fromSpecResidueField fX fY φ hφ
  let p : Spec (Y.residueField y₀) ⟶ Spec (.of K) := Y.fromSpecResidueField y₀ ≫ fY
  let s : Spec (.of K) ⟶ Spec (Y.residueField y₀) := σ ≫ g
  have hsp : s ≫ p = 𝟙 (Spec (.of K)) := by
    simp only [s, p, Category.assoc]
    rw [← Category.assoc g, hg, hφ, hσ]
  obtain ⟨α, hα⟩ := Spec.map_surjective p
  obtain ⟨β, hβ⟩ := Spec.map_surjective s
  have hβα : α ≫ β = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hα, hβ, hsp, Spec.map_id]
  have hαβ : β ≫ α = 𝟙 (Y.residueField y₀) := CommRingCat.hom_ext <| RingHom.ext fun z ↦
    β.hom.injective <| by simpa using congr($hβα (β.hom z))
  have hps : p ≫ s = 𝟙 (Spec (Y.residueField y₀)) := by
    rw [← hα, ← hβ, ← Spec.map_comp, hαβ, Spec.map_id]
  have hgp : g ≫ p = fX := by simp only [p, ← Category.assoc, hg, hφ]
  calc fX ≫ (σ ≫ φ) = (g ≫ p) ≫ (σ ≫ (g ≫ Y.fromSpecResidueField y₀)) := by rw [hgp, hg]
    _ = g ≫ (p ≫ s) ≫ Y.fromSpecResidueField y₀ := by simp only [s, Category.assoc]
    _ = φ := by rw [hps, Category.id_comp, hg]

end ConstancyExplicit

section ConstancyOver
variable (K : Type u) [Field K] {X Y : Scheme.{u}} [OverClass X (Spec (.of K))]
  [IsReduced X] [ConnectedSpace X] [UniversallyClosed (X ↘ Spec (.of K))]
  [OverClass Y (Spec (.of K))] [Y.IsQuasiAffine]

/-- **Unique singleton range into a quasi-affine `K`-scheme** (`Scheme.Over` form). -/
theorem existsUnique_range_eq_singleton_over (φ : X ⟶ Y) [φ.IsOver (Spec (.of K))] :
    ∃! y₀ : Y, Set.range φ = {y₀} := by
  obtain ⟨y₀, ⟨hy₀, hcl, hlift⟩, huniq⟩ :=
    existsUnique_range_eq_singleton_and_lift_fromSpecResidueField
      (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) φ HomIsOver.comp_over
  refine ⟨y₀, hy₀, fun y hy ↦ huniq y ?_⟩
  obtain rfl : y = y₀ := Set.singleton_eq_singleton_iff.mp (hy.symm.trans hy₀)
  exact ⟨hy₀, hcl, hlift⟩

/-- **Proper-to-quasi-affine constancy and residue-field factorization** (`Scheme.Over` form). -/
theorem existsUnique_range_eq_singleton_and_lift_fromSpecResidueField_over
    (φ : X ⟶ Y) [φ.IsOver (Spec (.of K))] :
    ∃! y₀ : Y, Set.range φ = {y₀} ∧ IsClosed {y₀} ∧
      ∃! g : X ⟶ Spec (Y.residueField y₀), g ≫ Y.fromSpecResidueField y₀ = φ :=
  existsUnique_range_eq_singleton_and_lift_fromSpecResidueField
    (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) φ HomIsOver.comp_over

/-- **Scheme-theoretic residue-field factorization** (`Scheme.Over` form): `φ` contracts `X` to a
closed point `y₀ ∈ Y` and factors through `Y.fromSpecResidueField y₀`. -/
theorem exists_fromSpecResidueField_comp_eq_over (φ : X ⟶ Y) [φ.IsOver (Spec (.of K))] :
    ∃ y₀ : Y, IsClosed {y₀} ∧ Set.range φ = {y₀} ∧
      ∃ g : X ⟶ Spec (Y.residueField y₀), g ≫ Y.fromSpecResidueField y₀ = φ := by
  obtain ⟨y₀, ⟨hrange, hclosed, g, hg, _⟩, _⟩ :=
    existsUnique_range_eq_singleton_and_lift_fromSpecResidueField_over K φ
  exact ⟨y₀, hclosed, hrange, g, hg⟩

variable {K}

/-- When `X` admits a `K`-rational point `σ`, every `K`-morphism `φ : X ⟶ Y` into a quasi-affine
`K`-scheme factors through the `K`-point `σ ≫ φ : Spec K ⟶ Y`. -/
theorem over_comp_section_comp_eq_of_universallyClosed_of_isQuasiAffine
    (φ : X ⟶ Y) [φ.IsOver (Spec (.of K))]
    (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    (X ↘ Spec (.of K)) ≫ (σ ≫ φ) = φ :=
  comp_section_comp_eq_of_universallyClosed_of_isQuasiAffine
    (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) φ HomIsOver.comp_over σ hσ

end ConstancyOver

section ConstancySpecializations
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [IsReduced X] [ConnectedSpace X] [UniversallyClosed (X ↘ Spec (.of K))]

/-- **Specialization to affine `K`-schemes `Spec A` with a `K`-rational point on `X`**: every
`K`-morphism `φ : X ⟶ Spec A` is induced by a unique `K`-algebra homomorphism `ψ : A →ₐ[K] K`. -/
theorem existsUnique_algHom_specMap_eq_of_universallyClosed
    {A : Type u} [CommRing A] [Algebra K A]
    (φ : X ⟶ Spec (.of A)) [φ.IsOver (Spec (.of K))]
    (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    ∃! ψ : A →ₐ[K] K,
      (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) = φ := by
  have hσOver : (σ ≫ φ).IsOver (Spec (.of K)) := by
    rw [Scheme.Hom.isOver_iff, Category.assoc,
      HomIsOver.comp_over (f := φ) (S := Spec (.of K)), hσ, specOverSpec_over]
    exact (Spec.map_id _).symm
  let τ : {f : Spec (.of K) ⟶ Spec (.of A) // f.IsOver (Spec (.of K))} := ⟨σ ≫ φ, hσOver⟩
  refine ⟨TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom τ, ?_, fun ψ hψ ↦ ?_⟩
  · simpa only [AlgHom.toRingHom_eq_coe,
      TauCeti.AlgebraicGeometry.spec_map_specOverHomEquivAlgHom] using
      over_comp_section_comp_eq_of_universallyClosed_of_isQuasiAffine φ σ hσ
  · apply (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom
      (R := K) (A := A) (B := K)).symm.injective
    apply Subtype.ext
    rw [TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply, Equiv.symm_apply_apply]
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) = σ ≫ φ
    calc Spec.map (CommRingCat.ofHom ψ.toRingHom)
        = (σ ≫ (X ↘ Spec (.of K))) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) := by
          rw [hσ, Category.id_comp]
      _ = σ ≫ φ := by rw [Category.assoc, hψ]

/-- **Specialization to relative affine spaces `𝔸(ι; Spec K)` with a `K`-rational point on `X`**:
every `K`-morphism `φ : X ⟶ 𝔸(ι; Spec K)` is given by a unique constant vector `c : ι → K`. -/
theorem existsUnique_const_homOfVector_eq_of_universallyClosed
    {ι : Type u} (φ : X ⟶ 𝔸(ι; Spec (.of K))) [φ.IsOver (Spec (.of K))]
    (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    ∃! c : ι → K,
      AffineSpace.homOfVector (X ↘ Spec (.of K))
        (fun i ↦ (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (c i))) = φ := by
  have hfac := over_comp_section_comp_eq_of_universallyClosed_of_isQuasiAffine φ σ hσ
  let c₀ : ι → K := fun i ↦
    (Scheme.ΓSpecIso (.of K)).hom ((σ ≫ φ).appTop (AffineSpace.coord (Spec (.of K)) i))
  have hpt : σ ≫ φ = AffineSpace.homOfVector (𝟙 (Spec (.of K)))
      (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (c₀ i)) := by
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc,
        HomIsOver.comp_over (f := φ) (S := Spec (.of K)), hσ]
    · intro i; simp [c₀]
  refine ⟨c₀, ?_, fun c hc ↦ funext fun i ↦ ?_⟩
  · rw [← hfac, hpt, AffineSpace.comp_homOfVector, Category.comp_id]; rfl
  · have hcomp : σ ≫ AffineSpace.homOfVector (X ↘ Spec (.of K))
        (fun j ↦ (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (c j))) = σ ≫ φ :=
      congrArg (σ ≫ ·) hc
    rw [AffineSpace.comp_homOfVector, hσ] at hcomp
    have hval := congrArg (fun m : Spec (.of K) ⟶ 𝔸(ι; Spec (.of K)) ↦
      m.appTop (AffineSpace.coord (Spec (.of K)) i)) hcomp
    rw [AffineSpace.homOfVector_appTop_coord] at hval
    dsimp only [Function.comp_apply] at hval
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop,
      CommRingCat.id_apply] at hval
    simpa only [Iso.inv_hom_id_apply] using congrArg (Scheme.ΓSpecIso (.of K)).hom hval

end ConstancySpecializations

/-! ### Part 2: Equivalence of proper quasi-affine and finite `K`-schemes -/

section ProperQuasiAffineFinite
variable {X Z : Scheme.{u}}

/-- **Affinization isomorphism under universal closedness**: if `X` is quasi-affine and `f : X ⟶ Z`
is universally closed into an affine scheme `Z`, then `X.toSpecΓ` is an isomorphism. -/
theorem isIso_toSpecΓ_of_universallyClosed_of_isQuasiAffine
    [IsAffine Z] (f : X ⟶ Z) [UniversallyClosed f] [X.IsQuasiAffine] :
    IsIso X.toSpecΓ := by
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]; infer_instance
  have : UniversallyClosed X.toSpecΓ :=
    UniversallyClosed.of_comp_of_isSeparated X.toSpecΓ (Spec.map f.appTop)
  have : Surjective X.toSpecΓ := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    rw [← X.toSpecΓ.isClosedMap.isClosed_range.closure_eq, X.toSpecΓ.denseRange.closure_eq]
  have hopen : X.toSpecΓ.opensRange = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x ↦ X.toSpecΓ.surjective x)
  exact isIso_of_isOpenImmersion_of_opensRange_eq_top X.toSpecΓ hopen

/-- If `f : X ⟶ Z` is universally closed with `Z` affine and `X` quasi-affine, `X` is affine. -/
theorem isAffine_of_universallyClosed_of_isQuasiAffine
    [IsAffine Z] (f : X ⟶ Z) [UniversallyClosed f] [X.IsQuasiAffine] :
    IsAffine X :=
  have := isIso_toSpecΓ_of_universallyClosed_of_isQuasiAffine f
  .of_isIso X.toSpecΓ

/-- If `f : X ⟶ Z` is proper into affine `Z` and `X` is quasi-affine, `IsIso X.toSpecΓ`. -/
theorem isIso_toSpecΓ_of_isProper_of_isQuasiAffine [IsAffine Z] (f : X ⟶ Z) [IsProper f]
    [X.IsQuasiAffine] : IsIso X.toSpecΓ :=
  isIso_toSpecΓ_of_universallyClosed_of_isQuasiAffine f

/-- If `f : X ⟶ Z` is proper into an affine scheme `Z` and `X` is quasi-affine, `X` is affine. -/
theorem isAffine_of_isProper_of_isQuasiAffine [IsAffine Z] (f : X ⟶ Z) [IsProper f]
    [X.IsQuasiAffine] : IsAffine X :=
  isAffine_of_universallyClosed_of_isQuasiAffine f

/-- For any morphism `f : X ⟶ Z` into an affine scheme `Z` (such as `Z = Spec K`), `f` is proper
with quasi-affine source iff `f` is proper with affine source iff `f` is finite. -/
theorem tfae_isProper_isQuasiAffine_isFinite [IsAffine Z] (f : X ⟶ Z) :
    List.TFAE [IsProper f ∧ X.IsQuasiAffine, IsProper f ∧ IsAffine X, IsFinite f] := by
  tfae_have 1 → 2 := fun ⟨hP, _⟩ ↦ ⟨hP, isAffine_of_isProper_of_isQuasiAffine f⟩
  tfae_have 2 → 3 := fun ⟨hP, _⟩ ↦ IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hP, inferInstance⟩
  tfae_have 3 → 1 := fun _ ↦ have := isAffine_of_isAffineHom f; ⟨inferInstance, inferInstance⟩
  tfae_finish

/-- `f : X ⟶ Z` into an affine scheme is proper with quasi-affine source iff `IsFinite f`. -/
@[simp]
theorem isProper_and_isQuasiAffine_iff_isFinite [IsAffine Z] (f : X ⟶ Z) :
    IsProper f ∧ X.IsQuasiAffine ↔ IsFinite f :=
  (tfae_isProper_isQuasiAffine_isFinite f).out 1 3

/-- A morphism `f : X ⟶ Z` into an affine scheme is proper with affine source iff `IsFinite f`. -/
@[simp]
theorem isProper_and_isAffine_iff_isFinite [IsAffine Z] (f : X ⟶ Z) :
    IsProper f ∧ IsAffine X ↔ IsFinite f :=
  (tfae_isProper_isQuasiAffine_isFinite f).out 2 3

end ProperQuasiAffineFinite

/-! ### Part 3: Zero-dimensional collapse of proper quasi-affine integral finite-type `K`-schemes -/

section ZeroDimProperSections
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- When `X` is proper and quasi-affine over `Spec K`, `baseRingToGlobalSections K X` is finite. -/
theorem finite_baseRingToGlobalSections_of_isProper_of_isQuasiAffine
    [IsProper (X ↘ Spec (.of K))] [X.IsQuasiAffine] :
    (Scheme.Modules.baseRingToGlobalSections K X).Finite := by
  have : IsFinite (X ↘ Spec (.of K)) :=
    (isProper_and_isQuasiAffine_iff_isFinite (X ↘ Spec (.of K))).mp ⟨inferInstance, inferInstance⟩
  let _ : Algebra K Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections K X).toAlgebra
  rw [show Scheme.Modules.baseRingToGlobalSections K X = algebraMap K Γ(X, ⊤) from rfl,
    RingHom.finite_algebraMap]
  exact Scheme.Hom.moduleFinite_appTop (X ↘ Spec (.of K))
    (RingHom.ext (Scheme.Modules.baseRingToGlobalSections_apply K X))

/-- `Module.Finite K Γ(X, ⊤)` when `X` is proper and quasi-affine over `Spec K`. -/
theorem moduleFinite_globalSections_of_isProper_of_isQuasiAffine
    [IsProper (X ↘ Spec (.of K))] [X.IsQuasiAffine] [Algebra K Γ(X, ⊤)]
    (hAlg : algebraMap K Γ(X, ⊤) = Scheme.Modules.baseRingToGlobalSections K X) :
    Module.Finite K Γ(X, ⊤) := by
  rw [← RingHom.finite_algebraMap, hAlg]
  exact finite_baseRingToGlobalSections_of_isProper_of_isQuasiAffine K

/-- When an integral `K`-scheme `X` is proper and quasi-affine over `Spec K`, its global sections
ring `Γ(X, ⊤)` is a field finite over `K` and `X.toSpecΓ` is an isomorphism. -/
theorem isField_and_finite_globalSections_of_isProper_of_isQuasiAffine [IsIntegral X]
    [IsProper (X ↘ Spec (.of K))] [X.IsQuasiAffine] :
    IsField Γ(X, ⊤) ∧ (Scheme.Modules.baseRingToGlobalSections K X).Finite ∧ IsIso X.toSpecΓ :=
  ⟨isField_of_universallyClosed K (X ↘ Spec (.of K)),
    finite_baseRingToGlobalSections_of_isProper_of_isQuasiAffine K,
    isIso_toSpecΓ_of_isProper_of_isQuasiAffine (X ↘ Spec (.of K))⟩

end ZeroDimProperSections

section ZeroDimCollapse
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
  [LocallyOfFiniteType (X ↘ Spec (.of K))]

/-- Vanishing of `(Algebra.trdeg K X.functionField).toNat` is equivalent to
`Algebra.trdeg K X.functionField = 0`. -/
theorem trdeg_functionField_toNat_eq_zero_iff :
    (Algebra.trdeg K X.functionField).toNat = 0 ↔ Algebra.trdeg K X.functionField = 0 :=
  ⟨fun h ↦ (Cardinal.toNat_eq_zero.mp h).resolve_right (trdeg_functionField_lt_aleph0 K).not_ge,
    fun h ↦ by simp [h]⟩

/-- Any integral scheme locally of finite type over `K` whose underlying space is a subsingleton is
finite over `Spec K` (deducing separatedness and quasi-compactness automatically). -/
theorem isFinite_of_subsingleton (hsub : Subsingleton X) :
    IsFinite (X ↘ Spec (.of K)) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  have : Nonempty U := ⟨⟨x₀, hxU⟩⟩
  let φ : K →+* Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom
  let _ : Algebra K Γ(X, U) := φ.toAlgebra
  have : Algebra.FiniteType K Γ(X, U) :=
    (X ↘ Spec (.of K)).finiteType_ΓSpecIso_inv_comp_appLE hU
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : Surjective hU.fromSpec := ⟨fun x ↦ hU.range_fromSpec.ge (Subsingleton.elim x x₀ ▸ hxU)⟩
  have hop : hU.fromSpec.opensRange = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x ↦ hU.fromSpec.surjective x)
  have : IsIso hU.fromSpec := isIso_of_isOpenImmersion_of_opensRange_eq_top _ hop
  have : Subsingleton (PrimeSpectrum Γ(X, U)) :=
    hU.fromSpec.isOpenEmbedding.injective.subsingleton
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, U)
  have hmb : m = ⊥ := congrArg PrimeSpectrum.asIdeal
    (Subsingleton.elim (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(X, U)) ⟨⊥, inferInstance⟩)
  have : (⊥ : Ideal Γ(X, U)).IsMaximal := hmb ▸ hm
  let _ : Field (Γ(X, U) ⧸ (⊥ : Ideal Γ(X, U))) := Ideal.Quotient.field ⊥
  let _ : Field Γ(X, U) :=
    ((RingEquiv.quotientBot Γ(X, U)).symm.toMulEquiv.isField
      (Field.toIsField (Γ(X, U) ⧸ (⊥ : Ideal Γ(X, U))))).toField
  have hfinMod : Module.Finite K Γ(X, U) := finite_of_finite_type_of_isJacobsonRing K Γ(X, U)
  have hfinSpec : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U)))) :=
    (IsFinite.SpecMap_iff (f := CommRingCat.ofHom (algebraMap K Γ(X, U)))).mpr
      (RingHom.finite_algebraMap.mpr hfinMod)
  have hover : hU.fromSpec ≫ (X ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) := by
    rw [IsAffineOpen.fromSpec_comp_eq_SpecMap (X ↘ Spec (.of K)) hU,
      RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  rw [← hover] at hfinSpec
  exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite hU.fromSpec _).mp hfinSpec

/-- **Zero-dimensional collapse of proper quasi-affine integral locally-finite-type `K`-schemes**:
seven-way `List.TFAE` equivalence between properness + quasi-affineness, properness + affineness,
finiteness over `Spec K`, vanishing transcendence degree, vanishing Krull dimension, and
`Subsingleton X`. -/
theorem tfae_isProper_isQuasiAffine_zero_dim :
    List.TFAE [IsProper (X ↘ Spec (.of K)) ∧ X.IsQuasiAffine,
      IsProper (X ↘ Spec (.of K)) ∧ IsAffine X, IsFinite (X ↘ Spec (.of K)),
      (Algebra.trdeg K X.functionField).toNat = 0, Algebra.trdeg K X.functionField = 0,
      topologicalKrullDim X = 0, Subsingleton X] := by
  tfae_have 1 ↔ 3 := isProper_and_isQuasiAffine_iff_isFinite (X ↘ Spec (.of K))
  tfae_have 2 ↔ 3 := isProper_and_isAffine_iff_isFinite (X ↘ Spec (.of K))
  tfae_have 4 ↔ 5 := trdeg_functionField_toNat_eq_zero_iff K
  tfae_have 3 → 7 := fun _ ↦ by
    let _ : Field Γ(X, ⊤) := (isField_of_universallyClosed K (X ↘ Spec (.of K))).toField
    have := isAffine_of_isAffineHom (X ↘ Spec (.of K))
    have : Subsingleton (Spec Γ(X, ⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(X, ⊤)))
    exact X.isoSpec.hom.homeomorph.injective.subsingleton
  tfae_have 7 ↔ 6 := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.symm
  tfae_have 6 → 4 := fun hDim ↦ by
    exact_mod_cast (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
      (X := X)).symm.trans hDim
  tfae_have 4 → 6 := fun hTr ↦ by
    simp [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K, hTr]
  tfae_have 7 → 3 := isFinite_of_subsingleton K
  tfae_finish

variable {K}

/-- Properness and quasi-affineness over `K` iff `(Algebra.trdeg K X.functionField).toNat = 0`. -/
theorem isProper_and_isQuasiAffine_iff_trdeg_toNat_eq_zero :
    IsProper (X ↘ Spec (.of K)) ∧ X.IsQuasiAffine ↔ (Algebra.trdeg K X.functionField).toNat = 0 :=
  (tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 1 4

/-- Properness and quasi-affineness over `K` iff `topologicalKrullDim X = 0`. -/
theorem isProper_and_isQuasiAffine_iff_topologicalKrullDim_eq_zero :
    IsProper (X ↘ Spec (.of K)) ∧ X.IsQuasiAffine ↔ topologicalKrullDim X = 0 :=
  (tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 1 6

/-- Properness and quasi-affineness over `K` iff `Subsingleton X`. -/
theorem isProper_and_isQuasiAffine_iff_subsingleton :
    IsProper (X ↘ Spec (.of K)) ∧ X.IsQuasiAffine ↔ Subsingleton X :=
  (tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 1 7

/-- An integral locally-finite-type `K`-scheme with `[Nontrivial X]` cannot be both proper over `K`
and quasi-affine. -/
theorem not_isQuasiAffine_of_isProper_of_nontrivial [Nontrivial X]
    (hP : IsProper (X ↘ Spec (.of K))) : ¬ X.IsQuasiAffine := fun hQA ↦
  not_subsingleton X ((isProper_and_isQuasiAffine_iff_subsingleton (K := K)).mp ⟨hP, hQA⟩)

/-- An integral locally-finite-type `K`-scheme with `[Nontrivial X]` cannot be both proper over `K`
and affine. -/
theorem not_isAffine_of_isProper_of_nontrivial [Nontrivial X]
    (hP : IsProper (X ↘ Spec (.of K))) : ¬ IsAffine X := fun _ ↦
  not_isQuasiAffine_of_isProper_of_nontrivial (K := K) hP inferInstance

/-- No integral locally-finite-type `K`-scheme of positive Krull dimension is both proper over `K`
and quasi-affine. -/
theorem not_isQuasiAffine_of_isProper_of_topologicalKrullDim_pos
    (hdim : 0 < topologicalKrullDim X) (hP : IsProper (X ↘ Spec (.of K))) :
    ¬ X.IsQuasiAffine := fun hQA ↦
  hdim.ne' ((isProper_and_isQuasiAffine_iff_topologicalKrullDim_eq_zero (K := K)).mp ⟨hP, hQA⟩)

/-- No integral locally-finite-type `K`-scheme of positive Krull dimension is both proper over `K`
and affine. -/
theorem not_isAffine_of_isProper_of_topologicalKrullDim_pos
    (hdim : 0 < topologicalKrullDim X) (hP : IsProper (X ↘ Spec (.of K))) :
    ¬ IsAffine X := fun _ ↦
  not_isQuasiAffine_of_isProper_of_topologicalKrullDim_pos (K := K) hdim hP inferInstance

/-- No integral locally-finite-type `K`-scheme with `1 ≤ X.varietyDim K` is both proper over `K`
and quasi-affine. -/
theorem not_isQuasiAffine_of_isProper_of_one_le_varietyDim
    (hdim : 1 ≤ X.varietyDim K) (hP : IsProper (X ↘ Spec (.of K))) : ¬ X.IsQuasiAffine := fun hQA ↦
  (Nat.one_le_iff_ne_zero.mp hdim)
    ((isProper_and_isQuasiAffine_iff_trdeg_toNat_eq_zero (K := K)).mp ⟨hP, hQA⟩)

end ZeroDimCollapse

section VarietyZeroDimBridge

/-- Six-way variety-class formulation of zero-dimensional collapse on `[X.IsVarietyOver K]`. -/
theorem tfae_isProperVarietyOver_isQuasiAffineVarietyOver (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [hV : X.IsVarietyOver K] :
    have : IsIntegral X := hV.toIsIntegral
    List.TFAE [X.IsProperVarietyOver K ∧ X.IsQuasiAffineVarietyOver K,
      X.IsProperVarietyOver K ∧ X.IsAffineVarietyOver K,
      IsFinite (X ↘ Spec (.of K)), X.varietyDim K = 0,
      topologicalKrullDim X = 0, Subsingleton X] := by
  have : IsIntegral X := hV.toIsIntegral
  have h1 : (X.IsProperVarietyOver K ∧ X.IsQuasiAffineVarietyOver K) ↔
      (IsProper (X ↘ Spec (.of K)) ∧ X.IsQuasiAffine) := by
    rw [isProperVarietyOver_iff, isQuasiAffineVarietyOver_iff, and_iff_right hV, and_iff_right hV]
  have h2 : (X.IsProperVarietyOver K ∧ X.IsAffineVarietyOver K) ↔
      (IsProper (X ↘ Spec (.of K)) ∧ IsAffine X) := by
    rw [isProperVarietyOver_iff, isAffineVarietyOver_iff, and_iff_right hV, and_iff_right hV]
  have h4 : (X.varietyDim K = 0) ↔ ((Algebra.trdeg K X.functionField).toNat = 0) := Iff.rfl
  tfae_have 1 ↔ 3 := h1.trans ((tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 1 3)
  tfae_have 2 ↔ 3 := h2.trans ((tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 2 3)
  tfae_have 3 ↔ 4 := ((tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 3 4).trans h4.symm
  tfae_have 4 ↔ 5 := h4.trans ((tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 4 6)
  tfae_have 5 ↔ 6 := (tfae_isProper_isQuasiAffine_zero_dim K (X := X)).out 6 7
  tfae_finish

end VarietyZeroDimBridge
end Scheme

/-! ### Part 4(a): Separation invariants on polynomial spectra and relative affine spaces -/

namespace Spec
section AffineSpaceModel
variable (K : Type u) [Field K] (n : ℕ)

/-- Canonical isomorphism `Spec K[X₀, …, X_{n-1}] ≅ 𝔸(ULift (Fin n); Spec K)` compatible with the
structure morphisms over `Spec K`. -/
noncomputable def mvPolynomialIsoAffineSpace :
    Spec (.of (MvPolynomial (Fin n) K)) ≅ 𝔸(ULift.{u} (Fin n); Spec (.of K)) :=
  Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv K (Equiv.ulift (α := Fin n))).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of K)).symm

/-- Unfolded definition of `AlgebraicGeometry.Spec.mvPolynomialIsoAffineSpace`. -/
theorem mvPolynomialIsoAffineSpace_def :
    mvPolynomialIsoAffineSpace K n =
      Scheme.Spec.mapIso
          (MvPolynomial.renameEquiv K (Equiv.ulift (α := Fin n))).toRingEquiv.toCommRingCatIso.op ≪≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of K)).symm := rfl

/-- `(mvPolynomialIsoAffineSpace K n).hom` commutes with the structure morphisms over
`Spec (.of K)`. -/
@[simp, reassoc]
theorem mvPolynomialIsoAffineSpace_hom_over :
    (mvPolynomialIsoAffineSpace K n).hom ≫ (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K)) =
      (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) := by
  simp only [mvPolynomialIsoAffineSpace_def, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
    Scheme.Spec_map, Quiver.Hom.unop_op, Iso.symm_hom, Category.assoc,
    AffineSpace.SpecIso_inv_over, specOverSpec_over, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext <| RingHom.ext
    (MvPolynomial.renameEquiv K (Equiv.ulift (α := Fin n))).commutes

/-- `(mvPolynomialIsoAffineSpace K n).inv` commutes with the structure morphisms over
`Spec (.of K)`. -/
@[simp, reassoc]
theorem mvPolynomialIsoAffineSpace_inv_over :
    (mvPolynomialIsoAffineSpace K n).inv ≫
        (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) =
      (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K)) := by
  rw [Iso.inv_comp_eq, ← mvPolynomialIsoAffineSpace_hom_over]

/-- `Spec K[X₀, …, X_{n-1}]` is smooth of relative dimension `n` over `Spec K`. -/
instance smoothOfRelativeDimension_mvPolynomial :
    SmoothOfRelativeDimension n (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) := by
  rw [← mvPolynomialIsoAffineSpace_hom_over K n]
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + n)
      ((mvPolynomialIsoAffineSpace K n).hom ≫
        (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K))))

/-- `Spec K[X₀, …, X_{n-1}]` is smooth over `Spec K`. -/
instance smooth_mvPolynomial :
    Smooth (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) :=
  SmoothOfRelativeDimension.smooth n _

/-- `Spec K[X₀, …, X_{n-1}]` is geometrically irreducible over `Spec K`. -/
instance geometricallyIrreducible_mvPolynomial :
    GeometricallyIrreducible (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) := by
  rw [← mvPolynomialIsoAffineSpace_hom_over K n]
  infer_instance

/-- `Spec K[X₀, …, X_{n-1}]` is geometrically integral over `Spec K`. -/
instance geometricallyIntegral_mvPolynomial :
    GeometricallyIntegral (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) :=
  .of_geometricallyReduced_of_geometricallyIrreducible _

/-- The topological Krull dimension of `Spec K[X₀, …, X_{n-1}]` equals `n`. -/
@[simp]
theorem topologicalKrullDim_mvPolynomial :
    topologicalKrullDim (Spec (.of (MvPolynomial (Fin n) K))) = n :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K))

/-- The function-field transcendence degree of `Spec K[X₀, …, X_{n-1}]` over `K` equals `n`. -/
@[simp]
theorem toNat_trdeg_functionField_mvPolynomial :
    (Algebra.trdeg K (Spec (.of (MvPolynomial (Fin n) K))).functionField).toNat = n := by
  have h := (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
    (X := Spec (.of (MvPolynomial (Fin n) K)))).symm.trans (topologicalKrullDim_mvPolynomial K n)
  exact_mod_cast h

/-- Algebraic dimension of `Spec K[X₀, …, X_{n-1}]` over `K` equals `n`. -/
@[simp]
theorem varietyDim_mvPolynomial :
    (Spec (.of (MvPolynomial (Fin n) K))).varietyDim K = n :=
  toNat_trdeg_functionField_mvPolynomial K n

/-- `Spec K[X₀, …, X_{n-1}]` is a smooth variety over `K`. -/
instance instIsSmoothVarietyOverMvPolynomial :
    (Spec (.of (MvPolynomial (Fin n) K))).IsSmoothVarietyOver K :=
  have := (Scheme.instIsAffineVarietyOverSpec K (MvPolynomial (Fin n) K)).toIsVarietyOver
  ⟨⟩

/-- `Spec K[X₀, …, X_{n-1}]` is a geometrically integral variety over `K`. -/
instance instIsGeometricallyIntegralVarietyOverMvPolynomial :
    (Spec (.of (MvPolynomial (Fin n) K))).IsGeometricallyIntegralVarietyOver K :=
  have := (instIsSmoothVarietyOverMvPolynomial K n).toIsVarietyOver
  ⟨⟩

/-- `Spec K[X₀, …, X_{n-1}]` is proper over `Spec K` if and only if `n = 0`. -/
@[simp]
theorem isProper_mvPolynomial_iff :
    IsProper (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) ↔ n = 0 := by
  have hQA : (Spec (.of (MvPolynomial (Fin n) K))).IsQuasiAffine := inferInstance
  calc IsProper (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K))
      ↔ IsProper (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) ∧
          (Spec (.of (MvPolynomial (Fin n) K))).IsQuasiAffine := ⟨fun h ↦ ⟨h, hQA⟩, And.left⟩
    _ ↔ (Algebra.trdeg K (Spec (.of (MvPolynomial (Fin n) K))).functionField).toNat = 0 :=
        Scheme.isProper_and_isQuasiAffine_iff_trdeg_toNat_eq_zero
    _ ↔ n = 0 := by rw [toNat_trdeg_functionField_mvPolynomial]

/-- `Spec K[X₀, …, X_{n-1}]` is a proper variety over `K` if and only if `n = 0`. -/
theorem isProperVarietyOver_mvPolynomial_iff :
    (Spec (.of (MvPolynomial (Fin n) K))).IsProperVarietyOver K ↔ n = 0 := by
  rw [Scheme.isProperVarietyOver_iff_isIntegral_and_isProper,
    and_iff_right (inferInstance : IsIntegral (Spec (.of (MvPolynomial (Fin n) K)))),
    isProper_mvPolynomial_iff]

end AffineSpaceModel
end Spec

namespace AffineSpace
section RelativeAffineSpaceModel
variable (K : Type u) [Field K] (n : ℕ)

/-- Relative affine `n`-space `𝔸(ULift (Fin n); Spec K)` has topological Krull dimension `n`. -/
@[simp]
theorem topologicalKrullDim_fin :
    topologicalKrullDim 𝔸(ULift.{u} (Fin n); Spec (.of K)) = n :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K))

/-- `𝔸(ULift (Fin n); Spec K)` has function-field transcendence degree `n` over `K`. -/
@[simp]
theorem toNat_trdeg_functionField_fin :
    (Algebra.trdeg K 𝔸(ULift.{u} (Fin n); Spec (.of K)).functionField).toNat = n := by
  have h := (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
    (X := 𝔸(ULift.{u} (Fin n); Spec (.of K)))).symm.trans (topologicalKrullDim_fin K n)
  exact_mod_cast h

/-- Algebraic dimension of `𝔸(ULift (Fin n); Spec K)` over `K` equals `n`. -/
@[simp]
theorem varietyDim_fin :
    𝔸(ULift.{u} (Fin n); Spec (.of K)).varietyDim K = n :=
  toNat_trdeg_functionField_fin K n

/-- `𝔸(ULift (Fin n); Spec K)` is an affine variety over `K`. -/
instance instIsAffineVarietyOverFin :
    𝔸(ULift.{u} (Fin n); Spec (.of K)).IsAffineVarietyOver K := by
  have : (Spec.mvPolynomialIsoAffineSpace K n).hom.IsOver (Spec (.of K)) :=
    ⟨Spec.mvPolynomialIsoAffineSpace_hom_over K n⟩
  exact (Scheme.isAffineVarietyOver_iff_of_iso K (Spec.mvPolynomialIsoAffineSpace K n)).mp
    inferInstance

/-- `𝔸(ULift (Fin n); Spec K)` is a smooth variety over `K`. -/
instance instIsSmoothVarietyOverFin :
    𝔸(ULift.{u} (Fin n); Spec (.of K)).IsSmoothVarietyOver K :=
  have := (instIsAffineVarietyOverFin K n).toIsVarietyOver
  ⟨⟩

/-- `𝔸(ULift (Fin n); Spec K)` is a geometrically integral variety over `K`. -/
instance instIsGeometricallyIntegralVarietyOverFin :
    𝔸(ULift.{u} (Fin n); Spec (.of K)).IsGeometricallyIntegralVarietyOver K := by
  have : (Spec.mvPolynomialIsoAffineSpace K n).hom.IsOver (Spec (.of K)) :=
    ⟨Spec.mvPolynomialIsoAffineSpace_hom_over K n⟩
  exact (Scheme.isGeometricallyIntegralVarietyOver_iff_of_iso K
    (Spec.mvPolynomialIsoAffineSpace K n)).mp inferInstance

/-- Relative affine `n`-space `𝔸(ULift (Fin n); Spec K)` is proper over `Spec K` iff `n = 0`. -/
@[simp]
theorem isProper_fin_iff :
    IsProper (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K)) ↔ n = 0 := by
  rw [← Spec.mvPolynomialIsoAffineSpace_inv_over K n,
    MorphismProperty.cancel_left_of_respectsIso @IsProper, Spec.isProper_mvPolynomial_iff]

end RelativeAffineSpaceModel
end AffineSpace

/-! ### Part 4(b)–(c): Punctured affine spaces, Hartogs rigidity, and non-affineness -/

namespace PuncturedAffineSpace
section SeparationModels
variable (K : Type u) [Field K]

/-- For `[NeZero n]`, the generic point `(0)` of `Spec K[X₀, …, X_{n-1}]` lies in
`TauCeti.puncturedAffineSpaceOpens K (Fin n)`. -/
theorem bot_mem_puncturedAffineSpaceOpens (n : ℕ) [NeZero n] :
    (⟨⊥, inferInstance⟩ : Spec (.of (MvPolynomial (Fin n) K))) ∈
      TauCeti.puncturedAffineSpaceOpens K (Fin n) := by
  let pBot : Spec (.of (MvPolynomial (Fin n) K)) := ⟨⊥, inferInstance⟩
  change pBot ∈ TauCeti.puncturedAffineSpaceOpens K (Fin n)
  rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]
  intro h0
  have hX0 : MvPolynomial.X (0 : Fin n) ∈ (⊥ : Ideal (MvPolynomial (Fin n) K)) := h0 ⟨0, rfl⟩
  exact MvPolynomial.X_ne_zero (0 : Fin n) (Ideal.mem_bot.mp hX0)

/-- The origin prime ideal `ker(aeval 0)` of `Spec K[X₀, …, X_{n-1}]` does not belong to
`TauCeti.puncturedAffineSpaceOpens K (Fin n)`. -/
theorem originPrime_notMem_puncturedAffineSpaceOpens (n : ℕ) :
    (⟨RingHom.ker (MvPolynomial.aeval (R := K) (0 : Fin n → K)).toRingHom,
      RingHom.ker_isPrime _⟩ : Spec (.of (MvPolynomial (Fin n) K))) ∉
      TauCeti.puncturedAffineSpaceOpens K (Fin n) := by
  let pZero : Spec (.of (MvPolynomial (Fin n) K)) :=
    ⟨RingHom.ker (MvPolynomial.aeval (R := K) (0 : Fin n → K)).toRingHom, RingHom.ker_isPrime _⟩
  change pZero ∉ TauCeti.puncturedAffineSpaceOpens K (Fin n)
  rw [TauCeti.mem_puncturedAffineSpaceOpens_iff, not_not]
  rintro _ ⟨i, rfl⟩
  change (MvPolynomial.aeval (R := K) (0 : Fin n → K)) (MvPolynomial.X i) = 0
  simp

/-- For `n ≥ 1` (`[NeZero n]`), the punctured affine `n`-space scheme
`(TauCeti.puncturedAffineSpace K (Fin n)).left` has at least two distinct points. -/
instance nontrivial_left (n : ℕ) [NeZero n] :
    Nontrivial (TauCeti.puncturedAffineSpace K (Fin n)).left := by
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  let pBot : Spec (.of (MvPolynomial (Fin n) K)) := ⟨⊥, inferInstance⟩
  have hpBot : pBot ∈ U := bot_mem_puncturedAffineSpaceOpens K n
  let pOne : Spec (.of (MvPolynomial (Fin n) K)) :=
    ⟨RingHom.ker (MvPolynomial.aeval (R := K) (fun _ : Fin n ↦ (1 : K))).toRingHom,
      RingHom.ker_isPrime _⟩
  have hpOne : pOne ∈ U := by
    rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]
    intro h0
    have hX0 : MvPolynomial.X (0 : Fin n) ∈ pOne.asIdeal := h0 ⟨0, rfl⟩
    change (MvPolynomial.aeval (R := K) (fun _ : Fin n ↦ (1 : K)))
      (MvPolynomial.X (0 : Fin n)) = 0 at hX0
    simp at hX0
  refine ⟨⟨⟨pBot, hpBot⟩, ⟨pOne, hpOne⟩, fun heq ↦ ?_⟩⟩
  have hId : pBot.asIdeal = pOne.asIdeal :=
    congrArg (fun u : (TauCeti.puncturedAffineSpace K (Fin n)).left ↦ u.val.asIdeal) heq
  have hmem : MvPolynomial.X (0 : Fin n) - 1 ∈ pBot.asIdeal := by
    rw [hId]; change (MvPolynomial.aeval (R := K) (fun _ : Fin n ↦ (1 : K))) _ = 0; simp
  have hval := congrArg (MvPolynomial.aeval (R := K) (0 : Fin n → K)) (Ideal.mem_bot.mp hmem)
  simp at hval

/-- Punctured affine `n`-space is an integral scheme whenever `[NeZero n]`. -/
instance isIntegral_left (n : ℕ) [NeZero n] :
    IsIntegral (TauCeti.puncturedAffineSpace K (Fin n)).left := by
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  have : Nonempty U.toScheme := ⟨⟨_, bot_mem_puncturedAffineSpaceOpens K n⟩⟩
  have hInt : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  exact hInt

/-- Punctured affine `n`-space is a quasi-affine scheme for every `n : ℕ`. -/
instance isQuasiAffine_left (n : ℕ) :
    (TauCeti.puncturedAffineSpace K (Fin n)).left.IsQuasiAffine := by
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  have : AlgebraicGeometry.IsNoetherian (Spec (.of (MvPolynomial (Fin n) K))) := inferInstance
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (U : Set (Spec (.of (MvPolynomial (Fin n) K)))))
  have hQA : U.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion U.ι
  exact hQA

/-- The structure morphism `(TauCeti.puncturedAffineSpace K (Fin n)).left ↘ Spec K` is smooth of
relative dimension `n` for every `n : ℕ`. -/
instance smoothOfRelativeDimension_hom (n : ℕ) :
    SmoothOfRelativeDimension n ((TauCeti.puncturedAffineSpace K (Fin n)).left ↘ Spec (.of K)) := by
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  have hSmooth : SmoothOfRelativeDimension n
      (U.ι ≫ (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K))) := by
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + n)
      (U.ι ≫ (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K))))
  exact hSmooth

/-- The structure morphism of punctured affine `n`-space over `Spec K` is smooth for all `n : ℕ`. -/
instance smooth_hom (n : ℕ) :
    Smooth ((TauCeti.puncturedAffineSpace K (Fin n)).left ↘ Spec (.of K)) :=
  SmoothOfRelativeDimension.smooth n _

/-- For `[NeZero n]`, punctured affine `n`-space is geometrically integral over `Spec K`. -/
instance geometricallyIntegral_hom (n : ℕ) [NeZero n] :
    GeometricallyIntegral ((TauCeti.puncturedAffineSpace K (Fin n)).left ↘ Spec (.of K)) := by
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  have : Nonempty U.toScheme := ⟨⟨_, bot_mem_puncturedAffineSpaceOpens K n⟩⟩
  exact AlgebraicGeometry.geometricallyIntegral_of_isOpenImmersion U.ι
    (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K))

/-- For `n ≥ 1` (`[NeZero n]`), punctured affine `n`-space is a quasi-affine variety over `K`. -/
instance instIsQuasiAffineVarietyOverLeft (n : ℕ) [NeZero n] :
    (TauCeti.puncturedAffineSpace K (Fin n)).left.IsQuasiAffineVarietyOver K := by
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  have : Nonempty U := ⟨⟨_, bot_mem_puncturedAffineSpaceOpens K n⟩⟩
  exact Scheme.instIsQuasiAffineVarietyOverOpens K U

/-- For `n ≥ 1` (`[NeZero n]`), punctured affine `n`-space has topological Krull dimension `n`. -/
@[simp]
theorem topologicalKrullDim_left (n : ℕ) [NeZero n] :
    topologicalKrullDim (TauCeti.puncturedAffineSpace K (Fin n)).left = n :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    ((TauCeti.puncturedAffineSpace K (Fin n)).left ↘ Spec (.of K))

/-- For `n ≥ 1` (`[NeZero n]`), punctured affine `n`-space has transcendence degree `n` over `K`. -/
@[simp]
theorem toNat_trdeg_functionField_left (n : ℕ) [NeZero n] :
    (Algebra.trdeg K (TauCeti.puncturedAffineSpace K (Fin n)).left.functionField).toNat = n := by
  have := (instIsQuasiAffineVarietyOverLeft K n).toLocallyOfFiniteType
  have h := (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
    (X := (TauCeti.puncturedAffineSpace K (Fin n)).left)).symm.trans (topologicalKrullDim_left K n)
  exact_mod_cast h

/-- For `n ≥ 1` (`[NeZero n]`), punctured affine `n`-space is *not* proper over `Spec K`. -/
theorem not_isProper_hom (n : ℕ) [NeZero n] :
    ¬ IsProper ((TauCeti.puncturedAffineSpace K (Fin n)).left ↘ Spec (.of K)) := fun hP ↦
  Scheme.not_isQuasiAffine_of_isProper_of_nontrivial (K := K) hP (isQuasiAffine_left K n)

private lemma basicOpen_X_le_puncturedAffineSpaceOpens {n : ℕ} (i : Fin n) :
    PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial (Fin n) K) ≤
      TauCeti.puncturedAffineSpaceOpens K (Fin n) := fun p hp ↦ by
  let pSpec : Spec (.of (MvPolynomial (Fin n) K)) := p
  change pSpec ∈ TauCeti.puncturedAffineSpaceOpens K (Fin n)
  rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]
  exact fun hp0 ↦ hp (hp0 ⟨i, rfl⟩)

/-- **Algebraic Hartogs global-section rigidity on `𝔸^n_K \ {0}` (`n ≥ 2`)**: restriction of
sections from `Spec K[X₀, …, X_{n-1}]` to `puncturedAffineSpaceOpens K (Fin n)` is bijective. -/
theorem bijective_presheaf_map_leTop_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective ((Spec (.of (MvPolynomial (Fin n) K))).presheaf.map
      (TauCeti.puncturedAffineSpaceOpens K (Fin n)).leTop.op) :=
  have hreg := MvPolynomial.isWeaklyRegular_map_X (R := K)
    ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin n)) (by simp)
  (TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff _).mpr
    (TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular hreg
      (basicOpen_X_le_puncturedAffineSpaceOpens K ⟨0, by omega⟩)
      (basicOpen_X_le_puncturedAffineSpaceOpens K ⟨1, by omega⟩))

private lemma isIso_ι_appTop_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    IsIso (TauCeti.puncturedAffineSpaceOpens K (Fin n)).ι.appTop := by
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  have hle (i : Fin n) :
      PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial (Fin n) K) ≤ U.ι ''ᵁ ⊤ :=
    (Scheme.Opens.ι_image_top U).symm ▸ basicOpen_X_le_puncturedAffineSpaceOpens K i
  rw [ConcreteCategory.isIso_iff_bijective, Scheme.Opens.ι_appTop]
  exact (TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff _).mpr
    (TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular
      (MvPolynomial.isWeaklyRegular_map_X (R := K) ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin n))
        (by simp)) (hle ⟨0, by omega⟩) (hle ⟨1, by omega⟩))

/-- **Global-section isomorphism along `𝔸^n_K \ {0} ↪ 𝔸^n_K` (`n ≥ 2`)**: `toAffineSpace` induces
an isomorphism on global sections `appTop`. -/
theorem isIso_toAffineSpace_appTop_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    IsIso (TauCeti.PuncturedAffineSpace.toAffineSpace K (Fin n)).left.appTop := by
  have : IsIso (TauCeti.puncturedAffineSpaceOpens K (Fin n)).ι.appTop :=
    isIso_ι_appTop_of_two_le K hn
  have hbij : Function.Bijective (TauCeti.puncturedAffineSpaceOpens K (Fin n)).ι.appTop :=
    ConcreteCategory.bijective_of_isIso _
  have hleft := TauCeti.PuncturedAffineSpace.toAffineSpace_left K (Fin n)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (hleft ▸ hbij)

/-- **Non-affineness of punctured affine `n`-space for `n ≥ 2`**: for `2 ≤ n`, punctured affine
`n`-space is quasi-affine, integral, and smooth over `Spec K`, yet *not* an affine scheme. -/
theorem not_isAffine_left_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAffine (TauCeti.puncturedAffineSpace K (Fin n)).left := by
  intro hAff
  let S := Spec (.of (MvPolynomial (Fin n) K))
  let U := TauCeti.puncturedAffineSpaceOpens K (Fin n)
  have : IsIso U.ι.appTop := isIso_ι_appTop_of_two_le K hn
  have : IsIso U.toScheme.toSpecΓ :=
    inferInstanceAs (IsIso (TauCeti.puncturedAffineSpace K (Fin n)).left.toSpecΓ)
  have : IsIso U.ι := by
    have hnat := Scheme.toSpecΓ_naturality U.ι
    have hisoComp : IsIso (U.toScheme.toSpecΓ ≫ Spec.map U.ι.appTop) := IsIso.comp_isIso
    rw [← hnat] at hisoComp
    exact IsIso.of_isIso_comp_right U.ι S.toSpecΓ
  obtain ⟨u, hu⟩ := U.ι.surjective
    (⟨RingHom.ker (MvPolynomial.aeval (R := K) (0 : Fin n → K)).toRingHom,
      RingHom.ker_isPrime _⟩ : S)
  exact originPrime_notMem_puncturedAffineSpaceOpens K n (hu ▸ u.property)

/-- For `n ≥ 1` (`[NeZero n]`), punctured affine `n`-space has algebraic dimension `n` over `K`. -/
@[simp]
theorem varietyDim_left (n : ℕ) [NeZero n] :
    (TauCeti.puncturedAffineSpace K (Fin n)).left.varietyDim K = n :=
  toNat_trdeg_functionField_left K n

/-- For `n ≥ 1` (`[NeZero n]`), punctured affine `n`-space is a smooth variety over `K`. -/
instance instIsSmoothVarietyOverLeft (n : ℕ) [NeZero n] :
    (TauCeti.puncturedAffineSpace K (Fin n)).left.IsSmoothVarietyOver K :=
  have := (instIsQuasiAffineVarietyOverLeft K n).toIsVarietyOver
  ⟨⟩

/-- For `[NeZero n]`, punctured affine `n`-space is a geometrically integral `K`-variety. -/
instance instIsGeometricallyIntegralVarietyOverLeft (n : ℕ) [NeZero n] :
    (TauCeti.puncturedAffineSpace K (Fin n)).left.IsGeometricallyIntegralVarietyOver K :=
  have := (instIsQuasiAffineVarietyOverLeft K n).toIsVarietyOver
  ⟨⟩

/-- For `n ≥ 1` (`[NeZero n]`), punctured affine `n`-space is not a proper variety over `K`. -/
theorem not_isProperVarietyOver_left (n : ℕ) [NeZero n] :
    ¬ (TauCeti.puncturedAffineSpace K (Fin n)).left.IsProperVarietyOver K := fun hP ↦
  not_isProper_hom K n hP.toIsProper

/-- For `2 ≤ n`, punctured affine `n`-space is not an affine variety over `K`. -/
theorem not_isAffineVarietyOver_left_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ (TauCeti.puncturedAffineSpace K (Fin n)).left.IsAffineVarietyOver K := fun hAff ↦
  not_isAffine_left_of_two_le K hn hAff.toIsAffine

/-- **Contrast at `n = 1`**: punctured affine `1`-space `𝔸^1_K \ {0}` coincides with the principal
basic open `D(X₀) ⊆ Spec K[X₀]` and is therefore an affine scheme. -/
instance isAffine_left_fin_one :
    IsAffine (TauCeti.puncturedAffineSpace K (Fin 1)).left := by
  let R := CommRingCat.of (MvPolynomial (Fin 1) K)
  have heq : TauCeti.puncturedAffineSpaceOpens K (Fin 1) =
      (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) : (Spec R).Opens) := by
    ext p
    refine (TauCeti.mem_puncturedAffineSpaceOpens_iff K (Fin 1) p).trans ?_
    let q : PrimeSpectrum (MvPolynomial (Fin 1) K) := p
    change q ∉ PrimeSpectrum.zeroLocus _ ↔ q ∈ PrimeSpectrum.basicOpen (MvPolynomial.X 0)
    rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_basicOpen, Set.subset_def]
    exact ⟨fun h h0 ↦ h fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hx; rwa [Subsingleton.elim i 0], fun h h0 ↦ h (h0 _ ⟨0, rfl⟩)⟩
  exact (heq ▸ IsAffineOpen.Spec_basicOpen (R := R) (MvPolynomial.X 0) :
    IsAffineOpen (TauCeti.puncturedAffineSpaceOpens K (Fin 1)))

/-- Punctured affine `1`-space `𝔸^1_K \ {0}` is an affine variety over `K`. -/
instance instIsAffineVarietyOverLeftFinOne :
    (TauCeti.puncturedAffineSpace K (Fin 1)).left.IsAffineVarietyOver K :=
  have := (instIsQuasiAffineVarietyOverLeft K 1).toIsVarietyOver
  ⟨isAffine_left_fin_one K⟩

end SeparationModels
end PuncturedAffineSpace
end AlgebraicGeometry
