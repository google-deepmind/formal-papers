module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Pointwise Residue Fibers and Stalk Compatibility for `𝒪_X`-Modules

For a point $x$ of a scheme $X$ with local stalk ring $\mathcal{O}_{X, x}$ and residue field
$\kappa(x)$, this module develops the induced stalk homomorphism $\varphi_x$, the pointwise
residue fiber $\mathcal{M}(x) = \kappa(x) \otimes_{\mathcal{O}_{X, x}} \mathcal{M}_x$, the induced
fiber map $\varphi(x)$, compatibility with pullback along $\mathrm{Spec}\,\kappa(x) \to X$,
finiteness and finite presentation of stalks, and exactness and open-immersion restriction
compatibilities on stalks and fibers.

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.stalkMap`, `AlgebraicGeometry.Scheme.Modules.fiber`,
  `AlgebraicGeometry.Scheme.Modules.fiberMap`,
  `AlgebraicGeometry.Scheme.Modules.stalkLinearEquivOfIso`,
  `AlgebraicGeometry.Scheme.Modules.fiberLinearEquivOfIso`,
  `AlgebraicGeometry.Scheme.Modules.residueFieldPullbackSectionsEquiv_fiberMap`: stalk and residue
  fiber maps, isomorphism equivalences, and compatibility with pullback sections along
  $\mathrm{Spec}\,\kappa(x) \to X$.
- `AlgebraicGeometry.Scheme.Modules.finite_stalk`,
  `AlgebraicGeometry.Scheme.Modules.instFiniteStalk`,
  `AlgebraicGeometry.Scheme.Modules.finitePresentation_stalk`,
  `AlgebraicGeometry.Scheme.Modules.instFinitePresentationStalk`: stalk finiteness and finite
  presentation for quasi-coherent finite-type and finitely presented modules.
- `AlgebraicGeometry.Scheme.Modules.subsingleton_stalk_of_isZero`,
  `AlgebraicGeometry.Scheme.Modules.surjective_stalkMap_iff_subsingleton_cokernel_stalk`,
  `AlgebraicGeometry.Scheme.Modules.injective_stalkMap_iff_subsingleton_kernel_stalk`,
  `AlgebraicGeometry.Scheme.Modules.surjective_fiberMap_iff_subsingleton_cokernel_fiber`,
  `AlgebraicGeometry.Scheme.Modules.openImmersionStalkRingEquiv`,
  `AlgebraicGeometry.Scheme.Modules.restrictStalkAddEquiv`,
  `AlgebraicGeometry.Scheme.Modules.restrictStalkAddEquiv_stalkMap`,
  `AlgebraicGeometry.Scheme.Modules.restrictStalkAddEquiv_smul`,
  `AlgebraicGeometry.Scheme.Modules.restrictStalkAddEquiv_germ_top`: exactness and open-immersion
  stalk restriction compatibilities.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace TensorProduct
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### Pointwise residue fibers and induced stalk and fiber maps -/

/-- The `𝒪_{X, x}`-linear stalk homomorphism `M_x →ₗ[𝒪_{X, x}] N_x` induced by a morphism
`φ : M ⟶ N` of `𝒪_X`-modules at `x : X`. -/
@[expose] def stalkMap {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val

/-- Unfolding identity for `stalkMap`. -/
lemma stalkMap_def {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    stalkMap φ x = PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val := rfl

/-- `stalkMap φ x` sends the germ of `m ∈ Γ(M, U)` at `x ∈ U` to the germ of `φ.app U m`. -/
@[simp] lemma stalkMap_germ {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (x : X) (hx : x ∈ U)
    (m : Γ(M, U)) :
    stalkMap φ x (M.presheaf.germ U x hx m) = N.presheaf.germ U x hx (φ.app U m) :=
  PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x φ.val U hx m

/-- `stalkMap` preserves identity morphisms. -/
@[simp] lemma stalkMap_id (M : X.Modules) (x : X) : stalkMap (𝟙 M) x = LinearMap.id := by
  ext m; obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq m; exact stalkMap_germ (𝟙 M) U x hx s

/-- `stalkMap` reverses categorical composition into `LinearMap.comp`. -/
@[simp] lemma stalkMap_comp {L M N : X.Modules} (φ : L ⟶ M) (ψ : M ⟶ N) (x : X) :
    stalkMap (φ ≫ ψ) x = (stalkMap ψ x).comp (stalkMap φ x) := by
  ext m; obtain ⟨U, hx, s, rfl⟩ := L.presheaf.exists_germ_eq m
  exact (stalkMap_germ (φ ≫ ψ) U x hx s).trans ((stalkMap_germ ψ U x hx (φ.app U s)).symm.trans
    (congrArg (stalkMap ψ x) (stalkMap_germ φ U x hx s).symm))

/-- `stalkMap` sends the zero morphism to `0`. -/
@[simp] lemma stalkMap_zero {M N : X.Modules} (x : X) : stalkMap (0 : M ⟶ N) x = 0 := by
  ext m; obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact (stalkMap_germ (0 : M ⟶ N) U x hx s).trans (map_zero _)

/-- `stalkMap` is additive in morphisms. -/
@[simp] lemma stalkMap_add {M N : X.Modules} (φ ψ : M ⟶ N) (x : X) :
    stalkMap (φ + ψ) x = stalkMap φ x + stalkMap ψ x := by
  ext m; obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq m
  refine (stalkMap_germ (φ + ψ) U x hx s).trans ?_
  rw [show (φ + ψ).app U s = φ.app U s + ψ.app U s from rfl, map_add, ← stalkMap_germ,
    ← stalkMap_germ, LinearMap.add_apply]

/-- `stalkMap` commutes with negation of morphisms. -/
@[simp] lemma stalkMap_neg {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    stalkMap (-φ) x = -stalkMap φ x :=
  eq_neg_of_add_eq_zero_left (by rw [← stalkMap_add, neg_add_cancel, stalkMap_zero])

/-- `stalkMap` commutes with subtraction of morphisms. -/
@[simp] lemma stalkMap_sub {M N : X.Modules} (φ ψ : M ⟶ N) (x : X) :
    stalkMap (φ - ψ) x = stalkMap φ x - stalkMap ψ x := by
  rw [sub_eq_add_neg, stalkMap_add, stalkMap_neg, sub_eq_add_neg]

/-- `𝒪_{X, x}`-linear stalk equivalence induced by an isomorphism `e : M ≅ N`. -/
@[expose] def stalkLinearEquivOfIso {M N : X.Modules} (e : M ≅ N) (x : X) :
    M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkMap e.hom x) (stalkMap e.inv x)
    (by rw [← stalkMap_comp, e.inv_hom_id, stalkMap_id])
    (by rw [← stalkMap_comp, e.hom_inv_id, stalkMap_id])

/-- The forward map of `stalkLinearEquivOfIso e x` is `stalkMap e.hom x`. -/
@[simp] lemma stalkLinearEquivOfIso_apply {M N : X.Modules} (e : M ≅ N) (x : X)
    (m : M.presheaf.stalk x) : stalkLinearEquivOfIso e x m = stalkMap e.hom x m := rfl

/-- The inverse map of `stalkLinearEquivOfIso e x` is `stalkMap e.inv x`. -/
@[simp] lemma stalkLinearEquivOfIso_symm_apply {M N : X.Modules} (e : M ≅ N) (x : X)
    (n : N.presheaf.stalk x) : (stalkLinearEquivOfIso e x).symm n = stalkMap e.inv x n := rfl

/-- The pointwise residue fiber `M(x) := κ(x) ⊗_{𝒪_{X, x}} M_x` of an `𝒪_X`-module `M` at `x : X`,
carrying its canonical `κ(x)`-vector space structure via `TensorProduct.leftModule`. -/
abbrev fiber (M : X.Modules) (x : X) : Type u :=
  X.residueField x ⊗[X.presheaf.stalk x] M.presheaf.stalk x

/-- Unfolding identity for `fiber`. -/
lemma fiber_def (M : X.Modules) (x : X) :
    M.fiber x = (X.residueField x ⊗[X.presheaf.stalk x] M.presheaf.stalk x) := rfl

/-- The `κ(x)`-linear fiber homomorphism `φ(x) := id_{κ(x)} ⊗ φ_x : M(x) →ₗ[κ(x)] N(x)` induced by
base change of `stalkMap φ x` along `𝒪_{X, x} → κ(x)`. -/
@[expose] def fiberMap {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    M.fiber x →ₗ[X.residueField x] N.fiber x :=
  (stalkMap φ x).baseChange (X.residueField x)

/-- Unfolding identity for `fiberMap`. -/
lemma fiberMap_def {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    fiberMap φ x = (stalkMap φ x).baseChange (X.residueField x) := rfl

/-- Action of `fiberMap` on pure tensors. -/
@[simp] lemma fiberMap_tmul {M N : X.Modules} (φ : M ⟶ N) (x : X) (κ : X.residueField x)
    (m : M.presheaf.stalk x) :
    fiberMap φ x (κ ⊗ₜ[X.presheaf.stalk x] m) = κ ⊗ₜ[X.presheaf.stalk x] stalkMap φ x m := rfl

/-- Action of `fiberMap` on pure tensors with germs of sections. -/
lemma fiberMap_tmul_germ {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (x : X) (hx : x ∈ U)
    (κ : X.residueField x) (m : Γ(M, U)) :
    fiberMap φ x (κ ⊗ₜ[X.presheaf.stalk x] M.presheaf.germ U x hx m) =
      κ ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx (φ.app U m) := by
  rw [fiberMap_tmul, stalkMap_germ]

/-- `fiberMap` preserves identity morphisms. -/
@[simp] lemma fiberMap_id (M : X.Modules) (x : X) : fiberMap (𝟙 M) x = LinearMap.id := by
  rw [fiberMap_def, stalkMap_id, LinearMap.baseChange_id]

/-- `fiberMap` reverses categorical composition into `LinearMap.comp`. -/
@[simp] lemma fiberMap_comp {L M N : X.Modules} (φ : L ⟶ M) (ψ : M ⟶ N) (x : X) :
    fiberMap (φ ≫ ψ) x = (fiberMap ψ x).comp (fiberMap φ x) := by
  rw [fiberMap_def, fiberMap_def, fiberMap_def, stalkMap_comp, LinearMap.baseChange_comp]

/-- `fiberMap` sends the zero morphism to `0`. -/
@[simp] lemma fiberMap_zero {M N : X.Modules} (x : X) : fiberMap (0 : M ⟶ N) x = 0 := by
  rw [fiberMap_def, stalkMap_zero, LinearMap.baseChange_zero]

/-- `fiberMap` is additive in morphisms. -/
@[simp] lemma fiberMap_add {M N : X.Modules} (φ ψ : M ⟶ N) (x : X) :
    fiberMap (φ + ψ) x = fiberMap φ x + fiberMap ψ x := by
  rw [fiberMap_def, fiberMap_def, fiberMap_def, stalkMap_add, LinearMap.baseChange_add]

/-- `fiberMap` commutes with negation of morphisms. -/
@[simp] lemma fiberMap_neg {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    fiberMap (-φ) x = -fiberMap φ x := by
  apply LinearMap.ext; intro z
  have h0 : fiberMap (-φ + φ) x z = 0 := by rw [neg_add_cancel, fiberMap_zero]; rfl
  rw [fiberMap_add, LinearMap.add_apply] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- `fiberMap` commutes with subtraction of morphisms. -/
@[simp] lemma fiberMap_sub {M N : X.Modules} (φ ψ : M ⟶ N) (x : X) :
    fiberMap (φ - ψ) x = fiberMap φ x - fiberMap ψ x := by
  apply LinearMap.ext; intro z
  rw [sub_eq_add_neg, fiberMap_add, fiberMap_neg]
  exact (sub_eq_add_neg (fiberMap φ x z) (fiberMap ψ x z)).symm

/-- An isomorphism `e : M ≅ N` of `𝒪_X`-modules induces a `κ(x)`-linear equivalence on residue
fibers at `x`. -/
@[expose] def fiberLinearEquivOfIso {M N : X.Modules} (e : M ≅ N) (x : X) :
    M.fiber x ≃ₗ[X.residueField x] N.fiber x :=
  LinearEquiv.ofLinearMap (fiberMap e.hom x) (fiberMap e.inv x)
    (by rw [← fiberMap_comp, e.inv_hom_id, fiberMap_id])
    (by rw [← fiberMap_comp, e.hom_inv_id, fiberMap_id])

/-- The forward map of `fiberLinearEquivOfIso e x` is `fiberMap e.hom x`. -/
@[simp] lemma fiberLinearEquivOfIso_apply {M N : X.Modules} (e : M ≅ N) (x : X) (z : M.fiber x) :
    fiberLinearEquivOfIso e x z = fiberMap e.hom x z := rfl

/-- The inverse map of `fiberLinearEquivOfIso e x` is `fiberMap e.inv x`. -/
@[simp] lemma fiberLinearEquivOfIso_symm_apply {M N : X.Modules} (e : M ≅ N) (x : X)
    (z : N.fiber x) : (fiberLinearEquivOfIso e x).symm z = fiberMap e.inv x z := rfl

/-- For quasi-coherent `𝒪_X`-modules `M` and `N`, the canonical identification
`residueFieldPullbackSectionsEquiv` between `M.fiber x` and global sections of
`(X.fromSpecResidueField x)^* M` intertwines `fiberMap φ x` with pullback on global sections. -/
@[simp]
theorem residueFieldPullbackSectionsEquiv_fiberMap {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (φ : M ⟶ N) (x : X) (z : M.fiber x) :
    N.residueFieldPullbackSectionsEquiv x (fiberMap φ x z) =
      ((pullback (X.fromSpecResidueField x)).map φ).app ⊤
        (M.residueFieldPullbackSectionsEquiv x z) := by
  let f := X.fromSpecResidueField x
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp [map_add, hu, hv]
  | tmul κ m =>
    obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
    have htop : (⊤ : (Spec (X.residueField x)).Opens) ≤ f ⁻¹ᵁ U :=
      (fromSpecResidueField_preimage_eq_top x hxU).ge
    rw [fiberMap_tmul_germ, N.residueFieldPullbackSectionsEquiv_tmul_germ x hxU,
      M.residueFieldPullbackSectionsEquiv_tmul_germ x hxU]
    have hsm : ∀ (Q : (Spec (X.residueField x)).Modules) (t : Γ(Q, ⊤)),
        κ • t = (Scheme.ΓSpecIso (X.residueField x)).inv κ • t := fun Q t ↦ by
      rw [smul_Spec_def, Subsingleton.elim ((⊤ : (Spec (X.residueField x)).Opens).leTop) (𝟙 ⊤),
        op_id, (Spec (X.residueField x)).presheaf.map_id]; rfl
    rw [hsm _ _, hsm _ _, Hom.app_smul, Scheme.Hom.pullbackSectionsLE_naturality f M U ⊤ htop φ s]

/-! ### Stalk finiteness and compatibility with restriction and exactness -/

private abbrev affineOpenAt (X : Scheme.{u}) (x : X) : X.Opens :=
  (X.affineCover.f (X.affineCover.idx x)).opensRange

private lemma isAffineOpen_affineOpenAt (X : Scheme.{u}) (x : X) :
    IsAffineOpen (affineOpenAt X x) := isAffineOpen_opensRange _

private abbrev affinePointAt (X : Scheme.{u}) (x : X) : affineOpenAt X x :=
  ⟨x, X.affineCover.covers x⟩

/-- The stalk `M_x` of a quasi-coherent finite-type `𝒪_X`-module `M` is finitely generated over
`𝒪_{X, x}`. -/
theorem finite_stalk (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (x : X) :
    Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  let ux := affinePointAt X x
  have hAff := isAffineOpen_affineOpenAt X x
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ux
  let _ := M.moduleSectionStalk ux
  have := M.isScalarTower_sectionStalk ux
  have := M.finite_sections_of_isAffineOpen (affineOpenAt X x) hAff
  have := hAff.isLocalization_stalk ux
  have := M.isLocalizedModule_germₗ ux hAff
  exact Module.Finite.of_isLocalizedModule (hAff.primeIdealOf ux).asIdeal.primeCompl (M.germₗ ux)

/-- Typeclass instance for finite generation of stalks of quasi-coherent finite-type modules. -/
instance instFiniteStalk (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (x : X) :
    Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := finite_stalk M x

/-- The stalk `M_x` of a finitely presented `𝒪_X`-module `M` is finitely presented over
`𝒪_{X, x}`. -/
theorem finitePresentation_stalk (M : X.Modules) [M.IsFinitePresentation] (x : X) :
    Module.FinitePresentation (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  let ux := affinePointAt X x
  have hAff := isAffineOpen_affineOpenAt X x
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ux
  let _ := M.moduleSectionStalk ux
  have := M.isScalarTower_sectionStalk ux
  have := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have := M.finitePresentation_sections_of_isAffineOpen (affineOpenAt X x) hAff
  exact _root_.FinitePresentation.of_isBaseChange (M.germₗ ux) (M.isBaseChange_germₗ ux hAff)

/-- Typeclass instance for finite presentation of stalks of finitely presented modules. -/
instance instFinitePresentationStalk (M : X.Modules) [M.IsFinitePresentation] (x : X) :
    Module.FinitePresentation (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  finitePresentation_stalk M x

private abbrev stalkAddFunctor (X : Scheme.{u}) (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

private lemma stalkMap_eq_stalkAddFunctor_map {M N : X.Modules} (φ : M ⟶ N) (x : X)
    (m : M.presheaf.stalk x) :
    stalkMap φ x m = ((stalkAddFunctor X x).map φ).hom m := by
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact (stalkMap_germ φ U x hxU s).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (toPresheaf X |>.map φ) s).symm

private lemma subsingleton_stalk_iff_isZero_stalkAddFunctor (M : X.Modules) (x : X) :
    Subsingleton (M.presheaf.stalk x) ↔ IsZero ((stalkAddFunctor X x).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  exact ⟨fun h ↦ by ext a; exact @Subsingleton.elim (M.presheaf.stalk x) h a 0,
    fun h ↦ subsingleton_iff_forall_eq 0 |>.mpr fun a ↦ ConcreteCategory.congr_hom h a⟩

/-- A zero `𝒪_X`-module has subsingleton stalk at every point `x : X`. -/
lemma subsingleton_stalk_of_isZero {M : X.Modules} (h : IsZero M) (x : X) :
    Subsingleton (M.presheaf.stalk x) :=
  (subsingleton_stalk_iff_isZero_stalkAddFunctor M x).mpr ((stalkAddFunctor X x).map_isZero h)

/-- `stalkMap φ x` is surjective if and only if the stalk of `cokernel φ` at `x` vanishes. -/
lemma surjective_stalkMap_iff_subsingleton_cokernel_stalk {M N : X.Modules}
    (φ : M ⟶ N) (x : X) :
    Function.Surjective (stalkMap φ x) ↔ Subsingleton ((cokernel φ).presheaf.stalk x) := by
  let G := stalkAddFunctor X x
  have hsurj : Function.Surjective (stalkMap φ x) ↔ Epi (G.map φ) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := h y; exact ⟨m, (stalkMap_eq_stalkAddFunctor_map φ x m).symm⟩
    · obtain ⟨m, hm⟩ := h y; exact ⟨m, (stalkMap_eq_stalkAddFunctor_map φ x m).trans hm⟩
  rw [hsurj, subsingleton_stalk_iff_isZero_stalkAddFunctor, (PreservesCokernel.iso G φ).isZero_iff]
  exact ⟨fun _ ↦ Limits.isZero_cokernel_of_epi (G.map φ),
    fun h ↦ Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_of_tgt (cokernel.π (G.map φ)) 0)⟩

/-- `stalkMap φ x` is injective if and only if the stalk of `kernel φ` at `x` vanishes. -/
lemma injective_stalkMap_iff_subsingleton_kernel_stalk {M N : X.Modules}
    (φ : M ⟶ N) (x : X) :
    Function.Injective (stalkMap φ x) ↔ Subsingleton ((kernel φ).presheaf.stalk x) := by
  let G := stalkAddFunctor X x
  have hinj : Function.Injective (stalkMap φ x) ↔ Mono (G.map φ) := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact ⟨fun h a b hab ↦ h ((stalkMap_eq_stalkAddFunctor_map φ x a).trans
        (hab.trans (stalkMap_eq_stalkAddFunctor_map φ x b).symm)),
      fun h a b hab ↦ h ((stalkMap_eq_stalkAddFunctor_map φ x a).symm.trans
        (hab.trans (stalkMap_eq_stalkAddFunctor_map φ x b)))⟩
  rw [hinj, subsingleton_stalk_iff_isZero_stalkAddFunctor, (PreservesKernel.iso G φ).isZero_iff]
  exact ⟨fun _ ↦ Limits.isZero_kernel_of_mono (G.map φ),
    fun h ↦ Abelian.mono_of_kernel_ι_eq_zero _ (h.eq_of_src (kernel.ι (G.map φ)) 0)⟩

/-- `fiberMap φ x` is surjective if and only if the residue fiber of `cokernel φ` at `x`
vanishes. -/
lemma surjective_fiberMap_iff_subsingleton_cokernel_fiber {M N : X.Modules}
    (φ : M ⟶ N) (x : X) :
    Function.Surjective (fiberMap φ x) ↔ Subsingleton ((cokernel φ).fiber x) := by
  let G := stalkAddFunctor X x
  let π : N ⟶ cokernel φ := cokernel.π φ
  have hex_ab : Function.Exact (G.map φ).hom (G.map π).hom :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      ((ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk φ π (cokernel.condition φ))
        (cokernelIsCokernel φ)).map G)
  have hex_lin : Function.Exact (stalkMap φ x) (stalkMap π x) := fun n ↦ by
    rw [stalkMap_eq_stalkAddFunctor_map π x n]
    exact (hex_ab n).trans
      ⟨fun ⟨m, hm⟩ ↦ ⟨m, (stalkMap_eq_stalkAddFunctor_map φ x m).trans hm⟩,
       fun ⟨m, hm⟩ ↦ ⟨m, (stalkMap_eq_stalkAddFunctor_map φ x m).symm.trans hm⟩⟩
  have hsurj_π : Function.Surjective (stalkMap π x) := by
    rw [surjective_stalkMap_iff_subsingleton_cokernel_stalk,
      subsingleton_stalk_iff_isZero_stalkAddFunctor]
    exact G.map_isZero (Limits.isZero_cokernel_of_epi π)
  have hex_fib : Function.Exact (fiberMap φ x) (fiberMap π x) :=
    _root_.lTensor_exact (X.residueField x) hex_lin hsurj_π
  have hsurj_fib_π : Function.Surjective (fiberMap π x) :=
    LinearMap.lTensor_surjective (X.residueField x) hsurj_π
  refine ⟨fun hsurj ↦ subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_,
    fun hsub w ↦ (hex_fib w).mp (Subsingleton.elim _ _)⟩
  obtain ⟨w, rfl⟩ := hsurj_fib_π z; obtain ⟨u, rfl⟩ := hsurj w
  exact hex_fib.apply_apply_eq_zero u

/-- Canonical ring isomorphism `𝒪_{Y, y} ≃+* 𝒪_{X, f y}` induced by an open immersion
`f : Y ⟶ X`. -/
def openImmersionStalkRingEquiv {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    Y.presheaf.stalk y ≃+* X.presheaf.stalk (f y) :=
  (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm

/-- Unfolding identity for `openImmersionStalkRingEquiv`. -/
lemma openImmersionStalkRingEquiv_def {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    openImmersionStalkRingEquiv f y =
      (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm := by rfl

/-- The inverse of `openImmersionStalkRingEquiv f y` acts as `(f.stalkMap y).hom`. -/
@[simp] lemma openImmersionStalkRingEquiv_symm_apply {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (y : Y) (r : X.presheaf.stalk (f y)) :
    (openImmersionStalkRingEquiv f y).symm r = (f.stalkMap y).hom r := by rfl

/-- Canonical additive equivalence `(M|_Y)_y ≃+ M_{f y}` on stalks induced by an open immersion
`f : Y ⟶ X`. -/
def restrictStalkAddEquiv {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y)
    (M : X.Modules) : (M.restrict f).presheaf.stalk y ≃+ M.presheaf.stalk (f y) :=
  ((restrictStalkNatIso f y).app M).addCommGroupIsoToAddEquiv

/-- `restrictStalkAddEquiv` intertwines `stalkMap ((restrictFunctor f).map φ) y` with
`stalkMap φ (f y)`. -/
lemma restrictStalkAddEquiv_stalkMap {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {M N : X.Modules} (φ : M ⟶ N) (y : Y) (m : (M.restrict f).presheaf.stalk y) :
    restrictStalkAddEquiv f y N (stalkMap ((restrictFunctor f).map φ) y m) =
      stalkMap φ (f y) (restrictStalkAddEquiv f y M m) := by
  obtain ⟨W, hyW, s, rfl⟩ := (M.restrict f).presheaf.exists_germ_eq m
  have hfy : f y ∈ f ''ᵁ W := ⟨y, hyW, rfl⟩
  have h1 : restrictStalkAddEquiv f y M ((M.restrict f).presheaf.germ W y hyW s) =
      M.presheaf.germ (f ''ᵁ W) (f y) hfy ((M.restrictAppIso f W).hom s) :=
    ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app f y M hyW) s
  have h2 : restrictStalkAddEquiv f y N
      ((N.restrict f).presheaf.germ W y hyW (((restrictFunctor f).map φ).app W s)) =
      N.presheaf.germ (f ''ᵁ W) (f y) hfy
        ((N.restrictAppIso f W).hom (((restrictFunctor f).map φ).app W s)) :=
    ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app f y N hyW)
      (((restrictFunctor f).map φ).app W s)
  rw [stalkMap_germ, h2, h1, stalkMap_germ]; rfl

/-- `restrictStalkAddEquiv` is semilinear over `openImmersionStalkRingEquiv f y`. -/
lemma restrictStalkAddEquiv_smul {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y)
    (M : X.Modules) (r : Y.presheaf.stalk y) (m : (M.restrict f).presheaf.stalk y) :
    restrictStalkAddEquiv f y M (r • m) =
      (openImmersionStalkRingEquiv f y : Y.presheaf.stalk y →+* X.presheaf.stalk (f y)) r •
        restrictStalkAddEquiv f y M m := by
  obtain ⟨U, hyU, s, rfl⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hyV, t, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq (M.restrict f).presheaf m hyU
  rw [← Y.presheaf.germ_res_apply (homOfLE hVU) y hyV s, ← (M.restrict f).germ_smul y V hyV]
  let s' := Y.presheaf.map (homOfLE hVU).op s
  have hfy : f y ∈ f ''ᵁ V := ⟨y, hyV, rfl⟩
  have h1 : restrictStalkAddEquiv f y M ((M.restrict f).presheaf.germ V y hyV (s' • t)) =
      M.presheaf.germ (f ''ᵁ V) (f y) hfy ((M.restrictAppIso f V).hom (s' • t)) :=
    ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app f y M hyV) (s' • t)
  have h2 : restrictStalkAddEquiv f y M ((M.restrict f).presheaf.germ V y hyV t) =
      M.presheaf.germ (f ''ᵁ V) (f y) hfy ((M.restrictAppIso f V).hom t) :=
    ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app f y M hyV) t
  have hsmul : (M.restrictAppIso f V).hom (s' • t) =
      (f.appIso V).inv s' • (M.restrictAppIso f V).hom t :=
    smul_restrictAppIso_hom_apply f M V s' t
  rw [h1, h2, hsmul, M.germ_smul]
  congr 1
  refine ((asIso (f.stalkMap y)).commRingCatIsoToRingEquiv).eq_symm_apply.mpr ?_
  change (f.stalkMap y).hom _ = _
  rw [f.germ_stalkMap_apply (f ''ᵁ V) y hfy,
    ← Y.presheaf.germ_res_apply (eqToHom (f.preimage_image_eq V).symm) y hyV]
  have hcomp : (f.appIso V).inv ≫ f.app (f ''ᵁ V) ≫
      Y.presheaf.map (eqToHom (f.preimage_image_eq V).symm).op = 𝟙 _ := by
    rw [Scheme.Hom.appIso_inv_app_assoc, ← Functor.map_comp, ← Y.presheaf.map_id]; rfl
  exact congrArg (Y.presheaf.germ V y hyV) (ConcreteCategory.congr_hom hcomp s')

/-- Action of `restrictStalkAddEquiv U.ι u N` on the germ at `u` of a section restricted from
`V ≥ U`. -/
lemma restrictStalkAddEquiv_germ_top (U : X.Opens) (u : U.toScheme) (N : X.Modules)
    {V : X.Opens} (hUV : U ≤ V) (t : Γ(N, V)) :
    restrictStalkAddEquiv U.ι u N ((N.restrict U.ι).presheaf.germ ⊤ u (Opens.mem_top u)
        (N.presheaf.map (homOfLE (U.ι_image_top.trans_le hUV)).op t)) =
      N.presheaf.germ V (U.ι u) (hUV u.property) t :=
  (ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app U.ι u N
    (U := ⊤) (Opens.mem_top u)) _).trans
    (N.presheaf.germ_res_apply (homOfLE (U.ι_image_top.trans_le hUV))
      (U.ι u) ⟨u, Opens.mem_top u, rfl⟩ t)

end AlgebraicGeometry.Scheme.Modules

end
