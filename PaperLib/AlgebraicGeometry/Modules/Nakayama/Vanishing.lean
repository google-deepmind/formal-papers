module

public import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation

/-!
# Stalk-Fiber Nakayama Vanishing, Open Zero Locus, and Local Epimorphism Lifting

Building on the pointwise residue fibers and stalk maps of
`PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber`, this module establishes Nakayama
stalk-fiber vanishing and open-neighborhood vanishing for quasi-coherent finite-type
`𝒪_X`-modules, openness of the zero locus and closedness of the support, Nakayama local
epimorphism lifting, the pointwise stalk-surjectivity criterion for epimorphisms, the canonical
stalk basis of a finite free sheaf, and local generation from fiber-spanning sections.

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.subsingleton_fiber_iff_subsingleton_stalk`,
  `AlgebraicGeometry.Scheme.Modules.subsingleton_stalk_iff_exists_isZero_restrict`,
  `AlgebraicGeometry.Scheme.Modules.subsingleton_fiber_iff_exists_isZero_restrict`,
  `AlgebraicGeometry.Scheme.Modules.subsingleton_fiber_tfae`: three-way Nakayama equivalence
  between fiber vanishing, stalk vanishing, and open-neighborhood vanishing.
- `AlgebraicGeometry.Scheme.Modules.isOpen_setOf_subsingleton_stalk`,
  `AlgebraicGeometry.Scheme.Modules.isOpen_setOf_subsingleton_fiber`,
  `AlgebraicGeometry.Scheme.Modules.isClosed_setOf_nontrivial_stalk_of_isFiniteType`,
  `AlgebraicGeometry.Scheme.Modules.isClosed_setOf_nontrivial_fiber`: openness of the vanishing
  locus and closedness of the support.
- `AlgebraicGeometry.Scheme.Modules.surjective_fiberMap_iff_surjective_stalkMap`,
  `AlgebraicGeometry.Scheme.Modules.surjective_stalkMap_iff_exists_epi_restrict`,
  `AlgebraicGeometry.Scheme.Modules.surjective_fiberMap_iff_exists_epi_restrict`,
  `AlgebraicGeometry.Scheme.Modules.surjective_fiberMap_tfae`,
  `AlgebraicGeometry.Scheme.Modules.epi_iff_forall_surjective_stalkMap`: Nakayama local
  epimorphism lifting and pointwise stalk criterion for epimorphisms.
- `AlgebraicGeometry.Scheme.Modules.freeStalkBasis`,
  `AlgebraicGeometry.Scheme.Modules.freeStalkBasis_apply`,
  `AlgebraicGeometry.Scheme.Modules.stalkMap_freeHomEquiv_symm_freeStalkBasis`,
  `AlgebraicGeometry.Scheme.Modules.exists_epi_free_restrict_of_span_fiber_eq_top`: canonical stalk
  basis of a finite free sheaf and local generation from fiber-spanning sections.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace TensorProduct
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### Stalk-fiber Nakayama vanishing, open zero locus, and local epimorphism lifting -/

private lemma epi_restrict_iff_isZero_cokernel_restrict {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) :
    Epi ((restrictFunctor U.ι).map φ) ↔ IsZero ((cokernel φ).restrict U.ι) := by
  let R := restrictFunctor U.ι
  rw [(PreservesCokernel.iso R φ).isZero_iff]
  exact ⟨fun _ ↦ Limits.isZero_cokernel_of_epi (R.map φ),
    fun h ↦ Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_of_tgt (cokernel.π (R.map φ)) 0)⟩

/-- **Nakayama stalk-fiber vanishing.** For a quasi-coherent finite-type `𝒪_X`-module `M`, the
residue fiber `M(x)` vanishes if and only if the stalk `M_x` vanishes. -/
theorem subsingleton_fiber_iff_subsingleton_stalk (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (x : X) :
    Subsingleton (M.fiber x) ↔ Subsingleton (M.presheaf.stalk x) :=
  IsLocalRing.subsingleton_tensorProduct (R := X.presheaf.stalk x) (M := M.presheaf.stalk x)

/-- For a quasi-coherent finite-type `𝒪_X`-module `M`, the stalk `M_x` vanishes if and only if
`M|_U` is a zero object on some open neighborhood `U` of `x`. -/
theorem subsingleton_stalk_iff_exists_isZero_restrict (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (x : X) :
    Subsingleton (M.presheaf.stalk x) ↔ ∃ U : X.Opens, x ∈ U ∧ IsZero (M.restrict U.ι) := by
  constructor
  · intro hsub
    let V : X.Opens := (X.affineCover.f (X.affineCover.idx x)).opensRange
    have hAff : IsAffineOpen V := isAffineOpen_opensRange _
    let vx : V := ⟨x, X.affineCover.covers x⟩
    let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf vx
    let _ := M.moduleSectionStalk vx
    have hloc := M.isLocalizedModule_germₗ vx hAff
    have := M.finite_sections_of_isAffineOpen V hAff
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' Γ(X, V) Γ(M, V)
    let eBasis : Fin n → (Fin n → Γ(X, V)) := fun i ↦ Pi.single i 1
    have hzero : ∀ i : Fin n,
        ∃ c : (hAff.primeIdealOf vx).asIdeal.primeCompl, c • s (eBasis i) = 0 := fun i ↦ by
      obtain ⟨c, hc⟩ := hloc.exists_of_eq (Subsingleton.elim (M.germₗ vx (s (eBasis i)))
        (M.germₗ vx 0))
      exact ⟨c, by simpa using hc⟩
    choose c hc using hzero
    let g : (hAff.primeIdealOf vx).asIdeal.primeCompl := ∏ i : Fin n, c i
    have hgs : ∀ m : Γ(M, V), (g : Γ(X, V)) • m = 0 := by
      intro m
      obtain ⟨a, rfl⟩ := hs m
      have ha : a = ∑ i : Fin n, a i • eBasis i := funext fun j ↦ by simp [eBasis, Pi.single_apply]
      rw [ha, map_sum, Finset.smul_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.map_smul, smul_comm]
      obtain ⟨q, hq⟩ : (c i : Γ(X, V)) ∣ (g : Γ(X, V)) := by
        rw [show (g : Γ(X, V)) = ∏ j : Fin n, (c j : Γ(X, V)) from
          map_prod (Submonoid.subtype _) _ _]
        exact Finset.dvd_prod_of_mem (fun j ↦ (c j : Γ(X, V))) (Finset.mem_univ i)
      rw [hq, mul_comm, mul_smul, show (c i : Γ(X, V)) • s (eBasis i) = 0 from hc i,
        smul_zero, smul_zero]
    let U : X.Opens := X.basicOpen (g : Γ(X, V))
    have hxU : x ∈ U := (hAff.mem_basicOpen_iff_notMem_primeIdealOf vx (g : Γ(X, V))).mpr g.property
    have hAffU : IsAffineOpen U := hAff.basicOpen (g : Γ(X, V))
    have : IsAffine U.toScheme := hAffU
    have hlocU := M.isLocalizedModule_basicOpenRestrict hAff (g : Γ(X, V))
    have hsubU : Subsingleton Γ(M.restrict U.ι, ⊤) := by
      refine subsingleton_iff_forall_eq 0 |>.mpr fun t ↦ ?_
      let tU : Γ(M, U) := M.presheaf.map (eqToHom U.ι_image_top.symm).op t
      obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hmk⟩ :=
        IsLocalizedModule.surj (Submonoid.powers (g : Γ(X, V)))
          (M.basicOpenRestrict (g : Γ(X, V))) tU
      have hu := hlocU.map_units ⟨(g : Γ(X, V)), ⟨1, pow_one _⟩⟩
      have htU : tU = 0 := by
        apply (Module.End.isUnit_iff _).mp (hu.pow (k + 1)) |>.injective
        rw [← map_pow]
        change ((g : Γ(X, V)) ^ (k + 1)) • tU = ((g : Γ(X, V)) ^ (k + 1)) • 0
        rw [smul_zero, pow_succ', mul_smul]
        have hkt : ((g : Γ(X, V)) ^ k) • tU = M.basicOpenRestrict (g : Γ(X, V)) m := hmk
        rw [hkt, ← LinearMap.map_smul, hgs m, map_zero]
      have ht : t = M.presheaf.map (eqToHom U.ι_image_top).op tU := by
        change t = (M.presheaf.map (eqToHom U.ι_image_top.symm).op ≫
          M.presheaf.map (eqToHom U.ι_image_top).op) t
        rw [← Functor.map_comp, eqToHom_op, eqToHom_op, eqToHom_trans, eqToHom_refl,
          M.presheaf.map_id]; rfl
      rw [ht, htU]; exact map_zero _
    refine ⟨U, hxU, ?_⟩
    have hiso0 : IsIso (0 : M.restrict U.ι ⟶ M.restrict U.ι) :=
      isIso_of_bijective_sectionsFunctor_map_top (0 : M.restrict U.ι ⟶ M.restrict U.ι)
        ⟨fun a b _ ↦ @Subsingleton.elim Γ(M.restrict U.ι, ⊤) hsubU a b,
         fun b ↦ ⟨0, @Subsingleton.elim Γ(M.restrict U.ι, ⊤) hsubU _ b⟩⟩
    rw [IsZero.iff_id_eq_zero, ← @IsIso.hom_inv_id _ _ _ _ (0 : M.restrict U.ι ⟶ M.restrict U.ι)
      hiso0, zero_comp]
  · rintro ⟨U, hxU, hZero⟩
    let ux : U.toScheme := ⟨x, hxU⟩
    exact @Equiv.subsingleton _ _
      (restrictStalkAddEquiv U.ι ux M).toEquiv.symm
      (subsingleton_stalk_of_isZero hZero ux)

/-- For a quasi-coherent finite-type `𝒪_X`-module `M`, the residue fiber `M(x)` vanishes if and
only if `M|_U` is a zero object on some open neighborhood `U` of `x`. -/
theorem subsingleton_fiber_iff_exists_isZero_restrict (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (x : X) :
    Subsingleton (M.fiber x) ↔ ∃ U : X.Opens, x ∈ U ∧ IsZero (M.restrict U.ι) :=
  (subsingleton_fiber_iff_subsingleton_stalk M x).trans
    (subsingleton_stalk_iff_exists_isZero_restrict M x)

/-- Three-way equivalence of fiber vanishing, stalk vanishing, and open-neighborhood vanishing for
a quasi-coherent finite-type `𝒪_X`-module `M` at `x : X`. -/
theorem subsingleton_fiber_tfae (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (x : X) :
    List.TFAE [Subsingleton (M.fiber x), Subsingleton (M.presheaf.stalk x),
      ∃ U : X.Opens, x ∈ U ∧ IsZero (M.restrict U.ι)] := by
  tfae_have 1 ↔ 2 := subsingleton_fiber_iff_subsingleton_stalk M x
  tfae_have 2 ↔ 3 := subsingleton_stalk_iff_exists_isZero_restrict M x
  tfae_finish

/-- The zero locus `{y : X | Subsingleton (M.presheaf.stalk y)}` of a quasi-coherent finite-type
`𝒪_X`-module `M` is open in `X`. -/
theorem isOpen_setOf_subsingleton_stalk (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    IsOpen {y : X | Subsingleton (M.presheaf.stalk y)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hxU, hZero⟩ := (subsingleton_stalk_iff_exists_isZero_restrict M x).mp hx
  exact ⟨U, fun y hy ↦ (subsingleton_stalk_iff_exists_isZero_restrict M y).mpr ⟨U, hy, hZero⟩,
    U.isOpen, hxU⟩

/-- The fiber-vanishing locus `{y : X | Subsingleton (M.fiber y)}` of a quasi-coherent finite-type
`𝒪_X`-module `M` is open in `X`. -/
theorem isOpen_setOf_subsingleton_fiber (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    IsOpen {y : X | Subsingleton (M.fiber y)} := by
  rw [show {y : X | Subsingleton (M.fiber y)} = {y : X | Subsingleton (M.presheaf.stalk y)} from
    Set.ext fun y ↦ subsingleton_fiber_iff_subsingleton_stalk M y]
  exact isOpen_setOf_subsingleton_stalk M

/-- The set-theoretic stalk support `{y : X | Nontrivial (M.presheaf.stalk y)}` of a
quasi-coherent finite-type `𝒪_X`-module `M` is closed in `X`. -/
theorem isClosed_setOf_nontrivial_stalk_of_isFiniteType (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] :
    IsClosed {y : X | Nontrivial (M.presheaf.stalk y)} := by
  rw [← isOpen_compl_iff, show {y : X | Nontrivial (M.presheaf.stalk y)}ᶜ =
      {y : X | Subsingleton (M.presheaf.stalk y)} from
    Set.ext fun _ ↦ not_nontrivial_iff_subsingleton]
  exact isOpen_setOf_subsingleton_stalk M

/-- The fiber support `{y : X | Nontrivial (M.fiber y)}` of a quasi-coherent finite-type
`𝒪_X`-module `M` is closed in `X`. -/
theorem isClosed_setOf_nontrivial_fiber (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    IsClosed {y : X | Nontrivial (M.fiber y)} := by
  rw [← isOpen_compl_iff, show {y : X | Nontrivial (M.fiber y)}ᶜ =
      {y : X | Subsingleton (M.fiber y)} from Set.ext fun _ ↦ not_nontrivial_iff_subsingleton]
  exact isOpen_setOf_subsingleton_fiber M

/-- **Nakayama surjectivity criterion.** For `φ : M ⟶ N` with `M` and `N` quasi-coherent and `N`
of finite type, `fiberMap φ x` is surjective if and only if `stalkMap φ x` is surjective. -/
theorem surjective_fiberMap_iff_surjective_stalkMap {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] [N.IsFiniteType] (φ : M ⟶ N) (x : X) :
    Function.Surjective (fiberMap φ x) ↔ Function.Surjective (stalkMap φ x) := by
  have : (cokernel φ).IsFiniteType := isFiniteType_of_epi (cokernel.π φ)
  rw [surjective_fiberMap_iff_subsingleton_cokernel_fiber,
    surjective_stalkMap_iff_subsingleton_cokernel_stalk]
  exact subsingleton_fiber_iff_subsingleton_stalk (cokernel φ) x

/-- For `φ : M ⟶ N` with `M` and `N` quasi-coherent and `N` of finite type, `stalkMap φ x` is
surjective if and only if `φ|_U` is an epimorphism on some open neighborhood `U` of `x`. -/
theorem surjective_stalkMap_iff_exists_epi_restrict {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] [N.IsFiniteType] (φ : M ⟶ N) (x : X) :
    Function.Surjective (stalkMap φ x) ↔
      ∃ U : X.Opens, x ∈ U ∧ Epi ((restrictFunctor U.ι).map φ) := by
  have : (cokernel φ).IsFiniteType := isFiniteType_of_epi (cokernel.π φ)
  rw [surjective_stalkMap_iff_subsingleton_cokernel_stalk,
    subsingleton_stalk_iff_exists_isZero_restrict]
  exact exists_congr fun U ↦ and_congr_right fun _ ↦
    (epi_restrict_iff_isZero_cokernel_restrict φ U).symm

/-- For `φ : M ⟶ N` with `M` and `N` quasi-coherent and `N` of finite type, `fiberMap φ x` is
surjective if and only if `φ|_U` is an epimorphism on some open neighborhood `U` of `x`. -/
theorem surjective_fiberMap_iff_exists_epi_restrict {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] [N.IsFiniteType] (φ : M ⟶ N) (x : X) :
    Function.Surjective (fiberMap φ x) ↔
      ∃ U : X.Opens, x ∈ U ∧ Epi ((restrictFunctor U.ι).map φ) :=
  (surjective_fiberMap_iff_surjective_stalkMap φ x).trans
    (surjective_stalkMap_iff_exists_epi_restrict φ x)

/-- Three-way equivalence of fiber surjectivity, stalk surjectivity, and open-neighborhood
epimorphism lifting for `φ : M ⟶ N` with `M`, `N` quasi-coherent and `N` of finite type. -/
theorem surjective_fiberMap_tfae {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    [N.IsFiniteType] (φ : M ⟶ N) (x : X) :
    List.TFAE [Function.Surjective (fiberMap φ x), Function.Surjective (stalkMap φ x),
      ∃ U : X.Opens, x ∈ U ∧ Epi ((restrictFunctor U.ι).map φ)] := by
  tfae_have 1 ↔ 2 := surjective_fiberMap_iff_surjective_stalkMap φ x
  tfae_have 2 ↔ 3 := surjective_stalkMap_iff_exists_epi_restrict φ x
  tfae_finish

/-- A morphism `φ : M ⟶ N` in `X.Modules` is an epimorphism if and only if `stalkMap φ y` is
surjective at every point `y : X`. -/
theorem epi_iff_forall_surjective_stalkMap {M N : X.Modules} (φ : M ⟶ N) :
    Epi φ ↔ ∀ y : X, Function.Surjective (stalkMap φ y) := by
  have h0 : Epi φ ↔ IsZero (cokernel φ) :=
    ⟨fun _ ↦ Limits.isZero_cokernel_of_epi φ,
     fun h ↦ Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_of_tgt (cokernel.π φ) 0)⟩
  rw [h0]
  refine ⟨fun hZero y ↦ ?_, fun hsurj ↦ ?_⟩
  · rw [surjective_stalkMap_iff_subsingleton_cokernel_stalk]
    exact subsingleton_stalk_of_isZero hZero y
  · rw [IsZero.iff_id_eq_zero]
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      TopCat.Presheaf.section_ext
        (⟨(cokernel φ).presheaf, (cokernel φ).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X)
        U s 0 fun y _ ↦ ?_
    have hsub := (surjective_stalkMap_iff_subsingleton_cokernel_stalk φ y).mp (hsurj y)
    exact @Subsingleton.elim _ hsub _ _

/-- Canonical `𝒪_{X, x}`-basis of the stalk of `(FiniteLocallyFreeSheaf.free X I).obj` at `x : X`,
indexed by `I`. -/
def freeStalkBasis (I : Type u) [Finite I] (x : X) :
    Module.Basis I (X.presheaf.stalk x)
      (((FiniteLocallyFreeSheaf.free X I).obj).presheaf.stalk x) := by
  let F : X.Modules := (FiniteLocallyFreeSheaf.free X I).obj
  let U : X.Opens := (X.affineCover.f (X.affineCover.idx x)).opensRange
  let ux : U := ⟨x, X.affineCover.covers x⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ux
  let _ := F.moduleSectionStalk ux
  have := F.isScalarTower_sectionStalk ux
  let bU : Module.Basis I Γ(X, U) Γ(F, U) :=
    TauCeti.SheafOfModules.freeBasis (R := X.sheaf) I (op U)
  exact (Module.Basis.baseChange (R := Γ(X, U)) (X.presheaf.stalk ux) bU).map
    (IsBaseChange.equiv (F.isBaseChange_germₗ ux (isAffineOpen_opensRange _)))

/-- The `i`-th element of `freeStalkBasis I x` is the germ at `x` of the `i`-th canonical global
section `SheafOfModules.freeSection i`. -/
@[simp]
lemma freeStalkBasis_apply (I : Type u) [Finite I] (x : X) (i : I) :
    freeStalkBasis I x i =
      ((FiniteLocallyFreeSheaf.free X I).obj).presheaf.germ ⊤ x (Opens.mem_top x)
        (sectionsEquivTop ((FiniteLocallyFreeSheaf.free X I).obj : X.Modules)
          (SheafOfModules.freeSection (R := X.ringCatSheaf) i)) := by
  let F : X.Modules := (FiniteLocallyFreeSheaf.free X I).obj
  let U : X.Opens := (X.affineCover.f (X.affineCover.idx x)).opensRange
  let ux : U := ⟨x, X.affineCover.covers x⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ux
  let _ := F.moduleSectionStalk ux
  have := F.isScalarTower_sectionStalk ux
  let bU : Module.Basis I Γ(X, U) Γ(F, U) :=
    TauCeti.SheafOfModules.freeBasis (R := X.sheaf) I (op U)
  change (IsBaseChange.equiv (F.isBaseChange_germₗ ux (isAffineOpen_opensRange _)))
      ((Module.Basis.baseChange (R := Γ(X, U)) (X.presheaf.stalk ux) bU) i) = _
  rw [Module.Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul, F.germₗ_apply]
  have hbU : bU i = (SheafOfModules.freeSection (R := X.ringCatSheaf) i).val (op U) :=
    TauCeti.SheafOfModules.freeBasis_apply (R := X.sheaf) I (op U) i
  have htop : sectionsEquivTop F (SheafOfModules.freeSection (R := X.ringCatSheaf) i) =
      (SheafOfModules.freeSection (R := X.ringCatSheaf) i).val (op ⊤) :=
    F.sectionsEquivTop_apply (SheafOfModules.freeSection (R := X.ringCatSheaf) i)
  have hres : F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (sectionsEquivTop F (SheafOfModules.freeSection (R := X.ringCatSheaf) i)) =
      (SheafOfModules.freeSection (R := X.ringCatSheaf) i).val (op U) :=
    (congrArg (F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) htop).trans
      (PresheafOfModules.sections_property
        (SheafOfModules.freeSection (R := X.ringCatSheaf) i) (homOfLE le_top).op)
  rw [hbU, ← hres]
  exact F.presheaf.germ_res_apply (homOfLE le_top) x ux.property _

/-- Action of `stalkMap (M.freeHomEquiv.symm s) x` on the canonical basis element
`freeStalkBasis I x i`. -/
lemma stalkMap_freeHomEquiv_symm_freeStalkBasis (M : X.Modules) {I : Type u} [Finite I]
    (s : I → M.sections) (φ : (FiniteLocallyFreeSheaf.free X I).obj ⟶ M)
    (hφ : φ = M.freeHomEquiv.symm s) (x : X) (i : I) :
    stalkMap φ x (freeStalkBasis I x i) =
      M.presheaf.germ ⊤ x (Opens.mem_top x) (M.sectionsEquivTop (s i)) := by
  let F : X.Modules := (FiniteLocallyFreeSheaf.free X I).obj
  rw [freeStalkBasis_apply, stalkMap_germ]
  have h1 : M.sectionsEquivTop (SheafOfModules.sectionsMap φ
      (SheafOfModules.freeSection (R := X.ringCatSheaf) i)) =
      φ.app ⊤ (sectionsEquivTop F (SheafOfModules.freeSection (R := X.ringCatSheaf) i)) :=
    sectionsEquivTop_sectionsMap F φ (SheafOfModules.freeSection (R := X.ringCatSheaf) i)
  have h2 : SheafOfModules.sectionsMap φ (SheafOfModules.freeSection (R := X.ringCatSheaf) i) =
      s i :=
    (SheafOfModules.freeHomEquiv_apply (M := M) φ i).symm.trans
      (by rw [hφ]; exact congrFun (M.freeHomEquiv.apply_symm_apply s) i)
  rw [h2] at h1
  exact congrArg (M.presheaf.germ ⊤ x (Opens.mem_top x)) h1.symm

private lemma span_stalk_eq_top_of_span_fiber_eq_top (N : X.Modules) [N.IsQuasicoherent]
    [N.IsFiniteType] {V : X.Opens} {x : X} (hxV : x ∈ V) {I : Type u} (s : I → Γ(N, V))
    (hspan : Submodule.span (X.residueField x)
      (Set.range fun i ↦ (1 : X.residueField x) ⊗ₜ[X.presheaf.stalk x]
        N.presheaf.germ V x hxV (s i)) = ⊤) :
    Submodule.span (X.presheaf.stalk x)
      (Set.range fun i ↦ N.presheaf.germ V x hxV (s i)) = ⊤ := by
  let S := Submodule.span (X.presheaf.stalk x) (Set.range fun i ↦ N.presheaf.germ V x hxV (s i))
  have hsubQ :
      Subsingleton (X.residueField x ⊗[X.presheaf.stalk x] (N.presheaf.stalk x ⧸ S)) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [ha, hb, add_zero]
    | tmul κ q =>
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S q
      have hm_fib : κ ⊗ₜ[X.presheaf.stalk x] m ∈
          Submodule.span (X.residueField x)
            (Set.range fun i ↦ (1 : X.residueField x) ⊗ₜ[X.presheaf.stalk x]
              N.presheaf.germ V x hxV (s i)) := by
        rw [hspan]; exact Submodule.mem_top
      have hkill : ∀ w ∈ Submodule.span (X.residueField x)
          (Set.range fun i ↦ (1 : X.residueField x) ⊗ₜ[X.presheaf.stalk x]
            N.presheaf.germ V x hxV (s i)),
          (S.mkQ.baseChange (X.residueField x)) w = 0 := fun w hw ↦
        Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ by
          rw [← hi, LinearMap.baseChange_tmul, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨i, rfl⟩), tmul_zero])
          (map_zero _) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [LinearMap.map_smul, ha, smul_zero]) hw
      exact hkill (κ ⊗ₜ[X.presheaf.stalk x] m) hm_fib
  exact Submodule.Quotient.subsingleton_iff.mp
    ((IsLocalRing.subsingleton_tensorProduct (R := X.presheaf.stalk x)
      (M := N.presheaf.stalk x ⧸ S)).mp hsubQ)

/-- **Local generation from fiber-spanning sections.** Let `N` be a quasi-coherent finite-type
`𝒪_X`-module and let `s : I → Γ(N, V)` be a finite family of sections over an open neighborhood
`V ∋ x` whose residue classes `1 ⊗ₜ germ_x(s i)` span `N.fiber x` over `κ(x)`. Then there exists an
open neighborhood `U ≤ V` of `x` on which the restricted sections `s i |_U` generate `N|_U`. -/
theorem exists_epi_free_restrict_of_span_fiber_eq_top (N : X.Modules) [N.IsQuasicoherent]
    [N.IsFiniteType] {V : X.Opens} {x : X} (hxV : x ∈ V) {I : Type u} [Finite I]
    (s : I → Γ(N, V))
    (hspan : Submodule.span (X.residueField x)
      (Set.range fun i ↦ (1 : X.residueField x) ⊗ₜ[X.presheaf.stalk x]
        N.presheaf.germ V x hxV (s i)) = ⊤) :
    ∃ (U : X.Opens) (hUV : U ≤ V), x ∈ U ∧
      Epi (C := U.toScheme.Modules)
        ((N.restrict U.ι).freeHomEquiv.symm fun i ↦
          (N.restrict U.ι).sectionsEquivTop.symm
            (N.presheaf.map (homOfLE (U.ι_image_top.trans_le hUV)).op (s i))) := by
  let NV : V.toScheme.Modules := N.restrict V.ι
  let F : V.toScheme.Modules := (FiniteLocallyFreeSheaf.free V.toScheme I).obj
  let sV : I → NV.sections := fun i ↦
    NV.sectionsEquivTop.symm (N.presheaf.map (homOfLE (V.ι_image_top.trans_le le_rfl)).op (s i))
  let ψ : F ⟶ NV := NV.freeHomEquiv.symm sV
  let vx : V.toScheme := ⟨x, hxV⟩
  have hspan_stalk : Submodule.span (X.presheaf.stalk (V.ι vx))
      (Set.range fun i ↦ N.presheaf.germ V (V.ι vx) vx.property (s i)) = ⊤ :=
    span_stalk_eq_top_of_span_fiber_eq_top N hxV s hspan
  have hsurj_stalk : Function.Surjective (stalkMap ψ vx) := by
    intro mV
    let e := restrictStalkAddEquiv V.ι vx N
    have hm : e mV ∈ Submodule.span (X.presheaf.stalk (V.ι vx))
        (Set.range fun i ↦ N.presheaf.germ V (V.ι vx) vx.property (s i)) := by
      rw [hspan_stalk]; exact Submodule.mem_top
    suffices himg : ∀ z ∈ Submodule.span (X.presheaf.stalk (V.ι vx))
        (Set.range fun i ↦ N.presheaf.germ V (V.ι vx) vx.property (s i)),
        ∃ w, e (stalkMap ψ vx w) = z by
      obtain ⟨w, hw⟩ := himg (e mV) hm; exact ⟨w, e.injective hw⟩
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      refine ⟨freeStalkBasis I vx i, ?_⟩
      rw [stalkMap_freeHomEquiv_symm_freeStalkBasis NV sV ψ rfl vx i]
      have hsV : NV.sectionsEquivTop (sV i) =
          N.presheaf.map (homOfLE (V.ι_image_top.trans_le le_rfl)).op (s i) :=
        NV.sectionsEquivTop.apply_symm_apply _
      rw [hsV]; exact restrictStalkAddEquiv_germ_top V vx N le_rfl (s i)
    · exact ⟨0, by rw [LinearMap.map_zero, map_zero]⟩
    · rintro a b _ _ ⟨wa, hwa⟩ ⟨wb, hwb⟩
      exact ⟨wa + wb, by rw [LinearMap.map_add, map_add, hwa, hwb]⟩
    · rintro r a _ ⟨wa, hwa⟩
      let eR := openImmersionStalkRingEquiv V.ι vx
      refine ⟨eR.symm r • wa, ?_⟩
      rw [LinearMap.map_smul]
      have hsm := restrictStalkAddEquiv_smul V.ι vx N (eR.symm r) (stalkMap ψ vx wa)
      have hr : (eR : V.toScheme.presheaf.stalk vx →+* X.presheaf.stalk (V.ι vx)) (eR.symm r) = r :=
        eR.apply_symm_apply r
      rw [hr] at hsm; exact hsm.trans (congrArg (r • ·) hwa)
  obtain ⟨W, hxW, hepiW⟩ := (surjective_stalkMap_iff_exists_epi_restrict ψ vx).mp hsurj_stalk
  let U : X.Opens := V.ι ''ᵁ W
  have hUV : U ≤ V := V.ι_image_le W
  let NU : U.toScheme.Modules := N.restrict U.ι
  let sU : I → NU.sections := fun i ↦
    NU.sectionsEquivTop.symm (N.presheaf.map (homOfLE (U.ι_image_top.trans_le hUV)).op (s i))
  let targetHom : (FiniteLocallyFreeSheaf.free U.toScheme I).obj ⟶ NU := NU.freeHomEquiv.symm sU
  refine ⟨U, hUV, ⟨vx, hxW, rfl⟩, ?_⟩
  change Epi targetHom
  rw [epi_iff_forall_surjective_stalkMap]
  intro u nu
  let w : V.toScheme := ⟨u.val, hUV u.property⟩
  let w1 : W.toScheme := ⟨w, by
    obtain ⟨w', hw', hwu⟩ := u.property; exact (Subtype.ext hwu : w' = w) ▸ hw'⟩
  let eU := restrictStalkAddEquiv U.ι u N
  let eV := restrictStalkAddEquiv V.ι w N
  let nuX : N.presheaf.stalk (V.ι w) := eU nu
  let nw' : NV.presheaf.stalk (W.ι w1) := eV.symm nuX
  obtain ⟨mw1, hmw1⟩ := (epi_iff_forall_surjective_stalkMap _).mp hepiW w1
    ((restrictStalkAddEquiv W.ι w1 NV).symm nw')
  let mw : F.presheaf.stalk w := restrictStalkAddEquiv W.ι w1 F mw1
  have hmw : stalkMap ψ w mw = eV.symm nuX := by
    have hcomm : restrictStalkAddEquiv W.ι w1 NV (stalkMap ((restrictFunctor W.ι).map ψ) w1 mw1) =
        stalkMap ψ (W.ι w1) mw := restrictStalkAddEquiv_stalkMap W.ι ψ w1 mw1
    rw [hmw1, AddEquiv.apply_symm_apply] at hcomm; exact hcomm.symm
  let _ : Fintype I := Fintype.ofFinite I
  let rX : I → X.presheaf.stalk (U.ι u) :=
    fun i ↦ openImmersionStalkRingEquiv V.ι w ((freeStalkBasis I w).repr mw i)
  let rU : I → U.toScheme.presheaf.stalk u :=
    fun i ↦ (openImmersionStalkRingEquiv U.ι u).symm (rX i)
  refine ⟨∑ i : I, rU i • freeStalkBasis I u i, eU.injective ?_⟩
  have hLHS : eU (stalkMap targetHom u (∑ i : I, rU i • freeStalkBasis I u i)) =
      ∑ i : I, rX i • N.presheaf.germ V (U.ι u) (hUV u.property) (s i) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, restrictStalkAddEquiv_smul,
      show (openImmersionStalkRingEquiv U.ι u :
        U.toScheme.presheaf.stalk u →+* X.presheaf.stalk (U.ι u)) (rU i) = rX i from
        (openImmersionStalkRingEquiv U.ι u).apply_symm_apply (rX i),
      stalkMap_freeHomEquiv_symm_freeStalkBasis NU sU targetHom rfl u i]
    have hsU : NU.sectionsEquivTop (sU i) =
        N.presheaf.map (homOfLE (U.ι_image_top.trans_le hUV)).op (s i) :=
      NU.sectionsEquivTop.apply_symm_apply _
    rw [hsU]; exact congrArg (rX i • ·) (restrictStalkAddEquiv_germ_top U u N hUV (s i))
  have hRHS : eV (stalkMap ψ w mw) =
      ∑ i : I, rX i • N.presheaf.germ V (U.ι u) (hUV u.property) (s i) := by
    conv_lhs => rw [← (freeStalkBasis I w).sum_repr mw]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, restrictStalkAddEquiv_smul,
      stalkMap_freeHomEquiv_symm_freeStalkBasis NV sV ψ rfl w i]
    have hsV : NV.sectionsEquivTop (sV i) =
        N.presheaf.map (homOfLE (V.ι_image_top.trans_le le_rfl)).op (s i) :=
      NV.sectionsEquivTop.apply_symm_apply _
    rw [hsV, restrictStalkAddEquiv_germ_top V w N le_rfl (s i)]; rfl
  exact hLHS.trans (hRHS.symm.trans (by rw [hmw]; exact eV.apply_symm_apply nuX))

end AlgebraicGeometry.Scheme.Modules

end
