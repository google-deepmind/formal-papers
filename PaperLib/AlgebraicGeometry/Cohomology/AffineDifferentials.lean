module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.RingTheory.Kaehler.DeRham
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Affine Exterior Differentials, Local Trivializations, and Exactness Transfer

This module collects geometric sheaf-theoretic ingredients used by the Deligne–Illusie Frobenius
descent bridge: affine exterior-differential section identifications and restriction naturality,
local trivializations of tensor products with invertible sheaves, cohomology vanishing transfer
along degreewise additive equivalences, and vanishing and quasi-coherence of relative exterior
differential sheaves.

## Main declarations

* `extDiff`: sheaf of relative exterior `b`-forms `Ω^b_{X/R} := ⋀^b Ω^1_{X/R}` on a scheme `X`
  over `Spec R`.
* `resAlgHom`: the `R`-algebra restriction homomorphism `Γ(X, U) →ₐ[R] Γ(X, V)` for `V ≤ U`.
* `exteriorDifferentialsSectionsEquiv`, `exteriorDifferentialsSectionsEquiv_naturality`:
  `Γ(X, U)`-linear identification `⋀[Γ(X, U)]^b Ω[Γ(X, U)⁄R] ≃ₗ[Γ(X, U)] Γ(Ω^b_{X/R}, U)` on
  affine opens and its naturality with respect to affine open inclusions `V ≤ U`.
* `tensorSectionsEquivOfNonvanishing`, `tensorSectionsEquivOfNonvanishing_apply`,
  `npowSection_smul`: local trivialization of sections of `M ⊗ N` via a nowhere-vanishing section
  of an invertible sheaf `N` and scaling of tensor-power sections.
* `subsingleton_homology_iff_of_addEquiv`: degreewise additive equivalences commuting with
  differentials preserve cohomology vanishing in every degree.
* `isZero_extDiff_of_lt`, `isQuasicoherent_extDiff`, `isZero_tensor_of_isZero_left`,
  `subsingleton_cohomology_of_isZero`: vanishing above the relative dimension and quasi-coherence
  of `Ω^b_{X/R}` for smooth morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry KaehlerDifferential

universe u

namespace AlgebraicGeometry.Cohomology.AffineDifferentials

/-! ### 1. Affine Sections of Exterior Differential Forms and Restriction Naturality -/

section AffineExteriorDifferentials

/-- The sheaf of relative exterior `b`-forms `Ω^b_{X/R} := ⋀^b Ω^1_{X/R}` on a scheme `X` over
`Spec R`. -/
noncomputable abbrev extDiff (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (b : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf b).obj (X.relativeDifferentials R)

/-- The `R`-algebra restriction homomorphism `Γ(X, U) →ₐ[R] Γ(X, V)` for an inclusion `V ≤ U`
of opens on a scheme `X` over `Spec R`. -/
@[expose] noncomputable def resAlgHom (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (U V : X.Opens) (hVU : V ≤ U) :
    let _ : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    let _ : Algebra R Γ(X, V) :=
      ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  let _ : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let _ : Algebra R Γ(X, V) :=
    ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  { toRingHom := (X.presheaf.map (homOfLE hVU).op).hom
    commutes' := fun r ↦ by
      have hn := congrArg (fun f ↦ f.hom r)
        ((X.baseRingToStructurePresheaf R).naturality (homOfLE hVU).op)
      simpa only [RingHom.toFun_eq_coe, RingHom.algebraMap_toAlgebra, Functor.const_obj_obj,
        Functor.const_obj_map, Category.id_comp, CommRingCat.hom_comp, RingHom.comp_apply] using
        hn.symm }

/-- Over an affine open `U`, the `Γ(X, U)`-linear isomorphism identifying the `b`-th exterior
power of the Kähler differentials `⋀^b Ω[Γ(X, U)⁄R]` with `Γ(Ω^b_{X/R}, U)`. -/
noncomputable def exteriorDifferentialsSectionsEquiv (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (b : ℕ) (U : X.affineOpens) :
    let _ : Algebra R Γ(X, U.val) :=
      ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    ↥(⋀[Γ(X, U.val)]^b Ω[Γ(X, U.val)⁄R]) ≃ₗ[Γ(X, U.val)] Γ(extDiff R X b, U.val) :=
  let _ : Algebra R Γ(X, U.val) :=
    ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let _ : U.property.fromSpec.IsOver (Spec (.of R)) := isOver_fromSpec R X U
  let _ : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  let M : ModuleCat.{u} Γ(X, U.val) := ModuleCat.of Γ(X, U.val) Ω[Γ(X, U.val)⁄R]
  let e1 : M.exteriorPower b ≅ moduleSpecΓFunctor.obj (tilde (M.exteriorPower b)) :=
    tilde.isoTop (M.exteriorPower b)
  let e2 : tilde (M.exteriorPower b) ≅
      (SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf b).obj (tilde M) :=
    tildeExteriorPowerIso b M
  let e3 : (SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf b).obj (tilde M) ≅
      (SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf b).obj
        ((X.relativeDifferentials R).restrict U.property.fromSpec) :=
    (SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf b).mapIso
      ((relativeDifferentialsSpecIso R Γ(X, U.val)).symm ≪≫
        (relativeDifferentialsRestrictIso R U.property.fromSpec).symm)
  let e4 : (SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf b).obj
        ((X.relativeDifferentials R).restrict U.property.fromSpec) ≅
      (extDiff R X b).restrict U.property.fromSpec :=
    (restrictExteriorPowerIso U.property.fromSpec b).app (X.relativeDifferentials R)
  (e1 ≪≫ moduleSpecΓFunctor.mapIso (e2 ≪≫ e3 ≪≫ e4)).toLinearEquiv.trans
    ((extDiff R X b).fromSpecSectionsEquiv U.property).symm

private lemma restrictExteriorPowerIso_hom_app_exteriorPowerMk {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (b : ℕ) (W : Y.Opens)
    (m : Fin b → Γ(M.restrict f, W)) :
    ((restrictExteriorPowerIso f b).hom.app M).val.app (.op W)
        ((M.restrict f).exteriorPowerMk (R := Y.sheaf) (.op W) m) =
      M.exteriorPowerMk (R := X.sheaf) (.op (f ''ᵁ W)) m := by
  rw [restrictExteriorPowerIso_hom_app]
  exact SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := Y.sheaf) (R := X.sheaf) (Scheme.Modules.restrictRingCatSheafHom f) b M (.op W) m

private lemma exteriorDifferentialsSectionsEquiv_ιMulti_D (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] (b : ℕ) (U : X.affineOpens)
    (a : Fin b → Γ(X, U.val)) :
    let _ : Algebra R Γ(X, U.val) :=
      ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    exteriorDifferentialsSectionsEquiv R X b U
        (exteriorPower.ιMulti Γ(X, U.val) b (fun i ↦ KaehlerDifferential.D R Γ(X, U.val) (a i))) =
      (X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (.op U.val)
        (fun i ↦ (X.universalDerivation R).d (X := op U.val) (a i)) := by
  let _ : Algebra R Γ(X, U.val) :=
    ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let _ : U.property.fromSpec.IsOver (Spec (.of R)) := isOver_fromSpec R X U
  have _ : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  let M : ModuleCat.{u} Γ(X, U.val) := ModuleCat.of Γ(X, U.val) Ω[Γ(X, U.val)⁄R]
  let φ : tilde M ⟶ (X.relativeDifferentials R).restrict U.property.fromSpec :=
    (relativeDifferentialsSpecIso R Γ(X, U.val)).inv ≫
      (relativeDifferentialsRestrictIso R U.property.fromSpec).inv
  have hImg : U.property.fromSpec ''ᵁ ⊤ = U.val := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.property.opensRange_fromSpec]
  have ha (i : Fin b) :
      (U.property.fromSpec.appIso ⊤).inv (algebraMap Γ(X, U.val) Γ(Spec Γ(X, U.val), ⊤) (a i)) =
        X.presheaf.map (homOfLE hImg.le).op (a i) := by
    have h0 := ConcreteCategory.congr_hom (U.property.presheaf_map_fromSpec_appIso_hom ⊤) (a i)
    simp only [ConcreteCategory.comp_apply] at h0
    exact (congrArg (U.property.fromSpec.appIso ⊤).inv h0.symm).trans
      (Iso.hom_inv_id_apply _ _)
  have hφ (i : Fin b) :
      φ.val.app (.op ⊤) (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i))) =
        (X.relativeDifferentials R).presheaf.map (homOfLE hImg.le).op
          ((X.universalDerivation R).d (X := op U.val) (a i)) := by
    change (relativeDifferentialsRestrictIso R U.property.fromSpec).inv.app ⊤
        ((relativeDifferentialsSpecIso R Γ(X, U.val)).inv.val.app (.op ⊤)
          (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i)))) = _
    rw [relativeDifferentialsSpecIso_inv_app_toOpen, relativeDifferentialsRestrictIso_inv_app_d, ha]
    exact (X.universalDerivation R).d_map (homOfLE hImg.le).op (a i)
  dsimp only [exteriorDifferentialsSectionsEquiv]
  refine (LinearEquiv.trans_apply ..).trans ((LinearEquiv.symm_apply_eq _).mpr ?_)
  refine Eq.trans ?_ (Scheme.Modules.fromSpecSectionsEquiv_apply _ _ _).symm
  let f2 := (tildeExteriorPowerIso b M).hom.val.app (.op ⊤)
  let f3 := ((SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf b).map φ).val.app (.op ⊤)
  let f4 := ((restrictExteriorPowerIso U.property.fromSpec b).hom.app
    (X.relativeDifferentials R)).val.app (.op ⊤)
  have hstep1 :
      f2 (tilde.toOpen (M.exteriorPower b) ⊤
            (ModuleCat.exteriorPower.mk (fun i ↦ KaehlerDifferential.D R Γ(X, U.val) (a i)))) =
        (tilde M).exteriorPowerMk (R := (Spec Γ(X, U.val)).sheaf) (.op ⊤)
          (fun i ↦ tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i))) :=
    tildeExteriorPowerIso_hom_toOpen_mk b M ⊤ (fun i ↦ KaehlerDifferential.D R Γ(X, U.val) (a i))
  have hstep2 :
      f3 ((tilde M).exteriorPowerMk (R := (Spec Γ(X, U.val)).sheaf) (.op ⊤)
            (fun i ↦ tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i)))) =
        ((X.relativeDifferentials R).restrict U.property.fromSpec).exteriorPowerMk
          (R := (Spec Γ(X, U.val)).sheaf) (.op ⊤)
          (fun i ↦ φ.val.app (.op ⊤)
            (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i)))) :=
    SheafOfModules.exteriorPower_map_val_app_mk b φ (.op ⊤) _
  have hstep3 :
      f4 (((X.relativeDifferentials R).restrict U.property.fromSpec).exteriorPowerMk
            (R := (Spec Γ(X, U.val)).sheaf) (.op ⊤)
            (fun i ↦ φ.val.app (.op ⊤)
              (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i))))) =
        (X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf)
          (.op (U.property.fromSpec ''ᵁ ⊤))
          (fun i ↦ φ.val.app (.op ⊤)
            (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i)))) :=
    restrictExteriorPowerIso_hom_app_exteriorPowerMk U.property.fromSpec
      (X.relativeDifferentials R) b ⊤
      (fun i ↦ φ.val.app (.op ⊤) (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i))))
  have hstep4 :
      (X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf)
          (.op (U.property.fromSpec ''ᵁ ⊤))
          (fun i ↦ φ.val.app (.op ⊤)
            (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.val) (a i)))) =
        (X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf)
          (.op (U.property.fromSpec ''ᵁ ⊤))
          (fun i ↦ (X.relativeDifferentials R).presheaf.map (homOfLE hImg.le).op
            ((X.universalDerivation R).d (X := op U.val) (a i))) :=
    congrArg
      ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf)
        (.op (U.property.fromSpec ''ᵁ ⊤)))
      (funext hφ)
  have hrhs := SheafOfModules.exteriorPower_obj_map_mk (R := X.sheaf)
    (X.relativeDifferentials R) (n := b) (homOfLE hImg.le).op
    (fun i ↦ (X.universalDerivation R).d (X := op U.val) (a i))
  have hchain :
      f4 (f3 (f2 (tilde.toOpen (M.exteriorPower b) ⊤
        (ModuleCat.exteriorPower.mk (fun i ↦ KaehlerDifferential.D R Γ(X, U.val) (a i)))))) =
      (extDiff R X b).presheaf.map (homOfLE hImg.le).op
        ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (.op U.val)
          (fun i ↦ (X.universalDerivation R).d (X := op U.val) (a i))) :=
    (((congrArg f4 ((congrArg f3 hstep1).trans hstep2)).trans hstep3).trans hstep4).trans hrhs.symm
  exact hchain

private lemma span_ιMulti_D_eq_top {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (b : ℕ) :
    Submodule.span S
        {x : ↥(⋀[S]^b Ω[S⁄R]) |
          ∃ a : Fin b → S, x = exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))} =
      ⊤ := by
  let T : Submodule S ↥(⋀[S]^b Ω[S⁄R]) := Submodule.span S
    {x : ↥(⋀[S]^b Ω[S⁄R]) |
      ∃ a : Fin b → S, x = exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))}
  rw [eq_top_iff, ← exteriorPower.ιMulti_span (R := S) (M := Ω[S⁄R]) (n := b), Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have haux : ∀ (k : ℕ) (hk : k ≤ b) (w : Fin b → Ω[S⁄R]),
      (∀ i : Fin b, k ≤ i.val → ∃ a : S, w i = KaehlerDifferential.D R S a) →
      exteriorPower.ιMulti S b w ∈ T := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      choose a ha using fun i : Fin b ↦ hw i (Nat.zero_le _)
      refine Submodule.subset_span ⟨a, ?_⟩
      congr 1; funext i; exact ha i
    | succ k ih =>
      intro hk w hw
      let idx : Fin b := ⟨k, Nat.lt_of_succ_le hk⟩
      have hwk : w idx ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      have hrec : ∀ z ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)),
          exteriorPower.ιMulti S b (Function.update w idx z) ∈ T := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨a, rfl⟩
          refine ih (Nat.le_of_succ_le hk) (Function.update w idx (KaehlerDifferential.D R S a))
            fun i hi ↦ ?_
          by_cases heq : i = idx
          · subst heq; exact ⟨a, by simp⟩
          · rw [Function.update_of_ne heq]
            have hlt : k + 1 ≤ i.val := by
              have hne : i.val ≠ k := fun h ↦ heq (Fin.ext h)
              omega
            exact hw i hlt
        · rw [AlternatingMap.map_update_zero]; exact T.zero_mem
        · intro x y _ _ hx hy
          rw [AlternatingMap.map_update_add]; exact T.add_mem hx hy
        · intro r x _ hx
          rw [AlternatingMap.map_update_smul]; exact T.smul_mem r hx
      simpa only [Function.update_eq_self] using hrec (w idx) hwk
  exact haux b le_rfl v (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))

private lemma mapExteriorGraded_ιMulti_D {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (b : ℕ) (a : Fin b → S) :
    mapExteriorGraded f b
        (exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))) =
      exteriorPower.ιMulti T b (fun i ↦ KaehlerDifferential.D R T (f (a i))) := by
  apply Subtype.ext
  simp only [coe_mapExteriorGraded_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply]
  rw [map_list_prod, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n hn _ ↦ ?_
  simp only [List.getElem_ofFn, Function.comp_def, mapExterior_ι, mapSemilinear_D]

private lemma eq_on_exteriorPower_of_ιMulti_D {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] {N : Type u} [AddCommMonoid N] [Module T N]
    (f : S →ₐ[R] T) (b : ℕ)
    (Φ Ψ : ↥(⋀[S]^b Ω[S⁄R]) → N)
    (hΦ0 : Φ 0 = 0) (hΨ0 : Ψ 0 = 0)
    (hΦadd : ∀ x y, Φ (x + y) = Φ x + Φ y) (hΨadd : ∀ x y, Ψ (x + y) = Ψ x + Ψ y)
    (hΦsmul : ∀ (r : S) x, Φ (r • x) = f r • Φ x)
    (hΨsmul : ∀ (r : S) x, Ψ (r • x) = f r • Ψ x)
    (hD : ∀ a : Fin b → S,
      Φ (exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))) =
        Ψ (exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))))
    (ω : ↥(⋀[S]^b Ω[S⁄R])) : Φ ω = Ψ ω := by
  have hmem : ω ∈ Submodule.span S
      {x : ↥(⋀[S]^b Ω[S⁄R]) |
        ∃ a : Fin b → S,
          x = exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))} := by
    rw [span_ιMulti_D_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩; exact hD a
  · exact hΦ0.trans hΨ0.symm
  · intro x y _ _ hx hy
    exact (hΦadd x y).trans ((congrArg₂ (· + ·) hx hy).trans (hΨadd x y).symm)
  · intro r x _ hx
    exact (hΦsmul r x).trans ((congrArg (f r • ·) hx).trans (hΨsmul r x).symm)

/-- Restriction naturality for `exteriorDifferentialsSectionsEquiv` along any inclusion `V ≤ U` of
affine opens. -/
theorem exteriorDifferentialsSectionsEquiv_naturality (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (b : ℕ) (U V : X.affineOpens) (hVU : V.val ≤ U.val)
    (ω : let _ : Algebra R Γ(X, U.val) :=
        ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
      ↥(⋀[Γ(X, U.val)]^b Ω[Γ(X, U.val)⁄R])) :
    let _ : Algebra R Γ(X, U.val) :=
      ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    let _ : Algebra R Γ(X, V.val) :=
      ((X.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
    (extDiff R X b).presheaf.map (homOfLE hVU).op
        (exteriorDifferentialsSectionsEquiv R X b U ω) =
      exteriorDifferentialsSectionsEquiv R X b V
        (mapExteriorGraded (resAlgHom R X U.val V.val hVU) b ω) := by
  let _ : Algebra R Γ(X, U.val) :=
    ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let _ : Algebra R Γ(X, V.val) :=
    ((X.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  let res : Γ(X, U.val) →ₐ[R] Γ(X, V.val) := resAlgHom R X U.val V.val hVU
  let eU : ↥(⋀[Γ(X, U.val)]^b Ω[Γ(X, U.val)⁄R]) ≃ₗ[Γ(X, U.val)] Γ(extDiff R X b, U.val) :=
    exteriorDifferentialsSectionsEquiv R X b U
  let eV : ↥(⋀[Γ(X, V.val)]^b Ω[Γ(X, V.val)⁄R]) ≃ₗ[Γ(X, V.val)] Γ(extDiff R X b, V.val) :=
    exteriorDifferentialsSectionsEquiv R X b V
  let ρ : Γ(extDiff R X b, U.val) →+ Γ(extDiff R X b, V.val) :=
    ((extDiff R X b).presheaf.map (homOfLE hVU).op).hom
  refine eq_on_exteriorPower_of_ιMulti_D res b
    (fun x ↦ ρ (eU x)) (fun x ↦ eV (mapExteriorGraded res b x))
    (by rw [eU.map_zero, ρ.map_zero])
    (by rw [map_zero, eV.map_zero])
    (fun x y ↦ by rw [eU.map_add, ρ.map_add])
    (fun x y ↦ by rw [map_add, eV.map_add])
    (fun r x ↦ by
      rw [eU.map_smul]
      exact (extDiff R X b).map_smul (homOfLE hVU) r (eU x))
    (fun r x ↦ by
      have hres : mapExteriorGraded res b (r • x) = res r • mapExteriorGraded res b x :=
        Subtype.ext (mapExterior_smul res r x.val)
      rw [hres, eV.map_smul])
    (fun a ↦ ?_) ω
  have h1 := exteriorDifferentialsSectionsEquiv_ιMulti_D R X b U a
  have h2 := exteriorDifferentialsSectionsEquiv_ιMulti_D R X b V (fun i ↦ res (a i))
  have h3 := mapExteriorGraded_ιMulti_D res b a
  have h4 := SheafOfModules.exteriorPower_obj_map_mk (R := X.sheaf)
    (X.relativeDifferentials R) (n := b) (homOfLE hVU).op
    (fun i ↦ (X.universalDerivation R).d (X := op U.val) (a i))
  have h5 : (X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (.op V.val)
        (fun i ↦ (X.relativeDifferentials R).presheaf.map (homOfLE hVU).op
          ((X.universalDerivation R).d (X := op U.val) (a i))) =
      (X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (.op V.val)
        (fun i ↦ (X.universalDerivation R).d (X := op V.val) (res (a i))) :=
    congrArg ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (.op V.val))
      (funext fun i ↦ ((X.universalDerivation R).d_map (homOfLE hVU).op (a i)).symm)
  exact ((congrArg ρ h1).trans (h4.trans h5)).trans ((congrArg eV h3).trans h2).symm

end AffineExteriorDifferentials

/-! ### 2. Tensoring with Nowhere-Vanishing Sections and Exactness Transfer -/

section LocalTrivializationAndExactness

/-- Tensoring sections over `U` with a nowhere-vanishing section `e ∈ Γ(N, U)` gives a
`Γ(X, U)`-linear isomorphism `Γ(M, U) ≃ₗ[Γ(X, U)] Γ(M ⊗ N, U)`. -/
noncomputable def tensorSectionsEquivOfNonvanishing {X : Scheme.{u}}
    (M N : X.Modules) [M.IsQuasicoherent]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} (e : Γ(N, U)) (he : N.nonvanishingLocus e = U) :
    Γ(M, U) ≃ₗ[Γ(X, U)] Γ(M ⊗ N, U) :=
  LinearEquiv.ofBijective (Scheme.Modules.tmulRight M e)
    (Scheme.Modules.bijective_tmulRight M e fun W i ↦ by
      simpa only [Category.comp_id] using
        (Scheme.Modules.le_nonvanishingLocus_iff e (𝟙 U)).mp he.ge W i)

/-- Evaluation formula for `tensorSectionsEquivOfNonvanishing`. -/
@[simp]
theorem tensorSectionsEquivOfNonvanishing_apply {X : Scheme.{u}}
    (M N : X.Modules) [M.IsQuasicoherent]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} (e : Γ(N, U)) (he : N.nonvanishingLocus e = U) (m : Γ(M, U)) :
    tensorSectionsEquivOfNonvanishing M N e he m =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N
        (TensorProduct.tmul Γ(X, U) m e) :=
  Scheme.Modules.tmulRight_apply M e m

/-- Scaling a section `s` of an invertible sheaf `L` by `r ∈ Γ(X, U)` scales its `k`-th
tensor-power section `L.npowSection k U s` by `r ^ k`. -/
theorem npowSection_smul {X : Scheme.{u}} (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    L.npowSection k U (r • s) = r ^ k • L.npowSection k U s := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, InvertibleSheaf.npowSection_zero, InvertibleSheaf.npowSection_zero]
  | succ k ih =>
    rw [InvertibleSheaf.npowSection_succ (s := r • s), InvertibleSheaf.npowSection_succ (s := s),
      ih, InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
      smul_smul, pow_succ]
    rfl

private lemma subsingleton_homology_iff_exact {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    Subsingleton (C.homology n) ↔
      (match n with
      | 0 => ∀ x : C.X 0, (C.d 0 1).hom x = 0 → x = 0
      | m + 1 => ∀ x : C.X (m + 1), (C.d (m + 1) (m + 2)).hom x = 0 →
          ∃ y : C.X m, (C.d m (m + 1)).hom y = x) := by
  let S := C.sc n
  have hiso : Subsingleton (C.homology n) ↔ Subsingleton S.moduleCatLeftHomologyData.H :=
    S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton_congr
  rw [hiso]
  have hnext : (ComplexShape.up ℕ).next n = n + 1 := (ComplexShape.up ℕ).next_eq' rfl
  let e3 : S.X₃ ≅ C.X (n + 1) := C.XIsoOfEq hnext
  have hg : S.g ≫ e3.hom = C.d n (n + 1) := C.d_comp_XIsoOfEq_hom hnext n
  have hg_iff (x : C.X n) : S.g.hom x = 0 ↔ (C.d n (n + 1)).hom x = 0 := by
    have h1 : e3.hom.hom (S.g.hom x) = (C.d n (n + 1)).hom x :=
      congrArg (fun f ↦ f.hom x) hg
    constructor
    · intro hx; rw [← h1, hx, map_zero]
    · intro hx
      apply (ModuleCat.mono_iff_injective e3.hom).mp inferInstance
      rw [h1, hx, map_zero]
  cases n with
  | zero =>
    have hf0 : S.f = 0 := C.shape _ 0 (by simp [ComplexShape.up])
    constructor
    · intro hsub x hx
      let z : LinearMap.ker S.g.hom := ⟨x, (hg_iff x).mpr hx⟩
      have hz0 : Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) z = 0 :=
        hsub.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at hz0
      obtain ⟨y, hy⟩ := hz0
      have hval := congrArg Subtype.val hy
      change (S.f.hom y) = x at hval
      rw [hf0] at hval
      exact hval.symm
    · intro hinj
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1
      apply Subtype.ext
      exact (hinj x.val ((hg_iff x.val).mp x.property)).trans (hinj y.val
          ((hg_iff y.val).mp y.property)).symm
  | succ m =>
    have hprev : (ComplexShape.up ℕ).prev (m + 1) = m := (ComplexShape.up ℕ).prev_eq' rfl
    let e1 : C.X m ≅ S.X₁ := C.XIsoOfEq hprev.symm
    have hf : e1.hom ≫ S.f = C.d m (m + 1) := C.XIsoOfEq_hom_comp_d hprev.symm (m + 1)
    have hsurj1 : Function.Surjective e1.hom.hom :=
      (ModuleCat.epi_iff_surjective e1.hom).mp inferInstance
    constructor
    · intro hsub x hx
      let z : LinearMap.ker S.g.hom := ⟨x, (hg_iff x).mpr hx⟩
      have hz0 : Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) z = 0 :=
        hsub.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at hz0
      obtain ⟨w, hw⟩ := hz0
      obtain ⟨y, rfl⟩ := hsurj1 w
      refine ⟨y, ?_⟩
      have hval := congrArg Subtype.val hw
      change S.f.hom (e1.hom.hom y) = x at hval
      have h2 : S.f.hom (e1.hom.hom y) = (C.d m (m + 1)).hom y :=
        congrArg (fun f ↦ f.hom y) hf
      exact h2.symm.trans hval
    · intro hex
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have hmk0 (z : LinearMap.ker S.g.hom) :
          Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) z = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨u, hu⟩ := hex z.val ((hg_iff z.val).mp z.property)
        refine ⟨e1.hom.hom u, Subtype.ext ?_⟩
        change S.f.hom (e1.hom.hom u) = z.val
        have h2 : S.f.hom (e1.hom.hom u) = (C.d m (m + 1)).hom u :=
          congrArg (fun f ↦ f.hom u) hf
        exact h2.trans hu
      exact (hmk0 x).trans (hmk0 y).symm

/-- Any degreewise additive equivalence commuting with differentials transfers vanishing of
cohomology in every degree (even when the equivalence is not `R`-linear). -/
theorem subsingleton_homology_iff_of_addEquiv {R : Type u} [CommRing R]
    (C₁ C₂ : CochainComplex (ModuleCat.{u} R) ℕ)
    (e : ∀ n : ℕ, C₁.X n ≃+ C₂.X n)
    (hcomm : ∀ (n : ℕ) (x : C₁.X n),
      e (n + 1) ((C₁.d n (n + 1)).hom x) = (C₂.d n (n + 1)).hom (e n x)) (n : ℕ) :
    Subsingleton (C₁.homology n) ↔ Subsingleton (C₂.homology n) := by
  rw [subsingleton_homology_iff_exact C₁ n, subsingleton_homology_iff_exact C₂ n]
  cases n with
  | zero =>
    constructor
    · intro h₁ y hy
      have hx : (C₁.d 0 1).hom ((e 0).symm y) = 0 := by
        apply (e 1).injective
        rw [hcomm 0, AddEquiv.apply_symm_apply, map_zero, hy]
      have hx0 := h₁ ((e 0).symm y) hx
      rw [← (e 0).apply_symm_apply y, hx0, map_zero]
    · intro h₂ x hx
      have hy : (C₂.d 0 1).hom (e 0 x) = 0 := by rw [← hcomm 0, hx, map_zero]
      exact (e 0).injective ((h₂ (e 0 x) hy).trans (map_zero (e 0)).symm)
  | succ m =>
    constructor
    · intro h₁ y hy
      have hx : (C₁.d (m + 1) (m + 2)).hom ((e (m + 1)).symm y) = 0 := by
        apply (e (m + 2)).injective
        rw [hcomm (m + 1), AddEquiv.apply_symm_apply, map_zero, hy]
      obtain ⟨u, hu⟩ := h₁ ((e (m + 1)).symm y) hx
      refine ⟨e m u, ?_⟩
      rw [← hcomm m u, hu, AddEquiv.apply_symm_apply]
    · intro h₂ x hx
      have hy : (C₂.d (m + 1) (m + 2)).hom (e (m + 1) x) = 0 := by
        rw [← hcomm (m + 1), hx, map_zero]
      obtain ⟨v, hv⟩ := h₂ (e (m + 1) x) hy
      refine ⟨(e m).symm v, ?_⟩
      apply (e (m + 1)).injective
      rw [hcomm m, AddEquiv.apply_symm_apply, hv]

end LocalTrivializationAndExactness

/-! ### 3. Vanishing and Quasi-Coherence of Exterior Differentials -/

section ExteriorDifferentialsProperties

/-- For a smooth morphism `X ⟶ Spec R` of relative dimension `d`, the sheaf of relative exterior
`b`-forms `Ω^b_{X/R}` is zero whenever `d < b`. -/
theorem isZero_extDiff_of_lt (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {d b : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of R))]
    (hdb : d < b) : IsZero (extDiff R X b) := by
  have _ : Smooth (X ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X b).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have hobj : E.obj = extDiff R X b := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  rw [← hobj]
  refine (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero E).mpr fun x ↦ ?_
  rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply,
    FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R d x, Nat.choose_eq_zero_of_lt hdb]

/-- For a smooth morphism `X ⟶ Spec R`, the sheaf of relative exterior `b`-forms `Ω^b_{X/R}` is
quasi-coherent. -/
theorem isQuasicoherent_extDiff (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] (b : ℕ) :
    (extDiff R X b).IsQuasicoherent :=
  inferInstance

/-- Tensoring a zero `𝒪_X`-module on the left with any `𝒪_X`-module yields a zero
`𝒪_X`-module. -/
theorem isZero_tensor_of_isZero_left {X : Scheme.{u}} {M N : X.Modules} (hM : IsZero M) :
    IsZero (M ⊗ N) := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hM.eq_of_src (𝟙 M) 0,
    MonoidalPreadditive.zero_whiskerRight]

/-- Every cohomology group of a zero `𝒪_X`-module is subsingleton. -/
theorem subsingleton_cohomology_of_isZero {X : Scheme.{u}} {M : X.Modules} (hM : IsZero M)
    (q : ℕ) : Subsingleton (Scheme.Modules.Cohomology M q) :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_isZero hM q

end ExteriorDifferentialsProperties

end AlgebraicGeometry.Cohomology.AffineDifferentials

end
