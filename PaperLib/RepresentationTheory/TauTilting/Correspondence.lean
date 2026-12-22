module

public import PaperLib.RepresentationTheory.TauTilting.Basic
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.TauTiltingFinite
public import TauCeti.CategoryTheory.Skeletal
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.Kronecker.Line

/-!
# Demonet–Iyama–Jasso Brick–$\tau$-Rigid Correspondence and $\tau$-Tilting Finiteness

Unconditional formalization under standard Lean axioms over an arbitrary field `k` and
associative `k`-algebra `Λ`:
1. Filtration characterization of `torsionClosure` and uniqueness of bricks generating a torsion
   class (`ModuleCat.epi_of_ne_zero_of_mem_torsionClosure_of_isBrick`,
   `ModuleCat.nonempty_iso_of_isBrick_of_torsionClosure_eq`).
2. Demonet–Iyama–Jasso's brick–$\tau$-rigid correspondence
   (`ModuleCat.tauRigidBrick`, `ModuleCat.exists_unique_brick_of_indec_isTauRigid`,
   `ModuleCat.nonempty_iso_of_indec_isTauRigid_of_facClass_eq`,
   `ModuleCat.exists_indec_isTauRigid_of_isLeftFinite_of_isBrick`,
   `ModuleCat.indecTauRigidEquivLeftFiniteBrick`).
3. $\tau$-tilting finiteness and Demonet–Iyama–Jasso Theorem 4.2
   (`ModuleCat.IsTauTiltingFinite`, `ModuleCat.isTauTiltingFinite_tfae`,
   `ModuleCat.IsTauTiltingFinite.forall_isFunctoriallyFiniteTorsionClass`,
   `ModuleCat.IsTauTiltingFinite.forall_isLeftFiniteModule`).
4. Concrete `[Nontrivial]` witnesses over `ℚ`, `DualNumber ℚ`, and
   `TauCeti.pathAlgebra ℚ (TauCeti.Quiver.Kronecker (Fin 2))`.

## Main declarations

* `ModuleCat.epi_of_ne_zero_of_mem_torsionClosure_of_isBrick`,
  `ModuleCat.exists_hom_ne_zero_of_mem_torsionClosure`,
  `ModuleCat.nonempty_iso_of_isBrick_of_torsionClosure_eq`
* `ModuleCat.brickProp`, `ModuleCat.leftFiniteBrickProp`, `ModuleCat.indecTauRigidProp`,
  `ModuleCat.tauRigidBrick`, `ModuleCat.tauRigidBrickProj`, `ModuleCat.isBrick_tauRigidBrick`,
  `ModuleCat.torsionClosure_tauRigidBrick_eq_facClass`,
  `ModuleCat.isLeftFiniteModule_tauRigidBrick`,
  `ModuleCat.exists_unique_brick_of_indec_isTauRigid`,
  `ModuleCat.nonempty_iso_of_indec_isTauRigid_of_facClass_eq`,
  `ModuleCat.exists_indec_isTauRigid_of_isLeftFinite_of_isBrick`,
  `ModuleCat.indecTauRigidEquivLeftFiniteBrick`
* `ModuleCat.IsTauTiltingFinite`,
  `ModuleCat.IsTauTiltingFinite.forall_isFunctoriallyFiniteTorsionClass`,
  `ModuleCat.IsTauTiltingFinite.forall_isLeftFiniteModule`, `ModuleCat.isTauTiltingFinite_tfae`,
  `ModuleCat.isTauTiltingFinite_iff_finite_bricks`,
  `ModuleCat.isTauTiltingFinite_iff_finite_leftFiniteBricks`,
  `ModuleCat.isTauTiltingFinite_iff_finite_isFinDimTorsionClass`
* `ModuleCat.isTauTiltingFinite_rat`, `ModuleCat.isTauTiltingFinite_dualNumber_rat`,
  `ModuleCat.not_isTauTiltingFinite_kronecker_rat`

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

/-! ### 1. Filtration Characterization of `torsionClosure` and Brick Uniqueness -/

section FiltFac

variable (k : Type u) {Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

private inductive FiltFacRel (S : ModuleCat.{u} Λ) : ModuleCat.{u} Λ → Prop
  | of_zero {X : ModuleCat.{u} Λ} : IsZero X → FiltFacRel S X
  | of_ext {C : ShortComplex (ModuleCat.{u} Λ)} :
      C.ShortExact → facClass k S C.X₁ → FiltFacRel S C.X₃ → FiltFacRel S C.X₂

variable {k}

private lemma isIso_of_shortExact_isZero_fst {S : ShortComplex (ModuleCat.{u} Λ)}
    (hSex : S.ShortExact) (h0 : IsZero S.X₁) : IsIso S.g := by
  have : Epi S.g := hSex.epi_g
  have : Mono S.g := (ModuleCat.mono_iff_injective S.g).mpr
    ((injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hSex.exact x hx
      have := ModuleCat.isZero_iff_subsingleton.mp h0; rw [← ha, Subsingleton.elim a 0, map_zero])
  exact isIso_of_mono_of_epi S.g

private lemma isZero_of_epi_zero_hom {X Y : ModuleCat.{u} Λ} (h : Epi (0 : X ⟶ Y)) : IsZero Y :=
  (IsZero.iff_id_eq_zero Y).mpr ((cancel_epi (0 : X ⟶ Y)).mp (by simp))

private lemma exists_component_comp_ne_zero {m : ℕ} {M Y : ModuleCat.{u} Λ}
    {π : (⨁ fun _ : Fin m ↦ M) ⟶ Y} (hπ : π ≠ 0) :
    ∃ j : Fin m, biproduct.ι (fun _ : Fin m ↦ M) j ≫ π ≠ 0 := by
  by_contra! hall; exact hπ (biproduct.hom_ext' _ _ fun j ↦ by simpa using hall j)

private lemma filtFacRel_finiteDimensional {S X : ModuleCat.{u} Λ}
    (hX : FiltFacRel k S X) : FiniteDimensional k X := by
  induction hX with
  | of_zero h0 =>
    have := ModuleCat.isZero_iff_subsingleton.mp h0
    exact (finDimProp_iff k Λ _).mp ((finDimProp k Λ).prop_of_isZero h0)
  | of_ext hC h1 _ ih3 => exact (finDimProp k Λ).prop_X₂_of_shortExact hC h1.2 ih3

private lemma filtFacRel_of_iso {S X Y : ModuleCat.{u} Λ} (e : X ≅ Y)
    (hX : FiltFacRel k S X) : FiltFacRel k S Y := by
  cases hX with
  | of_zero h0 => exact .of_zero (h0.of_iso e.symm)
  | @of_ext C hC h1 h3 =>
    let C' : ShortComplex (ModuleCat.{u} Λ) :=
      ShortComplex.mk (C.f ≫ e.hom) (e.inv ≫ C.g)
        (by rw [Category.assoc, e.hom_inv_id_assoc, C.zero])
    exact .of_ext (ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := C) (S₂ := C')
      (Iso.refl _) e (Iso.refl _) (by simp [C']) (by simp [C'])) hC) h1 h3

private lemma filtFacRel_of_facClass {S X : ModuleCat.{u} Λ} (hX : facClass k S X) :
    FiltFacRel k S X := by
  let C : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)
  have hEx : C.Exact := by rw [ShortComplex.moduleCat_exact_iff]; intro x _; exact ⟨x, rfl⟩
  exact .of_ext (ShortComplex.ShortExact.mk hEx) hX (.of_zero (isZero_zero _))

private lemma filtFacRel_of_epi {S X Y : ModuleCat.{u} Λ}
    (hX : FiltFacRel k S X) (p : X ⟶ Y) [Epi p] : FiltFacRel k S Y := by
  induction hX generalizing Y with
  | @of_zero X₀ h0 =>
    have : Epi (0 : X₀ ⟶ Y) := by rw [← h0.eq_of_src p 0]; infer_instance
    exact .of_zero (isZero_of_epi_zero_hom this)
  | @of_ext C hC h1 _ ih3 =>
    have : Epi C.g := hC.epi_g
    let Im := ModuleCat.of Λ (LinearMap.range (C.f ≫ p).hom)
    let q : C.X₁ ⟶ Im := ModuleCat.ofHom (C.f ≫ p).hom.rangeRestrict
    let ι : Im ⟶ Y := ModuleCat.ofHom (LinearMap.range (C.f ≫ p).hom).subtype
    have : Epi q := (ModuleCat.epi_iff_surjective q).mpr (C.f ≫ p).hom.surjective_rangeRestrict
    have : Mono ι :=
      (ModuleCat.mono_iff_injective ι).mpr (LinearMap.range (C.f ≫ p).hom).injective_subtype
    have hqι : q ≫ ι = C.f ≫ p := by ext x; rfl
    let Z := cokernel ι; let πZ : Y ⟶ Z := cokernel.π ι
    obtain ⟨pbar, hpbar⟩ := hC.exact.desc' (p ≫ πZ)
      (by rw [← Category.assoc, ← hqι, Category.assoc, cokernel.condition, comp_zero])
    have : Epi (C.g ≫ pbar) := by rw [hpbar]; exact epi_comp p πZ
    have : Epi pbar := epi_of_epi C.g pbar
    let CZ : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk ι πZ (cokernel.condition ι)
    exact .of_ext (ShortComplex.ShortExact.mk (CZ.exact_of_g_is_cokernel (cokernelIsCokernel ι)))
      ((facClass k S).prop_of_epi q h1) (ih3 pbar)

private lemma filtFacRel_of_shortExact_aux {S : ModuleCat.{u} Λ} :
    ∀ {X₁ X₂ X₃ : ModuleCat.{u} Λ} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {hfg : f ≫ g = 0},
      (ShortComplex.mk f g hfg).ShortExact →
      FiltFacRel k S X₁ → FiltFacRel k S X₃ → FiltFacRel k S X₂ := by
  intro X₁ X₂ X₃ f g hfg hC h1 h3
  induction h1 generalizing X₂ X₃ with
  | of_zero h0 =>
    have : IsIso g := isIso_of_shortExact_isZero_fst hC h0
    exact filtFacRel_of_iso (asIso g).symm h3
  | @of_ext A hA hA1 _ ihA3 =>
    have : Mono A.f := hA.mono_f; have : Epi A.g := hA.epi_g
    have : Mono f := hC.mono_f; have : Epi g := hC.epi_g
    let m : A.X₁ ⟶ X₂ := A.f ≫ f; let Y := cokernel m; let π : X₂ ⟶ Y := cokernel.π m
    obtain ⟨iY, hiY⟩ := hA.exact.desc' (f ≫ π)
      (by rw [← Category.assoc]; exact cokernel.condition m)
    let pY : Y ⟶ X₃ := cokernel.desc m g (by simp [m, hfg])
    have hpY : π ≫ pY = g := cokernel.π_desc m g _
    have hiYpY : iY ≫ pY = 0 := (cancel_epi A.g).mp
      (by rw [comp_zero, ← Category.assoc, hiY, Category.assoc, hpY, hfg])
    let Cm : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk m π (cokernel.condition m)
    have hMono_iY : Mono iY := (ModuleCat.mono_iff_injective iY).mpr
      ((injective_iff_map_eq_zero _).mpr fun a ha ↦ by
        obtain ⟨x₁, hx₁⟩ := (ModuleCat.epi_iff_surjective A.g).mp inferInstance a
        have hπf : π.hom (f.hom x₁) = 0 := by
          change (f ≫ π).hom x₁ = 0; rw [← hiY]; change iY.hom (A.g.hom x₁) = 0; rw [hx₁, ha]
        obtain ⟨a₁, ha₁⟩ := (ShortComplex.moduleCat_exact_iff Cm).mp
          (Cm.exact_of_g_is_cokernel (cokernelIsCokernel m)) (f.hom x₁) hπf
        have hx₁eq : A.f.hom a₁ = x₁ := (ModuleCat.mono_iff_injective f).mp inferInstance ha₁
        rw [← hx₁, ← hx₁eq]; exact ConcreteCategory.congr_hom A.zero a₁)
    have : Epi (π ≫ pY) := by rw [hpY]; infer_instance
    have : Epi pY := epi_of_epi π pY
    let CY : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk iY pY hiYpY
    have hCYEx : CY.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]; intro y hy
      obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance y
      have hgx₂ : g.hom x₂ = 0 := by
        rw [← hpY]; change pY.hom (π.hom x₂) = 0; rw [hx₂]; exact hy
      obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff (ShortComplex.mk f g hfg)).mp
        hC.exact x₂ hgx₂
      refine ⟨A.g.hom x₁, ?_⟩
      change (A.g ≫ iY).hom x₁ = y; rw [hiY]; change π.hom (f.hom x₁) = y; rw [hx₁, hx₂]
    exact .of_ext (ShortComplex.ShortExact.mk (Cm.exact_of_g_is_cokernel (cokernelIsCokernel m)))
      hA1 (ihA3 (ShortComplex.ShortExact.mk hCYEx) h3)

private lemma isFinDimTorsionClass_filtFacRel (S : ModuleCat.{u} Λ) :
    IsFinDimTorsionClass k Λ (FiltFacRel k S) := by
  let F : ObjectProperty (ModuleCat.{u} Λ) := FiltFacRel k S
  have hiso : F.IsClosedUnderIsomorphisms := ⟨fun e hX ↦ filtFacRel_of_iso e hX⟩
  have hle : F ≤ finDimProp k Λ := fun _ hX ↦ filtFacRel_finiteDimensional hX
  rw [isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) F hle]
  refine ⟨⟨0, isZero_zero _, .of_zero (isZero_zero _)⟩, ⟨fun p _ hX ↦ filtFacRel_of_epi hX p⟩,
    ⟨fun {C} hC h1 h3 ↦ filtFacRel_of_shortExact_aux (hfg := C.zero) hC h1 h3⟩,
    ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod F fun X Y hX hY ↦ ?_⟩
  let C : ShortComplex (ModuleCat.{u} Λ) :=
    ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (by simp)
  have : Mono C.f := inferInstance; have : Epi C.g := inferInstance
  have hEx : C.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]; intro z hz
    refine ⟨(biprod.fst : X ⊞ Y ⟶ X).hom z, ?_⟩
    have htot := ConcreteCategory.congr_hom (biprod.total (X := X) (Y := Y)) z
    change (biprod.inl : X ⟶ X ⊞ Y).hom ((biprod.fst : X ⊞ Y ⟶ X).hom z) +
      (biprod.inr : Y ⟶ X ⊞ Y).hom ((biprod.snd : X ⊞ Y ⟶ Y).hom z) = z at htot
    change (biprod.snd : X ⊞ Y ⟶ Y).hom z = 0 at hz; rwa [hz, map_zero, add_zero] at htot
  exact filtFacRel_of_shortExact_aux (ShortComplex.ShortExact.mk hEx) hX hY

private lemma torsionClosure_eq_filtFacRel (S : ModuleCat.{u} Λ) [FiniteDimensional k S] :
    torsionClosure k S = FiltFacRel k S := by
  refine le_antisymm
    ((torsionClosure_le_iff k (isFinDimTorsionClass_filtFacRel (k := k) S) S).mpr
      (filtFacRel_of_facClass (facClass_self k S))) fun X hX ↦ ?_
  rw [torsionClosure_iff]; intro T hT hTS
  obtain ⟨V, hTV⟩ := hT; have : T.IsClosedUnderIsomorphisms := hTV.2.2.1
  have hcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) T hTV.1).mp ⟨V, hTV⟩
  have : T.ContainsZero := hcl.1; have : T.IsClosedUnderExtensions := hcl.2.2.1
  have hfacT : facClass k S ≤ T := (facClass_le_iff k ⟨V, hTV⟩ S).mpr hTS
  induction hX with
  | of_zero h0 => exact T.prop_of_isZero h0
  | of_ext hC h1 _ ih3 => exact T.prop_X₂_of_shortExact hC (hfacT _ h1) ih3

private lemma epi_of_ne_zero_of_filtFacRel {S X : ModuleCat.{u} Λ} (hS : IsBrick S)
    (hF : FiltFacRel k S X) : ∀ {h : X ⟶ S}, h ≠ 0 → Epi h := by
  induction hF with
  | of_zero h0 => intro h hh; exact absurd (h0.eq_of_src h 0) hh
  | @of_ext C hC h1 _ ih3 =>
    intro h hh; have : Epi C.g := hC.epi_g
    by_cases hfh : C.f ≫ h = 0
    · obtain ⟨hbar, hhbar⟩ := hC.exact.desc' h hfh
      have : Epi hbar := ih3 fun h0 ↦ hh (by rw [← hhbar, h0, comp_zero])
      rw [← hhbar]; exact epi_comp C.g hbar
    · obtain ⟨⟨m, π, _⟩, _⟩ := (facClass_iff k S C.X₁).mp h1
      obtain ⟨j, hj⟩ := exists_component_comp_ne_zero
        (fun h0 ↦ hfh ((cancel_epi π).mp (by simpa using h0)) : π ≫ C.f ≫ h ≠ 0)
      have : IsIso (biproduct.ι (fun _ : Fin m ↦ S) j ≫ π ≫ C.f ≫ h) := hS.2 _ hj
      have : Epi (biproduct.ι (fun _ : Fin m ↦ S) j ≫ π ≫ C.f ≫ h) := inferInstance
      rw [← Category.assoc, ← Category.assoc] at this
      exact epi_of_epi (biproduct.ι (fun _ : Fin m ↦ S) j ≫ π ≫ C.f) h

/-- For any finite-dimensional brick `S`, every nonzero morphism `h : X ⟶ S` from an object
`X ∈ torsionClosure k S` is an epimorphism. -/
theorem epi_of_ne_zero_of_mem_torsionClosure_of_isBrick {S : ModuleCat.{u} Λ}
    [FiniteDimensional k S] (hS : IsBrick S) {X : ModuleCat.{u} Λ}
    (hX : torsionClosure k S X) {h : X ⟶ S} (hh : h ≠ 0) : Epi h :=
  epi_of_ne_zero_of_filtFacRel hS ((torsionClosure_eq_filtFacRel (k := k) S) ▸ hX) hh

private lemma exists_hom_ne_zero_of_filtFacRel {S X : ModuleCat.{u} Λ}
    (hF : FiltFacRel k S X) : ¬ IsZero X → ∃ φ : S ⟶ X, φ ≠ 0 := by
  induction hF with
  | of_zero h0 => intro hXnz; exact absurd h0 hXnz
  | @of_ext C hC h1 _ ih3 =>
    intro hXnz
    by_cases h1z : IsZero C.X₁
    · have : IsIso C.g := isIso_of_shortExact_isZero_fst hC h1z
      obtain ⟨φ, hφ⟩ := ih3 fun h0 ↦ hXnz (h0.of_iso (asIso C.g))
      exact ⟨φ ≫ inv C.g, fun h0 ↦ hφ (by simpa [Category.assoc] using congrArg (· ≫ C.g) h0)⟩
    · obtain ⟨⟨m, π, hEpi_π⟩, _⟩ := (facClass_iff k S C.X₁).mp h1
      obtain ⟨j, hj⟩ := exists_component_comp_ne_zero (fun (h0 : π = 0) ↦
        h1z (isZero_of_epi_zero_hom (by rw [← h0]; exact hEpi_π)))
      have : Mono C.f := hC.mono_f
      exact ⟨biproduct.ι (fun _ : Fin m ↦ S) j ≫ π ≫ C.f, fun h0 ↦ hj <| by
        rw [← Category.assoc] at h0; exact (cancel_mono C.f).mp (by simpa using h0)⟩

/-- Every nonzero module `X ∈ torsionClosure k S` admits a nonzero morphism `S ⟶ X`. -/
theorem exists_hom_ne_zero_of_mem_torsionClosure {S : ModuleCat.{u} Λ}
    [FiniteDimensional k S] {X : ModuleCat.{u} Λ} (hX : torsionClosure k S X)
    (hXnz : ¬ IsZero X) : ∃ φ : S ⟶ X, φ ≠ 0 :=
  exists_hom_ne_zero_of_filtFacRel ((torsionClosure_eq_filtFacRel (k := k) S) ▸ hX) hXnz

/-- **Uniqueness of bricks generating the same torsion class**: if `S₁` and `S₂` are
finite-dimensional bricks with `torsionClosure k S₁ = torsionClosure k S₂`, then `S₁ ≅ S₂`. -/
theorem nonempty_iso_of_isBrick_of_torsionClosure_eq {S₁ S₂ : ModuleCat.{u} Λ}
    [FiniteDimensional k S₁] [FiniteDimensional k S₂]
    (h₁ : IsBrick S₁) (h₂ : IsBrick S₂)
    (heq : torsionClosure k S₁ = torsionClosure k S₂) : Nonempty (S₁ ≅ S₂) := by
  have h21 : torsionClosure k S₁ S₂ := heq ▸ torsionClosure_self k S₂
  have h12 : torsionClosure k S₂ S₁ := heq.symm ▸ torsionClosure_self k S₁
  obtain ⟨f, hf⟩ := exists_hom_ne_zero_of_mem_torsionClosure (k := k) h21 h₂.not_isZero
  obtain ⟨g, hg⟩ := exists_hom_ne_zero_of_mem_torsionClosure (k := k) h12 h₁.not_isZero
  have : Epi f := epi_of_ne_zero_of_mem_torsionClosure_of_isBrick (k := k) h₂ h12 hf
  have : Epi g := epi_of_ne_zero_of_mem_torsionClosure_of_isBrick (k := k) h₁ h21 hg
  have hfg_epi : Epi (f ≫ g) := epi_comp f g
  have : IsIso (f ≫ g) :=
    h₁.2 (f ≫ g) fun h0 ↦ h₁.not_isZero (isZero_of_epi_zero_hom (h0 ▸ hfg_epi))
  have : Mono f := mono_of_mono f g; have : IsIso f := isIso_of_mono_of_epi f
  exact ⟨asIso f⟩

end FiltFac

/-! ### 2. Demonet–Iyama–Jasso Brick–$\tau$-Rigid Correspondence -/

section BrickTauRigidCorrespondence

section BrickProperties

variable (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ]

/-- The object property of finite-dimensional bricks in `ModuleCat.{u} Λ`. -/
def brickProp : ObjectProperty (ModuleCat.{u} Λ) :=
  fun S : ModuleCat.{u} Λ ↦ FiniteDimensional k S ∧ IsBrick S

lemma brickProp_def :
    brickProp k Λ = fun S : ModuleCat.{u} Λ ↦ FiniteDimensional k S ∧ IsBrick S := rfl

@[simp, grind =] lemma brickProp_iff (S : ModuleCat.{u} Λ) :
    brickProp k Λ S ↔ FiniteDimensional k S ∧ IsBrick S := Iff.rfl

/-- The object property of finite-dimensional left finite bricks in `ModuleCat.{u} Λ`. -/
def leftFiniteBrickProp : ObjectProperty (ModuleCat.{u} Λ) :=
  fun S : ModuleCat.{u} Λ ↦ FiniteDimensional k S ∧ IsBrick S ∧ IsLeftFiniteModule k S

lemma leftFiniteBrickProp_def :
    leftFiniteBrickProp k Λ =
      fun S : ModuleCat.{u} Λ ↦ FiniteDimensional k S ∧ IsBrick S ∧ IsLeftFiniteModule k S := rfl

@[simp, grind =] lemma leftFiniteBrickProp_iff (S : ModuleCat.{u} Λ) :
    leftFiniteBrickProp k Λ S ↔
      FiniteDimensional k S ∧ IsBrick S ∧ IsLeftFiniteModule k S := Iff.rfl

/-- The object property of finite-dimensional indecomposable $\tau$-rigid modules in
`ModuleCat.{u} Λ`. -/
def indecTauRigidProp [FiniteDimensional k Λ] : ObjectProperty (ModuleCat.{u} Λ) :=
  fun N : ModuleCat.{u} Λ ↦
    FiniteDimensional k N ∧ Indecomposable N ∧ ∀ _ : Module.Finite Λ N, IsTauRigid k N

lemma indecTauRigidProp_def [FiniteDimensional k Λ] :
    indecTauRigidProp k Λ = fun N : ModuleCat.{u} Λ ↦
      FiniteDimensional k N ∧ Indecomposable N ∧ ∀ _ : Module.Finite Λ N, IsTauRigid k N := rfl

@[simp, grind =] lemma indecTauRigidProp_iff [FiniteDimensional k Λ] (N : ModuleCat.{u} Λ) :
    indecTauRigidProp k Λ N ↔
      FiniteDimensional k N ∧ Indecomposable N ∧ ∀ _ : Module.Finite Λ N, IsTauRigid k N :=
  Iff.rfl

end BrickProperties

section TauRigidBrickDef

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

/-- The radical brick quotient `N ⧸ rad_{End(N)}(N)` associated to a module `N`, implemented as
`radBrick (fun _ : Fin 1 ↦ N) 0`. -/
noncomputable def tauRigidBrick (N : ModuleCat.{u} Λ) : ModuleCat.{u} Λ :=
  radBrick (fun _ : Fin 1 ↦ N) 0

lemma tauRigidBrick_def (N : ModuleCat.{u} Λ) :
    tauRigidBrick N = radBrick (fun _ : Fin 1 ↦ N) 0 := rfl

/-- Canonical quotient epimorphism `N ↠ tauRigidBrick N`. -/
noncomputable def tauRigidBrickProj (N : ModuleCat.{u} Λ) : N ⟶ tauRigidBrick N :=
  radBrickProj (fun _ : Fin 1 ↦ N) 0

lemma tauRigidBrickProj_def (N : ModuleCat.{u} Λ) :
    tauRigidBrickProj N = radBrickProj (fun _ : Fin 1 ↦ N) 0 := rfl

/-- Canonical projection `tauRigidBrickProj N` is an epimorphism. -/
instance epi_tauRigidBrickProj (N : ModuleCat.{u} Λ) : Epi (tauRigidBrickProj N) :=
  epi_radBrickProj (fun _ : Fin 1 ↦ N) 0

@[simp, grind =] lemma tauRigidBrickProj_apply (N : ModuleCat.{u} Λ) (x : N) :
    (tauRigidBrickProj N).hom x = (radKernel (fun _ : Fin 1 ↦ N) 0).mkQ x := rfl

/-- The radical brick quotient `tauRigidBrick N` of a finite-dimensional module `N` is
finite-dimensional. -/
lemma finiteDimensional_tauRigidBrick {N : ModuleCat.{u} Λ} [FiniteDimensional k N] :
    FiniteDimensional k (tauRigidBrick N) :=
  (finDimProp_iff k Λ _).mp
    ((finDimProp k Λ).prop_of_epi (tauRigidBrickProj N) ((finDimProp_iff k Λ N).mpr inferInstance))

private lemma isFinDimTorsionClass_isZero :
    IsFinDimTorsionClass k Λ (IsZero : ObjectProperty (ModuleCat.{u} Λ)) := by
  refine ⟨finDimProp k Λ, fun _ h ↦ ?_, le_rfl, inferInstance, inferInstance,
    fun _ _ f hA _ ↦ hA.eq_of_src f 0, fun X hX ↦ ?_⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp h; exact (finDimProp_iff k Λ _).mpr inferInstance
  · let S : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk (0 : 0 ⟶ X) (𝟙 X) (by simp)
    have hEx : S.Exact := by rw [ShortComplex.moduleCat_exact_iff]; intro x hx; exact ⟨0, hx.symm⟩
    exact ⟨S, rfl, ShortComplex.ShortExact.mk hEx, isZero_zero _, hX⟩

private lemma facClass_le_biproduct_finOne (N : ModuleCat.{u} Λ) :
    facClass k N ≤ ObjectProperty.isFinitelyGeneratedByObj
      (biproduct (fun _ : Fin 1 ↦ N)) ⊓ finDimProp k Λ := by
  intro X hX; obtain ⟨⟨m, π, _⟩, hXfin⟩ := (facClass_iff k N X).mp hX
  let e : biproduct (fun _ : Fin 1 ↦ N) ≅ N :=
    { hom := biproduct.π (fun _ : Fin 1 ↦ N) 0, inv := biproduct.ι (fun _ : Fin 1 ↦ N) 0,
      hom_inv_id := by
        apply biproduct.hom_ext'; intro i
        rw [Fin.eq_zero i, Category.comp_id, ← Category.assoc, biproduct.ι_π_self,
          Category.id_comp],
      inv_hom_id := biproduct.ι_π_self _ 0 }
  have : IsIso (biproduct.map (fun _ : Fin m ↦ e.hom)) :=
    ⟨biproduct.map (fun _ : Fin m ↦ e.inv), by ext i; simp, by ext i; simp⟩
  exact ⟨⟨m, biproduct.map (fun _ : Fin m ↦ e.hom) ≫ π, epi_comp _ π⟩, hXfin⟩

private noncomputable def kernelTauRigidBrickProjIso (N : ModuleCat.{u} Λ) :
    kernel (tauRigidBrickProj N) ≅ ModuleCat.of Λ (radKernel (fun _ : Fin 1 ↦ N) 0) :=
  ModuleCat.kernelIsoKer (tauRigidBrickProj N) ≪≫ (LinearEquiv.ofEq _ _ (by
    ext x; rw [LinearMap.mem_ker, tauRigidBrickProj_apply, Submodule.mkQ_apply]
    change Submodule.Quotient.mk x = (0 : N ⧸ radKernel (fun _ : Fin 1 ↦ N) 0) ↔ _
    rw [Submodule.Quotient.mk_eq_zero])).toModuleIso

private lemma isIso_of_comp_tauRigidBrickProj_eq {N : ModuleCat.{u} Λ}
    (hB_nz : ¬ IsZero (tauRigidBrick N)) {h : N ⟶ N}
    (hh : h ≫ tauRigidBrickProj N = tauRigidBrickProj N) : IsIso h := by
  have hπ_ne : tauRigidBrickProj N ≠ 0 :=
    fun h0 ↦ hB_nz (isZero_of_epi_zero_hom (h0 ▸ epi_tauRigidBrickProj N))
  by_contra hnot; apply hπ_ne; rw [← hh]; apply ModuleCat.hom_ext; ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, tauRigidBrickProj_apply, Submodule.mkQ_apply]
  change Submodule.Quotient.mk (h.hom x) = (0 : N ⧸ radKernel (fun _ : Fin 1 ↦ N) 0)
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_right
    (Submodule.mem_iSup_of_mem h (Submodule.mem_iSup_of_mem hnot ⟨x, rfl⟩))

private lemma tauRigidBrick_not_isZero {N : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (hNind : Indecomposable N) : ¬ IsZero (tauRigidBrick N) := by
  intro h0; let U : Fin 1 → ModuleCat.{u} Λ := fun _ ↦ N
  have hVW : (IsZero : ObjectProperty (ModuleCat.{u} Λ)) ≤ facClass k N := fun X hX ↦
    (facClass k N).prop_of_iso (hX.iso (isZero_zero _)).symm
      ⟨(ObjectProperty.isFinitelyGeneratedByObj N).prop_zero, (finDimProp k Λ).prop_zero⟩
  have heq := eq_of_le_of_forall_radBrick (k := k) U (fun _ ↦ inferInstance) (fun _ ↦ hNind)
    (fun i j hij ↦ absurd (Fin.eq_zero i |>.trans (Fin.eq_zero j).symm) hij)
    (facClass_le_biproduct_finOne (k := k) N) (isFinDimTorsionClass_isZero (k := k)) hVW
    fun i ↦ by rw [Fin.eq_zero i]; exact h0
  exact hNind.1 (heq.symm ▸ facClass_self k N)

end TauRigidBrickDef

section CorrespondenceTheorems

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- For a finite-dimensional indecomposable $\tau$-rigid module `N`, `tauRigidBrick N` is a
brick. -/
theorem isBrick_tauRigidBrick {N : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (hNind : Indecomposable N)
    (hNtau : let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
      IsTauRigid k N) : IsBrick (tauRigidBrick N) := by
  let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
  let U : Fin 1 → ModuleCat.{u} Λ := fun _ ↦ N
  have hW := isFinDimTorsionClass_fac_of_isTauRigid (k := k) N hNtau
  have hK := mem_radKernel_of_isFinDimTorsionClass (k := k) U hW (fun _ ↦ facClass_self k N) 0
  have hExt := IsTauRigid.isExtProjectiveIn_facClass hNtau
  rw [tauRigidBrick_def]
  exact IsBrick.of_radBrick U (fun i ↦ by rw [Fin.eq_zero i]; exact hExt.2 _ hK) 0
    (by rw [← tauRigidBrick_def]; exact tauRigidBrick_not_isZero (k := k) hNind)

/-- For a finite-dimensional indecomposable $\tau$-rigid module `N`,
`torsionClosure k (tauRigidBrick N) = facClass k N`. -/
theorem torsionClosure_tauRigidBrick_eq_facClass {N : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (hNind : Indecomposable N)
    (hNtau : let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
      IsTauRigid k N) : torsionClosure k (tauRigidBrick N) = facClass k N := by
  have : FiniteDimensional k (tauRigidBrick N) := finiteDimensional_tauRigidBrick (k := k)
  let U : Fin 1 → ModuleCat.{u} Λ := fun _ ↦ N
  have hW := isFinDimTorsionClass_fac_of_isTauRigid (k := k) N hNtau
  have hle : torsionClosure k (tauRigidBrick N) ≤ facClass k N :=
    (torsionClosure_le_iff k hW _).mpr
      ((facClass k N).prop_of_epi (tauRigidBrickProj N) (facClass_self k N))
  exact eq_of_le_of_forall_radBrick (k := k) U (fun _ ↦ inferInstance) (fun _ ↦ hNind)
    (fun i j hij ↦ absurd (Fin.eq_zero i |>.trans (Fin.eq_zero j).symm) hij)
    (facClass_le_biproduct_finOne (k := k) N) (isFinDimTorsionClass_torsionClosure k _) hle
    fun i ↦ by rw [Fin.eq_zero i, ← tauRigidBrick_def]; exact torsionClosure_self k _

/-- For a finite-dimensional indecomposable $\tau$-rigid module `N`, `tauRigidBrick N` is left
finite. -/
theorem isLeftFiniteModule_tauRigidBrick {N : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (hNind : Indecomposable N)
    (hNtau : let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
      IsTauRigid k N) : IsLeftFiniteModule k (tauRigidBrick N) := by
  have : FiniteDimensional k (tauRigidBrick N) := finiteDimensional_tauRigidBrick (k := k)
  exact (isLeftFiniteModule_iff_exists_facClass k _).mpr
    ⟨N, inferInstance, torsionClosure_tauRigidBrick_eq_facClass hNind hNtau⟩

/-- **Demonet–Iyama–Jasso Brick–$\tau$-Rigid Correspondence (Part (i))**: for any finite-dimensional
indecomposable $\tau$-rigid module `N`, `tauRigidBrick N` is the unique finite-dimensional brick
(up to isomorphism) whose torsion closure equals `facClass k N`, and in particular it is left
finite. -/
theorem exists_unique_brick_of_indec_isTauRigid {N : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (hNind : Indecomposable N)
    (hNtau : let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
      IsTauRigid k N) :
    ∃ S : ModuleCat.{u} Λ, FiniteDimensional k S ∧ IsBrick S ∧ IsLeftFiniteModule k S ∧
      facClass k N = torsionClosure k S ∧
      ∀ S' : ModuleCat.{u} Λ, FiniteDimensional k S' → IsBrick S' →
        facClass k N = torsionClosure k S' → Nonempty (S' ≅ S) := by
  have : FiniteDimensional k (tauRigidBrick N) := finiteDimensional_tauRigidBrick (k := k)
  have hbrick := isBrick_tauRigidBrick (k := k) hNind hNtau
  have htc := (torsionClosure_tauRigidBrick_eq_facClass (k := k) hNind hNtau).symm
  exact ⟨tauRigidBrick N, inferInstance, hbrick, isLeftFiniteModule_tauRigidBrick (k := k) hNind
    hNtau, htc, fun S' _ hS'brick hS'tc ↦
      nonempty_iso_of_isBrick_of_torsionClosure_eq (k := k) hS'brick hbrick (hS'tc.symm.trans htc)⟩

/-- Two finite-dimensional indecomposable $\tau$-rigid modules with equal `facClass` are
isomorphic. -/
theorem nonempty_iso_of_indec_isTauRigid_of_facClass_eq {N₁ N₂ : ModuleCat.{u} Λ}
    [FiniteDimensional k N₁] [FiniteDimensional k N₂]
    (h₁ind : Indecomposable N₁) (h₂ind : Indecomposable N₂)
    (h₁tau : let : Module.Finite Λ N₁ := Module.Finite.of_restrictScalars_finite k Λ N₁
      IsTauRigid k N₁)
    (h₂tau : let : Module.Finite Λ N₂ := Module.Finite.of_restrictScalars_finite k Λ N₂
      IsTauRigid k N₂)
    (heq : facClass k N₁ = facClass k N₂) : Nonempty (N₁ ≅ N₂) := by
  have : FiniteDimensional k (tauRigidBrick N₁) := finiteDimensional_tauRigidBrick (k := k)
  have : FiniteDimensional k (tauRigidBrick N₂) := finiteDimensional_tauRigidBrick (k := k)
  have hB₁ := isBrick_tauRigidBrick (k := k) h₁ind h₁tau
  have hB₂ := isBrick_tauRigidBrick (k := k) h₂ind h₂tau
  obtain ⟨eB⟩ := nonempty_iso_of_isBrick_of_torsionClosure_eq (k := k) hB₁ hB₂
    ((torsionClosure_tauRigidBrick_eq_facClass (k := k) h₁ind h₁tau).trans
      (heq.trans (torsionClosure_tauRigidBrick_eq_facClass (k := k) h₂ind h₂tau).symm))
  have hK₁ := mem_radKernel_of_isFinDimTorsionClass (k := k) (fun _ : Fin 1 ↦ N₁)
    (isFinDimTorsionClass_fac_of_isTauRigid (k := k) N₁ h₁tau) (fun _ ↦ facClass_self k N₁) 0
  have hK₂ := mem_radKernel_of_isFinDimTorsionClass (k := k) (fun _ : Fin 1 ↦ N₂)
    (isFinDimTorsionClass_fac_of_isTauRigid (k := k) N₂ h₂tau) (fun _ ↦ facClass_self k N₂) 0
  obtain ⟨g, hg⟩ := exists_lift_of_isExtOneSplit (tauRigidBrickProj N₂)
    (isExtOneSplit_of_iso (Iso.refl N₁) (kernelTauRigidBrickProjIso N₂).symm
      ((IsTauRigid.isExtProjectiveIn_facClass h₁tau).2 _ (heq ▸ hK₂)))
    (tauRigidBrickProj N₁ ≫ eB.hom)
  obtain ⟨f, hf⟩ := exists_lift_of_isExtOneSplit (tauRigidBrickProj N₁)
    (isExtOneSplit_of_iso (Iso.refl N₂) (kernelTauRigidBrickProjIso N₁).symm
      ((IsTauRigid.isExtProjectiveIn_facClass h₂tau).2 _ (heq.symm ▸ hK₁)))
    (tauRigidBrickProj N₂ ≫ eB.inv)
  have : IsIso (g ≫ f) := isIso_of_comp_tauRigidBrickProj_eq hB₁.not_isZero (by
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, eB.hom_inv_id, Category.comp_id])
  have : IsIso (f ≫ g) := isIso_of_comp_tauRigidBrickProj_eq hB₂.not_isZero (by
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, eB.inv_hom_id, Category.comp_id])
  have : Mono g := mono_of_mono g f; have : Epi g := epi_of_epi f g
  have : IsIso g := isIso_of_mono_of_epi g
  exact ⟨asIso g⟩

private lemma exists_indec_extProjective_family_of_functoriallyFinite
    {W : ObjectProperty (ModuleCat.{u} Λ)} (hW : IsFunctoriallyFiniteTorsionClass k W) :
    ∃ (n : ℕ) (Q : Fin n → ModuleCat.{u} Λ),
      (∀ a, FiniteDimensional k (Q a)) ∧ (∀ a, Indecomposable (Q a)) ∧
      (∀ a, IsExtProjectiveIn W (Q a)) ∧
      (∀ a, ∀ _ : Module.Finite Λ (Q a), IsTauRigid k (Q a)) ∧
      W = facClass k (biproduct Q) := by
  obtain ⟨hWclass, M₀, hM₀fin, hWfac⟩ := hW; have : FiniteDimensional k M₀ := hM₀fin
  obtain ⟨_, _, T, _, _, _, _, _, hWT, _, _, hTsplit, _, hWfacT⟩ :=
    exists_proj_minimal_leftApprox (k := k) hWclass (hWfac.trans (facClass_def k M₀))
  obtain ⟨VV, hWVV⟩ := hWclass; have : W.IsClosedUnderIsomorphisms := hWVV.2.2.1
  have hWcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWVV.1).mp ⟨VV, hWVV⟩
  have : W.ContainsZero := hWcl.1; have : W.IsClosedUnderQuotients := hWcl.2.1
  have : W.IsClosedUnderBinaryProducts := hWcl.2.2.2
  let A : ModuleCat.{u} Λ := biproduct T; have hWA : W A := prop_biproduct_fin T hWT
  have : FiniteDimensional k A := hWVV.1 A hWA
  have : IsArtinian Λ A := isArtinian_of_tower k inferInstance
  obtain ⟨n, Q, hQind, ⟨eA⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct A
  have hWQ : ∀ a : Fin n, W (Q a) := fun a ↦ W.prop_of_epi (eA.hom ≫ biproduct.π Q a) hWA
  have hQfin : ∀ a : Fin n, FiniteDimensional k (Q a) := fun a ↦ hWVV.1 (Q a) (hWQ a)
  have hQext : ∀ a : Fin n, IsExtProjectiveIn W (Q a) := fun a ↦
    ⟨hWQ a, fun Y hY ↦ isExtOneSplit_of_retract (biproduct.ι Q a ≫ eA.inv)
      (eA.hom ≫ biproduct.π Q a) (by simp) (isExtOneSplit_biproduct T Y fun t ↦ hTsplit t Y hY)⟩
  refine ⟨n, Q, hQfin, hQind, hQext, fun a _ ↦ ?_, by
    rw [hWfacT, ← facClass_def k A, facClass_of_iso k eA]⟩
  have := hQfin a; rw [isTauRigid_iff]
  exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (Q a) (Q a)).mpr
    fun Y hY ↦ (hQext a).2 Y ((facClass_le_iff k ⟨VV, hWVV⟩ (Q a)).mpr (hWQ a) Y hY)

/-- **Surjectivity of the Brick–$\tau$-Rigid Correspondence**: every left finite brick `S` arises
as `tauRigidBrick N` (up to isomorphism) for a finite-dimensional indecomposable $\tau$-rigid
module `N` satisfying `facClass k N = torsionClosure k S`. -/
theorem exists_indec_isTauRigid_of_isLeftFinite_of_isBrick {S : ModuleCat.{u} Λ}
    (hSbrick : IsBrick S) (hSlf : IsLeftFiniteModule k S) :
    ∃ N : ModuleCat.{u} Λ, FiniteDimensional k N ∧ Indecomposable N ∧
      (∀ _ : Module.Finite Λ N, IsTauRigid k N) ∧
      facClass k N = torsionClosure k S ∧ Nonempty (tauRigidBrick N ≅ S) := by
  obtain ⟨n, Q, hQfin, hQind, hQext, hQtau, hW_eq⟩ :=
    exists_indec_extProjective_family_of_functoriallyFinite (k := k)
      ((isLeftFiniteModule_iff k S).mp hSlf)
  have hS_in_W : torsionClosure k S S := torsionClosure_self k S
  rw [hW_eq, facClass_iff] at hS_in_W; obtain ⟨⟨d, π, hEpi_π⟩, hSfinProp⟩ := hS_in_W
  have : FiniteDimensional k S := (finDimProp_iff k Λ S).mp hSfinProp
  obtain ⟨l, hl⟩ := exists_component_comp_ne_zero (fun (h0 : π = 0) ↦
    hSbrick.not_isZero (isZero_of_epi_zero_hom (by rw [← h0]; exact hEpi_π)))
  have hex_a : ∃ a : Fin n,
      biproduct.ι Q a ≫ biproduct.ι (fun _ : Fin d ↦ biproduct Q) l ≫ π ≠ 0 := by
    by_contra! hall; exact hl (biproduct.hom_ext' _ _ fun a ↦ by simpa using hall a)
  obtain ⟨a, ha⟩ := hex_a
  let φ : Q a ⟶ S := biproduct.ι Q a ≫ biproduct.ι (fun _ : Fin d ↦ biproduct Q) l ≫ π
  have hQa_in : torsionClosure k S (Q a) := (hQext a).1
  have : Epi φ := epi_of_ne_zero_of_mem_torsionClosure_of_isBrick (k := k) hSbrick hQa_in ha
  have := hQfin a; have := finiteDimensional_tauRigidBrick (k := k) (N := Q a)
  have hS_in_fac : facClass k (Q a) S :=
    ⟨⟨1, biproduct.π (fun _ : Fin 1 ↦ Q a) 0 ≫ φ, epi_comp _ φ⟩, hSfinProp⟩
  let : Module.Finite Λ (Q a) := Module.Finite.of_restrictScalars_finite k Λ (Q a)
  have hfac_eq : facClass k (Q a) = torsionClosure k S :=
    le_antisymm
      ((facClass_le_iff k (isFinDimTorsionClass_torsionClosure k S) (Q a)).mpr hQa_in)
      ((torsionClosure_le_iff k
        (isFinDimTorsionClass_fac_of_isTauRigid (k := k) (Q a) (hQtau a inferInstance)) S).mpr
        hS_in_fac)
  exact ⟨Q a, hQfin a, hQind a, hQtau a, hfac_eq,
    nonempty_iso_of_isBrick_of_torsionClosure_eq (k := k)
      (isBrick_tauRigidBrick (k := k) (hQind a) (hQtau a inferInstance)) hSbrick
      ((torsionClosure_tauRigidBrick_eq_facClass (k := k) (hQind a)
        (hQtau a inferInstance)).trans hfac_eq)⟩

end CorrespondenceTheorems

section Bijection

variable (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- **Demonet–Iyama–Jasso Brick–$\tau$-Rigid Correspondence (Part (ii))**: the radical quotient
assignment `N ↦ tauRigidBrick N` induces a bijection between isomorphism classes of
finite-dimensional indecomposable $\tau$-rigid modules and isomorphism classes of
finite-dimensional left finite bricks in `ModuleCat.{u} Λ`. -/
noncomputable def indecTauRigidEquivLeftFiniteBrick :
    Skeleton (indecTauRigidProp k Λ).FullSubcategory ≃
      Skeleton (leftFiniteBrickProp k Λ).FullSubcategory :=
  let fwd : Skeleton (indecTauRigidProp k Λ).FullSubcategory →
      Skeleton (leftFiniteBrickProp k Λ).FullSubcategory :=
    (indecTauRigidProp k Λ).skeletonLift
      (fun N ↦
        have hN := (indecTauRigidProp_iff k Λ N.obj).mp N.property
        have := hN.1
        let : Module.Finite Λ N.obj := Module.Finite.of_restrictScalars_finite k Λ N.obj
        toSkeleton ⟨tauRigidBrick N.obj, (leftFiniteBrickProp_iff k Λ _).mpr
          ⟨finiteDimensional_tauRigidBrick (k := k),
            isBrick_tauRigidBrick (k := k) hN.2.1 (hN.2.2 inferInstance),
            isLeftFiniteModule_tauRigidBrick (k := k) hN.2.1 (hN.2.2 inferInstance)⟩⟩)
      (fun N₁ N₂ ⟨e⟩ ↦ by
        have h1 := (indecTauRigidProp_iff k Λ N₁.obj).mp N₁.property
        have h2 := (indecTauRigidProp_iff k Λ N₂.obj).mp N₂.property
        have := h1.1; have := h2.1
        have := finiteDimensional_tauRigidBrick (k := k) (N := N₁.obj)
        have := finiteDimensional_tauRigidBrick (k := k) (N := N₂.obj)
        let : Module.Finite Λ N₁.obj := Module.Finite.of_restrictScalars_finite k Λ N₁.obj
        let : Module.Finite Λ N₂.obj := Module.Finite.of_restrictScalars_finite k Λ N₂.obj
        exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
          (leftFiniteBrickProp k Λ) _ _).mpr
          (nonempty_iso_of_isBrick_of_torsionClosure_eq (k := k)
            (isBrick_tauRigidBrick (k := k) h1.2.1 (h1.2.2 inferInstance))
            (isBrick_tauRigidBrick (k := k) h2.2.1 (h2.2.2 inferInstance))
            ((torsionClosure_tauRigidBrick_eq_facClass (k := k) h1.2.1
                (h1.2.2 inferInstance)).trans
              ((facClass_of_iso k e).trans (torsionClosure_tauRigidBrick_eq_facClass (k := k)
                h2.2.1 (h2.2.2 inferInstance)).symm))))
  Equiv.ofBijective fwd
    ⟨fun x y hxy ↦ by
      set X := (fromSkeleton _).obj x; set Y := (fromSkeleton _).obj y
      have hX := (indecTauRigidProp_iff k Λ X.obj).mp X.property
      have hY := (indecTauRigidProp_iff k Λ Y.obj).mp Y.property
      have := hX.1; have := hY.1
      let : Module.Finite Λ X.obj := Module.Finite.of_restrictScalars_finite k Λ X.obj
      let : Module.Finite Λ Y.obj := Module.Finite.of_restrictScalars_finite k Λ Y.obj
      rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at hxy
      dsimp only [fwd] at hxy
      rw [ObjectProperty.skeletonLift_toSkeleton, ObjectProperty.skeletonLift_toSkeleton] at hxy
      have hiso := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
        (leftFiniteBrickProp k Λ) _ _).mp hxy
      have hfac : facClass k X.obj = facClass k Y.obj := by
        rw [← torsionClosure_tauRigidBrick_eq_facClass (k := k) hX.2.1 (hX.2.2 inferInstance),
          ← torsionClosure_tauRigidBrick_eq_facClass (k := k) hY.2.1 (hY.2.2 inferInstance)]
        exact torsionClosure_eq_of_iso k hiso.some
      have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
        (indecTauRigidProp k Λ) X.property Y.property).mpr
        (nonempty_iso_of_indec_isTauRigid_of_facClass_eq (k := k) hX.2.1 hY.2.1
          (hX.2.2 inferInstance) (hY.2.2 inferInstance) hfac)
      rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls,
    fun y ↦ by
      set Y := (fromSkeleton _).obj y
      have hY := (leftFiniteBrickProp_iff k Λ Y.obj).mp Y.property; have := hY.1
      obtain ⟨N, hNfin, hNind, hNtau, _, ⟨e⟩⟩ :=
        exists_indec_isTauRigid_of_isLeftFinite_of_isBrick (k := k) hY.2.1 hY.2.2
      refine ⟨toSkeleton ⟨N, (indecTauRigidProp_iff k Λ N).mpr ⟨hNfin, hNind, hNtau⟩⟩, ?_⟩
      dsimp only [fwd]
      rw [ObjectProperty.skeletonLift_toSkeleton, ← toSkeleton_fromSkeleton_obj y]
      exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
        (leftFiniteBrickProp k Λ) _ _).mpr ⟨e⟩⟩

/-- Evaluating `indecTauRigidEquivLeftFiniteBrick` on the isomorphism class of `N` produces the
isomorphism class of `tauRigidBrick N`. -/
@[simp]
theorem indecTauRigidEquivLeftFiniteBrick_toSkeleton (N : ModuleCat.{u} Λ)
    (hN : indecTauRigidProp k Λ N) :
    indecTauRigidEquivLeftFiniteBrick k Λ (toSkeleton ⟨N, hN⟩) =
      toSkeleton ⟨tauRigidBrick N, by
        have := hN.1
        let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
        exact (leftFiniteBrickProp_iff k Λ _).mpr
          ⟨finiteDimensional_tauRigidBrick (k := k),
            isBrick_tauRigidBrick (k := k) hN.2.1 (hN.2.2 inferInstance),
            isLeftFiniteModule_tauRigidBrick (k := k) hN.2.1 (hN.2.2 inferInstance)⟩⟩ :=
  ObjectProperty.skeletonLift_toSkeleton (indecTauRigidProp k Λ) ⟨N, hN⟩

/-- The image of the isomorphism class of `N` under `indecTauRigidEquivLeftFiniteBrick` has
torsion closure equal to `facClass k N`. -/
theorem torsionClosure_indecTauRigidEquivLeftFiniteBrick_toSkeleton (N : ModuleCat.{u} Λ)
    (hN : indecTauRigidProp k Λ N) :
    torsionClosure k
        ((fromSkeleton (leftFiniteBrickProp k Λ).FullSubcategory).obj
          (indecTauRigidEquivLeftFiniteBrick k Λ (toSkeleton ⟨N, hN⟩))).obj =
      facClass k N := by
  have := hN.1; let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
  rw [indecTauRigidEquivLeftFiniteBrick_toSkeleton]
  have e := (leftFiniteBrickProp k Λ).ι.mapIso (fromSkeletonToSkeletonIso
    ⟨tauRigidBrick N, (leftFiniteBrickProp_iff k Λ _).mpr
      ⟨finiteDimensional_tauRigidBrick (k := k),
        isBrick_tauRigidBrick (k := k) hN.2.1 (hN.2.2 inferInstance),
        isLeftFiniteModule_tauRigidBrick (k := k) hN.2.1 (hN.2.2 inferInstance)⟩⟩)
  exact (torsionClosure_eq_of_iso k e).trans
    (torsionClosure_tauRigidBrick_eq_facClass (k := k) hN.2.1 (hN.2.2 inferInstance))

/-- For any left finite brick `S`, the inverse image of `toSkeleton ⟨S, hS⟩` under
`indecTauRigidEquivLeftFiniteBrick` has `facClass` equal to `torsionClosure k S`. -/
theorem facClass_indecTauRigidEquivLeftFiniteBrick_symm_toSkeleton (S : ModuleCat.{u} Λ)
    (hS : leftFiniteBrickProp k Λ S) :
    facClass k ((fromSkeleton (indecTauRigidProp k Λ).FullSubcategory).obj
      ((indecTauRigidEquivLeftFiniteBrick k Λ).symm (toSkeleton ⟨S, hS⟩))).obj =
      torsionClosure k S := by
  let x := (indecTauRigidEquivLeftFiniteBrick k Λ).symm (toSkeleton ⟨S, hS⟩)
  let X := (fromSkeleton (indecTauRigidProp k Λ).FullSubcategory).obj x
  have hx : indecTauRigidEquivLeftFiniteBrick k Λ (toSkeleton X) = toSkeleton ⟨S, hS⟩ := by
    rw [toSkeleton_fromSkeleton_obj]
    exact (indecTauRigidEquivLeftFiniteBrick k Λ).apply_symm_apply _
  rw [indecTauRigidEquivLeftFiniteBrick_toSkeleton] at hx
  have hiso := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
    (leftFiniteBrickProp k Λ) _ _).mp hx
  have hX := (indecTauRigidProp_iff k Λ X.obj).mp X.property
  have := hX.1; let : Module.Finite Λ X.obj := Module.Finite.of_restrictScalars_finite k Λ X.obj
  exact (torsionClosure_tauRigidBrick_eq_facClass (k := k) hX.2.1 (hX.2.2 inferInstance)).symm.trans
    (torsionClosure_eq_of_iso k hiso.some)

end Bijection

end BrickTauRigidCorrespondence

/-! ### 3. $\tau$-Tilting Finiteness and Demonet–Iyama–Jasso Theorem 4.2 -/

section TauTiltingFiniteness

section Defs

variable (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]

/-- A `k`-algebra `Λ` is **$\tau$-tilting finite** if `mod(Λ)` has only finitely many
functorially finite torsion classes. -/
def IsTauTiltingFinite : Prop :=
  Finite { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T }

lemma isTauTiltingFinite_def :
    IsTauTiltingFinite k Λ =
      Finite { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T } :=
  rfl

@[simp, grind =] lemma isTauTiltingFinite_iff :
    IsTauTiltingFinite k Λ ↔
      Finite { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T } :=
  Iff.rfl

end Defs

section Theorem42

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

private lemma isFunctoriallyFiniteTorsionClass_finDimProp :
    IsFunctoriallyFiniteTorsionClass k (finDimProp k Λ) := by
  have hT : IsFinDimTorsionClass k Λ (finDimProp k Λ) := by
    refine ⟨IsZero, le_rfl, fun X hX ↦ ?_, inferInstance, inferInstance,
      fun _ _ f _ hB ↦ hB.eq_of_tgt f 0, fun X hX ↦ ?_⟩
    · have := ModuleCat.isZero_iff_subsingleton.mp hX
      exact (finDimProp_iff k Λ X).mpr inferInstance
    · let S : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)
      have hEx : S.Exact := by rw [ShortComplex.moduleCat_exact_iff]; intro x _; exact ⟨x, rfl⟩
      exact ⟨S, rfl, ShortComplex.ShortExact.mk hEx, hX, isZero_zero _⟩
  have hΛfin : finDimProp k Λ (ModuleCat.of Λ Λ) := by
    have haux : ∀ X : ModuleCat.{u} Λ, X = ModuleCat.of Λ Λ → finDimProp k Λ X := fun X hX ↦ by
      let e : X ≃ₗ[k] Λ :=
        { toFun := fun x ↦ (eqToHom hX).hom x, invFun := fun x ↦ (eqToHom hX.symm).hom x,
          left_inv := fun x ↦ by change (eqToHom hX ≫ eqToHom hX.symm).hom x = x; simp,
          right_inv := fun x ↦ by change (eqToHom hX.symm ≫ eqToHom hX).hom x = x; simp,
          map_add' := fun x y ↦ map_add (eqToHom hX).hom x y,
          map_smul' := fun c x ↦ by
            change (eqToHom hX).hom ((algebraMap k Λ c) • x) = c • (eqToHom hX).hom x
            rw [(eqToHom hX).hom.map_smul]
            change algebraMap k Λ c * (eqToHom hX).hom x = c • (eqToHom hX).hom x
            rw [Algebra.smul_def] }
      exact e.symm.finiteDimensional
    exact haux (ModuleCat.of Λ Λ) rfl
  refine ⟨hT, ModuleCat.of Λ Λ, hΛfin, le_antisymm ?_ fun X hX ↦ hX.2⟩
  intro X hX; have : FiniteDimensional k X := hX
  have : Module.Finite Λ X := Module.Finite.of_restrictScalars_finite k Λ X
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Λ) (M := X)
  let π : (⨁ fun _ : Fin n ↦ ModuleCat.of Λ Λ) ⟶ X :=
    biproduct.desc fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ X (s i))
  refine ⟨⟨n, π, (ModuleCat.epi_iff_surjective π).mpr fun x ↦ ?_⟩, hX⟩
  have hx : x ∈ Submodule.span Λ (Set.range s) := hs.symm ▸ Submodule.mem_top
  rw [← Finsupp.range_linearCombination] at hx; obtain ⟨c, rfl⟩ := hx
  refine ⟨∑ i : Fin n, (biproduct.ι (fun _ : Fin n ↦ ModuleCat.of Λ Λ) i).hom (c i), ?_⟩
  simp only [Finsupp.linearCombination_apply]
  change π.hom (∑ i : Fin n, (biproduct.ι (fun _ : Fin n ↦ ModuleCat.of Λ Λ) i).hom (c i)) =
    Finsupp.sum c fun i a ↦ a • s i
  rw [map_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (biproduct.ι (fun _ : Fin n ↦ ModuleCat.of Λ Λ) i ≫ π).hom (c i) = c i • s i
  rw [biproduct.ι_desc]; exact LinearMap.toSpanSingleton_apply Λ X (s i) (c i)

/-- If `Λ` is $\tau$-tilting finite, then every finite-dimensional torsion class in `mod(Λ)` is
functorially finite. -/
theorem IsTauTiltingFinite.forall_isFunctoriallyFiniteTorsionClass
    (h : IsTauTiltingFinite k Λ) {U : ObjectProperty (ModuleCat.{u} Λ)}
    (hU : IsFinDimTorsionClass k Λ U) : IsFunctoriallyFiniteTorsionClass k U := by
  classical
  by_contra hnot
  let Step (W : ObjectProperty (ModuleCat.{u} Λ)) : Prop :=
    IsFunctoriallyFiniteTorsionClass k W ∧ U < W
  have hStep0 : Step (finDimProp k Λ) := by
    refine ⟨isFunctoriallyFiniteTorsionClass_finDimProp, ?_⟩
    obtain ⟨VU, hUVU⟩ := hU
    exact lt_of_le_of_ne hUVU.1 fun heq ↦ hnot (heq ▸ isFunctoriallyFiniteTorsionClass_finDimProp)
  have hNext : ∀ W, Step W → ∃ W', Step W' ∧ W' < W := by
    rintro W ⟨⟨hW, M, hMfin, hWfac⟩, hUlt⟩; have : FiniteDimensional k M := hMfin
    obtain ⟨S, hSprop, hScov⟩ :=
      exists_finset_lt_isFinDimTorsionClass_le (k := k) hW (hWfac.trans (facClass_def k M))
    obtain ⟨W', hW'mem, hUle⟩ := hScov U hU hUlt
    obtain ⟨hW'lt, hW'class, M', hM'fin, hW'fac⟩ := hSprop W' hW'mem
    have hW'ff : IsFunctoriallyFiniteTorsionClass k W' :=
      ⟨hW'class, M', hM'fin, hW'fac.trans (facClass_def k M').symm⟩
    exact ⟨W', ⟨hW'ff, lt_of_le_of_ne hUle fun heq ↦ hnot (heq ▸ hW'ff)⟩, hW'lt⟩
  let seq : ℕ → { W : ObjectProperty (ModuleCat.{u} Λ) // Step W } :=
    Nat.rec ⟨finDimProp k Λ, hStep0⟩ fun _ cur ↦
      ⟨Classical.choose (hNext cur.val cur.property), (Classical.choose_spec
          (hNext cur.val cur.property)).1⟩
  have hanti : StrictAnti (fun n ↦ (seq n).val) :=
    strictAnti_nat_of_succ_lt fun n ↦ (Classical.choose_spec (hNext (seq n).val (seq n).property)).2
  have : Finite { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T } :=
    (isTauTiltingFinite_iff k Λ).mp h
  have : Finite ℕ := Finite.of_injective (fun n ↦ (⟨(seq n).val, (seq n).property.1⟩ :
      { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T }))
    fun _ _ hab ↦ hanti.injective (congrArg (fun x ↦ x.val) hab)
  exact _root_.not_finite ℕ

/-- If `Λ` is $\tau$-tilting finite, then every finite-dimensional `Λ`-module is left finite. -/
theorem IsTauTiltingFinite.forall_isLeftFiniteModule (h : IsTauTiltingFinite k Λ)
    (M : ModuleCat.{u} Λ) [FiniteDimensional k M] : IsLeftFiniteModule k M :=
  (isLeftFiniteModule_iff k M).mpr
    (h.forall_isFunctoriallyFiniteTorsionClass (isFinDimTorsionClass_torsionClosure k M))

omit [FiniteDimensional k Λ] in
private lemma finite_leftFiniteBricks_of_isTauTiltingFinite (h : IsTauTiltingFinite k Λ) :
    Finite (Skeleton (leftFiniteBrickProp k Λ).FullSubcategory) := by
  have : Finite { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T } :=
    (isTauTiltingFinite_iff k Λ).mp h
  let f : Skeleton (leftFiniteBrickProp k Λ).FullSubcategory →
      { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T } := fun x ↦
    let X := (fromSkeleton _).obj x
    have hX := (leftFiniteBrickProp_iff k Λ X.obj).mp X.property
    ⟨torsionClosure k X.obj, (isLeftFiniteModule_iff k X.obj).mp hX.2.2⟩
  refine Finite.of_injective f fun x y hxy ↦ ?_
  set X := (fromSkeleton _).obj x; set Y := (fromSkeleton _).obj y
  have hX := (leftFiniteBrickProp_iff k Λ X.obj).mp X.property
  have hY := (leftFiniteBrickProp_iff k Λ Y.obj).mp Y.property
  have := hX.1; have := hY.1
  have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
    (leftFiniteBrickProp k Λ) X.property Y.property).mpr
    (nonempty_iso_of_isBrick_of_torsionClosure_eq (k := k) hX.2.1 hY.2.1
      (congrArg Subtype.val hxy))
  rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls

private lemma isTauTiltingFinite_of_finite_leftFiniteBricks
    (hfin : Finite (Skeleton (leftFiniteBrickProp k Λ).FullSubcategory)) :
    IsTauTiltingFinite k Λ := by
  classical
  have : Finite (Skeleton (indecTauRigidProp k Λ).FullSubcategory) :=
    (indecTauRigidEquivLeftFiniteBrick k Λ).finite_iff.mpr hfin
  let extProjSet : { T : ObjectProperty (ModuleCat.{u} Λ) //
      IsFunctoriallyFiniteTorsionClass k T } →
      Set (Skeleton (indecTauRigidProp k Λ).FullSubcategory) :=
    fun T ↦ { x | IsExtProjectiveIn T.val ((fromSkeleton _).obj x).obj }
  refine (isTauTiltingFinite_iff k Λ).mpr (Finite.of_injective extProjSet fun T₁ T₂ h12 ↦ ?_)
  have hle : ∀ (A B : { T : ObjectProperty (ModuleCat.{u} Λ) //
      IsFunctoriallyFiniteTorsionClass k T }), extProjSet A = extProjSet B → A.val ≤ B.val :=
    fun A B heq ↦ by
    obtain ⟨n, Q, hQfin, hQind, hQext, hQtau, hA_eq⟩ :=
      exists_indec_extProjective_family_of_functoriallyFinite (k := k) A.property
    obtain ⟨VA, hAV⟩ := A.property.1; have : A.val.IsClosedUnderIsomorphisms := hAV.2.2.1
    obtain ⟨VB, hBV⟩ := B.property.1; have : B.val.IsClosedUnderIsomorphisms := hBV.2.2.1
    have hBcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) B.val hBV.1).mp ⟨VB, hBV⟩
    have : B.val.ContainsZero := hBcl.1; have : B.val.IsClosedUnderQuotients := hBcl.2.1
    have : B.val.IsClosedUnderBinaryProducts := hBcl.2.2.2
    have hBbip : B.val (biproduct Q) := prop_biproduct_fin Q fun a ↦ by
      let obj : (indecTauRigidProp k Λ).FullSubcategory :=
        ⟨Q a, (indecTauRigidProp_iff k Λ _).mpr ⟨hQfin a, hQind a, hQtau a⟩⟩
      have hxA : toSkeleton obj ∈ extProjSet A :=
        (hQext a).of_iso ((indecTauRigidProp k Λ).ι.mapIso (fromSkeletonToSkeletonIso obj)).symm
      have hxB : IsExtProjectiveIn B.val ((fromSkeleton _).obj (toSkeleton obj)).obj :=
        (Set.ext_iff.mp heq (toSkeleton obj)).mp hxA
      exact B.val.prop_of_iso ((indecTauRigidProp k Λ).ι.mapIso
          (fromSkeletonToSkeletonIso obj)) hxB.1
    intro X hAX; rw [hA_eq, facClass_iff] at hAX; obtain ⟨⟨d, π, _⟩, _⟩ := hAX
    exact B.val.prop_of_epi π (prop_biproduct_fin _ fun _ ↦ hBbip)
  exact Subtype.ext (le_antisymm (hle T₁ T₂ h12) (hle T₂ T₁ h12.symm))

/-- **Demonet–Iyama–Jasso Theorem 4.2**: for any finite-dimensional `k`-algebra `Λ`, the following
are equivalent:
1. `Λ` is $\tau$-tilting finite;
2. `mod(Λ)` has only finitely many bricks up to isomorphism;
3. `mod(Λ)` has only finitely many left finite bricks up to isomorphism;
4. `mod(Λ)` has only finitely many finite-dimensional torsion classes. -/
theorem isTauTiltingFinite_tfae :
    List.TFAE
      [ IsTauTiltingFinite k Λ,
        Finite (Skeleton (brickProp k Λ).FullSubcategory),
        Finite (Skeleton (leftFiniteBrickProp k Λ).FullSubcategory),
        Finite { U : ObjectProperty (ModuleCat.{u} Λ) // IsFinDimTorsionClass k Λ U } ] := by
  tfae_have 1 → 3 := finite_leftFiniteBricks_of_isTauTiltingFinite
  tfae_have 3 → 1 := isTauTiltingFinite_of_finite_leftFiniteBricks
  tfae_have 2 → 3 := fun hfin ↦ by
    let ι : Skeleton (leftFiniteBrickProp k Λ).FullSubcategory →
        Skeleton (brickProp k Λ).FullSubcategory :=
      (ObjectProperty.ιOfLE fun S hS ↦ ⟨hS.1, hS.2.1⟩).mapSkeleton.obj
    refine Finite.of_injective ι fun x y hxy ↦ ?_
    rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at hxy ⊢
    dsimp only [ι] at hxy
    rw [Functor.mapSkeleton_obj_toSkeleton, Functor.mapSkeleton_obj_toSkeleton,
      ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso] at hxy
    exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mpr hxy
  tfae_have 1 → 2 := fun h ↦ by
    have := finite_leftFiniteBricks_of_isTauTiltingFinite h
    let f : Skeleton (brickProp k Λ).FullSubcategory →
        Skeleton (leftFiniteBrickProp k Λ).FullSubcategory := fun x ↦
      let X := (fromSkeleton _).obj x
      have hX := (brickProp_iff k Λ X.obj).mp X.property; have := hX.1
      toSkeleton ⟨X.obj, (leftFiniteBrickProp_iff k Λ X.obj).mpr
        ⟨hX.1, hX.2, h.forall_isLeftFiniteModule X.obj⟩⟩
    refine Finite.of_injective f fun x y hxy ↦ ?_
    set X := (fromSkeleton _).obj x; set Y := (fromSkeleton _).obj y
    dsimp only [f] at hxy
    have hiso := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
      (leftFiniteBrickProp k Λ) _ _).mp hxy
    have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
      (brickProp k Λ) X.property Y.property).mpr hiso
    rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls
  tfae_have 1 → 4 := fun h ↦
    have : Finite { T : ObjectProperty (ModuleCat.{u} Λ) //
        IsFunctoriallyFiniteTorsionClass k T } := (isTauTiltingFinite_iff k Λ).mp h
    Finite.of_injective
      (fun U : { U : ObjectProperty (ModuleCat.{u} Λ) // IsFinDimTorsionClass k Λ U } ↦
        (⟨U.val, h.forall_isFunctoriallyFiniteTorsionClass U.property⟩ :
          { T : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k T }))
      fun _ _ heq ↦ Subtype.ext (congrArg (fun x ↦ x.val) heq)
  tfae_have 4 → 1 := fun _ ↦
    (isTauTiltingFinite_iff k Λ).mpr
      (Finite.of_injective
        (fun T : { T : ObjectProperty (ModuleCat.{u} Λ) //
            IsFunctoriallyFiniteTorsionClass k T } ↦
          (⟨T.val, T.property.1⟩ :
            { U : ObjectProperty (ModuleCat.{u} Λ) // IsFinDimTorsionClass k Λ U }))
        fun _ _ heq ↦ Subtype.ext (congrArg (fun x ↦ x.val) heq))
  tfae_finish

/-- A finite-dimensional `k`-algebra `Λ` is $\tau$-tilting finite if and only if `mod(Λ)` has only
finitely many bricks up to isomorphism. -/
theorem isTauTiltingFinite_iff_finite_bricks :
    IsTauTiltingFinite k Λ ↔ Finite (Skeleton (brickProp k Λ).FullSubcategory) :=
  (isTauTiltingFinite_tfae (k := k) (Λ := Λ)).out 1 2

/-- A finite-dimensional `k`-algebra `Λ` is $\tau$-tilting finite if and only if `mod(Λ)` has only
finitely many left finite bricks up to isomorphism. -/
theorem isTauTiltingFinite_iff_finite_leftFiniteBricks :
    IsTauTiltingFinite k Λ ↔ Finite (Skeleton (leftFiniteBrickProp k Λ).FullSubcategory) :=
  (isTauTiltingFinite_tfae (k := k) (Λ := Λ)).out 1 3

/-- A finite-dimensional `k`-algebra `Λ` is $\tau$-tilting finite if and only if `mod(Λ)` has only
finitely many finite-dimensional torsion classes. -/
theorem isTauTiltingFinite_iff_finite_isFinDimTorsionClass :
    IsTauTiltingFinite k Λ ↔
      Finite { U : ObjectProperty (ModuleCat.{u} Λ) // IsFinDimTorsionClass k Λ U } :=
  (isTauTiltingFinite_tfae (k := k) (Λ := Λ)).out 1 4

end Theorem42

end TauTiltingFiniteness

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma finrank_eq_one_of_isBrick_of_rat_linear {Λ : Type} [Ring Λ] [Algebra ℚ Λ]
    {S : ModuleCat.{0} Λ} [FiniteDimensional ℚ S] (hS : IsBrick S)
    (hlift : ∀ φ : S →ₗ[ℚ] S, ∃ ψ : S ⟶ S, ∀ x, ψ.hom x = φ x) :
    Module.finrank ℚ S = 1 := by
  have hnt : Nontrivial S := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hS.not_isZero (ModuleCat.isZero_iff_subsingleton.mpr hsub)
  have hpos : 0 < Module.finrank ℚ S := Module.finrank_pos
  by_contra hne1
  have hgt : 1 < Module.finrank ℚ S := by omega
  let b := Module.finBasis ℚ S
  let i0 : Fin (Module.finrank ℚ S) := ⟨0, hpos⟩; let i1 : Fin (Module.finrank ℚ S) := ⟨1, hgt⟩
  let φ : S →ₗ[ℚ] S := (LinearMap.toSpanSingleton ℚ S (b i0)).comp (b.coord i0)
  obtain ⟨ψ, hψ⟩ := hlift φ
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ b.ne_zero i0 <| by
    have h1 := hψ (b i0); rw [h0] at h1; simpa [φ] using h1.symm
  have : IsIso ψ := hS.2 ψ hψ_ne
  have hinj : Function.Injective ψ.hom := (ModuleCat.mono_iff_injective ψ).mp inferInstance
  have hne01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  exact b.ne_zero i1 (hinj (by rw [map_zero, hψ]; simp [φ, b.coord_apply, b.repr_self, hne01.symm]))

/-- Positive witness: `ℚ` is $\tau$-tilting finite (`ℚ` itself is the unique brick up to
isomorphism). -/
theorem isTauTiltingFinite_rat : IsTauTiltingFinite ℚ ℚ := by
  rw [isTauTiltingFinite_iff_finite_bricks]
  have hsub : Subsingleton (Skeleton (brickProp ℚ ℚ).FullSubcategory) := ⟨fun x y ↦ by
    set X := (fromSkeleton _).obj x; set Y := (fromSkeleton _).obj y
    have hX := (brickProp_iff ℚ ℚ X.obj).mp X.property
    have hY := (brickProp_iff ℚ ℚ Y.obj).mp Y.property
    have := hX.1; have := hY.1
    have h1 : Module.finrank ℚ X.obj = 1 :=
      finrank_eq_one_of_isBrick_of_rat_linear hX.2 fun φ ↦ ⟨ModuleCat.ofHom φ, fun _ ↦ rfl⟩
    have h2 : Module.finrank ℚ Y.obj = 1 :=
      finrank_eq_one_of_isBrick_of_rat_linear hY.2 fun φ ↦ ⟨ModuleCat.ofHom φ, fun _ ↦ rfl⟩
    have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
      (brickProp ℚ ℚ) X.property Y.property).mpr
      ⟨(LinearEquiv.ofFinrankEq (X.obj : Type) (Y.obj : Type) (h1.trans h2.symm)).toModuleIso⟩
    rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls⟩
  exact Finite.of_subsingleton

/-- Positive witness on a non-semisimple algebra: `DualNumber ℚ` is finite-dimensional over `ℚ`
and $\tau$-tilting finite (its unique brick up to isomorphism is the trivial module `ℚ`). -/
theorem isTauTiltingFinite_dualNumber_rat :
    let Λ := DualNumber ℚ
    FiniteDimensional ℚ Λ ∧ IsTauTiltingFinite ℚ Λ := by
  let Λ := DualNumber ℚ
  have hΛfin : FiniteDimensional ℚ Λ := FiniteDimensional.of_injective
    ({ toFun := fun x : Λ ↦ (x.fst, x.snd), map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Λ →ₗ[ℚ] ℚ × ℚ)
    fun a b h ↦ by ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  refine ⟨hΛfin, ?_⟩; rw [isTauTiltingFinite_iff_finite_bricks]
  let : Module Λ ℚ :=
    { smul := fun r x ↦ r.fst * x, one_smul := fun x ↦ one_mul x,
      mul_smul := fun r s x ↦ by change (r.fst * s.fst) * x = r.fst * (s.fst * x); rw [mul_assoc],
      smul_zero := fun _ ↦ mul_zero _, smul_add := fun _ _ _ ↦ mul_add _ _ _,
      add_smul := fun _ _ _ ↦ add_mul _ _ _, zero_smul := fun _ ↦ zero_mul _ }
  let S₀ : ModuleCat.{0} Λ := ModuleCat.of Λ ℚ
  have hAnn : ∀ (S : ModuleCat.{0} Λ), IsBrick S → ∀ x : S, (DualNumber.eps : Λ) • x = 0 :=
    fun S hS x ↦ by
    let f : S ⟶ S := ModuleCat.ofHom
      { toFun := fun v ↦ (DualNumber.eps : Λ) • v, map_add' := fun _ _ ↦ smul_add _ _ _,
        map_smul' := fun r v ↦ by
          rw [RingHom.id_apply, smul_smul, smul_smul, mul_comm DualNumber.eps r] }
    have hff : f ≫ f = 0 := by
      apply ModuleCat.hom_ext; refine LinearMap.ext fun v ↦ ?_
      change (DualNumber.eps : Λ) • ((DualNumber.eps : Λ) • v) = 0
      rw [smul_smul, DualNumber.eps_mul_eps, zero_smul]
    by_cases hf0 : f = 0
    · exact ConcreteCategory.congr_hom hf0 x
    · have : IsIso f := hS.2 f hf0
      exact False.elim (hf0 (by
        calc f = (f ≫ f) ≫ inv f := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
          _ = 0 := by rw [hff, zero_comp]))
  have hSmul : ∀ (S : ModuleCat.{0} Λ), IsBrick S → ∀ (r : Λ) (x : S), r • x = r.fst • x :=
    fun S hS r x ↦ by
    have hr : r = algebraMap ℚ Λ r.fst + algebraMap ℚ Λ r.snd * DualNumber.eps :=
      TrivSqZeroExt.ext
        (by
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero, add_zero]
          rfl)
        (by
          rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]
          change r.snd = 0 + (r.snd * 1 + 0 * 0); ring)
    calc r • x
        = (algebraMap ℚ Λ r.fst + algebraMap ℚ Λ r.snd * DualNumber.eps) • x := by rw [← hr]
      _ = (algebraMap ℚ Λ r.fst) • x + (algebraMap ℚ Λ r.snd) • ((DualNumber.eps : Λ) • x) := by
          rw [add_smul, mul_smul]
      _ = r.fst • x := by rw [hAnn S hS x, smul_zero, add_zero, algebraMap_smul]
  have hIsoS₀ : ∀ (S : ModuleCat.{0} Λ), FiniteDimensional ℚ S → IsBrick S → Nonempty (S ≅ S₀) :=
    fun S _ hS ↦ by
    have h1 : Module.finrank ℚ S = 1 :=
      finrank_eq_one_of_isBrick_of_rat_linear hS fun φ ↦
        ⟨ModuleCat.ofHom (X := S) (Y := S)
          { toFun := φ, map_add' := φ.map_add,
            map_smul' := fun r x ↦ (by
              rw [RingHom.id_apply, hSmul S hS r x, hSmul S hS r (φ x), φ.map_smul]) },
          fun _ ↦ rfl⟩
    let eQ : (S : Type) ≃ₗ[ℚ] (S₀ : Type) :=
      LinearEquiv.ofFinrankEq (S : Type) ℚ (h1.trans (Module.finrank_self ℚ).symm)
    let eΛ : (S : Type) ≃ₗ[Λ] (S₀ : Type) :=
      { toEquiv := eQ.toEquiv, map_add' := eQ.map_add, map_smul' := fun r x ↦ by
          rw [RingHom.id_apply, hSmul S hS r x]; change eQ (r.fst • x) = r.fst * eQ x
          rw [eQ.map_smul, smul_eq_mul] }
    exact ⟨eΛ.toModuleIso⟩
  have hsub : Subsingleton (Skeleton (brickProp ℚ Λ).FullSubcategory) := ⟨fun x y ↦ by
    set X := (fromSkeleton _).obj x; set Y := (fromSkeleton _).obj y
    have hX := (brickProp_iff ℚ Λ X.obj).mp X.property
    have hY := (brickProp_iff ℚ Λ Y.obj).mp Y.property
    obtain ⟨eX⟩ := hIsoS₀ X.obj hX.1 hX.2; obtain ⟨eY⟩ := hIsoS₀ Y.obj hY.1 hY.2
    have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
      (brickProp ℚ Λ) X.property Y.property).mpr ⟨eX ≪≫ eY.symm⟩
    rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls⟩
  exact Finite.of_subsingleton

/-- Negative witness: the 4-dimensional Kronecker path algebra `pathAlgebra ℚ (Kronecker (Fin 2))`
admits infinitely many pairwise non-isomorphic bricks and is therefore not $\tau$-tilting finite. -/
theorem not_isTauTiltingFinite_kronecker_rat :
    let Λ := TauCeti.pathAlgebra ℚ (TauCeti.Quiver.Kronecker (Fin 2))
    FiniteDimensional ℚ Λ ∧ ¬ IsTauTiltingFinite ℚ Λ := by
  let Q := TauCeti.Quiver.Kronecker (Fin 2); let Λ := TauCeti.pathAlgebra ℚ Q
  have hΛfin : FiniteDimensional ℚ Λ :=
    TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic ℚ Q TauCeti.Quiver.Kronecker.isAcyclic
  refine ⟨hΛfin, fun htau ↦ ?_⟩; rw [isTauTiltingFinite_iff_finite_bricks] at htau
  let E := TauCeti.quiverRepEquivalence.{0, 0, 0, 0} ℚ Q
  let R : ℚ → TauCeti.QuiverRep.{0, 0, 0, 0} ℚ Q :=
    fun c ↦ TauCeti.kroneckerLineRep ℚ (0 : Fin 2) c
  have hR_nz : ∀ c : ℚ, ¬ IsZero (R c) := fun c h0 ↦ by
    have hid : (𝟙 (R c) : R c ⟶ R c) = 0 := (IsZero.iff_id_eq_zero (R c)).mp h0
    have hsrc0 := congrArg (fun φ : R c ⟶ R c ↦ φ.app (TauCeti.Quiver.Kronecker.src : Paths Q)) hid
    have hsrc : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 :=
      (NatTrans.id_app (R c) _).symm.trans (hsrc0.trans (NatTrans.app_zero _))
    exact one_ne_zero (ConcreteCategory.congr_hom hsrc (1 : ℚ))
  have hR_iso : ∀ (c : ℚ) (e : R c ⟶ R c), e ≠ 0 → IsIso e := fun c e he ↦ by
    let s := TauCeti.kroneckerLineRepScalar e
    have hs : s ≠ 0 := fun hs0 ↦ he <| by
      apply TauCeti.kroneckerLineRep_hom_ext (Or.inr ⟨(1 : Fin 2), one_ne_zero⟩)
      rw [TauCeti.kroneckerLineRepScalar_zero]; exact hs0
    refine ⟨⟨TauCeti.kroneckerLineRepHom s⁻¹ rfl, ?_, ?_⟩⟩ <;>
      · apply TauCeti.kroneckerLineRep_hom_ext (Or.inr ⟨(1 : Fin 2), one_ne_zero⟩)
        rw [TauCeti.kroneckerLineRepScalar_comp, TauCeti.kroneckerLineRepScalar_kroneckerLineRepHom,
          TauCeti.kroneckerLineRepScalar_id]
        first | exact mul_inv_cancel₀ hs | exact inv_mul_cancel₀ hs
  have hM_fin : ∀ c : ℚ, FiniteDimensional ℚ (E.functor.obj (R c)) := fun c ↦
    TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim ℚ Q (R c)
      TauCeti.isFinDim_kroneckerLineRep
  have hM_brick : ∀ c : ℚ, IsBrick (E.functor.obj (R c)) := fun c ↦ by
    refine ⟨fun h0 ↦ hR_nz c ?_, fun f hf ↦ ?_⟩
    · rw [IsZero.iff_id_eq_zero] at h0 ⊢
      exact E.fullyFaithfulFunctor.map_injective (by rw [E.functor.map_id, h0, E.functor.map_zero])
    · obtain ⟨e, he⟩ := E.fullyFaithfulFunctor.map_surjective f
      have : IsIso e := hR_iso c e fun h0 ↦ hf (by rw [← he, h0, E.functor.map_zero])
      rw [← he]; infer_instance
  let emb : ℚ → Skeleton (brickProp ℚ Λ).FullSubcategory :=
    fun c ↦ toSkeleton ⟨E.functor.obj (R c), (brickProp_iff ℚ Λ _).mpr ⟨hM_fin c, hM_brick c⟩⟩
  have hemb_inj : Function.Injective emb := fun c d hcd ↦ by
    dsimp only [emb] at hcd
    have hiso := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
      (brickProp ℚ Λ) _ _).mp hcd
    exact TauCeti.eq_of_nonempty_kroneckerLineRep_iso ⟨E.fullyFaithfulFunctor.preimageIso hiso.some⟩
  have : Infinite (Skeleton (brickProp ℚ Λ).FullSubcategory) := Infinite.of_injective emb hemb_inj
  exact not_finite (Skeleton (brickProp ℚ Λ).FullSubcategory)

end Witnesses

end ModuleCat
