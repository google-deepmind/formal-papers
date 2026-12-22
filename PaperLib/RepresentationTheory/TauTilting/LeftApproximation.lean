module

public import PaperLib.RepresentationTheory.TauTilting.FaithfulQuotient
public import PaperLib.RepresentationTheory.TauTilting.LinearIndependence
public import PaperLib.RepresentationTheory.TauTilting.Correspondence

import Mathlib.RingTheory.Artinian.Ring
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite

/-!
# Existence of Basic $\tau$-Tilting Pairs for Functorially Finite Torsion Classes

Given a functorially finite torsion class `W` in `mod(Λ)` over an arbitrary field `k` and
finite-dimensional `k`-algebra `Λ`, this module constructs a basic $\tau$-tilting pair `(M, Q)`
such that `W = facClass k M` via minimal left `W`-approximations of the indecomposable projective
`Λ`-modules (`ModuleCat.exists_proj_minimal_leftApprox`) and the annihilator quotient bound
(`ModuleCat.numIndecSummands_le_of_faithful_quotient`).

## Main declarations

* `ModuleCat.exists_basicTauTiltingPair_of_isFunctoriallyFiniteTorsionClass`: every functorially
  finite torsion class `W` in `mod(Λ)` has the form `facClass k M` for a basic $\tau$-tilting pair
  `(M, Q)`.

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

section LeftApproxHelpers

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

omit [FiniteDimensional k Λ] in
private lemma finiteDimensional_of_retract_la {X M : ModuleCat.{u} Λ}
    [FiniteDimensional k M] (r : Retract X M) : FiniteDimensional k X :=
  have : Mono r.i := ⟨fun _ _ h ↦ by simpa [Category.assoc, r.retract] using congrArg (· ≫ r.r) h⟩
  (finDimProp k Λ).prop_of_mono r.i (by rwa [finDimProp_iff])

omit [FiniteDimensional k Λ] in
private lemma finiteDimensional_biproduct_la {ι : Type} [Finite ι] {U : ι → ModuleCat.{u} Λ}
    (hfin : ∀ i, FiniteDimensional k (U i)) :
    FiniteDimensional k (biproduct U : ModuleCat.{u} Λ) :=
  (finDimProp_iff k Λ _).mp (prop_biproduct_finite U fun i ↦ (finDimProp_iff k Λ _).mpr (hfin i))

private lemma projective_biproduct_la {ι : Type} [Finite ι] {P : ι → ModuleCat.{u} Λ}
    (hP : ∀ i, Projective (P i)) : Projective (biproduct P : ModuleCat.{u} Λ) := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun {E Z} u e _ ↦ ?_⟩
  have hcomp : ∀ i : ι, ∃ v : P i ⟶ E, v ≫ e = biproduct.ι P i ≫ u := fun i ↦
    have := hP i; ⟨Projective.factorThru _ e, Projective.factorThru_comp _ e⟩
  choose v hv using hcomp
  exact ⟨biproduct.desc v, biproduct.hom_ext' _ _ fun i ↦ by
    rw [← Category.assoc, biproduct.ι_desc, hv i]⟩

private lemma projective_of_additiveClosure_la {P₀ P : ModuleCat.{u} Λ}
    [Projective P₀] (hadd : TauCeti.additiveClosure P₀ P) : Projective P := by
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  have : Projective (biproduct (fun _ : Fin d ↦ P₀)) :=
    projective_biproduct_la fun _ ↦ inferInstance
  exact Retract.projective r

private lemma isTauRigid_of_additiveClosure_la {M₀ M : ModuleCat.{u} Λ}
    [FiniteDimensional k M₀] [FiniteDimensional k M]
    (hM₀ : let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
      IsTauRigid k M₀)
    (hadd : TauCeti.additiveClosure M₀ M) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    IsTauRigid k M := by
  dsimp only
  let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  have hsplit := (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M₀ M₀).mp hM₀
  have hfac := facClass_le_of_additiveClosure k hadd
  rw [isTauRigid_iff]
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mpr fun Y hY ↦ ?_
  exact isExtOneSplit_of_retract r.i r.r r.retract
    (isExtOneSplit_biproduct (fun _ : Fin d ↦ M₀) Y fun _ ↦ hsplit Y (hfac Y hY))

private lemma subsingleton_hom_of_additiveClosure_la {P₀ P M₀ M : ModuleCat.{u} Λ}
    (h : Subsingleton (P₀ ⟶ M₀))
    (hP : TauCeti.additiveClosure P₀ P) (hM : TauCeti.additiveClosure M₀ M) :
    Subsingleton (P ⟶ M) := by
  obtain ⟨dP, ⟨rP⟩⟩ := TauCeti.additiveClosure_iff.mp hP
  obtain ⟨dM, ⟨rM⟩⟩ := TauCeti.additiveClosure_iff.mp hM
  refine ⟨fun f g ↦ ?_⟩
  suffices hz : ∀ φ : P ⟶ M, φ = 0 by rw [hz f, hz g]
  intro φ
  have hz_mid : rP.r ≫ φ ≫ rM.i = 0 := by
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro j
    simpa [Category.assoc] using h.elim _ 0
  calc φ = (rP.i ≫ rP.r) ≫ φ ≫ (rM.i ≫ rM.r) := by
        rw [rP.retract, rM.retract, Category.id_comp, Category.comp_id]
    _ = rP.i ≫ (rP.r ≫ φ ≫ rM.i) ≫ rM.r := by simp only [Category.assoc]
    _ = 0 := by rw [hz_mid, zero_comp, comp_zero]

private lemma isTauRigidPair_of_additiveClosure_la {M₀ P₀ M P : ModuleCat.{u} Λ}
    [FiniteDimensional k M₀] [FiniteDimensional k M]
    (h0 : let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
      IsTauRigidModulePair k M₀ P₀)
    (hM : TauCeti.additiveClosure M₀ M) (hP : TauCeti.additiveClosure P₀ P) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    IsTauRigidModulePair k M P := by
  dsimp only
  have : Projective P₀ := h0.1
  exact ⟨projective_of_additiveClosure_la hP, isTauRigid_of_additiveClosure_la h0.2.1 hM,
    subsingleton_hom_of_additiveClosure_la h0.2.2 hP hM⟩

/-- **Surjectivity of the Adachi–Iyama–Reiten bijection**:
every functorially finite torsion class `W` in `mod(Λ)` has the form `facClass k M` for some basic
$\tau$-tilting pair `(M, Q)`. -/
theorem exists_basicTauTiltingPair_of_isFunctoriallyFiniteTorsionClass
    {W : ObjectProperty (ModuleCat.{u} Λ)} (hW : IsFunctoriallyFiniteTorsionClass k W) :
    ∃ M Q : ModuleCat.{u} Λ,
      ∃ (_ : FiniteDimensional k M) (_ : FiniteDimensional k Q),
      (let : Module k M := ModuleCat.moduleOfAlgebraModule M
       let : IsScalarTower k Λ M := ModuleCat.isScalarTower_of_algebra_moduleCat M
       let : Module k Q := ModuleCat.moduleOfAlgebraModule Q
       let : IsScalarTower k Λ Q := ModuleCat.isScalarTower_of_algebra_moduleCat Q
       let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
       let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
       let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance
       IsBasicTauTiltingPair k M Q) ∧
      W = facClass k M := by
  classical
  obtain ⟨hWclass, M₀, hM₀fin, hWfac⟩ := hW
  have : FiniteDimensional k M₀ := hM₀fin
  obtain ⟨m, P, T, f, hPfin, hPproj, hPind, ⟨eΛ⟩, hWT, happrox, hmin, hTsplit, hCokSplit,
      hWfacT⟩ := exists_proj_minimal_leftApprox (k := k) hWclass (hWfac.trans (facClass_def k M₀))
  obtain ⟨VV, hWVV⟩ := hWclass
  have : W.IsClosedUnderIsomorphisms := hWVV.2.2.1
  have hcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWVV.1).mp ⟨VV, hWVV⟩
  have : W.ContainsZero := hcl.1
  have : W.IsClosedUnderQuotients := hcl.2.1
  have : W.IsClosedUnderExtensions := hcl.2.2.1
  have : W.IsClosedUnderBinaryProducts := hcl.2.2.2
  let Tsum : ModuleCat.{u} Λ := biproduct T
  let Csum : ModuleCat.{u} Λ := biproduct (fun t ↦ cokernel (f t))
  let U : ModuleCat.{u} Λ := Tsum ⊞ Csum
  have hWTsum : W Tsum := prop_biproduct_fin T hWT
  have hWCsum : W Csum :=
    prop_biproduct_fin _ fun t ↦ W.prop_of_epi (cokernel.π (f t)) (hWT t)
  have hWU : W U := W.prop_biprod hWTsum hWCsum
  have hUfin : FiniteDimensional k U := (finDimProp_iff k Λ U).mp (hWVV.1 U hWU)
  have hUsplit : ∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit U Y := fun Y hWY ↦ by
    let eU : U ≅ biproduct (fun b : Bool ↦ if b then Tsum else Csum) :=
      { hom := biproduct.lift fun | true => biprod.fst | false => biprod.snd
        inv := biprod.lift (biproduct.π _ true) (biproduct.π _ false)
        hom_inv_id := by apply biprod.hom_ext <;> simp
        inv_hom_id := by apply biproduct.hom_ext; rintro (_ | _) <;> simp }
    exact isExtOneSplit_of_iso eU.symm (Iso.refl Y) (isExtOneSplit_biproduct _ Y fun
      | true => isExtOneSplit_biproduct T Y fun t ↦ hTsplit t Y hWY
      | false => isExtOneSplit_biproduct _ Y fun t ↦ hCokSplit t Y hWY)
  have hW_eq_U : W = facClass k U := by
    refine le_antisymm ?_ ((facClass_le_iff k ⟨VV, hWVV⟩ U).mpr hWU)
    intro Y hWY
    rw [hWfacT] at hWY
    obtain ⟨⟨r, p, hp⟩, hYfin⟩ := hWY
    have : Epi (biproduct.map (fun _ : Fin r ↦ (biprod.fst : U ⟶ Tsum))) :=
      ⟨fun g h hgh ↦ biproduct.hom_ext' _ _ fun j ↦ by
        have h1 := congrArg (fun φ ↦ biproduct.ι (fun _ : Fin r ↦ U) j ≫ φ) hgh
        simp only [biproduct.ι_map_assoc] at h1
        have : Epi (biprod.fst : U ⟶ Tsum) :=
          ⟨fun a b hab ↦ by
            have := congrArg (biprod.inl ≫ ·) hab
            simpa [Category.assoc] using this⟩
        exact (cancel_epi (biprod.fst : U ⟶ Tsum)).mp h1⟩
    exact ⟨⟨r, biproduct.map (fun _ : Fin r ↦ biprod.fst) ≫ p, epi_comp _ p⟩, hYfin⟩
  obtain ⟨M, hMfin, hMbasic, hMadd, hMfac, _⟩ := exists_basic_version (k := k) U
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  have hW_eq_M : W = facClass k M := hW_eq_U.trans hMfac.symm
  have hMsplitW : ∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit M Y := fun Y hWY ↦ by
    obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hMadd ▸ TauCeti.additiveClosure_self M)
    exact isExtOneSplit_of_retract r.i r.r r.retract
      (isExtOneSplit_biproduct (fun _ : Fin d ↦ U) Y fun _ ↦ hUsplit Y hWY)
  have hMtau : IsTauRigid k M := by
    rw [isTauRigid_iff]
    exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mpr fun Y hY ↦
      hMsplitW Y (hW_eq_M ▸ hY)
  let Q₀ : ModuleCat.{u} Λ := biproduct (fun t : {t : Fin m // IsZero (T t)} ↦ P t.val)
  have hQ₀fin : FiniteDimensional k Q₀ := finiteDimensional_biproduct_la (k :=
      k) fun t ↦ hPfin t.val
  have hQ₀proj : Projective Q₀ := projective_biproduct_la fun t ↦ hPproj t.val
  have hQ₀homU : Subsingleton (Q₀ ⟶ U) := ⟨fun a b ↦ biproduct.hom_ext' _ _ fun t ↦ by
    have ha := happrox t.val U hWU (biproduct.ι (fun t : {t : Fin m // IsZero
        (T t)} ↦ P t.val) t ≫ a)
    have hb := happrox t.val U hWU (biproduct.ι (fun t : {t : Fin m // IsZero
        (T t)} ↦ P t.val) t ≫ b)
    obtain ⟨ha', hha⟩ := ha
    obtain ⟨hb', hhb⟩ := hb
    exact hha.symm.trans ((congrArg (f t.val ≫ ·) (t.property.eq_of_src ha' hb')).trans hhb)⟩
  have hQ₀homM : Subsingleton (Q₀ ⟶ M) := by
    obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hMadd.symm ▸ TauCeti.additiveClosure_self M)
    refine ⟨fun a b ↦ ?_⟩
    suffices hz : ∀ φ : Q₀ ⟶ M, φ = 0 by rw [hz a, hz b]
    intro φ
    have hmid : φ ≫ r.i = 0 := by
      apply biproduct.hom_ext; intro j
      simp only [zero_comp]
      exact hQ₀homU.elim _ 0
    calc φ = (φ ≫ r.i) ≫ r.r := by simp [Category.assoc, r.retract]
      _ = 0 := by rw [hmid, zero_comp]
  obtain ⟨Q, hQfin, hQbasic, hQadd, _, hQnum⟩ := exists_basic_version (k := k) Q₀
  let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance
  have hMQ_rigid : IsTauRigidModulePair k M Q := by
    have hQ₀pair : IsTauRigidModulePair k M Q₀ := ⟨hQ₀proj, hMtau, hQ₀homM⟩
    exact isTauRigidPair_of_additiveClosure_la hQ₀pair (TauCeti.additiveClosure_self M)
      (hQadd ▸ TauCeti.additiveClosure_self Q)
  have hle_reg : numIndecSummands M + numIndecSummands Q ≤
      numIndecSummands (ModuleCat.of Λ Λ) :=
    numIndecSummands_add_le_regular_of_isTauRigidPair hMQ_rigid
  let I₀ := { t : Fin m // ¬ IsZero (T t) }
  let Pnz : ModuleCat.{u} Λ := biproduct (fun t : I₀ ↦ P t.val)
  have hPnz_fin : FiniteDimensional k Pnz :=
    finiteDimensional_biproduct_la (k := k) fun t ↦ hPfin t.val
  have hΛ_le : numIndecSummands (ModuleCat.of Λ Λ) ≤
      numIndecSummands Pnz + numIndecSummands Q := by
    let ePart : Fin m ≃ I₀ ⊕ { t : Fin m // IsZero (T t) } :=
      (Equiv.sumCompl (fun t : Fin m ↦ IsZero (T t))).symm.trans (Equiv.sumComm _ _)
    let Psum : I₀ ⊕ { t : Fin m // IsZero (T t) } → ModuleCat.{u} Λ := fun x ↦ match x with
      | Sum.inl t => P t.val
      | Sum.inr t => P t.val
    let hInl : biproduct Psum ⟶ Pnz := biproduct.lift fun s : I₀ ↦ biproduct.π Psum (Sum.inl s)
    let hInr : biproduct Psum ⟶ Q₀ :=
      biproduct.lift fun s : {s : Fin m // IsZero (T s)} ↦ biproduct.π Psum (Sum.inr s)
    let iInl : Pnz ⟶ biproduct Psum := biproduct.desc fun s : I₀ ↦ biproduct.ι Psum (Sum.inl s)
    let iInr : Q₀ ⟶ biproduct Psum :=
      biproduct.desc fun s : {s : Fin m // IsZero (T s)} ↦ biproduct.ι Psum (Sum.inr s)
    have h1Inl : ∀ t : I₀, biproduct.ι Psum (Sum.inl t) ≫ biprod.lift hInl hInr =
        biproduct.ι (fun s : I₀ ↦ P s.val) t ≫ biprod.inl := fun t ↦ by
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst]
        apply biproduct.hom_ext; intro s
        simp only [hInl, Category.assoc, biproduct.lift_π]
        rw [biprod.inl_fst_assoc]
        by_cases h : t = s
        · subst h; rw [biproduct.ι_π_self, biproduct.ι_π_self]
        · have hne : (Sum.inl t : I₀ ⊕ {s : Fin m // IsZero (T s)}) ≠ Sum.inl s :=
            fun h' ↦ h (Sum.inl.inj h')
          rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ h]
      · simp only [Category.assoc, biprod.lift_snd]
        apply biproduct.hom_ext; intro s
        simp only [hInr, Category.assoc, biproduct.lift_π]
        rw [biprod.inl_snd_assoc, zero_comp, comp_zero, biproduct.ι_π_ne _ Sum.inl_ne_inr]
    have h1Inr : ∀ t : {s : Fin m // IsZero (T s)},
        biproduct.ι Psum (Sum.inr t) ≫ biprod.lift hInl hInr =
        biproduct.ι (fun s : {s : Fin m // IsZero (T s)} ↦ P s.val) t ≫ biprod.inr := fun t ↦ by
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst]
        apply biproduct.hom_ext; intro s
        simp only [hInl, Category.assoc, biproduct.lift_π]
        rw [biprod.inr_fst_assoc, zero_comp, comp_zero, biproduct.ι_π_ne _ Sum.inr_ne_inl]
      · simp only [Category.assoc, biprod.lift_snd]
        apply biproduct.hom_ext; intro s
        simp only [hInr, Category.assoc, biproduct.lift_π]
        rw [biprod.inr_snd_assoc]
        by_cases h : t = s
        · subst h; rw [biproduct.ι_π_self, biproduct.ι_π_self]
        · have hne : (Sum.inr t : I₀ ⊕ {s : Fin m // IsZero (T s)}) ≠ Sum.inr s :=
            fun h' ↦ h (Sum.inr.inj h')
          rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ h]
    let eSumIso : biproduct Psum ≅ Pnz ⊞ Q₀ :=
      { hom := biprod.lift hInl hInr
        inv := biprod.desc iInl iInr
        hom_inv_id := by
          apply biproduct.hom_ext'; rintro (t | t)
          · rw [← Category.assoc, h1Inl t, Category.assoc, biprod.inl_desc,
              biproduct.ι_desc (f := fun s : I₀ ↦ P s.val), Category.comp_id]
          · rw [← Category.assoc, h1Inr t, Category.assoc, biprod.inr_desc,
              biproduct.ι_desc (f := fun s : {s : Fin m // IsZero (T s)} ↦ P s.val),
              Category.comp_id]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biproduct.hom_ext'; intro t
            have h2 : biproduct.ι (fun s : I₀ ↦ P s.val) t ≫ iInl =
                biproduct.ι Psum (Sum.inl t) :=
              biproduct.ι_desc (f := fun s : I₀ ↦ P s.val) _ t
            rw [biprod.inl_desc_assoc, ← Category.assoc, h2, h1Inl t, Category.comp_id]
          · apply biproduct.hom_ext'; intro t
            have h2 : biproduct.ι (fun s : {s : Fin m // IsZero (T s)} ↦ P s.val) t ≫ iInr =
                biproduct.ι Psum (Sum.inr t) :=
              biproduct.ι_desc (f := fun s : {s : Fin m // IsZero (T s)} ↦ P s.val) _ t
            rw [biprod.inr_desc_assoc, ← Category.assoc, h2, h1Inr t, Category.comp_id] }
    let eSum : biproduct P ≅ Pnz ⊞ Q₀ :=
      (biproduct.whiskerEquiv ePart fun i ↦ eqToIso (by
          dsimp [Psum, ePart, Equiv.sumCompl, Equiv.sumComm]
          split_ifs <;> rfl)).trans eSumIso
    rw [numIndecSummands_of_iso eΛ, numIndecSummands_of_iso eSum, hQnum]
    exact numIndecSummands_biprod_le (k := k) Pnz Q₀
  obtain ⟨PnzBas, hPnzBas_fin, hPnzBas_basic, hPnzBas_add, _, hPnzBas_num⟩ :=
    exists_basic_version (k := k) Pnz
  let : IsArtinian Λ PnzBas := isArtinian_of_tower k inferInstance
  obtain ⟨r, P₀, hP₀ind, hP₀neq, ⟨ePnzBas⟩⟩ :=
    (isBasicModule_iff_exists_biproduct (k := k) PnzBas).mp (hPnzBas_basic inferInstance)
  have hP₀fin : ∀ a, FiniteDimensional k (P₀ a) := fun a ↦ finiteDimensional_of_retract_la (k := k)
    { i := biproduct.ι P₀ a ≫ ePnzBas.inv, r := ePnzBas.hom ≫ biproduct.π P₀ a, retract := by simp }
  have hP₀add_nz : ∀ a, TauCeti.additiveClosure Pnz (P₀ a) := fun a ↦
    (TauCeti.additiveClosure Pnz).prop_of_retract
      { i := biproduct.ι P₀ a ≫ ePnzBas.inv,
        r := ePnzBas.hom ≫ biproduct.π P₀ a, retract := by simp }
      (hPnzBas_add ▸ TauCeti.additiveClosure_self PnzBas)
  have hP₀proj : ∀ a, Projective (P₀ a) := fun a ↦
    have : Projective Pnz := projective_biproduct_la fun t ↦ hPproj t.val
    projective_of_additiveClosure_la (hP₀add_nz a)
  have hP₀_homU : ∀ a, ¬ Subsingleton (P₀ a ⟶ U) := fun a hsub ↦ by
    obtain ⟨d, ⟨rRet⟩⟩ := TauCeti.additiveClosure_iff.mp (hP₀add_nz a)
    let _ := Fintype.ofFinite I₀
    let F : Fin d × I₀ → ModuleCat.{u} Λ := fun p ↦ P p.2.val
    let eProd : (⨁ fun _ : Fin d ↦ Pnz) ≅ biproduct F :=
      { hom := biproduct.lift fun p ↦
          biproduct.π (fun _ : Fin d ↦ Pnz) p.1 ≫ biproduct.π (fun t : I₀ ↦ P t.val) p.2
        inv := biproduct.desc fun p : Fin d × I₀ ↦
          biproduct.ι (fun t : I₀ ↦ P t.val) p.2 ≫ biproduct.ι (fun _ : Fin d ↦ Pnz) p.1
        hom_inv_id := by
          have hi_hom : ∀ (j : Fin d) (t : I₀),
              biproduct.ι (fun t : I₀ ↦ P t.val) t ≫ biproduct.ι (fun _ : Fin d ↦ Pnz) j ≫
                (biproduct.lift fun p : Fin d × I₀ ↦
                  biproduct.π (fun _ : Fin d ↦ Pnz) p.1 ≫ biproduct.π (fun t : I₀ ↦ P t.val) p.2) =
              biproduct.ι F (j, t) := fun j t ↦ by
            apply biproduct.hom_ext; rintro ⟨j', t'⟩
            simp only [Category.assoc, biproduct.lift_π]
            by_cases hj : j = j'
            · subst hj; by_cases ht : t = t'
              · subst ht; simp [F]
              · have hne : (j, t) ≠ (j, t') := fun h ↦ ht (congrArg Prod.snd h)
                simp [F, biproduct.ι_π_ne _ ht, biproduct.ι_π_ne _ hne]
            · have hne : (j, t) ≠ (j', t') := fun h ↦ hj (congrArg Prod.fst h)
              rw [← Category.assoc (biproduct.ι (fun _ : Fin d ↦ Pnz) j)
                  (biproduct.π (fun _ : Fin d ↦ Pnz) j'),
                biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ hne]
              simp
          apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext'; intro t
          rw [← Category.assoc (biproduct.ι (fun _ : Fin d ↦ Pnz) j),
            ← Category.assoc (biproduct.ι (fun t : I₀ ↦ P t.val) t),
            hi_hom, biproduct.ι_desc, Category.comp_id]
        inv_hom_id := by
          apply biproduct.hom_ext'; rintro ⟨j, t⟩
          apply biproduct.hom_ext; rintro ⟨j', t'⟩
          simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π]
          by_cases hj : j = j'
          · subst hj; by_cases ht : t = t'
            · subst ht; simp [F]
            · have hne : (j, t) ≠ (j, t') := fun h ↦ ht (congrArg Prod.snd h)
              simp [F, biproduct.ι_π_ne _ ht, biproduct.ι_π_ne _ hne]
          · have hne : (j, t) ≠ (j', t') := fun h ↦ hj (congrArg Prod.fst h)
            rw [Category.id_comp,
              ← Category.assoc (biproduct.ι (fun _ : Fin d ↦ Pnz) j)
                (biproduct.π (fun _ : Fin d ↦ Pnz) j'),
              biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ hne,
              zero_comp, comp_zero] }
    let rF : Retract (P₀ a) (biproduct F) :=
      { i := rRet.i ≫ eProd.hom, r := eProd.inv ≫ rRet.r,
        retract := by rw [Category.assoc, Iso.hom_inv_id_assoc, rRet.retract] }
    have := hP₀fin a
    let eFinF : biproduct F ≅ biproduct (fun m : Fin (Fintype.card (Fin d × I₀)) ↦
        F ((Fintype.equivFin (Fin d × I₀)).symm m)) :=
      (biproduct.whiskerEquiv (Fintype.equivFin (Fin d × I₀)).symm fun _ ↦ Iso.refl _).symm
    obtain ⟨idx, ⟨ePt⟩⟩ := exists_iso_summand_of_retract_biproduct (k := k)
      (fun m ↦ hPind _) (hP₀ind a) (rF.i ≫ eFinF.hom) (eFinF.inv ≫ rF.r)
      (by rw [Category.assoc, Iso.hom_inv_id_assoc, rF.retract])
    let p := (Fintype.equivFin (Fin d × I₀)).symm idx
    have hPt_sub : Subsingleton (P p.2.val ⟶ U) := ⟨fun g₁ g₂ ↦ by
      have h := hsub.elim (ePt.hom ≫ g₁) (ePt.hom ≫ g₂)
      simpa [Category.assoc] using congrArg (ePt.inv ≫ ·) h⟩
    have hf0 : f p.2.val = 0 := by
      have hWTp : W (T p.2.val) := hWT p.2.val
      rw [hWfacT] at hWTp
      obtain ⟨⟨dT, πT, _⟩, _⟩ := hWTp
      have : Projective (P p.2.val) := hPproj p.2.val
      let g := Projective.factorThru (f p.2.val) πT
      have hg0 : g = 0 := by
        apply biproduct.hom_ext; intro j
        apply biproduct.hom_ext; intro s
        have h1 := hPt_sub.elim
          (g ≫ biproduct.π (fun _ : Fin dT ↦ biproduct T) j ≫ biproduct.π T s ≫
            biproduct.ι T s ≫ biprod.inl) 0
        have h2 := congrArg (· ≫ biprod.fst ≫ biproduct.π T s) h1
        simpa [Category.assoc] using h2
      rw [← Projective.factorThru_comp (f p.2.val) πT]
      change g ≫ πT = 0
      rw [hg0, zero_comp]
    have hIsoZero : IsIso (0 : T p.2.val ⟶ T p.2.val) :=
      hmin p.2.val 0 (by rw [hf0, zero_comp])
    exact p.2.property ((IsZero.iff_id_eq_zero _).mpr
      ((cancel_epi (0 : T p.2.val ⟶ T p.2.val)).mp (by simp)))
  have hr_le_M : r ≤ numIndecSummands M :=
    numIndecSummands_le_of_faithful_quotient hWU hW_eq_U hW_eq_M (hMbasic inferInstance)
      hMadd f hPfin hPproj hPind hWT
      (fun t ↦ (TauCeti.additiveClosure U).prop_of_retract
        { i := biproduct.ι T t ≫ biprod.inl,
          r := biprod.fst ≫ biproduct.π T t, retract := by simp }
        (TauCeti.additiveClosure_self U))
      (fun t ↦ (TauCeti.additiveClosure U).prop_of_retract
        { i := biproduct.ι (fun s ↦ cokernel (f s)) t ≫ biprod.inr,
          r := biprod.snd ≫ biproduct.π (fun s ↦ cokernel (f s)) t, retract := by simp }
        (TauCeti.additiveClosure_self U))
      happrox hP₀fin hP₀proj hP₀ind hP₀neq hP₀add_nz hP₀_homU
  refine ⟨M, Q, hMfin, hQfin, ?_, hW_eq_M⟩
  dsimp only
  refine (isBasicTauTiltingPair_iff k M Q).mpr
    ⟨⟨hMQ_rigid, ?_⟩, hMbasic inferInstance, hQbasic inferInstance⟩
  rw [← hPnzBas_num, numIndecSummands_of_iso ePnzBas,
    numIndecSummands_biproduct_eq (k := k) P₀ hP₀fin hP₀ind hP₀neq] at hΛ_le
  omega

end LeftApproxHelpers

end ModuleCat
