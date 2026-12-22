/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.TauRigid

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Basic
import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
import TauCeti.Algebra.Module.AuslanderReiten.Translate
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite

/-!
# Minimal Left Approximations and Smalø's Duality Theorem

This module constructs minimal left approximations of indecomposable projective modules by
finitely generated finite-dimensional torsion classes `W = Fac(M)` over a finite-dimensional
`k`-algebra `Λ`, proves Ext-projectivity of both the approximations `T_t` and their cokernels
`cokernel f_t`, and establishes **Smalø's duality theorem**: if `W = Fac(M)` is a
finite-dimensional torsion class in `mod(Λ)`, then the `k`-dual of its torsion-free class
`W^⊥ ⊓ mod(Λ)` is again finitely generated as a torsion class `Fac(N)` in `mod(Λᵐᵒᵖ)`.

## Main declarations

* `PaperLib.ModuleCat.exists_proj_minimal_leftApprox`: for a finite-dimensional torsion class
  `W = Fac(M)` in `mod(Λ)`, decomposes `Λ` into indecomposable projectives `P_t` and produces
  left minimal left `W`-approximations `f_t : P_t ⟶ T_t` such that `W = Fac(⨁_t T_t)` and
  both `T_t` and `cokernel (f_t)` satisfy `IsExtOneSplit _ Y` for all `Y ∈ W`.
* `PaperLib.ModuleCat.exists_dual_torsionFree_eq_fac`: **Smalø's theorem (1984)**: for every
  finite-dimensional torsion class `W = Fac(M)` in `mod(Λ)`, there exists a finite-dimensional
  `Λᵐᵒᵖ`-module `N` such that `finDimDualProp k (W.rightOrthogonal ⊓ finDimProp k Λ)` equals
  `ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ`.

## References

* Maurice Auslander and Sverre O. Smalø, *Almost split sequences in subcategories*, J. Algebra
  (1981), DOI: 10.1016/0021-8693(81)90214-3.
* Sverre O. Smalø, *Torsion Theories and Tilting Modules*, Bull. London Math. Soc. (1984),
  DOI: 10.1112/blms/16.5.518.
* Maurice Auslander, Idun Reiten, and Sverre O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press (1995),
  ISBN: 978-0-521-41134-9, DOI: 10.1017/cbo9780511623608.
* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras*, London Mathematical Society Student Texts **65**, Cambridge University
  Press (2006), DOI: 10.1017/cbo9780511614309.
* Takahide Adachi, Osamu Iyama, and Idun Reiten, *$\tau$-tilting theory*, Compositio Math.
  (2014), DOI: 10.1112/s0010437x13007422.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped _root_.ModuleCat

universe u

namespace PaperLib.ModuleCat

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

section MinimalLeftApprox

omit [FiniteDimensional k Λ] in
/-- Pulling back a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` along a morphism
`g : A ⟶ S.X₃` yields a short exact sequence `0 ⟶ S.X₁ ⟶ pullback S.g g ⟶ A ⟶ 0`. -/
private lemma pullback_shortExact {S : ShortComplex (ModuleCat.{u} Λ)} (hS : S.ShortExact)
    {A : ModuleCat.{u} Λ} (g : A ⟶ S.X₃) :
    (ShortComplex.mk
      (pullback.lift S.f 0 (by simp [S.zero]) : S.X₁ ⟶ pullback S.g g)
      (pullback.snd S.g g) (by simp)).ShortExact := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  let iQ : S.X₁ ⟶ pullback S.g g := pullback.lift S.f 0 (by simp [S.zero])
  have hmono : Mono iQ := by
    have : Mono (iQ ≫ pullback.fst S.g g) := by
      dsimp only [iQ]; rw [pullback.lift_fst]; infer_instance
    exact mono_of_mono iQ (pullback.fst S.g g)
  have hepi : Epi (pullback.snd S.g g) := inferInstance
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  have hzg : S.g.hom ((pullback.fst S.g g).hom z) = 0 := by
    have hcond := ConcreteCategory.congr_hom (pullback.condition (f := S.g) (g := g)) z
    simpa [hz] using hcond
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact _ hzg
  refine ⟨a, ?_⟩
  have hf1 : (pullback.fst S.g g).hom (iQ.hom a) = (pullback.fst S.g g).hom z := by
    have h1 : iQ ≫ pullback.fst S.g g = S.f := pullback.lift_fst _ _ _
    simpa [ha] using ConcreteCategory.congr_hom h1 a
  have hf2 : (pullback.snd S.g g).hom (iQ.hom a) = (pullback.snd S.g g).hom z := by
    have h2 : iQ ≫ pullback.snd S.g g = 0 := pullback.lift_snd _ _ _
    have h2a : (pullback.snd S.g g).hom (iQ.hom a) = 0 := by
      simpa using ConcreteCategory.congr_hom h2 a
    exact h2a.trans hz.symm
  let Q : ModuleCat.{u} Λ := pullback S.g g
  have hhom : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Q (iQ.hom a)) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Q z) := by
    apply pullback.hom_ext
    · apply ModuleCat.hom_ext
      exact LinearMap.ext fun r ↦ by
        change (pullback.fst S.g g).hom (r • iQ.hom a) = (pullback.fst S.g g).hom (r • z)
        rw [map_smul, map_smul, hf1]
    · apply ModuleCat.hom_ext
      exact LinearMap.ext fun r ↦ by
        change (pullback.snd S.g g).hom (r • iQ.hom a) = (pullback.snd S.g g).hom (r • z)
        rw [map_smul, map_smul, hf2]
  simpa using ConcreteCategory.congr_hom hhom (1 : Λ)

omit [FiniteDimensional k Λ] in
/-- If `W` is closed under isomorphisms and binary products, then `W` is closed under `⊞`. -/
private lemma prop_biprod_of_binaryProducts {W : ObjectProperty (ModuleCat.{u} Λ)}
    [W.IsClosedUnderIsomorphisms] [W.IsClosedUnderBinaryProducts]
    {X Y : ModuleCat.{u} Λ} (hX : W X) (hY : W Y) : W (X ⊞ Y) :=
  W.prop_of_iso (biprod.isoProd X Y).symm (W.prop_prod X Y hX hY)

omit [FiniteDimensional k Λ] in
/-- `IsExtOneSplit` is preserved by finite biproducts in the first variable. -/
lemma isExtOneSplit_biproduct {ι : Type} [Finite ι] (A : ι → ModuleCat.{u} Λ)
    (Y : ModuleCat.{u} Λ) (h : ∀ i, IsExtOneSplit (A i) Y) :
    IsExtOneSplit (biproduct A) Y := by
  let _ := Fintype.ofFinite ι
  intro S hS hX1 hX3
  subst hX1
  have hlift : ∀ i : ι, ∃ s : A i ⟶ S.X₂, s ≫ S.g = biproduct.ι A i ≫ eqToHom hX3.symm := fun i ↦ by
    let g_i : A i ⟶ S.X₃ := biproduct.ι A i ≫ eqToHom hX3.symm
    obtain ⟨σ, hσ⟩ := h i _ (pullback_shortExact hS g_i) rfl rfl
    refine ⟨σ ≫ pullback.fst S.g g_i, ?_⟩
    have hσ' : σ ≫ pullback.snd S.g g_i = 𝟙 (A i) := hσ
    rw [Category.assoc, pullback.condition, reassoc_of% hσ']
  choose s hs using hlift
  refine ⟨eqToHom hX3 ≫ biproduct.desc s, ?_⟩
  rw [← cancel_epi (eqToHom hX3.symm), Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc, biproduct.ι_desc, hs i]

omit [FiniteDimensional k Λ] in
/-- `IsExtOneSplit` is preserved by direct summands in the first variable. -/
lemma isExtOneSplit_of_retract {A B Y : ModuleCat.{u} Λ} (i : A ⟶ B) (r : B ⟶ A)
    (hir : i ≫ r = 𝟙 A) (hB : IsExtOneSplit B Y) : IsExtOneSplit A Y := by
  intro S hS hX1 hX3
  subst hX1
  let gB : B ⟶ S.X₃ := r ≫ eqToHom hX3.symm
  obtain ⟨σ, hσ⟩ := hB _ (pullback_shortExact hS gB) rfl rfl
  refine ⟨eqToHom hX3 ≫ i ≫ σ ≫ pullback.fst S.g gB, ?_⟩
  have hσ' : σ ≫ pullback.snd S.g gB = 𝟙 B := hσ
  calc eqToHom hX3 ≫ (i ≫ σ ≫ pullback.fst S.g gB) ≫ S.g
      = eqToHom hX3 ≫ i ≫ (σ ≫ pullback.snd S.g gB) ≫ gB := by
          simp only [Category.assoc, pullback.condition]
    _ = eqToHom hX3 ≫ (i ≫ r) ≫ eqToHom hX3.symm := by
          rw [hσ', Category.id_comp]; rfl
    _ = 𝟙 S.X₃ := by rw [hir, Category.id_comp, eqToHom_trans, eqToHom_refl]

omit [FiniteDimensional k Λ] in
/-- Any class closed under zero, isomorphisms, and binary products is closed under finite
`Fin n`-indexed biproducts. -/
lemma prop_biproduct_fin {W : ObjectProperty (ModuleCat.{u} Λ)}
    [W.IsClosedUnderIsomorphisms] [W.ContainsZero] [W.IsClosedUnderBinaryProducts] :
    ∀ {n : ℕ} (A : Fin n → ModuleCat.{u} Λ), (∀ i, W (A i)) → W (biproduct A) := by
  intro n
  induction n with
  | zero =>
    intro A _
    have hzero : IsZero (biproduct A) := by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext
      intro i
      exact Fin.elim0 i
    exact W.prop_of_isZero hzero
  | succ n ih =>
    intro A hA
    let A' : Fin n → ModuleCat.{u} Λ := fun i ↦ A i.castSucc
    let pHead : biproduct A ⟶ biproduct A' :=
      biproduct.lift fun i ↦ biproduct.π A i.castSucc
    let iHead : biproduct A' ⟶ biproduct A :=
      biproduct.desc fun i ↦ biproduct.ι A i.castSucc
    have hiHead_last : biproduct.ι A (Fin.last n) ≫ pHead = 0 := by
      apply biproduct.hom_ext
      intro j
      simp [pHead, (Fin.castSucc_ne_last j).symm]
    have hiHead_cast : ∀ j : Fin n,
        biproduct.ι A j.castSucc ≫ pHead = biproduct.ι A' j := fun j ↦ by
      apply biproduct.hom_ext
      intro r
      simp [pHead, A', biproduct.ι_π, Fin.castSucc_inj]
    let e : biproduct A ≅ biproduct A' ⊞ A (Fin.last n) :=
      { hom := biprod.lift pHead (biproduct.π A (Fin.last n))
        inv := biprod.desc iHead (biproduct.ι A (Fin.last n))
        hom_inv_id := by
          apply biproduct.hom_ext'
          intro i
          rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add]
          refine Fin.lastCases ?_ ?_ i
          · rw [← Category.assoc, hiHead_last, zero_comp, zero_add, ← Category.assoc]
            simp
          · intro j
            rw [← Category.assoc, hiHead_cast j, ← Category.assoc,
              biproduct.ι_π_ne _ (Fin.castSucc_ne_last j), zero_comp, add_zero]
            simp [iHead]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biproduct.hom_ext'
            intro j
            apply biprod.hom_ext
            · simp [iHead, hiHead_cast j]
            · simp [iHead, Fin.castSucc_ne_last j]
          · apply biprod.hom_ext
            · simp [hiHead_last]
            · simp }
    exact W.prop_of_iso e.symm
      (prop_biprod_of_binaryProducts (ih A' fun i ↦ hA i.castSucc) (hA (Fin.last n)))

omit [FiniteDimensional k Λ] in
/-- Any class closed under zero, isomorphisms, and binary products is closed under `Finite`-indexed
biproducts. -/
lemma prop_biproduct_finite {W : ObjectProperty (ModuleCat.{u} Λ)}
    [W.IsClosedUnderIsomorphisms] [W.ContainsZero] [W.IsClosedUnderBinaryProducts]
    {ι : Type} [Finite ι] (A : ι → ModuleCat.{u} Λ) (hA : ∀ i, W (A i)) :
    W (biproduct A) := by
  let _ := Fintype.ofFinite ι
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : biproduct A ≅ biproduct (fun j : Fin (Fintype.card ι) ↦ A (eFin.symm j)) :=
    { hom := biproduct.lift fun j ↦ biproduct.π A (eFin.symm j)
      inv := biproduct.desc fun j ↦ biproduct.ι A (eFin.symm j)
      hom_inv_id := by
        apply biproduct.hom_ext'
        intro i
        have hi : ∀ (i₀ : ι) (_h0 : i₀ = i),
            biproduct.ι A i ≫ (biproduct.lift fun j ↦ biproduct.π A (eFin.symm j)) ≫
              (biproduct.desc fun j ↦ biproduct.ι A (eFin.symm j)) = biproduct.ι A i := by
          rintro i₀ rfl
          have hlift : biproduct.ι A i₀ ≫
              (biproduct.lift fun j ↦ biproduct.π A (eFin.symm j)) =
              eqToHom (by rw [eFin.symm_apply_apply]) ≫
                biproduct.ι (fun j ↦ A (eFin.symm j)) (eFin i₀) := by
            apply biproduct.hom_ext
            intro j
            by_cases h : eFin i₀ = j
            · subst h
              simp only [Category.assoc, biproduct.lift_π, biproduct.ι_π_self, Category.comp_id]
              have haux : ∀ i₁ (h1 : i₁ = i₀),
                  biproduct.ι A i₀ ≫ biproduct.π A i₁ = eqToHom (congrArg A h1.symm) := by
                rintro _ rfl; simp
              exact haux (eFin.symm (eFin i₀)) (eFin.symm_apply_apply i₀)
            · have hne : i₀ ≠ eFin.symm j := fun hij ↦ h (by rw [hij, eFin.apply_symm_apply])
              simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ h]
          rw [← Category.assoc, hlift, Category.assoc, biproduct.ι_desc]
          have haux2 : ∀ i₁ (h1 : i₁ = i₀),
              eqToHom (congrArg A h1.symm) ≫ biproduct.ι A i₁ = biproduct.ι A i₀ := by
            rintro _ rfl; simp
          exact haux2 (eFin.symm (eFin i₀)) (eFin.symm_apply_apply i₀)
        rw [Category.comp_id]
        exact hi i rfl
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro j
        apply biproduct.hom_ext
        intro j'
        by_cases h : j = j'
        · subst h; simp
        · have hne : eFin.symm j ≠ eFin.symm j' := fun h1 ↦ h (eFin.symm.injective h1)
          simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ h] }
  exact W.prop_of_iso e.symm (prop_biproduct_fin (fun j ↦ A (eFin.symm j)) fun j ↦ hA _)

omit [FiniteDimensional k Λ] in
/-- A finite-dimensional projective module `P` admits a left `W`-approximation for any
finitely generated finite-dimensional torsion class `W = Fac(M)`. -/
private lemma exists_leftApprox_of_fac {M P : ModuleCat.{u} Λ}
    [FiniteDimensional k M] [FiniteDimensional k P] [Projective P]
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    (hW : IsFinDimTorsionClass k Λ W)
    (hWfac : W = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :
    ∃ (T : ModuleCat.{u} Λ) (f : P ⟶ T),
      W T ∧ ∀ (Y : ModuleCat.{u} Λ), W Y → ∀ g : P ⟶ Y, ∃ h : T ⟶ Y, f ≫ h = g := by
  obtain ⟨V, hWV⟩ := hW
  have : W.IsClosedUnderIsomorphisms := hWV.2.2.1
  have hcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWV.1).mp ⟨V, hWV⟩
  have : W.ContainsZero := hcl.1
  have : W.IsClosedUnderBinaryProducts := hcl.2.2.2
  have hM : W M := by
    rw [hWfac]
    refine ⟨⟨1, biproduct.π (fun _ : Fin 1 ↦ M) 0, inferInstance⟩,
      (finDimProp_iff k Λ M).mpr inferInstance⟩
  have hHomFin : FiniteDimensional k (P →ₗ[Λ] M) := by
    let incl : (P →ₗ[Λ] M) →ₗ[k] (P →ₗ[k] M) :=
      { toFun := fun φ ↦ φ.restrictScalars k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective incl := fun f g h ↦
      LinearMap.ext fun x ↦ LinearMap.congr_fun h x
    exact Module.Finite.of_injective incl hinj
  let d : ℕ := Module.finrank k (P →ₗ[Λ] M)
  let b : Module.Basis (Fin d) k (P →ₗ[Λ] M) := Module.finBasis k (P →ₗ[Λ] M)
  let T : ModuleCat.{u} Λ := biproduct (fun _ : Fin d ↦ M)
  let f : P ⟶ T := biproduct.lift fun i ↦ ModuleCat.ofHom (b i)
  refine ⟨T, f, prop_biproduct_fin (fun _ : Fin d ↦ M) (fun _ ↦ hM), fun Y hY g ↦ ?_⟩
  rw [hWfac] at hY
  obtain ⟨r, p, hp⟩ := hY.1
  let g' : P ⟶ biproduct (fun _ : Fin r ↦ M) := Projective.factorThru g p
  have hg' : g' ≫ p = g := Projective.factorThru_comp g p
  have hcomp : ∀ j : Fin r, ∃ h_j : T ⟶ M, f ≫ h_j = g' ≫ biproduct.π _ j := fun j ↦ by
    let φ : P →ₗ[Λ] M := (g' ≫ biproduct.π _ j).hom
    let h_j : T ⟶ M :=
      ∑ i : Fin d, (b.repr φ i) • biproduct.π (fun _ : Fin d ↦ M) i
    refine ⟨h_j, ?_⟩
    have hsum : f ≫ h_j =
        ∑ i : Fin d, (b.repr φ i) • ModuleCat.ofHom (b i) := by
      dsimp only [h_j]
      rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Linear.comp_smul, biproduct.lift_π]
    rw [hsum]
    apply ModuleCat.hom_ext
    have hhom : (∑ i : Fin d, (b.repr φ i) • ModuleCat.ofHom (b i)).hom =
        ∑ i : Fin d, (b.repr φ i) • b i := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [ModuleCat.hom_add, ih]
        rfl
    rw [hhom, b.sum_repr φ]
  choose hj hhj using hcomp
  refine ⟨biproduct.lift hj ≫ p, ?_⟩
  rw [← Category.assoc]
  have h1 : f ≫ biproduct.lift hj = g' := by
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc, biproduct.lift_π, hhj j]
  rw [h1, hg']

omit [FiniteDimensional k Λ] in
/-- Given a left `W`-approximation `f : P ⟶ T` of minimal `k`-dimension, `f` is left minimal
and both `T` and `cokernel f` satisfy `IsExtOneSplit _ Y` for all `Y ∈ W`. -/
private lemma exists_minimal_leftApprox_of_fac {M P : ModuleCat.{u} Λ}
    [FiniteDimensional k M] [FiniteDimensional k P] [Projective P]
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    (hW : IsFinDimTorsionClass k Λ W)
    (hWfac : W = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :
    ∃ (T : ModuleCat.{u} Λ) (f : P ⟶ T),
      W T ∧
      (∀ Y : ModuleCat.{u} Λ, W Y → ∀ g : P ⟶ Y, ∃ h : T ⟶ Y, f ≫ h = g) ∧
      (∀ e : T ⟶ T, f ≫ e = f → IsIso e) ∧
      (∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit T Y) ∧
      (∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit (cokernel f) Y) := by
  classical
  obtain ⟨V, hWV⟩ := hW
  have : W.IsClosedUnderIsomorphisms := hWV.2.2.1
  have hcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWV.1).mp ⟨V, hWV⟩
  have : W.IsClosedUnderQuotients := hcl.2.1
  have : W.IsClosedUnderExtensions := hcl.2.2.1
  let Pred : ℕ → Prop := fun d ↦
    ∃ (T : ModuleCat.{u} Λ) (f : P ⟶ T),
      W T ∧ (∀ Y : ModuleCat.{u} Λ, W Y → ∀ g : P ⟶ Y, ∃ h : T ⟶ Y, f ≫ h = g) ∧
      Module.finrank k T = d
  have hex : ∃ d, Pred d := by
    obtain ⟨T, f, hWT, happrox⟩ := exists_leftApprox_of_fac (k := k) (P := P) ⟨V, hWV⟩ hWfac
    exact ⟨Module.finrank k T, T, f, hWT, happrox, rfl⟩
  obtain ⟨T, f, hWT, happrox, hTd⟩ := Nat.find_spec hex
  have hTfin : FiniteDimensional k T := (finDimProp_iff k Λ T).mp (hWV.1 T hWT)
  have hmin : ∀ e : T ⟶ T, f ≫ e = f → IsIso e := by
    intro e he
    let I : ModuleCat.{u} Λ := ModuleCat.of Λ (LinearMap.range e.hom)
    let q : T ⟶ I := ModuleCat.ofHom (X := T) (Y := I) e.hom.rangeRestrict
    let j : I ⟶ T := ModuleCat.ofHom (X := I) (Y := T) (LinearMap.range e.hom).subtype
    have hq_epi : Epi q :=
      (ModuleCat.epi_iff_surjective q).mpr (LinearMap.surjective_rangeRestrict e.hom)
    have hqj : q ≫ j = e := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ ↦ rfl
    have hWI : W I := W.prop_of_epi q hWT
    have hIfin : FiniteDimensional k I := (finDimProp_iff k Λ I).mp (hWV.1 I hWI)
    have hIapprox : ∀ Y : ModuleCat.{u} Λ, W Y → ∀ g : P ⟶ Y, ∃ h : I ⟶ Y, (f ≫ q) ≫ h = g := by
      intro Y hY g
      obtain ⟨h, hh⟩ := happrox Y hY g
      refine ⟨j ≫ h, ?_⟩
      rw [Category.assoc, reassoc_of% hqj, reassoc_of% he, hh]
    have hle : Module.finrank k T ≤ Module.finrank k I := by
      rw [hTd]
      exact Nat.find_min' hex ⟨I, f ≫ q, hWI, hIapprox, rfl⟩
    have hj_inj : Function.Injective (j.hom.restrictScalars k) :=
      (LinearMap.range e.hom).injective_subtype
    have hle2 : Module.finrank k I ≤ Module.finrank k T :=
      LinearMap.finrank_le_finrank_of_injective hj_inj
    have hj_bij : Function.Bijective (j.hom.restrictScalars k) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle2 hle)).mp hj_inj
        |> fun hsurj ↦ ⟨hj_inj, hsurj⟩
    have he_surj : Function.Surjective (e.hom.restrictScalars k) := by
      have : (e.hom.restrictScalars k : T → T) =
          (j.hom.restrictScalars k) ∘ (q.hom.restrictScalars k) := by
        funext x; exact (ConcreteCategory.congr_hom hqj x).symm
      rw [this]
      exact hj_bij.2.comp (LinearMap.surjective_rangeRestrict e.hom)
    have he_bij : Function.Bijective e.hom :=
      ⟨(LinearMap.injective_iff_surjective (f := e.hom.restrictScalars k)).mpr he_surj, he_surj⟩
    let isoE : T ≅ T := (LinearEquiv.ofBijective e.hom he_bij).toModuleIso
    have : e = isoE.hom := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
    rw [this]
    infer_instance
  have hTsplit : ∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit T Y := by
    intro Y hWY S hS hX1 hX3
    subst hX1
    have : Epi S.g := hS.epi_g
    have hX3W : W S.X₃ := hX3.symm ▸ hWT
    have hX2W : W S.X₂ := W.prop_X₂_of_shortExact hS hWY hX3W
    let f' : P ⟶ S.X₂ := Projective.factorThru (f ≫ eqToHom hX3.symm) S.g
    have hf' : f' ≫ S.g = f ≫ eqToHom hX3.symm := Projective.factorThru_comp _ _
    obtain ⟨s, hs⟩ := happrox S.X₂ hX2W f'
    let e : T ⟶ T := s ≫ S.g ≫ eqToHom hX3
    have hfe : f ≫ e = f := by
      calc f ≫ e = (f ≫ s) ≫ S.g ≫ eqToHom hX3 := by simp [e, Category.assoc]
        _ = (f' ≫ S.g) ≫ eqToHom hX3 := by rw [hs, Category.assoc]
        _ = f := by rw [hf', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have : IsIso e := hmin e hfe
    refine ⟨eqToHom hX3 ≫ inv e ≫ s, ?_⟩
    have h1 : inv e ≫ s ≫ S.g = eqToHom hX3.symm := by
      rw [← cancel_mono (eqToHom hX3)]
      calc (inv e ≫ s ≫ S.g) ≫ eqToHom hX3
          = inv e ≫ e := by simp [e, Category.assoc]
        _ = 𝟙 T := IsIso.inv_hom_id e
        _ = eqToHom hX3.symm ≫ eqToHom hX3 := by rw [eqToHom_trans, eqToHom_refl]
    calc (eqToHom hX3 ≫ inv e ≫ s) ≫ S.g
        = eqToHom hX3 ≫ (inv e ≫ s ≫ S.g) := by simp only [Category.assoc]
      _ = eqToHom hX3 ≫ eqToHom hX3.symm := by rw [h1]
      _ = 𝟙 S.X₃ := by rw [eqToHom_trans, eqToHom_refl]
  have hCokSplit : ∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit (cokernel f) Y := by
    intro Y hWY S hS hX1 hX3
    subst hX1
    have : Mono S.f := hS.mono_f
    let π : T ⟶ S.X₃ := cokernel.π f ≫ eqToHom hX3.symm
    obtain ⟨σ, hσ⟩ := hTsplit S.X₁ hWY _ (pullback_shortExact hS π) rfl rfl
    let u : T ⟶ S.X₂ := σ ≫ pullback.fst S.g π
    have hu : u ≫ S.g = π := by
      have hσ' : σ ≫ pullback.snd S.g π = 𝟙 T := hσ
      rw [Category.assoc, pullback.condition, reassoc_of% hσ']
    have hfu : (f ≫ u) ≫ S.g = 0 := by
      rw [Category.assoc, hu]
      simp [π]
    obtain ⟨h1, hh1⟩ := hS.exact.lift' (f ≫ u) hfu
    obtain ⟨v, hv⟩ := happrox S.X₁ hWY h1
    have hdesc : f ≫ (u - v ≫ S.f) = 0 := by
      rw [Preadditive.comp_sub, reassoc_of% hv, hh1, sub_self]
    let s : cokernel f ⟶ S.X₂ := cokernel.desc f (u - v ≫ S.f) hdesc
    refine ⟨eqToHom hX3 ≫ s, ?_⟩
    have : Epi π := epi_comp _ _
    rw [← cancel_epi π, Category.comp_id]
    calc π ≫ (eqToHom hX3 ≫ s) ≫ S.g
        = (cokernel.π f ≫ s) ≫ S.g := by
            simp only [π, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = (u - v ≫ S.f) ≫ S.g := by rw [cokernel.π_desc]
      _ = π := by
            rw [Preadditive.sub_comp, hu, Category.assoc, S.zero, comp_zero, sub_zero]
  exact ⟨T, f, hWT, happrox, hmin, hTsplit, hCokSplit⟩

/-- For any finitely generated finite-dimensional torsion class `W = Fac(M)` in `mod(Λ)`,
decomposes `Λ` into indecomposable projectives `P_t` and produces left minimal left
`W`-approximations `f_t : P_t ⟶ T_t` such that `W = Fac(⨁_t T_t)` and both `T_t` and
`cokernel (f_t)` satisfy `IsExtOneSplit _ Y` for all `Y ∈ W`. -/
theorem exists_proj_minimal_leftApprox {M : ModuleCat.{u} Λ} [FiniteDimensional k M]
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    (hW : IsFinDimTorsionClass k Λ W)
    (hWfac : W = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :
    ∃ (m : ℕ) (P T : Fin m → ModuleCat.{u} Λ) (f : ∀ t, P t ⟶ T t),
      (∀ t, FiniteDimensional k (P t)) ∧
      (∀ t, Projective (P t)) ∧
      (∀ t, Indecomposable (P t)) ∧
      Nonempty (ModuleCat.of Λ Λ ≅ biproduct P) ∧
      (∀ t, W (T t)) ∧
      (∀ t (Y : ModuleCat.{u} Λ), W Y → ∀ g : P t ⟶ Y, ∃ h : T t ⟶ Y, f t ≫ h = g) ∧
      (∀ t (e : T t ⟶ T t), f t ≫ e = f t → IsIso e) ∧
      (∀ t (Y : ModuleCat.{u} Λ), W Y → IsExtOneSplit (T t) Y) ∧
      (∀ t (Y : ModuleCat.{u} Λ), W Y → IsExtOneSplit (cokernel (f t)) Y) ∧
      W = ObjectProperty.isFinitelyGeneratedByObj (biproduct T) ⊓ finDimProp k Λ := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have haux : ∀ (L : ModuleCat.{u} Λ) (_eL : L ≅ ModuleCat.of Λ Λ),
      ∃ (m : ℕ) (P T : Fin m → ModuleCat.{u} Λ) (f : ∀ t, P t ⟶ T t),
        (∀ t, FiniteDimensional k (P t)) ∧
        (∀ t, Projective (P t)) ∧
        (∀ t, Indecomposable (P t)) ∧
        Nonempty (L ≅ biproduct P) ∧
        (∀ t, W (T t)) ∧
        (∀ t (Y : ModuleCat.{u} Λ), W Y → ∀ g : P t ⟶ Y, ∃ h : T t ⟶ Y, f t ≫ h = g) ∧
        (∀ t (e : T t ⟶ T t), f t ≫ e = f t → IsIso e) ∧
        (∀ t (Y : ModuleCat.{u} Λ), W Y → IsExtOneSplit (T t) Y) ∧
        (∀ t (Y : ModuleCat.{u} Λ), W Y → IsExtOneSplit (cokernel (f t)) Y) ∧
        W = ObjectProperty.isFinitelyGeneratedByObj (biproduct T) ⊓ finDimProp k Λ := fun L eL ↦ by
    let eLk : L ≃ₗ[k] Λ :=
      { toFun := fun x ↦ eL.hom.hom x
        invFun := fun x ↦ eL.inv.hom x
        left_inv := fun x ↦ ConcreteCategory.congr_hom eL.hom_inv_id x
        right_inv := fun x ↦ ConcreteCategory.congr_hom eL.inv_hom_id x
        map_add' := fun x y ↦ map_add eL.hom.hom x y
        map_smul' := fun c x ↦ by
          change eL.hom.hom ((algebraMap k Λ c) • x) = c • eL.hom.hom x
          rw [eL.hom.hom.map_smul]
          change (algebraMap k Λ c) * (eL.hom.hom x) = c • eL.hom.hom x
          rw [Algebra.smul_def] }
    have hLfin : FiniteDimensional k L := eLk.symm.finiteDimensional
    have : IsArtinian Λ L := isArtinian_of_tower k (M := L) inferInstance
    obtain ⟨m, P, hPind, ⟨eΛ⟩⟩ := exists_indecomposable_iso_biproduct L
    have hΛproj : Projective L :=
      Projective.of_iso eL.symm (ModuleCat.projective_of_categoryTheory_projective _)
    have hPfin : ∀ t, FiniteDimensional k (P t) := fun t ↦ by
      have : Epi (eΛ.hom ≫ biproduct.π P t) := epi_comp _ _
      exact (finDimProp_iff k Λ (P t)).mp
        ((finDimProp k Λ).prop_of_epi (eΛ.hom ≫ biproduct.π P t)
          ((finDimProp_iff k Λ L).mpr hLfin))
    have hPproj : ∀ t, Projective (P t) := fun t ↦
      ⟨fun {E X} u e _ ↦
        ⟨biproduct.ι P t ≫ eΛ.inv ≫ Projective.factorThru (eΛ.hom ≫ biproduct.π P t ≫ u) e, by
          simp⟩⟩
    have happrox_all : ∀ t, ∃ (T : ModuleCat.{u} Λ) (f : P t ⟶ T),
        W T ∧
        (∀ Y : ModuleCat.{u} Λ, W Y → ∀ g : P t ⟶ Y, ∃ h : T ⟶ Y, f ≫ h = g) ∧
        (∀ e : T ⟶ T, f ≫ e = f → IsIso e) ∧
        (∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit T Y) ∧
        (∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit (cokernel f) Y) := fun t ↦
      have := hPfin t
      have := hPproj t
      exists_minimal_leftApprox_of_fac (k := k) hW hWfac
    choose T f hWT happrox hmin hTsplit hCokSplit using happrox_all
    refine ⟨m, P, T, f, hPfin, hPproj, hPind, ⟨eΛ⟩, hWT, happrox, hmin, hTsplit, hCokSplit, ?_⟩
    obtain ⟨V, hWV⟩ := hW
    have : W.IsClosedUnderIsomorphisms := hWV.2.2.1
    have hcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWV.1).mp ⟨V, hWV⟩
    have : W.ContainsZero := hcl.1
    have : W.IsClosedUnderQuotients := hcl.2.1
    have : W.IsClosedUnderBinaryProducts := hcl.2.2.2
    have hWbipT : W (biproduct T) := prop_biproduct_fin T hWT
    ext Y
    constructor
    · intro hWY
      have hYfin : FiniteDimensional k Y := (finDimProp_iff k Λ Y).mp (hWV.1 Y hWY)
      refine ⟨?_, hWV.1 Y hWY⟩
      let d : ℕ := Module.finrank k Y
      let bY : Module.Basis (Fin d) k Y := Module.finBasis k Y
      let toSpan : Fin d → (L ⟶ Y) := fun i ↦
        eL.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Y (bY i))
      have hlift_i : ∀ i : Fin d, ∃ h : biproduct T ⟶ Y,
          (biproduct.map f) ≫ h = eΛ.inv ≫ toSpan i := fun i ↦ by
        have hcomp : ∀ t : Fin m, ∃ h_t : T t ⟶ Y,
            f t ≫ h_t = biproduct.ι P t ≫ eΛ.inv ≫ toSpan i := fun t ↦ happrox t Y hWY _
        choose ht hht using hcomp
        refine ⟨biproduct.desc ht, ?_⟩
        apply biproduct.hom_ext'
        intro t
        rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_desc, hht t]
      choose h hh using hlift_i
      refine ⟨d, biproduct.desc h, ?_⟩
      rw [ModuleCat.epi_iff_surjective]
      intro y
      have hy : y = ∑ i : Fin d, bY.repr y i • bY i := (bY.sum_repr y).symm
      let bipT : ModuleCat.{u} Λ := biproduct T
      let pre : Fin d → bipT := fun i ↦
        (biproduct.map f).hom (eΛ.hom.hom (eL.inv.hom (algebraMap k Λ (bY.repr y i))))
      refine ⟨∑ i : Fin d, (biproduct.ι (fun _ : Fin d ↦ bipT) i).hom (pre i), ?_⟩
      rw [map_sum, hy]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (biproduct.desc h).hom
          ((biproduct.ι (fun _ : Fin d ↦ bipT) i).hom (pre i)) = (h i).hom (pre i) :=
        ConcreteCategory.congr_hom (biproduct.ι_desc h i) (pre i)
      rw [h1]
      have h2 := ConcreteCategory.congr_hom (hh i)
        (eΛ.hom.hom (eL.inv.hom (algebraMap k Λ (bY.repr y i))))
      have h3 : eΛ.inv.hom (eΛ.hom.hom (eL.inv.hom (algebraMap k Λ (bY.repr y i)))) =
          eL.inv.hom (algebraMap k Λ (bY.repr y i)) :=
        ConcreteCategory.congr_hom eΛ.hom_inv_id _
      have h4 : eL.hom.hom (eL.inv.hom (algebraMap k Λ (bY.repr y i))) =
          algebraMap k Λ (bY.repr y i) :=
        ConcreteCategory.congr_hom eL.inv_hom_id _
      have h5 : (h i).hom (pre i) = (algebraMap k Λ (bY.repr y i)) • bY i := by
        simpa [pre, toSpan, h3, h4] using h2
      rw [h5, algebraMap_smul]
    · rintro ⟨⟨d, q, hq⟩, _⟩
      exact W.prop_of_epi q (prop_biproduct_fin (fun _ : Fin d ↦ biproduct T) (fun _ ↦ hWbipT))
  exact haux (ModuleCat.of Λ Λ) (Iso.refl _)

end MinimalLeftApprox

section SmaloDuality

omit [FiniteDimensional k Λ] in
/-- For a finite-dimensional indecomposable projective `Λ`-module `P`, any nonzero morphism
`f : P ⟶ T` has kernel contained in the kernel of any nonzero morphism `g : P ⟶ S` to a
simple `Λ`-module `S`. -/
private lemma ker_le_ker_of_indecomposable_projective {P T S : ModuleCat.{u} Λ}
    [FiniteDimensional k P] [Projective P] (hPind : Indecomposable P)
    (hSsimp : ∀ L : Submodule Λ S, L = ⊥ ∨ L = ⊤)
    {f : P ⟶ T} (hf : f ≠ 0) {g : P ⟶ S} (hg : g ≠ 0) :
    LinearMap.ker f.hom ≤ LinearMap.ker g.hom := by
  have hPnoeth : IsNoetherian Λ P := isNoetherian_of_tower k (M := P) inferInstance
  have hPart : IsArtinian Λ P := isArtinian_of_tower k (M := P) inferInstance
  have hPflen : IsFiniteLength Λ P :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hPnoeth, hPart⟩
  have hPloc : IsLocalRing (Module.End Λ P) :=
    isLocalRing_end_of_isIndecomposable hPflen
      ((indecomposable_iff_isIndecomposableModule P).mp hPind)
  have hPproj : Module.Projective Λ P := ModuleCat.projective_of_module_projective P
  have hg_surj : Function.Surjective g.hom := by
    rw [← LinearMap.range_eq_top]
    rcases hSsimp (LinearMap.range g.hom) with hbot | htop
    · exfalso
      apply hg
      apply ModuleCat.hom_ext
      exact LinearMap.range_eq_bot.mp hbot
    · exact htop
  by_contra hnot
  have hker_sup : LinearMap.ker f.hom ⊔ LinearMap.ker g.hom = ⊤ := by
    have hmap_ne : (LinearMap.ker f.hom).map g.hom ≠ ⊥ := by
      intro hbot
      apply hnot
      intro x hx
      have hgx : g.hom x ∈ (LinearMap.ker f.hom).map g.hom := ⟨x, hx, rfl⟩
      rw [hbot] at hgx
      exact hgx
    have hmap_top : (LinearMap.ker f.hom).map g.hom = ⊤ :=
      (hSsimp _).resolve_left hmap_ne
    rw [eq_top_iff]
    intro x _
    have hgx : g.hom x ∈ (LinearMap.ker f.hom).map g.hom := by rw [hmap_top]; trivial
    obtain ⟨y, hy, hgy⟩ := hgx
    have hsub : x - y ∈ LinearMap.ker g.hom := by
      rw [LinearMap.mem_ker, map_sub, hgy, sub_self]
    have hxy : x = y + (x - y) := by abel
    rw [hxy]
    exact Submodule.add_mem_sup hy hsub
  have hg_res_surj : Function.Surjective (g.hom.comp (LinearMap.ker f.hom).subtype) := by
    intro s
    obtain ⟨x, rfl⟩ := hg_surj s
    have hx : x ∈ LinearMap.ker f.hom ⊔ LinearMap.ker g.hom := by rw [hker_sup]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨a, ha⟩, ?_⟩
    simp [LinearMap.mem_ker.mp hb]
  obtain ⟨u, hu⟩ := Module.projective_lifting_property
    (g.hom.comp (LinearMap.ker f.hom).subtype) g.hom hg_res_surj
  let e : Module.End Λ P := (LinearMap.ker f.hom).subtype.comp u
  have he_not_unit : ¬ IsUnit e := by
    rintro ⟨uE, huE⟩
    apply hf
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hmul : e * (uE.inv : Module.End Λ P) = 1 := by rw [← huE]; exact uE.mul_inv
    have hx : x = e (uE.inv x) := (LinearMap.congr_fun hmul x).symm
    rw [hx]
    exact (u (uE.inv x)).property
  have h1e_not_unit : ¬ IsUnit (1 - e) := by
    rintro ⟨uE, huE⟩
    apply hg
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hmul : (1 - e) * (uE.inv : Module.End Λ P) = 1 := by rw [← huE]; exact uE.mul_inv
    have hx : x = (1 - e) (uE.inv x) := (LinearMap.congr_fun hmul x).symm
    rw [hx]
    change g.hom (uE.inv x - (u (uE.inv x)).val) = 0
    rw [map_sub]
    have hux : g.hom (u (uE.inv x)).val = g.hom (uE.inv x) := LinearMap.congr_fun hu (uE.inv x)
    rw [hux, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e 1) with h1 | h2
  · exact he_not_unit h1
  · exact h1e_not_unit h2

omit [FiniteDimensional k Λ] in
/-- Every nonzero finite-dimensional `Λ`-module contains a minimal nonzero submodule. -/
private lemma exists_simple_submodule (X : ModuleCat.{u} Λ) [FiniteDimensional k X]
    (hX : ¬ IsZero X) :
    ∃ S : Submodule Λ X, S ≠ ⊥ ∧ ∀ L : Submodule Λ S, L = ⊥ ∨ L = ⊤ := by
  classical
  have hne : ∃ d : ℕ, ∃ S : Submodule Λ X, S ≠ ⊥ ∧ Module.finrank k (S.restrictScalars k) = d := by
    refine ⟨Module.finrank k ((⊤ : Submodule Λ X).restrictScalars k), ⊤, ?_, rfl⟩
    intro htop
    apply hX
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have : x ∈ (⊥ : Submodule Λ X) := htop ▸ Submodule.mem_top
    exact this
  obtain ⟨S, hSne, hSd⟩ := Nat.find_spec hne
  refine ⟨S, hSne, fun L ↦ ?_⟩
  by_cases hL : L = ⊥
  · exact Or.inl hL
  · right
    let L' : Submodule Λ X := L.map S.subtype
    have hL'ne : L' ≠ ⊥ := by
      intro hbot
      apply hL
      rw [eq_bot_iff]
      intro x hx
      have : (x : X) ∈ L' := ⟨x, hx, rfl⟩
      rw [hbot] at this
      exact Subtype.ext this
    have hfin1 : Module.finrank k (S.restrictScalars k) ≤
        Module.finrank k (L'.restrictScalars k) := by
      rw [hSd]
      exact Nat.find_min' hne ⟨L', hL'ne, rfl⟩
    have hS_fin : FiniteDimensional k (S.restrictScalars k) := inferInstance
    have hL'le : L'.restrictScalars k ≤ S.restrictScalars k := by
      rintro _ ⟨x, _, rfl⟩; exact x.property
    have hEq : L'.restrictScalars k = S.restrictScalars k :=
      Submodule.eq_of_le_of_finrank_le hL'le hfin1
    rw [eq_top_iff]
    intro x _
    have hx : (x : X) ∈ L' := (SetLike.ext_iff.mp hEq (x : X)).mpr x.property
    obtain ⟨y, hyL, hyx⟩ := hx
    have hxy : y = x := Subtype.ext hyx
    exact hxy ▸ hyL

omit [FiniteDimensional k Λ] in
/-- Canonical isomorphism `T ⧸ range f ≅ cokernel f`. -/
private noncomputable def cokernelQuotIso {P T : ModuleCat.{u} Λ} (f : P ⟶ T) :
    ModuleCat.of Λ (T ⧸ LinearMap.range f.hom) ≅ cokernel f :=
  let hmk0 : f ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (LinearMap.range f.hom).mkQ (f.hom x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  let descMap : cokernel f ⟶ ModuleCat.of Λ (T ⧸ LinearMap.range f.hom) :=
    cokernel.desc f (ModuleCat.ofHom (LinearMap.range f.hom).mkQ) hmk0
  have hliftKer : LinearMap.range f.hom ≤ LinearMap.ker (cokernel.π f).hom := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact ConcreteCategory.congr_hom (cokernel.condition f) x
  let liftMap : ModuleCat.of Λ (T ⧸ LinearMap.range f.hom) ⟶ cokernel f :=
    ModuleCat.ofHom ((LinearMap.range f.hom).liftQ (cokernel.π f).hom hliftKer)
  { hom := liftMap
    inv := descMap
    hom_inv_id := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
      induction q using Submodule.Quotient.induction_on with | _ x =>
      exact ConcreteCategory.congr_hom (cokernel.π_desc f _ hmk0) x
    inv_hom_id := by
      apply coequalizer.hom_ext
      rw [Category.comp_id, ← Category.assoc, cokernel.π_desc f _ hmk0]
      apply ModuleCat.hom_ext; exact LinearMap.ext fun _ ↦ rfl }

/-- If `IsExtOneSplit (cokernel f) Y` and `h : range f →ₗ[Λ] Y` is any `Λ`-linear map,
then `h` extends along `(range f).subtype` to a morphism `T ⟶ Y`. -/
private lemma exists_extend_of_isExtOneSplit_cokernel {P T Y : ModuleCat.{u} Λ}
    (f : P ⟶ T) (hsplit : IsExtOneSplit (cokernel f) Y)
    (h : LinearMap.range f.hom →ₗ[Λ] Y) :
    ∃ h' : T ⟶ Y, h'.hom.comp (LinearMap.range f.hom).subtype = h := by
  have hsplit' : IsExtOneSplit (ModuleCat.of Λ (T ⧸ LinearMap.range f.hom)) Y :=
    isExtOneSplit_of_iso (cokernelQuotIso f).symm (Iso.refl Y) hsplit
  let K : Submodule Λ (Y × T) :=
    LinearMap.range ((LinearMap.inl Λ Y T).comp h -
      (LinearMap.inr Λ Y T).comp (LinearMap.range f.hom).subtype)
  let E : ModuleCat.{u} Λ := ModuleCat.of Λ ((Y × T) ⧸ K)
  let i : Y ⟶ E := ModuleCat.ofHom (K.mkQ.comp (LinearMap.inl Λ Y T))
  let p_raw : (Y × T) →ₗ[Λ] (T ⧸ LinearMap.range f.hom) :=
    (LinearMap.range f.hom).mkQ.comp (LinearMap.snd Λ Y T)
  have hp_ker : K ≤ LinearMap.ker p_raw := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    simp [p_raw, (Submodule.Quotient.mk_eq_zero _).mpr x.property]
  let p : E ⟶ ModuleCat.of Λ (T ⧸ LinearMap.range f.hom) := ModuleCat.ofHom (K.liftQ p_raw hp_ker)
  have hip : i ≫ p = 0 := by
    apply ModuleCat.hom_ext; ext y; change (LinearMap.range f.hom).mkQ (0 : T) = 0; exact map_zero _
  let S : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk i p hip
  have hmono : Mono i := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero K).mp hy
    have hx2 : -x.val = 0 := by simpa using congrArg Prod.snd hx
    have hx0 : x = 0 := Subtype.ext (neg_eq_zero.mp hx2)
    have hx1 : h x = y := by simpa using congrArg Prod.fst hx
    rw [hx0, map_zero] at hx1
    exact hx1.symm
  have hepi : Epi p := by
    rw [ModuleCat.epi_iff_surjective]
    intro q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    exact ⟨Submodule.Quotient.mk (0, x), rfl⟩
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    induction z using Submodule.Quotient.induction_on with | _ yx =>
    have hx : yx.2 ∈ LinearMap.range f.hom := (Submodule.Quotient.mk_eq_zero _).mp hz
    refine ⟨yx.1 + h ⟨yx.2, hx⟩, ?_⟩
    change Submodule.Quotient.mk (yx.1 + h ⟨yx.2, hx⟩, (0 : T)) = Submodule.Quotient.mk yx
    rw [Submodule.Quotient.eq]
    refine ⟨⟨yx.2, hx⟩, ?_⟩
    ext <;> simp
  have hS : S.ShortExact := ShortComplex.ShortExact.mk hexact
  obtain ⟨s, hs⟩ := hsplit' S hS rfl rfl
  let jT : T ⟶ E := ModuleCat.ofHom (K.mkQ.comp (LinearMap.inr Λ Y T))
  let diff : T ⟶ E := jT - ModuleCat.ofHom (LinearMap.range f.hom).mkQ ≫ s
  have hdiffp : diff ≫ p = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id]
    apply ModuleCat.hom_ext; ext x
    change (LinearMap.range f.hom).mkQ x - (LinearMap.range f.hom).mkQ x = 0
    exact sub_self _
  obtain ⟨hExt, hhExt⟩ := hS.exact.lift' diff hdiffp
  refine ⟨hExt, LinearMap.ext fun x ↦ ?_⟩
  have h1 : i.hom (hExt.hom x.val) = diff.hom x.val := ConcreteCategory.congr_hom hhExt x.val
  have hmk0' : (LinearMap.range f.hom).mkQ x.val = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr x.property
  have h2 : diff.hom x.val = Submodule.Quotient.mk ((0 : Y), x.val) := by
    change Submodule.Quotient.mk ((0 : Y), x.val) - s.hom ((LinearMap.range f.hom).mkQ x.val) = _
    rw [hmk0', map_zero, sub_zero]
  have h3 : Submodule.Quotient.mk ((0 : Y), x.val) = i.hom (h x) := by
    change Submodule.Quotient.mk ((0 : Y), x.val) = Submodule.Quotient.mk (h x, (0 : T))
    rw [Submodule.Quotient.eq]
    refine ⟨-x, ?_⟩
    ext <;> simp
  exact (ModuleCat.mono_iff_injective i).mp hmono (h1.trans (h2.trans h3))

/-- Given `N ≃ₗ[Λᵐᵒᵖ] AuslanderReitenTranspose q`, `finDimDualLeft k N` is isomorphic to
`ModuleCat.of Λ (AuslanderReitenTranslate k k q)` in `ModuleCat Λ`. -/
private noncomputable def finDimDualLeftTransposeIso
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁]
    (q : P₁ →ₗ[Λ] P₀) (N : ModuleCat.{u} Λᵐᵒᵖ)
    (eN : N ≃ₗ[Λᵐᵒᵖ] AuslanderReitenTranspose q) :
    finDimDualLeft k N ≅ ModuleCat.of Λ (AuslanderReitenTranslate k k q) := by
  let eTr : N ≃ₗ[k] AuslanderReitenTranspose q :=
    { toFun := eN
      invFun := eN.symm
      left_inv := eN.left_inv
      right_inv := eN.right_inv
      map_add' := eN.map_add'
      map_smul' := fun c x ↦ by
        change eN ((algebraMap k Λᵐᵒᵖ c) • x) = c • eN x
        rw [eN.map_smul, algebraMap_smul] }
  let eDual : finDimDualLeft k N ≃ₗ[k] AuslanderReitenTranslate k k q :=
    ((finDimDualLeftEquiv k N).trans (LinearEquiv.dualMap eTr.symm)).trans
      (MatlisDual.equivLinearMap k k (AuslanderReitenTranspose q)).symm
  let eΛ : finDimDualLeft k N ≃ₗ[Λ] AuslanderReitenTranslate k k q :=
    { toFun := eDual
      invFun := eDual.symm
      left_inv := eDual.left_inv
      right_inv := eDual.right_inv
      map_add' := eDual.map_add'
      map_smul' := fun a φ ↦ by
        ext t
        rw [MatlisDual.smul_apply]
        simp only [eDual, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        change finDimDualLeftEquiv k N (a • φ) (eN.symm t) =
          finDimDualLeftEquiv k N φ (eN.symm (MulOpposite.op a • t))
        rw [finDimDualLeftEquiv_smul, eN.symm.map_smul] }
  exact eΛ.toModuleIso

/-- Given `U ≃ₗ[Λ] P₀ ⧸ range q` with finitely generated projectives `P₀, P₁`, the `k`-dual
`finDimDual k U` is isomorphic to
`ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k k (q.lcomp Λᵐᵒᵖ Λ))` in `ModuleCat Λᵐᵒᵖ`. -/
private noncomputable def finDimDualCokernelIsoDoubleTranslate
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Finite Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁] [Module.Finite Λ P₁] [Module.Projective Λ P₁]
    (q : P₁ →ₗ[Λ] P₀) (U : ModuleCat.{u} Λ)
    (eU : U ≃ₗ[Λ] (P₀ ⧸ LinearMap.range q)) :
    finDimDual k U ≅
      ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k k (q.lcomp Λᵐᵒᵖ Λ)) := by
  let e2 := doubleTransposeCokernelEquiv Λ q
  let e2k : AuslanderReitenTranspose (q.lcomp Λᵐᵒᵖ Λ) ≃ₗ[k] U :=
    { toFun := fun z ↦ eU.symm (e2 z)
      invFun := fun u ↦ e2.symm (eU u)
      left_inv := fun z ↦ by simp
      right_inv := fun u ↦ by simp
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c z ↦ by
        have h1 := e2.map_smulₛₗ (algebraMap k Λᵐᵒᵖᵐᵒᵖ c) z
        have h2 : (RingHomClass.toRingHom (RingEquiv.opOp Λ).symm) (algebraMap k Λᵐᵒᵖᵐᵒᵖ c) =
            algebraMap k Λ c := rfl
        rw [h2] at h1
        change eU.symm (e2 (c • z)) = (algebraMap k Λ c) • eU.symm (e2 z)
        rw [← eU.symm.map_smul, ← h1]
        congr 2
        rw [algebraMap_smul] }
  let eDual : finDimDual k U ≃ₗ[k] AuslanderReitenTranslate k k (q.lcomp Λᵐᵒᵖ Λ) :=
    ((finDimDualEquiv k U).trans (LinearEquiv.dualMap e2k)).trans
      (MatlisDual.equivLinearMap k k (AuslanderReitenTranspose (q.lcomp Λᵐᵒᵖ Λ))).symm
  let eOp : finDimDual k U ≃ₗ[Λᵐᵒᵖ] AuslanderReitenTranslate k k (q.lcomp Λᵐᵒᵖ Λ) :=
    { toFun := eDual
      invFun := eDual.symm
      left_inv := eDual.left_inv
      right_inv := eDual.right_inv
      map_add' := eDual.map_add'
      map_smul' := fun a φ ↦ by
        ext z
        rw [MatlisDual.smul_apply]
        simp only [eDual, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        change finDimDualEquiv k U (a • φ) (eU.symm (e2 z)) =
          finDimDualEquiv k U φ (eU.symm (e2 (MulOpposite.op a • z)))
        rw [finDimDualEquiv_smul]
        congr 1
        have h1 := e2.map_smulₛₗ (MulOpposite.op a) z
        rw [← eU.symm.map_smul]
        change eU.symm ((RingHomClass.toRingHom (RingEquiv.opOp Λ).symm)
            (MulOpposite.op a) • e2 z) = eU.symm (e2 (MulOpposite.op a • z))
        rw [← h1] }
  exact eOp.toModuleIso

private lemma exists_dual_ne_zero {V : Type u} [AddCommGroup V] [Module k V] {v : V} (hv : v ≠ 0) :
    ∃ φ : Module.Dual k V, φ v ≠ 0 := by
  let b := Module.Basis.ofVectorSpace k V
  have hne : b.repr v ≠ 0 := fun h0 ↦ hv (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨b.coord i, hi⟩

omit [FiniteDimensional k Λ] in
private lemma mem_W_of_surj_and_subsingleton
    {m : ℕ} {P T : Fin m → ModuleCat.{u} Λ} (f : ∀ t, P t ⟶ T t)
    (hPfin : ∀ t, FiniteDimensional k (P t)) (hPproj : ∀ t, Projective (P t))
    (hPind : ∀ t, Indecomposable (P t)) (eΛ : ModuleCat.of Λ Λ ≅ biproduct P)
    {W V : ObjectProperty (ModuleCat.{u} Λ)} (hWV : IsFinDimTorsionPair k Λ W V)
    (hWT : ∀ t, W (T t))
    (hmin : ∀ t (e : T t ⟶ T t), f t ≫ e = f t → IsIso e)
    {U : ModuleCat.{u} Λ}
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁] [Module.Projective Λ P₁]
    {p : P₁ →ₗ[Λ] P₀} (eU_pres : ModuleCat.of Λ (P₀ ⧸ LinearMap.range p) ≅ U)
    (eU_cok : U ≅ biproduct T ⊞ biproduct (fun t ↦ cokernel (f t)))
    {X : ModuleCat.{u} Λ} [FiniteDimensional k X]
    (hsurj : Function.Surjective (p.lcomp k X))
    (hsubP : Subsingleton
      (biproduct (fun t : {t : Fin m // IsZero (T t)} ↦ P t.val) ⟶ X)) :
    W X := by
  classical
  let Psupp : ModuleCat.{u} Λ := biproduct (fun t : {t : Fin m // IsZero (T t)} ↦ P t.val)
  have hpair : IsFinDimTorsionPair k Λ W (W.rightOrthogonal ⊓ finDimProp k Λ) :=
    (isFinDimTorsionClass_iff_rightOrthogonal (k := k) (Λ := Λ) W).mp ⟨V, hWV⟩
  have : W.IsClosedUnderIsomorphisms := hWV.2.2.1
  obtain ⟨S, hSX2, hS, hWX1, hX3orth, hX3finProp⟩ := hpair.2.2.2.2.2 X inferInstance
  have : Epi S.g := hS.epi_g
  have hX3fin : FiniteDimensional k S.X₃ := (finDimProp_iff k Λ S.X₃).mp hX3finProp
  have hX3_surj : Function.Surjective (p.lcomp k S.X₃) := fun g ↦ by
    have : Projective (ModuleCat.of Λ P₁) := ModuleCat.projective_of_categoryTheory_projective _
    let g' : ModuleCat.of Λ P₁ ⟶ S.X₂ := Projective.factorThru (ModuleCat.ofHom g) S.g
    have hg' : g' ≫ S.g = ModuleCat.ofHom g := Projective.factorThru_comp _ _
    obtain ⟨u, hu⟩ := hsurj ((g' ≫ eqToHom hSX2).hom)
    refine ⟨(ModuleCat.ofHom u ≫ eqToHom hSX2.symm ≫ S.g).hom, LinearMap.ext fun x ↦ ?_⟩
    have h1 := LinearMap.congr_fun hu x
    simp only [LinearMap.lcomp_apply] at h1
    have h2 : S.g.hom (g'.hom x) = g x := ConcreteCategory.congr_hom hg' x
    change S.g.hom ((eqToHom hSX2.symm).hom (u (p x))) = g x
    change u (p x) = (eqToHom hSX2).hom (g'.hom x) at h1
    have h3 : (eqToHom hSX2.symm).hom ((eqToHom hSX2).hom (g'.hom x)) = g'.hom x :=
      ConcreteCategory.congr_hom (show eqToHom hSX2 ≫ eqToHom hSX2.symm = 𝟙 S.X₂ by simp) _
    rw [h1, h3, h2]
  have hX3_subP : Subsingleton (Psupp ⟶ S.X₃) := ⟨fun a b ↦ by
    have : Projective Psupp := ⟨fun {E Z} u e _ ↦ by
      have hcomp : ∀ t : {t : Fin m // IsZero (T t)},
          ∃ v : P t.val ⟶ E, v ≫ e = biproduct.ι _ t ≫ u :=
        fun t ↦ have := hPproj t.val; ⟨Projective.factorThru _ e, Projective.factorThru_comp _ e⟩
      choose v hv using hcomp
      exact ⟨biproduct.desc v, biproduct.hom_ext' _ _ fun t ↦ by
        rw [← Category.assoc, biproduct.ι_desc, hv t]⟩⟩
    let a' : Psupp ⟶ S.X₂ := Projective.factorThru a S.g
    let b' : Psupp ⟶ S.X₂ := Projective.factorThru b S.g
    have ha' : a' ≫ S.g = a := Projective.factorThru_comp a S.g
    have hb' : b' ≫ S.g = b := Projective.factorThru_comp b S.g
    have hab : a' ≫ eqToHom hSX2 = b' ≫ eqToHom hSX2 := hsubP.elim _ _
    have hab' : a' = b' := by simpa [Category.assoc] using hab =≫ eqToHom hSX2.symm
    rw [← ha', ← hb', hab']⟩
  have hU_X3 : IsExtOneSplit U S.X₃ :=
    isExtOneSplit_of_iso eU_pres (Iso.refl S.X₃)
      (isExtOneSplit_cokernel_of_surjective_lcomp (k := k) p S.X₃ hX3_surj
        ⟨1, biproduct.π (fun _ : Fin 1 ↦ S.X₃) 0, inferInstance⟩)
  have hX3zero : IsZero S.X₃ := by
    by_contra hnz
    obtain ⟨L, hLne, hLsimp⟩ := exists_simple_submodule (k := k) S.X₃ hnz
    have hL_nt : ∃ y : L, y ≠ 0 := by
      by_contra hall; push Not at hall; apply hLne; rw [eq_bot_iff]
      intro x hx; exact congrArg Subtype.val (hall ⟨x, hx⟩)
    obtain ⟨y₀, hy₀⟩ := hL_nt
    let ψ : biproduct P ⟶ ModuleCat.of Λ L :=
      eΛ.inv ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ L y₀)
    have hψne : ψ ≠ 0 := fun h0 ↦ hy₀ (by
      have h1 := ConcreteCategory.congr_hom h0 (eΛ.hom.hom (1 : Λ))
      have h2 : eΛ.inv.hom (eΛ.hom.hom (1 : Λ)) = (1 : Λ) :=
        ConcreteCategory.congr_hom eΛ.hom_inv_id (1 : Λ)
      simpa [ψ, h2] using h1)
    have hex_t : ∃ t : Fin m, biproduct.ι P t ≫ ψ ≠ 0 := by
      by_contra hall; push Not at hall; apply hψne
      apply biproduct.hom_ext'; intro t; simpa using hall t
    obtain ⟨t, ht⟩ := hex_t
    let g : P t ⟶ ModuleCat.of Λ L := biproduct.ι P t ≫ ψ
    have hT_nz : ¬ IsZero (T t) := fun hT0 ↦ by
      let ιP : P t ⟶ Psupp :=
        biproduct.ι (fun s : {s : Fin m // IsZero (T s)} ↦ P s.val) ⟨t, hT0⟩
      let πP : Psupp ⟶ P t :=
        biproduct.π (fun s : {s : Fin m // IsZero (T s)} ↦ P s.val) ⟨t, hT0⟩
      have h1 : g ≫ ModuleCat.ofHom L.subtype = 0 := by
        have := ιP ≫= hX3_subP.elim (πP ≫ g ≫ ModuleCat.ofHom L.subtype) 0
        simpa [ιP, πP, Category.assoc] using this
      have : Mono (ModuleCat.ofHom (X := ModuleCat.of Λ L) (Y := S.X₃) L.subtype) :=
        (ModuleCat.mono_iff_injective _).mpr L.injective_subtype
      have h1' : (biproduct.ι P t ≫ ψ) ≫ ModuleCat.ofHom L.subtype = 0 := by
        simpa [g, Category.assoc] using h1
      exact ht ((cancel_mono (ModuleCat.ofHom L.subtype)).mp (by rw [h1', zero_comp]))
    have hft_ne : f t ≠ 0 := fun hft0 ↦ hT_nz ((IsZero.iff_id_eq_zero _).mpr (by
      have := hmin t 0 (by simp [hft0])
      simpa using (IsIso.inv_hom_id (f := (0 : T t ⟶ T t))).symm))
    have hker : LinearMap.ker (f t).hom ≤ LinearMap.ker g.hom :=
      have := hPfin t; have := hPproj t
      ker_le_ker_of_indecomposable_projective (k := k) (hPind t) hLsimp hft_ne ht
    let h_raw : LinearMap.range (f t).hom →ₗ[Λ] S.X₃ :=
      { toFun := fun z ↦ L.subtype (g.hom (Classical.choose z.property))
        map_add' := fun z₁ z₂ ↦ by
          have hd : Classical.choose (z₁ + z₂).property -
              (Classical.choose z₁.property +
                  Classical.choose z₂.property) ∈ LinearMap.ker (f t).hom := by
            rw [LinearMap.mem_ker, map_sub, map_add, Classical.choose_spec (z₁ + z₂).property,
              Classical.choose_spec z₁.property, Classical.choose_spec z₂.property]
            exact sub_self _
          have hg := hker hd; rw [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at hg
          rw [hg, map_add]
        map_smul' := fun a z ↦ by
          have hd : Classical.choose (a • z).property - a • Classical.choose z.property ∈
              LinearMap.ker (f t).hom := by
            rw [LinearMap.mem_ker, map_sub, map_smul, Classical.choose_spec (a • z).property,
              Classical.choose_spec z.property]
            exact sub_self _
          have hg := hker hd; rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hg
          rw [hg, map_smul]; rfl }
    have hCok_X3 : IsExtOneSplit (cokernel (f t)) S.X₃ :=
      isExtOneSplit_of_retract
        (biproduct.ι (fun s ↦ cokernel (f s)) t ≫ biprod.inr ≫ eU_cok.inv)
        (eU_cok.hom ≫ biprod.snd ≫ biproduct.π (fun s ↦ cokernel (f s)) t)
        (by simp) hU_X3
    obtain ⟨hExt, hhExt⟩ := exists_extend_of_isExtOneSplit_cokernel (f t) hCok_X3 h_raw
    have hExt0 : hExt = 0 := hpair.2.2.2.2.1 hExt (hWT t) ⟨hX3orth, hX3finProp⟩
    apply ht; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have hx : L.subtype (g.hom x) = 0 := by
      let z : LinearMap.range (f t).hom := ⟨(f t).hom x, ⟨x, rfl⟩⟩
      have hd : Classical.choose z.property - x ∈ LinearMap.ker (f t).hom := by
        rw [LinearMap.mem_ker, map_sub, Classical.choose_spec z.property, sub_self]
      have hg := hker hd; rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hg
      have h1 := LinearMap.congr_fun hhExt z; rw [hExt0] at h1; simpa [h_raw, hg] using h1.symm
    exact L.injective_subtype (by simpa [g] using hx)
  have : IsIso S.f := hS.isIso_f_iff.mpr hX3zero
  exact W.prop_of_iso (asIso S.f ≪≫ eqToIso hSX2) hWX1

omit [FiniteDimensional k Λ] in
private lemma q_surj_iff_p_surj_and_subsingleton
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [AddCommGroup P₁] [Module Λ P₁]
    (p : P₁ →ₗ[Λ] P₀) (Psupp X : ModuleCat.{u} Λ) :
    Function.Surjective ((p.comp (LinearMap.fst Λ P₁ Psupp)).lcomp k X) ↔
      Function.Surjective (p.lcomp k X) ∧ Subsingleton (Psupp ⟶ X) := by
  let q : (P₁ × Psupp) →ₗ[Λ] P₀ := p.comp (LinearMap.fst Λ P₁ Psupp)
  constructor
  · intro hsurj
    refine ⟨fun g ↦ ?_, ⟨fun a b ↦ ?_⟩⟩
    · obtain ⟨h, hh⟩ := hsurj (g.comp (LinearMap.fst Λ P₁ Psupp))
      exact ⟨h, LinearMap.ext fun x ↦ by simpa [q] using LinearMap.congr_fun hh (x, 0)⟩
    · obtain ⟨h, hh⟩ := hsurj ((a - b).hom.comp (LinearMap.snd Λ P₁ Psupp))
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      have hy := LinearMap.congr_fun hh (0, y)
      simp only [LinearMap.lcomp_apply, LinearMap.comp_apply, LinearMap.fst_apply, map_zero,
        LinearMap.snd_apply] at hy
      exact sub_eq_zero.mp hy.symm
  · rintro ⟨hsurj, hsub⟩ g
    have h2 : g.comp (LinearMap.inr Λ P₁ Psupp) = 0 :=
      congrArg ModuleCat.Hom.hom (hsub.elim (ModuleCat.ofHom (g.comp (LinearMap.inr Λ P₁ Psupp))) 0)
    obtain ⟨h, hh⟩ := hsurj (g.comp (LinearMap.inl Λ P₁ Psupp))
    refine ⟨h, LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
    have hxy : (x, y) = (x, 0) + (0, y) := by ext <;> simp
    have hx := LinearMap.congr_fun hh x
    have hy := LinearMap.congr_fun h2 y
    simp only [LinearMap.lcomp_apply, LinearMap.comp_apply, LinearMap.inl_apply] at hx
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.zero_apply] at hy
    change h (p x) = g (x, y); rw [hx, hxy, map_add, hy, add_zero]

private lemma isFinDimTorsionClass_fac_of_finDimDualLeft_orth
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Finite Λ P₀]
    [Module.Projective Λ P₀] [AddCommGroup P₁] [Module Λ P₁] [Module.Finite Λ P₁]
    [Module.Projective Λ P₁]
    (q : P₁ →ₗ[Λ] P₀) {U : ModuleCat.{u} Λ}
    (eU_q : U ≃ₗ[Λ] (P₀ ⧸ LinearMap.range q))
    (N : ModuleCat.{u} Λᵐᵒᵖ) (eN_tr : N ≃ₗ[Λᵐᵒᵖ] AuslanderReitenTranspose q)
    (hUN0 : Subsingleton (U ⟶ finDimDualLeft k N)) :
    IsFinDimTorsionClass k Λᵐᵒᵖ
      (ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ) := by
  have hNU0 : Subsingleton (N ⟶ finDimDual k U) :=
    ⟨fun _ _ ↦ (homFinDimDualLeftEquiv k U N).symm.injective (hUN0.elim _ _)⟩
  let eTr2 : finDimDual k U ≅
      ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k k (q.lcomp Λᵐᵒᵖ Λ)) :=
    finDimDualCokernelIsoDoubleTranslate (k := k) q U eU_q
  have hNTr2 : Subsingleton
      (N ⟶ ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k k (q.lcomp Λᵐᵒᵖ Λ))) :=
    ⟨fun a b ↦ by simpa [Category.assoc] using hNU0.elim (a ≫ eTr2.inv) (b ≫ eTr2.inv) =≫ eTr2.hom⟩
  have hqdual_surj : Function.Surjective ((q.lcomp Λᵐᵒᵖ Λ).lcomp k N) := by
    have hdual : Subsingleton (Module.Dual k ((Module.Dual Λ P₀ →ₗ[Λᵐᵒᵖ] N) ⧸
        LinearMap.range ((q.lcomp Λᵐᵒᵖ Λ).lcomp k N))) := by
      let e1 := LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (E := k) (N := N)
        (q.lcomp Λᵐᵒᵖ Λ)
      exact e1.toEquiv.subsingleton_congr.mpr ⟨fun a b ↦
        congrArg ModuleCat.Hom.hom (hNTr2.elim (ModuleCat.ofHom a) (ModuleCat.ofHom b))⟩
    intro g; by_contra hg
    have hne : (Submodule.Quotient.mk g : (Module.Dual Λ P₀ →ₗ[Λᵐᵒᵖ] N) ⧸
        LinearMap.range ((q.lcomp Λᵐᵒᵖ Λ).lcomp k N)) ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (k := k) hne
    exact hφ (by rw [hdual.elim φ 0]; rfl)
  let eN_quot : ModuleCat.of Λᵐᵒᵖ
      (Module.Dual Λ P₁ ⧸ LinearMap.range (q.lcomp Λᵐᵒᵖ Λ)) ≅ N :=
    (eN_tr.trans (AuslanderReitenTranspose.quotientEquiv q (LinearMap.range (q.lcomp Λᵐᵒᵖ Λ))
      (LinearEquiv.refl Λᵐᵒᵖ _) (Submodule.map_id _))).symm.toModuleIso
  have : FiniteDimensional k N := by
    have : Module.Finite Λᵐᵒᵖ (AuslanderReitenTranspose q) := inferInstance
    have : FiniteDimensional k (AuslanderReitenTranspose q) := Module.Finite.trans Λᵐᵒᵖ _
    let eNk : N ≃ₗ[k] AuslanderReitenTranspose q :=
      { toFun := eN_tr, invFun := eN_tr.symm, left_inv := eN_tr.left_inv,
        right_inv := eN_tr.right_inv, map_add' := eN_tr.map_add',
        map_smul' := fun c x ↦ by
          change eN_tr ((algebraMap k Λᵐᵒᵖ c) • x) = c • eN_tr x
          rw [eN_tr.map_smul, algebraMap_smul] }
    exact eNk.symm.finiteDimensional
  exact isFinDimTorsionClass_fac_of_isExtOneSplit (k := k) N fun Y ⟨hYfac, _⟩ ↦
    isExtOneSplit_of_iso eN_quot (Iso.refl Y)
      (isExtOneSplit_cokernel_of_surjective_lcomp (k := k) (q.lcomp Λᵐᵒᵖ Λ) N hqdual_surj hYfac)

omit [FiniteDimensional k Λ] in
private lemma smalo_duality_dual_eq_fac
    {W V : ObjectProperty (ModuleCat.{u} Λ)} (hWV : IsFinDimTorsionPair k Λ W V)
    (N : ModuleCat.{u} Λᵐᵒᵖ) (hNfin : FiniteDimensional k N)
    (hFacN_tc : IsFinDimTorsionClass k Λᵐᵒᵖ
      (ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ))
    (hW_eq_orth : ∀ X : ModuleCat.{u} Λ, FiniteDimensional k X →
      (W X ↔ Subsingleton (X ⟶ finDimDualLeft k N))) :
    finDimDualProp k (W.rightOrthogonal ⊓ finDimProp k Λ) =
      ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ := by
  let T' : ObjectProperty (ModuleCat.{u} Λᵐᵒᵖ) :=
    ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ
  have hPairN := (isFinDimTorsionClass_iff_rightOrthogonal (k := k) (Λ := Λᵐᵒᵖ) T').mp hFacN_tc
  have hPairW := (isFinDimTorsionClass_iff_rightOrthogonal (k := k) (Λ := Λ) W).mp ⟨V, hWV⟩
  have hPairDual := isFinDimTorsionPair_finDimDualProp k hPairW
  have : W.IsClosedUnderIsomorphisms := hWV.2.2.1
  have : (finDimDualProp k W).IsClosedUnderIsomorphisms := hPairDual.2.2.2.1
  have hF_eq : T'.rightOrthogonal ⊓ finDimProp k Λᵐᵒᵖ = finDimDualProp k W := by
    ext Z; constructor
    · rintro ⟨hZorth, hZfinProp⟩
      have hZfin : FiniteDimensional k Z := (finDimProp_iff k Λᵐᵒᵖ Z).mp hZfinProp
      have hNZ0 : Subsingleton (N ⟶ Z) := ⟨fun a b ↦ by
        have hNT' : T' N := ⟨⟨1, biproduct.π (fun _ : Fin 1 ↦ N) 0, inferInstance⟩,
          (finDimProp_iff k Λᵐᵒᵖ N).mpr hNfin⟩
        rw [hZorth a hNT', hZorth b hNT']⟩
      let X : ModuleCat.{u} Λ := finDimDualLeft k Z
      let eZ : Z ≅ finDimDual k X := finDimDualLeftEvalIso k Z
      have hWX : W X := (hW_eq_orth X inferInstance).mpr ⟨fun a b ↦
        (homFinDimDualLeftEquiv k X N).injective (by
          have := hNZ0.elim ((homFinDimDualLeftEquiv k X N a) ≫ eZ.inv)
            ((homFinDimDualLeftEquiv k X N b) ≫ eZ.inv) =≫ eZ.hom
          simpa [Category.assoc] using this)⟩
      exact (finDimDualProp k W).prop_of_iso eZ.symm
        ((finDimDualProp_finDimDual_iff k hWV.1 X).mpr hWX)
    · intro hDualZ
      have hZfinProp : finDimProp k Λᵐᵒᵖ Z := hPairDual.2.1 Z hDualZ
      have hZfin : FiniteDimensional k Z := (finDimProp_iff k Λᵐᵒᵖ Z).mp hZfinProp
      let X : ModuleCat.{u} Λ := finDimDualLeft k Z
      let eZ : Z ≅ finDimDual k X := finDimDualLeftEvalIso k Z
      have hXN0 := (hW_eq_orth X inferInstance).mp
        ((finDimDualProp_finDimDual_iff k hWV.1 X).mp ((finDimDualProp k W).prop_of_iso eZ hDualZ))
      have hNZ0 : Subsingleton (N ⟶ Z) := ⟨fun a b ↦ by
        have := ((homFinDimDualLeftEquiv k X N).symm.injective (hXN0.elim _ _) :
          a ≫ eZ.hom = b ≫ eZ.hom)
        simpa [Category.assoc] using this =≫ eZ.inv⟩
      refine ⟨fun {Y} φ hYT' ↦ ?_, hZfinProp⟩
      obtain ⟨r, pY, _⟩ := hYT'.1
      rw [← cancel_epi pY, comp_zero]
      exact biproduct.hom_ext' _ _ fun _ ↦ by rw [comp_zero]; exact hNZ0.elim _ 0
  rw [← hPairDual.leftOrthogonal_inf_finDim, ← hF_eq, hPairN.leftOrthogonal_inf_finDim]

private lemma smalo_duality_main
    {m : ℕ} {P T : Fin m → ModuleCat.{u} Λ} (f : ∀ t, P t ⟶ T t)
    (hPfin : ∀ t, FiniteDimensional k (P t)) (hPproj : ∀ t, Projective (P t))
    (hPind : ∀ t, Indecomposable (P t)) (eΛ : ModuleCat.of Λ Λ ≅ biproduct P)
    {W V : ObjectProperty (ModuleCat.{u} Λ)} (hWV : IsFinDimTorsionPair k Λ W V)
    (hWT : ∀ t, W (T t))
    (hmin : ∀ t (e : T t ⟶ T t), f t ≫ e = f t → IsIso e)
    {U : ModuleCat.{u} Λ} [FiniteDimensional k U] (hWU : W U)
    (hUsplit : ∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit U Y)
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Finite Λ P₀]
    [Module.Projective Λ P₀] [AddCommGroup P₁] [Module Λ P₁] [Module.Finite Λ P₁]
    [Module.Projective Λ P₁] {p : P₁ →ₗ[Λ] P₀} (hp_min : IsSuperfluous (LinearMap.ker p))
    (eU_pres : ModuleCat.of Λ (P₀ ⧸ LinearMap.range p) ≅ U)
    (eU_cok : U ≅ biproduct T ⊞ biproduct (fun t ↦ cokernel (f t)))
    (Psupp : ModuleCat.{u} Λ)
    (ePsupp : Psupp ≅ biproduct (fun t : {t : Fin m // IsZero (T t)} ↦ P t.val))
    [Module.Finite Λ Psupp] [Module.Projective Λ Psupp]
    (hPsupp_orth : ∀ Y : ModuleCat.{u} Λ, W Y → Subsingleton (Psupp ⟶ Y))
    (N : ModuleCat.{u} Λᵐᵒᵖ)
    (eN_tr : N ≃ₗ[Λᵐᵒᵖ] AuslanderReitenTranspose (p.comp (LinearMap.fst Λ P₁ Psupp))) :
    FiniteDimensional k N ∧
      finDimDualProp k (W.rightOrthogonal ⊓ finDimProp k Λ) =
        ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : IsNoetherianRing Λ := IsNoetherianRing.of_finite k Λ
  have : W.IsClosedUnderIsomorphisms := hWV.2.2.1
  obtain ⟨_, _, _, _⟩ :=
    (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWV.1).mp ⟨V, hWV⟩
  let q : (P₁ × Psupp) →ₗ[Λ] P₀ := p.comp (LinearMap.fst Λ P₁ Psupp)
  have hq_range : LinearMap.range q = LinearMap.range p := by
    ext x; constructor
    · rintro ⟨⟨a, _⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨(a, 0), rfl⟩
  let eU_q : U ≃ₗ[Λ] (P₀ ⧸ LinearMap.range q) :=
    eU_pres.symm.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ hq_range.symm)
  have hNfin : FiniteDimensional k N := by
    have : Module.Finite Λᵐᵒᵖ (AuslanderReitenTranspose q) := inferInstance
    have : FiniteDimensional k (AuslanderReitenTranspose q) := Module.Finite.trans Λᵐᵒᵖ _
    let eNk : N ≃ₗ[k] AuslanderReitenTranspose q :=
      { toFun := eN_tr, invFun := eN_tr.symm, left_inv := eN_tr.left_inv,
        right_inv := eN_tr.right_inv, map_add' := eN_tr.map_add',
        map_smul' := fun c x ↦ by
          change eN_tr ((algebraMap k Λᵐᵒᵖ c) • x) = c • eN_tr x
          rw [eN_tr.map_smul, algebraMap_smul] }
    exact eNk.symm.finiteDimensional
  let eN : finDimDualLeft k N ≅ ModuleCat.of Λ (AuslanderReitenTranslate k k q) :=
    finDimDualLeftTransposeIso (k := k) q N eN_tr
  have hHomN_iff : ∀ X : ModuleCat.{u} Λ, FiniteDimensional k X →
      (Subsingleton (X ⟶ finDimDualLeft k N) ↔
        Function.Surjective (p.lcomp k X) ∧ Subsingleton (Psupp ⟶ X)) := fun X _hXfin ↦ by
    rw [← q_surj_iff_p_surj_and_subsingleton (k := k) p Psupp X]
    have h1 : Subsingleton (X ⟶ finDimDualLeft k N) ↔
        Subsingleton (X →ₗ[Λ] AuslanderReitenTranslate k k q) :=
      ⟨fun _ ↦ ⟨fun a b ↦ congrArg ModuleCat.Hom.hom (by
          simpa [Category.assoc] using Subsingleton.elim (ModuleCat.ofHom a ≫ eN.inv)
            (ModuleCat.ofHom b ≫ eN.inv) =≫ eN.hom)⟩,
       fun _ ↦ ⟨fun a b ↦ by
          have h3 : a ≫ eN.hom = b ≫ eN.hom :=
            ModuleCat.hom_ext (Subsingleton.elim (a ≫ eN.hom).hom (b ≫ eN.hom).hom)
          simpa [Category.assoc] using h3 =≫ eN.inv⟩⟩
    have h1' : Subsingleton (X →ₗ[Λ] AuslanderReitenTranslate k k q) ↔
        Subsingleton (Module.Dual k (((P₁ × Psupp) →ₗ[Λ] X) ⧸ LinearMap.range (q.lcomp k X))) :=
      (LinearMap.auslanderReitenHomCokernelDualEquiv
        (k := k) (E := k) (N := X) q).toEquiv.subsingleton_congr.symm
    rw [h1, h1']
    exact ⟨fun hsub g ↦ by
        by_contra hg
        have hne : (Submodule.Quotient.mk g :
            ((P₁ × Psupp) →ₗ[Λ] X) ⧸ LinearMap.range (q.lcomp k X)) ≠ 0 := by
          rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
        obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (k := k) hne
        exact hφ (by rw [hsub.elim φ 0]; rfl),
      fun hsurj ↦ ⟨fun _ _ ↦ LinearMap.ext fun z ↦ by
        induction z using Submodule.Quotient.induction_on with | _ g =>
        have hg0 : (Submodule.Quotient.mk g :
            ((P₁ × Psupp) →ₗ[Λ] X) ⧸ LinearMap.range (q.lcomp k X)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (hsurj g)
        rw [hg0, map_zero, map_zero]⟩⟩
  have hW_eq_orth : ∀ X : ModuleCat.{u} Λ, FiniteDimensional k X →
      (W X ↔ Subsingleton (X ⟶ finDimDualLeft k N)) := fun X hXfin ↦ by
    rw [hHomN_iff X hXfin]
    refine ⟨fun hWX ↦ ⟨?_, hPsupp_orth X hWX⟩, fun ⟨hsurj, hsubP⟩ ↦ ?_⟩
    · have hXfacW : ∀ Y : ModuleCat.{u} Λ,
          (ObjectProperty.isFinitelyGeneratedByObj X ⊓ finDimProp k Λ) Y →
          IsExtOneSplit (ModuleCat.of Λ (P₀ ⧸ LinearMap.range p)) Y := fun Y ⟨⟨r, pY, _⟩, _⟩ ↦
        isExtOneSplit_of_iso eU_pres.symm (Iso.refl Y)
          (hUsplit Y (W.prop_of_epi pY (prop_biproduct_fin (fun _ : Fin r ↦ X) fun _ ↦ hWX)))
      have hsubT := (subsingleton_hom_translate_iff_isExtOneSplit_fac (k := k)
        hp_min X).mpr hXfacW
      have hdual : Subsingleton
          (Module.Dual k ((P₁ →ₗ[Λ] X) ⧸ LinearMap.range (p.lcomp k X))) :=
        (LinearMap.auslanderReitenHomCokernelDualEquiv
          (k := k) (N := X) p).toEquiv.subsingleton_congr.mpr
          ⟨fun a b ↦ congrArg ModuleCat.Hom.hom
            (hsubT.elim (ModuleCat.ofHom a) (ModuleCat.ofHom b))⟩
      intro g; by_contra hg
      have hne : (Submodule.Quotient.mk g :
          (P₁ →ₗ[Λ] X) ⧸ LinearMap.range (p.lcomp k X)) ≠ 0 := by
        rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
      obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (k := k) hne
      exact hφ (by rw [hdual.elim φ 0]; rfl)
    · have hsubP' : Subsingleton
          (biproduct (fun t : {t : Fin m // IsZero (T t)} ↦ P t.val) ⟶ X) :=
        ⟨fun a b ↦ by
          simpa [Category.assoc] using ePsupp.inv ≫= hsubP.elim (ePsupp.hom ≫ a) (ePsupp.hom ≫ b)⟩
      exact mem_W_of_surj_and_subsingleton (k := k) f hPfin hPproj hPind eΛ hWV hWT hmin
        eU_pres eU_cok hsurj hsubP'
  have hFacN_tc : IsFinDimTorsionClass k Λᵐᵒᵖ
      (ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ) :=
    isFinDimTorsionClass_fac_of_finDimDualLeft_orth (k := k) q eU_q N eN_tr
      ((hW_eq_orth U inferInstance).mp hWU)
  exact ⟨hNfin, smalo_duality_dual_eq_fac hWV N hNfin hFacN_tc hW_eq_orth⟩

/-- **Smalø's Duality Theorem**: if `W = Fac(M)` is a finitely generated finite-dimensional
torsion class in `mod(Λ)`, then the `k`-dual of its torsion-free class `W^⊥ ⊓ finDimProp k Λ` is
again finitely generated as a torsion class `Fac(N)` in `mod(Λᵐᵒᵖ)`. -/
theorem exists_dual_torsionFree_eq_fac {M : ModuleCat.{u} Λ} [FiniteDimensional k M]
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    (hW : IsFinDimTorsionClass k Λ W)
    (hWfac : W = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :
    ∃ N : ModuleCat.{u} Λᵐᵒᵖ, FiniteDimensional k N ∧
      finDimDualProp k (W.rightOrthogonal ⊓ finDimProp k Λ) =
        ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ := by
  classical
  obtain ⟨V, hWV⟩ := hW
  have : W.IsClosedUnderIsomorphisms := hWV.2.2.1
  obtain ⟨_, _, _, _⟩ :=
    (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWV.1).mp ⟨V, hWV⟩
  obtain ⟨m, P, T, f, hPfin, hPproj, hPind, ⟨eΛ⟩, hWT, happrox, hmin, hTsplit, hCokSplit, _⟩ :=
    exists_proj_minimal_leftApprox (k := k) ⟨V, hWV⟩ hWfac
  let U : ModuleCat.{u} Λ := biproduct T ⊞ biproduct (fun t ↦ cokernel (f t))
  have hWU : W U := prop_biprod_of_binaryProducts (prop_biproduct_fin T hWT)
    (prop_biproduct_fin (fun t ↦ cokernel (f t)) fun t ↦ W.prop_of_epi (cokernel.π (f t)) (hWT t))
  have : FiniteDimensional k U := (finDimProp_iff k Λ U).mp (hWV.1 U hWU)
  have hUsplit : ∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit U Y := fun Y hWY ↦ by
    let eU : U ≅ biproduct
        (fun b : Bool ↦ if b then biproduct T else biproduct (fun t ↦ cokernel (f t))) :=
      { hom := biproduct.lift fun | true => biprod.fst | false => biprod.snd
        inv := biprod.lift (biproduct.π _ true) (biproduct.π _ false)
        hom_inv_id := by apply biprod.hom_ext <;> simp
        inv_hom_id := by apply biproduct.hom_ext; rintro (_ | _) <;> simp }
    exact isExtOneSplit_of_iso eU.symm (Iso.refl Y) (isExtOneSplit_biproduct _ Y fun
      | true => isExtOneSplit_biproduct T Y fun t ↦ hTsplit t Y hWY
      | false => isExtOneSplit_biproduct _ Y fun t ↦ hCokSplit t Y hWY)
  let Psupp : ModuleCat.{u} Λ := biproduct (fun t : {t : Fin m // IsZero (T t)} ↦ P t.val)
  have : FiniteDimensional k Psupp := (finDimProp_iff k Λ Psupp).mp (prop_biproduct_finite
    (fun t : {t : Fin m // IsZero (T t)} ↦ P t.val) fun t ↦ (finDimProp_iff k Λ _).mpr
        (hPfin t.val))
  have hPsupp_projObj : Projective Psupp := by
    refine ⟨fun {E Z} u e _ ↦ ?_⟩
    have hcomp : ∀ t : {t : Fin m // IsZero (T t)},
        ∃ v : P t.val ⟶ E,
          v ≫ e = biproduct.ι (fun s : {s : Fin m // IsZero (T s)} ↦ P s.val) t ≫ u :=
      fun t ↦ have := hPproj t.val; ⟨Projective.factorThru _ e, Projective.factorThru_comp _ e⟩
    choose v hv using hcomp
    exact ⟨biproduct.desc v, biproduct.hom_ext' _ _ fun t ↦ by
      rw [← Category.assoc, biproduct.ι_desc, hv t]⟩
  have : Module.Projective Λ Psupp := ModuleCat.projective_of_module_projective Psupp
  have : Module.Finite Λ Psupp := Module.Finite.of_restrictScalars_finite k Λ Psupp
  have hPsupp_orth : ∀ Y : ModuleCat.{u} Λ, W Y → Subsingleton (Psupp ⟶ Y) := fun Y hWY ↦
    ⟨fun a b ↦ biproduct.hom_ext' _ _ fun t ↦ by
      let ιt : P t.val ⟶ Psupp := biproduct.ι (fun s : {s : Fin m // IsZero (T s)} ↦ P s.val) t
      obtain ⟨ha, hha⟩ := happrox t.val Y hWY (ιt ≫ a)
      obtain ⟨hb, hhb⟩ := happrox t.val Y hWY (ιt ≫ b)
      exact hha.symm.trans ((congrArg (f t.val ≫ ·) (t.property.eq_of_src ha hb)).trans hhb)⟩
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : IsNoetherianRing Λ := IsNoetherianRing.of_finite k Λ
  let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
  have : Module.FinitePresentation Λ U := Module.finitePresentation_of_finite Λ U
  obtain ⟨pres, hpres⟩ := FiniteProjectivePresentation.exists_isMinimal (M := U)
  let : Module.Finite Λ pres.P₀ := pres.finite₀
  let : Module.Projective Λ pres.P₀ := pres.projective₀
  let : Module.Finite Λ pres.P₁ := pres.finite₁
  let : Module.Projective Λ pres.P₁ := pres.projective₁
  let eU_pres : ModuleCat.of Λ (pres.P₀ ⧸ LinearMap.range pres.p) ≅ U :=
    (pres.exact.linearEquivOfSurjective pres.surjective).toModuleIso
  let N : ModuleCat.{u} Λᵐᵒᵖ :=
    ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranspose (pres.p.comp (LinearMap.fst Λ pres.P₁ Psupp)))
  exact ⟨N, smalo_duality_main (k := k) f hPfin hPproj hPind eΛ hWV hWT hmin hWU hUsplit
    hpres.isSuperfluous_ker eU_pres (Iso.refl U) Psupp (Iso.refl Psupp) hPsupp_orth N
    (LinearEquiv.refl _ _)⟩

end SmaloDuality

end PaperLib.ModuleCat
