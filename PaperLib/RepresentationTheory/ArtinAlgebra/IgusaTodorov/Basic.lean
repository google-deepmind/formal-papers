/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.CategoryTheory.Skeletal
public import TauCeti.RingTheory.Jacobson.Semiprimary

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Projective-Cover Syzygies, Igusa–Todorov Witnesses, and the Auslander–Reiten Conjecture

Foundational definitions and basic invariance properties for Igusa–Todorov algebras and the
Auslander–Reiten conjecture over semiprimary and Artinian rings, proved unconditionally under
standard Lean axioms:

1. **Projective-cover syzygies** (`PaperLib.ModuleCat.syzygyCover`, `PaperLib.ModuleCat.syzygy`,
   `PaperLib.ModuleCat.syzygyShortComplex`, `PaperLib.ModuleCat.syzygyPow`): over a semiprimary
   ring `A`, every module `M : ModuleCat.{u} A` has a chosen projective cover `syzygyCoverHom M`
   with kernel `syzygy M` (`Ω M`), well-defined up to isomorphism, preserving finite generation
   over Noetherian rings, and commuting with finite biproducts up to isomorphism; finite direct
   sums of projective covers are projective covers of the direct sums
   (`PaperLib.ModuleCat.isProjectiveCover_pi`, `PaperLib.ModuleCat.isProjectiveCover_biproduct`,
   `PaperLib.ModuleCat.isProjectiveCover_biprod`).
2. **Nonprojective support cardinality** (`PaperLib.ModuleCat.NonprojectiveIndec`,
   `PaperLib.ModuleCat.nonprojectiveSupportCard`): the number `t(V)` of isomorphism classes of
   nonprojective indecomposable direct summands in `TauCeti.additiveClosure V`, together with
   projective-adjunction invariance and Krull–Schmidt basic nonprojective decomposition over left
   Artinian rings.
3. **Igusa–Todorov witnesses and algebras** (`PaperLib.Algebra.IsIgusaTodorovWitness`,
   `PaperLib.Algebra.IsNIgusaTodorov`, `PaperLib.Algebra.IsIgusaTodorov`): Wei's syzygy
   presentation condition on `ModuleCat.{u} A`, with adjunction of `A` and upward monotonicity in
   `n`.
4. **Left orthogonal and the Auslander–Reiten conjecture**
   (`PaperLib.ModuleCat.IsLeftOrthogonalToSelf`, `PaperLib.ModuleCat.IsSelfOrthogonal`,
   `PaperLib.ModuleCat.IsGenerator`, `PaperLib.Algebra.AuslanderReitenConjectureFor`,
   `PaperLib.Algebra.AuslanderReitenConjecture`): canonical statement of the Auslander–Reiten
   conjecture for rings and Artin algebras, with its left orthogonal and self-orthogonal generator
   characterizations.

## Main definitions

* `PaperLib.ModuleCat.syzygyCover`, `PaperLib.ModuleCat.syzygyCoverHom`,
  `PaperLib.ModuleCat.syzygy`, `PaperLib.ModuleCat.syzygyIncl`,
  `PaperLib.ModuleCat.syzygyShortComplex`, `PaperLib.ModuleCat.syzygyPow`: chosen projective
  covers and iterated syzygies over semiprimary rings.
* `PaperLib.ModuleCat.NonprojectiveIndec`, `PaperLib.ModuleCat.nonprojectiveSupportCard`:
  finitely generated nonprojective indecomposable modules and the nonprojective support cardinality
  `t(V)` counting isomorphism classes in `TauCeti.additiveClosure V`.
* `PaperLib.Algebra.IsIgusaTodorovWitness`, `PaperLib.Algebra.IsNIgusaTodorov`,
  `PaperLib.Algebra.IsIgusaTodorov`: `n`-Igusa–Todorov witnesses and (`n`-)Igusa–Todorov rings.
* `PaperLib.ModuleCat.IsLeftOrthogonalToSelf`, `PaperLib.ModuleCat.IsSelfOrthogonal`,
  `PaperLib.ModuleCat.IsGenerator`, `PaperLib.Algebra.AuslanderReitenConjectureFor`,
  `PaperLib.Algebra.AuslanderReitenConjecture`: the left orthogonal `${}^\perp A$`, self-orthogonal
  modules, generators, and the Auslander–Reiten conjecture.

## Main results

* `PaperLib.ModuleCat.isProjectiveCover_pi`, `PaperLib.ModuleCat.isProjectiveCover_biproduct`,
  `PaperLib.ModuleCat.isProjectiveCover_biprod`: finite products and biproducts of projective
  covers are projective covers.
* `PaperLib.ModuleCat.nonempty_iso_syzygy_of_isProjectiveCover`,
  `PaperLib.ModuleCat.nonempty_iso_syzygy_of_iso`,
  `PaperLib.ModuleCat.nonempty_iso_syzygy_biprod`,
  `PaperLib.ModuleCat.nonempty_iso_syzygy_biproduct`,
  `PaperLib.ModuleCat.additiveClosure_syzygy_of_additiveClosure`: uniqueness up to isomorphism and
  additivity of projective-cover syzygies.
* `PaperLib.ModuleCat.nonprojectiveSupportCard_biprod_of_projective`,
  `PaperLib.ModuleCat.exists_basic_nonprojective_decomposition`: projective-adjunction invariance of
  `t(V)` and Krull–Schmidt basic nonprojective decomposition of `add V`.
* `PaperLib.Algebra.IsIgusaTodorovWitness.biprod_self`,
  `PaperLib.Algebra.IsIgusaTodorovWitness.mono_nat`: adjunction of `A` and monotonicity in `n` for
  Igusa–Todorov witnesses.
* `PaperLib.ModuleCat.isGenerator_iff_forall_projective`,
  `PaperLib.Algebra.auslanderReitenConjectureFor_iff_leftOrthogonal`,
  `PaperLib.Algebra.auslanderReitenConjectureFor_iff_selfOrthogonal_generator`: generator
  characterization and left-orthogonal / self-orthogonal generator reformulations of `ARC`.

## References

* M. Auslander and I. Reiten, *On a generalized version of the Nakayama conjecture*, Proc. Amer.
  Math. Soc. **52** (1975), 69–74, `doi:10.1090/s0002-9939-1975-0389977-6`.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  `ISBN 978-0-521-41134-9`, `doi:10.1017/cbo9780511623608`.
* K. Igusa and G. Todorov, *On the finitistic global dimension conjecture for Artin algebras*,
  Representations of Algebras and Related Topics, Fields Inst. Commun. **45**, Amer. Math. Soc.,
  2005, 201–204, `ISBN 9780821834152`, `doi:10.1090/fic/045/15`.
* J. Wei, *Finitistic dimension and Igusa–Todorov algebras*, Adv. Math. **222** (2009),
  `doi:10.1016/j.aim.2009.07.008`.
* F. Huard and M. Lanzilotta, *Self-injective right Artinian rings and Igusa Todorov functions*,
  Algebr. Represent. Theory (2012), `doi:10.1007/s10468-011-9330-2`.
* M. Lanzilotta and G. Mata, *Igusa–Todorov functions for Artin algebras*, J. Pure Appl. Algebra
  (2017), `doi:10.1016/j.jpaa.2017.03.012`.
* Xiaojin Zhang, Panyue Zhou, *Igusa--Todorov Algebras and the Auslander--Reiten Conjecture*,
  arXiv:2609.14453 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

universe v u

namespace PaperLib

/-! ### 1. Projective-cover syzygies -/

namespace ModuleCat

section Helpers

private theorem moduleCat_finite_biproduct {A : Type u} [Ring A] {ι : Type} [Finite ι]
    (F : ι → ModuleCat.{u} A) (hF : ∀ i, Module.Finite A (F i)) :
    Module.Finite A (⨁ F : ModuleCat.{u} A) := by
  let _ := Fintype.ofFinite ι
  have : ∀ i, Module.Finite A (F i) := hF
  have : Module.Finite A (∀ i, F i) := Module.Finite.pi
  exact Module.Finite.equiv (ModuleCat.biproductIsoPi F).toLinearEquiv.symm

private theorem projective_biproduct {A : Type u} [Ring A] {ι : Type} [Finite ι]
    (F : ι → ModuleCat.{u} A) (hF : ∀ i, Projective (F i)) :
    Projective (⨁ F : ModuleCat.{u} A) := by
  let _ := Fintype.ofFinite ι
  refine
    { factors := fun {X Y} f e _ ↦
        ⟨biproduct.desc fun i ↦
            have : Projective (F i) := hF i
            Projective.factorThru (biproduct.ι F i ≫ f) e,
          by apply biproduct.hom_ext'; intro i; simp⟩ }

private noncomputable def biproductSigmaIso {A : Type u} [Ring A] {α : Type} [Finite α]
    {β : α → Type} [∀ a, Finite (β a)] (F : (Σ a, β a) → ModuleCat.{u} A) :
    (⨁ F) ≅ ⨁ fun a ↦ ⨁ fun b ↦ F ⟨a, b⟩ := by
  let _ := Fintype.ofFinite α
  let _ := fun a ↦ Fintype.ofFinite (β a)
  let G (a : α) : ModuleCat.{u} A := ⨁ fun b ↦ F ⟨a, b⟩
  exact
    { hom := biproduct.desc fun p ↦ biproduct.ι (fun b ↦ F ⟨p.1, b⟩) p.2 ≫ biproduct.ι G p.1
      inv := biproduct.desc fun a ↦ biproduct.desc fun b ↦ biproduct.ι F ⟨a, b⟩
      hom_inv_id := by
        apply biproduct.hom_ext'
        rintro ⟨a, b⟩
        simp [G]
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro a
        apply biproduct.hom_ext'
        intro b
        simp [G] }

private noncomputable def biproductProdIso {A : Type u} [Ring A] {α β : Type}
    [Finite α] [Finite β] (F : α × β → ModuleCat.{u} A) :
    (⨁ F) ≅ ⨁ fun a ↦ ⨁ fun b ↦ F (a, b) :=
  (biproduct.whiskerEquiv (Equiv.sigmaEquivProd α β)
    (fun p ↦ Iso.refl (F (p.1, p.2)))).symm ≪≫
    biproductSigmaIso (fun p : Σ _ : α, β ↦ F (p.1, p.2))

private theorem retract_split {A : Type u} [Ring A] {U B : ModuleCat.{u} A} (r : Retract U B) :
    Nonempty (B ≅ U ⊞ kernel r.r) := by
  let K := kernel r.r
  let s : B ⟶ K := kernel.lift r.r (𝟙 B - r.r ≫ r.i) (by simp [r.retract])
  refine ⟨{ hom := biprod.lift r.r s
            inv := biprod.desc r.i (kernel.ι r.r)
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · simp only [biprod.lift_desc, s, kernel.lift_ι, add_sub_cancel]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [r.retract]
    · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd]
      apply equalizer.hom_ext
      simp [s, reassoc_of% r.retract]
    · simp [kernel.condition]
    · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd]
      apply equalizer.hom_ext
      simp [s]

end Helpers

section ProjectiveCoverProd

variable {A : Type u} [Ring A]

/-- A finite product (equivalently, finite direct sum) of projective covers of modules is a
projective cover of the product module. -/
theorem isProjectiveCover_pi {ι : Type*} [Finite ι] {P M : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (f : ∀ i, P i →ₗ[A] M i) (hf : ∀ i, IsProjectiveCover (f i)) :
    IsProjectiveCover (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) := by
  classical
  let _ := Fintype.ofFinite ι
  let F : (∀ i, P i) →ₗ[A] (∀ i, M i) := LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i
  have hproj : ∀ i, Module.Projective A (P i) := fun i ↦ (hf i).projective
  have hP : Module.Projective A (∀ i, P i) :=
    Module.Projective.of_equiv (DirectSum.linearEquivFunOnFintype A ι P)
  have hsurj : Function.Surjective F := fun y ↦ by
    choose x hx using fun i ↦ (hf i).surjective (y i)
    exact ⟨x, funext hx⟩
  have hker_eq : LinearMap.ker F ≤ Finset.univ.sup fun i : ι ↦
      (LinearMap.ker (f i)).map (LinearMap.single A P i) := by
    intro p hp
    have hp' : ∀ i, p i ∈ LinearMap.ker (f i) := fun i ↦ congrFun hp i
    have hsum : p = ∑ i : ι, LinearMap.single A P i (p i) := by
      ext j
      simp [Finset.sum_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Finset.le_sup (f := fun i : ι ↦ (LinearMap.ker (f i)).map (LinearMap.single A P i))
      (Finset.mem_univ i) ⟨p i, hp' i, rfl⟩
  have hsup : IsSuperfluous (Finset.univ.sup fun i : ι ↦
      (LinearMap.ker (f i)).map (LinearMap.single A P i)) := by
    refine Finset.sup_induction isSuperfluous_bot (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i _ ↦ ?_
    exact (hf i).isSuperfluous_ker.map (LinearMap.single A P i)
  exact ⟨hP, hsurj, hsup.mono hker_eq⟩

private theorem isProjectiveCover_of_equiv {P P' M M' : Type*}
    [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
    [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    {f : P →ₗ[A] M} (hf : IsProjectiveCover f) (eP : P' ≃ₗ[A] P) (eM : M ≃ₗ[A] M') :
    IsProjectiveCover ((eM : M →ₗ[A] M') ∘ₗ f ∘ₗ (eP : P' →ₗ[A] P)) where
  projective :=
    have : Module.Projective A P := hf.projective
    Module.Projective.of_equiv eP.symm
  surjective := eM.surjective.comp (hf.surjective.comp eP.surjective)
  isSuperfluous_ker := by
    have hker : LinearMap.ker ((eM : M →ₗ[A] M') ∘ₗ f ∘ₗ (eP : P' →ₗ[A] P)) =
        (LinearMap.ker f).map (eP.symm : P →ₗ[A] P') := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        map_eq_zero_iff _ eM.injective, Submodule.mem_map]
      constructor
      · intro hx
        exact ⟨eP x, hx, eP.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    rw [hker]
    exact (isSuperfluous_map_equiv_iff eP.symm).mpr hf.isSuperfluous_ker

private theorem isProjectiveCover_biproduct_type0 {ι : Type} [Finite ι]
    {P M : ι → ModuleCat.{u} A} (f : ∀ i, P i ⟶ M i) (hf : ∀ i, IsProjectiveCover (f i).hom) :
    IsProjectiveCover (biproduct.map f).hom := by
  let _ := Fintype.ofFinite ι
  have hcov_pi := isProjectiveCover_pi (fun i ↦ (f i).hom) hf
  let eP : (⨁ P : ModuleCat.{u} A) ≃ₗ[A] (∀ i, P i) :=
    (ModuleCat.biproductIsoPi P).toLinearEquiv
  let eM : (∀ i, M i) ≃ₗ[A] (⨁ M : ModuleCat.{u} A) :=
    (ModuleCat.biproductIsoPi M).symm.toLinearEquiv
  let g_pi : (∀ i, P i) →ₗ[A] (∀ i, M i) := LinearMap.pi fun i ↦ (f i).hom ∘ₗ LinearMap.proj i
  have hproj (Q : ι → ModuleCat.{u} A) (j : ι) :
      (ModuleCat.biproductIsoPi Q).hom ≫
        ModuleCat.ofHom (LinearMap.proj j : (∀ k, Q k) →ₗ[A] Q j) =
        biproduct.π Q j := by
    rw [← ModuleCat.biproductIsoPi_inv_comp_π Q j, Iso.hom_inv_id_assoc]
  have hcomp : (ModuleCat.biproductIsoPi M).hom.hom ∘ₗ (biproduct.map f).hom =
      g_pi ∘ₗ (ModuleCat.biproductIsoPi P).hom.hom := by
    ext x i
    change ((biproduct.map f ≫ (ModuleCat.biproductIsoPi M).hom ≫
      ModuleCat.ofHom (LinearMap.proj i : (∀ k, M k) →ₗ[A] M i)) x) = _
    rw [hproj M i, biproduct.map_π]
    change (f i) ((biproduct.π P i) x) = (f i) (((ModuleCat.biproductIsoPi P).hom x) i)
    rw [← hproj P i]
    rfl
  have hmap : (biproduct.map f).hom =
      (eM : (∀ i, M i) →ₗ[A] (⨁ M : ModuleCat.{u} A)) ∘ₗ g_pi ∘ₗ
        (eP : (⨁ P : ModuleCat.{u} A) →ₗ[A] (∀ i, P i)) := by
    ext x
    apply (ModuleCat.biproductIsoPi M).toLinearEquiv.injective
    have h1 : (ModuleCat.biproductIsoPi M).hom ((biproduct.map f) x) =
        g_pi ((ModuleCat.biproductIsoPi P).hom x) := LinearMap.congr_fun hcomp x
    change (ModuleCat.biproductIsoPi M).hom ((biproduct.map f) x) =
      (ModuleCat.biproductIsoPi M).hom (eM (g_pi (eP x)))
    rw [h1]
    exact ((ModuleCat.biproductIsoPi M).inv_hom_id_apply _).symm
  rw [hmap]
  exact isProjectiveCover_of_equiv hcov_pi eP eM

/-- A finite biproduct of projective covers in `ModuleCat` is a projective cover of the
biproduct. -/
theorem isProjectiveCover_biproduct {ι : Type*} [Finite ι] {P M : ι → ModuleCat.{u} A}
    (f : ∀ i, P i ⟶ M i) (hf : ∀ i, IsProjectiveCover (f i).hom) :
    IsProjectiveCover (biproduct.map f).hom := by
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let P' : Fin (Nat.card ι) → ModuleCat.{u} A := fun k ↦ P (e k)
  let M' : Fin (Nat.card ι) → ModuleCat.{u} A := fun k ↦ M (e k)
  let f' : ∀ k, P' k ⟶ M' k := fun k ↦ f (e k)
  have hcov' : IsProjectiveCover (biproduct.map f').hom :=
    isProjectiveCover_biproduct_type0 f' fun k ↦ hf (e k)
  let isoP : (⨁ P' : ModuleCat.{u} A) ≅ ⨁ P :=
    biproduct.whiskerEquiv e fun k ↦ Iso.refl (P (e k))
  let isoM : (⨁ M' : ModuleCat.{u} A) ≅ ⨁ M :=
    biproduct.whiskerEquiv e fun k ↦ Iso.refl (M (e k))
  have hcomm : biproduct.map f' ≫ isoM.hom = isoP.hom ≫ biproduct.map f := by
    apply biproduct.hom_ext'
    intro k
    dsimp [isoP, isoM, biproduct.whiskerEquiv]
    simp [f']
  have hmap_cat : biproduct.map f = isoP.inv ≫ biproduct.map f' ≫ isoM.hom := by
    rw [hcomm, Iso.inv_hom_id_assoc]
  have hmap : (biproduct.map f).hom =
      (isoM.toLinearEquiv : (⨁ M' : ModuleCat.{u} A) →ₗ[A] (⨁ M : ModuleCat.{u} A)) ∘ₗ
        (biproduct.map f').hom ∘ₗ
        (isoP.symm.toLinearEquiv : (⨁ P : ModuleCat.{u} A) →ₗ[A] (⨁ P' : ModuleCat.{u} A)) := by
    ext x
    change (biproduct.map f) x = isoM.hom ((biproduct.map f') (isoP.inv x))
    rw [hmap_cat]
    rfl
  rw [hmap]
  exact isProjectiveCover_of_equiv hcov' isoP.symm.toLinearEquiv isoM.toLinearEquiv

/-- A binary biproduct of projective covers in `ModuleCat` is a projective cover of the binary
biproduct. -/
theorem isProjectiveCover_biprod {P₁ P₂ M₁ M₂ : ModuleCat.{u} A}
    (f₁ : P₁ ⟶ M₁) (f₂ : P₂ ⟶ M₂) (hf₁ : IsProjectiveCover f₁.hom)
    (hf₂ : IsProjectiveCover f₂.hom) :
    IsProjectiveCover (biprod.map f₁ f₂).hom := by
  let P : Bool → ModuleCat.{u} A := fun b ↦ bif b then P₁ else P₂
  let M : Bool → ModuleCat.{u} A := fun b ↦ bif b then M₁ else M₂
  let f : ∀ b : Bool, P b ⟶ M b := fun b ↦ match b with | true => f₁ | false => f₂
  have hf (b : Bool) : IsProjectiveCover (f b).hom := by cases b <;> assumption
  have hcov_pi := isProjectiveCover_pi (fun b ↦ (f b).hom) hf
  let prodToBool (X : Bool → ModuleCat.{u} A) :
      (X true × X false) ≃ₗ[A] (∀ b : Bool, X b) :=
    { toFun := fun x b ↦ match b with | true => x.1 | false => x.2
      invFun := fun p ↦ (p true, p false)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun p ↦ by ext b; cases b <;> rfl
      map_add' := fun _ _ ↦ by ext b; cases b <;> rfl
      map_smul' := fun _ _ ↦ by ext b; cases b <;> rfl }
  let eP : (P₁ ⊞ P₂ : ModuleCat.{u} A) ≃ₗ[A] (∀ b, P b) :=
    (ModuleCat.biprodIsoProd P₁ P₂).toLinearEquiv.trans (prodToBool P)
  let eM : (∀ b, M b) ≃ₗ[A] (M₁ ⊞ M₂ : ModuleCat.{u} A) :=
    (prodToBool M).symm.trans (ModuleCat.biprodIsoProd M₁ M₂).symm.toLinearEquiv
  let g_pi : (∀ b, P b) →ₗ[A] (∀ b, M b) := LinearMap.pi fun b ↦ (f b).hom ∘ₗ LinearMap.proj b
  have hfst (X Y : ModuleCat.{u} A) :
      (ModuleCat.biprodIsoProd X Y).hom ≫ ModuleCat.ofHom (LinearMap.fst A X Y) = biprod.fst := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_fst X Y, Iso.hom_inv_id_assoc]
  have hsnd (X Y : ModuleCat.{u} A) :
      (ModuleCat.biprodIsoProd X Y).hom ≫ ModuleCat.ofHom (LinearMap.snd A X Y) = biprod.snd := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_snd X Y, Iso.hom_inv_id_assoc]
  have hmap : (biprod.map f₁ f₂).hom =
      (eM : (∀ b, M b) →ₗ[A] (M₁ ⊞ M₂ : ModuleCat.{u} A)) ∘ₗ g_pi ∘ₗ
        (eP : (P₁ ⊞ P₂ : ModuleCat.{u} A) →ₗ[A] (∀ b, P b)) := by
    ext x
    apply eM.symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eM.symm_apply_apply]
    ext b
    cases b
    · have h2 : (eM.symm ((biprod.map f₁ f₂) x)) false =
          ((biprod.map f₁ f₂ ≫ (ModuleCat.biprodIsoProd M₁ M₂).hom ≫
            ModuleCat.ofHom (LinearMap.snd A M₁ M₂)) x) := rfl
      rw [h2, hsnd M₁ M₂, biprod.map_snd]
      change ((biprod.snd ≫ f₂) x) =
        (((ModuleCat.biprodIsoProd P₁ P₂).hom ≫ ModuleCat.ofHom (LinearMap.snd A P₁ P₂) ≫ f₂) x)
      rw [← Category.assoc, hsnd P₁ P₂]
    · have h1 : (eM.symm ((biprod.map f₁ f₂) x)) true =
          ((biprod.map f₁ f₂ ≫ (ModuleCat.biprodIsoProd M₁ M₂).hom ≫
            ModuleCat.ofHom (LinearMap.fst A M₁ M₂)) x) := rfl
      rw [h1, hfst M₁ M₂, biprod.map_fst]
      change ((biprod.fst ≫ f₁) x) =
        (((ModuleCat.biprodIsoProd P₁ P₂).hom ≫ ModuleCat.ofHom (LinearMap.fst A P₁ P₂) ≫ f₁) x)
      rw [← Category.assoc, hfst P₁ P₂]
  rw [hmap]
  exact isProjectiveCover_of_equiv hcov_pi eP eM

end ProjectiveCoverProd

section Syzygy

variable {A : Type u} [Ring A] [IsSemiprimaryRing A]

private def chosenCoverSubmodule (M : ModuleCat.{u} A) :
    Submodule A (↥M →₀ A) :=
  (exists_isProjectiveCover A (↥M)).choose

private theorem isProjectiveCover_chosenCover (M : ModuleCat.{u} A) :
    IsProjectiveCover
      (Finsupp.linearCombination A id ∘ₗ (chosenCoverSubmodule M).subtype) :=
  (exists_isProjectiveCover A (↥M)).choose_spec

/-- A chosen projective cover module of `M : ModuleCat.{u} A` over a semiprimary ring `A`. -/
def syzygyCover (M : ModuleCat.{u} A) : ModuleCat.{u} A :=
  ModuleCat.of A (chosenCoverSubmodule M)

/-- The projective covering epimorphism `syzygyCover M ⟶ M`. -/
def syzygyCoverHom (M : ModuleCat.{u} A) : syzygyCover M ⟶ M :=
  ModuleCat.ofHom (Finsupp.linearCombination A id ∘ₗ (chosenCoverSubmodule M).subtype)

/-- The chosen **first syzygy** `Ω M` of `M : ModuleCat.{u} A`, defined as the kernel of a
projective cover `syzygyCover M ⟶ M`. -/
def syzygy (M : ModuleCat.{u} A) : ModuleCat.{u} A :=
  ModuleCat.of A (LinearMap.ker (syzygyCoverHom M).hom)

/-- The canonical inclusion `syzygy M ⟶ syzygyCover M`. -/
def syzygyIncl (M : ModuleCat.{u} A) : syzygy M ⟶ syzygyCover M :=
  ModuleCat.ofHom (LinearMap.ker (syzygyCoverHom M).hom).subtype

/-- The projective cover short exact sequence `0 ⟶ syzygy M ⟶ syzygyCover M ⟶ M ⟶ 0`. -/
def syzygyShortComplex (M : ModuleCat.{u} A) : ShortComplex (ModuleCat.{u} A) :=
  (syzygyCoverHom M).hom.shortComplexKer

/-- The covering map `syzygyCoverHom M` is a projective cover of `M`. -/
theorem isProjectiveCover_syzygyCoverHom (M : ModuleCat.{u} A) :
    IsProjectiveCover (syzygyCoverHom M).hom :=
  isProjectiveCover_chosenCover M

/-- The projective cover object `syzygyCover M` is projective in `ModuleCat.{u} A`. -/
instance projective_syzygyCover (M : ModuleCat.{u} A) : Projective (syzygyCover M) :=
  have : Module.Projective A (syzygyCover M) := (isProjectiveCover_syzygyCoverHom M).projective
  inferInstance

/-- The projective cover map `syzygyCoverHom M` is an epimorphism in `ModuleCat.{u} A`. -/
instance epi_syzygyCoverHom (M : ModuleCat.{u} A) : Epi (syzygyCoverHom M) :=
  (ModuleCat.epi_iff_surjective _).mpr (isProjectiveCover_syzygyCoverHom M).surjective

/-- The canonical inclusion `syzygyIncl M` is a monomorphism in `ModuleCat.{u} A`. -/
instance mono_syzygyIncl (M : ModuleCat.{u} A) : Mono (syzygyIncl M) :=
  (ModuleCat.mono_iff_injective _).mpr (LinearMap.ker (syzygyCoverHom M).hom).injective_subtype

/-- An isomorphism identifying `syzygy M` with the kernel of `syzygyCoverHom M`. -/
def syzygyIsoKer (M : ModuleCat.{u} A) :
    syzygy M ≅ ModuleCat.of A (LinearMap.ker (syzygyCoverHom M).hom) :=
  Iso.refl _

/-- The composite `syzygyIncl M ≫ syzygyCoverHom M` vanishes. -/
@[reassoc (attr := simp)]
theorem syzygyIncl_comp_syzygyCoverHom (M : ModuleCat.{u} A) :
    syzygyIncl M ≫ syzygyCoverHom M = 0 := by
  ext x
  exact x.property

/-- The inclusion `syzygyIncl M` equals `(syzygyIsoKer M).hom` followed by the kernel subtype. -/
theorem syzygyIncl_eq_syzygyIsoKer (M : ModuleCat.{u} A) :
    syzygyIncl M =
      (syzygyIsoKer M).hom ≫
        ModuleCat.ofHom (LinearMap.ker (syzygyCoverHom M).hom).subtype := by
  rw [syzygyIsoKer, syzygyIncl]
  rfl

/-- The range of `syzygyIncl M` equals the kernel of `syzygyCoverHom M`. -/
theorem range_syzygyIncl_eq_ker (M : ModuleCat.{u} A) :
    LinearMap.range (syzygyIncl M).hom = LinearMap.ker (syzygyCoverHom M).hom := by
  rw [syzygyIncl]
  exact Submodule.range_subtype _

/-- The range of `syzygyIncl M` is superfluous in `syzygyCover M`. -/
theorem isSuperfluous_range_syzygyIncl (M : ModuleCat.{u} A) :
    IsSuperfluous (LinearMap.range (syzygyIncl M).hom) := by
  rw [range_syzygyIncl_eq_ker]
  exact (isProjectiveCover_syzygyCoverHom M).isSuperfluous_ker

/-- `syzygyShortComplex M` has first object `syzygy M`. -/
@[simp]
theorem syzygyShortComplex_X₁ (M : ModuleCat.{u} A) :
    (syzygyShortComplex M).X₁ = syzygy M := by
  rw [syzygyShortComplex, syzygy]

/-- `syzygyShortComplex M` has middle object `syzygyCover M`. -/
@[simp]
theorem syzygyShortComplex_X₂ (M : ModuleCat.{u} A) :
    (syzygyShortComplex M).X₂ = syzygyCover M := by
  rw [syzygyShortComplex]

/-- `syzygyShortComplex M` has third object `M`. -/
@[simp]
theorem syzygyShortComplex_X₃ (M : ModuleCat.{u} A) :
    (syzygyShortComplex M).X₃ = M := by
  rw [syzygyShortComplex]

/-- Explicit characterization of `syzygyShortComplex M` in terms of `syzygyIncl M` and
`syzygyCoverHom M`. -/
theorem syzygyShortComplex_eq (M : ModuleCat.{u} A) :
    syzygyShortComplex M =
      ShortComplex.mk (syzygyIncl M) (syzygyCoverHom M)
        (syzygyIncl_comp_syzygyCoverHom M) := by
  rw [syzygyShortComplex]
  rfl

/-- The projective cover sequence `syzygyShortComplex M` is short exact. -/
theorem shortExact_syzygyShortComplex (M : ModuleCat.{u} A) :
    (syzygyShortComplex M).ShortExact :=
  LinearMap.shortExact_shortComplexKer (isProjectiveCover_syzygyCoverHom M).surjective

/-- The middle object of `syzygyShortComplex M` is projective. -/
instance projective_syzygyShortComplex_X₂ (M : ModuleCat.{u} A) :
    Projective (syzygyShortComplex M).X₂ := by
  rw [syzygyShortComplex_X₂]
  infer_instance

/-- The first morphism of `syzygyShortComplex M` is a monomorphism. -/
instance mono_syzygyShortComplex_f (M : ModuleCat.{u} A) :
    Mono (syzygyShortComplex M).f :=
  (shortExact_syzygyShortComplex M).mono_f

/-- The second morphism of `syzygyShortComplex M` is an epimorphism. -/
instance epi_syzygyShortComplex_g (M : ModuleCat.{u} A) :
    Epi (syzygyShortComplex M).g :=
  (shortExact_syzygyShortComplex M).epi_g

/-- The projective cover `syzygyCover M` of a finitely generated module is finitely generated. -/
instance finite_syzygyCover (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite A (syzygyCover M) :=
  (isProjectiveCover_syzygyCoverHom M).finite

/-- The middle object of `syzygyShortComplex M` is finitely generated when `M` is. -/
instance finite_syzygyShortComplex_X₂ (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite A (syzygyShortComplex M).X₂ := by
  rw [syzygyShortComplex_X₂]
  infer_instance

/-- Over a left Noetherian semiprimary ring, the first syzygy `syzygy M` of a finitely generated
module is finitely generated. -/
instance finite_syzygy [IsNoetherianRing A] (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite A (syzygy M) :=
  Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)

/-- Over a left Noetherian semiprimary ring, the first object of `syzygyShortComplex M` is
finitely generated when `M` is. -/
instance finite_syzygyShortComplex_X₁ [IsNoetherianRing A] (M : ModuleCat.{u} A)
    [Module.Finite A M] : Module.Finite A (syzygyShortComplex M).X₁ := by
  rw [syzygyShortComplex_X₁]
  infer_instance

/-- The iterated **syzygy** `Ω^n M` of `M : ModuleCat.{u} A`, defined inductively by
`syzygyPow M 0 = M` and `syzygyPow M (n + 1) = syzygy (syzygyPow M n)`. -/
def syzygyPow (M : ModuleCat.{u} A) : ℕ → ModuleCat.{u} A
  | 0 => M
  | n + 1 => syzygy (syzygyPow M n)

@[simp]
theorem syzygyPow_zero (M : ModuleCat.{u} A) : syzygyPow M 0 = M := by
  rw [syzygyPow]

@[simp]
theorem syzygyPow_succ (M : ModuleCat.{u} A) (n : ℕ) :
    syzygyPow M (n + 1) = syzygy (syzygyPow M n) := by
  rw [syzygyPow]

/-- Over a left Noetherian semiprimary ring, every iterated syzygy of a finitely generated module
is finitely generated. -/
instance finite_syzygyPow [IsNoetherianRing A] (M : ModuleCat.{u} A) [Module.Finite A M]
    (n : ℕ) : Module.Finite A (syzygyPow M n) := by
  induction n with
  | zero => exact ‹Module.Finite A M›
  | succ n ih => exact @finite_syzygy A _ _ _ (syzygyPow M n) ih

/-- Any short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` whose second map is a projective
cover of `S.X₃ ≅ M` has kernel isomorphic to `syzygy M`. -/
theorem nonempty_iso_syzygy_of_isProjectiveCover {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (hcov : IsProjectiveCover S.g.hom) {M : ModuleCat.{u} A}
    (e : S.X₃ ≅ M) : Nonempty (S.X₁ ≅ syzygy M) := by
  have hcov' : IsProjectiveCover (e.hom.hom ∘ₗ S.g.hom) :=
    isProjectiveCover_of_equiv hcov (LinearEquiv.refl A S.X₂) e.toLinearEquiv
  obtain ⟨eKer⟩ := hcov'.nonempty_linearEquiv_ker (isProjectiveCover_syzygyCoverHom M)
  have hker_eq : LinearMap.ker (e.hom.hom ∘ₗ S.g.hom) = LinearMap.ker S.g.hom := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    exact map_eq_zero_iff _ e.toLinearEquiv.injective
  have hf_inj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hrange : LinearMap.range S.f.hom = LinearMap.ker S.g.hom := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, S.zero]
      rfl
    · intro hx
      exact (ShortComplex.moduleCat_exact_iff S).mp hS.exact x hx
  let eX₁ : S.X₁ ≃ₗ[A] LinearMap.ker S.g.hom :=
    (LinearEquiv.ofInjective S.f.hom hf_inj).trans (LinearEquiv.ofEq _ _ hrange)
  exact ⟨(eX₁.trans (LinearEquiv.ofEq _ _ hker_eq.symm) |>.trans eKer).toModuleIso⟩

/-- Any short exact sequence with projective cover map onto `M` has kernel isomorphic to
`syzygy M`. -/
theorem nonempty_iso_syzygy_of_isProjectiveCover_self {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (hcov : IsProjectiveCover S.g.hom) : Nonempty (S.X₁ ≅ syzygy S.X₃) :=
  nonempty_iso_syzygy_of_isProjectiveCover hS hcov (Iso.refl S.X₃)

/-- Isomorphic modules have isomorphic first syzygies. -/
theorem nonempty_iso_syzygy_of_iso {M N : ModuleCat.{u} A} (e : M ≅ N) :
    Nonempty (syzygy M ≅ syzygy N) :=
  nonempty_iso_syzygy_of_isProjectiveCover (shortExact_syzygyShortComplex M)
    (isProjectiveCover_syzygyCoverHom M) (by simpa using e)

/-- Isomorphic modules have isomorphic `n`-th syzygies. -/
theorem nonempty_iso_syzygyPow_of_iso {M N : ModuleCat.{u} A} (e : M ≅ N) (n : ℕ) :
    Nonempty (syzygyPow M n ≅ syzygyPow N n) := by
  induction n with
  | zero => exact ⟨e⟩
  | succ n ih =>
    obtain ⟨en⟩ := ih
    simpa only [syzygyPow_succ] using nonempty_iso_syzygy_of_iso en

/-- The syzygy of a projective module is a zero object. -/
theorem isZero_syzygy_of_projective (P : ModuleCat.{u} A) [Projective P] :
    IsZero (syzygy P) := by
  have : Module.Projective A P := (IsProjective.iff_projective (R := A) P).mpr inferInstance
  have hcov : IsProjectiveCover (LinearMap.id : P →ₗ[A] P) := isProjectiveCover_id
  let Z := ModuleCat.of A PUnit.{u + 1}
  let S : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk (0 : Z ⟶ P) (𝟙 P) (by simp)
  have hS : S.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact ⟨0, by simp [S, hx.symm]⟩
      mono_f := (ModuleCat.mono_iff_injective _).mpr fun a b _ ↦ Subsingleton.elim a b
      epi_g := inferInstance }
  obtain ⟨e⟩ := nonempty_iso_syzygy_of_isProjectiveCover hS hcov (Iso.refl P)
  exact (ModuleCat.isZero_of_subsingleton Z).of_iso e.symm

/-- A module is projective if and only if its first syzygy is a zero object. -/
theorem isZero_syzygy_iff_projective (M : ModuleCat.{u} A) :
    IsZero (syzygy M) ↔ Projective M := by
  refine ⟨fun hzero ↦ ?_, fun _ ↦ isZero_syzygy_of_projective M⟩
  have hS := shortExact_syzygyShortComplex M
  have hzeroX₁ : IsZero (syzygyShortComplex M).X₁ := by simpa using hzero
  have hf0 : (syzygyShortComplex M).f = 0 := hzeroX₁.eq_of_src _ 0
  have hmono : Mono (syzygyCoverHom M) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS.exact x hx
    rw [← hy, hf0]
    rfl
  have hiso : IsIso (syzygyCoverHom M) := isIso_of_mono_of_epi _
  exact Projective.of_iso (asIso (syzygyCoverHom M)) (projective_syzygyCover M)

private theorem nonempty_iso_syzygy_biproduct_type0 {ι : Type} [Finite ι]
    (F : ι → ModuleCat.{u} A) :
    Nonempty (syzygy (⨁ F) ≅ ⨁ fun i ↦ syzygy (F i)) := by
  let _ := Fintype.ofFinite ι
  let P_i (i : ι) := syzygyCover (F i)
  let π_i (i : ι) : P_i i →ₗ[A] F i := (syzygyCoverHom (F i)).hom
  have hcov_pi := isProjectiveCover_pi π_i fun i ↦ isProjectiveCover_syzygyCoverHom (F i)
  let eP : (⨁ P_i : ModuleCat.{u} A) ≃ₗ[A] (∀ i, P_i i) :=
    (ModuleCat.biproductIsoPi P_i).toLinearEquiv
  let eM : (∀ i, F i) ≃ₗ[A] (⨁ F : ModuleCat.{u} A) :=
    (ModuleCat.biproductIsoPi F).symm.toLinearEquiv
  let g_pi : (∀ i, P_i i) →ₗ[A] (∀ i, F i) := LinearMap.pi fun i ↦ π_i i ∘ₗ LinearMap.proj i
  let g : (⨁ P_i : ModuleCat.{u} A) →ₗ[A] (⨁ F : ModuleCat.{u} A) :=
    (eM : (∀ i, F i) →ₗ[A] (⨁ F : ModuleCat.{u} A)) ∘ₗ g_pi ∘ₗ
      (eP : (⨁ P_i : ModuleCat.{u} A) →ₗ[A] (∀ i, P_i i))
  have hcov_g : IsProjectiveCover g := isProjectiveCover_of_equiv hcov_pi eP eM
  have hS : g.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hcov_g.surjective
  obtain ⟨e1⟩ := nonempty_iso_syzygy_of_isProjectiveCover_self hS hcov_g
  have hker_iso : LinearMap.ker g ≃ₗ[A] (∀ i, LinearMap.ker (π_i i)) :=
    { toFun := fun ⟨x, hx⟩ i ↦
        ⟨eP x i, by
          have := eM.injective (hx.trans eM.map_zero.symm)
          exact congrFun this i⟩
      invFun := fun y ↦
        ⟨eP.symm fun i ↦ (y i).val, by
          change eM (g_pi (eP (eP.symm fun i ↦ (y i).val))) = 0
          rw [eP.apply_symm_apply]
          have h0 : g_pi (fun i ↦ (y i).val) = 0 := by ext i; exact (y i).property
          rw [h0, eM.map_zero]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (eP.symm_apply_apply x)
      right_inv := fun y ↦ funext fun i ↦ Subtype.ext (congrFun (eP.apply_symm_apply _) i)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ ⟨_, _⟩ ↦ funext fun _ ↦ Subtype.ext (by simp) }
  let e2 : g.shortComplexKer.X₁ ≅ ⨁ fun i ↦ syzygy (F i) :=
    hker_iso.toModuleIso ≪≫ (ModuleCat.biproductIsoPi fun i ↦ syzygy (F i)).symm
  exact ⟨e1.symm ≪≫ e2⟩

/-- Syzygies commute with finite biproducts up to isomorphism. -/
theorem nonempty_iso_syzygy_biproduct {ι : Type*} [Finite ι] (F : ι → ModuleCat.{u} A) :
    Nonempty (syzygy (⨁ F) ≅ ⨁ fun i ↦ syzygy (F i)) := by
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let isoF : (⨁ fun k ↦ F (e k)) ≅ ⨁ F :=
    biproduct.whiskerEquiv e fun k ↦ Iso.refl (F (e k))
  let isoSy : (⨁ fun k ↦ syzygy (F (e k))) ≅ ⨁ fun i ↦ syzygy (F i) :=
    biproduct.whiskerEquiv e fun k ↦ Iso.refl (syzygy (F (e k)))
  obtain ⟨e1⟩ := nonempty_iso_syzygy_of_iso isoF.symm
  obtain ⟨e2⟩ := nonempty_iso_syzygy_biproduct_type0 fun k ↦ F (e k)
  exact ⟨e1 ≪≫ e2 ≪≫ isoSy⟩

private noncomputable def unitBiproductIso (X : ModuleCat.{u} A) :
    X ≅ ⨁ fun _ : Unit ↦ X where
  hom := biproduct.ι (fun _ : Unit ↦ X) ()
  inv := biproduct.π (fun _ : Unit ↦ X) ()
  hom_inv_id := by simp
  inv_hom_id := by apply biproduct.hom_ext'; intro ⟨⟩; simp

/-- Syzygies commute with binary biproducts up to isomorphism. -/
theorem nonempty_iso_syzygy_biprod (M N : ModuleCat.{u} A) :
    Nonempty (syzygy (M ⊞ N) ≅ syzygy M ⊞ syzygy N) := by
  let f : Unit → ModuleCat.{u} A := fun _ ↦ M
  let g : Unit → ModuleCat.{u} A := fun _ ↦ N
  let isoMN : (M ⊞ N) ≅ ⨁ Sum.elim f g :=
    biprod.mapIso (unitBiproductIso M) (unitBiproductIso N) ≪≫ (biproductSumIso f g).symm
  let Fsy : Unit ⊕ Unit → ModuleCat.{u} A := Sum.elim (fun _ ↦ syzygy M) (fun _ ↦ syzygy N)
  have hsum : ∀ x : Unit ⊕ Unit, syzygy (Sum.elim f g x) = Fsy x :=
    fun | .inl _ => rfl | .inr _ => rfl
  let isoSy1 : (⨁ fun x ↦ syzygy (Sum.elim f g x)) ≅ ⨁ Fsy :=
    biproduct.mapIso fun x ↦ eqToIso (hsum x)
  let isoSy2 : (⨁ Fsy) ≅ syzygy M ⊞ syzygy N :=
    biproductSumIso (fun _ : Unit ↦ syzygy M) (fun _ : Unit ↦ syzygy N) ≪≫
      biprod.mapIso (unitBiproductIso (syzygy M)).symm (unitBiproductIso (syzygy N)).symm
  obtain ⟨e1⟩ := nonempty_iso_syzygy_of_iso isoMN
  obtain ⟨e2⟩ := nonempty_iso_syzygy_biproduct (Sum.elim f g)
  exact ⟨e1 ≪≫ e2 ≪≫ isoSy1 ≪≫ isoSy2⟩

/-- Passing to the first syzygy preserves additive closures: if `M ∈ add V`, then
`syzygy M ∈ add (syzygy V)`. -/
theorem additiveClosure_syzygy_of_additiveClosure {V M : ModuleCat.{u} A}
    (hM : additiveClosure V M) : additiveClosure (syzygy V) (syzygy M) := by
  obtain ⟨n, ⟨r⟩⟩ := additiveClosure_iff.mp hM
  let B := ⨁ fun _ : Fin n ↦ V
  have hisoB : Nonempty (syzygy B ≅ ⨁ fun _ : Fin n ↦ syzygy V) :=
    nonempty_iso_syzygy_biproduct (fun _ : Fin n ↦ V)
  have hBadd : additiveClosure (syzygy V) (syzygy B) :=
    (additiveClosure (syzygy V)).prop_of_iso hisoB.some.symm (additiveClosure_biproduct n)
  let eBM := (retract_split r).some
  obtain ⟨eSy1⟩ := nonempty_iso_syzygy_of_iso eBM
  obtain ⟨eSy2⟩ := nonempty_iso_syzygy_biprod M (kernel r.r)
  let eSy : syzygy B ≅ syzygy M ⊞ syzygy (kernel r.r) := eSy1 ≪≫ eSy2
  let rSy : Retract (syzygy M) (syzygy B) :=
    { i := biprod.inl ≫ eSy.inv
      r := eSy.hom ≫ biprod.fst
      retract := by simp }
  exact (additiveClosure (syzygy V)).prop_of_retract rSy hBadd

/-- Iterated syzygies shift additively: `syzygyPow M (a + b) = syzygyPow (syzygyPow M b) a`. -/
theorem syzygyPow_add (M : ModuleCat.{u} A) (a b : ℕ) :
    syzygyPow M (a + b) = syzygyPow (syzygyPow M b) a := by
  induction a with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, ih]

end Syzygy

/-! ### 2. Nonprojective support cardinality -/

section NonprojectiveSupport

/-- The property of being a finitely generated, indecomposable, nonprojective left `A`-module. -/
def NonprojectiveIndec (A : Type u) [Ring A] : ObjectProperty (ModuleCat.{u} A) :=
  fun U ↦ Module.Finite A U ∧ Indecomposable U ∧ ¬ Projective U

variable {A : Type u} [Ring A]

/-- Equivalence characterization of `PaperLib.ModuleCat.NonprojectiveIndec`. -/
@[grind =]
theorem nonprojectiveIndec_iff (U : ModuleCat.{u} A) :
    NonprojectiveIndec A U ↔ Module.Finite A U ∧ Indecomposable U ∧ ¬ Projective U :=
  Iff.rfl

/-- A module satisfying `NonprojectiveIndec A U` is finitely generated. -/
theorem NonprojectiveIndec.finite {U : ModuleCat.{u} A} (hU : NonprojectiveIndec A U) :
    Module.Finite A U :=
  hU.1

/-- A module satisfying `NonprojectiveIndec A U` is indecomposable. -/
theorem NonprojectiveIndec.indecomposable {U : ModuleCat.{u} A} (hU : NonprojectiveIndec A U) :
    Indecomposable U :=
  hU.2.1

/-- A module satisfying `NonprojectiveIndec A U` is not projective. -/
theorem NonprojectiveIndec.not_projective {U : ModuleCat.{u} A} (hU : NonprojectiveIndec A U) :
    ¬ Projective U :=
  hU.2.2

/-- The **nonprojective support cardinality** `t(V)` of `V : ModuleCat.{u} A`, counting the
isomorphism classes of finitely generated nonprojective indecomposable modules in `add V`. -/
def nonprojectiveSupportCard (V : ModuleCat.{u} A) : ℕ :=
  Nat.card { x : Skeleton (NonprojectiveIndec A).FullSubcategory //
    additiveClosure V ((fromSkeleton _).obj x).obj }

/-- Unfolding lemma for `PaperLib.ModuleCat.nonprojectiveSupportCard`. -/
theorem nonprojectiveSupportCard_def (V : ModuleCat.{u} A) :
    nonprojectiveSupportCard V =
      Nat.card { x : Skeleton (NonprojectiveIndec A).FullSubcategory //
        additiveClosure V ((fromSkeleton _).obj x).obj } := by
  rw [nonprojectiveSupportCard]

private theorem additiveClosure_congr_left {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {V W : C} (e : V ≅ W) :
    additiveClosure V = additiveClosure W := by
  refine le_antisymm ?_ ?_
  · exact additiveClosure_le_iff.mpr
      ((additiveClosure W).prop_of_iso e.symm (additiveClosure_self W))
  · exact additiveClosure_le_iff.mpr
      ((additiveClosure V).prop_of_iso e (additiveClosure_self V))

/-- Nonprojective support cardinality is invariant under module isomorphism. -/
theorem nonprojectiveSupportCard_congr {V W : ModuleCat.{u} A} (e : V ≅ W) :
    nonprojectiveSupportCard V = nonprojectiveSupportCard W := by
  simp only [nonprojectiveSupportCard_def, additiveClosure_congr_left e]

private theorem retract_biproduct_indecomposable [IsArtinianRing A]
    {U : ModuleCat.{u} A} (hU : Indecomposable U) {κ : Type} [Finite κ]
    {P : κ → ModuleCat.{u} A} (hP : ∀ j, Module.Finite A (P j) ∧ Indecomposable (P j))
    (r : Retract U (⨁ P)) : ∃ j : κ, Nonempty (U ≅ P j) := by
  let _ := Fintype.ofFinite κ
  let B := ⨁ P
  have hBfin : Module.Finite A B := moduleCat_finite_biproduct P fun j ↦ (hP j).1
  have hKfin : IsFiniteLength A B := isFiniteLength_of_finite A B
  have : IsNoetherian A B := (isFiniteLength_iff_isNoetherian_isArtinian.mp hKfin).1
  have : IsArtinian A B := (isFiniteLength_iff_isNoetherian_isArtinian.mp hKfin).2
  let K := kernel r.r
  obtain ⟨eBK⟩ := retract_split r
  have hK_art : IsArtinian A K := isArtinian_of_injective (kernel.ι r.r).hom
    ((ModuleCat.mono_iff_injective (kernel.ι r.r)).mp inferInstance)
  obtain ⟨m, Q, hQind, ⟨eK⟩⟩ := exists_indecomposable_iso_biproduct K
  let G : Option (Fin m) → ModuleCat.{u} A
    | none => U
    | some i => Q i
  have hGind : ∀ o, Indecomposable (G o) := fun | none => hU | some i => hQind i
  let eUK : (⨁ G) ≅ U ⊞ K :=
    biproductOptionIso G ≪≫ biprod.mapIso (Iso.refl U) eK.symm
  obtain ⟨e, he⟩ := exists_equiv_iso_of_iso_biproduct (eBK ≪≫ eUK.symm) (Iso.refl B) hGind
    fun j ↦ (hP j).2
  exact ⟨e none, he none⟩

/-- Over a left Artinian ring, adjoining a finitely generated projective module preserves
`nonprojectiveSupportCard`. -/
theorem nonprojectiveSupportCard_biprod_of_projective [IsArtinianRing A]
    (V P : ModuleCat.{u} A) [Module.Finite A V] [Module.Finite A P] [Projective P] :
    nonprojectiveSupportCard (V ⊞ P) = nonprojectiveSupportCard V := by
  have hiff : ∀ U : ModuleCat.{u} A, NonprojectiveIndec A U →
      (additiveClosure (V ⊞ P) U ↔ additiveClosure V U) := by
    intro U hU
    refine ⟨fun hVP ↦ ?_, fun hV ↦ ?_⟩
    · have : IsArtinian A V :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite A V)).2
      have : IsArtinian A P :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite A P)).2
      obtain ⟨nV, RV, hRVind, ⟨eV⟩⟩ := exists_indecomposable_iso_biproduct V
      obtain ⟨nP, RP, hRPind, ⟨eP⟩⟩ := exists_indecomposable_iso_biproduct P
      have hRVfin (i : Fin nV) : Module.Finite A (RV i) := by
        have : IsSplitEpi (eV.hom ≫ biproduct.π RV i) :=
          ⟨⟨biproduct.ι RV i ≫ eV.inv, by simp⟩⟩
        exact Module.Finite.of_surjective (eV.hom ≫ biproduct.π RV i).hom
          ((ModuleCat.epi_iff_surjective _).mp inferInstance)
      have hRPproj (j : Fin nP) : Projective (RP j) :=
        Retract.projective ⟨biproduct.ι RP j ≫ eP.inv, eP.hom ≫ biproduct.π RP j, by simp⟩
      obtain ⟨k, ⟨rk⟩⟩ := additiveClosure_iff.mp hVP
      let fam : Fin k × (Fin nV ⊕ Fin nP) → ModuleCat.{u} A := fun p ↦ Sum.elim RV RP p.2
      have hfam_ind : ∀ x : Fin k × (Fin nV ⊕ Fin nP),
          Module.Finite A (fam x) ∧ Indecomposable (fam x) := by
        rintro ⟨_, i | j⟩
        · exact ⟨hRVfin i, hRVind i⟩
        · have : IsSplitEpi (eP.hom ≫ biproduct.π RP j) :=
            ⟨⟨biproduct.ι RP j ≫ eP.inv, by simp⟩⟩
          exact ⟨Module.Finite.of_surjective (eP.hom ≫ biproduct.π RP j).hom
            ((ModuleCat.epi_iff_surjective _).mp inferInstance), hRPind j⟩
      let eVP_sum : (V ⊞ P) ≅ ⨁ Sum.elim RV RP :=
        biprod.mapIso eV eP ≪≫ (biproductSumIso RV RP).symm
      let iso_k : (⨁ fun _ : Fin k ↦ V ⊞ P) ≅ ⨁ fam :=
        (biproduct.mapIso fun _ ↦ eVP_sum) ≪≫ (biproductProdIso fam).symm
      obtain ⟨⟨_, s⟩, ⟨eU⟩⟩ :=
        retract_biproduct_indecomposable hU.2.1 hfam_ind (rk.trans iso_k.retract)
      cases s with
      | inl i =>
        dsimp [fam] at eU
        exact (additiveClosure V).prop_of_iso eU.symm
          ((additiveClosure V).prop_of_retract
            ⟨biproduct.ι RV i ≫ eV.inv, eV.hom ≫ biproduct.π RV i, by simp⟩
            (additiveClosure_self V))
      | inr j =>
        exfalso
        dsimp [fam] at eU
        exact hU.2.2 (Projective.of_iso eU.symm (hRPproj j))
    · exact (additiveClosure_le_iff.mpr
        ((additiveClosure (V ⊞ P)).prop_of_retract ⟨biprod.inl, biprod.fst, by simp⟩
          (additiveClosure_self (V ⊞ P)))) U hV
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  exact hiff ((fromSkeleton _).obj x).obj ((fromSkeleton _).obj x).property

/-- Over a left Artinian ring, every finitely generated module `V` has finitely many isomorphism
classes of nonprojective indecomposable summands in `add V`, and any `M ∈ add V` decomposes as a
finite projective module direct sum with multiplicities of these basic nonprojective summands. -/
theorem exists_basic_nonprojective_decomposition [IsArtinianRing A]
    (V : ModuleCat.{u} A) [Module.Finite A V] :
    ∃ (U : Fin (nonprojectiveSupportCard V) → ModuleCat.{u} A),
      (∀ α, Module.Finite A (U α) ∧ Indecomposable (U α) ∧ ¬ Projective (U α)) ∧
      Pairwise (fun α β ↦ ¬ Nonempty (U α ≅ U β)) ∧
      (∀ α, additiveClosure V (U α)) ∧
      ∀ M : ModuleCat.{u} A, additiveClosure V M →
        ∃ (P : ModuleCat.{u} A) (m : Fin (nonprojectiveSupportCard V) → ℕ),
          Module.Finite A P ∧ Projective P ∧
            Nonempty (M ≅ P ⊞ ⨁ fun α ↦ ⨁ fun _ : Fin (m α) ↦ U α) := by
  classical
  have : IsArtinian A V :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite A V)).2
  obtain ⟨nV, RV, hRVind, ⟨eV⟩⟩ := exists_indecomposable_iso_biproduct V
  have hRVfin (i : Fin nV) : Module.Finite A (RV i) := by
    have : IsSplitEpi (eV.hom ≫ biproduct.π RV i) := ⟨⟨biproduct.ι RV i ≫ eV.inv, by simp⟩⟩
    exact Module.Finite.of_surjective (eV.hom ≫ biproduct.π RV i).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let S := { x : Skeleton (NonprojectiveIndec A).FullSubcategory //
    additiveClosure V ((fromSkeleton _).obj x).obj }
  have hS_inj : ∀ x : S, ∃ i : Fin nV, Nonempty (((fromSkeleton _).obj x.val).obj ≅ RV i) := by
    intro x
    obtain ⟨k, ⟨rk⟩⟩ := additiveClosure_iff.mp x.property
    let fam : Fin k × Fin nV → ModuleCat.{u} A := fun p ↦ RV p.2
    let iso_k : (⨁ fun _ : Fin k ↦ V) ≅ ⨁ fam :=
      (biproduct.mapIso fun _ ↦ eV) ≪≫ (biproductProdIso fam).symm
    obtain ⟨⟨_, i⟩, hi⟩ := retract_biproduct_indecomposable
      ((fromSkeleton _).obj x.val).property.2.1 (fun p : Fin k × Fin nV ↦ ⟨hRVfin p.2, hRVind p.2⟩)
      (rk.trans iso_k.retract)
    exact ⟨i, hi⟩
  choose g hg using hS_inj
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have hiso : Nonempty (((fromSkeleton _).obj x.val).obj ≅ ((fromSkeleton _).obj y.val).obj) :=
      ⟨(hg x).some ≪≫ eqToIso (congrArg RV hxy) ≪≫ (hg y).some.symm⟩
    exact skeleton_skeletal _
      ⟨(fromSkeleton _).preimageIso ((NonprojectiveIndec A).fullyFaithfulι.preimageIso hiso.some)⟩
  have hS_fin : Finite S := Finite.of_injective g hg_inj
  let _ := Fintype.ofFinite S
  have hcard : Fintype.card S = nonprojectiveSupportCard V := by
    rw [nonprojectiveSupportCard_def, Nat.card_eq_fintype_card]
  let equivFin : Fin (nonprojectiveSupportCard V) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let U : Fin (nonprojectiveSupportCard V) → ModuleCat.{u} A :=
    fun α ↦ ((fromSkeleton _).obj (equivFin α).val).obj
  refine ⟨U, fun α ↦ ((fromSkeleton _).obj (equivFin α).val).property, fun α β hab ⟨e⟩ ↦ ?_,
    fun α ↦ (equivFin α).property, fun M hM ↦ ?_⟩
  · apply hab
    apply equivFin.injective
    apply Subtype.ext
    exact skeleton_skeletal _
      ⟨(fromSkeleton _).preimageIso ((NonprojectiveIndec A).fullyFaithfulι.preimageIso e)⟩
  · have hMfin : Module.Finite A M := by
      obtain ⟨k, ⟨rk⟩⟩ := additiveClosure_iff.mp hM
      let B : ModuleCat.{u} A := ⨁ fun _ : Fin k ↦ V
      have : Module.Finite A B := moduleCat_finite_biproduct (fun _ ↦ V) (fun _ ↦ inferInstance)
      have : IsSplitEpi rk.r := ⟨⟨rk.i, rk.retract⟩⟩
      exact Module.Finite.of_surjective rk.r.hom
        ((ModuleCat.epi_iff_surjective rk.r).mp inferInstance)
    have : IsArtinian A M :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite A M)).2
    obtain ⟨nM, RM, hRMind, ⟨eM⟩⟩ := exists_indecomposable_iso_biproduct M
    have hRMfin (i : Fin nM) : Module.Finite A (RM i) := by
      have : IsSplitEpi (eM.hom ≫ biproduct.π RM i) := ⟨⟨biproduct.ι RM i ≫ eM.inv, by simp⟩⟩
      exact Module.Finite.of_surjective (eM.hom ≫ biproduct.π RM i).hom
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    have hRM_add (i : Fin nM) : additiveClosure V (RM i) :=
      (additiveClosure V).prop_of_retract
        ⟨biproduct.ι RM i ≫ eM.inv, eM.hom ≫ biproduct.π RM i, by simp⟩ hM
    let isProj (i : Fin nM) : Prop := Projective (RM i)
    let P := ⨁ fun i : { i : Fin nM // isProj i } ↦ RM i.val
    have hPfin : Module.Finite A P :=
      moduleCat_finite_biproduct _ fun i ↦ hRMfin i.val
    have hPproj : Projective P := projective_biproduct _ fun i ↦ i.property
    have hNP (i : { i : Fin nM // ¬ isProj i }) :
        ∃ α : Fin (nonprojectiveSupportCard V), Nonempty (RM i.val ≅ U α) := by
      let Y : (NonprojectiveIndec A).FullSubcategory :=
        ⟨RM i.val, hRMfin i.val, hRMind i.val, i.property⟩
      let y : S := ⟨toSkeleton Y, (additiveClosure V).prop_of_iso
        ((NonprojectiveIndec A).ι.mapIso (fromSkeletonToSkeletonIso Y).symm) (hRM_add i.val)⟩
      refine ⟨equivFin.symm y, ⟨((NonprojectiveIndec A).ι.mapIso
        (fromSkeletonToSkeletonIso Y)).symm.trans ?_⟩⟩
      change ((fromSkeleton _).obj (toSkeleton Y)).obj ≅ U (equivFin.symm y)
      simp only [U, equivFin.apply_symm_apply, y]
      exact Iso.refl _
    choose idx hidx using hNP
    let m (α : Fin (nonprojectiveSupportCard V)) : ℕ :=
      Nat.card { i : { i : Fin nM // ¬ isProj i } // idx i = α }
    have hfin_np (α : Fin (nonprojectiveSupportCard V)) :
        { i : { i : Fin nM // ¬ isProj i } // idx i = α } ≃ Fin (m α) :=
      Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
    let eSum : Fin nM ≃ { i : Fin nM // isProj i } ⊕ { i : Fin nM // ¬ isProj i } :=
      (Equiv.sumCompl isProj).symm
    let eFib :
        { i : Fin nM // ¬ isProj i } ≃ Σ α, { i : { i : Fin nM // ¬ isProj i } // idx i = α } :=
      (Equiv.sigmaFiberEquiv idx).symm
    let eFibFin : { i : Fin nM // ¬ isProj i } ≃
        Σ α : Fin (nonprojectiveSupportCard V), Fin (m α) :=
      eFib.trans (Equiv.sigmaCongrRight hfin_np)
    let equivIdx : Fin nM ≃ { i : Fin nM // isProj i } ⊕
        (Σ α : Fin (nonprojectiveSupportCard V), Fin (m α)) :=
      eSum.trans (Equiv.sumCongr (Equiv.refl _) eFibFin)
    let rhsFam : { i : Fin nM // isProj i } ⊕
        (Σ α : Fin (nonprojectiveSupportCard V), Fin (m α)) → ModuleCat.{u} A :=
      Sum.elim (fun i ↦ RM i.val) (fun p ↦ U p.1)
    have hwhisker : ∀ x : { i : Fin nM // isProj i } ⊕
        (Σ α : Fin (nonprojectiveSupportCard V), Fin (m α)),
        Nonempty (RM (equivIdx.symm x) ≅ rhsFam x) := by
      rintro (i | ⟨α, k⟩)
      · have heq : equivIdx.symm (.inl i) = i.val := by
          simp [equivIdx, eSum]
        rw [heq]
        exact ⟨Iso.refl _⟩
      · have heq : equivIdx.symm (.inr ⟨α, k⟩) = ((hfin_np α).symm k).val.val := by
          dsimp [equivIdx, eSum, eFibFin, eFib]
          simp only [Equiv.sigmaFiberEquiv]
          rfl
        rw [heq]
        have hidx_eq : idx ((hfin_np α).symm k).val = α := ((hfin_np α).symm k).property
        exact ⟨(hidx ((hfin_np α).symm k).val).some ≪≫ eqToIso (by simp [rhsFam, hidx_eq])⟩
    let iso1 : (⨁ RM) ≅ ⨁ rhsFam :=
      (biproduct.whiskerEquiv equivIdx.symm fun x ↦ (hwhisker x).some).symm
    let iso2 : (⨁ rhsFam) ≅ P ⊞ ⨁ fun p : Σ α, Fin (m α) ↦ U p.1 :=
      biproductSumIso (fun i : { i : Fin nM // isProj i } ↦ RM i.val)
        (fun p : Σ α, Fin (m α) ↦ U p.1)
    let iso3 : (⨁ fun p : Σ α, Fin (m α) ↦ U p.1) ≅
        ⨁ fun α ↦ ⨁ fun _ : Fin (m α) ↦ U α :=
      biproductSigmaIso fun p : Σ α, Fin (m α) ↦ U p.1
    exact ⟨P, m, hPfin, hPproj, ⟨eM ≪≫ iso1 ≪≫ iso2 ≪≫ biprod.mapIso (Iso.refl P) iso3⟩⟩

end NonprojectiveSupport

end ModuleCat

/-! ### 3. Igusa–Todorov witnesses and algebras -/

namespace Algebra

section IgusaTodorov

variable (A : Type u) [Ring A] [IsSemiprimaryRing A]

/-- A finitely generated left `A`-module `V` is an **`n`-Igusa–Todorov witness** for `A` if every
`n`-th syzygy `syzygyPow Y n` of a finitely generated module `Y` fits into a short exact sequence
`0 ⟶ V₁ ⟶ V₀ ⟶ syzygyPow Y n ⟶ 0` with `V₁, V₀ ∈ TauCeti.additiveClosure V`. -/
def IsIgusaTodorovWitness (n : ℕ) (V : ModuleCat.{u} A) : Prop :=
  Module.Finite A V ∧ ∀ Y : ModuleCat.{u} A, Module.Finite A Y →
    ∃ S : ShortComplex (ModuleCat.{u} A),
      S.ShortExact ∧ Nonempty (S.X₃ ≅ ModuleCat.syzygyPow Y n) ∧
        additiveClosure V S.X₁ ∧ additiveClosure V S.X₂

/-- Equivalence characterization of `PaperLib.Algebra.IsIgusaTodorovWitness`. -/
@[grind =]
theorem isIgusaTodorovWitness_iff (n : ℕ) (V : ModuleCat.{u} A) :
    IsIgusaTodorovWitness A n V ↔
      Module.Finite A V ∧ ∀ Y : ModuleCat.{u} A, Module.Finite A Y →
        ∃ S : ShortComplex (ModuleCat.{u} A),
          S.ShortExact ∧ Nonempty (S.X₃ ≅ ModuleCat.syzygyPow Y n) ∧
            additiveClosure V S.X₁ ∧ additiveClosure V S.X₂ :=
  Iff.rfl

/-- `A` is **`n`-Igusa–Todorov** if it admits an `n`-Igusa–Todorov witness. -/
def IsNIgusaTodorov (n : ℕ) : Prop :=
  ∃ V : ModuleCat.{u} A, IsIgusaTodorovWitness A n V

/-- Equivalence characterization of `PaperLib.Algebra.IsNIgusaTodorov`. -/
@[grind =]
theorem isNIgusaTodorov_iff (n : ℕ) :
    IsNIgusaTodorov A n ↔
      ∃ V : ModuleCat.{u} A, IsIgusaTodorovWitness A n V :=
  Iff.rfl

/-- `A` is an **Igusa–Todorov algebra** if it is `n`-Igusa–Todorov for some `n : ℕ`. -/
def IsIgusaTodorov : Prop :=
  ∃ n : ℕ, IsNIgusaTodorov A n

/-- Equivalence characterization of `PaperLib.Algebra.IsIgusaTodorov`. -/
@[grind =]
theorem isIgusaTodorov_iff :
    IsIgusaTodorov A ↔
      ∃ n : ℕ, IsNIgusaTodorov A n :=
  Iff.rfl

variable {A}

/-- An `n`-Igusa–Todorov witness `V` is finitely generated. -/
theorem IsIgusaTodorovWitness.finite {n : ℕ} {V : ModuleCat.{u} A}
    (hV : IsIgusaTodorovWitness A n V) : Module.Finite A V :=
  hV.1

/-- An `n`-Igusa–Todorov witness provides a short exact presentation of `syzygyPow Y n` in
`TauCeti.additiveClosure V` for every finitely generated module `Y`. -/
theorem IsIgusaTodorovWitness.exists_shortComplex {n : ℕ} {V : ModuleCat.{u} A}
    (hV : IsIgusaTodorovWitness A n V) {Y : ModuleCat.{u} A} (hY : Module.Finite A Y) :
    ∃ S : ShortComplex (ModuleCat.{u} A),
      S.ShortExact ∧ Nonempty (S.X₃ ≅ ModuleCat.syzygyPow Y n) ∧
        additiveClosure V S.X₁ ∧ additiveClosure V S.X₂ :=
  hV.2 Y hY

/-- Adjoining `ModuleCat.of A A` preserves the `n`-Igusa–Todorov witness property. -/
theorem IsIgusaTodorovWitness.biprod_self {n : ℕ} {V : ModuleCat.{u} A}
    (hV : IsIgusaTodorovWitness A n V) :
    IsIgusaTodorovWitness A n (V ⊞ ModuleCat.of A A) := by
  have hVfin : Module.Finite A V := hV.1
  have hAfin : Module.Finite A (ModuleCat.of A A) := Module.Finite.self A
  have hprod : Module.Finite A (↥V × ↥(ModuleCat.of A A)) := inferInstance
  have hfin : Module.Finite A (V ⊞ ModuleCat.of A A : ModuleCat.{u} A) :=
    Module.Finite.equiv ((ModuleCat.biprodIsoProd V (ModuleCat.of A A)).toLinearEquiv.symm)
  have hle : additiveClosure V ≤ additiveClosure (V ⊞ ModuleCat.of A A) :=
    additiveClosure_le_iff.mpr
      ((additiveClosure _).prop_of_retract ⟨biprod.inl, biprod.fst, by simp⟩
        (additiveClosure_self _))
  refine ⟨hfin, fun Y hY ↦ ?_⟩
  obtain ⟨S, hS, he, h1, h2⟩ := hV.2 Y hY
  exact ⟨S, hS, he, hle _ h1, hle _ h2⟩

/-- Any `n`-Igusa–Todorov witness is also an `m`-Igusa–Todorov witness for `n ≤ m`. -/
theorem IsIgusaTodorovWitness.mono_nat [IsNoetherianRing A]
    {n m : ℕ} (hnm : n ≤ m) {V : ModuleCat.{u} A}
    (hV : IsIgusaTodorovWitness A n V) :
    IsIgusaTodorovWitness A m V := by
  refine ⟨hV.1, fun Y hY ↦ ?_⟩
  obtain ⟨S, hS, he, h1, h2⟩ :=
    hV.2 (ModuleCat.syzygyPow Y (m - n)) (ModuleCat.finite_syzygyPow Y (m - n))
  refine ⟨S, hS, ⟨he.some ≪≫ eqToIso ?_⟩, h1, h2⟩
  rw [← ModuleCat.syzygyPow_add, Nat.add_sub_cancel' hnm]

end IgusaTodorov

end Algebra

namespace ModuleCat

/-! ### 4. Left orthogonal and the Auslander–Reiten conjecture -/

section AuslanderReitenConjecture

variable {A : Type u} [Ring A]

/-- The **left orthogonal** `${}^\perp A$`: `M : ModuleCat.{u} A` satisfies `Ext^i_A(M, A) = 0`
for every `i > 0`. -/
def IsLeftOrthogonalToSelf (M : ModuleCat.{u} A) : Prop :=
  ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M (ModuleCat.of A A) i)

/-- Equivalence characterization of `PaperLib.ModuleCat.IsLeftOrthogonalToSelf`. -/
@[grind =]
theorem isLeftOrthogonalToSelf_iff (M : ModuleCat.{u} A) :
    IsLeftOrthogonalToSelf M ↔
      ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M (ModuleCat.of A A) i) :=
  Iff.rfl

/-- Extract positive-degree `Ext` vanishing from `IsLeftOrthogonalToSelf`. -/
theorem IsLeftOrthogonalToSelf.ext_subsingleton {M : ModuleCat.{u} A}
    (hM : IsLeftOrthogonalToSelf M) {i : ℕ} (hi : 0 < i) :
    Subsingleton (Abelian.Ext M (ModuleCat.of A A) i) :=
  hM i hi

/-- A left `A`-module `M : ModuleCat.{u} A` is **self-orthogonal** if `Ext^i_A(M, M) = 0` for
every `i > 0`. -/
def IsSelfOrthogonal (M : ModuleCat.{u} A) : Prop :=
  ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)

/-- Equivalence characterization of `PaperLib.ModuleCat.IsSelfOrthogonal`. -/
@[grind =]
theorem isSelfOrthogonal_iff (M : ModuleCat.{u} A) :
    IsSelfOrthogonal M ↔
      ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i) :=
  Iff.rfl

/-- Extract positive-degree self-`Ext` vanishing from `IsSelfOrthogonal`. -/
theorem IsSelfOrthogonal.ext_subsingleton {M : ModuleCat.{u} A}
    (hM : IsSelfOrthogonal M) {i : ℕ} (hi : 0 < i) :
    Subsingleton (Abelian.Ext M M i) :=
  hM i hi

/-- A left `A`-module `M : ModuleCat.{u} A` is a **generator** if the regular module
`ModuleCat.of A A` belongs to `TauCeti.additiveClosure M`. -/
def IsGenerator (M : ModuleCat.{u} A) : Prop :=
  additiveClosure M (ModuleCat.of A A)

/-- Equivalence characterization of `PaperLib.ModuleCat.IsGenerator`. -/
@[grind =]
theorem isGenerator_iff (M : ModuleCat.{u} A) :
    IsGenerator M ↔ additiveClosure M (ModuleCat.of A A) :=
  Iff.rfl

/-- A left `A`-module `M` is a generator if and only if every finitely generated projective left
`A`-module belongs to `TauCeti.additiveClosure M`. -/
theorem isGenerator_iff_forall_projective (M : ModuleCat.{u} A) :
    IsGenerator M ↔
      ∀ P : ModuleCat.{u} A, Module.Finite A P → Projective P → additiveClosure M P := by
  constructor
  · intro hM P hPfin hPproj
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A P
    let p : (⨁ fun _ : Fin n ↦ ModuleCat.of A A) ⟶ P :=
      (ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of A A).hom ≫ ModuleCat.ofHom f
    have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
    have : Epi p := epi_comp _ _
    have hPA : additiveClosure (ModuleCat.of A A) P :=
      additiveClosure_iff.mpr ⟨n, ⟨⟨Projective.factorThru (𝟙 P) p, p, by simp⟩⟩⟩
    exact (additiveClosure_le_iff.mpr ((isGenerator_iff M).mp hM)) P hPA
  · intro h
    have : Projective (ModuleCat.of A A) :=
      ModuleCat.projective_of_free (Module.Basis.singleton Unit A)
    exact (isGenerator_iff M).mpr (h (ModuleCat.of A A) (Module.Finite.self A) this)

end AuslanderReitenConjecture

end ModuleCat

namespace Algebra

variable (A : Type u) [Ring A]

/-- The **Auslander–Reiten conjecture** for a ring `A`: every finitely generated left `A`-module
`M` satisfying `Ext^i_A(M, M ⊞ A) = 0` for all `i > 0` is projective. -/
def AuslanderReitenConjectureFor : Prop :=
  ∀ M : ModuleCat.{u} A, Module.Finite A M →
    (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M (M ⊞ ModuleCat.of A A) i)) → Projective M

/-- Equivalence characterization of `PaperLib.Algebra.AuslanderReitenConjectureFor`. -/
@[grind =]
theorem auslanderReitenConjectureFor_iff :
    AuslanderReitenConjectureFor A ↔
      ∀ M : ModuleCat.{u} A, Module.Finite A M →
        (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M (M ⊞ ModuleCat.of A A) i)) →
          Projective M :=
  Iff.rfl

/-- The Auslander–Reiten conjecture for `A` holds if and only if every finitely generated
self-orthogonal module in `${}^\perp A$` is projective. -/
theorem auslanderReitenConjectureFor_iff_leftOrthogonal :
    AuslanderReitenConjectureFor A ↔
      ∀ M : ModuleCat.{u} A, Module.Finite A M → ModuleCat.IsLeftOrthogonalToSelf M →
        (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) → Projective M := by
  constructor
  · intro hARC M hM hPerp hSelf
    refine hARC M hM fun i hi ↦ ?_
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have h1 : x.comp (Abelian.Ext.mk₀ biprod.fst) (add_zero i) = 0 :=
      (hSelf i hi).elim _ _
    have h2 : x.comp (Abelian.Ext.mk₀ biprod.snd) (add_zero i) = 0 :=
      (hPerp i hi).elim _ _
    calc
      x = x.comp (Abelian.Ext.mk₀ (𝟙 (M ⊞ ModuleCat.of A A))) (add_zero i) :=
        (Abelian.Ext.comp_mk₀_id x).symm
      _ = x.comp (Abelian.Ext.mk₀ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr))
          (add_zero i) := by
        rw [← biprod.total]
      _ = (x.comp (Abelian.Ext.mk₀ biprod.fst) (add_zero i)).comp
            (Abelian.Ext.mk₀ biprod.inl) (add_zero i) +
          (x.comp (Abelian.Ext.mk₀ biprod.snd) (add_zero i)).comp
            (Abelian.Ext.mk₀ biprod.inr) (add_zero i) := by
        rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, ← Abelian.Ext.mk₀_comp_mk₀,
          ← Abelian.Ext.mk₀_comp_mk₀,
          Abelian.Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i),
          Abelian.Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i)]
      _ = 0 := by simp [h1, h2]
  · intro h M hM hBoth
    refine h M hM (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      have hx : x.comp (Abelian.Ext.mk₀ (biprod.inr : ModuleCat.of A A ⟶ M ⊞ ModuleCat.of A A))
          (add_zero i) = 0 := (hBoth i hi).elim _ _
      calc
        x = x.comp (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A A))) (add_zero i) :=
          (Abelian.Ext.comp_mk₀_id x).symm
        _ = (x.comp (Abelian.Ext.mk₀ biprod.inr) (add_zero i)).comp
            (Abelian.Ext.mk₀ biprod.snd) (add_zero i) := by
          rw [← biprod.inr_snd, ← Abelian.Ext.mk₀_comp_mk₀,
            Abelian.Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i)]
        _ = 0 := by rw [hx, Abelian.Ext.zero_comp]
    · refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      have hx : x.comp (Abelian.Ext.mk₀ (biprod.inl : M ⟶ M ⊞ ModuleCat.of A A))
          (add_zero i) = 0 := (hBoth i hi).elim _ _
      calc
        x = x.comp (Abelian.Ext.mk₀ (𝟙 M)) (add_zero i) :=
          (Abelian.Ext.comp_mk₀_id x).symm
        _ = (x.comp (Abelian.Ext.mk₀ biprod.inl) (add_zero i)).comp
            (Abelian.Ext.mk₀ biprod.fst) (add_zero i) := by
          rw [← biprod.inl_fst, ← Abelian.Ext.mk₀_comp_mk₀,
            Abelian.Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i)]
        _ = 0 := by rw [hx, Abelian.Ext.zero_comp]

/-- The Auslander–Reiten conjecture for `A` holds if and only if every finitely generated
self-orthogonal generator is projective. -/
theorem auslanderReitenConjectureFor_iff_selfOrthogonal_generator :
    AuslanderReitenConjectureFor A ↔
      ∀ G : ModuleCat.{u} A, Module.Finite A G → ModuleCat.IsSelfOrthogonal G →
        ModuleCat.IsGenerator G → Projective G := by
  constructor
  · intro hARC G hGfin hGself hGgen
    refine (auslanderReitenConjectureFor_iff_leftOrthogonal A).mp hARC G hGfin
      ((ModuleCat.isLeftOrthogonalToSelf_iff G).mpr fun i hi ↦ ?_)
      ((ModuleCat.isSelfOrthogonal_iff G).mp hGself)
    obtain ⟨r, ⟨ret⟩⟩ := additiveClosure_iff.mp ((ModuleCat.isGenerator_iff G).mp hGgen)
    let B : ModuleCat.{u} A := ⨁ fun _ : Fin r ↦ G
    have hGG : Subsingleton (Abelian.Ext G G i) :=
      (ModuleCat.isSelfOrthogonal_iff G).mp hGself i hi
    have hGB : Subsingleton (Abelian.Ext G B i) :=
      (Abelian.Ext.addEquivBiproduct G
        (biproduct.isBilimit fun _ : Fin r ↦ G) i).injective.subsingleton
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hx : x.comp (Abelian.Ext.mk₀ ret.i) (add_zero i) = 0 := hGB.elim _ _
    calc
      x = x.comp (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A A))) (add_zero i) :=
        (Abelian.Ext.comp_mk₀_id x).symm
      _ = (x.comp (Abelian.Ext.mk₀ ret.i) (add_zero i)).comp
            (Abelian.Ext.mk₀ ret.r) (add_zero i) := by
        rw [← ret.retract, ← Abelian.Ext.mk₀_comp_mk₀,
          Abelian.Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i)]
      _ = 0 := by rw [hx, Abelian.Ext.zero_comp]
  · intro h
    refine (auslanderReitenConjectureFor_iff A).mpr fun M hMfin hBoth ↦ ?_
    let G : ModuleCat.{u} A := M ⊞ ModuleCat.of A A
    have hAfin : Module.Finite A (ModuleCat.of A A) := Module.Finite.self A
    have hGfin : Module.Finite A G :=
      Module.Finite.equiv (ModuleCat.biprodIsoProd M (ModuleCat.of A A)).toLinearEquiv.symm
    have hGgen : ModuleCat.IsGenerator G :=
      (ModuleCat.isGenerator_iff G).mpr
        ((additiveClosure G).prop_of_retract ⟨biprod.inr, biprod.snd, by simp⟩
          (additiveClosure_self G))
    have hGself : ModuleCat.IsSelfOrthogonal G :=
      (ModuleCat.isSelfOrthogonal_iff G).mpr fun i hi ↦ by
      have hMG : Subsingleton (Abelian.Ext M G i) := hBoth i hi
      have hAproj : Projective (ModuleCat.of A A) :=
        ModuleCat.projective_of_free (Module.Basis.singleton Unit A)
      rcases Nat.exists_eq_succ_of_ne_zero hi.ne' with ⟨k, rfl⟩
      have hAG : Subsingleton (Abelian.Ext (ModuleCat.of A A) G (k + 1)) :=
        Abelian.Ext.subsingleton_of_projective (ModuleCat.of A A) G k
      exact (Abelian.Ext.biprodAddEquiv (X₁ := M) (X₂ := ModuleCat.of A A) (Y := G)
        (n := k + 1)).injective.subsingleton
    have hGproj : Projective G := h G hGfin hGself hGgen
    exact (⟨biprod.inl, biprod.fst, by simp⟩ : Retract M G).projective

/-- The global **Auslander–Reiten conjecture**: every Artin `R`-algebra satisfies
`PaperLib.Algebra.AuslanderReitenConjectureFor A`. -/
def AuslanderReitenConjecture : Prop :=
  ∀ (R : Type v) [CommRing R] [IsArtinianRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A], AuslanderReitenConjectureFor A

/-- Equivalence characterization of `PaperLib.Algebra.AuslanderReitenConjecture`. -/
@[grind =]
theorem auslanderReitenConjecture_iff :
    AuslanderReitenConjecture.{v, u} ↔
      ∀ (R : Type v) [CommRing R] [IsArtinianRing R] (A : Type u) [Ring A] [Algebra R A]
        [Module.Finite R A], AuslanderReitenConjectureFor A :=
  Iff.rfl

end Algebra

end PaperLib
