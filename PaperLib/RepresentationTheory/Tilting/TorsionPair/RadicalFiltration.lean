module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.SmaloDuality

import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt

/-!
# Radical Filtration and Bricks of Basic Ext-Projectives

This module provides reusable Krull–Schmidt and radical-filtration infrastructure for finite
families of pairwise non-isomorphic finite-dimensional indecomposable modules over a `k`-algebra
`Λ`, used in the proof of Demonet–Iyama–Jasso's covering-neighborhood theorem:

1. **Local endomorphism rings & deduplication**: Fitting's lemma for finite-dimensional
   indecomposable modules (`isLocalRing_end_of_indecomposable`), Krull–Schmidt retract summand
   identification (`exists_iso_summand_of_retract_biproduct`), isomorphism-class deduplication
   (`exists_dedup_indecomposables`), and Ext¹-splitting morphism lifts
   (`exists_lift_of_isExtOneSplit`).
2. **Radical ideal, Schur complements, and nilpotency**: for a pairwise non-isomorphic family
   `U : Fin r → ModuleCat.{u} Λ` of finite-dimensional indecomposables, the `k`-subspace
   `radSubmodule k U` of endomorphisms of `⨁ U` with non-invertible diagonal blocks is a two-sided
   ideal such that `𝟙 (⨁ U) - a` is an isomorphism for every `a ∈ radSubmodule k U`
   (`isIso_id_sub_of_diag_not_isIso`), and its powers `radPow k U n` vanish for large `n`
   (`exists_radPow_eq_bot`).
3. **Bricks and radical filtration**: for each `i : Fin r`, the radical submodule `radKernel U i`
   and brick quotient `radBrick U i = U i ⧸ radKernel U i` form the top of the radical filtration
   of `⨁ U`. Consequently, any finite-dimensional torsion class `V ≤ W` containing every
   `radBrick U i` equals `W` (`eq_of_le_of_forall_radBrick`).

## Main declarations

* `PaperLib.ModuleCat.exists_iso_summand_of_retract_biproduct`,
  `PaperLib.ModuleCat.exists_dedup_indecomposables`,
  `PaperLib.ModuleCat.exists_lift_of_isExtOneSplit`: Krull–Schmidt retract and Ext¹-lifting
  lemmas.
* `PaperLib.ModuleCat.radSubmodule`, `PaperLib.ModuleCat.radPow`,
  `PaperLib.ModuleCat.isIso_id_sub_of_diag_not_isIso`,
  `PaperLib.ModuleCat.exists_radPow_eq_bot`: radical ideal, Schur-complement invertibility, and
  nilpotency.
* `PaperLib.ModuleCat.radKernel`, `PaperLib.ModuleCat.radBrick`,
  `PaperLib.ModuleCat.radBrickProj`, `PaperLib.ModuleCat.eq_of_le_of_forall_radBrick`:
  brick quotients and radical-filtration generation.

## References

* Maurice Auslander, Idun Reiten, and Sverre O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press (1995),
  ISBN: 978-0-521-41134-9, DOI: 10.1017/cbo9780511623608.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York (1999), DOI: 10.1007/978-1-4612-0525-8.
* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras*, London Mathematical Society Student Texts **65**, Cambridge University
  Press (2006), DOI: 10.1017/cbo9780511614309.
* Laurent Demonet, Osamu Iyama, and Gustavo Jasso, *$\tau$-Tilting Finite Algebras, Bricks, and
  $g$-Vectors*, Int. Math. Res. Not. (2019), DOI: 10.1093/imrn/rnx135.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open _root_.ModuleCat (biproductIsoPi)
open scoped _root_.ModuleCat ZeroObject

universe u

namespace PaperLib.ModuleCat

/-! ### 1. Krull–Schmidt Helpers and Ext¹-Splitting Lifts -/

section Helpers

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

private lemma smul_comp_hom {X Y Z : ModuleCat.{u} Λ} (c : k) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (c • f) ≫ g = c • (f ≫ g) := by
  ext x
  change g.hom (c • f.hom x) = c • g.hom (f.hom x)
  rw [g.hom.map_smul_of_tower]

private lemma comp_smul_hom {X Y Z : ModuleCat.{u} Λ} (c : k) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ (c • g) = c • (f ≫ g) := by
  ext x
  rfl

/-- A finite-dimensional `Λ`-module over a `k`-algebra `Λ` has finite length. -/
lemma isFiniteLength_of_finiteDimensional (X : ModuleCat.{u} Λ) [FiniteDimensional k X] :
    IsFiniteLength Λ X :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

/-- A finite-dimensional indecomposable `Λ`-module has a local endomorphism ring. -/
lemma isLocalRing_end_of_indecomposable {X : ModuleCat.{u} Λ} [FiniteDimensional k X]
    (hX : Indecomposable X) : IsLocalRing (End X) :=
  (TauCeti.indecomposable_iff_isLocalRing_end X (isFiniteLength_of_finiteDimensional (k := k) X)).mp
    hX

/-- An element of `End X` is a unit if and only if its underlying morphism is an isomorphism. -/
@[simp]
lemma isUnit_end_iff_isIso {X : ModuleCat.{u} Λ} (f : X ⟶ X) :
    IsUnit (End.of f) ↔ IsIso f := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : (u.val.asHom : X ⟶ X) = f := congrArg End.asHom hu
    have h2 : u.inv.asHom ≫ u.val.asHom = 𝟙 X := congrArg End.asHom u.mul_inv
    have h3 : u.val.asHom ≫ u.inv.asHom = 𝟙 X := congrArg End.asHom u.inv_mul
    rw [h1] at h2 h3
    exact ⟨⟨u.inv.asHom, h3, h2⟩⟩
  · intro _
    exact ⟨⟨End.of f, End.of (inv f), End.ext (by simp), End.ext (by simp)⟩, rfl⟩

/-- The zero endomorphism of an indecomposable object is not an isomorphism. -/
lemma not_isIso_zero_of_indecomposable {X : ModuleCat.{u} Λ} (hX : Indecomposable X) :
    ¬ IsIso (0 : X ⟶ X) := by
  intro h0
  exact hX.1 ((IsZero.iff_id_eq_zero X).mpr (by
    have h := IsIso.hom_inv_id (f := (0 : X ⟶ X))
    rw [zero_comp] at h
    exact h.symm))

/-- No composite `X ⟶ Y ⟶ X` between non-isomorphic indecomposable objects is an isomorphism. -/
lemma not_isIso_comp_of_not_nonempty_iso {X Y : ModuleCat.{u} Λ}
    (hX : Indecomposable X) (hY : Indecomposable Y) (hne : ¬ Nonempty (X ≅ Y))
    (α : X ⟶ Y) (β : Y ⟶ X) : ¬ IsIso (α ≫ β) := by
  intro hiso
  let γ : Y ⟶ X := β ≫ inv (α ≫ β)
  have hαγ : α ≫ γ = 𝟙 X := by dsimp [γ]; rw [← Category.assoc, IsIso.hom_inv_id]
  have hidem : (γ ≫ α) ≫ (γ ≫ α) = γ ≫ α := by
    rw [Category.assoc, ← Category.assoc α γ α, hαγ, Category.id_comp]
  have hne0 : γ ≫ α ≠ 0 := by
    intro h0
    have h1 : 𝟙 X = 0 := by
      calc 𝟙 X = α ≫ γ := hαγ.symm
        _ = (α ≫ γ) ≫ α ≫ γ := by rw [hαγ, Category.id_comp]
        _ = α ≫ (γ ≫ α) ≫ γ := by simp only [Category.assoc]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
    exact hX.1 ((IsZero.iff_id_eq_zero X).mpr h1)
  have h1 : γ ≫ α = 𝟙 Y :=
    ((TauCeti.indecomposable_iff_idempotent_eq_zero_or_id).mp hY).2 (γ ≫ α) hidem
      |>.resolve_left hne0
  exact hne ⟨⟨α, γ, hαγ, h1⟩⟩

/-- A finite sum of non-isomorphic endomorphisms of a finite-dimensional indecomposable module is
not an isomorphism. -/
lemma not_isIso_sum_of_indecomposable {X : ModuleCat.{u} Λ} [FiniteDimensional k X]
    (hX : Indecomposable X) {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X))
    (hf : ∀ i ∈ s, ¬ IsIso (f i)) : ¬ IsIso (∑ i ∈ s, f i) := by
  have : IsLocalRing (End X) := isLocalRing_end_of_indecomposable (k := k) hX
  intro hiso
  have hsum_eq : (∑ i ∈ s, End.of (f i)) = End.of (∑ i ∈ s, f i) := by
    apply End.ext
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha _ => simp
  have hunit : IsUnit (∑ i ∈ s, End.of (f i)) := by
    rw [hsum_eq]
    exact (isUnit_end_iff_isIso _).mpr hiso
  obtain ⟨i, hi, hui⟩ := IsLocalRing.exists_of_isUnit_sum hunit
  exact hf i hi ((isUnit_end_iff_isIso _).mp hui)

/-- Any finite-dimensional indecomposable retract of a finite biproduct of indecomposable modules
is isomorphic to one of the summands. -/
lemma exists_iso_summand_of_retract_biproduct {n : ℕ} {Q : Fin n → ModuleCat.{u} Λ}
    (hQ : ∀ a, Indecomposable (Q a)) {X : ModuleCat.{u} Λ} [FiniteDimensional k X]
    (hX : Indecomposable X) (iX : X ⟶ biproduct Q) (rX : biproduct Q ⟶ X)
    (hir : iX ≫ rX = 𝟙 X) : ∃ a : Fin n, Nonempty (X ≅ Q a) := by
  have : IsLocalRing (End X) := isLocalRing_end_of_indecomposable (k := k) hX
  have h1 : ∑ a : Fin n, (iX ≫ biproduct.π Q a) ≫ (biproduct.ι Q a ≫ rX) = 𝟙 X := by
    calc ∑ a : Fin n, (iX ≫ biproduct.π Q a) ≫ (biproduct.ι Q a ≫ rX)
        = iX ≫ (∑ a : Fin n, biproduct.π Q a ≫ biproduct.ι Q a) ≫ rX := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = iX ≫ 𝟙 (biproduct Q) ≫ rX := by rw [biproduct.total]
      _ = 𝟙 X := by rw [Category.id_comp, hir]
  have hsum : ∑ a : Fin n, End.of ((iX ≫ biproduct.π Q a) ≫ (biproduct.ι Q a ≫ rX)) = 1 := by
    apply End.ext
    have hfold : (∑ a : Fin n, End.of ((iX ≫ biproduct.π Q a) ≫ (biproduct.ι Q a ≫ rX))).asHom =
        ∑ a : Fin n, (iX ≫ biproduct.π Q a) ≫ (biproduct.ι Q a ≫ rX) := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => rfl
      | cons a s ha _ => simp
    rw [hfold, h1]; rfl
  obtain ⟨a, _, ha⟩ := IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one)
  have hiso : IsIso ((iX ≫ biproduct.π Q a) ≫ (biproduct.ι Q a ≫ rX)) :=
    (isUnit_end_iff_isIso _).mp ha
  refine ⟨a, ?_⟩
  by_contra hne
  exact not_isIso_comp_of_not_nonempty_iso hX (hQ a) hne _ _ hiso

/-- Deduplicating a finite family of objects up to isomorphism yields a pairwise non-isomorphic
subfamily representing every isomorphism class of the original family. -/
lemma exists_dedup_indecomposables {n : ℕ} (Q : Fin n → ModuleCat.{u} Λ) :
    ∃ (r : ℕ) (U : Fin r → ModuleCat.{u} Λ),
      (∀ i : Fin r, ∃ a : Fin n, U i = Q a) ∧
      (∀ a : Fin n, ∃ i : Fin r, Nonempty (Q a ≅ U i)) ∧
      (∀ i j : Fin r, i ≠ j → ¬ Nonempty (U i ≅ U j)) := by
  classical
  let rep (a : Fin n) : Fin n :=
    (Finset.univ.filter (fun b ↦ Nonempty (Q a ≅ Q b))).min'
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨Iso.refl _⟩⟩⟩
  have hrep_iso : ∀ a, Nonempty (Q a ≅ Q (rep a)) := fun a ↦
    (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter (fun b ↦ Nonempty (Q a ≅ Q b)))
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨Iso.refl _⟩⟩⟩)).2
  have hrep_eq : ∀ a b, Nonempty (Q a ≅ Q b) → rep a = rep b := fun a b ⟨e⟩ ↦ by
    have hset : Finset.univ.filter (fun c ↦ Nonempty (Q a ≅ Q c)) =
        Finset.univ.filter (fun c ↦ Nonempty (Q b ≅ Q c)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨e'⟩ ↦ ⟨e.symm.trans e'⟩, fun ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩
    dsimp only [rep]
    congr 1
  have hrep_idem : ∀ a, rep (rep a) = rep a := fun a ↦
    (hrep_eq a (rep a) (hrep_iso a)).symm
  let S : Finset (Fin n) := Finset.univ.image rep
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨S.card, fun i ↦ Q (eS i).val, fun i ↦ ⟨(eS i).val, rfl⟩, fun a ↦ ?_, fun i j hij ⟨e⟩ ↦ ?_⟩
  · refine ⟨eS.symm ⟨rep a, Finset.mem_image_of_mem rep (Finset.mem_univ a)⟩, ?_⟩
    simpa using hrep_iso a
  · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (eS i).property
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (eS j).property
    have h1 : rep (eS i).val = (eS i).val := by rw [← ha, hrep_idem]
    have h2 : rep (eS j).val = (eS j).val := by rw [← hb, hrep_idem]
    have h3 : rep (eS i).val = rep (eS j).val := hrep_eq _ _ ⟨e⟩
    have h4 : (eS i).val = (eS j).val := h1.symm.trans (h3.trans h2)
    exact hij (eS.injective (Subtype.ext h4))

/-- Lifting a morphism along an epimorphism `p : Z ⟶ Y` whenever `IsExtOneSplit X (kernel p)`. -/
lemma exists_lift_of_isExtOneSplit {X Y Z : ModuleCat.{u} Λ} (p : Z ⟶ Y) [Epi p]
    (hsplit : IsExtOneSplit X (kernel p)) (q : X ⟶ Y) :
    ∃ u : X ⟶ Z, u ≫ p = q := by
  let Esub : Submodule Λ (Z × X) :=
    { carrier := {zx | p.hom zx.1 = q.hom zx.2}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change p.hom (a.1 + b.1) = q.hom (a.2 + b.2)
        rw [map_add, map_add, ha, hb]
      smul_mem' := fun r {a} ha ↦ by
        change p.hom (r • a.1) = q.hom (r • a.2)
        rw [map_smul, map_smul, ha] }
  let E : ModuleCat.{u} Λ := ModuleCat.of Λ Esub
  let fst : E ⟶ Z := ModuleCat.ofHom ((LinearMap.fst Λ Z X).comp Esub.subtype)
  let snd : E ⟶ X := ModuleCat.ofHom ((LinearMap.snd Λ Z X).comp Esub.subtype)
  have hsq : fst ≫ p = snd ≫ q := by
    ext ⟨⟨z, x⟩, hzx⟩
    exact hzx
  let iK : kernel p ⟶ E := ModuleCat.ofHom
    { toFun := fun k ↦ ⟨((kernel.ι p).hom k, 0), by
        change (kernel.ι p ≫ p).hom k = q.hom 0
        rw [kernel.condition, map_zero]; rfl⟩
      map_add' := fun k₁ k₂ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun r k ↦ Subtype.ext (by ext <;> simp) }
  have hiK_fst : iK ≫ fst = kernel.ι p := by ext k; rfl
  have hiK_snd : iK ≫ snd = 0 := by ext k; rfl
  have hMono_iK : Mono iK := by
    have : Mono (iK ≫ fst) := by rw [hiK_fst]; infer_instance
    exact mono_of_mono iK fst
  have hEpi_snd : Epi snd := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective p).mp inferInstance (q.hom x)
    exact ⟨⟨(z, x), hz⟩, rfl⟩
  let S : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk iK snd hiK_snd
  have hExact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨⟨z, x⟩, hzx⟩ hx0
    change x = 0 at hx0
    subst hx0
    have hpz : p.hom z = 0 := hzx.trans (map_zero q.hom)
    let k0 : kernel (C := ModuleCat.{u} Λ) p := (ModuleCat.kernelIsoKer p).inv.hom ⟨z, hpz⟩
    have hk0 : (kernel.ι (C := ModuleCat.{u} Λ) p).hom k0 = z := by
      have hcomp := ModuleCat.kernelIsoKer_inv_kernel_ι p
      exact ConcreteCategory.congr_hom hcomp ⟨z, hpz⟩
    refine ⟨k0, Subtype.ext (Prod.ext hk0 rfl)⟩
  obtain ⟨s, hs⟩ := hsplit S (ShortComplex.ShortExact.mk hExact) rfl rfl
  exact ⟨s ≫ fst, by rw [Category.assoc, hsq, ← Category.assoc, hs, Category.id_comp]⟩

end Helpers

/-! ### 2. Radical Ideal, Schur Complements, and Nilpotency -/

section RadicalIdeal

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

private noncomputable def biproductHeadTailIso {r : ℕ} (U : Fin (r + 1) → ModuleCat.{u} Λ) :
    biproduct U ≅ U 0 ⊞ biproduct (fun i : Fin r ↦ U i.succ) :=
  let U' : Fin r → ModuleCat.{u} Λ := fun i ↦ U i.succ
  { hom := biprod.lift (biproduct.π U 0) (biproduct.lift fun i ↦ biproduct.π U i.succ)
    inv := biprod.desc (biproduct.ι U 0) (biproduct.desc fun i ↦ biproduct.ι U i.succ)
    hom_inv_id := by
      apply biproduct.hom_ext'; intro j
      rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add]
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · rw [biproduct.ι_π_self_assoc]
        have h0 : biproduct.ι U 0 ≫ (biproduct.lift fun l : Fin r ↦ biproduct.π U l.succ) = 0 := by
          apply biproduct.hom_ext; intro l
          simp [biproduct.ι_π_ne U (Fin.succ_ne_zero l).symm]
        rw [← Category.assoc, h0, zero_comp, add_zero]
      · rw [biproduct.ι_π_ne_assoc U (Fin.succ_ne_zero i), zero_comp, zero_add]
        have hl : biproduct.ι U i.succ ≫ (biproduct.lift fun l : Fin r ↦ biproduct.π U l.succ) =
            biproduct.ι U' i := by
          apply biproduct.hom_ext; intro l
          by_cases h : i = l
          · subst h; simp [U']
          · simp [U', biproduct.ι_π_ne U' h, biproduct.ι_π_ne U ((Fin.succ_injective _).ne h)]
        rw [← Category.assoc, hl, biproduct.ι_desc]
    inv_hom_id := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp
        · apply biproduct.hom_ext; intro i
          simp [biproduct.ι_π_ne U (Fin.succ_ne_zero i).symm]
      · apply biprod.hom_ext
        · apply biproduct.hom_ext'; intro i
          simp [biproduct.ι_π_ne U (Fin.succ_ne_zero i)]
        · apply biproduct.hom_ext'; intro i
          apply biproduct.hom_ext; intro j
          by_cases hij : i = j
          · subst hij; simp
          · simp [biproduct.ι_π_ne (fun i ↦ U i.succ) hij,
              biproduct.ι_π_ne U ((Fin.succ_injective _).ne hij)] }

/-- Block Schur-complement invertibility: for a finite family `U` of pairwise non-isomorphic
finite-dimensional indecomposable modules, if every diagonal block `ι i ≫ a ≫ π i` of
`a : ⨁ U ⟶ ⨁ U` is not an isomorphism, then `𝟙 (⨁ U) - a` is an isomorphism. -/
theorem isIso_id_sub_of_diag_not_isIso :
    ∀ (r : ℕ) (U : Fin r → ModuleCat.{u} Λ),
      (∀ i, FiniteDimensional k (U i)) →
      (∀ i, Indecomposable (U i)) →
      (∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) →
      ∀ a : biproduct U ⟶ biproduct U,
        (∀ i, ¬ IsIso (biproduct.ι U i ≫ a ≫ biproduct.π U i)) →
        IsIso (𝟙 (biproduct U) - a)
  | 0, U, _, _, _, _, _ => by
    have h0 : IsZero (biproduct U) := TauCeti.isZero_biproduct_of_isEmpty U
    exact ⟨⟨0, h0.eq_of_src _ _, h0.eq_of_src _ _⟩⟩
  | r + 1, U, hfin, hind, hneq, a, ha => by
    let X : ModuleCat.{u} Λ := U 0
    let U' : Fin r → ModuleCat.{u} Λ := fun i ↦ U i.succ
    let Y : ModuleCat.{u} Λ := biproduct U'
    have : FiniteDimensional k X := hfin 0
    have : IsLocalRing (End X) := isLocalRing_end_of_indecomposable (k := k) (hind 0)
    let e : biproduct U ≅ X ⊞ Y := biproductHeadTailIso U
    let b : X ⊞ Y ⟶ X ⊞ Y := e.inv ≫ a ≫ e.hom
    let b11 : X ⟶ X := biprod.inl ≫ b ≫ biprod.fst
    let b12 : X ⟶ Y := biprod.inl ≫ b ≫ biprod.snd
    let b21 : Y ⟶ X := biprod.inr ≫ b ≫ biprod.fst
    let b22 : Y ⟶ Y := biprod.inr ≫ b ≫ biprod.snd
    have hb11_eq : b11 = biproduct.ι U 0 ≫ a ≫ biproduct.π U 0 := by
      have h0i : biprod.inl ≫ e.inv = biproduct.ι U 0 := by simp [e, biproductHeadTailIso]
      have hπ0 : e.hom ≫ biprod.fst = biproduct.π U 0 := by
        dsimp [e, biproductHeadTailIso]; exact biprod.lift_fst _ _
      calc b11 = (biprod.inl ≫ e.inv) ≫ a ≫ (e.hom ≫ biprod.fst) := by
            simp only [b11, b, Category.assoc]
        _ = biproduct.ι U 0 ≫ a ≫ biproduct.π U 0 := by rw [h0i, hπ0]
    have hb11_not_iso : ¬ IsIso b11 := hb11_eq ▸ ha 0
    have hd_iso : IsIso (𝟙 X - b11) := by
      have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of b11)
      have hnotu : ¬ IsUnit (End.of b11) := fun hu ↦ hb11_not_iso ((isUnit_end_iff_isIso _).mp hu)
      have hsub : 1 - End.of b11 = End.of (𝟙 X - b11) := End.ext rfl
      rw [hsub] at h1
      exact (isUnit_end_iff_isIso (𝟙 X - b11)).mp (h1.resolve_left hnotu)
    let d : X ⟶ X := 𝟙 X - b11
    let c : Y ⟶ Y := b22 + b21 ≫ inv d ≫ b12
    have hc_diag : ∀ i : Fin r, ¬ IsIso (biproduct.ι U' i ≫ c ≫ biproduct.π U' i) := fun i ↦ by
      have : FiniteDimensional k (U' i) := hfin i.succ
      have : IsLocalRing (End (U' i)) := isLocalRing_end_of_indecomposable (k := k) (hind i.succ)
      have h1 : biproduct.ι U' i ≫ b22 ≫ biproduct.π U' i =
          biproduct.ι U i.succ ≫ a ≫ biproduct.π U i.succ := by
        have hι : biproduct.ι U' i ≫ biprod.inr ≫ e.inv = biproduct.ι U i.succ := by
          dsimp [e, biproductHeadTailIso]; rw [biprod.inr_desc, biproduct.ι_desc]
        have hπ : e.hom ≫ biprod.snd ≫ biproduct.π U' i = biproduct.π U i.succ := by
          dsimp [e, biproductHeadTailIso]; rw [biprod.lift_snd_assoc, biproduct.lift_π]
        calc biproduct.ι U' i ≫ b22 ≫ biproduct.π U' i
            = (biproduct.ι U' i ≫ biprod.inr ≫ e.inv) ≫ a ≫
                (e.hom ≫ biprod.snd ≫ biproduct.π U' i) := by
              dsimp only [b22, b]; simp only [Category.assoc]; rfl
          _ = biproduct.ι U i.succ ≫ a ≫ biproduct.π U i.succ := by rw [hι, hπ]
      have hnot1 : ¬ IsIso (biproduct.ι U' i ≫ b22 ≫ biproduct.π U' i) := h1 ▸ ha i.succ
      have hnot2 : ¬ IsIso ((biproduct.ι U' i ≫ b21 ≫ inv d) ≫ (b12 ≫ biproduct.π U' i)) :=
        not_isIso_comp_of_not_nonempty_iso (hind i.succ) (hind 0)
          (hneq i.succ 0 (Fin.succ_ne_zero i)) _ _
      intro hiso
      have hdecomp : biproduct.ι U' i ≫ c ≫ biproduct.π U' i =
          (biproduct.ι U' i ≫ b22 ≫ biproduct.π U' i) +
            ((biproduct.ι U' i ≫ b21 ≫ inv d) ≫ (b12 ≫ biproduct.π U' i)) := by
        simp [c, Category.assoc]
      rw [hdecomp] at hiso
      have hadd : End.of (biproduct.ι U' i ≫ b22 ≫ biproduct.π U' i) +
          End.of ((biproduct.ι U' i ≫ b21 ≫ inv d) ≫ (b12 ≫ biproduct.π U' i)) =
          End.of ((biproduct.ι U' i ≫ b22 ≫ biproduct.π U' i) +
            ((biproduct.ι U' i ≫ b21 ≫ inv d) ≫ (b12 ≫ biproduct.π U' i))) := End.ext rfl
      have hunit : IsUnit (End.of (biproduct.ι U' i ≫ b22 ≫ biproduct.π U' i) +
          End.of ((biproduct.ι U' i ≫ b21 ≫ inv d) ≫ (b12 ≫ biproduct.π U' i))) := by
        rw [hadd]; exact (isUnit_end_iff_isIso _).mpr hiso
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hunit with h | h
      · exact hnot1 ((isUnit_end_iff_isIso _).mp h)
      · exact hnot2 ((isUnit_end_iff_isIso _).mp h)
    have hs_iso : IsIso (𝟙 Y - c) :=
      isIso_id_sub_of_diag_not_isIso r U' (fun i ↦ hfin i.succ) (fun i ↦ hind i.succ)
        (fun i j hij ↦ hneq i.succ j.succ ((Fin.succ_injective _).ne hij)) c hc_diag
    let s : Y ⟶ Y := 𝟙 Y - c
    let M : X ⊞ Y ⟶ X ⊞ Y := 𝟙 (X ⊞ Y) - b
    have hM_inl : biprod.inl ≫ M = d ≫ biprod.inl - b12 ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp [M, d, b11, b12]
    have hM_inr : biprod.inr ≫ M = (-b21) ≫ biprod.inl + (𝟙 Y - b22) ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp [M, b21, b22]
    let L : X ⊞ Y ⟶ X ⊞ Y :=
      biprod.desc biprod.inl ((b21 ≫ inv d) ≫ biprod.inl + biprod.inr)
    let Linv : X ⊞ Y ⟶ X ⊞ Y :=
      biprod.desc biprod.inl (-(b21 ≫ inv d) ≫ biprod.inl + biprod.inr)
    let R : X ⊞ Y ⟶ X ⊞ Y :=
      biprod.desc (biprod.inl + (inv d ≫ b12) ≫ biprod.inr) biprod.inr
    let Rinv : X ⊞ Y ⟶ X ⊞ Y :=
      biprod.desc (biprod.inl - (inv d ≫ b12) ≫ biprod.inr) biprod.inr
    have hL_iso : IsIso L := ⟨⟨Linv, by apply biprod.hom_ext' <;> simp [L, Linv],
      by apply biprod.hom_ext' <;> simp [L, Linv]⟩⟩
    have hR_iso : IsIso R := ⟨⟨Rinv, by apply biprod.hom_ext' <;> simp [R, Rinv],
      by apply biprod.hom_ext' <;> simp [R, Rinv]⟩⟩
    have hLM_inl : biprod.inl ≫ L ≫ M = d ≫ biprod.inl - b12 ≫ biprod.inr := by
      rw [biprod.inl_desc_assoc, hM_inl]
    have hLM_inr : biprod.inr ≫ L ≫ M = s ≫ biprod.inr := by
      rw [biprod.inr_desc_assoc, Preadditive.add_comp, Category.assoc, hM_inl, hM_inr]
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
        Preadditive.neg_comp, Category.assoc, IsIso.inv_hom_id_assoc, s, c, Category.id_comp]
      abel
    have hLMR : L ≫ M ≫ R = biprod.map d s := by
      apply biprod.hom_ext'
      · calc (biprod.inl ≫ L) ≫ M ≫ R
            = (biprod.inl ≫ L ≫ M) ≫ R := by simp only [Category.assoc]
          _ = (d ≫ biprod.inl - b12 ≫ biprod.inr) ≫ R := by rw [hLM_inl]
          _ = biprod.inl ≫ biprod.map d s := by
            rw [Preadditive.sub_comp, Category.assoc, Category.assoc, biprod.inl_desc,
              biprod.inr_desc, Preadditive.comp_add, Category.assoc, IsIso.hom_inv_id_assoc]
            simp
      · calc (biprod.inr ≫ L) ≫ M ≫ R
            = (biprod.inr ≫ L ≫ M) ≫ R := by simp only [Category.assoc]
          _ = (s ≫ biprod.inr) ≫ R := by rw [hLM_inr]
          _ = biprod.inr ≫ biprod.map d s := by rw [Category.assoc, biprod.inr_desc]; simp
    have hDS_iso : IsIso (biprod.map d s) :=
      ⟨⟨biprod.map (inv d) (inv s),
        by apply biprod.hom_ext' <;> simp, by apply biprod.hom_ext' <;> simp⟩⟩
    have : IsIso (L ≫ M ≫ R) := hLMR ▸ hDS_iso
    have : IsIso (M ≫ R) := IsIso.of_isIso_comp_left L (M ≫ R)
    have : IsIso M := IsIso.of_isIso_comp_right M R
    have hMeq : 𝟙 (biproduct U) - a = e.hom ≫ M ≫ e.inv := by
      simp [M, b, Category.assoc]
    rw [hMeq]
    infer_instance

/-- Closure properties of the radical endomorphism set on `biproduct U`. -/
lemma radSet_closed {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    let A := biproduct U
    let radSet : Set (A ⟶ A) :=
      {a | ∀ i : Fin r, ¬ IsIso (biproduct.ι U i ≫ a ≫ biproduct.π U i)}
    (0 : A ⟶ A) ∈ radSet ∧
    (∀ {a b : A ⟶ A}, a ∈ radSet → b ∈ radSet → a + b ∈ radSet) ∧
    (∀ (c : k) {a : A ⟶ A}, a ∈ radSet → c • a ∈ radSet) ∧
    (∀ {a : A ⟶ A} (b : A ⟶ A), a ∈ radSet → a ≫ b ∈ radSet) ∧
    (∀ (b : A ⟶ A) {a : A ⟶ A}, a ∈ radSet → b ≫ a ∈ radSet) := by
  intro A radSet
  have hzero : (0 : A ⟶ A) ∈ radSet := fun i ↦ by
    simpa using not_isIso_zero_of_indecomposable (hind i)
  have hadd : ∀ {a b : A ⟶ A}, a ∈ radSet → b ∈ radSet → a + b ∈ radSet :=
    fun {a b} ha hb i ↦ by
      have : FiniteDimensional k (U i) := hfin i
      have : IsLocalRing (End (U i)) := isLocalRing_end_of_indecomposable (k := k) (hind i)
      intro hiso
      have hdecomp : biproduct.ι U i ≫ (a + b) ≫ biproduct.π U i =
          (biproduct.ι U i ≫ a ≫ biproduct.π U i) + (biproduct.ι U i ≫ b ≫ biproduct.π U i) := by
        simp
      rw [hdecomp] at hiso
      have hsum : End.of (biproduct.ι U i ≫ a ≫ biproduct.π U i) +
          End.of (biproduct.ι U i ≫ b ≫ biproduct.π U i) =
          End.of ((biproduct.ι U i ≫ a ≫ biproduct.π U i) +
            (biproduct.ι U i ≫ b ≫ biproduct.π U i)) := End.ext rfl
      have hunit : IsUnit (End.of (biproduct.ι U i ≫ a ≫ biproduct.π U i) +
          End.of (biproduct.ι U i ≫ b ≫ biproduct.π U i)) := by
        rw [hsum]; exact (isUnit_end_iff_isIso _).mpr hiso
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hunit with h | h
      · exact ha i ((isUnit_end_iff_isIso _).mp h)
      · exact hb i ((isUnit_end_iff_isIso _).mp h)
  have hsmul : ∀ (c : k) {a : A ⟶ A}, a ∈ radSet → c • a ∈ radSet := fun c {a} ha i ↦ by
    by_cases hc : c = 0
    · subst hc; simpa using hzero i
    · intro hiso
      have hsm : biproduct.ι U i ≫ (c • a) ≫ biproduct.π U i =
          c • (biproduct.ι U i ≫ a ≫ biproduct.π U i) := by
        rw [smul_comp_hom, comp_smul_hom]
      rw [hsm] at hiso
      let g := c • (biproduct.ι U i ≫ a ≫ biproduct.π U i)
      exact ha i ⟨⟨c • inv g,
        by
          rw [comp_smul_hom, ← smul_comp_hom]
          exact IsIso.hom_inv_id (f := g),
        by
          rw [smul_comp_hom, ← comp_smul_hom]
          exact IsIso.inv_hom_id (f := g)⟩⟩
  have hcomp_right : ∀ {a : A ⟶ A} (b : A ⟶ A), a ∈ radSet → a ≫ b ∈ radSet :=
    fun {a} b ha i ↦ by
      have : FiniteDimensional k (U i) := hfin i
      have : IsLocalRing (End (U i)) := isLocalRing_end_of_indecomposable (k := k) (hind i)
      have hdecomp : biproduct.ι U i ≫ (a ≫ b) ≫ biproduct.π U i =
          ∑ j : Fin r, (biproduct.ι U i ≫ a ≫ biproduct.π U j) ≫
            (biproduct.ι U j ≫ b ≫ biproduct.π U i) := by
        calc biproduct.ι U i ≫ (a ≫ b) ≫ biproduct.π U i
            = biproduct.ι U i ≫ a ≫ (∑ j : Fin r, biproduct.π U j ≫ biproduct.ι U j) ≫
                b ≫ biproduct.π U i := by rw [biproduct.total, Category.id_comp, Category.assoc]
          _ = _ := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      rw [hdecomp]
      refine not_isIso_sum_of_indecomposable (k := k) (hind i) Finset.univ _ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        intro hiso
        have hinj : Function.Injective (biproduct.ι U j ≫ a ≫ biproduct.π U j).hom := by
          intro x y hxy
          have hcomp_inj : Function.Injective
              ((biproduct.ι U j ≫ a ≫ biproduct.π U j) ≫
                (biproduct.ι U j ≫ b ≫ biproduct.π U j)).hom :=
            (ModuleCat.mono_iff_injective _).mp inferInstance
          exact hcomp_inj (by
            change (biproduct.ι U j ≫ b ≫ biproduct.π U j).hom
              ((biproduct.ι U j ≫ a ≫ biproduct.π U j).hom x) =
              (biproduct.ι U j ≫ b ≫ biproduct.π U j).hom
                ((biproduct.ι U j ≫ a ≫ biproduct.π U j).hom y)
            rw [hxy])
        have hsurj : Function.Surjective (biproduct.ι U j ≫ a ≫ biproduct.π U j).hom :=
          ((biproduct.ι U j ≫ a ≫ biproduct.π U j).hom.restrictScalars
            k).injective_iff_surjective.mp hinj
        have : Mono (biproduct.ι U j ≫ a ≫ biproduct.π U j) :=
          (ModuleCat.mono_iff_injective _).mpr hinj
        have : Epi (biproduct.ι U j ≫ a ≫ biproduct.π U j) :=
          (ModuleCat.epi_iff_surjective _).mpr hsurj
        exact ha j (isIso_of_mono_of_epi _)
      · exact not_isIso_comp_of_not_nonempty_iso (hind i) (hind j) (hneq i j (Ne.symm hji)) _ _
  have hcomp_left : ∀ (b : A ⟶ A) {a : A ⟶ A}, a ∈ radSet → b ≫ a ∈ radSet :=
    fun b {a} ha i ↦ by
      have : FiniteDimensional k (U i) := hfin i
      have : IsLocalRing (End (U i)) := isLocalRing_end_of_indecomposable (k := k) (hind i)
      have hdecomp : biproduct.ι U i ≫ (b ≫ a) ≫ biproduct.π U i =
          ∑ j : Fin r, (biproduct.ι U i ≫ b ≫ biproduct.π U j) ≫
            (biproduct.ι U j ≫ a ≫ biproduct.π U i) := by
        calc biproduct.ι U i ≫ (b ≫ a) ≫ biproduct.π U i
            = biproduct.ι U i ≫ b ≫ (∑ j : Fin r, biproduct.π U j ≫ biproduct.ι U j) ≫
                a ≫ biproduct.π U i := by rw [biproduct.total, Category.id_comp, Category.assoc]
          _ = _ := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      rw [hdecomp]
      refine not_isIso_sum_of_indecomposable (k := k) (hind i) Finset.univ _ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        intro hiso
        have hsurj : Function.Surjective (biproduct.ι U j ≫ a ≫ biproduct.π U j).hom := by
          intro y
          obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective
            ((biproduct.ι U j ≫ b ≫ biproduct.π U j) ≫
              (biproduct.ι U j ≫ a ≫ biproduct.π U j))).mp inferInstance y
          exact ⟨(biproduct.ι U j ≫ b ≫ biproduct.π U j).hom x, hx⟩
        have hinj : Function.Injective (biproduct.ι U j ≫ a ≫ biproduct.π U j).hom :=
          ((biproduct.ι U j ≫ a ≫ biproduct.π U j).hom.restrictScalars
            k).injective_iff_surjective.mpr hsurj
        have : Mono (biproduct.ι U j ≫ a ≫ biproduct.π U j) :=
          (ModuleCat.mono_iff_injective _).mpr hinj
        have : Epi (biproduct.ι U j ≫ a ≫ biproduct.π U j) :=
          (ModuleCat.epi_iff_surjective _).mpr hsurj
        exact ha j (isIso_of_mono_of_epi _)
      · exact not_isIso_comp_of_not_nonempty_iso (hind i) (hind j) (hneq i j (Ne.symm hji)) _ _
  exact ⟨hzero, hadd, hsmul, hcomp_right, hcomp_left⟩

/-- The `k`-subspace of radical endomorphisms of `biproduct U` (those whose diagonal blocks are
not isomorphisms). -/
@[expose] noncomputable def radSubmodule {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    Submodule k (biproduct U ⟶ biproduct U) where
  carrier := {a | ∀ i : Fin r, ¬ IsIso (biproduct.ι U i ≫ a ≫ biproduct.π U i)}
  zero_mem' := (radSet_closed (k := k) U hfin hind hneq).1
  add_mem' := (radSet_closed (k := k) U hfin hind hneq).2.1
  smul_mem' := (radSet_closed (k := k) U hfin hind hneq).2.2.1

lemma mem_radSubmodule_iff {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j))
    (a : biproduct U ⟶ biproduct U) :
    a ∈ radSubmodule (k := k) U hfin hind hneq ↔
      ∀ i : Fin r, ¬ IsIso (biproduct.ι U i ≫ a ≫ biproduct.π U i) :=
  Iff.rfl

/-- Inductive powers `I^n` of the radical subspace `I = radSubmodule U`. -/
@[expose] noncomputable def radPow {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    ℕ → Submodule k (biproduct U ⟶ biproduct U)
  | 0 => ⊤
  | n + 1 => Submodule.span k
      {x | ∃ a ∈ radSubmodule (k := k) U hfin hind hneq,
        ∃ b ∈ radPow U hfin hind hneq n, x = a ≫ b}

@[simp]
lemma radPow_zero_eq {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    radPow (k := k) U hfin hind hneq 0 = ⊤ := rfl

/-- `radPow U 1 = radSubmodule U`. -/
@[simp]
lemma radPow_one_eq {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    radPow (k := k) U hfin hind hneq 1 = radSubmodule (k := k) U hfin hind hneq := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun a ha ↦
    Submodule.subset_span ⟨a, ha, 𝟙 _, Submodule.mem_top, by simp⟩
  rintro _ ⟨a, ha, b, _, rfl⟩
  exact (radSet_closed (k := k) U hfin hind hneq).2.2.2.1 b ha

/-- The powers `radPow U n` form a decreasing chain of `k`-subspaces. -/
lemma radPow_anti_succ {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) (n : ℕ) :
    radPow (k := k) U hfin hind hneq (n + 1) ≤ radPow (k := k) U hfin hind hneq n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.subset_span ⟨a, ha, b, ih hb, rfl⟩

private lemma radPow_le_rad {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) {n : ℕ} (hn : 1 ≤ n) :
    radPow (k := k) U hfin hind hneq n ≤ radSubmodule (k := k) U hfin hind hneq := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; exact (radPow_one_eq U hfin hind hneq).le
    · exact (radPow_anti_succ U hfin hind hneq n).trans (ih (by omega))

private lemma radPow_comp_mem {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    ∀ m n, ∀ a ∈ radPow (k := k) U hfin hind hneq m,
      ∀ b ∈ radPow (k := k) U hfin hind hneq n,
      a ≫ b ∈ radPow (k := k) U hfin hind hneq (m + n)
  | 0, n, a, _, b, hb => by
    rw [zero_add]
    induction n with
    | zero => exact Submodule.mem_top
    | succ n _ =>
      refine Submodule.span_induction
        (p := fun x _ ↦ a ≫ x ∈ radPow (k := k) U hfin hind hneq (n + 1))
        (fun _ hx ↦ by
          rcases hx with ⟨c, hc, d, hd, rfl⟩
          rw [← Category.assoc]
          exact Submodule.subset_span
            ⟨a ≫ c, (radSet_closed (k := k) U hfin hind hneq).2.2.2.2 a hc, d, hd, rfl⟩)
        (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [Preadditive.comp_add]; exact Submodule.add_mem _ hx hy)
        (fun c _ _ hx ↦ by rw [comp_smul_hom]; exact Submodule.smul_mem _ c hx) hb
  | m + 1, n, a, ha, b, hb => by
    rw [Nat.succ_add]
    refine Submodule.span_induction
      (p := fun x _ ↦ x ≫ b ∈ radPow (k := k) U hfin hind hneq (m + n + 1))
      (fun _ hx ↦ by
        rcases hx with ⟨c, hc, d, hd, rfl⟩
        rw [Category.assoc]
        exact Submodule.subset_span
          ⟨c, hc, d ≫ b, radPow_comp_mem U hfin hind hneq m n d hd b hb, rfl⟩)
      (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by rw [smul_comp_hom]; exact Submodule.smul_mem _ c hx) ha

private lemma radPow_add_le_span {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    ∀ m n : ℕ, radPow (k := k) U hfin hind hneq (m + n) ≤
      Submodule.span k {z | ∃ c ∈ radPow (k := k) U hfin hind hneq m,
        ∃ d ∈ radPow (k := k) U hfin hind hneq n, z = c ≫ d}
  | 0, n => fun z hz ↦ by
    rw [zero_add] at hz
    exact Submodule.subset_span ⟨𝟙 _, Submodule.mem_top, z, hz, by simp⟩
  | m + 1, n => by
    rw [Nat.succ_add]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine Submodule.span_induction
      (p := fun w _ ↦ u ≫ w ∈ Submodule.span k
        {z | ∃ c ∈ radPow (k := k) U hfin hind hneq (m + 1),
          ∃ d ∈ radPow (k := k) U hfin hind hneq n, z = c ≫ d})
      (fun _ hw ↦ by
        rcases hw with ⟨c, hc, d, hd, rfl⟩
        rw [← Category.assoc]
        exact Submodule.subset_span ⟨u ≫ c, Submodule.subset_span ⟨u, hu, c, hc, rfl⟩, d, hd, rfl⟩)
      (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [Preadditive.comp_add]; exact Submodule.add_mem _ h1 h2)
      (fun s _ _ h1 ↦ by rw [comp_smul_hom]; exact Submodule.smul_mem _ s h1)
      (radPow_add_le_span U hfin hind hneq m n hv)

/-- Nilpotency of the radical ideal `radSubmodule U` by finite-dimensional Nakayama induction. -/
theorem exists_radPow_eq_bot {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    ∃ N : ℕ, 1 ≤ N ∧ radPow (k := k) U hfin hind hneq N = ⊥ := by
  classical
  let A := biproduct U
  let Ipow := radPow (k := k) U hfin hind hneq
  have hAfin : FiniteDimensional k A := by
    have hEq : A ≅ ModuleCat.of Λ (∀ i : Fin r, U i) := biproductIsoPi U
    have : ∀ i, FiniteDimensional k (U i) := hfin
    exact (hEq.symm.toLinearEquiv.restrictScalars k).finiteDimensional
  let toLin : (A ⟶ A) →ₗ[k] (A →ₗ[k] A) :=
    { toFun := fun f ↦ f.hom.restrictScalars k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c f ↦ by ext x; exact LinearMap.smul_apply c f.hom x }
  have : FiniteDimensional k (A ⟶ A) :=
    FiniteDimensional.of_injective toLin fun f g h ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun h x)
  have hexN : ∃ N ≥ 1, Ipow (N + 1) = Ipow N := by
    by_contra! hstrict
    have hdec : ∀ m : ℕ, Module.finrank k (Ipow (m + 2)) < Module.finrank k (Ipow (m + 1)) :=
      fun m ↦ Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (radPow_anti_succ U hfin hind hneq (m + 1)) (hstrict (m + 1) (by omega)))
    have hle : ∀ m : ℕ, Module.finrank k (Ipow (m + 1)) + m ≤ Module.finrank k (Ipow 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hdm := hdec m
        rw [show m + 1 + 1 = m + 2 from rfl]
        omega
    have := hle (Module.finrank k (Ipow 1) + 1)
    omega
  obtain ⟨N, hN1, hNeq⟩ := hexN
  have hstep : ∀ s : ℕ, Ipow (N + s + 1) = Ipow (N + s) := fun s ↦ by
    induction s with
    | zero => exact hNeq
    | succ s ihs =>
      refine le_antisymm (radPow_anti_succ U hfin hind hneq _) ?_
      have hsub : Ipow (N + s + 1) ≤ Ipow (N + (s + 1) + 1) := by
        rw [show N + (s + 1) + 1 = N + s + 2 from rfl]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.subset_span
          ⟨a, ha, b, by change b ∈ Ipow (N + s + 1); rw [ihs]; exact hb, rfl⟩
      exact hsub
  have hstab : ∀ t : ℕ, Ipow (N + t) = Ipow N := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => exact (hstep t).trans ih
  refine ⟨N, hN1, ?_⟩
  by_contra hne
  let Good (J : Submodule k (A ⟶ A)) : Prop :=
    (∀ a ∈ Ipow N, ∀ y ∈ J, a ≫ y ∈ J) ∧ ∃ a ∈ Ipow N, ∃ y ∈ J, a ≫ y ≠ 0
  have hGoodN : Good (Ipow N) := by
    refine ⟨fun a ha y hy ↦ (hstab N) ▸ radPow_comp_mem U hfin hind hneq N N a ha y hy, ?_⟩
    by_contra! hall
    apply hne
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    have hx' : x ∈ Ipow (N + N) := (hstab N).symm ▸ hx
    refine Submodule.span_induction (p := fun w _ ↦ w = 0)
      (fun _ hw ↦ by rcases hw with ⟨c, hc, d, hd, rfl⟩; exact hall c hc d hd) rfl
      (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2, add_zero])
      (fun s _ _ h1 ↦ by rw [h1, smul_zero]) (radPow_add_le_span U hfin hind hneq N N hx')
  let Sdim : Set ℕ := {d | ∃ J : Submodule k (A ⟶ A), Good J ∧ Module.finrank k J = d}
  have hSdim_ne : Sdim.Nonempty := ⟨Module.finrank k (Ipow N), Ipow N, hGoodN, rfl⟩
  let dmin := Nat.find hSdim_ne
  obtain ⟨J, hJ, hJdim⟩ := Nat.find_spec hSdim_ne
  obtain ⟨a₀, ha₀, y, hyJ, hay0⟩ := hJ.2
  let φy : Ipow N →ₗ[k] (A ⟶ A) :=
    { toFun := fun a ↦ a.val ≫ y
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c _ ↦ smul_comp_hom (k := k) c _ _ }
  let J' : Submodule k (A ⟶ A) := LinearMap.range φy
  have hJ'le : J' ≤ J := by
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact hJ.1 a ha y hyJ
  have hJ'inv : ∀ a ∈ Ipow N, ∀ z ∈ J', a ≫ z ∈ J' := by
    rintro a ha _ ⟨⟨b, hb⟩, rfl⟩
    exact ⟨⟨a ≫ b, (hstab N) ▸ radPow_comp_mem U hfin hind hneq N N a ha b hb⟩,
      (Category.assoc a b y).symm⟩
  have hJ'ne : ∃ a ∈ Ipow N, ∃ z ∈ J', a ≫ z ≠ 0 := by
    by_contra! hall
    have ha₀' : a₀ ∈ Ipow (N + N) := (hstab N).symm ▸ ha₀
    have hkill : a₀ ≫ y = 0 := by
      refine Submodule.span_induction (p := fun w _ ↦ w ≫ y = 0)
        (fun _ hw ↦ by
          rcases hw with ⟨c, hc, d, hd, rfl⟩
          rw [Category.assoc]
          exact hall c hc (d ≫ y) ⟨⟨d, hd⟩, rfl⟩)
        (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [Preadditive.add_comp, h1, h2, add_zero])
        (fun s _ _ h1 ↦ by rw [smul_comp_hom, h1, smul_zero])
        (radPow_add_le_span U hfin hind hneq N N ha₀')
    exact hay0 hkill
  have hJ'dim_le : Module.finrank k J' ≤ dmin :=
    le_trans (Submodule.finrank_mono hJ'le) hJdim.le
  have hdmin_le : dmin ≤ Module.finrank k J' := Nat.find_min' hSdim_ne ⟨J', ⟨hJ'inv, hJ'ne⟩, rfl⟩
  have hJ'eq : J' = J :=
    Submodule.eq_of_le_of_finrank_eq hJ'le ((le_antisymm hJ'dim_le hdmin_le).trans hJdim.symm)
  obtain ⟨⟨a, ha⟩, hay⟩ : y ∈ J' := hJ'eq.symm ▸ hyJ
  have h1sub : (𝟙 A - a) ≫ y = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero]
    exact hay.symm
  have hiso : IsIso (𝟙 A - a) :=
    isIso_id_sub_of_diag_not_isIso r U hfin hind hneq a (radPow_le_rad U hfin hind hneq hN1 ha)
  have hy0 : y = 0 := by
    calc y = inv (𝟙 A - a) ≫ (𝟙 A - a) ≫ y := by
          rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = 0 := by rw [h1sub, comp_zero]
  exact hay0 (by rw [hy0, comp_zero])

end RadicalIdeal

/-! ### 3. Bricks and Radical Filtration of Basic Ext-Projectives -/

section Bricks

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

/-- The radical submodule `K_i ≤ U_i` generated by all images of morphisms `U_j ⟶ U_i` (`j ≠ i`)
and all non-isomorphic endomorphisms `U_i ⟶ U_i`. -/
@[expose] noncomputable def radKernel {r : ℕ} (U : Fin r → ModuleCat.{u} Λ) (i : Fin r) :
    Submodule Λ (U i) :=
  (⨆ (j : {j : Fin r // j ≠ i}) (φ : U j.val ⟶ U i), LinearMap.range φ.hom) ⊔
  (⨆ (h : U i ⟶ U i) (_ : ¬ IsIso h), LinearMap.range h.hom)

@[simp]
lemma mem_radKernel_iff {r : ℕ} (U : Fin r → ModuleCat.{u} Λ) (i : Fin r) (x : U i) :
    x ∈ radKernel U i ↔
      x ∈ (⨆ (j : {j : Fin r // j ≠ i}) (φ : U j.val ⟶ U i), LinearMap.range φ.hom) ⊔
        (⨆ (h : U i ⟶ U i) (_ : ¬ IsIso h), LinearMap.range h.hom) :=
  Iff.rfl

/-- The brick quotient `B_i := U_i ⧸ K_i` associated to the `i`-th indecomposable summand `U_i`. -/
@[expose] noncomputable def radBrick {r : ℕ} (U : Fin r → ModuleCat.{u} Λ) (i : Fin r) :
    ModuleCat.{u} Λ :=
  ModuleCat.of Λ (U i ⧸ radKernel U i)

/-- Canonical quotient epimorphism `U_i ↠ radBrick U i`. -/
@[expose] noncomputable def radBrickProj {r : ℕ} (U : Fin r → ModuleCat.{u} Λ) (i : Fin r) :
    U i ⟶ radBrick U i :=
  ModuleCat.ofHom (radKernel U i).mkQ

@[simp]
lemma radBrickProj_apply {r : ℕ} (U : Fin r → ModuleCat.{u} Λ) (i : Fin r) (x : U i) :
    (radBrickProj U i).hom x = (radKernel U i).mkQ x := rfl

instance epi_radBrickProj {r : ℕ} (U : Fin r → ModuleCat.{u} Λ) (i : Fin r) :
    Epi (radBrickProj U i) :=
  (ModuleCat.epi_iff_surjective _).mpr (radKernel U i).mkQ_surjective

/-- The radical submodule `radKernel U i` belongs to any finite-dimensional torsion class `W`
containing every `U j`. -/
lemma mem_radKernel_of_isFinDimTorsionClass {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    {W : ObjectProperty (ModuleCat.{u} Λ)} (hW : IsFinDimTorsionClass k Λ W)
    (hWU : ∀ j, W (U j)) (i : Fin r) :
    W (ModuleCat.of Λ (radKernel U i)) := by
  classical
  obtain ⟨VW, hWVW⟩ := hW
  have : W.IsClosedUnderIsomorphisms := hWVW.2.2.1
  have hWcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWVW.1).mp ⟨VW, hWVW⟩
  have : W.ContainsZero := hWcl.1
  have : W.IsClosedUnderQuotients := hWcl.2.1
  have : W.IsClosedUnderBinaryProducts := hWcl.2.2.2
  have : FiniteDimensional k (U i) := hWVW.1 (U i) (hWU i)
  have : FiniteDimensional k (radKernel U i) :=
    FiniteDimensional.of_injective ((radKernel U i).subtype.restrictScalars k)
      (radKernel U i).injective_subtype
  let A := biproduct U
  have hWA : W A := prop_biproduct_fin U hWU
  let Gen : Set (U i) :=
    (⋃ (j : {j : Fin r // j ≠ i}) (φ : U j.val ⟶ U i), Set.range φ.hom) ∪
    (⋃ (h : U i ⟶ U i) (_ : ¬ IsIso h), Set.range h.hom)
  have hK_eq_span : radKernel U i = Submodule.span Λ Gen := by
    refine le_antisymm ?_ ?_
    · refine sup_le (iSup₂_le fun j φ ↦ ?_) (iSup₂_le fun h hh ↦ ?_)
      · rintro _ ⟨x, rfl⟩
        exact Submodule.subset_span
          (Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨φ, x, rfl⟩⟩))
      · rintro _ ⟨x, rfl⟩
        exact Submodule.subset_span
          (Or.inr (Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨hh, x, rfl⟩⟩))
    · refine Submodule.span_le.mpr ?_
      rintro x (hx | hx)
      · obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨φ, y, rfl⟩ := Set.mem_iUnion.mp hx
        exact Submodule.mem_sup_left
          (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem φ ⟨y, rfl⟩))
      · obtain ⟨h, hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hh, y, rfl⟩ := Set.mem_iUnion.mp hx
        exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem h (Submodule.mem_iSup_of_mem hh ⟨y, rfl⟩))
  have hGen_mem : ∀ g ∈ Gen, ∃ φ : A ⟶ ModuleCat.of Λ (radKernel U i),
      g ∈ Set.range ((radKernel U i).subtype.comp φ.hom) := by
    rintro g (hg | hg)
    · obtain ⟨j, hg⟩ := Set.mem_iUnion.mp hg
      obtain ⟨φ, x, rfl⟩ := Set.mem_iUnion.mp hg
      have hle : LinearMap.range φ.hom ≤ radKernel U i :=
        le_trans (le_iSup₂ (f := fun (j : {j : Fin r // j ≠ i}) (φ : U j.val ⟶ U i) ↦
          LinearMap.range φ.hom) j φ) le_sup_left
      let ψ : A ⟶ ModuleCat.of Λ (radKernel U i) :=
        biproduct.π U j.val ≫
          ModuleCat.ofHom (φ.hom.codRestrict (radKernel U i) fun z ↦ hle ⟨z, rfl⟩)
      exact ⟨ψ, (biproduct.ι U j.val).hom x, by
        change φ.hom ((biproduct.ι U j.val ≫ biproduct.π U j.val).hom x) = φ.hom x
        simp⟩
    · obtain ⟨h, hg⟩ := Set.mem_iUnion.mp hg
      obtain ⟨hh, x, rfl⟩ := Set.mem_iUnion.mp hg
      have hle : LinearMap.range h.hom ≤ radKernel U i :=
        le_trans (le_iSup₂ (f := fun (h : U i ⟶ U i) (_ : ¬ IsIso h) ↦
          LinearMap.range h.hom) h hh) le_sup_right
      let ψ : A ⟶ ModuleCat.of Λ (radKernel U i) :=
        biproduct.π U i ≫
          ModuleCat.ofHom (h.hom.codRestrict (radKernel U i) fun z ↦ hle ⟨z, rfl⟩)
      exact ⟨ψ, (biproduct.ι U i).hom x, by
        change h.hom ((biproduct.ι U i ≫ biproduct.π U i).hom x) = h.hom x
        simp⟩
  let bK := Module.finBasis k (radKernel U i)
  have hfin_supp : ∃ (Sgen : Finset (U i)), (Sgen : Set (U i)) ⊆ Gen ∧
      ∀ t : Fin (Module.finrank k (radKernel U i)),
        (bK t : U i) ∈ Submodule.span Λ (Sgen : Set (U i)) := by
    have hex : ∀ t : Fin (Module.finrank k (radKernel U i)),
        ∃ s : Finset (U i), (s : Set (U i)) ⊆ Gen ∧
          (bK t : U i) ∈ Submodule.span Λ (s : Set (U i)) := fun t ↦
      Submodule.mem_span_finite_of_mem_span (hK_eq_span ▸ (bK t).property)
    choose s hsGen hsmem using hex
    refine ⟨Finset.univ.biUnion s, ?_, fun t ↦ ?_⟩
    · intro x hx
      obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
      exact hsGen t hxt
    · exact Submodule.span_mono (Finset.subset_biUnion_of_mem s (Finset.mem_univ t)) (hsmem t)
  obtain ⟨Sgen, hSgen_sub, hSgen_span⟩ := hfin_supp
  let eS : Fin Sgen.card ≃ Sgen := (Fintype.equivFinOfCardEq (by simp)).symm
  choose φg hφg using fun t : Fin Sgen.card ↦ hGen_mem (eS t).val (hSgen_sub (eS t).property)
  let πK : (⨁ fun _ : Fin Sgen.card ↦ A) ⟶ ModuleCat.of Λ (radKernel U i) := biproduct.desc φg
  have hEpi_πK : Epi πK := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    have hSub : (y : U i) ∈ Submodule.span Λ (Sgen : Set (U i)) := by
      have hy_eq : (y : U i) = ∑ t, bK.repr y t • (bK t : U i) := by
        have h : y = ∑ t, bK.repr y t • bK t := (bK.sum_repr y).symm
        calc (y : U i) = ((radKernel U i).subtype.restrictScalars k)
              (∑ t, bK.repr y t • bK t) := congrArg _ h
          _ = ∑ t, bK.repr y t • (bK t : U i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [map_smul]; rfl
      rw [hy_eq]
      refine Submodule.sum_mem _ fun t _ ↦ ?_
      rw [← algebraMap_smul Λ (bK.repr y t) (bK t : U i)]
      exact Submodule.smul_mem _ _ (hSgen_span t)
    have hRange : Submodule.span Λ (Sgen : Set (U i)) ≤
        LinearMap.range ((radKernel U i).subtype.comp πK.hom) := by
      refine Submodule.span_le.mpr fun g hg ↦ ?_
      let t := eS.symm ⟨g, hg⟩
      obtain ⟨a, ha⟩ := hφg t
      refine ⟨(biproduct.ι (fun _ : Fin Sgen.card ↦ A) t).hom a, ?_⟩
      change (radKernel U i).subtype ((biproduct.ι (fun _ : Fin Sgen.card ↦ A) t ≫ πK).hom a) = g
      rw [biproduct.ι_desc]
      simpa [t] using ha
    obtain ⟨z, hz⟩ := hRange hSub
    exact ⟨z, Subtype.ext hz⟩
  exact W.prop_of_epi πK (prop_biproduct_fin _ fun _ ↦ hWA)

private noncomputable def radFiltration {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) (s : ℕ) :
    Submodule Λ (biproduct (C := ModuleCat.{u} Λ) U) :=
  ⨆ (a : biproduct U ⟶ biproduct U) (_ : a ∈ radPow (k := k) U hfin hind hneq s),
    LinearMap.range a.hom

private lemma radFiltration_zero {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    radFiltration (k := k) U hfin hind hneq 0 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    Submodule.mem_iSup_of_mem (𝟙 (biproduct U))
      (Submodule.mem_iSup_of_mem (Submodule.mem_top : 𝟙 (biproduct U) ∈ radPow U hfin hind hneq 0)
        (by exact ⟨x, rfl⟩))

private lemma radFiltration_anti {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) (s : ℕ) :
    radFiltration (k := k) U hfin hind hneq (s + 1) ≤
      radFiltration (k := k) U hfin hind hneq s :=
  iSup₂_le fun a ha ↦ le_iSup₂_of_le a (radPow_anti_succ U hfin hind hneq s ha) le_rfl

private lemma ker_radProjB_eq_radFiltration_one {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    let projB : biproduct U ⟶ biproduct (radBrick U) :=
      biproduct.lift fun i ↦ biproduct.π U i ≫ radBrickProj U i
    Function.Surjective projB.hom ∧
      LinearMap.ker projB.hom = radFiltration (k := k) U hfin hind hneq 1 := by
  classical
  let A := biproduct U
  let B := radBrick U
  let projB : A ⟶ biproduct B := biproduct.lift fun i ↦ biproduct.π U i ≫ radBrickProj U i
  refine ⟨fun y ↦ ?_, le_antisymm ?_ ?_⟩
  · choose u hu using fun i : Fin r ↦ (radKernel U i).mkQ_surjective ((biproduct.π B i).hom y)
    refine ⟨∑ i : Fin r, (biproduct.ι U i).hom (u i), ?_⟩
    apply (ModuleCat.mono_iff_injective (biproductIsoPi B).hom).mp inferInstance
    funext i
    change (biproduct.π B i).hom (projB.hom _) = (biproduct.π B i).hom y
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · change (biproduct.ι U i ≫ projB ≫ biproduct.π B i).hom (u i) = _
      simp only [projB, biproduct.lift_π, biproduct.ι_π_self_assoc]
      exact hu i
    · intro j _ hne
      change (biproduct.ι U j ≫ projB ≫ biproduct.π B i).hom (u j) = 0
      simp only [projB, biproduct.lift_π, biproduct.ι_π_ne_assoc U hne, zero_comp]
      rfl
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro x hx
    have hx_decomp : x = ∑ i : Fin r, (biproduct.ι U i).hom ((biproduct.π U i).hom x) := by
      have htot : (∑ i : Fin r, biproduct.π U i ≫ biproduct.ι U i).hom x = x := by
        rw [biproduct.total]; rfl
      conv_lhs => rw [← htot]
      rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]
      rfl
    rw [hx_decomp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hKi : (biproduct.π U i).hom x ∈ radKernel U i := by
      have h0 : (projB ≫ biproduct.π B i).hom x = 0 := by
        change (biproduct.π B i).hom (projB.hom x) = 0
        rw [LinearMap.mem_ker.mp hx, map_zero]
      simp only [projB, biproduct.lift_π] at h0
      exact (Submodule.Quotient.mk_eq_zero (radKernel U i)).mp h0
    have hle : radKernel U i ≤
        (radFiltration (k := k) U hfin hind hneq 1).comap (biproduct.ι U i).hom := by
      refine sup_le (iSup₂_le fun j φ ↦ ?_) (iSup₂_le fun h hh ↦ ?_)
      · rintro _ ⟨z, rfl⟩
        let a : A ⟶ A := biproduct.π U j.val ≫ φ ≫ biproduct.ι U i
        have haI : a ∈ radPow (k := k) U hfin hind hneq 1 := by
          rw [radPow_one_eq U hfin hind hneq]
          intro l
          by_cases hlj : l = j.val
          · have hz : biproduct.ι U l ≫ a ≫ biproduct.π U l = 0 := by
              rw [hlj]
              simp [a, biproduct.ι_π_ne U j.property.symm]
            rw [hz]; exact not_isIso_zero_of_indecomposable (hind l)
          · have hz : biproduct.ι U l ≫ a ≫ biproduct.π U l = 0 := by
              simp [a, biproduct.ι_π_ne_assoc U hlj]
            rw [hz]; exact not_isIso_zero_of_indecomposable (hind l)
        refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem haI
          ⟨(biproduct.ι U j.val).hom z, ?_⟩)
        change (biproduct.ι U j.val ≫ a).hom z = (biproduct.ι U i).hom (φ.hom z)
        simp [a]
      · rintro _ ⟨z, rfl⟩
        let a : A ⟶ A := biproduct.π U i ≫ h ≫ biproduct.ι U i
        have haI : a ∈ radPow (k := k) U hfin hind hneq 1 := by
          rw [radPow_one_eq U hfin hind hneq]
          intro l
          by_cases hli : l = i
          · subst hli; simpa [a] using hh
          · have hz : biproduct.ι U l ≫ a ≫ biproduct.π U l = 0 := by
              simp [a, biproduct.ι_π_ne_assoc U hli]
            rw [hz]; exact not_isIso_zero_of_indecomposable (hind l)
        refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem haI
          ⟨(biproduct.ι U i).hom z, ?_⟩)
        change (biproduct.ι U i ≫ a).hom z = (biproduct.ι U i).hom (h.hom z)
        simp [a]
    exact hle hKi
  · refine iSup₂_le fun a ha ↦ ?_
    rw [radPow_one_eq U hfin hind hneq] at ha
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply (ModuleCat.mono_iff_injective (biproductIsoPi B).hom).mp inferInstance
    funext i
    change (biproduct.π B i).hom (projB.hom (a.hom x)) = (biproduct.π B i).hom 0
    rw [map_zero]
    change (a ≫ projB ≫ biproduct.π B i).hom x = 0
    simp only [projB, biproduct.lift_π]
    have hx_decomp : x = ∑ j : Fin r, (biproduct.ι U j).hom ((biproduct.π U j).hom x) := by
      have htot : (∑ j : Fin r, biproduct.π U j ≫ biproduct.ι U j).hom x = x := by
        rw [biproduct.total]; rfl
      conv_lhs => rw [← htot]
      rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]
      rfl
    rw [hx_decomp, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (radKernel U i).mkQ
      ((biproduct.ι U j ≫ a ≫ biproduct.π U i).hom ((biproduct.π U j).hom x)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    by_cases hji : j = i
    · subst hji
      exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (ha j) ⟨_, rfl⟩))
    · exact Submodule.mem_sup_left
        (Submodule.mem_iSup_of_mem ⟨j, hji⟩ (Submodule.mem_iSup_of_mem _ ⟨_, rfl⟩))

private lemma radFiltration_quot_mem {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j))
    {V : ObjectProperty (ModuleCat.{u} Λ)} (hV : IsFinDimTorsionClass k Λ V)
    (hVTop : V (ModuleCat.of Λ
      (biproduct (C := ModuleCat.{u} Λ) U ⧸ radFiltration (k := k) U hfin hind hneq 1)))
    (s : ℕ) :
    let F := radFiltration (k := k) U hfin hind hneq
    V (ModuleCat.of Λ (F s ⧸ (F (s + 1)).comap (F s).subtype)) := by
  classical
  obtain ⟨VV, hVV⟩ := hV
  have : V.IsClosedUnderIsomorphisms := hVV.2.2.1
  have hVcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) V hVV.1).mp ⟨VV, hVV⟩
  have : V.ContainsZero := hVcl.1
  have : V.IsClosedUnderQuotients := hVcl.2.1
  have : V.IsClosedUnderBinaryProducts := hVcl.2.2.2
  let A := biproduct U
  let Ipow := radPow (k := k) U hfin hind hneq
  let F := radFiltration (k := k) U hfin hind hneq
  have hAfin : FiniteDimensional k A := by
    have hEq : A ≅ ModuleCat.of Λ (∀ i : Fin r, U i) := biproductIsoPi U
    have : ∀ i, FiniteDimensional k (U i) := hfin
    exact (hEq.symm.toLinearEquiv.restrictScalars k).finiteDimensional
  have : FiniteDimensional k (A ⟶ A) := by
    let toLin : (A ⟶ A) →ₗ[k] (A →ₗ[k] A) :=
      { toFun := fun f ↦ f.hom.restrictScalars k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c f ↦ by ext x; exact LinearMap.smul_apply c f.hom x }
    exact FiniteDimensional.of_injective toLin fun f g h ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun h x)
  let bs := Module.finBasis k (Ipow s)
  let d := Module.finrank k (Ipow s)
  let Qs := ModuleCat.of Λ (F s ⧸ (F (s + 1)).comap (F s).subtype)
  have hmap_ker : ∀ l : Fin d, F 1 ≤ LinearMap.ker
      (((F (s + 1)).comap (F s).subtype).mkQ.comp
        ((bs l).val.hom.codRestrict (F s) fun x ↦
          Submodule.mem_iSup_of_mem (bs l).val (Submodule.mem_iSup_of_mem
              (bs l).property ⟨x, rfl⟩))) :=
    fun l ↦ by
    refine iSup₂_le fun a ha ↦ ?_
    rw [radPow_one_eq U hfin hind hneq] at ha
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change (a ≫ (bs l).val).hom x ∈ F (s + 1)
    exact Submodule.mem_iSup_of_mem (a ≫ (bs l).val)
      (Submodule.mem_iSup_of_mem (Submodule.subset_span ⟨a, ha, (bs l).val, (bs l).property, rfl⟩)
        ⟨x, rfl⟩)
  let ψ (l : Fin d) : ModuleCat.of Λ (A ⧸ F 1) ⟶ Qs :=
    ModuleCat.ofHom ((F 1).liftQ _ (hmap_ker l))
  let πs : (⨁ fun _ : Fin d ↦ ModuleCat.of Λ (A ⧸ F 1)) ⟶ Qs := biproduct.desc ψ
  have hEpi_πs : Epi πs := by
    rw [ModuleCat.epi_iff_surjective]
    intro q
    induction q using Submodule.Quotient.induction_on with | _ y =>
    have hRange_le : F s ≤ ⨆ l : Fin d, LinearMap.range (bs l).val.hom := by
      refine iSup₂_le fun a ha ↦ ?_
      rintro _ ⟨x, rfl⟩
      have hval : a = ∑ l : Fin d, bs.repr ⟨a, ha⟩ l • (bs l).val := by
        have h : (⟨a, ha⟩ : Ipow s) = ∑ l : Fin d, bs.repr ⟨a, ha⟩ l • bs l :=
          (bs.sum_repr ⟨a, ha⟩).symm
        calc a = (Ipow s).subtype (∑ l : Fin d, bs.repr ⟨a, ha⟩ l • bs l) :=
              congrArg (Ipow s).subtype h
          _ = ∑ l : Fin d, bs.repr ⟨a, ha⟩ l • (bs l).val := by
            rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [map_smul]; rfl
      rw [hval]
      change (∑ l : Fin d, bs.repr ⟨a, ha⟩ l • (bs l).val).hom x ∈ _
      rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem _ fun l _ ↦ ?_
      change algebraMap k Λ (bs.repr ⟨a, ha⟩ l) • (bs l).val.hom x ∈ _
      exact Submodule.smul_mem _ _ (le_iSup (fun l ↦ LinearMap.range (bs l).val.hom) l ⟨x, rfl⟩)
    have hsup_eq : (⨆ l : Fin d, LinearMap.range (bs l).val.hom) =
        LinearMap.range (biproduct.desc (fun l : Fin d ↦ (bs l).val)).hom := by
      refine le_antisymm (iSup_le fun l ↦ ?_) ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨(biproduct.ι (fun _ : Fin d ↦ A) l).hom x, ?_⟩
        change (biproduct.ι (fun _ : Fin d ↦ A) l ≫ biproduct.desc fun l ↦ (bs l).val).hom x = _
        rw [biproduct.ι_desc]
      · rintro _ ⟨z, rfl⟩
        have hz : z = ∑ l : Fin d, (biproduct.ι (fun _ : Fin d ↦ A) l).hom
            ((biproduct.π (fun _ : Fin d ↦ A) l).hom z) := by
          have htot : (∑ l : Fin d, biproduct.π (fun _ : Fin d ↦ A) l ≫
              biproduct.ι (fun _ : Fin d ↦ A) l).hom z = z := by rw [biproduct.total]; rfl
          conv_lhs => rw [← htot]
          rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]
          rfl
        rw [hz, map_sum]
        refine Submodule.sum_mem _ fun l _ ↦ ?_
        change (biproduct.ι (fun _ : Fin d ↦ A) l ≫ biproduct.desc fun l ↦ (bs l).val).hom _ ∈ _
        rw [biproduct.ι_desc]
        exact le_iSup (fun l ↦ LinearMap.range (bs l).val.hom) l ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hsup_eq ▸ hRange_le y.property
    let qz : biproduct (C := ModuleCat.{u} Λ) (fun _ : Fin d ↦ ModuleCat.of Λ (A ⧸ F 1)) :=
      ∑ l : Fin d, (biproduct.ι (fun _ : Fin d ↦ ModuleCat.of Λ (A ⧸ F 1)) l).hom
        ((F 1).mkQ ((biproduct.π (fun _ : Fin d ↦ A) l).hom z))
    refine ⟨qz, ?_⟩
    have hy_sum : (y : A) = ∑ l : Fin d,
        (bs l).val.hom ((biproduct.π (fun _ : Fin d ↦ A) l).hom z) := by
      rw [← hz]
      have hzt : z = ∑ l : Fin d, (biproduct.ι (fun _ : Fin d ↦ A) l).hom
          ((biproduct.π (fun _ : Fin d ↦ A) l).hom z) := by
        have htot : (∑ l : Fin d, biproduct.π (fun _ : Fin d ↦ A) l ≫
            biproduct.ι (fun _ : Fin d ↦ A) l).hom z = z := by rw [biproduct.total]; rfl
        conv_lhs => rw [← htot]
        rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]
        rfl
      conv_lhs => rw [hzt]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change (biproduct.ι (fun _ : Fin d ↦ A) l ≫ biproduct.desc fun l ↦ (bs l).val).hom _ = _
      rw [biproduct.ι_desc]
    have hy_sub : y = ∑ l : Fin d, (⟨(bs l).val.hom ((biproduct.π (fun _ : Fin d ↦ A) l).hom z),
        Submodule.mem_iSup_of_mem (bs l).val
          (Submodule.mem_iSup_of_mem (bs l).property ⟨_, rfl⟩)⟩ : F s) := by
      apply Subtype.ext; simpa using hy_sum
    change πs.hom qz = ((F (s + 1)).comap (F s).subtype).mkQ y
    rw [hy_sub, map_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (biproduct.ι (fun _ : Fin d ↦ ModuleCat.of Λ (A ⧸ F 1)) l ≫ πs).hom
      ((F 1).mkQ ((biproduct.π (fun _ : Fin d ↦ A) l).hom z)) = _
    rw [biproduct.ι_desc]; rfl
  exact V.prop_of_epi πs (prop_biproduct_fin _ fun _ ↦ hVTop)

/-- **Radical-filtration generation**: if `U : Fin r → ModuleCat.{u} Λ` is a pairwise
non-isomorphic family of finite-dimensional indecomposable modules in `W` such that
`W ≤ Fac(⨁ U) ⊓ finDimProp k Λ`, then any finite-dimensional torsion class `V ≤ W` containing
every brick `radBrick U i` equals `W`. -/
theorem eq_of_le_of_forall_radBrick {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j))
    {W V : ObjectProperty (ModuleCat.{u} Λ)}
    (hW_le_facA : W ≤ ObjectProperty.isFinitelyGeneratedByObj (biproduct U) ⊓ finDimProp k Λ)
    (hV : IsFinDimTorsionClass k Λ V) (hVW : V ≤ W)
    (hVB : ∀ i : Fin r, V (radBrick U i)) : V = W := by
  classical
  obtain ⟨VV, hVV⟩ := hV
  have : V.IsClosedUnderIsomorphisms := hVV.2.2.1
  have hVcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) V hVV.1).mp ⟨VV, hVV⟩
  have : V.ContainsZero := hVcl.1
  have : V.IsClosedUnderQuotients := hVcl.2.1
  have : V.IsClosedUnderExtensions := hVcl.2.2.1
  have : V.IsClosedUnderBinaryProducts := hVcl.2.2.2
  let A := biproduct U
  let F := radFiltration (k := k) U hfin hind hneq
  obtain ⟨Nnil, _, hNnil⟩ := exists_radPow_eq_bot (k := k) U hfin hind hneq
  have hFN : F Nnil = ⊥ := eq_bot_iff.mpr (iSup₂_le fun a ha ↦ by
    have ha0 : a = 0 := by rw [hNnil, Submodule.mem_bot] at ha; exact ha
    subst ha0
    rintro _ ⟨x, rfl⟩
    exact Submodule.zero_mem _)
  obtain ⟨hprojB_surj, hprojB_ker⟩ := ker_radProjB_eq_radFiltration_one (k := k) U hfin hind hneq
  let eTop : ModuleCat.of Λ (A ⧸ F 1) ≅ biproduct (radBrick U) :=
    ((Submodule.quotEquivOfEq (F 1) (LinearMap.ker _) hprojB_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hprojB_surj)).toModuleIso
  have hVTop : V (ModuleCat.of Λ (A ⧸ F 1)) :=
    V.prop_of_iso eTop.symm (prop_biproduct_fin (radBrick U) hVB)
  have hVFs : ∀ t ≤ Nnil, V (ModuleCat.of Λ (F (Nnil - t))) := fun t ↦ by
    induction t with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have hzero : IsZero (ModuleCat.of Λ (F Nnil)) := by
        rw [ModuleCat.isZero_iff_subsingleton, subsingleton_iff_forall_eq 0]
        rintro ⟨x, hx⟩
        rw [hFN, Submodule.mem_bot] at hx
        exact Subtype.ext hx
      exact V.prop_of_isZero hzero
    | succ t ih =>
      intro ht
      have hs_eq : Nnil - t = (Nnil - (t + 1)) + 1 := by omega
      let s := Nnil - (t + 1)
      have hVs1 : V (ModuleCat.of Λ (F (s + 1))) := hs_eq ▸ ih (by omega)
      have hanti := radFiltration_anti (k := k) U hfin hind hneq s
      let incl : ModuleCat.of Λ (F (s + 1)) ⟶ ModuleCat.of Λ (F s) :=
        ModuleCat.ofHom (Submodule.inclusion hanti)
      let quot : ModuleCat.of Λ (F s) ⟶
          ModuleCat.of Λ (F s ⧸ (F (s + 1)).comap (F s).subtype) :=
        ModuleCat.ofHom ((F (s + 1)).comap (F s).subtype).mkQ
      let S : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk incl quot (by
        ext ⟨x, hx⟩
        change ((F (s + 1)).comap (F s).subtype).mkQ ⟨x, hanti hx⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact hx)
      have : Mono incl :=
        (ModuleCat.mono_iff_injective incl).mpr (Submodule.inclusion_injective hanti)
      have : Epi quot := (ModuleCat.epi_iff_surjective quot).mpr (Submodule.mkQ_surjective _)
      have hExact : S.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        rintro ⟨x, hx⟩ h0
        change ((F (s + 1)).comap (F s).subtype).mkQ ⟨x, hx⟩ = 0 at h0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
        exact ⟨⟨x, h0⟩, rfl⟩
      exact V.prop_X₂_of_shortExact (ShortComplex.ShortExact.mk hExact) hVs1
        (radFiltration_quot_mem U hfin hind hneq ⟨VV, hVV⟩ hVTop s)
  have hVF0 : V (ModuleCat.of Λ (F 0)) := Nat.sub_self Nnil ▸ hVFs Nnil le_rfl
  have eF0 : ModuleCat.of Λ (F 0) ≅ A :=
    ((LinearEquiv.ofEq (F 0) ⊤ (radFiltration_zero U hfin hind hneq)).trans
      Submodule.topEquiv).toModuleIso
  have hVA : V A := V.prop_of_iso eF0 hVF0
  refine le_antisymm hVW fun X hWX ↦ ?_
  obtain ⟨⟨d, π, _⟩, _⟩ := hW_le_facA X hWX
  exact V.prop_of_epi π (prop_biproduct_fin _ fun _ ↦ hVA)

end Bricks

end PaperLib.ModuleCat
