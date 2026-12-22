/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Möbius Functions and Characteristic Polynomials of Hyperplane Arrangements

Intersection-lattice Möbius functions and characteristic polynomials for finite central and
indexed affine hyperplane arrangements over an arbitrary field `K` (Orlik–Terao, Chapters 2–3):

- **Möbius function & lattice isomorphisms**: `Flat.ofSubspace`, `Flat.ofHyperplane_le_iff`,
  `instLocallyFiniteOrderFlat`, `mobius`, `sum_mobius_Icc`, `sum_mobius_Icc_left`,
  `mobius_eq_neg_sum_Ico`, `mobius_eq_neg_sum_Ioc`, `mobius_mapCentral`, `flatOrderIsoLocalize`,
  `mobius_interval_localize`, `flatOrderIsoProdCentral`, `mobius_prodCentral`,
  `flatOrderIsoEssentialize`, `mobius_essentialize`, `flatOrderIsoRestrict`, `weisner_sup`,
  `weisner_inf`.
- **Central characteristic polynomial**: `charPolyCentral`, `charPolyCentral_empty`,
  `charPolyCentral_mapCentral`, `charPolyCentral_prodCentral`, `charPolyCentral_essentialize`,
  `mobius_deletion_restriction`, `charPolyCentral_eq_sub`, `natDegree_charPolyCentral`,
  `monic_charPolyCentral`, `charPolyCentral_ne_zero`, `eval_one_charPolyCentral_of_nonempty`,
  `charPolyCentral_singleton`, `charPolyCentral_of_card_two`, `sum_mobius_charPolyCentral_localize`.
- **Affine poset & coning**: `affineHyperplaneSet`, `affineFlatFinset`, `AffineFlat`,
  `affineFlatDim`, `vectorSpan_affineFlat_eq_iInf_ker`, `affineMobius`, `charPolyAffine`,
  `affineFlatOrderIsoCone`, `affineMobius_eq_mobius_cone`, `charPolyCentral_cone`,
  `charPolyCentral_coneCoord`, `charPolyAffine_eq_of_charPolyCentral_coneCoord`,
  `charPolyAffine_eq_of_coneCoord_eq`.
- **Witnesses**: `charPolyAffine_empty`, `charPolyCentral_coordPlanesCentral`,
  `charPolyCentral_braidCentral_three`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open Polynomial (C)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  finrank_quotient_hyperplane)

/-! ### Private helpers -/

private lemma mu_congr_decEq {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    (d₁ d₂ : DecidableEq α) (x y : α) :
    (@IncidenceAlgebra.mu ℤ α _ _ _ _ d₁) x y = (@IncidenceAlgebra.mu ℤ α _ _ _ _ d₂) x y :=
  @OrderIso.mu_map ℤ α α _ _ _ _ d₂ _ _ d₁ (OrderIso.refl α) x y

private lemma mem_map_mkQ_iff_of_le' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S T : Submodule K V} (h : S ≤ T) {v : V} : S.mkQ v ∈ T.map S.mkQ ↔ v ∈ T :=
  ⟨fun hv ↦ let ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv
    by simpa [add_sub_cancel] using
        Submodule.add_mem T hu (h ((Submodule.Quotient.eq S).mp huv.symm)),
    Submodule.mem_map_of_mem⟩

private lemma exists_snd_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K (V × K)} (h : ¬ W ≤ hyperplane (infHyperplane K V)) : ∃ p ∈ W, p.2 ≠ 0 := by
  by_contra h0; push Not at h0; exact h fun p hp ↦ (mem_infHyperplane_iff p).mpr (h0 p hp)

private lemma prodCentral_split_mem {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {A₁ : Finset (ℙ K (Dual K V₁))}
    {A₂ : Finset (ℙ K (Dual K V₂))} {S : Finset (ℙ K (Dual K (V₁ × V₂)))}
    (hS : S ⊆ prodCentral A₁ A₂) {v₁ : V₁} {v₂ : V₂} (hv : (v₁, v₂) ∈ center S) :
    (v₁, (0 : V₂)) ∈ center S ∧ ((0 : V₁), v₂) ∈ center S := by
  rw [mem_center_iff] at hv; constructor <;> rw [mem_center_iff] <;> intro H hHS
  · rcases mem_prodCentral_iff.mp (hS hHS) with ⟨H₁, -, rfl⟩ | ⟨H₂, -, rfl⟩
    · simpa [hyperplane_inlDual] using hv (inlDual H₁) hHS
    · rw [hyperplane_inrDual, Submodule.mem_prod]; exact ⟨trivial, Submodule.zero_mem _⟩
  · rcases mem_prodCentral_iff.mp (hS hHS) with ⟨H₁, -, rfl⟩ | ⟨H₂, -, rfl⟩
    · rw [hyperplane_inlDual, Submodule.mem_prod]; exact ⟨Submodule.zero_mem _, trivial⟩
    · simpa [hyperplane_inrDual] using hv (inrDual H₂) hHS

private lemma center_localize_erase_eq_top_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {A : Finset (ℙ K (Dual K V))} [DecidableEq (ℙ K (Dual K V))]
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (Y : Flat A) :
    center (localize (A.erase H) Y.subspace) = ⊤ ↔ Y = ⊥ ∨ Y = Flat.ofHyperplane A hH := by
  have hsub : localize (A.erase H) Y.subspace = (localize A Y.subspace).erase H := by
    ext K'; simp only [mem_localize_iff, Finset.mem_erase]; tauto
  have htop_iff : ∀ B : Finset (ℙ K (Dual K V)), center B = ⊤ ↔ B = ∅ := fun B ↦
    ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun K' hK' ↦ by
      have h1 := finrank_quotient_hyperplane K'
      rw [show hyperplane K' = ⊤ from top_unique (h ▸ center_le_hyperplane hK')] at h1
      have : Subsingleton (V ⧸ (⊤ : Submodule K V)) :=
        ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ (Submodule.Quotient.eq _).mpr trivial⟩
      rw [Module.finrank_zero_of_subsingleton] at h1; omega, fun h ↦ by simp [h]⟩
  rw [htop_iff, hsub]; constructor
  · intro he
    have hsubset : localize A Y.subspace ⊆ {H} := fun K' hK' ↦ by
      rw [Finset.mem_singleton]; by_contra hne
      have : K' ∈ (localize A Y.subspace).erase H := Finset.mem_erase.mpr ⟨hne, hK'⟩
      simp [he] at this
    rcases Finset.subset_singleton_iff.mp hsubset with h0 | h1
    · exact Or.inl (Flat.ext (by
        rw [← center_localize_flat Y, h0, center_empty, Flat.subspace_bot]))
    · exact Or.inr (Flat.ext (by
        rw [← center_localize_flat Y, h1, center_singleton, Flat.subspace_ofHyperplane]))
  · rintro (rfl | rfl)
    · simp
    · ext K'; simp only [Finset.mem_erase, mem_localize_iff, Finset.notMem_empty, iff_false,
        not_and, Flat.subspace_ofHyperplane]
      intro hne _ hle
      have h1 := finrank_quotient_hyperplane H; have h2 := finrank_quotient_hyperplane K'
      have : Module.Finite K (V ⧸ hyperplane H) := FiniteDimensional.of_finrank_eq_succ h1
      have : Module.Finite K (V ⧸ hyperplane K') := FiniteDimensional.of_finrank_eq_succ h2
      have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (h1.trans h2.symm)).mpr (Submodule.factor_surjective hle)
      exact hne (hyperplane_injective (le_antisymm hle fun v hv ↦
        (Submodule.Quotient.mk_eq_zero _).mp (hinj (by
          simpa using (Submodule.Quotient.mk_eq_zero _).mpr hv))).symm)

/-! ### 1. Möbius function on `Flat A`, lattice isomorphisms, and Weisner's theorem -/

section Mobius
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Construct a flat of `A` from a subspace `W ∈ flatFinset A`. -/
def Flat.ofSubspace {A : Finset (ℙ K (Dual K V))} (W : Submodule K V) (hW : W ∈ flatFinset A) :
    Flat A := ⟨OrderDual.toDual W, hW⟩

@[simp, grind =] theorem Flat.subspace_ofSubspace {A : Finset (ℙ K (Dual K V))}
    (W : Submodule K V) (hW : W ∈ flatFinset A) : (Flat.ofSubspace W hW).subspace = W := by rfl

/-- Characterization of the upper interval above `Flat.ofHyperplane A hH`. -/
theorem Flat.ofHyperplane_le_iff {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A)
    {Y : Flat A} : Flat.ofHyperplane A hH ≤ Y ↔ Y.subspace ≤ hyperplane H := by
  rw [Flat.le_iff, Flat.subspace_ofHyperplane]

/-- Locally finite order structure on the intersection lattice `Flat A`. -/
noncomputable instance instLocallyFiniteOrderFlat (A : Finset (ℙ K (Dual K V))) :
    LocallyFiniteOrder (Flat A) := by classical exact Fintype.toLocallyFiniteOrder

/-- Integer-valued Möbius function `μ(X, Y)` on `Flat A` without decidability arguments. -/
noncomputable def mobius (A : Finset (ℙ K (Dual K V))) (X Y : Flat A) : ℤ := by
  classical exact (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Flat A)) X Y

lemma mobius_def (A : Finset (ℙ K (Dual K V))) [DecidableEq (Flat A)] (X Y : Flat A) :
    mobius A X Y = (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Flat A)) X Y :=
  mu_congr_decEq _ _ X Y

section MobiusBasic
variable {A : Finset (ℙ K (Dual K V))}
@[simp] theorem mobius_self (A : Finset (ℙ K (Dual K V))) (X : Flat A) : mobius A X X = 1 := by
  classical
  rw [mobius_def]; exact IncidenceAlgebra.mu_self X

theorem mobius_of_not_le {X Y : Flat A} (h : ¬ X ≤ Y) : mobius A X Y = 0 := by
  classical
  rw [mobius_def]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le
    (f := (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Flat A))) h

theorem sum_mobius_Icc (X Y : Flat A) [Decidable (X = Y)] :
    ∑ Z ∈ Finset.Icc X Y, mobius A X Z = if X = Y then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · classical
    simp only [mobius_def]; rw [IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ), ite_eq_right h]

theorem sum_mobius_Icc_left (X Y : Flat A) [Decidable (X = Y)] :
    ∑ Z ∈ Finset.Icc X Y, mobius A Z Y = if X = Y then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · classical
    simp only [mobius_def]; rw [IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ), ite_eq_right h]

theorem sum_mobius_Icc_of_ne {X Y : Flat A} (hne : X ≠ Y) :
    ∑ Z ∈ Finset.Icc X Y, mobius A X Z = 0 := by
  classical
  rw [sum_mobius_Icc, ite_eq_right hne]

theorem sum_mobius_Icc_left_of_ne {X Y : Flat A} (hne : X ≠ Y) :
    ∑ Z ∈ Finset.Icc X Y, mobius A Z Y = 0 := by
  classical
  rw [sum_mobius_Icc_left, ite_eq_right hne]

theorem mobius_eq_neg_sum_Ico {X Y : Flat A} (h : X < Y) :
    mobius A X Y = -∑ Z ∈ Finset.Ico X Y, mobius A X Z := by
  classical
  simp only [mobius_def]; exact IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h.ne

theorem mobius_eq_neg_sum_Ioc {X Y : Flat A} (h : X < Y) :
    mobius A X Y = -∑ Z ∈ Finset.Ioc X Y, mobius A Z Y := by
  classical
  simp only [mobius_def]; exact IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne h.ne
end MobiusBasic

/-- The Möbius function is invariant under linear equivalence transport `mapCentral`. -/
theorem mobius_mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) (X Y : Flat A) :
    mobius (mapCentral e A) (flatOrderIsoMapCentral e A X) (flatOrderIsoMapCentral e A Y) =
      mobius A X Y := by
  classical
  rw [mobius_def, mobius_def]; exact OrderIso.mu_map (flatOrderIsoMapCentral e A) X Y

/-- Order isomorphism `[⊥, X] ≃o Flat (localize A X.subspace)`. -/
noncomputable def flatOrderIsoLocalize (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    Set.Iic X ≃o Flat (localize A X.subspace) where
  toFun Y := Flat.ofSubspace Y.val.subspace (mem_flatFinset_iff.mpr
    ⟨localize A Y.val.subspace, localize_antitone A
        (Flat.le_iff.mp Y.property), center_localize_flat Y.val⟩)
  invFun Z := ⟨Flat.ofSubspace Z.subspace (by
    obtain ⟨S, hS, hSZ⟩ := mem_flatFinset_iff.mp Z.subspace_mem_flatFinset
    exact mem_flatFinset_iff.mpr ⟨S, hS.trans (localize_subset A X.subspace), hSZ⟩), by
    obtain ⟨S, hS, hSZ⟩ := mem_flatFinset_iff.mp Z.subspace_mem_flatFinset
    exact Set.mem_Iic.mpr (Flat.le_iff.mpr
      ((center_localize_flat X).symm.le.trans ((center_mono hS).trans_eq hSZ)))⟩
  left_inv _ := Subtype.ext (Flat.ext rfl)
  right_inv _ := Flat.ext rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem subspace_flatOrderIsoLocalize (A : Finset (ℙ K (Dual K V))) (X : Flat A)
    (Y : Set.Iic X) : (flatOrderIsoLocalize A X Y).subspace = Y.val.subspace := by rfl

@[simp, grind =] theorem subspace_flatOrderIsoLocalize_symm (A : Finset (ℙ K (Dual K V)))
    (X : Flat A) (Z : Flat (localize A X.subspace)) :
    ((flatOrderIsoLocalize A X).symm Z).val.subspace = Z.subspace := by rfl

theorem mobius_interval_localize (A : Finset (ℙ K (Dual K V))) (X : Flat A)
    {Y Z : Flat A} (hY : Y ≤ X) (hZ : Z ≤ X) :
    mobius (localize A X.subspace)
      (flatOrderIsoLocalize A X ⟨Y, hY⟩) (flatOrderIsoLocalize A X ⟨Z, hZ⟩) = mobius A Y Z := by
  classical
  rw [mobius_def, mobius_def]
  exact (OrderIso.mu_map (flatOrderIsoLocalize A X) ⟨Y, hY⟩ ⟨Z, hZ⟩).trans
    (IncidenceAlgebra.mu_subtype (⟨Y, hY⟩ : Set.Iic X) ⟨Z, hZ⟩)

section ProdMobius
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  (A₁ : Finset (ℙ K (Dual K V₁))) (A₂ : Finset (ℙ K (Dual K V₂)))

private lemma comap_inl_mem_flatFinset (X : Flat (prodCentral A₁ A₂)) :
    X.subspace.comap (LinearMap.inl K V₁ V₂) ∈ flatFinset A₁ := by
  classical
  obtain ⟨S, hS, hSX⟩ := mem_flatFinset_iff.mp X.subspace_mem_flatFinset
  refine mem_flatFinset_iff.mpr
    ⟨A₁.filter (fun H₁ ↦ inlDual H₁ ∈ S), Finset.filter_subset _ _, ?_⟩
  ext v₁; rw [Submodule.mem_comap, LinearMap.inl_apply, ← hSX, mem_center_iff, mem_center_iff]
  refine ⟨fun h H hHS ↦ ?_, fun h H₁ hH₁ ↦
    by simpa [hyperplane_inlDual] using h (inlDual H₁) (Finset.mem_filter.mp hH₁).2⟩
  rcases mem_prodCentral_iff.mp (hS hHS) with ⟨H₁, h₁, rfl⟩ | ⟨H₂, -, rfl⟩
  · rw [hyperplane_inlDual, Submodule.mem_prod]
    exact ⟨h H₁ (Finset.mem_filter.mpr ⟨h₁, hHS⟩), trivial⟩
  · rw [hyperplane_inrDual, Submodule.mem_prod]; exact ⟨trivial, Submodule.zero_mem _⟩

private lemma comap_inr_mem_flatFinset (X : Flat (prodCentral A₁ A₂)) :
    X.subspace.comap (LinearMap.inr K V₁ V₂) ∈ flatFinset A₂ := by
  classical
  obtain ⟨S, hS, hSX⟩ := mem_flatFinset_iff.mp X.subspace_mem_flatFinset
  refine mem_flatFinset_iff.mpr
    ⟨A₂.filter (fun H₂ ↦ inrDual H₂ ∈ S), Finset.filter_subset _ _, ?_⟩
  ext v₂; rw [Submodule.mem_comap, LinearMap.inr_apply, ← hSX, mem_center_iff, mem_center_iff]
  refine ⟨fun h H hHS ↦ ?_, fun h H₂ hH₂ ↦
    by simpa [hyperplane_inrDual] using h (inrDual H₂) (Finset.mem_filter.mp hH₂).2⟩
  rcases mem_prodCentral_iff.mp (hS hHS) with ⟨H₁, -, rfl⟩ | ⟨H₂, h₂, rfl⟩
  · rw [hyperplane_inlDual, Submodule.mem_prod]; exact ⟨Submodule.zero_mem _, trivial⟩
  · rw [hyperplane_inrDual, Submodule.mem_prod]
    exact ⟨trivial, h H₂ (Finset.mem_filter.mpr ⟨h₂, hHS⟩)⟩

/-- Canonical order isomorphism `Flat (prodCentral A₁ A₂) ≃o Flat A₁ × Flat A₂`. -/
noncomputable def flatOrderIsoProdCentral :
    Flat (prodCentral A₁ A₂) ≃o Flat A₁ × Flat A₂ where
  toFun X :=
    (Flat.ofSubspace (X.subspace.comap (LinearMap.inl K V₁ V₂))
        (comap_inl_mem_flatFinset A₁ A₂ X),
      Flat.ofSubspace (X.subspace.comap (LinearMap.inr K V₁ V₂))
        (comap_inr_mem_flatFinset A₁ A₂ X))
  invFun P := Flat.ofSubspace (P.1.subspace.prod P.2.subspace) (by
    obtain ⟨S₁, h₁, hX₁⟩ := mem_flatFinset_iff.mp P.1.subspace_mem_flatFinset
    obtain ⟨S₂, h₂, hX₂⟩ := mem_flatFinset_iff.mp P.2.subspace_mem_flatFinset
    refine mem_flatFinset_iff.mpr ⟨prodCentral S₁ S₂, fun H hH ↦ ?_, by
      rw [center_prodCentral, hX₁, hX₂]⟩
    rcases mem_prodCentral_iff.mp hH with ⟨H₁, hH₁, rfl⟩ | ⟨H₂, hH₂, rfl⟩
    · exact mem_prodCentral_iff.mpr (Or.inl ⟨H₁, h₁ hH₁, rfl⟩)
    · exact mem_prodCentral_iff.mpr (Or.inr ⟨H₂, h₂ hH₂, rfl⟩))
  left_inv X := Flat.ext (by
    obtain ⟨S, hS, hSX⟩ := mem_flatFinset_iff.mp X.subspace_mem_flatFinset
    ext ⟨v₁, v₂⟩
    change (v₁, v₂) ∈ (X.subspace.comap (LinearMap.inl K V₁ V₂)).prod
      (X.subspace.comap (LinearMap.inr K V₁ V₂)) ↔ (v₁, v₂) ∈ X.subspace
    rw [Submodule.mem_prod, Submodule.mem_comap, Submodule.mem_comap, LinearMap.inl_apply,
      LinearMap.inr_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ by simpa using X.subspace.add_mem h1 h2,
      fun h ↦ hSX ▸ prodCentral_split_mem hS (hSX.symm ▸ h)⟩)
  right_inv P := Prod.ext
    (Flat.ext (by ext v₁; change (v₁, (0 : V₂)) ∈ P.1.subspace.prod P.2.subspace ↔ _; simp))
    (Flat.ext (by ext v₂; change ((0 : V₁), v₂) ∈ P.1.subspace.prod P.2.subspace ↔ _; simp))
  map_rel_iff' := by
    intro X Y
    obtain ⟨S, hS, hSY⟩ := mem_flatFinset_iff.mp Y.subspace_mem_flatFinset
    simp only [Equiv.coe_fn_mk, Prod.le_def, Flat.le_iff, Flat.subspace_ofSubspace]
    refine ⟨fun ⟨hl, hr⟩ ⟨v₁, v₂⟩ hv ↦ ?_, fun h ↦ ⟨Submodule.comap_mono h, Submodule.comap_mono h⟩⟩
    obtain ⟨hv1, hv2⟩ := prodCentral_split_mem hS (hSY.symm ▸ hv)
    have h1 : (v₁, (0 : V₂)) ∈ X.subspace := by
      simpa [Submodule.mem_comap] using hl (Submodule.mem_comap.mpr (by simpa using hSY ▸ hv1))
    have h2 : ((0 : V₁), v₂) ∈ X.subspace := by
      simpa [Submodule.mem_comap] using hr (Submodule.mem_comap.mpr (by simpa using hSY ▸ hv2))
    simpa using X.subspace.add_mem h1 h2

@[simp, grind =] theorem subspace_flatOrderIsoProdCentral_fst (X : Flat (prodCentral A₁ A₂)) :
    (flatOrderIsoProdCentral A₁ A₂ X).1.subspace =
      X.subspace.comap (LinearMap.inl K V₁ V₂) := by rfl

@[simp, grind =] theorem subspace_flatOrderIsoProdCentral_snd (X : Flat (prodCentral A₁ A₂)) :
    (flatOrderIsoProdCentral A₁ A₂ X).2.subspace =
      X.subspace.comap (LinearMap.inr K V₁ V₂) := by rfl

@[simp, grind =] theorem subspace_flatOrderIsoProdCentral_symm (P : Flat A₁ × Flat A₂) :
    ((flatOrderIsoProdCentral A₁ A₂).symm P).subspace = P.1.subspace.prod P.2.subspace := by rfl

/-- The Möbius function of a direct product of central arrangements factors multiplicatively. -/
theorem mobius_prodCentral (X Y : Flat (prodCentral A₁ A₂)) :
    mobius (prodCentral A₁ A₂) X Y =
      mobius A₁ (flatOrderIsoProdCentral A₁ A₂ X).1 (flatOrderIsoProdCentral A₁ A₂ Y).1 *
      mobius A₂ (flatOrderIsoProdCentral A₁ A₂ X).2 (flatOrderIsoProdCentral A₁ A₂ Y).2 := by
  classical
  rw [mobius_def, mobius_def, mobius_def]
  rw [← OrderIso.mu_map (flatOrderIsoProdCentral A₁ A₂) X Y, ← IncidenceAlgebra.mu_prod_mu]; rfl

theorem mobius_prodCentral_symm (X₁ Y₁ : Flat A₁) (X₂ Y₂ : Flat A₂) :
    mobius (prodCentral A₁ A₂) ((flatOrderIsoProdCentral A₁ A₂).symm (X₁, X₂))
      ((flatOrderIsoProdCentral A₁ A₂).symm (Y₁, Y₂)) = mobius A₁ X₁ Y₁ * mobius A₂ X₂ Y₂ := by
  simpa using mobius_prodCentral A₁ A₂
    ((flatOrderIsoProdCentral A₁ A₂).symm (X₁, X₂)) ((flatOrderIsoProdCentral A₁ A₂).symm (Y₁, Y₂))
end ProdMobius

theorem mobius_essentialize (A : Finset (ℙ K (Dual K V))) (X Y : Flat A) :
    mobius (essentialize A) (flatOrderIsoEssentialize A X) (flatOrderIsoEssentialize A Y) =
      mobius A X Y := by
  classical
  rw [mobius_def, mobius_def]; exact OrderIso.mu_map (flatOrderIsoEssentialize A) X Y

/-- Order isomorphism `Flat (restrictCentral A H) ≃o Set.Ici (Flat.ofHyperplane A hH)`. -/
noncomputable def flatOrderIsoRestrict {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) : Flat (restrictCentral A H) ≃o Set.Ici (Flat.ofHyperplane A hH) where
  toFun Z := ⟨Flat.ofSubspace (Z.subspace.map (hyperplane H).subtype) (by
    classical
    obtain ⟨T, hT, hTZ⟩ := mem_flatFinset_iff.mp Z.subspace_mem_flatFinset
    let S := (A.erase H).filter fun H' ↦ ∃ hne : H' ≠ H, restrictPoint hne ∈ T
    refine mem_flatFinset_iff.mpr ⟨insert H S, Finset.insert_subset hH
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), ?_⟩
    ext v; rw [center_insert, Submodule.mem_inf, mem_center_iff]
    refine ⟨fun ⟨hvH, hvS⟩ ↦ Submodule.mem_map.mpr ⟨⟨v, hvH⟩, ?_, rfl⟩, fun hv ↦ ?_⟩
    · rw [← hTZ, mem_center_iff]; intro K' hK'
      obtain ⟨H', hH'A, hne, rfl⟩ := mem_restrictCentral_iff.mp (hT hK')
      simpa [hyperplane_restrictPoint] using hvS H'
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hH'A⟩, hne, hK'⟩)
    · obtain ⟨⟨u, huH⟩, huZ, rfl⟩ := Submodule.mem_map.mp hv
      refine ⟨huH, fun H' hH'S ↦ ?_⟩
      obtain ⟨_, hne, hmemT⟩ := Finset.mem_filter.mp hH'S
      rw [← hTZ, mem_center_iff] at huZ
      simpa [hyperplane_restrictPoint] using huZ _ hmemT),
    Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr fun _ hv ↦
      let ⟨u, _, hu⟩ := Submodule.mem_map.mp hv; hu ▸ u.property)⟩
  invFun Y := Flat.ofSubspace (Y.val.subspace.comap (hyperplane H).subtype) (by
    classical
    obtain ⟨S, hS, hSY⟩ := mem_flatFinset_iff.mp Y.val.subspace_mem_flatFinset
    refine mem_flatFinset_iff.mpr
      ⟨(S.erase H).attach.image fun x ↦ restrictPoint (Finset.ne_of_mem_erase x.property),
        fun K' hK' ↦ by
          obtain ⟨⟨H', hH'⟩, _, rfl⟩ := Finset.mem_image.mp hK'
          exact mem_restrictCentral_iff.mpr
            ⟨H', hS (Finset.mem_of_mem_erase hH'), Finset.ne_of_mem_erase hH', rfl⟩, ?_⟩
    ext ⟨v, hvH⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, ← hSY, mem_center_iff, mem_center_iff]
    refine ⟨fun h H' hH'S ↦ ?_, fun h K' hK' ↦ ?_⟩
    · by_cases heq : H' = H
      · exact heq ▸ hvH
      · simpa [hyperplane_restrictPoint] using h _ (Finset.mem_image.mpr
          ⟨⟨H', Finset.mem_erase.mpr ⟨heq, hH'S⟩⟩, Finset.mem_attach _ _, rfl⟩)
    · obtain ⟨⟨H', hH'⟩, _, rfl⟩ := Finset.mem_image.mp hK'
      simpa [hyperplane_restrictPoint] using h H' (Finset.mem_of_mem_erase hH'))
  left_inv Z := Flat.ext (by
    ext ⟨v, hv⟩; exact ⟨fun h ↦ let ⟨u, hu, huv⟩ := Submodule.mem_map.mp h
      (show u = ⟨v, hv⟩ from Subtype.ext huv) ▸ hu, Submodule.mem_map_of_mem⟩)
  right_inv Y := Subtype.ext (Flat.ext (by
    ext v; exact ⟨fun h ↦ let ⟨u, hu, huv⟩ := Submodule.mem_map.mp h; huv ▸ hu,
      fun hv ↦ Submodule.mem_map.mpr ⟨⟨v,
          ((Flat.ofHyperplane_le_iff hH).mp Y.property) hv⟩, hv, rfl⟩⟩))
  map_rel_iff' := fun {Z₁ Z₂} ↦
    Submodule.map_le_map_iff_of_injective Subtype.val_injective Z₂.subspace Z₁.subspace

@[simp, grind =] theorem subspace_flatOrderIsoRestrict {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (Z : Flat (restrictCentral A H)) :
    (flatOrderIsoRestrict hH Z).val.subspace = Z.subspace.map (hyperplane H).subtype := by rfl

@[simp, grind =] theorem subspace_flatOrderIsoRestrict_symm {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (Y : Set.Ici (Flat.ofHyperplane A hH)) :
    ((flatOrderIsoRestrict hH).symm Y).subspace =
      Y.val.subspace.comap (hyperplane H).subtype := by rfl

section Weisner
variable {A : Finset (ℙ K (Dual K V))} {X Y a : Flat A}
/-- **Interval Weisner's theorem (join form)** on `Flat A`: if `¬ a ≤ X` (e.g. `X < a`), then
`∑ Z ∈ (Icc X Y).filter (Z ⊔ a = Y), mobius A X Z = 0`. -/
theorem sum_Icc_filter_sup_mobius [DecidablePred fun Z : Flat A ↦ Z ⊔ a = Y] (ha : ¬ a ≤ X) :
    ∑ Z ∈ (Finset.Icc X Y).filter (fun Z ↦ Z ⊔ a = Y), mobius A X Z = 0 := by
  classical
  have h := IncidenceAlgebra.sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ) (a := a) (c := X) (d := Y) ha
  simp only [mobius_def]; convert h

/-- **Weisner's theorem (join form)** on `Flat A`: for `¬ a ≤ X`,
`∑_{Z ⊔ a = Y, X ≤ Z} mobius A X Z = 0`. -/
theorem weisner_sup [DecidableEq (Flat A)] [DecidableLE (Flat A)] (ha : ¬ a ≤ X) :
    ∑ Z ∈ Finset.univ.filter (fun Z ↦ Z ⊔ a = Y ∧ X ≤ Z), mobius A X Z = 0 := by
  have hset : Finset.univ.filter (fun Z : Flat A ↦ Z ⊔ a = Y ∧ X ≤ Z) =
      (Finset.Icc X Y).filter (fun Z ↦ Z ⊔ a = Y) := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨fun ⟨hs, hl⟩ ↦ ⟨⟨hl, hs ▸ le_sup_left⟩, hs⟩, fun ⟨⟨hl, _⟩, hs⟩ ↦ ⟨hs, hl⟩⟩
  rw [hset]; exact sum_Icc_filter_sup_mobius ha

/-- **Interval Weisner's theorem (dual meet form)** on `Flat A`: if `¬ Y ≤ a` (e.g. `a < Y`),
then `∑ Z ∈ (Icc X Y).filter (Z ⊓ a = X), mobius A Z Y = 0`. -/
theorem sum_Icc_filter_inf_mobius [DecidablePred fun Z : Flat A ↦ Z ⊓ a = X] (ha : ¬ Y ≤ a) :
    ∑ Z ∈ (Finset.Icc X Y).filter (fun Z ↦ Z ⊓ a = X), mobius A Z Y = 0 := by
  classical
  have h := IncidenceAlgebra.sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ)
    (a := OrderDual.toDual a) (c := OrderDual.toDual Y) (d := OrderDual.toDual X)
    (show ¬ OrderDual.toDual a ≤ _ from ha)
  refine (Finset.sum_bij (fun Z _ ↦ OrderDual.toDual Z)
    (fun Z hZ ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hZ ⊢
      exact ⟨⟨hZ.1.2, hZ.1.1⟩, congrArg OrderDual.toDual hZ.2⟩)
    (fun _ _ _ _ heq ↦ OrderDual.toDual.injective heq)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hw
      exact ⟨OrderDual.ofDual w, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hw.1.2, hw.1.1⟩, congrArg OrderDual.ofDual hw.2⟩, rfl⟩)
    (fun Z _ ↦ by rw [mobius_def, IncidenceAlgebra.mu_toDual])).trans h

/-- **Weisner's theorem (dual meet form)** on `Flat A`: for `¬ Y ≤ a`,
`∑_{Z ⊓ a = X, Z ≤ Y} mobius A Z Y = 0`. -/
theorem weisner_inf [DecidableEq (Flat A)] [DecidableLE (Flat A)] (ha : ¬ Y ≤ a) :
    ∑ Z ∈ Finset.univ.filter (fun Z ↦ Z ⊓ a = X ∧ Z ≤ Y), mobius A Z Y = 0 := by
  have hset : Finset.univ.filter (fun Z : Flat A ↦ Z ⊓ a = X ∧ Z ≤ Y) =
      (Finset.Icc X Y).filter (fun Z ↦ Z ⊓ a = X) := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨fun ⟨hi, hl⟩ ↦ ⟨⟨hi ▸ inf_le_left, hl⟩, hi⟩, fun ⟨⟨_, hl⟩, hi⟩ ↦ ⟨hi, hl⟩⟩
  rw [hset]; exact sum_Icc_filter_inf_mobius ha
end Weisner
end Mobius

/-! ### 2. Central characteristic polynomial and deletion–restriction -/

section CharPolyCentral
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private lemma eq_mobius_bot_of_sum_Icc {A : Finset (ℙ K (Dual K V))} (g : Flat A → ℤ)
    [DecidableEq (Flat A)]
    (hsum : ∀ X : Flat A, ∑ Z ∈ Finset.Icc (⊥ : Flat A) X, g Z = if X = ⊥ then 1 else 0)
    (Y : Flat A) : mobius A ⊥ Y = g Y := by
  induction hn : (Finset.Icc (⊥ : Flat A) Y).card using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
    by_cases hbot : Y = ⊥
    · subst hbot; have h1 := hsum ⊥
      rw [Finset.Icc_self, Finset.sum_singleton, ite_eq_left rfl] at h1; rw [mobius_self, h1]
    · have h0 := hsum Y; rw [ite_eq_right hbot, ← Finset.insert_right_Ico (bot_le (a := Y)),
        Finset.sum_insert Finset.right_notMem_Ico] at h0
      rw [mobius_eq_neg_sum_Ico (lt_of_le_of_ne bot_le (Ne.symm hbot))]
      have heq_sum : ∑ Z ∈ Finset.Ico (⊥ : Flat A) Y, mobius A ⊥ Z =
          ∑ Z ∈ Finset.Ico (⊥ : Flat A) Y, g Z := Finset.sum_congr rfl fun Z hZ ↦
        ih _ (hn ▸ Finset.card_lt_card
          (Finset.Icc_ssubset_Icc_right bot_le le_rfl (Finset.mem_Ico.mp hZ).2)) Z rfl
      rw [heq_sum]; omega

/-- Pointwise deletion–restriction identity for the Möbius function on `Flat A`: deleting `H ∈ A`
and restricting to `H` decomposes `mobius A ⊥ Y` on every flat. -/
theorem mobius_deletion_restriction {A : Finset (ℙ K (Dual K V))} [DecidableEq (ℙ K (Dual K V))]
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (Y : Flat A)
    [Decidable (Y.subspace ∈ flatFinset (A.erase H))] [Decidable (Y.subspace ≤ hyperplane H)] :
    mobius A ⊥ Y =
      (if h₁ : Y.subspace ∈ flatFinset (A.erase H) then
          mobius (A.erase H) ⊥ (Flat.ofSubspace Y.subspace h₁) else 0) -
      (if h₂ : Y.subspace ≤ hyperplane H then
          mobius (restrictCentral A H) ⊥ ((flatOrderIsoRestrict hH).symm
            ⟨Y, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr h₂)⟩) else 0) := by
  classical
  let g₁ : Flat A → ℤ := fun Z ↦ if h₁ : Z.subspace ∈ flatFinset (A.erase H) then
    mobius (A.erase H) ⊥ (Flat.ofSubspace Z.subspace h₁) else 0
  let g₂ : Flat A → ℤ := fun Z ↦ if h₂ : Z.subspace ≤ hyperplane H then
    mobius (restrictCentral A H) ⊥ ((flatOrderIsoRestrict hH).symm
      ⟨Z, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr h₂)⟩) else 0
  convert eq_mobius_bot_of_sum_Icc (fun Z ↦ g₁ Z - g₂ Z) (fun X ↦ ?_) Y
  rw [Finset.sum_sub_distrib]
  let X' : Flat (A.erase H) :=
    Flat.ofSubspace _ (center_localize_mem_flatFinset (A.erase H) X.subspace)
  have h1 : ∑ Z ∈ Finset.Icc (⊥ : Flat A) X, g₁ Z =
      if X = ⊥ ∨ X = Flat.ofHyperplane A hH then 1 else 0 := by
    have hfilt : ∑ Z ∈ Finset.Icc (⊥ : Flat A) X, g₁ Z =
        ∑ W ∈ Finset.Icc (⊥ : Flat (A.erase H)) X', mobius (A.erase H) ⊥ W :=
      (Finset.sum_subset (Finset.filter_subset (fun Z : Flat A ↦
          Z.subspace ∈ flatFinset (A.erase H)) _) fun Z hZI hZ ↦
        dite_eq_right fun hm ↦ hZ (Finset.mem_filter.mpr ⟨hZI, hm⟩)).symm.trans
      (Finset.sum_bij (fun Z hZ ↦ Flat.ofSubspace Z.subspace (Finset.mem_filter.mp hZ).2)
        (fun Z hZ ↦ Finset.mem_Icc.mpr ⟨bot_le, Flat.le_iff.mpr ((center_mono (localize_antitone
          (A.erase H) (Flat.le_iff.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hZ).1).2))).trans_eq
          (mem_flatFinset_iff_center_localize.mp (Finset.mem_filter.mp hZ).2))⟩)
        (fun _ _ _ _ heq ↦ Flat.ext (by simpa using congrArg Flat.subspace heq))
        (fun W hW ↦ by
          obtain ⟨S, hS, hSW⟩ := mem_flatFinset_iff.mp W.subspace_mem_flatFinset
          exact ⟨Flat.ofSubspace W.subspace (mem_flatFinset_iff.mpr
            ⟨S, hS.trans (Finset.erase_subset _ _), hSW⟩), Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨bot_le, Flat.le_iff.mpr ((le_center_localize (A.erase H)
              X.subspace).trans (Flat.le_iff.mp (Finset.mem_Icc.mp hW).2))⟩,
              W.subspace_mem_flatFinset⟩, Flat.ext rfl⟩)
        (fun Z hZ ↦ dite_eq_left (Finset.mem_filter.mp hZ).2))
    rw [hfilt, sum_mobius_Icc]
    have hiff : (⊥ : Flat (A.erase H)) = X' ↔ X = ⊥ ∨ X = Flat.ofHyperplane A hH := by
      rw [← center_localize_erase_eq_top_iff hH X]
      exact ⟨fun h ↦ (congrArg Flat.subspace h).symm, fun h ↦ Flat.ext h.symm⟩
    simp [hiff]
  have h2 : ∑ Z ∈ Finset.Icc (⊥ : Flat A) X, g₂ Z =
      if X = Flat.ofHyperplane A hH then 1 else 0 := by
    by_cases hHX : X.subspace ≤ hyperplane H
    · let X'' := (flatOrderIsoRestrict hH).symm
        ⟨X, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr hHX)⟩
      have hfilt : ∑ Z ∈ Finset.Icc (⊥ : Flat A) X, g₂ Z =
          ∑ W ∈ Finset.Icc (⊥ : Flat (restrictCentral A H)) X'',
            mobius (restrictCentral A H) ⊥ W :=
        (Finset.sum_subset (Finset.filter_subset (fun Z : Flat A ↦ Z.subspace ≤ hyperplane H) _)
          fun Z hZI hZ ↦ dite_eq_right fun hl ↦ hZ (Finset.mem_filter.mpr ⟨hZI, hl⟩)).symm.trans
        (Finset.sum_bij (fun Z hZ ↦ (flatOrderIsoRestrict hH).symm
            ⟨Z, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr (Finset.mem_filter.mp hZ).2)⟩)
          (fun Z hZ ↦ Finset.mem_Icc.mpr ⟨bot_le, (flatOrderIsoRestrict hH).symm.map_rel_iff.mpr
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hZ).1).2⟩)
          (fun _ _ _ _ heq ↦ congrArg Subtype.val ((flatOrderIsoRestrict hH).symm.injective heq))
          (fun W hW ↦ by
            have hle := (flatOrderIsoRestrict hH).map_rel_iff.mpr (Finset.mem_Icc.mp hW).2
            rw [OrderIso.apply_symm_apply] at hle
            exact ⟨(flatOrderIsoRestrict hH W).val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨bot_le, hle⟩, (Flat.ofHyperplane_le_iff hH).mp
                (Set.mem_Ici.mp (flatOrderIsoRestrict hH W).property)⟩, by simp⟩)
          (fun Z hZ ↦ dite_eq_left (Finset.mem_filter.mp hZ).2))
      rw [hfilt, sum_mobius_Icc]
      have hbot_img : (flatOrderIsoRestrict hH ⊥).val = Flat.ofHyperplane A hH := Flat.ext (by simp)
      have hiff : (⊥ : Flat (restrictCentral A H)) = X'' ↔ X = Flat.ofHyperplane A hH :=
        ⟨fun h ↦ by simpa [X'', hbot_img] using (congrArg (fun W ↦
            (flatOrderIsoRestrict hH W).val) h).symm,
          fun h ↦ (flatOrderIsoRestrict hH).injective
            (Subtype.ext (by rw [hbot_img, OrderIso.apply_symm_apply]; exact h.symm))⟩
      simp [hiff]
    · rw [ite_eq_right (show X ≠ Flat.ofHyperplane A hH from fun h ↦
        hHX (by rw [h, Flat.subspace_ofHyperplane]))]
      exact Finset.sum_eq_zero fun Z hZ ↦
        dite_eq_right fun hZH ↦ hHX ((Flat.le_iff.mp (Finset.mem_Icc.mp hZ).2).trans hZH)
  rw [h1, h2]
  have hHneBot : Flat.ofHyperplane A hH ≠ ⊥ := fun h ↦ by
    have := congrArg Flat.rank h; simp at this
  by_cases hbot : X = ⊥
  · subst hbot; simp [hHneBot.symm]
  · by_cases hfl : X = Flat.ofHyperplane A hH <;> simp [hbot, hfl, hHneBot]

/-- Characteristic polynomial `χ(A, t) = ∑_{X ∈ L(A)} μ(⊥, X) t^{finrank K X}` of a central
arrangement `A` in a vector space `V`. -/
noncomputable def charPolyCentral (A : Finset (ℙ K (Dual K V))) : Polynomial ℤ :=
  ∑ X : Flat A, C (mobius A ⊥ X) * Polynomial.X ^ (finrank K X.subspace)

lemma charPolyCentral_def (A : Finset (ℙ K (Dual K V))) :
    charPolyCentral A = ∑ X : Flat A, C (mobius A ⊥ X) * Polynomial.X ^ (finrank K X.subspace) := by
  rfl

@[simp] theorem charPolyCentral_empty :
    charPolyCentral (∅ : Finset (ℙ K (Dual K V))) = Polynomial.X ^ (finrank K V) := by
  rw [charPolyCentral_def]
  have huniv : (Finset.univ : Finset (Flat (∅ : Finset (ℙ K (Dual K V))))) = {⊥} := by
    ext X; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    obtain ⟨S, hS, hSX⟩ := mem_flatFinset_iff.mp X.subspace_mem_flatFinset
    rw [Finset.subset_empty.mp hS, center_empty] at hSX; exact Flat.ext hSX.symm
  rw [huniv, Finset.sum_singleton, mobius_self, map_one, one_mul, Flat.subspace_bot, finrank_top]

@[simp] theorem charPolyCentral_mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    charPolyCentral (mapCentral e A) = charPolyCentral A := by
  rw [charPolyCentral_def, charPolyCentral_def]
  refine (Fintype.sum_equiv (flatOrderIsoMapCentral e A).toEquiv _ _ fun X ↦ ?_).symm
  have hbot : flatOrderIsoMapCentral e A ⊥ = ⊥ := map_bot (flatOrderIsoMapCentral e A)
  have hdim : finrank K (flatOrderIsoMapCentral e A X).subspace = finrank K X.subspace := by
    rw [subspace_flatOrderIsoMapCentral]; exact (e.submoduleMap X.subspace).finrank_eq.symm
  change _ = C (mobius (mapCentral e A) ⊥ (flatOrderIsoMapCentral e A X)) *
    Polynomial.X ^ finrank K (flatOrderIsoMapCentral e A X).subspace
  rw [← hbot, mobius_mapCentral, hdim]

/-- Deletion–restriction formula for the characteristic polynomial: for `H ∈ A`,
`χ(A, t) = χ(A \ {H}, t) - χ(A^H, t)`. -/
theorem charPolyCentral_eq_sub {A : Finset (ℙ K (Dual K V))} [DecidableEq (ℙ K (Dual K V))]
    {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    charPolyCentral A = charPolyCentral (A.erase H) - charPolyCentral (restrictCentral A H) := by
  classical
  rw [charPolyCentral_def, charPolyCentral_def, charPolyCentral_def]
  have hpt : ∀ Y : Flat A,
      C (mobius A ⊥ Y) * Polynomial.X ^ finrank K Y.subspace =
      C (if h₁ : Y.subspace ∈ flatFinset (A.erase H) then
          mobius (A.erase H) ⊥ (Flat.ofSubspace Y.subspace h₁) else 0) *
        Polynomial.X ^ finrank K Y.subspace -
      C (if h₂ : Y.subspace ≤ hyperplane H then
          mobius (restrictCentral A H) ⊥ ((flatOrderIsoRestrict hH).symm
            ⟨Y, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr h₂)⟩) else 0) *
        Polynomial.X ^ finrank K Y.subspace := fun Y ↦ by
    rw [mobius_deletion_restriction hH Y, map_sub, sub_mul]
  rw [Finset.sum_congr rfl fun Y _ ↦ hpt Y, Finset.sum_sub_distrib]; congr 1
  · refine ((Finset.sum_subset (Finset.filter_subset (fun Y : Flat A ↦
        Y.subspace ∈ flatFinset (A.erase H)) Finset.univ) fun Y _ hY ↦ by
      have hn : Y.subspace ∉ flatFinset (A.erase H) := fun hm ↦
        hY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      simp [hn]).symm).trans (Finset.sum_bij (fun Y hY ↦
        Flat.ofSubspace Y.subspace (Finset.mem_filter.mp hY).2) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Flat.ext (by simpa using congrArg Flat.subspace heq))
      (fun W _ ↦ by
        obtain ⟨S, hS, hSW⟩ := mem_flatFinset_iff.mp W.subspace_mem_flatFinset
        exact ⟨Flat.ofSubspace W.subspace (mem_flatFinset_iff.mpr
          ⟨S, hS.trans (Finset.erase_subset _ _), hSW⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.subspace_mem_flatFinset⟩, Flat.ext rfl⟩)
      (fun Y hY ↦ by rw [dite_eq_left (Finset.mem_filter.mp hY).2, Flat.subspace_ofSubspace]))
  · refine ((Finset.sum_subset (Finset.filter_subset (fun Y : Flat A ↦
        Y.subspace ≤ hyperplane H) Finset.univ) fun Y _ hY ↦ by
      have hn : ¬ Y.subspace ≤ hyperplane H := fun hl ↦
        hY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      simp [hn]).symm).trans (Finset.sum_bij (fun (W : Flat (restrictCentral A H)) _ ↦
        (flatOrderIsoRestrict hH W).val)
      (fun W _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Flat.ofHyperplane_le_iff hH).mp (Set.mem_Ici.mp (flatOrderIsoRestrict hH W).property)⟩)
      (fun _ _ _ _ heq ↦ (flatOrderIsoRestrict hH).injective (Subtype.ext heq))
      (fun Y hY ↦ ⟨(flatOrderIsoRestrict hH).symm ⟨Y, Set.mem_Ici.mpr
          ((Flat.ofHyperplane_le_iff hH).mpr (Finset.mem_filter.mp hY).2)⟩, Finset.mem_univ _,
        congrArg Subtype.val ((flatOrderIsoRestrict hH).apply_symm_apply _)⟩)
      (fun W _ ↦ by
        have hle := (Flat.ofHyperplane_le_iff hH).mp (Set.mem_Ici.mp
            (flatOrderIsoRestrict hH W).property)
        rw [dite_eq_left hle]; congr 1
        · congr 2; exact ((flatOrderIsoRestrict hH).symm_apply_apply W).symm
        · rw [subspace_flatOrderIsoRestrict, Submodule.finrank_map_subtype_eq])).symm

theorem eval_one_charPolyCentral_of_nonempty {A : Finset (ℙ K (Dual K V))} (hA : A.Nonempty) :
    (charPolyCentral A).eval 1 = 0 := by
  rw [charPolyCentral_def, show Polynomial.eval (1 : ℤ) _ =
    Polynomial.eval₂ (RingHom.id ℤ) 1 _ from rfl, Polynomial.eval₂_finsetSum]
  have huniv : (Finset.univ : Finset (Flat A)) = Finset.Icc ⊥ ⊤ := by ext X; simp
  have hterm : ∀ X : Flat A,
      (C (mobius A ⊥ X) * Polynomial.X ^ finrank K X.subspace).eval₂ (RingHom.id ℤ) 1 =
        mobius A ⊥ X := fun X ↦ by simp
  rw [huniv, Finset.sum_congr rfl fun X _ ↦ hterm X]
  obtain ⟨H, hH⟩ := hA
  exact sum_mobius_Icc_of_ne fun h ↦ by
    have h1 := Flat.rank_mono (le_top (a := Flat.ofHyperplane A hH)); rw [← h] at h1; simp at h1

/-- Localization Möbius identity: `∑_{X ∈ L(A)} μ(X, ⊤) χ(A_X, t) = μ(⊥, ⊤) t^{dim(center A)}`. -/
theorem sum_mobius_charPolyCentral_localize (A : Finset (ℙ K (Dual K V))) :
    ∑ X : Flat A, C (mobius A X ⊤) * charPolyCentral (localize A X.subspace) =
      C (mobius A ⊥ ⊤) * Polynomial.X ^ (finrank K (center A)) := by
  have hloc : ∀ X : Flat A, charPolyCentral (localize A X.subspace) =
      ∑ Z ∈ Finset.Icc (⊥ : Flat A) X, C (mobius A ⊥ Z) * Polynomial.X ^ finrank K Z.subspace :=
    fun X ↦ by
      rw [charPolyCentral_def]
      refine Finset.sum_bij (fun Y _ ↦ ((flatOrderIsoLocalize A X).symm Y).val)
        (fun Y _ ↦ Finset.mem_Icc.mpr ⟨bot_le, ((flatOrderIsoLocalize A X).symm Y).property⟩)
        (fun _ _ _ _ heq ↦ (flatOrderIsoLocalize A X).symm.injective (Subtype.ext heq))
        (fun Z hZ ↦ ⟨flatOrderIsoLocalize A X ⟨Z, (Finset.mem_Icc.mp hZ).2⟩, Finset.mem_univ _,
          by simp⟩)
        (fun Y _ ↦ by
          have hbot : flatOrderIsoLocalize A X ⟨⊥, Set.mem_Iic.mpr bot_le⟩ = ⊥ := Flat.ext rfl
          have hY := (flatOrderIsoLocalize A X).apply_symm_apply Y
          rw [← hbot, ← hY, mobius_interval_localize A X bot_le
            ((flatOrderIsoLocalize A X).symm Y).property, hY, subspace_flatOrderIsoLocalize_symm])
  simp_rw [hloc, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := (Finset.univ : Finset (Flat A))) (s' := fun Z ↦ Finset.Icc Z ⊤)
    fun _ _ ↦ by simp only [Finset.mem_univ, Finset.mem_Icc, true_and, bot_le, le_top, and_true]]
  simp_rw [← Finset.sum_mul, ← map_sum]
  classical
  rw [Finset.sum_eq_single (⊤ : Flat A)]
  · rw [sum_mobius_Icc_left, ite_eq_left rfl, map_one, one_mul, Flat.subspace_top]
  · intro Z _ hZ; rw [sum_mobius_Icc_left_of_ne hZ, map_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

section FiniteCentral
variable [Module.Finite K V]

/-- Splitting off the center: `χ(A, t) = t^{dim(center A)} * χ(ess(A), t)`. -/
theorem charPolyCentral_essentialize (A : Finset (ℙ K (Dual K V))) :
    charPolyCentral A =
      Polynomial.X ^ (finrank K (center A)) * charPolyCentral (essentialize A) := by
  rw [charPolyCentral_def, charPolyCentral_def, Finset.mul_sum]
  refine Fintype.sum_equiv (flatOrderIsoEssentialize A).toEquiv _ _ fun X ↦ ?_
  have hbot : flatOrderIsoEssentialize A ⊥ = ⊥ := map_bot (flatOrderIsoEssentialize A)
  have hdim : finrank K X.subspace =
      finrank K (center A) + finrank K (flatOrderIsoEssentialize A X).subspace := by
    let f : ↥X.subspace →ₗ[K] V ⧸ center A := (center A).mkQ.comp X.subspace.subtype
    have hrange : LinearMap.range f = (flatOrderIsoEssentialize A X).subspace := by
      rw [subspace_flatOrderIsoEssentialize]; ext q; simp [f, Submodule.mem_map]
    let e : ↥(LinearMap.ker f) ≃ₗ[K] ↥(center A) :=
      { toFun := fun x ↦ ⟨x.val.val, (Submodule.Quotient.mk_eq_zero _).mp x.property⟩
        invFun := fun c ↦ ⟨⟨c.val, X.center_le_subspace c.property⟩,
          (Submodule.Quotient.mk_eq_zero _).mpr c.property⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker f; rw [hrange, e.finrank_eq] at hrn; omega
  change C (mobius A ⊥ X) * Polynomial.X ^ finrank K X.subspace =
    Polynomial.X ^ finrank K (center A) *
      (C (mobius (essentialize A) ⊥ (flatOrderIsoEssentialize A X)) *
        Polynomial.X ^ finrank K (flatOrderIsoEssentialize A X).subspace)
  rw [← hbot, mobius_essentialize, hdim, pow_add]; ring

theorem coeff_charPolyCentral_finrank (A : Finset (ℙ K (Dual K V))) :
    (charPolyCentral A).coeff (finrank K V) = 1 := by
  classical
  rw [charPolyCentral_def, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (⊥ : Flat A)]
  · rw [Polynomial.lcoeff_apply, mobius_self, map_one, one_mul, Flat.subspace_bot, finrank_top,
      Polynomial.coeff_X_pow_self]
  · intro X _ hX
    have hlt : finrank K X.subspace < finrank K V := by
      rw [← finrank_top (R := K) (M := V)]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top fun h ↦ hX (Flat.ext h))
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right (Ne.symm (ne_of_lt hlt))]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem coeff_charPolyCentral_of_gt (A : Finset (ℙ K (Dual K V))) {k : ℕ} (hk : finrank K V < k) :
    (charPolyCentral A).coeff k = 0 := by
  rw [charPolyCentral_def, ← Polynomial.lcoeff_apply, map_sum]
  exact Finset.sum_eq_zero fun X _ ↦ by
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right (ne_of_gt (lt_of_le_of_lt (Submodule.finrank_le X.subspace) hk))]

@[simp] theorem natDegree_charPolyCentral (A : Finset (ℙ K (Dual K V))) :
    (charPolyCentral A).natDegree = finrank K V :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
      coeff_charPolyCentral_of_gt A hk)
    (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_charPolyCentral_finrank]; exact one_ne_zero))

theorem monic_charPolyCentral (A : Finset (ℙ K (Dual K V))) : (charPolyCentral A).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_charPolyCentral,
    coeff_charPolyCentral_finrank]

theorem charPolyCentral_ne_zero (A : Finset (ℙ K (Dual K V))) : charPolyCentral A ≠ 0 :=
  (monic_charPolyCentral A).ne_zero

@[simp] theorem charPolyCentral_singleton (H : ℙ K (Dual K V)) :
    charPolyCentral ({H} : Finset (ℙ K (Dual K V))) =
      Polynomial.X ^ (finrank K V - 1) * (Polynomial.X - 1) := by
  classical
  have hsub := charPolyCentral_eq_sub (A := ({H} : Finset (ℙ K (Dual K V)))) (H := H)
    (Finset.mem_singleton_self H)
  have hrest : restrictCentral ({H} : Finset (ℙ K (Dual K V))) H = ∅ := by
    ext K'; simp only [mem_restrictCentral_iff, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_exists]; rintro H' ⟨rfl, hne, _⟩; exact hne rfl
  rw [Finset.erase_singleton, hrest, charPolyCentral_empty, charPolyCentral_empty] at hsub
  have hdim : 1 + finrank K (hyperplane H) = finrank K V := by
    simpa [finrank_quotient_hyperplane H] using
      Submodule.finrank_quotient_add_finrank (hyperplane H)
  rw [hsub, show finrank K (hyperplane H) = finrank K V - 1 by omega]
  set d := finrank K V - 1; rw [show finrank K V = d + 1 by omega, pow_succ]; ring

theorem charPolyCentral_of_card_two {A : Finset (ℙ K (Dual K V))} (hcard : A.card = 2) :
    charPolyCentral A = Polynomial.X ^ (finrank K V - 2) * (Polynomial.X - 1) ^ 2 := by
  classical
  obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have herase : ({H₁, H₂} : Finset _).erase H₁ = {H₂} := by
    ext H; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_left hn, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
  have hrest : restrictCentral ({H₁, H₂} : Finset _) H₁ = {restrictPoint hne.symm} := by
    ext K'; simp only [mem_restrictCentral_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨H', hH', hn', hEq⟩ ↦
      hH'.elim (fun h ↦ (hn' h).elim) fun h ↦ by subst h; exact hEq.symm,
      fun h ↦ ⟨H₂, Or.inr rfl, hne.symm, h.symm⟩⟩
  have hdim1 : finrank K (hyperplane H₁) = finrank K V - 1 := by
    have := Submodule.finrank_quotient_add_finrank (hyperplane H₁)
    rw [finrank_quotient_hyperplane H₁] at this; omega
  have hdim2 : 1 ≤ finrank K (hyperplane H₁) := by
    have := Submodule.finrank_quotient_add_finrank (hyperplane (restrictPoint hne.symm))
    rw [finrank_quotient_hyperplane (restrictPoint hne.symm)] at this; omega
  rw [charPolyCentral_eq_sub (Finset.mem_insert_self H₁ {H₂}), herase, hrest,
    charPolyCentral_singleton, charPolyCentral_singleton, hdim1]
  set d := finrank K V - 2
  rw [show finrank K V - 1 - 1 = d by omega, show finrank K V - 1 = d + 1 by omega, pow_succ]; ring
end FiniteCentral

/-- The characteristic polynomial is multiplicative on direct products of central arrangements. -/
@[simp] theorem charPolyCentral_prodCentral {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module.Finite K V₁] [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    (A₁ : Finset (ℙ K (Dual K V₁))) (A₂ : Finset (ℙ K (Dual K V₂))) :
    charPolyCentral (prodCentral A₁ A₂) = charPolyCentral A₁ * charPolyCentral A₂ := by
  rw [charPolyCentral_def, charPolyCentral_def, charPolyCentral_def, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (flatOrderIsoProdCentral A₁ A₂).symm.toEquiv _ _ fun P ↦ ?_).symm
  have hbot : (flatOrderIsoProdCentral A₁ A₂).symm (⊥, ⊥) = ⊥ :=
    map_bot (flatOrderIsoProdCentral A₁ A₂).symm
  have hdim : finrank K ((flatOrderIsoProdCentral A₁ A₂).symm P).subspace =
      finrank K P.1.subspace + finrank K P.2.subspace := by
    rw [subspace_flatOrderIsoProdCentral_symm]
    exact (Submodule.prodEquiv P.1.subspace P.2.subspace).finrank_eq.trans Module.finrank_prod
  change C (mobius A₁ ⊥ P.1) * Polynomial.X ^ finrank K P.1.subspace *
      (C (mobius A₂ ⊥ P.2) * Polynomial.X ^ finrank K P.2.subspace) =
    C (mobius (prodCentral A₁ A₂) ⊥ ((flatOrderIsoProdCentral A₁ A₂).symm P)) *
      Polynomial.X ^ finrank K ((flatOrderIsoProdCentral A₁ A₂).symm P).subspace
  rw [← hbot, mobius_prodCentral_symm, hdim, map_mul, pow_add]; ring
end CharPolyCentral

/-! ### 3. Affine intersection poset, `charPolyAffine`, and coning formula -/

section AffineFlatBasic
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The affine hyperplane `{v : V | h.1 v = h.2}` cut out by `(h.1, h.2) : (V →ₗ[K] K) × K`. -/
def affineHyperplaneSet (h : (V →ₗ[K] K) × K) : Set V := {v : V | h.1 v = h.2}

lemma affineHyperplaneSet_def (h : (V →ₗ[K] K) × K) :
    affineHyperplaneSet h = {v : V | h.1 v = h.2} := by rfl

@[simp, grind =] theorem mem_affineHyperplaneSet_iff {h : (V →ₗ[K] K) × K} {v : V} :
    v ∈ affineHyperplaneSet h ↔ h.1 v = h.2 := by rfl

/-- Direction subspace of a nonempty intersection `X = ⋂ i ∈ S, {v | (A i).1 v = (A i).2}`. -/
theorem vectorSpan_affineFlat_eq_iInf_ker {A : ι → (V →ₗ[K] K) × K} {S : Finset ι} {X : Set V}
    (hne : X.Nonempty) (hX : (⋂ i ∈ S, affineHyperplaneSet (A i)) = X) :
    vectorSpan K X = ⨅ i ∈ S, LinearMap.ker (A i).1 := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hmem : ∀ v ∈ X, ∀ i ∈ S, (A i).1 v = (A i).2 := fun v hv i hi ↦
    mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp (hX.symm ▸ hv) i hi)
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]; rintro w ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hi
    simp [vsub_eq_sub, hmem x hx i hi, hmem y hy i hi]
  · intro w hw
    have hw' : v₀ + w ∈ X := by
      rw [← hX]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have h0 := LinearMap.mem_ker.mp
        ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hw i) hi)
      rw [mem_affineHyperplaneSet_iff, map_add, hmem v₀ hv₀ i hi, h0, add_zero]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan K hw' hv₀

private lemma span_homog_eq_center_coneSub {A : ι → (V →ₗ[K] K) × K} {S : Finset ι}
    (hS : ∀ i ∈ S, (A i).1 ≠ 0) {X : Set V} (hne : X.Nonempty)
    (hX : (⋂ i ∈ S, affineHyperplaneSet (A i)) = X) :
    let T : Finset (ℙ K (Dual K (V × K))) := by
      classical exact S.attach.image fun x ↦
        Projectivization.mk K (coneForm (A x.val)) (coneForm_ne_zero (hS x.val x.property))
    Submodule.span K ((fun v : V ↦ (v, (1 : K))) '' X) = center T := by
  classical
  intro T; obtain ⟨v₀, hv₀⟩ := hne
  have hmemX : ∀ v ∈ X, ∀ i ∈ S, (A i).1 v = (A i).2 := fun v hv i hi ↦
    mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp (hX.symm ▸ hv) i hi)
  have hmemT : ∀ p : V × K, p ∈ center T ↔ ∀ i ∈ S, (A i).1 p.1 = (A i).2 * p.2 := fun p ↦ by
    rw [mem_center_iff]
    exact ⟨fun h i hi ↦ by
      have hp := h _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
      rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply] at hp; exact sub_eq_zero.mp hp,
      fun h H hH ↦ by
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hH
        rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply, h i hi, sub_self]⟩
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, hmemT]; intro i hi; simp [hmemX v hv i hi]
  · rintro ⟨v, z⟩ hp; rw [hmemT] at hp; by_cases hz : z = 0
    · subst hz
      have hv_in : v₀ + v ∈ X := by
        rw [← hX]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
        have h0 : (A i).1 v = 0 := by simpa using hp i hi
        rw [mem_affineHyperplaneSet_iff, map_add, hmemX v₀ hv₀ i hi, h0, add_zero]
      have h1 : (v₀ + v, (1 : K)) ∈ Submodule.span K ((fun u : V ↦ (u, (1 : K))) '' X) :=
        Submodule.subset_span ⟨v₀ + v, hv_in, rfl⟩
      have h2 : (v₀, (1 : K)) ∈ Submodule.span K ((fun u : V ↦ (u, (1 : K))) '' X) :=
        Submodule.subset_span ⟨v₀, hv₀, rfl⟩
      simpa using Submodule.sub_mem _ h1 h2
    · have hv_in : z⁻¹ • v ∈ X := by
        rw [← hX]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
        rw [mem_affineHyperplaneSet_iff, map_smul, smul_eq_mul, hp i hi]; field_simp [hz]
      have h1 : (z⁻¹ • v, (1 : K)) ∈ Submodule.span K ((fun u : V ↦ (u, (1 : K))) '' X) :=
        Submodule.subset_span ⟨z⁻¹ • v, hv_in, rfl⟩
      simpa [smul_smul, mul_inv_cancel₀ hz] using Submodule.smul_mem _ z h1

private lemma slice_span_homog {A : ι → (V →ₗ[K] K) × K} {S : Finset ι}
    (hS : ∀ i ∈ S, (A i).1 ≠ 0) {X : Set V} (hne : X.Nonempty)
    (hX : (⋂ i ∈ S, affineHyperplaneSet (A i)) = X) :
    {v : V | (v, (1 : K)) ∈ Submodule.span K ((fun u : V ↦ (u, (1 : K))) '' X)} = X := by
  classical
  rw [span_homog_eq_center_coneSub hS hne hX]; ext v
  change (v, (1 : K)) ∈ center _ ↔ v ∈ X; rw [mem_center_iff, ← hX, Set.mem_iInter₂]
  exact ⟨fun h i hi ↦ by
    have hp := h _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
    rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply, mul_one, sub_eq_zero] at hp; exact hp,
    fun h H hH ↦ by
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hH
      rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply, mul_one,
        mem_affineHyperplaneSet_iff.mp (h i hi), sub_self]⟩
end AffineFlatBasic

section AffineFlatPoset
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

section AffineDefs
variable (A : ι → (V →ₗ[K] K) × K)
/-- The finite set of all nonempty intersections of nonzero affine hyperplanes in `A`. -/
noncomputable def affineFlatFinset : Finset (Set V) := by
  classical
  exact ((Finset.univ : Finset ι).powerset.image fun S ↦
    ⋂ i ∈ S.filter (fun i ↦ (A i).1 ≠ 0), affineHyperplaneSet (A i)).filter Set.Nonempty

lemma affineFlatFinset_def [DecidableEq (Set V)] [DecidablePred fun i : ι ↦ (A i).1 ≠ 0]
    [DecidablePred (Set.Nonempty : Set V → Prop)] :
    affineFlatFinset A = ((Finset.univ : Finset ι).powerset.image fun S ↦
      ⋂ i ∈ S.filter (fun i ↦ (A i).1 ≠ 0), affineHyperplaneSet (A i)).filter Set.Nonempty := by
  classical
  ext X; simp [affineFlatFinset]

theorem univ_mem_affineFlatFinset : (Set.univ : Set V) ∈ affineFlatFinset A := by
  classical
  simp only [affineFlatFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset,
    Finset.subset_univ, true_and]
  exact ⟨⟨∅, by simp⟩, ⟨0, trivial⟩⟩

/-- The intersection poset `L(A)` of an affine hyperplane arrangement `A` (reverse inclusion). -/
@[expose] def AffineFlat : Type _ := {X : (Set V)ᵒᵈ // OrderDual.ofDual X ∈ affineFlatFinset A}

/-- Finite type instance on the affine intersection poset `AffineFlat A`. -/
noncomputable instance instFintypeAffineFlat : Fintype (AffineFlat A) :=
  Fintype.ofEquiv {X : Set V // X ∈ affineFlatFinset A}
    { toFun := fun X ↦ ⟨OrderDual.toDual X.val, X.property⟩,
      invFun := fun X ↦ ⟨OrderDual.ofDual X.val, X.property⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }

/-- Partial order on `AffineFlat A` ordered by reverse inclusion. -/
instance instPartialOrderAffineFlat : PartialOrder (AffineFlat A) := Subtype.partialOrder _

/-- Bottom element of `AffineFlat A`, corresponding to the ambient space `Set.univ`. -/
instance instOrderBotAffineFlat : OrderBot (AffineFlat A) where
  bot := ⟨OrderDual.toDual Set.univ, univ_mem_affineFlatFinset A⟩
  bot_le _ := Set.subset_univ _

/-- Locally finite order structure on `AffineFlat A`. -/
noncomputable instance instLocallyFiniteOrderAffineFlat : LocallyFiniteOrder (AffineFlat A) := by
  classical exact Fintype.toLocallyFiniteOrder

/-- The integer-valued Möbius function on the affine intersection poset `AffineFlat A`. -/
noncomputable def affineMobius (X Y : AffineFlat A) : ℤ := by
  classical exact (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (AffineFlat A)) X Y

lemma affineMobius_def [DecidableEq (AffineFlat A)] (X Y : AffineFlat A) :
    affineMobius A X Y = (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (AffineFlat A)) X Y :=
  mu_congr_decEq _ _ X Y

@[simp] theorem affineMobius_self (X : AffineFlat A) : affineMobius A X X = 1 := by
  classical
  rw [affineMobius_def]; exact IncidenceAlgebra.mu_self X
end AffineDefs

@[simp, grind =] theorem mem_affineFlatFinset_iff {A : ι → (V →ₗ[K] K) × K} {X : Set V} :
    X ∈ affineFlatFinset A ↔
      X.Nonempty ∧ ∃ S : Finset ι, (∀ i ∈ S, (A i).1 ≠ 0) ∧
        (⋂ i ∈ S, affineHyperplaneSet (A i)) = X := by
  classical
  simp only [affineFlatFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨⟨T, hT⟩, hne⟩
    exact ⟨hne, T.filter (fun i ↦ (A i).1 ≠ 0), fun i hi ↦ (Finset.mem_filter.mp hi).2, by
      rw [← hT]; ext v; simp [Finset.mem_filter]⟩
  · rintro ⟨hne, S, hS, rfl⟩
    refine ⟨⟨S, ?_⟩, hne⟩; ext v; simp only [Set.mem_iInter]
    exact forall_congr' fun i ↦ ⟨fun h hi ↦ h ⟨hi, hS i hi⟩, fun h ⟨hi, _⟩ ↦ h hi⟩

/-- Underlying subset of `V` corresponding to an affine flat `X : AffineFlat A`. -/
@[expose] def AffineFlat.set {A : ι → (V →ₗ[K] K) × K} (X : AffineFlat A) : Set V :=
  OrderDual.ofDual X.val

lemma AffineFlat.set_def {A : ι → (V →ₗ[K] K) × K} (X : AffineFlat A) :
    X.set = OrderDual.ofDual X.val := rfl

@[ext] theorem AffineFlat.ext {A : ι → (V →ₗ[K] K) × K} {X Y : AffineFlat A}
    (h : X.set = Y.set) : X = Y := Subtype.ext (OrderDual.ofDual_inj.mp h)

theorem AffineFlat.set_injective (A : ι → (V →ₗ[K] K) × K) :
    Function.Injective (AffineFlat.set (A := A)) := fun _ _ h ↦ AffineFlat.ext h

theorem AffineFlat.set_nonempty {A : ι → (V →ₗ[K] K) × K} (X : AffineFlat A) : X.set.Nonempty :=
  (mem_affineFlatFinset_iff.mp X.property).1

@[simp, grind =] theorem AffineFlat.le_iff {A : ι → (V →ₗ[K] K) × K} {X Y : AffineFlat A} :
    X ≤ Y ↔ Y.set ⊆ X.set := Iff.rfl

@[simp, grind =] theorem AffineFlat.lt_iff {A : ι → (V →ₗ[K] K) × K} {X Y : AffineFlat A} :
    X < Y ↔ Y.set ⊂ X.set := Iff.rfl

@[simp, grind =] theorem AffineFlat.set_bot (A : ι → (V →ₗ[K] K) × K) :
    (⊥ : AffineFlat A).set = Set.univ := rfl

/-- The affine dimension `dim(X) = finrank K (vectorSpan K X.set)` of an affine flat. -/
noncomputable def affineFlatDim {A : ι → (V →ₗ[K] K) × K} (X : AffineFlat A) : ℕ :=
  finrank K (vectorSpan K X.set)

lemma affineFlatDim_def {A : ι → (V →ₗ[K] K) × K} (X : AffineFlat A) :
    affineFlatDim X = finrank K (vectorSpan K X.set) := by rfl

theorem affineMobius_of_not_le {A : ι → (V →ₗ[K] K) × K} {X Y : AffineFlat A} (h : ¬ X ≤ Y) :
    affineMobius A X Y = 0 := by
  classical
  rw [affineMobius_def]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le
    (f := (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (AffineFlat A))) h

/-- Characteristic polynomial `χ(A, t) = ∑_{X ∈ L(A)} μ(⊥, X) t^{dim X}` of an affine
arrangement `A`. -/
noncomputable def charPolyAffine (A : ι → (V →ₗ[K] K) × K) : Polynomial ℤ :=
  ∑ X : AffineFlat A, C (affineMobius A ⊥ X) * Polynomial.X ^ (affineFlatDim X)

lemma charPolyAffine_def (A : ι → (V →ₗ[K] K) × K) :
    charPolyAffine A = ∑ X : AffineFlat A,
      C (affineMobius A ⊥ X) * Polynomial.X ^ (affineFlatDim X) := by rfl

private lemma slice_nonempty_of_not_le_inf {A : ι → (V →ₗ[K] K) × K}
    (Y : {X : Flat (cone A) // ¬ X.subspace ≤ hyperplane (infHyperplane K V)}) :
    {v : V | (v, (1 : K)) ∈ Y.val.subspace}.Nonempty :=
  let ⟨⟨v, z⟩, hp, hz⟩ := exists_snd_ne_zero Y.property
  ⟨z⁻¹ • v, by simpa [inv_mul_cancel₀ hz] using Y.val.subspace.smul_mem z⁻¹ hp⟩

private lemma slice_eq_iInter_of_cone {A : ι → (V →ₗ[K] K) × K}
    {Y : {X : Flat (cone A) // ¬ X.subspace ≤ hyperplane (infHyperplane K V)}}
    {T : Finset (ℙ K (Dual K (V × K)))} (hT : T ⊆ cone A) (hTY : center T = Y.val.subspace) :
    let S : Finset ι := by
      classical exact Finset.univ.filter fun i ↦
        ∃ hi : (A i).1 ≠ 0, Projectivization.mk K (coneForm (A i)) (coneForm_ne_zero hi) ∈ T
    (⋂ i ∈ S, affineHyperplaneSet (A i)) = {v : V | (v, (1 : K)) ∈ Y.val.subspace} := by
  classical
  intro S; ext v; change v ∈ (⋂ i ∈ S, affineHyperplaneSet (A i)) ↔ (v, (1 : K)) ∈ Y.val.subspace
  rw [← hTY, mem_center_iff, Set.mem_iInter₂]
  refine ⟨fun h H hHT ↦ ?_, fun h i hiS ↦ ?_⟩
  · rcases mem_cone_iff.mp (hT hHT) with rfl | ⟨i, hi, rfl⟩
    · exact (Y.property (hTY ▸ center_le_hyperplane hHT)).elim
    · rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply, mul_one, sub_eq_zero]
      exact mem_affineHyperplaneSet_iff.mp
        (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hHT⟩))
  · obtain ⟨_, hi, hHT⟩ := Finset.mem_filter.mp hiS; have hp := h _ hHT
    rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply, mul_one, sub_eq_zero] at hp
    exact mem_affineHyperplaneSet_iff.mpr hp

/-- Canonical order isomorphism `AffineFlat A ≃o {X : Flat (cone A) // ¬ X.subspace ≤ H_∞}`. -/
noncomputable def affineFlatOrderIsoCone (A : ι → (V →ₗ[K] K) × K) :
    AffineFlat A ≃o {X : Flat (cone A) // ¬ X.subspace ≤ hyperplane (infHyperplane K V)} where
  toFun X := by
    classical
    refine ⟨Flat.ofSubspace (Submodule.span K ((fun v : V ↦ (v, (1 : K))) '' X.set)) ?_, ?_⟩
    · obtain ⟨hne, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp X.property
      rw [show X.set = OrderDual.ofDual X.val from rfl, span_homog_eq_center_coneSub hS hne hSX]
      exact mem_flatFinset_iff.mpr ⟨_, fun H hH ↦ by
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hH
        exact mem_cone_iff.mpr (Or.inr ⟨i, hS i hi, rfl⟩), rfl⟩
    · obtain ⟨v₀, hv₀⟩ := X.set_nonempty; intro hle
      exact one_ne_zero ((mem_infHyperplane_iff (v₀, (1 : K))).mp
        (hle (Submodule.subset_span ⟨v₀, hv₀, rfl⟩)))
  invFun Y := by
    classical
    refine ⟨OrderDual.toDual {v : V | (v, (1 : K)) ∈ Y.val.subspace}, ?_⟩
    obtain ⟨T, hT, hTY⟩ := mem_flatFinset_iff.mp Y.val.subspace_mem_flatFinset
    change {v : V | (v, (1 : K)) ∈ Y.val.subspace} ∈ affineFlatFinset A
    exact mem_affineFlatFinset_iff.mpr ⟨slice_nonempty_of_not_le_inf Y, _,
      fun i hi ↦ (Finset.mem_filter.mp hi).2.1, slice_eq_iInter_of_cone hT hTY⟩
  left_inv X := AffineFlat.ext (by
    obtain ⟨hne, _, hS, hSX⟩ := mem_affineFlatFinset_iff.mp X.property
    exact slice_span_homog hS hne hSX)
  right_inv Y := Subtype.ext (Flat.ext (by
    classical
    obtain ⟨T, hT, hTY⟩ := mem_flatFinset_iff.mp Y.val.subspace_mem_flatFinset
    let S := Finset.univ.filter fun i ↦
      ∃ hi : (A i).1 ≠ 0, Projectivization.mk K (coneForm (A i)) (coneForm_ne_zero hi) ∈ T
    have hS : ∀ i ∈ S, (A i).1 ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2.1
    change Submodule.span K ((fun v : V ↦ (v, (1 : K))) '' {v : V | (v,
        (1 : K)) ∈ Y.val.subspace}) =
      Y.val.subspace
    rw [span_homog_eq_center_coneSub hS (slice_nonempty_of_not_le_inf Y)
      (slice_eq_iInter_of_cone hT hTY), ← hTY]
    congr 1; ext H; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun ⟨i, hiS, hEq⟩ ↦ hEq ▸ (Finset.mem_filter.mp hiS).2.2, fun hHT ↦ ?_⟩
    rcases mem_cone_iff.mp (hT hHT) with rfl | ⟨i, hi, rfl⟩
    · exact (Y.property (hTY ▸ center_le_hyperplane hHT)).elim
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hHT⟩, rfl⟩))
  map_rel_iff' := fun {X₁ X₂} ↦ by
    change Submodule.span K _ ≤ Submodule.span K _ ↔ X₂.set ⊆ X₁.set
    obtain ⟨hne₁, _, hS₁, hSX₁⟩ := mem_affineFlatFinset_iff.mp X₁.property
    refine ⟨fun h v hv ↦ ?_, fun h ↦ Submodule.span_mono (Set.image_mono h)⟩
    have hv' := h (Submodule.subset_span ⟨v, hv, rfl⟩)
    change v ∈ OrderDual.ofDual X₁.val; rw [← slice_span_homog hS₁ hne₁ hSX₁]; exact hv'

@[simp, grind =] theorem subspace_affineFlatOrderIsoCone (A : ι → (V →ₗ[K] K) × K)
    (X : AffineFlat A) : (affineFlatOrderIsoCone A X).val.subspace =
      Submodule.span K ((fun v : V ↦ (v, (1 : K))) '' X.set) := by rfl

@[simp, grind =] theorem set_affineFlatOrderIsoCone_symm (A : ι → (V →ₗ[K] K) × K)
    (Y : {X : Flat (cone A) // ¬ X.subspace ≤ hyperplane (infHyperplane K V)}) :
    ((affineFlatOrderIsoCone A).symm Y).set = {v : V | (v, (1 : K)) ∈ Y.val.subspace} := by rfl

theorem affineMobius_eq_mobius_cone (A : ι → (V →ₗ[K] K) × K) (X Y : AffineFlat A) :
    affineMobius A X Y =
      mobius (cone A) (affineFlatOrderIsoCone A X).val (affineFlatOrderIsoCone A Y).val := by
  classical
  rw [affineMobius_def, mobius_def]
  let s : Set (Flat (cone A)) := {Z | ¬ Z.subspace ≤ hyperplane (infHyperplane K V)}
  have : s.OrdConnected := ⟨fun _ _ _ hb _ hmem hle ↦ hb ((Flat.le_iff.mp hmem.2).trans hle)⟩
  exact (OrderIso.mu_map (affineFlatOrderIsoCone A) X Y).symm.trans
    (IncidenceAlgebra.mu_subtype (s := s) (affineFlatOrderIsoCone A X) (affineFlatOrderIsoCone A Y))

/-- Dimension shift under coning: homogenized flat has `finrank = affineFlatDim X + 1`. -/
theorem finrank_cone_flat_eq_affineFlatDim_add_one [Module.Finite K V]
    (A : ι → (V →ₗ[K] K) × K) (X : AffineFlat A) :
    finrank K (affineFlatOrderIsoCone A X).val.subspace = affineFlatDim X + 1 := by
  obtain ⟨⟨v₀, hv₀⟩, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp X.property
  let W : Submodule K (V × K) := (affineFlatOrderIsoCone A X).val.subspace
  let D : Submodule K V := vectorSpan K X.set
  have hv₀W : (v₀, (1 : K)) ∈ W := by
    rw [show W = Submodule.span K ((fun v : V ↦ (v, (1 : K))) '' X.set) from rfl]
    exact Submodule.subset_span ⟨v₀, hv₀, rfl⟩
  have hslice : ∀ v : V, (v, (1 : K)) ∈ W ↔ v ∈ X.set := fun v ↦
    iff_of_eq (congrArg (v ∈ ·) (slice_span_homog hS ⟨v₀, hv₀⟩ hSX))
  have hD_iff : ∀ d : V, (d, (0 : K)) ∈ W ↔ d ∈ D := fun d ↦ by
    rw [show D = ⨅ i ∈ S, LinearMap.ker (A i).1 from
      vectorSpan_affineFlat_eq_iInf_ker ⟨v₀, hv₀⟩ hSX]
    have hshift : (d, (0 : K)) ∈ W ↔ (v₀ + d, (1 : K)) ∈ W :=
      ⟨fun hd ↦ by simpa using W.add_mem hv₀W hd, fun hvd ↦ by simpa using W.sub_mem hvd hv₀W⟩
    rw [hshift, hslice, show X.set = OrderDual.ofDual X.val from rfl, ← hSX, Set.mem_iInter₂]
    have hv₀' : ∀ i ∈ S, (A i).1 v₀ = (A i).2 := fun i hi ↦
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp (hSX.symm ▸ hv₀) i hi)
    simp only [mem_affineHyperplaneSet_iff, map_add, Submodule.mem_iInf, LinearMap.mem_ker]
    exact forall₂_congr fun i hi ↦ by rw [hv₀' i hi]; simp
  let e : (↥D × K) ≃ₗ[K] ↥W :=
    { toFun := fun p ↦ ⟨(p.1.val + p.2 • v₀, p.2), by
        simpa [add_comm] using W.add_mem ((hD_iff p.1.val).mpr p.1.property) (W.smul_mem p.2 hv₀W)⟩
      invFun := fun q ↦ (⟨q.val.1 - q.val.2 • v₀, (hD_iff _).mp
        ((show q.val - q.val.2 • (v₀, (1 : K)) = (q.val.1 - q.val.2 • v₀, 0) by ext <;> simp) ▸
          W.sub_mem q.property (W.smul_mem q.val.2 hv₀W))⟩, q.val.2)
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp [add_smul]; abel) rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp [smul_add, smul_smul]) rfl)
      left_inv := fun _ ↦ Prod.ext (Subtype.ext (by simp)) rfl
      right_inv := fun _ ↦ Subtype.ext (Prod.ext (by simp) rfl) }
  rw [show finrank K W = finrank K (↥D × K) from e.finrank_eq.symm, Module.finrank_prod,
    Module.finrank_self, affineFlatDim_def]

/-- Coning formula for characteristic polynomials: `χ(cA, t) = (t - 1) * χ(A, t)`,
proved via Weisner's theorem at `infHyperplane K V`. -/
theorem charPolyCentral_cone [Module.Finite K V] (A : ι → (V →ₗ[K] K) × K) :
    charPolyCentral (cone A) = (Polynomial.X - 1) * charPolyAffine A := by
  classical
  let cA := cone A; have hinf : infHyperplane K V ∈ cA := infHyperplane_mem_cone A
  let Hinf : Flat cA := Flat.ofHyperplane cA hinf
  have hleH : ∀ Z : Flat cA, Hinf ≤ Z ↔ Z.subspace ≤ hyperplane (infHyperplane K V) :=
    fun _ ↦ Flat.ofHyperplane_le_iff hinf
  have hnotbot : ¬ Hinf ≤ (⊥ : Flat cA) := fun h ↦ by have := Flat.rank_mono h; simp [Hinf] at this
  let S_aff : Finset (Flat cA) := Finset.univ.filter fun Z ↦ ¬ Hinf ≤ Z
  let S_inf : Finset (Flat cA) := Finset.univ.filter fun Z ↦ Hinf ≤ Z
  have hweisner : ∀ Y ∈ S_inf, mobius cA ⊥ Y =
      -∑ Z ∈ S_aff.filter (fun Z ↦ Z ⊔ Hinf = Y), mobius cA ⊥ Z := fun Y hY ↦ by
    have hHY : Hinf ≤ Y := (Finset.mem_filter.mp hY).2
    have hw := weisner_sup (A := cA) (X := ⊥) (Y := Y) (a := Hinf) hnotbot
    have hset : Finset.univ.filter (fun Z : Flat cA ↦ Z ⊔ Hinf = Y ∧ (⊥ : Flat cA) ≤ Z) =
        insert Y (S_aff.filter fun Z ↦ Z ⊔ Hinf = Y) := by
      ext Z; simp only [Finset.mem_filter, Finset.mem_univ, bot_le, and_true, true_and,
        Finset.mem_insert, S_aff]
      refine ⟨fun hs ↦ ?_, fun h ↦ h.elim (fun heq ↦ by subst heq; exact sup_eq_left.mpr hHY)
        And.right⟩
      by_cases hHZ : Hinf ≤ Z
      · exact Or.inl (by rwa [sup_eq_left.mpr hHZ] at hs)
      · exact Or.inr ⟨hHZ, hs⟩
    have hnY : Y ∉ S_aff.filter (fun Z ↦ Z ⊔ Hinf = Y) := by
      simp only [Finset.mem_filter, S_aff, Finset.mem_univ, true_and, not_and]
      exact fun h ↦ (h hHY).elim
    rw [hset, Finset.sum_insert hnY] at hw; omega
  have hsum_inf : ∑ Y ∈ S_inf, C (mobius cA ⊥ Y) * Polynomial.X ^ finrank K Y.subspace =
      -∑ Z ∈ S_aff, C (mobius cA ⊥ Z) * Polynomial.X ^ finrank K (Z ⊔ Hinf).subspace := by
    have hstep : ∀ Y ∈ S_inf,
        C (mobius cA ⊥ Y) * Polynomial.X ^ finrank K Y.subspace =
        -∑ Z ∈ S_aff.filter (fun Z ↦ Z ⊔ Hinf = Y),
          C (mobius cA ⊥ Z) * Polynomial.X ^ finrank K (Z ⊔ Hinf).subspace := fun Y hY ↦ by
      rw [hweisner Y hY, map_neg, neg_mul, map_sum, Finset.sum_mul]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun Z hZ ↦ ?_)
      rw [(Finset.mem_filter.mp hZ).2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_fiberwise_of_maps_to
      (s := S_aff) (t := S_inf) (g := fun Z ↦ Z ⊔ Hinf)
      (fun Z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_right⟩)
      (fun Z ↦ C (mobius cA ⊥ Z) * Polynomial.X ^ finrank K (Z ⊔ Hinf).subspace)
  have hdim_drop : ∀ Z ∈ S_aff, finrank K (Z ⊔ Hinf).subspace + 1 = finrank K Z.subspace :=
    fun Z hZ ↦ by
      let φ : ↥Z.subspace →ₗ[K] K := (LinearMap.snd K V K).comp Z.subspace.subtype
      have hsurj : LinearMap.range φ = ⊤ := by
        obtain ⟨p, hp, hp2⟩ := exists_snd_ne_zero ((hleH Z).not.mp (Finset.mem_filter.mp hZ).2)
        exact top_unique fun c _ ↦ ⟨(c * p.2⁻¹) • ⟨p, hp⟩, by
          simp [φ, mul_assoc, inv_mul_cancel₀ hp2]⟩
      have hHsub : Hinf.subspace = hyperplane (infHyperplane K V) := Flat.subspace_ofHyperplane _ _
      let e : ↥(LinearMap.ker φ) ≃ₗ[K] ↥(Z ⊔ Hinf).subspace :=
        { toFun := fun x ↦ ⟨x.val.val, x.val.property, hHsub ▸
            (mem_infHyperplane_iff x.val.val).mpr x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, (mem_infHyperplane_iff y.val).mp
              (hHsub ▸ y.property.2)⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hsurj, finrank_top, Module.finrank_self, e.finrank_eq] at hrn; omega
  have hsplit : charPolyCentral cA =
      (∑ Z ∈ S_aff, C (mobius cA ⊥ Z) * Polynomial.X ^ finrank K Z.subspace) +
      (∑ Y ∈ S_inf, C (mobius cA ⊥ Y) * Polynomial.X ^ finrank K Y.subspace) := by
    rw [charPolyCentral_def, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Flat cA ↦ Hinf ≤ Z) _).symm
  rw [hsplit, hsum_inf, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun Z hZ ↦
    show C (mobius cA ⊥ Z) * Polynomial.X ^ finrank K Z.subspace -
        C (mobius cA ⊥ Z) * Polynomial.X ^ finrank K (Z ⊔ Hinf).subspace =
      (Polynomial.X - 1) * (C (mobius cA ⊥ Z) * Polynomial.X ^ finrank K (Z ⊔ Hinf).subspace) by
      rw [← hdim_drop Z hZ, pow_succ]; ring, ← Finset.mul_sum]
  congr 1; rw [charPolyAffine_def]
  refine (Finset.sum_bij (fun X _ ↦ (affineFlatOrderIsoCone A X).val)
    (fun X _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hleH _).not.mpr
      (affineFlatOrderIsoCone A X).property⟩)
    (fun _ _ _ _ heq ↦ (affineFlatOrderIsoCone A).injective (Subtype.ext heq))
    (fun Z hZ ↦ ⟨(affineFlatOrderIsoCone A).symm ⟨Z, (hleH Z).not.mp (Finset.mem_filter.mp hZ).2⟩,
      Finset.mem_univ _, congrArg Subtype.val ((affineFlatOrderIsoCone A).apply_symm_apply _)⟩)
    fun X _ ↦ ?_).symm
  have hbot : (affineFlatOrderIsoCone A ⊥).val = ⊥ := Flat.ext (by
    rw [subspace_affineFlatOrderIsoCone, AffineFlat.set_bot, Flat.subspace_bot]
    refine top_unique fun ⟨v, z⟩ _ ↦ ?_; by_cases hz : z = 0
    · subst hz
      have h1 : (v, (1 : K)) ∈ Submodule.span K ((fun u : V ↦ (u, (1 : K))) '' Set.univ) :=
        Submodule.subset_span ⟨v, trivial, rfl⟩
      have h2 : ((0 : V), (1 : K)) ∈ Submodule.span K ((fun u : V ↦ (u, (1 : K))) '' Set.univ) :=
        Submodule.subset_span ⟨0, trivial, rfl⟩
      simpa using Submodule.sub_mem _ h1 h2
    · have h1 : (z⁻¹ • v, (1 : K)) ∈ Submodule.span K ((fun u : V ↦ (u, (1 : K))) '' Set.univ) :=
        Submodule.subset_span ⟨z⁻¹ • v, trivial, rfl⟩
      simpa [smul_smul, mul_inv_cancel₀ hz] using Submodule.smul_mem _ z h1)
  have hmu := affineMobius_eq_mobius_cone A ⊥ X; rw [hbot] at hmu
  have hd1 := hdim_drop _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (hleH _).not.mpr (affineFlatOrderIsoCone A X).property⟩)
  have hd2 := finrank_cone_flat_eq_affineFlatDim_add_one A X
  rw [hmu, show affineFlatDim X = finrank K ((affineFlatOrderIsoCone A X).val ⊔ Hinf).subspace by
    omega]

theorem charPolyCentral_coneCoord {ℓ : ℕ} (A : ι → ((Fin ℓ → K) →ₗ[K] K) × K) :
    charPolyCentral (coneCoord A) = (Polynomial.X - 1) * charPolyAffine A := by
  rw [coneCoord_def, charPolyCentral_mapCentral, charPolyCentral_cone]

/-- Recover `charPolyAffine A` from a factorization `χ(coneCoord A, t) = (t - 1) * q`. -/
theorem charPolyAffine_eq_of_charPolyCentral_coneCoord {ℓ : ℕ}
    {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K} {q : Polynomial ℤ}
    (h : charPolyCentral (coneCoord A) = (Polynomial.X - 1) * q) :
    charPolyAffine A = q :=
  mul_left_cancel₀ (show (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 from fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this)
    (by rw [← charPolyCentral_coneCoord A, h])

/-- Two coordinate affine arrangements with the same coordinate cone have equal characteristic
polynomials. -/
theorem charPolyAffine_eq_of_coneCoord_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {ℓ : ℕ}
    {A₁ : ι₁ → ((Fin ℓ → K) →ₗ[K] K) × K} {A₂ : ι₂ → ((Fin ℓ → K) →ₗ[K] K) × K}
    (h : coneCoord A₁ = coneCoord A₂) : charPolyAffine A₁ = charPolyAffine A₂ :=
  charPolyAffine_eq_of_charPolyCentral_coneCoord (by rw [h, charPolyCentral_coneCoord])
end AffineFlatPoset

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Empty affine arrangement has characteristic polynomial `t^{dim V}`. -/
theorem charPolyAffine_empty {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype ι] [IsEmpty ι] (A : ι → (V →ₗ[K] K) × K) :
    charPolyAffine A = Polynomial.X ^ (finrank K V) := by
  have hcone := charPolyCentral_cone A
  rw [cone_isEmpty, charPolyCentral_singleton, Module.finrank_prod, Module.finrank_self,
    Nat.add_sub_cancel, mul_comm] at hcone
  exact mul_left_cancel₀ (fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp at this)
    hcone.symm

/-- The two coordinate lines in `Fin 2 → K` have characteristic polynomial `(t - 1)^2`. -/
theorem charPolyCentral_coordPlanesCentral (K : Type*) [Field K] :
    charPolyCentral (coordPlanesCentral K) = (Polynomial.X - 1) ^ 2 := by
  rw [charPolyCentral_of_card_two (coordPlanesCentral_card K), Module.finrank_fin_fun]; simp

/-- The central braid arrangement `B_3` in `Fin 3 → K` has characteristic polynomial
`t (t - 1) (t - 2)` over every field `K` (including characteristic `2`). -/
theorem charPolyCentral_braidCentral_three (K : Type*) [Field K] :
    charPolyCentral (braidCentral K 3) =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  classical
  let H01 : ℙ K (Dual K (Fin 3 → K)) :=
    Projectivization.mk K (braidForm K 0 1) (braidForm_ne_zero K (by decide))
  let H02 : ℙ K (Dual K (Fin 3 → K)) :=
    Projectivization.mk K (braidForm K 0 2) (braidForm_ne_zero K (by decide))
  let H12 : ℙ K (Dual K (Fin 3 → K)) :=
    Projectivization.mk K (braidForm K 1 2) (braidForm_ne_zero K (by decide))
  have hB3 : braidCentral K 3 = {H01, H02, H12} := by
    ext H; rw [mem_braidCentral_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨i, j, hij, h⟩ ↦ h ▸ by fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl), ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
  have h01_ne_02 : H01 ≠ H02 := fun h ↦ by
    have := congrArg (fun P ↦ (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) ∈ hyperplane P) h
    simp [H01, H02, hyperplane_mk] at this
  have h01_ne_12 : H01 ≠ H12 := fun h ↦ by
    have := congrArg (fun P ↦ (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) ∈ hyperplane P) h
    simp [H01, H12, hyperplane_mk] at this
  have h02_ne_12 : H02 ≠ H12 := fun h ↦ by
    have := congrArg (fun P ↦ (Pi.single (1 : Fin 3) (1 : K) : Fin 3 → K) ∈ hyperplane P) h
    simp [H02, H12, hyperplane_mk] at this
  have hdim12 : finrank K (hyperplane H12) = 2 := by
    have := Submodule.finrank_quotient_add_finrank (hyperplane H12)
    rw [finrank_quotient_hyperplane H12, Module.finrank_fin_fun] at this; omega
  have hrest_eq : restrictPoint h01_ne_12 = restrictPoint h02_ne_12 := by
    apply hyperplane_injective; ext ⟨x, hx⟩
    have hx12 : x 1 = x 2 := by
      simpa [H12, hyperplane_mk, braidForm_apply, sub_eq_zero] using hx
    simp [hyperplane_restrictPoint, H01, H02, hyperplane_mk, braidForm_apply, sub_eq_zero, hx12]
  have hrest3 : restrictCentral (braidCentral K 3) H12 = {restrictPoint h01_ne_12} := by
    ext K'; simp only [mem_restrictCentral_iff, hB3, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨H', hH', hn, hEq⟩ ↦ hH'.elim (fun h ↦ by subst h; exact hEq.symm)
      fun h ↦ h.elim (fun h ↦ by subst h; exact hEq.symm.trans hrest_eq.symm)
        fun h ↦ (hn h).elim, fun h ↦ ⟨H01, Or.inl rfl, h01_ne_12, h.symm⟩⟩
  have herase3 : (braidCentral K 3).erase H12 = {H01, H02} := by
    ext H; simp only [Finset.mem_erase, hB3, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim Or.inl fun h' ↦ Or.inr (h'.resolve_right hne),
      fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ h01_ne_12, Or.inl heq⟩)
        (fun heq ↦ ⟨heq ▸ h02_ne_12, Or.inr (Or.inl heq)⟩)⟩
  rw [charPolyCentral_eq_sub (show H12 ∈ braidCentral K 3 by rw [hB3]; simp), herase3, hrest3,
    charPolyCentral_of_card_two (Finset.card_pair h01_ne_02), charPolyCentral_singleton,
    Module.finrank_fin_fun, hdim12]
  norm_num; ring
end Witnesses

end HyperplaneArrangement
