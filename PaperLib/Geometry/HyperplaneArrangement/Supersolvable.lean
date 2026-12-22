/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Modular Flats, Supersolvable Arrangements, and Björner–Edelman–Ziegler Filtrations

Theory of modular pairs, modular flats, Stanley supersolvability, and Björner–Edelman–Ziegler
supersolvable filtrations for finite central hyperplane arrangements
`A : Finset (ℙ K (Module.Dual K V))` over an arbitrary field `K`, without `[Module.Finite K V]`.

## Main declarations

- **Lattice bridges**: `finrank_quotient_inf_hyperplane`, `rank_eq_zero_iff`, `rank_localize_flat`,
  `Flat.exists_ofHyperplane_eq_of_rank_one`, `Flat.toLocalize`, `ofLocalize`, `flatOrderIsoIic`,
  `rank_flatOrderIsoMapCentral`, `flatOrderIsoEssentialize`.
- **Modular pairs & flats**: `IsModularPair`, `isModularPair_def`, `isModularPair_symm`,
  `isModularPair_comm`, `isModularPair_self`, `isModularPair_bot_left`, `isModularPair_top_left`,
  `isModularPair_of_le`, `isModularPair_iff_le`, `isModularPair_iff_subspace_sup_flat`,
  `IsModularFlat`, `isModularFlat_def`, `isModularFlat_bot`, `isModularFlat_top`,
  `isModularFlat_of_rank_one`, `isModularFlat_ofHyperplane`, `isModularFlat_mapCentral_iff`,
  `isModularFlat_essentialize_iff`, `isModularFlat_localize`, `isModularFlat_of_localize_of_coatom`,
  `existsUnique_mem_localize_of_isModularCoatom`, `isModularFlat_iff_of_rank_eq_sub_one`.
- **Supersolvability**: `IsSupersolvable`, `isSupersolvable_def`, `isSupersolvable_empty`,
  `isSupersolvable_of_rank_le_two`, `isSupersolvable_mapCentral_iff`,
  `isSupersolvable_essentialize_iff`, `isSupersolvable_iff_exists_modular_coatom`,
  `isSupersolvable_prodCentral`.
- **Filtrations**: `IsSupersolvableFiltration`, `isSupersolvableFiltration_def`,
  `isSupersolvableFiltration_iff_sdiff`, `IsSupersolvableFiltration.rank_eq`,
  `IsSupersolvableFiltration.localize_center_eq`, `IsSupersolvableFiltration.existsUnique_mem_prev`,
  `IsSupersolvableFiltration.card_sdiff_pos`, `IsSupersolvableFiltration.sum_card_sdiff`,
  `IsSupersolvableFiltration.pred`, `IsSupersolvableFiltration.mapCentral`, `filtrationExponents`,
  `sum_filtrationExponents`, `isSupersolvable_of_isSupersolvableFiltration`,
  `isSupersolvable_iff_exists_isSupersolvableFiltration`.
- **Examples & witnesses**: `rank_braidCentral`, `braidFiltration`, `card_sdiff_braidFiltration`,
  `isSupersolvableFiltration_braidFiltration`, `isSupersolvable_braidCentral`,
  `generalPositionFourCentral`, `card_generalPositionFourCentral`,
  `isEssentialCentral_generalPositionFourCentral`, `rank_generalPositionFourCentral`,
  `not_isSupersolvable_generalPositionFourCentral`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  finrank_quotient_hyperplane)

/-! ### 1. Linear-algebraic helpers and lattice bridges -/

section AuxLinear
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma finrank_quot_top : finrank K (V ⧸ (⊤ : Submodule K V)) = 0 := by
  have : Subsingleton (V ⧸ (⊤ : Submodule K V)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ (Submodule.Quotient.eq _).mpr trivial⟩
  exact Module.finrank_zero_of_subsingleton

private lemma mem_map_mkQ_iff_of_le {S T : Submodule K V} (h : S ≤ T) {v : V} :
    S.mkQ v ∈ T.map S.mkQ ↔ v ∈ T := by
  refine ⟨fun hv ↦ ?_, Submodule.mem_map_of_mem⟩
  obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv
  simpa [add_sub_cancel] using Submodule.add_mem T hu (h ((Submodule.Quotient.eq S).mp huv.symm))

private lemma map_mkQ_inf {S U T : Submodule K V} (hU : S ≤ U) (hT : S ≤ T) :
    (U ⊓ T).map S.mkQ = U.map S.mkQ ⊓ T.map S.mkQ := by
  ext q; induction q using Submodule.Quotient.induction_on with | H v =>
  change S.mkQ v ∈ (U ⊓ T).map S.mkQ ↔ S.mkQ v ∈ U.map S.mkQ ∧ S.mkQ v ∈ T.map S.mkQ
  rw [mem_map_mkQ_iff_of_le (le_inf hU hT), mem_map_mkQ_iff_of_le hU, mem_map_mkQ_iff_of_le hT,
    Submodule.mem_inf]

private lemma map_mkQ_eq_iff {S U T : Submodule K V} (hU : S ≤ U) (hT : S ≤ T) :
    U.map S.mkQ = T.map S.mkQ ↔ U = T :=
  ⟨fun h ↦ Submodule.ext fun v ↦ by
    rw [← mem_map_mkQ_iff_of_le hU, ← mem_map_mkQ_iff_of_le hT, h], fun h ↦ h ▸ rfl⟩

private lemma finrank_quot_add_finrank_map {A : Finset (ℙ K (Dual K V))} {S : Submodule K V}
    (hS : center A ≤ S) : finrank K (V ⧸ S) + finrank K (S.map (center A).mkQ) = rank A := by
  rw [(Submodule.quotientQuotientEquivQuotient (center A) S hS).finrank_eq.symm, rank_def]
  exact Submodule.finrank_quotient_add_finrank (S.map (center A).mkQ)

private lemma finrank_quot_modular {A : Finset (ℙ K (Dual K V))} {S T : Submodule K V}
    (hS : center A ≤ S) (hT : center A ≤ T) :
    finrank K (V ⧸ (S ⊓ T)) + finrank K (V ⧸ (S ⊔ T)) =
      finrank K (V ⧸ S) + finrank K (V ⧸ T) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq (S.map (center A).mkQ) (T.map (center A).mkQ)
  have := finrank_quot_add_finrank_map (A := A) hS
  have := finrank_quot_add_finrank_map (A := A) hT
  have hinf := finrank_quot_add_finrank_map (A := A) (le_inf hS hT)
  have hsup := finrank_quot_add_finrank_map (A := A) (hS.trans (le_sup_left (b := T)))
  rw [map_mkQ_inf hS hT] at hinf; rw [Submodule.map_sup] at hsup; omega

private lemma finrank_quot_eq_iff_eq_of_le {A : Finset (ℙ K (Dual K V))} {S T : Submodule K V}
    (hA : center A ≤ S) (hST : S ≤ T) : finrank K (V ⧸ T) = finrank K (V ⧸ S) ↔ S = T := by
  have := finrank_quot_add_finrank_map (A := A) hA
  have := finrank_quot_add_finrank_map (A := A) (hA.trans hST)
  exact ⟨fun heq ↦ (map_mkQ_eq_iff hA (hA.trans hST)).mp
    (Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono hST) (by omega)), fun h ↦ h ▸ rfl⟩

private lemma eq_top_of_gt_finrank_quot_eq_one {A : Finset (ℙ K (Dual K V))} {S T : Submodule K V}
    (hA : center A ≤ S) (hfin : finrank K (V ⧸ S) = 1) (hST : S < T) : T = ⊤ := by
  have hT : center A ≤ T := hA.trans hST.le
  have := Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne (Submodule.map_mono hST.le) fun h ↦
    hST.ne ((map_mkQ_eq_iff hA hT).mp h)
  have := finrank_quot_add_finrank_map (A := A) hA
  have := finrank_quot_add_finrank_map (A := A) hT
  exact (finrank_quot_eq_iff_eq_of_le (A := A) hT le_top).mp
    (finrank_quot_top.trans (show finrank K (V ⧸ T) = 0 by omega).symm)

private lemma sup_eq_top_of_hyperplane_not_le {H : ℙ K (Dual K V)} {U : Submodule K V}
    (hnot : ¬ U ≤ hyperplane H) : hyperplane H ⊔ U = ⊤ :=
  eq_top_of_gt_finrank_quot_eq_one (A := {H}) (by rw [center_singleton])
    (finrank_quotient_hyperplane H)
    (lt_of_le_of_ne le_sup_left fun h ↦ hnot (sup_eq_left.mp h.symm))

private lemma hyperplane_eq_of_le {H₁ H₂ : ℙ K (Dual K V)}
    (h : hyperplane H₁ ≤ hyperplane H₂) : H₁ = H₂ := by
  apply hyperplane_injective; by_contra hne
  have htop := sup_eq_top_of_hyperplane_not_le (H := H₁) (U := hyperplane H₂) fun hle ↦
    hne (le_antisymm h hle)
  rw [sup_eq_right.mpr h] at htop
  have h1 := finrank_quotient_hyperplane H₂; rw [htop, finrank_quot_top] at h1; omega

/-- The intersection of two distinct central hyperplanes has codimension `2`. -/
theorem finrank_quotient_inf_hyperplane {H₁ H₂ : ℙ K (Dual K V)} (hne : H₁ ≠ H₂) :
    finrank K (V ⧸ (hyperplane H₁ ⊓ hyperplane H₂)) = 2 := by
  classical
  have hsup := sup_eq_top_of_hyperplane_not_le (H := H₁) (U := hyperplane H₂) fun h ↦
    hne (hyperplane_eq_of_le h).symm
  have hmod := finrank_quot_modular (A := {H₁, H₂})
    (center_le_hyperplane (Finset.mem_insert_self H₁ {H₂}))
    (center_le_hyperplane (Finset.mem_insert_of_mem (Finset.mem_singleton_self H₂)))
  rw [hsup, finrank_quot_top, finrank_quotient_hyperplane H₁,
    finrank_quotient_hyperplane H₂] at hmod; omega

private lemma inf_hyperplane_eq_inf_of_le {H₁ H₂ H₃ H₄ : ℙ K (Dual K V)} (h12 : H₁ ≠ H₂)
    (h34 : H₃ ≠ H₄) (h3 : hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃)
    (h4 : hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₄) :
    hyperplane H₁ ⊓ hyperplane H₂ = hyperplane H₃ ⊓ hyperplane H₄ := by
  classical
  have hc : center ({H₁, H₂} : Finset (ℙ K (Dual K V))) ≤ hyperplane H₁ ⊓ hyperplane H₂ := by
    rw [center_insert, center_singleton]
  exact (finrank_quot_eq_iff_eq_of_le hc (le_inf h3 h4)).mp
    ((finrank_quotient_inf_hyperplane h34).trans (finrank_quotient_inf_hyperplane h12).symm)

/-- A finite central hyperplane arrangement has rank `0` if and only if it is empty. -/
theorem rank_eq_zero_iff (A : Finset (ℙ K (Dual K V))) : rank A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ ?_, fun h ↦ h ▸ rank_empty⟩
  have hle := rank_mono (Finset.singleton_subset_iff.mpr hH); rw [rank_singleton, h] at hle; omega

/-- Localizing `A` at a flat `X : Flat A` yields an arrangement of rank `X.rank`. -/
@[simp] theorem rank_localize_flat {A : Finset (ℙ K (Dual K V))} (X : Flat A) :
    rank (localize A X.subspace) = X.rank := by rw [rank_def, center_localize_flat, Flat.rank_def]

/-- Every rank-`1` flat of `A` is the hyperplane of some element of `A`. -/
theorem Flat.exists_ofHyperplane_eq_of_rank_one {A : Finset (ℙ K (Dual K V))} {X : Flat A}
    (hX : X.rank = 1) : ∃ H : ℙ K (Dual K V), ∃ hH : H ∈ A, Flat.ofHyperplane A hH = X := by
  have hne : (localize A X.subspace).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hem ↦ by
    have hr := rank_localize_flat X; rw [hem, rank_empty] at hr; omega
  obtain ⟨H, hH⟩ := hne; obtain ⟨hHA, hle⟩ := mem_localize_iff.mp hH; rw [Flat.rank_def] at hX
  refine ⟨H, hHA, Flat.ext ?_⟩; rw [Flat.subspace_ofHyperplane]
  exact ((finrank_quot_eq_iff_eq_of_le (A := A) X.center_le_subspace hle).mp
    ((finrank_quotient_hyperplane H).trans hX.symm)).symm

private lemma localize_localize_eq_of_le {A : Finset (ℙ K (Dual K V))} {X Y : Submodule K V}
    (h : X ≤ Y) : localize (localize A X) Y = localize A Y := by
  ext H; simp only [mem_localize_iff]
  exact ⟨fun ⟨⟨hA, _⟩, hY⟩ ↦ ⟨hA, hY⟩, fun ⟨hA, hY⟩ ↦ ⟨⟨hA, h.trans hY⟩, hY⟩⟩

private lemma mem_flatFinset_localize_iff {A : Finset (ℙ K (Dual K V))} {Z : Flat A}
    {X : Submodule K V} :
    X ∈ flatFinset (localize A Z.subspace) ↔ X ∈ flatFinset A ∧ Z.subspace ≤ X := by
  refine ⟨fun hX ↦ ?_, fun ⟨hX, hZX⟩ ↦ mem_flatFinset_iff.mpr
    ⟨localize A X, localize_antitone A hZX, mem_flatFinset_iff_center_localize.mp hX⟩⟩
  obtain ⟨S, hS, rfl⟩ := mem_flatFinset_iff.mp hX
  exact ⟨mem_flatFinset_iff.mpr ⟨S, hS.trans (localize_subset A Z.subspace), rfl⟩,
    (center_localize_flat Z) ▸ center_mono hS⟩

section LocalizeFlat
variable {A : Finset (ℙ K (Dual K V))}
/-- Embed a flat `X ≤ Z` of `A` as a flat of `localize A Z.subspace`. -/
def Flat.toLocalize (X : Flat A) {Z : Flat A} (hXZ : X ≤ Z) : Flat (localize A Z.subspace) :=
  ⟨X.val, mem_flatFinset_localize_iff.mpr ⟨X.property, Flat.le_iff.mp hXZ⟩⟩

/-- Lift a flat of `localize A Z.subspace` back to a flat of `A`. -/
def ofLocalize {Z : Flat A} (X : Flat (localize A Z.subspace)) : Flat A :=
  ⟨X.val, (mem_flatFinset_localize_iff.mp X.property).1⟩

@[simp, grind =] theorem Flat.subspace_toLocalize (X : Flat A) {Z : Flat A} (hXZ : X ≤ Z) :
    (X.toLocalize hXZ).subspace = X.subspace := by rfl

@[simp, grind =] theorem subspace_ofLocalize {Z : Flat A} (X : Flat (localize A Z.subspace)) :
    (ofLocalize X).subspace = X.subspace := by rfl

theorem ofLocalize_le {Z : Flat A} (X : Flat (localize A Z.subspace)) : ofLocalize X ≤ Z :=
  Flat.le_iff.mpr (mem_flatFinset_localize_iff.mp X.property).2

@[simp] theorem Flat.rank_toLocalize (X : Flat A) {Z : Flat A} (hXZ : X ≤ Z) :
    (X.toLocalize hXZ).rank = X.rank := by
  rw [Flat.rank_def, Flat.rank_def, Flat.subspace_toLocalize]

@[simp] theorem rank_ofLocalize {Z : Flat A} (X : Flat (localize A Z.subspace)) :
    (ofLocalize X).rank = X.rank := by rw [Flat.rank_def, Flat.rank_def, subspace_ofLocalize]

@[simp] theorem toLocalize_ofLocalize {Z : Flat A} (X : Flat (localize A Z.subspace)) :
    (ofLocalize X).toLocalize (ofLocalize_le X) = X := Flat.ext (by rfl)

@[simp] theorem ofLocalize_toLocalize (X : Flat A) {Z : Flat A} (hXZ : X ≤ Z) :
    ofLocalize (X.toLocalize hXZ) = X := Flat.ext (by rfl)

/-- Canonical order isomorphism `Flat (localize A Z.subspace) ≃o Set.Iic Z`. -/
def flatOrderIsoIic (Z : Flat A) : Flat (localize A Z.subspace) ≃o Set.Iic Z where
  toFun X := ⟨ofLocalize X, ofLocalize_le X⟩
  invFun Y := Y.val.toLocalize Y.property
  left_inv := toLocalize_ofLocalize
  right_inv Y := Subtype.ext (ofLocalize_toLocalize Y.val Y.property)
  map_rel_iff' := Iff.rfl

theorem Flat.toLocalize_sup {Z X Y : Flat A} (hX : X ≤ Z) (hY : Y ≤ Z) :
    (X ⊔ Y).toLocalize (sup_le hX hY) = X.toLocalize hX ⊔ Y.toLocalize hY := Flat.ext (by rfl)

theorem Flat.toLocalize_inf {Z X Y : Flat A} (hX : X ≤ Z) (hY : Y ≤ Z) :
    (X ⊓ Y).toLocalize (inf_le_left.trans hX) = X.toLocalize hX ⊓ Y.toLocalize hY := by
  apply Flat.ext
  change center (localize A (X.subspace ⊔ Y.subspace)) =
    center (localize (localize A Z.subspace) (X.subspace ⊔ Y.subspace))
  rw [localize_localize_eq_of_le ((Flat.le_iff.mp hX).trans (le_sup_left (b := Y.subspace)))]
end LocalizeFlat

/-- The order isomorphism `flatOrderIsoMapCentral e A` preserves flat ranks. -/
@[simp] theorem rank_flatOrderIsoMapCentral {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    (flatOrderIsoMapCentral e A X).rank = X.rank := by
  rw [Flat.rank_def, Flat.rank_def, subspace_flatOrderIsoMapCentral]
  exact (Submodule.Quotient.equiv X.subspace (X.subspace.map e.toLinearMap) e rfl).finrank_eq.symm

/-- The order isomorphism `flatOrderIsoEssentialize A` preserves flat ranks. -/
@[simp] theorem rank_flatOrderIsoEssentialize (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    (flatOrderIsoEssentialize A X).rank = X.rank := by
  rw [Flat.rank_def, Flat.rank_def, subspace_flatOrderIsoEssentialize]
  exact (Submodule.quotientQuotientEquivQuotient (center A) X.subspace
    X.center_le_subspace).finrank_eq
end AuxLinear

/-! ### 2. Modular pairs and modular flats -/

section Modular
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A pair `(X, Y)` of flats of `A` is modular when `(X ⊔ Y).rank + (X ⊓ Y).rank = X.rank + Y.rank`.
By upper semimodularity of `Flat A`, this holds iff equality attains in
`Flat.rank_sup_add_rank_inf_le`. -/
def IsModularPair (A : Finset (ℙ K (Dual K V))) (X Y : Flat A) : Prop :=
  (X ⊔ Y).rank + (X ⊓ Y).rank = X.rank + Y.rank

section PairAPI
variable (A : Finset (ℙ K (Dual K V)))
lemma isModularPair_def (X Y : Flat A) :
    IsModularPair A X Y ↔ (X ⊔ Y).rank + (X ⊓ Y).rank = X.rank + Y.rank := by rfl

theorem isModularPair_symm {A : Finset (ℙ K (Dual K V))} {X Y : Flat A}
    (h : IsModularPair A X Y) : IsModularPair A Y X := by
  rw [isModularPair_def] at h ⊢; rw [sup_comm, inf_comm, add_comm Y.rank X.rank]; exact h

theorem isModularPair_comm (X Y : Flat A) : IsModularPair A X Y ↔ IsModularPair A Y X :=
  ⟨isModularPair_symm, isModularPair_symm⟩

@[simp] theorem isModularPair_self (X : Flat A) : IsModularPair A X X := by
  simp [isModularPair_def]

@[simp] theorem isModularPair_bot_left (Y : Flat A) : IsModularPair A ⊥ Y := by
  simp [isModularPair_def]

@[simp] theorem isModularPair_bot_right (X : Flat A) : IsModularPair A X ⊥ :=
  isModularPair_symm (isModularPair_bot_left A X)

@[simp] theorem isModularPair_top_left (Y : Flat A) : IsModularPair A ⊤ Y := by
  simp [isModularPair_def]

@[simp] theorem isModularPair_top_right (X : Flat A) : IsModularPair A X ⊤ :=
  isModularPair_symm (isModularPair_top_left A X)

/-- Every comparable pair of flats is modular. -/
theorem isModularPair_of_le {A : Finset (ℙ K (Dual K V))} {X Y : Flat A} (h : X ≤ Y) :
    IsModularPair A X Y := by
  rw [isModularPair_def, sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]

/-- Since `(X ⊔ Y).rank + (X ⊓ Y).rank ≤ X.rank + Y.rank` holds universally, modularity is
equivalent to the reverse inequality. -/
theorem isModularPair_iff_le (X Y : Flat A) :
    IsModularPair A X Y ↔ X.rank + Y.rank ≤ (X ⊔ Y).rank + (X ⊓ Y).rank :=
  ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (Flat.rank_sup_add_rank_inf_le X Y) h⟩

/-- Linear-algebraic characterization: `(X, Y)` is modular in `Flat A` iff `X.subspace ⊔ Y.subspace`
is itself a flat of `A`. -/
theorem isModularPair_iff_subspace_sup_flat (X Y : Flat A) :
    IsModularPair A X Y ↔ X.subspace ⊔ Y.subspace ∈ flatFinset A := by
  have hmod := finrank_quot_modular (A := A) X.center_le_subspace Y.center_le_subspace
  have hle : X.subspace ⊔ Y.subspace ≤ (X ⊓ Y).subspace :=
    le_center_localize A (X.subspace ⊔ Y.subspace)
  have hA_le : center A ≤ X.subspace ⊔ Y.subspace :=
    X.center_le_subspace.trans (le_sup_left (b := Y.subspace))
  rw [isModularPair_def, Flat.rank_def (X ⊔ Y), Flat.rank_def (X ⊓ Y), Flat.rank_def X,
    Flat.rank_def Y, Flat.subspace_sup, mem_flatFinset_iff_center_localize]
  refine ⟨fun hm ↦ ?_, fun hflat ↦ by rw [Flat.subspace_inf, hflat]; exact hmod⟩
  have h := (finrank_quot_eq_iff_eq_of_le hA_le hle).mp (by omega)
  rw [Flat.subspace_inf] at h; exact h.symm
end PairAPI

private lemma isModularPair_of_orderIso {A : Finset (ℙ K (Dual K V))}
    {B : Finset (ℙ K (Dual K W))} (φ : Flat A ≃o Flat B)
    (hrank : ∀ X : Flat A, (φ X).rank = X.rank) (X Y : Flat A) :
    IsModularPair B (φ X) (φ Y) ↔ IsModularPair A X Y := by
  rw [isModularPair_def, isModularPair_def, ← map_sup φ, ← map_inf φ,
    hrank (X ⊔ Y), hrank (X ⊓ Y), hrank X, hrank Y]

theorem isModularPair_mapCentral_iff (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (X Y : Flat A) :
    IsModularPair (mapCentral e A) (flatOrderIsoMapCentral e A X) (flatOrderIsoMapCentral e A Y) ↔
      IsModularPair A X Y :=
  isModularPair_of_orderIso (flatOrderIsoMapCentral e A) (rank_flatOrderIsoMapCentral e A) X Y

theorem isModularPair_essentialize_iff (A : Finset (ℙ K (Dual K V))) (X Y : Flat A) :
    IsModularPair (essentialize A) (flatOrderIsoEssentialize A X) (flatOrderIsoEssentialize A Y) ↔
      IsModularPair A X Y :=
  isModularPair_of_orderIso (flatOrderIsoEssentialize A) (rank_flatOrderIsoEssentialize A) X Y

theorem isModularPair_toLocalize_iff {A : Finset (ℙ K (Dual K V))} {Z X Y : Flat A}
    (hX : X ≤ Z) (hY : Y ≤ Z) :
    IsModularPair (localize A Z.subspace) (X.toLocalize hX) (Y.toLocalize hY) ↔
      IsModularPair A X Y := by
  rw [isModularPair_def, isModularPair_def, ← Flat.toLocalize_sup hX hY,
    ← Flat.toLocalize_inf hX hY, Flat.rank_toLocalize, Flat.rank_toLocalize,
    Flat.rank_toLocalize, Flat.rank_toLocalize]

/-- A flat `X : Flat A` is modular if it forms a modular pair with every flat `Y : Flat A`. -/
def IsModularFlat (A : Finset (ℙ K (Dual K V))) (X : Flat A) : Prop :=
  ∀ Y : Flat A, IsModularPair A X Y

lemma isModularFlat_def (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    IsModularFlat A X ↔ ∀ Y : Flat A, IsModularPair A X Y := by rfl

@[simp] theorem isModularFlat_bot (A : Finset (ℙ K (Dual K V))) : IsModularFlat A ⊥ :=
  fun Y ↦ isModularPair_bot_left A Y

@[simp] theorem isModularFlat_top (A : Finset (ℙ K (Dual K V))) : IsModularFlat A ⊤ :=
  fun Y ↦ isModularPair_top_left A Y

/-- Every rank-`1` flat (atom) of a central hyperplane arrangement is modular. -/
theorem isModularFlat_of_rank_one {A : Finset (ℙ K (Dual K V))} {X : Flat A} (hX : X.rank = 1) :
    IsModularFlat A X := fun Y ↦ by
  by_cases hle : X ≤ Y
  · exact isModularPair_of_le hle
  · rw [isModularPair_iff_subspace_sup_flat]; rw [Flat.rank_def] at hX
    have hlt : X.subspace < X.subspace ⊔ Y.subspace :=
      lt_of_le_of_ne le_sup_left fun h ↦ hle (Flat.le_iff.mpr (sup_eq_left.mp h.symm))
    rw [eq_top_of_gt_finrank_quot_eq_one (A := A) X.center_le_subspace hX hlt]
    exact top_mem_flatFinset A

/-- Every hyperplane atom `Flat.ofHyperplane A hH` is a modular flat of `A`. -/
theorem isModularFlat_ofHyperplane {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) : IsModularFlat A (Flat.ofHyperplane A hH) :=
  isModularFlat_of_rank_one (Flat.rank_ofHyperplane A hH)

private lemma isModularFlat_of_orderIso {A : Finset (ℙ K (Dual K V))}
    {B : Finset (ℙ K (Dual K W))} (φ : Flat A ≃o Flat B)
    (hrank : ∀ X : Flat A, (φ X).rank = X.rank) (X : Flat A) :
    IsModularFlat B (φ X) ↔ IsModularFlat A X := by
  refine ⟨fun h Y ↦ (isModularPair_of_orderIso φ hrank X Y).mp (h (φ Y)), fun h Y ↦ ?_⟩
  rw [← φ.apply_symm_apply Y]
  exact (isModularPair_of_orderIso φ hrank X (φ.symm Y)).mpr (h (φ.symm Y))

theorem isModularFlat_mapCentral_iff (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    IsModularFlat (mapCentral e A) (flatOrderIsoMapCentral e A X) ↔ IsModularFlat A X :=
  isModularFlat_of_orderIso (flatOrderIsoMapCentral e A) (rank_flatOrderIsoMapCentral e A) X

theorem isModularFlat_essentialize_iff (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    IsModularFlat (essentialize A) (flatOrderIsoEssentialize A X) ↔ IsModularFlat A X :=
  isModularFlat_of_orderIso (flatOrderIsoEssentialize A) (rank_flatOrderIsoEssentialize A) X

/-- Modularity descends to localizations: if `X ≤ Z` and `X` is modular in `A`, then
`X.toLocalize hXZ` is modular in `localize A Z.subspace`. -/
theorem isModularFlat_localize {A : Finset (ℙ K (Dual K V))} {X Z : Flat A} (hXZ : X ≤ Z)
    (hX : IsModularFlat A X) :
    IsModularFlat (localize A Z.subspace) (X.toLocalize hXZ) := fun Y ↦ by
  rw [← toLocalize_ofLocalize Y, isModularPair_toLocalize_iff hXZ (ofLocalize_le Y)]
  exact hX (ofLocalize Y)

private lemma rank_sup_of_coatom_not_le {A : Finset (ℙ K (Dual K V))} {X Y : Flat A}
    (hco : X.rank + 1 = rank A) (hnot : ¬ Y ≤ X) : (X ⊔ Y).rank = X.rank + 1 := by
  have h1 := Flat.rank_lt_of_lt <| lt_of_le_of_ne le_sup_left fun h ↦
    hnot (le_sup_right.trans h.symm.le)
  have h2 := Flat.rank_mono (le_top : X ⊔ Y ≤ ⊤); rw [Flat.rank_top] at h2; omega

/-- Stanley transitivity through a modular coatom: if `X` is a modular coatom of `A` and
`Z ≤ X` is modular in `localize A X.subspace`, then `Z` is modular in `A`. -/
theorem isModularFlat_of_localize_of_coatom {A : Finset (ℙ K (Dual K V))} {X Z : Flat A}
    (hco : X.rank + 1 = rank A) (hX : IsModularFlat A X) (hZX : Z ≤ X)
    (hZ : IsModularFlat (localize A X.subspace) (Z.toLocalize hZX)) :
    IsModularFlat A Z := fun Y ↦ by
  by_cases hYX : Y ≤ X
  · exact (isModularPair_toLocalize_iff hZX hYX).mp (hZ (Y.toLocalize hYX))
  · have hmodX := hX Y; rw [isModularPair_def, rank_sup_of_coatom_not_le hco hYX] at hmodX
    have hmodZ := (isModularPair_toLocalize_iff hZX inf_le_left).mp
      (hZ ((X ⊓ Y).toLocalize inf_le_left))
    rw [isModularPair_def, ← inf_assoc, inf_eq_left.mpr hZX] at hmodZ
    have hZlt := Flat.rank_lt_of_lt <| lt_of_le_of_ne (sup_le_sup_left inf_le_right Z) fun h ↦
      hYX (le_sup_right.trans (h.symm.le.trans (sup_le hZX inf_le_left)))
    exact (isModularPair_iff_le A Z Y).mpr (by omega)

/-- For a modular coatom `X` of `A`, every pair of distinct hyperplanes `H₁, H₂ ∈ A` with
`H₁ ∉ localize A X.subspace` determines a **unique** hyperplane `H₃ ∈ localize A X.subspace`
containing `hyperplane H₁ ⊓ hyperplane H₂`. -/
theorem existsUnique_mem_localize_of_isModularCoatom {A : Finset (ℙ K (Dual K V))} {X : Flat A}
    (hco : X.rank + 1 = rank A) (hX : IsModularFlat A X) {H₁ H₂ : ℙ K (Dual K V)}
    (h₁ : H₁ ∈ A) (h₂ : H₂ ∈ A) (hne : H₁ ≠ H₂) (hn₁ : H₁ ∉ localize A X.subspace) :
    ∃! H₃ : ℙ K (Dual K V),
      H₃ ∈ localize A X.subspace ∧ hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃ := by
  let Y : Flat A := Flat.ofHyperplane A h₁ ⊔ Flat.ofHyperplane A h₂
  have hYsub : Y.subspace = hyperplane H₁ ⊓ hyperplane H₂ := by
    rw [Flat.subspace_sup, Flat.subspace_ofHyperplane, Flat.subspace_ofHyperplane]
  have hYrk : Y.rank = 2 := by rw [Flat.rank_def, hYsub]; exact finrank_quotient_inf_hyperplane hne
  have hnot : ¬ Y ≤ X := fun hle ↦
    hn₁ (mem_localize_iff.mpr ⟨h₁, (Flat.le_iff.mp hle).trans (hYsub ▸ inf_le_left)⟩)
  have hmod := hX Y; rw [isModularPair_def, rank_sup_of_coatom_not_le hco hnot, hYrk] at hmod
  obtain ⟨H₃, hH₃A, hH₃eq⟩ := Flat.exists_ofHyperplane_eq_of_rank_one (X := X ⊓ Y) (by omega)
  have hsub : hyperplane H₃ = (X ⊓ Y).subspace :=
    (Flat.subspace_ofHyperplane A hH₃A).symm.trans (congrArg Flat.subspace hH₃eq)
  have hXle : X.subspace ≤ hyperplane H₃ := hsub ▸ Flat.le_iff.mp inf_le_left
  have hYle : hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃ :=
    hYsub ▸ hsub ▸ Flat.le_iff.mp inf_le_right
  refine ⟨H₃, ⟨mem_localize_iff.mpr ⟨hH₃A, hXle⟩, hYle⟩, fun H' ⟨hH'loc, hH'le⟩ ↦ ?_⟩
  by_contra hne'
  have heq := inf_hyperplane_eq_inf_of_le hne hne' hH'le hYle
  exact hn₁ (mem_localize_iff.mpr ⟨h₁,
    (le_inf (mem_localize_iff.mp hH'loc).2 hXle).trans (heq.symm.le.trans inf_le_left)⟩)

/-- Björner–Edelman–Ziegler modular coatom criterion: a coatom `X` of `Flat A`
(`X.rank + 1 = rank A`) is modular iff for every pair of distinct hyperplanes `H₁, H₂ ∈ A` outside
`localize A X.subspace`, some `H₃ ∈ localize A X.subspace` contains
`hyperplane H₁ ⊓ hyperplane H₂`. -/
theorem isModularFlat_iff_of_rank_eq_sub_one {A : Finset (ℙ K (Dual K V))} {X : Flat A}
    (hco : X.rank + 1 = rank A) :
    IsModularFlat A X ↔
      ∀ H₁ ∈ A, ∀ H₂ ∈ A, H₁ ≠ H₂ →
        H₁ ∉ localize A X.subspace → H₂ ∉ localize A X.subspace →
        ∃ H₃ ∈ localize A X.subspace, hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃ := by
  refine ⟨fun hX H₁ h₁ H₂ h₂ hne hn₁ _ ↦
    let ⟨H₃, hH₃, _⟩ := existsUnique_mem_localize_of_isModularCoatom hco hX h₁ h₂ hne hn₁
    ⟨H₃, hH₃.1, hH₃.2⟩, fun hcrit Y ↦ ?_⟩
  by_cases hYX : Y ≤ X
  · exact isModularPair_symm (isModularPair_of_le hYX)
  · have hex₁ : ∃ H₁ ∈ localize A Y.subspace, ¬ X.subspace ≤ hyperplane H₁ := by
      by_contra hall; push Not at hall
      exact hYX (Flat.le_iff.mpr (by rw [← center_localize_flat Y]; exact le_center_iff.mpr hall))
    obtain ⟨H₁, hH₁locY, hnotX₁⟩ := hex₁; obtain ⟨hH₁A, hYle₁⟩ := mem_localize_iff.mp hH₁locY
    have hn₁ : H₁ ∉ localize A X.subspace := fun h ↦ hnotX₁ (mem_localize_iff.mp h).2
    have hinf_eq : (X ⊓ Y).subspace ⊓ hyperplane H₁ = Y.subspace := by
      refine le_antisymm ?_ (le_inf (Flat.le_iff.mp inf_le_right) hYle₁)
      rw [← center_localize_flat Y]; intro v ⟨hvZ, hv₁⟩; rw [mem_center_iff]
      intro H hHlocY; obtain ⟨hHA, hYleH⟩ := mem_localize_iff.mp hHlocY
      by_cases hH₁ : H = H₁
      · exact hH₁ ▸ hv₁
      · by_cases hHlocX : H ∈ localize A X.subspace
        · exact center_le_hyperplane
            (mem_localize_iff.mpr ⟨hHA, sup_le (mem_localize_iff.mp hHlocX).2 hYleH⟩) hvZ
        · obtain ⟨H₃, hH₃locX, hle₃⟩ := hcrit H₁ hH₁A H hHA (Ne.symm hH₁) hn₁ hHlocX
          have hmem₃ : H₃ ∈ localize A (X.subspace ⊔ Y.subspace) := mem_localize_iff.mpr
            ⟨(mem_localize_iff.mp hH₃locX).1,
              sup_le (mem_localize_iff.mp hH₃locX).2 ((le_inf hYle₁ hYleH).trans hle₃)⟩
          have h13 : H₁ ≠ H₃ := fun h ↦ hn₁ (h ▸ hH₃locX)
          have heq := inf_hyperplane_eq_inf_of_le (Ne.symm hH₁) h13 inf_le_left hle₃
          exact (heq.symm.le ⟨hv₁, center_le_hyperplane hmem₃ hvZ⟩).2
    have hsup_top : (X ⊓ Y).subspace ⊔ hyperplane H₁ = ⊤ := by
      rw [sup_comm]
      exact sup_eq_top_of_hyperplane_not_le fun h ↦ hnotX₁ ((Flat.le_iff.mp inf_le_left).trans h)
    have hmod := finrank_quot_modular (A := A) (X ⊓ Y).center_le_subspace
      (center_le_hyperplane hH₁A)
    rw [hinf_eq, hsup_top, finrank_quot_top, finrank_quotient_hyperplane H₁] at hmod
    rw [isModularPair_def, rank_sup_of_coatom_not_le hco hYX, Flat.rank_def (X ⊓ Y),
      Flat.rank_def Y]; omega
end Modular

/-! ### 3. Supersolvable arrangements (`IsSupersolvable`) -/

section Supersolvable
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A finite central hyperplane arrangement `A` is *supersolvable* (in Stanley's sense) if
`Flat A` admits a maximal chain of modular flats `⊥ = c 0 < c 1 < ⋯ < c (rank A) = ⊤` with
`(c i).rank = i`. -/
def IsSupersolvable (A : Finset (ℙ K (Dual K V))) : Prop :=
  ∃ c : Fin (rank A + 1) → Flat A,
    c 0 = ⊥ ∧ c (Fin.last (rank A)) = ⊤ ∧ StrictMono c ∧
    (∀ i, (c i).rank = i.val) ∧ (∀ i, IsModularFlat A (c i))

lemma isSupersolvable_def (A : Finset (ℙ K (Dual K V))) :
    IsSupersolvable A ↔
      ∃ c : Fin (rank A + 1) → Flat A, c 0 = ⊥ ∧ c (Fin.last (rank A)) = ⊤ ∧ StrictMono c ∧
        (∀ i, (c i).rank = i.val) ∧ (∀ i, IsModularFlat A (c i)) := by rfl

/-- The empty central hyperplane arrangement is supersolvable. -/
@[simp] theorem isSupersolvable_empty : IsSupersolvable (∅ : Finset (ℙ K (Dual K V))) := by
  refine ⟨fun _ ↦ ⊥, rfl, Flat.ext (by rw [Flat.subspace_bot, Flat.subspace_top, center_empty]),
    fun i j hij ↦ ?_, fun i ↦ ?_, fun _ ↦ isModularFlat_bot ∅⟩
  · have hi : i.val < 1 := by simpa [rank_empty] using i.isLt
    have hj : j.val < 1 := by simpa [rank_empty] using j.isLt
    exact absurd hij (by omega)
  · have hi : i.val < 1 := by simpa [rank_empty] using i.isLt
    rw [Flat.rank_bot]; omega

private lemma isSupersolvable_of_orderIso_mp {A : Finset (ℙ K (Dual K V))}
    {B : Finset (ℙ K (Dual K W))} (φ : Flat A ≃o Flat B)
    (hrank : ∀ X : Flat A, (φ X).rank = X.rank) (hA : IsSupersolvable A) :
    IsSupersolvable B := by
  obtain ⟨c, hc0, hcl, hsm, hrk, hmod⟩ := hA
  have hr' : rank B = rank A := by
    have h := hrank ⊤; rwa [map_top, Flat.rank_top, Flat.rank_top] at h
  let eFin : Fin (rank B + 1) ≃o Fin (rank A + 1) := Fin.castOrderIso (by rw [hr'])
  refine ⟨fun i ↦ φ (c (eFin i)), ?_, ?_, φ.strictMono.comp (hsm.comp eFin.strictMono),
    fun i ↦ by dsimp only; rw [hrank, hrk]; rfl,
    fun i ↦ (isModularFlat_of_orderIso φ hrank (c (eFin i))).mpr (hmod (eFin i))⟩
  · dsimp only; rw [show eFin 0 = 0 from Fin.ext rfl, hc0, map_bot]
  · dsimp only; rw [show eFin (Fin.last (rank B)) = Fin.last (rank A) from Fin.ext hr', hcl,
      map_top]

/-- Supersolvability is invariant under linear equivalence of ambient vector spaces. -/
theorem isSupersolvable_mapCentral_iff (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    IsSupersolvable (mapCentral e A) ↔ IsSupersolvable A :=
  ⟨isSupersolvable_of_orderIso_mp (flatOrderIsoMapCentral e A).symm fun Y ↦ by
      have h := rank_flatOrderIsoMapCentral e A ((flatOrderIsoMapCentral e A).symm Y)
      rw [OrderIso.apply_symm_apply] at h; exact h.symm,
    isSupersolvable_of_orderIso_mp (flatOrderIsoMapCentral e A) (rank_flatOrderIsoMapCentral e A)⟩

/-- An arrangement is supersolvable if and only if its essentialization is supersolvable. -/
theorem isSupersolvable_essentialize_iff (A : Finset (ℙ K (Dual K V))) :
    IsSupersolvable (essentialize A) ↔ IsSupersolvable A :=
  ⟨isSupersolvable_of_orderIso_mp (flatOrderIsoEssentialize A).symm fun Y ↦ by
      have h := rank_flatOrderIsoEssentialize A ((flatOrderIsoEssentialize A).symm Y)
      rw [OrderIso.apply_symm_apply] at h; exact h.symm,
    isSupersolvable_of_orderIso_mp (flatOrderIsoEssentialize A) (rank_flatOrderIsoEssentialize A)⟩

/-- Recursive characterization: for `rank A > 0`, `A` is supersolvable iff `Flat A` has a modular
coatom `X` whose localization `localize A X.subspace` is supersolvable. -/
theorem isSupersolvable_iff_exists_modular_coatom {A : Finset (ℙ K (Dual K V))}
    (hpos : 0 < rank A) :
    IsSupersolvable A ↔
      ∃ X : Flat A, X.rank + 1 = rank A ∧ IsModularFlat A X ∧
        IsSupersolvable (localize A X.subspace) := by
  constructor
  · rintro ⟨c, hc0, _, hsm, hrk, hmod⟩
    let i₀ : Fin (rank A + 1) := ⟨rank A - 1, by omega⟩
    have hXrk : (c i₀).rank = rank A - 1 := hrk i₀
    have hrl : rank (localize A (c i₀).subspace) = rank A - 1 := by rw [rank_localize_flat, hXrk]
    let emb : Fin (rank (localize A (c i₀).subspace) + 1) → Fin (rank A + 1) :=
      fun j ↦ ⟨j.val, by omega⟩
    have hle : ∀ j, c (emb j) ≤ c i₀ := fun j ↦ hsm.monotone (show emb j ≤ i₀ by
      change j.val ≤ rank A - 1; omega)
    refine ⟨c i₀, by omega, hmod i₀, fun j ↦ (c (emb j)).toLocalize (hle j), ?_, ?_,
      fun j₁ j₂ hj ↦ Flat.lt_iff.mpr (Flat.lt_iff.mp (hsm (show emb j₁ < emb j₂ from hj))),
      fun j ↦ by rw [Flat.rank_toLocalize, hrk],
      fun j ↦ isModularFlat_localize (hle j) (hmod (emb j))⟩
    · exact Flat.ext (by rw [Flat.subspace_toLocalize, show emb 0 = 0 from Fin.ext rfl, hc0,
        Flat.subspace_bot, Flat.subspace_bot])
    · exact Flat.ext (by rw [Flat.subspace_toLocalize,
        show emb (Fin.last _) = i₀ from Fin.ext hrl, Flat.subspace_top, center_localize_flat])
  · rintro ⟨X, hco, hXmod, ⟨c', hc'0, _, hc'sm, hc'rk, hc'mod⟩⟩
    have hrl : rank (localize A X.subspace) = X.rank := rank_localize_flat X
    let c : Fin (rank A + 1) → Flat A := fun i ↦
      if hi : i.val < rank A then ofLocalize (c' ⟨i.val, by omega⟩) else ⊤
    have hc_lt : ∀ (i : Fin (rank A + 1)) (hi : i.val < rank A), c i < ⊤ := fun i hi ↦
      lt_of_le_of_ne le_top fun heq ↦ by
        have h1 := congrArg Flat.rank heq
        simp only [c, hi, ↓reduceDIte, rank_ofLocalize, hc'rk, Flat.rank_top] at h1; omega
    refine ⟨c, ?_, by simp [c], ?_, ?_, ?_⟩
    · simp only [c, Fin.val_zero, hpos, ↓reduceDIte]
      exact Flat.ext (by rw [subspace_ofLocalize, show (⟨0, by omega⟩ : Fin _) = 0 from Fin.ext rfl,
        hc'0, Flat.subspace_bot, Flat.subspace_bot])
    · intro i j hij; by_cases hj : j.val < rank A
      · have hi : i.val < rank A := lt_trans hij hj; simp only [c, hi, hj, ↓reduceDIte]
        exact Flat.lt_iff.mpr (Flat.lt_iff.mp
          (hc'sm (show (⟨i.val, by omega⟩ : Fin _) < ⟨j.val, by omega⟩ from hij)))
      · simp only [c, hj, ↓reduceDIte]; exact hc_lt i (by omega)
    · intro i; by_cases hi : i.val < rank A
      · simp only [c, hi, ↓reduceDIte, rank_ofLocalize, hc'rk]
      · simp only [c, hi, ↓reduceDIte, Flat.rank_top]; omega
    · intro i; by_cases hi : i.val < rank A
      · simp only [c, hi, ↓reduceDIte]
        refine isModularFlat_of_localize_of_coatom hco hXmod (ofLocalize_le _) ?_
        rw [toLocalize_ofLocalize]; exact hc'mod ⟨i.val, by omega⟩
      · simp only [c, hi, ↓reduceDIte, isModularFlat_top]

/-- Every central hyperplane arrangement of rank at most `2` is supersolvable. -/
theorem isSupersolvable_of_rank_le_two {A : Finset (ℙ K (Dual K V))} (h : rank A ≤ 2) :
    IsSupersolvable A := by
  have h1 : ∀ B : Finset (ℙ K (Dual K V)), rank B = 1 → IsSupersolvable B := fun B hB ↦
    (isSupersolvable_iff_exists_modular_coatom (by omega)).mpr
      ⟨⊥, by rw [Flat.rank_bot, hB], isModularFlat_bot B,
        by rw [Flat.subspace_bot, localize_top]; exact isSupersolvable_empty⟩
  rcases (show rank A = 0 ∨ rank A = 1 ∨ rank A = 2 by omega) with hr0 | hr1 | hr2
  · rw [(rank_eq_zero_iff A).mp hr0]; exact isSupersolvable_empty
  · exact h1 A hr1
  · obtain ⟨H, hHA⟩ : A.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hem ↦ by
      rw [hem, rank_empty] at hr2; omega
    exact (isSupersolvable_iff_exists_modular_coatom (by omega)).mpr
      ⟨Flat.ofHyperplane A hHA, by rw [Flat.rank_ofHyperplane, hr2],
        isModularFlat_ofHyperplane hHA, h1 _ (by rw [rank_localize_flat, Flat.rank_ofHyperplane])⟩
end Supersolvable

/-! ### 4. Björner–Edelman–Ziegler supersolvable filtrations -/

section Filtration
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A Björner–Edelman–Ziegler supersolvable filtration of `A`: an ascending chain
`∅ = F 0 ⊆ F 1 ⊆ ⋯ ⊆ F r = A` with `rank (F i) = i` such that for every step `i` and distinct
hyperplanes `H₁, H₂ ∈ F (i + 1) \ F i`, some `H₃ ∈ F i` contains
`hyperplane H₁ ⊓ hyperplane H₂`. -/
def IsSupersolvableFiltration {r : ℕ} (A : Finset (ℙ K (Dual K V)))
    (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) : Prop :=
  F 0 = ∅ ∧ F (Fin.last r) = A ∧ (∀ i : Fin r, F i.castSucc ⊆ F i.succ) ∧
  (∀ i : Fin (r + 1), rank (F i) = i.val) ∧
  (∀ i : Fin r, ∀ H₁ ∈ F i.succ, ∀ H₂ ∈ F i.succ,
    H₁ ∉ F i.castSucc → H₂ ∉ F i.castSucc → H₁ ≠ H₂ →
    ∃ H₃ ∈ F i.castSucc, hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃)

lemma isSupersolvableFiltration_def {r : ℕ} (A : Finset (ℙ K (Dual K V)))
    (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) :
    IsSupersolvableFiltration A F ↔
      F 0 = ∅ ∧ F (Fin.last r) = A ∧ (∀ i : Fin r, F i.castSucc ⊆ F i.succ) ∧
      (∀ i : Fin (r + 1), rank (F i) = i.val) ∧
      (∀ i : Fin r, ∀ H₁ ∈ F i.succ, ∀ H₂ ∈ F i.succ,
        H₁ ∉ F i.castSucc → H₂ ∉ F i.castSucc → H₁ ≠ H₂ →
        ∃ H₃ ∈ F i.castSucc, hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃) := by rfl

/-- Equivalent formulation of `IsSupersolvableFiltration` using `F i.succ \ F i.castSucc`. -/
theorem isSupersolvableFiltration_iff_sdiff [DecidableEq (ℙ K (Dual K V))] {r : ℕ}
    (A : Finset (ℙ K (Dual K V))) (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) :
    IsSupersolvableFiltration A F ↔
      F 0 = ∅ ∧ F (Fin.last r) = A ∧ (∀ i : Fin r, F i.castSucc ⊆ F i.succ) ∧
      (∀ i : Fin (r + 1), rank (F i) = i.val) ∧
      (∀ i : Fin r, ∀ H₁ ∈ F i.succ \ F i.castSucc, ∀ H₂ ∈ F i.succ \ F i.castSucc,
        H₁ ≠ H₂ → ∃ H₃ ∈ F i.castSucc, hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃) := by
  rw [isSupersolvableFiltration_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun i ↦
    ⟨fun h H₁ h₁ H₂ h₂ hne ↦ by
        rw [Finset.mem_sdiff] at h₁ h₂; exact h H₁ h₁.1 H₂ h₂.1 h₁.2 h₂.2 hne,
      fun h H₁ h₁ H₂ h₂ hn₁ hn₂ hne ↦
        h H₁ (Finset.mem_sdiff.mpr ⟨h₁, hn₁⟩) H₂ (Finset.mem_sdiff.mpr ⟨h₂, hn₂⟩) hne⟩

namespace IsSupersolvableFiltration
section
variable {r : ℕ} {A : Finset (ℙ K (Dual K V))} {F : Fin (r + 1) → Finset (ℙ K (Dual K V))}
/-- The length `r` of a supersolvable filtration of `A` equals `rank A`. -/
theorem rank_eq (hF : IsSupersolvableFiltration A F) : r = rank A := by
  have h := hF.2.2.2.1 (Fin.last r); rw [hF.2.1, Fin.val_last] at h; exact h.symm

/-- A supersolvable filtration is monotone under `≤` on `Fin (r + 1)`. -/
theorem monotone (hF : IsSupersolvableFiltration A F) : Monotone F :=
  Fin.monotone_iff_le_succ.mpr hF.2.2.1

/-- Every level `F i` of a supersolvable filtration is a subset of `A`. -/
theorem subset (hF : IsSupersolvableFiltration A F) (i : Fin (r + 1)) : F i ⊆ A :=
  hF.2.1 ▸ hF.monotone (Fin.le_last i)

private lemma localize_step_eq (hF : IsSupersolvableFiltration A F) (i : Fin r) :
    F i.castSucc = localize (F i.succ) (center (F i.castSucc)) := by
  ext H; rw [mem_localize_iff]
  refine ⟨fun hH ↦ ⟨hF.2.2.1 i hH, center_le_hyperplane hH⟩, fun ⟨hHsucc, hcle⟩ ↦ ?_⟩
  by_contra hnH
  have hlt : center (F i.succ) < center (F i.castSucc) :=
    lt_of_le_of_ne (center_mono (hF.2.2.1 i)) fun heq ↦ by
      have hr₁ := hF.2.2.2.1 i.castSucc; have hr₂ := hF.2.2.2.1 i.succ
      rw [rank_def, heq, ← rank_def] at hr₂; simp at hr₁ hr₂; omega
  have hex : ∃ H₂ ∈ F i.succ, ¬ center (F i.castSucc) ≤ hyperplane H₂ := by
    by_contra hall; push Not at hall
    exact hlt.ne (le_antisymm hlt.le (le_center_iff.mpr hall))
  obtain ⟨H₂, hH₂succ, hnot₂⟩ := hex
  have hne : H ≠ H₂ := fun heq ↦ hnot₂ (heq ▸ hcle)
  obtain ⟨H₃, hH₃, hle₃⟩ := hF.2.2.2.2 i H hHsucc H₂ hH₂succ hnH
    (fun h ↦ hnot₂ (center_le_hyperplane h)) hne
  have hne3 : H ≠ H₃ := fun h ↦ hnH (h ▸ hH₃)
  have heq := inf_hyperplane_eq_inf_of_le hne hne3 inf_le_left hle₃
  exact hnot₂ ((le_inf hcle (center_le_hyperplane hH₃)).trans (heq.symm.le.trans inf_le_right))

/-- Every level `F i` of a supersolvable filtration is closed: `F i = localize A (center (F i))`. -/
theorem localize_center_eq (hF : IsSupersolvableFiltration A F) (i : Fin (r + 1)) :
    F i = localize A (center (F i)) := by
  suffices ∀ d (j : Fin (r + 1)), r - j.val = d → F j = localize A (center (F j)) from
    this (r - i.val) i rfl
  intro d; induction d with
  | zero => intro j hj; rw [show j = Fin.last r from Fin.ext (by rw [Fin.val_last]; omega),
      hF.2.1, (localize_eq_self_iff A (center A)).mpr le_rfl]
  | succ d ih =>
    intro j hj; let k : Fin r := ⟨j.val, by omega⟩; have hkc : k.castSucc = j := Fin.ext rfl
    have hih := ih k.succ (by change r - (j.val + 1) = d; omega)
    conv_lhs => rw [← hkc, hF.localize_step_eq k, hih]
    rw [localize_localize_eq_of_le (center_mono (hF.2.2.1 k)), hkc]

/-- Every pair of distinct hyperplanes `H₁, H₂ ∈ F (i + 1) \ F i` determines a **unique**
hyperplane `H₃ ∈ F i` containing `hyperplane H₁ ⊓ hyperplane H₂`. -/
theorem existsUnique_mem_prev (hF : IsSupersolvableFiltration A F) (i : Fin r)
    {H₁ H₂ : ℙ K (Dual K V)} (h₁ : H₁ ∈ F i.succ) (h₂ : H₂ ∈ F i.succ)
    (hn₁ : H₁ ∉ F i.castSucc) (hn₂ : H₂ ∉ F i.castSucc) (hne : H₁ ≠ H₂) :
    ∃! H₃ : ℙ K (Dual K V),
      H₃ ∈ F i.castSucc ∧ hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃ := by
  obtain ⟨H₃, hH₃, hle₃⟩ := hF.2.2.2.2 i H₁ h₁ H₂ h₂ hn₁ hn₂ hne
  refine ⟨H₃, ⟨hH₃, hle₃⟩, fun H' ⟨hH', hle'⟩ ↦ ?_⟩; by_contra hne'
  have heq := inf_hyperplane_eq_inf_of_le hne hne' hle' hle₃
  have hmem : H₁ ∈ localize (F i.succ) (center (F i.castSucc)) := mem_localize_iff.mpr ⟨h₁,
    (le_inf (center_le_hyperplane hH') (center_le_hyperplane hH₃)).trans
      (heq.symm.le.trans inf_le_left)⟩
  rw [← hF.localize_step_eq i] at hmem; exact hn₁ hmem

/-- Every step of a supersolvable filtration adds at least one new hyperplane. -/
theorem card_sdiff_pos [DecidableEq (ℙ K (Dual K V))] (hF : IsSupersolvableFiltration A F)
    (i : Fin r) : 0 < (F i.succ \ F i.castSucc).card := by
  rw [Finset.card_pos, ← Finset.ne_empty_iff_nonempty]; intro hem
  have heq : F i.succ = F i.castSucc :=
    Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hem) (hF.2.2.1 i)
  have hr₁ := hF.2.2.2.1 i.castSucc; have hr₂ := hF.2.2.2.1 i.succ
  rw [heq] at hr₂; simp only [Fin.val_castSucc, Fin.val_succ] at hr₁ hr₂; omega

/-- The step-difference cardinalities of a supersolvable filtration sum to `A.card`. -/
theorem sum_card_sdiff [DecidableEq (ℙ K (Dual K V))] (hF : IsSupersolvableFiltration A F) :
    ∑ i : Fin r, (F i.succ \ F i.castSucc).card = A.card := by
  have hsum : ∀ (m : ℕ) (G : Fin (m + 1) → Finset (ℙ K (Dual K V))),
      (∀ i : Fin m, G i.castSucc ⊆ G i.succ) →
      ∑ i : Fin m, (G i.succ \ G i.castSucc).card + (G 0).card = (G (Fin.last m)).card := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro G hG; rw [Fin.sum_univ_castSucc]
      have hsc : ∀ j : Fin m, j.castSucc.succ = j.succ.castSucc := fun _ ↦ Fin.ext rfl
      have hprev := ih (fun j ↦ G j.castSucc) fun j ↦ by rw [← hsc j]; exact hG j.castSucc
      have hcard := Finset.card_sdiff_add_card_eq_card (hG (Fin.last m))
      have : ∑ i : Fin m, (G i.castSucc.succ \ G i.castSucc.castSucc).card =
          ∑ i : Fin m, (G i.succ.castSucc \ G i.castSucc.castSucc).card :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hsc i]
      have h0 : G (0 : Fin (m + 1)).castSucc = G 0 := rfl
      have htop : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := Fin.ext (by simp)
      rw [h0] at hprev; rw [htop] at hcard ⊢; omega
  have h := hsum r F hF.2.2.1; rw [hF.1, Finset.card_empty, add_zero, hF.2.1] at h; exact h

/-- Linear equivalences transport supersolvable filtrations. -/
theorem mapCentral (e : V ≃ₗ[K] W) (hF : IsSupersolvableFiltration A F) :
    IsSupersolvableFiltration (HyperplaneArrangement.mapCentral e A)
      (fun i ↦ HyperplaneArrangement.mapCentral e (F i)) := by
  refine ⟨by dsimp only; rw [hF.1, mapCentral_empty], by dsimp only; rw [hF.2.1],
    fun i H hH ↦ (mem_mapCentral_iff e).mpr (hF.2.2.1 i ((mem_mapCentral_iff e).mp hH)),
    fun i ↦ by dsimp only; rw [rank_mapCentral, hF.2.2.2.1 i], ?_⟩
  intro i H₁' h₁' H₂' h₂' hn₁' hn₂' hne'
  obtain ⟨H₁, h₁, rfl⟩ := (mem_mapCentral_iff_exists e).mp h₁'
  obtain ⟨H₂, h₂, rfl⟩ := (mem_mapCentral_iff_exists e).mp h₂'
  obtain ⟨H₃, h₃, hle⟩ := hF.2.2.2.2 i H₁ h₁ H₂ h₂
    (fun h ↦ hn₁' ((mem_mapCentral_iff_exists e).mpr ⟨H₁, h, rfl⟩))
    (fun h ↦ hn₂' ((mem_mapCentral_iff_exists e).mpr ⟨H₂, h, rfl⟩))
    (fun h ↦ hne' (congrArg (mapDual e) h))
  refine ⟨mapDual e H₃, (mem_mapCentral_iff_exists e).mpr ⟨H₃, h₃, rfl⟩, fun w ⟨hw₁, hw₂⟩ ↦ ?_⟩
  change w ∈ hyperplane (mapDual e H₁) at hw₁; change w ∈ hyperplane (mapDual e H₂) at hw₂
  rw [hyperplane_mapDual, Submodule.mem_map_equiv] at hw₁ hw₂ ⊢; exact hle ⟨hw₁, hw₂⟩
end
/-- Truncating a supersolvable filtration of length `k + 1` removes the top level and yields a
supersolvable filtration of `F (Fin.last k).castSucc` of length `k`. -/
theorem pred {k : ℕ} {A : Finset (ℙ K (Dual K V))}
    {F : Fin (k + 1 + 1) → Finset (ℙ K (Dual K V))} (hF : IsSupersolvableFiltration A F) :
    IsSupersolvableFiltration (F (Fin.last k).castSucc) (fun i : Fin (k + 1) ↦ F i.castSucc) :=
  ⟨hF.1, rfl, fun i ↦ hF.2.2.1 i.castSucc, fun i ↦ hF.2.2.2.1 i.castSucc,
    fun i H₁ h₁ H₂ h₂ hn₁ hn₂ hne ↦ hF.2.2.2.2 i.castSucc H₁ h₁ H₂ h₂ hn₁ hn₂ hne⟩
end IsSupersolvableFiltration

/-- The multiset of step-difference cardinalities `|F (i + 1) \ F i|` (the exponents of `F`). -/
noncomputable def filtrationExponents {r : ℕ}
    (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) : Multiset ℕ := by
  classical exact Finset.univ.val.map fun i : Fin r ↦ (F i.succ \ F i.castSucc).card

lemma filtrationExponents_def [DecidableEq (ℙ K (Dual K V))] {r : ℕ}
    (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) :
    filtrationExponents F =
      Finset.univ.val.map fun i : Fin r ↦ (F i.succ \ F i.castSucc).card := by
  classical simp only [filtrationExponents]; congr 1; funext i; congr 1; ext; simp

@[simp] theorem card_filtrationExponents {r : ℕ} (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) :
    (filtrationExponents F).card = r := by
  classical rw [filtrationExponents_def, Multiset.card_map]
  change (Finset.univ : Finset (Fin r)).card = r; simp

/-- The sum of the exponents of a supersolvable filtration of `A` equals `A.card`. -/
theorem sum_filtrationExponents {r : ℕ} {A : Finset (ℙ K (Dual K V))}
    {F : Fin (r + 1) → Finset (ℙ K (Dual K V))} (hF : IsSupersolvableFiltration A F) :
    (filtrationExponents F).sum = A.card := by
  classical rw [filtrationExponents_def]; exact hF.sum_card_sdiff

/-- Every central arrangement admitting a supersolvable filtration of any length is
supersolvable. -/
theorem isSupersolvable_of_isSupersolvableFiltration {r : ℕ} {A : Finset (ℙ K (Dual K V))}
    {F : Fin (r + 1) → Finset (ℙ K (Dual K V))} (hF : IsSupersolvableFiltration A F) :
    IsSupersolvable A := by
  induction r generalizing A with
  | zero => rw [hF.2.1.symm.trans hF.1]; exact isSupersolvable_empty
  | succ k ih =>
    have hrA : rank A = k + 1 := hF.rank_eq.symm
    let iPrev : Fin (k + 1 + 1) := (Fin.last k).castSucc; let B := F iPrev
    let X : Flat A :=
      ⟨OrderDual.toDual (center B), mem_flatFinset_iff.mpr ⟨B, hF.subset iPrev, rfl⟩⟩
    have hXrk : X.rank = k := by
      rw [Flat.rank_def]; change finrank K (V ⧸ center B) = k
      rw [← rank_def]; exact hF.2.2.2.1 iPrev
    have hco : X.rank + 1 = rank A := by omega
    have hlocX : localize A X.subspace = B := (hF.localize_center_eq iPrev).symm
    have hXmod : IsModularFlat A X := by
      rw [isModularFlat_iff_of_rank_eq_sub_one hco, hlocX]; intro H₁ h₁ H₂ h₂ hne hn₁ hn₂
      exact hF.2.2.2.2 (Fin.last k) H₁ (hF.2.1.symm ▸ h₁) H₂ (hF.2.1.symm ▸ h₂) hn₁ hn₂ hne
    exact (isSupersolvable_iff_exists_modular_coatom (by omega)).mpr
      ⟨X, hco, hXmod, by rw [hlocX]; exact ih hF.pred⟩

/-- Björner–Edelman–Ziegler filtration characterization: a central hyperplane arrangement `A`
is supersolvable iff it admits a supersolvable filtration of length `rank A`. -/
theorem isSupersolvable_iff_exists_isSupersolvableFiltration (A : Finset (ℙ K (Dual K V))) :
    IsSupersolvable A ↔
      ∃ F : Fin (rank A + 1) → Finset (ℙ K (Dual K V)), IsSupersolvableFiltration A F := by
  refine ⟨?_, fun ⟨_, hF⟩ ↦ isSupersolvable_of_isSupersolvableFiltration hF⟩
  rintro ⟨c, hc0, hcl, hsm, hrk, hmod⟩
  refine ⟨fun i ↦ localize A (c i).subspace,
    by dsimp only; rw [hc0, Flat.subspace_bot, localize_top],
    by dsimp only; rw [hcl, Flat.subspace_top, (localize_eq_self_iff A (center A)).mpr le_rfl],
    fun i ↦ localize_antitone A (Flat.le_iff.mp (hsm.monotone (Fin.castSucc_le_succ i))),
    fun i ↦ by dsimp only; rw [rank_localize_flat, hrk i], ?_⟩
  intro i H₁ h₁ H₂ h₂ hn₁ hn₂ hne
  let Z := c i.succ; have hle : c i.castSucc ≤ Z := hsm.monotone (Fin.castSucc_le_succ i)
  let X : Flat (localize A Z.subspace) := (c i.castSucc).toLocalize hle
  have hco : X.rank + 1 = rank (localize A Z.subspace) := by
    rw [Flat.rank_toLocalize, rank_localize_flat, hrk i.castSucc, hrk i.succ]; simp
  have hcrit := (isModularFlat_iff_of_rank_eq_sub_one hco).mp
    (isModularFlat_localize hle (hmod i.castSucc))
  rw [show localize (localize A Z.subspace) X.subspace = localize A (c i.castSucc).subspace from
    localize_localize_eq_of_le (Flat.le_iff.mp hle)] at hcrit
  exact hcrit H₁ h₁ H₂ h₂ hne hn₁ hn₂

private lemma isSupersolvable_prodCentral_empty {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {A₁ : Finset (ℙ K (Dual K V₁))} (h₁ : IsSupersolvable A₁) :
    IsSupersolvable (prodCentral A₁ (∅ : Finset (ℙ K (Dual K V₂)))) := by
  obtain ⟨F₁, hF₁⟩ := (isSupersolvable_iff_exists_isSupersolvableFiltration A₁).mp h₁
  refine isSupersolvable_of_isSupersolvableFiltration (F := fun i ↦ prodCentral (F₁ i) ∅)
    ⟨by dsimp only; rw [hF₁.1]; ext H; simp, by dsimp only; rw [hF₁.2.1], ?_,
      fun i ↦ by dsimp only; rw [rank_prodCentral, rank_empty, add_zero, hF₁.2.2.2.1 i], ?_⟩
  · intro i H hH; rcases mem_prodCentral_iff.mp hH with ⟨K₁, hK₁, rfl⟩ | ⟨_, hm, _⟩
    · exact mem_prodCentral_iff.mpr (Or.inl ⟨K₁, hF₁.2.2.1 i hK₁, rfl⟩)
    · exact absurd hm (Finset.notMem_empty _)
  · intro i H₁ h₁ H₂ h₂ hn₁ hn₂ hne
    rcases mem_prodCentral_iff.mp h₁ with ⟨K₁, hK₁, rfl⟩ | ⟨_, hm, _⟩
    · rcases mem_prodCentral_iff.mp h₂ with ⟨K₂, hK₂, rfl⟩ | ⟨_, hm, _⟩
      · obtain ⟨K₃, hK₃, hle⟩ := hF₁.2.2.2.2 i K₁ hK₁ K₂ hK₂
          (fun h ↦ hn₁ (mem_prodCentral_iff.mpr (Or.inl ⟨K₁, h, rfl⟩)))
          (fun h ↦ hn₂ (mem_prodCentral_iff.mpr (Or.inl ⟨K₂, h, rfl⟩)))
          (fun h ↦ hne (congrArg inlDual h))
        refine ⟨inlDual K₃, mem_prodCentral_iff.mpr (Or.inl ⟨K₃, hK₃, rfl⟩),
          fun ⟨v₁, v₂⟩ ⟨a, b⟩ ↦ ?_⟩
        change (v₁, v₂) ∈ hyperplane (inlDual K₁) at a
        change (v₁, v₂) ∈ hyperplane (inlDual K₂) at b
        rw [hyperplane_inlDual, Submodule.mem_prod] at a b ⊢; exact ⟨hle ⟨a.1, b.1⟩, trivial⟩
      · exact absurd hm (Finset.notMem_empty _)
    · exact absurd hm (Finset.notMem_empty _)

/-- Direct products of supersolvable central arrangements are supersolvable. -/
theorem isSupersolvable_prodCentral {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {A₁ : Finset (ℙ K (Dual K V₁))}
    {A₂ : Finset (ℙ K (Dual K V₂))} (h₁ : IsSupersolvable A₁) (h₂ : IsSupersolvable A₂) :
    IsSupersolvable (prodCentral A₁ A₂) := by
  obtain ⟨F₂, hF₂⟩ := (isSupersolvable_iff_exists_isSupersolvableFiltration A₂).mp h₂
  suffices ∀ (r : ℕ) (B₂ : Finset (ℙ K (Dual K V₂))) (G : Fin (r + 1) → Finset (ℙ K (Dual K V₂))),
      IsSupersolvableFiltration B₂ G → IsSupersolvable (prodCentral A₁ B₂) from
    this (rank A₂) A₂ F₂ hF₂
  intro r; induction r with
  | zero =>
    intro B₂ G hG; rw [hG.2.1.symm.trans hG.1]; exact isSupersolvable_prodCentral_empty h₁
  | succ k ih =>
    intro B₂ G hG
    let BPrev := G (Fin.last k).castSucc
    have hBsub : BPrev ⊆ B₂ := hG.subset (Fin.last k).castSucc
    have hBclosed : BPrev = localize B₂ (center BPrev) :=
      hG.localize_center_eq (Fin.last k).castSucc
    have hpsub : prodCentral A₁ BPrev ⊆ prodCentral A₁ B₂ := fun H hH ↦ by
      rcases mem_prodCentral_iff.mp hH with ⟨K₁, hK₁, rfl⟩ | ⟨K₂, hK₂, rfl⟩
      · exact mem_prodCentral_iff.mpr (Or.inl ⟨K₁, hK₁, rfl⟩)
      · exact mem_prodCentral_iff.mpr (Or.inr ⟨K₂, hBsub hK₂, rfl⟩)
    let X : Flat (prodCentral A₁ B₂) := ⟨OrderDual.toDual (center (prodCentral A₁ BPrev)),
      mem_flatFinset_iff.mpr ⟨prodCentral A₁ BPrev, hpsub, rfl⟩⟩
    have hloc : localize (prodCentral A₁ B₂) X.subspace = prodCentral A₁ BPrev := by
      ext H; rw [mem_localize_iff]
      refine ⟨fun ⟨hH, hle⟩ ↦ ?_, fun hH ↦ ⟨hpsub hH, center_le_hyperplane hH⟩⟩
      rcases mem_prodCentral_iff.mp hH with ⟨K₁, hK₁, rfl⟩ | ⟨K₂, hK₂, rfl⟩
      · exact mem_prodCentral_iff.mpr (Or.inl ⟨K₁, hK₁, rfl⟩)
      · refine mem_prodCentral_iff.mpr (Or.inr ⟨K₂, ?_, rfl⟩)
        rw [hBclosed, mem_localize_iff]; refine ⟨hK₂, fun v₂ hv₂ ↦ ?_⟩
        have hmem := hle (show ((0 : V₁), v₂) ∈ X.subspace by
          change ((0 : V₁), v₂) ∈ center (prodCentral A₁ BPrev)
          rw [center_prodCentral, Submodule.mem_prod]; exact ⟨Submodule.zero_mem _, hv₂⟩)
        rw [hyperplane_inrDual, Submodule.mem_prod] at hmem; exact hmem.2
    have hco : X.rank + 1 = rank (prodCentral A₁ B₂) := by
      have : X.rank = rank A₁ + k := by
        rw [← rank_localize_flat X, hloc, rank_prodCentral, hG.2.2.2.1 (Fin.last k).castSucc]; rfl
      rw [rank_prodCentral, ← hG.rank_eq]; omega
    have hXmod : IsModularFlat (prodCentral A₁ B₂) X := by
      rw [isModularFlat_iff_of_rank_eq_sub_one hco, hloc]; intro H₁ h₁' H₂ h₂' hne hn₁ hn₂
      rcases mem_prodCentral_iff.mp h₁' with ⟨K₁, hK₁, rfl⟩ | ⟨K₁, hK₁, rfl⟩
      · exact absurd (mem_prodCentral_iff.mpr (Or.inl ⟨K₁, hK₁, rfl⟩)) hn₁
      · rcases mem_prodCentral_iff.mp h₂' with ⟨K₂, hK₂, rfl⟩ | ⟨K₂, hK₂, rfl⟩
        · exact absurd (mem_prodCentral_iff.mpr (Or.inl ⟨K₂, hK₂, rfl⟩)) hn₂
        · obtain ⟨K₃, hK₃, hle⟩ := hG.2.2.2.2 (Fin.last k) K₁ (hG.2.1.symm ▸ hK₁) K₂
            (hG.2.1.symm ▸ hK₂) (fun h ↦ hn₁ (mem_prodCentral_iff.mpr (Or.inr ⟨K₁, h, rfl⟩)))
            (fun h ↦ hn₂ (mem_prodCentral_iff.mpr (Or.inr ⟨K₂, h, rfl⟩)))
            (fun h ↦ hne (congrArg inrDual h))
          refine ⟨inrDual K₃, mem_prodCentral_iff.mpr (Or.inr ⟨K₃, hK₃, rfl⟩),
            fun ⟨v₁, v₂⟩ ⟨a, b⟩ ↦ ?_⟩
          change (v₁, v₂) ∈ hyperplane (inrDual K₁) at a
          change (v₁, v₂) ∈ hyperplane (inrDual K₂) at b
          rw [hyperplane_inrDual, Submodule.mem_prod] at a b ⊢; exact ⟨trivial, hle ⟨a.2, b.2⟩⟩
    exact (isSupersolvable_iff_exists_modular_coatom (by omega)).mpr
      ⟨X, hco, hXmod, by rw [hloc]; exact ih BPrev _ hG.pred⟩
end Filtration

/-! ### 5. Standard examples and witnesses -/

section Examples
variable (K : Type*) [Field K]

/-- The central braid arrangement `braidCentral K ℓ` in `Fin ℓ → K` has rank `ℓ - 1`. -/
@[simp] theorem rank_braidCentral (ℓ : ℕ) : rank (braidCentral K ℓ) = ℓ - 1 := by
  cases ℓ with
  | zero =>
    have hem : braidCentral K 0 = ∅ := by ext H; rw [mem_braidCentral_iff]; simp
    rw [hem, rank_empty]
  | succ n =>
    let e : K ≃ₗ[K] ↥(center (braidCentral K (n + 1))) :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, (mem_center_braidCentral_iff K).mpr fun _ _ ↦ rfl⟩
        invFun := fun x ↦ x.val 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subtype.ext (funext fun i ↦
          (mem_center_braidCentral_iff K).mp x.property 0 i) }
    have hadd := rank_add_finrank_center (braidCentral K (n + 1))
    rw [← e.finrank_eq, Module.finrank_self, Module.finrank_fin_fun] at hadd; omega

private lemma braidPoint_inj {ℓ : ℕ} {i j i' j' : Fin ℓ} (hij : i < j) (hij' : i' < j')
    (heq : Projectivization.mk K (braidForm K i j) (braidForm_ne_zero K hij.ne) =
      Projectivization.mk K (braidForm K i' j') (braidForm_ne_zero K hij'.ne)) :
    i = i' ∧ j = j' := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
  have hmem : ∀ m : Fin ℓ, braidForm K i j (Pi.single m 1) ≠ 0 → m = i' ∨ m = j' := by
    intro m hm; by_contra h; push Not at h
    have hv := LinearMap.congr_fun hc (Pi.single m 1)
    rw [LinearMap.smul_apply, braidForm_apply, Pi.single_eq_of_ne h.1.symm,
      Pi.single_eq_of_ne h.2.symm, sub_self, smul_zero] at hv; exact hm hv.symm
  have hi := hmem i (by simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'])
  have hj := hmem j (by simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne])
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd rfl hij.ne | exact absurd hij' (lt_asymm hij)

/-- The canonical supersolvable filtration of `braidCentral K (n + 1)`: at level `k`,
the subarrangement `{H_{i, j} | i < j ≤ k}`. -/
noncomputable def braidFiltration (n : ℕ) (k : Fin (n + 1)) :
    Finset (ℙ K (Dual K (Fin (n + 1) → K))) := by
  classical
  exact (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2 ∧ p.2 ≤ k).attach.image
    fun x ↦ Projectivization.mk K (braidForm K x.val.1 x.val.2)
      (braidForm_ne_zero K (Finset.mem_filter.mp x.property).2.1.ne)

@[simp, grind =] theorem mem_braidFiltration_iff {n : ℕ} {k : Fin (n + 1)}
    {H : ℙ K (Dual K (Fin (n + 1) → K))} :
    H ∈ braidFiltration K n k ↔
      ∃ i j : Fin (n + 1), ∃ (hij : i < j), j ≤ k ∧
        Projectivization.mk K (braidForm K i j) (braidForm_ne_zero K hij.ne) = H := by
  classical
  simp only [braidFiltration, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hij, hjk⟩, h⟩ ↦ ⟨i, j, hij, hjk, h⟩,
    fun ⟨i, j, hij, hjk, h⟩ ↦ ⟨i, j, ⟨hij, hjk⟩, h⟩⟩

private lemma rank_braidFiltration (n : ℕ) (k : Fin (n + 1)) :
    rank (braidFiltration K n k) = k.val := by
  let φ : (Fin (n + 1) → K) →ₗ[K] (Fin k.val → K) :=
    { toFun := fun x i ↦ x ⟨i.val + 1, by omega⟩ - x 0
      map_add' := fun x y ↦ funext fun i ↦ by simp; ring
      map_smul' := fun c x ↦ funext fun i ↦ by simp [mul_sub] }
  have hker : LinearMap.ker φ = center (braidFiltration K n k) := by
    ext x; rw [LinearMap.mem_ker, mem_center_iff]
    refine ⟨fun hx H hH ↦ ?_, fun hx ↦ funext fun i ↦ ?_⟩
    · obtain ⟨i, j, hij, hjk, rfl⟩ := (mem_braidFiltration_iff K).mp hH
      have hval : ∀ m : Fin (n + 1), m ≤ k → x m = x 0 := fun m hm ↦ by
        by_cases h0 : m.val = 0
        · rw [show m = 0 from Fin.ext h0]
        · have hv := congrFun hx ⟨m.val - 1, by have : m.val ≤ k.val := hm; omega⟩
          have heq : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m := Fin.ext (by simp; omega)
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, heq, Pi.zero_apply, sub_eq_zero] at hv
          exact hv
      rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, sub_eq_zero,
        hval i (hij.le.trans hjk), hval j hjk]
    · have hm := hx _ ((mem_braidFiltration_iff K).mpr ⟨0, ⟨i.val + 1, by omega⟩,
        Fin.lt_def.mpr (Nat.zero_lt_succ i.val), Fin.mk_le_mk.mpr (by omega), rfl⟩)
      rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, sub_eq_zero] at hm; simp [φ, hm]
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨fun j ↦ if hj : 0 < j.val ∧
        j.val ≤ k.val then y ⟨j.val - 1, by omega⟩ else 0, funext fun i ↦ by
      have h1 : 0 < i.val + 1 ∧ i.val + 1 ≤ k.val := ⟨by omega, by omega⟩
      have h0 : ¬ (0 < (0 : Fin (n + 1)).val ∧ (0 : Fin (n + 1)).val ≤ k.val) := by simp
      change (if h : 0 < i.val + 1 ∧ i.val + 1 ≤ k.val then y ⟨i.val + 1 - 1, by omega⟩ else 0) -
        (if h : 0 < (0 : Fin (n + 1)).val ∧ (0 : Fin (n + 1)).val ≤ k.val then y _ else 0) = y i
      simp only [h1, h0, ↓reduceDIte, sub_zero, Nat.add_sub_cancel]; rfl⟩
  rw [rank_def, ← hker, (φ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_fin_fun]

private lemma braid_inf_le {n : ℕ} {a b c : Fin (n + 1)} (hac : a < c) (hbc : b < c) (hab : a < b) :
    hyperplane (Projectivization.mk K (braidForm K a c) (braidForm_ne_zero K hac.ne)) ⊓
      hyperplane (Projectivization.mk K (braidForm K b c) (braidForm_ne_zero K hbc.ne)) ≤
      hyperplane (Projectivization.mk K (braidForm K a b) (braidForm_ne_zero K hab.ne)) :=
  fun x ⟨hx₁, hx₂⟩ ↦ by
    change x ∈ hyperplane (Projectivization.mk K (braidForm K a c) _) at hx₁
    change x ∈ hyperplane (Projectivization.mk K (braidForm K b c) _) at hx₂
    rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, sub_eq_zero] at hx₁ hx₂ ⊢
    exact hx₁.trans hx₂.symm

/-- `braidFiltration K n` is a supersolvable filtration of `braidCentral K (n + 1)`. -/
theorem isSupersolvableFiltration_braidFiltration (n : ℕ) :
    IsSupersolvableFiltration (braidCentral K (n + 1)) (braidFiltration K n) := by
  refine ⟨?_, ?_, ?_, rank_braidFiltration K n, ?_⟩
  · ext H; rw [mem_braidFiltration_iff]; simp only [Finset.notMem_empty, iff_false, not_exists]
    intro i j hij ⟨hjk, _⟩; exact absurd (lt_of_lt_of_le hij hjk) (not_lt_of_ge (Fin.zero_le i))
  · ext H; rw [mem_braidFiltration_iff, mem_braidCentral_iff]
    exact ⟨fun ⟨i, j, hij, _, h⟩ ↦ ⟨i, j, hij, h⟩,
      fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, Fin.le_last j, h⟩⟩
  · intro k H hH; obtain ⟨i, j, hij, hjk, rfl⟩ := (mem_braidFiltration_iff K).mp hH
    exact (mem_braidFiltration_iff K).mpr ⟨i, j, hij, hjk.trans (Fin.castSucc_le_succ k), rfl⟩
  · intro k H₁ h₁ H₂ h₂ hn₁ hn₂ hne
    obtain ⟨i₁, j₁, hij₁, hjk₁, rfl⟩ := (mem_braidFiltration_iff K).mp h₁
    obtain ⟨i₂, j₂, hij₂, hjk₂, rfl⟩ := (mem_braidFiltration_iff K).mp h₂
    have hstep : ∀ {i j : Fin (n + 1)} (hij : i < j), j ≤ k.succ →
        Projectivization.mk K (braidForm K i j) (braidForm_ne_zero K hij.ne) ∉
          braidFiltration K n k.castSucc → j = k.succ := fun {i j} hij hjk hnot ↦
      le_antisymm hjk (le_of_not_gt fun hlt ↦
        hnot ((mem_braidFiltration_iff K).mpr ⟨i, j, hij, Fin.le_castSucc_iff.mpr hlt, rfl⟩))
    obtain rfl := hstep hij₁ hjk₁ hn₁; obtain rfl := hstep hij₂ hjk₂ hn₂
    rcases lt_or_gt_of_ne (show i₁ ≠ i₂ from fun h ↦ hne (by subst h; rfl)) with hlt | hlt
    · exact ⟨_, (mem_braidFiltration_iff K).mpr ⟨i₁, i₂, hlt, Fin.le_castSucc_iff.mpr hij₂, rfl⟩,
        braid_inf_le K hij₁ hij₂ hlt⟩
    · refine ⟨_, (mem_braidFiltration_iff K).mpr ⟨i₂, i₁, hlt, Fin.le_castSucc_iff.mpr hij₁, rfl⟩,
        ?_⟩
      rw [inf_comm]; exact braid_inf_le K hij₂ hij₁ hlt

/-- Step `k` of `braidFiltration K n` adds `k + 1` hyperplanes (exponents `1, 2, ..., n`). -/
theorem card_sdiff_braidFiltration (n : ℕ) [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))]
    (k : Fin n) : (braidFiltration K n k.succ \ braidFiltration K n k.castSucc).card =
        k.val + 1 := by
  let f : Fin (k.val + 1) → ℙ K (Dual K (Fin (n + 1) → K)) := fun i ↦
    Projectivization.mk K (braidForm K ⟨i.val, by omega⟩ k.succ)
      (braidForm_ne_zero K (Fin.ne_of_lt (show (⟨i.val, by omega⟩ : Fin (n +
          1)) < k.succ from i.isLt)))
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ Fin.ext <|
    congrArg (Fin.val : Fin (n + 1) → ℕ) (braidPoint_inj K (i := ⟨i₁.val, by omega⟩) (j := k.succ)
      (i' := ⟨i₂.val, by omega⟩) (j' := k.succ) i₁.isLt i₂.isLt heq).1
  have himg : braidFiltration K n k.succ \ braidFiltration K n k.castSucc =
      Finset.univ.image f := by
    ext H; rw [Finset.mem_sdiff, mem_braidFiltration_iff, mem_braidFiltration_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, j, hij, hjk, rfl⟩, hnot⟩
      have hj : j = k.succ := le_antisymm hjk (le_of_not_gt fun hlt ↦
        hnot ⟨i, j, hij, Fin.le_castSucc_iff.mpr hlt, rfl⟩)
      subst hj; exact ⟨⟨i.val, hij⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, -, rfl⟩
      refine ⟨⟨⟨i.val, by omega⟩, k.succ, i.isLt, le_rfl, rfl⟩, ?_⟩
      rintro ⟨i', j', hij', hjk', heq⟩
      rw [(braidPoint_inj K hij' (show (⟨i.val, by omega⟩ : Fin (n +
          1)) < k.succ from i.isLt) heq).2]
        at hjk'
      exact absurd hjk' (not_le_of_gt (Fin.castSucc_lt_succ (i := k)))
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The central braid arrangement `braidCentral K ℓ` is supersolvable for every `ℓ` and `K`. -/
theorem isSupersolvable_braidCentral (ℓ : ℕ) : IsSupersolvable (braidCentral K ℓ) := by
  cases ℓ with
  | zero =>
    have hem : braidCentral K 0 = ∅ := by ext H; rw [mem_braidCentral_iff]; simp
    rw [hem]; exact isSupersolvable_empty
  | succ n =>
    exact isSupersolvable_of_isSupersolvableFiltration
      (isSupersolvableFiltration_braidFiltration K n)

/-! #### Negative non-supersolvable witness in `Fin 3 → K` -/

private def gpForm (i : Fin 4) : Dual K (Fin 3 → K) := match i with
  | ⟨0, _⟩ => LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 0
  | ⟨1, _⟩ => LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 1
  | ⟨2, _⟩ => LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 2
  | ⟨3, _⟩ => LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 0 +
      LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 1 +
      LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 2

private lemma gpForm_single (i : Fin 4) (k : Fin 3) :
    gpForm K i (Pi.single k 1) = if i.val = 3 ∨ i.val = k.val then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [gpForm, Pi.single_eq_same, Pi.single_eq_of_ne]

private lemma gpForm_ne_zero (i : Fin 4) : gpForm K i ≠ 0 := fun h ↦ by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, i.val = 3 ∨ i.val = k.val := by fin_cases i <;> decide
  have := LinearMap.congr_fun h (Pi.single k 1)
  simp only [gpForm_single, hk, ↓reduceIte, LinearMap.zero_apply] at this; exact one_ne_zero this

private def gpPoint (i : Fin 4) : ℙ K (Dual K (Fin 3 → K)) :=
  Projectivization.mk K (gpForm K i) (gpForm_ne_zero K i)

private lemma gpPoint_injective : Function.Injective (gpPoint K) := by
  intro i j heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
  have hc0 : c ≠ 0 := fun h0 ↦ gpForm_ne_zero K i (by rw [← hc, h0, zero_smul])
  have hiff : ∀ k : Fin 3, (j.val = 3 ∨ j.val = k.val) ↔ (i.val = 3 ∨ i.val = k.val) := fun k ↦ by
    have h := LinearMap.congr_fun hc (Pi.single k 1)
    rw [LinearMap.smul_apply, smul_eq_mul, gpForm_single, gpForm_single] at h
    by_cases hj : j.val = 3 ∨ j.val = k.val <;> by_cases hi : i.val = 3 ∨ i.val = k.val <;>
      simp only [hj, hi, ↓reduceIte, mul_one, mul_zero] at h ⊢
    · exact absurd h hc0
    · exact absurd h zero_ne_one
  fin_cases i <;> fin_cases j <;>
    (first | rfl | exact absurd (hiff 0) (by decide) | exact absurd (hiff 1) (by decide))

/-- The four hyperplanes `{x₀ = 0, x₁ = 0, x₂ = 0, x₀ + x₁ + x₂ = 0}` in general position
in `Fin 3 → K`, a characteristic-free non-supersolvable rank-`3` arrangement. -/
noncomputable def generalPositionFourCentral : Finset (ℙ K (Dual K (Fin 3 → K))) :=
  Finset.univ.map ⟨gpPoint K, gpPoint_injective K⟩

/-- `generalPositionFourCentral K` consists of `4` distinct hyperplanes over every field `K`. -/
@[simp] theorem card_generalPositionFourCentral : (generalPositionFourCentral K).card = 4 := by
  rw [generalPositionFourCentral, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma center_erase_gpPoint (m : Fin 4) [DecidableEq (ℙ K (Dual K (Fin 3 → K)))] :
    center ((generalPositionFourCentral K).erase (gpPoint K m)) = ⊥ := by
  ext x; rw [mem_center_iff, Submodule.mem_bot]
  refine ⟨fun h ↦ ?_, fun hx _ _ ↦ hx ▸ Submodule.zero_mem _⟩
  have hm : ∀ i : Fin 4, i ≠ m → gpForm K i x = 0 := fun i him ↦ by
    have := h _ (Finset.mem_erase.mpr ⟨(gpPoint_injective K).ne him,
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    rwa [gpPoint, hyperplane_mk, LinearMap.mem_ker] at this
  have h012 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    fin_cases m
    · have h1 := hm 1 (by decide); have h2 := hm 2 (by decide); have h3 := hm 3 (by decide)
      simp only [gpForm, LinearMap.add_apply, LinearMap.proj_apply] at h1 h2 h3
      exact ⟨by rw [h1, h2, add_zero, add_zero] at h3; exact h3, h1, h2⟩
    · have h0 := hm 0 (by decide); have h2 := hm 2 (by decide); have h3 := hm 3 (by decide)
      simp only [gpForm, LinearMap.add_apply, LinearMap.proj_apply] at h0 h2 h3
      exact ⟨h0, by rw [h0, h2, zero_add, add_zero] at h3; exact h3, h2⟩
    · have h0 := hm 0 (by decide); have h1 := hm 1 (by decide); have h3 := hm 3 (by decide)
      simp only [gpForm, LinearMap.add_apply, LinearMap.proj_apply] at h0 h1 h3
      exact ⟨h0, h1, by rw [h0, h1, zero_add, zero_add] at h3; exact h3⟩
    · exact ⟨hm 0 (by decide), hm 1 (by decide), hm 2 (by decide)⟩
  ext j; fin_cases j <;> (first | exact h012.1 | exact h012.2.1 | exact h012.2.2)

private lemma center_eq_bot_of_subset_three {S : Finset (ℙ K (Dual K (Fin 3 → K)))}
    (hS : S ⊆ generalPositionFourCentral K) (hcard : 3 ≤ S.card) : center S = ⊥ := by
  classical
  have hsdiff : (generalPositionFourCentral K \ S).card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hS
    rw [card_generalPositionFourCentral] at h; omega
  by_cases h0 : (generalPositionFourCentral K \ S).Nonempty
  · obtain ⟨H, hH⟩ := h0; obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hH).1
    have hsub : (generalPositionFourCentral K).erase (gpPoint K m) ⊆ S := fun H' hH' ↦ by
      rw [Finset.mem_erase] at hH'; by_contra hn
      have hpair : ({H', gpPoint K m} : Finset _).card ≤ (generalPositionFourCentral K \ S).card :=
        Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hH'.2, hn⟩, Finset.singleton_subset_iff.mpr hH⟩)
      rw [Finset.card_pair hH'.1] at hpair; omega
    exact le_bot_iff.mp ((center_mono hsub).trans_eq (center_erase_gpPoint K m))
  · have hEq := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h0)
    exact le_bot_iff.mp
      ((center_mono ((Finset.erase_subset _ _).trans hEq)).trans_eq (center_erase_gpPoint K 0))

/-- `generalPositionFourCentral K` is an essential central arrangement in `Fin 3 → K`. -/
theorem isEssentialCentral_generalPositionFourCentral :
    IsEssentialCentral (generalPositionFourCentral K) :=
  (isEssentialCentral_def _).mpr <| center_eq_bot_of_subset_three K Finset.Subset.rfl
    (by rw [card_generalPositionFourCentral]; omega)

/-- `generalPositionFourCentral K` has rank `3` over every field `K`. -/
@[simp] theorem rank_generalPositionFourCentral : rank (generalPositionFourCentral K) = 3 := by
  simpa [Module.finrank_fin_fun] using (isEssentialCentral_iff_rank_eq _).mp
    (isEssentialCentral_generalPositionFourCentral K)

/-- Negative witness: `generalPositionFourCentral K` is not supersolvable over any field `K`. -/
theorem not_isSupersolvable_generalPositionFourCentral :
    ¬ IsSupersolvable (generalPositionFourCentral K) := by
  classical
  intro hss
  have hr : rank (generalPositionFourCentral K) = 3 := rank_generalPositionFourCentral K
  obtain ⟨X, hco, hXmod, -⟩ := (isSupersolvable_iff_exists_modular_coatom (by omega)).mp hss
  let B := localize (generalPositionFourCentral K) X.subspace
  have hBsub : B ⊆ generalPositionFourCentral K := localize_subset _ _
  have hBrk : rank B = 2 := by rw [rank_localize_flat]; omega
  have hBcard : B.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hr3 : rank B = 3 := by
      simpa [Module.finrank_fin_fun] using (isEssentialCentral_iff_rank_eq B).mp
        ((isEssentialCentral_def _).mpr (center_eq_bot_of_subset_three K hBsub hgt))
    omega
  have hsdiff : 1 < (generalPositionFourCentral K \ B).card := by
    have h := Finset.card_sdiff_add_card_eq_card hBsub
    rw [card_generalPositionFourCentral] at h; omega
  obtain ⟨H₁, h₁s, H₂, h₂s, hne⟩ := Finset.one_lt_card.mp hsdiff
  rw [Finset.mem_sdiff] at h₁s h₂s
  obtain ⟨H₃, h₃B, hle₃⟩ := (isModularFlat_iff_of_rank_eq_sub_one hco).mp hXmod H₁ h₁s.1 H₂ h₂s.1
    hne h₁s.2 h₂s.2
  have h13 : H₁ ≠ H₃ := fun h ↦ h₁s.2 (h ▸ h₃B)
  have h23 : H₂ ≠ H₃ := fun h ↦ h₂s.2 (h ▸ h₃B)
  let T : Finset (ℙ K (Dual K (Fin 3 → K))) := {H₁, H₂, H₃}
  have hTsub : T ⊆ generalPositionFourCentral K := fun H hH ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl
    · exact h₁s.1
    · exact h₂s.1
    · exact hBsub h₃B
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, h13]), Finset.card_pair h23]
  have hTpair : center T = hyperplane H₁ ⊓ hyperplane H₂ := by
    simp only [T, center_insert, center_singleton]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right hle₃))
  have h3 : rank T = 3 := by
    simpa [Module.finrank_fin_fun] using (isEssentialCentral_iff_rank_eq T).mp
      ((isEssentialCentral_def _).mpr (center_eq_bot_of_subset_three K hTsub (by omega)))
  have h2 := finrank_quotient_inf_hyperplane hne; rw [rank_def, hTpair] at h3; omega
end Examples

end HyperplaneArrangement
