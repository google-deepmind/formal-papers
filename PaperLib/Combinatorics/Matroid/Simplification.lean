module

public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Basic.Real.Basic

/-!
# Matroid Simplification and the de Bruijn–Erdős Theorem

This module develops matroid simplification (`Matroid.simplification`) via rank-`1` flat
representatives, proves that simplification preserves the geometric flat lattice (with ranks,
restrictions to flats, and Whitney numbers of the second kind `Matroid.whitneySecond`), builds
simple-matroid counting and incidence APIs, and establishes the matroid formulation of the
de Bruijn–Erdős theorem: for every finite matroid `M` of rank at least `3`,
`M.whitneySecond 1 ≤ M.whitneySecond 2`.

## Main declarations

- `Matroid.simplificationGround`, `Matroid.simplification`: canonical transversal of rank-`1`
  flats of `M` and the resulting simple restriction `M ↾ M.simplificationGround`, with
  `Matroid.simplification_finite` and `Matroid.simplification_simple`.
- `Matroid.closure_inter_simplificationGround`, `Matroid.simplificationFlatOrderIso`:
  flat-lattice order isomorphism `M.Flat ≃o M.simplification.Flat`, preserving `eRk`, `rk`,
  `eRank`, `rank`, `whitneySecond`, and flat restrictions
  (`Matroid.simplification_whitneySecond_eq`, `Matroid.simplification_restrict_whitneySecond_eq`).
- `Matroid.Simple.restrict_of_subset`, `Matroid.restrictFlat_simple`,
  `Matroid.Simple.whitneySecond_one_eq_ncard`,
  `Matroid.Simple.ncard_flat_eq_whitneySecond_one_restrict`,
  `Matroid.Simple.rank_le_whitneySecond_one`, `Matroid.two_le_ncard_of_rk_eq_two`,
  `Matroid.Simple.unique_line_of_ne`: simple-matroid restriction, cardinality, and line-incidence
  properties.
- `Matroid.whitneySecond_one_le_whitneySecond_two`: the de Bruijn–Erdős theorem
  `M.whitneySecond 1 ≤ M.whitneySecond 2` for every finite matroid `M` with `3 ≤ M.rank`.
- `Matroid.exists_not_simple_simplification_witness`,
  `Matroid.deBruijnErdos_rank_sharpness_witness`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Matroid Simplification -/

section Simplification

variable {α : Type*}

/-- Every rank-`1` flat of `M` contains at least one nonloop of `M`. -/
lemma exists_isNonloop_of_flat_eRk_eq_one {M : Matroid α} {P : M.Flat}
    (hP : M.eRk (P : Set α) = 1) : ∃ e ∈ (P : Set α), M.IsNonloop e := by
  by_contra! h
  have hsub : (P : Set α) ⊆ M.loops := fun e heP ↦ by
    have hnl : ¬ M.IsNonloop e := h e heP
    rw [isNonloop_iff_mem_compl_loops] at hnl
    exact by_contra fun hnot ↦ hnl ⟨P.subset_ground heP, hnot⟩
  have h0 : M.eRk (P : Set α) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      M.eRk (P : Set α) ≤ M.eRk M.loops := M.eRk_mono hsub
      _ = 0 := by rw [loops, eRk_closure_eq, eRk_empty]
  rw [h0] at hP
  exact zero_ne_one hP

private lemma rankOneFlatRep_mem (M : Matroid α)
    (P : {P : M.Flat // M.eRk (P : Set α) = 1}) :
    Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property) ∈ (P.val : Set α) :=
  (Classical.choose_spec (exists_isNonloop_of_flat_eRk_eq_one P.property)).1

private lemma rankOneFlatRep_isNonloop (M : Matroid α)
    (P : {P : M.Flat // M.eRk (P : Set α) = 1}) :
    M.IsNonloop (Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property)) :=
  (Classical.choose_spec (exists_isNonloop_of_flat_eRk_eq_one P.property)).2

private lemma closure_singleton_rankOneFlatRep (M : Matroid α)
    (P : {P : M.Flat // M.eRk (P : Set α) = 1}) :
    M.closure {Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property)} =
        (P.val : Set α) := by
  set r := Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property)
  have hnl : M.IsNonloop r := rankOneFlatRep_isNonloop M P
  have hmem : r ∈ (P.val : Set α) := rankOneFlatRep_mem M P
  have hsub : M.closure {r} ⊆ (P.val : Set α) := by
    rw [← P.val.closure_coe]
    exact M.closure_subset_closure (singleton_subset_iff.mpr hmem)
  refine Subset.antisymm hsub fun x hxP ↦ ?_
  by_contra hxcl
  have hlt := M.eRk_insert_eq_add_one (X := {r}) ⟨P.val.subset_ground hxP, hxcl⟩
  have hle : M.eRk (insert x {r}) ≤ M.eRk (P.val : Set α) :=
    M.eRk_mono (insert_subset hxP (singleton_subset_iff.mpr hmem))
  rw [hlt, hnl.eRk_eq, P.property] at hle
  exact (by decide : ¬ ((1 : ℕ∞) + 1 ≤ 1)) hle

/-- Canonical transversal of rank-`1` flats of `M`, choosing one nonloop representative from each
flat `P : M.Flat` with `M.eRk P = 1`. -/
noncomputable def simplificationGround (M : Matroid α) : Set α :=
  {x | ∃ P : {P : M.Flat // M.eRk (P : Set α) = 1},
    Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property) = x}

/-- Definitional unfolding of `Matroid.simplificationGround`. -/
theorem simplificationGround_def (M : Matroid α) :
    M.simplificationGround =
      {x | ∃ P : {P : M.Flat // M.eRk (P : Set α) = 1},
        Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property) = x} := rfl

/-- The simplification ground set is contained in `M.E`. -/
lemma simplificationGround_subset (M : Matroid α) : M.simplificationGround ⊆ M.E := by
  rintro _ ⟨P, rfl⟩
  exact (rankOneFlatRep_isNonloop M P).mem_ground

/-- Every element of `M.simplificationGround` is a nonloop of `M`. -/
lemma isNonloop_of_mem_simplificationGround {M : Matroid α} {e : α}
    (he : e ∈ M.simplificationGround) : M.IsNonloop e := by
  rcases he with ⟨P, rfl⟩
  exact rankOneFlatRep_isNonloop M P

/-- The simplification of a matroid `M`, obtained by restricting `M` to `M.simplificationGround`. -/
noncomputable def simplification (M : Matroid α) : Matroid α :=
  M ↾ M.simplificationGround

/-- Definitional unfolding of `Matroid.simplification`. -/
theorem simplification_def (M : Matroid α) :
    M.simplification = M ↾ M.simplificationGround := rfl

/-- The ground set of `M.simplification` is `M.simplificationGround`. -/
@[simp] lemma simplification_ground_eq (M : Matroid α) :
    M.simplification.E = M.simplificationGround := rfl

/-- Simplification preserves finiteness of a matroid. -/
instance simplification_finite (M : Matroid α) [M.Finite] : M.simplification.Finite :=
  restrict_finite (M.set_finite _ M.simplificationGround_subset)

/-- Simplification preserves finite rank of a matroid. -/
instance simplification_rankFinite (M : Matroid α) [RankFinite M] : RankFinite M.simplification :=
  (restrict_isRestriction M M.simplificationGround M.simplificationGround_subset).rankFinite

/-- The simplification of any matroid `M` is simple. -/
instance simplification_simple (M : Matroid α) : M.simplification.Simple := by
  rw [simple_iff_loopless_and_forall_pair_indep]
  refine ⟨loopless_iff_forall_isNonloop.mpr fun e he ↦
    restrict_isNonloop_iff.mpr ⟨isNonloop_of_mem_simplificationGround he, he⟩, ?_⟩
  intro e f he hf
  rcases eq_or_ne e f with rfl | hne
  · rw [pair_eq_singleton]
    exact (restrict_isNonloop_iff.mpr ⟨isNonloop_of_mem_simplificationGround he, he⟩).indep
  · rcases he with ⟨P, rfl⟩
    rcases hf with ⟨Q, rfl⟩
    set rP := Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property)
    set rQ := Classical.choose (exists_isNonloop_of_flat_eRk_eq_one Q.property)
    have hPQ : P ≠ Q := fun h ↦ hne (by subst h; rfl)
    have hne_cl : M.closure {rP} ≠ M.closure {rQ} := by
      rw [closure_singleton_rankOneFlatRep M P, closure_singleton_rankOneFlatRep M Q]
      exact fun h ↦ hPQ (Subtype.ext (SetLike.coe_injective h))
    have hnotmem : rP ∉ M.closure {rQ} := fun hmem ↦
      hne_cl ((rankOneFlatRep_isNonloop M P).closure_eq_of_mem_closure hmem)
    rw [simplification_def, restrict_indep_iff]
    refine ⟨?_, pair_subset ⟨P, rfl⟩ ⟨Q, rfl⟩⟩
    exact (rankOneFlatRep_isNonloop M Q).indep.insert_indep_iff_of_notMem
      (mem_singleton_iff.not.mpr hne) |>.mpr
        ⟨(rankOneFlatRep_isNonloop M P).mem_ground, hnotmem⟩

/-- For every flat `F` of `M`, its intersection with `M.simplificationGround` spans `F` in `M`. -/
theorem closure_inter_simplificationGround (M : Matroid α) (F : M.Flat) :
    M.closure ((F : Set α) ∩ M.simplificationGround) = (F : Set α) := by
  refine Subset.antisymm
    ((M.closure_subset_closure inter_subset_left).trans_eq F.closure_coe) fun e heF ↦ ?_
  by_cases hloop : M.IsLoop e
  · exact hloop.mem_closure _
  · have hnl : M.IsNonloop e := M.isNonloop_of_not_isLoop (F.subset_ground heF) hloop
    let P : {P : M.Flat // M.eRk (P : Set α) = 1} :=
      ⟨Flat.ofClosure M {e}, by rw [Flat.coe_ofClosure, eRk_closure_eq, hnl.eRk_eq]⟩
    have hPsub : (P.val : Set α) ⊆ (F : Set α) := by
      rw [Flat.coe_ofClosure, ← F.closure_coe]
      exact M.closure_subset_closure (singleton_subset_iff.mpr heF)
    set r := Classical.choose (exists_isNonloop_of_flat_eRk_eq_one P.property)
    have hr_mem : r ∈ (F : Set α) ∩ M.simplificationGround :=
      ⟨hPsub (rankOneFlatRep_mem M P), ⟨P, rfl⟩⟩
    have he_in_cl : e ∈ M.closure {r} := by
      rw [closure_singleton_rankOneFlatRep M P]
      exact M.mem_closure_self e hnl.mem_ground
    exact M.closure_subset_closure (singleton_subset_iff.mpr hr_mem) he_in_cl

/-- For every flat `F` of `M`, `F ∩ M.simplificationGround` is a flat of `M.simplification`. -/
lemma isFlat_inter_simplificationGround (M : Matroid α) (F : M.Flat) :
    M.simplification.IsFlat ((F : Set α) ∩ M.simplificationGround) := by
  rw [simplification_def, isFlat_iff_closure_eq,
    M.restrict_closure_eq inter_subset_right M.simplificationGround_subset,
    closure_inter_simplificationGround]

/-- Canonical order isomorphism `M.Flat ≃o M.simplification.Flat` sending `F` to
`F ∩ M.simplificationGround` with inverse `G ↦ M.closure G`. -/
noncomputable def simplificationFlatOrderIso (M : Matroid α) :
    M.Flat ≃o M.simplification.Flat where
  toFun F := ⟨(F : Set α) ∩ M.simplificationGround, isFlat_inter_simplificationGround M F⟩
  invFun G := Flat.ofClosure M (G : Set α)
  left_inv F := SetLike.coe_injective (closure_inter_simplificationGround M F)
  right_inv G := SetLike.coe_injective <| by
    change M.closure (G : Set α) ∩ M.simplificationGround = (G : Set α)
    have hGsub : (G : Set α) ⊆ M.simplificationGround := G.subset_ground
    have hcl : (M ↾ M.simplificationGround).closure (G : Set α) = (G : Set α) :=
      G.isFlat.closure
    rw [M.restrict_closure_eq hGsub M.simplificationGround_subset] at hcl
    exact hcl
  map_rel_iff' {F₁ F₂} := by
    change (F₁ : Set α) ∩ M.simplificationGround ⊆
      (F₂ : Set α) ∩ M.simplificationGround ↔ (F₁ : Set α) ⊆ (F₂ : Set α)
    refine ⟨fun h ↦ ?_, fun h ↦ inter_subset_inter_left _ h⟩
    rw [← closure_inter_simplificationGround M F₁,
      ← closure_inter_simplificationGround M F₂]
    exact M.closure_subset_closure h

/-- Definitional unfolding of `Matroid.simplificationFlatOrderIso`. -/
theorem simplificationFlatOrderIso_def (M : Matroid α) (F : M.Flat) :
    simplificationFlatOrderIso M F =
      ⟨(F : Set α) ∩ M.simplificationGround, isFlat_inter_simplificationGround M F⟩ := rfl

/-- The underlying set of `simplificationFlatOrderIso M F` is `F ∩ M.simplificationGround`. -/
@[simp, norm_cast] lemma coe_simplificationFlatOrderIso (M : Matroid α) (F : M.Flat) :
    ((simplificationFlatOrderIso M F : M.simplification.Flat) : Set α) =
      (F : Set α) ∩ M.simplificationGround := rfl

/-- The underlying set of `(simplificationFlatOrderIso M).symm G` is `M.closure G`. -/
@[simp, norm_cast] lemma coe_simplificationFlatOrderIso_symm (M : Matroid α)
    (G : M.simplification.Flat) :
    (((simplificationFlatOrderIso M).symm G : M.Flat) : Set α) = M.closure (G : Set α) := rfl

/-- Simplification preserves extended rank on every flat `F : M.Flat`. -/
theorem simplification_eRk_inter_eq (M : Matroid α) (F : M.Flat) :
    M.simplification.eRk ((F : Set α) ∩ M.simplificationGround) = M.eRk (F : Set α) := by
  rw [simplification_def, restrict_eRk_eq M inter_subset_right, ← eRk_closure_eq,
    closure_inter_simplificationGround]

/-- Simplification preserves natural-number rank on every flat via `simplificationFlatOrderIso`. -/
theorem simplification_rk_eq (M : Matroid α) (F : M.Flat) :
    M.simplification.rk (simplificationFlatOrderIso M F : Set α) = M.rk (F : Set α) := by
  rw [rk_def, rk_def, coe_simplificationFlatOrderIso, simplification_eRk_inter_eq]

/-- Simplification preserves extended rank `eRank`. -/
@[simp] theorem simplification_eRank_eq (M : Matroid α) : M.simplification.eRank = M.eRank := by
  have h := simplification_eRk_inter_eq M ⊤
  rw [Flat.coe_top, inter_eq_self_of_subset_right M.simplificationGround_subset,
    ← simplification_ground_eq, eRk_ground, eRk_ground] at h
  exact h

/-- Simplification preserves natural-number rank `rank`. -/
@[simp] theorem simplification_rank_eq (M : Matroid α) : M.simplification.rank = M.rank := by
  rw [rank_def, rank_def, simplification_eRank_eq]

/-- Simplification preserves all Whitney numbers of the second kind `W_k`. -/
theorem simplification_whitneySecond_eq (M : Matroid α) (k : ℕ) :
    M.simplification.whitneySecond k = M.whitneySecond k := by
  rw [whitneySecond_def, whitneySecond_def]
  symm
  refine BijOn.ncard_eq (f := simplificationFlatOrderIso M) ⟨fun F hF ↦ ?_,
    (simplificationFlatOrderIso M).injective.injOn, fun G hG ↦ ?_⟩
  · change M.simplification.rk (simplificationFlatOrderIso M F : Set α) = k
    rwa [simplification_rk_eq]
  · refine ⟨(simplificationFlatOrderIso M).symm G, ?_,
      (simplificationFlatOrderIso M).apply_symm_apply G⟩
    change M.rk (((simplificationFlatOrderIso M).symm G : M.Flat) : Set α) = k
    rw [← simplification_rk_eq, (simplificationFlatOrderIso M).apply_symm_apply G]
    exact hG

/-- Order isomorphism between `{G : M.Flat // G ≤ F}` and `(M ↾ (F : Set α)).Flat` for any flat
`F : M.Flat`. -/
private def restrictFlatOrderIso (M : Matroid α) (F : M.Flat) :
    Set.Iic F ≃o (M ↾ (F : Set α)).Flat where
  toFun G := ⟨(G.val : Set α), by
    rw [isFlat_iff_closure_eq, M.restrict_closure_eq G.property F.subset_ground, G.val.closure_coe,
      inter_eq_self_of_subset_left G.property]⟩
  invFun H := ⟨⟨(H : Set α), by
    have hHF : (H : Set α) ⊆ (F : Set α) := H.subset_ground
    have hcl : (M ↾ (F : Set α)).closure (H : Set α) = (H : Set α) := H.isFlat.closure
    rw [M.restrict_closure_eq hHF F.subset_ground] at hcl
    have hclF : M.closure (H : Set α) ⊆ (F : Set α) :=
      (M.closure_subset_closure hHF).trans_eq F.closure_coe
    rw [inter_eq_self_of_subset_left hclF] at hcl
    exact isFlat_iff_closure_eq.mpr hcl⟩, H.subset_ground⟩
  left_inv G := Subtype.ext (SetLike.coe_injective rfl)
  right_inv H := SetLike.coe_injective rfl
  map_rel_iff' := Iff.rfl

/-- Simplification preserves all Whitney numbers of the second kind on restrictions to flats:
for every `F : M.Flat`, `W_k(M.simplification ↾ (F ∩ S)) = W_k(M ↾ F)`. -/
theorem simplification_restrict_whitneySecond_eq (M : Matroid α) (F : M.Flat) (k : ℕ) :
    (M.simplification ↾ (simplificationFlatOrderIso M F : Set α)).whitneySecond k =
      (M ↾ (F : Set α)).whitneySecond k := by
  let e₁ := restrictFlatOrderIso M F
  let e₂ := restrictFlatOrderIso M.simplification (simplificationFlatOrderIso M F)
  let eIic : Set.Iic F ≃o Set.Iic (simplificationFlatOrderIso M F) :=
    { toFun := fun G ↦ ⟨simplificationFlatOrderIso M G.val,
        (simplificationFlatOrderIso M).monotone G.property⟩
      invFun := fun H ↦ ⟨(simplificationFlatOrderIso M).symm H.val, by
        have h := (simplificationFlatOrderIso M).symm.monotone H.property
        simpa using h⟩
      left_inv := fun G ↦ Subtype.ext ((simplificationFlatOrderIso M).symm_apply_apply G.val)
      right_inv := fun H ↦ Subtype.ext ((simplificationFlatOrderIso M).apply_symm_apply H.val)
      map_rel_iff' := fun {G₁ G₂} ↦ (simplificationFlatOrderIso M).map_rel_iff }
  let e : (M ↾ (F : Set α)).Flat ≃o
      (M.simplification ↾ (simplificationFlatOrderIso M F : Set α)).Flat :=
    (e₁.symm.trans eIic).trans e₂
  have hrk : ∀ H : (M ↾ (F : Set α)).Flat,
      (M.simplification ↾ (simplificationFlatOrderIso M F : Set α)).rk (e H : Set α) =
        (M ↾ (F : Set α)).rk (H : Set α) := fun H ↦ by
    have hHF : (H : Set α) ⊆ (F : Set α) := H.subset_ground
    have heH : (e H : Set α) ⊆ (simplificationFlatOrderIso M F : Set α) := (e H).subset_ground
    rw [restrict_rk_eq _ heH, restrict_rk_eq _ hHF]
    change M.simplification.rk (simplificationFlatOrderIso M (e₁.symm H).val : Set α) = _
    rw [simplification_rk_eq]
    rfl
  rw [whitneySecond_def, whitneySecond_def]
  symm
  refine BijOn.ncard_eq (f := e) ⟨fun H hH ↦ ?_, e.injective.injOn, fun K hK ↦ ?_⟩
  · change (M.simplification ↾ (simplificationFlatOrderIso M F : Set α)).rk (e H : Set α) = k
    rwa [hrk H]
  · refine ⟨e.symm K, ?_, e.apply_symm_apply K⟩
    change (M ↾ (F : Set α)).rk (e.symm K : Set α) = k
    rw [← hrk (e.symm K), e.apply_symm_apply K]
    exact hK

end Simplification

/-! ### 2. Simple Matroid Counting and Line-Incidence API -/

section SimpleAPI

variable {α : Type*} {M : Matroid α}

/-- Any restriction of a simple matroid `M` to a subset `X ⊆ M.E` is simple. -/
theorem Simple.restrict_of_subset [M.Simple] {X : Set α} (hX : X ⊆ M.E) :
    (M ↾ X).Simple where
  indep_of_encard_le_two _ hIX hcard :=
    restrict_indep_iff.mpr ⟨M.indep_of_encard_le_two (hIX.trans hX) hcard, hIX⟩

/-- Restricting a simple matroid `M` to any bundled flat `F : M.Flat` yields a simple matroid. -/
instance restrictFlat_simple [M.Simple] (F : M.Flat) : (M ↾ (F : Set α)).Simple :=
  Simple.restrict_of_subset F.subset_ground

/-- In a simple matroid `M`, a flat has rank `1` iff it is a singleton `{e}` with `e ∈ M.E`. -/
private lemma simple_flat_rk_eq_one_iff [M.Simple] [RankFinite M] {F : M.Flat} :
    M.rk (F : Set α) = 1 ↔ ∃ e ∈ M.E, (F : Set α) = {e} := by
  refine ⟨fun h1 ↦ ?_, fun ⟨e, heE, hFe⟩ ↦ ?_⟩
  · have heRk : M.eRk (F : Set α) = 1 := by
      rw [← cast_rk_eq (M.isRkFinite_set _), h1, Nat.cast_one]
    obtain ⟨e, heF, hnl⟩ := exists_isNonloop_of_flat_eRk_eq_one heRk
    refine ⟨e, hnl.mem_ground,
      Subset.antisymm (fun x hxF ↦ ?_) (singleton_subset_iff.mpr heF)⟩
    by_contra hxe
    have hpair : M.Indep {x, e} := pair_indep (F.subset_ground hxF) hnl.mem_ground
    have hle : M.rk {x, e} ≤ M.rk (F : Set α) := M.rk_mono (pair_subset hxF heF)
    rw [hpair.rk_eq_ncard, ncard_pair hxe, h1] at hle
    omega
  · rw [hFe, (M.isNonloop_of_loopless heE).indep.rk_eq_ncard, ncard_singleton]

/-- In a finite simple matroid `M`, the first Whitney number `W_1(M)` equals `M.E.ncard`. -/
theorem Simple.whitneySecond_one_eq_ncard [M.Finite] [M.Simple] :
    M.whitneySecond 1 = M.E.ncard := by
  rw [whitneySecond_def]
  symm
  let f : α → M.Flat := fun e ↦ Flat.ofClosure M {e}
  have hsing : ∀ e ∈ M.E, (f e : Set α) = {e} := fun e he ↦
    ((simple_iff_isFlat_empty_and_singleton.mp ‹M.Simple›).2 e he).closure
  refine BijOn.ncard_eq (f := f)
    ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hEq ↦ ?_, fun F hF ↦ ?_⟩
  · change M.rk (f e : Set α) = 1
    rw [hsing e he, (M.isNonloop_of_loopless he).indep.rk_eq_ncard, ncard_singleton]
  · have h := congrArg SetLike.coe hEq
    rw [hsing e₁ he₁, hsing e₂ he₂] at h
    exact singleton_injective h
  · obtain ⟨e, heE, hFe⟩ := simple_flat_rk_eq_one_iff.mp hF
    exact ⟨e, heE, SetLike.coe_injective (by rw [hsing e heE, hFe])⟩

/-- In a finite simple matroid `M`, the cardinality of any flat `F` equals `W_1(M ↾ F)`. -/
theorem Simple.ncard_flat_eq_whitneySecond_one_restrict [M.Finite] [M.Simple] (F : M.Flat) :
    (F : Set α).ncard = (M ↾ (F : Set α)).whitneySecond 1 := by
  rw [Simple.whitneySecond_one_eq_ncard, restrict_ground_eq]

/-- In a finite simple matroid `M`, `M.rank ≤ M.whitneySecond 1`. -/
theorem Simple.rank_le_whitneySecond_one [M.Finite] [M.Simple] :
    M.rank ≤ M.whitneySecond 1 := by
  rw [Simple.whitneySecond_one_eq_ncard, ← rk_ground]
  exact Matroid.rk_le_ncard M.ground_finite

/-- Every rank-`2` flat of a finite matroid `M` has at least `2` elements. -/
theorem two_le_ncard_of_rk_eq_two [M.Finite] {L : M.Flat}
    (hL : M.rk (L : Set α) = 2) : 2 ≤ (L : Set α).ncard := by
  have h := M.rk_le_ncard (M.set_finite L L.subset_ground)
  omega

/-- In a finite-rank simple matroid `M`, every pair of distinct ground-set elements `p ≠ q` lies
in a unique rank-`2` flat of `M` (namely `Flat.ofClosure M {p, q}`). -/
theorem Simple.unique_line_of_ne [M.Simple] [RankFinite M] {p q : α} (hp : p ∈ M.E)
    (hq : q ∈ M.E) (hpq : p ≠ q) :
    ∃! L : M.Flat, M.rk (L : Set α) = 2 ∧ p ∈ L ∧ q ∈ L := by
  let L₀ : M.Flat := Flat.ofClosure M {p, q}
  have hpair : M.Indep {p, q} := pair_indep hp hq
  have hL₀_rk : M.rk (L₀ : Set α) = 2 := by
    rw [Flat.coe_ofClosure, rk_closure_eq, hpair.rk_eq_ncard, ncard_pair hpq]
  have hpL₀ : p ∈ L₀ := M.mem_closure_of_mem' (mem_insert p _) hp
  have hqL₀ : q ∈ L₀ := M.mem_closure_of_mem' (mem_insert_of_mem p (mem_singleton q)) hq
  refine ⟨L₀, ⟨hL₀_rk, hpL₀, hqL₀⟩, fun L ⟨hLrk, hpL, hqL⟩ ↦ ?_⟩
  have hle : L₀ ≤ L := Flat.ofClosure_le_iff.mpr <|
    inter_subset_left.trans (pair_subset hpL hqL)
  by_contra hne
  have hlt : L₀ < L := lt_of_le_of_ne hle (Ne.symm hne)
  have hglt : M.rk (L₀ : Set α) < M.rk (L : Set α) := grade_strictMono (𝕆 := ℕ) hlt
  omega

end SimpleAPI

/-! ### 3. The de Bruijn–Erdős Theorem for Matroids -/

section DeBruijnErdos

variable {α : Type*} {M : Matroid α}

/-- In a simple matroid of rank at least `3`, every element lies on at least `2`
distinct rank-`2` flats. -/
private lemma simple_two_le_lines_through [M.Simple] (hr : 3 ≤ M.rank)
    {p : α} (hp : p ∈ M.E) :
    ∃ L₁ L₂ : {L : M.Flat // M.rk (L : Set α) = 2},
      L₁ ≠ L₂ ∧ p ∈ L₁.val ∧ p ∈ L₂.val := by
  obtain ⟨B, hB, hpB⟩ := (M.isNonloop_of_loopless hp).indep.exists_isBase_superset
  have hBcard : B.ncard = M.rank := hB.ncard_eq_rank
  have hBp : p ∈ B := singleton_subset_iff.mp hpB
  have hdiff_card : 2 ≤ (B \ {p}).ncard := by
    rw [ncard_sdiff_singleton_of_mem hBp, hBcard]; omega
  obtain ⟨q₁, hq₁B, hq₁p⟩ : (B \ {p}).Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hq₁_mem : q₁ ∈ B \ {p} := ⟨hq₁B, hq₁p⟩
  have hdiff2_card : 1 ≤ ((B \ {p}) \ {q₁}).ncard := by
    rw [ncard_sdiff_singleton_of_mem hq₁_mem]; omega
  obtain ⟨q₂, ⟨hq₂B, hq₂p⟩, hq₂q₁⟩ : ((B \ {p}) \ {q₁}).Nonempty :=
    nonempty_of_ncard_ne_zero (by omega)
  have hpq₁ : p ≠ q₁ := fun h ↦ hq₁p (h ▸ mem_singleton p)
  have hpq₂ : p ≠ q₂ := fun h ↦ hq₂p (h ▸ mem_singleton p)
  have hq₁q₂ : q₁ ≠ q₂ := fun h ↦ hq₂q₁ (h ▸ mem_singleton q₁)
  have hq₁E : q₁ ∈ M.E := hB.subset_ground hq₁B
  have hq₂E : q₂ ∈ M.E := hB.subset_ground hq₂B
  let L₁ : {L : M.Flat // M.rk (L : Set α) = 2} :=
    ⟨Flat.ofClosure M {p, q₁}, by
      rw [Flat.coe_ofClosure, rk_closure_eq, (pair_indep hp hq₁E).rk_eq_ncard,
        ncard_pair hpq₁]⟩
  let L₂ : {L : M.Flat // M.rk (L : Set α) = 2} :=
    ⟨Flat.ofClosure M {p, q₂}, by
      rw [Flat.coe_ofClosure, rk_closure_eq, (pair_indep hp hq₂E).rk_eq_ncard,
        ncard_pair hpq₂]⟩
  refine ⟨L₁, L₂, ?_, M.mem_closure_of_mem' (mem_insert p _) hp,
    M.mem_closure_of_mem' (mem_insert p _) hp⟩
  intro hEq
  have hq₂_mem : q₂ ∈ M.closure {p, q₁} := by
    have h := congrArg (fun L : {L : M.Flat // M.rk (L : Set α) = 2} ↦ (L.val : Set α)) hEq
    change M.closure {p, q₁} = M.closure {p, q₂} at h
    rw [h]
    exact M.mem_closure_of_mem' (mem_insert_of_mem p (mem_singleton q₂)) hq₂E
  have hsub : ({p, q₁} : Set α) ⊆ B \ {q₂} :=
    pair_subset ⟨hBp, mem_singleton_iff.not.mpr hpq₂⟩
      ⟨hq₁B, mem_singleton_iff.not.mpr hq₁q₂⟩
  exact hB.indep.notMem_closure_sdiff_of_mem hq₂B (M.closure_subset_closure hsub hq₂_mem)

/-- Linear-algebraic proof of the de Bruijn–Erdős inequality for finite simple matroids of rank
at least `3`: `M.whitneySecond 1 ≤ M.whitneySecond 2`. -/
private lemma whitneySecond_one_le_whitneySecond_two_of_simple [M.Finite] [M.Simple]
    (hr : 3 ≤ M.rank) : M.whitneySecond 1 ≤ M.whitneySecond 2 := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let Lines := {L : M.Flat // M.rk (L : Set α) = 2}
  let _ : Fintype Lines := Fintype.ofFinite Lines
  let T : (M.E → ℝ) →ₗ[ℝ] (Lines → ℝ) :=
    { toFun := fun v L ↦ ∑ p : M.E, if (p : α) ∈ L.val then v p else 0
      map_add' := fun v w ↦ by
        ext L; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
      map_smul' := fun c v ↦ by
        ext L; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let d : M.E → ℕ := fun p ↦ (Finset.univ.filter fun L : Lines ↦ (p : α) ∈ L.val).card
    have hd : ∀ p : M.E, 2 ≤ d p := fun p ↦ by
      obtain ⟨L₁, L₂, hne, hp₁, hp₂⟩ := simple_two_le_lines_through hr p.property
      have hsub : ({L₁, L₂} : Finset Lines) ⊆
          Finset.univ.filter fun L : Lines ↦ (p : α) ∈ L.val := by
        intro L hL
        rcases Finset.mem_insert.mp hL with rfl | hL₂
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩
        · rw [Finset.mem_singleton.mp hL₂]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩
      calc
        2 = ({L₁, L₂} : Finset Lines).card := (Finset.card_pair hne).symm
        _ ≤ d p := Finset.card_le_card hsub
    have hpair_count : ∀ p q : M.E, p ≠ q →
        (∑ L : Lines, (if (p : α) ∈ L.val then (1 : ℝ) else 0) *
          (if (q : α) ∈ L.val then (1 : ℝ) else 0)) = 1 := fun p q hpq ↦ by
      obtain ⟨L₀, ⟨hL₀rk, hpL₀, hqL₀⟩, huniq⟩ :=
        Simple.unique_line_of_ne p.property q.property (fun h ↦ hpq (Subtype.ext h))
      let L₀' : Lines := ⟨L₀, hL₀rk⟩
      rw [Finset.sum_eq_single L₀']
      · simp [L₀', hpL₀, hqL₀]
      · intro L _ hLne
        by_cases hpL : (p : α) ∈ L.val
        · by_cases hqL : (q : α) ∈ L.val
          · exfalso
            exact hLne (Subtype.ext (huniq L.val ⟨L.property, hpL, hqL⟩))
          · simp [hpL, hqL]
        · simp [hpL]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hdiag_count : ∀ p : M.E,
        (∑ L : Lines, (if (p : α) ∈ L.val then (1 : ℝ) else 0) *
          (if (p : α) ∈ L.val then (1 : ℝ) else 0)) = (d p : ℝ) := fun p ↦ by
      have hrew : ∀ L : Lines,
          (if (p : α) ∈ L.val then (1 : ℝ) else 0) *
            (if (p : α) ∈ L.val then (1 : ℝ) else 0) =
            if (p : α) ∈ L.val then 1 else 0 := fun L ↦ by
        split_ifs <;> norm_num
      simp_rw [hrew, Finset.sum_boole, d]
    have hsum_sq_zero : ∑ L : Lines, (T v L) ^ 2 = 0 := by
      simp [hv]
    have hexpand : ∑ L : Lines, (T v L) ^ 2 =
        (∑ p : M.E, ((d p : ℝ) - 1) * (v p) ^ 2) + (∑ p : M.E, v p) ^ 2 := by
      have hL_sq : ∀ L : Lines, (T v L) ^ 2 =
          ∑ p : M.E, ∑ q : M.E,
            (if (p : α) ∈ L.val then (1 : ℝ) else 0) *
              (if (q : α) ∈ L.val then (1 : ℝ) else 0) * (v p * v q) := fun L ↦ by
        have hTv : T v L = ∑ p : M.E, (if (p : α) ∈ L.val then (1 : ℝ) else 0) * v p :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        rw [hTv, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      simp_rw [hL_sq]
      rw [Finset.sum_comm]
      have hswap : ∀ p : M.E,
          (∑ L : Lines, ∑ q : M.E,
            (if (p : α) ∈ L.val then (1 : ℝ) else 0) *
              (if (q : α) ∈ L.val then (1 : ℝ) else 0) * (v p * v q)) =
          ∑ q : M.E, (if q = p then (d p : ℝ) else 1) * (v p * v q) := fun p ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.sum_mul]
        by_cases hqp : q = p
        · subst hqp
          rw [ite_eq_left rfl, hdiag_count]
        · rw [ite_eq_right hqp, hpair_count p q (Ne.symm hqp)]
      simp_rw [hswap]
      have hsplit : ∀ p : M.E,
          (∑ q : M.E, (if q = p then (d p : ℝ) else 1) * (v p * v q)) =
          ((d p : ℝ) - 1) * (v p) ^ 2 + ∑ q : M.E, v p * v q := fun p ↦ by
        have hterm : ∀ q : M.E,
            (if q = p then (d p : ℝ) else 1) * (v p * v q) =
              (if q = p then ((d p : ℝ) - 1) * (v p) ^ 2 else 0) + v p * v q := fun q ↦ by
          by_cases hqp : q = p
          · subst hqp; simp; ring
          · simp [hqp]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ p)]
      simp_rw [hsplit, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
    rw [hexpand] at hsum_sq_zero
    have hterm_nonneg : ∀ p : M.E, 0 ≤ ((d p : ℝ) - 1) * (v p) ^ 2 := fun p ↦ by
      have hdp : (1 : ℝ) ≤ (d p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (d p : ℝ) := by exact_mod_cast hd p
        linarith
      positivity
    have hsum_nonneg : 0 ≤ ∑ p : M.E, ((d p : ℝ) - 1) * (v p) ^ 2 :=
      Finset.sum_nonneg fun p _ ↦ hterm_nonneg p
    have hfirst_zero : ∑ p : M.E, ((d p : ℝ) - 1) * (v p) ^ 2 = 0 := by
      have hsq_nonneg : 0 ≤ (∑ p : M.E, v p) ^ 2 := sq_nonneg _
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hterm_nonneg p).mp hfirst_zero
    ext p
    have hp0 := hall p (Finset.mem_univ p)
    have hdp_pos : (0 : ℝ) < (d p : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (d p : ℝ) := by exact_mod_cast hd p
      linarith
    have hvsq : (v p) ^ 2 = 0 := (mul_eq_zero.mp hp0).resolve_left hdp_pos.ne'
    exact sq_eq_zero_iff.mp hvsq
  have hfin := LinearMap.finrank_le_finrank_of_injective hT_inj
  rw [Module.finrank_pi, Module.finrank_pi] at hfin
  rw [Simple.whitneySecond_one_eq_ncard, whitneySecond_def,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hfin

/-- **de Bruijn–Erdős Theorem for Matroids**: for every finite matroid `M` of rank at least `3`,
the number of rank-`1` flats is at most the number of rank-`2` flats, i.e.,
`M.whitneySecond 1 ≤ M.whitneySecond 2`. -/
theorem whitneySecond_one_le_whitneySecond_two (M : Matroid α) [M.Finite] (hr : 3 ≤ M.rank) :
    M.whitneySecond 1 ≤ M.whitneySecond 2 := by
  rw [← M.simplification_whitneySecond_eq 1, ← M.simplification_whitneySecond_eq 2]
  exact whitneySecond_one_le_whitneySecond_two_of_simple (by rwa [M.simplification_rank_eq])

end DeBruijnErdos

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `Matroid.simplification`: on any nontrivial carrier `α`, there exists a
finite non-simple matroid `M` whose simplification `M.simplification` is simple, has strictly
smaller ground set than `M`, and has identical Whitney numbers of the second kind. -/
theorem exists_not_simple_simplification_witness {α : Type*} [Nontrivial α] :
    ∃ M : Matroid α, M.Finite ∧ ¬ M.Simple ∧ M.simplification.Simple ∧
      M.simplification.E.ncard < M.E.ncard ∧
      ∀ k, M.simplification.whitneySecond k = M.whitneySecond k := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := ((freeOn {a}).comap fun _ ↦ a) ↾ {a, b}
  have hMfin : M.Finite := restrict_finite ((finite_singleton b).insert a)
  have hMnotSimple : ¬ M.Simple := fun hS ↦ by
    have hind := @pair_indep _ _ hS a b (mem_insert a _) (mem_insert_of_mem a (mem_singleton b))
    rw [restrict_indep_iff, comap_indep_iff] at hind
    exact hab (hind.1.2 (mem_insert a _) (mem_insert_of_mem a (mem_singleton b)) rfl)
  have hMrank : M.rank = 1 := by
    have ha_ind : M.Indep {a} := by
      rw [restrict_indep_iff, comap_indep_iff]
      exact ⟨⟨by simp, fun x hx y hy _ ↦ by
        rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]⟩, by simp⟩
    have ha_base : M.IsBase {a} := by
      refine ha_ind.isBase_of_maximal fun I hI haI ↦ Subset.antisymm haI fun x hxI ↦ ?_
      rw [restrict_indep_iff, comap_indep_iff] at hI
      exact mem_singleton_iff.mpr (hI.1.2 hxI (haI (mem_singleton a)) rfl)
    rw [← ha_base.ncard_eq_rank, ncard_singleton]
  have hW1 : M.whitneySecond 1 = 1 := hMrank ▸ whitneySecond_rank M
  have hsimp_card : M.simplification.E.ncard = 1 := by
    rw [← Simple.whitneySecond_one_eq_ncard, M.simplification_whitneySecond_eq 1, hW1]
  have hM_card : M.E.ncard = 2 := by
    change ({a, b} : Set α).ncard = 2
    exact ncard_pair hab
  exact ⟨M, hMfin, hMnotSimple, inferInstance, by omega, M.simplification_whitneySecond_eq⟩

/-- Sharpness witness for `Matroid.whitneySecond_one_le_whitneySecond_two`: `unif 2 3` has rank
`2` and satisfies `W_1 = 3 > 1 = W_2`, showing that `3 ≤ M.rank` is sharp, while `unif 3 3` has
rank `3` and attains equality `W_1 = W_2 = 3`. -/
theorem deBruijnErdos_rank_sharpness_witness :
    (unif 2 3).rank = 2 ∧ (unif 2 3).whitneySecond 1 = 3 ∧ (unif 2 3).whitneySecond 2 = 1 ∧
      (unif 2 3).whitneySecond 2 < (unif 2 3).whitneySecond 1 ∧
      (unif 3 3).rank = 3 ∧ (unif 3 3).whitneySecond 1 = 3 ∧
      (unif 3 3).whitneySecond 2 = 3 := by
  have h2_simple : (unif 2 3).Simple := ⟨fun I _ hI ↦ unif_indep_iff.mpr hI⟩
  have h3_simple : (unif 3 3).Simple :=
    ⟨fun I _ hI ↦ unif_indep_iff.mpr (hI.trans (by decide))⟩
  have h2_rank : (unif 2 3).rank = 2 := by rw [unif_rank_eq]; decide
  have h3_rank : (unif 3 3).rank = 3 := by rw [unif_rank_eq]; decide
  have h2_W1 : (unif 2 3).whitneySecond 1 = 3 := by
    rw [Simple.whitneySecond_one_eq_ncard, unif_ground]; simp
  have h2_W2 : (unif 2 3).whitneySecond 2 = 1 := by
    simpa [h2_rank] using whitneySecond_rank (unif 2 3)
  have h3_W1 : (unif 3 3).whitneySecond 1 = 3 := by
    rw [Simple.whitneySecond_one_eq_ncard, unif_ground]; simp
  have h3_W2 : (unif 3 3).whitneySecond 2 = 3 := by
    classical
    calc
      (unif 3 3).whitneySecond 2
          = (((Finset.univ : Finset (Fin 3)).powersetCard 2 : Finset (Finset (Fin 3))) :
              Set (Finset (Fin 3))).ncard := by
        rw [whitneySecond_def]
        refine BijOn.ncard_eq (f := fun F : (unif 3 3).Flat ↦ (F : Set (Fin 3)).toFinset)
          ⟨fun F hF ↦ ?_, fun _ _ _ _ h ↦ SetLike.coe_injective (Set.toFinset_inj.mp h),
            fun s hs ↦ ?_⟩
        · have hrk : (unif 3 3).rk (F : Set (Fin 3)) = 2 := hF
          rw [unif_rk_eq] at hrk
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [← ncard_eq_toFinset_card']; omega⟩
        · have hsc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
          have hflat : (unif 3 3).IsFlat (s : Set (Fin 3)) := by
            rw [unif_def, unifOn_eq_freeOn (by simp : (univ : Set (Fin 3)).encard ≤ 3),
              isFlat_iff_closure_eq, freeOn_closure_eq, inter_univ]
          refine ⟨⟨s, hflat⟩, ?_, by simp⟩
          change (unif 3 3).rk (s : Set (Fin 3)) = 2
          rw [unif_rk_eq, ncard_coe_finset, hsc]; decide
      _ = ((Finset.univ : Finset (Fin 3)).powersetCard 2).card := ncard_coe_finset _
      _ = 3 := by decide
  exact ⟨h2_rank, h2_W1, h2_W2, by omega, h3_rank, h3_W1, h3_W2⟩

end Witnesses

end Matroid
