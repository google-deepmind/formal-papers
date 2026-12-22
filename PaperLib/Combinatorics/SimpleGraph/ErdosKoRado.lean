module

public import PaperLib.Combinatorics.SetFamily.ErdosKoRado
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SetFamily.HiltonMilner

/-!
# Independent-Set Stars, Escape Paths, and the Graph Erdős–Ko–Rado Property

This module develops uniform independent-set slices, independent stars, closed-neighborhood star
deletion, the graph Erdős–Ko–Rado (`IsEKR`) and strict Erdős–Ko–Rado (`IsStrictlyEKR`) properties,
Hilton–Milner strictness on edgeless graphs and graphs of independence number at least `5`, and
Estrugo–Pastine escape-path star monotonicity on finite simple graphs.

## Main declarations

- `SimpleGraph.indepSetsOfCard`, `SimpleGraph.indepStar`, `SimpleGraph.indepSetsOfCardZ`,
  `SimpleGraph.indepStarZ`: uniform independent-set families, stars, and `ℤ`-indexed extensions.
- `SimpleGraph.indepStarEquivInduceCompl`,
  `SimpleGraph.card_indepStar_eq_card_indepSetsOfCard_induce_compl`,
  `SimpleGraph.card_indepStar_eq_card_indepSetsOfCardZ_induce_compl`: star deletion bijection.
- `SimpleGraph.IsIntersectingIndepFamily`, `SimpleGraph.IsEKR`, `SimpleGraph.IsStrictlyEKR`,
  `SimpleGraph.IsStrictlyEKR.isEKR`, `SimpleGraph.isStrictlyEKR_iff_of_isEKR`: graph EKR API.
- `SimpleGraph.not_isEKR_of_isEmpty`, `SimpleGraph.isStrictlyEKR_zero`, `SimpleGraph.isEKR_zero`,
  `SimpleGraph.isStrictlyEKR_one`, `SimpleGraph.isEKR_one`,
  `SimpleGraph.isStrictlyEKR_two_of_five_le_indepNum`, `SimpleGraph.isEKR_bot`,
  `SimpleGraph.isStrictlyEKR_bot`: base uniformities, `α(G) ≥ 5` strict `2`-EKR, and `⊥` theorems.
- `SimpleGraph.Walk.IsEscapePath`, `SimpleGraph.Walk.isEscapePath_iff_degree`,
  `SimpleGraph.Walk.IsEscapePath.cons_nil`, `SimpleGraph.Walk.IsEscapePath.card_indepStar_le`,
  `SimpleGraph.card_indepStar_le_of_adj_unique_adj`: escape paths and Estrugo–Pastine theorem.
- `SimpleGraph.isEKR_bot_fin_four_two`, `SimpleGraph.not_isStrictlyEKR_bot_fin_four_two`,
  `SimpleGraph.not_isEKR_bot_fin_three_two`, `SimpleGraph.not_isEKR_bot_fin_zero_zero`,
  `SimpleGraph.isStrictlyEKR_pathGraph_nine_two`,
  `SimpleGraph.exists_isEscapePath_pathGraph_five_card_indepStar_lt`: witnesses and sharpness.

## References

* Jessica De Silva, Adam B. Dionne, Aidan Dunkelberg, Pamela E. Harris, *Very Well-Covered
  Graphs with the Erdős-Ko-Rado Property*, arXiv:2106.09067 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Uniform Independent-Set Slices, Stars, `ℤ`-Indexed Extensions, and Star Deletion -/

section IndepSetsAndStars
variable {V : Type*} [Fintype V]

/-- The finite family `ℐ^{(r)}(G)` of `r`-element independent sets of `G`, defined without
decidability assumptions on `V` or `G.Adj`. -/
noncomputable def indepSetsOfCard (G : SimpleGraph V) (r : ℕ) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | G.IsNIndepSet r S}).toFinset

/-- Definitional unfolding of `SimpleGraph.indepSetsOfCard`. -/
theorem indepSetsOfCard_def (G : SimpleGraph V) (r : ℕ) :
    G.indepSetsOfCard r = (Set.toFinite {S : Finset V | G.IsNIndepSet r S}).toFinset := rfl

/-- Membership in `G.indepSetsOfCard r`: `S ∈ G.indepSetsOfCard r` iff `G.IsNIndepSet r S`. -/
@[simp, grind =] theorem mem_indepSetsOfCard_iff {G : SimpleGraph V} {r : ℕ} {S : Finset V} :
    S ∈ G.indepSetsOfCard r ↔ G.IsNIndepSet r S := by simp [indepSetsOfCard_def]

/-- Every family `G.indepSetsOfCard r` is `r`-uniform (`Set.Sized r`). -/
theorem sized_indepSetsOfCard (G : SimpleGraph V) (r : ℕ) :
    (G.indepSetsOfCard r : Set (Finset V)).Sized r :=
  fun _S hS ↦ (mem_indepSetsOfCard_iff.mp hS).card_eq

/-- Under decidable vertex equality and adjacency, `G.indepSetsOfCard r = G.indepSetFinset r`. -/
theorem indepSetsOfCard_eq_indepSetFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) : G.indepSetsOfCard r = G.indepSetFinset r := by ext S; simp

/-- The `0`-uniform independent-set family of any finite simple graph is `{∅}`. -/
@[simp] theorem indepSetsOfCard_zero (G : SimpleGraph V) : G.indepSetsOfCard 0 = {∅} := by
  ext S; simp only [mem_indepSetsOfCard_iff, isNIndepSet_iff, Finset.card_eq_zero,
    Finset.mem_singleton]
  exact ⟨And.right, by rintro rfl; exact ⟨by simp, rfl⟩⟩

/-- When `Fintype.card V < r`, `G` has no `r`-element independent sets. -/
theorem indepSetsOfCard_eq_empty_of_card_lt (G : SimpleGraph V) {r : ℕ}
    (hr : Fintype.card V < r) : G.indepSetsOfCard r = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦
    absurd ((mem_indepSetsOfCard_iff.mp hS).card_eq ▸ S.card_le_univ) (not_le_of_gt hr)

/-- On the edgeless graph `⊥`, `indepSetsOfCard r` equals `Finset.univ.powersetCard r`. -/
@[simp] theorem indepSetsOfCard_bot (r : ℕ) :
    (⊥ : SimpleGraph V).indepSetsOfCard r = Finset.univ.powersetCard r := by
  ext S; simp only [mem_indepSetsOfCard_iff, isNIndepSet_iff, Finset.mem_powersetCard_univ]
  exact ⟨And.right, fun h ↦ ⟨fun _ _ _ _ _ hadj ↦ hadj, h⟩⟩

/-- The independent `r`-star `ℐ_v^{(r)}(G)` centered at `v` of `r`-independent sets containing
`v`. -/
noncomputable def indepStar (G : SimpleGraph V) (r : ℕ) (v : V) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | G.IsNIndepSet r S ∧ v ∈ S}).toFinset

/-- Definitional unfolding of `SimpleGraph.indepStar`. -/
theorem indepStar_def (G : SimpleGraph V) (r : ℕ) (v : V) :
    G.indepStar r v = (Set.toFinite {S : Finset V | G.IsNIndepSet r S ∧ v ∈ S}).toFinset := rfl

/-- Membership in `G.indepStar r v`: `S ∈ G.indepStar r v` iff `G.IsNIndepSet r S` and `v ∈ S`. -/
@[simp, grind =] theorem mem_indepStar_iff {G : SimpleGraph V} {r : ℕ} {v : V} {S : Finset V} :
    S ∈ G.indepStar r v ↔ G.IsNIndepSet r S ∧ v ∈ S := by simp [indepStar_def]

/-- Every independent `r`-star `G.indepStar r v` is a subfamily of `G.indepSetsOfCard r`. -/
theorem indepStar_subset_indepSetsOfCard (G : SimpleGraph V) (r : ℕ) (v : V) :
    G.indepStar r v ⊆ G.indepSetsOfCard r :=
  fun _S hS ↦ mem_indepSetsOfCard_iff.mpr (mem_indepStar_iff.mp hS).1

/-- The `0`-uniform independent star centered at any vertex `v` is empty. -/
@[simp] theorem indepStar_zero (G : SimpleGraph V) (v : V) : G.indepStar 0 v = ∅ := by
  ext S; simp only [mem_indepStar_iff, isNIndepSet_iff, Finset.card_eq_zero, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨_, rfl⟩; exact Finset.notMem_empty v

/-- The `1`-uniform independent star centered at `v` is `{{v}}`. -/
@[simp] theorem indepStar_one (G : SimpleGraph V) (v : V) : G.indepStar 1 v = {{v}} := by
  ext S; simp only [mem_indepStar_iff, isNIndepSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨⟨_, hcard⟩, hv⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨by simp, Finset.card_singleton v⟩,
    Finset.mem_singleton_self v⟩⟩
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard; rw [Finset.mem_singleton.mp hv]

/-- On the edgeless graph `⊥`, `indepStar r v` coincides with `PaperLib.Finset.starFamily v r`. -/
@[simp] theorem indepStar_bot [DecidableEq V] (r : ℕ) (v : V) :
    (⊥ : SimpleGraph V).indepStar r v = PaperLib.Finset.starFamily v r := by
  ext S; simp only [mem_indepStar_iff, isNIndepSet_iff, PaperLib.Finset.mem_starFamily]
  exact ⟨fun ⟨⟨_, hcard⟩, hv⟩ ↦ ⟨hcard, hv⟩,
    fun ⟨hcard, hv⟩ ↦ ⟨⟨fun _ _ _ _ _ hadj ↦ hadj, hcard⟩, hv⟩⟩

/-- Under decidable equality and adjacency, `G.indepStar r v` filters `G.indepSetFinset r`. -/
theorem indepStar_eq_filter_indepSetFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (v : V) :
    G.indepStar r v = (G.indepSetFinset r).filter (v ∈ ·) := by ext S; simp

/-- Totalized-subtraction-free `ℤ`-indexed extension of `SimpleGraph.indepSetsOfCard`. -/
noncomputable def indepSetsOfCardZ (G : SimpleGraph V) : ℤ → Finset (Finset V)
  | (k : ℕ) => G.indepSetsOfCard k | Int.negSucc _ => ∅

/-- Definitional unfolding of `SimpleGraph.indepSetsOfCardZ`. -/
theorem indepSetsOfCardZ_def (G : SimpleGraph V) (r : ℤ) :
    G.indepSetsOfCardZ r = match r with | (k : ℕ) => G.indepSetsOfCard k | Int.negSucc _ => ∅ := rfl

/-- At `(r : ℤ)`, `G.indepSetsOfCardZ (r : ℤ)` equals `G.indepSetsOfCard r`. -/
@[simp] theorem indepSetsOfCardZ_natCast (G : SimpleGraph V) (r : ℕ) :
    G.indepSetsOfCardZ (r : ℤ) = G.indepSetsOfCard r := rfl

/-- At any negative integer `r < 0`, `G.indepSetsOfCardZ r` is empty. -/
@[simp] theorem indepSetsOfCardZ_of_neg (G : SimpleGraph V) {r : ℤ} (hr : r < 0) :
    G.indepSetsOfCardZ r = ∅ := by
  cases r with
  | ofNat k => exact absurd hr (Int.not_lt.mpr (Int.natCast_nonneg k)) | negSucc _ => rfl

/-- Totalized-subtraction-free `ℤ`-indexed extension of `SimpleGraph.indepStar`. -/
noncomputable def indepStarZ (G : SimpleGraph V) (r : ℤ) (v : V) : Finset (Finset V) :=
  match r with | (k : ℕ) => G.indepStar k v | Int.negSucc _ => ∅

/-- Definitional unfolding of `SimpleGraph.indepStarZ`. -/
theorem indepStarZ_def (G : SimpleGraph V) (r : ℤ) (v : V) :
    G.indepStarZ r v = match r with | (k : ℕ) => G.indepStar k v | Int.negSucc _ => ∅ := rfl

/-- At `(r : ℤ)`, `G.indepStarZ (r : ℤ) v` equals `G.indepStar r v`. -/
@[simp] theorem indepStarZ_natCast (G : SimpleGraph V) (r : ℕ) (v : V) :
    G.indepStarZ (r : ℤ) v = G.indepStar r v := rfl

/-- At any negative integer `r < 0`, `G.indepStarZ r v` is empty. -/
@[simp] theorem indepStarZ_of_neg (G : SimpleGraph V) {r : ℤ} (hr : r < 0) (v : V) :
    G.indepStarZ r v = ∅ := by
  cases r with
  | ofNat k => exact absurd hr (Int.not_lt.mpr (Int.natCast_nonneg k)) | negSucc _ => rfl

end IndepSetsAndStars

section IsoEquivariance

private lemma isNIndepSet_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} {S : Finset V} :
    H.IsNIndepSet r (e.toEquiv.finsetCongr S) ↔ G.IsNIndepSet r S := by
  simp only [isNIndepSet_iff, Equiv.finsetCongr_apply, Finset.card_map, and_congr_left_iff]
  refine fun _ ↦ ⟨fun hH x hx y hy hne hadj ↦ hH (Finset.mem_map_of_mem e.toEquiv.toEmbedding hx)
    (Finset.mem_map_of_mem e.toEquiv.toEmbedding hy) (e.injective.ne hne)
    ((e.map_adj_iff).mpr hadj), fun hG x hx y hy hne hadj ↦ ?_⟩
  rw [Finset.coe_map, Equiv.coe_toEmbedding] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
  exact hG hx' hy' (fun h ↦ hne (congrArg e h)) ((e.map_adj_iff).mp hadj)

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms map `G.indepSetsOfCard r` onto `H.indepSetsOfCard r`. -/
theorem Iso.map_indepSetsOfCard (e : G ≃g H) (r : ℕ) :
    (G.indepSetsOfCard r).map e.toEquiv.finsetCongr.toEmbedding = H.indepSetsOfCard r := by
  ext T; simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_indepSetsOfCard_iff]
  exact ⟨fun ⟨S, hS, hST⟩ ↦ hST ▸ (isNIndepSet_map_iso e).mpr hS, fun hT ↦
    ⟨e.symm.toEquiv.finsetCongr T, (isNIndepSet_map_iso e.symm).mpr hT,
      e.toEquiv.finsetCongr.apply_symm_apply T⟩⟩

/-- Isomorphic finite graphs have equal counts of `r`-independent sets. -/
theorem Iso.card_indepSetsOfCard (e : G ≃g H) (r : ℕ) :
    (G.indepSetsOfCard r).card = (H.indepSetsOfCard r).card := by
  rw [← e.map_indepSetsOfCard r, Finset.card_map]

/-- Graph isomorphisms map `G.indepStar r v` onto `H.indepStar r (e v)`. -/
theorem Iso.map_indepStar (e : G ≃g H) (r : ℕ) (v : V) :
    (G.indepStar r v).map e.toEquiv.finsetCongr.toEmbedding = H.indepStar r (e v) := by
  ext T; simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_indepStar_iff]
  refine ⟨?_, fun ⟨hT, hev⟩ ↦ ⟨e.symm.toEquiv.finsetCongr T,
    ⟨(isNIndepSet_map_iso e.symm).mpr hT, ?_⟩, e.toEquiv.finsetCongr.apply_symm_apply T⟩⟩
  · rintro ⟨S, ⟨hS, hv⟩, rfl⟩
    exact ⟨(isNIndepSet_map_iso e).mpr hS,
      by simpa [Equiv.finsetCongr_apply] using Finset.mem_map_of_mem e.toEquiv.toEmbedding hv⟩
  · have hmem : e.symm (e v) ∈ e.symm.toEquiv.finsetCongr T := by
      simpa [Equiv.finsetCongr_apply] using Finset.mem_map_of_mem e.symm.toEquiv.toEmbedding hev
    simpa using hmem

/-- Graph isomorphisms preserve independent `r`-star cardinalities. -/
theorem Iso.card_indepStar (e : G ≃g H) (r : ℕ) (v : V) :
    (G.indepStar r v).card = (H.indepStar r (e v)).card := by
  rw [← e.map_indepStar r v, Finset.card_map]

/-- Graph isomorphisms preserve `ℤ`-indexed independent-set slice cardinalities. -/
theorem Iso.card_indepSetsOfCardZ (e : G ≃g H) (r : ℤ) :
    (G.indepSetsOfCardZ r).card = (H.indepSetsOfCardZ r).card := by
  cases r with | ofNat k => exact e.card_indepSetsOfCard k | negSucc _ => rfl

/-- Graph isomorphisms preserve `ℤ`-indexed independent-star cardinalities. -/
theorem Iso.card_indepStarZ (e : G ≃g H) (r : ℤ) (v : V) :
    (G.indepStarZ r v).card = (H.indepStarZ r (e v)).card := by
  cases r with | ofNat k => exact e.card_indepStar k v | negSucc _ => rfl

end IsoEquivariance

section StarDeletion
variable {V : Type*} [Fintype V]

/-- **Closed-neighborhood star deletion equivalence**: for `1 ≤ r`, deleting `v` bijects
`G.indepStar r v` onto `(G.induce (insert v (G.neighborSet v))ᶜ).indepSetsOfCard (r - 1)`. -/
noncomputable def indepStarEquivInduceCompl (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) (v : V)
    [Fintype ↥(insert v (G.neighborSet v))ᶜ] :
    ↥(G.indepStar r v) ≃
      ↥((G.induce (insert v (G.neighborSet v))ᶜ).indepSetsOfCard (r - 1)) where
  toFun I :=
    ⟨(Set.toFinite {u : ↥(insert v (G.neighborSet v))ᶜ | (u : V) ∈ I.val}).toFinset, by
      classical
      obtain ⟨⟨hI_ind, hI_card⟩, hvI⟩ := mem_indepStar_iff.mp I.property
      rw [mem_indepSetsOfCard_iff, isNIndepSet_iff]
      refine ⟨fun x hx y hy hne hadj ↦ ?_, ?_⟩
      · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx hy
        exact hI_ind hx hy (Subtype.coe_ne_coe.mpr hne) hadj
      · have hmap : ((Set.toFinite {u : ↥(insert v (G.neighborSet v))ᶜ |
            (u : V) ∈ I.val}).toFinset).map (Function.Embedding.subtype _) = I.val.erase v := by
          ext x
          simp only [Finset.mem_map, Function.Embedding.coe_subtype, Set.Finite.mem_toFinset,
            Set.mem_ofPred_eq, Finset.mem_erase]
          refine ⟨fun ⟨u, huI, hux⟩ ↦ hux ▸ ⟨fun h ↦ u.property (Set.mem_insert_iff.mpr (Or.inl h)),
            huI⟩, fun ⟨hne, hxI⟩ ↦ ⟨⟨x, ?_⟩, hxI, rfl⟩⟩
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborSet, not_or]
          exact ⟨hne, fun hadj ↦ hI_ind hvI hxI hne.symm hadj⟩
        have hcard := congrArg Finset.card hmap
        rwa [Finset.card_map, Finset.card_erase_of_mem hvI, hI_card] at hcard⟩
  invFun J :=
    ⟨Finset.cons v (J.val.map (Function.Embedding.subtype _))
        (fun hv ↦ let ⟨u, _, huv⟩ := Finset.mem_map.mp hv
          u.property (Set.mem_insert_iff.mpr (Or.inl huv))), by
      obtain ⟨hJ_ind, hJ_card⟩ := mem_indepSetsOfCard_iff.mp J.property
      rw [mem_indepStar_iff, isNIndepSet_iff]
      refine ⟨⟨fun x hx y hy hne hadj ↦ ?_, ?_⟩, Finset.mem_cons_self _ _⟩
      · simp only [Finset.coe_cons, Finset.coe_map, Function.Embedding.coe_subtype,
          Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact hne rfl
        · exact y'.property (Set.mem_insert_iff.mpr (Or.inr hadj))
        · exact x'.property (Set.mem_insert_iff.mpr (Or.inr hadj.symm))
        · exact hJ_ind hx' hy' (fun h ↦ hne (congrArg Subtype.val h)) hadj
      · rw [Finset.card_cons, Finset.card_map, hJ_card, Nat.sub_add_cancel hr]⟩
  left_inv I := by
    obtain ⟨⟨hI_ind, _⟩, hvI⟩ := mem_indepStar_iff.mp I.property
    ext x; simp only [Finset.mem_cons, Finset.mem_map, Function.Embedding.coe_subtype,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨by rintro (rfl | ⟨_, huI, rfl⟩) <;> assumption, fun hxI ↦ ?_⟩
    by_cases hxv : x = v; · exact Or.inl hxv
    refine Or.inr ⟨⟨x, ?_⟩, hxI, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborSet, not_or]
    exact ⟨hxv, fun hadj ↦ hI_ind hvI hxI (Ne.symm hxv) hadj⟩
  right_inv J := by
    ext u; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_cons, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.coe_inj, exists_eq_right]
    exact ⟨fun h ↦ h.resolve_left fun huv ↦ u.property (Set.mem_insert_iff.mpr
        (Or.inl huv)), Or.inr⟩

/-- Forward membership formula for `SimpleGraph.indepStarEquivInduceCompl`. -/
@[simp, grind =] theorem mem_indepStarEquivInduceCompl_iff {G : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) {v : V} [Fintype ↥(insert v (G.neighborSet v))ᶜ] (I : ↥(G.indepStar r v))
    (u : ↥(insert v (G.neighborSet v))ᶜ) :
    u ∈ (G.indepStarEquivInduceCompl hr v I).val ↔ (u : V) ∈ I.val := by
  simp [indepStarEquivInduceCompl]

/-- Inverse membership formula for `SimpleGraph.indepStarEquivInduceCompl`. -/
@[simp, grind =] theorem mem_indepStarEquivInduceCompl_symm_iff {G : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) {v : V} [Fintype ↥(insert v (G.neighborSet v))ᶜ]
    (J : ↥((G.induce (insert v (G.neighborSet v))ᶜ).indepSetsOfCard (r - 1))) (x : V) :
    x ∈ ((G.indepStarEquivInduceCompl hr v).symm J).val ↔ x = v ∨ ∃ u ∈ J.val, (u : V) = x := by
  simp [indepStarEquivInduceCompl]

/-- **Closed-neighborhood star deletion identity (`1 ≤ r`)**: `(G.indepStar r v).card` equals the
number of `(r - 1)`-independent sets in `G.induce (insert v (G.neighborSet v))ᶜ`. -/
theorem card_indepStar_eq_card_indepSetsOfCard_induce_compl (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) (v : V) [Fintype ↥(insert v (G.neighborSet v))ᶜ] :
    (G.indepStar r v).card =
      ((G.induce (insert v (G.neighborSet v))ᶜ).indepSetsOfCard (r - 1)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (G.indepStarEquivInduceCompl hr v)

/-- **Closed-neighborhood star deletion identity (all `r : ℕ`, `ℤ`-indexed)**: for every `r : ℕ`,
`(G.indepStar r v).card` equals the cardinality of `indepSetsOfCardZ ((r : ℤ) - 1)` on the induced
complement `G.induce (insert v (G.neighborSet v))ᶜ`. -/
theorem card_indepStar_eq_card_indepSetsOfCardZ_induce_compl (G : SimpleGraph V) (r : ℕ) (v : V)
    [Fintype ↥(insert v (G.neighborSet v))ᶜ] :
    (G.indepStar r v).card =
      ((G.induce (insert v (G.neighborSet v))ᶜ).indepSetsOfCardZ ((r : ℤ) - 1)).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr; · simp
  rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, indepSetsOfCardZ_natCast]
  exact G.card_indepStar_eq_card_indepSetsOfCard_induce_compl hr v

end StarDeletion

/-! ### 2. Intersecting Independent Families, `r`-EKR, and Strictly `r`-EKR -/

section GraphEKRDefs
variable {V : Type*} [Fintype V]

/-- A finite family `𝒜 : Finset (Finset V)` is an **intersecting independent `r`-family** of `G` if
`𝒜 ⊆ G.indepSetsOfCard r` and its coerced `Set V` members are pairwise intersecting. -/
def IsIntersectingIndepFamily (G : SimpleGraph V) (r : ℕ) (𝒜 : Finset (Finset V)) : Prop :=
  𝒜 ⊆ G.indepSetsOfCard r ∧ (((↑) : Finset V → Set V) '' (𝒜 : Set (Finset V))).Intersecting

/-- Definitional unfolding of `SimpleGraph.IsIntersectingIndepFamily`. -/
theorem isIntersectingIndepFamily_def (G : SimpleGraph V) (r : ℕ) (𝒜 : Finset (Finset V)) :
    G.IsIntersectingIndepFamily r 𝒜 = (𝒜 ⊆ G.indepSetsOfCard r ∧
      (((↑) : Finset V → Set V) '' (𝒜 : Set (Finset V))).Intersecting) := rfl

/-- Under `[DecidableEq V]`, `G.IsIntersectingIndepFamily r 𝒜` reduces to `Set.Intersecting` on
`Finset V`. -/
theorem isIntersectingIndepFamily_iff [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {𝒜 : Finset (Finset V)} :
    G.IsIntersectingIndepFamily r 𝒜 ↔
      𝒜 ⊆ G.indepSetsOfCard r ∧ (𝒜 : Set (Finset V)).Intersecting := by
  rw [isIntersectingIndepFamily_def, PaperLib.Finset.intersecting_image_coe]

/-- Every intersecting independent `r`-family is `r`-uniform (`Set.Sized r`). -/
theorem IsIntersectingIndepFamily.sized {G : SimpleGraph V} {r : ℕ} {𝒜 : Finset (Finset V)}
    (h𝒜 : G.IsIntersectingIndepFamily r 𝒜) : (𝒜 : Set (Finset V)).Sized r :=
  (G.sized_indepSetsOfCard r).mono h𝒜.1

/-- The empty family `∅` is an intersecting independent `r`-family of `G` for all `r : ℕ`. -/
@[simp] theorem isIntersectingIndepFamily_empty (G : SimpleGraph V) (r : ℕ) :
    G.IsIntersectingIndepFamily r ∅ := by
  simp [isIntersectingIndepFamily_def, Set.intersecting_empty]

/-- Every independent `r`-star `G.indepStar r v` is an intersecting independent `r`-family. -/
@[simp] theorem isIntersectingIndepFamily_indepStar (G : SimpleGraph V) (r : ℕ) (v : V) :
    G.IsIntersectingIndepFamily r (G.indepStar r v) := by
  refine ⟨G.indepStar_subset_indepSetsOfCard r v, ?_⟩
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact Set.not_disjoint_iff.mpr ⟨v, (mem_indepStar_iff.mp hA).2, (mem_indepStar_iff.mp hB).2⟩

/-- A finite simple graph `G` is **`r`-Erdős–Ko–Rado** (`G.IsEKR r`) if some vertex `v : V` has
`(G.indepStar r v).card` at least the cardinality of every intersecting independent `r`-family. -/
def IsEKR (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ v : V, ∀ 𝒜 : Finset (Finset V), G.IsIntersectingIndepFamily r 𝒜 →
    𝒜.card ≤ (G.indepStar r v).card

/-- Definitional unfolding of `SimpleGraph.IsEKR`. -/
theorem isEKR_def (G : SimpleGraph V) (r : ℕ) :
    G.IsEKR r = (∃ v : V, ∀ 𝒜 : Finset (Finset V), G.IsIntersectingIndepFamily r 𝒜 →
      𝒜.card ≤ (G.indepStar r v).card) := rfl

/-- A finite simple graph `G` is **strictly `r`-Erdős–Ko–Rado** (`G.IsStrictlyEKR r`) if every
maximum-cardinality intersecting independent `r`-family equals `G.indepStar r v` for some `v`. -/
def IsStrictlyEKR (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ 𝒜 : Finset (Finset V), G.IsIntersectingIndepFamily r 𝒜 →
    (∀ ℬ : Finset (Finset V), G.IsIntersectingIndepFamily r ℬ → ℬ.card ≤ 𝒜.card) →
    ∃ v : V, 𝒜 = G.indepStar r v

/-- Definitional unfolding of `SimpleGraph.IsStrictlyEKR`. -/
theorem isStrictlyEKR_def (G : SimpleGraph V) (r : ℕ) :
    G.IsStrictlyEKR r = (∀ 𝒜 : Finset (Finset V), G.IsIntersectingIndepFamily r 𝒜 →
      (∀ ℬ : Finset (Finset V), G.IsIntersectingIndepFamily r ℬ → ℬ.card ≤ 𝒜.card) →
      ∃ v : V, 𝒜 = G.indepStar r v) := rfl

/-- Every strictly `r`-EKR finite graph is `r`-EKR (unconditionally for all `[Fintype V]`). -/
theorem IsStrictlyEKR.isEKR {G : SimpleGraph V} {r : ℕ} (h : G.IsStrictlyEKR r) : G.IsEKR r := by
  classical
  let 𝔽 : Finset (Finset (Finset V)) := Finset.univ.filter (G.IsIntersectingIndepFamily r)
  obtain ⟨𝒜, h𝒜_mem, h𝒜_max⟩ := Finset.exists_max_image 𝔽 Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.isIntersectingIndepFamily_empty r⟩⟩
  have hmax : ∀ ℬ : Finset (Finset V), G.IsIntersectingIndepFamily r ℬ → ℬ.card ≤ 𝒜.card :=
    fun ℬ hℬ ↦ h𝒜_max ℬ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℬ⟩)
  obtain ⟨v, rfl⟩ := h 𝒜 (Finset.mem_filter.mp h𝒜_mem).2 hmax
  exact ⟨v, hmax⟩

/-- When `v₀` witnesses `G.IsEKR r`, `G` is strictly `r`-EKR iff every intersecting independent
`r`-family of size at least `(G.indepStar r v₀).card` equals `G.indepStar r v` for some `v`. -/
theorem isStrictlyEKR_iff_of_isEKR {G : SimpleGraph V} {r : ℕ} {v₀ : V}
    (hv₀ : ∀ 𝒜 : Finset (Finset V), G.IsIntersectingIndepFamily r 𝒜 →
      𝒜.card ≤ (G.indepStar r v₀).card) :
    G.IsStrictlyEKR r ↔
      ∀ 𝒜 : Finset (Finset V), G.IsIntersectingIndepFamily r 𝒜 →
        (G.indepStar r v₀).card ≤ 𝒜.card → ∃ v : V, 𝒜 = G.indepStar r v :=
  ⟨fun h 𝒜 h𝒜 hle ↦ h 𝒜 h𝒜 fun ℬ hℬ ↦ (hv₀ ℬ hℬ).trans hle, fun h 𝒜 h𝒜 hmax ↦
    h 𝒜 h𝒜 (hmax (G.indepStar r v₀) (G.isIntersectingIndepFamily_indepStar r v₀))⟩

end GraphEKRDefs

section GraphEKRIso
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

private lemma isIntersectingIndepFamily_map_iso (e : G ≃g H) {r : ℕ} {𝒜 : Finset (Finset V)}
    (h𝒜 : G.IsIntersectingIndepFamily r 𝒜) :
    H.IsIntersectingIndepFamily r (𝒜.map e.toEquiv.finsetCongr.toEmbedding) := by
  classical
  rw [isIntersectingIndepFamily_iff] at h𝒜 ⊢
  refine ⟨e.map_indepSetsOfCard r ▸ Finset.map_subset_map.mpr h𝒜.1, fun A' hA' B' hB' hdisj ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'; obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hB'
  simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, Finset.disjoint_map] at hdisj
  exact h𝒜.2 hA hB hdisj

private lemma isEKR_of_iso (e : G ≃g H) {r : ℕ} (hG : G.IsEKR r) : H.IsEKR r := by
  obtain ⟨v, hv⟩ := hG
  refine ⟨e v, fun ℬ hℬ ↦ ?_⟩
  rw [← Finset.card_map e.symm.toEquiv.finsetCongr.toEmbedding, ← e.card_indepStar r v]
  exact hv _ (isIntersectingIndepFamily_map_iso e.symm hℬ)

/-- Graph isomorphism invariance of `SimpleGraph.IsEKR`. -/
theorem Iso.isEKR_iff (e : G ≃g H) {r : ℕ} : G.IsEKR r ↔ H.IsEKR r :=
  ⟨isEKR_of_iso e, isEKR_of_iso e.symm⟩

private lemma isStrictlyEKR_of_iso (e : G ≃g H) {r : ℕ} (hG : G.IsStrictlyEKR r) :
    H.IsStrictlyEKR r := by
  intro 𝒜 h𝒜 hmax
  set 𝒜' := 𝒜.map e.symm.toEquiv.finsetCongr.toEmbedding
  have hmax' : ∀ ℬ : Finset (Finset V), G.IsIntersectingIndepFamily r ℬ → ℬ.card ≤ 𝒜'.card := by
    intro ℬ hℬ
    rw [Finset.card_map, ← Finset.card_map e.toEquiv.finsetCongr.toEmbedding]
    exact hmax _ (isIntersectingIndepFamily_map_iso e hℬ)
  obtain ⟨v, hv⟩ := hG 𝒜' (isIntersectingIndepFamily_map_iso e.symm h𝒜) hmax'
  refine ⟨e v, ?_⟩
  rw [← e.map_indepStar r v, ← hv]
  ext T; simp only [𝒜', Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun hT ↦ ⟨e.symm.toEquiv.finsetCongr T, ⟨T, hT, rfl⟩,
    e.toEquiv.finsetCongr.apply_symm_apply T⟩, ?_⟩
  rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  have hSS : e.toEquiv.finsetCongr (e.symm.toEquiv.finsetCongr S) = S :=
    e.toEquiv.finsetCongr.apply_symm_apply S
  rwa [hSS]

/-- Graph isomorphism invariance of `SimpleGraph.IsStrictlyEKR`. -/
theorem Iso.isStrictlyEKR_iff (e : G ≃g H) {r : ℕ} : G.IsStrictlyEKR r ↔ H.IsStrictlyEKR r :=
  ⟨isStrictlyEKR_of_iso e, isStrictlyEKR_of_iso e.symm⟩

end GraphEKRIso

/-! ### 3. Base Uniformities, `5 ≤ G.indepNum` Strict `2`-EKR, and Edgeless Graphs (`⊥`) -/

section BaseCasesAndEdgeless
variable {V : Type*} [Fintype V]

/-- On an empty vertex type `[IsEmpty V]`, `G` is never `r`-EKR for any `r : ℕ`. -/
theorem not_isEKR_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (r : ℕ) : ¬ G.IsEKR r :=
  fun ⟨v, _⟩ ↦ IsEmpty.false v

/-- On an empty vertex type `[IsEmpty V]`, `G` is never strictly `r`-EKR for any `r : ℕ`. -/
theorem not_isStrictlyEKR_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (r : ℕ) :
    ¬ G.IsStrictlyEKR r := fun h ↦ G.not_isEKR_of_isEmpty r h.isEKR

/-- Every finite simple graph on a nonempty vertex set is strictly `0`-EKR. -/
theorem isStrictlyEKR_zero [Nonempty V] (G : SimpleGraph V) : G.IsStrictlyEKR 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro 𝒜 h𝒜 _
  have h𝒜_empty : 𝒜 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
    have hA0 : A = ∅ := Finset.mem_singleton.mp (G.indepSetsOfCard_zero ▸ h𝒜.1 hA)
    subst hA0; exact h𝒜.2 ⟨∅, hA, rfl⟩ ⟨∅, hA, rfl⟩ (by simp)
  exact ⟨v₀, h𝒜_empty.trans (G.indepStar_zero v₀).symm⟩

/-- Every finite simple graph on a nonempty vertex set is `0`-EKR. -/
theorem isEKR_zero [Nonempty V] (G : SimpleGraph V) : G.IsEKR 0 := G.isStrictlyEKR_zero.isEKR

/-- Every finite simple graph on a nonempty vertex set is strictly `1`-EKR. -/
theorem isStrictlyEKR_one [Nonempty V] (G : SimpleGraph V) : G.IsStrictlyEKR 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro 𝒜 h𝒜 hmax
  have hcard_pos : 1 ≤ 𝒜.card := by
    simpa [indepStar_one] using hmax (G.indepStar 1 v₀) (G.isIntersectingIndepFamily_indepStar 1 v₀)
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h𝒜.sized hA)
  refine ⟨v, (G.indepStar_one v).symm ▸ Finset.eq_singleton_iff_unique_mem.mpr ⟨hA, fun B hB ↦ ?_⟩⟩
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (h𝒜.sized hB)
  obtain ⟨x, hxv, hxw⟩ := Set.not_disjoint_iff.mp (h𝒜.2 ⟨{v}, hA, rfl⟩ ⟨{w}, hB, rfl⟩)
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hxv hxw; rw [hxw.symm.trans hxv]

/-- Every finite simple graph on a nonempty vertex set is `1`-EKR. -/
theorem isEKR_one [Nonempty V] (G : SimpleGraph V) : G.IsEKR 1 := G.isStrictlyEKR_one.isEKR

/-- **Strict `2`-EKR under `5 ≤ G.indepNum`**: every finite simple graph `G` with independence
number at least `5` is strictly `2`-EKR. -/
theorem isStrictlyEKR_two_of_five_le_indepNum {G : SimpleGraph V} (h : 5 ≤ G.indepNum) :
    G.IsStrictlyEKR 2 := by
  classical
  obtain ⟨Smax, hSmax⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (h.trans_eq hSmax.card_eq.symm)
  have hS_ind : G.IsIndepSet (S : Set V) := hSmax.isIndepSet.mono (Finset.coe_subset.mpr hS_sub)
  have hn : 2 * 2 < Fintype.card V := by have := S.card_le_univ; omega
  obtain ⟨v₀, hv₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hstar_ge : 4 ≤ (G.indepStar 2 v₀).card := by
    have herase_card : (S.erase v₀).card = 4 := by rw [Finset.card_erase_of_mem hv₀S, hS_card]
    rw [← herase_card]
    refine Finset.card_le_card_of_injOn (fun u ↦ {v₀, u}) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ _ heq ↦ ?_)
    · have hu_ne : u ≠ v₀ := Finset.ne_of_mem_erase hu
      have huS : u ∈ S := Finset.mem_of_mem_erase hu
      rw [Finset.mem_coe, mem_indepStar_iff, isNIndepSet_iff]
      refine ⟨⟨hS_ind.mono fun x hx ↦ ?_, Finset.card_pair hu_ne.symm⟩,
        Finset.mem_insert_self _ _⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · dsimp only at heq
      have hmem : u₁ ∈ ({v₀, u₂} : Finset V) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left
        (Finset.ne_of_mem_erase hu₁))
  intro 𝒜 h𝒜 hmax
  have h𝒜_ge : 4 ≤ 𝒜.card :=
    hstar_ge.trans (hmax (G.indepStar 2 v₀) (G.isIntersectingIndepFamily_indepStar 2 v₀))
  have hhm_lt : (Fintype.card V - 1).choose (2 - 1) -
      (Fintype.card V - 2 - 1).choose (2 - 1) + 1 < 𝒜.card := by
    simp only [Nat.reduceSub, Nat.choose_one_right]; omega
  obtain ⟨v, hv⟩ := Set.isStarFamily_iff.mp (Finset.isStarFamily_of_hiltonMilner_lt_card
    (by omega) hn h𝒜.sized (isIntersectingIndepFamily_iff.mp h𝒜).2 hhm_lt)
  have hsub : 𝒜 ⊆ G.indepStar 2 v := fun A hA ↦
    mem_indepStar_iff.mpr ⟨mem_indepSetsOfCard_iff.mp (h𝒜.1 hA), hv hA⟩
  exact ⟨v, Finset.eq_of_subset_of_card_le hsub
    (hmax (G.indepStar 2 v) (G.isIntersectingIndepFamily_indepStar 2 v))⟩

/-- Every finite simple graph `G` with `5 ≤ G.indepNum` is `2`-EKR. -/
theorem isEKR_two_of_five_le_indepNum {G : SimpleGraph V} (h : 5 ≤ G.indepNum) : G.IsEKR 2 :=
  (isStrictlyEKR_two_of_five_le_indepNum h).isEKR

/-- **Classical Erdős–Ko–Rado on edgeless graphs (`⊥`)**: for `[Nonempty V]` and
`2 * r ≤ Fintype.card V`, `(⊥ : SimpleGraph V)` is `r`-EKR. -/
theorem isEKR_bot [Nonempty V] {r : ℕ} (h2r : 2 * r ≤ Fintype.card V) :
    (⊥ : SimpleGraph V).IsEKR r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr; · exact isEKR_zero ⊥
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨v₀, fun 𝒜 h𝒜 ↦ ?_⟩
  rw [indepStar_bot, PaperLib.Finset.card_starFamily v₀ hr]
  exact PaperLib.Finset.card_le_choose_pred_of_sized_intersecting hr h2r h𝒜.sized
    (isIntersectingIndepFamily_iff.mp h𝒜).2

/-- **Hilton–Milner strictness on edgeless graphs (`⊥`)**: for `2 * r < Fintype.card V`,
`(⊥ : SimpleGraph V)` is strictly `r`-EKR. -/
theorem isStrictlyEKR_bot {r : ℕ} (h2r : 2 * r < Fintype.card V) :
    (⊥ : SimpleGraph V).IsStrictlyEKR r := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases r with _ | _ | r'; · exact isStrictlyEKR_zero ⊥
  · exact isStrictlyEKR_one ⊥
  · classical
    set r := r' + 2; have hr1 : 1 ≤ r := by omega
    obtain ⟨v₀⟩ := hne; intro 𝒜 h𝒜 hmax
    have h𝒜_ge : (Fintype.card V - 1).choose (r - 1) ≤ 𝒜.card := by
      have hle := hmax ((⊥ : SimpleGraph V).indepStar r v₀)
        (isIntersectingIndepFamily_indepStar ⊥ r v₀)
      rwa [indepStar_bot, PaperLib.Finset.card_starFamily v₀ hr1] at hle
    have hch_ge : r ≤ (Fintype.card V - r - 1).choose (r - 1) := by
      have hmono := Nat.choose_le_choose (r - 1) (by omega : r ≤ Fintype.card V - r - 1)
      have hrch : r.choose (r - 1) = r := by
        rw [← Nat.choose_symm (by omega : r - 1 ≤ r), show r - (r - 1) = 1 by omega,
          Nat.choose_one_right]
      omega
    have hch_le : (Fintype.card V - r - 1).choose (r - 1) ≤ (Fintype.card V - 1).choose (r - 1) :=
      Nat.choose_le_choose (r - 1) (by omega)
    obtain ⟨v, hv⟩ := Set.isStarFamily_iff.mp (Finset.isStarFamily_of_hiltonMilner_lt_card
      hr1 h2r h𝒜.sized (isIntersectingIndepFamily_iff.mp h𝒜).2 (by omega))
    have hsub : 𝒜 ⊆ (⊥ : SimpleGraph V).indepStar r v := fun A hA ↦
      mem_indepStar_iff.mpr ⟨mem_indepSetsOfCard_iff.mp (h𝒜.1 hA), hv hA⟩
    exact ⟨v, Finset.eq_of_subset_of_card_le hsub
      (hmax ((⊥ : SimpleGraph V).indepStar r v) (isIntersectingIndepFamily_indepStar ⊥ r v))⟩

end BaseCasesAndEdgeless

/-! ### 4. Escape Paths and the Estrugo–Pastine Star Monotonicity Theorem -/

section EscapePathDefs
variable {V : Type*} {G : SimpleGraph V} {v p : V}

/-- An **escape path** in a simple graph `G` from `v` to `p` is a simple path `w : G.Walk v p`
whose endpoint `p` is a pendant vertex (`∃! u, G.Adj p u`) and whose interior vertices
`w.getVert i` prior to the support vertex of `p` (`1 ≤ i` and `i + 2 ≤ w.length`) satisfy
`Set.ncard (G.neighborSet (w.getVert i)) = 2`. -/
structure Walk.IsEscapePath (w : G.Walk v p) : Prop where
  /-- The underlying walk `w` is a simple path. -/
  isPath : w.IsPath
  /-- The terminal vertex `p` has a unique neighbor in `G`. -/
  pendant_end : ∃! u : V, G.Adj p u
  /-- Every interior vertex `w.getVert i` with `1 ≤ i` and `i + 2 ≤ w.length` has neighborhood
  cardinality `2` in `G`. -/
  interior_deg_two : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ w.length →
    Set.ncard (G.neighborSet (w.getVert i)) = 2

/-- Explicit conjunction characterization of `SimpleGraph.Walk.IsEscapePath`. -/
theorem Walk.isEscapePath_iff {w : G.Walk v p} :
    w.IsEscapePath ↔ w.IsPath ∧ (∃! u : V, G.Adj p u) ∧
      ∀ i : ℕ, 1 ≤ i → i + 2 ≤ w.length → Set.ncard (G.neighborSet (w.getVert i)) = 2 :=
  ⟨fun h ↦ ⟨h.isPath, h.pendant_end, h.interior_deg_two⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Any single edge `h : G.Adj v p` ending at a pendant vertex `p` (`∃! u, G.Adj p u`) forms a
length-`1` escape path `Walk.cons h Walk.nil`. -/
theorem Walk.IsEscapePath.cons_nil (h : G.Adj v p) (hp : ∃! u : V, G.Adj p u) :
    (Walk.cons h Walk.nil).IsEscapePath := by
  refine ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]), hp, fun i hi₁ hi₂ ↦ ?_⟩
  simp only [Walk.length_cons, Walk.length_nil, zero_add] at hi₂; omega

end EscapePathDefs

section EstrugoPastine

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : Set.ncard (G.neighborSet x) = G.degree x := by
  have h := (congrArg Set.ncard (G.coe_neighborFinset x)).symm
  rwa [Set.ncard_coe_finset, G.card_neighborFinset_eq_degree] at h

/-- On a finite simple graph with decidable adjacency, `w.IsEscapePath` is equivalent to `w.IsPath`,
`G.degree p = 1`, and `G.degree (w.getVert i) = 2` for all `1 ≤ i` with `i + 2 ≤ w.length`. -/
theorem Walk.isEscapePath_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v p : V} {w : G.Walk v p} :
    w.IsEscapePath ↔ w.IsPath ∧ G.degree p = 1 ∧
      ∀ i : ℕ, 1 ≤ i → i + 2 ≤ w.length → G.degree (w.getVert i) = 2 := by
  rw [Walk.isEscapePath_iff, G.degree_eq_one_iff_existsUnique_adj]
  simp_rw [ncard_neighborSet_eq_degree]

private lemma getVert_eq_iff_of_isPath {V : Type*} {G : SimpleGraph V} {v p : V} {w : G.Walk v p}
    (hw : w.IsPath) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    w.getVert i = w.getVert j ↔ i = j :=
  ⟨fun h ↦ hw.getVert_injOn hi hj h, fun h ↦ h ▸ rfl⟩

private lemma getVert_one_notMem_of_mem_indepStar {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v p : V} {w : G.Walk v p} (hk : 1 ≤ w.length) {r : ℕ} {I : Finset V}
    (hI : I ∈ G.indepStar r v) : w.getVert 1 ∉ I := by
  intro hu1
  obtain ⟨⟨hI_ind, _⟩, hvI⟩ := mem_indepStar_iff.mp hI
  have hadj01 : G.Adj v (w.getVert 1) := by
    simpa [w.getVert_zero] using w.adj_getVert_succ (i := 0) (by omega)
  exact hI_ind hvI hu1 hadj01.ne hadj01

private lemma neighborSet_interior_eq_pair {V : Type*} [Finite V] {G : SimpleGraph V} {v p : V}
    {w : G.Walk v p} (hw : w.IsEscapePath) {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ w.length - 1)
    (hk : 1 ≤ w.length) :
    G.neighborSet (w.getVert (j - 1)) = {w.getVert (j - 2), w.getVert j} := by
  have hadj_prev : G.Adj (w.getVert (j - 1)) (w.getVert (j - 2)) := by
    have h := w.adj_getVert_succ (i := j - 2) (by omega)
    rw [show j - 2 + 1 = j - 1 by omega] at h; exact h.symm
  have hadj_next : G.Adj (w.getVert (j - 1)) (w.getVert j) := by
    have h := w.adj_getVert_succ (i := j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at h
  have hsub : ({w.getVert (j - 2), w.getVert j} : Set V) ⊆ G.neighborSet (w.getVert (j - 1)) :=
    fun y hy ↦ (Set.mem_insert_iff.mp hy).elim (fun h ↦ h ▸ hadj_prev)
      (fun h ↦ Set.mem_singleton_iff.mp h ▸ hadj_next)
  have hne : w.getVert (j - 2) ≠ w.getVert j := fun heq ↦ by
    have := (getVert_eq_iff_of_isPath hw.isPath (by omega) (by omega)).mp heq; omega
  have hncard_pair := Set.ncard_pair hne
  have hncard_nbh := hw.interior_deg_two (j - 1) (by omega) (by omega)
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm

section EscapeInjHelpers
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v p : V}

private noncomputable def escapeVertSet (w : G.Walk v p) : Finset V :=
  (Finset.Icc 0 w.length).image w.getVert

private noncomputable def escapeShiftInt (w : G.Walk v p) (I : Finset V) : Finset V :=
  ((Finset.Icc 2 (w.length - 1)).filter (fun j ↦ w.getVert j ∈ I)).image (fun j ↦ w.getVert (j - 1))

private noncomputable def escapeInj (w : G.Walk v p) (I : Finset V) : Finset V :=
  if p ∈ I then I else (I \ escapeVertSet w) ∪ insert p (escapeShiftInt w I)

private lemma escapeShiftInt_subset (w : G.Walk v p) (I : Finset V) :
    insert p (escapeShiftInt w I) ⊆ escapeVertSet w := fun x hx ↦
  (Finset.mem_insert.mp hx).elim
    (fun h ↦ Finset.mem_image.mpr ⟨w.length, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩,
      w.getVert_length.trans h.symm⟩)
    fun hxS ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxS
      have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩

private lemma mem_escapeBranch_getVert_iff {w : G.Walk v p} (hw : w.IsPath) (I : Finset V)
    {idx : ℕ} (hidx : idx < w.length) :
    w.getVert idx ∈ (I \ escapeVertSet w) ∪ insert p (escapeShiftInt w I) ↔
      1 ≤ idx ∧ idx + 2 ≤ w.length ∧ w.getVert (idx + 1) ∈ I := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hi1, hi2, hiI⟩ ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨idx + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hiI⟩, rfl⟩))⟩
  rcases Finset.mem_union.mp hmem with hsdiff | hins
  · exact ((Finset.mem_sdiff.mp hsdiff).2 (Finset.mem_image.mpr
      ⟨idx, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hidx.le⟩, rfl⟩)).elim
  · rcases Finset.mem_insert.mp hins with hidx_p | hidx_S
    · have := (getVert_eq_iff_of_isPath hw hidx.le le_rfl).mp (hidx_p.trans w.getVert_length.symm)
      omega
    · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hidx_S
      obtain ⟨hmIcc, humI⟩ := Finset.mem_filter.mp hm
      have hm_bounds := Finset.mem_Icc.mp hmIcc
      have hidx_eq := (getVert_eq_iff_of_isPath hw (by omega) hidx.le).mp hm_eq
      obtain rfl : m = idx + 1 := by omega
      exact ⟨by omega, by omega, humI⟩

private lemma escapeInj_mem_indepStar [Fintype V] {w : G.Walk v p} (hw : w.IsEscapePath)
    (hk : 1 ≤ w.length) {r : ℕ} {I : Finset V} (hI : I ∈ G.indepStar r v) :
    escapeInj w I ∈ G.indepStar r p := by
  obtain ⟨⟨hI_ind, hI_card⟩, hvI⟩ := mem_indepStar_iff.mp hI
  by_cases hpI : p ∈ I
  · simp [escapeInj, hpI, mem_indepStar_iff, isNIndepSet_iff, hI_ind, hI_card]
  · simp only [escapeInj, hpI, ↓reduceIte]
    set P := escapeVertSet w
    set J := (Finset.Icc 2 (w.length - 1)).filter (fun j ↦ w.getVert j ∈ I)
    set S := escapeShiftInt w I
    have hu1_notMem := getVert_one_notMem_of_mem_indepStar hk hI
    have hp_notMem_S : p ∉ S := fun hpS ↦ by
      obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp hpS
      have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have := (getVert_eq_iff_of_isPath hw.isPath (by omega) le_rfl).mp
        (hjp.trans w.getVert_length.symm); omega
    have hS_card : S.card = J.card := Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
      have := (getVert_eq_iff_of_isPath hw.isPath (by omega) (by omega)).mp heq; omega
    have hIP_eq : I ∩ P = insert v (J.image w.getVert) := by
      ext x; simp only [Finset.mem_inter, P, escapeVertSet, Finset.mem_image, Finset.mem_Icc,
        zero_le, true_and, Finset.mem_insert, J, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨hxI, j, hjk, rfl⟩
        rcases eq_or_ne j 0 with rfl | hj0; · exact Or.inl w.getVert_zero
        rcases eq_or_ne j 1 with rfl | hj1; · exact (hu1_notMem hxI).elim
        rcases eq_or_ne j w.length with rfl | hjk'; · exact (hpI (w.getVert_length ▸ hxI)).elim
        exact Or.inr ⟨j, ⟨⟨by omega, by omega⟩, hxI⟩, rfl⟩
      · rintro (rfl | ⟨j, ⟨⟨hj2, hjk⟩, hxj⟩, rfl⟩)
        · exact ⟨hvI, 0, Nat.zero_le _, w.getVert_zero⟩
        · exact ⟨hxj, j, by omega, rfl⟩
    have hv_notMem_Jimg : v ∉ J.image w.getVert := fun hvJ ↦ by
      obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp hvJ
      have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have := (getVert_eq_iff_of_isPath hw.isPath (by omega) (Nat.zero_le _)).mp
        (hjv.trans w.getVert_zero.symm); omega
    have hJimg_card : (J.image w.getVert).card = J.card :=
      Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
        exact (getVert_eq_iff_of_isPath hw.isPath (by omega) (by omega)).mp heq
    have hcard_eq : ((I \ P) ∪ insert p S).card = r := by
      have hdisj : Disjoint (I \ P) (insert p S) := Finset.disjoint_left.mpr fun _ hx hxp ↦
        (Finset.mem_sdiff.mp hx).2 (escapeShiftInt_subset w I hxp)
      have hpart := Finset.card_sdiff_add_card_inter I P
      rw [hIP_eq, Finset.card_insert_of_notMem hv_notMem_Jimg, hJimg_card] at hpart
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_notMem_S, hS_card]
      omega
    have hnot_adj_new : ∀ z ∈ insert p S, ∀ y ∈ (I \ P) ∪ insert p S, ¬ G.Adj z y := by
      intro z hz y hy hadj
      rcases Finset.mem_insert.mp hz with hzp | hzS
      · rw [hzp] at hadj; obtain ⟨u_pen, _, hu_uniq⟩ := hw.pendant_end
        have hadj_km1 : G.Adj p (w.getVert (w.length - 1)) := by
          have h := w.adj_getVert_succ (i := w.length - 1) (by omega)
          rw [show w.length - 1 + 1 = w.length by omega, w.getVert_length] at h; exact h.symm
        have hy_eq : y = w.getVert (w.length - 1) :=
          (hu_uniq y hadj).trans (hu_uniq _ hadj_km1).symm
        rw [hy_eq, mem_escapeBranch_getVert_iff hw.isPath I (by omega)] at hy; omega
      · obtain ⟨j, hj, hzj⟩ := Finset.mem_image.mp hzS; rw [← hzj] at hadj
        obtain ⟨hjIcc, hujI⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj2, hjk⟩ := Finset.mem_Icc.mp hjIcc
        have hy_mem : y ∈ ({w.getVert (j - 2), w.getVert j} : Set V) := by
          rwa [← neighborSet_interior_eq_pair hw hj2 hjk hk, mem_neighborSet]
        rcases Set.mem_insert_iff.mp hy_mem with hy_prev | hy_next
        · rw [hy_prev, mem_escapeBranch_getVert_iff hw.isPath I (by omega)] at hy
          have hprevI : w.getVert (j - 1) ∈ I := by
            simpa [show j - 2 + 1 = j - 1 by omega] using hy.2.2
          have hadj_step : G.Adj (w.getVert (j - 1)) (w.getVert j) := by
            have h := w.adj_getVert_succ (i := j - 1) (by omega)
            rwa [show j - 1 + 1 = j by omega] at h
          exact hI_ind hprevI hujI hadj_step.ne hadj_step
        · rw [Set.mem_singleton_iff.mp hy_next,
            mem_escapeBranch_getVert_iff hw.isPath I (by omega)] at hy
          have hadj_step : G.Adj (w.getVert j) (w.getVert (j + 1)) := w.adj_getVert_succ (by omega)
          exact hI_ind hujI hy.2.2 hadj_step.ne hadj_step
    rw [mem_indepStar_iff, isNIndepSet_iff]
    refine ⟨⟨fun x hx y hy hne hadj ↦ ?_, hcard_eq⟩,
      Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    rw [Finset.mem_coe] at hx hy
    rcases Finset.mem_union.mp hx with hx_out | hx_in
    · rcases Finset.mem_union.mp hy with hy_out | hy_in
      · exact hI_ind (Finset.mem_sdiff.mp hx_out).1 (Finset.mem_sdiff.mp hy_out).1 hne hadj
      · exact hnot_adj_new y hy_in x hx hadj.symm
    · exact hnot_adj_new x hx_in y hy hadj

private lemma escapeInj_injOn [Fintype V] {w : G.Walk v p} (hw : w.IsEscapePath)
    (hk : 1 ≤ w.length) (r : ℕ) : Set.InjOn (escapeInj w) (G.indepStar r v : Set (Finset V)) := by
  have hv_mem_iff : ∀ {I : Finset V}, I ∈ G.indepStar r v → (v ∈ escapeInj w I ↔ p ∈ I) := by
    intro I hI; have hvI : v ∈ I := (mem_indepStar_iff.mp hI).2
    by_cases hpI : p ∈ I; · simp [escapeInj, hpI, hvI]
    simp only [escapeInj, hpI, ↓reduceIte, iff_false]; intro hv_mem
    have h0 : w.getVert 0 ∈ (I \ escapeVertSet w) ∪ insert p (escapeShiftInt w I) := by
      rwa [w.getVert_zero]
    have := (mem_escapeBranch_getVert_iff hw.isPath I (by omega)).mp h0; omega
  intro I₁ hI₁ I₂ hI₂ heq; rw [Finset.mem_coe] at hI₁ hI₂
  have hp_iff : p ∈ I₁ ↔ p ∈ I₂ := by rw [← hv_mem_iff hI₁, heq, hv_mem_iff hI₂]
  by_cases hp₁ : p ∈ I₁; · simpa [escapeInj, hp₁, hp_iff.mp hp₁] using heq
  have hp₂ : p ∉ I₂ := fun h ↦ hp₁ (hp_iff.mpr h)
  have heq' : (I₁ \ escapeVertSet w) ∪ insert p (escapeShiftInt w I₁) =
      (I₂ \ escapeVertSet w) ∪ insert p (escapeShiftInt w I₂) := by
    simpa [escapeInj, hp₁, hp₂] using heq
  ext z; by_cases hzP : z ∈ escapeVertSet w
  · obtain ⟨m, hmIcc, rfl⟩ := Finset.mem_image.mp hzP
    have hmk : m ≤ w.length := (Finset.mem_Icc.mp hmIcc).2
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [w.getVert_zero]
      exact iff_of_true (mem_indepStar_iff.mp hI₁).2 (mem_indepStar_iff.mp hI₂).2
    rcases eq_or_ne m 1 with rfl | hm1
    · exact iff_of_false (getVert_one_notMem_of_mem_indepStar hk hI₁)
        (getVert_one_notMem_of_mem_indepStar hk hI₂)
    rcases eq_or_ne m w.length with rfl | hmk'; · rw [w.getVert_length]; exact iff_of_false hp₁ hp₂
    have hrec : ∀ I : Finset V, w.getVert m ∈ I ↔
        w.getVert (m - 1) ∈ (I \ escapeVertSet w) ∪ insert p (escapeShiftInt w I) := fun I ↦ by
      rw [mem_escapeBranch_getVert_iff hw.isPath I (by omega), show m - 1 + 1 = m by omega]
      exact ⟨fun hmI ↦ ⟨by omega, by omega, hmI⟩, fun ⟨_, _, hmI⟩ ↦ hmI⟩
    rw [hrec I₁, heq', ← hrec I₂]
  · have hout : ∀ I : Finset V,
        z ∈ I ↔ z ∈ (I \ escapeVertSet w) ∪ insert p (escapeShiftInt w I) := fun I ↦
      ⟨fun hzI ↦ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzI, hzP⟩), fun hmem ↦
        (Finset.mem_union.mp hmem).elim (fun h ↦ (Finset.mem_sdiff.mp h).1)
          fun h ↦ (hzP (escapeShiftInt_subset w I h)).elim⟩
    rw [hout I₁, heq', ← hout I₂]

end EscapeInjHelpers

/-- **Estrugo–Pastine Theorem**: if `w : G.Walk v p` is an escape path in a finite simple graph `G`
from `v` to a pendant vertex `p`, then `(G.indepStar r v).card ≤ (G.indepStar r p).card` for every
`r : ℕ`. -/
theorem Walk.IsEscapePath.card_indepStar_le {V : Type*} [Fintype V] {G : SimpleGraph V} {v p : V}
    {w : G.Walk v p} (hw : w.IsEscapePath) (r : ℕ) :
    (G.indepStar r v).card ≤ (G.indepStar r p).card := by
  rcases Nat.eq_zero_or_pos w.length with hlen | hk
  · have hvp : v = p := by have h := w.getVert_length; rwa [hlen, w.getVert_zero] at h
    subst hvp; exact le_rfl
  · classical
    exact Finset.card_le_card_of_injOn (escapeInj w)
      (fun _I hI ↦ Finset.mem_coe.mpr (escapeInj_mem_indepStar hw hk hI))
      (escapeInj_injOn hw hk r)

/-- **Adjacent pendant star dominance**: if `v` is adjacent to a pendant vertex `p`
(`∃! u, G.Adj p u`), then `(G.indepStar r v).card ≤ (G.indepStar r p).card` for every `r : ℕ`. -/
theorem card_indepStar_le_of_adj_unique_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {v p : V}
    (hadj : G.Adj v p) (hp : ∃! u : V, G.Adj p u) (r : ℕ) :
    (G.indepStar r v).card ≤ (G.indepStar r p).card :=
  (Walk.IsEscapePath.cons_nil hadj hp).card_indepStar_le r

end EstrugoPastine

/-! ### 5. Concrete Witnesses and Sharpness Counterexamples -/

section ConcreteWitnesses

/-- Positive middle-slice witness: the edgeless graph `(⊥ : SimpleGraph (Fin 4))` is `2`-EKR. -/
theorem isEKR_bot_fin_four_two : (⊥ : SimpleGraph (Fin 4)).IsEKR 2 := isEKR_bot (by decide)

/-- **Sharpness of `2 * r < Fintype.card V` and `5 ≤ G.indepNum`**: `(⊥ : SimpleGraph (Fin 4))` is
not strictly `2`-EKR because `{{0, 1}, {1, 2}, {0, 2}}` attains the maximum size `3`. -/
theorem not_isStrictlyEKR_bot_fin_four_two : ¬ (⊥ : SimpleGraph (Fin 4)).IsStrictlyEKR 2 := by
  intro hstrict
  obtain ⟨_, hsz, hint, hcard, _, hno_star⟩ :=
    PaperLib.Finset.exists_nontrivial_non_star_sized_intersecting_fin_four
  set 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {0, 2}}
  have h𝒜 : (⊥ : SimpleGraph (Fin 4)).IsIntersectingIndepFamily 2 𝒜 := by
    rw [isIntersectingIndepFamily_iff, indepSetsOfCard_bot]
    exact ⟨fun A hA ↦ Finset.mem_powersetCard_univ.mpr (hsz hA), hint⟩
  have hmax : ∀ ℬ : Finset (Finset (Fin 4)),
      (⊥ : SimpleGraph (Fin 4)).IsIntersectingIndepFamily 2 ℬ → ℬ.card ≤ 𝒜.card := fun ℬ hℬ ↦ by
    rw [hcard]
    exact PaperLib.Finset.card_le_choose_pred_of_sized_intersecting
      (by omega) (by decide) hℬ.sized (isIntersectingIndepFamily_iff.mp hℬ).2
  obtain ⟨v, hv⟩ := hstrict 𝒜 h𝒜 hmax
  rw [indepStar_bot] at hv; exact hno_star v hv

/-- **Sharpness of `2 * r ≤ Fintype.card V`**: `(⊥ : SimpleGraph (Fin 3))` is not `2`-EKR because
`Finset.univ.powersetCard 2` is intersecting of size `3 > 2`. -/
theorem not_isEKR_bot_fin_three_two : ¬ (⊥ : SimpleGraph (Fin 3)).IsEKR 2 := by
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hint, hlt⟩ := PaperLib.Finset.exists_nontrivial_threshold_sharpness_fin_three
  set 𝒜 : Finset (Finset (Fin 3)) := Finset.univ.powersetCard 2
  have h𝒜 : (⊥ : SimpleGraph (Fin 3)).IsIntersectingIndepFamily 2 𝒜 := by
    rw [isIntersectingIndepFamily_iff, indepSetsOfCard_bot]; exact ⟨Finset.Subset.refl _, hint⟩
  have hle := hv 𝒜 h𝒜
  rw [indepStar_bot, PaperLib.Finset.card_starFamily v (by omega)] at hle; omega

/-- **Sharpness of `[Nonempty V]`**: `(⊥ : SimpleGraph (Fin 0))` is not `0`-EKR. -/
theorem not_isEKR_bot_fin_zero_zero : ¬ (⊥ : SimpleGraph (Fin 0)).IsEKR 0 :=
  not_isEKR_of_isEmpty ⊥ 0

/-- **Connected non-edgeless strict `2`-EKR witness**: `pathGraph 9` is connected, non-edgeless,
has `5 ≤ (pathGraph 9).indepNum`, and is strictly `2`-EKR. -/
theorem isStrictlyEKR_pathGraph_nine_two :
    (pathGraph 9).Connected ∧ (pathGraph 9 : SimpleGraph (Fin 9)) ≠ ⊥ ∧
      5 ≤ (pathGraph 9).indepNum ∧ (pathGraph 9).IsStrictlyEKR 2 := by
  have hne_bot : (pathGraph 9 : SimpleGraph (Fin 9)) ≠ ⊥ := fun h ↦ by
    have hadj : (pathGraph 9).Adj 0 1 := by simp [pathGraph_adj]
    rw [h] at hadj; exact hadj
  let S : Finset (Fin 9) := {0, 2, 4, 6, 8}
  have hS_pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (pathGraph 9).Adj x y := by decide
  have hS_ind : (pathGraph 9).IsIndepSet (S : Set (Fin 9)) :=
    fun _ hx _ hy hne ↦ hS_pair _ hx _ hy hne
  have hindep : 5 ≤ (pathGraph 9).indepNum := by
    have hle := hS_ind.card_le_indepNum; have hcard : S.card = 5 := by decide
    omega
  exact ⟨connected_pathGraph_add_one 8, hne_bot, hindep,
    isStrictlyEKR_two_of_five_le_indepNum hindep⟩

/-- **Concrete length-`3` escape-path witness on `pathGraph 5`**: the walk `1 - 2 - 3 - 4` of
length `3` from `1` to the leaf `4` is an escape path in `pathGraph 5` with strict star inequality
`((pathGraph 5).indepStar 2 1).card < ((pathGraph 5).indepStar 2 4).card` (`2 < 3`), and closed-
neighborhood star deletion evaluates cleanly at `1`. -/
theorem exists_isEscapePath_pathGraph_five_card_indepStar_lt :
    ∃ w : (pathGraph 5).Walk 1 4, w.length = 3 ∧ w.IsEscapePath ∧
      ((pathGraph 5).indepStar 2 1).card = 2 ∧ ((pathGraph 5).indepStar 2 4).card = 3 ∧
      ((pathGraph 5).indepStar 2 1).card < ((pathGraph 5).indepStar 2 4).card := by
  have h12 : (pathGraph 5).Adj 1 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 5).Adj 2 3 := by simp [pathGraph_adj]
  have h34 : (pathGraph 5).Adj 3 4 := by simp [pathGraph_adj]
  let w : (pathGraph 5).Walk 1 4 := Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil))
  have hw_nodup : w.support.Nodup := by change ([1, 2, 3, 4] : List (Fin 5)).Nodup; decide
  have hw_esc : w.IsEscapePath := by
    rw [Walk.isEscapePath_iff_degree]
    refine ⟨Walk.IsPath.mk' hw_nodup, by decide, fun i hi₁ hi₂ ↦ ?_⟩
    change i + 2 ≤ 3 at hi₂; obtain rfl : i = 1 := by omega
    change (pathGraph 5).degree 2 = 2; decide
  have hcard1 : ((pathGraph 5).indepStar 2 1).card = 2 := by
    rw [indepStar_eq_filter_indepSetFinset]; decide
  have hcard4 : ((pathGraph 5).indepStar 2 4).card = 3 := by
    rw [indepStar_eq_filter_indepSetFinset]; decide
  exact ⟨w, rfl, hw_esc, hcard1, hcard4, by omega⟩

end ConcreteWitnesses

end SimpleGraph

end
