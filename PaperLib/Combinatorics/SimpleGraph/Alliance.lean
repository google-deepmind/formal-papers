module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Defensive and Offensive Alliances in Simple Graphs

Textbook theory of defensive, offensive, and global `r`-alliances in simple graphs under standard
Lean axioms, introduced by Kristiansen, Hedetniemi, and Hedetniemi (2004) and generalized to
integer shifts by Sigarreta, Bermudo, and Fernau (2009) and Fernau, Rodríguez, and Sigarreta
(2009).

A vertex `v` of a simple graph `G` is *protected* in a subset `S` if `v ∈ S` and the number of its
neighbors outside `S` is at most one more than the number of its neighbors inside `S`, i.e.,
`|N_G(v) \ S| ≤ |N_G(v) ∩ S| + 1`. A nonempty set `S` is a *defensive alliance* if every vertex of
`S` is protected in `S`.

## Main definitions

* `PaperLib.SimpleGraph.IsProtectedIn`: vertex protection `v ∈ S` with
  `(G.neighborSet v \ S).encard ≤ (G.neighborSet v ∩ S).encard + 1`.
* `PaperLib.SimpleGraph.IsDefensiveAlliance`: nonempty vertex sets whose members are all protected.
* `PaperLib.SimpleGraph.IsDefensiveRAlliance`, `PaperLib.SimpleGraph.IsGlobalDefensiveRAlliance`:
  defensive `r`-alliances (`r : ℤ`) and global (dominating) defensive `r`-alliances on finite
  graphs.
* `PaperLib.SimpleGraph.IsOffensiveRAlliance`, `PaperLib.SimpleGraph.IsOffensiveAlliance`,
  `PaperLib.SimpleGraph.IsGlobalOffensiveRAlliance`: offensive `r`-alliances, offensive alliances
  (`r = 1`), and global offensive `r`-alliances on finite graphs.

## Main results

* `PaperLib.SimpleGraph.isProtectedIn_iff_ncard`,
  `PaperLib.SimpleGraph.isProtectedIn_iff_neighborSet_ncard_le`,
  `PaperLib.SimpleGraph.isProtectedIn_coe_iff_card_neighborFinset`,
  `PaperLib.SimpleGraph.isProtectedIn_coe_iff_degree_le`,
  `PaperLib.SimpleGraph.isDefensiveAlliance_iff_ncard`,
  `PaperLib.SimpleGraph.isDefensiveAlliance_coe_iff_card_neighborFinset`,
  `PaperLib.SimpleGraph.isDefensiveAlliance_coe_iff_degree_le`: open-neighborhood and degree
  characterizations.
* `PaperLib.SimpleGraph.IsDefensiveAlliance.degree_lt_two_mul_ncard`,
  `PaperLib.SimpleGraph.IsDefensiveAlliance.notMem_of_two_mul_le_degree`,
  `PaperLib.SimpleGraph.IsDefensiveAlliance.notMem_of_neighborSet_subset_compl`,
  `PaperLib.SimpleGraph.IsDefensiveAlliance.notMem_of_neighborSet_eq_pair`,
  `PaperLib.SimpleGraph.IsDefensiveAlliance.subset_of_neighborSet_partition`,
  `PaperLib.SimpleGraph.isProtectedIn_of_neighborSet_subset`: structural exclusion, parity-threshold
  forcing, and sufficient protection criteria.
* `PaperLib.SimpleGraph.Iso.isDefensiveAlliance_image_iff`,
  `PaperLib.SimpleGraph.Iso.isDefensiveRAlliance_image_iff`: graph isomorphism invariance.
* `PaperLib.SimpleGraph.isDefensiveRAlliance_neg_one_iff`: defensive `(-1)`-alliances coincide with
  defensive alliances.

## References

* P. Kristiansen, S. M. Hedetniemi, and S. T. Hedetniemi, *Alliances in graphs*, J. Combin. Math.
  Combin. Comput. 48 (2004), 157–177.
* J. M. Sigarreta, S. Bermudo, and H. Fernau, *On the complement graph and defensive k-alliances*,
  Discrete Appl. Math. 157 (2009), no. 8, 1687–1695, doi:10.1016/j.dam.2008.09.012.
* H. Fernau, J. A. Rodríguez, and J. M. Sigarreta, *Offensive r-alliances in graphs*, Discrete
  Appl. Math. 157 (2009), no. 1, 177–182, doi:10.1016/j.dam.2008.06.005.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DefensiveAlliance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma ncard_sdiff_add_ncard_inter [Finite V] (A B : Set V) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  have hd : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]

/-- A vertex `v` is *protected* in `S` for a simple graph `G` if `v ∈ S` and
`(G.neighborSet v \ S).encard ≤ (G.neighborSet v ∩ S).encard + 1`. -/
def IsProtectedIn (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  v ∈ S ∧ (G.neighborSet v \ S).encard ≤ (G.neighborSet v ∩ S).encard + 1

/-- Logical characterization of `IsProtectedIn` via `Set.encard`. -/
theorem isProtectedIn_iff (G : SimpleGraph V) (S : Set V) (v : V) :
    IsProtectedIn G S v ↔
      v ∈ S ∧ (G.neighborSet v \ S).encard ≤ (G.neighborSet v ∩ S).encard + 1 :=
  Iff.rfl

/-- Every protected vertex of `S` belongs to `S`. -/
theorem IsProtectedIn.mem {S : Set V} {v : V} (h : IsProtectedIn G S v) : v ∈ S :=
  h.1

/-- Every vertex is protected in `Set.univ`. -/
theorem isProtectedIn_univ (G : SimpleGraph V) (v : V) : IsProtectedIn G Set.univ v := by
  simp [IsProtectedIn]

/-- A nonempty vertex set `S` is a *defensive alliance* in `G` if every vertex in `S` is protected
in `S`. -/
def IsDefensiveAlliance (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, IsProtectedIn G S v

/-- Logical characterization of `IsDefensiveAlliance`. -/
theorem isDefensiveAlliance_iff (G : SimpleGraph V) (S : Set V) :
    IsDefensiveAlliance G S ↔ S.Nonempty ∧ ∀ v ∈ S, IsProtectedIn G S v :=
  Iff.rfl

/-- Every defensive alliance is nonempty. -/
theorem IsDefensiveAlliance.nonempty {S : Set V} (h : IsDefensiveAlliance G S) : S.Nonempty :=
  h.1

/-- Every member of a defensive alliance is protected in it. -/
theorem IsDefensiveAlliance.isProtectedIn {S : Set V} {v : V} (h : IsDefensiveAlliance G S)
    (hv : v ∈ S) : IsProtectedIn G S v :=
  h.2 v hv

/-- The empty set is never a defensive alliance. -/
@[simp]
theorem not_isDefensiveAlliance_empty (G : SimpleGraph V) : ¬ IsDefensiveAlliance G ∅ :=
  fun h ↦ Set.not_nonempty_empty h.1

/-- On any nonempty graph `G`, the entire vertex set `Set.univ` is a defensive alliance. -/
theorem isDefensiveAlliance_univ [Nonempty V] (G : SimpleGraph V) :
    IsDefensiveAlliance G Set.univ :=
  ⟨Set.univ_nonempty, fun v _ ↦ isProtectedIn_univ G v⟩

/-- In a graph `G`, an isolated vertex `{v}` forms a singleton defensive alliance. -/
theorem isDefensiveAlliance_singleton_of_neighborSet_eq_empty {v : V}
    (hv : G.neighborSet v = ∅) : IsDefensiveAlliance G {v} := by
  refine ⟨Set.singleton_nonempty v, fun u hu ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hu with rfl
  simp [IsProtectedIn, hv]

/-- In a graph `G`, a leaf `{v}` of degree at most `1` forms a singleton defensive alliance. -/
theorem isDefensiveAlliance_singleton_of_encard_le_one {v : V}
    (hv : (G.neighborSet v).encard ≤ 1) : IsDefensiveAlliance G {v} := by
  refine ⟨Set.singleton_nonempty v, fun u hu ↦ ?_⟩
  obtain rfl : u = v := Set.mem_singleton_iff.mp hu
  refine ⟨Set.mem_singleton u, ?_⟩
  calc (G.neighborSet u \ {u}).encard
      ≤ (G.neighborSet u).encard := Set.encard_le_encard Set.sdiff_subset
    _ ≤ 1 := hv
    _ ≤ (G.neighborSet u ∩ {u}).encard + 1 := le_add_self

/-- On a finite vertex type, `IsProtectedIn G S v` holds iff `v ∈ S` and
`(G.neighborSet v \ S).ncard ≤ (G.neighborSet v ∩ S).ncard + 1`. -/
theorem isProtectedIn_iff_ncard [Finite V] (G : SimpleGraph V) (S : Set V) (v : V) :
    IsProtectedIn G S v ↔
      v ∈ S ∧ (G.neighborSet v \ S).ncard ≤ (G.neighborSet v ∩ S).ncard + 1 := by
  rw [isProtectedIn_iff, ← (Set.toFinite (G.neighborSet v \ S)).cast_ncard_eq,
    ← (Set.toFinite (G.neighborSet v ∩ S)).cast_ncard_eq]
  norm_cast

/-- Total open-neighborhood cardinality form of `IsProtectedIn` on a finite vertex type:
`v ∈ S` and `(G.neighborSet v).ncard ≤ 2 * (G.neighborSet v ∩ S).ncard + 1`. -/
theorem isProtectedIn_iff_neighborSet_ncard_le [Finite V] (G : SimpleGraph V) (S : Set V)
    (v : V) :
    IsProtectedIn G S v ↔
      v ∈ S ∧ (G.neighborSet v).ncard ≤ 2 * (G.neighborSet v ∩ S).ncard + 1 := by
  have hpart := ncard_sdiff_add_ncard_inter (G.neighborSet v) S
  rw [isProtectedIn_iff_ncard]
  exact and_congr_right fun _ ↦ by omega

/-- On a finite vertex type, `IsDefensiveAlliance G S` holds iff `S` is nonempty and
`(G.neighborSet v \ S).ncard ≤ (G.neighborSet v ∩ S).ncard + 1` for every `v ∈ S`. -/
theorem isDefensiveAlliance_iff_ncard [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsDefensiveAlliance G S ↔
      S.Nonempty ∧ ∀ v ∈ S, (G.neighborSet v \ S).ncard ≤ (G.neighborSet v ∩ S).ncard + 1 :=
  and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ by
    rw [isProtectedIn_iff_ncard]; exact and_iff_right hv

/-- `Finset` open-neighborhood characterization of `IsProtectedIn G (S : Set V) v`. -/
theorem isProtectedIn_coe_iff_card_neighborFinset [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : V) [Fintype (G.neighborSet v)] :
    IsProtectedIn G (S : Set V) v ↔
      v ∈ S ∧ (G.neighborFinset v \ S).card ≤ (G.neighborFinset v ∩ S).card + 1 := by
  rw [isProtectedIn_iff]
  have hdiff : G.neighborSet v \ (S : Set V) = ((G.neighborFinset v \ S : Finset V) : Set V) := by
    rw [Finset.coe_sdiff, G.coe_neighborFinset]
  have hinter :
      G.neighborSet v ∩ (S : Set V) = ((G.neighborFinset v ∩ S : Finset V) : Set V) := by
    rw [Finset.coe_inter, G.coe_neighborFinset]
  rw [Finset.mem_coe, hdiff, hinter, Set.encard_coe_eq_coe_finsetCard,
    Set.encard_coe_eq_coe_finsetCard]
  norm_cast

/-- `Finset` degree characterization of `IsProtectedIn G (S : Set V) v`:
`v ∈ S` and `G.degree v ≤ 2 * (G.neighborFinset v ∩ S).card + 1`. -/
theorem isProtectedIn_coe_iff_degree_le [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (v : V) [Fintype (G.neighborSet v)] :
    IsProtectedIn G (S : Set V) v ↔
      v ∈ S ∧ G.degree v ≤ 2 * (G.neighborFinset v ∩ S).card + 1 := by
  have hcard : (G.neighborFinset v \ S).card + (G.neighborFinset v ∩ S).card = G.degree v := by
    rw [Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree]
  rw [isProtectedIn_coe_iff_card_neighborFinset]
  exact and_congr_right fun _ ↦ by omega

/-- `Finset` open-neighborhood characterization of `IsDefensiveAlliance G (S : Set V)`. -/
theorem isDefensiveAlliance_coe_iff_card_neighborFinset [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) [∀ v, Fintype (G.neighborSet v)] :
    IsDefensiveAlliance G (S : Set V) ↔
      S.Nonempty ∧
        ∀ v ∈ S, (G.neighborFinset v \ S).card ≤ (G.neighborFinset v ∩ S).card + 1 := by
  rw [isDefensiveAlliance_iff, Finset.coe_nonempty]
  exact and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ by
    rw [Finset.mem_coe] at hv
    rw [isProtectedIn_coe_iff_card_neighborFinset]; exact and_iff_right hv

/-- `Finset` degree characterization of `IsDefensiveAlliance G (S : Set V)`:
`S` is nonempty and `G.degree v ≤ 2 * (G.neighborFinset v ∩ S).card + 1` for every `v ∈ S`. -/
theorem isDefensiveAlliance_coe_iff_degree_le [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) [∀ v, Fintype (G.neighborSet v)] :
    IsDefensiveAlliance G (S : Set V) ↔
      S.Nonempty ∧ ∀ v ∈ S, G.degree v ≤ 2 * (G.neighborFinset v ∩ S).card + 1 := by
  rw [isDefensiveAlliance_iff, Finset.coe_nonempty]
  exact and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ by
    rw [Finset.mem_coe] at hv
    rw [isProtectedIn_coe_iff_degree_le]; exact and_iff_right hv

/-- Computable decidability of `IsProtectedIn G (S : Set V) v`. -/
instance instDecidableIsProtectedInCoe [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V)
    [Fintype (G.neighborSet v)] : Decidable (IsProtectedIn G (S : Set V) v) :=
  decidable_of_iff' _ (isProtectedIn_coe_iff_card_neighborFinset G S v)

/-- Computable decidability of `IsDefensiveAlliance G (S : Set V)`. -/
instance instDecidableIsDefensiveAllianceCoe [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    [∀ v, Fintype (G.neighborSet v)] : Decidable (IsDefensiveAlliance G (S : Set V)) :=
  decidable_of_iff' _ (isDefensiveAlliance_coe_iff_card_neighborFinset G S)

/-- Graph isomorphisms preserve and reflect `IsProtectedIn`. -/
theorem Iso.isProtectedIn_image_iff (e : G ≃g H) (S : Set V) (v : V) :
    IsProtectedIn H (e '' S) (e v) ↔ IsProtectedIn G S v := by
  have hdiff : H.neighborSet (e v) \ (e '' S) = e '' (G.neighborSet v \ S) := by
    ext w; constructor
    · rintro ⟨hwN, hwS⟩
      exact ⟨e.symm w, ⟨e.map_adj_iff.mp (by simpa using hwN),
        fun h ↦ hwS ⟨_, h, e.apply_symm_apply w⟩⟩, e.apply_symm_apply w⟩
    · rintro ⟨u, ⟨huN, huS⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr huN, fun ⟨x, hxS, hxe⟩ ↦ huS (e.injective hxe ▸ hxS)⟩
  have hinter : H.neighborSet (e v) ∩ (e '' S) = e '' (G.neighborSet v ∩ S) := by
    ext w
    exact ⟨fun ⟨hwN, u, huS, hwe⟩ ↦ ⟨u, ⟨e.map_adj_iff.mp (hwe ▸ hwN), huS⟩, hwe⟩,
      fun ⟨u, ⟨huN, huS⟩, hwe⟩ ↦ ⟨hwe ▸ e.map_adj_iff.mpr huN, u, huS, hwe⟩⟩
  rw [isProtectedIn_iff, isProtectedIn_iff, e.injective.mem_set_image, hdiff, hinter,
    e.injective.encard_image, e.injective.encard_image]

/-- Graph isomorphisms preserve and reflect `IsDefensiveAlliance`. -/
theorem Iso.isDefensiveAlliance_image_iff (e : G ≃g H) (S : Set V) :
    IsDefensiveAlliance H (e '' S) ↔ IsDefensiveAlliance G S := by
  rw [isDefensiveAlliance_iff, isDefensiveAlliance_iff, Set.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ (Iso.isProtectedIn_image_iff e S v).mp
    (h (e v) ⟨v, hv, rfl⟩), ?_⟩
  rintro h _ ⟨v, hv, rfl⟩
  exact (Iso.isProtectedIn_image_iff e S v).mpr (h v hv)

/-- Disjointness-preserving graph embeddings pull back and push forward defensive alliances on
vertices whose full neighborhood lies inside the range. -/
theorem isDefensiveAlliance_induce_sdiff_iff {F S : Set V} (hdisj : Disjoint S F)
    (hnoEdge : ∀ v ∈ S, ∀ u ∈ F, ¬ G.Adj v u) :
    IsDefensiveAlliance (G.induce Fᶜ) ((Subtype.val : ↥Fᶜ → V) ⁻¹' S) ↔
      IsDefensiveAlliance G S := by
  have hsub : S ⊆ Fᶜ := Set.disjoint_left.mp hdisj
  have hne : ((Subtype.val : ↥Fᶜ → V) ⁻¹' S).Nonempty ↔ S.Nonempty :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, fun ⟨v, hv⟩ ↦ ⟨⟨v, hsub hv⟩, hv⟩⟩
  have hdiff (v : ↥Fᶜ) (hv : v.val ∈ S) :
      Subtype.val '' ((G.induce Fᶜ).neighborSet v \ (Subtype.val ⁻¹' S)) =
        G.neighborSet v.val \ S := by
    ext u; constructor
    · rintro ⟨w, ⟨hwN, hwS⟩, rfl⟩; exact ⟨hwN, hwS⟩
    · rintro ⟨huN, huS⟩
      have huF : u ∈ Fᶜ := fun hm ↦ hnoEdge v.val hv u hm huN
      exact ⟨⟨u, huF⟩, ⟨huN, huS⟩, rfl⟩
  have hinter (v : ↥Fᶜ) :
      Subtype.val '' ((G.induce Fᶜ).neighborSet v ∩ (Subtype.val ⁻¹' S)) =
        G.neighborSet v.val ∩ S := by
    ext u; constructor
    · rintro ⟨w, ⟨hwN, hwS⟩, rfl⟩; exact ⟨hwN, hwS⟩
    · rintro ⟨huN, huS⟩; exact ⟨⟨u, hsub huS⟩, ⟨huN, huS⟩, rfl⟩
  rw [isDefensiveAlliance_iff, isDefensiveAlliance_iff, hne]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hp := h ⟨v, hsub hv⟩ hv
    refine ⟨hv, ?_⟩
    rw [← hdiff ⟨v, hsub hv⟩ hv, ← hinter ⟨v, hsub hv⟩,
      Subtype.val_injective.encard_image, Subtype.val_injective.encard_image]
    exact hp.2
  · have hp := h v.val hv
    refine ⟨hv, ?_⟩
    rw [← Subtype.val_injective.encard_image, ← Subtype.val_injective.encard_image,
      hdiff v hv, hinter v]
    exact hp.2

/-- Every protected vertex `v` in `S` on a finite graph has open neighborhood size strictly less
than `2 * S.ncard`. -/
theorem IsProtectedIn.neighborSet_ncard_lt_two_mul_ncard [Finite V] {S : Set V} {v : V}
    (h : IsProtectedIn G S v) : (G.neighborSet v).ncard < 2 * S.ncard := by
  obtain ⟨hv, hle⟩ := (isProtectedIn_iff_neighborSet_ncard_le G S v).mp h
  have hsub : G.neighborSet v ∩ S ⊆ S \ {v} :=
    fun u ⟨huN, huS⟩ ↦ ⟨huS, fun huv ↦ G.loopless.irrefl v (huv ▸ huN)⟩
  have hcard1 : (G.neighborSet v ∩ S).ncard ≤ (S \ {v}).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard2 : (S \ {v}).ncard + 1 = S.ncard := by
    have hnot : v ∉ S \ {v} := fun hm ↦ hm.2 rfl
    rw [← Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv]
  omega

/-- Every protected vertex `v` in `S` on a finite graph satisfies `G.degree v < 2 * S.ncard`. -/
theorem IsProtectedIn.degree_lt_two_mul_ncard [Finite V] {S : Set V} {v : V}
    [Fintype (G.neighborSet v)] (h : IsProtectedIn G S v) : G.degree v < 2 * S.ncard := by
  have heq : G.degree v = (G.neighborSet v).ncard := by
    classical
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  rw [heq]
  exact h.neighborSet_ncard_lt_two_mul_ncard

/-- Every vertex `v` of a defensive alliance `S` in a finite graph has
`(G.neighborSet v).ncard < 2 * S.ncard`. -/
theorem IsDefensiveAlliance.neighborSet_ncard_lt_two_mul_ncard [Finite V] {S : Set V} {v : V}
    (hS : IsDefensiveAlliance G S) (hv : v ∈ S) : (G.neighborSet v).ncard < 2 * S.ncard :=
  (hS.isProtectedIn hv).neighborSet_ncard_lt_two_mul_ncard

/-- Every vertex `v` of a defensive alliance `S` in a finite graph has
`G.degree v < 2 * S.ncard`. -/
theorem IsDefensiveAlliance.degree_lt_two_mul_ncard [Finite V] {S : Set V} {v : V}
    [Fintype (G.neighborSet v)] (hS : IsDefensiveAlliance G S) (hv : v ∈ S) :
    G.degree v < 2 * S.ncard :=
  (hS.isProtectedIn hv).degree_lt_two_mul_ncard

/-- High-degree exclusion (`Set.ncard` form): a defensive alliance of size at most `r` contains no
vertex `v` with `2 * r ≤ (G.neighborSet v).ncard`. -/
theorem IsDefensiveAlliance.notMem_of_two_mul_le_neighborSet_ncard [Finite V] {S : Set V} {v : V}
    {r : ℕ} (hS : IsDefensiveAlliance G S) (hcard : S.ncard ≤ r)
    (hdeg : 2 * r ≤ (G.neighborSet v).ncard) : v ∉ S :=
  fun hv ↦ by have := hS.neighborSet_ncard_lt_two_mul_ncard hv; omega

/-- High-degree exclusion (`degree` form): a defensive alliance of size at most `r` contains no
vertex `v` with `2 * r ≤ G.degree v`. -/
theorem IsDefensiveAlliance.notMem_of_two_mul_le_degree [Finite V] {S : Set V} {v : V} {r : ℕ}
    [Fintype (G.neighborSet v)] (hS : IsDefensiveAlliance G S) (hcard : S.ncard ≤ r)
    (hdeg : 2 * r ≤ G.degree v) : v ∉ S :=
  fun hv ↦ by have := hS.degree_lt_two_mul_ncard hv; omega

/-- If `z` has at least two neighbors and every neighbor of `z` lies outside `S`, then `z` cannot
belong to any defensive alliance `S`. -/
theorem IsDefensiveAlliance.notMem_of_neighborSet_subset_compl [Finite V] {S : Set V} {z : V}
    (hS : IsDefensiveAlliance G S) (hsub : G.neighborSet z ⊆ Sᶜ)
    (hcard : 2 ≤ (G.neighborSet z).ncard) : z ∉ S := by
  intro hz
  have hq := ((isProtectedIn_iff_ncard G S z).mp (hS.isProtectedIn hz)).2
  have hdiff : G.neighborSet z \ S = G.neighborSet z :=
    Set.ext fun x ↦ ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hsub hx⟩⟩
  have hinter : G.neighborSet z ∩ S = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxN, hxS⟩ ↦ hsub hxN hxS
  rw [hdiff, hinter, Set.ncard_empty] at hq
  omega

/-- Every vertex `v ∈ S` of a defensive alliance with at least two neighbors has at least one
neighbor in `S`. -/
theorem IsDefensiveAlliance.neighborSet_inter_nonempty_of_two_le_ncard [Finite V] {S : Set V}
    {v : V} (hS : IsDefensiveAlliance G S) (hv : v ∈ S) (hcard : 2 ≤ (G.neighborSet v).ncard) :
    (G.neighborSet v ∩ S).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  refine hS.notMem_of_neighborSet_subset_compl (fun u hu huS ↦ ?_) hcard hv
  exact Set.eq_empty_iff_forall_notMem.mp hemp u ⟨hu, huS⟩

/-- Degree-2 pair exclusion: if `G.neighborSet z = {u, w}` with `u ≠ w`, `u ∉ S`, and `w ∉ S`, then
`z ∉ S` for any defensive alliance `S`. -/
theorem IsDefensiveAlliance.notMem_of_neighborSet_eq_pair {S : Set V} {z u w : V}
    (hS : IsDefensiveAlliance G S) (hz : G.neighborSet z = {u, w}) (hne : u ≠ w)
    (hu : u ∉ S) (hw : w ∉ S) : z ∉ S := by
  intro hzS
  have hq := (hS.isProtectedIn hzS).2
  have hdiff : G.neighborSet z \ S = {u, w} := by
    rw [hz]; ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun hxu ↦ hxu ▸ hu) (fun hxw ↦ hxw ▸ hw)⟩⟩
  have hinter : G.neighborSet z ∩ S = ∅ := by
    rw [hz]; ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> assumption
  rw [hdiff, hinter, Set.encard_pair hne, Set.encard_empty, zero_add] at hq
  exact absurd hq (by decide)

/-- Parity-threshold neighborhood forcing: if `v` is protected in `S` and `G.neighborSet v` splits
disjointly as `inPart ∪ outPart` with `outPart ⊆ Sᶜ` and `inPart.ncard ≤ outPart.ncard`, then
`inPart ⊆ S`. -/
theorem IsProtectedIn.subset_of_neighborSet_partition [Finite V] {S inPart outPart : Set V}
    {v : V} (hv : IsProtectedIn G S v) (hpart : G.neighborSet v = inPart ∪ outPart)
    (hdisj : Disjoint inPart outPart) (hout : outPart ⊆ Sᶜ)
    (hle : inPart.ncard ≤ outPart.ncard) : inPart ⊆ S := by
  have hq := ((isProtectedIn_iff_ncard G S v).mp hv).2
  have houtEmp : outPart ∩ S = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxO, hxS⟩ ↦ hout hxO hxS
  have houtDiff : outPart \ S = outPart :=
    Set.ext fun x ↦ ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hout hx⟩⟩
  have hinter : G.neighborSet v ∩ S = inPart ∩ S := by
    rw [hpart, Set.union_inter_distrib_right, houtEmp, Set.union_empty]
  have hdiff : G.neighborSet v \ S = (inPart \ S) ∪ outPart := by
    rw [hpart, Set.union_sdiff_distrib, houtDiff]
  have hdisj' : Disjoint (inPart \ S) outPart := hdisj.mono_left Set.sdiff_subset
  have hcardDiff : (G.neighborSet v \ S).ncard = (inPart \ S).ncard + outPart.ncard := by
    rw [hdiff, Set.ncard_union_eq hdisj' (Set.toFinite _) (Set.toFinite _)]
  have hcardIn := ncard_sdiff_add_ncard_inter inPart S
  rw [hcardDiff, hinter] at hq
  have hzero : (inPart \ S).ncard = 0 := by omega
  exact Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hzero)

/-- Defensive-alliance form of `IsProtectedIn.subset_of_neighborSet_partition`. -/
theorem IsDefensiveAlliance.subset_of_neighborSet_partition [Finite V]
    {S inPart outPart : Set V} {v : V} (hS : IsDefensiveAlliance G S) (hv : v ∈ S)
    (hpart : G.neighborSet v = inPart ∪ outPart) (hdisj : Disjoint inPart outPart)
    (hout : outPart ⊆ Sᶜ) (hle : inPart.ncard ≤ outPart.ncard) : inPart ⊆ S :=
  (hS.isProtectedIn hv).subset_of_neighborSet_partition hpart hdisj hout hle

/-- Sufficient condition for protection from a defender subset `inPart ⊆ G.neighborSet v ∩ S` and
an attacker superset `G.neighborSet v \ S ⊆ outPart` with `outPart.ncard ≤ inPart.ncard + 1`. -/
theorem isProtectedIn_of_neighborSet_subset [Finite V] {S inPart outPart : Set V} {v : V}
    (hv : v ∈ S) (hin : inPart ⊆ G.neighborSet v ∩ S) (hout : G.neighborSet v \ S ⊆ outPart)
    (hle : outPart.ncard ≤ inPart.ncard + 1) : IsProtectedIn G S v := by
  rw [isProtectedIn_iff_ncard]
  have h1 := Set.ncard_le_ncard hout (Set.toFinite _)
  have h2 := Set.ncard_le_ncard hin (Set.toFinite _)
  exact ⟨hv, by omega⟩

end DefensiveAlliance

section RAlliances

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- For `r : ℤ`, a nonempty vertex set `S` in a finite graph `G` is a *defensive `r`-alliance* if
`((G.neighborSet v \ S).ncard : ℤ) + r ≤ (G.neighborSet v ∩ S).ncard` for every `v ∈ S`. -/
def IsDefensiveRAlliance [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) : Prop :=
  S.Nonempty ∧
    ∀ v ∈ S, ((Set.toFinite (G.neighborSet v \ S)).toFinset.card : ℤ) + r ≤
      ((Set.toFinite (G.neighborSet v ∩ S)).toFinset.card : ℤ)

/-- Logical characterization of `IsDefensiveRAlliance`. -/
theorem isDefensiveRAlliance_iff [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) :
    IsDefensiveRAlliance G r S ↔
      S.Nonempty ∧
        ∀ v ∈ S, ((G.neighborSet v \ S).ncard : ℤ) + r ≤ ((G.neighborSet v ∩ S).ncard : ℤ) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- Defensive `(-1)`-alliances coincide with defensive alliances on finite graphs. -/
theorem isDefensiveRAlliance_neg_one_iff [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsDefensiveRAlliance G (-1) S ↔ IsDefensiveAlliance G S := by
  rw [isDefensiveRAlliance_iff, isDefensiveAlliance_iff_ncard]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by omega

/-- Antitonicity of `IsDefensiveRAlliance` in the integer threshold `r`. -/
theorem IsDefensiveRAlliance.anti_left [Finite V] {r₁ r₂ : ℤ} {S : Set V} (hr : r₁ ≤ r₂)
    (hS : IsDefensiveRAlliance G r₂ S) : IsDefensiveRAlliance G r₁ S :=
  ⟨hS.1, fun v hv ↦ by have := hS.2 v hv; omega⟩

/-- Graph isomorphisms preserve and reflect defensive `r`-alliances. -/
theorem Iso.isDefensiveRAlliance_image_iff [Finite V] [Finite W] (e : G ≃g H) (r : ℤ)
    (S : Set V) : IsDefensiveRAlliance H r (e '' S) ↔ IsDefensiveRAlliance G r S := by
  rw [isDefensiveRAlliance_iff, isDefensiveRAlliance_iff, Set.image_nonempty]
  have hdiff (v : V) : H.neighborSet (e v) \ (e '' S) = e '' (G.neighborSet v \ S) := by
    ext w; constructor
    · rintro ⟨hwN, hwS⟩
      exact ⟨e.symm w, ⟨e.map_adj_iff.mp (by simpa using hwN),
        fun h ↦ hwS ⟨_, h, e.apply_symm_apply w⟩⟩, e.apply_symm_apply w⟩
    · rintro ⟨u, ⟨huN, huS⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr huN, fun ⟨x, hxS, hxe⟩ ↦ huS (e.injective hxe ▸ hxS)⟩
  have hinter (v : V) : H.neighborSet (e v) ∩ (e '' S) = e '' (G.neighborSet v ∩ S) := by
    ext w
    exact ⟨fun ⟨hwN, u, huS, hwe⟩ ↦ ⟨u, ⟨e.map_adj_iff.mp (hwe ▸ hwN), huS⟩, hwe⟩,
      fun ⟨u, ⟨huN, huS⟩, hwe⟩ ↦ ⟨hwe ▸ e.map_adj_iff.mpr huN, u, huS, hwe⟩⟩
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, ?_⟩
  · have hv' := h (e v) ⟨v, hv, rfl⟩
    rwa [hdiff v, hinter v, Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective _ e.injective] at hv'
  · rintro h _ ⟨v, hv, rfl⟩
    rw [hdiff v, hinter v, Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective _ e.injective]
    exact h v hv

/-- A *global defensive `r`-alliance* in a finite graph `G` is a defensive `r`-alliance that is
also a dominating set of `G`. -/
def IsGlobalDefensiveRAlliance [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) : Prop :=
  IsDefensiveRAlliance G r S ∧ G.IsDominatingSet S

/-- Logical characterization of `IsGlobalDefensiveRAlliance`. -/
theorem isGlobalDefensiveRAlliance_iff [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) :
    IsGlobalDefensiveRAlliance G r S ↔ IsDefensiveRAlliance G r S ∧ G.IsDominatingSet S :=
  Iff.rfl

/-- For `r : ℤ`, a nonempty vertex set `S` in a finite graph `G` is an *offensive `r`-alliance* if
`((G.neighborSet v \ S).ncard : ℤ) + r ≤ (G.neighborSet v ∩ S).ncard` for every boundary vertex
`v ∈ N_G(S) = {v ∉ S | ∃ u ∈ S, G.Adj v u}`. -/
def IsOffensiveRAlliance [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) : Prop :=
  S.Nonempty ∧
    ∀ v, v ∉ S → (∃ u ∈ S, G.Adj v u) →
      ((Set.toFinite (G.neighborSet v \ S)).toFinset.card : ℤ) + r ≤
        ((Set.toFinite (G.neighborSet v ∩ S)).toFinset.card : ℤ)

/-- Logical characterization of `IsOffensiveRAlliance`. -/
theorem isOffensiveRAlliance_iff [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) :
    IsOffensiveRAlliance G r S ↔
      S.Nonempty ∧
        ∀ v, v ∉ S → (∃ u ∈ S, G.Adj v u) →
          ((G.neighborSet v \ S).ncard : ℤ) + r ≤ ((G.neighborSet v ∩ S).ncard : ℤ) := by
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- An *offensive alliance* in a finite graph `G` is an offensive `1`-alliance. -/
def IsOffensiveAlliance [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  IsOffensiveRAlliance G 1 S

/-- Logical characterization of `IsOffensiveAlliance`. -/
theorem isOffensiveAlliance_iff [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsOffensiveAlliance G S ↔ IsOffensiveRAlliance G 1 S :=
  Iff.rfl

/-- Antitonicity of `IsOffensiveRAlliance` in the integer threshold `r`. -/
theorem IsOffensiveRAlliance.anti_left [Finite V] {r₁ r₂ : ℤ} {S : Set V} (hr : r₁ ≤ r₂)
    (hS : IsOffensiveRAlliance G r₂ S) : IsOffensiveRAlliance G r₁ S :=
  ⟨hS.1, fun v hv hN ↦ by have := hS.2 v hv hN; omega⟩

/-- On any nonempty finite graph `G`, `Set.univ` is an offensive `r`-alliance for every `r : ℤ`. -/
theorem isOffensiveRAlliance_univ [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℤ) :
    IsOffensiveRAlliance G r Set.univ :=
  ⟨Set.univ_nonempty, fun v hv _ ↦ (hv (Set.mem_univ v)).elim⟩

/-- A *global offensive `r`-alliance* in a finite graph `G` is an offensive `r`-alliance that is
also a dominating set of `G`. -/
def IsGlobalOffensiveRAlliance [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) : Prop :=
  IsOffensiveRAlliance G r S ∧ G.IsDominatingSet S

/-- Logical characterization of `IsGlobalOffensiveRAlliance`. -/
theorem isGlobalOffensiveRAlliance_iff [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) :
    IsGlobalOffensiveRAlliance G r S ↔ IsOffensiveRAlliance G r S ∧ G.IsDominatingSet S :=
  Iff.rfl

/-- On any nonempty finite graph `G`, `Set.univ` is a global offensive `r`-alliance for every
`r : ℤ`. -/
theorem isGlobalOffensiveRAlliance_univ [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℤ) :
    IsGlobalOffensiveRAlliance G r Set.univ :=
  ⟨isOffensiveRAlliance_univ G r, G.isDominatingSet_univ⟩

end RAlliances

end PaperLib.SimpleGraph
