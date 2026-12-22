/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Strong Kings and Unique Kings in Tournaments

This module develops two-step directed path counts (`Digraph.twoStepCount`), strong kings in
finite digraphs and tournaments (`Digraph.IsStrongKing`), the Ho–Chang maximum-outdegree existence
theorem for strong kings, Maurer's characterization of tournaments with a unique king, and sharp
small-order witnesses under standard Lean axioms:

1. **Two-step directed path counts (`TwoStepCount`)**:
   `Digraph.twoStepCount D u v` counting intermediate vertices `w` with `D.Adj u w ∧ D.Adj w v`,
   `Set.ncard` and `Finset.filter` characterizations (`twoStepCount_def`,
   `twoStepCount_eq_ncard_inter`, `twoStepCount_eq_card_filter`, `mem_twoStepCount_filter`),
   positivity and vanishing equivalences (`twoStepCount_pos_iff_exists_adj`,
   `twoStepCount_eq_zero_iff`), degree upper bounds (`twoStepCount_le_outDegree`,
   `twoStepCount_le_inDegree`), arc-reversal symmetry (`twoStepCount_reverse`), and isomorphism
   invariance (`Iso.twoStepCount_eq`).
2. **Strong kings (`StrongKing`)**:
   `Digraph.IsStrongKing D v` requiring `D.IsKing v` and `D.twoStepCount u v < D.twoStepCount v u`
   for every in-neighbor `u` of `v`, definitional and `@[grind =]` unfolding (`isStrongKing_def`,
   `isStrongKing_iff`), projections (`IsStrongKing.isKing`, `IsStrongKing.twoStepCount_lt`),
   isomorphism invariance (`Iso.isStrongKing_iff`), the tournament simplification
   `IsTournament.isStrongKing_iff_forall_adj_twoStepCount_lt` showing that strict two-step path
   dominance over all in-neighbors automatically implies the king property in a tournament, and
   source strong-king sufficiency (`IsTournament.isStrongKing_of_inDegree_eq_zero`).
3. **Ho–Chang maximum-outdegree strong king theorem (`HoChangStrongKing`)**:
   neighborhood-partition proof that every maximum-outdegree vertex in a finite tournament is a
   strong king (`IsTournament.isStrongKing_of_forall_outDegree_le`) and universal existence of
   strong kings in finite nonempty tournaments (`IsTournament.exists_isStrongKing`).
4. **Maurer's unique-king-is-source theorem (`MaurerUniqueKing`)**:
   equivalence between existence of a unique king in a finite tournament and existence of an
   indegree-zero source (`IsTournament.existsUnique_isKing_iff_exists_inDegree_eq_zero`,
   `IsTournament.unique_isKing_iff_forall_ne_adj`), together with the pointwise source-uniqueness
   equivalences (`IsTournament.forall_ne_adj_of_unique_isKing`,
   `IsTournament.unique_isKing_of_forall_ne_adj`,
   `IsTournament.forall_isKing_iff_eq_iff_forall_ne_adj`,
   `IsTournament.unique_isStrongKing_of_forall_ne_adj`).
5. **Sharpness and nontrivial small-order witnesses (`Witnesses`)**:
   verification that every vertex of `cycTournamentFinThree` is a strong king
   (`isStrongKing_cycTournamentFinThree`), proof that every king in a tournament on at most `3`
   vertices is already a strong king (`IsTournament.isStrongKing_of_isKing_of_card_le_three`),
   and the `4`-vertex tournament `unfairKingTournamentFinFour` proving `unfairKingFinFour`
   (`∃ D : Digraph (Fin 4), D.IsTournament ∧ ∃ v : Fin 4, D.IsKing v ∧ ¬ D.IsStrongKing v`).

## Main definitions

- `Digraph.twoStepCount`: number of two-step directed walks `(u, w, v)` from `u` to `v`.
- `Digraph.IsStrongKing`: predicate that `v` is a king strictly beating every in-neighbor in
  two-step path count.
- `Digraph.unfairKingTournamentFinFour`: explicit `4`-vertex tournament separating kings from
  strong kings.

## Main results

- `Digraph.twoStepCount_def`, `Digraph.twoStepCount_eq_card_filter`,
  `Digraph.twoStepCount_pos_iff_exists_adj`, `Digraph.twoStepCount_eq_zero_iff`,
  `Digraph.twoStepCount_reverse`, `Digraph.Iso.twoStepCount_eq`
- `Digraph.isStrongKing_iff`, `Digraph.Iso.isStrongKing_iff`,
  `Digraph.IsTournament.isStrongKing_iff_forall_adj_twoStepCount_lt`,
  `Digraph.IsTournament.isStrongKing_of_inDegree_eq_zero`
- `Digraph.IsTournament.isStrongKing_of_forall_outDegree_le`,
  `Digraph.IsTournament.exists_isStrongKing`
- `Digraph.IsTournament.existsUnique_isKing_iff_exists_inDegree_eq_zero`,
  `Digraph.IsTournament.unique_isKing_iff_forall_ne_adj`,
  `Digraph.IsTournament.forall_ne_adj_of_unique_isKing`,
  `Digraph.IsTournament.unique_isKing_of_forall_ne_adj`,
  `Digraph.IsTournament.forall_isKing_iff_eq_iff_forall_ne_adj`,
  `Digraph.IsTournament.unique_isStrongKing_of_forall_ne_adj`
- `Digraph.isStrongKing_cycTournamentFinThree`,
  `Digraph.IsTournament.isStrongKing_of_isKing_of_card_le_three`, `Digraph.unfairKingFinFour`

## References

- S. B. Maurer, *The King Chicken Theorems*, Mathematics Magazine (1980),
  doi:10.1080/0025570x.1980.11976831.
- A.-H. Chen, J.-M. Chang, Y. Cheng, and Y.-L. Wang, *The existence and uniqueness of strong
  kings in tournaments*, Discrete Mathematics (2007), doi:10.1016/j.disc.2007.05.008.
- J. W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston, New York, 1968.
- J. Bang-Jensen and G. Gutin, *Classes of Directed Graphs*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-71840-8.
- D. B. West, *Introduction to Graph Theory*, Prentice Hall, 2004.
* Ziad Ismaili Alaoui, Nikhil S. Mande, *Hardness of Finding Kings and Strong Kings*,
  arXiv:2504.19386 (2025) (source licensed under CC BY 4.0).

## Tags

digraph, tournament, king, strong king, Ho–Chang theorem, Maurer theorem
-/

public section

open Finset

namespace Digraph

/-! ### 1. Two-Step Directed Path Counts -/

section TwoStepCount
variable {V W : Type*}

/-- The number of two-step directed walks `(u, w, v)` from `u` to `v` in a finite digraph `D`,
counting intermediate vertices `w` with `D.Adj u w ∧ D.Adj w v`. -/
@[expose] noncomputable def twoStepCount {V : Type*} [Fintype V] (D : Digraph V) (u v : V) : ℕ := by
  classical exact #{w : V | D.Adj u w ∧ D.Adj w v}

/-- Definitional `Set.ncard` characterization of `Digraph.twoStepCount`. -/
lemma twoStepCount_def [Fintype V] (D : Digraph V) (u v : V) :
    D.twoStepCount u v = ({w : V | D.Adj u w ∧ D.Adj w v} : Set V).ncard := by
  classical rw [twoStepCount, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- `D.twoStepCount u v` equals the `Set.ncard` of `D.outNeighborSet u ∩ D.inNeighborSet v`. -/
theorem twoStepCount_eq_ncard_inter [Fintype V] (D : Digraph V) (u v : V) :
    D.twoStepCount u v = (D.outNeighborSet u ∩ D.inNeighborSet v).ncard := by
  rw [twoStepCount_def]; congr 1

/-- On a decidable adjacency relation, `D.twoStepCount u v` equals the cardinality of the
filtered vertex finset `{w : V | D.Adj u w ∧ D.Adj w v}`. -/
theorem twoStepCount_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    D.twoStepCount u v = #{w : V | D.Adj u w ∧ D.Adj w v} := by
  rw [twoStepCount]; congr

/-- Membership characterization for the filtered vertex finset `{w : V | D.Adj u w ∧ D.Adj w v}`. -/
theorem mem_twoStepCount_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (u v w : V) :
    w ∈ ({z : V | D.Adj u z ∧ D.Adj z v} : Finset V) ↔ D.Adj u w ∧ D.Adj w v := by
  simp

/-- `D.twoStepCount u v` is positive if and only if there is a two-step directed path from `u` to
`v`. -/
theorem twoStepCount_pos_iff_exists_adj [Fintype V] {D : Digraph V} {u v : V} :
    0 < D.twoStepCount u v ↔ ∃ w : V, D.Adj u w ∧ D.Adj w v := by
  rw [twoStepCount_def, Set.ncard_pos (Set.toFinite _)]
  rfl

/-- `D.twoStepCount u v` vanishes if and only if no vertex `w` satisfies `D.Adj u w ∧ D.Adj w v`.
-/
theorem twoStepCount_eq_zero_iff [Fintype V] {D : Digraph V} {u v : V} :
    D.twoStepCount u v = 0 ↔ ∀ w : V, ¬ (D.Adj u w ∧ D.Adj w v) := by
  rw [twoStepCount_def, Set.ncard_eq_zero (s := {w : V | D.Adj u w ∧ D.Adj w v}) (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem]
  rfl

/-- Every pair of vertices in the empty digraph `⊥` has two-step path count `0`. -/
@[simp] theorem twoStepCount_bot [Fintype V] (u v : V) : (⊥ : Digraph V).twoStepCount u v = 0 :=
  twoStepCount_eq_zero_iff.mpr fun _ h ↦ h.1

/-- The two-step path count from `u` to `v` never exceeds the outdegree of `u`. -/
theorem twoStepCount_le_outDegree [Fintype V] (D : Digraph V) (u v : V) :
    D.twoStepCount u v ≤ D.outDegree u := by
  rw [twoStepCount_def, outDegree_eq_ncard]
  exact Set.ncard_le_ncard (fun _ hw ↦ hw.1) (Set.toFinite _)

/-- The two-step path count from `u` to `v` never exceeds the indegree of `v`. -/
theorem twoStepCount_le_inDegree [Fintype V] (D : Digraph V) (u v : V) :
    D.twoStepCount u v ≤ D.inDegree v := by
  rw [twoStepCount_def, inDegree_eq_ncard]
  exact Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)

/-- Reversing all arcs swaps the endpoints of two-step path counts:
`D.reverse.twoStepCount u v = D.twoStepCount v u`. -/
@[simp] theorem twoStepCount_reverse [Fintype V] (D : Digraph V) (u v : V) :
    D.reverse.twoStepCount u v = D.twoStepCount v u := by
  rw [twoStepCount_def, twoStepCount_def]
  congr 1; ext w
  simp [and_comm]

/-- Digraph isomorphisms preserve two-step path counts on finite vertex types. -/
theorem Iso.twoStepCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u v : V) : E.twoStepCount (φ u) (φ v) = D.twoStepCount u v := by
  rw [twoStepCount_def, twoStepCount_def, ← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨huy, hyv⟩ ↦ ?_, fun ⟨w, ⟨huw, hwv⟩, hwy⟩ ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := φ.surjective y
    exact ⟨w, ⟨φ.map_rel_iff.mp huy, φ.map_rel_iff.mp hyv⟩, rfl⟩
  · subst hwy
    exact ⟨φ.map_rel_iff.mpr huw, φ.map_rel_iff.mpr hwv⟩

end TwoStepCount

/-! ### 2. Strong Kings in Digraphs and Tournaments -/

section StrongKing
variable {V W : Type*}

/-- A vertex `v` in a finite digraph `D` is a *strong king* if `v` is a king of `D` and for every
vertex `u` with an arc `(u, v)`, `D` contains strictly more two-step directed paths from `v` to
`u` than from `u` to `v`. -/
@[expose] def IsStrongKing {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Prop :=
  D.IsKing v ∧ ∀ u : V, D.Adj u v → D.twoStepCount u v < D.twoStepCount v u

/-- Definitional unfolding of `Digraph.IsStrongKing`. -/
lemma isStrongKing_def [Fintype V] (D : Digraph V) (v : V) :
    D.IsStrongKing v =
      (D.IsKing v ∧ ∀ u : V, D.Adj u v → D.twoStepCount u v < D.twoStepCount v u) := rfl

/-- Characterization of `Digraph.IsStrongKing` by king reachability and strict two-step path
dominance over in-neighbors. -/
@[grind =] theorem isStrongKing_iff [Fintype V] {D : Digraph V} {v : V} :
    D.IsStrongKing v ↔
      D.IsKing v ∧ ∀ u : V, D.Adj u v → D.twoStepCount u v < D.twoStepCount v u := .rfl

/-- Every strong king of `D` is a king of `D`. -/
theorem IsStrongKing.isKing [Fintype V] {D : Digraph V} {v : V} (hv : D.IsStrongKing v) :
    D.IsKing v := hv.1

/-- If `v` is a strong king of `D` and `D.Adj u v`, then `D.twoStepCount u v < D.twoStepCount v u`.
-/
theorem IsStrongKing.twoStepCount_lt [Fintype V] {D : Digraph V} {v u : V}
    (hv : D.IsStrongKing v) (huv : D.Adj u v) : D.twoStepCount u v < D.twoStepCount v u :=
  hv.2 u huv

/-- Digraph isomorphisms preserve and reflect strong kings on finite vertex types. -/
theorem Iso.isStrongKing_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {v : V} : E.IsStrongKing (φ v) ↔ D.IsStrongKing v := by
  simp only [Digraph.isStrongKing_iff, φ.isKing_iff]
  refine and_congr_right' ⟨fun h u huv ↦ ?_, fun h x hxv ↦ ?_⟩
  · simpa only [φ.twoStepCount_eq] using h (φ u) (φ.map_rel_iff.mpr huv)
  · obtain ⟨u, rfl⟩ := φ.surjective x
    simpa only [φ.twoStepCount_eq] using h u (φ.map_rel_iff.mp hxv)

/-- In a finite tournament `D`, a vertex `v` is a strong king if and only if
`D.twoStepCount u v < D.twoStepCount v u` for every `u` with `D.Adj u v` (as tournament
completeness supplies a two-step path from `v` to any non-out-neighbor `u ≠ v`). -/
theorem IsTournament.isStrongKing_iff_forall_adj_twoStepCount_lt {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {v : V} :
    D.IsStrongKing v ↔ ∀ u : V, D.Adj u v → D.twoStepCount u v < D.twoStepCount v u := by
  refine ⟨fun hv ↦ hv.2, fun h ↦ ⟨fun u ↦ ?_, h⟩⟩
  by_cases huv_eq : u = v
  · exact .inl huv_eq
  by_cases hvu : D.Adj v u
  · exact .inr (.inl hvu)
  have huv : D.Adj u v := (hD.adj_iff_not_adj huv_eq).mpr hvu
  have hpos : 0 < D.twoStepCount v u := lt_of_le_of_lt (Nat.zero_le _) (h u huv)
  obtain ⟨w, hvw, hwu⟩ := twoStepCount_pos_iff_exists_adj.mp hpos
  exact .inr (.inr ⟨w, hvw, hwu⟩)

/-- In a finite tournament `D`, any vertex `v` of indegree `0` is a strong king. -/
theorem IsTournament.isStrongKing_of_inDegree_eq_zero [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.inDegree v = 0) : D.IsStrongKing v :=
  hD.isStrongKing_iff_forall_adj_twoStepCount_lt.mpr fun u huv ↦
    (inDegree_eq_zero_iff.mp hv u huv).elim

end StrongKing

/-! ### 3. Ho–Chang Maximum-Out-Degree Strong King Theorem -/

section HoChangStrongKing
variable {V : Type*}

/-- **Ho–Chang strong king theorem (maximum-outdegree criterion)**: in a finite tournament `D`,
every vertex `u` of maximum outdegree is a strong king. -/
theorem IsTournament.isStrongKing_of_forall_outDegree_le {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {u : V} (hu : ∀ w : V, D.outDegree w ≤ D.outDegree u) :
    D.IsStrongKing u := by
  classical
  refine ⟨hD.isKing_of_forall_outDegree_le hu, fun v hvu ↦ ?_⟩
  let P : Finset V := Finset.univ.filter (fun w : V ↦ D.Adj u w ∧ D.Adj w v)
  let Q : Finset V := Finset.univ.filter (fun w : V ↦ D.Adj v w ∧ D.Adj w u)
  let W : Finset V := Finset.univ.filter (fun w : V ↦ D.Adj u w ∧ D.Adj v w)
  have hP_card : #P = D.twoStepCount u v := (D.twoStepCount_eq_card_filter u v).symm
  have hQ_card : #Q = D.twoStepCount v u := (D.twoStepCount_eq_card_filter v u).symm
  have hdisj_PW : Disjoint P W := Finset.disjoint_filter.mpr fun _ _ hp hw ↦
    hD.isOriented.not_adj_symm hp.2 hw.2
  have hdisj_QW : Disjoint Q W := Finset.disjoint_filter.mpr fun _ _ hq hw ↦
    hD.isOriented.not_adj_symm hq.2 hw.1
  have hu_notMem : u ∉ Q ∪ W := by
    simp only [Q, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_and]
    exact ⟨fun _ huu ↦ (hD.isLoopless.not_adj_self u huu).elim,
      fun huu _ ↦ (hD.isLoopless.not_adj_self u huu).elim⟩
  have hNu : Finset.univ.filter (fun w : V ↦ D.Adj u w) = P ∪ W := by
    ext w
    simp only [P, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun huw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hwv_ne : w ≠ v := fun heq ↦ hD.isOriented.not_adj_symm hvu (heq ▸ huw)
    exact (hD.adj_or_adj hwv_ne).elim (fun hwv ↦ .inl ⟨huw, hwv⟩) (fun hvw ↦ .inr ⟨huw, hvw⟩)
  have hNv : Finset.univ.filter (fun w : V ↦ D.Adj v w) = insert u (Q ∪ W) := by
    ext w
    simp only [Q, W, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun hvw ↦ ?_, fun h ↦ ?_⟩
    · by_cases hwu : w = u
      · exact .inl hwu
      · exact .inr ((hD.adj_or_adj hwu).elim (fun hwu' ↦ .inl ⟨hvw, hwu'⟩)
          (fun huw ↦ .inr ⟨huw, hvw⟩))
    · rcases h with rfl | hqw | huw
      exacts [hvu, hqw.1, huw.2]
  have hout_u : D.outDegree u = D.twoStepCount u v + #W := by
    rw [D.outDegree_eq_card_filter u, hNu, Finset.card_union_of_disjoint hdisj_PW, hP_card]
  have hout_v : D.outDegree v = D.twoStepCount v u + #W + 1 := by
    rw [D.outDegree_eq_card_filter v, hNv, Finset.card_insert_of_notMem hu_notMem,
      Finset.card_union_of_disjoint hdisj_QW, hQ_card]
  have hle := hu v
  omega

/-- **Ho–Chang strong king theorem (existence)**: every tournament on a finite nonempty vertex
type possesses at least one strong king. -/
theorem IsTournament.exists_isStrongKing {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) : ∃ u : V, D.IsStrongKing u := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun w ↦ D.outDegree w)
    Finset.univ_nonempty
  exact ⟨u, hD.isStrongKing_of_forall_outDegree_le fun w ↦ hu w (Finset.mem_univ w)⟩

end HoChangStrongKing

/-! ### 4. Maurer's Unique-King-Is-Source Theorem -/

section MaurerUniqueKing
variable {V : Type*}

/-- **Maurer's unique-king-is-source theorem (indegree form)**: a finite tournament `D` has a
unique king if and only if some vertex has indegree `0`. -/
theorem IsTournament.existsUnique_isKing_iff_exists_inDegree_eq_zero {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) :
    (∃! k : V, D.IsKing k) ↔ ∃ k : V, D.inDegree k = 0 := by
  classical
  refine ⟨fun ⟨k, _, huniq⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk0⟩ ↦
    ⟨k, hD.isKing_of_inDegree_eq_zero hk0, fun x hx ↦
      IsTournament.eq_of_isKing_of_inDegree_eq_zero hk0 hx⟩⟩
  by_contra hne0
  obtain ⟨u, huk⟩ := inDegree_pos_iff.mp (Nat.pos_of_ne_zero hne0)
  have hne : Nonempty (D.inNeighborSet k) := ⟨⟨u, huk⟩⟩
  obtain ⟨q, hq⟩ := (hD.induce (D.inNeighborSet k)).exists_isKing
  have hqk : q.val = k := huniq q.val (hD.isKing_of_isKing_induce_inNeighborSet hq)
  exact hD.isLoopless.not_adj_self k (Eq.ndrec (motive := fun z ↦ D.Adj z k) q.property hqk)

/-- **Maurer's unique-king-is-source theorem (source form)**: a finite tournament `D` has a
unique king if and only if some vertex beats every other vertex. -/
theorem IsTournament.unique_isKing_iff_forall_ne_adj {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) : (∃! k : V, D.IsKing k) ↔ ∃ k : V, ∀ u : V, u ≠ k → D.Adj k u := by
  cases nonempty_fintype V
  rw [hD.existsUnique_isKing_iff_exists_inDegree_eq_zero]
  exact exists_congr fun _ ↦ hD.inDegree_eq_zero_iff_forall_ne_adj

/-- If `k` is the unique king of a finite tournament `D`, then `k` beats every other vertex `u ≠ k`.
-/
theorem IsTournament.forall_ne_adj_of_unique_isKing {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k : V} (hk : ∀ u : V, D.IsKing u ↔ u = k) :
    ∀ u : V, u ≠ k → D.Adj k u := by
  cases nonempty_fintype V
  have hex : ∃! x : V, D.IsKing x := ⟨k, (hk k).mpr rfl, fun x hx ↦ (hk x).mp hx⟩
  obtain ⟨k', hk'⟩ := hD.unique_isKing_iff_forall_ne_adj.mp hex
  have hkk' : k' = k := (hk k').mp (hD.isKing_of_inDegree_eq_zero
    (hD.inDegree_eq_zero_iff_forall_ne_adj.mpr hk'))
  exact hkk' ▸ hk'

/-- If a vertex `k` of a finite tournament `D` beats every other vertex `u ≠ k`, then `k` is the
unique king of `D`. -/
theorem IsTournament.unique_isKing_of_forall_ne_adj {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k : V} (hk : ∀ u : V, u ≠ k → D.Adj k u) :
    ∀ u : V, D.IsKing u ↔ u = k := by
  cases nonempty_fintype V
  have hin0 : D.inDegree k = 0 := hD.inDegree_eq_zero_iff_forall_ne_adj.mpr hk
  exact fun u ↦ ⟨IsTournament.eq_of_isKing_of_inDegree_eq_zero hin0,
    fun heq ↦ heq ▸ hD.isKing_of_inDegree_eq_zero hin0⟩

/-- Pointwise equivalence for Maurer's unique-king theorem: `k` is the unique king of a finite
tournament `D` if and only if `k` beats every other vertex. -/
theorem IsTournament.forall_isKing_iff_eq_iff_forall_ne_adj {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsTournament) {k : V} :
    (∀ u : V, D.IsKing u ↔ u = k) ↔ ∀ u : V, u ≠ k → D.Adj k u :=
  ⟨hD.forall_ne_adj_of_unique_isKing, hD.unique_isKing_of_forall_ne_adj⟩

/-- If a vertex `k` of a finite tournament `D` beats every other vertex `u ≠ k`, then `k` is also
the unique strong king of `D`. -/
theorem IsTournament.unique_isStrongKing_of_forall_ne_adj {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {k : V} (hk : ∀ u : V, u ≠ k → D.Adj k u) :
    ∀ u : V, D.IsStrongKing u ↔ u = k := by
  have hin0 : D.inDegree k = 0 := hD.inDegree_eq_zero_iff_forall_ne_adj.mpr hk
  exact fun u ↦ ⟨fun hu ↦ IsTournament.eq_of_isKing_of_inDegree_eq_zero hin0 hu.isKing,
    fun heq ↦ heq ▸ hD.isStrongKing_of_inDegree_eq_zero hin0⟩

end MaurerUniqueKing

/-! ### 5. Sharpness and Nontrivial Small-Order Witnesses -/

section Witnesses

/-- Every vertex of the cyclic `3`-tournament `cycTournamentFinThree` (`0 → 1 → 2 → 0`) is a
strong king. -/
theorem isStrongKing_cycTournamentFinThree (v : Fin 3) :
    cycTournamentFinThree.IsStrongKing v := by
  rw [isStrongKing_iff]
  refine ⟨isKing_cycTournamentFinThree v, fun u huv ↦ ?_⟩
  rw [twoStepCount_eq_card_filter, twoStepCount_eq_card_filter]
  fin_cases v <;> fin_cases u <;> revert huv <;> decide

/-- **Sharpness of order `4` for non-strong kings**: in any finite tournament on at most `3`
vertices, every king is already a strong king. -/
theorem IsTournament.isStrongKing_of_isKing_of_card_le_three {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hcard : Fintype.card V ≤ 3) {v : V} (hv : D.IsKing v) :
    D.IsStrongKing v := by
  classical
  refine ⟨hv, fun u huv ↦ ?_⟩
  have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huv
  obtain ⟨w, hvw, hwu⟩ : ∃ w : V, D.Adj v w ∧ D.Adj w u := by
    rcases hv u with heq | hvu | htwo
    · exact (huv_ne heq).elim
    · exact (hD.isOriented.not_adj_symm huv hvu).elim
    · exact htwo
  have hpos : 0 < D.twoStepCount v u := twoStepCount_pos_iff_exists_adj.mpr ⟨w, hvw, hwu⟩
  have hzero : D.twoStepCount u v = 0 := by
    refine twoStepCount_eq_zero_iff.mpr fun z ⟨huz, hzv⟩ ↦ ?_
    have hvw_ne : v ≠ w := hD.isLoopless.ne_of_adj hvw
    have huw_ne : u ≠ w := (hD.isLoopless.ne_of_adj hwu).symm
    have hzu_ne : z ≠ u := (hD.isLoopless.ne_of_adj huz).symm
    have hzv_ne : z ≠ v := hD.isLoopless.ne_of_adj hzv
    by_cases hzw : z = w
    · exact hD.isOriented.not_adj_symm hwu (hzw ▸ huz)
    · have hsub : ({u, v, w, z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hcard4 : #({u, v, w, z} : Finset V) = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne, hzu_ne.symm]),
          Finset.card_insert_of_notMem (by simp [hvw_ne, hzv_ne.symm]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hzw]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [hcard4, Finset.card_univ] at hle
      omega
  omega

/-- A `4`-vertex tournament on `Fin 4` with arcs `0 → 1`, `1 → 2`, `1 → 3`, `2 → 0`, `3 → 0`,
and `2 → 3`, in which vertex `0` is a king (`0 → 1 → 2` and `0 → 1 → 3`) that fails to be a
strong king (`2 → 0` with `twoStepCount 2 0 = 1 = twoStepCount 0 2`). -/
@[expose] def unfairKingTournamentFinFour : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `Digraph.unfairKingTournamentFinFour`. -/
lemma unfairKingTournamentFinFour_def :
    unfairKingTournamentFinFour =
      ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
          (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 3)⟩ := rfl

/-- Adjacency characterization for `Digraph.unfairKingTournamentFinFour`. -/
@[simp, grind =] theorem unfairKingTournamentFinFour_adj (u v : Fin 4) :
    unfairKingTournamentFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 3) := .rfl

/-- Decidable adjacency instance for `unfairKingTournamentFinFour`. -/
instance instDecidableRelUnfairKingTournamentFinFourAdj :
    DecidableRel unfairKingTournamentFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 3)))

/-- `unfairKingTournamentFinFour` is a tournament on `Fin 4`. -/
theorem isTournament_unfairKingTournamentFinFour : unfairKingTournamentFinFour.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- Vertex `0` is a king of `unfairKingTournamentFinFour`. -/
theorem isKing_unfairKingTournamentFinFour_zero : unfairKingTournamentFinFour.IsKing 0 := by
  rw [isKing_iff]; intro w; fin_cases w <;> decide

/-- Vertex `0` is not a strong king of `unfairKingTournamentFinFour` (`2 → 0` has
`twoStepCount 2 0 = 1 = twoStepCount 0 2`). -/
theorem not_isStrongKing_unfairKingTournamentFinFour_zero :
    ¬ unfairKingTournamentFinFour.IsStrongKing 0 := by
  intro h0
  have hlt := h0.twoStepCount_lt (by decide : unfairKingTournamentFinFour.Adj 2 0)
  rw [twoStepCount_eq_card_filter, twoStepCount_eq_card_filter] at hlt
  revert hlt; decide

/-- Vertex `1` (maximum outdegree `2`) is a strong king of `unfairKingTournamentFinFour`. -/
theorem isStrongKing_unfairKingTournamentFinFour_one :
    unfairKingTournamentFinFour.IsStrongKing 1 := by
  rw [isTournament_unfairKingTournamentFinFour.isStrongKing_iff_forall_adj_twoStepCount_lt]
  intro u hu1
  rw [twoStepCount_eq_card_filter, twoStepCount_eq_card_filter]
  fin_cases u <;> revert hu1 <;> decide

/-- Nontrivial witness on `Fin 4`: there exists a tournament on `Fin 4` containing a vertex that
is a king without being a strong king. -/
theorem unfairKingFinFour :
    ∃ D : Digraph (Fin 4), D.IsTournament ∧ ∃ v : Fin 4, D.IsKing v ∧ ¬ D.IsStrongKing v :=
  ⟨unfairKingTournamentFinFour, isTournament_unfairKingTournamentFinFour, 0,
    isKing_unfairKingTournamentFinFour_zero, not_isStrongKing_unfairKingTournamentFinFour_zero⟩

end Witnesses
end Digraph
