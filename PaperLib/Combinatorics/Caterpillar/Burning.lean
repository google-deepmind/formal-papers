module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.BurningBounds

import PaperLib.Combinatorics.SimpleGraph.BurningBound
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Tactic.Linarith

/-!
# Caterpillar Ball Covering and Well-Burnability

This module proves the Hiller--Koster--Triesch ball-covering theorem for finite caterpillars and
derives the Burning Number Conjecture for all finite caterpillars, star graphs, and double stars
under standard Lean axioms:

1. **Caterpillar ball-cover theorem (`SimpleGraph.IsCaterpillar.exists_dist_le_of_card_le_sum`,
   `exists_iUnion_closedBallFinset_eq_univ_of_card_le_sum`,
   `exists_biUnion_closedBallFinset_eq_univ_of_card_le_sum`)**: for any finite caterpillar `T` on
   `W` and any nonempty finite set `R : Finset ℕ` of distinct radii satisfying
   `Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)`, there exist centers `c : ℕ → W` whose closed balls of
   radii `x ∈ R` cover `W`.
2. **Caterpillar burning bound and well-burnability
   (`SimpleGraph.IsCaterpillar.burningNumber_le_ceil_sqrt`,
   `SimpleGraph.IsCaterpillar.burningNumber_sub_one_sq_lt_card`,
   `SimpleGraph.IsCaterpillar.isWellBurnable`)**: every finite caterpillar satisfies
   `T.burningNumber ≤ ⌈Real.sqrt (Fintype.card W : ℝ)⌉₊`, equivalently
   `(T.burningNumber - 1) ^ 2 < Fintype.card W`, and is therefore well-burnable.
3. **Star, double-star, and sharpness witnesses (`SimpleGraph.isWellBurnable_starGraph`,
   `SimpleGraph.isWellBurnable_doubleStar`,
   `SimpleGraph.not_burningNumber_sq_le_card_pathGraph_two`)**: star graphs and double stars are
   well-burnable, and `pathGraph 2` witnesses that `T.burningNumber ^ 2 ≤ Fintype.card W` fails in
   general even for 2-vertex caterpillars (`4 > 2`).

## Main declarations

- `SimpleGraph.IsCaterpillar.exists_dist_le_of_card_le_sum`
- `SimpleGraph.IsCaterpillar.exists_iUnion_closedBallFinset_eq_univ_of_card_le_sum`
- `SimpleGraph.IsCaterpillar.exists_biUnion_closedBallFinset_eq_univ_of_card_le_sum`
- `SimpleGraph.IsCaterpillar.burningNumber_le_ceil_sqrt`
- `SimpleGraph.IsCaterpillar.burningNumber_sub_one_sq_lt_card`
- `SimpleGraph.IsCaterpillar.isWellBurnable`
- `SimpleGraph.isWellBurnable_starGraph`
- `SimpleGraph.isWellBurnable_doubleStar`
- `SimpleGraph.not_burningNumber_sq_le_card_pathGraph_two`

## References

* Dhanyamol Antony, Anita Das, Shirish Gosavi, Dalu Jacob, Shashanka Kulamarva, *Spanning
  caterpillar in biconvex bipartite graphs*, arXiv:2312.10956 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

universe u

section PrivateHelpers

private lemma ceil_sqrt_natCast_le_iff {n k : ℕ} : ⌈Real.sqrt (n : ℝ)⌉₊ ≤ k ↔ n ≤ k ^ 2 := by
  rw [Nat.ceil_le, Real.sqrt_le_iff]
  simp only [Nat.cast_nonneg, true_and]
  exact_mod_cast Iff.rfl

private lemma lt_ceil_sqrt_natCast_iff {n k : ℕ} : k < ⌈Real.sqrt (n : ℝ)⌉₊ ↔ k ^ 2 < n := by
  rw [← not_le, ceil_sqrt_natCast_le_iff, not_le]

private lemma sum_range_two_mul_add_one (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; ring

private lemma dist_val_le_induce {W : Type*} {T : SimpleGraph W} {S : Set W}
    (hS : (T.induce S).Connected) (u v : S) :
    T.dist u.val v.val ≤ (T.induce S).dist u v := by
  obtain ⟨q, -, hq_len⟩ := hS.exists_path_of_dist u v
  rw [← hq_len]
  exact (dist_le (q.map (Embedding.induce S).toHom)).trans_eq (q.length_map _)

private lemma peel_bridgeCut_cover {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsCaterpillar) {R : Finset ℕ} (hcard2 : 2 ≤ R.card)
    (hcard : Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)) {S : Set W} {a b center : W}
    (hcut : T.IsBridgeCut S a b) {t : ℕ} (ht_mem : t ∈ R)
    (hcov_S : ∀ z ∈ S, T.dist center z ≤ t) (hsize : 2 * t + 1 ≤ S.ncard)
    (ih : ∀ {W' : Type u} [Fintype W'] {T' : SimpleGraph W'}, T'.IsCaterpillar →
      ∀ {R' : Finset ℕ}, R'.card = R.card - 1 → R'.Nonempty →
      Fintype.card W' ≤ ∑ x ∈ R', (2 * x + 1) →
      ∃ c' : ℕ → W', ∀ z : W', ∃ x ∈ R', T'.dist (c' x) z ≤ x) :
    ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  classical
  have hbridge : T.bridgeReachSet b a = Sᶜ :=
    hcut.compl.bridgeReachSet_eq hT.isTree.connected
  have hSc_tree : (T.induce Sᶜ).IsTree :=
    hbridge ▸ hT.isTree.isTree_induce_bridgeReachSet b a
  have hSc_cat : (T.induce Sᶜ).IsCaterpillar :=
    ⟨hSc_tree, hT.isCaterpillarForest.induce Sᶜ⟩
  let R' : Finset ℕ := R.erase t
  have hR'_card : R'.card = R.card - 1 := Finset.card_erase_of_mem ht_mem
  have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by omega)
  have hpart : S.ncard + Sᶜ.ncard = Fintype.card W := by
    have h := Set.ncard_add_ncard_compl S
    rwa [Nat.card_eq_fintype_card] at h
  have hcard_Sc_eq : Fintype.card (Sᶜ : Set W) = Sᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_split : ∑ x ∈ R, (2 * x + 1) = (2 * t + 1) + ∑ x ∈ R', (2 * x + 1) :=
    (Finset.add_sum_erase R (fun x ↦ 2 * x + 1) ht_mem).symm
  have hcard_Sc : Fintype.card (Sᶜ : Set W) ≤ ∑ x ∈ R', (2 * x + 1) := by omega
  obtain ⟨c', hc'⟩ := ih hSc_cat hR'_card hR'_ne hcard_Sc
  refine ⟨fun x ↦ if x = t then center else (c' x).val, fun z ↦ ?_⟩
  by_cases hz : z ∈ S
  · exact ⟨t, ht_mem, by simp [hcov_S z hz]⟩
  · obtain ⟨x, hxR', hdist⟩ := hc' ⟨z, hz⟩
    have hxt : x ≠ t := Finset.ne_of_mem_erase hxR'
    have hxR : x ∈ R := Finset.mem_of_mem_erase hxR'
    refine ⟨x, hxR, ?_⟩
    simp only [hxt, ↓reduceIte]
    exact (dist_val_le_induce hSc_tree.connected (c' x) ⟨z, hz⟩).trans hdist

end PrivateHelpers

section SpineCoverHelpers

private noncomputable def spineVert {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) (i : ℕ) : W :=
  if hi : i < m then (e.symm ⟨i, hi⟩).val else (e.symm ⟨0, hm⟩).val

private lemma spineVert_eq {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    spineVert e hm i = (e.symm ⟨i, hi⟩).val := by
  simp [spineVert, hi]

private lemma spineVert_mem_compl {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    spineVert e hm i ∈ T.leafSetᶜ := by
  rw [spineVert_eq e hm hi]
  exact (e.symm ⟨i, hi⟩).property

private lemma spineVert_not_isLeaf {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    ¬ T.IsLeaf (spineVert e hm i) :=
  spineVert_mem_compl e hm hi

private lemma spineVert_inj {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {i j : ℕ} (hi : i < m)
    (hj : j < m) (heq : spineVert e hm i = spineVert e hm j) : i = j := by
  rw [spineVert_eq e hm hi, spineVert_eq e hm hj] at heq
  exact congrArg Fin.val (e.symm.injective (Subtype.ext heq))

private lemma spineVert_adj_iff {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {i j : ℕ} (hi : i < m)
    (hj : j < m) :
    T.Adj (spineVert e hm i) (spineVert e hm j) ↔ i + 1 = j ∨ j + 1 = i := by
  rw [spineVert_eq e hm hi, spineVert_eq e hm hj]
  change (T.induce T.leafSetᶜ).Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) ↔ _
  rw [e.symm.map_rel_iff, pathGraph_adj]

private lemma dist_spineVert_le {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {i j : ℕ} (hi : i < m)
    (hj : j < m) :
    T.dist (spineVert e hm i) (spineVert e hm j) ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  have hconn : (T.induce T.leafSetᶜ).Connected := by
    have hpc := (isTree_pathGraph.mpr hm.ne').connected
    exact (e.symm.connected_iff).mp hpc
  have hle := dist_val_le_induce hconn (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
  rw [e.symm.dist_eq, dist_pathGraph] at hle
  simpa [spineVert_eq e hm hi, spineVert_eq e hm hj] using hle

private noncomputable def spineBucket {W : Type*} (T : SimpleGraph W) {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) (j : ℕ) : Set W :=
  insert (spineVert e hm j) (T.leafNeighbors (spineVert e hm j))

private lemma dist_spineVert_mem_spineBucket_le {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (hconn : T.Connected) (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m)
    {i j : ℕ} (hi : i < m) (hj : j < m) {z : W} (hz : z ∈ spineBucket T e hm j) :
    T.dist (spineVert e hm i) z ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) + 1 := by
  have hd_ij := dist_spineVert_le e hm hi hj
  rcases Set.mem_insert_iff.mp hz with rfl | hzL
  · omega
  · have hdz : T.dist (spineVert e hm j) z = 1 := dist_eq_one_iff_adj.mpr hzL.1
    have htri : T.dist (spineVert e hm i) z ≤
        T.dist (spineVert e hm i) (spineVert e hm j) + T.dist (spineVert e hm j) z :=
      hconn.dist_triangle
    omega

private lemma mem_spineBucket_exists {W : Type*} [Finite W] {T : SimpleGraph W}
    (hconn : T.Connected) (h3 : 3 ≤ Nat.card W) {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) (z : W) :
    ∃ j < m, z ∈ spineBucket T e hm j := by
  classical
  by_cases hz : T.IsLeaf z
  · have hz_leaf : T.IsLeaf z := hz
    obtain ⟨u, hzu, _⟩ := hz_leaf
    have hu_nl : T.IsNonLeaf u := hconn.isNonLeaf_of_adj_isLeaf h3 hzu.symm hz
    have hu_compl : u ∈ T.leafSetᶜ := hu_nl.not_isLeaf
    let j := (e ⟨u, hu_compl⟩).val
    have hj : j < m := (e ⟨u, hu_compl⟩).isLt
    have hu_eq : spineVert e hm j = u := by
      rw [spineVert_eq e hm hj]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨u, hu_compl⟩)
    refine ⟨j, hj, Set.mem_insert_of_mem _ ?_⟩
    rw [mem_leafNeighbors_iff, hu_eq]
    exact ⟨hzu.symm, hz⟩
  · have hz_compl : z ∈ T.leafSetᶜ := hz
    let j := (e ⟨z, hz_compl⟩).val
    have hj : j < m := (e ⟨z, hz_compl⟩).isLt
    have hz_eq : spineVert e hm j = z := by
      rw [spineVert_eq e hm hj]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz_compl⟩)
    exact ⟨j, hj, hz_eq ▸ Set.mem_insert _ _⟩

private lemma disjoint_spineBucket {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {i j : ℕ} (hi : i < m)
    (hj : j < m) (hij : i ≠ j) :
    Disjoint (spineBucket T e hm i) (spineBucket T e hm j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases Set.mem_insert_iff.mp hxi with rfl | hxiL <;>
    rcases Set.mem_insert_iff.mp hxj with hxj' | hxjL
  · exact hij (spineVert_inj e hm hi hj hxj')
  · exact spineVert_not_isLeaf e hm hi hxjL.2
  · exact spineVert_not_isLeaf e hm hj (hxj'.symm ▸ hxiL.2)
  · have hne : spineVert e hm i ≠ spineVert e hm j :=
      fun heq ↦ hij (spineVert_inj e hm hi hj heq)
    exact Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hne) hxiL hxjL

private noncomputable def spinePrefix {W : Type*} (T : SimpleGraph W) {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) (t : ℕ) : Set W :=
  ⋃ j ∈ Finset.range (t + 1), spineBucket T e hm j

private lemma mem_spinePrefix_iff {W : Type*} {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {t : ℕ} {z : W} :
    z ∈ spinePrefix T e hm t ↔ ∃ j ≤ t, z ∈ spineBucket T e hm j := by
  simp only [spinePrefix, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, hj, hmem⟩; exact ⟨j, by omega, hmem⟩
  · rintro ⟨j, hj, hmem⟩; exact ⟨j, by omega, hmem⟩

private lemma spinePrefix_succ {W : Type*} (T : SimpleGraph W) {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) (t : ℕ) :
    spinePrefix T e hm (t + 1) =
      spinePrefix T e hm t ∪ spineBucket T e hm (t + 1) := by
  ext z
  simp only [mem_spinePrefix_iff, Set.mem_union]
  constructor
  · rintro ⟨j, hj, hmem⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact Or.inr hmem
    · exact Or.inl ⟨j, by omega, hmem⟩
  · rintro (⟨j, hj, hmem⟩ | hmem)
    · exact ⟨j, by omega, hmem⟩
    · exact ⟨t + 1, le_rfl, hmem⟩

private lemma isBridgeCut_spinePrefix {W : Type*} [Finite W] {T : SimpleGraph W}
    (hconn : T.Connected) (h3 : 3 ≤ Nat.card W) {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {t : ℕ} (ht : t + 1 < m) :
    T.IsBridgeCut (spinePrefix T e hm t) (spineVert e hm t) (spineVert e hm (t + 1)) := by
  rw [isBridgeCut_def]
  refine ⟨(spineVert_adj_iff e hm (by omega) ht).mpr (Or.inl rfl),
    (mem_spinePrefix_iff e hm).mpr ⟨t, le_rfl, Set.mem_insert _ _⟩, ?_, ?_⟩
  · intro hmem
    obtain ⟨j, hj, hj_mem⟩ := (mem_spinePrefix_iff e hm).mp hmem
    have hdisj := disjoint_spineBucket e hm (by omega : j < m) ht (by omega)
    exact Set.disjoint_left.mp hdisj hj_mem (Set.mem_insert _ _)
  · intro a b hab ha hb
    obtain ⟨j, hj, ha_mem⟩ := (mem_spinePrefix_iff e hm).mp ha
    obtain ⟨k, hk, hb_mem⟩ := mem_spineBucket_exists hconn h3 e hm b
    have htk : t + 1 ≤ k := by
      by_contra hlt
      exact hb ((mem_spinePrefix_iff e hm).mpr ⟨k, by omega, hb_mem⟩)
    rcases Set.mem_insert_iff.mp ha_mem with rfl | haL
    · rcases Set.mem_insert_iff.mp hb_mem with rfl | hbL
      · have hadj := (spineVert_adj_iff e hm (by omega : j < m) hk).mp hab
        have hjt : j = t := by omega
        have hkt : k = t + 1 := by omega
        exact ⟨congrArg (spineVert e hm) hjt, congrArg (spineVert e hm) hkt⟩
      · exfalso
        have heq : spineVert e hm j = spineVert e hm k := hbL.2.eq_of_adj hab.symm hbL.1.symm
        have hjk : j = k := spineVert_inj e hm (by omega) hk heq
        omega
    · exfalso
      have heq : b = spineVert e hm j := haL.2.eq_of_adj hab haL.1.symm
      exact hb ((mem_spinePrefix_iff e hm).mpr ⟨j, hj, heq ▸ Set.mem_insert _ _⟩)

private lemma ncard_spineBucket {W : Type*} [Finite W] {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) {j : ℕ} (hj : j < m) :
    (spineBucket T e hm j).ncard = 1 + (T.leafNeighbors (spineVert e hm j)).ncard := by
  have hnot : spineVert e hm j ∉ T.leafNeighbors (spineVert e hm j) := fun h ↦
    spineVert_not_isLeaf e hm hj h.2
  rw [spineBucket, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  omega

private lemma ncard_spinePrefix {W : Type*} [Finite W] {T : SimpleGraph W} {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) :
    ∀ t < m, (spinePrefix T e hm t).ncard =
      (t + 1) + ∑ j ∈ Finset.range (t + 1), (T.leafNeighbors (spineVert e hm j)).ncard
  | 0, h0 => by
    have h0eq : spinePrefix T e hm 0 = spineBucket T e hm 0 := by
      ext z
      simp [mem_spinePrefix_iff]
    rw [h0eq, ncard_spineBucket e hm h0, Finset.range_one, Finset.sum_singleton]
  | t + 1, ht => by
    have hdisj : Disjoint (spinePrefix T e hm t) (spineBucket T e hm (t + 1)) := by
      rw [Set.disjoint_left]
      intro z hzp hzb
      obtain ⟨j, hj, hzj⟩ := (mem_spinePrefix_iff e hm).mp hzp
      exact Set.disjoint_left.mp (disjoint_spineBucket e hm (by omega) ht (by omega)) hzj hzb
    rw [spinePrefix_succ, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_spinePrefix e hm t (by omega), ncard_spineBucket e hm ht]
    rw [Finset.sum_range_succ (fun j ↦ (T.leafNeighbors (spineVert e hm j)).ncard) (t + 1)]
    omega

private lemma nonempty_leafNeighbors_spineVert_zero {W : Type*} [Finite W]
    {T : SimpleGraph W} (hconn : T.Connected) (h3 : 3 ≤ Nat.card W) {m : ℕ}
    (e : T.induce T.leafSetᶜ ≃g pathGraph m) (hm : 0 < m) :
    (T.leafNeighbors (spineVert e hm 0)).Nonempty := by
  have hnt : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hnl : T.IsNonLeaf (spineVert e hm 0) :=
    (isNonLeaf_iff_not_isLeaf hconn).mpr (spineVert_not_isLeaf e hm hm)
  obtain ⟨a, ha, b, hb, hab⟩ := hnl
  by_cases hal : T.IsLeaf a
  · exact ⟨a, ha, hal⟩
  · by_cases hbl : T.IsLeaf b
    · exact ⟨b, hb, hbl⟩
    · exfalso
      have ha' : a ∈ T.leafSetᶜ := hal
      have hb' : b ∈ T.leafSetᶜ := hbl
      have hadj_a : (T.induce T.leafSetᶜ).Adj (e.symm ⟨0, hm⟩) ⟨a, ha'⟩ := by
        simpa [spineVert_eq e hm hm] using ha
      have hadj_b : (T.induce T.leafSetᶜ).Adj (e.symm ⟨0, hm⟩) ⟨b, hb'⟩ := by
        simpa [spineVert_eq e hm hm] using hb
      have hpa : (pathGraph m).Adj ⟨0, hm⟩ (e ⟨a, ha'⟩) := by
        simpa using e.map_adj_iff.mpr hadj_a
      have hpb : (pathGraph m).Adj ⟨0, hm⟩ (e ⟨b, hb'⟩) := by
        simpa using e.map_adj_iff.mpr hadj_b
      simp only [pathGraph_adj] at hpa hpb
      have heq_e : e ⟨a, ha'⟩ = e ⟨b, hb'⟩ := Fin.ext (by omega)
      exact hab (congrArg Subtype.val (e.injective heq_e))

end SpineCoverHelpers

section CaterpillarCoverProof

private lemma cat_exists_dist_cover_card_ge_three {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsCaterpillar) (h3 : 3 ≤ Fintype.card W)
    {R : Finset ℕ} (hR : R.Nonempty) (hcard2 : 2 ≤ R.card) (h0 : 0 ∉ R)
    (hcard : Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1))
    (ih : ∀ {W' : Type u} [Fintype W'] {T' : SimpleGraph W'}, T'.IsCaterpillar →
      ∀ {R' : Finset ℕ}, R'.card = R.card - 1 → R'.Nonempty →
      Fintype.card W' ≤ ∑ x ∈ R', (2 * x + 1) →
      ∃ c' : ℕ → W', ∀ z : W', ∃ x ∈ R', T'.dist (c' x) z ≤ x) :
    ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  classical
  have hconn : T.Connected := hT.isTree.connected
  have h3' : 3 ≤ Nat.card W := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨v₀, hv₀⟩ := hconn.exists_isNonLeaf h3'
  set m := T.leafSetᶜ.ncard
  have hm : 0 < m :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀.not_isLeaf⟩
  obtain ⟨_, ⟨e⟩⟩ :=
    (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet T).mp hT
  set r₁ := R.min' hR
  set r₂ := R.max' hR
  have hr₁_mem : r₁ ∈ R := Finset.min'_mem R hR
  have hr₂_mem : r₂ ∈ R := Finset.max'_mem R hR
  have hr₁_pos : 1 ≤ r₁ := by
    have hne0 : r₁ ≠ 0 := fun h ↦ h0 (h ▸ hr₁_mem)
    omega
  have hr₁_lt_r₂ : r₁ < r₂ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have ha1 := Finset.min'_le R a ha
    have ha2 := Finset.le_max' R a ha
    have hb1 := Finset.min'_le R b hb
    have hb2 := Finset.le_max' R b hb
    omega
  by_cases hm_small : m < 2 * r₂
  · let k := min (r₂ - 1) (m - 1)
    have hk_lt : k < m := by omega
    refine ⟨fun _ ↦ spineVert e hm k, fun z ↦ ⟨r₂, hr₂_mem, ?_⟩⟩
    obtain ⟨j, hj, hz_mem⟩ := mem_spineBucket_exists hconn h3' e hm z
    have hdist := dist_spineVert_mem_spineBucket_le hconn e hm hk_lt hj hz_mem
    have hdiff : Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r₂ - 1 := by omega
    dsimp only
    omega
  · have hm_ge : 2 * r₂ ≤ m := by omega
    have hL0 : 1 ≤ (T.leafNeighbors (spineVert e hm 0)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr
        (nonempty_leafNeighbors_spineVert_zero hconn h3' e hm)
    by_cases h4a : 2 * r₁ + 1 ≤ (spinePrefix T e hm (2 * r₁ - 2)).ncard
    · have ht_lt : (2 * r₁ - 2) + 1 < m := by omega
      have hcut := isBridgeCut_spinePrefix hconn h3' e hm ht_lt
      have hcov_S : ∀ z ∈ spinePrefix T e hm (2 * r₁ - 2),
          T.dist (spineVert e hm (r₁ - 1)) z ≤ r₁ := fun z hz ↦ by
        obtain ⟨j, hj, hzj⟩ := (mem_spinePrefix_iff e hm).mp hz
        have hdist := dist_spineVert_mem_spineBucket_le hconn e hm
          (by omega : r₁ - 1 < m) (by omega : j < m) hzj
        have hdiff : Int.natAbs (((r₁ - 1 : ℕ) : ℤ) - (j : ℤ)) ≤ r₁ - 1 := by omega
        omega
      exact peel_bridgeCut_cover hT hcard2 hcard hcut hr₁_mem hcov_S h4a ih
    · by_cases h4b : T.leafNeighbors (spineVert e hm (2 * r₁ - 1)) = ∅
      · have ht_lt : (2 * r₁ - 1) + 1 < m := by omega
        have hcut := isBridgeCut_spinePrefix hconn h3' e hm ht_lt
        have hnc := ncard_spinePrefix e hm (2 * r₁ - 1) (by omega)
        have h0_mem : 0 ∈ Finset.range (2 * r₁ - 1 + 1) :=
          Finset.mem_range.mpr (by omega)
        have hL0_le : (T.leafNeighbors (spineVert e hm 0)).ncard ≤
            ∑ j ∈ Finset.range (2 * r₁ - 1 + 1),
              (T.leafNeighbors (spineVert e hm j)).ncard :=
          Finset.single_le_sum (f := fun j ↦ (T.leafNeighbors (spineVert e hm j)).ncard)
            (fun _ _ ↦ Nat.zero_le _) h0_mem
        have hsize : 2 * r₁ + 1 ≤ (spinePrefix T e hm (2 * r₁ - 1)).ncard := by omega
        have hcov_S : ∀ z ∈ spinePrefix T e hm (2 * r₁ - 1),
            T.dist (spineVert e hm (r₁ - 1)) z ≤ r₁ := fun z hz ↦ by
          obtain ⟨j, hj, hzj⟩ := (mem_spinePrefix_iff e hm).mp hz
          rcases Nat.eq_or_lt_of_le hj with rfl | hj_lt
          · have hzj' : z = spineVert e hm (2 * r₁ - 1) := by
              simpa [spineBucket, h4b] using hzj
            subst hzj'
            have hdist := dist_spineVert_le e hm (by omega : r₁ - 1 < m)
              (by omega : 2 * r₁ - 1 < m)
            have hdiff : Int.natAbs (((r₁ - 1 : ℕ) : ℤ) - ((2 * r₁ - 1 : ℕ) : ℤ)) ≤ r₁ := by
              omega
            omega
          · have hdist := dist_spineVert_mem_spineBucket_le hconn e hm
              (by omega : r₁ - 1 < m) (by omega : j < m) hzj
            have hdiff : Int.natAbs (((r₁ - 1 : ℕ) : ℤ) - (j : ℤ)) ≤ r₁ - 1 := by omega
            omega
        exact peel_bridgeCut_cover hT hcard2 hcard hcut hr₁_mem hcov_S hsize ih
      · have hL_ne : (T.leafNeighbors (spineVert e hm (2 * r₁ - 1))).Nonempty :=
          Set.ne_empty_iff_nonempty.mp h4b
        have hL1 : 1 ≤ (T.leafNeighbors (spineVert e hm (2 * r₁ - 1))).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr hL_ne
        have ht_lt : (2 * r₂ - 2) + 1 < m := by omega
        have hcut := isBridgeCut_spinePrefix hconn h3' e hm ht_lt
        have hnc := ncard_spinePrefix e hm (2 * r₂ - 2) (by omega)
        have h0_ne : (0 : ℕ) ≠ 2 * r₁ - 1 := by omega
        have hsub : ({0, 2 * r₁ - 1} : Finset ℕ) ⊆ Finset.range (2 * r₂ - 2 + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        have hsum_pair :
            (T.leafNeighbors (spineVert e hm 0)).ncard +
                (T.leafNeighbors (spineVert e hm (2 * r₁ - 1))).ncard ≤
              ∑ j ∈ Finset.range (2 * r₂ - 2 + 1),
                (T.leafNeighbors (spineVert e hm j)).ncard := by
          calc
            (T.leafNeighbors (spineVert e hm 0)).ncard +
                (T.leafNeighbors (spineVert e hm (2 * r₁ - 1))).ncard
              = ∑ j ∈ ({0, 2 * r₁ - 1} : Finset ℕ),
                  (T.leafNeighbors (spineVert e hm j)).ncard := by
                  rw [Finset.sum_pair h0_ne]
            _ ≤ ∑ j ∈ Finset.range (2 * r₂ - 2 + 1),
                  (T.leafNeighbors (spineVert e hm j)).ncard :=
                  Finset.sum_le_sum_of_subset hsub
        have hsize : 2 * r₂ + 1 ≤ (spinePrefix T e hm (2 * r₂ - 2)).ncard := by omega
        have hcov_S : ∀ z ∈ spinePrefix T e hm (2 * r₂ - 2),
            T.dist (spineVert e hm (r₂ - 1)) z ≤ r₂ := fun z hz ↦ by
          obtain ⟨j, hj, hzj⟩ := (mem_spinePrefix_iff e hm).mp hz
          have hdist := dist_spineVert_mem_spineBucket_le hconn e hm
            (by omega : r₂ - 1 < m) (by omega : j < m) hzj
          have hdiff : Int.natAbs (((r₂ - 1 : ℕ) : ℤ) - (j : ℤ)) ≤ r₂ - 1 := by omega
          omega
        exact peel_bridgeCut_cover hT hcard2 hcard hcut hr₂_mem hcov_S hsize ih

private lemma cat_exists_dist_cover :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] {T : SimpleGraph W}, T.IsCaterpillar →
      ∀ {R : Finset ℕ}, R.card = n → R.Nonempty →
      Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1) →
      ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x
  | 0, _, _, _, _, _, hcard_eq, hR, _ =>
      (Finset.card_ne_zero.mpr hR hcard_eq).elim
  | 1, W, _, T, hT, R, hcard_eq, _, hcard => by
      classical
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hcard_eq
      simp only [Finset.sum_singleton] at hcard
      have huniv : (Finset.univ : Finset W).Nonempty :=
        Finset.univ_nonempty_iff.mpr hT.isTree.connected.nonempty
      obtain ⟨⟨u₀, v₀⟩, -, huv_max⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.univ)
        (fun p : W × W ↦ T.dist p.1 p.2) (huniv.product huniv)
      have hd_max : ∀ a b : W, T.dist a b ≤ T.dist u₀ v₀ := fun a b ↦
        huv_max (a, b) (Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩)
      have hnodup := (hT.isTree.uniquePath_isPath u₀ v₀).support_nodup.length_le_card
      rw [Walk.length_support, hT.isTree.uniquePath_length_eq_dist] at hnodup
      refine ⟨fun _ ↦ (hT.isTree.uniquePath u₀ v₀).getVert (T.dist u₀ v₀ / 2),
        fun z ↦ ⟨r, Finset.mem_singleton_self r, ?_⟩⟩
      have hj := hT.isTree.dist_uniquePath_getVert_half_le hd_max z
      dsimp only
      omega
  | n + 2, W, _, T, hT, R, hcard_eq, hR, hcard => by
      classical
      have hcard2 : 2 ≤ R.card := by omega
      have ih : ∀ {W' : Type u} [Fintype W'] {T' : SimpleGraph W'}, T'.IsCaterpillar →
          ∀ {R' : Finset ℕ}, R'.card = R.card - 1 → R'.Nonempty →
          Fintype.card W' ≤ ∑ x ∈ R', (2 * x + 1) →
          ∃ c' : ℕ → W', ∀ z : W', ∃ x ∈ R', T'.dist (c' x) z ≤ x := by
        intro W' _ T' hT' R' hR'c hR'ne hW'
        exact cat_exists_dist_cover (n + 1) hT' (by omega) hR'ne hW'
      by_cases hW2 : Fintype.card W ≤ 2
      · obtain ⟨w₀⟩ := hT.isTree.connected.nonempty
        set r₂ := R.max' hR
        have hr₂_mem : r₂ ∈ R := Finset.max'_mem R hR
        have hr₂_pos : 1 ≤ r₂ := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
          have ha2 := Finset.le_max' R a ha
          have hb2 := Finset.le_max' R b hb
          omega
        refine ⟨fun _ ↦ w₀, fun z ↦ ⟨r₂, hr₂_mem, ?_⟩⟩
        have hnodup := (hT.isTree.uniquePath_isPath w₀ z).support_nodup.length_le_card
        rw [Walk.length_support, hT.isTree.uniquePath_length_eq_dist] at hnodup
        dsimp only
        omega
      · have h3 : 3 ≤ Fintype.card W := by omega
        by_cases h0 : 0 ∈ R
        · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨w, hdeg⟩ := hT.isTree.exists_vert_degree_one_of_nontrivial
          have hw_leaf : T.IsLeaf w := isLeaf_iff_degree_eq_one.mpr hdeg
          obtain ⟨u, hwu, huniq⟩ := hw_leaf
          have hcut : T.IsBridgeCut ({w} : Set W) w u := by
            rw [isBridgeCut_def]
            refine ⟨hwu, rfl, T.ne_of_adj hwu.symm, fun a b hab ha _ ↦ ?_⟩
            rw [Set.mem_singleton_iff] at ha
            subst ha
            exact ⟨rfl, huniq b hab⟩
          have hcov_S : ∀ z ∈ ({w} : Set W), T.dist w z ≤ 0 := fun z hz ↦ by
            rw [Set.mem_singleton_iff.mp hz, dist_self]
          have hsize : 2 * 0 + 1 ≤ ({w} : Set W).ncard := by simp
          exact peel_bridgeCut_cover hT hcard2 hcard hcut h0 hcov_S hsize ih
        · exact cat_exists_dist_cover_card_ge_three hT h3 hR hcard2 h0 hcard ih

end CaterpillarCoverProof

section PublicAPI

/-- **Hiller--Koster--Triesch Caterpillar Ball-Cover Theorem (distance form)**: for any finite
caterpillar `T` on `W` and any nonempty finite set `R : Finset ℕ` of distinct radii satisfying
`Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)`, there exist centers `c : ℕ → W` such that every vertex
`z : W` lies within `T.dist (c x) z ≤ x` for some `x ∈ R`. -/
theorem IsCaterpillar.exists_dist_le_of_card_le_sum {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsCaterpillar) {R : Finset ℕ} (hR : R.Nonempty)
    (hcard : Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)) :
    ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x :=
  cat_exists_dist_cover R.card hT rfl hR hcard

/-- **Hiller--Koster--Triesch Caterpillar Ball-Cover Theorem (`Set.iUnion` form)**: for any finite
caterpillar `T` and any nonempty finite set `R : Finset ℕ` of distinct radii satisfying
`Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)`, there exist centers `c : ℕ → W` whose closed balls of
radii `x ∈ R` cover `Set.univ`. -/
theorem IsCaterpillar.exists_iUnion_closedBallFinset_eq_univ_of_card_le_sum {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsCaterpillar) {R : Finset ℕ} (hR : R.Nonempty)
    (hcard : Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)) :
    ∃ c : ℕ → W, (⋃ x ∈ R, (T.closedBallFinset (c x) x : Set W)) = Set.univ := by
  obtain ⟨c, hc⟩ := hT.exists_dist_le_of_card_le_sum hR hcard
  refine ⟨c, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  obtain ⟨x, hxR, hdist⟩ := hc z
  exact Set.mem_biUnion hxR
    (Finset.mem_coe.mpr (hT.isTree.connected.mem_closedBallFinset_iff.mpr hdist))

/-- **Hiller--Koster--Triesch Caterpillar Ball-Cover Theorem (`Finset.biUnion` form)**: for any
finite caterpillar `T` and any nonempty finite set `R : Finset ℕ` of distinct radii satisfying
`Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)`, there exist centers `c : ℕ → W` with
`R.biUnion (fun x ↦ T.closedBallFinset (c x) x) = Finset.univ`. -/
theorem IsCaterpillar.exists_biUnion_closedBallFinset_eq_univ_of_card_le_sum {W : Type*}
    [Fintype W] [DecidableEq W] {T : SimpleGraph W} (hT : T.IsCaterpillar) {R : Finset ℕ}
    (hR : R.Nonempty) (hcard : Fintype.card W ≤ ∑ x ∈ R, (2 * x + 1)) :
    ∃ c : ℕ → W, R.biUnion (fun x ↦ T.closedBallFinset (c x) x) = Finset.univ := by
  obtain ⟨c, hc⟩ := hT.exists_dist_le_of_card_le_sum hR hcard
  refine ⟨c, Finset.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  obtain ⟨x, hxR, hdist⟩ := hc z
  exact Finset.mem_biUnion.mpr ⟨x, hxR, hT.isTree.connected.mem_closedBallFinset_iff.mpr hdist⟩

/-- **Caterpillar Burning Number Bound**: every finite caterpillar `T` on `W` satisfies
`T.burningNumber ≤ ⌈Real.sqrt (Fintype.card W : ℝ)⌉₊`. -/
theorem IsCaterpillar.burningNumber_le_ceil_sqrt {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsCaterpillar) : T.burningNumber ≤ ⌈Real.sqrt (Fintype.card W : ℝ)⌉₊ := by
  classical
  have hne : Nonempty W := hT.isTree.connected.nonempty
  set k := ⌈Real.sqrt (Fintype.card W : ℝ)⌉₊
  have hcard_pos : 0 < Fintype.card W := Fintype.card_pos
  have hk_pos : 0 < k := by
    rw [Nat.ceil_pos, Real.sqrt_pos]
    exact_mod_cast hcard_pos
  have hR : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr hk_pos.ne'
  have hcard_le_sq : Fintype.card W ≤ k ^ 2 := ceil_sqrt_natCast_le_iff.mp le_rfl
  have hsum : Fintype.card W ≤ ∑ x ∈ Finset.range k, (2 * x + 1) := by
    rwa [sum_range_two_mul_add_one]
  obtain ⟨c, hcov⟩ := hT.exists_biUnion_closedBallFinset_eq_univ_of_card_le_sum hR hsum
  have hseq : T.IsBurningSeq k (fun i : Fin k ↦ c (k - 1 - i.val)) := by
    rw [isBurningSeq_iff]
    intro y
    have hy : y ∈ (Finset.range k).biUnion (fun x ↦ T.closedBallFinset (c x) x) := by
      rw [hcov]; exact Finset.mem_univ y
    obtain ⟨x, hx_mem, hxy⟩ := Finset.mem_biUnion.mp hy
    rw [Finset.mem_range] at hx_mem
    refine ⟨⟨k - 1 - x, by omega⟩, ?_⟩
    have hsub : k - 1 - (k - 1 - x) = x := by omega
    simp only [hsub]
    exact mem_closedBallFinset.mp hxy
  exact T.burningNumber_le_of_isBurningSeq hseq

/-- **Caterpillar Burning Number Squared Bound**: every finite caterpillar `T` on `W` satisfies
`(T.burningNumber - 1) ^ 2 < Fintype.card W`. -/
theorem IsCaterpillar.burningNumber_sub_one_sq_lt_card {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsCaterpillar) :
    (T.burningNumber - 1) ^ 2 < Fintype.card W := by
  have hne : Nonempty W := hT.isTree.connected.nonempty
  have hpos : 1 ≤ T.burningNumber := T.burningNumber_pos
  have hlt : T.burningNumber - 1 < ⌈Real.sqrt (Fintype.card W : ℝ)⌉₊ := by
    have hceil := hT.burningNumber_le_ceil_sqrt
    omega
  exact lt_ceil_sqrt_natCast_iff.mp hlt

/-- **Burning Number Conjecture for Caterpillars**: every finite caterpillar is well-burnable. -/
theorem IsCaterpillar.isWellBurnable {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsCaterpillar) : T.IsWellBurnable := by
  rw [isWellBurnable_iff]
  exact hT.burningNumber_le_ceil_sqrt

/-- Every finite star graph `starGraph r` is well-burnable. -/
theorem isWellBurnable_starGraph {V : Type*} [Fintype V] (r : V) :
    (starGraph r).IsWellBurnable :=
  (isCaterpillar_starGraph r).isWellBurnable

/-- Every double star `doubleStar m n` is well-burnable. -/
theorem isWellBurnable_doubleStar (m n : ℕ) : (doubleStar m n).IsWellBurnable :=
  (isCaterpillar_doubleStar m n).isWellBurnable

/-- Sharpness witness for `SimpleGraph.IsCaterpillar.burningNumber_sub_one_sq_lt_card`: the
two-vertex caterpillar `pathGraph 2` violates `T.burningNumber ^ 2 ≤ Fintype.card W`
(`(pathGraph 2).burningNumber ^ 2 = 4 > 2`). -/
theorem not_burningNumber_sq_le_card_pathGraph_two :
    ¬ ((pathGraph 2).burningNumber ^ 2 ≤ Fintype.card (Fin 2)) := by
  rw [burningNumber_pathGraph_two, Fintype.card_fin]
  decide

end PublicAPI

end SimpleGraph
