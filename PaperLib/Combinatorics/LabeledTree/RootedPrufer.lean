/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LabeledTree.RootedForestPrufer

/-!
# Rooted Prüfer Bijection for Arbitrary Roots

This module specializes the generalized Prüfer bijection of
`PaperLib.Combinatorics.LabeledTree.RootedForestPrufer` to trees on a finite nonempty linearly
ordered vertex type `V` equipped with an arbitrary distinguished root `r : V` (not necessarily the
maximum element of `V`).

## Main declarations

- `SimpleGraph.rootOfSeq`, `SimpleGraph.rootOfSeq_of_two_le`,
  `SimpleGraph.rootOfSeq_of_subsingleton`: canonical root extracted from a length-`(|V| - 1)`
  Prüfer sequence (`c (|V| - 2)` when `2 ≤ |V|`, or the unique vertex when `|V| = 1`).
- `SimpleGraph.encodeLeaf_ne_root_of_lt`, `SimpleGraph.encodeLeaf_last_eq_root`,
  `SimpleGraph.encodeParentOpt_eq_some_rootParent`, `SimpleGraph.encodeParentOpt_last_eq_none`,
  `SimpleGraph.encodeParentOpt_penultimate_eq_some_root`, `SimpleGraph.encodeLeaf_injective`:
  peeling invariants for singleton-rooted trees `(r, T)` under `optionTreeOfForest T {r}`.
- `SimpleGraph.rootedTreeEquivPruferSeq`, `SimpleGraph.rootedTreeEquivPruferSeq_symm_fst`,
  `SimpleGraph.rootedTreeEquivPruferSeq_last`: explicit bijection
  `{p : V × SimpleGraph V // p.2.IsTree} ≃ (Fin (Fintype.card V - 1) → V)`.
- `SimpleGraph.rootedTreePeelLeafEquiv`, `SimpleGraph.rootParent_rootedTreePeelLeafEquiv`,
  `SimpleGraph.edgeEquivRootedTree`, `SimpleGraph.edgeSet_rootedTree`,
  `SimpleGraph.rootedTreePeelLeafEquiv_isMin_unused`, `SimpleGraph.natCard_rootedTree`,
  `SimpleGraph.fintypeCard_rootedTree`: leaf-peeling bijection onto `{u : V // u ≠ r}`, edge-set
  characterization, inverse greedy-leaf specification, and enumeration `|V| ^ (|V| - 1)`.
- `SimpleGraph.card_rootedTree_fin_three`, `SimpleGraph.rootedTreeEquivPruferSeq_fin_four_nonmax`:
  concrete enumeration and non-maximal-root witnesses on `Fin 3` and `Fin 4`.

## References

* Holden Mui, *Coalescence Probabilities of Cycle Products*, arXiv:2409.01415 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section RootOfSeq

variable (V : Type*) [Fintype V] [Nonempty V]

/-- The distinguished root vertex decoded from a length-`(|V| - 1)` Prüfer sequence `c`:
`c (|V| - 2)` when `2 ≤ Fintype.card V`, and the unique inhabitant of `V` when `Fintype.card V = 1`.
-/
noncomputable def rootOfSeq (c : Fin (Fintype.card V - 1) → V) : V :=
  if h : 2 ≤ Fintype.card V then c ⟨Fintype.card V - 2, by omega⟩ else Classical.arbitrary V

/-- Definitional expansion of `SimpleGraph.rootOfSeq`. -/
theorem rootOfSeq_def (c : Fin (Fintype.card V - 1) → V) :
    rootOfSeq V c =
      if h : 2 ≤ Fintype.card V then c ⟨Fintype.card V - 2, by omega⟩
      else Classical.arbitrary V :=
  rfl

/-- When `2 ≤ Fintype.card V`, `SimpleGraph.rootOfSeq` returns the final entry `c (|V| - 2)`. -/
@[simp, grind =]
theorem rootOfSeq_of_two_le (hV : 2 ≤ Fintype.card V) (c : Fin (Fintype.card V - 1) → V) :
    rootOfSeq V c = c ⟨Fintype.card V - 2, by omega⟩ := by
  simp [rootOfSeq_def, hV]

/-- When `V` is subsingleton, `SimpleGraph.rootOfSeq` equals any element `r : V`. -/
theorem rootOfSeq_of_subsingleton [Subsingleton V] (c : Fin (Fintype.card V - 1) → V) (r : V) :
    rootOfSeq V c = r :=
  Subsingleton.elim _ r

end RootOfSeq

section Helpers

private lemma isLeafOpt_false_of_two_adj {V : Type*} [DecidableEq V] {T : SimpleGraph (Option V)}
    {S : Finset V} {v : V} {w₁ w₂ : Option V} (hw₁ : w₁ ∈ sOpt S) (hw₂ : w₂ ∈ sOpt S)
    (h₁ : T.Adj (some v) w₁) (h₂ : T.Adj (some v) w₂) (hne : w₁ ≠ w₂) : ¬ IsLeafOpt T S v := by
  rintro ⟨_, w, _, hw_uniq⟩
  exact hne ((hw_uniq w₁ ⟨hw₁, h₁⟩).trans (hw_uniq w₂ ⟨hw₂, h₂⟩).symm)

private lemma encodeRemSet_subset {V : Type*} [Fintype V] [LinearOrder V]
    {T : SimpleGraph (Option V)} (hT : T.IsTree) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) :
    encodeRemSet T b ⊆ encodeRemSet T a := by
  have hP := encode_isRootedPeeling T hT
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact Finset.Subset.rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Finset.Subset.rfl
    · rw [hP.2.2.1 ⟨b, by omega⟩]
      exact (Finset.erase_subset _ _).trans
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb))

end Helpers

section SingletonTreePeeling

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

omit [Nonempty V] in
private lemma encodeRemSet_root_and_isTree {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    let Topt := optionTreeOfForest T {r}
    ∀ k ≤ Fintype.card V - 1,
      r ∈ encodeRemSet Topt k ∧ (T.induce (encodeRemSet Topt k : Set V)).IsTree := by
  classical
  intro Topt k hk
  let hTopt : Topt.IsTree := isTree_optionTreeOfForest (hT.isRootedForest_singleton r)
  have hP := encode_isRootedPeeling Topt hTopt
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [hP.1]
      exact Finset.mem_univ r
    · rw [hP.1, Finset.coe_univ]
      exact (induceUnivIso T).isTree_iff.mpr hT
  | succ k ih =>
    obtain ⟨hr_prev, hT_prev⟩ := ih (Nat.le_of_succ_le hk)
    let idx : Fin (Fintype.card V) := ⟨k, by omega⟩
    have hspec_k := encodeRemSet_spec hTopt k idx.isLt.le
    have hcard_ge : 2 ≤ (encodeRemSet Topt k).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (encodeRemSet Topt k).card)
    obtain ⟨z, hzr, hz_mem⟩ : ∃ z : V, z ≠ r ∧ z ∈ encodeRemSet Topt k := by
      by_cases har : a = r
      · subst har
        exact ⟨b, hab.symm, hb⟩
      · exact ⟨a, har, ha⟩
    let w := (hT_prev.connected ⟨r, hr_prev⟩ ⟨z, hz_mem⟩).some
    have hw_not_nil : ¬ w.Nil := Walk.not_nil_of_ne (fun heq ↦ hzr (congrArg Subtype.val heq).symm)
    have hru : T.Adj r w.snd.val := w.adj_snd hw_not_nil
    have hne_leaf : encodeLeaf Topt hTopt idx ≠ r := by
      intro heq
      have hleaf := encodeLeaf_isLeafOpt Topt hTopt idx
      rw [heq] at hleaf
      exact isLeafOpt_false_of_two_adj
        (none_mem_sOpt _) ((some_mem_sOpt _ _).mpr w.snd.property)
        ((optionTreeOfForest_adj_some_none T {r} r).mpr rfl)
        ((optionTreeOfForest_adj_some T {r} r w.snd.val).mpr hru)
        (Option.some_ne_none w.snd.val).symm hleaf
    have hr_next : r ∈ encodeRemSet Topt (k + 1) := by
      rw [hP.2.2.1 idx]
      exact Finset.mem_erase.mpr ⟨hne_leaf.symm, hr_prev⟩
    refine ⟨hr_next, ?_⟩
    have hdeg1 :
        (Topt.induce (sOpt (encodeRemSet Topt (k + 1)) : Set (Option V))).degree
          ⟨none, none_mem_sOpt _⟩ = 1 := by
      rw [← card_neighborSet_eq_degree]
      refine Fintype.card_eq_one_iff.mpr
        ⟨⟨⟨some r, (some_mem_sOpt _ _).mpr hr_next⟩, by
            rw [mem_neighborSet, induce_adj, optionTreeOfForest_adj_none_some]
            rfl⟩,
          fun ⟨⟨v, hv⟩, hadj⟩ ↦ ?_⟩
      cases v with
      | none =>
        rw [mem_neighborSet, induce_adj] at hadj
        exact absurd hadj (optionTreeOfForest_adj_none T {r})
      | some v' =>
        rw [mem_neighborSet, induce_adj] at hadj
        have hv' : v' = r := (optionTreeOfForest_adj_none_some T {r} v').mp hadj
        exact Subtype.ext (Subtype.ext (congrArg some hv'))
    let iso :
        T.induce (encodeRemSet Topt (k + 1) : Set V) ≃g
          (Topt.induce (sOpt (encodeRemSet Topt (k + 1)) : Set (Option V))).induce
            ({⟨none, none_mem_sOpt _⟩}ᶜ : _) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨some x, (some_mem_sOpt _ _).mpr hx⟩,
          fun h ↦ Option.some_ne_none x (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨x, hx⟩, hne⟩ ↦ by
          cases hx_eq : x with
          | none => exact False.elim (hne (Subtype.ext hx_eq))
          | some v => exact ⟨v, (some_mem_sOpt _ _).mp (hx_eq ▸ hx)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, _⟩, hne⟩ ↦ by
          cases x with
          | none => exact False.elim (hne rfl)
          | some _ => rfl
        map_rel_iff' := Iff.rfl }
    have hT_k1 := (encodeRemSet_spec hTopt (k + 1) (by omega)).1
    exact iso.isTree_iff.mpr ⟨hT_k1.connected.induce_compl_singleton_of_degree_eq_one hdeg1,
      hT_k1.isAcyclic.induce _⟩

omit [Nonempty V] in
/-- For any rooted tree `(r, T)` on `V`, the root vertex `r` is never peeled at any step
`i < Fintype.card V - 1`. -/
theorem encodeLeaf_ne_root_of_lt {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (i : Fin (Fintype.card V)) (hi : i.val < Fintype.card V - 1) :
    encodeLeaf (optionTreeOfForest T {r})
        (isTree_optionTreeOfForest (hT.isRootedForest_singleton r)) i ≠ r := by
  let Topt := optionTreeOfForest T {r}
  let hTopt := isTree_optionTreeOfForest (hT.isRootedForest_singleton r)
  have hP := encode_isRootedPeeling Topt hTopt
  have hr_next := (encodeRemSet_root_and_isTree hT r (i.val + 1) (by omega)).1
  rw [hP.2.2.1 i] at hr_next
  exact (Finset.mem_erase.mp hr_next).1.symm

/-- For any rooted tree `(r, T)` on `V`, the final vertex peeled at step `|V| - 1` is `r`. -/
theorem encodeLeaf_last_eq_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    encodeLeaf (optionTreeOfForest T {r})
        (isTree_optionTreeOfForest (hT.isRootedForest_singleton r))
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = r := by
  let Topt := optionTreeOfForest T {r}
  let hTopt := isTree_optionTreeOfForest (hT.isRootedForest_singleton r)
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hP := encode_isRootedPeeling Topt hTopt
  have hpos := Fintype.card_pos (α := V)
  have hcard1 : (encodeRemSet Topt (Fintype.card V - 1)).card = 1 := by
    have hsp := (encodeRemSet_spec hTopt (Fintype.card V - 1) (Nat.sub_le _ 1)).2
    have hadd : 1 + (Fintype.card V - 1) = Fintype.card V :=
      (Nat.add_comm 1 _).trans (Nat.sub_add_cancel hpos)
    exact Nat.add_right_cancel (hsp.trans hadd.symm)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
  have hr_mem := (encodeRemSet_root_and_isTree hT r (Fintype.card V - 1) le_rfl).1
  have hℓ_mem := (hP.2.2.2.1 idx).1
  rw [hz, Finset.mem_singleton] at hr_mem hℓ_mem
  exact hℓ_mem.trans hr_mem.symm

/-- For any rooted tree `(r, T)` on `V`, the virtual parent at the final step `|V| - 1` is `none`.
-/
theorem encodeParentOpt_last_eq_none {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    encodeParentOpt (optionTreeOfForest T {r})
        (isTree_optionTreeOfForest (hT.isRootedForest_singleton r))
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none := by
  let Topt := optionTreeOfForest T {r}
  let hTopt := isTree_optionTreeOfForest (hT.isRootedForest_singleton r)
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hP := encode_isRootedPeeling Topt hTopt
  have hp_mem := (hP.2.2.2.1 idx).2.1
  have hpos := Fintype.card_pos (α := V)
  have hidx : idx.val + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  rw [hidx, hP.2.1, sOpt_empty] at hp_mem
  exact Finset.mem_singleton.mp hp_mem

omit [Nonempty V] in
/-- At every step `i < |V| - 1`, the option-parent of `ℓ_i` equals `some (hT.rootParent r ℓ_i)`. -/
theorem encodeParentOpt_eq_some_rootParent {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (i : Fin (Fintype.card V)) (hi : i.val < Fintype.card V - 1) :
    let Topt := optionTreeOfForest T {r}
    let hTopt := isTree_optionTreeOfForest (hT.isRootedForest_singleton r)
    encodeParentOpt Topt hTopt i = some (hT.rootParent r (encodeLeaf Topt hTopt i)) := by
  intro Topt hTopt
  have hP := encode_isRootedPeeling Topt hTopt
  obtain ⟨_, hp_mem, hℓp, _⟩ := hP.2.2.2.1 i
  have hℓ_ne : encodeLeaf Topt hTopt i ≠ r := encodeLeaf_ne_root_of_lt hT r i hi
  rcases (mem_sOpt_iff _ _).mp hp_mem with hp_none | ⟨w, hwS, hp_some⟩
  · rw [hp_none, optionTreeOfForest_adj_some_none] at hℓp
    exact absurd hℓp hℓ_ne
  · rw [hp_some]
    congr 1
    have hℓw : T.Adj (encodeLeaf Topt hTopt i) w :=
      (optionTreeOfForest_adj_some T {r} _ w).mp (hp_some ▸ hℓp)
    obtain ⟨hrS, hT_ind⟩ := encodeRemSet_root_and_isTree hT r (i.val + 1) (by omega)
    obtain ⟨q_ind⟩ := hT_ind.connected ⟨w, hwS⟩ ⟨r, hrS⟩
    let q_path_ind := q_ind.toPath
    let f : T.induce (encodeRemSet Topt (i.val + 1) : Set V) →g T :=
      (Embedding.induce (G := T) (encodeRemSet Topt (i.val + 1) : Set V)).toHom
    let q0_map := q_path_ind.val.map f
    have hq0_path : q0_map.IsPath :=
      Walk.IsPath.map (Embedding.induce (G := T) (encodeRemSet Topt (i.val + 1) : Set V)).injective
        q_path_ind.property
    have hℓ_not_q : encodeLeaf Topt hTopt i ∉ q0_map.support := by
      intro hmem
      dsimp only [q0_map] at hmem
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨u, _, hu⟩ := hmem
      have hu_mem : encodeLeaf Topt hTopt i ∈ encodeRemSet Topt (i.val + 1) := hu ▸ u.property
      rw [hP.2.2.1 i] at hu_mem
      exact Finset.notMem_erase _ _ hu_mem
    let q : T.Walk w r := q0_map
    have hq_path : q.IsPath := hq0_path
    have hcons_path : (Walk.cons hℓw q).IsPath :=
      (Walk.cons_isPath_iff hℓw q).mpr ⟨hq_path, hℓ_not_q⟩
    obtain ⟨q0, hq0_path', hq0_len⟩ := (hT.connected w r).exists_path_of_dist
    obtain ⟨p0, hp0_path, hp0_len⟩ := (hT.connected (encodeLeaf Topt hTopt i) r).exists_path_of_dist
    have hq_eq : q = q0 :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path w r).elim ⟨q, hq_path⟩ ⟨q0, hq0_path'⟩)
    have hp_eq : Walk.cons hℓw q = p0 :=
      congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path _ r).elim
          ⟨Walk.cons hℓw q, hcons_path⟩ ⟨p0, hp0_path⟩)
    have hcons_len : (Walk.cons hℓw q).length = q.length + 1 := Walk.length_cons hℓw q
    have hdist_lt : T.dist w r < T.dist (encodeLeaf Topt hTopt i) r := by
      rw [← hp0_len, ← hp_eq, hcons_len, ← hq0_len, ← hq_eq]
      omega
    exact ((hT.rootParent_eq_iff r (encodeLeaf Topt hTopt i) w).mpr
      (Or.inr ⟨hℓ_ne, hℓw, hdist_lt⟩)).symm

omit [Nonempty V] in
/-- When `2 ≤ Fintype.card V`, the option-parent at the penultimate step `|V| - 2` is `some r`. -/
theorem encodeParentOpt_penultimate_eq_some_root {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (hV : 2 ≤ Fintype.card V) :
    encodeParentOpt (optionTreeOfForest T {r})
        (isTree_optionTreeOfForest (hT.isRootedForest_singleton r))
        ⟨Fintype.card V - 2, by omega⟩ = some r := by
  let Topt := optionTreeOfForest T {r}
  let hTopt := isTree_optionTreeOfForest (hT.isRootedForest_singleton r)
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  have hP := encode_isRootedPeeling Topt hTopt
  have hℓ_ne : encodeLeaf Topt hTopt idx ≠ r :=
    encodeLeaf_ne_root_of_lt hT r idx (by dsimp [idx]; omega)
  have hidx_le : idx.val + 1 ≤ Fintype.card V - 1 := by
    change (Fintype.card V - 2) + 1 ≤ Fintype.card V - 1
    omega
  have hcard1 : (encodeRemSet Topt (idx.val + 1)).card = 1 := by
    have hsp := (encodeRemSet_spec hTopt (idx.val + 1) (hidx_le.trans (Nat.sub_le _ 1))).2
    have hidx_val : idx.val = Fintype.card V - 2 := rfl
    have hadd : 1 + (Fintype.card V - 2 + 1) = Fintype.card V := by omega
    rw [hidx_val] at hsp ⊢
    exact Nat.add_right_cancel (hsp.trans hadd.symm)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
  have hr_mem := (encodeRemSet_root_and_isTree hT r (idx.val + 1) hidx_le).1
  have hrem_eq : encodeRemSet Topt (idx.val + 1) = {r} := by
    rw [hz, Finset.mem_singleton] at hr_mem
    rw [hz, hr_mem]
  have hp_mem := (hP.2.2.2.1 idx).2.1
  rw [hrem_eq] at hp_mem
  rcases (mem_sOpt_iff _ _).mp hp_mem with hnone | ⟨u, hu, heq⟩
  · have hadj := (hP.2.2.2.1 idx).2.2.1
    rw [hnone, optionTreeOfForest_adj_some_none] at hadj
    exact absurd hadj hℓ_ne
  · rw [Finset.mem_singleton] at hu
    exact heq.trans (congrArg some hu)

omit [Nonempty V] in
/-- All `Fintype.card V` peeled vertices `encodeLeaf T hT i` are pairwise distinct. -/
theorem encodeLeaf_injective {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    Function.Injective (encodeLeaf T hT) := by
  have hP := encode_isRootedPeeling T hT
  have hlt : ∀ i j : Fin (Fintype.card V), i.val < j.val →
      encodeLeaf T hT i ≠ encodeLeaf T hT j := fun i j hij heq ↦ by
    have hmem_j : encodeLeaf T hT j ∈ encodeRemSet T j.val := (hP.2.2.2.1 j).1
    have hmem_i1 : encodeLeaf T hT j ∈ encodeRemSet T (i.val + 1) :=
      encodeRemSet_subset hT hij j.isLt.le hmem_j
    rw [hP.2.2.1 i, heq] at hmem_i1
    exact Finset.notMem_erase _ _ hmem_i1
  intro i j heq
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact absurd heq (hlt i j hij)
  · exact Fin.ext hij
  · exact absurd heq.symm (hlt j i hij)

end SingletonTreePeeling

section RootedPruferBijection

/-- Embed a length-`(|V| - 1)` sequence `c` into `GenPruferSeq V Unit Unit` with right-tag `()`
at the final root step `|V| - 1`. -/
def mkGenPruferSeq (V : Type*) [Fintype V] [Nonempty V]
    (c : Fin (Fintype.card V - 1) → V) : GenPruferSeq V Unit Unit :=
  ⟨fun i ↦ if hi : i.val < Fintype.card V - 1 then Sum.inl (c ⟨i.val, hi⟩, ()) else Sum.inr (),
    by
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl (Fintype.card V - 1)))]
      rfl⟩

private lemma mkGenPruferSeq_of_lt {V : Type*} [Fintype V] [Nonempty V]
    (c : Fin (Fintype.card V - 1) →
        V) {i : Fin (Fintype.card V)} (hi : i.val < Fintype.card V - 1) :
    (mkGenPruferSeq V c).val i = Sum.inl (c ⟨i.val, hi⟩, ()) :=
  dite_eq_left_of_eq_true (eq_true hi)

private lemma mkGenPruferSeq_last {V : Type*} [Fintype V] [Nonempty V]
    (c : Fin (Fintype.card V - 1) → V) :
    (mkGenPruferSeq V c).val ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      Sum.inr () :=
  dite_eq_right_of_eq_false (eq_false (lt_irrefl (Fintype.card V - 1)))

variable (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V]

/-- Decoding `mkGenPruferSeq V c` produces singleton root set `{rootOfSeq V c}`. -/
theorem roots_pruferDecode_mkGenPruferSeq (c : Fin (Fintype.card V - 1) → V) :
    (pruferDecode (mkGenPruferSeq V c)).roots = {rootOfSeq V c} := by
  by_cases hV : 2 ≤ Fintype.card V
  · rw [rootOfSeq_of_two_le V hV c]
    have hpen : Fintype.card V - 2 < Fintype.card V - 1 := by omega
    exact decoded_roots_singleton hV (c ⟨Fintype.card V - 2, by omega⟩) (mkGenPruferSeq V c)
      (fun i hi ↦ by rw [mkGenPruferSeq_of_lt c hi]; rfl) (mkGenPruferSeq_of_lt c hpen)
  · have hcard1 : Fintype.card V = 1 := by
      have := Fintype.card_pos (α := V)
      omega
    have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    let D := pruferDecode (mkGenPruferSeq V c)
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y _ ↦ Subsingleton.elim y (rootOfSeq V c)⟩
    have hmem := D.isRootedForest.rootOf_mem_roots (rootOfSeq V c)
    rwa [Subsingleton.elim (D.isRootedForest.rootOf (rootOfSeq V c)) (rootOfSeq V c)] at hmem

/-- Decoding `mkGenPruferSeq V c` yields a connected acyclic tree on `V`. -/
theorem isTree_pruferDecode_mkGenPruferSeq (c : Fin (Fintype.card V - 1) → V) :
    (pruferDecode (mkGenPruferSeq V c)).graph.IsTree := by
  let D := pruferDecode (mkGenPruferSeq V c)
  have hroots : D.roots = {rootOfSeq V c} := roots_pruferDecode_mkGenPruferSeq V c
  refine ⟨Connected.mk (fun u v ↦ ?_), D.isRootedForest.isAcyclic⟩
  have hru : D.isRootedForest.rootOf u = rootOfSeq V c :=
    Set.mem_singleton_iff.mp (hroots ▸ D.isRootedForest.rootOf_mem_roots u)
  have hrv : D.isRootedForest.rootOf v = rootOfSeq V c :=
    Set.mem_singleton_iff.mp (hroots ▸ D.isRootedForest.rootOf_mem_roots v)
  exact (hru ▸ D.isRootedForest.reachable_rootOf u).trans
    (hrv ▸ D.isRootedForest.reachable_rootOf v).symm

private lemma pruferEncodeStep_some_unit {V : Type*} (D : DecoratedRootedForest V Unit Unit)
    (ℓ : V) {p : Option V} {j : V} (hp : p = some j)
    (hadj : (optionTreeOfForest D.graph D.roots).Adj (some ℓ) p) :
    pruferEncodeStep D ℓ p hadj = Sum.inl (j, ()) := by
  subst hp
  rfl

private lemma pruferEncodeStep_none_unit {V : Type*} (D : DecoratedRootedForest V Unit Unit)
    (ℓ : V) {p : Option V} (hp : p = none)
    (hadj : (optionTreeOfForest D.graph D.roots).Adj (some ℓ) p) :
    pruferEncodeStep D ℓ p hadj = Sum.inr () := by
  subst hp
  rfl

/-- Left inverse theorem for `SimpleGraph.rootedTreeEquivPruferSeq`. -/
theorem rootedTreeEquivPruferSeq_left_inv (p : {p : V × SimpleGraph V // p.2.IsTree}) :
    (⟨(rootOfSeq V fun i ↦ p.property.rootParent p.val.1 (encodeLeaf
        (optionTreeOfForest p.val.2 {p.val.1})
        (isTree_optionTreeOfForest
            (p.property.isRootedForest_singleton p.val.1)) ⟨i.val, by omega⟩),
      (pruferDecode (mkGenPruferSeq V fun i ↦ p.property.rootParent p.val.1
        (encodeLeaf (optionTreeOfForest p.val.2 {p.val.1})
          (isTree_optionTreeOfForest (p.property.isRootedForest_singleton p.val.1))
          ⟨i.val, by omega⟩))).graph),
      isTree_pruferDecode_mkGenPruferSeq V _⟩ : {p : V × SimpleGraph V // p.2.IsTree}) = p := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · by_cases hV : 2 ≤ Fintype.card V
    · rw [rootOfSeq_of_two_le V hV]
      let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
      have hpen := encodeParentOpt_penultimate_eq_some_root p.property p.val.1 hV
      have hpar := encodeParentOpt_eq_some_rootParent p.property p.val.1 idx (by dsimp [idx]; omega)
      exact Option.some.inj (hpar.symm.trans hpen)
    · have hcard1 : Fintype.card V = 1 := by
        have := Fintype.card_pos (α := V)
        omega
      have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      exact Subsingleton.elim _ _
  · let D : DecoratedRootedForest V Unit Unit :=
      ⟨p.val.2, {p.val.1}, p.property.isRootedForest_singleton p.val.1, fun _ ↦ (), fun _ ↦ ()⟩
    let Topt := optionTreeOfForest D.graph D.roots
    let hTopt := isTree_optionTreeOfForest D.isRootedForest
    have hs_eq : mkGenPruferSeq V (fun i ↦ p.property.rootParent p.val.1
        (encodeLeaf Topt hTopt ⟨i.val, by omega⟩)) = pruferEncode D := by
      apply Subtype.ext
      funext i
      have henc_i : (pruferEncode D).val i =
          pruferEncodeStep D (encodeLeaf Topt hTopt i) (encodeParentOpt Topt hTopt i)
            ((encode_isRootedPeeling Topt hTopt).2.2.2.1 i).2.2.1 := rfl
      rw [henc_i]
      by_cases hi : i.val < Fintype.card V - 1
      · rw [mkGenPruferSeq_of_lt _ hi]
        exact (pruferEncodeStep_some_unit D _
          (encodeParentOpt_eq_some_rootParent p.property p.val.1 i hi) _).symm
      · have hpos := Fintype.card_pos (α := V)
        have hi_ge : Fintype.card V - 1 ≤ i.val := not_lt.mp hi
        have hi_lt : i.val < Fintype.card V := i.isLt
        have hi_eq : i.val = Fintype.card V - 1 := by omega
        have hi_last : i = ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext hi_eq
        subst hi_last
        rw [mkGenPruferSeq_last]
        exact (pruferEncodeStep_none_unit D _
          (encodeParentOpt_last_eq_none p.property p.val.1) _).symm
    change (pruferDecode (mkGenPruferSeq V _)).graph = p.val.2
    rw [hs_eq, pruferDecode_pruferEncode D]

/-- Right inverse theorem for `SimpleGraph.rootedTreeEquivPruferSeq`. -/
theorem rootedTreeEquivPruferSeq_right_inv (c : Fin (Fintype.card V - 1) → V) :
    (fun i : Fin (Fintype.card V - 1) ↦
      (isTree_pruferDecode_mkGenPruferSeq V c).rootParent (rootOfSeq V c)
        (encodeLeaf (optionTreeOfForest (pruferDecode (mkGenPruferSeq V c)).graph {rootOfSeq V c})
          (isTree_optionTreeOfForest
            ((isTree_pruferDecode_mkGenPruferSeq V c).isRootedForest_singleton
              (rootOfSeq V c))) ⟨i.val, by omega⟩)) = c := by
  let D := pruferDecode (mkGenPruferSeq V c)
  let r := rootOfSeq V c
  let hT := isTree_pruferDecode_mkGenPruferSeq V c
  have hroots : D.roots = {r} := roots_pruferDecode_mkGenPruferSeq V c
  let D' : DecoratedRootedForest V Unit Unit :=
    ⟨D.graph, {r}, hT.isRootedForest_singleton r, fun _ ↦ (), fun _ ↦ ()⟩
  have hD_eq : D' = D := DecoratedRootedForest.ext rfl hroots.symm
    (Function.hfunext rfl fun _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _))
    (Function.hfunext (congrArg (fun S : Set V ↦ (↥S : Type _)) hroots.symm)
      fun _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _))
  have henc : pruferEncode D' = mkGenPruferSeq V c := by
    rw [hD_eq]
    exact pruferEncode_pruferDecode (mkGenPruferSeq V c)
  funext i
  have hi_card : i.val < Fintype.card V := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)
  have h_i := congrArg (fun s : GenPruferSeq V Unit Unit ↦ s.val ⟨i.val, hi_card⟩) henc
  have henc_i : (pruferEncode D').val ⟨i.val, hi_card⟩ =
      pruferEncodeStep D'
        (encodeLeaf _ (isTree_optionTreeOfForest D'.isRootedForest) ⟨i.val, hi_card⟩)
        (encodeParentOpt _ (isTree_optionTreeOfForest D'.isRootedForest) ⟨i.val, hi_card⟩)
        ((encode_isRootedPeeling _
          (isTree_optionTreeOfForest D'.isRootedForest)).2.2.2.1 ⟨i.val, hi_card⟩).2.2.1 :=
    rfl
  rw [henc_i, pruferEncodeStep_some_unit D' _
      (encodeParentOpt_eq_some_rootParent hT r ⟨i.val, hi_card⟩ i.isLt) _,
    mkGenPruferSeq_of_lt c i.isLt] at h_i
  exact congrArg Prod.fst (Sum.inl.inj h_i)

/-- **Arbitrary-Root Prüfer Bijection**: explicit bijection between singleton-rooted trees `(r, T)`
on a finite nonempty linearly ordered vertex type `V` and length-`(|V| - 1)` sequences in `V`. -/
noncomputable def rootedTreeEquivPruferSeq :
    {p : V × SimpleGraph V // p.2.IsTree} ≃ (Fin (Fintype.card V - 1) → V) where
  toFun p i := p.property.rootParent p.val.1 (encodeLeaf (optionTreeOfForest p.val.2 {p.val.1})
    (isTree_optionTreeOfForest (p.property.isRootedForest_singleton p.val.1)) ⟨i.val, by omega⟩)
  invFun c := ⟨(rootOfSeq V c, (pruferDecode (mkGenPruferSeq V c)).graph),
    isTree_pruferDecode_mkGenPruferSeq V c⟩
  left_inv p := rootedTreeEquivPruferSeq_left_inv V p
  right_inv c := rootedTreeEquivPruferSeq_right_inv V c

/-- Root coordinate of `(rootedTreeEquivPruferSeq V).symm c` equals `rootOfSeq V c`. -/
@[simp, grind =]
theorem rootedTreeEquivPruferSeq_symm_fst (c : Fin (Fintype.card V - 1) → V) :
    ((rootedTreeEquivPruferSeq V).symm c).val.1 = rootOfSeq V c :=
  rfl

/-- Applying `rootedTreeEquivPruferSeq V` to a rooted tree `p` at step `i` evaluates to the
parent of the `i`-th peeled leaf. -/
theorem rootedTreeEquivPruferSeq_apply (p : {p : V × SimpleGraph V // p.2.IsTree})
    (i : Fin (Fintype.card V - 1)) :
    rootedTreeEquivPruferSeq V p i =
      p.property.rootParent p.val.1 (encodeLeaf (optionTreeOfForest p.val.2 {p.val.1})
        (isTree_optionTreeOfForest
            (p.property.isRootedForest_singleton p.val.1)) ⟨i.val, by omega⟩) :=
  rfl

/-- When `2 ≤ Fintype.card V`, the final entry of `rootedTreeEquivPruferSeq V p` is the root
`p.1.1`. -/
@[simp]
theorem rootedTreeEquivPruferSeq_last (hV : 2 ≤ Fintype.card V)
    (p : {p : V × SimpleGraph V // p.2.IsTree}) :
    rootedTreeEquivPruferSeq V p ⟨Fintype.card V - 2, by omega⟩ = p.val.1 := by
  have hfst := congrArg (fun q : {p : V × SimpleGraph V // p.2.IsTree} ↦ q.val.1)
    ((rootedTreeEquivPruferSeq V).left_inv p)
  change ((rootedTreeEquivPruferSeq V).symm (rootedTreeEquivPruferSeq V p)).val.1 = p.val.1 at hfst
  rw [rootedTreeEquivPruferSeq_symm_fst V, rootOfSeq_of_two_le V hV] at hfst
  exact hfst

/-- Bijection between peeling steps `Fin (|V| - 1)` and non-root vertices `{u : V // u ≠ p.1.1}`
sending each step `i` to the `i`-th minimum-label non-root leaf peeled from `(p.1.1, p.1.2)`. -/
noncomputable def rootedTreePeelLeafEquiv (p : {p : V × SimpleGraph V // p.2.IsTree}) :
    Fin (Fintype.card V - 1) ≃ {u : V // u ≠ p.val.1} := by
  let Topt := optionTreeOfForest p.val.2 {p.val.1}
  let hTopt := isTree_optionTreeOfForest (p.property.isRootedForest_singleton p.val.1)
  refine Equiv.ofBijective
    (fun i : Fin (Fintype.card V - 1) ↦
      ⟨encodeLeaf Topt hTopt ⟨i.val, by omega⟩,
        encodeLeaf_ne_root_of_lt p.property p.val.1 ⟨i.val, by omega⟩ i.isLt⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · have heq := encodeLeaf_injective hTopt (congrArg Subtype.val hij)
    exact Fin.ext (Fin.mk.inj heq)
  · have h1 : Fintype.card {u : V // u = p.val.1} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨p.val.1, rfl⟩, fun x ↦ Subtype.ext x.property⟩
    have hcomp := Fintype.card_subtype_compl (fun u : V ↦ u = p.val.1)
    rw [h1] at hcomp
    simp [hcomp]

/-- Taking the tree parent of the `i`-th peeled non-root vertex recovers the `i`-th entry of the
rooted Prüfer sequence `rootedTreeEquivPruferSeq V p i`. -/
@[simp, grind =]
theorem rootParent_rootedTreePeelLeafEquiv (p : {p : V × SimpleGraph V // p.2.IsTree})
    (i : Fin (Fintype.card V - 1)) :
    p.property.rootParent p.val.1 (rootedTreePeelLeafEquiv V p i).val =
      rootedTreeEquivPruferSeq V p i :=
  rfl

/-- Bijection between peeling steps `Fin (|V| - 1)` and the edges `p.1.2.edgeSet` of a rooted tree
`p`, pairing each peeled non-root vertex `ℓ_i` with `Φ_V(p)_i = p_{T,r}(ℓ_i)`. -/
noncomputable def edgeEquivRootedTree (p : {p : V × SimpleGraph V // p.2.IsTree}) :
    Fin (Fintype.card V - 1) ≃ p.val.2.edgeSet := by
  let leafEqv := rootedTreePeelLeafEquiv V p
  refine Equiv.ofBijective
    (fun i ↦ ⟨s((leafEqv i).val, rootedTreeEquivPruferSeq V p i),
      by
        rw [← rootParent_rootedTreePeelLeafEquiv V p i]
        exact p.property.adj_rootParent_of_ne (leafEqv i).property⟩)
    ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hstep := Sym2.eq_iff.mp (congrArg Subtype.val hij)
    rcases hstep with ⟨hl, _⟩ | ⟨h1, h2⟩
    · exact leafEqv.injective (Subtype.ext hl)
    · have hp : p.property.rootParent p.val.1 (leafEqv j).val = (leafEqv i).val :=
        (rootParent_rootedTreePeelLeafEquiv V p j).trans h1.symm
      have hp' : p.property.rootParent p.val.1 (leafEqv i).val = (leafEqv j).val :=
        (rootParent_rootedTreePeelLeafEquiv V p i).trans h2
      have hd1 := p.property.dist_rootParent_add_one (leafEqv i).property
      have hd2 := p.property.dist_rootParent_add_one (leafEqv j).property
      rw [hp'] at hd1
      rw [hp] at hd2
      omega
  · induction e using Sym2.inductionOn with | _ u v =>
    have huv : p.val.2.Adj u v := p.val.2.mem_edgeSet.mp he
    rw [p.property.adj_iff_rootParent p.val.1] at huv
    rcases huv with ⟨hne, hpar | hpar⟩
    · have hu_ne : u ≠ p.val.1 := fun hu ↦ by
        rw [hu, p.property.rootParent_self] at hpar
        exact hne (hu.trans hpar)
      let i := leafEqv.symm ⟨u, hu_ne⟩
      refine ⟨i, Subtype.ext ?_⟩
      dsimp only
      have hi : (leafEqv i).val = u := congrArg Subtype.val (leafEqv.apply_symm_apply ⟨u, hu_ne⟩)
      rw [← rootParent_rootedTreePeelLeafEquiv V p i, hi, hpar]
    · have hv_ne : v ≠ p.val.1 := fun hv ↦ by
        rw [hv, p.property.rootParent_self] at hpar
        exact hne (hpar.symm.trans hv.symm)
      let i := leafEqv.symm ⟨v, hv_ne⟩
      refine ⟨i, Subtype.ext ?_⟩
      dsimp only
      have hi : (leafEqv i).val = v := congrArg Subtype.val (leafEqv.apply_symm_apply ⟨v, hv_ne⟩)
      rw [← rootParent_rootedTreePeelLeafEquiv V p i, hi, hpar, Sym2.eq_swap]

/-- Forward evaluation of `SimpleGraph.edgeEquivRootedTree`. -/
@[simp, grind =]
theorem edgeEquivRootedTree_apply (p : {p : V × SimpleGraph V // p.2.IsTree})
    (i : Fin (Fintype.card V - 1)) :
    (edgeEquivRootedTree V p i : Sym2 V) =
      s((rootedTreePeelLeafEquiv V p i).val, rootedTreeEquivPruferSeq V p i) :=
  rfl

/-- The edge set of `p.1.2` is the image of `{s((rootedTreePeelLeafEquiv V p i).1,
rootedTreeEquivPruferSeq V p i) | i : Fin (|V| - 1)}`. -/
theorem edgeSet_rootedTree (p : {p : V × SimpleGraph V // p.2.IsTree}) :
    p.val.2.edgeSet =
      Set.range fun i : Fin (Fintype.card V - 1) ↦
        s((rootedTreePeelLeafEquiv V p i).val, rootedTreeEquivPruferSeq V p i) := by
  ext e
  constructor
  · intro he
    obtain ⟨i, hi⟩ := (edgeEquivRootedTree V p).surjective ⟨e, he⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (edgeEquivRootedTree V p i).property

/-- Greedy minimum-unused-leaf characterization of the peeled vertices along the decoded rooted
tree `(rootedTreeEquivPruferSeq V).symm c`: at each step `i`, the peeled vertex
`ℓ_i = (rootedTreePeelLeafEquiv V ((rootedTreeEquivPruferSeq V).symm c) i).1` is the `<`-least
vertex in `V` distinct from earlier leaves `{ℓ_j | j < i}` and from suffix entries `{c_m | i ≤ m}`.
-/
theorem rootedTreePeelLeafEquiv_isMin_unused (c : Fin (Fintype.card V - 1) → V)
    (i : Fin (Fintype.card V - 1)) :
    let p := (rootedTreeEquivPruferSeq V).symm c
    let peel := rootedTreePeelLeafEquiv V p
    let S : Finset V :=
      Finset.univ \ (Finset.univ.filter (fun j : Fin (Fintype.card V - 1) ↦ j.val < i.val)).image
        (fun j ↦ (peel j).val)
    let avail : Finset V :=
      S.filter (fun v ↦ ∀ m : Fin (Fintype.card V - 1), i.val ≤ m.val → c m ≠ v)
    (peel i).val ∈ avail ∧ ∀ v ∈ avail, (peel i).val ≤ v := by
  classical
  intro p peel S avail
  let Topt := optionTreeOfForest p.val.2 {p.val.1}
  let hTopt := isTree_optionTreeOfForest (p.property.isRootedForest_singleton p.val.1)
  have hP := encode_isRootedPeeling Topt hTopt
  have hS_eq : encodeRemSet Topt i.val = S := by
    have hs_eq : ∀ k ≤ Fintype.card V - 1, encodeRemSet Topt k =
        Finset.univ \ (Finset.univ.filter (fun j : Fin (Fintype.card V - 1) ↦ j.val < k)).image
          (fun j ↦ (peel j).val) := fun k hk ↦ by
      induction k with
      | zero =>
        rw [hP.1]
        simp
      | succ k ih =>
        have hstep := hP.2.2.1 ⟨k, by omega⟩
        rw [hstep, ih (Nat.le_of_succ_le hk)]
        ext u
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
          Finset.mem_filter, true_and, not_exists, not_and]
        constructor
        · rintro ⟨hne, hu⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
          · exact hu j hj_lt
          · exact fun h ↦ hne h.symm
        · intro hu
          exact ⟨fun h ↦ hu ⟨k, by omega⟩ (Nat.lt_succ_self k) h.symm,
            fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)⟩
    exact hs_eq i.val (Nat.le_of_lt i.isLt)
  have hpar_eq : ∀ m : Fin (Fintype.card V - 1),
      encodeParentOpt Topt hTopt ⟨m.val, by omega⟩ = some (c m) := fun m ↦ by
    have hc : rootedTreeEquivPruferSeq V p m = c m :=
      congrFun ((rootedTreeEquivPruferSeq V).right_inv c) m
    rw [encodeParentOpt_eq_some_rootParent p.property p.val.1 ⟨m.val, by omega⟩ m.isLt,
      ← rootedTreeEquivPruferSeq_apply V p m, hc]
  have hleaf_eq_peel : ∀ m : Fin (Fintype.card V - 1),
      encodeLeaf Topt hTopt ⟨m.val, by omega⟩ = (peel m).val := fun _ ↦ rfl
  have hV2 : 2 ≤ Fintype.card V := by
    have := i.isLt
    omega
  have hfilt_eq : (encodeRemSet Topt i.val).filter (IsLeafOpt Topt (encodeRemSet Topt i.val)) =
      avail := by
    ext v
    simp only [avail, Finset.mem_filter]
    have hmem_iff : v ∈ encodeRemSet Topt i.val ↔ v ∈ S := by rw [hS_eq]
    constructor
    · rintro ⟨hv_rem, hleaf⟩
      refine ⟨hmem_iff.mp hv_rem, fun m hm heq ↦ ?_⟩
      have hm_lt : m.val < Fintype.card V - 1 := m.isLt
      have hm_card : m.val < Fintype.card V := lt_of_lt_of_le hm_lt (Nat.sub_le _ 1)
      have hadj_m : Topt.Adj (some (encodeLeaf Topt hTopt ⟨m.val, hm_card⟩)) (some v) := by
        rw [← heq, ← hpar_eq m]
        exact (hP.2.2.2.1 ⟨m.val, hm_card⟩).2.2.1
      have hmem_m : some (encodeLeaf Topt hTopt ⟨m.val, hm_card⟩) ∈ sOpt
          (encodeRemSet Topt i.val) := by
        refine (some_mem_sOpt _ _).mpr ?_
        rw [hS_eq]
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          true_and, not_exists, not_and]
        intro j hj hjeq
        have hj_eq : j = m :=
          peel.injective (Subtype.ext (hjeq.trans (hleaf_eq_peel m).symm))
        rw [hj_eq] at hj
        exact absurd hm (not_le_of_gt hj)
      rcases eq_or_ne v p.val.1 with rfl | hvr
      · exact isLeafOpt_false_of_two_adj hmem_m (none_mem_sOpt _) hadj_m.symm
          ((optionTreeOfForest_adj_some_none p.val.2 {p.val.1} p.val.1).mpr rfl)
          (Option.some_ne_none _) hleaf
      · have hex_j : ∃ j : Fin (Fintype.card V - 1), i.val ≤ j.val ∧ (peel j).val = v := by
          have hvS := hmem_iff.mp hv_rem
          obtain ⟨j, hj⟩ := peel.surjective ⟨v, hvr⟩
          refine ⟨j, ?_, congrArg Subtype.val hj⟩
          by_contra hlt
          push Not at hlt
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
            true_and, not_exists, not_and] at hvS
          exact hvS j hlt (congrArg Subtype.val hj)
        obtain ⟨j, hij, hj_val⟩ := hex_j
        have hj_card : j.val < Fintype.card V := lt_of_lt_of_le j.isLt (Nat.sub_le _ 1)
        rcases lt_trichotomy m.val j.val with hmj | hmj | hjm
        · have hmem_pj : encodeParentOpt Topt hTopt ⟨j.val, hj_card⟩ ∈
              sOpt (encodeRemSet Topt i.val) := by
            have hpj := (hP.2.2.2.1 ⟨j.val, hj_card⟩).2.1
            rcases (mem_sOpt_iff _ _).mp hpj with heq' | ⟨u, hu, heq'⟩
            · exact heq' ▸ none_mem_sOpt _
            · rw [heq']
              have hle1 : i.val ≤ j.val + 1 := by omega
              have hle2 : j.val + 1 ≤ Fintype.card V := by omega
              exact (some_mem_sOpt _ _).mpr (encodeRemSet_subset hTopt hle1 hle2 hu)
          have hne_mp : (some (encodeLeaf Topt hTopt ⟨m.val, hm_card⟩) : Option V) ≠
              encodeParentOpt Topt hTopt ⟨j.val, hj_card⟩ := fun h ↦
            hP.2.2.2.2 ⟨m.val, hm_card⟩ ⟨j.val, hj_card⟩ hmj.le h.symm
          exact isLeafOpt_false_of_two_adj hmem_m hmem_pj hadj_m.symm
            (hj_val ▸ (hleaf_eq_peel j).symm ▸ (hP.2.2.2.1 ⟨j.val, hj_card⟩).2.2.1)
            hne_mp (hj_val.symm ▸ hleaf)
        · have hm_eq : m = j := Fin.ext hmj
          subst hm_eq
          exact hP.2.2.2.2 ⟨m.val, hm_card⟩ ⟨m.val, hm_card⟩ le_rfl
            (by rw [hpar_eq m, heq, ← hj_val, hleaf_eq_peel m])
        · exact hP.2.2.2.2 ⟨j.val, hj_card⟩ ⟨m.val, hm_card⟩ hjm.le
            (by rw [hpar_eq m, heq, ← hj_val, hleaf_eq_peel j])
    · rintro ⟨hvS, hnot⟩
      have hv_rem : v ∈ encodeRemSet Topt i.val := hmem_iff.mpr hvS
      refine ⟨hv_rem, ?_⟩
      have hvr : v ≠ p.val.1 := fun hvr ↦ by
        apply hnot ⟨Fintype.card V - 2, by omega⟩ (by dsimp; omega)
        rw [hvr]
        have heq :=
          congrFun ((rootedTreeEquivPruferSeq V).right_inv c) ⟨Fintype.card V - 2, by omega⟩
        rw [← heq]
        exact rootedTreeEquivPruferSeq_last V hV2 p
      obtain ⟨j, hj⟩ := peel.surjective ⟨v, hvr⟩
      have hij : i.val ≤ j.val := by
        by_contra hlt
        push Not at hlt
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          true_and, not_exists, not_and] at hvS
        exact hvS j hlt (congrArg Subtype.val hj)
      have hj_card : j.val < Fintype.card V := lt_of_lt_of_le j.isLt (Nat.sub_le _ 1)
      have hj_eq : encodeLeaf Topt hTopt ⟨j.val, hj_card⟩ = v := congrArg Subtype.val hj
      have hpj_mem : encodeParentOpt Topt hTopt ⟨j.val, hj_card⟩ ∈ sOpt
          (encodeRemSet Topt i.val) := by
        have hpj := (hP.2.2.2.1 ⟨j.val, hj_card⟩).2.1
        rcases (mem_sOpt_iff _ _).mp hpj with heq | ⟨u, hu, heq⟩
        · exact heq ▸ none_mem_sOpt _
        · rw [heq]
          have hle1 : i.val ≤ j.val + 1 := by omega
          have hle2 : j.val + 1 ≤ Fintype.card V := by omega
          exact (some_mem_sOpt _ _).mpr (encodeRemSet_subset hTopt hle1 hle2 hu)
      refine ⟨hv_rem, encodeParentOpt Topt hTopt ⟨j.val, hj_card⟩,
        ⟨hpj_mem, hj_eq ▸ (hP.2.2.2.1 ⟨j.val, hj_card⟩).2.2.1⟩, fun w ⟨hwS, hadj⟩ ↦ ?_⟩
      have hmem_edge : s(some v, w) ∈ Topt.edgeSet := hadj
      have hi_le : i.val ≤ Fintype.card V := le_of_lt (lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
      obtain ⟨m, him, hm_eq⟩ := (rootedPeeling_mem_edgeSet_iff hP i.val hi_le _ (fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (some_mem_sOpt _ _).mpr hv_rem
        · exact hwS)).mp hmem_edge
      rcases Sym2.eq_iff.mp hm_eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · have hm_eq_j : m = ⟨j.val, hj_card⟩ :=
          encodeLeaf_injective hTopt (Option.some.inj (hl.symm.trans (congrArg some hj_eq).symm))
        rw [hr, hm_eq_j]
      · exfalso
        rcases eq_or_ne m ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ with
          rfl | hm_ne
        · rw [encodeParentOpt_last_eq_none p.property p.val.1] at hl
          exact Option.some_ne_none v hl
        · have hm_lt : m.val < Fintype.card V - 1 :=
            lt_of_le_of_ne (Nat.le_pred_of_lt m.isLt) (fun h ↦ hm_ne (Fin.ext h))
          have hpm : encodeParentOpt Topt hTopt m = some (c ⟨m.val, hm_lt⟩) :=
              hpar_eq ⟨m.val, hm_lt⟩
          have hcm : c ⟨m.val, hm_lt⟩ = v := (Option.some.inj (hl.trans hpm)).symm
          exact hnot ⟨m.val, hm_lt⟩ him hcm
  have hi_le : i.val ≤ Fintype.card V := le_of_lt (lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
  have hs := encodeRemSet_spec hTopt i.val hi_le
  have hne : (encodeRemSet Topt i.val).Nonempty := Finset.card_pos.mp <| by
    have hsp := hs.2
    have hi_lt : i.val < Fintype.card V := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)
    exact Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_add] at hsp
      exact absurd (hsp ▸ hi_lt) (lt_irrefl _)
  have hmin := minLeafOpt_spec Topt (encodeRemSet Topt i.val) hs.1 hne
  have hmem_filt : (peel i).val ∈ avail := by
    rw [← hfilt_eq, Finset.mem_filter]
    exact ⟨hmin.1.1, hmin.1⟩
  refine ⟨hmem_filt, fun v hv ↦ ?_⟩
  rw [← hfilt_eq, Finset.mem_filter] at hv
  exact hmin.2 v hv.2

end RootedPruferBijection

section Counting

/-- Total number of singleton-rooted labeled trees on a finite nonempty vertex type `V` equals
`Nat.card V ^ (Nat.card V - 1)`. -/
theorem natCard_rootedTree (V : Type*) [Finite V] [Nonempty V] :
    Nat.card {p : V × SimpleGraph V // p.2.IsTree} = Nat.card V ^ (Nat.card V - 1) := by
  let _ := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [Nat.card_congr (rootedTreeEquivPruferSeq V), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Total number of singleton-rooted labeled trees on `V` (`Fintype.card` form) equals
`Fintype.card V ^ (Fintype.card V - 1)`. -/
theorem fintypeCard_rootedTree (V : Type*) [Fintype V] [Nonempty V]
    [Fintype {p : V × SimpleGraph V // p.2.IsTree}] :
    Fintype.card {p : V × SimpleGraph V // p.2.IsTree} =
      Fintype.card V ^ (Fintype.card V - 1) := by
  rw [← Nat.card_eq_fintype_card, natCard_rootedTree, Nat.card_eq_fintype_card]

end Counting

section Witnesses

/-- Positive enumeration witness on `Fin 3`: there are `3 ^ (3 - 1) = 9` rooted trees on `Fin 3`.
-/
theorem card_rootedTree_fin_three :
    Nat.card {p : Fin 3 × SimpleGraph (Fin 3) // p.2.IsTree} = 9 := by
  rw [natCard_rootedTree, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Positive non-maximal-root witness on `Fin 4`: `pathGraph 4` rooted at `0` (not `max' = 3`)
encodes under `rootedTreeEquivPruferSeq (Fin 4)` with non-root penultimate leaf and root `0` at
the penultimate coordinate, and decodes back cleanly via `rootOfSeq`. -/
theorem rootedTreeEquivPruferSeq_fin_four_nonmax :
    let hT := isTree_pathGraph_add_one 3
    let c := rootedTreeEquivPruferSeq (Fin 4) ⟨((0 : Fin 4), pathGraph 4), hT⟩
    c ⟨2, by decide⟩ = 0 ∧
      rootOfSeq (Fin 4) c = 0 ∧
      ((rootedTreeEquivPruferSeq (Fin 4)).symm c).val.1 = 0 ∧
      encodeLeaf (optionTreeOfForest (pathGraph 4) {0})
        (isTree_optionTreeOfForest (hT.isRootedForest_singleton 0)) ⟨2, by decide⟩ ≠ 0 := by
  intro hT c
  refine ⟨rootedTreeEquivPruferSeq_last (Fin 4) (by decide) ⟨((0 : Fin 4), pathGraph 4), hT⟩,
    ?_, ?_, encodeLeaf_ne_root_of_lt hT 0 ⟨2, by decide⟩ (by decide)⟩
  · rw [rootOfSeq_of_two_le (Fin 4) (by decide)]
    exact rootedTreeEquivPruferSeq_last (Fin 4) (by decide) ⟨((0 : Fin 4), pathGraph 4), hT⟩
  · rw [rootedTreeEquivPruferSeq_symm_fst, rootOfSeq_of_two_le (Fin 4) (by decide)]
    exact rootedTreeEquivPruferSeq_last (Fin 4) (by decide) ⟨((0 : Fin 4), pathGraph 4), hT⟩

end Witnesses

end SimpleGraph
