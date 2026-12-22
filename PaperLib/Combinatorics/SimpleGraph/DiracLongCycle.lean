/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.AlignedPaths
public import PaperLib.Combinatorics.SimpleGraph.LollipopCycles

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Dirac's Long Cycle Theorem in 2-Vertex-Connected Graphs

In any finite `2`-vertex-connected simple graph `G` in which every vertex has at least `k`
neighbors, `G` contains a simple cycle of length at least `min (|V|) (2 * k)`.

The proof combines an extremal lollipop `L` (`SimpleGraph.Lollipop` from
`PaperLib.Combinatorics.SimpleGraph.LollipopCycles`) with the aligned internally disjoint path
theorem (`SimpleGraph.IsVertexConnected.exists_aligned_internallyDisjoint_paths` from
`PaperLib.Combinatorics.SimpleGraph.AlignedPaths`). If the cycle of `L` has length strictly
less than `min (|V|) (2 * k)`, then the stem of `L` has positive length and all neighbors of the
stem tip lie on `L`. Either the tip has an interior neighbor on the cycle—yielding a gap-two
packing bound on its neighborhood—or all of its neighbors lie on the stem, in which case routing
two aligned internally disjoint paths from the second cycle vertex to the earliest tip-neighbor on
the stem and to the tip produces a strictly longer cycle.

All results in this module are proved under standard Lean axioms.

## Main Results

* `SimpleGraph.IsVertexConnected.exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard`:
  decidability-free `Fintype` form of Dirac's long cycle theorem using neighborhood cardinalities.
* `SimpleGraph.IsVertexConnected.exists_isCycle_min_card_two_mul_le_length`: `minDegree` threshold
  form of Dirac's long cycle theorem.
* `SimpleGraph.IsVertexConnected.exists_isCycle_min_card_two_mul_minDegree_le_length`:
  parameter-free `minDegree` form of Dirac's long cycle theorem.
* `SimpleGraph.IsVertexConnected.exists_isCycle_min_natCard_two_mul_le_length`: `Finite` /
  `Nat.card` form of Dirac's long cycle theorem requiring no `Fintype` or decidability instances.

## References

* Alexandr Kostochka, Ruth Luo, Grace McCourt, *On a property of $2$-connected graphs and
  Dirac's Theorem*, arXiv:2212.06897 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped List

namespace SimpleGraph

section DiracProofHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma two_sublist_end_support {a b : V} (p : G.Walk a b) {u : V}
    (hu : u ∈ p.support) (hub : u ≠ b) : [u, b] <+ p.support := by
  rw [← p.dropLast_support_concat] at hu ⊢
  have hu' := (List.mem_append.mp hu).resolve_right fun h ↦ hub (List.mem_singleton.mp h)
  simpa using (List.singleton_sublist.mpr hu').append (List.Sublist.refl [b])

private lemma not_two_sublist_swap_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {u v : α}
    (h₁ : [u, v] <+ l) (h₂ : [v, u] <+ l) : False := by
  induction l with
  | nil => cases h₁
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    rcases List.sublist_cons_iff.mp h₁ with h₁t | ⟨_, h₁eq, h₁sub⟩
    · rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact ih ht h₁t h₂t
      · obtain rfl := (List.cons.inj h₂eq).1
        exact hat (h₁t.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h₁eq
      rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact hat (h₂t.subset (by simp))
      · obtain rfl := (List.cons.inj h₂eq).1
        exact hat (List.singleton_sublist.mp h₁sub)

private lemma two_sublist_of_lt {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < j) (hj : j < l.length) : [l[i], l[j]] <+ l := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact (ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)).trans
          (List.sublist_cons_self _ _)

private lemma card_le_of_subset_Icc_of_not_adj_aux :
    ∀ d {a b : ℕ} {S : Finset ℕ}, b - a ≤ d →
      S ⊆ Finset.Icc a b → (∀ i ∈ S, i + 1 ∉ S) → S.card ≤ d / 2 + 1
  | 0, a, _, S, _, hsub, _ => by
    have hS : S ⊆ {a} := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_singleton.mpr (by omega)
    exact (Finset.card_le_card hS).trans (by simp)
  | 1, a, _, S, _, hsub, hno => by
    have hsub' : S ⊆ {a, a + 1} := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    by_cases haS : a ∈ S
    · have hS : S ⊆ {a} := fun x hx ↦ (Finset.mem_insert.mp (hsub' hx)).elim
        Finset.mem_singleton.mpr fun hx1 ↦ (hno a haS (Finset.mem_singleton.mp hx1 ▸ hx)).elim
      exact (Finset.card_le_card hS).trans (by simp)
    · have hS : S ⊆ {a + 1} := fun x hx ↦
        (Finset.mem_insert.mp (hsub' hx)).resolve_left fun h ↦ haS (h ▸ hx)
      exact (Finset.card_le_card hS).trans (by simp)
  | d + 2, a, b, S, hd, hsub, hno => by
    let S₁ := S.filter (· ≤ a + d)
    let S₂ := S.filter (a + d + 1 ≤ ·)
    have hunion : S = S₁ ∪ S₂ := by
      ext x
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx ↦ (le_or_gt x (a + d)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hS₁ : S₁.card ≤ d / 2 + 1 :=
      card_le_of_subset_Icc_of_not_adj_aux d (a := a) (b := a + d) (by omega)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub (Finset.mem_filter.mp hx).1)).1,
          (Finset.mem_filter.mp hx).2⟩)
        (fun i hi hi1 ↦ hno i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi1).1)
    have hS₂_sub : S₂ ⊆ {a + d + 1, a + d + 2} := fun x hx ↦ by
      have := (Finset.mem_Icc.mp (hsub (Finset.mem_filter.mp hx).1)).2
      have := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hS₂ : S₂.card ≤ 1 := by
      by_cases hd1 : a + d + 1 ∈ S₂
      · have honly : S₂ ⊆ {a + d + 1} := fun x hx ↦ (Finset.mem_insert.mp (hS₂_sub hx)).elim
          Finset.mem_singleton.mpr fun hx2 ↦ (hno (a + d + 1) (Finset.mem_filter.mp hd1).1
            (Finset.mem_singleton.mp hx2 ▸ (Finset.mem_filter.mp hx).1)).elim
        exact (Finset.card_le_card honly).trans (by simp)
      · have honly : S₂ ⊆ {a + d + 2} := fun x hx ↦
          (Finset.mem_insert.mp (hS₂_sub hx)).resolve_left fun h ↦ hd1 (h ▸ hx)
        exact (Finset.card_le_card honly).trans (by simp)
    have hcard := hunion ▸ Finset.card_union_le S₁ S₂
    omega

private lemma card_le_of_subset_Icc_of_not_adj {S : Finset ℕ} {a b : ℕ}
    (hsub : S ⊆ Finset.Icc a b) (hno : ∀ i ∈ S, i + 1 ∉ S) :
    S.card ≤ (b - a) / 2 + 1 :=
  card_le_of_subset_Icc_of_not_adj_aux (b - a) le_rfl hsub hno

private lemma mem_support_cycle_iff_mem_tail {u : V} {C : G.Walk u u} (hC : C.IsCycle) {x : V} :
    x ∈ C.support ↔ x ∈ C.support.tail := by
  rw [Walk.mem_support_iff]
  exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ C.end_mem_tail_support hC.not_nil) id, Or.inr⟩

private lemma length_stem_lt_of_adj_tip_getVert {L : G.Lollipop}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) (hℓ : 1 ≤ L.stem.length) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i < L.cycle.length) (hadj : G.Adj L.tip (L.cycle.getVert i)) :
    L.stem.length < i := by
  let R : G.Walk (L.cycle.getVert i) L.tip := (L.cycle.drop i).append L.stem
  have hR_path : R.IsPath := by
    refine (Walk.isPath_append (L.cycle.drop i) L.stem).mpr
      ⟨L.isCycle_cycle.isPath_drop (by omega), L.isPath_stem.tail,
        List.disjoint_left.mpr fun x hxD hxS ↦ L.isPath_stem.start_notMem_tail_support
          (L.mem_cycle_and_stem ((L.cycle.isSubwalk_drop i).support_subset hxD)
            (List.mem_of_mem_tail hxS) ▸ hxS)⟩
  have hC' : (Walk.cons hadj R).IsCycle :=
    (Walk.cons_isCycle_iff R hadj).mpr ⟨hR_path, fun he ↦ by
      have h1 : R.length = 1 := hR_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
      simp only [R, Walk.length_append, Walk.drop_length] at h1; omega⟩
  have hle := L.length_le_of_forall_not_betterThan hopt hC'
  simp only [R, Walk.length_cons, Walk.length_append, Walk.drop_length] at hle
  omega

private lemma add_length_stem_lt_of_adj_tip_getVert {L : G.Lollipop}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) (hℓ : 1 ≤ L.stem.length) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i < L.cycle.length) (hadj : G.Adj L.tip (L.cycle.getVert i)) :
    i + L.stem.length < L.cycle.length := by
  let Lrev : G.Lollipop :=
    { attach := L.attach, tip := L.tip, cycle := L.cycle.reverse, stem := L.stem
      isCycle_cycle := L.isCycle_cycle.reverse, isPath_stem := L.isPath_stem
      mem_cycle_and_stem := fun x hxC hxP ↦ L.mem_cycle_and_stem (by simpa using hxC) hxP }
  have hopt_rev : ∀ L' : G.Lollipop, ¬L'.BetterThan Lrev := fun L' hbt ↦
    hopt L' (by simpa [Lollipop.betterThan_def, Lrev] using hbt)
  have hadj_rev : G.Adj Lrev.tip (Lrev.cycle.getVert (L.cycle.length - i)) := by
    have heq : L.cycle.length - (L.cycle.length - i) = i := by omega
    simpa [Lrev, Walk.getVert_reverse, heq] using hadj
  have hlt := length_stem_lt_of_adj_tip_getVert hopt_rev (by simpa [Lrev] using hℓ)
    (i := L.cycle.length - i) (by omega)
    (by simpa [Lrev] using (by omega : L.cycle.length - i < L.cycle.length)) hadj_rev
  dsimp only [Lrev] at hlt
  omega

private lemma not_adj_tip_getVert_succ {L : G.Lollipop}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) (htipC : L.tip ∉ L.cycle.support) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i + 1 < L.cycle.length) (hadj : G.Adj L.tip (L.cycle.getVert i))
    (hadj1 : G.Adj L.tip (L.cycle.getVert (i + 1))) : False := by
  let R : G.Walk (L.cycle.getVert (i + 1)) (L.cycle.getVert i) :=
    (L.cycle.drop (i + 1)).append (L.cycle.take i)
  have hR_path : R.IsPath := by
    refine (Walk.isPath_append _ _).mpr ⟨L.isCycle_cycle.isPath_drop (by omega),
      (L.isCycle_cycle.isPath_take (by omega)).tail, List.disjoint_left.mpr fun x hxD hxT ↦ ?_⟩
    obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hxD
    rw [Walk.drop_length] at hm
    obtain ⟨n, hn_eq, hn⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_of_mem_tail hxT)
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at hn
    rw [Walk.take_getVert, Nat.min_eq_right hn, Walk.drop_getVert] at hn_eq
    have hn0 : n ≠ 0 := by
      rintro rfl
      have hmem : L.attach ∈ (L.cycle.take i).support.tail := by
        have heq_m : (L.cycle.drop (i + 1)).getVert m = L.attach := by
          rw [Walk.drop_getVert, ← hn_eq, Walk.getVert_zero]
        rw [heq_m] at hxT
        exact hxT
      exact (L.isCycle_cycle.isPath_take (by omega : i < L.cycle.length)).start_notMem_tail_support
        hmem
    have hinj := L.isCycle_cycle.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hn_eq
    omega
  have hR_supp : ∀ x ∈ R.support, x ∈ L.cycle.support := fun x hx ↦
    ((Walk.mem_support_append_iff _ _).mp hx).elim
      (fun hxD ↦ (L.cycle.isSubwalk_drop (i + 1)).support_subset hxD)
      (fun hxT ↦ (L.cycle.isSubwalk_take i).support_subset hxT)
  let R' : G.Walk (L.cycle.getVert (i + 1)) L.tip := R.concat hadj.symm
  have hR'_path : R'.IsPath := hR_path.concat (fun h ↦ htipC (hR_supp L.tip h)) hadj.symm
  have hC' : (Walk.cons hadj1 R').IsCycle :=
    (Walk.cons_isCycle_iff R' hadj1).mpr ⟨hR'_path, fun he ↦ by
      have h1 : R'.length = 1 := hR'_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
      have := L.isCycle_cycle.three_le_length
      simp only [R', R, Walk.length_concat, Walk.length_append, Walk.drop_length,
        Walk.take_length] at h1; omega⟩
  have hle := L.length_le_of_forall_not_betterThan hopt hC'
  have := L.isCycle_cycle.three_le_length
  simp only [R', R, Walk.length_cons, Walk.length_concat, Walk.length_append, Walk.drop_length,
    Walk.take_length] at hle
  omega

private lemma lollipop_case1_contradiction [Finite V] {L : G.Lollipop} {k : ℕ}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) (hdeg : k ≤ (G.neighborSet L.tip).ncard)
    (hc_lt : L.cycle.length < 2 * k) (hℓ : 1 ≤ L.stem.length)
    (hcase1 : ∃ i ∈ Finset.Icc 1 (L.cycle.length - 1), G.Adj L.tip (L.cycle.getVert i)) :
    False := by
  classical
  have := Fintype.ofFinite V
  have htip_ne : L.tip ≠ L.attach := fun heq ↦ by
    have h0 := (L.isPath_stem.getVert_eq_start_iff (i := L.stem.length) le_rfl).mp
      (L.stem.getVert_length.trans heq)
    omega
  have htipC : L.tip ∉ L.cycle.support := fun hC ↦
    htip_ne (L.mem_cycle_and_stem hC L.stem.end_mem_support)
  let I : Finset ℕ :=
    (Finset.Icc 1 (L.cycle.length - 1)).filter fun i ↦ G.Adj L.tip (L.cycle.getVert i)
  obtain ⟨i₀, hi₀Icc, hi₀adj⟩ := hcase1
  have hi₀2 : i₀ < L.cycle.length := by
    have := L.isCycle_cycle.three_le_length; have := (Finset.mem_Icc.mp hi₀Icc).2; omega
  have hi₀_lo := length_stem_lt_of_adj_tip_getVert hopt hℓ (Finset.mem_Icc.mp hi₀Icc).1 hi₀2 hi₀adj
  have hi₀_hi := add_length_stem_lt_of_adj_tip_getVert hopt hℓ (Finset.mem_Icc.mp hi₀Icc).1
    hi₀2 hi₀adj
  have hI_sub : I ⊆ Finset.Icc (L.stem.length + 1) (L.cycle.length - 1 - L.stem.length) :=
    fun i hi ↦ by
      obtain ⟨hiIcc, hiadj⟩ := Finset.mem_filter.mp hi
      have hi₁ := (Finset.mem_Icc.mp hiIcc).1
      have hi₂ : i < L.cycle.length := by have := (Finset.mem_Icc.mp hiIcc).2; omega
      have hlo := length_stem_lt_of_adj_tip_getVert hopt hℓ hi₁ hi₂ hiadj
      have hhi := add_length_stem_lt_of_adj_tip_getVert hopt hℓ hi₁ hi₂ hiadj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI_no : ∀ i ∈ I, i + 1 ∉ I := fun i hi hi1 ↦ by
    obtain ⟨hiIcc, hiadj⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1Icc, hi1adj⟩ := Finset.mem_filter.mp hi1
    exact not_adj_tip_getVert_succ hopt htipC (Finset.mem_Icc.mp hiIcc).1
      (by have := (Finset.mem_Icc.mp hi1Icc).2; omega) hiadj hi1adj
  have hI_card : I.card ≤ (L.cycle.length - 2 * L.stem.length) / 2 := by
    have hle := card_le_of_subset_Icc_of_not_adj hI_sub hI_no
    omega
  let FP : Finset V := L.stem.support.toFinset.erase L.tip
  have hFP_card : FP.card = L.stem.length := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr L.stem.end_mem_support),
      List.toFinset_card_of_nodup L.isPath_stem.support_nodup, Walk.length_support,
      Nat.add_sub_cancel]
  have hN_sub : G.neighborFinset L.tip ⊆ FP ∪ I.image L.cycle.getVert := fun w hw ↦ by
    have hadj : G.Adj L.tip w := (G.mem_neighborFinset L.tip w).mp hw
    rcases L.mem_cycle_or_stem_of_adj_tip hopt hadj with hwC | hwP
    · by_cases hwa : w = L.attach
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hadj.ne', List.mem_toFinset.mpr (hwa ▸ L.stem.start_mem_support)⟩)
      · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hwC
        have hi01 : i ≠ 0 ∧ i ≠ L.cycle.length :=
          ⟨fun h ↦ hwa (h ▸ Walk.getVert_zero _), fun h ↦ hwa (h ▸ Walk.getVert_length _)⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hadj⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hadj.ne', List.mem_toFinset.mpr hwP⟩)
  have hN_card : (G.neighborSet L.tip).ncard ≤
      L.stem.length + (L.cycle.length - 2 * L.stem.length) / 2 := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]
    calc (G.neighborFinset L.tip).card
        ≤ (FP ∪ I.image L.cycle.getVert).card := Finset.card_le_card hN_sub
      _ ≤ FP.card + (I.image L.cycle.getVert).card := Finset.card_union_le _ _
      _ ≤ L.stem.length + I.card := Nat.add_le_add hFP_card.le Finset.card_image_le
      _ ≤ L.stem.length + (L.cycle.length - 2 * L.stem.length) / 2 := Nat.add_le_add_left hI_card _
  omega

private lemma exists_eq_append_last_mem (F : Finset V) {x t : V} (R : G.Walk x t) (hxF : x ∈ F) :
    ∃ (a : V) (T : G.Walk x a) (S : G.Walk a t),
      R = T.append S ∧ a ∈ F ∧ ∀ v ∈ S.support, v ≠ a → v ∉ F := by
  classical
  obtain ⟨a, B, W₂, hrev, haF, hBF, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support F R.reverse ⟨x, R.reverse.end_mem_support, hxF⟩
  exact ⟨a, W₂.reverse, B.reverse, by simpa using congrArg Walk.reverse hrev, haF,
    fun v hv hva ↦ hBF v (by simpa using hv) hva⟩

private lemma spine_sublist_of_stem_lt {L : G.Lollipop} {m₁ m₂ : ℕ}
    (h₁₂ : m₁ < m₂) (hm₂ : m₂ ≤ L.stem.length) :
    [L.stem.getVert m₁, L.stem.getVert m₂] <+ (L.cycle.tail.append L.stem).support := by
  have hlen : m₂ < L.stem.support.length := by rw [Walk.length_support]; omega
  have hsub : [L.stem.getVert m₁, L.stem.getVert m₂] <+ L.stem.support := by
    rw [L.stem.getVert_eq_support_getElem (h₁₂.le.trans hm₂), L.stem.getVert_eq_support_getElem hm₂]
    exact two_sublist_of_lt h₁₂ hlen
  exact hsub.trans (L.cycle.tail.support_suffix_support_append L.stem).sublist

private lemma exists_longer_cycle_arc {u a₁ a₂ : V} {C : G.Walk u u}
    (hC : C.IsCycle) (ha₁ : a₁ ∈ C.support) (ha₂ : a₂ ∈ C.support) (hne : a₁ ≠ a₂) :
    ∃ Q : G.Walk a₂ a₁, Q.IsPath ∧ (∀ v ∈ Q.support, v ∈ C.support) ∧
      C.length ≤ 2 * Q.length ∧ 2 ≤ Q.length := by
  classical
  let C' := C.rotate a₂ ha₂
  have hC' : C'.IsCycle := hC.rotate ha₂
  have ha₁' : a₁ ∈ C'.support := (C.mem_support_rotate_iff a₂ ha₂).mpr ha₁
  let A₁ : G.Walk a₂ a₁ := C'.takeUntil a₁ ha₁'
  let A₂ : G.Walk a₂ a₁ := (C'.dropUntil a₁ ha₁').reverse
  have hA₁ : A₁.IsPath := hC'.isPath_takeUntil ha₁'
  have hcyc_app : (A₁.append (C'.dropUntil a₁ ha₁')).IsCycle := by
    dsimp only [A₁]; rw [Walk.take_spec]; exact hC'
  have hA₂ : A₂.IsPath := (hcyc_app.isPath_of_append_right (Walk.not_nil_of_ne hne.symm)).reverse
  have hsum : A₁.length + A₂.length = C.length := by
    have h := congrArg Walk.length (C'.take_spec ha₁')
    rw [Walk.length_append, C.length_rotate a₂ ha₂] at h
    simpa [A₁, A₂] using h
  have hC₃ := hC.three_le_length
  by_cases hle : A₁.length ≤ A₂.length
  · exact ⟨A₂, hA₂, fun v hv ↦ (C.mem_support_rotate_iff a₂ ha₂).mp
      (C'.support_dropUntil_subset_support ha₁' (by simpa [A₂] using hv)), by omega, by omega⟩
  · exact ⟨A₁, hA₁, fun v hv ↦ (C.mem_support_rotate_iff a₂ ha₂).mp
      (C'.support_takeUntil_subset_support ha₁' hv), by omega, by omega⟩

private lemma exists_stem_detour_path {L : G.Lollipop} {r₁ r' r : ℕ}
    (hr₁r' : r₁ ≤ r') (hr'r : r' < r) (hrℓ : r ≤ L.stem.length)
    (hadj : G.Adj L.tip (L.stem.getVert r')) :
    ∃ W : G.Walk (L.stem.getVert r₁) (L.stem.getVert r),
      W.IsPath ∧
      (∀ v ∈ W.support, ∃ m ∈ Finset.Icc r₁ L.stem.length, L.stem.getVert m = v) ∧
      L.tip ∈ W.support ∧
      (∀ m, r₁ ≤ m → m ≤ L.stem.length → (m ≤ r' ∨ r ≤ m) → L.stem.getVert m ∈ W.support) := by
  have heq₁ : (L.stem.take r').getVert r₁ = L.stem.getVert r₁ := by
    rw [Walk.take_getVert, Nat.min_eq_right hr₁r']
  let W₁ : G.Walk (L.stem.getVert r₁) (L.stem.getVert r') :=
    ((L.stem.take r').drop r₁).copy heq₁ rfl
  let W₂ : G.Walk L.tip (L.stem.getVert r) := (L.stem.drop r).reverse
  have hW₁_mem : ∀ {v : V}, v ∈ W₁.support ↔ ∃ m ∈ Finset.Icc r₁ r', L.stem.getVert m = v := by
    intro v; constructor
    · intro hv
      obtain ⟨d, rfl, hd⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      simp only [W₁, Walk.length_copy, Walk.drop_length, Walk.take_length] at hd
      rw [Nat.min_eq_left (hr'r.le.trans hrℓ)] at hd
      exact ⟨r₁ + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        simp [W₁, Walk.take_getVert, Nat.min_eq_right (by omega : r₁ + d ≤ r')]⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
      have heq_v : W₁.getVert (m - r₁) = L.stem.getVert m := by
        simp [W₁, Walk.take_getVert, Nat.min_eq_right hm₂, Nat.add_sub_of_le hm₁]
      exact heq_v ▸ W₁.getVert_mem_support (m - r₁)
  have hW₂_mem : ∀ {v : V}, v ∈ W₂.support ↔
      ∃ m ∈ Finset.Icc r L.stem.length, L.stem.getVert m = v := by
    intro v; constructor
    · intro hv
      rw [Walk.support_reverse, List.mem_reverse] at hv
      obtain ⟨d, rfl, hd⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rw [Walk.drop_length] at hd
      exact ⟨r + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (L.stem.drop_getVert r d).symm⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
      rw [Walk.support_reverse, List.mem_reverse]
      have heq_v : (L.stem.drop r).getVert (m - r) = L.stem.getVert m := by
        rw [Walk.drop_getVert, Nat.add_sub_of_le hm₁]
      exact heq_v ▸ (L.stem.drop r).getVert_mem_support (m - r)
  let W : G.Walk (L.stem.getVert r₁) (L.stem.getVert r) := W₁.append (Walk.cons hadj.symm W₂)
  have hW₂_path : W₂.IsPath := (L.isPath_stem.drop r).reverse
  have hW_path : W.IsPath := by
    refine (Walk.isPath_append W₁ (Walk.cons hadj.symm W₂)).mpr
      ⟨(Walk.isPath_copy _ _ _).mpr ((L.isPath_stem.take r').drop r₁),
        by simpa using hW₂_path, List.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    rw [Walk.support_cons, List.tail_cons] at hv₂
    obtain ⟨m₁, hm₁, rfl⟩ := hW₁_mem.mp hv₁
    obtain ⟨m₂, hm₂, heq⟩ := hW₂_mem.mp hv₂
    have hinj := L.isPath_stem.getVert_injOn (Finset.mem_Icc.mp hm₂).2
      ((Finset.mem_Icc.mp hm₁).2.trans (hr'r.le.trans hrℓ)) heq
    have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega
  refine ⟨W, hW_path, fun v hv ↦ ?_,
    Walk.support_subset_support_append_right _ _ (List.mem_cons_of_mem _ W₂.start_mem_support),
    fun m hm₁ hm₂ hsplit ↦ hsplit.elim
      (fun hm_lo ↦ Walk.support_subset_support_append_left _ _
        (hW₁_mem.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm₁, hm_lo⟩, rfl⟩))
      (fun hm_hi ↦ Walk.support_subset_support_append_right _ _
        (List.mem_cons_of_mem _ (hW₂_mem.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_hi, hm₂⟩, rfl⟩)))⟩
  rcases (Walk.mem_support_append_iff W₁ (Walk.cons hadj.symm W₂)).mp hv with hv₁ | hv₂
  · obtain ⟨m, hm, rfl⟩ := hW₁_mem.mp hv₁
    exact ⟨m, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (Finset.mem_Icc.mp hm).2.trans (hr'r.le.trans hrℓ)⟩, rfl⟩
  · rcases List.mem_cons.mp hv₂ with rfl | hv₂'
    · exact ⟨r', Finset.mem_Icc.mpr ⟨hr₁r', hr'r.le.trans hrℓ⟩, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := hW₂_mem.mp hv₂'
      exact ⟨m, Finset.mem_Icc.mpr ⟨hr₁r'.trans (hr'r.le.trans (Finset.mem_Icc.mp hm).1),
        (Finset.mem_Icc.mp hm).2⟩, rfl⟩

private lemma not_isPath_snd_to_tip_avoiding_cycle {L : G.Lollipop}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) {P₂ : G.Walk L.cycle.snd L.tip}
    (hP₂ : P₂.IsPath) (hP₂_C : ∀ v ∈ P₂.support, v ≠ L.cycle.snd → v ∉ L.cycle.support) :
    False := by
  classical
  have hc3 : 3 ≤ L.cycle.length := L.isCycle_cycle.three_le_length
  have hxa : L.cycle.snd ≠ L.attach := fun h ↦ by
    have := (L.isCycle_cycle.getVert_endpoint_iff (i := 1) (by omega)).mp h; omega
  have hxP : L.cycle.snd ∉ L.stem.support :=
    fun hxP' ↦ hxa (L.mem_cycle_and_stem (L.cycle.getVert_mem_support 1) hxP')
  let FP : Finset V := L.stem.support.toFinset
  obtain ⟨u_m, B, W₂_rem, hP₂_B, hu_mFP, hBFP, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support FP P₂
      ⟨L.tip, P₂.end_mem_support, List.mem_toFinset.mpr L.stem.end_mem_support⟩
  have hu_mP : u_m ∈ L.stem.support := List.mem_toFinset.mp hu_mFP
  have hB_sub : B.support ⊆ P₂.support := hP₂_B ▸ Walk.support_subset_support_append_left B W₂_rem
  have hu_m_ne_att : L.attach ≠ u_m := fun h ↦
    hP₂_C L.attach (h ▸ hB_sub B.end_mem_support) hxa.symm L.cycle.start_mem_support
  let R_arc : G.Walk u_m L.attach := (L.stem.takeUntil u_m hu_mP).reverse
  have hC_bad : ((B.append R_arc).append L.cycle.tail.reverse).IsCycle :=
    L.isCycle_cycle.isPath_tail.isCycle_append_append_reverse (hP₂_B ▸ hP₂).of_append_left
      (L.isPath_stem.takeUntil hu_mP).reverse hu_m_ne_att
      (fun v hvCt hvB ↦ Classical.not_not.mp fun hvx ↦
        hP₂_C v (hB_sub hvB) hvx ((L.cycle.isSubwalk_drop 1).support_subset hvCt))
      (fun v hvCt hvR ↦ L.mem_cycle_and_stem ((L.cycle.isSubwalk_drop 1).support_subset hvCt)
        (L.stem.support_takeUntil_subset_support hu_mP (by simpa [R_arc] using hvR)))
      (fun v hvB hvR ↦ Classical.not_not.mp fun hvu ↦ hBFP v hvB hvu
        (List.mem_toFinset.mpr (L.stem.support_takeUntil_subset_support hu_mP
          (by simpa [R_arc] using hvR))))
  have hB_pos : 1 ≤ B.length := Nat.pos_of_ne_zero fun h0 ↦
    hxP ((Walk.eq_of_length_eq_zero h0) ▸ hu_mP)
  have hR_pos : 1 ≤ R_arc.length := Nat.pos_of_ne_zero fun h0 ↦
    hu_m_ne_att (Walk.eq_of_length_eq_zero h0).symm
  have hle := L.length_le_of_forall_not_betterThan hopt hC_bad
  have htail_len : L.cycle.tail.length = L.cycle.length - 1 := by simp [Walk.tail]
  simp only [Walk.length_append, Walk.length_reverse, htail_len] at hle
  omega

private lemma lollipop_case2_four_piece_contradiction [Finite V] {L : G.Lollipop} {k : ℕ}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) (hdeg : k ≤ (G.neighborSet L.tip).ncard)
    (hc_lt : L.cycle.length < 2 * k) (hN_stem : ∀ w, G.Adj L.tip w → w ∈ L.stem.support)
    {Y : Finset V} {a₁ a₂ z b₂ : V}
    (ha₁C : a₁ ∈ L.cycle.support) (ha₂C : a₂ ∈ L.cycle.support) (ha₁₂ : a₁ ≠ a₂)
    (hCY_eq_z : ∀ v ∈ L.cycle.support, v ∈ Y → v = z)
    {S₁ : G.Walk a₁ z} (hS₁_path : S₁.IsPath)
    (hS₁_C : ∀ v ∈ S₁.support, v ≠ a₁ → v ∉ L.cycle.support)
    (hS₁_Y : ∀ v ∈ S₁.support, v ∈ Y → v = z)
    {S₂ : G.Walk a₂ b₂} (hS₂_path : S₂.IsPath)
    (hS₂_C : ∀ v ∈ S₂.support, v ≠ a₂ → v ∉ L.cycle.support)
    (hS₂_Y : ∀ v ∈ S₂.support, v ≠ b₂ → v ∉ Y)
    (hS₁₂_disj : ∀ v, v ∈ S₁.support → v ∈ S₂.support → False)
    {W_Y : G.Walk z b₂} (hWY_path : W_Y.IsPath) (hWY_Y : ∀ v ∈ W_Y.support, v ∈ Y)
    (htip_WY : L.tip ∈ W_Y.support) (hN_WY : ∀ w, G.Adj L.tip w → w ∈ W_Y.support) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨Q, hQ_path, hQ_C, hc2Q, hQ2⟩ := exists_longer_cycle_arc L.isCycle_cycle ha₁C ha₂C ha₁₂
  have hQS₁_path : (Q.append S₁).IsPath := (Walk.isPath_append Q S₁).mpr
    ⟨hQ_path, hS₁_path.tail, List.disjoint_left.mpr fun v hvQ hvS₁ ↦
      hS₁_C v (List.mem_of_mem_tail hvS₁)
        (fun h ↦ hS₁_path.start_notMem_tail_support (h ▸ hvS₁)) (hQ_C v hvQ)⟩
  have hQSW_path : ((Q.append S₁).append W_Y).IsPath :=
    (Walk.isPath_append (Q.append S₁) W_Y).mpr ⟨hQS₁_path, hWY_path.tail,
      List.disjoint_left.mpr fun v hvQS hvWY ↦ by
        have hvY : v ∈ Y := hWY_Y v (List.mem_of_mem_tail hvWY)
        have hvz : v ≠ z := fun h ↦ hWY_path.start_notMem_tail_support (h ▸ hvWY)
        rcases (Walk.mem_support_append_iff Q S₁).mp hvQS with hvQ | hvS₁
        · exact hvz (hCY_eq_z v (hQ_C v hvQ) hvY)
        · exact hvz (hS₁_Y v hvS₁ hvY)⟩
  let C' : G.Walk a₂ a₂ := ((Q.append S₁).append W_Y).append S₂.reverse
  have hC'_cyc : C'.IsCycle := by
    refine hQSW_path.isCycle_append hS₂_path.reverse
      (List.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_) (.inl (by simp only [Walk.length_append]; omega))
    have hva₂ : v ≠ a₂ := fun h ↦ hQSW_path.start_notMem_tail_support (h ▸ hv₁)
    have hvb₂ : v ≠ b₂ := fun h ↦ hS₂_path.reverse.start_notMem_tail_support (h ▸ hv₂)
    have hvS₂ : v ∈ S₂.support := by simpa using List.mem_of_mem_tail hv₂
    rcases (Walk.mem_support_append_iff _ _).mp (List.mem_of_mem_tail hv₁) with hvQS | hvWY
    · rcases (Walk.mem_support_append_iff Q S₁).mp hvQS with hvQ | hvS₁
      · exact hS₂_C v hvS₂ hva₂ (hQ_C v hvQ)
      · exact hS₁₂_disj v hvS₁ hvS₂
    · exact hS₂_Y v hvS₂ hvb₂ (hWY_Y v hvWY)
  let FQ : Finset V := Q.support.toFinset
  let FN : Finset V := insert L.tip (G.neighborFinset L.tip)
  have hFQ_card : FQ.card = Q.length + 1 := by
    rw [List.toFinset_card_of_nodup hQ_path.support_nodup, Walk.length_support]
  have hFN_card : k + 1 ≤ FN.card := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self L.tip),
      card_neighborFinset_eq_degree, ← ncard_neighborSet]
    omega
  have hinter_sub : FQ ∩ FN ⊆ {L.attach} := fun v hv ↦ by
    obtain ⟨hvQ, hvN⟩ := Finset.mem_inter.mp hv
    have hvP : v ∈ L.stem.support := (Finset.mem_insert.mp hvN).elim (· ▸ L.stem.end_mem_support)
      fun h ↦ hN_stem v ((G.mem_neighborFinset L.tip v).mp h)
    exact Finset.mem_singleton.mpr (L.mem_cycle_and_stem (hQ_C v (List.mem_toFinset.mp hvQ)) hvP)
  have hinter_card : (FQ ∩ FN).card ≤ 1 := (Finset.card_le_card hinter_sub).trans (by simp)
  have hunion_sub : FQ ∪ FN ⊆ C'.support.tail.toFinset := fun v hv ↦ by
    rw [List.mem_toFinset, ← mem_support_cycle_iff_mem_tail hC'_cyc]
    rcases Finset.mem_union.mp hv with hvQ | hvN
    · exact Walk.support_subset_support_append_left _ _
        (Walk.support_subset_support_append_left _ _
          (Walk.support_subset_support_append_left _ _ (List.mem_toFinset.mp hvQ)))
    · have hvWY : v ∈ W_Y.support := (Finset.mem_insert.mp hvN).elim (· ▸ htip_WY)
        fun h ↦ hN_WY v ((G.mem_neighborFinset L.tip v).mp h)
      exact Walk.support_subset_support_append_left _ _
        (Walk.support_subset_support_append_right _ _ hvWY)
  have hC'_card : C'.support.tail.toFinset.card = C'.length := by
    rw [List.toFinset_card_of_nodup hC'_cyc.support_nodup, List.length_tail,
      Walk.length_support, Nat.add_sub_cancel]
  have hunion_le : (FQ ∪ FN).card ≤ C'.length := hC'_card ▸ Finset.card_le_card hunion_sub
  have hcard_id := Finset.card_union_add_card_inter FQ FN
  have hle_c := L.length_le_of_forall_not_betterThan hopt hC'_cyc
  omega

private lemma lollipop_case2_contradiction [Finite V] (hG : G.IsVertexConnected 2)
    {L : G.Lollipop} {k : ℕ} (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L)
    (hdeg : k ≤ (G.neighborSet L.tip).ncard) (hc_lt : L.cycle.length < 2 * k)
    (hcase2 : ∀ i ∈ Finset.Icc 1 (L.cycle.length - 1), ¬G.Adj L.tip (L.cycle.getVert i)) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hc3 : 3 ≤ L.cycle.length := L.isCycle_cycle.three_le_length
  have hk2 : 2 ≤ k := by omega
  have hN_stem : ∀ w, G.Adj L.tip w → w ∈ L.stem.support := fun w hw ↦ by
    rcases L.mem_cycle_or_stem_of_adj_tip hopt hw with hwC | hwP
    · by_cases hwa : w = L.attach
      · exact hwa ▸ L.stem.start_mem_support
      · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hwC
        have hi0c : i ≠ 0 ∧ i ≠ L.cycle.length :=
          ⟨fun h ↦ hwa (h ▸ Walk.getVert_zero L.cycle),
            fun h ↦ hwa (h ▸ Walk.getVert_length L.cycle)⟩
        exact (hcase2 i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hw).elim
    · exact hwP
  let J : Finset ℕ := (Finset.range L.stem.length).filter fun m ↦ G.Adj L.tip (L.stem.getVert m)
  have hJ_img : J.image L.stem.getVert = G.neighborFinset L.tip := by
    ext w
    simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_range, mem_neighborFinset]
    refine ⟨fun ⟨m, ⟨_, hadj⟩, hmw⟩ ↦ hmw ▸ hadj, fun hadj ↦ ?_⟩
    obtain ⟨m, hm_eq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp (hN_stem w hadj)
    have hm_ne : m ≠ L.stem.length :=
      fun h ↦ hadj.ne' (hm_eq.symm.trans (h ▸ Walk.getVert_length L.stem))
    exact ⟨m, ⟨by omega, hm_eq.symm ▸ hadj⟩, hm_eq⟩
  have hJ_card : k ≤ J.card := by
    have hinj : Set.InjOn L.stem.getVert (J : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq ↦
      L.isPath_stem.getVert_injOn
        (Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1).le
        (Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1).le heq
    have hcard_eq : J.card = (G.neighborSet L.tip).ncard := by
      rw [ncard_neighborSet, ← card_neighborFinset_eq_degree, ← hJ_img,
        Finset.card_image_of_injOn hinj]
    omega
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  let r₁ : ℕ := J.min' hJ_ne
  have hr₁J : r₁ ∈ J := Finset.min'_mem J hJ_ne
  have hr₁_lt : r₁ < L.stem.length := Finset.mem_range.mp (Finset.mem_filter.mp hr₁J).1
  let z : V := L.stem.getVert r₁
  let x : V := L.cycle.snd
  let y : V := L.tip
  have hzy : z ≠ y := (Finset.mem_filter.mp hr₁J).2.ne'
  have hxC : x ∈ L.cycle.support := L.cycle.getVert_mem_support 1
  have hxa : x ≠ L.attach := fun h ↦ by
    have := (L.isCycle_cycle.getVert_endpoint_iff (i := 1) (by omega)).mp h; omega
  have hzx : z ≠ x := fun h ↦
    hxa (L.mem_cycle_and_stem hxC (h ▸ L.stem.getVert_mem_support r₁))
  let P' : G.Walk x y := L.cycle.tail.append L.stem
  have hP' : P'.IsPath := (Walk.isPath_append L.cycle.tail L.stem).mpr
    ⟨L.isCycle_cycle.isPath_tail, L.isPath_stem.tail,
      List.disjoint_left.mpr fun v hvC hvP ↦ L.isPath_stem.start_notMem_tail_support
        (L.mem_cycle_and_stem ((L.cycle.isSubwalk_drop 1).support_subset hvC)
          (List.mem_of_mem_tail hvP) ▸ hvP)⟩
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hal₁, -⟩ :=
    hG.exists_aligned_internallyDisjoint_paths hP' z
  have honly : ∀ ⦃w : V⦄, w ∈ P₁.support → w ∈ P₂.support → w = x :=
    (Walk.areInternallyDisjoint_of_ne_iff hzy).mp hdisj
  let Y : Finset V := (Finset.Icc r₁ L.stem.length).image L.stem.getVert
  have hyY : y ∈ Y := Finset.mem_image.mpr ⟨L.stem.length, Finset.mem_Icc.mpr ⟨hr₁_lt.le, le_rfl⟩,
    Walk.getVert_length L.stem⟩
  have hP₁_Y : ∀ v ∈ P₁.support, v ∈ Y → v = z := fun v hv₁ hvY ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hvY
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
    by_contra hne
    have hlt : r₁ < m := Nat.lt_of_le_of_ne hm₁ fun h ↦ hne (congrArg L.stem.getVert h.symm)
    exact not_two_sublist_swap_of_nodup hP₁.support_nodup
      (Walk.isAlignedWith_def.mp hal₁ P₁.end_mem_support hv₁ (spine_sublist_of_stem_lt hlt hm₂))
      (two_sublist_end_support P₁ hv₁ hne)
  let FC : Finset V := L.cycle.support.toFinset
  obtain ⟨a₁, T₁, S₁, hP₁_eq, ha₁FC, hS₁_FC⟩ :=
    exists_eq_append_last_mem FC P₁ (List.mem_toFinset.mpr hxC)
  obtain ⟨a₂, T₂, S₂_full, hP₂_eq, ha₂FC, hS₂_full_FC⟩ :=
    exists_eq_append_last_mem FC P₂ (List.mem_toFinset.mpr hxC)
  have ha₁C : a₁ ∈ L.cycle.support := List.mem_toFinset.mp ha₁FC
  have ha₂C : a₂ ∈ L.cycle.support := List.mem_toFinset.mp ha₂FC
  have hS₁_C : ∀ v ∈ S₁.support, v ≠ a₁ → v ∉ L.cycle.support := fun v hv hne hvC ↦
    hS₁_FC v hv hne (List.mem_toFinset.mpr hvC)
  have hS₂_full_C : ∀ v ∈ S₂_full.support, v ≠ a₂ → v ∉ L.cycle.support := fun v hv hne hvC ↦
    hS₂_full_FC v hv hne (List.mem_toFinset.mpr hvC)
  have hS₁_sub : S₁.support ⊆ P₁.support :=
    hP₁_eq ▸ Walk.support_subset_support_append_right T₁ S₁
  have hS₂_full_sub : S₂_full.support ⊆ P₂.support :=
    hP₂_eq ▸ Walk.support_subset_support_append_right T₂ S₂_full
  have hCY_eq_z : ∀ v ∈ L.cycle.support, v ∈ Y → v = z := fun v hvC hvY ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hvY
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
    have heq_a : L.stem.getVert m = L.stem.getVert 0 :=
      (L.mem_cycle_and_stem hvC (L.stem.getVert_mem_support m)).trans
        (Walk.getVert_zero L.stem).symm
    have hm0 : m = 0 := L.isPath_stem.getVert_injOn hm₂ (Nat.zero_le _) heq_a
    exact congrArg L.stem.getVert (by omega : m = r₁)
  have ha₁₂ : a₁ ≠ a₂ := fun heq_a ↦ by
    have ha₂x : a₂ = x := heq_a.symm.trans (honly (hS₁_sub S₁.start_mem_support)
      (heq_a ▸ hS₂_full_sub S₂_full.start_mem_support))
    subst ha₂x
    obtain rfl : T₂ = .nil :=
      Walk.Nil.eq_nil (Walk.isPath_iff_nil.mp (hP₂_eq ▸ hP₂).of_append_left)
    exact not_isPath_snd_to_tip_avoiding_cycle hopt hP₂ (by simpa [hP₂_eq] using hS₂_full_C)
  obtain ⟨b₂, S₂, U₂, hS₂_eq, hb₂Y, hS₂_Y, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support Y S₂_full ⟨y, S₂_full.end_mem_support, hyY⟩
  have hS₂_sub_full : S₂.support ⊆ S₂_full.support :=
    hS₂_eq ▸ Walk.support_subset_support_append_left S₂ U₂
  have hS₂_sub : S₂.support ⊆ P₂.support := fun v hv ↦ hS₂_full_sub (hS₂_sub_full hv)
  have hS₂_C : ∀ v ∈ S₂.support, v ≠ a₂ → v ∉ L.cycle.support := fun v hv ↦
    hS₂_full_C v (hS₂_sub_full hv)
  have hS₁₂_disj : ∀ v, v ∈ S₁.support → v ∈ S₂.support → False := fun v hv₁ hv₂ ↦ by
    have hvx : v = x := honly (hS₁_sub hv₁) (hS₂_sub hv₂)
    have hva₁ : v = a₁ := Classical.not_not.mp fun h ↦ hS₁_C v hv₁ h (hvx ▸ hxC)
    have hva₂ : v = a₂ := Classical.not_not.mp fun h ↦ hS₂_C v hv₂ h (hvx ▸ hxC)
    exact ha₁₂ (hva₁.symm.trans hva₂)
  have hb₂z : b₂ ≠ z := fun h ↦ hzx (honly P₁.end_mem_support (h ▸ hS₂_sub S₂.end_mem_support))
  obtain ⟨r, hrIcc, hrb₂⟩ := Finset.mem_image.mp hb₂Y
  obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp hrIcc
  have hr_gt : r₁ < r :=
    Nat.lt_of_le_of_ne hr_lo fun h ↦ hb₂z (hrb₂.symm.trans (congrArg L.stem.getVert h.symm))
  let J_lt : Finset ℕ := J.filter (· < r)
  have hr₁J_lt : r₁ ∈ J_lt := Finset.mem_filter.mpr ⟨hr₁J, hr_gt⟩
  let r' : ℕ := J_lt.max' ⟨r₁, hr₁J_lt⟩
  have hr'J_lt : r' ∈ J_lt := Finset.max'_mem J_lt ⟨r₁, hr₁J_lt⟩
  obtain ⟨W_Y0, hWY0_path, hWY0_Y, htip_WY0, hWY0_cover⟩ := exists_stem_detour_path
    (Finset.le_max' J_lt r₁ hr₁J_lt) (Finset.mem_filter.mp hr'J_lt).2 hr_hi
    (Finset.mem_filter.mp (Finset.mem_filter.mp hr'J_lt).1).2
  let W_Y : G.Walk z b₂ := W_Y0.copy rfl hrb₂
  have hWY_supp : W_Y.support = W_Y0.support := Walk.support_copy _ _ _
  refine lollipop_case2_four_piece_contradiction hopt hdeg hc_lt hN_stem ha₁C ha₂C ha₁₂ hCY_eq_z
    (hP₁_eq ▸ hP₁).of_append_right hS₁_C (fun v hv ↦ hP₁_Y v (hS₁_sub hv))
    (hS₂_eq ▸ (hP₂_eq ▸ hP₂).of_append_right).of_append_left hS₂_C hS₂_Y hS₁₂_disj
    ((Walk.isPath_copy _ _ _).mpr hWY0_path)
    (fun v hv ↦ by
      obtain ⟨m, hm, rfl⟩ := hWY0_Y v (hWY_supp ▸ hv)
      exact Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    (hWY_supp ▸ htip_WY0) fun w hw ↦ ?_
  have hwN : w ∈ G.neighborFinset L.tip := (G.mem_neighborFinset L.tip w).mpr hw
  rw [← hJ_img, Finset.mem_image] at hwN
  obtain ⟨m, hmJ, rfl⟩ := hwN
  have hm_lt : m < L.stem.length := Finset.mem_range.mp (Finset.mem_filter.mp hmJ).1
  have hsplit : m ≤ r' ∨ r ≤ m := by
    by_cases hmr : m < r
    · exact .inl (Finset.le_max' J_lt m (Finset.mem_filter.mpr ⟨hmJ, hmr⟩))
    · exact .inr (by omega)
  exact hWY_supp ▸ hWY0_cover m (Finset.min'_le J m hmJ) hm_lt.le hsplit

end DiracProofHelpers

section DiracLongCycle

/-- **Dirac's long cycle theorem (`ncard` form).** In any finite `2`-vertex-connected simple graph
`G` in which every vertex has at least `k` neighbors, `G` contains a cycle of length at least
`min (Fintype.card V) (2 * k)`. No decidability instances on `V` or `G.Adj` are required. -/
theorem IsVertexConnected.exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {k : ℕ}
    (hdeg : ∀ v : V, k ≤ (G.neighborSet v).ncard) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ min (Fintype.card V) (2 * k) ≤ C.length := by
  classical
  obtain ⟨L, hopt⟩ := hG.exists_not_betterThan_lollipop
  by_cases hle : min (Fintype.card V) (2 * k) ≤ L.cycle.length
  · exact ⟨L.attach, L.cycle, L.isCycle_cycle, hle⟩
  · exfalso
    rw [not_le, lt_min_iff] at hle
    obtain ⟨hlt_n, hlt_2k⟩ := hle
    have hℓ : 1 ≤ L.stem.length :=
      L.one_le_length_stem_of_length_cycle_lt (hG.connected (by simp)) hopt hlt_n
    by_cases hcase1 : ∃ i ∈ Finset.Icc 1 (L.cycle.length - 1), G.Adj L.tip (L.cycle.getVert i)
    · exact lollipop_case1_contradiction hopt (hdeg L.tip) hlt_2k hℓ hcase1
    · push Not at hcase1
      exact lollipop_case2_contradiction hG hopt (hdeg L.tip) hlt_2k hcase1

/-- **Dirac's long cycle theorem (`minDegree` threshold form).** In any finite `2`-vertex-connected
simple graph `G` with `k ≤ G.minDegree`, `G` contains a cycle of length at least
`min (Fintype.card V) (2 * k)`. -/
theorem IsVertexConnected.exists_isCycle_min_card_two_mul_le_length
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexConnected 2) {k : ℕ} (hk : k ≤ G.minDegree) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ min (Fintype.card V) (2 * k) ≤ C.length :=
  hG.exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard fun v ↦ by
    rw [G.ncard_neighborSet]
    exact hk.trans (G.minDegree_le_degree v)

/-- **Dirac's long cycle theorem (parameter-free `minDegree` form).** Every finite
`2`-vertex-connected simple graph `G` contains a cycle of length at least
`min (Fintype.card V) (2 * G.minDegree)`. -/
theorem IsVertexConnected.exists_isCycle_min_card_two_mul_minDegree_le_length
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexConnected 2) :
    ∃ (u : V) (C : G.Walk u u),
      C.IsCycle ∧ min (Fintype.card V) (2 * G.minDegree) ≤ C.length :=
  hG.exists_isCycle_min_card_two_mul_le_length le_rfl

/-- **Dirac's long cycle theorem (`Nat.card` form).** In any `2`-vertex-connected simple graph `G`
on a finite vertex type `V` in which every vertex has at least `k` neighbors, `G` contains a cycle
of length at least `min (Nat.card V) (2 * k)`. -/
theorem IsVertexConnected.exists_isCycle_min_natCard_two_mul_le_length
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {k : ℕ}
    (hdeg : ∀ v : V, k ≤ (G.neighborSet v).ncard) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ min (Nat.card V) (2 * k) ≤ C.length := by
  have := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using
    hG.exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard hdeg

end DiracLongCycle

end SimpleGraph
