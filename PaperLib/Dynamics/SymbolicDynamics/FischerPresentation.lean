/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.GraphComponents

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Synchronizing Words, Magic Words, and Fischer Covers

This module develops synchronizing words, focusing (magic) words, minimal right-resolving
presentations (Fischer covers) of irreducible two-sided sofic shifts, and doubly transitive
points under standard Lean axioms.

## Main definitions

All declarations below live in `SymbolicDynamics.FullShift` (with the companion lemma in
`PaperLib.SymbolicDynamics.FullShift`):

* `IsTwoSidedSynchronizingWord`: synchronizing words of a two-sided shift language.
* `LabeledGraph.IsMagicWord`: nonempty focusing (magic) words of a labeled directed multigraph.
* `IsMinimalRightResolvingPresentation`: minimal right-resolving (Fischer) presentation of a
  two-sided subshift.
* `TwoSidedFischerVertex`, `TwoSidedFischerEdge`, `twoSidedFischerGraph`: canonical Fischer
  graph on follower sets of nonempty synchronizing words.
* `Subshift.IsDoublyTransitivePoint`: points of a two-sided subshift whose strictly positive and
  strictly negative shift orbits are both dense.

## Main results

* `Subshift.IsSofic.exists_isTwoSidedSynchronizingWord_extension`: every word in a two-sided
  sofic shift extends on the right to a synchronizing word (Lind–Marcus, Proposition 3.3.16).
* `LabeledGraph.exists_focusing_word_followerSet`, `LabeledGraph.exists_isMagicWord`: existence
  of focusing words and magic words in finite strongly connected, right-resolving,
  follower-separated graphs (Lind–Marcus, Lemma 3.3.15).
* `IsMinimalRightResolvingPresentation.natCard_le`, `IsMinimalRightResolvingPresentation.equiv`,
  `PaperLib.SymbolicDynamics.FullShift.IsMinimalRightResolvingPresentation.vertexFollowerSet_equiv`,
  `LabeledGraphEquiv.eq_of_isRightResolving_of_isFollowerSeparated`,
  `IsMinimalRightResolvingPresentation.natCard_eq_iff_nonempty_equiv`,
  `twoSidedFischerGraph_isMinimalRightResolvingPresentation`,
  `isMinimalRightResolvingPresentation_iff_natCard_le`: existence, canonical uniqueness, and
  vertex-count minimality of the Fischer cover for irreducible sofic shifts (Fischer 1975;
  Lind–Marcus, Theorem 3.3.18 and Corollary 3.3.19).
* `Subshift.IsFactorMap.isDoublyTransitivePoint`,
  `Subshift.IsIrreducible.dense_setOf_isDoublyTransitivePoint`,
  `IsMinimalRightResolvingPresentation.preimage_labelMap_eq_singleton_of_isDoublyTransitive`,
  `IsMinimalRightResolvingPresentation.dense_unique_preimage_labelMap`: factor invariance, Baire
  density, and single-point Fischer cover fibers over doubly transitive points (Lind–Marcus,
  Lemma 9.1.13).
* `evenShiftGraph_isMinimalRightResolvingPresentation`, `evenShiftGraph_isMagicWord_false`,
  `not_isTwoSidedSynchronizingWord_evenShift_true`: concrete benchmark on Weiss's even shift.

## References

* R. Fischer, *Sofic systems and graphs*, Monatsh. Math. 80 (1975), no. 3, 179–186,
  doi:10.1007/BF01319913.
* W. Krieger, *On sofic systems I*, Israel J. Math. 48 (1984), no. 4, 305–330,
  doi:10.1007/BF02760631.
* M. Nasu, *Topological conjugacy for sofic systems*, Ergodic Theory Dynam. Systems 6 (1986),
  no. 2, 265–280, doi:10.1017/S0143385700003448.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, Cambridge, 1995, §§3.3 and 9.1 (Lemma 3.3.15, Proposition 3.3.16, Theorem 3.3.18,
  Corollary 3.3.19, Lemma 9.1.13), doi:10.1017/9781108899727.
* B. P. Kitchens, *Symbolic Dynamics: One-Sided, Two-Sided and Countable State Markov Shifts*,
  Springer, Berlin, 1998, doi:10.1007/978-3-642-58822-8.
* Klaus Thomsen, *On the future cover of a sofic shift*, arXiv:2512.01368 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Function Set
universe u v w u' v'

namespace SymbolicDynamics.FullShift

private theorem exists_min_nat_image {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℕ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  obtain ⟨x, hx, hfx⟩ :=
    (Set.mem_image _ _ _).mp (WellFounded.min_mem Nat.lt_wfRel.wf (f '' S) (hS.image f))
  exact ⟨x, hx, fun y hy ↦
    not_lt.mp fun hlt ↦ WellFounded.not_lt_min Nat.lt_wfRel.wf (f '' S) ⟨y, hy, rfl⟩ (hfx ▸ hlt)⟩

private theorem restrictShift_one_iterate {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ)
    (k : ℕ) (x : X) : (X.restrictShift 1)^[k] x = X.restrictShift (k : ℤ) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Subshift.restrictShift_add]
    exact congrArg (fun m : ℤ ↦ X.restrictShift m x) (by omega)

private theorem eq_getElem_of_ofFn_eq {α : Type*} {n : ℕ} {f : ℤ → α} {w : List α}
    (h : List.ofFn (fun i : Fin n ↦ f (i.val : ℤ)) = w) (k : ℕ) (hk : k < w.length) :
    f (k : ℤ) = w[k] := by
  have hkn : k < n := (by have := congrArg List.length h; simp at this; omega)
  simpa [hk, hkn] using congrArg (fun l : List α ↦ l[k]?) h

private theorem Walk.label_getElem_of_eq {V E A : Type*} {G : LabeledGraph V E A} {n : ℕ}
    {w : G.Walk n} {s : List A} (hw : w.label = s) (i : ℕ) (hi : i < s.length) :
    G.label (w.edges ⟨i, by rw [← w.length_label, hw]; exact hi⟩) = s[i] := by
  have hi' : i < w.label.length := hw ▸ hi
  rw [← LabeledGraph.Walk.getElem_label w i hi']; simp [hw]

private theorem biLanguage_prefix {A : Type*} {Y : Set (ℤ → A)} {u v : List A}
    (h : u ++ v ∈ biLanguage Y) : u ∈ biLanguage Y := by
  obtain ⟨y, hy, hyuv⟩ := mem_biLanguage_iff.mp h
  refine mem_biLanguage_iff.mpr ⟨y, hy, List.ext_getElem (by simp) fun i _ h₂ ↦ ?_⟩
  have hget := eq_getElem_of_ofFn_eq hyuv i (by simp; omega)
  rw [List.getElem_append_left h₂] at hget; simpa using hget

private theorem biLanguage_suffix_of_mapsTo {A : Type*} {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) {u v : List A} (h : u ++ v ∈ biLanguage Y) :
    v ∈ biLanguage Y := by
  obtain ⟨y, hy, hyuv⟩ := mem_biLanguage_iff.mp h
  refine mem_biLanguage_iff.mpr
    ⟨shift (u.length : ℤ) y, hinv _ hy, List.ext_getElem (by simp) fun i _ h₂ ↦ ?_⟩
  have hget := eq_getElem_of_ofFn_eq hyuv (u.length + i) (by simp; omega)
  rw [List.getElem_append_right (Nat.le_add_right _ i)] at hget
  simpa [List.getElem_ofFn, shift_apply, Nat.cast_add] using hget

private theorem ofFn_succ_eq_append_singleton {α : Type*} (z : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 1) ↦ z i.val) = (List.ofFn fun i : Fin k ↦ z i.val) ++ [z k] :=
  List.ext_getElem (by simp) fun i h₁ _ ↦ by
    simp only [List.getElem_ofFn]; by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik])]; simp
    · obtain rfl : i = k := by simp at h₁; omega
      rw [List.getElem_append_right (by simp)]; simp

private theorem mem_biLanguage_append_ofFn_of_mem_twoSidedWordFollowerSet {A : Type*}
    {Y : Set (ℤ → A)} {s : List A} {z : ℕ → A} (hz : z ∈ twoSidedWordFollowerSet Y s) (k : ℕ) :
    s ++ List.ofFn (fun i : Fin k ↦ z i.val) ∈ biLanguage Y := by
  obtain ⟨y, hy, hys, hyz⟩ := mem_twoSidedWordFollowerSet_iff.mp hz
  refine mem_biLanguage_iff.mpr ⟨y, hy, List.ext_getElem (by simp) fun i _ _ ↦ ?_⟩
  simp only [List.getElem_ofFn]; by_cases his : i < s.length
  · rw [List.getElem_append_left his]; exact hys ⟨i, his⟩
  · rw [List.getElem_append_right (not_lt.mp his)]
    simpa [show (s.length : ℤ) + ((i - s.length : ℕ) : ℤ) = (i : ℤ) by omega] using
      hyz (i - s.length)

private def walkCast {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : G.Walk m :=
  ⟨fun i ↦ w.edges ⟨i.val, h ▸ i.isLt⟩, fun i hi ↦ w.adj i (h ▸ hi)⟩

private theorem walkCast_label {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : (walkCast h w).label = w.label := by
  subst h; ext; simp [walkCast, LabeledGraph.Walk.label_def]

private def anchoredWalkCast {V E A : Type*} {G : LabeledGraph V E A}
    {u v : V} {n m : ℕ} (h : n = m) (w : G.AnchoredWalk u v n) : G.AnchoredWalk u v m where
  toWalk := walkCast h w.toWalk
  src_eq hm := by simpa [walkCast, LabeledGraph.Walk.src_apply] using w.src_eq (h ▸ hm)
  tgt_eq hm := by
    have hn : 0 < n := h ▸ hm; have ht := w.tgt_eq hn; rw [LabeledGraph.Walk.tgt_apply] at ht
    simpa [walkCast, LabeledGraph.Walk.tgt_apply,
      (Fin.ext (by dsimp; omega) : (⟨m - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩)] using ht
  eq_of_zero hm := w.eq_of_zero (h ▸ hm)

private theorem anchoredWalkCast_label {V E A : Type*} {G : LabeledGraph V E A} {u v : V}
    {n m : ℕ} (h : n = m) (w : G.AnchoredWalk u v n) :
    (anchoredWalkCast h w).toWalk.label = w.toWalk.label := walkCast_label h w.toWalk

private def walkToAnchored {V E A : Type*} {G : LabeledGraph V E A} {n : ℕ} (w : G.Walk n)
    (hn : 0 < n) : G.AnchoredWalk (w.src hn) (w.tgt hn) n :=
  ⟨w, fun _ ↦ rfl, fun _ ↦ rfl, fun h0 ↦ absurd h0 (Nat.ne_of_gt hn)⟩

private def anchoredWalkTakePos {V E A : Type*} {G : LabeledGraph V E A} {u v : V} {n : ℕ}
    (p : G.AnchoredWalk u v n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    G.AnchoredWalk u (G.src (p.toWalk.edges ⟨k, hkn⟩)) k where
  toWalk := p.toWalk.take k (Nat.le_of_lt hkn)
  src_eq _ := by
    simpa [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.take_def] using
      p.src_eq (Nat.lt_trans hk0 hkn)
  tgt_eq _ := by
    simp only [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.take_def]
    simpa [show k - 1 + 1 = k by omega] using p.toWalk.adj (k - 1) (by omega)
  eq_of_zero h0 := absurd h0 (Nat.ne_of_gt hk0)

private def anchoredWalkDropPos {V E A : Type*} {G : LabeledGraph V E A} {u v : V} {n : ℕ}
    (p : G.AnchoredWalk u v n) {k : ℕ} (hkn : k < n) :
    G.AnchoredWalk (G.src (p.toWalk.edges ⟨k, hkn⟩)) v (n - k) where
  toWalk := p.toWalk.drop k (Nat.le_of_lt hkn)
  src_eq _ := by simp [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.drop_def]
  tgt_eq _ := by
    have ht := p.tgt_eq (Nat.lt_of_le_of_lt (Nat.zero_le k) hkn)
    rw [LabeledGraph.Walk.tgt_apply] at ht
    simpa [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.drop_def,
      show k + (n - k - 1) = n - 1 by omega] using ht
  eq_of_zero _ := by omega

private def glueWalkAndRay {V E A : Type*} {G : LabeledGraph V E A} {k : ℕ} (W : G.Walk k)
    (γ : ℕ → E) : ℕ → E :=
  fun n ↦ if hn : n < k then W.edges ⟨n, hn⟩ else γ (n - k)

private theorem glueWalkAndRay_mem_oneSidedShift {V E A : Type*} [TopologicalSpace E]
    [DiscreteTopology E] {G : LabeledGraph V E A} {k : ℕ} (hk : 0 < k) (W : G.Walk k)
    {γ : ℕ → E} (hγ : γ ∈ G.oneSidedShift) (h0 : G.src (γ 0) = W.tgt hk) :
    glueWalkAndRay W γ ∈ G.oneSidedShift :=
  LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
    dsimp only [glueWalkAndRay]; by_cases hn1 : n + 1 < k
    · simp only [show n < k by omega, hn1, ↓reduceDIte]; exact W.adj n hn1
    · by_cases hn0 : n < k
      · simp only [hn0, hn1, ↓reduceDIte, show n + 1 - k = 0 by omega]
        rw [← (Fin.ext (by dsimp; omega) :
            (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = ⟨n, hn0⟩),
          ← LabeledGraph.Walk.tgt_apply]; exact h0.symm
      · simp only [hn0, hn1, ↓reduceDIte, show n + 1 - k = n - k + 1 by omega]
        exact LabeledGraph.mem_oneSidedShift_iff.mp hγ (n - k)

private theorem glueWalkAndRay_src_zero {V E A : Type*} {G : LabeledGraph V E A} {k : ℕ}
    (hk : 0 < k) (W : G.Walk k) (γ : ℕ → E) : G.src (glueWalkAndRay W γ 0) = W.src hk := by
  dsimp only [glueWalkAndRay]; simp only [hk, ↓reduceDIte, LabeledGraph.Walk.src_apply]

private theorem exists_atTop_eq_of_clusterPt_comp {β α : Type*} [TopologicalSpace β]
    [TopologicalSpace α] [DiscreteTopology α] {seq : ℕ → β} {γ : β}
    (hcl : ClusterPt γ (Filter.map seq Filter.atTop)) {g : β → α} (hg : Continuous g) (N : ℕ) :
    ∃ k ≥ N, g (seq k) = g γ := by
  have hfreq : ∃ᶠ k in Filter.atTop, seq k ∈ g ⁻¹' {g γ} := Filter.frequently_map.mp
    (clusterPt_iff_frequently.mp hcl _ (((isOpen_discrete _).preimage hg).mem_nhds rfl))
  obtain ⟨k, hkx, hkN⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop N)).exists
  exact ⟨k, hkN, hkx⟩

private theorem exists_atTop_eq_of_clusterPt_t2 {β α : Type*} [TopologicalSpace β]
    [TopologicalSpace α] [T2Space α] {seq : ℕ → β} {γ : β}
    (hcl : ClusterPt γ (Filter.map seq Filter.atTop)) {g : β → α} (hg : Continuous g) {v : α}
    {N₀ : ℕ} (hev : ∀ k ≥ N₀, g (seq k) = v) : g γ = v := by
  by_contra hne; obtain ⟨U, V, hUo, _, hγU, hvV, hdisj⟩ := t2_separation hne
  have hfreq : ∃ᶠ k in Filter.atTop, seq k ∈ g ⁻¹' U := Filter.frequently_map.mp
    (clusterPt_iff_frequently.mp hcl _ ((hUo.preimage hg).mem_nhds hγU))
  obtain ⟨k, hkU, hkN⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop N₀)).exists
  exact Set.disjoint_left.mp hdisj hkU (hev k hkN ▸ hvV)

private theorem mem_twoSidedWordFollowerSet_of_forall_prefix {A : Type*} [TopologicalSpace A]
    [T2Space A] (Y : Subshift A ℤ) [CompactSpace Y] {s : List A} {z : ℕ → A}
    (h : ∀ k : ℕ, s ++ List.ofFn (fun i : Fin k ↦ z i.val) ∈ biLanguage (Y : Set (ℤ → A))) :
    z ∈ twoSidedWordFollowerSet (Y : Set (ℤ → A)) s := by
  have hpref : ∀ k : ℕ, ∃ y : Y, (∀ i : Fin s.length, y.val (i.val : ℤ) = s[i.val]) ∧
      ∀ n < k, y.val ((s.length : ℤ) + (n : ℤ)) = z n := fun k ↦ by
    obtain ⟨y, hy, hyk⟩ := mem_biLanguage_iff.mp (h k)
    refine ⟨⟨y, hy⟩, fun i ↦ by
        have hg := eq_getElem_of_ofFn_eq hyk i.val (by simp; omega)
        rwa [List.getElem_append_left i.isLt] at hg, fun n hn ↦ by
        have hg := eq_getElem_of_ofFn_eq hyk (s.length + n) (by simp; omega)
        rw [List.getElem_append_right (Nat.le_add_right _ n)] at hg
        simpa [Nat.cast_add] using hg⟩
  choose seq hseq_s hseq_z using hpref
  obtain ⟨y_lim, hcl⟩ := exists_clusterPt_of_compactSpace (Filter.map seq Filter.atTop)
  exact mem_twoSidedWordFollowerSet_iff.mpr ⟨y_lim.val, y_lim.property,
    fun i ↦ exists_atTop_eq_of_clusterPt_t2 hcl ((continuous_apply (i.val : ℤ)).comp
      continuous_subtypeVal) (N₀ := 0) fun k _ ↦ hseq_s k i, fun n ↦
    exists_atTop_eq_of_clusterPt_t2 hcl ((continuous_apply ((s.length : ℤ) + (n : ℤ))).comp
      continuous_subtypeVal) (N₀ := n + 1) fun k hk ↦ hseq_z k n (by omega)⟩

/-! ### 1. Synchronizing words and focusing (magic) words -/

section SynchronizingWords
variable {A : Type w}

/-- Word `w` is **synchronizing** for `Y` if `u ++ w, w ++ v ∈ biLanguage Y` glue in `Y`. -/
@[expose] def IsTwoSidedSynchronizingWord (Y : Set (ℤ → A)) (w : List A) : Prop :=
  w ∈ biLanguage Y ∧ ∀ u v : List A,
    u ++ w ∈ biLanguage Y → w ++ v ∈ biLanguage Y → u ++ w ++ v ∈ biLanguage Y

/-- Definitional unfolding of `IsTwoSidedSynchronizingWord`. -/
theorem isTwoSidedSynchronizingWord_def (Y : Set (ℤ → A)) (w : List A) :
    IsTwoSidedSynchronizingWord Y w = (w ∈ biLanguage Y ∧ ∀ u v : List A,
      u ++ w ∈ biLanguage Y → w ++ v ∈ biLanguage Y → u ++ w ++ v ∈ biLanguage Y) := rfl

/-- Characterization of synchronizing words via admissible left and right gluing. -/
theorem isTwoSidedSynchronizingWord_iff {Y : Set (ℤ → A)} {w : List A} :
    IsTwoSidedSynchronizingWord Y w ↔ w ∈ biLanguage Y ∧ ∀ u v : List A,
      u ++ w ∈ biLanguage Y → w ++ v ∈ biLanguage Y → u ++ w ++ v ∈ biLanguage Y := Iff.rfl

/-- Right extensions of a synchronizing word in `biLanguage Y` remain synchronizing. -/
theorem IsTwoSidedSynchronizingWord.append_right {Y : Set (ℤ → A)} {w u : List A}
    (hw : IsTwoSidedSynchronizingWord Y w) (hwu : w ++ u ∈ biLanguage Y) :
    IsTwoSidedSynchronizingWord Y (w ++ u) :=
  ⟨hwu, fun x v hxw hwv ↦ by
    simpa [List.append_assoc] using hw.2 x (u ++ v)
      (biLanguage_prefix (by simpa [List.append_assoc] using hxw))
      (by simpa [List.append_assoc] using hwv)⟩

/-- Under shift invariance, admissible left extensions of sync words stay synchronizing. -/
theorem IsTwoSidedSynchronizingWord.append_left {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) {w u : List A} (hw : IsTwoSidedSynchronizingWord Y w)
    (huw : u ++ w ∈ biLanguage Y) :
    IsTwoSidedSynchronizingWord Y (u ++ w) :=
  ⟨huw, fun x v hxu hwv ↦ by
    simpa [List.append_assoc] using hw.2 (x ++ u) v (by simpa [List.append_assoc] using hxu)
      (biLanguage_suffix_of_mapsTo hinv (by simpa [List.append_assoc] using hwv))⟩

private theorem twoSidedWordFollowerSet_append_left_of_compactSpace [TopologicalSpace A]
    [T2Space A] (Y : Subshift A ℤ) [CompactSpace Y] {s u : List A}
    (hs : IsTwoSidedSynchronizingWord (Y : Set (ℤ → A)) s)
    (hus : u ++ s ∈ biLanguage (Y : Set (ℤ → A))) :
    twoSidedWordFollowerSet (Y : Set (ℤ → A)) (u ++ s) =
      twoSidedWordFollowerSet (Y : Set (ℤ → A)) s := by
  ext z
  refine ⟨fun hz_in ↦ ?_, fun hz_in ↦ mem_twoSidedWordFollowerSet_of_forall_prefix Y fun k ↦
    hs.2 u _ hus (mem_biLanguage_append_ofFn_of_mem_twoSidedWordFollowerSet hz_in k)⟩
  obtain ⟨y, hy, hw, hz⟩ := mem_twoSidedWordFollowerSet_iff.mp hz_in
  exact mem_twoSidedWordFollowerSet_iff.mpr
    ⟨shift (u.length : ℤ) y, Y.mapsTo _ hy, fun i ↦ by
      have h := hw ⟨u.length + i.val, by simp⟩
      rw [List.getElem_append_right (Nat.le_add_right u.length i.val)] at h
      simpa [shift_apply, Nat.cast_add] using h,
    fun n ↦ by simpa [shift_apply, List.length_append, Nat.cast_add, add_assoc] using hz n⟩

/-- Prepending `u` to a synchronizing word `s` with `u ++ s ∈ biLanguage Y` preserves follower
sets. -/
theorem IsTwoSidedSynchronizingWord.twoSidedWordFollowerSet_append_left [TopologicalSpace A]
    [T2Space A] (Y : Subshift A ℤ) [CompactSpace Y] {s u : List A}
    (hs : IsTwoSidedSynchronizingWord (Y : Set (ℤ → A)) s)
    (hus : u ++ s ∈ biLanguage (Y : Set (ℤ → A))) :
    twoSidedWordFollowerSet (Y : Set (ℤ → A)) (u ++ s) =
      twoSidedWordFollowerSet (Y : Set (ℤ → A)) s :=
  twoSidedWordFollowerSet_append_left_of_compactSpace Y hs hus

/-- **Lind–Marcus Prop. 3.3.16**: every word in a sofic shift extends to a synchronizing word. -/
theorem Subshift.IsSofic.exists_isTwoSidedSynchronizingWord_extension [TopologicalSpace A]
    [DiscreteTopology A] {Y : Subshift A ℤ} (hY : Y.IsSofic) {w₀ : List A}
    (hw₀ : w₀ ∈ biLanguage (Y : Set (ℤ → A))) :
    ∃ u : List A, IsTwoSidedSynchronizingWord (Y : Set (ℤ → A)) (w₀ ++ u) := by
  classical
  -- Step 1: Choose a finite essential presentation `H` of `Y` and extend `w₀` to a nonempty word.
  obtain ⟨V, E, fV, fE, tE, dE, H, hHess, rfl⟩ :=
    Subshift.isSofic_iff_exists_essential_labeledGraph.mp hY
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨y₀, hy₀, _⟩ := mem_biLanguage_iff.mp hw₀
  let u₀ : List A := if w₀ = [] then [y₀ 0] else []
  have hw₁_pos : 0 < (w₀ ++ u₀).length := by
    by_cases h : w₀ = [] <;> simp [u₀, h, List.length_pos_iff]
  have hw₁_mem : w₀ ++ u₀ ∈ biLanguage (H.presentedShift : Set (ℤ → A)) := by
    by_cases h : w₀ = []
    · subst h
      simp only [u₀, ↓reduceIte, List.nil_append]
      exact mem_biLanguage_iff.mpr ⟨y₀, hy₀, by simp⟩
    · simpa [u₀, h] using hw₀
  -- Step 2: Define initial-vertex sets `initSet w` and prove gluing and antitonicity.
  let initSet : List A → Finset V := fun w ↦ Finset.univ.filter fun v ↦
    ∃ (p : H.Walk w.length) (hp : 0 < w.length), p.src hp = v ∧ p.label = w
  have hmem_iff_init : ∀ {x w : List A}, w ≠ [] →
      (x ++ w ∈ biLanguage (H.presentedShift : Set (ℤ → A)) ↔
        ∃ (q : H.Walk x.length) (v : V), v ∈ initSet w ∧
          ∀ hx : 0 < x.length, q.tgt hx = v ∧ q.label = x) := by
    intro x w hw_ne
    have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw_ne
    rw [hHess.mem_biLanguage_presentedShift_iff_of_ne_nil (by simp [hw_ne])]
    refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun ⟨q, v, hv, hq⟩ ↦ ?_⟩
    · let p : H.Walk w.length := walkCast (by simp) (W.drop x.length (by simp))
      have hp_lbl : p.label = w := (walkCast_label _ _).trans <| by
        rw [LabeledGraph.Walk.label_drop, hW, List.drop_left]
      exact ⟨W.take x.length (by simp), p.src hw_pos,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hw_pos, rfl, hp_lbl⟩, fun hx ↦
          ⟨by simp only [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.take_def,
                LabeledGraph.Walk.src_apply, p, walkCast, LabeledGraph.Walk.drop_def]
              simpa [show x.length - 1 + 1 = x.length by omega] using W.adj (x.length - 1)
                (by rw [List.length_append]; omega),
            by rw [LabeledGraph.Walk.label_take, hW, List.take_left]⟩⟩
    · obtain ⟨_, p, _, hpsrc, hplbl⟩ := Finset.mem_filter.mp hv
      let W' : H.Walk (x.length + w.length) := q.append p fun hx _ ↦ (hq hx).1.trans hpsrc.symm
      have hW'_lbl : W'.label = x ++ w := by
        rw [LabeledGraph.Walk.label_append, hplbl]
        rcases Nat.eq_zero_or_pos x.length with hx0 | hxpos
        · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx0
          have hq_nil : q.label = [] := List.ext_getElem (by simp) fun i hi _ ↦ by simp at hi
          rw [hq_nil, List.nil_append]
        · rw [(hq hxpos).2]
      exact ⟨walkCast List.length_append.symm W', (walkCast_label _ W').trans hW'_lbl⟩
  have hinit_mono : ∀ {w z : List A}, w ≠ [] → initSet (w ++ z) ⊆ initSet w :=
    fun {w z} hw_ne v hv ↦ by
      obtain ⟨_, p, _, hpsrc, hplbl⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.take w.length (by simp),
        List.length_pos_iff.mpr hw_ne,
        by simpa [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.take_def] using hpsrc,
        by rw [LabeledGraph.Walk.label_take, hplbl, List.take_left]⟩
  -- Step 3: Minimize `|initSet ((w₀ ++ u₀) ++ u)|` over admissible right extensions `u`.
  let S : Set (Finset V) := {F : Finset V | ∃ u : List A,
    (w₀ ++ u₀) ++ u ∈ biLanguage (H.presentedShift : Set (ℤ → A)) ∧ initSet ((w₀ ++ u₀) ++ u) = F}
  have hS_ne : S.Nonempty := ⟨initSet (w₀ ++ u₀), [], by simpa using hw₁_mem, by simp⟩
  obtain ⟨_, ⟨u₁, hu₁_mem, rfl⟩, hmin⟩ := exists_min_nat_image hS_ne Finset.card
  refine ⟨u₀ ++ u₁, ?_⟩
  rw [← List.append_assoc]
  set s := (w₀ ++ u₀) ++ u₁
  have hs_ne : s ≠ [] := List.length_pos_iff.mp (by dsimp [s]; rw [List.length_append]; omega)
  refine ⟨hu₁_mem, fun x z hxs hsz ↦ ?_⟩
  have heq_init : initSet (s ++ z) = initSet s := Finset.eq_of_subset_of_card_le (hinit_mono hs_ne)
    (hmin _ ⟨u₁ ++ z, by simpa [s, List.append_assoc] using hsz, by simp [s, List.append_assoc]⟩)
  obtain ⟨q, v, hv, hq⟩ := (hmem_iff_init hs_ne).mp hxs
  rw [List.append_assoc]
  exact (hmem_iff_init (by simp [hs_ne])).mpr ⟨q, v, heq_init.symm ▸ hv, hq⟩
end SynchronizingWords

namespace LabeledGraph
section MagicWords
variable {V : Type u} {E : Type v} {A : Type w}

/-- Nonempty `m` is a **magic word** to `v₀` if realized at `v₀` and all `m`-walks end at `v₀`. -/
@[expose] def IsMagicWord (G : LabeledGraph V E A) (m : List A) (v₀ : V) : Prop :=
  0 < m.length ∧ (∃ (u : V) (w : G.AnchoredWalk u v₀ m.length), w.toWalk.label = m) ∧
    ∀ (u v : V) (w : G.AnchoredWalk u v m.length), w.toWalk.label = m → v = v₀

/-- Definitional unfolding of `LabeledGraph.IsMagicWord`. -/
theorem isMagicWord_def (G : LabeledGraph V E A) (m : List A) (v₀ : V) :
    G.IsMagicWord m v₀ = (0 < m.length ∧
      (∃ (u : V) (w : G.AnchoredWalk u v₀ m.length), w.toWalk.label = m) ∧
      ∀ (u v : V) (w : G.AnchoredWalk u v m.length), w.toWalk.label = m → v = v₀) := rfl

/-- Characterization of magic (focusing) words in terms of anchored walks. -/
theorem isMagicWord_iff {G : LabeledGraph V E A} {m : List A} {v₀ : V} :
    G.IsMagicWord m v₀ ↔ 0 < m.length ∧
      (∃ (u : V) (w : G.AnchoredWalk u v₀ m.length), w.toWalk.label = m) ∧
      ∀ (u v : V) (w : G.AnchoredWalk u v m.length), w.toWalk.label = m → v = v₀ := Iff.rfl

section FiniteMagic
variable [TopologicalSpace E] [DiscreteTopology E]

private theorem mem_vertexFollowerSet_iff_forall_prefix [Finite E] {G : LabeledGraph V E A}
    {v : V} {z : ℕ → A} : z ∈ G.vertexFollowerSet v ↔
      ∀ k : ℕ, ∃ (v' : V) (p : G.AnchoredWalk v v' (k + 1)),
        p.toWalk.label = List.ofFn fun i : Fin (k + 1) ↦ z i.val := by
  refine ⟨fun h k ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨γ, hγ, hsrc, hlbl⟩ := mem_vertexFollowerSet_iff.mp h
    let w := Walk.ofOneSidedShift hγ (k + 1)
    refine ⟨w.tgt (Nat.succ_pos k), ⟨w, fun _ ↦ by simpa [w] using hsrc, fun _ ↦ rfl, fun h0 ↦
      absurd h0 (Nat.succ_ne_zero k)⟩, List.ext_getElem (by simp) fun i _ _ ↦ ?_⟩
    rw [Walk.getElem_label]
    simp only [w, Walk.edges_ofOneSidedShift, List.getElem_ofFn]
    simpa [oneBlockCode_apply] using congrFun hlbl i
  · choose v' p hp using hall
    let seq : ℕ → (ℕ → E) := fun k i ↦
      if hi : i ≤ k then (p k).toWalk.edges ⟨i, by omega⟩ else (p 0).toWalk.edges 0
    obtain ⟨γ, hcl⟩ := exists_clusterPt_of_compactSpace (Filter.map seq Filter.atTop)
    exact mem_vertexFollowerSet_iff.mpr ⟨γ, mem_oneSidedShift_iff.mpr fun n ↦ by
        obtain ⟨k, _, heq⟩ := exists_atTop_eq_of_clusterPt_comp hcl
          ((continuous_apply n).prodMk (continuous_apply (n + 1))) (n + 1)
        have he1 : seq k n = γ n := congrArg Prod.fst heq
        have he2 : seq k (n + 1) = γ (n + 1) := congrArg Prod.snd heq
        dsimp only [seq] at he1 he2
        simp only [show n ≤ k by omega, show n + 1 ≤ k by omega, ↓reduceDIte] at he1 he2
        rw [← he1, ← he2]
        exact (p k).toWalk.adj n (by omega), by
        obtain ⟨k, _, heq⟩ := exists_atTop_eq_of_clusterPt_comp hcl (continuous_apply 0) 0
        dsimp only [seq] at heq
        simp only [zero_le, ↓reduceDIte] at heq
        rw [← heq, ← Walk.src_apply _ (Nat.succ_pos k)]
        exact (p k).src_eq (Nat.succ_pos k),
      funext fun n ↦ by
        obtain ⟨k, hk, heq⟩ := exists_atTop_eq_of_clusterPt_comp hcl (continuous_apply n) n
        dsimp only [seq] at heq
        simp only [hk, ↓reduceDIte] at heq
        have h1 := Walk.label_getElem_of_eq (hp k) n (by rw [List.length_ofFn]; omega)
        simp only [List.getElem_ofFn] at h1
        simpa [← heq] using h1⟩

/-- **Lind–Marcus Lem. 3.3.15**: finite nonempty sink-free resolving graphs focus followers. -/
theorem exists_focusing_word_followerSet [Finite V] [Finite E] [Nonempty V]
    {G : LabeledGraph V E A} (hns : G.HasNoSinks) (hrr : G.IsRightResolving) :
    ∃ (m : List A) (v₀ : V), 0 < m.length ∧
      (∃ (u : V) (w : G.AnchoredWalk u v₀ m.length), w.toWalk.label = m) ∧
      ∀ (u v : V) (w : G.AnchoredWalk u v m.length), w.toWalk.label = m →
        G.vertexFollowerSet v = G.vertexFollowerSet v₀ := by
  classical
  -- Step 1: Choose a nonempty realizable word `m` minimizing the number of terminal follower sets.
  let _ : Fintype V := Fintype.ofFinite V
  let termSet : List A → Finset V := fun m ↦ Finset.univ.filter fun v ↦
    ∃ (u : V) (w : G.AnchoredWalk u v m.length), w.toWalk.label = m
  let follImg : List A → Finset (Set (ℕ → A)) := fun m ↦ (termSet m).image G.vertexFollowerSet
  let S : Set (List A) := {m : List A | 0 < m.length ∧ (termSet m).Nonempty}
  obtain ⟨v_init⟩ := ‹Nonempty V›
  obtain ⟨e₀, _⟩ := hasNoSinks_iff.mp hns v_init
  have hS_ne : S.Nonempty := ⟨[G.label e₀], by simp, G.tgt e₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, G.src e₀, AnchoredWalk.single G e₀, by simp [AnchoredWalk.single_def]⟩⟩
  obtain ⟨m, ⟨hm_pos, v₀, hv₀_mem⟩, hmin⟩ := exists_min_nat_image hS_ne fun w ↦ (follImg w).card
  obtain ⟨_, u₀, w₀, hw₀⟩ := Finset.mem_filter.mp hv₀_mem
  refine ⟨m, v₀, hm_pos, ⟨u₀, w₀, hw₀⟩, fun u₁ v₁ w₁ hw₁ ↦ ?_⟩
  by_contra hne
  -- Step 2: Separate two distinct terminal follower sets by a finite prefix `u_ext`.
  have hv₁_mem : v₁ ∈ termSet m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, w₁, hw₁⟩
  obtain ⟨va, hva_mem, vb, hvb_mem, z, hza, hzb⟩ : ∃ va ∈ termSet m, ∃ vb ∈ termSet m,
      ∃ z ∈ G.vertexFollowerSet va, z ∉ G.vertexFollowerSet vb := by
    by_cases hsub : G.vertexFollowerSet v₁ ⊆ G.vertexFollowerSet v₀
    · obtain ⟨z, hz₀, hz₁⟩ := Set.not_subset.mp fun h0 ↦ hne (Set.Subset.antisymm hsub h0)
      exact ⟨v₀, hv₀_mem, v₁, hv₁_mem, z, hz₀, hz₁⟩
    · obtain ⟨z, hz₁, hz₀⟩ := Set.not_subset.mp hsub
      exact ⟨v₁, hv₁_mem, v₀, hv₀_mem, z, hz₁, hz₀⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ¬ ∃ (v' : V) (p : G.AnchoredWalk vb v' (r + 1)),
      p.toWalk.label = List.ofFn fun i : Fin (r + 1) ↦ z i.val := by
    by_contra hall
    push Not at hall
    exact hzb (mem_vertexFollowerSet_iff_forall_prefix.mpr hall)
  let u_ext : List A := List.ofFn fun i : Fin (r + 1) ↦ z i.val
  have hu_len : u_ext.length = r + 1 := List.length_ofFn
  obtain ⟨va', pa, hpa⟩ := mem_vertexFollowerSet_iff_forall_prefix.mp hza r
  obtain ⟨_, ua, wa, hwa⟩ := Finset.mem_filter.mp hva_mem
  let m' : List A := m ++ u_ext
  have hm'_pos : 0 < m'.length := by simp [m']; omega
  have hlen_m' : m.length + (r + 1) = m'.length := by simp [m', hu_len]
  have hva'_mem : va' ∈ termSet m' := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ua, anchoredWalkCast hlen_m' (wa.append pa),
      (anchoredWalkCast_label hlen_m' _).trans (by simp [m', u_ext, hwa, hpa])⟩
  -- Step 3: Show `follImg (m ++ u_ext)` has strictly smaller cardinality than `follImg m`.
  have hsub_img : follImg m' ⊆ ((follImg m).erase (G.vertexFollowerSet vb)).image
      (wordSeqLeftQuotient u_ext) := fun F hF ↦ by
    obtain ⟨v', hv'_mem, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨_, u, W, hW_lbl⟩ := Finset.mem_filter.mp hv'_mem
    let W' : G.AnchoredWalk u v' (m.length + u_ext.length) :=
      anchoredWalkCast List.length_append W
    have hW'_lbl : W'.toWalk.label = m ++ u_ext := (anchoredWalkCast_label _ W).trans hW_lbl
    have hlen_pos : m.length < m.length + u_ext.length := by omega
    let v_mid : V := G.src (W'.toWalk.edges ⟨m.length, hlen_pos⟩)
    let W₁ : G.AnchoredWalk u v_mid m.length := anchoredWalkTakePos W' hm_pos hlen_pos
    let W₂ : G.AnchoredWalk v_mid v' u_ext.length :=
      anchoredWalkCast (Nat.add_sub_cancel_left _ _) (anchoredWalkDropPos W' hlen_pos)
    have hW₁_lbl : W₁.toWalk.label = m := by
      simpa [W₁, anchoredWalkTakePos] using congrArg (List.take m.length) hW'_lbl
    have hW₂_lbl : W₂.toWalk.label = u_ext := (anchoredWalkCast_label _ _).trans <| by
      simpa [anchoredWalkDropPos] using congrArg (List.drop m.length) hW'_lbl
    have hvmid_ne : G.vertexFollowerSet v_mid ≠ G.vertexFollowerSet vb := fun heq ↦ by
      obtain ⟨γ, hγ, hγ0⟩ := hns.exists_mem_oneSidedShift_src_eq v'
      let γ' : ℕ → E := glueWalkAndRay W₂.toWalk γ
      have hy_in : oneBlockCode G.label γ' ∈ G.vertexFollowerSet vb :=
        heq ▸ mem_vertexFollowerSet_iff.mpr ⟨γ', glueWalkAndRay_mem_oneSidedShift (by omega)
          W₂.toWalk hγ (hγ0.trans (W₂.tgt_eq (by omega)).symm),
          (glueWalkAndRay_src_zero (by omega) W₂.toWalk γ).trans (W₂.src_eq (by omega)), rfl⟩
      obtain ⟨v_b', pb, hpb⟩ := mem_vertexFollowerSet_iff_forall_prefix.mp hy_in r
      refine hr ⟨v_b', pb, hpb.trans (List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_)⟩
      have hidx_w : idx < u_ext.length := by
        rw [hu_len]
        rw [List.length_ofFn] at h₁
        exact h₁
      simp only [List.getElem_ofFn, oneBlockCode_apply, γ', glueWalkAndRay, hidx_w, ↓reduceDIte]
      have h3 := Walk.label_getElem_of_eq hW₂_lbl idx hidx_w
      simp only [u_ext, List.getElem_ofFn] at h3
      exact h3
    refine Finset.mem_image.mpr ⟨G.vertexFollowerSet v_mid, Finset.mem_erase.mpr ⟨hvmid_ne,
      Finset.mem_image.mpr ⟨v_mid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, W₁, hW₁_lbl⟩,
      rfl⟩⟩, hW₂_lbl ▸ hrr.wordSeqLeftQuotient_vertexFollowerSet W₂⟩
  have hle1 := Finset.card_le_card hsub_img
  have hle2 := Finset.card_image_le (s := (follImg m).erase (G.vertexFollowerSet vb))
    (f := wordSeqLeftQuotient u_ext)
  have hlt3 :=
    Finset.card_erase_lt_of_mem (s := follImg m) (Finset.mem_image.mpr ⟨vb, hvb_mem, rfl⟩)
  have hge := hmin m' ⟨hm'_pos, va', hva'_mem⟩
  omega

/-- **Lind–Marcus Lem. 3.3.15**: finite strongly connected separated graphs have magic words. -/
theorem exists_isMagicWord [Finite V] [Finite E] {G : LabeledGraph V E A}
    (hsc : G.IsStronglyConnected) (hrr : G.IsRightResolving) (hsep : G.IsFollowerSeparated) :
    ∃ (m : List A) (v₀ : V), G.IsMagicWord m v₀ := by
  have : Nonempty V := (isStronglyConnected_iff.mp hsc).1
  obtain ⟨m, v₀, hm_pos, hw₀, hfocus⟩ :=
    G.exists_focusing_word_followerSet hsc.isEssential.hasNoSinks hrr
  exact ⟨m, v₀, hm_pos, hw₀, fun u v w hw ↦ isFollowerSeparated_iff.mp hsep (hfocus u v w hw)⟩

private theorem walk_tgt_eq_of_isMagicWord {G : LabeledGraph V E A} {m : List A} {v₀ : V}
    (hm : G.IsMagicWord m v₀) {x : ℤ → E} (hx : x ∈ G.edgeShift) {k : ℤ}
    (hlbl : ∀ i : Fin m.length, G.label (x (k + (i.val : ℤ))) = m[i.val]) :
    G.tgt (x (k + ((m.length - 1 : ℕ) : ℤ))) = v₀ ∧ G.src (x (k + (m.length : ℤ))) = v₀ := by
  let w := Walk.ofEdgeShift hx k m.length
  have hw_lbl : w.label = m := List.ext_getElem (by simp) fun i _ h₂ ↦ by
    rw [Walk.getElem_label]
    simpa [w] using hlbl ⟨i, h₂⟩
  have htgt : G.tgt (x (k + ((m.length - 1 : ℕ) : ℤ))) = v₀ := by
    simpa [w, Walk.tgt_apply] using hm.2.2 _ _ (walkToAnchored w hm.1) hw_lbl
  have hstep := mem_edgeShift_iff.mp hx (k + ((m.length - 1 : ℕ) : ℤ))
  have := hm.1
  rw [show k + ((m.length - 1 : ℕ) : ℤ) + 1 = k + (m.length : ℤ) by omega] at hstep
  exact ⟨htgt, hstep.symm.trans htgt⟩

section MagicConsequences
variable [Finite E] [TopologicalSpace A] [T2Space A]

private theorem twoSidedWordFollowerSet_eq_iUnion_endVertices {G : LabeledGraph V E A}
    (hG : G.IsEssential) {s : List A} (hs_pos : 0 < s.length) :
    twoSidedWordFollowerSet (G.presentedShift : Set (ℤ → A)) s =
      ⋃ v ∈ {v : V | ∃ (u : V) (w : G.AnchoredWalk u v s.length), w.toWalk.label = s},
        G.vertexFollowerSet v := by
  ext z
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, fun ⟨v, ⟨u, w, hw⟩, hz⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hys, hyz⟩ := mem_twoSidedWordFollowerSet_iff.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_presentedShift_iff.mp hy
    let w := Walk.ofEdgeShift hx 0 s.length
    have hw_lbl : w.label = s := List.ext_getElem (by simp) fun i _ h₂ ↦ by
      rw [Walk.getElem_label]
      simpa [w, oneBlockCode_apply] using hys ⟨i, h₂⟩
    refine ⟨w.tgt hs_pos, ⟨w.src hs_pos, walkToAnchored w hs_pos, hw_lbl⟩,
      mem_vertexFollowerSet_iff.mpr ⟨fun n ↦ x ((s.length : ℤ) + (n : ℤ)),
        mem_oneSidedShift_iff.mpr fun n ↦ by
          simpa [add_assoc] using mem_edgeShift_iff.mp hx ((s.length : ℤ) + (n : ℤ)), ?_,
        funext fun n ↦ by simpa [oneBlockCode_apply] using hyz n⟩⟩
    have hstep := mem_edgeShift_iff.mp hx ((s.length - 1 : ℕ) : ℤ)
    rw [show ((s.length - 1 : ℕ) : ℤ) + 1 = (s.length : ℤ) by omega] at hstep
    simpa [w, Walk.tgt_apply] using hstep.symm
  · obtain ⟨γ, hγ, hγ0, hγz⟩ := mem_vertexFollowerSet_iff.mp hz
    obtain ⟨x₀, hx₀, hx₀w⟩ := hG.exists_mem_edgeShift_extending_walk w.toWalk hs_pos
    have hcompat : G.tgt (x₀ ((s.length - 1 : ℕ) : ℤ)) = G.src (γ 0) := by
      rw [hx₀w ⟨s.length - 1, Nat.sub_lt hs_pos Nat.one_pos⟩,
        ← Walk.tgt_apply _ hs_pos, w.tgt_eq hs_pos, hγ0]
    let x := glueRightRay x₀ ((s.length - 1 : ℕ) : ℤ) γ
    exact mem_twoSidedWordFollowerSet_iff.mpr ⟨oneBlockCode G.label x,
      mem_presentedShift_iff.mpr ⟨x, glueRightRay_mem_edgeShift hx₀ hγ hcompat, rfl⟩,
      fun i ↦ by
        simp only [oneBlockCode_apply, x, glueRightRay_of_le _ _
          (by omega : (i.val : ℤ) ≤ (s.length - 1 : ℕ)), hx₀w i]
        exact Walk.label_getElem_of_eq hw i.val i.isLt,
      fun n ↦ by simpa [oneBlockCode_apply, x,
        show (s.length : ℤ) + (n : ℤ) = ((s.length - 1 : ℕ) : ℤ) + 1 + (n : ℤ) by omega,
        glueRightRay_add_one_add_nat] using congrFun hγz n⟩

/-- For a magic word `(m, v₀)` of essential `G`, `G.vertexFollowerSet v₀` equals `F_{X_G}(m)`. -/
theorem IsMagicWord.vertexFollowerSet_eq_twoSidedWordFollowerSet {G : LabeledGraph V E A}
    (hG : G.IsEssential) {m : List A} {v₀ : V} (hm : G.IsMagicWord m v₀) :
    G.vertexFollowerSet v₀ = twoSidedWordFollowerSet (G.presentedShift : Set (ℤ → A)) m := by
  rw [twoSidedWordFollowerSet_eq_iUnion_endVertices hG hm.1]
  ext z
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  exact ⟨fun hz ↦ ⟨v₀, hm.2.1, hz⟩, fun ⟨v, ⟨u, w, hw⟩, hz⟩ ↦ hm.2.2 u v w hw ▸ hz⟩

/-- Every magic word `m` of an essential finite graph `G` is synchronizing for
`presentedShift`. -/
theorem IsMagicWord.isTwoSidedSynchronizingWord {G : LabeledGraph V E A} (hG : G.IsEssential)
    {m : List A} {v₀ : V} (hm : G.IsMagicWord m v₀) :
    IsTwoSidedSynchronizingWord (G.presentedShift : Set (ℤ → A)) m := by
  refine ⟨twoSidedWordFollowerSet_nonempty_iff.mp (hm.vertexFollowerSet_eq_twoSidedWordFollowerSet
    hG ▸ hG.hasNoSinks.vertexFollowerSet_nonempty v₀), fun u v hum hmv ↦ ?_⟩
  obtain ⟨y₁, hy₁, hy₁um⟩ := mem_biLanguage_iff.mp hum
  obtain ⟨y₂, hy₂, hy₂mv⟩ := mem_biLanguage_iff.mp hmv
  obtain ⟨x₁, hx₁, rfl⟩ := mem_presentedShift_iff.mp hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := mem_presentedShift_iff.mp hy₂
  have ht1 := (walk_tgt_eq_of_isMagicWord hm hx₁ fun i ↦ by
    have h := eq_getElem_of_ofFn_eq hy₁um (u.length + i.val) (by simp)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at h
    simpa [oneBlockCode_apply, Nat.cast_add] using h).1
  have hs2 := (walk_tgt_eq_of_isMagicWord hm hx₂ (k := 0) fun i ↦ by
    have h := eq_getElem_of_ofFn_eq hy₂mv i.val (by simp; omega)
    rw [List.getElem_append_left i.isLt] at h
    simpa [oneBlockCode_apply] using h).2
  have hmpos := hm.1
  let γ : ℕ → E := fun n ↦ x₂ ((m.length : ℤ) + (n : ℤ))
  have hγ : γ ∈ G.oneSidedShift := mem_oneSidedShift_iff.mpr fun n ↦ by
    simpa [γ, add_assoc] using mem_edgeShift_iff.mp hx₂ ((m.length : ℤ) + (n : ℤ))
  have hcompat : G.tgt (x₁ (((u.length + m.length - 1 : ℕ) : ℤ))) = G.src (γ 0) := by
    rw [show ((u.length + m.length - 1 : ℕ) : ℤ) =
      (u.length : ℤ) + ((m.length - 1 : ℕ) : ℤ) by omega]
    exact ht1.trans (by simpa [γ] using hs2.symm)
  let x := glueRightRay x₁ (((u.length + m.length - 1 : ℕ) : ℤ)) γ
  refine mem_biLanguage_iff.mpr ⟨oneBlockCode G.label x, mem_presentedShift_iff.mpr ⟨x,
    glueRightRay_mem_edgeShift hx₁ hγ hcompat, rfl⟩, List.ext_getElem (by simp) fun idx _ h₂ ↦ ?_⟩
  simp only [List.getElem_ofFn, oneBlockCode_apply, x]
  by_cases hidx : idx < u.length + m.length
  · rw [glueRightRay_of_le _ _ (by omega : (idx : ℤ) ≤ ((u.length + m.length - 1 : ℕ) : ℤ)),
      List.getElem_append_left (by simpa using hidx)]
    exact eq_getElem_of_ofFn_eq hy₁um idx (by simpa using hidx)
  · rw [List.getElem_append_right (by simpa using hidx),
      show (idx : ℤ) = ((u.length + m.length - 1 : ℕ) : ℤ) + 1 +
        ((idx - (u.length + m.length) : ℕ) : ℤ) by omega,
      glueRightRay_add_one_add_nat]
    have hget := eq_getElem_of_ofFn_eq hy₂mv (m.length + (idx - (u.length + m.length)))
      (by simp at h₂ ⊢; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at hget
    simpa [γ, oneBlockCode_apply, Nat.cast_add] using hget

/-- Along walk `p` from magic `v₀` to `v`, `G.vertexFollowerSet v` equals `F(m ++ label p)`. -/
theorem IsMagicWord.vertexFollowerSet_eq_of_anchoredWalk {G : LabeledGraph V E A}
    (hG : G.IsEssential) (hrr : G.IsRightResolving) {m : List A} {v₀ v : V}
    (hm : G.IsMagicWord m v₀) {n : ℕ} (p : G.AnchoredWalk v₀ v n) :
    G.vertexFollowerSet v = twoSidedWordFollowerSet (G.presentedShift : Set (ℤ → A))
      (m ++ p.toWalk.label) := by
  rw [← hrr.wordSeqLeftQuotient_vertexFollowerSet p,
    hm.vertexFollowerSet_eq_twoSidedWordFollowerSet hG, ← twoSidedWordFollowerSet_append]
end MagicConsequences
end FiniteMagic
end MagicWords
end LabeledGraph

/-! ### 2. Minimal right-resolving presentations (Fischer cover) -/

section FischerPresentation
open LabeledGraph
variable {V : Type u} {E : Type v} {A : Type w}

/-- **Minimal right-resolving (Fischer) presentation**: strongly connected, resolving, and
follower-separated presentation of `Y`. -/
@[expose] def IsMinimalRightResolvingPresentation [TopologicalSpace E] [DiscreteTopology E]
    [Finite E] [TopologicalSpace A] [T2Space A] (G : LabeledGraph V E A) (Y : Subshift A ℤ) : Prop
    := G.IsStronglyConnected ∧ G.IsRightResolving ∧ G.IsFollowerSeparated ∧ G.presentedShift = Y

/-- Definitional unfolding of `IsMinimalRightResolvingPresentation`. -/
theorem isMinimalRightResolvingPresentation_def [TopologicalSpace E] [DiscreteTopology E]
    [Finite E] [TopologicalSpace A] [T2Space A] (G : LabeledGraph V E A)
    (Y : Subshift A ℤ) :
    IsMinimalRightResolvingPresentation G Y =
      (G.IsStronglyConnected ∧ G.IsRightResolving ∧ G.IsFollowerSeparated ∧
        G.presentedShift = Y) := rfl

/-- Characterization of minimal right-resolving presentations. -/
@[grind =] theorem isMinimalRightResolvingPresentation_iff [TopologicalSpace E]
    [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ} :
    IsMinimalRightResolvingPresentation G Y ↔
      G.IsStronglyConnected ∧ G.IsRightResolving ∧ G.IsFollowerSeparated ∧
        G.presentedShift = Y := Iff.rfl

private theorem exists_vert_map_followerSet_eq {V' : Type u'} {E' : Type v'} [TopologicalSpace E]
    [DiscreteTopology E] [Finite V] [Finite E] [TopologicalSpace E'] [DiscreteTopology E']
    [Finite V'] [Finite E'] [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A}
    {H₀ : LabeledGraph V' E' A} {Y : Subshift A ℤ}
    (hG : IsMinimalRightResolvingPresentation G Y) (hH₀_sc : H₀.IsStronglyConnected)
    (hH₀_rr : H₀.IsRightResolving) (hH₀_eq : H₀.presentedShift = Y) :
    ∃ φ : V → V', Injective φ ∧ ∀ v : V, H₀.vertexFollowerSet (φ v) = G.vertexFollowerSet v := by
  -- Step 1: Choose a magic word `m` for `G` and a focusing word `s` for `H₀`, and bridge them.
  have hirr : Y.IsIrreducible := hG.2.2.2 ▸ hG.1.isIrreducible_presentedShift
  have : CompactSpace Y := by
    rw [← hH₀_eq]
    obtain ⟨⟨hcont, _⟩, hsurj⟩ := Subshift.isFactorMap_iff.mp H₀.isFactorMap_labelMap
    exact hsurj.compactSpace (f := H₀.labelMap) hcont
  obtain ⟨m, v₀, hm⟩ := G.exists_isMagicWord hG.1 hG.2.1 hG.2.2.1
  have hm_sync : IsTwoSidedSynchronizingWord ↑Y m := by
    rw [← hG.2.2.2]
    exact hm.isTwoSidedSynchronizingWord hG.1.isEssential
  have : Nonempty V' := (isStronglyConnected_iff.mp hH₀_sc).1
  obtain ⟨s, u₁, hs_pos, ⟨u₀, w₀, hw₀⟩, hs_focus⟩ :=
    H₀.exists_focusing_word_followerSet hH₀_sc.isEssential.hasNoSinks hH₀_rr
  have hs_foll : H₀.vertexFollowerSet u₁ = twoSidedWordFollowerSet ↑Y s := by
    rw [← hH₀_eq, twoSidedWordFollowerSet_eq_iUnion_endVertices hH₀_sc.isEssential hs_pos]
    ext z
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨u₁, ⟨u₀, w₀, hw₀⟩, hz⟩, fun ⟨v, ⟨u, w, hw⟩, hz⟩ ↦ hs_focus u v w hw ▸ hz⟩
  have hs_mem : s ∈ biLanguage ↑Y :=
    twoSidedWordFollowerSet_nonempty_iff.mp
      (hs_foll ▸ hH₀_sc.isEssential.hasNoSinks.vertexFollowerSet_nonempty u₁)
  obtain ⟨b, hsbm_mem⟩ := (Subshift.isIrreducible_iff.mp hirr).2 s hs_mem m hm_sync.1
  -- Step 2: Map each `v : V` along a walk `v₀ → v` in `G` and lift it from `u₁` in `H₀`.
  have hex_v : ∀ v : V, ∃ v' : V', H₀.vertexFollowerSet v' = G.vertexFollowerSet v := fun v ↦ by
    obtain ⟨k, _, ⟨pv⟩⟩ := hasPosPath_iff.mp ((isStronglyConnected_iff.mp hG.1).2 v₀ v)
    have hfv : G.vertexFollowerSet v = twoSidedWordFollowerSet ↑Y (m ++ pv.toWalk.label) := by
      rw [← hG.2.2.2]
      exact hm.vertexFollowerSet_eq_of_anchoredWalk hG.1.isEssential hG.2.1 pv
    have hmpv_sync : IsTwoSidedSynchronizingWord ↑Y (m ++ pv.toWalk.label) :=
      hm_sync.append_right <|
        twoSidedWordFollowerSet_nonempty_iff.mp <|
          hfv ▸ hG.1.isEssential.hasNoSinks.vertexFollowerSet_nonempty v
    let w := b ++ (m ++ pv.toWalk.label)
    have hw_pos : 0 < w.length := by have := hm.1; simp [w]; omega
    have hsw_mem : (s ++ b) ++ (m ++ pv.toWalk.label) ∈ biLanguage ↑Y := by
      simpa [List.append_assoc] using hm_sync.2 (s ++ b) pv.toWalk.label hsbm_mem hmpv_sync.1
    have hfoll_sw : twoSidedWordFollowerSet ↑Y (s ++ w) = G.vertexFollowerSet v := by
      rw [hfv, show s ++ w = (s ++ b) ++ (m ++ pv.toWalk.label) by simp [w, List.append_assoc]]
      exact hmpv_sync.twoSidedWordFollowerSet_append_left Y hsw_mem
    obtain ⟨zv, hzv⟩ := hG.1.isEssential.hasNoSinks.vertexFollowerSet_nonempty v
    have hprep : PiNat.prependWord w zv ∈ H₀.vertexFollowerSet u₁ := by
      rw [hs_foll, ← mem_wordSeqLeftQuotient_iff, ← twoSidedWordFollowerSet_append, hfoll_sw]
      exact hzv
    obtain ⟨γ, hγ, hγ0, hγlbl⟩ := mem_vertexFollowerSet_iff.mp hprep
    let p := Walk.ofOneSidedShift hγ w.length
    let pa : H₀.AnchoredWalk u₁ (p.tgt hw_pos) w.length :=
      ⟨p, fun _ ↦ by simpa [p] using hγ0, fun _ ↦ rfl, fun h0 ↦ absurd h0 (Nat.ne_of_gt hw_pos)⟩
    have hpa_lbl : pa.toWalk.label = w := List.ext_getElem (by simp) fun idx _ h₂ ↦ by
      rw [Walk.getElem_label]
      simpa [pa, p, Walk.edges_ofOneSidedShift, oneBlockCode_apply,
        PiNat.prependWord_apply_of_lt h₂] using congrFun hγlbl idx
    exact ⟨p.tgt hw_pos, by rw [← hH₀_rr.wordSeqLeftQuotient_vertexFollowerSet pa, hpa_lbl,
      hs_foll, ← twoSidedWordFollowerSet_append, hfoll_sw]⟩
  choose φ hφ using hex_v
  exact ⟨φ, fun v₁ v₂ heq ↦ isFollowerSeparated_iff.mp hG.2.2.1
    ((hφ v₁).symm.trans ((congrArg H₀.vertexFollowerSet heq).trans (hφ v₂))), hφ⟩

/-- **Lind–Marcus Cor. 3.3.19**: minimal right-resolving presentations minimize `Nat.card V`. -/
theorem IsMinimalRightResolvingPresentation.natCard_le {V' : Type u'} {E' : Type v'}
    [TopologicalSpace E] [DiscreteTopology E] [Finite V] [Finite E] [TopologicalSpace E']
    [DiscreteTopology E'] [Finite V'] [Finite E'] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V E A} {H : LabeledGraph V' E' A} {Y : Subshift A ℤ}
    (hG : IsMinimalRightResolvingPresentation G Y) (hH_rr : H.IsRightResolving)
    (hH_eq : H.presentedShift = Y) : Nat.card V ≤ Nat.card V' := by
  have hirr : H.presentedShift.IsIrreducible := by
    rw [hH_eq, ← hG.2.2.2]
    exact hG.1.isIrreducible_presentedShift
  obtain ⟨C, hC_eq⟩ := H.exists_component_presentedShift_eq_of_isIrreducible hirr
  obtain ⟨φ, hφ_inj, _⟩ := exists_vert_map_followerSet_eq hG
    (H.componentSubgraph_isStronglyConnected C) (hH_rr.componentSubgraph C) (hC_eq.trans hH_eq)
  exact Nat.card_le_card_of_injective (Subtype.val ∘ φ) (Subtype.val_injective.comp hφ_inj)

private theorem exists_edge_of_followerSet_eq {V₁ E₁ V₂ E₂ A : Type*} [TopologicalSpace E₁]
    [DiscreteTopology E₁] [TopologicalSpace E₂] [DiscreteTopology E₂] {G₁ : LabeledGraph V₁ E₁ A}
    {G₂ : LabeledGraph V₂ E₂ A} (hns : G₁.HasNoSinks) {v : V₁} {w : V₂}
    (hvw : G₂.vertexFollowerSet w = G₁.vertexFollowerSet v) (e₁ : E₁) (hs₁ : G₁.src e₁ = v) :
    ∃ e₂ : E₂, G₂.src e₂ = w ∧ G₂.label e₂ = G₁.label e₁ := by
  obtain ⟨z, hz⟩ := hns.vertexFollowerSet_nonempty (G₁.tgt e₁)
  have hmem : PiNat.prependWord [G₁.label e₁] z ∈ G₂.vertexFollowerSet w := by
    rw [hvw, ← hs₁]
    exact prependWord_mem_vertexFollowerSet_src e₁ hz
  obtain ⟨γ, _, hγ0, hγlbl⟩ := mem_vertexFollowerSet_iff.mp hmem
  exact ⟨γ 0, hγ0, by simpa [oneBlockCode_apply,
    PiNat.prependWord_apply_of_lt (w := [G₁.label e₁]) (n := 0) (by simp)] using congrFun hγlbl 0⟩

/-- **Lind–Marcus Cor. 3.3.19**: minimal right-resolving presentations are isomorphic. -/
def IsMinimalRightResolvingPresentation.equiv {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'}
    {E₂ : Type v'} [TopologicalSpace E₁] [DiscreteTopology E₁] [Finite V₁] [Finite E₁]
    [TopologicalSpace E₂] [DiscreteTopology E₂] [Finite V₂] [Finite E₂] [TopologicalSpace A]
    [T2Space A] {G₁ : LabeledGraph V₁ E₁ A} {G₂ : LabeledGraph V₂ E₂ A} {Y : Subshift A ℤ}
    (hG₁ : IsMinimalRightResolvingPresentation G₁ Y)
    (hG₂ : IsMinimalRightResolvingPresentation G₂ Y) : LabeledGraphEquiv G₁ G₂ := by
  classical
  have h1 := exists_vert_map_followerSet_eq hG₁ hG₂.1 hG₂.2.1 hG₂.2.2.2
  have h2 := exists_vert_map_followerSet_eq hG₂ hG₁.1 hG₁.2.1 hG₁.2.2.2
  let φ₁ := Classical.choose h1
  obtain ⟨hφ₁_inj, hφ₁_foll⟩ := Classical.choose_spec h1
  let φ₂ := Classical.choose h2
  obtain ⟨_, hφ₂_foll⟩ := Classical.choose_spec h2
  have hφ₁_bij : Bijective φ₁ := ⟨hφ₁_inj, fun w ↦
    ⟨φ₂ w, isFollowerSeparated_iff.mp hG₂.2.2.1 ((hφ₁_foll (φ₂ w)).trans (hφ₂_foll w))⟩⟩
  choose edgeOf hedge_src hedge_lbl using fun e₁ : E₁ ↦
    exists_edge_of_followerSet_eq hG₁.1.isEssential.hasNoSinks (hφ₁_foll (G₁.src e₁)) e₁ rfl
  let Φ : LabeledGraphHom G₁ G₂ := ⟨φ₁, edgeOf, hedge_src, fun e₁ ↦ by
    apply isFollowerSeparated_iff.mp hG₂.2.2.1
    rw [← hG₂.2.1.seqLeftQuotient_vertexFollowerSet (edgeOf e₁), hedge_src, hedge_lbl, hφ₁_foll,
      hG₁.2.1.seqLeftQuotient_vertexFollowerSet, hφ₁_foll], hedge_lbl⟩
  exact LabeledGraphEquiv.ofRightResolvingBijective Φ hG₁.2.1 hG₂.2.1 hφ₁_bij fun v e₂ hs₂ ↦
    exists_edge_of_followerSet_eq hG₂.1.isEssential.hasNoSinks (hφ₁_foll v).symm e₂ hs₂

/-- Between right-resolving follower-separated graphs, any `LabeledGraphEquiv` is unique. -/
theorem LabeledGraphEquiv.eq_of_isRightResolving_of_isFollowerSeparated {V₁ : Type u} {E₁ : Type v}
    {V₂ : Type u'} {E₂ : Type v'} [TopologicalSpace E₁] [DiscreteTopology E₁] [TopologicalSpace E₂]
    [DiscreteTopology E₂] {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ A}
    (hH_rr : H.IsRightResolving) (hH_sep : H.IsFollowerSeparated)
    (e₁ e₂ : LabeledGraphEquiv G H) : e₁ = e₂ := by
  rw [LabeledGraph.isRightResolving_iff] at hH_rr
  have hv : e₁.vertEquiv = e₂.vertEquiv := Equiv.ext fun v ↦
    LabeledGraph.isFollowerSeparated_iff.mp hH_sep
      ((e₁.vertexFollowerSet_vertEquiv v).trans (e₂.vertexFollowerSet_vertEquiv v).symm)
  exact LabeledGraphEquiv.ext hv (Equiv.ext fun ed ↦ hH_rr _ _ (by simp [hv]) (by simp))

/-- Strongly connected right-resolving `H` presenting `Y` has minimal `Nat.card` iff `G ≃ H`. -/
theorem IsMinimalRightResolvingPresentation.natCard_eq_iff_nonempty_equiv {V' : Type u'}
    {E' : Type v'} [TopologicalSpace E] [DiscreteTopology E] [Finite V] [Finite E]
    [TopologicalSpace E'] [DiscreteTopology E'] [Finite V'] [Finite E'] [TopologicalSpace A]
    [T2Space A] {G : LabeledGraph V E A} {H : LabeledGraph V' E' A} {Y : Subshift A ℤ}
    (hG : IsMinimalRightResolvingPresentation G Y) (hH_sc : H.IsStronglyConnected)
    (hH_rr : H.IsRightResolving) (hH_eq : H.presentedShift = Y) :
    Nat.card V = Nat.card V' ↔ Nonempty (LabeledGraphEquiv G H) := by
  classical
  refine ⟨fun hcard ↦ ?_, fun ⟨e⟩ ↦ Nat.card_congr e.vertEquiv⟩
  obtain ⟨φ, hφ_inj, hφ_foll⟩ := exists_vert_map_followerSet_eq hG hH_sc hH_rr hH_eq
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype V' := Fintype.ofFinite V'
  have hφ_bij : Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, by simpa [Nat.card_eq_fintype_card] using hcard⟩
  have hH_sep : H.IsFollowerSeparated := isFollowerSeparated_iff.mpr fun w₁ w₂ heq ↦ by
    obtain ⟨v₁, rfl⟩ := hφ_bij.2 w₁
    obtain ⟨v₂, rfl⟩ := hφ_bij.2 w₂
    exact congrArg φ (isFollowerSeparated_iff.mp hG.2.2.1
      ((hφ_foll v₁).symm.trans (heq.trans (hφ_foll v₂))))
  exact ⟨hG.equiv ⟨hH_sc, hH_rr, hH_sep, hH_eq⟩⟩

/-- Vertex of the **Fischer graph** of `Y`: follower set `F_Y(s)` of a nonempty sync word. -/
@[ext] structure TwoSidedFischerVertex (Y : Set (ℤ → A)) : Type w where
  /-- Underlying two-sided word follower set `F_Y(s)`. -/
  carrier : Set (ℕ → A)
  /-- Witness nonempty synchronizing word `s` with `twoSidedWordFollowerSet Y s = carrier`. -/
  exists_sync : ∃ s : List A, 0 < s.length ∧ IsTwoSidedSynchronizingWord Y s ∧
    twoSidedWordFollowerSet Y s = carrier

/-- Edge of the **Fischer graph** of `Y`: transition satisfying
`tgt.carrier = seqLeftQuotient label src.carrier`. -/
@[ext] structure TwoSidedFischerEdge (Y : Set (ℤ → A)) : Type w where
  /-- Source Fischer vertex. -/
  src : TwoSidedFischerVertex Y
  /-- Edge label in `A`. -/
  label : A
  /-- Target Fischer vertex. -/
  tgt : TwoSidedFischerVertex Y
  /-- Left-quotient transition law. -/
  tgt_eq : tgt.carrier = seqLeftQuotient label src.carrier

/-- The canonical **Fischer graph** `ℱ(Y)` on follower sets of nonempty synchronizing words. -/
@[expose] def twoSidedFischerGraph (Y : Set (ℤ → A)) :
    LabeledGraph (TwoSidedFischerVertex Y) (TwoSidedFischerEdge Y) A where
  src e := e.src
  tgt e := e.tgt
  label e := e.label

/-- Definitional unfolding of `twoSidedFischerGraph`. -/
theorem twoSidedFischerGraph_def (Y : Set (ℤ → A)) :
    twoSidedFischerGraph Y =
      ⟨TwoSidedFischerEdge.src, TwoSidedFischerEdge.tgt, TwoSidedFischerEdge.label⟩ := rfl

/-- Source map of `twoSidedFischerGraph Y` equals `TwoSidedFischerEdge.src`. -/
@[simp, grind =] theorem twoSidedFischerGraph_src (Y : Set (ℤ → A)) (e : TwoSidedFischerEdge Y) :
    (twoSidedFischerGraph Y).src e = e.src := rfl

/-- Target map of `twoSidedFischerGraph Y` equals `TwoSidedFischerEdge.tgt`. -/
@[simp, grind =] theorem twoSidedFischerGraph_tgt (Y : Set (ℤ → A)) (e : TwoSidedFischerEdge Y) :
    (twoSidedFischerGraph Y).tgt e = e.tgt := rfl

/-- Label map of `twoSidedFischerGraph Y` equals `TwoSidedFischerEdge.label`. -/
@[simp, grind =] theorem twoSidedFischerGraph_label (Y : Set (ℤ → A)) (e : TwoSidedFischerEdge Y) :
    (twoSidedFischerGraph Y).label e = e.label := rfl

section FiniteTwoSidedFischer
variable [TopologicalSpace A] [DiscreteTopology A] [Finite A]

/-- For any two-sided sofic shift `Y`, `TwoSidedFischerVertex Y` and `TwoSidedFischerEdge Y` are
finite. -/
theorem Subshift.IsSofic.finite_twoSidedFischerVertex_and_edge {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    Finite (TwoSidedFischerVertex (Y : Set (ℤ → A))) ∧
      Finite (TwoSidedFischerEdge (Y : Set (ℤ → A))) := by
  classical
  obtain ⟨V₀, E₀, _, _, _, _, H, hHess, rfl⟩ :=
    Subshift.isSofic_iff_exists_essential_labeledGraph.mp hY
  let _ : Fintype V₀ := Fintype.ofFinite V₀
  let Ys : Set (ℤ → A) := H.presentedShift
  let φ : TwoSidedFischerVertex Ys → Finset V₀ :=
    fun U ↦ Finset.univ.filter fun v ↦ H.vertexFollowerSet v ⊆ U.carrier
  have hsub : ∀ {U₁ U₂ : TwoSidedFischerVertex Ys}, φ U₁ ⊆ φ U₂ → U₁.carrier ⊆ U₂.carrier :=
    fun {U₁ U₂} hle z hz ↦ by
      obtain ⟨s₁, hs₁_pos, _, hs₁_eq⟩ := U₁.exists_sync
      have h1 := twoSidedWordFollowerSet_eq_iUnion_endVertices hHess hs₁_pos
      rw [← hs₁_eq] at hz
      dsimp [Ys] at hz
      rw [h1] at hz
      obtain ⟨v, hv_end, hzv⟩ := by simpa only [mem_iUnion, exists_prop, mem_ofPred_eq] using hz
      have hv1 : v ∈ φ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hz' ↦ by
        rw [← hs₁_eq]
        dsimp [Ys]
        rw [h1]
        exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv_end, hz'⟩⟩⟩
      exact (Finset.mem_filter.mp (hle hv1)).2 hzv
  have hφ_inj : Injective φ := fun _ _ heq ↦
    TwoSidedFischerVertex.ext (Subset.antisymm (hsub heq.le) (hsub heq.ge))
  have hV : Finite (TwoSidedFischerVertex Ys) := Finite.of_injective φ hφ_inj
  exact ⟨hV, Finite.of_injective (fun e : TwoSidedFischerEdge Ys ↦ (e.src, e.label, e.tgt))
    fun _ _ h ↦ TwoSidedFischerEdge.ext (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
      (congrArg (Prod.snd ∘ Prod.snd) h)⟩

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] in
private theorem prefix_mem_biLanguage_of_append {Ys : Set (ℤ → A)} {s w : List A}
    (h : s ++ w ∈ biLanguage Ys) (k : ℕ) : s ++ w.take k ∈ biLanguage Ys := by
  obtain ⟨y, hy, hy_eq⟩ := mem_biLanguage_iff.mp h
  refine mem_biLanguage_iff.mpr ⟨y, hy, List.ext_getElem (by simp) fun i _ h₂ ↦ ?_⟩
  simp only [List.getElem_ofFn]
  have hget := eq_getElem_of_ofFn_eq hy_eq i (by simp at h₂ ⊢; omega)
  by_cases his : i < s.length
  · rw [List.getElem_append_left his]
    rwa [List.getElem_append_left his] at hget
  · rw [List.getElem_append_right (not_lt.mp his), List.getElem_take]
    rwa [List.getElem_append_right (not_lt.mp his)] at hget

/-- **Lind–Marcus Thm. 3.3.18**: `twoSidedFischerGraph Y` is a minimal right-resolving
presentation. -/
theorem twoSidedFischerGraph_isMinimalRightResolvingPresentation {Y : Subshift A ℤ}
    (hY : Y.IsSofic) (hirr : Y.IsIrreducible) :
    let _ := (hY.finite_twoSidedFischerVertex_and_edge).2
    let _ : TopologicalSpace (TwoSidedFischerEdge (Y : Set (ℤ → A))) := ⊥
    let _ : DiscreteTopology (TwoSidedFischerEdge (Y : Set (ℤ → A))) := ⟨rfl⟩
    IsMinimalRightResolvingPresentation (twoSidedFischerGraph (Y : Set (ℤ → A))) Y := by
  intro _ _ _
  let Ys : Set (ℤ → A) := Y
  -- Step 1: Establish right-resolving determinism and construct walks from `s ++ w ∈ B(Y)`.
  have hrr : (twoSidedFischerGraph Ys).IsRightResolving :=
    isRightResolving_iff.mpr fun e₁ e₂ hs hl ↦
      TwoSidedFischerEdge.ext hs hl <| TwoSidedFischerVertex.ext <| by
        simpa [twoSidedFischerGraph_src, twoSidedFischerGraph_label] using
          (e₁.tgt_eq.trans <| by
            rw [← twoSidedFischerGraph_src Ys e₁, ← twoSidedFischerGraph_label Ys e₁, hs, hl]
            exact e₂.tgt_eq.symm)
  have mkWalk : ∀ {s w : List A}, 0 < s.length → IsTwoSidedSynchronizingWord Ys s →
      s ++ w ∈ biLanguage Ys → ∃ W : (twoSidedFischerGraph Ys).Walk w.length, W.label = w ∧
        ∀ hw : 0 < w.length, (W.src hw).carrier = twoSidedWordFollowerSet Ys s ∧
          (W.tgt hw).carrier = twoSidedWordFollowerSet Ys (s ++ w) := by
    intro s w _ hs_sync hsw
    let Vseq (k : ℕ) : TwoSidedFischerVertex Ys :=
      ⟨twoSidedWordFollowerSet Ys (s ++ w.take k), s ++ w.take k, by simp; omega,
        hs_sync.append_right (prefix_mem_biLanguage_of_append hsw k), rfl⟩
    let W : (twoSidedFischerGraph Ys).Walk w.length :=
      ⟨fun i ↦ ⟨Vseq i.val, w[i.val], Vseq (i.val + 1), by
          simp only [Vseq, List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
            ← List.append_assoc]
          exact twoSidedWordFollowerSet_append_singleton Ys _ _⟩, fun _ _ ↦ rfl⟩
    exact ⟨W, List.ext_getElem (by simp) fun i _ _ ↦ by rw [Walk.getElem_label]; rfl, fun hw ↦
      ⟨by rw [Walk.src_apply W hw]; simp [W, Vseq],
        by rw [Walk.tgt_apply W hw]; simp [W, Vseq, show w.length - 1 + 1 = w.length by omega]⟩⟩
  -- Step 2: Prove strong connectivity by bridging synchronizing words via irreducibility.
  have hsc : (twoSidedFischerGraph Ys).IsStronglyConnected := by
    obtain ⟨⟨y₀, hy₀⟩, hbr⟩ := Subshift.isIrreducible_iff.mp hirr
    obtain ⟨u₀, hs₀⟩ := hY.exists_isTwoSidedSynchronizingWord_extension
      (mem_biLanguage_iff.mpr ⟨y₀, hy₀, by simp⟩ : [y₀ 0] ∈ biLanguage Ys)
    refine isStronglyConnected_iff.mpr
      ⟨⟨⟨twoSidedWordFollowerSet Ys ([y₀ 0] ++ u₀), [y₀ 0] ++ u₀, by simp, hs₀, rfl⟩⟩,
        fun U W ↦ ?_⟩
    obtain ⟨s₁, hs₁_pos, hs₁_sync, hs₁_eq⟩ := U.exists_sync
    obtain ⟨s₂, hs₂_pos, hs₂_sync, hs₂_eq⟩ := W.exists_sync
    obtain ⟨b, hsbs_mem⟩ := hbr s₁ hs₁_sync.1 s₂ hs₂_sync.1
    have hbw_pos : 0 < (b ++ s₂).length := by simp; omega
    obtain ⟨walk, _, hw_end⟩ := mkWalk hs₁_pos hs₁_sync
      (by simpa [Ys, List.append_assoc] using hsbs_mem : s₁ ++ (b ++ s₂) ∈ biLanguage Ys)
    refine hasPosPath_iff.mpr ⟨(b ++ s₂).length, hbw_pos, ⟨⟨walk, fun h0 ↦ TwoSidedFischerVertex.ext
      ((hw_end h0).1.trans hs₁_eq), fun h0 ↦ TwoSidedFischerVertex.ext <| (hw_end h0).2.trans <| by
        rw [← List.append_assoc]
        exact (hs₂_sync.twoSidedWordFollowerSet_append_left Y hsbs_mem).trans hs₂_eq,
      fun h0 ↦ absurd h0 (Nat.ne_of_gt hbw_pos)⟩⟩⟩
  -- Step 3: Identify each vertex follower set with `U.carrier` to deduce follower-separation.
  have hfoll_eq : ∀ U : TwoSidedFischerVertex Ys,
      (twoSidedFischerGraph Ys).vertexFollowerSet U = U.carrier := fun U ↦ by
    obtain ⟨s, hs_pos, hs_sync, hU_eq⟩ := U.exists_sync
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨γ, hγ, hγ0, hγlbl⟩ := mem_vertexFollowerSet_iff.mp hz
      have hVk : ∀ k : ℕ, ((twoSidedFischerGraph Ys).src (γ k)).carrier =
          twoSidedWordFollowerSet Ys (s ++ List.ofFn fun i : Fin k ↦ z i.val) := fun k ↦ by
        induction k with
        | zero => rw [hγ0, ← hU_eq]; simp
        | succ k ih =>
          have hlbl_k : (twoSidedFischerGraph Ys).label (γ k) = z k := by
            simpa [oneBlockCode_apply] using congrFun hγlbl k
          rw [← mem_oneSidedShift_iff.mp hγ k, twoSidedFischerGraph_tgt, (γ k).tgt_eq,
            ← twoSidedFischerGraph_src, ih, ← twoSidedFischerGraph_label, hlbl_k,
            ← twoSidedWordFollowerSet_append_singleton, ofFn_succ_eq_append_singleton,
            List.append_assoc]
      rw [← hU_eq]
      exact mem_twoSidedWordFollowerSet_of_forall_prefix Y fun k ↦ by
        obtain ⟨sk, _, hsk_sync, hsk_eq⟩ := ((twoSidedFischerGraph Ys).src (γ k)).exists_sync
        exact twoSidedWordFollowerSet_nonempty_iff.mp (hVk k ▸ hsk_eq ▸
          twoSidedWordFollowerSet_nonempty_iff.mpr hsk_sync.1)
    · have hswk := mem_biLanguage_append_ofFn_of_mem_twoSidedWordFollowerSet (hU_eq.symm ▸ hz)
      let Vseq : ℕ → TwoSidedFischerVertex Ys := fun k ↦
        ⟨twoSidedWordFollowerSet Ys (s ++ List.ofFn fun i : Fin k ↦ z i.val), _,
          by simp; omega, hs_sync.append_right (hswk k), rfl⟩
      let γ : ℕ → TwoSidedFischerEdge Ys := fun k ↦ ⟨Vseq k, z k, Vseq (k + 1), by
        dsimp only [Vseq]
        rw [ofFn_succ_eq_append_singleton, ← List.append_assoc]
        exact twoSidedWordFollowerSet_append_singleton Ys _ _⟩
      exact mem_vertexFollowerSet_iff.mpr ⟨γ, mem_oneSidedShift_iff.mpr fun _ ↦ rfl,
        TwoSidedFischerVertex.ext (by simpa [γ, Vseq] using hU_eq), funext fun _ ↦ rfl⟩
  have hsep : (twoSidedFischerGraph Ys).IsFollowerSeparated :=
    isFollowerSeparated_iff.mpr fun U₁ U₂ heq ↦ TwoSidedFischerVertex.ext <| by
      rw [← hfoll_eq U₁, ← hfoll_eq U₂, heq]
  -- Step 4: Match the bi-languages of `(twoSidedFischerGraph Ys).presentedShift` and `Y`.
  refine ⟨hsc, hrr, hsep, Subshift.biLanguage_eq_iff.mp <| Set.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦
    ?_⟩⟩
  · rcases eq_or_ne w [] with rfl | hw_ne
    · exact nil_mem_biLanguage_iff.mpr (Subshift.isIrreducible_iff.mp hirr).1
    · obtain ⟨W, hW⟩ := (hsc.isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hw_ne).mp hw
      have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw_ne
      obtain ⟨s₀, _, _, hU₀_eq⟩ := (W.src hw_pos).exists_sync
      obtain ⟨γ, hγ, hγ0⟩ :=
        hsc.isEssential.hasNoSinks.exists_mem_oneSidedShift_src_eq (W.tgt hw_pos)
      have hmem_U₀ : oneBlockCode (twoSidedFischerGraph Ys).label (glueWalkAndRay W γ) ∈
          (W.src hw_pos).carrier :=
        hfoll_eq _ ▸ mem_vertexFollowerSet_iff.mpr ⟨glueWalkAndRay W γ,
          glueWalkAndRay_mem_oneSidedShift hw_pos W hγ hγ0,
          glueWalkAndRay_src_zero hw_pos W γ, rfl⟩
      obtain ⟨y, hy, _, hyz⟩ := mem_twoSidedWordFollowerSet_iff.mp (hU₀_eq ▸ hmem_U₀)
      refine mem_biLanguage_iff.mpr ⟨shift (s₀.length : ℤ) y, Y.mapsTo _ hy,
        List.ext_getElem (by simp) fun i _ h₂ ↦ ?_⟩
      have h1 := hyz i
      simp only [oneBlockCode_apply, glueWalkAndRay, h₂, ↓reduceDIte] at h1
      simpa [shift_apply, Nat.cast_add] using h1.trans (Walk.label_getElem_of_eq hW i h₂)
  · rcases eq_or_ne w [] with rfl | hw_ne
    · exact nil_mem_biLanguage_iff.mpr
        (Subshift.isIrreducible_iff.mp hsc.isIrreducible_presentedShift).1
    · obtain ⟨U₀⟩ := (isStronglyConnected_iff.mp hsc).1
      obtain ⟨s₀, hs₀_pos, hs₀_sync, _⟩ := U₀.exists_sync
      obtain ⟨b, hsbw⟩ := (Subshift.isIrreducible_iff.mp hirr).2 s₀ hs₀_sync.1 w hw
      have hbw_pos : 0 < (b ++ w).length := by simp [List.length_pos_iff.mpr hw_ne]
      obtain ⟨walk, hwalk_lbl, _⟩ := mkWalk hs₀_pos hs₀_sync
        (by simpa [Ys, List.append_assoc] using hsbw : s₀ ++ (b ++ w) ∈ biLanguage Ys)
      obtain ⟨z, hz, hz_walk⟩ := hsc.isEssential.exists_mem_edgeShift_extending_walk walk hbw_pos
      refine biLanguage_suffix_of_mapsTo (twoSidedFischerGraph Ys).presentedShift.mapsTo (u := b)
        (mem_biLanguage_iff.mpr ⟨oneBlockCode (twoSidedFischerGraph Ys).label z,
        mem_presentedShift_iff.mpr ⟨z, hz, rfl⟩, List.ext_getElem (by simp) fun i _ h₂ ↦ ?_⟩)
      simpa [oneBlockCode_apply, hz_walk ⟨i, h₂⟩] using Walk.label_getElem_of_eq hwalk_lbl i h₂

/-- Strongly connected right-resolving `G` is Fischer iff it minimizes `Nat.card` over `H`. -/
theorem isMinimalRightResolvingPresentation_iff_natCard_le [TopologicalSpace E]
    [DiscreteTopology E] [Finite V] [Finite E] {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hY : Y.IsSofic)
    (hirr : Y.IsIrreducible) (hG_sc : G.IsStronglyConnected) (hG_rr : G.IsRightResolving)
    (hG_eq : G.presentedShift = Y) : IsMinimalRightResolvingPresentation G Y ↔
      ∀ (V' : Type w) (E' : Type w) [TopologicalSpace E'] [DiscreteTopology E'] [Finite V']
        [Finite E'] (H : LabeledGraph V' E' A),
        H.IsEssential → H.IsRightResolving → H.presentedShift = Y → Nat.card V ≤ Nat.card V' := by
  refine ⟨fun hG V' E' _ _ _ _ H _ hH_rr hH_eq ↦ hG.natCard_le hH_rr hH_eq, fun hmin ↦ ?_⟩
  let Ys : Set (ℤ → A) := Y
  let _ := (hY.finite_twoSidedFischerVertex_and_edge).1
  let _ := (hY.finite_twoSidedFischerVertex_and_edge).2
  let _ : TopologicalSpace (TwoSidedFischerEdge Ys) := ⊥
  let _ : DiscreteTopology (TwoSidedFischerEdge Ys) := ⟨rfl⟩
  have hF := twoSidedFischerGraph_isMinimalRightResolvingPresentation hY hirr
  have hle₁ := hmin _ _ (twoSidedFischerGraph Ys) hF.1.isEssential hF.2.1 hF.2.2.2
  obtain ⟨e⟩ := (hF.natCard_eq_iff_nonempty_equiv hG_sc hG_rr hG_eq).mp
    (le_antisymm (hF.natCard_le hG_rr hG_eq) hle₁)
  exact ⟨hG_sc, hG_rr, e.isFollowerSeparated_iff.mp hF.2.2.1, hG_eq⟩
end FiniteTwoSidedFischer
end FischerPresentation

/-! ### 3. Doubly transitive points, single-point Fischer fibers, and even shift benchmark -/

section DoublyTransitive
open LabeledGraph
variable {V : Type u} {E : Type v} {A : Type w} {B : Type u'}

/-- Point `x ∈ X` is **doubly transitive** if its positive and negative shift orbits are dense. -/
@[expose] def Subshift.IsDoublyTransitivePoint [TopologicalSpace A] (X : Subshift A ℤ)
    (x : X) : Prop :=
  Dense (range fun n : ℕ ↦ X.restrictShift (n + 1 : ℤ) x) ∧
    Dense (range fun n : ℕ ↦ X.restrictShift (-(n + 1 : ℤ)) x)

/-- Definitional unfolding of `Subshift.IsDoublyTransitivePoint`. -/
theorem Subshift.isDoublyTransitivePoint_def [TopologicalSpace A] (X : Subshift A ℤ) (x : X) :
    X.IsDoublyTransitivePoint x = (Dense (range fun n : ℕ ↦ X.restrictShift (n + 1 : ℤ) x) ∧
      Dense (range fun n : ℕ ↦ X.restrictShift (-(n + 1 : ℤ)) x)) := rfl

/-- Characterization of doubly transitive points via density of strictly positive and negative
orbits. -/
@[grind =] theorem Subshift.isDoublyTransitivePoint_iff [TopologicalSpace A] {X : Subshift A ℤ}
    {x : X} : X.IsDoublyTransitivePoint x ↔
      Dense (range fun n : ℕ ↦ X.restrictShift (n + 1 : ℤ) x) ∧
      Dense (range fun n : ℕ ↦ X.restrictShift (-(n + 1 : ℤ)) x) := Iff.rfl

/-- **Lind–Marcus Lemma 9.1.13**: subshift factor maps preserve doubly transitive points. -/
theorem Subshift.IsFactorMap.isDoublyTransitivePoint [TopologicalSpace A] [TopologicalSpace B]
    {X : Subshift A ℤ} {Y : Subshift B ℤ} {ρ : X → Y} (hρ : X.IsFactorMap Y ρ) {x : X}
    (hx : X.IsDoublyTransitivePoint x) : Y.IsDoublyTransitivePoint (ρ x) := by
  obtain ⟨⟨hcont, heq⟩, hsurj⟩ := Subshift.isFactorMap_iff.mp hρ
  obtain ⟨hfwd, hbwd⟩ := Subshift.isDoublyTransitivePoint_iff.mp hx
  have hmap (f : ℕ → ℤ) (hd : Dense (range fun n ↦ X.restrictShift (f n) x)) :
      Dense (range fun n ↦ Y.restrictShift (f n) (ρ x)) := by
    convert hsurj.denseRange.dense_image hcont hd using 1
    ext y
    simp [heq]
  exact Subshift.isDoublyTransitivePoint_iff.mpr ⟨hmap _ hfwd, hmap _ hbwd⟩

/-- In an irreducible subshift over a finite discrete alphabet, doubly transitive points are
dense. -/
theorem Subshift.IsIrreducible.dense_setOf_isDoublyTransitivePoint [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {X : Subshift A ℤ} (hX : X.IsIrreducible) :
    Dense {x : X | X.IsDoublyTransitivePoint x} := by
  classical
  -- Step 1: Form open dense hitting sets for all nonempty centered cylinders in both directions.
  have htr_fwd :=
    (Dynamics.isTopologicallyTransitive_iff_pos_preimage (X.continuous_restrictShift 1)).mp
      (Subshift.isIrreducible_iff_isTopologicallyTransitive.mp hX).2
  let cyl : (Σ R : ℕ, Fin (2 * R + 1) → A) → Set X := fun ⟨R, w⟩ ↦ ⋂ i : Fin (2 * R + 1),
    ((fun z : ℤ → A ↦ z (-(R : ℤ) + (i.val : ℤ))) ∘ Subtype.val) ⁻¹' {w i}
  have hcyl_open : ∀ p, IsOpen (cyl p) := fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_subtypeVal)
  let hit : Bool × (Σ R : ℕ, Fin (2 * R + 1) → A) → Set X := fun ⟨sgn, p⟩ ↦
    if (cyl p).Nonempty then
      ⋃ n : ℕ, X.restrictShift (if sgn then (n + 1 : ℤ) else -(n + 1 : ℤ)) ⁻¹' cyl p
    else univ
  have hhit_open : ∀ q, IsOpen (hit q) := fun ⟨sgn, p⟩ ↦ by
    by_cases hne : (cyl p).Nonempty <;> simp only [hit, hne, ↓reduceIte]
    · exact isOpen_iUnion fun n ↦ (hcyl_open p).preimage (X.continuous_restrictShift _)
    exact isOpen_univ
  have hhit_dense : ∀ q, Dense (hit q) := fun ⟨sgn, p⟩ ↦ by
    by_cases hne : (cyl p).Nonempty <;> simp only [hit, hne, ↓reduceIte]
    swap; · exact dense_univ
    rw [dense_iff_inter_open]
    intro U hU hUne
    cases sgn
    · obtain ⟨k, _, y, hyC, hyU⟩ := htr_fwd (cyl p) U (hcyl_open p) hne hU hUne
      refine ⟨(X.restrictShift 1)^[k] y, hyU, mem_iUnion.mpr ⟨k - 1, ?_⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte, mem_preimage, restrictShift_one_iterate]
      have hcancel : X.restrictShift (-(((k - 1 : ℕ) : ℤ) + 1)) (X.restrictShift (k : ℤ) y) = y :=
        by
          rw [← Subshift.restrictShift_add, show (k : ℤ) + -(((k - 1 : ℕ) : ℤ) + 1) = 0 by omega]
          exact X.restrictShift_zero y
      rwa [hcancel]
    · obtain ⟨k, _, z, hzU, hzC⟩ := htr_fwd U (cyl p) hU hUne (hcyl_open p) hne
      refine ⟨z, hzU, mem_iUnion.mpr ⟨k - 1, ?_⟩⟩
      simp only [↓reduceIte, mem_preimage]
      rwa [show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega, ← restrictShift_one_iterate X k z]
  -- Step 2: Apply Baire's theorem to the countable intersection of `hit q`.
  refine (dense_iInter_of_isOpen hhit_open hhit_dense).mono fun x hx ↦ ?_
  rw [mem_iInter] at hx
  have hhalf : ∀ sgn : Bool, Dense (range fun n : ℕ ↦
      X.restrictShift (if sgn then (n + 1 : ℤ) else -(n + 1 : ℤ)) x) := fun sgn ↦ by
    rw [dense_iff_inter_open]
    intro V' hV' ⟨q, hqV'⟩
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hV'
    obtain ⟨J, t, ht, hpi'⟩ := isOpen_pi_iff.mp hW' q.val hqV'
    let R : ℕ := J.sup Int.natAbs
    let p : Σ R : ℕ, Fin (2 * R + 1) → A := ⟨R, fun i ↦ q.val (-(R : ℤ) + (i.val : ℤ))⟩
    have hne : (cyl p).Nonempty := ⟨q, mem_iInter.mpr fun _ ↦ rfl⟩
    have hxp := hx (sgn, p)
    simp only [hit, hne, ↓reduceIte] at hxp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxp
    refine ⟨_, hpi' fun j hj ↦ ?_, ⟨n, rfl⟩⟩
    have hjR : j.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hj
    have hval : (X.restrictShift (if sgn then (n + 1 : ℤ) else -(n + 1 : ℤ)) x).val
        (-(R : ℤ) + (((j + (R : ℤ)).toNat : ℕ) : ℤ)) =
        q.val (-(R : ℤ) + (((j + (R : ℤ)).toNat : ℕ) : ℤ)) :=
      mem_iInter.mp hn ⟨(j + (R : ℤ)).toNat, by omega⟩
    rw [show -(R : ℤ) + (((j + (R : ℤ)).toNat : ℕ) : ℤ) = j by omega] at hval
    change (X.restrictShift (if sgn then (n + 1 : ℤ) else -(n + 1 : ℤ)) x).val j ∈ t j
    rw [hval]
    exact (ht j hj).2
  exact Subshift.isDoublyTransitivePoint_iff.mpr
    ⟨by simpa using hhalf true, by simpa using hhalf false⟩

/-- On a Fischer cover `G`, every doubly transitive `x ∈ G.edgeShift` has singleton label
fiber. -/
theorem IsMinimalRightResolvingPresentation.preimage_labelMap_eq_singleton_of_isDoublyTransitive
    [TopologicalSpace E] [DiscreteTopology E] [Finite V] [Finite E] [TopologicalSpace A]
    [T2Space A] {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hG : IsMinimalRightResolvingPresentation G Y) {x : G.edgeShift}
    (hx : G.edgeShift.IsDoublyTransitivePoint x) : G.labelMap ⁻¹' {G.labelMap x} = {x} := by
  ext x'
  simp only [mem_preimage, mem_singleton_iff]
  refine ⟨fun hx' ↦ Subtype.ext (funext fun k₀ ↦ ?_), fun h ↦ h ▸ rfl⟩
  -- Step 1: Use backward-orbit density of `x` to place a magic walk strictly left of `k₀`.
  obtain ⟨m, v₀, hm⟩ := G.exists_isMagicWord hG.1 hG.2.1 hG.2.2.1
  obtain ⟨_, w₀, hw₀_lbl⟩ := hm.2.1
  obtain ⟨z₀, hz₀, hz₀w⟩ := hG.1.isEssential.exists_mem_edgeShift_extending_walk w₀.toWalk hm.1
  let B : ℤ := k₀ - (m.length : ℤ)
  let shZ₀ : G.edgeShift := G.edgeShift.restrictShift (-B) ⟨z₀, hz₀⟩
  let idxSet : Finset ℤ := (Finset.range m.length).image fun i : ℕ ↦ B + (i : ℤ)
  obtain ⟨_, ⟨hx_in, n, rfl⟩⟩ :=
    (dense_iff_inter_open.mp (Subshift.isDoublyTransitivePoint_iff.mp hx).2)
      (Subtype.val ⁻¹' ((idxSet : Set ℤ).pi fun j ↦ {shZ₀.val j}))
      (isOpen_induced (isOpen_set_pi idxSet.finite_toSet fun _ _ ↦ isOpen_discrete _))
      ⟨shZ₀, fun _ _ ↦ rfl⟩
  let a : ℤ := -(n + 1 : ℤ) + B
  have ha_le : a + (m.length : ℤ) ≤ k₀ := by dsimp [a, B]; omega
  -- Step 2: Synchronize `x` and `x'` at `a + m.length` via the magic word, then propagate right.
  have hx_walk : ∀ i : Fin m.length, x.val (a + (i.val : ℤ)) = w₀.toWalk.edges i := fun i ↦ by
    have h1 := Set.mem_pi.mp hx_in _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩))
    simp only [shZ₀, Subshift.coe_restrictShift, shift_apply, mem_singleton_iff] at h1
    rw [show a + (i.val : ℤ) = -(n + 1 : ℤ) + (B + (i.val : ℤ)) by dsimp [a]; omega, h1,
      show -B + (B + (i.val : ℤ)) = (i.val : ℤ) by omega, hz₀w i]
  have hlbl_eq : ∀ r : ℤ, G.label (x'.val r) = G.label (x.val r) := fun r ↦ by
    simpa [coe_labelMap_apply] using congrFun (congrArg Subtype.val hx') r
  have hx_lbl_m : ∀ i : Fin m.length, G.label (x.val (a + (i.val : ℤ))) = m[i.val] := fun i ↦ by
    rw [hx_walk i]
    exact Walk.label_getElem_of_eq hw₀_lbl i.val i.isLt
  have hsrc_x := (walk_tgt_eq_of_isMagicWord hm x.property hx_lbl_m).2
  have hsrc_x' :=
      (walk_tgt_eq_of_isMagicWord hm x'.property fun i ↦ (hlbl_eq _).trans (hx_lbl_m i)).2
  have hstep_eq : ∀ t : ℕ, x'.val (a + (m.length : ℤ) + (t : ℤ)) =
      x.val (a + (m.length : ℤ) + (t : ℤ)) := fun t ↦ by
    induction t with
    | zero =>
      simpa using (isRightResolving_iff.mp hG.2.1) _ _ (hsrc_x'.trans hsrc_x.symm) (hlbl_eq _)
    | succ t ih =>
      have hs' := mem_edgeShift_iff.mp x'.property (a + (m.length : ℤ) + (t : ℤ))
      have hs := mem_edgeShift_iff.mp x.property (a + (m.length : ℤ) + (t : ℤ))
      rw [show a + (m.length : ℤ) + ((t + 1 : ℕ) : ℤ) = a + (m.length : ℤ) + (t : ℤ) + 1 by omega]
      exact (isRightResolving_iff.mp hG.2.1) _ _ (hs'.symm.trans ((congrArg G.tgt ih).trans hs))
        (hlbl_eq _)
  simpa only [show a + (m.length : ℤ) + (((k₀ - (a + (m.length : ℤ))).toNat : ℕ) : ℤ) = k₀ by
    omega] using hstep_eq (k₀ - (a + (m.length : ℤ))).toNat

/-- On a Fischer cover `G`, `G.labelMap` is injective on doubly transitive points of
`edgeShift`. -/
theorem IsMinimalRightResolvingPresentation.injOn_isDoublyTransitivePoint [TopologicalSpace E]
    [DiscreteTopology E] [Finite V] [Finite E] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ} (hG : IsMinimalRightResolvingPresentation G Y) :
    InjOn G.labelMap {x : G.edgeShift | G.edgeShift.IsDoublyTransitivePoint x} :=
  fun x₁ hx₁ x₂ _ h ↦
    have hmem : x₂ ∈ G.labelMap ⁻¹' {G.labelMap x₁} := h.symm
    have hsing := hG.preimage_labelMap_eq_singleton_of_isDoublyTransitive hx₁
    ((hsing ▸ hmem : x₂ ∈ ({x₁} : Set _))).symm

/-- On a Fischer cover `G`, rays `x` with singleton label fiber `{x}` are dense in `edgeShift`. -/
theorem IsMinimalRightResolvingPresentation.dense_unique_preimage_labelMap [TopologicalSpace E]
    [DiscreteTopology E] [Finite V] [Finite E] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ} (hG : IsMinimalRightResolvingPresentation G Y) :
    Dense {x : G.edgeShift | G.labelMap ⁻¹' {G.labelMap x} = {x}} :=
  ((hG.1.isEssential.isIrreducible_edgeShift_iff_isStronglyConnected).mpr
    hG.1).dense_setOf_isDoublyTransitivePoint.mono fun _ hx ↦
    hG.preimage_labelMap_eq_singleton_of_isDoublyTransitive hx
end DoublyTransitive

section EvenShiftBenchmark
open LabeledGraph

/-- `evenShiftGraph` is strongly connected. -/
theorem evenShiftGraph_isStronglyConnected : evenShiftGraph.IsStronglyConnected := by
  refine isStronglyConnected_iff.mpr ⟨⟨false⟩, fun u v ↦ ?_⟩
  have h0 : evenShiftGraph.HasPosPath false false := by
    simpa using HasPosPath.of_edge (G := evenShiftGraph) 0
  have h1 : evenShiftGraph.HasPosPath false true := by
    simpa using HasPosPath.of_edge (G := evenShiftGraph) 1
  have h2 : evenShiftGraph.HasPosPath true false := by
    simpa using HasPosPath.of_edge (G := evenShiftGraph) 2
  cases u <;> cases v <;> first | exact h0 | exact h1 | exact h2 | exact h2.trans h1

/-- `evenShiftGraph` is the minimal right-resolving (Fischer) presentation of Weiss's even
shift. -/
theorem evenShiftGraph_isMinimalRightResolvingPresentation :
    IsMinimalRightResolvingPresentation evenShiftGraph evenShiftGraph.presentedShift :=
  ⟨evenShiftGraph_isStronglyConnected, evenShiftGraph_isRightResolving,
    evenShiftGraph_isFollowerSeparated, rfl⟩

/-- `[false]` (`0`) is a magic word focusing `evenShiftGraph` to vertex `false`. -/
theorem evenShiftGraph_isMagicWord_false : evenShiftGraph.IsMagicWord [false] false := by
  rw [isMagicWord_iff]
  let w₀ : evenShiftGraph.AnchoredWalk false false [false].length :=
    ⟨Walk.single evenShiftGraph 0, fun _ ↦ by simp [Walk.src_apply],
      fun _ ↦ by simp [Walk.tgt_apply], fun h0 ↦ by simp at h0⟩
  refine ⟨by simp, ⟨false, w₀, by simp [w₀]⟩, fun u v w hw ↦ ?_⟩
  have he0 : evenShiftGraph.label (w.toWalk.edges ⟨0, Nat.one_pos⟩) = false :=
    Walk.label_getElem_of_eq hw 0 (by simp)
  have h_ed : w.toWalk.edges ⟨0, Nat.one_pos⟩ = 0 := by
    revert he0
    generalize w.toWalk.edges ⟨0, Nat.one_pos⟩ = e
    intro h
    fin_cases e <;> simp at h ⊢
  have ht := w.tgt_eq Nat.one_pos
  rw [Walk.tgt_apply] at ht
  change evenShiftGraph.tgt (w.toWalk.edges ⟨0, Nat.one_pos⟩) = v at ht
  rw [h_ed, evenShiftGraph_tgt] at ht
  exact ht.symm

/-- `[true]` (`1`) belongs to the language of Weiss's even shift but is **not** synchronizing. -/
theorem not_isTwoSidedSynchronizingWord_evenShift_true :
    [true] ∈ biLanguage (evenShiftGraph.presentedShift : Set (ℤ → Bool)) ∧
      ¬ IsTwoSidedSynchronizingWord (evenShiftGraph.presentedShift : Set (ℤ → Bool)) [true] := by
  refine ⟨(evenShiftGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil (by simp)).mpr
    ⟨Walk.single evenShiftGraph 1, by simp⟩, fun hsync ↦ ?_⟩
  let w01 : evenShiftGraph.Walk 2 :=
    ⟨![0, 1], fun i hi ↦ by obtain rfl : i = 0 := (by omega); simp⟩
  let w10 : evenShiftGraph.Walk 2 :=
    ⟨![2, 0], fun i hi ↦ by obtain rfl : i = 0 := (by omega); simp⟩
  have h010 := hsync.2 [false] [false]
    ((evenShiftGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil (by simp)).mpr
      ⟨w01, by simp [Walk.label_def, w01]⟩)
    ((evenShiftGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil (by simp)).mpr
      ⟨w10, by simp [Walk.label_def, w10]⟩)
  obtain ⟨W, hW⟩ :=
    (evenShiftGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil (by simp)).mp h010
  have h0 := Walk.label_getElem_of_eq hW 0 (by decide)
  have h1 := Walk.label_getElem_of_eq hW 1 (by decide)
  have h2 := Walk.label_getElem_of_eq hW 2 (by decide)
  have ha0 := W.adj 0 (by decide)
  have ha1 := W.adj 1 (by decide)
  revert h0 h1 h2 ha0 ha1
  generalize W.edges ⟨0, by decide⟩ = e0
  generalize W.edges ⟨1, by decide⟩ = e1
  generalize W.edges ⟨2, by decide⟩ = e2
  intro h0 h1 h2 ha0 ha1
  fin_cases e0 <;> fin_cases e1 <;> fin_cases e2 <;> simp at *
end EvenShiftBenchmark

end SymbolicDynamics.FullShift

namespace PaperLib.SymbolicDynamics.FullShift

open _root_.SymbolicDynamics.FullShift

section FischerPresentationCompanion

variable {A : Type w}

/-- Canonical follower-set characterization of
`SymbolicDynamics.FullShift.IsMinimalRightResolvingPresentation.equiv`. -/
theorem IsMinimalRightResolvingPresentation.vertexFollowerSet_equiv {V₁ : Type u} {E₁ : Type v}
    {V₂ : Type u'} {E₂ : Type v'} [TopologicalSpace E₁] [DiscreteTopology E₁] [Finite V₁]
    [Finite E₁] [TopologicalSpace E₂] [DiscreteTopology E₂] [Finite V₂] [Finite E₂]
    [TopologicalSpace A] [T2Space A] {G₁ : LabeledGraph V₁ E₁ A} {G₂ : LabeledGraph V₂ E₂ A}
    {Y : Subshift A ℤ} (hG₁ : IsMinimalRightResolvingPresentation G₁ Y)
    (hG₂ : IsMinimalRightResolvingPresentation G₂ Y) (v : V₁) :
    G₂.vertexFollowerSet ((hG₁.equiv hG₂).vertEquiv v) = G₁.vertexFollowerSet v :=
  (hG₁.equiv hG₂).vertexFollowerSet_vertEquiv v

end FischerPresentationCompanion

end PaperLib.SymbolicDynamics.FullShift
