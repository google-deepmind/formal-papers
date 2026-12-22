module

public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity

import PaperLib.Combinatorics.Hall.Permutation

/-!
# Directed Paths, Directed Cycles, Subpath Replacement, and 1-Factor Cycle Decompositions

This module develops vertex-list APIs for directed paths, directed cycles, cycle subpaths,
subpath replacement, and permutation-based 1-factors in directed graphs (`Digraph V`, permitting
self-loops unless excluded explicitly), bridging directly to `Digraph.HasDirectedHamiltonCycle`,
`Digraph.induce`, and Hall's marriage theorem for permutations:

1. **Directed paths and interiors** (`Digraph.IsDirectedPath`, `Digraph.IsDirectedPathFromTo`,
   `Digraph.pathInterior`):
   nonempty duplicate-free vertex lists chained by `D.Adj`, endpoint-constrained paths, interiors
   `P.tail.dropLast`, monotonicity, `take`/`drop` closure, `Subtype.val` lift from `D.induce S`,
   path concatenation `IsDirectedPathFromTo.append_tail`, single-path truncation preserving a
   designated vertex (`IsDirectedPath.exists_subpath_length_mem`), and multi-path family
   truncation to any prescribed total vertex count (`exists_truncated_paths_sum_length`).
2. **Directed cycles, cycle subpaths, Hamilton-cycle bridge, and subpath replacement**
   (`Digraph.IsDirectedCycle`, `Digraph.IsCycleSubpath`):
   directed cycles closed by an arc from last to head, length lower bound `2 ≤ C.length` in
   loopless digraphs, rotation invariance, `Subtype.val` lift from `D.induce S`, exact equivalence
   `exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle` with
   `Digraph.HasDirectedHamiltonCycle`, cyclic subpaths up to rotation, and subpath surgery
   `IsDirectedCycle.exists_replace_subpath` preserving all disjoint cyclic subpaths.
3. **Directed 1-factors and permutation cycle decompositions** (`Digraph.IsOneFactor`,
   `Digraph.permCycleList`, `Digraph.permCycleCount`):
   1-factors modeled directly as permutations `σ : Equiv.Perm V` with `∀ v, D.Adj v (σ v)`,
   monotonicity, converse inversion, fixed-point freedom in loopless digraphs, Hall's expansion
   characterization `exists_isOneFactor_iff_hall`, orbit cycle lists and cycle count, disjoint
   cycle decomposition `IsOneFactor.exists_cycle_decomposition`, spanning disjoint path cover
   `IsOneFactor.exists_spanning_disjoint_paths`, and the cycle-count bound
   `permCycleCount_le_card_div`.
4. **Non-vacuity and non-tautology witnesses on `Fin 3`**:
   explicit positive and negative witnesses for `IsDirectedPath`, `IsDirectedCycle`, and
   `IsOneFactor` on `directedCycle 3` and `(⊥ : Digraph (Fin 3))`.

## Main declarations

- `Digraph.IsDirectedPath`, `Digraph.IsDirectedPathFromTo`, `Digraph.pathInterior`
- `Digraph.IsDirectedPath.exists_subpath_length_mem`, `Digraph.exists_truncated_paths_sum_length`
- `Digraph.IsDirectedCycle`, `Digraph.IsCycleSubpath`,
  `Digraph.exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle`,
  `Digraph.IsDirectedCycle.exists_replace_subpath`
- `Digraph.IsOneFactor`, `Digraph.exists_isOneFactor_iff_hall`, `Digraph.permCycleList`,
  `Digraph.permCycleCount`, `Digraph.IsOneFactor.exists_cycle_decomposition`,
  `Digraph.IsOneFactor.exists_spanning_disjoint_paths`, `Digraph.permCycleCount_le_card_div`
- `Digraph.isDirectedPath_directedCycle_fin3`, `Digraph.not_isDirectedPath_bot_fin3`,
  `Digraph.isDirectedCycle_directedCycle_fin3`, `Digraph.not_isDirectedCycle_bot_fin3`,
  `Digraph.exists_isOneFactor_directedCycle_fin3`,
  `Digraph.not_exists_isOneFactor_bot_fin3`
-/

@[expose] public section

open Finset

namespace Digraph

/-! ### Section 1: Directed Paths and Interiors -/

section DirectedPath
variable {V : Type*}

/-- A list `P : List V` is a directed path in `D` if it is nonempty, has no duplicate vertices,
and every consecutive pair of vertices is joined by a directed arc of `D`. -/
def IsDirectedPath (D : Digraph V) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj

/-- Definitional unfolding of `Digraph.IsDirectedPath`. -/
lemma isDirectedPath_def (D : Digraph V) (P : List V) :
    D.IsDirectedPath P = (P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj) := rfl

/-- Characterization of `Digraph.IsDirectedPath`. -/
@[simp, grind =] theorem isDirectedPath_iff {D : Digraph V} {P : List V} :
    D.IsDirectedPath P ↔ P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj := .rfl

/-- A directed path is nonempty. -/
theorem IsDirectedPath.ne_nil {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P) : P ≠ [] :=
  hP.1

/-- A directed path has no duplicate vertices. -/
theorem IsDirectedPath.nodup {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P) : P.Nodup :=
  hP.2.1

/-- Consecutive vertices of a directed path are adjacent in `D`. -/
theorem IsDirectedPath.isChain {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P) :
    P.IsChain D.Adj := hP.2.2

/-- A directed path has positive length. -/
theorem IsDirectedPath.length_pos {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P) :
    0 < P.length := List.length_pos_iff.mpr hP.1

/-- Any singleton vertex list is a directed path in `D`. -/
theorem isDirectedPath_singleton (D : Digraph V) (v : V) : D.IsDirectedPath [v] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩

/-- Directed paths are preserved under spanning subdigraph inclusion. -/
theorem IsDirectedPath.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {P : List V}
    (hP : D₁.IsDirectedPath P) : D₂.IsDirectedPath P :=
  ⟨hP.1, hP.2.1, hP.2.2.imp fun _ _ hadj ↦ hle hadj⟩

/-- Any nonempty prefix `P.take k` (`1 ≤ k`) of a directed path `P` is a directed path. -/
theorem IsDirectedPath.take {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P) {k : ℕ}
    (hk : 1 ≤ k) : D.IsDirectedPath (P.take k) := by
  refine ⟨?_, hP.nodup.sublist (List.take_sublist k P), hP.isChain.take k⟩
  intro hnil
  have hlen : (P.take k).length = 0 := by simp [hnil]
  rw [List.length_take] at hlen; have := hP.length_pos; omega

/-- Any nonempty suffix `P.drop k` (`k < P.length`) of a directed path `P` is a directed path. -/
theorem IsDirectedPath.drop {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P) {k : ℕ}
    (hk : k < P.length) : D.IsDirectedPath (P.drop k) := by
  refine ⟨?_, hP.nodup.sublist (List.drop_sublist k P), hP.isChain.drop k⟩
  intro hnil
  have hlen : (P.drop k).length = 0 := by simp [hnil]
  rw [List.length_drop] at hlen; omega

/-- Mapping a directed path in the induced subdigraph `D.induce S` along `Subtype.val` yields a
directed path in `D`. -/
theorem IsDirectedPath.map_subtypeVal {D : Digraph V} {S : Set V} {P : List S}
    (hP : (D.induce S).IsDirectedPath P) : D.IsDirectedPath (P.map Subtype.val) := by
  refine ⟨fun h ↦ hP.ne_nil (List.map_eq_nil_iff.mp h), hP.nodup.map Subtype.val_injective, ?_⟩
  rw [List.isChain_map]
  exact hP.isChain.imp fun _ _ h ↦ induce_adj.mp h

/-- A list `P : List V` is a directed path from `u` to `v` in `D` if it is a directed path whose
first vertex is `u` and whose last vertex is `v`. -/
def IsDirectedPathFromTo (D : Digraph V) (P : List V) (u v : V) : Prop :=
  D.IsDirectedPath P ∧ P.head? = some u ∧ P.getLast? = some v

/-- Definitional unfolding of `Digraph.IsDirectedPathFromTo`. -/
lemma isDirectedPathFromTo_def (D : Digraph V) (P : List V) (u v : V) :
    D.IsDirectedPathFromTo P u v =
      (D.IsDirectedPath P ∧ P.head? = some u ∧ P.getLast? = some v) := rfl

/-- Characterization of `Digraph.IsDirectedPathFromTo`. -/
@[simp, grind =] theorem isDirectedPathFromTo_iff {D : Digraph V} {P : List V} {u v : V} :
    D.IsDirectedPathFromTo P u v ↔
      D.IsDirectedPath P ∧ P.head? = some u ∧ P.getLast? = some v := .rfl

/-- Extract `D.IsDirectedPath P` from `D.IsDirectedPathFromTo P u v`. -/
theorem IsDirectedPathFromTo.isDirectedPath {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : D.IsDirectedPath P := hP.1

/-- Extract `P.head? = some u` from `D.IsDirectedPathFromTo P u v`. -/
theorem IsDirectedPathFromTo.head?_eq {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : P.head? = some u := hP.2.1

/-- Extract `P.getLast? = some v` from `D.IsDirectedPathFromTo P u v`. -/
theorem IsDirectedPathFromTo.getLast?_eq {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : P.getLast? = some v := hP.2.2

/-- Endpoint-constrained directed paths are preserved under spanning subdigraph inclusion. -/
theorem IsDirectedPathFromTo.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {P : List V} {u v : V}
    (hP : D₁.IsDirectedPathFromTo P u v) : D₂.IsDirectedPathFromTo P u v :=
  ⟨hP.1.mono hle, hP.2.1, hP.2.2⟩

/-- Mapping a directed path from `u` to `v` in `D.induce S` along `Subtype.val` yields a directed
path from `u.1` to `v.1` in `D`. -/
theorem IsDirectedPathFromTo.map_subtypeVal {D : Digraph V} {S : Set V} {P : List S} {u v : S}
    (hP : (D.induce S).IsDirectedPathFromTo P u v) :
    D.IsDirectedPathFromTo (P.map Subtype.val) u.val v.val :=
  ⟨hP.1.map_subtypeVal, by rw [List.head?_map, hP.2.1]; rfl,
    by rw [List.getLast?_map, hP.2.2]; rfl⟩

/-- Concatenating a directed path `P` from `u` to `v` with the tail of a directed path `Q` from
`v` to `w`, when `P` and `Q.tail` are disjoint, yields a directed path from `u` to `w`. -/
theorem IsDirectedPathFromTo.append_tail {D : Digraph V} {P Q : List V} {u v w : V}
    (hP : D.IsDirectedPathFromTo P u v) (hQ : D.IsDirectedPathFromTo Q v w)
    (hdisj : List.Disjoint P Q.tail) :
    D.IsDirectedPathFromTo (P ++ Q.tail) u w := by
  cases Q with
  | nil => exact absurd rfl hQ.1.ne_nil
  | cons q₀ qt =>
    have hq₀ : q₀ = v := by simpa using hQ.2.1
    subst q₀
    cases qt with
    | nil =>
      have hw : w = v := (by simpa using hQ.2.2 : v = w).symm
      subst w; simpa using hP
    | cons q₁ qt' =>
      simp only [List.tail_cons] at hdisj ⊢
      have hchain_q : D.Adj v q₁ ∧ (q₁ :: qt').IsChain D.Adj := by
        simpa [List.isChain_cons_cons] using hQ.1.isChain
      have hne : P ++ (q₁ :: qt') ≠ [] := by simp
      have hnodup : (P ++ (q₁ :: qt')).Nodup :=
        List.nodup_append.mpr ⟨hP.1.nodup, hQ.1.nodup.of_cons, List.disjoint_iff_ne.mp hdisj⟩
      have hchain : (P ++ (q₁ :: qt')).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hP.1.isChain, hchain_q.2, fun x hx y hy ↦ ?_⟩
        have hx' : v = x := by simpa [hP.2.2] using hx
        have hy' : q₁ = y := by simpa using hy
        rw [← hx', ← hy']; exact hchain_q.1
      refine ⟨⟨hne, hnodup, hchain⟩,
        by rw [List.head?_append_of_ne_nil _ hP.1.ne_nil, hP.2.1], ?_⟩
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simpa [List.getLast?_cons_cons] using hQ.2.2

/-- The interior vertices of a vertex list `P`, obtained by removing its first and last entries. -/
def pathInterior (P : List V) : List V := P.tail.dropLast

/-- Definitional unfolding of `Digraph.pathInterior`. -/
lemma pathInterior_def (P : List V) : pathInterior P = P.tail.dropLast := rfl

/-- The empty list has empty path interior. -/
@[simp] theorem pathInterior_nil : pathInterior ([] : List V) = [] := rfl

/-- A singleton path has empty interior. -/
@[simp] theorem pathInterior_singleton (v : V) : pathInterior [v] = [] := rfl

/-- A two-vertex path has empty interior. -/
@[simp] theorem pathInterior_pair (u v : V) : pathInterior [u, v] = [] := rfl

/-- Every vertex in `pathInterior P` belongs to `P`. -/
theorem pathInterior_subset (P : List V) : pathInterior P ⊆ P := fun _ hw ↦
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)

/-- For a duplicate-free list `P` with first vertex `u` and last vertex `v`, a vertex lies in
`pathInterior P` if and only if it belongs to `P` and differs from both `u` and `v`. -/
theorem mem_pathInterior_iff {P : List V} (hnd : P.Nodup) {u v : V} (hu : P.head? = some u)
    (hv : P.getLast? = some v) {w : V} :
    w ∈ pathInterior P ↔ w ∈ P ∧ w ≠ u ∧ w ≠ v := by
  cases P with
  | nil => simp at hu
  | cons x xs =>
    have hx : x = u := by simpa using hu
    subst x
    cases xs with
    | nil =>
      have hv' : v = u := (by simpa using hv : u = v).symm
      subst v; simp [pathInterior]
    | cons y ys =>
      have hlast : (y :: ys).getLast (List.cons_ne_nil _ _) = v := by
        simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast] using hv
      have hsplit : (y :: ys).dropLast ++ [v] = y :: ys := by
        rw [← hlast]; exact List.dropLast_append_getLast (List.cons_ne_nil _ _)
      have hnd_u : u ∉ y :: ys := (List.nodup_cons.mp hnd).1
      have hnd_tail : ((y :: ys).dropLast ++ [v]).Nodup := hsplit.symm ▸ hnd.of_cons
      have hv_not : v ∉ (y :: ys).dropLast := fun h ↦
        (List.nodup_append.mp hnd_tail).2.2 v h v (List.mem_singleton_self v) rfl
      refine ⟨fun hw ↦ ⟨List.mem_cons_of_mem u (List.mem_of_mem_dropLast hw),
        fun h ↦ hnd_u (h ▸ List.mem_of_mem_dropLast hw), fun h ↦ hv_not (h ▸ hw)⟩, ?_⟩
      rintro ⟨hw, hwu, hwv⟩
      have hw_tail : w ∈ y :: ys := (List.mem_cons.mp hw).resolve_left hwu
      rw [← hsplit, List.mem_append, List.mem_singleton] at hw_tail
      exact hw_tail.resolve_right hwv

/-- The initial vertex of a directed path does not lie in its interior. -/
theorem IsDirectedPath.head_notMem_pathInterior {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {u : V} (hu : P.head? = some u) : u ∉ pathInterior P := fun hw ↦
  ((mem_pathInterior_iff hP.nodup hu (List.getLast?_eq_some_getLast hP.ne_nil)).mp hw).2.1 rfl

/-- The terminal vertex of a directed path does not lie in its interior. -/
theorem IsDirectedPath.getLast_notMem_pathInterior {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {v : V} (hv : P.getLast? = some v) : v ∉ pathInterior P := fun hw ↦
  ((mem_pathInterior_iff hP.nodup (List.head?_eq_some_head hP.ne_nil) hv).mp hw).2.2 rfl

/-- Every directed path `P` of length at least `k ≥ 1` contains a directed subpath `Q` of length
exactly `k` that retains a given vertex `v` whenever `v ∈ P`. -/
theorem IsDirectedPath.exists_subpath_length_mem {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) (v : V) {k : ℕ} (hk1 : 1 ≤ k) (hklen : k ≤ P.length) :
    ∃ Q : List V, D.IsDirectedPath Q ∧ Q.length = k ∧ (∀ w ∈ Q, w ∈ P) ∧ (v ∈ P → v ∈ Q) := by
  by_cases hv : v ∈ P
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    let s : ℕ := i + 1 - k
    let Q : List V := (P.drop s).take k
    have hQlen : Q.length = k := by simp only [Q, List.length_take, List.length_drop]; omega
    refine ⟨Q, (hP.drop (by omega : s < P.length)).take hk1, hQlen,
      fun w hw ↦ List.mem_of_mem_drop (List.mem_of_mem_take hw), fun _ ↦ ?_⟩
    have hidx : i - s < Q.length := by omega
    have hget : Q[i - s]'hidx = P[i]'hi := by
      simp only [Q, List.getElem_take, List.getElem_drop]; congr 1; omega
    exact hget ▸ List.getElem_mem hidx
  · exact ⟨P.take k, hP.take hk1, by rw [List.length_take, Nat.min_eq_left hklen],
      fun w hw ↦ List.mem_of_mem_take hw, fun h ↦ (hv h).elim⟩

/-- Truncating a family of pairwise vertex-disjoint directed paths to any target total vertex count
`target ≤ (Ps.map List.length).sum`, without increasing the number of paths and preserving a
designated vertex `v` whenever `v ∈ Ps.flatten` and `1 ≤ target`. -/
theorem exists_truncated_paths_sum_length {D : Digraph V} {Ps : List (List V)}
    (hPs : ∀ P ∈ Ps, D.IsDirectedPath P) (hdisj : Ps.Pairwise List.Disjoint) (v : V)
    {target : ℕ} (htarget : target ≤ (Ps.map List.length).sum) :
    ∃ Qs : List (List V),
      Qs.length ≤ Ps.length ∧
      (∀ Q ∈ Qs, D.IsDirectedPath Q) ∧
      Qs.Pairwise List.Disjoint ∧
      (Qs.map List.length).sum = target ∧
      (∀ w ∈ Qs.flatten, w ∈ Ps.flatten) ∧
      (v ∈ Ps.flatten → 1 ≤ target → v ∈ Qs.flatten) := by
  induction Ps generalizing target with
  | nil =>
    have ht0 : target = 0 := by simpa using htarget
    subst ht0
    exact ⟨[], le_rfl, (fun _ h ↦ nomatch h), List.Pairwise.nil, rfl, (fun _ h ↦ h),
      fun _ h ↦ by omega⟩
  | cons P rest ih =>
    by_cases ht0 : target = 0
    · subst ht0
      exact ⟨[], Nat.zero_le _, (fun _ h ↦ nomatch h), List.Pairwise.nil, rfl,
        (fun _ h ↦ nomatch h), fun _ h ↦ by omega⟩
    have ht1 : 1 ≤ target := Nat.pos_of_ne_zero ht0
    have hP : D.IsDirectedPath P := hPs P (List.mem_cons_self ..)
    have hrest : ∀ R ∈ rest, D.IsDirectedPath R := fun R hR ↦ hPs R (List.mem_cons_of_mem _ hR)
    have hPR : ∀ R ∈ rest, List.Disjoint P R := (List.pairwise_cons.mp hdisj).1
    have hdisj_rest : rest.Pairwise List.Disjoint := (List.pairwise_cons.mp hdisj).2
    have htarget' : target ≤ P.length + (rest.map List.length).sum := by simpa using htarget
    by_cases hvP : v ∈ P
    · let k : ℕ := min target P.length
      obtain ⟨Q, hQ, hQlen, hQsub, hQv⟩ :=
        hP.exists_subpath_length_mem v (Nat.le_min.mpr ⟨ht1, hP.length_pos⟩) (Nat.min_le_right _ _)
      obtain ⟨Qs', hQs'_len, hQs'_path, hQs'_disj, hQs'_sum, hQs'_sub, _⟩ :=
        ih hrest hdisj_rest (target := target - k) (by omega)
      refine ⟨Q :: Qs', by simpa using hQs'_len,
        fun R hR ↦ (List.mem_cons.mp hR).elim (fun h ↦ h ▸ hQ) (hQs'_path R),
        List.pairwise_cons.mpr ⟨fun R hR w hwQ hwR ↦ ?_, hQs'_disj⟩,
        by simp only [List.map_cons, List.sum_cons, hQlen, hQs'_sum]; omega,
        fun w hw ↦ by
          simp only [List.flatten_cons, List.mem_append] at hw ⊢
          exact hw.imp (hQsub w) (hQs'_sub w),
        fun _ _ ↦ by simp only [List.flatten_cons, List.mem_append]; exact .inl (hQv hvP)⟩
      obtain ⟨R₀, hR₀, hwR₀⟩ :=
        List.mem_flatten.mp (hQs'_sub w (List.mem_flatten.mpr ⟨R, hR, hwR⟩))
      exact hPR R₀ hR₀ (hQsub w hwQ) hwR₀
    · by_cases hle : target ≤ (rest.map List.length).sum
      · obtain ⟨Qs, hQs_len, hQs_path, hQs_disj, hQs_sum, hQs_sub, hQsv⟩ :=
          ih hrest hdisj_rest hle
        refine ⟨Qs, hQs_len.trans (Nat.le_succ _), hQs_path, hQs_disj, hQs_sum,
          fun w hw ↦ by simp only [List.flatten_cons, List.mem_append]; exact .inr (hQs_sub w hw),
          fun hvflat ht ↦ ?_⟩
        simp only [List.flatten_cons, List.mem_append] at hvflat
        exact hQsv (hvflat.resolve_left hvP) ht
      · let rem : ℕ := (rest.map List.length).sum
        obtain ⟨Q, hQ, hQlen, hQsub, _⟩ :=
          hP.exists_subpath_length_mem v (k := target - rem) (by omega) (by omega)
        refine ⟨Q :: rest, le_rfl,
          fun R hR ↦ (List.mem_cons.mp hR).elim (fun h ↦ h ▸ hQ) (hrest R),
          List.pairwise_cons.mpr ⟨fun R hR w hwQ hwR ↦ hPR R hR (hQsub w hwQ) hwR, hdisj_rest⟩,
          by simp only [List.map_cons, List.sum_cons, hQlen]; omega,
          fun w hw ↦ by
            simp only [List.flatten_cons, List.mem_append] at hw ⊢
            exact hw.imp (hQsub w) id,
          fun hvflat _ ↦ by
            simp only [List.flatten_cons, List.mem_append] at hvflat ⊢
            exact .inr (hvflat.resolve_left hvP)⟩

end DirectedPath

/-! ### Section 2: Directed Cycles, Cycle Subpaths, and Subpath Replacement -/

section DirectedCycle
variable {V : Type*}

/-- A list `C : List V` is a directed cycle in `D` if it is nonempty, duplicate-free, chained by
`D.Adj`, and has a closing arc from its last vertex back to its first vertex. -/
def IsDirectedCycle (D : Digraph V) (C : List V) : Prop :=
  ∃ h : C ≠ [], C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h)

/-- Definitional unfolding of `Digraph.IsDirectedCycle`. -/
lemma isDirectedCycle_def (D : Digraph V) (C : List V) :
    D.IsDirectedCycle C =
      ∃ h : C ≠ [], C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h) := rfl

/-- Characterization of `Digraph.IsDirectedCycle`. -/
@[simp, grind =] theorem isDirectedCycle_iff {D : Digraph V} {C : List V} :
    D.IsDirectedCycle C ↔
      ∃ h : C ≠ [], C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h) := .rfl

/-- A directed cycle is nonempty. -/
theorem IsDirectedCycle.ne_nil {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    C ≠ [] := hC.1

/-- A directed cycle has no duplicate vertices. -/
theorem IsDirectedCycle.nodup {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    C.Nodup := hC.2.1

/-- Consecutive vertices of a directed cycle are adjacent in `D`. -/
theorem IsDirectedCycle.isChain {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    C.IsChain D.Adj := hC.2.2.1

/-- A directed cycle has a closing arc from its last vertex to its first vertex. -/
theorem IsDirectedCycle.adj_getLast_head {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    D.Adj (C.getLast hC.ne_nil) (C.head hC.ne_nil) := hC.2.2.2

/-- Every directed cycle in a loopless digraph has length at least `2`. -/
theorem IsDirectedCycle.two_le_length_of_isLoopless {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (hloop : D.IsLoopless) : 2 ≤ C.length := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a t =>
    cases t with
    | nil => exact (hloop a hC.adj_getLast_head).elim
    | cons b t' => simp

/-- Every directed cycle is, in particular, a directed path. -/
theorem IsDirectedCycle.isDirectedPath {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    D.IsDirectedPath C := ⟨hC.ne_nil, hC.nodup, hC.isChain⟩

/-- Directed cycles are preserved under spanning subdigraph inclusion. -/
theorem IsDirectedCycle.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {C : List V}
    (hC : D₁.IsDirectedCycle C) : D₂.IsDirectedCycle C :=
  ⟨hC.ne_nil, hC.nodup, hC.isChain.imp fun _ _ hadj ↦ hle hadj, hle hC.adj_getLast_head⟩

private lemma IsDirectedCycle.rotate_one {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : D.IsDirectedCycle (C.rotate 1) := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a t =>
    cases t with
    | nil => simpa using hC
    | cons b t' =>
      have hrot : (a :: b :: t').rotate 1 = (b :: t') ++ [a] := by simp [List.rotate_cons_succ]
      rw [hrot]
      have hne : (b :: t') ++ [a] ≠ [] := by simp
      have hnd : ((b :: t') ++ [a]).Nodup := by
        rw [← hrot]; exact List.nodup_rotate.mpr hC.nodup
      have hchain_ab : D.Adj a b ∧ (b :: t').IsChain D.Adj := by
        simpa [List.isChain_cons_cons] using hC.isChain
      have hchain : ((b :: t') ++ [a]).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hchain_ab.2, List.isChain_singleton a, fun x hx y hy ↦ ?_⟩
        have hy' : a = y := by simpa using hy
        have hx' : (b :: t').getLast (List.cons_ne_nil _ _) = x := by
          simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil b t')] using hx
        rw [← hx', ← hy']
        simpa [List.getLast_cons (List.cons_ne_nil b t')] using hC.adj_getLast_head
      refine ⟨hne, hnd, hchain, ?_⟩
      rw [List.getLast_append_singleton (b :: t')]; exact hchain_ab.1

/-- Cyclic rotation preserves directed cycles. -/
theorem IsDirectedCycle.rotate {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) (k : ℕ) :
    D.IsDirectedCycle (C.rotate k) := by
  induction k with
  | zero => simpa using hC
  | succ k ih => rw [← List.rotate_rotate]; exact ih.rotate_one

/-- Any list rotation-equivalent to a directed cycle is itself a directed cycle. -/
theorem IsDirectedCycle.of_isRotated {D : Digraph V} {C C' : List V} (hC : D.IsDirectedCycle C)
    (hrot : C ~r C') : D.IsDirectedCycle C' := by obtain ⟨k, rfl⟩ := hrot; exact hC.rotate k

/-- Mapping a directed cycle in `D.induce S` along `Subtype.val` yields a directed cycle in `D`. -/
theorem IsDirectedCycle.map_subtypeVal {D : Digraph V} {S : Set V} {C : List S}
    (hC : (D.induce S).IsDirectedCycle C) : D.IsDirectedCycle (C.map Subtype.val) := by
  have hpath := hC.isDirectedPath.map_subtypeVal
  refine ⟨hpath.ne_nil, hpath.nodup, hpath.isChain, ?_⟩
  rw [List.getLast_map, List.head_map]; exact induce_adj.mp hC.adj_getLast_head

/-- A directed cycle whose length equals `Fintype.card V` yields a directed Hamilton cycle. -/
theorem IsDirectedCycle.hasDirectedHamiltonCycle_of_length_eq_card [Fintype V] {D : Digraph V}
    {C : List V} (hC : D.IsDirectedCycle C) (hlen : C.length = Fintype.card V) :
    D.HasDirectedHamiltonCycle := by
  have hpos : 0 < Fintype.card V := hlen ▸ hC.isDirectedPath.length_pos
  have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
  let f : ZMod (Fintype.card V) → V := fun t ↦ C[t.val]'(hlen.symm ▸ ZMod.val_lt t)
  have hfinj : Function.Injective f := fun t₁ t₂ hEq ↦ by
    have hidx : (⟨t₁.val, hlen.symm ▸ ZMod.val_lt t₁⟩ : Fin C.length) =
        ⟨t₂.val, hlen.symm ▸ ZMod.val_lt t₂⟩ :=
      (List.nodup_iff_injective_getElem.mp hC.nodup) hEq
    exact ZMod.val_injective _ (Fin.mk.inj hidx)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, ZMod.card (Fintype.card V)⟩
  refine hasDirectedHamiltonCycle_iff.mpr ⟨Equiv.ofBijective f hfbij, fun t ↦ ?_⟩
  change D.Adj (C[t.val]'(hlen.symm ▸ ZMod.val_lt t))
    (C[(t + 1).val]'(hlen.symm ▸ ZMod.val_lt (t + 1)))
  have htlt : t.val < Fintype.card V := ZMod.val_lt t
  by_cases hlast : t.val + 1 < Fintype.card V
  · have hval : (t + 1).val = t.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt hlast]
    simpa [hval] using List.isChain_iff_getElem.mp hC.isChain t.val (by omega)
  · have hteq : t.val = C.length - 1 := by omega
    have hval : (t + 1).val = 0 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
        show t.val + 1 = Fintype.card V by omega, Nat.mod_self]
    have hgetLast : C[t.val]'(hlen.symm ▸ htlt) = C.getLast hC.ne_nil := by
      rw [List.getLast_eq_getElem]; congr 1
    have hhead : C[(t + 1).val]'(hlen.symm ▸ ZMod.val_lt (t + 1)) = C.head hC.ne_nil := by
      rw [List.head_eq_getElem_zero]; congr 1
    rw [hgetLast, hhead]; exact hC.adj_getLast_head

/-- A finite digraph has a directed Hamilton cycle if and only if it contains a directed cycle of
length `Fintype.card V`. -/
theorem exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle [Fintype V]
    {D : Digraph V} :
    (∃ C : List V, D.IsDirectedCycle C ∧ C.length = Fintype.card V) ↔
      D.HasDirectedHamiltonCycle := by
  refine ⟨fun ⟨_, hC, hlen⟩ ↦ hC.hasDirectedHamiltonCycle_of_length_eq_card hlen, fun hham ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hasDirectedHamiltonCycle_iff.mp hham
  have hpos : 0 < Fintype.card V := by
    by_contra h
    have hfin : Finite (ZMod (Fintype.card V)) := Finite.of_equiv V ψ.symm
    rw [show Fintype.card V = 0 by omega] at hfin
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) hfin
  have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
  let C : List V := (List.range (Fintype.card V)).map fun (i : ℕ) ↦ ψ (i : ZMod (Fintype.card V))
  have hClen : C.length = Fintype.card V := by simp [C]
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCnd : C.Nodup := by
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hEq ↦ ?_
    rw [List.mem_range] at hi hj
    have := congrArg ZMod.val (ψ.injective hEq)
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  have hCchain : C.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [C, List.getElem_map, List.getElem_range, Nat.cast_succ]
    exact hψ (i : ZMod (Fintype.card V))
  have hCclose : D.Adj (C.getLast hCne) (C.head hCne) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [C, List.getElem_map, List.getElem_range, hClen, Nat.cast_zero]
    have hadd : ((Fintype.card V - 1 : ℕ) : ZMod (Fintype.card V)) + 1 = 0 := by
      rw [← Nat.cast_succ, show (Fintype.card V - 1).succ = Fintype.card V by omega,
        ZMod.natCast_self]
    simpa [hadd] using hψ ((Fintype.card V - 1 : ℕ) : ZMod (Fintype.card V))
  exact ⟨C, ⟨hCne, hCnd, hCchain, hCclose⟩, hClen⟩

/-- A list `P` is a cyclic subpath of `C` if `P` is a prefix of some cyclic rotation of `C`. -/
def IsCycleSubpath (C P : List V) : Prop :=
  ∃ C', C ~r C' ∧ P <+: C'

/-- Definitional unfolding of `Digraph.IsCycleSubpath`. -/
lemma isCycleSubpath_def (C P : List V) : IsCycleSubpath C P = ∃ C', C ~r C' ∧ P <+: C' := rfl

/-- Characterization of `Digraph.IsCycleSubpath`. -/
@[simp, grind =] theorem isCycleSubpath_iff {C P : List V} :
    IsCycleSubpath C P ↔ ∃ C', C ~r C' ∧ P <+: C' := .rfl

/-- Every list is a cyclic subpath of itself. -/
theorem isCycleSubpath_self (C : List V) : IsCycleSubpath C C :=
  ⟨C, .refl C, List.prefix_refl C⟩

/-- Every vertex of a cyclic subpath of `C` belongs to `C`. -/
theorem IsCycleSubpath.subset {C P : List V} (h : IsCycleSubpath C P) : P ⊆ C := by
  obtain ⟨C', hrot, hpref⟩ := h
  exact fun _ hw ↦ hrot.mem_iff.mpr (hpref.subset hw)

/-- Cyclic subpath membership is invariant under rotating the ambient cycle. -/
theorem IsCycleSubpath.of_isRotated {C C' P : List V} (hrot : C ~r C')
    (h : IsCycleSubpath C P) : IsCycleSubpath C' P := by
  obtain ⟨C'', hrot', hpref⟩ := h; exact ⟨C'', hrot.symm.trans hrot', hpref⟩

/-- Every nonempty cyclic subpath of a directed cycle is a directed path. -/
theorem IsCycleSubpath.isDirectedPath {D : Digraph V} {C P : List V} (hC : D.IsDirectedCycle C)
    (hP : IsCycleSubpath C P) (hne : P ≠ []) : D.IsDirectedPath P := by
  obtain ⟨C', hrot, ⟨S, rfl⟩⟩ := hP
  have htake : (P ++ S).take P.length = P := by simp
  rw [← htake]; exact (hC.of_isRotated hrot).isDirectedPath.take (List.length_pos_iff.mpr hne)

private lemma prefix_of_prefix_append_disjoint {P L R M : List V} (hpref : P <+: L ++ R ++ M)
    (hdisj : List.Disjoint P R) (hRne : R ≠ []) : P <+: L := by
  obtain ⟨T, hT⟩ := hpref
  have hlen : P.length ≤ L.length := by
    by_contra hgt
    have hlt : L.length < P.length := by omega
    have hRpos : 0 < R.length := List.length_pos_iff.mpr hRne
    have hopt : (P ++ T)[L.length]? = some (P[L.length]'hlt) := by
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    rw [hT, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left hRpos, List.getElem?_eq_getElem hRpos] at hopt
    exact hdisj (List.getElem_mem hlt) (Option.some.inj hopt ▸ List.getElem_mem hRpos)
  have htakeP : L.take P.length = P := by
    have h1 : (L ++ R ++ M).take P.length = P := by rw [← hT]; simp
    rwa [List.append_assoc, List.take_append_of_le_length hlen] at h1
  refine ⟨L.drop P.length, ?_⟩
  nth_rw 1 [← htakeP]; exact List.take_append_drop P.length L

private lemma exists_infix_of_isCycleSubpath_append_disjoint {R S P : List V} (hRne : R ≠ [])
    (hPne : P ≠ []) (hsub : IsCycleSubpath (R ++ S) P) (hdisj : List.Disjoint P R) :
    ∃ A B : List V, S = A ++ P ++ B := by
  obtain ⟨C₂, hrot, hpref⟩ := hsub
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp hrot
  set X : List V := (R ++ S).take n
  set Y : List V := (R ++ S).drop n
  have hXY : R ++ S = X ++ Y := (List.take_append_drop n (R ++ S)).symm
  rw [List.rotate_eq_drop_append_take hn] at hpref
  change P <+: Y ++ X at hpref
  by_cases hXR : X.length ≤ R.length
  · have hXpref : X <+: R := by
      have h1 : R.take X.length = X := by
        simpa [List.take_append_of_le_length hXR] using congrArg (List.take X.length) hXY
      refine ⟨R.drop X.length, ?_⟩; nth_rw 1 [← h1]; exact List.take_append_drop X.length R
    obtain ⟨R₂, hR₂⟩ := hXpref
    have hYeq : Y = R₂ ++ S :=
      List.append_cancel_left (by rw [← hXY, ← hR₂, List.append_assoc] : X ++ Y = X ++ (R₂ ++ S))
    cases R₂ with
    | nil =>
      have hXeq : X = R := by simpa using hR₂
      have hYeq' : Y = S := by simpa using hYeq
      rw [hXeq, hYeq'] at hpref
      obtain ⟨B, hB⟩ :=
        prefix_of_prefix_append_disjoint (M := []) (by simpa using hpref) hdisj hRne
      exact ⟨[], B, by simpa using hB.symm⟩
    | cons r₀ rrest =>
      obtain ⟨T, hT⟩ := hpref
      have h0 : 0 < P.length := List.length_pos_iff.mpr hPne
      have hopt : (P ++ T)[0]? = some (P[0]'h0) := by
        rw [List.getElem?_append_left h0, List.getElem?_eq_getElem h0]
      rw [hT, hYeq] at hopt
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hopt
      have hr₀R : r₀ ∈ R := by rw [← hR₂]; simp
      exact (hdisj (List.getElem_mem h0) (hopt ▸ hr₀R)).elim
  · have hRX : R.length ≤ X.length := by omega
    have hRpref : R <+: X := by
      have h1 : X.take R.length = R := by
        simpa [List.take_append_of_le_length hRX] using congrArg (List.take R.length) hXY.symm
      refine ⟨X.drop R.length, ?_⟩; nth_rw 1 [← h1]; exact List.take_append_drop R.length X
    obtain ⟨A, hA⟩ := hRpref
    have hSeq : S = A ++ Y :=
      List.append_cancel_left (by rw [hXY, ← hA, List.append_assoc] : R ++ S = R ++ (A ++ Y))
    rw [← hA, ← List.append_assoc] at hpref
    obtain ⟨B, hB⟩ := prefix_of_prefix_append_disjoint hpref hdisj hRne
    exact ⟨A, B, by rw [hSeq, ← hB, List.append_assoc]⟩

/-- Subpath replacement (surgery) in a directed cycle: replacing a cyclic subpath `R` of length
at least `2` from `u` to `v` by a directed path `R'` from `u` to `v` whose interior is disjoint
from `C` yields a directed cycle `C'` containing `R'` as a cyclic subpath, having vertex set
`(C \ pathInterior R) ∪ R'`, and preserving every nonempty cyclic subpath of `C` disjoint
from `R`. -/
theorem IsDirectedCycle.exists_replace_subpath {D : Digraph V} {C R R' : List V} {u v : V}
    (hC : D.IsDirectedCycle C) (hR : IsCycleSubpath C R) (hRlen : 2 ≤ R.length)
    (hRu : R.head? = some u) (hRv : R.getLast? = some v)
    (hR' : D.IsDirectedPathFromTo R' u v) (hdisj : ∀ w ∈ pathInterior R', w ∉ C) :
    ∃ C' : List V,
      D.IsDirectedCycle C' ∧
      IsCycleSubpath C' R' ∧
      (∀ w, w ∈ C' ↔ (w ∈ C ∧ w ∉ pathInterior R) ∨ w ∈ R') ∧
      (∀ P' : List V, P' ≠ [] → IsCycleSubpath C P' → List.Disjoint P' R →
        IsCycleSubpath C' P') := by
  obtain ⟨C₁, hrot₁, ⟨S, hC₁eq⟩⟩ := hR
  have hC₁ : D.IsDirectedCycle (R ++ S) := hC₁eq ▸ hC.of_isRotated hrot₁
  have hRne : R ≠ [] := by intro h; simp [h] at hRlen
  have hRnd : R.Nodup := (List.nodup_append.mp hC₁.nodup).1
  have hSnd : S.Nodup := (List.nodup_append.mp hC₁.nodup).2.1
  have hRSdisj : List.Disjoint R S := List.disjoint_iff_ne.mpr (List.nodup_append.mp hC₁.nodup).2.2
  have huR : u ∈ R := List.mem_of_head? hRu
  have hvR : v ∈ R := List.mem_of_getLast? hRv
  have hR'Sdisj : List.Disjoint R' S := fun w hwR' hwS ↦ by
    have hw_notR : w ∉ R := fun h ↦ hRSdisj h hwS
    have hwint : w ∈ pathInterior R' :=
      (mem_pathInterior_iff hR'.1.nodup hR'.2.1 hR'.2.2).mpr
        ⟨hwR', fun h ↦ hw_notR (h ▸ huR), fun h ↦ hw_notR (h ▸ hvR)⟩
    exact hdisj w hwint (hrot₁.mem_iff.mpr (hC₁eq ▸ List.mem_append_right R hwS))
  have hC'ne : R' ++ S ≠ [] := List.append_ne_nil_of_left_ne_nil hR'.1.ne_nil S
  have hC'nd : (R' ++ S).Nodup :=
    List.nodup_append.mpr ⟨hR'.1.nodup, hSnd, List.disjoint_iff_ne.mp hR'Sdisj⟩
  have hC'cycle : D.IsDirectedCycle (R' ++ S) := by
    cases S with
    | nil =>
      have hRlast : (R ++ []).getLast hC₁.ne_nil = v := by
        simpa [List.getLast?_eq_some_getLast hRne] using hRv
      have hRhead : (R ++ []).head hC₁.ne_nil = u := by
        simpa [List.head?_eq_some_head hRne] using hRu
      have hR'last : (R' ++ []).getLast hC'ne = v := by
        simpa [List.getLast?_eq_some_getLast hR'.1.ne_nil] using hR'.2.2
      have hR'head : (R' ++ []).head hC'ne = u := by
        simpa [List.head?_eq_some_head hR'.1.ne_nil] using hR'.2.1
      refine ⟨hC'ne, hC'nd, by simpa using hR'.1.isChain, ?_⟩
      rw [hR'last, hR'head, ← hRlast, ← hRhead]; exact hC₁.adj_getLast_head
    | cons s₀ st =>
      have hchain_RS := List.isChain_append.mp hC₁.isChain
      have hvs₀ : D.Adj v s₀ := hchain_RS.2.2 v hRv s₀ rfl
      have hC'chain : (R' ++ (s₀ :: st)).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hR'.1.isChain, hchain_RS.2.1, fun x hx y hy ↦ ?_⟩
        have hx' : v = x := by simpa [hR'.2.2] using hx
        have hy' : s₀ = y := by simpa using hy
        rw [← hx', ← hy']; exact hvs₀
      have hlast_eq : (R' ++ (s₀ :: st)).getLast hC'ne = (R ++ (s₀ :: st)).getLast hC₁.ne_nil := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have hhead_R : (R ++ (s₀ :: st)).head hC₁.ne_nil = u := by
        rw [List.head_append_of_ne_nil hRne]; simpa [List.head?_eq_some_head hRne] using hRu
      have hhead_R' : (R' ++ (s₀ :: st)).head hC'ne = u := by
        rw [List.head_append_of_ne_nil hR'.1.ne_nil]
        simpa [List.head?_eq_some_head hR'.1.ne_nil] using hR'.2.1
      refine ⟨hC'ne, hC'nd, hC'chain, ?_⟩
      rw [hlast_eq, hhead_R', ← hhead_R]; exact hC₁.adj_getLast_head
  refine ⟨R' ++ S, hC'cycle, ⟨R' ++ S, .refl _, List.prefix_append R' S⟩, ?_, ?_⟩
  · intro w
    have hmemC : w ∈ C ↔ w ∈ R ∨ w ∈ S := by rw [hrot₁.mem_iff, ← hC₁eq, List.mem_append]
    rw [List.mem_append, hmemC]
    constructor
    · rintro (hwR' | hwS)
      · exact .inr hwR'
      · exact .inl ⟨.inr hwS, fun hwint ↦ hRSdisj (pathInterior_subset R hwint) hwS⟩
    · rintro (⟨hwR | hwS, hw_notint⟩ | hwR')
      · by_cases hwu : w = u
        · exact .inl (hwu ▸ List.mem_of_head? hR'.2.1)
        · by_cases hwv : w = v
          · exact .inl (hwv ▸ List.mem_of_getLast? hR'.2.2)
          · exact (hw_notint ((mem_pathInterior_iff hRnd hRu hRv).mpr ⟨hwR, hwu, hwv⟩)).elim
      · exact .inr hwS
      · exact .inl hwR'
  · intro P' hP'ne hP'sub hP'disj
    have hP'sub₁ : IsCycleSubpath (R ++ S) P' := hC₁eq ▸ hP'sub.of_isRotated hrot₁
    obtain ⟨A, B, hSeq⟩ :=
      exists_infix_of_isCycleSubpath_append_disjoint hRne hP'ne hP'sub₁ hP'disj
    refine ⟨P' ++ (B ++ R' ++ A), ?_, List.prefix_append P' _⟩
    have hrotA : (R' ++ A) ++ (P' ++ B) ~r (P' ++ B) ++ (R' ++ A) := List.isRotated_append
    simpa [hSeq, List.append_assoc] using hrotA

end DirectedCycle

/-! ### Section 3: Directed 1-Factors and Permutation Cycle Decompositions -/

section OneFactor
variable {V : Type*}

/-- A permutation `σ : Equiv.Perm V` is a directed 1-factor (spanning collection of vertex-disjoint
directed cycles) of `D` if `(v, σ v)` is an arc of `D` for every vertex `v : V`. -/
def IsOneFactor (D : Digraph V) (σ : Equiv.Perm V) : Prop :=
  ∀ v : V, D.Adj v (σ v)

/-- Definitional unfolding of `Digraph.IsOneFactor`. -/
lemma isOneFactor_def (D : Digraph V) (σ : Equiv.Perm V) :
    D.IsOneFactor σ = ∀ v : V, D.Adj v (σ v) := rfl

/-- Characterization of `Digraph.IsOneFactor`. -/
@[simp, grind =] theorem isOneFactor_iff {D : Digraph V} {σ : Equiv.Perm V} :
    D.IsOneFactor σ ↔ ∀ v : V, D.Adj v (σ v) := .rfl

/-- Directed 1-factors are preserved under spanning subdigraph inclusion. -/
theorem IsOneFactor.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {σ : Equiv.Perm V}
    (hσ : D₁.IsOneFactor σ) : D₂.IsOneFactor σ := fun v ↦ hle (hσ v)

/-- Inverting a directed 1-factor of `D` yields a directed 1-factor of the converse `D.reverse`. -/
theorem IsOneFactor.reverse {D : Digraph V} {σ : Equiv.Perm V} (hσ : D.IsOneFactor σ) :
    D.reverse.IsOneFactor σ⁻¹ := fun v ↦ by simpa [Digraph.reverse_adj] using hσ (σ⁻¹ v)

/-- In a loopless digraph, no directed 1-factor fixes any vertex. -/
theorem IsOneFactor.ne_self_of_isLoopless {D : Digraph V} {σ : Equiv.Perm V}
    (hσ : D.IsOneFactor σ) (hloop : D.IsLoopless) (v : V) : σ v ≠ v := fun h ↦ by
  have := hσ v; rw [h] at this; exact hloop v this

/-- **Hall's criterion for directed 1-factors**: a finite digraph `D` admits a directed 1-factor
if and only if every vertex subset `S` has at least `#S` out-neighbors in `D`. -/
theorem exists_isOneFactor_iff_hall [Finite V] (D : Digraph V) :
    (∃ σ : Equiv.Perm V, D.IsOneFactor σ) ↔
      ∀ S : Finset V, #S ≤ (Set.toFinite {w : V | ∃ v ∈ S, D.Adj v w}).toFinset.card := by
  cases nonempty_fintype V
  classical
  refine (Equiv.Perm.all_card_le_filter_card_iff_exists D.Adj).symm.trans (forall_congr' fun S ↦ ?_)
  have hset : (Finset.univ.filter fun w : V ↦ ∃ v ∈ S, D.Adj v w) =
      (Set.toFinite {w : V | ∃ v ∈ S, D.Adj v w}).toFinset := by ext w; simp
  rw [hset]

/-- The cycle list `[v, σ v, σ^[2] v, ..., σ^[p - 1] v]` of length `Function.minimalPeriod σ v`
generated by iterating a permutation `σ` from `v`. -/
noncomputable def permCycleList (σ : Equiv.Perm V) (v : V) : List V :=
  (List.range (Function.minimalPeriod σ v)).map fun i ↦ (σ^[i]) v

/-- Definitional unfolding of `Digraph.permCycleList`. -/
lemma permCycleList_def (σ : Equiv.Perm V) (v : V) :
    permCycleList σ v = (List.range (Function.minimalPeriod σ v)).map fun i ↦ (σ^[i]) v := rfl

/-- The length of `permCycleList σ v` equals `Function.minimalPeriod σ v`. -/
@[simp, grind =] theorem permCycleList_length (σ : Equiv.Perm V) (v : V) :
    (permCycleList σ v).length = Function.minimalPeriod σ v := by simp [permCycleList]

private lemma mem_periodicPts_perm [Finite V] (σ : Equiv.Perm V) (v : V) :
    v ∈ Function.periodicPts σ := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl

/-- The cycle list `permCycleList σ v` has no duplicate vertices. -/
theorem permCycleList_nodup (σ : Equiv.Perm V) (v : V) :
    (permCycleList σ v).Nodup := by
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hEq ↦ ?_
  rw [List.mem_range] at hi hj; exact Function.iterate_injOn_Iio_minimalPeriod hi hj hEq

/-- On a finite type, `w` belongs to `permCycleList σ v` if and only if `σ.SameCycle v w`. -/
theorem mem_permCycleList_iff_sameCycle [Finite V] (σ : Equiv.Perm V) (v w : V) :
    w ∈ permCycleList σ v ↔ σ.SameCycle v w := by
  constructor
  · intro hw
    simp only [permCycleList, List.mem_map, List.mem_range] at hw
    obtain ⟨i, _, rfl⟩ := hw
    exact ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · intro hsc
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hp : 0 < Function.minimalPeriod σ v :=
      Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ v)
    simp only [permCycleList, List.mem_map, List.mem_range]
    refine ⟨n % Function.minimalPeriod σ v, Nat.mod_lt n hp, ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hn]

/-- For a directed 1-factor `σ` on a finite type, every cycle list `permCycleList σ v` is a
directed cycle in `D`. -/
theorem IsOneFactor.isDirectedCycle_permCycleList [Finite V] {D : Digraph V} {σ : Equiv.Perm V}
    (hσ : D.IsOneFactor σ) (v : V) : D.IsDirectedCycle (permCycleList σ v) := by
  set p : ℕ := Function.minimalPeriod σ v
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ v)
  have hne : permCycleList σ v ≠ [] :=
    List.ne_nil_of_length_pos (by rw [permCycleList_length]; exact hp)
  have hchain : (permCycleList σ v).IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [permCycleList, List.getElem_map, List.getElem_range]
    rw [Function.iterate_succ_apply']; exact hσ ((σ^[i]) v)
  refine ⟨hne, permCycleList_nodup σ v, hchain, ?_⟩
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
  simp only [permCycleList, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range, Function.iterate_zero_apply]
  have hnext : σ ((σ^[p - 1]) v) = v := by
    rw [← Function.iterate_succ_apply' σ (p - 1) v, show (p - 1).succ = p by omega]
    exact Function.iterate_minimalPeriod
  have hadj := hσ ((σ^[p - 1]) v); rwa [hnext] at hadj

/-- The number of distinct cycles (orbits) of a permutation `σ` on a finite type `V`. -/
noncomputable def permCycleCount [Fintype V] (σ : Equiv.Perm V) : ℕ := by
  classical exact (Finset.univ.image fun v : V ↦ (permCycleList σ v).toFinset).card

/-- Definitional `Set.ncard` characterization of `Digraph.permCycleCount` as the number of distinct
`σ.SameCycle` equivalence classes. -/
lemma permCycleCount_def [Fintype V] (σ : Equiv.Perm V) :
    permCycleCount σ = ({s : Set V | ∃ v : V, s = {w : V | σ.SameCycle v w}}).ncard := by
  classical
  let g : V → Finset V := fun v ↦ (permCycleList σ v).toFinset
  have hcoe : ∀ v : V, (g v : Set V) = {w : V | σ.SameCycle v w} := fun v ↦ by
    ext w; simp [g, mem_permCycleList_iff_sameCycle]
  have hset : ({s : Set V | ∃ v : V, s = {w : V | σ.SameCycle v w}} : Set (Set V)) =
      (fun S : Finset V ↦ (S : Set V)) ''
        ((Finset.univ.image g : Finset (Finset V)) : Set (Finset V)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨g v, ⟨v, rfl⟩, hv ▸ hcoe v⟩,
      fun ⟨_, ⟨v, rfl⟩, hs⟩ ↦ ⟨v, hs.symm.trans (hcoe v)⟩⟩
  rw [hset, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]; rfl

/-- Explicit `Finset.image` cardinality formula for `Digraph.permCycleCount` under
`[DecidableEq V]`. -/
theorem permCycleCount_eq_card_image [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    permCycleCount σ = (Finset.univ.image fun v : V ↦ (permCycleList σ v).toFinset).card := by
  rw [permCycleCount]; congr 1; ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun v ↦ ⟨fun h ↦ by subst h; ext x; simp, fun h ↦ by subst h; ext x; simp⟩

private lemma sum_length_eq_card_of_disjoint_spanning [Fintype V] {Ps : List (List V)}
    (hnd : ∀ P ∈ Ps, P.Nodup) (hdisj : Ps.Pairwise List.Disjoint)
    (hspan : ∀ v : V, v ∈ Ps.flatten) :
    (Ps.map List.length).sum = Fintype.card V := by
  classical
  have hflat_nd : Ps.flatten.Nodup := List.nodup_flatten.mpr ⟨hnd, hdisj⟩
  have htoFinset : Ps.flatten.toFinset = Finset.univ := by ext v; simp [hspan v]
  rw [← List.length_flatten, ← List.toFinset_card_of_nodup hflat_nd, htoFinset, Finset.card_univ]

/-- Every directed 1-factor `σ` of a finite digraph `D` decomposes `V` into `permCycleCount σ`
pairwise vertex-disjoint directed cycles, each of length equal to the minimal period of every
vertex it contains. -/
theorem IsOneFactor.exists_cycle_decomposition [Fintype V] {D : Digraph V} {σ : Equiv.Perm V}
    (hσ : D.IsOneFactor σ) :
    ∃ Cs : List (List V),
      Cs.length = permCycleCount σ ∧
      (∀ C ∈ Cs, D.IsDirectedCycle C) ∧
      Cs.Pairwise List.Disjoint ∧
      (∀ v : V, ∃ C ∈ Cs, v ∈ C) ∧
      (∀ C ∈ Cs, ∀ v ∈ C, C.length = Function.minimalPeriod σ v) := by
  classical
  let orbits : Finset (Finset V) := Finset.univ.image fun v : V ↦ (permCycleList σ v).toFinset
  let rep : Finset V → List V := fun S ↦
    if h : ∃ v : V, (permCycleList σ v).toFinset = S then permCycleList σ h.choose else []
  let Cs : List (List V) := orbits.toList.map rep
  have hrep_mem : ∀ S ∈ orbits, ∃ v : V, (permCycleList σ v).toFinset = S := fun S hS ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hS; exact ⟨v, hv⟩
  have hrep_eq : ∀ {S : Finset V} (h : ∃ v : V, (permCycleList σ v).toFinset = S),
      rep S = permCycleList σ h.choose := fun h ↦ by simp only [rep, h, ↓reduceDIte]
  refine ⟨Cs, by simp [Cs, orbits, permCycleCount_eq_card_image], ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hC
    have h := hrep_mem S (Finset.mem_toList.mp hS)
    rw [hrep_eq h]; exact hσ.isDirectedCycle_permCycleList h.choose
  · rw [List.pairwise_map]
    refine orbits.nodup_toList.imp_of_mem fun {S₁ S₂} hS₁ hS₂ hne w hw₁ hw₂ ↦ ?_
    have h1 := hrep_mem S₁ (Finset.mem_toList.mp hS₁)
    have h2 := hrep_mem S₂ (Finset.mem_toList.mp hS₂)
    rw [hrep_eq h1] at hw₁; rw [hrep_eq h2] at hw₂
    have hsc : σ.SameCycle h1.choose h2.choose :=
      ((mem_permCycleList_iff_sameCycle σ _ w).mp hw₁).trans
        ((mem_permCycleList_iff_sameCycle σ _ w).mp hw₂).symm
    exact hne (by rw [← h1.choose_spec, ← h2.choose_spec]; ext x; simp only [List.mem_toFinset,
      mem_permCycleList_iff_sameCycle]; exact ⟨hsc.symm.trans, hsc.trans⟩)
  · intro v
    let S : Finset V := (permCycleList σ v).toFinset
    have hS : S ∈ orbits := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    have h := hrep_mem S hS
    refine ⟨rep S, List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩, ?_⟩
    rw [← List.mem_toFinset, hrep_eq h, h.choose_spec]
    exact List.mem_toFinset.mpr ((mem_permCycleList_iff_sameCycle σ v v).mpr .rfl)
  · intro C hC v hv
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hC
    have h := hrep_mem S (Finset.mem_toList.mp hS)
    rw [hrep_eq h] at hv ⊢; rw [permCycleList_length]
    obtain ⟨n, hn⟩ := ((mem_permCycleList_iff_sameCycle σ h.choose v).mp hv).exists_nat_pow_eq
    have hiter : (σ^[n]) h.choose = v := by rwa [← Equiv.Perm.coe_pow]
    rw [← hiter, Function.minimalPeriod_apply_iterate (mem_periodicPts_perm σ h.choose) n]

/-- Opening each cycle of a directed 1-factor `σ` yields `permCycleCount σ` pairwise
vertex-disjoint directed paths spanning `V`, with total length `Fintype.card V`. -/
theorem IsOneFactor.exists_spanning_disjoint_paths [Fintype V] {D : Digraph V} {σ : Equiv.Perm V}
    (hσ : D.IsOneFactor σ) :
    ∃ Ps : List (List V),
      Ps.length = permCycleCount σ ∧
      (∀ P ∈ Ps, D.IsDirectedPath P) ∧
      Ps.Pairwise List.Disjoint ∧
      (∀ v : V, v ∈ Ps.flatten) ∧
      (Ps.map List.length).sum = Fintype.card V := by
  obtain ⟨Cs, hlen, hcyc, hdisj, hcov, _⟩ := hσ.exists_cycle_decomposition
  have hpath : ∀ C ∈ Cs, D.IsDirectedPath C := fun C hC ↦ (hcyc C hC).isDirectedPath
  have hspan : ∀ v : V, v ∈ Cs.flatten := fun v ↦ List.mem_flatten.mpr (hcov v)
  exact ⟨Cs, hlen, hpath, hdisj, hspan,
    sum_length_eq_card_of_disjoint_spanning (fun C hC ↦ (hpath C hC).nodup) hdisj hspan⟩

/-- If every orbit of a permutation `σ` on a finite type `V` has length at least `s > 0`, then
`σ` has at most `Fintype.card V / s` cycles. -/
theorem permCycleCount_le_card_div [Fintype V] (σ : Equiv.Perm V) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ v : V, s ≤ (Function.minimalPeriod σ v : ℝ)) :
    (permCycleCount σ : ℝ) ≤ (Fintype.card V : ℝ) / s := by
  have htop : (⊤ : Digraph V).IsOneFactor σ := fun _ ↦ trivial
  obtain ⟨Cs, hlen, hcyc, hdisj, hcov, hper⟩ := htop.exists_cycle_decomposition
  have hspan : ∀ v : V, v ∈ Cs.flatten := fun v ↦ List.mem_flatten.mpr (hcov v)
  have hsum_nat : (Cs.map List.length).sum = Fintype.card V :=
    sum_length_eq_card_of_disjoint_spanning (fun C hC ↦ (hcyc C hC).nodup) hdisj hspan
  have hEach : ∀ C ∈ Cs, s ≤ (C.length : ℝ) := fun C hC ↦ by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C (hcyc C hC).ne_nil
    rw [hper C hC v hv]; exact hmin v
  have hlist_le : ∀ L : List (List V), (∀ C ∈ L, s ≤ (C.length : ℝ)) →
      (L.length : ℝ) * s ≤ ((L.map List.length).sum : ℝ) := by
    intro L hL
    induction L with
    | nil => simp
    | cons C rest ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      linarith [hL C (List.mem_cons_self ..), ih fun C' hC' ↦ hL C' (List.mem_cons_of_mem _ hC')]
  refine (le_div_iff₀ hs).mpr ?_
  rw [← hlen, ← hsum_nat]; exact hlist_le Cs hEach

end OneFactor

/-! ### Section 4: Non-Vacuity and Non-Tautology Witnesses on `Fin 3` -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 3`: `[0, 1, 2]` is a directed path in `directedCycle 3`. -/
theorem isDirectedPath_directedCycle_fin3 :
    (directedCycle 3).IsDirectedPath ([0, 1, 2] : List (Fin 3)) :=
  ⟨List.cons_ne_nil _ _, by decide, by simp [List.isChain_cons_cons, directedCycle_adj]⟩

/-- Negative non-tautology witness on `Fin 3`: `[0, 1, 2]` is not a directed path in `⊥`. -/
theorem not_isDirectedPath_bot_fin3 :
    ¬ (⊥ : Digraph (Fin 3)).IsDirectedPath ([0, 1, 2] : List (Fin 3)) := fun h ↦ by
  simpa [List.isChain_cons_cons] using h.isChain

/-- Positive non-vacuity witness on `Fin 3`: `[0, 1, 2]` is a directed cycle in
`directedCycle 3`. -/
theorem isDirectedCycle_directedCycle_fin3 :
    (directedCycle 3).IsDirectedCycle ([0, 1, 2] : List (Fin 3)) :=
  ⟨isDirectedPath_directedCycle_fin3.ne_nil, isDirectedPath_directedCycle_fin3.nodup,
    isDirectedPath_directedCycle_fin3.isChain, by simp [directedCycle_adj]⟩

/-- Negative non-tautology witness on `Fin 3`: the empty digraph `⊥` contains no directed cycle. -/
theorem not_isDirectedCycle_bot_fin3 :
    ¬ ∃ C : List (Fin 3), (⊥ : Digraph (Fin 3)).IsDirectedCycle C :=
  fun ⟨_, hC⟩ ↦ hC.adj_getLast_head

/-- Positive non-vacuity witness on `Fin 3`: `directedCycle 3` admits a directed 1-factor. -/
theorem exists_isOneFactor_directedCycle_fin3 :
    ∃ σ : Equiv.Perm (Fin 3), (directedCycle 3).IsOneFactor σ := by
  let f : Fin 3 → Fin 3 := fun i ↦ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let g : Fin 3 → Fin 3 := fun i ↦ ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  refine ⟨⟨f, g, ?_, ?_⟩, fun i ↦ (directedCycle_adj i (f i)).mpr rfl⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-- Negative non-tautology witness on `Fin 3`: the empty digraph `⊥` admits no directed
1-factor. -/
theorem not_exists_isOneFactor_bot_fin3 :
    ¬ ∃ σ : Equiv.Perm (Fin 3), (⊥ : Digraph (Fin 3)).IsOneFactor σ :=
  fun ⟨_, hσ⟩ ↦ hσ 0

end Witnesses

end Digraph
