module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Directed Panconnectivity, Arc Pancyclicity, and Path-Extension Criteria

This module develops fixed-arc-length simple directed paths, arc-pinned directed cycles,
$d$-strong panconnectivity, $d$-arc pancyclicity, an inductive path-extension criterion, and
canonical positive and separating witnesses for finite digraphs (`Digraph V`):

1. **Fixed-length paths and arc-pinned cycles** (`Digraph.HasDirectedPathOfLength`,
   `Digraph.HasDirectedCycleOfArc`):
   zero-length and unit-length path characterizations, cardinality bounds, loopless and oriented
   cycle lower bounds (`2 ≤ k` and `3 ≤ k`), monotonicity, converse reversal duality,
   induced-subdigraph lifting, isomorphism transport, and the exact path–cycle equivalence
   `Digraph.hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength` (`k ≥ 2`).
2. **$d$-strong panconnectivity and $d$-arc pancyclicity** (`Digraph.IsDStronglyPanconnected`,
   `Digraph.IsStronglyPanconnected`, `Digraph.IsDArcPancyclic`, `Digraph.IsArcPancyclic`):
   threshold monotonicity, spanning-subdigraph monotonicity for `d`-strong panconnectivity,
   converse duality, isomorphism invariance, Hamiltonicity from `d`-arc pancyclicity, and
   `Digraph.IsLoopless.isDArcPancyclic_succ_of_isDStronglyPanconnected` from `d`-strong
   panconnectivity (`d ≥ 2`) to `(d + 1)`-arc pancyclicity (specializing to `4`-arc pancyclicity
   from strong panconnectivity).
3. **Inductive path-extension criterion** (`Digraph.forall_hasDirectedPathOfLength_of_extend`,
   `Digraph.isDStronglyPanconnected_of_extend`):
   reducing $d$-strong panconnectivity to length-$d$ base paths and single-step $r \to r + 1$
   extension.
4. **Canonical positive and separating witnesses**:
   strong panconnectivity and arc pancyclicity of `(⊤ : Digraph (Fin 4)).loopless`, the regular
   cyclic tournament `Digraph.cycTournamentFinFive` on `Fin 5` (which is arc pancyclic yet neither
   $3$- nor $4$-strongly panconnected), the empty digraph on `Fin 4`, and the transitive tournament
   on `Fin 4`.

## Main declarations

- `Digraph.HasDirectedPathOfLength`, `Digraph.HasDirectedCycleOfArc`,
  `Digraph.hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength`
- `Digraph.IsDStronglyPanconnected`, `Digraph.IsStronglyPanconnected`,
  `Digraph.IsDArcPancyclic`, `Digraph.IsArcPancyclic`,
  `Digraph.IsDArcPancyclic.hasDirectedHamiltonCycle`,
  `Digraph.IsLoopless.isDArcPancyclic_succ_of_isDStronglyPanconnected`,
  `Digraph.IsLoopless.isDArcPancyclic_four_of_isStronglyPanconnected`
- `Digraph.forall_hasDirectedPathOfLength_of_extend`, `Digraph.isDStronglyPanconnected_of_extend`
- `Digraph.isStronglyPanconnected_top_loopless_fin4`,
  `Digraph.isArcPancyclic_top_loopless_fin4`, `Digraph.cycTournamentFinFive`,
  `Digraph.isArcPancyclic_cycTournamentFinFive`,
  `Digraph.not_isDStronglyPanconnected_cycTournamentFinFive_three`,
  `Digraph.not_isDStronglyPanconnected_cycTournamentFinFive_four`

## References

* Samvel Kh. Darbinyan, Gregory Z. Gutin, *On $d$-panconnected tournaments with large
  semidegrees*, arXiv:2112.08807 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Fixed-Length Directed Paths and Arc-Pinned Cycles -/

section PathAndCycleLength
variable {V : Type*}

/-- `D.HasDirectedPathOfLength u v k` asserts that `D` contains a simple directed path from `u`
to `v` of arc length `k` (hence vertex list length `k + 1`). -/
def HasDirectedPathOfLength (D : Digraph V) (u v : V) (k : ℕ) : Prop :=
  ∃ P : List V, D.IsDirectedPathFromTo P u v ∧ P.length = k + 1

/-- Definitional unfolding of `Digraph.HasDirectedPathOfLength`. -/
lemma hasDirectedPathOfLength_def (D : Digraph V) (u v : V) (k : ℕ) :
    D.HasDirectedPathOfLength u v k =
      ∃ P : List V, D.IsDirectedPathFromTo P u v ∧ P.length = k + 1 := rfl

/-- Characterization of `Digraph.HasDirectedPathOfLength`. -/
@[grind =] theorem hasDirectedPathOfLength_iff {D : Digraph V} {u v : V} {k : ℕ} :
    D.HasDirectedPathOfLength u v k ↔
      ∃ P : List V, D.IsDirectedPathFromTo P u v ∧ P.length = k + 1 := .rfl

/-- Directed path existence of fixed length is upward closed under spanning subdigraph inclusion. -/
theorem HasDirectedPathOfLength.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u v : V} {k : ℕ}
    (h : D₁.HasDirectedPathOfLength u v k) : D₂.HasDirectedPathOfLength u v k :=
  let ⟨P, hP, hlen⟩ := h
  ⟨P, hP.mono hle, hlen⟩

/-- Any simple directed `(u, v)`-path of positive arc length has distinct endpoints `u ≠ v`. -/
theorem HasDirectedPathOfLength.ne_of_pos {D : Digraph V} {u v : V} {k : ℕ} (hk : 0 < k)
    (h : D.HasDirectedPathOfLength u v k) : u ≠ v := by
  obtain ⟨P, hP, hlen⟩ := h
  cases P with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen; omega
    | cons b t' =>
      intro huv; subst huv
      have ha : a = u := by simpa using hP.head?_eq
      have hlast : (a :: b :: t').getLast? = some u := hP.getLast?_eq
      simp only [List.getLast?_cons_cons] at hlast
      have hmem : a ∈ b :: t' := ha ▸ List.mem_of_getLast? hlast
      exact (List.nodup_cons.mp hP.isDirectedPath.nodup).1 hmem

/-- In a finite digraph, every simple directed path of arc length `k` satisfies
`k < Fintype.card V`. -/
theorem HasDirectedPathOfLength.lt_card [Fintype V] {D : Digraph V} {u v : V} {k : ℕ}
    (h : D.HasDirectedPathOfLength u v k) : k < Fintype.card V := by
  obtain ⟨P, hP, hlen⟩ := h
  have hle : P.length ≤ Fintype.card V := hP.isDirectedPath.nodup.length_le_card
  omega

/-- Zero-length directed paths join `u` to `v` if and only if `u = v`. -/
@[simp] theorem hasDirectedPathOfLength_zero {D : Digraph V} {u v : V} :
    D.HasDirectedPathOfLength u v 0 ↔ u = v := by
  constructor
  · rintro ⟨P, hP, hlen⟩
    rcases P with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hlen
    · have ha : a = u := by simpa using hP.head?_eq
      have hv : a = v := by simpa using hP.getLast?_eq
      exact ha.symm.trans hv
    · simp at hlen
  · rintro rfl
    exact ⟨[u], ⟨D.isDirectedPath_singleton u, rfl, rfl⟩, rfl⟩

/-- Between distinct vertices `u ≠ v`, a directed path of length `1` exists if and only if
`(u, v)` is an arc of `D`. -/
theorem hasDirectedPathOfLength_one_iff {D : Digraph V} {u v : V} (hne : u ≠ v) :
    D.HasDirectedPathOfLength u v 1 ↔ D.Adj u v := by
  constructor
  · rintro ⟨P, hP, hlen⟩
    rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · have ha : a = u := by simpa using hP.head?_eq
      have hb : b = v := by simpa using hP.getLast?_eq
      subst ha hb
      exact (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).1
    · simp at hlen
  · intro huv
    exact ⟨[u, v], ⟨⟨by simp, by simp [hne],
      List.isChain_cons_cons.mpr ⟨huv, List.isChain_singleton v⟩⟩, rfl, rfl⟩, rfl⟩

/-- The empty digraph `⊥` has only trivial length-0 directed paths. -/
@[simp] theorem hasDirectedPathOfLength_bot {u v : V} {k : ℕ} :
    (⊥ : Digraph V).HasDirectedPathOfLength u v k ↔ k = 0 ∧ u = v := by
  constructor
  · rintro ⟨P, hP, hlen⟩
    rcases k with _ | k
    · exact ⟨rfl, hasDirectedPathOfLength_zero.mp ⟨P, hP, hlen⟩⟩
    · rcases P with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen
      exact absurd (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).1 id
  · rintro ⟨rfl, rfl⟩; exact hasDirectedPathOfLength_zero.mpr rfl

/-- Converse duality for fixed-length directed paths: `D.reverse` has a `(u, v)`-path of length
`k` if and only if `D` has a `(v, u)`-path of length `k`. -/
@[simp] theorem hasDirectedPathOfLength_reverse {D : Digraph V} {u v : V} {k : ℕ} :
    D.reverse.HasDirectedPathOfLength u v k ↔ D.HasDirectedPathOfLength v u k := by
  suffices hfwd : ∀ (E : Digraph V) (a b : V),
      E.HasDirectedPathOfLength a b k → E.reverse.HasDirectedPathOfLength b a k from
    ⟨fun h ↦ D.reverse_reverse ▸ hfwd D.reverse u v h, fun h ↦ hfwd D v u h⟩
  intro E a b ⟨P, hP, hlen⟩
  refine ⟨P.reverse, ⟨⟨List.reverse_ne_nil_iff.mpr hP.isDirectedPath.ne_nil,
    List.nodup_reverse.mpr hP.isDirectedPath.nodup, ?_⟩, ?_, ?_⟩,
    (List.length_reverse.trans hlen)⟩
  · rw [List.isChain_reverse]
    exact hP.isDirectedPath.isChain.imp fun _ _ h ↦ h
  · rw [List.head?_reverse, hP.getLast?_eq]
  · rw [List.getLast?_reverse, hP.head?_eq]

/-- Lifting a fixed-length directed path from an induced subdigraph `D.induce S` to `D`. -/
theorem HasDirectedPathOfLength.map_subtypeVal {D : Digraph V} {S : Set V} {u v : S} {k : ℕ}
    (h : (D.induce S).HasDirectedPathOfLength u v k) :
    D.HasDirectedPathOfLength u.val v.val k :=
  let ⟨P, hP, hlen⟩ := h
  ⟨P.map Subtype.val, hP.map_subtypeVal, (List.length_map _).trans hlen⟩

/-- Mapping a directed path along a digraph isomorphism. -/
private lemma isDirectedPathFromTo_map_iso {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {P : List V} {u v : V} (hP : D.IsDirectedPathFromTo P u v) :
    E.IsDirectedPathFromTo (P.map φ) (φ u) (φ v) := by
  refine ⟨⟨fun h ↦ hP.isDirectedPath.ne_nil (List.map_eq_nil_iff.mp h),
    hP.isDirectedPath.nodup.map φ.injective, ?_⟩,
    by rw [List.head?_map, hP.head?_eq]; rfl, by rw [List.getLast?_map, hP.getLast?_eq]; rfl⟩
  rw [List.isChain_map]
  exact hP.isDirectedPath.isChain.imp fun _ _ h ↦ φ.map_rel_iff.mpr h

/-- Digraph isomorphisms preserve and reflect fixed-length directed paths. -/
theorem Iso.hasDirectedPathOfLength_iff {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {u v : V} {k : ℕ} :
    E.HasDirectedPathOfLength (φ u) (φ v) k ↔ D.HasDirectedPathOfLength u v k := by
  constructor
  · rintro ⟨Q, hQ, hlen⟩
    have hQ' := isDirectedPathFromTo_map_iso φ.symm hQ
    simp only [φ.symm_apply_apply] at hQ'
    exact ⟨Q.map φ.symm, hQ', (List.length_map _).trans hlen⟩
  · rintro ⟨P, hP, hlen⟩
    exact ⟨P.map φ, isDirectedPathFromTo_map_iso φ hP, (List.length_map _).trans hlen⟩

/-- `D.HasDirectedCycleOfArc u v k` asserts that `D` contains a simple directed cycle of length
`k` containing the ordered arc `(u, v)` as a consecutive cyclic pair. -/
def HasDirectedCycleOfArc (D : Digraph V) (u v : V) (k : ℕ) : Prop :=
  ∃ C : List V, D.IsDirectedCycle C ∧ IsCycleSubpath C [u, v] ∧ C.length = k

/-- Definitional unfolding of `Digraph.HasDirectedCycleOfArc`. -/
lemma hasDirectedCycleOfArc_def (D : Digraph V) (u v : V) (k : ℕ) :
    D.HasDirectedCycleOfArc u v k =
      ∃ C : List V, D.IsDirectedCycle C ∧ IsCycleSubpath C [u, v] ∧ C.length = k := rfl

/-- Characterization of `Digraph.HasDirectedCycleOfArc`. -/
@[grind =] theorem hasDirectedCycleOfArc_iff {D : Digraph V} {u v : V} {k : ℕ} :
    D.HasDirectedCycleOfArc u v k ↔
      ∃ C : List V, D.IsDirectedCycle C ∧ IsCycleSubpath C [u, v] ∧ C.length = k := .rfl

/-- Arc-pinned directed cycle existence is upward closed under spanning subdigraph inclusion. -/
theorem HasDirectedCycleOfArc.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u v : V} {k : ℕ}
    (h : D₁.HasDirectedCycleOfArc u v k) : D₂.HasDirectedCycleOfArc u v k :=
  let ⟨C, hC, hsub, hlen⟩ := h
  ⟨C, hC.mono hle, hsub, hlen⟩

/-- Every directed `k`-cycle through `(u, v)` requires `(u, v)` to be an arc of `D`. -/
theorem HasDirectedCycleOfArc.adj {D : Digraph V} {u v : V} {k : ℕ}
    (h : D.HasDirectedCycleOfArc u v k) : D.Adj u v := by
  obtain ⟨C, hC, ⟨C', hrot, R, hC'⟩, -⟩ := h
  have hC'cyc := hC.of_isRotated hrot
  have hchain := hC'cyc.isChain
  rw [← hC'] at hchain
  exact (List.isChain_cons_cons.mp hchain).1

/-- Every directed `k`-cycle through `(u, v)` has distinct endpoints `u ≠ v`. -/
theorem HasDirectedCycleOfArc.ne {D : Digraph V} {u v : V} {k : ℕ}
    (h : D.HasDirectedCycleOfArc u v k) : u ≠ v := by
  obtain ⟨C, hC, ⟨C', hrot, R, hC'⟩, -⟩ := h
  have hnd := (hC.of_isRotated hrot).nodup
  rw [← hC'] at hnd
  exact fun huv ↦ (List.nodup_cons.mp hnd).1 (huv ▸ List.mem_cons_self)

/-- Every directed `k`-cycle through an arc satisfies `2 ≤ k`. -/
theorem HasDirectedCycleOfArc.two_le {D : Digraph V} {u v : V} {k : ℕ}
    (h : D.HasDirectedCycleOfArc u v k) : 2 ≤ k := by
  obtain ⟨C, -, ⟨C', hrot, R, hC'⟩, rfl⟩ := h
  rw [hrot.perm.length_eq, ← hC']
  simp

/-- In an oriented digraph, every directed `k`-cycle through an arc satisfies `3 ≤ k`. -/
theorem HasDirectedCycleOfArc.three_le_of_isOriented {D : Digraph V} (hor : D.IsOriented)
    {u v : V} {k : ℕ} (h : D.HasDirectedCycleOfArc u v k) : 3 ≤ k := by
  obtain ⟨C, hC, ⟨C', hrot, R, hC'⟩, rfl⟩ := h
  have hC'cyc := hC.of_isRotated hrot
  rw [hrot.perm.length_eq, ← hC']
  rcases R with _ | ⟨w, R'⟩
  · have hchain := hC'cyc.isChain
    have hclose := hC'cyc.adj_getLast_head
    simp only [List.cons_append, List.nil_append] at hC'
    have huv : D.Adj u v := by
      rw [← hC'] at hchain
      exact (List.isChain_cons_cons.mp hchain).1
    have hvu : D.Adj v u := by
      have hne' : ([u, v] : List V) ≠ [] := List.cons_ne_nil _ _
      have hclose' : D.Adj (([u, v] : List V).getLast hne') (([u, v] : List V).head hne') := by
        simpa [← hC'] using hclose
      simpa using hclose'
    exact (hor.not_adj_symm huv hvu).elim
  · simp

/-- In a finite digraph, every directed `k`-cycle satisfies `k ≤ Fintype.card V`. -/
theorem HasDirectedCycleOfArc.le_card [Fintype V] {D : Digraph V} {u v : V} {k : ℕ}
    (h : D.HasDirectedCycleOfArc u v k) : k ≤ Fintype.card V := by
  obtain ⟨C, hC, -, rfl⟩ := h
  exact hC.nodup.length_le_card

/-- The empty digraph `⊥` contains no arc-pinned directed cycles. -/
@[simp] theorem hasDirectedCycleOfArc_bot {u v : V} {k : ℕ} :
    ¬ (⊥ : Digraph V).HasDirectedCycleOfArc u v k := fun h ↦ h.adj

/-- Reversing a directed cycle yields a directed cycle in `D.reverse`. -/
private lemma isDirectedCycle_reverse {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    D.reverse.IsDirectedCycle C.reverse := by
  have hne : C.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hC.ne_nil
  refine ⟨hne, List.nodup_reverse.mpr hC.nodup, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact hC.isChain.imp fun _ _ h ↦ h
  · rw [List.getLast_reverse, List.head_reverse]
    exact hC.adj_getLast_head

/-- Converse duality for arc-pinned directed cycles. -/
@[simp] theorem hasDirectedCycleOfArc_reverse {D : Digraph V} {u v : V} {k : ℕ} :
    D.reverse.HasDirectedCycleOfArc u v k ↔ D.HasDirectedCycleOfArc v u k := by
  suffices hfwd : ∀ (E : Digraph V) (a b : V),
      E.HasDirectedCycleOfArc a b k → E.reverse.HasDirectedCycleOfArc b a k from
    ⟨fun h ↦ D.reverse_reverse ▸ hfwd D.reverse u v h, fun h ↦ hfwd D v u h⟩
  intro E a b ⟨C, hC, ⟨C', hrot, R, hC'⟩, hlen⟩
  have hC'cyc := hC.of_isRotated hrot
  have hrev_cyc : E.reverse.IsDirectedCycle C'.reverse := isDirectedCycle_reverse hC'cyc
  have hrot_rev : C'.reverse ~r b :: a :: R.reverse := by
    rw [← hC', List.reverse_append]
    simpa [List.append_assoc] using (@List.isRotated_append _ R.reverse [b, a])
  refine ⟨C'.reverse, hrev_cyc, ⟨b :: a :: R.reverse, hrot_rev, R.reverse, rfl⟩, ?_⟩
  rw [List.length_reverse, ← hrot.perm.length_eq, hlen]

/-- Lifting an arc-pinned directed cycle from an induced subdigraph `D.induce S` to `D`. -/
theorem HasDirectedCycleOfArc.map_subtypeVal {D : Digraph V} {S : Set V} {u v : S} {k : ℕ}
    (h : (D.induce S).HasDirectedCycleOfArc u v k) :
    D.HasDirectedCycleOfArc u.val v.val k := by
  obtain ⟨C, hC, ⟨C', hrot, R, hC'⟩, hlen⟩ := h
  refine ⟨C.map Subtype.val, hC.map_subtypeVal,
    ⟨C'.map Subtype.val, hrot.map _, R.map Subtype.val, ?_⟩, (List.length_map _).trans hlen⟩
  rw [← hC']
  simp

/-- Mapping a directed cycle along a digraph isomorphism. -/
private lemma isDirectedCycle_map_iso {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {C : List V} (hC : D.IsDirectedCycle C) : E.IsDirectedCycle (C.map φ) := by
  have hne : C.map φ ≠ [] := fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h)
  refine ⟨hne, hC.nodup.map φ.injective, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hC.isChain.imp fun _ _ h ↦ φ.map_rel_iff.mpr h
  · rw [List.getLast_map, List.head_map]
    exact φ.map_rel_iff.mpr hC.adj_getLast_head

private lemma hasDirectedCycleOfArc_map_iso {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {u v : V} {k : ℕ} (h : D.HasDirectedCycleOfArc u v k) :
    E.HasDirectedCycleOfArc (φ u) (φ v) k := by
  obtain ⟨C, hC, ⟨C', hrot, R, hC'⟩, hlen⟩ := h
  refine ⟨C.map φ, isDirectedCycle_map_iso φ hC,
    ⟨C'.map φ, hrot.map _, R.map φ, by rw [← hC']; simp⟩, (List.length_map _).trans hlen⟩

/-- Digraph isomorphisms preserve and reflect arc-pinned directed cycles. -/
theorem Iso.hasDirectedCycleOfArc_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {u v : V} {k : ℕ} :
    E.HasDirectedCycleOfArc (φ u) (φ v) k ↔ D.HasDirectedCycleOfArc u v k :=
  ⟨fun h ↦ by simpa using hasDirectedCycleOfArc_map_iso φ.symm h, hasDirectedCycleOfArc_map_iso φ⟩

/-- **Path–cycle correspondence**: for `2 ≤ k`, a digraph `D` contains a directed `k`-cycle
through `(u, v)` if and only if `(u, v)` is an arc of `D` and `D` contains a directed
`(v, u)`-path of length `k - 1`. -/
theorem hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength {D : Digraph V} {u v : V}
    {k : ℕ} (hk : 2 ≤ k) :
    D.HasDirectedCycleOfArc u v k ↔ D.Adj u v ∧ D.HasDirectedPathOfLength v u (k - 1) := by
  constructor
  · intro h
    refine ⟨h.adj, ?_⟩
    obtain ⟨C, hC, ⟨C', hrot, R, hC'⟩, rfl⟩ := h
    have hC'cyc : D.IsDirectedCycle (u :: v :: R) := by
      have := hC.of_isRotated hrot
      rwa [← hC'] at this
    have hPcyc : D.IsDirectedCycle (v :: (R ++ [u])) :=
      hC'cyc.of_isRotated (@List.isRotated_append _ [u] (v :: R))
    have hClen : C.length = (u :: v :: R).length := by rw [hrot.perm.length_eq, ← hC']; rfl
    refine ⟨v :: (R ++ [u]), ⟨hPcyc.isDirectedPath, rfl, ?_⟩, ?_⟩
    · change ([v] ++ (R ++ [u])).getLast? = some u
      rw [← List.append_assoc]
      exact List.getLast?_concat
    · rw [hClen]
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega
  · rintro ⟨huv, P, hP, hlen⟩
    have hPne : P ≠ [] := hP.isDirectedPath.ne_nil
    have hPsplit : P.dropLast ++ [u] = P := by
      have hlast : P.getLast hPne = u := by
        simpa [List.getLast?_eq_some_getLast hPne] using hP.getLast?_eq
      rw [← hlast]
      exact List.dropLast_append_getLast hPne
    have hdrop_ne : P.dropLast ≠ [] := by
      intro hnil
      have : P.length = 1 := by
        have := congrArg List.length hPsplit
        simpa [hnil] using this.symm
      omega
    have hhead : P.head hPne = v := by
      simpa [List.head?_eq_some_head hPne] using hP.head?_eq
    have hlast : P.getLast hPne = u := by
      simpa [List.getLast?_eq_some_getLast hPne] using hP.getLast?_eq
    have hC : D.IsDirectedCycle P :=
      ⟨hPne, hP.isDirectedPath.nodup, hP.isDirectedPath.isChain, hlast ▸ hhead ▸ huv⟩
    have hdrop_head : P.dropLast.head? = some v := by
      cases hdl : P.dropLast with
      | nil => exact absurd hdl hdrop_ne
      | cons d ds =>
        have hhd : P.head? = some d := by
          rw [← hPsplit, hdl]; rfl
        have hdv : d = v := Option.some.inj (hhd.symm.trans hP.head?_eq)
        simp [hdv]
    rcases List.ne_nil_iff_exists_cons.mp hdrop_ne with ⟨d, R, hdl⟩
    have hdv : d = v := by
      have : some d = some v := by simpa [hdl] using hdrop_head
      exact Option.some.inj this
    rw [hdv] at hdl
    have hPeq : P = (v :: R) ++ [u] := by rw [← hPsplit, hdl]
    have hrot : P ~r u :: v :: R := by
      rw [hPeq]
      exact (@List.isRotated_append _ [u] (v :: R)).symm
    refine ⟨P, hC, ⟨u :: v :: R, hrot, R, rfl⟩, ?_⟩
    omega

end PathAndCycleLength

/-! ### Section 2: `d`-Strong Panconnectivity and `d`-Arc Pancyclicity -/

section PanconnectivityAndArcPancyclicity
variable {V : Type*} [Fintype V]

/-- A finite digraph `D` is *`d`-strongly panconnected* if for all distinct vertices `x ≠ y` and
every `k` satisfying `d ≤ k` and `k + 1 ≤ Fintype.card V`, `D` contains a directed `(x, y)`-path
of length `k`. -/
def IsDStronglyPanconnected (D : Digraph V) (d : ℕ) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∀ k : ℕ, d ≤ k → k + 1 ≤ Fintype.card V → D.HasDirectedPathOfLength x y k

/-- Definitional unfolding of `Digraph.IsDStronglyPanconnected`. -/
lemma isDStronglyPanconnected_def (D : Digraph V) (d : ℕ) :
    D.IsDStronglyPanconnected d =
      ∀ ⦃x y : V⦄, x ≠ y → ∀ k : ℕ, d ≤ k → k + 1 ≤ Fintype.card V →
        D.HasDirectedPathOfLength x y k := rfl

/-- Characterization of `Digraph.IsDStronglyPanconnected`. -/
@[grind =] theorem isDStronglyPanconnected_iff {D : Digraph V} {d : ℕ} :
    D.IsDStronglyPanconnected d ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∀ k : ℕ, d ≤ k → k + 1 ≤ Fintype.card V →
        D.HasDirectedPathOfLength x y k := .rfl

/-- Extracting a fixed-length directed path from `IsDStronglyPanconnected`. -/
theorem IsDStronglyPanconnected.hasDirectedPathOfLength {D : Digraph V} {d : ℕ}
    (h : D.IsDStronglyPanconnected d) {x y : V} (hne : x ≠ y) {k : ℕ}
    (hdk : d ≤ k) (hk : k + 1 ≤ Fintype.card V) : D.HasDirectedPathOfLength x y k :=
  h hne k hdk hk

/-- `d`-strong panconnectivity is upward closed under spanning subdigraph inclusion. -/
theorem IsDStronglyPanconnected.mono {D₁ D₂ : Digraph V} {d : ℕ} (hle : D₁ ≤ D₂)
    (h : D₁.IsDStronglyPanconnected d) : D₂.IsDStronglyPanconnected d :=
  fun _ _ hne _ hdk hk ↦ (h hne _ hdk hk).mono hle

/-- Threshold monotonicity: `d₁ ≤ d₂` relaxes `d₁`-strong panconnectivity to `d₂`-strong
panconnectivity. -/
theorem IsDStronglyPanconnected.of_le {D : Digraph V} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : D.IsDStronglyPanconnected d₁) : D.IsDStronglyPanconnected d₂ :=
  fun _ _ hne _ hk ↦ h hne _ (hd.trans hk)

/-- Arc reversal preserves and reflects `d`-strong panconnectivity. -/
@[simp] theorem isDStronglyPanconnected_reverse {D : Digraph V} {d : ℕ} :
    D.reverse.IsDStronglyPanconnected d ↔ D.IsDStronglyPanconnected d := by
  simp only [isDStronglyPanconnected_iff, hasDirectedPathOfLength_reverse]
  exact ⟨fun h x y hne k hdk hk ↦ h hne.symm k hdk hk,
    fun h x y hne k hdk hk ↦ h hne.symm k hdk hk⟩

/-- Digraph isomorphisms preserve and reflect `d`-strong panconnectivity. -/
theorem Iso.isDStronglyPanconnected_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {d : ℕ} :
    E.IsDStronglyPanconnected d ↔ D.IsDStronglyPanconnected d := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
  refine ⟨fun h u v hne k hdk hk ↦ ?_, fun h x y hne k hdk hk ↦ ?_⟩
  · exact φ.hasDirectedPathOfLength_iff.mp (h (φ.injective.ne hne) k hdk (hcard ▸ hk))
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact φ.hasDirectedPathOfLength_iff.mpr
      (h (fun heq ↦ hne (congrArg φ heq)) k hdk (hcard.symm ▸ hk))

/-- A finite digraph `D` is *strongly panconnected* if it is `3`-strongly panconnected. -/
def IsStronglyPanconnected (D : Digraph V) : Prop :=
  D.IsDStronglyPanconnected 3

/-- Definitional unfolding of `Digraph.IsStronglyPanconnected`. -/
lemma isStronglyPanconnected_def (D : Digraph V) :
    D.IsStronglyPanconnected = D.IsDStronglyPanconnected 3 := rfl

/-- Characterization of `Digraph.IsStronglyPanconnected`. -/
@[grind =] theorem isStronglyPanconnected_iff {D : Digraph V} :
    D.IsStronglyPanconnected ↔ D.IsDStronglyPanconnected 3 := .rfl

/-- View strong panconnectivity as `3`-strong panconnectivity. -/
theorem IsStronglyPanconnected.isDStronglyPanconnected {D : Digraph V}
    (h : D.IsStronglyPanconnected) : D.IsDStronglyPanconnected 3 := h

/-- Extract a directed `(x, y)`-path of length `k` (`3 ≤ k`, `k + 1 ≤ card V`) from strong
panconnectivity. -/
theorem IsStronglyPanconnected.hasDirectedPathOfLength {D : Digraph V}
    (h : D.IsStronglyPanconnected) {x y : V} (hne : x ≠ y) {k : ℕ}
    (hk3 : 3 ≤ k) (hk : k + 1 ≤ Fintype.card V) : D.HasDirectedPathOfLength x y k :=
  h hne k hk3 hk

/-- Strong panconnectivity is upward closed under spanning subdigraph inclusion. -/
theorem IsStronglyPanconnected.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.IsStronglyPanconnected) : D₂.IsStronglyPanconnected :=
  IsDStronglyPanconnected.mono hle h

/-- Arc reversal preserves and reflects strong panconnectivity. -/
@[simp] theorem isStronglyPanconnected_reverse {D : Digraph V} :
    D.reverse.IsStronglyPanconnected ↔ D.IsStronglyPanconnected :=
  isDStronglyPanconnected_reverse

/-- Digraph isomorphisms preserve and reflect strong panconnectivity. -/
theorem Iso.isStronglyPanconnected_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    E.IsStronglyPanconnected ↔ D.IsStronglyPanconnected :=
  φ.isDStronglyPanconnected_iff

/-- A finite digraph `D` is *`d`-arc pancyclic* if every directed arc `(u, v)` of `D` belongs to
a directed cycle of length `k` for every `k` satisfying `d ≤ k ≤ Fintype.card V`. -/
def IsDArcPancyclic (D : Digraph V) (d : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → ∀ k : ℕ, d ≤ k → k ≤ Fintype.card V → D.HasDirectedCycleOfArc u v k

/-- Definitional unfolding of `Digraph.IsDArcPancyclic`. -/
lemma isDArcPancyclic_def (D : Digraph V) (d : ℕ) :
    D.IsDArcPancyclic d =
      ∀ ⦃u v : V⦄, D.Adj u v → ∀ k : ℕ, d ≤ k → k ≤ Fintype.card V →
        D.HasDirectedCycleOfArc u v k := rfl

/-- Characterization of `Digraph.IsDArcPancyclic`. -/
@[grind =] theorem isDArcPancyclic_iff {D : Digraph V} {d : ℕ} :
    D.IsDArcPancyclic d ↔
      ∀ ⦃u v : V⦄, D.Adj u v → ∀ k : ℕ, d ≤ k → k ≤ Fintype.card V →
        D.HasDirectedCycleOfArc u v k := .rfl

/-- Extract an arc-pinned directed cycle of length `k` (`d ≤ k ≤ card V`) from `d`-arc
pancyclicity. -/
theorem IsDArcPancyclic.hasDirectedCycleOfArc {D : Digraph V} {d : ℕ}
    (h : D.IsDArcPancyclic d) {u v : V} (huv : D.Adj u v) {k : ℕ}
    (hdk : d ≤ k) (hk : k ≤ Fintype.card V) : D.HasDirectedCycleOfArc u v k :=
  h huv k hdk hk

/-- Threshold monotonicity: `d₁ ≤ d₂` relaxes `d₁`-arc pancyclicity to `d₂`-arc pancyclicity. -/
theorem IsDArcPancyclic.of_le {D : Digraph V} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : D.IsDArcPancyclic d₁) : D.IsDArcPancyclic d₂ :=
  fun _ _ huv _ hk ↦ h huv _ (hd.trans hk)

/-- Arc reversal preserves and reflects `d`-arc pancyclicity. -/
@[simp] theorem isDArcPancyclic_reverse {D : Digraph V} {d : ℕ} :
    D.reverse.IsDArcPancyclic d ↔ D.IsDArcPancyclic d := by
  simp only [isDArcPancyclic_iff, reverse_adj, hasDirectedCycleOfArc_reverse]
  exact ⟨fun h u v huv k hdk hk ↦ h huv k hdk hk, fun h u v huv k hdk hk ↦ h huv k hdk hk⟩

/-- Digraph isomorphisms preserve and reflect `d`-arc pancyclicity. -/
theorem Iso.isDArcPancyclic_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {d : ℕ} :
    E.IsDArcPancyclic d ↔ D.IsDArcPancyclic d := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
  refine ⟨fun h u v huv k hdk hk ↦ ?_, fun h x y hxy k hdk hk ↦ ?_⟩
  · exact φ.hasDirectedCycleOfArc_iff.mp (h (φ.map_rel_iff.mpr huv) k hdk (hcard ▸ hk))
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact φ.hasDirectedCycleOfArc_iff.mpr (h (φ.map_rel_iff.mp hxy) k hdk (hcard.symm ▸ hk))

/-- Any `d`-arc pancyclic finite digraph possessing at least one arc `(u, v)` and satisfying
`d ≤ Fintype.card V` contains a directed Hamilton cycle. -/
theorem IsDArcPancyclic.hasDirectedHamiltonCycle {D : Digraph V} {d : ℕ}
    (h : D.IsDArcPancyclic d) {u v : V} (huv : D.Adj u v) (hd : d ≤ Fintype.card V) :
    D.HasDirectedHamiltonCycle := by
  obtain ⟨C, hC, -, hlen⟩ := h huv (Fintype.card V) hd le_rfl
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card hlen

/-- **From `d`-strong panconnectivity to `(d + 1)`-arc pancyclicity**: in a finite loopless digraph
`D`, `d`-strong panconnectivity (`d ≥ 2`) implies `(d + 1)`-arc pancyclicity. -/
theorem IsLoopless.isDArcPancyclic_succ_of_isDStronglyPanconnected {D : Digraph V}
    (hloop : D.IsLoopless) {d : ℕ} (hd : 2 ≤ d) (hpan : D.IsDStronglyPanconnected d) :
    D.IsDArcPancyclic (d + 1) := by
  intro u v huv k hdk hk
  have hk2 : 2 ≤ k := by omega
  rw [hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength hk2]
  exact ⟨huv, hpan (hloop.ne_of_adj huv).symm (k - 1) (by omega) (by omega)⟩

/-- A finite digraph `D` is *arc pancyclic* if it is `3`-arc pancyclic. -/
def IsArcPancyclic (D : Digraph V) : Prop :=
  D.IsDArcPancyclic 3

/-- Definitional unfolding of `Digraph.IsArcPancyclic`. -/
lemma isArcPancyclic_def (D : Digraph V) :
    D.IsArcPancyclic = D.IsDArcPancyclic 3 := rfl

/-- Characterization of `Digraph.IsArcPancyclic`. -/
@[grind =] theorem isArcPancyclic_iff {D : Digraph V} :
    D.IsArcPancyclic ↔ D.IsDArcPancyclic 3 := .rfl

/-- View arc pancyclicity as `3`-arc pancyclicity. -/
theorem IsArcPancyclic.isDArcPancyclic {D : Digraph V} (h : D.IsArcPancyclic) :
    D.IsDArcPancyclic 3 := h

/-- Extract an arc-pinned directed cycle of length `k` (`3 ≤ k ≤ card V`) from arc pancyclicity. -/
theorem IsArcPancyclic.hasDirectedCycleOfArc {D : Digraph V} (h : D.IsArcPancyclic)
    {u v : V} (huv : D.Adj u v) {k : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ Fintype.card V) :
    D.HasDirectedCycleOfArc u v k :=
  h huv k hk3 hk

/-- Any arc pancyclic finite digraph possessing an arc `(u, v)` and `3 ≤ Fintype.card V` contains
a directed Hamilton cycle. -/
theorem IsArcPancyclic.hasDirectedHamiltonCycle {D : Digraph V} (h : D.IsArcPancyclic)
    {u v : V} (huv : D.Adj u v) (h3 : 3 ≤ Fintype.card V) : D.HasDirectedHamiltonCycle :=
  IsDArcPancyclic.hasDirectedHamiltonCycle h huv h3

/-- Arc reversal preserves and reflects arc pancyclicity. -/
@[simp] theorem isArcPancyclic_reverse {D : Digraph V} :
    D.reverse.IsArcPancyclic ↔ D.IsArcPancyclic :=
  isDArcPancyclic_reverse

/-- Digraph isomorphisms preserve and reflect arc pancyclicity. -/
theorem Iso.isArcPancyclic_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    E.IsArcPancyclic ↔ D.IsArcPancyclic :=
  φ.isDArcPancyclic_iff

/-- Every finite loopless strongly panconnected digraph is `4`-arc pancyclic. -/
theorem IsLoopless.isDArcPancyclic_four_of_isStronglyPanconnected {D : Digraph V}
    (hloop : D.IsLoopless) (hpan : D.IsStronglyPanconnected) : D.IsDArcPancyclic 4 :=
  hloop.isDArcPancyclic_succ_of_isDStronglyPanconnected (by decide) hpan

end PanconnectivityAndArcPancyclicity

/-! ### Section 3: Inductive Path-Extension Criterion -/

section PathExtensionPrinciple
variable {V : Type*} [Fintype V]

/-- **Single-pair path-extension principle**: if `D` has a directed `(u, v)`-path of length `d`
and every `(u, v)`-path of length `r` (`d ≤ r`, `r + 2 ≤ Fintype.card V`) extends to length
`r + 1`, then `D` has a directed `(u, v)`-path of every length `k` with `d ≤ k` and
`k + 1 ≤ Fintype.card V`. -/
theorem forall_hasDirectedPathOfLength_of_extend {D : Digraph V} {u v : V} {d : ℕ}
    (hbase : d + 1 ≤ Fintype.card V → D.HasDirectedPathOfLength u v d)
    (hstep : ∀ r : ℕ, d ≤ r → r + 2 ≤ Fintype.card V →
      D.HasDirectedPathOfLength u v r → D.HasDirectedPathOfLength u v (r + 1)) :
    ∀ k : ℕ, d ≤ k → k + 1 ≤ Fintype.card V → D.HasDirectedPathOfLength u v k := by
  intro k hdk hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdk
  induction m with
  | zero => exact hbase hk
  | succ m ih =>
    exact hstep (d + m) (Nat.le_add_right d m) (by omega) (ih (by omega) (by omega))

/-- **Global path-extension criterion for `d`-strong panconnectivity**: `D` is `d`-strongly
panconnected whenever every distinct pair `(x, y)` has a directed path of length `d` and extends
one step from length `r` to length `r + 1`. -/
theorem isDStronglyPanconnected_of_extend {D : Digraph V} {d : ℕ}
    (hbase : ∀ ⦃x y : V⦄, x ≠ y → d + 1 ≤ Fintype.card V → D.HasDirectedPathOfLength x y d)
    (hstep : ∀ ⦃x y : V⦄, x ≠ y → ∀ r : ℕ, d ≤ r → r + 2 ≤ Fintype.card V →
      D.HasDirectedPathOfLength x y r → D.HasDirectedPathOfLength x y (r + 1)) :
    D.IsDStronglyPanconnected d := fun _ _ hne ↦
  forall_hasDirectedPathOfLength_of_extend (hbase hne) (hstep hne)

end PathExtensionPrinciple

/-! ### Section 4: Positive and Separating Witnesses -/

section PanconnectivityWitnesses

private lemma adj_top_loopless_fin4 {a b : Fin 4} (hab : a ≠ b) :
    ((⊤ : Digraph (Fin 4)).loopless).Adj a b :=
  ⟨trivial, hab⟩

/-- Positive witness: `(⊤ : Digraph (Fin 4)).loopless` is strongly panconnected. -/
theorem isStronglyPanconnected_top_loopless_fin4 :
    ((⊤ : Digraph (Fin 4)).loopless).IsStronglyPanconnected := by
  intro x y hne k hk3 hk4
  have hk_eq : k = 3 := by simp only [Fintype.card_fin] at hk4; omega
  subst hk_eq
  have hex : ∃ a b : Fin 4, a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ b := by
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne | decide
  obtain ⟨a, b, hax, hay, hbx, hby, hab⟩ := hex
  refine ⟨[x, a, b, y], ⟨⟨by simp, ?_, ?_⟩, rfl, rfl⟩, rfl⟩
  · simp [hax.symm, hbx.symm, hne, hab, hay, hby]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨adj_top_loopless_fin4 hax.symm, adj_top_loopless_fin4 hab, adj_top_loopless_fin4 hby⟩

/-- Positive witness: `(⊤ : Digraph (Fin 4)).loopless` is arc pancyclic. -/
theorem isArcPancyclic_top_loopless_fin4 :
    ((⊤ : Digraph (Fin 4)).loopless).IsArcPancyclic := by
  intro u v huv k hk3 hk4
  have hk_or : k = 3 ∨ k = 4 := by simp only [Fintype.card_fin] at hk4; omega
  have hne : u ≠ v := (isLoopless_loopless ⊤).ne_of_adj huv
  rcases hk_or with rfl | rfl
  · have hex : ∃ a : Fin 4, a ≠ u ∧ a ≠ v := by
      fin_cases u <;> fin_cases v <;> decide
    obtain ⟨a, hau, hav⟩ := hex
    refine ⟨[u, v, a], ⟨by simp, ?_, ?_, ?_⟩, ⟨[u, v, a], .refl _, ⟨[a], rfl⟩⟩, rfl⟩
    · simp [hne, hau.symm, hav.symm]
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨huv, adj_top_loopless_fin4 hav.symm⟩
    · exact adj_top_loopless_fin4 hau
  · have hex : ∃ a b : Fin 4, a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b := by
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
    obtain ⟨a, b, hau, hav, hbu, hbv, hab⟩ := hex
    refine ⟨[u, v, a, b], ⟨by simp, ?_, ?_, ?_⟩, ⟨[u, v, a, b], .refl _, ⟨[a, b], rfl⟩⟩, rfl⟩
    · simp [hne, hau.symm, hbu.symm, hav.symm, hbv.symm, hab]
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨huv, adj_top_loopless_fin4 hav.symm, adj_top_loopless_fin4 hab⟩
    · exact adj_top_loopless_fin4 hbu

/-- The regular cyclic tournament `T_5` on `Fin 5` where `i → j` iff `j - i ∈ {1, 2}`. -/
def cycTournamentFinFive : Digraph (Fin 5) where
  Adj u v := v - u = 1 ∨ v - u = 2

/-- Definitional unfolding of `Digraph.cycTournamentFinFive`. -/
lemma cycTournamentFinFive_def :
    cycTournamentFinFive = ⟨fun u v : Fin 5 ↦ v - u = 1 ∨ v - u = 2⟩ := rfl

/-- Adjacency characterization for `Digraph.cycTournamentFinFive`. -/
@[simp, grind =] theorem cycTournamentFinFive_adj (u v : Fin 5) :
    cycTournamentFinFive.Adj u v ↔ v - u = 1 ∨ v - u = 2 := .rfl

/-- Decidable adjacency instance for `Digraph.cycTournamentFinFive`. -/
instance instDecidableRelCycTournamentFinFiveAdj : DecidableRel cycTournamentFinFive.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v - u = 1 ∨ v - u = 2))

/-- `Digraph.cycTournamentFinFive` is a tournament on `Fin 5`. -/
theorem isTournament_cycTournamentFinFive : cycTournamentFinFive.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide

/-- Every vertex of `Digraph.cycTournamentFinFive` has outdegree `2`. -/
theorem outDegree_cycTournamentFinFive (v : Fin 5) : cycTournamentFinFive.outDegree v = 2 := by
  rw [outDegree_eq_card_filter]
  fin_cases v <;> decide

/-- Every vertex of `Digraph.cycTournamentFinFive` has indegree `2`. -/
theorem inDegree_cycTournamentFinFive (v : Fin 5) : cycTournamentFinFive.inDegree v = 2 := by
  rw [inDegree_eq_card_filter]
  fin_cases v <;> decide

private def cycTournamentFinFiveAddIso (t : Fin 5) :
    cycTournamentFinFive.Iso cycTournamentFinFive where
  toFun := (· + t)
  invFun := (· - t)
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, cycTournamentFinFive_adj, add_sub_add_right_eq_sub]

/-- `Digraph.cycTournamentFinFive` is arc pancyclic (hence `4`-arc pancyclic and Hamiltonian). -/
theorem isArcPancyclic_cycTournamentFinFive : cycTournamentFinFive.IsArcPancyclic := by
  intro u v huv k hk3 hk5
  rw [Fintype.card_fin] at hk5
  have hu : cycTournamentFinFiveAddIso u 0 = u := zero_add u
  have hv : cycTournamentFinFiveAddIso u (v - u) = v := sub_add_cancel v u
  have hshift :
      cycTournamentFinFive.HasDirectedCycleOfArc u v k ↔
        cycTournamentFinFive.HasDirectedCycleOfArc 0 (v - u) k := by
    conv_lhs => rw [← hu, ← hv]
    exact (cycTournamentFinFiveAddIso u).hasDirectedCycleOfArc_iff
  rw [hshift]
  rcases huv with h1 | h2
  · rw [h1]; interval_cases k
    · exact ⟨[0, 1, 3], ⟨by simp, by decide, by decide, by decide⟩,
        ⟨[0, 1, 3], .refl _, ⟨[3], rfl⟩⟩, rfl⟩
    · exact ⟨[0, 1, 2, 3], ⟨by simp, by decide, by decide, by decide⟩,
        ⟨[0, 1, 2, 3], .refl _, ⟨[2, 3], rfl⟩⟩, rfl⟩
    · exact ⟨[0, 1, 2, 3, 4], ⟨by simp, by decide, by decide, by decide⟩,
        ⟨[0, 1, 2, 3, 4], .refl _, ⟨[2, 3, 4], rfl⟩⟩, rfl⟩
  · rw [h2]; interval_cases k
    · exact ⟨[0, 2, 3], ⟨by simp, by decide, by decide, by decide⟩,
        ⟨[0, 2, 3], .refl _, ⟨[3], rfl⟩⟩, rfl⟩
    · exact ⟨[0, 2, 3, 4], ⟨by simp, by decide, by decide, by decide⟩,
        ⟨[0, 2, 3, 4], .refl _, ⟨[3, 4], rfl⟩⟩, rfl⟩
    · exact ⟨[0, 2, 4, 1, 3], ⟨by simp, by decide, by decide, by decide⟩,
        ⟨[0, 2, 4, 1, 3], .refl _, ⟨[4, 1, 3], rfl⟩⟩, rfl⟩

/-- No simple directed `(0, 2)`-path in `cycTournamentFinFive` has length at least `3`. -/
private lemma no_long_path_0_2_cycTournamentFinFive :
    ∀ {k : ℕ}, 3 ≤ k → ¬ cycTournamentFinFive.HasDirectedPathOfLength 0 2 k := by
  intro k hk h
  have hlt : k < 5 := by simpa using h.lt_card
  obtain ⟨P, hP, hlen⟩ := h
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · rcases P with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, t⟩⟩⟩⟩⟩ <;> simp at hlen
    have hx0 : x0 = 0 := by simpa using hP.head?_eq
    have hx3 : x3 = 2 := by simpa using hP.getLast?_eq
    subst hx0 hx3
    have hch := hP.isDirectedPath.isChain
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    fin_cases x1 <;> fin_cases x2 <;>
      first
      | exact absurd hch.1 (by decide)
      | exact absurd hch.2.1 (by decide)
      | exact absurd hch.2.2 (by decide)
  · rcases P with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, t⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    have hx0 : x0 = 0 := by simpa using hP.head?_eq
    have hx4 : x4 = 2 := by simpa using hP.getLast?_eq
    subst hx0 hx4
    have hnd := hP.isDirectedPath.nodup
    have hch := hP.isDirectedPath.isChain
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
      first
      | exact absurd hch.1 (by decide)
      | exact absurd hch.2.1 (by decide)
      | exact absurd hch.2.2.1 (by decide)
      | exact absurd hch.2.2.2 (by decide)
      | exact absurd hnd (by decide)

/-- Separating witness: `cycTournamentFinFive` is not `3`-strongly panconnected (nor strongly
panconnected), despite being a regular arc-pancyclic tournament. -/
theorem not_isDStronglyPanconnected_cycTournamentFinFive_three :
    ¬ cycTournamentFinFive.IsDStronglyPanconnected 3 := fun hpan ↦
  no_long_path_0_2_cycTournamentFinFive (le_refl 3)
    (hpan (by decide : (0 : Fin 5) ≠ 2) 3 le_rfl (by simp))

/-- Separating witness: `cycTournamentFinFive` is not `4`-strongly panconnected either. -/
theorem not_isDStronglyPanconnected_cycTournamentFinFive_four :
    ¬ cycTournamentFinFive.IsDStronglyPanconnected 4 := fun hpan ↦
  no_long_path_0_2_cycTournamentFinFive (by decide : 3 ≤ 4)
    (hpan (by decide : (0 : Fin 5) ≠ 2) 4 le_rfl (by simp))

/-- Negative witness: the empty digraph `⊥` on `Fin 4` is not strongly panconnected. -/
theorem not_isStronglyPanconnected_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).IsStronglyPanconnected := by
  intro hpan
  have h := hpan (by decide : (0 : Fin 4) ≠ 1) 3 le_rfl (by simp)
  rw [hasDirectedPathOfLength_bot] at h
  omega

/-- Negative witness: the transitive tournament on `Fin 4` is not strongly panconnected. -/
theorem not_isStronglyPanconnected_ofLinearOrder_fin4 :
    ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).IsStronglyPanconnected := by
  intro hpan
  obtain ⟨P, hP, hlen⟩ := hpan (by decide : (3 : Fin 4) ≠ 0) 3 le_rfl (by simp)
  rcases P with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;> simp at hlen
  have hx0 : x0 = 3 := by simpa using hP.head?_eq
  subst hx0
  have h3x1 : (3 : Fin 4) < x1 := (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).1
  omega

private lemma transGen_of_isChain_cons {V : Type*} {D : Digraph V} :
    ∀ {c₀ : V} {cs : List V} (hne : cs ≠ []), (c₀ :: cs).IsChain D.Adj →
      Relation.TransGen D.Adj c₀ (cs.getLast hne) := by
  intro c₀ cs hne hch
  cases cs with
  | nil => exact absurd rfl hne
  | cons c₁ cs' =>
    cases cs' with
    | nil => exact Relation.TransGen.single (List.isChain_cons_cons.mp hch).1
    | cons c₂ cs'' =>
      have hch' := List.isChain_cons_cons.mp hch
      have hsub := transGen_of_isChain_cons (List.cons_ne_nil c₂ cs'') hch'.2
      simpa [List.getLast_cons (List.cons_ne_nil c₂ cs'')] using .head hch'.1 hsub

/-- Negative witness: the transitive tournament on `Fin 4` is not arc pancyclic. -/
theorem not_isArcPancyclic_ofLinearOrder_fin4 :
    ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).IsArcPancyclic := by
  intro hpan
  have h01 : (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).Adj 0 1 :=
    (ofLinearOrder_adj _ 0 1).mpr (by decide : (0 : Fin 4) < 1)
  obtain ⟨C, hC, -, -⟩ := hpan h01 3 le_rfl (by simp)
  rcases C with _ | ⟨c₀, _ | ⟨c₁, cs⟩⟩
  · exact hC.ne_nil rfl
  · exact (isTournament_ofLinearOrder _).isLoopless.not_adj_self c₀ hC.adj_getLast_head
  · have hirr :=
      (isTournament_ofLinearOrder
        (inferInstance : LinearOrder (Fin 4))).isTrans_iff_irrefl_transGen.mp
          (isTrans_ofLinearOrder _) c₀
    have hstep := transGen_of_isChain_cons (List.cons_ne_nil c₁ cs) hC.isChain
    have hclose : (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).Adj
        ((c₁ :: cs).getLast (List.cons_ne_nil c₁ cs)) c₀ := by
      simpa [List.getLast_cons (List.cons_ne_nil c₁ cs)] using hC.adj_getLast_head
    exact hirr (Relation.TransGen.tail hstep hclose)

end PanconnectivityWitnesses

end Digraph
