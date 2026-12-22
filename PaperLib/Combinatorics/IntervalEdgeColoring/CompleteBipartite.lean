module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Spectral Edges and Kamalian's Complete Bipartite Interval-Coloring Theorem

This module develops continuous nonnegative integer sequences, lower and upper spectral edges of
`ℕ`-valued graph edge labelings, the prescribed lower-spectral-edge construction on balanced
complete bipartite graphs `K_{n,n}`, and Kamalian's complete determination of the interval-coloring
spectrum of every finite complete bipartite graph `K_{m,n}` (`completeBipartiteGraph U V`).

## Main declarations

- `List.seqMin`, `List.seqMax`, `List.seqShift`, `List.IsOrderedSeq`, `List.IsContinuousSeq`:
  extrema, additive shifts, and order-connectedness of nonempty nondecreasing natural-number lists,
  with `List.IsContinuousSeq.sub_add_one_le_length`, `List.isContinuousSeq_replicate`, and positive
  and negative benchmark witnesses (`List.not_isContinuousSeq_one_one_two_two_four`,
  `List.isContinuousSeq_two_two_three_four_four`).
- `SimpleGraph.EdgeLabeling.lowerSpectralEdge`, `SimpleGraph.EdgeLabeling.upperSpectralEdge`:
  sorted multisets of minimum and maximum incident colors across a vertex `Finset`, with length,
  sortedness, membership, isomorphism-pullback invariance
  (`lowerSpectralEdge_univ_pullback_iso`, `upperSpectralEdge_univ_pullback_iso`), and normalized
  global maximum identity `seqMax_upperSpectralEdge_univ_eq`.
- `SimpleGraph.exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq`:
  every continuous sequence `L` of length `n` is realized simultaneously as the lower spectral edge
  of both parts of `completeBipartiteGraph U V` (`|U| = |V| = n`) under an interval
  `(L.seqMax - L.seqMin + n)`-coloring, accompanied by
  `SimpleGraph.IsIntervalEdgeColoring.range_eq_Ico_of_lowerSpectralEdge_inl_eq`.
- `SimpleGraph.completeBipartiteMaxColoring`,
  `SimpleGraph.isNormalizedIntervalEdgeColoring_completeBipartiteMaxColoring`,
  `SimpleGraph.isContinuousSeq_upperSpectralEdge_completeBipartiteMaxColoring`,
  `SimpleGraph.seqMax_upperSpectralEdge_completeBipartiteMaxColoring`:
  explicit `(m + n - 1)`-color interval edge coloring of `K_{m,n}` with continuous upper spectral
  edge.
- `SimpleGraph.isIntervalColorable_completeBipartiteGraph`,
  `SimpleGraph.maxIntervalColors_completeBipartiteGraph`,
  `SimpleGraph.minIntervalColors_completeBipartiteGraph`,
  `SimpleGraph.exists_isNormalizedIntervalEdgeColoring_completeBipartiteGraph_of_bounds`,
  `SimpleGraph.exists_isIntervalEdgeColoring_completeBipartiteGraph_of_bounds`,
  `SimpleGraph.exists_isIntervalEdgeColoring_completeBipartiteGraph_iff`:
  Kamalian's theorem that `K_{m,n}` (`m, n ≥ 1`) admits an interval `t`-coloring if and only if
  `m + n - gcd(m, n) ≤ t ≤ m + n - 1`, so `w(K_{m,n}) = m + n - gcd(m, n)` and
  `W(K_{m,n}) = m + n - 1`.

## References

* Petros A. Petrosyan, Hayk H. Tepanyan, *Interval edge-colorings of composition of graphs*,
  arXiv:1508.00158 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Ordered and continuous nonnegative integer sequences -/

namespace List

/-- Minimum entry of a list `L : List ℕ` (totalized to `0` on the empty list `[]`). -/
def seqMin (L : List ℕ) : ℕ :=
  match L with
  | [] => 0
  | a :: tl => tl.foldr min a

/-- Maximum entry of a list `L : List ℕ` (totalized to `0` on the empty list `[]`). -/
def seqMax (L : List ℕ) : ℕ :=
  L.foldr max 0

/-- Entrywise additive shift `(l₁ + p, …, l_n + p)` of a list `L : List ℕ`. -/
def seqShift (L : List ℕ) (p : ℕ) : List ℕ :=
  L.map (· + p)

/-- A list `L : List ℕ` is an **ordered sequence** if it is nonempty and nondecreasing. -/
def IsOrderedSeq (L : List ℕ) : Prop :=
  L ≠ [] ∧ L.Pairwise (· ≤ ·)

/-- A list `L : List ℕ` is a **continuous sequence** if it is nonempty, nondecreasing, and contains
every integer between `L.seqMin` and `L.seqMax` inclusive. -/
def IsContinuousSeq (L : List ℕ) : Prop :=
  L ≠ [] ∧ L.Pairwise (· ≤ ·) ∧ ∀ x : ℕ, L.seqMin ≤ x → x ≤ L.seqMax → x ∈ L

lemma seqMin_def (L : List ℕ) :
    L.seqMin = match L with | [] => 0 | a :: tl => tl.foldr min a := rfl

lemma seqMax_def (L : List ℕ) : L.seqMax = L.foldr max 0 := rfl

lemma seqShift_def (L : List ℕ) (p : ℕ) : L.seqShift p = L.map (· + p) := rfl

lemma isOrderedSeq_def (L : List ℕ) : L.IsOrderedSeq = (L ≠ [] ∧ L.Pairwise (· ≤ ·)) := rfl

@[simp, grind =]
theorem isOrderedSeq_iff {L : List ℕ} : L.IsOrderedSeq ↔ L ≠ [] ∧ L.Pairwise (· ≤ ·) := Iff.rfl

lemma isContinuousSeq_def (L : List ℕ) :
    L.IsContinuousSeq =
      (L ≠ [] ∧ L.Pairwise (· ≤ ·) ∧ ∀ x : ℕ, L.seqMin ≤ x → x ≤ L.seqMax → x ∈ L) := rfl

@[simp, grind =]
theorem isContinuousSeq_iff {L : List ℕ} :
    L.IsContinuousSeq ↔
      L ≠ [] ∧ L.Pairwise (· ≤ ·) ∧ ∀ x : ℕ, L.seqMin ≤ x → x ≤ L.seqMax → x ∈ L := Iff.rfl

private lemma foldr_min_comm (tl : List ℕ) (a b : ℕ) :
    tl.foldr min (min a b) = min a (tl.foldr min b) := by
  induction tl with
  | nil => rfl
  | cons x xs ih => simp only [foldr_cons, ih, min_left_comm x a]

private lemma seqMin_cons_of_ne_nil (a : ℕ) {tl : List ℕ} (htl : tl ≠ []) :
    (a :: tl).seqMin = min a tl.seqMin := by
  cases tl with
  | nil => exact False.elim (htl rfl)
  | cons b rest =>
    change min b (rest.foldr min a) = min a (rest.foldr min b)
    rw [← foldr_min_comm, min_comm b a, foldr_min_comm]

/-- For every nonempty list `L : List ℕ`, `L.seqMin ∈ L`. -/
theorem seqMin_mem {L : List ℕ} (hL : L ≠ []) : L.seqMin ∈ L := by
  induction L with
  | nil => exact False.elim (hL rfl)
  | cons a tl ih =>
    cases tl with
    | nil => simp [seqMin]
    | cons b rest =>
      rw [seqMin_cons_of_ne_nil a (cons_ne_nil b rest)]
      rcases min_choice a (b :: rest).seqMin with h | h <;> rw [h] <;>
        [exact mem_cons_self; exact mem_cons_of_mem a (ih (cons_ne_nil b rest))]

/-- For every nonempty list `L : List ℕ`, `L.seqMax ∈ L`. -/
theorem seqMax_mem {L : List ℕ} (hL : L ≠ []) : L.seqMax ∈ L := by
  induction L with
  | nil => exact False.elim (hL rfl)
  | cons a tl ih =>
    cases tl with
    | nil => simp [seqMax]
    | cons b rest =>
      change max a (b :: rest).seqMax ∈ a :: b :: rest
      rcases max_choice a (b :: rest).seqMax with h | h <;> rw [h] <;>
        [exact mem_cons_self; exact mem_cons_of_mem a (ih (cons_ne_nil b rest))]

/-- `L.seqMin` is a lower bound on every element of `L`. -/
theorem seqMin_le_of_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) : L.seqMin ≤ x := by
  induction L with
  | nil => simp at hx
  | cons a tl ih =>
    cases tl with
    | nil => simp_all [seqMin]
    | cons b rest =>
      rw [seqMin_cons_of_ne_nil a (cons_ne_nil b rest)]
      rcases mem_cons.mp hx with rfl | hx' <;>
        [exact min_le_left _ _; exact min_le_of_right_le (ih hx')]

/-- `L.seqMax` is an upper bound on every element of `L`. -/
theorem le_seqMax_of_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.seqMax := by
  induction L with
  | nil => simp at hx
  | cons a tl ih =>
    change x ≤ max a tl.seqMax
    rcases mem_cons.mp hx with rfl | hx' <;>
      [exact le_max_left _ _; exact le_max_of_le_right (ih hx')]

/-- For every list `L : List ℕ`, `L.seqMin ≤ L.seqMax`. -/
theorem seqMin_le_seqMax (L : List ℕ) : L.seqMin ≤ L.seqMax := by
  cases L with
  | nil => rfl
  | cons a _ => exact (seqMin_le_of_mem mem_cons_self).trans (le_seqMax_of_mem mem_cons_self)

@[simp]
theorem length_seqShift (L : List ℕ) (p : ℕ) : (L.seqShift p).length = L.length := length_map _

/-- Shifting a nonempty list `L` by `+ p` shifts `seqMin` by `+ p`. -/
theorem seqMin_seqShift {L : List ℕ} (p : ℕ) (hL : L ≠ []) :
    (L.seqShift p).seqMin = L.seqMin + p := by
  rw [seqShift_def]
  have hne : L.map (· + p) ≠ [] := by simpa using hL
  refine le_antisymm (seqMin_le_of_mem (mem_map.mpr ⟨L.seqMin, seqMin_mem hL, rfl⟩)) ?_
  obtain ⟨x, hx, heq⟩ := mem_map.mp (seqMin_mem hne)
  exact heq ▸ Nat.add_le_add_right (seqMin_le_of_mem hx) p

/-- Shifting a nonempty list `L` by `+ p` shifts `seqMax` by `+ p`. -/
theorem seqMax_seqShift {L : List ℕ} (p : ℕ) (hL : L ≠ []) :
    (L.seqShift p).seqMax = L.seqMax + p := by
  rw [seqShift_def]
  have hne : L.map (· + p) ≠ [] := by simpa using hL
  refine le_antisymm ?_ (le_seqMax_of_mem (mem_map.mpr ⟨L.seqMax, seqMax_mem hL, rfl⟩))
  obtain ⟨x, hx, heq⟩ := mem_map.mp (seqMax_mem hne)
  exact heq ▸ Nat.add_le_add_right (le_seqMax_of_mem hx) p

/-- In an ordered sequence `L`, the first entry `L[0]` equals `L.seqMin`. -/
theorem IsOrderedSeq.getElem_zero_eq_seqMin {L : List ℕ} (hL : L.IsOrderedSeq) :
    L[0]'(length_pos_of_ne_nil hL.1) = L.seqMin := by
  refine le_antisymm ?_ (seqMin_le_of_mem (getElem_mem _))
  obtain ⟨i, hi, heq⟩ := getElem_of_mem (seqMin_mem hL.1)
  rw [← heq]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact le_rfl
  · exact pairwise_iff_getElem.mp hL.2 0 i (length_pos_of_ne_nil hL.1) hi hpos

/-- In an ordered sequence `L`, the last entry `L[L.length - 1]` equals `L.seqMax`. -/
theorem IsOrderedSeq.getElem_last_eq_seqMax {L : List ℕ} (hL : L.IsOrderedSeq) :
    L[L.length - 1]'(Nat.sub_lt (length_pos_of_ne_nil hL.1) Nat.one_pos) = L.seqMax := by
  refine le_antisymm (le_seqMax_of_mem (getElem_mem _)) ?_
  obtain ⟨i, hi, heq⟩ := getElem_of_mem (seqMax_mem hL.1)
  rw [← heq]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hlast | hlt
  · simp [hlast]
  · exact pairwise_iff_getElem.mp hL.2 i (L.length - 1) hi
      (Nat.sub_lt (length_pos_of_ne_nil hL.1) Nat.one_pos) hlt

/-- Every continuous sequence is an ordered sequence. -/
theorem IsContinuousSeq.isOrderedSeq {L : List ℕ} (hL : L.IsContinuousSeq) : L.IsOrderedSeq :=
  ⟨hL.1, hL.2.1⟩

/-- Every continuous sequence is nonempty. -/
theorem IsContinuousSeq.ne_nil {L : List ℕ} (hL : L.IsContinuousSeq) : L ≠ [] := hL.1

/-- Shifting a continuous sequence by `+ p` preserves continuity. -/
theorem IsContinuousSeq.seqShift {L : List ℕ} (hL : L.IsContinuousSeq) (p : ℕ) :
    (L.seqShift p).IsContinuousSeq := by
  refine ⟨by simpa [seqShift_def] using hL.1,
    by rw [seqShift_def, pairwise_map]; exact hL.2.1.imp fun hab ↦ Nat.add_le_add_right hab p,
    fun x hx1 hx2 ↦ ?_⟩
  rw [seqMin_seqShift p hL.1] at hx1; rw [seqMax_seqShift p hL.1] at hx2
  exact mem_map.mpr ⟨x - p, hL.2.2 (x - p) (by omega) (by omega), by omega⟩

/-- Every positive-length constant list `List.replicate n c` (`0 < n`) is a continuous sequence. -/
theorem isContinuousSeq_replicate {n : ℕ} (hn : 0 < n) (c : ℕ) :
    (List.replicate n c).IsContinuousSeq := by
  have hne : List.replicate n c ≠ [] := fun h ↦ by
    have := congrArg length h; simp [Nat.ne_of_gt hn] at this
  have hmin : (List.replicate n c).seqMin = c := eq_of_mem_replicate (seqMin_mem hne)
  have hmax : (List.replicate n c).seqMax = c := eq_of_mem_replicate (seqMax_mem hne)
  refine ⟨hne, pairwise_replicate.mpr (Or.inr le_rfl), fun x hx1 hx2 ↦ ?_⟩
  rw [hmin] at hx1; rw [hmax] at hx2
  exact (le_antisymm hx2 hx1) ▸ mem_replicate.mpr ⟨Nat.ne_of_gt hn, rfl⟩

/-- The value span `L.seqMax - L.seqMin + 1` of a continuous sequence `L` is at most `L.length`. -/
theorem IsContinuousSeq.sub_add_one_le_length {L : List ℕ} (hL : L.IsContinuousSeq) :
    L.seqMax - L.seqMin + 1 ≤ L.length := by
  have hsub : Finset.Icc L.seqMin L.seqMax ⊆ L.toFinset := fun x hx ↦
    mem_toFinset.mpr (hL.2.2 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)
  have hcard := (Finset.card_le_card hsub).trans (toFinset_card_le L)
  have hle : L.seqMin ≤ L.seqMax := L.seqMin_le_seqMax
  rw [Nat.card_Icc] at hcard; omega

/-- Negative benchmark witness: `[1, 1, 2, 2, 4]` is ordered and nonempty, yet not continuous
because `3` is missing between `seqMin = 1` and `seqMax = 4`. -/
theorem not_isContinuousSeq_one_one_two_two_four : ¬ List.IsContinuousSeq [1, 1, 2, 2, 4] :=
  fun h ↦ by have h3 := h.2.2 3 (by decide) (by decide); simp at h3

/-- Positive benchmark witness: `[2, 2, 3, 4, 4]` is a continuous sequence with `seqMin = 2` and
`seqMax = 4`. -/
theorem isContinuousSeq_two_two_three_four_four : List.IsContinuousSeq [2, 2, 3, 4, 4] := by
  rw [isContinuousSeq_iff]
  refine ⟨by decide, by decide, fun x hx1 hx2 ↦ ?_⟩
  change 2 ≤ x at hx1; change x ≤ 4 at hx2
  simp only [mem_cons, not_mem_nil, or_false]; omega

end List

/-! ### Lower and upper spectral edges of an edge labeling -/

namespace SimpleGraph

namespace EdgeLabeling

section SpectralEdges

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The **lower spectral edge** of an edge labeling `C : G.EdgeLabeling ℕ` on a vertex subset
`s : Finset V`, defined as the nondecreasing sorted list of `C.minIncidentColor v` for `v ∈ s`. -/
noncomputable def lowerSpectralEdge {V : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (s : Finset V) : List ℕ :=
  (s.val.map C.minIncidentColor).sort (· ≤ ·)

/-- The **upper spectral edge** of an edge labeling `C : G.EdgeLabeling ℕ` on a vertex subset
`s : Finset V`, defined as the nondecreasing sorted list of `C.maxIncidentColor v` for `v ∈ s`. -/
noncomputable def upperSpectralEdge {V : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (s : Finset V) : List ℕ :=
  (s.val.map C.maxIncidentColor).sort (· ≤ ·)

lemma lowerSpectralEdge_def (C : G.EdgeLabeling ℕ) (s : Finset V) :
    C.lowerSpectralEdge s = (s.val.map C.minIncidentColor).sort (· ≤ ·) := rfl

lemma upperSpectralEdge_def (C : G.EdgeLabeling ℕ) (s : Finset V) :
    C.upperSpectralEdge s = (s.val.map C.maxIncidentColor).sort (· ≤ ·) := rfl

@[simp]
lemma length_lowerSpectralEdge (C : G.EdgeLabeling ℕ) (s : Finset V) :
    (C.lowerSpectralEdge s).length = s.card := by simp [lowerSpectralEdge_def]

@[simp]
lemma length_upperSpectralEdge (C : G.EdgeLabeling ℕ) (s : Finset V) :
    (C.upperSpectralEdge s).length = s.card := by simp [upperSpectralEdge_def]

/-- `C.lowerSpectralEdge s` is sorted in nondecreasing order. -/
lemma pairwise_le_lowerSpectralEdge (C : G.EdgeLabeling ℕ) (s : Finset V) :
    (C.lowerSpectralEdge s).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

/-- `C.upperSpectralEdge s` is sorted in nondecreasing order. -/
lemma pairwise_le_upperSpectralEdge (C : G.EdgeLabeling ℕ) (s : Finset V) :
    (C.upperSpectralEdge s).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

lemma mem_lowerSpectralEdge_iff {C : G.EdgeLabeling ℕ} {s : Finset V} {c : ℕ} :
    c ∈ C.lowerSpectralEdge s ↔ ∃ v ∈ s, C.minIncidentColor v = c := by simp [lowerSpectralEdge_def]

lemma mem_upperSpectralEdge_iff {C : G.EdgeLabeling ℕ} {s : Finset V} {c : ℕ} :
    c ∈ C.upperSpectralEdge s ↔ ∃ v ∈ s, C.maxIncidentColor v = c := by simp [upperSpectralEdge_def]

/-- Pulling back an edge labeling along a graph isomorphism identifies `lowerSpectralEdge s` with
`lowerSpectralEdge (s.map e.toEquiv.toEmbedding)`. -/
lemma lowerSpectralEdge_pullback_iso (C : G.EdgeLabeling ℕ) (e : G' ≃g G) (s : Finset V') :
    (C.pullback e.toHom).lowerSpectralEdge s =
      C.lowerSpectralEdge (s.map e.toEquiv.toEmbedding) := by
  simp only [lowerSpectralEdge_def, Finset.map_val, Multiset.map_map, Function.comp_def,
    Equiv.coe_toEmbedding]
  congr 2; ext v; exact C.minIncidentColor_pullback_iso e v

/-- Pulling back an edge labeling along a graph isomorphism identifies `upperSpectralEdge s` with
`upperSpectralEdge (s.map e.toEquiv.toEmbedding)`. -/
lemma upperSpectralEdge_pullback_iso (C : G.EdgeLabeling ℕ) (e : G' ≃g G) (s : Finset V') :
    (C.pullback e.toHom).upperSpectralEdge s =
      C.upperSpectralEdge (s.map e.toEquiv.toEmbedding) := by
  simp only [upperSpectralEdge_def, Finset.map_val, Multiset.map_map, Function.comp_def,
    Equiv.coe_toEmbedding]
  congr 2; ext v; exact C.maxIncidentColor_pullback_iso e v

/-- Pulling back an edge labeling along a graph isomorphism preserves the global lower spectral
edge on `Finset.univ`. -/
lemma lowerSpectralEdge_univ_pullback_iso [Fintype V] [Fintype V'] (C : G.EdgeLabeling ℕ)
    (e : G' ≃g G) :
    (C.pullback e.toHom).lowerSpectralEdge Finset.univ = C.lowerSpectralEdge Finset.univ := by
  rw [C.lowerSpectralEdge_pullback_iso e Finset.univ, Finset.map_univ_equiv]

/-- Pulling back an edge labeling along a graph isomorphism preserves the global upper spectral
edge on `Finset.univ`. -/
lemma upperSpectralEdge_univ_pullback_iso [Fintype V] [Fintype V'] (C : G.EdgeLabeling ℕ)
    (e : G' ≃g G) :
    (C.pullback e.toHom).upperSpectralEdge Finset.univ = C.upperSpectralEdge Finset.univ := by
  rw [C.upperSpectralEdge_pullback_iso e Finset.univ, Finset.map_univ_equiv]

/-- Under a normalized interval `t`-coloring with `0 < t` on a finite graph, the maximum entry of
`C.upperSpectralEdge Finset.univ` equals `t`. -/
lemma seqMax_upperSpectralEdge_univ_eq [Fintype V] {t : ℕ} (ht : 0 < t) {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    (C.upperSpectralEdge Finset.univ).seqMax = t := by
  obtain ⟨⟨s, hs⟩, heq⟩ : t ∈ Set.range C := hC.range_eq_Icc ▸ ⟨ht, le_rfl⟩
  induction s using Sym2.ind with | _ u v =>
  have hmax_u : C.maxIncidentColor u = t := le_antisymm (hC.maxIncidentColor_le u)
    (heq.symm.le.trans
      (C.le_maxIncidentColor_of_adj hs (hC.isIntervalEdgeColoring.finite_incidentColorSet u)))
  have hu_mem : t ∈ C.upperSpectralEdge Finset.univ :=
    mem_upperSpectralEdge_iff.mpr ⟨u, Finset.mem_univ u, hmax_u⟩
  refine le_antisymm ?_ (List.le_seqMax_of_mem hu_mem)
  obtain ⟨w, _, hw⟩ := mem_upperSpectralEdge_iff.mp (List.seqMax_mem (List.ne_nil_of_mem hu_mem))
  exact hw ▸ hC.maxIncidentColor_le w

end SpectralEdges

end EdgeLabeling

/-! ### Complete bipartite labeling helpers and prescribed lower spectral edges on `K_{n,n}` -/

section BipartiteHelpers

/-- No left-part vertex `Sum.inl u` is isolated in `completeBipartiteGraph U V` when `V` is
nonempty. -/
lemma not_isIsolated_completeBipartiteGraph_inl {U V : Type*} [Nonempty V] (u : U) :
    ¬ (completeBipartiteGraph U V).IsIsolated (Sum.inl u) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact fun h ↦ h (Sum.inr v) (by simp)

/-- No right-part vertex `Sum.inr v` is isolated in `completeBipartiteGraph U V` when `U` is
nonempty. -/
lemma not_isIsolated_completeBipartiteGraph_inr {U V : Type*} [Nonempty U] (v : V) :
    ¬ (completeBipartiteGraph U V).IsIsolated (Sum.inr v) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  exact fun h ↦ h (Sum.inl u) (by simp)

private lemma degree_completeBipartiteGraph_inl {U V : Type*} [Fintype V]
    [(completeBipartiteGraph U V).LocallyFinite] (u : U) :
    (completeBipartiteGraph U V).degree (Sum.inl u) = Fintype.card V := by
  have heq : (completeBipartiteGraph U V).neighborFinset (Sum.inl u) =
      Finset.univ.map Function.Embedding.inr := by ext x; cases x <;> simp
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ]

private lemma degree_completeBipartiteGraph_inr {U V : Type*} [Fintype U]
    [(completeBipartiteGraph U V).LocallyFinite] (v : V) :
    (completeBipartiteGraph U V).degree (Sum.inr v) = Fintype.card U := by
  have heq : (completeBipartiteGraph U V).neighborFinset (Sum.inr v) =
      Finset.univ.map Function.Embedding.inl := by ext x; cases x <;> simp
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ]

/-- Construct an `ℕ`-valued edge labeling on `completeBipartiteGraph U V` from a matrix of values
`f : U → V → ℕ`. -/
def mkBipLabeling {U V : Type*} (f : U → V → ℕ) :
    (completeBipartiteGraph U V).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y _ ↦ match x, y with
      | Sum.inl u, Sum.inr v => f u v
      | Sum.inr v, Sum.inl u => f u v
      | _, _ => 0)
    (by rintro (u | v) (u' | v') _ <;> rfl)

private lemma incidentColorSet_mkBipLabeling_inl {U V : Type*} (f : U → V → ℕ) (u : U) :
    (mkBipLabeling f).incidentColorSet (Sum.inl u) = Set.range (f u) := by
  ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_range]
  exact ⟨fun ⟨w, hw, hg⟩ ↦ by cases w with | inl _ => simp at hw | inr v => exact ⟨v, hg⟩,
    fun ⟨v, hv⟩ ↦ ⟨Sum.inr v, by simp, hv⟩⟩

private lemma incidentColorSet_mkBipLabeling_inr {U V : Type*} (f : U → V → ℕ) (v : V) :
    (mkBipLabeling f).incidentColorSet (Sum.inr v) = Set.range (fun u ↦ f u v) := by
  ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_range]
  exact ⟨fun ⟨w, hw, hg⟩ ↦ by cases w with | inr _ => simp at hw | inl u => exact ⟨u, hg⟩,
    fun ⟨u, hu⟩ ↦ ⟨Sum.inl u, by simp, hu⟩⟩

private lemma range_mkBipLabeling {U V : Type*} (f : U → V → ℕ) :
    Set.range (mkBipLabeling f) = {c : ℕ | ∃ (u : U) (v : V), f u v = c} := by
  ext c; refine ⟨?_, fun ⟨u, v, h⟩ ↦ ⟨⟨s(Sum.inl u, Sum.inr v), by simp⟩, h⟩⟩
  rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.ind with | _ x y =>
  cases x with
  | inl u => cases y with | inl _ => simp at he | inr v => exact ⟨u, v, rfl⟩
  | inr v => cases y with | inl u => exact ⟨u, v, rfl⟩ | inr _ => simp at he

private lemma injective_of_range_eq_Ico {α : Type*} [Fintype α] {g : α → ℕ} {a : ℕ}
    (h : Set.range g = Set.Ico a (a + Fintype.card α)) : Function.Injective g := by
  classical
  have himg : ((Finset.univ.image g : Finset ℕ) : Set ℕ) = Set.Ico a (a + Fintype.card α) := by
    simpa using h
  have hcard : (Finset.univ.image g).card = (Finset.univ : Finset α).card := by
    rw [← Set.ncard_coe_finset, himg, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico,
      Finset.card_univ]; omega
  exact fun x y hxy ↦
    Finset.injOn_of_card_image_eq hcard (Finset.mem_univ x) (Finset.mem_univ y) hxy

private lemma isProperEdgeColoring_mkBipLabeling {U V : Type*} [Fintype U] [Fintype V]
    {f : U → V → ℕ} {a : U → ℕ} {b : V → ℕ}
    (h_inl : ∀ u : U, Set.range (f u) = Set.Ico (a u) (a u + Fintype.card V))
    (h_inr : ∀ v : V, Set.range (fun u ↦ f u v) = Set.Ico (b v) (b v + Fintype.card U)) :
    (completeBipartiteGraph U V).IsProperEdgeColoring (mkBipLabeling f) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  rintro (u | v) (u₁ | v₁) (u₂ | v₂) h₁ h₂ hcol <;> first
    | solve | simp at h₁
    | solve | simp at h₂
    | exact congrArg Sum.inr (injective_of_range_eq_Ico (h_inl u) hcol)
    | exact congrArg Sum.inl (injective_of_range_eq_Ico (h_inr v) hcol)

private lemma sInf_Ico_add {a n : ℕ} (hn : 0 < n) : sInf (Set.Ico a (a + n)) = a :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩)
    (le_csInf ⟨a, le_rfl, Nat.lt_add_of_pos_right hn⟩ fun _ hx ↦ hx.1)

private lemma sSup_Ico_add {a n : ℕ} (hn : 0 < n) : sSup (Set.Ico a (a + n)) = a + n - 1 :=
  le_antisymm
    (csSup_le ⟨a, le_rfl, Nat.lt_add_of_pos_right hn⟩ fun _ hx ↦ by rw [Set.mem_Ico] at hx; omega)
    (le_csSup (Set.finite_Ico a (a + n)).bddAbove (by rw [Set.mem_Ico]; omega))

private lemma exists_inl_inr_of_mem_range {U V K : Type*}
    {α : (completeBipartiteGraph U V).EdgeLabeling K} {c : K} (hc : c ∈ Set.range α) :
    ∃ (u : U) (v : V), α.get (Sum.inl u) (Sum.inr v) (by simp) = c := by
  obtain ⟨⟨e, he⟩, rfl⟩ := hc; induction e using Sym2.ind with | _ x y =>
  cases x with
  | inl u => cases y with | inl _ => simp at he | inr v => exact ⟨u, v, rfl⟩
  | inr v => cases y with
    | inl u => exact ⟨u, v, by rw [EdgeLabeling.get_comm, EdgeLabeling.get_eq]⟩
    | inr _ => simp at he

/-- Any interval `(L.seqMax - L.seqMin + L.length)`-coloring of `completeBipartiteGraph U V`
(`Nonempty V`, `L ≠ []`) whose left lower spectral edge equals `L` automatically has global palette
`Set.Ico L.seqMin (L.seqMax + L.length)`. -/
theorem IsIntervalEdgeColoring.range_eq_Ico_of_lowerSpectralEdge_inl_eq {U V : Type*}
    [Fintype U] [Nonempty V] {L : List ℕ} (hL : L ≠ [])
    {α : (completeBipartiteGraph U V).EdgeLabeling ℕ}
    (hα : (completeBipartiteGraph U V).IsIntervalEdgeColoring (L.seqMax - L.seqMin + L.length) α)
    (hlse : α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inl) = L) :
    Set.range α = Set.Ico L.seqMin (L.seqMax + L.length) := by
  obtain ⟨c₁, hc₁⟩ := hα.exists_range_eq_Ico
  have hpos : 0 < L.seqMax - L.seqMin + L.length := by have := List.length_pos_of_ne_nil hL; omega
  have hc₁_eq : c₁ = L.seqMin := by
    obtain ⟨x, hx, hmin_x⟩ := EdgeLabeling.mem_lowerSpectralEdge_iff.mp
      (show L.seqMin ∈ α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inl) by
        rw [hlse]; exact List.seqMin_mem hL)
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, hget⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
      (α.minIncidentColor_mem_of_not_isIsolated (not_isIsolated_completeBipartiteGraph_inl u₀))
    have hmem_l : L.seqMin ∈ Set.range α := ⟨⟨s(Sum.inl u₀, w), hw⟩, by
      change α.get (Sum.inl u₀) w hw = L.seqMin; rw [hget]; exact hmin_x⟩
    have hc₁_le : c₁ ≤ L.seqMin := (hc₁ ▸ hmem_l).1
    obtain ⟨u, v, huv⟩ := exists_inl_inr_of_mem_range (α := α)
      (by rw [hc₁]; exact ⟨le_rfl, Nat.lt_add_of_pos_right hpos⟩)
    have hmin_ge : L.seqMin ≤ α.minIncidentColor (Sum.inl u) :=
      List.seqMin_le_of_mem (hlse ▸ EdgeLabeling.mem_lowerSpectralEdge_iff.mpr
        ⟨Sum.inl u, Finset.mem_map_of_mem _ (Finset.mem_univ u), rfl⟩)
    have hadj : (completeBipartiteGraph U V).Adj (Sum.inl u) (Sum.inr v) := by simp
    exact le_antisymm hc₁_le (huv ▸ hmin_ge.trans (α.minIncidentColor_le_of_adj hadj))
  have hle : L.seqMin ≤ L.seqMax := L.seqMin_le_seqMax
  rw [hc₁, hc₁_eq]; congr 1; omega

private lemma filter_lt_card_eq_of_downward_closed {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ p q : Fin n, p.val ≤ q.val → q ∈ S → p ∈ S) (p : Fin n) :
    p ∈ S ↔ p.val < S.card := by
  let T : Finset (Fin n) := Finset.univ.filter (fun q : Fin n ↦ q.val < S.card)
  have hS_le : S.card ≤ n := S.card_le_univ.trans (by simp)
  have hT_card : T.card = S.card := by
    have hbij : T = (Finset.range S.card).attach.map
        ⟨fun x ↦ ⟨x.val, (Finset.mem_range.mp x.property).trans_le hS_le⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext q; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hq ↦ ⟨q.val, Finset.mem_range.mpr hq, Fin.eta q _⟩,
        fun ⟨a, ha, hqa⟩ ↦ hqa ▸ Finset.mem_range.mp ha⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hST : S = T := by
    by_cases hsub : S ⊆ T
    · exact Finset.eq_of_subset_of_card_le hsub (by rw [hT_card])
    · obtain ⟨q, hqS, hqT⟩ := Finset.not_subset.mp hsub
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hqT
      have hTS : T ⊂ S := (Finset.ssubset_iff_of_subset fun x hxT ↦
        hdown x q ((Finset.mem_filter.mp hxT).2.le.trans hqT) hqS).mpr
          ⟨q, hqS, by simp [T, not_lt.mpr hqT]⟩
      exact False.elim (ne_of_lt (Finset.card_lt_card hTS) hT_card)
  change p ∈ S ↔ _; rw [hST]; simp [T, hT_card]

private lemma sort_map_univ_eq_of_getElem {n : ℕ} {L : List ℕ} (hL_len : L.length = n)
    (hL_ord : L.Pairwise (· ≤ ·)) {α : Type*} (e : Fin n ↪ α) (f : α → ℕ)
    (hf : ∀ p : Fin n, f (e p) = L[p.val]'(hL_len.symm ▸ p.isLt)) :
    (((Finset.univ : Finset (Fin n)).map e).val.map f).sort (· ≤ ·) = L := by
  have huniv : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := by
    rw [show (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset by ext p; simp,
      List.toFinset_val, List.dedup_eq_self.mpr (List.nodup_finRange n)]
  have hlist : (List.finRange n).map (fun p : Fin n ↦ L[p.val]'(hL_len.symm ▸ p.isLt)) = L :=
    List.ext_getElem (by simp [hL_len]) fun _ _ _ ↦ by simp
  have hmset : (((Finset.univ : Finset (Fin n)).map e).val.map f) = (L : Multiset ℕ) := by
    rw [Finset.map_val, Multiset.map_map, Function.comp_def]; simp_rw [hf]
    rw [huniv, Multiset.map_coe, hlist]
  exact (Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ _).trans hmset)).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hL_ord

private def lseThresh (L : List ℕ) (c : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Fin L.length ↦ L[p.val] ≤ c)).card

private def lseG1Rel (L : List ℕ) (p q : Fin L.length) : Prop :=
  ∃ c ∈ Finset.Ico L.seqMin L.seqMax,
    p.val + q.val + 1 = lseThresh L c ∨ p.val + q.val + 1 = L.length + lseThresh L c

private lemma lseG1Rel_symm {L : List ℕ} (p q : Fin L.length) :
    lseG1Rel L p q ↔ lseG1Rel L q p := by
  simp only [lseG1Rel, add_comm p.val]

private def lseG1 (L : List ℕ) : SimpleGraph (Fin L.length ⊕ Fin L.length) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inr q => lseG1Rel L p q
    | Sum.inr q, Sum.inl p => lseG1Rel L p q
    | _, _ => False
  symm := ⟨by rintro (p | q) (p' | q') h <;> simp_all [lseG1Rel_symm]⟩
  loopless := ⟨by rintro (p | q) <;> simp⟩

private lemma threshold_seq_props {L : List ℕ} (hL : L.IsContinuousSeq) :
    (∀ (c : ℕ) (p : Fin L.length), L[p.val] ≤ c ↔ p.val < lseThresh L c) ∧
    (∀ c ∈ Finset.Ico L.seqMin L.seqMax, 1 ≤ lseThresh L c ∧ lseThresh L c ≤ L.length - 1) ∧
    (∀ c₁ ∈ Finset.Ico L.seqMin L.seqMax, ∀ c₂ ∈ Finset.Ico L.seqMin L.seqMax,
      lseThresh L c₁ = lseThresh L c₂ → c₁ = c₂) := by
  have hn : 0 < L.length := List.length_pos_of_ne_nil hL.1
  have hL0 := hL.isOrderedSeq.getElem_zero_eq_seqMin
  have hLn := hL.isOrderedSeq.getElem_last_eq_seqMax
  have hm_iff : ∀ (c : ℕ) (p : Fin L.length), L[p.val] ≤ c ↔ p.val < lseThresh L c := by
    intro c p
    let S := Finset.univ.filter (fun q : Fin L.length ↦ L[q.val] ≤ c)
    have hdown : ∀ p' q' : Fin L.length, p'.val ≤ q'.val → q' ∈ S → p' ∈ S := by
      intro p' q' hpq hq'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      rcases eq_or_lt_of_le hpq with heq | hlt
      · simpa [heq] using hq'
      · exact (List.pairwise_iff_getElem.mp hL.2.1 p'.val q'.val p'.isLt q'.isLt hlt).trans hq'
    simpa [S, lseThresh] using filter_lt_card_eq_of_downward_closed S hdown p
  have hm_bounds : ∀ c ∈ Finset.Ico L.seqMin L.seqMax,
      1 ≤ lseThresh L c ∧ lseThresh L c ≤ L.length - 1 := by
    intro c hc; rw [Finset.mem_Ico] at hc
    have h0 : L[(⟨0, hn⟩ : Fin L.length).val] ≤ c := by simpa [hL0] using hc.1
    have hlast : ¬ L[(⟨L.length - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin L.length).val] ≤ c := by
      simp [hLn, not_le.mpr hc.2]
    have hnot := mt (hm_iff c ⟨L.length - 1, Nat.sub_lt hn Nat.one_pos⟩).mpr hlast
    exact ⟨Nat.succ_le_of_lt ((hm_iff c ⟨0, hn⟩).mp h0), by omega⟩
  have hm_strict : ∀ c₁ ∈ Finset.Ico L.seqMin L.seqMax, ∀ c₂ ∈ Finset.Ico L.seqMin L.seqMax,
      c₁ < c₂ → lseThresh L c₁ < lseThresh L c₂ := by
    intro c₁ hc₁ c₂ hc₂ hlt; rw [Finset.mem_Ico] at hc₁ hc₂
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem (hL.2.2 (c₁ + 1) (by omega) (by omega))
    exact (not_lt.mp (mt (hm_iff c₁ ⟨i, hi⟩).mpr (by simp [hLi]))).trans_lt
      ((hm_iff c₂ ⟨i, hi⟩).mp (by simp [hLi]; omega))
  refine ⟨hm_iff, hm_bounds, fun c₁ hc₁ c₂ hc₂ heq ↦ ?_⟩
  rcases lt_trichotomy c₁ c₂ with h | h | h
  · exact False.elim (ne_of_lt (hm_strict c₁ hc₁ c₂ hc₂ h) heq)
  · exact h
  · exact False.elim (ne_of_gt (hm_strict c₂ hc₂ c₁ hc₁ h) heq)

private lemma lseG1_adj_inl_inr (L : List ℕ) (p q : Fin L.length) :
    (lseG1 L).Adj (Sum.inl p) (Sum.inr q) ↔ lseG1Rel L p q := Iff.rfl

private lemma lseG1_adj_inr_inl (L : List ℕ) (q p : Fin L.length) :
    (lseG1 L).Adj (Sum.inr q) (Sum.inl p) ↔ lseG1Rel L p q := Iff.rfl

private lemma lseG1_not_adj_inl (L : List ℕ) (p p' : Fin L.length) :
    ¬ (lseG1 L).Adj (Sum.inl p) (Sum.inl p') := id

private lemma lseG1_not_adj_inr (L : List ℕ) (q q' : Fin L.length) :
    ¬ (lseG1 L).Adj (Sum.inr q) (Sum.inr q') := id

private lemma lseG1_le (L : List ℕ) :
    lseG1 L ≤ completeBipartiteGraph (Fin L.length) (Fin L.length) := by
  rintro (p | q) (p' | q') h <;> simp_all [lseG1]

private noncomputable def lseColG1 (L : List ℕ) (p q : Fin L.length) (h : lseG1Rel L p q) : ℕ :=
  if p.val + q.val + 1 < L.length then h.choose else h.choose + L.length

private lemma lseColG1_spec {L : List ℕ} (hL : L.IsContinuousSeq) (p q : Fin L.length)
    (h : lseG1Rel L p q) {c : ℕ} (hc : c ∈ Finset.Ico L.seqMin L.seqMax) :
    (p.val + q.val + 1 = lseThresh L c → lseColG1 L p q h = c) ∧
    (p.val + q.val + 1 = L.length + lseThresh L c → lseColG1 L p q h = c + L.length) := by
  obtain ⟨_, hm_bds, hm_inj⟩ := threshold_seq_props hL
  have hc' := h.choose_spec.1; have hbr' := h.choose_spec.2
  obtain ⟨hm1, hm2⟩ := hm_bds c hc; obtain ⟨hm1', hm2'⟩ := hm_bds h.choose hc'
  refine ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩
  · have hlt : p.val + q.val + 1 < L.length := by omega
    have hceq := hm_inj h.choose hc' c hc (by rcases hbr' with h1 | h2 <;> omega)
    simp only [lseColG1, hlt, ↓reduceIte, hceq]
  · have hnot : ¬ (p.val + q.val + 1 < L.length) := by omega
    have hceq := hm_inj h.choose hc' c hc (by rcases hbr' with h1 | h2 <;> omega)
    simp only [lseColG1, hnot, ↓reduceIte, hceq]

private def lsePartner {L : List ℕ} (hL : L.IsContinuousSeq) (p : Fin L.length) (c : ℕ)
    (hc : c ∈ Finset.Ico L.seqMin L.seqMax) : Fin L.length :=
  if hlt : p.val < lseThresh L c then
    ⟨lseThresh L c - 1 - p.val, by have := ((threshold_seq_props hL).2.1 c hc).2; omega⟩
  else
    ⟨L.length + lseThresh L c - 1 - p.val, by have := ((threshold_seq_props hL).2.1 c hc).2; omega⟩

private lemma lsePartner_val {L : List ℕ} (hL : L.IsContinuousSeq) (p : Fin L.length) (c : ℕ)
    (hc : c ∈ Finset.Ico L.seqMin L.seqMax) :
    (lsePartner hL p c hc).val =
      if p.val < lseThresh L c then lseThresh L c - 1 - p.val
      else L.length + lseThresh L c - 1 - p.val := by
  dsimp only [lsePartner]; split_ifs <;> rfl

private lemma lsePartner_spec {L : List ℕ} (hL : L.IsContinuousSeq) (p : Fin L.length) (c : ℕ)
    (hc : c ∈ Finset.Ico L.seqMin L.seqMax) :
    ∃ h : lseG1Rel L p (lsePartner hL p c hc),
      lseColG1 L p (lsePartner hL p c hc) h =
        if p.val < lseThresh L c then c else c + L.length := by
  have hm1 := ((threshold_seq_props hL).2.1 c hc).1
  by_cases hlt : p.val < lseThresh L c
  · have hsum : p.val + (lsePartner hL p c hc).val + 1 = lseThresh L c := by
      simp only [lsePartner_val, hlt, ↓reduceIte]; omega
    have hadj : lseG1Rel L p (lsePartner hL p c hc) := ⟨c, hc, Or.inl hsum⟩
    exact ⟨hadj, by simp only [hlt, ↓reduceIte, (lseColG1_spec hL _ _ hadj hc).1 hsum]⟩
  · have hsum : p.val + (lsePartner hL p c hc).val + 1 = L.length + lseThresh L c := by
      simp only [lsePartner_val, hlt, ↓reduceIte]; omega
    have hadj : lseG1Rel L p (lsePartner hL p c hc) := ⟨c, hc, Or.inr hsum⟩
    exact ⟨hadj, by simp only [hlt, ↓reduceIte, (lseColG1_spec hL _ _ hadj hc).2 hsum]⟩

private lemma lseG1_degree {L : List ℕ} (hL : L.IsContinuousSeq) [DecidableRel (lseG1 L).Adj]
    (x : Fin L.length ⊕ Fin L.length) : (lseG1 L).degree x = L.seqMax - L.seqMin := by
  have hdeg_inl : ∀ p : Fin L.length, (lseG1 L).degree (Sum.inl p) = L.seqMax - L.seqMin := by
    intro p
    have hset : (lseG1 L).neighborFinset (Sum.inl p) =
        (Finset.Ico L.seqMin L.seqMax).attach.image
          (fun c ↦ Sum.inr (lsePartner hL p c.val c.property)) := by
      ext (p' | q)
      · rw [mem_neighborFinset]; simp [lseG1_not_adj_inl]
      · rw [mem_neighborFinset, lseG1_adj_inl_inr]
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Sum.inr.injEq]
        refine ⟨fun ⟨c, hc, hbr⟩ ↦ ⟨c, hc, Fin.ext ?_⟩,
          fun ⟨c, hc, hq⟩ ↦ hq ▸ (lsePartner_spec hL p c hc).1⟩
        rw [lsePartner_val]
        rcases hbr with h1 | h2
        · have hlt : p.val < lseThresh L c := by omega
          simp only [hlt, ↓reduceIte]; omega
        · have hnot : ¬ (p.val < lseThresh L c) := by have := q.isLt; omega
          simp only [hnot, ↓reduceIte]; omega
    have hinj : Function.Injective (fun c : {x // x ∈ Finset.Ico L.seqMin L.seqMax} ↦
        (Sum.inr (lsePartner hL p c.val c.property) : Fin L.length ⊕ Fin L.length)) := by
      intro c₁ c₂ heq
      have hq : lsePartner hL p c₁.val c₁.property = lsePartner hL p c₂.val c₂.property :=
          Sum.inr.inj heq
      obtain ⟨_, hc1_eq⟩ := lsePartner_spec hL p c₁.val c₁.property
      obtain ⟨_, hc2_eq⟩ := lsePartner_spec hL p c₂.val c₂.property
      have hsame : (if p.val < lseThresh L c₁.val then c₁.val else c₁.val + L.length) =
          (if p.val < lseThresh L c₂.val then c₂.val else c₂.val + L.length) := by
        rw [← hc1_eq, ← hc2_eq]; congr 1
      ext1; have := Finset.mem_Ico.mp c₁.property; have := Finset.mem_Ico.mp c₂.property
      have hk := hL.sub_add_one_le_length; split_ifs at hsame <;> omega
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_image_of_injective _ hinj,
      Finset.card_attach, Nat.card_Ico]
  rcases x with p | q
  · exact hdeg_inl p
  · have hcard : ((lseG1 L).neighborFinset (Sum.inr q)).card =
        ((lseG1 L).neighborFinset (Sum.inl q)).card := by
      refine Finset.card_bij (fun y _ ↦ Equiv.sumComm (Fin L.length) (Fin L.length) y) ?_
        (fun _ _ _ _ h ↦ (Equiv.sumComm _ _).injective h) ?_
      · rintro (p | q') hx
        · rw [mem_neighborFinset] at hx ⊢
          exact (lseG1_adj_inl_inr L q p).mpr
            ((lseG1Rel_symm p q).mp ((lseG1_adj_inr_inl L q p).mp hx))
        · exact False.elim (lseG1_not_adj_inr L q q' ((mem_neighborFinset _ _ _).mp hx))
      · rintro (p | q') hy
        · exact False.elim (lseG1_not_adj_inl L q p ((mem_neighborFinset _ _ _).mp hy))
        · refine ⟨Sum.inl q', (mem_neighborFinset _ _ _).mpr ?_, rfl⟩
          exact (lseG1_adj_inr_inl L q q').mpr ((lseG1Rel_symm q q').mp
            ((lseG1_adj_inl_inr L q q').mp ((mem_neighborFinset _ _ _).mp hy)))
    rw [← card_neighborFinset_eq_degree, hcard, card_neighborFinset_eq_degree, hdeg_inl q]

private lemma exists_lseG2_coloring {L : List ℕ} (hL : L.IsContinuousSeq) :
    let G₂ := completeBipartiteGraph (Fin L.length) (Fin L.length) \ lseG1 L
    ∃ β : G₂.EdgeLabeling (Fin (L.length - (L.seqMax - L.seqMin))),
      G₂.IsProperEdgeColoring β ∧ ∀ x, β.incidentColorSet x = Set.univ := by
  classical
  have : Nonempty (Fin L.length) := ⟨⟨0, List.length_pos_of_ne_nil hL.1⟩⟩
  let G := completeBipartiteGraph (Fin L.length) (Fin L.length)
  let r₂ := L.length - (L.seqMax - L.seqMin)
  let G₂ := G \ lseG1 L
  have hG₂_reg : G₂.IsRegularOfDegree r₂ := fun x ↦ by
    have hsub : (lseG1 L).neighborFinset x ⊆ G.neighborFinset x := fun y hy ↦
      (G.mem_neighborFinset x y).mpr (lseG1_le L (((lseG1 L).mem_neighborFinset x y).mp hy))
    have hneigh : G₂.neighborFinset x = G.neighborFinset x \ (lseG1 L).neighborFinset x := by
      ext y; simp [G₂, mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hneigh, Finset.card_sdiff_of_subset hsub,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, lseG1_degree hL x]
    rcases x with p | q <;>
      [rw [degree_completeBipartiteGraph_inl, Fintype.card_fin];
       rw [degree_completeBipartiteGraph_inr, Fintype.card_fin]]
  have hG₂_bip : G₂.IsBipartite :=
    (IsBipartite.completeBipartiteGraph (Fin L.length) (Fin L.length)).mono_left sdiff_le
  have hcol := hG₂_bip.colorable_lineGraph_maxDegree
  rw [hG₂_reg.maxDegree_eq] at hcol
  obtain ⟨β, hβ⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  exact ⟨β, hβ, fun x ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
        hβ.ncard_incidentColorSet_eq_degree x, hG₂_reg x]) Set.finite_univ⟩

private lemma exists_balanced_fin_lse_eq {L : List ℕ} (hL : L.IsContinuousSeq) :
    ∃ α : (completeBipartiteGraph (Fin L.length) (Fin L.length)).EdgeLabeling ℕ,
      (completeBipartiteGraph (Fin L.length) (Fin L.length)).IsIntervalEdgeColoring
        (L.seqMax - L.seqMin + L.length) α ∧
      α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inl) = L ∧
      α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inr) = L := by
  classical
  set n : ℕ := L.length; have hn : 0 < n := List.length_pos_of_ne_nil hL.1
  set l₁ : ℕ := L.seqMin; set lk : ℕ := L.seqMax
  have hl_le : l₁ ≤ lk := L.seqMin_le_seqMax; have hk_le := hL.sub_add_one_le_length
  obtain ⟨hm_iff, hm_bds, _⟩ := threshold_seq_props hL
  obtain ⟨β, _, hβ_inc⟩ := exists_lseG2_coloring hL
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let f : Fin n → Fin n → ℕ := fun p q ↦
    if h1 : lseG1Rel L p q then lseColG1 L p q h1
    else lk + (β ⟨s(Sum.inl p, Sum.inr q), ⟨by simp, h1⟩⟩).val
  have hmem_col : ∀ p q : Fin n, f p q ∈ Set.Ico L[p.val] (L[p.val] + n) ∧
      f p q ∈ Set.Ico L[q.val] (L[q.val] + n) := fun p q ↦ by
    have hp1 := List.seqMin_le_of_mem (List.getElem_mem (l := L) p.isLt)
    have hp2 := List.le_seqMax_of_mem (List.getElem_mem (l := L) p.isLt)
    have hq1 := List.seqMin_le_of_mem (List.getElem_mem (l := L) q.isLt)
    have hq2 := List.le_seqMax_of_mem (List.getElem_mem (l := L) q.isLt)
    dsimp only [f]; split_ifs with h1
    · rcases h1 with ⟨c, hc, hbr⟩
      have h1' : lseG1Rel L p q := ⟨c, hc, hbr⟩; have := Finset.mem_Ico.mp hc
      rcases hbr with hsum | hsum
      · rw [(lseColG1_spec hL p q h1' hc).1 hsum]
        have := (hm_iff c p).mpr (by omega); have := (hm_iff c q).mpr (by omega)
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · rw [(lseColG1_spec hL p q h1' hc).2 hsum]
        have := not_le.mp (mt (hm_iff c p).mp (by have := q.isLt; omega))
        have := not_le.mp (mt (hm_iff c q).mp (by have := p.isLt; omega))
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · have hv := (β ⟨s(Sum.inl p, Sum.inr q), ⟨by simp, h1⟩⟩).isLt
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hsurj : ∀ (isRight : Bool) (p : Fin n) (d : ℕ), d ∈ Set.Ico L[p.val] (L[p.val] + n) →
      ∃ q : Fin n, (if isRight then f q p else f p q) = d := by
    intro isRight p d ⟨hd1, hd2⟩
    have hp1 := List.seqMin_le_of_mem (List.getElem_mem (l := L) p.isLt)
    have hp2 := List.le_seqMax_of_mem (List.getElem_mem (l := L) p.isLt)
    by_cases hd_lk : d < lk
    · have hc : d ∈ Finset.Ico l₁ lk := Finset.mem_Ico.mpr ⟨by omega, hd_lk⟩
      have hlt : p.val < lseThresh L d := (hm_iff d p).mp hd1
      have hsum : p.val + (lsePartner hL p d hc).val + 1 = lseThresh L d := by
        simp only [lsePartner_val, hlt, ↓reduceIte]; omega
      refine ⟨lsePartner hL p d hc, ?_⟩
      cases isRight
      · have h1 : lseG1Rel L p (lsePartner hL p d hc) := ⟨d, hc, Or.inl hsum⟩
        simp [f, h1, (lseColG1_spec hL _ _ h1 hc).1 hsum]
      · have h1 : lseG1Rel L (lsePartner hL p d hc) p := ⟨d, hc, Or.inl (by omega)⟩
        simp [f, h1, (lseColG1_spec hL _ _ h1 hc).1 (by omega)]
    · by_cases hd_mid : d < l₁ + n
      · cases isRight
        · obtain ⟨w, hw, hβ_eq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
            ((hβ_inc (Sum.inl p)).symm ▸ Set.mem_univ (⟨d - lk, by omega⟩ : Fin (n - (lk - l₁))))
          have hwG : G.Adj (Sum.inl p) w := hw.1
          cases w with
          | inl _ => simp [G] at hwG
          | inr q =>
            have hnot : ¬ lseG1Rel L p q := hw.2
            have hv : (β ⟨s(Sum.inl p, Sum.inr q), hw⟩).val = d - lk := congrArg Fin.val hβ_eq
            refine ⟨q, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte, f, hnot, ↓reduceDIte, hv]; omega
        · obtain ⟨w, hw, hβ_eq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
            ((hβ_inc (Sum.inr p)).symm ▸ Set.mem_univ (⟨d - lk, by omega⟩ : Fin (n - (lk - l₁))))
          have hwG : G.Adj (Sum.inr p) w := hw.1
          cases w with
          | inr _ => simp [G] at hwG
          | inl q =>
            have hnot : ¬ lseG1Rel L q p := hw.2
            have hsym : β ⟨s(Sum.inl q, Sum.inr p), hw.symm⟩ =
                β.get (Sum.inr p) (Sum.inl q) hw := by
              rw [EdgeLabeling.get_comm, EdgeLabeling.get_eq]
            have hv : (β ⟨s(Sum.inl q, Sum.inr p), hw.symm⟩).val = d - lk :=
              congrArg Fin.val (hsym.trans hβ_eq)
            refine ⟨q, ?_⟩
            simp only [↓reduceIte, f, hnot, ↓reduceDIte, hv]; omega
      · have hc : d - n ∈ Finset.Ico l₁ lk := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hnot : ¬ (p.val < lseThresh L (d - n)) := mt (hm_iff (d - n) p).mpr (by omega)
        have hsum : p.val + (lsePartner hL p (d - n) hc).val + 1 = n + lseThresh L (d - n) := by
          simp only [lsePartner_val, hnot, ↓reduceIte]; have := (hm_bds (d - n) hc).1; omega
        refine ⟨lsePartner hL p (d - n) hc, ?_⟩
        cases isRight
        · have h1 : lseG1Rel L p (lsePartner hL p (d - n) hc) := ⟨d - n, hc, Or.inr hsum⟩
          simp only [Bool.false_eq_true, ↓reduceIte, f, h1, ↓reduceDIte,
            (lseColG1_spec hL _ _ h1 hc).2 hsum]; omega
        · have h1 : lseG1Rel L (lsePartner hL p (d - n) hc) p := ⟨d - n, hc, Or.inr (by omega)⟩
          simp only [↓reduceIte, f, h1, ↓reduceDIte,
            (lseColG1_spec hL _ _ h1 hc).2 (by omega)]; omega
  have hf_range : ∀ p : Fin n, Set.range (f p) = Set.Ico L[p.val] (L[p.val] + n) := fun p ↦ by
    ext d; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (hmem_col p q).1, fun hd ↦ by simpa using hsurj false p d hd⟩
  have hf_col_range : ∀ q : Fin n, Set.range (fun p ↦ f p q) = Set.Ico L[q.val] (L[q.val] + n) :=
    fun q ↦ by
      ext d; exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (hmem_col p q).2, fun hd ↦ by simpa using hsurj true q d hd⟩
  let α : G.EdgeLabeling ℕ := mkBipLabeling f
  have hα_range : Set.range α = Set.Ico l₁ (l₁ + (lk - l₁ + n)) := by
    rw [range_mkBipLabeling, show l₁ + (lk - l₁ + n) = lk + n by omega]
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    refine ⟨fun ⟨p, q, h⟩ ↦ ?_, fun ⟨hd1, hd2⟩ ↦ ?_⟩
    · have hmem := h ▸ (hmem_col p q).1; rw [Set.mem_Ico] at hmem
      have := List.seqMin_le_of_mem (List.getElem_mem (l := L) p.isLt)
      have := List.le_seqMax_of_mem (List.getElem_mem (l := L) p.isLt); omega
    · by_cases hd_low : d < l₁ + n
      · obtain ⟨q, hq⟩ := (hf_range ⟨0, hn⟩).symm ▸ (show d ∈ Set.Ico L[0] (L[0] + n) by
          rw [Set.mem_Ico, hL.isOrderedSeq.getElem_zero_eq_seqMin]; exact ⟨hd1, hd_low⟩)
        exact ⟨⟨0, hn⟩, q, hq⟩
      · obtain ⟨q, hq⟩ := (hf_range ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).symm ▸
          (show d ∈ Set.Ico L[n - 1] (L[n - 1] + n) by
            rw [Set.mem_Ico, hL.isOrderedSeq.getElem_last_eq_seqMax]; exact ⟨by omega, hd2⟩)
        exact ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, q, hq⟩
  refine ⟨α, ⟨isProperEdgeColoring_mkBipLabeling (by simpa using hf_range)
    (by simpa using hf_col_range), ⟨l₁, hα_range⟩, ?_⟩, ?_, ?_⟩
  · rintro (p | q) <;>
      [rw [incidentColorSet_mkBipLabeling_inl, hf_range];
       rw [incidentColorSet_mkBipLabeling_inr, hf_col_range]] <;> exact Set.ordConnected_Ico
  · rw [EdgeLabeling.lowerSpectralEdge_def]
    refine sort_map_univ_eq_of_getElem rfl hL.2.1 Function.Embedding.inl
      α.minIncidentColor fun p ↦ ?_
    change α.minIncidentColor (Sum.inl p) = L[p.val]
    rw [EdgeLabeling.minIncidentColor_def, incidentColorSet_mkBipLabeling_inl, hf_range,
      sInf_Ico_add hn]
  · rw [EdgeLabeling.lowerSpectralEdge_def]
    refine sort_map_univ_eq_of_getElem rfl hL.2.1 Function.Embedding.inr
      α.minIncidentColor fun q ↦ ?_
    change α.minIncidentColor (Sum.inr q) = L[q.val]
    rw [EdgeLabeling.minIncidentColor_def, incidentColorSet_mkBipLabeling_inr, hf_col_range,
      sInf_Ico_add hn]

/-- **Prescribed lower spectral edge lemma on `K_{n,n}`.** For any continuous sequence `L : List ℕ`
and finite vertex types `U, V` with `Fintype.card U = L.length` and `Fintype.card V = L.length`,
`completeBipartiteGraph U V` admits an interval `(L.seqMax - L.seqMin + L.length)`-coloring whose
lower spectral edges on both parts equal `L`. -/
theorem exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq
    {U V : Type*} [Fintype U] [Fintype V] {L : List ℕ}
    (hU : Fintype.card U = L.length) (hV : Fintype.card V = L.length) (hL : L.IsContinuousSeq) :
    ∃ α : (completeBipartiteGraph U V).EdgeLabeling ℕ,
      (completeBipartiteGraph U V).IsIntervalEdgeColoring (L.seqMax - L.seqMin + L.length) α ∧
      α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inl) = L ∧
      α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inr) = L := by
  obtain ⟨α₀, hα₀, hlse_l, hlse_r⟩ := exists_balanced_fin_lse_eq hL
  let iso := completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hU) (Fintype.equivFinOfCardEq hV)
  refine ⟨α₀.pullback iso.toHom, hα₀.pullback_iso iso, ?_, ?_⟩
  · rw [α₀.lowerSpectralEdge_pullback_iso iso]
    have hmap : (Finset.univ.map Function.Embedding.inl : Finset (U ⊕ V)).map
        iso.toEquiv.toEmbedding = Finset.univ.map Function.Embedding.inl := by
      ext x; cases x <;> simp [iso, completeBipartiteGraphCongr]
    rw [hmap, hlse_l]
  · rw [α₀.lowerSpectralEdge_pullback_iso iso]
    have hmap : (Finset.univ.map Function.Embedding.inr : Finset (U ⊕ V)).map
        iso.toEquiv.toEmbedding = Finset.univ.map Function.Embedding.inr := by
      ext x; cases x <;> simp [iso, completeBipartiteGraphCongr]
    rw [hmap, hlse_r]

end BipartiteHelpers

/-! ### Kamalian's complete bipartite interval-coloring theorem -/

section CompleteBipartite

/-- Explicit `(Fintype.card U + Fintype.card V - 1)`-color interval edge coloring of
`completeBipartiteGraph U V` sending `{Sum.inl u, Sum.inr v}` to
`(Fintype.equivFin U u).val + (Fintype.equivFin V v).val + 1`. -/
noncomputable def completeBipartiteMaxColoring (U V : Type*) [Fintype U] [Fintype V] :
    (completeBipartiteGraph U V).EdgeLabeling ℕ :=
  mkBipLabeling fun u v ↦ (Fintype.equivFin U u).val + (Fintype.equivFin V v).val + 1

@[simp]
lemma completeBipartiteMaxColoring_get_inl_inr {U V : Type*} [Fintype U] [Fintype V]
    (u : U) (v : V) (h : (completeBipartiteGraph U V).Adj (Sum.inl u) (Sum.inr v)) :
    (completeBipartiteMaxColoring U V).get (Sum.inl u) (Sum.inr v) h =
      (Fintype.equivFin U u).val + (Fintype.equivFin V v).val + 1 := rfl

@[simp]
lemma completeBipartiteMaxColoring_get_inr_inl {U V : Type*} [Fintype U] [Fintype V]
    (v : V) (u : U) (h : (completeBipartiteGraph U V).Adj (Sum.inr v) (Sum.inl u)) :
    (completeBipartiteMaxColoring U V).get (Sum.inr v) (Sum.inl u) h =
      (Fintype.equivFin U u).val + (Fintype.equivFin V v).val + 1 := rfl

private lemma range_add_equivFin {α : Type*} [Fintype α] (k : ℕ) :
    Set.range (fun x : α ↦ k + (Fintype.equivFin α x).val) = Set.Ico k (k + Fintype.card α) := by
  ext c; simp only [Set.mem_range, Set.mem_Ico]
  exact ⟨fun ⟨x, _⟩ ↦ ⟨by omega, by have := (Fintype.equivFin α x).isLt; omega⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(Fintype.equivFin α).symm ⟨c - k, by omega⟩, by simp; omega⟩⟩

private lemma range_maxColoring_inl {U V : Type*} [Fintype U] [Fintype V] (u : U) :
    Set.range (fun v : V ↦ (Fintype.equivFin U u).val + (Fintype.equivFin V v).val + 1) =
      Set.Ico ((Fintype.equivFin U u).val + 1)
        ((Fintype.equivFin U u).val + 1 + Fintype.card V) := by
  simpa [add_assoc, add_comm, add_left_comm] using
    range_add_equivFin (α := V) ((Fintype.equivFin U u).val + 1)

private lemma range_maxColoring_inr {U V : Type*} [Fintype U] [Fintype V] (v : V) :
    Set.range (fun u : U ↦ (Fintype.equivFin U u).val + (Fintype.equivFin V v).val + 1) =
      Set.Ico ((Fintype.equivFin V v).val + 1)
        ((Fintype.equivFin V v).val + 1 + Fintype.card U) := by
  simpa [add_assoc, add_comm, add_left_comm] using
    range_add_equivFin (α := U) ((Fintype.equivFin V v).val + 1)

/-- `completeBipartiteMaxColoring U V` is a normalized interval
`(Fintype.card U + Fintype.card V - 1)`-coloring of `completeBipartiteGraph U V` when `U` and `V`
are nonempty. -/
theorem isNormalizedIntervalEdgeColoring_completeBipartiteMaxColoring {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    (completeBipartiteGraph U V).IsNormalizedIntervalEdgeColoring
      (Fintype.card U + Fintype.card V - 1) (completeBipartiteMaxColoring U V) := by
  have hm : 0 < Fintype.card U := Fintype.card_pos; have hn : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨isProperEdgeColoring_mkBipLabeling range_maxColoring_inl range_maxColoring_inr, ?_, ?_⟩
  · rw [completeBipartiteMaxColoring, range_mkBipLabeling]
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    refine ⟨fun ⟨u, v, _⟩ ↦ ?_, fun ⟨hc1, hc2⟩ ↦ ?_⟩
    · have := (Fintype.equivFin U u).isLt; have := (Fintype.equivFin V v).isLt; omega
    · by_cases hcn : c ≤ Fintype.card V
      · exact ⟨(Fintype.equivFin U).symm ⟨0, hm⟩, (Fintype.equivFin V).symm ⟨c - 1, by omega⟩,
          by simp; omega⟩
      · exact ⟨(Fintype.equivFin U).symm ⟨c - Fintype.card V, by omega⟩,
          (Fintype.equivFin V).symm ⟨Fintype.card V - 1, by omega⟩, by simp; omega⟩
  · rintro (u | v)
    · rw [completeBipartiteMaxColoring, incidentColorSet_mkBipLabeling_inl, range_maxColoring_inl]
      exact Set.ordConnected_Ico
    · rw [completeBipartiteMaxColoring, incidentColorSet_mkBipLabeling_inr, range_maxColoring_inr]
      exact Set.ordConnected_Ico

/-- The maximum entry of `(completeBipartiteMaxColoring U V).upperSpectralEdge Finset.univ` equals
`Fintype.card U + Fintype.card V - 1`. -/
theorem seqMax_upperSpectralEdge_completeBipartiteMaxColoring {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    ((completeBipartiteMaxColoring U V).upperSpectralEdge Finset.univ).seqMax =
      Fintype.card U + Fintype.card V - 1 := by
  have hm : 0 < Fintype.card U := Fintype.card_pos; have hn : 0 < Fintype.card V := Fintype.card_pos
  exact EdgeLabeling.seqMax_upperSpectralEdge_univ_eq (by omega)
    isNormalizedIntervalEdgeColoring_completeBipartiteMaxColoring

/-- The global upper spectral edge of `completeBipartiteMaxColoring U V` is a continuous sequence.
-/
theorem isContinuousSeq_upperSpectralEdge_completeBipartiteMaxColoring {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    ((completeBipartiteMaxColoring U V).upperSpectralEdge Finset.univ).IsContinuousSeq := by
  have hm : 0 < Fintype.card U := Fintype.card_pos; have hn : 0 < Fintype.card V := Fintype.card_pos
  have hmax_inl : ∀ u : U, (completeBipartiteMaxColoring U V).maxIncidentColor (Sum.inl u) =
      (Fintype.equivFin U u).val + Fintype.card V := fun u ↦ by
    rw [EdgeLabeling.maxIncidentColor_def, completeBipartiteMaxColoring,
      incidentColorSet_mkBipLabeling_inl, range_maxColoring_inl, sSup_Ico_add hn]; omega
  have hmax_inr : ∀ v : V, (completeBipartiteMaxColoring U V).maxIncidentColor (Sum.inr v) =
      (Fintype.equivFin V v).val + Fintype.card U := fun v ↦ by
    rw [EdgeLabeling.maxIncidentColor_def, completeBipartiteMaxColoring,
      incidentColorSet_mkBipLabeling_inr, range_maxColoring_inr, sSup_Ico_add hm]; omega
  have hne : (completeBipartiteMaxColoring U V).upperSpectralEdge Finset.univ ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, EdgeLabeling.length_upperSpectralEdge, Finset.card_univ,
      Fintype.card_sum]; omega
  have hmin_ge : min (Fintype.card U) (Fintype.card V) ≤
      ((completeBipartiteMaxColoring U V).upperSpectralEdge Finset.univ).seqMin := by
    obtain ⟨w, _, hw⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp (List.seqMin_mem hne)
    rw [← hw]; rcases w with u | v <;> [rw [hmax_inl u]; rw [hmax_inr v]] <;> omega
  refine ⟨hne, (completeBipartiteMaxColoring U V).pairwise_le_upperSpectralEdge Finset.univ,
    fun x hx1 hx2 ↦ ?_⟩
  rw [seqMax_upperSpectralEdge_completeBipartiteMaxColoring] at hx2
  have := hmin_ge.trans hx1; rw [EdgeLabeling.mem_upperSpectralEdge_iff]
  by_cases hxn : Fintype.card V ≤ x
  · let u := (Fintype.equivFin U).symm ⟨x - Fintype.card V, by omega⟩
    exact ⟨Sum.inl u, Finset.mem_univ _, by rw [hmax_inl u]; simp [u]; omega⟩
  · let v := (Fintype.equivFin V).symm ⟨x - Fintype.card U, by omega⟩
    exact ⟨Sum.inr v, Finset.mem_univ _, by rw [hmax_inr v]; simp [v]; omega⟩

/-- Every complete bipartite graph `completeBipartiteGraph U V` with finite nonempty parts `U` and
`V` is interval colorable. -/
theorem isIntervalColorable_completeBipartiteGraph {U V : Type*} [Finite U] [Finite V]
    [Nonempty U] [Nonempty V] : (completeBipartiteGraph U V).IsIntervalColorable := by
  have : Fintype U := Fintype.ofFinite U; have : Fintype V := Fintype.ofFinite V
  have hm : 0 < Fintype.card U := Fintype.card_pos; have hn : 0 < Fintype.card V := Fintype.card_pos
  exact ⟨Fintype.card U + Fintype.card V - 1, by omega, completeBipartiteMaxColoring U V,
    isNormalizedIntervalEdgeColoring_completeBipartiteMaxColoring.isIntervalEdgeColoring⟩

private lemma le_card_add_card_sub_one_of_isIntervalEdgeColoring {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] {t : ℕ} (ht : 0 < t)
    {α : (completeBipartiteGraph U V).EdgeLabeling ℕ}
    (hα : (completeBipartiteGraph U V).IsIntervalEdgeColoring t α) :
    t ≤ Fintype.card U + Fintype.card V - 1 := by
  classical
  obtain ⟨c₁, hc₁⟩ := hα.exists_range_eq_Ico
  obtain ⟨u₀, v₀, hmin_edge⟩ := exists_inl_inr_of_mem_range (α := α) (c := c₁)
    (by rw [hc₁]; exact ⟨le_rfl, by omega⟩)
  obtain ⟨u₁, v₁, hmax_edge⟩ := exists_inl_inr_of_mem_range (α := α) (c := c₁ + t - 1)
    (by rw [hc₁, Set.mem_Ico]; omega)
  let c_mid := α.get (Sum.inl u₀) (Sum.inr v₁) (by simp)
  have hu₀_min : α.minIncidentColor (Sum.inl u₀) ≤ c₁ :=
    hmin_edge ▸ α.minIncidentColor_le_of_adj (show _ from by simp)
  have hu₀_max : c_mid ≤ α.maxIncidentColor (Sum.inl u₀) :=
    α.le_maxIncidentColor_of_adj (by simp) (hα.finite_incidentColorSet _)
  have hu₀_span : α.maxIncidentColor (Sum.inl u₀) + 1 =
      α.minIncidentColor (Sum.inl u₀) + Fintype.card V := by
    rw [hα.maxIncidentColor_add_one_eq (not_isIsolated_completeBipartiteGraph_inl u₀),
      degree_completeBipartiteGraph_inl]
  have hv₁_min : α.minIncidentColor (Sum.inr v₁) ≤ c_mid := by
    have hcomm : α.get (Sum.inr v₁) (Sum.inl u₀) (by simp) = c_mid :=
      EdgeLabeling.get_comm (Sum.inl u₀) (Sum.inr v₁) (by simp)
    exact hcomm ▸ α.minIncidentColor_le_of_adj (by simp)
  have hv₁_max : c₁ + t - 1 ≤ α.maxIncidentColor (Sum.inr v₁) := by
    have hcomm : α.get (Sum.inr v₁) (Sum.inl u₁) (by simp) = c₁ + t - 1 := by
      rw [EdgeLabeling.get_comm]; exact hmax_edge
    exact hcomm ▸ α.le_maxIncidentColor_of_adj (by simp) (hα.finite_incidentColorSet _)
  have hv₁_span : α.maxIncidentColor (Sum.inr v₁) + 1 =
      α.minIncidentColor (Sum.inr v₁) + Fintype.card U := by
    rw [hα.maxIncidentColor_add_one_eq (not_isIsolated_completeBipartiteGraph_inr v₁),
      degree_completeBipartiteGraph_inr]
  omega

/-- **Kamalian's maximum span formula for `K_{m,n}`.** For finite nonempty vertex types `U` and
`V`, `W(K_{m,n}) = Fintype.card U + Fintype.card V - 1`. -/
theorem maxIntervalColors_completeBipartiteGraph {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] :
    (completeBipartiteGraph U V).maxIntervalColors = Fintype.card U + Fintype.card V - 1 := by
  have hm : 0 < Fintype.card U := Fintype.card_pos; have hn : 0 < Fintype.card V := Fintype.card_pos
  refine le_antisymm ?_ (IsIntervalColorable.le_maxIntervalColors (by omega)
    isNormalizedIntervalEdgeColoring_completeBipartiteMaxColoring.isIntervalEdgeColoring)
  obtain ⟨ht, _, hα⟩ :=
    (isIntervalColorable_completeBipartiteGraph (U := U) (V := V)).maxIntervalColors_mem
  exact le_card_add_card_sub_one_of_isIntervalEdgeColoring ht hα

/-! #### Cyclotomic / geometric-sum polynomial lower bound on `w(K_{m,n})` -/

private noncomputable def geomPoly (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℚ) ^ i

private lemma geomPoly_def (k : ℕ) :
    geomPoly k = ∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℚ) ^ i := rfl

private lemma geomPoly_add (p q : ℕ) :
    geomPoly (p + q) = geomPoly p + Polynomial.X ^ p * geomPoly q := by
  simp only [geomPoly, Finset.sum_range_add, Finset.mul_sum, ← pow_add]

private lemma geomPoly_mul (k d : ℕ) :
    geomPoly (k * d) = (geomPoly k).comp (Polynomial.X ^ d) * geomPoly d := by
  induction k with
  | zero => simp [geomPoly]
  | succ k ih =>
    have hsucc : geomPoly (k + 1) = geomPoly k + Polynomial.X ^ k := by
      rw [geomPoly_def, Finset.sum_range_succ, ← geomPoly_def]
    rw [Nat.succ_mul, geomPoly_add, ih, hsucc, Polynomial.add_comp, Polynomial.X_pow_comp,
      ← pow_mul, mul_comm d k, add_mul]

private lemma coeff_X_pow_mul_geomPoly (r k c : ℕ) :
    (Polynomial.X ^ r * geomPoly k).coeff c = if r ≤ c ∧ c < r + k then 1 else 0 := by
  rw [geomPoly_def, Finset.mul_sum]
  simp_rw [← pow_add]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (c - r)]
    · have heq : r + (c - r) = c := by omega
      simp [heq]
    · intro i _ hne
      have hne' : c ≠ r + i := by omega
      simp [hne']
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hne : c ≠ r + i := by omega
    simp [hne]

private lemma isCoprime_geomPoly_X_pow {p : ℕ} (hp : 0 < p) :
    IsCoprime (geomPoly p) ((Polynomial.X : Polynomial ℚ) ^ p) := by
  refine IsCoprime.pow_right ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  refine ⟨1, -geomPoly k, ?_⟩
  have hsucc : geomPoly (k + 1) = Polynomial.X * geomPoly k + 1 := by
    rw [geomPoly_def, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum, ← geomPoly_def]
  rw [hsucc]; ring

private lemma isCoprime_geomPoly_step {p q : ℕ} (hlt : p < q) (hp : 0 < p)
    (hih : IsCoprime (geomPoly p) (geomPoly (q - p))) : IsCoprime (geomPoly p) (geomPoly q) := by
  obtain ⟨u, v, huv⟩ := (isCoprime_geomPoly_X_pow hp).mul_right hih
  have hsplit : geomPoly q = geomPoly p + Polynomial.X ^ p * geomPoly (q - p) := by
    conv_lhs => rw [← Nat.add_sub_of_le hlt.le]
    exact geomPoly_add p (q - p)
  exact ⟨u - v, v, by rw [hsplit]; linear_combination huv⟩

private lemma isCoprime_geomPoly_of_coprime :
    ∀ s : ℕ, ∀ {p q : ℕ}, p + q = s → 0 < p → 0 < q → Nat.Coprime p q →
      IsCoprime (geomPoly p) (geomPoly q) := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p q hs hp hq hcop
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · refine isCoprime_geomPoly_step hlt hp (ih (p + (q - p)) (by omega) rfl hp
        (Nat.sub_pos_of_lt hlt) ?_)
      rw [← Nat.add_sub_of_le hlt.le] at hcop; exact Nat.coprime_self_add_right.mp hcop
    · have hp1 : p = 1 := by simpa [Nat.Coprime, Nat.gcd_self] using hcop
      subst hp1; rw [show geomPoly 1 = 1 by simp [geomPoly]]; exact isCoprime_one_left
    · refine (isCoprime_geomPoly_step hgt hq (ih (q + (p - q)) (by omega) rfl hq
        (Nat.sub_pos_of_lt hgt) ?_)).symm
      have hsym := hcop.symm; rw [← Nat.add_sub_of_le hgt.le] at hsym
      exact Nat.coprime_self_add_right.mp hsym

private lemma card_add_card_sub_gcd_le_of_isIntervalEdgeColoring {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] {t : ℕ} (ht : 0 < t)
    {α₀ : (completeBipartiteGraph U V).EdgeLabeling ℕ}
    (hα₀ : (completeBipartiteGraph U V).IsIntervalEdgeColoring t α₀) :
    Fintype.card U + Fintype.card V - Nat.gcd (Fintype.card U) (Fintype.card V) ≤ t := by
  classical
  obtain ⟨α, hα⟩ := hα₀.exists_isNormalizedIntervalEdgeColoring ht
  set m := Fintype.card U; set n := Fintype.card V; set d := Nat.gcd m n
  have hm : 0 < m := Fintype.card_pos; have hn : 0 < n := Fintype.card_pos
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  let a : U → ℕ := fun u ↦ α.minIncidentColor (Sum.inl u) - 1
  let b : V → ℕ := fun v ↦ α.minIncidentColor (Sum.inr v) - 1
  have ha_bound : ∀ u : U, n ≤ t ∧ a u ≤ t - n := fun u ↦ by
    have h1 := hα.one_le_minIncidentColor (not_isIsolated_completeBipartiteGraph_inl u)
    have h2 := hα.maxIncidentColor_le (Sum.inl u)
    have h3 : α.maxIncidentColor (Sum.inl u) + 1 = α.minIncidentColor (Sum.inl u) + n := by
      rw [hα.isIntervalEdgeColoring.maxIncidentColor_add_one_eq
        (not_isIsolated_completeBipartiteGraph_inl u), degree_completeBipartiteGraph_inl]
    dsimp only [a]; omega
  obtain ⟨u_any⟩ := ‹Nonempty U›; have hn_le_t : n ≤ t := (ha_bound u_any).1
  have ha_mem : ∀ (u : U) (c : ℕ),
      (a u ≤ c ∧ c < a u + n) ↔ c + 1 ∈ α.incidentColorSet (Sum.inl u) := fun u c ↦ by
    have hu := not_isIsolated_completeBipartiteGraph_inl (V := V) u
    have h1 := hα.one_le_minIncidentColor hu
    have h3 : α.maxIncidentColor (Sum.inl u) + 1 = α.minIncidentColor (Sum.inl u) + n := by
      rw [hα.isIntervalEdgeColoring.maxIncidentColor_add_one_eq hu,
        degree_completeBipartiteGraph_inl]
    rw [hα.isIntervalEdgeColoring.incidentColorSet_eq_Icc hu, Set.mem_Icc]; dsimp only [a]; omega
  have hb_mem : ∀ (v : V) (c : ℕ),
      (b v ≤ c ∧ c < b v + m) ↔ c + 1 ∈ α.incidentColorSet (Sum.inr v) := fun v c ↦ by
    have hv := not_isIsolated_completeBipartiteGraph_inr (U := U) v
    have h1 := hα.one_le_minIncidentColor hv
    have h3 : α.maxIncidentColor (Sum.inr v) + 1 = α.minIncidentColor (Sum.inr v) + m := by
      rw [hα.isIntervalEdgeColoring.maxIncidentColor_add_one_eq hv,
        degree_completeBipartiteGraph_inr]
    rw [hα.isIntervalEdgeColoring.incidentColorSet_eq_Icc hv, Set.mem_Icc]; dsimp only [b]; omega
  have hcount : ∀ c : ℕ,
      (Finset.univ.filter (fun u : U ↦ a u ≤ c ∧ c < a u + n)).card =
      (Finset.univ.filter (fun v : V ↦ b v ≤ c ∧ c < b v + m)).card := by
    intro c
    let E := Finset.univ.filter
      (fun p : U × V ↦ α.get (Sum.inl p.1) (Sum.inr p.2) (by simp) = c + 1)
    have hL : E.card = (Finset.univ.filter (fun u : U ↦ a u ≤ c ∧ c < a u + n)).card := by
      have hbij : E.image Prod.fst = Finset.univ.filter (fun u : U ↦ a u ≤ c ∧ c < a u + n) := by
        ext u; simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, ha_mem, EdgeLabeling.mem_incidentColorSet_iff]
        refine ⟨fun ⟨u', v, hv, hu'⟩ ↦ hu' ▸ ⟨Sum.inr v, by simp, hv⟩, ?_⟩
        rintro ⟨w, hw, hg⟩; cases w with | inl _ => simp at hw | inr v => exact ⟨u, v, hg, rfl⟩
      have hinj : Set.InjOn Prod.fst (E : Set (U × V)) := fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h ↦ by
        dsimp only at h; subst h
        simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext rfl (Sum.inr.inj (isProperEdgeColoring_iff_forall_adj.mp hα.1
          (Sum.inl u₁) (Sum.inr v₁) (Sum.inr v₂) (by simp) (by simp) (h₁.trans h₂.symm)))
      rw [← hbij, Finset.card_image_of_injOn hinj]
    have hR : E.card = (Finset.univ.filter (fun v : V ↦ b v ≤ c ∧ c < b v + m)).card := by
      have hbij : E.image Prod.snd = Finset.univ.filter (fun v : V ↦ b v ≤ c ∧ c < b v + m) := by
        ext v; simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, hb_mem, EdgeLabeling.mem_incidentColorSet_iff]
        refine ⟨fun ⟨u, v', hv', hv_eq⟩ ↦
          hv_eq ▸ ⟨Sum.inl u, by simp, by rw [EdgeLabeling.get_comm]; exact hv'⟩, ?_⟩
        rintro ⟨w, hw, hg⟩; cases w with
        | inr _ => simp at hw
        | inl u => exact ⟨u, v, by rw [← EdgeLabeling.get_comm]; exact hg, rfl⟩
      have hinj : Set.InjOn Prod.snd (E : Set (U × V)) := fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h ↦ by
        dsimp only at h; subst h
        simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have h₁' : α.get (Sum.inr v₁) (Sum.inl u₁) (by simp) = c + 1 := by
          rw [EdgeLabeling.get_comm]; exact h₁
        have h₂' : α.get (Sum.inr v₁) (Sum.inl u₂) (by simp) = c + 1 := by
          rw [EdgeLabeling.get_comm]; exact h₂
        exact Prod.ext (Sum.inl.inj (isProperEdgeColoring_iff_forall_adj.mp hα.1
          (Sum.inr v₁) (Sum.inl u₁) (Sum.inl u₂) (by simp) (by simp) (h₁'.trans h₂'.symm))) rfl
      rw [← hbij, Finset.card_image_of_injOn hinj]
    exact hL.symm.trans hR
  let P : Polynomial ℚ := ∑ u : U, Polynomial.X ^ (a u)
  let Q : Polynomial ℚ := ∑ v : V, Polynomial.X ^ (b v)
  have hPQ : P * geomPoly n = Q * geomPoly m := by
    ext c; simp only [P, Q, Finset.sum_mul, Polynomial.finsetSum_coeff]
    simp_rw [coeff_X_pow_mul_geomPoly]; rw [Finset.sum_boole, Finset.sum_boole, hcount c]
  let m' := m / d; let n' := n / d
  have hm_eq : m = m' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = n' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right m n)).symm
  have hm'_pos : 0 < m' := by nlinarith
  have hn'_pos : 0 < n' := by nlinarith
  have hΦd_ne : geomPoly d ≠ 0 := fun h0 ↦ by
    have hcoeff : (geomPoly d).coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
    have h1 : (geomPoly d).coeff 0 = 1 := by
      simpa using (coeff_X_pow_mul_geomPoly 0 d 0).trans (by simp [hd])
    exact one_ne_zero (h1.symm.trans hcoeff)
  have hPQ' : P * (geomPoly n').comp (Polynomial.X ^ d) =
      Q * (geomPoly m').comp (Polynomial.X ^ d) := by
    rw [hm_eq, hn_eq, geomPoly_mul, geomPoly_mul, ← mul_assoc, ← mul_assoc] at hPQ
    exact mul_right_cancel₀ hΦd_ne hPQ
  obtain ⟨u, v, huv⟩ := isCoprime_geomPoly_of_coprime (m' + n') rfl hm'_pos hn'_pos
    (Nat.coprime_div_gcd_div_gcd hd)
  have hcop_comp : IsCoprime ((geomPoly m').comp (Polynomial.X ^ d))
      ((geomPoly n').comp (Polynomial.X ^ d)) :=
    ⟨u.comp (Polynomial.X ^ d), v.comp (Polynomial.X ^ d), by
      simpa [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] using
        congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X ^ d)) huv⟩
  have hdvd : (geomPoly m').comp (Polynomial.X ^ d) ∣ P :=
    hcop_comp.dvd_of_dvd_mul_right ⟨Q, hPQ'.trans (mul_comm _ _)⟩
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hev : P.eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
    have hev' : P.eval 1 = (m : ℚ) := by
      change Polynomial.evalRingHom (1 : ℚ) (∑ u : U, Polynomial.X ^ (a u)) = (m : ℚ)
      rw [map_sum]; simp [m]
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) (hev'.symm.trans hev)
  have hP_deg : P.natDegree ≤ t - n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ ↦ by
      rw [Polynomial.natDegree_X_pow]; exact (ha_bound u).2
  have hcoeff_ne : ((geomPoly m').comp (Polynomial.X ^ d)).coeff ((m' - 1) * d) ≠ 0 := by
    rw [geomPoly_def, Polynomial.sum_comp]; simp_rw [Polynomial.X_pow_comp, ← pow_mul]
    rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (m' - 1)]
    · simp [mul_comm]
    · intro i _ hne
      have hne' : (m' - 1) * d ≠ d * i := fun h ↦
        hne (Nat.eq_of_mul_eq_mul_right hd (h.trans (mul_comm d i))).symm
      simp [hne']
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.sub_lt hm'_pos Nat.one_pos)))
  have hΦ_deg : m - d ≤ ((geomPoly m').comp (Polynomial.X ^ d)).natDegree := by
    rw [show m - d = (m' - 1) * d by rw [hm_eq, Nat.sub_mul, one_mul]]
    exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  have := hΦ_deg.trans ((Polynomial.natDegree_le_of_dvd hdvd hP_ne).trans hP_deg); omega

/-! #### Intermediate span realization via block blow-up of `K_{d,d}` -/

private lemma stepSeq_props {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    let L := List.replicate s 1 ++ (List.range (d - s)).map (· + 2)
    L.length = d ∧ L.IsContinuousSeq ∧ L.seqMin = 1 ∧ L.seqMax = d - s + 1 := by
  intro L
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (hs1.trans hsd)
  have hlen : L.length = d := by
    simp only [L, List.length_append, List.length_replicate, List.length_map, List.length_range]
    omega
  have hne : L ≠ [] := List.length_pos_iff_ne_nil.mp (hlen ▸ hd_pos)
  have hget : ∀ (i : ℕ) (hi : i < L.length), L[i] = if i < s then 1 else i - s + 2 := by
    intro i hi; simp only [L]; split_ifs with his
    · rw [List.getElem_append_left (by simpa using his), List.getElem_replicate]
    · rw [List.getElem_append_right (by simpa using not_lt.mp his)]
      simp only [List.length_replicate, List.getElem_map, List.getElem_range]
  have hpair : L.Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    rw [hget i hi, hget j hj]; split_ifs <;> omega
  have hord : L.IsOrderedSeq := ⟨hne, hpair⟩
  have hmin : L.seqMin = 1 := by
    rw [← hord.getElem_zero_eq_seqMin, hget 0 (hlen ▸ hd_pos)]; split_ifs <;> omega
  have hmax : L.seqMax = d - s + 1 := by
    rw [← hord.getElem_last_eq_seqMax, hget (L.length - 1) (Nat.sub_lt (hlen ▸ hd_pos) Nat.one_pos)]
    simp only [hlen]; split_ifs <;> omega
  refine ⟨hlen, ⟨hne, hpair, fun x hx1 hx2 ↦ ?_⟩, hmin, hmax⟩
  rw [hmin] at hx1; rw [hmax] at hx2
  by_cases hx_one : x = 1
  · subst hx_one
    exact (show L[0]'(hlen ▸ hd_pos) = 1 by rw [hget 0 (hlen ▸ hd_pos)]; split_ifs <;> omega) ▸
      List.getElem_mem _
  · have hidx : s + (x - 2) < L.length := by rw [hlen]; omega
    exact (show L[s + (x - 2)]'hidx = x by rw [hget _ hidx]; split_ifs <;> omega) ▸
      List.getElem_mem _

private lemma range_blowup_row {k d i₀ a₀ : ℕ} (hd : 0 < d) {g : Fin d → ℕ}
    (hg : Set.range g = Set.Ico a₀ (a₀ + d)) :
    Set.range (fun jq : Fin k × Fin d ↦ (i₀ + jq.1.val) * d + g jq.2) =
      Set.Ico (i₀ * d + a₀) ((i₀ + k) * d + a₀) := by
  ext c; simp only [Set.mem_range, Set.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨j, q, rfl⟩
    have hq : g q ∈ Set.Ico a₀ (a₀ + d) := hg ▸ ⟨q, rfl⟩
    rw [Set.mem_Ico] at hq
    have h1 := Nat.mul_le_mul_right d (Nat.le_add_right i₀ j.val)
    have h2 : (i₀ + j.val + 1) * d ≤ (i₀ + k) * d :=
      Nat.mul_le_mul_right d (by have := j.isLt; omega)
    have h3 := add_one_mul (i₀ + j.val) d; omega
  · rintro ⟨hc1, hc2⟩
    let off := c - (i₀ * d + a₀)
    have hoff_lt : off < k * d := by have := add_mul i₀ k d; omega
    let j : Fin k := ⟨off / d, (Nat.div_lt_iff_lt_mul hd).mpr hoff_lt⟩
    have hrem := Nat.mod_lt off hd; have hdiv := Nat.div_add_mod off d
    obtain ⟨q, hq⟩ : a₀ + off % d ∈ Set.range g := by rw [hg, Set.mem_Ico]; omega
    refine ⟨j, q, ?_⟩
    rw [hq]; dsimp only [j]
    have hmul : (i₀ + off / d) * d = i₀ * d + d * (off / d) := by ring
    omega

/-- **Kamalian's intermediate interval-coloring existence theorem (normalized form).** For finite
nonempty vertex types `U` and `V` (`m = Fintype.card U`, `n = Fintype.card V`, `d = Nat.gcd m n`)
and every integer `t` with `m + n - d ≤ t` and `t ≤ m + n - 1`, `completeBipartiteGraph U V` admits
a normalized (`1`-based) interval `t`-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_completeBipartiteGraph_of_bounds
    {U V : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] {t : ℕ}
    (ht_lo : Fintype.card U + Fintype.card V - Nat.gcd (Fintype.card U) (Fintype.card V) ≤ t)
    (ht_hi : t ≤ Fintype.card U + Fintype.card V - 1) :
    ∃ α : (completeBipartiteGraph U V).EdgeLabeling ℕ,
      (completeBipartiteGraph U V).IsNormalizedIntervalEdgeColoring t α := by
  classical
  set m := Fintype.card U; set n := Fintype.card V; set d := Nat.gcd m n
  have hm : 0 < m := Fintype.card_pos; have hn : 0 < n := Fintype.card_pos
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)
  set s := m + n - t; have hs1 : 1 ≤ s := by omega
  have hsd : s ≤ d := by omega
  set m' := m / d; set n' := n / d
  have hm_eq : m' * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hn_eq : n' * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hm'_pos : 0 < m' := by nlinarith
  have hn'_pos : 0 < n' := by nlinarith
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨hL_len, hL_cont, hL_min, hL_max⟩ := stepSeq_props hs1 hsd
  obtain ⟨γ, hγ, hlse_l, _⟩ := exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq
    (U := Fin d) (V := Fin d) (Fintype.card_fin d |>.trans hL_len.symm)
    (Fintype.card_fin d |>.trans hL_len.symm) hL_cont
  have hγ_range : Set.range γ = Set.Ico 1 (1 + (2 * d - s)) := by
    have hr := hγ.range_eq_Ico_of_lowerSpectralEdge_inl_eq hL_cont.ne_nil hlse_l
    rw [hL_min, hL_max, hL_len] at hr; convert hr using 2; omega
  let gγ : Fin d → Fin d → ℕ := fun p q ↦ γ.get (Sum.inl p) (Sum.inr q) (by simp)
  have hgγ_inl : ∀ p : Fin d, Set.range (gγ p) =
      Set.Ico (γ.minIncidentColor (Sum.inl p)) (γ.minIncidentColor (Sum.inl p) + d) := fun p ↦ by
    have hp := not_isIsolated_completeBipartiteGraph_inl (V := Fin d) p
    have hsp : γ.maxIncidentColor (Sum.inl p) + 1 = γ.minIncidentColor (Sum.inl p) + d := by
      rw [hγ.maxIncidentColor_add_one_eq hp, degree_completeBipartiteGraph_inl, Fintype.card_fin]
    have hset : Set.range (gγ p) = γ.incidentColorSet (Sum.inl p) := by
      ext c; simp only [Set.mem_range, EdgeLabeling.mem_incidentColorSet_iff, gγ]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨Sum.inr q, by simp, hq⟩,
        fun ⟨w, hw, hg⟩ ↦ by cases w with | inl _ => simp at hw | inr q => exact ⟨q, hg⟩⟩
    rw [hset, hγ.incidentColorSet_eq_Icc hp]; ext c; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  have hgγ_inr : ∀ q : Fin d, Set.range (fun p ↦ gγ p q) =
      Set.Ico (γ.minIncidentColor (Sum.inr q)) (γ.minIncidentColor (Sum.inr q) + d) := fun q ↦ by
    have hq := not_isIsolated_completeBipartiteGraph_inr (U := Fin d) q
    have hsp : γ.maxIncidentColor (Sum.inr q) + 1 = γ.minIncidentColor (Sum.inr q) + d := by
      rw [hγ.maxIncidentColor_add_one_eq hq, degree_completeBipartiteGraph_inr, Fintype.card_fin]
    have hset : Set.range (fun p ↦ gγ p q) = γ.incidentColorSet (Sum.inr q) := by
      ext c; simp only [Set.mem_range, EdgeLabeling.mem_incidentColorSet_iff, gγ]
      refine ⟨fun ⟨p, hp⟩ ↦ ⟨Sum.inl p, by simp, by rw [EdgeLabeling.get_comm]; exact hp⟩, ?_⟩
      rintro ⟨w, hw, hg⟩; cases w with
      | inr _ => simp at hw | inl p => exact ⟨p, by rw [← EdgeLabeling.get_comm]; exact hg⟩
    rw [hset, hγ.incidentColorSet_eq_Icc hq]; ext c; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  let F : Fin m' × Fin d → Fin n' × Fin d → ℕ :=
    fun ip jq ↦ (ip.1.val + jq.1.val) * d + gγ ip.2 jq.2
  have hF_inl : ∀ ip : Fin m' × Fin d, Set.range (F ip) =
      Set.Ico (ip.1.val * d + γ.minIncidentColor (Sum.inl ip.2))
        (ip.1.val * d + γ.minIncidentColor (Sum.inl ip.2) + Fintype.card (Fin n' × Fin d)) := by
    rintro ⟨i, p⟩; rw [range_blowup_row hd (hgγ_inl p)]
    congr 1; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hF_inr : ∀ jq : Fin n' × Fin d, Set.range (fun ip ↦ F ip jq) =
      Set.Ico (jq.1.val * d + γ.minIncidentColor (Sum.inr jq.2))
        (jq.1.val * d + γ.minIncidentColor (Sum.inr jq.2) + Fintype.card (Fin m' × Fin d)) := by
    rintro ⟨j, q⟩
    have hcomm : (fun ip : Fin m' × Fin d ↦ F ip (j, q)) =
        fun ip : Fin m' × Fin d ↦ (j.val + ip.1.val) * d + gγ ip.2 q := by
      ext ⟨i, p⟩; simp only [F, add_comm i.val j.val]
    rw [hcomm, range_blowup_row hd (hgγ_inr q)]
    congr 1; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  let α₀ := mkBipLabeling F
  have hα₀_range : Set.range α₀ = Set.Ico 1 (1 + t) := by
    rw [range_mkBipLabeling]
    have hexp : (m' + n' - 2) * d + 2 * d = m + n := by
      have h2 : 2 ≤ m' + n' := by omega
      calc (m' + n' - 2) * d + 2 * d = ((m' + n' - 2) + 2) * d := (add_mul _ 2 d).symm
        _ = (m' + n') * d := by rw [Nat.sub_add_cancel h2]
        _ = m' * d + n' * d := add_mul m' n' d
        _ = m + n := by rw [hm_eq, hn_eq]
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨i, p⟩, ⟨j, q⟩, rfl⟩
      have hγc : gγ p q ∈ Set.Ico 1 (1 + (2 * d - s)) :=
        hγ_range ▸ Set.mem_range_self (⟨s(Sum.inl p, Sum.inr q), by simp⟩ :
          (completeBipartiteGraph (Fin d) (Fin d)).edgeSet)
      rw [Set.mem_Ico] at hγc
      have := Nat.mul_le_mul_right d (show i.val + j.val ≤ m' + n' - 2 by
        have := i.isLt; have := j.isLt; omega)
      dsimp only [F]; omega
    · rintro ⟨hc1, hc2⟩
      set k := min ((c - 1) / d) (m' + n' - 2)
      have hk_le : k ≤ m' + n' - 2 := min_le_right _ _
      have hkd_le : k * d + 1 ≤ c := by
        have h1 : k * d ≤ ((c - 1) / d) * d := Nat.mul_le_mul_right d (min_le_left _ _)
        have h2 : ((c - 1) / d) * d ≤ c - 1 := by rw [mul_comm]; exact Nat.mul_div_le (c - 1) d
        omega
      have hc_upper : c - k * d < 1 + (2 * d - s) := by
        by_cases hcase : (c - 1) / d ≤ m' + n' - 2
        · rw [show k = (c - 1) / d from min_eq_left hcase]
          have := Nat.div_add_mod (c - 1) d; have := Nat.mod_lt (c - 1) hd
          have : ((c - 1) / d) * d = d * ((c - 1) / d) := mul_comm _ _; omega
        · rw [show k = m' + n' - 2 from min_eq_right (by omega)]; omega
      obtain ⟨p, q, hpq_eq⟩ := exists_inl_inr_of_mem_range (α := γ) (c := c - k * d)
        (by rw [hγ_range, Set.mem_Ico]; omega)
      let i_val := min k (m' - 1); let j_val := k - i_val
      have hij_eq : i_val + j_val = k := by dsimp only [j_val, i_val]; omega
      refine ⟨(⟨i_val, by dsimp only [i_val]; omega⟩, p),
        (⟨j_val, by dsimp only [j_val, i_val]; omega⟩, q), ?_⟩
      change (i_val + j_val) * d + gγ p q = c
      rw [hij_eq, show gγ p q = c - k * d from hpq_eq]; omega
  have hα₀_norm : (completeBipartiteGraph (Fin m' × Fin d) (Fin n' × Fin d)
      ).IsNormalizedIntervalEdgeColoring t α₀ :=
    ⟨isProperEdgeColoring_mkBipLabeling hF_inl hF_inr, hα₀_range, by
      rintro (ip | jq)
      · rw [incidentColorSet_mkBipLabeling_inl, hF_inl]; exact Set.ordConnected_Ico
      · rw [incidentColorSet_mkBipLabeling_inr, hF_inr]; exact Set.ordConnected_Ico⟩
  have hcard_U : Fintype.card U = Fintype.card (Fin m' × Fin d) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm_eq]
  have hcard_V : Fintype.card V = Fintype.card (Fin n' × Fin d) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn_eq]
  let iso := completeBipartiteGraphCongr
    (Fintype.equivOfCardEq hcard_U) (Fintype.equivOfCardEq hcard_V)
  exact ⟨α₀.pullback iso.toHom, hα₀_norm.pullback_iso iso⟩

/-- **Kamalian's intermediate interval-coloring existence theorem.** For finite nonempty vertex
types `U` and `V` (`m = Fintype.card U`, `n = Fintype.card V`, `d = Nat.gcd m n`) and every integer
`t` with `m + n - d ≤ t` and `t ≤ m + n - 1`, `completeBipartiteGraph U V` admits an interval
`t`-coloring. -/
theorem exists_isIntervalEdgeColoring_completeBipartiteGraph_of_bounds
    {U V : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] {t : ℕ}
    (ht_lo : Fintype.card U + Fintype.card V - Nat.gcd (Fintype.card U) (Fintype.card V) ≤ t)
    (ht_hi : t ≤ Fintype.card U + Fintype.card V - 1) :
    ∃ α : (completeBipartiteGraph U V).EdgeLabeling ℕ,
      (completeBipartiteGraph U V).IsIntervalEdgeColoring t α :=
  (exists_isNormalizedIntervalEdgeColoring_completeBipartiteGraph_of_bounds ht_lo ht_hi).imp
    fun _ hα ↦ hα.isIntervalEdgeColoring

/-- **Kamalian's minimum span formula for `K_{m,n}`.** For finite nonempty vertex types `U` and
`V`, `w(K_{m,n}) = Fintype.card U + Fintype.card V - Nat.gcd (Fintype.card U) (Fintype.card V)`.
-/
theorem minIntervalColors_completeBipartiteGraph {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] :
    (completeBipartiteGraph U V).minIntervalColors =
      Fintype.card U + Fintype.card V - Nat.gcd (Fintype.card U) (Fintype.card V) := by
  have hm : 0 < Fintype.card U := Fintype.card_pos; have hn : 0 < Fintype.card V := Fintype.card_pos
  have hd_le := Nat.le_of_dvd hm (Nat.gcd_dvd_left (Fintype.card U) (Fintype.card V))
  refine le_antisymm ?_ ?_
  · obtain ⟨_, hα⟩ := exists_isIntervalEdgeColoring_completeBipartiteGraph_of_bounds
      (U := U) (V := V) le_rfl (by have := Nat.gcd_pos_of_pos_left (Fintype.card V) hm; omega)
    exact IsIntervalColorable.minIntervalColors_le (by omega) hα
  · obtain ⟨ht, _, hα⟩ :=
      (isIntervalColorable_completeBipartiteGraph (U := U) (V := V)).minIntervalColors_mem
    exact card_add_card_sub_gcd_le_of_isIntervalEdgeColoring ht hα

/-- **Kamalian's complete bipartite spectrum theorem.** For finite nonempty vertex types `U` and
`V` and `0 < t`, `completeBipartiteGraph U V` admits an interval `t`-coloring if and only if
`Fintype.card U + Fintype.card V - Nat.gcd (Fintype.card U) (Fintype.card V) ≤ t` and
`t ≤ Fintype.card U + Fintype.card V - 1`. -/
theorem exists_isIntervalEdgeColoring_completeBipartiteGraph_iff
    {U V : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] {t : ℕ} (ht : 0 < t) :
    (∃ α : (completeBipartiteGraph U V).EdgeLabeling ℕ,
      (completeBipartiteGraph U V).IsIntervalEdgeColoring t α) ↔
      Fintype.card U + Fintype.card V - Nat.gcd (Fintype.card U) (Fintype.card V) ≤ t ∧
      t ≤ Fintype.card U + Fintype.card V - 1 :=
  ⟨fun ⟨_, hα⟩ ↦ ⟨card_add_card_sub_gcd_le_of_isIntervalEdgeColoring ht hα,
      le_card_add_card_sub_one_of_isIntervalEdgeColoring ht hα⟩,
    fun ⟨hlo, hhi⟩ ↦ exists_isIntervalEdgeColoring_completeBipartiteGraph_of_bounds hlo hhi⟩

end CompleteBipartite

end SimpleGraph
