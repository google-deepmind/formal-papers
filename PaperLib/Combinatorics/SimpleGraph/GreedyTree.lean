module

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Data.Finset.Sort

/-!
# Degree-Prescribed Trees, Ordered Breadth-First Traversal, and Greedy Trees

This module develops degree-prescribed tree families on arbitrary simple graphs, the canonical
computable greedy tree construction on `Fin n` for nonincreasing degree sequences, the `<`-ordered
breadth-first traversal `SimpleGraph.bfsOrder` on finite simple graphs over linearly ordered vertex
types, and two sharp uniqueness characterizations of the greedy tree.

## Main declarations

- `SimpleGraph.treesWithDegreeSeq`, `SimpleGraph.treesWithDegreeSeq_def`,
  `SimpleGraph.mem_treesWithDegreeSeq`, `SimpleGraph.mem_treesWithDegreeSeq_iff_degree`,
  `SimpleGraph.finite_treesWithDegreeSeq`, `SimpleGraph.card_pos_of_treesWithDegreeSeq_nonempty`,
  `SimpleGraph.comap_mem_treesWithDegreeSeq`, `SimpleGraph.treesWithDegreeSeq_eq_empty_of_isEmpty`,
  `SimpleGraph.mem_treesWithDegreeSeq_of_subsingleton`,
  `SimpleGraph.treesWithDegreeSeq_nonempty_iff_of_subsingleton`,
  `SimpleGraph.ncard_treesWithDegreeSeq`, `SimpleGraph.treesWithDegreeSeq_nonempty_iff_of_two_le`,
  `SimpleGraph.treesWithDegreeSeq_nonempty_iff_sum_eq_of_two_le`
- `SimpleGraph.greedyChildCount`, `SimpleGraph.greedyChildStart`, `SimpleGraph.greedyChildEnd`,
  `SimpleGraph.greedyParent`, `SimpleGraph.greedyTree`, `SimpleGraph.instDecidableRelGreedyTreeAdj`,
  `SimpleGraph.greedyChildEnd_le_greedyChildStart_of_lt`, `SimpleGraph.sum_greedyChildCount`,
  `SimpleGraph.greedyChildInterval_iff_greedyParent_eq`, `SimpleGraph.monotone_greedyParent`,
  `SimpleGraph.val_lt_greedyChildStart_of_pos`, `SimpleGraph.greedyParent_lt_of_pos`,
  `SimpleGraph.isTree_greedyTree`, `SimpleGraph.rootParent_greedyTree`,
  `SimpleGraph.ncard_neighborSet_greedyTree`, `SimpleGraph.degree_greedyTree`,
  `SimpleGraph.greedyTree_mem_treesWithDegreeSeq`, `SimpleGraph.isChild_greedyTree_iff`,
  `SimpleGraph.monotone_dist_greedyTree`
- `SimpleGraph.bfsOrderLoop`, `SimpleGraph.bfsOrder`, `SimpleGraph.bfsOrderLoop_congr_decidable`,
  `SimpleGraph.bfsOrder_congr_decidable`, `SimpleGraph.nodup_bfsOrder`,
  `SimpleGraph.head?_bfsOrder`, `SimpleGraph.mem_bfsOrder_iff`,
  `SimpleGraph.pairwise_dist_le_bfsOrder`, `SimpleGraph.IsTree.sublist_bfsOrder_of_isChild`,
  `SimpleGraph.IsTree.sublist_bfsOrder_of_isChild_same`,
  `SimpleGraph.eq_greedyTree_of_level_and_child_order`, `SimpleGraph.bfsOrder_greedyTree`,
  `SimpleGraph.bfsOrder_eq_finRange_iff_eq_greedyTree`
- `SimpleGraph.greedyTree_fin4_path_eq`, `SimpleGraph.bfsOrder_greedyTree_fin4_path`,
  `SimpleGraph.greedyTree_fin4_star_eq`, `SimpleGraph.bfsOrder_greedyTree_fin4_star`,
  `SimpleGraph.greedyTree_fin4_path_ne_star`,
  `SimpleGraph.treesWithDegreeSeq_fin6_nonrealizable_eq_empty`,
  `SimpleGraph.greedyTree_fin6_eq`, `SimpleGraph.bfsOrder_greedyTree_fin6`,
  `SimpleGraph.exists_mem_treesWithDegreeSeq_fin6_ne_greedyTree`

## References

* Ivan Damnjanović, Dragan Stevanović, *Greedy trees have minimum Sombor indices*,
  arXiv:2211.05559 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat List

namespace SimpleGraph

/-! ### 1. Degree-Prescribed Tree Families -/

section TreesWithDegreeSeq

/-- The family of simple trees `T` on `V` whose open neighborhood cardinalities match `d`. -/
def treesWithDegreeSeq {V : Type*} (d : V → ℕ) : Set (SimpleGraph V) :=
  {T : SimpleGraph V | T.IsTree ∧ ∀ u, (T.neighborSet u).ncard = d u}

/-- Definitional unfolding of `SimpleGraph.treesWithDegreeSeq`. -/
theorem treesWithDegreeSeq_def {V : Type*} (d : V → ℕ) :
    treesWithDegreeSeq d = {T : SimpleGraph V | T.IsTree ∧ ∀ u, (T.neighborSet u).ncard = d u} :=
  rfl

@[simp, grind =]
theorem mem_treesWithDegreeSeq {V : Type*} {d : V → ℕ} {T : SimpleGraph V} :
    T ∈ treesWithDegreeSeq d ↔ T.IsTree ∧ ∀ u, (T.neighborSet u).ncard = d u := Iff.rfl

/-- On a finite vertex type, membership in `treesWithDegreeSeq d` is equivalent to being a tree
whose `SimpleGraph.degree` function equals `d`. -/
theorem mem_treesWithDegreeSeq_iff_degree {V : Type*} [Fintype V] {d : V → ℕ}
    {T : SimpleGraph V} [DecidableRel T.Adj] :
    T ∈ treesWithDegreeSeq d ↔ T.IsTree ∧ ∀ u, T.degree u = d u := by
  rw [mem_treesWithDegreeSeq]; refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  rw [T.ncard_neighborSet u]

/-- On a finite vertex type, `treesWithDegreeSeq d` is finite. -/
theorem finite_treesWithDegreeSeq {V : Type*} [Finite V] (d : V → ℕ) :
    (treesWithDegreeSeq d).Finite := by
  let _ := Fintype.ofFinite V; classical
  exact Set.toFinite (treesWithDegreeSeq d)

/-- If `treesWithDegreeSeq d` is nonempty on a finite vertex type `V`, then `0 < Fintype.card V`. -/
theorem card_pos_of_treesWithDegreeSeq_nonempty {V : Type*} [Fintype V] {d : V → ℕ}
    (h : (treesWithDegreeSeq d).Nonempty) : 0 < Fintype.card V := by
  obtain ⟨T, hT, _⟩ := h; have _ : Nonempty V := hT.connected.nonempty; exact Fintype.card_pos

private lemma isTree_comap_equiv {V W : Type*} (e : V ≃ W) {G : SimpleGraph W} :
    (G.comap e).IsTree ↔ G.IsTree := by
  let iso : G.comap e ≃g G := Iso.comap e G
  refine ⟨fun ⟨hconn, hacyc⟩ ↦ ?_, fun ⟨hconn, hacyc⟩ ↦ ?_⟩
  · have _ : Nonempty W := ⟨e hconn.nonempty.some⟩
    refine ⟨Connected.mk fun x y ↦ ?_,
      fun _ c hc ↦ hacyc _ (hc.map (f := iso.symm.toHom) iso.symm.injective)⟩
    simpa [iso] using (hconn (e.symm x) (e.symm y)).map iso.toHom
  · have _ : Nonempty V := ⟨e.symm hconn.nonempty.some⟩
    refine ⟨Connected.mk fun x y ↦ ?_, hacyc.of_comap e.toEmbedding⟩
    simpa [iso] using (hconn (e x) (e y)).map iso.symm.toHom

/-- Pulling back a graph along a bijection `e : V ≃ W` preserves membership in
`treesWithDegreeSeq`. -/
theorem comap_mem_treesWithDegreeSeq {V W : Type*} (e : V ≃ W) {d : W → ℕ} {G : SimpleGraph W} :
    G.comap e ∈ treesWithDegreeSeq (d ∘ e) ↔ G ∈ treesWithDegreeSeq d := by
  rw [mem_treesWithDegreeSeq, mem_treesWithDegreeSeq, isTree_comap_equiv e]
  refine and_congr_right fun _ ↦ ?_
  have hnbhd : ∀ u : V, ((G.comap e).neighborSet u).ncard = (G.neighborSet (e u)).ncard :=
    fun u ↦ by
      have hset : (G.comap e).neighborSet u = e.symm '' G.neighborSet (e u) := by
        ext v; simp only [mem_neighborSet, comap_adj, Set.mem_image]
        exact ⟨fun h ↦ ⟨e v, h, e.symm_apply_apply v⟩, fun ⟨w, h, hw⟩ ↦ by simpa [← hw] using h⟩
      rw [hset, Set.ncard_image_of_injective _ e.symm.injective]
  simp_rw [hnbhd, Function.comp_apply]
  exact ⟨fun h w ↦ by simpa using h (e.symm w), fun h u ↦ h (e u)⟩

/-- On an empty vertex type, `treesWithDegreeSeq d` is empty. -/
@[simp]
theorem treesWithDegreeSeq_eq_empty_of_isEmpty {V : Type*} [IsEmpty V] (d : V → ℕ) :
    treesWithDegreeSeq d = ∅ := by
  ext T; simp only [mem_treesWithDegreeSeq, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨hT, _⟩ ↦ isEmpty_iff.mp ‹IsEmpty V› hT.connected.nonempty.some

/-- On a nonempty subsingleton vertex type, `T ∈ treesWithDegreeSeq d` holds if and only if
`T = ⊥` and `d` vanishes identically. -/
theorem mem_treesWithDegreeSeq_of_subsingleton {V : Type*} [Subsingleton V] [Nonempty V]
    {d : V → ℕ} {T : SimpleGraph V} :
    T ∈ treesWithDegreeSeq d ↔ T = ⊥ ∧ ∀ u, d u = 0 := by
  have hTbot : T = ⊥ := by ext x y; simp [Subsingleton.elim x y]
  subst hTbot; simp [IsTree.of_subsingleton, eq_comm]

/-- On a nonempty subsingleton vertex type, `treesWithDegreeSeq d` is nonempty if and only if
`d` vanishes identically. -/
theorem treesWithDegreeSeq_nonempty_iff_of_subsingleton {V : Type*} [Subsingleton V] [Nonempty V]
    (d : V → ℕ) : (treesWithDegreeSeq d).Nonempty ↔ ∀ u, d u = 0 :=
  ⟨fun ⟨_, hT⟩ ↦ (mem_treesWithDegreeSeq_of_subsingleton.mp hT).2,
    fun hd ↦ ⟨⊥, mem_treesWithDegreeSeq_of_subsingleton.mpr ⟨rfl, hd⟩⟩⟩

/-- Moon's multinomial enumeration formula for `treesWithDegreeSeq d` when `2 ≤ Fintype.card V`. -/
theorem ncard_treesWithDegreeSeq {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) (d : V → ℕ) :
    (treesWithDegreeSeq d).ncard =
      if (∀ u, 1 ≤ d u) ∧ ∑ u, (d u - 1) = Fintype.card V - 2 then
        Nat.multinomial Finset.univ (fun u ↦ d u - 1)
      else 0 :=
  ncard_setOf_isTree_ncard_neighborSet_eq hV d

/-- When `2 ≤ Fintype.card V`, `treesWithDegreeSeq d` is nonempty if and only if every prescribed
degree is at least `1` and `∑ u, (d u - 1) = Fintype.card V - 2`. -/
theorem treesWithDegreeSeq_nonempty_iff_of_two_le {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (d : V → ℕ) :
    (treesWithDegreeSeq d).Nonempty ↔
      (∀ u, 1 ≤ d u) ∧ ∑ u, (d u - 1) = Fintype.card V - 2 := by
  rw [← Set.ncard_pos (finite_treesWithDegreeSeq d), ncard_treesWithDegreeSeq hV d]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    have hpos : 0 < (∑ u : V, (d u - 1))! := Nat.factorial_pos _
    rw [← Nat.multinomial_spec Finset.univ (fun u : V ↦ d u - 1)] at hpos
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
  · simp [h]

/-- Sum-of-degrees realizability criterion: when `2 ≤ Fintype.card V`, `treesWithDegreeSeq d` is
nonempty if and only if `1 ≤ d u` for all `u` and `∑ u, d u = 2 * (Fintype.card V - 1)`. -/
theorem treesWithDegreeSeq_nonempty_iff_sum_eq_of_two_le {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (d : V → ℕ) :
    (treesWithDegreeSeq d).Nonempty ↔
      (∀ u, 1 ≤ d u) ∧ ∑ u, d u = 2 * (Fintype.card V - 1) := by
  rw [treesWithDegreeSeq_nonempty_iff_of_two_le hV d]; refine and_congr_right fun hd ↦ ?_
  have hge : Fintype.card V ≤ ∑ u : V, d u := by
    calc Fintype.card V = ∑ _u : V, 1 := by simp
      _ ≤ ∑ u : V, d u := Finset.sum_le_sum fun u _ ↦ hd u
  rw [Finset.sum_tsub_distrib Finset.univ fun u _ ↦ hd u]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; omega

end TreesWithDegreeSeq

/-! ### 2. Greedy Tree Construction on `Fin n` -/

section GreedyTree

/-- Number of children assigned to vertex `u : Fin n` in the greedy tree for degree sequence `d`:
`d u` at the root `u.val = 0`, and `d u - 1` at every non-root vertex `u.val > 0`. -/
def greedyChildCount {n : ℕ} (d : Fin n → ℕ) (u : Fin n) : ℕ :=
  if u.val = 0 then d u else d u - 1

theorem greedyChildCount_def {n : ℕ} (d : Fin n → ℕ) (u : Fin n) :
    greedyChildCount d u = if u.val = 0 then d u else d u - 1 := rfl

@[simp, grind =]
theorem greedyChildCount_zero {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) :
    greedyChildCount d ⟨0, hn⟩ = d ⟨0, hn⟩ := rfl

theorem greedyChildCount_of_pos {n : ℕ} (d : Fin n → ℕ) {u : Fin n} (hu : 0 < u.val) :
    greedyChildCount d u = d u - 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hu.ne'

/-- Inclusive lower endpoint of the child index interval assigned to `u : Fin n` in `greedyTree d`.
-/
def greedyChildStart {n : ℕ} (d : Fin n → ℕ) (u : Fin n) : ℕ :=
  1 + ∑ k ∈ Finset.univ.filter (· < u), greedyChildCount d k

theorem greedyChildStart_def {n : ℕ} (d : Fin n → ℕ) (u : Fin n) :
    greedyChildStart d u = 1 + ∑ k ∈ Finset.univ.filter (· < u), greedyChildCount d k := rfl

@[simp, grind =]
theorem greedyChildStart_zero {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) :
    greedyChildStart d ⟨0, hn⟩ = 1 := by
  have hempty : Finset.univ.filter (fun k : Fin n ↦ k < ⟨0, hn⟩) = ∅ := by ext k; simp [Fin.lt_def]
  simp [greedyChildStart_def, hempty]

/-- Exclusive upper endpoint of the child index interval assigned to `u : Fin n` in `greedyTree d`.
-/
def greedyChildEnd {n : ℕ} (d : Fin n → ℕ) (u : Fin n) : ℕ :=
  greedyChildStart d u + greedyChildCount d u

theorem greedyChildEnd_def {n : ℕ} (d : Fin n → ℕ) (u : Fin n) :
    greedyChildEnd d u = greedyChildStart d u + greedyChildCount d u := rfl

/-- Computable parent map of `greedyTree d` on `Fin n`: fixes vertex `0`, and sends each `v > 0`
to the first vertex `u` whose child interval `[greedyChildStart d u, greedyChildEnd d u)` contains
`v.val` (defaulting to `0` when no such interval exists). -/
def greedyParent {n : ℕ} (d : Fin n → ℕ) (v : Fin n) : Fin n :=
  if v.val = 0 then v
  else
    ((List.finRange n).find? fun u ↦
      decide (greedyChildStart d u ≤ v.val ∧ v.val < greedyChildEnd d u)).getD
      ⟨0, Nat.zero_lt_of_lt v.isLt⟩

theorem greedyParent_def {n : ℕ} (d : Fin n → ℕ) (v : Fin n) :
    greedyParent d v = if v.val = 0 then v else
      ((List.finRange n).find? fun u ↦
        decide (greedyChildStart d u ≤ v.val ∧ v.val < greedyChildEnd d u)).getD
        ⟨0, Nat.zero_lt_of_lt v.isLt⟩ := rfl

@[simp, grind =]
theorem greedyParent_zero {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) :
    greedyParent d ⟨0, hn⟩ = ⟨0, hn⟩ := rfl

/-- Computable greedy tree on `Fin n` associated to a degree sequence `d : Fin n → ℕ`, defined as
the simple graph induced by `greedyParent d`. -/
def greedyTree {n : ℕ} (d : Fin n → ℕ) : SimpleGraph (Fin n) := graphOfParentMap (greedyParent d)

theorem greedyTree_def {n : ℕ} (d : Fin n → ℕ) :
    greedyTree d = graphOfParentMap (greedyParent d) := rfl

@[simp, grind =]
theorem greedyTree_adj {n : ℕ} (d : Fin n → ℕ) (u v : Fin n) :
    (greedyTree d).Adj u v ↔ u ≠ v ∧ (greedyParent d u = v ∨ greedyParent d v = u) := Iff.rfl

/-- Computable decidable adjacency instance on `SimpleGraph.greedyTree d`. -/
instance instDecidableRelGreedyTreeAdj {n : ℕ} (d : Fin n → ℕ) : DecidableRel (greedyTree d).Adj :=
  fun u v ↦
    show Decidable (u ≠ v ∧ (greedyParent d u = v ∨ greedyParent d v = u)) from inferInstance

/-- Whenever `u < w` in `Fin n`, the child interval of `u` ends at or before the child interval of
`w` begins. -/
theorem greedyChildEnd_le_greedyChildStart_of_lt {n : ℕ} (d : Fin n → ℕ) {u w : Fin n}
    (h : u < w) : greedyChildEnd d u ≤ greedyChildStart d w := by
  rw [greedyChildEnd_def, greedyChildStart_def, greedyChildStart_def]
  have hsub : insert u (Finset.univ.filter (· < u)) ⊆ Finset.univ.filter (· < w) := fun k hk ↦
    (Finset.mem_insert.mp hk).elim
      (fun hku ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku ▸ h⟩)
      (fun hk' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.trans h⟩)
  have hle := Finset.sum_le_sum_of_subset (f := greedyChildCount d) hsub
  rw [Finset.sum_insert (by simp)] at hle; omega

private lemma greedyChildInterval_unique {n : ℕ} (d : Fin n → ℕ) {u₁ u₂ : Fin n} {m : ℕ}
    (h₁ : greedyChildStart d u₁ ≤ m ∧ m < greedyChildEnd d u₁)
    (h₂ : greedyChildStart d u₂ ≤ m ∧ m < greedyChildEnd d u₂) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
  · have := greedyChildEnd_le_greedyChildStart_of_lt d hlt; omega
  · exact heq
  · have := greedyChildEnd_le_greedyChildStart_of_lt d hgt; omega

private lemma exists_greedyChildInterval_of_lt_sum {n : ℕ} (d : Fin n → ℕ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmsum : m < 1 + ∑ u : Fin n, greedyChildCount d u) :
    ∃ u : Fin n, greedyChildStart d u ≤ m ∧ m < greedyChildEnd d u := by
  by_contra hnone; push Not at hnone
  have hstep : ∀ k ≤ n,
      1 + ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u.val < k), greedyChildCount d u ≤ m := by
    intro k; induction k with
    | zero => intro _; simp [hm1]
    | succ k ih =>
      intro hk; let uk : Fin n := ⟨k, hk⟩
      have hfilt_k : Finset.univ.filter (fun u : Fin n ↦ u.val < k) =
          Finset.univ.filter (· < uk) := by ext u; simp [Fin.lt_def, uk]
      have hstart : greedyChildStart d uk ≤ m := by
        rw [greedyChildStart_def, ← hfilt_k]; exact ih (Nat.le_of_succ_le hk)
      have hend : greedyChildEnd d uk ≤ m := hnone uk hstart
      have hfilt_succ : Finset.univ.filter (fun u : Fin n ↦ u.val < k + 1) =
          insert uk (Finset.univ.filter (· < uk)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.lt_def, uk]; omega
      rw [hfilt_succ, Finset.sum_insert (by simp)]
      rw [greedyChildEnd_def, greedyChildStart_def] at hend; omega
  have huniv : Finset.univ.filter (fun u : Fin n ↦ u.val < n) = Finset.univ := by ext u; simp
  have hle := hstep n le_rfl; rw [huniv] at hle; omega

/-- For any tree-realizable degree sequence `d : Fin n → ℕ`, the greedy child counts sum to
`n - 1`. -/
theorem sum_greedyChildCount {n : ℕ} {d : Fin n → ℕ} (hne : (treesWithDegreeSeq d).Nonempty) :
    ∑ u : Fin n, greedyChildCount d u = n - 1 := by
  have hn0 : 0 < n := by simpa using card_pos_of_treesWithDegreeSeq_nonempty hne
  have hn : 1 ≤ n := hn0
  by_cases hn1 : n = 1
  · subst hn1; rw [Fin.sum_univ_one]
    simp [greedyChildCount_def, (treesWithDegreeSeq_nonempty_iff_of_subsingleton d).mp hne 0]
  · obtain ⟨hd1, hsum⟩ := (treesWithDegreeSeq_nonempty_iff_of_two_le (by simp; omega) d).mp hne
    rw [Fintype.card_fin] at hsum; let r₀ : Fin n := ⟨0, hn⟩
    have hsplit1 := Finset.add_sum_erase Finset.univ (greedyChildCount d) (Finset.mem_univ r₀)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun u ↦ d u - 1) (Finset.mem_univ r₀)
    have herase : ∑ u ∈ Finset.univ.erase r₀, greedyChildCount d u =
        ∑ u ∈ Finset.univ.erase r₀, (d u - 1) := Finset.sum_congr rfl fun u hu ↦ by
      have hne0 : u.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h0)
      simp [greedyChildCount_def, hne0]
    have hr₀ : greedyChildCount d r₀ = (d r₀ - 1) + 1 := by
      change greedyChildCount d ⟨0, hn⟩ = (d r₀ - 1) + 1
      rw [greedyChildCount_zero hn d]; change d r₀ = (d r₀ - 1) + 1; have := hd1 r₀; omega
    rw [← hsplit1, herase, hr₀]; omega

private lemma greedyChildEnd_le_of_nonempty {n : ℕ} {d : Fin n → ℕ}
    (hne : (treesWithDegreeSeq d).Nonempty) (u : Fin n) : greedyChildEnd d u ≤ n := by
  have hn : 0 < n := by simpa using card_pos_of_treesWithDegreeSeq_nonempty hne
  have hle := Finset.sum_le_sum_of_subset (f := greedyChildCount d)
    (Finset.subset_univ (insert u (Finset.univ.filter (· < u))))
  rw [Finset.sum_insert (by simp), sum_greedyChildCount hne] at hle
  rw [greedyChildEnd_def, greedyChildStart_def]; omega

/-- Under `(treesWithDegreeSeq d).Nonempty`, `v.val` belongs to `[greedyChildStart d u,
greedyChildEnd d u)` if and only if `0 < v.val` and `greedyParent d v = u`. -/
theorem greedyChildInterval_iff_greedyParent_eq {n : ℕ} {d : Fin n → ℕ}
    (hne : (treesWithDegreeSeq d).Nonempty) (u v : Fin n) :
    greedyChildStart d u ≤ v.val ∧ v.val < greedyChildEnd d u ↔
      0 < v.val ∧ greedyParent d v = u := by
  let pred : Fin n → Bool := fun w ↦
    decide (greedyChildStart d w ≤ v.val ∧ v.val < greedyChildEnd d w)
  have hfind_eq : ∀ w : Fin n, greedyChildStart d w ≤ v.val ∧ v.val < greedyChildEnd d w →
      (List.finRange n).find? pred = some w := fun w hw ↦ by
    have hisSome : ((List.finRange n).find? pred).isSome :=
      List.find?_isSome.mpr ⟨w, List.mem_finRange w, decide_eq_true hw⟩
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hisSome; rw [hw', Option.some.injEq]
    exact greedyChildInterval_unique d (of_decide_eq_true (List.find?_some (p := pred) hw')) hw
  refine ⟨fun huv ↦ ?_, fun ⟨hv0, hgp_eq⟩ ↦ ?_⟩
  · have hv0 : 0 < v.val := by
      have : 1 ≤ greedyChildStart d u := by rw [greedyChildStart_def]; omega
      omega
    refine ⟨hv0, ?_⟩
    rw [greedyParent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv0.ne']
    change ((List.finRange n).find? pred).getD _ = u; rw [hfind_eq u huv, Option.getD_some]
  · subst hgp_eq
    have hsum : v.val < 1 + ∑ w : Fin n, greedyChildCount d w := by
      rw [sum_greedyChildCount hne]; have := v.isLt; omega
    obtain ⟨w, hw⟩ := exists_greedyChildInterval_of_lt_sum d hv0 hsum
    have hgp : greedyParent d v = w := by
      rw [greedyParent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv0.ne']
      change ((List.finRange n).find? pred).getD _ = w; rw [hfind_eq w hw, Option.getD_some]
    rwa [hgp]

/-- Under `(treesWithDegreeSeq d).Nonempty`, `greedyParent d` is monotone on `Fin n`. -/
theorem monotone_greedyParent {n : ℕ} {d : Fin n → ℕ}
    (hne : (treesWithDegreeSeq d).Nonempty) : Monotone (greedyParent d) := by
  intro v₁ v₂ hv; by_cases hv₁ : v₁.val = 0
  · have hgp₁ : greedyParent d v₁ = v₁ := by
      rw [greedyParent_def, ite_eq_left_iff.mpr fun h ↦ absurd hv₁ h]
    rw [Fin.le_def, hgp₁, hv₁]; exact Nat.zero_le _
  · have hv₁_pos : 0 < v₁.val := Nat.pos_of_ne_zero hv₁
    have h₁ := (greedyChildInterval_iff_greedyParent_eq hne (greedyParent d v₁) v₁).mpr
      ⟨hv₁_pos, rfl⟩
    have h₂ := (greedyChildInterval_iff_greedyParent_eq hne (greedyParent d v₂) v₂).mpr
      ⟨lt_of_lt_of_le hv₁_pos hv, rfl⟩
    by_contra hlt; push Not at hlt
    have := greedyChildEnd_le_greedyChildStart_of_lt d hlt; have : v₁.val ≤ v₂.val := hv; omega

private lemma card_filter_lt_fin {n : ℕ} (u : Fin n) :
    (Finset.univ.filter (· < u)).card = u.val := by
  have hbij : (Finset.univ.filter (· < u)).card = (Finset.range u.val).card :=
    Finset.card_bij (fun (k : Fin n) _ ↦ k.val)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans u.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- For a nonincreasing degree sequence `d : Fin n → ℕ`, every vertex `u` with positive child
count satisfies `u.val < greedyChildStart d u`. -/
theorem val_lt_greedyChildStart_of_pos {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d) {u : Fin n}
    (hpos : 0 < greedyChildCount d u) : u.val < greedyChildStart d u := by
  by_cases hu0 : u.val = 0
  · rw [hu0, greedyChildStart_def]; omega
  · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero hu0
    have hn1 : 1 ≤ n := Nat.one_le_of_lt u.isLt
    let r₀ : Fin n := ⟨0, hn1⟩
    have hdu2 : 2 ≤ d u := by rw [greedyChildCount_of_pos d hu_pos] at hpos; omega
    have hr₀_mem : r₀ ∈ Finset.univ.filter (· < u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_pos⟩
    have hsplit := Finset.add_sum_erase (Finset.univ.filter (· < u)) (greedyChildCount d) hr₀_mem
    have hr₀_ge : 2 ≤ greedyChildCount d r₀ := by
      rw [greedyChildCount_zero hn1 d]; exact hdu2.trans (hd (Fin.le_def.mpr (Nat.zero_le u.val)))
    have herase_ge : ((Finset.univ.filter (· < u)).erase r₀).card ≤
        ∑ k ∈ (Finset.univ.filter (· < u)).erase r₀, greedyChildCount d k := by
      calc ((Finset.univ.filter (· < u)).erase r₀).card
        _ = ∑ _k ∈ (Finset.univ.filter (· < u)).erase r₀, 1 := by simp
        _ ≤ ∑ k ∈ (Finset.univ.filter (· < u)).erase r₀, greedyChildCount d k :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦
              (Finset.mem_erase.mp hk).1 (Fin.ext h0)
            have hdk2 : 2 ≤ d k :=
              hdu2.trans (hd (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2.le)
            rw [greedyChildCount_of_pos d hk_pos]; omega
    have hcard_erase : ((Finset.univ.filter (· < u)).erase r₀).card = u.val - 1 := by
      rw [Finset.card_erase_of_mem hr₀_mem, card_filter_lt_fin u]
    rw [greedyChildStart_def, ← hsplit]; omega

/-- Under `Antitone d` and `(treesWithDegreeSeq d).Nonempty`, every positive vertex `v : Fin n`
has `greedyParent d v < v`. -/
theorem greedyParent_lt_of_pos {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) {v : Fin n} (hv : 0 < v.val) :
    greedyParent d v < v := by
  have hint := (greedyChildInterval_iff_greedyParent_eq hne (greedyParent d v) v).mpr ⟨hv, rfl⟩
  have hpos : 0 < greedyChildCount d (greedyParent d v) := by rw [greedyChildEnd_def] at hint; omega
  have hlt := val_lt_greedyChildStart_of_pos hd hpos; rw [Fin.lt_def]; omega

private lemma exists_iterate_greedyParent_eq_zero {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Antitone d) (hne : (treesWithDegreeSeq d).Nonempty) (v : Fin n) :
    ∃ k, (greedyParent d)^[k] v = ⟨0, hn⟩ := by
  suffices ∀ m (w : Fin n), w.val = m → ∃ k, (greedyParent d)^[k] w = ⟨0, hn⟩ from
    this v.val v rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hwm; by_cases hw0 : w.val = 0
    · exact ⟨0, Fin.ext hw0⟩
    · have hw_pos : 0 < w.val := Nat.pos_of_ne_zero hw0
      obtain ⟨k, hk⟩ := ih (greedyParent d w).val
        (hwm ▸ greedyParent_lt_of_pos hd hne hw_pos) (greedyParent d w) rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Whenever `d : Fin n → ℕ` is antitone and `treesWithDegreeSeq d` is nonempty, `greedyTree d`
is a tree on `Fin n`. -/
theorem isTree_greedyTree {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) :
    (greedyTree d).IsTree := by
  have hn0 : 0 < n := by simpa using card_pos_of_treesWithDegreeSeq_nonempty hne
  exact isTree_graphOfParentMap (r := (⟨0, hn0⟩ : Fin n)) (greedyParent_zero hn0 d)
    (exists_iterate_greedyParent_eq_zero hn0 hd hne)

/-- Rooted at `⟨0, hn⟩`, the canonical `IsTree.rootParent` map of `greedyTree d` equals
`greedyParent d`. -/
theorem rootParent_greedyTree {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) :
    (isTree_greedyTree hd hne).rootParent ⟨0, hn⟩ = greedyParent d :=
  congrArg Subtype.val <| (rootedTreeEquivParentMap (⟨0, hn⟩ : Fin n)).apply_symm_apply
    ⟨greedyParent d, greedyParent_zero hn d, exists_iterate_greedyParent_eq_zero hn hd hne⟩

private lemma ncard_interval_fin {n a b : ℕ} (hbn : b ≤ n) :
    {v : Fin n | a ≤ v.val ∧ v.val < b}.ncard = b - a := by
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ a ≤ v.val ∧ v.val < b
  have hcoe : (S : Set (Fin n)) = {v : Fin n | a ≤ v.val ∧ v.val < b} := by ext v; simp [S]
  have hbij : S.card = (Finset.Ico a b).card :=
    Finset.card_bij (fun (v : Fin n) _ ↦ v.val)
      (fun v hv ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2.trans_le hbn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
  rw [← hcoe, Set.ncard_coe_finset, hbij, Nat.card_Ico]

/-- Whenever `d : Fin n → ℕ` is antitone and `treesWithDegreeSeq d` is nonempty, every vertex `u`
has neighborhood cardinality `d u` in `greedyTree d`. -/
theorem ncard_neighborSet_greedyTree {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) (u : Fin n) :
    ((greedyTree d).neighborSet u).ncard = d u := by
  let C : Set (Fin n) := {v : Fin n | greedyChildStart d u ≤ v.val ∧ v.val < greedyChildEnd d u}
  have hcardC : C.ncard = greedyChildCount d u := by
    rw [ncard_interval_fin (greedyChildEnd_le_of_nonempty hne u), greedyChildEnd_def]; omega
  by_cases hu0 : u.val = 0
  · have hnbhd : (greedyTree d).neighborSet u = C := by
      ext v
      simp only [mem_neighborSet, greedyTree_adj, C, Set.mem_ofPred_eq,
        greedyChildInterval_iff_greedyParent_eq hne u v]
      have hgpu : greedyParent d u = u := by
        rw [greedyParent_def, ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
      exact ⟨fun ⟨hne_uv, h⟩ ↦ h.elim (fun h1 ↦ absurd (hgpu.symm.trans h1) hne_uv)
          (fun h2 ↦ ⟨Nat.pos_of_ne_zero fun hv0 ↦ hne_uv (Fin.ext (hu0.trans hv0.symm)), h2⟩),
        fun ⟨hv_pos, h2⟩ ↦ ⟨fun huv ↦ by subst huv; omega, Or.inr h2⟩⟩
    rw [hnbhd, hcardC, greedyChildCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
  · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero hu0
    have hdu1 : 1 ≤ d u :=
      ((treesWithDegreeSeq_nonempty_iff_of_two_le (by have := u.isLt; simp; omega) d).mp hne).1 u
    let p : Fin n := greedyParent d u
    have hpu : p < u := greedyParent_lt_of_pos hd hne hu_pos
    have hnbhd : (greedyTree d).neighborSet u = insert p C := by
      ext v
      simp only [mem_neighborSet, greedyTree_adj, Set.mem_insert_iff, C, Set.mem_ofPred_eq,
        greedyChildInterval_iff_greedyParent_eq hne u v, p]
      constructor
      · rintro ⟨_, rfl | h2⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, h2⟩
          by_contra hv0
          have hv_eq0 : v.val = 0 := by omega
          have hgpv : greedyParent d v = v := by
            rw [greedyParent_def, ite_eq_left_iff.mpr fun h ↦ absurd hv_eq0 h]
          exact hu0 (by rw [← h2, hgpv, hv_eq0])
      · rintro (rfl | ⟨hv_pos, h2⟩)
        · exact ⟨hpu.ne', Or.inl rfl⟩
        · exact ⟨(h2 ▸ greedyParent_lt_of_pos hd hne hv_pos).ne, Or.inr h2⟩
    have hp_notMem : p ∉ C := fun hpC ↦ by
      rw [Set.mem_ofPred_eq, greedyChildInterval_iff_greedyParent_eq hne u p] at hpC
      exact lt_asymm hpu (hpC.2 ▸ greedyParent_lt_of_pos hd hne hpC.1)
    rw [hnbhd, Set.ncard_insert_of_notMem hp_notMem (Set.toFinite C), hcardC,
      greedyChildCount_of_pos d hu_pos]; omega

/-- Whenever `d : Fin n → ℕ` is antitone and `treesWithDegreeSeq d` is nonempty, the graph degree
of every vertex `u` in `greedyTree d` equals `d u` (for any `DecidableRel` instance). -/
theorem degree_greedyTree {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) [DecidableRel (greedyTree d).Adj] (u : Fin n) :
    (greedyTree d).degree u = d u := by
  rw [← (greedyTree d).ncard_neighborSet u]; exact ncard_neighborSet_greedyTree hd hne u

/-- Whenever `d : Fin n → ℕ` is antitone and `treesWithDegreeSeq d` is nonempty, `greedyTree d`
belongs to `treesWithDegreeSeq d`. -/
theorem greedyTree_mem_treesWithDegreeSeq {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) :
    greedyTree d ∈ treesWithDegreeSeq d :=
  ⟨isTree_greedyTree hd hne, ncard_neighborSet_greedyTree hd hne⟩

private lemma isChild_iff_ne_and_rootParent_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o u v : V} :
    hT.IsChild o u v ↔ v ≠ o ∧ hT.rootParent o v = u := by
  rw [hT.isChild_iff_adj_and_dist_eq, hT.rootParent_eq_iff]
  constructor
  · rintro ⟨hadj, hdist⟩
    have hv : v ≠ o := by rintro rfl; rw [dist_self] at hdist; omega
    refine ⟨hv, Or.inr ⟨hv, hadj.symm, ?_⟩⟩
    rw [@dist_comm V T u o, @dist_comm V T v o]; omega
  · rintro ⟨hv, ⟨rfl, _⟩ | ⟨_, hadj, hlt⟩⟩
    · exact (hv rfl).elim
    · refine ⟨hadj.symm, ?_⟩
      have hstep : T.dist v o = T.dist u o + 1 ∨ T.dist u o = T.dist v o + 1 := by
        simpa only [dist_comm] using
          hT.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable o hadj (hT.connected o v)
      rw [@dist_comm V T o v, @dist_comm V T o u]; omega

/-- Rooted at `⟨0, hn⟩`, vertex `v` is a child of `u` in `greedyTree d` if and only if `v.val`
lies in `[greedyChildStart d u, greedyChildEnd d u)`. -/
theorem isChild_greedyTree_iff {n : ℕ} {d : Fin n → ℕ} (hn : 1 ≤ n) (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) (u v : Fin n) :
    (isTree_greedyTree hd hne).IsChild ⟨0, hn⟩ u v ↔
      greedyChildStart d u ≤ v.val ∧ v.val < greedyChildEnd d u := by
  rw [isChild_iff_ne_and_rootParent_eq, rootParent_greedyTree hn hd hne,
    greedyChildInterval_iff_greedyParent_eq hne]
  exact and_congr_left' ⟨fun hv ↦ Nat.pos_of_ne_zero fun h0 ↦ hv (Fin.ext h0),
    fun hv h0 ↦ by rw [h0] at hv; exact Nat.lt_irrefl 0 hv⟩

/-- Rooted at `⟨0, hn⟩`, graph distance in `greedyTree d` is monotone on `Fin n`. -/
theorem monotone_dist_greedyTree {n : ℕ} {d : Fin n → ℕ} (hn : 1 ≤ n) (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) :
    Monotone ((greedyTree d).dist ⟨0, hn⟩) := by
  let r₀ : Fin n := ⟨0, hn⟩
  let hT := isTree_greedyTree hd hne
  have hmono_p := monotone_greedyParent hne
  have hstep_dist : ∀ v : Fin n, 0 < v.val →
      (greedyTree d).dist r₀ v = (greedyTree d).dist r₀ (greedyParent d v) + 1 := by
    intro v hv
    have hd1 := hT.dist_rootParent_add_one (r := r₀) (v := v)
      (fun h ↦ by rw [h] at hv; exact Nat.lt_irrefl 0 hv)
    rw [rootParent_greedyTree hn hd hne, @dist_comm _ (greedyTree d) _ r₀,
      @dist_comm _ (greedyTree d) v r₀] at hd1
    exact hd1.symm
  suffices ∀ m (v₁ v₂ : Fin n), v₁.val = m → v₁ ≤ v₂ →
      (greedyTree d).dist r₀ v₁ ≤ (greedyTree d).dist r₀ v₂ from
    fun v₁ v₂ hv ↦ this v₁.val v₁ v₂ rfl hv
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v₁ v₂ hm hv
    by_cases hv₁ : v₁.val = 0
    · rw [show v₁ = r₀ from Fin.ext hv₁, dist_self]; exact Nat.zero_le _
    · have hv₁_pos : 0 < v₁.val := Nat.pos_of_ne_zero hv₁
      rw [hstep_dist v₁ hv₁_pos, hstep_dist v₂ (lt_of_lt_of_le hv₁_pos hv)]
      exact Nat.add_le_add_right
        (ih _ (hm ▸ greedyParent_lt_of_pos hd hne hv₁_pos) _ _ rfl (hmono_p hv)) 1

end GreedyTree

/-! ### 3. Ordered Breadth-First Traversal and Greedy Tree Uniqueness -/

section BfsOrder

/-- Fuel-bounded `<`-ordered breadth-first traversal loop on a finite simple graph `G` over a
linearly ordered vertex type `V`. -/
def bfsOrderLoop {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → List V → Finset V → List V
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, u :: rest, visited =>
      u :: G.bfsOrderLoop fuel (rest ++ (G.neighborFinset u \ visited).sort (· ≤ ·))
        (visited ∪ G.neighborFinset u)

@[simp, grind =]
theorem bfsOrderLoop_zero {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (queue : List V) (visited : Finset V) :
    G.bfsOrderLoop 0 queue visited = [] := rfl

@[simp, grind =]
theorem bfsOrderLoop_nil {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (fuel : ℕ) (visited : Finset V) :
    G.bfsOrderLoop fuel [] visited = [] := by cases fuel <;> rfl

@[simp, grind =]
theorem bfsOrderLoop_cons {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (fuel : ℕ) (u : V) (rest : List V)
    (visited : Finset V) :
    G.bfsOrderLoop (fuel + 1) (u :: rest) visited =
      u :: G.bfsOrderLoop fuel (rest ++ (G.neighborFinset u \ visited).sort (· ≤ ·))
        (visited ∪ G.neighborFinset u) := rfl

/-- Canonical `<`-ordered breadth-first vertex traversal of a finite simple graph `G` from `start`.
-/
def bfsOrder {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (start : V) : List V :=
  G.bfsOrderLoop (Fintype.card V) [start] {start}

theorem bfsOrder_def {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (start : V) :
    G.bfsOrder start = G.bfsOrderLoop (Fintype.card V) [start] {start} := rfl

/-- `SimpleGraph.bfsOrderLoop` is independent of the chosen `DecidableRel G.Adj` instance. -/
theorem bfsOrderLoop_congr_decidable {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj) (k : ℕ) (q : List V) (s : Finset V) :
    @bfsOrderLoop V _ _ G inst₁ k q s = @bfsOrderLoop V _ _ G inst₂ k q s := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- `SimpleGraph.bfsOrder` is independent of the chosen `DecidableRel G.Adj` instance. -/
theorem bfsOrder_congr_decidable {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj) (start : V) :
    @bfsOrder V _ _ G inst₁ start = @bfsOrder V _ _ G inst₂ start := by
  rw [Subsingleton.elim inst₁ inst₂]

private structure BfsOrdInv {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (start : V) (queue : List V) (visited : Finset V) : Prop where
  start_mem : start ∈ visited
  nodup : queue.Nodup
  queue_sub : ∀ v ∈ queue, v ∈ visited
  reach : ∀ v ∈ visited, G.Reachable start v
  expanded_closed : ∀ v ∈ visited, v ∉ queue → ∀ w, G.Adj v w → w ∈ visited
  sorted_dist : queue.Pairwise (fun a b ↦ G.dist start a ≤ G.dist start b)
  diam_le_one : ∀ a ∈ queue, ∀ b ∈ queue, G.dist start b ≤ G.dist start a + 1
  closer_expanded : ∀ u ∈ queue.head?, ∀ z,
    G.Reachable start z → G.dist start z < G.dist start u → z ∈ visited ∧ z ∉ queue
  expanded_dist_le : ∀ p ∈ visited \ queue.toFinset, ∀ b ∈ queue, G.dist start p ≤ G.dist start b
  visited_parent : ∀ z ∈ visited, z = start ∨ ∃ p ∈ visited \ queue.toFinset, G.Adj p z

private lemma bfsOrdInv_init {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (s : V) :
    BfsOrdInv G s [s] {s} where
  start_mem := Finset.mem_singleton_self s
  nodup := List.nodup_singleton s
  queue_sub _ hv := by simpa using hv
  reach _ hv := by rw [Finset.mem_singleton.mp hv]
  expanded_closed _ hv hnv := False.elim (hnv (by simpa using hv))
  sorted_dist := List.pairwise_singleton _ _
  diam_le_one _ ha _ hb := by simp only [List.mem_singleton] at ha hb; simp [ha, hb]
  closer_expanded _ hu _ _ hlt := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu; subst hu; simp at hlt
  expanded_dist_le _ hp := by simp at hp
  visited_parent _ hz := Or.inl (Finset.mem_singleton.mp hz)

private lemma exists_adj_dist_pred_ord {V : Type*} {G : SimpleGraph V} {start z : V} {m : ℕ}
    (hr : G.Reachable start z) (hd : G.dist start z = m + 1) :
    ∃ y, G.Reachable start y ∧ G.dist start y = m ∧ G.Adj y z := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hrev_len : p.reverse.length = m + 1 := by rw [Walk.length_reverse, hp, hd]
  cases hrev : p.reverse with
  | nil => simp [hrev] at hrev_len
  | @cons _ y _ hadj q =>
    have hq_len : q.length = m := by rw [hrev, Walk.length_cons] at hrev_len; omega
    have hdy_le : G.dist start y ≤ m := by
      calc G.dist start y ≤ q.reverse.length := dist_le q.reverse
        _ = m := by rw [Walk.length_reverse, hq_len]
    have hdz_le : G.dist start z ≤ G.dist start y + 1 := by
      calc G.dist start z ≤ G.dist start y + G.dist y z :=
            hadj.symm.reachable.dist_triangle_right start
        _ = G.dist start y + 1 := by rw [dist_eq_one_iff_adj.mpr hadj.symm]
    exact ⟨y, q.reverse.reachable, by omega, hadj.symm⟩

private lemma BfsOrdInv.mem_visited_of_dist_le_head {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {start u z : V} {rest : List V} {visited : Finset V}
    (hinv : BfsOrdInv G start (u :: rest) visited)
    (hrz : G.Reachable start z) (hdz : G.dist start z ≤ G.dist start u) : z ∈ visited := by
  cases h : G.dist start z with
  | zero => exact (hrz.dist_eq_zero_iff.mp h).symm ▸ hinv.start_mem
  | succ m =>
    obtain ⟨y, hry, hdy, hadj⟩ := exists_adj_dist_pred_ord hrz h
    have ⟨hy_vis, hy_notq⟩ := hinv.closer_expanded u (by simp) y hry (by omega)
    exact hinv.expanded_closed y hy_vis hy_notq z hadj

private lemma BfsOrdInv.dist_fresh_eq {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {start u w : V} {rest : List V} {visited : Finset V}
    (hinv : BfsOrdInv G start (u :: rest) visited)
    (hadj : G.Adj u w) (hnw : w ∉ visited) : G.dist start w = G.dist start u + 1 := by
  have hrw := (hinv.reach u (hinv.queue_sub u (by simp))).trans hadj.reachable
  have hle : G.dist start w ≤ G.dist start u + 1 := by
    calc G.dist start w ≤ G.dist start u + G.dist u w := hadj.reachable.dist_triangle_right start
      _ = G.dist start u + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
  have hgt : ¬ G.dist start w ≤ G.dist start u :=
    fun h ↦ hnw (hinv.mem_visited_of_dist_le_head hrw h)
  omega

private lemma sdiff_sort_step {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} {rest : List V} {visited : Finset V}
    (hnodup : (u :: rest).Nodup) (hsub : ∀ v ∈ u :: rest, v ∈ visited) :
    (visited ∪ G.neighborFinset u) \
      (rest ++ (G.neighborFinset u \ visited).sort (· ≤ ·)).toFinset =
      insert u (visited \ (u :: rest).toFinset) := by
  have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hnodup).1
  ext v; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_append, not_or,
    Finset.mem_insert, List.mem_cons, Finset.mem_sort, mem_neighborFinset]
  exact ⟨fun ⟨hv, hnr, hnf⟩ ↦ by
      by_cases hvu : v = u
      · exact Or.inl hvu
      · exact Or.inr ⟨hv.elim id fun h ↦ by by_contra hnv; exact hnf ⟨h, hnv⟩, hvu, hnr⟩,
    fun h ↦ h.elim
      (fun hvu ↦ ⟨Or.inl (hvu ▸ hsub u (by simp)), hvu ▸ hu_not_rest,
        fun hf ↦ hf.2 (hvu ▸ hsub u (by simp))⟩)
      (fun ⟨hvis, _, hnr⟩ ↦ ⟨Or.inl hvis, hnr, fun hf ↦ hf.2 hvis⟩)⟩

private lemma card_sdiff_sort_step {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} {rest : List V} {visited : Finset V}
    (hnodup : (u :: rest).Nodup) (hsub : ∀ v ∈ u :: rest, v ∈ visited) :
    ((visited ∪ G.neighborFinset u) \
      (rest ++ (G.neighborFinset u \ visited).sort (· ≤ ·)).toFinset).card =
      (visited \ (u :: rest).toFinset).card + 1 := by
  rw [sdiff_sort_step G hnodup hsub, Finset.card_insert_of_notMem (by simp)]

private lemma BfsOrdInv.step {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {start u : V} {rest : List V} {visited : Finset V}
    (hinv : BfsOrdInv G start (u :: rest) visited) :
    BfsOrdInv G start (rest ++ (G.neighborFinset u \ visited).sort (· ≤ ·))
      (visited ∪ G.neighborFinset u) := by
  set fresh := (G.neighborFinset u \ visited).sort (· ≤ ·)
  have hfresh_mem : ∀ w, w ∈ fresh ↔ G.Adj u w ∧ w ∉ visited := fun w ↦ by
    simp [fresh, mem_neighborFinset]
  have hfresh_dist : ∀ w ∈ fresh, G.dist start w = G.dist start u + 1 := fun w hw ↦
    hinv.dist_fresh_eq ((hfresh_mem w).mp hw).1 ((hfresh_mem w).mp hw).2
  have hrest_ge : ∀ v ∈ rest, G.dist start u ≤ G.dist start v :=
    (List.pairwise_cons.mp hinv.sorted_dist).1
  have hrest_le : ∀ v ∈ rest, G.dist start v ≤ G.dist start u + 1 := fun v hv ↦
    hinv.diam_le_one u (by simp) v (by simp [hv])
  have hsorted' : (rest ++ fresh).Pairwise (fun a b ↦ G.dist start a ≤ G.dist start b) :=
    List.pairwise_append.mpr
      ⟨(List.pairwise_cons.mp hinv.sorted_dist).2,
        List.pairwise_iff_getElem.mpr (fun i j hi hj _ ↦ by
          rw [hfresh_dist _ (List.getElem_mem hi), hfresh_dist _ (List.getElem_mem hj)]),
        fun a ha b hb ↦ by rw [hfresh_dist b hb]; exact hrest_le a ha⟩
  have hsdiff := sdiff_sort_step G hinv.nodup hinv.queue_sub
  refine
    { start_mem := Finset.mem_union_left _ hinv.start_mem
      nodup := List.nodup_append.mpr ⟨(List.nodup_cons.mp hinv.nodup).2, Finset.sort_nodup _ _,
        fun a ha b hb hab ↦ by
          subst hab; exact ((hfresh_mem a).mp hb).2 (hinv.queue_sub a (by simp [ha]))⟩
      queue_sub := fun v hv ↦ (List.mem_append.mp hv).elim
        (fun h ↦ Finset.mem_union_left _ (hinv.queue_sub v (by simp [h])))
        (fun h ↦ Finset.mem_union_right _ ((mem_neighborFinset G u v).mpr ((hfresh_mem v).mp h).1))
      reach := fun v hv ↦ (Finset.mem_union.mp hv).elim (hinv.reach v)
        (fun h ↦ (hinv.reach u (hinv.queue_sub u (by simp))).trans
          ((mem_neighborFinset G u v).mp h).reachable)
      expanded_closed := fun v hv hnv w hadj ↦ by
        have hv_exp : v ∈ (visited ∪ G.neighborFinset u) \ (rest ++ fresh).toFinset :=
          Finset.mem_sdiff.mpr ⟨hv, List.mem_toFinset.not.mpr hnv⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset] at hv_exp
        rcases hv_exp with rfl | ⟨hv_vis, hv_notq⟩
        · exact Finset.mem_union_right _ ((mem_neighborFinset G v w).mpr hadj)
        · exact Finset.mem_union_left _ (hinv.expanded_closed v hv_vis hv_notq w hadj)
      sorted_dist := hsorted'
      diam_le_one := fun a ha b hb ↦ by
        have ha_ge : G.dist start u ≤ G.dist start a := (List.mem_append.mp ha).elim (hrest_ge a)
          (fun h ↦ by rw [hfresh_dist a h]; omega)
        have hb_le : G.dist start b ≤ G.dist start u + 1 := (List.mem_append.mp hb).elim
          (hrest_le b) (fun h ↦ by rw [hfresh_dist b h])
        omega
      closer_expanded := fun u' hu' z hrz hlt ↦ ?_
      expanded_dist_le := fun p hp b hb ↦ ?_
      visited_parent := fun z hz ↦ ?_ }
  · have hhead_le_all : ∀ x ∈ rest ++ fresh, G.dist start u' ≤ G.dist start x := by
      cases hq : rest ++ fresh with
      | nil => simp [hq] at hu'
      | cons hd tl =>
        simp only [hq, List.head?_cons, Option.mem_def, Option.some.injEq] at hu'
        rw [hq] at hsorted'; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · rw [hu']
        · rw [← hu']; exact (List.pairwise_cons.mp hsorted').1 x hx
    have hu'_le : G.dist start u' ≤ G.dist start u + 1 :=
      (List.mem_append.mp (List.mem_of_head? hu')).elim (hrest_le u')
        (fun h ↦ by rw [hfresh_dist u' h])
    refine ⟨Finset.mem_union_left _ (hinv.mem_visited_of_dist_le_head hrz (by omega)),
      fun hz_q ↦ ?_⟩
    have := hhead_le_all z hz_q; omega
  · have hb_ge : G.dist start u ≤ G.dist start b := (List.mem_append.mp hb).elim (hrest_ge b)
      (fun h ↦ by rw [hfresh_dist b h]; omega)
    rw [hsdiff, Finset.mem_insert] at hp
    exact hp.elim (fun h ↦ h ▸ hb_ge)
      (fun hp' ↦ (hinv.expanded_dist_le p hp' u (by simp)).trans hb_ge)
  · rw [hsdiff]; rcases Finset.mem_union.mp hz with hz | hz
    · exact (hinv.visited_parent z hz).imp_right fun ⟨p, hp, hadj⟩ ↦
        ⟨p, Finset.mem_insert_of_mem hp, hadj⟩
    · exact Or.inr ⟨u, Finset.mem_insert_self u _, (mem_neighborFinset G u z).mp hz⟩

private lemma fuel_pos_of_cons {V : Type*} [Fintype V] [LinearOrder V]
    {u : V} {rest : List V} {visited : Finset V} {fuel : ℕ}
    (hfuel : Fintype.card V ≤ (visited \ (u :: rest).toFinset).card + fuel) : 0 < fuel := by
  by_contra h0
  have hcard := Finset.card_le_card
    (Finset.subset_univ (insert u (visited \ (u :: rest).toFinset)))
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_univ] at hcard; omega

private lemma mem_visited_of_closed_reachable {V : Type*} {G : SimpleGraph V} {start v : V}
    {visited : Finset V} (hstart : start ∈ visited)
    (hcl : ∀ x ∈ visited, ∀ y, G.Adj x y → y ∈ visited) (hr : G.Reachable start v) :
    v ∈ visited := by
  obtain ⟨p⟩ := hr
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ visited → b ∈ visited := by
    intro a b q; induction q with
    | nil => exact id
    | @cons x y _ hadj _ ih => exact fun hx ↦ ih (hcl x hx y hadj)
  exact hwalk p hstart

private lemma bfsOrderLoop_nodup_and_notMem_expanded {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {start : V} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V), BfsOrdInv G start queue visited →
      (G.bfsOrderLoop fuel queue visited).Nodup ∧
        ∀ v ∈ G.bfsOrderLoop fuel queue visited, v ∉ visited \ queue.toFinset
  | 0, _, _, _ => ⟨List.nodup_nil, fun _ hv ↦ by simp at hv⟩
  | _ + 1, [], _, _ => ⟨List.nodup_nil, fun _ hv ↦ by simp at hv⟩
  | fuel + 1, u :: rest, visited, hinv => by
    rw [bfsOrderLoop_cons]
    obtain ⟨hnodup, hnotMem⟩ := bfsOrderLoop_nodup_and_notMem_expanded fuel _ _ hinv.step
    have hsdiff := sdiff_sort_step G hinv.nodup hinv.queue_sub
    refine ⟨List.nodup_cons.mpr ⟨fun hu ↦ ?_, hnodup⟩, fun v hv ↦ ?_⟩
    · have := hnotMem u hu; rw [hsdiff] at this; exact this (Finset.mem_insert_self u _)
    · rcases List.mem_cons.mp hv with rfl | hv'
      · simp
      · have hv_not := hnotMem v hv'; rw [hsdiff] at hv_not
        exact fun h ↦ hv_not (Finset.mem_insert_of_mem h)

private lemma bfsOrderLoop_mem_iff_reachable {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {start : V} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V), BfsOrdInv G start queue visited →
      Fintype.card V ≤ (visited \ queue.toFinset).card + fuel →
      ∀ v, v ∈ G.bfsOrderLoop fuel queue visited ↔
        G.Reachable start v ∧ v ∉ visited \ queue.toFinset
  | 0, [], visited, hinv, _, _ => by
    simp only [bfsOrderLoop_zero, List.not_mem_nil, List.toFinset_nil, Finset.sdiff_empty,
      false_iff, not_and, not_not]
    exact mem_visited_of_closed_reachable hinv.start_mem
      (fun x hx y hadj ↦ hinv.expanded_closed x hx (by simp) y hadj)
  | 0, _ :: _, _, _, hfuel, _ => absurd hfuel (by have := fuel_pos_of_cons hfuel; omega)
  | _ + 1, [], visited, hinv, _, _ => by
    simp only [bfsOrderLoop_nil, List.not_mem_nil, List.toFinset_nil, Finset.sdiff_empty,
      false_iff, not_and, not_not]
    exact mem_visited_of_closed_reachable hinv.start_mem
      (fun x hx y hadj ↦ hinv.expanded_closed x hx (by simp) y hadj)
  | fuel + 1, u :: rest, visited, hinv, hfuel, v => by
    rw [bfsOrderLoop_cons]
    have hsdiff := sdiff_sort_step G hinv.nodup hinv.queue_sub
    have hcard := card_sdiff_sort_step G hinv.nodup hinv.queue_sub
    rw [List.mem_cons, bfsOrderLoop_mem_iff_reachable fuel _ _ hinv.step (by omega) v, hsdiff]
    constructor
    · rintro (rfl | ⟨hr, hv_not⟩)
      · exact ⟨hinv.reach v (hinv.queue_sub v (by simp)), by simp⟩
      · exact ⟨hr, fun hm ↦ hv_not (Finset.mem_insert_of_mem hm)⟩
    · rintro ⟨hr, hv_not⟩
      by_cases hvu : v = u
      · exact Or.inl hvu
      · exact Or.inr ⟨hr, fun hm ↦ (Finset.mem_insert.mp hm).elim hvu hv_not⟩

private lemma prefix_bfsOrderLoop_append {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {start : V} :
    ∀ (q s : List V) (fuel : ℕ) (visited : Finset V), BfsOrdInv G start (q ++ s) visited →
      Fintype.card V ≤ (visited \ (q ++ s).toFinset).card + fuel →
      q <+: G.bfsOrderLoop fuel (q ++ s) visited
  | [], _, _, _, _, _ => List.nil_prefix
  | u :: q', s, fuel, visited, hinv, hfuel => by
    rw [List.cons_append] at hinv hfuel ⊢
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fuel_pos_of_cons hfuel).ne'
    rw [bfsOrderLoop_cons, List.prefix_cons_inj, List.append_assoc]
    have hcard := card_sdiff_sort_step G hinv.nodup hinv.queue_sub
    have hstep := hinv.step; rw [List.append_assoc] at hcard
    have hstep' : BfsOrdInv G start (q' ++ (s ++ (G.neighborFinset u \ visited).sort (· ≤ ·)))
        (visited ∪ G.neighborFinset u) := by simpa only [List.append_assoc] using hstep
    exact prefix_bfsOrderLoop_append q' (s ++ (G.neighborFinset u \ visited).sort (· ≤ ·))
      fuel' (visited ∪ G.neighborFinset u) hstep' (by omega)

private lemma queue_prefix_bfsOrderLoop {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {start : V} {fuel : ℕ} {queue : List V}
    {visited : Finset V} (hinv : BfsOrdInv G start queue visited)
    (hfuel : Fintype.card V ≤ (visited \ queue.toFinset).card + fuel) :
    queue <+: G.bfsOrderLoop fuel queue visited := by
  simpa using prefix_bfsOrderLoop_append queue [] fuel visited (by simpa using hinv)
    (by simpa using hfuel)

private lemma pairwise_dist_le_bfsOrderLoop {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {start : V} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V), BfsOrdInv G start queue visited →
      Fintype.card V ≤ (visited \ queue.toFinset).card + fuel →
      (G.bfsOrderLoop fuel queue visited).Pairwise (fun a b ↦ G.dist start a ≤ G.dist start b)
  | 0, _, _, _, _ => List.Pairwise.nil
  | _ + 1, [], _, _, _ => List.Pairwise.nil
  | fuel + 1, u :: rest, visited, hinv, hfuel => by
    rw [bfsOrderLoop_cons]
    have hsdiff := sdiff_sort_step G hinv.nodup hinv.queue_sub
    have hcard := card_sdiff_sort_step G hinv.nodup hinv.queue_sub
    refine List.pairwise_cons.mpr
      ⟨fun w hw ↦ ?_, pairwise_dist_le_bfsOrderLoop fuel _ _ hinv.step (by omega)⟩
    obtain ⟨hrw, hw_not⟩ :=
      (bfsOrderLoop_mem_iff_reachable fuel _ _ hinv.step (by omega) w).mp hw
    rw [hsdiff, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons] at hw_not
    by_cases hw_vis : w ∈ visited
    · have hw_rest : w ∈ rest := by
        by_contra hnr
        exact hw_not (Or.inr ⟨hw_vis, by simp [show w ≠ u from fun h ↦ hw_not (Or.inl h), hnr]⟩)
      exact (List.pairwise_cons.mp hinv.sorted_dist).1 w hw_rest
    · have hnot_le : ¬ G.dist start w ≤ G.dist start u :=
        fun hle ↦ hw_vis (hinv.mem_visited_of_dist_le_head hrw hle)
      omega

/-- The ordered breadth-first traversal `G.bfsOrder start` contains no duplicate vertices. -/
theorem nodup_bfsOrder {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (start : V) :
    (G.bfsOrder start).Nodup :=
  (bfsOrderLoop_nodup_and_notMem_expanded (Fintype.card V) [start] {start}
    (bfsOrdInv_init G start)).1

/-- The ordered breadth-first traversal `G.bfsOrder start` starts at `start`. -/
theorem head?_bfsOrder {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (start : V) :
    (G.bfsOrder start).head? = some start := by
  have _ : Nonempty V := ⟨start⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := V)).ne'
  rw [bfsOrder_def, hk, bfsOrderLoop_cons, List.head?_cons]

/-- A vertex `v` belongs to `G.bfsOrder start` if and only if `v` is reachable from `start`. -/
@[simp, grind =]
theorem mem_bfsOrder_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {start v : V} :
    v ∈ G.bfsOrder start ↔ G.Reachable start v := by
  rw [bfsOrder_def, bfsOrderLoop_mem_iff_reachable (Fintype.card V) [start] {start}
    (bfsOrdInv_init G start) (by simp)]
  simp

/-- Graph distance from `start` is nondecreasing along `G.bfsOrder start`. -/
theorem pairwise_dist_le_bfsOrder {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (start : V) :
    (G.bfsOrder start).Pairwise (fun a b ↦ G.dist start a ≤ G.dist start b) :=
  pairwise_dist_le_bfsOrderLoop (Fintype.card V) [start] {start} (bfsOrdInv_init G start) (by simp)

private lemma tree_child_notMem_visited_of_mem_bfsOrderLoop {V : Type*} [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {start β δ : V}
    {fuel : ℕ} {queue : List V} {visited : Finset V}
    (hinv : BfsOrdInv T start queue visited)
    (hfuel : Fintype.card V ≤ (visited \ queue.toFinset).card + fuel)
    (hβ : β ∈ T.bfsOrderLoop fuel queue visited) (hδ : hT.IsChild start β δ) :
    δ ∉ visited := by
  intro hδ_vis
  obtain ⟨hrβ, hβ_not_exp⟩ := (bfsOrderLoop_mem_iff_reachable fuel queue visited hinv hfuel β).mp hβ
  rcases hinv.visited_parent δ hδ_vis with hδ_start | ⟨p, hp_exp, hadj⟩
  · exact hδ.ne_root hδ_start
  · have hp_ne_β : p ≠ β := fun h ↦ hβ_not_exp (h ▸ hp_exp)
    rcases (hT.adj_iff_isChild_or_isChild (o := start)).mp hadj with hpδ | hδp
    · exact hp_ne_β (hpδ.unique_parent hδ)
    · have hdp : T.dist start p = T.dist start β + 2 := by
        have h1 := hδ.vertexLength_eq; have h2 := hδp.vertexLength_eq
        rw [vertexLength_def, vertexLength_def] at h1 h2; omega
      have hp_le_β : T.dist start p ≤ T.dist start β := by
        by_cases hβ_q : β ∈ queue
        · exact hinv.expanded_dist_le p hp_exp β hβ_q
        · cases queue with
          | nil => simp at hβ
          | cons u rest =>
            have hβ_nvis : β ∉ visited := fun hvis ↦
              hβ_not_exp (Finset.mem_sdiff.mpr ⟨hvis, List.mem_toFinset.not.mpr hβ_q⟩)
            have hlt_u : ¬ T.dist start β ≤ T.dist start u :=
              fun hle ↦ hβ_nvis (hinv.mem_visited_of_dist_le_head hrβ hle)
            have := hinv.expanded_dist_le p hp_exp u (by simp); omega
      omega

private lemma sublist_pair_of_prefix_mem_notMem {α : Type*} {p l : List α} {x y : α}
    (hp : p <+: l) (hx : x ∈ p) (hy : y ∈ l) (hyn : y ∉ p) :
    [x, y] <+ l := by
  obtain ⟨s, rfl⟩ := hp
  exact (List.singleton_sublist.mpr hx).append
    (List.singleton_sublist.mpr ((List.mem_append.mp hy).resolve_left hyn))

private lemma sublist_bfsOrderLoop_of_isChild {V : Type*} [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {start α β γ δ : V}
    (hγ : hT.IsChild start α γ) (hδ : hT.IsChild start β δ) :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsOrdInv T start queue visited →
      Fintype.card V ≤ (visited \ queue.toFinset).card + fuel →
      [α, β] <+ T.bfsOrderLoop fuel queue visited →
      [γ, δ] <+ T.bfsOrderLoop fuel queue visited
  | 0, _, _, _, _, hsub => by simp at hsub
  | _ + 1, [], _, _, _, hsub => by simp at hsub
  | fuel + 1, u :: rest, visited, hinv, hfuel, hsub => by
    rw [bfsOrderLoop_cons] at hsub ⊢
    have hcard := card_sdiff_sort_step T hinv.nodup hinv.queue_sub
    rcases List.sublist_cons_iff.mp hsub with hsub' | ⟨t, ht, ht_sub⟩
    · exact (sublist_bfsOrderLoop_of_isChild hT hγ hδ fuel _ _ hinv.step (by omega) hsub').cons _
    · injection ht with hαu hβt; subst hαu; subst hβt
      have hβ_tail : β ∈ T.bfsOrderLoop fuel
          (rest ++ (T.neighborFinset α \ visited).sort (· ≤ ·))
          (visited ∪ T.neighborFinset α) := List.singleton_sublist.mp ht_sub
      have hγ_nvis : γ ∉ visited :=
        tree_child_notMem_visited_of_mem_bfsOrderLoop hT hinv hfuel
          (by rw [bfsOrderLoop_cons]; simp) hγ
      have hγ_q' : γ ∈ rest ++ (T.neighborFinset α \ visited).sort (· ≤ ·) :=
        List.mem_append_right _ <| (Finset.mem_sort _).mpr <|
          Finset.mem_sdiff.mpr ⟨(mem_neighborFinset T α γ).mpr hγ.adj, hγ_nvis⟩
      have hδ_nvis' : δ ∉ visited ∪ T.neighborFinset α :=
        tree_child_notMem_visited_of_mem_bfsOrderLoop hT hinv.step (by omega) hβ_tail hδ
      have hδ_not_q' : δ ∉ rest ++ (T.neighborFinset α \ visited).sort (· ≤ ·) :=
        fun hq ↦ hδ_nvis' (hinv.step.queue_sub δ hq)
      have hδ_tail : δ ∈ T.bfsOrderLoop fuel
          (rest ++ (T.neighborFinset α \ visited).sort (· ≤ ·))
          (visited ∪ T.neighborFinset α) := by
        rw [bfsOrderLoop_mem_iff_reachable fuel _ _ hinv.step (by omega)]
        exact ⟨hT.connected start δ, fun hexp ↦ hδ_nvis' (Finset.mem_sdiff.mp hexp).1⟩
      exact (sublist_pair_of_prefix_mem_notMem (queue_prefix_bfsOrderLoop hinv.step (by omega))
        hγ_q' hδ_tail hδ_not_q').cons _

private lemma sublist_sort_of_lt {V : Type*} [LinearOrder V] {s : Finset V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (hlt : x < y) :
    [x, y] <+ s.sort (· ≤ ·) := by
  have hmem_x : x ∈ s.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
  have hmem_y : y ∈ s.sort (· ≤ ·) := (Finset.mem_sort _).mpr hy
  have hpw : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem_x
  rw [hl] at hmem_y hpw ⊢
  rcases List.mem_append.mp hmem_y with hy₁ | hy₂
  · exfalso
    have hsub : [y, x] <+ l₁ ++ x :: l₂ :=
      (List.singleton_sublist.mpr hy₁).append (List.Sublist.cons_cons x (List.nil_sublist l₂))
    exact not_le_of_gt hlt ((List.pairwise_cons.mp (hpw.sublist hsub)).1 x (by simp))
  · rcases List.mem_cons.mp hy₂ with rfl | hy₂'
    · exact absurd rfl hlt.ne
    · exact (List.nil_sublist l₁).append
        (List.Sublist.cons_cons x (List.singleton_sublist.mpr hy₂'))

private lemma sublist_bfsOrderLoop_of_isChild_same {V : Type*} [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {start α γ δ : V}
    (hγ : hT.IsChild start α γ) (hδ : hT.IsChild start α δ) (hlt : γ < δ) :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsOrdInv T start queue visited →
      Fintype.card V ≤ (visited \ queue.toFinset).card + fuel →
      α ∈ T.bfsOrderLoop fuel queue visited →
      [γ, δ] <+ T.bfsOrderLoop fuel queue visited
  | 0, _, _, _, _, hmem => by simp at hmem
  | _ + 1, [], _, _, _, hmem => by simp at hmem
  | fuel + 1, u :: rest, visited, hinv, hfuel, hmem => by
    rw [bfsOrderLoop_cons] at hmem ⊢
    have hcard := card_sdiff_sort_step T hinv.nodup hinv.queue_sub
    have hfuel' : Fintype.card V ≤ ((visited ∪ T.neighborFinset u) \
        (rest ++ (T.neighborFinset u \ visited).sort (· ≤ ·)).toFinset).card + fuel := by omega
    rcases List.mem_cons.mp hmem with hmem_eq | hmem'
    · subst hmem_eq
      have hγ_nvis : γ ∉ visited :=
        tree_child_notMem_visited_of_mem_bfsOrderLoop hT hinv hfuel
          (by rw [bfsOrderLoop_cons]; simp) hγ
      have hδ_nvis : δ ∉ visited :=
        tree_child_notMem_visited_of_mem_bfsOrderLoop hT hinv hfuel
          (by rw [bfsOrderLoop_cons]; simp) hδ
      have hsub_fresh : [γ, δ] <+ (T.neighborFinset α \ visited).sort (· ≤ ·) :=
        sublist_sort_of_lt
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset T α γ).mpr hγ.adj, hγ_nvis⟩)
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset T α δ).mpr hδ.adj, hδ_nvis⟩) hlt
      obtain ⟨s, hs⟩ := queue_prefix_bfsOrderLoop hinv.step hfuel'
      rw [← hs]
      exact (((List.nil_sublist rest).append hsub_fresh).append (List.nil_sublist s)).cons _
    · exact (sublist_bfsOrderLoop_of_isChild_same hT hγ hδ hlt fuel _ _ hinv.step hfuel'
        hmem').cons _

/-- In any finite tree `T` rooted at `start`, if `α` precedes `β` in `T.bfsOrder start`, `γ` is a
child of `α`, and `δ` is a child of `β`, then `γ` precedes `δ` in `T.bfsOrder start`. -/
theorem IsTree.sublist_bfsOrder_of_isChild {V : Type*} [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {start α β γ δ : V}
    (hαβ : [α, β] <+ T.bfsOrder start) (hγ : hT.IsChild start α γ)
    (hδ : hT.IsChild start β δ) :
    [γ, δ] <+ T.bfsOrder start :=
  sublist_bfsOrderLoop_of_isChild hT hγ hδ (Fintype.card V) [start] {start}
    (bfsOrdInv_init T start) (by simp) hαβ

/-- In any finite tree `T` rooted at `start`, if `γ` and `δ` are children of the same vertex `α`
with `γ < δ`, then `γ` precedes `δ` in `T.bfsOrder start`. -/
theorem IsTree.sublist_bfsOrder_of_isChild_same {V : Type*} [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {start α γ δ : V}
    (hγ : hT.IsChild start α γ) (hδ : hT.IsChild start α δ) (hlt : γ < δ) :
    [γ, δ] <+ T.bfsOrder start :=
  sublist_bfsOrderLoop_of_isChild_same hT hγ hδ hlt (Fintype.card V) [start] {start}
    (bfsOrdInv_init T start) (by simp) ((mem_bfsOrder_iff T).mpr (hT.connected start α))

private lemma ncard_children_eq_greedyChildCount {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} (hT : T ∈ treesWithDegreeSeq d) (u : Fin n) :
    (hT.1.children ⟨0, by omega⟩ u).ncard = greedyChildCount d u := by
  let r₀ : Fin n := ⟨0, by omega⟩
  by_cases hu0 : u.val = 0
  · have hur : u = r₀ := Fin.ext hu0
    have hnbhd : T.neighborSet u = hT.1.children r₀ u := by
      ext v
      rw [mem_neighborSet, hT.1.adj_iff_isChild_or_isChild (o := r₀), IsTree.mem_children_iff, hur]
      exact ⟨fun h ↦ h.resolve_right fun hc ↦ hc.ne_root rfl, Or.inl⟩
    have hdeg := hT.2 u; rw [hnbhd] at hdeg
    rw [greedyChildCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]; exact hdeg
  · have hu_ne : u ≠ r₀ := fun h ↦ hu0 (congrArg Fin.val h)
    have hdu1 : 1 ≤ d u :=
      ((treesWithDegreeSeq_nonempty_iff_of_two_le (by simpa using hn) d).mp ⟨T, hT⟩).1 u
    let p : Fin n := hT.1.treeParent r₀ u
    have hp_child : hT.1.IsChild r₀ p u := hT.1.isChild_treeParent hu_ne
    have hnbhd : T.neighborSet u = insert p (hT.1.children r₀ u) := by
      ext v
      rw [mem_neighborSet, hT.1.adj_iff_isChild_or_isChild (o := r₀), Set.mem_insert_iff,
        IsTree.mem_children_iff]
      exact ⟨fun h ↦ h.elim Or.inr fun hvu ↦ Or.inl (hvu.unique_parent hp_child),
        fun h ↦ h.elim (fun hvp ↦ Or.inr (hvp ▸ hp_child)) Or.inl⟩
    have hp_notMem : p ∉ hT.1.children r₀ u := by
      rw [IsTree.mem_children_iff]; intro hup
      have h1 := hp_child.vertexLength_eq; have h2 := hup.vertexLength_eq; omega
    have hdeg : (hT.1.children r₀ u).ncard + 1 = d u := by
      have h := hT.2 u; rwa [hnbhd, Set.ncard_insert_of_notMem hp_notMem (Set.toFinite _)] at h
    rw [greedyChildCount_of_pos d (Nat.pos_of_ne_zero hu0)]
    change (hT.1.children r₀ u).ncard = d u - 1; omega

/-- **Level-and-child-order uniqueness of `SimpleGraph.greedyTree`.** Let `2 ≤ n`, let
`d : Fin n → ℕ` be antitone, and let `T ∈ treesWithDegreeSeq d`. If vertices strictly closer to
the root `0` have strictly smaller labels and same-level vertices have order-preserving children,
then `T = greedyTree d`. -/
theorem eq_greedyTree_of_level_and_child_order {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} (hd : Antitone d) {T : SimpleGraph (Fin n)}
    (hT : T ∈ treesWithDegreeSeq d)
    (hlevel : ∀ α β : Fin n, T.dist ⟨0, by omega⟩ β < T.dist ⟨0, by omega⟩ α → β < α)
    (hchild : ∀ α β γ δ : Fin n,
      T.dist ⟨0, by omega⟩ α = T.dist ⟨0, by omega⟩ β → α < β →
        hT.1.IsChild ⟨0, by omega⟩ α γ → hT.1.IsChild ⟨0, by omega⟩ β δ → γ < δ) :
    T = greedyTree d := by
  classical
  set r₀ : Fin n := ⟨0, by omega⟩
  have hmono_dist : Monotone (T.dist r₀) := fun α β hαβ ↦ by
    by_contra hgt; exact not_le_of_gt (hlevel α β (Nat.lt_of_not_le hgt)) hαβ
  have hchild_lt : ∀ u₁ u₂ v₁ v₂ : Fin n,
      u₁ < u₂ → hT.1.IsChild r₀ u₁ v₁ → hT.1.IsChild r₀ u₂ v₂ → v₁ < v₂ := by
    intro u₁ u₂ v₁ v₂ hu hc₁ hc₂
    rcases lt_or_eq_of_le (hmono_dist hu.le) with hlt_d | heq_d
    · have hd₁ := (hT.1.isChild_iff_adj_and_dist_eq.mp hc₁).2
      have hd₂ := (hT.1.isChild_iff_adj_and_dist_eq.mp hc₂).2
      exact hlevel v₂ v₁ (by omega)
    · exact hchild u₁ u₂ v₁ v₂ heq_d hu hc₁ hc₂
  let F : Fin n → Finset (Fin n) :=
    fun u ↦ Finset.univ.filter fun v : Fin n ↦ hT.1.IsChild r₀ u v
  have hcard_F : ∀ u : Fin n, (F u).card = greedyChildCount d u := fun u ↦ by
    have hcoe : (F u : Set (Fin n)) = hT.1.children r₀ u := by ext v; simp [F]
    rw [← Set.ncard_coe_finset, hcoe]; exact ncard_children_eq_greedyChildCount hn hT u
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) F :=
    fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((Finset.mem_filter.mp hv₁).2.unique_parent (Finset.mem_filter.mp hv₂).2)
  have hchild_in_interval : ∀ u v : Fin n,
      hT.1.IsChild r₀ u v → greedyChildStart d u ≤ v.val ∧ v.val < greedyChildEnd d u := by
    intro u v hc
    have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hc.ne_root (Fin.ext h0)
    let Sv : Finset (Fin n) := (Finset.univ.filter (· < v)).erase r₀
    have hr₀_mem : r₀ ∈ Finset.univ.filter (· < v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hv_pos⟩
    have hcard_Sv : Sv.card = v.val - 1 := by
      rw [Finset.card_erase_of_mem hr₀_mem, card_filter_lt_fin v]
    let B : Finset (Fin n) := (Finset.univ.filter (· < u)).biUnion F
    have hcard_B : B.card = ∑ k ∈ Finset.univ.filter (· < u), greedyChildCount d k := by
      rw [Finset.card_biUnion (hdisj.subset (Finset.subset_univ _))]
      exact Finset.sum_congr rfl fun k _ ↦ hcard_F k
    have hB_sub : B ⊆ Sv := fun w hw ↦ by
      obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp hw
      have hkw_c : hT.1.IsChild r₀ k w := (Finset.mem_filter.mp hwk).2
      exact Finset.mem_erase.mpr ⟨hkw_c.ne_root, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hchild_lt k u w v (Finset.mem_filter.mp hk).2 hkw_c hc⟩⟩
    have hSv_sub : Sv ⊆ B ∪ (F u).erase v := fun w hw ↦ by
      obtain ⟨hw_ne, hw_lt⟩ := Finset.mem_erase.mp hw
      have hlt_wv : w < v := (Finset.mem_filter.mp hw_lt).2
      let k : Fin n := hT.1.treeParent r₀ w
      have hkw_c : hT.1.IsChild r₀ k w := hT.1.isChild_treeParent hw_ne
      rcases lt_trichotomy k u with hku | rfl | huk
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkw_c⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hlt_wv.ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkw_c⟩⟩)
      · exact absurd (hchild_lt u k v w huk hc hkw_c) (not_lt_of_gt hlt_wv)
    have hv_Fu : v ∈ F u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hcu_pos : 0 < greedyChildCount d u := hcard_F u ▸ Finset.card_pos.mpr ⟨v, hv_Fu⟩
    have hle1 : B.card ≤ Sv.card := Finset.card_le_card hB_sub
    have hle2 : Sv.card ≤ B.card + ((F u).erase v).card :=
      (Finset.card_le_card hSv_sub).trans (Finset.card_union_le _ _)
    rw [hcard_B, hcard_Sv] at hle1
    rw [Finset.card_erase_of_mem hv_Fu, hcard_F u, hcard_B, hcard_Sv] at hle2
    rw [greedyChildEnd_def, greedyChildStart_def]; omega
  have hisChild_eq : ∀ u v : Fin n,
      hT.1.IsChild r₀ u v ↔ (isTree_greedyTree hd ⟨T, hT⟩).IsChild r₀ u v := by
    intro u v; rw [isChild_greedyTree_iff (by omega) hd ⟨T, hT⟩ u v]
    refine ⟨hchild_in_interval u v, fun hint ↦ ?_⟩
    have hv_ne : v ≠ r₀ := by
      have : 1 ≤ greedyChildStart d u := by rw [greedyChildStart_def]; omega
      intro h0; rw [h0] at hint; change greedyChildStart d u ≤ 0 ∧ _ at hint; omega
    have hp := hT.1.isChild_treeParent hv_ne
    rwa [greedyChildInterval_unique d (hchild_in_interval _ v hp) hint] at hp
  ext u v; rw [hT.1.adj_iff_isChild_or_isChild (o := r₀),
    (isTree_greedyTree hd ⟨T, hT⟩).adj_iff_isChild_or_isChild (o := r₀),
    hisChild_eq u v, hisChild_eq v u]

private lemma not_sublist_swap_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {x y : α}
    (hxy : [x, y] <+ l) (hyx : [y, x] <+ l) : False := by
  induction l with
  | nil => cases hxy
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.mp hxy with hxy' | ⟨_, ht, hsub⟩
    · rcases List.sublist_cons_iff.mp hyx with hyx' | ⟨_, ht', _⟩
      · exact ih hl.2 hxy' hyx'
      · injection ht' with hya _; subst hya
        exact hl.1 (hxy'.subset (List.mem_cons_of_mem x List.mem_cons_self))
    · injection ht with hxa hy_eq; subst hxa; subst hy_eq
      rcases List.sublist_cons_iff.mp hyx with hyx' | ⟨_, ht', _⟩
      · exact hl.1 (hyx'.subset (List.mem_cons_of_mem y List.mem_cons_self))
      · injection ht' with hyx_eq _; subst hyx_eq
        exact hl.1 (List.singleton_sublist.mp hsub)

private lemma pairwise_le_of_forall_lt_sublist {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Nodup) (h : ∀ x y : α, x < y → x ∈ l → y ∈ l → [x, y] <+ l) :
    l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih htl_nd fun x y hxy hx hy ↦ ?_⟩
    · by_contra hba
      exact not_sublist_swap_of_nodup hl (List.Sublist.cons_cons a (List.singleton_sublist.mpr hb))
        (h b a (lt_of_not_ge hba) (List.mem_cons_of_mem a hb) List.mem_cons_self)
    · rcases List.sublist_cons_iff.mp
        (h x y hxy (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)) with hsub' | ⟨_, ht, _⟩
      · exact hsub'
      · injection ht with hxa _; subst hxa; exact (ha_not hx).elim

/-- Whenever `1 ≤ n`, `d : Fin n → ℕ` is antitone, and `treesWithDegreeSeq d` is nonempty, the
ordered breadth-first traversal of `greedyTree d` from `0` is `List.finRange n`. -/
theorem bfsOrder_greedyTree {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) [DecidableRel (greedyTree d).Adj] :
    (greedyTree d).bfsOrder ⟨0, hn⟩ = List.finRange n := by
  let r₀ : Fin n := ⟨0, hn⟩; let hG := isTree_greedyTree hd hne
  let L := (greedyTree d).bfsOrder r₀
  have hnd : L.Nodup := nodup_bfsOrder (greedyTree d) r₀
  have hmem_all : ∀ v : Fin n, v ∈ L := fun v ↦
    (mem_bfsOrder_iff (greedyTree d)).mpr (hG.connected r₀ v)
  have hhead : L.head? = some r₀ := head?_bfsOrder (greedyTree d) r₀
  have hlt_sub : ∀ x y : Fin n, x < y → [x, y] <+ L := by
    suffices ∀ s (x y : Fin n), x.val + y.val = s → x < y → [x, y] <+ L from
      fun x y hxy ↦ this (x.val + y.val) x y rfl hxy
    intro s; induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro x y hs hxy; by_cases hx0 : x.val = 0
      · have hxr : x = r₀ := Fin.ext hx0; subst hxr
        cases hL : L with
        | nil => simp [hL] at hhead
        | cons hd_L tl_L =>
          simp only [hL, List.head?_cons, Option.some.injEq] at hhead; subst hhead
          exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr
            ((List.mem_cons.mp (hL ▸ hmem_all y)).resolve_left hxy.ne'))
      · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero hx0
        have hy_pos : 0 < y.val := lt_trans hx_pos hxy
        have hpx_lt : greedyParent d x < x := greedyParent_lt_of_pos hd hne hx_pos
        have hpy_lt : greedyParent d y < y := greedyParent_lt_of_pos hd hne hy_pos
        have hcx : hG.IsChild r₀ (greedyParent d x) x :=
          (isChild_greedyTree_iff hn hd hne (greedyParent d x) x).mpr
            ((greedyChildInterval_iff_greedyParent_eq hne (greedyParent d x) x).mpr ⟨hx_pos, rfl⟩)
        have hcy : hG.IsChild r₀ (greedyParent d y) y :=
          (isChild_greedyTree_iff hn hd hne (greedyParent d y) y).mpr
            ((greedyChildInterval_iff_greedyParent_eq hne (greedyParent d y) y).mpr ⟨hy_pos, rfl⟩)
        rcases lt_or_eq_of_le (monotone_greedyParent hne hxy.le) with hpx_py | hpx_eq
        · have hsum_lt : (greedyParent d x).val + (greedyParent d y).val < s := by
            have : (greedyParent d x).val < x.val := hpx_lt
            have : (greedyParent d y).val < y.val := hpy_lt; omega
          exact hG.sublist_bfsOrder_of_isChild
            (ih _ hsum_lt (greedyParent d x) (greedyParent d y) rfl hpx_py) hcx hcy
        · rw [← hpx_eq] at hcy; exact hG.sublist_bfsOrder_of_isChild_same hcx hcy hxy
  have hpw_L : L.Pairwise (· ≤ ·) :=
    pairwise_le_of_forall_lt_sublist hnd fun x y hxy _ _ ↦ hlt_sub x y hxy
  have htoFin_L : L.toFinset = Finset.univ := by ext v; simp [hmem_all v]
  have htoFin_fr : (List.finRange n).toFinset = Finset.univ := by ext v; simp
  have hsort_L : Finset.univ.sort (· ≤ ·) = L := by
    rw [← htoFin_L]; exact (List.toFinset_sort (r := (· ≤ ·)) hnd).mpr hpw_L
  have hsort_fr : Finset.univ.sort (· ≤ ·) = List.finRange n := by
    rw [← htoFin_fr]; exact (List.toFinset_sort (r := (· ≤ ·)) (List.nodup_finRange n)).mpr
      ((List.pairwise_lt_finRange n).imp le_of_lt)
  exact hsort_L.symm.trans hsort_fr

private lemma pair_sublist_finRange_iff {n : ℕ} (x y : Fin n) :
    [x, y] <+ List.finRange n ↔ x < y := by
  refine ⟨fun hsub ↦ (List.pairwise_cons.mp ((List.pairwise_lt_finRange n).sublist hsub)).1 y
    (by simp), fun hxy ↦ ?_⟩
  have hmem_y : y ∈ List.finRange n := List.mem_finRange y
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange x); rw [hl] at hmem_y ⊢
  rcases List.mem_append.mp hmem_y with hy₁ | hy₂
  · exfalso
    have hsub : [y, x] <+ List.finRange n := by
      rw [hl]; exact (List.singleton_sublist.mpr hy₁).append
        (List.Sublist.cons_cons x (List.nil_sublist l₂))
    exact lt_asymm hxy
      ((List.pairwise_cons.mp ((List.pairwise_lt_finRange n).sublist hsub)).1 x (by simp))
  · exact (List.mem_cons.mp hy₂).elim (fun h ↦ absurd h hxy.ne.symm) fun hy₂' ↦
      (List.nil_sublist l₁).append (List.Sublist.cons_cons x (List.singleton_sublist.mpr hy₂'))

/-- **Ordered breadth-first characterization of `SimpleGraph.greedyTree`.** For `1 ≤ n`, an
antitone sequence `d : Fin n → ℕ`, and any tree `T ∈ treesWithDegreeSeq d`, the `<`-ordered
breadth-first traversal `T.bfsOrder ⟨0, hn⟩` equals `List.finRange n` if and only if
`T = greedyTree d`. -/
theorem bfsOrder_eq_finRange_iff_eq_greedyTree {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} (hd : Antitone d) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) :
    T.bfsOrder ⟨0, hn⟩ = List.finRange n ↔ T = greedyTree d := by
  constructor
  · intro hbfs
    by_cases hn1 : n = 1
    · subst hn1; ext x y; simp [Subsingleton.elim x y]
    · refine eq_greedyTree_of_level_and_child_order (by omega) hd hT (fun α β hdist ↦ ?_)
        (fun α β γ δ _ hαβ hγ hδ ↦ ?_)
      · by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hlt
        · exact Nat.lt_irrefl _ hdist
        · have hsub : [α, β] <+ T.bfsOrder ⟨0, hn⟩ := hbfs ▸ (pair_sublist_finRange_iff α β).mpr hlt
          exact not_le_of_gt hdist ((List.pairwise_cons.mp
            ((pairwise_dist_le_bfsOrder T ⟨0, hn⟩).sublist hsub)).1 β (by simp))
      · have hsub_αβ : [α, β] <+ T.bfsOrder ⟨0, hn⟩ :=
          hbfs ▸ (pair_sublist_finRange_iff α β).mpr hαβ
        exact (pair_sublist_finRange_iff γ δ).mp
          (hbfs ▸ hT.1.sublist_bfsOrder_of_isChild hsub_αβ hγ hδ)
  · rintro rfl; exact bfsOrder_greedyTree hn hd ⟨_, hT⟩

end BfsOrder

/-! ### 4. Concrete Finite Witnesses -/

section Witnesses

private lemma antitone_fin4_path : Antitone (![2, 2, 1, 1] : Fin 4 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma nonempty_fin4_path : (treesWithDegreeSeq (![2, 2, 1, 1] : Fin 4 → ℕ)).Nonempty := by
  rw [treesWithDegreeSeq_nonempty_iff_of_two_le (by simp)]
  exact ⟨fun u ↦ by fin_cases u <;> decide, by rw [Fin.sum_univ_four, Fintype.card_fin]; decide⟩

private lemma antitone_fin4_star : Antitone (![3, 1, 1, 1] : Fin 4 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma nonempty_fin4_star : (treesWithDegreeSeq (![3, 1, 1, 1] : Fin 4 → ℕ)).Nonempty := by
  rw [treesWithDegreeSeq_nonempty_iff_of_two_le (by simp)]
  exact ⟨fun u ↦ by fin_cases u <;> decide, by rw [Fin.sum_univ_four, Fintype.card_fin]; decide⟩

private lemma antitone_fin6_witness : Antitone (![3, 2, 2, 1, 1, 1] : Fin 6 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma nonempty_fin6_witness :
    (treesWithDegreeSeq (![3, 2, 2, 1, 1, 1] : Fin 6 → ℕ)).Nonempty := by
  rw [treesWithDegreeSeq_nonempty_iff_of_two_le (by simp)]
  exact ⟨fun u ↦ by fin_cases u <;> decide, by rw [Fin.sum_univ_six, Fintype.card_fin]; decide⟩

/-- On `Fin 4`, `greedyTree ![2, 2, 1, 1]` has edge set `{s(0, 1), s(0, 2), s(1, 3)}`. -/
theorem greedyTree_fin4_path_eq :
    greedyTree ![2, 2, 1, 1] = fromEdgeSet {s((0 : Fin 4), 1), s(0, 2), s(1, 3)} := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Ordered breadth-first traversal of `greedyTree ![2, 2, 1, 1]` from `0` is `List.finRange 4`. -/
theorem bfsOrder_greedyTree_fin4_path :
    (greedyTree ![2, 2, 1, 1]).bfsOrder 0 = List.finRange 4 :=
  bfsOrder_greedyTree (by decide) antitone_fin4_path nonempty_fin4_path

/-- On `Fin 4`, `greedyTree ![3, 1, 1, 1]` has edge set `{s(0, 1), s(0, 2), s(0, 3)}`. -/
theorem greedyTree_fin4_star_eq :
    greedyTree ![3, 1, 1, 1] = fromEdgeSet {s((0 : Fin 4), 1), s(0, 2), s(0, 3)} := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Ordered breadth-first traversal of `greedyTree ![3, 1, 1, 1]` from `0` is `List.finRange 4`. -/
theorem bfsOrder_greedyTree_fin4_star :
    (greedyTree ![3, 1, 1, 1]).bfsOrder 0 = List.finRange 4 :=
  bfsOrder_greedyTree (by decide) antitone_fin4_star nonempty_fin4_star

/-- The path and star greedy trees on `Fin 4` are distinct. -/
theorem greedyTree_fin4_path_ne_star : greedyTree ![2, 2, 1, 1] ≠ greedyTree ![3, 1, 1, 1] := by
  intro h; have hadj : (greedyTree ![2, 2, 1, 1]).Adj 1 3 := by decide
  have hnadj : ¬ (greedyTree ![3, 1, 1, 1]).Adj 1 3 := by decide
  exact hnadj (h ▸ hadj)

/-- Sharpness witness on `Fin 6`: `![3, 2, 1, 1, 1, 1]` has no tree realization. -/
theorem treesWithDegreeSeq_fin6_nonrealizable_eq_empty :
    treesWithDegreeSeq (![3, 2, 1, 1, 1, 1] : Fin 6 → ℕ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro T hT
  have hsum := ((treesWithDegreeSeq_nonempty_iff_of_two_le (by simp) _).mp ⟨T, hT⟩).2
  rw [Fintype.card_fin] at hsum; revert hsum; decide

/-- On `Fin 6`, `greedyTree ![3, 2, 2, 1, 1, 1]` has edges `{01, 02, 03, 14, 25}`. -/
theorem greedyTree_fin6_eq : greedyTree ![3, 2, 2, 1, 1, 1] =
    fromEdgeSet {s((0 : Fin 6), 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5)} := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Ordered BFS traversal of `greedyTree ![3, 2, 2, 1, 1, 1]` from `0` is `List.finRange 6`. -/
theorem bfsOrder_greedyTree_fin6 :
    (greedyTree ![3, 2, 2, 1, 1, 1]).bfsOrder 0 = List.finRange 6 :=
  bfsOrder_greedyTree (by decide) antitone_fin6_witness nonempty_fin6_witness

/-- Separation witness on `Fin 6`: there exists a tree `T ∈ treesWithDegreeSeq ![3, 2, 2, 1, 1, 1]`
distinct from `greedyTree ![3, 2, 2, 1, 1, 1]`. -/
theorem exists_mem_treesWithDegreeSeq_fin6_ne_greedyTree :
    ∃ T : SimpleGraph (Fin 6),
      T ∈ treesWithDegreeSeq ![3, 2, 2, 1, 1, 1] ∧ T ≠ greedyTree ![3, 2, 2, 1, 1, 1] := by
  let p : Fin 6 → Fin 6 := ![0, 0, 0, 0, 2, 1]
  let T : SimpleGraph (Fin 6) := graphOfParentMap p
  let _ : DecidableRel T.Adj :=
    fun u v ↦ show Decidable (u ≠ v ∧ (p u = v ∨ p v = u)) from inferInstance
  have hT_tree : T.IsTree := isTree_graphOfParentMap (r := (0 : Fin 6)) rfl fun v ↦ by
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  have hT_deg : ∀ u : Fin 6, T.degree u = (![3, 2, 2, 1, 1, 1] : Fin 6 → ℕ) u := fun u ↦ by
    fin_cases u <;> decide
  refine ⟨T, mem_treesWithDegreeSeq_iff_degree.mpr ⟨hT_tree, hT_deg⟩, fun heq ↦ ?_⟩
  have hadj : T.Adj 1 5 := by decide
  have hnadj : ¬ (greedyTree ![3, 2, 2, 1, 1, 1]).Adj 1 5 := by decide
  exact hnadj (heq ▸ hadj)

end Witnesses

end SimpleGraph
