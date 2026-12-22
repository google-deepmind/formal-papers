module

public import PaperLib.Combinatorics.Digraph.SetAlgebra
public import Mathlib.Data.EReal.Operations

/-!
# Weighted Digraphs, Minimal k-Component Entering Forests, and Arc-Replacement Optimality

This module develops weighted digraphs (`WeightedDigraph V`), spanning `k`-component entering
forests (`Digraph.kInForests`), extended-real minimum forest weights `φ^k`
(`WeightedDigraph.minForestWeight`), minimal forests (`WeightedDigraph.minKInForests`),
restricted weights (`WeightedDigraph.setWeight`), and dual weight/root conservation laws for arc
replacement:

1. **Restricted and total weights**:
   - `WeightedDigraph.setWeight W G S`: total weight of arcs of `G` outgoing from `S : Set V`.
   - `WeightedDigraph.totalWeight W G`: total weight `WeightedDigraph.setWeight W G Set.univ`.
   - Partition additivity (`WeightedDigraph.setWeight_add_sdiff`), arc-replacement invariance on
     inside/outside subsets, and dual weight conservation
     `WeightedDigraph.totalWeight_arcReplace_add`.
2. **Spanning `k`-component entering forests and minimum weights**:
   - `Digraph.kInForests G k`: spanning entering forests in `G` with `k` roots (`F^k`).
   - `WeightedDigraph.minForestWeight W k : EReal`: minimum weight `φ^k` of `F^k`, equal to `⊤`
     (`∞`) when `F^k = ∅` (in particular, `φ^0 = ∞`).
   - `WeightedDigraph.minKInForests W k`: family `\tilde{F}^k` of minimum-weight `k`-component
     entering forests, with nonemptiness whenever `F^k` is nonempty.
3. **Dual optimality under arc replacement**:
   - `WeightedDigraph.arcReplace_mem_minKInForests_of_eq`: dual optimality when both forests have
     the same number of roots in `D`.
   - `WeightedDigraph.arcReplace_mem_minKInForests_of_add`: dual optimality when the root count in
     `D` shifts by `n - m`.
4. **Boundary algebras `k = 1` and `k = |V|`**:
   - Trivial bottom algebra for `k = 1` (`Set.univ` is the unique atom when `\tilde{F}^1` is
     nonempty) and discrete top Boolean algebra for `k = |V|` (every singleton is an atom when
     `F^{|V|}` is nonempty).

## References

* Vasily Buslov, *When a forest, narrowed to an atom of subset algebra, turns out to be a tree*,
  arXiv:2501.19068 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

private lemma digraphFinite {V : Type*} [Finite V] : Finite (Digraph V) :=
  Finite.of_injective (fun G : Digraph V ↦ G.Adj) fun G₁ G₂ h ↦ by
    ext u v
    exact Iff.of_eq (congrFun (congrFun h u) v)

namespace Digraph

section SpanningInForests
variable {V : Type*}

/-- The family `F^k` of spanning entering forests in `G` consisting of `k` rooted trees. -/
def kInForests (G : Digraph V) (k : ℕ) : Set (Digraph V) :=
  {F | F ≤ G ∧ F.IsInForest ∧ F.inForestRootCount = k}

lemma kInForests_def (G : Digraph V) (k : ℕ) :
    G.kInForests k = {F | F ≤ G ∧ F.IsInForest ∧ F.inForestRootCount = k} := by
  unfold kInForests; rfl

lemma mem_kInForests_iff {G F : Digraph V} {k : ℕ} :
    F ∈ G.kInForests k ↔ F ≤ G ∧ F.IsInForest ∧ F.inForestRootCount = k := by
  rw [kInForests_def]; rfl

/-- On finite vertex types, `G.kInForests k` is finite. -/
lemma kInForests_finite [Finite V] (G : Digraph V) (k : ℕ) : (G.kInForests k).Finite := by
  have _ : Finite (Digraph V) := digraphFinite
  exact Set.toFinite _

/-- Every spanning entering forest on a nonempty finite vertex type has at least one root. -/
lemma inForestRootCount_pos_of_nonempty [Finite V] [Nonempty V] {F : Digraph V}
    (hF : F.IsInForest) : 0 < F.inForestRootCount := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [inForestRootCount_def]
  exact (Set.ncard_pos (s := F.inForestRoots)).mpr
    ⟨F.inForestRoot v, mem_inForestRoots_iff.mpr (hF.inForestRoot_isSink v)⟩

lemma inForestRootCount_le_card [Finite V] (F : Digraph V) :
    F.inForestRootCount ≤ Nat.card V := by
  rw [inForestRootCount_def, ← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- When `V` is nonempty, `G.kInForests 0` is empty since every forest has at least one root. -/
@[simp] lemma kInForests_zero_eq_empty [Finite V] [Nonempty V] (G : Digraph V) :
    G.kInForests 0 = ∅ := by
  ext F
  simp only [mem_kInForests_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hF hcnt
  exact (inForestRootCount_pos_of_nonempty hF).ne' hcnt

/-- In a `1`-component entering forest `F`, every vertex reaches the unique root, so
`F.inSubtreeVerts r = Set.univ`. -/
lemma inSubtreeVerts_eq_univ_of_inForestRootCount_eq_one [Finite V] {F : Digraph V}
    (hF : F.IsInForest) (hcnt : F.inForestRootCount = 1) {r : V} (hr : r ∈ F.inForestRoots) :
    F.inSubtreeVerts r = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, mem_inSubtreeVerts_iff]
  obtain rfl : F.inForestRoot v = r := by
    rw [inForestRootCount_def] at hcnt
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcnt
    have h1 : F.inForestRoot v ∈ ({a} : Set V) :=
      ha ▸ mem_inForestRoots_iff.mpr (hF.inForestRoot_isSink v)
    have h2 : r ∈ ({a} : Set V) := ha ▸ hr
    rw [Set.mem_singleton_iff] at h1 h2
    exact h1.trans h2.symm
  exact hF.reflTransGen_inForestRoot v

/-- Root-count decomposition of `F.arcReplace G D`. -/
lemma inForestRootCount_arcReplace [Finite V] (F G : Digraph V) (D : Set V) :
    (F.arcReplace G D).inForestRootCount =
      (F.inForestRoots ∩ Dᶜ).ncard + (G.inForestRoots ∩ D).ncard := by
  rw [inForestRootCount_def, arcReplace_inForestRoots, Set.inter_comm D, Set.inter_comm Dᶜ,
    Set.union_comm]
  refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
  rw [Set.disjoint_left]
  intro u ⟨_, huD⟩ ⟨_, huD'⟩
  exact huD huD'

/-- Root-count decomposition of `F.inForestRootCount` across `Dᶜ` and `D`. -/
lemma inForestRootCount_eq_inter_compl_add_inter [Finite V] (F : Digraph V) (D : Set V) :
    F.inForestRootCount = (F.inForestRoots ∩ Dᶜ).ncard + (F.inForestRoots ∩ D).ncard := by
  have hself : F.arcReplace F D = F := by
    ext u v
    by_cases hu : u ∈ D <;> simp [arcReplace_adj, hu]
  conv_lhs => rw [← hself]
  exact inForestRootCount_arcReplace F F D

/-- Root-count relation between `F.arcReplace G D` and `F`. -/
lemma inForestRootCount_arcReplace_add_inter [Finite V] (F G : Digraph V) (D : Set V) :
    (F.arcReplace G D).inForestRootCount + (F.inForestRoots ∩ D).ncard =
      F.inForestRootCount + (G.inForestRoots ∩ D).ncard := by
  rw [inForestRootCount_arcReplace, inForestRootCount_eq_inter_compl_add_inter F D]
  omega

/-- Dual root-count conservation for arc replacement. -/
lemma inForestRootCount_arcReplace_add [Finite V] (F G : Digraph V) (D : Set V) :
    (F.arcReplace G D).inForestRootCount + (G.arcReplace F D).inForestRootCount =
      F.inForestRootCount + G.inForestRootCount := by
  have h1 := inForestRootCount_arcReplace_add_inter F G D
  have h2 := inForestRootCount_arcReplace_add_inter G F D
  omega

end SpanningInForests

end Digraph

section WeightedDigraph
variable {V : Type*}

/-- A weighted directed graph `(graph, weight)` on vertex type `V` with real arc weights. -/
@[ext] structure WeightedDigraph (V : Type*) where
  /-- Underlying directed graph. -/
  graph : Digraph V
  /-- Real weight assigned to each directed pair `(u, v)`. -/
  weight : V → V → ℝ

namespace WeightedDigraph

/-- Weight `Upsilon^G_S` of all arcs of `G` outgoing from vertices in `S : Set V`. -/
noncomputable def setWeight [Finite V] (W : WeightedDigraph V) (G : Digraph V) (S : Set V) : ℝ :=
  have _ : Fintype V := Fintype.ofFinite V
  let _ := Classical.decPred (· ∈ S)
  let _ := Classical.decRel G.Adj
  ∑ u : V, if u ∈ S then ∑ v : V, if G.Adj u v then W.weight u v else 0 else 0

lemma setWeight_def [Finite V] (W : WeightedDigraph V) (G : Digraph V) (S : Set V) :
    W.setWeight G S =
      (have _ : Fintype V := Fintype.ofFinite V
       let _ := Classical.decPred (· ∈ S)
       let _ := Classical.decRel G.Adj
       ∑ u : V, if u ∈ S then ∑ v : V, if G.Adj u v then W.weight u v else 0 else 0) := by
  unfold setWeight; rfl

/-- Total weight `Upsilon^G = Upsilon^G_N` of all arcs of `G`. -/
noncomputable def totalWeight [Finite V] (W : WeightedDigraph V) (G : Digraph V) : ℝ :=
  W.setWeight G Set.univ

lemma totalWeight_def [Finite V] (W : WeightedDigraph V) (G : Digraph V) :
    W.totalWeight G = W.setWeight G Set.univ := by
  unfold totalWeight; rfl

@[simp] lemma setWeight_empty [Finite V] (W : WeightedDigraph V) (G : Digraph V) :
    W.setWeight G ∅ = 0 := by
  have _ : Fintype V := Fintype.ofFinite V
  simp [setWeight_def]

/-- Partition additivity of restricted outgoing weight across `S ∩ D` and `S \ D`. -/
lemma setWeight_add_sdiff [Finite V] (W : WeightedDigraph V) (G : Digraph V) (S D : Set V) :
    W.setWeight G S = W.setWeight G (S ∩ D) + W.setWeight G (S \ D) := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  simp only [setWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huS : u ∈ S <;> by_cases huD : u ∈ D <;> simp [huS, huD]

lemma totalWeight_eq_setWeight_add_compl [Finite V] (W : WeightedDigraph V) (G : Digraph V)
    (D : Set V) :
    W.totalWeight G = W.setWeight G D + W.setWeight G Dᶜ := by
  have h := W.setWeight_add_sdiff G Set.univ D
  simpa [totalWeight_def, Set.univ_inter, Set.sdiff_eq] using h

lemma setWeight_arcReplace_of_subset [Finite V] (W : WeightedDigraph V)
    (F G : Digraph V) {S D : Set V} (hSD : S ⊆ D) :
    W.setWeight (F.arcReplace G D) S = W.setWeight G S := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  simp only [setWeight_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huS : u ∈ S
  · simp [huS, hSD huS]
  · simp [huS]

lemma setWeight_arcReplace_of_disjoint [Finite V] (W : WeightedDigraph V)
    (F G : Digraph V) {S D : Set V} (hSD : Disjoint S D) :
    W.setWeight (F.arcReplace G D) S = W.setWeight F S := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  simp only [setWeight_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huS : u ∈ S
  · have huD : u ∉ D := Set.disjoint_left.mp hSD huS
    simp [huS, huD]
  · simp [huS]

lemma setWeight_arcReplace_compl [Finite V] (W : WeightedDigraph V)
    (F G : Digraph V) (D : Set V) :
    W.setWeight (F.arcReplace G D) Dᶜ = W.setWeight F Dᶜ :=
  W.setWeight_arcReplace_of_disjoint F G disjoint_compl_left

/-- **Dual weight conservation under arc replacement**: the sum of weights of `F.arcReplace G D`
and `G.arcReplace F D` equals `W.totalWeight F + W.totalWeight G`. -/
theorem totalWeight_arcReplace_add [Finite V] (W : WeightedDigraph V)
    (F G : Digraph V) (D : Set V) :
    W.totalWeight (F.arcReplace G D) + W.totalWeight (G.arcReplace F D) =
      W.totalWeight F + W.totalWeight G := by
  have h1 : W.setWeight (F.arcReplace G D) D = W.setWeight G D :=
    W.setWeight_arcReplace_of_subset F G fun _ h ↦ h
  have h2 : W.setWeight (G.arcReplace F D) D = W.setWeight F D :=
    W.setWeight_arcReplace_of_subset G F fun _ h ↦ h
  have h3 : W.setWeight (F.arcReplace G D) Dᶜ = W.setWeight F Dᶜ :=
    W.setWeight_arcReplace_compl F G D
  have h4 : W.setWeight (G.arcReplace F D) Dᶜ = W.setWeight G Dᶜ :=
    W.setWeight_arcReplace_compl G F D
  rw [W.totalWeight_eq_setWeight_add_compl (F.arcReplace G D) D,
    W.totalWeight_eq_setWeight_add_compl (G.arcReplace F D) D,
    W.totalWeight_eq_setWeight_add_compl F D,
    W.totalWeight_eq_setWeight_add_compl G D, h1, h2, h3, h4]
  ring

/-- Finset of weights of all spanning `k`-component entering forests in `W.graph`. -/
noncomputable def kInForestWeightFinset [Finite V] (W : WeightedDigraph V) (k : ℕ) : Finset ℝ :=
  (W.graph.kInForests_finite k).toFinset.image W.totalWeight

lemma kInForestWeightFinset_def [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    W.kInForestWeightFinset k = (W.graph.kInForests_finite k).toFinset.image W.totalWeight := by
  unfold kInForestWeightFinset; rfl

lemma kInForestWeightFinset_nonempty_iff [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    (W.kInForestWeightFinset k).Nonempty ↔ (W.graph.kInForests k).Nonempty := by
  simp [kInForestWeightFinset_def, Set.Finite.toFinset_nonempty]

/-- Minimum weight `φ^k` over `F^k`, defined in `EReal` so that `φ^k = ⊤` when `F^k = ∅`
(in particular `φ^0 = ⊤`). -/
noncomputable def minForestWeight [Finite V] (W : WeightedDigraph V) (k : ℕ) : EReal :=
  if h : (W.kInForestWeightFinset k).Nonempty then
    (((W.kInForestWeightFinset k).min' h : ℝ) : EReal)
  else
    ⊤

lemma minForestWeight_def [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    W.minForestWeight k =
      if h : (W.kInForestWeightFinset k).Nonempty then
        (((W.kInForestWeightFinset k).min' h : ℝ) : EReal)
      else
        ⊤ := by
  unfold minForestWeight; rfl

/-- Family `\tilde{F}^k` of minimum-weight `k`-component entering forests in `W.graph`. -/
def minKInForests [Finite V] (W : WeightedDigraph V) (k : ℕ) : Set (Digraph V) :=
  {F ∈ W.graph.kInForests k | (W.totalWeight F : EReal) = W.minForestWeight k}

lemma minKInForests_def [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    W.minKInForests k =
      {F ∈ W.graph.kInForests k | (W.totalWeight F : EReal) = W.minForestWeight k} := by
  unfold minKInForests; rfl

lemma mem_minKInForests_iff [Finite V] {W : WeightedDigraph V} {k : ℕ} {F : Digraph V} :
    F ∈ W.minKInForests k ↔
      F ∈ W.graph.kInForests k ∧ (W.totalWeight F : EReal) = W.minForestWeight k := by
  rw [minKInForests_def]; rfl

/-- Every forest in `W.minKInForests k` is an entering forest. -/
lemma isInForest_of_mem_minKInForests [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {F : Digraph V} (hF : F ∈ W.minKInForests k) : F.IsInForest := by
  rw [mem_minKInForests_iff, Digraph.mem_kInForests_iff] at hF
  exact hF.1.2.1

/-- Every forest in `W.minKInForests k` has `k` roots. -/
lemma inForestRootCount_of_mem_minKInForests [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {F : Digraph V} (hF : F ∈ W.minKInForests k) : F.inForestRootCount = k := by
  rw [mem_minKInForests_iff, Digraph.mem_kInForests_iff] at hF
  exact hF.1.2.2

/-- When `V` is nonempty, `W.minKInForests 0 = ∅` and `W.minForestWeight 0 = ⊤`. -/
@[simp] lemma minKInForests_zero_eq_empty [Finite V] [Nonempty V] (W : WeightedDigraph V) :
    W.minKInForests 0 = ∅ := by
  ext F
  simp [minKInForests_def]

@[simp] lemma minForestWeight_zero_eq_top [Finite V] [Nonempty V] (W : WeightedDigraph V) :
    W.minForestWeight 0 = ⊤ := by
  have hemp : ¬ (W.kInForestWeightFinset 0).Nonempty := by
    rw [kInForestWeightFinset_nonempty_iff]
    simp
  simp [minForestWeight_def, hemp]

/-- Minimality lower bound: every `F ∈ W.graph.kInForests k` has weight at least
`W.minForestWeight k`. -/
theorem minForestWeight_le_of_mem [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {F : Digraph V} (hF : F ∈ W.graph.kInForests k) :
    W.minForestWeight k ≤ (W.totalWeight F : EReal) := by
  have hne : (W.kInForestWeightFinset k).Nonempty :=
    (W.kInForestWeightFinset_nonempty_iff k).mpr ⟨F, hF⟩
  have hmin_eq :
      W.minForestWeight k = (((W.kInForestWeightFinset k).min' hne : ℝ) : EReal) := by
    rw [minForestWeight_def, dite_eq_left_of_eq_true (eq_true hne)]
  rw [hmin_eq, EReal.coe_le_coe_iff]
  refine Finset.min'_le _ _ ?_
  rw [kInForestWeightFinset_def, Finset.mem_image]
  exact ⟨F, (W.graph.kInForests_finite k).mem_toFinset.mpr hF, rfl⟩

/-- If `F ∈ W.graph.kInForests k` has weight at most that of some `G ∈ W.minKInForests k`, then
`F ∈ W.minKInForests k`. -/
theorem mem_minKInForests_of_le [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {F G : Digraph V} (hF : F ∈ W.graph.kInForests k) (hG : G ∈ W.minKInForests k)
    (hle : W.totalWeight F ≤ W.totalWeight G) :
    F ∈ W.minKInForests k := by
  rw [mem_minKInForests_iff] at hG ⊢
  refine ⟨hF, le_antisymm ?_ (W.minForestWeight_le_of_mem hF)⟩
  rw [← hG.2, EReal.coe_le_coe_iff]
  exact hle

/-- Whenever `W.graph.kInForests k` is nonempty, `W.minKInForests k` is nonempty (attainment of
minimum weight over a finite set). -/
theorem exists_mem_minKInForests_of_nonempty [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (h : (W.graph.kInForests k).Nonempty) : (W.minKInForests k).Nonempty := by
  have hne : (W.kInForestWeightFinset k).Nonempty := (W.kInForestWeightFinset_nonempty_iff k).mpr h
  obtain ⟨F, hF, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem (W.kInForestWeightFinset k) hne)
  refine ⟨F, mem_minKInForests_iff.mpr ⟨(W.graph.kInForests_finite k).mem_toFinset.mp hF, ?_⟩⟩
  have hmin_eq :
      W.minForestWeight k = (((W.kInForestWeightFinset k).min' hne : ℝ) : EReal) := by
    rw [minForestWeight_def, dite_eq_left_of_eq_true (eq_true hne)]
  rw [hmin_eq]
  exact congrArg ((↑) : ℝ → EReal) hmin

/-- Existence of a nearest minimal forest in `W.minKInForests k` minimizing any integer distance
function `dist : Digraph V → ℕ`. -/
theorem exists_nearest_mem_minKInForests [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (h : (W.minKInForests k).Nonempty) (dist : Digraph V → ℕ) :
    ∃ G ∈ W.minKInForests k, ∀ G' ∈ W.minKInForests k, dist G ≤ dist G' := by
  classical
  have _ : Finite (Digraph V) := digraphFinite
  have hfin : (W.minKInForests k).Finite := Set.toFinite _
  let s : Finset (Digraph V) := hfin.toFinset
  have hs : s.Nonempty := hfin.toFinset_nonempty.mpr h
  obtain ⟨G, hGs, hmin⟩ := Finset.exists_min_image s dist hs
  exact ⟨G, hfin.mem_toFinset.mp hGs, fun G' hG' ↦ hmin G' (hfin.mem_toFinset.mpr hG')⟩

/-- **Dual optimality with equal root counts in `D`**: if `F ∈ \tilde{F}^n` and
`G ∈ \tilde{F}^m` have the same number of roots in `D`, and both `P = F.arcReplace G D` and
`Q = G.arcReplace F D` are entering forests, then `P ∈ \tilde{F}^n` and `Q ∈ \tilde{F}^m`. -/
theorem arcReplace_mem_minKInForests_of_eq [Finite V] {W : WeightedDigraph V} {n m : ℕ}
    {F G : Digraph V} (hF : F ∈ W.minKInForests n) (hG : G ∈ W.minKInForests m)
    {D : Set V} (hP : (F.arcReplace G D).IsInForest) (hQ : (G.arcReplace F D).IsInForest)
    (hroots : (F.inForestRoots ∩ D).ncard = (G.inForestRoots ∩ D).ncard) :
    F.arcReplace G D ∈ W.minKInForests n ∧ G.arcReplace F D ∈ W.minKInForests m := by
  have hF' := mem_minKInForests_iff.mp hF
  have hG' := mem_minKInForests_iff.mp hG
  have hFcnt : F.inForestRootCount = n := hF'.1.2.2
  have hGcnt : G.inForestRootCount = m := hG'.1.2.2
  have hPcnt : (F.arcReplace G D).inForestRootCount = n := by
    have h := Digraph.inForestRootCount_arcReplace_add_inter F G D
    omega
  have hQcnt : (G.arcReplace F D).inForestRootCount = m := by
    have h := Digraph.inForestRootCount_arcReplace_add_inter G F D
    omega
  have hPin : F.arcReplace G D ∈ W.graph.kInForests n :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF'.1.1 hG'.1.1 D, hP, hPcnt⟩
  have hQin : G.arcReplace F D ∈ W.graph.kInForests m :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hG'.1.1 hF'.1.1 D, hQ, hQcnt⟩
  have hFP : W.totalWeight F ≤ W.totalWeight (F.arcReplace G D) := by
    have hle := W.minForestWeight_le_of_mem hPin
    rwa [← hF'.2, EReal.coe_le_coe_iff] at hle
  have hGQ : W.totalWeight G ≤ W.totalWeight (G.arcReplace F D) := by
    have hle := W.minForestWeight_le_of_mem hQin
    rwa [← hG'.2, EReal.coe_le_coe_iff] at hle
  have hsum := W.totalWeight_arcReplace_add F G D
  exact ⟨W.mem_minKInForests_of_le hPin hF (by linarith),
    W.mem_minKInForests_of_le hQin hG (by linarith)⟩

/-- **Dual optimality with root count shift `n - m`**: if `F ∈ \tilde{F}^n` and
`G ∈ \tilde{F}^m` with `n = m + l`, `D` contains `l` more roots of `F` than of `G`, and both
`P = F.arcReplace G D` and `Q = G.arcReplace F D` are entering forests, then
`P ∈ \tilde{F}^m` and `Q ∈ \tilde{F}^n`. -/
theorem arcReplace_mem_minKInForests_of_add [Finite V] {W : WeightedDigraph V} {n m l : ℕ}
    (hnm : n = m + l) {F G : Digraph V} (hF : F ∈ W.minKInForests n)
    (hG : G ∈ W.minKInForests m) {D : Set V}
    (hP : (F.arcReplace G D).IsInForest) (hQ : (G.arcReplace F D).IsInForest)
    (hroots : (F.inForestRoots ∩ D).ncard = (G.inForestRoots ∩ D).ncard + l) :
    F.arcReplace G D ∈ W.minKInForests m ∧ G.arcReplace F D ∈ W.minKInForests n := by
  have hF' := mem_minKInForests_iff.mp hF
  have hG' := mem_minKInForests_iff.mp hG
  have hFcnt : F.inForestRootCount = n := hF'.1.2.2
  have hGcnt : G.inForestRootCount = m := hG'.1.2.2
  have hPcnt : (F.arcReplace G D).inForestRootCount = m := by
    have h := Digraph.inForestRootCount_arcReplace_add_inter F G D
    omega
  have hQcnt : (G.arcReplace F D).inForestRootCount = n := by
    have h := Digraph.inForestRootCount_arcReplace_add_inter G F D
    omega
  have hPin : F.arcReplace G D ∈ W.graph.kInForests m :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF'.1.1 hG'.1.1 D, hP, hPcnt⟩
  have hQin : G.arcReplace F D ∈ W.graph.kInForests n :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hG'.1.1 hF'.1.1 D, hQ, hQcnt⟩
  have hGP : W.totalWeight G ≤ W.totalWeight (F.arcReplace G D) := by
    have hle := W.minForestWeight_le_of_mem hPin
    rwa [← hG'.2, EReal.coe_le_coe_iff] at hle
  have hFQ : W.totalWeight F ≤ W.totalWeight (G.arcReplace F D) := by
    have hle := W.minForestWeight_le_of_mem hQin
    rwa [← hF'.2, EReal.coe_le_coe_iff] at hle
  have hsum := W.totalWeight_arcReplace_add F G D
  exact ⟨W.mem_minKInForests_of_le hPin hG (by linarith),
    W.mem_minKInForests_of_le hQin hF (by linarith)⟩

/-- For `k = 1`, every atom of `Digraph.forestAlgebra (W.minKInForests 1)` is `Set.univ`. -/
theorem forestAtoms_one [Finite V] {W : WeightedDigraph V} {E : Set V}
    (hE : E ∈ Digraph.forestAtoms (W.minKInForests 1)) : E = Set.univ := by
  rw [Digraph.forestAtoms_def] at hE
  obtain ⟨u, rfl⟩ := SetAlgebra.mem_setAlgebraAtoms_iff.mp hE
  refine Set.univ_subset_iff.mp fun v _ ↦ ?_
  rw [SetAlgebra.mem_atomThrough_iff]
  rintro S hS
  obtain ⟨G, hG, s, hs, rfl⟩ := Digraph.mem_forestGenerators_iff.mp hS
  have huniv : G.inSubtreeVerts s = Set.univ :=
    Digraph.inSubtreeVerts_eq_univ_of_inForestRootCount_eq_one
      (W.isInForest_of_mem_minKInForests hG) (W.inForestRootCount_of_mem_minKInForests hG) hs
  simp [huniv]

/-- For `k = Nat.card V`, when `W.graph.kInForests (Nat.card V)` is nonempty, every singleton is an
atom of `Digraph.forestAlgebra (W.minKInForests (Nat.card V))`. -/
theorem forestAtom_singleton_of_card [Finite V] {W : WeightedDigraph V}
    (hN : (W.graph.kInForests (Nat.card V)).Nonempty) (v : V) :
    ({v} : Set V) ∈ Digraph.forestAtoms (W.minKInForests (Nat.card V)) := by
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨F0, hF0⟩ := hN
  have hroots : (⊥ : Digraph V).inForestRoots = Set.univ := by
    ext u
    simp
  have hbot : (⊥ : Digraph V) ∈ W.minKInForests (Nat.card V) := by
    obtain ⟨Fmin, hFmin⟩ := W.exists_mem_minKInForests_of_nonempty ⟨F0, hF0⟩
    have hFmin_eq : Fmin = (⊥ : Digraph V) := by
      have harc : Fmin.arcCount + Fmin.inForestRootCount = Fintype.card V :=
        (W.isInForest_of_mem_minKInForests hFmin).arcCount_add_inForestRootCount_eq_card
      rw [Fintype.card_eq_nat_card, W.inForestRootCount_of_mem_minKInForests hFmin] at harc
      have harc0 : Fmin.arcCount = 0 := by omega
      ext a b
      by_contra hab
      have hab' : Fmin.Adj a b := by simpa using hab
      have hpos : 0 < Fmin.arcCount := by
        rw [Digraph.arcCount_def]
        exact (Set.ncard_pos (Set.toFinite Fmin.arcSet)).mpr
          ⟨(a, b), Digraph.mem_arcSet_iff.mpr hab'⟩
      omega
    rwa [← hFmin_eq]
  rw [Digraph.forestAtoms_def, SetAlgebra.mem_setAlgebraAtoms_iff]
  refine ⟨v, ?_⟩
  ext w
  constructor
  · intro hw
    rw [Set.mem_singleton_iff.mp hw]
    exact SetAlgebra.self_mem_atomThrough _ v
  · intro hvw
    have hsub : (⊥ : Digraph V).inSubtreeVerts v = ({v} : Set V) := by
      ext z
      rw [Digraph.mem_inSubtreeVerts_iff, Set.mem_singleton_iff]
      constructor
      · intro hz
        induction hz with
        | refl => rfl
        | tail _ hstep _ => exact False.elim hstep
      · rintro rfl
        exact Relation.ReflTransGen.refl
    have hgen : ({v} : Set V) ∈ Digraph.forestGenerators (W.minKInForests (Nat.card V)) :=
      Digraph.mem_forestGenerators_iff.mpr ⟨⊥, hbot, v, hroots ▸ trivial, hsub.symm⟩
    have hiff := (SetAlgebra.mem_atomThrough_iff.mp hvw) ({v} : Set V) hgen
    exact hiff.mp (Set.mem_singleton v)

lemma setWeight_eq_of_forall_adj_eq [Finite V] (W : WeightedDigraph V)
    {F G : Digraph V} {S : Set V} (h : ∀ u ∈ S, F.Adj u = G.Adj u) :
    W.setWeight F S = W.setWeight G S := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  simp only [setWeight_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ S
  · simp [hu, h u hu]
  · simp [hu]

lemma setWeight_union_of_disjoint [Finite V] (W : WeightedDigraph V) (G : Digraph V)
    {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂) :
    W.setWeight G (S₁ ∪ S₂) = W.setWeight G S₁ + W.setWeight G S₂ := by
  have h := W.setWeight_add_sdiff G (S₁ ∪ S₂) S₁
  have h1 : (S₁ ∪ S₂) ∩ S₁ = S₁ := Set.union_inter_cancel_left
  have h2 : (S₁ ∪ S₂) \ S₁ = S₂ := Set.union_sdiff_cancel_left (Set.disjoint_iff.mp hdisj)
  rwa [h1, h2] at h

lemma setWeight_biUnion_finset [Finite V] (W : WeightedDigraph V) (G : Digraph V)
    {ι : Type*} (s : Finset ι) {f : ι → Set V}
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    W.setWeight G (⋃ i ∈ s, f i) = ∑ i ∈ s, W.setWeight G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s', f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    rw [W.setWeight_union_of_disjoint G hdisj_a,
      ih (hdisj.subset (Finset.subset_insert a s'))]

lemma setWeight_eq_zero_of_subset_inForestRoots [Finite V] (W : WeightedDigraph V)
    {F : Digraph V} {S : Set V} (hS : S ⊆ F.inForestRoots) :
    W.setWeight F S = 0 := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  simp only [setWeight_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u ∈ S
  · have hsink : F.IsSink u := (Digraph.mem_inForestRoots_iff).mp (hS hu)
    simp [hu, Digraph.isSink_iff.mp hsink]
  · simp [hu]

end WeightedDigraph
