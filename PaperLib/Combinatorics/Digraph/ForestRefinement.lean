module

public import PaperLib.Combinatorics.Digraph.WeightedInForest
public import Mathlib.InformationTheory.Hamming

/-!
# Hamming Distance, Component Refinement, and Discrete Convexity for Entering Forests

This module establishes the finite Hamming-distance splitting theory, algebra monotonicity,
and discrete convexity inequalities for minimal `k`-component entering forests:

1. **Hamming distance on spanning digraphs**:
   - `Digraph.hammingDist F G`: number of vertices `u : V` where `F.Adj u ≠ G.Adj u`, bridged to
     Mathlib's `_root_.hammingDist F.Adj G.Adj` (`Digraph.hammingDist_eq_hammingDist_adj`).
   - Symmetry, zero-distance characterization, and strict-decrease lemmas under
     `Digraph.arcReplace`.
2. **Forward refinement theorem and algebra monotonicity**:
   - `WeightedDigraph.exists_minKInForest_refinement`: for any `F ∈ \tilde{F}^m` with
     `(\tilde{F}^{m+1}).Nonempty`, a nearest forest `G ∈ \tilde{F}^{m+1}` agrees with `F` outside a
     single component `G.inSubtreeVerts s₀` (`s₀ ∈ G.inForestRoots \ F.inForestRoots`), so
     `G.inSubtreeVerts s₀ ⊆ F.inSubtreeVerts (F.inForestRoot s₀)` and all other components coincide.
   - `WeightedDigraph.forestAlgebra_succ_le`:
     `\mathfrak{A}_m ⊆ \mathfrak{A}_{m+1}` whenever `\tilde{F}^{m+1}` is nonempty.
   - `WeightedDigraph.forestAlgebra_le_of_le`: monotonicity `\mathfrak{A}_m ⊆ \mathfrak{A}_n` for
     `m ≤ n`.
3. **Discrete convexity inequalities and regime dichotomy**:
   - `WeightedDigraph.IsEqConvexAt`, `WeightedDigraph.IsStrictConvexAt`: extended-real
     equality and strict-inequality convexity conditions at `k`.
   - `WeightedDigraph.exists_two_disjoint_roots_of_add_two`: pigeonhole existence of at least two
     free roots of a `(k + 1)`-component forest disjoint from roots of a `(k - 1)`-component forest.
   - `WeightedDigraph.two_mul_minForestWeight_le_add` and `WeightedDigraph.convexity_ineq`:
     discrete convexity `φ^{k-1} - φ^k ≥ φ^k - φ^{k+1}` for all `1 ≤ k`.

## References

* Vasily Buslov, *When a forest, narrowed to an atom of subset algebra, turns out to be a tree*,
  arXiv:2501.19068 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph

section HammingDistance
variable {V : Type*}

/-- Number of vertices `u` whose outgoing adjacency predicates `F.Adj u` and `G.Adj u` differ. -/
noncomputable def hammingDist [Finite V] (F G : Digraph V) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ := Classical.decEq (V → Prop)
  _root_.hammingDist F.Adj G.Adj

lemma hammingDist_def [Finite V] (F G : Digraph V) :
    F.hammingDist G =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ := Classical.decEq (V → Prop)
       _root_.hammingDist F.Adj G.Adj) := by
  unfold hammingDist; rfl

/-- Identification of `Digraph.hammingDist F G` with `_root_.hammingDist F.Adj G.Adj`. -/
theorem hammingDist_eq_hammingDist_adj (F G : Digraph V) [Fintype V]
    [DecidableEq (V → Prop)] :
    F.hammingDist G = _root_.hammingDist F.Adj G.Adj := by
  rw [hammingDist_def]
  convert rfl

lemma hammingDist_eq_card_filter (F G : Digraph V) [Fintype V]
    [DecidableEq (V → Prop)] :
    F.hammingDist G = (Finset.univ.filter fun u : V ↦ F.Adj u ≠ G.Adj u).card := by
  rw [hammingDist_eq_hammingDist_adj, _root_.hammingDist]

@[simp] lemma hammingDist_self [Finite V] (F : Digraph V) : F.hammingDist F = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ := Classical.decEq (V → Prop)
  rw [hammingDist_eq_hammingDist_adj, _root_.hammingDist_self]

lemma hammingDist_comm [Finite V] (F G : Digraph V) :
    F.hammingDist G = G.hammingDist F := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ := Classical.decEq (V → Prop)
  rw [hammingDist_eq_hammingDist_adj, hammingDist_eq_hammingDist_adj, _root_.hammingDist_comm]

lemma hammingDist_lt_of_eq_on [Finite V] {F G₁ G₂ : Digraph V}
    (hle : ∀ u, F.Adj u ≠ G₁.Adj u → F.Adj u ≠ G₂.Adj u)
    {u₀ : V} (h₁ : F.Adj u₀ = G₁.Adj u₀) (h₂ : F.Adj u₀ ≠ G₂.Adj u₀) :
    F.hammingDist G₁ < F.hammingDist G₂ := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ := Classical.decEq (V → Prop)
  rw [hammingDist_eq_card_filter, hammingDist_eq_card_filter]
  refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hle u hu
  · have hu₀ := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, h₂⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
    exact hu₀ h₁

end HammingDistance

end Digraph

namespace WeightedDigraph
variable {V : Type*}

/-- Extended-real equality convexity condition `φ^{k-1} - φ^k = φ^k - φ^{k+1}` at `k`. -/
def IsEqConvexAt [Finite V] (W : WeightedDigraph V) (k : ℕ) : Prop :=
  W.minForestWeight (k - 1) - W.minForestWeight k =
    W.minForestWeight k - W.minForestWeight (k + 1)

lemma isEqConvexAt_def [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    W.IsEqConvexAt k =
      (W.minForestWeight (k - 1) - W.minForestWeight k =
        W.minForestWeight k - W.minForestWeight (k + 1)) := by
  unfold IsEqConvexAt; rfl

/-- Extended-real strict convexity condition `φ^{k-1} - φ^k > φ^k - φ^{k+1}` at `k`. -/
def IsStrictConvexAt [Finite V] (W : WeightedDigraph V) (k : ℕ) : Prop :=
  W.minForestWeight (k - 1) - W.minForestWeight k >
    W.minForestWeight k - W.minForestWeight (k + 1)

lemma isStrictConvexAt_def [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    W.IsStrictConvexAt k =
      (W.minForestWeight (k - 1) - W.minForestWeight k >
        W.minForestWeight k - W.minForestWeight (k + 1)) := by
  unfold IsStrictConvexAt; rfl

lemma minForestWeight_ne_bot [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    W.minForestWeight k ≠ ⊥ := by
  by_cases h : (W.kInForestWeightFinset k).Nonempty
  · rw [W.minForestWeight_def, dite_eq_left_of_eq_true (eq_true h)]
    exact EReal.coe_ne_bot _
  · rw [W.minForestWeight_def, dite_eq_right_of_eq_false (eq_false h)]
    exact top_ne_bot

lemma minForestWeight_eq_top_of_empty [Finite V] (W : WeightedDigraph V) {k : ℕ}
    (hemp : W.minKInForests k = ∅) : W.minForestWeight k = ⊤ := by
  have hk_emp : ¬ (W.graph.kInForests k).Nonempty := fun h ↦ by
    obtain ⟨G, hG⟩ := W.exists_mem_minKInForests_of_nonempty h
    rw [hemp] at hG
    exact hG
  have hfin_emp : ¬ (W.kInForestWeightFinset k).Nonempty :=
    mt (W.kInForestWeightFinset_nonempty_iff k).mp hk_emp
  rw [W.minForestWeight_def, dite_eq_right_of_eq_false (eq_false hfin_emp)]

lemma nonempty_minKInForests_of_minForestWeight_ne_top [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hne : W.minForestWeight k ≠ ⊤) : (W.minKInForests k).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hne (W.minForestWeight_eq_top_of_empty hemp)

/-- Strict convexity `IsStrictConvexAt W k` forces `(W.minKInForests k).Nonempty`. -/
lemma nonempty_minKInForests_of_isStrictConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) : (W.minKInForests k).Nonempty := by
  apply W.nonempty_minKInForests_of_minForestWeight_ne_top
  intro htop
  rw [isStrictConvexAt_def, htop] at hstrict
  rcases eq_or_ne (W.minForestWeight (k - 1)) ⊤ with h1 | h1
  · rw [h1] at hstrict
    simp at hstrict
  · obtain ⟨G, hG⟩ := W.nonempty_minKInForests_of_minForestWeight_ne_top h1
    rw [← (W.mem_minKInForests_iff.mp hG).2] at hstrict
    simp at hstrict

/-- On nonempty finite vertex sets, `IsStrictConvexAt W k` forces `1 ≤ k` and `k ≤ Nat.card V`. -/
lemma one_le_and_le_card_of_isStrictConvexAt [Finite V] [Nonempty V] {W : WeightedDigraph V}
    {k : ℕ} (hstrict : W.IsStrictConvexAt k) : 1 ≤ k ∧ k ≤ Nat.card V := by
  obtain ⟨G, hG⟩ := W.nonempty_minKInForests_of_isStrictConvexAt hstrict
  refine ⟨?_, ?_⟩
  · by_contra hlt
    obtain rfl : k = 0 := by omega
    rw [W.minKInForests_zero_eq_empty] at hG
    exact hG
  · rw [← W.inForestRootCount_of_mem_minKInForests hG]
    exact Digraph.inForestRootCount_le_card G

/-- Equality convexity `IsEqConvexAt W k` together with `(W.minKInForests k).Nonempty` forces
both `W.minKInForests (k - 1)` and `W.minKInForests (k + 1)` to be nonempty. -/
lemma nonempty_pred_and_succ_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hk : (W.minKInForests k).Nonempty) (heq : W.IsEqConvexAt k) :
    (W.minKInForests (k - 1)).Nonempty ∧ (W.minKInForests (k + 1)).Nonempty := by
  obtain ⟨G, hG⟩ := hk
  rw [isEqConvexAt_def, ← (W.mem_minKInForests_iff.mp hG).2] at heq
  have hk1 : (W.minKInForests (k + 1)).Nonempty := by
    apply W.nonempty_minKInForests_of_minForestWeight_ne_top
    intro htop
    rw [htop] at heq
    rcases eq_or_ne (W.minForestWeight (k - 1)) ⊤ with h1 | h1
    · rw [h1] at heq
      simp at heq
    · obtain ⟨F, hF⟩ := W.nonempty_minKInForests_of_minForestWeight_ne_top h1
      rw [← (W.mem_minKInForests_iff.mp hF).2, ← EReal.coe_sub] at heq
      exact absurd heq (EReal.coe_ne_bot _)
  obtain ⟨H, hH⟩ := hk1
  rw [← (W.mem_minKInForests_iff.mp hH).2] at heq
  have hk0 : (W.minKInForests (k - 1)).Nonempty := by
    apply W.nonempty_minKInForests_of_minForestWeight_ne_top
    intro htop
    rw [htop, ← EReal.coe_sub] at heq
    exact absurd heq.symm (EReal.coe_ne_top _)
  exact ⟨hk0, ⟨H, hH⟩⟩

lemma weight_add_eq_two_mul_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (heq : W.IsEqConvexAt k) {F G H : Digraph V}
    (hF : F ∈ W.minKInForests (k - 1)) (hG : G ∈ W.minKInForests k)
    (hH : H ∈ W.minKInForests (k + 1)) :
    W.totalWeight F + W.totalWeight H = 2 * W.totalWeight G := by
  have h1 : W.minForestWeight (k - 1) = (W.totalWeight F : EReal) :=
    (W.mem_minKInForests_iff.mp hF).2.symm
  have h2 : W.minForestWeight k = (W.totalWeight G : EReal) :=
    (W.mem_minKInForests_iff.mp hG).2.symm
  have h3 : W.minForestWeight (k + 1) = (W.totalWeight H : EReal) :=
    (W.mem_minKInForests_iff.mp hH).2.symm
  rw [isEqConvexAt_def, h1, h2, h3] at heq
  norm_cast at heq
  linarith

lemma two_mul_lt_weight_add_of_isStrictConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F G H : Digraph V}
    (hF : F ∈ W.minKInForests (k - 1)) (hG : G ∈ W.minKInForests k)
    (hH : H ∈ W.minKInForests (k + 1)) :
    2 * W.totalWeight G < W.totalWeight F + W.totalWeight H := by
  have h1 : W.minForestWeight (k - 1) = (W.totalWeight F : EReal) :=
    (W.mem_minKInForests_iff.mp hF).2.symm
  have h2 : W.minForestWeight k = (W.totalWeight G : EReal) :=
    (W.mem_minKInForests_iff.mp hG).2.symm
  have h3 : W.minForestWeight (k + 1) = (W.totalWeight H : EReal) :=
    (W.mem_minKInForests_iff.mp hH).2.symm
  rw [isStrictConvexAt_def, h1, h2, h3] at hstrict
  norm_cast at hstrict
  linarith

/-- If `s₀ ∈ G.inForestRoots` and `Disjoint (G.inSubtreeVerts s₀) F.inForestRoots`, then
`(G.inForestRoots ∩ G.inSubtreeVerts s₀).ncard = 1` and
`(F.inForestRoots ∩ G.inSubtreeVerts s₀).ncard = 0`. -/
lemma roots_inter_component_of_disjoint [Finite V] {F G : Digraph V} (hG : G.IsInForest)
    {s₀ : V} (hs₀ : s₀ ∈ G.inForestRoots)
    (hdisj : Disjoint (G.inSubtreeVerts s₀) F.inForestRoots) :
    (G.inForestRoots ∩ G.inSubtreeVerts s₀).ncard = 1 ∧
      (F.inForestRoots ∩ G.inSubtreeVerts s₀).ncard = 0 := by
  have hGint : G.inForestRoots ∩ G.inSubtreeVerts s₀ = {s₀} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxG, hxs⟩
      by_contra hne
      exact Set.disjoint_left.mp
        (Digraph.IsInForest.pairwiseDisjoint_inSubtreeVerts hG hxG hs₀ hne)
        (Digraph.self_mem_inSubtreeVerts G x) hxs
    · rintro rfl
      exact ⟨hs₀, Digraph.self_mem_inSubtreeVerts G _⟩
  have hFint : F.inForestRoots ∩ G.inSubtreeVerts s₀ = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxF hxs
    exact Set.disjoint_left.mp hdisj hxs hxF
  rw [hGint, hFint, Set.ncard_singleton, Set.ncard_empty]
  exact ⟨rfl, rfl⟩

/-- If `F` has `k - 1` roots and `H` has `k + 1` roots (`k ≥ 1`), then `H` has at least two
distinct roots whose `H`-components are disjoint from `F.inForestRoots`. -/
lemma exists_two_disjoint_roots_of_add_two [Finite V] {F H : Digraph V}
    (hH : H.IsInForest) {k : ℕ} (hk : 1 ≤ k)
    (hFcnt : F.inForestRootCount = k - 1) (hHcnt : H.inForestRootCount = k + 1) :
    ∃ s₁ ∈ H.inForestRoots, ∃ s₂ ∈ H.inForestRoots, s₁ ≠ s₂ ∧
      Disjoint (H.inSubtreeVerts s₁) F.inForestRoots ∧
      Disjoint (H.inSubtreeVerts s₂) F.inForestRoots := by
  classical
  let hit : Set V := {s ∈ H.inForestRoots | ¬ Disjoint (H.inSubtreeVerts s) F.inForestRoots}
  let free : Set V := H.inForestRoots \ hit
  have hhit_sub : hit ⊆ H.inForestRoots := fun _ hs ↦ hs.1
  have hhit_img : hit ⊆ (fun r ↦ H.inForestRoot r) '' F.inForestRoots := by
    intro s ⟨hs, hndisj⟩
    obtain ⟨r, hrs, hrF⟩ := Set.not_disjoint_iff.mp hndisj
    exact ⟨r, hrF, (hH.mem_inSubtreeVerts_iff_inForestRoot_eq hs r).mp hrs⟩
  have hhit_le : hit.ncard ≤ k - 1 := by
    have h1 : hit.ncard ≤ ((fun r ↦ H.inForestRoot r) '' F.inForestRoots).ncard :=
      Set.ncard_le_ncard hhit_img (Set.toFinite _)
    have h2 : ((fun r ↦ H.inForestRoot r) '' F.inForestRoots).ncard ≤ F.inForestRoots.ncard :=
      Set.ncard_image_le (Set.toFinite _)
    rw [← Digraph.inForestRootCount_def, hFcnt] at h2
    exact h1.trans h2
  have hfree_card : free.ncard = H.inForestRoots.ncard - hit.ncard :=
    Set.ncard_sdiff hhit_sub (Set.toFinite _)
  have hH_eq : H.inForestRoots.ncard = k + 1 := by
    rw [← Digraph.inForestRootCount_def, hHcnt]
  have hfree_ge : 2 ≤ free.ncard := by omega
  have hfree_ne : free.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨s₁, hs₁⟩ := hfree_ne
  have hdiff_pos : 0 < (free \ {s₁}).ncard := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hs₁) (Set.toFinite _), Set.ncard_singleton]
    omega
  obtain ⟨s₂, hs₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff_pos
  have hne : s₁ ≠ s₂ := fun h ↦ hs₂.2 (Set.mem_singleton_iff.mpr h.symm)
  have hdisj₁ : Disjoint (H.inSubtreeVerts s₁) F.inForestRoots := by
    by_contra h
    exact hs₁.2 ⟨hs₁.1, h⟩
  have hdisj₂ : Disjoint (H.inSubtreeVerts s₂) F.inForestRoots := by
    by_contra h
    exact hs₂.1.2 ⟨hs₂.1.1, h⟩
  exact ⟨s₁, hs₁.1, s₂, hs₂.1.1, hne, hdisj₁, hdisj₂⟩

/-- **Discrete convexity (additive form)**: for all `k ≥ 1`,
`2 * φ^k ≤ φ^{k-1} + φ^{k+1}` in `EReal`. -/
theorem two_mul_minForestWeight_le_add [Finite V] (W : WeightedDigraph V) {k : ℕ} (hk : 1 ≤ k) :
    2 * W.minForestWeight k ≤ W.minForestWeight (k - 1) + W.minForestWeight (k + 1) := by
  by_cases h0 : (W.minKInForests (k - 1)).Nonempty
  · by_cases h2 : (W.minKInForests (k + 1)).Nonempty
    · obtain ⟨F, hF⟩ := h0
      obtain ⟨H, hH⟩ := h2
      have hF' := W.mem_minKInForests_iff.mp hF
      have hH' := W.mem_minKInForests_iff.mp hH
      have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
      have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
      obtain ⟨s₁, hs₁, _, _, _, hdisj₁, _⟩ := exists_two_disjoint_roots_of_add_two hH_in hk
        (W.inForestRootCount_of_mem_minKInForests hF)
        (W.inForestRootCount_of_mem_minKInForests hH)
      let D := H.inSubtreeVerts s₁
      obtain ⟨hHP, hFH⟩ := hH_in.arcReplace_of_component hF_in hs₁
      obtain ⟨hHcnt_D, hFcnt_D⟩ := roots_inter_component_of_disjoint hH_in hs₁ hdisj₁
      change (H.inForestRoots ∩ D).ncard = 1 at hHcnt_D
      change (F.inForestRoots ∩ D).ncard = 0 at hFcnt_D
      have hPcnt : (H.arcReplace F D).inForestRootCount = k := by
        have h := Digraph.inForestRootCount_arcReplace_add_inter H F D
        have hHcnt : H.inForestRootCount = k + 1 := W.inForestRootCount_of_mem_minKInForests hH
        omega
      have hQcnt : (F.arcReplace H D).inForestRootCount = k := by
        have h := Digraph.inForestRootCount_arcReplace_add_inter F H D
        have hFcnt : F.inForestRootCount = k - 1 := W.inForestRootCount_of_mem_minKInForests hF
        omega
      have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp hF'.1).1
      have hH_le : H ≤ W.graph := (Digraph.mem_kInForests_iff.mp hH'.1).1
      have hPin : H.arcReplace F D ∈ W.graph.kInForests k :=
        Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hH_le hF_le D, hHP, hPcnt⟩
      have hQin : F.arcReplace H D ∈ W.graph.kInForests k :=
        Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF_le hH_le D, hFH, hQcnt⟩
      obtain ⟨G, hG⟩ := W.exists_mem_minKInForests_of_nonempty ⟨_, hPin⟩
      have hG' := W.mem_minKInForests_iff.mp hG
      have hGP : W.totalWeight G ≤ W.totalWeight (H.arcReplace F D) := by
        have hle := W.minForestWeight_le_of_mem hPin
        rwa [← hG'.2, EReal.coe_le_coe_iff] at hle
      have hGQ : W.totalWeight G ≤ W.totalWeight (F.arcReplace H D) := by
        have hle := W.minForestWeight_le_of_mem hQin
        rwa [← hG'.2, EReal.coe_le_coe_iff] at hle
      have hsum := W.totalWeight_arcReplace_add H F D
      have hle_real : 2 * W.totalWeight G ≤ W.totalWeight F + W.totalWeight H := by linarith
      have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
      rw [← hF'.2, ← hG'.2, ← hH'.2, h2, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hle_real
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      rw [W.minForestWeight_eq_top_of_empty h2,
        EReal.add_top_of_ne_bot (W.minForestWeight_ne_bot (k - 1))]
      exact le_top
  · rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [W.minForestWeight_eq_top_of_empty h0,
      EReal.top_add_of_ne_bot (W.minForestWeight_ne_bot (k + 1))]
    exact le_top

/-- **Discrete convexity inequality**: whenever `1 ≤ k` and `(W.minKInForests k).Nonempty`,
`φ^{k-1} - φ^k ≥ φ^k - φ^{k+1}` in `EReal`. -/
theorem convexity_ineq [Finite V] (W : WeightedDigraph V) {k : ℕ} (hk : 1 ≤ k)
    (hne : (W.minKInForests k).Nonempty) :
    W.minForestWeight k - W.minForestWeight (k + 1) ≤
      W.minForestWeight (k - 1) - W.minForestWeight k := by
  obtain ⟨G, hG⟩ := hne
  have hG' := W.mem_minKInForests_iff.mp hG
  by_cases h0 : (W.minKInForests (k - 1)).Nonempty
  · by_cases h2 : (W.minKInForests (k + 1)).Nonempty
    · obtain ⟨F, hF⟩ := h0
      obtain ⟨H, hH⟩ := h2
      have hF' := W.mem_minKInForests_iff.mp hF
      have hH' := W.mem_minKInForests_iff.mp hH
      have hadd := W.two_mul_minForestWeight_le_add hk
      have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
      rw [← hF'.2, ← hG'.2, ← hH'.2, h2, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hadd
      rw [← hF'.2, ← hG'.2, ← hH'.2, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      rw [W.minForestWeight_eq_top_of_empty h2, ← hG'.2]
      simp
  · rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [W.minForestWeight_eq_top_of_empty h0, ← hG'.2]
    simp

/-- For any `k ≥ 1` with `(W.minKInForests k).Nonempty`, either `W.IsEqConvexAt k` or
`W.IsStrictConvexAt k`. -/
lemma eqConvex_or_strictConvex_of_nonempty [Finite V] (W : WeightedDigraph V) {k : ℕ}
    (hk : 1 ≤ k) (hne : (W.minKInForests k).Nonempty) :
    W.IsEqConvexAt k ∨ W.IsStrictConvexAt k := by
  rw [isEqConvexAt_def, isStrictConvexAt_def, eq_comm]
  exact lt_or_eq_of_le (W.convexity_ineq hk hne) |>.symm

/-- **Forward Tree-Splitting Refinement Theorem**: for any `F ∈ W.minKInForests m` such that
`(W.minKInForests (m + 1)).Nonempty`, let `G ∈ W.minKInForests (m + 1)` minimize
`F.hammingDist G`. Then there exists a unique new root `s₀ ∈ G.inForestRoots \ F.inForestRoots`
with parent root `r₀ := F.inForestRoot s₀ ∈ F.inForestRoots` such that:
1. For all `u ∉ G.inSubtreeVerts s₀`, `G.Adj u = F.Adj u`.
2. `G.inSubtreeVerts s₀ ⊆ F.inSubtreeVerts r₀`.
3. Every component `F.inSubtreeVerts r` of `F` equals `G.inSubtreeVerts r` (when `r ≠ r₀`) or
   `G.inSubtreeVerts r₀ ∪ G.inSubtreeVerts s₀` (when `r = r₀`). -/
theorem exists_minKInForest_refinement [Finite V] {W : WeightedDigraph V} {m : ℕ}
    {F : Digraph V} (hF : F ∈ W.minKInForests m)
    (hm1 : (W.minKInForests (m + 1)).Nonempty) :
    ∃ G ∈ W.minKInForests (m + 1), ∃ s₀ ∈ G.inForestRoots,
      s₀ ∉ F.inForestRoots ∧
      F.inForestRoots ⊆ G.inForestRoots ∧
      (∀ u, u ∉ G.inSubtreeVerts s₀ → G.Adj u = F.Adj u) ∧
      (let r₀ := F.inForestRoot s₀;
        r₀ ∈ F.inForestRoots ∧
        F.inSubtreeVerts r₀ = G.inSubtreeVerts r₀ ∪ G.inSubtreeVerts s₀ ∧
        Disjoint (G.inSubtreeVerts r₀) (G.inSubtreeVerts s₀) ∧
        ∀ r ∈ F.inForestRoots, r ≠ r₀ → G.inSubtreeVerts r = F.inSubtreeVerts r) := by
  have hF_in : Digraph.IsInForest F := W.isInForest_of_mem_minKInForests hF
  obtain ⟨G, hG, hmin⟩ :=
    W.exists_nearest_mem_minKInForests hm1 (fun G' ↦ F.hammingDist G')
  have hG_in : Digraph.IsInForest G := W.isInForest_of_mem_minKInForests hG
  have hlt : F.inForestRootCount < G.inForestRootCount := by
    rw [W.inForestRootCount_of_mem_minKInForests hF, W.inForestRootCount_of_mem_minKInForests hG]
    exact Nat.lt_succ_self m
  have hex_disj : ∃ s₀ ∈ G.inForestRoots, Disjoint (G.inSubtreeVerts s₀) F.inForestRoots := by
    by_contra hall
    push Not at hall
    have hcard_le : G.inForestRootCount ≤ F.inForestRootCount := by
      have hsub : G.inForestRoots ⊆ (fun r ↦ G.inForestRoot r) '' F.inForestRoots := by
        intro s hs
        obtain ⟨r, hrs, hrF⟩ := Set.not_disjoint_iff.mp (hall s hs)
        exact ⟨r, hrF,
          (Digraph.IsInForest.mem_inSubtreeVerts_iff_inForestRoot_eq hG_in hs r).mp hrs⟩
      rw [Digraph.inForestRootCount_def, Digraph.inForestRootCount_def]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    omega
  obtain ⟨s₀, hs₀, hdisj⟩ := hex_disj
  let D := G.inSubtreeVerts s₀
  obtain ⟨hGP, hFG⟩ := Digraph.IsInForest.arcReplace_of_component hG_in hF_in hs₀
  obtain ⟨hGcnt_D, hFcnt_D⟩ := roots_inter_component_of_disjoint hG_in hs₀ hdisj
  have hFG_min : F.arcReplace G D ∈ W.minKInForests (m + 1) := by
    obtain ⟨_, hQmin⟩ := W.arcReplace_mem_minKInForests_of_add rfl hG hF hGP hFG (by omega)
    exact hQmin
  have houtside : ∀ u, u ∉ D → G.Adj u = F.Adj u := by
    intro u huD
    symm
    by_contra hneq
    have hlt_dist : F.hammingDist (F.arcReplace G D) < F.hammingDist G := by
      refine Digraph.hammingDist_lt_of_eq_on (fun v hv ↦ ?_)
        (Digraph.adj_arcReplace_eq_of_not_mem huD).symm hneq
      by_cases hvD : v ∈ D
      · rwa [Digraph.adj_arcReplace_eq_of_mem hvD] at hv
      · rw [Digraph.adj_arcReplace_eq_of_not_mem hvD] at hv
        exact (hv rfl).elim
    have hle_dist := hmin (F.arcReplace G D) hFG_min
    omega
  let r₀ := F.inForestRoot s₀
  have hr₀ : r₀ ∈ F.inForestRoots :=
    Digraph.mem_inForestRoots_iff.mpr (Digraph.IsInForest.inForestRoot_isSink hF_in s₀)
  have hs₀r₀ : s₀ ∈ F.inSubtreeVerts r₀ :=
    Digraph.mem_inSubtreeVerts_iff.mpr (Digraph.IsInForest.reflTransGen_inForestRoot hF_in s₀)
  have hD_sub : D ⊆ F.inSubtreeVerts r₀ := by
    by_contra hnot
    obtain ⟨x, hxD, hxFr₀⟩ := Set.not_subset.mp hnot
    let D₁ := D \ F.inSubtreeVerts r₀
    obtain ⟨hP_in, hQ_in⟩ :=
      Digraph.IsInForest.arcReplace_of_sdiff_components hG_in hF_in hs₀ hr₀
    have hs₀D₁ : s₀ ∉ D₁ := fun h ↦ h.2 hs₀r₀
    have hG_D₁ : (G.inForestRoots ∩ D₁).ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      ext q
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hqG ⟨hqD, hqFr₀⟩
      have hne : q ≠ s₀ := fun h ↦ hs₀D₁ ⟨h ▸ hqD, h ▸ hqFr₀⟩
      exact Set.disjoint_left.mp
        (Digraph.IsInForest.pairwiseDisjoint_inSubtreeVerts hG_in hqG hs₀ hne)
        (Digraph.self_mem_inSubtreeVerts G q) hqD
    have hF_D₁ : (F.inForestRoots ∩ D₁).ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      ext q
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hqF ⟨hqD, _⟩
      exact Set.disjoint_left.mp hdisj hqD hqF
    let P := G.arcReplace F D₁
    obtain ⟨hP_min, _⟩ :=
      W.arcReplace_mem_minKInForests_of_eq hG hF hP_in hQ_in (hG_D₁.trans hF_D₁.symm)
    obtain ⟨u₀, hu₀D₁, v₀, hv₀D₁, hu₀v₀G⟩ :=
      Digraph.exists_exit_arc_of_mem_inSubtreeVerts (D := D₁)
        (Digraph.mem_inSubtreeVerts_iff.mp hxD) ⟨hxD, hxFr₀⟩ hs₀D₁
    have hv₀D : v₀ ∈ D :=
      Digraph.IsInForest.mem_inSubtreeVerts_of_root_of_adj hG_in hs₀ hu₀v₀G hu₀D₁.1
    have hv₀Fr₀ : v₀ ∈ F.inSubtreeVerts r₀ := of_not_not fun h ↦ hv₀D₁ ⟨hv₀D, h⟩
    have hu₀_neq : F.Adj u₀ ≠ G.Adj u₀ := by
      intro heq
      have hu₀v₀F : F.Adj u₀ v₀ := heq ▸ hu₀v₀G
      exact hu₀D₁.2 (Digraph.mem_inSubtreeVerts_of_adj hu₀v₀F hv₀Fr₀)
    have hlt_dist : F.hammingDist P < F.hammingDist G := by
      refine Digraph.hammingDist_lt_of_eq_on (fun u hu ↦ ?_)
        (Digraph.adj_arcReplace_eq_of_mem hu₀D₁).symm hu₀_neq
      by_cases huD₁ : u ∈ D₁
      · change F.Adj u ≠ (G.arcReplace F D₁).Adj u at hu
        rw [Digraph.adj_arcReplace_eq_of_mem huD₁] at hu
        exact (hu rfl).elim
      · change F.Adj u ≠ (G.arcReplace F D₁).Adj u at hu
        rwa [Digraph.adj_arcReplace_eq_of_not_mem huD₁] at hu
    have hle_dist := hmin P hP_min
    omega
  have hs₀F : s₀ ∉ F.inForestRoots := fun hs₀F ↦
    Set.disjoint_left.mp hdisj (Digraph.self_mem_inSubtreeVerts G s₀) hs₀F
  have hroots_sub : F.inForestRoots ⊆ G.inForestRoots := by
    intro r hrF
    rw [Digraph.mem_inForestRoots_iff, Digraph.isSink_iff]
    intro w hw
    have hrD : r ∉ D := fun h ↦ Set.disjoint_left.mp hdisj h hrF
    exact (Digraph.mem_inForestRoots_iff.mp hrF) w (houtside r hrD ▸ hw)
  have hr₀D : r₀ ∉ D := fun h ↦ Set.disjoint_left.mp hdisj h hr₀
  have hr₀G_root : r₀ ∈ G.inForestRoots := hroots_sub hr₀
  have hr₀_eq : F.inSubtreeVerts r₀ = G.inSubtreeVerts r₀ ∪ D := by
    ext x
    simp only [Set.mem_union, Digraph.mem_inSubtreeVerts_iff]
    constructor
    · intro hxr₀
      by_cases hxD : x ∈ D
      · exact .inr hxD
      · left
        induction hxr₀ using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head a b hab _ ih =>
          have haD : a ∉ D := fun ha ↦ hxD ha
          by_cases hbD : b ∈ D
          · exfalso
            have habG : G.Adj a b := houtside a haD ▸ hab
            exact haD (Digraph.mem_inSubtreeVerts_of_adj habG hbD)
          · exact Relation.ReflTransGen.head (houtside a haD ▸ hab) (ih hbD)
    · rintro (hxr₀ | hxD)
      · induction hxr₀ using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head a b hab _ ih =>
          by_cases haD : a ∈ D
          · exact Digraph.mem_inSubtreeVerts_iff.mp (hD_sub haD)
          · exact Relation.ReflTransGen.head (houtside a haD ▸ hab) ih
      · exact Digraph.mem_inSubtreeVerts_iff.mp (hD_sub hxD)
  have hdisj_r₀D : Disjoint (G.inSubtreeVerts r₀) D :=
    Digraph.IsInForest.pairwiseDisjoint_inSubtreeVerts hG_in hr₀G_root hs₀
      (fun h ↦ hr₀D (h ▸ Digraph.self_mem_inSubtreeVerts G s₀))
  have hother : ∀ r ∈ F.inForestRoots, r ≠ r₀ → G.inSubtreeVerts r = F.inSubtreeVerts r := by
    intro r hrF hne
    have hdisj_Fr : Disjoint (F.inSubtreeVerts r₀) (F.inSubtreeVerts r) :=
      Digraph.IsInForest.pairwiseDisjoint_inSubtreeVerts hF_in hr₀ hrF hne.symm
    have hdisj_Dr : Disjoint D (F.inSubtreeVerts r) :=
      Disjoint.mono_left hD_sub hdisj_Fr
    ext x
    simp only [Digraph.mem_inSubtreeVerts_iff]
    constructor
    · intro hxr
      have hreach_F : ∀ z : V, Relation.ReflTransGen G.Adj z r → z ∈ F.inSubtreeVerts r := by
        intro z hzr
        induction hzr using Relation.ReflTransGen.head_induction_on with
        | refl => exact Digraph.self_mem_inSubtreeVerts F r
        | @head a b hab _ ih =>
          by_cases haD : a ∈ D
          · exact absurd
              (Digraph.IsInForest.mem_inSubtreeVerts_of_root_of_adj hG_in hs₀ hab haD)
              (Set.disjoint_left.mp hdisj_Dr · ih)
          · exact Digraph.mem_inSubtreeVerts_of_adj (houtside a haD ▸ hab) ih
      exact Digraph.mem_inSubtreeVerts_iff.mp (hreach_F x hxr)
    · intro hxr
      induction hxr using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hab hbr ih =>
        have haD : a ∉ D := fun ha ↦
          Set.disjoint_left.mp hdisj_Dr ha
            (Digraph.mem_inSubtreeVerts_iff.mpr (Relation.ReflTransGen.head hab hbr))
        exact Relation.ReflTransGen.head (houtside a haD ▸ hab) ih
  exact ⟨G, hG, s₀, hs₀, hs₀F, hroots_sub, houtside, hr₀, hr₀_eq, hdisj_r₀D, hother⟩

/-- **Monotonicity of minimal forest algebras (`A_m ⊆ A_{m+1}`)**: whenever
`(W.minKInForests (m + 1)).Nonempty`, every generator of `Digraph.forestAlgebra (W.minKInForests m)`
belongs to `Digraph.forestAlgebra (W.minKInForests (m + 1))`, so
`Digraph.forestAlgebra (W.minKInForests m) ⊆ Digraph.forestAlgebra (W.minKInForests (m + 1))`. -/
theorem forestAlgebra_succ_le [Finite V] {W : WeightedDigraph V} {m : ℕ}
    (hm1 : (W.minKInForests (m + 1)).Nonempty) :
    Digraph.forestAlgebra (W.minKInForests m) ⊆
      Digraph.forestAlgebra (W.minKInForests (m + 1)) := by
  rw [Digraph.forestAlgebra_def, Digraph.forestAlgebra_def,
    ← SetAlgebra.generateSetAlgebra_eq (Digraph.forestGenerators (W.minKInForests m)),
    ← SetAlgebra.generateSetAlgebra_eq (Digraph.forestGenerators (W.minKInForests (m + 1)))]
  refine (MeasureTheory.isSetAlgebra_generateSetAlgebra).generateSetAlgebra_subset ?_
  rw [SetAlgebra.generateSetAlgebra_eq]
  rintro S hS
  obtain ⟨F, hF, r, hr, rfl⟩ := Digraph.mem_forestGenerators_iff.mp hS
  obtain ⟨G, hG, s₀, hs₀, _, hroots_sub, _, hr₀, hr₀_eq, _, hother⟩ :=
    W.exists_minKInForest_refinement hF hm1
  let r₀ := F.inForestRoot s₀
  change r₀ ∈ F.inForestRoots at hr₀
  change F.inSubtreeVerts r₀ = G.inSubtreeVerts r₀ ∪ G.inSubtreeVerts s₀ at hr₀_eq
  change ∀ r ∈ F.inForestRoots, r ≠ r₀ → G.inSubtreeVerts r = F.inSubtreeVerts r at hother
  by_cases hrr₀ : r = r₀
  · rw [hrr₀, hr₀_eq]
    exact (SetAlgebra.isSetAlgebra _).union_mem
      (SetAlgebra.subset_setAlgebra _
        (Digraph.mem_forestGenerators_iff.mpr ⟨G, hG, r₀, hroots_sub (hrr₀ ▸ hr), rfl⟩))
      (SetAlgebra.subset_setAlgebra _
        (Digraph.mem_forestGenerators_iff.mpr ⟨G, hG, s₀, hs₀, rfl⟩))
  · rw [← hother r hr hrr₀]
    exact SetAlgebra.subset_setAlgebra _
      (Digraph.mem_forestGenerators_iff.mpr ⟨G, hG, r, hroots_sub hr, rfl⟩)

/-- For any `k` with `(G.kInForests k).Nonempty` and `k < Nat.card V`, deleting a single arc
produces a forest in `G.kInForests (k + 1)`. -/
theorem exists_mem_kInForests_succ [Finite V] {G : Digraph V} {k : ℕ}
    (hk : (G.kInForests k).Nonempty) (hlt : k < Nat.card V) :
    (G.kInForests (k + 1)).Nonempty := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨F, hF⟩ := hk
  obtain ⟨hFG, hF_in, hFcnt⟩ := Digraph.mem_kInForests_iff.mp hF
  have harc : F.arcCount + F.inForestRootCount = Fintype.card V :=
    hF_in.arcCount_add_inForestRootCount_eq_card
  rw [Fintype.card_eq_nat_card, hFcnt] at harc
  have harc_pos : 0 < F.arcCount := by omega
  let s : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ F.Adj p.1 p.2
  have hs_eq : s.card = F.arcCount := by
    have hmem : ∀ p : V × V, p ∈ s ↔ p ∈ F.arcSet := by
      intro p
      simp [s, Digraph.mem_arcSet_iff]
    rw [Digraph.arcCount_def, ← Set.ncard_coe_finset s, Set.ext hmem]
  have hs_pos : 0 < s.card := by omega
  obtain ⟨⟨u₀, v₀⟩, he⟩ := Finset.card_pos.mp hs_pos
  have hu₀v₀ : F.Adj u₀ v₀ := (Finset.mem_filter.mp he).2
  have hu₀_not_root : u₀ ∉ F.inForestRoots := fun hu₀ ↦
    (Digraph.mem_inForestRoots_iff.mp hu₀) v₀ hu₀v₀
  let F' := F.cutOutArcs {u₀}
  have hF'le : F' ≤ G := le_trans (F.cutOutArcs_le {u₀}) hFG
  have hF'_in : F'.IsInForest := hF_in.cutOutArcs {u₀}
  have hF'_roots : F'.inForestRoots = insert u₀ F.inForestRoots := by
    ext x
    rw [Digraph.mem_inForestRoots_iff, Set.mem_insert_iff, Digraph.mem_inForestRoots_iff]
    by_cases hx : x = u₀
    · subst hx
      simp [F', Digraph.isSink_iff]
    · simp [F', Digraph.isSink_iff, hx]
  have hF'_cnt : F'.inForestRootCount = k + 1 := by
    rw [Digraph.inForestRootCount_def, hF'_roots, Set.ncard_insert_of_notMem hu₀_not_root,
      ← Digraph.inForestRootCount_def, hFcnt]
  exact ⟨F', Digraph.mem_kInForests_iff.mpr ⟨hF'le, hF'_in, hF'_cnt⟩⟩

/-- If `W.minKInForests k` is nonempty and `k < Nat.card V`, then `W.minKInForests (k + 1)` is
also nonempty. -/
theorem exists_mem_minKInForests_succ [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hk : (W.minKInForests k).Nonempty) (hlt : k < Nat.card V) :
    (W.minKInForests (k + 1)).Nonempty :=
  W.exists_mem_minKInForests_of_nonempty
    (exists_mem_kInForests_succ ⟨hk.some, (W.mem_minKInForests_iff.mp hk.some_mem).1⟩ hlt)

/-- If `W.minKInForests m` is nonempty and `m ≤ n ≤ Nat.card V`, then `W.minKInForests n` is
also nonempty. -/
theorem exists_mem_minKInForests_of_le [Finite V] {W : WeightedDigraph V} {m n : ℕ}
    (hmn : m ≤ n) (hm : (W.minKInForests m).Nonempty) (hn : n ≤ Nat.card V) :
    (W.minKInForests n).Nonempty := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact hm
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · exact W.exists_mem_minKInForests_succ (ih (Nat.lt_succ_iff.mp hlt) (by omega)) (by omega)

/-- Monotonicity of minimal forest algebras along arbitrary chains `m ≤ n`: whenever `m ≤ n` and
`(W.minKInForests m).Nonempty` (with `n ≤ Nat.card V`),
`Digraph.forestAlgebra (W.minKInForests m) ⊆ Digraph.forestAlgebra (W.minKInForests n)`. -/
theorem forestAlgebra_le_of_le [Finite V] {W : WeightedDigraph V} {m n : ℕ}
    (hmn : m ≤ n) (hm : (W.minKInForests m).Nonempty) (hn : n ≤ Nat.card V) :
    Digraph.forestAlgebra (W.minKInForests m) ⊆ Digraph.forestAlgebra (W.minKInForests n) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact fun _ h ↦ h
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact fun _ h ↦ h
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      exact (ih hmk (by omega)).trans
        (W.forestAlgebra_succ_le
          (W.exists_mem_minKInForests_succ
            (W.exists_mem_minKInForests_of_le hmk hm (by omega)) (by omega)))

end WeightedDigraph
