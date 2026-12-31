/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Rung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NoDegreeTwo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.WeightedColouring
import Mathlib.Tactic.TypeStar

/-!
# A minimum imperfect graph has no proper 2-join

Let `G` be minimum imperfect, and suppose it has a proper 2-join with sides `X₁` and `X₂`, where
the edges between the sides are those between `A₁` and `A₂` and those between `B₁` and `B₂`. We
split `V(G)` into two sets whose clique numbers have sum at most `ω(G)`. This is impossible, because
the two sets induce perfect graphs (`MinimumImperfect.cliqueNum_lt_add`).

In each side take a marker path, which is a path from the `A`-set to the `B`-set with no other
vertex in these two sets (`IsRung`). The two marker paths form a hole, so their lengths have the
same parity. Replacing the side `X₂` by its marker path gives a proper induced subgraph, since
otherwise the marker path has an inner vertex with only two neighbours. So this graph is perfect. A
weighted colouring of it, in which consecutive vertices of the marker path use complementary sets of
colours, splits `X₁` into two sets. We do the same for `X₂` and pair up the sets so that `A₁` and
`A₂` are in different ones.

## Main results

* `MinimumImperfect.not_admitsProper2Join`: no proper 2-join

## References

* G. Cornuéjols, W. H. Cunningham, *Compositions for perfect graphs*, Discrete Math. 55 (1985)
  245–254, doi:10.1016/S0012-365X(85)80001-7
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X₁ A₁ B₁ X₂ A₂ B₂ : Set V} {Q : List V}
  {a b : V}

/-- Each side of a proper 2-join has a marker path. -/
private theorem exists_isRung {X A B : Set V} (h : IsProper2JoinSide G X A B) :
    ∃ Q a b, IsRung G X A B Q a b := by
  obtain ⟨a, ha⟩ := h.left_nonempty
  obtain ⟨C, hC, haC⟩ := exists_isComponent_mem G X (h.left_subset ha)
  obtain ⟨b, hbC, hb⟩ := (h.component_meets C hC).2
  obtain ⟨Q, a, b, hQ, hQC, hQA, hQB⟩ := hC.connectedSet.exists_path_between (L := (· ∈ A))
    (R := (· ∈ B)) ⟨a, haC, ha⟩ ⟨b, hbC, hb⟩
  exact ⟨Q, a, b, hQ, fun hz => hC.subset (hQC _ hz), hQA _, hQB _⟩

/-- A marker path has at least two vertices, since its ends lie in disjoint sets. -/
private theorem IsRung.two_le_length {X A B : Set V} (hQ : IsRung G X A B Q a b)
    (hAB : Disjoint A B) : 2 ≤ Q.length :=
  hQ.isPathFrom.two_le_length_of_ends_ne fun h =>
    Set.disjoint_left.mp hAB hQ.a_mem (h ▸ hQ.b_mem)

/-- In a Berge graph the marker paths of the two sides have lengths of the same parity, since they
form a hole together. -/
private theorem IsProper2Join.even_pathLength_iff (hG : PaperLib.SimpleGraph.IsBerge G)
    (h : IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂) {Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hQ₁ : IsRung G X₁ A₁ B₁ Q₁ a₁ b₁) (hQ₂ : IsRung G X₂ A₂ B₂ Q₂ a₂ b₂) :
    Even (pathLength Q₁) ↔ Even (pathLength Q₂) := by
  have h₁ := hQ₁.two_le_length h.side₁.disjoint
  have h₂ := hQ₂.two_le_length h.side₂.disjoint
  exact even_pathLength_iff_of_ends_joined hG hQ₁.isPathFrom hQ₂.isPathFrom
    (fun x hx hy => Set.disjoint_left.mp h.isCompl.disjoint (hQ₁.subset hx) (hQ₂.subset hy))
    (fun x hx y hy => by
      rw [h.adj_iff x (hQ₁.subset hx) y (hQ₂.subset hy), hQ₁.mem_a_iff hx, hQ₂.mem_a_iff hy,
        hQ₁.mem_b_iff hx, hQ₂.mem_b_iff hy]) (by omega)

/-- Let `Q` be the marker path of the side `X₂`. A vertex `x` of `X₁` is adjacent to the first
vertex of `Q` if `x ∈ A₁`, to the last one if `x ∈ B₁`, and to no other vertex of `Q`. -/
private theorem IsProper2Join.adj_getElem_iff (h : IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂)
    (hQ : IsRung G X₂ A₂ B₂ Q a b) {x : V} (hx : x ∈ X₁) (i : ℕ) (hi : i < Q.length) :
    G.Adj x Q[i] ↔ (x ∈ A₁ ∧ i = 0) ∨ (x ∈ B₁ ∧ i + 1 = Q.length) := by
  rw [h.adj_iff x hx _ (hQ.subset (List.getElem_mem hi)), hQ.mem_a_iff (List.getElem_mem hi),
    hQ.mem_b_iff (List.getElem_mem hi),
    hQ.isPathFrom.getElem_eq_first_iff, hQ.isPathFrom.getElem_eq_last_iff,
    show i = Q.length - 1 ↔ i + 1 = Q.length by omega]

/-- Replacing the side `X₂` of a proper 2-join of a minimum imperfect graph by its marker path
gives a perfect graph. It is an induced subgraph, and if it were all of `G`, then `X₂` would be the
marker path. This path has length at least three, so its second vertex would have only two
neighbours. -/
private theorem IsProper2Join.isPerfect_induce_union [Finite V] (hG : MinimumImperfect G)
    (h : IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂) (hQ : IsRung G X₂ A₂ B₂ Q a b) :
    (G.induce (X₁ ∪ {v | v ∈ Q})).IsPerfect := by
  refine hG.isPerfect_induce_of_ne_univ fun huniv => ?_
  have hX₂ : ∀ z ∈ X₂, z ∈ Q := fun z hz =>
    (huniv ▸ Set.mem_univ z : z ∈ X₁ ∪ {v | v ∈ Q}).resolve_left
      fun hz₁ => Set.disjoint_left.mp h.isCompl.disjoint hz₁ hz
  have hlen := (h.side₂.odd_of_path a b
    (Set.eq_singleton_iff_unique_mem.mpr ⟨hQ.a_mem, fun z hz =>
      (hQ.mem_a_iff (hX₂ z (h.side₂.left_subset hz))).mp hz⟩)
    (Set.eq_singleton_iff_unique_mem.mpr ⟨hQ.b_mem, fun z hz =>
      (hQ.mem_b_iff (hX₂ z (h.side₂.right_subset hz))).mp hz⟩)
    Q hQ.isPathFrom (Set.ext fun z => ⟨hQ.subset, hX₂ z⟩)).2
  rw [pathLength] at hlen
  have hp := hQ.isPathFrom.isPathList
  refine hG.neighborSet_ncard_ne_two Q[1] (Set.ncard_eq_two.mpr
    ⟨Q[0], Q[2], hp.ne_of_ne_index _ _ (by omega), Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩)
  · rcases (huniv ▸ Set.mem_univ z : z ∈ X₁ ∪ {v | v ∈ Q}) with hz₁ | hzQ
    · have := (h.adj_getElem_iff hQ hz₁ 1 _).mp hz.symm
      omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzQ
      rcases (hp.adj_iff (by omega) hi).mp hz with h' | h'
      · subst h'; exact Or.inr rfl
      · obtain rfl : i = 0 := by omega
        exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact (hp.adj_succ (by omega)).symm
    · exact hp.adj_succ (by omega)

/-- A clique on a path is empty, one vertex, or two consecutive vertices. -/
private theorem eq_of_isClique_of_isPathList [DecidableEq V] {p : List V} (hp : IsPathList G p)
    {L : Finset V} (hLp : ∀ z ∈ L, z ∈ p) (hL : G.IsClique (L : Set V)) :
    L = ∅ ∨ (∃ (i : ℕ) (hi : i < p.length), L = {p[i]}) ∨
      ∃ (i : ℕ) (hi : i + 1 < p.length), L = {p[i], p[i + 1]} := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  -- let `p[i]` be the first vertex of the path in `L`
  obtain ⟨z, hz, hmin⟩ := L.exists_min_image p.idxOf hne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hLp z hz)
  have hnext : ∀ y ∈ L, y ≠ p[i] → ∃ hi' : i + 1 < p.length, y = p[i + 1] := fun y hy hyi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hLp y hy)
    have hle := hmin _ hy
    rw [hp.nodup.idxOf_getElem i hi, hp.nodup.idxOf_getElem j hj] at hle
    obtain rfl : i + 1 = j := ((hp.adj_iff hi hj).mp (hL hz hy hyi.symm)).resolve_right (by omega)
    exact ⟨hj, rfl⟩
  by_cases hone : ∀ y ∈ L, y = p[i]
  · exact Or.inr (Or.inl ⟨i, hi, Finset.eq_singleton_iff_unique_mem.mpr ⟨hz, hone⟩⟩)
  · push Not at hone
    obtain ⟨y, hy, hyi⟩ := hone
    obtain ⟨hi', rfl⟩ := hnext y hy hyi
    refine Or.inr (Or.inr ⟨i, hi', Finset.Subset.antisymm (fun x hx => ?_) ?_⟩)
    · by_cases hxi : x = p[i]
      · exact hxi ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hnext x hx hxi).2)
    · exact Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hy)

/-- Let `Q` be the marker path of the side `X₂`, with weight `u i` on its vertex `i`. Suppose
consecutive vertices have total weight at most `n`, and the weights of the first and last vertex are
at most `n - ω(A₁)` and `n - ω(B₁)`. Then `ω(N)` plus the total weight of `L` is at most `n` for
every clique `L` on `Q` and every set `N ⊆ X₁` of common neighbours of `L`. -/
private theorem IsProper2Join.cliqueNum_add_sum_le [Finite V] [DecidableEq V]
    (h : IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂) (hQ : IsRung G X₂ A₂ B₂ Q a b)
    {n : ℕ} (hn : (G.induce X₁).cliqueNum ≤ n) (u : ℕ → ℕ)
    (hu : ∀ i, i + 1 < Q.length → u i + u (i + 1) ≤ n) (hu₀ : (G.induce A₁).cliqueNum + u 0 ≤ n)
    (hu₁ : ∀ i, i + 1 = Q.length → (G.induce B₁).cliqueNum + u i ≤ n) {L : Finset V}
    (hLQ : ∀ z ∈ L, z ∈ Q) (hL : G.IsClique (L : Set V)) {N : Set V} (hN : N ⊆ X₁)
    (hNL : ∀ x ∈ N, ∀ z ∈ L, G.Adj x z) :
    (G.induce N).cliqueNum + ∑ z ∈ L, u (Q.idxOf z) ≤ n := by
  have hp := hQ.isPathFrom.isPathList
  have huQ : ∀ (i : ℕ) (hi : i < Q.length), u (Q.idxOf Q[i]) = u i := fun i hi => by
    rw [hp.nodup.idxOf_getElem i hi]
  rcases eq_of_isClique_of_isPathList hp hLQ hL with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [Finset.sum_empty, add_zero]
    exact (cliqueNum_induce_mono G hN).trans hn
  · rw [Finset.sum_singleton, huQ]
    have hsub : ∀ x ∈ N, (x ∈ A₁ ∧ i = 0) ∨ (x ∈ B₁ ∧ i + 1 = Q.length) := fun x hx =>
      (h.adj_getElem_iff hQ (hN hx) i hi).mp (hNL x hx _ (Finset.mem_singleton_self _))
    have hlen := hQ.two_le_length h.side₂.disjoint
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact (Nat.add_le_add_right (cliqueNum_induce_mono G fun x hx =>
        ((hsub x hx).resolve_right (by omega)).1) _).trans hu₀
    by_cases hlast : i + 1 = Q.length
    · exact (Nat.add_le_add_right (cliqueNum_induce_mono G fun x hx =>
        ((hsub x hx).resolve_left (by omega)).1) _).trans (hu₁ i hlast)
    · rw [Set.eq_empty_of_forall_notMem (s := N) fun x hx => by
        have := hsub x hx; omega, SimpleGraph.cliqueNum_of_isEmpty]
      have := hu i (by omega)
      omega
  · -- two consecutive vertices of `Q` have no common neighbour in `X₁`
    have hempty : N = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      have h₁ := (h.adj_getElem_iff hQ (hN hx) i _).mp (hNL x hx _ (Finset.mem_insert_self _ _))
      have h₂ := (h.adj_getElem_iff hQ (hN hx) (i + 1) hi).mp
        (hNL x hx _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases h₁ with ⟨hxA, -⟩ | ⟨-, h₁⟩
      · exact Set.disjoint_left.mp h.side₁.disjoint hxA (h₂.resolve_left (by omega)).1
      · omega
    rw [Finset.sum_pair (hp.ne_of_ne_index _ _ (by omega)), huQ, huQ, hempty,
      SimpleGraph.cliqueNum_of_isEmpty, zero_add]
    exact hu i hi

/-- Two disjoint sets of colours whose sizes add up to the number of all colours are complements of
each other. -/
private theorem eq_compl_of_ncard_add {n : ℕ} {S T : Set (Fin n)} (hST : Disjoint S T)
    (h : S.ncard + T.ncard = n) : T = Sᶜ := by
  have hS := (Set.ncard_add_ncard_compl S).trans (Nat.card_fin _)
  exact Set.eq_of_subset_of_ncard_le hST.subset_compl_left (by omega)

/-- Let the side `X₁` of a proper 2-join together with the marker path `Q` of the other side induce
a perfect graph, and let `ω(X₁) ≤ n`, `ω(A₁) ≤ p ≤ n` and `ω(B₁) ≤ r`. Then `X₁` has a colouring
with `n` colours for which `A₁` misses a set `T` of `n - p` colours, and `B₁` misses a set `S` of
colours that is contained in `T` if the length of `Q` is even, and in the complement of `T` if it is
odd. The size of `S` is the largest one that these bounds allow. Here `T` and `S` are the sets of
colours of the ends of `Q`, and between the ends the sets are `T` and its complement in turn. -/
private theorem IsProper2Join.exists_colouring [Finite V]
    (h : IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂) (hQ : IsRung G X₂ A₂ B₂ Q a b)
    (hperf : (G.induce (X₁ ∪ {v | v ∈ Q})).IsPerfect) {n p r : ℕ}
    (hn : (G.induce X₁).cliqueNum ≤ n) (hA : (G.induce A₁).cliqueNum ≤ p) (hp : p ≤ n)
    (hB : (G.induce B₁).cliqueNum ≤ r) (hr : r ≤ n) :
    ∃ (c : (G.induce X₁).Coloring (Fin n)) (T S : Set (Fin n)),
      (∀ (x : V) (hx : x ∈ X₁), x ∈ A₁ → c ⟨x, hx⟩ ∉ T) ∧
      (∀ (x : V) (hx : x ∈ X₁), x ∈ B₁ → c ⟨x, hx⟩ ∉ S) ∧ T.ncard = n - p ∧
      (S ⊆ if Even (pathLength Q) then T else Tᶜ) ∧
      S.ncard = min (n - r) (if Even (pathLength Q) then n - p else p) := by
  classical
  have hpath := hQ.isPathFrom.isPathList
  obtain ⟨k, hk⟩ : ∃ k, Q.length = k + 2 :=
    ⟨Q.length - 2, by have := hQ.two_le_length h.side₂.disjoint; omega⟩
  -- the vertices of `Q` before the last one have weights `n - p` and `p` in turn
  obtain ⟨u, hu, hulast⟩ : ∃ u : ℕ → ℕ, (∀ i ≤ k, u i = if Even i then n - p else p) ∧
      u (k + 1) = min (n - r) (if Even (k + 1) then n - p else p) :=
    ⟨fun i => if i ≤ k then if Even i then n - p else p
      else min (n - r) (if Even (k + 1) then n - p else p),
      fun i hi => ite_eq_left hi, ite_eq_right (by omega)⟩
  have hhalf : ∀ i, (if Even i then n - p else p) + (if Even (i + 1) then n - p else p) = n :=
    fun i => by by_cases heven : Even i <;> simp only [heven, ↓reduceIte, Nat.even_add_one,
      not_true_eq_false, not_false_eq_true] <;> omega
  obtain ⟨c, φ, hφw, hφ, hcφ⟩ := exists_colouring_and_sets (n := n)
    (h.isCompl.disjoint.mono_right (show {v | v ∈ Q} ⊆ X₂ from fun _ => hQ.subset))
    hperf (fun z => u (Q.idxOf z)) fun L hL hLc N hN hNL => h.cliqueNum_add_sum_le hQ hn u
      (fun i hi => by
        have := hhalf i
        rcases eq_or_ne i k with rfl | hne
        · rw [hu i le_rfl, hulast]; omega
        · rw [hu i (by omega), hu (i + 1) (by omega)]; omega)
      (by rw [hu 0 (by omega), ite_eq_left (by decide)]; omega)
      (fun i hi => by rw [show i = k + 1 by omega, hulast]; omega) hL hLc hN hNL
  have hcard : ∀ (i : ℕ) (hi : i < Q.length), (φ Q[i]).ncard = u i := fun i hi => by
    rw [hφw _ (List.getElem_mem hi), hpath.nodup.idxOf_getElem i hi]
  have hdisj : ∀ (i : ℕ) (hi : i + 1 < Q.length), Disjoint (φ Q[i]) (φ Q[i + 1]) := fun i hi =>
    hφ _ (List.getElem_mem _) _ (List.getElem_mem hi) (hpath.adj_succ hi)
  have halt : ∀ (i : ℕ) (hi : i ≤ k), φ Q[i] = if Even i then φ Q[0] else (φ Q[0])ᶜ := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [eq_compl_of_ncard_add (hdisj i (by omega))
        (by rw [hcard, hcard, hu i (by omega), hu (i + 1) hi, hhalf]), ih (by omega)]
      by_cases heven : Even i <;> simp [heven, Nat.even_add_one]
  rw [pathLength, hk]
  refine ⟨c, φ Q[0], φ Q[k + 1], fun x hx hxA => hcφ x hx _ (List.getElem_mem _)
    ((h.adj_getElem_iff hQ hx 0 _).mpr (Or.inl ⟨hxA, rfl⟩)), fun x hx hxB => hcφ x hx _
    (List.getElem_mem _) ((h.adj_getElem_iff hQ hx (k + 1) _).mpr (Or.inr ⟨hxB, hk.symm⟩)),
    by rw [hcard, hu 0 (by omega)]; rfl, ?_, by rw [hcard, hulast]; rfl⟩
  have hsub := (hdisj k (by omega)).symm.subset_compl_right
  rw [halt k le_rfl] at hsub
  by_cases heven : Even k <;> simpa [heven, Nat.even_add_one] using hsub

/-- Let the side `X₁` of a proper 2-join together with the marker path `Q` of the other side induce
a perfect graph, and let `ω(X₁) ≤ n`, `ω(A₁) ≤ p ≤ n` and `ω(B₁) ≤ r ≤ n`. Then `X₁` splits into a
set `X₁ \ Z` that contains `A₁` and has clique number at most `p`, and a set `Z` with clique number
at most `n - p`. If the length of `Q` is even, then `ω(B₁ ∩ Z) ≤ r - p`, and if it is odd, then
`ω(B₁ \ Z) ≤ p + r - n`. Here a negative difference counts as zero. -/
private theorem IsProper2Join.exists_split [Finite V]
    (h : IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂) (hQ : IsRung G X₂ A₂ B₂ Q a b)
    (hperf : (G.induce (X₁ ∪ {v | v ∈ Q})).IsPerfect) {n p r : ℕ}
    (hn : (G.induce X₁).cliqueNum ≤ n) (hA : (G.induce A₁).cliqueNum ≤ p) (hp : p ≤ n)
    (hB : (G.induce B₁).cliqueNum ≤ r) (hr : r ≤ n) :
    ∃ Z ⊆ X₁, Disjoint A₁ Z ∧ (G.induce (X₁ \ Z)).cliqueNum ≤ p ∧ (G.induce Z).cliqueNum ≤ n - p ∧
      (Even (pathLength Q) → (G.induce (B₁ ∩ Z)).cliqueNum ≤ r - p) ∧
      (¬ Even (pathLength Q) → (G.induce (B₁ \ Z)).cliqueNum ≤ p + r - n) := by
  obtain ⟨c, T, S, hcA, hcB, hT, hST, hS⟩ := h.exists_colouring hQ hperf hn hA hp hB hr
  have hTc := (Set.ncard_add_ncard_compl T).trans (Nat.card_fin _)
  -- `Z` consists of the vertices with a colour in `T`
  refine ⟨{x | ∃ hx : x ∈ X₁, c ⟨x, hx⟩ ∈ T}, fun x hx => hx.1,
    Set.disjoint_left.mpr fun x hx hxZ => hcA x hxZ.1 hx hxZ.2,
    le_trans (cliqueNum_le_ncard_of_colouring c (T := Tᶜ)
      fun x hx => ⟨hx.1, fun h' => hx.2 ⟨hx.1, h'⟩⟩) (by omega),
    le_trans (cliqueNum_le_ncard_of_colouring c (T := T) fun x hx => hx) hT.le,
    fun heven => ?_, fun hodd => ?_⟩
  · rw [ite_eq_left heven] at hST hS
    refine le_trans (cliqueNum_le_ncard_of_colouring c (T := T \ S) fun x hx =>
      ⟨hx.2.1, hx.2.2, hcB x hx.2.1 hx.1⟩) ?_
    rw [Set.ncard_sdiff hST]
    omega
  · rw [ite_eq_right hodd] at hST hS
    have hBX := h.side₁.right_subset
    refine le_trans (cliqueNum_le_ncard_of_colouring c (T := Tᶜ \ S) fun x hx =>
      ⟨hBX hx.1, fun h' => hx.2 ⟨hBX hx.1, h'⟩, hcB x (hBX hx.1) hx.1⟩) ?_
    rw [Set.ncard_sdiff hST]
    omega

/-- A minimum imperfect graph admits no proper 2-join. This is a result of Cornuéjols and
Cunningham. -/
theorem MinimumImperfect.not_admitsProper2Join [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) : ¬ AdmitsProper2Join G := by
  rintro ⟨X₁, A₁, B₁, X₂, A₂, B₂, h⟩
  obtain ⟨hA₁, hB₁, hA₁ne, -, -, -, -⟩ := h.side₁
  obtain ⟨hA₂, hB₂, hA₂ne, -, -, -, -⟩ := h.side₂
  obtain ⟨Q₁, a₁, b₁, hQ₁⟩ := exists_isRung h.side₁
  obtain ⟨Q₂, a₂, b₂, hQ₂⟩ := exists_isRung h.side₂
  have hparity := h.even_pathLength_iff hG.isBerge hQ₁ hQ₂
  have hA := (add_cliqueNum_induce_le_of_complete fun x hx y hy ↦
    (h.adj_iff x (hA₁ hx) y (hA₂ hy)).mpr (Or.inl ⟨hx, hy⟩)).trans (G.cliqueNum_induce_le _)
  have hB := (add_cliqueNum_induce_le_of_complete fun x hx y hy ↦
    (h.adj_iff x (hB₁ hx) y (hB₂ hy)).mpr (Or.inr ⟨hx, hy⟩)).trans (G.cliqueNum_induce_le _)
  obtain ⟨Z₁, hZ₁, hAZ₁, hY₁, hZ₁', heven₁, hodd₁⟩ := h.exists_split hQ₂
    (h.isPerfect_induce_union hG hQ₂) (G.cliqueNum_induce_le X₁) le_rfl
    (G.cliqueNum_induce_le A₁) le_rfl (G.cliqueNum_induce_le B₁)
  obtain ⟨Z₂, hZ₂, hAZ₂, hY₂, hZ₂', heven₂, hodd₂⟩ := h.symm.exists_split hQ₁
    (h.symm.isPerfect_induce_union hG hQ₁) (G.cliqueNum_induce_le X₂)
    (p := G.cliqueNum - (G.induce A₁).cliqueNum) (r := G.cliqueNum - (G.induce B₁).cliqueNum)
    (by omega) (by omega) (by omega) (by omega)
  rw [hparity] at heven₂ hodd₂
  have hB₁Y := cliqueNum_induce_mono G (Set.sdiff_subset (s := B₁) (t := Z₁))
  have hB₁Y' := cliqueNum_induce_mono G (Set.sdiff_subset_sdiff_left (t := Z₁) hB₁)
  have hB₁Z := cliqueNum_induce_mono G (Set.inter_subset_left (s := B₁) (t := Z₁))
  have hB₁Z' := cliqueNum_induce_mono G (Set.inter_subset_right (s := B₁) (t := Z₁))
  have hB₂Y := cliqueNum_induce_mono G (Set.sdiff_subset (s := B₂) (t := Z₂))
  have hB₂Y' := cliqueNum_induce_mono G (Set.sdiff_subset_sdiff_left (t := Z₂) hB₂)
  have hB₂Z := cliqueNum_induce_mono G (Set.inter_subset_left (s := B₂) (t := Z₂))
  have hB₂Z' := cliqueNum_induce_mono G (Set.inter_subset_right (s := B₂) (t := Z₂))
  -- the two parts are `(X₁ \ Z₁) ∪ Z₂` and `Z₁ ∪ (X₂ \ Z₂)`
  have hcompl : ((X₁ \ Z₁) ∪ Z₂)ᶜ = Z₁ ∪ (X₂ \ Z₂) := by
    ext x
    rcases (h.isCompl.sup_eq_top ▸ Set.mem_univ x : x ∈ X₁ ∪ X₂) with hx | hx
    · have hx₂ := Set.disjoint_left.mp h.isCompl.disjoint hx
      have hxZ₂ : x ∉ Z₂ := fun h' => hx₂ (hZ₂ h')
      simp [hx, hx₂, hxZ₂]
    · have hx₁ := Set.disjoint_right.mp h.isCompl.disjoint hx
      have hxZ₁ : x ∉ Z₁ := fun h' => hx₁ (hZ₁ h')
      simp [hx, hx₁, hxZ₁]
  have hlt := hG.cliqueNum_lt_add (X := (X₁ \ Z₁) ∪ Z₂)
    (hA₁ne.mono fun x hx => Or.inl ⟨hA₁ hx, Set.disjoint_left.mp hAZ₁ hx⟩)
    (hcompl ▸ hA₂ne.mono fun x hx => Or.inr ⟨hA₂ hx, Set.disjoint_left.mp hAZ₂ hx⟩)
  rw [hcompl] at hlt
  have h₁ : (G.induce ((X₁ \ Z₁) ∪ Z₂)).cliqueNum ≤ (G.induce A₁).cliqueNum := by
    refine cliqueNum_induce_union_le_of_adj hY₁ (by omega) (fun x hx y hy hxy => ?_)
      (X' := B₁ \ Z₁) (Y' := B₂ ∩ Z₂) ?_
    · rcases (h.adj_iff x hx.1 y (hZ₂ hy)).mp hxy with h' | h'
      · exact absurd hy (Set.disjoint_left.mp hAZ₂ h'.2)
      · exact ⟨⟨h'.1, hx.2⟩, h'.2, hy⟩
    · by_cases heven : Even (pathLength Q₂)
      · have := heven₂ heven
        omega
      · have := hodd₁ heven
        omega
  have h₂ : (G.induce (Z₁ ∪ (X₂ \ Z₂))).cliqueNum ≤ G.cliqueNum - (G.induce A₁).cliqueNum := by
    refine cliqueNum_induce_union_le_of_adj hZ₁' hY₂ (fun x hx y hy hxy => ?_)
      (X' := B₁ ∩ Z₁) (Y' := B₂ \ Z₂) ?_
    · rcases (h.adj_iff x (hZ₁ hx) y hy.1).mp hxy with h' | h'
      · exact absurd hx (Set.disjoint_left.mp hAZ₁ h'.1)
      · exact ⟨⟨h'.1, hx⟩, h'.2, hy.2⟩
    · by_cases heven : Even (pathLength Q₂)
      · have := heven₁ heven
        omega
      · have := hodd₂ heven
        omega
  omega

end PaperLib.PerfectGraph
