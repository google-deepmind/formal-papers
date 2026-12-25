/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Optimal
import Mathlib.Tactic.TypeStar

/-!
# Two deletable vertices

Let `X`, `Y`, `P` be an optimal counterexample to statement 17.5, and let `a` and `b` be distinct
vertices of `X` such that `X \ {a}` and `X \ {b}` are anticonnected. Then `X` and `Y` are disjoint,
and one of `a` and `b` is the only vertex of `X` that is not `Y`-complete.

The main case is that `X \ {a} ∪ Y` and `X \ {b} ∪ Y` are both anticonnected. Then the path has an
odd number of edges complete to `X \ {a}`, and the same for `b`. The proof is a parity argument on
the positions of the vertices complete to `X \ {a}` or to `X \ {b}`.

## Main results

* `OptimalEvenEdgePath.disjoint_and_vertexComplete_iff`: the result on two deletable vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

/-- Let `A true` and `A false` be two sets of positions, both containing `0`, with no other common
position. Suppose that the distance between two consecutive positions of one set is `1` or even, and
that the distance between consecutive positions of the union is even when both are positive and in
different sets. Let `i > 0` be in `A k`, with no later position of `A k` up to some `j > i` in the
other set. Then `i` is even. The proof goes back from `i` to the last position `t` before `i` in the
other set. The distance from `i` to the next position `s` of the other set is even, and so is the
distance from `t` to `s`. -/
private theorem even_of_positions {A : Bool → ℕ → Prop} (h0 : ∀ k, A k 0)
    (hdis : ∀ k i, 0 < i → A k i → ¬ A (!k) i)
    (hsame : ∀ k i j, i < j → A k i → A k j → (∀ t, i < t → t < j → ¬ A k t) →
      j = i + 1 ∨ Even (j - i))
    (hline : ∀ k i j, 0 < i → i < j → A k i → A (!k) j →
      (∀ t, i < t → t < j → ¬ A k t ∧ ¬ A (!k) t) → Even (j - i)) (i : ℕ) :
    ∀ k j, 0 < i → i < j → A k i → A (!k) j → (∀ t, i < t → t ≤ j → ¬ A k t) → Even i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro k j hi hij hki hkj hno
    -- `s` is the next position of the other set after `i`, and `t` is the last one before `i`
    obtain ⟨s, ⟨his, hsA⟩, hsmin⟩ := exists_min_nat (fun s => i < s ∧ A (!k) s) id ⟨j, hij, hkj⟩
    obtain ⟨t, ⟨hti, htA⟩, htmax⟩ := exists_max_nat (fun t => t < i ∧ A (!k) t) id i
      (fun _ ht => ht.1.le) ⟨0, hi, h0 _⟩
    simp only [id_eq] at hsmin htmax
    have hsj := hsmin j ⟨hij, hkj⟩
    have hsi := hline k i s hi his hki hsA fun r h1 h2 =>
      ⟨hno r h1 (by omega), fun h => absurd (hsmin r ⟨h1, h⟩) (by omega)⟩
    have hnext : ∀ r, t < r → r ≤ i → ¬ A (!k) r := fun r h1 h2 hr => by
      rcases h2.eq_or_lt with rfl | h2
      · exact hdis k r hi hki hr
      · exact absurd (htmax r ⟨h2, hr⟩) (by omega)
    have hst := (hsame (!k) t s (by omega) htA hsA fun r h1 h2 hr =>
      (le_or_gt r i).elim (fun h => hnext r h1 h hr) fun h =>
        absurd (hsmin r ⟨h, hr⟩) (by omega)).resolve_left (by omega)
    have hteven : Even t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact Even.zero
      · exact ih t hti (!k) i ht hti htA (by rwa [Bool.not_not]) hnext
    rw [Nat.even_iff] at hsi hst hteven ⊢
    omega

/-- The two vertices `x true` and `x false` of `X` are distinct, and for both `k` the sets
`X \ {x k}` and `X \ {x k} ∪ Y` are anticonnected. -/
private structure TwoDeletable (G : SimpleGraph V) (X Y : Set V) (x : Bool → V) : Prop where
  /-- Both vertices are in `X`. -/
  mem (k : Bool) : x k ∈ X
  /-- The two vertices are distinct. -/
  ne (k : Bool) : x k ≠ x !k
  /-- The set `X` stays anticonnected without `x k`. -/
  anticonnected (k : Bool) : AnticonnectedSet G (X \ {x k})
  /-- The union with `Y` is anticonnected as well. -/
  anticonnected_union (k : Bool) : AnticonnectedSet G (X \ {x k} ∪ Y)

/-- There is a vertex of `P` at position `i`, and it is complete to `X \ {x}`. -/
private def CompleteAt (G : SimpleGraph V) (X : Set V) (P : List V) (x : V) (i : ℕ) : Prop :=
  ∃ hi : i < P.length, VertexComplete G P[i] (X \ {x})

namespace OptimalEvenEdgePath

variable {x : Bool → V} {k : Bool} {i j : ℕ}

/-- Every vertex of `X` is different from one of the two vertices. -/
private theorem sdiff_union_sdiff (hx : TwoDeletable G X Y x) : X \ {x k} ∪ X \ {x !k} = X := by
  rw [← Set.sdiff_inter, Set.singleton_inter_eq_empty.mpr (hx.ne k), Set.sdiff_empty]

/-- A vertex complete to `X \ {v}`, other than `p₁`, is not adjacent to `v`, since `p₁` is the only
`X`-complete vertex of the path. -/
private theorem not_adj_deleted [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) {v : V}
    (hi0 : 0 < i) (hi : CompleteAt G X P v i) : ¬ G.Adj (P[i]'hi.1) v := fun hadj =>
  hi0.ne' ((h.vertexComplete_left_getElem_iff hi.1).mp (hi.2.of_diff_singleton hadj))

/-- No vertex other than `p₁` is complete to `X \ {x k}` for both `k`. -/
private theorem not_completeAt [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (hx : TwoDeletable G X Y x) (hi0 : 0 < i) (hi : CompleteAt G X P (x k) i) :
    ¬ CompleteAt G X P (x !k) i := fun hi' =>
  h.not_adj_deleted hi0 hi (hi'.2 _ ⟨hx.mem k, hx.ne k⟩)

/-- Some edge of the path is complete to `X \ {x k}`, since this set is not a counterexample. -/
private theorem exists_completeAt_succ [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (hx : TwoDeletable G X Y x) (k : Bool) :
    ∃ i, CompleteAt G X P (x k) i ∧ CompleteAt G X P (x k) (i + 1) := by
  have hP := h.isPathFrom.isPathList
  have hodd := h.odd_ncard_of_smaller (hx.anticonnected k) (hx.anticonnected_union k)
    (Set.union_subset_union_left Y Set.sdiff_subset)
    (h.vertexComplete_first.mono Set.sdiff_subset)
    fun _ => Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr (hx.mem k))
  rw [← hP.ncard_edgeCompleteIndices] at hodd
  obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hodd.pos.ne'
  have hi' := edgeCompleteIndices_lt hi
  obtain ⟨h1, h2⟩ := (hP.mem_edgeCompleteIndices_iff hi').mp hi
  exact ⟨i, ⟨_, h1⟩, _, h2⟩

/-- Let `i` and `j` be positive positions such that one vertex is complete to `X \ {x true}` and the
other to `X \ {x false}`. Then these two vertices are not adjacent. Let `Q` be an antipath in `X`
between the two deleted vertices. There are two nonadjacent vertices of the path, one of each kind,
so `Q` is odd. Two adjacent ones together with `z` would show that `Q` is even. -/
private theorem not_adj_of_completeAt [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (hx : TwoDeletable G X Y x) (hi0 : 0 < i) (hj0 : 0 < j) (hi : CompleteAt G X P (x true) i)
    (hj : CompleteAt G X P (x false) j) :
    ¬ G.Adj (P[i]'hi.1) (P[j]'hj.1) := by
  have hP := h.isPathFrom.isPathList
  have hG := h.inF7.isBerge
  have hne : ∀ k i (hi : i < P.length), P[i] ≠ x k := fun k i hi =>
    h.ne_of_mem (List.getElem_mem hi) (Or.inl (hx.mem k))
  obtain ⟨Q, hQ, hQX⟩ :=
    h.left_anticonnected.exists_isPathFrom (hx.mem true) (hx.mem false)
  have hQodd : Odd (pathLength Q) := by
    obtain ⟨a, ha, ha'⟩ := h.exists_completeAt_succ hx true
    obtain ⟨b, hb, hb'⟩ := h.exists_completeAt_succ hx false
    have hab : a ≠ b + 1 := fun he => h.not_completeAt hx (by omega) ha (he ▸ hb')
    have hba : b ≠ a + 1 := fun he => h.not_completeAt hx (by omega) hb (he ▸ ha')
    have hne' : a ≠ b := fun he => h.not_completeAt hx (by omega) ha' (he ▸ hb')
    exact odd_pathLength_of_nonadjacent_missing_ends hG hQ hQX (hx.ne true) ha'.2 hb'.2
      (h.not_adj_deleted (by omega) ha') (h.not_adj_deleted (by omega) hb')
      (hP.not_adj_of_gap _ _ (by omega) (by omega))
  exact fun hadj => Nat.not_even_iff_odd.mpr hQodd <|
    even_pathLength_of_adjacent_missing_ends hG hQ hQX hi.2 hj.2 (h.not_adj_deleted hi0 hi)
      (h.not_adj_deleted hj0 hj) hadj h.hub_vertexComplete_left
      (h.hub_not_adj _ (List.getElem_mem hi.1)) (h.hub_not_adj _ (List.getElem_mem hj.1))

/-- Two consecutive vertices of the path after `p₁` are not of different kinds. -/
private theorem not_completeAt_succ [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (hx : TwoDeletable G X Y x) (hi0 : 0 < i) (hi : CompleteAt G X P (x k) i) :
    ¬ CompleteAt G X P (x !k) (i + 1) := fun hj => by
  have hadj := h.isPathFrom.isPathList.adj_succ hj.1
  cases k
  exacts [h.not_adj_of_completeAt hx i.succ_pos hi0 hj hi hadj.symm,
    h.not_adj_of_completeAt hx hi0 i.succ_pos hi hj hadj]

/-- Let `0 < i < j` be positions of vertices of different kinds, with no vertex of either kind
between them. Then `j - i` is even. -/
private theorem even_sub_of_completeAt [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (hx : TwoDeletable G X Y x) (hi0 : 0 < i) (hij : i < j)
    (hi : CompleteAt G X P (x k) i) (hj : CompleteAt G X P (x !k) j)
    (hno : ∀ t, i < t → t < j → ¬ CompleteAt G X P (x k) t ∧ ¬ CompleteAt G X P (x !k) t) :
    Even (j - i) := by
  refine (h.eq_add_one_or_even_sub_of_ends (hx.anticonnected k) (hx.anticonnected !k) ?_ ?_ hij hj.1
    (Or.inl hi0) hi.2 hj.2 (fun t ht h1 h2 hc => ?_) fun t ht h1 h2 hc => ?_).resolve_left
    fun he => h.not_completeAt_succ hx hi0 hi (he ▸ hj)
  · rw [sdiff_union_sdiff hx]; exact h.left_anticonnected
  · rw [sdiff_union_sdiff hx]; exact Set.subset_union_left
  · rcases h2.eq_or_lt with rfl | h2
    exacts [h.not_completeAt hx (by omega) ⟨ht, hc⟩ hj, (hno t h1 h2).1 ⟨ht, hc⟩]
  · rcases h1.eq_or_lt with rfl | h1
    exacts [h.not_completeAt hx hi0 hi ⟨ht, hc⟩, (hno t h1 h2).2 ⟨ht, hc⟩]

/-- An optimal counterexample has no such pair. For each kind take the last vertex of this kind. The
first of these two vertices is at an even position, but its distance from the end of the path is
even as well. -/
private theorem false_of_twoDeletable [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (hx : TwoDeletable G X Y x) : False := by
  have hlast : ∀ k, ∃ l, 0 < l ∧ CompleteAt G X P (x k) l ∧ ∀ t, CompleteAt G X P (x k) t →
      t ≤ l := fun k => by
    obtain ⟨i, -, hi⟩ := h.exists_completeAt_succ hx k
    obtain ⟨l, ⟨hl, hlA⟩, hmax⟩ := exists_isGreatest_positions
      (p := (VertexComplete G · (X \ {x k})))
      ⟨_, List.getElem_mem hi.1, hi.2⟩
    have := hmax ⟨hi.1, hi.2⟩
    exact ⟨l, by omega, ⟨hl, hlA⟩, fun t ht => hmax ⟨ht.1, ht.2⟩⟩
  choose l hl0 hlA hlmax using hlast
  have key : ∀ k, l k < l (!k) → False := fun k hlt => by
    have heven := even_of_positions (A := fun k => CompleteAt G X P (x k))
      (fun k => ⟨pos_of_gt h.two_lt_length, by
        rw [h.isPathFrom.getElem_zero]
        exact h.vertexComplete_first.mono Set.sdiff_subset⟩)
      (fun k i => h.not_completeAt hx)
      (fun k i j hij hi hj hno => h.eq_add_one_or_even_sub h.inF7 (hx.anticonnected k)
        (Set.sdiff_subset.trans Set.subset_union_left) hij hj.1 hi.2 hj.2
        fun t ht h1 h2 hc => hno t h1 h2 ⟨ht, hc⟩)
      (fun k i j => h.even_sub_of_completeAt hx) (l k) k (l !k) (hl0 k) hlt (hlA k) (hlA !k)
      fun t h1 _ ht => absurd (hlmax k t ht) (by omega)
    have hlen := (hlA !k).1
    have hodd := h.odd_pathLength
    rw [pathLength, Nat.odd_iff] at hodd
    rcases h.eq_add_one_or_even_sub_of_ends (hx.anticonnected k) h.right_anticonnected
      (hx.anticonnected_union k) (Set.union_subset_union_left Y Set.sdiff_subset) (i := l k)
      (j := P.length - 1) (by omega) (by omega) (Or.inl (hl0 k)) (hlA k).2
      (h.isPathFrom.getElem_last.symm ▸ h.vertexComplete_last)
      (fun t ht h1 _ hc => absurd (hlmax k t ⟨ht, hc⟩) (by omega))
      (fun t ht _ h2 hc => absurd ((h.vertexComplete_right_getElem_iff ht).mp hc) (by omega))
      with he | he
    · exact h.not_completeAt_succ hx (hl0 k) (hlA k) ((by omega : l (!k) = l k + 1) ▸ hlA !k)
    · rw [Nat.even_iff] at heven he
      omega
  rcases lt_trichotomy (l true) (l false) with hlt | heq | hlt
  · exact key true hlt
  · exact h.not_completeAt hx (hl0 true) (hlA true) (heq ▸ hlA false)
  · exact key false hlt

/-- In an optimal counterexample, let `a, b ∈ X` be distinct with `X \ {a}` and `X \ {b}`
anticonnected. Then `X` and `Y` are disjoint, and one of `a` and `b` is the only vertex of `X` that
is not `Y`-complete. This is step (2) in the proof of statement 17.5. -/
theorem disjoint_and_vertexComplete_iff [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hda : AnticonnectedSet G (X \ {a}))
    (hdb : AnticonnectedSet G (X \ {b})) :
    Disjoint X Y ∧ ((∀ v ∈ X, VertexComplete G v Y ↔ v ≠ a) ∨
      ∀ v ∈ X, VertexComplete G v Y ↔ v ≠ b) := by
  have key : ∀ {a b : V}, a ∈ X → b ∈ X → b ≠ a → AnticonnectedSet G (X \ {a}) →
      ¬ AnticonnectedSet G (X \ {a} ∪ Y) →
      Disjoint X Y ∧ ∀ v ∈ X, VertexComplete G v Y ↔ v ≠ a := by
    intro a b ha hb hba hda hbad
    have hdisj : ∀ v ∈ X, v ≠ a → v ∉ Y := fun v hv hva hvY =>
      hbad (hda.union h.right_anticonnected (Or.inl ⟨v, ⟨hv, hva⟩, hvY⟩))
    have hcompl : ∀ v ∈ X, v ≠ a → VertexComplete G v Y := fun v hv hva y hy => by
      by_contra hvy
      exact hbad (hda.union h.right_anticonnected
        (Or.inr ⟨v, ⟨hv, hva⟩, y, hy, fun he => hdisj v hv hva (he ▸ hy), hvy⟩))
    have haY : a ∉ Y := fun haY => by
      refine not_anticonnectedSet_union_of_complete (G := G) (S := X \ {a}) (T := {a}) ?_
        ⟨b, hb, hba⟩ (Set.singleton_nonempty a) ?_
      · rintro v ⟨hv, hva⟩ _ rfl
        exact hcompl v hv hva _ haY
      · rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr ha)]
        exact h.left_anticonnected
    refine ⟨Set.disjoint_left.mpr fun v hv => ?_, fun v hv => ⟨?_, hcompl v hv⟩⟩
    · by_cases hva : v = a
      exacts [hva ▸ haY, hdisj v hv hva]
    · rintro hc rfl
      refine not_anticonnectedSet_union_of_complete (fun u hu => ?_) ⟨v, hv⟩ h.right_nonempty
        h.union_anticonnected
      by_cases huv : u = v
      exacts [huv ▸ hc, hcompl u hu huv]
  by_cases hua : AnticonnectedSet G (X \ {a} ∪ Y)
  · by_cases hub : AnticonnectedSet G (X \ {b} ∪ Y)
    · refine (h.false_of_twoDeletable (x := fun k => bif k then a else b) ⟨?_, ?_, ?_, ?_⟩).elim <;>
        rintro (- | -)
      exacts [hb, ha, hab.symm, hab, hdb, hda, hub, hua]
    · exact (key hb ha hab hdb hub).imp_right Or.inr
  · exact (key ha hb hab.symm hda hua).imp_right Or.inl

end OptimalEvenEdgePath

end PaperLib.PerfectGraph
