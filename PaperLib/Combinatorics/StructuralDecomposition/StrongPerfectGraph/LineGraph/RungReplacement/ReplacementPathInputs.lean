/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# The path that replaces a rung

This file builds the path that replaces a rung in each of the four attachment patterns given by the
small attachment theorem. It checks that the path meets the old appearance only inside the old rung
and attaches to the rest exactly at the two end cliques.

## Main results

* `rung_splice_replacement_path`: the replacing path in the first pattern
* `replacement_path_of_end_attachments`: the replacing path in the second pattern
* `replacement_path_of_single_vertex`: the replacing path in the third pattern
* `replacement_path_of_single_vertex_rung`: the replacing path in the fourth pattern

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Reading a list at two equal indices gives the same entry. -/
private theorem idxeq (l : List V) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

/-- **Two induced paths joined at a single edge form an induced path.**

`A` ends at `a`, `B` starts at `b`, the two are vertex-disjoint, and the only edge of `G`
between them is `ab`.  Then `A ++ B` is again an induced path. -/
private theorem isPathList_append {A B : List V} {a b : V}
    (hA : IsPathList G A) (hB : IsPathList G B)
    (hdisj : ∀ x ∈ A, x ∉ B)
    (ha : A.getLast? = some a) (hb : B.head? = some b)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, (G.Adj x y ↔ (x = a ∧ y = b))) :
    IsPathList G (A ++ B) := by
  have hAne : A ≠ [] := hA.ne_nil
  have hBne : B ≠ [] := hB.ne_nil
  have hApos : 0 < A.length := List.length_pos_iff.mpr hAne
  have hBpos : 0 < B.length := List.length_pos_iff.mpr hBne
  have haA : A[A.length - 1]'(by omega) = a := getElem_last_of_getLast? ha hApos
  have hbB : B[0]'hBpos = b := getElem_zero_of_head? hb hBpos
  have hlen : (A ++ B).length = A.length + B.length := by simp
  refine ⟨by simp [hAne], ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hA.nodup, hB.nodup, by intro x hx y hy hxy; exact hdisj x hx (hxy ▸ hy)⟩
  · intro i j hi hj
    rw [hlen] at hi hj
    by_cases hiA : i < A.length
    · by_cases hjA : j < A.length
      · rw [List.getElem_append_left hiA, List.getElem_append_left hjA]
        exact hA.adj_iff hiA hjA
      · push Not at hjA
        rw [List.getElem_append_left hiA, List.getElem_append_right hjA]
        rw [hcross _ (List.getElem_mem hiA) _ (List.getElem_mem (by omega))]
        constructor
        · rintro ⟨h1, h2⟩
          left
          have hi' : i = A.length - 1 := by
            have := hA.nodup.getElem_inj_iff (hi := hiA)
                (hj := show A.length - 1 < A.length by omega)
            exact this.mp (by rw [h1, haA])
          have hj' : j - A.length = 0 := by
            have := hB.nodup.getElem_inj_iff (hi := show j - A.length < B.length by omega)
              (hj := hBpos)
            exact this.mp (by rw [h2, hbB])
          omega
        · rintro (h | h)
          · have hj' : j = A.length := by omega
            constructor
            · rw [← haA]; congr 1; omega
            · rw [← hbB]; congr 1; omega
          · omega
    · push Not at hiA
      by_cases hjA : j < A.length
      · rw [List.getElem_append_right hiA, List.getElem_append_left hjA]
        rw [SimpleGraph.adj_comm]
        rw [hcross _ (List.getElem_mem hjA) _ (List.getElem_mem (by omega))]
        constructor
        · rintro ⟨h1, h2⟩
          right
          have hj' : j = A.length - 1 := by
            have := hA.nodup.getElem_inj_iff (hi := hjA)
                (hj := show A.length - 1 < A.length by omega)
            exact this.mp (by rw [h1, haA])
          have hi' : i - A.length = 0 := by
            have := hB.nodup.getElem_inj_iff (hi := show i - A.length < B.length by omega)
              (hj := hBpos)
            exact this.mp (by rw [h2, hbB])
          omega
        · rintro (h | h)
          · omega
          · have hi' : i = A.length := by omega
            constructor
            · rw [← haA]; congr 1; omega
            · rw [← hbB]; congr 1; omega
      · push Not at hjA
        rw [List.getElem_append_right hiA, List.getElem_append_right hjA]
        rw [hB.adj_iff (i := i - A.length) (j := j - A.length) (by omega) (by omega)]
        omega

/-- If `p` sees a vertex of `Q` other than its first vertex `r₁`, then there is a last index
`k > 0` of `Q` whose vertex `p` sees. -/
private theorem exists_last_adj_index {Q : List V} {r₁ p : V} (hQpos : 0 < Q.length)
    (hQ0 : Q[0]'hQpos = r₁) (hc2 : ∃ x ∈ {y : V | y ∈ Q} \ {r₁}, G.Adj p x) :
    ∃ (k : ℕ) (hk : k < Q.length), 0 < k ∧ G.Adj p (Q[k]'hk) ∧
      ∀ i : ℕ, k < i → ∀ h : i < Q.length, ¬ G.Adj p (Q[i]'h) := by
  classical
  obtain ⟨x₀, hx₀Q, hx₀adj⟩ := hc2
  obtain ⟨j₀, hj₀, hj₀x⟩ := List.mem_iff_getElem.mp hx₀Q.1
  have hj₀pos : 0 < j₀ := by
    rcases Nat.eq_zero_or_pos j₀ with rfl | h
    · exact absurd (hj₀x.symm.trans hQ0) hx₀Q.2
    · exact h
  set Pred : ℕ → Prop := fun i => ∃ h : i < Q.length, G.Adj p (Q[i]'h) with hPred
  have hPj₀ : Pred j₀ := ⟨hj₀, by rw [hj₀x]; exact hx₀adj⟩
  set k : ℕ := Nat.findGreatest Pred (Q.length - 1) with hk
  have hkP : Pred k := Nat.findGreatest_spec (m := j₀) (by omega) hPj₀
  have hkle : k ≤ Q.length - 1 := Nat.findGreatest_le _
  have hkpos : 0 < k := lt_of_lt_of_le hj₀pos (Nat.le_findGreatest (by omega) hPj₀)
  obtain ⟨hklt, hkadj⟩ := hkP
  refine ⟨k, hklt, hkpos, hkadj, ?_⟩
  intro i hi h hadj
  exact Nat.findGreatest_is_greatest hi (by omega) ⟨h, hadj⟩

/-- The last step of `rung_splice_replacement_path`. Let `Q[k]` be the last vertex of `Q` that `p₂`
sees. Then `P` followed by the part of `Q` from `Q[k]` is a path from `p₁` to `r₂` with the required
properties. The two pieces are disjoint, since `P` avoids `K` and `Q` lies in `K`, and the only edge
between them is `p₂ Q[k]`. -/
private theorem rung_splice_of_last_neighbour {V : Type*} {G : SimpleGraph V} {K N₁ N₂ : Set V}
    {Q : List V} (hQpos : 0 < Q.length) {r₁ r₂ : V} (hQ : IsPathFrom G Q r₁ r₂)
    (hQK : ∀ x ∈ Q, x ∈ K) (hr₁Q : N₁ ∩ {x : V | x ∈ Q} = {r₁})
    (hbdry : ∀ x ∈ Q, ∀ y ∈ K, y ∉ Q → (G.Adj x y ↔ x = r₁ ∧ y ∈ N₁ ∨ x = r₂ ∧ y ∈ N₂)) {P : List V}
    {p₁ p₂ : V} (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K)
    (hc1 : ∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) (hc2 : ∃ x ∈ {y : V | y ∈ Q} \ {r₁}, G.Adj p₂ x)
    (hc3 : ∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y → x = p₁ ∧ y ∈ N₁ \ {r₁} ∨ x = p₂ ∧ y ∈ {z :
      V | z ∈ Q} \ {r₁}) (hQ0 : Q[0] = r₁) (hQlast : Q[Q.length - 1] = r₂) {k : ℕ}
    (hklt : k < Q.length) (hkpos : 0 < k) (hkadj : G.Adj p₂ Q[k])
    (hkmax : ∀ (i : ℕ), k < i → ∀ (h : i < Q.length), ¬G.Adj p₂ Q[i])
    (hBpath : IsPathList G (List.drop k Q)) (hBhead : (List.drop k Q).head? = some Q[k])
    (hBsub : ∀ x ∈ List.drop k Q, x ∈ Q)
    (hBmem : ∀ (i : ℕ) (h : i < Q.length), k ≤ i → Q[i] ∈ List.drop k Q)
    (hBidx : ∀ x ∈ List.drop k Q, ∃ (i : ℕ) (h : i < Q.length), k ≤ i ∧ x = Q[i])
    (hnotr₁ : r₁ ∉ List.drop k Q) :
    ∃ (R' : List V), IsPathFrom G R' p₁ r₂ ∧ (∀ x ∈ R', x ∈ K → x ∈ Q) ∧ p₁ ∈ R' ∧ r₂ ∈ R' ∧
      ∀ x ∈ R', ∀ y ∈ K, y ∉ Q → (G.Adj x y ↔ x = p₁ ∧ y ∈ N₁ \ {r₁} ∨ x = r₂ ∧ y ∈ N₂ \ {r₂}) := by
  -- the two pieces are disjoint, because `P` avoids `K` and the rung lies inside `K`
  have hdisjAB : ∀ x ∈ P, x ∉ Q.drop k := fun x hx hcon => hPK x hx (hQK x (hBsub x hcon))
  -- the only edge between them is `p₂ Q[k]`
  have hcross : ∀ x ∈ P, ∀ y ∈ Q.drop k, (G.Adj x y ↔ (x = p₂ ∧ y = Q[k]'hklt)) := by
    intro x hx y hy
    constructor
    · intro hadj
      obtain ⟨i, hi, hki, rfl⟩ := hBidx y hy
      have hyner₁ : (Q[i]'hi) ≠ r₁ := by
        intro hcon
        have : i = 0 := hQ.nodup.getElem_inj_iff.mp (hcon.trans hQ0.symm)
        omega
      rcases hc3 x hx _ (hQK _ (List.getElem_mem hi)) hyner₁ hadj with ⟨hxp, hyN⟩ | ⟨hxp, -⟩
      · exact absurd (show (Q[i]'hi) = r₁ from by
          have : (Q[i]'hi) ∈ N₁ ∩ {z : V | z ∈ Q} := ⟨hyN.1, List.getElem_mem hi⟩
          rw [hr₁Q] at this; exact this) hyner₁
      · subst hxp
        have hik : i ≤ k := by
          by_contra hcon
          exact hkmax i (by omega) hi hadj
        have : i = k := by omega
        subst this
        exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact hkadj
  -- the spliced path
  refine ⟨P ++ Q.drop k, ⟨isPathList_append hP.isPathList hBpath hdisjAB hP.getLast?_eq hBhead
      hcross, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, tl, hPcons⟩ : ∃ u tl, P = u :: tl := by
      cases P with
      | nil => exact absurd rfl hP.ne_nil
      | cons u tl => exact ⟨u, tl, rfl⟩
    have hhd : P.head? = some p₁ := hP.head?_eq
    rw [hPcons] at hhd ⊢
    simpa using hhd
  · have hdropne : Q.drop k ≠ [] := by
      rw [List.drop_eq_getElem_cons hklt]; exact List.cons_ne_nil _ _
    have hdlen : (Q.drop k).length = Q.length - k := by simp
    rw [List.getLast?_append_of_ne_nil P hdropne, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show (Q.drop k).length - 1 < (Q.drop k).length by omega)]
    have hval : (Q.drop k)[(Q.drop k).length - 1]'(by omega) = r₂ := by
      rw [List.getElem_drop, idxeq Q (k + ((Q.drop k).length - 1)) (Q.length - 1)
        (by omega) (by omega) (by omega)]
      exact hQlast
    rw [hval]
  · intro x hx hxK
    rcases List.mem_append.mp hx with h | h
    · exact absurd hxK (hPK x h)
    · exact hBsub x h
  · exact List.mem_append.mpr (Or.inl (List.mem_of_mem_head? hP.head?_eq))
  · refine List.mem_append.mpr (Or.inr ?_)
    have := hBmem (Q.length - 1) (by omega) (by omega)
    rwa [hQlast] at this
  · intro x hx y hyK hyQ
    have hyner₁ : y ≠ r₁ := fun hc => hyQ (hc ▸ List.mem_of_mem_head? hQ.head?_eq)
    have hyner₂ : y ≠ r₂ := fun hc => hyQ (hc ▸ List.mem_of_mem_getLast? hQ.getLast?_eq)
    rcases List.mem_append.mp hx with h | h
    · have hxK : x ∉ K := hPK x h
      constructor
      · intro hadj
        rcases hc3 x h y hyK hyner₁ hadj with hcase | hcase
        · exact Or.inl hcase
        · exact absurd hcase.2.1 hyQ
      · rintro (⟨hc, hy⟩ | ⟨hc, -⟩)
        · rw [hc]; exact hc1 y hy
        · exact absurd (hQK r₂ (List.mem_of_mem_getLast? hQ.getLast?_eq)) (hc ▸ hxK)
    · have hxQ : x ∈ Q := hBsub x h
      have hxner₁ : x ≠ r₁ := fun hc => hnotr₁ (hc ▸ h)
      have hxK : x ∈ K := hQK x hxQ
      rw [hbdry x hxQ y hyK hyQ]
      constructor
      · rintro (⟨hc, -⟩ | ⟨hc, hy⟩)
        · exact absurd hc hxner₁
        · exact Or.inr ⟨hc, hy, hyner₂⟩
      · rintro (⟨hc, -⟩ | ⟨hc, hy⟩)
        · exact absurd (hc ▸ hxK) (hPK p₁ (List.mem_of_mem_head? hP.head?_eq))
        · exact Or.inr ⟨hc, hy.1⟩

/-- In the first pattern, the path `P` sees the clique remainder at one end and the old rung `Q` at
the other. Walking along `P` and then along `Q` from the last rung vertex seen gives a replacement
path that meets the appearance only in `Q` and attaches to the rest exactly at `N₁ \ {r₁}` and `N₂ \
{r₂}`. -/
theorem rung_splice_replacement_path (K N₁ N₂ : Set V)
    (Q : List V) (r₁ r₂ : V) (hQ : IsPathFrom G Q r₁ r₂) (hQK : ∀ x ∈ Q, x ∈ K)
    (hr₁Q : N₁ ∩ {x : V | x ∈ Q} = {r₁})
    (hbdry : ∀ x ∈ Q, ∀ y ∈ K, y ∉ Q →
      (G.Adj x y ↔ (x = r₁ ∧ y ∈ N₁) ∨ (x = r₂ ∧ y ∈ N₂)))
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K)
    (hc1 : ∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x)
    (hc2 : ∃ x ∈ {y : V | y ∈ Q} \ {r₁}, G.Adj p₂ x)
    (hc3 : ∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ Q} \ {r₁})) :
    ∃ R' : List V, IsPathFrom G R' p₁ r₂ ∧ (∀ x ∈ R', x ∈ K → x ∈ Q) ∧
      p₁ ∈ R' ∧ r₂ ∈ R' ∧
      (∀ x ∈ R', ∀ y ∈ K, y ∉ Q →
        (G.Adj x y ↔ (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = r₂ ∧ y ∈ N₂ \ {r₂}))) := by
  classical
  have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQ.ne_nil
  have hQ0 : Q[0]'hQpos = r₁ := getElem_zero_of_head? hQ.head?_eq hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = r₂ := getElem_last_of_getLast? hQ.getLast?_eq
      (by omega)
  -- the *last* rung vertex that `p₂` sees
  obtain ⟨k, hklt, hkpos, hkadj, hkmax⟩ := exists_last_adj_index hQpos hQ0 hc2
  -- the tail of the rung starting at that vertex
  have hBpath : IsPathList G (Q.drop k) := isPathList_drop hQ.isPathList hklt
  have hBhead : (Q.drop k).head? = some (Q[k]'hklt) := by
    rw [List.drop_eq_getElem_cons hklt]; rfl
  have hBsub : ∀ x ∈ Q.drop k, x ∈ Q := fun x hx => (List.drop_subset _ _) hx
  have hBmem : ∀ (i : ℕ) (h : i < Q.length), k ≤ i → (Q[i]'h) ∈ Q.drop k := by
    intro i h hki
    have : (Q.drop k)[i - k]'(by simp only [List.length_drop]; omega) = Q[i]'h := by
      rw [List.getElem_drop]
      congr 1
      omega
    exact this ▸ List.getElem_mem _
  have hBidx : ∀ x ∈ Q.drop k, ∃ (i : ℕ) (h : i < Q.length), k ≤ i ∧ x = Q[i]'h := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_drop] at hi
    refine ⟨k + i, by omega, by omega, ?_⟩
    rw [← hix, List.getElem_drop]
  have hnotr₁ : r₁ ∉ Q.drop k := by
    intro hcon
    obtain ⟨i, hi, hki, hix⟩ := hBidx r₁ hcon
    have : (0 : ℕ) = i := hQ.nodup.getElem_inj_iff.mp (hQ0.trans hix)
    omega
  exact rung_splice_of_last_neighbour hQpos hQ hQK hr₁Q hbdry hP hPK hc1 hc2 hc3 hQ0 hQlast hklt
    hkpos hkadj hkmax hBpath hBhead hBsub hBmem hBidx hnotr₁

/-! ### The replacement input in the three cases where `R'` is `P` -/

/-- In the second pattern, the path `P` itself replaces the rung. The extra edges `p₁r₁` and `p₂r₂`
do not matter once only the part of the appearance off the old rung is considered. -/
theorem replacement_path_of_end_attachments (K N₁ N₂ : Set V) (Q : List V) (r₁ r₂ : V)
    (hQ : IsPathFrom G Q r₁ r₂)
    (P : List V) (p₁ p₂ : V) (hPK : ∀ x ∈ P, x ∉ K)
    (h1 : ∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) (h2 : ∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x)
    (h3 : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂}) ∨
      (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) :
    (∀ x ∈ P, x ∈ K → x ∈ Q) ∧
      (∀ x ∈ P, ∀ y ∈ K, y ∉ Q →
        (G.Adj x y ↔ (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂}))) := by
  have hr₁Q : r₁ ∈ Q := List.mem_of_mem_head? hQ.head?_eq
  have hr₂Q : r₂ ∈ Q := List.mem_of_mem_getLast? hQ.getLast?_eq
  refine ⟨fun x hx hxK => absurd hxK (hPK x hx), ?_⟩
  intro x hx y hyK hyQ
  constructor
  · intro hadj
    rcases h3 x hx y hyK hadj with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h.2 ▸ hr₁Q) hyQ
    · exact absurd (h.2 ▸ hr₂Q) hyQ
  · rintro (⟨hc, hy⟩ | ⟨hc, hy⟩)
    · rw [hc]; exact h1 y hy
    · rw [hc]; exact h2 y hy

/-- In the third pattern, the path is a single vertex complete to both clique remainders, and it
replaces the rung. -/
theorem replacement_path_of_single_vertex (K N₁ N₂ : Set V) (Q : List V) (r₁ r₂ : V)
    (hQ : IsPathFrom G Q r₁ r₂)
    (P : List V) (p₁ : V) (hP : IsPathFrom G P p₁ p₁) (hPK : ∀ x ∈ P, x ∉ K)
    (h1 : ∀ x ∈ (N₁ ∪ N₂) \ {r₁, r₂}, G.Adj p₁ x)
    (h2 : ∀ y ∈ K, G.Adj p₁ y → y ∈ N₁ ∪ N₂ ∪ {z : V | z ∈ Q}) :
    P = [p₁] ∧ (∀ x ∈ P, x ∈ K → x ∈ Q) ∧
      (∀ x ∈ P, ∀ y ∈ K, y ∉ Q →
        (G.Adj x y ↔ (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₁ ∧ y ∈ N₂ \ {r₂}))) := by
  have hr₁Q : r₁ ∈ Q := List.mem_of_mem_head? hQ.head?_eq
  have hr₂Q : r₂ ∈ Q := List.mem_of_mem_getLast? hQ.getLast?_eq
  have hlen : pathLength P = 0 := by
    by_contra hcon
    exact isPathFrom_ends_ne hP (by omega) rfl
  have hP1 : P.length = 1 := by
    have := length_eq_pathLength_add_one hP.isPathList
    omega
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hP1
  have hup : u = p₁ := by
    have := hP.head?_eq
    rw [hu] at this
    simpa using this
  have hPeq : P = [p₁] := by rw [hu, hup]
  refine ⟨hPeq, fun x hx hxK => absurd hxK (hPK x hx), ?_⟩
  intro x hx y hyK hyQ
  have hxp : x = p₁ := by rw [hPeq] at hx; simpa using hx
  subst hxp
  have hyner₁ : y ≠ r₁ := fun hc => hyQ (hc ▸ hr₁Q)
  have hyner₂ : y ≠ r₂ := fun hc => hyQ (hc ▸ hr₂Q)
  constructor
  · intro hadj
    rcases h2 y hyK hadj with (hy | hy) | hy
    · exact Or.inl ⟨rfl, hy, hyner₁⟩
    · exact Or.inr ⟨rfl, hy, hyner₂⟩
    · exact absurd hy hyQ
  · rintro (⟨-, hy⟩ | ⟨-, hy⟩)
    · exact h1 y ⟨Or.inl hy.1, by rintro (hc | hc); exacts [hyner₁ hc, hyner₂ hc]⟩
    · exact h1 y ⟨Or.inr hy.1, by rintro (hc | hc); exacts [hyner₁ hc, hyner₂ hc]⟩

/-- In the fourth pattern, the two ends of the old rung coincide, so the old rung is a single vertex
of even length, and the path replaces it. -/
theorem replacement_path_of_single_vertex_rung (K N₁ N₂ : Set V) (Q : List V) (r₁ r₂ : V)
    (hQ : IsPathFrom G Q r₁ r₂) (hr : r₁ = r₂)
    (P : List V) (p₁ p₂ : V) (hPK : ∀ x ∈ P, x ∉ K)
    (h1 : ∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) (h2 : ∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x)
    (h3 : ∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂})) :
    Even (pathLength Q) ∧ (∀ x ∈ P, x ∈ K → x ∈ Q) ∧
      (∀ x ∈ P, ∀ y ∈ K, y ∉ Q →
        (G.Adj x y ↔ (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂}))) := by
  have hr₁Q : r₁ ∈ Q := List.mem_of_mem_head? hQ.head?_eq
  have hQlen : pathLength Q = 0 := by
    by_contra hcon
    exact isPathFrom_ends_ne hQ (by omega) hr
  refine ⟨by rw [hQlen]; exact Even.zero, fun x hx hxK => absurd hxK (hPK x hx), ?_⟩
  intro x hx y hyK hyQ
  have hyner₁ : y ≠ r₁ := fun hc => hyQ (hc ▸ hr₁Q)
  constructor
  · exact fun hadj => h3 x hx y hyK hyner₁ hadj
  · rintro (⟨hc, hy⟩ | ⟨hc, hy⟩)
    · rw [hc]; exact h1 y hy
    · rw [hc]; exact h2 y hy

end PaperLib.PerfectGraph
