/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.CyclicPositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.IndexedConfig
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.TransitionArcs
import Mathlib.Tactic.TypeStar

/-!
# Reading the rim by index

In the last step of the attachment theorem for odd wheels, the rim is read as `q d`, the vertex at
cyclic position `b + d`, so that `p₁ = q 0`. The path is read as `f t`, and `f₁-⋯-f_k` is the part
of it outside the rim. This file gives the basic facts about these readings, and builds the two
holes through `f₁-⋯-f_k` and the rim.

## Main definitions

* `attachingPath`: the path `f₁-⋯-f_k`

## Main results

* `first_side_isHoleList`: the first hole
* `second_side_isHoleList`: the second hole
* `rimReader_consecutive_of_adj`: adjacent rim vertices are consecutive
* `exists_four_vertexComplete_of_isWheel`: four complete rim vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*}
variable {G : SimpleGraph V} {C : List V} {Y : Set V} {P : List V} {q f : ℕ → V} {b a c k : ℕ}

/-! ### Reading the configuration -/

/-- The vertex `q t` is the rim vertex at cyclic position `b + t`. -/
theorem rimReader_eq_cyc (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp : 0 < C.length)
    (t : ℕ) :
    q t = cyc C hp (b + t) := by
  have h := hs.qdef t
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hp)] at h
  simp only [cyc]
  exact (Option.some_injective _ h).symm

/-- `f t` is the `t`-th vertex of `P`. -/
private theorem f_eq (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (t : ℕ) (ht : t <
    P.length) :
    P[t]'ht = f t := by
  have h := hs.fdef t ht
  rw [List.getElem?_eq_getElem ht] at h
  exact Option.some_injective _ h

/-- The map `f` is injective on the positions of `P`. -/
theorem pathReader_inj [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) {s t : ℕ}
    (hsl : s < P.length)
    (htl : t < P.length)
    (h : f s = f t) : s = t := by
  classical
  have := Fintype.ofFinite V
  have hnd : P.Nodup := path_nodup hs.path
  have : P[s]'hsl = P[t]'htl := by rw [f_eq hs s hsl, f_eq hs t htl]; exact h
  exact (List.Nodup.getElem_inj_iff hnd).mp this

/-- The path `f₁-⋯-f_k`, cut out of `P`. -/
noncomputable def attachingPath (P : List V) (k : ℕ) : List V := (P.drop 1).take (k - 1 + 1)

/-- The path `f₁-⋯-f_k` has `k` vertices. -/
theorem attachingPath_length (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) :
    (attachingPath P k).length = k := by
  have hk := hs.klb
  have hlen := hs.plen
  rw [attachingPath, length_slice P (show (1:ℕ) ≤ k by omega) (show k < P.length by omega)]
  omega

/-- The list `f₁-⋯-f_k` is a path from `f 1` to `f k`. -/
theorem attachingPath_isPathFrom [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) :
    IsPathFrom G (attachingPath P k) (f 1) (f k) := by
  classical
  have := Fintype.ofFinite V
  have hk := hs.klb
  have hlen := hs.plen
  have h := isPathFrom_slice hs.path (show (1:ℕ) < k by omega)
    (show k < P.length by omega)
  rw [f_eq hs 1 (by omega), f_eq hs k (by omega)] at h
  exact h

/-- A vertex lies on `f₁-⋯-f_k` if and only if it is `f t` for some `t` with `1 ≤ t ≤ k`. -/
theorem mem_attachingPath [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) {x
    : V} :
    x ∈ attachingPath P k ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ f t = x := by
  classical
  have := Fintype.ofFinite V
  have hk := hs.klb
  have hlen := hs.plen
  rw [attachingPath, mem_slice_iff P (show (1:ℕ) ≤ k by omega) (show k < P.length by omega)]
  constructor
  · rintro ⟨t, ht, h1, h2, rfl⟩
    exact ⟨t, h1, h2, (f_eq hs t ht).symm⟩
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨t, by omega, h1, h2, f_eq hs t (by omega)⟩

/-- The rim is a hole. -/
theorem rim_isHoleList (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) : IsHoleList G C :=
    hs.wheel.isHoleList

/-- The rim has at least six vertices. -/
theorem six_le_rim_length (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) : 6 ≤ C.length :=
    hs.wheel.six_le_holeLength

/-- Every `q t` is a vertex of the rim. -/
theorem rimReader_mem [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp : 0 <
    C.length) (t : ℕ) : q t ∈ C :=
    by
  classical
  have := Fintype.ofFinite V
  rw [rimReader_eq_cyc hs hp t]; exact cyc_mem hp _

/-- The vertices `q s` and `q t` are equal when `s` and `t` agree modulo the rim length. -/
theorem rimReader_congr [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp : 0 <
    C.length) {s t : ℕ}
    (h : s % C.length = t % C.length) : q s = q t := by
  classical
  have := Fintype.ofFinite V
  rw [rimReader_eq_cyc hs hp s, rimReader_eq_cyc hs hp t]
  refine cyc_congr hp ?_
  exact Nat.ModEq.add_left b h

/-- The map `q` is injective on positions below the rim length. -/
theorem rimReader_inj [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp : 0 <
    C.length) {s t : ℕ}
    (hsn : s < C.length) (htn : t < C.length) (h : q s = q t) : s = t := by
  classical
  have := Fintype.ofFinite V
  rw [rimReader_eq_cyc hs hp s, rimReader_eq_cyc hs hp t] at h
  have h' : s % C.length = t % C.length :=
    Nat.ModEq.add_left_cancel' b (cyc_inj (rim_isHoleList hs) hp h)
  rwa [Nat.mod_eq_of_lt hsn, Nat.mod_eq_of_lt htn] at h'

/-- `q 0` is the only rim neighbour of `f 1`. -/
private theorem f1_adj_iff [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp :
    0 < C.length) {d : ℕ}
    (hd : d < C.length) : G.Adj (f 1) (q d) ↔ d = 0 := by
  classical
  have := Fintype.ofFinite V
  rw [hs.adjFst (q d) (rimReader_mem hs hp d)]
  constructor
  · intro h; exact rimReader_inj hs hp hd hp h
  · rintro rfl; rfl

/-- Every rim neighbour of `f_k` sits at a cyclic position between `a` and `c`. -/
theorem last_adj_index_range (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) {d : ℕ}
    (hd : d < C.length) (hadj : G.Adj (f k) (q d)) : a ≤ d ∧ d ≤ c := by
  constructor
  · by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact hs.notAdjLstBase hadj
    · exact hs.minSpec d hd0 hcon hadj
  · by_contra hcon
    push Not at hcon
    exact hs.maxSpec d hcon hd hadj

/-- Distinct positions of `P` carry distinct vertices. -/
theorem pathReader_ne [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) {s t : ℕ}
    (hsl : s < P.length)
    (htl : t < P.length)
    (h : s ≠ t) : f s ≠ f t := by
  classical
  have := Fintype.ofFinite V
  exact fun he =>
        h (pathReader_inj hs hsl htl he)

/-! ### The two holes `H₁` and `H₂` -/

/-- The cycle made of `f₁-⋯-f_k` and the rim arc from `q a` back to `q 0` is a hole. -/
theorem first_side_isHoleList [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp
    : 0 < C.length) :
    IsHoleList G (attachingPath P k ++ (cycArc C hp b (a + 1)).reverse) := by
  classical
  have := Fintype.ofFinite V
  have hk := hs.klb
  have hlen := hs.plen
  refine hole_of_path_and_arc (rim_isHoleList hs) hp hs.alb hs.aub
    (attachingPath_isPathFrom hs) (by rw [attachingPath_length hs]; exact hs.klb) ?_ ?_
  · intro z hz
    obtain ⟨t, h1, h2, rfl⟩ := (mem_attachingPath hs).mp hz
    exact hs.fnotC t h1 h2
  · intro z hz t ht
    obtain ⟨m, hm1, hm2, rfl⟩ := (mem_attachingPath hs).mp hz
    have haub := hs.aub
    have htn : t < C.length := by omega
    rw [← rimReader_eq_cyc hs hp t]
    have h1k : (1 : ℕ) ≠ k := by omega
    by_cases hm : m = 1
    · subst hm
      rw [f1_adj_iff hs hp htn]
      constructor
      · intro h; exact Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨he, -⟩)
        · exact h
        · exact absurd (pathReader_inj hs (by omega) (by omega) he) h1k
    · by_cases hmk : m = k
      · subst hmk
        constructor
        · intro hadj
          refine Or.inr ⟨rfl, ?_⟩
          by_contra hne
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · exact hs.notAdjLstBase hadj
          · exact hs.minSpec t ht0 (by omega) hadj
        · rintro (⟨he, -⟩ | ⟨-, rfl⟩)
          · exact absurd (pathReader_inj hs (by omega) (by omega) he) (fun h => h1k h.symm)
          · exact hs.adjLstMin
      · constructor
        · intro hadj
          exact absurd hadj (hs.adjMid m (by omega) (by omega) _ (rimReader_mem hs hp t))
        · rintro (⟨he, -⟩ | ⟨he, -⟩)
          · exact absurd (pathReader_inj hs (by omega) (by omega) he) hm
          · exact absurd (pathReader_inj hs (by omega) (by omega) he) hmk

/-- The cycle made of `f_k-⋯-f₁` and the rim arc from `q 0` back to `q c`, going the other way round
the rim, is a hole. -/
theorem second_side_isHoleList [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k)
    (hp : 0 < C.length) :
    IsHoleList G ((attachingPath P k).reverse ++ (cycArc C hp (b + c) (C.length - c +
        1)).reverse) := by
  classical
  have := Fintype.ofFinite V
  have hk := hs.klb
  have hlen := hs.plen
  have hclb := hs.clb
  have hcub := hs.cub
  have hn := six_le_rim_length hs
  refine hole_of_path_and_arc (rim_isHoleList hs) hp
    (show 1 ≤ C.length - c by omega) (show C.length - c + 2 ≤ C.length by omega)
    (isPathFrom_reverse (attachingPath_isPathFrom hs))
    (by rw [List.length_reverse, attachingPath_length hs]; exact hs.klb) ?_ ?_
  · intro z hz
    rw [List.mem_reverse] at hz
    obtain ⟨t, h1, h2, rfl⟩ := (mem_attachingPath hs).mp hz
    exact hs.fnotC t h1 h2
  · intro z hz t ht
    rw [List.mem_reverse] at hz
    obtain ⟨m, hm1, hm2, rfl⟩ := (mem_attachingPath hs).mp hz
    have hqe : cyc C hp (b + c + t) = q (c + t) := by
      rw [rimReader_eq_cyc hs hp (c + t), ← Nat.add_assoc]
    rw [hqe]
    have h1k : (1 : ℕ) ≠ k := by omega
    by_cases hm : m = 1
    · subst hm
      constructor
      · intro hadj
        refine Or.inr ⟨rfl, ?_⟩
        by_contra hne
        have hlt : c + t < C.length := by omega
        have := (f1_adj_iff hs hp hlt).mp hadj
        omega
      · rintro (⟨he, -⟩ | ⟨-, rfl⟩)
        · exact absurd (pathReader_inj hs (by omega) (by omega) he) h1k
        · have hct : c + (C.length - c) = C.length := by omega
          rw [hct, rimReader_congr hs hp (show C.length % C.length = 0 % C.length by simp)]
          exact ((f1_adj_iff hs hp hp).mpr rfl)
    · by_cases hmk : m = k
      · subst hmk
        constructor
        · intro hadj
          refine Or.inl ⟨rfl, ?_⟩
          by_contra hne
          have ht0 : 0 < t := by omega
          by_cases hfull : c + t = C.length
          · rw [hfull, rimReader_congr hs hp (show C.length % C.length = 0 % C.length by simp)]
              at hadj
            exact hs.notAdjLstBase hadj
          · exact hs.maxSpec (c + t) (by omega) (by omega) hadj
        · rintro (⟨-, rfl⟩ | ⟨he, -⟩)
          · rw [Nat.add_zero]; exact hs.adjLstMax
          · exact absurd (pathReader_inj hs (by omega) (by omega) he) (fun h => h1k h.symm)
      · constructor
        · intro hadj
          exact absurd hadj (hs.adjMid m (by omega) (by omega) _ (rimReader_mem hs hp (c + t)))
        · rintro (⟨he, -⟩ | ⟨he, -⟩)
          · exact absurd (pathReader_inj hs (by omega) (by omega) he) hmk
          · exact absurd (pathReader_inj hs (by omega) (by omega) he) hm

/-- The vertices of the first hole are the `f t` with `1 ≤ t ≤ k` and the `q d` with `d ≤ a`. -/
theorem mem_first_side_hole [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp :
    0 < C.length) {x : V} :
    x ∈ (attachingPath P k ++ (cycArc C hp b (a + 1)).reverse) ↔
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ f t = x) ∨ (∃ d : ℕ, d ≤ a ∧ q d = x) := by
  classical
  have := Fintype.ofFinite V
  rw [List.mem_append, List.mem_reverse, mem_attachingPath hs, mem_cycArc hp]
  constructor
  · rintro (h | ⟨t, ht, hte⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, by omega, by rw [rimReader_eq_cyc hs hp t]; exact hte⟩
  · rintro (h | ⟨d, hd, hde⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d, by omega, by rw [← rimReader_eq_cyc hs hp d]; exact hde⟩

/-- The vertices of the second hole are the `f t` with `1 ≤ t ≤ k` and the `q d` with `c ≤ d` up to
the rim length. -/
theorem mem_second_side_hole [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp
    : 0 < C.length) {x : V} :
    x ∈ ((attachingPath P k).reverse ++ (cycArc C hp (b + c) (C.length - c + 1)).reverse) ↔
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ f t = x) ∨ (∃ d : ℕ, c ≤ d ∧ d ≤ C.length ∧ q d = x) := by
  classical
  have := Fintype.ofFinite V
  have hcub := hs.cub
  rw [List.mem_append, List.mem_reverse, List.mem_reverse, mem_attachingPath hs, mem_cycArc hp]
  constructor
  · rintro (h | ⟨t, ht, hte⟩)
    · exact Or.inl h
    · refine Or.inr ⟨c + t, by omega, by omega, ?_⟩
      rw [rimReader_eq_cyc hs hp (c + t), ← Nat.add_assoc]
      exact hte
  · rintro (h | ⟨d, hd1, hd2, hde⟩)
    · exact Or.inl h
    · refine Or.inr ⟨d - c, by omega, ?_⟩
      rw [show b + c + (d - c) = b + d by omega, ← rimReader_eq_cyc hs hp d]
      exact hde

/-- Two rim vertices are adjacent only when their cyclic positions are consecutive. -/
theorem rimReader_consecutive_of_adj [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c
    k) (hp : 0 < C.length) {d e : ℕ}
    (hd : d < C.length) (he : e < C.length) (hadj : G.Adj (q d) (q e)) :
    e = (d + 1) % C.length ∨ d = (e + 1) % C.length := by
  classical
  have := Fintype.ofFinite V
  rw [rimReader_eq_cyc hs hp d, rimReader_eq_cyc hs hp e, cyc_adj (rim_isHoleList hs) hp] at hadj
  rcases hadj with h | h
  · left
    have h1 : (b + e) ≡ (b + (d + 1)) [MOD C.length] := by rw [← Nat.add_assoc]; exact h
    have h2 : e ≡ d + 1 [MOD C.length] := Nat.ModEq.add_left_cancel' b h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt he] at h2
    exact h2
  · right
    have h1 : (b + d) ≡ (b + (e + 1)) [MOD C.length] := by rw [← Nat.add_assoc]; exact h
    have h2 : d ≡ e + 1 [MOD C.length] := Nat.ModEq.add_left_cancel' b h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hd] at h2
    exact h2

/-- Every rim vertex is `q d` for some `d` below the rim length. -/
theorem exists_rimReader_eq [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp :
    0 < C.length) {w : V}
    (hw : w ∈ C) :
    ∃ d : ℕ, d < C.length ∧ q d = w := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨t, ht, hte⟩ := exists_offset_cyc hp b hw
  exact ⟨t, ht, by rw [rimReader_eq_cyc hs hp t]; exact hte⟩

/-- The two disjoint `Y`-complete edges of a wheel give four distinct `Y`-complete rim vertices. -/
theorem exists_four_vertexComplete_of_isWheel {G : SimpleGraph V} {C : List V} {Y : Set V} (hw :
    IsWheel G C Y) :
    ∃ A B D E : V, A ∈ C ∧ B ∈ C ∧ D ∈ C ∧ E ∈ C ∧
      VertexComplete G A Y ∧ VertexComplete G B Y ∧ VertexComplete G D Y ∧
      VertexComplete G E Y ∧
      A ≠ B ∧ A ≠ D ∧ A ≠ E ∧ B ≠ D ∧ B ≠ E ∧ D ≠ E := by
  obtain ⟨A, B, D, E, hA, hB, hD, hE, hAB, hDE, h1, h2, h3, h4⟩ := hw.exists_edges
  exact ⟨A, B, D, E, hA, hB, hD, hE, hAB.2.1, hAB.2.2, hDE.2.1, hDE.2.2,
    hAB.1.ne, h1, h2, h3, h4, hDE.1.ne⟩

/-- Four distinct vertices cannot all lie in a set of three vertices. -/
theorem false_of_four_distinct_in_three {A B D E u v w : V}
    (hA : A = u ∨ A = v ∨ A = w) (hB : B = u ∨ B = v ∨ B = w)
    (hD : D = u ∨ D = v ∨ D = w) (hE : E = u ∨ E = v ∨ E = w)
    (hAB : A ≠ B) (hAD : A ≠ D) (hAE : A ≠ E) (hBD : B ≠ D) (hBE : B ≠ E) (hDE : D ≠ E) :
    False := by
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    rcases hD with rfl | rfl | rfl <;> rcases hE with rfl | rfl | rfl <;> simp_all

/-- The first hole has `k + a + 1` vertices. -/
theorem first_side_hole_length [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c k)
    (hp : 0 < C.length) :
    (attachingPath P k ++ (cycArc C hp b (a + 1)).reverse).length = k + a + 1 := by
  classical
  have := Fintype.ofFinite V
  rw [List.length_append, List.length_reverse, cycArc_length, attachingPath_length hs]
  omega

/-- For `t < k`, position `t` of the first hole holds `f (t + 1)`. -/
theorem first_side_hole_getElem_path [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c
    k) (hp : 0 < C.length) {t : ℕ}
    (ht : t < k) (hlt : t < (attachingPath P k ++ (cycArc C hp b (a + 1)).reverse).length) :
    (attachingPath P k ++ (cycArc C hp b (a + 1)).reverse)[t]'hlt = f (t + 1) := by
  classical
  have := Fintype.ofFinite V
  have hlen := hs.plen
  have hk := hs.klb
  have hft : t < (attachingPath P k).length := by rw [attachingPath_length hs]; exact ht
  rw [List.getElem_append_left hft]
  simp only [attachingPath] at hft ⊢
  rw [getElem_slice' P hft (show t + 1 < P.length by omega) (by omega)]
  exact f_eq hs (t + 1) _

/-- For `s ≤ a`, position `k + s` of the first hole holds `q (a - s)`. -/
theorem first_side_hole_getElem_rim [Finite V] (hs : SingleFirstAttachmentConfig G C Y P q f b a c
    k) (hp : 0 < C.length) {s : ℕ}
    (hsa : s ≤ a) (hlt : k + s < (attachingPath P k ++ (cycArc C hp b (a + 1)).reverse).length) :
    (attachingPath P k ++ (cycArc C hp b (a + 1)).reverse)[k + s]'hlt = q (a - s) := by
  classical
  have := Fintype.ofFinite V
  have hfl : (attachingPath P k).length = k := attachingPath_length hs
  have hge : ¬ (k + s < (attachingPath P k).length) := by rw [hfl]; omega
  rw [List.getElem_append_right (by omega)]
  rw [List.getElem_reverse]
  rw [cycArc_getElem]
  rw [rimReader_eq_cyc hs hp (a - s)]
  refine congrArg _ ?_
  rw [cycArc_length, hfl]
  omega

end PaperLib.PerfectGraph
