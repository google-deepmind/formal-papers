/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.IndexedConfig
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.PathEndNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.RimIndexing
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.TwoCompleteEdges.CrossingPathRotated
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# When the first end has one attachment

This is the last step of the attachment theorem for odd wheels. We may assume that `f₁` has only one
neighbour `p₁` on the rim. Let `p_i` and `p_j` be the first and last rim neighbours of `f_k`. Two
holes through `f₁-⋯-f_k` and the parity of their `Y`-complete edges show that the remaining
configuration cannot occur.

## Main results

* `single_first_attachment_impossible`: the configuration cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-! ### The endgame -/

/-- Two adjacent rim vertices lying strictly inside the index interval `[lo, hi)` occupy
consecutive indices `α, α + 1` with `lo ≤ α` and `α + 2 ≤ hi`. -/
private theorem exists_consecutive_indices_of_adj_pair {G : SimpleGraph V}
    {C P : List V} {Y : Set V} {q f : ℕ → V} {b c k lo hi : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b c c k) (hp : 0 < C.length)
    (hlo : 1 ≤ lo) (hhi : hi ≤ C.length) {y z : V} (hadj : G.Adj y z)
    (hpos : ∀ w : V, (w = y ∨ w = z) → ∃ d : ℕ, lo ≤ d ∧ d + 1 ≤ hi ∧ q d = w) :
    ∃ α : ℕ, lo ≤ α ∧ α + 2 ≤ hi ∧ ∀ w : V, (w = y ∨ w = z) ↔ (w = q α ∨ w = q (α + 1)) := by
  obtain ⟨d₁, hd₁1, hd₁2, hd₁e⟩ := hpos y (Or.inl rfl)
  obtain ⟨e₁, he₁1, he₁2, he₁e⟩ := hpos z (Or.inr rfl)
  have hcons : e₁ = d₁ + 1 ∨ d₁ = e₁ + 1 := by
    rcases rimReader_consecutive_of_adj hs hp (by omega : d₁ < C.length)
        (by omega : e₁ < C.length) (by rw [hd₁e, he₁e]; exact hadj) with h | h
    · left
      by_cases hlt : d₁ + 1 < C.length
      · rw [h, Nat.mod_eq_of_lt hlt]
      · rw [show d₁ + 1 = C.length by omega, Nat.mod_self] at h; omega
    · right
      by_cases hlt : e₁ + 1 < C.length
      · rw [h, Nat.mod_eq_of_lt hlt]
      · rw [show e₁ + 1 = C.length by omega, Nat.mod_self] at h; omega
  rcases hcons with rfl | rfl
  · exact ⟨d₁, hd₁1, by omega, fun w => by rw [← hd₁e, ← he₁e]⟩
  · exact ⟨e₁, he₁1, by omega, fun w => by rw [← hd₁e, ← he₁e]; exact or_comm⟩

/-- When `a = c` and each side hole has a unique `Y`-complete edge, neither `q 0` nor `q c` is
`Y`-complete, and the two `Y`-complete edges lie strictly inside the two arcs between `0`
and `c`. -/
private theorem locate_two_complete_edges_of_eq_attachment {G : SimpleGraph V}
    {C P : List V} {Y : Set V} {q f : ℕ → V} {b c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b c c k) (hp : 0 < C.length)
    {y₁ z₁ y₂ z₂ : V}
    (h1set : {w : V | w ∈ (attachingPath P k ++ (cycArc C hp b (c + 1)).reverse) ∧
      VertexComplete G w Y} = {y₁, z₁})
    (h1adj : G.Adj y₁ z₁)
    (h2set : {w : V | w ∈ ((attachingPath P k).reverse ++
      (cycArc C hp (b + c) (C.length - c + 1)).reverse) ∧ VertexComplete G w Y} = {y₂, z₂})
    (h2adj : G.Adj y₂ z₂) :
    ¬ VertexComplete G (q 0) Y ∧ ¬ VertexComplete G (q c) Y ∧
      ∃ α β : ℕ, 1 ≤ α ∧ α + 2 ≤ c ∧ c + 1 ≤ β ∧ β + 2 ≤ C.length ∧
        ∀ w ∈ C, VertexComplete G w Y ↔ w = q α ∨ w = q (α + 1) ∨ w = q β ∨ w = q (β + 1) := by
  have hy₁c : VertexComplete G y₁ Y := ((Set.ext_iff.mp h1set y₁).mpr (by simp)).2
  have hz₁c : VertexComplete G z₁ Y := ((Set.ext_iff.mp h1set z₁).mpr (by simp)).2
  have hy₂c : VertexComplete G y₂ Y := ((Set.ext_iff.mp h2set y₂).mpr (by simp)).2
  have hz₂c : VertexComplete G z₂ Y := ((Set.ext_iff.mp h2set z₂).mpr (by simp)).2
  have hin1 : ∀ d ≤ c, VertexComplete G (q d) Y → q d = y₁ ∨ q d = z₁ := fun d hd hc' => by
    have hmem : q d ∈ attachingPath P k ++ (cycArc C hp b (c + 1)).reverse :=
      (mem_first_side_hole hs hp).mpr (Or.inr ⟨d, hd, rfl⟩)
    simpa using (Set.ext_iff.mp h1set (q d)).mp ⟨hmem, hc'⟩
  have hin2 : ∀ d, c ≤ d → d ≤ C.length → VertexComplete G (q d) Y → q d = y₂ ∨ q d = z₂ :=
    fun d hd1 hd2 hc' => by
      have hmem : q d ∈ (attachingPath P k).reverse ++
          (cycArc C hp (b + c) (C.length - c + 1)).reverse :=
        (mem_second_side_hole hs hp).mpr (Or.inr ⟨d, hd1, hd2, rfl⟩)
      simpa using (Set.ext_iff.mp h2set (q d)).mp ⟨hmem, hc'⟩
  have hYall : ∀ w ∈ C, VertexComplete G w Y → (w = y₁ ∨ w = z₁) ∨ (w = y₂ ∨ w = z₂) := by
    intro w hw hwc
    obtain ⟨d, hd, rfl⟩ := exists_rimReader_eq hs hp hw
    exact if hda : d ≤ c then Or.inl (hin1 d hda hwc) else Or.inr (hin2 d (by omega) (by omega) hwc)
  have hnotBoth : ∀ v : V, (v = y₁ ∨ v = z₁) → (v = y₂ ∨ v = z₂) → False := by
    intro v h1 h2
    obtain ⟨A, B, D, E, hA, hB, hD, hE, cA, cB, cD, cE, e1, e2, e3, e4, e5, e6⟩ :=
      exists_four_vertexComplete_of_isWheel hs.isWheel
    have hkey : ∀ u v' w' : V,
        (∀ x ∈ C, VertexComplete G x Y → x = u ∨ x = v' ∨ x = w') → False := fun u v' w' hall =>
      false_of_four_distinct_in_three (hall A hA cA) (hall B hB cB) (hall D hD cD)
        (hall E hE cE) e1 e2 e3 e4 e5 e6
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hkey v z₁ z₂ fun x hx hxc => by
        rcases hYall x hx hxc with (h | h) | (h | h) <;> tauto
    · exact hkey v z₁ y₂ fun x hx hxc => by
        rcases hYall x hx hxc with (h | h) | (h | h) <;> tauto
    · exact hkey v y₁ z₂ fun x hx hxc => by
        rcases hYall x hx hxc with (h | h) | (h | h) <;> tauto
    · exact hkey v y₁ y₂ fun x hx hxc => by
        rcases hYall x hx hxc with (h | h) | (h | h) <;> tauto
  have hqn0 : q C.length = q 0 := rimReader_congr hs hp (by simp)
  have hq0nc : ¬ VertexComplete G (q 0) Y := fun hc' =>
    hnotBoth (q 0) (hin1 0 (Nat.zero_le c) hc')
      (by simpa only [hqn0] using
        hin2 C.length (by have := hs.c_add_one_le_length; omega) le_rfl (hqn0.symm ▸ hc'))
  have hqanc : ¬ VertexComplete G (q c) Y := fun hc' =>
    hnotBoth (q c) (hin1 c le_rfl hc')
      (hin2 c le_rfl (by have := hs.c_add_one_le_length; omega) hc')
  have hposA : ∀ w : V, (w = y₁ ∨ w = z₁) → ∃ d : ℕ, 1 ≤ d ∧ d + 1 ≤ c ∧ q d = w := by
    intro w hw
    have ⟨hmem, hwc⟩ := (Set.ext_iff.mp h1set w).mpr (by rcases hw with rfl | rfl <;> simp)
    rcases (mem_first_side_hole hs hp).mp hmem with ⟨t, ht1, ht2, rfl⟩ | ⟨d, hd, rfl⟩
    · exact absurd hwc (hs.not_vertexComplete_f t ht1 ht2)
    · refine ⟨d, ?_, ?_, rfl⟩
      · rcases Nat.eq_zero_or_pos d with rfl | h
        · exact absurd hwc hq0nc
        · exact h
      · by_contra hcon; exact absurd hwc (by rw [show d = c by omega]; exact hqanc)
  have hposB : ∀ w : V, (w = y₂ ∨ w = z₂) →
      ∃ d : ℕ, c + 1 ≤ d ∧ d + 1 ≤ C.length ∧ q d = w := by
    intro w hw
    have ⟨hmem, hwc⟩ := (Set.ext_iff.mp h2set w).mpr (by rcases hw with rfl | rfl <;> simp)
    rcases (mem_second_side_hole hs hp).mp hmem with ⟨t, ht1, ht2, rfl⟩ | ⟨d, hd1, hd2, rfl⟩
    · exact absurd hwc (hs.not_vertexComplete_f t ht1 ht2)
    · refine ⟨d, ?_, ?_, rfl⟩
      · rcases Nat.lt_or_ge c d with h | h
        · omega
        · exact absurd hwc (by rw [show d = c by omega]; exact hqanc)
      · by_contra hcon
        rw [show d = C.length by omega, hqn0] at hwc
        exact absurd hwc hq0nc
  have hcub := hs.c_add_one_le_length
  obtain ⟨α, hα1, hα2, hαset⟩ :=
    exists_consecutive_indices_of_adj_pair hs hp le_rfl (by omega) h1adj hposA
  obtain ⟨β, hβ1, hβ2, hβset⟩ :=
    exists_consecutive_indices_of_adj_pair hs hp (by omega) le_rfl h2adj hposB
  refine ⟨hq0nc, hqanc, α, β, hα1, hα2, hβ1, hβ2, fun w hw => ⟨fun hwc => ?_, ?_⟩⟩
  · rcases hYall w hw hwc with h | h
    · rcases (hαset w).mp h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases (hβset w).mp h with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
  · rintro (rfl | rfl | rfl | rfl)
    · rcases (hαset (q α)).mpr (Or.inl rfl) with h | h <;> rw [h] <;> assumption
    · rcases (hαset (q (α + 1))).mpr (Or.inr rfl) with h | h <;> rw [h] <;> assumption
    · rcases (hβset (q β)).mpr (Or.inl rfl) with h | h <;> rw [h] <;> assumption
    · rcases (hβset (q (β + 1))).mpr (Or.inr rfl) with h | h <;> rw [h] <;> assumption

/-- Cutting the clean path from `q c` through `f k, …, f 1` to `q 0` out of the first-side hole
contradicts `clean_path_hits_yComplete` when the only `Y`-complete vertices on `C` are
`q α, q (α + 1), q β, q (β + 1)`. -/
private theorem false_of_equal_attachment_and_two_edges [Finite V] {G : SimpleGraph V}
    {C P : List V} {Y : Set V} {q f : ℕ → V} {b c k α β : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b c c k) (hp : 0 < C.length)
    (hq0nc : ¬ VertexComplete G (q 0) Y) (hqanc : ¬ VertexComplete G (q c) Y)
    (hα1 : 1 ≤ α) (hα2 : α + 2 ≤ c) (hβ1 : c + 1 ≤ β) (hβ2 : β + 2 ≤ C.length)
    (hYchar : ∀ w ∈ C, VertexComplete G w Y ↔
      w = q α ∨ w = q (α + 1) ∨ w = q β ∨ w = q (β + 1)) : False := by
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hC : IsHoleList G C := rim_isHoleList hs
  have hYanti : AnticonnectedSet G Y := hs.isWheel.anticonnected
  have hCY : ∀ w ∈ C, w ∉ Y := hs.isWheel.notMem
  have hka := hs.two_le_k
  have hfk : ∀ d < C.length, G.Adj (f k) (q d) → d = c := fun d hd hadj => by
    have := last_adj_index_range hs hd hadj; omega
  have E1 : cyc C hp (b + α + 1 + (C.length - 1)) = q α := by
    rw [rimReader_eq_cyc hs hp α]
    exact cyc_congr hp (by rw [show b + α + 1 + (C.length - 1) = b + α + C.length by omega,
      Nat.add_mod_right])
  have E2 : cyc C hp (b + α + 1) = q (α + 1) := by
    rw [rimReader_eq_cyc hs hp (α + 1), Nat.add_assoc]
  have E3 : cyc C hp (b + α + 1 + (β - α - 1)) = q β := by
    rw [rimReader_eq_cyc hs hp β, show b + α + 1 + (β - α - 1) = b + β by omega]
  have E4 : cyc C hp (b + α + 1 + (β - α)) = q (β + 1) := by
    rw [rimReader_eq_cyc hs hp (β + 1), show b + α + 1 + (β - α) = b + (β + 1) by omega]
  have E5 : cyc C hp (b + α + 1 + (c - α - 1)) = q c := by
    rw [rimReader_eq_cyc hs hp c, show b + α + 1 + (c - α - 1) = b + c by omega]
  have E6 : cyc C hp (b + α + 1 + (C.length - α - 1)) = q 0 := by
    rw [rimReader_eq_cyc hs hp 0]
    exact cyc_congr hp (by rw [show b + α + 1 + (C.length - α - 1) = b + C.length by omega,
      Nat.add_mod_right, Nat.add_zero])
  let H1 := attachingPath P k ++ (cycArc C hp b (c + 1)).reverse
  have hH1hole : IsHoleList G H1 := first_side_isHoleList hs hp
  have hH1len : H1.length = k + c + 1 := first_side_hole_length hs hp
  have hH1pos : 0 < H1.length := by omega
  let F := cycArc H1 hH1pos (k + c) (k + 2)
  have harclen : F.length = k + 2 := cycArc_length hH1pos _ _
  have hF0 := cycArc_isPathFrom hH1hole hH1pos (a := k + c) (L := k + 2)
    (by omega) (by rw [hH1len]; omega)
  have hFfirst : cyc H1 hH1pos (k + c) = q 0 := by
    rw [cyc_eq hH1pos (by omega)]
    simpa only [Nat.sub_self] using
      first_side_hole_getElem_rim hs hp (s := c) (by omega)
        (by rw [first_side_hole_length hs hp]; omega)
  have hFlast : cyc H1 hH1pos (k + c + (k + 2) - 1) = q c := by
    have hmod : (k + c + (k + 2) - 1) % H1.length = k % H1.length := by
      rw [hH1len, show k + c + (k + 2) - 1 = k + (k + c + 1) by omega, Nat.add_mod_right]
    rw [cyc_congr hH1pos hmod, cyc_eq hH1pos (by omega)]
    simpa only [Nat.sub_zero, Nat.add_zero] using
      first_side_hole_getElem_rim hs hp (s := 0) (by omega)
        (by rw [first_side_hole_length hs hp]; omega)
  have hFmid : ∀ t : ℕ, 1 ≤ t → t ≤ k → cyc H1 hH1pos (k + c + t) = f t := fun t h1 h2 => by
    have hmod : (k + c + t) % H1.length = (t - 1) % H1.length := by
      rw [hH1len, show k + c + t = (t - 1) + (k + c + 1) * 1 by omega, Nat.add_mul_mod_self_left]
    rw [cyc_congr hH1pos hmod, cyc_eq hH1pos (by omega),
      first_side_hole_getElem_path hs hp (t := t - 1) (by omega)
        (by rw [first_side_hole_length hs hp]; omega)]
    congr 1; omega
  have hFmem : ∀ w ∈ F, w = q 0 ∨ (∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ f m = w) ∨ w = q c := by
    intro w hw
    obtain ⟨t, ht, hte⟩ := (mem_cycArc hH1pos).mp hw
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact Or.inl (hte.symm.trans hFfirst)
    · by_cases htk : t ≤ k
      · exact Or.inr (Or.inl ⟨t, ht0, htk, (hte.symm.trans (hFmid t ht0 htk)).symm⟩)
      · refine Or.inr (Or.inr (hte.symm.trans ?_))
        rw [show t = k + 1 by omega, show k + c + (k + 1) = k + c + (k + 2) - 1 by omega]
        exact hFlast
  have hFint : ∀ x ∈ interior F, ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ f m = x := by
    intro x hx
    obtain ⟨idx, hidx, hi1, hi2, hxe⟩ := exists_getElem_of_mem_interior
      (cycArc_isPathList hH1hole hH1pos (by omega) (by rw [hH1len]; omega)) hx
    rw [cycArc_getElem] at hxe
    rw [harclen] at hidx hi2
    exact ⟨idx, by omega, by omega, (hxe.symm.trans (hFmid idx (by omega) (by omega))).symm⟩
  have hFrev : IsPathFrom G F.reverse (q c) (q 0) := by
    have h := isPathFrom_reverse hF0; rwa [hFfirst, hFlast] at h
  obtain ⟨w, hwF, hwc⟩ := clean_path_hits_yComplete hs.inF6 hC hp hn6
    (fun y hy hyC => hCY y hyC hy) hYanti (b + α + 1)
    (h := c - α) (i := β - α) (j := C.length - α)
    (by omega) (by omega) (by omega) (by omega)
    (fun w hw => by rw [E1, E2, E3, E4]; exact hYchar w hw)
    (by rw [E5, E6]; exact hFrev)
    (fun w hw => by
      rcases hFmem w (List.mem_reverse.mp hw) with rfl | ⟨m, hm1, hm2, rfl⟩ | rfl
      · exact hCY (q 0) (rimReader_mem hs hp 0)
      · exact hs.f_notMem_Y m hm1 hm2
      · exact hCY (q c) (rimReader_mem hs hp c))
    (by
      rw [E5, E6]
      intro x hx w hw hwa hw0 hadj
      obtain ⟨m, hm1, hm2, rfl⟩ := hFint x (mem_interior_reverse.mp hx)
      by_cases hm : m = 1
      · subst hm; exact hw0 ((hs.adj_f_one_iff w hw).mp hadj)
      · by_cases hmk : m = k
        · subst hmk
          obtain ⟨d, hd, rfl⟩ := exists_rimReader_eq hs hp hw
          exact hwa (by rw [hfk d hd hadj])
        · exact hs.not_adj_f m (by omega) (by omega) w hw hadj)
  rcases hFmem w (List.mem_reverse.mp hwF) with rfl | ⟨m, hm1, hm2, rfl⟩ | rfl
  · exact hq0nc hwc
  · exact hs.not_vertexComplete_f m hm1 hm2 hwc
  · exact hqanc hwc

/-- The configuration of the last step of the attachment theorem for odd wheels cannot occur. In it,
`p₁` is the only rim neighbour of `f₁`, the inner vertices of the path have no rim neighbours, and
`p_i`, `p_j` are the first and last rim neighbours of `f_k`. -/
theorem single_first_attachment_impossible [Finite V] (G : SimpleGraph V) :
    SingleFirstAttachmentImpossible G := by
  rintro C Y P q f b a c k hs
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hp : 0 < C.length := by omega
  have hC : IsHoleList G C := rim_isHoleList hs
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hs.inF6
  have hYanti : AnticonnectedSet G Y := hs.isWheel.anticonnected
  have hCY : ∀ w ∈ C, w ∉ Y := hs.isWheel.notMem
  have hnEven : Even C.length := hBerge.even_of_isHoleList hC
  have hcyc : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge hs.isWheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC hcyc
  have hstep : ∀ z w : V, z ∈ C → w ∈ C → G.Adj z w → (π z ≠ π w ↔ EdgeComplete G Y z w) :=
    fun z w hz hw hadj => parity_step hC hcyc hπ hz hw hadj
  have hSY : ∀ z ∈ attachingPath P k, z ∉ Y := fun z hz => by
    obtain ⟨t, h1, h2, rfl⟩ := (mem_attachingPath hs).mp hz; exact hs.f_notMem_Y t h1 h2
  have hSnc : ∀ z ∈ attachingPath P k, ¬ VertexComplete G z Y := fun z hz => by
    obtain ⟨t, h1, h2, rfl⟩ := (mem_attachingPath hs).mp hz; exact hs.not_vertexComplete_f t h1 h2
  have hq0 : q 0 = cyc C hp b := rimReader_eq_cyc hs hp 0
  have hqa : q a = cyc C hp (b + a) := rimReader_eq_cyc hs hp a
  have hqc : q c = cyc C hp (b + c) := rimReader_eq_cyc hs hp c
  have hπa : π (q 0) ≠ π (q a) := fun he => (hs.oppositeWheelParity_q a hs.adj_f_k_q_a).not_same
    ((hπ (q 0) (q a) (rimReader_mem hs hp 0) (rimReader_mem hs hp a)
      (hs.oppositeWheelParity_q a hs.adj_f_k_q_a).ne).mpr he)
  have hπc : π (q 0) ≠ π (q c) := fun he => (hs.oppositeWheelParity_q c hs.adj_f_k_q_c).not_same
    ((hπ (q 0) (q c) (rimReader_mem hs hp 0) (rimReader_mem hs hp c)
      (hs.oppositeWheelParity_q c hs.adj_f_k_q_c).ne).mpr he)
  obtain ⟨h1even, _, y₁, z₁, h1set, _, h1adj⟩ :=
    hole_unique_completeEdge hC hp hBerge hYanti hCY hπ2 hstep hs.one_le_a hs.a_add_two_le_length
      hSY hSnc (by rw [← hq0, ← hqa]; exact hπa) (first_side_isHoleList hs hp)
  have hqn : q 0 = cyc C hp (b + c + (C.length - c)) := by
    rw [show b + c + (C.length - c) = b + C.length by have := hs.c_add_one_le_length; omega, hq0]
    exact cyc_congr hp (by rw [Nat.add_mod_right])
  obtain ⟨h2even, _, y₂, z₂, h2set, _, h2adj⟩ :=
    hole_unique_completeEdge hC hp hBerge hYanti hCY hπ2 hstep
      (by have := hs.c_add_one_le_length; omega) (by have := hs.two_le_c; omega)
      (fun z hz => hSY z (List.mem_reverse.mp hz))
      (fun z hz => hSnc z (List.mem_reverse.mp hz))
      (by rw [← hqc, ← hqn]; exact fun he => hπc he.symm) (second_side_isHoleList hs hp)
  rw [attachingPath_length hs] at h1even
  rw [List.length_reverse, attachingPath_length hs] at h2even
  rw [Nat.even_iff] at h1even h2even hnEven
  have hac := hs.a_le_c
  have hcub := hs.c_add_one_le_length
  rcases Nat.lt_or_ge a c with hlt | hge
  · obtain ⟨h5a, h5b⟩ := no_far_neighbours_of_path_end hs (by omega : a + 2 ≤ c)
    have ha1 : a = 1 := by
      by_contra hne; exact h5a a (by have := hs.one_le_a; omega) (by omega) hs.adj_f_k_q_a
    have hcn : c = C.length - 1 := by
      by_contra hne
      exact h5b c (by omega) (by have := hs.c_add_one_le_length; omega) hs.adj_f_k_q_c
    obtain ⟨d, hd1, hd2, hdadj⟩ := hs.exists_adj_f_k
    by_cases hdc : d + 2 ≤ c
    · exact h5a d hd1 hdc hdadj
    · exact h5b d (by omega) hd2 hdadj
  · have haeq : c = a := by omega
    subst haeq
    obtain ⟨hq0nc, hqanc, α, β, hα1, hα2, hβ1, hβ2, hYchar⟩ :=
      locate_two_complete_edges_of_eq_attachment hs hp h1set h1adj h2set h2adj
    exact false_of_equal_attachment_and_two_edges hs hp hq0nc hqanc hα1 hα2 hβ1 hβ2 hYchar

end PaperLib.PerfectGraph
