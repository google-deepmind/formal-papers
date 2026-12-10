/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.OppositeAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TriplePath.OppositeAttachments
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A path over three complete vertices

Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition. Then
there are three consecutive `Y`-complete rim vertices `c₁, c₂, c₃` and a path from `c₁` to `c₃` with
nonempty interior off the wheel. Its interior has no `Y`-complete vertex and no rim neighbours other
than `c₁, c₂, c₃`.

## Main results

* `exists_triple_path_of_optimalWheel`: the three vertices and the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- On a hole of length at least six, the two ends of three consecutive vertices are distinct and
nonadjacent. -/
private theorem consec_ends {V : Type*} [Finite V] {G : SimpleGraph V}
    {C : List V} (hC : IsHoleList G C) (hlen : 6 ≤ C.length)
    {p₁ p₂ p₃ : V} (h : ∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k) :
    p₁ ≠ p₃ ∧ ¬ G.Adj p₁ p₃ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨k, t, ht⟩ := h
  have hDhole : IsHoleList G (C.rotate k) :=
      isHoleList_rotate hC k
  have hDlen : (C.rotate k).length = C.length := List.length_rotate _ _
  have hD : C.rotate k = p₁ :: p₂ :: p₃ :: t := by rw [← ht]; rfl
  have h0 : (0 : ℕ) < (C.rotate k).length := by omega
  have h2 : (2 : ℕ) < (C.rotate k).length := by omega
  have e0 : (C.rotate k)[0]'h0 = p₁ := by simp [hD]
  have e2 : (C.rotate k)[2]'h2 = p₃ := by simp [hD]
  constructor
  · rw [← e0, ← e2]
    exact hole_ne_of_ne_index hDhole h0 h2 (by omega)
  · rw [← e0, ← e2]
    refine hole_not_adj_of_gap hDhole h0 h2 ?_ ?_
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Then
there are consecutive `Y`-complete rim vertices `c₁, c₂, c₃` and a path `P` from `c₁` to `c₃` with
nonempty interior, such that the interior of `P` is off `C` and `Y`, has no `Y`-complete vertex, and
has no rim neighbours other than `c₁, c₂, c₃`. This is statement 23.1 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem exists_triple_path_of_optimalWheel [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y) :
    ∃ (c₁ c₂ c₃ : V) (P : List V),
      (∃ k : ℕ, [c₁, c₂, c₃] <+: C.rotate k) ∧
      VertexComplete G c₁ Y ∧ VertexComplete G c₂ Y ∧ VertexComplete G c₃ Y ∧
      IsPathFrom G P c₁ c₃ ∧
      interior P ≠ [] ∧
      (∀ w ∈ interior P, w ∉ C ∧ w ∉ Y) ∧
      (∀ w ∈ interior P, ¬ VertexComplete G w Y) ∧
      (∀ w ∈ interior P, ∀ c ∈ C, c ≠ c₁ → c ≠ c₂ → c ≠ c₃ → ¬ G.Adj w c) := by
  have := Fintype.ofFinite V
  classical
  have hF6 : InF6 G := hG.1.1
  have hwheel : IsWheel G C Y := hopt.1
  have hCh : IsHoleList G C := hwheel.isHoleList
  have hClen : 6 ≤ C.length := hwheel.six_le_holeLength
  obtain ⟨F, hFC, hFY, hFconn, hFnc, a, ha, b, hb, hopp, hnadjab⟩ :=
    exists_opposite_attachments_set G hG hbsp C Y hopt
  have key : ∀ (q₁ q₂ q₃ : V) (Q : List V),
      (∃ k : ℕ, [q₁, q₂, q₃] <+: C.rotate k) →
      VertexComplete G q₁ Y → VertexComplete G q₂ Y → VertexComplete G q₃ Y →
      IsPathFrom G Q q₁ q₃ →
      (∀ x ∈ interior Q, x ∈ F) →
      (∀ x ∈ interior Q, ∀ u ∈ C, u ≠ q₁ → u ≠ q₂ → u ≠ q₃ → ¬ G.Adj x u) →
      ∃ (c₁ c₂ c₃ : V) (P : List V),
        (∃ k : ℕ, [c₁, c₂, c₃] <+: C.rotate k) ∧
        VertexComplete G c₁ Y ∧ VertexComplete G c₂ Y ∧ VertexComplete G c₃ Y ∧
        IsPathFrom G P c₁ c₃ ∧
        interior P ≠ [] ∧
        (∀ w ∈ interior P, w ∉ C ∧ w ∉ Y) ∧
        (∀ w ∈ interior P, ¬ VertexComplete G w Y) ∧
        (∀ w ∈ interior P, ∀ c ∈ C, c ≠ c₁ → c ≠ c₂ → c ≠ c₃ → ¬ G.Adj w c) := by
    intro q₁ q₂ q₃ Q hcons hc1 hc2 hc3 hQ hQF hQnb
    obtain ⟨hne13, hnadj13⟩ := consec_ends hCh hClen hcons
    have hQlen : 0 < Q.length := path_length_pos hQ.1
    have hlen3 : 3 ≤ Q.length := by
      by_contra hcon
      push Not at hcon
      have h12 : Q.length = 1 ∨ Q.length = 2 := by omega
      rcases h12 with h1 | h1
      · apply hne13
        obtain ⟨hq1, hq3⟩ := isPathFrom_ends_mem hQ
        match Q, h1, hq1, hq3 with
        | [x], _, hq1, hq3 => simp only [List.mem_singleton] at hq1 hq3; rw [hq1, hq3]
      · refine hnadj13
            (isPathFrom_ends_adj_of_length_one hQ ?_)
        rw [pathLength.eq_1, h1]
    exact ⟨q₁, q₂, q₃, Q, hcons, hc1, hc2, hc3, hQ,
      interior_ne_nil hQ.1 hlen3,
      fun w hw => ⟨hFC w (hQF w hw), hFY w (hQF w hw)⟩,
      fun w hw => hFnc w (hQF w hw),
      fun w hw c hc hb1 hb2 hb3 => hQnb w hw c hc hb1 hb2 hb3⟩
  rcases wheel_or_triple_of_opposite_attachments G hF6 C Y hwheel F hFC hFY hFconn hFnc
      (attachments G F {u : V | u ∈ C}) rfl ⟨a, ha, b, hb, hopp⟩
      ⟨a, ha, b, hb, hopp.ne, hnadjab⟩ with halt | halt | halt
  · exfalso
    obtain ⟨v, hvF, hw⟩ := halt
    refine hopt.2 ⟨C, Y ∪ {v}, hw, Set.subset_union_left, ?_⟩
    intro hsub
    exact hFY v hvF (hsub (Set.mem_union_right _ rfl))
  · exfalso
    obtain ⟨v, hvF, hv4, p₁, p₂, p₃, -, hcons, hp1, hp2, hp3, -⟩ := halt
    have hadjv : ∀ w : V, VertexComplete G w (Y ∪ {v}) → G.Adj v w :=
      fun w hw => (hw v (Set.mem_union_right _ rfl)).symm
    have hYc : ∀ w : V, VertexComplete G w (Y ∪ {v}) → VertexComplete G w Y :=
      fun w hw x hx => hw x (Set.mem_union_left _ hx)
    have hset : {c : V | c ∈ C ∧ G.Adj v c} = G.neighborSet v ∩ {u : V | u ∈ C} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
      exact and_comm
    refine not_exists_kite_of_optimalWheel G hG hbsp C Y hopt
        ⟨v, hwheel, hFY v hvF, hFC v hvF, hFnc v hvF, ?_, ?_⟩
    · rw [hset]; exact hv4
    · obtain ⟨k, hk⟩ := hcons
      rcases hk with hk | hk
      · exact ⟨p₁, p₂, p₃, ⟨k, hk⟩, hadjv _ hp1, hadjv _ hp2, hadjv _ hp3,
          hYc _ hp1, hYc _ hp2, hYc _ hp3⟩
      · exact ⟨p₃, p₂, p₁, ⟨k, hk⟩, hadjv _ hp3, hadjv _ hp2, hadjv _ hp1,
          hYc _ hp3, hYc _ hp2, hYc _ hp1⟩
  · obtain ⟨p₁, p₂, p₃, ⟨k, hk⟩, hc1, hc2, hc3, P, hP, hPF, hPnb⟩ := halt
    rcases hk with hk | hk
    · exact key p₁ p₂ p₃ P ⟨k, hk⟩ hc1 hc2 hc3 hP hPF hPnb
    · refine key p₃ p₂ p₁ P.reverse ⟨k, hk⟩ hc3 hc2 hc1
        (isPathFrom_reverse hP) ?_ ?_
      · intro x hx
        exact hPF x (mem_interior_reverse.mp hx)
      · intro x hx u hu hb1 hb2 hb3
        exact hPnb x (mem_interior_reverse.mp hx) u hu
            hb3 hb2 hb1

end PaperLib.PerfectGraph
