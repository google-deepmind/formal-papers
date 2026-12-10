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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.BalancedFromSkew
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.FromSeparator
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoCompleteVertex.NoCompleteNeighbour
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No vertex with three consecutive neighbours

Let `C` be a hole of length at least six in a graph of the class `F₉` with no balanced skew
partition. Then no vertex off `C` has three consecutive neighbours on `C`. It is one of the main
steps of the proof of the strong perfect graph theorem.

## Main results

* `not_exists_three_consecutive_neighbours`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Small generic helpers -/

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {α : Type*} (q : List α) {p r : ℕ} (h : p = r)
    (hp : p < q.length) (hr : r < q.length) : q[p]'hp = q[r]'hr := by
  subst h; rfl

/-- Membership in `l.drop k` characterized by an index at least `k`. -/
private theorem mem_drop_iff' {α : Type*} (l : List α) (k : ℕ) (b : α) :
    b ∈ l.drop k ↔ ∃ i, ∃ h : i < l.length, k ≤ i ∧ l[i]'h = b := by
  constructor
  · intro hb
    obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hb
    rw [List.length_drop] at hi
    refine ⟨k + i, by omega, by omega, ?_⟩
    rw [← hib, List.getElem_drop]
  · rintro ⟨i, hi, hki, rfl⟩
    have hlt : i - k < (l.drop k).length := by rw [List.length_drop]; omega
    have heq : (l.drop k)[i - k]'hlt = l[i]'hi := by
      rw [List.getElem_drop]
      exact gidx l (by omega) _ _
    rw [← heq]
    exact List.getElem_mem hlt

/-- `VertexComplete` against `Xᵢ = {x₀,…,xᵢ}`, unfolded. -/
private theorem vc_wheelSystemX {G : SimpleGraph V} {q : V} {x : ℕ → V} {t : ℕ} :
    VertexComplete G q (wheelSystemX x t) ↔ ∀ j, j ≤ t → G.Adj q (x j) := by
  constructor
  · intro h j hj; exact h _ ⟨j, hj, rfl⟩
  · rintro h v ⟨j, hj, rfl⟩; exact h j hj

/-- Every `x j` with `j ≤ t` belongs to `wheelSystemX x t`. -/
private theorem mem_wheelSystemX' {x : ℕ → V} {t j : ℕ} (hj : j ≤ t) :
    x j ∈ wheelSystemX x t := ⟨j, hj, rfl⟩

/-! ### Symmetric wheel-system sequences -/

/-- A wheel-system sequence `x₀, …, xₜ` of common neighbours of `z` and `y` whose witnessing
connected sets avoid all neighbours of both `z` and `y`. -/
private def GoodSeq (G : SimpleGraph V) (z y : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) : Prop :=
  1 ≤ t ∧
  (∀ j ≤ t, ∀ k ≤ t, x j = x k → j = k) ∧
  (∀ j ≤ t, x j ∉ A₀ ∧ x j ≠ z ∧ x j ≠ y) ∧
  ((∃ b ∈ A₀, G.Adj (x 0) b) ∧ (∃ b ∈ A₀, G.Adj (x 1) b) ∧
    ∀ b ∈ A₀, ¬ VertexComplete G b ({x 0, x 1} : Set V)) ∧
  (∀ i, 2 ≤ i → i ≤ t →
    ∃ B : Set V, A₀ ⊆ B ∧ ConnectedSet G B ∧ (∃ b ∈ B, G.Adj (x i) b) ∧
      (∀ b ∈ B, ¬ G.Adj z b) ∧ (∀ b ∈ B, ¬ G.Adj y b) ∧
      (∀ b ∈ B, ¬ VertexComplete G b (wheelSystemX x (i - 1)))) ∧
  (∀ i, 1 ≤ i → i ≤ t → ¬ VertexComplete G (x i) (wheelSystemX x (i - 1))) ∧
  (∀ j ≤ t, G.Adj z (x j)) ∧ (∀ j ≤ t, G.Adj y (x j))

/-- The `GoodSeq` conditions are symmetric in `z` and `y`. -/
private theorem goodSeq_swap {G : SimpleGraph V} {z y : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : GoodSeq G z y A₀ x t) : GoodSeq G y z A₀ x t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, fun j hj => ⟨(h3 j hj).1, (h3 j hj).2.2, (h3 j hj).2.1⟩, h4, ?_, h6, h8, h7⟩
  intro i hi hit
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5, hB6⟩ := h5 i hi hit
  exact ⟨B, hB1, hB2, hB3, hB5, hB4, hB6⟩

/-- A `GoodSeq` is in particular a wheel system with respect to the frame `(z, A₀)`. -/
private theorem isWheelSystem_of_goodSeq {G : SimpleGraph V} {z y : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : GoodSeq G z y A₀ x t) : IsWheelSystem G z A₀ x t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, fun j hj => ⟨(h3 j hj).1, (h3 j hj).2.1⟩, h4, ?_, h6, h7⟩
  intro i hi hit
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5, hB6⟩ := h5 i hi hit
  exact ⟨B, hB1, hB2, hB3, hB4, hB6⟩

/-! ### Contradiction from a shortest path -/

/-- Neither `u` nor `w` is adjacent to any vertex at index at least `2` on a shortest path `P`
from `{u, w}` to `A₀` avoiding `X` and `X`-complete interior vertices. -/
private theorem no_late_adj_of_min_path {G : SimpleGraph V}
    {u w : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {P : List V} {a : V}
    (huA₀ : u ∉ A₀) (hwA₀ : w ∉ A₀)
    (hunbr : ∀ b ∈ A₀, ¬ G.Adj u b) (hwnbr : ∀ b ∈ A₀, ¬ G.Adj w b)
    (huXc : VertexComplete G u (wheelSystemX x t))
    (hwXc : VertexComplete G w (wheelSystemX x t))
    (hA₀X : ∀ b ∈ A₀, ¬ VertexComplete G b (wheelSystemX x t))
    (ha : a ∈ A₀) (hP : IsPathFrom G P u a)
    (hPX : ∀ s ∈ P, s ∉ wheelSystemX x t)
    (hPint : ∀ s ∈ interior P, ¬ VertexComplete G s (wheelSystemX x t))
    (hmin : ∀ (Q : List V) (q b : V), (q = u ∨ q = w) → b ∈ A₀ → IsPathFrom G Q q b →
      (∀ s ∈ Q, s ∉ wheelSystemX x t) →
      (∀ s ∈ interior Q, ¬ VertexComplete G s (wheelSystemX x t)) →
      P.length ≤ Q.length) :
    ∀ q : V, (q = u ∨ q = w) → ∀ i, ∀ hi : i < P.length, 2 ≤ i → ¬ G.Adj q (P[i]'hi) := by
  classical
  set n := P.length with hn
  have hn0 : 0 < n := path_length_pos hP.1
  have hPl : P[n - 1]'(by omega) = a := getElem_last_of_getLast? hP.2.2 hn0
  intro q hq i hi h2i hadj
  have hqXc : VertexComplete G q (wheelSystemX x t) := by
    rcases hq with rfl | rfl
    · exact huXc
    · exact hwXc
  have hqnbr : ∀ b ∈ A₀, ¬ G.Adj q b := by
    rcases hq with rfl | rfl
    · exact hunbr
    · exact hwnbr
  have hqA₀ : q ∉ A₀ := by
    rcases hq with rfl | rfl
    · exact huA₀
    · exact hwA₀
  set pr : ℕ → Prop := fun j => ∃ h : j < n, 2 ≤ j ∧ G.Adj q (P[j]'h)
  have hJspec : pr (Nat.findGreatest pr (n - 1)) :=
    Nat.findGreatest_spec (m := i) (by omega) ⟨hi, h2i, hadj⟩
  set J := Nat.findGreatest pr (n - 1)
  obtain ⟨hJn, hJ2, hJadj⟩ := hJspec
  have hJgt : ∀ m, J < m → m ≤ n - 1 → ¬ pr m := fun m h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hJne : J ≠ n - 1 := by
    intro hc
    refine hqnbr a ha ?_
    have : P[J]'hJn = a := by rw [← hPl]; exact gidx P hc _ _
    rwa [this] at hJadj
  have hJlt : J < n - 1 := by omega
  have hdropX : ∀ s ∈ P.drop J, ¬ VertexComplete G s (wheelSystemX x t) := by
    intro s hs
    obtain ⟨i', hi', hJi', rfl⟩ := (mem_drop_iff' P J s).mp hs
    by_cases hlast : i' = n - 1
    · have : P[i']'hi' = a := by rw [← hPl]; exact gidx P hlast _ _
      rw [this]; exact hA₀X a ha
    · exact hPint _ (getElem_mem_interior hP.1 hi' (by omega) (by omega))
  have hqnotmem : q ∉ P.drop J := by
    intro hs
    exact hdropX q hs hqXc
  have hother : ∀ s ∈ P.drop J, s ≠ P[J]'hJn → ¬ G.Adj q s := by
    intro s hs hsne
    obtain ⟨i', hi', hJi', rfl⟩ := (mem_drop_iff' P J s).mp hs
    have hi'J : i' ≠ J := fun hc => hsne (gidx P hc _ _)
    by_cases hlast : i' = n - 1
    · have : P[i']'hi' = a := by rw [← hPl]; exact gidx P hlast _ _
      rw [this]; exact hqnbr a ha
    · intro hcontra
      exact hJgt i' (by omega) (by omega) ⟨hi', by omega, hcontra⟩
  have hslice := isPathFrom_slice hP.1 hJlt (show n - 1 < n by omega)
  have hlen : (P.drop J).take (n - 1 - J + 1) = P.drop J := by
    refine List.take_of_length_le ?_
    rw [List.length_drop]; omega
  rw [hlen, hPl] at hslice
  have hQ : IsPathFrom G (q :: P.drop J) q a :=
    isPathFrom_cons hslice hJadj hqnotmem hother
  have hQX : ∀ s ∈ q :: P.drop J, s ∉ wheelSystemX x t := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact fun hc => G.irrefl (hqXc s hc)
    · exact hPX s (List.mem_of_mem_drop hs)
  have hQint : ∀ s ∈ interior (q :: P.drop J),
      ¬ VertexComplete G s (wheelSystemX x t) := by
    intro s hs
    rw [mem_interior_iff_of_pathFrom hQ] at hs
    obtain ⟨hs1, hs2, _⟩ := hs
    rcases List.mem_cons.mp hs1 with rfl | hs1
    · exact absurd rfl hs2
    · exact hdropX s hs1
  have hle := hmin (q :: P.drop J) q a hq ha hQ hQX hQint
  simp only [List.length_cons, List.length_drop] at hle
  omega

/-- Maximality of `t` forces `w` to be nonadjacent to the second vertex `P[1]` of `P`. -/
private theorem not_adj_second_of_max_goodSeq {G : SimpleGraph V}
    {u w : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {P : List V} {a : V}
    (hA₀conn : ConnectedSet G A₀)
    (hunbr : ∀ b ∈ A₀, ¬ G.Adj u b) (hwnbr : ∀ b ∈ A₀, ¬ G.Adj w b)
    (hgood : GoodSeq G u w A₀ x t)
    (hmaxt : ∀ x' : ℕ → V, ¬ GoodSeq G u w A₀ x' (t + 1))
    (ha : a ∈ A₀) (hP : IsPathFrom G P u a) (hn3 : 3 ≤ P.length)
    (hA₀X : ∀ b ∈ A₀, ¬ VertexComplete G b (wheelSystemX x t))
    (hdropXgen : ∀ k : ℕ, 1 ≤ k → ∀ s ∈ P.drop k, ¬ VertexComplete G s (wheelSystemX x t))
    (hclaim : ∀ q : V, (q = u ∨ q = w) → ∀ i, ∀ hi : i < P.length, 2 ≤ i → ¬ G.Adj q (P[i]'hi))
    (hPX : ∀ s ∈ P, s ∉ wheelSystemX x t)
    (hPint : ∀ s ∈ interior P, ¬ VertexComplete G s (wheelSystemX x t)) :
    ¬ G.Adj w (P[1]'(by omega)) := by
  classical
  obtain ⟨ht1, hinj, hnot, hcond1, hcond2, hcond3, hux, hwx⟩ := hgood
  have huXc : VertexComplete G u (wheelSystemX x t) := vc_wheelSystemX.mpr hux
  have hwXc : VertexComplete G w (wheelSystemX x t) := vc_wheelSystemX.mpr hwx
  have hn0 : 0 < P.length := by omega
  have h1n : 1 < P.length := by omega
  have hP0 : P[0]'hn0 = u := getElem_zero_of_head? hP.2.1 hn0
  have hPl : P[P.length - 1]'(by omega) = a := getElem_last_of_getLast? hP.2.2 hn0
  set p1 : V := P[1]'h1n with hp1def
  have hup1 : G.Adj u p1 := by
    have h := path_adj_succ hP.1 (show 0 + 1 < P.length by omega)
    rw [hP0] at h
    exact h
  have hp1X : ¬ VertexComplete G p1 (wheelSystemX x t) :=
    hPint _ (getElem_mem_interior hP.1 h1n (le_refl 1) (by omega))
  have hp1notX : p1 ∉ wheelSystemX x t := hPX _ (List.getElem_mem h1n)
  have hp1A₀ : p1 ∉ A₀ := fun hc => hunbr p1 hc hup1
  have hp1u : p1 ≠ u := fun hc => hp1X (hc ▸ huXc)
  have hp1w : p1 ≠ w := fun hc => hp1X (hc ▸ hwXc)
  intro hwadj
  set x' : ℕ → V := fun j => if j = t + 1 then p1 else x j with hx'def
  have hx'le : ∀ j, j ≤ t → x' j = x j := fun j hj => by
    rw [hx'def]; exact ite_eq_right (by omega)
  have hx'top : x' (t + 1) = p1 := by rw [hx'def]; exact ite_eq_left rfl
  have hXeq : ∀ i, i ≤ t → wheelSystemX x' i = wheelSystemX x i := by
    intro i hi
    ext v
    constructor
    · rintro ⟨j, hj, hv⟩; exact ⟨j, hj, by rw [hv]; exact hx'le j (by omega)⟩
    · rintro ⟨j, hj, hv⟩; exact ⟨j, hj, by rw [hv]; exact (hx'le j (by omega)).symm⟩
  have hB2 : ∃ B : Set V, A₀ ⊆ B ∧ ConnectedSet G B ∧ (∃ b ∈ B, G.Adj (x' (t + 1)) b) ∧
      (∀ b ∈ B, ¬ G.Adj u b) ∧ (∀ b ∈ B, ¬ G.Adj w b) ∧
      (∀ b ∈ B, ¬ VertexComplete G b (wheelSystemX x' (t + 1 - 1))) := by
    refine ⟨A₀ ∪ {s : V | s ∈ P.drop 2}, Set.subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
    · exact connectedSet_union hA₀conn
        (connectedSet_setOf_mem_of_isChain
          (isChain_of_isPathList (isPathList_drop hP.1 (by omega))))
        (Or.inl ⟨a, ha, (mem_drop_iff' P 2 a).mpr ⟨P.length - 1, by omega, by omega, hPl⟩⟩)
    · refine ⟨P[2]'(by omega), Or.inr ((mem_drop_iff' P 2 _).mpr ⟨2, by omega, le_refl 2, rfl⟩), ?_⟩
      rw [hx'top, hp1def]
      exact path_adj_succ hP.1 (show 1 + 1 < P.length by omega)
    · rintro b (hb | hb)
      · exact hunbr b hb
      · obtain ⟨i', hi', h2i', rfl⟩ := (mem_drop_iff' P 2 b).mp hb
        exact hclaim u (Or.inl rfl) i' hi' h2i'
    · rintro b (hb | hb)
      · exact hwnbr b hb
      · obtain ⟨i', hi', h2i', rfl⟩ := (mem_drop_iff' P 2 b).mp hb
        exact hclaim w (Or.inr rfl) i' hi' h2i'
    · rw [show t + 1 - 1 = t from rfl, hXeq t (le_refl t)]
      rintro b (hb | hb)
      · exact hA₀X b hb
      · exact hdropXgen 2 (by omega) b hb
  refine hmaxt x' ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj k hk hjk
    by_cases hj' : j = t + 1 <;> by_cases hk' : k = t + 1
    · omega
    · exfalso
      rw [hj', hx'top, hx'le k (by omega)] at hjk
      exact hp1notX (hjk ▸ mem_wheelSystemX' (show k ≤ t by omega))
    · exfalso
      rw [hk', hx'top, hx'le j (by omega)] at hjk
      exact hp1notX (hjk.symm ▸ mem_wheelSystemX' (show j ≤ t by omega))
    · rw [hx'le j (by omega), hx'le k (by omega)] at hjk
      exact hinj j (by omega) k (by omega) hjk
  · intro j hj
    by_cases hj' : j = t + 1
    · rw [hj', hx'top]; exact ⟨hp1A₀, hp1u, hp1w⟩
    · rw [hx'le j (by omega)]; exact hnot j (by omega)
  · rw [hx'le 0 (by omega), hx'le 1 (by omega)]; exact hcond1
  · intro i hi hit
    by_cases hi' : i = t + 1
    · subst hi'; exact hB2
    · obtain ⟨B, hB1, hBc, hBn, hBz, hBy, hBX⟩ := hcond2 i hi (by omega)
      refine ⟨B, hB1, hBc, ?_, hBz, hBy, ?_⟩
      · rw [hx'le i (by omega)]; exact hBn
      · rw [hXeq (i - 1) (by omega)]; exact hBX
  · intro i hi hit
    by_cases hi' : i = t + 1
    · subst hi'
      rw [hx'top, show t + 1 - 1 = t from rfl, hXeq t (le_refl t)]
      exact hp1X
    · rw [hx'le i (by omega), hXeq (i - 1) (by omega)]
      exact hcond3 i hi (by omega)
  · intro j hj
    by_cases hj' : j = t + 1
    · rw [hj', hx'top]; exact hup1
    · rw [hx'le j (by omega)]; exact hux j (by omega)
  · intro j hj
    by_cases hj' : j = t + 1
    · rw [hj', hx'top]; exact hwadj
    · rw [hx'le j (by omega)]; exact hwx j (by omega)

/-- A shortest path from `u` to `A₀` avoiding `X` and `X`-complete interior vertices yields a
`{w} ∪ X`-complete vertex `u` adjacent to `wheelSystemA G w A₀ x t`, contradicting
`no_complete_vertex_adj_wheelSystemA`. -/
private theorem endgame [Finite V] {G : SimpleGraph V} (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    {u w : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {P : List V} {a : V}
    (hA₀ne : A₀.Nonempty) (hA₀conn : ConnectedSet G A₀)
    (huA₀ : u ∉ A₀) (hwA₀ : w ∉ A₀)
    (hunbr : ∀ b ∈ A₀, ¬ G.Adj u b) (hwnbr : ∀ b ∈ A₀, ¬ G.Adj w b)
    (huw : G.Adj u w)
    (hgood : GoodSeq G u w A₀ x t)
    (hmaxt : ∀ x' : ℕ → V, ¬ GoodSeq G u w A₀ x' (t + 1))
    (ha : a ∈ A₀) (hP : IsPathFrom G P u a)
    (hPX : ∀ s ∈ P, s ∉ wheelSystemX x t)
    (hPint : ∀ s ∈ interior P, ¬ VertexComplete G s (wheelSystemX x t))
    (hmin : ∀ (Q : List V) (q b : V), (q = u ∨ q = w) → b ∈ A₀ → IsPathFrom G Q q b →
      (∀ s ∈ Q, s ∉ wheelSystemX x t) →
      (∀ s ∈ interior Q, ¬ VertexComplete G s (wheelSystemX x t)) →
      P.length ≤ Q.length) :
    False := by
  have := Fintype.ofFinite V
  classical
  have hgood' := hgood
  obtain ⟨ht1, -, -, hcond1, -, -, hux, hwx⟩ := hgood'
  have huXc : VertexComplete G u (wheelSystemX x t) := vc_wheelSystemX.mpr hux
  have hwXc : VertexComplete G w (wheelSystemX x t) := vc_wheelSystemX.mpr hwx
  have hA₀X : ∀ b ∈ A₀, ¬ VertexComplete G b (wheelSystemX x t) := by
    intro b hb hc
    refine hcond1.2.2 b hb ?_
    rintro v (rfl | rfl)
    · exact hc _ (mem_wheelSystemX' (Nat.zero_le t))
    · exact hc _ (mem_wheelSystemX' ht1)
  set n := P.length with hn
  have hn0 : 0 < n := path_length_pos hP.1
  have hP0 : P[0]'hn0 = u := getElem_zero_of_head? hP.2.1 hn0
  have hPl : P[n - 1]'(by omega) = a := getElem_last_of_getLast? hP.2.2 hn0
  have hn2 : 2 ≤ n := by
    by_contra hc
    have : u = a := by rw [← hP0, ← hPl]; exact gidx P (by omega) _ _
    exact huA₀ (this ▸ ha)
  have hn3 : 3 ≤ n := by
    by_contra hc
    have hadj : G.Adj (P[0]'hn0) (P[1]'(by omega)) := path_adj_succ hP.1 (by omega)
    rw [hP0] at hadj
    refine hunbr a ha ?_
    have : P[1]'(by omega) = a := by rw [← hPl]; exact gidx P (by omega) _ _
    rwa [this] at hadj
  have h1n : 1 < n := by omega
  have hclaim := no_late_adj_of_min_path huA₀ hwA₀ hunbr hwnbr huXc hwXc hA₀X ha hP hPX hPint hmin
  have hdropXgen : ∀ k : ℕ, 1 ≤ k →
      ∀ s ∈ P.drop k, ¬ VertexComplete G s (wheelSystemX x t) := by
    intro k hk s hs
    obtain ⟨i', hi', hki', rfl⟩ := (mem_drop_iff' P k s).mp hs
    by_cases hlast : i' = n - 1
    · have : P[i']'hi' = a := by rw [← hPl]; exact gidx P hlast _ _
      rw [this]; exact hA₀X a ha
    · exact hPint _ (getElem_mem_interior hP.1 hi' (by omega) (by omega))
  have hwp1 : ¬ G.Adj w (P[1]'h1n) :=
    not_adj_second_of_max_goodSeq hA₀conn hunbr hwnbr hgood hmaxt ha hP hn3 hA₀X hdropXgen
      hclaim hPX hPint
  have hup1 : G.Adj u (P[1]'h1n) := by
    have h := path_adj_succ hP.1 (show 0 + 1 < n by omega)
    rw [hP0] at h
    exact h
  have hframeW : IsFrame G w A₀ := ⟨hA₀ne, hA₀conn, hwA₀, hwnbr⟩
  have hwsW : IsWheelSystem G w A₀ x t := isWheelSystem_of_goodSeq (goodSeq_swap hgood)
  have hBmem : (A₀ ∪ {s : V | s ∈ P.drop 1}) ∈
      {A : Set V | A₀ ⊆ A ∧ ConnectedSet G A ∧ (∀ v ∈ A, ¬ G.Adj w v) ∧
        (∀ v ∈ A, ¬ VertexComplete G v (wheelSystemX x t))} := by
    refine ⟨Set.subset_union_left, ?_, ?_, ?_⟩
    · exact connectedSet_union hA₀conn
        (connectedSet_setOf_mem_of_isChain (isChain_of_isPathList (isPathList_drop hP.1 h1n)))
        (Or.inl ⟨a, ha, (mem_drop_iff' P 1 a).mpr ⟨n - 1, by omega, by omega, hPl⟩⟩)
    · rintro b (hb | hb)
      · exact hwnbr b hb
      · obtain ⟨i', hi', h1i', rfl⟩ := (mem_drop_iff' P 1 b).mp hb
        by_cases hone : i' = 1
        · have : P[i']'hi' = P[1]'h1n := gidx P hone _ _
          rw [this]; exact hwp1
        · exact hclaim w (Or.inr rfl) i' hi' (by omega)
    · rintro b (hb | hb)
      · exact hA₀X b hb
      · exact hdropXgen 1 (by omega) b hb
  have hBsub : (A₀ ∪ {s : V | s ∈ P.drop 1}) ⊆ wheelSystemA G w A₀ x t :=
    Set.subset_sUnion_of_mem hBmem
  refine no_complete_vertex_adj_wheelSystemA G hG hbsp w A₀ hframeW x t hwsW ⟨u, ?_, ?_, ?_⟩
  · rintro (hc | hc)
    · exact G.irrefl (hc ▸ huw)
    · exact G.irrefl (huXc u hc)
  · rintro v (rfl | hv)
    · exact huw
    · exact huXc v hv
  · exact ⟨P[1]'h1n, hBsub (Or.inr ((mem_drop_iff' P 1 _).mpr ⟨1, h1n, le_refl 1, rfl⟩)), hup1⟩

/-! ### Core induction on wheel-system height -/

/-- The initial two-vertex sequence `x₀, x₁` forms a height-1 `GoodSeq` with `X₁ = {x₀, x₁}`. -/
private theorem goodSeq_base_one {G : SimpleGraph V} {z y x₀ x₁ : V} {A₀ : Set V}
    (hx₀A₀ : ∃ b ∈ A₀, G.Adj x₀ b) (hx₁A₀ : ∃ b ∈ A₀, G.Adj x₁ b)
    (hA₀nc : ∀ b ∈ A₀, ¬ VertexComplete G b ({x₀, x₁} : Set V))
    (hx₀x₁ : x₀ ≠ x₁) (hnadj01 : ¬ G.Adj x₁ x₀)
    (hx₀A : x₀ ∉ A₀) (hx₁A : x₁ ∉ A₀)
    (hx₀z : x₀ ≠ z) (hx₁z : x₁ ≠ z) (hx₀y : x₀ ≠ y) (hx₁y : x₁ ≠ y)
    (hzx₀ : G.Adj z x₀) (hzx₁ : G.Adj z x₁) (hyx₀ : G.Adj y x₀) (hyx₁ : G.Adj y x₁) :
    ∃ xs : ℕ → V, GoodSeq G z y A₀ xs 1 ∧ wheelSystemX xs 1 = ({x₀, x₁} : Set V) := by
  classical
  let xs : ℕ → V := fun j => if j = 0 then x₀ else x₁
  have hxs0 : xs 0 = x₀ := ite_eq_left rfl
  have hxs1 : xs 1 = x₁ := ite_eq_right (by omega)
  have hX0 : wheelSystemX xs 0 = ({x₀} : Set V) := by
    ext v
    simp only [wheelSystemX, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have : j = 0 := by omega
      rw [this, hxs0]
    · rintro rfl; exact ⟨0, le_refl 0, hxs0.symm⟩
  have hX1 : wheelSystemX xs 1 = ({x₀, x₁} : Set V) := by
    ext v
    simp only [wheelSystemX, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      interval_cases j
      · exact Or.inl hxs0
      · exact Or.inr hxs1
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, hxs0.symm⟩
      · exact ⟨1, by omega, hxs1.symm⟩
  refine ⟨xs, ⟨le_refl 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hX1⟩
  · intro j hj k hk hjk
    interval_cases j <;> interval_cases k <;> simp_all
  · intro j hj
    interval_cases j
    · rw [hxs0]; exact ⟨hx₀A, hx₀z, hx₀y⟩
    · rw [hxs1]; exact ⟨hx₁A, hx₁z, hx₁y⟩
  · rw [hxs0, hxs1]; exact ⟨hx₀A₀, hx₁A₀, hA₀nc⟩
  · intro i hi hit; omega
  · intro i hi hit
    have : i = 1 := by omega
    subst this
    rw [hxs1, show (1 : ℕ) - 1 = 0 from rfl, hX0]
    intro hc
    exact hnadj01 (hc x₀ rfl)
  · intro j hj
    interval_cases j
    · rw [hxs0]; exact hzx₀
    · rw [hxs1]; exact hzx₁
  · intro j hj
    interval_cases j
    · rw [hxs0]; exact hyx₀
    · rw [hxs1]; exact hyx₁

/-- Any frame `(z, A₀)` with an adjacent partner `y` and nonadjacent common neighbours `x₀, x₁`
that each see `A₀` while no vertex of `A₀` sees both leads to a contradiction in `F₉` with no
balanced skew partition. -/
private theorem core [Finite V] {G : SimpleGraph V} (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    {z y x₀ x₁ : V} {A₀ : Set V}
    (hA₀ne : A₀.Nonempty) (hA₀conn : ConnectedSet G A₀)
    (hzA₀ : z ∉ A₀) (hyA₀ : y ∉ A₀)
    (hznbr : ∀ b ∈ A₀, ¬ G.Adj z b)
    (hzy : G.Adj z y)
    (hx₀A₀ : ∃ b ∈ A₀, G.Adj x₀ b) (hx₁A₀ : ∃ b ∈ A₀, G.Adj x₁ b)
    (hA₀nc : ∀ b ∈ A₀, ¬ VertexComplete G b ({x₀, x₁} : Set V))
    (hx₀x₁ : x₀ ≠ x₁) (hnadj01 : ¬ G.Adj x₁ x₀)
    (hx₀A : x₀ ∉ A₀) (hx₁A : x₁ ∉ A₀)
    (hx₀z : x₀ ≠ z) (hx₁z : x₁ ≠ z) (hx₀y : x₀ ≠ y) (hx₁y : x₁ ≠ y)
    (hzx₀ : G.Adj z x₀) (hzx₁ : G.Adj z x₁) (hyx₀ : G.Adj y x₀) (hyx₁ : G.Adj y x₁) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨xs, hbase, hX1⟩ :=
    goodSeq_base_one hx₀A₀ hx₁A₀ hA₀nc hx₀x₁ hnadj01 hx₀A hx₁A hx₀z hx₁z hx₀y hx₁y
      hzx₀ hzx₁ hyx₀ hyx₁
  have hA₀sub : A₀ ⊆ wheelSystemA G z A₀ xs 1 := by
    refine Set.subset_sUnion_of_mem ⟨le_refl _, hA₀conn, hznbr, ?_⟩
    rw [hX1]; exact hA₀nc
  have hynbr : ∀ b ∈ A₀, ¬ G.Adj y b := by
    intro b hb hadj
    refine no_complete_vertex_adj_wheelSystemA G hG hbsp z A₀ ⟨hA₀ne, hA₀conn, hzA₀, hznbr⟩ xs 1
      (isWheelSystem_of_goodSeq hbase) ⟨y, ?_, ?_, b, hA₀sub hb, hadj⟩
    · rw [hX1]
      rintro (hc | hc | hc)
      · exact G.irrefl (hc ▸ hzy)
      · exact hx₀y hc.symm
      · exact hx₁y hc.symm
    · rw [hX1]
      rintro v (rfl | rfl | rfl)
      · exact hzy.symm
      · exact hyx₀
      · exact hyx₁
  have hbd : ∀ s : ℕ, (∃ x : ℕ → V, GoodSeq G z y A₀ x s) → s ≤ Fintype.card V := by
    rintro s ⟨x, hx⟩
    have hinj := hx.2.1
    have h1 : ((Finset.range (s + 1)).image x).card = (Finset.range (s + 1)).card := by
      refine Finset.card_image_of_injOn ?_
      intro p hp q hq hpq
      exact hinj p (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hp) q
        (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hq) hpq
    have h2 := Finset.card_le_univ ((Finset.range (s + 1)).image x)
    rw [h1, Finset.card_range] at h2
    omega
  obtain ⟨t, ⟨x, hgood⟩, hmax⟩ :=
    exists_max_nat (fun s => ∃ x : ℕ → V, GoodSeq G z y A₀ x s) id
      (Fintype.card V) hbd ⟨1, xs, hbase⟩
  have hmaxt : ∀ x' : ℕ → V, ¬ GoodSeq G z y A₀ x' (t + 1) := fun x' hc => by
    have hle : t + 1 ≤ t := hmax (t + 1) ⟨x', hc⟩
    omega
  have hgood' := hgood
  obtain ⟨ht1, -, hnot, hcond1, -, -, hzx, hyx⟩ := hgood'
  set X : Set V := wheelSystemX x t with hXdef
  have hzXc : VertexComplete G z X := vc_wheelSystemX.mpr hzx
  have hyXc : VertexComplete G y X := vc_wheelSystemX.mpr hyx
  have hA₀X : ∀ b ∈ A₀, ¬ VertexComplete G b X := by
    intro b hb hc
    refine hcond1.2.2 b hb ?_
    rintro v (rfl | rfl)
    · exact hc _ (mem_wheelSystemX' (Nat.zero_le t))
    · exact hc _ (mem_wheelSystemX' ht1)
  have hA₀nX : ∀ b ∈ A₀, b ∉ X := by
    rintro b hb ⟨j, hj, rfl⟩
    exact (hnot j hj).1 hb
  have ⟨⟨⟨hF6, _⟩, _⟩, _⟩ := hG
  have hno : ¬ AdmitsSkewPartition G := fun h =>
    hbsp (admitsBalancedSkewPartition_of_admitsSkewPartition G hF6 h)
  have hXne : X.Nonempty := ⟨x 0, mem_wheelSystemX' (Nat.zero_le t)⟩
  have hNne : {q : V | VertexComplete G q X}.Nonempty := ⟨z, hzXc⟩
  have hB := not_anticonnectedSet_separator_of_nonempty (G := G) hXne hNne
  have hA₀A : ∀ b ∈ A₀, b ∈ (X ∪ {q : V | VertexComplete G q X})ᶜ := fun b hb =>
    mem_compl_separator_iff.mpr ⟨hA₀nX b hb, hA₀X b hb⟩
  obtain ⟨a₀, ha₀⟩ : ∃ b : V, b ∈ A₀ := id hA₀ne
  have hAne : ((X ∪ {q : V | VertexComplete G q X})ᶜ).Nonempty := ⟨a₀, hA₀A a₀ ha₀⟩
  have hyX : y ∉ X := by
    rintro ⟨j, hj, rfl⟩
    exact (hnot j hj).2.2 rfl
  have hyattach := exists_adj_compl_separator_of_no_skew_partition
    hno hXne hyXc ⟨z, hzXc, hzy.ne⟩ hAne
  obtain ⟨P₁, hP₁, hP₁X, hP₁int⟩ :=
    exists_path_interior_avoiding_of_no_skew_partition
      hno hB hyX (hA₀nX a₀ ha₀) (Or.inr hyattach) (Or.inl (hA₀A a₀ ha₀))
  -- Choose a shortest path from `{z, y}` to `A₀` avoiding `X` and `X`-complete interior vertices.
  obtain ⟨P, ⟨q, b, hq, hb, hpath, hs, hsi⟩, hmin⟩ :=
    exists_min_nat
      (fun Q : List V => ∃ q b : V, (q = z ∨ q = y) ∧ b ∈ A₀ ∧ IsPathFrom G Q q b ∧
        (∀ s ∈ Q, s ∉ X) ∧ (∀ s ∈ interior Q, ¬ VertexComplete G s X))
      List.length ⟨P₁, y, a₀, Or.inr rfl, ha₀, hP₁, hP₁X, hP₁int⟩
  -- Apply the endgame with the starting endpoint of `P` first.
  rcases hq with rfl | rfl
  · exact endgame hG hbsp hA₀ne hA₀conn hzA₀ hyA₀ hznbr hynbr hzy hgood hmaxt hb hpath hs hsi
      (fun Q q' b' hq' hb' hpath' hs' hsi' =>
        hmin Q ⟨q', b', hq', hb', hpath', hs', hsi'⟩)
  · refine endgame hG hbsp hA₀ne hA₀conn hyA₀ hzA₀ hynbr hznbr hzy.symm
      (goodSeq_swap hgood) (fun x' hc => hmaxt x' (goodSeq_swap hc)) hb hpath hs hsi ?_
    intro Q q' b' hq' hb' hpath' hs' hsi'
    exact hmin Q ⟨q', b', hq'.symm, hb', hpath', hs', hsi'⟩

/-- Deleting the first three vertices of a hole of length at least six leaves a connected set. -/
private theorem connectedSet_hole_drop_three {G : SimpleGraph V} {D : List V}
    (hDhole : IsHoleList G D) :
    ConnectedSet G {s : V | s ∈ D.drop 3} := by
  refine connectedSet_setOf_mem_of_isChain ?_
  refine List.isChain_iff_getElem.mpr ?_
  intro i hi
  rw [List.length_drop] at hi
  have e1 : (D.drop 3)[i]'(by rw [List.length_drop]; omega) = D[3 + i]'(by omega) := by
    rw [List.getElem_drop]
  have e2 : (D.drop 3)[i + 1]'(by rw [List.length_drop]; omega) = D[3 + i + 1]'(by omega) := by
    rw [List.getElem_drop]
    exact gidx D (by omega) _ _
  rw [e1, e2]
  exact hole_adj_succ hDhole (by omega)

/-- On a hole of length at least six, no vertex at index at least `3` is adjacent to both
index `0` and index `2`. -/
private theorem not_vertexComplete_zero_two_of_ge_three {G : SimpleGraph V} {D : List V}
    (hDhole : IsHoleList G D) (hm6 : 6 ≤ D.length) {i : ℕ} (hi : i < D.length) (h3i : 3 ≤ i) :
    ¬ VertexComplete G (D[i]'hi) ({D[0]'(by omega), D[2]'(by omega)} : Set V) := by
  intro hcomp
  have hb1 : G.Adj (D[i]'hi) (D[0]'(by omega)) := hcomp _ (Or.inl rfl)
  have hb3 : G.Adj (D[i]'hi) (D[2]'(by omega)) := hcomp _ (Or.inr rfl)
  rcases (hole_adj_iff hDhole hi (by omega)).mp hb1 with e1 | e1
  · have hwrap : i + 1 = D.length := by
      by_cases hc : i + 1 = D.length
      · exact hc
      · rw [Nat.mod_eq_of_lt (by omega)] at e1; omega
    rcases (hole_adj_iff hDhole hi (by omega)).mp hb3 with e2 | e2
    · rw [hwrap, Nat.mod_self] at e2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at e2; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at e1; omega

/-- Let `G` be in `F₉` with no balanced skew partition, and let `C` be a hole of length at least
six. Then no vertex off `C` is adjacent to three consecutive vertices of `C`. This is statement 23.4
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem not_exists_three_consecutive_neighbours [Finite V] (G : SimpleGraph V) (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ∀ C : List V, IsHoleList G C → 6 ≤ holeLength C →
        ¬ ∃ v : V, v ∉ C ∧ ∃ c₁ c₂ c₃ : V,
            (∃ k : ℕ, [c₁, c₂, c₃] <+: C.rotate k) ∧
            G.Adj v c₁ ∧ G.Adj v c₂ ∧ G.Adj v c₃ := by
  have := Fintype.ofFinite V
  classical
  rintro C hC h6 ⟨v, hvC, c₁, c₂, c₃, ⟨k, tl, htl⟩, hvc₁, hvc₂, hvc₃⟩
  set D : List V := C.rotate k with hD
  have hDhole : IsHoleList G D := isHoleList_rotate hC k
  have hDlen : D.length = C.length := by rw [hD, List.length_rotate]
  have hm6 : 6 ≤ D.length := by rw [hDlen]; exact h6
  have hDeq : D = c₁ :: c₂ :: c₃ :: tl := htl.symm
  have h0m : 0 < D.length := by omega
  have h1m : 1 < D.length := by omega
  have h2m : 2 < D.length := by omega
  have h3m : 3 < D.length := by omega
  have hd0 : D[0]'h0m = c₁ := by simp [hDeq]
  have hd1 : D[1]'h1m = c₂ := by simp [hDeq]
  have hd2 : D[2]'h2m = c₃ := by simp [hDeq]
  have hvD : v ∉ D := by rw [hD]; exact fun hc => hvC (List.mem_rotate.mp hc)
  set A₀ : Set V := {b : V | b ∈ D ∧ b ≠ c₁ ∧ b ≠ c₂ ∧ b ≠ c₃}
  have hA₀iff : ∀ b : V, b ∈ A₀ ↔ ∃ i, ∃ h : i < D.length, 3 ≤ i ∧ D[i]'h = b := by
    intro b
    constructor
    · rintro ⟨hbD, hb1, hb2, hb3⟩
      obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hbD
      refine ⟨i, hi, ?_, hib⟩
      by_contra hc
      interval_cases i
      · exact hb1 (by rw [← hib]; exact hd0)
      · exact hb2 (by rw [← hib]; exact hd1)
      · exact hb3 (by rw [← hib]; exact hd2)
    · rintro ⟨i, hi, h3i, rfl⟩
      refine ⟨List.getElem_mem hi, ?_, ?_, ?_⟩
      · rw [← hd0]; exact hole_ne_of_ne_index hDhole hi h0m (by omega)
      · rw [← hd1]; exact hole_ne_of_ne_index hDhole hi h1m (by omega)
      · rw [← hd2]; exact hole_ne_of_ne_index hDhole hi h2m (by omega)
  have hA₀ne : A₀.Nonempty := ⟨D[3]'h3m, (hA₀iff _).mpr ⟨3, h3m, le_refl 3, rfl⟩⟩
  have hA₀eq : A₀ = {s : V | s ∈ D.drop 3} := by
    ext b
    rw [hA₀iff b]
    simp only [Set.mem_ofPred_eq]
    rw [mem_drop_iff' D 3 b]
  have hA₀conn : ConnectedSet G A₀ := by
    rw [hA₀eq]; exact connectedSet_hole_drop_three hDhole
  have hznbr : ∀ b ∈ A₀, ¬ G.Adj c₂ b := by
    intro b hb
    obtain ⟨i, hi, h3i, rfl⟩ := (hA₀iff b).mp hb
    rw [← hd1]
    refine hole_not_adj_of_gap hDhole h1m hi ?_ ?_
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases hc : i + 1 = D.length
      · rw [hc, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hx₀A₀ : ∃ b ∈ A₀, G.Adj c₁ b := by
    refine ⟨D[D.length - 1]'(by omega),
      (hA₀iff _).mpr ⟨D.length - 1, by omega, by omega, rfl⟩, ?_⟩
    rw [← hd0]
    exact (hole_adj_wrap hDhole).symm
  have hx₁A₀ : ∃ b ∈ A₀, G.Adj c₃ b := by
    refine ⟨D[3]'h3m, (hA₀iff _).mpr ⟨3, h3m, le_refl 3, rfl⟩, ?_⟩
    rw [← hd2]
    exact hole_adj_succ hDhole (by omega)
  have hA₀nc : ∀ b ∈ A₀, ¬ VertexComplete G b ({c₁, c₃} : Set V) := by
    intro b hb
    obtain ⟨i, hi, h3i, rfl⟩ := (hA₀iff b).mp hb
    rw [← hd0, ← hd2]
    exact not_vertexComplete_zero_two_of_ge_three hDhole hm6 hi h3i
  have hx₀x₁ : c₁ ≠ c₃ := by
    rw [← hd0, ← hd2]; exact hole_ne_of_ne_index hDhole h0m h2m (by omega)
  have hnadj01 : ¬ G.Adj c₃ c₁ := by
    rw [← hd0, ← hd2]
    refine hole_not_adj_of_gap hDhole h2m h0m ?_ ?_
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hc₁A : c₁ ∉ A₀ := by rintro ⟨-, hc, -, -⟩; exact hc rfl
  have hc₂A : c₂ ∉ A₀ := by rintro ⟨-, -, hc, -⟩; exact hc rfl
  have hc₃A : c₃ ∉ A₀ := by rintro ⟨-, -, -, hc⟩; exact hc rfl
  have hvA : v ∉ A₀ := by rintro ⟨hc, -, -, -⟩; exact hvD hc
  have hx₀z : c₁ ≠ c₂ := by
    rw [← hd0, ← hd1]; exact hole_ne_of_ne_index hDhole h0m h1m (by omega)
  have hx₁z : c₃ ≠ c₂ := by
    rw [← hd2, ← hd1]; exact hole_ne_of_ne_index hDhole h2m h1m (by omega)
  have hzx₀ : G.Adj c₂ c₁ := by
    rw [← hd0, ← hd1]; exact (hole_adj_succ hDhole (by omega)).symm
  have hzx₁ : G.Adj c₂ c₃ := by
    rw [← hd1, ← hd2]; exact hole_adj_succ hDhole (by omega)
  exact core hG hbsp hA₀ne hA₀conn hc₂A hvA hznbr hvc₂.symm hx₀A₀ hx₁A₀ hA₀nc hx₀x₁ hnadj01
    hc₁A hc₃A hx₀z hx₁z hvc₁.ne' hvc₃.ne' hzx₀ hzx₁ hvc₁ hvc₃

end PaperLib.PerfectGraph
