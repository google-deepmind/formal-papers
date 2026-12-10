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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.FourCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.RimSurgery
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TriplePath.ExistsTriplePath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Exactly four complete rim edges

Choose an optimal wheel `(C, Y)` such that `C` has as few `Y`-complete edges as possible. Then
exactly four edges of `C` are `Y`-complete.

## Main results

* `exactly_four_yEdges`: exactly four complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-! ### Three positions of a cycle cannot be pairwise consecutive -/

/-- In the cyclic order on `{0, …, n−1}` with `n ≥ 4`, three distinct positions cannot be
pairwise cyclically consecutive. -/
private theorem no_three_cyc_adj {n a b c : ℕ} (hn : 4 ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n)
    (h1 : b = (a + 1) % n ∨ a = (b + 1) % n)
    (h2 : c = (a + 1) % n ∨ a = (c + 1) % n)
    (h3 : c = (b + 1) % n ∨ b = (c + 1) % n) : False := by
  have key : ∀ x : ℕ, x < n →
      ((x + 1) % n = x + 1 ∧ x + 1 < n) ∨ ((x + 1) % n = 0 ∧ x + 1 = n) := by
    intro x hx
    rcases Nat.lt_or_ge (x + 1) n with h | h
    · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
    · have he : x + 1 = n := by omega
      exact Or.inr ⟨by rw [he]; exact Nat.mod_self n, he⟩
  rcases key a ha with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
    rcases key b hb with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
      rcases key c hc with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;>
        simp only [e1, e2, e3] at h1 h2 h3 <;> omega

/-! ### Locating a `Y`-complete edge of the rim at a cyclic position -/

/-- Every `Y`-complete edge of a hole occurs at one of its cyclic positions. -/
theorem exists_pos_of_yEdge (hC : IsHoleList G C) {a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (hE : EdgeComplete G Y a b) :
    ∃ m : ℕ, m < C.length ∧ CycEdge G Y C m ∧
      ((C[m % C.length]? = some a ∧ C[(m + 1) % C.length]? = some b) ∨
        (C[m % C.length]? = some b ∧ C[(m + 1) % C.length]? = some a)) := by
  have hn : 0 < C.length := by have := hC.1; omega
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
  have hadj : G.Adj (C[i]'hi) (C[j]'hj) := by rw [hia, hjb]; exact hE.1
  rcases (hole_adj_iff hC hi hj).mp hadj with h | h
  · refine ⟨i, hi, ?_, Or.inl ⟨?_, ?_⟩⟩
    · exact ⟨a, b, by rw [Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi, hia],
        by rw [← h, List.getElem?_eq_getElem hj, hjb], hE⟩
    · rw [Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi, hia]
    · rw [← h, List.getElem?_eq_getElem hj, hjb]
  · refine ⟨j, hj, ?_, Or.inr ⟨?_, ?_⟩⟩
    · exact ⟨b, a, by rw [Nat.mod_eq_of_lt hj, List.getElem?_eq_getElem hj, hjb],
        by rw [← h, List.getElem?_eq_getElem hi, hia], edgeComplete_symm hE⟩
    · rw [Nat.mod_eq_of_lt hj, List.getElem?_eq_getElem hj, hjb]
    · rw [← h, List.getElem?_eq_getElem hi, hia]

/-! ### Three `Y`-complete edges give two disjoint ones -/

/-- A hole with at least three `Y`-complete edges carries two disjoint `Y`-complete edges. -/
private theorem exists_disjoint_yEdges [Finite V] (hC : IsHoleList G C)
    (h3 : 3 ≤ yEdgeCount G Y C) :
    ∃ a b c d : V, a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
      EdgeComplete G Y a b ∧ EdgeComplete G Y c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have := Fintype.ofFinite V
  classical
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  rw [yEdgeCount_eq_card hC, cycCount] at h3
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hmem : ∀ x ∈ ({p, q, r} : Finset ℕ), x < C.length ∧ CycEdge G Y C x := by
    intro x hx
    have := Finset.mem_filter.mp (hTsub hx)
    exact ⟨Finset.mem_range.mp this.1, this.2⟩
  obtain ⟨hp, hpe⟩ := hmem p (by simp)
  obtain ⟨hq, hqe⟩ := hmem q (by simp)
  obtain ⟨hr, hre⟩ := hmem r (by simp)
  have hpair : ∃ i j : ℕ, i < C.length ∧ j < C.length ∧ i ≠ j ∧
      CycEdge G Y C i ∧ CycEdge G Y C j ∧
      ¬ (j = (i + 1) % C.length) ∧ ¬ (i = (j + 1) % C.length) := by
    by_cases h1 : (q = (p + 1) % C.length ∨ p = (q + 1) % C.length)
    · by_cases h2 : (r = (p + 1) % C.length ∨ p = (r + 1) % C.length)
      · by_cases h3' : (r = (q + 1) % C.length ∨ q = (r + 1) % C.length)
        · exact absurd (no_three_cyc_adj hn4 hp hq hr h1 h2 h3') id
        · exact ⟨q, r, hq, hr, hqr, hqe, hre, fun h => h3' (Or.inl h),
            fun h => h3' (Or.inr h)⟩
      · exact ⟨p, r, hp, hr, hpr, hpe, hre, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
    · exact ⟨p, q, hp, hq, hpq, hpe, hqe, fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
  obtain ⟨i, j, hi, hj, hij, hie, hje, hnadj1, hnadj2⟩ := hpair
  refine ⟨C[i % C.length]'(Nat.mod_lt _ hn), C[(i + 1) % C.length]'(Nat.mod_lt _ hn),
    C[j % C.length]'(Nat.mod_lt _ hn), C[(j + 1) % C.length]'(Nat.mod_lt _ hn),
    List.getElem_mem _, List.getElem_mem _, List.getElem_mem _, List.getElem_mem _,
    (cycEdge_iff_getElem hn i).mp hie, (cycEdge_iff_getElem hn j).mp hje, ?_, ?_, ?_, ?_⟩
  · exact hole_ne_of_ne_index hC _ _ (by
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]; exact hij)
  · exact hole_ne_of_ne_index hC _ _ (by
      rw [Nat.mod_eq_of_lt hi]; exact hnadj2)
  · exact hole_ne_of_ne_index hC _ _ (by
      rw [Nat.mod_eq_of_lt hj]; intro h; exact hnadj1 h.symm)
  · refine hole_ne_of_ne_index hC _ _ ?_
    intro h
    have h2 : i % C.length = j % C.length := Nat.ModEq.add_right_cancel' 1 h
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
    exact hij h2

/-- A hole of length at least six, disjoint from a nonempty anticonnected `Y` and carrying at least
three `Y`-complete edges, is the rim of a wheel with hub `Y`. -/
private theorem isWheel_of_three_yEdges' [Finite V] (hC : IsHoleList G C) (hlen : 6 ≤ holeLength C)
    (hYne : Y.Nonempty) (hYa : AnticonnectedSet G Y) (hCY : ∀ v ∈ C, v ∉ Y)
    (h3 : 3 ≤ yEdgeCount G Y C) : IsWheel G C Y :=
  ⟨hC, hlen, hYne, hYa, hCY, exists_disjoint_yEdges hC h3⟩

/-! ### The lower bound: at least four -/

/-- The rim of a wheel that carries two `Y`-complete edges meeting in a common vertex carries at
least three `Y`-complete edges. -/
private theorem three_le_yEdgeCount [Finite V] (hC : IsHoleList G C) (hw : IsWheel G C Y)
    {c₁ c₂ c₃ : V} (h1C : c₁ ∈ C) (h2C : c₂ ∈ C) (h3C : c₃ ∈ C) (h13 : c₁ ≠ c₃)
    (hE1 : EdgeComplete G Y c₁ c₂) (hE2 : EdgeComplete G Y c₂ c₃) :
    3 ≤ yEdgeCount G Y C := by
  have := Fintype.ofFinite V
  classical
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  obtain ⟨a, b, c, d, haC, hbC, hcC, hdC, hab, hcd, hac, had, hbc, hbd⟩ := hw.exists_edges
  obtain ⟨p₁, hp₁lt, hp₁e, hp₁v⟩ := exists_pos_of_yEdge hC h1C h2C hE1
  obtain ⟨p₂, hp₂lt, hp₂e, hp₂v⟩ := exists_pos_of_yEdge hC h2C h3C hE2
  obtain ⟨m₁, hm₁lt, hm₁e, hm₁v⟩ := exists_pos_of_yEdge hC haC hbC hab
  obtain ⟨m₂, hm₂lt, hm₂e, hm₂v⟩ := exists_pos_of_yEdge hC hcC hdC hcd
  -- the positions of the two rim edges through `c₂` are distinct
  have hp : p₁ ≠ p₂ := by
    rintro rfl
    rcases hp₁v with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;> rcases hp₂v with ⟨u2, v2⟩ | ⟨u2, v2⟩
    · rw [u1] at u2; exact hE1.1.ne (Option.some_inj.mp u2)
    · rw [u1] at u2; exact h13 (Option.some_inj.mp u2)
    · rw [v1] at v2; exact h13 (Option.some_inj.mp v2)
    · rw [u1] at u2; exact hE2.1.ne (Option.some_inj.mp u2)
  -- the two disjoint edges of the wheel sit at distinct positions
  have hm : m₁ ≠ m₂ := by
    rintro rfl
    rcases hm₁v with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;> rcases hm₂v with ⟨u2, v2⟩ | ⟨u2, v2⟩
    · rw [u1] at u2; exact hac (Option.some_inj.mp u2)
    · rw [u1] at u2; exact had (Option.some_inj.mp u2)
    · rw [u1] at u2; exact hbc (Option.some_inj.mp u2)
    · rw [u1] at u2; exact hbd (Option.some_inj.mp u2)
  -- one of `m₁, m₂` differs from both `p₁, p₂`
  have hkey : m₁ ∉ ({p₁, p₂} : Finset ℕ) ∨ m₂ ∉ ({p₁, p₂} : Finset ℕ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    -- then `{m₁, m₂} = {p₁, p₂}`, so `c₂` lies on both of the two disjoint edges
    have hc₂ : ∀ m : ℕ, (m = p₁ ∨ m = p₂) →
        (C[m % C.length]? = some c₂ ∨ C[(m + 1) % C.length]? = some c₂) := by
      rintro m (rfl | rfl)
      · rcases hp₁v with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl h
      · rcases hp₂v with ⟨h, -⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h
    have e₁ := hc₂ m₁ h1
    have e₂ := hc₂ m₂ h2
    -- `c₂ ∈ {a, b}` and `c₂ ∈ {c, d}`, contradicting disjointness
    have hmem₁ : c₂ = a ∨ c₂ = b := by
      rcases hm₁v with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;> rcases e₁ with h | h
      · rw [u1] at h; exact Or.inl (Option.some_inj.mp h).symm
      · rw [v1] at h; exact Or.inr (Option.some_inj.mp h).symm
      · rw [u1] at h; exact Or.inr (Option.some_inj.mp h).symm
      · rw [v1] at h; exact Or.inl (Option.some_inj.mp h).symm
    have hmem₂ : c₂ = c ∨ c₂ = d := by
      rcases hm₂v with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;> rcases e₂ with h | h
      · rw [u1] at h; exact Or.inl (Option.some_inj.mp h).symm
      · rw [v1] at h; exact Or.inr (Option.some_inj.mp h).symm
      · rw [u1] at h; exact Or.inr (Option.some_inj.mp h).symm
      · rw [v1] at h; exact Or.inl (Option.some_inj.mp h).symm
    rcases hmem₁ with rfl | rfl <;> rcases hmem₂ with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  -- three distinct positions carrying a `Y`-complete edge
  have hsub : ∃ S : Finset ℕ, S.card = 3 ∧
      S ⊆ (Finset.range C.length).filter (fun m => CycEdge G Y C m) := by
    rcases hkey with h | h
    · refine ⟨{p₁, p₂, m₁}, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        push Not at h
        rw [Finset.card_insert_of_notMem (by simp [hp, Ne.symm h.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by assumption), by assumption⟩
    · refine ⟨{p₁, p₂, m₂}, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        push Not at h
        rw [Finset.card_insert_of_notMem (by simp [hp, Ne.symm h.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by assumption), by assumption⟩
  obtain ⟨S, hScard, hSsub⟩ := hsub
  rw [yEdgeCount_eq_card hC, cycCount]
  calc (3 : ℕ) = S.card := hScard.symm
    _ ≤ _ := Finset.card_le_card hSsub

/-! ### Exactly four complete edges -/

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. If no
wheel with hub `Y` has fewer `Y`-complete rim edges than `C`, then exactly four edges of `C` are
`Y`-complete. -/
theorem exactly_four_yEdges [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (hmin : ∀ C' : List V, IsWheel G C' Y → yEdgeCount G Y C ≤ yEdgeCount G Y C') :
    yEdgeCount G Y C = 4 := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨c₁, c₂, c₃, P, hblock, h1Y, h2Y, h3Y, hP, hPne, hPCY, hPnc, hPno⟩ :=
    exists_triple_path_of_optimalWheel G hG hbsp C Y hopt
  obtain ⟨h1C, h2C, h3C, hnb⟩ := hole_triple hC hblock
  obtain ⟨hc13, -, -, hc2c1, hc2c3, -⟩ := hnb
  obtain ⟨C', hC'hole, hC'len, hC'Y, hC'mem, hcount, -⟩ :=
    exists_rim_surgery_of_wheel hw c₁ c₂ c₃ P hblock h1Y h2Y h3Y hP hPCY hPnc hPno
  have hub : yEdgeCount G Y C' ≤ 2 := by
    by_contra hcon
    have h3 : 3 ≤ yEdgeCount G Y C' := by omega
    have hwheel' : IsWheel G C' Y :=
      isWheel_of_three_yEdges' hC'hole hC'len hw.nonempty hw.anticonnected hC'Y h3
    have := hmin C' hwheel'
    omega
  have hlow : 3 ≤ yEdgeCount G Y C :=
    three_le_yEdgeCount hC hw h1C h2C h3C hc13 ⟨hc2c1.symm, h1Y, h2Y⟩ ⟨hc2c3, h2Y, h3Y⟩
  have heven : Even (yEdgeCount G Y C) := by
    rw [yEdgeCount]
    exact even_ncard_yEdges_of_wheel hBerge hw
  rw [Nat.even_iff] at heven
  omega

end PaperLib.PerfectGraph
