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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.Arcs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedNoLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEndsPath.EvenLength
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.CompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.FourNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.TwoHubsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No far neighbour gives a contradiction

Let `(C, Y)` be a wheel and `v` a vertex off `C ∪ Y` that is not `Y`-complete. This part of the
development proves that if a path `P` of `C` has ends adjacent to `v` of opposite wheel parity, then
`v` has a neighbour inside `P` or `P` is a single edge. This file finishes the case where `v` has no
neighbour in the far part of the rim. The rim layout is known from another file. If both paths
around the rim between the neighbours of `v` have length two, the rim has six vertices and only two
vertices are complete to `Y' ∪ {v}`, which contradicts the result on wheels with few complete
vertices. Otherwise a hole through `v` of length at least six has exactly two `Y'`-complete
vertices, so `Y'` has a hat or a leap. A `Y'`-complete vertex far from this hole rules both out.

## Main results

* `false_of_no_far_neighbour`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ## The hat -/

/-- Stated for an arbitrary base offset `k`, so that it can be applied to either of the two holes
`v-p₁-⋯-p_j-v` and `v-p_{j+1}-⋯-p_n-v`. -/
private theorem hat_of_hole [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hvY' : v ∉ Y') (hvZ : ¬ VertexComplete G v Y')
    (hCY' : ∀ w ∈ C, w ∉ Y') (hY'anti : AnticonnectedSet G Y')
    (hL4 : 4 ≤ L) (hLeven : Even L) (hL2 : L + 2 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hs : s + 1 < L)
    (hcomp : ∀ t, t ≤ L → (VertexComplete G (D t) Y' ↔ (t = s ∨ t = s + 1)))
    (w : V) (hw : VertexComplete G w Y') (hwY' : w ∉ Y')
    (hwnH : w ∉ rimArcHole C k L v)
    (hwH : ∀ z ∈ rimArcHole C k L v, ¬ G.Adj w z) :
    ∃ y ∈ Y', (∀ t, t ≤ L → (G.Adj y (D t) ↔ (t = s ∨ t = s + 1))) ∧ ¬ G.Adj y v := by
  classical
  have := Fintype.ofFinite V
  have hH : IsHoleList G (rimArcHole C k L v) :=
    rimArcHole_isHoleList hC hn hD hnn (by omega) hL2 hvC hvD
  have hmem : ∀ z : V, z ∈ rimArcHole C k L v ↔ ((∃ t, t ≤ L ∧ z = D t) ∨ z = v) :=
    fun z => mem_rimArcHole_iff (v := v) hn hD hnn (by omega)
  have hHY' : ∀ z ∈ rimArcHole C k L v, z ∉ Y' := by
    intro z hz
    rcases (hmem z).mp hz with ⟨t, ht, rfl⟩ | rfl
    · exact hCY' _ (rim_mem hn hD t)
    · exact hvY'
  have hHlen : (rimArcHole C k L v).length = L + 2 := rimArcHole_length (v := v) (by omega)
  have hsmem : D s ∈ rimArcHole C k L v := (hmem _).mpr (Or.inl ⟨s, by omega, rfl⟩)
  have hs1mem : D (s + 1) ∈ rimArcHole C k L v := (hmem _).mpr (Or.inl ⟨s + 1, by omega, rfl⟩)
  have hadjss : G.Adj (D s) (D (s + 1)) :=
    (rim_adj hC hn hD hnn (by omega) (by omega)).mpr (Or.inl rfl)
  have honlyH : ∀ z ∈ rimArcHole C k L v, VertexComplete G z Y' → (z = D s ∨ z = D (s + 1)) := by
    intro z hz hcz
    rcases (hmem z).mp hz with ⟨t, ht, rfl⟩ | rfl
    · rcases (hcomp t ht).mp hcz with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · exact absurd hcz hvZ
  rcases hat_or_leap_of_complete_edge G hBerge Y' hY'anti (rimArcHole C k L v) hH
      hHY'
      (by rw [holeLength, hHlen]; omega) (D s) (D (s + 1)) hsmem hs1mem hadjss
      ((hcomp s (by omega)).mpr (Or.inl rfl)) ((hcomp (s + 1) (by omega)).mpr (Or.inr rfl))
      honlyH with ⟨y, hyY', hhat⟩ | ⟨a, ha, b, hb, hleap⟩
  · -- the hat
    obtain ⟨-, -, -, -, hya, hyb, hyother⟩ := hhat
    refine ⟨y, hyY', ?_, ?_⟩
    · intro t ht
      constructor
      · intro hadj
        by_contra hcon
        push Not at hcon
        exact hyother (D t) ((hmem _).mpr (Or.inl ⟨t, ht, rfl⟩))
          (fun hh => hcon.1 (rim_inj hC hn hD hnn (by omega) (by omega) hh))
          (fun hh => hcon.2 (rim_inj hC hn hD hnn (by omega) (by omega) hh)) hadj
      · rintro (h | h)
        · rw [h]; exact hya
        · rw [h]; exact hyb
    · refine hyother v ((hmem _).mpr (Or.inr rfl)) ?_ ?_
      · intro hh; exact hvC (by rw [hh]; exact rim_mem hn hD s)
      · intro hh; exact hvC (by rw [hh]; exact rim_mem hn hD (s + 1))
  · exfalso
    have hbal : Balanced G {z : V | z ∈ rimArcHole C k L v} Y' :=
      balanced_of_complete_anticomplete_vertex G hBerge {z : V | z ∈ rimArcHole C k L v} Y'
        w
        (by
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          rintro (h | h)
          · exact hwnH h
          · exact hwY' h)
        hw (fun x hx => hwH x hx)
    have hHeven : Even (rimArcHole C k L v).length := by
      rw [hHlen, Nat.even_iff]
      rw [Nat.even_iff] at hLeven
      omega
    rcases hleap with h | h
    · exact not_leap_of_balanced hH hHeven hHY' hbal ha hb h
    · exact not_leap_of_balanced hH hHeven hHY' hbal ha hb h

/-! ## From the hat to the contradiction -/

/-- A singleton vertex set is anticonnected. -/
private theorem anticonnected_singleton {G : SimpleGraph V} (c : V) :
    AnticonnectedSet G ({c} : Set V) := by
  intro u v
  have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
  subst huv
  exact SimpleGraph.Reachable.refl u

/-- An arc with no `Z`-complete cyclic edge has `arcCount` equal to zero. -/
private theorem arcCount_zero_of {G : SimpleGraph V} {Z : Set V} {C : List V} {k : ℕ} :
    ∀ m : ℕ, (∀ t, t < m → ¬ CycEdge G Z C (k + t)) →
      arcCount G Z C k m = 0 := by
  intro m
  induction m with
  | zero => intro _; exact arcCount_zero Z k
  | succ m ih =>
      intro h
      have e1 : arcCount G Z C k (m + 1) = arcCount G Z C k m + arcCount G Z C (k + m) 1 :=
        arcCount_split Z k m 1
      rw [e1, ih (fun t ht => h t (by omega)), arcCount_one_neg (h m (by omega))]

/-- The short-arc configuration with `L = 2`, `s = 0`, and `c = 3` contradicts evenness of paths
between complete vertices on a hole. -/
private theorem false_of_short_arc_c_eq_three [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hnn : C.length = n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    (hvC : v ∉ C) (hvZ : ¬ VertexComplete G v Y')
    (hCY' : ∀ w ∈ C, w ∉ Y') (hY'anti : AnticonnectedSet G Y') (hn6 : 6 ≤ n)
    (hvfull : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = 2 ∨ t = 3 ∨ t = n - 1)))
    (hcomplete : ∀ t, t < n →
      (VertexComplete G (D t) Y' ↔ (t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4))) : False := by
  classical
  have := Fintype.ofFinite V
  let W : Set V := Y' ∪ {v}
  have hWanti : AnticonnectedSet G W := anticonnectedSet_union_singleton hY'anti hvZ
  have hWC : ∀ z ∈ W, z ∉ C := fun z hzw hz =>
    hzw.elim (hCY' z hz) (fun hzv => hvC (Set.mem_singleton_iff.mp hzv ▸ hz))
  let P : List V := rimArc C k 0 3
  have hP : IsPathFrom G P (D 0) (D 3) :=
    rimArc_isPathFrom_of_le hC hn hD hnn (by omega) (by omega)
  have hPlen : pathLength P = 3 := by rw [pathLength.eq_1, rimArc_length C k 0 3 (by omega)]
  have honlyW : ∀ t, t < n → VertexComplete G (D t) W → (t = 0 ∨ t = 3) := by
    intro t ht htW
    have h1 := (hcomplete t ht).mp (fun y hy => htW y (Or.inl hy))
    have h2 := (hvfull t ht).mp (htW v (Or.inr rfl)).symm
    omega
  have hD0W : VertexComplete G (D 0) W := vertexComplete_union.mpr
    ⟨(hcomplete 0 (by omega)).mpr (Or.inl rfl), ((hvfull 0 (by omega)).mpr (Or.inl rfl)).symm⟩
  have hD3W : VertexComplete G (D 3) W := vertexComplete_union.mpr
    ⟨(hcomplete 3 (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl))),
      ((hvfull 3 (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl)))).symm⟩
  have hint : ∀ z ∈ interior P, ¬ VertexComplete G z W := by
    intro z hz hzW
    have hz' := (mem_interior_iff_of_pathFrom hP).mp hz
    obtain ⟨t, ht0, ht3, rfl⟩ :=
      (mem_rimArc_iff hn hD hnn (show 0 ≤ 3 by omega) (by omega)).mp hz'.1
    rcases honlyW t (by omega) hzW with rfl | rfl
    · exact hz'.2.1 rfl
    · exact hz'.2.2 rfl
  have hPpre : ∃ r : ℕ, P <+: C.rotate r ∨ P.reverse <+: C.rotate r :=
    ⟨k, Or.inl (by simpa [P, rimArc] using List.take_prefix (3 - 0 + 1) (C.rotate k))⟩
  have hEven := even_pathLength_of_complete_ends_on_hole G hG C hC W hWC hWanti
    P (D 0) (D 3) hP hPpre (by rw [hPlen]; omega) hD0W hD3W hint
  rw [hPlen, Nat.even_iff] at hEven
  omega

/-- A hat `y` for the complementary hole when `L = 2`, `s = 0`, and `c ≥ 5` cannot be adjacent to
`D 2`. -/
private theorem not_adj_hat_second_vertex [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {D : ℕ → V} {k n c : ℕ} {y : V}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hnn : C.length = n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    (hCY' : ∀ w ∈ C, w ∉ Y') (hyY' : y ∈ Y')
    (hcodd : ¬ Even c) (hc5 : 5 ≤ c) (hcn : c + 1 ≤ n - 2)
    (hyOther : ∀ t, t ≤ n - 4 → (G.Adj y (D (3 + t)) ↔ (t = c - 3 ∨ t = c - 3 + 1)))
    (hy0 : G.Adj y (D 0)) (hyc : G.Adj y (D c)) : ¬ G.Adj y (D 2) := by
  classical
  have := Fintype.ofFinite V
  intro hy2adj
  let Q : List V := rimArc C k 2 c
  have hQ : IsPathFrom G Q (D 2) (D c) :=
    rimArc_isPathFrom_of_le hC hn hD hnn (by omega) (by omega)
  have hQlen : pathLength Q = c - 2 := by
    rw [pathLength.eq_1, rimArc_length C k 2 c (by omega)]; omega
  have hCy : ∀ z ∈ C, z ∉ ({y} : Set V) := fun z hz hzy =>
    hCY' y (Set.mem_singleton_iff.mp hzy ▸ hz) hyY'
  have honlyQ : ∀ t, 2 ≤ t → t ≤ c → VertexComplete G (D t) ({y} : Set V) → (t = 2 ∨ t = c) := by
    intro t ht2 htc htcomp
    by_cases ht : t = 2
    · exact Or.inl ht
    · have hadj : G.Adj y (D (3 + (t - 3))) := by
        simpa [show 3 + (t - 3) = t by omega] using (htcomp y rfl).symm
      rcases (hyOther (t - 3) (by omega)).mp hadj with h | h
      · exact Or.inr (by omega)
      · omega
  have hnoedge : ∀ a ∈ Q, ∀ b ∈ Q, ¬ EdgeComplete G ({y} : Set V) a b := by
    intro a ha b hb hE
    obtain ⟨ta, hta2, htac, rfl⟩ :=
      (mem_rimArc_iff hn hD hnn (show 2 ≤ c by omega) (by omega)).mp ha
    obtain ⟨tb, htb2, htbc, rfl⟩ :=
      (mem_rimArc_iff hn hD hnn (show 2 ≤ c by omega) (by omega)).mp hb
    have ha' := honlyQ ta hta2 htac hE.2.1
    have hb' := honlyQ tb htb2 htbc hE.2.2
    have hadj := (rim_adj hC hn hD hnn (by omega) (by omega)).mp hE.1
    omega
  have hQpre : ∃ r : ℕ, Q <+: C.rotate r :=
    ⟨k + 2, by simpa [Q, rimArc] using List.take_prefix (c - 2 + 1) (C.rotate (k + 2))⟩
  have hD2comp : VertexComplete G (D 2) ({y} : Set V) := fun z hz =>
    Set.mem_singleton_iff.mp hz ▸ hy2adj.symm
  have hDccomp : VertexComplete G (D c) ({y} : Set V) := fun z hz =>
    Set.mem_singleton_iff.mp hz ▸ hyc.symm
  rcases (completeEdge_parity G hBerge ({y} : Set V) (anticonnected_singleton y) C hCy).1
      Q (D 2) (D c) (Or.inr ⟨hC, hQpre⟩) hQ hD2comp hDccomp with hpar | honly
  · rw [yEdges_empty hnoedge, hQlen] at hpar
    rw [Nat.even_iff] at hcodd
    omega
  · have hD0comp : VertexComplete G (D 0) ({y} : Set V) := fun z hz =>
      Set.mem_singleton_iff.mp hz ▸ hy0.symm
    rcases honly (D 0) (rim_mem hn hD 0) hD0comp with h | h
    · exact rim_ne hC hn hD hnn (by omega) (by omega) (by omega) h
    · exact rim_ne hC hn hD hnn (by omega) (by omega) (by omega) h

/-- Existence of a hat `y ∈ Y'` for the short-arc case `L = 2`, `s = 0`, `c ≥ 5`. -/
private theorem exists_hat_short_arc [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n c : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hnn : C.length = n) (hneven : Even n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    (hvC : v ∉ C) (hvY' : v ∉ Y') (hvZ : ¬ VertexComplete G v Y')
    (hCY' : ∀ w ∈ C, w ∉ Y') (hY'anti : AnticonnectedSet G Y')
    (hcodd : ¬ Even c) (hc5 : 5 ≤ c) (hcn : c + 1 ≤ n - 2)
    (hvfull : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = 2 ∨ t = 3 ∨ t = n - 1)))
    (hcomplete : ∀ t, t < n →
      (VertexComplete G (D t) Y' ↔ (t = 0 ∨ t = 1 ∨ t = c ∨ t = c + 1))) :
    ∃ y ∈ Y', (∀ t, t ≤ 2 → (G.Adj y (D t) ↔ (t = 0 ∨ t = 1))) ∧ ¬ G.Adj y v := by
  classical
  have := Fintype.ofFinite V
  let D' : ℕ → V := fun t => D (3 + t)
  have hD' : ∀ t : ℕ, C[((k + 3) + t) % C.length]? = some (D' t) := fun t => by
    simpa [D', show k + 3 + t = k + (3 + t) by omega] using hD (3 + t)
  have hL'even : Even (n - 4) := by rw [Nat.even_iff] at hneven ⊢; omega
  have hvD' : ∀ t, t ≤ n - 4 → (G.Adj v (D' t) ↔ (t = 0 ∨ t = n - 4)) := fun t ht => by
    dsimp only [D']; rw [hvfull (3 + t) (by omega)]; omega
  have hcomp' : ∀ t, t ≤ n - 4 →
      (VertexComplete G (D' t) Y' ↔ (t = c - 3 ∨ t = c - 3 + 1)) := fun t ht => by
    dsimp only [D']; rw [hcomplete (3 + t) (by omega)]; omega
  have hotherMem : ∀ z : V, z ∈ rimArcHole C (k + 3) (n - 4) v ↔
      ((∃ t, t ≤ n - 4 ∧ z = D' t) ∨ z = v) :=
    fun _ => mem_rimArcHole_iff (v := v) hn hD' hnn (by omega)
  have hD1notH : D 1 ∉ rimArcHole C (k + 3) (n - 4) v := by
    intro hmem
    rcases (hotherMem (D 1)).mp hmem with ⟨t, ht, heq⟩ | heq
    · have : 1 = 3 + t :=
        rim_inj hC hn hD hnn (by omega) (by omega) (by simpa [D'] using heq)
      omega
    · exact hvC (heq ▸ rim_mem hn hD 1)
  have hD1anti : ∀ z ∈ rimArcHole C (k + 3) (n - 4) v, ¬ G.Adj (D 1) z := by
    intro z hz
    rcases (hotherMem z).mp hz with ⟨t, ht, rfl⟩ | rfl
    · dsimp only [D']; rw [rim_adj hC hn hD hnn (by omega) (by omega)]; omega
    · intro hadj; have := (hvfull 1 (by omega)).mp hadj.symm; omega
  obtain ⟨y, hyY', hyOther, hyv⟩ :=
    hat_of_hole (D := D') (k := k + 3) (n := n) (L := n - 4) (s := c - 3)
      hBerge hC hn hD' hnn hvC hvY' hvZ hCY' hY'anti (by omega) hL'even (by omega)
      hvD' (by omega) hcomp' (D 1) ((hcomplete 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
      (hCY' _ (rim_mem hn hD 1)) hD1notH hD1anti
  have hy0 : G.Adj y (D 0) := ((hcomplete 0 (by omega)).mpr (Or.inl rfl) y hyY').symm
  have hy1 : G.Adj y (D 1) := ((hcomplete 1 (by omega)).mpr (Or.inr (Or.inl rfl)) y hyY').symm
  have hyc : G.Adj y (D c) := by
    have h := (hyOther (c - 3) (by omega)).mpr (Or.inl rfl)
    dsimp only [D'] at h
    convert h using 1; congr; omega
  have hy2 := not_adj_hat_second_vertex hBerge hC hn hnn hD hCY' hyY' hcodd hc5 hcn
    (fun t ht => by simpa only [D'] using hyOther t ht) hy0 hyc
  refine ⟨y, hyY', ?_, hyv⟩
  intro t ht
  refine ⟨fun hadj => ?_, fun h => h.elim (fun h => h ▸ hy0) (fun h => h ▸ hy1)⟩
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hadj hy2

/-- Existence of a hat `y ∈ Y'` on the first arc `D 0, …, D L` avoiding `v`. -/
private theorem exists_hat [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s c : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hnn : C.length = n) (hneven : Even n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    (hvC : v ∉ C) (hvY' : v ∉ Y') (hvZ : ¬ VertexComplete G v Y')
    (hCY' : ∀ w ∈ C, w ∉ Y') (hY'anti : AnticonnectedSet G Y')
    (hL1 : 2 ≤ L) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hseven : Even s) (hsL : s + 1 < L)
    (hcodd : ¬ Even c) (hcL : L + 1 ≤ c) (hcn : c + 1 ≤ n - 2)
    (hvfull : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = L ∨ t = L + 1 ∨ t = n - 1)))
    (hcomplete : ∀ t, t < n →
      (VertexComplete G (D t) Y' ↔ (t = s ∨ t = s + 1 ∨ t = c ∨ t = c + 1))) :
    ∃ y ∈ Y', (∀ t, t ≤ L → (G.Adj y (D t) ↔ (t = s ∨ t = s + 1))) ∧ ¬ G.Adj y v := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  rcases lt_or_ge L 4 with hLlt | hL4
  · have hL : L = 2 := by rw [Nat.even_iff] at hLeven; omega
    have hs : s = 0 := by rw [Nat.even_iff] at hseven; omega
    subst L; subst s
    by_cases hc3 : c = 3
    · subst c
      exact (false_of_short_arc_c_eq_three hG hC hn hnn hD hvC hvZ hCY' hY'anti (by omega)
        hvfull hcomplete).elim
    · have hc5 : 5 ≤ c := by rw [Nat.even_iff] at hcodd; omega
      exact exists_hat_short_arc hBerge hC hn hnn hneven hD hvC hvY' hvZ hCY' hY'anti
        hcodd hc5 hcn hvfull hcomplete
  · have hvD0 : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)) := fun t ht => by
      rw [hvfull t (by omega)]; omega
    have hcomp0 : ∀ t, t ≤ L → (VertexComplete G (D t) Y' ↔ (t = s ∨ t = s + 1)) := fun t ht => by
      rw [hcomplete t (by omega)]; omega
    have hmem : ∀ z : V, z ∈ rimArcHole C k L v ↔ ((∃ t, t ≤ L ∧ z = D t) ∨ z = v) :=
      fun _ => mem_rimArcHole_iff (v := v) hn hD hnn (by omega)
    have hc1notH : D (c + 1) ∉ rimArcHole C k L v := by
      intro hz
      rcases (hmem (D (c + 1))).mp hz with ⟨t, ht, heq⟩ | heq
      · have := rim_inj hC hn hD hnn (by omega) (by omega) heq; omega
      · exact hvC (heq ▸ rim_mem hn hD (c + 1))
    have hc1anti : ∀ z ∈ rimArcHole C k L v, ¬ G.Adj (D (c + 1)) z := by
      intro z hz
      rcases (hmem z).mp hz with ⟨t, ht, rfl⟩ | rfl
      · rw [rim_adj hC hn hD hnn (by omega) (by omega)]; omega
      · intro hadj; have := (hvfull (c + 1) (by omega)).mp hadj.symm; omega
    exact hat_of_hole hBerge hC hn hD hnn hvC hvY' hvZ hCY' hY'anti hL4 hLeven (by omega)
      hvD0 hsL hcomp0 (D (c + 1))
      ((hcomplete (c + 1) (by omega)).mpr (Or.inr (Or.inr (Or.inr rfl))))
      (hCY' _ (rim_mem hn hD (c + 1))) hc1notH hc1anti

/-! ## Contradiction when no far neighbour exists -/

/-- In the setting of `exists_layout_of_no_far_neighbour`, with `C` a hole in a graph in `F₆`,
`Y'` minimal among anticonnected sets with an odd number of `Y'`-complete edges on the arc and
`v` not `Y'`-complete, the vertex `v` must have a neighbour `D t` with `L + 2 ≤ t ≤ n - 2`. -/
theorem false_of_no_far_neighbour [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hneven : Even n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hmin : ∀ Z : Set V, Z ⊆ Y' → AnticonnectedSet G Z →
      Odd (arcCount G Z C k L) → ¬ VertexComplete G v Z → Z = Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hfar : ∃ q, L + 2 ≤ q ∧ q ≤ n - 2 ∧ VertexComplete G (D q) Y')
    (hno : ∀ t, L + 2 ≤ t → t ≤ n - 2 → ¬ G.Adj v (D t)) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c, hcodd, hcL, hcn, hvfull, hcomplete⟩ :=
    exists_layout_of_no_far_neighbour hG hC hn hnn hneven hD hvC hL1 hLeven hn4 hvD hY'anti hvY'
      hvZ hCY' hseven hsL hcs hcs1 honly hfar hno
  obtain ⟨y, hyY', hyarc, hyv⟩ :=
    exists_hat hG hC hn hnn hneven hD hvC hvY' hvZ hCY' hY'anti hL1 hLeven hn4 hseven hsL
      hcodd hcL hcn hvfull hcomplete
  have hedge : ∀ j, j < L → (CycEdge G ({y} : Set V) C (k + j) ↔ j = s) := by
    intro j hj
    have hb : C[(k + j + 1) % C.length]? = some (D (j + 1)) := by
      have h4 := hD (j + 1)
      rwa [show k + (j + 1) = k + j + 1 from by omega] at h4
    rw [cycEdge_iff_edgeComplete (hD j) hb]
    constructor
    · intro hE
      rcases (hyarc j (by omega)).mp (hE.2.1 y rfl).symm with h | h
      · exact h
      · rcases (hyarc (j + 1) (by omega)).mp (hE.2.2 y rfl).symm with h' | h' <;> omega
    · rintro rfl
      refine ⟨(rim_adj hC hn hD hnn (show j < n by omega) (show j + 1 < n by omega)).mpr
        (Or.inl rfl),
        fun z hz => Set.mem_singleton_iff.mp hz ▸ ((hyarc j (by omega)).mpr (Or.inl rfl)).symm,
        fun z hz =>
          Set.mem_singleton_iff.mp hz ▸ ((hyarc (j + 1) (by omega)).mpr (Or.inr rfl)).symm⟩
  have harc : Odd (arcCount G ({y} : Set V) C k L) := by
    have e1 : arcCount G ({y} : Set V) C k L
        = arcCount G ({y} : Set V) C k s + arcCount G ({y} : Set V) C (k + s) (L - s) := by
      have h4 := arcCount_split (G := G) (C := C) ({y} : Set V) k s (L - s)
      rwa [show s + (L - s) = L from by omega] at h4
    have e2 : arcCount G ({y} : Set V) C (k + s) (L - s)
        = arcCount G ({y} : Set V) C (k + s) 1
          + arcCount G ({y} : Set V) C (k + s + 1) (L - s - 1) := by
      have h4 := arcCount_split (G := G) (C := C) ({y} : Set V) (k + s) 1 (L - s - 1)
      rwa [show 1 + (L - s - 1) = L - s from by omega] at h4
    have z1 : arcCount G ({y} : Set V) C k s = 0 :=
      arcCount_zero_of s (fun t ht => by rw [hedge t (by omega)]; omega)
    have z2 : arcCount G ({y} : Set V) C (k + s + 1) (L - s - 1) = 0 := by
      refine arcCount_zero_of (k := k + s + 1) (L - s - 1) (fun t ht => ?_)
      rw [show k + s + 1 + t = k + (s + 1 + t) from by omega, hedge (s + 1 + t) (by omega)]
      omega
    have o1 : arcCount G ({y} : Set V) C (k + s) 1 = 1 :=
      arcCount_one_pos ((hedge s (by omega)).mpr rfl)
    rw [e1, e2, z1, z2, o1]
    norm_num
  have hYy : Y' = ({y} : Set V) :=
    (hmin ({y} : Set V) (Set.singleton_subset_iff.mpr hyY') (anticonnected_singleton y) harc
      (fun hvc => hyv (hvc y rfl).symm)).symm
  have hyfull : ∀ t, t < n → (G.Adj y (D t) ↔ (t = s ∨ t = s + 1 ∨ t = c ∨ t = c + 1)) := by
    intro t ht
    rw [← hcomplete t ht, hYy]
    exact ⟨fun h z hz => Set.mem_singleton_iff.mp hz ▸ h.symm, fun h => (h y rfl).symm⟩
  exact no_two_hub_rim hG hC hn hnn hD hvC
    (fun h => hCY' y h (hYy ▸ rfl)) (fun h => hyv h.symm)
    (Nat.even_iff.mp hneven) (Nat.even_iff.mp hLeven) (Nat.even_iff.mp hseven)
    (Nat.not_even_iff.mp hcodd) hsL hcL hcn hvfull hyfull

end PaperLib.PerfectGraph
