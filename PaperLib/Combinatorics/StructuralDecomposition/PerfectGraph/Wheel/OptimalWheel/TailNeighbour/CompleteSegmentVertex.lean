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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathSplice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathToFirstTarget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.FirstSegmentVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.NextTermNotComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.NextTermOddPath
import Mathlib.Tactic.TypeStar

/-!
# A complete vertex inside the segment

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`.
Suppose some `uᵢ` with `i < n` is complete to `X_t`. Then `x_{t+1}` is adjacent to such a vertex `s`
and to some `Y`-complete `r ∈ A_t`. Every `Y`-complete vertex sees `s` or `x_{t+1}`, and `x_{t+1}`
is adjacent to `z` and to two adjacent `Y`-complete rim vertices in `A₀`.

## Main results

* `short_paths_of_complete_segment_vertex`: the short paths and the rim neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A path whose endpoints are adjacent has length one. -/
private theorem pathLength_one_of_ends_adj
    {V : Type*} {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hab : G.Adj a b) :
    pathLength P = 1 := by
  have hpos : 0 < P.length := path_length_pos hP.1
  have h0 : P[0]'hpos = a :=
    getElem_zero_of_head? hP.2.1 hpos
  have hn : P[P.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hP.2.2 hpos
  have hidx := (path_adj_iff hP.1 hpos
    (show P.length - 1 < P.length by omega)).mp (by simpa [h0, hn] using hab)
  rw [pathLength.eq_1]
  omega

/-- If the head of a path `U` is an internal vertex of a path `S` contained in `{q} ∪ U`, then `q`
is adjacent to that head. -/
private theorem start_adj_head_of_internal
    {V : Type*} {G : SimpleGraph V} {U S : List V} {q s w : V}
    (hU : IsPathList G U) (hS : IsPathFrom G S q s)
    (hwhead : U.head? = some w) (hwS : w ∈ S)
    (hwq : w ≠ q) (hws : w ≠ s)
    (hsub : ∀ v ∈ S, v = q ∨ v ∈ U) :
    G.Adj q w := by
  classical
  obtain ⟨i, hi, hiw⟩ := List.mem_iff_getElem.mp hwS
  have hSpos : 0 < S.length := path_length_pos hS.1
  have hS0 : S[0]'hSpos = q :=
    getElem_zero_of_head? hS.2.1 hSpos
  have hSn : S[S.length - 1]'(by omega) = s :=
    getElem_last_of_getLast? hS.2.2 hSpos
  have hi0 : i ≠ 0 := by
    intro h
    subst i
    apply hwq
    exact hiw.symm.trans hS0
  have hin : i ≠ S.length - 1 := by
    intro h
    apply hws
    exact hiw.symm.trans (by simpa [h] using hSn)
  have him : i - 1 < S.length := by omega
  have hip : i + 1 < S.length := by omega
  let p := S[i - 1]'him
  let n := S[i + 1]'hip
  have hpw : G.Adj p w := by
    have := path_adj_succ hS.1
      (i := i - 1) (by omega)
    have helem : S[i - 1 + 1]'(by omega) = w :=
      (getElem_congr rfl (show i - 1 + 1 = i by omega) (by omega)).trans hiw
    simpa only [p, helem] using this
  have hwn : G.Adj w n := by
    have := path_adj_succ hS.1 (i := i) (by omega)
    simpa [n, hiw] using this
  by_contra hqw
  have hpU : p ∈ U := by
    rcases hsub p (List.getElem_mem him) with hpq | hpU
    · exact (hqw (hpq ▸ hpw)).elim
    · exact hpU
  have hnU : n ∈ U := by
    rcases hsub n (List.getElem_mem hip) with hnq | hnU
    · exact (hqw ((hnq ▸ hwn).symm)).elim
    · exact hnU
  have hUne : U ≠ [] := by
    intro h
    rw [h] at hwhead
    simp at hwhead
  have hUpos : 0 < U.length := List.length_pos_of_ne_nil hUne
  have hU0 : U[0]'hUpos = w :=
    getElem_zero_of_head? hwhead hUpos
  obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hpU
  obtain ⟨k, hk, hkn⟩ := List.mem_iff_getElem.mp hnU
  have hj1 : j = 1 := by
    have hadj : G.Adj (U[0]'hUpos) (U[j]'hj) := by
      simpa [hU0, hjp] using hpw.symm
    have := (path_adj_iff hU hUpos hj).mp hadj
    omega
  have hk1 : k = 1 := by
    have hadj : G.Adj (U[0]'hUpos) (U[k]'hk) := by simpa [hU0, hkn] using hwn
    have := (path_adj_iff hU hUpos hk).mp hadj
    omega
  have hpn : p = n := by
    subst j
    subst k
    exact hjp.symm.trans hkn
  exact (path_ne_of_ne_index hS.1 him hip (by omega))
      hpn

/-- A vertex anticomplete to a connected set of size at least two does not belong to it. -/
private theorem notMem_of_connected_anticomplete_pair {V : Type*} {G : SimpleGraph V}
    {A : Set V} {a b v : V} (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hvanti : VertexAnticomplete G v A) : v ∉ A := by
  intro hvA
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ A, c ≠ v := by
    by_cases hva : v = a
    · exact ⟨b, hb, by simpa [hva] using hab.symm⟩
    · exact ⟨a, ha, fun hav => hva hav.symm⟩
  obtain ⟨L, hL, hLmem⟩ := exists_isPathFrom_of_connected hAconn hvA hc
  have hLtwo : 2 ≤ L.length := by
    have hLpos := path_length_pos hL.1
    by_contra hlt
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
    exact hcv ((by simpa using hL.2.2 : d = c).symm.trans (by simpa using hL.2.1))
  have hfirst := path_adj_succ hL.1 (i := 0) (by omega)
  rw [getElem_zero_of_head? hL.2.1 (by omega)] at hfirst
  exact hvanti _ (hLmem _ (List.getElem_mem (show 1 < L.length by omega))) hfirst

/-- The path `S` from `x (t + 1)` to its first `X_t`-complete vertex `s` through `u.dropLast` has
odd length. -/
private theorem odd_pathLength_next_term_to_complete_X
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : InF8 G)
    {C T R u S : List V} {Y A₀ : Set V} {z y s : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R) (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u) (hlen : Even u.length)
    (hBerge : IsBerge G) (hXanti : AnticonnectedSet G (wheelSystemX x t))
    (hqX : x (t + 1) ∉ wheelSystemX x t)
    (hzXq : VertexComplete G z (wheelSystemX x t ∪ {x (t + 1)}))
    (hyX : VertexComplete G y (wheelSystemX x t))
    (hpath : IsPathList G (z :: y :: u)) (hzu : VertexAnticomplete G z {v : V | v ∈ u})
    (hyu : ∀ v ∈ u, G.Adj y v ↔ u.head? = some v) (huPath : IsPathList G u)
    (hsdrop : s ∈ u.dropLast) (hS : IsPathFrom G S (x (t + 1)) s) (hSpos : 0 < pathLength S)
    (hsX : VertexComplete G s (wheelSystemX x t))
    (hSall : ∀ w ∈ S, w = x (t + 1) ∨ w ∈ u.dropLast)
    (hSuniqX : ∀ w ∈ S, VertexComplete G w (wheelSystemX x t) → w = s) :
    Odd (pathLength S) := by
  have := Fintype.ofFinite V
  classical
  by_contra hnotOdd
  have hSeven : Even (pathLength S) := Nat.not_odd_iff_even.mp hnotOdd
  have hzq : G.Adj z (x (t + 1)) := hzXq _ (Or.inr rfl)
  have hznotu : z ∉ u :=
    fun h => (List.nodup_cons.mp (path_nodup hpath)).1 (List.mem_cons_of_mem y h)
  have hznotS : z ∉ S := fun hzS =>
    (hSall z hzS).elim (fun h => G.irrefl (h ▸ hzq)) (fun h => hznotu (List.mem_of_mem_dropLast h))
  have hzsingleton : IsPathFrom G [z] z z := by simp [IsPathFrom, IsPathList]
  have hcross : ∀ zz ∈ [z], ∀ w ∈ S, (G.Adj zz w ↔ (zz = z ∧ w = x (t + 1))) := by
    intro zz hzz w hwS
    rw [List.mem_singleton.mp hzz]
    refine ⟨fun hzw => ?_, by rintro ⟨-, rfl⟩; exact hzq⟩
    rcases hSall w hwS with rfl | hwu
    · exact ⟨rfl, rfl⟩
    · exact (hzu w (List.mem_of_mem_dropLast hwu) hzw).elim
  have hzSpath : IsPathFrom G (z :: S) z s := by
    simpa using glue_path hzsingleton hS (by simpa using hznotS) hcross
  have hzSodd : Odd (pathLength (z :: S)) := by
    have hSlen : 2 ≤ S.length := by have := pathLength.eq_1 S; omega
    have hlenEq : pathLength (z :: S) = pathLength S + 1 := by
      simp only [pathLength, List.length_cons]; omega
    rw [hlenEq, Nat.odd_iff]; rw [Nat.even_iff] at hSeven; omega
  have hzSoutside : ∀ w ∈ z :: S, w ∉ wheelSystemX x t := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwS
    · exact fun hzX => G.irrefl (hzXq w (Or.inl hzX))
    · rcases hSall w hwS with rfl | hwu
      · exact hqX
      · exact fun hwX => hzu w (List.mem_of_mem_dropLast hwu) (hzXq w (Or.inl hwX))
  have hcompleteEnds : ∀ w ∈ z :: S, VertexComplete G w (wheelSystemX x t) → w = z ∨ w = s :=
    fun w hw hwX => (List.mem_cons.mp hw).imp id (fun hwS => hSuniqX w hwS hwX)
  have hzs : ¬ G.Adj z s := hzu s (List.mem_of_mem_dropLast hsdrop)
  have hnoedge : ¬ ∃ v ∈ z :: S, ∃ w ∈ z :: S, EdgeComplete G (wheelSystemX x t) v w := by
    rintro ⟨v, hv, w, hw', hvw, hvX, hwX⟩
    rcases hcompleteEnds v hv hvX with rfl | rfl <;>
      rcases hcompleteEnds w hw' hwX with rfl | rfl
    · exact G.irrefl hvw
    · exact hzs hvw
    · exact hzs hvw.symm
    · exact G.irrefl hvw
  obtain ⟨w, hwint, hyw⟩ := exists_interior_adj_of_vertexComplete G hBerge (wheelSystemX x t)
    hXanti (z :: S) z s hzSpath hzSoutside hzSodd (fun v hv => hzXq v (Or.inl hv)) hsX hnoedge y hyX
  have hwdata := (mem_interior_iff_of_pathFrom hzSpath).mp hwint
  have hwS : w ∈ S := (List.mem_cons.mp hwdata.1).resolve_left hwdata.2.1
  rcases hSall w hwS with hwq | hwU
  · exact hcon (x (t + 1)) (Or.inr rfl) (hwq ▸ hyw)
  · have hwhead : u.head? = some w := (hyu w (List.mem_of_mem_dropLast hwU)).mp hyw
    have hwneq : w ≠ x (t + 1) := fun he => hcon (x (t + 1)) (Or.inr rfl) (he ▸ hyw)
    have hqw : G.Adj (x (t + 1)) w := start_adj_head_of_internal huPath hS hwhead hwS hwneq
      hwdata.2.2 (fun v hv => (hSall v hv).imp_right List.mem_of_mem_dropLast)
    have hwX := vertexComplete_first_of_adj_next_term
      hG hT hTshape hA₀ hhub hcon hu hlen w (by simp [hwhead]) hqw
    exact hwdata.2.2 (hSuniqX w hwS hwX)

/-- Splicing `S.reverse` and `Rp.tail` at `x (t + 1)` forces both `S` and `Rp` to have length one
and yields the antipaths `QX` and `LY`. -/
private theorem splice_paths_length_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hF5 : InF5 G) {Y A X : Set V} {q s r : V} {u S Rp : List V}
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y) (hXY : G.IsCompleteBetween X Y)
    (hAnoX : ∀ a ∈ A, ¬ VertexComplete G a X) (hqXnc : ¬ VertexComplete G q X)
    (hqY : ¬ VertexComplete G q Y)
    (huAanti : ∀ v ∈ u.dropLast, VertexAnticomplete G v A)
    (huNotY : ∀ v ∈ u, ¬ VertexComplete G v Y)
    (hdropNotA : ∀ v ∈ u.dropLast, v ∉ A)
    (hS : IsPathFrom G S q s) (hSpos : 0 < pathLength S) (hSodd : Odd (pathLength S))
    (hSsub : ∀ w ∈ S, w ≠ q → w ∈ u.dropLast) (hsX : VertexComplete G s X)
    (hSuniqX : ∀ w ∈ S, VertexComplete G w X → w = s)
    (hRp : IsPathFrom G Rp q r) (hRppos : 0 < pathLength Rp) (hRpodd : Odd (pathLength Rp))
    (hRpsub : ∀ w ∈ Rp, w ≠ q → w ∈ A) (hrY : VertexComplete G r Y)
    (hRpnc : ∀ w ∈ Rp, w ≠ r → ¬ VertexComplete G w Y) :
    G.Adj s q ∧ G.Adj q r ∧ pathLength S = 1 ∧ pathLength Rp = 1 ∧
      ∃ QX LY : List V, (IsAntipathFrom G QX q r ∧ ∀ w ∈ interior QX, w ∈ X) ∧
        (IsAntipathFrom G LY s q ∧ ∀ w ∈ interior LY, w ∈ Y) ∧
        Xor (Odd (pathLength QX)) (Odd (pathLength LY)) := by
  have := Fintype.ofFinite V
  classical
  let P := S.reverse ++ Rp.tail
  have hP : IsPathFrom G P s r := by
    refine isPathList_append_at_end (isPathFrom_reverse hS) hRp ?_ ?_
    · intro w hwS hwRp
      by_cases hwq : w = q
      · exact hwq
      · exact (hdropNotA w (hSsub w (List.mem_reverse.mp hwS) hwq) (hRpsub w hwRp hwq)).elim
    · intro v hvS hvq w hwRp hwq
      exact huAanti v (hSsub v (List.mem_reverse.mp hvS) hvq) w (hRpsub w hwRp hwq)
  have hPlen : pathLength P = pathLength S + pathLength Rp := by
    have hSlen : 2 ≤ S.length := by have := pathLength.eq_1 S; omega
    have hRplen : 2 ≤ Rp.length := by have := pathLength.eq_1 Rp; omega
    simp only [P, pathLength, List.length_append, List.length_reverse, List.length_tail]; omega
  have hPeven : Even (pathLength P) := by
    rw [hPlen, Nat.even_iff]; rw [Nat.odd_iff] at hSodd hRpodd; omega
  have hXYdisj : Disjoint X Y := Set.disjoint_left.mpr fun v hvX hvY => G.irrefl (hXY hvX hvY)
  have hPuniqX : ∀ w ∈ P, (VertexComplete G w X ↔ w = s) := by
    intro w hwP
    refine ⟨fun hwX => ?_, by rintro rfl; exact hsX⟩
    rcases List.mem_append.mp hwP with hwS | hwRp
    · exact hSuniqX w (List.mem_reverse.mp hwS) hwX
    · by_cases hwq : w = q
      · exact (hqXnc (hwq ▸ hwX)).elim
      · exact (hAnoX w (hRpsub w (List.mem_of_mem_tail hwRp) hwq) hwX).elim
  have hPuniqY : ∀ w ∈ P, (VertexComplete G w Y ↔ w = r) := by
    intro w hwP
    refine ⟨fun hwY => ?_, by rintro rfl; exact hrY⟩
    rcases List.mem_append.mp hwP with hwS | hwRp
    · by_cases hwq : w = q
      · exact (hqY (hwq ▸ hwY)).elim
      · exact (huNotY w (List.mem_of_mem_dropLast (hSsub w (List.mem_reverse.mp hwS) hwq)) hwY).elim
    · by_contra hwr
      exact hRpnc w (List.mem_of_mem_tail hwRp) hwr hwY
  obtain ⟨-, c, hPshape, QX, LY, hQX, hLY, hxor⟩ :=
    length_two_and_antipaths_of_even_path G hF5 X Y hXYdisj hXanti hYanti hXY
      P s r hP.1 hPeven (by rw [hPlen]; omega) hP.2.1 hP.2.2 hPuniqX hPuniqY
  have hqP : q ∈ P := List.mem_append_left _ (List.mem_reverse.mpr (mem_of_head?_eq_some hS.2.1))
  have hqc : q = c := by
    rw [hPshape] at hqP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqP
    rcases hqP with h | h | h
    · exact (hqXnc (h ▸ hsX)).elim
    · exact h
    · exact (hqY (h ▸ hrY)).elim
  subst c
  have hP' : IsPathFrom G [s, q, r] s r := hPshape ▸ hP
  have hsq : G.Adj s q := by have h := path_adj_succ hP'.1 (i := 0) (by simp); simpa using h
  have hqr : G.Adj q r := by have h := path_adj_succ hP'.1 (i := 1) (by simp); simpa using h
  exact ⟨hsq, hqr, pathLength_one_of_ends_adj hS hsq.symm, pathLength_one_of_ends_adj hRp hqr,
    QX, LY, hQX, hLY, hxor⟩

/-- From the antipaths `QX` and `LY` produced by `splice_paths_length_one`, the antipath `LY` has
odd length, every `Y`-complete vertex sees `s` or `x (t + 1)`, and `x (t + 1)` sees both `a` and
`b`. -/
private theorem antipath_odd_and_cover_Y {V : Type*} {G : SimpleGraph V} (hBerge : IsBerge G)
    {A : Set V} {Y : Set V} {y q s r a b : V} {x : ℕ → V} {t : ℕ} {QX LY : List V}
    (hAconn : ConnectedSet G A) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b) (hrA : r ∈ A)
    (hcon : VertexAnticomplete G y (A ∪ {q})) (hqYy : q ∉ Y ∪ {y})
    (hyX : VertexComplete G y (wheelSystemX x t))
    (hsq : G.Adj s q) (hqr : G.Adj q r) (hsNotY : ¬ VertexComplete G s Y)
    (hqY : ¬ VertexComplete G q Y) (hsAanti : VertexAnticomplete G s A)
    (haY : VertexComplete G a Y) (hbY : VertexComplete G b Y)
    (hQX : IsAntipathFrom G QX q r ∧ ∀ w ∈ interior QX, w ∈ wheelSystemX x t)
    (hLY : IsAntipathFrom G LY s q ∧ ∀ w ∈ interior LY, w ∈ Y)
    (hxor : Xor (Odd (pathLength QX)) (Odd (pathLength LY))) :
    Odd (pathLength LY) ∧ (∀ w : V, VertexComplete G w Y → G.Adj w s ∨ G.Adj w q) ∧
      G.Adj q a ∧ G.Adj q b := by
  have hyNotA : y ∉ A :=
    notMem_of_connected_anticomplete_pair hAconn haA hbA hab (fun v hv => hcon v (Or.inl hv))
  have hQeven : Even (pathLength QX) :=
    even_pathLength_of_witness hBerge hqr hyX (hcon _ (Or.inr rfl)) (hcon _ (Or.inl hrA))
      (fun he => hqYy (he ▸ Or.inr rfl)) (fun he => hyNotA (he ▸ hrA)) hQX.1 hQX.2
  have hLYodd : Odd (pathLength LY) :=
    hxor.elim (fun ⟨hQodd, _⟩ => ((Nat.not_even_iff_odd.mpr hQodd) hQeven).elim) And.left
  have hcover : ∀ w : V, VertexComplete G w Y → G.Adj w s ∨ G.Adj w q := by
    intro w hwY
    by_contra hnone; push Not at hnone
    have hLYeven : Even (pathLength LY) :=
      even_pathLength_of_witness hBerge hsq hwY hnone.1 hnone.2
        (fun he => hsNotY (he ▸ hwY)) (fun he => hqY (he ▸ hwY)) hLY.1 hLY.2
    exact (Nat.not_even_iff_odd.mpr hLYodd) hLYeven
  have hqa : G.Adj q a :=
    (hcover a haY).elim (fun has => (hsAanti a haA has.symm).elim) SimpleGraph.Adj.symm
  have hqb : G.Adj q b :=
    (hcover b hbY).elim (fun hbs => (hsAanti b hbA hbs.symm).elim) SimpleGraph.Adj.symm
  exact ⟨hLYodd, hcover, hqa, hqb⟩

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`.
Suppose `n` is even, `x_{t+1}` is adjacent to one of `u₁, …, uₙ₋₁`, and one of them is
`X_t`-complete. Then there are `s` among `u₁, …, uₙ₋₁` and `r ∈ A_t` with the following properties.
Both `s` and `r` are adjacent to `x_{t+1}`, `s` is `X_t`-complete, and `r` is `Y`-complete. There is
an odd antipath from `s` to `x_{t+1}` with interior in `Y`. Every `Y`-complete vertex is adjacent to
`s` or to `x_{t+1}`. Finally `x_{t+1}` is adjacent to `z` and to two adjacent `Y`-complete rim
vertices `a, b ∈ A₀`. -/
theorem short_paths_of_complete_segment_vertex
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u : List V} {Y A₀ : Set V} {z y : V} {x : ℕ → V} {t : ℕ}
    (hopt : OptimalWheel G C Y)
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    (hlen : Even u.length)
    (hadj : ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v)
    (hXcomplete : ∃ v ∈ u.dropLast, VertexComplete G v (wheelSystemX x t)) :
    ∃ s ∈ u.dropLast,
      ∃ r ∈ wheelSystemA G z A₀ x t,
        ∃ a ∈ A₀, ∃ b ∈ A₀,
          a ≠ b ∧ a ∈ C ∧ b ∈ C ∧ G.Adj a b ∧
          VertexComplete G a Y ∧ VertexComplete G b Y ∧
          ∃ S Rp LY : List V,
            IsPathFrom G S (x (t + 1)) s ∧
            pathLength S = 1 ∧
            IsPathFrom G Rp (x (t + 1)) r ∧
            pathLength Rp = 1 ∧
            IsAntipathFrom G LY s (x (t + 1)) ∧
            (∀ w ∈ interior LY, w ∈ Y) ∧
            Odd (pathLength LY) ∧
            ¬ VertexComplete G (x (t + 1)) Y ∧
            VertexComplete G s (wheelSystemX x t) ∧
            VertexComplete G r Y ∧
            (∀ w : V, VertexComplete G w Y →
              G.Adj w s ∨ G.Adj w (x (t + 1))) ∧
            G.Adj (x (t + 1)) a ∧
            G.Adj (x (t + 1)) b ∧
            G.Adj (x (t + 1)) z := by
  have := Fintype.ofFinite V
  classical
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, hA₀sub, -, hAconn, -, hAnoX, hxNbr, -, hXanti, -, -, hqX, hqYy, hqXnc, hzXq,
      -, hXY, hyX, -, hpath, hzu, hyu, a, ha, b, hb, hab, haC, hbC, habAdj, haY, hbY⟩ := hcons
  have ⟨_, huNonnil, _, huAanti, huNotY⟩ := hu
  have hYanti : AnticonnectedSet G Y := wheel_hub_anticonnected (tail_isWheel hT)
  have ⟨⟨⟨hF5, _⟩, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hqY : ¬ VertexComplete G (x (t + 1)) Y :=
    not_vertexComplete_next_term hG hopt hT hTshape hA₀ hhub hcon hu hlen hadj
  obtain ⟨r, ⟨hrA, hrY⟩, Rp, hRp, hRppos, hRpsub, hRpunique⟩ :=
    exists_path_to_first_target G (wheelSystemA G z A₀ x t) {w : V | VertexComplete G w Y}
      (x (t + 1)) hAconn (hxNbr (t + 1) le_rfl) ⟨a, hA₀sub ha, haY⟩ hqY
  have hRpnc : ∀ w ∈ Rp, w ≠ r → ¬ VertexComplete G w Y :=
    fun w hwRp hwr hwY => hwr ((hRpunique w hwRp).mp hwY)
  have hRpodd : Odd (pathLength Rp) :=
    odd_pathLength_from_next_term hG hT hTshape hA₀ hhub hcon hu hqY hRp hRpsub hrY hRpnc
  have huPath : IsPathList G u := by
    have hupos : 0 < u.length := List.length_pos_of_ne_nil huNonnil
    simpa using isPathList_drop hpath (k := 2) (by simp only [List.length_cons]; omega)
  have hdroppos : 0 < u.length - 1 := by
    obtain ⟨v, hv, -⟩ := hadj
    have hne : u.dropLast ≠ [] := fun he => by rw [he] at hv; simp at hv
    simpa only [List.length_dropLast] using List.length_pos_of_ne_nil hne
  have hdropConn : ConnectedSet G {v : V | v ∈ u.dropLast} :=
    connectedSet_of_isPathList
      (by simpa only [List.dropLast_eq_take] using isPathList_take huPath hdroppos)
  obtain ⟨s, ⟨hsdrop, hsX⟩, S, hS, hSpos, hSsub, hSunique⟩ :=
    exists_path_to_first_target G {v : V | v ∈ u.dropLast}
      {w : V | VertexComplete G w (wheelSystemX x t)} (x (t + 1)) hdropConn hadj
      (let ⟨v, hv, hvX⟩ := hXcomplete; ⟨v, hv, hvX⟩) hqXnc
  have hSall : ∀ w ∈ S, w = x (t + 1) ∨ w ∈ u.dropLast := fun w hwS =>
    if hwq : w = x (t + 1) then Or.inl hwq else Or.inr (hSsub w hwS hwq)
  have hSuniqX : ∀ w ∈ S, VertexComplete G w (wheelSystemX x t) → w = s :=
    fun w hwS hwX => (hSunique w hwS).mp hwX
  have hSodd : Odd (pathLength S) :=
    odd_pathLength_next_term_to_complete_X hG hT hTshape hA₀ hhub hcon hu hlen hBerge
      hXanti hqX hzXq hyX hpath hzu hyu huPath hsdrop hS hSpos hsX hSall hSuniqX
  have hdropNotA : ∀ v ∈ u.dropLast, v ∉ wheelSystemA G z A₀ x t := fun v hv =>
    notMem_of_connected_anticomplete_pair hAconn (hA₀sub ha) (hA₀sub hb) hab (huAanti v hv)
  obtain ⟨hsq, hqr, hSlen, hRplen, QX, LY, hQX, hLY, hxor⟩ :=
    splice_paths_length_one hF5 hXanti hYanti hXY hAnoX hqXnc hqY huAanti huNotY hdropNotA
      hS hSpos hSodd hSsub hsX hSuniqX hRp hRppos hRpodd hRpsub hrY hRpnc
  obtain ⟨hLYodd, hcover, hqa, hqb⟩ := antipath_odd_and_cover_Y hBerge hAconn (hA₀sub ha)
    (hA₀sub hb) hab hrA hcon hqYy hyX hsq hqr (huNotY s (List.mem_of_mem_dropLast hsdrop))
    hqY (huAanti s hsdrop) haY hbY hQX hLY hxor
  exact ⟨s, hsdrop, r, hrA, a, ha, b, hb, hab, haC, hbC, habAdj,
    haY, hbY, S, Rp, LY, hS, hSlen, hRp, hRplen, hLY.1, hLY.2,
    hLYodd, hqY, hsX, hrY, hcover, hqa, hqb, (hzXq _ (Or.inr rfl)).symm⟩

end PaperLib.PerfectGraph
