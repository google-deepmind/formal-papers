/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.UniqueCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.ParityTools
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The shorter hole has length four

Let `pᵢ` be the last neighbour of `x₂` on `P`. Then `C₁ = z-x₂-pᵢ-⋯-pₙ-x₁-z` is a hole. This file
shows that if some vertex of `pᵢ, …, pₙ` is `Y₀`-complete, then `C₁` has length four, that is, `i =
n`. A hat or a leap for `C₁` is ruled out.

## Main results

* `last_neighbour_eq_last_of_complete`: `pᵢ = pₙ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The entries of the list `z-u-pᵢ-⋯-pₙ-x₁` beyond its first two are the entries of `P` from
position `i`. -/
theorem getElem_shorter_hole {z u : V} {P : List V} {i m : ℕ} (hm : m < P.length) (him : i ≤ m)
    (ht : m - i + 2 < (z :: u :: P.drop i).length) :
    (z :: u :: P.drop i)[m - i + 2]'ht = (P[m]'hm) := by
  have he : i + (m - i) = m := by omega
  simp only [List.getElem_cons_succ, List.getElem_drop, he]

omit [DecidableEq V] [Fintype V] in
/-- Extracts the adjacency pattern of a leap `(a, b)` for `C₁ = z :: x 2 :: P.drop i` across the
edge `x 1 - z`. -/
private theorem leap_adj_facts_of_shorter_hole [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1)) (hzP : z ∉ P)
    {i : ℕ} (hi3 : i + 2 < P.length)
    (hC₁ : IsHoleList G (z :: x 2 :: P.drop i))
    {a b : V} (haY : a ∈ Y) (hbY : b ∈ Y)
    (hl : IsLeapForHole G (z :: x 2 :: P.drop i) (x 1) z a b ∨
      IsLeapForHole G (z :: x 2 :: P.drop i) z (x 1) a b) :
    a ≠ b ∧ ¬ G.Adj a b ∧ G.Adj a (x 2) ∧ ¬ G.Adj b (x 2) ∧
      G.Adj b (P[P.length - 2]'(by omega)) ∧
      (∀ m (hm : m < P.length), i ≤ m → m + 1 < P.length → ¬ G.Adj a (P[m]'hm)) ∧
      (∀ m (hm : m < P.length), i ≤ m → m + 2 < P.length → ¬ G.Adj b (P[m]'hm)) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, _, _, _⟩ := hHyp
  have ⟨_, hC₁nd, _⟩ := hC₁
  set C₁ : List V := z :: x 2 :: P.drop i with hC₁def
  have hC₁len : C₁.length = P.length - i + 2 := by
    simp only [hC₁def, List.length_cons, List.length_drop]
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 := getElem_last_of_getLast? hP.2.2 (by omega)
  have hC1last : ∀ (h : C₁.length - 1 < C₁.length), (C₁[C₁.length - 1]'h) = x 1 := by
    intro h
    rw [getElem_idx_congr (l := C₁) (by omega : C₁.length - 1 = (P.length - 1) - i + 2) h
        (by omega),
      getElem_shorter_hole (by omega) (by omega) (by rw [← hC₁def]; omega)]
    exact hlastP
  have hC1pen : ∀ (h : C₁.length - 2 < C₁.length),
      (C₁[C₁.length - 2]'h) = (P[P.length - 2]'(by omega)) := by
    intro h
    rw [getElem_idx_congr (l := C₁) (by omega : C₁.length - 2 = (P.length - 2) - i + 2) h
        (by omega)]
    exact getElem_shorter_hole (by omega) (by omega) (by rw [← hC₁def]; omega)
  have hdel : ∀ c ∈ Y, ∀ w : V, (G.deleteEdges {s(x 1, z)}).Adj c w ↔ G.Adj c w := by
    intro c hc w
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have ⟨hcz, _, hcx1, _⟩ := hYsub c hc
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨he, -⟩ | ⟨he, -⟩)
    · exact hcx1 he
    · exact hcz he
  have hlp : IsLeapForPath (G.deleteEdges {s(x 1, z)}) C₁ a b := by
    rcases hl with ⟨-, t, hhd, hlst, hlp⟩ | ⟨-, t, hhd, hlst, -⟩
    · have hrot : C₁.rotate t = C₁ := by
        have hr := rotate_index hC₁nd (k := t) (j := 0) (by omega : 0 < C₁.length) hhd
        simpa only [List.rotate_zero] using hr
      rwa [hrot] at hlp
    · exfalso
      have hrot : C₁.rotate t = C₁.rotate (C₁.length - 1) :=
        rotate_index hC₁nd (k := t) (j := C₁.length - 1)
          (by omega) (by rw [hC1last]; exact hhd)
      have hmod : (C₁.length - 1 + (C₁.length - 1)) % C₁.length = C₁.length - 2 := by
        rw [show C₁.length - 1 + (C₁.length - 1) = C₁.length + (C₁.length - 2) by omega,
          Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrot, getLast?_rotate (by omega : 0 < C₁.length), hmod,
        List.getElem?_eq_getElem (by omega : C₁.length - 2 < C₁.length), hC1pen] at hlst
      exact hzP ((Option.some.inj hlst) ▸ List.getElem_mem (by omega : P.length - 2 < P.length))
  obtain ⟨_, _, hane, hnab', haadj', hbadj'⟩ := hlp
  have haadj : ∀ (t : ℕ) (ht : t < C₁.length),
      (G.Adj a (C₁[t]'ht) ↔ (t = 0 ∨ t = 1 ∨ t = C₁.length - 1)) := fun t ht => by
    rw [← hdel a haY]; exact haadj' t ht
  have hbadj : ∀ (t : ℕ) (ht : t < C₁.length),
      (G.Adj b (C₁[t]'ht) ↔ (t = 0 ∨ t = C₁.length - 2 ∨ t = C₁.length - 1)) := fun t ht => by
    rw [← hdel b hbY]; exact hbadj' t ht
  refine ⟨hane, fun hh => hnab' ((hdel a haY b).mpr hh),
    (haadj 1 (by omega)).mpr (Or.inr (Or.inl rfl)),
    fun hadj => by have := (hbadj 1 (by omega)).mp hadj; omega,
    by have hh := (hbadj (C₁.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl)); rwa [hC1pen] at hh,
    ?_, ?_⟩
  · intro m hm him hm1 hadj
    rw [← getElem_shorter_hole hm him (by omega : m - i + 2 < C₁.length)] at hadj
    have := (haadj (m - i + 2) (by omega)).mp hadj
    omega
  · intro m hm him hm2 hadj
    rw [← getElem_shorter_hole hm him (by omega : m - i + 2 < C₁.length)] at hadj
    have := (hbadj (m - i + 2) (by omega)).mp hadj
    omega

omit [DecidableEq V] [Fintype V] in
/-- Builds the induced path `(a :: x 2 :: T) ++ [b]` from `a` to `b` for a leap `(a, b)` on the
shorter hole `z :: x 2 :: P.drop i`. -/
private theorem isPathFrom_leap_shorter_hole [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hx2P : x 2 ∉ P)
    {i : ℕ} (hi3 : i + 2 < P.length) (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i))
    {a b : V} (haY : a ∈ Y) (hbY : b ∈ Y) (hane : a ≠ b) (hnab : ¬ G.Adj a b)
    (hax2 : G.Adj a (x 2)) (hbx2 : ¬ G.Adj b (x 2))
    (hbpn : G.Adj b (P[P.length - 2]'(by omega)))
    (hanot : ∀ m (hm : m < P.length), i ≤ m → m + 1 < P.length → ¬ G.Adj a (P[m]'hm))
    (hbnot : ∀ m (hm : m < P.length), i ≤ m → m + 2 < P.length → ¬ G.Adj b (P[m]'hm)) :
    let T : List V := (P.drop i).take (P.length - 2 - i + 1)
    IsPathFrom G ((a :: x 2 :: T) ++ [b]) a b ∧
      ((a :: x 2 :: T) ++ [b]).length = (z :: x 2 :: P.drop i).length := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, _, _, _⟩ := hHyp
  have ⟨hPl, _, _⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  have hYout := not_mem_hub_of_mem_path hHyp Set.Subset.rfl hP hPI
  set T : List V := (P.drop i).take (P.length - 2 - i + 1)
  have hT : IsPathFrom G T (P[i]'(by omega)) (P[P.length - 2]'(by omega)) :=
    isPathFrom_slice hPl (by omega) (by omega)
  have hTmem : ∀ w ∈ T,
      ∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ P.length - 2 ∧ (P[m]'hm) = w :=
    fun w hw => (mem_slice_iff P (by omega) (by omega : P.length - 2 < P.length)).mp hw
  have hTP : ∀ w ∈ T, w ∈ P := fun w hw => by
    obtain ⟨m, hm, -, -, rfl⟩ := hTmem w hw; exact List.getElem_mem hm
  have hR1 : IsPathFrom G (x 2 :: T) (x 2) (P[P.length - 2]'(by omega)) := by
    refine isPathFrom_cons_of_only_adj_start hT hxI (fun hmem => hx2P (hTP _ hmem)) ?_
    intro w hw hwne hadj
    obtain ⟨m, hm, him, _, rfl⟩ := hTmem w hw
    exact hwne (hPnd.getElem_inj_iff.mpr ((hlast m hm him).mp hadj))
  have ⟨_, _, _, hane2⟩ := hYsub a haY
  have ⟨_, _, _, hbne2⟩ := hYsub b hbY
  have hR2 : IsPathFrom G (a :: x 2 :: T) a (P[P.length - 2]'(by omega)) := by
    refine isPathFrom_cons_of_only_adj_start hR1 hax2 ?_ ?_
    · intro hmem
      rcases List.mem_cons.mp hmem with he | he
      · exact hane2 he
      · exact hYout a (hTP _ he) haY
    · intro w hw hwne
      rcases List.mem_cons.mp hw with he | he
      · exact absurd he hwne
      · obtain ⟨m, hm, him, _, rfl⟩ := hTmem w he
        exact hanot m hm him (by omega)
  refine ⟨isPathFrom_snoc hR2 hbpn ?_ ?_, ?_⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with he | he
    · exact hane he.symm
    rcases List.mem_cons.mp he with he | he
    · exact hbne2 he
    · exact hYout b (hTP _ he) hbY
  · intro w hw hwne
    rcases List.mem_cons.mp hw with he | he
    · rw [he]; exact fun hadj => hnab hadj.symm
    rcases List.mem_cons.mp he with he | he
    · rw [he]; exact hbx2
    · obtain ⟨m, hm, him, hmn, rfl⟩ := hTmem w he
      refine hbnot m hm him ?_
      rcases Nat.lt_or_ge m (P.length - 2) with hlt | hge
      · omega
      · exact absurd (hPnd.getElem_inj_iff.mpr (by omega : m = P.length - 2) ▸ rfl) hwne
  · simp only [T, List.length_append, List.length_cons, List.length_take, List.length_drop,
      List.length_nil]
    omega

omit [DecidableEq V] [Fintype V] in
/-- Derives a contradiction from a leap `(a, b)` for `C₁ = z :: x 2 :: P.drop i` by building the odd
path `a - x 2 - pᵢ - ⋯ - pₙ - b` with `{x 0, x 1}`-complete ends. -/
private theorem false_of_leap_path_shorter_hole [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hx2P : x 2 ∉ P) (hx20 : ¬ G.Adj (x 2) (x 0))
    {i : ℕ} (hi : 0 < i) (hi3 : i + 2 < P.length)
    (hC₁even : Even (z :: x 2 :: P.drop i).length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i))
    {a b : V} (haY : a ∈ Y) (hbY : b ∈ Y) (hane : a ≠ b) (hnab : ¬ G.Adj a b)
    (hax2 : G.Adj a (x 2)) (hbx2 : ¬ G.Adj b (x 2))
    (hbpn : G.Adj b (P[P.length - 2]'(by omega)))
    (hanot : ∀ m (hm : m < P.length), i ≤ m → m + 1 < P.length → ¬ G.Adj a (P[m]'hm))
    (hbnot : ∀ m (hm : m < P.length), i ≤ m → m + 2 < P.length → ¬ G.Adj b (P[m]'hm)) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hPl, hPhead, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 := getElem_last_of_getLast? hPlast (by omega)
  have hnopair : ∀ m (hm : m < P.length), 0 < m → m + 1 < P.length →
      ¬ (G.Adj (P[m]'hm) (x 0) ∧ G.Adj (P[m]'hm) (x 1)) :=
    fun m hm h1 h2 => not_adj_both_of_subset_wheelSystemA (A := wheelSystemA G z A₀ x 1)
      Set.Subset.rfl _ (hPI _ (getElem_mem_interior hPl hm h1 h2))
  let T : List V := (P.drop i).take (P.length - 2 - i + 1)
  have hTmem : ∀ w ∈ T,
      ∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ P.length - 2 ∧ (P[m]'hm) = w :=
    fun w hw => (mem_slice_iff P (by omega) (by omega : P.length - 2 < P.length)).mp hw
  have ⟨_, hane0, hane1, _⟩ := hYsub a haY
  have ⟨_, hbne0, hbne1, _⟩ := hYsub b hbY
  obtain ⟨hR, hRlen⟩ := isPathFrom_leap_shorter_hole hHyp hP hPI hx2P hi3 hxI hlast haY hbY
    hane hnab hax2 hbx2 hbpn hanot hbnot
  have hX : AnticonnectedSet G ({x 0, x 1} : Set V) :=
    anticonnectedSet_pair (fun he => by have := hws.inj 0 (by omega) 1 (by omega) he; omega)
      (x0_not_adj_x1 hws)
  have hRmem : ∀ w ∈ (a :: x 2 :: T) ++ [b],
      w = a ∨ w = x 2 ∨ (∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ P.length - 2 ∧
        (P[m]'hm) = w) ∨ w = b := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      rcases List.mem_cons.mp hw with he | hw
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl (hTmem w hw)))
    · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hw)))
  have hXcompl : ∀ w ∈ (a :: x 2 :: T) ++ [b],
      VertexComplete G w ({x 0, x 1} : Set V) → w = a ∨ w = b := by
    intro w hw hwc
    rcases hRmem w hw with he | he | ⟨m, hm, _, _, rfl⟩ | he
    · exact Or.inl he
    · exact (hx20 (he ▸ hwc (x 0) (by simp))).elim
    · exact (hnopair m hm (by omega) (by omega) ⟨hwc (x 0) (by simp), hwc (x 1) (by simp)⟩).elim
    · exact Or.inr he
  have hXP : ({x 0, x 1} : Set V) ⊆ {v : V | v ∈ (a :: x 2 :: T) ++ [b]}ᶜ := by
    intro v hv hmem
    have hv' : v = x 0 ∨ v = x 1 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv
    rcases hRmem v hmem with he | he | ⟨m, hm, _, _, rfl⟩ | he
    · rcases hv' with rfl | rfl; exacts [hane0 he.symm, hane1 he.symm]
    · rcases hv' with rfl | rfl
      · have := hws.inj 0 (by omega) 2 le_rfl he; omega
      · have := hws.inj 1 (by omega) 2 le_rfl he; omega
    · rcases hv' with h0 | h1
      · have h00 : (P[0]'(by omega)) = x 0 := getElem_zero_of_head? hPhead (by omega)
        have := hPnd.getElem_inj_iff.mp (h0.trans h00.symm); omega
      · have := hPnd.getElem_inj_iff.mp (h1.trans hlastP.symm); omega
    · rcases hv' with rfl | rfl; exacts [hbne0 he.symm, hbne1 he.symm]
  have haXc : VertexComplete G a ({x 0, x 1} : Set V) := by
    rintro w (rfl | rfl); exacts [(hYx0 a haY).symm, (hYx1 a haY).symm]
  have hbXc : VertexComplete G b ({x 0, x 1} : Set V) := by
    rintro w (rfl | rfl); exacts [(hYx0 b hbY).symm, (hYx1 b hbY).symm]
  have hodd : Odd (pathLength ((a :: x 2 :: T) ++ [b])) := by
    rw [pathLength.eq_1, hRlen]
    obtain ⟨r, hr⟩ := hC₁even
    exact ⟨r - 1, by simp only [List.length_cons, List.length_drop] at hr ⊢; omega⟩
  rcases complete_edge_or_short_of_odd_path G hF5 _ a b hR hodd
      ({x 0, x 1} : Set V) hXP hX haXc hbXc with ⟨u, hu, v, hv, hE⟩ | ⟨h3, -⟩
  · rcases hXcompl u hu hE.2.1 with rfl | rfl <;> rcases hXcompl v hv hE.2.2 with rfl | rfl <;>
      first | exact G.irrefl hE.1 | exact hnab hE.1 | exact hnab hE.1.symm
  · rw [pathLength.eq_1, hRlen] at h3
    obtain ⟨r, hr⟩ := hC₁even
    simp only [List.length_cons, List.length_drop] at h3 hr; omega

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `x₂` is adjacent to neither `x₀` nor `x₁`,
`z` is `Y`-complete, and `P` has no `Y`-complete edge. Let `pᵢ` be the last neighbour of `x₂` on
`P`. Suppose also that `y` is adjacent to `x₂` or to `pₙ`. If some `pₖ` with `k ≥ i` is
`Y₀`-complete, then `i = n`. -/
theorem last_neighbour_eq_last_of_complete [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length)
    (hx20 : ¬ G.Adj (x 2) (x 0))
    (hzY : VertexComplete G z Y)
    (hno : ∀ k (hk : k + 1 < P.length), ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i))
    (hycontact : G.Adj y (x 2) ∨ G.Adj y (P[P.length - 2]'(by omega)))
    {k : ℕ} (hk : k + 1 < P.length) (hik : i ≤ k)
    (hkc : VertexComplete G (P[k]'(by omega)) (Y \ {y})) :
    i = P.length - 2 := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have ⟨hYsub, hYanti, _, hYx1, hYx2, _⟩ := hHyp
  have ⟨hPl, _, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  obtain ⟨hzP, hx2P, _, -⟩ := rim_path_facts hBerge hws Set.Subset.rfl hP hPI (by omega)
  have hYout := not_mem_hub_of_mem_path hHyp Set.Subset.rfl hP hPI
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 := getElem_last_of_getLast? hPlast (by omega)
  have hzint : ∀ w ∈ interior P, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z w (hPI w hw)
  by_contra hine
  have hi3 : i + 2 < P.length := by omega
  set C₁ : List V := z :: x 2 :: P.drop i
  have hC₁len : C₁.length = P.length - i + 2 := by
    simp only [C₁, List.length_cons, List.length_drop]
  have hC₁ : IsHoleList G C₁ :=
    isHoleList_cons_cons_drop hP hPI (fun w hw => wheelSystemA_no_z w hw)
      (hws.adj 1 (by omega))
      (hws.adj 2 le_rfl) hzP hx2P hi (by omega) hlast
  have hC₁even : Even C₁.length := hBerge.even_of_isHoleList hC₁
  have hL6 : 6 ≤ C₁.length := by obtain ⟨r, hr⟩ := hC₁even; omega
  have hmemP : ∀ m (hm : m < P.length), i ≤ m → (P[m]'hm) ∈ C₁ := by
    intro m hm him
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    rw [List.mem_iff_getElem]
    exact ⟨m - i, by rw [List.length_drop]; omega, by
      rw [List.getElem_drop]; exact hPnd.getElem_inj_iff.mpr (by omega)⟩
  have hx1C : x 1 ∈ C₁ := hlastP ▸ hmemP (P.length - 1) (by omega) (by omega)
  have hzC : z ∈ C₁ := List.mem_cons_self
  have hx2C : x 2 ∈ C₁ := List.mem_cons_of_mem _ List.mem_cons_self
  have hCY : ∀ w ∈ C₁, w ∉ Y := by
    intro w hw hwY
    have ⟨hwz, _, _, hwx2⟩ := hYsub w hwY
    rcases List.mem_cons.mp hw with hw | hw
    · exact hwz hw
    rcases List.mem_cons.mp hw with hw | hw
    · exact hwx2 hw
    · exact hYout w (List.mem_of_mem_drop hw) hwY
  have honly := complete_vertices_of_shorter_hole hBerge hYanti hP hi hin
    hC₁ hCY hzY hYx1 hYx2 (hws.adj 1 (by omega)) hzint hno
  have hPne1 : ∀ m (hm : m < P.length), m + 1 < P.length → (P[m]'hm) ≠ x 1 := fun m hm hm1 he => by
    have := hPnd.getElem_inj_iff.mp (he.trans hlastP.symm); omega
  have hPnez : ∀ m (hm : m < P.length), (P[m]'hm) ≠ z :=
    fun m hm he => hzP (he ▸ List.getElem_mem hm)
  have hYnb : ∀ w ∈ Y, ∃ c ∈ C₁, c ≠ x 1 ∧ c ≠ z ∧ G.Adj w c := by
    intro w hw
    by_cases hwy : w = y
    · subst hwy
      rcases hycontact with h | h
      · exact ⟨x 2, hx2C, fun he => by have := hws.inj 2 le_rfl 1 (by omega) he; omega,
          (hws.notMem_and_ne 2 le_rfl).2, h⟩
      · exact ⟨_, hmemP _ (by omega) (by omega), hPne1 _ (by omega) (by omega),
          hPnez _ (by omega), h⟩
    · exact ⟨_, hmemP k (by omega) hik, hPne1 k (by omega) (by omega), hPnez k (by omega),
        (hkc w ⟨hw, hwy⟩).symm⟩
  rcases hat_or_leap_of_complete_edge G hBerge Y hYanti C₁ hC₁ hCY
      (by simp only [holeLength]; omega) (x 1) z hx1C hzC
      (hws.adj 1 (by omega)).symm hYx1 hzY
      (fun w hw hwc => (honly w hw hwc).symm) with ⟨h, hhY, hhat⟩ | ⟨a, haY, b, hbY, hl⟩
  · obtain ⟨_, _, _, _, _, _, hhatNo⟩ := hhat
    obtain ⟨c, hcC, hc1, hcz, hadj⟩ := hYnb h hhY
    exact hhatNo c hcC hc1 hcz hadj
  · obtain ⟨hane, hnab, hax2, hbx2, hbpn, hanot, hbnot⟩ :=
      leap_adj_facts_of_shorter_hole hHyp hP hzP hi3 hC₁ haY hbY hl
    exact false_of_leap_path_shorter_hole hF5 hws hHyp hP hPI hx2P hx20 hi hi3 hC₁even hxI hlast
      haY hbY hane hnab hax2 hbx2 hbpn hanot hbnot

end PaperLib.PerfectGraph
