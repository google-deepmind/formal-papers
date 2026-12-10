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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.HoleThroughThirdTerm
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermNonadjacent
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The hub vertex misses the path

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices, such that `x₂`
is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete interior
vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected. Let `f₁ ≠ f`
be the only neighbour of `x₁` in `A`, let `Q` be a path from `f` to `f₁` inside `A`, and suppose
`z-x₂-Q-x₁-z` is a hole. This file shows that `y` has no neighbour on `Q` other than possibly `f₁`.

## Main results

* `not_adj_hub_vertex_hole_path`: `y` misses `Q`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Helper lemmas for antiholes and anticonnected sets -/

omit [DecidableEq V] [Fintype V] in
/-- A hole and an antihole of length greater than `4` in a graph of `F₆` cannot share three
distinct vertices. -/
private theorem three_common [Finite V] {G : SimpleGraph V} (hG : InF6 G) {C D : List V}
    (hC : IsHoleList G C) (hCl : 4 < holeLength C)
    (hD : IsAntiholeList G D) (hDl : 4 < holeLength D)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∈ C)
    (haD : a ∈ D) (hbD : b ∈ D) (hcD : c ∈ D) : False := by
  classical
  have := Fintype.ofFinite V
  have h := ncard_hole_inter_antihole_le_two G hG C D hC hCl hD hDl
  have hsub : ({a, b, c} : Set V) ⊆ {w : V | w ∈ C} ∩ {w : V | w ∈ D} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨haC, haD⟩
    · exact ⟨hbC, hbD⟩
    · exact ⟨hcC, hcD⟩
  have h3 : ({a, b, c} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

omit [Fintype V] [DecidableEq V] in
/-- In an anticonnected set, a vertex with another vertex beside it has a **non**neighbour
inside the set (the first step of an antipath out of it). -/
private theorem exists_nonneighbour_of_anticonnected' {G : SimpleGraph V} {S : Set V}
    (hS : AnticonnectedSet G S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : v ≠ u) :
    ∃ w ∈ S, w ≠ u ∧ ¬ G.Adj u w := by
  have key : ∀ (a b : ↥S), (Gᶜ.induce S).Walk a b → (a : V) = u → (b : V) ≠ u →
      ∃ w ∈ S, w ≠ u ∧ ¬ G.Adj u w := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a' c' b' h q ih =>
        intro ha hb
        have h' : Gᶜ.Adj (a' : V) (c' : V) := h
        rw [ha] at h'
        have hcompl : u ≠ (c' : V) ∧ ¬ G.Adj u (c' : V) := by
          simpa [SimpleGraph.compl_adj] using h'
        exact ⟨(c' : V), c'.2, fun hc => hcompl.1 hc.symm, hcompl.2⟩
  exact (hS ⟨u, hu⟩ ⟨v, hv⟩).elim (fun p => key _ _ p rfl huv)

omit [DecidableEq V] [Fintype V] in
/-- The wheel center `z` does not belong to any subset of `A₁`. -/
private theorem z_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) :
    z ∉ A := fun h => not_vertexComplete_of_mem_wheelSystemA _ (hAsub h) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro w (rfl | rfl)
  · exact hws.adj 0 (by omega)
  · exact hws.adj 1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- No vertex of the hub `Y` belongs to any subset of `A₁`. -/
private theorem hub_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) {w : V} (hw : w ∈ Y) :
    w ∉ A := fun h => not_vertexComplete_of_mem_wheelSystemA _ (hAsub h) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro v (rfl | rfl)
  · exact (hHyp.complete_x0 w hw).symm
  · exact (hHyp.complete_x1 w hw).symm

omit [DecidableEq V] [Fintype V] in
/-- Closing the path `x 2 :: (S ++ [y])` with `z` forms a hole, forcing `i + 4` to be even. -/
private theorem even_add_four_of_least_neighbour_hole [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f y : V} (hyY : y ∈ Y) (hyz : G.Adj y z) (hfadj : G.Adj (x 2) f)
    (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f) (hx2ny : ¬ G.Adj (x 2) y)
    {S : List V} {i : ℕ} (hSlen' : S.length = i + 1) (hSA : ∀ w ∈ S, w ∈ A)
    (hSy : IsPathFrom G (S ++ [y]) f y) :
    ∃ k : ℕ, i + 4 = k + k := by
  have := Fintype.ofFinite V
  classical
  have ⟨hyz', _, _, hyx2⟩ := hHyp.1 y hyY
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzAdjA : ∀ w ∈ A, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z _ (hAsub hw)
  have hx2A : x 2 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 2 (by omega))
  have hx2Sy : x 2 ∉ S ++ [y] := fun h => (List.mem_append.mp h).elim
    (fun h1 => hx2A (hSA _ h1)) (fun h2 => hyx2 (List.mem_singleton.mp h2).symm)
  have hT : IsPathFrom G (x 2 :: (S ++ [y])) (x 2) y := by
    refine isPathFrom_cons hSy hfadj hx2Sy fun w hw hwf => (List.mem_append.mp hw).elim
      (fun h1 hadj => hwf (hfuniq w (hSA w h1) hadj))
      (fun h2 => (List.mem_singleton.mp h2) ▸ hx2ny)
  have hTlen : (x 2 :: (S ++ [y])).length = i + 3 := by
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  have hzT : z ∉ x 2 :: (S ++ [y]) := fun h => by
    rcases List.mem_cons.mp h with h | h
    · exact (hzx 2 (by omega)).ne h
    rcases List.mem_append.mp h with h | h
    · exact z_notMem_of_subset_A1 hws hAsub (hSA z h)
    · exact hyz'.symm (List.mem_singleton.mp h)
  have hhole : IsHoleList G (z :: x 2 :: (S ++ [y])) := by
    refine isHoleList_of_path_add_vertex hT ?_ (hzx 2 (by omega)) hyz.symm hzT ?_
    · have := pathLength.eq_1 (x 2 :: (S ++ [y])); omega
    · intro w hw
      obtain ⟨hwT, hw2, hwy⟩ := (mem_interior_iff_of_pathFrom hT).mp hw
      rcases List.mem_cons.mp hwT with h | h
      · exact absurd h hw2
      rcases List.mem_append.mp h with h | h
      · exact hzAdjA w (hSA w h)
      · exact absurd (List.mem_singleton.mp h) hwy
  have heven := hBerge.even_of_isHoleList hhole
  have hlen : holeLength (z :: x 2 :: (S ++ [y])) = i + 4 := by
    simp only [holeLength, List.length_cons, List.length_append, List.length_nil]; omega
  rwa [hlen] at heven

omit [DecidableEq V] [Fintype V] in
/-- From a least index `i < Q.length - 1` with `G.Adj y Q[i]`, build the prefix `S` of `Q` and the
odd path `x 2 :: ((S ++ [y]) ++ [x 1])` of length `i + 3`. -/
private theorem odd_path_of_least_neighbour [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁)
    (hx2x1 : ¬ G.Adj (x 2) (x 1))
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z) (hx2ny : ¬ G.Adj (x 2) y)
    {i : ℕ} (hiQ : i + 1 < Q.length) (hyqi : G.Adj y (Q[i]'(Nat.lt_of_succ_lt hiQ)))
    (hmin : ∀ j : ℕ, j < i → ∀ hj : j + 1 < Q.length,
      ¬ G.Adj y (Q[j]'(Nat.lt_of_succ_lt hj))) :
    let S : List V := (Q.drop 0).take (i - 0 + 1)
    IsPathFrom G (x 2 :: ((S ++ [y]) ++ [x 1])) (x 2) (x 1) ∧
      pathLength (x 2 :: ((S ++ [y]) ++ [x 1])) = i + 3 ∧
      Odd (pathLength (x 2 :: ((S ++ [y]) ++ [x 1]))) ∧
      (∀ w ∈ S, w ∈ A) ∧
      (∀ w ∈ x 2 :: ((S ++ [y]) ++ [x 1]), w = x 2 ∨ w ∈ S ∨ w = y ∨ w = x 1) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, hYx1, _, _⟩ := hHyp
  have ⟨_, _, hyx1, hyx2⟩ := hYsub y hyY
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hyA : y ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) hyz.symm
  have hx2A : x 2 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 2 (by omega))
  have hx1A : x 1 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 1 (by omega))
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQ0f : Q[0]'hQpos = f := getElem_zero_of_head? hQ.2.1 hQpos
  have hQlastf₁ : Q[Q.length - 1]'(by omega) = f₁ :=
    getElem_last_of_getLast? hQ.2.2 hQpos
  have hx2nex1 : x 2 ≠ x 1 := fun h => by
    have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hilt : i < Q.length := by omega
  set S : List V := (Q.drop 0).take (i - 0 + 1) with hSdef
  have hSlen : S.length = i - 0 + 1 := length_slice Q (Nat.zero_le i) hilt
  have hSlen' : S.length = i + 1 := by omega
  have hS : IsPathFrom G S f (Q[i]'hilt) :=
    ⟨isPathList_take (isPathList_drop hQ.1 (by omega)) (by omega),
      (head?_slice Q (Nat.zero_le i) hilt).trans (congrArg some hQ0f),
      getLast?_slice Q (Nat.zero_le i) hilt⟩
  have hSmem : ∀ w ∈ S, ∃ (k : ℕ) (hk : k < Q.length), k ≤ i ∧ Q[k]'hk = w := by
    intro w hw
    obtain ⟨k, hk, -, hki, hkw⟩ := (mem_slice_iff Q (Nat.zero_le i) hilt).mp hw
    exact ⟨k, hk, hki, hkw⟩
  have hSA : ∀ w ∈ S, w ∈ A := fun w hw => by
    obtain ⟨k, hk, -, rfl⟩ := hSmem w hw
    exact hQA _ (List.getElem_mem hk)
  have hyother : ∀ w ∈ S, w ≠ Q[i]'hilt → ¬ G.Adj y w := by
    intro w hw hwne
    obtain ⟨k, hk, hki, rfl⟩ := hSmem w hw
    have hkne : k ≠ i := fun h => hwne (getElem_congr_idx Q hk hilt h)
    exact hmin k (by omega) (by omega)
  have hx2other : ∀ w ∈ S, w ≠ f → ¬ G.Adj (x 2) w := fun w hw hwf hadj =>
    hwf (hfuniq w (hSA w hw) hadj)
  have hx1other : ∀ w ∈ S, ¬ G.Adj (x 1) w := by
    intro w hw hadj
    obtain ⟨k, hk, hki, rfl⟩ := hSmem w hw
    have heq : Q[k]'hk = f₁ := hf₁uniq _ (hQA _ (List.getElem_mem hk)) hadj
    rw [← hQlastf₁] at heq
    have hk_eq : k = Q.length - 1 := by
      by_contra hne
      exact path_ne_of_ne_index hQ.1 hk (by omega) hne heq
    omega
  have hSy : IsPathFrom G (S ++ [y]) f y :=
    isPathFrom_concat hS hyqi (fun h => hyA (hSA y h)) hyother
  have hieven := even_add_four_of_least_neighbour_hole hBerge hws hHyp hAsub hyY hyz hfadj hfuniq
    hx2ny hSlen' hSA hSy
  have hx2Sy : x 2 ∉ S ++ [y] := fun h => (List.mem_append.mp h).elim
    (fun h1 => hx2A (hSA _ h1)) (fun h2 => hyx2 (List.mem_singleton.mp h2).symm)
  have hx1Sy : x 1 ∉ S ++ [y] := fun h => (List.mem_append.mp h).elim
    (fun h1 => hx1A (hSA _ h1)) (fun h2 => hyx1 (List.mem_singleton.mp h2).symm)
  have hU : IsPathFrom G (x 2 :: ((S ++ [y]) ++ [x 1])) (x 2) (x 1) := by
    refine isPathFrom_cons_concat hSy hfadj (hYx1 y hyY) hx2x1 hx2nex1 hx2Sy hx1Sy ?_ ?_
    · intro w hw hwf
      rcases List.mem_append.mp hw with h | h
      · exact hx2other w h hwf
      · rw [List.mem_singleton.mp h]; exact hx2ny
    · intro w hw hwy
      rcases List.mem_append.mp hw with h | h
      · exact hx1other w h
      · exact absurd (List.mem_singleton.mp h) hwy
  have hUlenP : pathLength (x 2 :: ((S ++ [y]) ++ [x 1])) = i + 3 := by
    rw [pathLength_cons_append_singleton]
    simp only [List.length_append, List.length_singleton, hSlen']
  have hodd : Odd (pathLength (x 2 :: ((S ++ [y]) ++ [x 1]))) := by
    obtain ⟨k, hk⟩ := hieven; exact ⟨k - 1, by rw [hUlenP]; omega⟩
  refine ⟨hU, hUlenP, hodd, hSA, ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with h | h
  · exact Or.inl h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp h)))
  · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp h)))

omit [DecidableEq V] [Fintype V] in
/-- If `y` has a neighbour on `Q` before `f₁`, then `y` is adjacent to `f`. -/
private theorem adj_y_f_of_exists_neighbour [Finite V] {G : SimpleGraph V} (hInF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁)
    (hx2x1 : ¬ G.Adj (x 2) (x 1))
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0anti : AnticonnectedSet G (Y \ {y})) (hzNon : ∃ w ∈ Y \ {y}, ¬ G.Adj z w)
    (hyNon : ∃ w ∈ Y \ {y}, ¬ G.Adj y w)
    (hx2Y0 : VertexComplete G (x 2) (Y \ {y})) (hx2ny : ¬ G.Adj (x 2) y)
    {i0 : ℕ} (hi0 : i0 + 1 < Q.length) (hadj0 : G.Adj y (Q[i0]'(by omega))) :
    G.Adj y f := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hInF5
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hyz', _, _, _⟩ := hYsub y hyY
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzAdjA : ∀ w ∈ A, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z _ (hAsub hw)
  have hzAmem : z ∉ A := z_notMem_of_subset_A1 hws hAsub
  have hYA : ∀ w ∈ Y, w ∉ A := fun _ hw => hub_notMem_of_subset_A1 hHyp hAsub hw
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQ0f : Q[0]'hQpos = f := getElem_zero_of_head? hQ.2.1 hQpos
  obtain ⟨i, hiQ, hyqi, hmin⟩ :
      ∃ i : ℕ, ∃ h : i + 1 < Q.length, G.Adj y (Q[i]'(Nat.lt_of_succ_lt h)) ∧
        ∀ j : ℕ, j < i → ∀ hj : j + 1 < Q.length,
          ¬ G.Adj y (Q[j]'(Nat.lt_of_succ_lt hj)) := by
    have hP' : ∃ i : ℕ, ∃ h : i + 1 < Q.length, G.Adj y (Q[i]'(Nat.lt_of_succ_lt h)) :=
      ⟨i0, hi0, hadj0⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec hP'
    exact ⟨Nat.find hP', h1, h2, fun j hj hjq hadj => Nat.find_min hP' hj ⟨hjq, hadj⟩⟩
  have hilt : i < Q.length := by omega
  set S : List V := (Q.drop 0).take (i - 0 + 1)
  obtain ⟨hU, hUlenP, hodd, hSA, hUmem⟩ :=
    odd_path_of_least_neighbour hBerge hws hHyp hAsub hfadj hfuniq hf₁uniq hx2x1 hQ hQA
      hyY hyz hx2ny hiQ hyqi hmin
  have hXanti : AnticonnectedSet G ((Y \ {y}) ∪ {z}) := by
    obtain ⟨w, hwY0, hwz⟩ := hzNon
    refine connectedSet_union_singleton hY0anti ⟨w, hwY0, ?_⟩
    simp only [SimpleGraph.compl_adj]
    exact ⟨fun h => (hYsub w hwY0.1).1 h.symm, hwz⟩
  have hXP : ((Y \ {y}) ∪ {z}) ⊆ {v : V | v ∈ x 2 :: ((S ++ [y]) ++ [x 1])}ᶜ := by
    intro v hv hvmem
    have hvU := hUmem v hvmem
    rcases hv with hv | hv
    · have ⟨_, _, hv1, hv2⟩ := hYsub v hv.1
      rcases hvU with h | h | h | h
      · exact hv2 h
      · exact hYA v hv.1 (hSA v h)
      · exact hv.2 h
      · exact hv1 h
    · have hvz : v = z := Set.mem_singleton_iff.mp hv
      rcases hvU with h | h | h | h
      · rw [hvz] at h; exact (hzx 2 (by omega)).ne h
      · have hvA := hSA v h; rw [hvz] at hvA; exact hzAmem hvA
      · rw [hvz] at h; exact hyz' h.symm
      · rw [hvz] at h; exact (hzx 1 (by omega)).ne h
  have hx2X : VertexComplete G (x 2) ((Y \ {y}) ∪ {z}) := by
    rintro q (hq | hq)
    · exact hx2Y0 q hq
    · rw [Set.mem_singleton_iff.mp hq]; exact (hzx 2 (by omega)).symm
  have hx1X : VertexComplete G (x 1) ((Y \ {y}) ∪ {z}) := by
    rintro q (hq | hq)
    · exact hYx1 q hq.1
    · rw [Set.mem_singleton_iff.mp hq]; exact (hzx 1 (by omega)).symm
  have honly : ∀ w ∈ x 2 :: ((S ++ [y]) ++ [x 1]),
      VertexComplete G w ((Y \ {y}) ∪ {z}) → w = x 2 ∨ w = x 1 := by
    intro w hw hwc
    rcases hUmem w hw with h | h | h | h
    · exact Or.inl h
    · exact absurd (hwc z (Or.inr rfl)).symm (hzAdjA w (hSA w h))
    · obtain ⟨v, hvY0, hvadj⟩ := hyNon
      exact absurd (h ▸ hwc v (Or.inl hvY0)) hvadj
    · exact Or.inr h
  have hi3 : i + 3 = 3 := by
    rcases complete_edge_or_short_of_odd_path G hInF5 (x 2 :: ((S ++ [y]) ++ [x 1])) (x 2) (x 1)
        hU hodd ((Y \ {y}) ∪ {z}) hXP hXanti hx2X hx1X with
      ⟨u, hu, v, hv, hedge⟩ | ⟨h3, -⟩
    · exfalso
      rcases honly u hu hedge.2.1 with rfl | rfl
      · rcases honly v hv hedge.2.2 with rfl | rfl
        · exact G.irrefl hedge.1
        · exact hx2x1 hedge.1
      · rcases honly v hv hedge.2.2 with rfl | rfl
        · exact hx2x1 hedge.1.symm
        · exact G.irrefl hedge.1
    · rwa [hUlenP] at h3
  have hi0' : i = 0 := by omega
  have hQif : Q[i]'hilt = f := (getElem_congr_idx Q hilt hQpos hi0').trans hQ0f
  rwa [hQif] at hyqi

omit [DecidableEq V] [Fintype V] in
/-- Extend an antipath in `Y \ {y}` from `u` to `y` by appending `x 2`. -/
private theorem exists_antipath_append_third_term [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {y u : V} (hyY : y ∈ Y) (hY0anti : AnticonnectedSet G (Y \ {y}))
    (hx2Y0 : VertexComplete G (x 2) (Y \ {y})) (hx2ny : ¬ G.Adj (x 2) y)
    (hyNon : ∃ w ∈ Y \ {y}, ¬ G.Adj y w)
    (huY0 : u ∉ Y \ {y}) (huNon : ∃ w ∈ Y \ {y}, ¬ G.Adj u w)
    (huy : G.Adj u y) (hux2 : G.Adj (x 2) u) (hux1 : u ≠ x 1) :
    ∃ R : List V, IsPathFrom Gᶜ (R ++ [x 2]) u (x 2) ∧ 3 ≤ R.length ∧ u ∈ R ∧
      x 1 ∉ R ++ [x 2] ∧ (∀ w ∈ R, w = u ∨ w = y ∨ w ∈ Y \ {y}) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, _, _, _⟩ := hHyp
  have ⟨_, _, hyx1, hyx2⟩ := hYsub y hyY
  have hx2nex1 : x 2 ≠ x 1 := fun h => by
    have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hyY0mem : y ∉ Y \ {y} := fun h => h.2 rfl
  obtain ⟨R, hR, hRint⟩ := exists_antipath_interior_in hY0anti huY0 hyY0mem huNon hyNon
  have hRmem : ∀ w ∈ R, w = u ∨ w = y ∨ w ∈ Y \ {y} := by
    intro w hw
    by_cases h1 : w = u
    · exact Or.inl h1
    by_cases h2 : w = y
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hRint w ((mem_interior_iff_of_pathFrom hR).mpr ⟨hw, h1, h2⟩)))
  have hRpos : 0 < R.length := path_length_pos hR.1
  have hRlen : 3 ≤ R.length := by
    by_contra hc
    rcases (by omega : R.length = 1 ∨ R.length = 2) with h | h
    · refine huy.ne ?_
      have e0 : R[0]'(by omega) = u := getElem_zero_of_head? hR.2.1 (by omega)
      have e1 : R[R.length - 1]'(by omega) = y := getElem_last_of_getLast? hR.2.2 (by omega)
      rw [← e0, ← e1]
      exact getElem_congr_idx R _ _ (by omega)
    · have hadj : Gᶜ.Adj u y :=
        isPathFrom_ends_adj_of_length_one hR (by have := pathLength.eq_1 R; omega)
      rw [SimpleGraph.compl_adj] at hadj
      exact hadj.2 huy
  have hx2R : x 2 ∉ R := by
    intro h
    rcases hRmem _ h with h | h | h
    · exact hux2.ne h
    · exact hyx2 h.symm
    · obtain ⟨_, _, _, hnotx2⟩ := hYsub _ h.1
      exact hnotx2 rfl
  have hR₁ : IsPathFrom Gᶜ (R ++ [x 2]) u (x 2) := by
    refine isPathFrom_concat hR ?_ hx2R ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨fun h => hyx2 h.symm, hx2ny⟩
    · intro w hw hwy
      rcases hRmem w hw with h | h | h
      · subst h
        rw [SimpleGraph.compl_adj]
        exact fun hc => hc.2 hux2
      · exact absurd h hwy
      · rw [SimpleGraph.compl_adj]
        exact fun hc => hc.2 (hx2Y0 w h)
  have hx1R₁ : x 1 ∉ R ++ [x 2] := by
    intro h
    rcases List.mem_append.mp h with h | h
    · rcases hRmem _ h with h | h | h
      · exact hux1 h.symm
      · exact hyx1 h.symm
      · obtain ⟨_, _, hnotx1, _⟩ := hYsub _ h.1
        exact hnotx1 rfl
    · exact hx2nex1 (List.mem_singleton.mp h).symm
  exact ⟨R, hR₁, hRlen, mem_of_head?_eq_some hR.2.1, hx1R₁, hRmem⟩

omit [DecidableEq V] [Fintype V] in
/-- An antihole through `f, z, x 2, x 1` contradicts `InF6 G` when `G.Adj y f` and `f` is
`Y \ {y}`-complete. -/
private theorem false_of_adj_y_f_complete [Finite V] {G : SimpleGraph V} (hInF6 : InF6 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {f : V} (hfadj : G.Adj (x 2) f) (hx1f : x 1 ≠ f) (hx1nadjf : ¬ G.Adj (x 1) f)
    (hzf : z ≠ f) (hznadjf : ¬ G.Adj z f) (hx2x1 : ¬ G.Adj (x 2) (x 1))
    {C₁ : List V} (hC₁ : IsHoleList G C₁) (hC₁len : 4 < holeLength C₁)
    (hzC₁ : z ∈ C₁) (hx2C₁ : x 2 ∈ C₁) (hx1C₁ : x 1 ∈ C₁)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z) (hfy : G.Adj y f)
    (hY0anti : AnticonnectedSet G (Y \ {y})) (hzNon : ∃ w ∈ Y \ {y}, ¬ G.Adj z w)
    (hyNon : ∃ w ∈ Y \ {y}, ¬ G.Adj y w)
    (hx2Y0 : VertexComplete G (x 2) (Y \ {y})) (hx2ny : ¬ G.Adj (x 2) y)
    (hfY0mem : f ∉ Y \ {y}) (hfY0 : VertexComplete G f (Y \ {y})) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, hYx1, _, _⟩ := hHyp
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hx2nex1 : x 2 ≠ x 1 := fun h => by
    have := hws.inj 2 (by omega) 1 (by omega) h; omega
  obtain ⟨R, hR₁, hRlen, hzR, hx1R₁, hRmem⟩ :=
    exists_antipath_append_third_term hws hHyp hyY hY0anti hx2Y0 hx2ny hyNon
      (fun h => (hYsub z h.1).1 rfl) hzNon hyz.symm (hzx 2 (by omega)).symm
      (hzx 1 (by omega)).ne
  have hR₂ : IsPathFrom Gᶜ ((R ++ [x 2]) ++ [x 1]) z (x 1) := by
    refine isPathFrom_concat hR₁ ?_ hx1R₁ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hx2nex1.symm, fun h => hx2x1 h.symm⟩
    · intro w hw hw2
      rcases List.mem_append.mp hw with h | h
      · rcases hRmem w h with h | h | h
        · subst h; rw [SimpleGraph.compl_adj]; exact fun hc => hc.2 (hzx 1 (by omega)).symm
        · subst h; rw [SimpleGraph.compl_adj]; exact fun hc => hc.2 (hYx1 w hyY)
        · rw [SimpleGraph.compl_adj]; exact fun hc => hc.2 (hYx1 w h.1)
      · exact absurd (List.mem_singleton.mp h) hw2
  have hfR₂ : f ∉ (R ++ [x 2]) ++ [x 1] := by
    intro h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases hRmem _ h with h | h | h
        · exact hzf h.symm
        · exact hfy.symm.ne h
        · exact hfY0mem h
      · exact hfadj.ne (List.mem_singleton.mp h).symm
    · exact hx1f (List.mem_singleton.mp h).symm
  have hD : IsAntiholeList G (f :: ((R ++ [x 2]) ++ [x 1])) := by
    refine isAntiholeList_of_antipath_add_vertex hR₂ ?_ ?_ ?_ hfR₂ ?_
    · have := pathLength.eq_1 ((R ++ [x 2]) ++ [x 1])
      simp only [List.length_append, List.length_singleton] at this ⊢; omega
    · rw [SimpleGraph.compl_adj]; exact ⟨hzf.symm, fun h => hznadjf h.symm⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hx1f.symm, fun h => hx1nadjf h.symm⟩
    · intro w hw
      obtain ⟨hwm, hwz, hw1⟩ := (mem_interior_iff_of_pathFrom hR₂).mp hw
      rw [SimpleGraph.compl_adj]
      intro hc
      rcases List.mem_append.mp hwm with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases hRmem w h with h | h | h
          · exact hwz h
          · exact hc.2 (h ▸ hfy.symm)
          · exact hc.2 (hfY0 w h)
        · exact hc.2 (List.mem_singleton.mp h ▸ hfadj.symm)
      · exact hw1 (List.mem_singleton.mp h)
  refine three_common (a := z) (b := x 2) (c := x 1) hInF6 hC₁ hC₁len hD ?_
    (hzx 2 (by omega)).ne (hzx 1 (by omega)).ne hx2nex1 hzC₁ hx2C₁ hx1C₁ ?_ ?_ ?_
  · simp only [holeLength, List.length_cons, List.length_append]; omega
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hzR))
  · exact List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))

omit [DecidableEq V] [Fintype V] in
/-- An antihole through `x 1, f, x 2` contradicts `InF6 G` when `G.Adj y f` and `f` is not
`Y \ {y}`-complete. -/
private theorem false_of_adj_y_f_not_complete [Finite V] {G : SimpleGraph V} (hInF6 : InF6 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {f : V} (hfadj : G.Adj (x 2) f) (hx1f : x 1 ≠ f) (hx1nadjf : ¬ G.Adj (x 1) f)
    (hx2x1 : ¬ G.Adj (x 2) (x 1))
    {C₁ : List V} (hC₁ : IsHoleList G C₁) (hC₁len : 4 < holeLength C₁)
    (hfC₁ : f ∈ C₁) (hx2C₁ : x 2 ∈ C₁) (hx1C₁ : x 1 ∈ C₁)
    {y : V} (hyY : y ∈ Y) (hfy : G.Adj y f)
    (hY0anti : AnticonnectedSet G (Y \ {y})) (hyNon : ∃ w ∈ Y \ {y}, ¬ G.Adj y w)
    (hx2Y0 : VertexComplete G (x 2) (Y \ {y})) (hx2ny : ¬ G.Adj (x 2) y)
    (hfY0mem : f ∉ Y \ {y}) (hfY0 : ¬ VertexComplete G f (Y \ {y})) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, hYx1, _, _⟩ := hHyp
  have hx2nex1 : x 2 ≠ x 1 := fun h => by
    have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hfNon : ∃ w ∈ Y \ {y}, ¬ G.Adj f w := by
    by_contra hc
    refine hfY0 (fun w hw => ?_)
    by_contra hadj
    exact hc ⟨w, hw, hadj⟩
  obtain ⟨R, hR₁, hRlen, hfR, hx1R₁, hRmem⟩ :=
    exists_antipath_append_third_term hws hHyp hyY hY0anti hx2Y0 hx2ny hyNon
      hfY0mem hfNon hfy.symm hfadj hx1f.symm
  have hD : IsAntiholeList G (x 1 :: (R ++ [x 2])) := by
    refine isAntiholeList_of_antipath_add_vertex hR₁ ?_ ?_ ?_ hx1R₁ ?_
    · have := pathLength.eq_1 (R ++ [x 2])
      simp only [List.length_append, List.length_singleton] at this ⊢; omega
    · rw [SimpleGraph.compl_adj]; exact ⟨hx1f, hx1nadjf⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hx2nex1.symm, fun h => hx2x1 h.symm⟩
    · intro w hw
      obtain ⟨hwm, hwf, hw2⟩ := (mem_interior_iff_of_pathFrom hR₁).mp hw
      rw [SimpleGraph.compl_adj]
      intro hc
      rcases List.mem_append.mp hwm with h | h
      · rcases hRmem w h with h | h | h
        · exact hwf h
        · exact hc.2 (h ▸ hYx1 y hyY)
        · exact hc.2 (hYx1 w h.1)
      · exact hw2 (List.mem_singleton.mp h)
  refine three_common (a := x 1) (b := x 2) (c := f) hInF6 hC₁ hC₁len hD ?_
    hx2nex1.symm hx1f hfadj.ne hx1C₁ hx2C₁ hfC₁ List.mem_cons_self ?_ ?_
  · simp only [holeLength, List.length_cons, List.length_append]; omega
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hfR)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices,
such that `x₂` is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected. Let
`f₁ ≠ f` be the only neighbour of `x₁` in `A`, let `Q` be a path from `f` to `f₁` inside `A`, and
suppose `z-x₂-Q-x₁-z` is a hole. Suppose also `x₂` has no neighbour in the interior of `P`. Then `y`
is adjacent to no vertex of `Q` other than possibly its last vertex `f₁`. -/
theorem not_adj_hub_vertex_hole_path [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    (f : V) (hfA : f ∈ A) (hfC : f ∉ P)
    (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    (f₁ : V) (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁)
    (hff₁ : f ≠ f₁)
    (Q : List V) (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1]))) :
    ∀ (i : ℕ) (hi : i + 1 < Q.length), ¬ G.Adj y (Q[i]'(by omega)) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hInF6, _⟩ := hG
  have ⟨hInF5, _⟩ := hInF6
  have ⟨_, hYanti, hYx0, hYx1, _, _⟩ := hHyp
  have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := hA.1
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hx1A : x 1 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 1 (by omega))
  have hzAmem : z ∉ A := z_notMem_of_subset_A1 hws hAsub
  have hYA : ∀ w ∈ Y, w ∉ A := fun _ hw => hub_notMem_of_subset_A1 hHyp hAsub hw
  obtain ⟨_, hx2x1⟩ := not_adj_third_term_first_two G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
    hY0 A hA hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq
  obtain ⟨hznotY0, hx2Y0, hx2ny⟩ := third_term_complete_of_hole G hG z A₀ hframe x hws Y hHyp ih y
    hyY hyz hY0 A hA hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq
    f₁ hf₁A hf₁adj hf₁uniq hff₁ Q hQ hQA hC₁
  have hY0ne : (Y \ {y}).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    exact hznotY0 fun w hw => absurd (hc ▸ hw) (Set.notMem_empty w)
  have hY0anti : AnticonnectedSet G (Y \ {y}) :=
    hY0.resolve_left (Set.nonempty_iff_ne_empty.mp hY0ne)
  have hzNon : ∃ w ∈ Y \ {y}, ¬ G.Adj z w := by
    by_contra hc
    refine hznotY0 (fun w hw => ?_)
    by_contra hadj
    exact hc ⟨w, hw, hadj⟩
  have hyNon : ∃ w ∈ Y \ {y}, ¬ G.Adj y w := by
    obtain ⟨w, hw⟩ := hY0ne
    obtain ⟨v, hvY, hvy, hnadj⟩ :=
      exists_nonneighbour_of_anticonnected' hYanti hyY hw.1 (fun h => hw.2 h)
    exact ⟨v, ⟨hvY, by simpa using hvy⟩, hnadj⟩
  intro i0 hi0 hadj0
  have hfy : G.Adj y f := adj_y_f_of_exists_neighbour hInF5 hws hHyp hAsub hfadj hfuniq hf₁uniq
    hx2x1 hQ hQA hyY hyz hY0anti hzNon hyNon hx2Y0 hx2ny hi0 hadj0
  have hfY0mem : f ∉ Y \ {y} := fun h => hYA f h.1 hfA
  have hx1f : x 1 ≠ f := fun h => hx1A (h ▸ hfA)
  have hx1nadjf : ¬ G.Adj (x 1) f := fun h => hff₁ (hf₁uniq f hfA h)
  have hzf : z ≠ f := fun h => hzAmem (h ▸ hfA)
  have hznadjf : ¬ G.Adj z f := wheelSystemA_no_z _ (hAsub hfA)
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQ0f : Q[0]'hQpos = f := getElem_zero_of_head? hQ.2.1 hQpos
  have hQlastf₁ : Q[Q.length - 1]'(by omega) = f₁ :=
    getElem_last_of_getLast? hQ.2.2 hQpos
  have hQlen2 : 2 ≤ Q.length := by
    by_contra hc
    refine hff₁ ?_
    rw [← hQ0f, ← hQlastf₁]
    exact getElem_congr_idx Q hQpos (by omega) (by omega)
  have hC₁len : 4 < holeLength (z :: x 2 :: (Q ++ [x 1])) := by
    simp only [holeLength, List.length_cons, List.length_append]; omega
  have hfC₁ : f ∈ z :: x 2 :: (Q ++ [x 1]) := by
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
    rw [← hQ0f]; exact List.getElem_mem hQpos
  have hx2C₁ : x 2 ∈ z :: x 2 :: (Q ++ [x 1]) := List.mem_cons_of_mem _ List.mem_cons_self
  have hx1C₁ : x 1 ∈ z :: x 2 :: (Q ++ [x 1]) :=
    List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hzC₁ : z ∈ z :: x 2 :: (Q ++ [x 1]) := List.mem_cons_self
  by_cases hfY0 : VertexComplete G f (Y \ {y})
  · exact false_of_adj_y_f_complete hInF6 hws hHyp hfadj hx1f hx1nadjf hzf hznadjf hx2x1
      hC₁ hC₁len hzC₁ hx2C₁ hx1C₁ hyY hyz hfy hY0anti hzNon hyNon hx2Y0 hx2ny hfY0mem hfY0
  · exact false_of_adj_y_f_not_complete hInF6 hws hHyp hfadj hx1f hx1nadjf hx2x1
      hC₁ hC₁len hfC₁ hx2C₁ hx1C₁ hyY hfy hY0anti hyNon hx2Y0 hx2ny hfY0mem hfY0

end PaperLib.PerfectGraph
