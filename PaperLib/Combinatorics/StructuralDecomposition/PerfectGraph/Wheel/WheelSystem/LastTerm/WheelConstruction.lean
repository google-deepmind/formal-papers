/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.AttachingPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.RunParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.CompletePrefix
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.ReturnPaths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.WheelFromPath.CompleteEndsWheel
import Mathlib.Tactic.TypeStar

/-!
# Building the wheel

Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. This file finishes the proof of the last-term theorem. From an attaching
path that meets the hub and its extension, it locates complete vertices on the path and applies the
result on paths with complete ends to get a wheel with hub `Y`.

## Main results

* `hasWheelWithHub_of_isExtendedPath`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The return path `x t :: (p.drop J).take (k - J)` has an odd number of `Y`-complete edges when
`k - J` is odd and `x t` has no later neighbour before `k`. -/
private theorem odd_completeEdgeCount_return_path [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    {k J : ℕ} (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hkcY : VertexComplete G p[k - 1] Y) (hJk : J + 2 ≤ k) (hJp : J < p.length)
    (hJadj : G.Adj (x t) p[J])
    (hJmax : ∀ l (hl : l < p.length), J < l → l < k → ¬ G.Adj (x t) p[l])
    (hJodd : Odd (k - J)) :
    Odd (completeEdgeCount G Y (x t :: (p.drop J).take (k - 1 - J + 1))
      ((x t :: (p.drop J).take (k - 1 - J + 1)).length - 1)) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, _, _, _⟩ := h
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hGF
  have ⟨hws, _, hAY, _, hzY, hxY, _⟩ := hhub
  have hxtY : VertexComplete G (x t) Y := hxY t (by omega)
  have hppath : IsPathList G p := by
    have := isPathList_drop hp.1 (k := 1) (by simp only [List.length_cons]; omega)
    simpa using this
  have ⟨_, _, hpAboth, _⟩ := hp
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hk1p : k - 1 < p.length := by omega
  set D : List V := (p.drop J).take (k - 1 - J + 1) with hDdef
  have hDlen : D.length = k - J := by
    rw [hDdef, length_slice p (by omega) hk1p]; omega
  have hDpath : IsPathFrom G D p[J] p[k - 1] := isPathFrom_slice hppath (by omega) hk1p
  have hDmem : ∀ w ∈ D, ∃ (l : ℕ) (hl : l < p.length), J ≤ l ∧ l ≤ k - 1 ∧ p[l] = w :=
    fun w hw => (mem_slice_iff p (by omega) hk1p).mp hw
  have hxtnotp : x t ∉ p := fun hm =>
    x_notMem_wheelSystemA hws (j := t) (by omega) (hpA _ hm)
  have hxtnotD : x t ∉ D := fun hm => by
    obtain ⟨l, hl, -, -, he⟩ := hDmem _ hm
    exact hxtnotp (he ▸ List.getElem_mem hl)
  have hDother : ∀ w ∈ D, w ≠ p[J] → ¬ G.Adj (x t) w := by
    intro w hw hne
    obtain ⟨l, hl, h1, h2, rfl⟩ := hDmem _ hw
    have hlJ : l ≠ J := fun he => hne (getElem_congr_idx p hl hJp he)
    exact hJmax l hl (by omega) (by omega)
  set Q : List V := x t :: D with hQdef
  have hQpath : IsPathFrom G Q (x t) p[k - 1] := isPathFrom_cons hDpath hJadj hxtnotD hDother
  have hQlen : Q.length = k - J + 1 := by simp only [hQdef, List.length_cons, hDlen]
  have hQodd : Odd (pathLength Q) := by
    simpa only [pathLength, hQlen, Nat.add_sub_cancel] using hJodd
  have hQnotY : ∀ w ∈ Q, w ∉ Y := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fun hm => G.irrefl (hxtY _ hm)
    · obtain ⟨l, hl, -, -, rfl⟩ := hDmem _ hw
      exact fun hm => not_mem_wheelSystemA_of_mem_hub hxY (j := t) (by omega)
        hm (hpA _ (List.getElem_mem hl))
  have hedgeQ : ∃ u ∈ Q, ∃ v ∈ Q, EdgeComplete G Y u v := by
    by_contra hno
    obtain ⟨w, hwint, hzw⟩ := exists_interior_adj_of_vertexComplete G hBerge Y hAY Q
      (x t) p[k - 1] hQpath hQnotY hQodd hxtY hkcY hno z hzY
    have hd := (mem_interior_iff_of_pathFrom hQpath).mp hwint
    rcases List.mem_cons.mp hd.1 with he | hw
    · exact hd.2.1 he
    · obtain ⟨l, hl, -, -, rfl⟩ := hDmem _ hw
      exact wheelSystemA_no_nbr (hpA _ (List.getElem_mem hl)) hzw
  have hQ0 : Q[0]'(by omega) = x t := rfl
  have hQlast : Q[Q.length - 1]'(by omega) = p[k - 1] :=
    getElem_last_of_getLast? hQpath.2.2 (by omega)
  have hxtnadj : ¬ G.Adj (x t) p[k - 1] := by
    have hh := path_ends_not_adj hQpath.1 (by omega)
    rwa [hQ0, hQlast] at hh
  have hQcount :
      Odd {e : Sym2 V | ∃ u ∈ Q, ∃ v ∈ Q, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard := by
    rcases (completeEdge_parity G hBerge Y hAY Q hQnotY).1 Q (x t) p[k - 1]
        (Or.inl ⟨hQpath.1, List.infix_refl Q⟩) hQpath hxtY hkcY with hpar | honly
    · rw [Nat.odd_iff, hpar, ← Nat.odd_iff]
      exact hQodd
    · exfalso
      obtain ⟨u, hu, v, hv, hE⟩ := hedgeQ
      have hu' := honly u hu hE.2.1
      have hv' := honly v hv hE.2.2
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact hE.1.ne rfl
      · exact hxtnadj hE.1
      · exact hxtnadj hE.1.symm
      · exact hE.1.ne rfl
  rwa [ncard_completeEdges_eq_completeEdgeCount hQpath.1] at hQcount

omit [DecidableEq V] [Fintype V] in
/-- An even wheel path with `Y`-complete ends has an even number of `Y`-complete edges. -/
private theorem even_runEdges_wheelPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V} {k : ℕ}
    (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hkcY : VertexComplete G p[k - 1] Y) :
    Even (runEdges (IsCompleteAt G Y (z :: x (t + 1) :: p.take k)) (k + 1)) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, _, hhub, _, _, _⟩ := h
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hGF
  have ⟨_, _, hAY, _, hzY, _, _⟩ := hhub
  set P : List V := z :: x (t + 1) :: p.take k with hPdef
  have hPlen : P.length = k + 2 := by
    simp only [hPdef, List.length_cons, List.length_take]; omega
  have hP0 : P[0]'(by omega) = z := rfl
  have hnotY : ∀ w ∈ P, w ∉ Y := fun w hw => (hP.outside w hw).2
  have hPlast : P[P.length - 1]'(by omega) = p[k - 1] :=
    getElem_last_of_getLast? hP.path.2.2 (by omega)
  have hlen4 : 4 ≤ pathLength P := hP.length
  have hzp : ¬ G.Adj z p[k - 1] := by
    have hh := path_ends_not_adj hP.path.1 (by simp only [pathLength] at hlen4; omega)
    rwa [hP0, hPlast] at hh
  have hyEven : Even {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard := by
    rcases (completeEdge_parity G hBerge Y hAY P hnotY).1 P z p[k - 1]
        (Or.inl ⟨hP.path.1, List.infix_refl P⟩) hP.path hzY hkcY with hpar | honly
    · rw [Nat.even_iff, hpar, ← Nat.even_iff]
      exact hkeven
    · have hempty : {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v} = ∅ := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, hu, v, hv, rfl, hE⟩
        rcases honly u hu hE.2.1 with rfl | rfl <;> rcases honly v hv hE.2.2 with rfl | rfl
        · exact hE.1.ne rfl
        · exact hzp hE.1
        · exact hzp hE.1.symm
        · exact hE.1.ne rfl
      rw [hempty, Set.ncard_empty]
      exact Even.zero
  rwa [ncard_completeEdges_eq_completeEdgeCount hP.path.1, completeEdgeCount, hPlen,
    (by omega : k + 2 - 1 = k + 1)] at hyEven

omit [DecidableEq V] [Fintype V] in
/-- Comparing complete-edge parity on `P` and on the return path from `x t` yields an odd
`Y`-complete run on `P`. -/
private theorem parity_oddRun_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V} {k J : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hkcY : VertexComplete G p[k - 1] Y)
    (hJk : J + 2 ≤ k) (hJp : J < p.length) (hJadj : G.Adj (x t) p[J])
    (hJmax : ∀ l (hl : l < p.length), J < l → l < k → ¬ G.Adj (x t) p[l])
    (hJodd : Odd (k - J)) (hJnY : ¬ VertexComplete G p[J] Y) :
    OddRun G Y (z :: x (t + 1) :: p.take k) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, _, hhub, _, _, _⟩ := h
  have ⟨_, _, _, _, _, _, hxt1notY⟩ := hhub
  have hk1p : k - 1 < p.length := by omega
  set P : List V := z :: x (t + 1) :: p.take k with hPdef
  have hPlen : P.length = k + 2 := by
    simp only [hPdef, List.length_cons, List.length_take]; omega
  have hPget : ∀ (i : ℕ) (hi : i < k) (hi2 : i + 2 < P.length),
      P[i + 2]'hi2 = p[i]'(by omega) := fun _ _ _ => by
    simp only [hPdef, List.getElem_cons_succ, List.getElem_take]
  have hP1 : P[1]'(by omega) = x (t + 1) := rfl
  set f : ℕ → Prop := IsCompleteAt G Y P with hfdef
  have hfget : ∀ (i : ℕ) (hi : i < P.length), (f i ↔ VertexComplete G (P[i]'hi) Y) :=
    fun i hi => isCompleteAt_iff_getElem hi
  have hf1 : ¬ f 1 := by
    rw [hfget 1 (by omega), hP1]
    exact hxt1notY
  have hfJ : ¬ f (J + 2) := by
    rw [hfget (J + 2) (by omega), hPget J (by omega) (by omega)]
    exact hJnY
  have hyEven : Even (runEdges f (k + 1)) :=
    even_runEdges_wheelPath h hk3 hkm hP hkeven hkcY
  set D : List V := (p.drop J).take (k - 1 - J + 1) with hDdef
  have hDlen : D.length = k - J := by
    rw [hDdef, length_slice p (by omega) hk1p]; omega
  set Q : List V := x t :: D with hQdef
  have hQlen : Q.length = k - J + 1 := by simp only [hQdef, List.length_cons, hDlen]
  have hQcount : Odd (runEdges (IsCompleteAt G Y Q) (k - J)) := by
    have hodd := odd_completeEdgeCount_return_path h hp hk3 hkm hkcY hJk hJp hJadj hJmax hJodd
    rwa [completeEdgeCount, hQlen, Nat.add_sub_cancel] at hodd
  -- Hence an odd number of edges of the prefix up to `p[J]` are `Y`-complete.
  set g : ℕ → Prop := IsCompleteAt G Y Q with hgdef
  have hQget : ∀ (i : ℕ) (hi1 : i + 1 < Q.length),
      Q[i + 1]'hi1 = p[J + i]'(by simp only [hQlen] at hi1; omega) := by
    intro i hi1
    simp only [hQdef, List.getElem_cons_succ, hDdef]
    exact getElem_slice' p (by rw [length_slice p (by omega) hk1p]; omega) (by omega) rfl
  have hgiff : ∀ (i : ℕ), 1 ≤ i → i ≤ k - J → (g i ↔ f (i + (J + 1))) := by
    intro i h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hiQ : m + 1 < Q.length := by rw [hQlen]; omega
    have hiP : m + 1 + (J + 1) < P.length := by rw [hPlen]; omega
    rw [hgdef, isCompleteAt_iff_getElem hiQ, hfget _ hiP]
    have e1 : Q[m + 1]'hiQ = p[J + m]'(by omega) := hQget m hiQ
    have e2 : P[m + 1 + (J + 1)]'hiP = p[J + m]'(by omega) := by
      rw [getElem_congr_idx P hiP (by rw [hPlen]; omega : J + m + 2 < P.length) (by omega)]
      exact hPget (J + m) (by omega) (by omega)
    rw [e1, e2]
  have hgn1 : ¬ g 1 := by
    rw [hgiff 1 le_rfl (by omega), (by omega : 1 + (J + 1) = J + 2)]
    exact hfJ
  have hIco : ((Finset.Ico (J + 2) (k + 1)).filter (fun i => f i ∧ f (i + 1))).card
      = ((Finset.Ico 1 (k - J)).filter (fun i => g i ∧ g (i + 1))).card := by
    have hfg : ∀ i, 1 ≤ i → i < k - J →
        ((f (i + (J + 1)) ∧ f (i + (J + 1) + 1)) ↔ (g i ∧ g (i + 1))) := by
      intro i h1 h2
      rw [hgiff i h1 (by omega), hgiff (i + 1) (by omega) (by omega),
        (by omega : i + 1 + (J + 1) = i + (J + 1) + 1)]
    have hsh := card_Ico_filter_shift f g 1 (k - J) (J + 1) hfg
    rwa [(by omega : 1 + (J + 1) = J + 2), (by omega : k - J + (J + 1) = k + 1)] at hsh
  have hsplitP := runEdges_split f (a := J + 2) (b := k + 1) (by omega)
  have hsplitQ := runEdges_split g (a := 1) (b := k - J) (by omega)
  have hg1 : runEdges g 1 = 0 := by
    rw [(rfl : (1 : ℕ) = 0 + 1), runEdges_succ, runEdges_zero,
      ite_eq_right (fun hc => hgn1 hc.2)]
  rw [hg1, hIco.symm, Nat.zero_add] at hsplitQ
  have hoddJ : Odd (runEdges f (J + 2)) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff, hsplitP] at hyEven
    rw [Nat.odd_iff, hsplitQ] at hQcount
    omega
  -- Thus the prefix contains a maximal `Y`-complete run of odd length.
  obtain ⟨l, r, hlr, hrn, hoddlr, hrun, hright, hleft⟩ :=
    exists_odd_run_of_odd_runEdges (f := f) hfJ hoddJ
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact absurd (hrun 1 (by omega) (by omega)) hf1
    · omega
  refine ⟨l, r, hl1, hlr, by rw [hPlen]; omega, hoddlr, ?_, ?_, ?_⟩
  · intro j hj h1 h2
    exact (hfget j hj).mp (hrun j h1 h2)
  · intro hc
    rcases hleft with he | hne
    · omega
    · exact hne ((hfget (l - 1) (by rw [hPlen]; omega)).mpr hc)
  · intro hc
    exact hright ((hfget (r + 1) (by rw [hPlen]; omega)).mpr hc)

omit [DecidableEq V] [Fintype V] in
/-- When the last neighbour `p[J]` of `x t` on `p.take k` is `Y`-complete, `z :: x t :: S` yields
a wheel path between `wheelSystemX x (t - 1)` and `Y`. -/
private theorem hasWheelPath_of_last_adj_complete [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    {k J : ℕ} (hp : IsAttachingPath G z A₀ x t p) (hkm : k ≤ p.length)
    (hJk : J + 2 ≤ k) (hJp : J < p.length) (hJY : VertexComplete G p[J] Y)
    (hR : IsPathFrom G (x t :: (p.drop J).take (k - 1 - J + 1)) (x t) p[k - 1])
    (huniqR : ∀ v ∈ x t :: (p.drop J).take (k - 1 - J + 1),
      VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[k - 1])
    (hlenR : 3 ≤ k - J) :
    HasWheelPath G (wheelSystemX x (t - 1)) Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, _, _, _⟩ := h
  have ⟨hws, hYne, hAY, _, hzY, hxY, _⟩ := hhub
  have hppath : IsPathList G p := by
    have := isPathList_drop hp.1 (k := 1) (by simp only [List.length_cons]; omega)
    simpa using this
  have ⟨_, _, hpAboth, _⟩ := hp
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hk1p : k - 1 < p.length := by omega
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.adj j (by omega)
  have hXY : G.IsCompleteBetween (wheelSystemX x (t - 1)) Y := by
    rintro w ⟨j, hj, rfl⟩ y hy
    exact hxY j (by omega) y hy
  have hznotY : z ∉ Y := fun hzy => G.irrefl (hzY z hzy)
  have hxtY : VertexComplete G (x t) Y := hxY t (by omega)
  have hxtnotY : x t ∉ Y := fun hm => G.irrefl (hxtY (x t) hm)
  set S : List V := (p.drop J).take (k - 1 - J + 1) with hS
  have hSpath : IsPathFrom G S p[J] p[k - 1] := isPathFrom_slice hppath (by omega) hk1p
  have hSlen : S.length = k - J := by
    rw [hS, length_slice p (i := J) (j := k - 1) (by omega) hk1p]; omega
  have hSmem : ∀ w ∈ S, ∃ (l : ℕ) (hl : l < p.length), J ≤ l ∧ l ≤ k - 1 ∧ p[l] = w :=
    fun w hw => (mem_slice_iff p (i := J) (j := k - 1) (by omega) hk1p).mp hw
  have hznot : z ∉ x t :: S := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact (hws.notMem_and_ne t (by omega)).2 he.symm
    · obtain ⟨l, hl, _, _, hlw⟩ := hSmem _ hm
      have hz : p[l] ∈ wheelSystemA G z A₀ x t := hpA p[l] (List.getElem_mem hl)
      rw [hlw] at hz
      exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) hz
  have hP2 : IsPathFrom G (z :: x t :: S) z p[k - 1] := by
    refine isPathFrom_cons hR (hws.adj t (by omega)) hznot ?_
    intro w hw hne
    rcases List.mem_cons.mp hw with he | hw
    · exact (hne he).elim
    · obtain ⟨l, hl, _, _, hlw⟩ := hSmem w hw
      rw [← hlw]
      exact wheelSystemA_no_nbr (hpA p[l] (List.getElem_mem hl))
  have hP2len : pathLength (z :: x t :: S) = k - J + 1 := by
    simp only [pathLength, List.length_cons, hSlen]; omega
  have htake3 : (z :: x t :: S).take 3 = [z, x t, p[J]] := by
    have h1 : S.take 1 = [p[J]] := by rw [List.take_one, hSpath.2.1]; rfl
    simp only [List.take_succ_cons, h1]
  refine ⟨z :: x t :: S, z, p[k - 1],
    Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY hvX hvY)),
    ⟨x 0, 0, by omega, rfl⟩, hYne, anticonnected_wheelSystemX hws (t - 1) (by omega),
    hAY, hXY, hP2.1, ?_, ?_, hP2.2.1, hP2.2.2, ?_, Or.inl ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨?_, hznotY⟩
      rintro ⟨j, hj, he⟩
      exact (hws.notMem_and_ne j (by omega)).2 he.symm
    · rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨?_, hxtnotY⟩
        rintro ⟨j, hj, he⟩
        have := hws.inj t (by omega) j (by omega) he
        omega
      · obtain ⟨l, hl, _, _, hlw⟩ := hSmem v hv
        have hvA : v ∈ wheelSystemA G z A₀ x t := by
          rw [← hlw]; exact hpA _ (List.getElem_mem hl)
        refine ⟨?_, fun hvY => not_mem_wheelSystemA_of_mem_hub hxY (j := t) (by omega) hvY hvA⟩
        rintro ⟨j, hj, he⟩
        exact x_notMem_wheelSystemA hws (j := j) (by omega) (he ▸ hvA)
  · rw [hP2len]; omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨fun _ => Or.inl rfl, fun _ => hzX⟩
    · rw [huniqR v hv]
      refine ⟨Or.inr, ?_⟩
      rintro (he | he)
      · exact absurd (he ▸ hv) hznot
      · exact he
  · intro v hv
    rw [htake3] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hzY
    · exact hxtY
    · exact hJY

omit [DecidableEq V] [Fintype V] in
/-- The last neighbour of `x t` in `p.take k` cannot be `p[k - 1]` because return paths have
length at least 3. -/
private theorem exists_last_adj_before_end {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {p : List V} {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hxtnotX : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1))) (hxtnotp : x t ∉ p)
    (hunique : ∀ l (hl : l < p.length), l < k →
      (VertexComplete G p[l] (wheelSystemX x (t - 1)) ↔ l = k - 1))
    (hnbr : ∃ v ∈ p.take k, G.Adj (x t) v)
    (hc5 : OddReturnPaths G z A₀ x t p) :
    ∃ (J : ℕ) (hJp : J < p.length), J + 2 ≤ k ∧ G.Adj (x t) p[J] ∧
      ∀ l (hl : l < p.length), J < l → l < k → ¬ G.Adj (x t) p[l] := by
  classical
  have hk1p : k - 1 < p.length := by omega
  obtain ⟨v0, hv0, hv0a⟩ := hnbr
  obtain ⟨l0, hl0, hl0v⟩ := List.mem_iff_getElem.mp hv0
  have hl0len : l0 < (p.take k).length := hl0
  simp only [List.length_take] at hl0len
  have hl0p : l0 < p.length := by omega
  have hl0adj : G.Adj (x t) p[l0] := by
    have hEq : p[l0]'hl0p = v0 := by rw [← hl0v, List.getElem_take]
    rwa [hEq]
  set Pr : ℕ → Prop := fun l => l < k ∧ ∃ hl : l < p.length, G.Adj (x t) p[l]
  have hl0P : Pr l0 := ⟨by omega, hl0p, hl0adj⟩
  set J := Nat.findGreatest Pr (k - 1)
  have hPJ : Pr J := Nat.findGreatest_spec (m := l0) (by omega) hl0P
  have hJmax0 : ∀ l, J < l → l ≤ k - 1 → ¬ Pr l := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  obtain ⟨hJk0, hJp, hJadj⟩ := hPJ
  have hJmax : ∀ l (hl : l < p.length), J < l → l < k → ¬ G.Adj (x t) p[l] :=
    fun l hl h1 h2 hcon => hJmax0 l h1 (by omega) ⟨h2, hl, hcon⟩
  have hJne : J + 2 ≤ k := by
    by_contra hcon
    have hJk1 : J = k - 1 := by omega
    have hpair : IsPathFrom G [x t, p[k - 1]] (x t) p[k - 1] := by
      refine ⟨isPathList_pair ?_, rfl, rfl⟩
      rw [← getElem_congr_idx p hJp hk1p hJk1]; exact hJadj
    have hu : ∀ v ∈ [x t, p[k - 1]],
        VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[k - 1] := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨fun hc => (hxtnotX hc).elim, fun he => (hxtnotp (he ▸ List.getElem_mem hk1p)).elim⟩
      · exact ⟨fun _ => rfl, fun _ => (hunique (k - 1) hk1p (by omega)).mpr rfl⟩
    have hins : ∀ v ∈ [x t, p[k - 1]], v ≠ x t →
        v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
      intro v hv hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inr (List.getElem_mem hk1p)
    have hlen := (hc5 [x t, p[k - 1]] p[k - 1] hpair hu hins).2
    norm_num [pathLength] at hlen
  exact ⟨J, hJp, hJne, hJadj, hJmax⟩

omit [DecidableEq V] [Fintype V] in
/-- A neighbour of `x t` in `p.take k` gives either a wheel path through `z, x t` or an odd
`Y`-complete run on `z :: x (t + 1) :: p.take k`. -/
private theorem endgame_segment_parity_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V} {k : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hkcY : VertexComplete G p[k - 1] Y)
    (hnbr : ∃ v ∈ p.take k, G.Adj (x t) v)
    (hc5 : OddReturnPaths G z A₀ x t p) :
    HasWheelPath G (wheelSystemX x (t - 1)) Y ∨
      OddRun G Y (z :: x (t + 1) :: p.take k) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hppath : IsPathList G p := by
    have := isPathList_drop hp.1 (k := 1) (by simp only [List.length_cons]; omega)
    simpa using this
  have hnd : p.Nodup := path_nodup hppath
  have ⟨_, _, hpAboth, _⟩ := hp
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hk1p : k - 1 < p.length := by omega
  have hxtnotX : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.not_vertexComplete t (by omega) (by omega)
  have hxtnotp : x t ∉ p := fun hm =>
    x_notMem_wheelSystemA hws (j := t) (by omega) (hpA _ hm)
  have hmemtake : ∀ l (hl : l < p.length), l < k → p[l] ∈ p.take k := by
    intro l hl hlk
    have hlt : l < (p.take k).length := by simp only [List.length_take]; omega
    have := List.getElem_mem hlt
    rwa [List.getElem_take] at this
  have hunique : ∀ l (hl : l < p.length), l < k →
      (VertexComplete G p[l] (wheelSystemX x (t - 1)) ↔ l = k - 1) := by
    intro l hl hlk
    have hmem : p[l] ∈ z :: x (t + 1) :: p.take k :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemtake l hl hlk))
    rw [hP.completeEnds p[l] hmem]
    constructor
    · rintro (he | he)
      · exfalso
        have hz : p[l] ∈ wheelSystemA G z A₀ x t := hpA p[l] (List.getElem_mem hl)
        rw [he] at hz
        exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) hz
      · exact hnd.getElem_inj_iff.mp he
    · intro he
      exact Or.inr (getElem_congr_idx p hl hk1p he)
  obtain ⟨J, hJp, hJne, hJadj, hJmax⟩ :=
    exists_last_adj_before_end hk3 hkm hxtnotX hxtnotp hunique hnbr hc5
  set S : List V := (p.drop J).take (k - 1 - J + 1) with hS
  have hSpath : IsPathFrom G S p[J] p[k - 1] := isPathFrom_slice hppath (by omega) hk1p
  have hSlen : S.length = k - J := by
    rw [hS, length_slice p (i := J) (j := k - 1) (by omega) hk1p]; omega
  have hSmem : ∀ w ∈ S, ∃ (l : ℕ) (hl : l < p.length), J ≤ l ∧ l ≤ k - 1 ∧ p[l] = w :=
    fun w hw => (mem_slice_iff p (i := J) (j := k - 1) (by omega) hk1p).mp hw
  have hxtnotS : x t ∉ S := fun hm => by
    obtain ⟨l, hl, _, _, hlw⟩ := hSmem _ hm
    exact hxtnotp (hlw ▸ List.getElem_mem hl)
  have hR : IsPathFrom G (x t :: S) (x t) p[k - 1] := by
    refine isPathFrom_cons hSpath hJadj hxtnotS ?_
    intro w hw hne
    obtain ⟨l, hl, hlJ, hlk, hlw⟩ := hSmem w hw
    have hlne : l ≠ J := fun hcon => hne (by rw [← hlw]; exact getElem_congr_idx p hl hJp hcon)
    rw [← hlw]
    exact hJmax l hl (by omega) (by omega)
  have hRlen : pathLength (x t :: S) = k - J := by
    simp only [pathLength, List.length_cons, hSlen]; omega
  have huniqR : ∀ v ∈ x t :: S,
      VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[k - 1] := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨fun hc => (hxtnotX hc).elim, fun he => (hxtnotp (he ▸ List.getElem_mem hk1p)).elim⟩
    · obtain ⟨l, hl, hlJ, hlk, hlw⟩ := hSmem v hv
      subst hlw
      rw [hunique l hl (by omega)]
      exact ⟨fun he => getElem_congr_idx p hl hk1p he, fun he => hnd.getElem_inj_iff.mp he⟩
  have hinR : ∀ v ∈ x t :: S, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
    intro v hv hne
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hne rfl).elim
    · obtain ⟨l, hl, _, _, hlw⟩ := hSmem v hv
      exact Or.inr (hlw ▸ List.getElem_mem hl)
  obtain ⟨hoddR, hlenR⟩ := hc5 (x t :: S) p[k - 1] hR huniqR hinR
  rw [hRlen] at hoddR hlenR
  by_cases hJY : VertexComplete G p[J] Y
  · exact Or.inl (hasWheelPath_of_last_adj_complete h hp hkm hJne hJp hJY hR huniqR hlenR)
  · exact Or.inr (parity_oddRun_gap h hp hk3 hkm hP hkeven hkcY hJne hJp hJadj hJmax hoddR hJY)

omit [DecidableEq V] [Fintype V] in
/-- An extended path witness supplies a common non-neighbour of `x (t + 1)` and `p[0]` below `t`. -/
private theorem hasCommonNonneighbour_of_isExtendedPath {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {p q : List V} {i s : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hext : IsExtendedPath G z A₀ x t p q i s) :
    HasCommonNonneighbour G x t p := by
  obtain ⟨hpref, _, _, _, hi2, hiq, hst, hsnone, _⟩ := id hext
  have hp0 : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hq0 : 0 < q.length := by omega
  have heq : q[0] = p[0] := by
    obtain ⟨r, hr⟩ := hpref
    exact (List.getElem_of_eq hr.symm hq0).trans (List.getElem_append_left hp0)
  have ht0 : 0 < ((x (t + 1) :: q).take i).length := by
    simp only [List.length_take, List.length_cons]; omega
  have ht1 : 1 < ((x (t + 1) :: q).take i).length := by
    simp only [List.length_take, List.length_cons]; omega
  refine ⟨s, hst, hsnone _ (by simpa using List.getElem_mem ht0), p[0], ?_, ?_⟩
  · simp only [List.head?_eq_getElem?, List.getElem?_eq_getElem hp0]
  · apply hsnone
    simpa only [List.getElem_take, List.getElem_cons_succ, List.getElem_cons_zero, heq]
      using List.getElem_mem ht1

omit [DecidableEq V] [Fintype V] in
/-- An extended path from an attaching path yields a wheel path between `wheelSystemX x (t - 1)`
and `Y`. -/
private theorem endgame_thm211_witness_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V}
    {i s : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hext : IsExtendedPath G z A₀ x t p q i s) :
    HasWheelPath G (wheelSystemX x (t - 1)) Y := by
  have := Fintype.ofFinite V
  classical
  have hc2 : HasCommonNonneighbour G x t p := hasCommonNonneighbour_of_isExtendedPath hp hext
  obtain ⟨q, i, s, hext, hsupport⟩ := exists_isExtendedPath_subset h hp hc2
  obtain ⟨hiodd, hic⟩ := odd_index_and_complete_of_isExtendedPath h hp hc3 hext
  have hc5 := oddReturnPaths_of_isAttachingPath h hp hc2
  rcases hasWheelPath_or_no_complete_prefix h hp hext hsupport hic hc5 with hw | ⟨him, hclean⟩
  · exact hw
  obtain ⟨hpref, _, _, _, hi2, hiq, _, _, _⟩ := id hext
  have ⟨hGF, hnops, hframe, ht, hhub, _, _, _⟩ := h
  have ⟨⟨hInF5, _⟩, _⟩ := hGF
  have ⟨hws, _, _, _, hzY, _, hxt1notY⟩ := hhub
  have ⟨_, _, hpA', hpLast⟩ := hp
  have hi3 : 3 ≤ i := by
    have := Nat.odd_iff.mp hiodd
    omega
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hlastC : VertexComplete G p[p.length - 1] (wheelSystemX x (t - 1)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (by omega)
      (wheelSystemA_no_nbr (hpA' _ (List.getElem_mem (by omega))).1)
      (hpA' _ (List.getElem_mem (by omega))).2
      ((hpLast (p.length - 1) (by omega)).mpr (by omega))
  have hex : ∃ j : ℕ, ∃ hj : j < p.length,
      VertexComplete G p[j] (wheelSystemX x (t - 1)) :=
    ⟨p.length - 1, by omega, hlastC⟩
  obtain ⟨hl, hlC⟩ := Nat.find_spec hex
  let l := Nat.find hex
  let k := l + 1
  have hkm : k ≤ p.length := by dsimp [k, l]; omega
  have hfirst : ∀ j (hj : j < p.length), j + 1 < k →
      ¬ VertexComplete G p[j] (wheelSystemX x (t - 1)) := by
    intro j hj hjk hc
    apply Nat.find_min hex (m := j) (by dsimp [k, l] at hjk; omega)
    exact ⟨hj, hc⟩
  have hget : ∀ j (hj : j < p.length) (hjq : j < q.length), q[j] = p[j] := by
    intro j hj hjq
    obtain ⟨r, hr⟩ := hpref
    exact (List.getElem_of_eq hr.symm hjq).trans (List.getElem_append_left hj)
  have hpclean : ∀ j (hj : j < p.length), j + 1 < i →
      ¬ VertexComplete G p[j] (wheelSystemX x (t - 1)) := by
    intro j hj hji
    apply hclean
    have hji' : j + 1 < ((x (t + 1) :: q).take i).length := by
      simp only [List.length_take, List.length_cons]; omega
    have hm := List.getElem_mem hji'
    simpa only [List.getElem_take, List.getElem_cons_succ, hget j hj (by omega)] using hm
  have hik : i ≤ k := by
    by_contra hn
    exact hpclean l hl (by dsimp [k] at hn; omega) hlC
  have hk3 : 3 ≤ k := by omega
  have hunc : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)) :=
    hclean _ (by
      have hp0 : 0 < ((x (t + 1) :: q).take i).length := by
        simp only [List.length_take, List.length_cons]; omega
      simpa using List.getElem_mem hp0)
  have hkc : VertexComplete G p[k - 1] (wheelSystemX x (t - 1)) := by
    simpa only [k, Nat.add_sub_cancel] using hlC
  have hP := wheelPathHypotheses_prefix h hp hk3 hkm hunc hkc hfirst
  have hkeven := hP.even hInF5
  have hother : ∃ v ∈ z :: x (t + 1) :: p.take k, v ≠ z ∧ VertexComplete G v Y := by
    have hip : i - 1 < p.length := by omega
    refine ⟨p[i - 1], List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_), ?_, ?_⟩
    · have hiTake : i - 1 < (p.take k).length := by simp only [List.length_take]; omega
      simpa using List.getElem_mem hiTake
    · intro he
      exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
        (he ▸ (hpA' _ (List.getElem_mem hip)).1)
    · obtain ⟨hi, hiY⟩ := hic
      rwa [hget (i - 1) hip hi] at hiY
  have hkcY := hP.last_complete hnops rfl hzY hxt1notY hother
  have hnbr := exists_adj_prefix_of_even h hp hext hik hk3 hkm hP hkeven hc5
  rcases endgame_segment_parity_gap h hp hk3 hkm hP hkeven hkcY hnbr hc5 with hw | hrun
  · exact hw
  · exact ⟨_, _, _, hP.disjoint, hP.nonemptyX, hP.nonemptyY, hP.antiX, hP.antiY,
      hP.completeXY, hP.path.1, hP.outside, hP.length, hP.path.2.1, hP.path.2.2,
      hP.completeEnds, Or.inr (alternatives_of_oddRun hrun)⟩

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Suppose every member of `Y`
has a neighbour in `A_{t−1} ∪ {x_{t+1}, p₁, …, p_m}`. Then for every extended path, there is a wheel
with hub `Y`. -/
theorem hasWheelWithHub_of_isExtendedPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ :
    Set V} {x : ℕ → V} {t : ℕ}
    (h : LastTermHypothesis G Y z A₀ x t) {p q : List V} {i s : ℕ} (hp : IsAttachingPath G z A₀
        x t p)
    (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hext : IsExtendedPath G z A₀ x t p q i s) :
    HasWheelWithHub G Y := by
  classical
  have := Fintype.ofFinite V
  have hG : InF7 G := h.1
  obtain ⟨P, p₁, pₙ, hXY, hXne, hYne, hXanti, hYanti, hcomplete,
    hP, hPXY, hlen, hhead, hlast, hXcomplete, halt⟩ :=
    endgame_thm211_witness_gap h hp hc3 hext
  exact exists_wheel_of_path_with_complete_ends G hG
    (wheelSystemX x (t - 1)) Y hXY hYne hXanti hYanti hcomplete
    P p₁ pₙ hP hPXY hlen hhead hlast hXcomplete halt

end PaperLib.PerfectGraph
