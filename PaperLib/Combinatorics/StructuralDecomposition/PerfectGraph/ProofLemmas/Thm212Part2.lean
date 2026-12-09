/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Pseudowheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.WheelSystemBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.TwoPathsHole
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Prelim
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203AntipathTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.KiteTailBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Claim3Tools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212EndgameTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.FirstTargetInducedPathInConnectedSet
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_10
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212RunParity
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212OnlyTwoComplete
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleArithmetic
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S17.Thm_17_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S21.Thm_21_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S15.Thm_15_7
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Claim5Antipath

/-!
Part 2 of the 6 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm212
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio.SPGT PaperLib.PerfectGraph.Types.TriangleCatching.SPGT
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The first paragraph of 21.2(3), p. 132.
PAPER: "Since `y` has no neighbour in `A_{t-1} ∪ {p₁,…,p_m}`, it follows
from the minimality of `F` that `y` has a unique neighbour in `F`, say `f` ...
So `R` has length 2, and therefore `x_{t+1}` is adjacent to `f`."
Only the common neighbour furnished by this paragraph is retained. -/
theorem claim3_common_neighbor_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p : List V} (hp : GoodPath G z A₀ x t p)
    (hc1 : NoOddLeapPath G z A₀ x t) {y : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a) :
    ∃ f ∈ wheelSystemA G z A₀ x t, G.Adj y f ∧ G.Adj (x (t + 1)) f := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hG.1.1.1.1
  -- `S = A_{t-1} ∪ {p₁,…,p_m}` is connected and lies in `A_t`.
  have hScon : ConnectedSet G
      (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) := by
    simpa using goodPath_suffix_connected h hp 0
  have hSAt : (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ⊆
      wheelSystemA G z A₀ x t := by
    rintro v (hv | hv)
    · exact WheelSystemBasics.wheelSystemA_mono (by omega) hv
    · exact (hp.2.2.1 v hv).1
  have hyAt : y ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1 (j := t) (by omega) hy
  have hyS : y ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) :=
    fun hm => hyAt (hSAt hm)
  have hynbrAt : ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj y a := by
    refine hyA y hy ?_
    intro a ha
    rcases ha with ha | ha
    · exact hyno a (Or.inl ha)
    · exact hyno a (Or.inr (Or.inl ha))
  have hp0 : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hAtS : (wheelSystemA G z A₀ x t ∩
      (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p})).Nonempty :=
    ⟨p[0], (hp.2.2.1 _ (List.getElem_mem hp0)).1, Or.inr (List.getElem_mem hp0)⟩
  obtain ⟨pt, hptAtS, P, hP, hPpos, hPAt, hPS⟩ :=
    FirstTargetInducedPathInConnectedSet.firstTargetInducedPathInConnectedSet G
      (wheelSystemA G z A₀ x t) (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) y
      (WheelSystemBasics.connectedSet_wheelSystemA hframe.1) hynbrAt hAtS hyS
  have hPlen2 : 2 ≤ P.length := by
    have := PathBasics.pathLength_eq P
    omega
  have hPnd : P.Nodup := PathBasics.path_nodup hP.1
  have hP0 : P[0]'(by omega) = y := PathBasics.getElem_zero_of_head? hP.2.1 (by omega)
  have hPlast : P[P.length - 1]'(by omega) = pt :=
    PathBasics.getElem_last_of_getLast? hP.2.2 (by omega)
  -- The vertices of `P` other than `y`, as the list `P.drop 1`.
  have hDpath : IsPathList G (P.drop 1) := PathBasics.isPathList_drop hP.1 (by omega)
  have hDidx : ∀ w ∈ P.drop 1, ∃ (j : ℕ) (hj : j + 1 < P.length), P[j + 1]'hj = w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hj
    exact ⟨j, by omega, by simp only [List.getElem_drop]; ring_nf⟩
  have hDne : ∀ w ∈ P.drop 1, w ≠ y := by
    intro w hw he
    obtain ⟨j, hj, rfl⟩ := hDidx w hw
    have := hPnd.getElem_inj_iff.mp (he.trans hP0.symm)
    omega
  have hDAt : ∀ w ∈ P.drop 1, w ∈ wheelSystemA G z A₀ x t :=
    fun w hw => hPAt w (List.mem_of_mem_drop hw) (hDne w hw)
  have hptD : pt ∈ P.drop 1 := by
    have : P.drop 1 ≠ [] := by
      intro he
      have := congrArg List.length he
      simp only [List.length_drop, List.length_nil] at this
      omega
    have hidx : P.length - 2 < (P.drop 1).length := by
      simp only [List.length_drop]; omega
    have he : (P.drop 1)[P.length - 2]'hidx = pt := by
      simp only [List.getElem_drop]
      rw [← hPlast]
      exact hPnd.getElem_inj_iff.mpr (by omega)
    exact he ▸ List.getElem_mem hidx
  have hfD : P[1]'(by omega) ∈ P.drop 1 := by
    have hidx : 0 < (P.drop 1).length := by simp only [List.length_drop]; omega
    have he : (P.drop 1)[0]'hidx = P[1]'(by omega) := by
      simp only [List.getElem_drop]
    exact he ▸ List.getElem_mem hidx
  have hyf : G.Adj y (P[1]'(by omega)) := by
    have := PathBasics.path_adj_succ hP.1 (i := 0) (by omega)
    simpa only [hP0] using this
  have hDuniq : ∀ w ∈ P.drop 1, G.Adj y w → w = P[1]'(by omega) := by
    intro w hw hadj
    obtain ⟨j, hj, rfl⟩ := hDidx w hw
    rw [← hP0] at hadj
    have := (PathBasics.path_adj_iff hP.1 (show 0 < P.length by omega) hj).mp hadj
    have hj0 : j = 0 := by omega
    exact hPnd.getElem_inj_iff.mpr (by omega)
  -- The connected set `F` of the printed proof.
  have hFcon : ConnectedSet G
      ((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪ {w : V | w ∈ P.drop 1}) :=
    ConnectedSetUnionAttach.connectedSet_union hScon
      (InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hDpath)
      (Or.inl ⟨pt, (hPS pt (List.mem_of_mem_drop hptD)).mpr rfl, hptD⟩)
  have hFAt : ((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
      {w : V | w ∈ P.drop 1}) ⊆ wheelSystemA G z A₀ x t := by
    rintro v (hv | hv)
    · exact hSAt hv
    · exact hDAt v hv
  have hyF : y ∉ ((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
      {w : V | w ∈ P.drop 1}) := fun hm => hyAt (hFAt hm)
  have hfF : (P[1]'(by omega)) ∈ ((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
      {w : V | w ∈ P.drop 1}) := Or.inr hfD
  -- The unique neighbour of `y` in `F`.
  have hFuniq : ∀ w ∈ ((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
      {w : V | w ∈ P.drop 1}), G.Adj y w → w = P[1]'(by omega) := by
    rintro w (hw | hw) hadj
    · rcases hw with hw | hw
      · exact absurd hadj (hyno w (Or.inl hw))
      · exact absurd hadj (hyno w (Or.inr (Or.inr hw)))
    · exact hDuniq w hw hadj
  have hxt1At : x (t + 1) ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
  have hxt1F : x (t + 1) ∉ ((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
      {w : V | w ∈ P.drop 1}) := fun hm => hxt1At (hFAt hm)
  have hxt1p0 : G.Adj (x (t + 1)) (p[0]'hp0) := by
    have := PathBasics.path_adj_succ hp.1 (i := 0) (by simp; omega)
    simpa using this
  have hxt1nbr : ∃ w ∈ ((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
      {w : V | w ∈ P.drop 1}), G.Adj (x (t + 1)) w :=
    ⟨p[0], Or.inl (Or.inr (List.getElem_mem hp0)), hxt1p0⟩
  obtain ⟨R, hR, hRint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hFcon hyF hxt1F ⟨_, hfF, hyf⟩ hxt1nbr
  have hzy : G.Adj z y := hhub.2.2.2.2.1 y hy
  have hyXt : VertexComplete G y (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩
    exact (hhub.2.2.2.2.2.1 j (by omega) y hy).symm
  have hxt1notXt : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x t) := by
    have hh := hws.2.2.2.2.2.1 (t + 1) (by omega) le_rfl
    simpa only [Nat.add_sub_cancel] using hh
  have hyne : y ≠ x (t + 1) := fun he => hxt1notXt (he ▸ hyXt)
  have hynadjx : ¬ G.Adj y (x (t + 1)) := hyno _ (Or.inr (Or.inl rfl))
  have hR3 : 3 ≤ R.length :=
    MinimalConnectedIsPath.three_le_length_of_not_adj hR hyne hynadjx
  have hzxt1 : G.Adj z (x (t + 1)) := hws.2.2.2.2.2.2 (t + 1) le_rfl
  have hzint : ∀ w ∈ SPGT.interior R, ¬ G.Adj z w := by
    intro w hw
    exact WheelSystemBasics.wheelSystemA_no_nbr (hFAt (hRint w hw))
  have hzR : z ∉ R := by
    intro hz
    by_cases hzy' : z = y
    · exact (hhub.2.2.2.1 y hy).2 hzy'.symm
    by_cases hzx' : z = x (t + 1)
    · exact (hws.2.2.1 (t + 1) le_rfl).2 hzx'.symm
    exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
      (hFAt (hRint z ((PathBasics.mem_interior_iff_of_pathFrom hR).mpr ⟨hz, hzy', hzx'⟩)))
  have hRlen2 : 2 ≤ pathLength R := by
    have := PathBasics.pathLength_eq R
    omega
  have hC : IsHoleList G (z :: R) :=
    PrismBasics.isHoleList_of_path_add_vertex hR hRlen2 hzy hzxt1 hzR hzint
  have hCeven : Even (pathLength R + 2) := by
    have hh := hBerge.1 _ hC
    rwa [PrismBasics.holeLength_cons z (PathBasics.path_ne_nil hR.1)] at hh
  have hReven : Even (pathLength R) := by
    obtain ⟨d, hd⟩ := hCeven
    exact ⟨d - 1, by omega⟩
  have hRnd : R.Nodup := PathBasics.path_nodup hR.1
  have hR0 : R[0]'(by omega) = y := PathBasics.getElem_zero_of_head? hR.2.1 (by omega)
  have hRlast : R[R.length - 1]'(by omega) = x (t + 1) :=
    PathBasics.getElem_last_of_getLast? hR.2.2 (by omega)
  rcases (show pathLength R = 2 ∨ 4 ≤ pathLength R by
      obtain ⟨d, hd⟩ := hReven; omega) with hR2 | hR4
  · -- *"So `R` has length 2, and therefore `x_{t+1}` is adjacent to `f`."*
    have hRlen3 : R.length = 3 := by
      have := PathBasics.pathLength_eq R
      omega
    have h1lt : 1 < R.length := by omega
    have hyR1 : G.Adj y (R[1]'h1lt) := by
      have hh := PathBasics.path_adj_succ hR.1 (i := 0) (by omega)
      simpa only [hR0] using hh
    have hR1x : G.Adj (R[1]'h1lt) (x (t + 1)) := by
      have hh := PathBasics.path_adj_succ hR.1 (i := 1) (by omega)
      have he : R[1 + 1]'(by omega) = x (t + 1) := by
        rw [← hRlast]; exact hRnd.getElem_inj_iff.mpr (by omega)
      simpa only [he] using hh
    have hR1int : (R[1]'h1lt) ∈ SPGT.interior R := by
      refine (PathBasics.mem_interior_iff_of_pathFrom hR).mpr
        ⟨List.getElem_mem h1lt, ?_, ?_⟩
      · rw [← hR0]; exact fun he => by simpa using hRnd.getElem_inj_iff.mp he
      · rw [← hRlast]; exact fun he => by
          have := hRnd.getElem_inj_iff.mp he; omega
    exact ⟨R[1]'h1lt, hFAt (hRint _ hR1int), hyR1, hR1x.symm⟩
  · -- *"Suppose it has length ≥ 4."*  We derive a contradiction.
    exfalso
    have hR5 : 5 ≤ R.length := by
      have := PathBasics.pathLength_eq R
      omega
    have h1lt : 1 < R.length := by omega
    -- the second vertex `f` of `R` is the unique neighbour of `y` in `F`
    have hyR1 : G.Adj y (R[1]'h1lt) := by
      have hh := PathBasics.path_adj_succ hR.1 (i := 0) (by omega)
      simpa only [hR0] using hh
    have hR1int : (R[1]'h1lt) ∈ SPGT.interior R := by
      refine (PathBasics.mem_interior_iff_of_pathFrom hR).mpr
        ⟨List.getElem_mem h1lt, ?_, ?_⟩
      · rw [← hR0]; exact fun he => by simpa using hRnd.getElem_inj_iff.mp he
      · rw [← hRlast]; exact fun he => by
          have := hRnd.getElem_inj_iff.mp he; omega
    have hR1F := hRint _ hR1int
    have hR1x : ¬ G.Adj (x (t + 1)) (R[1]'h1lt) := by
      rw [← hRlast]
      intro hadj
      exact PathBasics.path_not_adj_of_gap hR.1 (i := 1) (j := R.length - 1)
        h1lt (by omega) (by omega) (by omega) hadj.symm
    -- the hole `C = z-y-r₁-⋯-x_{t+1}-z`
    have hcX : ∀ w ∈ (z :: R), w ∉ wheelSystemX x t := by
      rintro w hw ⟨j, hj, rfl⟩
      rcases List.mem_cons.mp hw with he | hw
      · exact (hws.2.2.1 j (by omega)).2 he
      · by_cases hjy : x j = y
        · exact G.irrefl (hjy ▸ hyXt (x j) ⟨j, hj, rfl⟩)
        by_cases hjx : x j = x (t + 1)
        · have := hws.2.1 j (by omega) (t + 1) le_rfl hjx
          omega
        · exact Thm203Prelim.x_notMem_wheelSystemA hws (i := t) (by omega)
            (hFAt (hRint _ ((PathBasics.mem_interior_iff_of_pathFrom hR).mpr
              ⟨hw, hjy, hjx⟩)))
    have hzXt : VertexComplete G z (wheelSystemX x t) := by
      rintro w ⟨j, hj, rfl⟩
      exact hws.2.2.2.2.2.2 j (by omega)
    have honly : ∀ w ∈ (z :: R), VertexComplete G w (wheelSystemX x t) →
        w = z ∨ w = y := by
      intro w hw hwc
      rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      · by_cases hwy : w = y
        · exact Or.inr hwy
        by_cases hwx : w = x (t + 1)
        · exact absurd (hwx ▸ hwc) hxt1notXt
        · exact absurd hwc (WheelSystemBasics.wheelSystemA_no_complete
            (hFAt (hRint _ ((PathBasics.mem_interior_iff_of_pathFrom hR).mpr
              ⟨hw, hwy, hwx⟩))))
    have hholeLen : holeLength (z :: R) = pathLength R + 2 :=
      PrismBasics.holeLength_cons z (PathBasics.path_ne_nil hR.1)
    have h210 := _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_10 G hBerge
      (wheelSystemX x t) (Thm203Prelim.anticonnected_wheelSystemX hws t (by omega))
      (z :: R) hC hcX (by rw [hholeLen]; omega) z y (by simp)
      (List.mem_cons_of_mem _ (PathBasics.head_mem hR.2.1)) hzy hzXt hyXt honly
    rcases h210 with ⟨w0, hw0X, hhat⟩ | ⟨a, haX, b, hbX, hleap⟩
    · -- *"there exists `x ∈ X_t` with no neighbours in `C` except `y, z`"*
      obtain ⟨j0, hj0, rfl⟩ := hw0X
      have hnoC := hhat.2.2.2.2.2.2
      have hxj0z : G.Adj z (x j0) := hws.2.2.2.2.2.2 j0 (by omega)
      have hxj0y : G.Adj (x j0) y := hhat.2.2.2.2.2.1
      have hxj0At : x j0 ∉ wheelSystemA G z A₀ x t :=
        Thm203Prelim.x_notMem_wheelSystemA hws (i := t) (by omega)
      have hxj0ne : x j0 ≠ x (t + 1) := by
        intro he
        have := hws.2.1 j0 (by omega) (t + 1) le_rfl he
        omega
      have hR1mem : (R[1]'h1lt) ∈ (z :: R) := List.mem_cons_of_mem _ (List.getElem_mem h1lt)
      have hR1nez : (R[1]'h1lt) ≠ z := fun he => hzR (he ▸ List.getElem_mem h1lt)
      have hR1ney : (R[1]'h1lt) ≠ y := by
        rw [← hR0]; exact fun he => by simpa using hRnd.getElem_inj_iff.mp he
      have hxt1mem : x (t + 1) ∈ (z :: R) :=
        List.mem_cons_of_mem _ (PathBasics.getLast_mem hR.2.2)
      have hxt1nez : x (t + 1) ≠ z := (hws.2.2.1 (t + 1) le_rfl).2
      have hxt1ney : x (t + 1) ≠ y := fun he => hyne he.symm
      -- the catching set `F ∪ {x_{t+1}}` and the triangle `{x_{j₀}, y, z}`
      have hFxcon : ConnectedSet G
          (((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
            {w : V | w ∈ P.drop 1}) ∪ {x (t + 1)}) :=
        ConnectedSetUnionAttach.connectedSet_union_singleton hFcon hxt1nbr
      have hTtri : IsTriangle G ({x j0, y, z} : Set V) := by
        refine ⟨Set.ncard_eq_three.mpr ⟨x j0, y, z, hxj0y.ne, hxj0z.ne', hzy.ne', rfl⟩, ?_⟩
        intro u hu v hv huv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact hxj0y
        · exact hxj0z.symm
        · exact hxj0y.symm
        · exact (huv rfl).elim
        · exact hzy.symm
        · exact hxj0z
        · exact hzy
        · exact (huv rfl).elim
      have hFxT : ∀ v ∈ (((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
          {w : V | w ∈ P.drop 1}) ∪ {x (t + 1)}), v ∉ ({x j0, y, z} : Set V) := by
        rintro v (hv | hv) hvT <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvT
        · rcases hvT with rfl | rfl | rfl
          · exact hxj0At (hFAt hv)
          · exact hyF hv
          · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (hFAt hv)
        · rw [Set.mem_singleton_iff] at hv
          subst hv
          rcases hvT with he | he | he
          · exact hxj0ne he.symm
          · exact hxt1ney he
          · exact hxt1nez he
      have hcatch : Catches G
          (((wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪
            {w : V | w ∈ P.drop 1}) ∪ {x (t + 1)}) ({x j0, y, z} : Set V) := by
        refine ⟨hTtri, hFxcon, Set.disjoint_left.mpr hFxT, ?_⟩
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · obtain ⟨c, hc, hxc⟩ := Thm203Prelim.exists_nbr_wheelSystemA hframe hws
            (i := j0) (k := t - 1) (by omega) (by omega) (by omega)
          exact ⟨c, Or.inl (Or.inl (Or.inl hc)), hxc⟩
        · exact ⟨P[1], Or.inl hfF, hyf⟩
        · exact ⟨x (t + 1), Or.inr rfl, hzxt1⟩
      refine Thm212Claim3Tools.catch_obstruction hG hcatch
        (u := z) (v := y) (z := x (t + 1)) (by simp) (by simp) hzy.ne ?_ ?_ ?_
      · rintro w (hw | hw) hadj
        · exact absurd hadj (WheelSystemBasics.wheelSystemA_no_nbr (hFAt hw))
        · rw [Set.mem_singleton_iff] at hw; exact hw
      · rintro w (hw | hw) hadj hyw
        · have he := hFuniq w hw hyw
          have he2 : w = R[1]'h1lt := by
            have := hFuniq _ hR1F hyR1
            rw [he, this]
          exact hR1x (he2 ▸ hadj)
        · rw [Set.mem_singleton_iff] at hw
          subst hw
          exact G.irrefl hadj
      · intro w hw
        refine (Set.ncard_le_one (Set.toFinite _)).2 ?_
        rintro u ⟨hwu, huT⟩ v ⟨hwv, hvT⟩
        simp only [SimpleGraph.mem_neighborSet] at hwu hwv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huT hvT
        rcases hw with hw | hw
        · -- `w ∈ F`: not adjacent to `z`; adjacent to `y` only if `w = R[1]`,
          -- and then not adjacent to the hat.
          have hnz : ¬ G.Adj w z :=
            fun hc => WheelSystemBasics.wheelSystemA_no_nbr (hFAt hw) hc.symm
          have hkey : ¬ (G.Adj w y ∧ G.Adj w (x j0)) := by
            rintro ⟨h1, h2⟩
            have he : w = R[1]'h1lt := by
              have := hFuniq _ hR1F hyR1
              rw [hFuniq w hw h1.symm, this]
            exact hnoC _ hR1mem hR1nez hR1ney (he ▸ h2).symm
          rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
          · rfl
          · exact absurd ⟨hwv, hwu⟩ hkey
          · exact (hnz hwv).elim
          · exact absurd ⟨hwu, hwv⟩ hkey
          · rfl
          · exact (hnz hwv).elim
          · exact (hnz hwu).elim
          · exact (hnz hwu).elim
          · rfl
        · rw [Set.mem_singleton_iff] at hw
          subst hw
          have hny : ¬ G.Adj (x (t + 1)) y := fun hc => hynadjx hc.symm
          have hnh : ¬ G.Adj (x (t + 1)) (x j0) :=
            fun hc => hnoC _ hxt1mem hxt1nez hxt1ney hc.symm
          rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
          · rfl
          · exact (hnh hwu).elim
          · exact (hnh hwu).elim
          · exact (hnh hwv).elim
          · rfl
          · exact (hny hwu).elim
          · exact (hnh hwv).elim
          · exact (hny hwv).elim
          · rfl
    · -- *"By (1) there is no leap."*
      obtain ⟨M, hReq⟩ : ∃ M : List V, R = y :: M := by
        cases hRc : R with
        | nil => rw [hRc] at hR3; simp at hR3
        | cons c M =>
            refine ⟨M, ?_⟩
            have := hR.2.1
            rw [hRc] at this
            simp only [List.head?_cons, Option.some.injEq] at this
            rw [this]
      have hMlen : M.length = R.length - 1 := by rw [hReq]; simp
      have hMne : M ≠ [] := by
        intro he; rw [he] at hMlen; simp at hMlen; omega
      have hMpath : IsPathList G M := by
        have hh := PathBasics.isPathList_drop hR.1 (k := 1) (by omega)
        rw [hReq] at hh
        simpa using hh
      have hMlast : M.getLast? = some (x (t + 1)) := by
        have := hR.2.2
        rw [hReq, List.getLast?_cons_of_ne_nil hMne] at this
        exact this
      have hnd : (z :: y :: M).Nodup := by rw [← hReq]; exact hC.2.1
      have hcXeq : ∀ w ∈ (z :: y :: M), w ∉ wheelSystemX x t := by
        rw [← hReq]; exact hcX
      have haH : a ∉ (z :: y :: M) := fun hm => hcXeq a hm haX
      have hbH : b ∉ (z :: y :: M) := fun hm => hcXeq b hm hbX
      have haz : a ≠ z := by rintro rfl; exact haH (by simp)
      have hay : a ≠ y := by rintro rfl; exact haH (by simp)
      have hbz : b ≠ z := by rintro rfl; exact hbH (by simp)
      have hby : b ≠ y := by rintro rfl; exact hbH (by simp)
      have haM : a ∉ M := fun hm => haH (by simp [hm])
      have hbM : b ∉ M := fun hm => hbH (by simp [hm])
      have hMlen4 : 4 ≤ M.length := by omega
      have hCeq : (z :: R) = z :: y :: M := by rw [hReq]
      rcases hleap with hleap | hleap
      · obtain ⟨-, i, hhd, hlst, hpl, hplen2, hab, hnab, hAdjA, hAdjB⟩ := hleap
        rw [hCeq] at hhd hlst hpl hAdjA hAdjB
        have hrot : (z :: y :: M).rotate i = (z :: y :: M).rotate 1 :=
          rotate_index_eq hnd (j := 1) (by simp) hhd (by simp)
        rw [hrot] at hAdjA hAdjB
        have hProt : (z :: y :: M).rotate 1 = y :: (M ++ [z]) := by
          rw [List.rotate_cons_succ]; simp
        rw [hProt] at hAdjA hAdjB
        have hPlen : (y :: (M ++ [z])).length = M.length + 2 := by simp
        have hbridge : ∀ (c w : V), c ≠ z → c ≠ y →
            ((G.deleteEdges {s(z, y)}).Adj c w ↔ G.Adj c w) := by
          intro c w hcz hcy
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hcz h1
          · exact hcy h1
        have hPmid : ∀ (m : ℕ) (hm : m < M.length) (h2 : m + 1 < (y :: (M ++ [z])).length),
            (y :: (M ++ [z]))[m + 1]'h2 = M[m]'hm := by
          intro m hm h2
          simp only [List.getElem_cons_succ]
          exact List.getElem_append_left hm
        have hM0lt : (0 : ℕ) < M.length := by omega
        have hMklt : M.length - 1 < M.length := by omega
        have hAM : G.Adj a (M[0]'hM0lt) := by
          have hi1 : (0 : ℕ) + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
          have hq := (hAdjA (0 + 1) hi1).mpr (Or.inr (Or.inl rfl))
          rw [hPmid 0 hM0lt hi1] at hq
          exact (hbridge a _ haz hay).mp hq
        have hAother : ∀ w ∈ M, w ≠ (M[0]'hM0lt) → ¬ G.Adj a w := by
          intro w hw hw0 hcontra
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
          have hi1 : m + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
          have hq := (hAdjA (m + 1) hi1).mp
            (by rw [hPmid m hm hi1]; exact (hbridge a _ haz hay).mpr hcontra)
          rw [hPlen] at hq
          have hm0 : m = 0 := by omega
          exact hw0 (by subst hm0; rfl)
        have hBM : G.Adj b (M[M.length - 1]'hMklt) := by
          have hi1 : (M.length - 1) + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
          have hq := (hAdjB ((M.length - 1) + 1) hi1).mpr
            (Or.inr (Or.inl (by rw [hPlen]; omega)))
          rw [hPmid (M.length - 1) hMklt hi1] at hq
          exact (hbridge b _ hbz hby).mp hq
        have hBother : ∀ w ∈ M, w ≠ (M[M.length - 1]'hMklt) → ¬ G.Adj b w := by
          intro w hw hwk hcontra
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
          have hi1 : m + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
          have hq := (hAdjB (m + 1) hi1).mp
            (by rw [hPmid m hm hi1]; exact (hbridge b _ hbz hby).mpr hcontra)
          rw [hPlen] at hq
          have hmk : m = M.length - 1 := by omega
          exact hwk (by subst hmk; rfl)
        have hnab' : ¬ G.Adj a b := fun hq => hnab ((hbridge a b haz hay).mpr hq)
        have hMhead : M.head? = some (M[0]'hM0lt) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hM0lt]
        have hMlast' : M.getLast? = some (M[M.length - 1]'hMklt) := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hMklt]
        have hMfrom : IsPathFrom G M (M[0]'hM0lt) (M[M.length - 1]'hMklt) :=
          ⟨hMpath, hMhead, hMlast'⟩
        have hL : IsPathFrom G (a :: (M ++ [b])) a b :=
          PathAttach.isPathFrom_cons_concat hMfrom hAM hBM hnab' hab haM hbM hAother hBother
        -- reverse the path and feed it to claim (1)
        have hxt1eq : M[M.length - 1]'hMklt = x (t + 1) := by
          rw [hMlast'] at hMlast
          exact (Option.some.inj hMlast)
        have hLrev : IsPathFrom G (a :: (M ++ [b])).reverse b a :=
          PathBasics.isPathFrom_reverse hL
        have hrevshape : (a :: (M ++ [b])).reverse = b :: (M.reverse ++ [a]) := by
          simp
        have hMrev : M.reverse = x (t + 1) :: M.reverse.tail := by
          have : M.reverse.head? = some (x (t + 1)) := by
            rw [List.head?_reverse]; exact hMlast
          exact (List.cons_head?_tail this).symm
        obtain ⟨P0, hP0eq⟩ : ∃ P0 : List V,
            (a :: (M ++ [b])).reverse = b :: x (t + 1) :: P0 :=
          ⟨M.reverse.tail ++ [a], by rw [hrevshape, hMrev]; simp⟩
        obtain ⟨ja, hja, rfl⟩ := haX
        obtain ⟨jb, hjb, rfl⟩ := hbX
        rw [hP0eq] at hLrev
        have hlen0 : pathLength (x jb :: x (t + 1) :: P0) = M.length + 1 := by
          rw [← hP0eq, PathBasics.pathLength_reverse,
            PathAttach.pathLength_cons_append_singleton]
        have hMeven : Even M.length := by
          have : M.length = pathLength R := by
            rw [PathBasics.pathLength_eq]; omega
          rw [this]; exact hReven
        have hndrev : (x jb :: x (t + 1) :: P0).Nodup := by
          rw [← hP0eq]; exact List.nodup_reverse.mpr (PathBasics.path_nodup hL.1)
        refine hc1 ⟨jb, ja, P0, hjb, hja, hLrev, ?_, ?_, ?_⟩
        · rw [hlen0]; obtain ⟨d, hd⟩ := hMeven; exact ⟨d, by omega⟩
        · rw [hlen0]; omega
        · intro v hv hvne
          have hvL : v ∈ (x ja :: (M ++ [x jb])).reverse := by
            rw [hP0eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)
          have hvL' : v ∈ (x ja :: (M ++ [x jb])) := List.mem_reverse.mp hvL
          have hvb : v ≠ x jb := by
            intro he; exact (List.nodup_cons.mp hndrev).1 (he ▸
              List.mem_cons_of_mem _ hv)
          have hvx : v ≠ x (t + 1) := by
            intro he
            exact (List.nodup_cons.mp (List.nodup_cons.mp hndrev).2).1 (he ▸ hv)
          have hvM : v ∈ M := by
            rcases List.mem_cons.mp hvL' with he | hq
            · exact absurd he hvne
            · rcases List.mem_append.mp hq with hq | hq
              · exact hq
              · exact absurd (by simpa using hq) hvb
          have hvR : v ∈ R := by rw [hReq]; exact List.mem_cons_of_mem _ hvM
          have hvy : v ≠ y := by
            intro he
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (he ▸ hvM)
          exact hFAt (hRint v ((PathBasics.mem_interior_iff_of_pathFrom hR).mpr
            ⟨hvR, hvy, hvx⟩))
      · -- the impossible orientation
        obtain ⟨-, i, hhd, hlst, -⟩ := hleap
        rw [hCeq] at hhd hlst
        have hrot : (z :: y :: M).rotate i = (z :: y :: M).rotate 0 :=
          rotate_index_eq hnd (j := 0) (by simp) hhd (by simp)
        rw [hrot, List.rotate_zero] at hlst
        have hlenH : (z :: y :: M).length = M.length + 2 := by simp
        rw [List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (show (z :: y :: M).length - 1 <
            (z :: y :: M).length by omega)] at hlst
        have hy1 : (z :: y :: M)[1]'(by omega) = y := by simp
        have hidx := hnd.getElem_inj_iff.mp ((Option.some.inj hlst).trans hy1.symm)
        omega


omit [DecidableEq V] [Fintype V] in
/-- PAPER (21.2(3), p. 132): "it follows that `f` has no neighbours in
`A_{t-1}`", since otherwise `x_{t+1}-f` would be a better path. -/
theorem claim3_common_neighbor_avoids_prev [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p : List V}
    (hopt : (∃ q : List V, GoodPath G z A₀ x t q ∧ SpanY G z A₀ x t Y q) →
      SpanY G z A₀ x t Y p)
    {y f : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a)
    (hf : f ∈ wheelSystemA G z A₀ x t) (hyf : G.Adj y f)
    (huf : G.Adj (x (t + 1)) f) :
    VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  intro a ha hfa
  have hfnot : f ∉ wheelSystemA G z A₀ x (t - 1) :=
    fun hfA => h.2.2.2.2.2.1 f hfA huf
  have hg : GoodPath G z A₀ x t [f] := by
    refine ⟨PathBasics.isPathList_pair huf, by simp, ?_, ?_⟩
    · intro w hw
      have he : w = f := by simpa using hw
      simpa [he] using And.intro hf hfnot
    · intro k hk
      have he : k = 0 := by simpa using hk
      subst k
      simpa using (show ∃ b ∈ wheelSystemA G z A₀ x (t - 1), G.Adj f b from ⟨a, ha, hfa⟩)
  have hs : SpanY G z A₀ x t Y [f] :=
    spanY_of_exceptional_neighbor h hy
      (fun w hw => hyno w (hw.imp_right Or.inl))
      ⟨f, by simp, hyf⟩
  obtain ⟨b, hb, hyb⟩ := hopt ⟨[f], hg, hs⟩ y hy
  exact hyno b hb hyb

omit [Fintype V] [DecidableEq V] in
/-- A replacement `x_{t+1}-f-p_j-⋯-p_m`, with `j ≥ 2`, remains a good path
when `p_j` is the last neighbour of `f` on the old path. -/
theorem goodPath_prepend_suffix {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p : List V} (hp : GoodPath G z A₀ x t p) {f : V}
    (hf : f ∈ wheelSystemA G z A₀ x t) (hfp : f ∉ p)
    (huf : G.Adj (x (t + 1)) f)
    (hfA : VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p.length) (hfk : G.Adj f p[k])
    (hafter : ∀ j (hj : j < p.length), k < j → ¬ G.Adj f p[j]) :
    GoodPath G z A₀ x t (f :: p.drop k) := by
  have hP : IsPathList G (p.drop k) := by
    have hh := PathBasics.isPathList_drop hp.1 (k := k + 1) (by simp; omega)
    simpa using hh
  have hPfrom : IsPathFrom G (p.drop k) p[k] p[p.length - 1] := by
    refine ⟨hP, ?_, ?_⟩
    · simp only [List.head?_drop, List.getElem?_eq_getElem hk]
    · rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
  have hffrom : IsPathFrom G (f :: p.drop k) f p[p.length - 1] := by
    apply PathAttach.isPathFrom_cons hPfrom hfk (fun hm => hfp (List.mem_of_mem_drop hm))
    intro w hw hne
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hkj : k + j < p.length := by
      simp only [List.length_drop] at hj
      omega
    simp only [List.getElem_drop] at *
    apply hafter (k + j) hkj
    by_contra hn
    have he : j = 0 := by omega
    subst j
    exact hne rfl
  have huP : ∀ w ∈ p.drop k, ¬ G.Adj (x (t + 1)) w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hkj : k + j < p.length := by
      simp only [List.length_drop] at hj
      omega
    have hn := PathBasics.path_not_adj_of_gap hp.1
      (i := 0) (j := k + j + 1) (by simp) (by simp; omega) (by omega) (by omega)
    simpa only [List.getElem_drop, List.getElem_cons_zero, List.getElem_cons_succ] using hn
  have hufrom : IsPathFrom G (x (t + 1) :: f :: p.drop k) (x (t + 1)) p[p.length - 1] := by
    apply PathAttach.isPathFrom_cons hffrom huf
    · intro hm
      rcases List.mem_cons.mp hm with he | hm
      · exact huf.ne he
      · exact (List.nodup_cons.mp hp.1.2.1).1 (List.mem_of_mem_drop hm)
    · intro w hw hne
      rcases List.mem_cons.mp hw with he | hw
      · exact (hne he).elim
      · exact huP w hw
  refine ⟨hufrom.1, by simp, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with he | hw
    · subst w
      exact ⟨hf, fun hfprev => h.2.2.2.2.2.1 f hfprev huf⟩
    · exact hp.2.2.1 w (List.mem_of_mem_drop hw)
  · intro j hj
    cases j with
    | zero =>
        simp only [List.getElem_cons_zero, List.length_cons, List.length_drop]
        constructor
        · rintro ⟨a, ha, hadj⟩
          exact (hfA a ha hadj).elim
        · omega
    | succ j =>
        have hkj : k + j < p.length := by
          simp only [List.length_cons, List.length_drop] at hj
          omega
        simp only [List.getElem_cons_succ, List.getElem_drop,
          hp.2.2.2 (k + j) hkj, List.length_cons, List.length_drop]
        omega

omit [DecidableEq V] [Fintype V] in
/-- PAPER (21.2(3), p. 132): "`f` is nonadjacent to `p₂,…,p_m`, since
otherwise there would be a better choice of path using `f`." -/
theorem claim3_common_neighbor_avoids_tail [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p : List V} (hp : GoodPath G z A₀ x t p)
    (hopt : (∃ q : List V, GoodPath G z A₀ x t q ∧ SpanY G z A₀ x t Y q) →
      SpanY G z A₀ x t Y p)
    {y f : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a)
    (hf : f ∈ wheelSystemA G z A₀ x t) (hyf : G.Adj y f)
    (huf : G.Adj (x (t + 1)) f)
    (hfA : VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1))) :
    ∀ w ∈ p.tail, ¬ G.Adj f w := by
  have := Fintype.ofFinite V
  classical
  intro w hw hfw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hjp : j + 1 < p.length := by
    simp only [List.length_tail] at hj
    omega
  have hcontact : G.Adj f p[j + 1] := by simpa only [List.getElem_tail] using hfw
  let R : ℕ → Prop := fun k => ∃ hk : k < p.length, G.Adj f p[k]
  let k := Nat.findGreatest R (p.length - 1)
  have hRj : R (j + 1) := ⟨hjp, hcontact⟩
  have hjk : j + 1 ≤ k := Nat.le_findGreatest (by omega) hRj
  obtain ⟨hk, hfk⟩ : R k := Nat.findGreatest_spec (by omega : j + 1 ≤ p.length - 1) hRj
  have hafter : ∀ l (hl : l < p.length), k < l → ¬ G.Adj f p[l] := by
    intro l hl hkl hfl
    exact Nat.findGreatest_is_greatest (P := R) (n := p.length - 1) hkl
      (by omega) ⟨hl, hfl⟩
  have hg := goodPath_prepend_suffix h hp hf
    (fun hfp => hyno f (Or.inr (Or.inr hfp)) hyf) huf hfA (by omega) hk hfk hafter
  have hs : SpanY G z A₀ x t Y (f :: p.drop k) :=
    spanY_of_exceptional_neighbor h hy
      (fun w hw => hyno w (hw.imp_right Or.inl))
      ⟨f, by simp, hyf⟩
  obtain ⟨b, hb, hyb⟩ := hopt ⟨f :: p.drop k, hg, hs⟩ y hy
  exact hyno b hb hyb

omit [DecidableEq V] [Fintype V] in
/-- **The counterexample argument in Claim (3)** (printed pp. 132–133).

PAPER: *"For suppose some `y ∈ Y` has no such neighbour. ... Consequently,
`{z,y,x,p₂,…,p_m} ∪ A_{t−1}` catches the triangle `{x_{t+1},f,p₁}`. ... By 17.1,
`F'` contains a reflection of the triangle ... a contradiction.  This proves (3)."*

The conclusion is stated as the impossibility of the single counterexample `y`.  Thus this lemma
contains exactly the minimal-connected-set, antipath, and final reflection argument in that
quoted paragraph; the outer quantifier bookkeeping remains in `claim3`. -/
theorem claim3_counterexample_reflection_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p : List V} (hp : GoodPath G z A₀ x t p)
    (hopt : (∃ q : List V, GoodPath G z A₀ x t q ∧ SpanY G z A₀ x t Y q) →
      SpanY G z A₀ x t Y p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc2 : Claim2 G x t p)
    {y : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, _, hframe, ht, hhub, huA, _, _⟩ := id h
  have hws := hhub.1
  obtain ⟨s, hst, hsu, p₁, hp₁, hs₁⟩ := hc2
  obtain ⟨r, hpform⟩ : ∃ r, p = p₁ :: r := by
    cases p with
    | nil => simp at hp₁
    | cons a r =>
        exact ⟨r, by simpa using congrArg (fun v => v :: r) (Option.some.inj hp₁)⟩
  have hp₁mem : p₁ ∈ p := by simp [hpform]
  have hp₁At := (hp.2.2.1 p₁ hp₁mem).1
  have hp₁NotA := (hp.2.2.1 p₁ hp₁mem).2
  have hp₁NotTail : p₁ ∉ p.tail := by
    have hnd := (List.nodup_cons.mp hp.1.2.1).2
    simpa [hpform] using (List.nodup_cons.mp (show (p₁ :: r).Nodup by rwa [← hpform])).1
  have hu₁ : G.Adj (x (t + 1)) p₁ := by
    have hh := PathBasics.path_adj_succ hp.1 (i := 0) (by simp [hpform])
    simpa [hpform] using hh
  obtain ⟨f, hfAt, hyf, huf⟩ := claim3_common_neighbor_gap h hp hc1 hy hyno
  have hfA := claim3_common_neighbor_avoids_prev h hopt hy hyno hfAt hyf huf
  have hfTail := claim3_common_neighbor_avoids_tail h hp hopt hy hyno hfAt hyf huf hfA
  have hfNotP : f ∉ p := fun hm => hyno f (Or.inr (Or.inr hm)) hyf
  have hBAt : (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) ⊆
      wheelSystemA G z A₀ x t := by
    rintro w (hw | hw)
    · exact WheelSystemBasics.wheelSystemA_mono (by omega) hw
    · exact (hp.2.2.1 w hw).1
  have hzB : z ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun hm => Thm203Prelim.z_notMem_wheelSystemA hws (by omega) (hBAt hm)
  have hzAnti : VertexAnticomplete G z
      (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun w hw => WheelSystemBasics.wheelSystemA_no_nbr (hBAt hw)
  have hzU := hws.2.2.2.2.2.2 (t + 1) le_rfl
  have hzY := hhub.2.2.2.2.1 y hy
  have hzX : VertexComplete G z (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hyX : VertexComplete G y (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩
    exact (hhub.2.2.2.2.2.1 j (by omega) y hy).symm
  have huNotB : x (t + 1) ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun hm => hzAnti _ hm hzU
  have hyNotB : y ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun hm => hzAnti _ hm hzY
  have hfNotA : f ∉ wheelSystemA G z A₀ x (t - 1) := fun hm => huA f hm huf
  have hfNotB : f ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) := by
    rintro (hm | hm)
    · exact hfNotA hm
    · exact hfNotP hm
  have huNotX : x (t + 1) ∉ wheelSystemX x t := by
    rintro ⟨j, hj, he⟩
    exact KiteTailBasics.hub_last_ne hhub hj he
  have hfNotX : f ∉ wheelSystemX x t :=
    fun hm => WheelSystemBasics.wheelSystemA_no_nbr hfAt (hzX f hm)
  have hXNbr : ∀ w ∈ wheelSystemX x t,
      ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj w a := by
    rintro w ⟨j, hj, rfl⟩
    exact Thm203Prelim.exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hBNbr : ∃ b ∈ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}), G.Adj f b :=
    Thm212Claim3Tools.neighbor_of_two_antipaths hG.1.1.1.1
      (WheelSystemBasics.connectedSet_wheelSystemA hframe.1)
      (by simpa using goodPath_suffix_connected h hp 0) Set.subset_union_left
      (Thm203Prelim.anticonnected_wheelSystemX hws t (by omega))
      hzB hzAnti hzX hyX hzU huNotB hfNotB huNotX hfNotX
      (hws.2.2.2.2.2.1 (t + 1) (by omega) le_rfl)
      (WheelSystemBasics.wheelSystemA_no_complete hfAt)
      huf hyf (hyno _ (Or.inr (Or.inl rfl))) hyNotB
      (fun w hw => hyno w (hw.imp_right Or.inr))
      huA hfA ⟨p₁, Or.inr hp₁mem, hu₁⟩ hXNbr
  have hf₁ : G.Adj f p₁ := by
    obtain ⟨b, hb, hfb⟩ := hBNbr
    rcases hb with hb | hb
    · exact (hfA b hb hfb).elim
    · rw [hpform] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hfb
      · exact (hfTail b (by simpa [hpform] using hb) hfb).elim
  let B : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.tail}
  let F : Set V := ((B ∪ {x s}) ∪ {z}) ∪ {y}
  let T : Set V := {x (t + 1), f, p₁}
  have hBsub : B ⊆ wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p} := by
    rintro w (hw | hw)
    · exact Or.inl hw
    · exact Or.inr (List.mem_of_mem_tail hw)
  have hBcon : ConnectedSet G B := by simpa [B] using goodPath_suffix_connected h hp 1
  have hsX : x s ∈ wheelSystemX x t := ⟨s, hst, rfl⟩
  have hzS := hzX (x s) hsX
  have hFcon : ConnectedSet G F :=
    ConnectedSetUnionAttach.connectedSet_union_singleton
      (ConnectedSetUnionAttach.connectedSet_union_singleton
        (ConnectedSetUnionAttach.connectedSet_union_singleton hBcon
          (by obtain ⟨a, ha, hsa⟩ := hXNbr _ hsX; exact ⟨a, Or.inl ha, hsa⟩))
        ⟨x s, Or.inr rfl, hzS⟩)
      ⟨z, Or.inr rfl, hzY.symm⟩
  have hT : IsTriangle G T := by
    refine ⟨Set.ncard_eq_three.mpr ⟨_, _, _, huf.ne, hu₁.ne, hf₁.ne, rfl⟩, ?_⟩
    intro a ha b hb hab
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact huf
    · exact hu₁
    · exact huf.symm
    · exact (hab rfl).elim
    · exact hf₁
    · exact hu₁.symm
    · exact hf₁.symm
    · exact (hab rfl).elim
  have huTail : ∀ w ∈ p.tail, ¬ G.Adj (x (t + 1)) w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hjp : j + 1 < p.length := by simp only [List.length_tail] at hj; omega
    have hh := PathBasics.path_not_adj_of_gap hp.1 (i := 0) (j := j + 2)
      (by simp) (by simp; omega) (by omega) (by omega)
    simpa [List.getElem_tail] using hh
  have huB : VertexAnticomplete G (x (t + 1)) B := by
    rintro w (hw | hw)
    · exact huA w hw
    · exact huTail w hw
  have hfB : VertexAnticomplete G f B := by
    rintro w (hw | hw)
    · exact hfA w hw
    · exact hfTail w hw
  have hBnot : ∀ v ∈ B, v ∉ T := by
    intro v hv hvT
    rcases hvT with he | he | he
    · exact huNotB (he ▸ hBsub hv)
    · exact hfNotB (he ▸ hBsub hv)
    · rcases hv with hv | hv
      · exact hp₁NotA (he ▸ hv)
      · exact hp₁NotTail (he ▸ hv)
  have hrestNot : ∀ v ∈ ({x s, z, y} : Set V), v ∉ T := by
    intro v hv hvT
    rcases hv with rfl | rfl | rfl
    · rcases hvT with he | he | he
      · exact huNotX (he ▸ hsX)
      · exact WheelSystemBasics.wheelSystemA_no_nbr hfAt (by rwa [← he])
      · exact WheelSystemBasics.wheelSystemA_no_nbr hp₁At (by rwa [← he])
    · rcases hvT with he | he | he
      · exact hzU.ne he
      · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (he.symm ▸ hfAt)
      · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (he.symm ▸ hp₁At)
    · rcases hvT with he | he | he
      · exact KiteTailBasics.hub_last_notMem hhub (he ▸ hy)
      · exact hyf.ne he
      · exact WheelSystemBasics.wheelSystemA_no_nbr hp₁At (by rwa [← he])
  have hdis : Disjoint F T := by
    apply Set.disjoint_left.mpr
    intro v hv hvT
    rcases hv with ((hv | hv) | hv) | hv
    · exact hBnot v hv hvT
    · exact hrestNot v (Or.inl hv) hvT
    · exact hrestNot v (Or.inr (Or.inl hv)) hvT
    · exact hrestNot v (Or.inr (Or.inr hv)) hvT
  have hp₁B : ∃ b ∈ B, G.Adj p₁ b := by
    cases r with
    | nil =>
        have hattach := (hp.2.2.2 0 (by simp [hpform])).mpr (by simp [hpform])
        obtain ⟨b, hb, hadj⟩ := hattach
        exact ⟨b, Or.inl hb, by simpa [hpform] using hadj⟩
    | cons b r =>
        have hh := PathBasics.path_adj_succ hp.1 (i := 1) (by simp [hpform])
        exact ⟨b, Or.inr (by simp [hpform]), by simpa [hpform] using hh⟩
  have hcatch : Catches G F T := by
    refine ⟨hT, hFcon, hdis, ?_⟩
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨z, Or.inl (Or.inr rfl), hzU.symm⟩
    · exact ⟨y, Or.inr rfl, hyf.symm⟩
    · obtain ⟨b, hb, h₁b⟩ := hp₁B
      exact ⟨b, Or.inl (Or.inl (Or.inl hb)), h₁b⟩
  have hunique : ∀ w ∈ F, G.Adj (x (t + 1)) w → w = z := by
    intro w hw huw
    rcases hw with ((hw | hw) | hw) | hw
    · exact (huB w hw huw).elim
    · exact (hsu (by simpa only [Set.mem_singleton_iff.mp hw] using huw.symm)).elim
    · exact hw
    · exact (hyno _ (Or.inr (Or.inl rfl))
          (by simpa only [Set.mem_singleton_iff.mp hw] using huw.symm)).elim
  have hcommon : ∀ w ∈ F, G.Adj z w → ¬ G.Adj p₁ w := by
    intro w hw hzw h₁w
    rcases hw with ((hw | hw) | hw) | hw
    · exact hzAnti w (hBsub hw) hzw
    · exact hs₁ (by simpa only [Set.mem_singleton_iff.mp hw] using h₁w.symm)
    · exact G.irrefl (by simpa only [Set.mem_singleton_iff.mp hw] using hzw)
    · exact hyno p₁ (Or.inr (Or.inr hp₁mem))
        (by simpa only [Set.mem_singleton_iff.mp hw] using h₁w.symm)
  have hpair : ∀ w ∈ F, ¬ (G.Adj w f ∧ G.Adj w p₁) := by
    intro w hw ⟨hwf, hw₁⟩
    rcases hw with ((hw | hw) | hw) | hw
    · exact hfB w hw hwf.symm
    · exact hs₁ (by simpa only [Set.mem_singleton_iff.mp hw] using hw₁)
    · exact WheelSystemBasics.wheelSystemA_no_nbr hfAt
        (by simpa only [Set.mem_singleton_iff.mp hw] using hwf)
    · exact hyno p₁ (Or.inr (Or.inr hp₁mem))
        (by simpa only [Set.mem_singleton_iff.mp hw] using hw₁)
  apply Thm212Claim3Tools.catch_obstruction hG hcatch
    (show x (t + 1) ∈ T from Or.inl rfl) (show p₁ ∈ T from Or.inr (Or.inr rfl))
    hu₁.ne hunique hcommon
  intro w hw
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  rintro a ⟨hwa, ha⟩ b ⟨hwb, hb⟩
  have hwa' : G.Adj w a := hwa
  have hwb' : G.Adj w b := hwb
  have hwu : G.Adj w (x (t + 1)) → w = z := fun hh => hunique w hw hh.symm
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exact (WheelSystemBasics.wheelSystemA_no_nbr hfAt (hwu hwa' ▸ hwb')).elim
  · exact (WheelSystemBasics.wheelSystemA_no_nbr hp₁At (hwu hwa' ▸ hwb')).elim
  · exact (WheelSystemBasics.wheelSystemA_no_nbr hfAt (hwu hwb' ▸ hwa')).elim
  · rfl
  · exact (hpair w hw ⟨hwa', hwb'⟩).elim
  · exact (WheelSystemBasics.wheelSystemA_no_nbr hp₁At (hwu hwb' ▸ hwa')).elim
  · exact (hpair w hw ⟨hwb', hwa'⟩).elim
  · rfl

omit [DecidableEq V] [Fintype V] in
/-- **Claim (3)** of the printed proof (printed pp. 132–133): *"Every vertex in `Y` has a
neighbour in `A_{t−1} ∪ {x_{t+1}, p₁,…,p_m}`."* -/
theorem claim3 [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : Setup G Y z A₀ x t) {p : List V} (hp : GoodPath G z A₀ x t p)
    (hopt : (∃ q : List V, GoodPath G z A₀ x t q ∧ SpanY G z A₀ x t Y q) →
      SpanY G z A₀ x t Y p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc2 : Claim2 G x t p) :
    SpanY G z A₀ x t Y p := by
  classical
  have := Fintype.ofFinite V
  intro y hy
  by_contra hn
  apply claim3_counterexample_reflection_gap h hp hopt hc1 hc2 hy
  intro a ha hadj
  exact hn ⟨a, ha, hadj⟩

omit [DecidableEq V] [Fintype V] in
/-- **Extension of the path and choice of `i`, `s`** (printed p. 133, the paragraph after
claim (3)). -/
theorem exists_extended_with_support [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V}
    {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V} (hp : GoodPath G z A₀ x t p)
    (hc2 : Claim2 G x t p) (hc3 : SpanY G z A₀ x t Y p) :
    ∃ (q : List V) (i s : ℕ), Extended G z A₀ x t p q i s ∧
      ∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hframe, ht, hhub, hxt1, -, -⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hcond2 := hws.2.2.2.2.1
  have hcond4 := hws.2.2.2.2.2.2
  obtain ⟨hppath, hpne, hpAt, hpattach⟩ := hp
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne
  let pm : V := p[p.length - 1]'(by omega)
  have hpmmem : pm ∈ p := by
    dsimp [pm]
    exact List.getElem_mem (by omega)
  have hpmAt : pm ∈ wheelSystemA G z A₀ x t := (hpAt pm hpmmem).1
  have hpmnotA1 : pm ∉ wheelSystemA G z A₀ x (t - 1) := (hpAt pm hpmmem).2
  have hpmlast : p.getLast? = some pm := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hpmlastnbr :
      ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj pm a := by
    have hidx : p.length - 1 + 1 = p.length := by omega
    have ha := (hpattach (p.length - 1) (by omega)).mpr hidx
    simpa [pm] using ha
  obtain ⟨B, hB0, hBcon, hBxt, hBz, hBX⟩ := hcond2 t ht (by omega)
  have hA0A1 : A₀ ⊆ wheelSystemA G z A₀ x (t - 1) := fun v hv =>
    WheelSystemBasics.mem_wheelSystemA_of_witness hB0 hBcon hBz hBX (hB0 hv)
  have hA1con : ConnectedSet G (wheelSystemA G z A₀ x (t - 1)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hpmcomplete : VertexComplete G pm (wheelSystemX x (t - 1)) := by
    by_contra hnc
    have hUcon :
        ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {pm}) :=
      ConnectedSetUnionAttach.connectedSet_union_singleton hA1con hpmlastnbr
    have hpmA1 : pm ∈ wheelSystemA G z A₀ x (t - 1) :=
      WheelSystemBasics.mem_wheelSystemA_of_witness
        (B := wheelSystemA G z A₀ x (t - 1) ∪ {pm}) (i := t - 1)
        (fun v hv => Or.inl (hA0A1 hv)) hUcon
        (by
          intro v hv
          rcases hv with hv | rfl
          · exact WheelSystemBasics.wheelSystemA_no_nbr hv
          · exact WheelSystemBasics.wheelSystemA_no_nbr hpmAt)
        (by
          intro v hv
          rcases hv with hv | rfl
          · exact WheelSystemBasics.wheelSystemA_no_complete hv
          · exact hnc)
        (Or.inr rfl)
    exact hpmnotA1 hpmA1
  have hxtpm : ¬ G.Adj (x t) pm := by
    intro htp
    apply (WheelSystemBasics.wheelSystemA_no_complete hpmAt)
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hv
    by_cases hje : j = t
    · subst j
      exact htp.symm
    · exact hpmcomplete (x j) ⟨j, by omega, rfl⟩
  have hxtA1 :
      ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (x t) a :=
    WheelSystemBasics.exists_adj_wheelSystemA_of_witness
      (i := t - 1) hB0 hBcon hBz hBX hBxt
  have hzxt : G.Adj z (x t) := hcond4 t (by omega)
  have hzxt1 : G.Adj z (x (t + 1)) := hcond4 (t + 1) le_rfl
  have hpmne : pm ≠ x t := by
    intro he
    rw [← he] at hzxt
    exact (WheelSystemBasics.wheelSystemA_no_nbr hpmAt) hzxt
  have hxtnotA1 : x t ∉ wheelSystemA G z A₀ x (t - 1) := by
    intro hm
    exact (WheelSystemBasics.wheelSystemA_no_nbr hm) hzxt
  have hxt1notA1 : x (t + 1) ∉ wheelSystemA G z A₀ x (t - 1) := by
    intro hm
    exact (WheelSystemBasics.wheelSystemA_no_nbr hm) hzxt1
  have hxt1nepm : x (t + 1) ≠ pm := by
    intro he
    rw [he] at hzxt1
    exact (WheelSystemBasics.wheelSystemA_no_nbr hpmAt) hzxt1
  have glue_path_local :
      ∀ {R S : List V} {u₀ u₁ w₀ w₁ : V},
        IsPathFrom G R u₀ u₁ →
        IsPathFrom G S w₀ w₁ →
        (∀ v ∈ R, v ∉ S) →
        (∀ v ∈ R, ∀ w ∈ S, (G.Adj v w ↔ (v = u₁ ∧ w = w₀))) →
        IsPathFrom G (R ++ S) u₀ w₁ := by
    intro R S u₀ u₁ w₀ w₁ hR hS hdisj hcross
    obtain ⟨hRl, hRh, hRt⟩ := hR
    obtain ⟨hSl, hSh, hSt⟩ := hS
    have hm : 0 < R.length := PathBasics.path_length_pos hRl
    have hn : 0 < S.length := PathBasics.path_length_pos hSl
    have hRne : R ≠ [] := PathBasics.path_ne_nil hRl
    have hSne : S ≠ [] := PathBasics.path_ne_nil hSl
    have hRm : R[R.length - 1]'(by omega) = u₁ :=
      PathBasics.getElem_last_of_getLast? hRt hm
    have hS0 : S[0]'hn = w₀ := PathBasics.getElem_zero_of_head? hSh hn
    have hRnd : R.Nodup := hRl.2.1
    have hSnd : S.Nodup := hSl.2.1
    have cross : ∀ (i j : ℕ) (hiR : i < R.length) (hjR : R.length ≤ j)
        (hi : i < (R ++ S).length) (hj : j < (R ++ S).length),
        (G.Adj ((R ++ S)[i]'hi) ((R ++ S)[j]'hj) ↔
          (i + 1 = j ∨ j + 1 = i)) := by
      intro i j hiR hjR hi hj
      have hiL : i < R.length + S.length := by simpa using hi
      have hjL : j < R.length + S.length := by simpa using hj
      have hjS : j - R.length < S.length := by omega
      rw [List.getElem_append_left hiR, List.getElem_append_right hjR,
        hcross (R[i]'hiR) (List.getElem_mem hiR)
          (S[j - R.length]'hjS) (List.getElem_mem hjS)]
      have e1 : (R[i]'hiR = u₁) ↔ i = R.length - 1 := by
        rw [← hRm]
        exact hRnd.getElem_inj_iff
      have e2 : (S[j - R.length]'hjS = w₀) ↔ j - R.length = 0 := by
        rw [← hS0]
        exact hSnd.getElem_inj_iff
      rw [e1, e2]
      omega
    refine ⟨⟨by simp [hRne], ?_, ?_⟩, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hRnd, hSnd, fun a ha b hb => by rintro rfl; exact hdisj a ha hb⟩
    · intro i j hi hj
      have hiL : i < R.length + S.length := by simpa using hi
      have hjL : j < R.length + S.length := by simpa using hj
      rcases lt_or_ge i R.length with hiR | hiR
      · rcases lt_or_ge j R.length with hjR | hjR
        · rw [List.getElem_append_left hiR, List.getElem_append_left hjR,
            PathBasics.path_adj_iff hRl hiR hjR]
        · exact cross i j hiR hjR hi hj
      · rcases lt_or_ge j R.length with hjR | hjR
        · rw [SimpleGraph.adj_comm, cross j i hjR hiR hj hi]
          constructor <;> (intro h; omega)
        · have hiS : i - R.length < S.length := by omega
          have hjS : j - R.length < S.length := by omega
          rw [List.getElem_append_right hiR, List.getElem_append_right hjR,
            PathBasics.path_adj_iff hSl hiS hjS]
          omega
    · rw [List.head?_append, hRh]
      rfl
    · rw [List.getLast?_append_of_ne_nil _ hSne]
      exact hSt
  obtain ⟨q, hpref, hqpath, hqAt, hqall, hqlen, hqextra⟩ :
      ∃ q : List V,
        p <+: q ∧
        IsPathList G (x (t + 1) :: q) ∧
        (∀ v ∈ q, v ∈ wheelSystemA G z A₀ x t) ∧
        (∀ j ≤ t, ∃ w ∈ x (t + 1) :: q, G.Adj (x j) w) ∧
        2 ≤ q.length ∧
        (∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1)) := by
    by_cases htp : ∃ v ∈ p, G.Adj (x t) v
    · refine ⟨p, ⟨[], by simp⟩, hppath, (fun v hv => (hpAt v hv).1), ?_, ?_, fun v hv => Or.inl hv⟩
      · intro j hj
        by_cases hje : j = t
        · subst j
          obtain ⟨v, hv, hadj⟩ := htp
          exact ⟨v, List.mem_cons_of_mem _ hv, hadj⟩
        · exact ⟨pm, List.mem_cons_of_mem _ hpmmem,
            (hpmcomplete (x j) ⟨j, by omega, rfl⟩).symm⟩
      · by_contra hlen
        have hpone : p.length = 1 := by omega
        obtain ⟨v, hv, hadj⟩ := htp
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
        have hk0 : k = 0 := by omega
        subst k
        have he : p[0]'hk = pm := by simp [pm, hpone]
        rw [he] at hadj
        exact hxtpm hadj
    · have h1 :
          ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {pm}) :=
        ConnectedSetUnionAttach.connectedSet_union_singleton hA1con hpmlastnbr
      have h2 :
          ConnectedSet G
            ((wheelSystemA G z A₀ x (t - 1) ∪ {pm}) ∪ {x t}) :=
        ConnectedSetUnionAttach.connectedSet_union_singleton h1
          (by
            obtain ⟨a, ha, hxa⟩ := hxtA1
            exact ⟨a, Or.inl ha, hxa⟩)
      obtain ⟨R, hR, hRmem⟩ :=
        InducedPathExtraction.exists_isPathFrom_of_connected h2
          (Or.inl (Or.inr rfl)) (Or.inr rfl)
      have hRint :
          ∀ w ∈ SPGT.interior R, w ∈ wheelSystemA G z A₀ x (t - 1) := by
        intro w hw
        have hwi := (PathBasics.mem_interior_iff_of_pathFrom hR).mp hw
        obtain ⟨hwR, hwpm, hwxt⟩ := hwi
        rcases hRmem w hwR with (hwA | hweq) | hweq
        · exact hwA
        · exact False.elim (hwpm hweq)
        · exact False.elim (hwxt hweq)
      have hpmxt : ¬ G.Adj pm (x t) := fun hadj => hxtpm hadj.symm
      have hR3 : 3 ≤ R.length := by
        rcases R with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
        · exfalso
          simpa using hR.2.1
        · have ha0 : a = pm := by simpa using hR.2.1
          have hat : a = x t := by simpa using hR.2.2
          exfalso
          exact hpmne (ha0.symm.trans hat)
        · have ha0 : a = pm := by simpa using hR.2.1
          have hbt : b = x t := by simpa using hR.2.2
          have hab : G.Adj a b :=
            (hR.1.2.2 0 1 (by simp) (by simp)).mpr (Or.inl rfl)
          exfalso
          apply hpmxt
          simpa [ha0, hbt] using hab
        · simp
      have hRpos : 0 < R.length := by omega
      have hR0 : R[0]'hRpos = pm :=
        PathBasics.getElem_zero_of_head? hR.2.1 hRpos
      have hRlast : R[R.length - 1]'(by omega) = x t :=
        PathBasics.getElem_last_of_getLast? hR.2.2 hRpos
      have hIfrom :
          IsPathFrom G (SPGT.interior R)
            (R[1]'(by omega)) (R[R.length - 2]'(by omega)) := by
        have hd : IsPathList G (R.drop 1) :=
          PathBasics.isPathList_drop hR.1 (by omega)
        have htI : IsPathList G ((R.drop 1).take (R.length - 2)) :=
          PathBasics.isPathList_take hd (by omega)
        have hkey : R.length - 2 - 1 + 1 = R.length - 2 := by omega
        have hh := PathBasics.head?_slice R (i := 1) (j := R.length - 2)
          (by omega) (by omega)
        have hl := PathBasics.getLast?_slice R (i := 1) (j := R.length - 2)
          (by omega) (by omega)
        rw [hkey] at hh hl
        exact ⟨by
            rw [PathBasics.interior_eq_drop_take]
            exact htI,
          by
            rw [PathBasics.interior_eq_drop_take]
            exact hh,
          by
            rw [PathBasics.interior_eq_drop_take]
            exact hl⟩
      have hPfrom :
          IsPathFrom G (x (t + 1) :: p) (x (t + 1)) pm := by
        exact ⟨hppath, rfl, by
          rw [List.getLast?_cons_of_ne_nil hpne]
          exact hpmlast⟩
      have hpmI : ∀ w ∈ SPGT.interior R,
          (G.Adj pm w ↔ w = R[1]'(by omega)) := by
        intro w hw
        obtain ⟨k, hk, hk1, hk2, rfl⟩ :=
          PathBasics.exists_getElem_of_mem_interior hR.1 hw
        constructor
        · intro hadj
          have hadj0k : G.Adj (R[0]'hRpos) (R[k]'hk) := by
            simpa only [hR0] using hadj
          rcases (PathBasics.path_adj_iff hR.1 hRpos hk).mp hadj0k with hki | hki
          · have hke : k = 1 := by omega
            subst k
            rfl
          · omega
        · intro heq
          have hke : k = 1 := (hR.1.2.1.getElem_inj_iff).mp heq
          subst k
          simpa only [hR0] using
            (PathBasics.path_adj_succ hR.1 (i := 0) (by omega))
      have hpIcross : ∀ v ∈ p, ∀ w ∈ SPGT.interior R,
          (G.Adj v w ↔ (v = pm ∧ w = R[1]'(by omega))) := by
        intro v hv w hw
        constructor
        · intro hadj
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
          have hlastidx : k + 1 = p.length :=
            (hpattach k hk).mp ⟨w, hRint w hw, hadj⟩
          have hke : k = p.length - 1 := by omega
          subst k
          have hvpm : p[p.length - 1]'hk = pm := by simp [pm]
          rw [hvpm] at hadj
          exact ⟨hvpm, (hpmI w hw).mp hadj⟩
        · rintro ⟨rfl, rfl⟩
          exact (hpmI _ hw).mpr rfl
      have hdisj : ∀ v ∈ x (t + 1) :: p, v ∉ SPGT.interior R := by
        intro v hv hvI
        have hvA1 := hRint v hvI
        rcases List.mem_cons.mp hv with rfl | hvp
        · exact hxt1notA1 hvA1
        · exact (hpAt v hvp).2 hvA1
      have hcross : ∀ v ∈ x (t + 1) :: p, ∀ w ∈ SPGT.interior R,
          (G.Adj v w ↔ (v = pm ∧ w = R[1]'(by omega))) := by
        intro v hv w hw
        rcases List.mem_cons.mp hv with rfl | hvp
        · exact iff_of_false (hxt1 w (hRint w hw))
            (fun hs => hxt1nepm hs.1)
        · exact hpIcross v hvp w hw
      have hglued :
          IsPathFrom G ((x (t + 1) :: p) ++ SPGT.interior R)
            (x (t + 1)) (R[R.length - 2]'(by omega)) :=
        glue_path_local hPfrom hIfrom hdisj hcross
      have hqpath' :
          IsPathList G (x (t + 1) :: (p ++ SPGT.interior R)) := by
        simpa using hglued.1
      refine ⟨p ++ SPGT.interior R, ⟨SPGT.interior R, rfl⟩,
        hqpath', ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with hvp | hvI
        · exact (hpAt v hvp).1
        · exact WheelSystemBasics.wheelSystemA_mono (by omega) (hRint v hvI)
      · intro j hj
        by_cases hje : j = t
        · subst j
          have hrmem :
              R[R.length - 2]'(by omega) ∈ SPGT.interior R :=
            PathBasics.getElem_mem_interior hR.1 (by omega) (by omega) (by omega)
          have hadj :=
            PathBasics.path_adj_succ hR.1 (i := R.length - 2) (by omega)
          have hidx : R.length - 2 + 1 = R.length - 1 := by omega
          have hadj' :
              G.Adj (R[R.length - 2]'(by omega))
                (R[R.length - 1]'(by omega)) := by
            simpa only [hidx] using hadj
          rw [hRlast] at hadj'
          exact ⟨R[R.length - 2]'(by omega),
            List.mem_cons_of_mem _ (List.mem_append_right p hrmem), hadj'.symm⟩
        · exact ⟨pm, List.mem_cons_of_mem _
              (List.mem_append_left _ hpmmem),
            (hpmcomplete (x j) ⟨j, by omega, rfl⟩).symm⟩
      · rw [List.length_append, PathBasics.interior_length]
        omega
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact Or.inl hv
        · exact Or.inr (hRint v hv)
  obtain ⟨s₀, hs₀t, hs₀x, p₁, hp₁head, hs₀p₁⟩ := hc2
  have htake2 : (x (t + 1) :: q).take 2 = [x (t + 1), p₁] := by
    obtain ⟨p', hpform⟩ : ∃ p', p = p₁ :: p' := by
      rcases p with _ | ⟨a, r⟩
      · simp at hp₁head
      · simp only [List.head?_cons, Option.some.injEq] at hp₁head
        exact ⟨r, by rw [hp₁head]⟩
    obtain ⟨r, hr⟩ := hpref
    rw [← hr, hpform]
    simp
  let P : ℕ → Prop := fun k =>
    2 ≤ k ∧ ∃ j ≤ t,
      ∀ w ∈ (x (t + 1) :: q).take k, ¬ G.Adj (x j) w
  have hP2 : P 2 := by
    refine ⟨le_rfl, s₀, hs₀t, ?_⟩
    intro w hw
    rw [htake2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hs₀x
    · exact hs₀p₁
  let i := Nat.findGreatest P q.length
  have hPi : P i := by
    dsimp [i]
    exact Nat.findGreatest_spec hqlen hP2
  have hiq : i ≤ q.length := by
    dsimp [i]
    exact Nat.findGreatest_le q.length
  obtain ⟨hi2, s, hst, hsnon⟩ := hPi
  have hmax :
      ∀ j ≤ t, ∃ w ∈ (x (t + 1) :: q).take (i + 1), G.Adj (x j) w := by
    intro j hj
    by_cases hieq : i = q.length
    · obtain ⟨w, hw, hadj⟩ := hqall j hj
      refine ⟨w, ?_, hadj⟩
      have htakeall :
          (x (t + 1) :: q).take (i + 1) = x (t + 1) :: q := by
        rw [hieq]
        simp
      rw [htakeall]
      exact hw
    · have hilt : i < q.length := lt_of_le_of_ne hiq hieq
      have hnotP : ¬ P (i + 1) := by
        apply Nat.findGreatest_is_greatest (P := P) (n := q.length)
        · dsimp [i]
          omega
        · omega
      by_contra hex
      push Not at hex
      apply hnotP
      refine ⟨by omega, j, hj, ?_⟩
      intro w hw
      exact hex w hw
  exact ⟨q, i, s, ⟨hpref, hqpath, hqAt, hqall, hi2, hiq, hst, hsnon, hmax⟩, hqextra⟩

omit [DecidableEq V] [Fintype V] in
/-- The extension and choice of indices from the paragraph after 21.2(3). -/
theorem exists_extended [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V} (hp : GoodPath G z A₀ x t p)
    (hc2 : Claim2 G x t p) (hc3 : SpanY G z A₀ x t Y p) :
    ∃ (q : List V) (i s : ℕ), Extended G z A₀ x t p q i s := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨q, i, s, hext, _⟩ := exists_extended_with_support h hp hc2 hc3
  exact ⟨q, i, s, hext⟩

/-- The complete input package for Theorem 21.1.  Naming this package makes the exact output
of the printed Claims (4)–(9) visible in the type of `endgame_thm211_witness_gap` below. -/
def Thm211Witness (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∃ (P : List V) (p₁ pₙ : V),
    Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
    AnticonnectedSet G X ∧ AnticonnectedSet G Y ∧ Complete G X Y ∧
    IsPathList G P ∧ (∀ v ∈ P, v ∉ X ∧ v ∉ Y) ∧
    4 ≤ pathLength P ∧ P.head? = some p₁ ∧ P.getLast? = some pₙ ∧
    (∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ)) ∧
    ((∀ v ∈ P.take 3, VertexComplete G v Y) ∨
      (∃ (j : ℕ) (_h1 : 1 ≤ j) (_h2 : j ≤ P.length - 3),
        VertexComplete G P[j - 1] Y ∧ VertexComplete G P[j] Y ∧
          VertexComplete G P[j + 1] Y ∧ VertexComplete G P[j + 2] Y) ∨
      (∃ (j : ℕ) (_h1 : 1 ≤ j) (_h2 : j ≤ P.length - 3),
        VertexComplete G P[j] Y ∧ VertexComplete G P[j + 1] Y ∧
          ¬ VertexComplete G P[j - 1] Y ∧ ¬ VertexComplete G P[j + 2] Y))

end PaperLib.PerfectGraph.ProofLemmas.Thm212
end
