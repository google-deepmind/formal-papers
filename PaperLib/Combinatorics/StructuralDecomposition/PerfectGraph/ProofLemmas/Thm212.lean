/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part5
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
Part 6 of the 6 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part5`.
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
/-- The edge count in 21.2's final paragraph, printed p. 135.

PAPER: *"So we may assume that `p_j` is not `Y`-complete.  Now the path `x_t-p_j-⋯-p_k` has odd
length `≥ 3`, and both its ends are `Y`-complete, and the `Y`-complete vertex `z` has no
neighbour in its interior, so by 2.2 and 2.3, an odd number of its edges are `Y`-complete.
Since `p_j` is not `Y`-complete, an odd number of edges of `p_j-⋯-p_k` are `Y`-complete.  The
path `z-x_{t+1}-p₁-⋯-p_k` (`= P` say) is even, by (7), and since its ends are `Y`-complete, it
follows that an even number of its edges are `Y`-complete, by 2.3.  We deduce that an odd
number of edges of `z-x_{t+1}-p₁-⋯-p_j` are `Y`-complete.  There is therefore a `Y`-segment
`P'` of this path that has odd length.  Since `p_j` is not `Y`-complete, it follows that `P'`
is also a `Y`-segment of `P`."*

The paper's `p_j` is the entry `p[J]` with `J = j - 1`; `hJmax` is the maximality of `j`,
`hJodd` is *"`k − j` is even"* from (5), and the conclusion is the `Y`-segment `P'`, which
`Thm212EndgameTools.alternatives_of_oddRun` then feeds to 21.1. -/
theorem parity_oddRun_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V} {k J : ℕ}
    (hp : GoodPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : Thm212EndgameTools.PathFor211 G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hkcY : VertexComplete G p[k - 1] Y)
    (hJk : J + 2 ≤ k) (hJp : J < p.length) (hJadj : G.Adj (x t) p[J])
    (hJmax : ∀ l (hl : l < p.length), J < l → l < k → ¬ G.Adj (x t) p[l])
    (hJodd : Odd (k - J)) (hJnY : ¬ VertexComplete G p[J] Y)
    (hc5 : OddReturnPaths G z A₀ x t p) :
    Thm212EndgameTools.OddRun G Y (z :: x (t + 1) :: p.take k) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hGF.1.1.1.1
  have hAY : AnticonnectedSet G Y := hhub.2.2.1
  have hzY : VertexComplete G z Y := hhub.2.2.2.2.1
  have hxtY : VertexComplete G (x t) Y := hhub.2.2.2.2.2.1 t (by omega)
  have hppath : IsPathList G p := by
    have := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using this
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hk1p : k - 1 < p.length := by omega
  set P : List V := z :: x (t + 1) :: p.take k with hPdef
  have hPlen : P.length = k + 2 := by
    simp only [hPdef, List.length_cons, List.length_take]
    omega
  have hPget : ∀ (i : ℕ) (hi : i < k) (hi2 : i + 2 < P.length),
      P[i + 2]'hi2 = p[i]'(by omega) := by
    intro i hi hi2
    simp only [hPdef, List.getElem_cons_succ, List.getElem_take]
  have hP0 : P[0]'(by omega) = z := rfl
  have hP1 : P[1]'(by omega) = x (t + 1) := rfl
  set f : ℕ → Prop := Thm212RunParity.VC G Y P with hfdef
  have hfget : ∀ (i : ℕ) (hi : i < P.length), (f i ↔ VertexComplete G (P[i]'hi) Y) :=
    fun i hi => Thm212RunParity.vc_iff_getElem hi
  have hf1 : ¬ f 1 := by
    rw [hfget 1 (by omega), hP1]
    exact hhub.2.2.2.2.2.2
  have hfJ : ¬ f (J + 2) := by
    rw [hfget (J + 2) (by omega), hPget J (by omega) (by omega)]
    exact hJnY
  -- *"The path `z-x_{t+1}-p₁-⋯-p_k` (`= P` say) is even, by (7), and since its ends are
  -- `Y`-complete, it follows that an even number of its edges are `Y`-complete, by 2.3."*
  have hnotY : ∀ w ∈ P, w ∉ Y := fun w hw => (hP.outside w hw).2
  have hPlast : P[P.length - 1]'(by omega) = p[k - 1] :=
    PathBasics.getElem_last_of_getLast? hP.path.2.2 (by omega)
  have hlen4 : 4 ≤ pathLength P := hP.length
  have hzp : ¬ G.Adj z (p[k - 1]) := by
    have hh := PathBasics.path_ends_not_adj hP.path.1 (by simp only [pathLength] at hlen4; omega)
    rwa [hP0, hPlast] at hh
  have h23P := (_root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_3 G hBerge Y hAY P
      (Or.inl hP.path.1) hnotY).1 P z (p[k - 1])
      (Or.inl ⟨hP.path.1, List.infix_refl P⟩) hP.path hzY hkcY
  have hyEven : Even {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard := by
    rcases h23P with hpar | honly
    · rw [Nat.even_iff, hpar, ← Nat.even_iff]
      exact hkeven
    · have hempty : {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v} = ∅ := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, hu, v, hv, rfl, hE⟩
        have hu' := honly u hu hE.2.1
        have hv' := honly v hv hE.2.2
        have hne : u ≠ v := hE.1.ne
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact hne rfl
        · exact hzp hE.1
        · exact hzp hE.1.symm
        · exact hne rfl
      rw [hempty]
      simp
  rw [Thm212RunParity.ncard_yEdges_eq_pEdges hP.path.1, Thm212RunParity.pEdges, hPlen,
    show k + 2 - 1 = k + 1 by omega] at hyEven
  -- *"Now the path `x_t-p_j-⋯-p_k` has odd length `≥ 3`, and both its ends are `Y`-complete,
  -- and the `Y`-complete vertex `z` has no neighbour in its interior, so by 2.2 and 2.3, an
  -- odd number of its edges are `Y`-complete."*
  set D : List V := (p.drop J).take (k - 1 - J + 1) with hDdef
  have hDlen : D.length = k - J := by
    rw [hDdef, PathBasics.length_slice p (by omega) hk1p]
    omega
  have hDpath : IsPathFrom G D (p[J]) (p[k - 1]) :=
    PathBasics.isPathFrom_slice hppath (by omega) hk1p
  have hDmem : ∀ w ∈ D, ∃ (l : ℕ) (hl : l < p.length), J ≤ l ∧ l ≤ k - 1 ∧ p[l] = w :=
    fun w hw => (PathBasics.mem_slice_iff p (by omega) hk1p).mp hw
  have hxtnotp : x t ∉ p := fun hm =>
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega) (hpA _ hm)
  have hxtnotD : x t ∉ D := by
    intro hm
    obtain ⟨l, hl, -, -, he⟩ := hDmem _ hm
    exact hxtnotp (he ▸ List.getElem_mem hl)
  have hDother : ∀ w ∈ D, w ≠ p[J] → ¬ G.Adj (x t) w := by
    intro w hw hne
    obtain ⟨l, hl, h1, h2, rfl⟩ := hDmem _ hw
    have hlJ : l ≠ J := fun he => hne (HoleArithmetic.getElem_congr_idx p hl hJp he)
    exact hJmax l hl (by omega) (by omega)
  set Q : List V := x t :: D with hQdef
  have hQpath : IsPathFrom G Q (x t) (p[k - 1]) :=
    PathAttach.isPathFrom_cons hDpath hJadj hxtnotD hDother
  have hQlen : Q.length = k - J + 1 := by
    simp only [hQdef, List.length_cons, hDlen]
  have hQodd : Odd (pathLength Q) := by
    simpa only [pathLength, hQlen, Nat.add_sub_cancel] using hJodd
  have hQnotY : ∀ w ∈ Q, w ∉ Y := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fun hm => G.irrefl (hxtY _ hm)
    · obtain ⟨l, hl, -, -, rfl⟩ := hDmem _ hw
      exact fun hm => Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1 (j := t) (by omega)
        hm (hpA _ (List.getElem_mem hl))
  have hedgeQ : ∃ u ∈ Q, ∃ v ∈ Q, EdgeComplete G Y u v := by
    by_contra hno
    obtain ⟨w, hwint, hzw⟩ := _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_2 G hBerge Y
        hAY Q
      (x t) (p[k - 1]) hQpath hQnotY hQodd hxtY hkcY hno z hzY
    have hd := (PathBasics.mem_interior_iff_of_pathFrom hQpath).mp hwint
    rcases List.mem_cons.mp hd.1 with he | hw
    · exact hd.2.1 he
    · obtain ⟨l, hl, -, -, rfl⟩ := hDmem _ hw
      exact WheelSystemBasics.wheelSystemA_no_nbr (hpA _ (List.getElem_mem hl)) hzw
  have hQ0 : Q[0]'(by omega) = x t := rfl
  have hQlast : Q[Q.length - 1]'(by omega) = p[k - 1] :=
    PathBasics.getElem_last_of_getLast? hQpath.2.2 (by omega)
  have hxtnadj : ¬ G.Adj (x t) (p[k - 1]) := by
    have hh := PathBasics.path_ends_not_adj hQpath.1 (by omega)
    rwa [hQ0, hQlast] at hh
  have h23Q := (_root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_3 G hBerge Y hAY Q
      (Or.inl hQpath.1) hQnotY).1 Q (x t) (p[k - 1])
      (Or.inl ⟨hQpath.1, List.infix_refl Q⟩) hQpath hxtY hkcY
  have hQcount :
      Odd {e : Sym2 V | ∃ u ∈ Q, ∃ v ∈ Q, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard := by
    rcases h23Q with hpar | honly
    · rw [Nat.odd_iff, hpar, ← Nat.odd_iff]
      exact hQodd
    · exfalso
      obtain ⟨u, hu, v, hv, hE⟩ := hedgeQ
      have hu' := honly u hu hE.2.1
      have hv' := honly v hv hE.2.2
      have hne : u ≠ v := hE.1.ne
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact hne rfl
      · exact hxtnadj hE.1
      · exact hxtnadj hE.1.symm
      · exact hne rfl
  rw [Thm212RunParity.ncard_yEdges_eq_pEdges hQpath.1, Thm212RunParity.pEdges, hQlen,
    Nat.add_sub_cancel] at hQcount
  -- *"We deduce that an odd number of edges of `z-x_{t+1}-p₁-⋯-p_j` are `Y`-complete."*
  set g : ℕ → Prop := Thm212RunParity.VC G Y Q with hgdef
  have hQget : ∀ (i : ℕ) (hi1 : i + 1 < Q.length),
      Q[i + 1]'hi1 = p[J + i]'(by simp only [hQlen] at hi1; omega) := by
    intro i hi1
    simp only [hQdef, List.getElem_cons_succ, hDdef]
    have hi1' : i + 1 < k - J + 1 := by rw [← hQlen]; exact hi1
    exact PathBasics.getElem_slice' p
      (by rw [PathBasics.length_slice p (by omega) hk1p]; omega) (by omega) rfl
  have hgiff : ∀ (i : ℕ), 1 ≤ i → i ≤ k - J → (g i ↔ f (i + (J + 1))) := by
    intro i h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hiQ : m + 1 < Q.length := by rw [hQlen]; omega
    have hiP : m + 1 + (J + 1) < P.length := by rw [hPlen]; omega
    rw [hgdef, Thm212RunParity.vc_iff_getElem hiQ, hfget _ hiP]
    have e1 : Q[m + 1]'hiQ = p[J + m]'(by omega) := hQget m hiQ
    have e2 : P[m + 1 + (J + 1)]'hiP = p[J + m]'(by omega) := by
      rw [HoleArithmetic.getElem_congr_idx P hiP
        (show J + m + 2 < P.length by rw [hPlen]; omega) (by omega)]
      exact hPget (J + m) (by omega) (by omega)
    rw [e1, e2]
  have hgn1 : ¬ g 1 := by
    rw [hgiff 1 le_rfl (by omega), show 1 + (J + 1) = J + 2 by omega]
    exact hfJ
  have hIco : ((Finset.Ico (J + 2) (k + 1)).filter (fun i => f i ∧ f (i + 1))).card
      = ((Finset.Ico 1 (k - J)).filter (fun i => g i ∧ g (i + 1))).card := by
    have hfg : ∀ i, 1 ≤ i → i < k - J →
        ((f (i + (J + 1)) ∧ f (i + (J + 1) + 1)) ↔ (g i ∧ g (i + 1))) := by
      intro i h1 h2
      rw [hgiff i h1 (by omega), hgiff (i + 1) (by omega) (by omega),
        show i + 1 + (J + 1) = i + (J + 1) + 1 by omega]
    have hsh := Thm212RunParity.card_Ico_filter_shift f g 1 (k - J) (J + 1) hfg
    rwa [show 1 + (J + 1) = J + 2 by omega, show k - J + (J + 1) = k + 1 by omega] at hsh
  have hsplitP := Thm212RunParity.runEdges_split f (a := J + 2) (b := k + 1) (by omega)
  have hsplitQ := Thm212RunParity.runEdges_split g (a := 1) (b := k - J) (by omega)
  have hg1 : Thm212RunParity.runEdges g 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Thm212RunParity.runEdges_succ,
      Thm212RunParity.runEdges_zero, ite_eq_right (fun hc => hgn1 hc.2)]
  rw [hg1, hIco.symm, Nat.zero_add] at hsplitQ
  have hoddJ : Odd (Thm212RunParity.runEdges f (J + 2)) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff, hsplitP] at hyEven
    rw [Nat.odd_iff, hsplitQ] at hQcount
    omega
  -- *"There is therefore a `Y`-segment `P'` of this path that has odd length."*
  obtain ⟨l, r, hlr, hrn, hoddlr, hrun, hright, hleft⟩ :=
    Thm212RunParity.exists_odd_run (f := f) hfJ hoddJ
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
/-- The parity count in 21.2's final paragraph, p. 135.
PAPER: "We deduce that an odd number of edges of `z-x_{t+1}-p₁-⋯-p_j`
are `Y`-complete. There is therefore a `Y`-segment `P'` of this path that
has odd length." If `p_j` is complete, the earlier sentence instead applies
21.1 to `z-x_t-p_j-⋯-p_k`; this supplies the left-hand witness. -/
theorem endgame_segment_parity_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V} {k : ℕ}
    (hp : GoodPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : Thm212EndgameTools.PathFor211 G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hkcY : VertexComplete G p[k - 1] Y)
    (hnbr : ∃ v ∈ p.take k, G.Adj (x t) v)
    (hc5 : OddReturnPaths G z A₀ x t p) :
    Thm211Witness G (wheelSystemX x (t - 1)) Y ∨
      Thm212EndgameTools.OddRun G Y (z :: x (t + 1) :: p.take k) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hppath : IsPathList G p := by
    have := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using this
  have hnd : p.Nodup := PathBasics.path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hk1p : k - 1 < p.length := by omega
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hXY : Complete G (wheelSystemX x (t - 1)) Y := by
    rintro w ⟨j, hj, rfl⟩ y hy
    exact hhub.2.2.2.2.2.1 j (by omega) y hy
  have hzY : z ∉ Y := fun hzy => G.irrefl (hhub.2.2.2.2.1 z hzy)
  have hxtY : VertexComplete G (x t) Y := hhub.2.2.2.2.2.1 t (by omega)
  have hxtnotY : x t ∉ Y := fun hm => G.irrefl (hxtY (x t) hm)
  have hxtnotX : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.2.2.2.2.2.1 t (by omega) (by omega)
  have hxtnotp : x t ∉ p := fun hm =>
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega) (hpA _ hm)
  have hmemtake : ∀ l (hl : l < p.length), l < k → p[l] ∈ p.take k := by
    intro l hl hlk
    have hlt : l < (p.take k).length := by simp only [List.length_take]; omega
    have := List.getElem_mem hlt
    rwa [List.getElem_take] at this
  -- only `p_k` is `X_{t-1}`-complete among `p₁,…,p_k`
  have hunique : ∀ l (hl : l < p.length), l < k →
      (VertexComplete G p[l] (wheelSystemX x (t - 1)) ↔ l = k - 1) := by
    intro l hl hlk
    have hmem : p[l] ∈ (z :: x (t + 1) :: p.take k) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemtake l hl hlk))
    rw [hP.completeEnds p[l] hmem]
    constructor
    · rintro (he | he)
      · exfalso
        have hz : p[l] ∈ wheelSystemA G z A₀ x t := hpA p[l] (List.getElem_mem hl)
        rw [he] at hz
        exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) hz
      · exact hnd.getElem_inj_iff.mp he
    · intro he
      exact Or.inr (HoleArithmetic.getElem_congr_idx p hl hk1p he)
  -- choose the largest neighbour index
  obtain ⟨v0, hv0, hv0a⟩ := hnbr
  obtain ⟨l0, hl0, hl0v⟩ := List.mem_iff_getElem.mp hv0
  have hl0len : l0 < (p.take k).length := hl0
  simp only [List.length_take] at hl0len
  have hl0p : l0 < p.length := by omega
  have hl0adj : G.Adj (x t) p[l0] := by
    rw [show p[l0]'hl0p = v0 by rw [← hl0v, List.getElem_take]]; exact hv0a
  set Pr : ℕ → Prop := fun l => l < k ∧ ∃ hl : l < p.length, G.Adj (x t) p[l] with hPr
  have hl0P : Pr l0 := ⟨by omega, hl0p, hl0adj⟩
  set J := Nat.findGreatest Pr (k - 1) with hJdef
  have hPJ : Pr J := Nat.findGreatest_spec (m := l0) (by omega) hl0P
  have hJle : J ≤ k - 1 := Nat.findGreatest_le _
  have hJmax0 : ∀ l, J < l → l ≤ k - 1 → ¬ Pr l := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  obtain ⟨hJk0, hJp, hJadj⟩ := hPJ
  have hJmax : ∀ l (hl : l < p.length), J < l → l < k → ¬ G.Adj (x t) p[l] := by
    intro l hl h1 h2 hcon
    exact hJmax0 l h1 (by omega) ⟨h2, hl, hcon⟩
  -- `J ≠ k - 1`
  have hJne : J + 2 ≤ k := by
    by_contra hcon
    have hJk1 : J = k - 1 := by omega
    have hpair : IsPathFrom G [x t, p[k - 1]] (x t) p[k - 1] := by
      refine ⟨PathBasics.isPathList_pair ?_, rfl, rfl⟩
      rw [← HoleArithmetic.getElem_congr_idx p hJp hk1p hJk1]; exact hJadj
    have hu : ∀ v ∈ [x t, p[k - 1]],
        VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[k - 1] := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · refine ⟨fun hc => (hxtnotX hc).elim, fun he => ?_⟩
        exfalso
        apply hxtnotp
        rw [he]
        exact List.getElem_mem hk1p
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
  -- the stretch `p_{J+1}-⋯-p_k`
  set S : List V := (p.drop J).take (k - 1 - J + 1) with hS
  have hSpath : IsPathFrom G S p[J] p[k - 1] := by
    rw [hS]; exact PathBasics.isPathFrom_slice hppath (by omega) hk1p
  have hSlen : S.length = k - J := by
    rw [hS, PathBasics.length_slice p (i := J) (j := k - 1) (by omega) hk1p]; omega
  have hSmem : ∀ w ∈ S, ∃ (l : ℕ) (hl : l < p.length), J ≤ l ∧ l ≤ k - 1 ∧ p[l] = w := by
    intro w hw
    rw [hS] at hw
    exact (PathBasics.mem_slice_iff p (i := J) (j := k - 1) (by omega) hk1p).mp hw
  have hxtnotS : x t ∉ S := by
    intro hm
    obtain ⟨l, hl, _, _, hlw⟩ := hSmem _ hm
    exact hxtnotp (by rw [← hlw]; exact List.getElem_mem hl)
  have hR : IsPathFrom G (x t :: S) (x t) p[k - 1] := by
    refine PathAttach.isPathFrom_cons hSpath hJadj hxtnotS ?_
    intro w hw hne
    obtain ⟨l, hl, hlJ, hlk, hlw⟩ := hSmem w hw
    have hlne : l ≠ J := by
      intro hcon
      exact hne (by rw [← hlw]; exact HoleArithmetic.getElem_congr_idx p hl hJp hcon)
    rw [← hlw]
    exact hJmax l hl (by omega) (by omega)
  have hRlen : pathLength (x t :: S) = k - J := by
    simp only [pathLength, List.length_cons, hSlen]; omega
  have huniqR : ∀ v ∈ (x t :: S),
      VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[k - 1] := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨fun hc => (hxtnotX hc).elim, fun he => ?_⟩
      exfalso; apply hxtnotp; rw [he]; exact List.getElem_mem hk1p
    · obtain ⟨l, hl, hlJ, hlk, hlw⟩ := hSmem v hv
      subst hlw
      rw [hunique l hl (by omega)]
      exact ⟨fun he => HoleArithmetic.getElem_congr_idx p hl hk1p he,
        fun he => hnd.getElem_inj_iff.mp he⟩
  have hinR : ∀ v ∈ (x t :: S), v ≠ x t →
      v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
    intro v hv hne
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hne rfl).elim
    · obtain ⟨l, hl, _, _, hlw⟩ := hSmem v hv
      exact Or.inr (by rw [← hlw]; exact List.getElem_mem hl)
  obtain ⟨hoddR, hlenR⟩ := hc5 (x t :: S) p[k - 1] hR huniqR hinR
  rw [hRlen] at hoddR hlenR
  by_cases hJY : VertexComplete G p[J] Y
  · left
    have hznot : z ∉ (x t :: S) := by
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · exact (hws.2.2.1 t (by omega)).2 he.symm
      · obtain ⟨l, hl, _, _, hlw⟩ := hSmem _ hm
        have hz : p[l] ∈ wheelSystemA G z A₀ x t := hpA p[l] (List.getElem_mem hl)
        rw [hlw] at hz
        exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) hz
    have hP2 : IsPathFrom G (z :: x t :: S) z p[k - 1] := by
      refine PathAttach.isPathFrom_cons hR (hws.2.2.2.2.2.2 t (by omega)) hznot ?_
      intro w hw hne
      rcases List.mem_cons.mp hw with he | hw
      · exact (hne he).elim
      · obtain ⟨l, hl, _, _, hlw⟩ := hSmem w hw
        rw [← hlw]
        exact WheelSystemBasics.wheelSystemA_no_nbr (hpA p[l] (List.getElem_mem hl))
    have hP2len : pathLength (z :: x t :: S) = k - J + 1 := by
      simp only [pathLength, List.length_cons, hSlen]; omega
    have htake3 : (z :: x t :: S).take 3 = [z, x t, p[J]] := by
      have h1 : S.take 1 = [p[J]] := by rw [List.take_one, hSpath.2.1]; rfl
      simp only [List.take_succ_cons, h1]
    refine ⟨z :: x t :: S, z, p[k - 1],
      Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY v hvX v hvY)),
      ⟨x 0, 0, by omega, rfl⟩, hhub.2.1,
      Thm203Prelim.anticonnected_wheelSystemX hws (t - 1) (by omega),
      hhub.2.2.1, hXY, hP2.1, ?_, ?_, hP2.2.1, hP2.2.2, ?_, Or.inl ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨?_, hzY⟩
        rintro ⟨j, hj, he⟩
        exact (hws.2.2.1 j (by omega)).2 he.symm
      · rcases List.mem_cons.mp hv with rfl | hv
        · refine ⟨?_, hxtnotY⟩
          rintro ⟨j, hj, he⟩
          have := hws.2.1 t (by omega) j (by omega) he
          omega
        · obtain ⟨l, hl, _, _, hlw⟩ := hSmem v hv
          have hvA : v ∈ wheelSystemA G z A₀ x t := by
            rw [← hlw]; exact hpA _ (List.getElem_mem hl)
          refine ⟨?_, ?_⟩
          · rintro ⟨j, hj, he⟩
            exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (he ▸ hvA)
          · intro hvY
            exact Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1
              (j := t) (by omega) hvY hvA
    · rw [hP2len]; omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨fun _ => Or.inl rfl, fun _ => hzX⟩
      · rw [huniqR v hv]
        refine ⟨Or.inr, ?_⟩
        rintro (he | he)
        · rw [he] at hv; exact absurd hv hznot
        · exact he
    · intro v hv
      rw [htake3] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hhub.2.2.2.2.1
      · exact hxtY
      · exact hJY
  · right
    exact parity_oddRun_gap h hp hk3 hkm hP hkeven hkcY hJne hJp hJadj hJmax hoddR hJY hc5

omit [DecidableEq V] [Fintype V] in
/-- **Claims (4)–(9)** (printed pp. 133–135).

PAPER: *"(4) `i` is odd, and `p_i` is `Y`-complete. ... (5) ... (6) ... (7) ...
(8) `x_t` is adjacent to one of `p₁,…,p_k`.  (9) `p_k` is `Y`-complete. ... and again
21.1 applied to `P` implies there is a wheel with hub `Y`."*

The witness below is exactly the path called `P` in the last quoted sentence.  Its fields are
the hypotheses of 21.1 verbatim, with the paper's anticonnected set `X_{t−1}` fixed rather than
hidden behind an existential. -/
theorem endgame_thm211_witness_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : GoodPath G z A₀ x t p)
    (_hopt : (∃ r : List V, GoodPath G z A₀ x t r ∧ SpanY G z A₀ x t Y r) →
      SpanY G z A₀ x t Y p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc3 : SpanY G z A₀ x t Y p)
    (hext : Extended G z A₀ x t p q i s) :
    Thm211Witness G (wheelSystemX x (t - 1)) Y := by
  have := Fintype.ofFinite V
  classical
  have hc2 : Claim2 G x t p := by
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
  obtain ⟨q, i, s, hext, hsupport⟩ := exists_extended_with_support h hp hc2 hc3
  obtain ⟨hiodd, hic⟩ := endgame_claim4_gap h hp hc1 hc3 hext
  have hc5 := endgame_claim5_gap h hp hc2
  rcases endgame_claim6_gap h hp hext hsupport hiodd hic hc5 with hw | ⟨him, hclean⟩
  · exact hw
  obtain ⟨hpref, _, _, _, hi2, hiq, _, _, _⟩ := id hext
  obtain ⟨_, _, hframe, ht, hhub, _, _, _⟩ := id h
  have hws := hhub.1
  have hi3 : 3 ≤ i := by
    have := Nat.odd_iff.mp hiodd
    omega
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hlastC : VertexComplete G p[p.length - 1] (wheelSystemX x (t - 1)) :=
    Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (by omega)
      (WheelSystemBasics.wheelSystemA_no_nbr
        ((hp.2.2.1 _ (List.getElem_mem (by omega))).1))
      ((hp.2.2.1 _ (List.getElem_mem (by omega))).2)
      ((hp.2.2.2 (p.length - 1) (by omega)).mpr (by omega))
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
    apply Nat.find_min hex (show j < Nat.find hex by dsimp [k, l] at hjk; omega)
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
      simp only [List.length_take, List.length_cons]
      omega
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
  have hP := prefix_pathFor211 h hp hk3 hkm hunc hkc hfirst
  have hkeven := hP.even h.1.1.1
  have hother : ∃ v ∈ z :: x (t + 1) :: p.take k,
      v ≠ z ∧ VertexComplete G v Y := by
    have hip : i - 1 < p.length := by omega
    refine ⟨p[i - 1], List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_), ?_, ?_⟩
    · have hiTake : i - 1 < (p.take k).length := by simp only [List.length_take]; omega
      simpa using List.getElem_mem hiTake
    · intro he
      exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
        (he ▸ (hp.2.2.1 _ (List.getElem_mem hip)).1)
    · obtain ⟨hi, hiY⟩ := hic
      rwa [hget (i - 1) hip hi] at hiY
  have hkcY := hP.last_complete h.2.1 rfl hhub.2.2.2.2.1 hhub.2.2.2.2.2.2 hother
  have hnbr := endgame_claim8_gap h hp hext hik hk3 hkm hP hkeven hc5
  rcases endgame_segment_parity_gap h hp hk3 hkm hP hkeven hkcY hnbr hc5 with hw | hrun
  · exact hw
  · exact ⟨_, _, _, hP.disjoint, hP.nonemptyX, hP.nonemptyY, hP.antiX, hP.antiY,
      hP.completeXY, hP.path.1, hP.outside, hP.length, hP.path.2.1, hP.path.2.2,
      hP.completeEnds, Or.inr (Thm212EndgameTools.alternatives_of_oddRun hrun)⟩

omit [DecidableEq V] [Fintype V] in
/-- **Claims (4)–(9) and the concluding paragraph** (printed pp. 133–135), which between them
produce the wheel with hub `Y`:

*"(4) `i` is odd, and `pᵢ` is `Y`-complete.  (5) Let `R` be a path from `x_t` to some vertex
`r`, such that `r` is the unique `X_{t−1}`-complete vertex in `R`, and
`V(R \ x_t) ⊆ A_{t−1} ∪ {p₁,…,p_m}`.  Then `R` is odd, and has length ≥ 3. …  (6) We may assume
that none of `x_{t+1}, p₁,…,p_{i−1}` is `X_{t−1}`-complete, and in particular `i ≤ m`. …
(7) None of `x_{t+1}, p₁,…,p_{k−1}` is `X_{t−1}`-complete, and `k` is odd.  (8) `x_t` is
adjacent to one of `p₁,…,p_k`.  (9) `p_k` is `Y`-complete. …  and again 21.1 applied to `P`
implies there is a wheel with hub `Y`.  This proves 21.2."* -/
theorem endgame [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : Setup G Y z A₀ x t) {p q : List V} {i s : ℕ} (hp : GoodPath G z A₀ x t p)
    (hopt : (∃ r : List V, GoodPath G z A₀ x t r ∧ SpanY G z A₀ x t Y r) →
      SpanY G z A₀ x t Y p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc3 : SpanY G z A₀ x t Y p)
    (hext : Extended G z A₀ x t p q i s) :
    Concl G Y := by
  classical
  have := Fintype.ofFinite V
  have hG : InF7 G := h.1
  obtain ⟨P, p₁, pₙ, hXY, hXne, hYne, hXanti, hYanti, hcomplete,
    hP, hPXY, hlen, hhead, hlast, hXcomplete, halt⟩ :=
    endgame_thm211_witness_gap h hp hopt hc1 hc3 hext
  exact _root_.PaperLib.PerfectGraph.Statements.S21.SPGT.thm_21_1 G hG
    (wheelSystemX x (t - 1)) Y hXY hXne hYne hXanti hYanti hcomplete
    P p₁ pₙ hP hPXY hlen hhead hlast hXcomplete halt

end PaperLib.PerfectGraph.ProofLemmas.Thm212
