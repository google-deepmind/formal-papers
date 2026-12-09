/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_3Part1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.TriangleCatching
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S17.Thm_17_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_10
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S15.Thm_15_7
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S18.Thm_18_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ReflectionAntihole
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Infra
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.WheelConverse
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OptimalWheelChoice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.FirstTargetInducedPathInConnectedSet
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ClassLemmas
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.WheelSystemBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.YDiamondTruncation
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Prelim
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203AntipathTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Step1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Step3Aux
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Step3CaseB
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Endgame

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_3`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_3Part1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.Thm203Assembly
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
open PaperLib.PerfectGraph.Types.TriangleCatching PaperLib.PerfectGraph.Types.TriangleCatching.SPGT
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- **20.3, step (2), the hat branch of 2.10.**

PAPER (printed pp. 125–126): *"So `X_{t−2}` contains a hat for `C`; that is, there exists
`x_i ∈ X_{t−2}` with no neighbours in `C` except `x_t, z`. …"* — the paragraph running to
*"This proves (2)"*, using 13.6, 15.7, 17.1 and 18.2. -/
theorem step2_hat_case [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (_hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (_hFconn : ConnectedSet G F)
    (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (_hA3F : wheelSystemA G z A₀ x (t - 3) ⊆ F)
    (P : List V) (hP : IsPathFrom G P (x t) (x (t - 1)))
    (hPint : ∀ v ∈ SPGT.interior P, v ∈ F) (hPeven : Even (pathLength P))
    (hPlen : 4 ≤ pathLength P) (_hCh : IsHoleList G (z :: P))
    (h : V) (hhX : h ∈ wheelSystemX x (t - 2))
    (hhat : IsHatForHole G (z :: P) z (x t) h)
    (_hnocommon : ¬ ∃ g ∈ F, G.Adj (x t) g ∧ G.Adj (x (t - 1)) g)
    -- PAPER: *"Let `S` be a path between `x_i` and `x_{t−1}` with interior in `F` … we deduce
    -- that there are at least three `Y`-complete edges in the hole `z-x_i-S-x_{t−1}-z`, and
    -- such that hole is the rim of a wheel with hub `Y`."*  (17.1, 15.7, 18.2)
    (hwheel : VertexComplete G z Y → ∃ C : List V, IsWheel G C Y) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have hBerge : Berge G := hG.1.1.1.1
  have hF5 : InF5 G := hG.1.1
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, ht3, hXc, hAn⟩ := id hd
  have hinj : ∀ j ≤ t, ∀ k ≤ t, x j = x k → j = k := hws.2.1
  have hzadj : ∀ j ≤ t, G.Adj z (x j) := hws.2.2.2.2.2.2
  have hPl : P.length = pathLength P + 1 := PathBasics.length_eq_pathLength_add_one hP.1
  have hxjF : ∀ j ≤ t, x j ∉ F := fun j hj hm =>
    Thm203Prelim.x_notMem_wheelSystemA hws hj (hFsub hm)
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv =>
    WheelSystemBasics.wheelSystemA_no_nbr (hFsub hv)
  have hzF : z ∉ F := fun hm =>
    Thm203Prelim.z_notMem_wheelSystemA hws (show t - 2 ≤ t by omega) (hFsub hm)
  have hYF : ∀ y ∈ Y, y ∉ F := fun y hy hm =>
    Thm203Prelim.Y_notMem_wheelSystemA hVC (show t - 2 < t by omega) hy (hFsub hm)
  have hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F := by
    intro w hw
    by_cases h1 : w = x t
    · exact Or.inl h1
    by_cases h2 : w = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hPint w ((PathBasics.mem_interior_iff_of_pathFrom hP).mpr
      ⟨hw, h1, h2⟩)))
  have hzP : z ∉ P := by
    intro hm
    rcases hPmem z hm with hq | hq | hq
    · exact (hws.2.2.1 t le_rfl).2 hq.symm
    · exact (hws.2.2.1 (t - 1) (by omega)).2 hq.symm
    · exact hzF hq
  -- PAPER: "there exists `x_i ∈ X_{t−2}` with no neighbours in `C` except `x_t, z`"
  obtain ⟨-, -, -, -, hhz, hhxt, hhother⟩ := hhat
  obtain ⟨jh, hjh, hhje⟩ := id hhX
  have hhnez : h ≠ z := by rw [hhje]; exact (hws.2.2.1 jh (by omega)).2
  have hhnext : h ≠ x t := fun hq => G.irrefl (hq ▸ hhxt)
  have hhP : h ∉ P := by
    intro hm
    rcases hPmem h hm with hq | hq | hq
    · exact hhnext hq
    · have := hinj jh (by omega) (t - 1) (by omega) (hhje.symm.trans hq); omega
    · exact hxjF jh (by omega) (by rw [← hhje]; exact hq)
  have hhother' : ∀ v ∈ P, v ≠ x t → ¬ G.Adj h v := by
    intro v hv hvne
    exact hhother v (List.mem_cons_of_mem _ hv)
      (fun hq => hzP (by rw [← hq]; exact hv)) hvne
  -- PAPER: "Hence the path `x_i-x_t-p₁-⋯-p_n-x_{t−1}` is odd and has length ≥ 5"
  have hHp : IsPathFrom G (h :: P) h (x (t - 1)) :=
    PathAttach.isPathFrom_cons hP hhxt hhP hhother'
  have hHlen : (h :: P).length = P.length + 1 := by simp
  have hHodd : Odd (pathLength (h :: P)) := by
    have h1 := PathBasics.pathLength_eq (h :: P)
    obtain ⟨k, hk⟩ := hPeven
    exact ⟨k, by omega⟩
  have hHlen5 : 5 ≤ pathLength (h :: P) := by
    have h1 := PathBasics.pathLength_eq (h :: P); omega
  -- PAPER: "its ends are `Y ∪ {z}`-complete, and no internal vertex is `Y ∪ {z}`-complete,
  -- so by 13.6, `z` is `Y`-complete"
  have hzYC : VertexComplete G z Y := by
    by_contra hznc
    have hXanti : AnticonnectedSet G (Y ∪ {z}) :=
      YDiamondTruncation.anticonnected_union_singleton hYanti hzY hznc
    have hXP : (Y ∪ {z}) ⊆ {v : V | v ∈ (h :: P)}ᶜ := by
      rintro v (hv | hv) hm
      · rcases List.mem_cons.mp hm with hq | hq
        · exact hxY jh (by omega) (by rw [← hhje, ← hq]; exact hv)
        · rcases hPmem v hq with hq' | hq' | hq'
          · exact hxY t le_rfl (by rw [← hq']; exact hv)
          · exact hxY (t - 1) (by omega) (by rw [← hq']; exact hv)
          · exact hYF v hv hq'
      · rw [Set.mem_singleton_iff] at hv
        rcases List.mem_cons.mp hm with hq | hq
        · exact hhnez (by rw [← hq]; exact hv)
        · exact hzP (by rw [← hv]; exact hq)
    have hhC : VertexComplete G h (Y ∪ {z}) := by
      rintro w (hw | hw)
      · rw [hhje]; exact hVC jh (by omega) w hw
      · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact hhz
    have hx1C : VertexComplete G (x (t - 1)) (Y ∪ {z}) := by
      rintro w (hw | hw)
      · exact hVC (t - 1) (by omega) w hw
      · rw [Set.mem_singleton_iff] at hw; rw [hw]
        exact (hzadj (t - 1) (by omega)).symm
    rcases _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hF5 (h :: P) h (x (t - 1))
        hHp hHodd (Y ∪ {z}) hXP hXanti hhC hx1C with hedge | hlen3
    · obtain ⟨u, hu, v, hv, huv, huc, hvc⟩ := hedge
      have hcompl : ∀ w ∈ (h :: P), VertexComplete G w (Y ∪ {z}) →
          w = h ∨ w = x (t - 1) := by
        intro w hw hwc
        have hwz : G.Adj w z := hwc z (Or.inr rfl)
        rcases List.mem_cons.mp hw with hq | hq
        · exact Or.inl hq
        · rcases hPmem w hq with hq' | hq' | hq'
          · exact absurd (show VertexComplete G w Y from fun y hy => hwc y (Or.inl hy))
              (by rw [hq']; exact hnVC)
          · exact Or.inr hq'
          · exact absurd hwz (fun hcon => hzFnadj w hq' hcon.symm)
      have hhx1 : ¬ G.Adj h (x (t - 1)) := by
        refine hhother' (x (t - 1)) (PathBasics.isPathFrom_ends_mem hP).2 ?_
        intro hq
        have := hinj t le_rfl (t - 1) (by omega) hq.symm; omega
      rcases hcompl u hu huc with hu' | hu' <;> rcases hcompl v hv hvc with hv' | hv'
      · rw [hu', hv'] at huv; exact G.irrefl huv
      · rw [hu', hv'] at huv; exact hhx1 huv
      · rw [hu', hv'] at huv; exact hhx1 huv.symm
      · rw [hu', hv'] at huv; exact G.irrefl huv
    · exact absurd hlen3.1 (by omega)
  exact ⟨hzYC, hwheel hzYC⟩

omit [DecidableEq V] [Fintype V] in
/-- **20.3, step (2), the case where `x_t` and `x_{t−1}` have no common neighbour in the
minimal connected set `F`.**

PAPER (printed p. 125), the paragraph running from *"Let `P` be a path between `x_t` and
`x_{t−1}` with interior in `F`, say `x_t-p₁-⋯-p_n-x_{t−1}`"* to *"This proves (2)"*: it uses
2.10 (`X_{t−2}` contains a leap or a hat for the hole `C = z-x_t-P-x_{t−1}-z`), 13.6 twice,
15.7, 17.1 and 18.2, and every branch ends by exhibiting a wheel with hub `Y` together with
`z` being `Y`-complete — that is, 20.3's own conclusion, which contradicts the standing
assumption of the proof. -/
theorem step2_no_common_nbr [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (_hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFconn : ConnectedSet G F)
    (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (_hA3F : wheelSystemA G z A₀ x (t - 3) ⊆ F)
    (hxtF : ∃ f ∈ F, G.Adj (x t) f) (hx1F : ∃ f ∈ F, G.Adj (x (t - 1)) f)
    (hnocommon : ¬ ∃ f ∈ F, G.Adj (x t) f ∧ G.Adj (x (t - 1)) f)
    (_hFmin : ∀ F' : Set V, ConnectedSet G F' → F' ⊆ F →
      wheelSystemA G z A₀ x (t - 3) ⊆ F' →
      (∃ f ∈ F', G.Adj (x t) f) → (∃ f ∈ F', G.Adj (x (t - 1)) f) → F ⊆ F')
    -- PAPER: "Suppose it contains a leap; …"
    (hleapcase : ∀ (P : List V), IsPathFrom G P (x t) (x (t - 1)) →
      (∀ v ∈ SPGT.interior P, v ∈ F) → Even (pathLength P) → 4 ≤ pathLength P →
      IsHoleList G (z :: P) → ∀ a ∈ wheelSystemX x (t - 2), ∀ b ∈ wheelSystemX x (t - 2),
      (IsLeapForHole G (z :: P) z (x t) a b ∨ IsLeapForHole G (z :: P) (x t) z a b) →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y)
    -- PAPER: "So `X_{t−2}` contains a hat for `C`; …"
    (hhatcase : ∀ (P : List V), IsPathFrom G P (x t) (x (t - 1)) →
      (∀ v ∈ SPGT.interior P, v ∈ F) → Even (pathLength P) → 4 ≤ pathLength P →
      IsHoleList G (z :: P) →
      (¬ ∃ g ∈ F, G.Adj (x t) g ∧ G.Adj (x (t - 1)) g) →
      ∀ h ∈ wheelSystemX x (t - 2), IsHatForHole G (z :: P) z (x t) h →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have hBerge : Berge G := hG.1.1.1.1
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, ht3, hXc, hAn⟩ := id hd
  have hinj : ∀ j ≤ t, ∀ k ≤ t, x j = x k → j = k := hws.2.1
  have hzadj : ∀ j ≤ t, G.Adj z (x j) := hws.2.2.2.2.2.2
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := YDiamondTruncation.ydiamond_top_nonadj hd
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    Thm203Prelim.x_notMem_wheelSystemA hws hj
  have hzA2 : z ∉ wheelSystemA G z A₀ x (t - 2) :=
    Thm203Prelim.z_notMem_wheelSystemA hws (by omega)
  have hxF : ∀ j ≤ t, x j ∉ F := fun j hj hmem => hxA2 j hj (hFsub hmem)
  have hzF : z ∉ F := fun hmem => hzA2 (hFsub hmem)
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv =>
    WheelSystemBasics.wheelSystemA_no_nbr (hFsub hv)
  have hx1nc : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 2)) := by
    have h := hws.2.2.2.2.2.1 (t - 1) (by omega) (by omega)
    have he : t - 1 - 1 = t - 2 := by omega
    rwa [he] at h
  have hnetx1 : x t ≠ x (t - 1) := by
    intro h; have := hinj t le_rfl (t - 1) (by omega) h; omega
  -- PAPER: "Let `P` be a path between `x_t` and `x_{t−1}` with interior in `F`."
  obtain ⟨P, hP, hPint⟩ := MinimalConnectedIsPath.exists_path_interior_in hFconn
    (hxF t le_rfl) (hxF (t - 1) (by omega)) hxtF hx1F
  have hP3 : 3 ≤ P.length :=
    MinimalConnectedIsPath.three_le_length_of_not_adj hP hnetx1 hnonadj
  have hPl : P.length = pathLength P + 1 := PathBasics.length_eq_pathLength_add_one hP.1
  -- PAPER: "Hence `P` has length > 2"  (otherwise its middle vertex is a common neighbour)
  have hPne2 : pathLength P ≠ 2 := by
    intro h2
    have h0 : P[0]'(by omega) = x t := PathBasics.getElem_zero_of_head? hP.2.1 (by omega)
    have hl2 : P[2]'(by omega) = x (t - 1) := by
      rw [gidx P (show (2 : ℕ) = P.length - 1 by omega) (by omega) (by omega)]
      exact PathBasics.getElem_last_of_getLast? hP.2.2 (by omega)
    refine hnocommon ⟨P[1]'(by omega), hPint _ ?_, ?_, ?_⟩
    · exact PathBasics.getElem_mem_interior hP.1 (by omega) (by omega) (by omega)
    · have hadj : G.Adj (P[0]'(by omega)) (P[1]'(by omega)) :=
        PathBasics.path_adj_succ hP.1 (i := 0) (by omega)
      rw [h0] at hadj; exact hadj
    · have hadj : G.Adj (P[1]'(by omega)) (P[2]'(by omega)) :=
        PathBasics.path_adj_succ hP.1 (i := 1) (by omega)
      rw [hl2] at hadj; exact hadj.symm
  -- PAPER: "and from the hole `z-x_t-P-x_{t−1}-z` (`= C` say) it follows that `P` is even"
  have hzP : z ∉ P := by
    intro hmem
    have h1 : z ≠ x t := Ne.symm (hws.2.2.1 t le_rfl).2
    have h2 : z ≠ x (t - 1) := Ne.symm (hws.2.2.1 (t - 1) (by omega)).2
    exact hzF (hPint z ((PathBasics.mem_interior_iff_of_pathFrom hP).mpr ⟨hmem, h1, h2⟩))
  have hCh : IsHoleList G (z :: P) :=
    PrismBasics.isHoleList_of_path_add_vertex hP (by omega) (hzadj t le_rfl)
      (hzadj (t - 1) (by omega)) hzP (fun v hv => hzFnadj v (hPint v hv))
  have hClen : holeLength (z :: P) = pathLength P + 2 := by
    simp only [holeLength, List.length_cons]; omega
  have hPeven : Even (pathLength P) := by
    have h := hBerge.1 _ hCh
    rw [hClen] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k - 1, by omega⟩
  have hPlen : 4 ≤ pathLength P := by
    obtain ⟨k, hk⟩ := hPeven
    omega
  -- PAPER: "The only `X_{t−2}`-complete vertices in `C` are `z` and `x_t`, so by 2.10,
  -- `X_{t−2}` contains a leap or a hat for `C`."
  have hXanti : AnticonnectedSet G (wheelSystemX x (t - 2)) :=
    Thm203Prelim.anticonnected_wheelSystemX hws (t - 2) (by omega)
  have hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F := by
    intro w hw
    by_cases h1 : w = x t
    · exact Or.inl h1
    by_cases h2 : w = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hPint w ((PathBasics.mem_interior_iff_of_pathFrom hP).mpr
      ⟨hw, h1, h2⟩)))
  have hcX : ∀ w ∈ (z :: P), w ∉ wheelSystemX x (t - 2) := by
    intro w hw hwX
    obtain ⟨j, hj, hje⟩ := hwX
    rcases List.mem_cons.mp hw with h | h
    · exact (hws.2.2.1 j (by omega)).2 (by rw [← hje, h])
    · rcases hPmem w h with h' | h' | h'
      · have := hinj t le_rfl j (by omega) (by rw [← h', hje]); omega
      · have := hinj (t - 1) (by omega) j (by omega) (by rw [← h', hje]); omega
      · exact hxF j (by omega) (by rw [← hje]; exact h')
  have honly : ∀ w ∈ (z :: P), VertexComplete G w (wheelSystemX x (t - 2)) →
      w = z ∨ w = x t := by
    intro w hw hwc
    rcases List.mem_cons.mp hw with h | h
    · exact Or.inl h
    · rcases hPmem w h with h' | h' | h'
      · exact Or.inr h'
      · exact absurd (by rw [← h']; exact hwc) hx1nc
      · exact absurd (hFsub h') (by
          intro hmem
          exact WheelSystemBasics.wheelSystemA_no_complete hmem hwc)
  have hzc : VertexComplete G z (wheelSystemX x (t - 2)) := by
    rintro v ⟨j, hj, rfl⟩
    exact hzadj j (by omega)
  have hClen4 : 4 < holeLength (z :: P) := by rw [hClen]; omega
  rcases _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_10 G hBerge (wheelSystemX x (t - 2))
      hXanti (z :: P) hCh hcX hClen4 z (x t) (by simp)
      (by simp [(PathBasics.isPathFrom_ends_mem hP).1]) (hzadj t le_rfl)
      hzc hXc honly with hhat | hleap
  · obtain ⟨h, hhX, hhat⟩ := hhat
    exact hhatcase P hP hPint hPeven hPlen hCh hnocommon h hhX hhat
  · obtain ⟨a, haX, b, hbX, hleap⟩ := hleap
    exact hleapcase P hP hPint hPeven hPlen hCh a haX b hbX hleap

omit [DecidableEq V] [Fintype V] in
/-- **20.3, step (2).** -/
theorem step2 [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hstep1 : ¬ ((∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a) ∧
      (∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)))
    (hcontra : ¬ (VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y)) :
    ∃ (q : V) (R : List V) (rn : V), Cond2 G z A₀ x t q R rn := by
  have := Fintype.ofFinite V
  classical
  have hws : IsWheelSystem G z A₀ x t := hd.1
  have hA2conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 2)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hA3A2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    WheelSystemBasics.wheelSystemA_mono (by omega)
  have hxtA2 : ∃ f ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x t) f := hd.2.2.2.2.2.2.2.2
  have hx1A2 : ∃ f ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x (t - 1)) f :=
    Thm203Prelim.exists_nbr_wheelSystemA hframe hws (i := t - 1) (k := t - 2)
      (by omega) (by omega) (by omega)
  -- PAPER: "let `F` be a minimal connected subgraph of `A_{t−2}` including `A_{t−3}` and
  -- containing neighbours of both `x_t` and `x_{t−1}`"
  have hex : ∃ n : ℕ, ∃ F : Set V,
      (ConnectedSet G F ∧ F ⊆ wheelSystemA G z A₀ x (t - 2) ∧
        wheelSystemA G z A₀ x (t - 3) ⊆ F ∧
        (∃ f ∈ F, G.Adj (x t) f) ∧ (∃ f ∈ F, G.Adj (x (t - 1)) f)) ∧ F.ncard = n :=
    ⟨_, wheelSystemA G z A₀ x (t - 2), ⟨hA2conn, subset_rfl, hA3A2, hxtA2, hx1A2⟩, rfl⟩
  obtain ⟨F, ⟨hFconn, hFsub, hA3F, hxtF, hx1F⟩, hFcard⟩ := Nat.find_spec hex
  have hFmin : ∀ F' : Set V, ConnectedSet G F' → F' ⊆ F →
      wheelSystemA G z A₀ x (t - 3) ⊆ F' →
      (∃ f ∈ F', G.Adj (x t) f) → (∃ f ∈ F', G.Adj (x (t - 1)) f) → F ⊆ F' := by
    intro F' hc hsub h3 h1 h2
    have hle : Nat.find hex ≤ F'.ncard :=
      Nat.find_min' hex ⟨F', ⟨hc, hsub.trans hFsub, h3, h1, h2⟩, rfl⟩
    rw [← hFcard] at hle
    have hEq : F' = F := Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
    intro v hv
    rw [hEq]
    exact hv
  -- PAPER: "If `x_t`, `x_{t−1}` have a common neighbour in `F`, then the claim is satisfied
  -- (from the minimality of `F`)"
  by_cases hcom : ∃ f ∈ F, G.Adj (x t) f ∧ G.Adj (x (t - 1)) f
  · obtain ⟨q, hqF, hqt, hqt1⟩ := hcom
    have hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2) := hFsub hqF
    by_cases hqA3 : q ∈ wheelSystemA G z A₀ x (t - 3)
    · -- `q` already lies in `A_{t−3}`: take `R = [q]`, so `A_{t−3} ∪ V(R \ q) = A_{t−3}`
      refine ⟨q, [q], q, hqA2, hqt.symm, hqt1.symm,
        ⟨PathBasics.isPathList_singleton G q, rfl, rfl⟩, ?_, hqA3, ?_⟩
      · intro v hv; rw [List.mem_singleton] at hv; rw [hv]; exact hqA2
      · have hsub : SRset (wheelSystemA G z A₀ x (t - 3)) [q] ⊆
            wheelSystemA G z A₀ x (t - 3) := by
          rintro v (hv | hv)
          · exact hv
          · simp only [List.tail_cons, Set.mem_ofPred_eq, List.not_mem_nil] at hv
        rintro ⟨⟨s, hs, hsa⟩, ⟨s', hs', hs'a⟩⟩
        exact hstep1 ⟨⟨s, hsub hs, hsa⟩, ⟨s', hsub hs', hs'a⟩⟩
    · -- otherwise take for `R` the initial segment of a path of `F` reaching `A_{t−3}`
      obtain ⟨a0, ha0⟩ := hframe.1
      have ha0A3 : a0 ∈ wheelSystemA G z A₀ x (t - 3) :=
        Thm203Prelim.A₀_subset_wheelSystemA' hframe hws (by omega) ha0
      have ha0F : a0 ∈ F := hA3F ha0A3
      have hqnea0 : q ≠ a0 := fun h => hqA3 (by rw [h]; exact ha0A3)
      obtain ⟨P0, hP0, hP0mem⟩ :=
        InducedPathExtraction.exists_isPathFrom_of_connected hFconn hqF ha0F
      obtain ⟨s0, hs0, hs0adj⟩ := exists_adj_tail hP0 hqnea0
      have hvA : ∃ a ∈ F, G.Adj q a := ⟨s0, hP0mem s0 (List.mem_of_mem_tail hs0), hs0adj⟩
      obtain ⟨p, hpFA3, R, hR, hRpos, hRF, hRA3⟩ :=
        FirstTargetInducedPathInConnectedSet.firstTargetInducedPathInConnectedSet G F
          (wheelSystemA G z A₀ x (t - 3)) q hFconn hvA ⟨a0, ha0F, ha0A3⟩ hqA3
      have hqnep : q ≠ p := fun h => hqA3 (by rw [h]; exact hpFA3.2)
      have htailF : ∀ v ∈ R.tail, v ∈ F := by
        intro v hv
        refine hRF v (List.mem_of_mem_tail hv) ?_
        intro hvq
        exact head_notMem_tail hR (by rw [← hvq]; exact hv)
      refine ⟨q, R, p, hqA2, hqt.symm, hqt1.symm, hR, ?_, hpFA3.2, ?_⟩
      · intro v hv
        by_cases h : v = q
        · rw [h]; exact hqA2
        · exact hFsub (hRF v hv h)
      · rintro ⟨hxtn, hx1n⟩
        have hF'conn : ConnectedSet G (SRset (wheelSystemA G z A₀ x (t - 3)) R) :=
          connectedSet_SRset hA3conn hR hpFA3.2 hqnep
        have hF'sub : SRset (wheelSystemA G z A₀ x (t - 3)) R ⊆ F := by
          rintro v (hv | hv)
          · exact hA3F hv
          · exact htailF v hv
        rcases hFmin _ hF'conn hF'sub Set.subset_union_left hxtn hx1n hqF with hv | hv
        · exact hqA3 hv
        · exact head_notMem_tail hR hv
  · refine absurd (step2_no_common_nbr hG hframe hd ht hFconn hFsub hA3F hxtF hx1F hcom hFmin
      (fun P hP hPint hPeven hPlen hCh a haX b hbX hleap =>
        step2_leap_case hG hframe hd ht hFconn hFsub P hP hPint hPeven hPlen hCh a haX b hbX
          hleap)
      (fun P hP hPint hPeven hPlen hCh hnc h hhX hhat =>
        step2_hat_case hG hframe hd ht hFconn hFsub hA3F P hP hPint hPeven hPlen hCh h hhX
          hhat hnc (fun hzYC => step2_hat_wheel hG hframe hd ht hFconn hFsub hA3F P hP hPint
            hPeven hPlen hCh h hhX hhat hnc hzYC))) hcontra

omit [DecidableEq V] [Fintype V] in
/-- **20.3, step (3), the case `x_{t−1}` has a neighbour in `A_{t−3} ∪ V(R \ q)`.**

`hqmin` is the distilled consequence of *"Choose `q`, `R` as in (2) with `R` minimal"*: if `q`
has a neighbour in `A_{t−3}`, then `R` has at most two vertices. -/
theorem caseA [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqt : G.Adj q (x t)) (hqt1 : G.Adj q (x (t - 1)))
    {R : List V} {rn : V} (hR : IsPathFrom G R q rn)
    (hRsub : ∀ v ∈ R, v ∈ wheelSystemA G z A₀ x (t - 2))
    (hrnA3 : rn ∈ wheelSystemA G z A₀ x (t - 3))
    (hqmin : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a → R.length ≤ 2)
    (hno1 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a)
    (hx1SR : ∃ s ∈ SRset (wheelSystemA G z A₀ x (t - 3)) R, G.Adj (x (t - 1)) s)
    (hxtSR : ∀ s ∈ SRset (wheelSystemA G z A₀ x (t - 3)) R, ¬ G.Adj (x t) s)
    (hnone_sq : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y')
    {Q : List V} (hQ : IsAntipathFrom G Q (x (t - 1)) q)
    (hQint : ∀ y ∈ SPGT.interior Q, y ∈ wheelSystemX x (t - 2))
    (hQeven : Even (pathLength Q)) : False := by
  have := Fintype.ofFinite V
  classical
  have hBerge : Berge G := hG.1.1.1.1
  have hF5 : InF5 G := hG.1.1
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, ht3, hXc, hAn⟩ := id hd
  have hinj : ∀ j ≤ t, ∀ k ≤ t, x j = x k → j = k := hws.2.1
  have hzadj : ∀ j ≤ t, G.Adj z (x j) := hws.2.2.2.2.2.2
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := YDiamondTruncation.ydiamond_top_nonadj hd
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hA3A2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    WheelSystemBasics.wheelSystemA_mono (by omega)
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    Thm203Prelim.x_notMem_wheelSystemA hws hj
  have hzA2 : z ∉ wheelSystemA G z A₀ x (t - 2) :=
    Thm203Prelim.z_notMem_wheelSystemA hws (by omega)
  have hX2A2 : ∀ v ∈ wheelSystemX x (t - 2), v ∉ wheelSystemA G z A₀ x (t - 2) := by
    rintro v ⟨j, hj, rfl⟩; exact hxA2 j (by omega)
  have hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hno1 q h hqt1.symm
  -- PAPER: "all neighbours of `x_{t−1}` in `A_{t−3} ∪ V(R \ q)` lie in the interior of `R`,
  -- and in particular `R` has length ≥ 2"
  rcases R with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
  · exact absurd rfl hR.1.1
  · obtain ⟨s, hs, hsadj⟩ := hx1SR
    rcases hs with hs | hs
    · exact hno1 s hs hsadj
    · simp only [List.tail_cons, Set.mem_ofPred_eq, List.not_mem_nil] at hs
  · have hc1 : c1 = rn := by simpa using hR.2.2
    obtain ⟨s, hs, hsadj⟩ := hx1SR
    rcases hs with hs | hs
    · exact hno1 s hs hsadj
    · simp only [List.tail_cons, Set.mem_ofPred_eq, List.mem_singleton] at hs
      exact hno1 s (by rw [hs, hc1]; exact hrnA3) hsadj
  -- ### the main case: `R = q-r₂-r₃-⋯-r_n`
  have hc0 : c0 = q := by simpa using hR.2.1
  subst hc0
  have hnd : (c0 :: c1 :: c2 :: rest).Nodup := PathBasics.path_nodup hR.1
  have hRlen : (c0 :: c1 :: c2 :: rest).length = rest.length + 3 := by simp
  -- the sub-path `r₂-⋯-r_n`
  have hR1 : IsPathFrom G (c1 :: c2 :: rest) c1 rn := by
    refine ⟨?_, rfl, ?_⟩
    · have := PathBasics.isPathList_drop hR.1 (k := 1) (by simp)
      simpa using this
    · simpa using hR.2.2
  have hrnmem : rn ∈ c2 :: rest := by
    have hlast : (c2 :: rest).getLast? = some rn := by simpa using hR.2.2
    exact PathBasics.getLast_mem hlast
  have hc1nern : c1 ≠ rn := by
    intro h
    have h2 : c1 ∈ c2 :: rest := h ▸ hrnmem
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 h2
  -- `S' = A_{t−3} ∪ {r₃,…,r_n}` is `SRset` of the sub-path
  have hS'conn : ConnectedSet G
      (SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)) :=
    connectedSet_SRset hA3conn hR1 hrnA3 hc1nern
  have hS'sub : SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      SRset (wheelSystemA G z A₀ x (t - 3)) (c0 :: c1 :: c2 :: rest) := by
    rintro v (hv | hv)
    · exact Or.inl hv
    · refine Or.inr ?_
      simp only [List.tail_cons, Set.mem_ofPred_eq] at hv ⊢
      exact List.mem_cons_of_mem _ hv
  have hS'A2 : SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      wheelSystemA G z A₀ x (t - 2) := by
    rintro v (hv | hv)
    · exact hA3A2 hv
    · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
      exact hRsub v (by simp [hv])
  have hzS'nadj : ∀ a ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj z a := fun a ha => WheelSystemBasics.wheelSystemA_no_nbr (hS'A2 ha)
  have hzS' : z ∉ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) :=
    fun h => hzA2 (hS'A2 h)
  -- index bookkeeping along `R`
  have hmemidx : ∀ v ∈ c2 :: rest, ∃ i : ℕ,
      ∃ h : i + 2 < (c0 :: c1 :: c2 :: rest).length, (c0 :: c1 :: c2 :: rest)[i + 2] = v := by
    intro v hv
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
    refine ⟨i, ?_, ?_⟩
    · simp only [List.length_cons] at hi ⊢; omega
    · simpa using hiv
  have hqnadj : ∀ v ∈ c2 :: rest, ¬ G.Adj c0 v := by
    intro v hv hadj
    obtain ⟨i, hi, hiv⟩ := hmemidx v hv
    exact PathBasics.path_not_adj_of_gap hR.1 (i := 0) (j := i + 2) (by simp) hi
      (by omega) (by omega) (by rw [hiv]; exact hadj)
  have hr2nadj : ∀ v ∈ rest, ¬ G.Adj c1 v := by
    intro v hv hadj
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
    have hj : i + 3 < (c0 :: c1 :: c2 :: rest).length := by
      simp only [List.length_cons] at hi ⊢; omega
    refine PathBasics.path_not_adj_of_gap hR.1 (i := 1) (j := i + 3) (by simp) hj
      (by omega) (by omega) ?_
    have hh : (c0 :: c1 :: c2 :: rest)[i + 3] = v := by simpa using hiv
    rw [hh]; exact hadj
  have hqr2 : G.Adj c0 c1 := by
    have := PathBasics.path_adj_succ hR.1 (i := 0) (by simp)
    simpa using this
  have hr2r3 : G.Adj c1 c2 := by
    have := PathBasics.path_adj_succ hR.1 (i := 1) (by simp)
    simpa using this
  -- `R` minimal ⟹ `q` has no neighbour in `A_{t−3}`
  have hqnoA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj c0 a := by
    intro a ha hadj
    have := hqmin a ha hadj
    simp only [List.length_cons] at this
    omega
  have hc1A3 : c1 ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hqnoA3 c1 h hqr2
  have hqS' : ∀ a ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj c0 a := by
    rintro a (ha | ha)
    · exact hqnoA3 a ha
    · simp only [List.tail_cons, Set.mem_ofPred_eq] at ha
      exact hqnadj a ha
  -- PAPER: "The antipath `x_t-x_{t−1}-Q-q` is odd"
  have hQp : IsPathFrom Gᶜ Q (x (t - 1)) c0 := hQ
  have hQmem : ∀ y ∈ Q, y = x (t - 1) ∨ y = c0 ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = c0
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQint y
      ((PathBasics.mem_interior_iff_of_pathFrom hQp).mpr ⟨hy, h1, h2⟩)))
  have hxtQ : IsAntipathFrom G (x t :: Q) (x t) c0 := by
    refine PathAttach.isPathFrom_cons (G := Gᶜ) hQp ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]
      refine ⟨fun h => ?_, hnonadj⟩
      have := hinj t le_rfl (t - 1) (by omega) h; omega
    · intro hmem
      rcases hQmem _ hmem with h | h | h
      · have := hinj t le_rfl (t - 1) (by omega) h; omega
      · exact hxA2 t le_rfl (by rw [h]; exact hqA2)
      · obtain ⟨j, hj, hje⟩ := h
        have := hinj t le_rfl j (by omega) hje; omega
    · intro y hy hy1
      rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
      rcases hQmem y hy with h | h | h
      · exact hy1 h
      · exact hn (by rw [h]; exact hqt.symm)
      · exact hn (hXc y h)
  have hxtQodd : Odd (pathLength (x t :: Q)) := by
    have h1 : pathLength (x t :: Q) = Q.length := PathBasics.pathLength_cons _ _
    have h2 : Q.length = pathLength Q + 1 := PathBasics.length_eq_pathLength_add_one hQp.1
    obtain ⟨k, hk⟩ := hQeven
    exact ⟨k, by omega⟩
  -- PAPER: "so `x_{t−1}` has no neighbour in `A_{t−3} ∪ {r₃,…,r_n}`"
  have hx1noS' : ∀ a ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj (x (t - 1)) a := by
    intro a ha hadj
    have hQTS' : ∀ w ∈ (x t :: Q),
        w ∉ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) := by
      intro w hw hwS'
      rcases List.mem_cons.mp hw with h | h
      · exact hxA2 t le_rfl (by rw [← h]; exact hS'A2 hwS')
      · rcases hQmem w h with h' | h' | h'
        · exact hxA2 (t - 1) (by omega) (by rw [← h']; exact hS'A2 hwS')
        · rcases hwS' with hv | hv
          · exact hqA3 (by rw [← h']; exact hv)
          · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
            exact (List.nodup_cons.mp hnd).1
              (by rw [← h']; exact List.mem_cons_of_mem _ hv)
        · obtain ⟨j, hj, hje⟩ := h'
          exact hxA2 j (by omega) (by rw [← hje]; exact hS'A2 hwS')
    have hintS' : ∀ w ∈ SPGT.interior (x t :: Q),
        ∃ b ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest), G.Adj w b := by
      intro w hw
      obtain ⟨hwmem, hwxt, hwq⟩ := (PathBasics.mem_interior_iff_of_pathFrom hxtQ).mp hw
      rcases List.mem_cons.mp hwmem with h | h
      · exact absurd h hwxt
      · rcases hQmem w h with h' | h' | h'
        · exact ⟨a, ha, by rw [h']; exact hadj⟩
        · exact absurd h' hwq
        · obtain ⟨j, hj, hje⟩ := h'
          obtain ⟨b, hb, hbadj⟩ := Thm203Prelim.exists_nbr_wheelSystemA hframe hws
            (i := j) (k := t - 3) (by omega) (by omega) (by omega)
          exact ⟨b, Or.inl hb, by rw [hje]; exact hbadj⟩
    have hintz : ∀ w ∈ SPGT.interior (x t :: Q), G.Adj z w := by
      intro w hw
      obtain ⟨hwmem, hwxt, hwq⟩ := (PathBasics.mem_interior_iff_of_pathFrom hxtQ).mp hw
      rcases List.mem_cons.mp hwmem with h | h
      · exact absurd h hwxt
      · rcases hQmem w h with h' | h' | h'
        · rw [h']; exact hzadj (t - 1) (by omega)
        · exact absurd h' hwq
        · obtain ⟨j, hj, hje⟩ := h'
          rw [hje]; exact hzadj j (by omega)
    rcases Thm203AntipathTools.exists_end_nbr_of_odd_antipath hBerge hS'conn hzS' hzS'nadj
        hxtQ hxtQodd hqt.symm hQTS' hintS' hintz with ⟨b, hb, hbadj⟩ | ⟨b, hb, hbadj⟩
    · exact hxtSR b (hS'sub hb) hbadj
    · exact hqS' b hb hbadj
  -- PAPER: "Hence `r₂` is its only neighbour in `A_{t−3} ∪ V(R \ q)`."
  have hx1r2 : G.Adj (x (t - 1)) c1 := by
    obtain ⟨s, hs, hsadj⟩ := hx1SR
    rcases hs with hs | hs
    · exact absurd hsadj (hno1 s hs)
    · simp only [List.tail_cons, Set.mem_ofPred_eq] at hs
      rcases List.mem_cons.mp hs with h | h
      · rw [← h]; exact hsadj
      · exact absurd hsadj (hx1noS' s (Or.inr h))
  -- PAPER: "So some antipath `Q'` between `x_{t−1}` and `r₂` with interior in `X_{t−2}` is even."
  have hc1A2 : c1 ∈ wheelSystemA G z A₀ x (t - 2) := hRsub c1 (by simp)
  obtain ⟨Q', hQ', hQ'int, hQ'even⟩ :=
    Thm203Step3Aux.exists_even_antipath hG hframe hd ht hno1 hc1A2 hx1r2 hnone_sq
  have hQ'p : IsPathFrom Gᶜ Q' (x (t - 1)) c1 := hQ'
  have hQ'mem : ∀ y ∈ Q', y = x (t - 1) ∨ y = c1 ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = c1
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQ'int y
      ((PathBasics.mem_interior_iff_of_pathFrom hQ'p).mpr ⟨hy, h1, h2⟩)))
  have hzc1 : ¬ G.Adj z c1 := WheelSystemBasics.wheelSystemA_no_nbr hc1A2
  have hznec1 : z ≠ c1 := by
    intro h
    rw [← h] at hc1A2
    exact hzA2 hc1A2
  -- PAPER: "Hence the antipath `x_{t−1}-Q'-r₂-z` is odd."
  have hQ'z : IsAntipathFrom G (Q' ++ [z]) (x (t - 1)) z := by
    refine PathAttach.isPathFrom_concat (G := Gᶜ) hQ'p ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hznec1, hzc1⟩
    · intro hmem
      rcases hQ'mem _ hmem with h | h | h
      · exact (hws.2.2.1 (t - 1) (by omega)).2 h.symm
      · exact hznec1 h
      · obtain ⟨j, hj, hje⟩ := h
        exact (hws.2.2.1 j (by omega)).2 hje.symm
    · intro y hy hyc1
      rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
      rcases hQ'mem y hy with h | h | h
      · exact hn (by rw [h]; exact hzadj (t - 1) (by omega))
      · exact absurd h hyc1
      · obtain ⟨j, hj, hje⟩ := h
        exact hn (by rw [hje]; exact hzadj j (by omega))
  have hQ'pos : 0 < Q'.length := PathBasics.path_length_pos hQ'p.1
  have hQ'zlen : (Q' ++ [z]).length = Q'.length + 1 := by simp
  have hQ'zodd : Odd (pathLength (Q' ++ [z])) := by
    have h1 := PathBasics.pathLength_eq (Q' ++ [z])
    have h2 := PathBasics.pathLength_eq Q'
    obtain ⟨k, hk⟩ := hQ'even
    exact ⟨k, by omega⟩
  have hQ'zS' : ∀ w ∈ (Q' ++ [z]),
      w ∉ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) := by
    intro w hw hwS'
    rcases List.mem_append.mp hw with h | h
    · rcases hQ'mem w h with h' | h' | h'
      · exact hxA2 (t - 1) (by omega) (by rw [← h']; exact hS'A2 hwS')
      · rcases hwS' with hv | hv
        · exact hc1A3 (by rw [← h']; exact hv)
        · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by rw [← h']; exact hv)
      · obtain ⟨j, hj, hje⟩ := h'
        exact hxA2 j (by omega) (by rw [← hje]; exact hS'A2 hwS')
    · rw [List.mem_singleton] at h
      rw [h] at hwS'
      exact hzS' hwS'
  have hQ'zint : ∀ w ∈ SPGT.interior (Q' ++ [z]),
      ∃ b ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest), G.Adj w b := by
    intro w hw
    obtain ⟨hwmem, hwx1, hwz⟩ := (PathBasics.mem_interior_iff_of_pathFrom hQ'z).mp hw
    rcases List.mem_append.mp hwmem with h | h
    · rcases hQ'mem w h with h' | h' | h'
      · exact absurd h' hwx1
      · exact ⟨c2, Or.inr (by simp), by rw [h']; exact hr2r3⟩
      · obtain ⟨j, hj, hje⟩ := h'
        obtain ⟨b, hb, hbadj⟩ := Thm203Prelim.exists_nbr_wheelSystemA hframe hws
          (i := j) (k := t - 3) (by omega) (by omega) (by omega)
        exact ⟨b, Or.inl hb, by rw [hje]; exact hbadj⟩
    · rw [List.mem_singleton] at h
      exact absurd h hwz
  -- PAPER: "so by 13.6 this antipath has length 3, that is, `Q'` has length 2"
  have hlen3 : pathLength (Q' ++ [z]) = 3 :=
    Thm203AntipathTools.antipath_length_three_of_odd hF5 hS'conn hQ'z hQ'zodd
      (hzadj (t - 1) (by omega)).symm hQ'zS' hx1noS' hzS'nadj hQ'zint
  have hQ'l3 : Q'.length = 3 := by
    have h1 := PathBasics.pathLength_eq (Q' ++ [z])
    omega
  -- PAPER: "Let `x_i` be its middle vertex."
  obtain ⟨xi, hxieq⟩ : ∃ v : V, Q'[1]'(by omega) = v := ⟨_, rfl⟩
  have hxiint : xi ∈ SPGT.interior Q' := by
    rw [← hxieq]
    exact PathBasics.getElem_mem_interior hQ'p.1 (by omega) (by omega) (by omega)
  have hxiX2 : xi ∈ wheelSystemX x (t - 2) := hQ'int xi hxiint
  obtain ⟨jx, hjx, hxije⟩ := id hxiX2
  have hQ'0 : Q'[0]'(by omega) = x (t - 1) :=
    PathBasics.getElem_zero_of_head? hQ'p.2.1 (by omega)
  have hQ'2 : Q'[2]'(by omega) = c1 := by
    have hl := PathBasics.getElem_last_of_getLast? hQ'p.2.2 (show 0 < Q'.length by omega)
    simp only [hQ'l3] at hl
    exact hl
  have hx1xi : ¬ G.Adj (x (t - 1)) xi := by
    have hadj01 : Gᶜ.Adj (Q'[0]'(by omega)) (Q'[1]'(by omega)) :=
      PathBasics.path_adj_succ hQ'p.1 (by omega)
    rw [hQ'0, hxieq, SimpleGraph.compl_adj] at hadj01
    exact hadj01.2
  have hxic1 : ¬ G.Adj xi c1 := by
    have hadj12 : Gᶜ.Adj (Q'[1]'(by omega)) (Q'[2]'(by omega)) :=
      PathBasics.path_adj_succ hQ'p.1 (by omega)
    rw [hxieq, hQ'2, SimpleGraph.compl_adj] at hadj12
    exact hadj12.2
  -- PAPER: "Then the connected set `A_{t−3} ∪ V(R \ {r₁,r₂}) ∪ {x_i, x_t, z}` (= `F`)
  -- catches the triangle `{r₁, r₂, x_{t−1}}`"
  have hxiA2 : xi ∉ wheelSystemA G z A₀ x (t - 2) := by
    rw [hxije]; exact hxA2 jx (by omega)
  have hxinex1 : xi ≠ x (t - 1) := by
    rw [hxije]; intro h; have := hinj jx (by omega) (t - 1) (by omega) h; omega
  have hne01 : c0 ≠ c1 := fun h => (List.nodup_cons.mp hnd).1 (by rw [h]; simp)
  have hne0x : c0 ≠ x (t - 1) := by
    intro h; rw [h] at hqA2; exact hxA2 (t - 1) (by omega) hqA2
  have hne1x : c1 ≠ x (t - 1) := by
    intro h; rw [h] at hc1A2; exact hxA2 (t - 1) (by omega) hc1A2
  have htri : IsTriangle G ({c0, c1, x (t - 1)} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨c0, c1, x (t - 1), hne01, hne0x, hne1x, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
        | exact absurd rfl huv
        | exact hqr2
        | exact hqt1
        | exact hqr2.symm
        | exact hqt1.symm
        | exact hx1r2.symm
        | exact hx1r2
  have hzxi : G.Adj z xi := by rw [hxije]; exact hzadj jx (by omega)
  have hxinbrS' : ∃ p ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      G.Adj xi p := by
    obtain ⟨b, hb, hbadj⟩ := Thm203Prelim.exists_nbr_wheelSystemA hframe hws
      (i := jx) (k := t - 3) (by omega) (by omega) (by omega)
    exact ⟨b, Or.inl hb, by rw [hxije]; exact hbadj⟩
  have hFconn : ConnectedSet G
      (((SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ∪ {xi}) ∪ {z}) ∪ {x t}) :=
    ConnectedSetUnionAttach.connectedSet_union_singleton
      (ConnectedSetUnionAttach.connectedSet_union_singleton
        (ConnectedSetUnionAttach.connectedSet_union_singleton hS'conn hxinbrS')
        ⟨xi, Or.inr rfl, hzxi⟩)
      ⟨z, Or.inr rfl, (hzadj t le_rfl).symm⟩
  have hFnotA : ∀ f ∈ (((SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ∪ {xi}) ∪
      {z}) ∪ {x t}), f ≠ c0 ∧ f ≠ c1 ∧ f ≠ x (t - 1) := by
    rintro f (((hf | hf) | hf) | hf)
    · refine ⟨?_, ?_, ?_⟩
      · intro h; rw [h] at hf
        rcases hf with hv | hv
        · exact hqA3 hv
        · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
          exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hv)
      · intro h; rw [h] at hf
        rcases hf with hv | hv
        · exact hc1A3 hv
        · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hv
      · intro h; rw [h] at hf
        exact hxA2 (t - 1) (by omega) (hS'A2 hf)
    · rw [Set.mem_singleton_iff] at hf
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [hf] at h; rw [← h] at hqA2; exact hxiA2 hqA2
      · intro h; rw [hf] at h; rw [← h] at hc1A2; exact hxiA2 hc1A2
      · intro h; rw [hf] at h; exact hxinex1 h
    · rw [Set.mem_singleton_iff] at hf
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [hf] at h; rw [← h] at hqA2; exact hzA2 hqA2
      · intro h; rw [hf] at h; rw [← h] at hc1A2; exact hzA2 hc1A2
      · intro h; rw [hf] at h; exact (hws.2.2.1 (t - 1) (by omega)).2 h.symm
    · rw [Set.mem_singleton_iff] at hf
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [hf] at h; rw [← h] at hqA2; exact hxA2 t le_rfl hqA2
      · intro h; rw [hf] at h; rw [← h] at hc1A2; exact hxA2 t le_rfl hc1A2
      · intro h; rw [hf] at h
        have := hinj t le_rfl (t - 1) (by omega) h; omega
  have hcatch : Catches G
      (((SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ∪ {xi}) ∪ {z}) ∪ {x t})
      ({c0, c1, x (t - 1)} : Set V) := by
    refine ⟨htri, hFconn, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro f hf hfA
      obtain ⟨h1, h2, h3⟩ := hFnotA f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfA
      rcases hfA with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨x t, Or.inr rfl, hqt⟩
      · exact ⟨c2, Or.inl (Or.inl (Or.inl (Or.inr (by simp)))), hr2r3⟩
      · exact ⟨z, Or.inl (Or.inr rfl), (hzadj (t - 1) (by omega)).symm⟩
  have hFsubA : (((SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ∪ {xi}) ∪ {z}) ∪
      {x t}) ⊆ ({c0, c1, x (t - 1)} : Set V)ᶜ := by
    intro f hf hfA
    obtain ⟨h1, h2, h3⟩ := hFnotA f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfA
    rcases hfA with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  -- the three neighbour restrictions printed by the paper
  have hNx1 : ∀ f ∈ (((SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ∪ {xi}) ∪
      {z}) ∪ {x t}), G.Adj (x (t - 1)) f → f = z := by
    rintro f (((hf | hf) | hf) | hf) hadj
    · exact absurd hadj (hx1noS' f hf)
    · rw [Set.mem_singleton_iff] at hf; rw [hf] at hadj; exact absurd hadj hx1xi
    · rw [Set.mem_singleton_iff] at hf; exact hf
    · rw [Set.mem_singleton_iff] at hf; rw [hf] at hadj; exact absurd hadj.symm hnonadj
  have hNc1 : ∀ f ∈ (((SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ∪ {xi}) ∪
      {z}) ∪ {x t}), G.Adj c1 f →
      f ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) := by
    rintro f (((hf | hf) | hf) | hf) hadj
    · exact hf
    · rw [Set.mem_singleton_iff] at hf; rw [hf] at hadj; exact absurd hadj.symm hxic1
    · rw [Set.mem_singleton_iff] at hf; rw [hf] at hadj; exact absurd hadj.symm hzc1
    · rw [Set.mem_singleton_iff] at hf; rw [hf] at hadj
      exact absurd hadj.symm (hxtSR c1 (Or.inr (by simp)))
  -- PAPER: "This contradicts 17.1, since `z` has no neighbour in `A_{t−3} ∪ {r₃}`."
  rcases _root_.PaperLib.PerfectGraph.Statements.S17.SPGT.thm_17_1 G hG
      ({c0, c1, x (t - 1)} : Set V) htri
      (((SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ∪ {xi}) ∪ {z}) ∪ {x t})
      hFsubA hcatch with hrefl | h2
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hAeq, hBF, hRfl⟩ := hrefl
    have hu : x (t - 1) ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hAeq]; simp
    have hv : c1 ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hAeq]; simp
    obtain ⟨bu, hbu, bv, hbv, hadju, hadjv, hadjuv⟩ :=
      reflection_pair hRfl hu hv (Ne.symm hne1x)
    have hbuz : bu = z := hNx1 bu (hBF hbu) hadju
    have hbvS' : bv ∈ SRset (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) :=
      hNc1 bv (hBF hbv) hadjv
    exact hzS'nadj bv hbvS' (by rw [← hbuz]; exact hadjuv)
  · obtain ⟨f, hfF, hfcard⟩ := h2
    have hsub : ∃ v0 : V, (G.neighborSet f ∩ ({c0, c1, x (t - 1)} : Set V)) ⊆ {v0} := by
      rcases hfF with ((hf | hf) | hf) | hf
      · refine ⟨c1, ?_⟩
        rintro u ⟨hu1, hu2⟩
        have hadj : G.Adj f u := hu1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with h | h | h
        · exact absurd (show G.Adj c0 f by rw [← h]; exact hadj.symm) (hqS' f hf)
        · exact h
        · exact absurd (show G.Adj (x (t - 1)) f by rw [← h]; exact hadj.symm)
            (hx1noS' f hf)
      · rw [Set.mem_singleton_iff] at hf
        refine ⟨c0, ?_⟩
        rintro u ⟨hu1, hu2⟩
        have hadj : G.Adj f u := hu1
        rw [hf] at hadj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with h | h | h
        · exact h
        · exact absurd (show G.Adj xi c1 by rw [← h]; exact hadj) hxic1
        · exact absurd (show G.Adj (x (t - 1)) xi by rw [← h]; exact hadj.symm) hx1xi
      · rw [Set.mem_singleton_iff] at hf
        refine ⟨x (t - 1), ?_⟩
        rintro u ⟨hu1, hu2⟩
        have hadj : G.Adj f u := hu1
        rw [hf] at hadj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with h | h | h
        · exact absurd (show G.Adj z c0 by rw [← h]; exact hadj)
            (WheelSystemBasics.wheelSystemA_no_nbr hqA2)
        · exact absurd (show G.Adj z c1 by rw [← h]; exact hadj) hzc1
        · exact h
      · rw [Set.mem_singleton_iff] at hf
        refine ⟨c0, ?_⟩
        rintro u ⟨hu1, hu2⟩
        have hadj : G.Adj f u := hu1
        rw [hf] at hadj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with h | h | h
        · exact h
        · exact absurd (show G.Adj (x t) c1 by rw [← h]; exact hadj)
            (hxtSR c1 (Or.inr (by simp)))
        · exact absurd (show G.Adj (x t) (x (t - 1)) by rw [← h]; exact hadj) hnonadj
    obtain ⟨v0, hsub⟩ := hsub
    have hle := ncard_le_one_of_subset_singleton hsub
    omega

omit [DecidableEq V] [Fintype V] in
theorem assembly [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hnone : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y'))) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have hws : IsWheelSystem G z A₀ x t := hd.1
  have hA2conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 2)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hA3A2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    WheelSystemBasics.wheelSystemA_mono (by omega)
  -- PAPER: the `Y`-square alternative of `hnone`, isolated
  have hnone_sq : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y' := by
    rintro ⟨Y', h1, h2, h3⟩
    exact hnone ⟨Y', h1, h2, Or.inr (Or.inl h3)⟩
  -- PAPER (1): "Not both `x_t` and `x_{t−1}` have neighbours in `A_{t−3}`."
  have step1 : ¬ ((∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a) ∧
      (∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)) := by
    rintro ⟨h1, h2⟩
    obtain ⟨Y', hY'a, hY'sub, x', hx'⟩ :=
      Thm203Step1.exists_diamond_of_both_nbrs hframe hd ht h1 h2
    exact hnone ⟨Y', hY'a, hY'sub, Or.inl ⟨x', hx'⟩⟩
  -- PAPER: "Assume that either `z` is not `Y`-complete or `G` contains no wheel `(C,Y)`."
  by_contra hcontra
  -- PAPER (2), then "Choose `q`, `R` as in (2) with `R` minimal"
  have hex : ∃ n : ℕ, ∃ (q : V) (R : List V) (rn : V),
      Cond2 G z A₀ x t q R rn ∧ R.length = n := by
    obtain ⟨q, R, rn, hc⟩ := step2 hG hframe hd ht step1 hcontra
    exact ⟨R.length, q, R, rn, hc, rfl⟩
  obtain ⟨q, R, rn, hc, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ (q' : V) (R' : List V) (rn' : V),
      Cond2 G z A₀ x t q' R' rn' → R.length ≤ R'.length := by
    intro q' R' rn' h'
    rw [hlen]
    exact Nat.find_min' hex ⟨q', R', rn', h', rfl⟩
  obtain ⟨hqA2, hqt, hqt1, hR, hRsub, hrnA3, hnotboth⟩ := hc
  have hSRsub : SRset (wheelSystemA G z A₀ x (t - 3)) R ⊆ wheelSystemA G z A₀ x (t - 2) := by
    rintro v (hv | hv)
    · exact hA3A2 hv
    · exact hRsub v (List.mem_of_mem_tail hv)
  have hA3SR : wheelSystemA G z A₀ x (t - 3) ⊆ SRset (wheelSystemA G z A₀ x (t - 3)) R :=
    Set.subset_union_left
  -- the distilled form of the minimality of `R`
  have hqmin : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a → R.length ≤ 2 := by
    intro a ha hadj
    have hc2 : Cond2 G z A₀ x t q [q, a] a := by
      refine ⟨hqA2, hqt, hqt1, ⟨PathBasics.isPathList_pair hadj, rfl, by simp⟩, ?_, ha, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with h | h
        · exact h ▸ hqA2
        · rw [List.mem_singleton] at h; exact h ▸ hA3A2 ha
      · have hsub : SRset (wheelSystemA G z A₀ x (t - 3)) [q, a] ⊆
            wheelSystemA G z A₀ x (t - 3) := by
          rintro v (hv | hv)
          · exact hv
          · simp only [List.tail_cons, Set.mem_ofPred_eq, List.mem_singleton] at hv
            exact hv ▸ ha
        rintro ⟨⟨s, hs, hsa⟩, ⟨s', hs', hs'a⟩⟩
        exact step1 ⟨⟨s, hsub hs, hsa⟩, ⟨s', hsub hs', hs'a⟩⟩
    simpa using hmin q [q, a] a hc2
  -- PAPER (3): "`x_{t−1}` has neighbours in `A_{t−3}`."
  have step3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a := by
    by_contra hcon
    push Not at hcon
    have hcon' : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a := hcon
    -- "it follows that `q ∉ A_{t−3}`, and so `R` has length > 0"
    have hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hcon' q h hqt1.symm
    have hqrn : q ≠ rn := fun h => hqA3 (h ▸ hrnA3)
    have hSRconn : ConnectedSet G (SRset (wheelSystemA G z A₀ x (t - 3)) R) :=
      connectedSet_SRset hA3conn hR hrnA3 hqrn
    obtain ⟨s0, hs0, hs0adj⟩ := exists_adj_tail hR hqrn
    have hqSR : ∃ s ∈ SRset (wheelSystemA G z A₀ x (t - 3)) R, G.Adj q s :=
      ⟨s0, Or.inr hs0, hs0adj⟩
    -- "So we may assume some antipath `Q` between `x_{t−1}` and `q` … is even."
    obtain ⟨Q, hQ, hQint, hQeven⟩ :=
      Thm203Step3Aux.exists_even_antipath hG hframe hd ht hcon' hqA2 hqt1.symm hnone_sq
    by_cases hx1 : ∃ s ∈ SRset (wheelSystemA G z A₀ x (t - 3)) R, G.Adj (x (t - 1)) s
    · -- PAPER: "Suppose that `x_{t−1}` has such a neighbour, and so `x_t` does not."
      have hxtSR : ∀ s ∈ SRset (wheelSystemA G z A₀ x (t - 3)) R, ¬ G.Adj (x t) s := by
        intro s hs hadj
        exact hnotboth ⟨⟨s, hs, hadj⟩, hx1⟩
      exact caseA hG hframe hd ht hqA2 hqt hqt1 hR hRsub hrnA3 hqmin hcon' hx1 hxtSR
        hnone_sq hQ hQint hQeven
    · -- PAPER: "So `x_{t−1}` has no neighbours in `A_{t−3} ∪ V(R \ q)`."
      push Not at hx1
      exact hcontra (Thm203Step3CaseB.case_no_nbr hG hframe hd ht hqA2 hqt hqt1
        hSRconn hSRsub hA3SR hqSR hx1 hQ hQint hQeven)
  -- PAPER: "From (3) and the choice of `R` it follows that `x_t` has no neighbours in
  -- `A_{t−3} ∪ V(R \ q)`."
  obtain ⟨a1, ha1A3, ha1adj⟩ := step3
  have hnbr1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a := ⟨a1, ha1A3, ha1adj⟩
  have hxtSR : ∀ s ∈ SRset (wheelSystemA G z A₀ x (t - 3)) R, ¬ G.Adj (x t) s := by
    intro s hs hadj
    exact hnotboth ⟨⟨s, hs, hadj⟩, ⟨a1, hA3SR ha1A3, ha1adj⟩⟩
  have hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hxtSR q (Or.inl h) hqt.symm
  have hqrn : q ≠ rn := fun h => hqA3 (h ▸ hrnA3)
  have hSRconn : ConnectedSet G (SRset (wheelSystemA G z A₀ x (t - 3)) R) :=
    connectedSet_SRset hA3conn hR hrnA3 hqrn
  obtain ⟨s0, hs0, hs0adj⟩ := exists_adj_tail hR hqrn
  have hqSR : ∃ s ∈ SRset (wheelSystemA G z A₀ x (t - 3)) R, G.Adj q s :=
    ⟨s0, Or.inr hs0, hs0adj⟩
  -- "… so by 2.2 applied in `Ḡ`, one of its ends, and hence `q`, has a neighbour in `A_{t−3}`"
  have hqnbr : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b :=
    Thm203Endgame.q_has_nbr_in_A3 hG hframe hd ht hqA2 hqt hqt1
      hSRconn hSRsub hA3SR hqSR hxtSR hnbr1
  have hno : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a :=
    fun a ha => hxtSR a (Or.inl ha)
  -- the final sentence of the printed proof
  obtain ⟨Y', hY'a, hY'sub, hdisj⟩ :=
    Thm203Step1.exists_diamond_endgame hd ht hno hnbr1 ⟨q, hqA2, hqt, hqt1, hqnbr⟩
  rcases hdisj with h | h
  · exact hnone ⟨Y', hY'a, hY'sub, Or.inl h⟩
  · exact hnone ⟨Y', hY'a, hY'sub, Or.inr (Or.inr h)⟩

end PaperLib.PerfectGraph.Thm203Assembly


namespace PaperLib.PerfectGraph.Statements.S20

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem thm_20_3 [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V) (_hYsub : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z)
    (_hYne : Y.Nonempty) (_hYanti : AnticonnectedSet G Y)
    (x : ℕ → V) (t : ℕ) (hdiam : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hnone : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y'))) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  exact PaperLib.PerfectGraph.Thm203Assembly.assembly hG hframe hdiam ht hnone

end SPGT

end PaperLib.PerfectGraph.Statements.S20
