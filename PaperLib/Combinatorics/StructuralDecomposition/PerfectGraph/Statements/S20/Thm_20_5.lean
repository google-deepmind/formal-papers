/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_5Part1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S13.Thm_13_6
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathInteriorIn
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ClassLemmas
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.WheelSystemBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Prelim
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203AntipathTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Step3Aux
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.YDiamondTruncation
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm134RegionAux

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_5`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_5Part1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.Statements.S20
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
namespace SPGT
variable {V : Type*} [Fintype V] [DecidableEq V]
open PaperLib.PerfectGraph.ProofLemmas

omit [DecidableEq V] [Fintype V] in
theorem thm_20_5 [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V) (hYsub : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (x : ℕ → V) (t : ℕ) (hpol : IsPolishedYDiamond G z A₀ x (t + 1) Y)
    (ht : 5 ≤ t + 1) :
    ∃ Y' : Set V, Y'.Nonempty ∧ AnticonnectedSet G Y' ∧
      (∀ y ∈ Y', y ∉ A₀ ∧ y ≠ z) ∧
      (Y ⊆ Y' ∨ ¬ VertexComplete G z Y') ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  have key : ∀ Y' : Set V, Y'.Nonempty → AnticonnectedSet G Y' →
      (∀ y ∈ Y', y ∉ A₀ ∧ y ≠ z) → (Y ⊆ Y' ∨ ¬ VertexComplete G z Y') →
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) → False :=
    fun Y' h1 h2 h3 h4 h5 => hcon ⟨Y', h1, h2, h3, h4, h5⟩
  have ht4 : 4 ≤ t := by omega
  obtain ⟨hws, hYne', hYanti', ⟨hzY, hxY⟩, hVC, hnVC, -, hxt1X1', -⟩ := id hpol.1
  have hxt1X1 : VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)) := hxt1X1'
  have hxtXn : ¬ VertexComplete G (x t) (wheelSystemX x (t - 2)) := hpol.2.2.1
  have hxt1noA : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x (t + 1)) a := hpol.2.2.2.1
  have hxtA2 : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x t) a := hpol.2.2.2.2.1
  obtain ⟨q, hqA1, hqxt1, hqxt, bq, hbqA2, hqbq⟩ :
      ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj a (x (t + 1)) ∧ G.Adj a (x t) ∧
        ∃ b ∈ wheelSystemA G z A₀ x (t - 2), G.Adj a b := hpol.2.2.2.2.2
  have hnadj1t : ¬ G.Adj (x (t + 1)) (x t) := YDiamondTruncation.ydiamond_top_nonadj hpol.1
  obtain ⟨-, hinj, hout, ⟨hnb0, hnb1, hA₀nc⟩, hcond2, hcond3, hzadj⟩ := id hws
  have hBerge : Berge G := hG.1.1.1.1
  have hws_t : IsWheelSystem G z A₀ x t :=
    YDiamondTruncation.wheelSystem_truncate hws (by omega) (by omega)
  -- ###  standing facts about `q`
  have hzq : ¬ G.Adj z q := WheelSystemBasics.wheelSystemA_no_nbr hqA1
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h => hxt1noA q h hqxt1.symm
  -- "From the maximality of `A_{t−2}` it follows that `q` is `X_{t−2}`-complete."
  have hqX2 : VertexComplete G q (wheelSystemX x (t - 2)) :=
    Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (by omega) hzq hqnotA2
      ⟨bq, hbqA2, hqbq⟩
  -- "and therefore nonadjacent to `x_{t−1}`"
  have hqx1 : ¬ G.Adj q (x (t - 1)) := by
    intro hadj
    refine WheelSystemBasics.wheelSystemA_no_complete hqA1 ?_
    rintro w ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j (t - 1) with h | h
    · exact hqX2 (x j) ⟨j, by omega, rfl⟩
    · rw [show j = t - 1 from by omega]; exact hadj
  have hqne_z : q ≠ z := fun h =>
    Thm203Prelim.z_notMem_wheelSystemA hws (show t - 1 ≤ t + 1 by omega) (h ▸ hqA1)
  have hqA₀ : q ∉ A₀ := by
    intro h
    refine hA₀nc q h ?_
    intro w hw
    rcases hw with rfl | hw
    · exact hqX2 (x 0) ⟨0, by omega, rfl⟩
    · rw [Set.mem_singleton_iff] at hw; subst hw
      exact hqX2 (x 1) ⟨1, by omega, rfl⟩
  have hQanti : AnticonnectedSet G ({q} : Set V) :=
    Thm134RegionAux.connectedSet_singleton Gᶜ q
  have hQsub : ∀ y ∈ ({q} : Set V), y ∉ A₀ ∧ y ≠ z := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hqA₀, hqne_z⟩
  have hQzn : ¬ VertexComplete G z ({q} : Set V) := fun h => hzq (h q rfl)
  have hQne : ({q} : Set V).Nonempty := ⟨q, rfl⟩
  have hA2conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 2)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hA3subA2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    WheelSystemBasics.wheelSystemA_mono (by omega)
  -- =====================================================================
  -- ###  (1)  `x_{t−1}` has neighbours in `A_{t−3}`.
  -- =====================================================================
  have step1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a := by
    by_contra hno3'
    push Not at hno3'
    have hno3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a := hno3'
    have hx1A2 : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x (t - 1)) a :=
      Thm203Prelim.exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
    obtain ⟨r, hrA2, hqr, hrx1⟩ := middle_vertex hG hframe hws ht4 hxt1X1 hxt1noA hzq
      hqxt1 hqX2 hqx1 hA2conn subset_rfl ⟨bq, hbqA2, hqbq⟩ hx1A2
    exact key ({q} : Set V) hQne hQanti hQsub (Or.inr hQzn)
      (Or.inr (Or.inl ⟨x, step_one_square hG hframe hws ht4 hzq hqA1 hqX2 hqx1 hno3
        hrA2 hqr hrx1⟩))
  -- =====================================================================
  -- ###  the chain `v₁-⋯-v_s` and the re-chosen `R`
  -- =====================================================================
  obtain ⟨a3, ha3⟩ : (wheelSystemA G z A₀ x (t - 3)).Nonempty := by
    obtain ⟨a0, ha0⟩ := hframe.1
    exact ⟨a0, Thm203Prelim.A₀_subset_wheelSystemA' hframe hws (by omega) ha0⟩
  obtain ⟨v, L, w, hLlast, hLA2, hLchain, hqv, hwA3, hLnoq⟩ :=
    exists_attach_chain hA2conn hqnotA2 hA3subA2 ha3 ⟨bq, hbqA2, hqbq⟩
  have hwmem : w ∈ v :: L := List.mem_of_mem_getLast? hLlast
  have hWconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ v :: L}) :=
    ConnectedSetUnionAttach.connectedSet_union hA3conn
      (InducedPathExtraction.connectedSet_setOf_mem_of_isChain hLchain)
      (Or.inl ⟨w, hwA3, hwmem⟩)
  have hWsub : wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ v :: L} ⊆
      wheelSystemA G z A₀ x (t - 2) := by
    rintro y (hy | hy)
    · exact hA3subA2 hy
    · exact hLA2 y hy
  obtain ⟨r, hrW, hqr, hrx1⟩ := middle_vertex hG hframe hws ht4 hxt1X1 hxt1noA hzq
    hqxt1 hqX2 hqx1 hWconn hWsub ⟨v, Or.inr (by simp), hqv⟩
    (by obtain ⟨a, ha, hadj⟩ := step1; exact ⟨a, Or.inl ha, hadj⟩)
  have hrA2 : r ∈ wheelSystemA G z A₀ x (t - 2) := hWsub hrW
  -- =====================================================================
  -- ###  (2)  `q` has neighbours in `A_{t−3}`.
  -- =====================================================================
  have step2 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a := by
    by_contra hnoq'
    push Not at hnoq'
    have hnoq : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj q a := hnoq'
    -- "Then `s ≥ 2` and `r = v₁`."
    have hrnotA3 : r ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hnoq r h hqr
    have hrL : r ∈ v :: L := by
      rcases hrW with h | h
      · exact absurd h hrnotA3
      · exact h
    have hrv : r = v := by
      rcases List.mem_cons.mp hrL with h | h
      · exact h
      · exact absurd hqr (hLnoq r h)
    have hvnotA3 : v ∉ wheelSystemA G z A₀ x (t - 3) := by rw [← hrv]; exact hrnotA3
    have hwL : w ∈ L := by
      rcases List.mem_cons.mp hwmem with h | h
      · exact absurd hwA3 (h.symm ▸ hvnotA3)
      · exact h
    have hLchain' : List.IsChain G.Adj L := hLchain.of_cons
    obtain ⟨v2, L2, hL⟩ : ∃ v2 L2, L = v2 :: L2 := by
      cases L with
      | nil => simp at hwL
      | cons b c => exact ⟨b, c, rfl⟩
    have hvv2 : G.Adj v v2 := by
      have h := hLchain
      rw [hL] at h
      exact h.rel
    have hv2L : v2 ∈ L := by rw [hL]; simp
    have hTconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L}) :=
      ConnectedSetUnionAttach.connectedSet_union hA3conn
        (InducedPathExtraction.connectedSet_setOf_mem_of_isChain hLchain')
        (Or.inl ⟨w, hwA3, hwL⟩)
    have hTsub : wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L} ⊆
        wheelSystemA G z A₀ x (t - 2) := by
      rintro y (hy | hy)
      · exact hA3subA2 hy
      · exact hLA2 y (List.mem_cons_of_mem _ hy)
    have hvnotL : v ∉ L := fun h => hLnoq v h hqv
    -- "Let `Q` be an antipath between `x_{t−1}` and `r` with interior in `X_{t−2}`."
    obtain ⟨Q, hQ, hQint⟩ := Thm203Step3Aux.exists_antipath_to_A2 hws_t ht4 hrA2
    obtain ⟨hQodd, hQmem⟩ :=
      antipath_odd hBerge hws ht4 hzq hqX2 hqx1 hrA2 hqr hrx1 hQ hQint
    have hqnex1 : q ≠ x (t - 1) := by
      intro h
      have hx1nc := hcond3 (t - 1) (by omega) (by omega)
      rw [show t - 1 - 1 = t - 2 from by omega] at hx1nc
      exact hx1nc (h ▸ hqX2)
    have hqnotQ : q ∉ Q := by
      intro hy
      rcases hQmem q hy with h | h | h
      · exact hqnex1 h
      · exact hqnotA2 (by rw [h]; exact hrA2)
      · exact G.irrefl (hqX2 q h)
    have hxt1notQ : x (t + 1) ∉ Q := by
      intro hy
      rcases hQmem _ hy with h | h | h
      · have := hinj (t + 1) le_rfl (t - 1) (by omega) h; omega
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (show t + 1 ≤ t + 1 from le_rfl)
          (show x (t + 1) ∈ wheelSystemA G z A₀ x (t - 2) by rw [h]; exact hrA2)
      · obtain ⟨j, hj, he⟩ := h
        have := hinj (t + 1) le_rfl j (by omega) he; omega
    -- "Hence the antipath `q-x_{t−1}-Q-r-x_{t+1}` is odd with length ≥ 5."
    have hP : IsAntipathFrom G (q :: (Q ++ [x (t + 1)])) q (x (t + 1)) := by
      refine PathAttach.isPathFrom_cons_concat (G := Gᶜ) hQ ?_ ?_ ?_ ?_ hqnotQ hxt1notQ ?_ ?_
      · rw [SimpleGraph.compl_adj]; exact ⟨hqnex1, hqx1⟩
      · rw [SimpleGraph.compl_adj]
        refine ⟨fun h => ?_, fun h => hxt1noA r hrA2 h⟩
        exact Thm203Prelim.x_notMem_wheelSystemA hws (show t + 1 ≤ t + 1 from le_rfl)
          (show x (t + 1) ∈ wheelSystemA G z A₀ x (t - 2) by rw [h]; exact hrA2)
      · intro h; exact not_adj_of_compl_adj h hqxt1
      · intro h
        exact Thm203Prelim.x_notMem_wheelSystemA hws (show t + 1 ≤ t + 1 from le_rfl)
          (show x (t + 1) ∈ wheelSystemA G z A₀ x (t - 1) by rw [← h]; exact hqA1)
      · intro y hy hyne hc
        refine not_adj_of_compl_adj hc ?_
        rcases hQmem y hy with h | h | h
        · exact absurd h hyne
        · rw [h]; exact hqr
        · exact hqX2 y h
      · intro y hy hyne hc
        refine not_adj_of_compl_adj hc ?_
        rcases hQmem y hy with h | h | h
        · rw [h]
          exact hxt1X1 (x (t - 1)) (WheelSystemBasics.self_mem_wheelSystemX x le_rfl)
        · exact absurd h hyne
        · obtain ⟨j, hj, rfl⟩ := h
          exact hxt1X1 (x j) ⟨j, by omega, rfl⟩
    have hPlen : pathLength (q :: (Q ++ [x (t + 1)])) = pathLength Q + 2 := by
      rw [PathAttach.pathLength_cons_append_singleton]
      have hpos : 0 < Q.length := PathBasics.path_length_pos hQ.1
      simp only [pathLength]; omega
    have hPodd : Odd (pathLength (q :: (Q ++ [x (t + 1)]))) := by
      rw [hPlen]; obtain ⟨k, hk⟩ := hQodd; exact ⟨k + 1, by omega⟩
    have hQlen3 : 3 ≤ pathLength Q := by
      obtain ⟨k, hk⟩ := hQodd
      by_contra hlt
      have h1 : pathLength Q = 1 := by omega
      exact not_adj_of_compl_adj
        (PathBasics.isPathFrom_ends_adj_of_length_one (G := Gᶜ) hQ h1) hrx1.symm
    -- "contrary to 13.6 applied in `Ḡ`"
    have hPT : ∀ y ∈ q :: (Q ++ [x (t + 1)]),
        y ∉ wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L} := by
      intro y hy
      rcases PathAttach.mem_cons_append_singleton.mp hy with h | h | h
      · subst h; exact fun hc => hqnotA2 (hTsub hc)
      · rcases hQmem y h with e | e | e
        · rw [e]
          exact fun hc => Thm203Prelim.x_notMem_wheelSystemA hws
            (show t - 1 ≤ t + 1 by omega) (hTsub hc)
        · rw [e]
          rintro (hc | hc)
          · exact hrnotA3 hc
          · exact hvnotL (hrv ▸ hc)
        · obtain ⟨j, hj, rfl⟩ := e
          exact fun hc => Thm203Prelim.x_notMem_wheelSystemA hws
            (show j ≤ t + 1 by omega) (hTsub hc)
      · subst h
        exact fun hc => Thm203Prelim.x_notMem_wheelSystemA hws
          (show t + 1 ≤ t + 1 from le_rfl) (hTsub hc)
    have huT : ∀ a ∈ wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L}, ¬ G.Adj q a := by
      rintro a (ha | ha)
      · exact hnoq a ha
      · exact hLnoq a ha
    have hvT : ∀ a ∈ wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L},
        ¬ G.Adj (x (t + 1)) a := fun a ha => hxt1noA a (hTsub ha)
    have hintT : ∀ y ∈ SPGT.interior (q :: (Q ++ [x (t + 1)])),
        ∃ a ∈ wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L}, G.Adj y a := by
      intro y hy
      obtain ⟨hyP, hy1, hy2⟩ := (PathBasics.mem_interior_iff_of_pathFrom hP).mp hy
      rcases PathAttach.mem_cons_append_singleton.mp hyP with h | h | h
      · exact absurd h hy1
      · rcases hQmem y h with e | e | e
        · obtain ⟨a, ha, hadj⟩ := step1
          exact ⟨a, Or.inl ha, by rw [e]; exact hadj⟩
        · exact ⟨v2, Or.inr hv2L, by rw [e, hrv]; exact hvv2⟩
        · obtain ⟨j, hj, rfl⟩ := e
          obtain ⟨a, ha, hadj⟩ :=
            Thm203Prelim.exists_nbr_wheelSystemA hframe hws (show j ≤ t + 1 by omega)
              (show 1 ≤ t - 3 by omega) (show j ≤ t - 3 + 1 by omega)
          exact ⟨a, Or.inl ha, hadj⟩
      · exact absurd h hy2
    have hlen3 := Thm203AntipathTools.antipath_length_three_of_odd hG.1.1 hTconn hP hPodd
      hqxt1 hPT huT hvT hintT
    rw [hPlen] at hlen3
    omega
  -- "and therefore `r ∈ A_{t−3}`": with `q` having a neighbour in `A_{t−3}`, the path `R`
  -- may be chosen with interior inside `A_{t−3}` itself.
  obtain ⟨r₂, hr₂A3, hqr₂, hr₂x1⟩ := middle_vertex hG hframe hws ht4 hxt1X1 hxt1noA hzq
    hqxt1 hqX2 hqx1 hA3conn hA3subA2 step2 step1
  -- =====================================================================
  -- ###  (3)  `x_{t−1}` is not `X_{t−3}`-complete.
  -- =====================================================================
  have step3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)) := by
    intro hcomp
    refine key ({q} : Set V) hQne hQanti hQsub (Or.inr hQzn) (Or.inl ⟨x, ?_⟩)
    refine ⟨YDiamondTruncation.wheelSystem_truncate hws (by omega) (by omega),
      hQne, hQanti, ⟨?_, ?_⟩, ?_, ?_, by omega, ?_, ?_⟩
    · intro h; rw [Set.mem_singleton_iff] at h; exact hqne_z h.symm
    · intro i hi h
      rw [Set.mem_singleton_iff] at h
      exact Thm203Prelim.x_notMem_wheelSystemA hws (show i ≤ t + 1 by omega)
        (show x i ∈ wheelSystemA G z A₀ x (t - 1) by rw [h]; exact hqA1)
    · intro i hi y hy
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact (hqX2 (x i) ⟨i, by omega, rfl⟩).symm
    · intro hcc; exact hqx1 (hcc q rfl).symm
    · rw [show t - 1 - 2 = t - 3 from by omega]; exact hcomp
    · rw [show t - 1 - 2 = t - 3 from by omega]; exact step1
  -- ###  the hub `Y ∪ {x_{t+1}}`
  have hxt1notY : x (t + 1) ∉ Y := hxY (t + 1) le_rfl
  have hY2anti : AnticonnectedSet G (Y ∪ {x (t + 1)}) :=
    YDiamondTruncation.anticonnected_union_singleton hYanti' hxt1notY hnVC
  have hY2ne : (Y ∪ {x (t + 1)}).Nonempty := hYne.mono Set.subset_union_left
  have hY2sub : ∀ y ∈ Y ∪ {x (t + 1)}, y ∉ A₀ ∧ y ≠ z := by
    rintro y (hy | hy)
    · exact hYsub y hy
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact hout (t + 1) le_rfl
  have hzY2 : z ∉ Y ∪ {x (t + 1)} := by
    rintro (h | h)
    · exact hzY h
    · rw [Set.mem_singleton_iff] at h; exact (hout (t + 1) le_rfl).2 h.symm
  have hxY2 : ∀ i ≤ t, x i ∉ Y ∪ {x (t + 1)} := by
    rintro i hi (h | h)
    · exact hxY i (by omega) h
    · rw [Set.mem_singleton_iff] at h
      have := hinj i (by omega) (t + 1) le_rfl h; omega
  have hVC2 : ∀ i < t, VertexComplete G (x i) (Y ∪ {x (t + 1)}) := by
    rintro i hi y (hy | hy)
    · exact hVC i (by omega) y hy
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact (hxt1X1 (x i) ⟨i, by omega, rfl⟩).symm
  have hnVC2 : ¬ VertexComplete G (x t) (Y ∪ {x (t + 1)}) := fun h =>
    hnadj1t (h (x (t + 1)) (Or.inr rfl)).symm
  -- =====================================================================
  -- ###  (4)  `x_t` has no neighbour in `A_{t−3}`.
  -- =====================================================================
  have step4 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a := by
    intro a ha hadj
    by_cases hxtX3 : VertexComplete G (x t) (wheelSystemX x (t - 3))
    · obtain ⟨x', hx'⟩ := diamond_reindex_drop hframe hws_t ht4 hY2ne hY2anti hzY2 hxY2
        (fun i hi => hVC2 i (by omega)) hnVC2 hxtXn hxtA2 hxtX3 ⟨a, ha, hadj⟩
      exact key (Y ∪ {x (t + 1)}) hY2ne hY2anti hY2sub (Or.inl Set.subset_union_left)
        (Or.inl ⟨x', hx'⟩)
    · obtain ⟨x', hx'⟩ := polished_reindex_shift hframe hws ht4 hYne hYanti hzY hxY hVC
        hnVC hxt1X1 hnadj1t (fun a' ha' => hxt1noA a' (hA3subA2 ha')) step1 step3
        ⟨a, ha, hadj⟩ hxtX3 hzq hqxt1 hqxt hqX2 hqx1 step2
      exact key Y hYne hYanti hYsub (Or.inl subset_rfl) (Or.inr (Or.inr ⟨x', hx'⟩))
  -- =====================================================================
  -- ###  the endgame
  -- =====================================================================
  -- "In particular, `x_t` is not adjacent to `r`.  Since `z-x_t-q-r-x_{t−1}-z` is not an
  --  odd hole it follows that `x_t` is adjacent to `x_{t−1}`."
  have hxtr : ¬ G.Adj (x t) r₂ := fun h => step4 r₂ hr₂A3 h
  have hxtx1 : G.Adj (x t) (x (t - 1)) := by
    by_contra hnadj
    have hxtner : x t ≠ r₂ := fun h =>
      Thm203Prelim.x_notMem_wheelSystemA hws (show t ≤ t + 1 by omega)
        (show x t ∈ wheelSystemA G z A₀ x (t - 3) by rw [h]; exact hr₂A3)
    have hpath : IsPathFrom G [x t, q, r₂] (x t) r₂ :=
      isPathFrom_triple hqxt.symm hqr₂ hxtr hxtner
    have hznotp : z ∉ [x t, q, r₂] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      push Not
      refine ⟨fun h => (hout t (by omega)).2 h.symm, hqne_z.symm, fun h => ?_⟩
      exact Thm203Prelim.z_notMem_wheelSystemA hws (show t - 3 ≤ t + 1 by omega)
        (h.symm ▸ hr₂A3)
    have hx1notp : x (t - 1) ∉ [x t, q, r₂] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      push Not
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := hinj (t - 1) (by omega) t (by omega) h; omega
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (show t - 1 ≤ t + 1 by omega)
          (show x (t - 1) ∈ wheelSystemA G z A₀ x (t - 1) by rw [h]; exact hqA1)
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (show t - 1 ≤ t + 1 by omega)
          (show x (t - 1) ∈ wheelSystemA G z A₀ x (t - 3) by rw [h]; exact hr₂A3)
    have hhole5 : IsHoleList G (x (t - 1) :: z :: [x t, q, r₂]) := by
      refine PrismBasics.isHoleList_of_path_add_two_vertices hpath (by norm_num [pathLength])
        (hzadj t (by omega)) hr₂x1.symm (hzadj (t - 1) (by omega))
        hznotp hx1notp ?_ (fun h => hnadj h.symm) ?_ ?_
      · exact fun h => WheelSystemBasics.wheelSystemA_no_nbr hr₂A3 h
      · intro y hy
        have hyq : y = q := by
          rw [show SPGT.interior [x t, q, r₂] = [q] from rfl] at hy
          simpa using hy
        rw [hyq]; exact hzq
      · intro y hy
        have hyq : y = q := by
          rw [show SPGT.interior [x t, q, r₂] = [q] from rfl] at hy
          simpa using hy
        rw [hyq]; exact fun h => hqx1 h.symm
    have hev := hBerge.1 _ hhole5
    rw [PrismBasics.holeLength_cons_cons z (x (t - 1)) (by simp)] at hev
    rw [show pathLength [x t, q, r₂] = 2 from rfl] at hev
    obtain ⟨k, hk⟩ := hev
    omega
  -- "If `x_t` is `X_{t−3}`-complete, then `x₀,…,x_{t−3},x_{t−1},x_{t−2},x_t` is a polished
  --  `Y ∪ {x_{t+1}}`-diamond of height `t`; while if `x_t` is not `X_{t−3}`-complete, then
  --  `x₀,…,x_{t−3},x_{t−1},x_t` is a `Y ∪ {x_{t+1}}`-square of height `t − 1`."
  by_cases hxtX3 : VertexComplete G (x t) (wheelSystemX x (t - 3))
  · obtain ⟨x', hx'⟩ := polished_reindex' hframe hws_t ht4 hY2ne hY2anti hzY2 hxY2 hVC2
      hnVC2 hxtx1 step4 hzq hqxt hqA1 hqX2 hqx1 step2 step1 step3 hxtX3
    exact key (Y ∪ {x (t + 1)}) hY2ne hY2anti hY2sub (Or.inl Set.subset_union_left)
      (Or.inr (Or.inr ⟨x', hx'⟩))
  · obtain ⟨x', hx'⟩ := square_reindex' hframe hws_t ht4 hY2ne hY2anti hzY2 hxY2 hVC2
      hnVC2 hxtx1 step4 hzq hqxt hqX2 hqx1 step2 step1 step3 hxtX3
    exact key (Y ∪ {x (t + 1)}) hY2ne hY2anti hY2sub (Or.inl Set.subset_union_left)
      (Or.inr (Or.inl ⟨x', hx'⟩))


end SPGT

end PaperLib.PerfectGraph.Statements.S20
