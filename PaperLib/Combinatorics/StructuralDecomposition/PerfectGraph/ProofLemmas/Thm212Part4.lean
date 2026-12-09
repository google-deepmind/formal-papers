/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part3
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
Part 4 of the 6 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part3`.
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
/-- The first case of the middle-vertex analysis in the proof of 21.2(5), printed p. 133.

PAPER: *"Suppose first that `q ∈ {p₁,…,p_m}`; then it follows that `q = p_{m−1}`.  Hence
`q-Q-x_t-p_m` is an even antipath of length `≥ 4`; `q` is its only vertex that is anticomplete
to `A_{t−1}`, and `p_m` is its only vertex that is anticomplete to
`{z, x_{t+1}, p₁,…,p_{m−2}}`.  Since the sets `A_{t−1}`, `{z, x_{t+1}, p₁,…,p_{m−2}}` are each
connected and anticomplete to each other, this contradicts 13.7 applied in `Ḡ`."*

Here `qm` is the paper's `q`, `pm` its `p_m`, and `Q` the odd antipath produced by 13.6. -/
theorem claim5_even_middle_in_path [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V}
    (hp : GoodPath G z A₀ x t p) {pm qm : V} {Q : List V}
    (hpmlast : p.getLast? = some pm)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1)))
    (hxtpm : ¬ G.Adj (x t) pm) (hpmqm : G.Adj pm qm)
    (hqmp : qm ∈ p)
    (hxtqm : G.Adj (x t) qm)
    (hqmnc : ¬ VertexComplete G qm (wheelSystemX x (t - 1)))
    (hQ : IsAntipathFrom G Q (x t) qm) (hQodd : Odd (pathLength Q))
    (hQ3 : 3 ≤ pathLength Q)
    (hQint : ∀ u ∈ SPGT.interior Q, u ∈ wheelSystemX x (t - 1)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hMlt : p.length - 1 < p.length := by omega
  have hpmeq : pm = p[p.length - 1]'hMlt := by
    have hh := hpmlast
    rw [List.getLast?_eq_some_getLast hp.2.1, List.getLast_eq_getElem] at hh
    exact (Option.some.inj hh).symm
  have hppath : IsPathList G p := by
    have hh := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using hh
  have hpnd : p.Nodup := PathBasics.path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hpA1 : ∀ v ∈ p, v ∉ wheelSystemA G z A₀ x (t - 1) := fun v hv => (hp.2.2.1 v hv).2
  have hxt1p : ∀ (j : ℕ) (hj : j < p.length), G.Adj (x (t + 1)) (p[j]'hj) ↔ j = 0 := by
    intro j hj
    have hh := hp.1.2.2 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
    have h0 : (x (t + 1) :: p)[0]'(by simp) = x (t + 1) := rfl
    have hj1 : (x (t + 1) :: p)[j + 1]'(by simp only [List.length_cons]; omega) = p[j]'hj := rfl
    rw [h0, hj1] at hh
    rw [hh]; omega
  -- `A_{t-1}` is nonempty and every `x_j`, `j ≤ t`, has a neighbour in it
  obtain ⟨B, hB0, hBcon, hBadj, hBz, hBX⟩ := hws.2.2.2.2.1 t (by omega) (by omega)
  have hBsub : ∀ v ∈ B, v ∈ wheelSystemA G z A₀ x (t - 1) :=
    fun v hv => WheelSystemBasics.mem_wheelSystemA_of_witness hB0 hBcon hBz hBX hv
  obtain ⟨a0, ha0⟩ := hframe.1
  have hA1ne : (wheelSystemA G z A₀ x (t - 1)).Nonempty := ⟨a0, hBsub a0 (hB0 ha0)⟩
  have hxA : ∀ j ≤ t, ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (x j) a := by
    intro j hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hb : ∃ b ∈ A₀, G.Adj (x j) b := by
        interval_cases j
        · exact hws.2.2.2.1.1
        · exact hws.2.2.2.1.2.1
      obtain ⟨b, hb, hadj⟩ := hb
      exact ⟨b, hBsub b (hB0 hb), hadj⟩
    · obtain ⟨B', hB0', hBcon', hBadj', hBz', hBX'⟩ := hws.2.2.2.2.1 j hj2 (by omega)
      obtain ⟨a, ha, hadj⟩ := WheelSystemBasics.exists_adj_wheelSystemA_of_witness
        (i := j - 1) hB0' hBcon' hBz' hBX' hBadj'
      exact ⟨a, WheelSystemBasics.wheelSystemA_mono (by omega) ha, hadj⟩
  -- `q = p_{m-1}`
  obtain ⟨l, hl, hlq⟩ := List.getElem_of_mem hqmp
  have hdisj0 := (hppath.2.2 l (p.length - 1) hl hMlt).mp (by rw [hlq, ← hpmeq]; exact hpmqm.symm)
  have hlM : l = p.length - 2 := by omega
  have hM2 : 2 ≤ p.length := by omega
  obtain ⟨n, hn⟩ : ∃ n, p.length = n + 2 := ⟨p.length - 2, by omega⟩
  -- the set `{z, x_{t+1}, p₁, …, p_{m−2}}`
  set Yc : Set V := {z, x (t + 1)} ∪ {v : V | v ∈ p.take n} with hYcdef
  have hzxt1 : G.Adj z (x (t + 1)) := hws.2.2.2.2.2.2 (t + 1) le_rfl
  have hzAt : z ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
  have hznotp : ∀ v ∈ p, z ≠ v := fun v hv he => hzAt (he ▸ hpA v hv)
  have hzA1 : z ∉ wheelSystemA G z A₀ x (t - 1) :=
    Thm203Prelim.z_notMem_wheelSystemA hws (i := t - 1) (by omega)
  have hxt1A1 : x (t + 1) ∉ wheelSystemA G z A₀ x (t - 1) :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
  have hmid : IsPathList G (x (t + 1) :: p.take n) := by
    have hh := PathBasics.isPathList_take hp.1 (k := n + 1) (Nat.succ_pos n)
    rw [List.take_succ_cons] at hh
    exact hh
  have hmidF : IsPathFrom G (x (t + 1) :: p.take n) (x (t + 1))
      ((x (t + 1) :: p.take n).getLast (List.cons_ne_nil _ _)) :=
    ⟨hmid, rfl, List.getLast?_eq_some_getLast _⟩
  have hzmid : z ∉ (x (t + 1) :: p.take n) := by
    intro hz
    rcases List.mem_cons.mp hz with he | he
    · exact (hws.2.2.1 (t + 1) le_rfl).2 he.symm
    · exact hznotp z (List.mem_of_mem_take he) rfl
  have hPz : IsPathList G (z :: x (t + 1) :: p.take n) :=
    (PathAttach.isPathFrom_cons hmidF hzxt1 hzmid (by
      intro w hw hwne
      rcases List.mem_cons.mp hw with he | he
      · exact absurd he hwne
      · exact WheelSystemBasics.wheelSystemA_no_nbr (hpA w (List.mem_of_mem_take he)))).1
  have hYcmem : Yc = {v : V | v ∈ (z :: x (t + 1) :: p.take n)} := by
    ext w
    simp only [hYcdef, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, List.mem_cons]
    tauto
  have hYccon : ConnectedSet G Yc := by
    rw [hYcmem]
    exact InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hPz
  -- `A_{t-1}` is anticomplete to `Yc`, and disjoint from it
  have hsep : ∀ a ∈ wheelSystemA G z A₀ x (t - 1), ∀ w ∈ Yc, a ≠ w ∧ ¬ G.Adj a w := by
    intro a ha w hw
    have haAt : a ∈ wheelSystemA G z A₀ x t := WheelSystemBasics.wheelSystemA_mono (by omega) ha
    simp only [hYcdef, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at hw
    rcases hw with (rfl | rfl) | hw
    · exact ⟨fun he => hzA1 (he ▸ ha),
        fun hadj => WheelSystemBasics.wheelSystemA_no_nbr haAt hadj.symm⟩
    · exact ⟨fun he => hxt1A1 (he ▸ ha), fun hadj => hxt1A a ha hadj.symm⟩
    · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
      simp only [List.length_take] at hj
      have hjp : j < p.length := by omega
      have hjw' : (p[j]'hjp) = w := by rw [← hjw, List.getElem_take]
      refine ⟨fun he => hpA1 w (hjw' ▸ List.getElem_mem hjp) (he ▸ ha), fun hadj => ?_⟩
      exact (hp.2.2.2 j hjp).not.mpr (by omega) ⟨a, ha, by rw [hjw']; exact hadj.symm⟩
  -- the antipath `q-Q-x_t-p_m`
  have hpmc' := hpmc
  have hpmAt : pm ∈ wheelSystemA G z A₀ x t := hpmeq ▸ hpA _ (List.getElem_mem hMlt)
  have hpmqmne : pm ≠ qm := fun he => hqmnc (he ▸ hpmc)
  have hpmxt : pm ≠ x t :=
    fun he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega) (he ▸ hpmAt)
  have hQmem : ∀ w ∈ Q, w = x t ∨ w = qm ∨ w ∈ wheelSystemX x (t - 1) := by
    intro w hw
    rcases eq_or_ne w (x t) with he | hwa
    · exact Or.inl he
    rcases eq_or_ne w qm with he | hwb
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (hQint w
        ((PathBasics.mem_interior_iff_of_pathFrom hQ).mpr ⟨hw, hwa, hwb⟩)))
  have hpmQ : pm ∉ Q := by
    intro hmem
    rcases hQmem _ hmem with he | he | he
    · exact hpmxt he
    · exact hpmqmne he
    · obtain ⟨j, hj, hje⟩ := he
      exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (hje ▸ hpmAt)
  have hQrev : IsAntipathFrom G Q.reverse qm (x t) := PathBasics.isAntipathFrom_reverse hQ
  have hAP : IsPathFrom Gᶜ (Q.reverse ++ [pm]) qm pm := by
    refine PathAttach.isPathFrom_concat hQrev
      (SimpleGraph.compl_adj .. |>.mpr ⟨hpmxt, fun hc => hxtpm hc.symm⟩)
      (by simpa using hpmQ) ?_
    intro w hw hwne
    have hw' : w ∈ Q := List.mem_reverse.mp hw
    rcases hQmem w hw' with he | he | he
    · exact absurd he hwne
    · exact fun hc => (SimpleGraph.compl_adj .. |>.mp hc).2 (he ▸ hpmqm)
    · obtain ⟨j, hj, hje⟩ := he
      exact fun hc => (SimpleGraph.compl_adj .. |>.mp hc).2 (hje ▸ hpmc (x j) ⟨j, hj, rfl⟩)
  have hAPlen : pathLength (Q.reverse ++ [pm]) = pathLength Q + 1 := by
    have hQ0 : 0 < Q.length := PathBasics.path_length_pos hQ.1
    simp only [pathLength, List.length_append, List.length_reverse, List.length_singleton]
    omega
  have hAPmem : ∀ w ∈ (Q.reverse ++ [pm]), w = pm ∨ w = x t ∨ w = qm ∨
      w ∈ wheelSystemX x (t - 1) := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases hQmem w (List.mem_reverse.mp hw) with he | he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr he))
    · exact Or.inl (by simpa using hw)
  -- `q` is the only vertex of the antipath anticomplete to `A_{t-1}`
  have hqmA1 : qm ∉ wheelSystemA G z A₀ x (t - 1) := hpA1 qm hqmp
  have hqmno : ¬ ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj qm a := by
    rw [← hlq]
    exact (hp.2.2.2 l hl).not.mpr (by omega)
  have hXuniq : ∀ u ∈ (Q.reverse ++ [pm]),
      (VertexComplete Gᶜ u (wheelSystemA G z A₀ x (t - 1)) ↔ u = qm) := by
    intro u hu
    constructor
    · intro hc
      rcases hAPmem u hu with he | he | he | he
      · exfalso
        obtain ⟨a, ha, hadj⟩ : ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj pm a := by
          rw [hpmeq]; exact (hp.2.2.2 (p.length - 1) hMlt).mpr (by omega)
        exact (SimpleGraph.compl_adj .. |>.mp (he ▸ hc a ha)).2 hadj
      · exfalso
        obtain ⟨a, ha, hadj⟩ := hxA t (by omega)
        exact (SimpleGraph.compl_adj .. |>.mp (he ▸ hc a ha)).2 hadj
      · exact he
      · exfalso
        obtain ⟨j, hj, hje⟩ := he
        obtain ⟨a, ha, hadj⟩ := hxA j (by omega)
        exact (SimpleGraph.compl_adj .. |>.mp (hje ▸ hc a ha)).2 hadj
    · rintro rfl
      intro a ha
      refine SimpleGraph.compl_adj .. |>.mpr ⟨fun he => hqmA1 (he ▸ ha), fun hadj => ?_⟩
      exact hqmno ⟨a, ha, hadj⟩
  -- `p_m` is the only vertex of the antipath anticomplete to `{z, x_{t+1}, p₁,…,p_{m−2}}`
  have hzYc : z ∈ Yc := by simp [hYcdef]
  have hxt1Yc : x (t + 1) ∈ Yc := by simp [hYcdef]
  have hYuniq : ∀ u ∈ (Q.reverse ++ [pm]), (VertexComplete Gᶜ u Yc ↔ u = pm) := by
    intro u hu
    constructor
    · intro hc
      rcases hAPmem u hu with he | he | he | he
      · exact he
      · exfalso
        exact (SimpleGraph.compl_adj .. |>.mp (he ▸ hc z hzYc)).2
          (hws.2.2.2.2.2.2 t (by omega)).symm
      · exfalso
        rcases Nat.eq_zero_or_pos n with hn0 | hn0
        · refine (SimpleGraph.compl_adj .. |>.mp (he ▸ hc (x (t + 1)) hxt1Yc)).2 ?_
          rw [← hlq]
          exact ((hxt1p l hl).mpr (by omega)).symm
        · have hprev : (p[l - 1]'(by omega)) ∈ p.take n := by
            have hlt : l - 1 < (p.take n).length := by
              simp only [List.length_take]; omega
            have hh := List.getElem_mem hlt
            rwa [List.getElem_take] at hh
          refine (SimpleGraph.compl_adj .. |>.mp
            (he ▸ hc (p[l - 1]'(by omega)) (by simp only [hYcdef]; exact Or.inr hprev))).2 ?_
          rw [← hlq]
          exact (hppath.2.2 l (l - 1) hl (by omega)).mpr (by omega)
      · exfalso
        obtain ⟨j, hj, hje⟩ := he
        exact (SimpleGraph.compl_adj .. |>.mp (hje ▸ hc z hzYc)).2
          (hws.2.2.2.2.2.2 j (by omega)).symm
    · rintro rfl
      intro w hw
      simp only [hYcdef, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hw
      rcases hw with (rfl | rfl) | hw
      · exact SimpleGraph.compl_adj .. |>.mpr
          ⟨fun he => hzAt (he ▸ hpmAt),
            fun hadj => WheelSystemBasics.wheelSystemA_no_nbr hpmAt hadj.symm⟩
      · refine SimpleGraph.compl_adj .. |>.mpr ⟨?_, ?_⟩
        · exact fun he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
            (he ▸ hpmAt)
        · rw [hpmeq]
          exact fun hadj => by
            have := (hxt1p (p.length - 1) hMlt).mp hadj.symm
            omega
      · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
        simp only [List.length_take] at hj
        have hjp : j < p.length := by omega
        have hjw' : (p[j]'hjp) = w := by rw [← hjw, List.getElem_take]
        refine SimpleGraph.compl_adj .. |>.mpr ⟨?_, ?_⟩
        · rw [hpmeq, ← hjw']
          exact fun he => by have := hpnd.getElem_inj_iff.mp he; omega
        · rw [hpmeq, ← hjw']
          exact fun hadj => by
            have := (hppath.2.2 (p.length - 1) j hMlt hjp).mp hadj
            omega
  -- 13.7 applied in the complement
  have h137 := PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_7 Gᶜ
    (ClassLemmas.inF5_compl.mpr hGF.1.1)
    (wheelSystemA G z A₀ x (t - 1)) Yc
    (by
      rw [Set.disjoint_left]
      intro a ha hw
      exact (hsep a ha a hw).1 rfl)
    hA1ne ⟨z, hzYc⟩
    (by
      change ConnectedSet (Gᶜ)ᶜ _
      rw [compl_compl]
      exact WheelSystemBasics.connectedSet_wheelSystemA hframe.1)
    (by
      change ConnectedSet (Gᶜ)ᶜ _
      rw [compl_compl]
      exact hYccon)
    (by
      intro a ha w hw
      exact SimpleGraph.compl_adj .. |>.mpr (hsep a ha w hw))
    (Q.reverse ++ [pm]) qm pm hAP.1
    (by
      obtain ⟨dd, hdd⟩ := hQodd
      exact ⟨dd + 1, by omega⟩)
    (by omega)
    hAP.2.1 hAP.2.2 hXuniq hYuniq
  omega

omit [DecidableEq V] [Fintype V] in
/-- The second case of the middle-vertex analysis in the proof of 21.2(5), printed p. 134.

PAPER: *"So `q ∈ A_{t−1}`, and in particular `x_t` is nonadjacent to `p_m, p_{m−1}`.  Let `R'`
be a path between `x_t, p_m` with interior in `{z, x_{t+1}, p₁,…,p_m}`; then
`x_t-R-p_m-R'-x_t` is a hole of length `≥ 6` sharing the vertices `x_t, q, p_m` with the
antihole `q-Q-x_t-p_m-z-q`, contrary to 15.7."*

Here `qm` is the paper's `q`, `pm` its `p_m`, and `Q` the odd antipath produced by 13.6.  The
companion case `q ∈ {p₁,…,p_m}` is discharged by `claim5_even_middle_in_path`.

Two remarks on the printed argument.  First, *"a hole of length ≥ 6"* is exactly *"`R'` has
length ≥ 3"*, and the only middle vertices a length-2 `R'` could have are `p_{m−1}` and
`x_{t+1}`.  The first is excluded by the printed remark *"and in particular `x_t` is
nonadjacent to `p_m, p_{m−1}`"*, which is proved here without circularity: `x_t ∼ p_{m−1}`
makes `z-x_t-p_{m−1}-p_m` an odd path whose ends are `X_{t−1}`-complete and whose internal
vertices are not, so 13.6 (`Thm212Claim5Antipath.exists_odd_antipath`) yields an odd antipath
between `x_t` and `p_{m−1}` with interior in `X_{t−1}`, and `claim5_even_middle_in_path`
applies to it.  Second, the vertex `x_{t+1}` is a possible middle vertex only when `m = 1` and
`x_t` is adjacent to `x_{t+1}`, which is why the hypothesis `hc2` — claim (2) of the printed
proof, available at this point of the paper — is needed: with `m = 1` the vertex `x_s` it
provides is nonadjacent to `p₁ = p_m`, which is `X_{t−1}`-complete, so `s = t` and
`x_t` is nonadjacent to `x_{t+1}`. -/
theorem claim5_even_middle_in_A_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V}
    (hp : GoodPath G z A₀ x t p) (hc2 : Claim2 G x t p) {pm qm : V} {Q : List V}
    (hpmlast : p.getLast? = some pm)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1)))
    (hxtpm : ¬ G.Adj (x t) pm) (hpmqm : G.Adj pm qm)
    (hqmA : qm ∈ wheelSystemA G z A₀ x (t - 1))
    (hxtqm : G.Adj (x t) qm)
    (hqmnc : ¬ VertexComplete G qm (wheelSystemX x (t - 1)))
    (hQ : IsAntipathFrom G Q (x t) qm) (_hQodd : Odd (pathLength Q))
    (hQ3 : 3 ≤ pathLength Q)
    (hQint : ∀ u ∈ SPGT.interior Q, u ∈ wheelSystemX x (t - 1)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hGF.1.1.1.1
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hMlt : p.length - 1 < p.length := by omega
  have hpmeq : pm = p[p.length - 1]'hMlt := by
    have hh := hpmlast
    rw [List.getLast?_eq_some_getLast hp.2.1, List.getLast_eq_getElem] at hh
    exact (Option.some.inj hh).symm
  have hppath : IsPathList G p := by
    have hh := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using hh
  have hpnd : p.Nodup := PathBasics.path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hpA1 : ∀ v ∈ p, v ∉ wheelSystemA G z A₀ x (t - 1) := fun v hv => (hp.2.2.1 v hv).2
  have hxt1p : ∀ (j : ℕ) (hj : j < p.length), G.Adj (x (t + 1)) (p[j]'hj) ↔ j = 0 := by
    intro j hj
    have hh := hp.1.2.2 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
    have h0 : (x (t + 1) :: p)[0]'(by simp) = x (t + 1) := rfl
    have hj1 : (x (t + 1) :: p)[j + 1]'(by simp only [List.length_cons]; omega) = p[j]'hj := rfl
    rw [h0, hj1] at hh
    rw [hh]; omega
  -- basic facts about `z`, `x_t`, `x_{t+1}` and the sets `A`
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro u ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hzxt : G.Adj z (x t) := hws.2.2.2.2.2.2 t (by omega)
  have hzxt1 : G.Adj z (x (t + 1)) := hws.2.2.2.2.2.2 (t + 1) le_rfl
  have hxtnc : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.2.2.2.2.2.1 t (by omega) (by omega)
  have hpmA : pm ∈ wheelSystemA G z A₀ x t := hpmeq ▸ hpA _ (List.getElem_mem hMlt)
  have hqmAt : qm ∈ wheelSystemA G z A₀ x t :=
    WheelSystemBasics.wheelSystemA_mono (by omega) hqmA
  have hpmxt : pm ≠ x t :=
    fun he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega) (he ▸ hpmA)
  have hqmxt : qm ≠ x t :=
    fun he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega) (he ▸ hqmAt)
  have hpmqmne : pm ≠ qm := fun he => hqmnc (he ▸ hpmc)
  have hzpm : ¬ G.Adj z pm := WheelSystemBasics.wheelSystemA_no_nbr hpmA
  have hzqm : ¬ G.Adj z qm := WheelSystemBasics.wheelSystemA_no_nbr hqmAt
  have hzp : ∀ v ∈ p, ¬ G.Adj z v := fun v hv => WheelSystemBasics.wheelSystemA_no_nbr (hpA v hv)
  have hzAt : z ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
  have hznep : ∀ v ∈ p, z ≠ v := fun v hv he => hzAt (he ▸ hpA v hv)
  have hxt1nep : ∀ v ∈ p, x (t + 1) ≠ v :=
    fun v hv he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl (he ▸ hpA v hv)
  -- `x_t` is nonadjacent to `p_{m-1}` (printed: "in particular `x_t` is nonadjacent to
  -- `p_m, p_{m−1}`"), by the same 13.6 step applied to the path `z-x_t-p_{m−1}-p_m`
  have hprev : ∀ (j : ℕ) (hj : j < p.length), j + 2 = p.length → ¬ G.Adj (x t) (p[j]'hj) := by
    intro j hj hjlen hcon
    have hjmem : (p[j]'hj) ∈ p := List.getElem_mem hj
    have hjA : (p[j]'hj) ∈ wheelSystemA G z A₀ x t := hpA _ hjmem
    have hbc : G.Adj (p[j]'hj) pm := by
      rw [hpmeq]
      exact (hppath.2.2 j (p.length - 1) hj hMlt).mpr (by omega)
    have hbX : ¬ VertexComplete G (p[j]'hj) (wheelSystemX x (t - 1)) := by
      intro hcomp
      refine WheelSystemBasics.wheelSystemA_no_complete hjA ?_
      rintro u ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k t with hkt | hkt
      · exact hcomp (x k) ⟨k, by omega, rfl⟩
      · have : k = t := by omega
        rw [this]; exact hcon.symm
    obtain ⟨Q', hQ', hQ'odd, hQ'3, hQ'int⟩ :=
      Thm212Claim5Antipath.exists_odd_antipath (G := G) hGF.1.1
        (Thm203Prelim.anticonnected_wheelSystemX hws (t - 1) (by omega))
        hzxt hcon hbc hxtpm (hzp _ hjmem) hzpm (hznep _ hjmem)
        (fun he => hzAt (he ▸ hpmA)) (fun he => hpmxt he.symm) hzX hpmc hxtnc hbX
        (by rintro ⟨k, hk, he⟩; exact (hws.2.2.1 k (by omega)).2 he.symm)
        (by rintro ⟨k, hk, he⟩; exact absurd (hws.2.1 k (by omega) t (by omega) he.symm) (by omega))
        (by rintro ⟨k, hk, he⟩
            exact Thm203Prelim.x_notMem_wheelSystemA hws (j := k) (by omega) (he ▸ hjA))
        (by rintro ⟨k, hk, he⟩
            exact Thm203Prelim.x_notMem_wheelSystemA hws (j := k) (by omega) (he ▸ hpmA))
    exact claim5_even_middle_in_path h hp hpmlast hpmc hxtpm hbc.symm hjmem hcon hbX
      hQ' hQ'odd hQ'3 hQ'int
  -- when `m = 1`, claim (2) forces the vertex `x_s` it produces to be `x_t`
  have hnotxt1 : p.length = 1 → ¬ G.Adj (x t) (x (t + 1)) := by
    intro hlen1 hadj
    obtain ⟨s, hst, hsx, p₁, hp₁, hsp₁⟩ := hc2
    have hhead : p.head? = some (p[0]'hpne) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpne]
    have hp₁eq : p₁ = pm := by
      rw [hhead] at hp₁
      have h0 : (p[0]'hpne) = pm := by
        rw [hpmeq]
        exact HoleArithmetic.getElem_congr_idx p hpne hMlt (by omega)
      rw [← h0]
      exact (Option.some.inj hp₁).symm
    rw [hp₁eq] at hsp₁
    have hs : s = t := by
      by_contra hsne
      exact hsp₁ (hpmc (x s) ⟨s, by omega, rfl⟩).symm
    rw [hs] at hsx
    exact hsx hadj
  -- the printed path `R'` between `x_t` and `p_m` with interior in `{z, x_{t+1}, p₁,…,p_m}`
  have hSp : ConnectedSet G {v : V | v ∈ p} :=
    InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hppath
  have hS1 : ConnectedSet G ({v : V | v ∈ p} ∪ {x (t + 1)}) :=
    ConnectedSetUnionAttach.connectedSet_union_singleton hSp
      ⟨p[0]'hpne, List.getElem_mem hpne, (hxt1p 0 hpne).mpr rfl⟩
  have hS2 : ConnectedSet G (({v : V | v ∈ p} ∪ {x (t + 1)}) ∪ {z}) :=
    ConnectedSetUnionAttach.connectedSet_union_singleton hS1 ⟨x (t + 1), Or.inr rfl, hzxt1⟩
  have hS3 : ConnectedSet G ((({v : V | v ∈ p} ∪ {x (t + 1)}) ∪ {z}) ∪ {x t}) :=
    ConnectedSetUnionAttach.connectedSet_union_singleton hS2 ⟨z, Or.inr rfl, hzxt.symm⟩
  obtain ⟨R, hR, hRS⟩ := InducedPathExtraction.exists_isPathFrom_of_connected hS3
    (Or.inr rfl) (Or.inl (Or.inl (Or.inl (show pm ∈ p from hpmeq ▸ List.getElem_mem hMlt))))
  have hRmem : ∀ w ∈ R, w = x t ∨ w = z ∨ w = x (t + 1) ∨ w ∈ p := by
    intro w hw
    have := hRS w hw
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at this
    tauto
  have hRpos : 0 < R.length := PathBasics.path_length_pos hR.1
  have hRlt : R.length - 1 < R.length := by omega
  have hR0 : R[0]'hRpos = x t := PathBasics.getElem_zero_of_head? hR.2.1 hRpos
  have hRlast : R[R.length - 1]'hRlt = pm := PathBasics.getElem_last_of_getLast? hR.2.2 hRpos
  have hRnd : R.Nodup := PathBasics.path_nodup hR.1
  -- `q` has no neighbour on `R'` except its two ends
  have hqmadj : ∀ w ∈ R, (G.Adj qm w ↔ (w = x t ∨ w = pm)) := by
    intro w hw
    constructor
    · intro hadj
      rcases hRmem w hw with he | he | he | he
      · exact Or.inl he
      · exact absurd (he ▸ hadj) (fun hc => hzqm hc.symm)
      · exact absurd (he ▸ hadj) (fun hc => hxt1A qm hqmA hc.symm)
      · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem he
        have hjA : (j + 1 = p.length) := (hp.2.2.2 j hj).mp ⟨qm, hqmA, by rw [hjw]; exact hadj.symm⟩
        refine Or.inr ?_
        rw [← hjw, hpmeq, HoleArithmetic.getElem_congr_idx p hj hMlt (by omega)]
    · rintro (rfl | rfl)
      · exact hxtqm.symm
      · exact hpmqm.symm
  have hqmR : qm ∉ R := by
    intro hmem
    rcases hRmem qm hmem with he | he | he | he
    · exact hqmxt he
    · exact hzAt (he ▸ hqmAt)
    · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl (he ▸ hqmAt)
    · exact hpA1 qm he hqmA
  -- `R'` has length ≥ 3, so the hole below has length ≥ 5, hence ≥ 6
  have hRlen4 : 4 ≤ R.length := by
    by_contra hcon
    have hcases : R.length = 1 ∨ R.length = 2 ∨ R.length = 3 := by omega
    rcases hcases with hn | hn | hn
    · refine hpmxt ?_
      rw [← hRlast, HoleArithmetic.getElem_congr_idx R hRlt hRpos (by omega), hR0]
    · refine hxtpm ?_
      have hadj := PathBasics.path_adj_succ hR.1 (i := 0) (by omega)
      rw [hR0] at hadj
      rw [← hRlast, HoleArithmetic.getElem_congr_idx R hRlt
        (show 0 + 1 < R.length by omega) (by omega)]
      exact hadj
    · have h1lt : 1 < R.length := by omega
      have hadj1 : G.Adj (x t) (R[1]'h1lt) := by
        have hadj := PathBasics.path_adj_succ hR.1 (i := 0) (by omega)
        rw [hR0, HoleArithmetic.getElem_congr_idx R (show 0 + 1 < R.length by omega) h1lt rfl]
          at hadj
        exact hadj
      have hadj2 : G.Adj (R[1]'h1lt) pm := by
        have hadj := PathBasics.path_adj_succ hR.1 (i := 1) (by omega)
        rw [HoleArithmetic.getElem_congr_idx R (show 1 + 1 < R.length by omega) hRlt (by omega),
          hRlast] at hadj
        exact hadj
      rcases hRmem _ (List.getElem_mem h1lt) with he | he | he | he
      · have hcon2 : (R[0]'hRpos) = (R[1]'h1lt) := by rw [hR0, he]
        have := hRnd.getElem_inj_iff.mp hcon2
        omega
      · exact hzpm (he ▸ hadj2)
      · rw [he] at hadj1 hadj2
        have hidx := (hxt1p (p.length - 1) hMlt).mp (by rw [← hpmeq]; exact hadj2)
        exact hnotxt1 (by omega) hadj1
      · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem he
        rw [← hjw] at hadj1 hadj2
        have hje : j + 2 = p.length := by
          have := (hppath.2.2 j (p.length - 1) hj hMlt).mp (by rw [← hpmeq]; exact hadj2)
          omega
        exact hprev j hj hje hadj1
  -- the hole `x_t-q-p_m-R'-x_t`
  have hsing : IsPathFrom G [qm] qm qm := ⟨PathBasics.isPathList_singleton G qm, rfl, rfl⟩
  have hhole : IsHoleList G ([qm] ++ R) := by
    refine PathGlue.glue_hole hsing hR (by
      intro w hw
      rw [List.mem_singleton] at hw
      exact hw ▸ hqmR) ?_ (by simp only [List.length_singleton]; omega)
    intro w hw y hy
    rw [List.mem_singleton] at hw
    subst hw
    rw [hqmadj y hy]
    tauto
  -- the antihole `q-Q-x_t-p_m-z-q`
  have hQmem : ∀ w ∈ Q, w = x t ∨ w = qm ∨ w ∈ wheelSystemX x (t - 1) := by
    intro w hw
    rcases eq_or_ne w (x t) with he | hwa
    · exact Or.inl he
    rcases eq_or_ne w qm with he | hwb
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (hQint w
        ((PathBasics.mem_interior_iff_of_pathFrom hQ).mpr ⟨hw, hwa, hwb⟩)))
  have hpmQ : pm ∉ Q := by
    intro hmem
    rcases hQmem _ hmem with he | he | he
    · exact hpmxt he
    · exact hpmqmne he
    · obtain ⟨j, hj, hje⟩ := he
      exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (hje ▸ hpmA)
  have hQrev : IsAntipathFrom G Q.reverse qm (x t) := PathBasics.isAntipathFrom_reverse hQ
  have hAP : IsPathFrom Gᶜ (Q.reverse ++ [pm]) qm pm := by
    refine PathAttach.isPathFrom_concat hQrev
      (SimpleGraph.compl_adj .. |>.mpr ⟨hpmxt, fun hc => hxtpm hc.symm⟩)
      (by simpa using hpmQ) ?_
    intro w hw hwne
    have hw' : w ∈ Q := List.mem_reverse.mp hw
    rcases hQmem w hw' with he | he | he
    · exact absurd he hwne
    · exact fun hc => (SimpleGraph.compl_adj .. |>.mp hc).2 (he ▸ hpmqm)
    · obtain ⟨j, hj, hje⟩ := he
      exact fun hc => (SimpleGraph.compl_adj .. |>.mp hc).2 (hje ▸ hpmc (x j) ⟨j, hj, rfl⟩)
  have hzsing : IsPathFrom Gᶜ [z] z z := ⟨PathBasics.isPathList_singleton Gᶜ z, rfl, rfl⟩
  have hzR : z ∉ (Q.reverse ++ [pm]) := by
    intro hmem
    rcases List.mem_append.mp hmem with hw | hw
    · rcases hQmem z (List.mem_reverse.mp hw) with he | he | he
      · exact (hws.2.2.1 t (by omega)).2 he.symm
      · exact hzAt (he ▸ hqmAt)
      · obtain ⟨j, hj, hje⟩ := he
        exact (hws.2.2.1 j (by omega)).2 hje.symm
    · exact hzAt ((by simpa using hw : z = pm) ▸ hpmA)
  have hanti : IsHoleList Gᶜ ([z] ++ (Q.reverse ++ [pm])) := by
    refine PathGlue.glue_hole hzsing hAP (by
      intro w hw
      rw [List.mem_singleton] at hw
      exact hw ▸ hzR) ?_ ?_
    · intro w hw y hy
      rw [List.mem_singleton] at hw
      subst hw
      constructor
      · intro hadj
        rcases List.mem_append.mp hy with hw | hw
        · rcases hQmem y (List.mem_reverse.mp hw) with he | he | he
          · exact absurd (he ▸ (SimpleGraph.compl_adj .. |>.mp hadj).2) (fun hc => hc hzxt)
          · exact Or.inl ⟨rfl, he⟩
          · obtain ⟨j, hj, hje⟩ := he
            exact absurd (SimpleGraph.compl_adj .. |>.mp hadj).2
              (fun hc => hc (hje ▸ hws.2.2.2.2.2.2 j (by omega)))
        · exact Or.inr ⟨rfl, by simpa using hw⟩
      · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
        · exact SimpleGraph.compl_adj .. |>.mpr ⟨fun he => hzAt (he ▸ hqmAt), hzqm⟩
        · exact SimpleGraph.compl_adj .. |>.mpr ⟨fun he => hzAt (he ▸ hpmA), hzpm⟩
    · have hQlen : 0 < Q.length := PathBasics.path_length_pos hQ.1
      have := PathBasics.pathLength_eq Q
      simp only [List.length_singleton, List.length_append, List.length_reverse]
      omega
  -- 15.7
  have h157 := _root_.PaperLib.PerfectGraph.Statements.S15.SPGT.thm_15_7 G hGF.1
    ([qm] ++ R) ([z] ++ (Q.reverse ++ [pm])) hhole
    (by simp only [holeLength, List.length_append, List.length_singleton]; omega)
    hanti
    (by
      have := PathBasics.pathLength_eq Q
      simp only [holeLength, List.length_append, List.length_singleton, List.length_reverse]
      omega)
  have hxtR : x t ∈ R := by rw [← hR0]; exact List.getElem_mem hRpos
  have hpmR : pm ∈ R := by rw [← hRlast]; exact List.getElem_mem hRlt
  have hxtQ : x t ∈ Q := PathBasics.head_mem hQ.2.1
  have hqmQ : qm ∈ Q := PathBasics.getLast_mem hQ.2.2
  have hsub3 : ({x t, qm, pm} : Set V) ⊆
      ({w : V | w ∈ ([qm] ++ R)} ∩ {w : V | w ∈ ([z] ++ (Q.reverse ++ [pm]))}) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    refine ⟨?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
      List.mem_reverse] <;> rcases hw with rfl | rfl | rfl
    · exact Or.inr hxtR
    · exact Or.inl rfl
    · exact Or.inr hpmR
    · exact Or.inr (Or.inl hxtQ)
    · exact Or.inr (Or.inl hqmQ)
    · exact Or.inr (Or.inr rfl)
  have hcard3 : ({x t, qm, pm} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨x t, qm, pm, Ne.symm hqmxt, Ne.symm hpmxt, Ne.symm hpmqmne, rfl⟩
  have := Set.ncard_le_ncard hsub3 (Set.toFinite _)
  omega

omit [DecidableEq V] [Fintype V] in
/-- The parity assertion of 21.2(5), pp. 133–134.

PAPER: *"Let `R` be a path from `x_t` to some vertex `r`, such that `r` is the unique
`X_{t−1}`-complete vertex in `R`, and `V(R \ x_t) ⊆ A_{t−1} ∪ {p₁,…,p_m}`.  Then `R` is odd
… For assume that `R` is even.  Then the path `z-x_t-R-r` is odd, and its ends are
`X_{t−1}`-complete, and its internal vertices are not, so by 13.6, it has length 3, that is,
`R` has length 2.  Let `q` be the middle vertex of `R`. … Suppose first that
`q ∈ {p₁,…,p_m}`; then it follows that `q = p_{m−1}` … contradicts 13.7 applied in the
complement.  So `q ∈ A_{t−1}` … contrary to 15.7.  So `R` is odd."* -/
theorem claim5_odd_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V}
    (hp : GoodPath G z A₀ x t p) (hc2 : Claim2 G x t p) {R : List V} {r : V}
    (hR : IsPathFrom G R (x t) r)
    (huniq : ∀ v ∈ R, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = r)
    (hin : ∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p) :
    Odd (pathLength R) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hGF.1.1.1.1
  by_contra hnodd
  have heven : Even (pathLength R) := Nat.not_odd_iff_even.mp hnodd
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hMlt : p.length - 1 < p.length := by omega
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hRA : ∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x t := by
    intro v hv hvne
    rcases hin v hv hvne with hh | hh
    · exact WheelSystemBasics.wheelSystemA_mono (by omega) hh
    · exact hpA v hh
  have hxtnc : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.2.2.2.2.2.1 t (by omega) (by omega)
  have hRpath := hR.1
  have hRpos : 0 < R.length := PathBasics.path_length_pos hRpath
  have hR0 : R[0]'hRpos = x t := PathBasics.getElem_zero_of_head? hR.2.1 hRpos
  have hxtmem : x t ∈ R := PathBasics.head_mem hR.2.1
  have hrmem : r ∈ R := PathBasics.getLast_mem hR.2.2
  have hrc : VertexComplete G r (wheelSystemX x (t - 1)) := (huniq r hrmem).mpr rfl
  have hrne : r ≠ x t := fun he => hxtnc (he ▸ hrc)
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro u ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hzadj : ∀ v ∈ R, v ≠ x t → ¬ G.Adj z v :=
    fun v hv hne => WheelSystemBasics.wheelSystemA_no_nbr (hRA v hv hne)
  have hznR : z ∉ R := by
    intro hz
    rcases eq_or_ne z (x t) with he | hne
    · exact (hws.2.2.1 t (by omega)).2 he.symm
    · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (hRA z hz hne)
  have hzxt : G.Adj z (x t) := hws.2.2.2.2.2.2 t (by omega)
  have hL : IsPathFrom G (z :: R) z r :=
    PathAttach.isPathFrom_cons hR hzxt hznR (fun v hv hne => hzadj v hv hne)
  have hLlen : pathLength (z :: R) = pathLength R + 1 := by
    rw [PathBasics.pathLength_cons, PathBasics.pathLength_eq]; omega
  have hLodd : Odd (pathLength (z :: R)) := by
    obtain ⟨d, hd⟩ := heven; exact ⟨d, by omega⟩
  have hXP : wheelSystemX x (t - 1) ⊆ {v : V | v ∈ (z :: R)}ᶜ := by
    rintro u ⟨j, hj, rfl⟩ hmem
    simp only [Set.mem_ofPred_eq] at hmem
    rcases List.mem_cons.mp hmem with he | hmem
    · exact (hws.2.2.1 j (by omega)).2 he
    · rcases eq_or_ne (x j) (x t) with he | hne
      · have := hws.2.1 j (by omega) t (by omega) he; omega
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (hRA _ hmem hne)
  have h136 := PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hGF.1.1 (z :: R) z r hL hLodd
    (wheelSystemX x (t - 1)) hXP
    (Thm203Prelim.anticonnected_wheelSystemX hws (t - 1) (by omega)) hzX hrc
  rcases h136 with ⟨u, hu, v, hv, hedge⟩ | ⟨h3, c, d, hcd, Q, hQ, hQodd, hQint⟩
  · have hcomp : ∀ w ∈ (z :: R), VertexComplete G w (wheelSystemX x (t - 1)) →
        w = z ∨ w = r := by
      intro w hw hwc
      rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      · exact Or.inr ((huniq w hw).mp hwc)
    have hzr : ¬ G.Adj z r := hzadj r hrmem hrne
    rcases hcomp u hu hedge.2.1 with rfl | rfl <;> rcases hcomp v hv hedge.2.2 with he | he
    · exact G.irrefl (he ▸ hedge.1)
    · exact hzr (he ▸ hedge.1)
    · exact hzr (he ▸ hedge.1).symm
    · exact G.irrefl (he ▸ hedge.1)
  · -- `pathLength (z :: R) = 3`, so `R = [x t, qm, r]`
    have hRlen : R.length = 3 := by
      rw [hLlen] at h3
      have := PathBasics.pathLength_eq R
      omega
    obtain ⟨a, b, e, rfl⟩ : ∃ a b e, R = [a, b, e] := List.length_eq_three.mp hRlen
    have hax : a = x t := by simpa using hR0
    have hint : SPGT.interior (z :: [a, b, e]) = [a, b] := rfl
    rw [hint] at hcd
    have hca : c = a := by injection hcd with h1 h2; exact h1.symm
    have hdb : d = b := by
      injection hcd with h1 h2; injection h2 with h3 h4; exact h3.symm
    rw [hca, hdb] at hQ
    have hnd : ([a, b, e] : List V).Nodup := PathBasics.path_nodup hRpath
    have hab : a ≠ b := by simp at hnd; tauto
    have hbe : b ≠ e := by simp at hnd; tauto
    have hre : r = e := by
      have := PathBasics.getElem_last_of_getLast? hR.2.2
        (show 0 < ([a, b, e] : List V).length by simp)
      simpa using this.symm
    have hbmem : b ∈ ([a, b, e] : List V) := by simp
    have hqmnc : ¬ VertexComplete G b (wheelSystemX x (t - 1)) := by
      intro hc
      exact hbe (by rw [(huniq b hbmem).mp hc, hre])
    have hxtqm : G.Adj a b := by
      have := PathBasics.path_adj_succ hRpath (i := 0) (by simp)
      simpa using this
    -- `Q` has length `≥ 3`
    have hQpos : 0 < Q.length := PathBasics.path_length_pos hQ.1
    have hQ3 : 3 ≤ pathLength Q := by
      obtain ⟨dd, hdd⟩ := hQodd
      by_contra hcon
      have hQ2 : Q.length = 2 := by
        have := PathBasics.pathLength_eq Q
        omega
      have hd0 : Q[0]'(by omega) = a := PathBasics.getElem_zero_of_head? hQ.2.1 (by omega)
      have hd1 : Q[1]'(by omega) = b := by
        have hh := PathBasics.getElem_last_of_getLast? hQ.2.2 (show 0 < Q.length by omega)
        rw [HoleArithmetic.getElem_congr_idx Q (show 1 < Q.length by omega)
          (show Q.length - 1 < Q.length by omega) (by omega)]
        exact hh
      have hadjc := PathBasics.path_adj_succ hQ.1 (i := 0) (by omega)
      rw [hd0, HoleArithmetic.getElem_congr_idx Q (show 0 + 1 < Q.length by omega)
        (show 1 < Q.length by omega) rfl, hd1] at hadjc
      exact (SimpleGraph.compl_adj .. |>.mp hadjc).2 hxtqm
    -- `p_m` and its properties
    have hMlt' : p.length - 1 < p.length := hMlt
    have hpmA : (p[p.length - 1]'hMlt) ∈ wheelSystemA G z A₀ x t := hpA _ (List.getElem_mem hMlt)
    have hpmc : VertexComplete G (p[p.length - 1]'hMlt) (wheelSystemX x (t - 1)) :=
      Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
        (WheelSystemBasics.wheelSystemA_no_nbr hpmA)
        (hp.2.2.1 _ (List.getElem_mem hMlt)).2
        ((hp.2.2.2 (p.length - 1) hMlt).mpr (by omega))
    have hxtpm : ¬ G.Adj a (p[p.length - 1]'hMlt) := by
      intro hadj
      refine WheelSystemBasics.wheelSystemA_no_complete hpmA ?_
      rintro u ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j t with hjt | hjt
      · exact hpmc (x j) ⟨j, by omega, rfl⟩
      · have hjt' : j = t := by omega
        rw [hjt', ← hax]; exact hadj.symm
    have hplast : p.getLast? = some (p[p.length - 1]'hMlt) := by
      rw [List.getLast?_eq_some_getLast hp.2.1, List.getLast_eq_getElem]
    -- `p_m` is adjacent to `q`
    have hpmb : G.Adj (p[p.length - 1]'hMlt) b := by
      by_contra hnadj
      have hpmne_a : (p[p.length - 1]'hMlt) ≠ a :=
        fun he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
          (show x t ∈ wheelSystemA G z A₀ x t by rw [← hax, ← he]; exact hpmA)
      have hpmne_b : (p[p.length - 1]'hMlt) ≠ b := fun he => hqmnc (he ▸ hpmc)
      have hQmem : ∀ w ∈ Q, w = a ∨ w = b ∨ w ∈ wheelSystemX x (t - 1) := by
        intro w hw
        rcases eq_or_ne w a with he | hwa
        · exact Or.inl he
        rcases eq_or_ne w b with he | hwb
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (hQint w
            ((PathBasics.mem_interior_iff_of_pathFrom hQ).mpr ⟨hw, hwa, hwb⟩)))
      have hpmQ : (p[p.length - 1]'hMlt) ∉ Q := by
        intro hmem
        rcases hQmem _ hmem with he | he | he
        · exact hpmne_a he
        · exact hpmne_b he
        · obtain ⟨j, hj, hje⟩ := he
          exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (hje ▸ hpmA)
      have hsing : IsPathFrom Gᶜ [p[p.length - 1]'hMlt] (p[p.length - 1]'hMlt)
          (p[p.length - 1]'hMlt) := ⟨PathBasics.isPathList_singleton _ _, rfl, rfl⟩
      have hcross : ∀ w ∈ ([p[p.length - 1]'hMlt] : List V), ∀ v ∈ Q,
          (Gᶜ.Adj w v ↔ (w = (p[p.length - 1]'hMlt) ∧ v = a) ∨
            (w = (p[p.length - 1]'hMlt) ∧ v = b)) := by
        intro w hw v hv
        rw [List.mem_singleton] at hw
        subst hw
        constructor
        · intro hadj
          rcases hQmem v hv with he | he | he
          · exact Or.inl ⟨rfl, he⟩
          · exact Or.inr ⟨rfl, he⟩
          · exfalso
            obtain ⟨j, hj, hje⟩ := he
            exact (SimpleGraph.compl_adj .. |>.mp hadj).2 (hje ▸ hpmc (x j) ⟨j, hj, rfl⟩)
        · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
          · exact SimpleGraph.compl_adj .. |>.mpr ⟨hpmne_a, fun hc => hxtpm hc.symm⟩
          · exact SimpleGraph.compl_adj .. |>.mpr ⟨hpmne_b, hnadj⟩
      have hhole : IsHoleList Gᶜ ([p[p.length - 1]'hMlt] ++ Q) :=
        PathGlue.glue_hole hsing hQ (by
          intro w hw
          rw [List.mem_singleton] at hw
          exact hw ▸ hpmQ) hcross (by
          have := PathBasics.pathLength_eq Q
          simp only [List.length_singleton]
          omega)
      obtain ⟨w2, hw2⟩ := hBerge.2 _ hhole
      simp only [holeLength, List.length_append, List.length_singleton] at hw2
      obtain ⟨dd, hdd⟩ := hQodd
      have hql := PathBasics.pathLength_eq Q
      omega
    rw [hax] at hxtqm hxtpm hQ
    rcases hin b hbmem (fun he => hab (by rw [hax, he])) with hbA | hbp
    · exact claim5_even_middle_in_A_gap h hp hc2 hplast hpmc hxtpm hpmb hbA hxtqm hqmnc hQ hQodd
        hQ3 hQint
    · exact claim5_even_middle_in_path h hp hplast hpmc hxtpm hpmb hbp hxtqm hqmnc hQ hQodd hQ3
          hQint

omit [DecidableEq V] [Fintype V] in
/-- Claim 21.2(5), pp. 133–134.
PAPER: "Then `R` is odd, and has length ≥ 3." The argument uses 13.6,
13.7 in the complement, and the hole–antihole intersection bound 15.7. -/
theorem endgame_claim5_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V}
    (hp : GoodPath G z A₀ x t p) (hc2 : Claim2 G x t p) :
    OddReturnPaths G z A₀ x t p := by
  classical
  have := Fintype.ofFinite V
  intro R r hR huniq hin
  have hodd := claim5_odd_gap h hp hc2 hR huniq hin
  refine ⟨hodd, ?_⟩
  obtain ⟨hG, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  by_contra hlt
  have hlen1 : pathLength R = 1 := by
    obtain ⟨d, hd⟩ := hodd
    omega
  have hRlen : R.length = 2 := by
    have := PathBasics.pathLength_eq R
    omega
  have hR0 : R[0]'(by omega) = x t := PathBasics.getElem_zero_of_head? hR.2.1 (by omega)
  have hR1 : R[1]'(by omega) = r := by
    have := PathBasics.getElem_last_of_getLast? hR.2.2 (show 0 < R.length by omega)
    simpa only [hRlen] using this
  have hrne : r ≠ x t := by
    rw [← hR0, ← hR1]
    exact fun he => by simpa using (PathBasics.path_nodup hR.1).getElem_inj_iff.mp he
  have hrmem : r ∈ R := PathBasics.getLast_mem hR.2.2
  have hrc : VertexComplete G r (wheelSystemX x (t - 1)) := (huniq r hrmem).mpr rfl
  have hadj : G.Adj (x t) r := by
    have := PathBasics.path_adj_succ hR.1 (i := 0) (by omega)
    simpa only [hR0, hR1] using this
  have hrct : VertexComplete G r (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩
    by_cases hjt : j = t
    · exact (hjt ▸ hadj).symm
    · exact hrc (x j) ⟨j, by omega, rfl⟩
  rcases hin r hrmem hrne with hrA | hrp
  · exact WheelSystemBasics.wheelSystemA_no_complete hrA hrc
  · exact WheelSystemBasics.wheelSystemA_no_complete (hp.2.2.1 r hrp).1 hrct

omit [DecidableEq V] [Fintype V] in
/-- The last part of 21.2(6), printed p. 134.

PAPER: *"Now assume that `x_{t+1}` is `X_{t−1}`-complete.  Since `x_{t+1}` is nonadjacent to
`x_s` it follows `s = t`.  Let `R` be a path between `x_t, p_m` with interior in `A_{t−1}`.
By (5), `R` is odd, and so the path `x_{t+1}-p₁-⋯-p_i-x_t-R-p_m` is odd, of length `≥ 5`, its
ends are `X_{t−1}`-complete, and its internal vertices are not, contrary to 13.6."*

`hnone` is the first half of (6), already proved: none of `p₁,…,p_{i−1}` (the entries
`q[l]` with `l + 2 ≤ i`) is `X_{t−1}`-complete. -/
theorem claim6_hub_not_complete_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : GoodPath G z A₀ x t p) (hext : Extended G z A₀ x t p q i s)
    (hip : i ≤ p.length)
    (hnone : ∀ l, l + 2 ≤ i → ∀ hl : l < q.length,
      ¬ VertexComplete G q[l] (wheelSystemX x (t - 1)))
    (hc5 : OddReturnPaths G z A₀ x t p) :
    ¬ VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)) := by
  have := Fintype.ofFinite V
  classical
  intro hxc
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  obtain ⟨hpref, hq, hqAt, hcov, hi2, hiq, hst, hsnone, hcover⟩ := id hext
  have hiodd : Odd i := extended_index_odd h hext
  have hi3 : 3 ≤ i := by obtain ⟨d, hd⟩ := hiodd; omega
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hppath : IsPathList G p := by
    have := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using this
  have hnd : p.Nodup := PathBasics.path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hpnotA : ∀ v ∈ p, v ∉ wheelSystemA G z A₀ x (t - 1) := fun v hv => (hp.2.2.1 v hv).2
  have hpq : p.length ≤ q.length := hpref.length_le
  have hqp : ∀ (l : ℕ) (hl : l < p.length), q[l]'(by omega) = p[l]'hl := fun l hl =>
    (hpref.getElem hl).symm
  have hxtnotp : x t ∉ p := fun hm =>
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega) (hpA _ hm)
  have hxt1notp : x (t + 1) ∉ p := by
    have := PathBasics.path_nodup hp.1
    exact (List.nodup_cons.mp this).1
  have hxtnotX : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.2.2.2.2.2.1 t (by omega) (by omega)
  -- `s = t`
  have hi1q : i - 1 < q.length := by omega
  have hwhole : i < (x (t + 1) :: q).length := by simp; omega
  have helem : (x (t + 1) :: q)[i] = q[i - 1] := by
    cases i with
    | zero => omega
    | succ i => rfl
  have hspi : G.Adj (x s) q[i - 1] := by
    obtain ⟨w, hw, hsw⟩ := hcover s hst
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact (hsnone w hw hsw).elim
    · have he : w = (x (t + 1) :: q)[i] := by simpa using hw
      simpa only [he, helem] using hsw
  have hsplit : (x (t + 1) :: q).take i = x (t + 1) :: q.take (i - 1) := by
    obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    subst hi'; simp
  have hxt1take : x (t + 1) ∈ (x (t + 1) :: q).take i := by
    rw [hsplit]; exact List.mem_cons_self ..
  have hmemtake : ∀ l, l + 2 ≤ i → ∀ hl : l < q.length, q[l] ∈ (x (t + 1) :: q).take i := by
    intro l hli hl
    rw [hsplit]
    refine List.mem_cons_of_mem _ ?_
    have hlen : l < (q.take (i - 1)).length := by simp only [List.length_take]; omega
    have := List.getElem_mem hlen
    rwa [List.getElem_take] at this
  have hsteq : s = t := by
    by_contra hne
    exact hsnone _ hxt1take (hxc (x s) ⟨s, by omega, rfl⟩).symm
  rw [hsteq] at hsnone hspi
  -- `p_i` is not `X_{t-1}`-complete
  have hinotX : ¬ VertexComplete G q[i - 1] (wheelSystemX x (t - 1)) := by
    intro hcon
    refine WheelSystemBasics.wheelSystemA_no_complete
      (hqAt q[i - 1] (List.getElem_mem hi1q)) ?_
    rintro w ⟨j, hj, rfl⟩
    by_cases hjs : j = t
    · exact (hjs ▸ hspi).symm
    · exact hcon (x j) ⟨j, by omega, rfl⟩
  have hi1p : i - 1 < p.length := by omega
  have hinotX' : ¬ VertexComplete G (p[i - 1]'hi1p) (wheelSystemX x (t - 1)) := by
    rw [← hqp (i - 1) hi1p]; exact hinotX
  have hspi' : G.Adj (x t) (p[i - 1]'hi1p) := by rw [← hqp (i - 1) hi1p]; exact hspi
  -- `p_m` is `X_{t-1}`-complete
  have hMp : p.length - 1 < p.length := by omega
  have hpmc : VertexComplete G (p[p.length - 1]'hMp) (wheelSystemX x (t - 1)) :=
    Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
      (WheelSystemBasics.wheelSystemA_no_nbr (hpA _ (List.getElem_mem hMp)))
      (hpnotA _ (List.getElem_mem hMp))
      ((hp.2.2.2 (p.length - 1) hMp).mpr (by omega))
  -- (5) forbids short returns to `p_m`
  have hnadjm : ∀ (l : ℕ) (hl : l < p.length),
      (¬ VertexComplete G (p[l]'hl) (wheelSystemX x (t - 1))) → l ≠ p.length - 1 →
      G.Adj (x t) (p[l]'hl) → G.Adj (p[l]'hl) (p[p.length - 1]'hMp) → False := by
    intro l hl hlc hlne hadj hadj2
    have hpair : IsPathFrom G [p[l]'hl, p[p.length - 1]'hMp] (p[l]'hl) (p[p.length - 1]'hMp) :=
      ⟨PathBasics.isPathList_pair hadj2, rfl, rfl⟩
    have hnotmem : x t ∉ [p[l]'hl, p[p.length - 1]'hMp] := by
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he
      · exact hxtnotp (he ▸ List.getElem_mem hl)
      · exact hxtnotp (he ▸ List.getElem_mem hMp)
    have htri : IsPathFrom G [x t, p[l]'hl, p[p.length - 1]'hMp] (x t)
        (p[p.length - 1]'hMp) := by
      refine PathAttach.isPathFrom_cons hpair hadj hnotmem ?_
      intro w hw hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with he | he
      · exact (hne he).elim
      · subst he
        intro hcon
        -- `x_t` adjacent to `p_m` contradicts (5)
        have hpair2 : IsPathFrom G [x t, p[p.length - 1]'hMp] (x t) (p[p.length - 1]'hMp) :=
          ⟨PathBasics.isPathList_pair hcon, rfl, rfl⟩
        have hu2 : ∀ v ∈ [x t, p[p.length - 1]'hMp],
            VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[p.length - 1]'hMp := by
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · refine ⟨fun hc => (hxtnotX hc).elim, fun he => ?_⟩
            exact absurd (he ▸ List.getElem_mem hMp) hxtnotp
          · exact ⟨fun _ => rfl, fun _ => hpmc⟩
        have hin2 : ∀ v ∈ [x t, p[p.length - 1]'hMp], v ≠ x t →
            v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
          intro v hv hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inr (List.getElem_mem hMp)
        have := (hc5 _ _ hpair2 hu2 hin2).2
        norm_num [pathLength] at this
    have hu : ∀ v ∈ [x t, p[l]'hl, p[p.length - 1]'hMp],
        VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[p.length - 1]'hMp := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · refine ⟨fun hc => (hxtnotX hc).elim, fun he => ?_⟩
        exact absurd (he ▸ List.getElem_mem hMp) hxtnotp
      · refine ⟨fun hc => (hlc hc).elim, fun he => ?_⟩
        exact absurd (hnd.getElem_inj_iff.mp he) hlne
      · exact ⟨fun _ => rfl, fun _ => hpmc⟩
    have hin : ∀ v ∈ [x t, p[l]'hl, p[p.length - 1]'hMp], v ≠ x t →
        v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
      intro v hv hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inr (List.getElem_mem hl)
      · exact Or.inr (List.getElem_mem hMp)
    have hodd := (hc5 _ _ htri hu hin).1
    norm_num [pathLength] at hodd
  -- `i + 2 ≤ p.length`
  have hilt : i < p.length := by
    rcases Nat.lt_or_ge i p.length with hlt | hge
    · exact hlt
    · exfalso
      have hie : i - 1 = p.length - 1 := by omega
      exact hinotX' (by rw [HoleArithmetic.getElem_congr_idx p hi1p hMp hie]; exact hpmc)
  have hile : i + 2 ≤ p.length := by
    rcases Nat.lt_or_ge (i + 1) p.length with hlt | hge
    · omega
    · exfalso
      have hie : i = p.length - 1 := by omega
      refine hnadjm (i - 1) hi1p hinotX' (by omega) hspi' ?_
      have hadj := PathBasics.path_adj_succ hppath (i := i - 1) (by omega)
      have he2 : i - 1 + 1 = p.length - 1 := by omega
      rwa [HoleArithmetic.getElem_congr_idx p (by omega) hMp he2] at hadj
  -- the return path `R` between `x_t` and `p_m` with interior in `A_{t-1}`
  have hxtA1 : x t ∉ wheelSystemA G z A₀ x (t - 1) :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
  have hpmA1 : (p[p.length - 1]'hMp) ∉ wheelSystemA G z A₀ x (t - 1) :=
    hpnotA _ (List.getElem_mem hMp)
  have hxtnbr : ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (x t) a :=
    Thm203Prelim.exists_nbr_wheelSystemA hframe hws (i := t) (k := t - 1)
      (by omega) (by omega) (by omega)
  have hpmnbr : ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (p[p.length - 1]'hMp) a :=
    (hp.2.2.2 (p.length - 1) hMp).mpr (by omega)
  obtain ⟨R, hRpath, hRint⟩ := MinimalConnectedIsPath.exists_path_interior_in
    (F := wheelSystemA G z A₀ x (t - 1))
    (WheelSystemBasics.connectedSet_wheelSystemA hframe.1) hxtA1 hpmA1 hxtnbr hpmnbr
  have hRdec : ∀ v ∈ R, v = x t ∨ v = p[p.length - 1]'hMp ∨
      v ∈ wheelSystemA G z A₀ x (t - 1) := by
    intro v hv
    by_cases h1 : v = x t
    · exact Or.inl h1
    by_cases h2 : v = p[p.length - 1]'hMp
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hRint v
        ((PathBasics.mem_interior_iff_of_pathFrom hRpath).mpr ⟨hv, h1, h2⟩)))
  have hRu : ∀ v ∈ R, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[p.length - 1]'hMp := by
    intro v hv
    rcases hRdec v hv with he | he | hA
    · subst he
      refine ⟨fun hc => (hxtnotX hc).elim, fun he => ?_⟩
      exact absurd (by rw [he]; exact List.getElem_mem hMp) hxtnotp
    · exact ⟨fun _ => he, fun _ => by rw [he]; exact hpmc⟩
    · refine ⟨fun hc => (WheelSystemBasics.wheelSystemA_no_complete hA hc).elim, fun he => ?_⟩
      exact absurd (by rw [← he]; exact hA) hpmA1
  have hRin : ∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
    intro v hv hne
    rcases hRdec v hv with he | he | hA
    · exact (hne he).elim
    · exact Or.inr (by rw [he]; exact List.getElem_mem hMp)
    · exact Or.inl hA
  obtain ⟨hRodd, hRlen3⟩ := hc5 R (p[p.length - 1]'hMp) hRpath hRu hRin
  have hRlen : 4 ≤ R.length := by
    have := PathBasics.pathLength_eq R
    have hpos := PathBasics.path_length_pos hRpath.1
    omega
  have hRlenEven : Even R.length := by
    obtain ⟨d, hd⟩ := id hRodd
    have h1 := PathBasics.pathLength_eq R
    have h2 := PathBasics.path_length_pos hRpath.1
    exact ⟨d + 1, by omega⟩
  -- the prefix `x_{t+1}-p₁-⋯-p_i`
  have hMid : IsPathFrom G (x (t + 1) :: p.take i) (x (t + 1)) (p[i - 1]'hi1p) := by
    refine ⟨?_, rfl, ?_⟩
    · have := PathBasics.isPathList_take hp.1 (k := i + 1) (by omega)
      simpa using this
    · have he : i - 1 + 1 = i := by omega
      have hh := getLast?_take_succ p (i - 1) hi1p
      rw [he] at hh
      have htakepos : 0 < (p.take i).length := by simp only [List.length_take]; omega
      rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_length_pos htakepos)]
      exact hh
  have hMiddec : ∀ w ∈ (x (t + 1) :: p.take i),
      w = x (t + 1) ∨ ∃ (l : ℕ) (hl : l < p.length), l < i ∧ (p[l]'hl) = w := by
    intro w hw
    rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    · obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
      have hll : l < (p.take i).length := hl
      simp only [List.length_take] at hll
      exact Or.inr ⟨l, by omega, by omega, by rw [← hlw, List.getElem_take]⟩
  -- no vertex of the prefix has a neighbour in `A_{t-1}`
  have hpnoA : ∀ (l : ℕ) (hl : l < p.length), l < i →
      ∀ a ∈ wheelSystemA G z A₀ x (t - 1), ¬ G.Adj (p[l]'hl) a := by
    intro l hl hli a ha hadj
    have := (hp.2.2.2 l hl).mp ⟨a, ha, hadj⟩
    omega
  -- the prefix and `R` are disjoint
  have hdisj : ∀ w ∈ (x (t + 1) :: p.take i), w ∉ R := by
    intro w hw hwR
    rcases hMiddec w hw with rfl | ⟨l, hl, hli, hlw⟩
    · rcases hRdec _ hwR with he | he | hA
      · exact absurd (hws.2.1 (t + 1) le_rfl t (by omega) he) (by omega)
      · exact hxt1notp (by rw [he]; exact List.getElem_mem hMp)
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl hA
    · rcases hRdec w hwR with he | he | hA
      · refine hxtnotp ?_
        rw [← he, ← hlw]
        exact List.getElem_mem hl
      · have : l = p.length - 1 := hnd.getElem_inj_iff.mp (by rw [hlw]; exact he)
        omega
      · exact hpnotA w (by rw [← hlw]; exact List.getElem_mem hl) hA
  -- the only edge between them is `p_i-x_t`
  have hcross : ∀ w ∈ (x (t + 1) :: p.take i), ∀ y ∈ R,
      (G.Adj w y ↔ (w = p[i - 1]'hi1p ∧ y = x t)) := by
    intro w hw y hy
    constructor
    · intro hadj
      rcases hMiddec w hw with rfl | ⟨l, hl, hli, hlw⟩
      · exfalso
        rcases hRdec y hy with he | he | hA
        · exact hsnone _ hxt1take (by rw [← he]; exact hadj.symm)
        · have e0 : (x (t + 1) :: p)[0]'(by simp) = x (t + 1) := rfl
          have e1 : (x (t + 1) :: p)[(p.length - 1) + 1]'(by simp; omega)
              = p[p.length - 1]'hMp := by simp
          refine PathBasics.path_not_adj_of_gap hp.1 (i := 0) (j := (p.length - 1) + 1)
            (by simp) (by simp; omega) (by omega) (by omega) ?_
          rw [e0, e1, ← he]; exact hadj
        · exact hxt1A y hA hadj
      · rcases hRdec y hy with he | he | hA
        · refine ⟨?_, he⟩
          by_contra hne
          have hlne : l ≠ i - 1 := by
            intro hcon
            exact hne (by rw [← hlw]; exact HoleArithmetic.getElem_congr_idx p hl hi1p hcon)
          refine hsnone (q[l]'(by omega)) (hmemtake l (by omega) (by omega)) ?_
          rw [hqp l hl, hlw, ← he]
          exact hadj.symm
        · exfalso
          refine PathBasics.path_not_adj_of_gap hppath hl hMp (by omega) (by omega) ?_
          rw [hlw, ← he]; exact hadj
        · exact absurd hadj (by rw [← hlw] at *; exact hpnoA l hl hli y hA)
    · rintro ⟨rfl, rfl⟩
      exact hspi'.symm
  have hglue : IsPathFrom G ((x (t + 1) :: p.take i) ++ R) (x (t + 1)) (p[p.length - 1]'hMp) :=
    PathGlue.glue_path hMid hRpath hdisj hcross
  have hgluelen : pathLength ((x (t + 1) :: p.take i) ++ R) = i + R.length := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_take]
    omega
  -- 13.6, in the packaged form of `PathFor211.even`
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hXY : Complete G (wheelSystemX x (t - 1)) Y := by
    rintro w ⟨j, hj, rfl⟩ y hy
    exact hhub.2.2.2.2.2.1 j (by omega) y hy
  have hxt1R : x (t + 1) ∉ R := hdisj _ (List.mem_cons_self ..)
  have hxtY : VertexComplete G (x t) Y := hhub.2.2.2.2.2.1 t (by omega)
  have hxtnotY : x t ∉ Y := fun hm => G.irrefl (hxtY (x t) hm)
  have houtA : ∀ v ∈ wheelSystemA G z A₀ x t,
      v ∉ wheelSystemX x (t - 1) ∧ v ∉ Y := by
    intro v hvA
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, hej⟩
      exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (hej ▸ hvA)
    · intro hvY
      exact Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1
        (j := t) (by omega) hvY hvA
  have hPF : Thm212EndgameTools.PathFor211 G (wheelSystemX x (t - 1)) Y
      ((x (t + 1) :: p.take i) ++ R) (x (t + 1)) (p[p.length - 1]'hMp) := by
    refine ⟨Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY v hvX v hvY)),
      ⟨x 0, 0, by omega, rfl⟩, hhub.2.1,
      Thm203Prelim.anticonnected_wheelSystemX hws (t - 1) (by omega),
      hhub.2.2.1, hXY, hglue, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases hMiddec v hv with rfl | ⟨l, hl, hli, hlw⟩
        · refine ⟨?_, KiteTailBasics.hub_last_notMem hhub⟩
          rintro ⟨j, hj, he⟩
          exact absurd (hws.2.1 (t + 1) le_rfl j (by omega) he) (by omega)
        · exact houtA v (by rw [← hlw]; exact hpA _ (List.getElem_mem hl))
      · rcases hRdec v hv with he | he | hA
        · subst he
          refine ⟨?_, hxtnotY⟩
          rintro ⟨j, hj, hej⟩
          have := hws.2.1 t (by omega) j (by omega) hej
          omega
        · exact houtA v (by rw [he]; exact hpA _ (List.getElem_mem hMp))
        · exact houtA v (WheelSystemBasics.wheelSystemA_mono (by omega) hA)
    · rw [hgluelen]; omega
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases hMiddec v hv with rfl | ⟨l, hl, hli, hlw⟩
        · exact ⟨fun _ => Or.inl rfl, fun _ => hxc⟩
        · refine ⟨fun hc => ?_, ?_⟩
          · exfalso
            by_cases hle : l + 2 ≤ i
            · refine hnone l hle (by omega) ?_
              rw [hqp l hl, hlw]; exact hc
            · have : l = i - 1 := by omega
              refine hinotX' ?_
              rw [← HoleArithmetic.getElem_congr_idx p hl hi1p this, hlw]; exact hc
          · rintro (he | he)
            · exfalso
              apply hxt1notp
              rw [← he, ← hlw]
              exact List.getElem_mem hl
            · exfalso
              have hle : l = p.length - 1 := hnd.getElem_inj_iff.mp (by rw [hlw]; exact he)
              omega
      · rw [hRu v hv]
        refine ⟨Or.inr, ?_⟩
        rintro (he | he)
        · exact absurd (by rw [← he]; exact hv) hxt1R
        · exact he
  have hev := hPF.even hGF.1.1
  rw [hgluelen] at hev
  obtain ⟨d, hd⟩ := hiodd
  obtain ⟨e, he⟩ := hRlenEven
  obtain ⟨g, hg⟩ := hev
  omega

end PaperLib.PerfectGraph.ProofLemmas.Thm212
end
