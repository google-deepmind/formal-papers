/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part2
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
Part 3 of the 6 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part2`.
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
/-- The path `z-x_{t+1}-p₁-⋯-p_k` has the common hypotheses of 21.1
when `p_k` is the first `X_{t-1}`-complete vertex after `z`. -/
theorem prefix_pathFor211 [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p : List V} (hp : GoodPath G z A₀ x t p)
    {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hunc : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hkc : VertexComplete G p[k - 1] (wheelSystemX x (t - 1)))
    (hfirst : ∀ j (hj : j < p.length), j + 1 < k →
      ¬ VertexComplete G p[j] (wheelSystemX x (t - 1))) :
    Thm212EndgameTools.PathFor211 G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1] := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hframe, ht, hhub, _, _, _⟩ := id h
  have hws := hhub.1
  have hlast : (x (t + 1) :: p.take k).getLast? = some p[k - 1] := by
    have he : k - 1 + 1 = k := by omega
    have hh := getLast?_take_succ p (k - 1) (by omega)
    rw [he] at hh
    have htakepos : 0 < (p.take k).length := by simp only [List.length_take]; omega
    rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_length_pos htakepos)]
    exact hh
  have hpath : IsPathFrom G (x (t + 1) :: p.take k) (x (t + 1)) p[k - 1] := by
    refine ⟨?_, rfl, hlast⟩
    simpa using PathBasics.isPathList_take hp.1 (k := k + 1) (by omega)
  have hzP : z ∉ x (t + 1) :: p.take k := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact (hws.2.2.1 (t + 1) le_rfl).2 he.symm
    · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
        ((hp.2.2.1 z (List.take_subset _ _ hm)).1)
  have hpath' : IsPathFrom G (z :: x (t + 1) :: p.take k) z p[k - 1] := by
    apply PathAttach.isPathFrom_cons hpath (hws.2.2.2.2.2.2 (t + 1) le_rfl) hzP
    intro w hw hwu
    rcases List.mem_cons.mp hw with he | hw
    · exact (hwu he).elim
    · exact WheelSystemBasics.wheelSystemA_no_nbr
        ((hp.2.2.1 w (List.take_subset _ _ hw)).1)
  have hXY : Complete G (wheelSystemX x (t - 1)) Y := by
    rintro w ⟨j, hj, rfl⟩ y hy
    exact hhub.2.2.2.2.2.1 j (by omega) y hy
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  refine ⟨?_, ⟨x 0, 0, by omega, rfl⟩, hhub.2.1,
    Thm203Prelim.anticonnected_wheelSystemX hws (t - 1) (by omega),
    hhub.2.2.1, hXY, hpath', ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY v hvX v hvY))
  · intro v hv
    rcases List.mem_cons.mp hv with he | hv
    · subst v
      exact ⟨fun hvX => G.irrefl (hzX z hvX),
        fun hvY => G.irrefl (hhub.2.2.2.2.1 z hvY)⟩
    · rcases List.mem_cons.mp hv with he | hv
      · subst v
        refine ⟨?_, KiteTailBasics.hub_last_notMem hhub⟩
        rintro ⟨j, hj, he⟩
        exact KiteTailBasics.hub_last_ne hhub (by omega) he
      · have hvAt := (hp.2.2.1 v (List.take_subset _ _ hv)).1
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj, he⟩
          exact WheelSystemBasics.wheelSystemA_no_nbr hvAt
            (by simpa only [he] using hws.2.2.2.2.2.2 j (by omega))
        · intro hvY
          exact Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1 (by omega) hvY hvAt
  · simp only [pathLength, List.length_cons, List.length_take]
    omega
  · intro v hv
    constructor
    · intro hvc
      rcases List.mem_cons.mp hv with he | hv
      · exact Or.inl he
      · rcases List.mem_cons.mp hv with he | hv
        · exact (hunc (he ▸ hvc)).elim
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          have hjp : j < p.length := by simp only [List.length_take] at hj; omega
          have hjk : j < k := by simp only [List.length_take] at hj; omega
          simp only [List.getElem_take] at hvc ⊢
          have he : j = k - 1 := by
            by_contra hne
            exact hfirst j hjp (by omega) hvc
          subst j
          exact Or.inr rfl
    · rintro (he | he)
      · exact he ▸ hzX
      · exact he ▸ hkc

/-- PAPER (21.2(5), pp. 133–134): the odd return paths from `x_t` to the
first `X_{t-1}`-complete vertex. -/
def OddReturnPaths (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V)
    (t : ℕ) (p : List V) : Prop :=
  ∀ (R : List V) (r : V), IsPathFrom G R (x t) r →
    (∀ v ∈ R, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = r) →
    (∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p) →
    Odd (pathLength R) ∧ 3 ≤ pathLength R

omit [DecidableEq V] [Fintype V] in
/-- PAPER (21.2(4), p. 133): "`z-x_{t+1}-p₁-⋯-p_i-x_s-z` is a hole ...
and so `i` is odd." This part uses only the induced path and the choice of `s`. -/
theorem extended_index_odd [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hext : Extended G z A₀ x t p q i s) : Odd i := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, hq, hqAt, _, hi2, hiq, hst, hsnone, hcover⟩ := hext
  have hws := h.2.2.2.2.1.1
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
  have hpre : IsPathFrom G ((x (t + 1) :: q).take (i + 1))
      (x (t + 1)) q[i - 1] := by
    refine ⟨PathBasics.isPathList_take hq (by omega), by simp, ?_⟩
    simpa only [helem] using getLast?_take_succ (x (t + 1) :: q) i hwhole
  have hsNot : x s ∉ (x (t + 1) :: q).take (i + 1) := by
    intro hm
    have hm' := List.take_subset _ _ hm
    rcases List.mem_cons.mp hm' with he | hm'
    · have hi := hws.2.1 s (by omega) (t + 1) le_rfl he
      omega
    · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := s) (by omega) (hqAt _ hm')
  have hpath : IsPathFrom G (((x (t + 1) :: q).take (i + 1)) ++ [x s])
      (x (t + 1)) (x s) := by
    apply PathAttach.isPathFrom_concat hpre hspi hsNot
    intro w hw hne
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hsnone w hw
    · exact (hne (by simpa only [List.mem_singleton, helem] using hw)).elim
  have hzNot : z ∉ ((x (t + 1) :: q).take (i + 1)) ++ [x s] := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_cons.mp (List.take_subset _ _ hm) with he | hm
      · exact (hws.2.2.1 (t + 1) le_rfl).2 he.symm
      · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (hqAt _ hm)
    · exact (hws.2.2.1 s (by omega)).2 (by simpa using (show z = x s by simpa using hm).symm)
  have hzI : ∀ w ∈ SPGT.interior (((x (t + 1) :: q).take (i + 1)) ++ [x s]),
      ¬ G.Adj z w := by
    intro w hw
    have hd := (PathBasics.mem_interior_iff_of_pathFrom hpath).mp hw
    rcases List.mem_append.mp hd.1 with hw | hw
    · rcases List.mem_cons.mp (List.take_subset _ _ hw) with he | hw
      · exact (hd.2.1 he).elim
      · exact WheelSystemBasics.wheelSystemA_no_nbr (hqAt _ hw)
    · exact (hd.2.2 (by simpa using hw)).elim
  have hlen : (((x (t + 1) :: q).take (i + 1)) ++ [x s]).length = i + 2 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    omega
  have heven := PrismBasics.even_of_path_closed_by_vertex h.1.1.1.1.1 hpath
    (by rw [hlen]; omega) hzNot
    (hws.2.2.2.2.2.2 (t + 1) le_rfl) (hws.2.2.2.2.2.2 s (by omega)) hzI
  rw [hlen] at heven
  obtain ⟨d, hd⟩ := heven
  exact ⟨d - 2, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Shared hole construction for the hat argument of 21.2(4), printed p. 133.

PAPER: *"let `p_i-r₁-⋯-r_k-y` be a path from `p_i` to `y` with interior in
`A_{t−1} ∪ {p_{i+1},…,p_m}`.  Then `z-x_{t+1}-p₁-⋯-p_i-r₁-⋯-r_k-y-z` is a hole of length `≥ 6`,
and the only `X_t`-complete vertices in this hole are `z, y`.  By 2.10 `X_t` contains a hat or
a leap for this hole."*

The conclusion packages the outcome of 2.10 for `J = min(i, m)`: some `x_j ∈ X_t` has no
neighbour in `{x_{t+1}, p₁,…,p_J}`, and moreover either it also misses the whole connecting
path `r₁-⋯-r_k` (the hat case) or some member of `X_t` is adjacent to `x_{t+1}` and not to
`p_J` (the leap case). -/
theorem claim4_hat_outcome [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : GoodPath G z A₀ x t p)
    (hc3 : SpanY G z A₀ x t Y p)
    (hext : Extended G z A₀ x t p q i s)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) :
    ∃ hJ : min i p.length - 1 < p.length, ∃ j ≤ t,
      (∀ w ∈ x (t + 1) :: p.take (min i p.length), ¬ G.Adj (x j) w) ∧
      ((∃ R : Set V, ConnectedSet G R ∧ R ⊆ wheelSystemA G z A₀ x t ∧
          (∃ r ∈ R, G.Adj (p[min i p.length - 1]'hJ) r) ∧ (∃ r ∈ R, G.Adj y r) ∧
          (∀ r ∈ R, ¬ G.Adj (x j) r)) ∨
        (∃ j' ≤ t, G.Adj (x j') (x (t + 1)) ∧
          ¬ G.Adj (x j') (p[min i p.length - 1]'hJ))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  obtain ⟨hpref, hqpath, hqAt, hcov0, hi2, hiq, hst, hsnone, hcover⟩ := id hext
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hGF.1.1.1.1
  have hpm : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hppath : IsPathList G p := by
    have := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using this
  have hpnd : p.Nodup := PathBasics.path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hpA1 : ∀ v ∈ p, v ∉ wheelSystemA G z A₀ x (t - 1) := fun v hv => (hp.2.2.1 v hv).2
  -- the paper's `min(i, m)`
  set J : ℕ := min i p.length with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hJp : J ≤ p.length := by omega
  have hJi : J ≤ i := by omega
  have hJ1p : J - 1 < p.length := by omega
  -- `hyp` transported to `p`
  have hypp : ∀ (l : ℕ) (hl : l < p.length), l < i → ¬ G.Adj y (p[l]'hl) := by
    intro l hl hli
    have hlq : l < q.length := by have := hpref.length_le; omega
    have hmem : q[l]'hlq ∈ q.take i := by
      have hlt : l < (q.take i).length := by simp only [List.length_take]; omega
      have hh := List.getElem_mem hlt
      rwa [List.getElem_take] at hh
    have he : q[l]'hlq = p[l]'hl := (hpref.getElem hl).symm
    rw [← he]
    exact hyp _ hmem
  -- the prefix `z-x_{t+1}-p₁-⋯-p_J` of the hole
  have hpretake : (x (t + 1) :: p).take (J + 1) = x (t + 1) :: p.take J := by simp
  have hpre0 : IsPathList G (x (t + 1) :: p.take J) := by
    rw [← hpretake]
    exact PathBasics.isPathList_take hp.1 (by omega)
  have hprelast : (x (t + 1) :: p.take J).getLast? = some (p[J - 1]'hJ1p) := by
    have hh := PathBasics.getLast?_slice (x (t + 1) :: p) (i := 0) (j := J)
      (Nat.zero_le _) (by simp only [List.length_cons]; omega)
    simp only [List.drop_zero, Nat.sub_zero] at hh
    rw [hpretake] at hh
    rw [hh]
    congr 1
    rw [HoleArithmetic.getElem_congr_idx (x (t + 1) :: p)
      (show J < (x (t + 1) :: p).length by simp only [List.length_cons]; omega)
      (show J - 1 + 1 < (x (t + 1) :: p).length by simp only [List.length_cons]; omega)
      (show J = J - 1 + 1 by omega)]
    rfl
  have hpre : IsPathFrom G (x (t + 1) :: p.take J) (x (t + 1)) (p[J - 1]'hJ1p) :=
    ⟨hpre0, by simp, hprelast⟩
  have hzxt1 : G.Adj z (x (t + 1)) := hws.2.2.2.2.2.2 (t + 1) le_rfl
  have hznotp : ∀ v ∈ p, z ≠ v := by
    intro v hv he
    exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (he ▸ hpA v hv)
  have hznot : z ∉ (x (t + 1) :: p.take J) := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact (hws.2.2.1 (t + 1) le_rfl).2 he.symm
    · exact hznotp _ (List.mem_of_mem_take hm) rfl
  have hzother : ∀ w ∈ (x (t + 1) :: p.take J), w ≠ x (t + 1) → ¬ G.Adj z w := by
    intro w hw hne
    rcases List.mem_cons.mp hw with he | hw
    · exact (hne he).elim
    · exact WheelSystemBasics.wheelSystemA_no_nbr (hpA w (List.mem_of_mem_take hw))
  have hPpath : IsPathFrom G (z :: x (t + 1) :: p.take J) z (p[J - 1]'hJ1p) :=
    PathAttach.isPathFrom_cons hpre hzxt1 hznot hzother
  -- the connected set `A_{t-1} ∪ {p_{J+1},…,p_m}`
  set B : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop J} with hBdef
  have hBcon : ConnectedSet G B := goodPath_suffix_connected h hp J
  have hBAt : B ⊆ wheelSystemA G z A₀ x t := by
    rintro v (hv | hv)
    · exact WheelSystemBasics.wheelSystemA_mono (by omega) hv
    · exact hpA v (List.mem_of_mem_drop hv)
  have hdropmem : ∀ (l : ℕ) (hl : l < p.length), J ≤ l → (p[l]'hl) ∈ p.drop J := by
    intro l hl hJl
    have hidx : l - J < (p.drop J).length := by simp only [List.length_drop]; omega
    have hh := List.getElem_mem hidx
    rw [List.getElem_drop] at hh
    rwa [HoleArithmetic.getElem_congr_idx p (show J + (l - J) < p.length by omega) hl
      (by omega)] at hh
  have hdropidx : ∀ w ∈ p.drop J, ∃ (l : ℕ) (hl : l < p.length), J ≤ l ∧ (p[l]'hl) = w := by
    intro w hw
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hn
    exact ⟨J + n, by omega, by omega, by simp only [List.getElem_drop]⟩
  have hstartB : (p[J - 1]'hJ1p) ∉ B := by
    rintro (hv | hv)
    · exact hpA1 _ (List.getElem_mem hJ1p) hv
    · obtain ⟨l, hl, hJl, he⟩ := hdropidx _ hv
      have := hpnd.getElem_inj_iff.mp he
      omega
  have hyAt : y ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1 (j := t) (by omega) hy
  have hyB : y ∉ B := fun hm => hyAt (hBAt hm)
  have hstartnbr : ∃ b ∈ B, G.Adj (p[J - 1]'hJ1p) b := by
    rcases Nat.lt_or_ge J p.length with hlt | hge
    · refine ⟨p[J]'hlt, Or.inr (hdropmem J hlt le_rfl), ?_⟩
      have hh := PathBasics.path_adj_succ hppath (i := J - 1) (by omega)
      rwa [HoleArithmetic.getElem_congr_idx p (show J - 1 + 1 < p.length by omega) hlt
        (by omega)] at hh
    · have hJe : J = p.length := by omega
      obtain ⟨a, ha, hadj⟩ := (hp.2.2.2 (p.length - 1) (by omega)).mpr (by omega)
      exact ⟨a, Or.inl ha, by rw [HoleArithmetic.getElem_congr_idx p hJ1p
        (show p.length - 1 < p.length by omega) (by omega)]; exact hadj⟩
  have hynbr : ∃ b ∈ B, G.Adj y b := by
    obtain ⟨a, ha, hya⟩ := hc3 y hy
    rcases ha with ha | ha | ha
    · exact ⟨a, Or.inl ha, hya⟩
    · exact absurd (ha ▸ hya) hyx
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
      have hli : ¬ l < i := fun hc => hypp l hl hc hya
      exact ⟨_, Or.inr (hdropmem l hl (by omega)), hya⟩
  obtain ⟨W, hW, hWint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hBcon hstartB hyB hstartnbr hynbr
  have hstarty : ¬ G.Adj (p[J - 1]'hJ1p) y := fun hc =>
    hypp (J - 1) hJ1p (by omega) hc.symm
  have hstartney : (p[J - 1]'hJ1p) ≠ y := fun he => hyAt (he ▸ hpA _ (List.getElem_mem hJ1p))
  have hW3 : 3 ≤ W.length :=
    MinimalConnectedIsPath.three_le_length_of_not_adj hW hstartney hstarty
  -- the second half of the hole, `r₁-⋯-r_k-y`
  have hWnd : W.Nodup := PathBasics.path_nodup hW.1
  have hW0 : W[0]'(by omega) = (p[J - 1]'hJ1p) :=
    PathBasics.getElem_zero_of_head? hW.2.1 (by omega)
  have hWlast : W[W.length - 1]'(by omega) = y :=
    PathBasics.getElem_last_of_getLast? hW.2.2 (by omega)
  have hRpath : IsPathList G (W.drop 1) := PathBasics.isPathList_drop hW.1 (by omega)
  have hRhead : (W.drop 1).head? = some (W[1]'(by omega)) := by
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < (W.drop 1).length by simp only [List.length_drop]; omega)]
    congr 1
    simp only [List.getElem_drop]
  have hRlast : (W.drop 1).getLast? = some y := by
    rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show W.length - 1 < W.length by omega), hWlast]
  have hR : IsPathFrom G (W.drop 1) (W[1]'(by omega)) y := ⟨hRpath, hRhead, hRlast⟩
  have hRidx : ∀ v ∈ W.drop 1, ∃ (n : ℕ) (hn : n < W.length), 1 ≤ n ∧ W[n]'hn = v := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_drop] at hn
    exact ⟨1 + n, by omega, by omega, by simp only [List.getElem_drop]⟩
  have hRmem : ∀ v ∈ W.drop 1, v = y ∨ v ∈ B := by
    intro v hv
    by_cases hvy : v = y
    · exact Or.inl hvy
    refine Or.inr (hWint v ?_)
    rw [PathBasics.mem_interior_iff_of_pathFrom hW]
    refine ⟨List.mem_of_mem_drop hv, ?_, hvy⟩
    obtain ⟨n, hn, hn1, rfl⟩ := hRidx v hv
    intro he
    rw [← hW0] at he
    have := hWnd.getElem_inj_iff.mp he
    omega
  -- the first half of the hole
  set Pl : List V := z :: x (t + 1) :: p.take J with hPldef
  have hPllen : Pl.length = J + 2 := by
    simp only [hPldef, List.length_cons, List.length_take]
    omega
  have hPlmem : ∀ v ∈ Pl, v = z ∨ v = x (t + 1) ∨
      ∃ (l : ℕ) (hl : l < p.length), l < J ∧ (p[l]'hl) = v := by
    intro v hv
    rcases List.mem_cons.mp hv with he | hv
    · exact Or.inl he
    rcases List.mem_cons.mp hv with he | hv
    · exact Or.inr (Or.inl he)
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
      simp only [List.length_take] at hn
      exact Or.inr (Or.inr ⟨n, by omega, by omega, by simp only [List.getElem_take]⟩)
  have hzy : G.Adj z y := hhub.2.2.2.2.1 y hy
  have hxt1notY : x (t + 1) ∉ Y := KiteTailBasics.hub_last_notMem hhub
  have hxt1At : x (t + 1) ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
  have hzAt : z ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
  have hdisj : ∀ v ∈ Pl, v ∉ W.drop 1 := by
    intro v hv hvR
    rcases hRmem v hvR with rfl | hvB
    · rcases hPlmem v hv with rfl | rfl | ⟨l, hl, hlJ, he⟩
      · exact G.irrefl hzy
      · exact hxt1notY hy
      · exact hyAt (he ▸ hpA _ (List.getElem_mem hl))
    · rcases hPlmem v hv with rfl | rfl | ⟨l, hl, hlJ, he⟩
      · exact hzAt (hBAt hvB)
      · exact hxt1At (hBAt hvB)
      · rcases hvB with hvB | hvB
        · exact hpA1 _ (List.getElem_mem hl) (he ▸ hvB)
        · obtain ⟨l', hl', hJl', he'⟩ := hdropidx _ hvB
          have := hpnd.getElem_inj_iff.mp (he.trans he'.symm)
          omega
  have hWadj01 : G.Adj (W[0]'(by omega)) (W[1]'(by omega)) :=
    PathBasics.path_adj_succ hW.1 (i := 0) (by omega)
  have hWuniq : ∀ v ∈ W.drop 1, G.Adj (p[J - 1]'hJ1p) v → v = W[1]'(by omega) := by
    intro v hv hadj
    obtain ⟨n, hn, hn1, rfl⟩ := hRidx v hv
    rw [← hW0] at hadj
    have hnn := (PathBasics.path_adj_iff hW.1 (show 0 < W.length by omega) hn).mp hadj
    have : n = 1 := by omega
    exact HoleArithmetic.getElem_congr_idx W hn (by omega) this
  have hcross : ∀ v ∈ Pl, ∀ w ∈ W.drop 1,
      (G.Adj v w ↔ (v = (p[J - 1]'hJ1p) ∧ w = W[1]'(by omega)) ∨ (v = z ∧ w = y)) := by
    intro v hv w hw
    constructor
    · intro hadj
      rcases hPlmem v hv with rfl | rfl | ⟨l, hl, hlJ, rfl⟩
      · rcases hRmem w hw with rfl | hwB
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd hadj (WheelSystemBasics.wheelSystemA_no_nbr (hBAt hwB))
      · exfalso
        rcases hRmem w hw with rfl | hwB
        · exact hyx hadj.symm
        · rcases hwB with hwB | hwB
          · exact hxt1A w hwB hadj
          · obtain ⟨l', hl', hJl', rfl⟩ := hdropidx _ hwB
            have hcons : G.Adj ((x (t + 1) :: p)[0]'(by simp)) ((x (t + 1) :: p)[l' + 1]'(by
              simp only [List.length_cons]; omega)) := hadj
            have := (PathBasics.path_adj_iff hp.1 (show 0 < (x (t + 1) :: p).length by simp)
              (show l' + 1 < (x (t + 1) :: p).length by simp only [List.length_cons]; omega)).mp
              hcons
            omega
      · by_cases hlJ1 : l = J - 1
        · refine Or.inl ⟨HoleArithmetic.getElem_congr_idx p hl hJ1p hlJ1, ?_⟩
          exact hWuniq w hw (by rwa [← HoleArithmetic.getElem_congr_idx p hl hJ1p hlJ1])
        · exfalso
          rcases hRmem w hw with rfl | hwB
          · exact hypp l hl (by omega) hadj.symm
          · rcases hwB with hwB | hwB
            · have := (hp.2.2.2 l hl).mp ⟨w, hwB, hadj⟩
              omega
            · obtain ⟨l', hl', hJl', rfl⟩ := hdropidx _ hwB
              have := (PathBasics.path_adj_iff hppath hl hl').mp hadj
              omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [← hW0]; exact hWadj01
      · exact hzy
  have hC : IsHoleList G (Pl ++ W.drop 1) :=
    PathGlue.glue_hole hPpath hR hdisj hcross (by simp only [List.length_drop]; omega)
  set C : List V := Pl ++ W.drop 1 with hCdef
  have hPlsubC : ∀ w ∈ Pl, w ∈ C := fun w hw => List.mem_append_left _ hw
  have hClen : C.length = J + 2 + (W.length - 1) := by
    simp only [hCdef, List.length_append, hPllen, List.length_drop]
  have hC5 : 5 ≤ C.length := by omega
  have hymem : y ∈ C := List.mem_append_right _ (PathBasics.getLast_mem hRlast)
  have hzmem : z ∈ C := hPlsubC z (by simp [hPldef])
  have hyPl : y ∉ Pl := fun hm => hdisj y hm (PathBasics.getLast_mem hRlast)
  have hW1ney : (W[1]'(by omega)) ≠ y := by
    rw [← hWlast]
    exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
  have hCne_y : ∀ v ∈ Pl, G.Adj y v → v = z := by
    intro v hv hadj
    rcases (hcross v hv y (PathBasics.getLast_mem hRlast)).mp hadj.symm with ⟨-, he⟩ | ⟨he, -⟩
    · exact absurd he.symm hW1ney
    · exact he
  -- the only `X_t`-complete vertices of the hole are `z` and `y`
  have hCmem : ∀ w ∈ C, w = y ∨ w ∈ Pl ∨ w ∈ B := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Or.inr (Or.inl hw)
    · rcases hRmem w hw with rfl | hwB
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hwB)
  have hCX : ∀ w ∈ C, w ∉ wheelSystemX x t := by
    intro w hw hwX
    obtain ⟨j, hj, rfl⟩ := hwX
    rcases hCmem _ hw with he | hw' | hwB
    · exact G.irrefl (he ▸ hhub.2.2.2.2.2.1 j (by omega) y hy)
    · rcases hPlmem _ hw' with he | he | ⟨l, hl, hlJ, he⟩
      · exact (hws.2.2.1 j (by omega)).2 he
      · have := hws.2.1 j (by omega) (t + 1) le_rfl he
        omega
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega)
          (he ▸ hpA _ (List.getElem_mem hl))
    · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (hBAt hwB)
  have hzX : VertexComplete G z (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hyX : VertexComplete G y (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩
    exact (hhub.2.2.2.2.2.1 j (by omega) y hy).symm
  have honly : ∀ w ∈ C, VertexComplete G w (wheelSystemX x t) → w = z ∨ w = y := by
    intro w hw hwc
    rcases hCmem w hw with rfl | hw' | hwB
    · exact Or.inr rfl
    · rcases hPlmem _ hw' with he | he | ⟨l, hl, hlJ, he⟩
      · exact Or.inl he
      · exfalso
        have hh := hws.2.2.2.2.2.1 (t + 1) (by omega) le_rfl
        simp only [Nat.add_sub_cancel] at hh
        exact hh (he ▸ hwc)
      · exact absurd hwc (WheelSystemBasics.wheelSystemA_no_complete
          (he ▸ hpA _ (List.getElem_mem hl)))
    · exact absurd hwc (WheelSystemBasics.wheelSystemA_no_complete (hBAt hwB))
  have h210 := _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_10 G hBerge (wheelSystemX x t)
    (Thm203Prelim.anticonnected_wheelSystemX hws t (by omega)) C hC hCX
    (by simp only [holeLength]; omega) z y hzmem hymem hzy hzX hyX honly
  -- in every case some `x_j ∈ X_t` has no neighbour in `{x_{t+1}, p₁,…,p_J}`
  have hleaphelp : ∀ (c : V) (D : List V) (e : ℕ) (he : e < D.length),
      (∀ w ∈ Pl, w ∈ D) → G.Adj y (D[e]'he) →
      (∀ (n : ℕ) (hn : n < D.length), G.Adj c (D[n]'hn) → (n = 0 ∨ n = e ∨ n = D.length - 1)) →
      (∀ (n : ℕ) (hn : n < D.length), (n = 0 ∨ n = D.length - 1) →
        ((D[n]'hn) = z ∨ (D[n]'hn) = y)) →
      ∀ w ∈ Pl, w ≠ z → ¬ G.Adj c w := by
    intro c D e he hPD hye hnb hends w hw hwz hadj
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (hPD w hw)
    rw [← hnw] at hadj hwz hw
    rcases hnb n hn hadj with h0 | h1 | h2
    · rcases hends n hn (Or.inl h0) with hc | hc
      · exact hwz hc
      · exact hyPl (hc ▸ hw)
    · have hde : (D[n]'hn) = D[e]'he := HoleArithmetic.getElem_congr_idx D hn he h1
      exact hwz (hCne_y _ hw (by rw [hde]; exact hye))
    · rcases hends n hn (Or.inr h2) with hc | hc
      · exact hwz hc
      · exact hyPl (hc ▸ hw)
  have hpmmem : (p[J - 1]'hJ1p) ∈ Pl := by
    simp only [hPldef]
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    have hlt : J - 1 < (p.take J).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  have hpmC : (p[J - 1]'hJ1p) ∈ C := hPlsubC _ hpmmem
  have hpmz : (p[J - 1]'hJ1p) ≠ z := fun he => hznotp _ (List.getElem_mem hJ1p) he.symm
  have hpmx : (p[J - 1]'hJ1p) ≠ x (t + 1) :=
    fun he => hxt1At (he ▸ hpA _ (List.getElem_mem hJ1p))
  have hzC : ∀ w ∈ C, G.Adj z w → w = x (t + 1) ∨ w = y := by
    intro w hw hadj
    rcases List.mem_append.mp hw with hw | hw
    · refine Or.inl ?_
      obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hw
      have hz0 : Pl[0]'(by omega) = z := rfl
      rw [← hnw] at hadj ⊢
      rw [← hz0] at hadj
      have := (PathBasics.path_adj_iff hPpath.1 (show 0 < Pl.length by omega) hn).mp hadj
      have hn1 : n = 1 := by omega
      rw [HoleArithmetic.getElem_congr_idx Pl hn (show 1 < Pl.length by omega) hn1]
      rfl
    · rcases (hcross z (by simp only [hPldef]; exact List.mem_cons_self) w hw).mp hadj with
        ⟨he, -⟩ | ⟨-, he⟩
      · exact absurd he hpmz.symm
      · exact Or.inr he
  have hleaphelp : ∀ (c : V) (D : List V) (e : ℕ) (he : e < D.length),
      (∀ w ∈ Pl, w ∈ D) → G.Adj y (D[e]'he) →
      (∀ (n : ℕ) (hn : n < D.length), G.Adj c (D[n]'hn) → (n = 0 ∨ n = e ∨ n = D.length - 1)) →
      (∀ (n : ℕ) (hn : n < D.length), (n = 0 ∨ n = D.length - 1) →
        ((D[n]'hn) = z ∨ (D[n]'hn) = y)) →
      ∀ w ∈ Pl, w ≠ z → ¬ G.Adj c w := by
    intro c D e he hPD hye hnb hends w hw hwz hadj
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (hPD w hw)
    rw [← hnw] at hadj hwz hw
    rcases hnb n hn hadj with h0 | h1 | h2
    · rcases hends n hn (Or.inl h0) with hc | hc
      · exact hwz hc
      · exact hyPl (hc ▸ hw)
    · have hde : (D[n]'hn) = D[e]'he := HoleArithmetic.getElem_congr_idx D hn he h1
      exact hwz (hCne_y _ hw (by rw [hde]; exact hye))
    · rcases hends n hn (Or.inr h2) with hc | hc
      · exact hwz hc
      · exact hyPl (hc ▸ hw)
  have hleapextra : ∀ (c : V) (D : List V) (e : ℕ) (he : e < D.length),
      (∀ w ∈ C, w ∈ D) → (D[e]'he) = x (t + 1) →
      (∀ (n : ℕ) (hn : n < D.length), G.Adj c (D[n]'hn) ↔ (n = 0 ∨ n = e ∨ n = D.length - 1)) →
      (∀ (n : ℕ) (hn : n < D.length), (n = 0 ∨ n = D.length - 1) →
        ((D[n]'hn) = z ∨ (D[n]'hn) = y)) →
      G.Adj c (x (t + 1)) ∧ ¬ G.Adj c (p[J - 1]'hJ1p) := by
    intro c D e he hCD hDe hnb hends
    refine ⟨by rw [← hDe]; exact (hnb e he).mpr (Or.inr (Or.inl rfl)), ?_⟩
    intro hadj
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (hCD _ hpmC)
    rw [← hnw] at hadj
    rcases (hnb n hn).mp hadj with h0 | h1 | h2
    · rcases hends n hn (Or.inl h0) with hc | hc
      · exact hpmz (by rw [← hnw, hc])
      · exact hstartney (by rw [← hnw, hc])
    · exact hpmx (by rw [← hnw, HoleArithmetic.getElem_congr_idx D hn he h1, hDe])
    · rcases hends n hn (Or.inr h2) with hc | hc
      · exact hpmz (by rw [← hnw, hc])
      · exact hstartney (by rw [← hnw, hc])
  have hbad : ∃ j ≤ t, (∀ w ∈ Pl, w ≠ z → ¬ G.Adj (x j) w) ∧
      ((∀ w ∈ C, w ≠ z → w ≠ y → ¬ G.Adj (x j) w) ∨
        ∃ j' ≤ t, G.Adj (x j') (x (t + 1)) ∧ ¬ G.Adj (x j') (p[J - 1]'hJ1p)) := by
    rcases h210 with ⟨hh, hhX, hhat⟩ | ⟨a, haX, b, hbX, hleap⟩
    · obtain ⟨j, hj, rfl⟩ := hhX
      have hfull : ∀ w ∈ C, w ≠ z → w ≠ y → ¬ G.Adj (x j) w :=
        fun w hw hwz hwy => hhat.2.2.2.2.2.2 w hw hwz hwy
      exact ⟨j, by omega, fun w hw hwz => hfull w (hPlsubC w hw) hwz
        (fun he => hyPl (he ▸ hw)), Or.inl hfull⟩
    · have hbridge : ∀ (u v c w : V), c ≠ u → c ≠ v →
          ((G.deleteEdges {s(u, v)}).Adj c w ↔ G.Adj c w) := by
        intro u v c w hcu hcv
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact hcu h1
        · exact hcv h1
      have hXne : ∀ c ∈ wheelSystemX x t, c ≠ z ∧ c ≠ y := by
        rintro c ⟨j, hj, rfl⟩
        exact ⟨(hws.2.2.1 j (by omega)).2,
          fun he => G.irrefl (he ▸ hhub.2.2.2.2.2.1 j (by omega) y hy)⟩
      rcases hleap with hl | hl
      · -- the rotation runs from `y` to `z`: `a` avoids `Pl`, and `b` is adjacent to `x_{t+1}`
        obtain ⟨-, idx, hhead, hlast, hlp⟩ := hl
        obtain ⟨hDpath, hDlen2, -, -, hAdjA, hAdjB⟩ := hlp
        have haz : a ≠ z := (hXne a haX).1
        have hay : a ≠ y := (hXne a haX).2
        have hbz : b ≠ z := (hXne b hbX).1
        have hby : b ≠ y := (hXne b hbX).2
        obtain ⟨j, hj, rfl⟩ := haX
        obtain ⟨jb, hjb, rfl⟩ := hbX
        have hDlen : (C.rotate idx).length = C.length := List.length_rotate ..
        have hD0 : (C.rotate idx)[0]'(by omega) = y :=
          PathBasics.getElem_zero_of_head? hhead (by omega)
        have hDl : (C.rotate idx)[(C.rotate idx).length - 1]'(by omega) = z :=
          PathBasics.getElem_last_of_getLast? hlast (by omega)
        have hends : ∀ (n : ℕ) (hn : n < (C.rotate idx).length), (n = 0 ∨
            n = (C.rotate idx).length - 1) →
            (((C.rotate idx)[n]'hn) = z ∨ ((C.rotate idx)[n]'hn) = y) := by
          intro n hn hcase
          rcases hcase with hc | hc
          · exact Or.inr (by rw [HoleArithmetic.getElem_congr_idx _ hn (by omega) hc]; exact hD0)
          · exact Or.inl (by rw [HoleArithmetic.getElem_congr_idx _ hn (by omega) hc]; exact hDl)
        refine ⟨j, by omega, ?_, Or.inr ⟨jb, by omega, ?_⟩⟩
        · refine hleaphelp _ (C.rotate idx) 1 (by omega)
            (fun w hw => List.mem_rotate.mpr (hPlsubC w hw)) ?_ ?_ hends
          · have hh := PathBasics.path_adj_succ hDpath (i := 0) (by omega)
            rw [hD0] at hh
            exact (SimpleGraph.deleteEdges_adj.mp hh).1
          · intro n hn hadj
            exact (hAdjA n hn).mp ((hbridge z y _ _ haz hay).mpr hadj)
        · -- `D[len-2]` is a neighbour of `z = D[len-1]` other than `y = D[0]`, hence `x_{t+1}`
          have he2 : (C.rotate idx).length - 2 < (C.rotate idx).length := by omega
          have hadj2 : G.Adj z ((C.rotate idx)[(C.rotate idx).length - 2]'he2) := by
            have hh := PathBasics.path_adj_succ hDpath
              (i := (C.rotate idx).length - 2) (by omega)
            rw [HoleArithmetic.getElem_congr_idx _ (show (C.rotate idx).length - 2 + 1 <
              (C.rotate idx).length by omega) (show (C.rotate idx).length - 1 <
              (C.rotate idx).length by omega) (by omega), hDl] at hh
            exact ((SimpleGraph.deleteEdges_adj.mp hh).1).symm
          have hmem2 : ((C.rotate idx)[(C.rotate idx).length - 2]'he2) ∈ C :=
            List.mem_rotate.mp (List.getElem_mem he2)
          have hDe : ((C.rotate idx)[(C.rotate idx).length - 2]'he2) = x (t + 1) := by
            rcases hzC _ hmem2 hadj2 with hc | hc
            · exact hc
            · exfalso
              rw [← hD0] at hc
              have := (List.nodup_rotate.mpr hC.2.1).getElem_inj_iff.mp hc
              omega
          exact hleapextra _ (C.rotate idx) _ he2
            (fun w hw => List.mem_rotate.mpr hw) hDe
            (fun n hn => (hbridge z y _ _ hbz hby).symm.trans (hAdjB n hn)) hends
      · -- the rotation runs from `z` to `y`: `b` avoids `Pl`, and `a` is adjacent to `x_{t+1}`
        obtain ⟨-, idx, hhead, hlast, hlp⟩ := hl
        obtain ⟨hDpath, hDlen2, -, -, hAdjA, hAdjB⟩ := hlp
        have haz : a ≠ z := (hXne a haX).1
        have hay : a ≠ y := (hXne a haX).2
        have hbz : b ≠ z := (hXne b hbX).1
        have hby : b ≠ y := (hXne b hbX).2
        obtain ⟨j, hj, rfl⟩ := hbX
        obtain ⟨ja, hja, rfl⟩ := haX
        have hDlen : (C.rotate idx).length = C.length := List.length_rotate ..
        have hD0 : (C.rotate idx)[0]'(by omega) = z :=
          PathBasics.getElem_zero_of_head? hhead (by omega)
        have hDl : (C.rotate idx)[(C.rotate idx).length - 1]'(by omega) = y :=
          PathBasics.getElem_last_of_getLast? hlast (by omega)
        have hends : ∀ (n : ℕ) (hn : n < (C.rotate idx).length), (n = 0 ∨
            n = (C.rotate idx).length - 1) →
            (((C.rotate idx)[n]'hn) = z ∨ ((C.rotate idx)[n]'hn) = y) := by
          intro n hn hcase
          rcases hcase with hc | hc
          · exact Or.inl (by rw [HoleArithmetic.getElem_congr_idx _ hn (by omega) hc]; exact hD0)
          · exact Or.inr (by rw [HoleArithmetic.getElem_congr_idx _ hn (by omega) hc]; exact hDl)
        refine ⟨j, by omega, ?_, Or.inr ⟨ja, by omega, ?_⟩⟩
        · refine hleaphelp _ (C.rotate idx) ((C.rotate idx).length - 2) (by omega)
            (fun w hw => List.mem_rotate.mpr (hPlsubC w hw)) ?_ ?_ hends
          · have hh := PathBasics.path_adj_succ hDpath
              (i := (C.rotate idx).length - 2) (by omega)
            rw [HoleArithmetic.getElem_congr_idx _ (show (C.rotate idx).length - 2 + 1 <
              (C.rotate idx).length by omega) (show (C.rotate idx).length - 1 <
              (C.rotate idx).length by omega) (by omega), hDl] at hh
            exact ((SimpleGraph.deleteEdges_adj.mp hh).1).symm
          · intro n hn hadj
            exact (hAdjB n hn).mp ((hbridge y z _ _ hby hbz).mpr hadj)
        · have he2 : 1 < (C.rotate idx).length := by omega
          have hadj2 : G.Adj z ((C.rotate idx)[1]'he2) := by
            have hh := PathBasics.path_adj_succ hDpath (i := 0) (by omega)
            rw [hD0] at hh
            exact (SimpleGraph.deleteEdges_adj.mp hh).1
          have hmem2 : ((C.rotate idx)[1]'he2) ∈ C :=
            List.mem_rotate.mp (List.getElem_mem he2)
          have hDe : ((C.rotate idx)[1]'he2) = x (t + 1) := by
            rcases hzC _ hmem2 hadj2 with hc | hc
            · exact hc
            · exfalso
              rw [← hDl] at hc
              have := (List.nodup_rotate.mpr hC.2.1).getElem_inj_iff.mp hc
              omega
          exact hleapextra _ (C.rotate idx) 1 he2
            (fun w hw => List.mem_rotate.mpr hw) hDe
            (fun n hn => (hbridge y z _ _ hay haz).symm.trans (hAdjA n hn)) hends
  obtain ⟨j, hj, hjbad, hjmore⟩ := hbad
  refine ⟨hJ1p, j, hj, fun w hw => hjbad w (List.mem_cons_of_mem _ hw)
    (fun he => hznot (he ▸ hw)), ?_⟩
  rcases hjmore with hfull | hlp
  · refine Or.inl ⟨{v : V | v ∈ SPGT.interior W},
      MinimalConnectedIsPath.connectedSet_interior hW, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact hBAt (hWint v hv)
    · refine ⟨W[1]'(by omega), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        rw [PathBasics.mem_interior_iff_of_pathFrom hW]
        refine ⟨List.getElem_mem _, ?_, ?_⟩
        · rw [← hW0]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
        · rw [← hWlast]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
      · rw [← hW0]; exact hWadj01
    · refine ⟨W[W.length - 2]'(by omega), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        rw [PathBasics.mem_interior_iff_of_pathFrom hW]
        refine ⟨List.getElem_mem _, ?_, ?_⟩
        · rw [← hW0]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
        · rw [← hWlast]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
      · have hh := PathBasics.path_adj_succ hW.1 (i := W.length - 2) (by omega)
        rw [HoleArithmetic.getElem_congr_idx W (show W.length - 2 + 1 < W.length by omega)
          (show W.length - 1 < W.length by omega) (by omega), hWlast] at hh
        exact hh.symm
    · intro r hr
      refine hfull r ?_ (fun he => hzAt (he ▸ hBAt (hWint r hr)))
        ((PathBasics.mem_interior_iff_of_pathFrom hW).mp hr).2.2
      refine List.mem_append_right _ ?_
      have hr' := (PathBasics.mem_interior_iff_of_pathFrom hW).mp hr
      obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hr'.1
      have hn0 : n ≠ 0 := by
        intro he
        exact hr'.2.1 (by rw [← hnw, HoleArithmetic.getElem_congr_idx W hn (by omega) he, hW0])
      have hidx : n - 1 < (W.drop 1).length := by simp only [List.length_drop]; omega
      have hh := List.getElem_mem hidx
      rw [List.getElem_drop, HoleArithmetic.getElem_congr_idx W
        (show 1 + (n - 1) < W.length by omega) hn (by omega), hnw] at hh
      exact hh
  · exact Or.inr hlp

omit [DecidableEq V] [Fintype V] in
/-- The **second** case of the hat argument of 21.2(4), printed p. 133.

PAPER: *"Now suppose that `i > m`, and so `s = t`.  Let `p_m-r₁-⋯-r_k-y` be a path from `p_m`
to `y` with interior in `A_{t−1}`.  Again, `z-x_{t+1}-p₁-⋯-p_m-r₁-⋯-r_k-y-z` is a hole of
length `≥ 6`, and its only `X_t`-complete vertices are `z, y`.  By 2.10 `X_t` contains a hat or
leap.  By (1) it contains no leap, so there exists `x ∈ X_t` nonadjacent to all
`x_{t+1}, p₁,…,p_m, r₁,…,r_k`.  Since `p_m` is `X_{t−1}`-complete, it follows that `x = x_t`.
Now `{x_{t+1}, p₁,…,p_i, r₁,…,r_k}` (`= F` say) is connected, and catches the triangle
`{y, z, x_t}`; the only neighbour of `z` in `F` is `x_{t+1}`; the only neighbour of `y` in `F`
is `r_k` (because `y` is nonadjacent to `x_{t+1}, p₁,…,p_i`); and the only neighbour of `x_t`
in `F` is `p_i` (because `x_t` is a hat).  Since `x_{t+1}` is not adjacent to `p_i`, this
contradicts 17.1."*

The hypothesis `hbig` is the printed *"suppose that `i > m`"*; the case `i ≤ m` of the same
paragraph is proved in `claim4_hat_gap`. -/
theorem claim4_hat_large_index_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : GoodPath G z A₀ x t p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc3 : SpanY G z A₀ x t Y p)
    (hext : Extended G z A₀ x t p q i s) (hiodd : Odd i)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) (hbig : p.length < i) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  obtain ⟨hpref, hqpath, hqAt, hcov0, hi2, hiq, hst, hsnone, hcover⟩ := id hext
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hpm0 : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hJm : min i p.length = p.length := by omega
  obtain ⟨hJ1p, j, hj, hjbad, hjmore⟩ := claim4_hat_outcome h hp hc3 hext hy hyx hyp
  set m1 : ℕ := min i p.length - 1 with hm1def
  set pm : V := p[m1]'hJ1p with hpmdef
  have hm1e : m1 = p.length - 1 := by omega
  have hpmA : pm ∈ wheelSystemA G z A₀ x t := hpA _ (List.getElem_mem hJ1p)
  have hpmc : VertexComplete G pm (wheelSystemX x (t - 1)) := by
    refine Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
      (WheelSystemBasics.wheelSystemA_no_nbr hpmA)
      (hp.2.2.1 _ (List.getElem_mem hJ1p)).2 ?_
    exact (hp.2.2.2 m1 hJ1p).mpr (by omega)
  have hqJ1 : m1 < q.length := by have := hpref.length_le; omega
  have hpmq : q[m1]'hqJ1 = pm := (hpref.getElem hJ1p).symm
  have hjbadp : ∀ w ∈ p, ¬ G.Adj (x j) w := by
    intro w hw
    refine hjbad w (List.mem_cons_of_mem _ ?_)
    rw [hJm]; simpa using hw
  have hjbadx : ¬ G.Adj (x j) (x (t + 1)) := hjbad _ List.mem_cons_self
  have hmemtakei : ∀ (l : ℕ) (hl : l < q.length), l + 1 < i →
      (q[l]'hl) ∈ (x (t + 1) :: q).take i := by
    intro l hl hli
    have hsplit : (x (t + 1) :: q).take i = x (t + 1) :: q.take (i - 1) := by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp
    rw [hsplit]
    refine List.mem_cons_of_mem _ ?_
    have hlt : l < (q.take (i - 1)).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  have hspm : ¬ G.Adj (x s) pm := by
    have hmem := hmemtakei m1 hqJ1 (by omega)
    rw [hpmq] at hmem
    exact hsnone _ hmem
  have hs : s = t := by
    by_contra hne
    exact hspm (hpmc (x s) ⟨s, by omega, rfl⟩).symm
  have hxtxt1 : ¬ G.Adj (x s) (x (t + 1)) := by
    refine hsnone _ ?_
    have hsplit : (x (t + 1) :: q).take i = x (t + 1) :: q.take (i - 1) := by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp
    rw [hsplit]; exact List.mem_cons_self
  have hjt : j = t := by
    by_contra hne
    exact hjbadp pm (List.getElem_mem hJ1p) (hpmc (x j) ⟨j, by omega, rfl⟩).symm
  obtain ⟨R, hRcon, hRA, ⟨r0, hr0R, hr0adj⟩, ⟨r1, hr1R, hr1adj⟩, hRbad⟩ :
      ∃ R : Set V, ConnectedSet G R ∧ R ⊆ wheelSystemA G z A₀ x t ∧
        (∃ r ∈ R, G.Adj pm r) ∧ (∃ r ∈ R, G.Adj y r) ∧ (∀ r ∈ R, ¬ G.Adj (x j) r) := by
    rcases hjmore with hf | ⟨j', hj', hadj', hnadj'⟩
    · exact hf
    · exfalso
      have hj't : j' = t := by
        by_contra hne
        exact hnadj' (hpmc (x j') ⟨j', by omega, rfl⟩).symm
      rw [hj't] at hadj'
      exact hxtxt1 (by rw [hs]; exact hadj')
  -- the triangle `{y, z, x_t}`
  have hzy : G.Adj z y := hhub.2.2.2.2.1 y hy
  have hzxt1 : G.Adj z (x (t + 1)) := hws.2.2.2.2.2.2 (t + 1) le_rfl
  have hzxt : G.Adj z (x t) := hws.2.2.2.2.2.2 t (by omega)
  have hxty : G.Adj (x t) y := hhub.2.2.2.2.2.1 t (by omega) y hy
  have hxt1notY : x (t + 1) ∉ Y := KiteTailBasics.hub_last_notMem hhub
  have hxt1At : x (t + 1) ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
  have hzAt : z ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
  have hyAt : y ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1 (j := t) (by omega) hy
  have hxtnotAt : x t ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
  set TT : Set V := ({y, z, x t} : Set V) with hTTdef
  have hTri : IsTriangle G TT := by
    refine ⟨Set.ncard_eq_three.mpr ⟨y, z, x t, hzy.ne', hxty.ne', hzxt.ne, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [hTTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hzy.symm
    · exact hxty.symm
    · exact hzy
    · exact absurd rfl huv
    · exact hzxt
    · exact hxty
    · exact hzxt.symm
    · exact absurd rfl huv
  set T : List V := (x (t + 1) :: q).take (i + 1) with hTdef
  set F : Set V := {v : V | v ∈ T} ∪ R with hFdef
  have hTpath : IsPathList G T := PathBasics.isPathList_take hqpath (by omega)
  have hTmem : ∀ w ∈ T, w = x (t + 1) ∨ ∃ (l : ℕ) (hl : l < q.length), l < i ∧
      (q[l]'hl) = w := by
    intro w hw
    have hsplit : T = x (t + 1) :: q.take i := by simp only [hTdef]; simp
    rw [hsplit] at hw
    rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    · obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
      have hli : l < i := by simp only [List.length_take] at hl; omega
      refine Or.inr ⟨l, by simp only [List.length_take] at hl; omega, hli, ?_⟩
      rw [← hlw, List.getElem_take]
  have hmemtake1 : ∀ (l : ℕ) (hl : l < q.length), l < i → (q[l]'hl) ∈ T := by
    intro l hl hli
    have hsplit : T = x (t + 1) :: q.take i := by simp only [hTdef]; simp
    rw [hsplit]
    refine List.mem_cons_of_mem _ ?_
    have hlt : l < (q.take i).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  have hpmT : pm ∈ T := by
    rw [← hpmq]; exact hmemtake1 m1 hqJ1 (by omega)
  have hFAt : ∀ w ∈ F, w = x (t + 1) ∨ w ∈ wheelSystemA G z A₀ x t := by
    rintro w (hw | hw)
    · rcases hTmem w hw with he | ⟨l, hl, -, he⟩
      · exact Or.inl he
      · exact Or.inr (he ▸ hqAt _ (List.getElem_mem hl))
    · exact Or.inr (hRA hw)
  have hFcon : ConnectedSet G F :=
    ConnectedSetUnionAttach.connectedSet_union
      (InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hTpath) hRcon
      (Or.inr ⟨pm, hpmT, r0, hr0R, hr0adj⟩)
  have hFdisj : Disjoint F TT := by
    rw [Set.disjoint_left]
    intro w hwF hwT
    simp only [hTTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hwT
    rcases hFAt w hwF with he | hwA
    · rcases hwT with rfl | rfl | rfl
      · exact hxt1notY (he ▸ hy)
      · exact (hws.2.2.1 (t + 1) le_rfl).2 he.symm
      · have := hws.2.1 (t + 1) le_rfl t (by omega) he.symm
        omega
    · rcases hwT with rfl | rfl | rfl
      · exact hyAt hwA
      · exact hzAt hwA
      · exact hxtnotAt hwA
  have hxt1T : x (t + 1) ∈ T := by
    simp only [hTdef]
    exact List.mem_of_mem_head? (by simp)
  have hFcatch : Catches G F TT := by
    refine ⟨hTri, hFcon, hFdisj, ?_⟩
    intro a ha
    simp only [hTTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨r1, Or.inr hr1R, hr1adj⟩
    · exact ⟨x (t + 1), Or.inl hxt1T, hzxt1⟩
    · obtain ⟨w, hw, hadjw⟩ := hcover t le_rfl
      exact ⟨w, Or.inl hw, hadjw⟩
  have hunique : ∀ w ∈ F, G.Adj z w → w = x (t + 1) := by
    intro w hwF hadj
    rcases hFAt w hwF with he | hwA
    · exact he
    · exact absurd hadj (WheelSystemBasics.wheelSystemA_no_nbr hwA)
  have hxt1q : ∀ (l : ℕ) (hl : l < q.length), G.Adj (x (t + 1)) (q[l]'hl) → l = 0 := by
    intro l hl hadj
    have hcons : G.Adj ((x (t + 1) :: q)[0]'(by simp))
        ((x (t + 1) :: q)[l + 1]'(by simp only [List.length_cons]; omega)) := hadj
    have := (PathBasics.path_adj_iff hqpath (show 0 < (x (t + 1) :: q).length by simp)
      (show l + 1 < (x (t + 1) :: q).length by simp only [List.length_cons]; omega)).mp hcons
    omega
  have hcommon : ∀ w ∈ F, G.Adj (x (t + 1)) w → ¬ G.Adj (x t) w := by
    rintro w (hw | hw) hadj1 hadj2
    · rcases hTmem w hw with he | ⟨l, hl, hli, he⟩
      · exact G.irrefl (he ▸ hadj1)
      · have hl0 : l = 0 := hxt1q l hl (he ▸ hadj1)
        exact hsnone _ (hmemtakei l hl (by omega)) (by rw [hs]; exact he ▸ hadj2)
    · exact hRbad w hw (by rw [hjt]; exact hadj2)
  have honesub : ∀ (w c : V), (∀ a ∈ TT, G.Adj w a → a = c) →
      (G.neighborSet w ∩ TT).ncard ≤ 1 := by
    intro w c hsub
    have hss : (G.neighborSet w ∩ TT) ⊆ ({c} : Set V) := by
      rintro a ⟨ha1, ha2⟩
      exact hsub a ha2 ha1
    calc (G.neighborSet w ∩ TT).ncard ≤ ({c} : Set V).ncard :=
          Set.ncard_le_ncard hss (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
  have hone : ∀ w ∈ F, (G.neighborSet w ∩ TT).ncard ≤ 1 := by
    rintro w (hw | hw)
    · rcases hTmem w hw with he | ⟨l, hl, hli, he⟩
      · subst he
        refine honesub _ z ?_
        intro a ha hadj
        simp only [hTTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl
        · exact absurd hadj.symm hyx
        · rfl
        · exact absurd (by rw [hs]; exact hadj.symm) hxtxt1
      · refine honesub _ (x t) ?_
        intro a ha hadj
        simp only [hTTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl
        · refine absurd (he ▸ hadj.symm) (hyp _ ?_)
          have hlt : l < (q.take i).length := by simp only [List.length_take]; omega
          have hh := List.getElem_mem hlt
          rw [List.getElem_take] at hh
          exact he ▸ hh
        · exact absurd hadj.symm
            (WheelSystemBasics.wheelSystemA_no_nbr (he ▸ hqAt _ (List.getElem_mem hl)))
        · rfl
    · refine honesub _ y ?_
      intro a ha hadj
      simp only [hTTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · rfl
      · exact absurd hadj.symm (WheelSystemBasics.wheelSystemA_no_nbr (hRA hw))
      · exact absurd hadj.symm (fun hc => hRbad w hw (by rw [hjt]; exact hc))
  exact Thm212Claim3Tools.catch_obstruction hGF (F := F) (T := TT) (u := z) (v := x t)
    (z := x (t + 1)) hFcatch (by simp [hTTdef]) (by simp [hTTdef]) hzxt.ne
    hunique hcommon hone

omit [DecidableEq V] [Fintype V] in
/-- The *hat* case of 21.2(4), p. 133.

PAPER: *"So `Y` contains a hat, that is, there exists `y ∈ Y` nonadjacent to
`x_{t+1}, p₁,…,p_i`.  By (3), `y` has a neighbour in `A_{t−1} ∪ {p_j : i+1 ≤ j ≤ m}`.
Suppose first that `i ≤ m`, and let `p_i-r₁-⋯-r_k-y` be a path from `p_i` to `y` with interior
in `A_{t−1} ∪ {p_{i+1},…,p_m}`.  Then `z-x_{t+1}-p₁-⋯-p_i-r₁-⋯-r_k-y-z` is a hole of length
`≥ 6`, and the only `X_t`-complete vertices in this hole are `z, y`. … so some `x ∈ X_t` has
no neighbour in `{x_{t+1},p₁,…,p_i}`, contrary to the choice of `i`.  Now suppose that
`i > m`, and so `s = t`. … Since `x_{t+1}` is not adjacent to `p_i`, this contradicts 17.1.
This proves (4)."*

`hyp` is *"`y` is nonadjacent to `p₁,…,p_i`"* (the entries of `q.take i` are `p₁,…,p_i`). -/
theorem claim4_hat_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : GoodPath G z A₀ x t p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc3 : SpanY G z A₀ x t Y p)
    (hext : Extended G z A₀ x t p q i s) (hiodd : Odd i)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hpref, hqpath, hqAt, hcov0, hi2, hiq, hst, hsnone, hcover⟩ := id hext
  rcases Nat.lt_or_ge p.length i with hbig | hsmall
  · exact claim4_hat_large_index_gap h hp hc1 hc3 hext hiodd hy hyx hyp hbig
  · obtain ⟨hJ1p, j, hj, hjbad, -⟩ := claim4_hat_outcome h hp hc3 hext hy hyx hyp
    obtain ⟨w, hw, hadjw⟩ := hcover j hj
    have hsplit : (x (t + 1) :: q).take (i + 1) = x (t + 1) :: q.take i := by simp
    rw [hsplit] at hw
    refine hjbad w ?_ hadjw
    rcases List.mem_cons.mp hw with he | hw
    · rw [he]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
      have hli : l < i := by simp only [List.length_take] at hl; omega
      have hlp : l < p.length := by omega
      have hlq : l < q.length := by simp only [List.length_take] at hl; omega
      have hwq : q[l]'hlq = w := by rw [← hlw, List.getElem_take]
      have hwp : (p[l]'hlp) = w := by rw [← hwq]; exact hpref.getElem hlp
      rw [← hwp]
      have hlt : l < (p.take (min i p.length)).length := by simp only [List.length_take]; omega
      have hh := List.getElem_mem hlt
      rwa [List.getElem_take] at hh

omit [DecidableEq V] [Fintype V] in
/-- The second assertion of 21.2(4), p. 133.
PAPER: "Suppose `p_i` is not `Y`-complete ... This proves (4)."
The proof excludes the leap and the two hat cases. -/
theorem endgame_claim4_hub_complete_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : GoodPath G z A₀ x t p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc3 : SpanY G z A₀ x t Y p)
    (hext : Extended G z A₀ x t p q i s) (hiodd : Odd i) :
    ∃ hi : i - 1 < q.length, VertexComplete G q[i - 1] Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hpref, hq, hqAt, hcov0, hi2, hiq, hst, hsnone, hcover⟩ := id hext
  obtain ⟨hG, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hG.1.1.1.1
  have hi3 : 3 ≤ i := by obtain ⟨d, hd⟩ := hiodd; omega
  refine ⟨by omega, ?_⟩
  by_contra hnc
  -- the hole `C = z-x_{t+1}-p₁-⋯-p_i-x_s-z`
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
  have hpre : IsPathFrom G ((x (t + 1) :: q).take (i + 1)) (x (t + 1)) q[i - 1] := by
    refine ⟨PathBasics.isPathList_take hq (by omega), by simp, ?_⟩
    simpa only [helem] using getLast?_take_succ (x (t + 1) :: q) i hwhole
  have hsNot : x s ∉ (x (t + 1) :: q).take (i + 1) := by
    intro hm
    have hm' := List.take_subset _ _ hm
    rcases List.mem_cons.mp hm' with he | hm'
    · have hi := hws.2.1 s (by omega) (t + 1) le_rfl he
      omega
    · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := s) (by omega) (hqAt _ hm')
  have hpath : IsPathFrom G (((x (t + 1) :: q).take (i + 1)) ++ [x s]) (x (t + 1)) (x s) := by
    apply PathAttach.isPathFrom_concat hpre hspi hsNot
    intro w hw hne
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hsnone w hw
    · exact (hne (by simpa only [List.mem_singleton, helem] using hw)).elim
  have hzNot : z ∉ ((x (t + 1) :: q).take (i + 1)) ++ [x s] := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_cons.mp (List.take_subset _ _ hm) with he | hm
      · exact (hws.2.2.1 (t + 1) le_rfl).2 he.symm
      · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (hqAt _ hm)
    · exact (hws.2.2.1 s (by omega)).2 (by simpa using (show z = x s by simpa using hm).symm)
  have hzI : ∀ w ∈ SPGT.interior (((x (t + 1) :: q).take (i + 1)) ++ [x s]), ¬ G.Adj z w := by
    intro w hw
    have hd := (PathBasics.mem_interior_iff_of_pathFrom hpath).mp hw
    rcases List.mem_append.mp hd.1 with hw | hw
    · rcases List.mem_cons.mp (List.take_subset _ _ hw) with he | hw
      · exact (hd.2.1 he).elim
      · exact WheelSystemBasics.wheelSystemA_no_nbr (hqAt _ hw)
    · exact (hd.2.2 (by simpa using hw)).elim
  have hlen : (((x (t + 1) :: q).take (i + 1)) ++ [x s]).length = i + 2 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    omega
  have hplen : pathLength (((x (t + 1) :: q).take (i + 1)) ++ [x s]) = i + 1 := by
    rw [PathBasics.pathLength_eq, hlen]
    omega
  have hC : IsHoleList G (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) :=
    PrismBasics.isHoleList_of_path_add_vertex hpath (by rw [hplen]; omega)
      (hws.2.2.2.2.2.2 (t + 1) le_rfl) (hws.2.2.2.2.2.2 s (by omega)) hzNot hzI
  have hClen : (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).length = i + 3 := by
    simp only [List.length_cons, hlen]
  have hzY : VertexComplete G z Y := hhub.2.2.2.2.1
  have hxsY : VertexComplete G (x s) Y := hhub.2.2.2.2.2.1 s (by omega)
  have hzxs : G.Adj z (x s) := hws.2.2.2.2.2.2 s (by omega)
  have htakeS : ∀ w ∈ (x (t + 1) :: q).take (i + 1),
      w ∈ (x (t + 1) :: q).take i ∨ w = q[i - 1] := by
    intro w hw
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact Or.inl hw
    · exact Or.inr (by simpa only [List.mem_singleton, helem] using hw)
  have hCY : ∀ w ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])), w ∉ Y := by
    intro w hw hwY
    rcases List.mem_cons.mp hw with he | hw
    · exact G.irrefl (he ▸ hzY w hwY)
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp (List.take_subset _ _ hw) with he | hw'
      · exact KiteTailBasics.hub_last_notMem hhub (he ▸ hwY)
      · exact Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1 (j := t) (by omega)
          hwY (hqAt w hw')
    · have he : w = x s := by simpa using hw
      exact G.irrefl (he ▸ hxsY w hwY)
  have hnbr : ∀ w ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])),
      (G.Adj w z ∨ G.Adj w (x s)) → VertexComplete G w Y → w = z ∨ w = x s := by
    intro w hw hadjw hcw
    rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    rcases List.mem_append.mp hw with hw | hw
    · rcases htakeS w hw with hw' | he
      · rcases List.mem_cons.mp (List.take_subset _ _ hw') with he | hw''
        · exact absurd (he ▸ hcw) hhub.2.2.2.2.2.2
        · rcases hadjw with hadjw | hadjw
          · exact absurd hadjw.symm (WheelSystemBasics.wheelSystemA_no_nbr (hqAt w hw''))
          · exact absurd hadjw.symm (hsnone w hw')
      · exact absurd (he ▸ hcw) hnc
    · exact Or.inr (by simpa using hw)
  have honly := Thm212OnlyTwoComplete.only_two_complete hBerge hG.2.1 hC
    (by rw [hClen]; omega) hhub.2.1 hhub.2.2.1 hCY (by simp)
    (by simp) hzxs hzY hxsY hnbr
  have h210 := _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_10 G hBerge Y hhub.2.2.1
    (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) hC hCY
    (by simp only [holeLength, hClen]; omega) z (x s) (by simp) (by simp) hzxs hzY hxsY honly
  rcases h210 with ⟨w0, hw0Y, hhat⟩ | ⟨a, haY, b, hbY, hleap⟩
  · -- *"So `Y` contains a hat, that is, there exists `y ∈ Y` nonadjacent to
    -- `x_{t+1}, p₁,…,p_i`."*
    have hnoC := hhat.2.2.2.2.2.2
    have hxt1mem : x (t + 1) ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) := by
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      exact List.mem_of_mem_head? (by simp)
    have hxt1nez : x (t + 1) ≠ z := (hws.2.2.1 (t + 1) le_rfl).2
    have hxt1nes : x (t + 1) ≠ x s := by
      intro he
      have := hws.2.1 (t + 1) le_rfl s (by omega) he
      omega
    refine claim4_hat_gap h hp hc1 hc3 hext hiodd hw0Y
      (hnoC (x (t + 1)) hxt1mem hxt1nez hxt1nes) ?_
    intro w hw hadj
    have hwmem : w ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) := by
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      have : (x (t + 1) :: q).take (i + 1) = x (t + 1) :: q.take i := by
        simp [List.take_succ_cons]
      rw [this]
      exact List.mem_cons_of_mem _ hw
    have hwq : w ∈ q := List.mem_of_mem_take hw
    refine hnoC w hwmem ?_ ?_ hadj
    · intro he
      exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (he ▸ hqAt w hwq)
    · intro he
      exact Thm203Prelim.x_notMem_wheelSystemA hws (j := s) (by omega) (he ▸ hqAt w hwq)
  · -- *"Suppose it contains a leap; then there are nonadjacent `y₁,y₂ ∈ Y` such that
    -- `y₁-x_{t+1}-p₁-⋯-p_i-y₂` is a path."*
    exfalso
    have hnd : (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).Nodup := hC.2.1
    have hMideq : (x (t + 1) :: q).take (i + 1) = x (t + 1) :: q.take i := by
      simp [List.take_succ_cons]
    have hMidlen : ((x (t + 1) :: q).take (i + 1)).length = i + 1 := by
      simp only [List.length_take, List.length_cons]; omega
    have haC : a ∉ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) :=
      fun hm => hCY a hm haY
    have hbC : b ∉ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) :=
      fun hm => hCY b hm hbY
    have haz : a ≠ z := fun he => haC (by rw [he]; simp)
    have hbz : b ≠ z := fun he => hbC (by rw [he]; simp)
    have has : a ≠ x s := fun he => haC (by rw [he]; simp)
    have hbs : b ≠ x s := fun he => hbC (by rw [he]; simp)
    have haMid : a ∉ (x (t + 1) :: q).take (i + 1) :=
      fun hm => haC (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
    have hbMid : b ∉ (x (t + 1) :: q).take (i + 1) :=
      fun hm => hbC (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
    have hxsidx : (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s]))[i + 2]'(by omega) = x s := by
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simp
    have hgood : IsLeapForPath (G.deleteEdges {s(x s, z)})
        (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) a b := by
      rcases hleap with hl | hl
      · -- head `x s`, last `z`: impossible, the rotation at `x s` ends at `p_i`
        exfalso
        obtain ⟨-, k, hhd, hlst, -⟩ := hl
        have hrot := rotate_index_eq hnd (j := i + 2) (by omega) hhd hxsidx
        rw [hrot] at hlst
        have hlen' : ((z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).rotate (i + 2)).length
            = i + 3 := by rw [List.length_rotate]; omega
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlst
        have hg : ((z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).rotate (i + 2))[
            ((z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).rotate (i + 2)).length - 1]'
            (by omega) = z := Option.some.inj hlst
        rw [List.getElem_rotate] at hg
        have hidx : (((z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).rotate (i + 2)).length
            - 1 + (i + 2)) % (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).length
            = i + 1 := by
          rw [hlen']
          rw [show (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).length = i + 3 by omega]
          have : i + 3 - 1 + (i + 2) = (i + 1) + (i + 3) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [HoleArithmetic.getElem_congr_idx _ _ (show i + 1 <
          (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).length by omega) hidx] at hg
        have hz0 : (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s]))[0]'(by omega) = z := rfl
        have := hnd.getElem_inj_iff.mp (hg.trans hz0.symm)
        omega
      · obtain ⟨-, k, hhd, hlst, hlp⟩ := hl
        have hrot := rotate_index_eq hnd (j := 0) (by omega) hhd rfl
        rw [hrot, List.rotate_zero] at hlp
        exact hlp
    obtain ⟨-, -, hab, hnab0, hAdjA, hAdjB⟩ := hgood
    have hbridge : ∀ (c w : V), c ≠ x s → c ≠ z →
        ((G.deleteEdges {s(x s, z)}).Adj c w ↔ G.Adj c w) := by
      intro c w hcz hcy
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hcz h1
      · exact hcy h1
    have hCidx : ∀ (m : ℕ) (hm : m < ((x (t + 1) :: q).take (i + 1)).length)
        (h2 : m + 1 < (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).length),
        (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s]))[m + 1]'h2 =
          ((x (t + 1) :: q).take (i + 1))[m]'hm := by
      intro m hm h2
      simp only [List.getElem_cons_succ]
      exact List.getElem_append_left hm
    have hnab : ¬ G.Adj a b := fun hq => hnab0 ((hbridge a b has haz).mpr hq)
    have hM0 : ((x (t + 1) :: q).take (i + 1))[0]'(by omega) = x (t + 1) :=
      PathBasics.getElem_zero_of_head? hpre.2.1 (by omega)
    have hMi : ((x (t + 1) :: q).take (i + 1))[i]'(by omega) = q[i - 1] := by
      have hh := PathBasics.getElem_last_of_getLast? hpre.2.2 (show 0 < _ by omega)
      rw [HoleArithmetic.getElem_congr_idx _ (show i < ((x (t + 1) :: q).take (i + 1)).length
        by omega) (show ((x (t + 1) :: q).take (i + 1)).length - 1 <
        ((x (t + 1) :: q).take (i + 1)).length by omega) (by omega)]
      exact hh
    have hAM : G.Adj a (x (t + 1)) := by
      have hq0 := (hAdjA 1 (by omega)).mpr (Or.inr (Or.inl rfl))
      rw [hCidx 0 (by omega) (by omega), hM0] at hq0
      exact (hbridge a _ has haz).mp hq0
    have hAother : ∀ w ∈ (x (t + 1) :: q).take (i + 1), w ≠ x (t + 1) → ¬ G.Adj a w := by
      intro w hw hwne hcon
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
      have hq0 := (hAdjA (m + 1) (by omega)).mp
        (by rw [hCidx m hm (by omega)]; exact (hbridge a _ has haz).mpr hcon)
      have hm0 : m = 0 := by
        simp only [List.length_cons, List.length_append, hMidlen] at hq0
        omega
      subst hm0
      exact hwne hM0
    have hBM : G.Adj b q[i - 1] := by
      have hq0 := (hAdjB (i + 1) (by omega)).mpr (Or.inr (Or.inl (by rw [hClen]; omega)))
      rw [hCidx i (by omega) (by omega), hMi] at hq0
      exact (hbridge b _ hbs hbz).mp hq0
    have hBother : ∀ w ∈ (x (t + 1) :: q).take (i + 1), w ≠ q[i - 1] → ¬ G.Adj b w := by
      intro w hw hwne hcon
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
      have hq0 := (hAdjB (m + 1) (by omega)).mp
        (by rw [hCidx m hm (by omega)]; exact (hbridge b _ hbs hbz).mpr hcon)
      have hmi : m = i := by
        simp only [List.length_cons, List.length_append, hMidlen] at hq0
        omega
      subst hmi
      exact hwne hMi
    have hL : IsPathFrom G (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b])) a b :=
      PathAttach.isPathFrom_cons_concat hpre hAM hBM hnab hab haMid hbMid hAother hBother
    have hLlen : pathLength (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b])) = i + 2 := by
      rw [PathAttach.pathLength_cons_append_singleton, hMidlen]
    -- 13.6 applied to this odd path with ends `X_t`-complete
    have hXcomp : ∀ w : V, w ∈ Y → VertexComplete G w (wheelSystemX x t) := by
      rintro w hwY u ⟨j, hj, rfl⟩
      exact (hhub.2.2.2.2.2.1 j (by omega) w hwY).symm
    have hLcomplete : ∀ w ∈ (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b])),
        VertexComplete G w (wheelSystemX x t) → w = a ∨ w = b := by
      intro w hw hwc
      rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_cons.mp (by rwa [hMideq] at hw) with he | hw'
        · exfalso
          have hh := hws.2.2.2.2.2.1 (t + 1) (by omega) le_rfl
          simp only [Nat.add_sub_cancel] at hh
          exact hh (he ▸ hwc)
        · exact absurd hwc (WheelSystemBasics.wheelSystemA_no_complete
            (hqAt w (List.mem_of_mem_take hw')))
      · exact Or.inr (by simpa using hw)
    have hXP : wheelSystemX x t ⊆
        {v : V | v ∈ (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b]))}ᶜ := by
      rintro u ⟨j, hj, rfl⟩ hmem
      simp only [Set.mem_ofPred_eq] at hmem
      rcases List.mem_cons.mp hmem with he | hmem
      · exact G.irrefl (he ▸ hhub.2.2.2.2.2.1 j (by omega) a haY)
      rcases List.mem_append.mp hmem with hmem | hmem
      · rcases List.mem_cons.mp (by rwa [hMideq] at hmem) with he | hmem'
        · have := hws.2.1 j (by omega) (t + 1) le_rfl he
          omega
        · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega)
            (hqAt _ (List.mem_of_mem_take hmem'))
      · exact G.irrefl ((by simpa using hmem : x j = b) ▸
          hhub.2.2.2.2.2.1 j (by omega) b hbY)
    have h136 := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1
      (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b])) a b hL
      (by rw [hLlen]; obtain ⟨d, hd⟩ := hiodd; exact ⟨d + 1, by omega⟩)
      (wheelSystemX x t) hXP (Thm203Prelim.anticonnected_wheelSystemX hws t (by omega))
      (hXcomp a haY) (hXcomp b hbY)
    rcases h136 with ⟨u, hu, v, hv, hedge⟩ | ⟨h3, -⟩
    · rcases hLcomplete u hu hedge.2.1 with rfl | rfl <;>
        rcases hLcomplete v hv hedge.2.2 with he | he
      · exact G.irrefl (he ▸ hedge.1)
      · exact hnab (he ▸ hedge.1)
      · exact hnab (he ▸ hedge.1).symm
      · exact G.irrefl (he ▸ hedge.1)
    · rw [hLlen] at h3
      omega


omit [DecidableEq V] [Fintype V] in
/-- Claim 21.2(4), p. 133.
PAPER: "`i` is odd, and `p_i` is `Y`-complete."
The hole, hat, and leap argument in that claim proves these two assertions. -/
theorem endgame_claim4_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : GoodPath G z A₀ x t p) (hc1 : NoOddLeapPath G z A₀ x t)
    (hc3 : SpanY G z A₀ x t Y p) (hext : Extended G z A₀ x t p q i s) :
    Odd i ∧ ∃ hi : i - 1 < q.length, VertexComplete G q[i - 1] Y := by
  classical
  have := Fintype.ofFinite V
  have hi := extended_index_odd h hext
  exact ⟨hi, endgame_claim4_hub_complete_gap h hp hc1 hc3 hext hi⟩

end PaperLib.PerfectGraph.ProofLemmas.Thm212
end
