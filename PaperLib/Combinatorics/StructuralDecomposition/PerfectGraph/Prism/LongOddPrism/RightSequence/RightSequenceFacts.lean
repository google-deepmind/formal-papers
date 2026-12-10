/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.TypeStar

/-!
# Facts about right-sequences

This file collects bookkeeping on lists used for right-sequences: initial segments, predecessor
chains, and a classification of `B`-complete vertices outside a staircase.

## Main results

* `bComplete_rightStar_or_major`: a `B`-complete vertex outside is a right star or major
* `exists_predecessor_chain`: the chain of predecessors is an antipath
* `exists_isTrajectoryOfVertex_of_isLeftStar`: a left star has a trajectory

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If `S` is an induced path from `w₀` to `w₁` and `z` is off `S` and adjacent on `S` exactly to
`w₀`, then `z :: S` is an induced path from `z` to `w₁`. -/
theorem isPathFrom_cons_of_adj_iff_head {G : SimpleGraph V} {S : List V} {w₀ w₁ z : V}
    (hS : IsPathFrom G S w₀ w₁) (hz : z ∉ S)
    (hadj : ∀ y ∈ S, (G.Adj z y ↔ y = w₀)) :
    IsPathFrom G (z :: S) z w₁ := by
  have h := glue_path (R := [z]) (S := S) (u₀ := z) (u₁ := z)
    ⟨isPathList_singleton G z, rfl, rfl⟩ hS
    (fun x hx => (List.mem_singleton.mp hx) ▸ hz)
    (by
      intro x hx y hy
      rw [List.mem_singleton.mp hx]
      exact (hadj y hy).trans (and_iff_right rfl).symm)
  exact h

omit [Fintype V] [DecidableEq V] in
/-- In an induced path on at least two vertices, the only neighbour of the
last end among the other path vertices is the penultimate vertex. -/
theorem adj_last_iff_eq_penultimate {G : SimpleGraph V} {p : List V} {u v z : V}
    (hp : IsPathFrom G p u v) (hlen : 2 ≤ p.length) (hz : z ∈ p) :
    G.Adj z v ↔ z = p[p.length - 2]'(by omega) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have hnd : p.Nodup := path_nodup hp.1
  have hlast : p[p.length - 1]'(by omega) = v := getElem_last_of_getLast? hp.2.2 (by omega)
  rw [← hlast, path_adj_iff hp.1 hk (by omega)]
  have heq : (p[k]'hk = p[p.length - 2]'(by omega)) ↔ k = p.length - 2 := hnd.getElem_inj_iff
  rw [heq]
  omega

omit [Fintype V] [DecidableEq V] in
/-- Every initial segment of a right-sequence is a right-sequence. -/
theorem rightSequence_take {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : IsRightSequence G A C B x) (n : ℕ) :
    IsRightSequence G A C B (x.take n) := by
  obtain ⟨⟨hnd, hB⟩, h2, h3⟩ := hx
  refine ⟨⟨hnd.take, ?_⟩, ?_, ?_⟩
  · intro v hv
    exact hB v (List.mem_of_mem_take hv)
  · intro i hi hcomp
    have hix : i < x.length := by
      rw [List.length_take] at hi
      omega
    have hget : (x.take n)[i]'hi = x[i]'hix := List.getElem_take
    rw [hget] at hcomp ⊢
    obtain ⟨y, hy, hny⟩ := h2 i hix hcomp
    refine ⟨y, ?_, hny⟩
    have hin : i ≤ n := by
      rw [List.length_take] at hi
      omega
    rw [List.take_take, min_eq_left hin]
    exact hy
  · intro i hi hanti
    have hix : i < x.length := by
      rw [List.length_take] at hi
      omega
    have hget : (x.take n)[i]'hi = x[i]'hix := List.getElem_take
    rw [hget] at hanti ⊢
    obtain ⟨r, R, hban, y, hy, hny⟩ := h3 i hix hanti
    refine ⟨r, R, hban, y, ?_, hny⟩
    have hin : i ≤ n := by
      rw [List.length_take] at hi
      omega
    rw [List.take_take, min_eq_left hin]
    exact hy

omit [Fintype V] [DecidableEq V] in
/-- Every `B`-complete vertex lies outside the strip of a step-connected strip. -/
theorem bComplete_not_mem_strip {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {v : V} (hv : VertexComplete G v B) :
    v ∉ A ∪ B ∪ C := by
  obtain ⟨⟨hAB, _, _⟩, ⟨_, _⟩, _, hstep, _⟩ := hS
  intro hmem
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstp, hvin⟩ := hstep v hmem
  obtain ⟨hr1, hr2, -, hcross⟩ := hstp
  have hb₁ : b₁ ∈ R₁ := mem_of_getLast?_eq_some hr1.isPathFrom.2.2
  have hb₂ : b₂ ∈ R₂ := mem_of_getLast?_eq_some hr2.isPathFrom.2.2
  rcases hvin with hv1 | hv2
  · have hadj : G.Adj v b₂ := hv b₂ hr2.right_mem
    rcases (hcross v hv1 b₂ hb₂).mp hadj with ⟨-, hba⟩ | ⟨hvb, -⟩
    · exact (Set.disjoint_left.mp hAB hr2.left_mem) (hba ▸ hr2.right_mem)
    · exact G.irrefl (hvb ▸ hv v (hvb ▸ hr1.right_mem))
  · have hadj : G.Adj b₁ v := (hv b₁ hr1.right_mem).symm
    rcases (hcross b₁ hb₁ v hv2).mp hadj with ⟨hba, -⟩ | ⟨-, hvb⟩
    · exact (Set.disjoint_left.mp hAB hr1.left_mem) (hba ▸ hr1.right_mem)
    · exact G.irrefl (hvb ▸ hv v (hvb ▸ hr2.right_mem))

omit [DecidableEq V] [Fintype V] in
/-- A `B`-complete vertex different from the right end of a staircase lies
outside the whole staircase. -/
theorem bComplete_not_mem_staircase [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ v : V} {R₀ : List V} (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hvB : VertexComplete G v B) (hvb : v ≠ b₀) :
    v ∉ staircaseVertices A C B R₀ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hS, hban, -⟩ := hK
  obtain ⟨b, hbB⟩ := hS.nonempty.2
  rintro (hvR | hvS)
  · by_cases hva : v = a₀
    · exact hban.isLeftStar.anticomplete b (Or.inl hbB) (hva ▸ hvB b hbB)
    · have hvint : v ∈ interior R₀ :=
        (mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hvR, hva, hvb⟩
      exact hban.interior_anticomplete hvint (Or.inl (Or.inr hbB)) (hvB b hbB)
  · exact bComplete_not_mem_strip hS hvB hvS

omit [DecidableEq V] [Fintype V] in
/-- A `B`-complete vertex adjacent to the left end is outside the staircase
(in particular it cannot be the right end). -/
theorem bComplete_adj_left_not_mem_staircase [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ v : V} {R₀ : List V} (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hvB : VertexComplete G v B) (hva : G.Adj v a₀) :
    v ∉ staircaseVertices A C B R₀ := by
  classical
  have := Fintype.ofFinite V
  apply bComplete_not_mem_staircase hK hvB
  rintro rfl
  have hlen : 3 ≤ R₀.length := by
    have hpl := hK.three_le_length
    have heq := pathLength.eq_1 R₀
    omega
  have hpos : 0 < R₀.length := by omega
  have hpf := hK.isBanister.isPathFrom
  have hn := path_ends_not_adj hpf.1 hlen
  have h0 : R₀[0]'hpos = a₀ := getElem_zero_of_head? hpf.2.1 hpos
  have hl : R₀[R₀.length - 1]'(by omega) = v := getElem_last_of_getLast? hpf.2.2 hpos
  apply hn
  rw [h0, hl]
  exact hva.symm

omit [Fintype V] [DecidableEq V] in
/-- A major vertex cannot be minor. -/
private theorem not_minor_of_major {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V}
    {R₀ : List V} (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hmaj : MajorForStaircase G A C B R₀ v) :
    ¬ MinorForStaircase G A C B a₀ R₀ b₀ v := by
  obtain ⟨hS, hban, -⟩ := hK
  obtain ⟨-, ⟨a, ha, hva⟩, ⟨b, hb, hvb⟩, ⟨r, hr, hvr⟩⟩ := hmaj
  rintro ⟨-, hloc⟩
  have hma : a ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ :=
    ⟨hva, Or.inr (Or.inl (Or.inl ha))⟩
  have hmb : b ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ :=
    ⟨hvb, Or.inr (Or.inl (Or.inr hb))⟩
  have hmr : r ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ := ⟨hvr, Or.inl hr⟩
  rcases hloc with h | h | h | h
  · exact hban.notMem r hr (h hmr)
  · exact hban.notMem a (h hma) (Or.inl (Or.inl ha))
  · rcases h hmb with hbA | hba
    · exact (Set.disjoint_left.mp hS.disjoint.1 hbA) hb
    · exact hban.isLeftStar.notMem (Or.inl (Or.inr ((Set.mem_singleton_iff.mp hba) ▸ hb)))
  · rcases h hma with haB | hab
    · exact (Set.disjoint_left.mp hS.disjoint.1 ha) haB
    · exact hban.isRightStar.notMem (Or.inl (Or.inl ((Set.mem_singleton_iff.mp hab) ▸ ha)))

omit [DecidableEq V] [Fintype V] in
/-- A major vertex outside a maximal staircase is left-diagonal, right-diagonal or central. -/
theorem major_diagonal_or_central [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (hv : v ∉ staircaseVertices A C B R₀)
    (hmaj : MajorForStaircase G A C B R₀ v) :
    LeftDiagonal G A C B R₀ b₀ v ∨
      RightDiagonal G A C B a₀ R₀ v ∨
      CentralForStaircase G A C B a₀ R₀ b₀ v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hi, -⟩ :=
    existsUnique_staircase_vertex_case G hG hK4 heven h1br A C B a₀ b₀ R₀ hK v hv
  fin_cases i
  · simp only at hi
    exact absurd hi.1 (not_minor_of_major hK.1 hmaj)
  · simpa only [Matrix.cons_val_one, Matrix.head_cons] using hi.2
  · simp only at hi
    rcases hi with ⟨hls, -⟩ | ⟨hrs, -⟩
    · obtain ⟨b, hb, hvb⟩ := hmaj.exists_adj_right
      exact absurd hvb (hls.anticomplete b (Or.inl hb))
    · obtain ⟨a, ha, hva⟩ := hmaj.exists_adj_left
      exact absurd hva (hrs.anticomplete a (Or.inl ha))

omit [DecidableEq V] [Fintype V] in
/-- Classification of a `B`-complete vertex outside the staircase: it is a
right-star or major. -/
theorem bComplete_rightStar_or_major [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (hv : v ∉ staircaseVertices A C B R₀)
    (hvB : VertexComplete G v B) :
    IsRightStar G A C B v ∨ MajorForStaircase G A C B R₀ v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hi, -⟩ :=
    existsUnique_staircase_vertex_case G hG hK4 heven h1br A C B a₀ b₀ R₀ hK v hv
  fin_cases i
  · simp only at hi
    exact Or.inl (hi.2.2.resolve_right (fun h => h hvB))
  · simp only at hi
    exact Or.inr hi.1
  · simp only at hi
    rcases hi with ⟨hls, -⟩ | ⟨hrs, -⟩
    · obtain ⟨hStair, -⟩ := hK
      obtain ⟨b, hb⟩ := hStair.stepConnected.nonempty.2
      exact absurd (hvB b hb) (hls.anticomplete b (Or.inl hb))
    · exact Or.inl hrs

omit [DecidableEq V] [Fintype V] in
/-- An `A`-complete term `x[i]` of a right-sequence has a least earlier nonneighbour `x[h]`. -/
private theorem exists_earliest_nonadj_earlier [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {x : List V} (hx : IsRightSequence G A C B x) {i : ℕ} (hi : i < x.length)
    (hcomp : VertexComplete G (x[i]'hi) A) :
    ∃ (h : ℕ) (hh : h < x.length), h < i ∧ ¬ G.Adj (x[h]'hh) (x[i]'hi) ∧
      ∀ k : ℕ, k < h → ∀ hk : k < x.length, G.Adj (x[k]'hk) (x[i]'hi) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨y, hy, hny⟩ := hx.2.1 i hi hcomp
  have hex : ∃ k : ℕ, ∃ hk : k < x.length, k < i ∧ ¬ G.Adj (x[k]'hk) (x[i]'hi) := by
    obtain ⟨k, hk, hkval⟩ := List.mem_iff_getElem.mp hy
    have hklen : k < (x.take i).length := hk
    rw [List.length_take] at hklen
    have hkx : k < x.length := by omega
    refine ⟨k, hkx, by omega, ?_⟩
    have he : (x.take i)[k]'hk = x[k]'hkx := List.getElem_take
    rw [he] at hkval
    rw [hkval]
    exact hny
  set Q : ℕ → Prop := fun k => ∃ hk : k < x.length, k < i ∧ ¬ G.Adj (x[k]'hk) (x[i]'hi)
  have hQ : ∃ k, Q k := hex
  obtain ⟨hhx, hhi, hnon⟩ := Nat.find_spec hQ
  refine ⟨Nat.find hQ, hhx, hhi, hnon, fun k hkh hk => ?_⟩
  have hn := Nat.find_min hQ hkh
  by_contra hc
  exact hn ⟨hk, by omega, hc⟩

omit [Fintype V] [DecidableEq V] in
/-- Prepending `x[i]` to an antipath starting at its earliest earlier nonneighbour `x[h]` whose
vertices lie at indices at most `h` gives an antipath from `x[i]`. -/
private theorem cons_antipath_of_earliest_nonadj {G : SimpleGraph V} {x L' : List V} {v : V}
    (hnd : x.Nodup) {i h : ℕ} (hi : i < x.length) (hh : h < x.length) (hhi : h < i)
    (hnon : ¬ G.Adj (x[h]'hh) (x[i]'hi))
    (hmin : ∀ k : ℕ, k < h → ∀ hk : k < x.length, G.Adj (x[k]'hk) (x[i]'hi))
    (hL' : IsAntipathFrom G L' (x[h]'hh) v)
    (hidx' : ∀ w ∈ L', ∃ (k : ℕ) (hk : k < x.length), k ≤ h ∧ x[k]'hk = w) :
    IsAntipathFrom G ((x[i]'hi) :: L') (x[i]'hi) v := by
  have hxinot : (x[i]'hi) ∉ L' := by
    intro hmem
    obtain ⟨k, hk, hkh, hkw⟩ := hidx' _ hmem
    have hne : k ≠ i := by omega
    exact hne ((List.Nodup.getElem_inj_iff hnd).mp hkw)
  have hcons : ∀ z ∈ L', (Gᶜ.Adj (x[i]'hi) z ↔ z = x[h]'hh) := by
    intro z hz
    constructor
    · intro hadj
      by_contra hzne
      obtain ⟨k, hk, hkh, hkz⟩ := hidx' z hz
      have hkhlt : k < h := by
        rcases lt_or_eq_of_le hkh with hlt | rfl
        · exact hlt
        · exact absurd hkz.symm hzne
      have ha := hmin k hkhlt hk
      rw [hkz] at ha
      exact ((SimpleGraph.compl_adj G _ _).mp hadj).2 ha.symm
    · rintro rfl
      exact (SimpleGraph.compl_adj G _ _).mpr
        ⟨fun hc => by
          have : i = h := (List.Nodup.getElem_inj_iff hnd).mp hc
          omega,
         fun hc => hnon hc.symm⟩
  exact isPathFrom_cons_of_adj_iff_head hL' hxinot hcons

omit [DecidableEq V] [Fintype V] in
/-- Starting at `x[i]`, follow predecessors until the first term that fails a predicate `LD`
implying `A`-completeness. The chain is an antipath, because each predecessor is the earliest
nonneighbour. -/
theorem exists_predecessor_chain [Finite V] {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : IsRightSequence G A C B x) (LD : V → Prop)
    (hLD : ∀ w : V, LD w → VertexComplete G w A) :
    ∀ (i : ℕ) (hi : i < x.length),
      ∃ (L : List V) (j : ℕ) (hj : j < x.length),
        IsAntipathFrom G L (x[i]'hi) (x[j]'hj) ∧
        (∀ w ∈ L, ∃ (k : ℕ) (hk : k < x.length), k ≤ i ∧ x[k]'hk = w) ∧
        (∀ w ∈ L, w ≠ x[j]'hj → LD w) ∧
        ¬ LD (x[j]'hj) := by
  have := Fintype.ofFinite V
  classical
  have hnd : x.Nodup := hx.1.1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi
    by_cases hLDi : LD (x[i]'hi)
    · obtain ⟨h, hhx, hhi, hhadj, hmin⟩ :=
        exists_earliest_nonadj_earlier hx hi (hLD _ hLDi)
      obtain ⟨L', j, hj, hL', hidx', hLD', hnLD'⟩ := IH h hhi hhx
      have hpath := cons_antipath_of_earliest_nonadj hnd hi hhx hhi hhadj hmin hL' hidx'
      refine ⟨(x[i]'hi) :: L', j, hj, hpath, ?_, ?_, hnLD'⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨i, hi, le_rfl, rfl⟩
        · obtain ⟨k, hk, hkh, hkw⟩ := hidx' w hw
          exact ⟨k, hk, by omega, hkw⟩
      · intro w hw hwne
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hLDi
        · exact hLD' w hw hwne
    · exact ⟨[x[i]'hi], i, hi,
        ⟨isPathList_singleton Gᶜ _, rfl, rfl⟩,
        fun w hw => ⟨i, hi, le_rfl, (List.mem_singleton.mp hw).symm⟩,
        fun w hw hwne => absurd (List.mem_singleton.mp hw) hwne,
        hLDi⟩

omit [DecidableEq V] [Fintype V] in
/-- Every term `x[i]` of a right-sequence has a trajectory forming an antipath through earlier
terms. -/
private theorem exists_trajectoryOfIndex [Finite V] {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : IsRightSequence G A C B x) :
    ∀ (i : ℕ) (hi : i < x.length),
      ∃ (w : List V) (j : ℕ) (hj : j < x.length),
        IsTrajectoryOfIndex G A x i w ∧
        IsAntipathFrom G w (x[i]'hi) (x[j]'hj) ∧
        ∀ z ∈ w, ∃ (k : ℕ) (hk : k < x.length), k ≤ i ∧ x[k]'hk = z := by
  have := Fintype.ofFinite V
  classical
  have hnd : x.Nodup := hx.1.1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi
    by_cases hcomp : VertexComplete G (x[i]'hi) A
    · obtain ⟨h, hhx, hhi, hnon, hmin⟩ := exists_earliest_nonadj_earlier hx hi hcomp
      obtain ⟨w, j, hj, hw, hwpath, hwidx⟩ := IH h hhi hhx
      have hwpos : 0 < w.length := by
        have := hw.1.1
        omega
      have hwhead : w[0]'hwpos = x[h]'hhx := by
        have hhead := hw.1.2
        rw [List.getElem?_eq_getElem hhx] at hhead
        exact getElem_zero_of_head? hhead hwpos
      have hnewpath := cons_antipath_of_earliest_nonadj hnd hi hhx hhi hnon hmin hwpath hwidx
      refine ⟨(x[i]'hi) :: w, j, hj, ?_, hnewpath, ?_⟩
      · refine ⟨⟨by rw [List.length_cons]; omega, ?_⟩, ?_, ?_⟩
        · simp only [List.head?_cons, List.getElem?_eq_getElem hi]
        · obtain ⟨u, hu, a, ha, hnua⟩ := hw.2.1
          refine ⟨u, ?_, a, ha, hnua⟩
          rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_length_pos hwpos)]
          exact hu
        · intro k hk
          cases k with
          | zero =>
            refine ⟨hcomp, i, hi, rfl, h, hhi, hwhead.symm, hnon, fun m hm => hmin m hm (by omega)⟩
          | succ k =>
            have hk' : k + 1 < w.length := by
              rw [List.length_cons] at hk
              omega
            exact hw.2.2 k hk'
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨i, hi, le_rfl, rfl⟩
        · obtain ⟨k, hk, hkh, hkz⟩ := hwidx z hz
          exact ⟨k, hk, by omega, hkz⟩
    · have hnon : ∃ a ∈ A, ¬ G.Adj (x[i]'hi) a := by
        rw [VertexComplete] at hcomp
        push Not at hcomp
        exact hcomp
      refine ⟨[x[i]'hi], i, hi, ?_,
        ⟨isPathList_singleton Gᶜ _, rfl, rfl⟩, ?_⟩
      · refine ⟨⟨by simp only [List.length_singleton, le_refl],
          by simp only [List.head?_cons, List.getElem?_eq_getElem hi]⟩,
          ⟨x[i]'hi, rfl, hnon⟩, ?_⟩
        intro k hk
        rw [List.length_singleton] at hk
        omega
      · intro z hz
        exact ⟨i, hi, le_rfl, (List.mem_singleton.mp hz).symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `x` be a right-sequence for a step-connected strip, and let `a` be a left-star that is not
complete to the terms of `x`. Then `a` has a trajectory `a :: w`. It is an antipath from `a` to some
term of `x`, and every vertex of `w` is a term of `x` that occurs no later than the birth of `a`. -/
theorem exists_isTrajectoryOfVertex_of_isLeftStar [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {x : List V} {a : V}
    (hS : StepConnected G A C B) (hx : IsRightSequence G A C B x)
    (ha : IsLeftStar G A C B a)
    (hanc : ¬ VertexComplete G a {v : V | v ∈ x}) :
    ∃ (w : List V) (i : ℕ) (hi : i < x.length) (j : ℕ) (hj : j < x.length),
      IsTrajectoryOfVertex G A x a (a :: w) ∧
      IsBirth G A C B x a x[i] ∧
      IsAntipathFrom G (a :: w) a (x[j]'hj) ∧
      (∀ z ∈ w, ∃ (k : ℕ) (hk : k < x.length), k ≤ i ∧ x[k]'hk = z) := by
  have := Fintype.ofFinite V
  classical
  have hB := hx.1.2
  have hax : a ∉ x := by
    intro hmem
    obtain ⟨b, hb⟩ := hS.nonempty.2
    exact ha.anticomplete b (Or.inl hb) (hB a hmem b hb)
  have hex : ∃ i : ℕ, ∃ hi : i < x.length, ¬ G.Adj a (x[i]'hi) := by
    rw [VertexComplete] at hanc
    push Not at hanc
    obtain ⟨v, hv, hnav⟩ := hanc
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, hi, hiv ▸ hnav⟩
  set Q : ℕ → Prop := fun i => ∃ hi : i < x.length, ¬ G.Adj a (x[i]'hi)
  have hQ : ∃ i, Q i := hex
  obtain ⟨hi, hani⟩ := Nat.find_spec hQ
  set i := Nat.find hQ
  have hmin : ∀ k : ℕ, k < i → ∀ hk : k < x.length, G.Adj a (x[k]'hk) := by
    intro k hki hk
    have hn := Nat.find_min hQ hki
    by_contra hc
    exact hn ⟨hk, hc⟩
  obtain ⟨w, j, hj, hw, hwpath, hwidx⟩ := exists_trajectoryOfIndex hx i hi
  have hanotw : a ∉ w := by
    intro haw
    obtain ⟨k, hk, -, hkz⟩ := hwidx a haw
    exact hax (hkz ▸ List.getElem_mem hk)
  have hcons : ∀ z ∈ w, (Gᶜ.Adj a z ↔ z = x[i]'hi) := by
    intro z hz
    constructor
    · intro hadj
      by_contra hzne
      obtain ⟨k, hk, hki, hkz⟩ := hwidx z hz
      have hki' : k < i := by
        rcases lt_or_eq_of_le hki with h | rfl
        · exact h
        · exact absurd hkz.symm hzne
      have haadj := hmin k hki' hk
      rw [hkz] at haadj
      exact ((SimpleGraph.compl_adj G _ _).mp hadj).2 haadj
    · rintro rfl
      exact (SimpleGraph.compl_adj G _ _).mpr
        ⟨fun heq => hax (heq ▸ List.getElem_mem hi), hani⟩
  have hapath : IsAntipathFrom G (a :: w) a (x[j]'hj) :=
    isPathFrom_cons_of_adj_iff_head hwpath hanotw hcons
  have hbirth : IsBirth G A C B x a x[i] := by
    refine ⟨ha, hanc, i, hi, rfl, hani, ?_⟩
    intro k hk
    exact hmin k hk (by omega)
  refine ⟨w, i, hi, j, hj, ?_, hbirth, hapath, hwidx⟩
  refine ⟨⟨ha.complete, hax, hanc⟩, i, hi, w, ?_, hw, rfl⟩
  refine ⟨hani, ?_⟩
  intro k hk
  exact hmin k hk (by omega)

end PaperLib.PerfectGraph
