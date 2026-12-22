/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrepend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.MinorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.CompleteOrLeftStar
import Mathlib.Tactic.TypeStar

/-!
# Vertices missing both banister ends

A vertex outside the staircase adjacent to neither end of the banister satisfies the theorem on
vertices outside a staircase. If it sees the interior of the banister, it is a left star or central.
Otherwise it is minor, and the remaining case is handled by a link argument.

## Main results

* `staircase_vertex_cases_of_nonadj_both_ends`: the outcome for such a vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### List/index bookkeeping -/

/-- Two `getElem`s at provably equal indices agree. -/
private theorem getElem_eq_of_eq {V : Type*} {l : List V} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- The neighbour of `v` on `l` furthest along `l`. -/
private theorem exists_max_adj {V : Type*} (G : SimpleGraph V) (v : V) (l : List V)
    (k0 : ℕ) (hk0 : k0 < l.length) (hk0adj : G.Adj v (l[k0]'hk0)) :
    ∃ (i : ℕ) (hilt : i < l.length), G.Adj v (l[i]'hilt) ∧
      ∀ (m : ℕ) (hm : m < l.length), i < m → ¬ G.Adj v (l[m]'hm) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range l.length).filter
      (fun k => ∃ h : k < l.length, G.Adj v (l[k]'h)) := ⟨_, rfl⟩
  have hmemT : ∀ k : ℕ,
      k ∈ T ↔ (k < l.length ∧ ∃ h : k < l.length, G.Adj v (l[k]'h)) := by
    intro k
    rw [hT, Finset.mem_filter, Finset.mem_range]
  have hne : T.Nonempty := ⟨k0, (hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩⟩
  obtain ⟨hlt, _, hadj⟩ := (hmemT _).mp (Finset.max'_mem T hne)
  refine ⟨T.max' hne, hlt, hadj, ?_⟩
  intro m hm hgt hadjm
  have hle : m ≤ T.max' hne := Finset.le_max' T m ((hmemT m).mpr ⟨hm, hm, hadjm⟩)
  omega

/-- The neighbour of `v` on `l` closest to the front of `l`. -/
private theorem exists_min_adj {V : Type*} (G : SimpleGraph V) (v : V) (l : List V)
    (k0 : ℕ) (hk0 : k0 < l.length) (hk0adj : G.Adj v (l[k0]'hk0)) :
    ∃ (i : ℕ) (hilt : i < l.length), G.Adj v (l[i]'hilt) ∧
      ∀ (m : ℕ) (hm : m < l.length), m < i → ¬ G.Adj v (l[m]'hm) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range l.length).filter
      (fun k => ∃ h : k < l.length, G.Adj v (l[k]'h)) := ⟨_, rfl⟩
  have hmemT : ∀ k : ℕ,
      k ∈ T ↔ (k < l.length ∧ ∃ h : k < l.length, G.Adj v (l[k]'h)) := by
    intro k
    rw [hT, Finset.mem_filter, Finset.mem_range]
  have hne : T.Nonempty := ⟨k0, (hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩⟩
  obtain ⟨hlt, _, hadj⟩ := (hmemT _).mp (Finset.min'_mem T hne)
  refine ⟨T.min' hne, hlt, hadj, ?_⟩
  intro m hm hgt hadjm
  have hle : T.min' hne ≤ m := Finset.min'_le T m ((hmemT m).mpr ⟨hm, hm, hadjm⟩)
  omega

/-! ### Using statement 11.2 of Chudnovsky, Robertson, Seymour and Thomas (2006) in both directions

If `v` is not a left star, then `v` is `B`-complete, and in the same way `v` is `A`-complete. Both
uses of that statement take the same two paths. The path `P` runs from `v` back along `R₀` to
`a₀`, through the neighbour of `v` on `R₀` closest to `a₀`. The path `Q` runs from `v` along `R₀` to
`b₀`, through the neighbour of `v` closest to `b₀`. For the reflected staircase `(B, C, A)`, with
rung `b₀ R₀ᵣ a₀`, the two paths exchange roles. -/
/-- From a vertex `v` outside a staircase that sees the interior of `R₀` and misses both `a₀` and
`b₀`, build paths `P` to `a₀` and `Q` to `b₀` along `R₀` avoiding the strip and the opposite end,
whose interiors are anticomplete to the strip. -/
private theorem exists_banister_paths_from_vertex {V : Type*}
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hlen0 : 3 ≤ pathLength R₀)
    (hv : v ∉ staircaseVertices A C B R₀)
    (ha : ¬ G.Adj v a₀) (hb : ¬ G.Adj v b₀)
    (hintN : ∃ x ∈ interior R₀, G.Adj v x) :
    ∃ (P Q : List V),
      IsPathFrom G P v a₀ ∧ (∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({b₀} : Set V)) ∧
      IsPathFrom G Q v b₀ ∧ (∀ w ∈ Q, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V)) ∧
      G.IsAntiCompleteBetween ({w : V | w ∈ interior P} ∪ {w : V | w ∈ interior Q})
        (A ∪ B ∪ C) := by
  classical
  obtain ⟨hR0, hR0S, -, -, hantiint⟩ := hban
  have hlen4 : 4 ≤ R₀.length := by rw [pathLength.eq_1] at hlen0; omega
  have hjlt : R₀.length - 1 < R₀.length := by omega
  have hzlt : 0 < R₀.length := by omega
  have ha0 : R₀[0]'hzlt = a₀ := getElem_zero_of_head? hR0.head?_eq hzlt
  have hb0 : R₀[R₀.length - 1]'hjlt = b₀ := getElem_last_of_getLast? hR0.getLast?_eq hzlt
  have hvABC : v ∉ A ∪ B ∪ C := fun h => hv (Set.mem_union_right _ h)
  have hvR0 : v ∉ R₀ := fun h => hv (Set.mem_union_left _ h)
  obtain ⟨x, hxint, hvx⟩ := hintN
  obtain ⟨k0, hk0, -, -, hk0x⟩ := exists_getElem_of_mem_interior hR0.isPathList hxint
  obtain ⟨i, hilt, hiadj, hmax⟩ := exists_max_adj G v R₀ k0 hk0 (hk0x ▸ hvx)
  obtain ⟨j, hjltn, hjadj, hmin⟩ := exists_min_adj G v R₀ k0 hk0 (hk0x ▸ hvx)
  have hbounds : ∀ (m : ℕ) (hm : m < R₀.length),
      G.Adj v (R₀[m]'hm) → 1 ≤ m ∧ m + 2 ≤ R₀.length := by
    intro m hm hmadj
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd (ha0 ▸ hmadj) ha
      · exact h
    · by_contra hcon
      exact hb ((getElem_eq_of_eq hm hjlt (by omega)).trans hb0 ▸ hmadj)
  have ⟨hi1, hi2⟩ := hbounds i hilt hiadj
  have ⟨hj1, hj2⟩ := hbounds j hjltn hjadj
  have hij : i < R₀.length - 1 := by omega
  let suf := (R₀.drop i).take (R₀.length - 1 - i + 1)
  let pre := ((R₀.drop 0).take (j - 0 + 1)).reverse
  have hQ : IsPathFrom G (v :: suf) v b₀ := by
    have hcons := isPathFrom_cons_of_unique_adj (isPathFrom_slice hR0.isPathList hij hjlt)
      (fun hh => hvR0 (List.mem_of_mem_drop (List.mem_of_mem_take hh)))
      (fun y hy => ⟨fun hadj => by
        obtain ⟨k, hk, hk1, -, hky⟩ := (mem_slice_iff R₀ (le_of_lt hij) hjlt).mp hy
        have hkeq : k = i := by_contra fun hne => hmax k hk (by omega) (hky ▸ hadj)
        exact hky.symm.trans (getElem_eq_of_eq hk hilt hkeq), fun hyi => hyi ▸ hiadj⟩)
    rwa [hb0] at hcons
  have hP : IsPathFrom G (v :: pre) v a₀ := by
    have hcons := isPathFrom_cons_of_unique_adj
      (isPathFrom_reverse (isPathFrom_slice hR0.isPathList hj1 hjltn))
      (fun hh => hvR0 (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hh))))
      (fun y hy => ⟨fun hadj => by
        obtain ⟨k, hk, -, hk2, hky⟩ :=
          (mem_slice_iff R₀ (Nat.zero_le j) hjltn).mp (List.mem_reverse.mp hy)
        have hkeq : k = j := by_contra fun hne => hmin k hk (by omega) (hky ▸ hadj)
        exact hky.symm.trans (getElem_eq_of_eq hk hjltn hkeq), fun hyj => hyj ▸ hjadj⟩)
    rwa [ha0] at hcons
  refine ⟨v :: pre, v :: suf, hP, ?_, hQ, ?_, ?_⟩
  · rintro w hw (h | h)
    · rcases List.mem_cons.mp hw with rfl | hwP
      · exact hvABC h
      · exact hR0S w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hwP))) h
    · rcases List.mem_cons.mp hw with rfl | hwP
      · exact hvR0 ((h : w = b₀) ▸ List.mem_of_mem_getLast? hR0.getLast?_eq)
      · obtain ⟨k, hk, -, hk2, hkw⟩ :=
          (mem_slice_iff R₀ (Nat.zero_le j) hjltn).mp (List.mem_reverse.mp hwP)
        exact path_ne_of_ne_index hR0.isPathList hk hjlt (by omega)
          (hkw.trans ((h : w = b₀).trans hb0.symm))
  · rintro w hw (h | h)
    · rcases List.mem_cons.mp hw with rfl | hwQ
      · exact hvABC h
      · exact hR0S w (List.mem_of_mem_drop (List.mem_of_mem_take hwQ)) h
    · rcases List.mem_cons.mp hw with rfl | hwQ
      · exact hvR0 ((h : w = a₀) ▸ List.mem_of_mem_head? hR0.head?_eq)
      · obtain ⟨k, hk, hk1, -, hkw⟩ := (mem_slice_iff R₀ (le_of_lt hij) hjlt).mp hwQ
        exact path_ne_of_ne_index hR0.isPathList hk hzlt (by omega)
          (hkw.trans ((h : w = a₀).trans ha0.symm))
  · rintro w (hw | hw)
    · obtain ⟨hwmem, hwv, hwa⟩ := (mem_interior_iff_of_pathFrom hP).mp hw
      obtain ⟨k, hk, -, hk2, hkw⟩ := (mem_slice_iff R₀ (Nat.zero_le j) hjltn).mp
        (List.mem_reverse.mp ((List.mem_cons.mp hwmem).resolve_left hwv))
      have hkne : k ≠ 0 := fun hcon =>
        hwa (hkw.symm.trans ((getElem_eq_of_eq hk hzlt hcon).trans ha0))
      exact hantiint (hkw ▸ getElem_mem_interior hR0.isPathList hk (by omega) (by omega))
    · obtain ⟨hwmem, hwv, hwb⟩ := (mem_interior_iff_of_pathFrom hQ).mp hw
      obtain ⟨k, hk, hk1, -, hkw⟩ := (mem_slice_iff R₀ (le_of_lt hij) hjlt).mp
        ((List.mem_cons.mp hwmem).resolve_left hwv)
      have hkne : k ≠ R₀.length - 1 := fun hcon =>
        hwb (hkw.symm.trans ((getElem_eq_of_eq hk hjlt hcon).trans hb0))
      exact hantiint (hkw ▸ getElem_mem_interior hR0.isPathList hk (by omega) (by omega))

/-- A vertex outside a maximal staircase that sees the strip and the interior of `R₀`, and misses
`a₀` and `b₀`, satisfies the complete-or-star dichotomy in both orientations. -/
private theorem case4Link {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (hvS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x)
    (ha : ¬ G.Adj v a₀) (hb : ¬ G.Adj v b₀)
    (hintN : ∃ x ∈ interior R₀, G.Adj v x) :
    (VertexComplete G v B ∨ IsLeftStar G A C B v) ∧
      (VertexComplete G v A ∨ IsLeftStar G B C A v) := by
  classical
  obtain ⟨P, Q, hP, hPavoid, hQ, hQavoid, hPQint⟩ :=
    exists_banister_paths_from_vertex hK.1.isBanister hK.1.three_le_length hv ha hb hintN
  have hvABC : v ∉ A ∪ B ∪ C := fun h => hv (Set.mem_union_right _ h)
  have hfirst := vertexComplete_B_or_isLeftStar_of_paths G hG hK4 A C B hK.1.stepConnected
    a₀ b₀ R₀ hK.1.isBanister v hvABC hvS hb P Q hP hPavoid hQ hQavoid hPQint
  have hswap := maximalStaircase_swap.mp hK
  have hUC : B ∪ A ∪ C = A ∪ B ∪ C := by rw [Set.union_comm B A]
  have hPQint' : G.IsAntiCompleteBetween
      ({w : V | w ∈ interior Q} ∪ {w : V | w ∈ interior P}) (B ∪ A ∪ C) := by
    rw [hUC]
    rintro w (hw | hw)
    · exact hPQint (Or.inr hw)
    · exact hPQint (Or.inl hw)
  have hsecond := vertexComplete_B_or_isLeftStar_of_paths G hG hK4 B C A hswap.1.stepConnected
    b₀ a₀ R₀.reverse hswap.1.isBanister v (hUC.symm ▸ hvABC) (hUC.symm ▸ hvS) ha Q P
    hQ (hUC.symm ▸ hQavoid) hP (hUC.symm ▸ hPavoid) hPQint'
  exact ⟨hfirst, hsecond⟩

/-- An `A`-complete vertex outside the staircase with no neighbour on `R₀` cannot be adjacent to a
vertex of `B ∪ C` on the first rung of a step. -/
private theorem false_of_step_first_rung_adj {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hS : StepConnected G A C B) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v w : V) (hv : v ∉ staircaseVertices A C B R₀)
    (hnoR₀ : ∀ y ∈ R₀, ¬ G.Adj v y) (hAc : VertexComplete G v A)
    (hwBC : w ∈ B ∪ C) (hadjw : G.Adj v w)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hwR₁ : w ∈ R₁) : False := by
  classical
  have hvABC : v ∉ A ∪ B ∪ C := fun h => hv (Set.mem_union_right _ h)
  have hvR0 : v ∉ R₀ := fun h => hv (Set.mem_union_left _ h)
  have hwS : w ∈ A ∪ B ∪ C := hwBC.elim (fun h => Or.inl (Or.inr h)) Or.inr
  obtain ⟨hr1, hr2, hdis, -⟩ := id hstep
  have ha₁R₁ : a₁ ∈ R₁ := (isPathFrom_ends_mem hr1.isPathFrom).1
  have ha₂R₂ : a₂ ∈ R₂ := (isPathFrom_ends_mem hr2.isPathFrom).1
  let aa : Fin 3 → V := ![a₁, a₂, a₀]
  let bb : Fin 3 → V := ![b₁, b₂, b₀]
  let RR : Fin 3 → List V := ![R₁, R₂, R₀]
  have hformR : FormPrism G aa bb (RR 0) (RR 1) (RR 2) :=
    formPrism_of_banister_and_step hban hstep
  let K : Set V := {y : V | y ∈ RR 0} ∪ {y : V | y ∈ RR 1} ∪ {y : V | y ∈ RR 2}
  have hFK : ({v} : Set V) ⊆ Kᶜ := by
    intro y hy hK
    rw [(hy : y = v)] at hK
    rcases hK with (h | h) | h
    · exact hvABC (IsRungOfStrip.mem_strip hr1 v h)
    · exact hvABC (IsRungOfStrip.mem_strip hr2 v h)
    · exact hvR0 h
  have hFconn : ConnectedSet G ({v} : Set V) := fun p q => by
    have : p = q := Subtype.ext (p.property.trans q.property.symm); rw [this]
  have hFmaj : IsEvenPrism G aa bb (RR 0) (RR 1) (RR 2) →
      ∀ z ∈ ({v} : Set V), ¬ MajorForPrism G aa bb z :=
    fun hev => absurd ⟨aa, bb, RR 0, RR 1, RR 2, hev⟩ hprism
  have ha₁att : a₁ ∈ attachments G ({v} : Set V) K :=
    ⟨Or.inl (Or.inl ha₁R₁), v, rfl, (hAc a₁ hr1.left_mem).symm⟩
  have ha₂att : a₂ ∈ attachments G ({v} : Set V) K :=
    ⟨Or.inl (Or.inr ha₂R₂), v, rfl, (hAc a₂ hr2.left_mem).symm⟩
  have hwatt : w ∈ attachments G ({v} : Set V) K := ⟨Or.inl (Or.inl hwR₁), v, rfl, hadjw.symm⟩
  have hFloc : ¬ LocalForPrism aa bb (RR 0) (RR 1) (RR 2) (attachments G ({v} : Set V) K) := by
    rintro (h | h | h | h | h)
    · exact hdis a₂ (h ha₂att) ha₂R₂
    · exact hdis a₁ ha₁R₁ (h ha₁att)
    · exact hban.notMem a₁ (h ha₁att) (Or.inl (Or.inl hr1.left_mem))
    · have hw3 : w = a₁ ∨ w = a₂ ∨ w = a₀ := by simpa [aa] using h hwatt
      rcases hw3 with rfl | rfl | rfl
      · exact hwBC.elim (Set.disjoint_left.mp hS.disjoint.1 hr1.left_mem)
          (Set.disjoint_left.mp hS.disjoint.2.1 hr1.left_mem)
      · exact hwBC.elim (Set.disjoint_left.mp hS.disjoint.1 hr2.left_mem)
          (Set.disjoint_left.mp hS.disjoint.2.1 hr2.left_mem)
      · exact hban.isLeftStar.notMem hwS
    · have ha3 : a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₀ := by simpa [bb] using h ha₁att
      rcases ha3 with hh | hh | hh
      · exact Set.disjoint_left.mp hS.disjoint.1 hr1.left_mem (hh ▸ hr1.right_mem)
      · exact Set.disjoint_left.mp hS.disjoint.1 hr1.left_mem (hh ▸ hr2.right_mem)
      · exact hban.isRightStar.notMem (Or.inl (Or.inl (hh ▸ hr1.left_mem)))
  have hR₃ : ∀ y ∈ attachments G ({v} : Set V) K, y ∉ RR 2 := fun y ⟨_, f, hf, hadjf⟩ hyR =>
    hnoR₀ y hyR ((hf : f = v) ▸ hadjf).symm
  have h104 := attachments_eq_rung_ends_of_none_in_third G hG
    (by rintro ⟨n, H, K', happ, -⟩; exact hK4 ⟨n, H, K', happ⟩)
    aa bb RR K ({v} : Set V) hformR rfl hFK hFconn hFmaj hFloc hR₃
  exact Set.not_nontrivial_singleton h104.1

/-- An `A`-complete vertex outside the staircase with no neighbour on `R₀` is a left star. -/
private theorem leftStar_of_ACompleteMinor {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hS : StepConnected G A C B) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (hnoR₀ : ∀ y ∈ R₀, ¬ G.Adj v y)
    (hAc : VertexComplete G v A) :
    IsLeftStar G A C B v := by
  refine ⟨fun h => hv (Set.mem_union_right _ h), hAc, fun w hwBC hadjw => ?_⟩
  obtain ⟨c₁, S₁, d₁, c₂, S₂, d₂, hstep0, hmem0⟩ :=
    hS.exists_step w (hwBC.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  rcases hmem0 with h | h
  · exact false_of_step_first_rung_adj G hG hK4 hprism A C B a₀ b₀ R₀ hS hban v w hv hnoR₀ hAc
      hwBC hadjw hstep0 h
  · exact false_of_step_first_rung_adj G hG hK4 hprism A C B a₀ b₀ R₀ hS hban v w hv hnoR₀ hAc
      hwBC hadjw (isStep_symm hstep0) h

/-- For a maximal staircase, a vertex outside it adjacent to neither `a₀` nor `b₀` is minor, or
major and diagonal or central, or a star with a neighbour on the banister. -/
theorem staircase_vertex_cases_of_nonadj_both_ends {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : ¬ G.Adj v a₀) (hb : ¬ G.Adj v b₀) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∨
      (MajorForStaircase G A C B R₀ v ∧
        (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  classical
  have hS : StepConnected G A C B := hK.1.stepConnected
  have hban : IsBanister G A C B a₀ R₀ b₀ := hK.1.isBanister
  have hUC : B ∪ A ∪ C = A ∪ B ∪ C := by rw [Set.union_comm B A]
  by_cases hVS : ∃ y ∈ A ∪ B ∪ C, G.Adj v y
  · by_cases hR0 : ∃ y ∈ R₀, G.Adj v y
    · obtain ⟨x, hxR₀, hvx⟩ := hR0
      have hxa : x ≠ a₀ := by rintro rfl; exact ha hvx
      have hxb : x ≠ b₀ := by rintro rfl; exact hb hvx
      have hxint : x ∈ interior R₀ :=
        (mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hxR₀, hxa, hxb⟩
      obtain ⟨hL, hR⟩ := case4Link G hG hK4 A C B a₀ b₀ R₀ hK v hv hVS ha hb ⟨x, hxint, hvx⟩
      rcases hL with hBc | hls
      · rcases hR with hAc | hrs
        · refine Or.inr (Or.inl ⟨⟨hv, ?_, ?_, x, hxR₀, hvx⟩, Or.inr (Or.inr ⟨hv, ?_, ha, hb⟩)⟩)
          · obtain ⟨p, hp⟩ := hS.nonempty.1
            exact ⟨p, hp, hAc p hp⟩
          · obtain ⟨q, hq⟩ := hS.nonempty.2
            exact ⟨q, hq, hBc q hq⟩
          · rintro y (hy | hy)
            · exact hAc y hy
            · exact hBc y hy
        · -- reflected: a right star gives the star outcome
          refine Or.inr (Or.inr (Or.inr ⟨⟨?_, hrs.complete, hrs.anticomplete⟩, x, hxR₀, hxb, hvx⟩))
          rw [← hUC]; exact hrs.notMem
      · exact Or.inr (Or.inr (Or.inl ⟨hls, x, hxR₀, hxa, hvx⟩))
    · -- `v` is minor, and the first outcome holds
      push Not at hR0
      have hswap : MaximalStaircase G B C A b₀ R₀.reverse a₀ :=
        maximalStaircase_swap.mp hK
      refine Or.inl ⟨⟨hv, Or.inl ?_⟩, ?_, ?_⟩
      · rintro y ⟨hadj, hy | hy⟩
        · exact absurd hadj (hR0 y hy)
        · exact hy
      · -- up to symmetry `v` is `A`-complete, and then it is a left star
        by_cases hAc : VertexComplete G v A
        · exact Or.inl (leftStar_of_ACompleteMinor G hG hK4 hprism A C B a₀ b₀ R₀ hS hban v hv
            hR0 hAc)
        · exact Or.inr hAc
      · -- the same, reflected
        by_cases hBc : VertexComplete G v B
        · refine Or.inl ?_
          have hv' : v ∉ staircaseVertices B C A R₀.reverse := by
            rw [staircaseVertices_swap_ends A C B R₀]; exact hv
          have hR0' : ∀ y ∈ R₀.reverse, ¬ G.Adj v y := fun y hy =>
            hR0 y (List.mem_reverse.mp hy)
          have := leftStar_of_ACompleteMinor G hG hK4 hprism B C A b₀ a₀ R₀.reverse
            hswap.1.stepConnected hswap.1.isBanister v hv' hR0' hBc
          exact ⟨by rw [← hUC]; exact this.notMem, this.complete, this.anticomplete⟩
        · exact Or.inr hBc
  · push Not at hVS
    exact Or.inl (minor_case_of_no_strip_neighbour G A C B a₀ b₀ R₀ hS v hv
      hVS)

end PaperLib.PerfectGraph
