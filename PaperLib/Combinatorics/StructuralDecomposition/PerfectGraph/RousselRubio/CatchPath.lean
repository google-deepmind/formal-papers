/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Segment
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No path in a catching set sees the whole triangle

Let `F` catch a triangle `{a₁, a₂, a₃}` in a graph in `F₇`, where each vertex of `F` sees at most
one triangle vertex. This file shows that no path inside `F` contains a neighbour of each of `a₁,
a₂, a₃`. Such a path, with the triangle, would give an odd wheel or a forbidden prism.

## Main results

* `not_exists_path_through_catch_neighbours`: no such path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Every singleton set is anticonnected. -/
private theorem anticonnected_singleton {V : Type*} {G : SimpleGraph V} (c : V) :
    AnticonnectedSet G ({c} : Set V) := by
  intro u v
  have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
  subst v
  exact SimpleGraph.Reachable.refl u

/-- A nonempty contiguous sublist of an induced path is an induced path. -/
private theorem isPathList_infix {V : Type*} {G : SimpleGraph V} {Q P : List V}
    (hP : IsPathList G P) (hQP : Q <:+: P) (hne : Q ≠ []) : IsPathList G Q := by
  rcases hQP with ⟨L, R, rfl⟩
  have hdrop : IsPathList G ((L ++ Q ++ R).drop L.length) :=
    isPathList_drop hP (by
      have := List.length_pos_of_ne_nil hne
      simp only [List.length_append]
      omega)
  have htake := isPathList_take hdrop (List.length_pos_of_ne_nil hne)
  simpa using htake

/-- The last vertex of a path of length at least two lies in its tail. -/
private theorem last_mem_tail_of_path {V : Type*} {G : SimpleGraph V} {Q : List V} {x y : V}
    (hQ : IsPathFrom G Q x y) (hlen : 2 ≤ Q.length) : y ∈ Q.tail := by
  rcases Q with _ | ⟨q, T⟩
  · simp at hlen
  · simp only [List.tail_cons]
    have hT : T ≠ [] := by intro h; simp [h] at hlen
    apply List.mem_of_mem_getLast?
    simpa [List.getLast?_cons_of_ne_nil hT] using hQ.getLast?_eq

/-- On the hole `b :: a :: Q`, the edge `[b, a]` is a maximal `{c}`-complete segment when `c`
misses the endpoints `x, y` of `Q`. -/
private theorem isSegment_ba_of_three_colored {V : Type*} {G : SimpleGraph V}
    {Q : List V} {x y a b c : V}
    (hQ : IsPathFrom G Q x y) (hQlen : 3 ≤ Q.length) (hhole : IsHoleList G (b :: a :: Q))
    (haY : VertexComplete G a {c}) (hbY : VertexComplete G b {c})
    (hcends : ¬ G.Adj c x ∧ ¬ G.Adj c y) :
    IsSegment G (b :: a :: Q) {c} [b, a] := by
  have htake : ((b :: a :: Q).rotate 0).take 2 = [b, a] := rfl
  rw [← htake]
  apply isSegment_of_run hhole (k := 0) (L := 2) (by omega)
    (by simp only [List.length_cons]; omega)
  · intro t ht
    interval_cases t
    · exact ⟨b, by simp only [List.getElem?_cons_zero, Nat.zero_add,
        Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega : 0 < (b :: a :: Q).length)], hbY⟩
    · exact ⟨a, by simp only [Nat.zero_add,
        Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega : 1 < (b :: a :: Q).length),
        List.getElem?_cons_succ, List.getElem?_cons_zero], haY⟩
  · rintro ⟨d, hdpos, hdY⟩
    have hlt : 2 < (b :: a :: Q).length := by simp only [List.length_cons]; omega
    rw [Nat.mod_eq_of_lt hlt] at hdpos
    have hQhead : Q[0]? = some x := by rw [← List.head?_eq_getElem?]; exact hQ.head?_eq
    have hdpos' : d = x :=
      Option.some_injective _
        (hdpos.symm.trans (by simpa only [List.getElem?_cons_succ] using hQhead))
    subst d
    exact hcends.1 (hdY c rfl).symm
  · rintro ⟨d, hdpos, hdY⟩
    have hlt : 0 + ((b :: a :: Q).length - 1) < (b :: a :: Q).length := by
      simp only [List.length_cons]; omega
    rw [Nat.mod_eq_of_lt hlt] at hdpos
    have hlast : (b :: a :: Q)[(b :: a :: Q).length - 1]? = some y := by
      rw [← List.getLast?_eq_getElem?,
        List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.getLast?_cons_of_ne_nil hQ.ne_nil]
      exact hQ.getLast?_eq
    have hdpos' : d = y :=
      Option.some_injective _ (hdpos.symm.trans (by simpa only [Nat.zero_add] using hlast))
    subst d
    exact hcends.2 (hdY c rfl).symm

/-- A second `{c}`-complete edge on `b :: a :: Q` distinct from `s(a, b)` is vertex-disjoint
from `{a, b}` when `a` and `b` attach only to `x` and `y` and `c` misses `x` and `y`. -/
private theorem disjoint_second_completeEdge {V : Type*} {G : SimpleGraph V}
    {Q : List V} {x y a b c u v : V}
    (ha : ∀ q ∈ Q, G.Adj a q ↔ q = x) (hb : ∀ q ∈ Q, G.Adj b q ↔ q = y)
    (hcends : ¬ G.Adj c x ∧ ¬ G.Adj c y)
    (huC : u ∈ b :: a :: Q) (hvC : v ∈ b :: a :: Q)
    (huvE : EdgeComplete G {c} u v) (hene : s(u, v) ≠ s(a, b)) :
    a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
  have hnot_ab : ∀ {p q : V}, q ∈ b :: a :: Q → EdgeComplete G {c} p q → s(p, q) ≠ s(a, b) →
      p ≠ a ∧ p ≠ b := by
    intro p q hqC hpq hne
    have hqC' : q = b ∨ q = a ∨ q ∈ Q := by simpa only [List.mem_cons] using hqC
    constructor
    · rintro rfl
      rcases hqC' with rfl | rfl | hqQ
      · exact hne rfl
      · exact G.irrefl hpq.1
      · have hqx : q = x := (ha q hqQ).mp hpq.1
        exact hcends.1 (hqx ▸ hpq.2.2 c rfl).symm
    · rintro rfl
      rcases hqC' with rfl | rfl | hqQ
      · exact G.irrefl hpq.1
      · exact hne Sym2.eq_swap
      · have hqy : q = y := (hb q hqQ).mp hpq.1
        exact hcends.2 (hqy ▸ hpq.2.2 c rfl).symm
  have hu := hnot_ab hvC huvE hene
  have hv := hnot_ab huC ⟨huvE.1.symm, huvE.2.2, huvE.2.1⟩ (by rwa [Sym2.eq_swap])
  exact ⟨hu.1.symm, hv.1.symm, hu.2.symm, hv.2.symm⟩

/-- A path `Q` between unique neighbours of `a` and `b` whose interior sees `c` creates an odd
wheel with `{c}` in a Berge graph without odd wheels. -/
private theorem oddWheel_of_three_colored_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hBerge : IsBerge G)
    (hnoOddWheel : ¬ ∃ (C : List V) (Y : Set V), IsOddWheel G C Y)
    (Q : List V) (x y a b c : V)
    (hQ : IsPathFrom G Q x y) (hQlen : 3 ≤ Q.length)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hcQ : c ∉ Q)
    (ha : ∀ q ∈ Q, G.Adj a q ↔ q = x)
    (hb : ∀ q ∈ Q, G.Adj b q ↔ q = y)
    (hcends : ¬ G.Adj c x ∧ ¬ G.Adj c y)
    (hcmid : ∃ z ∈ interior Q, G.Adj c z) : False := by
  classical
  have := Fintype.ofFinite V
  have hQlength : 1 ≤ pathLength Q := by simp only [pathLength]; omega
  have hxy : x ≠ y := isPathFrom_ends_ne hQ hQlength
  have hxQ : x ∈ Q := mem_of_head?_eq_some hQ.head?_eq
  have hyQ : y ∈ Q := mem_of_getLast?_eq_some hQ.getLast?_eq
  have hhole : IsHoleList G (b :: a :: Q) := by
    refine isHoleList_of_path_add_two_vertices hQ hQlength
      ((ha x hxQ).mpr rfl) ((hb y hyQ).mpr rfl) hab haQ hbQ
      (fun hay => hxy.symm ((ha y hyQ).mp hay))
      (fun hbx => hxy ((hb x hxQ).mp hbx))
      (fun q hq h =>
        let hqi := (mem_interior_iff_of_pathFrom hQ).mp hq; hqi.2.1 ((ha q hqi.1).mp h))
      (fun q hq h =>
        let hqi := (mem_interior_iff_of_pathFrom hQ).mp hq; hqi.2.2 ((hb q hqi.1).mp h))
  let Y : Set V := {c}
  have hYanti : AnticonnectedSet G Y := anticonnected_singleton c
  have hCY : ∀ w ∈ b :: a :: Q, w ∉ Y := by
    intro w hw; simp only [List.mem_cons, Y, Set.mem_singleton_iff] at hw ⊢
    rintro rfl; rcases hw with h | h | h
    · exact hbc.ne h.symm
    · exact hac.ne h.symm
    · exact hcQ h
  have haY : VertexComplete G a Y := fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hac
  have hbY : VertexComplete G b Y := fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hbc
  obtain ⟨z, hzint, hcz⟩ := hcmid
  have hzQ : z ∈ Q := interior_subset hzint
  have hzY : VertexComplete G z Y := fun d hd => by rw [Set.mem_singleton_iff.mp hd]; exact hcz.symm
  have he0 : s(a, b) ∈ yEdges G Y (b :: a :: Q) :=
    ⟨a, by simp, b, by simp, rfl, hab, haY, hbY⟩
  have hsecond : ∃ e ∈ yEdges G Y (b :: a :: Q), e ≠ s(a, b) := by
    rcases (completeEdge_parity G hBerge Y hYanti (b :: a :: Q) hCY).2 hhole
      with heven | ⟨u, v, hpair, -, -⟩
    · have hpos : 0 < (yEdges G Y (b :: a :: Q)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(a, b), he0⟩
      have heven' : Even (yEdges G Y (b :: a :: Q)).ncard := heven
      have htwo : 1 < (yEdges G Y (b :: a :: Q)).ncard := by
        rw [Nat.even_iff] at heven'; omega
      exact Set.exists_ne_of_one_lt_ncard htwo s(a, b)
    · exfalso
      have hma : a ∈ ({u, v} : Set V) := hpair ▸ ⟨by simp, haY⟩
      have hmb : b ∈ ({u, v} : Set V) := hpair ▸ ⟨by simp, hbY⟩
      have hmz : z ∈ ({u, v} : Set V) := hpair ▸ ⟨by simp [hzQ], hzY⟩
      have hzxa : z ≠ a := fun h => haQ (h ▸ hzQ)
      have hzxb : z ≠ b := fun h => hbQ (h ▸ hzQ)
      have habne : a ≠ b := hab.ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hma hmb hmz
      rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl <;>
        rcases hmz with rfl | rfl <;> simp_all
  obtain ⟨_, ⟨u, huC, v, hvC, rfl, huvE⟩, hene⟩ := hsecond
  obtain ⟨hau, hav, hbu, hbv⟩ := disjoint_second_completeEdge ha hb hcends huC hvC huvE hene
  have hWheel : IsWheel G (b :: a :: Q) Y := by
    refine ⟨hhole, ?_, Set.singleton_nonempty c, hYanti, hCY,
      a, b, u, v, by simp, by simp, huC, hvC, ⟨hab, haY, hbY⟩, huvE, hau, hav, hbu, hbv⟩
    have heven := hBerge.even_of_isHoleList hhole
    rw [Nat.even_iff] at heven
    simp only [holeLength, List.length_cons] at heven ⊢
    omega
  have hseg := isSegment_ba_of_three_colored hQ hQlen hhole haY hbY hcends
  exact hnoOddWheel ⟨b :: a :: Q, Y, hWheel, [b, a], hseg, by simp [pathLength]⟩

/-- From a path meeting all three vertices of `av` where no path vertex sees two of them,
extracts a minimal three-colored subpath with unique attachments at its ends. -/
private theorem exists_minimal_three_colored_subpath {V : Type*} [Finite V]
    {G : SimpleGraph V} {P : List V} {av : Fin 3 → V}
    (hP : IsPathList G P)
    (hcolor : ∀ q ∈ P, ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj (av i) q ∧ G.Adj (av j) q))
    (hPmeets : ∀ i : Fin 3, ∃ q ∈ P, G.Adj (av i) q) :
    ∃ (Q : List V) (x y : V) (i j k : Fin 3),
      (∀ q ∈ Q, q ∈ P) ∧ IsPathFrom G Q x y ∧ 3 ≤ Q.length ∧
      i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
      (∀ q ∈ Q, G.Adj (av i) q ↔ q = x) ∧
      (∀ q ∈ Q, G.Adj (av j) q ↔ q = y) ∧
      ¬ G.Adj (av k) x ∧ ¬ G.Adj (av k) y ∧
      ∃ z ∈ interior Q, G.Adj (av k) z := by
  classical
  have := Fintype.ofFinite V
  let Meets : List V → Fin 3 → Prop := fun Q i => ∃ q ∈ Q, G.Adj (av i) q
  let Good : List V → Prop := fun Q => Q <:+: P ∧ ∀ i : Fin 3, Meets Q i
  have hex : ∃ n : ℕ, ∃ Q : List V, Good Q ∧ Q.length = n :=
    ⟨P.length, P, ⟨List.infix_refl P, hPmeets⟩, rfl⟩
  obtain ⟨Q, hQgood, hQlen⟩ := Nat.find_spec hex
  have hmin : ∀ R : List V, Good R → Q.length ≤ R.length := fun R hR =>
    hQlen ▸ Nat.find_min' hex ⟨R, hR, rfl⟩
  have hQsub : ∀ q ∈ Q, q ∈ P := hQgood.1.subset
  have hQne : Q ≠ [] := fun hnil => by have := hQgood.2 0; simp [Meets, hnil] at this
  have hQpath : IsPathList G Q := isPathList_infix hP hQgood.1 hQne
  have hQlen3 : 3 ≤ Q.length := by
    choose q hqQ hadjq using hQgood.2
    have hqne : ∀ i j : Fin 3, i ≠ j → q i ≠ q j := fun i j hij heq =>
      hcolor (q i) (hQsub _ (hqQ i)) i j hij ⟨hadjq i, heq ▸ hadjq j⟩
    have hsub : ({q 0, q 1, q 2} : Set V) ⊆ {z : V | z ∈ Q} := by
      rintro z (rfl | rfl | rfl)
      exacts [hqQ 0, hqQ 1, hqQ 2]
    have hcard : ({q 0, q 1, q 2} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hqne 0 1 (by decide), hqne 0 2 (by decide)])
        (Set.toFinite _), Set.ncard_pair (hqne 1 2 (by decide))]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hset : {z : V | z ∈ Q} = (Q.toFinset : Set V) := by ext z; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hQpath.nodup] at hle
    omega
  let x := Q[0]'(by omega)
  let y := Q[Q.length - 1]'(by omega)
  have hQfrom : IsPathFrom G Q x y :=
    ⟨hQpath, by simp [x, List.head?_eq_getElem?], by simp [y, List.getLast?_eq_getElem?]⟩
  have htailQ : Q.tail <:+: Q := by simpa [List.drop_one] using (List.drop_suffix 1 Q).isInfix
  have htailNot : ¬ ∀ k : Fin 3, Meets Q.tail k := fun h => by
    have hle := hmin Q.tail ⟨htailQ.trans hQgood.1, h⟩
    simp only [List.length_tail] at hle; omega
  have hdropNot : ¬ ∀ k : Fin 3, Meets Q.dropLast k := fun h => by
    have hle := hmin Q.dropLast ⟨Q.dropLast_prefix.isInfix.trans hQgood.1, h⟩
    simp only [List.length_dropLast] at hle; omega
  obtain ⟨i, hi⟩ := not_forall.mp htailNot
  obtain ⟨j, hj⟩ := not_forall.mp hdropNot
  have hmem_tail : ∀ q ∈ Q, q ≠ x → q ∈ Q.tail := by
    intro q hq hqx
    rcases Q with _ | ⟨q₀, T⟩
    · simp at hQlen3
    · simp only [List.tail_cons]
      exact (List.mem_cons.mp hq).resolve_left (fun h => hqx (by simpa [x] using h))
  have hmem_drop : ∀ q ∈ Q, q ≠ y → q ∈ Q.dropLast := by
    intro q hq hqy
    have hyget : Q.getLast hQpath.ne_nil = y :=
      Option.some_injective _
        ((List.getLast?_eq_some_getLast hQpath.ne_nil).symm.trans hQfrom.getLast?_eq)
    exact (mem_dropLast_iff hQpath.nodup hQpath.ne_nil).mpr ⟨hq, by simpa [hyget] using hqy⟩
  have hi_only : ∀ q ∈ Q, G.Adj (av i) q → q = x := fun q hq hadj =>
    by_contra fun hqx => hi ⟨q, hmem_tail q hq hqx, hadj⟩
  have hj_only : ∀ q ∈ Q, G.Adj (av j) q → q = y := fun q hq hadj =>
    by_contra fun hqy => hj ⟨q, hmem_drop q hq hqy, hadj⟩
  have hxadj : G.Adj (av i) x := by
    obtain ⟨q, hqQ, hadj⟩ := hQgood.2 i; rwa [← hi_only q hqQ hadj]
  have hyadj : G.Adj (av j) y := by
    obtain ⟨q, hqQ, hadj⟩ := hQgood.2 j; rwa [← hj_only q hqQ hadj]
  have hij : i ≠ j := fun h => by
    subst h; exact hi ⟨y, last_mem_tail_of_path hQfrom (by omega), hyadj⟩
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  obtain ⟨z, hzQ, hzad⟩ := hQgood.2 k
  refine ⟨Q, x, y, i, j, k, hQsub, hQfrom, hQlen3, hij, hik, hjk,
    fun q hq => ⟨hi_only q hq, fun h => h ▸ hxadj⟩,
    fun q hq => ⟨hj_only q hq, fun h => h ▸ hyadj⟩,
    fun h => hcolor x (hQsub x (mem_of_head?_eq_some hQfrom.head?_eq)) k i hik ⟨h, hxadj⟩,
    fun h => hcolor y (hQsub y (mem_of_getLast?_eq_some hQfrom.getLast?_eq)) k j hjk ⟨h, hyadj⟩,
    z, (mem_interior_iff_of_pathFrom hQfrom).mpr ⟨hzQ,
      fun hzx => hcolor z (hQsub z hzQ) k i hik ⟨hzad, hzx ▸ hxadj⟩,
      fun hzy => hcolor z (hQsub z hzQ) k j hjk ⟨hzad, hzy ▸ hyadj⟩⟩, hzad⟩

/-- Let `G` be in `F₇`, let `{a₁, a₂, a₃}` be a triangle, and let `F` catch it, where each vertex of
`F` has at most one neighbour in the triangle. Then no path inside `F` contains a neighbour of `a₁`,
a neighbour of `a₂` and a neighbour of `a₃`. -/
theorem not_exists_path_through_catch_neighbours
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF7 G)
    (A F : Set V) (a₁ a₂ a₃ : V)
    (hA : IsTriangle G A)
    (hAeq : A = {a₁, a₂, a₃})
    (hdistinct : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (hcatch : Catches G F A)
    (hatMostOne : ∀ f ∈ F, ¬ 2 ≤ (G.neighborSet f ∩ A).ncard) :
    ¬ ∃ P : List V,
      IsPathList G P ∧
      (∀ p ∈ P, p ∈ F) ∧
      (∃ b₁ ∈ P, b₁ ∈ F ∧ G.Adj a₁ b₁) ∧
      (∃ b₂ ∈ P, b₂ ∈ F ∧ G.Adj a₂ b₂) ∧
      (∃ b₃ ∈ P, b₃ ∈ F ∧ G.Adj a₃ b₃) := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨P, hP, hPF, ⟨b₁, hb₁P, -, ha₁b₁⟩, ⟨b₂, hb₂P, -, ha₂b₂⟩, ⟨b₃, hb₃P, -, ha₃b₃⟩⟩
  obtain ⟨_, _, hdisjFA, _⟩ := hcatch
  let av : Fin 3 → V := ![a₁, a₂, a₃]
  have havinj : Function.Injective av := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [av]
  have havA : ∀ i : Fin 3, av i ∈ A := by intro i; fin_cases i <;> simp [av, hAeq]
  have hcolor : ∀ f ∈ P, ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj (av i) f ∧ G.Adj (av j) f) := by
    intro f hf i j hij hadj
    have hsub : ({av i, av j} : Set V) ⊆ G.neighborSet f ∩ A := by
      rintro z (rfl | rfl)
      · exact ⟨hadj.1.symm, havA i⟩
      · exact ⟨hadj.2.symm, havA j⟩
    exact hatMostOne f (hPF f hf)
      ((Set.ncard_pair (fun h => hij (havinj h))).symm.trans_le
        (Set.ncard_le_ncard hsub (Set.toFinite _)))
  have hPmeets : ∀ i : Fin 3, ∃ q ∈ P, G.Adj (av i) q := by
    intro i; fin_cases i
    · exact ⟨b₁, hb₁P, ha₁b₁⟩
    · exact ⟨b₂, hb₂P, ha₂b₂⟩
    · exact ⟨b₃, hb₃P, ha₃b₃⟩
  obtain ⟨Q, x, y, i, j, k, hQsub, hQfrom, hQlen3, hij, hik, hjk,
    haexact, hbexact, hcx, hcy, hcmid⟩ :=
    exists_minimal_three_colored_subpath hP hcolor hPmeets
  have htri : ∀ r s : Fin 3, r ≠ s → G.Adj (av r) (av s) := fun r s hrs =>
    hA.2 _ (havA r) _ (havA s) (fun h => hrs (havinj h))
  have hnotQ : ∀ r : Fin 3, av r ∉ Q := fun r h =>
    (Set.disjoint_left.mp hdisjFA) (hPF _ (hQsub _ h)) (havA r)
  exact oddWheel_of_three_colored_path G hG.isBerge
    hG.2.1 Q x y (av i) (av j) (av k) hQfrom hQlen3
    (htri i j hij) (htri i k hik.symm) (htri j k hjk.symm)
    (hnotQ i) (hnotQ j) (hnotQ k) haexact hbexact ⟨hcx, hcy⟩ hcmid

end PaperLib.PerfectGraph
