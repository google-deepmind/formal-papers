/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TrajectoryAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.AntipathPrefix
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.StaircaseEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.SetOntoTriangle
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# When the last trajectory vertex sees the left class

Consider the trajectory `a-w₁-⋯-wₙ` of a left star in a strongly maximal staircase. If `wₙ` has a
neighbour in `A`, then the conclusion about trajectories holds. Otherwise a parity argument gives an
antipath, or two vertices of the trajectory can be added to the strip, which contradicts maximality.

## Main results

* `trajectoryConclusion_of_last_has_left_neighbour`: the conclusion when `wₙ` sees `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A vertex that sees some vertex of `A` and misses another is split by a step of the strip. -/
private theorem exists_step_splitting_left_neighbours
    {G : SimpleGraph V} {A C B : Set V} (hS : StepConnected G A C B) {last : V}
    (hnbA : ∃ z ∈ A, G.Adj last z) (hmissA : ∃ z ∈ A, ¬ G.Adj last z) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ G.Adj last a₁ ∧ ¬ G.Adj last a₂ := by
  obtain ⟨c₀, hc₀A, hc₀adj⟩ := hnbA
  obtain ⟨d₀, hd₀A, hd₀adj⟩ := hmissA
  let X : Set V := {z : V | z ∈ A ∧ G.Adj last z}
  let Y : Set V := {z : V | z ∈ A ∧ ¬ G.Adj last z}
  have hXYunion : X ∪ Y = A := by
    ext z
    simp only [X, Y, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hXYdis : Disjoint X Y := Set.disjoint_left.mpr fun _ hzX hzY => hzY.2 hzX.2
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hfirst, hsecond⟩ :=
    hS.exists_step_of_partition X Y (Or.inl hXYunion) hXYdis ⟨c₀, hc₀A, hc₀adj⟩ ⟨d₀, hd₀A, hd₀adj⟩
  have ha₁X : a₁ ∈ X := hfirst.elim id fun hb₁X =>
    absurd hb₁X.1 (Set.disjoint_right.mp hS.disjoint.1 hs.rung₁.right_mem)
  have ha₂Y : a₂ ∈ Y := hsecond.elim id fun hb₂Y =>
    absurd hb₂Y.1 (Set.disjoint_right.mp hS.disjoint.1 hs.rung₂.right_mem)
  exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, ha₁X.2, ha₂Y.2⟩

omit [DecidableEq V] [Fintype V] in
/-- A path whose start is not `W`-complete but which contains a `W`-complete vertex has a prefix
ending at its first `W`-complete vertex. -/
private theorem exists_first_complete_prefix
    {G : SimpleGraph V} {W : Set V} {s t : V} {P : List V}
    (hP : IsPathFrom G P s t) (hsNotW : ¬ VertexComplete G s W)
    (hexP : ∃ k : ℕ, ∃ hk : k < P.length, VertexComplete G (P[k]'hk) W) :
    ∃ (m : ℕ) (hm : m < P.length), 1 ≤ m ∧
      IsPathFrom G (P.take (m + 1)) s (P[m]'hm) ∧
      (∀ z ∈ P.take (m + 1), (VertexComplete G z W ↔ z = P[m]'hm)) ∧
      (∀ (k : ℕ) (hk : k < P.length), VertexComplete G (P[k]'hk) W → m ≤ k) := by
  classical
  have hPpos : 0 < P.length := path_length_pos hP.1
  have hP0 : P[0]'hPpos = s := getElem_zero_of_head? hP.2.1 hPpos
  obtain ⟨hmP, hmW⟩ := Nat.find_spec hexP
  set m : ℕ := Nat.find hexP
  have hmmin : ∀ (k : ℕ) (hk : k < P.length), k < m → ¬ VertexComplete G (P[k]'hk) W :=
    fun k hk hlt hc => Nat.find_min hexP hlt ⟨hk, hc⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · exfalso
      exact hsNotW (((getElem_congr rfl h0 hmP).trans hP0) ▸ hmW)
    · exact h1
  have htakelen : (P.take (m + 1)).length = m + 1 := by simp only [List.length_take]; omega
  have htakeFrom : IsPathFrom G (P.take (m + 1)) s (P[m]'hmP) := by
    refine ⟨isPathList_take hP.1 (by omega), ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take, hP0]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take]
      exact congrArg some (getElem_congr rfl (by omega) (by omega))
  refine ⟨m, hmP, hm1, htakeFrom, ?_, fun k hk hc => Nat.find_le ⟨hk, hc⟩⟩
  intro z hz
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
  rw [List.getElem_take] at hkz
  have hkP : k < P.length := by omega
  have hkm : k ≤ m := by omega
  refine ⟨fun hc => ?_, fun he => he ▸ hmW⟩
  rcases lt_or_eq_of_le hkm with hlt | heq
  · exact absurd (hkz ▸ hc) (hmmin k hkP hlt)
  · rw [← hkz]; exact getElem_congr rfl heq hkP

omit [DecidableEq V] [Fintype V] in
/-- The prefixes of `R` and `R₂` up to their first `W`-complete vertices, together with `[a₁]`,
link `W` onto the triangle `{a, a₁, a₂}`. -/
private theorem setLinkedOntoTriangle_of_first_complete_prefixes
    {G : SimpleGraph V} {A C B : Set V} (hS : StepConnected G A C B)
    {a b : V} {R : List V} (hR : IsBanister G A C B a R b)
    {W : Set V} {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (ha₁W : VertexComplete G a₁ W)
    {m k : ℕ} (hmR : m < R.length) (hmlt : m < R.length - 1) (hkR₂ : k < R₂.length)
    (hP₁ : IsPathFrom G (R.take (m + 1)) a (R[m]'hmR))
    (hu₁ : ∀ z ∈ R.take (m + 1), VertexComplete G z W ↔ z = R[m]'hmR)
    (hP₃ : IsPathFrom G (R₂.take (k + 1)) a₂ (R₂[k]'hkR₂))
    (hu₃ : ∀ z ∈ R₂.take (k + 1), VertexComplete G z W ↔ z = R₂[k]'hkR₂) :
    SetLinkedOntoTriangle G W a a₁ a₂ (R.take (m + 1)) [a₁] (R₂.take (k + 1)) := by
  have ha₁A : a₁ ∈ A := hstep.rung₁.left_mem
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have ha₂A : a₂ ∈ A := hstep.rung₂.left_mem
  have ha₁R₁ : a₁ ∈ R₁ := mem_of_head?_eq_some hstep.rung₁.isPathFrom.2.1
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hRb : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.isPathFrom.2.2 hRpos
  have hRnodup : R.Nodup := path_nodup hR.isPathFrom.1
  have ha₁a : G.Adj a₁ a := (hR.isLeftStar.complete a₁ ha₁A).symm
  have ha₁notR : a₁ ∉ R := fun h => hR.notMem a₁ h (Or.inl (Or.inl ha₁A))
  have hP₁notb : ∀ x ∈ R.take (m + 1), x ≠ b := by
    intro x hx he
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take] at hjx
    have hjlt : j < m + 1 := by simp only [List.length_take] at hj; omega
    have heq : R[j]'(by omega) = R[R.length - 1]'(by omega) := by rw [hjx, he, hRb]
    have := (List.Nodup.getElem_inj_iff hRnodup).mp heq
    omega
  refine ⟨⟨hP₁.1, isPathList_singleton G a₁, hP₃.1⟩, ⟨?_, ?_, ?_⟩,
    ⟨Or.inl hP₁.2.1, Or.inl rfl, Or.inl hP₃.2.1⟩, ⟨?_, ?_, ?_⟩,
    ⟨⟨R[m]'hmR, (isPathFrom_ends_mem hP₁).2, (hu₁ _ (isPathFrom_ends_mem hP₁).2).2 rfl⟩,
      ⟨a₁, List.mem_singleton_self a₁, ha₁W⟩,
      ⟨R₂[k]'hkR₂, (isPathFrom_ends_mem hP₃).2, (hu₃ _ (isPathFrom_ends_mem hP₃).2).2 rfl⟩⟩⟩
  · intro z hz hz'
    exact ha₁notR ((List.mem_singleton.mp hz') ▸ List.mem_of_mem_take hz)
  · intro z hz hz'
    exact hR.notMem z (List.mem_of_mem_take hz)
      (IsRungOfStrip.mem_strip hstep.rung₂ z (List.mem_of_mem_take hz'))
  · intro z hz hz'
    exact hstep.disjoint a₁ ha₁R₁ ((List.mem_singleton.mp hz) ▸ List.mem_of_mem_take hz')
  · intro x hx y hy
    have hya₁ : y = a₁ := List.mem_singleton.mp hy
    refine ⟨fun hadj => ⟨?_, hya₁⟩, fun ⟨hxa, hyy⟩ => hxa ▸ hyy ▸ ha₁a.symm⟩
    by_contra hxa
    have hxint : x ∈ interior R :=
      (mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨List.mem_of_mem_take hx, hxa, hP₁notb x hx⟩
    exact hR.interior_anticomplete hxint (Or.inl (Or.inl ha₁A)) (hya₁ ▸ hadj)
  · intro x hx y hy
    refine ⟨fun hadj => ?_, fun ⟨hxa, hya⟩ => hxa ▸ hya ▸ hR.isLeftStar.complete a₂ ha₂A⟩
    have hyR₂ : y ∈ R₂ := List.mem_of_mem_take hy
    have hxa : x = a := by
      by_contra hxa
      have hxint : x ∈ interior R :=
        (mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨List.mem_of_mem_take hx, hxa, hP₁notb x hx⟩
      exact hR.interior_anticomplete hxint (IsRungOfStrip.mem_strip hstep.rung₂ y hyR₂) hadj
    have hya₂ : y = a₂ := by
      by_contra hya
      rcases IsRungOfStrip.mem_strip hstep.rung₂ y hyR₂ with (h | h) | h
      · exact hya (hstep.rung₂.eq_left y hyR₂ h)
      · exact hR.isLeftStar.anticomplete y (Or.inl h) (hxa ▸ hadj)
      · exact hR.isLeftStar.anticomplete y (Or.inr h) (hxa ▸ hadj)
    exact ⟨hxa, hya₂⟩
  · intro x hx y hy
    have hxa₁ : x = a₁ := List.mem_singleton.mp hx
    have hyR₂ : y ∈ R₂ := List.mem_of_mem_take hy
    refine ⟨fun hadj => ⟨hxa₁, ?_⟩, fun ⟨hx1, hy2⟩ =>
      hx1 ▸ hy2 ▸ (hstep.adj_iff a₁ ha₁R₁ a₂ (mem_of_head?_eq_some hstep.rung₂.isPathFrom.2.1)).2
        (Or.inl ⟨rfl, rfl⟩)⟩
    rcases (hstep.adj_iff a₁ ha₁R₁ y hyR₂).1 (hxa₁ ▸ hadj) with h | h
    · exact h.2
    · exact absurd h.1.symm (fun he => Set.disjoint_left.mp hS.disjoint.1 ha₁A (he ▸ hb₁B))

omit [DecidableEq V] [Fintype V] in
/-- If a step splits the neighbours of `last` in `A`, no vertex of `R` other than `b` can be
complete to `w`. -/
private theorem false_of_complete_vertex_off_right_end_with_step [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a b : V} {R : List V} (hR : IsBanister G A C B a R b)
    {W : Set V} (hWanti : AnticonnectedSet G W) (haNotW : ¬ VertexComplete G a W)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (ha₁W : VertexComplete G a₁ W) (hb₁W : VertexComplete G b₁ W)
    (hb₂W : VertexComplete G b₂ W) (ha₂NotW : ¬ VertexComplete G a₂ W)
    (hother : ∃ r ∈ R, r ≠ b ∧ VertexComplete G r W) : False := by
  have := Fintype.ofFinite V
  classical
  have ha₁A : a₁ ∈ A := hstep.rung₁.left_mem
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have ha₂A : a₂ ∈ A := hstep.rung₂.left_mem
  have hb₂B : b₂ ∈ B := hstep.rung₂.right_mem
  have hb₁R₁ : b₁ ∈ R₁ := mem_of_getLast?_eq_some hstep.rung₁.isPathFrom.2.2
  have ha₂R₂ : a₂ ∈ R₂ := mem_of_head?_eq_some hstep.rung₂.isPathFrom.2.1
  have hb₁a₂ : ¬ G.Adj b₁ a₂ := by
    intro hadj
    rcases (hstep.adj_iff b₁ hb₁R₁ a₂ ha₂R₂).1 hadj with h | h
    · exact Set.disjoint_left.mp hS.disjoint.1 ha₁A (h.1 ▸ hb₁B)
    · exact Set.disjoint_left.mp hS.disjoint.1 ha₂A (h.2 ▸ hb₂B)
  have hb₁a : ¬ G.Adj b₁ a := fun hadj => hR.isLeftStar.anticomplete b₁ (Or.inl hb₁B) hadj.symm
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hRb : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.isPathFrom.2.2 hRpos
  have hexR : ∃ k : ℕ, ∃ hk : k < R.length, VertexComplete G (R[k]'hk) W := by
    obtain ⟨r, hrR, -, hrW⟩ := hother
    obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hrR
    exact ⟨k, hk, hkr ▸ hrW⟩
  obtain ⟨m, hmR, hm1, hP₁, hu₁, hmle⟩ := exists_first_complete_prefix hR.isPathFrom haNotW hexR
  have hmlt : m < R.length - 1 := by
    obtain ⟨r, hrR, hrb, hrW⟩ := hother
    obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hrR
    have hkne : k ≠ R.length - 1 := fun he => hrb (hkr ▸ (getElem_congr rfl he hk).trans hRb)
    have := hmle k hk (hkr ▸ hrW)
    omega
  have hR₂pos : 0 < R₂.length := path_length_pos hstep.rung₂.isPathFrom.1
  have hR₂b : R₂[R₂.length - 1]'(by omega) = b₂ :=
    getElem_last_of_getLast? hstep.rung₂.isPathFrom.2.2 hR₂pos
  have hexR₂ : ∃ k : ℕ, ∃ hk : k < R₂.length, VertexComplete G (R₂[k]'hk) W :=
    ⟨R₂.length - 1, by omega, hR₂b.symm ▸ hb₂W⟩
  obtain ⟨k, hkR₂, hk1, hP₃, hu₃, -⟩ :=
    exists_first_complete_prefix hstep.rung₂.isPathFrom ha₂NotW hexR₂
  have hlink := setLinkedOntoTriangle_of_first_complete_prefixes hS hR hstep ha₁W hmR hmlt hkR₂
    hP₁ hu₁ hP₃ hu₃
  have hlen₁ : pathLength (R.take (m + 1)) = m := by
    simp only [pathLength, List.length_take]; omega
  have hlen₃ : pathLength (R₂.take (k + 1)) = k := by
    simp only [pathLength, List.length_take]; omega
  have hu₂ : ∀ z ∈ [a₁], (VertexComplete G z W ↔ z = a₁) := fun z hz => by
    rw [List.mem_singleton.mp hz]
    exact iff_of_true ha₁W rfl
  rcases short_paths_of_set_linked_onto_triangle G hG W hWanti a a₁ a₂
      (R[m]'hmR) a₁ (R₂[k]'hkR₂) (R.take (m + 1)) [a₁] (R₂.take (k + 1))
      hlink hP₁ ⟨isPathList_singleton G a₁, rfl, rfl⟩ hP₃ hu₁ hu₂ hu₃ with
    hfirst | hsecond
  · rcases hfirst with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h3⟩ <;> omega
  · rcases hsecond with ⟨h3, -⟩ | ⟨-, -, -, hall⟩ | ⟨h1, -⟩
    · omega
    · exact (hall b₁ hb₁W).elim hb₁a hb₁a₂
    · omega

omit [DecidableEq V] [Fintype V] in
/-- A leap in `w` for the extended banister `a₁ :: (R ++ [b₂])` enlarges the staircase and
contradicts maximality. -/
private theorem false_of_leap_on_extended_banister [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    {a b last a₁ b₂ : V} {R w : List V}
    (hR : IsBanister G A C B a R b) (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (h5 : 5 ≤ pathLength (a₁ :: (R ++ [b₂])))
    {x y : V} (hxw : x ∈ w) (hyw : y ∈ w)
    (hleapxy : IsLeapForPath G (a₁ :: (R ++ [b₂])) x y) : False := by
  have := Fintype.ofFinite V
  classical
  have hS : StepConnected G A C B := hK.1.stepConnected
  have hwpos : 0 < w.length := by obtain ⟨k, hk⟩ := hodd; omega
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hwpos
  have hanodup : (a :: w).Nodup := path_nodup hanti.1
  have hwnodup : w.Nodup := (List.nodup_cons.mp hanodup).2
  have hlastW : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  have hlastElem : w[w.length - 1]'(by omega) = last := getElem_last_of_getLast? hlastW hwpos
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hR.isPathFrom.1
  set U : List V := a₁ :: (R ++ [b₂]) with hUdef
  have hUlen : U.length = R.length + 2 := length_cons_append_singleton a₁ b₂ R
  have hUplen : pathLength U = R.length + 1 := pathLength_cons_append_singleton a₁ b₂ R
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  have hRb : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.isPathFrom.2.2 hRpos
  have hUget : ∀ (j : ℕ) (hj : j < R.length), U[j + 1]'(by omega) = R[j]'hj := fun j hj => by
    simp only [hUdef, List.getElem_cons_succ, List.getElem_append_left hj]
  have haw : ∀ (j : ℕ) (hj : j < w.length), j ≠ 0 → G.Adj a (w[j]'hj) := by
    intro j hj hj0
    have h1 : (a :: w)[0]'(by simp only [List.length_cons]; omega) = a := rfl
    have h2 : (a :: w)[j + 1]'(by simp only [List.length_cons]; omega) = w[j]'hj := rfl
    have hnadj : ¬ Gᶜ.Adj a (w[j]'hj) := fun hadj => by
      have := (path_adj_iff hanti.1 (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)).1 (h1.symm ▸ h2.symm ▸ hadj)
      omega
    have hne : a ≠ w[j]'hj := fun he => by
      have := (List.Nodup.getElem_inj_iff hanodup).mp (h1.trans (he.trans h2.symm))
      omega
    by_contra hadj
    exact hnadj ((G.compl_adj a _).mpr ⟨hne, hadj⟩)
  obtain ⟨-, -, hxyne, hxynadj, hxadj, hyadj⟩ := hleapxy
  have hR3 : 3 ≤ pathLength R := by omega
  have hya : ¬ G.Adj y a := fun hadj => by
    have h1 : G.Adj y (U[1]'(by omega)) := by rw [hUget 0 hRpos, hR0]; exact hadj
    rcases (hyadj 1 (by omega)).1 h1 with h | h | h <;> omega
  obtain ⟨ky, hky, hkyy⟩ := List.mem_iff_getElem.mp hyw
  have hky0 : ky = 0 := by
    by_contra hne
    exact hya (hkyy ▸ (haw ky hky hne).symm)
  have hy0 : y = w[0]'hwpos := hkyy ▸ getElem_congr rfl hky0 hky
  obtain ⟨kx, hkx, hkxx⟩ := List.mem_iff_getElem.mp hxw
  have hxyc : Gᶜ.Adj x y := (G.compl_adj x y).mpr ⟨hxyne, hxynadj⟩
  have hkx1 : kx = 1 := by
    have h1 : (a :: w)[kx + 1]'(by simp only [List.length_cons]; omega) = x := hkxx
    have h2 : (a :: w)[0 + 1]'(by simp only [List.length_cons]; omega) = y := hy0.symm
    have := (path_adj_iff hanti.1 (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)).1 (h1.symm ▸ h2.symm ▸ hxyc)
    omega
  have hwlen3 : 3 ≤ w.length := by obtain ⟨kk, hkk⟩ := hodd; omega
  have hxlast : x ≠ last := fun he => by
    have := (List.Nodup.getElem_inj_iff hwnodup).mp (hkxx.trans (he.trans hlastElem.symm)); omega
  have hylast : y ≠ last := fun he => by
    have := (List.Nodup.getElem_inj_iff hwnodup).mp (hkyy.trans (he.trans hlastElem.symm)); omega
  have hxAB : VertexComplete G x (A ∪ B) := fun z hz =>
    hz.elim (hbeforeA x hxw hxlast z) (hwB x hxw z)
  have hyAB : VertexComplete G y (A ∪ B) := fun z hz =>
    hz.elim (hbeforeA y hyw hylast z) (hwB y hyw z)
  have hxout : x ∉ A ∪ B ∪ C := bComplete_not_mem_strip hS (hwB x hxw)
  have hyout : y ∉ A ∪ B ∪ C := bComplete_not_mem_strip hS (hwB y hyw)
  have hxa : G.Adj x a := by
    have h1 := (hxadj 1 (by omega)).2 (Or.inr (Or.inl rfl))
    rw [hUget 0 hRpos, hR0] at h1
    exact h1
  have hxother : ∀ z ∈ R, z ≠ a → ¬ G.Adj x z := by
    intro z hz hza hadj
    obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
    have hj0 : j ≠ 0 := fun he => hza (hjz ▸ (getElem_congr rfl he hj).trans hR0)
    have hxj : G.Adj x (U[j + 1]'(by omega)) := by rw [hUget j hj, hjz]; exact hadj
    rcases (hxadj (j + 1) (by omega)).1 hxj with h | h | h <;> omega
  have hyb : G.Adj y b := by
    have hlt : U.length - 2 < U.length := by omega
    have h1 := (hyadj (U.length - 2) hlt).2 (Or.inr (Or.inl rfl))
    have hidx : U.length - 2 = (R.length - 1) + 1 := by omega
    have heq : U[U.length - 2]'hlt = b := by
      rw [getElem_congr rfl hidx hlt, hUget (R.length - 1) (by omega)]
      exact hRb
    rw [heq] at h1
    exact h1
  have hyother : ∀ z ∈ R, z ≠ b → ¬ G.Adj y z := by
    intro z hz hzb hadj
    obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
    have hjne : j ≠ R.length - 1 := fun he => hzb (hjz ▸ (getElem_congr rfl he hj).trans hRb)
    have hyj : G.Adj y (U[j + 1]'(by omega)) := by rw [hUget j hj, hjz]; exact hadj
    rcases (hyadj (j + 1) (by omega)).1 hyj with h | h | h <;> omega
  exact adjoin_complete_pair_absurd hK hxout
    (staircase_adjoin_complete_pair hS hxout hyout hxAB hyAB hxyne hxynadj
      hR hxa hyb hxother hyother hR3)

omit [DecidableEq V] [Fintype V] in
/-- A short odd antipath across `a₁ :: (R ++ [b₂])` with interior in `w` yields the second
trajectory outcome. -/
private theorem trajectoryConclusion_of_short_antipath
    {G : SimpleGraph V} {A C B : Set V} {a b last a₁ b₂ : V} {R w : List V}
    (hR : IsBanister G A C B a R b) (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length)
    (hshort : pathLength (a₁ :: (R ++ [b₂])) = 3 ∧
      ∃ c d : V, interior (a₁ :: (R ++ [b₂])) = [c, d] ∧
        ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
          ∀ u ∈ interior Q, u ∈ {u : V | u ∈ w}) :
    TrajectoryConclusion G a R b w := by
  obtain ⟨h3, c, d, hint, Q, hQ, hQodd, hQint⟩ := hshort
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hR.isPathFrom.1
  have hUplen : pathLength (a₁ :: (R ++ [b₂])) = R.length + 1 :=
    pathLength_cons_append_singleton a₁ b₂ R
  have hRone : pathLength R = 1 := by omega
  have hUint : interior (a₁ :: (R ++ [b₂])) = R := by
    simp only [interior, List.tail_cons]
    exact List.dropLast_concat
  have hRcd : R = [c, d] := hUint.symm.trans hint
  have hca : c = a := by
    have h := hR.isPathFrom.2.1
    rw [hRcd] at h
    exact Option.some.inj h
  have hdb : d = b := by
    have h := hR.isPathFrom.2.2
    rw [hRcd] at h
    exact Option.some.inj h
  rw [hca, hdb] at hQ
  have hab : G.Adj a b := isPathFrom_ends_adj_of_length_one hR.isPathFrom hRone
  have hQ3 : 3 ≤ Q.length := three_le_length_of_antipath hQ hab
  obtain ⟨mm, hmm1, hmmw, hQeq⟩ := antipath_prefix hanti.1 hQ (fun z hz => hQint z hz) hQ3
  have hQlen : pathLength Q = mm + 1 := by
    have hc : Q.length = mm + 2 := by
      rw [hQeq]
      simp only [List.length_cons, List.length_append, List.length_nil, List.length_take,
        Nat.min_eq_left hmmw]
    simp only [pathLength, hc]
    omega
  have hmmeven : Even mm := by obtain ⟨kk, hkk⟩ := hQodd; exact ⟨mm / 2, by omega⟩
  have hmmlt : mm < w.length := by
    rcases lt_or_eq_of_le hmmw with h | h
    · exact h
    · exfalso; obtain ⟨kk, hkk⟩ := hQodd; obtain ⟨ll, hll⟩ := hodd; omega
  exact ⟨hodd, Or.inr ⟨hRone, mm, hmmeven, hmm1, hmmlt, hQeq ▸ hQ.1⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- When no vertex of `R` is complete to `w`, extending `R` by `a₁` and `b₂` from a splitting step
yields the trajectory conclusion via the Roussel-Rubio odd-path lemma. -/
private theorem trajectoryConclusion_of_no_complete_on_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (P₁ P₂ P₃ : List V), IsEvenPrism G s t P₁ P₂ P₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    {a b last : V} {R w : List V}
    (hR : IsBanister G A C B a R b)
    (hanti : IsAntipathFrom G (a :: w) a last) (hodd : Odd w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B) (hbnotw : b ∉ w)
    (hWanti : AnticonnectedSet G {u : V | u ∈ w})
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (ha₁W : VertexComplete G a₁ {u : V | u ∈ w})
    (hb₂W : VertexComplete G b₂ {u : V | u ∈ w})
    (hcomp : ∀ r ∈ R, ¬ VertexComplete G r {u : V | u ∈ w}) :
    TrajectoryConclusion G a R b w := by
  have := Fintype.ofFinite V
  classical
  have hS : StepConnected G A C B := hK.1.1.stepConnected
  have ha₁A : a₁ ∈ A := hstep.rung₁.left_mem
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have ha₂A : a₂ ∈ A := hstep.rung₂.left_mem
  have hb₂B : b₂ ∈ B := hstep.rung₂.right_mem
  have hRodd : Odd (pathLength R) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a b R hR).2
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hR.isPathFrom.1
  have ha₁b₂ : ¬ G.Adj a₁ b₂ := by
    intro hadj
    rcases (hstep.adj_iff a₁ (mem_of_head?_eq_some hstep.rung₁.isPathFrom.2.1)
        b₂ (mem_of_getLast?_eq_some hstep.rung₂.isPathFrom.2.2)).1 hadj with h | h
    · exact Set.disjoint_left.mp hS.disjoint.1 ha₂A (h.2 ▸ hb₂B)
    · exact Set.disjoint_left.mp hS.disjoint.1 ha₁A (h.1.symm ▸ hb₁B)
  have ha₁a : G.Adj a₁ a := (hR.isLeftStar.complete a₁ ha₁A).symm
  have hb₂b : G.Adj b₂ b := (hR.isRightStar.complete b₂ hb₂B).symm
  have ha₁notR : a₁ ∉ R := fun h => hR.notMem a₁ h (Or.inl (Or.inl ha₁A))
  have hb₂notR : b₂ ∉ R := fun h => hR.notMem b₂ h (Or.inl (Or.inr hb₂B))
  have ha₁ne : a₁ ≠ b₂ := fun he => Set.disjoint_left.mp hS.disjoint.1 ha₁A (he ▸ hb₂B)
  have ha₁other : ∀ z ∈ R, z ≠ a → ¬ G.Adj a₁ z := by
    intro z hz hza hadj
    by_cases hzb : z = b
    · exact hR.isRightStar.anticomplete a₁ (Or.inl ha₁A) (hzb ▸ hadj).symm
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inl ha₁A)) hadj.symm
  have hb₂other : ∀ z ∈ R, z ≠ b → ¬ G.Adj b₂ z := by
    intro z hz hzb hadj
    by_cases hza : z = a
    · exact hR.isLeftStar.anticomplete b₂ (Or.inl hb₂B) (hza ▸ hadj).symm
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inr hb₂B)) hadj.symm
  set U : List V := a₁ :: (R ++ [b₂]) with hUdef
  have hU : IsPathFrom G U a₁ b₂ :=
    isPathFrom_cons_concat hR.isPathFrom ha₁a hb₂b ha₁b₂ ha₁ne ha₁notR hb₂notR ha₁other hb₂other
  have hUplen : pathLength U = R.length + 1 := pathLength_cons_append_singleton a₁ b₂ R
  have hUodd : Odd (pathLength U) := by obtain ⟨mm, hmm⟩ := hRodd; exact ⟨mm + 1, by omega⟩
  have hUmem : ∀ z ∈ U, z = a₁ ∨ z ∈ R ∨ z = b₂ := fun z hz =>
    (mem_cons_append_singleton (x := z) (s := a₁) (t := b₂) (p := R)).1 hz
  have hRw : ∀ z ∈ R, z ∉ w := by
    intro z hz hzw
    obtain ⟨b', hb'B⟩ := hS.nonempty.2
    by_cases hza : z = a
    · exact (List.nodup_cons.mp (path_nodup hanti.1)).1 (hza ▸ hzw)
    by_cases hzb : z = b
    · exact hbnotw (hzb ▸ hzw)
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inr hb'B)) (hwB z hzw b' hb'B)
  have hUW : ∀ z ∈ U, z ∉ {u : V | u ∈ w} := fun z hz hzW => by
    rcases hUmem z hz with hz₁ | hz₂ | hz₃
    · exact bComplete_not_mem_strip hS (hwB z hzW) (hz₁ ▸ Or.inl (Or.inl ha₁A))
    · exact hRw z hz₂ hzW
    · exact bComplete_not_mem_strip hS (hwB z hzW) (hz₃ ▸ Or.inl (Or.inr hb₂B))
  rcases completeEdge_or_leap_or_short_antipath G hG {u : V | u ∈ w} hWanti U a₁ b₂ hU hUW
      hUodd ha₁W hb₂W with hedge | hleap | hshort
  · exfalso
    obtain ⟨u, hu, v, hv, huv, huW, hvW⟩ := hedge
    rcases hUmem u hu with hu₁ | hu₂ | hu₃ <;> rcases hUmem v hv with hv₁ | hv₂ | hv₃
    · exact huv.ne (hu₁.trans hv₁.symm)
    · exact hcomp v hv₂ hvW
    · exact ha₁b₂ (hu₁ ▸ hv₃ ▸ huv)
    · exact hcomp u hu₂ huW
    · exact hcomp u hu₂ huW
    · exact hcomp u hu₂ huW
    · exact ha₁b₂ (hv₁ ▸ hu₃ ▸ huv.symm)
    · exact hcomp v hv₂ hvW
    · exact huv.ne (hu₃.trans hv₃.symm)
  · obtain ⟨h5, x, hxW, y, hyW, hleapxy⟩ := hleap
    exact (false_of_leap_on_extended_banister hK.1 hR hanti hodd hbeforeA hwB h5
      hxW hyW hleapxy).elim
  · exact trajectoryConclusion_of_short_antipath hR hanti hodd hshort

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase be strongly maximal, `a-R-b` a banister, and `a-w` an odd antipath trajectory
as in the setting. If the last vertex of `w` has a neighbour in `A` and also misses a vertex of `A`,
then the conclusion about trajectories holds. -/
theorem trajectoryConclusion_of_last_has_left_neighbour [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (P₁ P₂ P₃ : List V), IsEvenPrism G s t P₁ P₂ P₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    {a b last : V} {R w : List V}
    (hR : IsBanister G A C B a R b)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hbnotw : b ∉ w)
    (hnbA : ∃ z ∈ A, G.Adj last z)
    (hmissA : ∃ z ∈ A, ¬ G.Adj last z) :
    TrajectoryConclusion G a R b w := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hwpos : 0 < w.length := by obtain ⟨k, hk⟩ := hodd; omega
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hwpos
  have hlastW : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  have hlastw : last ∈ w := mem_of_getLast?_eq_some hlastW
  set W : Set V := {u : V | u ∈ w}
  have hWanti : AnticonnectedSet G W :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_tail hanti.1 (by simp only [List.length_cons]; omega))
  have haNotW : ¬ VertexComplete G a W := by
    intro hc
    have hp := path_adj_succ hanti.1 (i := 0) (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp
    exact hp.2 (hc _ (List.getElem_mem hwpos))
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hlasta₁, hlasta₂⟩ :=
    exists_step_splitting_left_neighbours hS hnbA hmissA
  have ha₁A : a₁ ∈ A := hstep.rung₁.left_mem
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have hb₂B : b₂ ∈ B := hstep.rung₂.right_mem
  have ha₁W : VertexComplete G a₁ W := fun z hz =>
    if hzl : z = last then hzl ▸ hlasta₁.symm else (hbeforeA z hz hzl a₁ ha₁A).symm
  have hb₁W : VertexComplete G b₁ W := fun z hz => (hwB z hz b₁ hb₁B).symm
  have hb₂W : VertexComplete G b₂ W := fun z hz => (hwB z hz b₂ hb₂B).symm
  have ha₂NotW : ¬ VertexComplete G a₂ W := fun hc => hlasta₂ (hc last hlastw).symm
  by_cases hcomp : ∃ r ∈ R, VertexComplete G r W
  · by_cases hother : ∃ r ∈ R, r ≠ b ∧ VertexComplete G r W
    · exact (false_of_complete_vertex_off_right_end_with_step hG hS hR hWanti haNotW hstep
        ha₁W hb₁W hb₂W ha₂NotW hother).elim
    · push Not at hother
      have hkey : ∀ z ∈ R, VertexComplete G z W → z = b := fun z hz hc => by
        by_contra hne; exact hother z hz hne hc
      obtain ⟨r, hrR, hrW⟩ := hcomp
      have hrb : r = b := hkey r hrR hrW
      exact ⟨hodd, Or.inl fun z hzR => ⟨hkey z hzR, fun h => h ▸ hrb ▸ hrW⟩⟩
  · push Not at hcomp
    exact trajectoryConclusion_of_no_complete_on_banister hG heven hK hR hanti hodd
      hbeforeA hwB hbnotw hWanti hstep ha₁W hb₂W hcomp

end PaperLib.PerfectGraph
