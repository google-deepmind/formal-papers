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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathToFirstTarget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.PathPrefix
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.RimRemainder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.ThirdVertexNeighbours
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A path from the tail to the rim

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. This file builds a path `z-y-p₁-⋯-p_k` that runs through the interior of
`T` and then the rim, with every property needed to apply the result on paths between two complete
sets. It also restates the result on the third vertex of a short path.

## Main results

* `exists_tail_path_to_rim`: the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `T = z-y-v₁-w` be a path from `z` to a rim vertex `w ∉
{z, x₀, x₁}`, avoiding `x₀` and `x₁`, with `y` and `v₁` not in `Y` and not `Y`-complete. Suppose `y`
is not adjacent to both `x₀` and `x₁`, and has no rim neighbour outside `{z, x₀, x₁}`. Then no rim
neighbour of `v₁` outside `{z, x₀, x₁}` is `Y`-complete. -/
theorem not_vertexComplete_of_adj_third_vertex_short [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (T : List V) (y v₁ w : V) (hTeq : T = [z, y, v₁, w])
    (hpath : IsPathFrom G T z w)
    (hwA : w ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y)
    (h3 : VertexAnticomplete G y ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (u : V) (hu : u ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (huadj : G.Adj v₁ u) :
    ¬ VertexComplete G u Y :=
  not_vertexComplete_of_adj_third_vertex G hG hbsp C Y hopt x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2
    h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hnbc hexh T y v₁ w hTeq hpath hwA havoid hint h3 u hu huadj

/-- The constructed path `z :: P₀` has length at least four. -/
private theorem tail_path_length_ge_four {G : SimpleGraph V} {C : List V} {Y : Set V}
    {x₀ z x₁ y w pn : V} {T P₀ : List V}
    (hpath : IsPathFrom G T z w) (hT4 : 4 ≤ T.length)
    (hTy : T[1]'(by omega) = y)
    (hP₀ : IsPathFrom G P₀ y pn) (hP₀pos : 1 ≤ pathLength P₀)
    (hpnA₀ : pn ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V))) (hpnY : VertexComplete G pn Y)
    (hP₀mem : ∀ q ∈ P₀, q = y ∨ q ∈ interior T ∨ q ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hattach : ∀ (i : ℕ) (hi : i + 2 < T.length),
      VertexAnticomplete G (T[i]'(by omega)) ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (h3 : VertexAnticomplete G y ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hshort_noncomplete : T.length = 4 → ∀ v ∈ interior T, v ≠ y →
      ∀ u ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)), G.Adj v u → ¬ VertexComplete G u Y) :
    4 ≤ pathLength (z :: P₀) := by
  rw [pathLength_cons]
  have hlenP2 : 2 ≤ P₀.length := by unfold pathLength at hP₀pos; omega
  by_contra hcon
  have hP₀len : P₀.length ≤ 3 := by omega
  have hy0 : P₀[0]'(by omega) = y := getElem_zero_of_head? hP₀.2.1 (by omega)
  have hpnlast : P₀[P₀.length - 1]'(by omega) = pn := getElem_last_of_getLast? hP₀.2.2 (by omega)
  rcases (by omega : P₀.length = 2 ∨ P₀.length = 3) with hlen2 | hlen3
  · have hadj := path_adj_succ hP₀.1 (i := 0) (by omega)
    have he : P₀[0 + 1]'(by omega) = pn := by
      rw [← hpnlast]; exact (path_nodup hP₀.1).getElem_inj_iff.mpr (by omega)
    rw [hy0, he] at hadj; exact h3 pn hpnA₀ hadj
  · set q : V := P₀[1]'(by omega)
    have hqmem : q ∈ P₀ := List.getElem_mem _
    have hyq : G.Adj y q := by have h := path_adj_succ hP₀.1 (i := 0) (by omega); rwa [hy0] at h
    have hqpn : G.Adj q pn := by
      have hadj := path_adj_succ hP₀.1 (i := 1) (by omega)
      have he : P₀[1 + 1]'(by omega) = pn := by
        rw [← hpnlast]; exact (path_nodup hP₀.1).getElem_inj_iff.mpr (by omega)
      rwa [he] at hadj
    have hqy : q ≠ y := fun he => by
      have := (path_nodup hP₀.1).getElem_inj_iff.mp (he.trans hy0.symm); omega
    rcases hP₀mem q hqmem with h | h | h
    · exact hqy h
    · obtain ⟨j, hj, hj1, hj2, hjq⟩ := exists_getElem_of_mem_interior hpath.1 h
      have hjlast : j + 2 = T.length := by
        by_contra hne; exact hattach j (by omega) pn hpnA₀ (hjq ▸ hqpn)
      have hjy : j = 2 := by
        have := (path_adj_iff hpath.1 (show 1 < T.length by omega) hj).mp
          (by rw [hTy, hjq]; exact hyq)
        omega
      exact hshort_noncomplete (by omega) q h hqy pn hpnA₀ hqpn hpnY
    · exact h3 q h hyq

/-- Every vertex of `T.dropLast` belongs to `z :: P₀`. -/
private theorem tail_dropLast_subset_path {G : SimpleGraph V} {C : List V} {x₀ z x₁ y w pn : V}
    {T P₀ : List V} (hpath : IsPathFrom G T z w) (hT4 : 4 ≤ T.length)
    (hTz : T[0]'(by omega) = z) (hyint : y ∈ interior T)
    (hP : IsPathFrom G (z :: P₀) z pn)
    (hpnA₀ : pn ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hP₀mem : ∀ q ∈ P₀, q = y ∨ q ∈ interior T ∨ q ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hattach : ∀ (i : ℕ) (hi : i + 2 < T.length),
      VertexAnticomplete G (T[i]'(by omega)) ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V))) :
    ∀ v ∈ T.dropLast, v ∈ z :: P₀ := by
  set A₀ : Set V := {q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)
  have hintdrop : ∀ v ∈ interior T, v ∈ T.dropLast := fun v hv => by
    obtain ⟨j, hj, hj1, hj2, hjv⟩ := exists_getElem_of_mem_interior hpath.1 hv
    have : (T.dropLast)[j]'(by rw [List.length_dropLast]; omega) = v := by
      rw [List.getElem_dropLast]; exact hjv
    exact this ▸ List.getElem_mem _
  have hdropPath : IsPathList G T.dropLast := by
    rw [List.dropLast_eq_take]; exact isPathList_take hpath.1 (by omega)
  have hdropHead : (T.dropLast).head? = some z := by
    rw [List.dropLast_eq_take, List.head?_take, ite_eq_right (by omega)]; exact hpath.2.1
  have hdropA : ∀ v ∈ T.dropLast, v ∉ A₀ := fun v hv hvA => by
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    rw [List.length_dropLast] at hj
    have hjT : T[j]'(by omega) = v := by rw [← hjv, List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [hTz] at hjT; exact hvA.2 (by simp [hjT.symm])
    · have hadj := path_adj_succ hpath.1 (i := j - 1) (by omega)
      have he : T[j - 1 + 1]'(by omega) = v :=
        ((path_nodup hpath.1).getElem_inj_iff.mpr (show j - 1 + 1 = j by omega)).trans hjT
      rw [he] at hadj; exact hattach (j - 1) (by omega) v hvA hadj
  have hdropAttach : ∀ (i : ℕ) (hi : i + 1 < (T.dropLast).length),
      VertexAnticomplete G ((T.dropLast)[i]'(by omega)) A₀ := fun i hi => by
    rw [List.length_dropLast] at hi
    have : (T.dropLast)[i]'(by rw [List.length_dropLast]; omega) = T[i]'(by omega) := by
      rw [List.getElem_dropLast]
    rw [this]; exact hattach i (by omega)
  have hallowed : ∀ v ∈ z :: P₀, v ∈ T.dropLast ∨ v ∈ A₀ := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · have : (T.dropLast)[0]'(by rw [List.length_dropLast]; omega) = v := by
        rw [List.getElem_dropLast]; exact hTz
      exact Or.inl (this ▸ List.getElem_mem _)
    · rcases hP₀mem v hv' with h | h | h
      · exact Or.inl (hintdrop v (h ▸ hyint))
      · exact Or.inl (hintdrop v h)
      · exact Or.inr h
  exact initial_path_subset hdropPath hdropHead hP hpnA₀ hdropA hallowed hdropAttach

/-- Index facts for `T = z :: y :: R` and connectedness of `interior T ∪ (C \ {z, x₀, x₁})`. -/
private theorem tail_setup_and_connectedSet [Finite V] {G : SimpleGraph V} {C : List V}
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    {x₀ z x₁ : V} {k : ℕ} (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    {T R : List V} {y w : V} (hTeq : T = z :: y :: R)
    (hpath : IsPathFrom G T z w)
    (hwA : w ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (h3 : VertexAnticomplete G y ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V))) :
    ∃ hT4 : 4 ≤ T.length,
      T[0]'(by omega) = z ∧ T[1]'(by omega) = y ∧ G.Adj z y ∧
      y ∈ interior T ∧ T[2]'(by omega) ∈ interior T ∧ G.Adj y (T[2]'(by omega)) ∧
      ConnectedSet G ({q : V | q ∈ interior T} ∪ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V))) := by
  obtain ⟨-, -, -, -, -, hnbOnly⟩ := hnb
  have hTlen2 : 2 ≤ T.length := by rw [hTeq]; simp
  have hTz : T[0]'(by omega) = z := getElem_zero_of_head? hpath.2.1 (by omega)
  have hTy : T[1]'(by omega) = y := by
    have h1 : T.tail.head? = some y := by rw [hTeq]; rfl
    have := getElem_zero_of_head? h1 (by rw [List.length_tail]; omega)
    rwa [List.getElem_tail] at this
  have hzy : G.Adj z y := by
    have h := path_adj_succ hpath.1 (i := 0) (by omega); rwa [hTz, hTy] at h
  have hTlast : T[T.length - 1]'(by omega) = w := getElem_last_of_getLast? hpath.2.2 (by omega)
  have hT3 : 3 ≤ T.length := by
    rcases Nat.lt_or_ge T.length 3 with h | h
    · exfalso
      have : w = y := by
        rw [← hTlast, ← hTy]
        exact (path_nodup hpath.1).getElem_inj_iff.mpr (by omega)
      rcases hnbOnly w hwA.1 (this ▸ hzy) with he | he <;> exact hwA.2 (by simp [he])
    · exact h
  have hT4 : 4 ≤ T.length := by
    rcases Nat.lt_or_ge T.length 4 with h | h
    · exfalso
      have hadj := path_adj_succ hpath.1 (i := 1) (by omega)
      have he : T[1 + 1]'(by omega) = w := by
        rw [← hTlast]; exact (path_nodup hpath.1).getElem_inj_iff.mpr (by omega)
      rw [hTy, he] at hadj; exact h3 w hwA hadj
    · exact h
  have hyint : y ∈ interior T := by
    rw [← hTy]; exact getElem_mem_interior hpath.1 (by omega) (by omega) (by omega)
  have hv₁int : T[2]'(by omega) ∈ interior T :=
    getElem_mem_interior hpath.1 (by omega) (by omega) (by omega)
  have hyv₁ : G.Adj y (T[2]'(by omega)) := by
    have hadj := path_adj_succ hpath.1 (i := 1) (by omega); rwa [hTy] at hadj
  refine ⟨hT4, hTz, hTy, hzy, hyint, hv₁int, hyv₁, ?_⟩
  refine connectedSet_union
    (connectedSet_setOf_mem_of_isPathList (isPathFrom_interior hpath.1 (by omega)).1)
    (connectedSet_rim_remainder hC hn6 hpre1) (Or.inr ⟨T[T.length - 2]'(by omega),
      getElem_mem_interior hpath.1 (by omega) (by omega) (by omega), w, hwA, ?_⟩)
  have hadj := path_adj_succ hpath.1 (i := T.length - 2) (by omega)
  have he : T[T.length - 2 + 1]'(by omega) = w := by
    rw [← hTlast]; exact (path_nodup hpath.1).getElem_inj_iff.mpr (by omega)
  rwa [he] at hadj

/-- Let `C` be a hole of length at least six off `Y`, with consecutive rim vertices `x₀-z-x₁`. Under
the hypotheses of the no-wheel argument, there is a path `P` from `z` to a vertex `pₙ` with the
following properties. Its second vertex is `y`, it avoids `Y`, `x₀` and `x₁`, and it has length at
least four. Its only `Y`-complete vertices are `z` and `pₙ`, and `pₙ` is a rim vertex outside `{z,
x₀, x₁}` that is not complete to `{x₀, x₁}`. Its interior lies in the rim or the interior of `T`,
and it contains the interior of `T`. -/
theorem exists_tail_path_to_rim [Finite V] (G : SimpleGraph V) (C : List V) (Y : Set V)
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length) (hCY : ∀ v ∈ C, v ∉ Y)
    (x₀ z x₁ c₂ : V) (k : ℕ) (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hzY : VertexComplete G z Y)
    (hc2A : c₂ ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hc2Y : VertexComplete G c₂ Y)
    (T R : List V) (y w : V) (hTeq : T = z :: y :: R)
    (hpath : IsPathFrom G T z w)
    (hwA : w ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y)
    (hattach : ∀ (i : ℕ) (hi : i + 2 < T.length),
      VertexAnticomplete G (T[i]'(by omega)) ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (h3 : VertexAnticomplete G y ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hshort_noncomplete : T.length = 4 → ∀ v ∈ interior T, v ≠ y →
      ∀ u ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)), G.Adj v u → ¬ VertexComplete G u Y) :
    ∃ (P : List V) (pn : V),
      IsPathFrom G P z pn ∧
      P.tail.head? = some y ∧
      (∀ v ∈ P, v ∉ Y ∧ v ∉ ({x₀, x₁} : Set V)) ∧
      4 ≤ pathLength P ∧
      (∀ v ∈ P, VertexComplete G v Y ↔ v = z ∨ v = pn) ∧
      ¬ VertexComplete G pn ({x₀, x₁} : Set V) ∧
      pn ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)) ∧
      (∀ v ∈ interior P, v ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)) ∪
        {q : V | q ∈ interior T}) ∧
      (∀ v ∈ interior T, v ∈ P.tail) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, hzx₀, hzx₁, hnbOnly⟩ := id hnb
  set A₀ : Set V := {q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)
  obtain ⟨hT4, hTz, hTy, hzy, hyint, hv₁int, hyv₁, hAconn⟩ :=
    tail_setup_and_connectedSet hC hn6 hpre1 hnb hTeq hpath hwA h3
  set A : Set V := {q : V | q ∈ interior T} ∪ A₀
  obtain ⟨pn, hpnAB, P₀, hP₀, hP₀pos, hP₀A, hP₀B⟩ :=
    exists_path_to_first_target G A {q : V | VertexComplete G q Y} y hAconn
      ⟨T[2]'(by omega), Or.inl hv₁int, hyv₁⟩ ⟨c₂, Or.inr hc2A, hc2Y⟩ (fun h => (hint y hyint).2 h)
  have hpnY : VertexComplete G pn Y := hpnAB.2
  have hpnA₀ : pn ∈ A₀ := hpnAB.1.elim (fun h => absurd hpnY (hint pn h).2) id
  have hP₀mem : ∀ q ∈ P₀, q = y ∨ q ∈ interior T ∨ q ∈ A₀ := fun q hq => by
    by_cases hqy : q = y
    · exact Or.inl hqy
    · exact (hP₀A q hq hqy).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
  have hzP₀ : z ∉ P₀ := fun hz => by
    rcases hP₀mem z hz with h | h | h
    · exact hzy.ne h
    · exact ((mem_interior_iff_of_pathFrom hpath).mp h).2.1 rfl
    · exact h.2 (by simp)
  have hzother : ∀ q ∈ P₀, q ≠ y → ¬ G.Adj z q := fun q hq hqy => by
    rcases hP₀mem q hq with h | h | h
    · exact absurd h hqy
    · intro hadj
      obtain ⟨j, hj, hj1, hj2, hjq⟩ := exists_getElem_of_mem_interior hpath.1 h
      have := (path_adj_iff hpath.1 (show 0 < T.length by omega) hj).mp
        (by rw [hTz, hjq]; exact hadj)
      exact hqy (hjq.symm.trans
        (((path_nodup hpath.1).getElem_inj_iff.mpr (show j = 1 by omega)).trans hTy))
    · intro hadj; rcases hnbOnly q h.1 hadj with he | he <;> exact h.2 (by simp [he])
  have hP : IsPathFrom G (z :: P₀) z pn := isPathFrom_cons hP₀ hzy hzP₀ hzother
  have hlong :=
    tail_path_length_ge_four hpath hT4 hTy hP₀ hP₀pos hpnA₀ hpnY hP₀mem hattach h3
      hshort_noncomplete
  obtain ⟨-, hzC', -, -⟩ := hole_triple hC ⟨k, hpre1⟩
  have hsubset := tail_dropLast_subset_path hpath hT4 hTz hyint hP hpnA₀ hP₀mem hattach
  refine ⟨z :: P₀, pn, hP, hP₀.2.1, ?_, hlong, ?_, ?_, hpnA₀, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · refine ⟨hCY v hzC', ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hzx₀.ne, hzx₁.ne⟩
    · rcases hP₀mem v hv' with h | h | h
      · subst h
        refine ⟨(hint v hyint).1, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact havoid v (interior_subset hyint)
      · refine ⟨(hint v h).1, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact havoid v (interior_subset h)
      · refine ⟨hCY v h.1, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun he => h.2 (by simp [he]), fun he => h.2 (by simp [he])⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨fun _ => Or.inl rfl, fun _ => hzY⟩
    · exact ⟨fun hvc => Or.inr ((hP₀B v hv').mp hvc),
        fun h => h.elim (fun he => absurd (he ▸ hv') hzP₀) (fun he => he ▸ hpnY)⟩
  · intro hcon
    exact not_adj_both_of_ne_middle hC hn6 hpre1 pn hpnA₀.1
      (fun he => hpnA₀.2 (by simp [he])) ⟨hcon x₀ (by simp), hcon x₁ (by simp)⟩
  · intro v hv
    have hv' : v ∈ P₀ := (List.mem_cons.mp (interior_subset hv)).resolve_left
      ((mem_interior_iff_of_pathFrom hP).mp hv).2.1
    rcases hP₀mem v hv' with h | h | h
    · exact Or.inr (h ▸ hyint)
    · exact Or.inr h
    · exact Or.inl h
  · intro v hv
    obtain ⟨j, hj, hj1, hj2, hjv⟩ := exists_getElem_of_mem_interior hpath.1 hv
    have hvdrop : v ∈ T.dropLast := by
      have : (T.dropLast)[j]'(by rw [List.length_dropLast]; omega) = v := by
        rw [List.getElem_dropLast]; exact hjv
      exact this ▸ List.getElem_mem _
    exact (List.mem_cons.mp (hsubset v hvdrop)).resolve_left
      ((mem_interior_iff_of_pathFrom hpath).mp hv).2.1

end PaperLib.PerfectGraph
