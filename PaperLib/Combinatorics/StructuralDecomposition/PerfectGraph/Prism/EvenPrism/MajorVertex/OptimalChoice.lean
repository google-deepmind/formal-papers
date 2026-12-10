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
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An optimal even prism and set of major vertices

The proof of the major vertex theorem chooses an even prism and a nonempty anticonnected set `Y` of
major vertices, so that as few triangle vertices as possible are `Y`-complete. It then enlarges `Y`
with the prism fixed. This file sets up the choice and the count.

## Main definitions

* `triangleCompleteCount`: the number of `Y`-complete triangle vertices
* `EvenPrismMajorChoice`: an even prism with a nonempty anticonnected set of major vertices

## Main results

* `exists_optimal_evenPrismMajorChoice`: an optimal choice exists
* `triangleCompleteCount_replace_left`: replacing a complete triangle vertex lowers the count
* `major_not_mem_evenPrism`: a major vertex is not on the prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of triangle vertices of a labelled prism that are `Y`-complete. -/
noncomputable def triangleCompleteCount (G : SimpleGraph V) (a b : Fin 3 → V)
    (Y : Set V) : ℕ :=
  (({a 0, a 1, a 2} : Set V) ∩ {x : V | VertexComplete G x Y}).ncard +
    (({b 0, b 1, b 2} : Set V) ∩ {x : V | VertexComplete G x Y}).ncard

/-- An even prism together with a nonempty anticonnected set `Y` of vertices that are major for it.
-/
@[expose] def EvenPrismMajorChoice (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (Y : Set V) : Prop :=
  IsEvenPrism G a b (R 0) (R 1) (R 2) ∧ Y.Nonempty ∧
    AnticonnectedSet G Y ∧ ∀ y ∈ Y, MajorForPrism G a b y

omit [Fintype V] [DecidableEq V] in
/-- Completeness to a larger set can only lower the number of complete triangle vertices. -/
private theorem triangleCompleteCount_mono [Finite V] (G : SimpleGraph V) (a b : Fin 3 → V)
    {Y Y' : Set V} (hYY' : Y ⊆ Y') :
    triangleCompleteCount G a b Y' ≤ triangleCompleteCount G a b Y := by
  have := Fintype.ofFinite V
  unfold triangleCompleteCount
  have hcomplete : {x : V | VertexComplete G x Y'} ⊆ {x : V | VertexComplete G x Y} := by
    intro x hx y hy
    exact hx y (hYY' hy)
  have ha :
      (({a 0, a 1, a 2} : Set V) ∩ {x : V | VertexComplete G x Y'}).ncard ≤
        (({a 0, a 1, a 2} : Set V) ∩ {x : V | VertexComplete G x Y}).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ hcomplete) (Set.toFinite _)
  have hb :
      (({b 0, b 1, b 2} : Set V) ∩ {x : V | VertexComplete G x Y'}).ncard ≤
        (({b 0, b 1, b 2} : Set V) ∩ {x : V | VertexComplete G x Y}).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ hcomplete) (Set.toFinite _)
  omega

omit [Fintype V] [DecidableEq V] in
/-- Relabelling the three rungs does not change the number being minimised. -/
theorem triangleCompleteCount_perm (G : SimpleGraph V) (a b : Fin 3 → V) (Y : Set V)
    (sigma : Equiv.Perm (Fin 3)) :
    triangleCompleteCount G (fun i ↦ a (sigma i)) (fun i ↦ b (sigma i)) Y =
      triangleCompleteCount G a b Y := by
  unfold triangleCompleteCount
  rw [triple_perm a sigma,
    triple_perm b sigma]

omit [Fintype V] [DecidableEq V] in
/-- Exchanging the two triangles does not change the number being minimised. -/
theorem triangleCompleteCount_swap (G : SimpleGraph V) (a b : Fin 3 → V) (Y : Set V) :
    triangleCompleteCount G b a Y = triangleCompleteCount G a b Y := by
  unfold triangleCompleteCount
  omega

omit [Fintype V] [DecidableEq V] in
/-- A saturated three-element set contains one of its three pairs. -/
theorem two_members_of_saturated_triple [Finite V] (c : Fin 3 → V) (X : Set V)
    (hsat : 2 ≤ (({c 0, c 1, c 2} : Set V) ∩ X).ncard) :
    (c 0 ∈ X ∧ c 1 ∈ X) ∨ (c 0 ∈ X ∧ c 2 ∈ X) ∨
      (c 1 ∈ X ∧ c 2 ∈ X) := by
  have := Fintype.ofFinite V
  classical
  have hnot_sub : ∀ u : V, ¬ (({c 0, c 1, c 2} : Set V) ∩ X ⊆ {u}) := by
    intro u hsub
    have hle : (({c 0, c 1, c 2} : Set V) ∩ X).ncard ≤ 1 := by
      calc
        _ ≤ ({u} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega
  by_cases h0 : c 0 ∈ X
  · by_cases h1 : c 1 ∈ X
    · exact Or.inl ⟨h0, h1⟩
    · by_cases h2 : c 2 ∈ X
      · exact Or.inr (Or.inl ⟨h0, h2⟩)
      · refine False.elim (hnot_sub (c 0) ?_)
        rintro x ⟨rfl | rfl | rfl, hxX⟩
        · exact rfl
        · exact False.elim (h1 hxX)
        · exact False.elim (h2 hxX)
  · by_cases h1 : c 1 ∈ X
    · by_cases h2 : c 2 ∈ X
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · refine False.elim (hnot_sub (c 1) ?_)
        rintro x ⟨rfl | rfl | rfl, hxX⟩
        · exact False.elim (h0 hxX)
        · exact rfl
        · exact False.elim (h2 hxX)
    · refine False.elim (hnot_sub (c 2) ?_)
      rintro x ⟨rfl | rfl | rfl, hxX⟩
      · exact False.elim (h0 hxX)
      · exact False.elim (h1 hxX)
      · exact rfl

omit [Fintype V] [DecidableEq V] in
/-- Replacing one complete triangle vertex by a non-complete vertex lowers the count by one. -/
theorem triangleCompleteCount_replace_left [Finite V] (G : SimpleGraph V) (a₀ a₁ a₂ f : V)
    (b : Fin 3 → V) (Y : Set V) (ha₀ : VertexComplete G a₀ Y)
    (hf : ¬ VertexComplete G f Y) (ha₀a₁ : a₀ ≠ a₁) (ha₀a₂ : a₀ ≠ a₂) :
    triangleCompleteCount G ![f, a₁, a₂] b Y + 1 =
      triangleCompleteCount G ![a₀, a₁, a₂] b Y := by
  have := Fintype.ofFinite V
  unfold triangleCompleteCount
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  have hnot : a₀ ∉ ({a₁, a₂} : Set V) ∩ {x : V | VertexComplete G x Y} := by
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, not_and_or]
    exact Or.inl (by push Not; exact ⟨ha₀a₁, ha₀a₂⟩)
  have hold :
      ({a₀, a₁, a₂} : Set V) ∩ {x : V | VertexComplete G x Y} =
        insert a₀ (({a₁, a₂} : Set V) ∩ {x : V | VertexComplete G x Y}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl | hx, hc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hc⟩
    · rintro (rfl | ⟨hx, hc⟩)
      · exact ⟨Or.inl rfl, ha₀⟩
      · exact ⟨Or.inr hx, hc⟩
  have hnew :
      ({f, a₁, a₂} : Set V) ∩ {x : V | VertexComplete G x Y} =
        ({a₁, a₂} : Set V) ∩ {x : V | VertexComplete G x Y} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl | hx, hc⟩
      · exact False.elim (hf hc)
      · exact ⟨hx, hc⟩
    · rintro ⟨hx, hc⟩
      exact ⟨Or.inr hx, hc⟩
  rw [hold, hnew, Set.ncard_insert_of_notMem hnot]
  omega

omit [Fintype V] [DecidableEq V] in
/-- A maximal anticonnected superset of a given finite anticonnected set exists. -/
private theorem exists_maximal_anticonnected_superset [Finite V] (G : SimpleGraph V) (P : V → Prop)
    (Y : Set V) (hYanti : AnticonnectedSet G Y) (hYP : ∀ y ∈ Y, P y) :
    ∃ Y' : Set V, Y ⊆ Y' ∧ AnticonnectedSet G Y' ∧ (∀ y ∈ Y', P y) ∧
      ∀ Z : Set V, Y' ⊆ Z → AnticonnectedSet G Z → (∀ z ∈ Z, P z) → Z = Y' := by
  have := Fintype.ofFinite V
  classical
  let C : Set (Set V) :=
    {Z : Set V | Y ⊆ Z ∧ AnticonnectedSet G Z ∧ ∀ z ∈ Z, P z}
  have hYC : Y ∈ C := ⟨subset_rfl, hYanti, hYP⟩
  obtain ⟨Y', hY'max⟩ := Set.Finite.exists_maximal (Set.toFinite C) ⟨Y, hYC⟩
  obtain ⟨hYY', hY'anti, hY'P⟩ := hY'max.1
  refine ⟨Y', hYY', hY'anti, hY'P, ?_⟩
  intro Z hsub hanti hP
  have hZC : Z ∈ C := ⟨hYY'.trans hsub, hanti, hP⟩
  exact Set.Subset.antisymm (hY'max.2 hZC hsub) hsub

omit [DecidableEq V] [Fintype V] in
/-- If an even prism has a major vertex, then there is a choice of an even prism and a set `Y` that
minimises the number of `Y`-complete triangle vertices, and in which `Y` is maximal among
anticonnected sets of major vertices for that prism. -/
theorem exists_optimal_evenPrismMajorChoice [Finite V] (G : SimpleGraph V) (a₀ b₀ : Fin 3 → V)
    (R₀ : Fin 3 → List V) (v₀ : V)
    (hprism₀ : IsEvenPrism G a₀ b₀ (R₀ 0) (R₀ 1) (R₀ 2))
    (hv₀ : MajorForPrism G a₀ b₀ v₀) :
    ∃ (a b : Fin 3 → V) (R : Fin 3 → List V) (Y : Set V),
      EvenPrismMajorChoice G a b R Y ∧
      (∀ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (Y' : Set V),
        EvenPrismMajorChoice G a' b' R' Y' →
          triangleCompleteCount G a b Y ≤ triangleCompleteCount G a' b' Y') ∧
      (∀ Z : Set V, Y ⊆ Z → AnticonnectedSet G Z →
        (∀ z ∈ Z, MajorForPrism G a b z) → Z = Y) := by
  have := Fintype.ofFinite V
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (a b : Fin 3 → V) (R : Fin 3 → List V) (Y : Set V),
      EvenPrismMajorChoice G a b R Y ∧ n = triangleCompleteCount G a b Y
  have hsingleAnti : AnticonnectedSet G ({v₀} : Set V) := by
    intro x y
    have hxy : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
      (Set.mem_singleton_iff.mp y.2).symm)
    exact hxy ▸ SimpleGraph.Reachable.refl x
  have hex : ∃ n, P n :=
    ⟨triangleCompleteCount G a₀ b₀ {v₀}, a₀, b₀, R₀, {v₀},
      ⟨hprism₀, Set.singleton_nonempty v₀, hsingleAnti,
        fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hv₀⟩, rfl⟩
  obtain ⟨a, b, R, Y₁, ⟨hprism₁, hY₁ne, hY₁anti, hY₁major⟩, hcount₁⟩ := Nat.find_spec hex
  obtain ⟨Y, hY₁Y, hYanti, hYmajor, hYmax⟩ :=
    exists_maximal_anticonnected_superset G (fun y ↦ MajorForPrism G a b y) Y₁ hY₁anti hY₁major
  have hYne : Y.Nonempty := hY₁ne.mono hY₁Y
  have hgood : EvenPrismMajorChoice G a b R Y := ⟨hprism₁, hYne, hYanti, hYmajor⟩
  have hmin₁ : ∀ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (Y' : Set V),
      EvenPrismMajorChoice G a' b' R' Y' →
        triangleCompleteCount G a b Y₁ ≤ triangleCompleteCount G a' b' Y' := by
    intro a' b' R' Y' hgood'
    rw [← hcount₁]
    exact Nat.find_min' hex ⟨a', b', R', Y', hgood', rfl⟩
  have heq : triangleCompleteCount G a b Y = triangleCompleteCount G a b Y₁ := by
    apply Nat.le_antisymm
    · exact triangleCompleteCount_mono G a b hY₁Y
    · exact hmin₁ a b R Y hgood
  refine ⟨a, b, R, Y, hgood, ?_, hYmax⟩
  intro a' b' R' Y' hgood'
  rw [heq]
  exact hmin₁ a' b' R' Y' hgood'

omit [DecidableEq V] [Fintype V] in
/-- A major vertex cannot lie on an even prism. -/
theorem major_not_mem_evenPrism [Finite V] (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (hprism : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (y : V) (hymajor : MajorForPrism G a b y) :
    y ∉ {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2} := by
  have := Fintype.ofFinite V
  classical
  intro hyK
  obtain ⟨i, hyRi⟩ : ∃ i : Fin 3, y ∈ R i := by
    rcases hyK with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  obtain ⟨hform, heven0, heven1, heven2⟩ := hprism
  have hab_ne : ∀ i j : Fin 3, a i ≠ b j := by
    rcases hform with ⟨_, _, h, _⟩
    exact h
  have hpath := formPrism_path hform i
  have hlenList := formPrism_two_le_length hform i
  have heven : Even (pathLength (R i)) := by
    fin_cases i
    exacts [heven0, heven1, heven2]
  have hlenPath : 2 ≤ pathLength (R i) := by
    obtain ⟨k, hk⟩ := heven
    have hpos : 1 ≤ pathLength (R i) := by simp only [pathLength]; omega
    omega
  have hlen3 : 3 ≤ (R i).length := by simp only [pathLength] at hlenPath; omega
  have haMem : ∀ j : Fin 3, a j ∈ R j := fun j ↦
    mem_of_head?_eq_some (formPrism_path hform j).2.1
  have hbMem : ∀ j : Fin 3, b j ∈ R j := fun j ↦
    mem_of_getLast?_eq_some (formPrism_path hform j).2.2
  by_cases hyai : y = a i
  · have hBempty :
        ({b 0, b 1, b 2} : Set V) ∩ G.neighborSet y = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzB, hyz⟩
      rw [triple_eq_range] at hzB
      obtain ⟨j, rfl⟩ := hzB
      by_cases hij : i = j
      · subst j
        rw [hyai] at hyz
        have hn := path_ends_not_adj hpath.1 hlen3
        rw [getElem_zero_of_head? hpath.2.1 (by omega),
          getElem_last_of_getLast? hpath.2.2 (by omega)] at hn
        exact hn hyz
      · rcases (formPrism_cross hform hij y hyRi (b j) (hbMem j)).mp hyz with
            ⟨_, hbj⟩ | ⟨hyb, _⟩
        · exact hab_ne j j hbj.symm
        · exact hab_ne i i (hyai.symm.trans hyb)
    have hzero : (({b 0, b 1, b 2} : Set V) ∩ G.neighborSet y).ncard = 0 := by
      rw [hBempty, Set.ncard_empty]
    exact (by omega : ¬ (2 ≤ (({b 0, b 1, b 2} : Set V) ∩ G.neighborSet y).ncard))
      hymajor.2
  · have hAsub :
        ({a 0, a 1, a 2} : Set V) ∩ G.neighborSet y ⊆ {a i} := by
      rintro z ⟨hzA, hyz⟩
      rw [triple_eq_range] at hzA
      obtain ⟨j, rfl⟩ := hzA
      by_cases hij : i = j
      · subst j
        exact rfl
      · rcases (formPrism_cross hform hij y hyRi (a j) (haMem j)).mp hyz with
            ⟨hya, _⟩ | ⟨_, haj⟩
        · exact False.elim (hyai hya)
        · exact False.elim (hab_ne j j haj)
    have hle : (({a 0, a 1, a 2} : Set V) ∩ G.neighborSet y).ncard ≤ 1 := by
      calc
        _ ≤ ({a i} : Set V).ncard := Set.ncard_le_ncard hAsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    exact (by omega : ¬ (2 ≤ (({a 0, a 1, a 2} : Set V) ∩ G.neighborSet y).ncard))
      hymajor.1

end PaperLib.PerfectGraph
