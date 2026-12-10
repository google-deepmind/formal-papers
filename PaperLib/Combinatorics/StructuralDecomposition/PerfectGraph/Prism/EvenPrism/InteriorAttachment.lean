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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AttachedPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.InteriorAttachmentLink
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.InteriorAttachmentUnique
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.K4FromAttachedPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An attachment inside a path of a prism

Assume there is no nondegenerate appearance of `K₄`. If a connected set attaches to an interior
vertex of the first path of a prism and to a vertex off that path, then it contains a path from a
vertex that sees two vertices of one triangle to a vertex that sees the first path.

## Main results

* `exists_path_of_interior_attachment`: a path from a triangle pair to the first path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.3)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A set attaching to an interior vertex of `R 0` and to a vertex off `R 0` is not local. -/
private theorem not_local_of_interior_and_outside {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K F₀ : Set V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    {x₁ z₀ : V} (hx₁ : IsAttachment G F₀ K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hz₀ : IsAttachment G F₀ K z₀) (hz₀R : z₀ ∉ R 0) :
    ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F₀ K) := by
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := fun i => formPrism_path hprism i
  have hmemA : ∀ i : Fin 3, a i ∈ R i := fun i => List.mem_of_mem_head? (hpath i).2.1
  have hmemB : ∀ i : Fin 3, b i ∈ R i := fun i => List.mem_of_mem_getLast? (hpath i).2.2
  have hdisj : ∀ {i j : Fin 3}, i ≠ j → ∀ u ∈ R i, u ∉ R j := fun h => formPrism_disjoint hprism h
  have hx₁mem : x₁ ∈ R 0 ∧ x₁ ≠ a 0 ∧ x₁ ≠ b 0 :=
    (mem_interior_iff_of_pathFrom (hpath 0)).mp hx₁R
  rintro (h | h | h | h | h)
  · exact hz₀R (h hz₀)
  · exact hdisj (by decide : (0 : Fin 3) ≠ 1) x₁ hx₁mem.1 (h hx₁)
  · exact hdisj (by decide : (0 : Fin 3) ≠ 2) x₁ hx₁mem.1 (h hx₁)
  · have hm := h hx₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h1 | h1 | h1
    · exact hx₁mem.2.1 h1
    · exact hdisj (by decide : (0 : Fin 3) ≠ 1) x₁ hx₁mem.1 (h1 ▸ hmemA 1)
    · exact hdisj (by decide : (0 : Fin 3) ≠ 2) x₁ hx₁mem.1 (h1 ▸ hmemA 2)
  · have hm := h hx₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h1 | h1 | h1
    · exact hx₁mem.2.2 h1
    · exact hdisj (by decide : (0 : Fin 3) ≠ 1) x₁ hx₁mem.1 (h1 ▸ hmemB 1)
    · exact hdisj (by decide : (0 : Fin 3) ≠ 2) x₁ hx₁mem.1 (h1 ▸ hmemB 2)

omit [DecidableEq V] [Fintype V] in
/-- A vertex adjacent to two distinct vertices of a triangle has at least two neighbors in it. -/
private theorem two_le_ncard_triangle_inter [Finite V] {G : SimpleGraph V} {e : Fin 3 → V}
    {i j : Fin 3} {v : V} (hne : e i ≠ e j) (hi : G.Adj v (e i)) (hj : G.Adj v (e j)) :
    2 ≤ (({e 0, e 1, e 2} : Set V) ∩ G.neighborSet v).ncard := by
  have hmem3 : ∀ m : Fin 3, e m ∈ ({e 0, e 1, e 2} : Set V) := fun m => by
    fin_cases m <;> simp
  have hsub : ({e i, e j} : Set V) ⊆ ({e 0, e 1, e 2} : Set V) ∩ G.neighborSet v := by
    rintro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨hmem3 i, hi⟩
    · exact ⟨hmem3 j, hj⟩
  calc (2 : ℕ) = ({e i, e j} : Set V).ncard := (Set.ncard_pair hne).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

omit [DecidableEq V] [Fintype V] in
/-- Without a nondegenerate `K₄` appearance, the first path outcome forces both paths to have
length 1. -/
private theorem short_rungs_of_case_one [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    {a b a' b' : Fin 3 → V} {R : Fin 3 → List V} {K F₀ : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hF₀K : F₀ ⊆ Kᶜ)
    (hnotloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F₀ K))
    (hF₀maj : ∀ v ∈ F₀, ¬ MajorForPrism G a b v)
    {f : List V} {f₁ fn u u' w w' : V} {σ : Equiv.Perm (Fin 3)}
    (hf : IsPathFrom G f f₁ fn) (hfF₀ : ∀ v ∈ f, v ∈ F₀)
    (hab' : ((a' = fun i => a (σ i)) ∧ (b' = fun i => b (σ i))) ∨
      ((a' = fun i => b (σ i)) ∧ (b' = fun i => a (σ i))))
    (hu0 : u ∈ R (σ 0)) (hu'0 : u' ∈ R (σ 0)) (huu' : G.Adj u u')
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hw1 : w ∈ R (σ 1)) (hw'1 : w' ∈ R (σ 1)) (hww' : G.Adj w w')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hoth : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) :
    pathLength (R (σ 0)) = 1 ∧ pathLength (R (σ 1)) = 1 := by
  have := Fintype.ofFinite V
  classical
  rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hp' := formPrism_perm hprism σ
    have hK' : K = {v : V | v ∈ R (σ 0)} ∪ {v : V | v ∈ R (σ 1)} ∪ {v : V | v ∈ R (σ 2)} :=
      hK.trans (prismVertices_perm R σ).symm
    have hloc' : ¬ LocalForPrism (fun i => a (σ i)) (fun i => b (σ i))
        (R (σ 0)) (R (σ 1)) (R (σ 2)) (attachments G F₀ K) :=
      fun h => hnotloc ((localForPrism_perm σ).mp h)
    have hmaj' : ∀ v ∈ F₀, ¬ MajorForPrism G (fun i => a (σ i)) (fun i => b (σ i)) v :=
      fun v hv h => hF₀maj v hv ((majorForPrism_perm σ).mp h)
    rcases short_rungs_or_nondegenerate_k4_appearance G hG (fun i => a (σ i)) (fun i => b (σ i))
        (fun i => R (σ i)) K F₀ hp' hK' hF₀K hmaj' f f₁ fn hf hfF₀
        u u' w w' hu0 hu'0 huu' hf₁u hf₁u' hw1 hw'1 hww' hfnw hfnw' hoth with h | h
    · exact h
    · exact absurd h hK4
  · have hp' := formPrism_swap (formPrism_perm hprism σ)
    have hK' : K = {v : V | v ∈ (R (σ 0)).reverse} ∪ {v : V | v ∈ (R (σ 1)).reverse} ∪
        {v : V | v ∈ (R (σ 2)).reverse} :=
      (hK.trans (prismVertices_perm R σ).symm).trans
        (prismVertices_reverse (R (σ 0)) (R (σ 1)) (R (σ 2))).symm
    have hloc' : ¬ LocalForPrism (fun i => b (σ i)) (fun i => a (σ i))
        (R (σ 0)).reverse (R (σ 1)).reverse (R (σ 2)).reverse (attachments G F₀ K) :=
      fun h => hnotloc ((localForPrism_perm σ).mp (localForPrism_swap.mp h))
    have hmaj' : ∀ v ∈ F₀, ¬ MajorForPrism G (fun i => b (σ i)) (fun i => a (σ i)) v :=
      fun v hv h => hF₀maj v hv ((majorForPrism_perm σ).mp (majorForPrism_swap.mp h))
    rcases short_rungs_or_nondegenerate_k4_appearance G hG (fun i => b (σ i)) (fun i => a (σ i))
        (fun i => (R (σ i)).reverse) K F₀ hp' hK' hF₀K hmaj' f f₁ fn hf hfF₀
        u u' w w' (List.mem_reverse.mpr hu0) (List.mem_reverse.mpr hu'0) huu' hf₁u hf₁u'
        (List.mem_reverse.mpr hw1) (List.mem_reverse.mpr hw'1) hww' hfnw hfnw' hoth with h | h
    · exact ⟨by simpa [pathLength] using h.1, by simpa [pathLength] using h.2⟩
    · exact absurd h hK4

omit [DecidableEq V] [Fintype V] in
/-- The first path outcome leads to a major vertex in `F₀`, contradicting `hF₀maj`. -/
private theorem false_of_case_one [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    {a b a' b' : Fin 3 → V} {R : Fin 3 → List V} {K F₀ : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hF₀K : F₀ ⊆ Kᶜ)
    (hnotloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F₀ K))
    (hF₀maj : ∀ v ∈ F₀, ¬ MajorForPrism G a b v)
    {x₁ : V} (hx₁R : x₁ ∈ interior (R 0))
    (huniq : ∀ v ∈ F₀, ∀ w ∈ F₀,
      (∃ y, (y ∈ R 1 ∨ y ∈ R 2) ∧ G.Adj v y) →
      (∃ y, (y ∈ R 1 ∨ y ∈ R 2) ∧ G.Adj w y) → v = w)
    {f : List V} {f₁ fn : V} {σ : Equiv.Perm (Fin 3)}
    (hf : IsPathFrom G f f₁ fn) (hfF₀ : ∀ v ∈ f, v ∈ F₀)
    (hab' : ((a' = fun i => a (σ i)) ∧ (b' = fun i => b (σ i))) ∨
      ((a' = fun i => b (σ i)) ∧ (b' = fun i => a (σ i))))
    (hc1 : ∃ u u' : V, u ∈ R (σ 0) ∧ u' ∈ R (σ 0) ∧ G.Adj u u' ∧ G.Adj f₁ u ∧ G.Adj f₁ u' ∧
      ∃ w w' : V, w ∈ R (σ 1) ∧ w' ∈ R (σ 1) ∧ G.Adj w w' ∧ G.Adj fn w ∧ G.Adj fn w' ∧
        (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
          (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) ∧
        Appears G (⊤ : SimpleGraph (Fin 4))) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨u, u', hu0, hu'0, huu', hf₁u, hf₁u', w, w', hw1, hw'1, hww', hfnw, hfnw', hoth, hL⟩ :=
    hc1
  have hlen1 := short_rungs_of_case_one hG hK4 hprism hK hF₀K hnotloc hF₀maj
    hf hfF₀ hab' hu0 hu'0 huu' hf₁u hf₁u' hw1 hw'1 hww' hfnw hfnw' hoth
  have hR0len : 2 ≤ pathLength (R 0) := by
    have h1 : 0 < (interior (R 0)).length := List.length_pos_of_mem hx₁R
    rw [length_interior] at h1
    simp only [pathLength]
    omega
  have hσ0 : σ 0 ≠ 0 := fun h => by rw [h] at hlen1; omega
  have hσ1 : σ 1 ≠ 0 := fun h => by rw [h] at hlen1; omega
  have hne0 : ∀ m : Fin 3, m ≠ 0 → ∀ y ∈ R m, y ∈ R 1 ∨ y ∈ R 2 := by
    intro m hm y hy
    fin_cases m
    · exact absurd rfl hm
    · exact Or.inl hy
    · exact Or.inr hy
  have hf₁F : f₁ ∈ F₀ := hfF₀ f₁ (List.mem_of_mem_head? hf.2.1)
  have hfnF : fn ∈ F₀ := hfF₀ fn (List.mem_of_mem_getLast? hf.2.2)
  have heq : f₁ = fn :=
    huniq f₁ hf₁F fn hfnF ⟨u, hne0 _ hσ0 u hu0, hf₁u⟩ ⟨w, hne0 _ hσ1 w hw1, hfnw⟩
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := fun i => formPrism_path hprism i
  have hlist : ∀ m : Fin 3, pathLength (R m) = 1 → ∀ t ∈ R m, t = a m ∨ t = b m := by
    intro m hm t ht
    have h2 := formPrism_two_le_length hprism m
    have hlen2 : (R m).length = 2 := by simp only [pathLength] at hm; omega
    obtain ⟨p, q, hpq⟩ := exists_eq_pair_of_length_eq_two hlen2
    have hhd : p = a m := by have := (hpath m).2.1; rw [hpq] at this; simpa using this
    have htl : q = b m := by have := (hpath m).2.2; rw [hpq] at this; simpa using this
    rw [hpq, hhd, htl] at ht
    simpa using ht
  have hends : ∀ (m : Fin 3), pathLength (R m) = 1 → ∀ s t : V, s ∈ R m → t ∈ R m →
      G.Adj s t → ∀ v : V, G.Adj v s → G.Adj v t → G.Adj v (a m) ∧ G.Adj v (b m) := by
    intro m hm s t hs ht hst v hvs hvt
    rcases hlist m hm s hs with rfl | rfl <;> rcases hlist m hm t ht with rfl | rfl
    · exact absurd hst (by simp)
    · exact ⟨hvs, hvt⟩
    · exact ⟨hvt, hvs⟩
    · exact absurd hst (by simp)
  obtain ⟨hva0, hvb0⟩ := hends (σ 0) hlen1.1 u u' hu0 hu'0 huu' f₁ hf₁u hf₁u'
  obtain ⟨hva1, hvb1⟩ := hends (σ 1) hlen1.2 w w' hw1 hw'1 hww' f₁
    (heq ▸ hfnw) (heq ▸ hfnw')
  have hσ01 : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
  exact hF₀maj f₁ hf₁F
    ⟨two_le_ncard_triangle_inter (hprism.1 (σ 0) (σ 1) hσ01).ne hva0 hva1,
     two_le_ncard_triangle_inter (hprism.2.1 (σ 0) (σ 1) hσ01).ne hvb0 hvb1⟩

omit [DecidableEq V] [Fintype V] in
/-- In the fourth path outcome, `σ 2 = 0` yields the desired path while `σ 2 ≠ 0` is impossible. -/
private theorem outcome_of_case_four [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b a' c d : Fin 3 → V} {R : Fin 3 → List V} {K F₀ : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hF₀K : F₀ ⊆ Kᶜ) (hF₀conn : ConnectedSet G F₀)
    (hF₀maj : ∀ v ∈ F₀, ¬ MajorForPrism G a b v)
    {x₁ : V} (hF₀x₁ : IsAttachment G F₀ K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hFmin : ∀ F' ⊆ F₀, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F₀)
    (huniq : ∀ v ∈ F₀, ∀ w ∈ F₀,
      (∃ y, (y ∈ R 1 ∨ y ∈ R 2) ∧ G.Adj v y) →
      (∃ y, (y ∈ R 1 ∨ y ∈ R 2) ∧ G.Adj w y) → v = w)
    {f : List V} {f₁ fn : V} {σ : Equiv.Perm (Fin 3)}
    (hf : IsPathFrom G f f₁ fn) (hfF₀ : ∀ v ∈ f, v ∈ F₀)
    (hcd : (c = a ∧ d = b) ∨ (c = b ∧ d = a)) (hac : ∀ i, a' i = c (σ i))
    (hc4 : G.Adj f₁ (a' 0) ∧ G.Adj f₁ (a' 1) ∧ (∃ y ∈ R (σ 2), y ≠ a' 2 ∧ G.Adj fn y) ∧
      (∀ x ∈ f, ∀ k ∈ K, k ≠ a' 2 → G.Adj x k →
        (x = f₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨ (x = fn ∧ k ∈ R (σ 2)))) :
    (G.Adj f₁ (a 1) ∧ G.Adj f₁ (a 2) ∧ (∃ y ∈ R 0, y ≠ a 0 ∧ G.Adj fn y) ∧
        (∀ x ∈ f, ∀ k ∈ K, k ≠ a 0 → G.Adj x k →
          (x = f₁ ∧ (k = a 1 ∨ k = a 2)) ∨ (x = fn ∧ k ∈ R 0))) ∨
      (G.Adj f₁ (b 1) ∧ G.Adj f₁ (b 2) ∧ (∃ y ∈ R 0, y ≠ b 0 ∧ G.Adj fn y) ∧
        (∀ x ∈ f, ∀ k ∈ K, k ≠ b 0 → G.Adj x k →
          (x = f₁ ∧ (k = b 1 ∨ k = b 2)) ∨ (x = fn ∧ k ∈ R 0))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hA0, hA1, ⟨y, hy2, hyne, hfny⟩, hoth⟩ := hc4
  have hinj := σ.injective
  by_cases hσ2 : σ 2 = 0
  · -- When `σ 2 = 0`, the relabelled path satisfies the conclusion.
    have h02 : σ 0 ≠ 0 := fun h => absurd (hinj (h.trans hσ2.symm)) (by decide)
    have h12 : σ 1 ≠ 0 := fun h => absurd (hinj (h.trans hσ2.symm)) (by decide)
    have h01 : σ 0 ≠ σ 1 := fun h => by simpa using hinj h
    have hσ01 : (σ 0 = 1 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 1) := by omega
    have hy0 : y ∈ R 0 := hσ2 ▸ hy2
    have hyc : y ≠ c 0 := by rw [hac 2, hσ2] at hyne; exact hyne
    have hkeyfact : G.Adj f₁ (c 1) ∧ G.Adj f₁ (c 2) ∧ (∃ y' ∈ R 0, y' ≠ c 0 ∧ G.Adj fn y') ∧
        (∀ x ∈ f, ∀ m ∈ K, m ≠ c 0 → G.Adj x m →
          (x = f₁ ∧ (m = c 1 ∨ m = c 2)) ∨ (x = fn ∧ m ∈ R 0)) := by
      rw [hac 0] at hA0
      rw [hac 1] at hA1
      refine ⟨?_, ?_, ⟨y, hy0, hyc, hfny⟩, ?_⟩
      · rcases hσ01 with ⟨h, -⟩ | ⟨-, h⟩ <;> [rw [h] at hA0; rw [h] at hA1] <;> assumption
      · rcases hσ01 with ⟨-, h⟩ | ⟨h, -⟩ <;> [rw [h] at hA1; rw [h] at hA0] <;> assumption
      · intro x hx m hm hmc hadj
        have hm2 : m ≠ a' 2 := by rw [hac 2, hσ2]; exact hmc
        rcases hoth x hx m hm hm2 hadj with ⟨hx1, hmm⟩ | ⟨hxn, hmm⟩
        · refine Or.inl ⟨hx1, ?_⟩
          rcases hσ01 with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · rcases hmm with h | h
            · rw [hac 0, hp] at h; exact Or.inl h
            · rw [hac 1, hq] at h; exact Or.inr h
          · rcases hmm with h | h
            · rw [hac 0, hp] at h; exact Or.inr h
            · rw [hac 1, hq] at h; exact Or.inl h
        · exact Or.inr ⟨hxn, hσ2 ▸ hmm⟩
    rcases hcd with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at hkeyfact; exact Or.inl hkeyfact
    · rw [h1] at hkeyfact; exact Or.inr hkeyfact
  · -- When `σ 2 ≠ 0`, `f₁ = fn` contradicts the triangle linking lemma.
    exfalso
    have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := fun i => formPrism_path hprism i
    have hcmem : ∀ i : Fin 3, c i ∈ R i := by
      rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact fun i => List.mem_of_mem_head? (hpath i).2.1
      · exact fun i => List.mem_of_mem_getLast? (hpath i).2.2
    have hne0 : ∀ m : Fin 3, m ≠ 0 → ∀ z ∈ R m, z ∈ R 1 ∨ z ∈ R 2 := by
      intro m hm z hz
      fin_cases m
      · exact absurd rfl hm
      · exact Or.inl hz
      · exact Or.inr hz
    have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hf.2.1
    have hf₁F : f₁ ∈ F₀ := hfF₀ f₁ hf₁mem
    have hfnF : fn ∈ F₀ := hfF₀ fn (List.mem_of_mem_getLast? hf.2.2)
    have hnb1 : ∃ y', (y' ∈ R 1 ∨ y' ∈ R 2) ∧ G.Adj f₁ y' := by
      by_cases h : σ 0 = 0
      · have h12 : σ 1 ≠ 0 := fun h' => absurd (hinj (h.trans h'.symm)) (by decide)
        exact ⟨a' 1, hne0 _ h12 _ (by rw [hac 1]; exact hcmem (σ 1)), hA1⟩
      · exact ⟨a' 0, hne0 _ h _ (by rw [hac 0]; exact hcmem (σ 0)), hA0⟩
    have heq : f₁ = fn := huniq f₁ hf₁F fn hfnF hnb1 ⟨y, hne0 _ hσ2 y hy2, hfny⟩
    refine false_of_triangle_pair_and_other_path G hG a b R K F₀ hprism hK hF₀K hF₀conn
      x₁ hF₀x₁ hx₁R hFmin c d hcd (σ 2) (σ 0) (σ 1) hσ2
      (fun h => by simpa using hinj h) (fun h => by simpa using hinj h)
      (fun h => by simpa using hinj h) f₁ hf₁F
      (by rw [← hac 0]; exact hA0) (by rw [← hac 1]; exact hA1)
      y hy2 (by rw [← hac 2]; exact hyne) (heq ▸ hfny) ?_
    intro m hm hmc hadj
    have hm2 : m ≠ a' 2 := by rw [hac 2]; exact hmc
    rcases hoth f₁ hf₁mem m hm hm2 hadj with ⟨-, hmm⟩ | ⟨-, hmm⟩
    · rcases hmm with h | h
      · rw [hac 0] at h; exact Or.inl h
      · rw [hac 1] at h; exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hmm)

omit [DecidableEq V] [Fintype V] in
/-- Suppose there is no nondegenerate appearance of `K₄` in `G`. Let `F` be a connected set off a
prism with no major vertex, attaching to an interior vertex of the first path and to a vertex off
it. Then there is a path in `F` from `f₁` to `fn` such that `f₁` sees `a 1` and `a 2` (or `b 1` and
`b 2`), `fn` sees a vertex of the first path other than `a 0` (or `b 0`), and all other edges from
the path to the prism go from `fn` to the first path. This is statement 10.3 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_path_of_interior_attachment [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (x₁ x₂ : V)
    (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hx₂ : IsAttachment G F K x₂) (hx₂R : x₂ ∉ R 0) :
    ∃ (f : List V) (f₁ fn : V), IsPathFrom G f f₁ fn ∧ (∀ v ∈ f, v ∈ F) ∧
      ((G.Adj f₁ (a 1) ∧ G.Adj f₁ (a 2) ∧ (∃ y ∈ R 0, y ≠ a 0 ∧ G.Adj fn y) ∧
          (∀ x ∈ f, ∀ k ∈ K, k ≠ a 0 → G.Adj x k →
            (x = f₁ ∧ (k = a 1 ∨ k = a 2)) ∨ (x = fn ∧ k ∈ R 0))) ∨
        (G.Adj f₁ (b 1) ∧ G.Adj f₁ (b 2) ∧ (∃ y ∈ R 0, y ≠ b 0 ∧ G.Adj fn y) ∧
          (∀ x ∈ f, ∀ k ∈ K, k ≠ b 0 → G.Adj x k →
            (x = f₁ ∧ (k = b 1 ∨ k = b 2)) ∨ (x = fn ∧ k ∈ R 0)))) := by
  have := Fintype.ofFinite V
  classical
  -- Choose a minimal connected subset of `F` with the same attachment properties.
  obtain ⟨F₀, hF₀mem, hF₀min⟩ :=
    Set.exists_min_image {S : Set V | S ⊆ F ∧ ConnectedSet G S ∧ IsAttachment G S K x₁ ∧
        ∃ z, IsAttachment G S K z ∧ z ∉ R 0} Set.ncard (Set.toFinite _)
      ⟨F, subset_rfl, hFconn, hx₁, x₂, hx₂, hx₂R⟩
  obtain ⟨hF₀F, hF₀conn, hF₀x₁, z₀, hz₀, hz₀R⟩ := hF₀mem
  have hFmin : ∀ F' ⊆ F₀, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F₀ := fun F' hsub hconn hatt hz =>
    Set.eq_of_subset_of_ncard_le hsub
      (hF₀min F' ⟨hsub.trans hF₀F, hconn, hatt, hz⟩) (Set.toFinite _)
  have hF₀K : F₀ ⊆ Kᶜ := hF₀F.trans hFK
  have hF₀maj : ∀ v ∈ F₀, ¬ MajorForPrism G a b v := fun v hv => hFmaj v (hF₀F hv)
  -- At most one vertex of `F₀` has a neighbor on `R 1` or `R 2`.
  have huniq := eq_of_adj_other_paths_of_minimal G a b R K F₀ hprism hK hF₀K hF₀conn
    x₁ hF₀x₁ hx₁R hFmin
  have hnotloc := not_local_of_interior_and_outside hprism hF₀x₁ hx₁R hz₀ hz₀R
  obtain ⟨f, f₁, fn, hf, hfF₀, hflen, a', b', R', σ, hR', hab', hcase⟩ :=
    exists_prismPathOutcome_of_nonlocal G hG a b R K F₀ hprism hK hF₀K hF₀conn hnotloc hF₀maj
  subst hR'
  obtain ⟨c, d, hcd, hac, hbd⟩ :
      ∃ c d : Fin 3 → V, ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) ∧
        (∀ i, a' i = c (σ i)) ∧ (∀ i, b' i = d (σ i)) := by
    rcases hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, fun i => by rw [h1], fun i => by rw [h2]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, fun i => by rw [h1], fun i => by rw [h2]⟩
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := fun i => formPrism_path hprism i
  have hcmem : ∀ i : Fin 3, c i ∈ R i := by
    rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact fun i => List.mem_of_mem_head? (hpath i).2.1
    · exact fun i => List.mem_of_mem_getLast? (hpath i).2.2
  have hdmem : ∀ i : Fin 3, d i ∈ R i := by
    rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact fun i => List.mem_of_mem_getLast? (hpath i).2.2
    · exact fun i => List.mem_of_mem_head? (hpath i).2.1
  have hne0 : ∀ m : Fin 3, m ≠ 0 → ∀ y ∈ R m, y ∈ R 1 ∨ y ∈ R 2 := by
    intro m hm y hy
    fin_cases m
    · exact absurd rfl hm
    · exact Or.inl hy
    · exact Or.inr hy
  have hf₁F : f₁ ∈ F₀ := hfF₀ f₁ (List.mem_of_mem_head? hf.2.1)
  have hfnF : fn ∈ F₀ := hfF₀ fn (List.mem_of_mem_getLast? hf.2.2)
  refine ⟨f, f₁, fn, hf, fun v hv => hF₀F (hfF₀ v hv), ?_⟩
  rcases hcase with hc1 | hc2 | hc3 | hc4
  · exact (false_of_case_one hG hK4 hprism hK hF₀K hnotloc hF₀maj hx₁R huniq
      hf hfF₀ hab' hc1).elim
  · exfalso
    obtain ⟨hn2, hfa, hfb, -⟩ := hc2
    have hne : f₁ ≠ fn := isPathFrom_ends_ne hf (by simp only [pathLength]; omega)
    have hm : σ (σ.symm 1) = 1 := σ.apply_symm_apply 1
    have h1 : a' (σ.symm 1) ∈ R 1 := by rw [hac (σ.symm 1), hm]; exact hcmem 1
    have h2 : b' (σ.symm 1) ∈ R 1 := by rw [hbd (σ.symm 1), hm]; exact hdmem 1
    exact hne (huniq f₁ hf₁F fn hfnF ⟨_, Or.inl h1, hfa _⟩ ⟨_, Or.inl h2, hfb _⟩)
  · exfalso
    obtain ⟨hn2, hA0, hA1, hB0, hB1, -⟩ := hc3
    have hne : f₁ ≠ fn := isPathFrom_ends_ne hf (by simp only [pathLength]; omega)
    have hσ01 : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
    have hor : σ 0 ≠ 0 ∨ σ 1 ≠ 0 := by
      by_cases h : σ 0 = 0
      · exact Or.inr (fun h' => hσ01 (h.trans h'.symm))
      · exact Or.inl h
    rcases hor with h | h
    · exact hne (huniq f₁ hf₁F fn hfnF
        ⟨a' 0, hne0 _ h _ (by rw [hac 0]; exact hcmem (σ 0)), hA0⟩
        ⟨b' 0, hne0 _ h _ (by rw [hbd 0]; exact hdmem (σ 0)), hB0⟩)
    · exact hne (huniq f₁ hf₁F fn hfnF
        ⟨a' 1, hne0 _ h _ (by rw [hac 1]; exact hcmem (σ 1)), hA1⟩
        ⟨b' 1, hne0 _ h _ (by rw [hbd 1]; exact hdmem (σ 1)), hB1⟩)
  · exact outcome_of_case_four hG hprism hK hF₀K hF₀conn hF₀maj hF₀x₁ hx₁R hFmin huniq
      hf hfF₀ hcd hac hc4

end PaperLib.PerfectGraph
