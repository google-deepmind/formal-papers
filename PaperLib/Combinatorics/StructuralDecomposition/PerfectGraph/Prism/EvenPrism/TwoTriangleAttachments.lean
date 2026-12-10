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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.PathOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Attachments in both triangles

Let `f` be a path of length at least one with nonlocal attachments to a prism. Suppose the
attachments of `f` minus its first end lie in the triangle `a`, and those of `f` minus its last end
lie in the triangle `b`. Then the outcome holds for `f` or for its reverse. This is a parity
argument that uses that `G` is Berge.

## Main results

* `prismPathOutcome_or_reverse_of_two_triangles`: the outcome for `f` or its reverse

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem perm_of_three : ∀ i j m : Fin 3, i ≠ j → i ≠ m → j ≠ m →
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = m := by decide

private theorem fin3_third : ∀ i j : Fin 3, i ≠ j →
    ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by decide

omit [DecidableEq V] [Fintype V] in
private theorem mem_aTriple_on_path_eq {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (i : Fin 3) {x : V} (hxA : x ∈ ({a 0, a 1, a 2} : Set V)) (hxi : x ∈ R i) :
    x = a i := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxA
  rcases hxA with rfl | rfl | rfl
  · exact congrArg a (FormPrism.index_eq_of_a_mem hprism i 0 hxi)
  · exact congrArg a (FormPrism.index_eq_of_a_mem hprism i 1 hxi)
  · exact congrArg a (FormPrism.index_eq_of_a_mem hprism i 2 hxi)

omit [DecidableEq V] [Fintype V] in
private theorem mem_bTriple_on_path_eq {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (i : Fin 3) {x : V} (hxB : x ∈ ({b 0, b 1, b 2} : Set V)) (hxi : x ∈ R i) :
    x = b i := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxB
  rcases hxB with rfl | rfl | rfl
  · exact congrArg b (FormPrism.index_eq_of_b_mem hprism i 0 hxi)
  · exact congrArg b (FormPrism.index_eq_of_b_mem hprism i 1 hxi)
  · exact congrArg b (FormPrism.index_eq_of_b_mem hprism i 2 hxi)

omit [DecidableEq V] [Fintype V] in
/-- Removing the first vertex of an induced path leaves a path beginning at its unique
neighbour of the old first vertex. -/
private theorem drop_one_data {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (hlen : 2 ≤ p.length) :
    IsPathFrom G (p.drop 1) (p[1]'(by omega)) v ∧
      u ∉ p.drop 1 ∧
      ∀ x ∈ p.drop 1, (G.Adj x u ↔ x = p[1]'(by omega)) := by
  have h0 : p[0]'(by omega) = u := getElem_zero_of_head? hp.2.1 (by omega)
  have hnd : p.Nodup := path_nodup hp.1
  refine ⟨isPathFrom_drop hp (by omega), ?_, ?_⟩
  · intro hu
    obtain ⟨s, hs, heq⟩ := mem_drop_iff_exists_getElem.mp hu
    have hi := hnd.getElem_inj_iff.mp (heq.trans h0.symm)
    omega
  · intro x hx
    obtain ⟨s, hs, heq⟩ := mem_drop_iff_exists_getElem.mp hx
    constructor
    · intro hadj
      have hadj' : G.Adj (p[1 + s]'hs) (p[0]'(by omega)) := by rw [heq, h0]; exact hadj
      have hi := (path_adj_iff hp.1 hs (by omega)).mp hadj'
      have hs0 : s = 0 := by omega
      subst s
      rw [← heq]
    · intro hx1
      have hadj : G.Adj (p[1]'(by omega)) (p[0]'(by omega)) :=
        (path_adj_iff hp.1 (by omega) (by omega)).mpr (Or.inr rfl)
      rw [hx1, ← h0]
      exact hadj

omit [DecidableEq V] [Fintype V] in
/-- Every edge between `f` and a prism rung joins `fn` to `a i` or `f₁` to `b i`. -/
private theorem cross_edges_two_triangles {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K F : Set V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f}) (hn : 2 ≤ f.length)
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({a 0, a 1, a 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ ({b 0, b 1, b 2} : Set V)) :
    (∀ i : Fin 3, ∀ r ∈ R i, ∀ x ∈ f, G.Adj r x →
      (r = a i ∧ x = fn) ∨ (r = b i ∧ x = f₁)) ∧
    (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ ∃ i : Fin 3, k = b i) ∨ (x = fn ∧ ∃ i : Fin 3, k = a i)) := by
  classical
  obtain ⟨-, -, hABne, -, -⟩ := formPrism_family.mp hprism
  have hfne : f₁ ≠ fn := isPathFrom_ends_ne hf (by unfold pathLength; omega)
  have hf₁F : f₁ ∈ F := by rw [hfF]; exact mem_of_head?_eq_some hf.2.1
  have hRK : ∀ i : Fin 3, ∀ x : V, x ∈ R i → x ∈ K := by
    intro i x hx
    rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hAindex : ∀ x : V, x ∈ ({a 0, a 1, a 2} : Set V) → ∃ i : Fin 3, x = a i := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hBindex : ∀ x : V, x ∈ ({b 0, b 1, b 2} : Set V) → ∃ i : Fin 3, x = b i := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  refine ⟨?_, ?_⟩
  · intro i r hr x hx hadj
    have hxF : x ∈ F := by rw [hfF]; exact hx
    by_cases hx1 : x = f₁
    · subst x
      have hrB := hX2 ⟨hRK i r hr, f₁, ⟨hf₁F, Set.notMem_singleton_iff.mpr hfne⟩, hadj⟩
      exact Or.inr ⟨mem_bTriple_on_path_eq hprism i hrB hr, rfl⟩
    · have hrA := hX1 ⟨hRK i r hr, x, ⟨hxF, Set.notMem_singleton_iff.mpr hx1⟩, hadj⟩
      have hra : r = a i := mem_aTriple_on_path_eq hprism i hrA hr
      refine Or.inl ⟨hra, ?_⟩
      by_contra hxn
      have hrB := hX2 ⟨hRK i r hr, x, ⟨hxF, Set.notMem_singleton_iff.mpr hxn⟩, hadj⟩
      exact hABne i i (hra.symm.trans (mem_bTriple_on_path_eq hprism i hrB hr))
  · intro x hx k hk hadj
    have hxF : x ∈ F := by rw [hfF]; exact hx
    by_cases hx1 : x = f₁
    · subst x
      have hkB := hX2 ⟨hk, f₁, ⟨hf₁F, Set.notMem_singleton_iff.mpr hfne⟩, hadj.symm⟩
      exact Or.inl ⟨rfl, hBindex k hkB⟩
    · have hkA := hX1 ⟨hk, x, ⟨hxF, Set.notMem_singleton_iff.mpr hx1⟩, hadj.symm⟩
      refine Or.inr ⟨?_, hAindex k hkA⟩
      by_contra hxn
      have hkB := hX2 ⟨hk, x, ⟨hxF, Set.notMem_singleton_iff.mpr hxn⟩, hadj.symm⟩
      obtain ⟨i, hi⟩ := hAindex k hkA
      obtain ⟨j, hj⟩ := hBindex k hkB
      exact hABne i j (hi.symm.trans hj)

omit [DecidableEq V] [Fintype V] in
/-- If `fn` attaches to `a i` and `f₁` attaches to `b i`, then `R i ++ f` is an even hole. -/
private theorem even_add_of_adj_same_rung {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hcrossOnly : ∀ i : Fin 3, ∀ r ∈ R i, ∀ x ∈ f, G.Adj r x →
      (r = a i ∧ x = fn) ∨ (r = b i ∧ x = f₁))
    {i : Fin 3} (hfna : G.Adj fn (a i)) (hfb : G.Adj f₁ (b i)) :
    Even ((R i).length + f.length) := by
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hlen := FormPrism.two_le_length hprism i
  have hhole : IsHoleList G (R i ++ f) := by
    refine glue_hole (hp i) hf (fun r hr hrf => hfK r hrf i hr) ?_ (by omega)
    intro r hr x hx
    refine ⟨fun hadj => (hcrossOnly i r hr x hx hadj).symm, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hfb.symm, hfna.symm]
  simpa only [holeLength, List.length_append] using hG.even_of_isHoleList hhole

omit [DecidableEq V] [Fintype V] in
/-- If `fn` attaches to `a i` and not `a j`, and `f₁` attaches to `b j` (`i ≠ j`), then
`a i :: (R j ++ f)` is an even hole. -/
private theorem even_add_one_of_not_adj_a {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hcrossOnly : ∀ i : Fin 3, ∀ r ∈ R i, ∀ x ∈ f, G.Adj r x →
      (r = a i ∧ x = fn) ∨ (r = b i ∧ x = f₁))
    {i j : Fin 3} (hij : i ≠ j) (hfni : G.Adj fn (a i)) (hfbj : G.Adj f₁ (b j))
    (hnot : ¬ G.Adj fn (a j)) : Even ((R j).length + f.length + 1) := by
  obtain ⟨hAtri, -, hABne, hp, hedge⟩ := formPrism_family.mp hprism
  have hlen := FormPrism.two_le_length hprism j
  have hmemA : ∀ t : Fin 3, a t ∈ R t := fun t => mem_of_head?_eq_some (hp t).2.1
  have hpath : IsPathFrom G (R j ++ f) (a j) fn := by
    refine glue_path (hp j) hf (fun r hr hrf => hfK r hrf j hr) ?_
    intro r hr x hx
    refine ⟨fun hadj => ?_, by rintro ⟨rfl, rfl⟩; exact hfbj.symm⟩
    rcases hcrossOnly j r hr x hx hadj with h | h
    · exact False.elim (hnot (by rw [h.1, h.2] at hadj; exact hadj.symm))
    · exact h
  have hai : a i ∉ R j ++ f := by
    intro hm
    rcases List.mem_append.mp hm with hr | hfmem
    · exact hij (FormPrism.index_eq_of_a_mem hprism j i hr)
    · exact hfK (a i) hfmem i (hmemA i)
  have hint : ∀ x ∈ interior (R j ++ f), ¬ G.Adj (a i) x := by
    intro x hxint hadj
    have hx := (mem_interior_iff_of_pathFrom hpath).mp hxint
    rcases List.mem_append.mp hx.1 with hxR | hxf
    · rcases (hedge i j hij (a i) (hmemA i) x hxR).mp hadj with h | h
      · exact hx.2.1 h.2
      · exact hABne i i h.1
    · rcases hcrossOnly i (a i) (hmemA i) x hxf hadj with h | h
      · exact hx.2.2 h.2
      · exact hABne i i h.1
  have hhole : IsHoleList G (a i :: (R j ++ f)) :=
    isHoleList_of_path_add_vertex hpath
      (by rw [pathLength.eq_1, List.length_append]; omega)
      (hAtri i j hij) hfni.symm hai hint
  simpa only [holeLength, List.length_cons, List.length_append, Nat.add_assoc] using
    hG.even_of_isHoleList hhole

omit [DecidableEq V] [Fintype V] in
/-- Symmetric version of `even_add_one_of_not_adj_a`: if `fn` attaches to `a i`, `f₁` attaches to
`b j` (`i ≠ j`), and `f₁` does not attach to `b i`, then `(R i).length + f.length + 1` is even. -/
private theorem even_add_one_of_not_adj_b {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hcrossOnly : ∀ i : Fin 3, ∀ r ∈ R i, ∀ x ∈ f, G.Adj r x →
      (r = a i ∧ x = fn) ∨ (r = b i ∧ x = f₁))
    {i j : Fin 3} (hij : i ≠ j) (hfni : G.Adj fn (a i)) (hfbj : G.Adj f₁ (b j))
    (hnot : ¬ G.Adj f₁ (b i)) : Even ((R i).length + f.length + 1) := by
  have hrev := even_add_one_of_not_adj_a (R := fun t => (R t).reverse) hG (formPrism_swap hprism)
    (isPathFrom_reverse hf) (by rwa [List.length_reverse])
    (fun x hx t ht => hfK x (List.mem_reverse.mp hx) t (List.mem_reverse.mp ht))
    (fun t r hr x hx hadj =>
      (hcrossOnly t r (List.mem_reverse.mp hr) x (List.mem_reverse.mp hx) hadj).symm)
    hij.symm hfbj hfni hnot
  simpa only [List.length_reverse] using hrev

omit [DecidableEq V] [Fintype V] in
/-- If `fn` attaches to `a 0`, `f₁` attaches to `b 1`, and neither attaches to `a 2` or `b 2`,
then `a 0 :: (R 2 ++ (b 1 :: f))` is an even hole. -/
private theorem even_add_two_of_neither_third [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hcrossOnly : ∀ i : Fin 3, ∀ r ∈ R i, ∀ x ∈ f, G.Adj r x →
      (r = a i ∧ x = fn) ∨ (r = b i ∧ x = f₁))
    (hfn0 : G.Adj fn (a 0)) (hf₁b1 : G.Adj f₁ (b 1))
    (hfn2 : ¬ G.Adj fn (a 2)) (hfb2 : ¬ G.Adj f₁ (b 2)) :
    Even ((R 2).length + f.length + 2) := by
  obtain ⟨hAtri, hBtri, hABne, hp, hedge⟩ := formPrism_family.mp hprism
  have hlen := FormPrism.two_le_length hprism 2
  have hmemA : ∀ t : Fin 3, a t ∈ R t := fun t => mem_of_head?_eq_some (hp t).2.1
  have hmemB : ∀ t : Fin 3, b t ∈ R t := fun t => mem_of_getLast?_eq_some (hp t).2.2
  have hq : IsPathFrom G (b 1 :: f) (b 1) fn := by
    refine isPathFrom_cons hf hf₁b1.symm (fun hm => hfK (b 1) hm 1 (hmemB 1)) ?_
    intro x hx hxne hadj
    rcases hcrossOnly 1 (b 1) (hmemB 1) x hx hadj with h | h
    · exact False.elim (hABne 1 1 h.1.symm)
    · exact hxne h.2
  have hpath : IsPathFrom G (R 2 ++ (b 1 :: f)) (a 2) fn := by
    refine glue_path (hp 2) hq ?_ ?_
    · intro r hr hrq
      rcases List.mem_cons.mp hrq with rfl | hrf
      · exact FormPrism.paths_disjoint hprism (by decide : (2 : Fin 3) ≠ 1) hr (hmemB 1)
      · exact hfK r hrf 2 hr
    · intro r hr y hy
      refine ⟨fun hadj => ?_, by rintro ⟨rfl, rfl⟩; exact hBtri 2 1 (by decide)⟩
      rcases List.mem_cons.mp hy with rfl | hyf
      · rcases (hedge 2 1 (by decide) r hr (b 1) (hmemB 1)).mp hadj with h | h
        · exact False.elim (hABne 1 1 h.2.symm)
        · exact ⟨h.1, rfl⟩
      · rcases hcrossOnly 2 r hr y hyf hadj with h | h
        · exact False.elim (hfn2 (by rw [h.1, h.2] at hadj; exact hadj.symm))
        · exact False.elim (hfb2 (by rw [h.1, h.2] at hadj; exact hadj.symm))
  have ha0not : a 0 ∉ R 2 ++ (b 1 :: f) := by
    intro hm
    rcases List.mem_append.mp hm with hr | hqmem
    · exact (by decide : (0 : Fin 3) ≠ 2) (FormPrism.index_eq_of_a_mem hprism 2 0 hr)
    · rcases List.mem_cons.mp hqmem with hab | hfm
      · exact hABne 0 1 hab
      · exact hfK (a 0) hfm 0 (hmemA 0)
  have hint : ∀ x ∈ interior (R 2 ++ (b 1 :: f)), ¬ G.Adj (a 0) x := by
    intro x hxint hadj
    have hx := (mem_interior_iff_of_pathFrom hpath).mp hxint
    rcases List.mem_append.mp hx.1 with hxR | hxq
    · rcases (hedge 0 2 (by decide) (a 0) (hmemA 0) x hxR).mp hadj with h | h
      · exact hx.2.1 h.2
      · exact hABne 0 0 h.1
    · rcases List.mem_cons.mp hxq with rfl | hxf
      · rcases (hedge 0 1 (by decide) (a 0) (hmemA 0) (b 1) (hmemB 1)).mp hadj with h | h
        · exact hABne 1 1 h.2.symm
        · exact hABne 0 0 h.1
      · rcases hcrossOnly 0 (a 0) (hmemA 0) x hxf hadj with h | h
        · exact hx.2.2 h.2
        · exact hABne 0 0 h.1
  have hhole : IsHoleList G (a 0 :: (R 2 ++ (b 1 :: f))) :=
    isHoleList_of_path_add_vertex hpath
      (by rw [pathLength.eq_1, List.length_append, List.length_cons]; omega)
      (hAtri 0 2 (by decide)) hfn0.symm ha0not hint
  simpa only [holeLength, List.length_cons, List.length_append, Nat.add_assoc] using
    hG.even_of_isHoleList hhole

omit [DecidableEq V] [Fintype V] in
/-- If `f₁` attaches to `b 1`, `fn` attaches to `a 2`, and `f₁` does not attach to `b 2`, then
`(R 2).drop 1 ++ (b 1 :: (f ++ [a 2]))` is an even hole. -/
private theorem even_add_one_of_adj_a2_not_b2 [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hcrossOnly : ∀ i : Fin 3, ∀ r ∈ R i, ∀ x ∈ f, G.Adj r x →
      (r = a i ∧ x = fn) ∨ (r = b i ∧ x = f₁))
    (hf₁b1 : G.Adj f₁ (b 1)) (hfn2 : G.Adj fn (a 2)) (hfb2 : ¬ G.Adj f₁ (b 2)) :
    Even ((R 2).length + f.length + 1) := by
  obtain ⟨-, hBtri, hABne, hp, hedge⟩ := formPrism_family.mp hprism
  have hlen := FormPrism.two_le_length hprism 2
  have hmemA : ∀ t : Fin 3, a t ∈ R t := fun t => mem_of_head?_eq_some (hp t).2.1
  have hmemB : ∀ t : Fin 3, b t ∈ R t := fun t => mem_of_getLast?_eq_some (hp t).2.2
  obtain ⟨hP, ha2P, hPfirst⟩ := drop_one_data (hp 2) hlen
  let d : V := (R 2)[1]'(by omega)
  have hdP : d ∈ (R 2).drop 1 := mem_drop_iff_exists_getElem.mpr ⟨0, by omega, rfl⟩
  have hQ : IsPathFrom G (b 1 :: (f ++ [a 2])) (b 1) (a 2) := by
    refine isPathFrom_cons_concat hf hf₁b1.symm hfn2.symm ?_ (hABne 2 1).symm
      (fun hm => hfK (b 1) hm 1 (hmemB 1)) (fun hm => hfK (a 2) hm 2 (hmemA 2)) ?_ ?_
    · intro hadj
      rcases (hedge 2 1 (by decide) (a 2) (hmemA 2) (b 1) (hmemB 1)).mp hadj.symm with h | h
      · exact hABne 1 1 h.2.symm
      · exact hABne 2 2 h.1
    · intro x hx hxne hadj
      rcases hcrossOnly 1 (b 1) (hmemB 1) x hx hadj with h | h
      · exact False.elim (hABne 1 1 h.1.symm)
      · exact hxne h.2
    · intro x hx hxne hadj
      rcases hcrossOnly 2 (a 2) (hmemA 2) x hx hadj with h | h
      · exact hxne h.2
      · exact False.elim (hABne 2 2 h.1)
  have hdisj : ∀ x ∈ (R 2).drop 1, x ∉ b 1 :: (f ++ [a 2]) := by
    intro x hxP hxQ
    have hxR : x ∈ R 2 := List.mem_of_mem_drop hxP
    rcases mem_cons_append_singleton.mp hxQ with rfl | hxf | rfl
    · exact FormPrism.paths_disjoint hprism (by decide : (2 : Fin 3) ≠ 1) hxR (hmemB 1)
    · exact hfK x hxf 2 hxR
    · exact ha2P hxP
  have hcross : ∀ x ∈ (R 2).drop 1, ∀ y ∈ b 1 :: (f ++ [a 2]),
      (G.Adj x y ↔ (x = b 2 ∧ y = b 1) ∨ (x = d ∧ y = a 2)) := by
    intro x hxP y hyQ
    have hxR : x ∈ R 2 := List.mem_of_mem_drop hxP
    refine ⟨fun hadj => ?_, ?_⟩
    · rcases mem_cons_append_singleton.mp hyQ with rfl | hyf | rfl
      · rcases (hedge 2 1 (by decide) x hxR (b 1) (hmemB 1)).mp hadj with h | h
        · exact False.elim (hABne 1 1 h.2.symm)
        · exact Or.inl ⟨h.1, rfl⟩
      · rcases hcrossOnly 2 x hxR y hyf hadj with h | h
        · exact False.elim (ha2P (h.1 ▸ hxP))
        · exact False.elim (hfb2 (by rw [h.1, h.2] at hadj; exact hadj.symm))
      · exact Or.inr ⟨(hPfirst x hxP).mp hadj, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hBtri 2 1 (by decide)
      · exact (hPfirst d hdP).mpr rfl
  have hhole : IsHoleList G ((R 2).drop 1 ++ (b 1 :: (f ++ [a 2]))) :=
    glue_hole hP hQ hdisj hcross (by
      simp only [List.length_drop, List.length_cons, List.length_append, List.length_nil]; omega)
  have hev := hG.even_of_isHoleList hhole
  have heq :
      ((R 2).drop 1).length + (b 1 :: (f ++ [a 2])).length = (R 2).length + f.length + 1 := by
    simp only [List.length_drop, List.length_cons, List.length_append, List.length_nil]; omega
  rwa [holeLength, List.length_append, heq] at hev

omit [DecidableEq V] [Fintype V] in
/-- Symmetric version of `even_add_one_of_adj_a2_not_b2` for `f₁` attached to `b 2` and `fn` not
attached to `a 2`. -/
private theorem even_add_one_of_adj_b2_not_a2 [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hcrossOnly : ∀ i : Fin 3, ∀ r ∈ R i, ∀ x ∈ f, G.Adj r x →
      (r = a i ∧ x = fn) ∨ (r = b i ∧ x = f₁))
    (hfn0 : G.Adj fn (a 0)) (hfb2 : G.Adj f₁ (b 2)) (hfn2 : ¬ G.Adj fn (a 2)) :
    Even ((R 2).length + f.length + 1) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hτ1 : τ 1 = 0 := by decide
  have hτ2 : τ 2 = 2 := by decide
  have hrev := even_add_one_of_adj_a2_not_b2 (R := fun t => (R (τ t)).reverse) hG
    (formPrism_swap (formPrism_perm hprism τ)) (isPathFrom_reverse hf)
    (by rwa [List.length_reverse])
    (fun x hx t ht => hfK x (List.mem_reverse.mp hx) (τ t) (List.mem_reverse.mp ht))
    (fun t r hr x hx hadj =>
      (hcrossOnly (τ t) r (List.mem_reverse.mp hr) x (List.mem_reverse.mp hx) hadj).symm)
    (by simpa only [hτ1] using hfn0) (by simpa only [hτ2] using hfb2)
    (by simpa only [hτ2] using hfn2)
  simpa only [hτ2, List.length_reverse] using hrev

omit [DecidableEq V] [Fintype V] in
/-- Packaging the two-triangle outcomes when `fn` attaches to `a 0, a 1` and `f₁` attaches to
`b 0, b 1`. -/
private theorem outcome_even_two_triangles {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K : Set V} {f : List V} {f₁ fn : V} (hn : 2 ≤ f.length)
    (hEdge : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ ∃ i : Fin 3, k = b i) ∨ (x = fn ∧ ∃ i : Fin 3, k = a i))
    (hfn0 : G.Adj fn (a 0)) (hfn1 : G.Adj fn (a 1))
    (hfb0 : G.Adj f₁ (b 0)) (hf₁b1 : G.Adj f₁ (b 1))
    (hboth : (G.Adj fn (a 2) ∧ G.Adj f₁ (b 2)) ∨ (¬ G.Adj fn (a 2) ∧ ¬ G.Adj f₁ (b 2))) :
    PrismPathOutcome G a b R K f f₁ fn := by
  rcases hboth with ⟨hfn2, hfb2⟩ | ⟨hfn2, hfb2⟩
  · refine ⟨b, a, R, Equiv.refl (Fin 3), rfl, Or.inr ⟨rfl, rfl⟩,
      Or.inr (Or.inl ⟨hn, ?_, ?_, hEdge⟩)⟩
    · intro i; rcases fin3_cases i with rfl | rfl | rfl; exacts [hfb0, hf₁b1, hfb2]
    · intro i; rcases fin3_cases i with rfl | rfl | rfl; exacts [hfn0, hfn1, hfn2]
  · refine ⟨b, a, R, Equiv.refl (Fin 3), rfl, Or.inr ⟨rfl, rfl⟩,
      Or.inr (Or.inr (Or.inl ⟨hn, hfb0, hf₁b1, hfn0, hfn1, ?_⟩))⟩
    intro x hx k hk hadj
    rcases hEdge x hx k hk hadj with ⟨hx1, i, hi⟩ | ⟨hxn, i, hi⟩
    · refine Or.inl ⟨hx1, ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi
      · exact False.elim (hfb2 (by rw [hx1, hi] at hadj; exact hadj))
    · refine Or.inr ⟨hxn, ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi
      · exact False.elim (hfn2 (by rw [hxn, hi] at hadj; exact hadj))

omit [DecidableEq V] [Fintype V] in
/-- Packaging the fourth outcome for `f.reverse` or `f` in the odd parity case. -/
private theorem outcome_odd_two_triangles {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K : Set V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hEdge : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ ∃ i : Fin 3, k = b i) ∨ (x = fn ∧ ∃ i : Fin 3, k = a i))
    (hfn0 : G.Adj fn (a 0)) (hf₁b1 : G.Adj f₁ (b 1))
    (hfn1 : ¬ G.Adj fn (a 1)) (hfb0 : ¬ G.Adj f₁ (b 0))
    (hxor : (G.Adj fn (a 2) ∧ ¬ G.Adj f₁ (b 2)) ∨ (G.Adj f₁ (b 2) ∧ ¬ G.Adj fn (a 2))) :
    PrismPathOutcome G a b R K f f₁ fn ∨ PrismPathOutcome G a b R K f.reverse fn f₁ := by
  obtain ⟨-, -, hABne, hp, -⟩ := formPrism_family.mp hprism
  have hmemA : ∀ i : Fin 3, a i ∈ R i := fun i => mem_of_head?_eq_some (hp i).2.1
  have hmemB : ∀ i : Fin 3, b i ∈ R i := fun i => mem_of_getLast?_eq_some (hp i).2.2
  rcases hxor with ⟨hfn2, hfb2⟩ | ⟨hfb2, hfn2⟩
  · right
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ :=
      perm_of_three (0 : Fin 3) (2 : Fin 3) (1 : Fin 3) (by decide) (by decide) (by decide)
    refine ⟨fun i => a (σ i), fun i => b (σ i), fun i => R (σ i), σ,
      rfl, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨by simpa only [hσ0] using hfn0,
        by simpa only [hσ1] using hfn2,
        ⟨b 1, by simpa only [hσ2] using hmemB 1, by simpa only [hσ2] using (hABne 1 1).symm,
          hf₁b1⟩, ?_⟩))⟩
    intro x hx k hk hkne hadj
    rcases hEdge x (List.mem_reverse.mp hx) k hk hadj with ⟨hx1, i, hi⟩ | ⟨hxn, i, hi⟩
    · refine Or.inr ⟨hx1, ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact False.elim (hfb0 (by rw [hx1, hi] at hadj; exact hadj))
      · simpa only [hσ2, hi] using hmemB 1
      · exact False.elim (hfb2 (by rw [hx1, hi] at hadj; exact hadj))
    · refine Or.inl ⟨hxn, ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl (by simpa only [hσ0] using hi)
      · exact False.elim (hkne (by simpa only [hσ2] using hi))
      · exact Or.inr (by simpa only [hσ1] using hi)
  · left
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ :=
      perm_of_three (1 : Fin 3) (2 : Fin 3) (0 : Fin 3) (by decide) (by decide) (by decide)
    refine ⟨fun i => b (σ i), fun i => a (σ i), fun i => R (σ i), σ,
      rfl, Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨by simpa only [hσ0] using hf₁b1,
        by simpa only [hσ1] using hfb2,
        ⟨a 0, by simpa only [hσ2] using hmemA 0, by simpa only [hσ2] using hABne 0 0,
          hfn0⟩, ?_⟩))⟩
    intro x hx k hk hkne hadj
    rcases hEdge x hx k hk hadj with ⟨hx1, i, hi⟩ | ⟨hxn, i, hi⟩
    · refine Or.inl ⟨hx1, ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact False.elim (hkne (by simpa only [hσ2] using hi))
      · exact Or.inl (by simpa only [hσ0] using hi)
      · exact Or.inr (by simpa only [hσ1] using hi)
    · refine Or.inr ⟨hxn, ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · simpa only [hσ2, hi] using hmemA 0
      · exact False.elim (hfn1 (by rw [hxn, hi] at hadj; exact hadj))
      · exact False.elim (hfn2 (by rw [hxn, hi] at hadj; exact hadj))

omit [DecidableEq V] [Fintype V] in
/-- The parity argument after relabelling the two known endpoint attachments to
`fn-a 0` and `f₁-b 1`. -/
private theorem prismPathOutcome_or_reverse_of_adj_a0_b1 [Finite V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V) (f : List V) (f₁ fn : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f})
    (hn : 2 ≤ f.length)
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({a 0, a 1, a 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ ({b 0, b 1, b 2} : Set V))
    (hfn0 : G.Adj fn (a 0)) (hf₁b1 : G.Adj f₁ (b 1)) :
    PrismPathOutcome G a b R K f f₁ fn ∨
      PrismPathOutcome G a b R K f.reverse fn f₁ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i := by
    intro x hx i hxi
    refine (hFK (by rw [hfF]; exact hx)) ?_
    rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [Or.inl (Or.inl hxi), Or.inl (Or.inr hxi), Or.inr hxi]
  obtain ⟨hcrossOnly, hEdge⟩ := cross_edges_two_triangles hprism hK hf hfF hn hX1 hX2
  have hpar := formPrism_rungs_same_parity G hG a b (R 0) (R 1) (R 2) hprism
  have hlen01 : Even (R 0).length ↔ Even (R 1).length := by
    rw [length_eq_pathLength_add_one (hp 0).1, length_eq_pathLength_add_one (hp 1).1,
      Nat.even_add_one, Nat.even_add_one]
    exact not_congr hpar.1
  have hlen02 : Even (R 0).length ↔ Even (R 2).length := by
    rw [length_eq_pathLength_add_one (hp 0).1, length_eq_pathLength_add_one (hp 2).1,
      Nat.even_add_one, Nat.even_add_one]
    exact not_congr hpar.2
  have htotal : ∀ i : Fin 3, Even ((R i).length + f.length) ↔ Even ((R 0).length + f.length) := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · rfl
    · rw [Nat.even_add, Nat.even_add]; exact iff_congr hlen01.symm Iff.rfl
    · rw [Nat.even_add, Nat.even_add]; exact iff_congr hlen02.symm Iff.rfl
  by_cases heven : Even ((R 0).length + f.length)
  · have hfn1 : G.Adj fn (a 1) := by
      by_contra hnot
      have hh := even_add_one_of_not_adj_a hG hprism hf hn hfK hcrossOnly
        (by decide : (0 : Fin 3) ≠ 1) hfn0 hf₁b1 hnot
      exact (Nat.even_add_one.mp hh) ((htotal 1).mpr heven)
    have hfb0 : G.Adj f₁ (b 0) := by
      by_contra hnot
      have hh := even_add_one_of_not_adj_b hG hprism hf hn hfK hcrossOnly
        (by decide : (0 : Fin 3) ≠ 1) hfn0 hf₁b1 hnot
      exact (Nat.even_add_one.mp hh) heven
    refine Or.inl (outcome_even_two_triangles hn hEdge hfn0 hfn1 hfb0 hf₁b1 ?_)
    by_cases hfn2 : G.Adj fn (a 2)
    · have hfb2 : G.Adj f₁ (b 2) := by
        by_contra hnot
        have hh := even_add_one_of_adj_a2_not_b2 hG hprism hf hn hfK hcrossOnly hf₁b1 hfn2 hnot
        exact (Nat.even_add_one.mp hh) ((htotal 2).mpr heven)
      exact Or.inl ⟨hfn2, hfb2⟩
    · by_cases hfb2 : G.Adj f₁ (b 2)
      · have hh := even_add_one_of_adj_b2_not_a2 hG hprism hf hn hfK hcrossOnly hfn0 hfb2 hfn2
        exact False.elim ((Nat.even_add_one.mp hh) ((htotal 2).mpr heven))
      · exact Or.inr ⟨hfn2, hfb2⟩
  · have hfn1 : ¬ G.Adj fn (a 1) := fun hadj =>
      heven ((htotal 1).mp (even_add_of_adj_same_rung hG hprism hf hn hfK hcrossOnly hadj hf₁b1))
    have hfb0 : ¬ G.Adj f₁ (b 0) := fun hadj =>
      heven (even_add_of_adj_same_rung hG hprism hf hn hfK hcrossOnly hfn0 hadj)
    have hnotBoth : ¬ (G.Adj fn (a 2) ∧ G.Adj f₁ (b 2)) := fun ⟨ha2, hb2⟩ =>
      heven ((htotal 2).mp (even_add_of_adj_same_rung hG hprism hf hn hfK hcrossOnly ha2 hb2))
    have hsome : G.Adj fn (a 2) ∨ G.Adj f₁ (b 2) := by
      by_contra hnone
      push Not at hnone
      have hh := even_add_two_of_neither_third hG hprism hf hn hfK hcrossOnly
        hfn0 hf₁b1 hnone.1 hnone.2
      rw [Nat.even_add] at hh
      exact heven ((htotal 2).mp (hh.mpr even_two))
    exact outcome_odd_two_triangles hprism hEdge hfn0 hf₁b1 hfn1 hfb0
      (hsome.elim (fun h => Or.inl ⟨h, fun hb => hnotBoth ⟨h, hb⟩⟩)
        (fun h => Or.inr ⟨h, fun ha => hnotBoth ⟨ha, h⟩⟩))

omit [DecidableEq V] [Fintype V] in
/-- Finds distinct indices `i ≠ j` such that `fn` is adjacent to `a i` and `f₁` is adjacent to
`b j` when attachments are non-local and lie in the two triangles. -/
private theorem exists_distinct_triangle_attachments {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K F : Set V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f}) (hn : 2 ≤ f.length)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({a 0, a 1, a 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ ({b 0, b 1, b 2} : Set V)) :
    ∃ i j : Fin 3, i ≠ j ∧ G.Adj fn (a i) ∧ G.Adj f₁ (b j) := by
  classical
  obtain ⟨-, -, hABne, hp, -⟩ := formPrism_family.mp hprism
  have hfne : f₁ ≠ fn := isPathFrom_ends_ne hf (by unfold pathLength; omega)
  have hf₁F : f₁ ∈ F := by rw [hfF]; exact mem_of_head?_eq_some hf.2.1
  have hmemA : ∀ i : Fin 3, a i ∈ R i := fun i => mem_of_head?_eq_some (hp i).2.1
  have hmemB : ∀ i : Fin 3, b i ∈ R i := fun i => mem_of_getLast?_eq_some (hp i).2.2
  have hAindex : ∀ x : V, x ∈ ({a 0, a 1, a 2} : Set V) → ∃ i : Fin 3, x = a i := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hBindex : ∀ x : V, x ∈ ({b 0, b 1, b 2} : Set V) → ∃ i : Fin 3, x = b i := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hAmem : ∀ i : Fin 3, a i ∈ ({a 0, a 1, a 2} : Set V) := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  have hBmem : ∀ i : Fin 3, b i ∈ ({b 0, b 1, b 2} : Set V) := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  have hatt : ∀ x ∈ attachments G F K,
      (∃ i : Fin 3, x = a i ∧ G.Adj fn x) ∨ (∃ i : Fin 3, x = b i ∧ G.Adj f₁ x) := by
    rintro x ⟨hxK, w, hwF, hadj⟩
    by_cases hw1 : w = f₁
    · subst w
      obtain ⟨i, hi⟩ := hBindex x
        (hX2 ⟨hxK, f₁, ⟨hf₁F, Set.notMem_singleton_iff.mpr hfne⟩, hadj⟩)
      exact Or.inr ⟨i, hi, hadj.symm⟩
    · have hxA := hX1 ⟨hxK, w, ⟨hwF, Set.notMem_singleton_iff.mpr hw1⟩, hadj⟩
      by_cases hwn : w = fn
      · subst w; obtain ⟨i, hi⟩ := hAindex x hxA; exact Or.inl ⟨i, hi, hadj.symm⟩
      · have hxB := hX2 ⟨hxK, w, ⟨hwF, Set.notMem_singleton_iff.mpr hwn⟩, hadj⟩
        obtain ⟨i, hi⟩ := hAindex x hxA
        obtain ⟨j, hj⟩ := hBindex x hxB
        exact False.elim (hABne i j (hi.symm.trans hj))
  have hfnA : ∃ i : Fin 3, G.Adj fn (a i) := by
    by_contra hnone; push Not at hnone
    refine hFloc (Or.inr (Or.inr (Or.inr (Or.inr fun x hx => ?_))))
    rcases hatt x hx with ⟨i, hi, hadj⟩ | ⟨i, hi, -⟩
    · exact False.elim (hnone i (by simpa only [hi] using hadj))
    · simpa only [hi] using hBmem i
  have hf₁B : ∃ i : Fin 3, G.Adj f₁ (b i) := by
    by_contra hnone; push Not at hnone
    refine hFloc (Or.inr (Or.inr (Or.inr (Or.inl fun x hx => ?_))))
    rcases hatt x hx with ⟨i, hi, -⟩ | ⟨i, hi, hadj⟩
    · simpa only [hi] using hAmem i
    · exact False.elim (hnone i (by simpa only [hi] using hadj))
  by_contra hnone
  obtain ⟨i, hi⟩ := hfnA
  obtain ⟨j, hj⟩ := hf₁B
  have hsame : ∀ r s : Fin 3, G.Adj fn (a r) → G.Adj f₁ (b s) → r = s := fun r s hr hs => by
    by_contra hrs; exact hnone ⟨r, s, hrs, hr, hs⟩
  have hij : i = j := hsame i j hi hj
  have hsub : attachments G F K ⊆ {x : V | x ∈ R i} := by
    intro x hx
    rcases hatt x hx with ⟨r, hr, hadj⟩ | ⟨s, hs, hadj⟩
    · rw [hr, (hsame r j (by simpa only [hr] using hadj) hj).trans hij.symm]; exact hmemA i
    · rw [hs, ← hsame i s hi (by simpa only [hs] using hadj)]; exact hmemB i
  exact hFloc (by
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [Or.inl hsub, Or.inr (Or.inl hsub), Or.inr (Or.inr (Or.inl hsub))])

omit [DecidableEq V] [Fintype V] in
/-- If the attachments of `F \ {f₁}` lie in the triangle `a` and those of `F \ {fn}` lie in the
triangle `b`, then the outcome holds for `f` or for its reverse. The path may have to be reversed,
because the outcome fixes which end carries the two triangle neighbours. -/
theorem prismPathOutcome_or_reverse_of_two_triangles [Finite V] (G : SimpleGraph V) (hG : IsBerge
    G) (a b : Fin 3 → V)
    (R : Fin 3 → List V)
    (K F : Set V) (f : List V) (f₁ fn : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ)
    (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f}) (hn : 2 ≤ f.length)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({a 0, a 1, a 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ ({b 0, b 1, b 2} : Set V)) :
    PrismPathOutcome G a b R K f f₁ fn ∨ PrismPathOutcome G a b R K f.reverse fn f₁ := by
  obtain ⟨i, j, hij, hfni, hfbj⟩ :=
    exists_distinct_triangle_attachments hprism hf hfF hn hFloc hX1 hX2
  obtain ⟨m, hmi, hmj⟩ := fin3_third i j hij
  obtain ⟨σ, hσ0, hσ1, -⟩ := perm_of_three i j m hij (Ne.symm hmi) (Ne.symm hmj)
  have hc := prismPathOutcome_or_reverse_of_adj_a0_b1 G hG (fun t => a (σ t)) (fun t => b (σ t))
    (fun t => R (σ t)) K F f f₁ fn (formPrism_perm hprism σ)
    (by rw [hK]; exact (prismVertices_perm R σ).symm)
    hFK hf hfF hn
    (by rw [triple_perm a σ]; exact hX1)
    (by rw [triple_perm b σ]; exact hX2)
    (by simpa only [hσ0] using hfni) (by simpa only [hσ1] using hfbj)
  exact hc.elim (fun h => Or.inl (prismPathOutcome_of_perm σ h))
    (fun h => Or.inr (prismPathOutcome_of_perm σ h))

end PaperLib.PerfectGraph
