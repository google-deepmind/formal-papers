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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.InteriorAttachment
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Attachments only at the ends of two paths

Assume there is no nondegenerate appearance of `K₄`, and let `F` have nonlocal attachments to a
prism, none on the third path, and no major vertex. Then no attachment of `F` is internal to the
first or second path. So every attachment is an end of one of these two paths. For the first path
this follows from the theorem on interior attachments, and the second path is the same with the
indices exchanged.

## Main results

* `attachments_rung_ends_of_none_in_third`: every attachment is an end of the first two paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Swapping the first two paths of a prism preserves `FormPrism` and `MajorForPrism`. -/
private lemma formPrism_swap_first_two (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2)) :
    FormPrism G ![a 1, a 0, a 2] ![b 1, b 0, b 2] (R 1) (R 0) (R 2) ∧
      ∀ v : V, MajorForPrism G ![a 1, a 0, a 2] ![b 1, b 0, b 2] v → MajorForPrism G a b v := by
  obtain ⟨htA, htB, hab, hP0, hP1, hP2, h01, h02, h12⟩ := hprism
  refine ⟨?_, ?_⟩
  · refine formPrism_of_data (htA 1 0 (by decide)) (htA 1 2 (by decide))
      (htA 0 2 (by decide)) (htB 1 0 (by decide)) (htB 1 2 (by decide)) (htB 0 2 (by decide))
      (hab 1 1) (hab 1 0) (hab 1 2) (hab 0 1) (hab 0 0) (hab 0 2)
      (hab 2 1) (hab 2 0) (hab 2 2) hP1 hP0 hP2 ?_ h12 h02
    intro u hu v hv
    rw [SimpleGraph.adj_comm, h01 v hv u hu]
    tauto
  · intro v ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.insert_comm] using hA
    · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.insert_comm] using hB

omit [DecidableEq V] [Fintype V] in
/-- Suppose there is no nondegenerate appearance of `K₄` in `G`, `F` is connected with no major
vertex, its attachments to the prism are not local, and none lie on the third path. Then no
attachment is internal to the first or second path, and every attachment is one of `a 0, b 0, a 1, b
1`. -/
theorem attachments_rung_ends_of_none_in_third [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hR₃ : ∀ v ∈ attachments G F K, v ∉ R 2) :
    (∀ x ∈ attachments G F K, x ∉ interior (R 0)) ∧
      (∀ x ∈ attachments G F K, x ∉ interior (R 1)) ∧
      (∀ x ∈ attachments G F K, x = a 0 ∨ x = b 0 ∨ x = a 1 ∨ x = b 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, _, _, hP0, hP1, hP2, _⟩ := id hprism
  have ha2mem : a 2 ∈ R 2 := List.mem_of_mem_head? hP2.2.1
  have hb2mem : b 2 ∈ R 2 := List.mem_of_mem_getLast? hP2.2.2
  have ha2K : a 2 ∈ K := by rw [hK]; exact Or.inr ha2mem
  have hb2K : b 2 ∈ K := by rw [hK]; exact Or.inr hb2mem
  rw [LocalForPrism] at hFloc
  push Not at hFloc
  obtain ⟨hn0, hn1, -, -, -⟩ := hFloc
  obtain ⟨y0, hy0, hy0R⟩ := Set.not_subset.mp hn0
  obtain ⟨y1, hy1, hy1R⟩ := Set.not_subset.mp hn1
  have final : ∀ (f : List V) (f₁ fn : V), IsPathFrom G f f₁ fn → (∀ v ∈ f, v ∈ F) →
      (G.Adj f₁ (a 2) ∨ G.Adj f₁ (b 2)) → False := by
    intro f f₁ fn hf hfF hadj
    have hf₁F : f₁ ∈ F := hfF f₁ (List.mem_of_mem_head? hf.2.1)
    rcases hadj with h | h
    · exact hR₃ (a 2) ⟨ha2K, f₁, hf₁F, h.symm⟩ ha2mem
    · exact hR₃ (b 2) ⟨hb2K, f₁, hf₁F, h.symm⟩ hb2mem
  have step0 : ∀ x ∈ attachments G F K, x ∉ interior (R 0) := by
    intro x hx hxint
    obtain ⟨f, f₁, fn, hf, hfF, hcase⟩ :=
      exists_path_of_interior_attachment G hG hK4 a b R K F hprism hK hFK hFconn hmaj
        x y0 hx hxint hy0 hy0R
    rcases hcase with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩
    · exact final f f₁ fn hf hfF (Or.inl h)
    · exact final f f₁ fn hf hfF (Or.inr h)
  obtain ⟨hprism', hmajSwap⟩ := formPrism_swap_first_two G a b R hprism
  have hK' : K = {v : V | v ∈ (![R 1, R 0, R 2] : Fin 3 → List V) 0} ∪
      {v : V | v ∈ (![R 1, R 0, R 2] : Fin 3 → List V) 1} ∪
      {v : V | v ∈ (![R 1, R 0, R 2] : Fin 3 → List V) 2} := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [hK, Set.union_comm {v : V | v ∈ R 0} {v : V | v ∈ R 1}]
  have step1 : ∀ x ∈ attachments G F K, x ∉ interior (R 1) := by
    intro x hx hxint
    obtain ⟨f, f₁, fn, hf, hfF, hcase⟩ :=
      exists_path_of_interior_attachment G hG hK4 ![a 1, a 0, a 2] ![b 1, b 0, b 2]
        ![R 1, R 0, R 2] K F hprism' hK' hFK hFconn
        (fun v hv hcon ↦ hmaj v hv (hmajSwap v hcon)) x y1 hx hxint hy1 hy1R
    rcases hcase with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩
    · exact final f f₁ fn hf hfF (Or.inl h)
    · exact final f f₁ fn hf hfF (Or.inr h)
  refine ⟨step0, step1, ?_⟩
  intro x hx
  have hxK : x ∈ K := hx.1
  rw [hK] at hxK
  rcases hxK with (hx0 | hx1) | hx2
  · have := step0 x hx
    rw [mem_interior_iff_of_pathFrom hP0] at this
    push Not at this
    rcases eq_or_ne x (a 0) with rfl | hne0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (this hx0 hne0))
  · have := step1 x hx
    rw [mem_interior_iff_of_pathFrom hP1] at this
    push Not at this
    rcases eq_or_ne x (a 1) with rfl | hne1
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (this hx1 hne1)))
  · exact absurd hx2 (hR₃ x hx)

end PaperLib.PerfectGraph
