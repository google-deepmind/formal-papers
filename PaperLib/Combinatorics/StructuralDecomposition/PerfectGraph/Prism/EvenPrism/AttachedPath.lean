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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.NonlocalPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.TrianglePathAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.TwoPathAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.TwoTriangleAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Paths attached to a prism

Let `F` be a connected set off a prism in a Berge graph, with no major vertex and with attachments
that are not local. Then `F` contains a path whose attachments to the prism take one of four forms,
after relabelling the prism.

## Main results

* `exists_prismPathOutcome_of_nonlocal`: a path in `F` with one of the four attachment patterns

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Bookkeeping -/

omit [Fintype V] [DecidableEq V] in
/-- Locality passes to subsets. -/
private theorem local_mono {a b : Fin 3 → V} {R₁ R₂ R₃ : List V} {Y Z : Set V}
    (h : LocalForPrism a b R₁ R₂ R₃ Y) (hZY : Z ⊆ Y) :
    LocalForPrism a b R₁ R₂ R₃ Z := by
  rcases h with h | h | h | h | h
  exacts [Or.inl (hZY.trans h), Or.inr (Or.inl (hZY.trans h)),
    Or.inr (Or.inr (Or.inl (hZY.trans h))),
    Or.inr (Or.inr (Or.inr (Or.inl (hZY.trans h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (hZY.trans h))))]

omit [Fintype V] [DecidableEq V] in
private theorem exists_minimal_nonlocal [Finite V] (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F : Set V) (hFconn : ConnectedSet G F)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K)) :
    ∃ F₀ : Set V, F₀ ⊆ F ∧ ConnectedSet G F₀ ∧
      ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F₀ K) ∧
      ∀ F₁ : Set V, F₁ ⊆ F₀ → ConnectedSet G F₁ →
        ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F₁ K) → F₁ = F₀ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨F₀, hF₀, hmin⟩ :=
    Set.exists_min_image
      {F' : Set V | F' ⊆ F ∧ ConnectedSet G F' ∧
        ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F' K)}
      Set.ncard (Set.toFinite _) ⟨F, subset_rfl, hFconn, hFloc⟩
  exact ⟨F₀, hF₀.1, hF₀.2.1, hF₀.2.2, fun F₁ h1 h2 h3 =>
    Set.eq_of_subset_of_ncard_le h1 (hmin F₁ ⟨h1.trans hF₀.1, h2, h3⟩) (Set.toFinite _)⟩

omit [Fintype V] [DecidableEq V] in
private theorem concl_swap_rev (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (K : Set V) (f : List V) (f₁ fn : V)
    (h : PrismPathOutcome G b a (fun i => (R i).reverse) K f f₁ fn) :
    PrismPathOutcome G a b R K f f₁ fn := by
  obtain ⟨a', b', R', σ, hR', hab, hcase⟩ := h
  subst hR'
  exact ⟨a', b', fun i => R (σ i), σ, rfl, hab.symm, by
    simpa only [List.mem_reverse] using hcase⟩

/-! ### Relabelled attachment cases -/

omit [DecidableEq V] [Fintype V] in
private theorem case_two_fwd [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F : Set V) (f : List V) (f₁ fn : V) (σ : Equiv.Perm (Fin 3))
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f})
    (hn : 2 ≤ f.length) (hFmaj : ∀ w ∈ F, ¬ MajorForPrism G a b w)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({a 0, a 1, a 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ {v : V | v ∈ R (σ 0)}) :
    PrismPathOutcome G a b R K f.reverse fn f₁ := by
  classical
  have := Fintype.ofFinite V
  refine prismPathOutcome_of_perm σ ?_
  refine prismPathOutcome_reverse_of_triangle_and_path G hG (fun i => a (σ i)) (fun i => b (σ i))
    (fun i => R (σ i)) K F f f₁ fn (formPrism_perm hprism σ) ?_ hFK hf hfF hn
    (fun w hw h => hFmaj w hw ((majorForPrism_perm σ).mp h))
    (fun h => hFloc ((localForPrism_perm σ).mp h)) ?_ hX2
  · rw [hK]; exact (prismVertices_perm R σ).symm
  · rw [triple_perm a σ]; exact hX1

omit [DecidableEq V] [Fintype V] in
private theorem case_two_swap [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F : Set V) (f : List V) (f₁ fn : V) (σ : Equiv.Perm (Fin 3))
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f})
    (hn : 2 ≤ f.length) (hFmaj : ∀ w ∈ F, ¬ MajorForPrism G a b w)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({b 0, b 1, b 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ {v : V | v ∈ R (σ 0)}) :
    PrismPathOutcome G a b R K f.reverse fn f₁ := by
  classical
  have := Fintype.ofFinite V
  refine concl_swap_rev G a b R K f.reverse fn f₁ ?_
  refine case_two_fwd G hG b a (fun i => (R i).reverse) K F f f₁ fn σ
    (formPrism_swap hprism) ?_ hFK hf hfF hn
    (fun w hw h => hFmaj w hw (majorForPrism_swap.mp h))
    (fun h => hFloc (localForPrism_swap.mp h)) hX1 ?_
  · rw [hK]; exact (prismVertices_reverse (R 0) (R 1) (R 2)).symm
  · intro z hz
    have h := hX2 hz
    simpa only [Set.mem_ofPred_eq, List.mem_reverse] using h

omit [DecidableEq V] [Fintype V] in
private theorem case_three_fwd [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F : Set V) (f : List V) (f₁ fn : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f})
    (hn : 2 ≤ f.length)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({a 0, a 1, a 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ ({b 0, b 1, b 2} : Set V)) :
    PrismPathOutcome G a b R K f f₁ fn ∨
      PrismPathOutcome G a b R K f.reverse fn f₁ :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  prismPathOutcome_or_reverse_of_two_triangles G hG a b R K F f f₁ fn hprism hK hFK hf hfF hn
      hFloc hX1 hX2

omit [DecidableEq V] [Fintype V] in
private theorem case_three_swap [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F : Set V) (f : List V) (f₁ fn : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f})
    (hn : 2 ≤ f.length)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ ({b 0, b 1, b 2} : Set V))
    (hX2 : attachments G (F \ {fn}) K ⊆ ({a 0, a 1, a 2} : Set V)) :
    PrismPathOutcome G a b R K f f₁ fn ∨
      PrismPathOutcome G a b R K f.reverse fn f₁ := by
  classical
  have := Fintype.ofFinite V
  have hKr : K = {v : V | v ∈ (R 0).reverse} ∪ {v : V | v ∈ (R 1).reverse} ∪
      {v : V | v ∈ (R 2).reverse} := by
    rw [hK]; exact (prismVertices_reverse (R 0) (R 1) (R 2)).symm
  rcases case_three_fwd G hG b a (fun i => (R i).reverse) K F f f₁ fn
    (formPrism_swap hprism) hKr hFK hf hfF hn
    (fun h => hFloc (localForPrism_swap.mp h)) hX1 hX2 with h | h
  · exact Or.inl (concl_swap_rev G a b R K f f₁ fn h)
  · exact Or.inr (concl_swap_rev G a b R K f.reverse fn f₁ h)

omit [DecidableEq V] [Fintype V] in
private theorem case_endgame [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F : Set V) (f : List V) (f₁ fn : V) (σ : Equiv.Perm (Fin 3))
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f})
    (hn : 2 ≤ f.length)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ {v : V | v ∈ R (σ 1)})
    (hX2 : attachments G (F \ {fn}) K ⊆ {v : V | v ∈ R (σ 0)}) :
    PrismPathOutcome G a b R K f f₁ fn := by
  classical
  have := Fintype.ofFinite V
  refine prismPathOutcome_of_perm σ ?_
  refine prismPathOutcome_of_two_paths G hG (fun i => a (σ i)) (fun i => b (σ i))
    (fun i => R (σ i)) K F f f₁ fn (formPrism_perm hprism σ) ?_ hFK hf hfF hn
    (fun h => hFloc ((localForPrism_perm σ).mp h)) hX1 hX2
  · rw [hK]; exact (prismVertices_perm R σ).symm

/-! ### Combining local attachments of the two end-deleted paths -/

omit [DecidableEq V] [Fintype V] in
/-- Case analysis on the local types of the attachments of `F \ {f₁}` and `F \ {fn}`. Six of the
twenty-five cases traverse the path in reverse. -/
private theorem step [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F : Set V) (f : List V) (f₁ fn : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f})
    (hn : 2 ≤ f.length) (hFmaj : ∀ w ∈ F, ¬ MajorForPrism G a b w)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hXu : attachments G F K ⊆
      attachments G (F \ {f₁}) K ∪ attachments G (F \ {fn}) K)
    (h1 : LocalForPrism a b (R 0) (R 1) (R 2) (attachments G (F \ {f₁}) K))
    (h2 : LocalForPrism a b (R 0) (R 1) (R 2) (attachments G (F \ {fn}) K)) :
    PrismPathOutcome G a b R K f f₁ fn ∨
      PrismPathOutcome G a b R K f.reverse fn f₁ := by
  classical
  have := Fintype.ofFinite V
  have hfr : IsPathFrom G f.reverse fn f₁ := isPathFrom_reverse hf
  have hfFr : F = {x : V | x ∈ f.reverse} := by
    rw [hfF]; ext x; simp
  have hnr : 2 ≤ f.reverse.length := by simpa using hn
  -- The triangle-and-path helpers return the reversed path, so applying them to `f.reverse`
  -- recovers the outcome for `f`.
  have unrev : PrismPathOutcome G a b R K f.reverse.reverse f₁ fn →
      PrismPathOutcome G a b R K f f₁ fn := fun h => by
    rwa [List.reverse_reverse] at h
  have contra : ∀ S : Set V, attachments G (F \ {f₁}) K ⊆ S →
      attachments G (F \ {fn}) K ⊆ S → LocalForPrism a b (R 0) (R 1) (R 2) S → False :=
    fun S s1 s2 hS => hFloc (local_mono hS (hXu.trans (Set.union_subset s1 s2)))
  rcases h1 with q1 | q1 | q1 | q1 | q1
  · -- X₁ ⊆ V(R 0)
    rcases h2 with q2 | q2 | q2 | q2 | q2
    · exact (contra _ q1 q2 (Or.inl subset_rfl)).elim
    · refine Or.inl (case_endgame G hG a b R K F f f₁ fn (Equiv.swap 0 1) hprism hK hFK hf hfF
        hn hFloc ?_ ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 from by decide]; exact q1
      · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 from by decide]; exact q2
    · refine Or.inl (case_endgame G hG a b R K F f f₁ fn
        (Equiv.swap 0 1 * Equiv.swap 0 2) hprism hK hFK hf hfF hn hFloc ?_ ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 1 = 0 from by decide]
        exact q1
      · rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]
        exact q2
    · exact Or.inl (unrev (case_two_fwd G hG a b R K F f.reverse fn f₁ (Equiv.refl (Fin 3))
        hprism hK hFK hfr hfFr hnr hFmaj hFloc q2 q1))
    · exact Or.inl (unrev (case_two_swap G hG a b R K F f.reverse fn f₁ (Equiv.refl (Fin 3))
        hprism hK hFK hfr hfFr hnr hFmaj hFloc q2 q1))
  · -- X₁ ⊆ V(R 1)
    rcases h2 with q2 | q2 | q2 | q2 | q2
    · exact Or.inl (case_endgame G hG a b R K F f f₁ fn (Equiv.refl (Fin 3)) hprism hK hFK hf
        hfF hn hFloc q1 q2)
    · exact (contra _ q1 q2 (Or.inr (Or.inl subset_rfl))).elim
    · refine Or.inl (case_endgame G hG a b R K F f f₁ fn (Equiv.swap 0 2) hprism hK hFK hf hfF
        hn hFloc ?_ ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from by decide]; exact q1
      · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]; exact q2
    · refine Or.inl (unrev (case_two_fwd G hG a b R K F f.reverse fn f₁ (Equiv.swap 0 1) hprism
        hK hFK hfr hfFr hnr hFmaj hFloc q2 ?_))
      · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 from by decide]; exact q1
    · refine Or.inl (unrev (case_two_swap G hG a b R K F f.reverse fn f₁ (Equiv.swap 0 1) hprism
        hK hFK hfr hfFr hnr hFmaj hFloc q2 ?_))
      · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 from by decide]; exact q1
  · -- X₁ ⊆ V(R 2)
    rcases h2 with q2 | q2 | q2 | q2 | q2
    · refine Or.inl (case_endgame G hG a b R K F f f₁ fn (Equiv.swap 1 2) hprism hK hFK hf hfF
        hn hFloc ?_ ?_)
      · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 from by decide]; exact q1
      · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from by decide]; exact q2
    · refine Or.inl (case_endgame G hG a b R K F f f₁ fn
        (Equiv.swap 0 1 * Equiv.swap 1 2) hprism hK hFK hf hfF hn hFloc ?_ ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1 = 2 from by decide]
        exact q1
      · rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 = 1 from by decide]
        exact q2
    · exact (contra _ q1 q2 (Or.inr (Or.inr (Or.inl subset_rfl)))).elim
    · refine Or.inl (unrev (case_two_fwd G hG a b R K F f.reverse fn f₁ (Equiv.swap 0 2) hprism
        hK hFK hfr hfFr hnr hFmaj hFloc q2 ?_))
      · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]; exact q1
    · refine Or.inl (unrev (case_two_swap G hG a b R K F f.reverse fn f₁ (Equiv.swap 0 2) hprism
        hK hFK hfr hfFr hnr hFmaj hFloc q2 ?_))
      · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]; exact q1
  · -- X₁ ⊆ A
    rcases h2 with q2 | q2 | q2 | q2 | q2
    · exact Or.inr (case_two_fwd G hG a b R K F f f₁ fn (Equiv.refl (Fin 3)) hprism hK hFK hf
        hfF hn hFmaj hFloc q1 q2)
    · refine Or.inr (case_two_fwd G hG a b R K F f f₁ fn (Equiv.swap 0 1) hprism hK hFK hf
        hfF hn hFmaj hFloc q1 ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 from by decide]; exact q2
    · refine Or.inr (case_two_fwd G hG a b R K F f f₁ fn (Equiv.swap 0 2) hprism hK hFK hf
        hfF hn hFmaj hFloc q1 ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]; exact q2
    · exact (contra _ q1 q2 (Or.inr (Or.inr (Or.inr (Or.inl subset_rfl))))).elim
    · exact case_three_fwd G hG a b R K F f f₁ fn hprism hK hFK hf hfF hn hFloc q1 q2
  · -- X₁ ⊆ B
    rcases h2 with q2 | q2 | q2 | q2 | q2
    · exact Or.inr (case_two_swap G hG a b R K F f f₁ fn (Equiv.refl (Fin 3)) hprism hK hFK hf
        hfF hn hFmaj hFloc q1 q2)
    · refine Or.inr (case_two_swap G hG a b R K F f f₁ fn (Equiv.swap 0 1) hprism hK hFK hf
        hfF hn hFmaj hFloc q1 ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 from by decide]; exact q2
    · refine Or.inr (case_two_swap G hG a b R K F f f₁ fn (Equiv.swap 0 2) hprism hK hFK hf
        hfF hn hFmaj hFloc q1 ?_)
      · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]; exact q2
    · exact case_three_swap G hG a b R K F f f₁ fn hprism hK hFK hf hfF hn hFloc q1 q2
    · exact (contra _ q1 q2 (Or.inr (Or.inr (Or.inr (Or.inr subset_rfl))))).elim

/-! ### Main theorem -/

omit [DecidableEq V] [Fintype V] in
/-- Deleting either end of a minimal nonlocal path of length at least 2 leaves local attachments,
and every attachment of the path is an attachment of one of the two subpaths. -/
private theorem local_sdiff_ends_of_minimal (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K F₀ : Set V) (g : List V) (g₁ gn : V)
    (hF₀min : ∀ F₁ : Set V, F₁ ⊆ F₀ → ConnectedSet G F₁ →
      ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F₁ K) → F₁ = F₀)
    (hgpath : IsPathFrom G g g₁ gn) (hgF : F₀ = {x : V | x ∈ g}) (hlen2 : 2 ≤ g.length) :
    LocalForPrism a b (R 0) (R 1) (R 2) (attachments G (F₀ \ {g₁}) K) ∧
    LocalForPrism a b (R 0) (R 1) (R 2) (attachments G (F₀ \ {gn}) K) ∧
    attachments G F₀ K ⊆ attachments G (F₀ \ {g₁}) K ∪ attachments G (F₀ \ {gn}) K := by
  have hg₁gn : g₁ ≠ gn := isPathFrom_ends_ne hgpath (by unfold pathLength; omega)
  have hgnd : g.Nodup := path_nodup hgpath.1
  have hgne : g ≠ [] := hgpath.1.1
  obtain ⟨y, t, hyt⟩ := List.exists_cons_of_ne_nil hgne
  have hy : y = g₁ := by
    have h := hgpath.2.1
    rw [hyt] at h
    simpa using h
  rw [hy] at hyt
  have hg₁notin : g₁ ∉ t := by
    have h := hgnd; rw [hyt] at h; exact (List.nodup_cons.mp h).1
  have hmemt : ∀ x : V, x ∈ t ↔ (x ∈ g ∧ x ≠ g₁) := by
    intro x
    constructor
    · intro hx
      refine ⟨by rw [hyt]; exact List.mem_cons_of_mem _ hx, ?_⟩
      rintro rfl; exact hg₁notin hx
    · rintro ⟨hx, hne⟩
      rw [hyt] at hx
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h hne
      · exact h
  have hdiff1 : F₀ \ {g₁} = {x : V | x ∈ t} := by
    rw [hgF]; ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact (hmemt x).symm
  have hconn1 : ConnectedSet G (F₀ \ {g₁}) := by
    rw [hdiff1]
    refine connectedSet_setOf_mem_of_isPathList ?_
    have hd := isPathList_drop hgpath.1 (k := 1) (by omega)
    rw [hyt] at hd
    simpa using hd
  have hg₁F₀ : g₁ ∈ F₀ := by rw [hgF, hyt]; exact List.mem_cons_self ..
  have hloc1 : LocalForPrism a b (R 0) (R 1) (R 2) (attachments G (F₀ \ {g₁}) K) := by
    by_contra hc
    have heq := hF₀min _ Set.sdiff_subset hconn1 hc
    have hmem : g₁ ∈ F₀ \ {g₁} := by rw [heq]; exact hg₁F₀
    exact hmem.2 rfl
  have hgl : g.getLast hgne = gn := by
    have h := hgpath.2.2
    rw [List.getLast?_eq_some_getLast hgne] at h
    exact Option.some_inj.mp h
  have hmemdl : ∀ x : V, x ∈ g.dropLast ↔ (x ∈ g ∧ x ≠ gn) := by
    intro x
    rw [mem_dropLast_iff hgnd hgne, hgl]
  have hdiff2 : F₀ \ {gn} = {x : V | x ∈ g.dropLast} := by
    rw [hgF]; ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact (hmemdl x).symm
  have hconn2 : ConnectedSet G (F₀ \ {gn}) := by
    rw [hdiff2]
    refine connectedSet_setOf_mem_of_isPathList ?_
    have hd := isPathList_take hgpath.1 (k := g.length - 1) (by omega)
    rwa [← List.dropLast_eq_take] at hd
  have hgnF₀ : gn ∈ F₀ := by
    rw [hgF]; exact mem_of_getLast?_eq_some hgpath.2.2
  have hloc2 : LocalForPrism a b (R 0) (R 1) (R 2) (attachments G (F₀ \ {gn}) K) := by
    by_contra hc
    have heq := hF₀min _ Set.sdiff_subset hconn2 hc
    have hmem : gn ∈ F₀ \ {gn} := by rw [heq]; exact hgnF₀
    exact hmem.2 rfl
  have hXu : attachments G F₀ K ⊆
      attachments G (F₀ \ {g₁}) K ∪ attachments G (F₀ \ {gn}) K := by
    rintro v ⟨hvK, w, hwF, hadj⟩
    by_cases hw : w = g₁
    · refine Or.inr ⟨hvK, w, ⟨hwF, ?_⟩, hadj⟩
      simp only [Set.mem_singleton_iff]
      rw [hw]; exact hg₁gn
    · exact Or.inl ⟨hvK, w, ⟨hwF, by simpa using hw⟩, hadj⟩
  exact ⟨hloc1, hloc2, hXu⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a prism `K`, and let `F` be a connected set off `K` whose attachments are
not local and which has no major vertex. Then there is a path in `F` from `f₁` to `fn` which, after
relabelling the prism, satisfies one of four alternatives. Two of them say that `f₁` sees two
vertices of one triangle and `fn` sees two vertices of a path or of the other triangle, with no
other edges to `K`. This is statement 10.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_prismPathOutcome_of_nonlocal [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hFmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v) :
    ∃ (f : List V) (f₁ fn : V), IsPathFrom G f f₁ fn ∧ (∀ v ∈ f, v ∈ F) ∧ 1 ≤ f.length ∧
      ∃ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (σ : Equiv.Perm (Fin 3)),
        (R' = fun i => R (σ i)) ∧
        (((a' = fun i => a (σ i)) ∧ (b' = fun i => b (σ i))) ∨
          ((a' = fun i => b (σ i)) ∧ (b' = fun i => a (σ i)))) ∧
        ((∃ u u' : V, u ∈ R' 0 ∧ u' ∈ R' 0 ∧ G.Adj u u' ∧ G.Adj f₁ u ∧ G.Adj f₁ u' ∧
            ∃ w w' : V, w ∈ R' 1 ∧ w' ∈ R' 1 ∧ G.Adj w w' ∧ G.Adj fn w ∧ G.Adj fn w' ∧
              (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
                (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) ∧
              Appears G (⊤ : SimpleGraph (Fin 4))) ∨
          (2 ≤ f.length ∧ (∀ i : Fin 3, G.Adj f₁ (a' i)) ∧ (∀ i : Fin 3, G.Adj fn (b' i)) ∧
            (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
              (x = f₁ ∧ ∃ i : Fin 3, k = a' i) ∨ (x = fn ∧ ∃ i : Fin 3, k = b' i))) ∨
          (2 ≤ f.length ∧ G.Adj f₁ (a' 0) ∧ G.Adj f₁ (a' 1) ∧
            G.Adj fn (b' 0) ∧ G.Adj fn (b' 1) ∧
            (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
              (x = f₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨ (x = fn ∧ (k = b' 0 ∨ k = b' 1)))) ∨
          (G.Adj f₁ (a' 0) ∧ G.Adj f₁ (a' 1) ∧ (∃ y ∈ R' 2, y ≠ a' 2 ∧ G.Adj fn y) ∧
            (∀ x ∈ f, ∀ k ∈ K, k ≠ a' 2 → G.Adj x k →
              (x = f₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨ (x = fn ∧ k ∈ R' 2)))) := by
  have := Fintype.ofFinite V
  classical
  -- Pass to a minimal connected subset of `F` with nonlocal attachments.
  obtain ⟨F₀, hF₀F, hF₀conn, hF₀loc, hF₀min⟩ :=
    exists_minimal_nonlocal G a b R K F hFconn hFloc
  have hF₀K : F₀ ⊆ Kᶜ := hF₀F.trans hFK
  have hF₀maj : ∀ w ∈ F₀, ¬ MajorForPrism G a b w := fun w hw => hFmaj w (hF₀F hw)
  -- Pick two nonadjacent attachments whose pair is not local.
  have hXK : attachments G F₀ K ⊆ K := fun v hv => hv.1
  obtain ⟨x₁, hx₁X, x₂, hx₂X, hx12, hnadj, hpairloc⟩ :=
    exists_nonlocal_nonadjacent_pair_of_prism G a b R K (attachments G F₀ K) hprism hK hXK hF₀loc
  obtain ⟨hx₁K, w₁, hw₁F, hadj₁⟩ := hx₁X
  obtain ⟨hx₂K, w₂, hw₂F, hadj₂⟩ := hx₂X
  have hx₁F : x₁ ∉ F₀ := fun hc => (hF₀K hc) hx₁K
  have hx₂F : x₂ ∉ F₀ := fun hc => (hF₀K hc) hx₂K
  -- Extract a path between `x₁` and `x₂` whose interior equals `F₀`.
  obtain ⟨p, hp, hp3, hpint, hpconn, ⟨d₁, hd₁, hxd₁⟩, ⟨d₂, hd₂, hxd₂⟩⟩ :=
    exists_path_interior_attached hF₀conn hx12 hnadj
      ⟨w₁, hw₁F, hadj₁⟩ ⟨w₂, hw₂F, hadj₂⟩
  have hInl : ¬ LocalForPrism a b (R 0) (R 1) (R 2)
      (attachments G {z : V | z ∈ interior p} K) := by
    intro hloc
    refine hpairloc (local_mono hloc ?_)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨hx₁K, d₁, hd₁, hxd₁⟩
    · exact ⟨hx₂K, d₂, hd₂, hxd₂⟩
  have hIeq : {z : V | z ∈ interior p} = F₀ :=
    hF₀min _ (fun z hz => hpint z hz) hpconn hInl
  obtain ⟨g, g₁, gn, hgpath, hgI⟩ :
      ∃ (g : List V) (g₁ gn : V), IsPathFrom G g g₁ gn ∧ g = interior p :=
    ⟨interior p, _, _, isPathFrom_interior hp.1 hp3, rfl⟩
  have hgF : F₀ = {x : V | x ∈ g} := by rw [hgI]; exact hIeq.symm
  have hglen : 1 ≤ g.length := by
    rw [hgI, length_interior]; omega
  have hgmemF : ∀ v ∈ g, v ∈ F := fun v hv => hF₀F (by rw [hgF]; exact hv)
  rcases (show g.length = 1 ∨ 2 ≤ g.length by omega) with hlen1 | hlen2
  · -- Case where `F₀` has a single vertex.
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen1
    have hFsingle : F₀ = {y} := by
      rw [hgF, hy]; ext z; simp
    have hyF₀ : y ∈ F₀ := by rw [hFsingle]; rfl
    have hconcl :=
      prismPathOutcome_of_single_vertex G hG a b R K F₀ y hprism hK hF₀K hF₀loc hF₀maj hFsingle
    refine ⟨[y], y, y, ⟨isPathList_singleton G y, by simp, by simp⟩, ?_, by simp,
      hconcl⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact hF₀F hyF₀
  · -- Case where `F₀` is a path of at least two vertices.
    obtain ⟨hloc1, hloc2, hXu⟩ :=
      local_sdiff_ends_of_minimal G a b R K F₀ g g₁ gn hF₀min hgpath hgF hlen2
    rcases step G hG a b R K F₀ g g₁ gn hprism hK hF₀K hgpath hgF hlen2 hF₀maj hF₀loc hXu
      hloc1 hloc2 with hc | hc
    · exact ⟨g, g₁, gn, hgpath, hgmemF, hglen, hc⟩
    · refine ⟨g.reverse, gn, g₁, isPathFrom_reverse hgpath, ?_, ?_, hc⟩
      · intro v hv; exact hgmemF v (List.mem_reverse.mp hv)
      · rw [List.length_reverse]; exact hglen

end PaperLib.PerfectGraph
