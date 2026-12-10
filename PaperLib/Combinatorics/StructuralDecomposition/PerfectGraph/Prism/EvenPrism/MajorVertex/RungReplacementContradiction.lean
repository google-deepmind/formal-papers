/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.MajorVertex.OptimalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.RungReplacementTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.RungParity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A rung replacement that lowers the count

A path from the interior attachment theorem, followed by the old first path, gives a new first path.
The rung replacement theorem keeps every member of `Y` major. The new triangle has the vertex `f₁`,
which is not `Y`-complete, in place of the `Y`-complete vertex `a 0`. This lowers the number of
`Y`-complete triangle vertices and contradicts the optimal choice.

## Main results

* `replacement_contradiction_left`: the rung replacement contradicts optimality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Cross-edges between a replacement first rung `R'` (contained in `f ∪ (R 0).tail`) and another
rung `R j` (`j ≠ 0`) join only `f₁` to `a j` and `b 0` to `b j`. -/
private lemma replacement_rung_cross_edges (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K : Set V)
    (hform : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (f R' : List V) (f₁ fₙ : V) (hf : IsPathFrom G f f₁ fₙ)
    (hfK : ∀ x ∈ f, x ∉ K)
    (hother : ∀ x ∈ f, ∀ k ∈ K, k ≠ a 0 → G.Adj x k →
      (x = f₁ ∧ (k = a 1 ∨ k = a 2)) ∨ (x = fₙ ∧ k ∈ R 0))
    (hR'sub : ∀ x ∈ R', x ∈ f ∨ x ∈ (R 0).tail)
    {j : Fin 3} (hj0 : j ≠ 0) (hf₁aj : G.Adj f₁ (a j)) :
    ∀ u ∈ R', ∀ v ∈ R j,
      (G.Adj u v ↔ (u = f₁ ∧ v = a j) ∨ (u = b 0 ∧ v = b j)) := by
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := fun i ↦ formPrism_path hform i
  have hRmemK : ∀ i : Fin 3, ∀ x ∈ R i, x ∈ K := by
    intro i x hx
    rw [hK]
    fin_cases i
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hf₁mem : f₁ ∈ f := mem_of_head?_eq_some hf.2.1
  intro u hu v hv
  have hvK : v ∈ K := hRmemK j v hv
  have hva₀ : v ≠ a 0 := fun hva ↦
    formPrism_disjoint hform hj0.symm v (hva ▸ mem_of_head?_eq_some (hpath 0).2.1) hv
  rcases hR'sub u hu with huF | huTail
  · constructor
    · intro huv
      rcases hother u huF v hvK hva₀ huv with ⟨huf, hva⟩ | ⟨_, hvR₀⟩
      · have hvaj : v = a j := by
          rcases hva with hva₁ | hva₂
          · fin_cases j
            · exact False.elim (hj0 rfl)
            · exact hva₁
            · exact False.elim (formPrism_disjoint hform (i := 1) (j := 2) (by decide)
                v (hva₁ ▸ mem_of_head?_eq_some (hpath 1).2.1) hv)
          · fin_cases j
            · exact False.elim (hj0 rfl)
            · exact False.elim (formPrism_disjoint hform (i := 2) (j := 1) (by decide)
                v (hva₂ ▸ mem_of_head?_eq_some (hpath 2).2.1) hv)
            · exact hva₂
        exact Or.inl ⟨huf, hvaj⟩
      · exact False.elim (formPrism_disjoint hform hj0.symm v hvR₀ hv)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hf₁aj
      · exact hform.2.1 0 j hj0.symm
  · obtain ⟨huR₀, hua₀⟩ := (mem_tail_iff_of_pathFrom (hpath 0)).1 huTail
    constructor
    · intro huv
      rcases (formPrism_cross hform hj0.symm u huR₀ v hv).mp huv with ⟨h, _⟩ | h
      · exact False.elim (hua₀ h)
      · exact Or.inr h
    · rintro (⟨huf, _⟩ | ⟨hub, hvbj⟩)
      · exact False.elim (hfK f₁ hf₁mem (huf.symm ▸ hRmemK 0 u huR₀))
      · exact (formPrism_cross hform hj0.symm u huR₀ v hv).mpr (Or.inr ⟨hub, hvbj⟩)

omit [DecidableEq V] [Fintype V] in
/-- Combining `f` with the tail of `R 0` yields a new first rung `R'` from `f₁` to `b 0` that forms
a prism with `R 1` and `R 2`. -/
private lemma exists_replacement_rung_formPrism [Finite V] (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K : Set V)
    (hform : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (f : List V) (f₁ fₙ : V) (hf : IsPathFrom G f f₁ fₙ) (hfK : ∀ x ∈ f, x ∉ K)
    (hf₁a₁ : G.Adj f₁ (a 1)) (hf₁a₂ : G.Adj f₁ (a 2))
    (hy : ∃ y ∈ R 0, y ≠ a 0 ∧ G.Adj fₙ y)
    (hother : ∀ x ∈ f, ∀ k ∈ K, k ≠ a 0 → G.Adj x k →
      (x = f₁ ∧ (k = a 1 ∨ k = a 2)) ∨ (x = fₙ ∧ k ∈ R 0)) :
    ∃ R' : List V, IsPathFrom G R' f₁ (b 0) ∧ FormPrism G ![f₁, a 1, a 2] b R' (R 1) (R 2) := by
  have := Fintype.ofFinite V
  classical
  have hform0 := hform
  obtain ⟨ha_adj, hb_adj, hab_ne, hP0, hP1, hP2, _, _, hcross12⟩ := hform
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := fun i ↦ formPrism_path hform0 i
  have hRmemK : ∀ i : Fin 3, ∀ x ∈ R i, x ∈ K := by
    intro i x hx
    rw [hK]
    fin_cases i
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hf₁mem : f₁ ∈ f := mem_of_head?_eq_some hf.2.1
  have hfₙmem : fₙ ∈ f := mem_of_getLast?_eq_some hf.2.2
  obtain ⟨y, hyR, hya₀, hfₙy⟩ := hy
  have hyTail : y ∈ (R 0).tail := (mem_tail_iff_of_pathFrom hP0).2 ⟨hyR, hya₀⟩
  have hb₀Tail : b 0 ∈ (R 0).tail :=
    (mem_tail_iff_of_pathFrom hP0).2 ⟨mem_of_getLast?_eq_some hP0.2.2, (hab_ne 0 0).symm⟩
  have hunionconn : ConnectedSet G ({x : V | x ∈ f} ∪ {x : V | x ∈ (R 0).tail}) :=
    connectedSet_union (connectedSet_setOf_mem_of_isPathList hf.1)
      (connectedSet_setOf_mem_of_isPathList
        (isPathList_tail hP0.1 (formPrism_two_le_length hform0 0)))
      (Or.inr ⟨fₙ, hfₙmem, y, hyTail, hfₙy⟩)
  obtain ⟨R', hR', hR'sub⟩ :=
    exists_isPathFrom_of_connected hunionconn (Or.inl hf₁mem) (Or.inr hb₀Tail)
  have hf₁neB : ∀ j : Fin 3, f₁ ≠ b j := fun j h ↦
    hfK f₁ hf₁mem (h ▸ hRmemK j (b j) (mem_of_getLast?_eq_some (hpath j).2.2))
  have hbVec : ![b 0, b 1, b 2] = b := by
    funext i
    fin_cases i <;> rfl
  refine ⟨R', hR', ?_⟩
  rw [← hbVec]
  exact formPrism_of_data hf₁a₁ hf₁a₂ (ha_adj 1 2 (by decide))
    (hb_adj 0 1 (by decide)) (hb_adj 0 2 (by decide)) (hb_adj 1 2 (by decide))
    (hf₁neB 0) (hf₁neB 1) (hf₁neB 2)
    (hab_ne 1 0) (hab_ne 1 1) (hab_ne 1 2) (hab_ne 2 0) (hab_ne 2 1) (hab_ne 2 2)
    hR' hP1 hP2
    (replacement_rung_cross_edges G a b R K hform0 hK f R' f₁ fₙ hf hfK hother hR'sub
      (by decide) hf₁a₁)
    (replacement_rung_cross_edges G a b R K hform0 hK f R' f₁ fₙ hf hfK hother hR'sub
      (by decide) hf₁a₂)
    hcross12

omit [DecidableEq V] [Fintype V] in
/-- Let the prism and `Y` be an optimal choice with `a 0` complete to `Y`. A path `f` off the prism
whose first vertex is not `Y`-complete and sees `a 1, a 2`, whose last vertex sees a vertex of the
first path other than `a 0`, and with no other edges to the prism except to the first path, leads to
a contradiction. -/
theorem replacement_contradiction_left [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (Y K : Set V)
    (hprism : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hmin : ∀ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (Y' : Set V),
      EvenPrismMajorChoice G a' b' R' Y' →
        triangleCompleteCount G a b Y ≤ triangleCompleteCount G a' b' Y')
    (ha₀complete : VertexComplete G (a 0) Y)
    (f : List V) (f₁ fₙ : V) (hf : IsPathFrom G f f₁ fₙ)
    (hfK : ∀ x ∈ f, x ∉ K) (hf₁not : ¬ VertexComplete G f₁ Y)
    (hf₁a₁ : G.Adj f₁ (a 1)) (hf₁a₂ : G.Adj f₁ (a 2))
    (hy : ∃ y ∈ R 0, y ≠ a 0 ∧ G.Adj fₙ y)
    (hother : ∀ x ∈ f, ∀ k ∈ K, k ≠ a 0 → G.Adj x k →
      (x = f₁ ∧ (k = a 1 ∨ k = a 2)) ∨ (x = fₙ ∧ k ∈ R 0)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hform, heven0, heven1, heven2⟩ := hprism
  obtain ⟨R', hR', hnewForm⟩ := exists_replacement_rung_formPrism
    G a b R K hform hK f f₁ fₙ hf hfK hf₁a₁ hf₁a₂ hy hother
  have hnewEven₀ : Even (pathLength R') :=
    (formPrism_rungs_same_parity G hG ![f₁, a 1, a 2] b R' (R 1) (R 2) hnewForm).1.mpr heven1
  have hnewPrism : IsEvenPrism G ![f₁, a 1, a 2] b R' (R 1) (R 2) :=
    ⟨hnewForm, hnewEven₀, heven1, heven2⟩
  have hlen : ∀ i : Fin 3, 2 ≤ pathLength (R i) := by
    intro i
    have hlist := formPrism_two_le_length hform i
    have hpos : 1 ≤ pathLength (R i) := by simp only [pathLength]; omega
    have hev : Even (pathLength (R i)) := by
      fin_cases i
      exacts [heven0, heven1, heven2]
    obtain ⟨m, hm⟩ := hev
    omega
  have hnewMajor : ∀ y ∈ Y, MajorForPrism G ![f₁, a 1, a 2] b y := fun z hz ↦
    ⟨two_le_neighbours_of_rung_replacement G hG a b (R 0) (R 1) (R 2)
      hform heven1 heven2 (hlen 1) (hlen 2) f₁ R' hnewForm z (hYmajor z hz),
      (hYmajor z hz).2⟩
  have hle := hmin ![f₁, a 1, a 2] b ![R', R 1, R 2] Y ⟨hnewPrism, hYne, hYanti, hnewMajor⟩
  have haVec : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  have hdrop := triangleCompleteCount_replace_left G (a 0) (a 1) (a 2) f₁ b Y
    ha₀complete hf₁not (hform.1 0 1 (by decide)).ne (hform.1 0 2 (by decide)).ne
  rw [haVec] at hdrop
  omega

end PaperLib.PerfectGraph
