/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.MajorVertex.OptimalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Neighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.MajorVertex.ComponentSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.MajorVertex.ComponentsSplit
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Loose
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The balanced skew partition from an optimal choice

After an optimal choice in which both ends of the first path are `Y`-complete, the components
outside the prism and the cutset split into two sides. The resulting skew partition is loose,
because one of the other vertices of the first triangle is `Y`-complete. A loose skew partition
gives a balanced skew partition.

## Main results

* `balancedSkewPartition_of_optimal_choice`: an optimal choice gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Removing the cutset `Z` from the prism `K` leaves the interior `S` of the first rung and the
other two rungs `T`, which are disjoint, avoid `Z`, and are anticomplete to each other. -/
private lemma prism_diff_cutset_split [Finite V] (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V)
    (Y X₀ : Set V) (hprism : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hX₀disj : ∀ x ∈ X₀, x ∉ ({z : V | z ∈ R 0} ∪ {z : V | z ∈ R 1} ∪ {z : V | z ∈ R 2})) :
    let K : Set V := {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2}
    let Z : Set V := (X₀ ∪ {a 0, b 0}) ∪ Y
    let S : Set V := {x : V | x ∈ interior (R 0)}
    let T : Set V := {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2}
    K \ Z = S ∪ T ∧ (∀ x ∈ S, x ∉ Z) ∧ (∀ x ∈ T, x ∉ Z) ∧
      Disjoint S T ∧ G.IsAntiCompleteBetween S T := by
  intro K Z S T
  have hform := hprism.1
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := fun i ↦ formPrism_path hform i
  have hRmemK : ∀ i : Fin 3, ∀ x ∈ R i, x ∈ K := by
    intro i x hx
    fin_cases i
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy ↦ major_not_mem_evenPrism G a b R hprism y (hYmajor y hy)
  have hSsubK : S ⊆ K := fun x hx ↦ hRmemK 0 x (interior_subset hx)
  have hTsubK : T ⊆ K := by
    rintro x (hx | hx)
    · exact hRmemK 1 x hx
    · exact hRmemK 2 x hx
  have hSZ : ∀ x ∈ S, x ∉ Z := by
    intro x hxS
    obtain ⟨_, hxa, hxb⟩ := (mem_interior_iff_of_pathFrom (hpath 0)).1 hxS
    rintro ((hxX₀ | hxX₁) | hxY)
    · exact hX₀disj x hxX₀ (hSsubK hxS)
    · rcases hxX₁ with h | h
      · exact hxa h
      · exact hxb h
    · exact hYK x hxY (hSsubK hxS)
  have hTZ : ∀ x ∈ T, x ∉ Z := by
    intro x hxT
    rintro ((hxX₀ | hxX₁) | hxY)
    · exact hX₀disj x hxX₀ (hTsubK hxT)
    · have hxR₀ : x ∈ R 0 := by
        rcases hxX₁ with h | h
        · exact h ▸ mem_of_head?_eq_some (hpath 0).2.1
        · exact h ▸ mem_of_getLast?_eq_some (hpath 0).2.2
      rcases hxT with hxR₁ | hxR₂
      · exact formPrism_disjoint hform (i := 1) (j := 0) (by decide) x hxR₁ hxR₀
      · exact formPrism_disjoint hform (i := 2) (j := 0) (by decide) x hxR₂ hxR₀
    · exact hYK x hxY (hTsubK hxT)
  have hKZ : K \ Z = S ∪ T := by
    ext x
    constructor
    · rintro ⟨hxK, hxZ⟩
      rcases hxK with (hxR₀ | hxR₁) | hxR₂
      · have hxa : x ≠ a 0 := fun h ↦ hxZ (Or.inl (Or.inr (Or.inl h)))
        have hxb : x ≠ b 0 := fun h ↦ hxZ (Or.inl (Or.inr (Or.inr h)))
        exact Or.inl ((mem_interior_iff_of_pathFrom (hpath 0)).2 ⟨hxR₀, hxa, hxb⟩)
      · exact Or.inr (Or.inl hxR₁)
      · exact Or.inr (Or.inr hxR₂)
    · rintro (hxS | hxT)
      · exact ⟨hSsubK hxS, hSZ x hxS⟩
      · exact ⟨hTsubK hxT, hTZ x hxT⟩
  have hSTdisj : Disjoint S T := by
    refine Set.disjoint_left.2 ?_
    intro x hxS hxT
    have hxR₀ := interior_subset hxS
    rcases hxT with hxR₁ | hxR₂
    · exact formPrism_disjoint hform (i := 0) (j := 1) (by decide) x hxR₀ hxR₁
    · exact formPrism_disjoint hform (i := 0) (j := 2) (by decide) x hxR₀ hxR₂
  have hSTanti : G.IsAntiCompleteBetween S T := by
    intro x hxS y hyT hxy
    obtain ⟨hxR₀, hxa, hxb⟩ := (mem_interior_iff_of_pathFrom (hpath 0)).1 hxS
    rcases hyT with hyR₁ | hyR₂
    · rcases (formPrism_cross hform (i := 0) (j := 1) (by decide) x hxR₀ y hyR₁).mp hxy with
          ⟨h, _⟩ | ⟨h, _⟩
      · exact hxa h
      · exact hxb h
    · rcases (formPrism_cross hform (i := 0) (j := 2) (by decide) x hxR₀ y hyR₂).mp hxy with
          ⟨h, _⟩ | ⟨h, _⟩
      · exact hxa h
      · exact hxb h
  exact ⟨hKZ, hSZ, hTZ, hSTdisj, hSTanti⟩

omit [DecidableEq V] [Fintype V] in
/-- The first rung of an even prism has nonempty interior. -/
private lemma interior_nonempty_of_isEvenPrism (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (hprism : IsEvenPrism G a b (R 0) (R 1) (R 2)) :
    ({x : V | x ∈ interior (R 0)} : Set V).Nonempty := by
  have hform := hprism.1
  have hlist := formPrism_two_le_length hform 0
  have hpos : 1 ≤ pathLength (R 0) := by simp only [pathLength]; omega
  obtain ⟨m, hm⟩ := hprism.2.1
  have hlen₀ : 2 ≤ pathLength (R 0) := by omega
  have hlenList₀ : 3 ≤ (R 0).length := by simp only [pathLength] at hlen₀; omega
  exact ⟨(R 0)[1]'(by omega),
    getElem_mem_interior (formPrism_path hform 0).1 (k := 1) (by omega) (by omega) (by omega)⟩

omit [DecidableEq V] [Fintype V] in
/-- If every vertex in a nonempty set `P` is complete to a nonempty anticonnected set `Y`, then
`P ∪ Y` is not anticonnected and `Y` is an anticomponent of `P ∪ Y`. -/
private lemma not_anticonnected_and_isAnticomponent_of_complete [Finite V] (G : SimpleGraph V)
    (P Y : Set V)
    (hPne : P.Nonempty) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hPcomplete : ∀ x ∈ P, VertexComplete G x Y) :
    ¬ ConnectedSet Gᶜ (P ∪ Y) ∧ IsAnticomponent G (P ∪ Y) Y := by
  have hPYdisj : Disjoint P Y := by
    refine Set.disjoint_left.2 ?_
    intro x hxP hxY
    exact G.irrefl (hPcomplete x hxP x hxY)
  have hPYanti : Gᶜ.IsAntiCompleteBetween P Y := by
    intro x hxP y hyY hxy
    exact ((SimpleGraph.compl_adj G x y).mp hxy).2 (hPcomplete x hxP y hyY)
  have hnot : ¬ ConnectedSet Gᶜ (P ∪ Y) :=
    not_connectedSet_of_anticomplete_split rfl hPne hYne hPYdisj hPYanti
  have hYcomp : IsAnticomponent G (P ∪ Y) Y := by
    refine ⟨Set.subset_union_right, hYanti, ?_⟩
    intro D hYD hDZ hDanti
    obtain ⟨y, hyY⟩ := hYne
    have hDsub : D ⊆ Y ∪ P := by
      intro x hxD
      rcases hDZ hxD with hxP | hxY
      · exact Or.inr hxP
      · exact Or.inl hxY
    have hYPanti : Gᶜ.IsAntiCompleteBetween Y P := fun u hu v hv huv ↦ hPYanti hv hu huv.symm
    exact Set.Subset.antisymm
      (connectedSet_subset_of_anticomplete hYPanti hDanti hDsub (hYD hyY) hyY) hYD
  exact ⟨hnot, hYcomp⟩

omit [DecidableEq V] [Fintype V] in
/-- A set that saturates a prism contains either `a 1` or `a 2`, hence intersects the union of the
second and third rungs. -/
private lemma exists_mem_other_rungs_of_saturates [Finite V] (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (X : Set V) (hform : FormPrism G a b (R 0) (R 1) (R 2))
    (hsat : SaturatesPrism a b X) :
    ∃ x : V, x ∈ X ∧ x ∈ ({z : V | z ∈ R 1} ∪ {z : V | z ∈ R 2}) := by
  by_contra hnone
  push Not at hnone
  have ha₁not : a 1 ∉ X := fun h ↦
    hnone (a 1) h (Or.inl (mem_of_head?_eq_some (formPrism_path hform 1).2.1))
  have ha₂not : a 2 ∉ X := fun h ↦
    hnone (a 2) h (Or.inr (mem_of_head?_eq_some (formPrism_path hform 2).2.1))
  have hsub : ({a 0, a 1, a 2} : Set V) ∩ X ⊆ {a 0} := by
    rintro x ⟨hx, hxX⟩
    rcases hx with h | h | h
    · exact h
    · exact False.elim (ha₁not (h ▸ hxX))
    · exact False.elim (ha₂not (h ▸ hxX))
  have hle : (({a 0, a 1, a 2} : Set V) ∩ X).ncard ≤ 1 := by
    calc
      _ ≤ ({a 0} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
  exact (by omega : ¬ (2 ≤ (({a 0, a 1, a 2} : Set V) ∩ X).ncard)) hsat.1

omit [DecidableEq V] [Fintype V] in
/-- Suppose there is no nondegenerate appearance of `K₄` in `G`. Let the even prism and the
anticonnected set `Y` of major vertices be an optimal choice, with `Y` maximal and the `Y`-complete
vertices saturating the prism. If `a 0` and `b 0` are both `Y`-complete, then `G` admits a balanced
skew partition. -/
theorem balancedSkewPartition_of_optimal_choice [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (Y : Set V)
    (hprism : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hYmax : ∀ Z : Set V, Y ⊆ Z → AnticonnectedSet G Z →
      (∀ z ∈ Z, MajorForPrism G a b z) → Z = Y)
    (hmin : ∀ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (Y' : Set V),
      EvenPrismMajorChoice G a' b' R' Y' →
        triangleCompleteCount G a b Y ≤ triangleCompleteCount G a' b' Y')
    (hsat : SaturatesPrism a b {x : V | VertexComplete G x Y})
    (ha₀complete : VertexComplete G (a 0) Y)
    (hb₀complete : VertexComplete G (b 0) Y) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  let K : Set V := {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2}
  let X : Set V := {x : V | VertexComplete G x Y}
  let X₀ : Set V := X \ K
  let X₁ : Set V := {a 0, b 0}
  let Z : Set V := (X₀ ∪ X₁) ∪ Y
  let S : Set V := {x : V | x ∈ interior (R 0)}
  let T : Set V := {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2}
  obtain ⟨hKZ, hSZ, hTZ, hSTdisj, hSTanti⟩ :=
    prism_diff_cutset_split G a b R Y X₀ hprism hYmajor (fun _ hx ↦ hx.2)
  have hno : ∀ C : Set V, IsComponent G (K ∪ Z)ᶜ C →
      (∃ s ∈ S, ∃ c ∈ C, G.Adj s c) →
      (∃ t ∈ T, ∃ c ∈ C, G.Adj t c) → False :=
    fun C hC hleft hright ↦ no_component_attaches_both
      G hG hK4 a b R Y K hprism rfl hYne hYanti hYmajor hYmax hmin
      ha₀complete hb₀complete C hC hleft hright
  obtain ⟨L, M, hLM, hLMdisj, hLManti, hSL, hTM⟩ :=
    exists_anticomplete_split_of_components G K Z S T hKZ hSZ hTZ hSTdisj hSTanti hno
  have hLne : L.Nonempty := (interior_nonempty_of_isEvenPrism G a b R hprism).mono hSL
  have hMne : M.Nonempty :=
    ⟨a 1, hTM (Or.inl (mem_of_head?_eq_some (formPrism_path hprism.1 1).2.1))⟩
  have hPcomplete : ∀ x ∈ X₀ ∪ X₁, VertexComplete G x Y := by
    rintro x (hx₀ | hx₁)
    · exact hx₀.1
    · rcases hx₁ with rfl | rfl
      · exact ha₀complete
      · exact hb₀complete
  obtain ⟨hZnot, hYcomponent⟩ := not_anticonnected_and_isAnticomponent_of_complete G
    (X₀ ∪ X₁) Y ⟨a 0, Or.inr (Or.inl rfl)⟩ hYne hYanti hPcomplete
  have hskew : IsSkewPartition G (L ∪ M) Z :=
    ⟨hLM ▸ Set.compl_union_self Z, hLM ▸ disjoint_compl_left,
      not_connectedSet_of_anticomplete_split rfl hLne hMne hLMdisj hLManti, hZnot⟩
  obtain ⟨x, hxX, hxT⟩ := exists_mem_other_rungs_of_saturates G a b R X hprism.1 hsat
  have hloose : IsLooseSkewPartition G (L ∪ M) Z :=
    ⟨hskew, Or.inr ⟨x, Or.inr (hTM hxT), Y, hYcomponent, hxX⟩⟩
  exact balancedSkewPartition_of_loose G hG ⟨L ∪ M, Z, hloose⟩

end PaperLib.PerfectGraph
