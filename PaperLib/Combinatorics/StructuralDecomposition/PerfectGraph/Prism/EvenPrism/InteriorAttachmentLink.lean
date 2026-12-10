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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.InteriorAttachmentUnique
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.PrismTriangleLink
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex seeing two triangle vertices and another path

Let `F` be a minimal connected set attaching to the interior of the first path of a prism and to
another path. A vertex of `F` that sees two vertices of one triangle and a vertex of a different
path, and nothing else outside that path, can be linked onto the triangle. This contradicts the
triangle linking lemma. The proof treats one orientation and then uses symmetry.

## Main results

* `false_of_triangle_pair_and_other_path`: the configuration is impossible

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

/-! ### Oriented case with exceptional path `R 1`

We first prove the oriented case with `c = a`, `d = b`, and exceptional path `R 1`. The three
linking sectors are a path in `(F \ {v}) ∪ (R 0).tail`, `(R 1).tail`, and `R 2`. Only the third
sector retains its `a`-end, so the prism cross-edge condition leaves only the three edges of the
`b`-triangle. Uniqueness of the attachment to `R 1 ∪ R 2` makes `F \ {v}` anticomplete to the other
two sectors. -/

omit [DecidableEq V] [Fintype V] in
/-- Construct a path in `F ∪ (R 0).tail` from `v` to `b 0` and record the properties of its tail. -/
private theorem exists_sector_path_of_oriented {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} {K F : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {z : V | z ∈ R 0} ∪ {z : V | z ∈ R 1} ∪ {z : V | z ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    {x₁ : V} (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    {v : V} (hv : v ∈ F) :
    ∃ q : List V, IsPathList G q.tail ∧ q.tail.getLast? = some (b 0) ∧
      (∀ z ∈ q.tail, z ∈ (F \ {v}) ∪ {z : V | z ∈ (R 0).tail}) ∧
      ∃ z ∈ q.tail, G.Adj v z := by
  obtain ⟨-, -, hab, -, -, -, -, -, -⟩ := id hprism
  have hp0 : IsPathFrom G (R 0) (a 0) (b 0) := formPrism_path hprism 0
  have hlen0 : 2 ≤ (R 0).length := formPrism_two_le_length hprism 0
  have htail0 : ∀ {z : V}, z ∈ (R 0).tail ↔ z ∈ R 0 ∧ z ≠ a 0 :=
    fun {_} => mem_tail_iff_of_pathFrom hp0
  have hx₁tail : x₁ ∈ (R 0).tail := by
    have h := (mem_interior_iff_of_pathFrom hp0).mp hx₁R
    exact htail0.2 ⟨h.1, h.2.1⟩
  have hb0tail : b 0 ∈ (R 0).tail :=
    htail0.2 ⟨mem_of_getLast?_eq_some hp0.2.2, (hab 0 0).symm⟩
  have htail0conn : ConnectedSet G {z : V | z ∈ (R 0).tail} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_tail hp0.1 hlen0)
  have hSconn : ConnectedSet G (F ∪ {z : V | z ∈ (R 0).tail}) := by
    apply connectedSet_union hFconn htail0conn
    right
    obtain ⟨f, hf, hxf⟩ := hx₁.2
    exact ⟨f, hf, x₁, hx₁tail, hxf.symm⟩
  have hvneB0 : v ≠ b 0 := fun heq =>
    hFK hv (heq ▸ (by rw [hK]; exact Or.inl (Or.inl (mem_of_getLast?_eq_some hp0.2.2))))
  obtain ⟨q, hq, hqS⟩ :=
    exists_isPathFrom_of_connected hSconn (Or.inl hv) (Or.inr hb0tail)
  have hqlen : 2 ≤ q.length := two_le_length_of_ends_ne hq hvneB0
  refine ⟨q, isPathList_tail hq.1 hqlen, ?_, ?_, ?_⟩
  · rw [← List.drop_one, List.getLast?_drop, ite_eq_right (by omega)]
    exact hq.2.2
  · intro z hz
    obtain ⟨hzq, hzv⟩ := (mem_tail_iff_of_pathFrom hq).mp hz
    rcases hqS z hzq with hzF | hzR
    · exact Or.inl ⟨hzF, by simpa using hzv⟩
    · exact Or.inr hzR
  · have h1 : 1 < q.length := by omega
    have h0 : 0 < q.length := by omega
    let z := q[1]'h1
    have hzv : z ≠ v := by
      rw [← getElem_zero_of_head? hq.2.1 h0]
      exact path_ne_of_ne_index hq.1 h1 h0 (by omega)
    refine ⟨z, (mem_tail_iff_of_pathFrom hq).2 ⟨List.getElem_mem h1, hzv⟩, ?_⟩
    have hadj := path_adj_succ hq.1 (show 0 + 1 < q.length by omega)
    rwa [getElem_zero_of_head? hq.2.1 h0] at hadj

omit [DecidableEq V] [Fintype V] in
/-- The three sectors `(F \ {v}) ∪ (R 0).tail`, `(R 1).tail`, and `R 2` are pairwise disjoint and
have only the `b`-triangle edges between them. -/
private theorem oriented_sectors_disjoint_and_cross {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} {K F : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {z : V | z ∈ R 0} ∪ {z : V | z ∈ R 1} ∪ {z : V | z ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    {x₁ : V} (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hFmin : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F)
    {v y : V} (hv : v ∈ F) (hy : y ∈ R 1) (hvy : G.Adj v y) :
    let S : Fin 3 → Set V :=
      ![(F \ {v}) ∪ {z : V | z ∈ (R 0).tail}, {z : V | z ∈ (R 1).tail}, {z : V | z ∈ R 2}]
    (∀ t u : Fin 3, t ≠ u → ∀ z ∈ S t, z ∉ S u) ∧
      (∀ t u : Fin 3, t ≠ u → ∀ x ∈ S t, ∀ z ∈ S u, G.Adj x z → x = b t ∧ z = b u) := by
  let hp : ∀ t : Fin 3, IsPathFrom G (R t) (a t) (b t) := fun t => formPrism_path hprism t
  have htailMem : ∀ t : Fin 3, ∀ {z : V}, z ∈ (R t).tail ↔ z ∈ R t ∧ z ≠ a t :=
    fun t {_} => mem_tail_iff_of_pathFrom (hp t)
  have hFnotR : ∀ z ∈ F, ∀ t : Fin 3, z ∉ R t := fun z hz t hzt => by
    refine hFK hz ?_
    rw [hK]
    fin_cases t
    · exact Or.inl (Or.inl hzt)
    · exact Or.inl (Or.inr hzt)
    · exact Or.inr hzt
  have huniq := eq_of_adj_other_paths_of_minimal G a b R K F hprism hK hFK hFconn
    x₁ hx₁ hx₁R hFmin
  let S0 : Set V := (F \ {v}) ∪ {z : V | z ∈ (R 0).tail}
  let S1 : Set V := {z : V | z ∈ (R 1).tail}
  let S2 : Set V := {z : V | z ∈ R 2}
  have hdisj01 : ∀ z ∈ S0, z ∉ S1 := by
    intro z hz0 hz1
    have hz1R : z ∈ R 1 := (htailMem 1).mp hz1 |>.1
    rcases hz0 with hzF | hzR0
    · exact hFnotR z hzF.1 1 hz1R
    · exact formPrism_disjoint hprism (i := 0) (j := 1) (by decide) z
        ((htailMem 0).mp hzR0 |>.1) hz1R
  have hdisj02 : ∀ z ∈ S0, z ∉ S2 := by
    intro z hz0 hz2
    rcases hz0 with hzF | hzR0
    · exact hFnotR z hzF.1 2 hz2
    · exact formPrism_disjoint hprism (i := 0) (j := 2) (by decide) z
        ((htailMem 0).mp hzR0 |>.1) hz2
  have hdisj12 : ∀ z ∈ S1, z ∉ S2 := fun z hz1 hz2 =>
    formPrism_disjoint hprism (i := 1) (j := 2) (by decide) z ((htailMem 1).mp hz1 |>.1) hz2
  have hcross01 : ∀ x ∈ S0, ∀ z ∈ S1, G.Adj x z → x = b 0 ∧ z = b 1 := by
    intro x hx z hz hxz
    have hzR : z ∈ R 1 := (htailMem 1).mp hz |>.1
    rcases hx with hxF | hxR
    · have hxv : x = v := huniq x hxF.1 v hv ⟨z, Or.inl hzR, hxz⟩ ⟨y, Or.inl hy, hvy⟩
      exact False.elim (hxF.2 (by simp [hxv]))
    · rcases (formPrism_cross hprism (i := 0) (j := 1) (by decide)
          x ((htailMem 0).mp hxR |>.1) z hzR).mp hxz with ha | hb
      · exact False.elim (((htailMem 0).mp hxR).2 ha.1)
      · exact hb
  have hcross02 : ∀ x ∈ S0, ∀ z ∈ S2, G.Adj x z → x = b 0 ∧ z = b 2 := by
    intro x hx z hz hxz
    rcases hx with hxF | hxR
    · have hxv : x = v := huniq x hxF.1 v hv ⟨z, Or.inr hz, hxz⟩ ⟨y, Or.inl hy, hvy⟩
      exact False.elim (hxF.2 (by simp [hxv]))
    · rcases (formPrism_cross hprism (i := 0) (j := 2) (by decide)
          x ((htailMem 0).mp hxR |>.1) z hz).mp hxz with ha | hb
      · exact False.elim (((htailMem 0).mp hxR).2 ha.1)
      · exact hb
  have hcross12 : ∀ x ∈ S1, ∀ z ∈ S2, G.Adj x z → x = b 1 ∧ z = b 2 := fun x hx z hz hxz => by
    rcases (formPrism_cross hprism (i := 1) (j := 2) (by decide)
        x ((htailMem 1).mp hx |>.1) z hz).mp hxz with ha | hb
    · exact False.elim (((htailMem 1).mp hx).2 ha.1)
    · exact hb
  refine ⟨fun t u htu z hzt hzu => ?_, fun t u htu x hx z hz hxz => ?_⟩
  · fin_cases t <;> fin_cases u
    · exact htu rfl
    · exact hdisj01 z hzt hzu
    · exact hdisj02 z hzt hzu
    · exact hdisj01 z hzu hzt
    · exact htu rfl
    · exact hdisj12 z hzt hzu
    · exact hdisj02 z hzu hzt
    · exact hdisj12 z hzu hzt
    · exact htu rfl
  · fin_cases t <;> fin_cases u
    · exact False.elim (htu rfl)
    · exact hcross01 x hx z hz hxz
    · exact hcross02 x hx z hz hxz
    · exact (hcross01 z hz x hx hxz.symm).symm
    · exact False.elim (htu rfl)
    · exact hcross12 x hx z hz hxz
    · exact (hcross02 z hz x hx hxz.symm).symm
    · exact (hcross12 z hz x hx hxz.symm).symm
    · exact False.elim (htu rfl)

omit [DecidableEq V] [Fintype V] in
/-- Link `v` onto the `b`-triangle using the three sectors `(F \ {v}) ∪ (R 0).tail`, `(R 1).tail`,
and `R 2`. -/
private theorem linked_onto_b_triangle_of_oriented [Finite V] {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} {K F : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {z : V | z ∈ R 0} ∪ {z : V | z ∈ R 1} ∪ {z : V | z ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    {x₁ : V} (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hFmin : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F)
    {v : V} (hv : v ∈ F) (hva2 : G.Adj v (a 2))
    {y : V} (hy : y ∈ R 1) (hyne : y ≠ a 1) (hvy : G.Adj v y) :
    VertexCanBeLinkedOntoTriangle G v (b 0) (b 1) (b 2) := by
  obtain ⟨-, htB, -, -, -, -, -, -, -⟩ := id hprism
  let hp : ∀ t : Fin 3, IsPathFrom G (R t) (a t) (b t) := fun t => formPrism_path hprism t
  have hlen : ∀ t : Fin 3, 2 ≤ (R t).length := fun t => formPrism_two_le_length hprism t
  have htailMem : ∀ t : Fin 3, ∀ {z : V}, z ∈ (R t).tail ↔ z ∈ R t ∧ z ≠ a t :=
    fun t {_} => mem_tail_iff_of_pathFrom (hp t)
  obtain ⟨q, hqtailPath, hqtailLast, hqtailSub, hqNeighbor⟩ :=
    exists_sector_path_of_oriented hprism hK hFK hFconn hx₁ hx₁R hv
  let S0 : Set V := (F \ {v}) ∪ {z : V | z ∈ (R 0).tail}
  let S1 : Set V := {z : V | z ∈ (R 1).tail}
  let S2 : Set V := {z : V | z ∈ R 2}
  obtain ⟨hdisj, hcross⟩ :=
    oriented_sectors_disjoint_and_cross hprism hK hFK hFconn hx₁ hx₁R hFmin hv hy hvy
  have htail1Last : (R 1).tail.getLast? = some (b 1) := by
    rw [← List.drop_one, List.getLast?_drop, ite_eq_right (by have := hlen 1; omega)]
    exact (hp 1).2.2
  apply canBeLinkedOntoTriangle_of_sectors G v b ![q.tail, (R 1).tail, R 2] ![S0, S1, S2]
  · exact htB
  · intro t
    fin_cases t
    · exact hqtailPath
    · exact isPathList_tail (hp 1).1 (hlen 1)
    · exact (hp 2).1
  · intro t
    fin_cases t
    · exact Or.inr hqtailLast
    · exact Or.inr htail1Last
    · exact Or.inr (hp 2).2.2
  · intro t z hz
    fin_cases t
    · exact hqtailSub z hz
    · exact hz
    · exact hz
  · exact hdisj
  · exact hcross
  · intro t
    fin_cases t
    · exact hqNeighbor
    · exact ⟨y, (htailMem 1).2 ⟨hy, hyne⟩, hvy⟩
    · exact ⟨a 2, mem_of_head?_eq_some (hp 2).2.1, hva2⟩

omit [DecidableEq V] [Fintype V] in
/-- The oriented case with `c = a`, `d = b`, and exceptional path `R 1` is impossible. -/
private theorem oriented_one [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {z : V | z ∈ R 0} ∪ {z : V | z ∈ R 1} ∪ {z : V | z ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (x₁ : V) (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hFmin : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F)
    (v : V) (hv : v ∈ F) (hva2 : G.Adj v (a 2))
    (y : V) (hy : y ∈ R 1) (hyne : y ≠ a 1) (hvy : G.Adj v y)
    (hother : ∀ m ∈ K, m ≠ a 1 → G.Adj v m →
      m = a 0 ∨ m = a 2 ∨ m ∈ R 1) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hab, -, -, -, -, -, -⟩ := id hprism
  have hlink :=
    linked_onto_b_triangle_of_oriented hprism hK hFK hFconn hx₁ hx₁R hFmin hv hva2 hy hyne hvy
  have hnb : ∀ t : Fin 3, t ≠ 1 → ¬ G.Adj v (b t) := by
    intro t ht hvb
    have hbt : b t ∈ R t := mem_of_getLast?_eq_some (formPrism_path hprism t).2.2
    have hbtK : b t ∈ K := by
      rw [hK]
      fin_cases t
      · exact Or.inl (Or.inl hbt)
      · exact absurd rfl ht
      · exact Or.inr hbt
    rcases hother (b t) hbtK (hab 1 t).symm hvb with h | h | h
    · exact hab 0 t h.symm
    · exact hab 2 t h.symm
    · exact formPrism_disjoint hprism ht (b t) hbt h
  rcases adj_two_of_linked_onto_triangle G hG v (b 0) (b 1) (b 2) hlink with h | h | h
  · exact hnb 0 (by decide) h.1
  · exact hnb 0 (by decide) h.1
  · exact hnb 2 (by decide) h.2

omit [DecidableEq V] [Fintype V] in
/-- The oriented case with `c = a` and `d = b` is impossible for any exceptional path `R i` with
`i ≠ 0`. -/
private theorem oriented [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {z : V | z ∈ R 0} ∪ {z : V | z ∈ R 1} ∪ {z : V | z ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (x₁ : V) (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hFmin : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F)
    (i j k : Fin 3) (hi : i ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v : V) (hv : v ∈ F) (hvaj : G.Adj v (a j)) (hvak : G.Adj v (a k))
    (y : V) (hy : y ∈ R i) (hyne : y ≠ a i) (hvy : G.Adj v y)
    (hother : ∀ m ∈ K, m ≠ a i → G.Adj v m →
      m = a j ∨ m = a k ∨ m ∈ R i) : False := by
  have := Fintype.ofFinite V
  classical
  have hcases :
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) :=
    (by decide : ∀ i j k : Fin 3, i ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0)) i j k hi hij hik hjk
  have hcase2 : i = 2 → G.Adj v (a 1) →
      (∀ m ∈ K, m ≠ a 2 → G.Adj v m → m = a 0 ∨ m = a 1 ∨ m ∈ R 2) → False := by
    rintro rfl hva1 hoth
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hp' := formPrism_perm hprism σ
    have hs0 : σ 0 = 0 := by decide
    have hs1 : σ 1 = 2 := by decide
    have hs2 : σ 2 = 1 := by decide
    have hK' : K = {z : V | z ∈ R (σ 0)} ∪ {z : V | z ∈ R (σ 1)} ∪
        {z : V | z ∈ R (σ 2)} := by
      rw [hs0, hs1, hs2, hK, Set.union_assoc, Set.union_comm {z : V | z ∈ R 1},
        ← Set.union_assoc]
    have hx₁R' : x₁ ∈ interior (R (σ 0)) := by rw [hs0]; exact hx₁R
    have hFmin' : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
        (∃ z, IsAttachment G F' K z ∧ z ∉ R (σ 0)) → F' = F := by
      rw [hs0]; exact hFmin
    have hva2' : G.Adj v (a (σ 2)) := by rw [hs2]; exact hva1
    have hy' : y ∈ R (σ 1) := by rw [hs1]; exact hy
    have hyne' : y ≠ a (σ 1) := by rw [hs1]; exact hyne
    have hother' : ∀ m ∈ K, m ≠ a (σ 1) → G.Adj v m →
        m = a (σ 0) ∨ m = a (σ 2) ∨ m ∈ R (σ 1) := by
      rw [hs0, hs1, hs2]; exact hoth
    exact oriented_one G hG (fun t => a (σ t)) (fun t => b (σ t)) (fun t => R (σ t))
      K F hp' hK' hFK hFconn x₁ hx₁ hx₁R' hFmin' v hv hva2' y hy' hyne' hvy hother'
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact oriented_one G hG a b R K F hprism hK hFK hFconn x₁ hx₁ hx₁R hFmin
      v hv hvak y hy hyne hvy hother
  · apply oriented_one G hG a b R K F hprism hK hFK hFconn x₁ hx₁ hx₁R hFmin
      v hv hvaj y hy hyne hvy
    intro m hm hne hadj
    rcases hother m hm hne hadj with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact hcase2 rfl hvak hother
  · refine hcase2 rfl hvaj ?_
    intro m hm hne hadj
    rcases hother m hm hne hadj with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

omit [DecidableEq V] [Fintype V] in
/-- Let `F` be minimal among connected sets that attach to the interior vertex `x₁` of the first
path and to a vertex off that path. Let `c` be one of the two triangles and `i ≠ 0`. A vertex `v₁`
of `F` that sees `c j`, `c k` and a vertex of `R i` other than `c i`, and whose other neighbours in
the prism lie on `R i`, leads to a contradiction. -/
theorem false_of_triangle_pair_and_other_path [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (x₁ : V) (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hFmin : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F)
    (c d : Fin 3 → V) (hcd : (c = a ∧ d = b) ∨ (c = b ∧ d = a))
    (i j k : Fin 3) (hi : i ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v₁ : V) (hv₁ : v₁ ∈ F)
    (hadjj : G.Adj v₁ (c j)) (hadjk : G.Adj v₁ (c k))
    (y : V) (hy : y ∈ R i) (hyne : y ≠ c i) (hadjy : G.Adj v₁ y)
    (hother : ∀ m ∈ K, m ≠ c i → G.Adj v₁ m → m = c j ∨ m = c k ∨ m ∈ R i) :
    False := by
  have := Fintype.ofFinite V
  classical
  rcases hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · subst c
    subst d
    exact oriented G hG a b R K F hprism hK hFK hFconn x₁ hx₁ hx₁R hFmin
      i j k hi hij hik hjk v₁ hv₁ hadjj hadjk y hy hyne hadjy hother
  · subst c
    subst d
    let R' : Fin 3 → List V := fun t => (R t).reverse
    have hp' : FormPrism G b a (R' 0) (R' 1) (R' 2) :=
      formPrism_swap hprism
    have hK' : K = {z : V | z ∈ R' 0} ∪ {z : V | z ∈ R' 1} ∪
        {z : V | z ∈ R' 2} := by simpa [R'] using hK
    have hx₁R' : x₁ ∈ interior (R' 0) := by
      dsimp only [R']
      exact (mem_interior_reverse (p := R 0)).2 hx₁R
    have hFmin' : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
        (∃ z, IsAttachment G F' K z ∧ z ∉ R' 0) → F' = F := by
      simpa [R'] using hFmin
    have hy' : y ∈ R' i := by simpa [R'] using hy
    have hother' : ∀ m ∈ K, m ≠ b i → G.Adj v₁ m →
        m = b j ∨ m = b k ∨ m ∈ R' i := by simpa [R'] using hother
    exact oriented G hG b a R' K F hp' hK' hFK hFconn x₁ hx₁ hx₁R' hFmin'
      i j k hi hij hik hjk v₁ hv₁ hadjj hadjk y hy' hyne hadjy hother'

end PaperLib.PerfectGraph
