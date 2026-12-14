/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.CompleteToTwo
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A complete neighbour of the outside vertex

Let `G` be in `F₁₁`, and let `X, Y` be disjoint, nonempty, anticonnected sets that are complete to
each other. Let `p` be a path from `p₁` to `pₙ` avoiding `X ∪ Y`, with `p₁` its only `X`-complete
vertex and `pₙ` its only `Y`-complete vertex. Let `z` be off `p` and outside `X ∪ Y`, complete to `X
∪ Y`, and not adjacent to `p₁`, and let `Q` be a path from `z` to `p₁` through a neighbour of `z`.
This file shows that `z` has a `Y`-complete neighbour on `Q` or on `p`. It applies the result on
three complete sets to `X`, `Y` and `{z}`.

## Main results

* `exists_yComplete_neighbour`: the complete neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Removing the starting vertex `z` from a path `Q` to `p₁` and taking the union with a path `p`
containing `p₁` yields a connected set. -/
private theorem connectedSet_path_sdiff_union
    {V : Type*} {G : SimpleGraph V} {p Q : List V} {z p₁ : V}
    (hp : IsPathList G p) (hp₁mem : p₁ ∈ p) (hzp : z ∉ p) (hQ : IsPathFrom G Q z p₁) :
    ConnectedSet G (({v : V | v ∈ Q} \ {z}) ∪ {v : V | v ∈ p}) := by
  have hQtail : ∀ w : V, w ∈ Q.tail ↔ (w ∈ Q ∧ w ≠ z) := by
    intro w
    cases Q with
    | nil => exact False.elim (hQ.ne_nil rfl)
    | cons a t =>
      have haz : a = z := by simpa using hQ.head?_eq
      subst a
      have hznot : z ∉ t := (List.nodup_cons.mp hQ.nodup).1
      simp only [List.tail_cons, List.mem_cons]
      constructor
      · intro hw
        exact ⟨Or.inr hw, fun heq => hznot (heq ▸ hw)⟩
      · rintro ⟨hw | hw, hne⟩
        · exact False.elim (hne hw)
        · exact hw
  have hQminus : ({v : V | v ∈ Q} \ {z}) = {v : V | v ∈ Q.tail} := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact (hQtail w).symm
  have hQconn : ConnectedSet G ({v : V | v ∈ Q} \ {z}) := by
    rw [hQminus]
    exact connectedSet_setOf_mem_of_isChain (isChain_of_isPathList hQ.isPathList).tail
  have hpconn : ConnectedSet G {v : V | v ∈ p} := connectedSet_setOf_mem_of_isPathList hp
  have hp₁z : p₁ ≠ z := fun heq => hzp (heq ▸ hp₁mem)
  exact connectedSet_union hQconn hpconn
    (Or.inl ⟨p₁, ⟨(isPathFrom_ends_mem hQ).2, by simpa using hp₁z⟩, hp₁mem⟩)

/-- Every vertex of `(Q \ {z}) ∪ p` lies outside `X ∪ Y ∪ {z}`. -/
private theorem path_sdiff_union_subset_compl
    {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hcomp : G.IsCompleteBetween X Y) {p Q : List V} {z p₁ : V}
    (hp₁mem : p₁ ∈ p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hzp : z ∉ p)
    (hQ : IsPathFrom G Q z p₁)
    (hQint : ∀ v ∈ interior Q, v ∉ X ∧ ¬ VertexComplete G v X) :
    (({v : V | v ∈ Q} \ {z}) ∪ {v : V | v ∈ p}) ⊆ (X ∪ Y ∪ {z})ᶜ := by
  have hp₁z : p₁ ≠ z := fun heq => hzp (heq ▸ hp₁mem)
  intro w hw
  rw [Set.mem_compl_iff]
  rcases hw with ⟨hwQ, hwzset⟩ | hwp
  · have hwz : w ≠ z := by simpa using hwzset
    have hout : w ∉ X ∧ w ∉ Y := by
      by_cases hwp₁ : w = p₁
      · subst w
        have hout := hpXY p₁ hp₁mem
        exact ⟨fun hx => hout (Or.inl hx), fun hy => hout (Or.inr hy)⟩
      · have hwint : w ∈ interior Q := (mem_interior_iff_of_pathFrom hQ).mpr ⟨hwQ, hwz, hwp₁⟩
        refine ⟨(hQint w hwint).1, fun hwY => (hQint w hwint).2 fun x hx => (hcomp hx hwY).symm⟩
    rintro ((hx | hy) | hz)
    · exact hout.1 hx
    · exact hout.2 hy
    · exact hwz (by simpa using hz)
  · have hout := hpXY w hwp
    rintro ((hx | hy) | hz)
    · exact hout (Or.inl hx)
    · exact hout (Or.inr hy)
    · have hwz : w = z := by simpa using hz
      subst w
      exact hzp hwp

/-- Let `G` be in `F₁₁`, and let `X, Y` be disjoint, nonempty, anticonnected and complete to each
other. Let `p` be a path from `p₁` to `pₙ` with at least two vertices, avoiding `X ∪ Y`, where `p₁`
is its only `X`-complete vertex and `pₙ` is its only `Y`-complete vertex. Let `z` lie outside `X ∪
Y` and off `p`, be complete to `X ∪ Y`, and be nonadjacent to `p₁`. Let `Q` be a path from `z` to
`p₁` with an internal vertex adjacent to `z`, whose internal vertices neither lie in `X` nor are
`X`-complete. Then some vertex of `Q` other than `z`, or of `p`, is `Y`-complete and adjacent to
`z`. -/
theorem exists_yComplete_neighbour
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF11 G)
    (X Y : Set V)
    (hXY : Disjoint X Y)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hX : AnticonnectedSet G X) (hY : AnticonnectedSet G Y)
    (hcomp : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V)
    (hp : IsPathList G p) (hn : 2 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hzX : z ∉ X) (hzY : z ∉ Y) (hzp : z ∉ p)
    (hzcomp : VertexComplete G z (X ∪ Y))
    (hzp₁ : ¬ G.Adj z p₁)
    (Q : List V) (q : V)
    (hQ : IsPathFrom G Q z p₁)
    (hqint : q ∈ interior Q) (hzq : G.Adj z q)
    (hQint : ∀ v ∈ interior Q,
      v ∉ X ∧ ¬ VertexComplete G v X) :
    ∃ f ∈ (({v : V | v ∈ Q} \ {z}) ∪ {v : V | v ∈ p}),
      VertexComplete G f Y ∧ G.Adj f z := by
  classical
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpₙmem : pₙ ∈ p := mem_of_getLast?_eq_some hlast
  have hpos : 0 < p.length := by omega
  have hp₁pₙ : p₁ ≠ pₙ := by
    intro heq
    have hdiff : p[0]'hpos ≠ p[p.length - 1]'(by omega) :=
      path_ne_of_ne_index hp hpos (by omega) (by omega)
    rw [getElem_zero_of_head? hhead hpos, getElem_last_of_getLast? hlast hpos] at hdiff
    exact hdiff heq
  have hFconn := connectedSet_path_sdiff_union hp hp₁mem hzp hQ
  have hFoutside := path_sdiff_union_subset_compl hcomp hp₁mem hpXY hzp hQ hQint
  have hXz : Disjoint X ({z} : Set V) :=
    Set.disjoint_left.mpr fun _ hxX hxz => hzX ((by simpa using hxz) ▸ hxX)
  have hYz : Disjoint Y ({z} : Set V) :=
    Set.disjoint_left.mpr fun _ hyY hyz => hzY ((by simpa using hyz) ▸ hyY)
  have hzanti : AnticonnectedSet G ({z} : Set V) := fun a b =>
    Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a
  have hXzcomp : G.IsCompleteBetween X ({z} : Set V) := fun x hx _ hv =>
    (Set.mem_singleton_iff.mp hv).symm ▸ (hzcomp x (Or.inl hx)).symm
  have hYzcomp : G.IsCompleteBetween Y ({z} : Set V) := fun y hy _ hv =>
    (Set.mem_singleton_iff.mp hv).symm ▸ (hzcomp y (Or.inr hy)).symm
  have hqF : q ∈ (({v : V | v ∈ Q} \ {z}) ∪ {v : V | v ∈ p}) :=
    Or.inl ⟨interior_subset hqint, by simpa using ((mem_interior_iff_of_pathFrom hQ).mp hqint).2.1⟩
  have hqZ : VertexComplete G q ({z} : Set V) := fun _ hv =>
    (Set.mem_singleton_iff.mp hv).symm ▸ hzq.symm
  obtain ⟨f, hfF, hfcase⟩ :=
    exists_vertex_complete_to_two_of_three G hG X Y ({z} : Set V)
      hXY hXz hYz hXne hYne ⟨z, rfl⟩ hX hY hzanti hcomp hXzcomp hYzcomp
      (({v : V | v ∈ Q} \ {z}) ∪ {v : V | v ∈ p}) hFoutside hFconn
      ⟨p₁, Or.inr hp₁mem, (hXuniq p₁ hp₁mem).mpr rfl⟩
      ⟨pₙ, Or.inr hpₙmem, (hYuniq pₙ hpₙmem).mpr rfl⟩
      ⟨q, hqF, hqZ⟩
  have hXonly : ∀ w ∈ (({v : V | v ∈ Q} \ {z}) ∪ {v : V | v ∈ p}),
      VertexComplete G w X → w = p₁ := by
    intro w hw hwX
    rcases hw with hwQ | hwp
    · by_cases hwp₁ : w = p₁
      · exact hwp₁
      · exact False.elim ((hQint w
          ((mem_interior_iff_of_pathFrom hQ).mpr
            ⟨hwQ.1, (by simpa using hwQ.2), hwp₁⟩)).2 hwX)
    · exact (hXuniq w hwp).mp hwX
  rcases hfcase with hfXY | hfXZ | hfYZ
  · have hfp₁ : f = p₁ := hXonly f hfF hfXY.1
    have hp₁Y : VertexComplete G p₁ Y := by simpa [hfp₁] using hfXY.2
    exact False.elim (hp₁pₙ ((hYuniq p₁ hp₁mem).mp hp₁Y))
  · have hfp₁ : f = p₁ := hXonly f hfF hfXZ.1
    have hfp₁z : G.Adj p₁ z := by simpa [hfp₁] using hfXZ.2 z rfl
    exact False.elim (hzp₁ hfp₁z.symm)
  · exact ⟨f, hfF, hfYZ.1, hfYZ.2 z rfl⟩

end PaperLib.PerfectGraph
