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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TwoSidedStrip.AnticompleteOrPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.FromSeparator
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The one-sided strip lemma

If `F \ {b}` is connected, the result follows from the two-sided version. Otherwise split `F` at `b`
into the component containing `a` and the rest. A path through the second part leads to a link or a
caught triangle, which is impossible.

## Main definitions

* `CutSplit`: the split of `F` at the cut vertex `b`

## Main results

* `exists_vertex_anticomplete_deleted`: some vertex of `Y` misses `F \ {a}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Equal list indices give equal elements. -/
private theorem getElem_eq_index' {W : Type*} (l : List W) {i j : ℕ}
    (h : i = j) (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst j
  rfl

/-- A split of `F` into two connected parts `F₁` and `F₂` that cover `F` and meet only in `b`. `F₁`
contains `a`, `F₂` does not, and there are no edges between `F₁ \ {b}` and `F₂ \ {b}`. -/
private structure CutSplit (G : SimpleGraph V) (F : Set V) (a b : V)
    (F₁ F₂ : Set V) : Prop where
  cover : F = F₁ ∪ F₂
  inter : F₁ ∩ F₂ = {b}
  a_mem : a ∈ F₁
  b_mem_left : b ∈ F₁
  b_mem_right : b ∈ F₂
  a_notMem_right : a ∉ F₂
  left_subset : F₁ ⊆ F
  right_subset : F₂ ⊆ F
  left_connected : ConnectedSet G F₁
  right_connected : ConnectedSet G F₂
  left_without_a_connected : ConnectedSet G (F₁ \ {a})
  left_without_b_connected : ConnectedSet G (F₁ \ {b})
  separated : G.IsAntiCompleteBetween (F₁ \ {b}) (F₂ \ {b})

/-- No vertex of a component `Q` of `A` is adjacent to a vertex of `A \ Q`. -/
private theorem component_no_edge_out {G : SimpleGraph V} {A Q : Set V}
    (hQ : IsComponent G A Q) {x y : V} (hxQ : x ∈ Q) (hyA : y ∈ A) (hyQ : y ∉ Q) :
    ¬ G.Adj x y := fun hxy => by
  have hconn := connectedSet_union_singleton hQ.2.1 ⟨x, hxQ, hxy.symm⟩
  have heq := hQ.2.2 (Q ∪ {y}) Set.subset_union_left
    (Set.union_subset hQ.1 (Set.singleton_subset_iff.mpr hyA)) hconn
  exact hyQ (by rw [← heq]; simp)

/-- If every component of `S` has a vertex adjacent to `b`, then `S ∪ {b}` is connected. -/
private theorem connectedSet_union_singleton_of_components_attach [Finite V] {G : SimpleGraph V}
    {S : Set V} {b : V}
    (hattach : ∀ Q, IsComponent G S Q → Q.Nonempty → ∃ q ∈ Q, G.Adj b q) :
    ConnectedSet G (S ∪ {b}) := by
  have := Fintype.ofFinite V
  classical
  let D : Set V := S ∪ {b}
  let bb : ↑D := ⟨b, Or.inr rfl⟩
  have key : ∀ u : ↑D, (G.induce D).Reachable u bb := by
    intro u
    rcases u.2 with huS | hub
    · obtain ⟨Q, hQ, huQ⟩ := exists_isComponent_mem G S huS
      have hQD : Q ⊆ D := fun q hq => Or.inl (hQ.1 hq)
      obtain ⟨q, hqQ, hbq⟩ := hattach Q hQ ⟨u, huQ⟩
      have huq : (G.induce D).Reachable u ⟨q, hQD hqQ⟩ := by
        obtain ⟨w⟩ := hQ.2.1 ⟨u, huQ⟩ ⟨q, hqQ⟩
        exact ⟨SimpleGraph.Walk.map
          (⟨fun z => ⟨z.1, hQD z.2⟩, fun {_ _} hadj => hadj⟩ : (G.induce Q) →g (G.induce D)) w⟩
      exact huq.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hbq.symm))
    · have : u = bb := Subtype.ext hub
      rw [this]
  intro u v
  exact (key u).trans (key v).symm

/-- Every nonempty component of `F \ {b}` in a connected set `F` has a neighbour of `b`. -/
private theorem component_attaches_cut_vertex {G : SimpleGraph V} {F Q : Set V} {b : V}
    (hF : ConnectedSet G F) (hb : b ∈ F) (hQ : IsComponent G (F \ {b}) Q) (hQne : Q.Nonempty) :
    ∃ q ∈ Q, G.Adj b q := by
  obtain ⟨q, hqQ⟩ := hQne
  have hQF : Q ⊆ F := fun x hx => (hQ.1 hx).1
  have hbQ : b ∉ Q := fun h => (hQ.1 h).2 rfl
  obtain ⟨x, hxF, hxQ, y, hyQ, hxy⟩ := exists_cross_edge hF hQF hqQ hb hbQ
  have hxb : x = b := by_contra fun hxne =>
    component_no_edge_out hQ hyQ ⟨hxF, hxne⟩ hxQ hxy.symm
  exact ⟨y, hyQ, hxb ▸ hxy⟩

/-- Suppose `F \ {b}` is not connected. Let `F₁'` be its component containing `a` and `F₂'` the
union of the other components, and let `Fᵢ = Fᵢ' ∪ {b}`. Then `F₁ \ {a}` and `F₁ \ {b}` are both
connected.

The conclusion also records the cover and the separation of the two families
of components, which are part of this construction. -/
private theorem componentSplit [Finite V] (G : SimpleGraph V) (F : Set V) (a b : V)
    (hF : ConnectedSet G F) (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (hFa : ConnectedSet G (F \ {a})) :
    ∃ F₁ F₂ : Set V, CutSplit G F a b F₁ F₂ := by
  have := Fintype.ofFinite V
  classical
  let A : Set V := F \ {b}
  have haA : a ∈ A := ⟨ha, hab⟩
  obtain ⟨C, hC, haC⟩ := exists_isComponent_mem G A haA
  let F₁ : Set V := C ∪ {b}
  let F₂ : Set V := (A \ C) ∪ {b}
  have hbC : b ∉ C := fun h => (hC.1 h).2 rfl
  have hF₁conn : ConnectedSet G F₁ :=
    connectedSet_union_singleton hC.2.1 (component_attaches_cut_vertex hF hb hC ⟨a, haC⟩)
  have hF₂conn : ConnectedSet G F₂ := by
    refine connectedSet_union_singleton_of_components_attach fun Q hQ hQne => ?_
    obtain ⟨u, huQ⟩ := hQne
    have hQA : Q ⊆ A := fun x hx => (hQ.1 hx).1
    have hQcompA : IsComponent G A Q := by
      refine ⟨hQA, hQ.2.1, fun R hQR hRA hRconn => ?_⟩
      apply hQ.2.2 R hQR _ hRconn
      intro r hrR
      refine ⟨hRA hrR, fun hrC => ?_⟩
      obtain ⟨w⟩ := hRconn ⟨r, hrR⟩ ⟨u, hQR huQ⟩
      have hRC : R ⊆ C := by
        have hCRconn : ConnectedSet G (C ∪ R) :=
          connectedSet_union hC.2.1 hRconn (Or.inl ⟨r, hrC, hrR⟩)
        have heq := hC.2.2 (C ∪ R) Set.subset_union_left (Set.union_subset hC.1 hRA) hCRconn
        exact fun z hz => heq ▸ Or.inr hz
      exact (hQ.1 huQ).2 (hRC (hQR huQ))
    exact component_attaches_cut_vertex hF hb hQcompA ⟨u, huQ⟩
  have hF₁aConn : ConnectedSet G (F₁ \ {a}) := by
    have heq : F₁ \ {a} = (C \ {a}) ∪ {b} := by
      ext x
      simp only [F₁, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨fun ⟨h, hxa⟩ => h.elim (fun hxC => Or.inl ⟨hxC, hxa⟩) Or.inr,
        fun h => h.elim (fun ⟨hxC, hxa⟩ => ⟨Or.inl hxC, hxa⟩)
          (fun hxb => ⟨Or.inr hxb, by simpa [hxb] using hab.symm⟩)⟩
    rw [heq]
    refine connectedSet_union_singleton_of_components_attach fun Q hQ ⟨q, hqQ⟩ => ?_
    have hQFa : Q ⊆ F \ {a} := fun z hzQ => ⟨(hC.1 (hQ.1 hzQ).1).1, (hQ.1 hzQ).2⟩
    have hbQ : b ∉ Q := fun h => hbC (hQ.1 h).1
    obtain ⟨x, hxFa, hxQ, y, hyQ, hxy⟩ := exists_cross_edge hFa hQFa hqQ ⟨hb, hab.symm⟩ hbQ
    have hxb : x = b := by_contra fun hxne => by
      have hxC : x ∈ C := by_contra fun hxc =>
        component_no_edge_out hC (hQ.1 hyQ).1 ⟨hxFa.1, hxne⟩ hxc hxy.symm
      exact component_no_edge_out hQ hyQ ⟨hxC, hxFa.2⟩ hxQ hxy.symm
    exact ⟨y, hyQ, hxb ▸ hxy⟩
  refine ⟨F₁, F₂, ⟨?_, ?_, Or.inl haC, Or.inr rfl, Or.inr rfl, ?_, ?_, ?_,
    hF₁conn, hF₂conn, hF₁aConn, ?_, ?_⟩⟩
  · ext x
    refine ⟨fun hxF => ?_, fun h =>
      h.elim (fun h1 => h1.elim (fun h => (hC.1 h).1) (fun h => h ▸ hb))
        (fun h2 => h2.elim (fun h => h.1.1) (fun h => h ▸ hb))⟩
    by_cases hxb : x = b
    · exact Or.inl (Or.inr hxb)
    · by_cases hxC : x ∈ C
      · exact Or.inl (Or.inl hxC)
      · exact Or.inr (Or.inl ⟨⟨hxF, hxb⟩, hxC⟩)
  · ext x
    refine ⟨fun ⟨hx₁, hx₂⟩ => hx₁.elim (fun hxC => hx₂.elim (fun h => (h.2 hxC).elim) id) id,
      fun hxb => ⟨Or.inr hxb, Or.inr hxb⟩⟩
  · rintro (haAC | heq)
    · exact haAC.2 haC
    · exact hab heq
  · rintro x (hxC | rfl)
    · exact (hC.1 hxC).1
    · exact hb
  · rintro x (hxAC | rfl)
    · exact hxAC.1.1
    · exact hb
  · have heq : F₁ \ {b} = C := by
      ext x
      simp only [F₁, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ => h.elim id (fun h => (hne h).elim),
        fun hxC => ⟨Or.inl hxC, fun h => hbC (h ▸ hxC)⟩⟩
    rw [heq]; exact hC.2.1
  · intro x hx₁ y hx₂ hadj
    have hxC : x ∈ C := hx₁.1.elim id (fun h => (hx₁.2 h).elim)
    have hyAC : y ∈ A \ C := hx₂.1.elim id (fun h => (hx₂.2 h).elim)
    exact component_no_edge_out hC hxC hyAC.1 hyAC.2 hadj

/-- Remove the endpoint `v` from a path from a vertex `u` into a
connected set.  The remaining path ends at `u`, stays in `A \ {v}` apart from
`u`, and has a neighbour of `v`. -/
private theorem attachedPathWithoutEndpoint (G : SimpleGraph V) (A : Set V)
    (u v : V) (hA : ConnectedSet G A) (hvA : v ∈ A)
    (huv : u ≠ v) (hu : ∃ x ∈ A, G.Adj u x) :
    ∃ p : List V, IsPathList G p ∧ p.head? = some u ∧
      (∀ x ∈ p, x ∈ A \ {v} ∨ x = u) ∧ ∃ x ∈ p, G.Adj v x := by
  obtain ⟨q, hq, hqmem, -⟩ := exists_path_of_connected_attach hA (Or.inr hu) (Or.inl hvA)
  have hq2 : 2 ≤ q.length := by
    have hpos := path_length_pos hq.isPathList
    rcases (by omega : q.length = 1 ∨ 2 ≤ q.length) with h | h
    · exfalso
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h
      have hzu : z = u := by simpa only [List.head?_cons, Option.some.injEq] using hq.head?_eq
      have hzv : z = v := by
        simpa only [List.getLast?_singleton, Option.some.injEq] using hq.getLast?_eq
      exact huv (hzu.symm.trans hzv)
    · exact h
  have hlast : q.getLast hq.ne_nil = v := by
    simpa [List.getLast?_eq_some_getLast hq.ne_nil] using hq.getLast?_eq
  let p := q.dropLast
  have hp : IsPathList G p := by
    dsimp only [p]; rw [List.dropLast_eq_take]; exact isPathList_take hq.isPathList (by omega)
  have hphead : p.head? = some u := by
    dsimp only [p]; rw [List.head?_dropLast, ite_eq_left (by omega), hq.head?_eq]
  have hpmem : ∀ x ∈ p, x ∈ A \ {v} ∨ x = u := by
    intro x hx
    have hxq := (mem_dropLast_iff hq.nodup hq.ne_nil).mp hx
    rcases hqmem x hxq.1 with hxA | hxu | hxv
    · exact Or.inl ⟨hxA, by simpa [hlast] using hxq.2⟩
    · exact Or.inr hxu
    · exact False.elim (hxq.2 (by simp [hlast, hxv]))
  let x := q[q.length - 2]'(by omega)
  have hlastElem : q[q.length - 1]'(by omega) = v :=
    getElem_last_of_getLast? hq.getLast?_eq (by omega)
  have hxne : x ≠ q.getLast hq.ne_nil := fun he => by
    have hxeq : x = q[q.length - 1]'(by omega) := by simpa [hlastElem, hlast] using he
    have := hq.nodup.getElem_inj_iff.mp hxeq; omega
  have hxp : x ∈ p := (mem_dropLast_iff hq.nodup hq.ne_nil).mpr ⟨List.getElem_mem _, hxne⟩
  have hadj := path_adj_succ hq.isPathList (i := q.length - 2) (by omega)
  have hqlen2 : q.length - 2 + 1 = q.length - 1 := by omega
  rw [getElem_eq_index' q hqlen2 _ (by omega), hlastElem] at hadj
  exact ⟨p, hp, hphead, hpmem, x, hxp, hadj.symm⟩

/-- Two distinct vertices of the first triangle have adjacent partners in a
reflection. -/
private theorem reflectionPair {G : SimpleGraph V}
    {a₁ a₂ a₃ b₁ b₂ b₃ u v : V}
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃)
    (hu : u ∈ ({a₁, a₂, a₃} : Set V))
    (hv : v ∈ ({a₁, a₂, a₃} : Set V)) (huv : u ≠ v) :
    ∃ bu ∈ ({b₁, b₂, b₃} : Set V), ∃ bv ∈ ({b₁, b₂, b₃} : Set V),
      G.Adj u bu ∧ G.Adj v bv ∧ G.Adj bu bv := by
  obtain ⟨-, hB, -, hiff⟩ := h
  have hbne : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ := by
    have hcard := hB.1
    have hpair : ∀ a b : V, ({a, b} : Set V).ncard ≤ 2 := by
      intro a b
      have hh := Set.ncard_insert_le a ({b} : Set V)
      simpa using hh
    refine ⟨?_, ?_, ?_⟩ <;> intro he
    · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by
        ext t
        simp [he]
      rw [hs] at hcard
      exact (by have := hpair b₂ b₃; omega)
    · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by
        ext t
        simp [he]
      rw [hs] at hcard
      exact (by have := hpair b₂ b₃; omega)
    · have hs : ({b₁, b₂, b₃} : Set V) = ({b₁, b₃} : Set V) := by
        ext t
        simp [he]
      rw [hs] at hcard
      exact (by have := hpair b₁ b₃; omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b₁, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.1⟩
  · exact ⟨b₁, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.2.1⟩
  · exact ⟨b₂, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) hbne.1.symm⟩
  · exact absurd rfl huv
  · exact ⟨b₂, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.2.2⟩
  · exact ⟨b₃, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) hbne.2.1.symm⟩
  · exact ⟨b₃, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.2.2.symm⟩
  · exact absurd rfl huv

/-- The three paths `pY`, `pA`, and `[b₀]` are pairwise disjoint and have only the triangle edges
between them. -/
private theorem link_paths_disjoint_and_edges {G : SimpleGraph V} {F Y F₁ F₂ : Set V}
    (hFY : Disjoint F Y) {a₀ b₀ a b y : V} (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha₀b₀ : G.Adj a₀ b₀) (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a}) (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hsplit : CutSplit G F a b F₁ F₂) (hyY : y ∈ Y) (hyF₁ : VertexAnticomplete G y F₁)
    {pY pA : List V} (hpYmem : ∀ x ∈ pY, x ∈ F₂ \ {b} ∨ x = y)
    (hpAmem : ∀ x ∈ pA, x ∈ F₁ \ {b} ∨ x = a₀) :
    (∀ x ∈ pY, x ∉ pA) ∧ (∀ x ∈ pY, x ∉ [b₀]) ∧ (∀ x ∈ pA, x ∉ [b₀]) ∧
      (∀ x ∈ pY, ∀ z ∈ pA, G.Adj x z ↔ x = y ∧ z = a₀) ∧
      (∀ x ∈ pY, ∀ z ∈ [b₀], G.Adj x z ↔ x = y ∧ z = b₀) ∧
      (∀ x ∈ pA, ∀ z ∈ [b₀], G.Adj x z ↔ x = a₀ ∧ z = b₀) := by
  have hyF : y ∉ F := fun hy => Set.disjoint_left.mp hFY hy hyY
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxY hxA
    rcases hpYmem x hxY with hx₂ | rfl <;> rcases hpAmem x hxA with hx₁ | heq
    · have hxI : x ∈ F₁ ∩ F₂ := ⟨hx₁.1, hx₂.1⟩
      rw [hsplit.inter] at hxI; exact hx₂.2 hxI
    · exact ha₀ (Or.inl (heq ▸ hsplit.right_subset hx₂.1))
    · exact hyF (hsplit.left_subset hx₁.1)
    · exact ha₀ (Or.inr (heq ▸ hyY))
  · intro x hxY hxB
    have hxb₀ : x = b₀ := List.mem_singleton.mp hxB
    rcases hpYmem x hxY with hx₂ | hxy
    · exact hb₀ (Or.inl (hxb₀ ▸ hsplit.right_subset hx₂.1))
    · exact hb₀ (Or.inr (hxb₀ ▸ hxy ▸ hyY))
  · intro x hxA hxB
    have hxb₀ : x = b₀ := List.mem_singleton.mp hxB
    rcases hpAmem x hxA with hx₁ | hxa₀
    · exact hb₀ (Or.inl (hxb₀ ▸ hsplit.left_subset hx₁.1))
    · exact ha₀b₀.ne (hxa₀.symm.trans hxb₀)
  · intro x hxY z hzA
    refine ⟨fun hadj => ?_, fun ⟨hxy, hza₀⟩ => by rw [hxy, hza₀]; exact (ha₀Y y hyY).symm⟩
    rcases hpYmem x hxY with hx₂ | hxy <;> rcases hpAmem z hzA with hz₁ | hza₀
    · exact (hsplit.separated hz₁ hx₂ hadj.symm).elim
    · have hm : x ∈ {f ∈ F | G.Adj a₀ f} := ⟨hsplit.right_subset hx₂.1, hza₀ ▸ hadj.symm⟩
      rw [ha₀F] at hm; exact (hsplit.a_notMem_right ((hm : x = a) ▸ hx₂.1)).elim
    · exact (hyF₁ z hz₁.1 (hxy ▸ hadj)).elim
    · exact ⟨hxy, hza₀⟩
  · intro x hxY z hzB
    have hzb₀ : z = b₀ := List.mem_singleton.mp hzB
    refine ⟨fun hadj => ?_, fun ⟨hxy, hzb₀⟩ => by rw [hxy, hzb₀]; exact (hb₀Y y hyY).symm⟩
    rcases hpYmem x hxY with hx₂ | hxy
    · have hm : x ∈ {f ∈ F | G.Adj b₀ f} := ⟨hsplit.right_subset hx₂.1, hzb₀ ▸ hadj.symm⟩
      rw [hb₀F] at hm; exact (hx₂.2 hm).elim
    · exact ⟨hxy, hzb₀⟩
  · intro x hxA z hzB
    have hzb₀ : z = b₀ := List.mem_singleton.mp hzB
    refine ⟨fun hadj => ?_, fun ⟨rfl, rfl⟩ => ha₀b₀⟩
    rcases hpAmem x hxA with hx₁ | hxa₀
    · have hm : x ∈ {f ∈ F | G.Adj b₀ f} := ⟨hsplit.left_subset hx₁.1, hzb₀ ▸ hadj.symm⟩
      rw [hb₀F] at hm; exact (hx₁.2 hm).elim
    · exact ⟨hxa₀, hzb₀⟩

/-- If `y` has a neighbour in `F₂`, then `b` can be linked onto the triangle `{y, a₀, b₀}`, which
is impossible. -/
private theorem outsideNeighborContradictsLink [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y F₁ F₂ : Set V)
    (hFY : Disjoint F Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hsplit : CutSplit G F a b F₁ F₂)
    (y : V) (hyY : y ∈ Y) (hyF₁ : VertexAnticomplete G y F₁)
    (hyF₂ : ∃ f ∈ F₂, G.Adj y f) : False := by
  have := Fintype.ofFinite V
  classical
  have haa₀ : G.Adj a a₀ := (hpath.adj_iff 0 1 (by simp) (by simp)).2 (by simp)
  have ha₀b₀ : G.Adj a₀ b₀ := (hpath.adj_iff 1 2 (by simp) (by simp)).2 (by simp)
  have hb₀b : G.Adj b₀ b := (hpath.adj_iff 2 3 (by simp) (by simp)).2 (by simp)
  have hna₀b : ¬ G.Adj a₀ b := fun hadj => by
    have := (hpath.adj_iff 1 3 (by simp) (by simp)).1 hadj; simp at this
  have hyF : y ∉ F := fun hy => Set.disjoint_left.mp hFY hy hyY
  have hyb : ¬ G.Adj y b := hyF₁ b hsplit.b_mem_left
  obtain ⟨pY, hpY, hpYhead, hpYmem, hbPY⟩ := attachedPathWithoutEndpoint G F₂ y b
    hsplit.right_connected hsplit.b_mem_right (fun he => hyF (he ▸ hb)) hyF₂
  obtain ⟨pA, hpA, hpAhead, hpAmem, hbPA⟩ := attachedPathWithoutEndpoint G F₁ a₀ b
    hsplit.left_connected hsplit.b_mem_left (fun he => ha₀ (Or.inl (he.symm ▸ hb)))
    ⟨a, hsplit.a_mem, haa₀.symm⟩
  obtain ⟨hYAdisj, hYBdisj, hABdisj, hYA, hYB, hAB⟩ := link_paths_disjoint_and_edges
    hFY ha₀ hb₀ ha₀b₀ ha₀Y hb₀Y ha₀F hb₀F hsplit hyY hyF₁ hpYmem hpAmem
  have hlink : VertexCanBeLinkedOntoTriangle G b y a₀ b₀ :=
    ⟨pY, pA, [b₀], ⟨⟨hpY, hpA, isPathList_singleton G b₀⟩, ⟨hYAdisj, hYBdisj, hABdisj⟩,
      ⟨Or.inl hpYhead, Or.inl hpAhead, Or.inl rfl⟩, ⟨hYA, hYB, hAB⟩,
      ⟨hbPY, hbPA, ⟨b₀, by simp, hb₀b.symm⟩⟩⟩⟩
  rcases adj_two_of_linked_onto_triangle G hG.isBerge b y a₀ b₀ hlink with h | h | h
  · exact hyb h.1.symm
  · exact hyb h.1.symm
  · exact hna₀b h.1.symm

/-- Builds the triangle `{a, a₀, y₁}` caught by `D = (F \ {a}) ∪ {y₂}` when `y₁` sees `F₂`. -/
private theorem catch_triangle_of_outside_neighbor {G : SimpleGraph V} {F Y F₁ F₂ : Set V}
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) {a₀ a b y₁ y₂ : V}
    (ha₀ : a₀ ∉ F ∪ Y) (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (hFa : ConnectedSet G (F \ {a})) (haa₀ : G.Adj a a₀)
    (ha₀Y : VertexComplete G a₀ Y) (hsplit : CutSplit G F a b F₁ F₂)
    (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y) (hy₁a : G.Adj y₁ a) (hy₂b : G.Adj y₂ b)
    (hy₁ne₂ : y₁ ≠ y₂) (hy₁F₂ : ∃ f ∈ F₂, G.Adj y₁ f) :
    IsTriangle G {a, a₀, y₁} ∧ Catches G ((F \ {a}) ∪ {y₂}) {a, a₀, y₁} := by
  let D : Set V := (F \ {a}) ∪ {y₂}
  let T : Set V := {a, a₀, y₁}
  have hy₁Fout : y₁ ∉ F := fun hy => Set.disjoint_left.mp hFY hy hy₁Y
  have hy₂Fout : y₂ ∉ F := fun hy => Set.disjoint_left.mp hFY hy hy₂Y
  have ha₀y₁ : G.Adj a₀ y₁ := ha₀Y y₁ hy₁Y
  have hT : IsTriangle G T := by
    refine ⟨Set.ncard_eq_three.mpr ⟨a, a₀, y₁, haa₀.ne, hy₁a.ne.symm, ha₀y₁.ne, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact haa₀
    · exact hy₁a.symm
    · exact haa₀.symm
    · exact (huv rfl).elim
    · exact ha₀y₁
    · exact hy₁a
    · exact ha₀y₁.symm
    · exact (huv rfl).elim
  have hDconn : ConnectedSet G D :=
    connectedSet_union_singleton hFa ⟨b, ⟨hb, hab.symm⟩, hy₂b⟩
  have hDT : Disjoint D T := Set.disjoint_left.mpr fun d hdD hdT => by
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hdT
    rcases hdD with hdF | hdY₂
    · rcases hdT with rfl | rfl | rfl
      · exact hdF.2 rfl
      · exact ha₀ (Or.inl hdF.1)
      · exact hy₁Fout hdF.1
    · have hdy₂ : d = y₂ := hdY₂
      subst d
      rcases hdT with h | h | h
      · exact hy₂Fout (h.symm ▸ ha)
      · exact ha₀ (Or.inr (h.symm ▸ hy₂Y))
      · exact hy₁ne₂ h.symm
  obtain ⟨x, hxF, hxne, z, hz, hxz⟩ := exists_cross_edge hF
    (T := F) (S := ({a} : Set V)) (by simp [ha]) (s := a) (t := b) (by simp) hb hab.symm
  have hza : z = a := hz
  have hax : G.Adj a x := hza ▸ hxz.symm
  refine ⟨hT, hT, hDconn, hDT, fun t ht => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨x, Or.inl ⟨hxF, hxne⟩, hax⟩
  · exact ⟨y₂, Or.inr rfl, ha₀Y y₂ hy₂Y⟩
  · obtain ⟨f, hfF₂, hy₁f⟩ := hy₁F₂
    exact ⟨f, Or.inl ⟨hsplit.right_subset hfF₂, fun he => hsplit.a_notMem_right (he ▸ hfF₂)⟩, hy₁f⟩

/-- No vertex of `D = (F \ {a}) ∪ {y₂}` has two neighbours in the triangle `{a, a₀, y₁}`. -/
private theorem ncard_neighbor_inter_triangle_le_one [Finite V] {G : SimpleGraph V}
    {F F₁ F₂ : Set V} {a₀ a b y₁ y₂ d : V}
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a}) (hsplit : CutSplit G F a b F₁ F₂)
    (hy₁y₂ : ¬ G.Adj y₁ y₂) (hy₂a : ¬ G.Adj y₂ a)
    (left_of_adj_a : ∀ {w : V}, w ∈ F \ {a} → G.Adj w a → w ∈ F₁ \ {b})
    (right_of_adj_y₁ : ∀ {w : V}, w ∈ F \ {a} → G.Adj w y₁ → w ∈ F₂ \ {b})
    (hdD : d ∈ (F \ {a}) ∪ {y₂}) :
    (G.neighborSet d ∩ {a, a₀, y₁}).ncard ≤ 1 := by
  have := Fintype.ofFinite V
  apply (Set.ncard_le_one (Set.toFinite _)).2
  intro u hu v hv
  have hdu : G.Adj d u := by simpa only [SimpleGraph.mem_neighborSet] using hu.1
  have hdv : G.Adj d v := by simpa only [SimpleGraph.mem_neighborSet] using hv.1
  rcases hdD with hdF | hdY₂
  · have classify : ∀ {w : V}, w ∈ ({a, a₀, y₁} : Set V) → G.Adj d w → w = a ∨ w = y₁ := by
      intro w hw hdw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hwa | hwa₀ | hwy₁
      · exact Or.inl hwa
      · have hm : d ∈ {f ∈ F | G.Adj a₀ f} := ⟨hdF.1, hwa₀ ▸ hdw.symm⟩
        rw [ha₀F] at hm; exact (hdF.2 hm).elim
      · exact Or.inr hwy₁
    rcases classify hu.2 hdu with rfl | rfl <;> rcases classify hv.2 hdv with rfl | rfl
    · rfl
    · have hdL := left_of_adj_a hdF hdu
      have hdR := right_of_adj_y₁ hdF hdv
      exact (hdL.2 (by rw [← hsplit.inter]; exact ⟨hdL.1, hdR.1⟩)).elim
    · have hdL := left_of_adj_a hdF hdv
      have hdR := right_of_adj_y₁ hdF hdu
      exact (hdL.2 (by rw [← hsplit.inter]; exact ⟨hdL.1, hdR.1⟩)).elim
    · rfl
  · have hdy₂ : d = y₂ := hdY₂
    have huT := hu.2
    have hvT := hv.2
    subst d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huT hvT
    have hu0 : u = a₀ := huT.elim (fun h => (hy₂a (h ▸ hdu)).elim)
      (fun h => h.elim id (fun h => (hy₁y₂ (h ▸ hdu).symm).elim))
    have hv0 : v = a₀ := hvT.elim (fun h => (hy₂a (h ▸ hdv)).elim)
      (fun h => h.elim id (fun h => (hy₁y₂ (h ▸ hdv).symm).elim))
    exact hu0.trans hv0.symm

/-- If `y₁` has neighbours in `F₂`, then `(F \ {a}) ∪ {y₂}` catches the triangle `{a, a₀, y₁}`
without a reflection or a vertex with two neighbours in it, which is impossible. So `y₁` has no
neighbours in `F₂`. -/
private theorem outsideNeighborContradictsCatch [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y F₁ F₂ : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hFa : ConnectedSet G (F \ {a}))
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hsplit : CutSplit G F a b F₁ F₂)
    (y₁ y₂ : V) (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y)
    (hy₁y₂ : ¬ G.Adj y₁ y₂)
    (hy₁F₁ : {f ∈ F₁ | G.Adj y₁ f} = {a})
    (hy₂F₁ : {f ∈ F₁ | G.Adj y₂ f} = {b})
    (hy₁F₂ : ∃ f ∈ F₂, G.Adj y₁ f) : False := by
  have := Fintype.ofFinite V
  classical
  have haa₀ : G.Adj a a₀ := (hpath.adj_iff 0 1 (by simp) (by simp)).2 (by simp)
  have hnab : ¬ G.Adj a b := fun hadj => by
    have h := (hpath.adj_iff 0 3 (by simp) (by simp)).1 hadj; simp at h
  have hab : a ≠ b := isPathFrom_ends_ne ⟨hpath, rfl, rfl⟩ (by simp [pathLength])
  have hy₁a : G.Adj y₁ a := (show a ∈ {f ∈ F₁ | G.Adj y₁ f} by rw [hy₁F₁]; rfl).2
  have hy₂b : G.Adj y₂ b := (show b ∈ {f ∈ F₁ | G.Adj y₂ f} by rw [hy₂F₁]; rfl).2
  have hy₁b : ¬ G.Adj y₁ b := fun hadj => by
    have hm : b ∈ {f ∈ F₁ | G.Adj y₁ f} := ⟨hsplit.b_mem_left, hadj⟩
    rw [hy₁F₁] at hm; exact hab (hm : b = a).symm
  have hy₂a : ¬ G.Adj y₂ a := fun hadj => by
    have hm : a ∈ {f ∈ F₁ | G.Adj y₂ f} := ⟨hsplit.a_mem, hadj⟩
    rw [hy₂F₁] at hm; exact hab hm
  have hy₁ne₂ : y₁ ≠ y₂ := fun he => hy₂a (he ▸ hy₁a)
  obtain ⟨hT, hcatch⟩ := catch_triangle_of_outside_neighbor hFY hF ha₀ ha hb hab hFa haa₀ ha₀Y
    hsplit hy₁Y hy₂Y hy₁a hy₂b hy₁ne₂ hy₁F₂
  have left_of_adj_a : ∀ {d : V}, d ∈ F \ {a} → G.Adj d a → d ∈ F₁ \ {b} := fun {d} hd hadj => by
    have hdcover : d ∈ F₁ ∪ F₂ := hsplit.cover ▸ hd.1
    rcases hdcover with hd₁ | hd₂
    · exact ⟨hd₁, fun he => hnab (he ▸ hadj.symm)⟩
    · exact (hsplit.separated ⟨hsplit.a_mem, hab⟩ ⟨hd₂, fun he => hnab (he ▸ hadj.symm)⟩
        hadj.symm).elim
  have right_of_adj_y₁ : ∀ {d : V}, d ∈ F \ {a} → G.Adj d y₁ → d ∈ F₂ \ {b} := fun {d} hd hadj => by
    have hdcover : d ∈ F₁ ∪ F₂ := hsplit.cover ▸ hd.1
    rcases hdcover with hd₁ | hd₂
    · have hm : d ∈ {f ∈ F₁ | G.Adj y₁ f} := ⟨hd₁, hadj.symm⟩
      rw [hy₁F₁] at hm; exact (hd.2 hm).elim
    · exact ⟨hd₂, fun he => hy₁b (he ▸ hadj.symm)⟩
  rcases reflection_or_two_neighbours_of_catches G hG {a, a₀, y₁} hT ((F \ {a}) ∪ {y₂}) hcatch
    with ⟨c₁, c₂, c₃, d₁, d₂, d₃, hTeq, hDsub, href⟩ | ⟨d, hdD, hdcard⟩
  · have haT : a ∈ ({c₁, c₂, c₃} : Set V) := by rw [← hTeq]; simp
    have hy₁T : y₁ ∈ ({c₁, c₂, c₃} : Set V) := by rw [← hTeq]; simp
    obtain ⟨da, hdaB, dy, hdyB, hada, hy₁dy, hdady⟩ := reflectionPair href haT hy₁T hy₁a.ne.symm
    have hdaF : da ∈ F \ {a} :=
      (hDsub hdaB).elim id fun h => (hy₂a ((h : da = y₂) ▸ hada.symm)).elim
    have hdyF : dy ∈ F \ {a} := (hDsub hdyB).elim id fun h => (hy₁y₂ ((h : dy = y₂) ▸ hy₁dy)).elim
    exact hsplit.separated (left_of_adj_a hdaF hada.symm) (right_of_adj_y₁ hdyF hy₁dy.symm) hdady
  · have hle := ncard_neighbor_inter_triangle_le_one ha₀F hsplit hy₁y₂ hy₂a left_of_adj_a
      right_of_adj_y₁ hdD
    omega

/-- Restricting a unique-neighbour equation to a subset containing that neighbour preserves it. -/
private theorem unique_neighbor_restrict (G : SimpleGraph V) (F S : Set V)
    (x a : V) (hSF : S ⊆ F) (haS : a ∈ S)
    (h : {f ∈ F | G.Adj x f} = {a}) :
    {f ∈ S | G.Adj x f} = {a} := by
  ext f
  constructor
  · intro hf
    have : f ∈ {z ∈ F | G.Adj x z} := ⟨hSF hf.1, hf.2⟩
    rw [h] at this
    exact this
  · intro hf
    have hfa : f = a := hf
    subst f
    have haFull : a ∈ {z ∈ F | G.Adj x z} := by rw [h]; simp
    exact ⟨haS, haFull.2⟩

/-- Handles the case where `F \ {b}` is disconnected by splitting `F` at `b` and applying the
two-sided strip lemma on the `a`-side. -/
private theorem disconnectedCase [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) :
    ∃ y ∈ Y, VertexAnticomplete G y (F \ {a}) := by
  have := Fintype.ofFinite V
  classical
  have hab : a ≠ b := isPathFrom_ends_ne ⟨hpath, rfl, rfl⟩ (by simp [pathLength])
  obtain ⟨F₁, F₂, hs⟩ := componentSplit G F a b hF ha hb hab hFa
  have hF₁Y : Disjoint F₁ Y := Set.disjoint_of_subset_left hs.left_subset hFY
  have ha₀out : a₀ ∉ F₁ ∪ Y := fun h => ha₀ (h.elim (fun h => Or.inl (hs.left_subset h)) Or.inr)
  have hb₀out : b₀ ∉ F₁ ∪ Y := fun h => hb₀ (h.elim (fun h => Or.inl (hs.left_subset h)) Or.inr)
  have ha₀F₁ : {f ∈ F₁ | G.Adj a₀ f} = {a} :=
    unique_neighbor_restrict G F F₁ a₀ a hs.left_subset hs.a_mem ha₀F
  have hb₀F₁ : {f ∈ F₁ | G.Adj b₀ f} = {b} :=
    unique_neighbor_restrict G F F₁ b₀ b hs.left_subset hs.b_mem_left hb₀F
  have h172 := anticomplete_or_opposite_pair_of_strip G hG F₁ Y
    hF₁Y hs.left_connected hY a₀ b₀ a b ha₀out hb₀out hs.a_mem
    hs.b_mem_left hpath ha₀Y hb₀Y haY hbY ha₀F₁ hb₀F₁
    hs.left_without_a_connected hs.left_without_b_connected
  rcases h172 with ⟨y, hyY, hyF₁⟩ | ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁y₂, hy₁F₁, hy₂F₁⟩
  · refine ⟨y, hyY, fun f hf hadj => ?_⟩
    have hfF : f ∈ F := hf.1
    rw [hs.cover] at hfF
    rcases hfF with hf₁ | hf₂
    · exact hyF₁ f hf₁ hadj
    · exact outsideNeighborContradictsLink G hG F Y F₁ F₂ hFY
        a₀ b₀ a b ha₀ hb₀ hb hpath ha₀Y hb₀Y ha₀F hb₀F hs y hyY hyF₁ ⟨f, hf₂, hadj⟩
  · refine ⟨y₁, hy₁Y, fun f hf hadj => ?_⟩
    have hfF : f ∈ F := hf.1
    rw [hs.cover] at hfF
    rcases hfF with hf₁ | hf₂
    · have hm : f ∈ {z ∈ F₁ | G.Adj y₁ z} := ⟨hf₁, hadj⟩
      rw [hy₁F₁] at hm; exact hf.2 hm
    · exact outsideNeighborContradictsCatch G hG F Y F₁ F₂ hFY hF
        a₀ b₀ a b ha₀ ha hb hFa hpath ha₀Y ha₀F hs
        y₁ y₂ hy₁Y hy₂Y hy₁y₂ hy₁F₁ hy₂F₁ ⟨f, hf₂, hadj⟩

/-- Let `G` be in `F₇`. Let `F` and `Y` be disjoint, with `F` connected and `Y` anticonnected. Let
`a-a₀-b₀-b` be a path with `a, b ∈ F` and `a₀, b₀` outside `F ∪ Y`, such that `a₀, b₀` are
`Y`-complete, `a, b` are not, and the only neighbours of `a₀` and `b₀` in `F` are `a` and `b`. If `F
\ {a}` is connected, then some vertex of `Y` has no neighbour in `F \ {a}`. -/
theorem exists_vertex_anticomplete_deleted [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) :
    ∃ y ∈ Y, VertexAnticomplete G y (F \ {a}) := by
  have := Fintype.ofFinite V
  classical
  by_cases hFb : ConnectedSet G (F \ {b})
  · have h172 := anticomplete_or_opposite_pair_of_strip G hG F Y hFY hF hY
      a₀ b₀ a b ha₀ hb₀ ha hb hpath ha₀Y hb₀Y haY hbY ha₀F hb₀F hFa hFb
    rcases h172 with ⟨y, hyY, hyF⟩ | ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁y₂, hy₁F, hy₂F⟩
    · exact ⟨y, hyY, fun f hf => hyF f hf.1⟩
    · refine ⟨y₁, hy₁Y, fun f hf hadj => ?_⟩
      have hm : f ∈ {z ∈ F | G.Adj y₁ z} := ⟨hf.1, hadj⟩
      rw [hy₁F] at hm; exact hf.2 hm
  · exact disconnectedCase G hG F Y hFY hF hY a₀ b₀ a b ha₀ hb₀ ha hb hpath
      ha₀Y hb₀Y haY hbY ha₀F hb₀F hFa

end PaperLib.PerfectGraph
