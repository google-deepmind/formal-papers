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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.NoLongAntihole.TriangleOnHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A connected set seen by two of three complete sets

Let `G` be in `F₁₁` with no balanced skew partition, and let `X₁, X₂, X₃` be disjoint, nonempty and
anticonnected sets that are pairwise complete. Let `F` be a connected set outside them such that,
for two of the three sets, every vertex of the set has a neighbour in `F`. This file shows that some
vertex of `F` is complete to two of the three sets. Take a counterexample with `X₁ ∪ X₂ ∪ X₃ ∪ F` as
small as possible. Two cases are treated, according to whether `F` has vertices complete to two
different sets. In each case, short paths in `F` and antipaths through the sets give a hole with a
vertex adjacent to two adjacent vertices of it, or an antipath of length four. The result on
triangles on holes forbids both.

## Main results

* `exists_vertex_complete_to_two_of_neighbours`: a vertex complete to two of the sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.7)
-/

public section

namespace PaperLib.PerfectGraph

/-! ### The hypothesis and the conclusion, packaged -/

variable {V : Type*}

/-- Every member of `X` has a neighbour in `F`. -/
private def Nbrs (G : SimpleGraph V) (X F : Set V) : Prop := ∀ x ∈ X, ∃ f ∈ F, G.Adj x f

/-- For at least two of the three sets `Xᵢ`, every member of `Xᵢ` has a neighbour in `F`. -/
private def TwoOf (G : SimpleGraph V) (X₁ X₂ X₃ F : Set V) : Prop :=
  (Nbrs G X₁ F ∧ Nbrs G X₂ F) ∨ (Nbrs G X₁ F ∧ Nbrs G X₃ F) ∨ (Nbrs G X₂ F ∧ Nbrs G X₃ F)

private def Hyp (G : SimpleGraph V) (X₁ X₂ X₃ F : Set V) : Prop :=
  Disjoint X₁ X₂ ∧ Disjoint X₁ X₃ ∧ Disjoint X₂ X₃ ∧
  X₁.Nonempty ∧ X₂.Nonempty ∧ X₃.Nonempty ∧
  AnticonnectedSet G X₁ ∧ AnticonnectedSet G X₂ ∧ AnticonnectedSet G X₃ ∧
  G.IsCompleteBetween X₁ X₂ ∧ G.IsCompleteBetween X₁ X₃ ∧ G.IsCompleteBetween X₂ X₃ ∧
  F ⊆ (X₁ ∪ X₂ ∪ X₃)ᶜ ∧ ConnectedSet G F ∧ TwoOf G X₁ X₂ X₃ F

/-- The conclusion of 24.7. -/
private def Concl (G : SimpleGraph V) (X₁ X₂ X₃ F : Set V) : Prop :=
  ∃ f ∈ F, (VertexComplete G f X₁ ∧ VertexComplete G f X₂) ∨
    (VertexComplete G f X₁ ∧ VertexComplete G f X₃) ∨
    (VertexComplete G f X₂ ∧ VertexComplete G f X₃)

/-! ### The symmetry of `Hyp` and `Concl` in the three indices -/

private theorem union3_swap12 (A B C : Set V) : B ∪ A ∪ C = A ∪ B ∪ C := by
  ext z; simp only [Set.mem_union]; tauto

private theorem union3_swap23 (A B C : Set V) : A ∪ C ∪ B = A ∪ B ∪ C := by
  ext z; simp only [Set.mem_union]; tauto

private theorem union4_swap12 (A B C D : Set V) : B ∪ A ∪ C ∪ D = A ∪ B ∪ C ∪ D := by
  ext z; simp only [Set.mem_union]; tauto

private theorem union4_swap23 (A B C D : Set V) : A ∪ C ∪ B ∪ D = A ∪ B ∪ C ∪ D := by
  ext z; simp only [Set.mem_union]; tauto

private theorem hyp_swap12 {G : SimpleGraph V} {A B C D : Set V} (h : Hyp G A B C D) :
    Hyp G B A C D := by
  obtain ⟨d12, d13, d23, n1, n2, n3, a1, a2, a3, c12, c13, c23, hsub, hconn, htwo⟩ := h
  refine ⟨d12.symm, d23, d13, n2, n1, n3, a2, a1, a3, c12.symm, c23, c13, ?_, hconn, ?_⟩
  · rw [union3_swap12]; exact hsub
  · rcases htwo with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h1, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h3⟩)

private theorem hyp_swap23 {G : SimpleGraph V} {A B C D : Set V} (h : Hyp G A B C D) :
    Hyp G A C B D := by
  obtain ⟨d12, d13, d23, n1, n2, n3, a1, a2, a3, c12, c13, c23, hsub, hconn, htwo⟩ := h
  refine ⟨d13, d12, d23.symm, n1, n3, n2, a1, a3, a2, c13, c12, c23.symm, ?_, hconn, ?_⟩
  · rw [union3_swap23]; exact hsub
  · rcases htwo with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr (Or.inr ⟨h3, h2⟩)

private theorem concl_swap12 {G : SimpleGraph V} {A B C D : Set V} (h : Concl G A B C D) :
    Concl G B A C D := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, by tauto⟩

private theorem concl_swap23 {G : SimpleGraph V} {A B C D : Set V} (h : Concl G A B C D) :
    Concl G A C B D := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, by tauto⟩

/-! ### Small list / antipath utilities -/

private theorem mem_tail_iff {l : List V} (hnd : l.Nodup) {x : V} (hx : l.head? = some x)
    {z : V} : z ∈ l.tail ↔ (z ∈ l ∧ z ≠ x) := by
  cases l with
  | nil => simp at hx
  | cons y t =>
      have hyx : y = x := by simpa using hx
      subst hyx
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.tail_cons]
      constructor
      · intro h
        refine ⟨List.mem_cons_of_mem _ h, ?_⟩
        rintro rfl
        exact hnd'.1 h
      · rintro ⟨h, hne⟩
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hne
        · exact h

private theorem exists_antipath_length_four {G : SimpleGraph V} {R : List V}
    (hR : IsAntipathList G R) (hlen : 5 ≤ R.length) :
    ∃ q : List V, IsAntipathList G q ∧ pathLength q = 4 := by
  refine ⟨List.take (4 - 0 + 1) (List.drop 0 R),
    isPathList_slice hR (by omega) (by omega), ?_⟩
  rw [pathLength.eq_1,
    length_slice R (i := 0) (j := 4) (by omega) (by omega)]

/-- A path whose two ends differ has at least two vertices. -/
private theorem two_le_length_of_ends_ne {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (huv : u ≠ v) : 2 ≤ p.length := by
  by_contra hlt
  have h1 : p.length = 1 := by
    have := path_length_pos hp.1
    omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
  rw [hx] at hp
  have h2 : x = u := by simpa using hp.2.1
  have h3 : x = v := by simpa using hp.2.2
  exact huv (h2.symm.trans h3)

/-! ### The two halves of the proof -/

/-- Some vertex `x₁ ∈ X₁` has `p₁` as its only neighbour in `F`. This is shown for a
counterexample whose `F` is exactly the vertex set of the path `q` from `a` to `b`, with `a`
being `A`-complete and `b` being `B`-complete.  Applied once at each end of the path (the second
time to `q.reverse`, with `A` and `B` interchanged). -/
private theorem front_end [Finite V] {G : SimpleGraph V} {A B C D : Set V}
    (hH : Hyp G A B C D) (hNo : ¬ Concl G A B C D)
    (hmin : ∀ Z₁ Z₂ Z₃ E : Set V, Hyp G Z₁ Z₂ Z₃ E → ¬ Concl G Z₁ Z₂ Z₃ E →
        (A ∪ B ∪ C ∪ D).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ E).ncard)
    {q : List V} {a b : V} (hq : IsPathFrom G q a b) (hab : a ≠ b)
    (hDeq : D = {z : V | z ∈ q})
    (hbB : VertexComplete G b B) :
    ∃ x ∈ A, ∀ f ∈ D, G.Adj x f → f = a := by
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  obtain ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23, hDsub, hDconn, htwo⟩ := hH
  have hnd : q.Nodup := path_nodup hq.1
  have hmemtail : ∀ z : V, z ∈ q.tail ↔ (z ∈ q ∧ z ≠ a) := fun z => mem_tail_iff hnd hq.2.1
  have hD'D : {z : V | z ∈ q.tail} ⊆ D := by
    intro z hz
    rw [hDeq]
    exact ((hmemtail z).mp hz).1
  have haD : a ∈ D := by rw [hDeq]; exact (isPathFrom_ends_mem hq).1
  have hbD : b ∈ D := by rw [hDeq]; exact (isPathFrom_ends_mem hq).2
  have haD' : a ∉ {z : V | z ∈ q.tail} := fun hz => ((hmemtail a).mp hz).2 rfl
  have hinD' : ∀ z ∈ D, z ≠ a → z ∈ {z : V | z ∈ q.tail} := by
    intro z hz hza
    rw [hDeq] at hz
    exact (hmemtail z).mpr ⟨hz, hza⟩
  have hqlen : 2 ≤ q.length := by
    by_contra hlt
    have h1 : q.length = 1 := by
      have := path_length_pos hq.1
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx] at hq
    have h2 : x = a := by simpa using hq.2.1
    have h3 : x = b := by simpa using hq.2.2
    exact hab (h2.symm.trans h3)
  have htailpath : IsPathList G q.tail := by
    have h := isPathList_drop hq.1 (k := 1) (by omega)
    rwa [List.drop_one] at h
  have hbD' : b ∈ {z : V | z ∈ q.tail} := hinD' b hbD hab.symm
  have hHyp' : Hyp G A B C {z : V | z ∈ q.tail} := by
    refine ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23,
      fun z hz => hDsub (hD'D hz),
      connectedSet_setOf_mem_of_isPathList htailpath, Or.inl ⟨?_, ?_⟩⟩
    · intro x hx
      obtain ⟨f, hfD, hadj, hfa⟩ := hcon x hx
      exact ⟨f, hinD' f hfD hfa, hadj⟩
    · intro x hx
      exact ⟨b, hbD', (hbB x hx).symm⟩
  have hNo' : ¬ Concl G A B C {z : V | z ∈ q.tail} := by
    rintro ⟨f, hf, hrest⟩
    exact hNo ⟨f, hD'D hf, hrest⟩
  have hle := hmin A B C {z : V | z ∈ q.tail} hHyp' hNo'
  have hstrict : (A ∪ B ∪ C ∪ {z : V | z ∈ q.tail}).ncard < (A ∪ B ∪ C ∪ D).ncard := by
    refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
    · intro w hw
      rcases hw with h | h
      · exact Or.inl h
      · exact Or.inr (hD'D h)
    · intro hsub
      rcases hsub (Or.inr haD) with h | h
      · exact hDsub haD h
      · exact haD' h
  omega

/-- The vertex set of a path minus one of its ends: `q.tail` is a path, and its vertices are
those of `q` other than the head. -/
private theorem tail_data {G : SimpleGraph V} {q : List V} {u v : V} (hq : IsPathFrom G q u v)
    (huv : u ≠ v) :
    IsPathList G q.tail ∧ (∀ z : V, z ∈ q.tail ↔ (z ∈ q ∧ z ≠ u)) := by
  have hnd : q.Nodup := path_nodup hq.1
  have hqlen : 2 ≤ q.length := two_le_length_of_ends_ne hq huv
  refine ⟨?_, fun z => mem_tail_iff hnd hq.2.1⟩
  have h := isPathList_drop hq.1 (k := 1) (by omega)
  rwa [List.drop_one] at h

/-- By minimality of `F`, a proper connected subset `D'` of `F` that still has
two of the three `Xᵢ` with all their vertices having neighbours in it contradicts minimality. -/
private theorem shrink_F [Finite V] {G : SimpleGraph V} {A B C D : Set V}
    (hH : Hyp G A B C D) (hNo : ¬ Concl G A B C D)
    (hmin : ∀ Z₁ Z₂ Z₃ E : Set V, Hyp G Z₁ Z₂ Z₃ E → ¬ Concl G Z₁ Z₂ Z₃ E →
        (A ∪ B ∪ C ∪ D).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ E).ncard)
    {D' : Set V} (hD'D : D' ⊆ D) {w : V} (hwD : w ∈ D) (hwD' : w ∉ D')
    (hconn : ConnectedSet G D') (htwo' : TwoOf G A B C D') : False := by
  have := Fintype.ofFinite V
  obtain ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23, hDsub, hDconn, htwo⟩ := hH
  have hHyp' : Hyp G A B C D' :=
    ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23,
      fun z hz => hDsub (hD'D hz), hconn, htwo'⟩
  have hNo' : ¬ Concl G A B C D' := by
    rintro ⟨g, hg, hrest⟩
    exact hNo ⟨g, hD'D hg, hrest⟩
  have hle := hmin A B C D' hHyp' hNo'
  have hstrict : (A ∪ B ∪ C ∪ D').ncard < (A ∪ B ∪ C ∪ D).ncard := by
    refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
    · intro z hz
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr (hD'D h)
    · intro hsub
      rcases hsub (Or.inr hwD) with h | h
      · exact hDsub hwD h
      · exact hwD' h
  omega

/-- By minimality of `X₁`, some vertex `f` of `F` is complete to two of `X₁ \ {x₁}`, `X₂`,
`X₃`: shrinking `X₁` gives a strictly smaller instance, which by minimality
is not a counterexample. -/
private theorem shrink_X1 [Finite V] {G : SimpleGraph V} {A B C D : Set V} (hH : Hyp G A B C D)
    (hmin : ∀ Z₁ Z₂ Z₃ E : Set V, Hyp G Z₁ Z₂ Z₃ E → ¬ Concl G Z₁ Z₂ Z₃ E →
        (A ∪ B ∪ C ∪ D).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ E).ncard)
    {A' : Set V} (hA'A : A' ⊆ A) {w : V} (hwA : w ∈ A) (hwA' : w ∉ A')
    (hne' : A'.Nonempty) (hanti' : AnticonnectedSet G A') (hnbr' : Nbrs G A' D) :
    Concl G A' B C D := by
  have := Fintype.ofFinite V
  by_contra hcon
  obtain ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23, hDsub, hDconn, htwo⟩ := hH
  have hBC : Nbrs G B D ∨ Nbrs G C D := by
    rcases htwo with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  have hHyp' : Hyp G A' B C D := by
    refine ⟨d12.mono_left hA'A, d13.mono_left hA'A, d23, hne', n2, n3, hanti', ac2, ac3,
      fun x hx => c12 (hA'A hx), fun x hx => c13 (hA'A hx), c23, ?_, hDconn, ?_⟩
    · intro z hz hmem
      refine hDsub hz ?_
      rcases hmem with h | h
      · rcases h with h | h
        · exact Or.inl (Or.inl (hA'A h))
        · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hBC with h | h
      · exact Or.inl ⟨hnbr', h⟩
      · exact Or.inr (Or.inl ⟨hnbr', h⟩)
  have hle := hmin A' B C D hHyp' hcon
  have hstrict : (A' ∪ B ∪ C ∪ D).ncard < (A ∪ B ∪ C ∪ D).ncard := by
    refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
    · intro z hz
      rcases hz with h | h
      · rcases h with h | h
        · rcases h with h | h
          · exact Or.inl (Or.inl (Or.inl (hA'A h)))
          · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · intro hsub
      have hw : w ∈ A' ∪ B ∪ C ∪ D := hsub (Or.inl (Or.inl (Or.inl hwA)))
      rcases hw with h | h
      · rcases h with h | h
        · rcases h with h | h
          · exact hwA' h
          · exact Set.disjoint_left.mp d12 hwA h
        · exact Set.disjoint_left.mp d13 hwA h
      · exact hDsub h (Or.inl (Or.inl hwA))
  omega

/-- A hole `x₂-x₁-p` with `x₃ ∈ C` complete to `{x₁, x₂}` forces `p` to have length one, so its
ends `a` and `b` are adjacent. -/
private theorem adj_ends_of_unique_nbrs [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {A B C D : Set V}
    (d13 : Disjoint A C) (d23 : Disjoint B C) (n3 : C.Nonempty)
    (c12 : G.IsCompleteBetween A B) (c13 : G.IsCompleteBetween A C)
    (c23 : G.IsCompleteBetween B C)
    (hDsub : D ⊆ (A ∪ B ∪ C)ᶜ) {p : List V} {a b x₁ x₂ : V}
    (hp : IsPathFrom G p a b) (hpD : ∀ z ∈ p, z ∈ D) (hab : a ≠ b)
    (haA : VertexComplete G a A) (hbB : VertexComplete G b B)
    (hx₁A : x₁ ∈ A) (hx₂B : x₂ ∈ B)
    (hx₁uniq : ∀ g ∈ D, G.Adj x₁ g → g = a) (hx₂uniq : ∀ g ∈ D, G.Adj x₂ g → g = b) :
    G.Adj a b := by
  have haD : a ∈ D := hpD a (isPathFrom_ends_mem hp).1
  have hbD : b ∈ D := hpD b (isPathFrom_ends_mem hp).2
  have hplen : 2 ≤ p.length := two_le_length_of_ends_ne hp hab
  have hx₁np : x₁ ∉ p := fun hz => hDsub (hpD x₁ hz) (Or.inl (Or.inl hx₁A))
  have hx₂np : x₂ ∉ p := fun hz => hDsub (hpD x₂ hz) (Or.inl (Or.inr hx₂B))
  have hadj_x₁a : G.Adj x₁ a := (haA x₁ hx₁A).symm
  have hadj_x₂b : G.Adj x₂ b := (hbB x₂ hx₂B).symm
  have hadj_x₁x₂ : G.Adj x₁ x₂ := c12 hx₁A hx₂B
  have hnadj_x₁b : ¬ G.Adj x₁ b := fun hadj => hab.symm (hx₁uniq b hbD hadj)
  have hnadj_x₂a : ¬ G.Adj x₂ a := fun hadj => hab (hx₂uniq a haD hadj)
  have hint₁ : ∀ z ∈ interior p, ¬ G.Adj x₁ z := fun z hz hadj => by
    rw [mem_interior_iff_of_pathFrom hp] at hz
    exact hz.2.1 (hx₁uniq z (hpD z hz.1) hadj)
  have hint₂ : ∀ z ∈ interior p, ¬ G.Adj x₂ z := fun z hz hadj => by
    rw [mem_interior_iff_of_pathFrom hp] at hz
    exact hz.2.2 (hx₂uniq z (hpD z hz.1) hadj)
  have hpne : p ≠ [] := path_ne_nil hp.1
  have hpl1 : 1 ≤ pathLength p := by rw [pathLength.eq_1]; omega
  have hhole : IsHoleList G (x₂ :: x₁ :: p) :=
    isHoleList_of_path_add_two_vertices hp hpl1 hadj_x₁a hadj_x₂b hadj_x₁x₂
      hx₁np hx₂np hnadj_x₁b hnadj_x₂a hint₁ hint₂
  obtain ⟨x₃, hx₃C⟩ := n3
  have hx₃notin : x₃ ∉ (x₂ :: x₁ :: p) := by
    intro hz
    rcases List.mem_cons.mp hz with h | hz1
    · exact Set.disjoint_left.mp d23 hx₂B (by rw [← h]; exact hx₃C)
    rcases List.mem_cons.mp hz1 with h | hz2
    · exact Set.disjoint_left.mp d13 hx₁A (by rw [← h]; exact hx₃C)
    · exact hDsub (hpD x₃ hz2) (Or.inr hx₃C)
  have hkey := (hole_triangle_and_no_antipath_of_length_four G hG hbsp).1 (x₂ :: x₁ :: p) hhole
    x₃ x₁ x₂ hx₃notin (by simp) (by simp)
    (c13 hx₁A hx₃C).symm (c23 hx₂B hx₃C).symm hadj_x₁x₂
  have hplen1 : pathLength p = 1 := by
    have h := hkey.1
    rw [holeLength_cons_cons x₁ x₂ hpne] at h
    omega
  exact isPathFrom_ends_adj_of_length_one hp hplen1

/-- Adjacent `a, b ∈ D` with `a` complete to `A`, `b` complete to `B`, neither complete to `C`,
and nonadjacent opposite vertices `x₁ ∈ A`, `x₂ ∈ B` produce an antipath of length at least four. -/
private theorem false_of_adj_complete_pair [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {A B C D : Set V}
    (d12 : Disjoint A B) (d13 : Disjoint A C) (d23 : Disjoint B C)
    (ac3 : AnticonnectedSet G C)
    (c12 : G.IsCompleteBetween A B) (c13 : G.IsCompleteBetween A C)
    (c23 : G.IsCompleteBetween B C)
    (hDsub : D ⊆ (A ∪ B ∪ C)ᶜ) {a b x₁ x₂ : V}
    (haD : a ∈ D) (hbD : b ∈ D) (hab : a ≠ b) (hadjab : G.Adj a b)
    (haA : VertexComplete G a A) (hbB : VertexComplete G b B)
    (haC : ∃ c ∈ C, ¬ G.Adj a c) (hbC : ∃ c ∈ C, ¬ G.Adj b c)
    (hx₁A : x₁ ∈ A) (hx₂B : x₂ ∈ B)
    (hnadj_x₁b : ¬ G.Adj x₁ b) (hnadj_x₂a : ¬ G.Adj x₂ a) : False := by
  have haNC : a ∉ C := fun h => hDsub haD (Or.inr h)
  have hbNC : b ∉ C := fun h => hDsub hbD (Or.inr h)
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in ac3 haNC hbNC haC hbC
  have hQ' : IsPathFrom Gᶜ Q a b := hQ
  have hQlen : 2 ≤ pathLength Q := by
    have h2 : 2 ≤ Q.length := two_le_length_of_ends_ne hQ' hab
    have hne1 : pathLength Q ≠ 1 := fun h1 =>
      (isPathFrom_ends_adj_of_length_one hQ' h1).2 hadjab
    have hpl : pathLength Q = Q.length - 1 := pathLength.eq_1 Q
    omega
  have hQmem : ∀ z ∈ Q, z = a ∨ z = b ∨ z ∈ C := by
    intro z hz
    by_cases hza : z = a
    · exact Or.inl hza
    by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    · exact Or.inr (Or.inr (hQint z ((mem_interior_iff_of_pathFrom hQ').mpr ⟨hz, hza, hzb⟩)))
  have hQrev : IsPathFrom Gᶜ Q.reverse b a := isPathFrom_reverse hQ'
  have hx₁NC : x₁ ∉ C := Set.disjoint_left.mp d13 hx₁A
  have hx₂NC : x₂ ∉ C := Set.disjoint_left.mp d23 hx₂B
  have hx₁ne_a : x₁ ≠ a := fun h => hDsub haD (Or.inl (Or.inl (by rw [← h]; exact hx₁A)))
  have hx₁ne_b : x₁ ≠ b := fun h => hDsub hbD (Or.inl (Or.inl (by rw [← h]; exact hx₁A)))
  have hx₂ne_a : x₂ ≠ a := fun h => hDsub haD (Or.inl (Or.inr (by rw [← h]; exact hx₂B)))
  have hx₂ne_b : x₂ ≠ b := fun h => hDsub hbD (Or.inl (Or.inr (by rw [← h]; exact hx₂B)))
  have hx₁nQ : x₁ ∉ Q.reverse := fun hz => by
    rcases hQmem x₁ (List.mem_reverse.mp hz) with h | h | h
    · exact hx₁ne_a h
    · exact hx₁ne_b h
    · exact hx₁NC h
  have hx₂nQ : x₂ ∉ Q.reverse := fun hz => by
    rcases hQmem x₂ (List.mem_reverse.mp hz) with h | h | h
    · exact hx₂ne_a h
    · exact hx₂ne_b h
    · exact hx₂NC h
  have hR : IsPathFrom Gᶜ (x₁ :: (Q.reverse ++ [x₂])) x₁ x₂ := by
    refine isPathFrom_cons_concat hQrev ⟨hx₁ne_b, hnadj_x₁b⟩ ⟨hx₂ne_a, hnadj_x₂a⟩
      (fun h => h.2 (c12 hx₁A hx₂B))
      (fun h => (Set.disjoint_left.mp d12 hx₁A) (by rw [h]; exact hx₂B)) hx₁nQ hx₂nQ ?_ ?_
    · intro z hz hzb hadj
      rcases hQmem z (List.mem_reverse.mp hz) with h | h | h
      · exact hadj.2 (by rw [h]; exact (haA x₁ hx₁A).symm)
      · exact hzb h
      · exact hadj.2 (c13 hx₁A h)
    · intro z hz hza hadj
      rcases hQmem z (List.mem_reverse.mp hz) with h | h | h
      · exact hza h
      · exact hadj.2 (by rw [h]; exact (hbB x₂ hx₂B).symm)
      · exact hadj.2 (c23 hx₂B h)
  have hRlen : 5 ≤ (x₁ :: (Q.reverse ++ [x₂])).length := by
    rw [length_cons_append_singleton, List.length_reverse]
    have hpl : pathLength Q = Q.length - 1 := pathLength.eq_1 Q
    omega
  exact (hole_triangle_and_no_antipath_of_length_four G hG hbsp).2
    (exists_antipath_length_four hR.1 hRlen)

/-- Handles the case where `D` contains both an `A`-complete vertex and a `B`-complete vertex. -/
private theorem case_A [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    {A B C D : Set V} (hH : Hyp G A B C D) (hNo : ¬ Concl G A B C D)
    (hmin : ∀ Z₁ Z₂ Z₃ E : Set V, Hyp G Z₁ Z₂ Z₃ E → ¬ Concl G Z₁ Z₂ Z₃ E →
        (A ∪ B ∪ C ∪ D).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ E).ncard)
    (hcA : ∃ f ∈ D, VertexComplete G f A) (hcB : ∃ f ∈ D, VertexComplete G f B) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23, hDsub, hDconn, htwo⟩ := hH
  have hHfull : Hyp G A B C D :=
    ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23, hDsub, hDconn, htwo⟩
  obtain ⟨f₀, hf₀D, hf₀A⟩ := hcA
  obtain ⟨f₁, hf₁D, hf₁B⟩ := hcB
  obtain ⟨p₀, hp₀, hp₀D⟩ := exists_isPathFrom_of_connected hDconn hf₀D hf₁D
  obtain ⟨⟨p, a, b⟩, hspec, -⟩ :=
    exists_min_nat
      (fun t : List V × V × V =>
        IsPathFrom G t.1 t.2.1 t.2.2 ∧ VertexComplete G t.2.1 A ∧ VertexComplete G t.2.2 B ∧
          ∀ z ∈ t.1, z ∈ D)
      (fun t : List V × V × V => t.1.length)
      ⟨(p₀, f₀, f₁), hp₀, hf₀A, hf₁B, hp₀D⟩
  obtain ⟨hp, haA, hbB, hpD⟩ : IsPathFrom G p a b ∧ VertexComplete G a A ∧
      VertexComplete G b B ∧ ∀ z ∈ p, z ∈ D := hspec
  have haD : a ∈ D := hpD a (isPathFrom_ends_mem hp).1
  have hbD : b ∈ D := hpD b (isPathFrom_ends_mem hp).2
  have hab : a ≠ b := by
    rintro rfl
    exact hNo ⟨a, haD, Or.inl ⟨haA, hbB⟩⟩
  have hDeq : D = {z : V | z ∈ p} := by
    refine Set.Subset.antisymm ?_ hpD
    by_contra hsub
    obtain ⟨z₀, hz₀D, hz₀p⟩ := Set.not_subset.mp hsub
    have hpDsub : {z : V | z ∈ p} ⊆ D := hpD
    exact shrink_F hHfull hNo hmin hpDsub hz₀D hz₀p
      (connectedSet_setOf_mem_of_isPathList hp.1)
      (Or.inl ⟨fun x hx => ⟨a, (isPathFrom_ends_mem hp).1, (haA x hx).symm⟩,
        fun x hx => ⟨b, (isPathFrom_ends_mem hp).2, (hbB x hx).symm⟩⟩)
  obtain ⟨x₁, hx₁A, hx₁uniq⟩ := front_end hHfull hNo hmin hp hab hDeq hbB
  have hrevmem : {z : V | z ∈ p.reverse} = {z : V | z ∈ p} := by ext z; simp
  obtain ⟨x₂, hx₂B, hx₂uniq⟩ :=
    front_end (hyp_swap12 hHfull) (fun hc => hNo (concl_swap12 hc))
      (fun Z₁ Z₂ Z₃ E hz1 hz2 => by rw [union4_swap12]; exact hmin Z₁ Z₂ Z₃ E hz1 hz2)
      (isPathFrom_reverse hp) hab.symm (by rw [hDeq, ← hrevmem]) haA
  have hadjab := adj_ends_of_unique_nbrs hG hbsp d13 d23 n3 c12 c13 c23 hDsub
    hp hpD hab haA hbB hx₁A hx₂B hx₁uniq hx₂uniq
  have haC : ∃ c ∈ C, ¬ G.Adj a c := by
    by_contra hc; push Not at hc
    exact hNo ⟨a, haD, Or.inr (Or.inl ⟨haA, hc⟩)⟩
  have hbC : ∃ c ∈ C, ¬ G.Adj b c := by
    by_contra hc; push Not at hc
    exact hNo ⟨b, hbD, Or.inr (Or.inr ⟨hbB, hc⟩)⟩
  exact false_of_adj_complete_pair hG hbsp d12 d13 d23 ac3 c12 c13 c23 hDsub
    haD hbD hab hadjab haA hbB haC hbC hx₁A hx₂B
    (fun hadj => hab.symm (hx₁uniq b hbD hadj))
    (fun hadj => hab (hx₂uniq a haD hadj))

/-- When `D` is a minimal path `P` from `u` to `v` and `u` is complete to `(A \ {x}) ∪ C`, the only
neighbour of `x` in `D` is `v`. -/
private theorem unique_nbr_at_other_end [Finite V] {G : SimpleGraph V} {A B C D : Set V}
    (hH : Hyp G A B C D) (hNo : ¬ Concl G A B C D)
    (hmin : ∀ Z₁ Z₂ Z₃ E : Set V, Hyp G Z₁ Z₂ Z₃ E → ¬ Concl G Z₁ Z₂ Z₃ E →
        (A ∪ B ∪ C ∪ D).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ E).ncard)
    {P : List V} {u v x : V} (hP : IsPathFrom G P u v) (huv : u ≠ v)
    (hDeq : D = {z : V | z ∈ P}) (huD : u ∈ D) (hvD : v ∈ D)
    (huA : VertexComplete G u (A \ {x})) (huC : VertexComplete G u C) :
    ∀ g ∈ D, G.Adj x g → g = v := by
  obtain ⟨hPrevtail, hPrevmem⟩ := tail_data (isPathFrom_reverse hP) huv.symm
  have hDvsub : {z : V | z ∈ P.reverse.tail} ⊆ D := fun z hz => by
    rw [hDeq]; exact List.mem_reverse.mp ((hPrevmem z).mp hz).1
  have hvnin : v ∉ {z : V | z ∈ P.reverse.tail} := fun hz => ((hPrevmem v).mp hz).2 rfl
  have hinDv : ∀ z ∈ D, z ≠ v → z ∈ {z : V | z ∈ P.reverse.tail} := fun z hz hzv => by
    rw [hDeq] at hz; exact (hPrevmem z).mpr ⟨List.mem_reverse.mpr hz, hzv⟩
  have huin : u ∈ {z : V | z ∈ P.reverse.tail} := hinDv u huD huv
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hgD, hadj, hgv⟩ := hcon
  refine shrink_F hH hNo hmin hDvsub hvD hvnin
    (connectedSet_setOf_mem_of_isPathList hPrevtail) (Or.inr (Or.inl ⟨?_, ?_⟩))
  · intro y hy
    by_cases hyx : y = x
    · exact ⟨g, hinDv g hgD hgv, by rw [hyx]; exact hadj⟩
    · exact ⟨u, huin, (huA y ⟨hy, hyx⟩).symm⟩
  · exact fun y hy => ⟨u, huin, (huC y hy).symm⟩

/-- An antipath in `A` between `x₁` and `x₁'` has length one when `f ∈ D` is complete to
`A \ {x₁}` and nonadjacent to `x₁` and to some vertex of `B`. -/
private theorem not_adj_of_antipath_extension [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {A B C D : Set V}
    (d12 : Disjoint A B) (ac1 : AnticonnectedSet G A) (c12 : G.IsCompleteBetween A B)
    (hDsub : D ⊆ (A ∪ B ∪ C)ᶜ) {x₁ x₁' f : V}
    (hx₁A : x₁ ∈ A) (hx₁'A : x₁' ∈ A) (hx₁ne : x₁ ≠ x₁')
    (hfD : f ∈ D) (hfA1 : VertexComplete G f (A \ {x₁}))
    (hnadj_f_x₁ : ¬ G.Adj f x₁) (hnoB : ¬ ∃ g ∈ D, VertexComplete G g B) :
    ¬ G.Adj x₁ x₁' := by
  obtain ⟨Q, hQ, hQA⟩ := exists_isAntipathFrom_of_anticonnected ac1 hx₁A hx₁'A
  have hQ' : IsPathFrom Gᶜ Q x₁ x₁' := hQ
  obtain ⟨xb, hxbB, hxbf⟩ : ∃ x ∈ B, ¬ G.Adj f x := by
    by_contra hc; push Not at hc; exact hnoB ⟨f, hfD, hc⟩
  have hfnQ : f ∉ Q := fun hz => hDsub hfD (Or.inl (Or.inl (hQA f hz)))
  have hR1 : IsPathFrom Gᶜ (f :: Q) f x₁' := by
    refine isPathFrom_cons hQ' ⟨?_, hnadj_f_x₁⟩ hfnQ ?_
    · exact fun h => hDsub hfD (Or.inl (Or.inl (by rw [h]; exact hx₁A)))
    · intro z hz hzx₁ hadj; exact hadj.2 (hfA1 z ⟨hQA z hz, hzx₁⟩)
  have hxbnQ : xb ∉ (f :: Q) := fun hz => by
    rcases List.mem_cons.mp hz with h | h
    · exact hDsub hfD (Or.inl (Or.inr (by rw [← h]; exact hxbB)))
    · exact Set.disjoint_left.mp d12 (hQA xb h) hxbB
  have hR : IsPathFrom Gᶜ (xb :: (f :: Q)) xb x₁' := by
    refine isPathFrom_cons hR1 ⟨?_, fun hadj => hxbf hadj.symm⟩ hxbnQ ?_
    · exact fun h => hDsub hfD (Or.inl (Or.inr (by rw [← h]; exact hxbB)))
    · intro z hz hzf hadj
      rcases List.mem_cons.mp hz with h | h
      · exact hzf h
      · exact hadj.2 (c12 (hQA z h) hxbB).symm
  have hQlen1 : pathLength Q = 1 := by
    have hpl : pathLength Q = Q.length - 1 := pathLength.eq_1 Q
    have h2 : 2 ≤ Q.length := two_le_length_of_ends_ne hQ' hx₁ne
    by_contra hne
    have hRlen : 5 ≤ (xb :: (f :: Q)).length := by simp only [List.length_cons]; omega
    exact (hole_triangle_and_no_antipath_of_length_four G hG hbsp).2
      (exists_antipath_length_four hR.1 hRlen)
  exact (isPathFrom_ends_adj_of_length_one hQ' hQlen1).2

/-- Contradiction in `case_B` when the chosen vertex `x₂ ∈ B` is adjacent to `f`. -/
private theorem case_B_adj_branch [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {A B C D : Set V}
    (d12 : Disjoint A B) (c12 : G.IsCompleteBetween A B) (hDsub : D ⊆ (A ∪ B ∪ C)ᶜ)
    {P : List V} {f f' x₁ x₁' x₂ : V}
    (hP : IsPathFrom G P f f') (hPlen : 2 ≤ P.length) (hDeq : D = {z : V | z ∈ P})
    (hx₁A : x₁ ∈ A) (hx₁'A : x₁' ∈ A) (hx₁ne : x₁ ≠ x₁') (hx₂B : x₂ ∈ B)
    (hx₁f' : G.Adj x₁ f') (hx₁'f : G.Adj x₁' f) (hnadj_x₁x₁' : ¬ G.Adj x₁ x₁')
    (hx₁uniq : ∀ g ∈ D, G.Adj x₁ g → g = f') (hx₁'uniq : ∀ g ∈ D, G.Adj x₁' g → g = f)
    (hx₂no : ∀ g ∈ D, g ≠ f → ¬ G.Adj x₂ g) (hadjx₂f : G.Adj x₂ f) : False := by
  have hfP : f ∈ P := (isPathFrom_ends_mem hP).1
  have hx₁nP : x₁ ∉ P := fun hz => hDsub (by rw [hDeq]; exact hz) (Or.inl (Or.inl hx₁A))
  have houter : IsPathFrom G (P ++ [x₁]) f x₁ := by
    refine isPathFrom_concat hP hx₁f' hx₁nP fun z hz hzf' hadj =>
      hzf' (hx₁uniq z (by rw [hDeq]; exact hz) hadj)
  have houterlen : 2 ≤ pathLength (P ++ [x₁]) := by
    rw [pathLength.eq_1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hx₂nout : x₂ ∉ (P ++ [x₁]) := fun hz => by
    rcases List.mem_append.mp hz with h | h
    · exact hDsub (by rw [hDeq]; exact h) (Or.inl (Or.inr hx₂B))
    · exact Set.disjoint_left.mp d12 (by rw [List.mem_singleton.mp h]; exact hx₁A) hx₂B
  have hwint2 : ∀ z ∈ interior (P ++ [x₁]), ¬ G.Adj x₂ z := fun z hz hadj => by
    rw [mem_interior_iff_of_pathFrom houter] at hz
    obtain ⟨hzmem, hzf, hzx₁⟩ := hz
    rcases List.mem_append.mp hzmem with h | h
    · exact hx₂no z (by rw [hDeq]; exact h) hzf hadj
    · exact hzx₁ (List.mem_singleton.mp h)
  have hhole2 : IsHoleList G (x₂ :: (P ++ [x₁])) :=
    isHoleList_of_path_add_vertex houter houterlen hadjx₂f (c12 hx₁A hx₂B).symm hx₂nout hwint2
  have hx₁'nin : x₁' ∉ (x₂ :: (P ++ [x₁])) := fun hz => by
    rcases List.mem_cons.mp hz with h | h
    · exact Set.disjoint_left.mp d12 hx₁'A (by rw [h]; exact hx₂B)
    rcases List.mem_append.mp h with h2 | h2
    · exact hDsub (by rw [hDeq]; exact h2) (Or.inl (Or.inl hx₁'A))
    · exact hx₁ne (List.mem_singleton.mp h2).symm
  have hkey2 := (hole_triangle_and_no_antipath_of_length_four G hG hbsp).1 (x₂ :: (P ++ [x₁]))
    hhole2 x₁' f x₂ hx₁'nin (List.mem_cons_of_mem _ (List.mem_append_left _ hfP))
    List.mem_cons_self hx₁'f (c12 hx₁'A hx₂B) hadjx₂f.symm
  obtain ⟨c₀, hc₀mem, hc₀f, hc₀x₂, hc₀adj⟩ := hkey2.2
  rcases List.mem_cons.mp hc₀mem with h | h
  · exact hc₀x₂ h
  rcases List.mem_append.mp h with h2 | h2
  · exact hc₀f (hx₁'uniq c₀ (by rw [hDeq]; exact h2) hc₀adj)
  · have hc : c₀ = x₁ := List.mem_singleton.mp h2
    exact hnadj_x₁x₁' (by rw [← hc]; exact hc₀adj.symm)

/-- Contradiction in `case_B` when the chosen vertex `x₂ ∈ B` is anticomplete to `D`. -/
private theorem case_B_nadj_branch [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {A B C D : Set V}
    (d12 : Disjoint A B) (d13 : Disjoint A C) (d23 : Disjoint B C) (n3 : C.Nonempty)
    (c12 : G.IsCompleteBetween A B) (c13 : G.IsCompleteBetween A C)
    (c23 : G.IsCompleteBetween B C)
    (hDsub : D ⊆ (A ∪ B ∪ C)ᶜ) {P : List V} {f f' x₁ x₁' x₂ : V}
    (hP : IsPathFrom G P f f') (hPlen : 2 ≤ P.length) (hDeq : D = {z : V | z ∈ P})
    (hx₁A : x₁ ∈ A) (hx₁'A : x₁' ∈ A) (hx₁ne : x₁ ≠ x₁') (hx₂B : x₂ ∈ B)
    (hx₁f' : G.Adj x₁ f') (hx₁'f : G.Adj x₁' f) (hnadj_x₁x₁' : ¬ G.Adj x₁ x₁')
    (hx₁uniq : ∀ g ∈ D, G.Adj x₁ g → g = f') (hx₁'uniq : ∀ g ∈ D, G.Adj x₁' g → g = f)
    (hx₂noD : ∀ g ∈ D, ¬ G.Adj x₂ g) : False := by
  obtain ⟨x₃, hx₃C⟩ := n3
  have hPrev : IsPathFrom G P.reverse f' f := isPathFrom_reverse hP
  have hx₁nP : x₁ ∉ P.reverse := fun hz =>
    hDsub (by rw [hDeq]; exact List.mem_reverse.mp hz) (Or.inl (Or.inl hx₁A))
  have hx₁'nP : x₁' ∉ P.reverse := fun hz =>
    hDsub (by rw [hDeq]; exact List.mem_reverse.mp hz) (Or.inl (Or.inl hx₁'A))
  have hinner : IsPathFrom G (x₁ :: (P.reverse ++ [x₁'])) x₁ x₁' := by
    refine isPathFrom_cons_concat hPrev hx₁f' hx₁'f hnadj_x₁x₁' hx₁ne hx₁nP hx₁'nP ?_ ?_
    · intro z hz hzf' hadj
      exact hzf' (hx₁uniq z (by rw [hDeq]; exact List.mem_reverse.mp hz) hadj)
    · intro z hz hzf hadj
      exact hzf (hx₁'uniq z (by rw [hDeq]; exact List.mem_reverse.mp hz) hadj)
  have hinnerlen : 2 ≤ pathLength (x₁ :: (P.reverse ++ [x₁'])) := by
    rw [pathLength_cons_append_singleton, List.length_reverse]; omega
  have hx₂nin : x₂ ∉ (x₁ :: (P.reverse ++ [x₁'])) := fun hz => by
    rcases mem_cons_append_singleton.mp hz with h | h | h
    · exact Set.disjoint_left.mp d12 (by rw [h]; exact hx₁A) hx₂B
    · exact hDsub (by rw [hDeq]; exact List.mem_reverse.mp h) (Or.inl (Or.inr hx₂B))
    · exact Set.disjoint_left.mp d12 (by rw [h]; exact hx₁'A) hx₂B
  have hwint : ∀ z ∈ interior (x₁ :: (P.reverse ++ [x₁'])), ¬ G.Adj x₂ z := fun z hz hadj => by
    rw [mem_interior_iff_of_pathFrom hinner] at hz
    obtain ⟨hzmem, hz1, hz2⟩ := hz
    rcases mem_cons_append_singleton.mp hzmem with h | h | h
    · exact hz1 h
    · exact hx₂noD z (by rw [hDeq]; exact List.mem_reverse.mp h) hadj
    · exact hz2 h
  have hhole : IsHoleList G (x₂ :: (x₁ :: (P.reverse ++ [x₁']))) :=
    isHoleList_of_path_add_vertex hinner hinnerlen (c12 hx₁A hx₂B).symm (c12 hx₁'A hx₂B).symm
      hx₂nin hwint
  have hx₃nin : x₃ ∉ (x₂ :: (x₁ :: (P.reverse ++ [x₁']))) := fun hz => by
    rcases List.mem_cons.mp hz with h | h1
    · exact Set.disjoint_left.mp d23 hx₂B (by rw [← h]; exact hx₃C)
    rcases mem_cons_append_singleton.mp h1 with h | h | h
    · exact Set.disjoint_left.mp d13 hx₁A (by rw [← h]; exact hx₃C)
    · exact hDsub (by rw [hDeq]; exact List.mem_reverse.mp h) (Or.inr hx₃C)
    · exact Set.disjoint_left.mp d13 hx₁'A (by rw [← h]; exact hx₃C)
  have hkey := (hole_triangle_and_no_antipath_of_length_four G hG hbsp).1
    (x₂ :: (x₁ :: (P.reverse ++ [x₁']))) hhole x₃ x₁ x₂ hx₃nin (by simp) List.mem_cons_self
    (c13 hx₁A hx₃C).symm (c23 hx₂B hx₃C).symm (c12 hx₁A hx₂B)
  have hlen4 := hkey.1
  rw [holeLength_cons x₂ (List.cons_ne_nil _ _),
    pathLength_cons_append_singleton, List.length_reverse] at hlen4
  omega

/-- Handles the case where neither `A` nor `B` has a complete vertex in `D`, and every vertex of
`A` has a neighbour in `D`. -/
private theorem case_B [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    {A B C D : Set V} (hH : Hyp G A B C D) (hNo : ¬ Concl G A B C D)
    (hmin : ∀ Z₁ Z₂ Z₃ E : Set V, Hyp G Z₁ Z₂ Z₃ E → ¬ Concl G Z₁ Z₂ Z₃ E →
        (A ∪ B ∪ C ∪ D).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ E).ncard)
    (hnoA : ¬ ∃ f ∈ D, VertexComplete G f A)
    (hnoB : ¬ ∃ f ∈ D, VertexComplete G f B)
    (hnbrA : Nbrs G A D) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23, hDsub, hDconn, htwo⟩ := hH
  have hHfull : Hyp G A B C D :=
    ⟨d12, d13, d23, n1, n2, n3, ac1, ac2, ac3, c12, c13, c23, hDsub, hDconn, htwo⟩
  have hnsub : ¬ A.Subsingleton := fun hsub => by
    obtain ⟨x, hx⟩ := n1
    obtain ⟨g, hgD, hadj⟩ := hnbrA x hx
    exact hnoA ⟨g, hgD, fun y hy => by rw [hsub hy hx]; exact hadj.symm⟩
  obtain ⟨x₁, hx₁A, x₁', hx₁'A, hx₁ne, hanti1, hanti1'⟩ := exists_two_nonanticut ac1 hnsub
  have hne1 : (A \ {x₁}).Nonempty := ⟨x₁', hx₁'A, fun h => hx₁ne h.symm⟩
  have hne1' : (A \ {x₁'}).Nonempty := ⟨x₁, hx₁A, fun h => hx₁ne h⟩
  obtain ⟨f, hfD, hfcases⟩ :=
    shrink_X1 hHfull hmin Set.sdiff_subset hx₁A (by simp) hne1 hanti1 (fun x hx => hnbrA x hx.1)
  have hfA1 : VertexComplete G f (A \ {x₁}) ∧ VertexComplete G f C := by
    rcases hfcases with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact absurd ⟨f, hfD, h2⟩ hnoB
    · exact ⟨h1, h2⟩
    · exact absurd ⟨f, hfD, h1⟩ hnoB
  obtain ⟨f', hf'D, hf'cases⟩ :=
    shrink_X1 hHfull hmin Set.sdiff_subset hx₁'A (by simp) hne1' hanti1' (fun x hx => hnbrA x hx.1)
  have hf'A1 : VertexComplete G f' (A \ {x₁'}) ∧ VertexComplete G f' C := by
    rcases hf'cases with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact absurd ⟨f', hf'D, h2⟩ hnoB
    · exact ⟨h1, h2⟩
    · exact absurd ⟨f', hf'D, h1⟩ hnoB
  have hff' : f ≠ f' := fun he => by
    refine hNo ⟨f, hfD, Or.inr (Or.inl ⟨fun y hy => ?_, hfA1.2⟩)⟩
    by_cases hy1 : y = x₁
    · rw [he]; exact hf'A1.1 y ⟨hy, fun h => hx₁ne (hy1.symm.trans h)⟩
    · exact hfA1.1 y ⟨hy, hy1⟩
  obtain ⟨P, hP, hPD⟩ := exists_isPathFrom_of_connected hDconn hfD hf'D
  have hPlen : 2 ≤ P.length := two_le_length_of_ends_ne hP hff'
  have hfP : f ∈ P := (isPathFrom_ends_mem hP).1
  have hf'P : f' ∈ P := (isPathFrom_ends_mem hP).2
  have hx₁f' : G.Adj x₁ f' := (hf'A1.1 x₁ ⟨hx₁A, fun h => hx₁ne h⟩).symm
  have hx₁'f : G.Adj x₁' f := (hfA1.1 x₁' ⟨hx₁'A, fun h => hx₁ne h.symm⟩).symm
  have hDeq : D = {z : V | z ∈ P} := by
    refine Set.Subset.antisymm ?_ hPD
    by_contra hsub
    obtain ⟨z₀, hz₀D, hz₀P⟩ := Set.not_subset.mp hsub
    refine shrink_F hHfull hNo hmin (D' := {z : V | z ∈ P}) hPD hz₀D hz₀P
      (connectedSet_setOf_mem_of_isPathList hP.1) (Or.inr (Or.inl ⟨fun y hy => ?_, fun y hy =>
        ⟨f, hfP, (hfA1.2 y hy).symm⟩⟩))
    by_cases hy1 : y = x₁
    · exact ⟨f', hf'P, (hf'A1.1 y ⟨hy, fun h => hx₁ne (hy1.symm.trans h)⟩).symm⟩
    · exact ⟨f, hfP, (hfA1.1 y ⟨hy, hy1⟩).symm⟩
  have hx₁uniq := unique_nbr_at_other_end hHfull hNo hmin hP hff' hDeq hfD hf'D hfA1.1 hfA1.2
  have hrevmem : {z : V | z ∈ P.reverse} = {z : V | z ∈ P} := by ext z; simp
  have hx₁'uniq := unique_nbr_at_other_end hHfull hNo hmin (isPathFrom_reverse hP) hff'.symm
    (by rw [hDeq, ← hrevmem]) hf'D hfD hf'A1.1 hf'A1.2
  have hnadj_x₁x₁' := not_adj_of_antipath_extension hG hbsp d12 ac1 c12 hDsub
    hx₁A hx₁'A hx₁ne hfD hfA1.1 (fun hadj => hff' (hx₁uniq f hfD hadj.symm)) hnoB
  obtain ⟨hPtail, hPmem⟩ := tail_data hP hff'
  have hDfsub : {z : V | z ∈ P.tail} ⊆ D := fun z hz => by rw [hDeq]; exact ((hPmem z).mp hz).1
  have hfnin : f ∉ {z : V | z ∈ P.tail} := fun hz => ((hPmem f).mp hz).2 rfl
  have hinDf : ∀ z ∈ D, z ≠ f → z ∈ {z : V | z ∈ P.tail} := fun z hz hzf => by
    rw [hDeq] at hz; exact (hPmem z).mpr ⟨hz, hzf⟩
  obtain ⟨x₂, hx₂B, hx₂no⟩ : ∃ x ∈ B, ∀ g ∈ D, g ≠ f → ¬ G.Adj x g := by
    by_contra hcon; push Not at hcon
    refine shrink_F hHfull hNo hmin hDfsub hfD hfnin
      (connectedSet_setOf_mem_of_isPathList hPtail) (Or.inr (Or.inr ⟨fun y hy => ?_, fun y hy =>
        ⟨f', hinDf f' hf'D hff'.symm, (hf'A1.2 y hy).symm⟩⟩))
    obtain ⟨g, hgD, hgf, hadj⟩ := hcon y hy
    exact ⟨g, hinDf g hgD hgf, hadj⟩
  by_cases hadjx₂f : G.Adj x₂ f
  · exact case_B_adj_branch hG hbsp d12 c12 hDsub hP hPlen hDeq hx₁A hx₁'A hx₁ne hx₂B
      hx₁f' hx₁'f hnadj_x₁x₁' hx₁uniq hx₁'uniq hx₂no hadjx₂f
  · exact case_B_nadj_branch hG hbsp d12 d13 d23 n3 c12 c13 c23 hDsub hP hPlen hDeq
      hx₁A hx₁'A hx₁ne hx₂B hx₁f' hx₁'f hnadj_x₁x₁' hx₁uniq hx₁'uniq fun g hgD hadj =>
        if hgf : g = f then hadjx₂f (hgf ▸ hadj) else hx₂no g hgD hgf hadj

/-- At most one of the sets `Xᵢ` has complete vertices in `F`. Up to symmetry, `F` has no
`X₁`-complete and no `X₂`-complete vertex, and every member of `X₁` has a neighbour in `F`. -/
private theorem case_B_dispatch [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    {A B C D : Set V} (hH : Hyp G A B C D) (hNo : ¬ Concl G A B C D)
    (hmin : ∀ Z₁ Z₂ Z₃ E : Set V, Hyp G Z₁ Z₂ Z₃ E → ¬ Concl G Z₁ Z₂ Z₃ E →
        (A ∪ B ∪ C ∪ D).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ E).ncard)
    (hnoA : ¬ ∃ f ∈ D, VertexComplete G f A)
    (hnoB : ¬ ∃ f ∈ D, VertexComplete G f B) :
    False := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, htwo⟩ := hH
  have hor : Nbrs G A D ∨ Nbrs G B D := by
    rcases htwo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hor with h | h
  · exact case_B hG hbsp hH hNo hmin hnoA hnoB h
  · refine case_B hG hbsp (hyp_swap12 hH) (fun hc => hNo (concl_swap12 hc)) ?_ hnoB hnoA h
    intro Z₁ Z₂ Z₃ E hz1 hz2
    rw [union4_swap12]
    exact hmin Z₁ Z₂ Z₃ E hz1 hz2

variable {V : Type*}
/-- Let `G` be in `F₁₁` with no balanced skew partition, and let `X₁, X₂, X₃` be disjoint, nonempty,
anticonnected and pairwise complete. Let `F` be a connected set outside them such that, for two of
the three sets, every vertex of the set has a neighbour in `F`. Then some vertex of `F` is complete
to two of the three sets. This is statement 24.7 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem exists_vertex_complete_to_two_of_neighbours [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (X₁ X₂ X₃ : Set V)
    (hd₁₂ : Disjoint X₁ X₂) (hd₁₃ : Disjoint X₁ X₃) (hd₂₃ : Disjoint X₂ X₃)
    (hne₁ : X₁.Nonempty) (hne₂ : X₂.Nonempty) (hne₃ : X₃.Nonempty)
    (ha₁ : AnticonnectedSet G X₁) (ha₂ : AnticonnectedSet G X₂)
    (ha₃ : AnticonnectedSet G X₃)
    (hc₁₂ : G.IsCompleteBetween X₁ X₂) (hc₁₃ : G.IsCompleteBetween X₁ X₃)
    (hc₂₃ : G.IsCompleteBetween X₂ X₃)
    (F : Set V) (hF : F ⊆ (X₁ ∪ X₂ ∪ X₃)ᶜ) (hFconn : ConnectedSet G F)
    (htwo :
      ((∀ x ∈ X₁, ∃ f ∈ F, G.Adj x f) ∧ (∀ x ∈ X₂, ∃ f ∈ F, G.Adj x f)) ∨
      ((∀ x ∈ X₁, ∃ f ∈ F, G.Adj x f) ∧ (∀ x ∈ X₃, ∃ f ∈ F, G.Adj x f)) ∨
      ((∀ x ∈ X₂, ∃ f ∈ F, G.Adj x f) ∧ (∀ x ∈ X₃, ∃ f ∈ F, G.Adj x f))) :
    ∃ f ∈ F,
      (VertexComplete G f X₁ ∧ VertexComplete G f X₂) ∨
      (VertexComplete G f X₁ ∧ VertexComplete G f X₃) ∨
      (VertexComplete G f X₂ ∧ VertexComplete G f X₃) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  have hyp0 : Hyp G X₁ X₂ X₃ F :=
    ⟨hd₁₂, hd₁₃, hd₂₃, hne₁, hne₂, hne₃, ha₁, ha₂, ha₃, hc₁₂, hc₁₃, hc₂₃, hF, hFconn, htwo⟩
  -- take a counterexample with `X₁ ∪ X₂ ∪ X₃ ∪ F` as small as possible
  obtain ⟨⟨Y₁, Y₂, Y₃, E⟩, ⟨hH, hNo⟩, hminraw⟩ :=
    exists_min_nat
      (fun t : Set V × Set V × Set V × Set V =>
        Hyp G t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ ¬ Concl G t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t : Set V × Set V × Set V × Set V => (t.1 ∪ t.2.1 ∪ t.2.2.1 ∪ t.2.2.2).ncard)
      ⟨(X₁, X₂, X₃, F), hyp0, hcon⟩
  have hH : Hyp G Y₁ Y₂ Y₃ E := hH
  have hNo : ¬ Concl G Y₁ Y₂ Y₃ E := hNo
  have hmin : ∀ Z₁ Z₂ Z₃ D : Set V, Hyp G Z₁ Z₂ Z₃ D → ¬ Concl G Z₁ Z₂ Z₃ D →
      (Y₁ ∪ Y₂ ∪ Y₃ ∪ E).ncard ≤ (Z₁ ∪ Z₂ ∪ Z₃ ∪ D).ncard := by
    intro Z₁ Z₂ Z₃ D h1 h2
    exact hminraw (Z₁, Z₂, Z₃, D) ⟨h1, h2⟩
  -- first, the case where `F` has complete vertices for two of the sets
  by_cases hcy1 : ∃ f ∈ E, VertexComplete G f Y₁
  · by_cases hcy2 : ∃ f ∈ E, VertexComplete G f Y₂
    · exact case_A hG hbsp hH hNo hmin hcy1 hcy2
    · by_cases hcy3 : ∃ f ∈ E, VertexComplete G f Y₃
      · refine case_A hG hbsp (hyp_swap23 hH) (fun hc => hNo (concl_swap23 hc)) ?_ hcy1 hcy3
        intro Z₁ Z₂ Z₃ D hz1 hz2
        rw [union4_swap23]
        exact hmin Z₁ Z₂ Z₃ D hz1 hz2
      · -- `Y₂` and `Y₃` carry no complete vertex: put them in positions 1, 2
        refine case_B_dispatch hG hbsp (hyp_swap23 (hyp_swap12 hH))
          (fun hc => hNo (concl_swap12 (concl_swap23 hc))) ?_ hcy2 hcy3
        intro Z₁ Z₂ Z₃ D hz1 hz2
        rw [union4_swap23, union4_swap12]
        exact hmin Z₁ Z₂ Z₃ D hz1 hz2
  · by_cases hcy2 : ∃ f ∈ E, VertexComplete G f Y₂
    · by_cases hcy3 : ∃ f ∈ E, VertexComplete G f Y₃
      · -- complete vertices for `Y₂` and `Y₃`: put them in positions 1, 2
        refine case_A hG hbsp (hyp_swap23 (hyp_swap12 hH))
          (fun hc => hNo (concl_swap12 (concl_swap23 hc))) ?_ hcy2 hcy3
        intro Z₁ Z₂ Z₃ D hz1 hz2
        rw [union4_swap23, union4_swap12]
        exact hmin Z₁ Z₂ Z₃ D hz1 hz2
      · -- `Y₁` and `Y₃` carry no complete vertex: put them in positions 1, 2
        refine case_B_dispatch hG hbsp (hyp_swap23 hH)
          (fun hc => hNo (concl_swap23 hc)) ?_ hcy1 hcy3
        intro Z₁ Z₂ Z₃ D hz1 hz2
        rw [union4_swap23]
        exact hmin Z₁ Z₂ Z₃ D hz1 hz2
    · exact case_B_dispatch hG hbsp hH hNo hmin hcy1 hcy2

end PaperLib.PerfectGraph
