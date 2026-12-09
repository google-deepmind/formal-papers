/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61Conclusion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61Claim1Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61EvenEndgameHelpers

/-!
# 6.1, claim (1)

PAPER (proof of 6.1, printed p. 29):

> *"(1) If the branch-vertices of `H` form a 4-cycle `C` and `X` consists of at most three edges
> of `C`, then the theorem holds.*
>
> *For in this case `H` has only four branch-vertices and `J = K₄`.  Let the edges of `C` be
> `a, b, c, d` in order, and let `p, q, r, s` be edges of `H \ {a,b,c,d}` such that the sets of
> edges incident with branch-vertices of `H` are `{a,b,p}`, `{b,c,q}`, `{c,d,r}` and `{d,a,s}`.
> Since every branch-vertex is incident with at least one edge in `X`, we may assume that
> `X = {b,d}` or `{b,c,d}`.  Since `a, p ∉ X`, it follows that one is in `X₁` and the other in
> `X₂`, say `a ∈ X₁` and `p ∈ X₂`.  Similarly, since `a, s ∉ X` it follows that `s ∈ X₂`.  Let
> `P` be the path in `L(H)` between `p, r` whose vertex set is the edge-set of the branch of `H`
> containing `p, r`, and choose `Q` containing `q, s` similarly.  Thus `P` is odd, and so is `Q`.
> If they both have length 1 then `H` has 6 vertices and the fourth outcome of the theorem
> holds.  We may therefore assume that `P` has length `≥ 3`.  The path `b-p-P-r-d` is odd and
> has length `≥ 5`; its ends are `Y`-complete and its internal vertices are not, so by 2.1, `Y`
> contains a leap.  Hence there exist nonadjacent `y, y' ∈ Y` such that `y-r-P-p-y'` is a path
> in `G`.  Since `p ∈ X₂` and `y` is nonadjacent to `p` it follows that `y = y₂`; and since
> `s ∈ X₂` and `y ≠ y'`, it follows that `y'` is adjacent to `s`.  Now `y-r-P-p-y'` is an odd
> path, and it cannot be completed to an odd hole, so `y, y'` have no common neighbour in `Q`.
> But `b-q-Q-s-d` is an odd path; its ends are `{y,y'}`-complete, and its internal vertices are
> not, so by 2.1, `y, y'` form a leap for this path, that is, `y-q-Q-s-y'` is a path of `G`.
> (Note that this holds even if `b-q-Q-s-d` has length 3, since the anticonnected set in
> question has cardinality 2.)  Since `y'` is major and nonadjacent to `q` it follows that `y'`
> is adjacent to `c`, and similarly `y` is adjacent to `a`.  But then the fifth outcome of the
> theorem holds.  This proves (1)."*

Claim (1) is used in **both** halves of the proof of 6.1 — at the end of claim (6) (odd case)
and in the closing paragraph (even case) — so it is stated once here, with no hypothesis on the
parity of `Q`.

*"The branch-vertices of `H` form a 4-cycle `C`"* is encoded exactly as in the fifth outcome of
6.1 itself: four distinct vertices `v₁, v₂, v₃, v₄` which are cyclically adjacent in `H` and
which are **precisely** the branch-vertices of `H`.  *"`X` consists of at most three edges of
`C`"* is `X ⊆ E(C)` together with `X.ncard ≤ 3`.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm61Claim1

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Overshadowed PaperLib.PerfectGraph.Types.Overshadowed.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm61Conclusion
open PaperLib.PerfectGraph.ProofLemmas.Thm61Setup
open PaperLib.PerfectGraph.ProofLemmas.Thm61Claim1Geometry
open PaperLib.PerfectGraph.ProofLemmas.Thm61Claim1Core

/-- Rotating a four-cycle preserves nodupness, its vertex set, and its edge set. -/
private theorem rotate_four_cycle {α : Type*} {w₁ w₂ w₃ w₄ : α}
    (hnd : [w₁, w₂, w₃, w₄].Nodup) :
    [w₂, w₃, w₄, w₁].Nodup ∧
      ({w₁, w₂, w₃, w₄} : Set α) = {w₂, w₃, w₄, w₁} ∧
      ({s(w₂, w₃), s(w₃, w₄), s(w₄, w₁), s(w₁, w₂)} : Set (Sym2 α)) =
        {s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases hnd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
    exact ⟨⟨h23, h24, Ne.symm h12⟩, ⟨h34, Ne.symm h13⟩, Ne.symm h14⟩
  · ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- The four edges of a four-cycle on pairwise distinct vertices have cardinality `4`. -/
private theorem ncard_four_cycle_edges {α : Type*} {w₁ w₂ w₃ w₄ : α}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄) :
    ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 α)).ncard = 4 := by
  have hne : ∀ {x y u v : α}, (x ≠ u ∧ x ≠ v) ∨ (y ≠ u ∧ y ≠ v) → s(x, y) ≠ s(u, v) := by
    intro x y u v h heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hab : s(w₁, w₂) ≠ s(w₂, w₃) := hne (Or.inl ⟨h12, h13⟩)
  have hac : s(w₁, w₂) ≠ s(w₃, w₄) := hne (Or.inl ⟨h13, h14⟩)
  have had : s(w₁, w₂) ≠ s(w₄, w₁) := hne (Or.inr ⟨h24, h12.symm⟩)
  have hbc : s(w₂, w₃) ≠ s(w₃, w₄) := hne (Or.inl ⟨h23, h24⟩)
  have hbd : s(w₂, w₃) ≠ s(w₄, w₁) := hne (Or.inl ⟨h24, h12.symm⟩)
  have hcd : s(w₃, w₄) ≠ s(w₄, w₁) := hne (Or.inl ⟨h34, h13.symm⟩)
  have h1 : s(w₁, w₂) ∉ ({s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 α)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hab, hac, had⟩
  have h2 : s(w₂, w₃) ∉ ({s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 α)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hbc, hbd⟩
  have h3 : s(w₃, w₄) ∉ ({s(w₄, w₁)} : Set (Sym2 α)) := by
    simp only [Set.mem_singleton_iff]
    exact hcd
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
      Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

/-- **6.1(1)** *"If the branch-vertices of `H` form a 4-cycle `C` and `X` consists of at most
three edges of `C`, then the theorem holds."* -/
theorem thm_6_1_claim_1
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : Berge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (_hnotsat : ¬ SaturatesLineGraph H (completeEdges G H K φ Y))
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    -- *"the branch-vertices of `H` form a 4-cycle `C`"*
    (w₁ w₂ w₃ w₄ : Fin n) (hnd : [w₁, w₂, w₃, w₄].Nodup)
    (hbv : branchVertices H = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hc₁ : H.Adj w₁ w₂) (hc₂ : H.Adj w₂ w₃) (hc₃ : H.Adj w₃ w₄) (hc₄ : H.Adj w₄ w₁)
    -- *"`X` consists of at most three edges of `C`"*
    (hXC : completeEdges G H K φ Y ⊆
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 (Fin n))))
    (hXcard : (completeEdges G H K φ Y).ncard ≤ 3) :
    Thm61Concl G m J n H K φ Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hJiso, hsub4⟩ := source_is_k4 m J hJ H hsub.1 w₁ w₂ w₃ w₄ hnd hbv
  let X := completeEdges G H K φ Y
  let a := s(w₁, w₂)
  let b := s(w₂, w₃)
  let c := s(w₃, w₄)
  let d := s(w₄, w₁)
  change X.ncard ≤ 3 at hXcard
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd'
  have hAt : ∀ w ∈ branchVertices H,
      ∃ e : Sym2 (Fin n), e ∈ incidentEdges H w ∧ e ∈ X := by
    intro w hw
    exact Thm61EvenEndgameHelpers.exists_complete_incident G n H K φ Y hmin
      y₁ y₂ Q hQ hQY hy w hw
  have hw1 : a ∈ X ∨ d ∈ X := by
    obtain ⟨e, heI, heX⟩ := hAt w₁ (by rw [hbv]; exact Set.mem_insert _ _)
    have heC := hXC heX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC
    rcases heC with rfl | rfl | rfl | rfl
    · exact Or.inl heX
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h h12
      · exact absurd h h13
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h h13
      · exact absurd h h14
    · exact Or.inr heX
  have hw2 : a ∈ X ∨ b ∈ X := by
    obtain ⟨e, heI, heX⟩ := hAt w₂ (by rw [hbv]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have heC := hXC heX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC
    rcases heC with rfl | rfl | rfl | rfl
    · exact Or.inl heX
    · exact Or.inr heX
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h h23
      · exact absurd h h24
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h h24
      · exact absurd h.symm h12
  have hw3 : b ∈ X ∨ c ∈ X := by
    have hmem3 : w₃ ∈ branchVertices H := by
      rw [hbv]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨e, heI, heX⟩ := hAt w₃ hmem3
    have heC := hXC heX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC
    rcases heC with rfl | rfl | rfl | rfl
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h.symm h13
      · exact absurd h.symm h23
    · exact Or.inl heX
    · exact Or.inr heX
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h h34
      · exact absurd h.symm h13
  have hw4 : c ∈ X ∨ d ∈ X := by
    have hmem4 : w₄ ∈ branchVertices H := by
      rw [hbv]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    obtain ⟨e, heI, heX⟩ := hAt w₄ hmem4
    have heC := hXC heX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC
    rcases heC with rfl | rfl | rfl | rfl
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h.symm h14
      · exact absurd h.symm h24
    · rcases Sym2.mem_iff.mp heI.2 with h | h
      · exact absurd h.symm h24
      · exact absurd h.symm h34
    · exact Or.inl heX
    · exact Or.inr heX
  have hcycleCard : ({a, b, c, d} : Set (Sym2 (Fin n))).ncard = 4 :=
    ncard_four_cycle_edges h12 h13 h14 h23 h24 h34
  have hmissing : a ∉ X ∨ b ∉ X ∨ c ∉ X ∨ d ∉ X := by
    by_contra h
    push Not at h
    have hsubC : ({a, b, c, d} : Set (Sym2 (Fin n))) ⊆ X := by
      intro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    have hle := Set.ncard_le_ncard hsubC (Set.toFinite X)
    rw [hcycleCard] at hle
    omega
  obtain ⟨hnd2, hv2, hs2⟩ := rotate_four_cycle hnd
  obtain ⟨hnd3, hv3, hs3⟩ := rotate_four_cycle hnd2
  obtain ⟨hnd4, hv4, hs4⟩ := rotate_four_cycle hnd3
  rcases hmissing with ha | hb | hc | hd
  · have hb' : b ∈ X := hw2.resolve_left ha
    have hd' : d ∈ X := hw1.resolve_left ha
    exact canonical_case G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂ Q hQ hQY hy
      hJiso hsub4 hsub.2 w₁ w₂ w₃ w₄ hnd hbv hc₁ hc₂ hc₃ hc₄ hXC ha hb' hd'
  · have ha' : a ∈ X := hw2.resolve_right hb
    have hc' : c ∈ X := hw3.resolve_left hb
    exact canonical_case G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂ Q hQ hQY hy
      hJiso hsub4 hsub.2 w₂ w₃ w₄ w₁ hnd2 (hbv.trans hv2) hc₂ hc₃ hc₄ hc₁
      (hs2.symm ▸ hXC) hb hc' ha'
  · have hb' : b ∈ X := hw3.resolve_right hc
    have hd' : d ∈ X := hw4.resolve_left hc
    exact canonical_case G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂ Q hQ hQY hy
      hJiso hsub4 hsub.2 w₃ w₄ w₁ w₂ hnd3 ((hbv.trans hv2).trans hv3) hc₃ hc₄ hc₁ hc₂
      ((hs3.trans hs2).symm ▸ hXC) hc hd' hb'
  · have hc' : c ∈ X := hw4.resolve_right hd
    have ha' : a ∈ X := hw1.resolve_right hd
    exact canonical_case G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂ Q hQ hQY hy
      hJiso hsub4 hsub.2 w₄ w₁ w₂ w₃ hnd4 (((hbv.trans hv2).trans hv3).trans hv4)
      hc₄ hc₁ hc₂ hc₃ (((hs4.trans hs3).trans hs2).symm ▸ hXC) hd ha' hc'

end PaperLib.PerfectGraph.ProofLemmas.Thm61Claim1
