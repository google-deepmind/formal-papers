/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominatedRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacedRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# A connected set that links the two sides of a dominated rung

Let `R c₁ c₂` be a dominated rung of a rung system of a 3-connected graph `J` in a Berge graph `G`.
Suppose that a connected set `F` has neighbours on both sides of the cutset of 7.5. This file shows
that some enlargement of `J` has a nondegenerate appearance in `G`. The proof is by induction on
`F`. If there is no such enlargement, then a path in `F` can take the place of an end of some rung.
In the new rung system the path starts on one of the two sides, so a smaller connected set links the
new sides.

## Main definitions

* `IsLink`: a connected set outside the cutset with neighbours on both sides

## Main results

* `IsDominatedRung.hasNondegenerateEnlargement_of_isLink`: a link gives an enlargement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {R R' : U → U → List V}
  {c₁ c₂ : U} {Y F : Set V}

/-- The connected set `F` links the two sides. It has a neighbour on the rung `R c₁ c₂` and one on
another rung, both outside `completeEnds`. It does not meet `Y`, and a `Y`-complete vertex of `F` is
a vertex of the rung system outside `completeEnds`. -/
structure IsLink (G : SimpleGraph V) (J : SimpleGraph U) (R : U → U → List V) (c₁ c₂ : U)
    (Y F : Set V) : Prop where
  /-- The set `F` is connected. -/
  connected : ConnectedSet G F
  /-- The set `F` does not meet `Y`. -/
  notMem : ∀ f ∈ F, f ∉ Y
  /-- The `Y`-complete vertices of `F` are in the rung system, outside `completeEnds`. -/
  mem_of_complete : ∀ f ∈ F, VertexComplete G f Y →
    f ∈ rungUnion J R ∧ f ∉ completeEnds G J R c₁ c₂ Y
  /-- Some vertex of the rung `R c₁ c₂` outside `completeEnds` has a neighbour in `F`. -/
  rung_side : ∃ s ∈ {x | x ∈ R c₁ c₂} \ completeEnds G J R c₁ c₂ Y, ∃ f ∈ F, G.Adj s f
  /-- Some vertex of another rung outside `completeEnds` has a neighbour in `F`. -/
  other_side : ∃ t ∈ (rungUnion J R \ {x | x ∈ R c₁ c₂}) \ completeEnds G J R c₁ c₂ Y,
    ∃ f ∈ F, G.Adj t f

/-- Let the rung of `uv` in a rung system of `J` have positive even length. If `J` is `K₄`, then the
line graph formed by the rungs is nondegenerate. Otherwise the ends of the branch of `uv` lie on a
cycle of length four. They have different colours in a proper colouring with two colours, so they
are adjacent. But this branch has length at least three. -/
private theorem nondegenerate_of_even_rung [Finite U] {W : Type*} [Finite W]
    {H : SimpleGraph W} (hJ : J.IsVertexConnected 3) {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H) {u v : U}
    (huv : J.Adj u v) (heven : Even (pathLength (R u v))) (hpos : 1 ≤ pathLength (R u v))
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) : NondegenerateAppearance J H := by
  rintro (⟨-, a, b, c, d, -, hab, hbc, hcd, hda, hcycle⟩ | ⟨h, -⟩)
  swap
  · exact h hK4
  obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
  obtain ⟨ι, B, hB⟩ := exists_branch_dictionary hJ hSN hForms φ
  have hbranch := hB.isBranch huv
  have htrack := hB.isTrackFrom huv
  have hlen := hB.pathLength_eq huv
  have hc3 := hForms.isAppearance.isBipartiteSubdivision.1.cyclicallyThreeConnected hJ
  obtain ⟨hu, hv⟩ := hc3.branchEnds_mem_branchVertices hbranch htrack
  have hB3 : 3 ≤ (B u v).length := by
    have : pathLength (B u v) = (B u v).length - 1 := rfl
    omega
  have hnadj : ¬ H.Adj (ι u) (ι v) := fun h => htrack.ends_edge_notMem hB3
    (hbranch.mem_trackEdges_of_ends_mem hc3 htrack h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hForms.isAppearance.isBipartiteSubdivision.2
  have hcol : col (ι u) ≠ col (ι v) := fun h =>
    Nat.not_even_iff_odd.mpr (hlen ▸ heven.add_one) ((htrack.even_pathLength_iff col).mpr h)
  have hopp : ∀ {x y z}, H.Adj x y → H.Adj y z → col x = col z := fun hxy hyz =>
    (Bool.eq_not.mpr (col.valid hxy)).trans (Bool.eq_not.mpr (col.valid hyz).symm).symm
  rcases hcycle hu with h | h | h | h <;> rcases hcycle hv with h' | h' | h' | h' <;>
    rw [h, h'] at hcol hnadj <;>
    first
      | exact hcol rfl
      | exact hnadj ‹_›
      | exact hnadj (SimpleGraph.Adj.symm ‹_›)
      | exact hcol (hopp ‹_› ‹_›)

namespace IsDominatedRung

/-- Let `F` link the two sides, and let a second rung system differ only in the rung of `ij`. If the
new rung has a vertex in `F` that is not `Y`-complete, then in the second system `F` meets one of
the two sides and has a neighbour on the other side. The vertex is on one side, and the old
neighbour of `F` on the other side is still there. -/
private theorem meets_side_of_rung_changed (h : IsDominatedRung G J R c₁ c₂ Y)
    (hF : IsLink G J R c₁ c₂ Y F) (hR' : IsRungSystem G J R') {i j : U} (hij : J.Adj i j)
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b) {p : V} (hp : p ∈ R' i j)
    (hpF : p ∈ F) (hpY : ¬ VertexComplete G p Y) :
    ((F ∩ ({x | x ∈ R' c₁ c₂} \ completeEnds G J R' c₁ c₂ Y)).Nonempty ∧
        ∃ t ∈ (rungUnion J R' \ {x | x ∈ R' c₁ c₂}) \ completeEnds G J R' c₁ c₂ Y,
          ∃ f ∈ F, G.Adj t f) ∨
      ((F ∩ ((rungUnion J R' \ {x | x ∈ R' c₁ c₂}) \ completeEnds G J R' c₁ c₂ Y)).Nonempty ∧
        ∃ s ∈ {x | x ∈ R' c₁ c₂} \ completeEnds G J R' c₁ c₂ Y, ∃ f ∈ F, G.Adj s f) := by
  have hR := h.toIsRungSystem
  have hpC : p ∉ completeEnds G J R' c₁ c₂ Y := fun hC => hpY hC.1
  by_cases he : s(i, j) = s(c₁, c₂)
  · obtain ⟨t, ⟨⟨htK, ht⟩, htC⟩, f, hf, htf⟩ := hF.other_side
    obtain ⟨a, b, hab, htab⟩ := mem_rungUnion.mp htK
    have hne : s(a, b) ≠ s(i, j) := fun h₀ => ht ((hR.mem_congr hab (h₀.trans he)).mp htab)
    have hRab := hsame a b hab hne
    have htab' : t ∈ R' a b := hRab ▸ htab
    exact Or.inl ⟨⟨p, hpF, (hR'.mem_congr hij he).mp hp, hpC⟩, t,
      ⟨⟨mem_rungUnion.mpr ⟨a, b, hab, htab'⟩,
        fun h₀ => hne ((hR'.edge_eq hab h.adj htab' h₀).trans he.symm)⟩,
        fun h₀ => htC ((hR.mem_completeEnds_iff_of_eq hR' hab hRab htab).mp h₀)⟩, f, hf, htf⟩
  · obtain ⟨s, ⟨hs, hsC⟩, f, hf, hsf⟩ := hF.rung_side
    have hRc := hsame c₁ c₂ h.adj (Ne.symm he)
    exact Or.inr ⟨⟨p, hpF, ⟨mem_rungUnion.mpr ⟨i, j, hij, hp⟩,
      fun h₀ => he (hR'.edge_eq hij h.adj hp h₀)⟩, hpC⟩, s, ⟨hRc ▸ hs,
        fun h₀ => hsC ((hR.mem_completeEnds_iff_of_eq hR' h.adj hRc hs).mp h₀)⟩, f, hf, hsf⟩

variable [Finite V] [Finite U]

/-- Let the rung systems `R` and `R'` differ only in the dominated rung `R c₁ c₂`, let the lengths
of the two rungs have the same parity, and let `F` be a set of vertices that are neither dominant
nor `Y`-complete. Suppose that at most one vertex of `F` has a neighbour off `R c₁ c₂` in the rung
system that is not `Y`-complete. If the new rung starts in `F`, and it is a subset of `F` or it
keeps the last vertex, then it is dominated as well. -/
private theorem of_new_rung (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hR' : IsRungSystem G J R')
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(c₁, c₂) → R' a b = R a b)
    (hpar : Even (pathLength (R' c₁ c₂)) ↔ Even (pathLength (R c₁ c₂)))
    (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (hFdom : ∀ f ∈ F, ¬ IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) f)
    (hF : {f | f ∈ F ∧ ∃ t ∈ rungUnion J R, t ∉ R c₁ c₂ ∧ ¬ VertexComplete G t Y ∧
      G.Adj t f}.Subsingleton) {p : V} (hp : (R' c₁ c₂).head? = some p) (hpF : p ∈ F)
    (hlast : (∀ x ∈ R' c₁ c₂, x ∈ F) ∨ (R' c₁ c₂).getLast? = (R c₁ c₂).getLast?) :
    IsDominatedRung G J R' c₁ c₂ Y := by
  have hR := h.toIsRungSystem
  obtain ⟨p₁, p₂, hP, hp₁, hp₂⟩ := hR'.exists_isPathFrom h.adj
  obtain ⟨hp₁R, hp₂R⟩ := hP.ends_mem
  obtain rfl : p₁ = p := Option.some_injective _ (hP.head?_eq.symm.trans hp)
  have hp₁N := (hp₁ p₁ hp₁R).mpr rfl
  have hp₂N := (hp₂ p₂ hp₂R).mpr rfl
  -- an end of the new rung sees the old vertices in its set
  have hadj : ∀ {q w}, q ∈ R' c₁ c₂ → q ∈ rungHeads J R' w →
      ∀ x ∈ rungHeads J R w, x ∉ R c₁ c₂ → G.Adj q x := by
    intro q w hq hqN x hx hxR
    obtain ⟨hx', hxR'⟩ := hR'.mem_rungHeads_of_notMem hR h.adj
      (fun a b hab hne => (hsame a b hab hne).symm) hx hxR
    exact hR'.adj_of_mem_rungHeads hqN hx' fun h => hxR' (h ▸ hq)
  -- a new rung of length zero is a dominant vertex
  have hpos : 1 ≤ pathLength (R' c₁ c₂) := by
    refine hP.one_le_pathLength_of_ends_ne fun he => hFdom p₁ hpF ?_
    exact hR.isDominantFor_of_adj h.adj (hadj hp₁R hp₁N) (hadj hp₁R (he ▸ hp₂N))
  have hnew : IsEvenRung G J R' c₁ c₂ := ⟨hR', h.adj, hpar.mpr h.even, hpos⟩
  rcases hlast with hlast | hlast
  · -- one end of the new rung sees only `Y`-complete vertices in its set
    have hends : ∀ x ∈ R' c₁ c₂, ¬ VertexComplete G x Y := fun x hx => hFY x (hlast x hx)
    have hN : (∀ n ∈ rungHeads J R c₁, n ∉ R c₁ c₂ → VertexComplete G n Y) ∨
        ∀ n ∈ rungHeads J R c₂, n ∉ R c₁ c₂ → VertexComplete G n Y := by
      by_contra! hcon
      obtain ⟨⟨n₁, hn₁, hn₁R, hn₁Y⟩, n₂, hn₂, hn₂R, hn₂Y⟩ := hcon
      exact hP.ends_ne hpos (hF
        ⟨hpF, n₁, rungHeads_subset _ hn₁, hn₁R, hn₁Y, (hadj hp₁R hp₁N n₁ hn₁ hn₁R).symm⟩
        ⟨hlast _ hp₂R, n₂, rungHeads_subset _ hn₂, hn₂R, hn₂Y,
          (hadj hp₂R hp₂N n₂ hn₂ hn₂R).symm⟩)
    rcases hN with hN | hN
    · exact h.of_replaced_rung hG hJ hnew hsame hends hN
    · exact (h.symm.of_replaced_rung hG hJ hnew.symm
        (fun a b hab hne => hsame a b hab fun he => hne (he.trans Sym2.eq_swap))
        (fun x hx => hends x ((hR'.mem_symm h.adj).mp hx))
        fun n hn hnR => hN n hn fun hn' => hnR ((hR.mem_symm h.adj).mpr hn')).symm
  · refine h.of_eq_or_eq hG hJ hnew hsame (Or.inr (rungHeads_congr fun v hv => ?_))
    by_cases he : s(c₂, v) = s(c₁, c₂)
    · obtain rfl : v = c₁ := Sym2.congr_right.mp (he.trans Sym2.eq_swap)
      rw [hR'.rungChoice.reverse v c₂ h.adj, hR.rungChoice.reverse v c₂ h.adj, List.head?_reverse,
        List.head?_reverse, hlast]
    · rw [hsame c₂ v hv he]

omit [Finite V] in
/-- Let two rung systems differ only in the rung of an edge `ij` other than `c₁c₂`. If `R c₁ c₂` is
a dominated rung in the first system, then it is one in the second system. -/
private theorem of_other_rung (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hR' : IsRungSystem G J R') {i j : U}
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b) (hne : s(i, j) ≠ s(c₁, c₂)) :
    IsDominatedRung G J R' c₁ c₂ Y := by
  have hc := hsame c₁ c₂ h.adj hne.symm
  have hN : ∀ {w}, w ∉ s(i, j) → rungHeads J R' w = rungHeads J R w := fun hw =>
    rungHeads_congr fun v hv => by rw [hsame _ v hv fun he => hw (he ▸ Sym2.mem_mk_left _ _)]
  refine h.of_eq_or_eq hG hJ ⟨hR', h.adj, hc ▸ h.even, hc ▸ h.one_le⟩ hsame ?_
  by_cases h₁ : c₁ ∈ s(i, j)
  · exact Or.inr (hN fun h₂ => hne ((Sym2.mem_and_mem_iff h.adj.ne).mp ⟨h₁, h₂⟩))
  · exact Or.inl (hN h₁)

omit [Finite V] in
/-- Let `S` and `T` be anticomplete and let `F` be connected. If `F` meets `S` and some vertex of
`T` has a neighbour in `F`, or the same with `S` and `T` exchanged, then a proper connected subset
of `F` has neighbours in both `S` and `T`. -/
private theorem exists_smaller_connectedSet {S T : Set V} (hconn : ConnectedSet G F)
    (hanti : G.IsAntiCompleteBetween S T)
    (hbridge : ((F ∩ S).Nonempty ∧ ∃ t ∈ T, ∃ f ∈ F, G.Adj t f) ∨
      ((F ∩ T).Nonempty ∧ ∃ s ∈ S, ∃ f ∈ F, G.Adj s f)) :
    ∃ F' : Set V, F' ⊂ F ∧ ConnectedSet G F' ∧
      (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) ∧ (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) := by
  have hone : ∀ A B : Set V, G.IsAntiCompleteBetween A B → (F ∩ A).Nonempty →
      (∃ b ∈ B, ∃ f ∈ F, G.Adj b f) → ∃ F' : Set V, F' ⊂ F ∧ ConnectedSet G F' ∧
        (∃ a ∈ A, ∃ f ∈ F', G.Adj a f) ∧ (∃ b ∈ B, ∃ f ∈ F', G.Adj b f) := by
    rintro A B hAB ⟨x, hxF, hxA⟩ ⟨b, hbB, f, hfF, hbf⟩
    have hfx : f ≠ x := fun h => hAB hxA hbB (h ▸ hbf.symm)
    obtain ⟨D, hD, hfD⟩ := exists_isComponent_mem G (F \ {x}) ⟨hfF, hfx⟩
    obtain ⟨d, hdD, hxd⟩ := hconn.exists_adj_of_isComponent_sdiff_singleton hxF hD ⟨f, hfD⟩
    exact ⟨D, ⟨hD.subset.trans Set.sdiff_subset, fun h => (hD.subset (h hxF)).2 rfl⟩,
      hD.connectedSet, ⟨x, hxA, d, hdD, hxd⟩, ⟨b, hbB, f, hfD, hbf⟩⟩
  rcases hbridge with ⟨hmeet, hattach⟩ | ⟨hmeet, hattach⟩
  · exact hone S T hanti hmeet hattach
  · obtain ⟨F', hproper, hconn', hT, hS⟩ := hone T S hanti.symm hmeet hattach
    exact ⟨F', hproper, hconn', hS, hT⟩

/-- Suppose that a connected set `F` meets one of the two sides and has a neighbour on the other
side. If `F` satisfies the remaining conditions of a link, then a proper subset of `F` links the two
sides. -/
private theorem exists_ssubset_isLink (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hconn : ConnectedSet G F) (hFY : ∀ f ∈ F, f ∉ Y)
    (hcomp : ∀ f ∈ F, VertexComplete G f Y →
      f ∈ rungUnion J R ∧ f ∉ completeEnds G J R c₁ c₂ Y)
    (hF : ((F ∩ ({x | x ∈ R c₁ c₂} \ completeEnds G J R c₁ c₂ Y)).Nonempty ∧
        ∃ t ∈ (rungUnion J R \ {x | x ∈ R c₁ c₂}) \ completeEnds G J R c₁ c₂ Y,
          ∃ f ∈ F, G.Adj t f) ∨
      ((F ∩ ((rungUnion J R \ {x | x ∈ R c₁ c₂}) \ completeEnds G J R c₁ c₂ Y)).Nonempty ∧
        ∃ s ∈ {x | x ∈ R c₁ c₂} \ completeEnds G J R c₁ c₂ Y, ∃ f ∈ F, G.Adj s f)) :
    ∃ F' ⊂ F, IsLink G J R c₁ c₂ Y F' := by
  obtain ⟨F', hF', hconn', hs, ht⟩ :=
    exists_smaller_connectedSet hconn (h.isAntiCompleteBetween hG hJ) hF
  exact ⟨F', hF', hconn', fun f hf => hFY f (hF'.subset hf), fun f hf => hcomp f (hF'.subset hf),
    hs, ht⟩

/-- The neighbours of a link in the rung system do not lie in one strip or in one of the sets of the
strip system formed by the rungs. -/
private theorem not_localForStripSystem_of_isLink (h : IsDominatedRung G J R c₁ c₂ Y)
    (hG : IsBerge G) (hJ : J.IsVertexConnected 3) (hF : IsLink G J R c₁ c₂ Y F) :
    ¬ LocalForStripSystem J (fun u v => {x | x ∈ R u v}) (rungHeads J R)
      (attachments G F (rungUnion J R)) := by
  have hR := h.toIsRungSystem
  obtain ⟨s, ⟨hs, hsC⟩, f, hf, hsf⟩ := hF.rung_side
  obtain ⟨t, ⟨⟨htK, ht⟩, htC⟩, g, hg, htg⟩ := hF.other_side
  have hs' : s ∈ attachments G F (rungUnion J R) :=
    ⟨mem_rungUnion.mpr ⟨c₁, c₂, h.adj, hs⟩, f, hf, hsf⟩
  have ht' : t ∈ attachments G F (rungUnion J R) := ⟨htK, g, hg, htg⟩
  rintro (⟨w, hw⟩ | ⟨a, b, hab, hw⟩)
  · exact h.notMem_rungHeads hG hJ hs hsC ht htC (hw hs') (hw ht')
  · exact ht ((hR.mem_congr hab (hR.edge_eq hab h.adj (hw hs') hs)).mp (hw ht'))

/-- Let `G` be Berge and `J` 3-connected. If `R c₁ c₂` is a dominated rung and some connected set
links the two sides, then some enlargement of `J` has a nondegenerate appearance in `G`. -/
theorem hasNondegenerateEnlargement_of_isLink (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (h : IsDominatedRung G J R c₁ c₂ Y) (hF : IsLink G J R c₁ c₂ Y F) :
    HasNondegenerateEnlargement G J := by
  induction hn : F.ncard using Nat.strong_induction_on generalizing R F with
  | _ n ih =>
  subst hn
  by_contra hno
  have hR := h.toIsRungSystem
  have hmin : ∀ {R'}, IsDominatedRung G J R' c₁ c₂ Y → ¬ ∃ F' ⊂ F, IsLink G J R' c₁ c₂ Y F' :=
    fun h' ⟨_, hF', hl⟩ => hno (ih _ (Set.ncard_lt_ncard hF') h' hl rfl)
  -- the set `F` does not meet the rung system, and its vertices are neither complete nor dominant
  have hFK : F ⊆ (rungUnion J R)ᶜ := by
    intro f hf hfK
    have hfC : f ∉ completeEnds G J R c₁ c₂ Y := fun hfC => (hF.mem_of_complete f hf hfC.1).2 hfC
    refine hmin h (h.exists_ssubset_isLink hG hJ hF.connected hF.notMem hF.mem_of_complete ?_)
    by_cases hfR : f ∈ R c₁ c₂
    · exact Or.inl ⟨⟨f, hf, hfR, hfC⟩, hF.other_side⟩
    · exact Or.inr ⟨⟨f, hf, ⟨hfK, hfR⟩, hfC⟩, hF.rung_side⟩
  have hFY : ∀ f ∈ F, ¬ VertexComplete G f Y := fun f hf hfY =>
    hFK hf (hF.mem_of_complete f hf hfY).1
  have hFdom : ∀ f ∈ F, ¬ IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) f :=
    fun f hf hdom => hF.notMem f hf (mem_of_maximal_isDominantSet h.maximal hdom (hFY f hf))
  have hNK : ∀ w, rungHeads J R w ∩ rungUnion J R = rungHeads J R w := fun w =>
    Set.inter_eq_left.mpr (rungHeads_subset w)
  rcases exists_enlargement_or_path_beside_rung hG hJ hR.isJStripSystem hR.rungChoice hFK
      hF.connected (h.not_localForStripSystem_of_isLink hG hJ hF)
      fun f hf hall => hFdom f hf ⟨hNK c₁ ▸ hall c₁, hNK c₂ ▸ hall c₂⟩ with
    ⟨m, J', henl, n, H, K, happ, hnd⟩ | ⟨i, j, hij, P, p₁, p₂, r₁, r₂, hP, hPF, hr, h₁, h₂, halt⟩
  · exact hno ⟨m, J', henl, n, H, K, happ, hnd fun n H hForms =>
      nondegenerate_of_even_rung hJ hR.isJStripSystem hForms h.adj h.even h.one_le⟩
  rw [hNK, hNK] at halt
  -- replace the rung of `ij`
  obtain ⟨R', hR', hsame, hpar, hhead, hlast⟩ :=
    hR.exists_replaced_rung hG hJ hij hP (fun x hx => hFK (hPF x hx)) hr h₁ h₂ halt
  have hp₁F := hPF p₁ hP.ends_mem.1
  have hlast' : (∀ x ∈ R' i j, x ∈ F) ∨ (R' i j).getLast? = (R i j).getLast? :=
    hlast.imp (fun (he : R' i j = P) x hx => hPF x (he ▸ hx)) fun he => he.trans hr.getLast?_eq.symm
  have hone : {f | f ∈ F ∧ ∃ t ∈ rungUnion J R, t ∉ R c₁ c₂ ∧ ¬ VertexComplete G t Y ∧
      G.Adj t f}.Subsingleton :=
    (hF.connected.subsingleton_adj_of_minimal hF.rung_side
      fun F' hF' hconn hs ht => by_contra fun hne => hmin h ⟨F', hF'.ssubset_of_ne hne, hconn,
        fun f hf => hF.notMem f (hF' hf), fun f hf => hF.mem_of_complete f (hF' hf), hs, ht⟩).anti
      fun f ⟨hf, t, htK, ht, htY, htf⟩ => ⟨hf, t, ⟨⟨htK, ht⟩, fun h => htY h.1⟩, htf⟩
  -- the rung `R' c₁ c₂` is dominated as well, so a proper subset of `F` is a link for `R'`
  have h' : IsDominatedRung G J R' c₁ c₂ Y := by
    by_cases he : s(i, j) = s(c₁, c₂)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.of_new_rung hG hJ hR' hsame hpar hFY hFdom hone hhead hp₁F hlast'
      · refine (h.symm.of_new_rung hG hJ hR' hsame hpar hFY
          (fun f hf hdom => hFdom f hf hdom.symm) (hone.anti ?_) hhead hp₁F hlast').symm
        exact fun f ⟨hf, t, htK, ht, htf⟩ =>
          ⟨hf, t, htK, fun ht' => ht ((hR.mem_symm h.adj.symm).mp ht'), htf⟩
    · exact h.of_other_rung hG hJ hR' hsame he
  exact hmin h' (h'.exists_ssubset_isLink hG hJ hF.connected hF.notMem
    (fun f hf hfY => absurd hfY (hFY f hf)) (h.meets_side_of_rung_changed hF hR' hij hsame
      (List.mem_of_mem_head? hhead) hp₁F (hFY p₁ hp₁F)))

end IsDominatedRung

section Examples

/-- The path `0, 1, 2`. -/
private def pathWitness : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2)]

private instance : DecidableRel pathWitness.Adj := fun x y => by
  unfold pathWitness; infer_instance

/-- The path `0, 1, 2` and an isolated vertex `3`. -/
private def linkWitness : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2)]

private instance : DecidableRel linkWitness.Adj := fun x y => by
  unfold linkWitness; infer_instance

/-- Let the rungs of the edges `01` and `12` of `J` be `[0]` and `[2]`. Then the vertex `1` links
the two sides. Here `Y = {3}`, and no vertex is complete to `Y`. -/
example : IsLink linkWitness pathWitness (fun u v => if u = 2 ∨ v = 2 then [2] else [0]) 0 1 {3}
    {1} := by
  have hY : ∀ x, ¬ VertexComplete linkWitness x {3} := by simp only [VertexComplete]; decide
  refine ⟨connectedSet_singleton _ _, by decide, fun x _ hx => (hY x hx).elim,
    ⟨0, ⟨by decide, fun h => hY _ h.1⟩, 1, rfl, by decide⟩,
    2, ⟨⟨mem_rungUnion.mpr ⟨1, 2, by decide⟩, by decide⟩, fun h => hY _ h.1⟩, 1, rfl, by decide⟩

end Examples

end PaperLib.PerfectGraph
