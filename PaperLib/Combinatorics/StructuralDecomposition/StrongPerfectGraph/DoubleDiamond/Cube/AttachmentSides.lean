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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.CrossPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.PathsBesideSquares
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.K4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import Mathlib.Tactic.TypeStar

/-!
# Attachments of a connected set of minor vertices

Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `F` be a connected set of minor
vertices with attachments `X` in the cube. This file shows that `X` lies in one of `A ∪ B`, `C ∪ D`,
`A ∪ C`, `B ∪ D`, and that `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`.

Both parts together say that attachments `p ∈ A ∪ C` and `q ∈ B ∪ D` are always adjacent. So suppose
some such `p` and `q` are not, and take a cross path `f` in `F` from a neighbour `s` of `p` to a
neighbour `t` of `q`. The pairs `A, D` and `C, B` were excluded before. If `p ∈ C` and `q ∈ D`, then
no vertex of `A ∪ B` sees `f`, and any square between `A` and `B` forms a long prism with `p-f-q`.

The case `p ∈ A` and `q ∈ B` is the longest. Here no vertex of `C ∪ D` sees `f`, so `f` has odd
length. Call `a ∈ A` active if it is adjacent to `s` and has a nonneighbour in `B` that is adjacent
to `t`, and define active vertices of `B` in the same way. If all vertices of `A ∪ B` are active,
then `f` is an edge and the cube is not maximal. Otherwise there is a square `a₁-b₁-b₂-a₂-a₁` such
that `a₁` is active and `a₂` is not. We follow the neighbours of `a₂`, `b₁` and `b₂` on `f`, and
find an odd hole, a long prism or an appearance of `K₄` in each case.

## Main results

* `attachments_two_sides_and_complete_of_minor`: the attachments lie on two sides, and the parts in
  `A ∪ C` and `B ∪ D` are complete to each other
* `adj_of_adj_minor`: attachments in `A ∪ C` and in `B ∪ D` are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 14.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C D F : Set V} {f : List V} {s t : V}

namespace IsCrossPath

/-- Let `f` be a cross path from `s` to `t` for a maximal cube in a graph in `F₅`. Then nonadjacent
`c ∈ C` and `d ∈ D` are not adjacent to `s` and to `t`. -/
private theorem false_of_adj_C_D (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (h : IsCrossPath G A B C D f s t) {c d : V} (hc : c ∈ C) (hd : d ∈ D) (hcd : ¬ G.Adj c d)
    (hcs : G.Adj c s) (hdt : G.Adj d t) : False := by
  have hK := hcube.toIsCube
  have had := hK.anticomplete_A_D
  have hcb := hK.anticomplete_B_C.symm
  have hst := h.ne hK (Or.inr hc) (Or.inr hd) hcd hcs hdt
  have hA : ∀ a ∈ A, SeesNone G f a := fun a ha =>
    (h.seesAtMost_left hst (Or.inl ha) (Or.inr hd) (had ha hd) hdt).seesNone fun has =>
      h.false_of_adj_A_D hG hcube ha has hd hdt
  have hB : ∀ b ∈ B, SeesNone G f b := fun b hb =>
    (h.seesAtMost_right hst (Or.inr hc) (Or.inl hb) (hcb hc hb) hcs).seesNone fun hbt =>
      (h.swap hK).reverse.false_of_adj_A_D hG hcube.swap hb hbt hc hcs
  obtain ⟨a₁, b₁, b₂, a₂, hsq⟩ := hK.squareConnected.exists_square
  exact false_of_square_of_cons_concat hG hsq h.isPathFrom
    ((h.seesAtMost_left hst (Or.inr hc) (Or.inr hd) hcd hdt).seesOnly hcs)
    ((h.seesAtMost_right hst (Or.inr hc) (Or.inr hd) hcd hcs).seesOnly hdt) hcd
    (hA a₁ hsq.a₁_mem) (hA a₂ hsq.a₂_mem) (hB b₁ hsq.b₁_mem) (hB b₂ hsq.b₂_mem)
    (hK.complete_A_C hsq.a₁_mem hc) (hK.complete_A_C hsq.a₂_mem hc)
    (hK.complete_B_D hsq.b₁_mem hd) (hK.complete_B_D hsq.b₂_mem hd) (had hsq.a₁_mem hd)
    (had hsq.a₂_mem hd) (hK.anticomplete_B_C hsq.b₁_mem hc)
    (hK.anticomplete_B_C hsq.b₂_mem hc)

/-- The square `a₁-b₁-b₂-a₂-a₁`, an edge `cd` and the path `f` do not form an appearance of `K₄`.
Here `a₁` and `b₁` see only `s` on `f`, the vertices `a₂` and `b₂` see only `t`, and `c` and `d` see
nothing. -/
private theorem false_of_k4 (hG : InF5 G) (hcube : IsCube G A B C D) (hf : IsPathFrom G f s t)
    (hst : s ≠ t) {a₁ a₂ b₁ b₂ c d : V} (hsq : IsSquareIn G A B a₁ b₁ b₂ a₂) (hc : c ∈ C)
    (hd : d ∈ D) (hcd : G.Adj c d) (ha₁ : SeesOnly G f s a₁) (hb₁ : SeesOnly G f s b₁)
    (ha₂ : SeesOnly G f t a₂) (hb₂ : SeesOnly G f t b₂) (hc' : SeesNone G f c)
    (hd' : SeesNone G f d) : False := by
  obtain ⟨hs, ht⟩ := hf.ends_mem
  have hA : ∀ a ∈ A, SeesOnly G [c, d] c a := fun a ha => by
    refine ⟨?_, ?_⟩
    · simp [hcube.disjoint_A_C.ne_of_mem ha hc, hcube.disjoint_A_D.ne_of_mem ha hd]
    · simp [hcube.complete_A_C ha hc, hcube.anticomplete_A_D ha hd, hcd.ne']
  have hB : ∀ b ∈ B, SeesOnly G [c, d] d b := fun b hb => by
    refine ⟨?_, ?_⟩
    · simp [hcube.disjoint_B_C.ne_of_mem hb hc, hcube.disjoint_B_D.ne_of_mem hb hd]
    · simp [hcube.complete_B_D hb hd, hcube.anticomplete_B_C hb hc, hcd.ne]
  have hprism := hsq.isPrism (isPathFrom_pair hcd) hcd.ne (hA a₁ hsq.a₁_mem)
    (hA a₂ hsq.a₂_mem) (hB b₁ hsq.b₁_mem) (hB b₂ hsq.b₂_mem)
  have hfR : ∀ x ∈ f, ∀ l, x ∉ ![[a₁, b₁], [a₂, b₂], [c, d]] l := fun x hx l hl => by
    fin_cases l <;> rcases List.mem_pair.mp hl with rfl | rfl
    exacts [ha₁.notMem hx, hb₁.notMem hx, ha₂.notMem hx, hb₂.notMem hx, hc'.notMem hx,
      hd'.notMem hx]
  have hmajor : ¬ MajorForPrism G ![a₁, a₂, c] ![b₁, b₂, d] s := fun hmaj =>
    hst ((ha₂.adj_iff s hs).mp ((hmaj.adj_a (i := 1) (j := 2) (by decide)).resolve_right
      fun h => hc'.not_adj s hs h.symm).symm)
  have hjoins : JoinsTwoEdges G ![[a₁, b₁], [a₂, b₂], [c, d]] f s t := by
    refine ⟨0, 1, by decide, a₁, by simp, b₁, by simp, a₂, by simp, b₂, by simp, hsq.adj₁, hsq.adj₂,
      fun x hx l y hy => ⟨fun hxy => ?_, ?_⟩⟩
    · fin_cases l <;> rcases List.mem_pair.mp hy with rfl | rfl
      · exact Or.inl ⟨(ha₁.adj_iff x hx).mp hxy.symm, Or.inl rfl⟩
      · exact Or.inl ⟨(hb₁.adj_iff x hx).mp hxy.symm, Or.inr rfl⟩
      · exact Or.inr ⟨(ha₂.adj_iff x hx).mp hxy.symm, Or.inl rfl⟩
      · exact Or.inr ⟨(hb₂.adj_iff x hx).mp hxy.symm, Or.inr rfl⟩
      · exact (hc'.not_adj x hx hxy.symm).elim
      · exact (hd'.not_adj x hx hxy.symm).elim
    · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      exacts [((ha₁.adj_iff x hx).mpr rfl).symm, ((hb₁.adj_iff x hx).mpr rfl).symm,
        ((ha₂.adj_iff x hx).mpr rfl).symm, ((hb₂.adj_iff x hx).mpr rfl).symm]
  exact hG.not_appears (hjoins.exists_appearance hG.isBerge ⟨hprism, hf, hfR⟩ hmajor)

/-- Let `f` be a cross path from `s` to `t` of odd length such that no vertex of `C ∪ D` sees `f`.
Let `a₁` be adjacent to `s`, and let `b` be a nonneighbour of `a₁` that is adjacent to `t`. In a
square `a₁-b₁-b₂-a₂-a₁` between `A` and `B`, the vertex `a₂` is then also adjacent to `s` and has a
nonneighbour in `B` that is adjacent to `t`. -/
private theorem active_of_square (hG : InF5 G) (hcube : IsCube G A B C D)
    (h : IsCrossPath G A B C D f s t) (hst : s ≠ t) (hodd : Odd (pathLength f))
    (hC : ∀ c ∈ C, SeesNone G f c) (hD : ∀ d ∈ D, SeesNone G f d) {a₁ a₂ b b₁ b₂ : V}
    (hsq : IsSquareIn G A B a₁ b₁ b₂ a₂) (hb : b ∈ B) (ha₁b : ¬ G.Adj a₁ b) (ha₁s : G.Adj a₁ s)
    (hbt : G.Adj b t) : G.Adj a₂ s ∧ ∃ b ∈ B, ¬ G.Adj a₂ b ∧ G.Adj b t := by
  have hf := h.isPathFrom
  obtain ⟨hs, ht⟩ := hf.ends_mem
  have had := hcube.anticomplete_A_D
  have ha₁ := hsq.a₁_mem
  have ha₂ := hsq.a₂_mem
  have hb₁ := hsq.b₁_mem
  have hb₂ := hsq.b₂_mem
  obtain ⟨c, hc⟩ := hcube.nonempty_C
  obtain ⟨d, hd, hcd⟩ := hcube.antisquareConnected.exists_adj hc
  have ha₁' := (h.seesAtMost_left hst (Or.inl ha₁) (Or.inl hb) ha₁b hbt).seesOnly ha₁s
  have hb' := (h.seesAtMost_right hst (Or.inl ha₁) (Or.inl hb) ha₁b ha₁s).seesOnly hbt
  -- the middle vertex of a path of length two sees some vertex of `f`
  have hstep : ∀ {x y z : V}, SeesOnly G f s x → SeesOnly G f t z → G.Adj x y → G.Adj y z →
      ¬ G.Adj x z → ¬ SeesNone G f y := not_seesNone_of_two_step hG.isBerge hf hodd
  have hnone : ∀ v ∈ A ∪ B ∪ C ∪ D, ¬ SeesNone G f v → ∃ x ∈ f, G.Adj v x := fun v hv hv' => by
    by_contra! hno
    exact hv' ⟨h.notMem hv, hno⟩
  have ha₂K : a₂ ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inl ha₂))
  have hb₁K : b₁ ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inr hb₁))
  have hb₂t := h.seesAtMost_right hst (Or.inl ha₁) (Or.inl hb₂) hsq.not_adj₁ ha₁s
  -- if `a₂` and `b₁` see `f` but `a₂` is not as claimed, then `a₂` sees only `t` and `b₁` only `s`
  have hcross : (∃ x ∈ f, G.Adj a₂ x) → (∃ y ∈ f, G.Adj b₁ y) →
      (G.Adj a₂ s ∧ G.Adj b₁ t) ∨ (SeesOnly G f t a₂ ∧ SeesOnly G f s b₁) := by
    rintro ⟨x, hx, hax⟩ ⟨y, hy, hby⟩
    rcases h.ends a₂ (Or.inl ha₂) b₁ (Or.inl hb₁) hsq.not_adj₂ x hx y hy hax hby with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hax, hby⟩
    · have h' := h.reverse
      refine Or.inr ⟨?_, ?_⟩
      · simpa using ((h'.seesAtMost_left hst.symm (Or.inl ha₂) (Or.inl hb₁) hsq.not_adj₂
          hby).seesOnly hax).reverse
      · simpa using ((h'.seesAtMost_right hst.symm (Or.inl ha₂) (Or.inl hb₁) hsq.not_adj₂
          hax).seesOnly hby).reverse
  by_cases hb₂t' : G.Adj b₂ t
  · -- the common neighbours `a₂` and `b₁` of `a₁` and `b₂` see `f`
    have hb₂' := hb₂t.seesOnly hb₂t'
    rcases hcross (hnone a₂ ha₂K (hstep ha₁' hb₂' hsq.adj_left hsq.adj₂ hsq.not_adj₁))
      (hnone b₁ hb₁K (hstep ha₁' hb₂' hsq.adj₁ hsq.adj_right hsq.not_adj₁)) with h | h
    · exact ⟨h.1, b₁, hb₁, hsq.not_adj₂, h.2⟩
    · exact (false_of_k4 hG hcube hf hst hsq hc hd hcd ha₁' h.2 h.1 hb₂' (hC c hc) (hD d hd)).elim
  have hb₂' := hb₂t.seesNone hb₂t'
  by_cases ha₂' : SeesNone G f a₂
  · exfalso
    by_cases ha₂b : G.Adj a₂ b
    · exact hstep ha₁' hb' hsq.adj_left ha₂b ha₁b ha₂'
    by_cases hb₂b : G.Adj b₂ b
    · -- the paths `a₂-b₂`, `c-d` and `a₁-f-b` form a prism
      exact false_of_square_of_cons_concat hG (hcube.isSquareIn ha₂ hb₂ hc hd hsq.adj₂ hcd) hf ha₁'
        hb' ha₁b ha₂' (hC c hc) hb₂' (hD d hd) hsq.adj_left.symm (hcube.complete_A_C ha₁ hc).symm
        hb₂b (hcube.complete_B_D hb hd).symm ha₂b (hcube.anticomplete_B_C.symm hc hb)
        (fun h => hsq.not_adj₁ h.symm) fun h => had ha₁ hd h.symm
    · -- the path `a₁-a₂-b₂-d-b` has even length
      exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_four_step hG.isBerge hf hst ha₁' hb'
        ha₂' hb₂' (hD d hd) hsq.adj_left hsq.adj₂ (hcube.complete_B_D hb₂ hd)
        (hcube.complete_B_D hb hd).symm hsq.not_adj₁ (had ha₁ hd) ha₁b (had ha₂ hd) ha₂b hb₂b)
  by_cases hb₁' : SeesNone G f b₁
  · have hb₁b : ¬ G.Adj b₁ b := fun h => hstep ha₁' hb' hsq.adj₁ h ha₁b hb₁'
    by_cases ha₂b : G.Adj a₂ b
    · -- the hole `b-a₂-a₁-b₁-d-b`
      exact (false_of_induced_five_cycle hG.isBerge ha₂b.symm hsq.adj_left.symm hsq.adj₁
        (hcube.complete_B_D hb₁ hd) (hcube.complete_B_D hb hd).symm (fun h => ha₁b h.symm)
        (fun h => hb₁b h.symm) hsq.not_adj₂ (had ha₂ hd) (had ha₁ hd)).elim
    · obtain ⟨x, hx, hax⟩ := hnone a₂ ha₂K ha₂'
      have hxs := (h.seesAtMost_left hst (Or.inl ha₂) (Or.inl hb) ha₂b hbt).eq_of_adj x hx hax
      exact ⟨hxs ▸ hax, b, hb, ha₂b, hbt⟩
  · rcases hcross (hnone a₂ ha₂K ha₂') (hnone b₁ hb₁K hb₁') with h | h
    · exact ⟨h.1, b₁, hb₁, hsq.not_adj₂, h.2⟩
    · exact (hstep h.2 h.1 hsq.adj_right hsq.adj₂.symm (fun h => hsq.not_adj₂ h.symm) hb₂').elim

/-- Under the assumptions of `active_of_square`, every vertex of `A` is adjacent to `s` and has a
nonneighbour in `B` that is adjacent to `t`. -/
private theorem active_of_mem (hG : InF5 G) (hcube : IsCube G A B C D)
    (h : IsCrossPath G A B C D f s t) (hodd : Odd (pathLength f))
    (hC : ∀ c ∈ C, SeesNone G f c) (hD : ∀ d ∈ D, SeesNone G f d) {a b : V} (ha : a ∈ A)
    (hb : b ∈ B) (hab : ¬ G.Adj a b) (has : G.Adj a s) (hbt : G.Adj b t) :
    ∀ a ∈ A, G.Adj a s ∧ ∃ b ∈ B, ¬ G.Adj a b ∧ G.Adj b t := by
  have hst := h.isPathFrom.ends_ne hodd.pos
  by_contra! hno
  obtain ⟨a', ha', hno⟩ := hno
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ⟨ha₁s, b', hb', ha₁b', hb't⟩, hna₂⟩ :=
    hcube.squareConnected.exists_square_left
      (p := fun a => G.Adj a s ∧ ∃ b ∈ B, ¬ G.Adj a b ∧ G.Adj b t) ⟨a, ha, has, b, hb, hab, hbt⟩
      ⟨a', ha', fun ⟨h₁, b, hb, h₂, h₃⟩ => hno h₁ b hb h₂ h₃⟩
  exact hna₂ (active_of_square hG hcube h hst hodd hC hD hsq hb' ha₁b' ha₁s hb't)

/-- Let `f` be a cross path from `s` to `t` for a maximal cube in a graph in `F₅`. Then nonadjacent
`a ∈ A` and `b ∈ B` are not adjacent to `s` and to `t`. -/
private theorem false_of_adj_A_B (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (h : IsCrossPath G A B C D f s t) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : ¬ G.Adj a b)
    (has : G.Adj a s) (hbt : G.Adj b t) : False := by
  have hf := h.isPathFrom
  obtain ⟨hs, ht⟩ := hf.ends_mem
  have hK := hcube.toIsCube
  have had := hK.anticomplete_A_D
  have hcb := hK.anticomplete_B_C.symm
  have hst := h.ne hK (Or.inl ha) (Or.inl hb) hab has hbt
  have hC : ∀ c ∈ C, SeesNone G f c := fun c hc =>
    (h.seesAtMost_left hst (Or.inr hc) (Or.inl hb) (hcb hc hb) hbt).seesNone fun hcs =>
      (h.swap hK).reverse.false_of_adj_A_D hG hcube.swap hb hbt hc hcs
  have hD : ∀ d ∈ D, SeesNone G f d := fun d hd =>
    (h.seesAtMost_right hst (Or.inl ha) (Or.inr hd) (had ha hd) has).seesNone fun hdt =>
      h.false_of_adj_A_D hG hcube ha has hd hdt
  obtain ⟨c, hc⟩ := hK.nonempty_C
  obtain ⟨d, hd, hcd⟩ := hK.antisquareConnected.exists_adj hc
  -- the path `a-c-d-b` has odd length
  have hodd := odd_pathLength_of_three_step hG.isBerge hf hst
    ((h.seesAtMost_left hst (Or.inl ha) (Or.inl hb) hab hbt).seesOnly has)
    ((h.seesAtMost_right hst (Or.inl ha) (Or.inl hb) hab has).seesOnly hbt) (hC c hc) (hD d hd)
    (hK.complete_A_C ha hc) hcd (hK.complete_B_D hb hd).symm (had ha hd) hab (hcb hc hb)
  -- so every vertex of `A` is adjacent to `s`, and every vertex of `B` is adjacent to `t`
  have hA := active_of_mem hG hK h hodd hC hD ha hb hab has hbt
  have hB := active_of_mem hG hK.swap (h.swap hK).reverse (by rwa [pathLength_reverse])
    (fun d hd => (hD d hd).reverse) (fun c hc => (hC c hc).reverse) hb ha (fun h => hab h.symm) hbt
    has
  have hA' : ∀ a ∈ A, SeesOnly G f s a := fun a ha => by
    obtain ⟨has, b, hb, hab, hbt⟩ := hA a ha
    exact (h.seesAtMost_left hst (Or.inl ha) (Or.inl hb) hab hbt).seesOnly has
  have hB' : ∀ b ∈ B, SeesOnly G f t b := fun b hb => by
    obtain ⟨hbt, a, ha, hba, has⟩ := hB b hb
    exact (h.seesAtMost_right hst (Or.inl ha) (Or.inl hb) (fun h => hba h.symm) has).seesOnly hbt
  -- a square between `A` and `B` shows that `s` and `t` are adjacent
  obtain ⟨a₁, b₁, b₂, a₂, hsq⟩ := hK.squareConnected.exists_square
  have hlen := pathLength_le_one_of_square hG hsq hf hst (hA' a₁ hsq.a₁_mem) (hA' a₂ hsq.a₂_mem)
    (hB' b₁ hsq.b₁_mem) (hB' b₂ hsq.b₂_mem)
  exact hcube.false_of_add_edge_CD (h.minor s hs).notMem (h.minor t ht).notMem
    (hf.adj_ends_iff.mpr (le_antisymm hlen (hf.one_le_pathLength_of_ends_ne hst)))
    (fun a ha => (hA a ha).1.symm) (fun b hb h => hst (((hB' b hb).adj_iff s hs).mp h.symm))
    (fun b hb => (hB b hb).1.symm) (fun a ha h => hst (((hA' a ha).adj_iff t ht).mp h.symm).symm) hc
    hd hcd (fun h => (hC c hc).not_adj s hs h.symm) (fun h => (hD d hd).not_adj s hs h.symm)
    (fun h => (hC c hc).not_adj t ht h.symm) fun h => (hD d hd).not_adj t ht h.symm

end IsCrossPath

/-- Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `F` be a connected set of minor
vertices. If `p ∈ A ∪ C` and `q ∈ B ∪ D` have neighbours in `F`, then they are adjacent. -/
theorem adj_of_adj_minor (hG : InF5 G) (hcube : MaximalCube G A B C D) (hF : ConnectedSet G F)
    (hminor : ∀ x ∈ F, MinorForCube G A B C D x) {p q : V} (hp : p ∈ A ∪ C) (hq : q ∈ B ∪ D)
    (hpF : ∃ x ∈ F, G.Adj p x) (hqF : ∃ x ∈ F, G.Adj q x) : G.Adj p q := by
  by_contra hpq
  obtain ⟨f, s, t, h, p, hp, q, hq, hpq, hps, hqt⟩ :=
    exists_isCrossPath hF hminor hp hq hpq hpF hqF
  rcases hp with ha | hc <;> rcases hq with hb | hd
  · exact h.false_of_adj_A_B hG hcube ha hb hpq hps hqt
  · exact h.false_of_adj_A_D hG hcube ha hps hd hqt
  · exact (h.swap hcube.toIsCube).reverse.false_of_adj_A_D hG hcube.swap hb hqt hc hps
  · exact h.false_of_adj_C_D hG hcube hc hd hpq hps hqt

/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `F` be a connected set of
minor vertices. Then the set `X` of attachments of `F` in the cube lies in one of `A ∪ B`, `C ∪ D`,
`A ∪ C`, `B ∪ D`, and `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`. This is statement 14.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem attachments_two_sides_and_complete_of_minor (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hF : ConnectedSet G F) (hminor : ∀ v ∈ F, MinorForCube G A B C D v) {X : Set V}
    (hX : X = attachments G F (A ∪ B ∪ C ∪ D)) :
    (X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D) ∧
      G.IsCompleteBetween (X ∩ (A ∪ C)) (X ∩ (B ∪ D)) := by
  subst hX
  refine (hcube.toIsCube.two_sides_and_complete_iff (Set.sep_subset _ _)).mpr
    fun p hp q hq hpX hqX => ?_
  obtain ⟨x, hx, hxp⟩ := hpX.2
  obtain ⟨y, hy, hyq⟩ := hqX.2
  exact adj_of_adj_minor hG hcube hF hminor hp hq ⟨x, hx, hxp⟩ ⟨y, hy, hyq⟩

end PaperLib.PerfectGraph
