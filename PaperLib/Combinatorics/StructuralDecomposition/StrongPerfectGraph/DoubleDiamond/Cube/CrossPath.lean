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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.PathsBesideSquares
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Shortest paths of minor vertices between nonadjacent attachments

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, and let `F` be a connected set of minor
vertices. Suppose `p ∈ A ∪ C` and `q ∈ B ∪ D` are nonadjacent, and both have neighbours in `F`. Take
a path `f` in `F` from a neighbour `s` of `p` to a neighbour `t` of `q`, and choose `p`, `q` and `f`
so that `f` is as short as possible. We call `f` a cross path. By the choice of `f`, every other
nonadjacent pair of this kind with neighbours on `f` also has them at the two ends of `f`.

This file shows that `p` and `q` are not in `A` and `D`. So suppose they are. Then the vertices of
`A` see only `s` on `f`, and those of `D` see only `t`. There are four cases, depending on whether
`f` has neighbours in `B` and in `C`, and at which end. In each of them, parity or a square beside
`f` gives a contradiction.

## Main definitions

* `IsCrossPath`: the path `f`

## Main results

* `exists_isCrossPath`: the choice of `f`
* `IsCrossPath.swap`, `IsCrossPath.reverse`: symmetries
* `IsCrossPath.false_of_adj_A_D`: the pair `p, q` does not lie in `A` and `D`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C D : Set V} {f : List V} {s t p q v : V}

/-! ### Cross paths -/

/-- The path `f` from `s` to `t` consists of minor vertices. If `p ∈ A ∪ C` and `q ∈ B ∪ D` are
nonadjacent, `p` is adjacent to a vertex `x` of `f`, and `q` to a vertex `y` of `f`, then `x` and
`y` are the two ends of `f`. -/
structure IsCrossPath (G : SimpleGraph V) (A B C D : Set V) (f : List V) (s t : V) : Prop where
  /-- The list `f` is a path from `s` to `t`. -/
  isPathFrom : IsPathFrom G f s t
  /-- Every vertex of `f` is minor. -/
  minor : ∀ x ∈ f, MinorForCube G A B C D x
  /-- Nonadjacent vertices `p ∈ A ∪ C` and `q ∈ B ∪ D` have neighbours on `f` only at its ends. -/
  ends : ∀ p ∈ A ∪ C, ∀ q ∈ B ∪ D, ¬ G.Adj p q → ∀ x ∈ f, ∀ y ∈ f, G.Adj p x → G.Adj q y →
    (x = s ∧ y = t) ∨ (x = t ∧ y = s)

/-- Let `F` be a connected set of minor vertices. If nonadjacent `p ∈ A ∪ C` and `q ∈ B ∪ D` have
neighbours in `F`, then some path `f` in `F` from `s` to `t` is a cross path, and there are such `p`
and `q` with `p` adjacent to `s` and `q` adjacent to `t`. -/
theorem exists_isCrossPath {F : Set V} (hF : ConnectedSet G F)
    (hminor : ∀ x ∈ F, MinorForCube G A B C D x) (hp : p ∈ A ∪ C) (hq : q ∈ B ∪ D)
    (hpq : ¬ G.Adj p q) (hpF : ∃ x ∈ F, G.Adj p x) (hqF : ∃ x ∈ F, G.Adj q x) :
    ∃ f s t, IsCrossPath G A B C D f s t ∧
      ∃ p ∈ A ∪ C, ∃ q ∈ B ∪ D, ¬ G.Adj p q ∧ G.Adj p s ∧ G.Adj q t := by
  obtain ⟨x, hx, hpx⟩ := hpF
  obtain ⟨y, hy, hqy⟩ := hqF
  obtain ⟨f, hf, hfF⟩ := hF.exists_isPathFrom hx hy
  obtain ⟨⟨f, s, t⟩, ⟨hf, hfF, hpq⟩, hmin⟩ := exists_min_nat (fun g : List V × V × V =>
      IsPathFrom G g.1 g.2.1 g.2.2 ∧ (∀ z ∈ g.1, z ∈ F) ∧
        ∃ p ∈ A ∪ C, ∃ q ∈ B ∪ D, ¬ G.Adj p q ∧ G.Adj p g.2.1 ∧ G.Adj q g.2.2)
    (fun g => pathLength g.1) ⟨(f, x, y), hf, hfF, p, hp, q, hq, hpq, hpx, hqy⟩
  refine ⟨f, s, t, ⟨hf, fun x hx => hminor x (hfF x hx), fun p' hp' q' hq' hpq' x hx y hy hpx hqy =>
    ?_⟩, hpq⟩
  obtain ⟨g, hg, hgf, hends⟩ := hf.exists_subpath hx hy
  exact hends (hmin (g, x, y) ⟨hg, fun z hz => hfF z (hgf z hz), p', hp', q', hq', hpq', hpx, hqy⟩)

namespace IsCrossPath

/-- A cross path for `(A, B, C, D)` is one for `(B, A, D, C)`. -/
theorem swap (hcube : IsCube G A B C D) (h : IsCrossPath G A B C D f s t) :
    IsCrossPath G B A D C f s t where
  isPathFrom := h.isPathFrom
  minor x hx := hcube.minorForCube_swap_iff.mpr (h.minor x hx)
  ends p hp q hq hpq x hx y hy hpx hqy :=
    (h.ends q hq p hp (fun h => hpq h.symm) y hy x hx hqy hpx).symm.imp And.symm And.symm

/-- The reverse of a cross path is a cross path. -/
theorem reverse (h : IsCrossPath G A B C D f s t) : IsCrossPath G A B C D f.reverse t s where
  isPathFrom := h.isPathFrom.reverse
  minor x hx := h.minor x (List.mem_reverse.mp hx)
  ends p hp q hq hpq x hx y hy hpx hqy :=
    (h.ends p hp q hq hpq x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy) hpx hqy).symm

/-- A vertex of the cube is not on a cross path. -/
theorem notMem (h : IsCrossPath G A B C D f s t) (hv : v ∈ A ∪ B ∪ C ∪ D) : v ∉ f :=
  fun hvf => (h.minor v hvf).notMem hv

/-- The first vertex of a cross path is minor, so its neighbours in `A ∪ C` are adjacent to those in
`B ∪ D`. -/
private theorem adj_of_adj_first (h : IsCrossPath G A B C D f s t) (hcube : IsCube G A B C D)
    (hp : p ∈ A ∪ C) (hq : q ∈ B ∪ D) (hps : G.Adj p s) (hqs : G.Adj q s) : G.Adj p q :=
  (hcube.minorForCube_iff.mp (h.minor s h.isPathFrom.ends_mem.1)).2 p hp q hq hps.symm hqs.symm

/-- If nonadjacent `p ∈ A ∪ C` and `q ∈ B ∪ D` are adjacent to `s` and to `t`, then `s ≠ t`. -/
theorem ne (h : IsCrossPath G A B C D f s t) (hcube : IsCube G A B C D) (hp : p ∈ A ∪ C)
    (hq : q ∈ B ∪ D) (hpq : ¬ G.Adj p q) (hps : G.Adj p s) (hqt : G.Adj q t) : s ≠ t := by
  rintro rfl
  exact hpq (h.adj_of_adj_first hcube hp hq hps hqt)

/-- Let `p ∈ A ∪ C` and `q ∈ B ∪ D` be nonadjacent. If `p` is adjacent to `s ≠ t`, then `q` sees at
most `t`. -/
theorem seesAtMost_right (h : IsCrossPath G A B C D f s t) (hst : s ≠ t) (hp : p ∈ A ∪ C)
    (hq : q ∈ B ∪ D) (hpq : ¬ G.Adj p q) (hps : G.Adj p s) : SeesAtMost G f t q := by
  refine ⟨h.notMem (hq.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr), fun x hx hqx => ?_⟩
  rcases h.ends p hp q hq hpq s h.isPathFrom.ends_mem.1 x hx hps hqx with h' | h'
  exacts [h'.2, (hst h'.1).elim]

/-- Let `p ∈ A ∪ C` and `q ∈ B ∪ D` be nonadjacent. If `q` is adjacent to `t ≠ s`, then `p` sees at
most `s`. -/
theorem seesAtMost_left (h : IsCrossPath G A B C D f s t) (hst : s ≠ t) (hp : p ∈ A ∪ C)
    (hq : q ∈ B ∪ D) (hpq : ¬ G.Adj p q) (hqt : G.Adj q t) : SeesAtMost G f s p := by
  refine ⟨h.notMem (hp.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inr h)),
    fun x hx hpx => ?_⟩
  rcases h.ends p hp q hq hpq x hx t h.isPathFrom.ends_mem.2 hpx hqt with h' | h'
  exacts [h'.1, (hst h'.2.symm).elim]

end IsCrossPath

/-! ### Nonadjacent attachments in `A` and `D` -/

/-- The path `f` from `s` to `t` is a cross path for the cube `(A, B, C, D)` in a graph in `F₅`, and
`a ∈ A` is adjacent to `s` and `d ∈ D` to `t`. In this setting `IsCrossPath.false_of_adj_A_D` is
proved. -/
private structure IsCrossPathAD (G : SimpleGraph V) (A B C D : Set V) (f : List V) (s t a d : V) :
    Prop extends IsCrossPath G A B C D f s t, IsCube G A B C D, InF5 G where
  /-- The vertex `a` lies in `A`. -/
  a_mem : a ∈ A
  /-- The vertex `a` is adjacent to the first vertex of the path. -/
  adj_a : G.Adj a s
  /-- The vertex `d` lies in `D`. -/
  d_mem : d ∈ D
  /-- The vertex `d` is adjacent to the last vertex of the path. -/
  adj_d : G.Adj d t

namespace IsCrossPathAD

variable {a b c d : V}

/-- The path has two different ends. -/
private theorem ends_ne (h : IsCrossPathAD G A B C D f s t a d) : s ≠ t :=
  h.ne h.toIsCube (Or.inl h.a_mem) (Or.inr h.d_mem) (h.anticomplete_A_D h.a_mem h.d_mem) h.adj_a
    h.adj_d

/-- The vertices of `A` see at most `s` on the path. -/
private theorem seesAtMost_A (h : IsCrossPathAD G A B C D f s t a d) :
    ∀ a ∈ A, SeesAtMost G f s a := fun _ ha =>
  h.seesAtMost_left h.ends_ne (Or.inl ha) (Or.inr h.d_mem) (h.anticomplete_A_D ha h.d_mem) h.adj_d

/-- The vertices of `D` see at most `t` on the path. -/
private theorem seesAtMost_D (h : IsCrossPathAD G A B C D f s t a d) :
    ∀ d ∈ D, SeesAtMost G f t d := fun _ hd =>
  h.seesAtMost_right h.ends_ne (Or.inl h.a_mem) (Or.inr hd) (h.anticomplete_A_D h.a_mem hd) h.adj_a

/-- The vertex `a` sees only `s` on the path. -/
private theorem seesOnly_a (h : IsCrossPathAD G A B C D f s t a d) : SeesOnly G f s a :=
  (h.seesAtMost_A a h.a_mem).seesOnly h.adj_a

/-- The vertex `d` sees only `t` on the path. -/
private theorem seesOnly_d (h : IsCrossPathAD G A B C D f s t a d) : SeesOnly G f t d :=
  (h.seesAtMost_D d h.d_mem).seesOnly h.adj_d

/-- The case where no vertex of `B` sees a vertex of `f`. -/
private theorem false_of_none_in_B (h : IsCrossPathAD G A B C D f s t a d)
    (hB : ∀ b ∈ B, SeesNone G f b) : False := by
  have hG := h.toInF5
  have hcube := h.toIsCube
  have hf := h.isPathFrom
  have hst := h.ends_ne
  have hA := h.seesAtMost_A
  have hd := h.d_mem
  have hdt := h.seesOnly_d
  obtain ⟨b₁, b₂, a₂, hsq⟩ := hcube.squareConnected.exists_square_of_mem h.a_mem
  have ha₁ := hsq.a₁_mem
  have ha₂ := hsq.a₂_mem
  have hb₁ := hsq.b₁_mem
  have hb₂ := hsq.b₂_mem
  have ha₁' := h.seesOnly_a
  have had := hcube.anticomplete_A_D
  by_cases ha₂s : G.Adj a₂ s
  · -- the paths `a-b₁`, `a₂-b₂` and `f-d` form a prism
    exact false_of_square_of_cons hG hsq.swap hf.reverse hst.symm hdt.reverse
      (hB b₁ hb₁).reverse (hB b₂ hb₂).reverse ha₁'.reverse ((hA a₂ ha₂).seesOnly ha₂s).reverse
      (hcube.complete_B_D hb₁ hd) (hcube.complete_B_D hb₂ hd) (had ha₁ hd) (had ha₂ hd)
  · -- the paths `a-b₁-d` and `a-a₂-b₂-d` have different parity
    exact Nat.not_even_iff_odd.mpr
      (odd_pathLength_of_three_step hG.isBerge hf hst ha₁' hdt ((hA a₂ ha₂).seesNone ha₂s)
        (hB b₂ hb₂) hsq.adj_left hsq.adj₂ (hcube.complete_B_D hb₂ hd) hsq.not_adj₁ (had ha₁ hd)
        (had ha₂ hd))
      (even_pathLength_of_two_step hG.isBerge hf ha₁' hdt (hB b₁ hb₁) hsq.adj₁
        (hcube.complete_B_D hb₁ hd) (had ha₁ hd))

/-- The case where no vertex of `C` sees a vertex of `f`. -/
private theorem false_of_none_in_C (h : IsCrossPathAD G A B C D f s t a d)
    (hC : ∀ c ∈ C, SeesNone G f c) : False := by
  have hG := h.toInF5
  have hcube := h.toIsCube
  have hf := h.isPathFrom
  have hst := h.ends_ne
  have hA := h.seesAtMost_A
  have hd := h.d_mem
  have hdt := h.seesOnly_d
  have had := hcube.anticomplete_A_D
  obtain ⟨c, hc, hdc⟩ := hcube.antisquareConnected.symm.exists_adj hd
  have heven := even_pathLength_of_two_step hG.isBerge hf h.seesOnly_a hdt (hC c hc)
    (hcube.complete_A_C h.a_mem hc) hdc.symm (had h.a_mem hd)
  by_cases hsA : ∀ a ∈ A, G.Adj a s
  · -- if some `b ∈ B` sees `t`, then `b` and a neighbour in `A` show that `f` is odd
    refine h.false_of_none_in_B fun b hb => ?_
    obtain ⟨a, ha, hba⟩ := hcube.squareConnected.symm.exists_not_adj hb
    have hbt := h.seesAtMost_right hst (Or.inl ha) (Or.inl hb) (fun h => hba h.symm) (hsA a ha)
    refine hbt.seesNone fun hbt' => ?_
    obtain ⟨a', ha', hba'⟩ := hcube.squareConnected.symm.exists_adj hb
    exact Nat.not_even_iff_odd.mpr (odd_pathLength_of_one_step hG.isBerge hf hst
      ((hA a' ha').seesOnly (hsA a' ha')) (hbt.seesOnly hbt') hba'.symm) heven
  · push Not at hsA
    obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁s, ha₂s⟩ := hcube.squareConnected.exists_square_left
      (p := (G.Adj · s)) ⟨a, h.a_mem, h.adj_a⟩ hsA
    have ha₁ := hsq.a₁_mem
    have ha₂ := hsq.a₂_mem
    have hb₂ := hsq.b₂_mem
    have ha₂' := (hA a₂ ha₂).seesNone ha₂s
    have hb₂t := h.seesAtMost_right hst (Or.inl ha₁) (Or.inl hb₂) hsq.not_adj₁ ha₁s
    by_cases hb₂t' : G.Adj b₂ t
    · -- the paths `a₂-b₂`, `c-d` and `a₁-f` form a prism
      exact false_of_square_of_cons hG (hcube.isSquareIn ha₂ hb₂ hc hd hsq.adj₂ hdc.symm) hf hst
        ((hA a₁ ha₁).seesOnly ha₁s) ha₂' (hC c hc) (hb₂t.seesOnly hb₂t') hdt hsq.adj_left.symm
        (hcube.complete_A_C ha₁ hc).symm (fun h => hsq.not_adj₁ h.symm) fun h => had ha₁ hd h.symm
    · exact Nat.not_even_iff_odd.mpr (odd_pathLength_of_three_step hG.isBerge hf hst
        ((hA a₁ ha₁).seesOnly ha₁s) hdt ha₂' (hb₂t.seesNone hb₂t') hsq.adj_left hsq.adj₂
        (hcube.complete_B_D hb₂ hd) hsq.not_adj₁ (had ha₁ hd) (had ha₂ hd)) heven

/-- The case where some `b ∈ B` sees `s` and some `c ∈ C` sees `t`. -/
private theorem false_of_B_first (h : IsCrossPathAD G A B C D f s t a d) (hb : b ∈ B)
    (hbs : G.Adj b s) (hc : c ∈ C) (hct : G.Adj c t) : False := by
  have hG := h.toInF5
  have hcube := h.toIsCube
  have hf := h.isPathFrom
  have hst := h.ends_ne
  have hA := h.seesAtMost_A
  have hD := h.seesAtMost_D
  -- the pair `b, c` has the same property for the cube `(B, A, D, C)`
  have h' : IsCrossPathAD G B A D C f s t b c :=
    { h.toIsCrossPath.swap hcube, hcube.swap, hG with
      a_mem := hb, adj_a := hbs, d_mem := hc, adj_d := hct }
  have hB := h'.seesAtMost_A
  have hC := h'.seesAtMost_D
  have had := hcube.anticomplete_A_D
  -- a nonneighbour of `b` in `A` does not see `s`, and one of `c` in `D` does not see `t`
  obtain ⟨a', ha', hba'⟩ := hcube.squareConnected.symm.exists_not_adj hb
  obtain ⟨d', hd', hcd'⟩ := hcube.antisquareConnected.exists_not_adj hc
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁s, -⟩ := hcube.squareConnected.exists_square_left
    (p := (G.Adj · s)) ⟨a, h.a_mem, h.adj_a⟩
    ⟨a', ha', fun h' => hba' (h.adj_of_adj_first hcube (Or.inl ha') (Or.inl hb) h' hbs).symm⟩
  obtain ⟨c₁, d₁, d₂, c₂, hsq', hd₁t, hd₂t⟩ := hcube.antisquareConnected.exists_square_right
    (p := (G.Adj · t)) ⟨d, h.d_mem, h.adj_d⟩
    ⟨d', hd', fun h' => hcd' (h.reverse.adj_of_adj_first hcube (Or.inr hc) (Or.inr hd') hct h')⟩
  have ha₁ := hsq.a₁_mem
  have hb₂ := hsq.b₂_mem
  have hc₁ := hsq'.a₁_mem
  have hd₁ := hsq'.b₁_mem
  have hd₂ := hsq'.b₂_mem
  have hb₂s : ¬ G.Adj b₂ s := fun h' =>
    hsq.not_adj₁ (h.adj_of_adj_first hcube (Or.inl ha₁) (Or.inl hb₂) ha₁s h')
  have hc₁t : ¬ G.Adj c₁ t := fun h' =>
    hsq'.adj₁.2 (h.reverse.adj_of_adj_first hcube (Or.inr hc₁) (Or.inr hd₁) h' hd₁t)
  -- the paths `a-c` and `a₁-c₁-d₂-b₂-d₁` have different parity
  exact Nat.not_even_iff_odd.mpr
    (odd_pathLength_of_one_step hG.isBerge hf hst h.seesOnly_a ((hC c hc).seesOnly hct)
      (hcube.complete_A_C h.a_mem hc))
    (even_pathLength_of_four_step hG.isBerge hf hst ((hA a₁ ha₁).seesOnly ha₁s)
      ((hD d₁ hd₁).seesOnly hd₁t) ((hC c₁ hc₁).seesNone hc₁t) ((hD d₂ hd₂).seesNone hd₂t)
      ((hB b₂ hb₂).seesNone hb₂s) (hcube.complete_A_C ha₁ hc₁) hsq'.adj_compl₁
      (hcube.complete_B_D hb₂ hd₂).symm (hcube.complete_B_D hb₂ hd₁) (had ha₁ hd₂) hsq.not_adj₁
      (had ha₁ hd₁) (hcube.anticomplete_B_C.symm hc₁ hb₂) hsq'.adj₁.2
      fun h => hsq'.adj_right.2 h.symm)

/-- If some `c ∈ C` sees `s`, then the vertices of `B` see at most `t` on the path. -/
private theorem seesAtMost_B (h : IsCrossPathAD G A B C D f s t a d) (hc : c ∈ C)
    (hcs : G.Adj c s) : ∀ b ∈ B, SeesAtMost G f t b := fun _ hb =>
  h.seesAtMost_right h.ends_ne (Or.inr hc) (Or.inl hb) (h.anticomplete_B_C.symm hc hb) hcs

/-- If some `b ∈ B` sees `t`, then the vertices of `C` see at most `s` on the path. -/
private theorem seesAtMost_C (h : IsCrossPathAD G A B C D f s t a d) (hb : b ∈ B)
    (hbt : G.Adj b t) : ∀ c ∈ C, SeesAtMost G f s c := fun _ hc =>
  h.seesAtMost_left h.ends_ne (Or.inr hc) (Or.inl hb) (h.anticomplete_B_C.symm hc hb) hbt

/-- The case where some `b ∈ B` sees `t` and some `c ∈ C` sees `s`, and `f` has even length. -/
private theorem false_of_C_first_of_even (h : IsCrossPathAD G A B C D f s t a d)
    (heven : Even (pathLength f)) (hb : b ∈ B) (hbt : G.Adj b t) (hc : c ∈ C) (hcs : G.Adj c s) :
    False := by
  have hG := h.toInF5
  have hcube := h.toIsCube
  have hf := h.isPathFrom
  have hst := h.ends_ne
  have hA := h.seesAtMost_A
  have hD := h.seesAtMost_D
  have hB := h.seesAtMost_B hc hcs
  have hC := h.seesAtMost_C hb hbt
  have had := hcube.anticomplete_A_D
  -- an edge with one end seeing `s` and the other end seeing `t` would make `f` odd
  have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → G.Adj a s → ¬ G.Adj b t := fun a ha b hb hab has hbt =>
    Nat.not_even_iff_odd.mpr (odd_pathLength_of_one_step hG.isBerge hf hst
      ((hA a ha).seesOnly has) ((hB b hb).seesOnly hbt) hab) heven
  have hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d → G.Adj c s → ¬ G.Adj d t := fun c hc d hd hcd hcs hdt =>
    Nat.not_even_iff_odd.mpr (odd_pathLength_of_one_step hG.isBerge hf hst
      ((hC c hc).seesOnly hcs) ((hD d hd).seesOnly hdt) hcd) heven
  obtain ⟨a', ha', hba'⟩ := hcube.squareConnected.symm.exists_adj hb
  obtain ⟨d', hd', hcd'⟩ := hcube.antisquareConnected.exists_adj hc
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁s, ha₂s⟩ := hcube.squareConnected.exists_square_left
    (p := (G.Adj · s)) ⟨a, h.a_mem, h.adj_a⟩ ⟨a', ha', fun h => hAB a' ha' b hb hba'.symm h hbt⟩
  obtain ⟨c₁, d₁, d₂, c₂, hsq', hd₁t, -⟩ := hcube.antisquareConnected.exists_square_right
    (p := (G.Adj · t)) ⟨d, h.d_mem, h.adj_d⟩ ⟨d', hd', hCD c hc d' hd' hcd' hcs⟩
  have ha₁ := hsq.a₁_mem
  have ha₂ := hsq.a₂_mem
  have hb₂ := hsq.b₂_mem
  have hc₂ := hsq'.a₂_mem
  have hd₁ := hsq'.b₁_mem
  have ha₂' := (hA a₂ ha₂).seesNone ha₂s
  have hc₂' := (hC c₂ hc₂).seesNone fun hc₂s => hCD c₂ hc₂ d₁ hd₁ hsq'.adj_compl₂ hc₂s hd₁t
  by_cases hb₂t : G.Adj b₂ t
  · -- the paths `a₂-b₂`, `c₂-d₁` and `a₁-f` form a prism
    exact false_of_square_of_cons hG (hcube.isSquareIn ha₂ hb₂ hc₂ hd₁ hsq.adj₂ hsq'.adj_compl₂) hf
      hst ((hA a₁ ha₁).seesOnly ha₁s) ha₂' hc₂' ((hB b₂ hb₂).seesOnly hb₂t)
      ((hD d₁ hd₁).seesOnly hd₁t) hsq.adj_left.symm (hcube.complete_A_C ha₁ hc₂).symm
      (fun h => hsq.not_adj₁ h.symm) fun h => had ha₁ hd₁ h.symm
  · -- the path `a₁-a₂-b₂-d₁` has odd length
    exact Nat.not_even_iff_odd.mpr (odd_pathLength_of_three_step hG.isBerge hf hst
      ((hA a₁ ha₁).seesOnly ha₁s) ((hD d₁ hd₁).seesOnly hd₁t) ha₂' ((hB b₂ hb₂).seesNone hb₂t)
      hsq.adj_left hsq.adj₂ (hcube.complete_B_D hb₂ hd₁) hsq.not_adj₁ (had ha₁ hd₁) (had ha₂ hd₁))
      heven

/-- Let `f` have odd length, and let some `b ∈ B` see `t` and some `c ∈ C` see `s`. Then of two
adjacent vertices in `A` and `B`, the first one sees `s` exactly when the second one sees `t`.
Otherwise they form a path of length two with `d` or `c` whose middle vertex sees no vertex of `f`,
and this path closes `f` to an odd hole. -/
private theorem adj_first_iff_of_adj_A_B (h : IsCrossPathAD G A B C D f s t a d)
    (hodd : Odd (pathLength f)) (hb : b ∈ B) (hbt : G.Adj b t) (hc : c ∈ C) (hcs : G.Adj c s)
    {a' b' : V} (ha' : a' ∈ A) (hb' : b' ∈ B) (hab' : G.Adj a' b') :
    G.Adj a' s ↔ G.Adj b' t := by
  have hA := h.seesAtMost_A a' ha'
  have hB := h.seesAtMost_B hc hcs
  refine ⟨fun has => by_contra fun hbt' => ?_, fun hbt' => by_contra fun has => ?_⟩
  · exact not_seesNone_of_two_step h.isBerge h.isPathFrom hodd (hA.seesOnly has) h.seesOnly_d hab'
      (h.complete_B_D hb' h.d_mem) (h.anticomplete_A_D ha' h.d_mem) ((hB b' hb').seesNone hbt')
  · exact not_seesNone_of_two_step h.isBerge h.isPathFrom hodd
      ((h.seesAtMost_C hb hbt c hc).seesOnly hcs) ((hB b' hb').seesOnly hbt')
      (h.complete_A_C ha' hc).symm hab' (h.anticomplete_B_C.symm hc hb') (hA.seesNone has)

/-- Let `f` have odd length, and let some `b ∈ B` see `t` and some `c ∈ C` see `s`. Then of two
adjacent vertices in `C` and `D`, the first one sees `s` exactly when the second one sees `t`. -/
private theorem adj_first_iff_of_adj_C_D (h : IsCrossPathAD G A B C D f s t a d)
    (hodd : Odd (pathLength f)) (hb : b ∈ B) (hbt : G.Adj b t) (hc : c ∈ C) (hcs : G.Adj c s)
    {c' d' : V} (hc' : c' ∈ C) (hd' : d' ∈ D) (hcd' : G.Adj c' d') :
    G.Adj c' s ↔ G.Adj d' t := by
  have hC := h.seesAtMost_C hb hbt c' hc'
  have hD := h.seesAtMost_D d' hd'
  refine ⟨fun hcs' => by_contra fun hdt => ?_, fun hdt => by_contra fun hcs' => ?_⟩
  · exact not_seesNone_of_two_step h.isBerge h.isPathFrom hodd (hC.seesOnly hcs')
      ((h.seesAtMost_B hc hcs b hb).seesOnly hbt) hcd' (h.complete_B_D hb hd').symm
      (h.anticomplete_B_C.symm hc' hb) (hD.seesNone hdt)
  · exact not_seesNone_of_two_step h.isBerge h.isPathFrom hodd h.seesOnly_a (hD.seesOnly hdt)
      (h.complete_A_C h.a_mem hc') hcd' (h.anticomplete_A_D h.a_mem hd') (hC.seesNone hcs')

/-- The case where some `b ∈ B` sees `t` and some `c ∈ C` sees `s`, and `f` has odd length. -/
private theorem false_of_C_first_of_odd (h : IsCrossPathAD G A B C D f s t a d)
    (hcube : MaximalCube G A B C D) (hodd : Odd (pathLength f)) (hb : b ∈ B) (hbt : G.Adj b t)
    (hc : c ∈ C) (hcs : G.Adj c s) : False := by
  have ha := h.a_mem
  have has := h.adj_a
  have hf := h.isPathFrom
  have hst := h.ends_ne
  have hA := h.seesAtMost_A
  have hD := h.seesAtMost_D
  have hB := h.seesAtMost_B hc hcs
  have hC := h.seesAtMost_C hb hbt
  obtain ⟨hs, ht⟩ := hf.ends_mem
  have hK := hcube.toIsCube
  have had := hK.anticomplete_A_D
  have hcb := hK.anticomplete_B_C.symm
  have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → (G.Adj a s ↔ G.Adj b t) := fun _ ha' _ hb' =>
    h.adj_first_iff_of_adj_A_B hodd hb hbt hc hcs ha' hb'
  have hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d → (G.Adj c s ↔ G.Adj d t) := fun _ hc' _ hd' =>
    h.adj_first_iff_of_adj_C_D hodd hb hbt hc hcs hc' hd'
  -- the paths `a-b'`, `c-d'` and `f` form a prism, so `s` and `t` are adjacent
  obtain ⟨b', hb', hab'⟩ := hK.squareConnected.exists_adj ha
  obtain ⟨d', hd', hcd'⟩ := hK.antisquareConnected.exists_adj hc
  have hlen := pathLength_le_one_of_square h.toInF5 (hK.isSquareIn ha hb' hc hd' hab' hcd') hf hst
    ((hA a ha).seesOnly has) ((hC c hc).seesOnly hcs)
    ((hB b' hb').seesOnly ((hAB a ha b' hb' hab').mp has))
    ((hD d' hd').seesOnly ((hCD c hc d' hd' hcd').mp hcs))
  have hst' : G.Adj s t := hf.adj_ends_iff.mpr
    (le_antisymm hlen (hf.one_le_pathLength_of_ends_ne hst))
  have hsK := (h.minor s hs).notMem
  have htK := (h.minor t ht).notMem
  have hsD : VertexAnticomplete G s D := fun d hd h => hst ((hD d hd).eq_of_adj s hs h.symm)
  have hsB : VertexAnticomplete G s B := fun b hb h => hst ((hB b hb).eq_of_adj s hs h.symm)
  have htA : VertexAnticomplete G t A := fun a ha h => hst ((hA a ha).eq_of_adj t ht h.symm).symm
  have htC : VertexAnticomplete G t C := fun c hc h => hst ((hC c hc).eq_of_adj t ht h.symm).symm
  -- if `s` is complete to `C`, then `s` can be added to `A` and `t` to `B`
  have hsC : ∃ c ∈ C, ¬ G.Adj c s := by
    by_contra! hsC
    refine hcube.false_of_add_edge_AB hsK htK hst' (fun c hc => (hsC c hc).symm) hsD
      (fun d hd => ?_) htC ha hb' hab' has.symm (hsB b' hb')
      ((hAB a ha b' hb' hab').mp has).symm (htA a ha)
    obtain ⟨c, hc, hdc⟩ := hK.antisquareConnected.symm.exists_adj hd
    exact ((hCD c hc d hd hdc.symm).mp (hsC c hc)).symm
  obtain ⟨c₁, d₁, d₂, c₂, hsq', hc₁s, hc₂s⟩ := SquareConnected.exists_square_left
    hK.antisquareConnected (p := (G.Adj · s)) ⟨c, hc, hcs⟩ hsC
  have hc₂ := hsq'.a₂_mem
  have hd₁ := hsq'.b₁_mem
  have hd₂ := hsq'.b₂_mem
  have hd₁t : ¬ G.Adj d₁ t := fun h => hc₂s ((hCD c₂ hc₂ d₁ hd₁ hsq'.adj_compl₂).mpr h)
  have hd₂t := (hCD c₁ hsq'.a₁_mem d₂ hd₂ hsq'.adj_compl₁).mp hc₁s
  -- if `s` is complete to `A`, then `s` can be added to `C` and `t` to `D`
  have hsA : ∃ a ∈ A, ¬ G.Adj a s := by
    by_contra! hsA
    refine hcube.false_of_add_edge_CD hsK htK hst' (fun a ha => (hsA a ha).symm) hsB
      (fun b hb => ?_) htA hc₂ hd₁ hsq'.adj_compl₂ (fun h => hc₂s h.symm) (hsD d₁ hd₁)
      (htC c₂ hc₂) fun h => hd₁t h.symm
    obtain ⟨a, ha, hba⟩ := hK.squareConnected.symm.exists_adj hb
    exact ((hAB a ha b hb hba.symm).mp (hsA a ha)).symm
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁s, ha₂s⟩ := hK.squareConnected.exists_square_left
    (p := (G.Adj · s)) ⟨a, ha, has⟩ hsA
  have ha₁ := hsq.a₁_mem
  have hb₂ := hsq.b₂_mem
  have hb₂t : ¬ G.Adj b₂ t := fun h => ha₂s ((hAB a₂ hsq.a₂_mem b₂ hb₂ hsq.adj₂).mpr h)
  -- the path `a₁-c₂-d₁-b₂-d₂` closes `f` to an odd hole
  exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_four_step h.isBerge hf hst
    ((hA a₁ ha₁).seesOnly ha₁s) ((hD d₂ hd₂).seesOnly hd₂t) ((hC c₂ hc₂).seesNone hc₂s)
    ((hD d₁ hd₁).seesNone hd₁t) ((hB b₂ hb₂).seesNone hb₂t) (hK.complete_A_C ha₁ hc₂)
    hsq'.adj_compl₂ (hK.complete_B_D hb₂ hd₁).symm (hK.complete_B_D hb₂ hd₂) (had ha₁ hd₁)
    hsq.not_adj₁ (had ha₁ hd₂) (hcb hc₂ hb₂) hsq'.adj₂.2 hsq'.adj_right.2)

end IsCrossPathAD

/-- Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `f` be a cross path from `s` to
`t`. Then `s` has no neighbour in `A`, or `t` has no neighbour in `D`. -/
theorem IsCrossPath.false_of_adj_A_D (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (h : IsCrossPath G A B C D f s t) {a d : V} (ha : a ∈ A) (has : G.Adj a s) (hd : d ∈ D)
    (hdt : G.Adj d t) : False := by
  have had : IsCrossPathAD G A B C D f s t a d :=
    { h, hcube.toIsCube, hG with a_mem := ha, adj_a := has, d_mem := hd, adj_d := hdt }
  by_cases hB : ∃ b ∈ B, ∃ x ∈ f, G.Adj b x
  swap
  · push Not at hB
    exact had.false_of_none_in_B fun b hb => ⟨h.notMem (Or.inl (Or.inl (Or.inr hb))), hB b hb⟩
  by_cases hC : ∃ c ∈ C, ∃ x ∈ f, G.Adj c x
  swap
  · push Not at hC
    exact had.false_of_none_in_C fun c hc => ⟨h.notMem (Or.inl (Or.inr hc)), hC c hc⟩
  obtain ⟨b, hb, x, hx, hbx⟩ := hB
  obtain ⟨c, hc, y, hy, hcy⟩ := hC
  rcases h.ends c (Or.inr hc) b (Or.inl hb) (hcube.anticomplete_B_C.symm hc hb) y hy x hx hcy hbx
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases Nat.even_or_odd (pathLength f) with hpar | hpar
    exacts [had.false_of_C_first_of_even hpar hb hbx hc hcy,
      had.false_of_C_first_of_odd hcube hpar hb hbx hc hcy]
  · exact had.false_of_B_first hb hbx hc hcy

/-! ### Example -/

/-- On the path `0-1-2-3`, the edge `12` is a cross path for `({0}, ∅, ∅, {3})`: it leads from a
neighbour of `0` to a neighbour of `3`. -/
example : IsCrossPath (SimpleGraph.pathGraph 4) {0} ∅ ∅ {3} [1, 2] 1 2 where
  isPathFrom := isPathFrom_pair (by simp [SimpleGraph.pathGraph_adj])
  minor x hx := by
    rw [minorForCube_def]
    revert x
    simp only [SimpleGraph.IsCompleteBetween, Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
      SimpleGraph.pathGraph_adj, Set.subset_def, Set.union_empty, Set.empty_union, Set.mem_union,
      Set.mem_singleton_iff]
    decide
  ends := by simp [SimpleGraph.pathGraph_adj]

end PaperLib.PerfectGraph
