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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TwoSidedStrip.OppositePair
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The two vertices see only the ends

If no vertex of `Y` is anticomplete to `F`, the pair `y₁, y₂` with opposite end attachments exists,
and applying the last argument in both orientations shows that their only neighbours in `F` are `a`
and `b`.

## Main results

* `exists_anticomplete_or_opposite_pair`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
variable {V : Type*}
/-- A vertex `x₀` in a minimal good connector `F₀` adjacent to `y₁` or `y₂` must be adjacent to
both ends `a` and `b`, while missing `a₀` and `b₀`. -/
private theorem adj_both_ends_of_minimal_connector [Finite V]
    {G : SimpleGraph V} (hG : InF7 G) {F Y F₀ : Set V} (hFY : Disjoint F Y)
    {a₀ b₀ a b y₁ y₂ x₀ : V} (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F) (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a}) (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y) (hy₁y₂ : ¬ G.Adj y₁ y₂)
    (hy₁a : G.Adj y₁ a) (hy₁b : ¬ G.Adj y₁ b) (hy₂b : G.Adj y₂ b) (hy₂a : ¬ G.Adj y₂ a)
    (hF₀ : GoodConnector G F a b y₁ y₂ F₀)
    (hmin : ∀ S, GoodConnector G F a b y₁ y₂ S → F₀.ncard ≤ S.ncard)
    (hx₀F₀ : x₀ ∈ F₀) (hx₀y : G.Adj y₁ x₀ ∨ G.Adj y₂ x₀)
    (hNoPath : ∀ (P : List V), IsPathFrom G P a b → (∀ w ∈ P, w ∈ F) →
      ¬ ∃ w ∈ interior P, G.Adj y₁ w ∨ G.Adj y₂ w) :
    G.Adj x₀ a ∧ G.Adj x₀ b ∧ x₀ ≠ a ∧ x₀ ≠ b ∧ x₀ ≠ a₀ ∧ x₀ ≠ b₀ ∧
      ¬ G.Adj a₀ x₀ ∧ ¬ G.Adj b₀ x₀ := by
  classical
  have haa₀ : G.Adj a a₀ := (hpath.adj_iff (i := 0) (j := 1) (by simp) (by simp)).2 (by simp)
  have hnab : ¬ G.Adj a b := fun hadj => by
    have := (hpath.adj_iff (i := 0) (j := 3) (by simp) (by simp)).1 hadj; simp at this
  have hna₀b : ¬ G.Adj a₀ b := fun hadj => by
    have := (hpath.adj_iff (i := 1) (j := 3) (by simp) (by simp)).1 hadj; simp at this
  have hnb₀a : ¬ G.Adj b₀ a := fun hadj => by
    have := (hpath.adj_iff (i := 0) (j := 2) (by simp) (by simp)).1 hadj.symm; simp at this
  have hb₀b : G.Adj b₀ b := (hpath.adj_iff (i := 2) (j := 3) (by simp) (by simp)).2 (by simp)
  have hab : a ≠ b := isPathFrom_ends_ne ⟨hpath, by simp, by simp⟩ (by simp [pathLength])
  obtain ⟨hDconn, hx₀D, haD, hbD, hy₁D, hy₂D⟩ :=
    minimal_connector_delete G F a b y₁ y₂ ha hb hab hnab F₀ hF₀ hmin x₀ hx₀F₀ hx₀y hNoPath
  have hF₀sub : F₀ ⊆ F \ {a, b} := hF₀.1
  have hx₀pair := hF₀sub hx₀F₀
  have hx₀F : x₀ ∈ F := hx₀pair.1
  have hx₀a : x₀ ≠ a := fun he => hx₀pair.2 (by simp [he])
  have hx₀b : x₀ ≠ b := fun he => hx₀pair.2 (by simp [he])
  have hDsubF : F₀ \ {x₀} ⊆ F := fun _ hw => (hF₀sub hw.1).1
  have haDout : a ∉ F₀ \ {x₀} := fun hw => (hF₀sub hw.1).2 (by simp)
  have hbDout : b ∉ F₀ \ {x₀} := fun hw => (hF₀sub hw.1).2 (by simp)
  have hy₁Fout : y₁ ∉ F := fun hyF => Set.disjoint_left.mp hFY hyF hy₁Y
  have hy₂Fout : y₂ ∉ F := fun hyF => Set.disjoint_left.mp hFY hyF hy₂Y
  have ha₀Fout : a₀ ∉ F := fun h => ha₀ (Or.inl h)
  have hb₀Fout : b₀ ∉ F := fun h => hb₀ (Or.inl h)
  have ha₀_no : ∀ w ∈ F, w ≠ a → ¬ G.Adj a₀ w := fun w hwF hwa hadj =>
    hwa (by rw [← Set.mem_singleton_iff, ← ha₀F]; exact ⟨hwF, hadj⟩)
  have hb₀_no : ∀ w ∈ F, w ≠ b → ¬ G.Adj b₀ w := fun w hwF hwb hadj =>
    hwb (by rw [← Set.mem_singleton_iff, ← hb₀F]; exact ⟨hwF, hadj⟩)
  have ha₀x₀ : ¬ G.Adj a₀ x₀ := ha₀_no x₀ hx₀F hx₀a
  have hb₀x₀ : ¬ G.Adj b₀ x₀ := hb₀_no x₀ hx₀F hx₀b
  have ha₀D : VertexAnticomplete G a₀ (F₀ \ {x₀}) := fun w hw =>
    ha₀_no w (hDsubF hw) (fun he => haDout (he.symm ▸ hw))
  have hb₀D : VertexAnticomplete G b₀ (F₀ \ {x₀}) := fun w hw =>
    hb₀_no w (hDsubF hw) (fun he => hbDout (he.symm ▸ hw))
  have forceB (hy₁x : G.Adj y₁ x₀) : G.Adj y₂ x₀ ∧ G.Adj x₀ b :=
    force_end_edge G hG.isBerge (F₀ \ {x₀}) x₀ b y₁ y₂ b₀ a₀ hx₀b hDconn
      hx₀D hbD (fun h => hy₁Fout (hDsubF h)) (fun h => hy₂Fout (hDsubF h))
      (fun h => hb₀Fout (hDsubF h)) (fun h => ha₀Fout (hDsubF h))
      (fun he => hnab (by simpa [he] using hy₁a.symm)) (fun he => hy₂Fout (he ▸ hx₀F))
      (fun he => hb₀Fout (he ▸ hx₀F)) (fun he => ha₀Fout (he ▸ hx₀F))
      (fun he => ha₀Fout (he ▸ hb)) hy₁x hy₁b hy₂b hy₁y₂ hy₁D hy₂D
      (hb₀Y y₁ hy₁Y) hb₀b hb₀x₀ hb₀D (ha₀Y y₁ hy₁Y) (ha₀Y y₂ hy₂Y) ha₀x₀ hna₀b ha₀D
  have forceA (hy₂x : G.Adj y₂ x₀) : G.Adj y₁ x₀ ∧ G.Adj x₀ a :=
    force_end_edge G hG.isBerge (F₀ \ {x₀}) x₀ a y₂ y₁ a₀ b₀ hx₀a hDconn
      hx₀D haD (fun h => hy₂Fout (hDsubF h)) (fun h => hy₁Fout (hDsubF h))
      (fun h => ha₀Fout (hDsubF h)) (fun h => hb₀Fout (hDsubF h))
      (fun he => hnab (by simpa [he] using hy₂b)) (fun he => hy₁Fout (he ▸ hx₀F))
      (fun he => ha₀Fout (he ▸ hx₀F)) (fun he => hb₀Fout (he ▸ hx₀F))
      (fun he => hb₀Fout (he ▸ ha)) hy₂x hy₂a hy₁a (fun hadj => hy₁y₂ hadj.symm) hy₂D hy₁D
      (ha₀Y y₂ hy₂Y) haa₀.symm ha₀x₀ ha₀D (hb₀Y y₂ hy₂Y) (hb₀Y y₁ hy₁Y) hb₀x₀ hnb₀a hb₀D
  have hx₀ends : G.Adj x₀ a ∧ G.Adj x₀ b := by
    rcases hx₀y with hy₁x | hy₂x
    · obtain ⟨hy₂x, hx₀b'⟩ := forceB hy₁x; exact ⟨(forceA hy₂x).2, hx₀b'⟩
    · obtain ⟨hy₁x, hx₀a'⟩ := forceA hy₂x; exact ⟨hx₀a', (forceB hy₁x).2⟩
  exact ⟨hx₀ends.1, hx₀ends.2, hx₀a, hx₀b, fun he => ha₀Fout (he ▸ hx₀F),
    fun he => hb₀Fout (he ▸ hx₀F), ha₀x₀, hb₀x₀⟩

/-- In a two-sided strip, a vertex `y₁ ∈ Y` adjacent to `a` and missing `b` paired with a
nonadjacent `y₂ ∈ Y` adjacent to `b` and missing `a` has no other neighbour in `F`. -/
private theorem firstNoExtra [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) (hFb : ConnectedSet G (F \ {b}))
    (y₁ y₂ : V) (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y)
    (hy₁y₂ : ¬ G.Adj y₁ y₂)
    (hy₁a : G.Adj y₁ a) (hy₁b : ¬ G.Adj y₁ b)
    (hy₂b : G.Adj y₂ b) (hy₂a : ¬ G.Adj y₂ a) :
    VertexAnticomplete G y₁ (F \ {a}) := by
  classical
  have hfour : IsPathFrom G [a, a₀, b₀, b] a b := ⟨hpath, by simp, by simp⟩
  have hab : a ≠ b := isPathFrom_ends_ne hfour (by simp [pathLength])
  by_contra hnone
  have hExtra : ∃ f ∈ F \ {a}, G.Adj y₁ f := by
    by_contra hnoExtra
    exact hnone fun f hf hadj => hnoExtra ⟨f, hf, hadj⟩
  have hNoPath : ∀ (P : List V), IsPathFrom G P a b → (∀ w ∈ P, w ∈ F) →
      ¬ ∃ w ∈ interior P, G.Adj y₁ w ∨ G.Adj y₂ w := fun P hP hPF =>
    not_exists_interior_adj_pair G hG F Y hFY a₀ b₀ a b ha₀ hb₀ hpath
      ha₀Y hb₀Y ha₀F hb₀F y₁ y₂ hy₁Y hy₂Y hy₁y₂ hy₁a hy₁b hy₂b hy₂a P hP hPF
  obtain ⟨x, hxFa, hy₁x⟩ := hExtra
  have hxa : a ≠ x := (show x ≠ a from by simpa using hxFa.2).symm
  have hxb : x ≠ b := fun he => hy₁b (he ▸ hy₁x)
  obtain ⟨S, hSsub, hSconn, hxS, haS, hbS⟩ :=
    exists_connector_through G F a b x ha hb hxFa.1 hab hxa hxb hFa hFb
  obtain ⟨F₀, hF₀, hmin⟩ :=
    exists_min_nat (GoodConnector G F a b y₁ y₂) Set.ncard
      ⟨S, ⟨hSsub, hSconn, haS, hbS, Or.inl ⟨x, hxS, hy₁x⟩⟩⟩
  have hF₀' := hF₀
  obtain ⟨_, _, _, _, hF₀adj⟩ := hF₀'
  obtain ⟨x₀, hx₀F₀, hx₀y⟩ : ∃ x₀ ∈ F₀, G.Adj y₁ x₀ ∨ G.Adj y₂ x₀ := by
    rcases hF₀adj with ⟨x₀, hx₀, hyx₀⟩ | ⟨x₀, hx₀, hyx₀⟩
    · exact ⟨x₀, hx₀, Or.inl hyx₀⟩
    · exact ⟨x₀, hx₀, Or.inr hyx₀⟩
  obtain ⟨hx₀aAdj, hx₀bAdj, hx₀a, hx₀b, hx₀a₀, hx₀b₀, ha₀x₀, hb₀x₀⟩ :=
    adj_both_ends_of_minimal_connector hG hFY ha₀ hb₀ ha hb hpath ha₀Y hb₀Y ha₀F hb₀F
      hy₁Y hy₂Y hy₁y₂ hy₁a hy₁b hy₂b hy₂a hF₀ hmin hx₀F₀ hx₀y hNoPath
  have hx₀P : x₀ ∉ [a, a₀, b₀, b] := by simp [hx₀a, hx₀a₀, hx₀b₀, hx₀b]
  have hx₀int : ∀ w ∈ interior [a, a₀, b₀, b], ¬ G.Adj x₀ w := fun w hw => by
    rcases (by simpa [interior] using hw : w = a₀ ∨ w = b₀) with rfl | rfl
    · exact fun hadj => ha₀x₀ hadj.symm
    · exact fun hadj => hb₀x₀ hadj.symm
  have hfive : IsHoleList G (x₀ :: [a, a₀, b₀, b]) :=
    isHoleList_of_path_add_vertex hfour (by simp [pathLength]) hx₀aAdj hx₀bAdj hx₀P hx₀int
  have hev : Even (holeLength (x₀ :: [a, a₀, b₀, b])) := hG.isBerge.even_of_isHoleList hfive
  exact Nat.not_even_iff_odd.mpr ⟨2, rfl⟩ hev

/-- Let `G` be in `F₇`. Let `F` and `Y` be disjoint, with `F` connected and `Y` anticonnected. Let
`a-a₀-b₀-b` be a path with `a, b ∈ F` and `a₀, b₀` outside `F ∪ Y`, such that `a₀, b₀` are
`Y`-complete, `a, b` are not, and the only neighbours of `a₀` and `b₀` in `F` are `a` and `b`. If `F
\ {a}` and `F \ {b}` are connected, then some vertex of `Y` has no neighbour in `F`, or there are
nonadjacent `y₁, y₂ ∈ Y` whose only neighbours in `F` are `a` and `b` respectively. -/
theorem exists_anticomplete_or_opposite_pair [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) (hFb : ConnectedSet G (F \ {b})) :
    (∃ y ∈ Y, VertexAnticomplete G y F) ∨
    (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
      {f ∈ F | G.Adj y₁ f} = {a} ∧ {f ∈ F | G.Adj y₂ f} = {b}) := by
  classical
  by_cases hfirst : ∃ y ∈ Y, VertexAnticomplete G y F
  · exact Or.inl hfirst
  · right
    have hEvery : ∀ y ∈ Y, ∃ f ∈ F, G.Adj y f := by
      intro y hy
      by_contra hnone
      apply hfirst
      refine ⟨y, hy, ?_⟩
      intro f hf hadj
      exact hnone ⟨f, hf, hadj⟩
    obtain ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁y₂, hy₁a, hy₁b, hy₂b, hy₂a⟩ :=
      exists_opposite_end_pair G hG F Y hFY hF hY a₀ b₀ a b ha₀ hb₀ ha hb
        hpath ha₀Y hb₀Y haY hbY ha₀F hb₀F hEvery
    have hy₁anti : VertexAnticomplete G y₁ (F \ {a}) :=
      firstNoExtra G hG F Y hFY a₀ b₀ a b ha₀ hb₀ ha hb hpath
        ha₀Y hb₀Y ha₀F hb₀F hFa hFb y₁ y₂ hy₁Y hy₂Y hy₁y₂
        hy₁a hy₁b hy₂b hy₂a
    have hpathRev : IsPathList G [b, b₀, a₀, a] := by
      simpa using isPathList_reverse hpath
    have hy₂anti : VertexAnticomplete G y₂ (F \ {b}) :=
      firstNoExtra G hG F Y hFY b₀ a₀ b a hb₀ ha₀ hb ha hpathRev
        hb₀Y ha₀Y hb₀F ha₀F hFb hFa y₂ y₁ hy₂Y hy₁Y
        (fun hadj => hy₁y₂ hadj.symm) hy₂b hy₂a hy₁a hy₁b
    have hy₁set : {f ∈ F | G.Adj y₁ f} = ({a} : Set V) := by
      ext f
      constructor
      · intro hf
        have hfa : f = a := by
          by_contra hne
          exact hy₁anti f ⟨hf.1, by simpa using hne⟩ hf.2
        simp [hfa]
      · intro hf
        have hfa : f = a := by simpa using hf
        subst f
        exact ⟨ha, hy₁a⟩
    have hy₂set : {f ∈ F | G.Adj y₂ f} = ({b} : Set V) := by
      ext f
      constructor
      · intro hf
        have hfb : f = b := by
          by_contra hne
          exact hy₂anti f ⟨hf.1, by simpa using hne⟩ hf.2
        simp [hfb]
      · intro hf
        have hfb : f = b := by simpa using hf
        subst f
        exact ⟨hb, hy₂b⟩
    exact ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁y₂, hy₁set, hy₂set⟩

end PaperLib.PerfectGraph
