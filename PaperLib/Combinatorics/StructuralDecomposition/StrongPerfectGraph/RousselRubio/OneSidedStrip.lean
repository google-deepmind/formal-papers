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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import Mathlib.Tactic.TypeStar

/-!
# A vertex that misses a connected set

Let `G` be a graph of the class `F₇`, let `a-a₀-b₀-b` be a path, and let `A` be a connected set that
contains `b` and a neighbour of `a`, such that `a₀` has no neighbour in `A` and `b` is the only
neighbour of `b₀` in `A`. Let `Y` be an anticonnected set such that `a₀` and `b₀` are `Y`-complete
and `a` and `b` are not. Then some vertex of `Y` has no neighbour in `A`.

Suppose every vertex of `Y` has a neighbour in `A`. Close a path from `a` to `b` through `A` by `b₀`
and `a₀`. This hole has no hat in `Y`, so `Y` contains a leap `y₁, y₂` for it. Here `y₁` sees `a`
and not `b`, and `y₂` sees `b` and not `a`. The set `A ∪ {y₂}` catches the triangle `a₀ a y₁`, and
this gives a connected set `C` in `A \ {b}` that has neighbours of `a`, `b` and `y₁`. Now a parity
argument gives a vertex of `C` adjacent to both `a` and `b`. This vertex and the path `a-a₀-b₀-b`
form a hole of length five.

## Main results

* `exists_vertex_anticomplete_of_attached`: some vertex of `Y` has no neighbour in `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statements 17.2 and 17.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {F : Set V} {a a₀ b₀ b y₁ y₂ : V}

/-- The path `a-a₀-b₀-b` has its ends in `F`, and `a` and `b` are the only neighbours of `a₀` and
`b₀` in `F`. -/
private structure IsStrip (G : SimpleGraph V) (F : Set V) (a a₀ b₀ b : V) : Prop where
  /-- The two internal vertices are adjacent. -/
  adj : G.Adj a₀ b₀
  /-- The two ends are different. -/
  ne : a ≠ b
  /-- The two ends are not adjacent. -/
  not_adj : ¬ G.Adj a b
  /-- The end `a` is in `F`. -/
  left_mem : a ∈ F
  /-- The end `b` is in `F`. -/
  right_mem : b ∈ F
  /-- The only neighbour of `a₀` in `F` is `a`. -/
  left_adj_iff : ∀ f ∈ F, (G.Adj a₀ f ↔ f = a)
  /-- The only neighbour of `b₀` in `F` is `b`. -/
  right_adj_iff : ∀ f ∈ F, (G.Adj b₀ f ↔ f = b)

/-- The internal vertex `a₀` is not in `F`. Otherwise it is the end `b`, since `b` is the only
neighbour of `b₀` in `F`. But `a₀` is adjacent to `a`, and `b` is not. -/
private theorem IsStrip.left_notMem (h : IsStrip G F a a₀ b₀ b) : a₀ ∉ F := fun hm =>
  h.not_adj ((h.right_adj_iff a₀ hm).mp h.adj.symm ▸ (h.left_adj_iff a h.left_mem).mpr rfl).symm

/-- The internal vertex `b₀` is not in `F`, for the same reason. -/
private theorem IsStrip.right_notMem (h : IsStrip G F a a₀ b₀ b) : b₀ ∉ F := fun hm =>
  h.not_adj ((h.left_adj_iff b₀ hm).mp h.adj ▸ (h.right_adj_iff b h.right_mem).mpr rfl)

/-- The two vertices `y₁` and `y₂` are nonadjacent and see both internal vertices of the path
`a-a₀-b₀-b`. Moreover, `y₁` sees only the end `a`, and `y₂` sees only the end `b`. -/
private structure IsStripPair (G : SimpleGraph V) (F : Set V) (a a₀ b₀ b y₁ y₂ : V) : Prop
    extends IsStrip G F a a₀ b₀ b where
  /-- The vertices `y₁` and `y₂` are not adjacent. -/
  not_adj_pair : ¬ G.Adj y₁ y₂
  /-- The vertex `a₀` sees `y₁` and `y₂`. -/
  left_complete : VertexComplete G a₀ {y₁, y₂}
  /-- The vertex `b₀` sees `y₁` and `y₂`. -/
  right_complete : VertexComplete G b₀ {y₁, y₂}
  /-- The vertex `y₁` sees `a`. -/
  fst_left : G.Adj y₁ a
  /-- The vertex `y₁` misses `b`. -/
  fst_right : ¬ G.Adj y₁ b
  /-- The vertex `y₂` sees `b`. -/
  snd_right : G.Adj y₂ b
  /-- The vertex `y₂` misses `a`. -/
  snd_left : ¬ G.Adj y₂ a

/-- Reversing the path exchanges the two vertices of the pair. -/
private theorem IsStripPair.symm (h : IsStripPair G F a a₀ b₀ b y₁ y₂) :
    IsStripPair G F b b₀ a₀ a y₂ y₁ where
  adj := h.adj.symm
  ne := h.ne.symm
  not_adj h' := h.not_adj h'.symm
  left_mem := h.right_mem
  right_mem := h.left_mem
  left_adj_iff := h.right_adj_iff
  right_adj_iff := h.left_adj_iff
  not_adj_pair h' := h.not_adj_pair h'.symm
  left_complete := Set.pair_comm y₁ y₂ ▸ h.right_complete
  right_complete := Set.pair_comm y₁ y₂ ▸ h.left_complete
  fst_left := h.snd_right
  fst_right := h.snd_left
  snd_right := h.fst_left
  snd_left := h.fst_right

/-- A vertex adjacent to both `a₀` and `b₀` is not in `F`. -/
private theorem IsStrip.notMem_of_adj (h : IsStrip G F a a₀ b₀ b) {y : V} (ha : G.Adj a₀ y)
    (hb : G.Adj b₀ y) : y ∉ F :=
  fun hy => h.ne (((h.left_adj_iff y hy).mp ha).symm.trans ((h.right_adj_iff y hy).mp hb))

/-- In a Berge graph, no vertex of `F` sees both ends of the path `a-a₀-b₀-b`, since it would form
a hole of length five with the path. -/
private theorem IsStrip.not_adj_both_ends (hG : IsBerge G) (h : IsStrip G F a a₀ b₀ b) {x : V}
    (hx : x ∈ F) : ¬ (G.Adj x a ∧ G.Adj x b) := by
  rintro ⟨hxa, hxb⟩
  have ha := (h.left_adj_iff a h.left_mem).mpr rfl
  have hb := (h.right_adj_iff b h.right_mem).mpr rfl
  have hfour : IsPathFrom G [a, a₀, b₀, b] a b := ⟨isPathList_four_iff.mpr ⟨ha.symm, h.adj, hb,
    fun he => h.ne ((h.right_adj_iff a h.left_mem).mp he.symm), h.not_adj,
    fun he => h.ne ((h.left_adj_iff b h.right_mem).mp he).symm⟩, rfl, rfl⟩
  obtain ⟨w, hw, hxw⟩ :=
    exists_adj_interior_of_odd_pathLength hG hfour h.not_adj hxa hxb (by decide : Odd 3)
  rcases List.mem_pair.mp (show w ∈ [a₀, b₀] from hw) with rfl | rfl
  · exact hxa.ne ((h.left_adj_iff x hx).mp hxw.symm)
  · exact hxb.ne ((h.right_adj_iff x hx).mp hxw.symm)

/-- Let `P` be a path from `a` to `b` in `F`, and let `Y` be an anticonnected set such that `a₀` and
`b₀` are `Y`-complete and `a` and `b` are not. Then some vertex of `Y` misses `P`, or `Y` contains
two nonadjacent vertices that see only `a` and only `b` on `P`. These are the two outcomes of the
Roussel–Rubio lemma for the hole formed by `P`, `b₀` and `a₀`. -/
private theorem IsStrip.hat_or_leap [Finite V] (hG : InF7 G) (h : IsStrip G F a a₀ b₀ b)
    {Y : Set V} (hY : AnticonnectedSet G Y) (ha₀ : VertexComplete G a₀ Y)
    (hb₀ : VertexComplete G b₀ Y) (ha : ¬ VertexComplete G a Y) (hb : ¬ VertexComplete G b Y)
    {P : List V} (hP : IsPathFrom G P a b) (hPF : ∀ w ∈ P, w ∈ F) :
    (∃ y ∈ Y, ∀ w ∈ P, ¬ G.Adj y w) ∨ ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
      (∀ w ∈ P, (G.Adj y₁ w ↔ w = a)) ∧ ∀ w ∈ P, (G.Adj y₂ w ↔ w = b) := by
  have hP3 := hP.three_le_length_of_not_adj h.ne h.not_adj
  have ha₀P : a₀ ∉ P := fun hm => h.left_notMem (hPF _ hm)
  have hb₀P : b₀ ∉ P := fun hm => h.right_notMem (hPF _ hm)
  have hC : IsHoleList G (b₀ :: a₀ :: P) :=
    hP.isHoleList_of_two_attachments (by rw [pathLength.eq_1]; omega) h.adj
      ⟨ha₀P, fun w hw => h.left_adj_iff w (hPF w hw)⟩
      ⟨hb₀P, fun w hw => h.right_adj_iff w (hPF w hw)⟩
  have hCY : ∀ w ∈ b₀ :: a₀ :: P, w ∉ Y := by
    intro w hw hwY
    rcases List.mem_cons.mp hw with rfl | hw
    · exact G.irrefl (hb₀ _ hwY)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact G.irrefl (ha₀ _ hwY)
    · exact h.notMem_of_adj (ha₀ w hwY) (hb₀ w hwY) (hPF w hw)
  have h6 : 6 ≤ (b₀ :: a₀ :: P).length := by
    obtain ⟨k, hk⟩ := hG.isBerge.even_of_isHoleList hC
    simp only [List.length_cons] at hk ⊢
    omega
  -- there is no odd wheel, so `b₀` and `a₀` are the only `Y`-complete vertices of the hole
  have honly := only_two_complete hG.isBerge hG.not_isOddWheel hC h6 hY hCY
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) h.adj.symm hb₀ ha₀ (by
      intro w hw hadj hwY
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl rfl
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr rfl
      rcases hadj with hadj | hadj
      · exact (hb ((h.right_adj_iff w (hPF w hw)).mp hadj.symm ▸ hwY)).elim
      · exact (ha ((h.left_adj_iff w (hPF w hw)).mp hadj.symm ▸ hwY)).elim)
  rcases hat_or_leap_of_complete_edge G hG.isBerge Y hY _ hC hCY (by omega) b₀ a₀
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) h.adj.symm hb₀ ha₀ honly with
    ⟨y, hy, -, -, -, -, -, -, hyC⟩ | ⟨y₁, hy₁, y₂, hy₂, hleap | hleap⟩
  · exact Or.inl ⟨y, hy, fun w hw => hyC w (by simp [hw]) (fun he => hb₀P (he ▸ hw))
      fun he => ha₀P (he ▸ hw)⟩
  · exact Or.inr ⟨y₁, hy₁, y₂, hy₂, hleap.not_adj, hleap.adj_iff hP.head?_eq hP.getLast?_eq⟩
  · exact (not_isLeapForHole_swap hleap).elim

/-- Let `D` be a connected set in `F` that misses `a₀`, `b₀`, `y₁` and `y₂`, and let `x ∈ F` be a
vertex other than `a` and `b`. Suppose `x` and `b` have neighbours in `D`, and `y₁` sees `x`. Then
`y₂` and `b` see `x`. Let `Q` be a path from `x` to `b` through `D`. It closes a hole with `b₀` and
`y₁`, so its length is odd. If `y₂` misses `x`, then `y₁-Q-y₂-a₀-y₁` is an odd hole. If `b` misses
`x`, then `y₂` and `Q` form an odd hole. -/
private theorem IsStripPair.snd_adj_and_right_adj (hG : IsBerge G)
    (h : IsStripPair G F a a₀ b₀ b y₁ y₂) {D : Set V} (hD : ConnectedSet G D) (hDF : D ⊆ F)
    (haD : a ∉ D) (hbD : b ∉ D) (hy₁D : VertexAnticomplete G y₁ D)
    (hy₂D : VertexAnticomplete G y₂ D) {x : V} (hx : x ∈ F) (hxa : x ≠ a) (hxb : x ≠ b)
    (hxD : ∃ d ∈ D, G.Adj x d) (hbD' : ∃ d ∈ D, G.Adj b d) (hyx : G.Adj y₁ x) :
    G.Adj y₂ x ∧ G.Adj x b := by
  obtain ⟨Q, hQ, hQD⟩ := hD.exists_path_interior_in hxD hbD'
  have hQF : ∀ w ∈ Q, w ∈ F := fun w hw => by
    rcases hQ.eq_or_eq_or_mem_interior hw with rfl | rfl | hw
    exacts [hx, h.right_mem, hDF (hQD w hw)]
  have hy₁F := h.notMem_of_adj (h.left_complete y₁ (by simp)) (h.right_complete y₁ (by simp))
  have hy₂F := h.notMem_of_adj (h.left_complete y₂ (by simp)) (h.right_complete y₂ (by simp))
  have hy₁Q := hQ.adj_iff_eq_first hyx h.fst_right fun w hw => hy₁D w (hQD w hw)
  have hodd : Odd (pathLength Q) :=
    odd_pathLength_of_two_attachments hG hQ (hQ.one_le_pathLength_of_ends_ne hxb)
      (h.right_complete y₁ (by simp)).symm hy₁Q fun w hw => h.right_adj_iff w (hQF w hw)
  have haQ : a ∉ Q := fun hm => by
    rcases hQ.eq_or_eq_or_mem_interior hm with he | he | hm
    exacts [hxa he.symm, h.ne he, haD (hQD a hm)]
  have hy₂x : G.Adj y₂ x := by
    by_contra hnx
    obtain ⟨w, hw, haw⟩ := exists_adj_of_odd_pathLength_of_two_attachments hG hQ hodd h.not_adj_pair
      hy₁Q
      (hQ.adj_iff_eq_last hnx h.snd_right fun w hw => hy₂D w (hQD w hw))
      (h.left_complete y₁ (by simp)) (h.left_complete y₂ (by simp))
    exact haQ ((h.left_adj_iff w (hQF w hw)).mp haw ▸ hw)
  refine ⟨hy₂x, by_contra fun hnxb => ?_⟩
  obtain ⟨w, hw, hyw⟩ :=
    exists_adj_interior_of_odd_pathLength hG hQ hnxb hy₂x h.snd_right hodd
  exact hy₂D w (hQD w hw) hyw

/-- A connected set in `F \ {a, b}` cannot have neighbours of `a`, of `b`, and of `y₁` or `y₂`. -/
private theorem IsStripPair.not_connectedSet_of_attached [Finite V] (hG : InF7 G)
    (h : IsStripPair G F a a₀ b₀ b y₁ y₂) {C : Set V} (hCF : C ⊆ F \ {a, b})
    (haC : ∃ c ∈ C, G.Adj a c) (hbC : ∃ c ∈ C, G.Adj b c)
    (hyC : ∃ c ∈ C, G.Adj y₁ c ∨ G.Adj y₂ c) : ¬ ConnectedSet G C := by
  intro hC
  have haC' : a ∉ C := fun hm => (hCF hm).2 (Or.inl rfl)
  have hbC' : b ∉ C := fun hm => (hCF hm).2 (Or.inr rfl)
  -- the vertices `y₁` and `y₂` miss the interior of a path from `a` to `b` through `C`
  obtain ⟨P, hP, -, hPC, hPconn, ⟨p, hp, hap⟩, q, hq, hbq⟩ :=
    hC.exists_path_interior_attached h.ne h.not_adj haC hbC
  obtain ⟨haP, hbP⟩ := hP.ends_mem
  have hyP : ∀ w ∈ interior P, ¬ (G.Adj y₁ w ∨ G.Adj y₂ w) := by
    intro w hw
    obtain ⟨hwP, hwa, hwb⟩ := hP.mem_interior_iff.mp hw
    have hPF : ∀ w ∈ P, w ∈ F := fun w hw => by
      rcases hP.eq_or_eq_or_mem_interior hw with rfl | rfl | hw
      exacts [h.left_mem, h.right_mem, (hCF (hPC w hw)).1]
    rcases h.hat_or_leap hG (anticonnectedSet_pair h.not_adj_pair) h.left_complete h.right_complete
        (fun hc => h.snd_left (hc y₂ (by simp)).symm)
        (fun hc => h.fst_right (hc y₁ (by simp)).symm) hP hPF with
      ⟨y, rfl | rfl, hy⟩ | ⟨u, hu, v, hv, -, huP, hvP⟩
    · exact (hy a haP h.fst_left).elim
    · exact (hy b hbP h.snd_right).elim
    · have hua := (huP a haP).mpr rfl
      have hvb := (hvP b hbP).mpr rfl
      obtain rfl : u = y₁ := hu.resolve_right fun he => h.snd_left ((he : u = y₂) ▸ hua)
      obtain rfl : v = y₂ := hv.resolve_left fun he => h.fst_right (he ▸ hvb)
      rw [huP w hwP, hvP w hwP]
      exact fun hw => hw.elim hwa hwb
  -- grow the interior to a component `D` of the vertices of `C` that `y₁` and `y₂` miss
  have hPA : {w | w ∈ interior P} ⊆ {c ∈ C | ¬ (G.Adj y₁ c ∨ G.Adj y₂ c)} :=
    fun w hw => ⟨hPC w hw, hyP w hw⟩
  obtain ⟨D, hD, hpD⟩ := exists_isComponent_mem G _ (hPA hp)
  have hPD : ∀ w ∈ interior P, w ∈ D := hD.subset_of_connectedSet_of_mem hPconn hPA hp hpD
  obtain ⟨c, hcC, hyc⟩ := hyC
  obtain ⟨d, -, hdD, x, hxC, hxD, hdx⟩ := (hC.reachableIn subset_rfl (hPC p hp)
    hcC).exists_adj_of_mem_of_notMem hpD fun hcD => (hD.subset hcD).2 hyc
  have hyx : G.Adj y₁ x ∨ G.Adj y₂ x :=
    by_contra fun hyx => hxD (hD.mem_of_adj hdD ⟨hxC, hyx⟩ hdx)
  have hDF : D ⊆ F := fun w hw => (hCF (hD.subset hw).1).1
  have haD : a ∉ D := fun hm => haC' (hD.subset hm).1
  have hbD : b ∉ D := fun hm => hbC' (hD.subset hm).1
  have hy₁D : VertexAnticomplete G y₁ D := fun w hw hadj => (hD.subset hw).2 (Or.inl hadj)
  have hy₂D : VertexAnticomplete G y₂ D := fun w hw hadj => (hD.subset hw).2 (Or.inr hadj)
  have hxF := (hCF hxC).1
  have hxa : x ≠ a := fun he => haC' (he ▸ hxC)
  have hxb : x ≠ b := fun he => hbC' (he ▸ hxC)
  have hxD' : ∃ d ∈ D, G.Adj x d := ⟨d, hdD, hdx.symm⟩
  have h₁ := h.snd_adj_and_right_adj hG.isBerge hD.connectedSet hDF haD hbD hy₁D hy₂D hxF hxa hxb
    hxD' ⟨q, hPD q hq, hbq⟩
  have h₂ := h.symm.snd_adj_and_right_adj hG.isBerge hD.connectedSet hDF hbD haD hy₂D hy₁D hxF hxb
    hxa hxD' ⟨p, hPD p hp, hap⟩
  obtain ⟨hxa', hxb'⟩ : G.Adj x a ∧ G.Adj x b :=
    hyx.elim (fun hx => ⟨(h₂ (h₁ hx).1).2, (h₁ hx).2⟩) fun hx => ⟨(h₂ hx).2, (h₁ (h₂ hx).1).2⟩
  exact h.not_adj_both_ends hG.isBerge hxF ⟨hxa', hxb'⟩

/-- Let `G` be in `F₇`, let `A` be connected, let `Y` be anticonnected, and let `a-a₀-b₀-b` be a
path with `b ∈ A` and `a₀ ∉ A`, such that `a₀` and `b₀` are `Y`-complete and `a` and `b` are not.
Suppose `a` has a neighbour in `A`, `a₀` has none, and `b` is the only neighbour of `b₀` in `A`.
Then some vertex of `Y` has no neighbour in `A`. This is statement 17.3 of Chudnovsky, Robertson,
Seymour and Thomas (2006) for the set `F = A ∪ {a}`. -/
theorem exists_vertex_anticomplete_of_attached [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {A Y : Set V} (hA : ConnectedSet G A) (hY : AnticonnectedSet G Y) {a a₀ b₀ b : V}
    (haa₀ : G.Adj a a₀) (h₀ : G.Adj a₀ b₀) (hab₀ : ¬ G.Adj a b₀) (haA : ∃ v ∈ A, G.Adj a v)
    (ha₀A : a₀ ∉ A) (ha₀ : ∀ v ∈ A, ¬ G.Adj a₀ v) (hbA : b ∈ A) (hb₀b : G.Adj b₀ b)
    (hb₀ : ∀ v ∈ A, G.Adj b₀ v → v = b) (hab : ¬ G.Adj a b)
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y) :
    ∃ y ∈ Y, VertexAnticomplete G y A := by
  by_contra! hnot
  have hev : ∀ y ∈ Y, ∃ v ∈ A, G.Adj y v := fun y hy => by
    have := hnot y hy
    simpa only [VertexAnticomplete, not_forall, not_not, exists_prop] using this
  have haA' : a ∉ A := fun hm => ha₀ a hm haa₀.symm
  have hstrip : IsStrip G (A ∪ {a}) a a₀ b₀ b :=
    { adj := h₀
      ne := fun he => haA' (he ▸ hbA)
      not_adj := hab
      left_mem := Or.inr rfl
      right_mem := Or.inl hbA
      left_adj_iff := fun f hf => ⟨fun hadj => hf.resolve_left fun hf => ha₀ f hf hadj,
        fun he => he ▸ haa₀.symm⟩
      right_adj_iff := fun f hf => ⟨fun hadj => hf.elim (fun hf => hb₀ f hf hadj)
        fun he => (hab₀ (((he : f = a) ▸ hadj).symm)).elim, fun he => he ▸ hb₀b⟩ }
  have hF := hA.union_singleton haA
  obtain ⟨P, hP, hPF⟩ := hF.exists_isPathFrom hstrip.left_mem hstrip.right_mem
  obtain ⟨haP, hbP⟩ := hP.ends_mem
  rcases hstrip.hat_or_leap hG hY ha₀Y hb₀Y haY hbY hP hPF with
    ⟨y, hy, hyP⟩ | ⟨y₁, hy₁, y₂, hy₂, hyy, hy₁P, hy₂P⟩
  · -- `A ∪ {a}` catches the triangle `a₀ b₀ y`
    have hcatch : Catches G (A ∪ {a}) {a₀, b₀, y} :=
      catches_of_adj h₀ (ha₀Y y hy) (hb₀Y y hy) hF hstrip.left_notMem hstrip.right_notMem
        (hstrip.notMem_of_adj (ha₀Y y hy) (hb₀Y y hy)) ⟨a, Or.inr rfl, haa₀.symm⟩
        ⟨b, Or.inl hbA, hb₀b⟩ ((hev y hy).imp fun v hv => ⟨Or.inl hv.1, hv.2⟩)
    rcases cases_of_catches_of_two_unique_neighbours hG hcatch
        (fun f hf => (hstrip.left_adj_iff f hf).mp) (fun f hf => (hstrip.right_adj_iff f hf).mp)
        hstrip.ne with hadj | hadj | ⟨w, -, hrefl⟩
    exacts [hyP a haP hadj, hyP b hbP hadj, hab hrefl.reflection_adj₁₂]
  have hy₁a := (hy₁P a haP).mpr rfl
  have hy₁b : ¬ G.Adj y₁ b := fun hadj => hstrip.ne ((hy₁P b hbP).mp hadj).symm
  have hpair : IsStripPair G (A ∪ {a}) a a₀ b₀ b y₁ y₂ :=
    { hstrip with
      not_adj_pair := hyy
      left_complete := by
        rintro y (rfl | rfl)
        exacts [ha₀Y _ hy₁, ha₀Y _ hy₂]
      right_complete := by
        rintro y (rfl | rfl)
        exacts [hb₀Y _ hy₁, hb₀Y _ hy₂]
      fst_left := hy₁a
      fst_right := hy₁b
      snd_right := (hy₂P b hbP).mpr rfl
      snd_left := fun hadj => hstrip.ne ((hy₂P a haP).mp hadj) }
  -- `a` and `y₁` do not have equal or adjacent neighbours in `A`
  have hfar : ∀ v ∈ A, G.Adj a v → ∀ w ∈ A, G.Adj y₁ w → ¬ (v = w ∨ G.Adj v w) := by
    intro v hv hav w hw hyw hvw
    have hv' : v ∈ A \ {b} := ⟨hv, fun he => hab ((he : v = b) ▸ hav)⟩
    obtain ⟨C, hC, hvC⟩ := exists_isComponent_mem G (A \ {b}) hv'
    have hwC : w ∈ C := hvw.elim (fun he => he ▸ hvC) fun hadj =>
      hC.mem_of_adj hvC ⟨hw, fun he => hy₁b ((he : w = b) ▸ hyw)⟩ hadj
    refine hpair.not_connectedSet_of_attached hG (fun x hx => ⟨Or.inl (hC.subset hx).1, ?_⟩)
      ⟨v, hvC, hav⟩ (hA.exists_adj_of_isComponent_sdiff_singleton hbA hC ⟨v, hvC⟩)
      ⟨w, hwC, Or.inl hyw⟩ hC.connectedSet
    rintro (rfl | rfl)
    exacts [haA' (hC.subset hx).1, (hC.subset hx).2 rfl]
  -- `A ∪ {y₂}` catches the triangle `a₀ a y₁`
  rcases cases_of_attached_neighbour hG haa₀.symm (ha₀Y y₁ hy₁) hy₁a.symm (ha₀Y y₂ hy₂) hA ha₀A ha₀
      ⟨b, hbA, hpair.snd_right⟩ haA (hev y₁ hy₁) with
    hadj | hadj | ⟨f, hf, haf, hyf⟩ | ⟨v, hv, w, hw, hrefl⟩
  · exact hpair.snd_left hadj.symm
  · exact hyy hadj
  · exact hfar f hf haf f hf hyf (Or.inl rfl)
  · exact hfar v hv hrefl.adj₂ w hw hrefl.adj₃ (Or.inr hrefl.reflection_adj₂₃)

end PaperLib.PerfectGraph
