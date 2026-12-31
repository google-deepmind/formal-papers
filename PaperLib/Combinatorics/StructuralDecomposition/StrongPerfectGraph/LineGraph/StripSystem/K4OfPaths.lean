/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.OfRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import Mathlib.Tactic.FinCases

/-!
# An appearance of `K₄` from six paths

Take six disjoint paths `Q u v` in a Berge graph, one for each pair `u < v` of vertices of `K₄`.
Suppose the edges between two of them are as in a line graph. The paths of two edges at a vertex `c`
are joined by the edge between their ends at `c`, and the paths of disjoint edges are not joined.
This file shows that the six paths form an appearance of `K₄`, since they are the rungs of a strip
system. For this the parity of the path lengths must be right. The three paths of a triangle of `K₄`
form a hole, unless each of them is a single vertex. So their total length is odd. If this holds for
three of the four triangles, then it holds for the last one too, since each edge is in two of them.

If the appearance is degenerate, then the paths of some cycle of length four of `K₄` have length
zero. If the path of the edge `03` has positive length, then this cycle is `0`, `1`, `3`, `2`.

## Main definitions

* `MeetAtEnds`: two vertices are the ends of two paths at a common vertex of `K₄`
* `IsK4PathSystem`: the six paths

## Main results

* `IsK4PathSystem.exists_appearance`: the appearance of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V W : Type*} {G : SimpleGraph V} {Q : Fin 4 → Fin 4 → List V} {e : Fin 4 → Fin 4 → V}
  {u v w x : Fin 4} {y z : V}

/-- The vertices `y` and `z` are the ends of the paths of `uv` and `wx` at a common vertex of these
two edges. The end of the path of `uv` at `u` is `e u v`. -/
@[expose] def MeetAtEnds (e : Fin 4 → Fin 4 → V) (u v w x : Fin 4) (y z : V) : Prop :=
  (u = w ∧ y = e u v ∧ z = e w x) ∨ (u = x ∧ y = e u v ∧ z = e x w) ∨
    (v = w ∧ y = e v u ∧ z = e w x) ∨ (v = x ∧ y = e v u ∧ z = e x w)

/-- For `u < v` in `Fin 4`, the list `Q u v` is a path from `e u v` to `e v u`. The paths of two
different edges `uv` and `wx` of `K₄` are disjoint, and the only edges between them join their ends
at a common vertex of `uv` and `wx`. -/
structure IsK4PathSystem (G : SimpleGraph V) (Q : Fin 4 → Fin 4 → List V) (e : Fin 4 → Fin 4 → V) :
    Prop where
  /-- The list `Q u v` is a path from `e u v` to `e v u`. -/
  isPathFrom : ∀ u v, u < v → IsPathFrom G (Q u v) (e u v) (e v u)
  /-- Different paths are disjoint, and they are joined only at common vertices of their edges. It
  is enough to know this for one order of the two edges. -/
  ne_and_adj_iff : ∀ u v w x, u < v → w < x → (u < w ∨ u = w ∧ v < x) → ∀ y ∈ Q u v, ∀ z ∈ Q w x,
    y ≠ z ∧ (G.Adj y z ↔ MeetAtEnds e u v w x y z)

/-- The path of the edge `uv`, read from `u` to `v`. -/
private def rung (Q : Fin 4 → Fin 4 → List V) (u v : Fin 4) : List V :=
  if u < v then Q u v else (Q v u).reverse

private theorem rung_symm (huv : u ≠ v) : rung Q v u = (rung Q u v).reverse := by
  rcases huv.lt_or_gt with h | h <;> simp [rung, h, h.not_gt]

private theorem mem_rung_symm (huv : u ≠ v) : y ∈ rung Q v u ↔ y ∈ rung Q u v := by
  rw [rung_symm huv, List.mem_reverse]

/-- The first vertices of the paths of the edges at `c`. -/
private def heads (e : Fin 4 → Fin 4 → V) (c : Fin 4) : Set V := {x | ∃ d, c ≠ d ∧ x = e c d}

/-- If a condition on two edges of `K₄` does not depend on the directions of the edges and on their
order, then it is enough to check it for `u < v` and `w < x` in lexicographic order. -/
private theorem forall_edges {p : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop}
    (h₁ : ∀ {u v w x}, p u v w x → p v u w x) (h₂ : ∀ {u v w x}, p u v w x → p w x u v)
    (h : ∀ u v w x, u < v → w < x → (u < w ∨ u = w ∧ v < x) → p u v w x)
    (huv : u ≠ v) (hwx : w ≠ x) (hne : s(u, v) ≠ s(w, x)) : p u v w x := by
  wlog h1 : u < v generalizing u v
  · exact h₁ (this huv.symm (by rwa [Sym2.eq_swap]) (by omega))
  wlog h2 : w < x generalizing w x
  · exact h₂ (h₁ (h₂ (this hwx.symm (by rwa [Sym2.eq_swap (a := x)]) (by omega))))
  have hne' : ¬ (u = w ∧ v = x) := fun he => hne (by rw [he.1, he.2])
  by_cases h3 : u < w ∨ u = w ∧ v < x
  · exact h u v w x h1 h2 h3
  · exact h₂ (h w x u v h2 h1 (by omega))

/-- Let `x`, `y` and `z` be three vertices of a cycle of length four. If `x` and `y` are not
adjacent, then they are opposite on the cycle, so `z` is adjacent to both. -/
private theorem adj_of_four_cycle {H : SimpleGraph W} {a b c d x y z : W} (hab : H.Adj a b)
    (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a) (hx : x = a ∨ x = b ∨ x = c ∨ x = d)
    (hy : y = a ∨ y = b ∨ y = c ∨ y = d) (hz : z = a ∨ z = b ∨ z = c ∨ z = d) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hadj : ¬ H.Adj x y) : H.Adj x z ∧ H.Adj y z := by
  -- every vertex is adjacent to all others except one
  have key : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d →
      ∃ o, ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d → z = x ∨ z = o ∨ H.Adj x z := by
    rintro x (rfl | rfl | rfl | rfl)
    on_goal 1 => refine ⟨c, ?_⟩
    on_goal 2 => refine ⟨d, ?_⟩
    on_goal 3 => refine ⟨a, ?_⟩
    on_goal 4 => refine ⟨b, ?_⟩
    all_goals rintro z (rfl | rfl | rfl | rfl) <;>
      simp [hab, hbc, hcd, hda, hab.symm, hbc.symm, hcd.symm, hda.symm]
  obtain ⟨o, ho⟩ := key x hx
  obtain ⟨o', ho'⟩ := key y hy
  obtain rfl := ((ho y hy).resolve_left hxy.symm).resolve_right hadj
  obtain rfl := ((ho' x hx).resolve_left hxy).resolve_right fun h => hadj h.symm
  exact ⟨((ho z hz).resolve_left hxz.symm).resolve_left hyz.symm,
    ((ho' z hz).resolve_left hyz.symm).resolve_left hxz.symm⟩

namespace IsK4PathSystem

variable (h : IsK4PathSystem G Q e)
include h

private theorem isPathFrom_rung (huv : u ≠ v) : IsPathFrom G (rung Q u v) (e u v) (e v u) := by
  rcases huv.lt_or_gt with h' | h'
  · simpa only [rung, h', ite_true] using h.isPathFrom u v h'
  · simpa only [rung, h'.not_gt, ite_false] using (h.isPathFrom v u h').reverse

/-- The condition on two different paths does not depend on the directions of the edges and on their
order. -/
private theorem cross (huv : u ≠ v) (hwx : w ≠ x) (hne : s(u, v) ≠ s(w, x)) :
    ∀ y ∈ rung Q u v, ∀ z ∈ rung Q w x, y ≠ z ∧ (G.Adj y z ↔ MeetAtEnds e u v w x y z) := by
  refine forall_edges (p := fun u v w x => u ≠ v → w ≠ x → ∀ y ∈ rung Q u v, ∀ z ∈ rung Q w x,
    y ≠ z ∧ (G.Adj y z ↔ MeetAtEnds e u v w x y z)) ?_ ?_ ?_ huv hwx hne huv hwx
  · intro u v w x h hvu hwx y hy z hz
    refine ⟨(h hvu.symm hwx y ((mem_rung_symm hvu).mpr hy) z hz).1,
      (h hvu.symm hwx y ((mem_rung_symm hvu).mpr hy) z hz).2.trans ?_⟩
    simp only [MeetAtEnds, or_comm, or_left_comm]
  · intro u v w x h hwx huv y hy z hz
    refine ⟨(h huv hwx z hz y hy).1.symm, (G.adj_comm y z).trans
      ((h huv hwx z hz y hy).2.trans ?_)⟩
    simp only [MeetAtEnds, eq_comm (a := w), eq_comm (a := x), and_comm (a := z = _), or_left_comm]
  · intro u v w x huv hwx h' _ _
    simpa only [rung, huv, hwx, ite_true] using h.ne_and_adj_iff u v w x huv hwx h'

/-- The vertices of the path of `uv` that are first vertices of paths at `c`. -/
private theorem mem_heads_iff (huv : u ≠ v) (hy : y ∈ rung Q u v) (c : Fin 4) :
    y ∈ heads e c ↔ (c = u ∧ y = e u v) ∨ (c = v ∧ y = e v u) := by
  constructor
  · rintro ⟨d, hcd, rfl⟩
    by_cases hne : s(u, v) = s(c, d)
    · rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
    · exact absurd rfl
        (h.cross huv hcd hne _ hy _ (h.isPathFrom_rung hcd).ends_mem.1).1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨v, huv, rfl⟩, ⟨u, huv.symm, rfl⟩]

/-- The three paths of a triangle of `K₄` form a hole if they have at least four vertices together.
So this number is even. -/
private theorem even_length_triangle (hG : IsBerge G) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hlen : 4 ≤ (rung Q u v).length + (rung Q v w).length + (rung Q u w).length) :
    Even ((rung Q u v).length + (rung Q v w).length + (rung Q u w).length) := by
  have h1 := h.cross huv hvw (by simp [huv, huw, hvw])
  have h2 := h.cross huv huw (by simp [huv.symm, hvw])
  have h3 := h.cross hvw huw (by simp [huv.symm, hvw])
  simp only [MeetAtEnds, huv, huw, hvw, huv.symm, huw.symm, false_and, true_and, false_or, or_false]
    at h1 h2 h3
  have hP := (h.isPathFrom_rung huv).append (h.isPathFrom_rung hvw)
    (fun y hy hy' => (h1 y hy y hy').1 rfl) fun y hy z hz => (h1 y hy z hz).2
  have := even_length_add_of_ends_joined hG hP (h.isPathFrom_rung huw)
    (fun y hy hy' => (List.mem_append.mp hy).elim (fun hy => (h2 y hy y hy').1 rfl)
      fun hy => (h3 y hy y hy').1 rfl) ?_ (by rwa [List.length_append])
  · rwa [List.length_append] at this
  · -- the ends of the third path are joined to the ends of the other two at `u` and `w`
    intro y hy z hz
    rcases List.mem_append.mp hy with hy | hy
    · have hne : y ≠ e w v := fun h' =>
        (h1 y hy _ (h.isPathFrom_rung hvw).ends_mem.2).1 h'
      simp only [(h2 y hy z hz).2, hne, false_and, or_false]
    · have hne : y ≠ e u v := fun h' =>
        (h1 _ (h.isPathFrom_rung huv).ends_mem.1 y hy).1 h'.symm
      simp only [(h3 y hy z hz).2, hne, false_and, false_or]

/-- Suppose the path of `03` has at least two vertices, and the other five paths are not all single
vertices. Then the vertices of `K₄` have two colours such that a path has odd length exactly when
its ends have the same colour. -/
private theorem exists_colouring (hG : IsBerge G) (h03 : 2 ≤ (Q 0 3).length)
    (hlen : 6 ≤ (Q 0 1).length + (Q 0 2).length + (Q 1 2).length + (Q 1 3).length +
      (Q 2 3).length) :
    ∃ γ : Fin 4 → Bool, ∀ u v, u ≠ v → (Odd (pathLength (rung Q u v)) ↔ γ u = γ v) := by
  have hpos := fun u v huv => (h.isPathFrom u v huv).isPathList.length_pos
  have p01 := hpos 0 1 (by decide)
  have p02 := hpos 0 2 (by decide)
  have p12 := hpos 1 2 (by decide)
  have p13 := hpos 1 3 (by decide)
  have p23 := hpos 2 3 (by decide)
  have t := fun u v w huv hvw huw =>
    h.even_length_triangle (u := u) (v := v) (w := w) hG huv hvw huw
  have t012 := t 0 1 2 (by decide) (by decide) (by decide)
  have t013 := t 0 1 3 (by decide) (by decide) (by decide)
  have t023 := t 0 2 3 (by decide) (by decide) (by decide)
  have t123 := t 1 2 3 (by decide) (by decide) (by decide)
  simp only [rung, Fin.reduceLT, ite_true, Nat.even_iff] at t012 t013 t023 t123
  let γ : Fin 4 → Bool := ![true, decide (Odd (pathLength (Q 0 1))),
    decide (Odd (pathLength (Q 0 2))), decide (Odd (pathLength (Q 0 3)))]
  have key : ∀ u v, u < v → (Odd (pathLength (Q u v)) ↔ γ u = γ v) := by
    have : ∀ {u v : Fin 4}, u < v → (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
        (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by decide
    intro u v huv
    rcases this huv with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp only [γ, pathLength, Nat.odd_iff, Matrix.cons_val, decide_eq_decide,
        true_eq_decide_iff] <;>
      omega
  refine ⟨γ, fun u v huv => ?_⟩
  rcases huv.lt_or_gt with h | h
  · simpa only [rung, h, ite_true] using key u v h
  · simpa only [rung, h.not_gt, ite_false, pathLength_reverse, eq_comm] using key v u h

/-- Let `Q` be a system of six paths for `K₄` in a Berge graph. Suppose `Q 0 3` has at least two
vertices, and the other five paths are not all single vertices. Then `K₄` appears in `G`. If this
appearance is degenerate, then `Q 0 1`, `Q 0 2`, `Q 1 3` and `Q 2 3` are single vertices. -/
theorem exists_appearance (hG : IsBerge G) (h03 : 2 ≤ (Q 0 3).length)
    (hlen : 6 ≤ (Q 0 1).length + (Q 0 2).length + (Q 1 2).length + (Q 1 3).length +
      (Q 2 3).length) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        (DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H → (Q 0 1).length = 1 ∧
          (Q 0 2).length = 1 ∧ (Q 1 3).length = 1 ∧ (Q 2 3).length = 1) := by
  have hrung : ∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      IsUVRung G ⊤ (fun u v => {x | x ∈ rung Q u v}) (heads e) u v (rung Q u v) :=
    fun u v huv => ⟨huv, fun _ hy => hy, e u v, e v u, h.isPathFrom_rung huv.ne,
      fun y hy => by simp [h.mem_heads_iff huv.ne hy, huv.ne],
      fun y hy => by simp [h.mem_heads_iff huv.ne hy, huv.ne']⟩
  obtain ⟨γ, hγ⟩ := h.exists_colouring hG h03 hlen
  have hS : IsJStripSystem G (⊤ : SimpleGraph (Fin 4)) (fun u v => {x | x ∈ rung Q u v})
      (heads e) := by
    refine isJStripSystem_of_rungs hrung (fun u v huv y => (mem_rung_symm huv.ne).mpr)
      (fun u v w x huv hwx y hy hy' => by_contra fun hne =>
        (h.cross huv.ne hwx.ne hne y hy y hy').1 rfl)
      (fun c y ⟨d, hcd, hy⟩ => ⟨d, hcd, hy ▸ (h.isPathFrom_rung hcd).ends_mem.1⟩)
      (fun u v w x huv hwx hne y hy z hz => ?_) γ fun u v huv => hγ u v huv.ne
    rw [(h.cross huv.ne hwx.ne hne y hy z hz).2]
    simp only [h.mem_heads_iff huv.ne hy, h.mem_heads_iff hwx.ne hz, MeetAtEnds]
    constructor
    · rintro (⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩)
      exacts [⟨u, by simp [h, h']⟩, ⟨u, by simp [h, h']⟩, ⟨v, by simp [h, h']⟩,
        ⟨v, by simp [h, h']⟩]
    · rintro ⟨c, ⟨rfl, h⟩ | ⟨rfl, h⟩, ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩ <;> simp [h, h']
  have hJ : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by norm_num
  obtain ⟨n, H, hH⟩ := exists_formsLineGraph_of_rungs G hG ⊤ hJ _ _ hS
    ⟨hrung, fun u v huv => rung_symm huv.ne⟩
  refine ⟨n, H, _, hH.isAppearance, ?_⟩
  rintro (⟨-, a, b, c, d, -, hab, hbc, hcd, hda, hcover⟩ | ⟨hne, -⟩)
  · -- the vertices `0` and `3` are opposite on the cycle
    obtain ⟨ι, hι, hrange, hadj, -⟩ := exists_zero_rung_dictionary hJ hS hH
    have hmem : ∀ u, ι u = a ∨ ι u = b ∨ ι u = c ∨ ι u = d :=
      fun u => by simpa using hcover (hrange.subset ⟨u, rfl⟩)
    -- a path of length zero is a single vertex
    have hone : ∀ u v, u < v → H.Adj (ι u) (ι v) → (Q u v).length = 1 := fun u v huv h' => by
      have h0 := ((hadj u v).mp h').2
      have := (h.isPathFrom u v huv).isPathList.length_pos
      simp only [rung, huv, ite_true, pathLength] at h0
      omega
    have h03' : ¬ H.Adj (ι 0) (ι 3) := fun h' => by
      have := hone 0 3 (by decide) h'
      omega
    have key : ∀ w, 0 ≠ w → 3 ≠ w → H.Adj (ι 0) (ι w) ∧ H.Adj (ι 3) (ι w) := fun w h0 h3 =>
      adj_of_four_cycle hab hbc hcd hda (hmem 0) (hmem 3) (hmem w) (hι.ne (by decide)) (hι.ne h0)
        (hι.ne h3) h03'
    exact ⟨hone 0 1 (by decide) (key 1 (by decide) (by decide)).1,
      hone 0 2 (by decide) (key 2 (by decide) (by decide)).1,
      hone 1 3 (by decide) (key 1 (by decide) (by decide)).2.symm,
      hone 2 3 (by decide) (key 2 (by decide) (by decide)).2.symm⟩
  · exact absurd ⟨SimpleGraph.Iso.refl⟩ hne

end IsK4PathSystem

/-! ### An example -/

/-- A graph that contains the line graph of `K₄`. Its vertices are the unordered pairs of elements
of `Fin 4`, and two of them are adjacent when they share an element. -/
private def k4PathSystemWitness : SimpleGraph (Sym2 (Fin 4)) :=
  SimpleGraph.fromRel fun x y => ∃ v, v ∈ x ∧ v ∈ y

private instance : DecidableRel k4PathSystemWitness.Adj := fun x y => by
  unfold k4PathSystemWitness; infer_instance

/-- The six edges of `K₄` form six paths of length zero in its line graph. -/
example : IsK4PathSystem k4PathSystemWitness (fun u v => [s(u, v)]) fun u v => s(u, v) where
  isPathFrom u v _ := by
    rw [Sym2.eq_swap (a := v)]
    exact isPathFrom_singleton _ _
  ne_and_adj_iff := by
    simp only [List.mem_singleton, forall_eq, MeetAtEnds]
    decide

/-- The paths of the edges `01` and `12` meet at the end `1` of both edges. -/
example : MeetAtEnds (fun u v : Fin 4 => s(u, v)) 0 1 1 2 s(0, 1) s(1, 2) :=
  Or.inr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩))

end PaperLib.PerfectGraph
