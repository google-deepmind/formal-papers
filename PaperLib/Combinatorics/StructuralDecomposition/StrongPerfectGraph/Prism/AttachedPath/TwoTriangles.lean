/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import Mathlib.Tactic.TypeStar

/-!
# Paths attached to the two triangles of a prism

Let `f` be a path from `s` to `t ≠ s` outside a prism of a Berge graph. Suppose every edge between
them joins `s` to the triangle `a` or `t` to the triangle `b`. If the attachments of `f` are not
local, then there are two cases. Either `s` sees `a l` exactly when `t` sees `b l`, and this holds
for at least two indices `l`. Or one of `s` and `t` sees two vertices of its triangle and the other
one sees the third vertex of the other triangle. This follows from the parity of the holes that
consist of `f` and one path `R l` of the prism, and possibly one or two more vertices.

## Main results

* `joinsTriangles_of_two_triangles`: the two cases

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V}
  {s t : V}

/-- The path `f` from `s` to `t` lies outside the prism with paths `R 0, R 1, R 2`. Every edge
between them joins `s` to a vertex `a l` or `t` to a vertex `b l`. -/
private structure AttachedToTriangles (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (f : List V) (s t : V) : Prop extends IsPathOutsidePrism G a b R f s t where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- The ends of the path are different. -/
  ne : s ≠ t
  /-- Every edge joins `s` to a vertex `a l` or `t` to a vertex `b l`. -/
  edge {z : V} (hz : z ∈ f) {l : Fin 3} {y : V} (hy : y ∈ R l) (hzy : G.Adj z y) :
    (z = s ∧ y = a l) ∨ (z = t ∧ y = b l)

namespace AttachedToTriangles

/-- The conditions do not change when the two triangles are exchanged and the path is reversed. -/
private theorem swap (h : AttachedToTriangles G a b R f s t) :
    AttachedToTriangles G b a (fun l => (R l).reverse) f.reverse t s where
  toIsPathOutsidePrism := h.toIsPathOutsidePrism.swap.reverse
  isBerge := h.isBerge
  ne := h.ne.symm
  edge hz _ _ hy hzy := (h.edge (List.mem_reverse.mp hz) (List.mem_reverse.mp hy) hzy).symm

/-- If `s` sees `a l` and `t` sees `b l`, then `f` and `R l` form a hole. -/
private theorem even_of_adj_of_adj (h : AttachedToTriangles G a b R f s t) {l : Fin 3}
    (hs : G.Adj s (a l)) (ht : G.Adj t (b l)) : Even (f.length + (R l).length) := by
  refine even_length_add_of_ends_joined h.isBerge h.isPathFrom (h.prism.isPathFrom l)
    (fun z hz => h.notMem hz l) (fun z hz y hy => ⟨h.edge hz hy, ?_⟩) ?_
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hs, ht]
  · have := h.isPathFrom.two_le_length_of_ends_ne h.ne
    have := h.prism.two_le_length l
    omega

/-- If `s` sees `a i` but not `a l`, then the path `R l` with `a i` added in front leads from a
neighbour of `s` to `b l`, and has no other edges to `f` than the ones at its ends. -/
private theorem isPathFrom_cons (h : AttachedToTriangles G a b R f s t) {i l : Fin 3}
    (hi : G.Adj s (a i)) (hl : ¬ G.Adj s (a l)) :
    IsPathFrom G (a i :: R l) (a i) (b l) ∧ (∀ z ∈ f, z ∉ a i :: R l) ∧
      ∀ z ∈ f, ∀ y ∈ a i :: R l, G.Adj z y ↔ (z = s ∧ y = a i) ∨ (z = t ∧ y = b l ∧ G.Adj t (b l))
    := by
  have hil : i ≠ l := by rintro rfl; exact hl hi
  refine ⟨(h.prism.isPathFrom l).cons_of_seesOnly
    ⟨h.prism.disjoint hil (h.prism.a_mem i), fun y hy => ⟨fun hy' =>
      h.prism.eq_a_of_adj hil.symm hy hy'.symm, fun he => he ▸ h.prism.adj_a hil⟩⟩, ?_, ?_⟩
  · intro z hz hz'
    rcases List.mem_cons.mp hz' with rfl | hz'
    exacts [h.notMem hz i (h.prism.a_mem i), h.notMem hz l hz']
  · intro z hz y hy
    constructor
    · intro hzy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl ⟨((h.edge hz (h.prism.a_mem i) hzy).resolve_right
          fun hc => h.prism.ne i hc.2).1, rfl⟩
      · rcases h.edge hz hy hzy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [absurd hzy hl, Or.inr ⟨rfl, rfl, hzy⟩]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, ht⟩)
      exacts [hi, ht]

/-- If `t` sees `b l` and `s` sees some `a i` but not `a l`, then `f`, `R l` and `a i` form a hole.
-/
private theorem even_of_adj_of_not_adj (h : AttachedToTriangles G a b R f s t) {i l : Fin 3}
    (hi : G.Adj s (a i)) (hl : ¬ G.Adj s (a l)) (ht : G.Adj t (b l)) :
    Even (f.length + (R l).length + 1) := by
  obtain ⟨hp, hd, hc⟩ := h.isPathFrom_cons hi hl
  simp only [ht, and_true] at hc
  have := even_length_add_of_ends_joined h.isBerge h.isPathFrom hp hd hc (by
      have := h.isPathFrom.two_le_length_of_ends_ne h.ne
      have := h.prism.two_le_length l
      rw [List.length_cons]; omega)
  rwa [List.length_cons, ← add_assoc] at this

/-- If `s` sees `a i` but not `a l`, and `t` sees `b j` but not `b l`, where `i, j, l` are distinct,
then `f`, `R l`, `a i` and `b j` form a hole. -/
private theorem even_of_not_adj_of_not_adj (h : AttachedToTriangles G a b R f s t) {i j l : Fin 3}
    (hij : i ≠ j) (hi : G.Adj s (a i)) (hl : ¬ G.Adj s (a l)) (hj : G.Adj t (b j))
    (hl' : ¬ G.Adj t (b l)) : Even (f.length + (R l).length) := by
  obtain ⟨hp, hd, hc⟩ := h.isPathFrom_cons hi hl
  have hjl : j ≠ l := by rintro rfl; exact hl' hj
  have hp' := hp.concat (h.prism.adj_b hjl) (t := b j) (by
    intro hb
    rcases List.mem_cons.mp hb with hb | hb
    exacts [h.prism.a_ne_b i j hb.symm, h.prism.disjoint hjl (h.prism.b_mem j) hb]) (by
    rintro y hy hyb hby
    rcases List.mem_cons.mp hy with rfl | hy
    exacts [h.prism.ne i (h.prism.eq_b_of_adj hij (h.prism.a_mem i) hby.symm),
      hyb (h.prism.eq_b_of_adj hjl.symm hy hby.symm)])
  have := even_length_add_of_ends_joined h.isBerge h.isPathFrom hp' (fun z hz hz' => ?_)
    (fun z hz y hy => ?_) (by
      have := h.isPathFrom.two_le_length_of_ends_ne h.ne
      have := h.prism.two_le_length l
      rw [List.length_append, List.length_cons]; omega)
  · rw [List.length_append, List.length_cons, List.length_singleton] at this
    rw [Nat.even_iff] at this ⊢
    omega
  · rcases List.mem_append.mp hz' with hz' | hz'
    exacts [hd z hz hz', h.notMem hz j (List.mem_singleton.mp hz' ▸ h.prism.b_mem j)]
  · rcases List.mem_append.mp hy with hy | hy
    · have hyb : y ≠ b j := by
        rintro rfl
        rcases List.mem_cons.mp hy with hy | hy
        exacts [h.prism.a_ne_b i j hy.symm, h.prism.disjoint hjl (h.prism.b_mem j) hy]
      simp [hc z hz y hy, hl', hyb]
    · obtain rfl := List.mem_singleton.mp hy
      constructor
      · exact fun hzy => (h.edge hz (h.prism.b_mem j) hzy).imp
          (fun hc => absurd hc.2.symm (h.prism.ne j)) fun hc => ⟨hc.1, rfl⟩
      · rintro (⟨-, he⟩ | ⟨rfl, -⟩)
        exacts [absurd he.symm (h.prism.a_ne_b i j), hj]

/-- If `s` sees exactly the vertices `a l` with `l ≠ m`, and `t` sees `b m`, then the third
alternative holds. -/
private theorem joinsTriangleToRung (h : AttachedToTriangles G a b R f s t) {m : Fin 3}
    (hs : ∀ l, l ≠ m → G.Adj s (a l)) (ht : ∀ l, G.Adj t (b l) ↔ l = m) :
    JoinsTriangleToRung G a R m f s t where
  adj {l} := hs l
  exists_adj := ⟨b m, h.prism.b_mem m, (h.prism.ne m).symm, (ht m).mpr rfl⟩
  eq_of_adj {x} hx {l y} hy hne hxy := by
    rcases h.edge hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, fun he => hne (he ▸ rfl), rfl⟩, Or.inr ⟨rfl, (ht l).mp hxy⟩]

end AttachedToTriangles

/-- Let `f` be a path from `s` to `t ≠ s` outside a prism of a Berge graph, such that every edge
between them joins `s` to the triangle `a` or `t` to the triangle `b`. Suppose `s` sees `a i` and
`t` sees `b j` for some `i ≠ j`. Then either there is a set of at least two indices `l` such that
the edges are the ones from `s` to `a l` and from `t` to `b l`. Or, up to exchanging the triangles,
`s` sees two vertices of the triangle `a` and `t` sees one vertex, the third one of the triangle
`b`. -/
theorem joinsTriangles_of_two_triangles (hG : IsBerge G) (hf : IsPathOutsidePrism G a b R f s t)
    (hst : s ≠ t)
    (hedge : ∀ z ∈ f, ∀ l, ∀ y ∈ R l, G.Adj z y → (z = s ∧ y = a l) ∨ (z = t ∧ y = b l))
    {i j : Fin 3} (hij : i ≠ j) (hi : G.Adj s (a i)) (hj : G.Adj t (b j)) :
    JoinsTriangles G a b R f s t ∨ (∃ m, JoinsTriangleToRung G a R m f s t) ∨
      ∃ m, JoinsTriangleToRung G b R m f.reverse t s := by
  have h : AttachedToTriangles G a b R f s t :=
    ⟨hf, hG, hst, fun hz _ _ hy => hedge _ hz _ _ hy⟩
  have hpar := h.prism.even_length_iff hG
  by_cases heven : Even (f.length + (R i).length)
  · -- `s` sees `a l` exactly when `t` sees `b l`
    have heven' : ∀ l, ¬ Even (f.length + (R l).length + 1) := by
      intro l
      have := hpar i l
      grind
    have hiff : ∀ l, G.Adj s (a l) ↔ G.Adj t (b l) := by
      refine fun l => ⟨fun hs => by_contra fun ht => heven' l ?_, fun ht => by_contra fun hs =>
        heven' l (h.even_of_adj_of_not_adj hi hs ht)⟩
      simpa using h.swap.even_of_adj_of_not_adj hj ht hs
    refine Or.inl ⟨hst, {l | G.Adj s (a l)}, ⟨i, hi, j, (hiff j).mpr hj, hij⟩,
      fun x hx l y hy => ⟨fun hxy => ?_, ?_⟩⟩
    · rcases hedge x hx l y hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hxy, Or.inl ⟨rfl, rfl⟩⟩, ⟨(hiff l).mpr hxy, Or.inr ⟨rfl, rfl⟩⟩]
    · rintro ⟨hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [hl, (hiff l).mp hl]
  · -- no index `l` has both edges, and every index has one of them
    have hodd : ∀ l, ¬ Even (f.length + (R l).length) := by
      intro l
      have := hpar i l
      grind
    have hnot : ∀ l, G.Adj s (a l) → ¬ G.Adj t (b l) := fun l hs ht =>
      hodd l (h.even_of_adj_of_adj hs ht)
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    have hk : G.Adj s (a k) ∨ G.Adj t (b k) := by
      by_contra! hno
      exact hodd k (h.even_of_not_adj_of_not_adj hij hi hno.1 hj hno.2)
    have hcases : ∀ l, l = i ∨ l = j ∨ l = k := by omega
    refine Or.inr (hk.imp (fun hs => ⟨j, h.joinsTriangleToRung (fun l hl => ?_) fun l => ?_⟩)
      fun ht => ⟨i, (h.swap.joinsTriangleToRung (fun l hl => ?_) fun l => ?_).of_reverse⟩)
    · rcases hcases l with rfl | rfl | rfl
      exacts [hi, absurd rfl hl, hs]
    · rcases hcases l with rfl | rfl | rfl
      exacts [iff_of_false (hnot _ hi) hij, iff_of_true hj rfl, iff_of_false (hnot _ hs) hkj]
    · rcases hcases l with rfl | rfl | rfl
      exacts [absurd rfl hl, hj, ht]
    · rcases hcases l with rfl | rfl | rfl
      exacts [iff_of_true hi rfl, iff_of_false (fun hs => hnot _ hs hj) hij.symm,
        iff_of_false (fun hs => hnot _ hs ht) hki]

end PaperLib.PerfectGraph
