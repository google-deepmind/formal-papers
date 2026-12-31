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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.K4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.NonlocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# An attachment inside a path of a prism

Let `G` be a Berge graph with no nondegenerate appearance of `K₄`. Let `F` be a connected set
outside a prism, with no major vertex. Suppose `F` attaches to an inner vertex of the path `R m` of
the prism and to a vertex of another path. Then `F` contains a path from a vertex that sees two
vertices of one triangle to a vertex that sees `R m`.

For the proof, take a shortest path in `F` between two such attachments. Then only its first vertex
`v` sees a path of the prism other than `R m`. The theorem on nonlocal attachments gives a path from
`s` to `t` with one of several patterns. In all patterns except the desired one, `s` and `t` both
see a path other than `R m`, so they are both equal to `v`. Then `v` is major, or it can be linked
onto a triangle although it sees only one vertex of it.

## Main results

* `exists_joinsTriangleToRung_of_interior`: a path from a pair of triangle vertices to `R m`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {F : Set V}

/-- Let `p` be a path from `v` to `w` outside the prism, where `w` sees a vertex of `R m` other than
`a m`, and only `v` sees paths other than `R m`. If a subpath from `s` to `t` joins the triangle `a`
to the path `R k`, then `k = m`. Otherwise `s = t = v`, and `v` can be linked onto the triangle `b`.
-/
private theorem eq_of_joinsTriangleToRung (hG : IsBerge G) {p : List V} {v w : V}
    (hp : IsPathOutsidePrism G a b R p v w) {m : Fin 3} {x : V} (hx : x ∈ R m) (hxa : x ≠ a m)
    (hwx : G.Adj w x) (honly : ∀ z ∈ p, ∀ l, l ≠ m → ∀ y ∈ R l, G.Adj z y → z = v) {f : List V}
    {s t : V} (hf : IsPathFrom G f s t) (hfp : ∀ z ∈ f, z ∈ p) {k : Fin 3}
    (hout : JoinsTriangleToRung G a R k f s t) : k = m := by
  obtain ⟨h, hp, hpR⟩ := hp
  by_contra hkm
  obtain ⟨hs, ht⟩ := hf.ends_mem
  obtain ⟨l, hlk, hlm⟩ := Fin.exists_ne_and_ne_of_two_lt k m (by decide)
  obtain ⟨y, hy, hya, hty⟩ := hout.exists_adj
  obtain rfl := honly s (hfp s hs) l hlm (a l) (h.a_mem l) (hout.adj hlk)
  obtain rfl := honly t (hfp t ht) k hkm y hy hty
  -- the vertex `t` sees no vertex of the triangle `b` except perhaps `b k`
  have hb : ∀ i, G.Adj t (b i) → i = k := fun i hi => by
    rcases hout.eq_of_adj hs (h.b_mem i) (h.a_ne_b k i).symm hi with ⟨-, -, he⟩ | ⟨-, he⟩
    exacts [absurd he.symm (h.ne i), he]
  have hcross : ∀ i j, i ≠ j → ∀ u ∈ R i, u ≠ a i → ∀ u' ∈ R j, G.Adj u u' → u = b i ∧ u' = b j :=
    fun i j hij u hu hua u' hu' huu' =>
      ((h.adj_iff hij hu hu').mp huu').resolve_left fun hc => hua hc.1
  -- the rest of the path and `R m` without `a m` form a connected set
  have hconn : ConnectedSet G (({z | z ∈ R m} \ {a m}) ∪ ({z | z ∈ p} \ {t})) := by
    refine (h.isPathFrom m).connectedSet_sdiff_first.union_of_adj
      hp.connectedSet_sdiff_first fun hne => ?_
    have hwt : w ≠ t := by
      rintro rfl
      obtain ⟨z, hz, hzw⟩ := hne
      exact hzw (by simpa [hp.eq_singleton_of_self] using hz)
    exact ⟨x, ⟨hx, hxa⟩, w, ⟨hp.ends_mem.2, hwt⟩, hwx.symm⟩
  have hside : ∀ i, i ≠ m → ∀ u ∈ ({z | z ∈ R m} \ {a m}) ∪ ({z | z ∈ p} \ {t}), ∀ u' ∈ R i,
      G.Adj u u' → u = b m ∧ u' = b i := by
    rintro i hi u (hu | hu) u' hu' huu'
    exacts [hcross m i hi.symm u hu.1 hu.2 u' hu' huu', absurd (honly u hu.1 i hi u' hu' huu') hu.2]
  have hdisj : ∀ i, i ≠ m →
      Disjoint (({z | z ∈ R m} \ {a m}) ∪ ({z | z ∈ p} \ {t})) {z | z ∈ R i} := by
    refine fun i hi => Set.disjoint_left.mpr ?_
    rintro u (hu | hu) hu'
    exacts [h.disjoint hi hu' hu.1, hpR hu.1 i hu']
  have hfirst : ∃ z ∈ ({z | z ∈ R m} \ {a m}) ∪ ({z | z ∈ p} \ {t}), G.Adj t z := by
    by_cases hwt : w = t
    · exact ⟨x, Or.inl ⟨hx, hxa⟩, hwt ▸ hwx⟩
    · obtain ⟨z, hz, htz⟩ := hp.isPathList.exists_adj_mem
        (hp.two_le_length_of_ends_ne (Ne.symm hwt)) hp.ends_mem.1
      exact ⟨z, Or.inr ⟨hz, htz.ne'⟩, htz⟩
  rcases adj_two_of_connectedSets hG (v := t) hconn (h.isPathFrom k).connectedSet_sdiff_first
    (h.isPathFrom l).isPathList.connectedSet_setOf_mem
    (Or.inl ⟨h.b_mem m, (h.ne m).symm⟩) ⟨h.b_mem k, (h.ne k).symm⟩ (h.b_mem l)
    (h.adj_b (Ne.symm hkm)) (h.adj_b hlm.symm) (h.adj_b hlk.symm)
    ((hdisj k hkm).mono_right Set.sdiff_subset) (hdisj l hlm)
    (Set.disjoint_left.mpr fun u hu hu' => h.disjoint hlk hu' hu.1)
    (fun u hu u' hu' => hside k hkm u hu u' hu'.1) (hside l hlm)
    (fun u hu u' hu' => hcross k l hlk.symm u hu.1 hu.2 u' hu') hfirst ⟨y, ⟨hy, hya⟩, hty⟩
    ⟨a l, h.a_mem l, hout.adj hlk⟩ with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  exacts [hkm (hb m h1).symm, hkm (hb m h1).symm, hlk (hb l h1)]

/-- Suppose `G` is a Berge graph without a nondegenerate appearance of `K₄`. Let `F` be a
connected set outside a prism, with no major vertex. Suppose an inner vertex `x` of the path `R m`
and a vertex of another path have neighbours in `F`. Then there is a path in `F` from `s` to `t`
such that, up to exchanging the triangles, `s` sees the two vertices `a l` with `l ≠ m`, `t` sees a
vertex of `R m` other than `a m`, and there are no other edges between the path and the prism,
except edges that end in `a m`. This is statement 10.3 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem exists_joinsTriangleToRung_of_interior (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G) (h : IsPrism G a b R) (hFR : ∀ z ∈ F, ∀ l, z ∉ R l)
    (hF : ConnectedSet G F) (hmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v) {m : Fin 3} {x : V}
    (hx : x ∈ interior (R m)) (hfx : ∃ z ∈ F, G.Adj z x)
    (hfy : ∃ l, l ≠ m ∧ ∃ y ∈ R l, ∃ z ∈ F, G.Adj z y) :
    ∃ f s t, IsPathFrom G f s t ∧ (∀ z ∈ f, z ∈ F) ∧
      (JoinsTriangleToRung G a R m f s t ∨ JoinsTriangleToRung G b R m f s t) := by
  obtain ⟨hxR, hxa, hxb⟩ := (h.isPathFrom m).mem_interior_iff.mp hx
  -- take a shortest path `p` in `F` from a neighbour of another path to a neighbour of `x`
  obtain ⟨p, ⟨v, w, hp, hpF, hwx, l₀, hl₀, y₀, hy₀, hvy⟩, hmin⟩ := exists_min_nat (fun p => ∃ v w,
    IsPathFrom G p v w ∧ (∀ z ∈ p, z ∈ F) ∧ G.Adj w x ∧ ∃ l, l ≠ m ∧ ∃ y ∈ R l, G.Adj v y)
    List.length <| by
      obtain ⟨w, hw, hwx⟩ := hfx
      obtain ⟨l, hl, y, hy, v, hv, hvy⟩ := hfy
      obtain ⟨p, hp, hpF⟩ := hF.exists_isPathFrom hv hw
      exact ⟨p, v, w, hp, hpF, hwx, l, hl, y, hy, hvy⟩
  obtain ⟨hv, hw⟩ := hp.ends_mem
  have hpR : ∀ z ∈ p, ∀ l, z ∉ R l := fun z hz => hFR z (hpF z hz)
  have hpmaj : ∀ z ∈ p, ¬ MajorForPrism G a b z := fun z hz => hmaj z (hpF z hz)
  -- only the first vertex of `p` sees a path other than `R m`
  have honly : ∀ z ∈ p, ∀ l, l ≠ m → ∀ y ∈ R l, G.Adj z y → z = v := by
    intro z hz l hl y hy hzy
    obtain ⟨L, M, rfl⟩ := List.append_of_mem hz
    have hzM : IsPathFrom G (z :: M) z w :=
      ⟨hp.isPathList.of_infix (List.suffix_append L _).isInfix (List.cons_ne_nil _ _), rfl,
        by simpa using hp.getLast?_eq⟩
    have hle := hmin (z :: M) ⟨z, w, hzM, fun u hu => hpF u (List.mem_append_right L hu), hwx, l,
      hl, y, hy, hzy⟩
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (by
      rw [List.length_append] at hle
      omega)
    exact Option.some_injective _ hp.head?_eq
  obtain ⟨f, s, t, hf, hfp, hout⟩ := exists_attached_path (F := {z | z ∈ p}) hG h hpR
    hp.isPathList.connectedSet_setOf_mem hpmaj
    (h.not_localForPrism hl₀.symm hxR ⟨w, hw, hwx⟩ hy₀ ⟨v, hv, hvy⟩ fun hxy =>
      ((h.adj_iff hl₀.symm hxR hy₀).mp hxy).elim (hxa ·.1) (hxb ·.1))
  obtain ⟨hs, ht⟩ := hf.ends_mem
  refine ⟨f, s, t, hf, fun z hz => hpF z (hfp z hz), ?_⟩
  rcases hout with hout | hout | ⟨k, hk⟩ | ⟨k, hk⟩
  · -- the two paths have no inner vertices, so `s = t = v` and `v` is major
    exfalso
    obtain ⟨i, j, hij, ⟨hi, hsa, hsb⟩, hj, hta, htb⟩ := hout.exists_adj_ends hG hK4
      ⟨h, hf, fun z hz => hpR z (hfp z hz)⟩
    have hm : (R m).length ≠ 2 := fun h2 => by
      have := List.length_pos_of_mem hx
      rw [length_interior] at this
      omega
    obtain rfl := honly s (hfp s hs) i (fun he => hm (he ▸ hi)) _ (h.a_mem i) hsa
    obtain rfl := honly t (hfp t ht) j (fun he => hm (he ▸ hj)) _ (h.a_mem j) hta
    exact hpmaj t hv ⟨⟨i, hsa, j, hta, hij⟩, i, hsb, j, htb, hij⟩
  · -- the vertices `s ≠ t` both see a path other than `R m`
    exfalso
    obtain ⟨hst, I, hI, hadj⟩ := hout
    obtain ⟨l, hlI, hlm⟩ := hI.exists_ne m
    exact hst ((honly s (hfp s hs) l hlm _ (h.a_mem l)
      ((hadj s hs l _ (h.a_mem l)).mpr ⟨hlI, Or.inl ⟨rfl, rfl⟩⟩)).trans
      (honly t (hfp t ht) l hlm _ (h.b_mem l)
        ((hadj t ht l _ (h.b_mem l)).mpr ⟨hlI, Or.inr ⟨rfl, rfl⟩⟩)).symm)
  · obtain rfl := eq_of_joinsTriangleToRung hG ⟨h, hp, hpR⟩ hxR hxa hwx honly hf hfp hk
    exact Or.inl hk
  · obtain rfl := eq_of_joinsTriangleToRung hG (IsPathOutsidePrism.swap ⟨h, hp, hpR⟩)
      (List.mem_reverse.mpr hxR) hxb hwx
      (fun z hz l hl y hy => honly z hz l hl y (List.mem_reverse.mp hy)) hf hfp
      (JoinsTriangleToRung.of_reverse (by simpa using hk))
    exact Or.inr hk

end PaperLib.PerfectGraph
