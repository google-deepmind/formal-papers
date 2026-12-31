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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.ReplacedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.MajorAnticonnectedSaturates
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import Mathlib.Tactic.TypeStar

/-!
# A major vertex for an even prism

Let `G` be a Berge graph with no nondegenerate appearance of `K₄`. If some vertex is major for an
even prism, then the graph admits a balanced skew partition.

Choose an even prism and a nonempty anticonnected set `Y` of major vertices for it, such that as few
vertices of the two triangles as possible are complete to `Y`, and then with `Y` as large as
possible. At least two vertices of each triangle are complete to `Y`, so there is a path `R m` of
the prism with both ends complete to `Y`. Let `Z` consist of `Y`, of these two ends, and of the
vertices outside the prism that are complete to `Y`.

The vertices outside `Z` do not form a connected set. Otherwise there is a connected set `F` outside
the prism and outside `Z` that sees an inner vertex of `R m` and a vertex of another path. No vertex
of `F` is major, since `Y` is as large as possible. By the theorem on interior attachments, `F`
contains a path from a vertex `s` that sees two vertices of one triangle to a vertex that sees
`R m`. So we can replace one end of `R m` by `s`. The vertices of `Y` stay major, but `s` is not
complete to `Y`, which contradicts the choice of the prism.

So `Z` and its complement form a skew partition. It is loose, because some vertex of a triangle
outside `Z` is complete to `Y`.

## Main results

* `balancedSkewPartition_of_major_evenPrism`: a major vertex gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {Y : Set V}

/-- The lists `R 0, R 1, R 2` form an even prism, and `Y` is a nonempty anticonnected set of major
vertices for it. -/
private structure IsMajorSet (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (Y : Set V) : Prop extends IsEvenPrism G a b R where
  /-- The set `Y` is not empty. -/
  nonempty : Y.Nonempty
  /-- The set `Y` is anticonnected. -/
  anticonnectedSet : AnticonnectedSet G Y
  /-- Every vertex of `Y` is major for the prism. -/
  major : ∀ y ∈ Y, MajorForPrism G a b y

/-- The number of vertices of the triangles that are complete to `Y`, plus the number of vertices
outside `Y`. -/
private noncomputable def weight (G : SimpleGraph V) (a b : Fin 3 → V) (Y : Set V) : ℕ :=
  {i | VertexComplete G (a i) Y}.ncard + {i | VertexComplete G (b i) Y}.ncard + Yᶜ.ncard

/-- The weight does not change when the two triangles are exchanged. -/
private theorem weight_swap : weight G b a Y = weight G a b Y := by
  rw [weight, weight, add_comm {i | VertexComplete G (b i) Y}.ncard]

namespace IsMajorSet

/-- The two triangles can be exchanged. -/
private theorem swap (h : IsMajorSet G a b R Y) : IsMajorSet G b a (fun i => (R i).reverse) Y where
  toIsPrism := h.toIsPrism.swap
  even l := by simpa using h.even l
  nonempty := h.nonempty
  anticonnectedSet := h.anticonnectedSet
  major y hy := (h.major y hy).symm

/-- If the weight is minimal, then every major vertex that is not complete to `Y` is in `Y`. -/
private theorem mem_of_major [Finite V] (h : IsMajorSet G a b R Y)
    (hmin : ∀ a' b' R' Y', IsMajorSet G a' b' R' Y' → weight G a b Y ≤ weight G a' b' Y') {v : V}
    (hv : MajorForPrism G a b v) (hvY : ¬ VertexComplete G v Y) : v ∈ Y := by
  by_contra hvn
  have hle := hmin a b R (Y ∪ {v}) ⟨h.toIsEvenPrism, h.nonempty.mono Set.subset_union_left,
    h.anticonnectedSet.union_singleton hvY, fun y hy => hy.elim (h.major y)
      fun hy => (Set.mem_singleton_iff.mp hy) ▸ hv⟩
  have hsub : ∀ c : Fin 3 → V, {i | VertexComplete G (c i) (Y ∪ {v})}.ncard ≤
      {i | VertexComplete G (c i) Y}.ncard := fun c =>
    Set.ncard_le_ncard (fun i hi y hy => hi y (Or.inl hy)) (Set.toFinite _)
  have hlt : (Y ∪ {v})ᶜ.ncard < Yᶜ.ncard :=
    Set.ncard_lt_ncard ⟨Set.compl_subset_compl.mpr Set.subset_union_left,
      fun hc => hc hvn (Or.inr rfl)⟩ (Set.toFinite _)
  have ha := hsub a
  have hb := hsub b
  unfold weight at hle
  omega

/-- If the weight is minimal and `a m` is complete to `Y`, then no path outside the prism from a
vertex `s` that is not complete to `Y` joins the triangle `a` to the path `R m`. Otherwise `s` can
take the place of `a m`. -/
private theorem not_joinsTriangleToRung (h : IsMajorSet G a b R Y) (hG : IsBerge G)
    (hmin : ∀ a' b' R' Y', IsMajorSet G a' b' R' Y' → weight G a b Y ≤ weight G a' b' Y')
    {m : Fin 3} (hm : VertexComplete G (a m) Y) {f : List V} {s t : V}
    (hf : IsPathOutsidePrism G a b R f s t) (hs : ¬ VertexComplete G s Y) :
    ¬ JoinsTriangleToRung G a R m f s t := by
  intro hout
  obtain ⟨P, hP, -⟩ := hout.exists_isPrism_update hf
  obtain ⟨j, hj⟩ := exists_ne m
  have heven : ∀ l, Even (pathLength (Function.update R m P l)) := fun l => by
    have h1 := hP.even_length_iff hG l j
    have h2 := hP.two_le_length l
    have h3 := h.two_le_length j
    have h4 := h.even j
    rw [Function.update_of_ne hj] at h1
    rw [pathLength, Nat.even_iff] at h4 ⊢
    rw [Nat.even_iff, Nat.even_iff] at h1
    omega
  have hle := hmin _ b _ Y ⟨⟨hP, heven⟩, h.nonempty, h.anticonnectedSet, fun y hy =>
    h.toIsEvenPrism.majorForPrism_of_replaced hP hG (fun l hl => Function.update_of_ne hl _ _)
      (fun l hl => Function.update_of_ne hl _ _) (h.major y hy)⟩
  have hlt : {i | VertexComplete G (Function.update a m s i) Y}.ncard <
      {i | VertexComplete G (a i) Y}.ncard := by
    refine Set.ncard_lt_ncard ⟨fun i hi => ?_, fun hc => ?_⟩ (Set.toFinite _)
    · have him : i ≠ m := by
        rintro rfl
        exact hs (by simpa using hi)
      simpa [him] using hi
    · exact hs (by simpa using hc hm)
  unfold weight at hle
  omega

/-- If the weight is minimal, and both ends of `R m` are complete to `Y`, then a connected set `F`
that avoids the prism, the set `Y` and all vertices complete to `Y` does not see both an inner
vertex of `R m` and a vertex of another path. -/
private theorem not_exists_adj [Finite V] (h : IsMajorSet G a b R Y) (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G)
    (hmin : ∀ a' b' R' Y', IsMajorSet G a' b' R' Y' → weight G a b Y ≤ weight G a' b' Y')
    {m : Fin 3} (ha : VertexComplete G (a m) Y) (hb : VertexComplete G (b m) Y) {F : Set V}
    (hF : ConnectedSet G F) (hFR : ∀ z ∈ F, ∀ l, z ∉ R l)
    (hFY : ∀ z ∈ F, z ∉ Y ∧ ¬ VertexComplete G z Y) {x : V} (hx : x ∈ interior (R m))
    (hfx : ∃ z ∈ F, G.Adj z x) : ¬ ∃ l, l ≠ m ∧ ∃ y ∈ R l, ∃ z ∈ F, G.Adj z y := by
  intro hfy
  obtain ⟨f, s, t, hf, hfF, hout⟩ := exists_joinsTriangleToRung_of_interior hG hK4 h.toIsPrism
    hFR hF (fun v hv hmaj => (hFY v hv).1 (h.mem_of_major hmin hmaj (hFY v hv).2)) hx hfx hfy
  have hs := (hFY s (hfF s hf.ends_mem.1)).2
  have hf' : IsPathOutsidePrism G a b R f s t := ⟨h.toIsPrism, hf, fun z hz => hFR z (hfF z hz)⟩
  rcases hout with hout | hout
  · exact h.not_joinsTriangleToRung hG hmin ha hf' hs hout
  · exact h.swap.not_joinsTriangleToRung hG (fun a' b' R' Y' h' => weight_swap.trans_le
      (hmin a' b' R' Y' h')) hb hf'.swap hs (JoinsTriangleToRung.of_reverse (by simpa using hout))

end IsMajorSet

/-- Let `C` be a connected set that contains an inner vertex of the path `R m` of a prism and a
vertex of another path, but not the ends of `R m`. Then some connected subset of `C` avoids the
prism and sees an inner vertex of `R m` and a vertex of another path. -/
private theorem exists_connectedSet_between (h : IsPrism G a b R) {m l : Fin 3} {C : Set V}
    (hC : ConnectedSet G C) (ha : a m ∉ C) (hb : b m ∉ C) {x y : V} (hx : x ∈ interior (R m))
    (hxC : x ∈ C) (hl : l ≠ m) (hy : y ∈ R l) (hyC : y ∈ C) :
    ∃ F, ConnectedSet G F ∧ F ⊆ C ∧ (∀ z ∈ F, ∀ i, z ∉ R i) ∧
      (∃ x ∈ interior (R m), ∃ z ∈ F, G.Adj z x) ∧
      ∃ i, i ≠ m ∧ ∃ y ∈ R i, ∃ z ∈ F, G.Adj z y := by
  obtain ⟨p, hp, hpC⟩ := hC.exists_isPathFrom hxC hyC
  obtain ⟨q, x', y', hq, hqp, hx', hy'⟩ := hp.exists_subpath_between (L := (· ∈ interior (R m)))
    (R := fun z => ∃ i, i ≠ m ∧ z ∈ R i) hx ⟨l, hl, hy⟩
  obtain ⟨hx'q, hy'q⟩ := hq.ends_mem
  have hx'R := (hx' x' hx'q).mpr rfl
  obtain ⟨i, him, hy'R⟩ := (hy' y' hy'q).mpr rfl
  have hx'' := (h.isPathFrom m).mem_interior_iff.mp hx'R
  have h3 : 3 ≤ q.length := hq.three_le_length_of_not_adj
    (fun he => h.disjoint him hy'R (he ▸ hx''.1)) fun hadj =>
      ((h.adj_iff him.symm hx''.1 hy'R).mp hadj).elim (hx''.2.1 ·.1) (hx''.2.2 ·.1)
  obtain ⟨u, hu, hxu⟩ := hq.exists_interior_adj_head h3
  obtain ⟨w, hw, hyw⟩ := hq.exists_interior_adj_last h3
  refine ⟨{z | z ∈ interior q}, hq.isPathList.connectedSet_interior,
    fun z hz => hpC z (hqp z (interior_subset hz)), fun z hz j hzR => ?_,
    ⟨x', hx'R, u, hu, hxu.symm⟩, i, him, y', hy'R, w, hw, hyw.symm⟩
  obtain ⟨hzq, hzx, hzy⟩ := hq.mem_interior_iff.mp hz
  by_cases hjm : j = m
  · subst hjm
    have hzC := hpC z (hqp z hzq)
    exact hzx ((hx' z hzq).mp ((h.isPathFrom j).mem_interior_iff.mpr
      ⟨hzR, fun he => ha (he ▸ hzC), fun he => hb (he ▸ hzC)⟩))
  · exact hzy ((hy' z hzq).mp ⟨j, hjm, hzR⟩)

/-- Let `G` be a Berge graph with no nondegenerate appearance of `K₄`. If some vertex is major for
an even prism of `G`, then `G` admits a balanced skew partition. This is statement 10.5 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_major_evenPrism [Finite V] (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G) (h₀ : IsEvenPrism G a b R) {v : V}
    (hv : MajorForPrism G a b v) : AdmitsBalancedSkewPartition G := by
  -- choose the prism and `Y` with minimal weight
  obtain ⟨⟨a, b, R, Y⟩, h, hmin⟩ := exists_min_nat
    (fun (a, b, R, Y) => IsMajorSet G a b R Y) (fun (a, b, _, Y) => weight G a b Y)
    ⟨⟨a, b, R, {v}⟩, h₀, Set.singleton_nonempty v, anticonnectedSet_singleton v,
      fun y hy => (Set.mem_singleton_iff.mp hy) ▸ hv⟩
  replace hmin := fun a' b' R' Y' h' => hmin ⟨a', b', R', Y'⟩ h'
  have hprism : IsPrism G a b R := h.toIsPrism
  have hR : ∀ i, 1 < pathLength (R i) := fun i => hprism.one_lt_pathLength_of_even (h.even i)
  have hYR : ∀ y ∈ Y, ∀ i, y ∉ R i := fun y hy => hprism.notMem_of_majorForPrism (h.major y hy)
  have hsat := hprism.saturatesPrism hG hR h.anticonnectedSet hYR h.major
  -- both ends of some path `R m` are complete to `Y`
  obtain ⟨m, ham, hbm⟩ : ∃ m, VertexComplete G (a m) Y ∧ VertexComplete G (b m) Y := by
    obtain ⟨i, hi, j, hj, hij⟩ := hsat.1
    exact (mem_or_mem_of_nontrivial hsat.2 hij).elim (fun h => ⟨i, hi, h⟩) fun h => ⟨j, hj, h⟩
  obtain ⟨l, hl, hlm⟩ := hsat.1.exists_ne m
  -- the cutset
  let W : Set V := {x | (VertexComplete G x Y ∧ ∀ i, x ∉ R i) ∨ x = a m ∨ x = b m}
  have hWY : G.IsCompleteBetween Y W := by
    rintro y hy x (hx | rfl | rfl)
    exacts [(hx.1 y hy).symm, (ham y hy).symm, (hbm y hy).symm]
  have hal : a l ∈ (Y ∪ W)ᶜ := by
    rintro (hy | hx | hx | hx)
    exacts [hYR _ hy l (hprism.a_mem l), hx.2 l (hprism.a_mem l),
      hprism.disjoint hlm (hprism.a_mem l) (hx ▸ hprism.a_mem m), hprism.a_ne_b l m hx]
  refine balancedSkewPartition_of_loose hG (A := (Y ∪ W)ᶜ) (B := Y ∪ W) ⟨⟨isCompl_compl.symm,
    fun hconn => ?_,
    not_anticonnectedSet_union_of_complete hWY h.nonempty ⟨a m, Or.inr (Or.inl rfl)⟩⟩,
    Or.inr ⟨a l, hal, Y, h.anticonnectedSet.isAnticomponent_union h.nonempty hWY, hl⟩⟩
  -- the complement of the cutset contains an inner vertex of `R m` and the vertex `a l`
  obtain ⟨x, hx⟩ : ∃ x, x ∈ interior (R m) := List.length_pos_iff_exists_mem.mp (by
    have := hR m
    rw [pathLength] at this
    rw [length_interior]
    omega)
  have hxR := (hprism.isPathFrom m).mem_interior_iff.mp hx
  have hxW : x ∈ (Y ∪ W)ᶜ := by
    rintro (hy | hy | hy | hy)
    exacts [hYR x hy m hxR.1, hy.2 m hxR.1, hxR.2.1 hy, hxR.2.2 hy]
  obtain ⟨F, hF, hFW, hFR, ⟨x', hx', hfx⟩, hfy⟩ := exists_connectedSet_between hprism hconn
    (fun ha => ha (Or.inr (Or.inr (Or.inl rfl)))) (fun hb => hb (Or.inr (Or.inr (Or.inr rfl)))) hx
    hxW hlm (hprism.a_mem l) hal
  exact h.not_exists_adj hG hK4 hmin ham hbm hF hFR (fun z hz => ⟨fun hy => hFW hz (Or.inl hy),
    fun hc => hFW hz (Or.inr (Or.inl ⟨hc, hFR z hz⟩))⟩) hx' hfx hfy

end PaperLib.PerfectGraph
