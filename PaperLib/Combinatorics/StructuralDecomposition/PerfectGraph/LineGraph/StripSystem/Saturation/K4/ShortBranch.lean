/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.ForkCount
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.Incidence
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.OddHoleArguments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A single-edge branch lies opposite the changed edge

Let a symmetric choice of rungs `R` form `L(H)`, where `J` is `K₄` with vertices `a, b, c, d`, and
let `X` be the set of neighbours of a vertex `y` outside the system. Suppose `c` and `d` fork. Let
`q` be a branch of `H` with one edge `st`, such that, apart from `st`, the edges sent into `X` are
exactly the edges at `s` or `t`. This file shows that `q` is the branch of the edge `cd`. Since `H`
is bipartite, no vertex other than `s` and `t` has two incident edges in `X`, while the
branch-vertices of `c` and `d` both have two. Reading the shape of `X` on the rungs then gives three
facts: `R c d` has length zero, `y` has no neighbour on `R a b`, and for `u ∈ {a, b}` and `v ∈ {c,
d}` the only neighbour of `y` on `R u v` is its end in `N v`.

## Main results

* `rung_attachments_of_short_branch`: the neighbours of `y` on the rungs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype W]
  {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {R : U → U → List V} {r : U → U → V} {H : SimpleGraph W}

omit [Fintype V] [DecidableEq V] [Fintype U] in
/-- A vertex of the chosen line graph that lies in `S_uv` lies on the chosen `uv`-rung. -/
private theorem mem_rung_of_mem_strip (hSN : IsJStripSystem G J S N) (h : RungEnds G J S N R r)
    (hsym : ∀ u v, J.Adj u v → R v u = (R u v).reverse)
    {x : V} (hxK : x ∈ ⋃ (u : U) (v : U) (_ : J.Adj u v), {x | x ∈ R u v})
    {u v : U} (huv : J.Adj u v) (hxS : x ∈ S u v) : x ∈ R u v := by
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hxK
  obtain ⟨w, z, hwz, hx⟩ := hxK
  have heq := edge_eq_of_mem_strips hSN hwz huv (h.sub w z hwz _ hx) hxS
  rcases Sym2.eq_iff.mp heq with ⟨hwu, hzv⟩ | ⟨hwv, hzu⟩
  · subst w; subst z; exact hx
  · subst w; subst z
    simpa [hsym u v huv] using hx

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- On any rung other than `cd`, adjacency to `y` matches membership in `N c ∪ N d`. -/
private theorem adj_iff_mem_N_of_edge_set_eq (hSN : IsJStripSystem G J S N)
    (h : RungEnds G J S N R r)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x | x ∈ R u v}))
    {c d : U} (hcd : J.Adj c d) {y : V} {X : Set V} (hX : X = G.neighborSet y)
    {ι : U → W}
    (hinc : ∀ (u : U) (e : H.edgeSet), ι u ∈ (e : Sym2 W) ↔ (phi e : V) ∈ N u)
    {e₀ : H.edgeSet} (he₀val : (e₀ : Sym2 W) = s(ι c, ι d)) (heS : (phi e₀ : V) ∈ S c d)
    (hEq' : {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (phi ⟨e, he⟩ : V) ∈ X} \ {s(ι c, ι d)} =
      (incidentEdges H (ι c) ∪ incidentEdges H (ι d)) \ {s(ι c, ι d)})
    {u v : U} (huv : J.Adj u v) (hne : s(u, v) ≠ s(c, d)) {x : V} (hx : x ∈ R u v) :
    G.Adj y x ↔ x ∈ N c ∨ x ∈ N d := by
  have hxK : x ∈ ⋃ (u : U) (v : U) (_ : J.Adj u v), {x | x ∈ R u v} := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u, v, huv, hx⟩
  let e := phi.symm ⟨x, hxK⟩
  have hex : (phi e : V) = x := by simp [e]
  have hene : (e : Sym2 W) ≠ s(ι c, ι d) := by
    intro he
    have he' : e = e₀ := Subtype.ext (he.trans he₀val.symm)
    have hxS : x ∈ S c d := by rw [← hex, he']; exact heS
    exact hne (edge_eq_of_mem_strips hSN huv hcd (h.sub u v huv x hx) hxS)
  have hiff := Set.ext_iff.mp hEq' (e : Sym2 W)
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, hene, not_false_eq_true,
    and_true, Set.mem_union] at hiff
  have hxmem : (∃ he : (e : Sym2 W) ∈ H.edgeSet, (phi ⟨e, he⟩ : V) ∈ X) ↔ G.Adj y x := by
    constructor
    · rintro ⟨_, hx'⟩; rwa [hX, hex] at hx'
    · intro hx'; exact ⟨e.2, by rw [hX, hex]; exact hx'⟩
  rw [hxmem] at hiff
  rw [hiff]
  constructor
  · rintro (hc | hd)
    · exact Or.inl (hex ▸ (hinc c e).mp hc.2)
    · exact Or.inr (hex ▸ (hinc d e).mp hd.2)
  · rintro (hc | hd)
    · exact Or.inl ⟨e.2, (hinc c e).mpr (hex.symm ▸ hc)⟩
    · exact Or.inr ⟨e.2, (hinc d e).mpr (hex.symm ▸ hd)⟩

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, let a symmetric choice of rungs `R`
with named ends `r` form `L(H)` through `phi`, and let `a, b, c, d` be four pairwise adjacent
vertices of `J`. Let `X` be the set of neighbours of a vertex `y`, and suppose `c` and `d` fork for
`R` and `X`. Let `q` be a track of `H` of length one from `s` to `t`, and suppose that, apart from
the edge of `q`, the edges sent into `X` by `phi` are exactly the edges at `s` or `t`. Then `R c d`
has length zero, `y` has no neighbour on `R a b`, and for `u ∈ {a, b}` and `v ∈ {c, d}` the only
neighbour of `y` on `R u v` is `r v u`. -/
theorem rung_attachments_of_short_branch [Finite U] [Finite V] [Finite W] (hJ : IsKConnected J 3)
    (hSN : IsJStripSystem G J S N)
    (hForms : FormsLineGraph G J S N R H) (h : RungEnds G J S N R r)
    (hsym : ∀ u v, J.Adj u v → R v u = (R u v).reverse)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x | x ∈ R u v}))
    {a b c d : U} (hab : J.Adj a b) (hac : J.Adj a c) (had : J.Adj a d)
    (hbc : J.Adj b c) (hbd : J.Adj b d) (hcd : J.Adj c d)
    {y : V} {X : Set V} (hX : X = G.neighborSet y)
    (hfc : ForkAt J R X c)
    (hfd : ForkAt J R X d)
    {q : List W} {s t : W} (hq : IsTrackFrom H q s t) (hlen : trackLength q = 1)
    (hEq : {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (phi ⟨e, he⟩ : V) ∈ X} \ trackEdges q =
      (incidentEdges H s ∪ incidentEdges H t) \ trackEdges q) :
    pathLength (R c d) = 0 ∧
    (∀ x ∈ R a b, ¬ G.Adj y x) ∧
    (∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d →
      ∀ x ∈ R u v, G.Adj y x ↔ x = r v u) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  have hqlen : q.length = 2 := by simp only [trackLength] at hlen; omega
  have hpair := eq_pair_of_length_two hq hqlen
  have hst : H.Adj s t := by
    have hh := hq.isTrackList
    rw [hpair] at hh
    exact hh.adj 0 (by simp)
  rw [hpair, trackEdges_list_pair] at hEq
  obtain ⟨ι, hinj, -, hinc⟩ := incidence_dictionary hJ hSN hForms h hsym phi
  have hcfork := fork_incident_nontrivial hSN h phi ι hinc hfc
  have hdfork := fork_incident_nontrivial hSN h phi ι hinc hfd
  have hcs : ι c = s ∨ ι c = t := by
    by_contra hh; push Not at hh
    exact hcfork.not_subsingleton (outside_stars_subsingleton hForms.2.1.2 hst hh.1 hh.2 hEq)
  have hds : ι d = s ∨ ι d = t := by
    by_contra hh; push Not at hh
    exact hdfork.not_subsingleton (outside_stars_subsingleton hForms.2.1.2 hst hh.1 hh.2 hEq)
  have hicd : ι c ≠ ι d := fun hh => hcd.ne (hinj hh)
  have hcdH : H.Adj (ι c) (ι d) := by
    rcases hcs with hc | hc <;> rcases hds with hd | hd
    · exact (hicd (hc.trans hd.symm)).elim
    · rwa [hc, hd]
    · rw [hc, hd]; exact hst.symm
    · exact (hicd (hc.trans hd.symm)).elim
  have hEq' : {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (phi ⟨e, he⟩ : V) ∈ X} \ {s(ι c, ι d)} =
      (incidentEdges H (ι c) ∪ incidentEdges H (ι d)) \ {s(ι c, ι d)} := by
    rcases hcs with hc | hc <;> rcases hds with hd | hd
    · exact (hicd (hc.trans hd.symm)).elim
    · rwa [hc, hd]
    · rw [hc, hd, Sym2.eq_swap, Set.union_comm]; exact hEq
    · exact (hicd (hc.trans hd.symm)).elim
  let e₀ : H.edgeSet := ⟨s(ι c, ι d), hcdH⟩
  have hec : (phi e₀ : V) ∈ N c := (hinc c e₀).mp (by simp [e₀])
  have hed : (phi e₀ : V) ∈ N d := (hinc d e₀).mp (by simp [e₀])
  have heS : (phi e₀ : V) ∈ S c d := N_inter_N_subset_strip hSN hcd.ne hcd ⟨hec, hed⟩
  have heR : (phi e₀ : V) ∈ R c d := mem_rung_of_mem_strip hSN h hsym (phi e₀).2 hcd heS
  have hzero : pathLength (R c d) = 0 :=
    (h.zero_iff hcd).mpr
      (((h.first c d hcd _ heR).mp hec).symm.trans ((h.last c d hcd _ heR).mp hed))
  have hattach : ∀ u v, J.Adj u v → s(u, v) ≠ s(c, d) →
      ∀ x ∈ R u v, G.Adj y x ↔ x ∈ N c ∨ x ∈ N d := fun _ _ huv hne _ hx =>
    adj_iff_mem_N_of_edge_set_eq hSN h phi hcd hX hinc rfl heS hEq' huv hne hx
  have hnotN : ∀ u v w, J.Adj u v → w ≠ u → w ≠ v → ∀ x ∈ R u v, x ∉ N w := by
    intro u v w huv hwu hwv x hx hxN
    have hem : x ∈ S u v ∩ N w := ⟨h.sub u v huv x hx, hxN⟩
    rwa [strip_inter_N_eq_empty hSN huv hwu hwv] at hem
  refine ⟨hzero, ?_, ?_⟩
  · intro x hx hyx
    have hne : s(a, b) ≠ s(c, d) := by simp [hac.ne, had.ne]
    rcases (hattach a b hab hne x hx).mp hyx with hc | hd
    · exact hnotN a b c hab hac.ne' hbc.ne' x hx hc
    · exact hnotN a b d hab had.ne' hbd.ne' x hx hd
  · intro u hu v hv x hx
    have huv : J.Adj u v := by
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v <;> assumption
    have huc : u ≠ c := by rcases hu with rfl | rfl <;> [exact hac.ne; exact hbc.ne]
    have hud : u ≠ d := by rcases hu with rfl | rfl <;> [exact had.ne; exact hbd.ne]
    have hne : s(u, v) ≠ s(c, d) := by simp [huc, hud]
    rw [hattach u v huv hne x hx]
    rcases hv with hv | hv <;> subst v
    · have hn := hnotN u c d huv hud.symm hcd.ne' x hx
      simpa only [hn, or_false] using h.last u c huv x hx
    · have hn := hnotN u d c huv huc.symm hcd.ne x hx
      simpa only [hn, false_or] using h.last u d huv x hx

end PaperLib.PerfectGraph
