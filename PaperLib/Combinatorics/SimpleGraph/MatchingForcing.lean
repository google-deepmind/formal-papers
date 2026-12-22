module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Forcing and Anti-Forcing Sets of Perfect Matchings

This module develops the combinatorial theory of forcing sets and anti-forcing sets for perfect
matchings in simple graphs, together with the 2-subdivision duality connecting forcing sets in a
simple graph `G` to anti-forcing sets in its 2-subdivision `twoSubdivide G`.

Given a simple graph `G` and a perfect matching `M : G.Subgraph`:
* an edge subset `F ⊆ M.edgeSet` is a *forcing set* (`PaperLib.SimpleGraph.IsForcingSet`) when `M`
  is the unique perfect matching of `G` whose edge set contains `F`;
* an edge subset `A ⊆ G.edgeSet \ M.edgeSet` is an *anti-forcing set*
  (`PaperLib.SimpleGraph.IsAntiForcingSet`) when `M` is the unique perfect matching of `G` disjoint
  from `A` (equivalently, `G.deleteEdges A` has `M` as its unique perfect matching).

Subdividing every edge `e = s(u, v)` of `G` by two interior vertices yields `twoSubdivide G`,
which preserves perfect matchings bijectively, maps forcing sets of `M` to anti-forcing sets of
the corresponding perfect matching of `twoSubdivide G` supported on middle subdivision edges, and
preserves bipartiteness as well as maximum degree bounds `≥ 2`.

## Main definitions

* `PaperLib.SimpleGraph.IsForcingSet`: edge subsets `F ⊆ M.edgeSet` uniquely determining a perfect
  matching `M`.
* `PaperLib.SimpleGraph.IsAntiForcingSet`: edge subsets `A ⊆ G.edgeSet \ M.edgeSet` whose deletion
  uniquely determines `M`.
* `PaperLib.SimpleGraph.TwoSubdivideVert`, `PaperLib.SimpleGraph.TwoSubdivideAdj`,
  `PaperLib.SimpleGraph.twoSubdivide`: the 2-subdivision of a simple graph replacing each edge by a
  path of three edges.
* `PaperLib.SimpleGraph.endEdge`, `PaperLib.SimpleGraph.midEdge`,
  `PaperLib.SimpleGraph.midEdgeSet`, `PaperLib.SimpleGraph.endEdgeSet`: end and middle subdivision
  edges.
* `PaperLib.SimpleGraph.twoSubdividePerfectMatchingEquiv`: canonical bijection between perfect
  matchings of `G` and perfect matchings of `twoSubdivide G`.

## Main results

* `PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset`: a perfect matching whose edge
  set is contained in another perfect matching equals it.
* `PaperLib.SimpleGraph.isAntiForcingSet_iff_unique_deleteEdges`: `A` anti-forces `M` if and only
  if `G.deleteEdges A` has `M` as its unique perfect matching.
* `PaperLib.SimpleGraph.twoSubdivide_perfectMatching_dichotomy`: in every perfect matching of
  `twoSubdivide G`, each subdivided edge uses either solely its middle edge or both end edges.
* `PaperLib.SimpleGraph.exists_isAntiForcingSet_subset_midEdgeSet`: every finite anti-forcing set
  in `twoSubdivide G` can be compressed into `midEdgeSet G` without increasing cardinality.
* `PaperLib.SimpleGraph.exists_isForcingSet_ncard_le_iff_exists_isAntiForcingSet_twoSubdivide`:
  minimum-size duality between forcing sets in `G` and anti-forcing sets in `twoSubdivide G`.
* `PaperLib.SimpleGraph.twoSubdivide_isBipartite_iff` and
  `PaperLib.SimpleGraph.maxDegree_twoSubdivide_le_of_two_le`: `twoSubdivide G` preserves
  bipartiteness and maximum degree bounds `k ≥ 2`.

## References

* F. Harary, D. J. Klein, and T. P. Živković, *Graphical properties of polyhexes: perfect matching
  vector and forcing*, *J. Math. Chem.* **6** (1991), no. 1, 295–306, doi:10.1007/BF01192587.
* D. Vukičević and N. Trinajstić, *On the anti-forcing number of benzenoids*, *J. Math. Chem.*
  **42** (2007), no. 3, 575–583, doi:10.1007/s10910-006-9133-6.
* P. Adams, M. Mahdian, and E. S. Mahmoodian, *On the forced matching numbers of bipartite graphs*,
  *Discrete Math.* **281** (2004), no. 1–3, 1–12, doi:10.1007/j.disc.2002.10.002.

All proofs use standard Lean axioms only.
* Ryoma Aoshima, Takashi Horiyama, Atsuki Nagao, Fumiya Sakamoto, Hibiki Sato, et al., *Hardness
  of Forcing Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3*, arXiv:2608.18617
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-! ### Perfect matching extensionality -/

/-- If two perfect matchings `M₁` and `M₂` of `G` satisfy `M₁.edgeSet ⊆ M₂.edgeSet`, then
`M₁ = M₂`. -/
theorem eq_of_isPerfectMatching_of_edgeSet_subset {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching) (hsub : M₁.edgeSet ⊆ M₂.edgeSet) :
    M₁ = M₂ := by
  ext x y
  · simp [h₁.2.verts_eq_univ, h₂.2.verts_eq_univ]
  · refine ⟨fun hxy ↦ Subgraph.mem_edgeSet.mp (hsub (Subgraph.mem_edgeSet.mpr hxy)), fun hxy ↦ ?_⟩
    obtain ⟨z, hxz, -⟩ := Subgraph.isPerfectMatching_iff.mp h₁ x
    have hxz₂ : M₂.Adj x z := Subgraph.mem_edgeSet.mp (hsub (Subgraph.mem_edgeSet.mpr hxz))
    obtain ⟨w, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp h₂ x
    have hyz : y = z := (huniq y hxy).trans (huniq z hxz₂).symm
    exact hyz ▸ hxz

/-- Two perfect matchings of `G` are equal if and only if they have the same edge set. -/
theorem isPerfectMatching_eq_iff_edgeSet_eq {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching) :
    M₁ = M₂ ↔ M₁.edgeSet = M₂.edgeSet :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ eq_of_isPerfectMatching_of_edgeSet_subset h₁ h₂ h.le⟩

/-! ### Forcing sets and anti-forcing sets -/

/-- An edge subset `F` is a forcing set of a perfect matching `M` of `G` if `M` is a perfect
matching, `F ⊆ M.edgeSet`, and every perfect matching of `G` containing `F` equals `M`. -/
def IsForcingSet (G : SimpleGraph V) (M : G.Subgraph) (F : Set (Sym2 V)) : Prop :=
  M.IsPerfectMatching ∧ F ⊆ M.edgeSet ∧
    ∀ M' : G.Subgraph, M'.IsPerfectMatching → F ⊆ M'.edgeSet → M' = M

/-- Explicit characterization of `IsForcingSet`. -/
theorem isForcingSet_iff {G : SimpleGraph V} {M : G.Subgraph} {F : Set (Sym2 V)} :
    IsForcingSet G M F ↔
      M.IsPerfectMatching ∧ F ⊆ M.edgeSet ∧
        ∀ M' : G.Subgraph, M'.IsPerfectMatching → F ⊆ M'.edgeSet → M' = M :=
  Iff.rfl

/-- The target subgraph of a forcing set is a perfect matching. -/
theorem IsForcingSet.isPerfectMatching {G : SimpleGraph V} {M : G.Subgraph} {F : Set (Sym2 V)}
    (h : IsForcingSet G M F) : M.IsPerfectMatching :=
  h.1

/-- Every forcing set of `M` is contained in `M.edgeSet`. -/
theorem IsForcingSet.subset_edgeSet {G : SimpleGraph V} {M : G.Subgraph} {F : Set (Sym2 V)}
    (h : IsForcingSet G M F) : F ⊆ M.edgeSet :=
  h.2.1

/-- Every perfect matching containing a forcing set `F` of `M` equals `M`. -/
theorem IsForcingSet.eq_of_subset {G : SimpleGraph V} {M M' : G.Subgraph} {F : Set (Sym2 V)}
    (h : IsForcingSet G M F) (hM' : M'.IsPerfectMatching) (hF : F ⊆ M'.edgeSet) :
    M' = M :=
  h.2.2 M' hM' hF

/-- Enlarging a forcing set within `M.edgeSet` preserves the forcing property. -/
theorem IsForcingSet.mono {G : SimpleGraph V} {M : G.Subgraph} {F F' : Set (Sym2 V)}
    (h : IsForcingSet G M F) (hFF' : F ⊆ F') (hF'M : F' ⊆ M.edgeSet) :
    IsForcingSet G M F' :=
  ⟨h.1, hF'M, fun _ hM' hsub ↦ h.eq_of_subset hM' (hFF'.trans hsub)⟩

/-- The full edge set of any perfect matching `M` is a forcing set of `M`. -/
theorem isForcingSet_edgeSet {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    IsForcingSet G M M.edgeSet :=
  ⟨hM, Set.Subset.rfl,
    fun _ hM' hsub ↦ (eq_of_isPerfectMatching_of_edgeSet_subset hM hM' hsub).symm⟩

/-- An edge subset `A` is an anti-forcing set of a perfect matching `M` of `G` if `M` is a perfect
matching, `A ⊆ G.edgeSet \ M.edgeSet`, and `M` is the unique perfect matching of `G` disjoint from
`A`. -/
def IsAntiForcingSet (G : SimpleGraph V) (M : G.Subgraph) (A : Set (Sym2 V)) : Prop :=
  M.IsPerfectMatching ∧ A ⊆ G.edgeSet \ M.edgeSet ∧
    ∀ M' : G.Subgraph, M'.IsPerfectMatching → Disjoint M'.edgeSet A → M' = M

/-- Explicit characterization of `IsAntiForcingSet`. -/
theorem isAntiForcingSet_iff {G : SimpleGraph V} {M : G.Subgraph} {A : Set (Sym2 V)} :
    IsAntiForcingSet G M A ↔
      M.IsPerfectMatching ∧ A ⊆ G.edgeSet \ M.edgeSet ∧
        ∀ M' : G.Subgraph, M'.IsPerfectMatching → Disjoint M'.edgeSet A → M' = M :=
  Iff.rfl

/-- The target subgraph of an anti-forcing set is a perfect matching. -/
theorem IsAntiForcingSet.isPerfectMatching {G : SimpleGraph V} {M : G.Subgraph} {A : Set (Sym2 V)}
    (h : IsAntiForcingSet G M A) : M.IsPerfectMatching :=
  h.1

/-- Every anti-forcing set of `M` is contained in `G.edgeSet`. -/
theorem IsAntiForcingSet.subset_edgeSet {G : SimpleGraph V} {M : G.Subgraph} {A : Set (Sym2 V)}
    (h : IsAntiForcingSet G M A) : A ⊆ G.edgeSet :=
  fun _ he ↦ (h.2.1 he).1

/-- Every anti-forcing set of `M` is disjoint from `M.edgeSet`. -/
theorem IsAntiForcingSet.disjoint_edgeSet {G : SimpleGraph V} {M : G.Subgraph} {A : Set (Sym2 V)}
    (h : IsAntiForcingSet G M A) : Disjoint M.edgeSet A :=
  Set.disjoint_left.mpr fun _ heM heA ↦ (h.2.1 heA).2 heM

/-- Every perfect matching disjoint from an anti-forcing set `A` of `M` equals `M`. -/
theorem IsAntiForcingSet.eq_of_disjoint {G : SimpleGraph V} {M M' : G.Subgraph} {A : Set (Sym2 V)}
    (h : IsAntiForcingSet G M A) (hM' : M'.IsPerfectMatching) (hd : Disjoint M'.edgeSet A) :
    M' = M :=
  h.2.2 M' hM' hd

/-- Enlarging an anti-forcing set within `G.edgeSet \ M.edgeSet` preserves the anti-forcing
property. -/
theorem IsAntiForcingSet.mono {G : SimpleGraph V} {M : G.Subgraph} {A A' : Set (Sym2 V)}
    (h : IsAntiForcingSet G M A) (hAA' : A ⊆ A') (hA' : A' ⊆ G.edgeSet \ M.edgeSet) :
    IsAntiForcingSet G M A' :=
  ⟨h.1, hA', fun _ hM' hd ↦ h.eq_of_disjoint hM' (hd.mono_right hAA')⟩

/-- Removing all non-matching edges of `G` anti-forces any perfect matching `M`. -/
theorem isAntiForcingSet_sdiff_edgeSet {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    IsAntiForcingSet G M (G.edgeSet \ M.edgeSet) := by
  refine ⟨hM, Set.Subset.rfl, fun M' hM' hd ↦ ?_⟩
  refine eq_of_isPerfectMatching_of_edgeSet_subset hM' hM fun e he' ↦ ?_
  by_contra heM
  exact Set.disjoint_left.mp hd he' ⟨Subgraph.edgeSet_subset M' he', heM⟩

/-- Equivalence between `IsAntiForcingSet G M A` and `G.deleteEdges A` having `M` as its unique
perfect matching. -/
theorem isAntiForcingSet_iff_unique_deleteEdges {G : SimpleGraph V} {M : G.Subgraph}
    {A : Set (Sym2 V)} :
    IsAntiForcingSet G M A ↔
      A ⊆ G.edgeSet ∧ ∃ hMA : M.spanningCoe ≤ G.deleteEdges A,
        ((G.deleteEdges A).toSubgraph M.spanningCoe hMA).IsPerfectMatching ∧
        ∀ M' : (G.deleteEdges A).Subgraph, M'.IsPerfectMatching →
          M' = (G.deleteEdges A).toSubgraph M.spanningCoe hMA := by
  constructor
  · intro h
    have hMA : M.spanningCoe ≤ G.deleteEdges A := by
      intro x y hxy
      rw [deleteEdges_adj]
      exact ⟨M.adj_sub hxy, fun hs ↦ Set.disjoint_left.mp h.disjoint_edgeSet hxy hs⟩
    refine ⟨h.subset_edgeSet, hMA, (Subgraph.IsPerfectMatching.toSubgraph_iff hMA).mpr h.1, ?_⟩
    intro M' hM'
    let M'' : G.Subgraph := M'.map (Hom.ofLE (deleteEdges_le A))
    have hM'' : M''.IsPerfectMatching := by
      rw [Subgraph.isPerfectMatching_iff] at hM' ⊢
      intro x
      obtain ⟨y, hxy, huniq⟩ := hM' x
      refine ⟨y, ?_, fun z hxz ↦ ?_⟩
      · simp only [M'', Subgraph.map_adj]
        exact ⟨x, y, hxy, rfl, rfl⟩
      · apply huniq z
        simp only [M'', Subgraph.map_adj] at hxz
        rcases hxz with ⟨a, b, hab, rfl, rfl⟩
        exact hab
    have hd : Disjoint M''.edgeSet A := by
      rw [Set.disjoint_left]
      intro e heM'' heA
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : M''.Adj x y := Subgraph.mem_edgeSet.mp heM''
        simp only [M'', Subgraph.map_adj] at hxy
        rcases hxy with ⟨a, b, hab, rfl, rfl⟩
        exact (deleteEdges_adj.mp (M'.adj_sub hab)).2 heA
    have heq : M'' = M := h.eq_of_disjoint hM'' hd
    ext x y
    · simp [hM'.2.verts_eq_univ]
    · simp only [toSubgraph_adj, Subgraph.spanningCoe_adj, ← heq, M'', Subgraph.map_adj]
      refine ⟨fun hxy ↦ ⟨x, y, hxy, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ ↦ ?_⟩
      change a = x at ha
      change b = y at hb
      exact ha ▸ hb ▸ hab
  · rintro ⟨hAG, hMA, hMpm, huniq⟩
    have hM : M.IsPerfectMatching := (Subgraph.IsPerfectMatching.toSubgraph_iff hMA).mp hMpm
    have hdisj : A ⊆ G.edgeSet \ M.edgeSet := by
      intro e heA
      refine ⟨hAG heA, fun heM ↦ ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        exact (deleteEdges_adj.mp (hMA (Subgraph.mem_edgeSet.mp heM))).2 heA
    refine ⟨hM, hdisj, fun M' hM' hd ↦ ?_⟩
    have hM'A : M'.spanningCoe ≤ G.deleteEdges A := by
      intro x y hxy
      rw [deleteEdges_adj]
      exact ⟨M'.adj_sub hxy, fun hs ↦ Set.disjoint_left.mp hd hxy hs⟩
    have hsub := huniq ((G.deleteEdges A).toSubgraph M'.spanningCoe hM'A)
      ((Subgraph.IsPerfectMatching.toSubgraph_iff hM'A).mpr hM')
    ext x y
    · simp [hM'.2.verts_eq_univ, hM.2.verts_eq_univ]
    · have hadj := congrArg (fun H : (G.deleteEdges A).Subgraph ↦ H.Adj x y) hsub
      simpa [toSubgraph_adj] using hadj

/-! ### Invariance under graph isomorphisms -/

private theorem edgeSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (N : G.Subgraph) :
    (N.map e.toHom).edgeSet = Sym2.map e '' N.edgeSet := by
  ext s
  induction s using Sym2.ind with
  | _ x' y' =>
    simp only [Subgraph.mem_edgeSet, Subgraph.map_adj, Set.mem_image]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨s(a, b), hab, rfl⟩
    · rintro ⟨t, ht, hst⟩
      induction t using Sym2.ind with
      | _ a b =>
        change s(e a, e b) = s(x', y') at hst
        rcases Sym2.eq_iff.mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, ht, rfl, rfl⟩
        · exact ⟨b, a, N.adj_symm ht, rfl, rfl⟩

/-- Pushing a perfect matching forward along a graph isomorphism yields a perfect matching. -/
theorem isPerfectMatching_map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {M : G.Subgraph} :
    (M.map e.toHom).IsPerfectMatching ↔ M.IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff, Subgraph.isPerfectMatching_iff]
  constructor
  · intro h x
    obtain ⟨y', hy', huniq⟩ := h (e x)
    refine ⟨e.symm y', ?_, fun z hxz ↦ ?_⟩
    · simp only [Subgraph.map_adj] at hy'
      rcases hy' with ⟨a, b, hab, ha, hb⟩
      change e a = e x at ha
      change e b = y' at hb
      have hxa : a = x := e.injective ha
      have hyb : e.symm y' = b := by rw [← hb, e.symm_apply_apply]
      rwa [← hxa, hyb]
    · have hz : (M.map e.toHom).Adj (e x) (e z) := by
        simp only [Subgraph.map_adj]
        exact ⟨x, z, hxz, rfl, rfl⟩
      have hez := huniq (e z) hz
      simpa [hez] using (e.symm_apply_apply z).symm
  · intro h x'
    obtain ⟨y, hy, huniq⟩ := h (e.symm x')
    refine ⟨e y, ?_, fun z' hxz' ↦ ?_⟩
    · simp only [Subgraph.map_adj]
      exact ⟨e.symm x', y, hy, e.apply_symm_apply x', rfl⟩
    · simp only [Subgraph.map_adj] at hxz'
      rcases hxz' with ⟨a, b, hab, ha, hb⟩
      change e a = x' at ha
      change e b = z' at hb
      have ha' : a = e.symm x' := by
        apply e.injective
        rw [ha, e.apply_symm_apply]
      subst ha'
      have hb' := huniq b hab
      rw [← hb, hb']

private theorem map_symm_map_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {M' : G'.Subgraph} (hM' : M'.IsPerfectMatching) :
    (M'.map e.symm.toHom).map e.toHom = M' := by
  ext x' y'
  · simp [hM'.2.verts_eq_univ]
  · simp only [Subgraph.map_adj]
    constructor
    · rintro ⟨a, b, ⟨x'', y'', hxy'', hx'', hy''⟩, ha, hb⟩
      change e.symm x'' = a at hx''
      change e.symm y'' = b at hy''
      change e a = x' at ha
      change e b = y' at hb
      subst hx'' hy''
      rw [e.apply_symm_apply] at ha hb
      subst ha hb
      exact hxy''
    · intro hxy'
      exact ⟨e.symm x', e.symm y', ⟨x', y', hxy', rfl, rfl⟩,
        e.apply_symm_apply x', e.apply_symm_apply y'⟩

/-- Graph isomorphisms preserve `IsForcingSet`. -/
theorem isForcingSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {M : G.Subgraph} {F : Set (Sym2 V)} :
    IsForcingSet G' (M.map e.toHom) (Sym2.map e '' F) ↔ IsForcingSet G M F := by
  have hinj : Function.Injective (Sym2.map (e : V → W)) := Sym2.map.injective e.injective
  constructor
  · rintro ⟨hM, hFM, huniq⟩
    refine ⟨(isPerfectMatching_map_iso e).mp hM, ?_, fun M' hM' hsub ↦ ?_⟩
    · rw [edgeSet_map_iso] at hFM
      exact (Set.image_subset_image_iff hinj).mp hFM
    · have hmap := huniq (M'.map e.toHom) ((isPerfectMatching_map_iso e).mpr hM')
        (by rw [edgeSet_map_iso]; exact Set.image_mono hsub)
      have heq_edge : M'.edgeSet = M.edgeSet := by
        apply (Set.image_eq_image hinj).mp
        rw [← edgeSet_map_iso, ← edgeSet_map_iso, hmap]
      exact (isPerfectMatching_eq_iff_edgeSet_eq hM' ((isPerfectMatching_map_iso e).mp hM)).mpr
        heq_edge
  · rintro ⟨hM, hFM, huniq⟩
    refine ⟨(isPerfectMatching_map_iso e).mpr hM,
      by rw [edgeSet_map_iso]; exact Set.image_mono hFM, ?_⟩
    intro M' hM' hsub
    let N : G.Subgraph := M'.map e.symm.toHom
    have hMN : N.map e.toHom = M' := map_symm_map_eq e hM'
    have hN : N.IsPerfectMatching := (isPerfectMatching_map_iso e.symm).mpr hM'
    have hFN : F ⊆ N.edgeSet := by
      apply (Set.image_subset_image_iff hinj).mp
      rw [← edgeSet_map_iso, hMN]
      exact hsub
    rw [← hMN, huniq N hN hFN]

/-- Graph isomorphisms preserve `IsAntiForcingSet`. -/
theorem isAntiForcingSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {M : G.Subgraph} {A : Set (Sym2 V)} :
    IsAntiForcingSet G' (M.map e.toHom) (Sym2.map e '' A) ↔ IsAntiForcingSet G M A := by
  have hedgeG : G'.edgeSet = Sym2.map e '' G.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ x' y' =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image]
      constructor
      · intro h
        refine ⟨s(e.symm x', e.symm y'), ?_, ?_⟩
        · exact (e.symm.map_adj_iff).mpr h
        · change s(e (e.symm x'), e (e.symm y')) = s(x', y')
          rw [e.apply_symm_apply, e.apply_symm_apply]
      · rintro ⟨t, ht, hst⟩
        induction t using Sym2.ind with
        | _ a b =>
          change s(e a, e b) = s(x', y') at hst
          rcases Sym2.eq_iff.mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (e.map_adj_iff).mpr ht
          · exact (e.map_adj_iff).mpr (G.adj_symm ht)
  have hinj : Function.Injective (Sym2.map (e : V → W)) := Sym2.map.injective e.injective
  constructor
  · rintro ⟨hM, hA, huniq⟩
    refine ⟨(isPerfectMatching_map_iso e).mp hM, ?_, fun M' hM' hd ↦ ?_⟩
    · rw [hedgeG, edgeSet_map_iso, ← Set.image_sdiff hinj] at hA
      exact (Set.image_subset_image_iff hinj).mp hA
    · have hd' : Disjoint (M'.map e.toHom).edgeSet (Sym2.map e '' A) := by
        rw [edgeSet_map_iso]
        exact Set.disjoint_image_of_injective hinj hd
      have hmap := huniq (M'.map e.toHom) ((isPerfectMatching_map_iso e).mpr hM') hd'
      have heq_edge : M'.edgeSet = M.edgeSet := by
        apply (Set.image_eq_image hinj).mp
        rw [← edgeSet_map_iso, ← edgeSet_map_iso, hmap]
      exact (isPerfectMatching_eq_iff_edgeSet_eq hM' ((isPerfectMatching_map_iso e).mp hM)).mpr
        heq_edge
  · rintro ⟨hM, hA, huniq⟩
    refine ⟨(isPerfectMatching_map_iso e).mpr hM, ?_, fun M' hM' hd ↦ ?_⟩
    · rw [hedgeG, edgeSet_map_iso, ← Set.image_sdiff hinj]
      exact Set.image_mono hA
    · let N : G.Subgraph := M'.map e.symm.toHom
      have hMN : N.map e.toHom = M' := map_symm_map_eq e hM'
      have hN : N.IsPerfectMatching := (isPerfectMatching_map_iso e.symm).mpr hM'
      have hdN : Disjoint N.edgeSet A := by
        rw [Set.disjoint_left]
        intro t htN htA
        have ht' : Sym2.map e t ∈ (N.map e.toHom).edgeSet := by
          rw [edgeSet_map_iso]
          exact ⟨t, htN, rfl⟩
        rw [hMN] at ht'
        exact Set.disjoint_left.mp hd ht' ⟨t, htA, rfl⟩
      rw [← hMN, huniq N hN hdN]

/-! ### The 2-subdivision of a simple graph -/

/-- Vertex type of the 2-subdivision of a simple graph `G`: each original vertex `v` gives
`orig v`, and each edge `e ∈ G.edgeSet` together with one of its endpoints `u ∈ e` gives the
subdivision vertex `sub e he u hu`. -/
inductive TwoSubdivideVert (G : SimpleGraph V) : Type u
  | orig (v : V) : TwoSubdivideVert G
  | sub (e : Sym2 V) (he : e ∈ G.edgeSet) (u : V) (hu : u ∈ e) : TwoSubdivideVert G

private theorem sub_congr_edge {G : SimpleGraph V} {e₁ e₂ : Sym2 V} (h : e₁ = e₂)
    (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) (u : V) (hu₁ : u ∈ e₁) (hu₂ : u ∈ e₂) :
    TwoSubdivideVert.sub (G := G) e₁ he₁ u hu₁ = .sub e₂ he₂ u hu₂ := by
  subst h
  rfl

/-- Adjacency relation of the 2-subdivision of `G`: each edge `e = s(u, v)` of `G` is subdivided
into the path `orig u — sub e he u hu — sub e he v hv — orig v`. -/
inductive TwoSubdivideAdj (G : SimpleGraph V) :
    TwoSubdivideVert G → TwoSubdivideVert G → Prop
  | orig_sub (e : Sym2 V) (he : e ∈ G.edgeSet) (u : V) (hu : u ∈ e) :
      TwoSubdivideAdj G (.orig u) (.sub e he u hu)
  | sub_orig (e : Sym2 V) (he : e ∈ G.edgeSet) (u : V) (hu : u ∈ e) :
      TwoSubdivideAdj G (.sub e he u hu) (.orig u)
  | sub_sub (e : Sym2 V) (he : e ∈ G.edgeSet) (u v : V)
      (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) :
      TwoSubdivideAdj G (.sub e he u hu) (.sub e he v hv)

private theorem twoSubdivideAdj_symm (G : SimpleGraph V) :
    Std.Symm (TwoSubdivideAdj G) :=
  ⟨by
    intro x y h
    cases h with
    | orig_sub e he u hu => exact .sub_orig e he u hu
    | sub_orig e he u hu => exact .orig_sub e he u hu
    | sub_sub e he u v hu hv hne => exact .sub_sub e he v u hv hu hne.symm⟩

private theorem twoSubdivideAdj_loopless (G : SimpleGraph V) :
    Std.Irrefl (TwoSubdivideAdj G) :=
  ⟨by
    intro x h
    cases h with
    | sub_sub _ _ _ _ _ _ hne => exact hne rfl⟩

/-- The 2-subdivision of a simple graph `G`, obtained by inserting two degree-2 vertices on each
edge of `G`. -/
def twoSubdivide (G : SimpleGraph V) : SimpleGraph (TwoSubdivideVert G) where
  Adj := TwoSubdivideAdj G
  symm := twoSubdivideAdj_symm G
  loopless := twoSubdivideAdj_loopless G

/-- Adjacency in `twoSubdivide G` is given by `TwoSubdivideAdj G`. -/
theorem twoSubdivide_adj {G : SimpleGraph V} {x y : TwoSubdivideVert G} :
    (twoSubdivide G).Adj x y ↔ TwoSubdivideAdj G x y := by
  rfl

/-- If `V` is finite, then `TwoSubdivideVert G` is finite. -/
instance instFiniteTwoSubdivideVert [Finite V] (G : SimpleGraph V) :
    Finite (TwoSubdivideVert G) := by
  cases nonempty_fintype V
  let f : TwoSubdivideVert G → V ⊕ ((V × V) × V) := fun
    | .orig v => .inl v
    | .sub e _ u _ =>
      .inr ((Classical.choose (Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) e : ∃ p : V × V, s(p.1, p.2) =
        e), u))
  refine Finite.of_injective f fun x y hxy ↦ ?_
  cases x with
  | orig vx =>
    cases y with
    | orig vy => injection hxy with h; subst h; rfl
    | sub _ _ _ _ => nomatch hxy
  | sub ex hex ux hux =>
    cases y with
    | orig _ => nomatch hxy
    | sub ey hey uy huy =>
      dsimp only [f] at hxy
      injection hxy with hp
      injection hp with hp1 hp2
      subst hp2
      have hx_eq : s((Classical.choose (Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) ex :
          ∃ p : V × V, s(p.1, p.2) = ex)).1,
          (Classical.choose (Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) ex :
          ∃ p : V × V, s(p.1, p.2) = ex)).2) = ex :=
        Classical.choose_spec (Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) ex :
          ∃ p : V × V, s(p.1, p.2) = ex)
      have hy_eq : s((Classical.choose (Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) ey :
          ∃ p : V × V, s(p.1, p.2) = ey)).1,
          (Classical.choose (Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) ey :
          ∃ p : V × V, s(p.1, p.2) = ey)).2) = ey :=
        Classical.choose_spec (Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) ey :
          ∃ p : V × V, s(p.1, p.2) = ey)
      have hexy : ex = ey := by rw [← hx_eq, hp1, hy_eq]
      exact sub_congr_edge hexy hex hey ux hux huy

/-- The end subdivision edge `e^u` joining `orig u` to `sub s(u, v) _ u _` for an adjacency
`h : G.Adj u v`. -/
@[expose]
def endEdge (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : Sym2 (TwoSubdivideVert G) :=
  s(.orig u, .sub s(u, v) h u (Sym2.mem_mk_left u v))

/-- The middle subdivision edge `e^mid` joining the two subdivision vertices of `s(u, v)` for an
adjacency `h : G.Adj u v`. -/
@[expose]
def midEdge (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : Sym2 (TwoSubdivideVert G) :=
  s(.sub s(u, v) h u (Sym2.mem_mk_left u v),
    .sub s(u, v) h v (Sym2.mem_mk_right u v))

/-- Symmetry of `midEdge` across the two endpoints of an undirected edge. -/
theorem midEdge_symm (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    midEdge G h.symm = midEdge G h := by
  have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
  rw [midEdge, midEdge,
    sub_congr_edge hswap h.symm h v (Sym2.mem_mk_left v u) (Sym2.mem_mk_right u v),
    sub_congr_edge hswap h.symm h u (Sym2.mem_mk_right v u) (Sym2.mem_mk_left u v),
    Sym2.eq_swap]

/-- Every `endEdge` is an edge of `twoSubdivide G`. -/
theorem endEdge_mem_edgeSet (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    endEdge G h ∈ (twoSubdivide G).edgeSet :=
  TwoSubdivideAdj.orig_sub s(u, v) h u (Sym2.mem_mk_left u v)

/-- Every `midEdge` is an edge of `twoSubdivide G`. -/
theorem midEdge_mem_edgeSet (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    midEdge G h ∈ (twoSubdivide G).edgeSet :=
  TwoSubdivideAdj.sub_sub s(u, v) h u v (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) h.ne

/-- The set of all middle subdivision edges `E_mid` of `twoSubdivide G`. -/
def midEdgeSet (G : SimpleGraph V) : Set (Sym2 (TwoSubdivideVert G)) :=
  { e' | ∃ (u v : V) (h : G.Adj u v), e' = midEdge G h }

/-- Membership characterization for `midEdgeSet G`. -/
theorem mem_midEdgeSet_iff {G : SimpleGraph V} {e' : Sym2 (TwoSubdivideVert G)} :
    e' ∈ midEdgeSet G ↔ ∃ (u v : V) (h : G.Adj u v), e' = midEdge G h := by
  rfl

/-- The set of all end subdivision edges `E_end` of `twoSubdivide G`. -/
def endEdgeSet (G : SimpleGraph V) : Set (Sym2 (TwoSubdivideVert G)) :=
  { e' | ∃ (u v : V) (h : G.Adj u v), e' = endEdge G h }

/-- Membership characterization for `endEdgeSet G`. -/
theorem mem_endEdgeSet_iff {G : SimpleGraph V} {e' : Sym2 (TwoSubdivideVert G)} :
    e' ∈ endEdgeSet G ↔ ∃ (u v : V) (h : G.Adj u v), e' = endEdge G h := by
  rfl

/-- `midEdgeSet G` and `endEdgeSet G` are disjoint. -/
theorem disjoint_midEdgeSet_endEdgeSet (G : SimpleGraph V) :
    Disjoint (midEdgeSet G) (endEdgeSet G) := by
  rw [Set.disjoint_left]
  rintro e' ⟨u₁, v₁, h₁, rfl⟩ ⟨u₂, v₂, h₂, heq⟩
  simp only [midEdge, endEdge, Sym2.eq_iff] at heq
  rcases heq with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩

/-- Every edge of `twoSubdivide G` belongs to `midEdgeSet G ∪ endEdgeSet G`. -/
theorem edgeSet_twoSubdivide_eq (G : SimpleGraph V) :
    (twoSubdivide G).edgeSet = midEdgeSet G ∪ endEdgeSet G := by
  ext e'
  constructor
  · intro he'
    induction e' using Sym2.ind with
    | _ x y =>
      have hxy : TwoSubdivideAdj G x y := he'
      cases hxy with
      | orig_sub e he u hu =>
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := he
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact Or.inr ⟨u, b, hab, rfl⟩
          · refine Or.inr ⟨u, a, hab.symm, ?_⟩
            rw [endEdge,
              sub_congr_edge Sym2.eq_swap he hab.symm u hu (Sym2.mem_mk_left u a)]
      | sub_orig e he u hu =>
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := he
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · refine Or.inr ⟨u, b, hab, ?_⟩
            rw [endEdge, Sym2.eq_swap]
          · refine Or.inr ⟨u, a, hab.symm, ?_⟩
            rw [endEdge, Sym2.eq_swap,
              sub_congr_edge Sym2.eq_swap he hab.symm u hu (Sym2.mem_mk_left u a)]
      | sub_sub e he u v hu hv hne =>
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := he
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl ⟨u, v, hab, rfl⟩
          · refine Or.inl ⟨v, u, hab, ?_⟩
            rw [midEdge, Sym2.eq_swap]
          · exact (hne rfl).elim
  · rintro (⟨u, v, h, rfl⟩ | ⟨u, v, h, rfl⟩)
    · exact midEdge_mem_edgeSet G h
    · exact endEdge_mem_edgeSet G h

private theorem sub_neighbors_eq (G : SimpleGraph V) {u v : V} (h : G.Adj u v)
    (w : TwoSubdivideVert G) :
    (twoSubdivide G).Adj (.sub s(u, v) h u (Sym2.mem_mk_left u v)) w ↔
      w = .orig u ∨ w = .sub s(u, v) h v (Sym2.mem_mk_right u v) := by
  constructor
  · intro hadj
    cases hadj with
    | sub_orig _ _ _ _ => exact Or.inl rfl
    | sub_sub _ _ _ w' _ hw' hne =>
      rcases Sym2.mem_iff.mp hw' with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact .sub_orig s(u, v) h u (Sym2.mem_mk_left u v)
    · exact .sub_sub s(u, v) h u v (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) h.ne

/-- **Subdivided-edge dichotomy**: for every perfect matching `M'` of `twoSubdivide G` and every
edge `h : G.Adj u v`, either `midEdge G h ∈ M'.edgeSet` and neither end edge lies in `M'.edgeSet`,
or `midEdge G h ∉ M'.edgeSet` and both end edges lie in `M'.edgeSet`. -/
theorem twoSubdivide_perfectMatching_dichotomy {G : SimpleGraph V}
    {M' : (twoSubdivide G).Subgraph} (hM' : M'.IsPerfectMatching) {u v : V} (h : G.Adj u v) :
    Xor (midEdge G h ∈ M'.edgeSet ∧ endEdge G h ∉ M'.edgeSet ∧ endEdge G h.symm ∉ M'.edgeSet)
      (midEdge G h ∉ M'.edgeSet ∧ endEdge G h ∈ M'.edgeSet ∧ endEdge G h.symm ∈ M'.edgeSet) := by
  let su : TwoSubdivideVert G := .sub s(u, v) h u (Sym2.mem_mk_left u v)
  let sv : TwoSubdivideVert G := .sub s(u, v) h v (Sym2.mem_mk_right u v)
  have hv_eq : TwoSubdivideVert.sub (G := G) s(v, u) h.symm v (Sym2.mem_mk_left v u) = sv :=
    sub_congr_edge Sym2.eq_swap h.symm h v (Sym2.mem_mk_left v u) (Sym2.mem_mk_right u v)
  have hend_u : endEdge G h ∈ M'.edgeSet ↔ M'.Adj su (.orig u) := by
    change M'.Adj (.orig u) su ↔ M'.Adj su (.orig u)
    exact M'.adj_comm (.orig u) su
  have hend_v : endEdge G h.symm ∈ M'.edgeSet ↔ M'.Adj sv (.orig v) := by
    change M'.Adj (.orig v) (.sub s(v, u) h.symm v (Sym2.mem_mk_left v u)) ↔ M'.Adj sv (.orig v)
    rw [hv_eq]
    exact M'.adj_comm (.orig v) sv
  have hmid : midEdge G h ∈ M'.edgeSet ↔ M'.Adj su sv := Iff.rfl
  by_cases hm : M'.Adj su sv
  · refine Or.inl ⟨⟨hmid.mpr hm, ?_, ?_⟩, fun h₂ ↦ h₂.1 (hmid.mpr hm)⟩
    · rw [hend_u]
      intro hu
      obtain ⟨w, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' su
      have h1 := (huniq sv hm).trans (huniq (.orig u) hu).symm
      dsimp only [sv] at h1
      nomatch h1
    · rw [hend_v]
      intro hv
      obtain ⟨w, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' sv
      have h1 := (huniq su hm.symm).trans (huniq (.orig v) hv).symm
      dsimp only [su] at h1
      nomatch h1
  · refine Or.inr ⟨⟨mt hmid.mp hm, ?_, ?_⟩, fun h₁ ↦ hm (hmid.mp h₁.1)⟩
    · rw [hend_u]
      obtain ⟨w, hsuw, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' su
      rcases (sub_neighbors_eq G h w).mp (M'.adj_sub hsuw) with rfl | rfl
      · exact hsuw
      · exact (hm hsuw).elim
    · rw [hend_v]
      obtain ⟨w, hsvw, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' sv
      have hadj' : (twoSubdivide G).Adj
          (.sub s(v, u) h.symm v (Sym2.mem_mk_left v u)) w := by
        rw [hv_eq]
        exact M'.adj_sub hsvw
      rcases (sub_neighbors_eq G h.symm w).mp hadj' with rfl | rfl
      · exact hsvw
      · have hw_eq : TwoSubdivideVert.sub (G := G) s(v, u) h.symm u (Sym2.mem_mk_right v u) = su :=
          sub_congr_edge Sym2.eq_swap h.symm h u (Sym2.mem_mk_right v u) (Sym2.mem_mk_left u v)
        rw [hw_eq] at hsvw
        exact (hm hsvw.symm).elim

/-! ### Perfect-matching bijection between `G` and `twoSubdivide G` -/

private def phiAdj {G : SimpleGraph V} (M : G.Subgraph) :
    TwoSubdivideVert G → TwoSubdivideVert G → Prop
  | .orig u, .sub e _ u' _ => u = u' ∧ e ∈ M.edgeSet
  | .sub e _ u' _, .orig u => u = u' ∧ e ∈ M.edgeSet
  | .sub e₁ _ u _, .sub e₂ _ v _ => e₁ = e₂ ∧ u ≠ v ∧ e₁ ∉ M.edgeSet
  | .orig _, .orig _ => False

/-- Forward map `φ` lifting a subgraph `M` of `G` to a spanning subgraph of `twoSubdivide G`:
each edge `e ∈ M.edgeSet` contributes its two end edges, and each `e ∉ M.edgeSet` contributes its
middle edge. -/
def twoSubdivideLiftMatching {G : SimpleGraph V} (M : G.Subgraph) : (twoSubdivide G).Subgraph where
  verts := Set.univ
  Adj := phiAdj M
  adj_sub := by
    intro x y hxy
    cases x with
    | orig u =>
      cases y with
      | orig v => cases hxy
      | sub e he u' hu' =>
        obtain ⟨rfl, _⟩ := hxy
        exact .orig_sub e he u hu'
    | sub e₁ he₁ u hu =>
      cases y with
      | orig v =>
        obtain ⟨rfl, _⟩ := hxy
        exact .sub_orig e₁ he₁ v hu
      | sub e₂ he₂ v hv =>
        obtain ⟨rfl, hne, _⟩ := hxy
        exact .sub_sub e₁ he₁ u v hu hv hne
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    intro x y hxy
    cases x <;> cases y <;> simp only [phiAdj] at hxy ⊢
    · exact hxy
    · exact hxy
    · exact ⟨hxy.1.symm, hxy.2.1.symm, hxy.1 ▸ hxy.2.2⟩⟩

/-- `twoSubdivideLiftMatching M` spans all vertices of `twoSubdivide G`. -/
@[simp]
theorem twoSubdivideLiftMatching_verts {G : SimpleGraph V} (M : G.Subgraph) :
    (twoSubdivideLiftMatching M).verts = Set.univ := by
  rfl

/-- Membership of `midEdge G h` in `twoSubdivideLiftMatching M`. -/
theorem midEdge_mem_twoSubdivideLiftMatching_iff {G : SimpleGraph V} {M : G.Subgraph}
    {u v : V} (h : G.Adj u v) :
    midEdge G h ∈ (twoSubdivideLiftMatching M).edgeSet ↔ s(u, v) ∉ M.edgeSet := by
  simp [midEdge, twoSubdivideLiftMatching, phiAdj, h.ne]

/-- Membership of `endEdge G h` in `twoSubdivideLiftMatching M`. -/
theorem endEdge_mem_twoSubdivideLiftMatching_iff {G : SimpleGraph V} {M : G.Subgraph}
    {u v : V} (h : G.Adj u v) :
    endEdge G h ∈ (twoSubdivideLiftMatching M).edgeSet ↔ s(u, v) ∈ M.edgeSet := by
  simp [endEdge, twoSubdivideLiftMatching, phiAdj]

/-- If `M` is a perfect matching of `G`, then `twoSubdivideLiftMatching M` is a perfect matching
of `twoSubdivide G`. -/
theorem isPerfectMatching_twoSubdivideLiftMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    (twoSubdivideLiftMatching M).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  cases x with
  | orig u =>
    obtain ⟨v, huv, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM u
    have heG : s(u, v) ∈ G.edgeSet := M.adj_sub huv
    refine ⟨.sub s(u, v) heG u (Sym2.mem_mk_left u v), ⟨rfl, huv⟩, ?_⟩
    intro y hy
    cases y with
    | orig w => cases hy
    | sub e he u' hu' =>
      obtain ⟨rfl, heM⟩ := hy
      induction e using Sym2.ind with
      | _ a b =>
        have hab : M.Adj a b := heM
        rcases Sym2.mem_iff.mp hu' with rfl | rfl
        · have hbv : b = v := huniq b hab
          subst hbv
          rfl
        · have hav : a = v := huniq a hab.symm
          subst hav
          exact sub_congr_edge Sym2.eq_swap he heG u hu' (Sym2.mem_mk_left u a)
  | sub e he u hu =>
    induction e using Sym2.ind with
    | _ a b =>
      have habG : G.Adj a b := he
      by_cases heM : s(a, b) ∈ M.edgeSet
      · refine ⟨.orig u, ⟨rfl, heM⟩, fun y hy ↦ ?_⟩
        cases y with
        | orig w =>
          exact congrArg TwoSubdivideVert.orig hy.1
        | sub e' he' w hw =>
          obtain ⟨rfl, _, hnM⟩ := hy
          exact (hnM heM).elim
      · rcases Sym2.mem_iff.mp hu with rfl | rfl
        · refine ⟨.sub s(u, b) he b (Sym2.mem_mk_right u b), ⟨rfl, habG.ne, heM⟩, fun y hy ↦ ?_⟩
          cases y with
          | orig w => exact (heM hy.2).elim
          | sub e' he' w hw =>
            obtain ⟨rfl, hne, _⟩ := hy
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact (hne rfl).elim
            · rfl
        · refine ⟨.sub s(a, u) he a (Sym2.mem_mk_left a u), ⟨rfl, habG.ne.symm, heM⟩,
            fun y hy ↦ ?_⟩
          cases y with
          | orig w => exact (heM hy.2).elim
          | sub e' he' w hw =>
            obtain ⟨rfl, hne, _⟩ := hy
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · rfl
            · exact (hne rfl).elim

/-- Inverse map `ψ` projecting a subgraph `M'` of `twoSubdivide G` back to a spanning subgraph of
`G`: an edge `h : G.Adj u v` belongs to `twoSubdivideProjMatching M'` iff
`midEdge G h ∉ M'.edgeSet`. -/
def twoSubdivideProjMatching {G : SimpleGraph V} (M' : (twoSubdivide G).Subgraph) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ h : G.Adj u v, midEdge G h ∉ M'.edgeSet
  adj_sub h := h.choose
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro u v ⟨h, hn⟩
    exact ⟨h.symm, by rwa [midEdge_symm]⟩⟩

/-- If `M'` is a perfect matching of `twoSubdivide G`, then `twoSubdivideProjMatching M'` is a
perfect matching of `G`. -/
theorem isPerfectMatching_twoSubdivideProjMatching {G : SimpleGraph V}
    {M' : (twoSubdivide G).Subgraph} (hM' : M'.IsPerfectMatching) :
    (twoSubdivideProjMatching M').IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro u
  obtain ⟨y, huy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' (.orig u)
  cases hd : M'.adj_sub huy with
  | orig_sub e he _ hu =>
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · have hend : endEdge G hab ∈ M'.edgeSet := huy
        have hnmid : midEdge G hab ∉ M'.edgeSet := by
          rcases twoSubdivide_perfectMatching_dichotomy hM' hab with
            ⟨⟨_, hne, _⟩, _⟩ | ⟨⟨hnm, _⟩, _⟩
          · exact (hne hend).elim
          · exact hnm
        refine ⟨b, ⟨hab, hnmid⟩, fun w ⟨huw, hnmid_w⟩ ↦ ?_⟩
        have hend_w : endEdge G huw ∈ M'.edgeSet := by
          rcases twoSubdivide_perfectMatching_dichotomy hM' huw with
            ⟨⟨hm, _⟩, _⟩ | ⟨⟨_, hew, _⟩, _⟩
          · exact (hnmid_w hm).elim
          · exact hew
        have hsub_eq := (huniq _ hend_w).trans (huniq _ huy).symm
        have he_eq : s(u, w) = s(u, b) := by
          injection hsub_eq
        rcases Sym2.eq_iff.mp he_eq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hab.ne rfl).elim
      · have huy' : endEdge G hab.symm ∈ M'.edgeSet := by
          have hsub := sub_congr_edge Sym2.eq_swap he hab.symm u hu (Sym2.mem_mk_left u a)
          change M'.Adj (.orig u) (.sub s(u, a) hab.symm u (Sym2.mem_mk_left u a))
          rwa [← hsub]
        have hnmid : midEdge G hab.symm ∉ M'.edgeSet := by
          rcases twoSubdivide_perfectMatching_dichotomy hM' hab.symm with
            ⟨⟨_, hne, _⟩, _⟩ | ⟨⟨hnm, _⟩, _⟩
          · exact (hne huy').elim
          · exact hnm
        refine ⟨a, ⟨hab.symm, hnmid⟩, fun w ⟨huw, hnmid_w⟩ ↦ ?_⟩
        have hend_w : endEdge G huw ∈ M'.edgeSet := by
          rcases twoSubdivide_perfectMatching_dichotomy hM' huw with
            ⟨⟨hm, _⟩, _⟩ | ⟨⟨_, hew, _⟩, _⟩
          · exact (hnmid_w hm).elim
          · exact hew
        have hsub_eq := (huniq _ hend_w).trans (huniq _ huy').symm
        have he_eq : s(u, w) = s(u, a) := by
          injection hsub_eq
        rcases Sym2.eq_iff.mp he_eq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hab.symm.ne rfl).elim

/-- Canonical bijection between perfect matchings of `G` and perfect matchings of
`twoSubdivide G`. -/
def twoSubdividePerfectMatchingEquiv (G : SimpleGraph V) :
    { M : G.Subgraph // M.IsPerfectMatching } ≃
      { M' : (twoSubdivide G).Subgraph // M'.IsPerfectMatching } where
  toFun M := ⟨twoSubdivideLiftMatching M.val, isPerfectMatching_twoSubdivideLiftMatching M.property⟩
  invFun M' := ⟨twoSubdivideProjMatching M'.val,
    isPerfectMatching_twoSubdivideProjMatching M'.property⟩
  left_inv := by
    rintro ⟨M, hM⟩
    apply Subtype.ext
    refine eq_of_isPerfectMatching_of_edgeSet_subset
      (isPerfectMatching_twoSubdivideProjMatching (isPerfectMatching_twoSubdivideLiftMatching hM))
      hM ?_
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, hnmid⟩ := Subgraph.mem_edgeSet.mp he
      by_contra hnM
      exact hnmid ((midEdge_mem_twoSubdivideLiftMatching_iff huv).mpr hnM)
  right_inv := by
    rintro ⟨M', hM'⟩
    apply Subtype.ext
    refine eq_of_isPerfectMatching_of_edgeSet_subset
      (isPerfectMatching_twoSubdivideLiftMatching (isPerfectMatching_twoSubdivideProjMatching hM'))
      hM' ?_
    intro e' he'
    have he'_mem : e' ∈ midEdgeSet G ∪ endEdgeSet G := by
      rw [← edgeSet_twoSubdivide_eq G]
      exact Subgraph.edgeSet_subset (twoSubdivideLiftMatching _) he'
    rcases he'_mem with ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩
    · have hnproj := (midEdge_mem_twoSubdivideLiftMatching_iff huv).mp he'
      by_contra hnm
      exact hnproj (Subgraph.mem_edgeSet.mpr ⟨huv, hnm⟩)
    · have hproj := (endEdge_mem_twoSubdivideLiftMatching_iff huv).mp he'
      obtain ⟨_, hnmid⟩ := Subgraph.mem_edgeSet.mp hproj
      rcases twoSubdivide_perfectMatching_dichotomy hM' huv with ⟨⟨hm, _⟩, _⟩ | ⟨⟨_, hend, _⟩, _⟩
      · exact (hnmid hm).elim
      · exact hend

/-- Projecting a perfect matching of `twoSubdivide G` to `G` and lifting back recovers `M'`. -/
theorem twoSubdivideLiftMatching_twoSubdivideProjMatching {G : SimpleGraph V}
    {M' : (twoSubdivide G).Subgraph} (hM' : M'.IsPerfectMatching) :
    twoSubdivideLiftMatching (twoSubdivideProjMatching M') = M' :=
  congrArg Subtype.val ((twoSubdividePerfectMatchingEquiv G).right_inv ⟨M', hM'⟩)

/-- Lifting a perfect matching of `G` to `twoSubdivide G` and projecting back recovers `M`. -/
theorem twoSubdivideProjMatching_twoSubdivideLiftMatching {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    twoSubdivideProjMatching (twoSubdivideLiftMatching M) = M :=
  congrArg Subtype.val ((twoSubdividePerfectMatchingEquiv G).left_inv ⟨M, hM⟩)

/-! ### Anti-forcing compression and forcing/anti-forcing duality -/

/-- Single-step replacement lemma: removing an end edge `endEdge G h` from an anti-forcing set `A`
of `M'` and inserting the middle edge `midEdge G hf` of the unique `M'`-matched edge at `u` yields
another anti-forcing set of `M'`. -/
theorem isAntiForcingSet_replace_endEdge {G : SimpleGraph V}
    {M' : (twoSubdivide G).Subgraph} {A : Set (Sym2 (TwoSubdivideVert G))}
    (hA : IsAntiForcingSet (twoSubdivide G) M' A) {u v : V} (h : G.Adj u v)
    (hendA : endEdge G h ∈ A) :
    ∃ (w : V) (hf : G.Adj u w),
      IsAntiForcingSet (twoSubdivide G) M' ((A \ {endEdge G h}) ∪ {midEdge G hf}) := by
  have hM' : M'.IsPerfectMatching := hA.isPerfectMatching
  have hproj := isPerfectMatching_twoSubdivideProjMatching hM'
  obtain ⟨w, ⟨hf, hnmid_f⟩, -⟩ := Subgraph.isPerfectMatching_iff.mp hproj u
  refine ⟨w, hf, hM', ?_, fun M'' hM'' hd ↦ ?_⟩
  · intro x hx
    rcases hx with ⟨hxA, _⟩ | rfl
    · exact hA.2.1 hxA
    · exact ⟨midEdge_mem_edgeSet G hf, hnmid_f⟩
  · refine hA.eq_of_disjoint hM'' (Set.disjoint_left.mpr fun x hxM'' hxA ↦ ?_)
    by_cases hxe : x = endEdge G h
    · subst hxe
      have hnm'' : midEdge G hf ∉ M''.edgeSet := fun hm ↦
        Set.disjoint_left.mp hd hm (Or.inr rfl)
      have hend_f : endEdge G hf ∈ M''.edgeSet := by
        rcases twoSubdivide_perfectMatching_dichotomy hM'' hf with ⟨⟨hm, _⟩, _⟩ | ⟨⟨_, hef, _⟩, _⟩
        · exact (hnm'' hm).elim
        · exact hef
      obtain ⟨z, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM'' (.orig u)
      have hz1 := huniq _ hxM''
      have hz2 := huniq _ hend_f
      have heq_sub : TwoSubdivideVert.sub (G := G) s(u, v) h u (Sym2.mem_mk_left u v) =
          .sub s(u, w) hf u (Sym2.mem_mk_left u w) :=
        hz1.trans hz2.symm
      have heq_sym : s(u, v) = s(u, w) := by injection heq_sub
      have hvw : v = w := by
        rcases Sym2.eq_iff.mp heq_sym with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (h.ne rfl).elim
      subst hvw
      have hend_M' : endEdge G h ∈ M'.edgeSet := by
        rcases twoSubdivide_perfectMatching_dichotomy hM' h with ⟨⟨hm, _⟩, _⟩ | ⟨⟨_, heh, _⟩, _⟩
        · exact (hnmid_f hm).elim
        · exact heh
      exact Set.disjoint_left.mp hA.disjoint_edgeSet hend_M' hendA
    · exact Set.disjoint_left.mp hd hxM'' (Or.inl ⟨hxA, hxe⟩)

/-- For any perfect matching `M'` of `twoSubdivide G` and any finite anti-forcing set `A` of `M'`,
there exists an anti-forcing set `A'` of `M'` with `A' ⊆ midEdgeSet G` and `A'.ncard ≤ A.ncard`. -/
theorem exists_isAntiForcingSet_subset_midEdgeSet {G : SimpleGraph V}
    {M' : (twoSubdivide G).Subgraph} {A : Set (Sym2 (TwoSubdivideVert G))}
    (hfin : A.Finite) (hA : IsAntiForcingSet (twoSubdivide G) M' A) :
    ∃ A' : Set (Sym2 (TwoSubdivideVert G)),
      IsAntiForcingSet (twoSubdivide G) M' A' ∧ A' ⊆ midEdgeSet G ∧ A'.ncard ≤ A.ncard := by
  have hmain : ∀ n : ℕ, ∀ B : Set (Sym2 (TwoSubdivideVert G)), B.Finite →
      (B ∩ endEdgeSet G).ncard = n → IsAntiForcingSet (twoSubdivide G) M' B →
      ∃ A', IsAntiForcingSet (twoSubdivide G) M' A' ∧ A' ⊆ midEdgeSet G ∧ A'.ncard ≤ B.ncard := by
    intro n
    induction n with
    | zero =>
      intro B hBfin h0 hB
      refine ⟨B, hB, fun x hx ↦ ?_, le_rfl⟩
      have hx_mem : x ∈ midEdgeSet G ∪ endEdgeSet G := by
        rw [← edgeSet_twoSubdivide_eq G]
        exact hB.subset_edgeSet hx
      rcases hx_mem with hmid | hend
      · exact hmid
      · have hne : (B ∩ endEdgeSet G).Nonempty := ⟨x, hx, hend⟩
        have hpos : 0 < (B ∩ endEdgeSet G).ncard :=
          (Set.ncard_pos (hBfin.inter_of_left _)).mpr hne
        omega
    | succ n ih =>
      intro B hBfin hsucc hB
      have hne : (B ∩ endEdgeSet G).Nonempty := by
        apply (Set.ncard_pos (hBfin.inter_of_left _)).mp
        omega
      obtain ⟨x, hxB, u, v, h, rfl⟩ := hne
      obtain ⟨w, hf, hB₁⟩ := isAntiForcingSet_replace_endEdge hB h hxB
      let B₁ := (B \ {endEdge G h}) ∪ {midEdge G hf}
      have hB₁fin : B₁.Finite := hBfin.sdiff.union (Set.finite_singleton _)
      have hmid_not_end : midEdge G hf ∉ endEdgeSet G :=
        Set.disjoint_left.mp (disjoint_midEdgeSet_endEdgeSet G) ⟨u, w, hf, rfl⟩
      have hinter : B₁ ∩ endEdgeSet G = (B ∩ endEdgeSet G) \ {endEdge G h} := by
        ext y
        simp only [B₁, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hyB, hne'⟩ | rfl, hyE⟩
          · exact ⟨⟨hyB, hyE⟩, hne'⟩
          · exact (hmid_not_end hyE).elim
        · rintro ⟨⟨hyB, hyE⟩, hne'⟩
          exact ⟨Or.inl ⟨hyB, hne'⟩, hyE⟩
      have hmem_inter : endEdge G h ∈ B ∩ endEdgeSet G := ⟨hxB, u, v, h, rfl⟩
      have hncard_inter : (B₁ ∩ endEdgeSet G).ncard = n := by
        rw [hinter, Set.ncard_sdiff_singleton_of_mem hmem_inter]
        omega
      have hncard_le : B₁.ncard ≤ B.ncard := by
        have h1 : B₁.ncard ≤ (B \ {endEdge G h}).ncard + 1 :=
          Set.ncard_union_le (B \ {endEdge G h}) {midEdge G hf}
            |>.trans (by simp)
        rw [Set.ncard_sdiff_singleton_of_mem hxB] at h1
        have hpos : 1 ≤ B.ncard := (Set.ncard_pos hBfin).mpr ⟨endEdge G h, hxB⟩
        omega
      obtain ⟨A', hA'afs, hA'mid, hA'le⟩ := ih B₁ hB₁fin hncard_inter hB₁
      exact ⟨A', hA'afs, hA'mid, hA'le.trans hncard_le⟩
  exact hmain (A ∩ endEdgeSet G).ncard A hfin rfl hA

/-- Mapping an edge of `G` to its middle subdivision edge in `twoSubdivide G`. -/
noncomputable def edgeToMidEdge (G : SimpleGraph V) : G.edgeSet → Sym2 (TwoSubdivideVert G) :=
  fun ⟨e, _⟩ ↦ by
    classical
    exact Sym2.lift ⟨fun u v ↦
      if h : G.Adj u v then midEdge G h else s(.orig u, .orig v),
      fun u v ↦ by
        dsimp only
        by_cases h : G.Adj u v
        · rw [dite_eq_left h, dite_eq_left h.symm, midEdge_symm]
        · have h' : ¬ G.Adj v u := mt G.adj_symm h
          rw [dite_eq_right h, dite_eq_right h']
          exact Sym2.eq_swap⟩ e

private theorem edgeToMidEdge_mk {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    edgeToMidEdge G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr h⟩ = midEdge G h := by
  classical
  change Sym2.lift _ s(u, v) = midEdge G h
  dsimp only [Sym2.lift_mk]
  rw [dite_eq_left h]

private theorem edgeToMidEdge_injective (G : SimpleGraph V) :
    Function.Injective (edgeToMidEdge G) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
  apply Subtype.ext
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have h₁ : G.Adj u₁ v₁ := he₁
      have h₂ : G.Adj u₂ v₂ := he₂
      rw [edgeToMidEdge_mk h₁, edgeToMidEdge_mk h₂] at heq
      simp only [midEdge, Sym2.eq_iff] at heq
      rcases heq with ⟨hsub, _⟩ | ⟨hsub, _⟩ <;> injection hsub

/-- **Forcing / Anti-forcing Duality**: on a finite vertex type `V`, a perfect matching `M` of `G`
admits a forcing set of cardinality at most `k` if and only if the corresponding perfect matching
`twoSubdivideLiftMatching M` of `twoSubdivide G` admits an anti-forcing set of cardinality at most
`k`. -/
theorem exists_isForcingSet_ncard_le_iff_exists_isAntiForcingSet_twoSubdivide [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching) (k : ℕ) :
    (∃ F : Set (Sym2 V), IsForcingSet G M F ∧ F.ncard ≤ k) ↔
      ∃ A : Set (Sym2 (TwoSubdivideVert G)),
        IsAntiForcingSet (twoSubdivide G) (twoSubdivideLiftMatching M) A ∧ A.ncard ≤ k := by
  let emb : G.edgeSet → Sym2 (TwoSubdivideVert G) := edgeToMidEdge G
  have hemb_inj : Function.Injective emb := edgeToMidEdge_injective G
  constructor
  · rintro ⟨F, hF, hFk⟩
    let Fsub : Set G.edgeSet := { e | (e : Sym2 V) ∈ F }
    let A : Set (Sym2 (TwoSubdivideVert G)) := emb '' Fsub
    refine ⟨A, ⟨isPerfectMatching_twoSubdivideLiftMatching hM, ?_, fun M' hM' hd ↦ ?_⟩, ?_⟩
    · rintro x ⟨⟨e, heG⟩, heF, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := heG
        change edgeToMidEdge G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩ ∈ _
        rw [edgeToMidEdge_mk huv]
        exact ⟨midEdge_mem_edgeSet G huv,
          (midEdge_mem_twoSubdivideLiftMatching_iff huv).not.mpr (not_not.mpr (hF.2.1 heF))⟩
    · have hproj := isPerfectMatching_twoSubdivideProjMatching hM'
      have hFsub_proj : F ⊆ (twoSubdivideProjMatching M').edgeSet := by
        intro e heF
        have heG : e ∈ G.edgeSet := Subgraph.edgeSet_subset M (hF.2.1 heF)
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := heG
          have hmidA : midEdge G huv ∈ A :=
            ⟨⟨s(u, v), heG⟩, heF, edgeToMidEdge_mk huv⟩
          have hnmid : midEdge G huv ∉ M'.edgeSet := fun hm ↦ Set.disjoint_left.mp hd hm hmidA
          exact Subgraph.mem_edgeSet.mpr ⟨huv, hnmid⟩
      have heq : twoSubdivideProjMatching M' = M := hF.eq_of_subset hproj hFsub_proj
      have hequiv := (twoSubdividePerfectMatchingEquiv G).right_inv ⟨M', hM'⟩
      simpa [twoSubdividePerfectMatchingEquiv, heq] using congrArg Subtype.val hequiv.symm
    · have hcard1 : A.ncard = Fsub.ncard := Set.ncard_image_of_injective Fsub hemb_inj
      have hcard2 : Fsub.ncard = F.ncard := by
        have himg : Subtype.val '' Fsub = F := by
          ext e
          exact ⟨fun ⟨⟨_, _⟩, h, rfl⟩ ↦ h,
            fun he ↦ ⟨⟨e, Subgraph.edgeSet_subset M (hF.2.1 he)⟩, he, rfl⟩⟩
        rw [← himg, Set.ncard_image_of_injective Fsub Subtype.val_injective]
      omega
  · rintro ⟨A, hA, hAk⟩
    obtain ⟨A', hA', hA'mid, hA'le⟩ :=
      exists_isAntiForcingSet_subset_midEdgeSet (Set.toFinite A) hA
    let F : Set (Sym2 V) := { e | ∃ he : e ∈ G.edgeSet, emb ⟨e, he⟩ ∈ A' }
    refine ⟨F, ⟨hM, ?_, fun M'' hM'' hFM'' ↦ ?_⟩, ?_⟩
    · rintro e ⟨heG, heA'⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := heG
        change edgeToMidEdge G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩ ∈ A' at heA'
        rw [edgeToMidEdge_mk huv] at heA'
        have hnM := (hA'.2.1 heA').2
        by_contra hn
        exact hnM ((midEdge_mem_twoSubdivideLiftMatching_iff huv).mpr hn)
    · have hd : Disjoint (twoSubdivideLiftMatching M'').edgeSet A' := by
        rw [Set.disjoint_left]
        intro x hxM'' hxA'
        obtain ⟨u, v, huv, rfl⟩ := hA'mid hxA'
        have hnM'' : s(u, v) ∉ M''.edgeSet :=
          (midEdge_mem_twoSubdivideLiftMatching_iff huv).mp hxM''
        have hFuv : s(u, v) ∈ F :=
          ⟨(SimpleGraph.mem_edgeSet G).mpr huv, by
            change edgeToMidEdge G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩ ∈ A'
            rwa [edgeToMidEdge_mk huv]⟩
        exact hnM'' (hFM'' hFuv)
      have heq := hA'.eq_of_disjoint (isPerfectMatching_twoSubdivideLiftMatching hM'') hd
      have heq_sub : (twoSubdividePerfectMatchingEquiv G) ⟨M'', hM''⟩ =
          (twoSubdividePerfectMatchingEquiv G) ⟨M, hM⟩ := Subtype.ext heq
      exact congrArg Subtype.val ((twoSubdividePerfectMatchingEquiv G).injective heq_sub)
    · let Fsub : Set G.edgeSet := { e | emb e ∈ A' }
      have himgA' : emb '' Fsub = A' := by
        ext x
        constructor
        · rintro ⟨_, he, rfl⟩; exact he
        · intro hx
          obtain ⟨u, v, huv, rfl⟩ := hA'mid hx
          refine ⟨⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩, ?_, edgeToMidEdge_mk huv⟩
          change edgeToMidEdge G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩ ∈ A'
          rwa [edgeToMidEdge_mk huv]
      have himgF : Subtype.val '' Fsub = F := by
        ext e
        exact ⟨fun ⟨⟨_, he'⟩, h, rfl⟩ ↦ ⟨he', h⟩, fun ⟨he, h⟩ ↦ ⟨⟨e, he⟩, h, rfl⟩⟩
      have h1 : F.ncard = Fsub.ncard := by
        rw [← himgF, Set.ncard_image_of_injective Fsub Subtype.val_injective]
      have h2 : A'.ncard = Fsub.ncard := by
        rw [← himgA', Set.ncard_image_of_injective Fsub hemb_inj]
      omega

/-! ### Bipartiteness and vertex degrees of `twoSubdivide G` -/

/-- `twoSubdivide G` is bipartite if and only if `G` is bipartite. -/
theorem twoSubdivide_isBipartite_iff {G : SimpleGraph V} :
    (twoSubdivide G).IsBipartite ↔ G.IsBipartite := by
  constructor
  · rintro ⟨C⟩
    refine ⟨Coloring.mk (fun u ↦ C (.orig u)) ?_⟩
    intro u v huv
    let su : TwoSubdivideVert G := .sub s(u, v) huv u (Sym2.mem_mk_left u v)
    let sv : TwoSubdivideVert G := .sub s(u, v) huv v (Sym2.mem_mk_right u v)
    have h1 : C (.orig u) ≠ C su :=
      C.valid (.orig_sub s(u, v) huv u (Sym2.mem_mk_left u v))
    have h2 : C su ≠ C sv :=
      C.valid (.sub_sub s(u, v) huv u v (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) huv.ne)
    have h3 : C sv ≠ C (.orig v) :=
      C.valid (.sub_orig s(u, v) huv v (Sym2.mem_mk_right u v))
    omega
  · rintro ⟨C⟩
    let color : TwoSubdivideVert G → Fin 2 := fun
      | .orig u => C u
      | .sub _ _ u _ => ⟨1 - (C u).val, by omega⟩
    refine ⟨Coloring.mk color ?_⟩
    intro x y hxy
    cases hxy with
    | orig_sub e he u hu =>
      dsimp only [color]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    | sub_orig e he u hu =>
      dsimp only [color]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    | sub_sub e he u v hu hv hne =>
      dsimp only [color]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        have hcab : C a ≠ C b := C.valid hab
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact (hne rfl).elim
        · intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          exact hcab (Fin.ext (by omega))
        · intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          exact hcab (Fin.ext (by omega))
        · exact (hne rfl).elim

/-- Equivalence between `G.neighborSet u` and `(twoSubdivide G).neighborSet (.orig u)`. -/
noncomputable def neighborSetOrigEquiv (G : SimpleGraph V) (u : V) :
    G.neighborSet u ≃ (twoSubdivide G).neighborSet (.orig u) := by
  classical
  exact
    { toFun := fun v ↦
        ⟨.sub s(u, v.val) v.property u (Sym2.mem_mk_left u v.val),
          .orig_sub s(u, v.val) v.property u (Sym2.mem_mk_left u v.val)⟩
      invFun := fun ⟨y, hy⟩ ↦ by
        cases y with
        | orig _ => exact absurd hy (by rintro ⟨⟩)
        | sub e he w hw =>
          refine ⟨Sym2.Mem.other hw, ?_⟩
          have heq : w = u := by cases hy; rfl
          subst heq
          have hmem : s(w, Sym2.Mem.other hw) = e := Sym2.other_spec hw
          have he' : s(w, Sym2.Mem.other hw) ∈ G.edgeSet := hmem.symm ▸ he
          exact he'
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hmem := Sym2.other_spec (Sym2.mem_mk_left u v)
        rcases Sym2.eq_iff.mp hmem with ⟨_, h⟩ | ⟨h₁, _⟩
        · exact h
        · exact (hv.ne h₁).elim
      right_inv := fun ⟨y, hy⟩ ↦ by
        cases hy with
        | orig_sub e he _ hu =>
          apply Subtype.ext
          dsimp only
          exact sub_congr_edge (Sym2.other_spec hu) _ he u (Sym2.mem_mk_left u _) hu }

/-- Cardinality of `(twoSubdivide G).neighborSet (.orig u)` equals `Nat.card (G.neighborSet u)`. -/
theorem natCard_neighborSet_twoSubdivide_orig (G : SimpleGraph V) (u : V) :
    Nat.card ((twoSubdivide G).neighborSet (.orig u)) = Nat.card (G.neighborSet u) :=
  Nat.card_congr (neighborSetOrigEquiv G u).symm

/-- Every subdivision vertex in `twoSubdivide G` has exactly `2` neighbors. -/
theorem natCard_neighborSet_twoSubdivide_sub (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) (u : V) (hu : u ∈ e) :
    Nat.card ((twoSubdivide G).neighborSet (.sub e he u hu)) = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · let f : Fin 2 ≃ (twoSubdivide G).neighborSet (.sub s(u, b) he u hu) :=
        { toFun := fun
            | 0 => ⟨.orig u, .sub_orig s(u, b) he u hu⟩
            | 1 => ⟨.sub s(u, b) he b (Sym2.mem_mk_right u b),
                .sub_sub s(u, b) he u b hu (Sym2.mem_mk_right u b) hab.ne⟩
          invFun := fun ⟨w, _⟩ ↦ match w with
            | .orig _ => 0
            | .sub _ _ _ _ => 1
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨w, hw⟩ ↦ by
            rcases (sub_neighbors_eq G hab w).mp hw with rfl | rfl <;> rfl }
      simpa using Nat.card_congr f.symm
    · have hsub : TwoSubdivideVert.sub (G := G) s(a, u) he u hu =
          .sub s(u, a) hab.symm u (Sym2.mem_mk_left u a) :=
        sub_congr_edge Sym2.eq_swap he hab.symm u hu (Sym2.mem_mk_left u a)
      rw [hsub]
      let hu' := Sym2.mem_mk_left u a
      let f : Fin 2 ≃ (twoSubdivide G).neighborSet (.sub s(u, a) hab.symm u hu') :=
        { toFun := fun
            | 0 => ⟨.orig u, .sub_orig s(u, a) hab.symm u hu'⟩
            | 1 => ⟨.sub s(u, a) hab.symm a (Sym2.mem_mk_right u a),
                .sub_sub s(u, a) hab.symm u a hu' (Sym2.mem_mk_right u a) hab.symm.ne⟩
          invFun := fun ⟨w, _⟩ ↦ match w with
            | .orig _ => 0
            | .sub _ _ _ _ => 1
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨w, hw⟩ ↦ by
            rcases (sub_neighbors_eq G hab.symm w).mp hw with rfl | rfl <;> rfl }
      simpa using Nat.card_congr f.symm

/-- For `k ≥ 2`, if every vertex of `G` has degree at most `k`, then every vertex of
`twoSubdivide G` has degree at most `k`. -/
theorem maxDegree_twoSubdivide_le_of_two_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype (TwoSubdivideVert G)] [DecidableRel (twoSubdivide G).Adj]
    {k : ℕ} (hk : 2 ≤ k) (hG : G.maxDegree ≤ k) :
    (twoSubdivide G).maxDegree ≤ k := by
  apply (twoSubdivide G).maxDegree_le_of_forall_degree_le
  intro x
  cases x with
  | orig u =>
    have hcard := natCard_neighborSet_twoSubdivide_orig G u
    simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hcard
    rw [hcard]
    exact (G.degree_le_maxDegree u).trans hG
  | sub e he u hu =>
    have hcard := natCard_neighborSet_twoSubdivide_sub G e he u hu
    simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hcard
    omega

/-- For `k ≥ 2`, if `G` has exact maximum degree `k`, then `twoSubdivide G` also has exact maximum
degree `k`. -/
theorem maxDegree_twoSubdivide_eq_of_two_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype (TwoSubdivideVert G)] [DecidableRel (twoSubdivide G).Adj]
    {k : ℕ} (hk : 2 ≤ k) (hG : G.maxDegree = k) :
    (twoSubdivide G).maxDegree = k := by
  apply le_antisymm (maxDegree_twoSubdivide_le_of_two_le G hk hG.le)
  have : Nonempty V := by
    cases isEmpty_or_nonempty V with
    | inl _ =>
      have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
      omega
    | inr h => exact h
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  have hcard := natCard_neighborSet_twoSubdivide_orig G u
  simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hcard
  calc k = G.maxDegree := hG.symm
    _ = G.degree u := hu
    _ = (twoSubdivide G).degree (.orig u) := hcard.symm
    _ ≤ (twoSubdivide G).maxDegree := (twoSubdivide G).degree_le_maxDegree _

/-! ### Private non-vacuity and sharpness sanity checks on `C₄` -/

private def c4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

private def c4Matching : c4Graph.Subgraph where
  verts := Set.univ
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  adj_sub := by
    rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [c4Graph, fromRel_adj]
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩

private example : IsForcingSet c4Graph c4Matching {s(0, 1)} ∧
    ¬ IsForcingSet c4Graph c4Matching ∅ := by
  have hpm : c4Matching.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp [c4Matching], fun j hj ↦ by fin_cases j <;> simp_all [c4Matching]⟩
    · exact ⟨0, by simp [c4Matching], fun j hj ↦ by fin_cases j <;> simp_all [c4Matching]⟩
    · exact ⟨3, by simp [c4Matching], fun j hj ↦ by fin_cases j <;> simp_all [c4Matching]⟩
    · exact ⟨2, by simp [c4Matching], fun j hj ↦ by fin_cases j <;> simp_all [c4Matching]⟩
  refine ⟨⟨hpm, ?_, fun M' hM' hsub ↦ ?_⟩, ?_⟩
  · intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    simp [c4Matching]
  · refine eq_of_isPerfectMatching_of_edgeSet_subset hpm hM' (fun e he ↦ ?_) |>.symm
    induction e using Sym2.ind with
    | _ i j =>
      have hij : c4Matching.Adj i j := Subgraph.mem_edgeSet.mp he
      have h01 : M'.Adj 0 1 := Subgraph.mem_edgeSet.mp (hsub (Set.mem_singleton _))
      obtain ⟨w2, hw2, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' 2
      have hw2G : c4Graph.Adj 2 w2 := M'.adj_sub hw2
      obtain ⟨_, huniq1⟩ := Subgraph.isPerfectMatching_iff.mp hM' 1
      have hw2_eq : w2 = 3 := by
        fin_cases w2
        · simp [c4Graph] at hw2G
        · have h20 := (huniq1.2 2 hw2.symm).trans (huniq1.2 0 h01.symm).symm
          omega
        · simp [c4Graph] at hw2G
        · rfl
      subst hw2_eq
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h01
      · exact M'.adj_symm h01
      · exact hw2
      · exact M'.adj_symm hw2
  · intro hemp
    let alt : c4Graph.Subgraph :=
      { verts := Set.univ
        Adj := fun i j ↦ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3)
        adj_sub := fun {i j} h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [c4Graph, fromRel_adj]
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun {i j} h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩ }
    have halt : alt.IsPerfectMatching := by
      rw [Subgraph.isPerfectMatching_iff]
      intro i
      fin_cases i
      · exact ⟨3, by simp [alt], fun j hj ↦ by fin_cases j <;> simp_all [alt]⟩
      · exact ⟨2, by simp [alt], fun j hj ↦ by fin_cases j <;> simp_all [alt]⟩
      · exact ⟨1, by simp [alt], fun j hj ↦ by fin_cases j <;> simp_all [alt]⟩
      · exact ⟨0, by simp [alt], fun j hj ↦ by fin_cases j <;> simp_all [alt]⟩
    have heq := hemp.eq_of_subset halt (Set.empty_subset _)
    have h01 : alt.Adj 0 1 := by rw [heq]; simp [c4Matching]
    simp [alt] at h01

end PaperLib.SimpleGraph
