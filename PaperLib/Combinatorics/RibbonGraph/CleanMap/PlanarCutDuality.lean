module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SimpleEmbedding
public import PaperLib.Combinatorics.RibbonGraph.CutCycleDuality
public import PaperLib.Combinatorics.TrianglePacking.Fractional
public import PaperLib.Probability.Combinatorics.ExtremalGraph.BipartiteDensity

import PaperLib.Combinatorics.GraphFactor.BridgelessCubic
import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Simple Planar Triangulations, Fractional Triangle Packing, and Bipartite Density

Built atop `PaperLib.Combinatorics.RibbonGraph.CutCycleDuality` and
`PaperLib.Combinatorics.GraphFactor.BridgelessCubic`, this module establishes the cut–packing
inequality on simple graphs, the facial `3`-clique dichotomy and dual bridgelessness of simple
triangulations, the exact fractional triangle packing number `|E| / 3`, the Petersen–planar-duality
`2 / 3`-cut theorem, and exact bipartite density `2 / 3` for simple planar triangulations.

## Main declarations

* `SimpleGraph.ncard_edgeSet_between_compl_add_fracTriPackingNum_le`.
* `PaperLib.RibbonGraph.IsSimple.card_edgeFinset_toSimpleGraph`,
  `PaperLib.RibbonGraph.IsSimple.ncard_edgeSet_toSimpleGraph`,
  `PaperLib.RibbonGraph.not_isBridge_dual_toSimpleGraph`.
* `PaperLib.RibbonGraph.faceClique`, `PaperLib.RibbonGraph.faceClique_def`,
  `PaperLib.RibbonGraph.mem_faceClique_iff`,
  `PaperLib.RibbonGraph.IsTriangulation.faceClique_mem_cliqueFinset`,
  `PaperLib.RibbonGraph.IsTriangulation.three_le_vertexCount`,
  `PaperLib.RibbonGraph.IsTriangulation.three_mul_faceCount_eq_two_mul_edgeCount`,
  `PaperLib.RibbonGraph.IsTriangulation.vertexCount_eq_three_or_four_le`,
  `PaperLib.RibbonGraph.IsTriangulation.eq_top_of_vertexCount_eq_three`,
  `PaperLib.RibbonGraph.IsTriangulation.dual_isSimple_of_four_le_vertexCount`,
  `PaperLib.RibbonGraph.IsTriangulation.faceClique_injective_of_four_le_vertexCount`,
  `PaperLib.RibbonGraph.IsTriangulation.isRegularOfDegree_three_dual_toSimpleGraph`.
* `PaperLib.RibbonGraph.IsPlanar.fracTriPackingNum_eq_edgeCount_div_three`,
  `PaperLib.RibbonGraph.IsPlanar.edgeCount_div_three_le_fracTriPackingNum`,
  `PaperLib.RibbonGraph.IsPlanar.exists_cut_three_mul_ncard_eq_two_mul_edgeCount`,
  `PaperLib.RibbonGraph.IsPlanar.exists_cut_ncard_eq_two_mul_edgeCount_div_three`,
  `PaperLib.RibbonGraph.IsPlanar.bipartiteDensity_toSimpleGraph`.
* `PaperLib.RibbonGraph.sphereTriangleMap`,
  `PaperLib.RibbonGraph.not_dual_isSimple_sphereTriangleMap`,
  `PaperLib.RibbonGraph.exists_nontrivial_planar_triangulation_witness`,
  `PaperLib.RibbonGraph.torusCompleteFive`,
  `PaperLib.RibbonGraph.cutSpace_lt_dual_cycleSpace_torusCompleteFive`.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Part 1: Cut–Fractional-Triangle-Packing Inequality on `SimpleGraph` -/

/-- **Cut–fractional-triangle-packing inequality**: in any finite simple graph `G`, for every
vertex subset `S : Set V`, the cut size `|E_G(S, V \ S)|` plus the unweighted fractional triangle
packing number `G.fracTriPackingNum (fun _ ↦ 1)` is at most `|E(G)|`. -/
theorem ncard_edgeSet_between_compl_add_fracTriPackingNum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    ((G.between S Sᶜ).edgeSet.ncard : ℝ) + G.fracTriPackingNum (fun _ ↦ 1) ≤
      (G.edgeSet.ncard : ℝ) := by
  classical
  let p : Sym2 V → Prop := (· ∈ (G.between S Sᶜ).edgeSet)
  let y : Sym2 V → ℝ := fun e ↦ if p e then 0 else 1
  have hy : G.IsFracTriCover y := by
    refine ⟨fun e _ ↦ by dsimp [y]; split_ifs <;> norm_num, fun T hT ↦ ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
    have hnot_all : ¬ (p s(a, b) ∧ p s(a, c) ∧ p s(b, c)) := by
      rintro ⟨h1, h2, h3⟩; dsimp [p] at h1 h2 h3
      rw [mem_edgeSet, between_adj, Set.mem_compl_iff] at h1 h2 h3
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> tauto
    obtain ⟨e₀, he₀, hnot₀⟩ : ∃ e ∈ G.edgeFinset.filter (· ∈ ({a, b, c} : Finset V).sym2), ¬ p e :=
      if h1 : p s(a, b) then
        if h2 : p s(a, c) then ⟨s(b, c), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hbc, by simp⟩,
          fun h3 ↦ hnot_all ⟨h1, h2, h3⟩⟩
        else ⟨s(a, c), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hac, by simp⟩, h2⟩
      else ⟨s(a, b), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab, by simp⟩, h1⟩
    simpa [y, hnot₀] using Finset.single_le_sum (f := y)
      (fun _ _ ↦ by dsimp [y]; split_ifs <;> norm_num) he₀
  have hle_wt := G.fracTriPackingNum_le_triCoverWeight (w := fun _ ↦ 1) (by simp) hy
  have hwt : G.triCoverWeight (fun _ ↦ 1) y + ((G.between S Sᶜ).edgeSet.ncard : ℝ) =
      (G.edgeSet.ncard : ℝ) := by
    let E_cut : Finset (Sym2 V) := G.edgeFinset.filter p
    have hset : (E_cut : Set (Sym2 V)) = (G.between S Sᶜ).edgeSet := by
      ext e; simp only [E_cut, Finset.coe_filter, mem_edgeFinset, p]
      exact ⟨(·.2), fun h ↦ ⟨edgeSet_mono G.between_le h, h⟩⟩
    have hcov_eq : G.triCoverWeight (fun _ ↦ 1) y =
        ((G.edgeFinset.filter (fun e ↦ ¬ p e)).card : ℝ) := by
      rw [triCoverWeight_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [y]; split_ifs <;> simp
    rw [hcov_eq, ← hset, Set.ncard_coe_finset, ← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast (add_comm _ _).trans (Finset.card_filter_add_card_filter_not p)
  linarith

end SimpleGraph

/-! ### Part 2: Edge Counts and Dual Bridgelessness via `CutCycleDuality` -/

namespace PaperLib.RibbonGraph
open TauCeti

universe u

section EdgeCountAndDualBridgeless

variable (M : RibbonGraph.{u})

/-- When `M.IsSimple`, `M.toSimpleGraph.edgeFinset.card` equals `M.edgeCount`. -/
theorem IsSimple.card_edgeFinset_toSimpleGraph {M : RibbonGraph.{u}} (hM : M.IsSimple) :
    M.toSimpleGraph.edgeFinset.card = M.edgeCount := by
  rw [← Fintype.card_coe, M.edgeCount_def]
  exact Fintype.card_congr
    ((M.edgeEquivEdgeSet hM).trans
      (Equiv.subtypeEquivRight fun _ ↦ M.toSimpleGraph.mem_edgeFinset.symm)).symm

/-- When `M.IsSimple`, `M.toSimpleGraph.edgeSet.ncard` equals `M.edgeCount`. -/
theorem IsSimple.ncard_edgeSet_toSimpleGraph {M : RibbonGraph.{u}} (hM : M.IsSimple) :
    M.toSimpleGraph.edgeSet.ncard = M.edgeCount := by
  rw [← M.toSimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hM.card_edgeFinset_toSimpleGraph]

/-- **Dual bridgelessness**: whenever both `M` and `M.dual` are simple ribbon graphs,
`M.dual.toSimpleGraph` has no bridge edges. -/
theorem not_isBridge_dual_toSimpleGraph (hM : M.IsSimple) (hMd : M.dual.IsSimple)
    {e : Sym2 M.dual.Vertex} (he : e ∈ M.dual.toSimpleGraph.edgeSet) :
    ¬ M.dual.toSimpleGraph.IsBridge e := by
  obtain ⟨e₀, he₀⟩ := (M.dual.edgeEquivEdgeSet hMd).surjective ⟨e, he⟩
  obtain ⟨d, rfl⟩ := M.dual.edgeOf_surjective e₀
  have he_eq : e = s(M.dual.vertexOf d, M.dual.vertexOf (M.dual.edgeRev d)) := by
    have h := congrArg Subtype.val he₀
    rw [M.dual.edgeEquivEdgeSet_edgeOf hMd d] at h
    exact h.symm
  rw [he_eq, SimpleGraph.isBridge_iff]
  intro hnot_reach
  apply hnot_reach
  let x : M.dual.Edge → ZMod 2 := M.vertexStar (M.vertexOf d)
  have hx_cyc : x ∈ M.dual.cycleSpace := M.vertexStar_mem_dual_cycleSpace (M.vertexOf d)
  have hbf : M.dual.IsBridgeFree (M.dual.edgeSupport x) :=
    M.dual.isBridgeFree_edgeSupport_of_mem_cycleSpace hx_cyc
  have hmem : M.dual.edgeOf d ∈ M.dual.edgeSupport x := by
    rw [M.dual.mem_edgeSupport]
    let d' : M.D := d
    change M.vertexStar (M.vertexOf d') (M.edgeOf d') = 1
    rw [M.vertexStar_edgeOf_of_isSimple hM (M.vertexOf d') d']
    simp only [M.incidentVertexEdge_vertexOf_edgeOf d', ↓reduceIte]
  have hreach := (M.dual.isBridgeFree_iff _).mp hbf (M.dual.edgeOf d) hmem d rfl
  rw [M.dual.edgeSubgraphReachable_iff] at hreach
  have hrel : Relation.ReflTransGen
      (M.dual.toSimpleGraph.deleteEdges
        {s(M.dual.vertexOf d, M.dual.vertexOf (M.dual.edgeRev d))}).Adj
      (M.dual.vertexOf d) (M.dual.vertexOf (M.dual.edgeRev d)) := by
    refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _ hreach
    obtain ⟨d', hd'_mem, rfl, rfl⟩ := (M.dual.edgeSubgraphAdj_iff _ a b).mp hab
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hMd.toSimpleGraph_adj_of_dart d', fun hmem_s ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hmem_s
    have heq_e : M.dual.edgeOf d' = M.dual.edgeOf d :=
      (M.dual.edgeEquivEdgeSet hMd).injective (Subtype.ext (by
        rw [M.dual.edgeEquivEdgeSet_edgeOf hMd d', M.dual.edgeEquivEdgeSet_edgeOf hMd d]
        exact hmem_s))
    exact (Finset.mem_erase.mp hd'_mem).1 heq_e
  suffices h : ∀ v, Relation.ReflTransGen
      (M.dual.toSimpleGraph.deleteEdges
        {s(M.dual.vertexOf d, M.dual.vertexOf (M.dual.edgeRev d))}).Adj
      (M.dual.vertexOf d) v →
      (M.dual.toSimpleGraph.deleteEdges
        {s(M.dual.vertexOf d, M.dual.vertexOf (M.dual.edgeRev d))}).Reachable
      (M.dual.vertexOf d) v from h _ hrel
  intro v hv
  induction hv with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hstep ih => exact ih.trans hstep.reachable

private theorem vertexOf_facePerm (d : M.D) :
    M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
  simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm

end EdgeCountAndDualBridgeless

/-! ### Part 3: Simple Planar Triangulations, Petersen `1`-Factors, and `bipartiteDensity` -/

section SimpleTriangulations

variable (M : RibbonGraph.{u})

/-- The vertex set of a face `f : M.Face`, given by the image under `M.vertexOf` of its boundary
darts. -/
def faceClique (f : M.Face) : Finset M.Vertex :=
  (Finset.univ.filter fun d : M.D ↦ M.faceOf d = f).image M.vertexOf

/-- Definitional unfolding of `RibbonGraph.faceClique`. -/
theorem faceClique_def (f : M.Face) :
    M.faceClique f = (Finset.univ.filter fun d : M.D ↦ M.faceOf d = f).image M.vertexOf := (rfl)

@[simp, grind =]
theorem mem_faceClique_iff {f : M.Face} {v : M.Vertex} :
    v ∈ M.faceClique f ↔ ∃ d : M.D, M.faceOf d = f ∧ M.vertexOf d = v := by
  rw [M.faceClique_def, Finset.mem_image]; simp

private theorem dart_eq_or_edgeRev_of_sym2_eq {M : RibbonGraph.{u}} (hM : M.IsSimple) {x y : M.D}
    (hs : s(M.vertexOf x, M.vertexOf (M.edgeRev x)) =
      s(M.vertexOf y, M.vertexOf (M.edgeRev y))) :
    x = y ∨ x = M.edgeRev y :=
  M.edgeOf_eq_edgeOf_iff.mp ((M.edgeEquivEdgeSet hM).injective (Subtype.ext (by
    rw [M.edgeEquivEdgeSet_edgeOf hM x, M.edgeEquivEdgeSet_edgeOf hM y]; exact hs)))

private theorem degree_three_face_darts {M : RibbonGraph.{u}} {f : M.Face}
    (hf : M.faceDegree f = 3) {d : M.D} (hdf : M.faceOf d = f) :
    M.facePerm (M.facePerm (M.facePerm d)) = d ∧
      Finset.univ.filter (fun x : M.D ↦ M.faceOf x = f) =
        {d, M.facePerm d, M.facePerm (M.facePerm d)} ∧
      M.faceClique f =
        {M.vertexOf d, M.vertexOf (M.facePerm d), M.vertexOf (M.facePerm (M.facePerm d))} ∧
      M.vertexOf (M.edgeRev d) = M.vertexOf (M.facePerm d) ∧
      M.vertexOf (M.edgeRev (M.facePerm d)) = M.vertexOf (M.facePerm (M.facePerm d)) ∧
      M.vertexOf (M.edgeRev (M.facePerm (M.facePerm d))) = M.vertexOf d := by
  have hper : Function.minimalPeriod M.facePerm d = 3 := by
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, hdf, hf]
  have hstep3 : M.facePerm (M.facePerm (M.facePerm d)) = d := by
    change M.facePerm^[3] d = d; rw [← hper]; exact Function.iterate_minimalPeriod
  have hd01 : d ≠ M.facePerm d := fun h ↦ by
    have h1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h.symm; omega
  have hd02 : d ≠ M.facePerm (M.facePerm d) := fun h ↦ by
    have hdvd : Function.minimalPeriod M.facePerm d ∣ 2 :=
      Function.IsPeriodicPt.minimalPeriod_dvd (n := 2) h.symm
    rw [hper] at hdvd; omega
  have hd12 : M.facePerm d ≠ M.facePerm (M.facePerm d) := fun h ↦ hd01 (M.facePerm.injective h)
  have hsub : ({d, M.facePerm d, M.facePerm (M.facePerm d)} : Finset M.D) ⊆
      Finset.univ.filter (fun x : M.D ↦ M.faceOf x = f) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.faceOf_facePerm d).trans hdf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (M.faceOf_facePerm _).trans ((M.faceOf_facePerm d).trans hdf)⟩
  have hcard3 : ({d, M.facePerm d, M.facePerm (M.facePerm d)} : Finset M.D).card = 3 :=
    Finset.card_eq_three.mpr ⟨d, M.facePerm d, M.facePerm (M.facePerm d), hd01, hd02, hd12, rfl⟩
  have hfib : Finset.univ.filter (fun x : M.D ↦ M.faceOf x = f) =
      {d, M.facePerm d, M.facePerm (M.facePerm d)} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [← M.faceDegree_def, hf, hcard3])).symm
  refine ⟨hstep3, hfib, by rw [M.faceClique_def, hfib]; simp, (M.vertexOf_facePerm d).symm,
    (M.vertexOf_facePerm _).symm, ?_⟩
  rw [← M.vertexOf_facePerm (M.facePerm (M.facePerm d)), hstep3]

/-- In a simple triangulation `M`, the vertex set `M.faceClique f` of every face `f : M.Face` is a
`3`-clique of `M.toSimpleGraph`. -/
theorem IsTriangulation.faceClique_mem_cliqueFinset {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hM : M.IsSimple) (f : M.Face) :
    M.faceClique f ∈ M.toSimpleGraph.cliqueFinset 3 := by
  obtain ⟨d, hdf⟩ := M.faceOf_surjective f
  obtain ⟨_, _, hclq, hv01, hv12, hv20⟩ :=
    degree_three_face_darts (M.isTriangulation_iff.mp htri f) hdf
  rw [hclq, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
  exact ⟨M.vertexOf d, M.vertexOf (M.facePerm d), M.vertexOf (M.facePerm (M.facePerm d)),
    hv01 ▸ hM.toSimpleGraph_adj_of_dart d,
    (hv20 ▸ hM.toSimpleGraph_adj_of_dart (M.facePerm (M.facePerm d))).symm,
    hv12 ▸ hM.toSimpleGraph_adj_of_dart (M.facePerm d), rfl⟩

private theorem faceOf_edgeRev_ne_of_isTriangulation {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hM : M.IsSimple) (d : M.D) :
    M.faceOf (M.edgeRev d) ≠ M.faceOf d := by
  obtain ⟨_, hfib, _, hv01, hv12, hv20⟩ :=
    degree_three_face_darts (M.isTriangulation_iff.mp htri (M.faceOf d)) rfl
  have hadj12 := hv12 ▸ hM.toSimpleGraph_adj_of_dart (M.facePerm d)
  have hadj20 := hv20 ▸ hM.toSimpleGraph_adj_of_dart (M.facePerm (M.facePerm d))
  intro hsame
  have hmem : M.edgeRev d ∈ ({d, M.facePerm d, M.facePerm (M.facePerm d)} : Finset M.D) :=
    hfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with heq | heq | heq
  · exact M.edgeRev_ne d heq
  · have hv := congrArg (fun x ↦ M.vertexOf (M.edgeRev x)) heq
    rw [M.edgeRev_apply_apply, hv12] at hv; exact hadj20.ne hv.symm
  · have hv := congrArg M.vertexOf heq
    rw [hv01] at hv; exact hadj12.ne hv

private theorem dart_sym2_mem_faceClique_iff {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hM : M.IsSimple) (x : M.D) (f : M.Face) :
    s(M.vertexOf x, M.vertexOf (M.edgeRev x)) ∈ (M.faceClique f).sym2 ↔
      M.faceOf x = f ∨ M.faceOf (M.edgeRev x) = f := by
  obtain ⟨hloop, _⟩ := M.isSimple_iff.mp hM
  obtain ⟨d, hdf⟩ := M.faceOf_surjective f
  obtain ⟨_, _, hclq, hv01, hv12, hv20⟩ :=
    degree_three_face_darts (M.isTriangulation_iff.mp htri f) hdf
  set d₁ := M.facePerm d; set d₂ := M.facePerm d₁
  have hdf₁ : M.faceOf d₁ = f := (M.faceOf_facePerm d).trans hdf
  have hdf₂ : M.faceOf d₂ = f := (M.faceOf_facePerm d₁).trans hdf₁
  have hcheck (y : M.D) (hy : M.faceOf y = f)
      (heq : s(M.vertexOf x, M.vertexOf (M.edgeRev x)) =
        s(M.vertexOf y, M.vertexOf (M.edgeRev y))) :
      M.faceOf x = f ∨ M.faceOf (M.edgeRev x) = f :=
    (dart_eq_or_edgeRev_of_sym2_eq hM heq).elim (fun h ↦ Or.inl (h ▸ hy))
      (fun h ↦ Or.inr (by rw [h, M.edgeRev_apply_apply]; exact hy))
  constructor
  · intro hmem
    rw [hclq, Finset.mk_mem_sym2_iff] at hmem
    obtain ⟨hu, hv⟩ := hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · exact absurd (hu.trans hv.symm) (hloop x)
    · exact hcheck d hdf (by rw [hu, hv, hv01])
    · exact hcheck d₂ hdf₂ (by rw [hu, hv, hv20, Sym2.eq_swap])
    · exact hcheck d hdf (by rw [hu, hv, hv01, Sym2.eq_swap])
    · exact absurd (hu.trans hv.symm) (hloop x)
    · exact hcheck d₁ hdf₁ (by rw [hu, hv, hv12])
    · exact hcheck d₂ hdf₂ (by rw [hu, hv, hv20])
    · exact hcheck d₁ hdf₁ (by rw [hu, hv, hv12, Sym2.eq_swap])
    · exact absurd (hu.trans hv.symm) (hloop x)
  · have hdir (y : M.D) (hy : M.faceOf y = f) :
        s(M.vertexOf y, M.vertexOf (M.edgeRev y)) ∈ (M.faceClique f).sym2 :=
      Finset.mk_mem_sym2_iff.mpr ⟨M.mem_faceClique_iff.mpr ⟨y, hy, rfl⟩,
        M.mem_faceClique_iff.mpr ⟨M.facePerm y, (M.faceOf_facePerm y).trans hy,
          M.vertexOf_facePerm y⟩⟩
    rintro (hx | hrev)
    · exact hdir x hx
    · simpa [M.edgeRev_apply_apply, Sym2.eq_swap] using hdir (M.edgeRev x) hrev

private theorem vertexCount_eq_three_of_faceClique_eq {M : RibbonGraph.{u}}
    (hconn : M.IsConnected) (hM : M.IsSimple) (htri : M.IsTriangulation)
    {f₁ f₂ : M.Face} (hne : f₁ ≠ f₂) (hclq : M.faceClique f₁ = M.faceClique f₂) :
    M.vertexCount = 3 := by
  let S : Set M.D := {x : M.D | M.faceOf x = f₁ ∨ M.faceOf x = f₂}
  have hrev_S : ∀ x ∈ S, M.edgeRev x ∈ S := by
    rintro x (hx₁ | hx₂)
    · rcases (dart_sym2_mem_faceClique_iff htri hM x f₂).mp
          (hclq ▸ (dart_sym2_mem_faceClique_iff htri hM x f₁).mpr (Or.inl hx₁)) with hx₂ | hrx₂
      · exact absurd (hx₁.symm.trans hx₂) hne
      · exact Or.inr hrx₂
    · rcases (dart_sym2_mem_faceClique_iff htri hM x f₁).mp
          (hclq.symm ▸ (dart_sym2_mem_faceClique_iff htri hM x f₂).mpr (Or.inl hx₂)) with hx₁ | hrx₁
      · exact absurd (hx₁.symm.trans hx₂) hne
      · exact Or.inl hrx₁
  have hfp_S : ∀ x ∈ S, M.facePerm x ∈ S := fun x hx ↦ by
    simpa only [S, Set.mem_ofPred_eq, M.faceOf_facePerm] using hx
  have hfpinv_S : ∀ x ∈ S, M.facePerm⁻¹ x ∈ S := fun x hx ↦ by
    have hstep : M.faceOf (M.facePerm⁻¹ x) = M.faceOf x := by
      simpa using (M.faceOf_facePerm (M.facePerm⁻¹ x)).symm
    simpa only [S, Set.mem_ofPred_eq, hstep] using hx
  have hrot_eq (x : M.D) : M.rot x = M.edgeRev (M.facePerm⁻¹ x) := by
    have h : M.facePerm⁻¹ = M.edgeRev * M.rot := by rw [M.facePerm_def, inv_inv]
    rw [h, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
  have hrot_inv_eq (x : M.D) : M.rot⁻¹ x = M.facePerm (M.edgeRev x) := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
  have hall_S (x : M.D) : x ∈ S := by
    obtain ⟨d₀, hd₀⟩ := M.faceOf_surjective f₁
    obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₀ x
    have hmem : (g : Equiv.Perm M.D) ∈ Subgroup.closure {M.rot, M.edgeRev} :=
      M.monodromyGroup_def ▸ g.property
    have hclosed : (∀ y ∈ S, (g : Equiv.Perm M.D) y ∈ S) ∧
        (∀ y ∈ S, (g : Equiv.Perm M.D)⁻¹ y ∈ S) := by
      refine Subgroup.closure_induction (fun τ hτ ↦ ?_) ⟨fun _ h ↦ h, fun _ h ↦ h⟩
        (fun _ _ _ _ h₁ h₂ ↦ ⟨fun y hy ↦ h₁.1 _ (h₂.1 y hy), fun y hy ↦ by
          rw [mul_inv_rev, Equiv.Perm.mul_apply]; exact h₂.2 _ (h₁.2 y hy)⟩)
        (fun _ _ h ↦ ⟨h.2, fun y hy ↦ by rw [inv_inv]; exact h.1 y hy⟩) hmem
      rcases Set.mem_insert_iff.mp hτ with rfl | hr
      · exact ⟨fun y hy ↦ by rw [hrot_eq]; exact hrev_S _ (hfpinv_S y hy),
          fun y hy ↦ by rw [hrot_inv_eq]; exact hfp_S _ (hrev_S y hy)⟩
      · rw [Set.mem_singleton_iff.mp hr]
        exact ⟨hrev_S, fun y hy ↦ by rw [M.edgeRev_inv]; exact hrev_S y hy⟩
    have hg' : (g : Equiv.Perm M.D) d₀ = x := hg
    exact hg' ▸ hclosed.1 d₀ (Or.inl hd₀)
  have huniv : M.faceClique f₁ = Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
    exact (hall_S x).elim (fun hx₁ ↦ M.mem_faceClique_iff.mpr ⟨x, hx₁, rfl⟩)
      fun hx₂ ↦ hclq ▸ M.mem_faceClique_iff.mpr ⟨x, hx₂, rfl⟩
  rw [M.vertexCount_def, ← Finset.card_univ, ← huniv,
    (SimpleGraph.mem_cliqueFinset_iff.mp (htri.faceClique_mem_cliqueFinset hM f₁)).card_eq]

/-- Every connected simple triangulation has at least `3` vertices. -/
theorem IsTriangulation.three_le_vertexCount {M : RibbonGraph.{u}} (htri : M.IsTriangulation)
    (hconn : M.IsConnected) (hM : M.IsSimple) :
    3 ≤ M.vertexCount := by
  obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp hconn
  rw [M.vertexCount_def,
    ← (SimpleGraph.mem_cliqueFinset_iff.mp (htri.faceClique_mem_cliqueFinset hM
        (M.faceOf d₀))).card_eq]
  exact Finset.card_le_univ _

/-- In any triangulation `M`, `3 * M.faceCount = 2 * M.edgeCount`. -/
theorem IsTriangulation.three_mul_faceCount_eq_two_mul_edgeCount {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) :
    3 * M.faceCount = 2 * M.edgeCount :=
  ((M.isRegularFaceMap_iff 3).mpr
    (M.isTriangulation_iff.mp htri)).mul_faceCount_eq_two_mul_edgeCount

/-- Every connected simple triangulation satisfies either `M.vertexCount = 3` or
`4 ≤ M.vertexCount`. -/
theorem IsTriangulation.vertexCount_eq_three_or_four_le {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hconn : M.IsConnected) (hM : M.IsSimple) :
    M.vertexCount = 3 ∨ 4 ≤ M.vertexCount := by
  have h3 := htri.three_le_vertexCount hconn hM; omega

/-- If a connected simple triangulation `M` has `M.vertexCount = 3`, then `M.edgeCount = 3`,
`M.faceCount = 2`, and `M.toSimpleGraph = ⊤`. -/
theorem IsTriangulation.eq_top_of_vertexCount_eq_three {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hconn : M.IsConnected) (hM : M.IsSimple)
    (hv : M.vertexCount = 3) :
    M.edgeCount = 3 ∧ M.faceCount = 2 ∧ M.toSimpleGraph = ⊤ := by
  obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp hconn
  have hclq := SimpleGraph.mem_cliqueFinset_iff.mp
    (htri.faceClique_mem_cliqueFinset hM (M.faceOf d₀))
  have huniv : M.faceClique (M.faceOf d₀) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hclq.card_eq, ← M.vertexCount_def, hv])
  have htop : M.toSimpleGraph = ⊤ := by
    ext u v; simp only [SimpleGraph.top_adj]
    refine ⟨SimpleGraph.Adj.ne, fun hne ↦ hclq.isClique ?_ ?_ hne⟩ <;>
      · rw [huniv]; exact Finset.mem_univ _
  have he : M.edgeCount = 3 := by
    have hsum := M.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have hdeg2 (v : M.Vertex) : M.toSimpleGraph.degree v = 2 := by
      have hnb : M.toSimpleGraph.neighborFinset v = Finset.univ.erase v := by
        ext w; simp [SimpleGraph.mem_neighborFinset, htop, eq_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, ← M.vertexCount_def, hv]
    rw [hM.card_edgeFinset_toSimpleGraph, Finset.sum_congr rfl fun v _ ↦ hdeg2 v, Finset.sum_const,
      Finset.card_univ, ← M.vertexCount_def, hv, smul_eq_mul] at hsum
    omega
  have h3f := htri.three_mul_faceCount_eq_two_mul_edgeCount
  exact ⟨he, by omega, htop⟩

/-- **Dual simplicity of simple triangulations with `4 ≤ V`**: if `M` is a connected simple
triangulation with `4 ≤ M.vertexCount`, then `M.dual.IsSimple` holds. -/
theorem IsTriangulation.dual_isSimple_of_four_le_vertexCount {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hconn : M.IsConnected) (hM : M.IsSimple)
    (hv4 : 4 ≤ M.vertexCount) :
    M.dual.IsSimple := by
  obtain ⟨hloop, _⟩ := M.isSimple_iff.mp hM
  rw [M.dual.isSimple_iff]
  refine ⟨fun (d : M.D) hd ↦ faceOf_edgeRev_ne_of_isTriangulation htri hM d hd.symm,
    fun (d₁ : M.D) (d₂ : M.D) hsrc htgt ↦ ?_⟩
  by_contra hne_d
  set f₁ : M.Face := M.faceOf d₁; set f₂ : M.Face := M.faceOf (M.edgeRev d₁)
  have hf_ne : f₁ ≠ f₂ := (faceOf_edgeRev_ne_of_isTriangulation htri hM d₁).symm
  have hdf₂_src : M.faceOf d₂ = f₁ := hsrc.symm
  have hdf₂_tgt : M.faceOf (M.edgeRev d₂) = f₂ := htgt.symm
  set a := M.vertexOf d₁; set b := M.vertexOf (M.edgeRev d₁)
  set c := M.vertexOf d₂; set w := M.vertexOf (M.edgeRev d₂)
  have he_ne : s(a, b) ≠ s(c, w) := fun hs ↦
    (dart_eq_or_edgeRev_of_sym2_eq hM hs).elim hne_d fun hr ↦
      hf_ne (by change M.faceOf d₁ = f₂; rw [hr, hdf₂_tgt])
  obtain ⟨ha1, hb1⟩ := Finset.mk_mem_sym2_iff.mp
    ((dart_sym2_mem_faceClique_iff htri hM d₁ f₁).mpr (Or.inl rfl))
  obtain ⟨ha2, hb2⟩ := Finset.mk_mem_sym2_iff.mp
    ((dart_sym2_mem_faceClique_iff htri hM d₁ f₂).mpr (Or.inr rfl))
  obtain ⟨hc1, hw1⟩ := Finset.mk_mem_sym2_iff.mp
    ((dart_sym2_mem_faceClique_iff htri hM d₂ f₁).mpr (Or.inl hdf₂_src))
  obtain ⟨hc2, hw2⟩ := Finset.mk_mem_sym2_iff.mp
    ((dart_sym2_mem_faceClique_iff htri hM d₂ f₂).mpr (Or.inr hdf₂_tgt))
  have hex_z : ∃ z : M.Vertex, z ∉ ({a, b} : Finset M.Vertex) ∧
      z ∈ M.faceClique f₁ ∧ z ∈ M.faceClique f₂ := by
    by_cases hcz : c ∈ ({a, b} : Finset M.Vertex)
    · refine ⟨w, fun hwz ↦ he_ne ?_, hw1, hw2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcz hwz
      rcases hcz with hc_eq | hc_eq <;> rcases hwz with hw_eq | hw_eq
      · exact absurd (hc_eq.trans hw_eq.symm) (hloop d₂)
      · rw [hc_eq, hw_eq]
      · rw [hc_eq, hw_eq, Sym2.eq_swap]
      · exact absurd (hc_eq.trans hw_eq.symm) (hloop d₂)
    · exact ⟨c, hcz, hc1, hc2⟩
  obtain ⟨z, hz_not, hz1, hz2⟩ := hex_z
  have hcard_abz : ({a, b, z} : Finset M.Vertex).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, z, hloop d₁,
      fun h ↦ hz_not (by simp [h]), fun h ↦ hz_not (by simp [h]), rfl⟩
  have heq1 := Finset.eq_of_subset_of_card_le
    (s := ({a, b, z} : Finset M.Vertex)) (t := M.faceClique f₁)
    (fun v hv ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                   rcases hv with rfl | rfl | rfl <;> assumption)
    (by rw [(SimpleGraph.mem_cliqueFinset_iff.mp (htri.faceClique_mem_cliqueFinset hM f₁)).card_eq,
            hcard_abz])
  have heq2 := Finset.eq_of_subset_of_card_le
    (s := ({a, b, z} : Finset M.Vertex)) (t := M.faceClique f₂)
    (fun v hv ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                   rcases hv with rfl | rfl | rfl <;> assumption)
    (by rw [(SimpleGraph.mem_cliqueFinset_iff.mp (htri.faceClique_mem_cliqueFinset hM f₂)).card_eq,
            hcard_abz])
  have hv3 := vertexCount_eq_three_of_faceClique_eq hconn hM htri hf_ne (heq1.symm.trans heq2)
  omega

/-- On a connected simple triangulation `M` with `4 ≤ M.vertexCount`, `M.faceClique` is injective
on `M.Face`. -/
theorem IsTriangulation.faceClique_injective_of_four_le_vertexCount {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hconn : M.IsConnected) (hM : M.IsSimple)
    (hv4 : 4 ≤ M.vertexCount) :
    Function.Injective M.faceClique := by
  intro f₁ f₂ heq; by_contra hne
  have hv3 := vertexCount_eq_three_of_faceClique_eq hconn hM htri hne heq; omega

/-- On a connected simple triangulation `M` with `4 ≤ M.vertexCount`, the dual `1`-skeleton
`M.dual.toSimpleGraph` is `3`-regular and bridgeless. -/
theorem IsTriangulation.isRegularOfDegree_three_dual_toSimpleGraph {M : RibbonGraph.{u}}
    (htri : M.IsTriangulation) (hconn : M.IsConnected) (hM : M.IsSimple)
    (hv4 : 4 ≤ M.vertexCount) :
    M.dual.toSimpleGraph.IsRegularOfDegree 3 ∧
      ∀ e ∈ M.dual.toSimpleGraph.edgeSet, ¬ M.dual.toSimpleGraph.IsBridge e := by
  have hMd := htri.dual_isSimple_of_four_le_vertexCount hconn hM hv4
  refine ⟨fun q ↦ ?_, fun _ he ↦ M.not_isBridge_dual_toSimpleGraph hM hMd he⟩
  rw [hMd.degree_toSimpleGraph q, M.dual_vertexDegree q]
  exact M.isTriangulation_iff.mp htri (M.dualVertexEquivFace q)

private theorem fracTriPackingNum_eq_edgeCount_div_three_of_connected {M : RibbonGraph.{u}}
    (hconn : M.IsConnected) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    M.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1) = (M.edgeCount : ℝ) / 3 := by
  classical
  have hub : M.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1) ≤ (M.edgeCount : ℝ) / 3 := by
    refine M.toSimpleGraph.fracTriPackingNum_le_of_forall (by simp) fun x hx ↦ ?_
    have h3 := hx.three_mul_triPackingTotal_le_totalEdgeWeight
    rw [SimpleGraph.totalEdgeWeight_one, hM.card_edgeFinset_toSimpleGraph] at h3; linarith
  refine le_antisymm hub ?_
  rcases htri.vertexCount_eq_three_or_four_le hconn hM with hv3 | hv4
  · obtain ⟨he3, _, htop⟩ := htri.eq_top_of_vertexCount_eq_three hconn hM hv3
    let x : Finset M.Vertex → ℝ := fun T ↦ if T = Finset.univ then 1 else 0
    have huniv_clq : (Finset.univ : Finset M.Vertex) ∈ M.toSimpleGraph.cliqueFinset 3 := by
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
        Finset.card_univ, ← M.vertexCount_def, hv3, htop]
      exact ⟨fun _ _ _ _ h ↦ h, rfl⟩
    have hx : M.toSimpleGraph.IsFracTriPacking (fun _ ↦ 1) x := by
      refine ⟨fun T _ ↦ by dsimp [x]; split_ifs <;> norm_num, fun e _ ↦ ?_⟩
      have hsub : (M.toSimpleGraph.cliqueFinset 3).filter (fun T ↦ e ∈ T.sym2) ⊆
          {Finset.univ} := fun T hT ↦
        Finset.mem_singleton.mpr (Finset.eq_univ_of_card T (by
          rw [(SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hT).1).card_eq,
            ← M.vertexCount_def, hv3]))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
        dsimp [x]; split_ifs <;> norm_num).trans_eq (by simp [x])
    have htot : M.toSimpleGraph.triPackingTotal x = 1 := by
      rw [SimpleGraph.triPackingTotal_def,
        Finset.sum_eq_single Finset.univ (fun _ _ h ↦ by simp [x, h]) fun h ↦ absurd huniv_clq h]
      simp [x]
    have hle := M.toSimpleGraph.triPackingTotal_le_fracTriPackingNum hx
    rw [htot] at hle; rw [he3]; norm_num; exact hle
  · have hinj := htri.faceClique_injective_of_four_le_vertexCount hconn hM hv4
    let F_clq : Finset (Finset M.Vertex) := Finset.univ.image M.faceClique
    let x : Finset M.Vertex → ℝ := fun T ↦ if T ∈ F_clq then (1 / 2 : ℝ) else 0
    have hF_sub : F_clq ⊆ M.toSimpleGraph.cliqueFinset 3 := fun T hT ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hT; exact htri.faceClique_mem_cliqueFinset hM f
    have hx : M.toSimpleGraph.IsFracTriPacking (fun _ ↦ 1) x := by
      refine ⟨fun T _ ↦ by dsimp [x]; split_ifs <;> norm_num, fun e he ↦ ?_⟩
      obtain ⟨e₀, he₀⟩ :=
        (M.edgeEquivEdgeSet hM).surjective ⟨e, M.toSimpleGraph.mem_edgeFinset.mp he⟩
      obtain ⟨d, rfl⟩ := M.edgeOf_surjective e₀
      have he_eq : e = s(M.vertexOf d, M.vertexOf (M.edgeRev d)) := by
        have h := congrArg Subtype.val he₀
        rw [M.edgeEquivEdgeSet_edgeOf hM d] at h; exact h.symm
      subst he_eq
      let twoF : Finset (Finset M.Vertex) :=
        ({M.faceOf d, M.faceOf (M.edgeRev d)} : Finset M.Face).image M.faceClique
      have hsum_eq :
          (∑ T ∈ M.toSimpleGraph.cliqueFinset 3 with
            s(M.vertexOf d, M.vertexOf (M.edgeRev d)) ∈ T.sym2, x T) =
          ∑ _T ∈ twoF, (1 / 2 : ℝ) := by
        rw [← Finset.sum_filter (p := (· ∈ F_clq)) (f := fun _ ↦ (1 / 2 : ℝ))]
        congr 1; ext T
        simp only [Finset.mem_filter, twoF, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨⟨_, heT⟩, hTF⟩ ↦ ?_, ?_⟩
        · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hTF
          exact ((dart_sym2_mem_faceClique_iff htri hM d f).mp heT).elim
            (fun hdf ↦ ⟨f, Or.inl hdf.symm, rfl⟩) fun hdrf ↦ ⟨f, Or.inr hdrf.symm, rfl⟩
        · rintro ⟨f, rfl | rfl, rfl⟩
          · exact ⟨⟨htri.faceClique_mem_cliqueFinset hM _,
              (dart_sym2_mem_faceClique_iff htri hM d _).mpr (Or.inl rfl)⟩,
              Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
          · exact ⟨⟨htri.faceClique_mem_cliqueFinset hM _,
              (dart_sym2_mem_faceClique_iff htri hM d _).mpr (Or.inr rfl)⟩,
              Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      rw [hsum_eq, Finset.sum_const, Finset.card_image_of_injective _ hinj,
        Finset.card_pair (faceOf_edgeRev_ne_of_isTriangulation htri hM d).symm]; norm_num
    have htot : M.toSimpleGraph.triPackingTotal x = (M.edgeCount : ℝ) / 3 := by
      rw [SimpleGraph.triPackingTotal_def,
        ← Finset.sum_filter (p := (· ∈ F_clq)) (f := fun _ ↦ (1 / 2 : ℝ)),
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF_sub,
        Finset.sum_const, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, ← M.faceCount_def, nsmul_eq_mul]
      have h3f : 3 * (M.faceCount : ℝ) = 2 * (M.edgeCount : ℝ) := by
        exact_mod_cast htri.three_mul_faceCount_eq_two_mul_edgeCount
      linarith
    rw [← htot]; exact M.toSimpleGraph.triPackingTotal_le_fracTriPackingNum hx

/-- **Exact fractional triangle packing number of a simple planar triangulation**:
`M.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1) = (M.edgeCount : ℝ) / 3`. -/
theorem IsPlanar.fracTriPackingNum_eq_edgeCount_div_three {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    M.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1) = (M.edgeCount : ℝ) / 3 :=
  fracTriPackingNum_eq_edgeCount_div_three_of_connected (M.isPlanar_iff.mp hplan).1 hM htri

/-- **Fractional triangle packing lower bound on a simple planar triangulation**:
`(M.edgeCount : ℝ) / 3 ≤ M.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1)`. -/
theorem IsPlanar.edgeCount_div_three_le_fracTriPackingNum {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    (M.edgeCount : ℝ) / 3 ≤ M.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1) :=
  (hplan.fracTriPackingNum_eq_edgeCount_div_three hM htri).symm.le

/-- **Petersen–planar-duality `2 / 3`-cut theorem (`ℕ` form)**: every simple planar triangulation
`M` admits a vertex cut `S : Set M.Vertex` with
`3 * (M.toSimpleGraph.between S Sᶜ).edgeSet.ncard = 2 * M.edgeCount`. -/
theorem IsPlanar.exists_cut_three_mul_ncard_eq_two_mul_edgeCount {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    ∃ S : Set M.Vertex, 3 * (M.toSimpleGraph.between S Sᶜ).edgeSet.ncard = 2 * M.edgeCount := by
  classical
  have hconn : M.IsConnected := (M.isPlanar_iff.mp hplan).1
  obtain ⟨hD, _⟩ := M.isConnected_iff.mp hconn
  rcases htri.vertexCount_eq_three_or_four_le hconn hM with hv3 | hv4
  · obtain ⟨he3, _, htop⟩ := htri.eq_top_of_vertexCount_eq_three hconn hM hv3
    obtain ⟨v₀⟩ := ((M.isConnected_iff_toSimpleGraph_connected hD).mp hconn).nonempty
    refine ⟨({v₀} : Set M.Vertex), ?_⟩
    let E₀ : Finset (Sym2 M.Vertex) := (Finset.univ.erase v₀).image (fun u ↦ s(v₀, u))
    have hset : (E₀ : Set (Sym2 M.Vertex)) =
        (M.toSimpleGraph.between ({v₀} : Set M.Vertex) ({v₀} : Set M.Vertex)ᶜ).edgeSet := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [E₀, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_univ, and_true, SimpleGraph.mem_edgeSet, SimpleGraph.between_adj, htop,
        SimpleGraph.top_adj, Set.mem_singleton_iff, Set.mem_compl_iff]
      refine ⟨fun ⟨u, huv₀, heq⟩ ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨huv₀.symm, Or.inl ⟨rfl, huv₀⟩⟩
        · exact ⟨huv₀, Or.inr ⟨huv₀, rfl⟩⟩
      · rcases h with ⟨rfl, hbv₀⟩ | ⟨hav₀, rfl⟩
        · exact ⟨b, hbv₀, rfl⟩
        · exact ⟨a, hav₀, Sym2.eq_swap⟩
    have hinj : Set.InjOn (fun u : M.Vertex ↦ s(v₀, u)) (Finset.univ.erase v₀) := fun _ _ _ _ hs ↦
      (Sym2.eq_iff.mp hs).elim (·.2) fun ⟨h₁, h₂⟩ ↦ h₂.trans h₁
    rw [← hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, ← M.vertexCount_def, hv3,
      he3]
  · have hMd := htri.dual_isSimple_of_four_le_vertexCount hconn hM hv4
    obtain ⟨hreg, hnb⟩ := htri.isRegularOfDegree_three_dual_toSimpleGraph hconn hM hv4
    obtain ⟨_, F₂, _, hF₂, _⟩ :=
      SimpleGraph.exists_oneFactor_and_twoFactor_of_isRegularOfDegree_three hreg hnb
    have hF₂_deg : ∀ q : M.dual.Vertex, F₂.degree q = 2 := fun q ↦ by
      have h := (SimpleGraph.isGFParityFactor_iff_degree.mp hF₂).2 q; omega
    let x : M.dual.Edge → ZMod 2 :=
      fun e ↦ if ((M.dual.edgeEquivEdgeSet hMd e : Sym2 M.dual.Vertex) ∈ F₂.edgeSet) then 1 else 0
    have hx_cyc : x ∈ M.dual.cycleSpace := by
      rw [M.dual.mem_cycleSpace_iff_even_darts]
      intro q
      have hcard2 :
          (Finset.univ.filter fun d : M.dual.D ↦
            M.dual.vertexOf d = q ∧ x (M.dual.edgeOf d) = 1).card =
            (F₂.neighborFinset q).card := by
        refine Finset.card_bij (fun d _ ↦ M.dual.vertexOf (M.dual.edgeRev d))
          (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_) (fun w hw ↦ ?_)
        · obtain ⟨_, hq, hx1⟩ := Finset.mem_filter.mp hd
          have hmem : ((M.dual.edgeEquivEdgeSet hMd (M.dual.edgeOf d)) : Sym2 M.dual.Vertex) ∈
              F₂.edgeSet := by
            dsimp only [x] at hx1
            split_ifs at hx1 with hm
            · exact hm
            · simp at hx1
          have hval : ((M.dual.edgeEquivEdgeSet hMd (M.dual.edgeOf d)) : Sym2 M.dual.Vertex) =
              s(q, M.dual.vertexOf (M.dual.edgeRev d)) := by
            have h := congrArg Subtype.val (M.dual.edgeEquivEdgeSet_edgeOf hMd d)
            dsimp only at h
            rw [h, hq]
          rw [hval] at hmem
          exact (F₂.mem_neighborFinset q _).mpr (F₂.mem_edgeSet.mp hmem)
        · obtain ⟨_, hq₁, _⟩ := Finset.mem_filter.mp hd₁
          obtain ⟨_, hq₂, _⟩ := Finset.mem_filter.mp hd₂
          exact (M.dual.isSimple_iff.mp hMd).2 d₁ d₂ (hq₁.trans hq₂.symm) heq
        · have hadj : F₂.Adj q w := (F₂.mem_neighborFinset q w).mp hw
          have hadj_H : M.dual.toSimpleGraph.Adj q w := hF₂.le hadj
          obtain ⟨e₀, he₀⟩ := (M.dual.edgeEquivEdgeSet hMd).surjective
            ⟨s(q, w), M.dual.toSimpleGraph.mem_edgeSet.mpr hadj_H⟩
          obtain ⟨d, rfl⟩ := M.dual.edgeOf_surjective e₀
          have hs : s(M.dual.vertexOf d, M.dual.vertexOf (M.dual.edgeRev d)) = s(q, w) := by
            have h := congrArg Subtype.val he₀
            rwa [M.dual.edgeEquivEdgeSet_edgeOf hMd d] at h
          have hx1 : x (M.dual.edgeOf d) = 1 := by
            have hval : ((M.dual.edgeEquivEdgeSet hMd (M.dual.edgeOf d)) : Sym2 M.dual.Vertex) =
                s(q, w) := by
              have h := congrArg Subtype.val (M.dual.edgeEquivEdgeSet_edgeOf hMd d)
              dsimp only at h
              rw [h, hs]
            have hmem_F2 :
                ((M.dual.edgeEquivEdgeSet hMd (M.dual.edgeOf d)) : Sym2 M.dual.Vertex) ∈
                  F₂.edgeSet := by
              rw [hval]; exact F₂.mem_edgeSet.mpr hadj
            dsimp only [x]; simp only [hmem_F2, ↓reduceIte]
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hx1⟩, h2⟩
          · refine ⟨M.dual.edgeRev d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ?_⟩, ?_⟩
            · rw [M.dual.edgeOf_edgeRev]; exact hx1
            · rw [M.dual.edgeRev_apply_apply]; exact h1
      rw [hcard2, F₂.card_neighborFinset_eq_degree, hF₂_deg q]
      exact even_two
    have hx_cut : (x : M.Edge → ZMod 2) ∈ M.cutSpace := by
      rw [M.cutSpace_eq_dual_cycleSpace hplan]; exact hx_cyc
    obtain ⟨f, hf⟩ := (M.mem_cutSpace_iff (x : M.Edge → ZMod 2)).mp hx_cut
    let S : Set M.Vertex := {v : M.Vertex | f v = 1}
    refine ⟨S, ?_⟩
    have h1 (a b : ZMod 2) : ((a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1)) ↔ a + b = 1 := by
      have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
      · exact iff_of_false (fun h ↦ h.elim (fun p ↦ h01 p.1) (fun p ↦ h01 p.2)) (by decide)
      · exact iff_of_true (Or.inr ⟨h01, rfl⟩) (by decide)
      · exact iff_of_true (Or.inl ⟨rfl, h01⟩) (by decide)
      · exact iff_of_false (fun h ↦ h.elim (fun p ↦ p.2 rfl) (fun p ↦ p.1 rfl)) (by decide)
    have hE_card : (M.toSimpleGraph.between S Sᶜ).edgeSet.ncard = F₂.edgeFinset.card := by
      let E_bet : Finset (Sym2 M.Vertex) :=
        M.toSimpleGraph.edgeFinset.filter (· ∈ (M.toSimpleGraph.between S Sᶜ).edgeSet)
      have hset : (E_bet : Set (Sym2 M.Vertex)) = (M.toSimpleGraph.between S Sᶜ).edgeSet := by
        ext e; simp only [E_bet, Finset.coe_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨(·.2), fun h ↦ ⟨SimpleGraph.edgeSet_mono M.toSimpleGraph.between_le h, h⟩⟩
      rw [← hset, Set.ncard_coe_finset]
      refine Finset.card_bij
        (fun e he ↦
          ((M.dual.edgeEquivEdgeSet hMd
            ((M.edgeEquivEdgeSet hM).symm ⟨e, M.toSimpleGraph.mem_edgeFinset.mp
              (Finset.mem_filter.mp he).1⟩)) : Sym2 M.dual.Vertex))
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun ed hed ↦ ?_)
      · obtain ⟨he_fin, he_bet⟩ := Finset.mem_filter.mp he
        obtain ⟨e₀, he₀⟩ :=
          (M.edgeEquivEdgeSet hM).surjective ⟨e, M.toSimpleGraph.mem_edgeFinset.mp he_fin⟩
        obtain ⟨d, rfl⟩ := M.edgeOf_surjective e₀
        have he_eq : e = s(M.vertexOf d, M.vertexOf (M.edgeRev d)) := by
          have h := congrArg Subtype.val he₀
          rw [M.edgeEquivEdgeSet_edgeOf hM d] at h
          exact h.symm
        have hsymm : (M.edgeEquivEdgeSet hM).symm ⟨e, M.toSimpleGraph.mem_edgeFinset.mp he_fin⟩ =
            M.edgeOf d :=
          (M.edgeEquivEdgeSet hM).injective (by
            rw [Equiv.apply_symm_apply, ← he₀])
        rw [hsymm, F₂.mem_edgeFinset]
        have hcross :
            (M.toSimpleGraph.between S Sᶜ).Adj (M.vertexOf d) (M.vertexOf (M.edgeRev d)) :=
          (M.toSimpleGraph.between S Sᶜ).mem_edgeSet.mp (he_eq ▸ he_bet)
        rw [SimpleGraph.between_adj] at hcross
        have hsum1 : f (M.vertexOf d) + f (M.vertexOf (M.edgeRev d)) = 1 :=
          (h1 _ _).mp hcross.2
        have hx1 : x (M.edgeOf d) = 1 := by
          rw [← hf, M.coboundary_edgeOf, hsum1]
        by_contra hnot; simp [x, hnot] at hx1
      · have hinj := (M.dual.edgeEquivEdgeSet hMd).injective (Subtype.ext heq)
        have hinj2 := (M.edgeEquivEdgeSet hM).symm.injective hinj
        exact congrArg Subtype.val hinj2
      · have hed_H : ed ∈ M.dual.toSimpleGraph.edgeSet :=
          SimpleGraph.edgeSet_mono hF₂.le (F₂.mem_edgeFinset.mp hed)
        obtain ⟨e₀, he₀⟩ := (M.dual.edgeEquivEdgeSet hMd).surjective ⟨ed, hed_H⟩
        obtain ⟨d, rfl⟩ := M.dual.edgeOf_surjective e₀
        let d' : M.D := d
        have he_fin : s(M.vertexOf d', M.vertexOf (M.edgeRev d')) ∈ M.toSimpleGraph.edgeFinset :=
          M.toSimpleGraph.mem_edgeFinset.mpr (hM.toSimpleGraph_adj_of_dart d')
        have hsymm : (M.edgeEquivEdgeSet hM).symm
            ⟨s(M.vertexOf d', M.vertexOf (M.edgeRev d')),
              M.toSimpleGraph.mem_edgeFinset.mp he_fin⟩ = M.edgeOf d' :=
          (M.edgeEquivEdgeSet hM).injective (Subtype.ext (by
            rw [Equiv.apply_symm_apply, M.edgeEquivEdgeSet_edgeOf hM d']))
        have hx1 : x (M.dual.edgeOf d) = 1 := by
          have hmem_F2 : ((M.dual.edgeEquivEdgeSet hMd (M.dual.edgeOf d)) : Sym2 M.dual.Vertex) ∈
              F₂.edgeSet := by
            rw [congrArg Subtype.val he₀]; exact F₂.mem_edgeFinset.mp hed
          dsimp only [x]; simp only [hmem_F2, ↓reduceIte]
        have hsum1 : f (M.vertexOf d') + f (M.vertexOf (M.edgeRev d')) = 1 := by
          rw [← M.coboundary_edgeOf, hf]; exact hx1
        have hbet : s(M.vertexOf d', M.vertexOf (M.edgeRev d')) ∈
            (M.toSimpleGraph.between S Sᶜ).edgeSet := by
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
          exact ⟨hM.toSimpleGraph_adj_of_dart d', (h1 _ _).mpr hsum1⟩
        refine ⟨s(M.vertexOf d', M.vertexOf (M.edgeRev d')),
          Finset.mem_filter.mpr ⟨he_fin, hbet⟩, ?_⟩
        rw [hsymm]; exact congrArg Subtype.val he₀
    have hhand_F2 := F₂.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl fun q _ ↦ hF₂_deg q, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hhand_F2
    have hhand_H := M.dual.toSimpleGraph.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl fun q _ ↦ hreg q, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, hMd.card_edgeFinset_toSimpleGraph, M.edgeCount_dual] at hhand_H
    rw [hE_card]; omega

/-- **Petersen–planar-duality `2 / 3`-cut theorem (`ℝ` form)**: every simple planar triangulation
`M` admits a vertex cut `S : Set M.Vertex` of size `2 * (M.edgeCount : ℝ) / 3`. -/
theorem IsPlanar.exists_cut_ncard_eq_two_mul_edgeCount_div_three {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    ∃ S : Set M.Vertex,
      ((M.toSimpleGraph.between S Sᶜ).edgeSet.ncard : ℝ) = 2 * (M.edgeCount : ℝ) / 3 := by
  obtain ⟨S, hS⟩ := hplan.exists_cut_three_mul_ncard_eq_two_mul_edgeCount hM htri
  have hS_real : 3 * ((M.toSimpleGraph.between S Sᶜ).edgeSet.ncard : ℝ) =
      2 * (M.edgeCount : ℝ) := by exact_mod_cast hS
  exact ⟨S, by linarith⟩

/-- **Exact bipartite density of a simple planar triangulation**: every simple planar
triangulation `M` satisfies `M.toSimpleGraph.bipartiteDensity = 2 / 3`. -/
theorem IsPlanar.bipartiteDensity_toSimpleGraph {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hM : M.IsSimple) (htri : M.IsTriangulation) :
    M.toSimpleGraph.bipartiteDensity = 2 / 3 := by
  have hconn : M.IsConnected := (M.isPlanar_iff.mp hplan).1
  have he_pos : 0 < M.toSimpleGraph.edgeSet.ncard := by
    rw [hM.ncard_edgeSet_toSimpleGraph]
    obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp hconn
    have hf_pos : 0 < M.faceCount := M.faceCount_def ▸ Fintype.card_pos_iff.mpr ⟨M.faceOf d₀⟩
    have h3f := htri.three_mul_faceCount_eq_two_mul_edgeCount; omega
  refine le_antisymm
    ((M.toSimpleGraph.bipartiteDensity_le_iff he_pos).mpr fun S ↦ ?_)
    ((M.toSimpleGraph.le_bipartiteDensity_iff he_pos).mpr ?_)
  · have hcut := M.toSimpleGraph.ncard_edgeSet_between_compl_add_fracTriPackingNum_le S
    rw [hplan.fracTriPackingNum_eq_edgeCount_div_three hM htri,
      hM.ncard_edgeSet_toSimpleGraph] at hcut
    rw [hM.ncard_edgeSet_toSimpleGraph]; linarith
  · obtain ⟨S, hS⟩ := hplan.exists_cut_ncard_eq_two_mul_edgeCount_div_three hM htri
    exact ⟨S, by rw [hS, hM.ncard_edgeSet_toSimpleGraph]; linarith⟩

end SimpleTriangulations

/-! ### Part 4: Concrete Positive and Sharpness Witnesses -/

section Witnesses

private theorem isConnected_of_words {M : RibbonGraph.{u}} (d₀ : M.D) (words : M.D → List Bool)
    (hw : ∀ d : M.D, (words d).foldr (fun b x ↦ if b then M.rot x else M.edgeRev x) d₀ = d) :
    M.IsConnected := by
  rw [M.isConnected_iff]; refine ⟨⟨d₀⟩, ⟨fun x y ↦ ?_⟩⟩
  have hreach (d : M.D) : ∃ g : M.monodromyGroup, (g : Equiv.Perm M.D) d₀ = d := by
    suffices ∀ l : List Bool, ∃ g : M.monodromyGroup,
        (g : Equiv.Perm M.D) d₀ = l.foldr (fun b z ↦ if b then M.rot z else M.edgeRev z) d₀ by
      obtain ⟨g, hg⟩ := this (words d); exact ⟨g, hg.trans (hw d)⟩
    intro l; induction l with
    | nil => exact ⟨1, rfl⟩
    | cons b _ ih =>
      obtain ⟨g, hg⟩ := ih; cases b
      · exact ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩ * g, by simp [Equiv.Perm.mul_apply, hg]⟩
      · exact ⟨⟨M.rot, M.rot_mem_monodromyGroup⟩ * g, by simp [Equiv.Perm.mul_apply, hg]⟩
  obtain ⟨gx, hgx⟩ := hreach x; obtain ⟨gy, hgy⟩ := hreach y
  refine ⟨gy * gx⁻¹, ?_⟩
  change (gy : Equiv.Perm M.D) ((gx : Equiv.Perm M.D)⁻¹ x) = y
  rw [← hgx, Equiv.Perm.inv_def, (gx : Equiv.Perm M.D).symm_apply_apply d₀, hgy]

/-- The planar `3`-vertex triangle ribbon graph (`K₃` on the sphere) on `Fin 6` darts (`3` vertices
of degree `2`, `3` edges, `2` triangular faces). -/
def sphereTriangleMap : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 0, 3, 2, 5, 4] : Fin 6 → Fin 6) ![1, 0, 3, 2, 5, 4] (by decide) (by decide)
  edgeRev := Equiv.mk (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6)
    ![3, 4, 5, 0, 1, 2] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- Sharpness witness for `4 ≤ M.vertexCount`: `sphereTriangleMap` is a planar simple
triangulation with `vertexCount = 3` whose Poincaré dual is not simple
(`¬ sphereTriangleMap.dual.IsSimple`), while still satisfying `bipartiteDensity = 2 / 3`. -/
theorem not_dual_isSimple_sphereTriangleMap :
    sphereTriangleMap.IsPlanar ∧ sphereTriangleMap.IsSimple ∧
      sphereTriangleMap.IsTriangulation ∧ sphereTriangleMap.vertexCount = 3 ∧
      ¬ sphereTriangleMap.dual.IsSimple ∧
      sphereTriangleMap.toSimpleGraph.bipartiteDensity = 2 / 3 := by
  have hconn : sphereTriangleMap.IsConnected :=
    isConnected_of_words (M := sphereTriangleMap) (0 : Fin 6)
      ![[], [true], [true, false], [false], [false, true], [true, false, true]] (by decide)
  have hsimp : sphereTriangleMap.IsSimple :=
    sphereTriangleMap.isSimple_iff.mpr ⟨by decide, by decide⟩
  have htri : sphereTriangleMap.IsTriangulation := by
    rw [sphereTriangleMap.isTriangulation_iff]; intro f
    obtain ⟨d, rfl⟩ := sphereTriangleMap.faceOf_surjective f
    rw [sphereTriangleMap.faceDegree_def]; revert d; decide
  have hv : sphereTriangleMap.vertexCount = 3 := by
    let reps : Fin 3 → sphereTriangleMap.Vertex :=
      fun i ↦ sphereTriangleMap.vertexOf ((![0, 2, 4] : Fin 3 → Fin 6) i)
    have hsurj : Function.Surjective reps := fun v ↦ by
      obtain ⟨d, rfl⟩ := sphereTriangleMap.vertexOf_surjective v; revert d; decide
    exact (Fintype.card_congr (Equiv.ofBijective reps ⟨by decide, hsurj⟩).symm).trans
      (Fintype.card_fin 3)
  obtain ⟨he, hf, _⟩ := htri.eq_top_of_vertexCount_eq_three hconn hsimp hv
  have hplan : sphereTriangleMap.IsPlanar := by
    rw [sphereTriangleMap.isPlanar_iff_eulerChar_eq_two, sphereTriangleMap.eulerChar_def,
      hv, he, hf]
    exact ⟨hconn, by norm_num⟩
  have hnd : ¬ sphereTriangleMap.dual.IsSimple := by
    rw [sphereTriangleMap.dual.isSimple_iff]; rintro ⟨_, hpar⟩
    have h02 : (0 : Fin 6) = (2 : Fin 6) := hpar (0 : Fin 6) (2 : Fin 6) (by decide) (by decide)
    exact absurd h02 (by decide)
  exact ⟨hplan, hsimp, htri, hv, hnd, hplan.bipartiteDensity_toSimpleGraph hsimp htri⟩

private def k4TriangulationMap : RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] : Fin 12 → Fin 12)
    ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10] (by decide) (by decide)
  edgeRev := Equiv.mk (![5, 9, 6, 8, 10, 0, 2, 11, 3, 1, 4, 7] : Fin 12 → Fin 12)
    ![5, 9, 6, 8, 10, 0, 2, 11, 3, 1, 4, 7] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- Non-vacuity witness on `[Nontrivial]`: there exists a simple planar triangulation `M` (`K₄`)
with `4` vertices, `6` edges, `4` faces, simple `3`-regular bridgeless dual, fractional triangle
packing number `2`, and bipartite density `2 / 3`. -/
theorem exists_nontrivial_planar_triangulation_witness :
    ∃ M : RibbonGraph.{0},
      Nontrivial M.D ∧ M.IsPlanar ∧ M.IsSimple ∧ M.IsTriangulation ∧
        M.vertexCount = 4 ∧ M.edgeCount = 6 ∧ M.faceCount = 4 ∧ M.dual.IsSimple ∧
        M.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1) = 2 ∧
        M.toSimpleGraph.bipartiteDensity = 2 / 3 := by
  have hnt : Nontrivial k4TriangulationMap.D :=
    Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 12); decide)
  have hconn : k4TriangulationMap.IsConnected :=
    isConnected_of_words (M := k4TriangulationMap) (0 : Fin 12)
      ![[], [true], [true, true], [true, false], [true, true, false], [false], [false, true, true],
        [true, false, true, true], [true, true, false, true, true], [false, true],
        [true, false, true], [true, true, false, true]] (by decide)
  have hsimp : k4TriangulationMap.IsSimple :=
    k4TriangulationMap.isSimple_iff.mpr ⟨by decide, by decide⟩
  have htri : k4TriangulationMap.IsTriangulation := by
    rw [k4TriangulationMap.isTriangulation_iff]; intro f
    obtain ⟨d, rfl⟩ := k4TriangulationMap.faceOf_surjective f
    rw [k4TriangulationMap.faceDegree_def]; revert d; decide
  have hv : k4TriangulationMap.vertexCount = 4 := by
    let reps : Fin 4 → k4TriangulationMap.Vertex :=
      fun i ↦ k4TriangulationMap.vertexOf ((![0, 3, 6, 9] : Fin 4 → Fin 12) i)
    have hsurj : Function.Surjective reps := fun v ↦ by
      obtain ⟨d, rfl⟩ := k4TriangulationMap.vertexOf_surjective v; revert d; decide
    exact (Fintype.card_congr (Equiv.ofBijective reps ⟨by decide, hsurj⟩).symm).trans
      (Fintype.card_fin 4)
  have he : k4TriangulationMap.edgeCount = 6 := by
    have h2 := k4TriangulationMap.two_mul_edgeCount
    have hc : Fintype.card k4TriangulationMap.D = 12 := Fintype.card_fin 12; omega
  have hf : k4TriangulationMap.faceCount = 4 := by
    have h3f := htri.three_mul_faceCount_eq_two_mul_edgeCount; omega
  have hplan : k4TriangulationMap.IsPlanar := by
    rw [k4TriangulationMap.isPlanar_iff_eulerChar_eq_two, k4TriangulationMap.eulerChar_def,
      hv, he, hf]
    exact ⟨hconn, by norm_num⟩
  have hMd := htri.dual_isSimple_of_four_le_vertexCount hconn hsimp (by omega)
  have hpack : k4TriangulationMap.toSimpleGraph.fracTriPackingNum (fun _ ↦ 1) = 2 := by
    rw [hplan.fracTriPackingNum_eq_edgeCount_div_three hsimp htri, he]; norm_num
  exact ⟨k4TriangulationMap, hnt, hplan, hsimp, htri, hv, he, hf, hMd, hpack,
    hplan.bipartiteDensity_toSimpleGraph hsimp htri⟩

private def torusFiveStep : Fin 4 → ZMod 5 := ![1, 2, 4, 3]

/-- The self-dual toroidal `K₅` quadrangulation on `ZMod 5 × Fin 4` (`5` vertices of degree `4`,
`10` edges, `5` quadrilateral faces, genus `1`). Both `torusCompleteFive` and its Poincaré dual are
simple, yet `torusCompleteFive.cutSpace` has dimension `4` whereas
`torusCompleteFive.dual.cycleSpace` has dimension `6`. -/
def torusCompleteFive : RibbonGraph.{0} where
  D := ZMod 5 × Fin 4
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := { toFun := fun p ↦ (p.1, p.2 + 1), invFun := fun p ↦ (p.1, p.2 - 1)
           left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  edgeRev := { toFun := fun p ↦ (p.1 + torusFiveStep p.2, p.2 + 2)
               invFun := fun p ↦ (p.1 + torusFiveStep p.2, p.2 + 2)
               left_inv := by decide, right_inv := by decide }
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- **Genus-`1` counterexample to planar cut–cycle duality**: on `torusCompleteFive` (`g = 1`),
both `torusCompleteFive` and `torusCompleteFive.dual` are simple and connected, yet
`torusCompleteFive.cutSpace` is a strict `4`-dimensional subspace of the `6`-dimensional
dual cycle space `torusCompleteFive.dual.cycleSpace`. -/
theorem cutSpace_lt_dual_cycleSpace_torusCompleteFive :
    torusCompleteFive.IsConnected ∧ torusCompleteFive.IsSimple ∧
      torusCompleteFive.dual.IsSimple ∧ ¬ torusCompleteFive.IsPlanar ∧
      Module.finrank (ZMod 2) torusCompleteFive.cutSpace = 4 ∧
      Module.finrank (ZMod 2) torusCompleteFive.dual.cycleSpace = 6 ∧
      torusCompleteFive.cutSpace < torusCompleteFive.dual.cycleSpace := by
  have hM : torusCompleteFive.IsSimple :=
    torusCompleteFive.isSimple_iff.mpr ⟨by decide, by decide⟩
  have hMd : torusCompleteFive.dual.IsSimple :=
    torusCompleteFive.dual.isSimple_iff.mpr ⟨by decide, by decide⟩
  have hv : torusCompleteFive.vertexCount = 5 := by
    let reps : ZMod 5 → torusCompleteFive.Vertex :=
      fun x ↦ torusCompleteFive.vertexOf ((x, 0) : torusCompleteFive.D)
    have hsurj : Function.Surjective reps := fun v ↦ by
      obtain ⟨d, rfl⟩ := torusCompleteFive.vertexOf_surjective v; revert d; decide
    exact (Fintype.card_congr (Equiv.ofBijective reps ⟨by decide, hsurj⟩).symm).trans
      (ZMod.card 5)
  have hf : torusCompleteFive.faceCount = 5 := by
    let reps : ZMod 5 → torusCompleteFive.Face :=
      fun y ↦ torusCompleteFive.faceOf ((y, 0) : torusCompleteFive.D)
    have hsurj : Function.Surjective reps := fun q ↦ by
      obtain ⟨d, rfl⟩ := torusCompleteFive.faceOf_surjective q; revert d; decide
    exact (Fintype.card_congr (Equiv.ofBijective reps ⟨by decide, hsurj⟩).symm).trans
      (ZMod.card 5)
  have he : torusCompleteFive.edgeCount = 10 := by
    have h2 := torusCompleteFive.two_mul_edgeCount
    have hc : Fintype.card torusCompleteFive.D = 20 := by
      change Fintype.card (ZMod 5 × Fin 4) = 20
      rw [Fintype.card_prod, ZMod.card 5, Fintype.card_fin]
    omega
  have hconn : torusCompleteFive.IsConnected :=
    isConnected_of_words (M := torusCompleteFive) ((0 : ZMod 5), (0 : Fin 4))
      (fun p : ZMod 5 × Fin 4 ↦
        List.replicate p.2.val true ++ (List.replicate p.1.val [true, true, false]).flatten)
      (by decide)
  have hnot_plan : ¬ torusCompleteFive.IsPlanar := by
    rw [torusCompleteFive.isPlanar_iff_eulerChar_eq_two, torusCompleteFive.eulerChar_def,
      hv, he, hf]; rintro ⟨_, hχ⟩; omega
  have hdim_cut : Module.finrank (ZMod 2) torusCompleteFive.cutSpace = 4 := by
    have h := torusCompleteFive.finrank_cutSpace hconn; omega
  have hdim_cyc : Module.finrank (ZMod 2) torusCompleteFive.dual.cycleSpace = 6 := by
    have h := torusCompleteFive.dual.finrank_cycleSpace
      (torusCompleteFive.isConnected_dual_iff.mpr hconn)
    rw [torusCompleteFive.vertexCount_dual, torusCompleteFive.edgeCount_dual] at h; omega
  have hle : torusCompleteFive.cutSpace ≤ torusCompleteFive.dual.cycleSpace :=
    torusCompleteFive.cutSpace_le_dual_cycleSpace
  refine ⟨hconn, hM, hMd, hnot_plan, hdim_cut, hdim_cyc, lt_of_le_of_ne hle fun heq ↦ ?_⟩
  have hfr : Module.finrank (ZMod 2) torusCompleteFive.cutSpace =
      Module.finrank (ZMod 2) torusCompleteFive.dual.cycleSpace :=
    congrArg
      (fun S : Submodule (ZMod 2) (torusCompleteFive.Edge → ZMod 2) ↦ Module.finrank (ZMod 2) S)
      heq
  rw [hdim_cut, hdim_cyc] at hfr; omega

end Witnesses

end PaperLib.RibbonGraph
