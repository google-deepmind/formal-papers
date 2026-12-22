module

public import PaperLib.Dynamics.SymbolicDynamics.LabeledGraph

/-!
# Follower-Set Merging and Two-Sided Follower-Set Graphs

This module constructs the follower-set merged quotient `mergedGraph G` of a labeled directed
multigraph `G` and the intrinsic two-sided follower-set graph `followerSetGraph Y` of a subset
`Y ⊆ ℤ → A` on the right-infinite follower sets of nonempty admissible words under standard Lean
axioms, following D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*,
Cambridge University Press, 1995, §§3.2–3.3 (Definition 3.2.4, Theorem 3.2.10, Definition 3.3.7,
and Lemma 3.3.8).

## Main declarations

* `SymbolicDynamics.FullShift.MergedVertex`, `LabeledGraph.toMergedVertex`, `MergedEdge`,
  `mergedGraph`, `mergedGraphHom`, `mergedGraphEquiv`, `exists_mergedEdge_iff`,
  `vertexFollowerSet_mergedGraph`, `mergedGraph_isFollowerSeparated`,
  `isFactorMap_mergedGraphHom_edgeShiftMap`, `presentedShift_mergedGraph`.
* `SymbolicDynamics.FullShift.prefixLanguage_twoSidedWordFollowerSet`,
  `isClosed_twoSidedWordFollowerSet`, `twoSidedWordFollowerSet_eq_iff`,
  `finite_twoSidedWordFollowerSet_range`.
* `SymbolicDynamics.FullShift.FollowerSetVertex`, `FollowerSetEdge`, `followerSetGraph`,
  `vertexFollowerSet_followerSetGraph`, `followerSetGraph_isFollowerSeparated`,
  `presentedShift_followerSetGraph`, `Subshift.isSofic_iff_finite_followerSetVertex`,
  `redundantFullShiftGraph`.

## References

* Klaus Thomsen, *On the future cover of a sofic shift*, arXiv:2512.01368 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Function Set
universe u v w

namespace SymbolicDynamics.FullShift

/-! ### 1. Follower-set merging of a labeled directed multigraph -/

section MergedGraph
variable {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E] [DiscreteTopology E]
/-- Vertex carrier `{G.vertexFollowerSet v | v : V}` of the follower-set merged graph of `G`. -/
@[expose] def MergedVertex (G : LabeledGraph V E A) : Type w :=
  {F : Set (ℕ → A) // ∃ v : V, G.vertexFollowerSet v = F}

theorem mergedVertex_def (G : LabeledGraph V E A) :
    MergedVertex G = {F : Set (ℕ → A) // ∃ v : V, G.vertexFollowerSet v = F} := by rfl

/-- Canonical quotient map sending `v : V` to its follower set in `MergedVertex G`. -/
def LabeledGraph.toMergedVertex (G : LabeledGraph V E A) (v : V) : MergedVertex G :=
  ⟨G.vertexFollowerSet v, ⟨v, rfl⟩⟩

theorem LabeledGraph.toMergedVertex_def (G : LabeledGraph V E A) (v : V) :
    G.toMergedVertex v = ⟨G.vertexFollowerSet v, ⟨v, rfl⟩⟩ := by rfl

@[simp, grind =] theorem LabeledGraph.coe_toMergedVertex (G : LabeledGraph V E A) (v : V) :
    (G.toMergedVertex v).val = G.vertexFollowerSet v := by rfl

@[simp, grind =] theorem LabeledGraph.toMergedVertex_eq_iff {G : LabeledGraph V E A} {u v : V} :
    G.toMergedVertex u = G.toMergedVertex v ↔ G.vertexFollowerSet u = G.vertexFollowerSet v := by
  exact Subtype.ext_iff

/-- Every merged vertex of `G` is the image of some vertex `v : V` under `G.toMergedVertex`. -/
theorem LabeledGraph.toMergedVertex_surjective (G : LabeledGraph V E A) :
    Surjective G.toMergedVertex := fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩

/-- When `V` is finite, `MergedVertex G` is finite as a quotient image of `V`. -/
instance instFiniteMergedVertex (G : LabeledGraph V E A) [Finite V] : Finite (MergedVertex G) :=
  Finite.of_surjective G.toMergedVertex G.toMergedVertex_surjective

/-- Directed edge of `mergedGraph G`, witnessed by at least one underlying edge of `G`. -/
@[ext] structure MergedEdge (G : LabeledGraph V E A) : Type w where
  /-- Source merged vertex. -/
  src : MergedVertex G
  /-- Alphabet symbol labeling the merged edge. -/
  label : A
  /-- Target merged vertex. -/
  tgt : MergedVertex G
  /-- Existence of an underlying edge in `G` realizing `(src, label, tgt)`. -/
  exists_edge : ∃ e : E, G.vertexFollowerSet (G.src e) = src.val ∧
    G.label e = label ∧ G.vertexFollowerSet (G.tgt e) = tgt.val

/-- Discrete topology on `MergedEdge G`. -/
instance instTopologicalSpaceMergedEdge (G : LabeledGraph V E A) :
    TopologicalSpace (MergedEdge G) := ⊥

/-- `MergedEdge G` carries the discrete topology. -/
instance instDiscreteTopologyMergedEdge (G : LabeledGraph V E A) :
    DiscreteTopology (MergedEdge G) := ⟨rfl⟩

/-- When `V` and `A` are finite, `MergedEdge G` is finite. -/
instance instFiniteMergedEdge (G : LabeledGraph V E A) [Finite V] [Finite A] :
    Finite (MergedEdge G) :=
  Finite.of_injective (fun e : MergedEdge G ↦ (e.src, e.label, e.tgt)) fun e₁ e₂ h ↦ by
    simp only [Prod.mk.injEq] at h; exact MergedEdge.ext h.1 h.2.1 h.2.2

/-- The **follower-set merged graph** obtained from `G` by identifying follower-equivalent
vertices and induced labeled transitions. -/
def mergedGraph (G : LabeledGraph V E A) : LabeledGraph (MergedVertex G) (MergedEdge G) A :=
  ⟨MergedEdge.src, MergedEdge.tgt, MergedEdge.label⟩

theorem mergedGraph_def (G : LabeledGraph V E A) :
    mergedGraph G = ⟨MergedEdge.src, MergedEdge.tgt, MergedEdge.label⟩ := by rfl

@[simp, grind =] theorem mergedGraph_src (G : LabeledGraph V E A) (e : MergedEdge G) :
    (mergedGraph G).src e = e.src := by rfl

@[simp, grind =] theorem mergedGraph_tgt (G : LabeledGraph V E A) (e : MergedEdge G) :
    (mergedGraph G).tgt e = e.tgt := by rfl

@[simp, grind =] theorem mergedGraph_label (G : LabeledGraph V E A) (e : MergedEdge G) :
    (mergedGraph G).label e = e.label := by rfl

/-- Canonical quotient homomorphism `G → mergedGraph G`. -/
def mergedGraphHom (G : LabeledGraph V E A) : LabeledGraphHom G (mergedGraph G) where
  vertMap := G.toMergedVertex
  edgeMap e := ⟨G.toMergedVertex (G.src e), G.label e, G.toMergedVertex (G.tgt e),
    ⟨e, rfl, rfl, rfl⟩⟩
  map_src _ := rfl
  map_tgt _ := rfl
  map_label _ := rfl

theorem mergedGraphHom_def (G : LabeledGraph V E A) :
    (mergedGraphHom G).vertMap = G.toMergedVertex ∧
      ∀ e : E, ((mergedGraphHom G).edgeMap e).src = G.toMergedVertex (G.src e) ∧
        ((mergedGraphHom G).edgeMap e).label = G.label e ∧
        ((mergedGraphHom G).edgeMap e).tgt = G.toMergedVertex (G.tgt e) := by
  exact ⟨rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

@[simp, grind =] theorem mergedGraphHom_vertMap (G : LabeledGraph V E A) (v : V) :
    (mergedGraphHom G).vertMap v = G.toMergedVertex v := by rfl

@[simp] theorem mergedGraphHom_edgeMap_src (G : LabeledGraph V E A) (e : E) :
    ((mergedGraphHom G).edgeMap e).src = G.toMergedVertex (G.src e) := by rfl

@[simp] theorem mergedGraphHom_edgeMap_tgt (G : LabeledGraph V E A) (e : E) :
    ((mergedGraphHom G).edgeMap e).tgt = G.toMergedVertex (G.tgt e) := by rfl

@[simp] theorem mergedGraphHom_edgeMap_label (G : LabeledGraph V E A) (e : E) :
    ((mergedGraphHom G).edgeMap e).label = G.label e := by rfl

/-- The vertex quotient map `(mergedGraphHom G).vertMap` is surjective. -/
theorem mergedGraphHom_vertMap_surjective (G : LabeledGraph V E A) :
    Surjective (mergedGraphHom G).vertMap := by
  rw [show (mergedGraphHom G).vertMap = G.toMergedVertex from funext (mergedGraphHom_vertMap G)]
  exact G.toMergedVertex_surjective

/-- The edge quotient map `(mergedGraphHom G).edgeMap` is surjective. -/
theorem mergedGraphHom_edgeMap_surjective (G : LabeledGraph V E A) :
    Surjective (mergedGraphHom G).edgeMap := fun e' ↦
  let ⟨e, hs, hl, ht⟩ := e'.exists_edge
  ⟨e, MergedEdge.ext (Subtype.ext hs) hl (Subtype.ext ht)⟩

/-- Follower-set merging preserves `HasNoSinks`. -/
theorem mergedGraph_hasNoSinks {G : LabeledGraph V E A} (hns : G.HasNoSinks) :
    (mergedGraph G).HasNoSinks := by
  rw [LabeledGraph.hasNoSinks_iff] at hns ⊢; intro U
  obtain ⟨v, rfl⟩ := G.toMergedVertex_surjective U; obtain ⟨e, rfl⟩ := hns v
  exact ⟨(mergedGraphHom G).edgeMap e, by simp⟩

/-- Follower-set merging preserves `HasNoSources`. -/
theorem mergedGraph_hasNoSources {G : LabeledGraph V E A} (hsrc : G.HasNoSources) :
    (mergedGraph G).HasNoSources := by
  rw [LabeledGraph.hasNoSources_iff] at hsrc ⊢; intro U
  obtain ⟨v, rfl⟩ := G.toMergedVertex_surjective U; obtain ⟨e, rfl⟩ := hsrc v
  exact ⟨(mergedGraphHom G).edgeMap e, by simp⟩

/-- Follower-set merging preserves `IsEssential`. -/
theorem mergedGraph_isEssential {G : LabeledGraph V E A} (hess : G.IsEssential) :
    (mergedGraph G).IsEssential := by
  rw [LabeledGraph.isEssential_iff] at hess ⊢
  exact ⟨mergedGraph_hasNoSinks hess.1, mergedGraph_hasNoSources hess.2⟩

/-- Target quotient law `e'.tgt.1 = seqLeftQuotient e'.label e'.src.1` when `G` is
right-resolving. -/
theorem MergedEdge.coe_tgt_eq_seqLeftQuotient {G : LabeledGraph V E A} (hrr : G.IsRightResolving)
    (e' : MergedEdge G) : e'.tgt.val = seqLeftQuotient e'.label e'.src.val := by
  obtain ⟨e, hs, hl, ht⟩ := e'.exists_edge
  rw [← ht, ← hrr.seqLeftQuotient_vertexFollowerSet e, hl, hs]

/-- If `G` is right-resolving, then `mergedGraph G` is right-resolving. -/
theorem mergedGraph_isRightResolving {G : LabeledGraph V E A} (hrr : G.IsRightResolving) :
    (mergedGraph G).IsRightResolving := by
  rw [LabeledGraph.isRightResolving_iff]; intro e₁ e₂ hs hl
  simp only [mergedGraph_src] at hs; simp only [mergedGraph_label] at hl
  refine MergedEdge.ext hs hl (Subtype.ext ?_)
  rw [e₁.coe_tgt_eq_seqLeftQuotient hrr, e₂.coe_tgt_eq_seqLeftQuotient hrr, hs, hl]

/-- On a right-resolving sink-free graph `G`, `mergedGraph G` has an `a`-edge from
`G.toMergedVertex v` to `G.toMergedVertex w` iff `v` has an outgoing `a`-edge in `G` whose target
has the same follower set as `w`. -/
theorem exists_mergedEdge_iff {G : LabeledGraph V E A} (hrr : G.IsRightResolving)
    (hns : G.HasNoSinks) (v w : V) (a : A) :
    (∃ e' : MergedEdge G, (mergedGraph G).src e' = G.toMergedVertex v ∧
      (mergedGraph G).label e' = a ∧ (mergedGraph G).tgt e' = G.toMergedVertex w) ↔
    ∃ e : E, G.src e = v ∧ G.label e = a ∧
      G.vertexFollowerSet (G.tgt e) = G.vertexFollowerSet w := by
  refine ⟨fun ⟨e', hs, hl, ht⟩ ↦ ?_, fun ⟨e, hs, hl, ht⟩ ↦
    ⟨(mergedGraphHom G).edgeMap e, by simp [hs], by simp [hl],
      by simp [LabeledGraph.toMergedVertex_eq_iff, ht]⟩⟩
  simp only [mergedGraph_src, mergedGraph_label, mergedGraph_tgt] at hs hl ht
  have hquot : G.vertexFollowerSet w = seqLeftQuotient a (G.vertexFollowerSet v) := by
    have h1 := e'.coe_tgt_eq_seqLeftQuotient hrr
    rwa [ht, hs, hl, LabeledGraph.coe_toMergedVertex, LabeledGraph.coe_toMergedVertex] at h1
  have hne : (seqLeftQuotient a (G.vertexFollowerSet v)).Nonempty :=
    hquot ▸ hns.vertexFollowerSet_nonempty w
  rw [G.seqLeftQuotient_vertexFollowerSet_eq_iUnion] at hne
  obtain ⟨_, hmem⟩ := hne; obtain ⟨⟨e, rfl, rfl⟩, _⟩ := mem_iUnion.mp hmem
  exact ⟨e, rfl, rfl, (hrr.seqLeftQuotient_vertexFollowerSet e).symm.trans hquot.symm⟩

/-- Outgoing edges from `G.toMergedVertex v` in `mergedGraph G` lift to outgoing edges from `v`
in `G` when `G` is right-resolving and sink-free. -/
theorem exists_edge_of_mergedEdge_src_eq {G : LabeledGraph V E A} (hrr : G.IsRightResolving)
    (hns : G.HasNoSinks) {v : V} {e' : MergedEdge G}
    (hs : (mergedGraph G).src e' = G.toMergedVertex v) :
    ∃ e : E, G.src e = v ∧ (mergedGraphHom G).edgeMap e = e' := by
  obtain ⟨w, hw⟩ := G.toMergedVertex_surjective e'.tgt
  obtain ⟨e, hsv, hle, _⟩ :=
    (exists_mergedEdge_iff hrr hns v w e'.label).mp ⟨e', hs, rfl, hw.symm⟩
  refine ⟨e, hsv, LabeledGraph.isRightResolving_iff.mp (mergedGraph_isRightResolving hrr) _ _
    (by rw [LabeledGraphHom.map_src, mergedGraphHom_vertMap, hsv, hs]) (by simp [hle])⟩

private theorem exists_oneSidedShift_lift_mergedGraph {G : LabeledGraph V E A}
    (hrr : G.IsRightResolving) (hns : G.HasNoSinks) (v : V) {γ' : ℕ → MergedEdge G}
    (hγ' : γ' ∈ (mergedGraph G).oneSidedShift)
    (hsrc0 : (mergedGraph G).src (γ' 0) = G.toMergedVertex v) :
    ∃ γ ∈ G.oneSidedShift, G.src (γ 0) = v ∧
      ∀ n : ℕ, (mergedGraphHom G).edgeMap (γ n) = γ' n := by
  choose liftEdge hlift_src hlift_map using fun (u : V) (e' : MergedEdge G)
    (h : (mergedGraph G).src e' = G.toMergedVertex u) ↦ exists_edge_of_mergedEdge_src_eq hrr hns h
  let state : ∀ n : ℕ, {u : V // (mergedGraph G).src (γ' n) = G.toMergedVertex u} :=
    Nat.rec ⟨v, hsrc0⟩ fun n ih ↦ ⟨G.tgt (liftEdge ih.val (γ' n) ih.property), by
      have hm := (mergedGraphHom G).map_tgt (liftEdge ih.val (γ' n) ih.property)
      rw [hlift_map ih.val (γ' n) ih.property, mergedGraphHom_vertMap] at hm
      exact (LabeledGraph.mem_oneSidedShift_iff.mp hγ' n).symm.trans hm⟩
  let γ : ℕ → E := fun n ↦ liftEdge (state n).val (γ' n) (state n).property
  exact ⟨γ, LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ (hlift_src _ _ _).symm,
    hlift_src v (γ' 0) hsrc0, fun n ↦ hlift_map (state n).val (γ' n) (state n).property⟩

/-- On a right-resolving sink-free graph `G`, `G.toMergedVertex v` has follower set
`G.vertexFollowerSet v` in `mergedGraph G`. -/
@[grind =] theorem vertexFollowerSet_mergedGraph_toMergedVertex {G : LabeledGraph V E A}
    (hrr : G.IsRightResolving) (hns : G.HasNoSinks) (v : V) :
    (mergedGraph G).vertexFollowerSet (G.toMergedVertex v) = G.vertexFollowerSet v := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (by simpa using (mergedGraphHom G).vertexFollowerSet_subset v)
  obtain ⟨γ', hγ', hsrc0, rfl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hy
  obtain ⟨γ, hγ, hsrc, hmap⟩ := exists_oneSidedShift_lift_mergedGraph hrr hns v hγ' hsrc0
  refine LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨γ, hγ, hsrc, funext fun n ↦ ?_⟩
  simpa using congrArg MergedEdge.label (hmap n)

/-- On a right-resolving sink-free graph `G`, `(mergedGraph G).vertexFollowerSet U = U.1`. -/
@[simp, grind =] theorem vertexFollowerSet_mergedGraph {G : LabeledGraph V E A}
    (hrr : G.IsRightResolving) (hns : G.HasNoSinks) (U : MergedVertex G) :
    (mergedGraph G).vertexFollowerSet U = U.val := by
  obtain ⟨v, rfl⟩ := G.toMergedVertex_surjective U
  exact vertexFollowerSet_mergedGraph_toMergedVertex hrr hns v

/-- For every right-resolving sink-free graph `G`, `mergedGraph G` is follower-separated. -/
theorem mergedGraph_isFollowerSeparated {G : LabeledGraph V E A} (hrr : G.IsRightResolving)
    (hns : G.HasNoSinks) : (mergedGraph G).IsFollowerSeparated := by
  rw [LabeledGraph.isFollowerSeparated_iff]; intro U₁ U₂ h
  rw [vertexFollowerSet_mergedGraph hrr hns, vertexFollowerSet_mergedGraph hrr hns] at h
  exact Subtype.ext h

/-- When `E` is finite and `G` is right-resolving and sink-free, `(mergedGraphHom G).edgeShiftMap`
is a factor map from `G.edgeShift` onto `(mergedGraph G).edgeShift`. -/
theorem isFactorMap_mergedGraphHom_edgeShiftMap {G : LabeledGraph V E A} [Finite E]
    (hrr : G.IsRightResolving) (hns : G.HasNoSinks) :
    G.edgeShift.IsFactorMap (mergedGraph G).edgeShift (mergedGraphHom G).edgeShiftMap := by
  refine ⟨(mergedGraphHom G).isMorphism_edgeShiftMap, fun ⟨z', hz'⟩ ↦ ?_⟩
  obtain ⟨e_def, _, _, _⟩ := (z' 0).exists_edge
  let pairSet : ℤ → Set (E × E) := fun n ↦
    {p : E × E | (mergedGraphHom G).edgeMap p.1 = z' n ∧ G.tgt p.1 = G.src p.2}
  let C : ℤ → Set (ℤ → E) := fun n ↦ (fun z : ℤ → E ↦ (z n, z (n + 1))) ⁻¹' pairSet n
  have hC_closed : ∀ n : ℤ, IsClosed (C n) := fun n ↦
    (isClosed_discrete (pairSet n)).preimage
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  have hfip : ∀ S : Finset ℤ, (⋂ n ∈ S, C n).Nonempty := fun S ↦ by
    let N : ℕ := S.sup Int.natAbs
    obtain ⟨e₀, he₀⟩ := mergedGraphHom_edgeMap_surjective G (z' (-(N : ℤ)))
    let γ' : ℕ → MergedEdge G := fun k ↦ z' (-(N : ℤ) + (k : ℤ))
    have hγ' : γ' ∈ (mergedGraph G).oneSidedShift :=
      LabeledGraph.mem_oneSidedShift_iff.mpr fun k ↦ by
        simpa [γ', Int.add_assoc] using LabeledGraph.mem_edgeShift_iff.mp hz' (-(N : ℤ) + (k : ℤ))
    have hsrc0 : (mergedGraph G).src (γ' 0) = G.toMergedVertex (G.src e₀) := by
      simpa [γ'] using (congrArg MergedEdge.src he₀).symm
    obtain ⟨γ, hγ, _, hmap⟩ := exists_oneSidedShift_lift_mergedGraph hrr hns (G.src e₀) hγ' hsrc0
    refine ⟨fun i ↦ if -(N : ℤ) ≤ i then γ (i + (N : ℤ)).toNat else e_def,
      mem_iInter₂.mpr fun n hn ↦ ?_⟩
    have habs : n.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hn
    have hn0 : -(N : ℤ) ≤ n := by omega
    have hn1 : -(N : ℤ) ≤ n + 1 := by omega
    let k : ℕ := (n + (N : ℤ)).toNat
    refine ⟨by simp only [hn0, ↓reduceIte]; exact (hmap k).trans (congrArg z' (by omega)), ?_⟩
    simp only [hn0, hn1, ↓reduceIte, show (n + 1 + (N : ℤ)).toNat = k + 1 by omega]
    exact LabeledGraph.mem_oneSidedShift_iff.mp hγ k
  obtain ⟨z, _, hz⟩ := isCompact_univ.inter_iInter_nonempty C hC_closed fun S ↦ by
    rw [univ_inter]; exact hfip S
  have hz_mem : z ∈ G.edgeShift :=
    LabeledGraph.mem_edgeShift_iff.mpr fun n ↦ (mem_iInter.mp hz n).2
  exact ⟨⟨z, hz_mem⟩, Subtype.ext <| funext fun n ↦
    ((mergedGraphHom G).coe_edgeShiftMap_apply ⟨z, hz_mem⟩ n).trans (mem_iInter.mp hz n).1⟩

/-- For a finite right-resolving sink-free graph `G` over a finite Hausdorff alphabet `A`,
`(mergedGraph G).presentedShift = G.presentedShift`. -/
@[simp, grind =] theorem presentedShift_mergedGraph {G : LabeledGraph V E A} [Finite V] [Finite E]
    [TopologicalSpace A] [T2Space A] [Finite A] (hrr : G.IsRightResolving) (hns : G.HasNoSinks) :
    (mergedGraph G).presentedShift = G.presentedShift := by
  refine le_antisymm (fun y hy ↦ ?_) (mergedGraphHom G).presentedShift_le
  obtain ⟨z', hz', rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
  obtain ⟨x, hx⟩ := (isFactorMap_mergedGraphHom_edgeShiftMap hrr hns).2 ⟨z', hz'⟩
  refine LabeledGraph.mem_presentedShift_iff.mpr ⟨x.val, x.property, ?_⟩
  rw [← (mergedGraphHom G).oneBlockCode_label_edgeShiftMap x, congrArg Subtype.val hx]

/-- `(mergedGraphHom G).vertMap` is injective if and only if `G` is follower-separated. -/
@[simp, grind =] theorem mergedGraphHom_vertMap_injective_iff {G : LabeledGraph V E A} :
    Injective (mergedGraphHom G).vertMap ↔ G.IsFollowerSeparated := by
  rw [LabeledGraph.isFollowerSeparated_iff]
  exact ⟨fun h u v huv ↦ h (by simpa using LabeledGraph.toMergedVertex_eq_iff.mpr huv),
    fun h u v huv ↦ h (LabeledGraph.toMergedVertex_eq_iff.mp (by simpa using huv))⟩

private theorem mergedGraphHom_vertMap_bijective {G : LabeledGraph V E A}
    (hsep : G.IsFollowerSeparated) : Bijective (mergedGraphHom G).vertMap :=
  ⟨mergedGraphHom_vertMap_injective_iff.mpr hsep, mergedGraphHom_vertMap_surjective G⟩

private theorem mergedGraphHom_edgeMap_bijective {G : LabeledGraph V E A}
    (hrr : G.IsRightResolving) (hsep : G.IsFollowerSeparated) :
    Bijective (mergedGraphHom G).edgeMap :=
  ⟨(mergedGraphHom G).edgeMap_injective_of_isRightResolving hrr
      (mergedGraphHom_vertMap_bijective hsep).1, mergedGraphHom_edgeMap_surjective G⟩

/-- When `G` is right-resolving and follower-separated, `mergedGraphHom G` upgrades to a
labeled-graph isomorphism `G ≃ mergedGraph G`. -/
def mergedGraphEquiv {G : LabeledGraph V E A} (hrr : G.IsRightResolving)
    (hsep : G.IsFollowerSeparated) : LabeledGraphEquiv G (mergedGraph G) :=
  LabeledGraphEquiv.ofBijectiveHom (mergedGraphHom G) (mergedGraphHom_vertMap_bijective hsep)
    (mergedGraphHom_edgeMap_bijective hrr hsep)

@[simp] theorem mergedGraphEquiv_vertEquiv_apply {G : LabeledGraph V E A}
    (hrr : G.IsRightResolving) (hsep : G.IsFollowerSeparated) (v : V) :
    (mergedGraphEquiv hrr hsep).vertEquiv v = G.toMergedVertex v := by
  rw [mergedGraphEquiv, LabeledGraphEquiv.ofBijectiveHom_vertEquiv_apply, mergedGraphHom_vertMap]

@[simp] theorem mergedGraphEquiv_edgeEquiv_apply {G : LabeledGraph V E A}
    (hrr : G.IsRightResolving) (hsep : G.IsFollowerSeparated) (e : E) :
    (mergedGraphEquiv hrr hsep).edgeEquiv e = (mergedGraphHom G).edgeMap e := by
  rw [mergedGraphEquiv, LabeledGraphEquiv.ofBijectiveHom_edgeEquiv_apply]

theorem mergedGraphEquiv_def {G : LabeledGraph V E A} (hrr : G.IsRightResolving)
    (hsep : G.IsFollowerSeparated) : (mergedGraphEquiv hrr hsep).toHom = mergedGraphHom G :=
  LabeledGraphHom.ext (funext fun v ↦ by simp) (funext fun e ↦ by simp)

@[simp] theorem mergedGraphEquiv_toHom {G : LabeledGraph V E A} (hrr : G.IsRightResolving)
    (hsep : G.IsFollowerSeparated) : (mergedGraphEquiv hrr hsep).toHom = mergedGraphHom G :=
  mergedGraphEquiv_def hrr hsep
end MergedGraph

/-! ### 2. Word follower-set equivalence, finiteness, and the two-sided follower-set graph -/

section WordFollowerProperties
private theorem eq_getElem_of_ofFn_eq {A : Type*} {y : ℤ → A} {w : List A}
    (h : List.ofFn (fun i : Fin w.length ↦ y (i.val : ℤ)) = w) (k : ℕ) (hk : k < w.length) :
    y (k : ℤ) = w[k] := by simpa [hk] using congrArg (fun l : List A ↦ l[k]?) h

/-- For shift-invariant `Y ⊆ ℤ → A`, `twoSidedWordFollowerSet Y (u ++ v)` is contained in
`twoSidedWordFollowerSet Y v`. -/
theorem twoSidedWordFollowerSet_append_subset_right {A : Type u} {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) (u v : List A) :
    twoSidedWordFollowerSet Y (u ++ v) ⊆ twoSidedWordFollowerSet Y v := fun _ hz ↦ by
  obtain ⟨y, hy, huv, hz_eq⟩ := mem_twoSidedWordFollowerSet_iff.mp hz
  refine mem_twoSidedWordFollowerSet_iff.mpr
    ⟨shift (u.length : ℤ) y, hinv (u.length : ℤ) hy, fun j ↦ ?_, fun m ↦ ?_⟩
  · have hj := huv ⟨u.length + j.val, by simp⟩
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at hj; simpa [shift_apply] using hj
  · simpa [shift_apply, List.length_append, Nat.cast_add, Int.add_assoc] using hz_eq m

/-- The finite-word prefix language of `twoSidedWordFollowerSet Y w` equals
`{u : List A | w ++ u ∈ biLanguage Y}`. -/
theorem prefixLanguage_twoSidedWordFollowerSet {A : Type u} (Y : Set (ℤ → A)) (w : List A) :
    prefixLanguage (twoSidedWordFollowerSet Y w) = {u : List A | w ++ u ∈ biLanguage Y} := by
  ext u
  simp only [mem_prefixLanguage_iff, mem_twoSidedWordFollowerSet_iff, Set.mem_ofPred_eq,
    mem_biLanguage_iff]
  refine ⟨fun ⟨z, ⟨y, hy, hw, hz⟩, hpre⟩ ↦ ⟨y, hy, List.ext_getElem (by simp) fun k _ hk ↦ ?_⟩,
    fun ⟨y, hy, hwu⟩ ↦ ⟨fun n ↦ y ((w.length : ℤ) + (n : ℤ)), ⟨y, hy, fun i ↦ ?_, fun _ ↦ rfl⟩,
      List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩⟩
  · simp only [List.getElem_ofFn]; rcases lt_or_ge k w.length with hkw | hkw
    · rw [List.getElem_append_left hkw]; exact hw ⟨k, hkw⟩
    · rw [List.getElem_append_right hkw]
      have hju : k - w.length < u.length := by simp at hk; omega
      have hup : (prefixWord z u.length)[k - w.length]'(by simp [hju]) = u[k - w.length] := by
        simpa [hju] using congrArg (fun l : List A ↦ l[k - w.length]?) hpre
      rw [getElem_prefixWord] at hup; rw [← hup, ← hz (k - w.length)]
      exact congrArg y (by omega)
  · have hidx := eq_getElem_of_ofFn_eq hwu i.val (by simp; omega)
    rwa [List.getElem_append_left i.isLt] at hidx
  · rw [getElem_prefixWord]; have hjlen : j < u.length := by simpa using hj
    have hidx := eq_getElem_of_ofFn_eq hwu (w.length + j) (by simp [hjlen])
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at hidx
    simp only [Nat.add_sub_cancel_left] at hidx
    exact (congrArg y (Nat.cast_add w.length j).symm).trans hidx

/-- Over a finite discrete alphabet `A`, every two-sided word follower set of `Y : Subshift A ℤ`
is closed in `ℕ → A`. -/
theorem isClosed_twoSidedWordFollowerSet {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (Y : Subshift A ℤ) (w : List A) :
    IsClosed (twoSidedWordFollowerSet (Y : Set (ℤ → A)) w) := by
  let S : Set Y := ⋂ i : Fin w.length, (fun y : Y ↦ y.val (i.val : ℤ)) ⁻¹' {w[i.val]}
  have hS_closed : IsClosed S := isClosed_iInter fun i ↦
    (isClosed_discrete _).preimage ((continuous_apply (i.val : ℤ)).comp continuous_subtypeVal)
  let ρ : Y → (ℕ → A) := fun y n ↦ y.val ((w.length : ℤ) + (n : ℤ))
  have hρ_cont : Continuous ρ :=
    continuous_pi fun n ↦ (continuous_apply _).comp continuous_subtypeVal
  have heq : twoSidedWordFollowerSet (Y : Set (ℤ → A)) w = ρ '' S := Set.ext fun z ↦ by
    simp only [mem_twoSidedWordFollowerSet_iff, mem_image, S, mem_iInter, mem_preimage,
      mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨y, hy, hw, hz⟩ ↦ ⟨y, hy, hw, funext hz⟩,
      fun ⟨y, hy, hw, hz⟩ ↦ ⟨y, hy, hw, fun n ↦ congrFun hz n⟩⟩
  rw [heq]; exact (hS_closed.isCompact.image hρ_cont).isClosed

/-- Over a finite discrete alphabet `A`, two words have equal infinite-ray follower sets in
`Y : Subshift A ℤ` iff they have equal finite-word follower sets in `biLanguage Y`. -/
theorem twoSidedWordFollowerSet_eq_iff {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (Y : Subshift A ℤ) {w₁ w₂ : List A} :
    twoSidedWordFollowerSet (Y : Set (ℤ → A)) w₁ = twoSidedWordFollowerSet (Y : Set (ℤ → A)) w₂ ↔
      {u : List A | w₁ ++ u ∈ biLanguage (Y : Set (ℤ → A))} =
        {u : List A | w₂ ++ u ∈ biLanguage (Y : Set (ℤ → A))} := by
  rw [← prefixLanguage_twoSidedWordFollowerSet, ← prefixLanguage_twoSidedWordFollowerSet]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · exact mem_of_isClosed_of_forall_prefixWord_mem (isClosed_twoSidedWordFollowerSet Y w₂)
      fun k ↦ h ▸ prefixWord_mem_prefixLanguage hz k
  · exact mem_of_isClosed_of_forall_prefixWord_mem (isClosed_twoSidedWordFollowerSet Y w₁)
      fun k ↦ h.symm ▸ prefixWord_mem_prefixLanguage hz k

/-- On an essential finite labeled graph `H`, the two-sided word follower set of every nonempty
word `w` in `H.presentedShift` equals the union of `H.vertexFollowerSet v` over terminal vertices
`v` of walks in `H` labeled `w`. -/
theorem LabeledGraph.IsEssential.twoSidedWordFollowerSet_presentedShift_eq_biUnion
    {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [T2Space A] {H : LabeledGraph V E A} (hH : H.IsEssential)
    {w : List A} (hw : w ≠ []) :
    twoSidedWordFollowerSet (H.presentedShift : Set (ℤ → A)) w =
      ⋃ v ∈ {v : V | ∃ p : H.Walk w.length,
        p.label = w ∧ p.tgt (List.length_pos_iff.mpr hw) = v}, H.vertexFollowerSet v := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw; ext z
  simp only [mem_twoSidedWordFollowerSet_iff, SetLike.mem_coe,
    LabeledGraph.mem_presentedShift_iff, mem_iUnion, Set.mem_ofPred_eq,
    LabeledGraph.mem_vertexFollowerSet_iff]
  refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hwx, hzx⟩ ↦ ?_,
    fun ⟨v, ⟨p, hp_lbl, hp_tgt⟩, γ, hγ, hγ_src, hγ_lbl⟩ ↦ ?_⟩
  · let p : H.Walk w.length := LabeledGraph.Walk.ofEdgeShift hx 0 w.length
    have hp_lbl : p.label = w := List.ext_getElem (by simp) fun i _ hi ↦ by
      simpa [p, LabeledGraph.Walk.ofEdgeShift_def] using hwx ⟨i, hi⟩
    let γ : ℕ → E := fun n ↦ x ((w.length : ℤ) + (n : ℤ))
    have hγ : γ ∈ H.oneSidedShift := LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
      simpa [γ, Int.add_assoc] using
        LabeledGraph.mem_edgeShift_iff.mp hx ((w.length : ℤ) + (n : ℤ))
    have hsrc : H.src (γ 0) = p.tgt hlen := by
      have hstep := LabeledGraph.mem_edgeShift_iff.mp hx ((w.length - 1 : ℕ) : ℤ)
      rw [show ((w.length - 1 : ℕ) : ℤ) + 1 = (w.length : ℤ) by omega] at hstep
      simpa [γ, p] using hstep.symm
    exact ⟨p.tgt hlen, ⟨p, hp_lbl, rfl⟩, γ, hγ, hsrc, funext hzx⟩
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := hH.exists_mem_edgeShift_extending_walk p hlen
    let k : ℤ := ((w.length - 1 : ℕ) : ℤ)
    have hcompat : H.tgt (x₀ k) = H.src (γ 0) := by
      have hidx := hx₀_eq ⟨w.length - 1, Nat.sub_lt hlen Nat.one_pos⟩; dsimp only at hidx
      rw [hidx, ← LabeledGraph.Walk.tgt_apply p hlen, hp_tgt, hγ_src]
    let x : ℤ → E := LabeledGraph.glueRightRay x₀ k γ
    refine ⟨oneBlockCode H.label x, ⟨x, H.glueRightRay_mem_edgeShift hx₀ hγ hcompat, rfl⟩,
      fun i ↦ ?_, fun n ↦ ?_⟩
    · have hi_le : (i.val : ℤ) ≤ k := by dsimp [k]; omega
      simp only [oneBlockCode_apply, x, LabeledGraph.glueRightRay_of_le _ _ hi_le, hx₀_eq i]
      simpa [i.isLt] using congrArg (fun l : List A ↦ l[i.val]?) hp_lbl
    · have hk_add : (w.length : ℤ) + (n : ℤ) = k + 1 + (n : ℤ) := by dsimp [k]; omega
      simp only [oneBlockCode_apply, x, hk_add, LabeledGraph.glueRightRay_add_one_add_nat]
      exact congrFun hγ_lbl n

/-- For every two-sided sofic shift `Y` over a discrete alphabet `A`, the family of two-sided word
follower sets of nonempty admissible words of `Y` is finite. -/
theorem finite_twoSidedWordFollowerSet_range {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    {F : Set (ℕ → A) | ∃ w ∈ biLanguage (Y : Set (ℤ → A)),
      w ≠ [] ∧ twoSidedWordFollowerSet (Y : Set (ℤ → A)) w = F}.Finite := by
  obtain ⟨V, E, _, _, _, _, H, hH_ess, rfl⟩ :=
    Subshift.isSofic_iff_exists_essential_labeledGraph.mp hY
  refine (Set.finite_univ.image fun S : Set V ↦ ⋃ v ∈ S, H.vertexFollowerSet v).subset ?_
  rintro _ ⟨w, _, hw, rfl⟩
  exact ⟨{v : V | ∃ p : H.Walk w.length,
      p.label = w ∧ p.tgt (List.length_pos_iff.mpr hw) = v}, mem_univ _,
    (hH_ess.twoSidedWordFollowerSet_presentedShift_eq_biUnion hw).symm⟩
end WordFollowerProperties

section FollowerSetGraph
/-- Vertex carrier `{twoSidedWordFollowerSet Y w | w ∈ biLanguage Y, w ≠ []}` of
`followerSetGraph Y`. -/
@[expose] def FollowerSetVertex {A : Type u} (Y : Set (ℤ → A)) : Type u :=
  {F : Set (ℕ → A) // ∃ w ∈ biLanguage Y, w ≠ [] ∧ twoSidedWordFollowerSet Y w = F}

theorem followerSetVertex_def {A : Type u} (Y : Set (ℤ → A)) :
    FollowerSetVertex Y =
      {F : Set (ℕ → A) // ∃ w ∈ biLanguage Y, w ≠ [] ∧ twoSidedWordFollowerSet Y w = F} := by rfl

/-- Every vertex `U : FollowerSetVertex Y` is a nonempty subset of `ℕ → A`. -/
theorem FollowerSetVertex.nonempty_coe {A : Type u} {Y : Set (ℤ → A)} (U : FollowerSetVertex Y) :
    U.val.Nonempty := by
  obtain ⟨w, hw, _, hw_eq⟩ := U.property; rw [← hw_eq]
  exact twoSidedWordFollowerSet_nonempty_iff.mpr hw

/-- Directed edge `(src, label, tgt)` of `followerSetGraph Y` satisfying
`tgt.1 = seqLeftQuotient label src.1`. -/
@[ext] structure FollowerSetEdge {A : Type u} (Y : Set (ℤ → A)) : Type u where
  /-- Source follower-set vertex. -/
  src : FollowerSetVertex Y
  /-- Alphabet symbol labeling the edge. -/
  label : A
  /-- Target follower-set vertex. -/
  tgt : FollowerSetVertex Y
  /-- Quotient transition law `tgt.1 = seqLeftQuotient label src.1`. -/
  tgt_eq : tgt.val = seqLeftQuotient label src.val

/-- Discrete topology on `FollowerSetEdge Y`. -/
instance instTopologicalSpaceFollowerSetEdge {A : Type u} (Y : Set (ℤ → A)) :
    TopologicalSpace (FollowerSetEdge Y) := ⊥

/-- `FollowerSetEdge Y` carries the discrete topology. -/
instance instDiscreteTopologyFollowerSetEdge {A : Type u} (Y : Set (ℤ → A)) :
    DiscreteTopology (FollowerSetEdge Y) := ⟨rfl⟩

/-- When `A` and `FollowerSetVertex Y` are finite, `FollowerSetEdge Y` is finite. -/
instance instFiniteFollowerSetEdge {A : Type u} (Y : Set (ℤ → A)) [Finite A]
    [Finite (FollowerSetVertex Y)] : Finite (FollowerSetEdge Y) :=
  Finite.of_injective (fun e : FollowerSetEdge Y ↦ (e.src, e.label, e.tgt)) fun e₁ e₂ h ↦ by
    simp only [Prod.mk.injEq] at h; exact FollowerSetEdge.ext h.1 h.2.1 h.2.2

/-- The **two-sided follower-set graph** of `Y ⊆ ℤ → A` on follower sets of nonempty admissible
words, with transitions `U -a-> a⁻¹ U`. -/
def followerSetGraph {A : Type u} (Y : Set (ℤ → A)) :
    LabeledGraph (FollowerSetVertex Y) (FollowerSetEdge Y) A :=
  ⟨FollowerSetEdge.src, FollowerSetEdge.tgt, FollowerSetEdge.label⟩

theorem followerSetGraph_def {A : Type u} (Y : Set (ℤ → A)) :
    followerSetGraph Y = ⟨FollowerSetEdge.src, FollowerSetEdge.tgt, FollowerSetEdge.label⟩ := by
  rfl

@[simp, grind =] theorem followerSetGraph_src {A : Type u} (Y : Set (ℤ → A))
    (e : FollowerSetEdge Y) : (followerSetGraph Y).src e = e.src := by rfl

@[simp, grind =] theorem followerSetGraph_tgt {A : Type u} (Y : Set (ℤ → A))
    (e : FollowerSetEdge Y) : (followerSetGraph Y).tgt e = e.tgt := by rfl

@[simp, grind =] theorem followerSetGraph_label {A : Type u} (Y : Set (ℤ → A))
    (e : FollowerSetEdge Y) : (followerSetGraph Y).label e = e.label := by rfl

/-- `followerSetGraph Y` is unconditionally right-resolving. -/
theorem followerSetGraph_isRightResolving {A : Type u} (Y : Set (ℤ → A)) :
    (followerSetGraph Y).IsRightResolving := by
  rw [LabeledGraph.isRightResolving_iff]; intro e₁ e₂ hs hl
  simp only [followerSetGraph_src] at hs; simp only [followerSetGraph_label] at hl
  refine FollowerSetEdge.ext hs hl (Subtype.ext ?_)
  rw [e₁.tgt_eq, e₂.tgt_eq, hl, hs]

/-- `followerSetGraph Y` unconditionally has no sinks. -/
theorem followerSetGraph_hasNoSinks {A : Type u} (Y : Set (ℤ → A)) :
    (followerSetGraph Y).HasNoSinks := by
  rw [LabeledGraph.hasNoSinks_iff]; intro U
  obtain ⟨w, _, _, hwU⟩ := U.property; obtain ⟨z, hz⟩ := U.nonempty_coe
  have hshift : shift 1 z ∈ seqLeftQuotient (z 0) U.val :=
    mem_seqLeftQuotient_iff_exists_shift.mpr ⟨z, hz, rfl, rfl⟩
  have hwa_eq : twoSidedWordFollowerSet Y (w ++ [z 0]) = seqLeftQuotient (z 0) U.val := by
    rw [twoSidedWordFollowerSet_append_singleton, hwU]
  have hwa_mem : w ++ [z 0] ∈ biLanguage Y :=
    twoSidedWordFollowerSet_nonempty_iff.mp ⟨shift 1 z, hwa_eq ▸ hshift⟩
  let W : FollowerSetVertex Y := ⟨seqLeftQuotient (z 0) U.val, w ++ [z 0], hwa_mem, by simp, hwa_eq⟩
  exact ⟨⟨U, z 0, W, rfl⟩, by simp⟩

/-- Over a finite discrete alphabet `A`, every vertex `U` of `followerSetGraph Y` for a subshift
`Y : Subshift A ℤ` has vertex follower set equal to `U.1`. -/
@[simp, grind =] theorem vertexFollowerSet_followerSetGraph {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ) (U : FollowerSetVertex (Y : Set (ℤ → A))) :
    (followerSetGraph (Y : Set (ℤ → A))).vertexFollowerSet U = U.val := by
  obtain ⟨w, _, hw_ne, hwU⟩ := U.property
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨γ, hγ, hsrc0, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hz
    have hstep : ∀ k : ℕ, ((followerSetGraph (Y : Set (ℤ → A))).src (γ k)).val =
        wordSeqLeftQuotient (prefixWord z k) U.val := fun k ↦ by
      induction k with
      | zero => rw [hsrc0, prefixWord_zero, wordSeqLeftQuotient_nil]
      | succ k ih =>
        have hadj := (LabeledGraph.mem_oneSidedShift_iff.mp hγ k).symm
        rw [hadj, followerSetGraph_tgt, (γ k).tgt_eq, ← followerSetGraph_src, ih,
          show (γ k).label = z k by simpa using congrFun hlbl k, prefixWord_succ,
          wordSeqLeftQuotient_append, wordSeqLeftQuotient_singleton]
    rw [← hwU]
    refine mem_of_isClosed_of_forall_prefixWord_mem (isClosed_twoSidedWordFollowerSet Y w)
      fun k ↦ ?_
    obtain ⟨η, hη⟩ := ((followerSetGraph (Y : Set (ℤ → A))).src (γ k)).nonempty_coe
    rw [hstep k, mem_wordSeqLeftQuotient_iff, ← hwU] at hη
    refine ⟨PiNat.prependWord (prefixWord z k) η, hη, List.ext_getElem (by simp) fun i hi _ ↦ ?_⟩
    rw [getElem_prefixWord, PiNat.prependWord_apply_of_lt (by simpa using hi), getElem_prefixWord]
  · have hmem_k : ∀ k : ℕ,
        shift k z ∈ twoSidedWordFollowerSet (Y : Set (ℤ → A)) (w ++ prefixWord z k) := fun k ↦ by
      rw [twoSidedWordFollowerSet_append, hwU, mem_wordSeqLeftQuotient_iff]
      have hshift_eq : shift k z = fun n ↦ z ((prefixWord z k).length + n) :=
        funext fun n ↦ by simp [shift_apply]
      have hprep : PiNat.prependWord (prefixWord z k) (shift k z) = z := by
        rw [hshift_eq]; exact PiNat.prependWord_eq_self fun i hi ↦ by rw [getElem_prefixWord]
      rwa [hprep]
    let Vseq : ℕ → FollowerSetVertex (Y : Set (ℤ → A)) := fun k ↦
      ⟨twoSidedWordFollowerSet (Y : Set (ℤ → A)) (w ++ prefixWord z k), w ++ prefixWord z k,
        twoSidedWordFollowerSet_nonempty_iff.mp ⟨shift k z, hmem_k k⟩, by simp [hw_ne], rfl⟩
    have htrans : ∀ k : ℕ, (Vseq (k + 1)).val = seqLeftQuotient (z k) (Vseq k).val := fun k ↦ by
      dsimp only [Vseq]
      rw [prefixWord_succ, ← List.append_assoc, twoSidedWordFollowerSet_append_singleton]
    let γ : ℕ → FollowerSetEdge (Y : Set (ℤ → A)) := fun k ↦ ⟨Vseq k, z k, Vseq (k + 1), htrans k⟩
    refine LabeledGraph.mem_vertexFollowerSet_iff.mpr
      ⟨γ, LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ by simp [γ], ?_,
        funext fun _ ↦ by simp [γ]⟩
    rw [followerSetGraph_src]; refine Subtype.ext ?_
    dsimp only [γ, Vseq]; rwa [prefixWord_zero, List.append_nil]

/-- Over a finite discrete alphabet `A`, `followerSetGraph Y` is follower-separated for every
two-sided subshift `Y : Subshift A ℤ`. -/
theorem followerSetGraph_isFollowerSeparated {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ) :
    (followerSetGraph (Y : Set (ℤ → A))).IsFollowerSeparated := by
  rw [LabeledGraph.isFollowerSeparated_iff]; intro U₁ U₂ h
  rw [vertexFollowerSet_followerSetGraph Y, vertexFollowerSet_followerSetGraph Y] at h
  exact Subtype.ext h

/-- For a two-sided sofic shift `Y` over a discrete alphabet, `FollowerSetVertex Y` is finite. -/
theorem Subshift.IsSofic.finite_followerSetVertex {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    Finite (FollowerSetVertex (Y : Set (ℤ → A))) :=
  (finite_twoSidedWordFollowerSet_range hY).to_subtype

/-- For a two-sided sofic shift `Y` over a finite discrete alphabet, `FollowerSetEdge Y` is
finite. -/
theorem Subshift.IsSofic.finite_followerSetEdge {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    Finite (FollowerSetEdge (Y : Set (ℤ → A))) := by
  have _ : Finite (FollowerSetVertex (Y : Set (ℤ → A))) := hY.finite_followerSetVertex
  infer_instance

private theorem exists_stabilize_of_antitone_followerSetVertex {A : Type u} {Y : Set (ℤ → A)}
    [Finite (FollowerSetVertex Y)] (f : ℕ → FollowerSetVertex Y)
    (hanti : Antitone fun n ↦ (f n).val) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N := by
  by_contra! hnot; choose next hle hne using hnot
  let seq : ℕ → ℕ := fun r ↦ Nat.recOn r 0 fun _ m ↦ next m
  have hstrict : StrictAnti fun r ↦ (f (seq r)).val := strictAnti_nat_of_succ_lt fun r ↦
    lt_of_le_of_ne (hanti (hle (seq r))) (mt Subtype.ext (hne (seq r)))
  exact not_injective_infinite_finite (fun r ↦ f (seq r)) fun _ _ heq ↦
    hstrict.injective (congrArg Subtype.val heq)

/-- Over a finite discrete alphabet `A`, whenever `FollowerSetVertex Y` is finite for a two-sided
subshift `Y : Subshift A ℤ`, `followerSetGraph Y` presents `Y`. -/
@[simp, grind =] theorem presentedShift_followerSetGraph {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ)
    [Finite (FollowerSetVertex (Y : Set (ℤ → A)))] :
    (followerSetGraph (Y : Set (ℤ → A))).presentedShift = Y := by
  let S : Set (ℤ → A) := (Y : Set (ℤ → A))
  refine le_antisymm (Subshift.le_iff_biLanguage_subset.mpr fun u hu ↦ ?_) fun y hy ↦ ?_
  · rcases eq_or_ne u [] with rfl | hu_ne
    · obtain ⟨y₀, hy₀⟩ := nil_mem_biLanguage_iff.mp hu
      obtain ⟨z, _, _⟩ := LabeledGraph.mem_presentedShift_iff.mp hy₀
      obtain ⟨w, hw, _, _⟩ := (z 0).src.property; obtain ⟨y₁, hy₁, _⟩ := mem_biLanguage_iff.mp hw
      exact nil_mem_biLanguage_iff.mpr ⟨y₁, hy₁⟩
    · obtain ⟨_, hyu, hzu⟩ := mem_biLanguage_iff.mp hu
      obtain ⟨z, hz, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hyu
      let p : (followerSetGraph S).Walk u.length := LabeledGraph.Walk.ofEdgeShift hz 0 u.length
      have hlen : 0 < u.length := List.length_pos_iff.mpr hu_ne
      let ap : (followerSetGraph S).AnchoredWalk (p.src hlen) (p.tgt hlen) u.length :=
        ⟨p, fun _ ↦ rfl, fun _ ↦ rfl, fun h0 ↦ absurd h0 hlen.ne'⟩
      have hquot := (followerSetGraph_isRightResolving S).wordSeqLeftQuotient_vertexFollowerSet ap
      rw [vertexFollowerSet_followerSetGraph Y, vertexFollowerSet_followerSetGraph Y,
        show ap.toWalk.label = u by simpa [ap, p, LabeledGraph.Walk.label_def] using hzu] at hquot
      obtain ⟨w, _, _, hw_eq⟩ := (p.src hlen).property
      have hwu_eq : twoSidedWordFollowerSet S (w ++ u) = (p.tgt hlen).val := by
        rw [twoSidedWordFollowerSet_append, hw_eq, hquot]
      obtain ⟨y₁, hy₁, hwu⟩ := mem_biLanguage_iff.mp <|
        twoSidedWordFollowerSet_nonempty_iff.mp (hwu_eq ▸ (p.tgt hlen).nonempty_coe)
      refine mem_biLanguage_iff.mpr
        ⟨shift (w.length : ℤ) y₁, Y.mapsTo _ hy₁, List.ext_getElem (by simp) fun i _ hi ↦ ?_⟩
      simp only [List.getElem_ofFn, shift_apply]
      have hidx := eq_getElem_of_ofFn_eq hwu (w.length + i) (by simp [hi])
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at hidx
      simp only [Nat.add_sub_cancel_left] at hidx
      exact (congrArg y₁ (Nat.cast_add w.length i).symm).trans hidx
  · let suffWord : ℤ → ℕ → List A := fun k n ↦
      List.ofFn fun i : Fin (n + 1) ↦ y (k - ((n + 1 : ℕ) : ℤ) + (i.val : ℤ))
    have hsuff_mem : ∀ (k : ℤ) (n : ℕ), suffWord k n ∈ biLanguage S := fun k n ↦
      mem_biLanguage_iff.mpr
        ⟨shift (k - ((n + 1 : ℕ) : ℤ)) y, Y.mapsTo _ hy, by simp [suffWord, shift_apply]⟩
    let Vseq : ℤ → ℕ → FollowerSetVertex S := fun k n ↦
      ⟨twoSidedWordFollowerSet S (suffWord k n), suffWord k n, hsuff_mem k n,
        by simp [suffWord], rfl⟩
    have hcons : ∀ (k : ℤ) (n : ℕ),
        suffWord k (n + 1) = [y (k - ((n + 2 : ℕ) : ℤ))] ++ suffWord k n := fun k n ↦ by
      refine List.ext_getElem (by simp [suffWord]) fun i hi _ ↦ ?_
      simp only [suffWord, List.length_ofFn] at hi
      rcases i with _ | j
      · simp only [suffWord, List.getElem_ofFn, List.singleton_append, List.getElem_cons_zero]
        exact congrArg y (by omega)
      · simp only [suffWord, List.getElem_ofFn, List.singleton_append, List.getElem_cons_succ]
        exact congrArg y (by omega)
    have hanti : ∀ k : ℤ, Antitone fun n ↦ (Vseq k n).val := fun k ↦
      antitone_nat_of_succ_le fun n ↦ by
        dsimp only [Vseq]; rw [hcons k n]
        exact twoSidedWordFollowerSet_append_subset_right Y.mapsTo _ _
    choose stab hstab using fun k : ℤ ↦
      exists_stabilize_of_antitone_followerSetVertex (Vseq k) (hanti k)
    let U : ℤ → FollowerSetVertex S := fun k ↦ Vseq k (stab k)
    have hstep_suff : ∀ (k : ℤ) (M : ℕ),
        suffWord (k + 1) (M + 1) = suffWord k M ++ [y k] := fun k M ↦ by
      refine List.ext_getElem (by simp [suffWord]) fun i hi _ ↦ ?_
      simp only [suffWord, List.length_ofFn] at hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · rw [List.getElem_append_left (by simpa [suffWord] using hlt)]
        simp only [suffWord, List.getElem_ofFn]; exact congrArg y (by omega)
      · rw [List.getElem_append_right (by simp [suffWord])]
        simp only [suffWord, List.length_ofFn, Nat.sub_self, List.getElem_singleton,
          List.getElem_ofFn]
        exact congrArg y (by omega)
    have htrans : ∀ k : ℤ, (U (k + 1)).val = seqLeftQuotient (y k) (U k).val := fun k ↦ by
      let M : ℕ := max (stab k) (stab (k + 1))
      have hUk : U k = Vseq k M := (hstab k M (le_max_left _ _)).symm
      have hUk1 : U (k + 1) = Vseq (k + 1) (M + 1) :=
        (hstab (k + 1) (M + 1) ((le_max_right _ _).trans (Nat.le_succ M))).symm
      rw [hUk, hUk1]; dsimp only [Vseq]
      rw [hstep_suff k M, twoSidedWordFollowerSet_append_singleton]
    let x : ℤ → FollowerSetEdge S := fun k ↦ ⟨U k, y k, U (k + 1), htrans k⟩
    exact LabeledGraph.mem_presentedShift_iff.mpr
      ⟨x, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp [x], funext fun _ ↦ by simp [x]⟩

/-- Every two-sided sofic shift `Y` over a finite discrete alphabet `A` is presented by its
two-sided follower-set graph. -/
theorem Subshift.IsSofic.presentedShift_followerSetGraph_eq {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    @LabeledGraph.presentedShift _ _ _ _ _ hY.finite_followerSetEdge _ _
      (followerSetGraph (Y : Set (ℤ → A))) = Y := by
  have _ : Finite (FollowerSetVertex (Y : Set (ℤ → A))) := hY.finite_followerSetVertex
  exact presentedShift_followerSetGraph Y

/-- Over a finite discrete alphabet `A`, a two-sided subshift `Y : Subshift A ℤ` is sofic if and
only if its nonempty-word follower-set vertex space `FollowerSetVertex Y` is finite. -/
theorem Subshift.isSofic_iff_finite_followerSetVertex {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} :
    Y.IsSofic ↔ Finite (FollowerSetVertex (Y : Set (ℤ → A))) :=
  ⟨Subshift.IsSofic.finite_followerSetVertex, fun _ ↦
    presentedShift_followerSetGraph Y ▸
      (followerSetGraph (Y : Set (ℤ → A))).presentedShift_isSofic⟩
end FollowerSetGraph

/-! ### 3. Concrete benchmark witness: redundant presentation of the binary full shift -/

section RedundantWitness
/-- Redundant `2`-vertex, `4`-edge right-resolving presentation of the full binary shift over
`Bool`, with edges `(v, a) : Bool × Bool` from `v` to `a` carrying label `a`. -/
def redundantFullShiftGraph : LabeledGraph Bool (Bool × Bool) Bool :=
  ⟨Prod.fst, Prod.snd, Prod.snd⟩

theorem redundantFullShiftGraph_def :
    redundantFullShiftGraph = ⟨Prod.fst, Prod.snd, Prod.snd⟩ := by rfl

@[simp, grind =] theorem redundantFullShiftGraph_src (p : Bool × Bool) :
    redundantFullShiftGraph.src p = p.1 := by rfl

@[simp, grind =] theorem redundantFullShiftGraph_tgt (p : Bool × Bool) :
    redundantFullShiftGraph.tgt p = p.2 := by rfl

@[simp, grind =] theorem redundantFullShiftGraph_label (p : Bool × Bool) :
    redundantFullShiftGraph.label p = p.2 := by rfl

/-- `redundantFullShiftGraph` is essential (neither sinks nor sources). -/
theorem redundantFullShiftGraph_isEssential : redundantFullShiftGraph.IsEssential := by
  rw [LabeledGraph.isEssential_iff, LabeledGraph.hasNoSinks_iff, LabeledGraph.hasNoSources_iff]
  exact ⟨fun v ↦ ⟨(v, false), by simp⟩, fun v ↦ ⟨(false, v), by simp⟩⟩

/-- `redundantFullShiftGraph` is right-resolving. -/
theorem redundantFullShiftGraph_isRightResolving : redundantFullShiftGraph.IsRightResolving := by
  rw [LabeledGraph.isRightResolving_iff]; intro e₁ e₂ hs hl
  exact Prod.ext (by simpa using hs) (by simpa using hl)

/-- Both vertices of `redundantFullShiftGraph` have follower set `univ : Set (ℕ → Bool)`. -/
@[simp] theorem vertexFollowerSet_redundantFullShiftGraph (v : Bool) :
    redundantFullShiftGraph.vertexFollowerSet v = univ := by
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  let γ : ℕ → Bool × Bool := fun n ↦ match n with | 0 => (v, y 0) | k + 1 => (y k, y (k + 1))
  refine LabeledGraph.mem_vertexFollowerSet_iff.mpr
    ⟨γ, LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ ?_, by simp [γ], funext fun n ↦ ?_⟩
  · cases n <;> simp [γ]
  · cases n <;> simp [γ]

/-- `redundantFullShiftGraph` is not follower-separated (`f(false) = f(true)`). -/
theorem not_redundantFullShiftGraph_isFollowerSeparated :
    ¬ redundantFullShiftGraph.IsFollowerSeparated := fun hsep ↦
  Bool.false_ne_true <| LabeledGraph.isFollowerSeparated_iff.mp hsep <| by simp

/-- `redundantFullShiftGraph` presents the full two-sided binary shift `⊤ : Subshift Bool ℤ`. -/
@[simp] theorem presentedShift_redundantFullShiftGraph :
    redundantFullShiftGraph.presentedShift = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ LabeledGraph.mem_presentedShift_iff.mpr
    ⟨fun n ↦ (y (n - 1), y n), LabeledGraph.mem_edgeShift_iff.mpr fun n ↦ ?_, rfl⟩
  simp

/-- Follower-set merging collapses the `2` vertices of `redundantFullShiftGraph` to `1` vertex. -/
theorem natCard_mergedVertex_redundantFullShiftGraph :
    Nat.card (MergedVertex redundantFullShiftGraph) = 1 := by
  have _ : Unique (MergedVertex redundantFullShiftGraph) :=
    { default := redundantFullShiftGraph.toMergedVertex false
      uniq := fun U ↦ by
        obtain ⟨v, rfl⟩ := redundantFullShiftGraph.toMergedVertex_surjective U
        exact LabeledGraph.toMergedVertex_eq_iff.mpr (by simp) }
  exact Nat.card_unique

/-- Follower-set merging collapses the `4` edges of `redundantFullShiftGraph` to `2` self-loops,
while yielding a follower-separated presentation of `⊤ : Subshift Bool ℤ`. -/
theorem natCard_mergedEdge_redundantFullShiftGraph :
    Nat.card (MergedEdge redundantFullShiftGraph) = 2 ∧
      (mergedGraph redundantFullShiftGraph).IsFollowerSeparated ∧
      (mergedGraph redundantFullShiftGraph).presentedShift = ⊤ := by
  let u₀ : MergedVertex redundantFullShiftGraph := redundantFullShiftGraph.toMergedVertex false
  have hu : ∀ U : MergedVertex redundantFullShiftGraph, U = u₀ := fun U ↦ by
    obtain ⟨v, rfl⟩ := redundantFullShiftGraph.toMergedVertex_surjective U
    exact LabeledGraph.toMergedVertex_eq_iff.mpr (by simp)
  let edgeEquivBool : MergedEdge redundantFullShiftGraph ≃ Bool :=
    { toFun := MergedEdge.label
      invFun := fun a ↦ (mergedGraphHom redundantFullShiftGraph).edgeMap (false, a)
      left_inv := fun e ↦ MergedEdge.ext
        (by rw [mergedGraphHom_edgeMap_src]; exact (hu e.src).symm)
        (by simp)
        (by rw [mergedGraphHom_edgeMap_tgt]; exact (hu _).trans (hu e.tgt).symm)
      right_inv := fun _ ↦ by simp }
  refine ⟨(Nat.card_congr edgeEquivBool).trans (by simp),
    mergedGraph_isFollowerSeparated redundantFullShiftGraph_isRightResolving
      redundantFullShiftGraph_isEssential.hasNoSinks,
    (presentedShift_mergedGraph redundantFullShiftGraph_isRightResolving
      redundantFullShiftGraph_isEssential.hasNoSinks).trans
      presentedShift_redundantFullShiftGraph⟩
end RedundantWitness

end SymbolicDynamics.FullShift
