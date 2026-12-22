module

public import PaperLib.Topology.Connected.TopologicalGraph

/-!
# Topological Trees, Subtrees, and Complement Connected Components

Building on `PaperLib.Topology.Connected.TopologicalGraph` (which defines
`TopologicalSpace.IsTopologicalTree` and proves `IsTopologicalArc.isTopologicalTree`), this module
develops the structural theory of topological trees:

1. **Non-cut-point characterization of endpoints**: on every topological graph `G`, removing an
   intrinsic endpoint `x ∈ endPoints G` leaves `{x}ᶜ` connected; on every topological tree `T`,
   `x ∈ endPoints T ↔ IsConnected ({x}ᶜ : Set T)`.
2. **Arc-convexity and the subtree theorem**: every preconnected subset `K ⊆ T` contains the unique
   arc between any two points of `K`, and every nontrivial continuum `P ⊆ T` is a topological tree
   in the subspace topology.
3. **Complement component families and endpoint cardinality bounds**
   (`TopologicalSpace.complComponents`,
   `TopologicalSpace.connectedComponentsEquivComplComponents`): for every continuum `P ⊆ T`, every
   connected component of `Pᶜ` meets `endPoints T`, yielding `2 ≤ Nat.card (endPoints T)` and
   finiteness and `|End(T)|` upper bounds on `complComponents P` and `ConnectedComponents ↥(Pᶜ)`.

## Main declarations

- `complComponents`, `connectedComponentsEquivComplComponents`: family of connected components of
  `Pᶜ` and its canonical equivalence with `ConnectedComponents ↥(Pᶜ)`.
- `IsTopologicalGraph.isConnected_compl_of_mem_endPoints`,
  `IsTopologicalTree.mem_endPoints_iff_isConnected_compl`: non-cut-point characterization of
  endpoints on topological trees.
- `IsTopologicalTree.subset_of_isArcBetween_of_isPreconnected`: arc-convexity of preconnected sets
  in topological trees.
- `IsTopologicalTree.of_isContinuum`, `IsTopologicalTree.of_isContinuum_nontrivial`: nontrivial
  subcontinua of topological trees are topological trees.
- `IsTopologicalTree.nonempty_inter_endPoints_connectedComponentIn_compl`,
  `IsTopologicalTree.two_le_card_endPoints`,
  `IsTopologicalTree.encard_complComponents_le_endPoints`,
  `IsTopologicalTree.complComponents_finite`, `IsTopologicalTree.card_complComponents_le_endPoints`,
  `IsTopologicalTree.finite_connectedComponents_compl`,
  `IsTopologicalTree.card_connectedComponents_compl_le_endPoints`: complement component endpoint
  property and cardinality bounds.

## Axioms

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace TopologicalSpace

section EndpointsOfTrees

open Set Function

variable {X : Type*} [TopologicalSpace X]

/-- On any topological graph `X`, removing an intrinsic endpoint `x ∈ endPoints X` leaves `{x}ᶜ`
connected. -/
theorem IsTopologicalGraph.isConnected_compl_of_mem_endPoints (hX : IsTopologicalGraph X)
    {x : X} (hx : x ∈ endPoints X) : IsConnected ({x}ᶜ : Set X) := by
  have : Nontrivial X := hX.nontrivial
  have : T2Space X := hX.t2Space
  obtain ⟨y₀, hy₀⟩ := exists_ne x
  refine ⟨⟨y₀, hy₀⟩, isPreconnected_of_forall y₀ fun y hy ↦ ?_⟩
  have hyx : y ≠ x := hy
  by_cases hyy₀ : y = y₀
  · subst hyy₀
    exact ⟨{y}, singleton_subset_iff.mpr hy, rfl, rfl, isPreconnected_singleton⟩
  · obtain ⟨A, hA⟩ := hX.exists_isArcBetween (Ne.symm hyy₀)
    have hx_not_A : x ∉ A := fun hxA ↦ by
      obtain ⟨A₁, A₂, h₁, h₂, _, hinter⟩ := hA.exists_split hxA hy₀.symm hyx.symm
      exact notMem_endPoints_of_inter_eq_singleton h₁.isContinuum.isPreconnected
        h₂.isContinuum.isPreconnected hinter
        ⟨y₀, h₁.fst_mem, hy₀⟩ ⟨y, h₂.snd_mem, hyx⟩ hx
    exact ⟨A, fun _ hzA hzx ↦ hx_not_A (hzx ▸ hzA), hA.fst_mem, hA.snd_mem,
      hA.isContinuum.isPreconnected⟩

/-- Non-cut-point characterization of endpoints on a topological tree: for any topological tree `X`
and `x : X`, `x ∈ endPoints X` if and only if `{x}ᶜ` is connected. -/
theorem IsTopologicalTree.mem_endPoints_iff_isConnected_compl (hX : IsTopologicalTree X) (x : X) :
    x ∈ endPoints X ↔ IsConnected ({x}ᶜ : Set X) := by
  refine ⟨hX.isTopologicalGraph.isConnected_compl_of_mem_endPoints, fun hc ↦ ?_⟩
  by_contra hx_not
  have : T2Space X := hX.t2Space
  obtain ⟨n, e, he⟩ := (isTopologicalGraph_iff.mp hX.isTopologicalGraph).2.2.2
  obtain ⟨hcov, he_arc, he_inter⟩ := isGraphDecomposition_iff.mp he
  have hex_wedge : ∃ (A₁ A₂ : Set X) (q₁ p₂ : X),
      IsArcBetween A₁ q₁ x ∧ IsArcBetween A₂ x p₂ ∧ A₁ ∩ A₂ = {x} := by
    by_cases hx_vert : x ∈ graphVertexSet e
    · obtain ⟨i, hxi_end⟩ := mem_graphVertexSet_iff.mp hx_vert
      have hnot_uniq : ∃ j, j ≠ i ∧ x ∈ e j := by
        by_contra h_all; push Not at h_all
        exact hx_not (he.mem_endPoints_of_unique_edge hxi_end h_all)
      obtain ⟨j, hji, hxj⟩ := hnot_uniq
      have hxj_end : x ∈ subEndPoints (e j) :=
        (he_inter i j hji.symm ⟨subEndPoints_subset hxi_end, hxj⟩).2
      obtain ⟨u₁, v₁, _, harc_i, hend_i⟩ := (he_arc i).exists_isArcBetween
      have harc_ix : ∃ p₁, IsArcBetween (e i) p₁ x := by
        rw [hend_i] at hxi_end
        rcases hxi_end with rfl | h_eq
        · exact ⟨v₁, harc_i.symm⟩
        · exact ⟨u₁, (mem_singleton_iff.mp h_eq) ▸ harc_i⟩
      obtain ⟨p₁, harc_1⟩ := harc_ix
      have hend_i' : subEndPoints (e i) = {p₁, x} := harc_1.subEndPoints_eq
      obtain ⟨f₁, hf₁, hrng₁, h₁0, h₁1⟩ := isArcBetween_iff.mp harc_1
      obtain ⟨u₂, v₂, _, harc_j, hend_j⟩ := (he_arc j).exists_isArcBetween
      have harc_xj : ∃ p₂, IsArcBetween (e j) x p₂ := by
        rw [hend_j] at hxj_end
        rcases hxj_end with rfl | h_eq
        · exact ⟨v₂, harc_j⟩
        · exact ⟨u₂, (mem_singleton_iff.mp h_eq) ▸ harc_j.symm⟩
      obtain ⟨p₂, harc_2⟩ := harc_xj
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have hhalf_lt : half < (1 : unitInterval) :=
        Subtype.coe_lt_coe.mp (by dsimp [half]; norm_num)
      have hhalf_pos : (0 : unitInterval) < half :=
        Subtype.coe_lt_coe.mp (by dsimp [half]; norm_num)
      have hsub1 : IsArcBetween (f₁ '' Icc half 1) (f₁ half) x :=
        h₁1 ▸ IsArcBetween.subarc hf₁ hhalf_lt
      refine ⟨f₁ '' Icc half 1, e j, f₁ half, p₂, hsub1, harc_2, Subset.antisymm ?_ ?_⟩
      · rintro z ⟨⟨s, hs, rfl⟩, hzj⟩
        have hz_sub : f₁ s ∈ subEndPoints (e i) :=
          (he_inter i j hji.symm ⟨hrng₁ ▸ mem_range_self s, hzj⟩).1
        rw [hend_i', mem_insert_iff, mem_singleton_iff] at hz_sub
        rcases hz_sub with hfp₁ | hfx
        · exact ((hhalf_pos.trans_le hs.1).ne' (hf₁.injective (hfp₁.trans h₁0.symm))).elim
        · exact mem_singleton_iff.mpr hfx
      · exact singleton_subset_iff.mpr ⟨hsub1.snd_mem, harc_2.fst_mem⟩
    · have hx_int : x ∈ ⋃ i, arcOpenInterior (e i) := he.compl_graphVertexSet_eq_iUnion ▸ hx_vert
      obtain ⟨i, hxi_int⟩ := mem_iUnion.mp hx_int
      obtain ⟨hxi, hxi_not_end⟩ := mem_arcOpenInterior_iff.mp hxi_int
      obtain ⟨u, v, _, harc, hend⟩ := (he_arc i).exists_isArcBetween
      rw [hend, mem_insert_iff, mem_singleton_iff, not_or] at hxi_not_end
      obtain ⟨A₁, A₂, h₁, h₂, _, hinter⟩ := harc.exists_split hxi hxi_not_end.1 hxi_not_end.2
      exact ⟨A₁, A₂, u, v, h₁, h₂, hinter⟩
  obtain ⟨A₁, A₂, q₁, p₂, h₁, h₂, hinter⟩ := hex_wedge
  have hunion : IsArcBetween (A₁ ∪ A₂) q₁ p₂ := h₁.union h₂ hinter
  obtain ⟨B, hB_sub, hB⟩ :=
    hX.isTopologicalGraph.exists_isArcBetween_of_isOpen_isConnected isClosed_singleton.isOpen_compl
      hc h₁.ne h₂.ne.symm hunion.ne
  have hAB : A₁ ∪ A₂ = B := hX.eq_of_isArcBetween hunion hB
  exact hB_sub (hAB ▸ Or.inl h₁.snd_mem) rfl

end EndpointsOfTrees

section SubtreesAndComplementComponents

open Set Function

variable {T : Type*} [TopologicalSpace T]

/-- Arc-convexity in topological trees: if `K ⊆ T` is preconnected, `x, y ∈ K`, and `A` is an arc
in `T` between `x` and `y`, then `A ⊆ K`. -/
theorem IsTopologicalTree.subset_of_isArcBetween_of_isPreconnected (hT : IsTopologicalTree T)
    {K A : Set T} {x y : T} (hK : IsPreconnected K) (hxK : x ∈ K) (hyK : y ∈ K)
    (hA : IsArcBetween A x y) : A ⊆ K := by
  have : T2Space T := hT.t2Space
  have : LocallyConnectedSpace T := hT.locallyConnectedSpace
  intro z hzA
  by_contra hz_not_K
  have hzx : z ≠ x := fun h ↦ hz_not_K (h ▸ hxK)
  have hzy : z ≠ y := fun h ↦ hz_not_K (h ▸ hyK)
  have hzc_open : IsOpen ({z}ᶜ : Set T) := isClosed_singleton.isOpen_compl
  let Ω : Set T := connectedComponentIn ({z}ᶜ) x
  have hΩ_open : IsOpen Ω := hzc_open.connectedComponentIn
  have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.mpr hzx.symm
  have hΩ'_eq : ({z}ᶜ : Set T) \ Ω =
      ⋃ w ∈ ({z}ᶜ : Set T) \ Ω, connectedComponentIn ({z}ᶜ) w := by
    ext u; simp only [mem_sdiff, mem_iUnion, exists_prop]
    refine ⟨fun hu ↦ ⟨u, hu, mem_connectedComponentIn hu.1⟩, ?_⟩
    rintro ⟨w, hw, huw⟩
    refine ⟨connectedComponentIn_subset ({z}ᶜ) w huw, fun huΩ ↦ hw.2 ?_⟩
    dsimp only [Ω] at huΩ ⊢
    rw [connectedComponentIn_eq huΩ, ← connectedComponentIn_eq huw]
    exact mem_connectedComponentIn hw.1
  have hΩ'_open : IsOpen (({z}ᶜ : Set T) \ Ω) :=
    hΩ'_eq ▸ isOpen_biUnion fun _ _ ↦ hzc_open.connectedComponentIn
  have hy_not_Ω : y ∉ Ω := fun hyΩ ↦ by
    obtain ⟨B, hBΩ, hB⟩ :=
      hT.isTopologicalGraph.exists_isArcBetween_of_isOpen_isConnected hΩ_open hΩ_conn
        (mem_connectedComponentIn hzx.symm) hyΩ hA.ne
    have hBA : B = A := hT.eq_of_isArcBetween hB hA
    exact connectedComponentIn_subset ({z}ᶜ) x (hBΩ (hBA.symm ▸ hzA)) rfl
  have hK_sub : K ⊆ Ω ∪ (({z}ᶜ : Set T) \ Ω) := fun w hwK ↦ by
    have hwz : w ∈ ({z}ᶜ : Set T) := fun h ↦ hz_not_K ((mem_singleton_iff.mp h) ▸ hwK)
    exact by_cases (fun hwΩ : w ∈ Ω ↦ Or.inl hwΩ) fun hwΩ ↦ Or.inr ⟨hwz, hwΩ⟩
  obtain ⟨w, -, hwΩ, hw_notΩ⟩ := hK Ω (({z}ᶜ : Set T) \ Ω) hΩ_open hΩ'_open hK_sub
    ⟨x, hxK, mem_connectedComponentIn hzx.symm⟩ ⟨y, hyK, hzy.symm, hy_not_Ω⟩
  exact hw_notΩ.2 hwΩ

/-- Every nontrivial continuum `P ⊆ T` (`[Nontrivial P]`) in a topological tree `T` is itself a
topological tree under the subspace topology. -/
theorem IsTopologicalTree.of_isContinuum (hT : IsTopologicalTree T) {P : Set T}
    (hP : IsContinuum P) [Nontrivial P] : IsTopologicalTree P := by
  have : T2Space T := hT.t2Space
  have hP_comp : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  have hP_conn : ConnectedSpace P := isConnected_iff_connectedSpace.mp hP.isConnected
  have hval_emb : Topology.IsEmbedding (Subtype.val : P → T) := Topology.IsEmbedding.subtypeVal
  obtain ⟨n, e, he⟩ := (isTopologicalGraph_iff.mp hT.isTopologicalGraph).2.2.2
  obtain ⟨hcov, he_arc, he_inter⟩ := isGraphDecomposition_iff.mp he
  have hPe_cont : ∀ i : Fin n, (P ∩ e i).Nontrivial → IsContinuum (P ∩ e i) := by
    rintro i ⟨p, hp, _, _, _⟩
    have hPe_comp : IsCompact (P ∩ e i) := hP.isCompact.inter_right (he_arc i).isContinuum.isClosed
    have he_tree : IsTopologicalTree (e i) := (he_arc i).isTopologicalTree
    have hPe_pre : IsPreconnected (P ∩ e i) := isPreconnected_of_forall p fun q hq ↦ by
      by_cases hqp : q = p
      · subst hqp; exact ⟨{q}, singleton_subset_iff.mpr hq, rfl, rfl, isPreconnected_singleton⟩
      · have hp_ei : (⟨p, hp.2⟩ : e i) ≠ ⟨q, hq.2⟩ := fun h ↦ hqp (congrArg Subtype.val h).symm
        obtain ⟨B₀, hB₀⟩ := he_tree.isTopologicalGraph.exists_isArcBetween hp_ei
        have hB : IsArcBetween (Subtype.val '' B₀) p q :=
          hB₀.image_of_isEmbedding Topology.IsEmbedding.subtypeVal
        have hB_sub_P : Subtype.val '' B₀ ⊆ P :=
          hT.subset_of_isArcBetween_of_isPreconnected hP.isPreconnected hp.1 hq.1 hB
        have hB_sub_ei : Subtype.val '' B₀ ⊆ e i := by rintro _ ⟨z, _, rfl⟩; exact z.property
        exact ⟨Subtype.val '' B₀, subset_inter hB_sub_P hB_sub_ei, hB.fst_mem, hB.snd_mem,
          hB.isContinuum.isPreconnected⟩
    exact isContinuum_iff.mpr ⟨⟨p, hp⟩, hPe_comp, ⟨p, hp⟩, hPe_pre⟩
  have hP_cover : (⋃ i ∈ {i : Fin n | (P ∩ e i).Nontrivial}, (P ∩ e i)) = P := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left) fun z hzP ↦ ?_
    obtain ⟨w_sub, hw_ne⟩ := exists_ne (⟨z, hzP⟩ : P)
    have hwz : w_sub.val ≠ z := fun h ↦ hw_ne (Subtype.ext h)
    obtain ⟨A, harc_zw⟩ := hT.isTopologicalGraph.exists_isArcBetween hwz.symm
    have hA_sub_P : A ⊆ P :=
      hT.subset_of_isArcBetween_of_isPreconnected hP.isPreconnected hzP w_sub.property harc_zw
    obtain ⟨f, hf, hrng, h0, _⟩ := isArcBetween_iff.mp harc_zw
    let F : Set T := ⋃ i ∈ {i : Fin n | z ∉ e i}, e i
    have hF_closed : IsClosed F :=
      (toFinite _).isClosed_biUnion fun i _ ↦ (he_arc i).isContinuum.isClosed
    have hz_not_F : z ∉ F := by
      simp only [F, mem_iUnion, mem_ofPred_eq, not_exists]; exact fun _ hnot hzi ↦ hnot hzi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hf.continuous.continuousAt (h0 ▸ hF_closed.isOpen_compl.mem_nhds hz_not_F))
    let t : unitInterval := ⟨min (ε / 2) (1 / 2), le_min (by positivity) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    have ht_pos : (0 : unitInterval) < t := lt_min (half_pos hε) (by norm_num)
    have hft_Fc : f t ∈ Fᶜ := hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg (unitInterval.nonneg t)]
      have htr : (t : ℝ) ≤ min (ε / 2) (1 / 2) := le_rfl
      linarith [min_le_left (ε / 2) (1 / 2)]
    obtain ⟨m, hft_em⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (f t))
    have hz_em : z ∈ e m := by_contra fun hnot ↦ hft_Fc (mem_iUnion₂.mpr ⟨m, hnot, hft_em⟩)
    have hft_P : f t ∈ P := hA_sub_P (hrng ▸ mem_range_self t)
    have hft_ne_z : f t ≠ z := fun h_eq ↦ ht_pos.ne' (hf.injective (h_eq.trans h0.symm))
    exact mem_iUnion₂.mpr ⟨m, ⟨z, ⟨hzP, hz_em⟩, f t, ⟨hft_P, hft_em⟩, hft_ne_z.symm⟩, hzP, hz_em⟩
  classical
  let S_idx : Finset (Fin n) := Finset.univ.filter fun i ↦ (P ∩ e i).Nontrivial
  let eqv : Fin S_idx.card ≃ S_idx := (Finset.equivFin S_idx).symm
  let eP : Fin S_idx.card → Set P := fun k ↦ Subtype.val ⁻¹' (P ∩ e (eqv k).val)
  have heP_img : ∀ k : Fin S_idx.card, Subtype.val '' (eP k) = P ∩ e (eqv k).val := fun k ↦
    (Subtype.image_preimage_coe P (P ∩ e (eqv k).val)).trans (inter_eq_right.mpr inter_subset_left)
  let heP_homeo : ∀ k : Fin S_idx.card, eP k ≃ₜ ↥(P ∩ e (eqv k).val) := fun k ↦
    (hval_emb.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, heP_img k]))
  have heP_coe : ∀ (k : Fin S_idx.card) (u : eP k), (heP_homeo k u : T) = (u : P).val :=
    fun _ _ ↦ rfl
  have heP_decomp : IsGraphDecomposition eP := isGraphDecomposition_iff.mpr
    ⟨by
      ext x; simp only [eP, mem_iUnion, mem_preimage, mem_univ, iff_true]
      have hx_cov : x.val ∈ ⋃ i ∈ {i : Fin n | (P ∩ e i).Nontrivial}, (P ∩ e i) :=
        hP_cover.symm ▸ x.property
      obtain ⟨i, hi_nt, hxi⟩ := mem_iUnion₂.mp hx_cov
      exact ⟨eqv.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_nt⟩⟩, by simpa using hxi⟩,
    fun k ↦ by
      have hk_nt : (P ∩ e (eqv k).val).Nontrivial := (Finset.mem_filter.mp (eqv k).property).2
      exact isArcSubset_iff.mpr (((he_arc (eqv k).val).of_isContinuum_of_nontrivial
        inter_subset_right (hPe_cont (eqv k).val hk_nt) hk_nt).of_homeomorph (heP_homeo k).symm),
    fun k₁ k₂ hk x hx ↦ by
      have hik : (eqv k₁).val ≠ (eqv k₂).val := fun h_eq ↦ hk (eqv.injective (Subtype.ext h_eq))
      have hk₁_nt : (P ∩ e (eqv k₁).val).Nontrivial := (Finset.mem_filter.mp (eqv k₁).property).2
      have hk₂_nt : (P ∩ e (eqv k₂).val).Nontrivial := (Finset.mem_filter.mp (eqv k₂).property).2
      have hx_ends := he_inter (eqv k₁).val (eqv k₂).val hik ⟨hx.1.2, hx.2.2⟩
      have h1 : x.val ∈ subEndPoints (P ∩ e (eqv k₁).val) :=
        (he_arc (eqv k₁).val).subEndPoints_inter_subset inter_subset_right
          (hPe_cont (eqv k₁).val hk₁_nt) hk₁_nt ⟨hx_ends.1, hx.1⟩
      have h2 : x.val ∈ subEndPoints (P ∩ e (eqv k₂).val) :=
        (he_arc (eqv k₂).val).subEndPoints_inter_subset inter_subset_right
          (hPe_cont (eqv k₂).val hk₂_nt) hk₂_nt ⟨hx_ends.2, hx.2⟩
      have lift_end : ∀ k : Fin S_idx.card,
          x.val ∈ subEndPoints (P ∩ e (eqv k).val) → x ∈ subEndPoints (eP k) := fun k hxk ↦ by
        obtain ⟨y, hy_end, hyx⟩ := mem_subEndPoints_iff.mp hxk
        let u : eP k := (heP_homeo k).symm y
        have hu_val : (u : P).val = y.val := by
          rw [← heP_coe k u, (heP_homeo k).apply_symm_apply]
        exact mem_subEndPoints_iff.mpr
          ⟨u, (heP_homeo k).symm.mem_endPoints_of_mem hy_end, Subtype.ext (hu_val.trans hyx)⟩
      exact ⟨lift_end k₁ h1, lift_end k₂ h2⟩⟩
  refine isTopologicalTree_iff.mpr
    ⟨isTopologicalGraph_iff.mpr ⟨hP_comp, hP_conn, inferInstance, S_idx.card, eP, heP_decomp⟩,
      fun x y hxy ↦ ?_⟩
  have hxy_T : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
  obtain ⟨A, harc_xy, huniq⟩ := hT.existsUnique_isArcBetween hxy_T
  have hAP : A ⊆ P :=
    hT.subset_of_isArcBetween_of_isPreconnected hP.isPreconnected x.property y.property harc_xy
  obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc_xy
  let fP : unitInterval → P := fun t ↦ ⟨f t, hAP (hrng ▸ mem_range_self t)⟩
  have hfP_cont : Continuous fP := Continuous.subtype_mk hf.continuous _
  have hfP_inj : Injective fP := fun _ _ hst ↦ hf.injective (congrArg Subtype.val hst)
  have hfP_emb : Topology.IsEmbedding fP := (hfP_cont.isClosedEmbedding hfP_inj).isEmbedding
  have hfP_rng : range fP = Subtype.val ⁻¹' A := by
    ext z; simp only [fP, mem_range, mem_preimage, ← hrng]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
  refine ⟨Subtype.val ⁻¹' A,
    isArcBetween_iff.mpr ⟨fP, hfP_emb, hfP_rng, Subtype.ext h0, Subtype.ext h1⟩, fun B hB ↦ ?_⟩
  have hB_eq : Subtype.val '' B = A := huniq (Subtype.val '' B) (hB.image_of_isEmbedding hval_emb)
  rw [← hB_eq, preimage_image_eq B Subtype.val_injective]

/-- Variant of `IsTopologicalTree.of_isContinuum` taking `P.Nontrivial` as an explicit hypothesis.
-/
theorem IsTopologicalTree.of_isContinuum_nontrivial (hT : IsTopologicalTree T) {P : Set T}
    (hP : IsContinuum P) (hnt : P.Nontrivial) : IsTopologicalTree P := by
  have : Nontrivial P := nontrivial_coe_sort.mpr hnt
  exact hT.of_isContinuum hP

private lemma IsTopologicalTree.nonempty_inter_graphVertexSet_connectedComponentIn_compl
    (hT : IsTopologicalTree T) {n : ℕ} {e : Fin n → Set T} (he : IsGraphDecomposition e)
    {K : Set T} (hK : IsPreconnected K) {x : T} (hx : x ∈ Kᶜ) :
    (connectedComponentIn (Kᶜ) x ∩ graphVertexSet e).Nonempty := by
  obtain ⟨_, he_arc, _⟩ := isGraphDecomposition_iff.mp he
  by_cases hxS : x ∈ graphVertexSet e
  · exact ⟨x, mem_connectedComponentIn hx, hxS⟩
  · have hx_int : x ∈ ⋃ m, arcOpenInterior (e m) := he.compl_graphVertexSet_eq_iUnion ▸ hxS
    obtain ⟨m, hxm_int⟩ := mem_iUnion.mp hx_int
    have hxm : x ∈ e m := (mem_arcOpenInterior_iff.mp hxm_int).1
    by_cases hmK : (e m ∩ K).Nonempty
    · obtain ⟨q, hqm, hqK⟩ := hmK
      obtain ⟨_, _, _, harc_m, hend⟩ := (he_arc m).exists_isArcBetween
      obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc_m
      obtain ⟨t_x, rfl⟩ := hrng ▸ hxm
      obtain ⟨t_q, rfl⟩ := hrng ▸ hqm
      have htx_ne_tq : t_x ≠ t_q := fun h_eq ↦ hx (h_eq ▸ hqK)
      rcases lt_or_gt_of_ne htx_ne_tq with hlt | hgt
      · have hsub_Kc : f '' Icc 0 t_x ⊆ Kᶜ := by
          rintro _ ⟨s, hs, rfl⟩ hsK
          have hsq_K : f '' Icc s t_q ⊆ K := hT.subset_of_isArcBetween_of_isPreconnected hK hsK hqK
            (IsArcBetween.subarc hf (hs.2.trans_lt hlt))
          exact hx (hsq_K ⟨t_x, ⟨hs.2, hlt.le⟩, rfl⟩)
        have hsub_C : f '' Icc 0 t_x ⊆ connectedComponentIn (Kᶜ) (f t_x) :=
          (isPreconnected_Icc.image f hf.continuous.continuousOn).subset_connectedComponentIn
            ⟨t_x, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩ hsub_Kc
        exact ⟨f 0, hsub_C ⟨0, ⟨le_rfl, unitInterval.nonneg'⟩, rfl⟩,
          mem_graphVertexSet_iff.mpr ⟨m, hend ▸ Or.inl h0⟩⟩
      · have hsub_Kc : f '' Icc t_x 1 ⊆ Kᶜ := by
          rintro _ ⟨s, hs, rfl⟩ hsK
          have hqs_K : f '' Icc t_q s ⊆ K := hT.subset_of_isArcBetween_of_isPreconnected hK hqK hsK
            (IsArcBetween.subarc hf (hgt.trans_le hs.1))
          exact hx (hqs_K ⟨t_x, ⟨hgt.le, hs.1⟩, rfl⟩)
        have hsub_C : f '' Icc t_x 1 ⊆ connectedComponentIn (Kᶜ) (f t_x) :=
          (isPreconnected_Icc.image f hf.continuous.continuousOn).subset_connectedComponentIn
            ⟨t_x, ⟨le_rfl, unitInterval.le_one'⟩, rfl⟩ hsub_Kc
        exact ⟨f 1, hsub_C ⟨1, ⟨unitInterval.le_one', le_rfl⟩, rfl⟩,
          mem_graphVertexSet_iff.mpr ⟨m, hend ▸ Or.inr h1⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hmK
      have hm_Kc : e m ⊆ Kᶜ := fun z hzm hzK ↦ eq_empty_iff_forall_notMem.mp hmK z ⟨hzm, hzK⟩
      have hm_C : e m ⊆ connectedComponentIn (Kᶜ) x :=
        (he_arc m).isContinuum.isPreconnected.subset_connectedComponentIn hxm hm_Kc
      obtain ⟨u, _, _, harc, hend⟩ := (he_arc m).exists_isArcBetween
      exact ⟨u, hm_C harc.fst_mem, mem_graphVertexSet_iff.mpr ⟨m, hend ▸ Or.inl rfl⟩⟩

/-- For any topological tree `T`, continuum `P ⊆ T`, and `x ∈ Pᶜ`, the connected component
`connectedComponentIn Pᶜ x` meets `endPoints T`. -/
theorem IsTopologicalTree.nonempty_inter_endPoints_connectedComponentIn_compl
    (hT : IsTopologicalTree T) {P : Set T} (hP : IsContinuum P) {x : T} (hx : x ∈ Pᶜ) :
    (connectedComponentIn (Pᶜ) x ∩ endPoints T).Nonempty := by
  obtain ⟨p₀, hp₀⟩ := hP.nonempty
  obtain ⟨n, e, he⟩ := (isTopologicalGraph_iff.mp hT.isTopologicalGraph).2.2.2
  let C : Set T := connectedComponentIn (Pᶜ) x
  have hC_sub : C ⊆ Pᶜ := connectedComponentIn_subset (Pᶜ) x
  let S : Set T := graphVertexSet e
  have hS_fin : S.Finite := he.graphVertexSet_finite
  have hCS_ne : (C ∩ S).Nonempty :=
    hT.nonempty_inter_graphVertexSet_connectedComponentIn_compl he hP.isPreconnected hx
  have hCS_fin : (C ∩ S).Finite := hS_fin.subset inter_subset_right
  let arcFrom : ∀ v : T, v ≠ p₀ → Set T :=
    fun v hv ↦ Classical.choose (hT.existsUnique_isArcBetween hv.symm)
  have harcFrom : ∀ (v : T) (hv : v ≠ p₀), IsArcBetween (arcFrom v hv) p₀ v :=
    fun v hv ↦ (Classical.choose_spec (hT.existsUnique_isArcBetween hv.symm)).1
  classical
  let score : T → ℕ := fun v ↦ if hv : v ≠ p₀ then (arcFrom v hv ∩ S).ncard else 0
  obtain ⟨v_star, hv_finset, hv_max⟩ :=
    Finset.exists_max_image hCS_fin.toFinset score (hCS_fin.toFinset_nonempty.mpr hCS_ne)
  have hv_mem : v_star ∈ C ∩ S := hCS_fin.mem_toFinset.mp hv_finset
  refine ⟨v_star, hv_mem.1, ?_⟩
  by_contra hv_not_end
  have hnot_conn : ¬ IsConnected ({v_star}ᶜ : Set T) :=
    fun hc ↦ hv_not_end ((hT.mem_endPoints_iff_isConnected_compl v_star).mpr hc)
  have hv_ne_p₀ : v_star ≠ p₀ := fun h_eq ↦ hC_sub hv_mem.1 (h_eq ▸ hp₀)
  have hp₀_compl : p₀ ∈ ({v_star}ᶜ : Set T) := hv_ne_p₀.symm
  have hex_z : ∃ z ∈ ({v_star}ᶜ : Set T), z ∉ connectedComponentIn ({v_star}ᶜ) p₀ := by
    by_contra h_all; push Not at h_all
    have heq_comp : ({v_star}ᶜ : Set T) = connectedComponentIn ({v_star}ᶜ) p₀ :=
      Subset.antisymm h_all (connectedComponentIn_subset _ _)
    exact hnot_conn (heq_comp ▸ isConnected_connectedComponentIn_iff.mpr hp₀_compl)
  obtain ⟨z₀, hz₀_compl, hz₀_not_comp⟩ := hex_z
  obtain ⟨u, hu_z₀, huS⟩ :=
    hT.nonempty_inter_graphVertexSet_connectedComponentIn_compl he isPreconnected_singleton
      hz₀_compl
  have huv : u ≠ v_star := connectedComponentIn_subset ({v_star}ᶜ) z₀ hu_z₀
  have hu_not_comp : u ∉ connectedComponentIn ({v_star}ᶜ) p₀ := fun hu_p₀ ↦
    hz₀_not_comp (by
      rw [connectedComponentIn_eq hu_p₀, ← connectedComponentIn_eq hu_z₀]
      exact mem_connectedComponentIn hz₀_compl)
  have hup₀ : u ≠ p₀ := by rintro rfl; exact hu_not_comp (mem_connectedComponentIn hp₀_compl)
  obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp (harcFrom u hup₀)
  have hv_in_Au : v_star ∈ arcFrom u hup₀ := by
    by_contra hv_not_Au
    have hAu_sub : arcFrom u hup₀ ⊆ ({v_star}ᶜ : Set T) :=
      fun _ hw h_eq ↦ hv_not_Au ((mem_singleton_iff.mp h_eq) ▸ hw)
    have hAu_comp : arcFrom u hup₀ ⊆ connectedComponentIn ({v_star}ᶜ) p₀ :=
      (harcFrom u hup₀).isContinuum.isPreconnected.subset_connectedComponentIn
        (harcFrom u hup₀).fst_mem hAu_sub
    exact hu_not_comp (hAu_comp (harcFrom u hup₀).snd_mem)
  obtain ⟨t_star, hft_star⟩ := hrng ▸ hv_in_Au
  have ht_pos : (0 : unitInterval) < t_star :=
    unitInterval.pos_iff_ne_zero.mpr fun hz ↦ hv_ne_p₀ (hft_star.symm.trans (hz ▸ h0))
  have ht_lt_1 : t_star < (1 : unitInterval) :=
    unitInterval.lt_one_iff_ne_one.mpr fun ho ↦ huv.symm (hft_star.symm.trans (ho ▸ h1))
  have harc_pv : f '' Icc 0 t_star = arcFrom v_star hv_ne_p₀ := by
    refine hT.eq_of_isArcBetween ?_ (harcFrom v_star hv_ne_p₀)
    have hsub := IsArcBetween.subarc hf ht_pos
    rwa [h0, hft_star] at hsub
  have hB_Pc : f '' Icc t_star 1 ⊆ Pᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hsP
    have hts : t_star < s := hs.1.lt_of_ne fun h_eq ↦ hC_sub hv_mem.1 (hft_star ▸ h_eq ▸ hsP)
    have harc_ps : IsArcBetween (f '' Icc 0 s) p₀ (f s) :=
      h0 ▸ IsArcBetween.subarc hf (ht_pos.trans hts)
    have hps_P : f '' Icc 0 s ⊆ P :=
      hT.subset_of_isArcBetween_of_isPreconnected hP.isPreconnected hp₀ hsP harc_ps
    exact hC_sub hv_mem.1 (hft_star ▸ hps_P ⟨t_star, ⟨unitInterval.nonneg', hs.1⟩, rfl⟩)
  have hB_C : f '' Icc t_star 1 ⊆ C := by
    rw [show C = connectedComponentIn (Pᶜ) v_star from connectedComponentIn_eq hv_mem.1]
    exact (isPreconnected_Icc.image f hf.continuous.continuousOn).subset_connectedComponentIn
      ⟨t_star, ⟨le_rfl, unitInterval.le_one'⟩, hft_star⟩ hB_Pc
  have huC : u ∈ C := h1 ▸ hB_C ⟨1, ⟨ht_lt_1.le, le_rfl⟩, rfl⟩
  have hmax_le : score u ≤ score v_star := hv_max u (hCS_fin.mem_toFinset.mpr ⟨huC, huS⟩)
  have hssub : arcFrom v_star hv_ne_p₀ ∩ S ⊂ arcFrom u hup₀ ∩ S := by
    rw [← harc_pv, ← hrng]
    refine ⟨inter_subset_inter_left S (image_subset_range f _), fun h_sub ↦ ?_⟩
    obtain ⟨⟨s, hs, hfs⟩, -⟩ := h_sub ⟨h1 ▸ mem_range_self 1, huS⟩
    exact (hs.2.trans_lt ht_lt_1).ne (hf.injective (hfs.trans h1.symm))
  have hlt_ncard : (arcFrom v_star hv_ne_p₀ ∩ S).ncard < (arcFrom u hup₀ ∩ S).ncard :=
    ncard_lt_ncard hssub (hS_fin.subset inter_subset_right)
  have hscore_v : score v_star = (arcFrom v_star hv_ne_p₀ ∩ S).ncard := by simp [score, hv_ne_p₀]
  have hscore_u : score u = (arcFrom u hup₀ ∩ S).ncard := by simp [score, hup₀]
  omega

/-- Every topological tree has at least `2` intrinsic endpoints. -/
theorem IsTopologicalTree.two_le_card_endPoints (hT : IsTopologicalTree T) :
    2 ≤ Nat.card (endPoints T) := by
  have : Nontrivial T := hT.nontrivial
  have : T2Space T := hT.t2Space
  obtain ⟨x, y, hxy⟩ := exists_pair_ne T
  have hx_cont : IsContinuum ({x} : Set T) :=
    isContinuum_iff.mpr ⟨singleton_nonempty x, isCompact_singleton, isConnected_singleton⟩
  obtain ⟨e₁, he₁_comp, he₁_end⟩ :=
    hT.nonempty_inter_endPoints_connectedComponentIn_compl hx_cont hxy.symm
  have he₁_ne_x : e₁ ≠ x := connectedComponentIn_subset ({x} : Set T)ᶜ y he₁_comp
  have he₁_cont : IsContinuum ({e₁} : Set T) :=
    isContinuum_iff.mpr ⟨singleton_nonempty e₁, isCompact_singleton, isConnected_singleton⟩
  obtain ⟨e₂, he₂_comp, he₂_end⟩ :=
    hT.nonempty_inter_endPoints_connectedComponentIn_compl he₁_cont he₁_ne_x.symm
  have he₂_ne_e₁ : e₂ ≠ e₁ := connectedComponentIn_subset ({e₁} : Set T)ᶜ x he₂_comp
  rw [Nat.card_coe_set_eq]
  calc 2 = ({e₁, e₂} : Set T).ncard := (Set.ncard_pair he₂_ne_e₁.symm).symm
    _ ≤ (endPoints T).ncard := ncard_le_ncard (pair_subset he₁_end he₂_end) hT.endPoints_finite

/-- The family of nonempty connected components of the complement `Pᶜ` of a subset `P ⊆ X`. -/
noncomputable def complComponents {X : Type*} [TopologicalSpace X] (P : Set X) : Set (Set X) :=
  connectedComponentIn (Pᶜ) '' Pᶜ

/-- Definitional unfolding of `TopologicalSpace.complComponents`. -/
lemma complComponents_def {X : Type*} [TopologicalSpace X] (P : Set X) :
    complComponents P = connectedComponentIn (Pᶜ) '' Pᶜ := rfl

/-- Membership characterization for `TopologicalSpace.complComponents`. -/
@[simp, grind =]
lemma mem_complComponents_iff {X : Type*} [TopologicalSpace X] {P C : Set X} :
    C ∈ complComponents P ↔ ∃ x ∈ Pᶜ, connectedComponentIn (Pᶜ) x = C := Iff.rfl

/-- Canonical bijection between `ConnectedComponents ↥(Pᶜ)` and `complComponents P`. -/
noncomputable def connectedComponentsEquivComplComponents {X : Type*} [TopologicalSpace X]
    (P : Set X) : ConnectedComponents ↥(Pᶜ) ≃ complComponents P :=
  Equiv.ofBijective
    (Quotient.lift
      (fun x : ↥(Pᶜ) ↦ (⟨connectedComponentIn
          (Pᶜ) x.val, x.val, x.property, rfl⟩ : complComponents P))
      fun x y (hxy : connectedComponent x = connectedComponent y) ↦ by
        apply Subtype.ext; dsimp
        rw [connectedComponentIn_eq_image x.property, connectedComponentIn_eq_image y.property,
            hxy])
    ⟨fun q₁ q₂ h_eq ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q₁
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q₂
      apply ConnectedComponents.coe_eq_coe.mpr
      have h_img : (Subtype.val : ↥(Pᶜ) → X) '' connectedComponent x =
          Subtype.val '' connectedComponent y := by
        rw [← connectedComponentIn_eq_image x.property, ← connectedComponentIn_eq_image y.property]
        exact congrArg Subtype.val h_eq
      exact image_injective.mpr Subtype.val_injective h_img,
    fun ⟨_, x, hx, rfl⟩ ↦ ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩⟩

/-- Definitional evaluation of `TopologicalSpace.connectedComponentsEquivComplComponents` on
quotient representatives. -/
lemma connectedComponentsEquivComplComponents_def {X : Type*} [TopologicalSpace X]
    (P : Set X) (x : ↥(Pᶜ)) :
    connectedComponentsEquivComplComponents P (.mk x) =
      ⟨connectedComponentIn (Pᶜ) x.val, x.val, x.property, rfl⟩ := rfl

/-- Underlying subset of `TopologicalSpace.connectedComponentsEquivComplComponents` applied to
a quotient representative. -/
@[simp, grind =]
lemma connectedComponentsEquivComplComponents_apply {X : Type*} [TopologicalSpace X]
    (P : Set X) (x : ↥(Pᶜ)) :
    (connectedComponentsEquivComplComponents P (.mk x) : Set X) =
      connectedComponentIn (Pᶜ) x.val := rfl

/-- Inverse evaluation of `TopologicalSpace.connectedComponentsEquivComplComponents` on a
complement component `connectedComponentIn Pᶜ x`. -/
@[simp, grind =]
lemma connectedComponentsEquivComplComponents_symm_apply {X : Type*} [TopologicalSpace X]
    (P : Set X) {x : X} (hx : x ∈ Pᶜ) :
    (connectedComponentsEquivComplComponents P).symm ⟨connectedComponentIn (Pᶜ) x, x, hx, rfl⟩ =
      .mk ⟨x, hx⟩ := by
  apply (connectedComponentsEquivComplComponents P).injective
  rw [Equiv.apply_symm_apply]; rfl

private lemma IsTopologicalTree.exists_injective_complComponents_endPoints
    (hT : IsTopologicalTree T) {P : Set T} (hP : IsContinuum P) :
    ∃ f : complComponents P → endPoints T, Injective f := by
  have hex : ∀ C : complComponents P, ∃ e ∈ endPoints T, e ∈ C.val := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨e, heC, he_end⟩ := hT.nonempty_inter_endPoints_connectedComponentIn_compl hP hx
    exact ⟨e, he_end, heC⟩
  choose φ hφ_end hφ_C using hex
  refine ⟨fun C ↦ ⟨φ C, hφ_end C⟩, fun C₁ C₂ h_eq ↦ ?_⟩
  obtain ⟨_, x₁, hx₁, rfl⟩ := C₁
  obtain ⟨_, x₂, hx₂, rfl⟩ := C₂
  apply Subtype.ext
  have hφ_eq : φ ⟨connectedComponentIn (Pᶜ) x₁, x₁, hx₁, rfl⟩ =
      φ ⟨connectedComponentIn (Pᶜ) x₂, x₂, hx₂, rfl⟩ := congrArg Subtype.val h_eq
  have hm1 : φ ⟨connectedComponentIn (Pᶜ) x₁, x₁, hx₁, rfl⟩ ∈ connectedComponentIn (Pᶜ) x₁ :=
    hφ_C ⟨connectedComponentIn (Pᶜ) x₁, x₁, hx₁, rfl⟩
  have hm2 : φ ⟨connectedComponentIn (Pᶜ) x₁, x₁, hx₁, rfl⟩ ∈ connectedComponentIn (Pᶜ) x₂ :=
    hφ_eq ▸ hφ_C ⟨connectedComponentIn (Pᶜ) x₂, x₂, hx₂, rfl⟩
  exact (connectedComponentIn_eq hm1).trans (connectedComponentIn_eq hm2).symm

/-- For any continuum `P` in a topological tree `T`, `(complComponents P).encard ≤
(endPoints T).encard`. -/
theorem IsTopologicalTree.encard_complComponents_le_endPoints (hT : IsTopologicalTree T)
    {P : Set T} (hP : IsContinuum P) : (complComponents P).encard ≤ (endPoints T).encard := by
  obtain ⟨f, hf_inj⟩ := hT.exists_injective_complComponents_endPoints hP
  simpa only [ENat.card_coe_set_eq] using ENat.card_le_card_of_injective hf_inj

/-- For any continuum `P` in a topological tree `T`, `complComponents P` is finite. -/
theorem IsTopologicalTree.complComponents_finite (hT : IsTopologicalTree T) {P : Set T}
    (hP : IsContinuum P) : (complComponents P).Finite :=
  encard_lt_top_iff.mp
    ((hT.encard_complComponents_le_endPoints hP).trans_lt hT.endPoints_finite.encard_lt_top)

/-- For any continuum `P` in a topological tree `T`, `Nat.card (complComponents P) ≤
Nat.card (endPoints T)`. -/
theorem IsTopologicalTree.card_complComponents_le_endPoints (hT : IsTopologicalTree T) {P : Set T}
    (hP : IsContinuum P) : Nat.card (complComponents P) ≤ Nat.card (endPoints T) := by
  have : Finite (endPoints T) := hT.endPoints_finite.to_subtype
  obtain ⟨f, hf_inj⟩ := hT.exists_injective_complComponents_endPoints hP
  exact Nat.card_le_card_of_injective f hf_inj

/-- For any continuum `P` in a topological tree `T`, `ConnectedComponents ↥(Pᶜ)` is finite. -/
theorem IsTopologicalTree.finite_connectedComponents_compl (hT : IsTopologicalTree T) {P : Set T}
    (hP : IsContinuum P) : Finite (ConnectedComponents ↥(Pᶜ)) := by
  have : Finite (complComponents P) := (hT.complComponents_finite hP).to_subtype
  exact Finite.of_equiv (complComponents P) (connectedComponentsEquivComplComponents P).symm

/-- For any continuum `P` in a topological tree `T`, `Nat.card (ConnectedComponents ↥(Pᶜ)) ≤
Nat.card (endPoints T)`. -/
theorem IsTopologicalTree.card_connectedComponents_compl_le_endPoints (hT : IsTopologicalTree T)
    {P : Set T} (hP : IsContinuum P) :
    Nat.card (ConnectedComponents ↥(Pᶜ)) ≤ Nat.card (endPoints T) := by
  rw [Nat.card_congr (connectedComponentsEquivComplComponents P)]
  exact hT.card_complComponents_le_endPoints hP

/-- Concrete `[Nontrivial ℝ]` calculation: the complement components of `{0} ⊆ ℝ` are `Iio 0` and
`Ioi 0`. -/
theorem complComponents_singleton_zero_real :
    complComponents ({(0 : ℝ)} : Set ℝ) = {Iio 0, Ioi 0} := by
  have hcomp_neg : ∀ {x : ℝ}, x < 0 → connectedComponentIn ({(0 : ℝ)}ᶜ) x = Iio 0 := by
    intro x hx
    refine Subset.antisymm (fun y hy ↦ by_contra fun hnot ↦ ?_)
      (isPreconnected_Iio.subset_connectedComponentIn hx fun _ hz h0 ↦ hz.ne h0)
    have hy_pos : 0 < y := lt_of_le_of_ne (not_lt.mp hnot)
      (Ne.symm (connectedComponentIn_subset ({(0 : ℝ)}ᶜ) x hy))
    obtain ⟨z, hz, hz_neg, hz_pos⟩ := isPreconnected_connectedComponentIn (Iio 0) (Ioi 0)
      isOpen_Iio isOpen_Ioi
      (fun w hw ↦ lt_or_gt_of_ne (connectedComponentIn_subset ({(0 : ℝ)}ᶜ) x hw))
      ⟨x, mem_connectedComponentIn hx.ne, hx⟩ ⟨y, hy, hy_pos⟩
    exact lt_asymm hz_neg hz_pos
  have hcomp_pos : ∀ {x : ℝ}, 0 < x → connectedComponentIn ({(0 : ℝ)}ᶜ) x = Ioi 0 := by
    intro x hx
    refine Subset.antisymm (fun y hy ↦ by_contra fun hnot ↦ ?_)
      (isPreconnected_Ioi.subset_connectedComponentIn hx fun _ hz h0 ↦ hz.ne' h0)
    have hy_neg : y < 0 := lt_of_le_of_ne (not_lt.mp hnot)
      (connectedComponentIn_subset ({(0 : ℝ)}ᶜ) x hy)
    obtain ⟨z, hz, hz_neg, hz_pos⟩ := isPreconnected_connectedComponentIn (Iio 0) (Ioi 0)
      isOpen_Iio isOpen_Ioi
      (fun w hw ↦ lt_or_gt_of_ne (connectedComponentIn_subset ({(0 : ℝ)}ᶜ) x hw))
      ⟨y, hy, hy_neg⟩ ⟨x, mem_connectedComponentIn hx.ne', hx⟩
    exact lt_asymm hz_neg hz_pos
  ext C
  simp only [mem_complComponents_iff, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact Or.inl (hcomp_neg hlt)
    · exact Or.inr (hcomp_pos hgt)
  · rintro (rfl | rfl)
    · exact ⟨-1, by norm_num, hcomp_neg (by norm_num)⟩
    · exact ⟨1, one_ne_zero, hcomp_pos zero_lt_one⟩

/-- Concrete `[Nontrivial ℝ]` witness: `complComponents {(0 : ℝ)}` has cardinality `2`. -/
theorem card_complComponents_singleton_zero_real :
    Nat.card (complComponents ({(0 : ℝ)} : Set ℝ)) = 2 := by
  rw [complComponents_singleton_zero_real, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h
  have hmem : (-1 : ℝ) ∈ Ioi (0 : ℝ) := h ▸ (by norm_num : (-1 : ℝ) ∈ Iio 0)
  linarith [mem_Ioi.mp hmem]

end SubtreesAndComplementComponents

end TopologicalSpace
