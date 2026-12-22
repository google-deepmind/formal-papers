module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Rank

/-!
# Zaslavsky's Frame Matroid, Cycle Specialization, and Loop Separation

This module establishes the rank-independence equivalence `frameRank_eq_ncard_iff_isFrameIndep`,
constructs Zaslavsky's finite frame matroid `Γ.frameMatroid ψ hψ` via `Matroid.ofSubmodularRank`,
proves exact subset-rank, independence, and vertex-potential switching-invariance laws, identifies
`frameMatroid` with `countMatroid 1 1` and `cycleMatroid` under global balance, establishes the
loop rank dichotomy, and provides explicit `ℤˣ`-gain separation witnesses on
`SerreGraph.rose (Fin 2)`.

## Main declarations

* `TauCeti.SerreGraph.frameRank_eq_ncard_iff_isFrameIndep`,
  `TauCeti.SerreGraph.frameMatroid`, `TauCeti.SerreGraph.frameMatroid_ground`,
  `TauCeti.SerreGraph.instFiniteFrameMatroid`, `TauCeti.SerreGraph.frameMatroid_rk_eq`,
  `TauCeti.SerreGraph.frameMatroid_indep_iff`, `TauCeti.SerreGraph.frameMatroid_switchGain`,
  `TauCeti.SerreGraph.IsSwitchingEquiv.frameMatroid_eq`.
* `TauCeti.SerreGraph.IsBalanced.frameMatroid_eq_countMatroid`,
  `TauCeti.SerreGraph.IsBalanced.frameMatroid_eq_cycleMatroid`,
  `TauCeti.SerreGraph.isBalancedOn_singleton_of_loop`,
  `TauCeti.SerreGraph.frameMatroid_rk_singleton_of_loop`,
  `TauCeti.SerreGraph.frameMatroid_indep_singleton_of_loop_iff`,
  `TauCeti.SerreGraph.frameMatroid_isLoop_of_loop_iff`.
* `TauCeti.SerreGraph.roseLoopEdge`, `TauCeti.SerreGraph.roseMixedGain`,
  `TauCeti.SerreGraph.roseAllNegGain`, `TauCeti.SerreGraph.roseMixedGain_loop_separation`,
  `TauCeti.SerreGraph.roseAllNegGain_circuit_witness`,
  `TauCeti.SerreGraph.exists_nontrivial_isFrameIndep_and_not_isFrameIndep`.
-/

@[expose] public section

open Set Matroid
open scoped Graph

universe u v w

namespace TauCeti.SerreGraph

/-! ### Zaslavsky's frame matroid, cycle specialization, and loop dichotomy -/

section FrameMatroid

variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

private theorem frameRank_le_edgeVertexSpan [Finite Γ.V] (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.frameRank ψ F ≤ (Γ.toGraph.edgeVertexSpan F).ncard ∧
    (F.Nonempty → Γ.IsBalancedOn ψ (Γ.edgePreimageDarts F) →
      Γ.frameRank ψ F + 1 ≤ (Γ.toGraph.edgeVertexSpan F).ncard) := by
  classical
  have : Finite V(Γ.toGraph.restrict F) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  have : Finite (Γ.toGraph.restrict F).ConnectedComponent := inferInstance
  let isoMap : ↑(Γ.toGraph.edgeVertexSpan F)ᶜ →
      {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C} :=
    fun ⟨v, hv⟩ ↦
      let Cv := (Γ.toGraph.restrict F).connectedComponentOf v (by simp)
      have hv_singleton : V(Cv.val) = {v} := Set.ext fun w ↦
        ⟨fun hr ↦ by
          obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
            ((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hr)
          cases p with
          | nil => rfl
          | @cons _ _ _ q hq _ =>
            exact (hv (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨q, hq.1, hq.2.inc_left⟩)).elim,
         fun hEq ↦ (mem_singleton_iff.mp hEq) ▸
          Graph.mem_vertexSet_connectedComponentOf_self (by simp)⟩
      ⟨Cv, by
        have hEmpty : {e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(Cv.val)} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun e ⟨heF, hs⟩ ↦ hv
            (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨Γ.edge e,
              Γ.mem_edgePreimageDarts_iff.mp heF,
              (mem_singleton_iff.mp (hv_singleton ▸ hs)) ▸
                (Γ.toGraph_isLink_edge_src_tgt e).inc_left⟩)
        rw [isBalancedComponent_def, hEmpty]
        exact Γ.isBalancedOn_empty ψ⟩
  have hiso_inj : Function.Injective isoMap := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h12 ↦ by
    have hv₁_mem : v₁ ∈ V((isoMap ⟨v₁, hv₁⟩).val.val) :=
      Graph.mem_vertexSet_connectedComponentOf_self (by simp)
    rw [h12] at hv₁_mem
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
      ((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hv₁_mem)
    cases p with
    | nil => rfl
    | @cons _ _ _ q hq _ =>
      exact (hv₂ (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨q, hq.1, hq.2.inc_left⟩)).elim
  have hcompl_card : (Γ.toGraph.edgeVertexSpan F)ᶜ.ncard +
      (Γ.toGraph.edgeVertexSpan F).ncard = Nat.card Γ.V := by
    simpa [Set.ncard_univ, add_comm] using Set.ncard_add_ncard_compl (Γ.toGraph.edgeVertexSpan F)
  have hc_ge : (Γ.toGraph.edgeVertexSpan F)ᶜ.ncard ≤ Γ.balancedComponentCount ψ F := by
    rw [← Nat.card_coe_set_eq, balancedComponentCount_def]
    exact Nat.card_le_card_of_injective isoMap hiso_inj
  have hc_le := Γ.balancedComponentCount_le_card ψ F
  refine ⟨by rw [frameRank_def]; omega, fun ⟨q₀, hq₀⟩ hbal ↦ ?_⟩
  obtain ⟨e₀, rfl⟩ := Γ.edge_surjective q₀
  let C₀ : {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C} :=
    ⟨(Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp), hbal.mono fun _ he ↦ he.1⟩
  have hnot_range : C₀ ∉ Set.range isoMap := fun ⟨⟨v, hv⟩, hEq⟩ ↦ by
    have hs_mem : Γ.src e₀ ∈ V(C₀.val.val) :=
        Graph.mem_vertexSet_connectedComponentOf_self (by simp)
    rw [← hEq] at hs_mem
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
      ((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hs_mem)
    cases p with
    | nil =>
      exact hv (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr
        ⟨Γ.edge e₀, hq₀, (Γ.toGraph_isLink_edge_src_tgt e₀).inc_left⟩)
    | @cons _ _ _ q hq _ =>
      exact hv (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨q, hq.1, hq.2.inc_left⟩)
  let optMap : Option ↑(Γ.toGraph.edgeVertexSpan F)ᶜ →
      {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C} :=
    Option.elim' C₀ isoMap
  have hopt_inj : Function.Injective optMap := by
    rintro (_ | x) (_ | y) hxy
    · rfl
    · exact (hnot_range ⟨y, hxy.symm⟩).elim
    · exact (hnot_range ⟨x, hxy⟩).elim
    · exact congrArg some (hiso_inj hxy)
  have hc_gt : (Γ.toGraph.edgeVertexSpan F)ᶜ.ncard + 1 ≤ Γ.balancedComponentCount ψ F := by
    have h1 := Nat.card_le_card_of_injective optMap hopt_inj
    rwa [Finite.card_option, Nat.card_coe_set_eq, ← balancedComponentCount_def] at h1
  rw [frameRank_def]; omega

private theorem ncard_vertexSet_le_ncard_edgeSet_of_not_isBalancedComponent [Finite Γ.V]
    {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) {s : Set Γ.Edge} (hs : s.Finite)
    (C : (Γ.toGraph.restrict s).ConnectedComponent)
    (hunbal : ¬ Γ.IsBalancedComponent ψ s C) :
    V(C.val).ncard ≤ E(C.val).ncard := by
  have hVCfin : Finite V(C.val) :=
    Set.Finite.to_subtype ((toFinite (Set.univ : Set Γ.V)).subset (by simp))
  have hECfin : Finite E(C.val) :=
    (hs.subset fun q hq ↦ by simpa using C.property.le.edgeSet_mono hq).to_subtype
  have hcyc_ne : C.val.cyclomaticNumber ≠ 0 :=
    (@Graph.cyclomaticNumber_eq_zero_iff_isForest _ _ C.val hVCfin hECfin).not.mpr
      fun hf ↦ hunbal (isBalancedComponent_of_isForest hψ C hf)
  have hident := @Graph.ncard_vertexSet_add_cyclomaticNumber _ _ C.val hVCfin hECfin
  have hcomp1 : C.val.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr C.property.connected
  omega

variable {Γ} in
/-- On a finite-vertex Serre graph `Γ`, a finite geometric-edge set `F : Set Γ.Edge` satisfies
`Γ.frameRank ψ F = F.ncard` if and only if `Γ.IsFrameIndep ψ F`. -/
theorem frameRank_eq_ncard_iff_isFrameIndep [Finite Γ.V] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) {F : Set Γ.Edge} (hFfin : F.Finite) :
    Γ.frameRank ψ F = F.ncard ↔ Γ.IsFrameIndep ψ F := by
  refine ⟨fun hrk ↦ ⟨hFfin, fun F' hF' hne ↦ ?_⟩, fun hF ↦ ?_⟩
  · have hg := isMatroidRankOn_frameRank_of_finite hFfin hψ
    have hle1 := hg.le_ncard hF' (hFfin.subset hF')
    have hle2 := hg.le_add_ncard_sdiff hF' Subset.rfl hFfin.sdiff
    have hcard := Set.ncard_sdiff_add_ncard_of_subset hF' hFfin
    have hF'rk : Γ.frameRank ψ F' = F'.ncard := by omega
    have hspan := Γ.frameRank_le_edgeVertexSpan ψ F'
    exact ⟨hF'rk ▸ hspan.1, fun hbal ↦ hF'rk ▸ hspan.2 hne hbal⟩
  · induction F, hFfin using Set.Finite.induction_on with
    | empty => simp
    | @insert q s hqs hs ih =>
      have hs_rk : Γ.frameRank ψ s = s.ncard := ih (hF.subset (subset_insert q s))
      rw [Set.ncard_insert_of_notMem hqs hs]
      refine (frameRank_insert_eq_or_eq_add_one hψ s q).elim (fun hstay ↦ ?_) fun hinc ↦ ?_
      · exfalso
        obtain ⟨e₀, rfl⟩ := Γ.edge_surjective q
        have hbal_eq : Γ.balancedComponentCount ψ (insert (Γ.edge e₀) s) =
            Γ.balancedComponentCount ψ s := by
          have h1 := Γ.balancedComponentCount_le_card ψ s
          have h2 := Γ.balancedComponentCount_le_card ψ (insert (Γ.edge e₀) s)
          rw [frameRank_def, frameRank_def] at hstay; omega
        have hstep := (Γ.balancedComponentCount_insert_step hψ s e₀).2.mp hbal_eq
        let Cs := (Γ.toGraph.restrict s).connectedComponentOf (Γ.src e₀) (by simp)
        let Ct := (Γ.toGraph.restrict s).connectedComponentOf (Γ.tgt e₀) (by simp)
        let Cst := (Γ.toGraph.restrict (insert (Γ.edge e₀) s)).connectedComponentOf
          (Γ.src e₀) (by simp)
        obtain ⟨hVCst, hECst⟩ := Γ.edgeSet_connectedComponentOf_insert_eq s e₀
        change V(Cst.val) = V(Cs.val) ∪ V(Ct.val) at hVCst
        change E(Cst.val) = insert (Γ.edge e₀) (E(Cs.val) ∪ E(Ct.val)) at hECst
        have hECs_sub : E(Cs.val) ⊆ s := fun x hx ↦ by simpa using Cs.property.le.edgeSet_mono hx
        have hECt_sub : E(Ct.val) ⊆ s := fun x hx ↦ by simpa using Ct.property.le.edgeSet_mono hx
        have hECst_sub : E(Cst.val) ⊆ insert (Γ.edge e₀) s :=
          hECst ▸ insert_subset_insert (union_subset hECs_sub hECt_sub)
        have hECst_ne : E(Cst.val).Nonempty := ⟨Γ.edge e₀, hECst.symm ▸ mem_insert _ _⟩
        have hspanCst := Γ.edgeVertexSpan_edgeSet_component Cst hECst_ne
        have he₀_not_Cs : Γ.edge e₀ ∉ E(Cs.val) := fun h ↦ hqs (hECs_sub h)
        rcases hstep with ⟨hEq, hnCs | hbalCst⟩ | ⟨hNe, hnCs, hnCt⟩
        · have hEq' : Ct = Cs := hEq.symm
          have hVle := Γ.ncard_vertexSet_le_ncard_edgeSet_of_not_isBalancedComponent hψ hs Cs hnCs
          have hcardE : E(Cst.val).ncard = E(Cs.val).ncard + 1 := by
            rw [hECst, hEq', union_self,
              Set.ncard_insert_of_notMem he₀_not_Cs (hs.subset hECs_sub)]
          have hsp := hF.ncard_le hECst_sub hECst_ne
          rw [hspanCst, hVCst, hEq', union_self, hcardE] at hsp; omega
        · have hEq' : Ct = Cs := hEq.symm
          have hVCs_fin : Finite V(Cs.val) :=
            Set.Finite.to_subtype ((toFinite (Set.univ : Set Γ.V)).subset (by simp))
          have hECs_fin : Finite E(Cs.val) := (hs.subset hECs_sub).to_subtype
          have hconn_le := @Graph.ncard_vertexSet_le_ncard_edgeSet_add_componentCount _ _
            Cs.val hVCs_fin hECs_fin
          rw [Graph.componentCount_eq_one_iff.mpr Cs.property.connected] at hconn_le
          have hcardE : E(Cst.val).ncard = E(Cs.val).ncard + 1 := by
            rw [hECst, hEq', union_self,
              Set.ncard_insert_of_notMem he₀_not_Cs (hs.subset hECs_sub)]
          have hsp := hF.ncard_add_one_le_of_isBalancedOn hECst_sub hECst_ne
            ((Γ.edgePreimageDarts_edgeSet_component Cst).symm ▸ hbalCst)
          rw [hspanCst, hVCst, hEq', union_self, hcardE] at hsp; omega
        · have hVle_s := Γ.ncard_vertexSet_le_ncard_edgeSet_of_not_isBalancedComponent hψ hs Cs hnCs
          have hVle_t := Γ.ncard_vertexSet_le_ncard_edgeSet_of_not_isBalancedComponent hψ hs Ct hnCt
          have hdisjV : Disjoint V(Cs.val) V(Ct.val) := disjoint_left.mpr fun _ hvCs hvCt ↦
            hNe (Graph.ConnectedComponent.eq_of_mem_of_mem hvCs hvCt)
          have hdisjE : Disjoint E(Cs.val) E(Ct.val) := disjoint_left.mpr fun f hfCs hfCt ↦ by
            obtain ⟨x₁, y₁, h₁⟩ := Cs.val.exists_isLink_of_mem_edgeSet hfCs
            obtain ⟨x₂, y₂, h₂⟩ := Ct.val.exists_isLink_of_mem_edgeSet hfCt
            rcases (h₁.mono Cs.property.le).2.inc_left.eq_or_eq_of_isLink
              (h₂.mono Ct.property.le).2 with rfl | rfl
            exacts [disjoint_left.mp hdisjV h₁.left_mem h₂.left_mem,
              disjoint_left.mp hdisjV h₁.left_mem h₂.right_mem]
          have hcardV : V(Cst.val).ncard = V(Cs.val).ncard + V(Ct.val).ncard := by
            rw [hVCst, Set.ncard_union_eq hdisjV (toFinite _) (toFinite _)]
          have hcardE : E(Cst.val).ncard = 1 + E(Cs.val).ncard + E(Ct.val).ncard := by
            rw [hECst, Set.ncard_insert_of_notMem
              (fun h ↦ hqs ((union_subset hECs_sub hECt_sub) h))
              ((hs.subset hECs_sub).union (hs.subset hECt_sub)),
              Set.ncard_union_eq hdisjE (hs.subset hECs_sub) (hs.subset hECt_sub)]; omega
          have hsp := hF.ncard_le hECst_sub hECst_ne
          rw [hspanCst, hcardV, hcardE] at hsp; omega
      · rw [hinc, hs_rk]

/-- **Zaslavsky's Frame Matroid**: for a finite Serre graph `Γ` (`[Finite Γ.V] [Finite Γ.E]`) and a
`G`-gain assignment `ψ : Γ.E → G`, the submodular rank function `Γ.frameRank ψ` defines a finite
matroid on ground set `Set.univ : Set Γ.Edge`. -/
noncomputable def frameMatroid [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) : Matroid Γ.Edge :=
  Matroid.ofSubmodularRank finite_univ (Γ.frameRank ψ) (isMatroidRankOn_frameRank hψ)

/-- Definitional unfolding of `TauCeti.SerreGraph.frameMatroid`. -/
theorem frameMatroid_def [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    Γ.frameMatroid ψ hψ =
      Matroid.ofSubmodularRank finite_univ (Γ.frameRank ψ) (isMatroidRankOn_frameRank hψ) := rfl

/-- The ground set of `Γ.frameMatroid ψ hψ` is `Set.univ : Set Γ.Edge`. -/
@[simp, grind =]
theorem frameMatroid_ground [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    (Γ.frameMatroid ψ hψ).E = Set.univ := rfl

/-- Zaslavsky's frame matroid on a finite Serre graph is a finite matroid. -/
instance instFiniteFrameMatroid [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) : (Γ.frameMatroid ψ hψ).Finite := ⟨finite_univ⟩

/-- The subset rank `(Γ.frameMatroid ψ hψ).rk F` equals `Γ.frameRank ψ F` for every
`F : Set Γ.Edge`. -/
@[simp]
theorem frameMatroid_rk_eq [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) :
    (Γ.frameMatroid ψ hψ).rk F = Γ.frameRank ψ F :=
  Matroid.ofSubmodularRank_rk_eq (subset_univ F)

/-- The ambient rank of `Γ.frameMatroid ψ hψ` equals `Γ.frameRank ψ Set.univ`. -/
@[simp]
theorem frameMatroid_rank_eq [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    (Γ.frameMatroid ψ hψ).rank = Γ.frameRank ψ Set.univ :=
  Matroid.ofSubmodularRank_rank_eq _ _ _

/-- **Frame-Matroid Independence Theorem**: a geometric-edge subset `F : Set Γ.Edge` is independent
in `Γ.frameMatroid ψ hψ` if and only if `F` is frame-independent (`Γ.IsFrameIndep ψ F`). -/
@[simp, grind =]
theorem frameMatroid_indep_iff [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} :
    (Γ.frameMatroid ψ hψ).Indep F ↔ Γ.IsFrameIndep ψ F := by
  rw [frameMatroid_def, Matroid.ofSubmodularRank_indep_iff, and_iff_right (subset_univ F),
    frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite F)]

/-- Vertex-potential switching leaves Zaslavsky's frame matroid unchanged. -/
@[grind =]
theorem frameMatroid_switchGain [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) :
    Γ.frameMatroid (Γ.switchGain ψ η) (hψ.switchGain η) = Γ.frameMatroid ψ hψ := by
  refine ext_indep (by simp) fun F _ ↦ ?_
  simp only [frameMatroid_indep_iff, Γ.isFrameIndep_switchGain_iff]

variable {Γ} in
/-- Switching-equivalent gain assignments define the exact same frame matroid on `Γ.Edge`. -/
theorem IsSwitchingEquiv.frameMatroid_eq [Finite Γ.V] [Finite Γ.E] {ψ₁ ψ₂ : Γ.E → G}
    {hψ₁ : Γ.IsGainAssignment ψ₁} {hψ₂ : Γ.IsGainAssignment ψ₂}
    (hsw : Γ.IsSwitchingEquiv ψ₁ ψ₂) :
    Γ.frameMatroid ψ₁ hψ₁ = Γ.frameMatroid ψ₂ hψ₂ := by
  refine ext_indep (by simp) fun F _ ↦ ?_
  simp only [frameMatroid_indep_iff]; exact hsw.isFrameIndep_iff F

variable {Γ} in
/-- **Globally Balanced Specialization (`countMatroid 1 1`)**: when `ψ` is globally balanced,
`Γ.frameMatroid ψ hψ` coincides with the `(1, 1)`-count matroid of `Γ.toGraph`. -/
theorem IsBalanced.frameMatroid_eq_countMatroid [Finite Γ.V] [Finite Γ.E] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (hbal : Γ.IsBalanced ψ) :
    Γ.frameMatroid ψ hψ = Γ.toGraph.countMatroid 1 1 le_rfl (by omega) := by
  refine ext_indep (by simp) fun F _ ↦ ?_
  rw [frameMatroid_indep_iff, Graph.countMatroid_indep_iff]
  exact hbal.isFrameIndep_iff_isKLSparseSet F

variable {Γ} in
/-- **Globally Balanced Specialization (`cycleMatroid`)**: when `ψ` is globally balanced,
`Γ.frameMatroid ψ hψ` coincides with the graphic cycle matroid `Γ.toGraph.cycleMatroid`. -/
theorem IsBalanced.frameMatroid_eq_cycleMatroid [Finite Γ.V] [Finite Γ.E] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (hbal : Γ.IsBalanced ψ) :
    Γ.frameMatroid ψ hψ = Γ.toGraph.cycleMatroid := by
  rw [hbal.frameMatroid_eq_countMatroid hψ, Γ.toGraph.countMatroid_one_one_eq_cycleMatroid]

/-- On a loop dart `e : Γ.E` (`Γ.src e = Γ.tgt e`), `{e, Γ.rev e}` is `ψ`-balanced if and only if
`ψ e = 1`. -/
theorem isBalancedOn_singleton_of_loop {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {e : Γ.E} (hloop : Γ.src e = Γ.tgt e) :
    Γ.IsBalancedOn ψ (Γ.edgePreimageDarts {Γ.edge e}) ↔ ψ e = 1 := by
  rw [hψ.isBalancedOn_iff_exists_potential (fun _ hd ↦ Γ.rev_mem_edgePreimageDarts hd)]
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun he1 ↦ ⟨1, fun d hd ↦ ?_⟩⟩
  · have hm := hη e (by simp); rw [hloop, mul_inv_cancel] at hm; exact hm
  · simp only [Pi.one_apply, inv_one, mul_one]
    exact ((Γ.edge_eq_iff d e).mp hd).elim (· ▸ he1) fun hd' ↦ by rw [hd', hψ e, he1, inv_one]

/-- **Loop Rank Dichotomy**: for any loop dart `e : Γ.E` (`Γ.src e = Γ.tgt e`) on a finite Serre
graph, `(Γ.frameMatroid ψ hψ).rk {Γ.edge e}` equals `0` if `ψ e = 1` (a balanced matroid loop) and
`1` if `ψ e ≠ 1` (an independent unbalanced loop). -/
theorem frameMatroid_rk_singleton_of_loop [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) {e : Γ.E} (hloop : Γ.src e = Γ.tgt e)
    [Decidable (ψ e = 1)] :
    (Γ.frameMatroid ψ hψ).rk {Γ.edge e} = if ψ e = 1 then 0 else 1 := by
  have hlink : Γ.toGraph.IsLoopAt (Γ.edge e) (Γ.src e) := by
    change Γ.toGraph.IsLink (Γ.edge e) (Γ.src e) (Γ.src e)
    simpa only [← hloop] using Γ.toGraph_isLink_edge_src_tgt e
  have hspan := Γ.toGraph.edgeVertexSpan_singleton_of_isLoopAt hlink
  have hind_iff : (Γ.frameMatroid ψ hψ).Indep {Γ.edge e} ↔ ψ e ≠ 1 := by
    rw [frameMatroid_indep_iff, isFrameIndep_iff, and_iff_right (finite_singleton _)]
    refine ⟨fun h he1 ↦ ?_, fun hne1 F' hF' ⟨q, hq⟩ ↦ ?_⟩
    · have hle := (h {Γ.edge e} Subset.rfl (singleton_nonempty _)).2
        ((Γ.isBalancedOn_singleton_of_loop hψ hloop).mpr he1)
      rw [hspan, ncard_singleton, ncard_singleton] at hle; omega
    · have hEq := Subset.antisymm hF'
        (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hF' hq)) ▸ hq))
      subst hEq; rw [hspan, ncard_singleton, ncard_singleton]
      exact ⟨le_rfl, fun hbal ↦ (hne1 ((Γ.isBalancedOn_singleton_of_loop hψ hloop).mp hbal)).elim⟩
  split_ifs with he1
  · have hnot_ind : ¬ (Γ.frameMatroid ψ hψ).Indep {Γ.edge e} := fun h ↦ hind_iff.mp h he1
    rw [frameMatroid_rk_eq]
    have h01 := frameRank_insert_eq_or_eq_add_one hψ ∅ (Γ.edge e)
    rw [insert_empty_eq, frameRank_empty, zero_add] at h01
    refine h01.resolve_right fun h1 ↦ hnot_ind ?_
    rwa [frameMatroid_indep_iff, ← frameRank_eq_ncard_iff_isFrameIndep hψ (finite_singleton _),
      ncard_singleton]
  · rw [(hind_iff.mpr he1).rk_eq_ncard, ncard_singleton]

/-- On a loop dart `e : Γ.E` (`Γ.src e = Γ.tgt e`), `{Γ.edge e}` is independent in
`Γ.frameMatroid ψ hψ` if and only if `ψ e ≠ 1`. -/
theorem frameMatroid_indep_singleton_of_loop_iff [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) {e : Γ.E} (hloop : Γ.src e = Γ.tgt e) :
    (Γ.frameMatroid ψ hψ).Indep {Γ.edge e} ↔ ψ e ≠ 1 := by
  classical
  have hrk := Γ.frameMatroid_rk_singleton_of_loop ψ hψ hloop
  refine ⟨fun hind he1 ↦ ?_, fun hne1 ↦ ?_⟩
  · simp only [hind.rk_eq_ncard, ncard_singleton, he1, ↓reduceIte] at hrk; omega
  · simp only [hne1, ↓reduceIte, frameMatroid_rk_eq] at hrk
    rwa [frameMatroid_indep_iff, ← frameRank_eq_ncard_iff_isFrameIndep hψ (finite_singleton _),
      ncard_singleton]

/-- On a loop dart `e : Γ.E` (`Γ.src e = Γ.tgt e`), `Γ.edge e` is a matroid loop of
`Γ.frameMatroid ψ hψ` if and only if `ψ e = 1`. -/
theorem frameMatroid_isLoop_of_loop_iff [Finite Γ.V] [Finite Γ.E] (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) {e : Γ.E} (hloop : Γ.src e = Γ.tgt e) :
    (Γ.frameMatroid ψ hψ).IsLoop (Γ.edge e) ↔ ψ e = 1 := by
  have htfae : (Γ.frameMatroid ψ hψ).IsLoop (Γ.edge e) ↔
      (Γ.frameMatroid ψ hψ).Dep {Γ.edge e} :=
    ((Γ.frameMatroid ψ hψ).isLoop_tfae (Γ.edge e)).out 1 4
  rw [htfae, dep_iff, frameMatroid_ground, and_iff_left (subset_univ _),
    Γ.frameMatroid_indep_singleton_of_loop_iff ψ hψ hloop, not_not]

end FrameMatroid

/-! ### Non-vacuity and separation witnesses on `SerreGraph.rose (Fin 2)` -/

section Witnesses

/-- Finiteness of the dart type `α × Bool` of `SerreGraph.rose α` when `α` is finite. -/
instance instFiniteRoseE (α : Type w) [Finite α] : Finite (rose α).E :=
  inferInstanceAs (Finite (α × Bool))

/-- Geometric edge corresponding to petal `i : Fin 2` of `SerreGraph.rose (Fin 2)`. -/
def roseLoopEdge (i : Fin 2) : (rose (Fin 2)).Edge :=
  (rose (Fin 2)).edge ((i, true) : (rose (Fin 2)).E)

/-- Definitional unfolding of `TauCeti.SerreGraph.roseLoopEdge`. -/
theorem roseLoopEdge_def (i : Fin 2) :
    roseLoopEdge i = (rose (Fin 2)).edge ((i, true) : (rose (Fin 2)).E) := rfl

/-- The two petals of `SerreGraph.rose (Fin 2)` define distinct geometric edges. -/
theorem roseLoopEdge_zero_ne_one : roseLoopEdge 0 ≠ roseLoopEdge 1 := fun h ↦
  (((rose (Fin 2)).edge_eq_iff ((0, true) : (rose (Fin 2)).E)
    ((1, true) : (rose (Fin 2)).E)).mp h).elim
    (fun h1 ↦ Fin.zero_ne_one (congrArg Prod.fst h1))
    (fun h2 ↦ Fin.zero_ne_one (congrArg Prod.fst h2))

/-- `(rose (Fin 2)).Edge` is nontrivial (`2` distinct geometric loops). -/
instance instNontrivialRoseTwoEdge : Nontrivial (rose (Fin 2)).Edge :=
  ⟨⟨roseLoopEdge 0, roseLoopEdge 1, roseLoopEdge_zero_ne_one⟩⟩

/-- Mixed `ℤˣ`-gain assignment on `SerreGraph.rose (Fin 2)` assigning `-1` to petal `0` and `+1` to
petal `1`. -/
def roseMixedGain : (rose (Fin 2)).E → ℤˣ := fun e ↦ if e.1 = 0 then -1 else 1

/-- Definitional unfolding of `TauCeti.SerreGraph.roseMixedGain`. -/
theorem roseMixedGain_def :
    roseMixedGain = fun e : (rose (Fin 2)).E ↦ if e.1 = 0 then (-1 : ℤˣ) else 1 := rfl

/-- Evaluation of `TauCeti.SerreGraph.roseMixedGain` at a dart `e` of `SerreGraph.rose (Fin 2)`. -/
@[simp, grind =]
theorem roseMixedGain_apply (e : (rose (Fin 2)).E) :
    roseMixedGain e = if e.1 = 0 then -1 else 1 := rfl

/-- `roseMixedGain` is a valid `ℤˣ`-gain assignment on `SerreGraph.rose (Fin 2)`. -/
theorem isGainAssignment_roseMixedGain : (rose (Fin 2)).IsGainAssignment roseMixedGain := by
  rintro ⟨a, b⟩; fin_cases a <;> cases b <;> decide

/-- Under `roseMixedGain` on `SerreGraph.rose (Fin 2)`, `{roseLoopEdge 0}` is independent of
rank `1`, whereas `roseLoopEdge 1` is a matroid loop of rank `0`. -/
theorem roseMixedGain_loop_separation :
    ((rose (Fin 2)).frameMatroid roseMixedGain isGainAssignment_roseMixedGain).Indep
        {roseLoopEdge 0} ∧
      ((rose (Fin 2)).frameMatroid roseMixedGain isGainAssignment_roseMixedGain).rk
        {roseLoopEdge 0} = 1 ∧
      ((rose (Fin 2)).frameMatroid roseMixedGain isGainAssignment_roseMixedGain).IsLoop
        (roseLoopEdge 1) ∧
      ((rose (Fin 2)).frameMatroid roseMixedGain isGainAssignment_roseMixedGain).rk
        {roseLoopEdge 1} = 0 := by
  have hne0 : roseMixedGain ((0, true) : (rose (Fin 2)).E) ≠ 1 := by decide
  have heq1 : roseMixedGain ((1, true) : (rose (Fin 2)).E) = 1 := by decide
  have hloop0 : (rose (Fin 2)).src ((0, true) : (rose (Fin 2)).E) =
      (rose (Fin 2)).tgt ((0, true) : (rose (Fin 2)).E) := rfl
  have hloop1 : (rose (Fin 2)).src ((1, true) : (rose (Fin 2)).E) =
      (rose (Fin 2)).tgt ((1, true) : (rose (Fin 2)).E) := rfl
  refine ⟨((rose (Fin 2)).frameMatroid_indep_singleton_of_loop_iff roseMixedGain
      isGainAssignment_roseMixedGain hloop0).mpr hne0, ?_,
    ((rose (Fin 2)).frameMatroid_isLoop_of_loop_iff roseMixedGain
      isGainAssignment_roseMixedGain hloop1).mpr heq1, ?_⟩
  · rw [roseLoopEdge_def, (rose (Fin 2)).frameMatroid_rk_singleton_of_loop roseMixedGain
      isGainAssignment_roseMixedGain hloop0]
    simp only [hne0, ↓reduceIte]
  · rw [roseLoopEdge_def, (rose (Fin 2)).frameMatroid_rk_singleton_of_loop roseMixedGain
      isGainAssignment_roseMixedGain hloop1]
    simp only [heq1, ↓reduceIte]

/-- Uniformly negative `ℤˣ`-gain assignment on `SerreGraph.rose (Fin 2)` assigning `-1` to both
petals. -/
def roseAllNegGain : (rose (Fin 2)).E → ℤˣ := fun _ ↦ -1

/-- Definitional unfolding of `TauCeti.SerreGraph.roseAllNegGain`. -/
theorem roseAllNegGain_def : roseAllNegGain = fun _ : (rose (Fin 2)).E ↦ (-1 : ℤˣ) := rfl

/-- Evaluation of `TauCeti.SerreGraph.roseAllNegGain` at a dart `e` of `SerreGraph.rose (Fin 2)`.
-/
@[simp, grind =]
theorem roseAllNegGain_apply (e : (rose (Fin 2)).E) : roseAllNegGain e = -1 := rfl

/-- `roseAllNegGain` is a valid `ℤˣ`-gain assignment on `SerreGraph.rose (Fin 2)`. -/
theorem isGainAssignment_roseAllNegGain : (rose (Fin 2)).IsGainAssignment roseAllNegGain := by
  rintro ⟨a, b⟩; fin_cases a <;> cases b <;> decide

/-- Under `roseAllNegGain` on `SerreGraph.rose (Fin 2)`, each singleton `{roseLoopEdge 0}` and
`{roseLoopEdge 1}` is independent of rank `1`, while `{roseLoopEdge 0, roseLoopEdge 1}` is a
dependent `2`-element circuit of rank `1 < 2`. -/
theorem roseAllNegGain_circuit_witness :
    let M := (rose (Fin 2)).frameMatroid roseAllNegGain isGainAssignment_roseAllNegGain
    M.Indep {roseLoopEdge 0} ∧ M.Indep {roseLoopEdge 1} ∧
      M.rk {roseLoopEdge 0} = 1 ∧ M.rk {roseLoopEdge 1} = 1 ∧
      M.IsCircuit {roseLoopEdge 0, roseLoopEdge 1} ∧
      M.rk {roseLoopEdge 0, roseLoopEdge 1} = 1 := by
  dsimp only
  let M := (rose (Fin 2)).frameMatroid roseAllNegGain isGainAssignment_roseAllNegGain
  have hne0 : roseAllNegGain ((0, true) : (rose (Fin 2)).E) ≠ 1 := by decide
  have hne1 : roseAllNegGain ((1, true) : (rose (Fin 2)).E) ≠ 1 := by decide
  have hloop0 : (rose (Fin 2)).src ((0, true) : (rose (Fin 2)).E) =
      (rose (Fin 2)).tgt ((0, true) : (rose (Fin 2)).E) := rfl
  have hloop1 : (rose (Fin 2)).src ((1, true) : (rose (Fin 2)).E) =
      (rose (Fin 2)).tgt ((1, true) : (rose (Fin 2)).E) := rfl
  have hind0 : M.Indep {roseLoopEdge 0} :=
    ((rose (Fin 2)).frameMatroid_indep_singleton_of_loop_iff roseAllNegGain
      isGainAssignment_roseAllNegGain hloop0).mpr hne0
  have hind1 : M.Indep {roseLoopEdge 1} :=
    ((rose (Fin 2)).frameMatroid_indep_singleton_of_loop_iff roseAllNegGain
      isGainAssignment_roseAllNegGain hloop1).mpr hne1
  have hrk0 : M.rk {roseLoopEdge 0} = 1 := by rw [hind0.rk_eq_ncard, ncard_singleton]
  have hrk1 : M.rk {roseLoopEdge 1} = 1 := by rw [hind1.rk_eq_ncard, ncard_singleton]
  have hrk_pair : M.rk {roseLoopEdge 0, roseLoopEdge 1} = 1 := le_antisymm
    (by
      rw [show M = _ from rfl, frameMatroid_rk_eq]
      exact ((rose (Fin 2)).frameRank_le_card roseAllNegGain _).trans_eq Nat.card_unique)
    (hrk0.symm.le.trans (M.rk_mono (singleton_subset_iff.mpr (mem_insert _ _))))
  have hdep_pair : M.Dep {roseLoopEdge 0, roseLoopEdge 1} := by
    rw [dep_iff]
    refine ⟨fun hind_pair ↦ ?_, by rw [show M.E = Set.univ from rfl]; exact subset_univ _⟩
    have hc := hind_pair.rk_eq_ncard
    rw [hrk_pair, Set.ncard_pair roseLoopEdge_zero_ne_one] at hc; omega
  refine ⟨hind0, hind1, hrk0, hrk1, isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
    ⟨hdep_pair, fun q hq ↦ ?_⟩, hrk_pair⟩
  rcases mem_insert_iff.mp hq with rfl | hq1
  · exact hind1.subset fun x hx ↦ (mem_insert_iff.mp hx.1).elim (fun h ↦ (hx.2 h).elim) id
  · rw [mem_singleton_iff] at hq1; subst hq1
    exact hind0.subset fun x hx ↦ (mem_insert_iff.mp hx.1).elim id fun h ↦ (hx.2 h).elim

/-- Bundled `[Nontrivial]` positive and negative witness for `TauCeti.SerreGraph.IsFrameIndep` on
`(rose (Fin 2)).Edge`. -/
theorem exists_nontrivial_isFrameIndep_and_not_isFrameIndep :
    ∃ (ψ : (rose (Fin 2)).E → ℤˣ), (rose (Fin 2)).IsGainAssignment ψ ∧
      (∃ F : Set (rose (Fin 2)).Edge, F.Nonempty ∧ (rose (Fin 2)).IsFrameIndep ψ F) ∧
      (∃ F : Set (rose (Fin 2)).Edge, F.Nonempty ∧ ¬ (rose (Fin 2)).IsFrameIndep ψ F) := by
  obtain ⟨hind0, _, _, _, hcirc, _⟩ := roseAllNegGain_circuit_witness
  exact ⟨roseAllNegGain, isGainAssignment_roseAllNegGain,
    ⟨{roseLoopEdge 0}, singleton_nonempty _,
      ((rose (Fin 2)).frameMatroid_indep_iff roseAllNegGain isGainAssignment_roseAllNegGain).mp
        hind0⟩,
    ⟨{roseLoopEdge 0, roseLoopEdge 1}, insert_nonempty _ _, fun h ↦ hcirc.not_indep
      (((rose (Fin 2)).frameMatroid_indep_iff roseAllNegGain isGainAssignment_roseAllNegGain).mpr
        h)⟩⟩

end Witnesses

end TauCeti.SerreGraph
