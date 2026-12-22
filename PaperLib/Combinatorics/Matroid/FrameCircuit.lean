module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Matroid
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Rank

/-!
# Circuits, Simplicity, Bridges, and Structural Rank Laws of Zaslavsky Frame Matroids

Extends `FrameMatroid` on a finite Serre graph `Γ : TauCeti.SerreGraph` with gain assignment
`ψ : Γ.E → G` into an arbitrary group `G`. Vertex-potential switching invariance
(`frameMatroid_switchGain`, `IsSwitchingEquiv.frameMatroid_eq`) already resides in
`FrameMatroid.Matroid`.

## Main declarations

* **Rank & independence**: `activeBalancedComponentCount`,
  `balancedComponentCount_eq_compl_add_active`, `frameRank_add_activeBalancedComponentCount`,
  `frameRank_eq_ncard_edgeVertexSpan_sub`, `frameRank_le_ncard_edgeVertexSpan`,
  `frameRank_le_ncard_of_subset_vertexSet`, `frameMatroid_indep_iff_forall_ncard_le_frameRank`,
  `frameMatroid_indep_iff_forall_component`, `frameMatroid_indep_of_isForest`,
  `frameMatroid_indep_component_dichotomy`.
* **Bridges & leaves**: `frameRank_insert_of_ne_components`,
  `frameRank_insert_of_notMem_edgeVertexSpan`, `mem_closure_frameMatroid_iff`,
  `indep_insert_iff_of_ne_of_isBalancedComponent`,
  `not_indep_insert_of_ne_of_not_isBalancedComponent`, `insert_leaf_indep_iff`.
* **Loops, parallels & simplicity**: `isBalancedOn_pair_of_same_ends_iff`,
  `frameMatroid_isLoop_iff`, `frameMatroid_isNonloop_iff`, `frameMatroid_loopless_iff`,
  `frameMatroid_not_indep_pair_iff`, `frameMatroid_rk_pair_eq_one_iff`,
  `restrict_frameMatroid_simple_iff`, `frameMatroid_simple_iff`,
  `restrict_frameMatroid_eq_unifOn_two`.
* **Circuits, cycles & handcuffs**: `dartDegree`, `dartDegree_empty`, `dartDegree_eq_zero_iff`,
  `isCircuit_ncard_eq_frameRank_add_one`, `isCircuit_exists_component_edgeSet_eq`,
  `isCircuit_two_le_dartDegree`, `frameMatroid_indep_isCycle_iff`,
  `frameMatroid_isCircuit_isCycle_iff`, `not_reachable_of_indep_of_two_unbalanced_components`,
  `not_indep_union_of_disjoint_unbalanced_sets`.
* **Witnesses**: `dipole`, `dipoleEdge`, `dipoleGain`, `dipole_balanced_unbalanced_witnesses`,
  `rose_loopless_simple_separation`.
-/

@[expose] public section
open Set Matroid
open scoped Graph
universe u v w

namespace TauCeti.SerreGraph

/-! ### 1. Support-vertex rank formula and componentwise independence -/

section SupportRankAndComponents
variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- Number of non-isolated (`E(C.1).Nonempty`) `ψ`-balanced components of `Γ.toGraph.restrict F`. -/
noncomputable def activeBalancedComponentCount (ψ : Γ.E → G) (F : Set Γ.Edge) : ℕ :=
  Nat.card {C : (Γ.toGraph.restrict F).ConnectedComponent //
    E(C.val).Nonempty ∧ Γ.IsBalancedComponent ψ F C}

/-- Definitional unfolding of `TauCeti.SerreGraph.activeBalancedComponentCount`. -/
theorem activeBalancedComponentCount_def (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.activeBalancedComponentCount ψ F = Nat.card {C : (Γ.toGraph.restrict F).ConnectedComponent //
      E(C.val).Nonempty ∧ Γ.IsBalancedComponent ψ F C} := rfl

private lemma isolated_component_vertexSet (F : Set Γ.Edge) {v : Γ.V}
    (hv : v ∉ Γ.toGraph.edgeVertexSpan F) :
    V(((Γ.toGraph.restrict F).connectedComponentOf v (by simp)).val) = {v} := by
  refine Set.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸
    Graph.mem_vertexSet_connectedComponentOf_self (by simp)⟩
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
    ((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hw)
  cases p with
  | nil => rfl
  | @cons _ _ _ q hq _ =>
    exact (hv (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨q, hq.1, hq.2.inc_left⟩)).elim

private lemma component_isolated_iff (F : Set Γ.Edge)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    E(C.val) = ∅ ↔ ∃ v ∉ Γ.toGraph.edgeVertexSpan F, V(C.val) = {v} := by
  refine ⟨fun hE ↦ ?_, fun ⟨v, hv, hV⟩ ↦ eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_⟩
  · obtain ⟨v, hv⟩ := C.property.nonempty
    refine ⟨v, fun hspan ↦ ?_, Set.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hv⟩⟩
    · obtain ⟨q, hqF, y, hl⟩ := Graph.mem_edgeVertexSpan_iff_exists_inc.mp hspan
      have hm := (C.property.isInducedSubgraph.isLink_of_mem_mem
        (⟨hqF, hl⟩ : (Γ.toGraph.restrict F).IsLink q v y) hv
        (C.property.isClosedSubgraph.mem_vertexSet_of_reachable hv
          (Graph.IsLink.reachable ⟨hqF, hl⟩))).edge_mem; rw [hE] at hm; exact hm
    · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (C.property.connected.reachable hv hw)
      cases p with
      | nil => exact rfl
      | cons _ hq _ => have hm := hq.edge_mem; rw [hE] at hm; exact hm.elim
  · obtain ⟨_, _, hxy⟩ := C.val.exists_isLink_of_mem_edgeSet hq
    exact hv (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨q, (hxy.mono C.property.le).1,
      (mem_singleton_iff.mp (hV ▸ hxy.left_mem)) ▸ (hxy.mono C.property.le).2.inc_left⟩)

private lemma isBalancedComponent_of_edgeSet_empty (ψ : Γ.E → G) (F : Set Γ.Edge)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) (hE : E(C.val) = ∅) :
    Γ.IsBalancedComponent ψ F C := by
  rw [isBalancedComponent_iff, ← Γ.edgePreimageDarts_edgeSet_component C, hE,
    edgePreimageDarts_empty]; exact Γ.isBalancedOn_empty ψ

variable [Finite Γ.V]

private lemma finite_components (F : Set Γ.Edge) :
    Finite (Γ.toGraph.restrict F).ConnectedComponent := by
  have : Finite V(Γ.toGraph.restrict F) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  infer_instance

/-- Balanced components split into isolated vertices outside `edgeVertexSpan F` and active ones. -/
theorem balancedComponentCount_eq_compl_add_active (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.balancedComponentCount ψ F =
      (Γ.toGraph.edgeVertexSpan F)ᶜ.ncard + Γ.activeBalancedComponentCount ψ F := by
  classical
  have := Γ.finite_components F
  let e1 : {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C} ≃
      {C // E(C.val) = ∅ ∧ Γ.IsBalancedComponent ψ F C} ⊕
      {C // E(C.val).Nonempty ∧ Γ.IsBalancedComponent ψ F C} :=
    ⟨fun ⟨C, h⟩ ↦ if hne : E(C.val).Nonempty then .inr ⟨C, hne, h⟩
        else .inl ⟨C, not_nonempty_iff_eq_empty.mp hne, h⟩,
      Sum.elim (fun ⟨C, _, h⟩ ↦ ⟨C, h⟩) (fun ⟨C, _, h⟩ ↦ ⟨C, h⟩),
      fun ⟨C, _⟩ ↦ by by_cases hne : E(C.val).Nonempty <;> simp [hne],
      by rintro (⟨C, hE, _⟩ | ⟨C, hne, _⟩) <;> simp [*]⟩
  let f : ↑(Γ.toGraph.edgeVertexSpan F)ᶜ → {C : (Γ.toGraph.restrict F).ConnectedComponent //
      E(C.val) = ∅ ∧ Γ.IsBalancedComponent ψ F C} := fun ⟨v, hv⟩ ↦
    let Cv := (Γ.toGraph.restrict F).connectedComponentOf v (by simp)
    have hE := (Γ.component_isolated_iff F Cv).mpr ⟨v, hv, Γ.isolated_component_vertexSet F hv⟩
    ⟨Cv, hE, Γ.isBalancedComponent_of_edgeSet_empty ψ F Cv hE⟩
  have hf : Function.Bijective f := ⟨fun ⟨_, hv₁⟩ ⟨_, hv₂⟩ hEq ↦ Subtype.ext <| by
      have hV := congrArg (fun x ↦ V(x.val.val)) hEq
      rw [Γ.isolated_component_vertexSet F hv₁, Γ.isolated_component_vertexSet F hv₂] at hV
      exact singleton_eq_singleton_iff.mp hV,
    fun ⟨C, hE, _⟩ ↦ let ⟨v, hv, hV⟩ := (Γ.component_isolated_iff F C).mp hE
      ⟨⟨v, hv⟩, Subtype.ext (C.eq_connectedComponentOf (hV.symm ▸ mem_singleton v)).symm⟩⟩
  rw [balancedComponentCount_def, activeBalancedComponentCount_def, Nat.card_congr e1,
    Nat.card_sum, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_coe_set_eq]

/-- **Additive Support-Vertex Rank Law**: `frameRank + activeBalancedComponentCount = |V(F)|`. -/
theorem frameRank_add_activeBalancedComponentCount (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.frameRank ψ F + Γ.activeBalancedComponentCount ψ F = (Γ.toGraph.edgeVertexSpan F).ncard := by
  have := Γ.balancedComponentCount_eq_compl_add_active ψ F
  have := Γ.balancedComponentCount_add_frameRank ψ F
  have : (Γ.toGraph.edgeVertexSpan F)ᶜ.ncard + (Γ.toGraph.edgeVertexSpan F).ncard = Nat.card Γ.V :=
    by simpa [Set.ncard_univ, add_comm] using Set.ncard_add_ncard_compl (Γ.toGraph.edgeVertexSpan F)
  omega

/-- **Support-Vertex Frame Rank Formula**: `frameRank ψ F = |V(F)| - activeBalanced`. -/
theorem frameRank_eq_ncard_edgeVertexSpan_sub (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.frameRank ψ F = (Γ.toGraph.edgeVertexSpan F).ncard - Γ.activeBalancedComponentCount ψ F :=
  Nat.eq_sub_of_add_eq (Γ.frameRank_add_activeBalancedComponentCount ψ F)

/-- `Γ.frameRank ψ F` never exceeds `(Γ.toGraph.edgeVertexSpan F).ncard`. -/
theorem frameRank_le_ncard_edgeVertexSpan (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.frameRank ψ F ≤ (Γ.toGraph.edgeVertexSpan F).ncard := by
  have := Γ.frameRank_add_activeBalancedComponentCount ψ F; omega

/-- Any `F` supported in `S : Set Γ.V` satisfies `frameRank ψ F ≤ S.ncard`, with strict `+ 1 ≤`
whenever `F` has a non-isolated `ψ`-balanced component. -/
theorem frameRank_le_ncard_of_subset_vertexSet (ψ : Γ.E → G) {F : Set Γ.Edge} {S : Set Γ.V}
    (hS : Γ.toGraph.edgeVertexSpan F ⊆ S) :
    Γ.frameRank ψ F ≤ S.ncard ∧ ((∃ C : (Γ.toGraph.restrict F).ConnectedComponent,
      E(C.val).Nonempty ∧ Γ.IsBalancedComponent ψ F C) → Γ.frameRank ψ F + 1 ≤ S.ncard) := by
  have := Set.ncard_le_ncard hS (toFinite S)
  have := Γ.frameRank_add_activeBalancedComponentCount ψ F
  refine ⟨by omega, fun ⟨C, hne, hbal⟩ ↦ ?_⟩
  have := Γ.finite_components F
  have : 0 < Γ.activeBalancedComponentCount ψ F := @Nat.card_pos _ ⟨⟨C, hne, hbal⟩⟩ inferInstance
  omega

private lemma component_cyclomatic_ident {F : Set Γ.Edge} (hF : F.Finite)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    V(C.val).ncard + C.val.cyclomaticNumber = E(C.val).ncard + 1 ∧
      (C.val.cyclomaticNumber = 0 ↔ C.val.IsForest) := by
  have hV : Finite V(C.val) := ((toFinite (Set.univ : Set Γ.V)).subset (by simp)).to_subtype
  have hE : Finite E(C.val) :=
    (hF.subset fun _ hq ↦ by simpa using C.property.le.edgeSet_mono hq).to_subtype
  have := @Graph.ncard_vertexSet_add_cyclomaticNumber _ _ C.val hV hE
  have := Graph.componentCount_eq_one_iff.mpr C.property.connected
  exact ⟨by omega, @Graph.cyclomaticNumber_eq_zero_iff_isForest _ _ C.val hV hE⟩

variable [Finite Γ.E]

private lemma sum_ncard_components (F : Set Γ.Edge)
    [Fintype (Γ.toGraph.restrict F).ConnectedComponent] :
    (∑ C : (Γ.toGraph.restrict F).ConnectedComponent, V(C.val).ncard = Nat.card Γ.V) ∧
    (∑ C : (Γ.toGraph.restrict F).ConnectedComponent, E(C.val).ncard = F.ncard) := by
  let fV : (Σ C : (Γ.toGraph.restrict F).ConnectedComponent, V(C.val)) → Γ.V := fun x ↦ x.2.val
  have hfV : Function.Bijective fV := ⟨fun ⟨_, _, hv₁⟩ ⟨_, _, hv₂⟩ h ↦ by
      dsimp only [fV] at h; subst h; cases Graph.ConnectedComponent.eq_of_mem_of_mem hv₁ hv₂; rfl,
    fun v ↦ ⟨⟨(Γ.toGraph.restrict F).connectedComponentOf v (by simp), v,
      Graph.mem_vertexSet_connectedComponentOf_self (by simp)⟩, rfl⟩⟩
  let fE : (Σ C : (Γ.toGraph.restrict F).ConnectedComponent, E(C.val)) → F :=
    fun ⟨C, q, hq⟩ ↦ ⟨q, by simpa using C.property.le.edgeSet_mono hq⟩
  have hfE : Function.Bijective fE := ⟨(fun ⟨C₁, _, hq₁⟩ ⟨C₂, _, hq₂⟩ h ↦ by
      cases congrArg Subtype.val h; obtain ⟨_, _, h₁⟩ := C₁.val.exists_isLink_of_mem_edgeSet hq₁
      obtain ⟨_, _, h₂⟩ := C₂.val.exists_isLink_of_mem_edgeSet hq₂
      cases ((h₁.mono C₁.property.le).2.inc_left.eq_or_eq_of_isLink
        (h₂.mono C₂.property.le).2).elim
        (fun hx ↦ Graph.ConnectedComponent.eq_of_mem_of_mem h₁.left_mem (hx ▸ h₂.left_mem))
        (fun hx ↦ Graph.ConnectedComponent.eq_of_mem_of_mem h₁.left_mem (hx ▸ h₂.right_mem)); rfl),
    (fun ⟨q, hqF⟩ ↦ by
      obtain ⟨e, rfl⟩ := Γ.edge_surjective q
      let C := (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e) (by simp)
      have hl : (Γ.toGraph.restrict F).IsLink (Γ.edge e) (Γ.src e) (Γ.tgt e) :=
        ⟨hqF, Γ.toGraph_isLink_edge_src_tgt e⟩
      have hsrc := Graph.mem_vertexSet_connectedComponentOf_self (G := Γ.toGraph.restrict F)
        (x := Γ.src e) (by simp)
      exact ⟨⟨C, Γ.edge e, (C.property.isInducedSubgraph.isLink_of_mem_mem hl hsrc
        (C.property.isClosedSubgraph.mem_vertexSet_of_reachable hsrc hl.reachable)).edge_mem⟩,
        rfl⟩)⟩
  constructor <;> simp_rw [← Nat.card_coe_set_eq, ← Nat.card_sigma]
  · exact Nat.card_congr (Equiv.ofBijective fV hfV)
  · exact Nat.card_congr (Equiv.ofBijective fE hfE)

/-- **Subset-Rank Independence Criterion**: `Indep F ↔ ∀ F' ⊆ F, F'.ncard ≤ frameRank ψ F'`. -/
theorem frameMatroid_indep_iff_forall_ncard_le_frameRank (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) :
    (Γ.frameMatroid ψ hψ).Indep F ↔ ∀ F' ⊆ F, F'.ncard ≤ Γ.frameRank ψ F' :=
  ⟨fun hF F' hF' ↦ by rw [← Γ.frameMatroid_rk_eq ψ hψ F', (hF.subset hF').rk_eq_ncard], fun h ↦ by
    rw [frameMatroid_indep_iff, ← frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite F)]
    exact le_antisymm (Γ.frameMatroid_rk_eq ψ hψ F ▸ (Γ.frameMatroid ψ hψ).rk_le_ncard
      (toFinite F)) (h F Subset.rfl)⟩

/-- **Componentwise Independence Criterion**: `F` is independent iff every component `C` of
`Γ.toGraph.restrict F` satisfies `E(C.1).ncard + (if balanced C then 1 else 0) ≤ V(C.1).ncard`. -/
theorem frameMatroid_indep_iff_forall_component (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) [DecidablePred (Γ.IsBalancedComponent ψ F)] :
    (Γ.frameMatroid ψ hψ).Indep F ↔ ∀ C : (Γ.toGraph.restrict F).ConnectedComponent,
      E(C.val).ncard + (if Γ.IsBalancedComponent ψ F C then 1 else 0) ≤ V(C.val).ncard := by
  have := Γ.finite_components F
  let : Fintype (Γ.toGraph.restrict F).ConnectedComponent := Fintype.ofFinite _
  refine ⟨fun hF C ↦ ?_, fun hall ↦ ?_⟩
  · have hF' := (Γ.frameMatroid_indep_iff ψ hψ).mp hF
    by_cases hE : E(C.val).Nonempty
    · have hsub : E(C.val) ⊆ F := fun _ hq ↦ by simpa using C.property.le.edgeSet_mono hq
      have hspan := Γ.edgeVertexSpan_edgeSet_component C hE; split_ifs with hbal
      · exact hspan ▸ hF'.ncard_add_one_le_of_isBalancedOn hsub hE
          ((Γ.edgePreimageDarts_edgeSet_component C).symm ▸ hbal)
      · rw [← hspan, add_zero]; exact hF'.ncard_le hsub hE
    · have hE0 := not_nonempty_iff_eq_empty.mp hE
      have hVp : 1 ≤ V(C.val).ncard := (Set.ncard_pos (toFinite _)).mpr C.property.nonempty
      simp [hE0, Γ.isBalancedComponent_of_edgeSet_empty ψ F C hE0, hVp]
  · have heq : ∀ C, E(C.val).ncard + (if Γ.IsBalancedComponent ψ F C then 1 else 0) =
        V(C.val).ncard := fun C ↦ by
      obtain ⟨_, hfor⟩ := Γ.component_cyclomatic_ident (toFinite F) C
      have hle := hall C; split_ifs at hle ⊢ with hbal
      · omega
      · have := hfor.not.mpr fun hf ↦ hbal (isBalancedComponent_of_isForest hψ C hf); omega
    have hsumb : (∑ C : (Γ.toGraph.restrict F).ConnectedComponent,
        if Γ.IsBalancedComponent ψ F C then 1 else 0) = Γ.balancedComponentCount ψ F := by
      rw [balancedComponentCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.sum_boole, Nat.cast_id]
    obtain ⟨hsumV, hsumE⟩ := Γ.sum_ncard_components F
    have : F.ncard + Γ.balancedComponentCount ψ F = Nat.card Γ.V := by
      rw [← hsumE, ← hsumb, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun C _ ↦ heq C, hsumV]
    rw [frameMatroid_indep_iff, ← frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite F),
      frameRank_def]; omega

/-- Every forest geometric-edge subset `F` is independent in `Γ.frameMatroid ψ hψ`. -/
theorem frameMatroid_indep_of_isForest (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} (hfor : (Γ.toGraph.restrict F).IsForest) : (Γ.frameMatroid ψ hψ).Indep F := by
  classical rw [Γ.frameMatroid_indep_iff_forall_component ψ hψ F]; intro C
  have hCfor := hfor.anti C.property.le
  obtain ⟨_, hiff⟩ := Γ.component_cyclomatic_ident (toFinite F) C
  have := hiff.mpr hCfor; simp only [isBalancedComponent_of_isForest hψ C hCfor, ↓reduceIte]; omega

/-- **Component Dichotomy**: every component of an independent set `F` is either a balanced tree
(`|E| + 1 = |V|`) or an unbalanced unicyclic component (`|E| = |V|`, `cyclomaticNumber = 1`). -/
theorem frameMatroid_indep_component_dichotomy (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} (hF : (Γ.frameMatroid ψ hψ).Indep F)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    (C.val.IsForest ∧ Γ.IsBalancedComponent ψ F C ∧ E(C.val).ncard + 1 = V(C.val).ncard) ∨
      (¬ Γ.IsBalancedComponent ψ F C ∧ E(C.val).ncard = V(C.val).ncard ∧
        C.val.cyclomaticNumber = 1) := by
  classical have hle := (Γ.frameMatroid_indep_iff_forall_component ψ hψ F).mp hF C
  obtain ⟨_, hfor⟩ := Γ.component_cyclomatic_ident (toFinite F) C
  by_cases hbal : Γ.IsBalancedComponent ψ F C
  · simp only [hbal, ↓reduceIte] at hle; exact Or.inl ⟨hfor.mp (by omega), hbal, by omega⟩
  · simp only [hbal, ↓reduceIte, add_zero] at hle
    have := hfor.not.mpr fun hf ↦ hbal (isBalancedComponent_of_isForest hψ C hf)
    exact Or.inr ⟨hbal, by omega, by omega⟩

end SupportRankAndComponents

/-! ### 2. Single-edge rank steps, closure, bridges, and leaf insertion -/

section BridgesAndLeaves
variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

private lemma notMem_of_ne_components {F : Set Γ.Edge} {e₀ : Γ.E}
    (hne : (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp) ≠
      (Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp)) : Γ.edge e₀ ∉ F :=
  fun hm ↦ hne ((Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mpr
    (Graph.IsLink.reachable (G := Γ.toGraph.restrict F) (e := Γ.edge e₀)
      ⟨hm, Γ.toGraph_isLink_edge_src_tgt e₀⟩))

variable [Finite Γ.V]

/-- **Bridge Rank Dichotomy**: inserting a bridge between distinct components increases
`frameRank` by `1` if at least one is balanced, and leaves it unchanged if both are unbalanced. -/
theorem frameRank_insert_of_ne_components {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} {e₀ : Γ.E}
    (hne : (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp) ≠
      (Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp)) :
    ((Γ.IsBalancedComponent ψ F ((Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp)) ∨
      Γ.IsBalancedComponent ψ F ((Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp)))
      → Γ.frameRank ψ (insert (Γ.edge e₀) F) = Γ.frameRank ψ F + 1) ∧
    ((¬ Γ.IsBalancedComponent ψ F ((Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp))
      ∧ ¬ Γ.IsBalancedComponent ψ F
        ((Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp))) →
      Γ.frameRank ψ (insert (Γ.edge e₀) F) = Γ.frameRank ψ F) := by
  have hstep := (show Γ.frameRank ψ (insert (Γ.edge e₀) F) = Γ.frameRank ψ F ↔
      Γ.balancedComponentCount ψ (insert (Γ.edge e₀) F) = Γ.balancedComponentCount ψ F by
    have := Γ.balancedComponentCount_le_card ψ F
    have := Γ.balancedComponentCount_le_card ψ (insert (Γ.edge e₀) F)
    rw [frameRank_def, frameRank_def]; omega).trans
      (Γ.balancedComponentCount_insert_step hψ F e₀).2
  refine ⟨fun hbal ↦ (frameRank_insert_eq_or_eq_add_one hψ F (Γ.edge e₀)).resolve_left fun heq ↦ ?_,
    fun ⟨hns, hnt⟩ ↦ hstep.mpr (Or.inr ⟨hne, hns, hnt⟩)⟩
  rcases hstep.mp heq with ⟨h, _⟩ | ⟨_, hns, hnt⟩; exacts [hne h, hbal.elim hns hnt]

/-- **Leaf Insertion Rank Step**: adding a link with an endpoint outside `edgeVertexSpan F`
increases `Γ.frameRank ψ` by `1`. -/
theorem frameRank_insert_of_notMem_edgeVertexSpan {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} {e₀ : Γ.E} (hnonloop : Γ.src e₀ ≠ Γ.tgt e₀)
    (hleaf : Γ.src e₀ ∉ Γ.toGraph.edgeVertexSpan F ∨ Γ.tgt e₀ ∉ Γ.toGraph.edgeVertexSpan F) :
    Γ.frameRank ψ (insert (Γ.edge e₀) F) = Γ.frameRank ψ F + 1 := by
  have step : ∀ {d : Γ.E}, Γ.src d ≠ Γ.tgt d → Γ.tgt d ∉ Γ.toGraph.edgeVertexSpan F →
      Γ.frameRank ψ (insert (Γ.edge d) F) = Γ.frameRank ψ F + 1 := fun {d} hnl ht ↦ by
    have hV := Γ.isolated_component_vertexSet F ht
    refine (Γ.frameRank_insert_of_ne_components hψ (fun hEq ↦ hnl (mem_singleton_iff.mp (hV ▸ ?_)))
      ).1 (Or.inr (Γ.isBalancedComponent_of_edgeSet_empty ψ F _
        ((Γ.component_isolated_iff F _).mpr ⟨Γ.tgt d, ht, hV⟩)))
    rw [← hEq]; exact Graph.mem_vertexSet_connectedComponentOf_self (by simp)
  rcases hleaf with hs | ht
  · rw [← Γ.edge_rev e₀]
    exact step (d := Γ.rev e₀) (by simp [hnonloop.symm]) (by simpa only [Γ.tgt_rev] using hs)
  · exact step hnonloop ht

variable [Finite Γ.E]

/-- Membership in `(Γ.frameMatroid ψ hψ).closure F` equals invariance of `Γ.frameRank ψ`. -/
theorem mem_closure_frameMatroid_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) (q : Γ.Edge) :
    q ∈ (Γ.frameMatroid ψ hψ).closure F ↔ Γ.frameRank ψ (insert q F) = Γ.frameRank ψ F := by
  rw [(Γ.frameMatroid ψ hψ).mem_closure_iff_rk_insert_eq (e := q)
    ((Γ.frameMatroid ψ hψ).isRkFinite_set F) (by simp), Γ.frameMatroid_rk_eq, Γ.frameMatroid_rk_eq]

/-- Inserting a bridge between distinct components of `F`, at least one balanced, preserves
independence in `Γ.frameMatroid ψ hψ`. -/
theorem indep_insert_iff_of_ne_of_isBalancedComponent (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} {e₀ : Γ.E}
    (hne : (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp) ≠
      (Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp))
    (hbal : Γ.IsBalancedComponent ψ F ((Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀)
        (by simp)) ∨ Γ.IsBalancedComponent ψ F ((Γ.toGraph.restrict F).connectedComponentOf
        (Γ.tgt e₀) (by simp))) :
    (Γ.frameMatroid ψ hψ).Indep (insert (Γ.edge e₀) F) ↔ (Γ.frameMatroid ψ hψ).Indep F := by
  rw [frameMatroid_indep_iff, frameMatroid_indep_iff,
    ← frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite _),
    ← frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite F),
    Set.ncard_insert_of_notMem (Γ.notMem_of_ne_components hne) (toFinite F),
    (Γ.frameRank_insert_of_ne_components hψ hne).1 hbal]; omega

/-- Inserting a bridge between two distinct unbalanced components of `F` yields a dependent set. -/
theorem not_indep_insert_of_ne_of_not_isBalancedComponent (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) {F : Set Γ.Edge} {e₀ : Γ.E}
    (hne : (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp) ≠
      (Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp))
    (hns : ¬ Γ.IsBalancedComponent ψ F ((Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀)
      (by simp))) (hnt : ¬ Γ.IsBalancedComponent ψ F
      ((Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp))) :
    ¬ (Γ.frameMatroid ψ hψ).Indep (insert (Γ.edge e₀) F) := fun hind ↦
  ((hind.subset (subset_insert _ _)).notMem_closure_iff_of_notMem
    (Γ.notMem_of_ne_components hne) (by simp)).mpr hind
    ((Γ.mem_closure_frameMatroid_iff ψ hψ F (Γ.edge e₀)).mpr
      ((Γ.frameRank_insert_of_ne_components hψ hne).2 ⟨hns, hnt⟩))

/-- **Leaf Independence Invariance**: inserting a link edge with an endpoint outside
`edgeVertexSpan F` preserves independence (so `Γ.edge e₀ ∉ closure F`). -/
theorem insert_leaf_indep_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) {F : Set Γ.Edge}
    {e₀ : Γ.E} (hnonloop : Γ.src e₀ ≠ Γ.tgt e₀)
    (hleaf : Γ.src e₀ ∉ Γ.toGraph.edgeVertexSpan F ∨ Γ.tgt e₀ ∉ Γ.toGraph.edgeVertexSpan F) :
    (Γ.frameMatroid ψ hψ).Indep (insert (Γ.edge e₀) F) ↔ (Γ.frameMatroid ψ hψ).Indep F := by
  have hnot : Γ.edge e₀ ∉ F := fun hm ↦ by
    have hl := Γ.toGraph_isLink_edge_src_tgt e₀
    exact hleaf.elim (· (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨_, hm, hl.inc_left⟩))
      (· (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨_, hm, hl.inc_right⟩))
  rw [frameMatroid_indep_iff, frameMatroid_indep_iff,
    ← frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite _),
    ← frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite F),
    Γ.frameRank_insert_of_notMem_edgeVertexSpan hψ hnonloop hleaf,
    Set.ncard_insert_of_notMem hnot (toFinite F)]; omega

end BridgesAndLeaves

/-! ### 3. Loops, parallel edges, simplicity, and rank-2 line restrictions -/

section LoopsParallelSimple
variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- Two parallel links with identical oriented endpoints are `ψ`-balanced iff `ψ e₁ = ψ e₂`. -/
theorem isBalancedOn_pair_of_same_ends_iff {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {e₁ e₂ : Γ.E} (hsrc : Γ.src e₁ = Γ.src e₂) (htgt : Γ.tgt e₁ = Γ.tgt e₂)
    (hnl : Γ.src e₁ ≠ Γ.tgt e₁) :
    Γ.IsBalancedOn ψ (Γ.edgePreimageDarts {Γ.edge e₁, Γ.edge e₂}) ↔ ψ e₁ = ψ e₂ := by
  rw [hψ.isBalancedOn_iff_exists_potential (fun _ hd ↦ Γ.rev_mem_edgePreimageDarts hd)]
  refine ⟨fun ⟨η, hη⟩ ↦ (by have h1 := hη e₁ (by simp); rw [hsrc, htgt] at h1
                            exact h1.trans (hη e₂ (by simp)).symm), fun heq ↦ ?_⟩
  classical refine ⟨fun v ↦ if v = Γ.src e₁ then ψ e₁ else 1, fun d hd ↦ ?_⟩
  rcases (show Γ.edge d = Γ.edge e₁ ∨ Γ.edge d = Γ.edge e₂ from hd) with h1 | h2
  · rcases (Γ.edge_eq_iff d e₁).mp h1 with hd1 | hd1 <;> simp [hd1, hnl.symm, hψ e₁]
  · rcases (Γ.edge_eq_iff d e₂).mp h2 with hd2 | hd2 <;>
      simp [hd2, ← hsrc, ← htgt, hnl.symm, hψ e₂, heq]

private lemma edgeVertexSpan_pair (e₁ e₂ : Γ.E) :
    Γ.toGraph.edgeVertexSpan {Γ.edge e₁, Γ.edge e₂} =
      {Γ.src e₁, Γ.tgt e₁} ∪ {Γ.src e₂, Γ.tgt e₂} := by
  rw [← Set.singleton_union, Graph.edgeVertexSpan_union,
    Γ.toGraph.edgeVertexSpan_singleton_eq_pair (Γ.toGraph_isLink_edge_src_tgt e₁),
    Γ.toGraph.edgeVertexSpan_singleton_eq_pair (Γ.toGraph_isLink_edge_src_tgt e₂)]

variable [Finite Γ.V] [Finite Γ.E]

/-- **Loop Characterization**: `Γ.edge e` is a matroid loop iff `Γ.src e = Γ.tgt e ∧ ψ e = 1`. -/
theorem frameMatroid_isLoop_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) (e : Γ.E) :
    (Γ.frameMatroid ψ hψ).IsLoop (Γ.edge e) ↔ Γ.src e = Γ.tgt e ∧ ψ e = 1 := by
  by_cases hloop : Γ.src e = Γ.tgt e
  · rw [Γ.frameMatroid_isLoop_of_loop_iff ψ hψ hloop, and_iff_right hloop]
  · simp only [hloop, false_and, iff_false]
    have hind : (Γ.frameMatroid ψ hψ).Indep {Γ.edge e} := by
      rw [← insert_empty_eq]
      exact (Γ.insert_leaf_indep_iff ψ hψ hloop (Or.inr (by simp))).mpr (by simp)
    exact ((Γ.frameMatroid ψ hψ).singleton_not_indep (by simp)).not.mp (not_not.mpr hind)

/-- **Nonloop Characterization**: `Γ.edge e` is a nonloop iff `e` is a link or unbalanced loop. -/
theorem frameMatroid_isNonloop_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) (e : Γ.E) :
    (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e) ↔ Γ.src e ≠ Γ.tgt e ∨ ψ e ≠ 1 := by
  rw [← Matroid.not_isLoop_iff (by simp), Γ.frameMatroid_isLoop_iff ψ hψ e, not_and_or]

/-- `Γ.frameMatroid ψ hψ` is loopless iff no graph loop carries gain `1`. -/
theorem frameMatroid_loopless_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    (Γ.frameMatroid ψ hψ).Loopless ↔ ∀ e : Γ.E, Γ.src e = Γ.tgt e → ψ e ≠ 1 := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  refine ⟨fun h e hl h1 ↦ h (Γ.edge e) (by simp) ((Γ.frameMatroid_isLoop_iff ψ hψ e).mpr ⟨hl, h1⟩),
    fun h q _ hL ↦ ?_⟩
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  exact (Γ.frameMatroid_isLoop_iff ψ hψ e).mp hL |> fun ⟨hl, h1⟩ ↦ h e hl h1

private lemma indep_pair_of_loop_of_link (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) {e₁ e₂ : Γ.E}
    (hl1 : Γ.src e₁ = Γ.tgt e₁) (hnl1 : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₁))
    (hl2 : Γ.src e₂ ≠ Γ.tgt e₂) : (Γ.frameMatroid ψ hψ).Indep {Γ.edge e₁, Γ.edge e₂} := by
  have hsp : Γ.toGraph.edgeVertexSpan {Γ.edge e₁} = {Γ.src e₁} := by
    rw [Γ.toGraph.edgeVertexSpan_singleton_eq_pair (Γ.toGraph_isLink_edge_src_tgt e₁), ← hl1,
      pair_eq_singleton]
  have hleaf : Γ.src e₂ ∉ Γ.toGraph.edgeVertexSpan {Γ.edge e₁} ∨
      Γ.tgt e₂ ∉ Γ.toGraph.edgeVertexSpan {Γ.edge e₁} := by rw [hsp]; grind
  rw [pair_comm]; exact (Γ.insert_leaf_indep_iff ψ hψ hl2 hleaf).mpr hnl1.indep

private lemma indep_pair_iff_ncard_and_bal (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {e₁ e₂ : Γ.E} (hne : Γ.edge e₁ ≠ Γ.edge e₂)
    (hnl₁ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₁))
    (hnl₂ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₂)) :
    (Γ.frameMatroid ψ hψ).Indep {Γ.edge e₁, Γ.edge e₂} ↔
      2 ≤ (Γ.toGraph.edgeVertexSpan {Γ.edge e₁, Γ.edge e₂}).ncard ∧
      (Γ.IsBalancedOn ψ (Γ.edgePreimageDarts {Γ.edge e₁, Γ.edge e₂}) →
        3 ≤ (Γ.toGraph.edgeVertexSpan {Γ.edge e₁, Γ.edge e₂}).ncard) := by
  rw [frameMatroid_indep_iff, isFrameIndep_iff, and_iff_right (toFinite _)]
  refine ⟨fun h ↦ by simpa [Set.ncard_pair hne] using h _ Subset.rfl (insert_nonempty _ _),
    fun ⟨h2, h3⟩ F' hF' hne' ↦ ?_⟩
  by_cases h1 : Γ.edge e₁ ∈ F' <;> by_cases h2' : Γ.edge e₂ ∈ F'
  · rw [Subset.antisymm hF' (pair_subset h1 h2'), Set.ncard_pair hne]; exact ⟨h2, h3⟩
  · have : F' = {Γ.edge e₁} := by grind
    subst this; exact ((Γ.frameMatroid_indep_iff ψ hψ).mp hnl₁.indep).2 _ Subset.rfl hne'
  · have : F' = {Γ.edge e₂} := by grind
    subst this; exact ((Γ.frameMatroid_indep_iff ψ hψ).mp hnl₂.indep).2 _ Subset.rfl hne'
  · obtain ⟨_, hy⟩ := hne'; grind

private lemma not_indep_pair_of_same_link (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {e₁ e₂ : Γ.E} (hne : Γ.edge e₁ ≠ Γ.edge e₂)
    (hnl₁ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₁))
    (hnl₂ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₂))
    (hl1 : Γ.src e₁ ≠ Γ.tgt e₁) (hs : Γ.src e₁ = Γ.src e₂) (ht : Γ.tgt e₁ = Γ.tgt e₂) :
    ¬ (Γ.frameMatroid ψ hψ).Indep {Γ.edge e₁, Γ.edge e₂} ↔ ψ e₁ = ψ e₂ := by
  have hEq : Γ.toGraph.edgeVertexSpan {Γ.edge e₁, Γ.edge e₂} = {Γ.src e₁, Γ.tgt e₁} := by
    rw [Γ.edgeVertexSpan_pair, ← hs, ← ht, union_self]
  rw [Γ.indep_pair_iff_ncard_and_bal ψ hψ hne hnl₁ hnl₂, hEq, Set.ncard_pair hl1,
    Γ.isBalancedOn_pair_of_same_ends_iff hψ hs ht hl1]
  exact ⟨fun h ↦ by_contra fun h' ↦ h ⟨le_rfl, fun g ↦ (h' g).elim⟩,
    fun heq ⟨_, hi⟩ ↦ by have := hi heq; omega⟩

/-- **Parallel-Pair Characterization**: for distinct nonloops `Γ.edge e₁ ≠ Γ.edge e₂`,
`{Γ.edge e₁, Γ.edge e₂}` is dependent iff both are loops at the same vertex, or both have the same
endpoints with matching gains up to reversal. -/
theorem frameMatroid_not_indep_pair_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {e₁ e₂ : Γ.E} (hne : Γ.edge e₁ ≠ Γ.edge e₂)
    (hnl₁ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₁))
    (hnl₂ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₂)) :
    ¬ (Γ.frameMatroid ψ hψ).Indep {Γ.edge e₁, Γ.edge e₂} ↔
      (Γ.src e₁ = Γ.tgt e₁ ∧ Γ.src e₂ = Γ.tgt e₂ ∧ Γ.src e₁ = Γ.src e₂) ∨
      (Γ.src e₁ = Γ.src e₂ ∧ Γ.tgt e₁ = Γ.tgt e₂ ∧ ψ e₁ = ψ e₂) ∨
      (Γ.src e₁ = Γ.tgt e₂ ∧ Γ.tgt e₁ = Γ.src e₂ ∧ ψ e₁ = (ψ e₂)⁻¹) := by
  by_cases hl1 : Γ.src e₁ = Γ.tgt e₁ <;> by_cases hl2 : Γ.src e₂ = Γ.tgt e₂
  · have hnb : ¬ Γ.IsBalancedOn ψ (Γ.edgePreimageDarts {Γ.edge e₁, Γ.edge e₂}) := fun hb ↦
      (((Γ.frameMatroid_isNonloop_iff ψ hψ e₁).mp hnl₁).resolve_left (not_not.mpr hl1))
        ((Γ.isBalancedOn_singleton_of_loop hψ hl1).mp
          (hb.mono (Γ.edgePreimageDarts_mono (singleton_subset_iff.mpr (mem_insert _ _)))))
    by_cases hsame : Γ.src e₁ = Γ.src e₂
    · have hEq : Γ.toGraph.edgeVertexSpan {Γ.edge e₁, Γ.edge e₂} = {Γ.src e₁} := by
        rw [Γ.edgeVertexSpan_pair, ← hl1, ← hl2, ← hsame]; ext; simp
      rw [Γ.indep_pair_iff_ncard_and_bal ψ hψ hne hnl₁ hnl₂, hEq, ncard_singleton]
      exact ⟨fun _ ↦ Or.inl ⟨hl1, hl2, hsame⟩, fun _ ⟨_, _⟩ ↦ by omega⟩
    · have hEq : Γ.toGraph.edgeVertexSpan {Γ.edge e₁, Γ.edge e₂} = {Γ.src e₁, Γ.src e₂} := by
        rw [Γ.edgeVertexSpan_pair, ← hl1, ← hl2]; ext; simp [or_comm]
      rw [Γ.indep_pair_iff_ncard_and_bal ψ hψ hne hnl₁ hnl₂, hEq, Set.ncard_pair hsame]; grind
  · have := Γ.indep_pair_of_loop_of_link ψ hψ hl1 hnl₁ hl2; grind
  · have : (Γ.frameMatroid ψ hψ).Indep {Γ.edge e₁, Γ.edge e₂} :=
      pair_comm _ _ ▸ Γ.indep_pair_of_loop_of_link ψ hψ hl2 hnl₂ hl1; grind
  · by_cases hsame : s(Γ.src e₁, Γ.tgt e₁) = s(Γ.src e₂, Γ.tgt e₂)
    · rcases Sym2.eq_iff.mp hsame with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [Γ.not_indep_pair_of_same_link ψ hψ hne hnl₁ hnl₂ hl1 hs ht]; grind
      · have hrev := Γ.not_indep_pair_of_same_link ψ hψ (e₁ := e₁) (e₂ := Γ.rev e₂)
          (by simpa using hne) hnl₁ (by simpa using hnl₂) hl1
          (by simpa using hs) (by simpa using ht)
        rw [Γ.edge_rev e₂, hψ e₂] at hrev; rw [hrev]; grind
    · have hleaf : Γ.src e₂ ∉ Γ.toGraph.edgeVertexSpan {Γ.edge e₁} ∨
          Γ.tgt e₂ ∉ Γ.toGraph.edgeVertexSpan {Γ.edge e₁} := by
        rw [Γ.toGraph.edgeVertexSpan_singleton_eq_pair (Γ.toGraph_isLink_edge_src_tgt e₁)]
        by_contra h; push Not at h; rcases h with ⟨h1 | h1, h2 | h2⟩
        exacts [hl2 (h1.trans h2.symm), hsame (Sym2.eq_iff.mpr (Or.inl ⟨h1.symm, h2.symm⟩)),
          hsame (Sym2.eq_iff.mpr (Or.inr ⟨h2.symm, h1.symm⟩)), hl2 (h1.trans h2.symm)]
      have : (Γ.frameMatroid ψ hψ).Indep {Γ.edge e₁, Γ.edge e₂} :=
        pair_comm _ _ ▸ (Γ.insert_leaf_indep_iff ψ hψ hl2 hleaf).mpr hnl₁.indep
      refine ⟨fun h ↦ (h this).elim, fun h ↦ ?_⟩
      rcases h with ⟨h1, _⟩ | ⟨hs, ht, _⟩ | ⟨hs, ht, _⟩
      exacts [(hl1 h1).elim, (hsame (Sym2.eq_iff.mpr (Or.inl ⟨hs, ht⟩))).elim,
        (hsame (Sym2.eq_iff.mpr (Or.inr ⟨hs, ht⟩))).elim]

/-- Rank-1 characterization for a pair of distinct matroid nonloops. -/
theorem frameMatroid_rk_pair_eq_one_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {e₁ e₂ : Γ.E} (hne : Γ.edge e₁ ≠ Γ.edge e₂)
    (hnl₁ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₁))
    (hnl₂ : (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e₂)) :
    (Γ.frameMatroid ψ hψ).rk {Γ.edge e₁, Γ.edge e₂} = 1 ↔
      (Γ.src e₁ = Γ.tgt e₁ ∧ Γ.src e₂ = Γ.tgt e₂ ∧ Γ.src e₁ = Γ.src e₂) ∨
      (Γ.src e₁ = Γ.src e₂ ∧ Γ.tgt e₁ = Γ.tgt e₂ ∧ ψ e₁ = ψ e₂) ∨
      (Γ.src e₁ = Γ.tgt e₂ ∧ Γ.tgt e₁ = Γ.src e₂ ∧ ψ e₁ = (ψ e₂)⁻¹) := by
  rw [← Γ.frameMatroid_not_indep_pair_iff ψ hψ hne hnl₁ hnl₂]
  have h1 : (Γ.frameMatroid ψ hψ).rk {Γ.edge e₁} = 1 := by rw [hnl₁.indep.rk_eq_ncard]; simp
  have hge : 1 ≤ (Γ.frameMatroid ψ hψ).rk {Γ.edge e₁, Γ.edge e₂} :=
    h1 ▸ (Γ.frameMatroid ψ hψ).rk_mono (singleton_subset_iff.mpr (mem_insert _ _))
  have hle : (Γ.frameMatroid ψ hψ).rk {Γ.edge e₁, Γ.edge e₂} ≤ 2 :=
    (Γ.frameMatroid ψ hψ).rk_le_ncard (toFinite _) |>.trans_eq (Set.ncard_pair hne)
  exact ⟨fun hrk hind ↦ by have := hind.rk_eq_ncard; rw [hrk, Set.ncard_pair hne] at this; omega,
    fun hnot ↦ by_contra fun _ ↦ hnot ((Γ.frameMatroid_indep_iff ψ hψ).mpr
      ((frameRank_eq_ncard_iff_isFrameIndep hψ (toFinite _)).mp
        ((show Γ.frameRank ψ {Γ.edge e₁, Γ.edge e₂} = 2 by
          rw [← Γ.frameMatroid_rk_eq ψ hψ]; omega).trans (Set.ncard_pair hne).symm)))⟩

/-- Simplicity criterion for a restriction `(Γ.frameMatroid ψ hψ) ↾ F` to `F : Set Γ.Edge`. -/
theorem restrict_frameMatroid_simple_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) :
    ((Γ.frameMatroid ψ hψ) ↾ F).Simple ↔
      (∀ e ∈ Γ.edgePreimageDarts F, Γ.src e = Γ.tgt e → ψ e ≠ 1) ∧
      (∀ e₁ ∈ Γ.edgePreimageDarts F, ∀ e₂ ∈ Γ.edgePreimageDarts F,
        Γ.src e₁ = Γ.tgt e₁ → Γ.src e₂ = Γ.tgt e₂ → Γ.src e₁ = Γ.src e₂ → Γ.edge e₁ = Γ.edge e₂) ∧
      (∀ e₁ ∈ Γ.edgePreimageDarts F, ∀ e₂ ∈ Γ.edgePreimageDarts F,
        Γ.src e₁ = Γ.src e₂ → Γ.tgt e₁ = Γ.tgt e₂ → ψ e₁ = ψ e₂ → Γ.edge e₁ = Γ.edge e₂) := by
  rw [Matroid.simple_iff_loopless_and_forall_pair_indep, Matroid.loopless_iff_forall_not_isLoop]
  simp only [Matroid.restrict_ground_eq, Matroid.restrict_indep_iff, pair_subset_iff,
    Matroid.restrict_isLoop_iff, frameMatroid_ground, mem_univ, not_true_eq_false, or_false]
  have mk_nl : ∀ (hL : ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e = Γ.tgt e → ψ e ≠ 1) {e : Γ.E},
      e ∈ Γ.edgePreimageDarts F → (Γ.frameMatroid ψ hψ).IsNonloop (Γ.edge e) := fun hL e he ↦
    (Γ.frameMatroid_isNonloop_iff ψ hψ e).mpr
      ((em (Γ.src e = Γ.tgt e)).elim (fun hl ↦ Or.inr (hL e he hl)) Or.inl)
  refine ⟨fun ⟨hL, hpair⟩ ↦ ?_, fun ⟨hL, hloop_u, hlink_u⟩ ↦ ?_⟩
  · have hL' : ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e = Γ.tgt e → ψ e ≠ 1 := fun e he hl h1 ↦
      hL (Γ.edge e) he ⟨he, (Γ.frameMatroid_isLoop_iff ψ hψ e).mpr ⟨hl, h1⟩⟩
    exact ⟨hL', fun e₁ h1 e₂ h2 hl1 hl2 hs ↦ by_contra fun hne ↦
        ((Γ.frameMatroid_not_indep_pair_iff ψ hψ hne (mk_nl hL' h1) (mk_nl hL' h2)).mpr
          (Or.inl ⟨hl1, hl2, hs⟩)) (hpair h1 h2).1,
      fun e₁ h1 e₂ h2 hs ht hg ↦ by_contra fun hne ↦
        ((Γ.frameMatroid_not_indep_pair_iff ψ hψ hne (mk_nl hL' h1) (mk_nl hL' h2)).mpr
          (Or.inr (Or.inl ⟨hs, ht, hg⟩))) (hpair h1 h2).1⟩
  · refine ⟨(fun q hq ⟨_, hloop⟩ ↦ by
      obtain ⟨e, rfl⟩ := Γ.edge_surjective q
      exact (Γ.frameMatroid_isLoop_iff ψ hψ e).mp hloop |> fun ⟨hl, h1⟩ ↦ hL e hq hl h1),
      fun q₁ q₂ hq1 hq2 ↦ ⟨?_, hq1, hq2⟩⟩
    obtain ⟨e₁, rfl⟩ := Γ.edge_surjective q₁; obtain ⟨e₂, rfl⟩ := Γ.edge_surjective q₂
    by_cases hEq : Γ.edge e₁ = Γ.edge e₂
    · rw [hEq, pair_eq_singleton]; exact (mk_nl hL hq2).indep
    · by_contra hdep; rcases (Γ.frameMatroid_not_indep_pair_iff ψ hψ hEq
        (mk_nl hL hq1) (mk_nl hL hq2)).mp hdep with ⟨hl1, hl2, hs⟩ | ⟨hs, ht, hg⟩ | ⟨hs, ht, hg⟩
      exacts [hEq (hloop_u e₁ hq1 e₂ hq2 hl1 hl2 hs), hEq (hlink_u e₁ hq1 e₂ hq2 hs ht hg),
        hEq ((hlink_u e₁ hq1 (Γ.rev e₂) (Γ.rev_mem_edgePreimageDarts hq2)
          (by simpa using hs) (by simpa using ht) (by rw [hψ e₂, hg])).trans (Γ.edge_rev e₂))]

/-- **Simplicity Characterization (`Matroid.Simple`)**: `Γ.frameMatroid ψ hψ` is simple iff there
are no balanced loops, at most one loop per vertex, and no distinct equal-gain parallel darts. -/
theorem frameMatroid_simple_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    (Γ.frameMatroid ψ hψ).Simple ↔ (∀ e : Γ.E, Γ.src e = Γ.tgt e → ψ e ≠ 1) ∧
      (∀ e₁ e₂ : Γ.E, Γ.src e₁ = Γ.tgt e₁ → Γ.src e₂ = Γ.tgt e₂ →
        Γ.src e₁ = Γ.src e₂ → Γ.edge e₁ = Γ.edge e₂) ∧
      (∀ e₁ e₂ : Γ.E, Γ.src e₁ = Γ.src e₂ → Γ.tgt e₁ = Γ.tgt e₂ →
        ψ e₁ = ψ e₂ → Γ.edge e₁ = Γ.edge e₂) := by
  have hr : (Γ.frameMatroid ψ hψ) ↾ Set.univ = Γ.frameMatroid ψ hψ := by
    rw [← Γ.frameMatroid_ground ψ hψ, Matroid.restrict_ground_eq_self]
  rw [← hr, Γ.restrict_frameMatroid_simple_iff ψ hψ Set.univ]; simp [edgePreimageDarts_univ]

/-- **Rank-2 Uniform Line Restriction**: if `|edgeVertexSpan F| ≤ 2` and
`(Γ.frameMatroid ψ hψ) ↾ F` is simple, then `(Γ.frameMatroid ψ hψ) ↾ F = Matroid.unifOn F 2`. -/
theorem restrict_frameMatroid_eq_unifOn_two (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} (hspan : (Γ.toGraph.edgeVertexSpan F).ncard ≤ 2)
    (hsimp : ((Γ.frameMatroid ψ hψ) ↾ F).Simple) :
    (Γ.frameMatroid ψ hψ) ↾ F = Matroid.unifOn F 2 := by
  refine Matroid.ext_indep (by simp) fun I hIF ↦ ?_
  rw [Matroid.restrict_ground_eq] at hIF; rw [Matroid.unifOn_indep_iff, and_iff_right hIF]
  refine ⟨fun hI ↦ ?_, fun hle ↦ @Matroid.indep_of_encard_le_two _ _ hsimp I (by simpa) hle⟩
  have h1 : I.ncard = Γ.frameRank ψ I := by
    rw [← Γ.frameMatroid_rk_eq ψ hψ I, (Matroid.restrict_indep_iff.mp hI).1.rk_eq_ncard]
  have hcard : I.ncard ≤ 2 := h1.trans_le <| (Γ.frameRank_le_ncard_edgeVertexSpan ψ I).trans <|
    (Set.ncard_le_ncard (Graph.edgeVertexSpan_mono Γ.toGraph hIF) (toFinite _)).trans hspan
  rw [← (toFinite I).cast_ncard_eq]; exact_mod_cast hcard

end LoopsParallelSimple

/-! ### 4. Circuits, dart degrees, simple cycles, and handcuff dependence -/

section CircuitsAndCycles
variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- Dart degree of `v` in `F`, counting each link once and each loop at `v` twice. -/
noncomputable def dartDegree (F : Set Γ.Edge) (v : Γ.V) : ℕ :=
  {d ∈ Γ.edgePreimageDarts F | Γ.src d = v}.ncard

/-- Definitional unfolding of `TauCeti.SerreGraph.dartDegree`. -/
theorem dartDegree_def (F : Set Γ.Edge) (v : Γ.V) :
    Γ.dartDegree F v = {d ∈ Γ.edgePreimageDarts F | Γ.src d = v}.ncard := rfl

/-- The dart degree in the empty edge set is `0`. -/
@[simp, grind =] theorem dartDegree_empty (v : Γ.V) : Γ.dartDegree ∅ v = 0 := by
  rw [dartDegree_def]; simp

/-- On a finite-dart graph, `Γ.dartDegree F v = 0` iff `v` is not incident to any edge of `F`. -/
theorem dartDegree_eq_zero_iff [Finite Γ.E] (F : Set Γ.Edge) (v : Γ.V) :
    Γ.dartDegree F v = 0 ↔ v ∉ Γ.toGraph.edgeVertexSpan F := by
  rw [dartDegree_def, Set.ncard_eq_zero (toFinite _), Set.eq_empty_iff_forall_notMem,
    Γ.toGraph_edgeVertexSpan_eq]
  exact ⟨fun h ⟨d, hd, hst⟩ ↦ hst.elim (fun hs ↦ h d ⟨hd, hs⟩)
      (fun ht ↦ h (Γ.rev d) ⟨Γ.rev_mem_edgePreimageDarts hd, by simpa using ht⟩),
    fun h d ⟨hd, hs⟩ ↦ h ⟨d, hd, Or.inl hs⟩⟩

private lemma exists_leaf_of_dartDegree_eq_one {F : Set Γ.Edge} {v : Γ.V}
    (hdeg : Γ.dartDegree F v = 1) : ∃ e₀ ∈ Γ.edgePreimageDarts F,
      Γ.src e₀ = v ∧ Γ.src e₀ ≠ Γ.tgt e₀ ∧ v ∉ Γ.toGraph.edgeVertexSpan (F \ {Γ.edge e₀}) := by
  rw [dartDegree_def, Set.ncard_eq_one] at hdeg; obtain ⟨e₀, hset⟩ := hdeg
  have hmem : e₀ ∈ {d ∈ Γ.edgePreimageDarts F | Γ.src d = v} := hset.symm ▸ mem_singleton _
  refine ⟨e₀, hmem.1, hmem.2, fun hloop ↦ Γ.rev_ne e₀ (mem_singleton_iff.mp
      (hset ▸ ⟨Γ.rev_mem_edgePreimageDarts hmem.1, by simp [← hloop, hmem.2]⟩)), fun hspan ↦ ?_⟩
  rw [Γ.toGraph_edgeVertexSpan_eq] at hspan; obtain ⟨d, ⟨hdF, hdne⟩, hs | ht⟩ := hspan
  · exact hdne (mem_singleton_iff.mpr (congrArg Γ.edge (mem_singleton_iff.mp (hset ▸ ⟨hdF, hs⟩))))
  · have : Γ.rev d = e₀ :=
      mem_singleton_iff.mp (hset ▸ ⟨Γ.rev_mem_edgePreimageDarts hdF, by simpa using ht⟩)
    exact hdne (mem_singleton_iff.mpr (by rw [← Γ.edge_rev d, this]))

private lemma walk_edgeVertexSpan_eq_support {u v : Γ.V} (p : Γ.toGraph.Walk u v) (hp : ¬ p.Nil) :
    Γ.toGraph.edgeVertexSpan {q : Γ.Edge | q ∈ p.edges} = {w : Γ.V | w ∈ p.support} := by
  induction p with
  | nil => exact (hp Graph.Walk.Nil.nil).elim
  | @cons _ y _ e h p' ih =>
    cases p' with
    | nil => simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, Graph.Walk.support_cons,
        Graph.Walk.support_nil, List.mem_singleton, show {q : Γ.Edge | q = e} = {e} from rfl,
        Γ.toGraph.edgeVertexSpan_singleton_eq_pair h]; ext; simp
    | cons e' h' p'' =>
      rw [show {q : Γ.Edge | q ∈ (Graph.Walk.cons e h (Graph.Walk.cons e' h' p'')).edges} =
            {e} ∪ {q : Γ.Edge | q ∈ (Graph.Walk.cons e' h' p'').edges} from by ext; simp,
        Graph.edgeVertexSpan_union, Γ.toGraph.edgeVertexSpan_singleton_eq_pair h, ih (by simp)]
      ext w; have : y ∈ (Graph.Walk.cons e' h' p'').support := by simp
      simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
        Graph.Walk.support_cons, List.mem_cons]; tauto

private lemma ncard_mem_list {α : Type*} {l : List α} (hl : l.Nodup) :
    {x | x ∈ l}.ncard = l.length := by
  classical rw [show {x | x ∈ l} = (l.toFinset : Set α) by ext; simp, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hl]

private lemma isCycle_edges_card_eq_support_card {u : Γ.V} {p : Γ.toGraph.Walk u u}
    (hp : p.IsCycle) : {q : Γ.Edge | q ∈ p.edges}.ncard = p.length ∧
      (Γ.toGraph.edgeVertexSpan {q : Γ.Edge | q ∈ p.edges}).ncard = p.length := by
  have hsupp : {w : Γ.V | w ∈ p.support} = {w : Γ.V | w ∈ p.support.tail} := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | @cons _ _ _ _ _ p' =>
      ext w; simp only [mem_ofPred_eq, Graph.Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim (· ▸ Graph.Walk.end_mem_support p') id, Or.inr⟩
  exact ⟨(ncard_mem_list ((Graph.Walk.isTrail_def p).mp hp.isTrail)).trans p.length_edges, by
    rw [Γ.walk_edgeVertexSpan_eq_support p hp.not_nil, hsupp, ncard_mem_list hp.support_tail_nodup,
      List.length_tail, Graph.Walk.length_support, Nat.add_sub_cancel]⟩

private lemma isCycle_sdiff_singleton_isForest {u : Γ.V} {p : Γ.toGraph.Walk u u}
    (hp : p.IsCycle) {q₀ : Γ.Edge} (hq₀ : q₀ ∈ p.edges) :
    (Γ.toGraph.restrict ({q : Γ.Edge | q ∈ p.edges} \ {q₀})).IsForest :=
  (Graph.cycleMatroid_indep_iff.mp ((Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mp
    (Graph.cycleMatroid_isCircuit_iff.mpr ⟨u, by simp, p, hp, rfl⟩)).2 q₀ hq₀)).2

private lemma restrict_insert_reachable_endpoints {F : Set Γ.Edge} {e₀ : Γ.E} {x y : Γ.V}
    (hr : (Γ.toGraph.restrict (insert (Γ.edge e₀) F)).Reachable x y)
    (hnr : ¬ (Γ.toGraph.restrict F).Reachable x y) :
    ((Γ.toGraph.restrict F).Reachable x (Γ.src e₀) ∧
      (Γ.toGraph.restrict F).Reachable (Γ.tgt e₀) y) ∨
    ((Γ.toGraph.restrict F).Reachable x (Γ.tgt e₀) ∧
      (Γ.toGraph.restrict F).Reachable (Γ.src e₀) y) := by
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr; clear hr
  induction w with
  | nil => exact (hnr (.refl (by simp))).elim
  | @cons _ b c q h _ ih =>
    rcases mem_insert_iff.mp h.1 with rfl | hqF
    · have hends := h.2; rw [toGraph_isLink, edgeEnds_edge, Sym2.eq_iff] at hends
      by_cases hbc : (Γ.toGraph.restrict F).Reachable b c
      · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨.refl (by simp), hbc⟩, Or.inr ⟨.refl (by simp), hbc⟩]
      · rcases ih hbc with ⟨_, htc⟩ | ⟨_, hsc⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨.refl (by simp), htc⟩, (hnr htc).elim, (hnr hsc).elim,
          Or.inr ⟨.refl (by simp), hsc⟩]
    · have hab := Graph.IsLink.reachable (G := Γ.toGraph.restrict F) (e := q) ⟨hqF, h.2⟩
      exact (ih fun h' ↦ hnr (hab.trans h')).elim (fun ⟨hbs, htc⟩ ↦ Or.inl ⟨hab.trans hbs, htc⟩)
        (fun ⟨hbt, hsc⟩ ↦ Or.inr ⟨hab.trans hbt, hsc⟩)

variable [Finite Γ.V] [Finite Γ.E]

/-- Every circuit `C` of `Γ.frameMatroid ψ hψ` has cardinality `Γ.frameRank ψ C + 1`. -/
theorem isCircuit_ncard_eq_frameRank_add_one (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {C : Set Γ.Edge} (hC : (Γ.frameMatroid ψ hψ).IsCircuit C) : C.ncard = Γ.frameRank ψ C + 1 := by
  obtain ⟨q, hqC⟩ := hC.nonempty
  have : Γ.frameRank ψ (C \ {q}) = (C \ {q}).ncard := by
    rw [← Γ.frameMatroid_rk_eq ψ hψ,
      ((Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mp hC).2 q hqC).rk_eq_ncard]
  have heq := (Γ.mem_closure_frameMatroid_iff ψ hψ (C \ {q}) q).mp
    (hC.mem_closure_sdiff_singleton_of_mem hqC)
  rw [Set.insert_sdiff_singleton, insert_eq_of_mem hqC] at heq
  have := Set.ncard_sdiff_singleton_add_one hqC (toFinite C); omega

/-- **Circuit Connectivity**: every circuit `C` is the edge set of a single component of
`Γ.toGraph.restrict C`. -/
theorem isCircuit_exists_component_edgeSet_eq (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {C : Set Γ.Edge} (hC : (Γ.frameMatroid ψ hψ).IsCircuit C) :
    ∃ D : (Γ.toGraph.restrict C).ConnectedComponent, E(D.val) = C := by
  classical have hnot := hC.not_indep; rw [Γ.frameMatroid_indep_iff_forall_component ψ hψ C] at hnot
  push Not at hnot; obtain ⟨D, hD⟩ := hnot
  have hsub : E(D.val) ⊆ C := fun _ hq ↦ by simpa using D.property.le.edgeSet_mono hq
  have hne : E(D.val).Nonempty := by
    by_contra hE; have hE0 := not_nonempty_iff_eq_empty.mp hE
    have := (Set.ncard_pos (toFinite V(D.val))).mpr D.property.nonempty
    simp only [hE0, ncard_empty, Γ.isBalancedComponent_of_edgeSet_empty ψ C D hE0, ↓reduceIte,
      zero_add] at hD; omega
  have hspan := Γ.edgeVertexSpan_edgeSet_component D hne
  have hdep : (Γ.frameMatroid ψ hψ).Dep E(D.val) := by
    rw [Matroid.dep_iff, frameMatroid_ground, and_iff_left (subset_univ _), frameMatroid_indep_iff]
    intro hind; by_cases hbal : Γ.IsBalancedComponent ψ C D
    · simp only [hbal, ↓reduceIte] at hD
      have hle := hind.ncard_add_one_le_of_isBalancedOn Subset.rfl hne
        ((Γ.edgePreimageDarts_edgeSet_component D).symm ▸ hbal); rw [hspan] at hle; omega
    · simp only [hbal, ↓reduceIte, add_zero] at hD
      have hle := hind.ncard_le Subset.rfl hne; rw [hspan] at hle; omega
  exact ⟨D, Subset.antisymm hsub (hC.2 hdep hsub)⟩

/-- **Minimum Degree `≥ 2` in Circuits**: every vertex incident to a circuit `C` has dart degree
at least `2` (counting loops as degree `2`, so balanced loops also satisfy this bound). -/
theorem isCircuit_two_le_dartDegree (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {C : Set Γ.Edge} (hC : (Γ.frameMatroid ψ hψ).IsCircuit C)
    {v : Γ.V} (hv : v ∈ Γ.toGraph.edgeVertexSpan C) : 2 ≤ Γ.dartDegree C v := by
  by_contra hlt; push Not at hlt
  have hne0 := (Γ.dartDegree_eq_zero_iff C v).not.mpr (not_not.mpr hv)
  obtain ⟨e₀, he₀, hs, hnl, hleaf⟩ :=
    Γ.exists_leaf_of_dartDegree_eq_one (show Γ.dartDegree C v = 1 by omega)
  have hmem : Γ.edge e₀ ∈ C := he₀
  have hins := (Γ.insert_leaf_indep_iff ψ hψ hnl (Or.inl (hs.symm ▸ hleaf))).mpr
    ((Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mp hC).2 (Γ.edge e₀) hmem)
  rw [Set.insert_sdiff_singleton, insert_eq_of_mem hmem] at hins; exact hC.not_indep hins

/-- **Simple-Cycle Independence Dichotomy**: a simple cycle's edge set is independent iff it is
unbalanced. -/
theorem frameMatroid_indep_isCycle_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {u : Γ.V} {p : Γ.toGraph.Walk u u} (hp : p.IsCycle) :
    (Γ.frameMatroid ψ hψ).Indep {e : Γ.Edge | e ∈ p.edges} ↔
      ¬ Γ.IsBalancedOn ψ (Γ.edgePreimageDarts {e : Γ.Edge | e ∈ p.edges}) := by
  let F := {e : Γ.Edge | e ∈ p.edges}; have hcards := Γ.isCycle_edges_card_eq_support_card hp
  have hne : F.Nonempty := by
    cases p with | nil => exact (hp.ne_nil rfl).elim | cons e _ _ => exact ⟨e, by simp [F]⟩
  refine ⟨fun hind hbal ↦ ?_, fun hunbal ↦ ?_⟩
  · have hle := ((Γ.frameMatroid_indep_iff ψ hψ).mp hind).ncard_add_one_le_of_isBalancedOn
      Subset.rfl hne hbal; rw [hcards.1, hcards.2] at hle; omega
  · rw [frameMatroid_indep_iff, isFrameIndep_iff, and_iff_right (toFinite F)]
    intro F' hF' hF'ne; by_cases hEq : F' = F
    · subst hEq; exact ⟨by rw [hcards.1, hcards.2], fun hb ↦ (hunbal hb).elim⟩
    · obtain ⟨q₀, hq₀F, hq₀not⟩ : ∃ q₀ ∈ F, q₀ ∉ F' := by
        by_contra hall; push Not at hall; exact hEq (Subset.antisymm hF' hall)
      exact (((Γ.frameMatroid_indep_iff ψ hψ).mp (Γ.frameMatroid_indep_of_isForest ψ hψ
        (Γ.isCycle_sdiff_singleton_isForest hp hq₀F))).subset (by grind)).2 F' Subset.rfl hF'ne

/-- **Simple-Cycle Circuit Dichotomy**: a simple cycle's edge set is a circuit iff balanced. -/
theorem frameMatroid_isCircuit_isCycle_iff (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {u : Γ.V} {p : Γ.toGraph.Walk u u} (hp : p.IsCycle) :
    (Γ.frameMatroid ψ hψ).IsCircuit {e : Γ.Edge | e ∈ p.edges} ↔
      Γ.IsBalancedOn ψ (Γ.edgePreimageDarts {e : Γ.Edge | e ∈ p.edges}) := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep, Matroid.dep_iff, frameMatroid_ground,
    and_iff_left (subset_univ _), Γ.frameMatroid_indep_isCycle_iff ψ hψ hp, not_not]
  exact ⟨And.left, fun hbal ↦ ⟨hbal, fun _ hq ↦
    Γ.frameMatroid_indep_of_isForest ψ hψ (Γ.isCycle_sdiff_singleton_isForest hp hq)⟩⟩

/-- **Unbalanced-Component Separation**: if `F₀ ⊆ F` and `F` is independent, no two vertices in
distinct unbalanced components of `F₀` are reachable in `Γ.toGraph.restrict F`. -/
theorem not_reachable_of_indep_of_two_unbalanced_components (ψ : Γ.E → G)
    (hψ : Γ.IsGainAssignment ψ) {F₀ F : Set Γ.Edge} (hsub : F₀ ⊆ F)
    (hF : (Γ.frameMatroid ψ hψ).Indep F) {u v : Γ.V}
    (hne : (Γ.toGraph.restrict F₀).connectedComponentOf u (by simp) ≠
      (Γ.toGraph.restrict F₀).connectedComponentOf v (by simp))
    (hnu : ¬ Γ.IsBalancedComponent ψ F₀ ((Γ.toGraph.restrict F₀).connectedComponentOf u (by simp)))
    (hnv : ¬ Γ.IsBalancedComponent ψ F₀ ((Γ.toGraph.restrict F₀).connectedComponentOf v (by simp)))
    : ¬ (Γ.toGraph.restrict F).Reachable u v := by
  have hmono : ∀ (S : Set Γ.Edge) (x : Γ.V), F₀ ⊆ S →
      ¬ Γ.IsBalancedComponent ψ F₀ ((Γ.toGraph.restrict F₀).connectedComponentOf x (by simp)) →
      ¬ Γ.IsBalancedComponent ψ S ((Γ.toGraph.restrict S).connectedComponentOf x (by simp)) :=
    fun _ _ hFS hnx hb ↦ hnx (hb.mono fun _ ⟨hd, hs⟩ ↦ ⟨hFS hd,
      (Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mpr
        (((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hs).mono
          (Γ.toGraph.restrict_mono_right hFS))⟩)
  have hmain : ∀ S : Set Γ.Edge, S.Finite → (Γ.frameMatroid ψ hψ).Indep (F₀ ∪ S) →
      ¬ (Γ.toGraph.restrict (F₀ ∪ S)).Reachable u v := by
    intro S hSfin; induction S, hSfin using Set.Finite.induction_on with
    | empty => intro _ hr; rw [union_empty] at hr
               exact hne ((Graph.connectedComponentOf_eq_connectedComponentOf_iff
                 (by simp) (by simp)).mpr hr)
    | @insert q s _ _ ih =>
      intro hind hr; rw [union_insert] at hind hr
      have hnr := ih (hind.subset (subset_insert _ _)); obtain ⟨e₀, rfl⟩ := Γ.edge_surjective q
      let c := fun x ↦ (Γ.toGraph.restrict (F₀ ∪ s)).connectedComponentOf x (by simp)
      have ceq : ∀ {a b}, c a = c b ↔ (Γ.toGraph.restrict (F₀ ∪ s)).Reachable a b := fun {_ _} ↦
        Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)
      have kill : ∀ {a b : Γ.V}, c a ≠ c b → ¬ Γ.IsBalancedComponent ψ (F₀ ∪ s) (c a) →
          ¬ Γ.IsBalancedComponent ψ (F₀ ∪ s) (c b) → c a = c (Γ.src e₀) →
          c (Γ.tgt e₀) = c b → False := fun hab hna hnb hs ht ↦
        Γ.not_indep_insert_of_ne_of_not_isBalancedComponent ψ hψ
          (by change c _ ≠ c _; rw [← hs, ht]; exact hab)
          (by change ¬ Γ.IsBalancedComponent ψ _ (c _); rw [← hs]; exact hna)
          (by change ¬ Γ.IsBalancedComponent ψ _ (c _); rw [ht]; exact hnb) hind
      exact (Γ.restrict_insert_reachable_endpoints hr hnr).elim
        (fun ⟨hus, htv⟩ ↦ kill (ceq.not.mpr hnr) (hmono _ u subset_union_left hnu)
          (hmono _ v subset_union_left hnv) (ceq.mpr hus) (ceq.mpr htv))
        (fun ⟨hut, hsv⟩ ↦ kill (Ne.symm (ceq.not.mpr hnr)) (hmono _ v subset_union_left hnv)
          (hmono _ u subset_union_left hnu) (ceq.mpr hsv.symm) (ceq.mpr hut.symm))
  have hEq : F₀ ∪ F = F := union_eq_right.mpr hsub
  exact hEq ▸ hmain F (toFinite F) (hEq.symm ▸ hF)

/-- **Handcuff Dependence (Disjoint Unbalanced Subsets)**: if `A, B` are vertex-disjoint, each
connected on its vertex span and unbalanced, and `A ∪ B ∪ P` connects `u ∈ V(A)` to `v ∈ V(B)`,
then `A ∪ B ∪ P` is dependent. -/
theorem not_indep_union_of_disjoint_unbalanced_sets (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ)
    {A B P : Set Γ.Edge}
    (hdisj : Disjoint (Γ.toGraph.edgeVertexSpan A) (Γ.toGraph.edgeVertexSpan B))
    (hAconn : ∀ x ∈ Γ.toGraph.edgeVertexSpan A, ∀ y ∈ Γ.toGraph.edgeVertexSpan A,
      (Γ.toGraph.restrict A).Reachable x y)
    (hBconn : ∀ x ∈ Γ.toGraph.edgeVertexSpan B, ∀ y ∈ Γ.toGraph.edgeVertexSpan B,
      (Γ.toGraph.restrict B).Reachable x y)
    (hAunbal : ¬ Γ.IsBalancedOn ψ (Γ.edgePreimageDarts A))
    (hBunbal : ¬ Γ.IsBalancedOn ψ (Γ.edgePreimageDarts B))
    {u v : Γ.V} (hu : u ∈ Γ.toGraph.edgeVertexSpan A) (hv : v ∈ Γ.toGraph.edgeVertexSpan B)
    (hreach : (Γ.toGraph.restrict (A ∪ B ∪ P)).Reachable u v) :
    ¬ (Γ.frameMatroid ψ hψ).Indep (A ∪ B ∪ P) := fun hind ↦ by
  have hno_cross : ∀ {a b : Γ.V}, a ∈ Γ.toGraph.edgeVertexSpan A →
      (Γ.toGraph.restrict (A ∪ B)).Reachable a b → b ∈ Γ.toGraph.edgeVertexSpan A := by
    intro a b ha hr; obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction w with
    | nil => exact ha
    | @cons _ _ _ q h _ ih =>
      exact h.1.elim
        (fun hA ↦ ih (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr ⟨q, hA, h.2.inc_right⟩))
        (fun hB ↦ (disjoint_left.mp hdisj ha (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr
          ⟨q, hB, h.2.inc_left⟩)).elim)
  have unbal : ∀ {X : Set Γ.Edge} {w : Γ.V}, X ⊆ A ∪ B → w ∈ Γ.toGraph.edgeVertexSpan X →
      (∀ x ∈ Γ.toGraph.edgeVertexSpan X, ∀ y ∈ Γ.toGraph.edgeVertexSpan X,
        (Γ.toGraph.restrict X).Reachable x y) → ¬ Γ.IsBalancedOn ψ (Γ.edgePreimageDarts X) →
      ¬ Γ.IsBalancedComponent ψ (A ∪ B) ((Γ.toGraph.restrict (A ∪ B)).connectedComponentOf w
        (by simp)) := fun {X w} hX hw hconn hun hb ↦ hun (hb.mono fun d hd ↦ ⟨hX hd,
    (Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mpr
      ((hconn w hw (Γ.src d) (Graph.mem_edgeVertexSpan_iff_exists_inc.mpr
        ⟨Γ.edge d, hd, (Γ.toGraph_isLink_edge_src_tgt d).inc_left⟩)).mono
          (Γ.toGraph.restrict_mono_right hX))⟩)
  exact Γ.not_reachable_of_indep_of_two_unbalanced_components ψ hψ subset_union_left hind
    (fun hEq ↦ disjoint_left.mp hdisj (hno_cross hu
      ((Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mp hEq)) hv)
    (unbal subset_union_left hu hAconn hAunbal) (unbal subset_union_right hv hBconn hBunbal) hreach

end CircuitsAndCycles

/-! ### 5. Concrete dipole and rose witnesses -/

section Witnesses

/-- Two-vertex dipole `SerreGraph` with parallel links indexed by `α` between `false` and `true`. -/
def dipole (α : Type w) : SerreGraph.{0, w} where
  V := Bool; E := α × Bool; src := Prod.snd; rev := fun ⟨a, b⟩ ↦ ⟨a, !b⟩
  rev_rev := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  rev_ne := fun ⟨_, b⟩ h ↦ by cases b <;> cases h

/-- Finiteness of `(dipole α).V`. -/
instance instFiniteDipoleV (α : Type w) : Finite (dipole α).V := inferInstanceAs (Finite Bool)

/-- Finiteness of `(dipole α).E` when `α` is finite. -/
instance instFiniteDipoleE (α : Type w) [Finite α] : Finite (dipole α).E :=
  inferInstanceAs (Finite (α × Bool))

/-- Geometric edge corresponding to index `i : α` in `dipole α`. -/
def dipoleEdge {α : Type w} (i : α) : (dipole α).Edge :=
  (dipole α).edge ((i, false) : (dipole α).E)

/-- Definitional unfolding of `TauCeti.SerreGraph.dipoleEdge`. -/
theorem dipoleEdge_def {α : Type w} (i : α) :
    dipoleEdge i = (dipole α).edge ((i, false) : (dipole α).E) := rfl

/-- Distinct indices yield distinct geometric edges in `dipole α`. -/
theorem dipoleEdge_ne_of_ne {α : Type w} {i j : α} (hij : i ≠ j) :
    dipoleEdge i ≠ dipoleEdge j := fun h ↦
  (((dipole α).edge_eq_iff ((i, false) : (dipole α).E) ((j, false) : (dipole α).E)).mp h).elim
    (fun h1 ↦ hij (congrArg Prod.fst h1)) (fun h2 ↦ hij (congrArg Prod.fst h2))

/-- `(dipole (Fin 2)).Edge` is nontrivial (`2` distinct parallel links). -/
instance instNontrivialDipoleTwoEdge : Nontrivial (dipole (Fin 2)).Edge :=
  ⟨⟨dipoleEdge (0 : Fin 2), dipoleEdge (1 : Fin 2), dipoleEdge_ne_of_ne Fin.zero_ne_one⟩⟩

/-- `ℤˣ`-gain assignment on `dipole (Fin 2)` assigning `g₀` to link `0` and `g₁` to link `1`. -/
def dipoleGain (g₀ g₁ : ℤˣ) : (dipole (Fin 2)).E → ℤˣ := fun e ↦ if e.1 = 0 then g₀ else g₁

/-- Definitional unfolding of `dipoleGain`. -/
theorem dipoleGain_def (g₀ g₁ : ℤˣ) :
    dipoleGain g₀ g₁ = fun e : (dipole (Fin 2)).E ↦ if e.1 = 0 then g₀ else g₁ := rfl

/-- Evaluation of `dipoleGain`. -/
@[simp, grind =] theorem dipoleGain_apply (g₀ g₁ : ℤˣ) (e : (dipole (Fin 2)).E) :
    dipoleGain g₀ g₁ e = if e.1 = 0 then g₀ else g₁ := rfl

/-- Every `dipoleGain g₀ g₁` is a valid `ℤˣ`-gain assignment (since `x⁻¹ = x` in `ℤˣ`). -/
theorem isGainAssignment_dipoleGain (g₀ g₁ : ℤˣ) :
    (dipole (Fin 2)).IsGainAssignment (dipoleGain g₀ g₁) := by
  rintro ⟨a, b⟩
  rcases Int.units_eq_one_or g₀ with rfl | rfl <;> rcases Int.units_eq_one_or g₁ with rfl | rfl <;>
    fin_cases a <;> cases b <;> decide

/-- **Balanced vs Unbalanced 2-Cycle Witnesses**: on `dipole (Fin 2)`, `dipoleGain 1 1` is loopless
yet not simple with `{0, 1}` of rank `1` (`¬ Indep`), whereas `dipoleGain 1 (-1)` is simple with
`{0, 1}` independent of rank `2` and `M ↾ Set.univ = Matroid.unifOn Set.univ 2`. -/
theorem dipole_balanced_unbalanced_witnesses :
    let Mb := (dipole (Fin 2)).frameMatroid (dipoleGain 1 1) (isGainAssignment_dipoleGain 1 1)
    let Mu := (dipole (Fin 2)).frameMatroid (dipoleGain 1 (-1)) (isGainAssignment_dipoleGain 1 (-1))
    (Mb.Loopless ∧ ¬ Mb.Simple ∧ ¬ Mb.Indep {dipoleEdge (0 : Fin 2), dipoleEdge 1} ∧
      Mb.rk {dipoleEdge (0 : Fin 2), dipoleEdge 1} = 1) ∧
    (Mu.Simple ∧ Mu.Indep {dipoleEdge (0 : Fin 2), dipoleEdge 1} ∧
      Mu.rk {dipoleEdge (0 : Fin 2), dipoleEdge 1} = 2 ∧
      Mu ↾ Set.univ = Matroid.unifOn (Set.univ : Set (dipole (Fin 2)).Edge) 2) := by
  dsimp only; let D := dipole (Fin 2)
  let hb := isGainAssignment_dipoleGain 1 1; let hu := isGainAssignment_dipoleGain 1 (-1)
  let d0 : D.E := (0, false); let d1 : D.E := (1, false)
  have hne : dipoleEdge (0 : Fin 2) ≠ dipoleEdge 1 := dipoleEdge_ne_of_ne Fin.zero_ne_one
  have hnl : ∀ d : D.E, (D.frameMatroid (dipoleGain 1 1) hb).IsNonloop (D.edge d) := fun ⟨_, b⟩ ↦
    (D.frameMatroid_isNonloop_iff _ hb _).mpr (Or.inl fun h ↦ by cases b <;> cases h)
  have hc : D.src d0 = D.src d1 ∧ D.tgt d0 = D.tgt d1 ∧ dipoleGain 1 1 d0 = dipoleGain 1 1 d1 :=
    ⟨rfl, rfl, by decide⟩
  let Mu := D.frameMatroid (dipoleGain 1 (-1)) hu
  have hsimp : Mu.Simple := (D.frameMatroid_simple_iff _ hu).mpr
    ⟨(fun ⟨_, b⟩ h ↦ by cases b <;> cases h), (fun ⟨_, b⟩ _ h ↦ by cases b <;> cases h),
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hs _ hg ↦ by
        have : b₁ = b₂ := hs; subst this; fin_cases a₁ <;> fin_cases a₂ <;>
          first | rfl | (cases b₁ <;> exact absurd hg (by decide)))⟩
  have hind : Mu.Indep {dipoleEdge (0 : Fin 2), dipoleEdge 1} :=
    @Matroid.pair_indep _ Mu hsimp _ _ (by simp [Mu]) (by simp [Mu])
  have hspan : (D.toGraph.edgeVertexSpan Set.univ).ncard ≤ 2 :=
    (Set.ncard_le_ncard (subset_univ _) (toFinite _)).trans_eq
      (by rw [Set.ncard_univ]; change Nat.card Bool = 2; simp)
  have hEq : Mu ↾ Set.univ = Mu := by
    rw [← D.frameMatroid_ground _ hu, Matroid.restrict_ground_eq_self]
  exact ⟨⟨(D.frameMatroid_loopless_iff _ hb).mpr (fun ⟨_, b⟩ h ↦ by cases b <;> cases h),
      fun hS ↦ hne (((D.frameMatroid_simple_iff _ hb).mp hS).2.2 d0 d1 rfl rfl (by decide)),
      (D.frameMatroid_not_indep_pair_iff _ hb hne (hnl d0) (hnl d1)).mpr (Or.inr (Or.inl hc)),
      (D.frameMatroid_rk_pair_eq_one_iff _ hb hne (hnl d0) (hnl d1)).mpr (Or.inr (Or.inl hc))⟩,
    ⟨hsimp, hind, by rw [hind.rk_eq_ncard, Set.ncard_pair hne],
      D.restrict_frameMatroid_eq_unifOn_two _ hu hspan (hEq.symm ▸ hsimp)⟩⟩

/-- **Rose Loop Separation Witness**: on `SerreGraph.rose (Fin 2)`, `roseMixedGain` fails
`Loopless`, whereas `roseAllNegGain` is `Loopless` yet fails `Simple` (two parallel loops). -/
theorem rose_loopless_simple_separation :
    ¬ ((rose (Fin 2)).frameMatroid roseMixedGain isGainAssignment_roseMixedGain).Loopless ∧
      ((rose (Fin 2)).frameMatroid roseAllNegGain isGainAssignment_roseAllNegGain).Loopless ∧
      ¬ ((rose (Fin 2)).frameMatroid roseAllNegGain isGainAssignment_roseAllNegGain).Simple := by
  let R := rose (Fin 2)
  exact ⟨fun hL ↦ (R.frameMatroid_loopless_iff _ _).mp hL ((1, true) : R.E) rfl (by decide),
    (R.frameMatroid_loopless_iff _ _).mpr fun _ _ ↦ by rw [roseAllNegGain_apply]; decide,
    fun hS ↦ roseLoopEdge_zero_ne_one (((R.frameMatroid_simple_iff _ _).mp hS).2.1
      ((0, true) : R.E) ((1, true) : R.E) rfl rfl rfl)⟩

end Witnesses
end TauCeti.SerreGraph
