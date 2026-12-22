module

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Defs

import Mathlib.Tactic.Group

/-!
# Balanced Component Counts and Submodular Frame Rank

For a `G`-gain assignment `ψ : Γ.E → G` on a finite-vertex Serre graph `Γ`, this module defines
the balanced component count `balancedComponentCount` (`c_bal(F)`) and Zaslavsky's frame rank
`frameRank` (`r_ψ(F) = |V₀| - c_bal(F)`), establishes switching invariance, monotonicity, the
single-edge insertion step dichotomy (`balancedComponentCount_insert_step`,
`frameRank_insert_eq_or_eq_add_one`), and diminishing-returns submodularity
(`isMatroidRankOn_frameRank_of_finite`, `isMatroidRankOn_frameRank`).

## Main declarations

* `TauCeti.SerreGraph.balancedComponentCount`, `TauCeti.SerreGraph.frameRank`,
  `TauCeti.SerreGraph.frameRank_empty`, `TauCeti.SerreGraph.frameRank_switchGain`,
  `TauCeti.SerreGraph.frameRank_mono`.
* `TauCeti.SerreGraph.edgeSet_connectedComponentOf_insert_eq`,
  `TauCeti.SerreGraph.balancedComponentCount_insert_step`,
  `TauCeti.SerreGraph.frameRank_insert_eq_or_eq_add_one`,
  `TauCeti.SerreGraph.isMatroidRankOn_frameRank_of_finite`,
  `TauCeti.SerreGraph.isMatroidRankOn_frameRank`.
-/

@[expose] public section

open Set
open scoped Graph

universe u v w

namespace TauCeti.SerreGraph

/-! ### Balanced component count and submodular frame rank -/

section FrameRank

variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- Number `c_bal(F)` of connected components of `(V₀, F̃)` whose induced darts are `ψ`-balanced. -/
noncomputable def balancedComponentCount (ψ : Γ.E → G) (F : Set Γ.Edge) : ℕ :=
  Nat.card {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C}

/-- Definitional unfolding of `TauCeti.SerreGraph.balancedComponentCount`. -/
theorem balancedComponentCount_def (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.balancedComponentCount ψ F =
      Nat.card {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C} := rfl

/-- Zaslavsky's frame rank `r_ψ(F) = |V₀| - c_bal(F)` on subsets `F : Set Γ.Edge`. -/
noncomputable def frameRank (ψ : Γ.E → G) (F : Set Γ.Edge) : ℕ :=
  Nat.card Γ.V - Γ.balancedComponentCount ψ F

/-- Definitional unfolding of `TauCeti.SerreGraph.frameRank`. -/
theorem frameRank_def (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.frameRank ψ F = Nat.card Γ.V - Γ.balancedComponentCount ψ F := rfl

/-- The number of `ψ`-balanced connected components never exceeds `|V₀|`. -/
theorem balancedComponentCount_le_card [Finite Γ.V] (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.balancedComponentCount ψ F ≤ Nat.card Γ.V := by
  have : Finite V(Γ.toGraph.restrict F) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  have : Finite (Γ.toGraph.restrict F).ConnectedComponent := inferInstance
  have h1 : Γ.balancedComponentCount ψ F ≤ (Γ.toGraph.restrict F).componentCount := by
    rw [balancedComponentCount_def, Graph.componentCount_def]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simpa [Set.ncard_univ] using h1.trans (Γ.toGraph.restrict F).componentCount_le_ncard_vertexSet

/-- On a finite-vertex Serre graph, `balancedComponentCount ψ F + frameRank ψ F = Nat.card Γ.V`. -/
@[simp, grind =]
theorem balancedComponentCount_add_frameRank [Finite Γ.V] (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.balancedComponentCount ψ F + Γ.frameRank ψ F = Nat.card Γ.V :=
  Nat.add_sub_of_le (Γ.balancedComponentCount_le_card ψ F)

/-- Zaslavsky's frame rank never exceeds `Nat.card Γ.V`. -/
theorem frameRank_le_card (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.frameRank ψ F ≤ Nat.card Γ.V := Nat.sub_le _ _

/-- Every isolated vertex of the empty edge set forms a `ψ`-balanced component, so
`balancedComponentCount ψ ∅ = Nat.card Γ.V`. -/
@[simp, grind =]
theorem balancedComponentCount_empty (ψ : Γ.E → G) :
    Γ.balancedComponentCount ψ ∅ = Nat.card Γ.V := by
  have hbal : ∀ C : (Γ.toGraph.restrict ∅).ConnectedComponent, Γ.IsBalancedComponent ψ ∅ C :=
    fun C ↦ by
      have hEmpty : {e ∈ Γ.edgePreimageDarts ∅ | Γ.src e ∈ V(C.val)} = ∅ := by ext; simp
      rw [isBalancedComponent_def, hEmpty]
      exact Γ.isBalancedOn_empty ψ
  rw [balancedComponentCount_def, Nat.card_congr (Equiv.subtypeUnivEquiv hbal),
    ← Graph.componentCount_def, show Γ.toGraph.restrict ∅ = Graph.noEdge Set.univ Γ.Edge by
      ext <;> simp, Graph.componentCount_noEdge, Set.ncard_univ]

/-- Zaslavsky's frame rank of the empty edge set is `0`. -/
@[simp, grind =]
theorem frameRank_empty (ψ : Γ.E → G) : Γ.frameRank ψ ∅ = 0 := by
  rw [frameRank_def, balancedComponentCount_empty, Nat.sub_self]

/-- Vertex-potential switching preserves `balancedComponentCount`. -/
@[simp, grind =]
theorem balancedComponentCount_switchGain (ψ : Γ.E → G) (η : Γ.V → G)
    (F : Set Γ.Edge) :
    Γ.balancedComponentCount (Γ.switchGain ψ η) F = Γ.balancedComponentCount ψ F :=
  Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ Γ.isBalancedComponent_switchGain_iff ψ η F C)

/-- Vertex-potential switching leaves `frameRank` unchanged. -/
@[simp, grind =]
theorem frameRank_switchGain (ψ : Γ.E → G) (η : Γ.V → G) (F : Set Γ.Edge) :
    Γ.frameRank (Γ.switchGain ψ η) F = Γ.frameRank ψ F := by
  rw [frameRank_def, frameRank_def, balancedComponentCount_switchGain]

variable {Γ} in
/-- Switching-equivalent dart labellings have identical `frameRank`. -/
theorem IsSwitchingEquiv.frameRank_eq {ψ₁ ψ₂ : Γ.E → G}
    (h : Γ.IsSwitchingEquiv ψ₁ ψ₂) (F : Set Γ.Edge) :
    Γ.frameRank ψ₁ F = Γ.frameRank ψ₂ F := by
  rcases h with ⟨η, rfl⟩; exact (Γ.frameRank_switchGain ψ₁ η F).symm

/-- Adding edges can only merge or unbalance components, so `balancedComponentCount` is antitone. -/
theorem balancedComponentCount_anti [Finite Γ.V] (ψ : Γ.E → G) {F₁ F₂ : Set Γ.Edge}
    (hsub : F₁ ⊆ F₂) :
    Γ.balancedComponentCount ψ F₂ ≤ Γ.balancedComponentCount ψ F₁ := by
  have : Finite V(Γ.toGraph.restrict F₁) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  have : Finite V(Γ.toGraph.restrict F₂) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  have : Finite (Γ.toGraph.restrict F₁).ConnectedComponent := inferInstance
  have : Finite (Γ.toGraph.restrict F₂).ConnectedComponent := inferInstance
  let hle := Γ.toGraph.restrict_mono_right hsub
  let f : {D : (Γ.toGraph.restrict F₂).ConnectedComponent // Γ.IsBalancedComponent ψ F₂ D} →
      {C : (Γ.toGraph.restrict F₁).ConnectedComponent // Γ.IsBalancedComponent ψ F₁ C} :=
    fun ⟨D, hDbal⟩ ↦
      let hvD := Classical.choose_spec D.property.nonempty
      ⟨(Γ.toGraph.restrict F₁).connectedComponentOf _ (by simp),
        hDbal.mono fun _ ⟨heF₁, hs⟩ ↦ ⟨hsub heF₁,
          D.property.isClosedSubgraph.mem_vertexSet_of_reachable hvD
            (((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hs).mono hle)⟩⟩
  refine Nat.card_le_card_of_injective f fun ⟨D₁, _⟩ ⟨D₂, _⟩ heq ↦ Subtype.ext ?_
  have hr₁ := (Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mp
    (congrArg Subtype.val heq)
  exact Graph.ConnectedComponent.eq_of_mem_of_mem
    (D₁.property.isClosedSubgraph.mem_vertexSet_of_reachable
      (Classical.choose_spec D₁.property.nonempty) (hr₁.mono hle))
    (Classical.choose_spec D₂.property.nonempty)

/-- Monotonicity of `frameRank` under arbitrary subset inclusion `F₁ ⊆ F₂`. -/
@[gcongr]
theorem frameRank_mono [Finite Γ.V] (ψ : Γ.E → G) {F₁ F₂ : Set Γ.Edge} (hsub : F₁ ⊆ F₂) :
    Γ.frameRank ψ F₁ ≤ Γ.frameRank ψ F₂ :=
  Nat.sub_le_sub_left (Γ.balancedComponentCount_anti ψ hsub) _

private theorem restrict_insert_reachable_iff (F : Set Γ.Edge) (e₀ : Γ.E) (x y : Γ.V) :
    (Γ.toGraph.restrict (insert (Γ.edge e₀) F)).Reachable x y ↔
      (Γ.toGraph.restrict F).Reachable x y ∨
        ((Γ.toGraph.restrict F).Reachable x (Γ.src e₀) ∧
          (Γ.toGraph.restrict F).Reachable (Γ.tgt e₀) y) ∨
        ((Γ.toGraph.restrict F).Reachable x (Γ.tgt e₀) ∧
          (Γ.toGraph.restrict F).Reachable (Γ.src e₀) y) := by
  have hle := Γ.toGraph.restrict_mono_right (subset_insert (Γ.edge e₀) F)
  have hlink₀ : (Γ.toGraph.restrict (insert (Γ.edge e₀) F)).IsLink
      (Γ.edge e₀) (Γ.src e₀) (Γ.tgt e₀) :=
    ⟨mem_insert _ _, Γ.toGraph_isLink_edge_src_tgt e₀⟩
  refine ⟨fun hr ↦ ?_, fun h ↦ h.elim (·.mono hle) fun h' ↦ h'.elim
    (fun ⟨hxs, hty⟩ ↦ (hxs.mono hle).trans (hlink₀.reachable.trans (hty.mono hle)))
    (fun ⟨hxt, hsy⟩ ↦ (hxt.mono hle).trans (hlink₀.symm.reachable.trans (hsy.mono hle)))⟩
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr; clear hr
  induction w with
  | nil => exact Or.inl (Graph.Reachable.refl (by simp))
  | @cons a b c q h _ ih =>
    rcases mem_insert_iff.mp h.1 with rfl | hqF
    · have hends := h.2; rw [toGraph_isLink, edgeEnds_edge, Sym2.eq_iff] at hends
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.elim (fun hbc ↦ Or.inr (Or.inl ⟨Graph.Reachable.refl (by simp), hbc⟩))
          fun h' ↦ h'.elim (fun ⟨_, htc⟩ ↦ Or.inr (Or.inl ⟨Graph.Reachable.refl (by simp), htc⟩))
            fun ⟨_, hsc⟩ ↦ Or.inl hsc
      · exact ih.elim (fun hbc ↦ Or.inr (Or.inr ⟨Graph.Reachable.refl (by simp), hbc⟩))
          fun h' ↦ h'.elim (fun ⟨_, htc⟩ ↦ Or.inl htc)
            fun ⟨_, hsc⟩ ↦ Or.inr (Or.inr ⟨Graph.Reachable.refl (by simp), hsc⟩)
    · have hab := Graph.IsLink.reachable (G := Γ.toGraph.restrict F) (e := q) ⟨hqF, h.2⟩
      exact ih.elim (fun hbc ↦ Or.inl (hab.trans hbc)) fun h' ↦ h'.elim
        (fun ⟨hbs, htc⟩ ↦ Or.inr (Or.inl ⟨hab.trans hbs, htc⟩))
        (fun ⟨hbt, hsc⟩ ↦ Or.inr (Or.inr ⟨hab.trans hbt, hsc⟩))

private lemma card_subtype_split {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x : α // P x} =
      Nat.card {x : α // ¬ Q x ∧ P x} + Nat.card {x : α // Q x ∧ P x} := by
  classical
  let eqv : {x : α // P x} ≃ {x : α // ¬ Q x ∧ P x} ⊕ {x : α // Q x ∧ P x} :=
    { toFun := fun ⟨x, hx⟩ ↦ if hQ : Q x then Sum.inr ⟨x, hQ, hx⟩ else Sum.inl ⟨x, hQ, hx⟩
      invFun := Sum.elim (fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩) (fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩)
      left_inv := fun ⟨x, _⟩ ↦ by by_cases hQ : Q x <;> simp [hQ]
      right_inv := by rintro (⟨x, hQ, _⟩ | ⟨x, hQ, _⟩) <;> simp [hQ] }
  rw [Nat.card_congr eqv, Nat.card_sum]

private lemma card_subtype_singleton {α : Type*} (a : α) (P : α → Prop)
    [Decidable (P a)] :
    Nat.card {x : α // x = a ∧ P x} = if P a then 1 else 0 := by
  split_ifs with hPa
  · refine Nat.card_eq_one_iff_exists.mpr ⟨⟨a, rfl, hPa⟩, fun ⟨x, hx, _⟩ ↦ ?_⟩; subst hx; rfl
  · have : IsEmpty {x : α // x = a ∧ P x} := ⟨fun ⟨_, rfl, h⟩ ↦ hPa h⟩; exact Nat.card_of_isEmpty

private lemma card_subtype_pair_ne {α : Type*} [Finite α] {a b : α} (hab : a ≠ b) (P : α → Prop)
    [Decidable (P a)] [Decidable (P b)] :
    Nat.card {x : α // (x = a ∨ x = b) ∧ P x} =
      (if P a then 1 else 0) + (if P b then 1 else 0) := by
  classical
  let eqv : {x : α // (x = a ∨ x = b) ∧ P x} ≃
      {x : α // x = a ∧ P x} ⊕ {x : α // x = b ∧ P x} :=
    { toFun := fun ⟨x, hx, hP⟩ ↦ if hxa : x = a then Sum.inl ⟨x, hxa, hP⟩
        else Sum.inr ⟨x, hx.resolve_left hxa, hP⟩
      invFun := Sum.elim (fun ⟨x, hxa, hP⟩ ↦ ⟨x, Or.inl hxa, hP⟩)
        (fun ⟨x, hxb, hP⟩ ↦ ⟨x, Or.inr hxb, hP⟩)
      left_inv := fun ⟨x, _, _⟩ ↦ by by_cases hxa : x = a <;> simp [hxa]
      right_inv := by rintro (⟨x, rfl, _⟩ | ⟨x, rfl, _⟩) <;> simp [hab.symm] }
  rw [Nat.card_congr eqv, Nat.card_sum, card_subtype_singleton, card_subtype_singleton]

/-- Inserting a single geometric edge `Γ.edge e₀` into `s : Set Γ.Edge` merges the vertex and edge
sets of the connected components of `Γ.src e₀` and `Γ.tgt e₀`. -/
theorem edgeSet_connectedComponentOf_insert_eq (s : Set Γ.Edge) (e₀ : Γ.E) :
    let Cs := (Γ.toGraph.restrict s).connectedComponentOf (Γ.src e₀) (by simp)
    let Ct := (Γ.toGraph.restrict s).connectedComponentOf (Γ.tgt e₀) (by simp)
    let Cst :=
      (Γ.toGraph.restrict (insert (Γ.edge e₀) s)).connectedComponentOf (Γ.src e₀) (by simp)
    V(Cst.val) = V(Cs.val) ∪ V(Ct.val) ∧
        E(Cst.val) = insert (Γ.edge e₀) (E(Cs.val) ∪ E(Ct.val)) := by
  intro Cs Ct Cst
  have hVCst : V(Cst.val) = V(Cs.val) ∪ V(Ct.val) := by
    ext v; simp only [Cs, Ct, Cst, mem_union, Graph.mem_vertexSet_connectedComponentOf_iff,
      Γ.restrict_insert_reachable_iff]
    exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun ⟨_, htv⟩ ↦ Or.inr htv)
      fun ⟨_, hsv⟩ ↦ Or.inl hsv,
      fun h ↦ h.elim Or.inl fun htv ↦ Or.inr (Or.inl ⟨Graph.Reachable.refl (by simp), htv⟩)⟩
  refine ⟨hVCst, Set.ext fun q ↦ ⟨fun hqCst ↦ ?_, ?_⟩⟩
  · obtain ⟨x, y, hxy⟩ := Cst.val.exists_isLink_of_mem_edgeSet hqCst
    have hxyR := hxy.mono Cst.property.le
    refine (mem_insert_iff.mp hxyR.1).elim Or.inl fun hqs ↦ Or.inr ?_
    have hlink_s : (Γ.toGraph.restrict s).IsLink q x y := ⟨hqs, hxyR.2⟩
    exact (hVCst ▸ hxy.left_mem).elim
      (fun hxCs ↦ Or.inl (Cs.property.isInducedSubgraph.isLink_of_mem_mem hlink_s hxCs
        (Cs.property.isClosedSubgraph.mem_vertexSet_of_reachable hxCs hlink_s.reachable)).edge_mem)
      (fun hxCt ↦ Or.inr (Ct.property.isInducedSubgraph.isLink_of_mem_mem hlink_s hxCt
        (Ct.property.isClosedSubgraph.mem_vertexSet_of_reachable hxCt hlink_s.reachable)).edge_mem)
  · rintro (rfl | hqCs | hqCt)
    · exact (Cst.property.isInducedSubgraph.isLink_of_mem_mem
        ⟨mem_insert _ _, Γ.toGraph_isLink_edge_src_tgt e₀⟩
        (Graph.mem_vertexSet_connectedComponentOf_self (by simp))
        (hVCst.symm ▸ Or.inr (Graph.mem_vertexSet_connectedComponentOf_self (by simp)))).edge_mem
    · obtain ⟨x, y, hxy⟩ := Cs.val.exists_isLink_of_mem_edgeSet hqCs
      exact (Cst.property.isInducedSubgraph.isLink_of_mem_mem
        ⟨Or.inr (hxy.mono Cs.property.le).1, (hxy.mono Cs.property.le).2⟩
        (hVCst.symm ▸ Or.inl hxy.left_mem) (hVCst.symm ▸ Or.inl hxy.right_mem)).edge_mem
    · obtain ⟨x, y, hxy⟩ := Ct.val.exists_isLink_of_mem_edgeSet hqCt
      exact (Cst.property.isInducedSubgraph.isLink_of_mem_mem
        ⟨Or.inr (hxy.mono Ct.property.le).1, (hxy.mono Ct.property.le).2⟩
        (hVCst.symm ▸ Or.inr hxy.left_mem) (hVCst.symm ▸ Or.inr hxy.right_mem)).edge_mem

private theorem isBalancedComponent_insert_src_iff {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) (e₀ : Γ.E) :
    let Cs := (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp)
    let Ct := (Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp)
    let Cst :=
      (Γ.toGraph.restrict (insert (Γ.edge e₀) F)).connectedComponentOf (Γ.src e₀) (by simp)
    (Cs = Ct →
      (Γ.IsBalancedComponent ψ (insert (Γ.edge e₀) F) Cst ↔
        ∃ η : Γ.V → G,
          (∀ d ∈ Γ.edgePreimageDarts F, Γ.src d ∈ V(Cs.val) →
            ψ d = η (Γ.src d) * (η (Γ.tgt d))⁻¹) ∧
          ψ e₀ = η (Γ.src e₀) * (η (Γ.tgt e₀))⁻¹)) ∧
    (Cs ≠ Ct →
      (Γ.IsBalancedComponent ψ (insert (Γ.edge e₀) F) Cst ↔
        Γ.IsBalancedComponent ψ F Cs ∧ Γ.IsBalancedComponent ψ F Ct)) := by
  classical
  intro Cs Ct Cst
  have hVCst : V(Cst.val) = V(Cs.val) ∪ V(Ct.val) :=
      (Γ.edgeSet_connectedComponentOf_insert_eq F e₀).1
  constructor
  · intro hEq
    have hVeq : V(Cst.val) = V(Cs.val) := by rw [hVCst, show Ct = Cs from hEq.symm, union_self]
    rw [isBalancedComponent_iff_exists_potential hψ]
    refine ⟨fun ⟨η, hη⟩ ↦ ⟨η, fun d hdF hs ↦ hη d (Or.inr hdF) (hVeq.symm ▸ hs),
        hη e₀ (Or.inl rfl) (hVeq.symm ▸ Graph.mem_vertexSet_connectedComponentOf_self (by simp))⟩,
      fun ⟨η, hηF, hη0⟩ ↦ ⟨η, fun d hd hs ↦ ?_⟩⟩
    rcases (show Γ.edge d = Γ.edge e₀ ∨ d ∈ Γ.edgePreimageDarts F from hd) with hd0 | hdF
    · rcases (Γ.edge_eq_iff d e₀).mp hd0 with rfl | rfl
      · exact hη0
      · rw [hψ e₀, Γ.src_rev, Γ.tgt_rev, hη0]; group
    · exact hηF d hdF (hVeq ▸ hs)
  · intro hNe
    rw [isBalancedComponent_iff_exists_potential hψ,
      isBalancedComponent_iff_exists_potential hψ,
      isBalancedComponent_iff_exists_potential hψ]
    refine ⟨fun ⟨η, hη⟩ ↦ ⟨⟨η, fun d hdF hs ↦ hη d (Or.inr hdF) (hVCst.symm ▸ Or.inl hs)⟩,
        ⟨η, fun d hdF hs ↦ hη d (Or.inr hdF) (hVCst.symm ▸ Or.inr hs)⟩⟩,
      fun ⟨⟨η₁, hη₁⟩, ⟨η₂, hη₂⟩⟩ ↦ ?_⟩
    have hdisj : Disjoint V(Cs.val) V(Ct.val) := disjoint_left.mpr fun _ hvCs hvCt ↦
      hNe (Graph.ConnectedComponent.eq_of_mem_of_mem hvCs hvCt)
    let c₀ : G := (η₂ (Γ.tgt e₀))⁻¹ * (ψ e₀)⁻¹ * η₁ (Γ.src e₀)
    let η : Γ.V → G := fun v ↦ if v ∈ V(Cs.val) then η₁ v else η₂ v * c₀
    have hs_mem : Γ.src e₀ ∈ V(Cs.val) := Graph.mem_vertexSet_connectedComponentOf_self (by simp)
    have ht_not_Cs : Γ.tgt e₀ ∉ V(Cs.val) :=
      disjoint_right.mp hdisj (Graph.mem_vertexSet_connectedComponentOf_self (by simp))
    have h0 : ψ e₀ = η (Γ.src e₀) * (η (Γ.tgt e₀))⁻¹ := by
      simp only [η, hs_mem, ht_not_Cs, ↓reduceIte, c₀]; group
    refine ⟨η, fun d hd hs ↦ ?_⟩
    rcases (show Γ.edge d = Γ.edge e₀ ∨ d ∈ Γ.edgePreimageDarts F from hd) with hd0 | hdF
    · rcases (Γ.edge_eq_iff d e₀).mp hd0 with rfl | rfl
      · exact h0
      · rw [hψ e₀, Γ.src_rev, Γ.tgt_rev, h0]; group
    · rcases hVCst ▸ hs with hsCs | hsCt
      · have htCs := (Γ.src_mem_iff_tgt_mem_of_mem_edgePreimageDarts Cs hdF).mp hsCs
        simp only [η, hsCs, htCs, ↓reduceIte]; exact hη₁ d hdF hsCs
      · have hs_not : Γ.src d ∉ V(Cs.val) := disjoint_right.mp hdisj hsCt
        have htCt := (Γ.src_mem_iff_tgt_mem_of_mem_edgePreimageDarts Ct hdF).mp hsCt
        have ht_not : Γ.tgt d ∉ V(Cs.val) := disjoint_right.mp hdisj htCt
        simp only [η, hs_not, ht_not, ↓reduceIte]; rw [hη₂ d hdF hsCt]; group

/-- Single-edge insertion dichotomy for `balancedComponentCount`: inserting `Γ.edge e₀` into `F`
either preserves `c_bal` or decreases it by `1`, with an exact characterization of equality in terms
of the endpoint connected components `Cs`, `Ct`, and the merged component `Cst`. -/
theorem balancedComponentCount_insert_step [Finite Γ.V] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) (e₀ : Γ.E) :
    let Cs := (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e₀) (by simp)
    let Ct := (Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e₀) (by simp)
    let Cst :=
      (Γ.toGraph.restrict (insert (Γ.edge e₀) F)).connectedComponentOf (Γ.src e₀) (by simp)
    (Γ.balancedComponentCount ψ (insert (Γ.edge e₀) F) = Γ.balancedComponentCount ψ F ∨
      Γ.balancedComponentCount ψ (insert (Γ.edge e₀) F) + 1 = Γ.balancedComponentCount ψ F) ∧
    (Γ.balancedComponentCount ψ (insert (Γ.edge e₀) F) = Γ.balancedComponentCount ψ F ↔
      (Cs = Ct ∧ (¬ Γ.IsBalancedComponent ψ F Cs ∨
        Γ.IsBalancedComponent ψ (insert (Γ.edge e₀) F) Cst)) ∨
      (Cs ≠ Ct ∧ ¬ Γ.IsBalancedComponent ψ F Cs ∧ ¬ Γ.IsBalancedComponent ψ F Ct)) := by
  classical
  intro Cs Ct Cst
  have : Finite V(Γ.toGraph.restrict F) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  have : Finite V(Γ.toGraph.restrict (insert (Γ.edge e₀) F)) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  have : Finite (Γ.toGraph.restrict F).ConnectedComponent := inferInstance
  have : Finite (Γ.toGraph.restrict (insert (Γ.edge e₀) F)).ConnectedComponent := inferInstance
  let hle := Γ.toGraph.restrict_mono_right (subset_insert (Γ.edge e₀) F)
  have hVCst : V(Cst.val) = V(Cs.val) ∪ V(Ct.val) :=
      (Γ.edgeSet_connectedComponentOf_insert_eq F e₀).1
  have hAwayV : ∀ C : (Γ.toGraph.restrict F).ConnectedComponent, C ≠ Cs → C ≠ Ct →
      V((Graph.ConnectedComponent.mapOfLE hle C).val) = V(C.val) := fun C hCs hCt ↦ by
    obtain ⟨x, hx⟩ := C.property.nonempty
    have hCeq := C.eq_connectedComponentOf hx
    rw [hCeq, Graph.ConnectedComponent.mapOfLE_connectedComponentOf]
    ext v; simp only [Graph.mem_vertexSet_connectedComponentOf_iff, Γ.restrict_insert_reachable_iff]
    exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim
      (fun ⟨hxs, _⟩ ↦ (hCs (hCeq.trans ((Graph.connectedComponentOf_eq_connectedComponentOf_iff
        (by simp) (by simp)).mpr hxs))).elim)
      (fun ⟨hxt, _⟩ ↦ (hCt (hCeq.trans ((Graph.connectedComponentOf_eq_connectedComponentOf_iff
        (by simp) (by simp)).mpr hxt))).elim), Or.inl⟩
  have hAwayNe : ∀ C : (Γ.toGraph.restrict F).ConnectedComponent, C ≠ Cs → C ≠ Ct →
      Graph.ConnectedComponent.mapOfLE hle C ≠ Cst := fun C hCs hCt hEq ↦ by
    obtain ⟨x, hx⟩ := C.property.nonempty
    exact (hVCst ▸ (hEq ▸ (hAwayV C hCs hCt).symm ▸ hx : x ∈ V(Cst.val))).elim
      (fun hxCs ↦ hCs (Graph.ConnectedComponent.eq_of_mem_of_mem hx hxCs))
      (fun hxCt ↦ hCt (Graph.ConnectedComponent.eq_of_mem_of_mem hx hxCt))
  have hAwayDarts : ∀ C : (Γ.toGraph.restrict F).ConnectedComponent, C ≠ Cs → C ≠ Ct →
      {d ∈ Γ.edgePreimageDarts (insert (Γ.edge e₀) F) |
        Γ.src d ∈ V((Graph.ConnectedComponent.mapOfLE hle C).val)} =
      {d ∈ Γ.edgePreimageDarts F | Γ.src d ∈ V(C.val)} := fun C hCs hCt ↦ by
    rw [hAwayV C hCs hCt]; ext d
    simp only [mem_ofPred_eq, edgePreimageDarts_def, mem_preimage, mem_insert_iff]
    refine ⟨fun ⟨hd, hsC⟩ ↦ ⟨hd.resolve_left fun hd0 ↦ ?_, hsC⟩, fun ⟨hdF, hsC⟩ ↦ ⟨Or.inr hdF, hsC⟩⟩
    rcases (Γ.edge_eq_iff d e₀).mp hd0 with rfl | rfl
    · exact hCs (Graph.ConnectedComponent.eq_of_mem_of_mem hsC
        (Graph.mem_vertexSet_connectedComponentOf_self (by simp)))
    · rw [Γ.src_rev] at hsC
      exact hCt (Graph.ConnectedComponent.eq_of_mem_of_mem hsC
        (Graph.mem_vertexSet_connectedComponentOf_self (by simp)))
  let awayFun : {C : (Γ.toGraph.restrict F).ConnectedComponent //
        ¬ (C = Cs ∨ C = Ct) ∧ Γ.IsBalancedComponent ψ F C} →
      {D : (Γ.toGraph.restrict (insert (Γ.edge e₀) F)).ConnectedComponent //
        ¬ (D = Cst) ∧ Γ.IsBalancedComponent ψ (insert (Γ.edge e₀) F) D} :=
    fun ⟨C, hnot, hbal⟩ ↦
      ⟨Graph.ConnectedComponent.mapOfLE hle C,
        hAwayNe C (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr h)),
        (isBalancedComponent_def Γ ψ _ _).symm ▸
          (hAwayDarts C (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr h))).symm ▸ hbal⟩
  have haway_bij : Function.Bijective awayFun := by
    refine ⟨fun ⟨C₁, hn₁, _⟩ ⟨C₂, hn₂, _⟩ h12 ↦ Subtype.ext ?_, fun ⟨D, hDCst, hDbal⟩ ↦ ?_⟩
    · obtain ⟨x, hx₁⟩ := C₁.property.nonempty
      have hmap_eq : Graph.ConnectedComponent.mapOfLE hle C₁ =
          Graph.ConnectedComponent.mapOfLE hle C₂ := congrArg Subtype.val h12
      have hx₂ : x ∈ V(C₂.val) := by
        rw [← hAwayV C₂ (fun h ↦ hn₂ (Or.inl h)) (fun h ↦ hn₂ (Or.inr h)), ← hmap_eq,
          hAwayV C₁ (fun h ↦ hn₁ (Or.inl h)) (fun h ↦ hn₁ (Or.inr h))]
        exact hx₁
      exact Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂
    · obtain ⟨x, hxD⟩ := D.property.nonempty
      let Cx := (Γ.toGraph.restrict F).connectedComponentOf x (by simp)
      have hxCs : Cx ≠ Cs := fun hEq ↦ hDCst (Graph.ConnectedComponent.eq_of_mem_of_mem hxD
        (hVCst ▸ Or.inl (hEq ▸ Graph.mem_vertexSet_connectedComponentOf_self (by simp))))
      have hxCt : Cx ≠ Ct := fun hEq ↦ hDCst (Graph.ConnectedComponent.eq_of_mem_of_mem hxD
        (hVCst ▸ Or.inr (hEq ▸ Graph.mem_vertexSet_connectedComponentOf_self (by simp))))
      have hmapCx : Graph.ConnectedComponent.mapOfLE hle Cx = D :=
        (Graph.ConnectedComponent.mapOfLE_connectedComponentOf hle _).trans
          (D.eq_connectedComponentOf hxD).symm
      exact ⟨⟨Cx, fun h ↦ h.elim hxCs hxCt, by
        rw [isBalancedComponent_def, ← hAwayDarts Cx hxCs hxCt, hmapCx]; exact hDbal⟩,
        Subtype.ext hmapCx⟩
  let A : ℕ := Nat.card {C : (Γ.toGraph.restrict F).ConnectedComponent //
    ¬ (C = Cs ∨ C = Ct) ∧ Γ.IsBalancedComponent ψ F C}
  have hsplit_ins : Γ.balancedComponentCount ψ (insert (Γ.edge e₀) F) =
      A + if Γ.IsBalancedComponent ψ (insert (Γ.edge e₀) F) Cst then 1 else 0 := by
    rw [balancedComponentCount_def, card_subtype_split _ (· = Cst),
      (Nat.card_congr (Equiv.ofBijective awayFun haway_bij)).symm, card_subtype_singleton]
  have hsplit_F := card_subtype_split (Γ.IsBalancedComponent ψ F) (fun C ↦ C = Cs ∨ C = Ct)
  rw [← balancedComponentCount_def] at hsplit_F
  change Γ.balancedComponentCount ψ F = A + _ at hsplit_F
  have hsrc_iff := Γ.isBalancedComponent_insert_src_iff hψ F e₀
  by_cases hEq : Cs = Ct
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ by rw [← hEq, or_self]),
      card_subtype_singleton] at hsplit_F
    by_cases hCst_bal : Γ.IsBalancedComponent ψ (insert (Γ.edge e₀) F) Cst <;>
      by_cases hCs_bal : Γ.IsBalancedComponent ψ F Cs
    · simp only [hCst_bal, ↓reduceIte] at hsplit_ins; simp only [hCs_bal, ↓reduceIte] at hsplit_F
      exact ⟨Or.inl (by omega), ⟨fun _ ↦ Or.inl ⟨hEq, Or.inr hCst_bal⟩, fun _ ↦ by omega⟩⟩
    · obtain ⟨η, hηF, _⟩ := (hsrc_iff.1 hEq).mp hCst_bal
      exact (hCs_bal ((isBalancedComponent_iff_exists_potential hψ Cs).mpr ⟨η, hηF⟩)).elim
    · simp only [hCst_bal, ↓reduceIte] at hsplit_ins; simp only [hCs_bal, ↓reduceIte] at hsplit_F
      refine ⟨Or.inr (by omega), ⟨fun _ ↦ (by omega : False).elim, fun h ↦ ?_⟩⟩
      exfalso; rcases h with ⟨_, hns | hst⟩ | ⟨hne, _⟩
      exacts [hns hCs_bal, hCst_bal hst, hne hEq]
    · simp only [hCst_bal, ↓reduceIte] at hsplit_ins; simp only [hCs_bal, ↓reduceIte] at hsplit_F
      exact ⟨Or.inl (by omega), ⟨fun _ ↦ Or.inl ⟨hEq, Or.inl hCs_bal⟩, fun _ ↦ by omega⟩⟩
  · rw [card_subtype_pair_ne hEq] at hsplit_F
    have hiff := hsrc_iff.2 hEq
    have hCst_iff : Γ.IsBalancedComponent ψ (insert (Γ.edge e₀) F) Cst ↔
        Γ.IsBalancedComponent ψ F Cs ∧ Γ.IsBalancedComponent ψ F Ct := hiff
    by_cases hCs_bal : Γ.IsBalancedComponent ψ F Cs <;>
      by_cases hCt_bal : Γ.IsBalancedComponent ψ F Ct <;>
      simp only [hCst_iff, hCs_bal, hCt_bal, and_self, and_false, false_and,
        ↓reduceIte] at hsplit_ins hsplit_F
    · exact ⟨Or.inr (by omega), ⟨fun _ ↦ (by omega : False).elim,
        fun h ↦ h.elim (fun ⟨he, _⟩ ↦ (hEq he).elim) fun ⟨_, hns, _⟩ ↦ (hns hCs_bal).elim⟩⟩
    · exact ⟨Or.inr (by omega), ⟨fun _ ↦ (by omega : False).elim,
        fun h ↦ h.elim (fun ⟨he, _⟩ ↦ (hEq he).elim) fun ⟨_, hns, _⟩ ↦ (hns hCs_bal).elim⟩⟩
    · exact ⟨Or.inr (by omega), ⟨fun _ ↦ (by omega : False).elim,
        fun h ↦ h.elim (fun ⟨he, _⟩ ↦ (hEq he).elim) fun ⟨_, _, hnt⟩ ↦ (hnt hCt_bal).elim⟩⟩
    · exact ⟨Or.inl (by omega), ⟨fun _ ↦ Or.inr ⟨hEq, hCs_bal, hCt_bal⟩, fun _ ↦ by omega⟩⟩

variable {Γ} in
/-- **Single-Edge Step Dichotomy for Frame Rank**: inserting a single geometric edge `q : Γ.Edge`
into `F : Set Γ.Edge` either leaves `Γ.frameRank ψ` unchanged or increases it by `1`. -/
theorem frameRank_insert_eq_or_eq_add_one [Finite Γ.V] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) (q : Γ.Edge) :
    Γ.frameRank ψ (insert q F) = Γ.frameRank ψ F ∨
      Γ.frameRank ψ (insert q F) = Γ.frameRank ψ F + 1 := by
  obtain ⟨e₀, rfl⟩ := Γ.edge_surjective q
  have hle_F := Γ.balancedComponentCount_le_card ψ F
  have hle_ins := Γ.balancedComponentCount_le_card ψ (insert (Γ.edge e₀) F)
  rcases (Γ.balancedComponentCount_insert_step hψ F e₀).1 with h0 | h1
  · exact Or.inl (by rw [frameRank_def, frameRank_def, h0])
  · exact Or.inr (by rw [frameRank_def, frameRank_def]; omega)

variable {Γ} in
/-- Monotonicity and unit-increase bounds for `frameRank` upon inserting a single edge. -/
theorem frameRank_insert_bounds [Finite Γ.V] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) (q : Γ.Edge) :
    Γ.frameRank ψ F ≤ Γ.frameRank ψ (insert q F) ∧
      Γ.frameRank ψ (insert q F) ≤ Γ.frameRank ψ F + 1 := by
  rcases frameRank_insert_eq_or_eq_add_one hψ F q with h0 | h1 <;> omega

private theorem frameRank_insert_eq_of_subset [Finite Γ.V] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) {F₁ F₂ : Set Γ.Edge} (hsub : F₁ ⊆ F₂) (q : Γ.Edge)
    (heq₁ : Γ.frameRank ψ (insert q F₁) = Γ.frameRank ψ F₁) :
    Γ.frameRank ψ (insert q F₂) = Γ.frameRank ψ F₂ := by
  obtain ⟨e₂, rfl⟩ := Γ.edge_surjective q
  have hbal_eq₁ : Γ.balancedComponentCount ψ (insert (Γ.edge e₂) F₁) =
      Γ.balancedComponentCount ψ F₁ := by
    have hle₁ := Γ.balancedComponentCount_le_card ψ F₁
    have hle₁' := Γ.balancedComponentCount_le_card ψ (insert (Γ.edge e₂) F₁)
    rw [frameRank_def, frameRank_def] at heq₁; omega
  have hstep₁ := (Γ.balancedComponentCount_insert_step hψ F₁ e₂).2.mp hbal_eq₁
  let Cs₁ := (Γ.toGraph.restrict F₁).connectedComponentOf (Γ.src e₂) (by simp)
  let Ct₁ := (Γ.toGraph.restrict F₁).connectedComponentOf (Γ.tgt e₂) (by simp)
  let Cs₂ := (Γ.toGraph.restrict F₂).connectedComponentOf (Γ.src e₂) (by simp)
  let Ct₂ := (Γ.toGraph.restrict F₂).connectedComponentOf (Γ.tgt e₂) (by simp)
  have hle := Γ.toGraph.restrict_mono_right hsub
  have hVCs : V(Cs₁.val) ⊆ V(Cs₂.val) := fun _ hw ↦
    (Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mpr
      (((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hw).mono hle)
  have hVCt : V(Ct₁.val) ⊆ V(Ct₂.val) := fun _ hw ↦
    (Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mpr
      (((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hw).mono hle)
  have hunbal_s : ¬ Γ.IsBalancedComponent ψ F₁ Cs₁ → ¬ Γ.IsBalancedComponent ψ F₂ Cs₂ :=
    fun hn hb ↦ hn (hb.mono fun _ ⟨hdF, hs⟩ ↦ ⟨hsub hdF, hVCs hs⟩)
  have hunbal_t : ¬ Γ.IsBalancedComponent ψ F₁ Ct₁ → ¬ Γ.IsBalancedComponent ψ F₂ Ct₂ :=
    fun hn hb ↦ hn (hb.mono fun _ ⟨hdF, hs⟩ ↦ ⟨hsub hdF, hVCt hs⟩)
  have hstep₂ :
      (Cs₂ = Ct₂ ∧ (¬ Γ.IsBalancedComponent ψ F₂ Cs₂ ∨
        Γ.IsBalancedComponent ψ (insert (Γ.edge e₂) F₂)
          ((Γ.toGraph.restrict (insert (Γ.edge e₂) F₂)).connectedComponentOf
            (Γ.src e₂) (by simp)))) ∨
      (Cs₂ ≠ Ct₂ ∧ ¬ Γ.IsBalancedComponent ψ F₂ Cs₂ ∧ ¬ Γ.IsBalancedComponent ψ F₂ Ct₂) := by
    rcases hstep₁ with ⟨hEq₁, hnCs₁ | hbalCst₁⟩ | ⟨_, hnCs₁, hnCt₁⟩
    · exact Or.inl ⟨(Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mpr
        (((Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mp
          hEq₁).mono hle), Or.inl (hunbal_s hnCs₁)⟩
    · have hEq₂ : Cs₂ = Ct₂ :=
        (Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mpr
          (((Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mp
            hEq₁).mono hle)
      refine Or.inl ⟨hEq₂, ?_⟩
      by_cases hCs₂_bal : Γ.IsBalancedComponent ψ F₂ Cs₂
      · right
        obtain ⟨η₁, hη₁, hη₁_e₂⟩ :=
          ((Γ.isBalancedComponent_insert_src_iff hψ F₁ e₂).1 hEq₁).mp hbalCst₁
        obtain ⟨η₂, hη₂⟩ := (isBalancedComponent_iff_exists_potential hψ Cs₂).mp hCs₂_bal
        obtain ⟨g₀, hg₀⟩ := Γ.exists_eq_mul_const_of_component_potential Cs₁ hη₁
          fun d hdF hs ↦ hη₂ d (hsub hdF) (hVCs hs)
        have ht_mem : Γ.tgt e₂ ∈ V(Cs₁.val) := by
          rw [show Cs₁ = Ct₁ from hEq₁]
          exact Graph.mem_vertexSet_connectedComponentOf_self (by simp)
        refine ((Γ.isBalancedComponent_insert_src_iff hψ F₂ e₂).1 hEq₂).mpr ⟨η₂, hη₂, ?_⟩
        rw [hg₀ (Γ.src e₂) (Graph.mem_vertexSet_connectedComponentOf_self (by simp)),
          hg₀ (Γ.tgt e₂) ht_mem, hη₁_e₂]; group
      · exact Or.inl hCs₂_bal
    · exact (em (Cs₂ = Ct₂)).elim (fun hEq₂ ↦ Or.inl ⟨hEq₂, Or.inl (hunbal_s hnCs₁)⟩)
        fun hNe₂ ↦ Or.inr ⟨hNe₂, hunbal_s hnCs₁, hunbal_t hnCt₁⟩
  rw [frameRank_def, frameRank_def, (Γ.balancedComponentCount_insert_step hψ F₂ e₂).2.mpr hstep₂]

variable {Γ} in
/-- **Submodular Matroid Rank Theorem for `frameRank`** on any finite ground subset
`E : Set Γ.Edge`. -/
theorem isMatroidRankOn_frameRank_of_finite [Finite Γ.V] {E : Set Γ.Edge} (hE : E.Finite)
    {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    Matroid.IsMatroidRankOn E (Γ.frameRank ψ) := by
  classical
  refine ⟨Γ.frameRank_empty ψ, fun X _ q _ ↦ frameRank_insert_bounds hψ X q, fun X hXE Y hYE ↦ ?_⟩
  have hfin_diff : ∀ {D : Set Γ.Edge}, D.Finite → ∀ A Z : Set Γ.Edge, Z ⊆ A →
      Γ.frameRank ψ (A ∪ D) + Γ.frameRank ψ Z ≤ Γ.frameRank ψ A + Γ.frameRank ψ (Z ∪ D) := by
    intro D hDfin; induction D, hDfin using Set.Finite.induction_on with
    | empty => intro _ _ _; simp
    | @insert q s _ _ ih =>
      intro A Z hZA
      have hih := ih A Z hZA; rw [union_insert, union_insert]
      have hZ_b := frameRank_insert_bounds hψ (Z ∪ s) q
      have hA_b := frameRank_insert_bounds hψ (A ∪ s) q
      by_cases hZeq : Γ.frameRank ψ (insert q (Z ∪ s)) = Γ.frameRank ψ (Z ∪ s)
      · have hAeq := Γ.frameRank_insert_eq_of_subset hψ (union_subset_union_left s hZA) q hZeq
        omega
      · omega
  have hstep := hfin_diff ((hE.subset hYE).sdiff (t := X)) X (X ∩ Y) inter_subset_left
  have hu1 : X ∪ (Y \ X) = X ∪ Y := Set.ext fun q ↦
    ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr h'.1,
      fun h ↦ (em (q ∈ X)).elim Or.inl fun hqX ↦ h.elim (fun h' ↦ (hqX h').elim)
        fun hqY ↦ Or.inr ⟨hqY, hqX⟩⟩
  have hu2 : (X ∩ Y) ∪ (Y \ X) = Y := Set.ext fun q ↦
    ⟨fun h ↦ h.elim And.right And.left,
      fun hqY ↦ (em (q ∈ X)).elim (fun hqX ↦ Or.inl ⟨hqX, hqY⟩) fun hqX ↦ Or.inr ⟨hqY, hqX⟩⟩
  rw [hu1, hu2] at hstep; omega

variable {Γ} in
/-- **Submodular Matroid Rank Theorem for `frameRank`**: for any finite Serre graph `Γ` and
`G`-gain assignment `ψ`, `Γ.frameRank ψ` satisfies `Matroid.IsMatroidRankOn` on
`Set.univ : Set Γ.Edge`. -/
theorem isMatroidRankOn_frameRank [Finite Γ.V] [Finite Γ.E] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) :
    Matroid.IsMatroidRankOn (Set.univ : Set Γ.Edge) (Γ.frameRank ψ) :=
  isMatroidRankOn_frameRank_of_finite finite_univ hψ

end FrameRank

end TauCeti.SerreGraph
