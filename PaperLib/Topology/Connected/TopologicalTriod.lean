module

public import PaperLib.Topology.Connected.TopologicalGraph

import TauCeti.Topology.Frontier

/-!
# Wedge Unique-Arc Criterion, the Topological Triod, and the Parabolic Loop Graph

This module proves that the wedge union of two closed uniquely-arcwise-connected subspaces of a
Hausdorff space meeting at a single point is uniquely arcwise connected, and constructs two
explicit planar `Nontrivial` continuum models in `ℝ × ℝ` separating the one-dimensional continuum
hierarchy `IsTopologicalArc` ⊊ `IsTopologicalTree` ⊊ `IsTopologicalGraph`:

1. **`TopologicalTriod`**: the `3`-arm planar triod `([-1, 1] × {0}) ∪ ({0} × [0, 1])`, which is a
   topological graph and a topological tree with `Nat.card (endPoints TopologicalTriod) = 3`,
   central branch point `(0, 0) ∈ branchPoints TopologicalTriod`, and
   `¬ IsTopologicalArc TopologicalTriod`.
2. **`ParabolicLoopGraph`**: the `2`-arc planar loop joining `(0, 0)` and `(1, 0)` along a segment
   and the parabolic arch `{(t, t * (1 - t)) | t ∈ [0, 1]}`, which is a topological graph
   satisfying `¬ IsTopologicalTree ParabolicLoopGraph`.

## Main declarations

- `TopologicalSpace.existsUnique_isArcBetween_union_of_inter_singleton`: unique arcwise
  connectedness of a wedge union `X = Y ∪ E` along `Y ∩ E = {v}`.
- `TopologicalSpace.triodArmRight`, `TopologicalSpace.triodArmLeft`, `TopologicalSpace.triodArmUp`,
  `TopologicalSpace.topologicalTriodSet`, `TopologicalSpace.TopologicalTriod`: the `3`-arm planar
  topological triod.
- `TopologicalSpace.isTopologicalGraph_topologicalTriod`,
  `TopologicalSpace.isTopologicalTree_topologicalTriod`,
  `TopologicalSpace.card_endPoints_topologicalTriod`,
  `TopologicalSpace.not_isTopologicalArc_topologicalTriod`,
  `TopologicalSpace.zero_mem_branchPoints_topologicalTriod`: structural properties of
  `TopologicalTriod`.
- `TopologicalSpace.parabolicArcBottom`, `TopologicalSpace.parabolicArcTop`,
  `TopologicalSpace.parabolicLoopSet`, `TopologicalSpace.ParabolicLoopGraph`,
  `TopologicalSpace.isTopologicalGraph_parabolicLoopGraph`,
  `TopologicalSpace.not_isTopologicalTree_parabolicLoopGraph`: the `2`-arc planar parabolic loop
  graph separating `IsTopologicalGraph` from `IsTopologicalTree`.
- `TopologicalSpace.exists_nontrivial_mem_branchPoints`,
  `TopologicalSpace.exists_isTopologicalTree_not_isTopologicalArc`,
  `TopologicalSpace.exists_isTopologicalGraph_not_isTopologicalTree`: `Nontrivial` hierarchy
  separation witnesses.
-/

@[expose] public section

namespace TopologicalSpace

open Set Function

section WedgeUniqueArcs

private lemma frontier_compl_subset_singleton {X : Type*} [TopologicalSpace X] {Y E : Set X}
    {v : X} (hYc : IsClosed Y) (hEc : IsClosed E) (hcov : Y ∪ E = univ) (hinter : Y ∩ E = {v}) :
    frontier (Yᶜ) ⊆ {v} := by
  have hYc_sub_E : Yᶜ ⊆ E := fun z hzYc ↦ (hcov.symm ▸ mem_univ z).resolve_left hzYc
  rw [frontier, hYc.isOpen_compl.interior_eq]
  exact fun z ⟨hz_cl, hz_notYc⟩ ↦
    hinter ▸ ⟨not_not.mp hz_notYc, closure_minimal hYc_sub_E hEc hz_cl⟩

private lemma subset_left_of_isArcBetween_union_singleton {X : Type*} [TopologicalSpace X]
    {Y E A : Set X} {v x y : X} (hYc : IsClosed Y) (hEc : IsClosed E) (hcov : Y ∪ E = univ)
    (hinter : Y ∩ E = {v}) (hxY : x ∈ Y) (hyY : y ∈ Y) (hA : IsArcBetween A x y) : A ⊆ Y := by
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := isArcBetween_iff.mp hA
  rintro _ ⟨t₀, rfl⟩
  by_contra hnotY
  have ht₀_1 : t₀ < (1 : unitInterval) :=
    unitInterval.lt_one_iff_ne_one.mpr fun ho ↦ hnotY (ho ▸ hyY)
  have hfr_sub := frontier_compl_subset_singleton hYc hEc hcov hinter
  have h1 := (isPreconnected_Icc.image f hf.continuous.continuousOn).inter_frontier_nonempty
    (V := Yᶜ) ⟨f t₀, ⟨t₀, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩, hnotY⟩
    ⟨f 0, ⟨0, ⟨le_rfl, unitInterval.nonneg'⟩, rfl⟩, not_not.mpr hxY⟩
  have h2 := (isPreconnected_Icc.image f hf.continuous.continuousOn).inter_frontier_nonempty
    (V := Yᶜ) ⟨f t₀, ⟨t₀, ⟨le_rfl, unitInterval.le_one'⟩, rfl⟩, hnotY⟩
    ⟨f 1, ⟨1, ⟨ht₀_1.le, le_rfl⟩, rfl⟩, not_not.mpr hyY⟩
  obtain ⟨_, ⟨⟨s₁, hs₁, rfl⟩, hs₁_fr⟩⟩ := h1
  obtain ⟨_, ⟨⟨s₂, hs₂, rfl⟩, hs₂_fr⟩⟩ := h2
  have hfs₁ : f s₁ = v := mem_singleton_iff.mp (hfr_sub hs₁_fr)
  have hfs₂ : f s₂ = v := mem_singleton_iff.mp (hfr_sub hs₂_fr)
  have hvY : v ∈ Y := (hinter.symm ▸ mem_singleton v).1
  have hs₁_lt : s₁ < t₀ := hs₁.2.lt_of_ne fun h_eq ↦ hnotY (h_eq ▸ hfs₁ ▸ hvY)
  have hs₂_gt : t₀ < s₂ := hs₂.1.lt_of_ne' fun h_eq ↦ hnotY (h_eq ▸ hfs₂ ▸ hvY)
  exact (hs₁_lt.trans hs₂_gt).ne (hf.injective (hfs₁.trans hfs₂.symm))

/-- Wedge unique-arc criterion: if a Hausdorff space `X` is covered by two closed
uniquely-arcwise-connected subsets `Y` and `E` meeting at a singleton `{v}`, then every pair of
distinct points in `X` is joined by a unique arc in `X`. -/
theorem existsUnique_isArcBetween_union_of_inter_singleton {X : Type*} [TopologicalSpace X]
    [T2Space X] {Y E : Set X} {v : X} (hYc : IsClosed Y) (hEc : IsClosed E)
    (hcov : Y ∪ E = univ) (hinter : Y ∩ E = {v})
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∃! A : Set X, A ⊆ Y ∧ IsArcBetween A x y)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃! A : Set X, A ⊆ E ∧ IsArcBetween A x y) :
    ∀ x y : X, x ≠ y → ∃! A : Set X, IsArcBetween A x y := by
  have hv : v ∈ Y ∩ E := hinter.symm ▸ mem_singleton v
  have hvYE : v ∈ Y ∧ v ∈ E := hv
  have hcov' : E ∪ Y = univ := union_comm Y E ▸ hcov
  have hinter' : E ∩ Y = {v} := inter_comm Y E ▸ hinter
  have hmixed : ∀ {x y : X}, x ∈ Y → x ∉ E → y ∈ E → y ∉ Y →
      ∃! A : Set X, IsArcBetween A x y := by
    intro x y hxY hx_notE hyE hy_notY
    have hxv : x ≠ v := fun h ↦ hx_notE (h ▸ hvYE.2)
    have hvy : v ≠ y := fun h ↦ hy_notY (h ▸ hvYE.1)
    obtain ⟨A₁, ⟨hA₁Y, hA₁⟩, hA₁_uniq⟩ := hY x hxY v hvYE.1 hxv
    obtain ⟨A₂, ⟨hA₂E, hA₂⟩, hA₂_uniq⟩ := hE v hvYE.2 y hyE hvy
    have hA_inter : A₁ ∩ A₂ = {v} := Subset.antisymm
      (fun z hz ↦ hinter ▸ ⟨hA₁Y hz.1, hA₂E hz.2⟩)
      (singleton_subset_iff.mpr ⟨hA₁.snd_mem, hA₂.fst_mem⟩)
    refine ⟨A₁ ∪ A₂, hA₁.union hA₂ hA_inter, fun B hB ↦ ?_⟩
    have hfr_sub := frontier_compl_subset_singleton hYc hEc hcov hinter
    obtain ⟨w, hwB, hw_fr⟩ := hB.isContinuum.isPreconnected.inter_frontier_nonempty (V := Yᶜ)
      ⟨y, hB.snd_mem, hy_notY⟩ ⟨x, hB.fst_mem, not_not.mpr hxY⟩
    have hvB : v ∈ B := (mem_singleton_iff.mp (hfr_sub hw_fr)) ▸ hwB
    obtain ⟨B₁, B₂, hB₁, hB₂, hB_eq, _⟩ := hB.exists_split hvB hxv.symm hvy
    have hB₁Y : B₁ ⊆ Y :=
      subset_left_of_isArcBetween_union_singleton hYc hEc hcov hinter hxY hvYE.1 hB₁
    have hB₂E : B₂ ⊆ E :=
      subset_left_of_isArcBetween_union_singleton hEc hYc hcov' hinter' hvYE.2 hyE hB₂
    rw [← hB_eq, hA₁_uniq B₁ ⟨hB₁Y, hB₁⟩, hA₂_uniq B₂ ⟨hB₂E, hB₂⟩]
  intro x y hxy
  by_cases hxY : x ∈ Y
  · by_cases hyY : y ∈ Y
    · obtain ⟨A, ⟨_, hA⟩, huniq⟩ := hY x hxY y hyY hxy
      exact ⟨A, hA, fun B hB ↦ huniq B
        ⟨subset_left_of_isArcBetween_union_singleton hYc hEc hcov hinter hxY hyY hB, hB⟩⟩
    · have hyE : y ∈ E := (hcov.symm ▸ mem_univ y).resolve_left hyY
      by_cases hxE : x ∈ E
      · obtain ⟨A, ⟨_, hA⟩, huniq⟩ := hE x hxE y hyE hxy
        exact ⟨A, hA, fun B hB ↦ huniq B
          ⟨subset_left_of_isArcBetween_union_singleton hEc hYc hcov' hinter' hxE hyE hB, hB⟩⟩
      · exact hmixed hxY hxE hyE hyY
  · have hxE : x ∈ E := (hcov.symm ▸ mem_univ x).resolve_left hxY
    by_cases hyE : y ∈ E
    · obtain ⟨A, ⟨_, hA⟩, huniq⟩ := hE x hxE y hyE hxy
      exact ⟨A, hA, fun B hB ↦ huniq B
        ⟨subset_left_of_isArcBetween_union_singleton hEc hYc hcov' hinter' hxE hyE hB, hB⟩⟩
    · have hyY : y ∈ Y := (hcov.symm ▸ mem_univ y).resolve_right hyE
      obtain ⟨A, hA, huniq⟩ := hmixed hyY hyE hxE hxY
      exact ⟨A, hA.symm, fun B hB ↦ huniq B hB.symm⟩

end WedgeUniqueArcs

section PlanarModels

/-- Right horizontal arm `[0, 1] × {0}` of the planar topological triod. -/
def triodArmRight : Set (ℝ × ℝ) := (fun t : ℝ ↦ (t, (0 : ℝ))) '' Icc 0 1

lemma triodArmRight_def : triodArmRight = (fun t : ℝ ↦ (t, (0 : ℝ))) '' Icc 0 1 := rfl

@[simp, grind =]
lemma mem_triodArmRight_iff {p : ℝ × ℝ} :
    p ∈ triodArmRight ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [triodArmRight, mem_image, mem_Icc, Prod.mk.injEq]
  exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htx, h0y⟩ ↦ ⟨htx ▸ ht0, htx ▸ ht1, h0y.symm⟩,
    fun ⟨hx0, hx1, hy⟩ ↦ ⟨x, ⟨hx0, hx1⟩, rfl, hy.symm⟩⟩

/-- Left horizontal arm `[-1, 0] × {0}` of the planar topological triod. -/
def triodArmLeft : Set (ℝ × ℝ) := (fun t : ℝ ↦ (-t, (0 : ℝ))) '' Icc 0 1

lemma triodArmLeft_def : triodArmLeft = (fun t : ℝ ↦ (-t, (0 : ℝ))) '' Icc 0 1 := rfl

@[simp, grind =]
lemma mem_triodArmLeft_iff {p : ℝ × ℝ} :
    p ∈ triodArmLeft ↔ -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [triodArmLeft, mem_image, mem_Icc, Prod.mk.injEq]
  exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htx, h0y⟩ ↦ ⟨by linarith, by linarith, h0y.symm⟩,
    fun ⟨hx0, hx1, hy⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x, hy.symm⟩⟩

/-- Upper vertical arm `{0} × [0, 1]` of the planar topological triod. -/
def triodArmUp : Set (ℝ × ℝ) := (fun t : ℝ ↦ ((0 : ℝ), t)) '' Icc 0 1

lemma triodArmUp_def : triodArmUp = (fun t : ℝ ↦ ((0 : ℝ), t)) '' Icc 0 1 := rfl

@[simp, grind =]
lemma mem_triodArmUp_iff {p : ℝ × ℝ} :
    p ∈ triodArmUp ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rcases p with ⟨x, y⟩
  simp only [triodArmUp, mem_image, mem_Icc, Prod.mk.injEq]
  exact ⟨fun ⟨t, ⟨ht0, ht1⟩, h0x, hty⟩ ↦ ⟨h0x.symm, hty ▸ ht0, hty ▸ ht1⟩,
    fun ⟨hx, hy0, hy1⟩ ↦ ⟨y, ⟨hy0, hy1⟩, hx.symm, rfl⟩⟩

/-- The `3`-arm planar triod subset `([-1, 1] × {0}) ∪ ({0} × [0, 1])` in `ℝ × ℝ`. -/
def topologicalTriodSet : Set (ℝ × ℝ) := (triodArmRight ∪ triodArmLeft) ∪ triodArmUp

lemma topologicalTriodSet_def :
    topologicalTriodSet = (triodArmRight ∪ triodArmLeft) ∪ triodArmUp := rfl

@[simp, grind =]
lemma mem_topologicalTriodSet_iff {p : ℝ × ℝ} :
    p ∈ topologicalTriodSet ↔ (p ∈ triodArmRight ∨ p ∈ triodArmLeft) ∨ p ∈ triodArmUp := Iff.rfl

/-- The `3`-arm planar topological triod equipped with the subspace topology from `ℝ × ℝ`. -/
abbrev TopologicalTriod : Type := topologicalTriodSet

/-- The origin `(0, 0)` belongs to `topologicalTriodSet`. -/
lemma zero_mem_topologicalTriodSet : ((0 : ℝ), (0 : ℝ)) ∈ topologicalTriodSet :=
  Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

/-- The right tip `(1, 0)` belongs to `topologicalTriodSet`. -/
lemma right_tip_mem_topologicalTriodSet : ((1 : ℝ), (0 : ℝ)) ∈ topologicalTriodSet :=
  Or.inl (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)

/-- The left tip `(-1, 0)` belongs to `topologicalTriodSet`. -/
lemma left_tip_mem_topologicalTriodSet : ((-1 : ℝ), (0 : ℝ)) ∈ topologicalTriodSet :=
  Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩)

/-- The upper tip `(0, 1)` belongs to `topologicalTriodSet`. -/
lemma up_tip_mem_topologicalTriodSet : ((0 : ℝ), (1 : ℝ)) ∈ topologicalTriodSet :=
  Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- `TopologicalTriod` is nontrivial. -/
instance instNontrivialTopologicalTriod : Nontrivial TopologicalTriod :=
  ⟨⟨(0, 0), zero_mem_topologicalTriodSet⟩, ⟨(1, 0), right_tip_mem_topologicalTriodSet⟩,
    fun h ↦ zero_ne_one (congrArg (Prod.fst ∘ Subtype.val) h)⟩

/-- Theorem alias for nontriviality of `TopologicalTriod`. -/
theorem nontrivial_topologicalTriod : Nontrivial TopologicalTriod := inferInstance

private lemma isArcBetween_planar_curve {φ : ℝ → ℝ × ℝ} (hcont : Continuous φ)
    (hinj : InjOn φ (Icc 0 1)) : IsArcBetween (φ '' Icc 0 1) (φ 0) (φ 1) := by
  let f : unitInterval → ℝ × ℝ := fun t ↦ φ t.val
  have hf_cont : Continuous f := hcont.comp continuous_subtypeVal
  have hf_inj : Injective f := fun s t hst ↦ Subtype.ext (hinj s.property t.property hst)
  have hrng : range f = φ '' Icc 0 1 := by
    ext p; simp only [f, mem_range, mem_image]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hp⟩ ↦ ⟨⟨t, ht⟩, hp⟩⟩
  exact isArcBetween_iff.mpr ⟨f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding, hrng, rfl, rfl⟩

private lemma isArcBetween_subspace_lift {S A : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (hAS : A ⊆ S)
    (hA : IsArcBetween A x y) :
    IsArcBetween ((Subtype.val : S → ℝ × ℝ) ⁻¹' A) ⟨x, hAS hA.fst_mem⟩ ⟨y, hAS hA.snd_mem⟩ := by
  obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp hA
  let fS : unitInterval → S := fun t ↦ ⟨f t, hAS (hrng ▸ mem_range_self t)⟩
  have hfS_cont : Continuous fS := Continuous.subtype_mk hf.continuous _
  have hfS_inj : Injective fS := fun s t hst ↦ hf.injective (congrArg Subtype.val hst)
  have hfS_rng : range fS = Subtype.val ⁻¹' A := by
    ext z; simp only [fS, mem_range, mem_preimage, ← hrng]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
  exact isArcBetween_iff.mpr ⟨fS, (hfS_cont.isClosedEmbedding hfS_inj).isEmbedding, hfS_rng,
    Subtype.ext h0, Subtype.ext h1⟩

private lemma isArcBetween_triodArmRight : IsArcBetween triodArmRight (0, 0) (1, 0) :=
  isArcBetween_planar_curve (by fun_prop) fun _ _ _ _ h ↦ congrArg Prod.fst h

private lemma isArcBetween_triodArmLeft : IsArcBetween triodArmLeft (0, 0) (-1, 0) := by
  simpa [triodArmLeft] using isArcBetween_planar_curve (φ := fun t : ℝ ↦ (-t, (0 : ℝ)))
    (by fun_prop) fun _ _ _ _ h ↦ neg_injective (congrArg Prod.fst h)

private lemma isArcBetween_triodArmUp : IsArcBetween triodArmUp (0, 0) (0, 1) :=
  isArcBetween_planar_curve (by fun_prop) fun _ _ _ _ h ↦ congrArg Prod.snd h

private lemma triod_three_edge_decomposition :
    IsGraphDecomposition (X := TopologicalTriod)
      ![Subtype.val ⁻¹' triodArmRight, Subtype.val ⁻¹' triodArmLeft,
        Subtype.val ⁻¹' triodArmUp] := by
  have h0 : IsArcBetween (Subtype.val ⁻¹' triodArmRight : Set TopologicalTriod)
      ⟨(0, 0), zero_mem_topologicalTriodSet⟩ ⟨(1, 0), right_tip_mem_topologicalTriodSet⟩ :=
    isArcBetween_subspace_lift (subset_union_left.trans subset_union_left)
      isArcBetween_triodArmRight
  have h1 : IsArcBetween (Subtype.val ⁻¹' triodArmLeft : Set TopologicalTriod)
      ⟨(0, 0), zero_mem_topologicalTriodSet⟩ ⟨(-1, 0), left_tip_mem_topologicalTriodSet⟩ :=
    isArcBetween_subspace_lift (subset_union_right.trans subset_union_left)
      isArcBetween_triodArmLeft
  have h2 : IsArcBetween (Subtype.val ⁻¹' triodArmUp : Set TopologicalTriod)
      ⟨(0, 0), zero_mem_topologicalTriodSet⟩ ⟨(0, 1), up_tip_mem_topologicalTriodSet⟩ :=
    isArcBetween_subspace_lift subset_union_right isArcBetween_triodArmUp
  refine isGraphDecomposition_iff.mpr ⟨?_, ?_, ?_⟩
  · ext p
    simp only [mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, mem_preimage, mem_univ, iff_true]
    rcases p.property with (hpR | hpL) | hpU
    · exact Or.inl hpR
    · exact Or.inr (Or.inl hpL)
    · exact Or.inr (Or.inr hpU)
  · intro i
    fin_cases i
    · exact h0.isArcSubset
    · exact h1.isArcSubset
    · exact h2.isArcSubset
  · have h_rl : ∀ p : TopologicalTriod,
        p.val ∈ triodArmRight → p.val ∈ triodArmLeft →
            p = ⟨(0, 0), zero_mem_topologicalTriodSet⟩ := by
      rintro p hR hL; apply Subtype.ext; ext
      · linarith [(mem_triodArmRight_iff.mp hR).1, (mem_triodArmLeft_iff.mp hL).2.1]
      · exact (mem_triodArmRight_iff.mp hR).2.2
    have h_ru : ∀ p : TopologicalTriod,
        p.val ∈ triodArmRight → p.val ∈ triodArmUp →
            p = ⟨(0, 0), zero_mem_topologicalTriodSet⟩ := by
      rintro p hR hU; apply Subtype.ext; ext
      · exact (mem_triodArmUp_iff.mp hU).1
      · exact (mem_triodArmRight_iff.mp hR).2.2
    have h_lu : ∀ p : TopologicalTriod,
        p.val ∈ triodArmLeft → p.val ∈ triodArmUp → p = ⟨(0, 0), zero_mem_topologicalTriodSet⟩ := by
      rintro p hL hU; apply Subtype.ext; ext
      · exact (mem_triodArmUp_iff.mp hU).1
      · exact (mem_triodArmLeft_iff.mp hL).2.2
    intro i j hij p hp
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hp ⊢; rw [h0.subEndPoints_eq, h1.subEndPoints_eq, h_rl p hp.1 hp.2]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · dsimp at hp ⊢; rw [h0.subEndPoints_eq, h2.subEndPoints_eq, h_ru p hp.1 hp.2]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · dsimp at hp ⊢; rw [h1.subEndPoints_eq, h0.subEndPoints_eq, h_rl p hp.2 hp.1]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact absurd rfl hij
    · dsimp at hp ⊢; rw [h1.subEndPoints_eq, h2.subEndPoints_eq, h_lu p hp.1 hp.2]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · dsimp at hp ⊢; rw [h2.subEndPoints_eq, h0.subEndPoints_eq, h_ru p hp.2 hp.1]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · dsimp at hp ⊢; rw [h2.subEndPoints_eq, h1.subEndPoints_eq, h_lu p hp.2 hp.1]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact absurd rfl hij

/-- `TopologicalTriod` is a topological graph. -/
theorem isTopologicalGraph_topologicalTriod : IsTopologicalGraph TopologicalTriod := by
  have hcomp : CompactSpace TopologicalTriod :=
    isCompact_iff_compactSpace.mp
      (((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))).union
        (isCompact_Icc.image (by fun_prop)))
  have hR_conn : IsConnected triodArmRight := (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hL_conn : IsConnected triodArmLeft := (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hU_conn : IsConnected triodArmUp := (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hRL_conn : IsConnected (triodArmRight ∪ triodArmLeft) :=
    hR_conn.union ⟨(0, 0), ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
      hL_conn
  have hconn : ConnectedSpace TopologicalTriod :=
    isConnected_iff_connectedSpace.mp
      (hRL_conn.union ⟨(0, 0), Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ hU_conn)
  exact isTopologicalGraph_iff.mpr ⟨hcomp, hconn, inferInstance, 3, _,
    triod_three_edge_decomposition⟩

/-- `TopologicalTriod` is a topological tree. -/
theorem isTopologicalTree_topologicalTriod : IsTopologicalTree TopologicalTriod := by
  have hgraph := isTopologicalGraph_topologicalTriod
  have : CompactSpace TopologicalTriod := hgraph.compactSpace
  let Y : Set TopologicalTriod := Subtype.val ⁻¹' (triodArmRight ∪ triodArmLeft)
  let E : Set TopologicalTriod := Subtype.val ⁻¹' triodArmUp
  let v : TopologicalTriod := ⟨(0, 0), zero_mem_topologicalTriodSet⟩
  have hRL_eq : triodArmRight ∪ triodArmLeft = (fun t : ℝ ↦ (t, (0 : ℝ))) '' Icc (-1) 1 := by
    ext p; simp only [triodArmRight, triodArmLeft, mem_union, mem_image, mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
      · exact ⟨t, ⟨by linarith, ht1⟩, rfl⟩
      · exact ⟨-t, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact (le_total 0 t).elim (fun h0 ↦ Or.inl ⟨t, ⟨h0, ht2⟩, rfl⟩) fun h0 ↦
        Or.inr ⟨-t, ⟨by linarith, by linarith⟩, by simp⟩
  have hYc : IsClosed Y := by
    have hY_eq : Y = Subtype.val ⁻¹' ((fun t : ℝ ↦ (t, (0 : ℝ))) '' Icc (-1) 1) := by rw [← hRL_eq]
    exact hY_eq ▸ ((isCompact_Icc.image (by fun_prop)).isClosed).preimage continuous_subtypeVal
  have hEc : IsClosed E :=
    ((isCompact_Icc.image (by fun_prop)).isClosed).preimage continuous_subtypeVal
  have hcov : Y ∪ E = univ := by ext p; exact ⟨fun _ ↦ mem_univ p, fun _ ↦ p.property⟩
  have hinter : Y ∩ E = {v} := by
    ext p
    simp only [Y, E, hRL_eq, triodArmUp, mem_inter_iff, mem_preimage, mem_image, mem_Icc,
      mem_singleton_iff]
    refine ⟨fun ⟨⟨s, _, hs_eq⟩, ⟨t, _, ht_eq⟩⟩ ↦ ?_, ?_⟩
    · apply Subtype.ext
      have hs0 : s = 0 := (congrArg Prod.fst hs_eq).trans (congrArg Prod.fst ht_eq).symm
      rw [← hs_eq, hs0]
    · rintro rfl
      exact ⟨⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hY_tree : IsTopologicalTree Y := by
    have hmem_RL : ∀ t : Icc (-1 : ℝ) 1, (t.val, (0 : ℝ)) ∈ triodArmRight ∪ triodArmLeft :=
      fun t ↦ hRL_eq.symm ▸ ⟨t.val, t.property, rfl⟩
    let φ : Icc (-1 : ℝ) 1 → Y := fun t ↦ ⟨⟨(t.val, 0), Or.inl (hmem_RL t)⟩, hmem_RL t⟩
    have hφ_cont : Continuous φ :=
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    have hφ_bi : Bijective φ := ⟨fun s t hst ↦
      Subtype.ext (congrArg (Prod.fst ∘ Subtype.val ∘ Subtype.val) hst), fun y ↦ by
      have hy_img : y.val.val ∈ (fun t : ℝ ↦ (t, (0 : ℝ))) '' Icc (-1) 1 := hRL_eq ▸ y.property
      obtain ⟨t, ht, hy_eq⟩ := hy_img
      exact ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext hy_eq)⟩⟩
    exact (isTopologicalTree_Icc (by norm_num : (-1 : ℝ) < 1)).of_homeomorph
      ((hφ_cont.isClosedEmbedding hφ_bi.1).toHomeomorphOfSurjective hφ_bi.2)
  have hE_tree : IsTopologicalTree E := by
    let ψ : Icc (0 : ℝ) 1 → E := fun t ↦
      ⟨⟨(0, t.val), Or.inr ⟨t.val, t.property, rfl⟩⟩, ⟨t.val, t.property, rfl⟩⟩
    have hψ_cont : Continuous ψ :=
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    have hψ_bi : Bijective ψ := ⟨fun s t hst ↦
      Subtype.ext (congrArg (Prod.snd ∘ Subtype.val ∘ Subtype.val) hst), fun y ↦ by
      obtain ⟨t, ht, hy_eq⟩ := y.property
      exact ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext hy_eq)⟩⟩
    exact (isTopologicalTree_Icc zero_lt_one).of_homeomorph
      ((hψ_cont.isClosedEmbedding hψ_bi.1).toHomeomorphOfSurjective hψ_bi.2)
  have lift_uniq : ∀ {S : Set TopologicalTriod}, IsTopologicalTree S →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃! A : Set TopologicalTriod, A ⊆ S ∧ IsArcBetween A x y := by
    intro S hS x hxS y hyS hxy
    have hxyS : (⟨x, hxS⟩ : S) ≠ ⟨y, hyS⟩ := fun h ↦ hxy (congrArg Subtype.val h)
    obtain ⟨A₀, hA₀, huniq₀⟩ := hS.existsUnique_isArcBetween hxyS
    refine ⟨Subtype.val '' A₀, ⟨Subtype.coe_image_subset S A₀,
      hA₀.image_of_isEmbedding Topology.IsEmbedding.subtypeVal⟩, fun B ⟨hBS, hB⟩ ↦ ?_⟩
    obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp hB
    let fS : unitInterval → S := fun t ↦ ⟨f t, hBS (hrng ▸ mem_range_self t)⟩
    have hfS_emb : Topology.IsEmbedding fS :=
      ((Continuous.subtype_mk hf.continuous _).isClosedEmbedding
        fun s t hst ↦ hf.injective (congrArg Subtype.val hst)).isEmbedding
    have hfS_rng : range fS = Subtype.val ⁻¹' B := by
      ext z; simp only [fS, mem_range, mem_preimage, ← hrng]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
    have hpre_eq : Subtype.val ⁻¹' B = A₀ :=
      huniq₀ (Subtype.val ⁻¹' B)
        (isArcBetween_iff.mpr ⟨fS, hfS_emb, hfS_rng, Subtype.ext h0, Subtype.ext h1⟩)
    rw [← hpre_eq, Subtype.image_preimage_coe, inter_eq_right.mpr hBS]
  exact isTopologicalTree_iff.mpr ⟨hgraph, existsUnique_isArcBetween_union_of_inter_singleton
    hYc hEc hcov hinter (lift_uniq hY_tree) (lift_uniq hE_tree)⟩

/-- `TopologicalTriod` has exactly `3` intrinsic endpoints. -/
theorem card_endPoints_topologicalTriod : Nat.card (endPoints TopologicalTriod) = 3 := by
  let e : Fin 3 → Set TopologicalTriod :=
    ![Subtype.val ⁻¹' triodArmRight, Subtype.val ⁻¹' triodArmLeft, Subtype.val ⁻¹' triodArmUp]
  have he : IsGraphDecomposition e := triod_three_edge_decomposition
  let p₀ : TopologicalTriod := ⟨(0, 0), zero_mem_topologicalTriodSet⟩
  let pR : TopologicalTriod := ⟨(1, 0), right_tip_mem_topologicalTriodSet⟩
  let pL : TopologicalTriod := ⟨(-1, 0), left_tip_mem_topologicalTriodSet⟩
  let pU : TopologicalTriod := ⟨(0, 1), up_tip_mem_topologicalTriodSet⟩
  have h0_arc : IsArcBetween (e 0) p₀ pR :=
    isArcBetween_subspace_lift (subset_union_left.trans subset_union_left)
      isArcBetween_triodArmRight
  have h1_arc : IsArcBetween (e 1) p₀ pL :=
    isArcBetween_subspace_lift (subset_union_right.trans subset_union_left)
      isArcBetween_triodArmLeft
  have h2_arc : IsArcBetween (e 2) p₀ pU :=
    isArcBetween_subspace_lift subset_union_right isArcBetween_triodArmUp
  have hpR_end : pR ∈ endPoints TopologicalTriod := by
    refine he.mem_endPoints_of_unique_edge (i := 0) (h0_arc.subEndPoints_eq ▸ Or.inr rfl) ?_
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · exact fun h ↦ by linarith [(mem_triodArmLeft_iff.mp h).2.1]
    · exact fun h ↦ one_ne_zero (mem_triodArmUp_iff.mp h).1
  have hpL_end : pL ∈ endPoints TopologicalTriod := by
    refine he.mem_endPoints_of_unique_edge (i := 1) (h1_arc.subEndPoints_eq ▸ Or.inr rfl) ?_
    intro j hj; fin_cases j
    · exact fun h ↦ by linarith [(mem_triodArmRight_iff.mp h).1]
    · exact absurd rfl hj
    · exact fun h ↦ by linarith [(mem_triodArmUp_iff.mp h).1]
  have hpU_end : pU ∈ endPoints TopologicalTriod := by
    refine he.mem_endPoints_of_unique_edge (i := 2) (h2_arc.subEndPoints_eq ▸ Or.inr rfl) ?_
    intro j hj; fin_cases j
    · exact fun h ↦ one_ne_zero (mem_triodArmRight_iff.mp h).2.2
    · exact fun h ↦ one_ne_zero (mem_triodArmLeft_iff.mp h).2.2
    · exact absurd rfl hj
  have hp₀_not_end : p₀ ∉ endPoints TopologicalTriod := by
    have hinter_01 : e 0 ∩ e 1 = {p₀} := Subset.antisymm
      (fun p ⟨hR, hL⟩ ↦ Subtype.ext <| Prod.ext
        (by linarith [(mem_triodArmRight_iff.mp hR).1, (mem_triodArmLeft_iff.mp hL).2.1])
        (mem_triodArmRight_iff.mp hR).2.2)
      (singleton_subset_iff.mpr ⟨h0_arc.fst_mem, h1_arc.fst_mem⟩)
    exact notMem_endPoints_of_inter_eq_singleton h0_arc.isContinuum.isPreconnected
      h1_arc.isContinuum.isPreconnected hinter_01
      ⟨pR, h0_arc.snd_mem, h0_arc.ne.symm⟩ ⟨pL, h1_arc.snd_mem, h1_arc.ne.symm⟩
  have hend_eq : endPoints TopologicalTriod = {pR, pL, pU} := by
    refine Subset.antisymm (fun p hp ↦ ?_) ?_
    · obtain ⟨i, hpi⟩ := mem_graphVertexSet_iff.mp (he.endPoints_subset_graphVertexSet hp)
      fin_cases i
      · dsimp at hpi; rw [h0_arc.subEndPoints_eq] at hpi
        exact hpi.elim (fun h ↦ absurd (h ▸ hp) hp₀_not_end) Or.inl
      · dsimp at hpi; rw [h1_arc.subEndPoints_eq] at hpi
        exact hpi.elim (fun h ↦ absurd (h ▸ hp) hp₀_not_end) (Or.inr ∘ Or.inl)
      · dsimp at hpi; rw [h2_arc.subEndPoints_eq] at hpi
        exact hpi.elim (fun h ↦ absurd (h ▸ hp) hp₀_not_end) (Or.inr ∘ Or.inr)
    · rintro p (rfl | rfl | rfl) <;> assumption
  have hRL : pR ≠ pL := fun h ↦ by
    have : (1 : ℝ) = -1 := congrArg (Prod.fst ∘ Subtype.val) h; norm_num at this
  have hRU : pR ≠ pU := fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h)
  have hLU : pL ≠ pU := fun h ↦ by
    have : (-1 : ℝ) = 0 := congrArg (Prod.fst ∘ Subtype.val) h; norm_num at this
  rw [hend_eq, Nat.card_coe_set_eq,
    ncard_insert_of_notMem (by simp [hRL, hRU]), ncard_pair hLU]

/-- `TopologicalTriod` is not a topological arc. -/
theorem not_isTopologicalArc_topologicalTriod : ¬ IsTopologicalArc TopologicalTriod := by
  intro harc
  have h2 := harc.card_endPoints
  rw [card_endPoints_topologicalTriod] at h2
  norm_num at h2

private lemma ne_of_mem_edges_of_ne_center {e : Fin 3 → Set TopologicalTriod}
    (he : IsGraphDecomposition e) {i j : Fin 3} (hij : i ≠ j)
    {p₀ q₁ q₂ y₁ y₂ : TopologicalTriod} (hi : subEndPoints (e i) = {p₀, q₁})
    (hj : subEndPoints (e j) = {p₀, q₂}) (hq : q₁ ≠ q₂) (hy₁ : y₁ ∈ e i) (hy₂ : y₂ ∈ e j)
    (hy₁_ne : y₁ ≠ p₀) : y₁ ≠ y₂ := fun h_eq ↦ by
  have h_sub := (isGraphDecomposition_iff.mp he).2.2 i j hij ⟨hy₁, h_eq ▸ hy₂⟩
  have hp₁ : y₁ ∈ ({p₀, q₁} : Set TopologicalTriod) := hi ▸ h_sub.1
  have hp₂ : y₁ ∈ ({p₀, q₂} : Set TopologicalTriod) := hj ▸ h_sub.2
  exact hq ((hp₁.resolve_left hy₁_ne).symm.trans (hp₂.resolve_left hy₁_ne))

/-- The central vertex `(0, 0)` of `TopologicalTriod` belongs to `branchPoints TopologicalTriod`. -/
theorem zero_mem_branchPoints_topologicalTriod :
    (⟨(0, 0), zero_mem_topologicalTriodSet⟩ : TopologicalTriod) ∈
      branchPoints TopologicalTriod := by
  let e : Fin 3 → Set TopologicalTriod :=
    ![Subtype.val ⁻¹' triodArmRight, Subtype.val ⁻¹' triodArmLeft, Subtype.val ⁻¹' triodArmUp]
  let p₀ : TopologicalTriod := ⟨(0, 0), zero_mem_topologicalTriodSet⟩
  let pR : TopologicalTriod := ⟨(1, 0), right_tip_mem_topologicalTriodSet⟩
  let pL : TopologicalTriod := ⟨(-1, 0), left_tip_mem_topologicalTriodSet⟩
  let pU : TopologicalTriod := ⟨(0, 1), up_tip_mem_topologicalTriodSet⟩
  have h0_arc : IsArcBetween (e 0) p₀ pR :=
    isArcBetween_subspace_lift (subset_union_left.trans subset_union_left)
      isArcBetween_triodArmRight
  have h1_arc : IsArcBetween (e 1) p₀ pL :=
    isArcBetween_subspace_lift (subset_union_right.trans subset_union_left)
      isArcBetween_triodArmLeft
  have h2_arc : IsArcBetween (e 2) p₀ pU :=
    isArcBetween_subspace_lift subset_union_right isArcBetween_triodArmUp
  let V : Set TopologicalTriod := ({pR, pL, pU} : Set TopologicalTriod)ᶜ
  have hVo : IsOpen V := (({pR, pL, pU} : Set TopologicalTriod).toFinite.isClosed).isOpen_compl
  have hp₀V : p₀ ∈ V := by
    simp only [V, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨h0_arc.ne, h1_arc.ne, h2_arc.ne⟩
  rw [mem_branchPoints_iff]
  intro h_all
  obtain ⟨U, hUo, hp₀U, hUV, hfr_le⟩ := h_all V (hVo.mem_nhds hp₀V)
  obtain ⟨y₀, hy₀_e, hy₀_fr⟩ := h0_arc.isContinuum.isPreconnected.inter_frontier_nonempty
    ⟨p₀, h0_arc.fst_mem, hp₀U⟩ ⟨pR, h0_arc.snd_mem, fun hU ↦ hUV hU (Or.inl rfl)⟩
  obtain ⟨y₁, hy₁_e, hy₁_fr⟩ := h1_arc.isContinuum.isPreconnected.inter_frontier_nonempty
    ⟨p₀, h1_arc.fst_mem, hp₀U⟩ ⟨pL, h1_arc.snd_mem, fun hU ↦ hUV hU (Or.inr (Or.inl rfl))⟩
  obtain ⟨y₂, hy₂_e, hy₂_fr⟩ := h2_arc.isContinuum.isPreconnected.inter_frontier_nonempty
    ⟨p₀, h2_arc.fst_mem, hp₀U⟩ ⟨pU, h2_arc.snd_mem, fun hU ↦ hUV hU (Or.inr (Or.inr rfl))⟩
  have hnot_p₀ : ∀ z ∈ frontier U, z ≠ p₀ := fun z hz h_eq ↦ by
    rw [frontier, hUo.interior_eq] at hz
    exact hz.2 (h_eq ▸ hp₀U)
  have he : IsGraphDecomposition e := triod_three_edge_decomposition
  have h01 : y₀ ≠ y₁ := ne_of_mem_edges_of_ne_center he (by decide) h0_arc.subEndPoints_eq
    h1_arc.subEndPoints_eq (fun h ↦ by
      have : (1 : ℝ) = -1 := congrArg (Prod.fst ∘ Subtype.val) h; norm_num at this)
    hy₀_e hy₁_e (hnot_p₀ y₀ hy₀_fr)
  have h02 : y₀ ≠ y₂ := ne_of_mem_edges_of_ne_center he (by decide) h0_arc.subEndPoints_eq
    h2_arc.subEndPoints_eq (fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h))
    hy₀_e hy₂_e (hnot_p₀ y₀ hy₀_fr)
  have h12 : y₁ ≠ y₂ := ne_of_mem_edges_of_ne_center he (by decide) h1_arc.subEndPoints_eq
    h2_arc.subEndPoints_eq (fun h ↦ by
      have : (-1 : ℝ) = 0 := congrArg (Prod.fst ∘ Subtype.val) h; norm_num at this)
    hy₁_e hy₂_e (hnot_p₀ y₁ hy₁_fr)
  have hsub : ({y₀, y₁, y₂} : Set TopologicalTriod) ⊆ frontier U := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have hcard3 : ({y₀, y₁, y₂} : Set TopologicalTriod).encard = 3 := by
    rw [encard_insert_of_notMem (by simp [h01, h02]),
      encard_insert_of_notMem (by simp [h12]), encard_singleton]
    norm_num
  have h3le2 : (3 : ℕ∞) ≤ 2 := hcard3 ▸ (encard_le_encard hsub).trans hfr_le
  norm_num at h3le2

/-- Bottom linear arc `[0, 1] × {0}` of the planar parabolic loop graph. -/
def parabolicArcBottom : Set (ℝ × ℝ) := (fun t : ℝ ↦ (t, (0 : ℝ))) '' Icc 0 1

lemma parabolicArcBottom_def : parabolicArcBottom = (fun t : ℝ ↦ (t, (0 : ℝ))) '' Icc 0 1 := rfl

@[simp, grind =]
lemma mem_parabolicArcBottom_iff {p : ℝ × ℝ} :
    p ∈ parabolicArcBottom ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0 :=
  mem_triodArmRight_iff

/-- Top parabolic arc `{(t, t * (1 - t)) | t ∈ [0, 1]}` of the planar parabolic loop graph. -/
def parabolicArcTop : Set (ℝ × ℝ) := (fun t : ℝ ↦ (t, t * (1 - t))) '' Icc 0 1

lemma parabolicArcTop_def : parabolicArcTop = (fun t : ℝ ↦ (t, t * (1 - t))) '' Icc 0 1 := rfl

@[simp, grind =]
lemma mem_parabolicArcTop_iff {p : ℝ × ℝ} :
    p ∈ parabolicArcTop ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = p.1 * (1 - p.1) := by
  rcases p with ⟨x, y⟩
  simp only [parabolicArcTop, mem_image, mem_Icc, Prod.mk.injEq]
  exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htx, hty⟩ ↦ ⟨htx ▸ ht0, htx ▸ ht1, htx ▸ hty.symm⟩,
    fun ⟨hx0, hx1, hy⟩ ↦ ⟨x, ⟨hx0, hx1⟩, rfl, hy.symm⟩⟩

/-- The `2`-arc planar parabolic loop subset in `ℝ × ℝ`. -/
def parabolicLoopSet : Set (ℝ × ℝ) := parabolicArcBottom ∪ parabolicArcTop

lemma parabolicLoopSet_def : parabolicLoopSet = parabolicArcBottom ∪ parabolicArcTop := rfl

@[simp, grind =]
lemma mem_parabolicLoopSet_iff {p : ℝ × ℝ} :
    p ∈ parabolicLoopSet ↔ p ∈ parabolicArcBottom ∨ p ∈ parabolicArcTop := Iff.rfl

/-- The `2`-arc planar parabolic loop graph equipped with the subspace topology from `ℝ × ℝ`. -/
abbrev ParabolicLoopGraph : Type := parabolicLoopSet

/-- The left junction `(0, 0)` belongs to `parabolicLoopSet`. -/
lemma zero_mem_parabolicLoopSet : ((0 : ℝ), (0 : ℝ)) ∈ parabolicLoopSet :=
  Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The right junction `(1, 0)` belongs to `parabolicLoopSet`. -/
lemma one_mem_parabolicLoopSet : ((1 : ℝ), (0 : ℝ)) ∈ parabolicLoopSet :=
  Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- `ParabolicLoopGraph` is nontrivial. -/
instance instNontrivialParabolicLoopGraph : Nontrivial ParabolicLoopGraph :=
  ⟨⟨(0, 0), zero_mem_parabolicLoopSet⟩, ⟨(1, 0), one_mem_parabolicLoopSet⟩,
    fun h ↦ zero_ne_one (congrArg (Prod.fst ∘ Subtype.val) h)⟩

/-- Theorem alias for nontriviality of `ParabolicLoopGraph`. -/
theorem nontrivial_parabolicLoopGraph : Nontrivial ParabolicLoopGraph := inferInstance

private lemma isArcBetween_parabolicArcBottom : IsArcBetween parabolicArcBottom (0, 0) (1, 0) :=
  isArcBetween_planar_curve (by fun_prop) fun _ _ _ _ h ↦ congrArg Prod.fst h

private lemma isArcBetween_parabolicArcTop : IsArcBetween parabolicArcTop (0, 0) (1, 0) := by
  simpa [parabolicArcTop] using isArcBetween_planar_curve (φ := fun t : ℝ ↦ (t, t * (1 - t)))
    (by fun_prop) fun _ _ _ _ h ↦ congrArg Prod.fst h

/-- `ParabolicLoopGraph` is a topological graph. -/
theorem isTopologicalGraph_parabolicLoopGraph : IsTopologicalGraph ParabolicLoopGraph := by
  have hcomp : CompactSpace ParabolicLoopGraph :=
    isCompact_iff_compactSpace.mp
      ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))
  have hB_conn : IsConnected parabolicArcBottom :=
    (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hT_conn : IsConnected parabolicArcTop :=
    (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hconn : ConnectedSpace ParabolicLoopGraph :=
    isConnected_iff_connectedSpace.mp
      (hB_conn.union ⟨(0, 0), ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩⟩ hT_conn)
  have h0_arc : IsArcBetween (Subtype.val ⁻¹' parabolicArcBottom : Set ParabolicLoopGraph)
      ⟨(0, 0), zero_mem_parabolicLoopSet⟩ ⟨(1, 0), one_mem_parabolicLoopSet⟩ :=
    isArcBetween_subspace_lift subset_union_left isArcBetween_parabolicArcBottom
  have h1_arc : IsArcBetween (Subtype.val ⁻¹' parabolicArcTop : Set ParabolicLoopGraph)
      ⟨(0, 0), zero_mem_parabolicLoopSet⟩ ⟨(1, 0), one_mem_parabolicLoopSet⟩ :=
    isArcBetween_subspace_lift subset_union_right isArcBetween_parabolicArcTop
  refine isTopologicalGraph_iff.mpr ⟨hcomp, hconn, inferInstance, 2,
    ![Subtype.val ⁻¹' parabolicArcBottom, Subtype.val ⁻¹' parabolicArcTop],
    isGraphDecomposition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · ext p
    simp only [mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, mem_preimage, mem_univ, iff_true]
    exact p.property
  · intro i
    fin_cases i
    · exact h0_arc.isArcSubset
    · exact h1_arc.isArcSubset
  · have h_bt : ∀ p : ParabolicLoopGraph,
        p.val ∈ parabolicArcBottom → p.val ∈ parabolicArcTop →
          p = ⟨(0, 0), zero_mem_parabolicLoopSet⟩ ∨ p = ⟨(1, 0), one_mem_parabolicLoopSet⟩ := by
      rintro p hB hT
      have hmul : p.val.1 * (1 - p.val.1) = 0 :=
        (mem_parabolicArcTop_iff.mp hT).2.2.symm.trans (mem_parabolicArcBottom_iff.mp hB).2.2
      rcases mul_eq_zero.mp hmul with hx0 | hx1
      · exact Or.inl (Subtype.ext <| Prod.ext hx0 (mem_parabolicArcBottom_iff.mp hB).2.2)
      · exact Or.inr (Subtype.ext <| Prod.ext (by linarith) (mem_parabolicArcBottom_iff.mp hB).2.2)
    intro i j hij p hp
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hp ⊢
      rw [h0_arc.subEndPoints_eq, h1_arc.subEndPoints_eq]
      exact ⟨h_bt p hp.1 hp.2, h_bt p hp.1 hp.2⟩
    · dsimp at hp ⊢
      rw [h1_arc.subEndPoints_eq, h0_arc.subEndPoints_eq]
      exact ⟨h_bt p hp.2 hp.1, h_bt p hp.2 hp.1⟩
    · exact absurd rfl hij

/-- `ParabolicLoopGraph` is not a topological tree, as two distinct arcs join `(0, 0)` and `(1, 0)`.
-/
theorem not_isTopologicalTree_parabolicLoopGraph : ¬ IsTopologicalTree ParabolicLoopGraph := by
  intro htree
  have h0_arc : IsArcBetween (Subtype.val ⁻¹' parabolicArcBottom : Set ParabolicLoopGraph)
      ⟨(0, 0), zero_mem_parabolicLoopSet⟩ ⟨(1, 0), one_mem_parabolicLoopSet⟩ :=
    isArcBetween_subspace_lift subset_union_left isArcBetween_parabolicArcBottom
  have h1_arc : IsArcBetween (Subtype.val ⁻¹' parabolicArcTop : Set ParabolicLoopGraph)
      ⟨(0, 0), zero_mem_parabolicLoopSet⟩ ⟨(1, 0), one_mem_parabolicLoopSet⟩ :=
    isArcBetween_subspace_lift subset_union_right isArcBetween_parabolicArcTop
  have heq := htree.eq_of_isArcBetween h0_arc h1_arc
  let q : ParabolicLoopGraph :=
    ⟨(1 / 2, 0), Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hq0 : q ∈ (Subtype.val ⁻¹' parabolicArcBottom : Set ParabolicLoopGraph) :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hq1 : q ∈ (Subtype.val ⁻¹' parabolicArcTop : Set ParabolicLoopGraph) := heq ▸ hq0
  have hsnd := (mem_parabolicArcTop_iff.mp hq1).2.2
  dsimp [q] at hsnd
  norm_num at hsnd

/-- `Nontrivial` positive witness for `branchPoints`. -/
theorem exists_nontrivial_mem_branchPoints :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (x : X), x ∈ branchPoints X :=
  ⟨TopologicalTriod, inferInstance, inferInstance,
    ⟨(0, 0), zero_mem_topologicalTriodSet⟩, zero_mem_branchPoints_topologicalTriod⟩

/-- `Nontrivial` witness separating `IsTopologicalTree` from `IsTopologicalArc`. -/
theorem exists_isTopologicalTree_not_isTopologicalArc :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      IsTopologicalTree X ∧ ¬ IsTopologicalArc X :=
  ⟨TopologicalTriod, inferInstance, inferInstance,
    isTopologicalTree_topologicalTriod, not_isTopologicalArc_topologicalTriod⟩

/-- `Nontrivial` witness separating `IsTopologicalGraph` from `IsTopologicalTree`. -/
theorem exists_isTopologicalGraph_not_isTopologicalTree :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      IsTopologicalGraph X ∧ ¬ IsTopologicalTree X :=
  ⟨ParabolicLoopGraph, inferInstance, inferInstance,
    isTopologicalGraph_parabolicLoopGraph, not_isTopologicalTree_parabolicLoopGraph⟩

end PlanarModels

end TopologicalSpace
