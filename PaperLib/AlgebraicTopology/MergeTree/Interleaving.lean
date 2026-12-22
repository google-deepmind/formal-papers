module

public import PaperLib.AlgebraicTopology.MergeTree.Basic

/-!
# Merge Tree Interleavings, Interleaving Distance, Metric Space `MT`, and `δ`-Good Maps

This module develops `ε`-interleavings between finite cellular merge trees, their algebraic
calculus (`symm`, `trans`, `weaken`, shift-flow commutation, and correspondence with `Iso` at
`ε = 0`), finite upper bounds, the interleaving distance `interleavingDist`, compactness attainment
of optimal interleavings (`exists_isInterleaving_of_interleavingDist`), the `MetricSpace`
structure on isomorphism classes `MT`, concrete distance witnesses, and `δ`-good maps in the
sense of Touli–Wang (2022).

## Main declarations

- `AlgebraicTopology.MergeTree.continuous_iShift_const`,
  `AlgebraicTopology.MergeTree.IsInterleaving`,
  `AlgebraicTopology.MergeTree.IsInterleaving.monotone_fwd`,
  `AlgebraicTopology.MergeTree.IsInterleaving.monotone_bwd`,
  `AlgebraicTopology.MergeTree.IsInterleaving.comm_iShift_fwd`,
  `AlgebraicTopology.MergeTree.IsInterleaving.comm_iShift_bwd`,
  `AlgebraicTopology.MergeTree.IsInterleaving.symm`,
  `AlgebraicTopology.MergeTree.IsInterleaving.trans`,
  `AlgebraicTopology.MergeTree.IsInterleaving.weaken`,
  `AlgebraicTopology.MergeTree.Iso.isInterleaving`,
  `AlgebraicTopology.MergeTree.IsInterleaving.toIso`,
  `AlgebraicTopology.MergeTree.exists_isInterleaving_upper_bound`
- `AlgebraicTopology.MergeTree.interleavingDist`,
  `AlgebraicTopology.MergeTree.interleavingDist_nonneg`,
  `AlgebraicTopology.MergeTree.interleavingDist_le`,
  `AlgebraicTopology.MergeTree.interleavingDist_self`,
  `AlgebraicTopology.MergeTree.interleavingDist_symm`,
  `AlgebraicTopology.MergeTree.interleavingDist_triangle`,
  `AlgebraicTopology.MergeTree.exists_isInterleaving_of_lt`,
  `AlgebraicTopology.MergeTree.exists_isInterleaving_of_interleavingDist`,
  `AlgebraicTopology.MergeTree.exists_isInterleaving_of_le`,
  `AlgebraicTopology.MergeTree.interleavingDist_eq_zero_iff_nonempty_iso`,
  `AlgebraicTopology.MergeTree.Iso.interleavingDist_eq_left`,
  `AlgebraicTopology.MergeTree.Iso.interleavingDist_eq_right`
- `AlgebraicTopology.MT.dist`, `AlgebraicTopology.instMetricSpaceMT`,
  `AlgebraicTopology.toMT_dist_eq`, `AlgebraicTopology.MergeTree.shiftHeight`,
  `AlgebraicTopology.MergeTree.shiftHeightHomeomorph`,
  `AlgebraicTopology.MergeTree.interleavingDist_shiftHeight_eq`,
  `AlgebraicTopology.MergeTree.interleavingDist_shiftHeight_left`,
  `AlgebraicTopology.starThreeLeafTree_shiftHeight_dist`,
  `AlgebraicTopology.trivialOneLeafTree_toMT_ne_starThreeLeafTree`,
  `AlgebraicTopology.dist_pos_trivialOneLeafTree_starThreeLeafTree`
- `AlgebraicTopology.MergeTree.IsGoodMap`,
  `AlgebraicTopology.MergeTree.IsInterleaving.isGoodMap_fwd`

## References

* David Beers, Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  arXiv:2509.02755 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology

open Filter Function Set
open scoped Topology unitInterval

namespace MergeTree

/-! ### 1. `ε`-Interleavings and Algebraic Calculus -/

/-- Continuity of the fixed-time shift map `T.iShift t ht : T → T`. -/
@[continuity, fun_prop] theorem continuous_iShift_const {V : Type*} [Fintype V]
    (T : MergeTree V) (t : ℝ) (ht : 0 ≤ t) :
    Continuous (T.iShift t ht) :=
  T.continuous_iShift.comp
    ((continuous_const (y := (⟨t, ht⟩ : {r : ℝ // 0 ≤ r}))).prodMk continuous_id)

section IsInterleavingDefs

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]

/-- An `ε`-interleaving between two merge trees `T₁` and `T₂`: a pair of continuous maps
`α : C(T₁, T₂)` and `β : C(T₂, T₁)` shifting height by `ε ≥ 0` whose compositions equal the
`2ε`-ancestor shift flows `iShift (2 * ε)`. -/
structure IsInterleaving (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) (ε : ℝ)
    (α : C(T₁, T₂)) (β : C(T₂, T₁)) : Prop where
  /-- Nonnegativity of the interleaving parameter `ε`. -/
  nonneg : 0 ≤ ε
  /-- Forward height-shift law `T₂ (α x) = T₁ x + ε`. -/
  map_toFun_fwd : ∀ x : T₁, T₂ (α x) = T₁ x + ε
  /-- Backward height-shift law `T₁ (β x') = T₂ x' + ε`. -/
  map_toFun_bwd : ∀ x' : T₂, T₁ (β x') = T₂ x' + ε
  /-- Forward-then-backward shift law `β (α x) = iShift (2 * ε) _ x`. -/
  bwd_fwd : ∀ x : T₁, β (α x) = T₁.iShift (2 * ε) (mul_nonneg zero_le_two nonneg) x
  /-- Backward-then-forward shift law `α (β x') = iShift (2 * ε) _ x'`. -/
  fwd_bwd : ∀ x' : T₂, α (β x') = T₂.iShift (2 * ε) (mul_nonneg zero_le_two nonneg) x'

lemma isInterleaving_iff {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {ε : ℝ}
    {α : C(T₁, T₂)} {β : C(T₂, T₁)} :
    T₁.IsInterleaving T₂ ε α β ↔
      0 ≤ ε ∧
      (∀ x : T₁, T₂ (α x) = T₁ x + ε) ∧
      (∀ x' : T₂, T₁ (β x') = T₂ x' + ε) ∧
      (∀ x : T₁, ∃ h : 0 ≤ 2 * ε, β (α x) = T₁.iShift (2 * ε) h x) ∧
      (∀ x' : T₂, ∃ h : 0 ≤ 2 * ε, α (β x') = T₂.iShift (2 * ε) h x') :=
  ⟨fun h ↦ ⟨h.nonneg, h.map_toFun_fwd, h.map_toFun_bwd,
      fun x ↦ ⟨_, h.bwd_fwd x⟩, fun x' ↦ ⟨_, h.fwd_bwd x'⟩⟩,
    fun ⟨h0, hf, hb, hbf, hfb⟩ ↦
      ⟨h0, hf, hb, fun x ↦ (hbf x).2, fun x' ↦ (hfb x').2⟩⟩

namespace IsInterleaving

variable {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {T₃ : MergeTree V₃}
  {ε ε₁ ε₂ : ℝ} {α : C(T₁, T₂)} {β : C(T₂, T₁)}

/-- Symmetry of `IsInterleaving`: swapping `α` and `β` gives an `ε`-interleaving from `T₂` to
`T₁`. -/
theorem symm (h : T₁.IsInterleaving T₂ ε α β) : T₂.IsInterleaving T₁ ε β α :=
  ⟨h.nonneg, h.map_toFun_bwd, h.map_toFun_fwd, h.fwd_bwd, h.bwd_fwd⟩

/-- The forward map `α` of an interleaving preserves the ancestor partial order `≤`. -/
theorem monotone_fwd (h : T₁.IsInterleaving T₂ ε α β) : Monotone α := by
  intro x y hxy
  rw [T₁.le_iff] at hxy
  rcases hxy with rfl | ⟨γ, hγ⟩
  · exact le_rfl
  · refine (T₂.le_iff _ _).mpr (Or.inr ⟨γ.map α.continuous, fun s t hst ↦ ?_⟩)
    simp only [Path.map_coe, Function.comp_apply, h.map_toFun_fwd]
    linarith [hγ hst]

/-- The backward map `β` of an interleaving preserves the ancestor partial order `≤`. -/
theorem monotone_bwd (h : T₁.IsInterleaving T₂ ε α β) : Monotone β :=
  h.symm.monotone_fwd

/-- The forward map `α` of an interleaving commutes with the shift flow `iShift`. -/
theorem comm_iShift_fwd (h : T₁.IsInterleaving T₂ ε α β) (t : ℝ) (ht : 0 ≤ t) (x : T₁) :
    α (T₁.iShift t ht x) = T₂.iShift t ht (α x) :=
  (T₂.iShift_eq_of_le ht (h.monotone_fwd (T₁.le_iShift t ht x))
    (by rw [h.map_toFun_fwd, T₁.toFun_iShift, h.map_toFun_fwd]; ring)).symm

/-- The backward map `β` of an interleaving commutes with the shift flow `iShift`. -/
theorem comm_iShift_bwd (h : T₁.IsInterleaving T₂ ε α β) (t : ℝ) (ht : 0 ≤ t) (x' : T₂) :
    β (T₂.iShift t ht x') = T₁.iShift t ht (β x') :=
  h.symm.comm_iShift_fwd t ht x'

private lemma iShift_eq_of_eq {V : Type*} [Fintype V] (T : MergeTree V)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s = t) (x : T) :
    T.iShift s hs x = T.iShift t ht x := by
  subst hst; rfl

/-- Transitivity of `IsInterleaving`: composing an `ε₁`-interleaving from `T₁` to `T₂` with an
`ε₂`-interleaving from `T₂` to `T₃` yields an `(ε₁ + ε₂)`-interleaving from `T₁` to `T₃`. -/
theorem trans {α₁ : C(T₁, T₂)} {β₁ : C(T₂, T₁)} {α₂ : C(T₂, T₃)} {β₂ : C(T₃, T₂)}
    (h₁ : T₁.IsInterleaving T₂ ε₁ α₁ β₁) (h₂ : T₂.IsInterleaving T₃ ε₂ α₂ β₂) :
    T₁.IsInterleaving T₃ (ε₁ + ε₂) (α₂.comp α₁) (β₁.comp β₂) where
  nonneg := add_nonneg h₁.nonneg h₂.nonneg
  map_toFun_fwd x := by
    simp only [ContinuousMap.comp_apply, h₂.map_toFun_fwd, h₁.map_toFun_fwd, add_assoc]
  map_toFun_bwd x' := by
    simp only [ContinuousMap.comp_apply, h₁.map_toFun_bwd, h₂.map_toFun_bwd, add_assoc, add_comm]
  bwd_fwd x := by
    simp only [ContinuousMap.comp_apply]
    rw [h₂.bwd_fwd, h₁.comm_iShift_bwd, h₁.bwd_fwd, ← T₁.iShift_add]
    exact iShift_eq_of_eq T₁ _ _ (by ring) x
  fwd_bwd x' := by
    simp only [ContinuousMap.comp_apply]
    rw [h₁.fwd_bwd, h₂.comm_iShift_fwd, h₂.fwd_bwd, ← T₃.iShift_add]
    exact iShift_eq_of_eq T₃ _ _ (by ring) x'

/-- Weakening an `ε`-interleaving `(α, β)` to an `ε'`-interleaving (`ε ≤ ε'`) by composing both
maps with `iShift (ε' - ε)`. -/
theorem weaken {ε' : ℝ} (h : T₁.IsInterleaving T₂ ε α β) (hε : ε ≤ ε') :
    T₁.IsInterleaving T₂ ε'
      ⟨fun x ↦ T₂.iShift (ε' - ε) (sub_nonneg.mpr hε) (α x),
        (continuous_iShift_const T₂ (ε' - ε) (sub_nonneg.mpr hε)).comp α.continuous⟩
      ⟨fun x' ↦ T₁.iShift (ε' - ε) (sub_nonneg.mpr hε) (β x'),
        (continuous_iShift_const T₁ (ε' - ε) (sub_nonneg.mpr hε)).comp β.continuous⟩ where
  nonneg := h.nonneg.trans hε
  map_toFun_fwd x := by
    simp only [ContinuousMap.coe_mk, T₂.toFun_iShift, h.map_toFun_fwd]; ring
  map_toFun_bwd x' := by
    simp only [ContinuousMap.coe_mk, T₁.toFun_iShift, h.map_toFun_bwd]; ring
  bwd_fwd x := by
    simp only [ContinuousMap.coe_mk]
    rw [h.comm_iShift_bwd, h.bwd_fwd, ← T₁.iShift_add, ← T₁.iShift_add]
    exact iShift_eq_of_eq T₁ _ _ (by ring) x
  fwd_bwd x' := by
    simp only [ContinuousMap.coe_mk]
    rw [h.comm_iShift_fwd, h.fwd_bwd, ← T₂.iShift_add, ← T₂.iShift_add]
    exact iShift_eq_of_eq T₂ _ _ (by ring) x'

/-- Any `0`-interleaving `(α, β)` between `T₁` and `T₂` defines a merge tree isomorphism
`T₁.Iso T₂`. -/
def toIso (h : T₁.IsInterleaving T₂ 0 α β) : T₁.Iso T₂ where
  toHomeomorph :=
    { toFun := α
      invFun := β
      left_inv := fun x ↦ by
        have hx := h.bwd_fwd x
        rw [iShift_eq_of_eq T₁ _ le_rfl (mul_zero 2) x, T₁.iShift_zero] at hx
        exact hx
      right_inv := fun x' ↦ by
        have hx' := h.fwd_bwd x'
        rw [iShift_eq_of_eq T₂ _ le_rfl (mul_zero 2) x', T₂.iShift_zero] at hx'
        exact hx'
      continuous_toFun := α.continuous
      continuous_invFun := β.continuous }
  map_toFun x := by simpa using h.map_toFun_fwd x

@[simp, grind =] lemma toIso_apply (h : T₁.IsInterleaving T₂ 0 α β) (x : T₁) :
    h.toIso.toHomeomorph x = α x := rfl

@[simp, grind =] lemma toIso_symm_apply (h : T₁.IsInterleaving T₂ 0 α β) (x' : T₂) :
    h.toIso.toHomeomorph.symm x' = β x' := rfl

end IsInterleaving

/-- Any merge tree isomorphism `φ : T₁.Iso T₂` defines a `0`-interleaving between `T₁` and `T₂`. -/
theorem Iso.isInterleaving {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} (φ : T₁.Iso T₂) :
    T₁.IsInterleaving T₂ 0 φ.toHomeomorph.toContinuousMap
      φ.symm.toHomeomorph.toContinuousMap where
  nonneg := le_rfl
  map_toFun_fwd x := by
    change T₂ (φ.toHomeomorph x) = T₁ x + 0
    rw [φ.map_toFun, add_zero]
  map_toFun_bwd x' := by
    change T₁ (φ.symm.toHomeomorph x') = T₂ x' + 0
    rw [φ.symm.map_toFun, add_zero]
  bwd_fwd x := by
    change φ.symm.toHomeomorph (φ.toHomeomorph x) =
      T₁.iShift (2 * 0) (mul_nonneg zero_le_two le_rfl) x
    rw [Iso.symm_toHomeomorph, Homeomorph.symm_apply_apply]
    exact (T₁.iShift_eq_of_le (mul_nonneg zero_le_two le_rfl) le_rfl (by simp)).symm
  fwd_bwd x' := by
    change φ.toHomeomorph (φ.symm.toHomeomorph x') =
      T₂.iShift (2 * 0) (mul_nonneg zero_le_two le_rfl) x'
    rw [Iso.symm_toHomeomorph, Homeomorph.apply_symm_apply]
    exact (T₂.iShift_eq_of_le (mul_nonneg zero_le_two le_rfl) le_rfl (by simp)).symm

private lemma exists_min_toFun {V : Type*} [Fintype V] (T : MergeTree V) :
    ∃ l₀ ∈ T.leaves, ∀ x : T, T l₀ ≤ T x := by
  have hne : T.leaves.Nonempty := Finset.card_pos.mp T.one_le_leaves_card
  obtain ⟨l₀, hl₀, hmin⟩ := T.leaves.exists_min_image T hne
  refine ⟨l₀, hl₀, fun x ↦ ?_⟩
  obtain ⟨l, hl, hlx⟩ := T.exists_leaf_le x
  exact (hmin l hl).trans (T.monotone_toFun hlx)

private lemma le_root_or_root_le {V : Type*} [Fintype V] (T : MergeTree V) (x : T) :
    x ≤ MergeTreeSpace.toTree T.root ∨ MergeTreeSpace.toTree T.root ≤ x := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨s, rfl⟩
  · exact Or.inl ((T.toTree_le_toTree_iff a T.root).mpr (Metric.right_mem_metricSegment a T.root))
  · exact Or.inr (by rw [MergeTreeSpace.toTree_root]; exact
      (T.toRay_le_toRay_iff _ s).mpr s.property.1)

/-- Any two merge trees `T₁` and `T₂` admit a finite-parameter interleaving. -/
theorem exists_isInterleaving_upper_bound (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    ∃ (ε : ℝ) (α : C(T₁, T₂)) (β : C(T₂, T₁)), T₁.IsInterleaving T₂ ε α β := by
  obtain ⟨l₁, -, hl₁⟩ := exists_min_toFun T₁
  obtain ⟨l₂, -, hl₂⟩ := exists_min_toFun T₂
  let r₁ : T₁ := MergeTreeSpace.toTree T₁.root
  let r₂ : T₂ := MergeTreeSpace.toTree T₂.root
  let A : ℝ := max (T₁ r₁) (T₂ r₂)
  let B : ℝ := min (T₁ l₁) (T₂ l₂)
  let ε : ℝ := A - B + 1
  have hBA : B ≤ A := (min_le_left _ _).trans ((hl₁ r₁).trans (le_max_left _ _))
  have hε_nonneg : 0 ≤ ε := by dsimp only [ε]; linarith
  have hf_nonneg : ∀ x : T₁, 0 ≤ T₁ x + ε - T₂ r₂ := fun x ↦ by
    have hx := hl₁ x
    have hB : B ≤ T₁ l₁ := min_le_left _ _
    have hA : T₂ r₂ ≤ A := le_max_right _ _
    dsimp only [ε]; linarith
  have hb_nonneg : ∀ x' : T₂, 0 ≤ T₂ x' + ε - T₁ r₁ := fun x' ↦ by
    have hx' := hl₂ x'
    have hB : B ≤ T₂ l₂ := min_le_right _ _
    have hA : T₁ r₁ ≤ A := le_max_left _ _
    dsimp only [ε]; linarith
  let α : C(T₁, T₂) :=
    ⟨fun x ↦ T₂.iShift (T₁ x + ε - T₂ r₂) (hf_nonneg x) r₂,
      T₂.continuous_iShift.comp
        (((T₁.continuous.add continuous_const).sub continuous_const).subtype_mk hf_nonneg |>.prodMk
          continuous_const)⟩
  let β : C(T₂, T₁) :=
    ⟨fun x' ↦ T₁.iShift (T₂ x' + ε - T₁ r₁) (hb_nonneg x') r₁,
      T₁.continuous_iShift.comp
        (((T₂.continuous.add continuous_const).sub continuous_const).subtype_mk hb_nonneg |>.prodMk
          continuous_const)⟩
  refine ⟨ε, α, β, ⟨hε_nonneg, fun x ↦ ?_, fun x' ↦ ?_, fun x ↦ ?_, fun x' ↦ ?_⟩⟩
  · change T₂ (T₂.iShift (T₁ x + ε - T₂ r₂) (hf_nonneg x) r₂) = T₁ x + ε
    rw [T₂.toFun_iShift]; ring
  · change T₁ (T₁.iShift (T₂ x' + ε - T₁ r₁) (hb_nonneg x') r₁) = T₂ x' + ε
    rw [T₁.toFun_iShift]; ring
  · have hαx : T₂ (α x) = T₁ x + ε := by
      change T₂ (T₂.iShift (T₁ x + ε - T₂ r₂) (hf_nonneg x) r₂) = T₁ x + ε
      rw [T₂.toFun_iShift]; ring
    change T₁.iShift (T₂ (α x) + ε - T₁ r₁) (hb_nonneg (α x)) r₁ =
      T₁.iShift (2 * ε) (mul_nonneg zero_le_two hε_nonneg) x
    rcases le_root_or_root_le T₁ x with hx | hx
    · exact (T₁.iShift_eq_of_le (mul_nonneg zero_le_two hε_nonneg)
        (hx.trans (T₁.le_iShift _ _ r₁))
        (by rw [T₁.toFun_iShift, hαx]; ring)).symm
    · exact T₁.iShift_eq_of_le (hb_nonneg (α x))
        (hx.trans (T₁.le_iShift _ _ x))
        (by rw [T₁.toFun_iShift, hαx]; ring)
  · have hβx' : T₁ (β x') = T₂ x' + ε := by
      change T₁ (T₁.iShift (T₂ x' + ε - T₁ r₁) (hb_nonneg x') r₁) = T₂ x' + ε
      rw [T₁.toFun_iShift]; ring
    change T₂.iShift (T₁ (β x') + ε - T₂ r₂) (hf_nonneg (β x')) r₂ =
      T₂.iShift (2 * ε) (mul_nonneg zero_le_two hε_nonneg) x'
    rcases le_root_or_root_le T₂ x' with hx' | hx'
    · exact (T₂.iShift_eq_of_le (mul_nonneg zero_le_two hε_nonneg)
        (hx'.trans (T₂.le_iShift _ _ r₂))
        (by rw [T₂.toFun_iShift, hβx']; ring)).symm
    · exact T₂.iShift_eq_of_le (hf_nonneg (β x'))
        (hx'.trans (T₂.le_iShift _ _ x'))
        (by rw [T₂.toFun_iShift, hβx']; ring)

end IsInterleavingDefs

/-! ### 2. Interleaving Distance and Compactness Attainment -/

section InterleavingDistance

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]

/-- The interleaving distance `d_I(T₁, T₂)` between two merge trees `T₁` and `T₂`, defined as the
infimum of `ε ≥ 0` admitting an `ε`-interleaving. -/
noncomputable def interleavingDist (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∃ α β, T₁.IsInterleaving T₂ ε α β}

lemma interleavingDist_def (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    T₁.interleavingDist T₂ = sInf {ε : ℝ | 0 ≤ ε ∧ ∃ α β, T₁.IsInterleaving T₂ ε α β} := rfl

private lemma interleavingSet_nonempty (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    {ε : ℝ | 0 ≤ ε ∧ ∃ α β, T₁.IsInterleaving T₂ ε α β}.Nonempty :=
  let ⟨ε, α, β, h⟩ := exists_isInterleaving_upper_bound T₁ T₂
  ⟨ε, h.nonneg, α, β, h⟩

private lemma interleavingSet_bddBelow (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    BddBelow {ε : ℝ | 0 ≤ ε ∧ ∃ α β, T₁.IsInterleaving T₂ ε α β} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- Nonnegativity of `interleavingDist`. -/
theorem interleavingDist_nonneg (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    0 ≤ T₁.interleavingDist T₂ := by
  rw [interleavingDist_def]
  exact le_csInf (interleavingSet_nonempty T₁ T₂) fun _ h ↦ h.1

/-- Any `ε`-interleaving between `T₁` and `T₂` bounds `T₁.interleavingDist T₂ ≤ ε`. -/
theorem interleavingDist_le {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {ε : ℝ}
    {α : C(T₁, T₂)} {β : C(T₂, T₁)} (h : T₁.IsInterleaving T₂ ε α β) :
    T₁.interleavingDist T₂ ≤ ε := by
  rw [interleavingDist_def]
  exact csInf_le (interleavingSet_bddBelow T₁ T₂) ⟨h.nonneg, α, β, h⟩

@[simp, grind =] theorem interleavingDist_self (T : MergeTree V₁) :
    T.interleavingDist T = 0 :=
  le_antisymm (interleavingDist_le (Iso.refl T).isInterleaving) (interleavingDist_nonneg T T)

/-- Symmetry of `interleavingDist`: `T₁.interleavingDist T₂ = T₂.interleavingDist T₁`. -/
theorem interleavingDist_symm (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    T₁.interleavingDist T₂ = T₂.interleavingDist T₁ := by
  have heq : {ε : ℝ | 0 ≤ ε ∧ ∃ α β, T₁.IsInterleaving T₂ ε α β} =
      {ε : ℝ | 0 ≤ ε ∧ ∃ α β, T₂.IsInterleaving T₁ ε α β} := by
    ext ε; exact ⟨fun ⟨h0, α, β, h⟩ ↦ ⟨h0, β, α, h.symm⟩,
      fun ⟨h0, α, β, h⟩ ↦ ⟨h0, β, α, h.symm⟩⟩
  rw [interleavingDist_def, interleavingDist_def, heq]

/-- Triangle inequality for `interleavingDist`. -/
theorem interleavingDist_triangle (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) (T₃ : MergeTree V₃) :
    T₁.interleavingDist T₃ ≤ T₁.interleavingDist T₂ + T₂.interleavingDist T₃ := by
  have h1 : ∀ ε₂ ∈ {ε : ℝ | 0 ≤ ε ∧ ∃ α β, T₂.IsInterleaving T₃ ε α β},
      T₁.interleavingDist T₃ - ε₂ ≤ T₁.interleavingDist T₂ := fun ε₂ ⟨_, α₂, β₂, h₂⟩ ↦ by
    rw [interleavingDist_def]
    refine le_csInf (interleavingSet_nonempty T₁ T₂) fun ε₁ ⟨_, α₁, β₁, h₁⟩ ↦ ?_
    exact sub_le_iff_le_add.mpr (interleavingDist_le (h₁.trans h₂))
  have h2 : T₁.interleavingDist T₃ - T₁.interleavingDist T₂ ≤ T₂.interleavingDist T₃ := by
    rw [interleavingDist_def]
    exact le_csInf (interleavingSet_nonempty T₂ T₃) fun ε₂ hε₂ ↦ sub_le_comm.mp (h1 ε₂ hε₂)
  linarith

/-- Any `ε > T₁.interleavingDist T₂` admits an `ε`-interleaving between `T₁` and `T₂`. -/
theorem exists_isInterleaving_of_lt {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {ε : ℝ}
    (hε : T₁.interleavingDist T₂ < ε) :
    ∃ (α : C(T₁, T₂)) (β : C(T₂, T₁)), T₁.IsInterleaving T₂ ε α β := by
  rw [interleavingDist_def] at hε
  obtain ⟨ε', ⟨_, α, β, h⟩, hlt⟩ := exists_lt_of_csInf_lt (interleavingSet_nonempty T₁ T₂) hε
  exact ⟨_, _, h.weaken hlt.le⟩

private lemma eventually_limit_le_seq
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) {ε : ℝ} {ε' : ℕ → ℝ}
    (hε' : Tendsto ε' atTop (𝓝 ε)) (hε'_ge : ∀ k, ε ≤ ε' k)
    {f : ℕ → C(T₁, T₂)} (hf_toFun : ∀ k x, T₂ (f k x) = T₁ x + ε' k)
    (fL : T₁.leaves → T₂)
    (hf_tend : ∀ l : T₁.leaves, Tendsto (fun k ↦ f k l.val) atTop (𝓝 (fL l))) :
    ∀ᶠ k in atTop, ∀ l : T₁.leaves, fL l ≤ f k l.val := by
  classical
  refine Filter.eventually_all.mpr fun l ↦ ?_
  have hT₂_fL : T₂ (fL l) = T₁ l.val + ε := tendsto_nhds_unique
    (T₂.continuous.continuousAt.tendsto.comp (hf_tend l))
    ((tendsto_const_nhds.add hε').congr fun k ↦ (hf_toFun k l.val).symm)
  obtain ⟨U, hU, hU_le⟩ := T₂.exists_nhds_le_of_toFun_le (fL l)
  filter_upwards [hf_tend l hU] with k hkU
  refine hU_le _ hkU ?_
  rw [hT₂_fL, hf_toFun k l.val]
  exact add_le_add_right (hε'_ge k) (T₁ l.val)

private lemma exists_limitMap_of_interleaving_seq
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) {ε : ℝ} {ε'' : ℕ → ℝ}
    (hε'' : Tendsto ε'' atTop (𝓝 ε)) (hε''_ge : ∀ k, ε ≤ ε'' k)
    {f : ℕ → C(T₁, T₂)} (hf_toFun : ∀ k x, T₂ (f k x) = T₁ x + ε'' k)
    (hf_comm : ∀ k (t : ℝ) (ht : 0 ≤ t) (x : T₁), f k (T₁.iShift t ht x) = T₂.iShift t ht (f k x))
    (fL : T₁.leaves → T₂)
    (hf_tend : ∀ l : T₁.leaves, Tendsto (fun k ↦ f k l.val) atTop (𝓝 (fL l)))
    (hf_le : ∀ k (l : T₁.leaves), fL l ≤ f k l.val) :
    ∃ α : C(T₁, T₂),
      (∀ x : T₁, T₂ (α x) = T₁ x + ε) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t) (x : T₁), α (T₁.iShift t ht x) = T₂.iShift t ht (α x)) ∧
      (∀ (k : ℕ) (x : T₁), f k x = T₂.iShift (ε'' k - ε) (sub_nonneg.mpr (hε''_ge k)) (α x)) := by
  classical
  let αFun : T₁ → T₂ := fun x ↦
    let l := (T₁.exists_leaf_le x).choose
    let hl := (T₁.exists_leaf_le x).choose_spec.1
    let hlx := (T₁.exists_leaf_le x).choose_spec.2
    T₂.iShift (T₁ x - T₁ l) (sub_nonneg.mpr (T₁.monotone_toFun hlx)) (fL ⟨l, hl⟩)
  have hα_lim : ∀ (x : T₁) (l : T₁.leaves) (hlx : l.val ≤ x),
      Tendsto (fun k ↦ f k x) atTop
        (𝓝 (T₂.iShift (T₁ x - T₁ l.val) (sub_nonneg.mpr (T₁.monotone_toFun hlx)) (fL l))) := by
    intro x l hlx
    have hx : x = T₁.iShift (T₁ x - T₁ l.val) (sub_nonneg.mpr (T₁.monotone_toFun hlx)) l.val :=
      (T₁.iShift_eq_of_le _ hlx (by ring)).symm
    refine ((continuous_iShift_const T₂ _ _).continuousAt.tendsto.comp
      (hf_tend l)).congr fun k ↦ ?_
    conv_rhs => rw [hx]
    exact (hf_comm k _ _ l.val).symm
  have hα_tend_x : ∀ x : T₁, Tendsto (fun k ↦ f k x) atTop (𝓝 (αFun x)) := fun x ↦
    hα_lim x ⟨(T₁.exists_leaf_le x).choose, (T₁.exists_leaf_le x).choose_spec.1⟩
      (T₁.exists_leaf_le x).choose_spec.2
  have hα_leaf_eq : ∀ (x : T₁) (l : T₁.leaves) (hlx : l.val ≤ x),
      αFun x = T₂.iShift (T₁ x - T₁ l.val) (sub_nonneg.mpr (T₁.monotone_toFun hlx)) (fL l) :=
    fun x l hlx ↦ tendsto_nhds_unique (hα_tend_x x) (hα_lim x l hlx)
  have hα_cont : Continuous αFun := by
    let F : T₁.leaves → Set T₁ := fun l ↦ {y : T₁ | l.val ≤ y}
    refine (locallyFinite_of_finite F).continuous
      (Set.eq_univ_iff_forall.mpr fun y ↦ let ⟨l, hl, hly⟩ := T₁.exists_leaf_le y
        Set.mem_iUnion.mpr ⟨⟨l, hl⟩, hly⟩)
      (fun l ↦ T₁.isClosed_le.preimage (continuous_const.prodMk continuous_id))
      (fun l ↦ ?_)
    let g : T₁ → T₂ := fun y ↦ T₂.iShift (max (T₁ y - T₁ l.val) 0) (le_max_right _ _) (fL l)
    have hg_cont : Continuous g := T₂.continuous_iShift.comp
      ((((T₁.continuous.sub continuous_const).max continuous_const).subtype_mk
        (fun _ ↦ le_max_right _ _)).prodMk continuous_const)
    refine hg_cont.continuousOn.congr fun y hy ↦ ?_
    rw [hα_leaf_eq y l hy]
    exact IsInterleaving.iShift_eq_of_eq T₂ _ _
      (max_eq_left (sub_nonneg.mpr (T₁.monotone_toFun hy))).symm (fL l)
  let α : C(T₁, T₂) := ⟨αFun, hα_cont⟩
  have hα_toFun : ∀ x : T₁, T₂ (α x) = T₁ x + ε := fun x ↦ tendsto_nhds_unique
    (T₂.continuous.continuousAt.tendsto.comp (hα_tend_x x))
    ((tendsto_const_nhds.add hε'').congr fun k ↦ (hf_toFun k x).symm)
  have hα_comm : ∀ (t : ℝ) (ht : 0 ≤ t) (x : T₁), α (T₁.iShift t ht x) = T₂.iShift t ht (α x) :=
    fun t ht x ↦ tendsto_nhds_unique
      ((hα_tend_x (T₁.iShift t ht x)).congr fun k ↦ hf_comm k t ht x)
      ((continuous_iShift_const T₂ t ht).continuousAt.tendsto.comp (hα_tend_x x))
  refine ⟨α, hα_toFun, hα_comm, fun k x ↦ ?_⟩
  let l : T₁.leaves := ⟨(T₁.exists_leaf_le x).choose, (T₁.exists_leaf_le x).choose_spec.1⟩
  have hlx : l.val ≤ x := (T₁.exists_leaf_le x).choose_spec.2
  have hx : x = T₁.iShift (T₁ x - T₁ l.val) (sub_nonneg.mpr (T₁.monotone_toFun hlx)) l.val :=
    (T₁.iShift_eq_of_le _ hlx (by ring)).symm
  have h2 : f k x =
      T₂.iShift (T₁ x - T₁ l.val) (sub_nonneg.mpr (T₁.monotone_toFun hlx)) (f k l.val) := by
    conv_lhs => rw [hx]
    exact hf_comm k _ _ l.val
  have hle : α x ≤ f k x := by
    change αFun x ≤ f k x
    rw [show αFun x = T₂.iShift (T₁ x - T₁ l.val) (sub_nonneg.mpr (T₁.monotone_toFun hlx)) (fL l)
      from rfl, h2]
    exact T₂.iShift_mono _ _ (hf_le k l)
  exact (T₂.iShift_eq_of_le (sub_nonneg.mpr (hε''_ge k)) hle
    (by rw [hf_toFun k x, hα_toFun]; ring)).symm

private lemma roundTrip_eq_of_seq_limit
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) {ε : ℝ} (hε : 0 ≤ ε) {ε'' : ℕ → ℝ}
    (hε'' : Tendsto ε'' atTop (𝓝 ε)) (hε''_ge : ∀ k, ε ≤ ε'' k)
    (hε''_nonneg : ∀ k, 0 ≤ ε'' k)
    {α : C(T₁, T₂)} {β : C(T₂, T₁)}
    {f : ℕ → C(T₁, T₂)} {g : ℕ → C(T₂, T₁)}
    (hf_shift : ∀ k x, f k x = T₂.iShift (ε'' k - ε) (sub_nonneg.mpr (hε''_ge k)) (α x))
    (hg_shift : ∀ k x', g k x' = T₁.iShift (ε'' k - ε) (sub_nonneg.mpr (hε''_ge k)) (β x'))
    (hβ_comm : ∀ (t : ℝ) (ht : 0 ≤ t) (x' : T₂), β (T₂.iShift t ht x') = T₁.iShift t ht (β x'))
    (hgf : ∀ k x, g k (f k x) = T₁.iShift (2 * ε'' k) (mul_nonneg zero_le_two (hε''_nonneg k)) x)
    (x : T₁) :
    β (α x) = T₁.iShift (2 * ε) (mul_nonneg zero_le_two hε) x := by
  have hstep : ∀ k : ℕ,
      T₁.iShift (2 * (ε'' k - ε)) (mul_nonneg zero_le_two (sub_nonneg.mpr (hε''_ge k)))
        (β (α x)) =
      T₁.iShift (2 * ε'' k) (mul_nonneg zero_le_two (hε''_nonneg k)) x := fun k ↦ by
    rw [← hgf k x, hg_shift, hf_shift, hβ_comm, ← T₁.iShift_add]
    exact IsInterleaving.iShift_eq_of_eq T₁ _ _ (by ring) (β (α x))
  have h0 : Tendsto (fun k ↦ 2 * (ε'' k - ε)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hε''.sub tendsto_const_nhds) :
      Tendsto (fun k ↦ 2 * (ε'' k - ε)) atTop (𝓝 (2 * (ε - ε))))
  have h0' : Tendsto (fun k ↦ (⟨2 * (ε'' k - ε),
      mul_nonneg zero_le_two (sub_nonneg.mpr (hε''_ge k))⟩ : {r : ℝ // 0 ≤ r}))
      atTop (𝓝 ⟨0, le_rfl⟩) := tendsto_subtype_rng.mpr h0
  have h2ε : Tendsto (fun k ↦ (⟨2 * ε'' k,
      mul_nonneg zero_le_two (hε''_nonneg k)⟩ : {r : ℝ // 0 ≤ r}))
      atTop (𝓝 ⟨2 * ε, mul_nonneg zero_le_two hε⟩) :=
    tendsto_subtype_rng.mpr (tendsto_const_nhds.mul hε'')
  have hL := T₁.continuous_iShift.continuousAt.tendsto.comp
    (h0'.prodMk_nhds (tendsto_const_nhds (x := β (α x))))
  have hR := T₁.continuous_iShift.continuousAt.tendsto.comp
    (h2ε.prodMk_nhds (tendsto_const_nhds (x := x)))
  have heq := tendsto_nhds_unique (hL.congr fun k ↦ hstep k) hR
  rwa [T₁.iShift_zero] at heq

/-- Compactness attainment of optimal interleavings: every pair of merge trees `T₁` and `T₂`
admits an interleaving realizing `ε = T₁.interleavingDist T₂`. -/
theorem exists_isInterleaving_of_interleavingDist (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    ∃ (α : C(T₁, T₂)) (β : C(T₂, T₁)),
      T₁.IsInterleaving T₂ (T₁.interleavingDist T₂) α β := by
  classical
  let ε : ℝ := T₁.interleavingDist T₂
  have hε_nonneg : 0 ≤ ε := interleavingDist_nonneg T₁ T₂
  let ε_seq : ℕ → ℝ := fun k ↦ ε + 1 / ((k : ℝ) + 1)
  have hε_seq_gt : ∀ k : ℕ, ε < ε_seq k := fun k ↦ lt_add_of_pos_right ε (by positivity)
  have hε_seq_le : ∀ k : ℕ, ε_seq k ≤ ε + 1 := fun k ↦ by
    dsimp only [ε_seq]
    have hk : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hε_seq_tend : Tendsto ε_seq atTop (𝓝 ε) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [ε_seq] using tendsto_const_nhds.add h0
  have hex_seq : ∀ k : ℕ,
      ∃ (α : C(T₁, T₂)) (β : C(T₂, T₁)), T₁.IsInterleaving T₂ (ε_seq k) α β :=
    fun k ↦ exists_isInterleaving_of_lt (hε_seq_gt k)
  choose α_seq β_seq h_seq using hex_seq
  have hL₁ : T₁.leaves.Nonempty := Finset.card_pos.mp T₁.one_le_leaves_card
  have hL₂ : T₂.leaves.Nonempty := Finset.card_pos.mp T₂.one_le_leaves_card
  let A : ℝ := max (T₁.leaves.sup' hL₁ T₁) (T₂.leaves.sup' hL₂ T₂)
  let E : ℝ := ε + 1
  let K : Set ((T₁.leaves → T₂) × (T₂.leaves → T₁)) :=
    (Set.univ.pi fun _ ↦ {x' : T₂ | T₂ x' ≤ A + E}) ×ˢ
      (Set.univ.pi fun _ ↦ {x : T₁ | T₁ x ≤ A + E})
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ T₂.isCompact_sublevel (A + E)).prod
      (isCompact_univ_pi fun _ ↦ T₁.isCompact_sublevel (A + E))
  let p : ℕ → (T₁.leaves → T₂) × (T₂.leaves → T₁) :=
    fun k ↦ (fun l ↦ α_seq k l.val, fun l' ↦ β_seq k l'.val)
  have hp_mem : ∀ k : ℕ, p k ∈ K := fun k ↦ ⟨fun l _ ↦ by
    change T₂ (α_seq k l.val) ≤ A + E
    rw [(h_seq k).map_toFun_fwd]
    exact add_le_add ((Finset.le_sup' T₁ l.property).trans (le_max_left _ _)) (hε_seq_le k),
    fun l' _ ↦ by
      change T₁ (β_seq k l'.val) ≤ A + E
      rw [(h_seq k).map_toFun_bwd]
      exact add_le_add ((Finset.le_sup' T₂ l'.property).trans (le_max_right _ _)) (hε_seq_le k)⟩
  obtain ⟨⟨αL, βL⟩, -, φ, hφ, hp_tend⟩ := hK.tendsto_subseq hp_mem
  let ε' : ℕ → ℝ := fun k ↦ ε_seq (φ k)
  let α' : ℕ → C(T₁, T₂) := fun k ↦ α_seq (φ k)
  let β' : ℕ → C(T₂, T₁) := fun k ↦ β_seq (φ k)
  have hε'_tend : Tendsto ε' atTop (𝓝 ε) := hε_seq_tend.comp hφ.tendsto_atTop
  have hfst_tend : Tendsto (fun k l ↦ α' k l.val) atTop (𝓝 αL) :=
    (continuous_fst.tendsto (αL, βL)).comp hp_tend
  have hsnd_tend : Tendsto (fun k l' ↦ β' k l'.val) atTop (𝓝 βL) :=
    (continuous_snd.tendsto (αL, βL)).comp hp_tend
  have hαL_le := eventually_limit_le_seq T₁ T₂ hε'_tend (fun k ↦ (hε_seq_gt (φ k)).le)
    (fun k ↦ (h_seq (φ k)).map_toFun_fwd) αL (tendsto_pi_nhds.mp hfst_tend)
  have hβL_le := eventually_limit_le_seq T₂ T₁ hε'_tend (fun k ↦ (hε_seq_gt (φ k)).le)
    (fun k ↦ (h_seq (φ k)).map_toFun_bwd) βL (tendsto_pi_nhds.mp hsnd_tend)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hαL_le.and hβL_le)
  let ε'' : ℕ → ℝ := fun k ↦ ε' (k + K₀)
  let α'' : ℕ → C(T₁, T₂) := fun k ↦ α' (k + K₀)
  let β'' : ℕ → C(T₂, T₁) := fun k ↦ β' (k + K₀)
  have h_seq'' : ∀ k : ℕ, T₁.IsInterleaving T₂ (ε'' k) (α'' k) (β'' k) :=
    fun k ↦ h_seq (φ (k + K₀))
  have hε''_tend : Tendsto ε'' atTop (𝓝 ε) := hε'_tend.comp (tendsto_add_atTop_nat K₀)
  have hε''_ge : ∀ k : ℕ, ε ≤ ε'' k := fun k ↦ (hε_seq_gt (φ (k + K₀))).le
  obtain ⟨α, hα_toFun, hα_comm, hα_shift⟩ := exists_limitMap_of_interleaving_seq T₁ T₂ hε''_tend
    hε''_ge (fun k ↦ (h_seq'' k).map_toFun_fwd) (fun k ↦ (h_seq'' k).comm_iShift_fwd) αL
    (fun l ↦ ((tendsto_pi_nhds.mp hfst_tend) l).comp (tendsto_add_atTop_nat K₀))
    (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1)
  obtain ⟨β, hβ_toFun, hβ_comm, hβ_shift⟩ := exists_limitMap_of_interleaving_seq T₂ T₁ hε''_tend
    hε''_ge (fun k ↦ (h_seq'' k).map_toFun_bwd) (fun k ↦ (h_seq'' k).comm_iShift_bwd) βL
    (fun l' ↦ ((tendsto_pi_nhds.mp hsnd_tend) l').comp (tendsto_add_atTop_nat K₀))
    (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2)
  refine ⟨α, β, ⟨hε_nonneg, hα_toFun, hβ_toFun, fun x ↦ ?_, fun x' ↦ ?_⟩⟩
  · exact roundTrip_eq_of_seq_limit T₁ T₂ hε_nonneg hε''_tend hε''_ge
      (fun k ↦ (h_seq'' k).nonneg) hα_shift hβ_shift hβ_comm (fun k ↦ (h_seq'' k).bwd_fwd) x
  · exact roundTrip_eq_of_seq_limit T₂ T₁ hε_nonneg hε''_tend hε''_ge
      (fun k ↦ (h_seq'' k).nonneg) hβ_shift hα_shift hα_comm (fun k ↦ (h_seq'' k).fwd_bwd) x'

/-- Any `ε ≥ T₁.interleavingDist T₂` admits an `ε`-interleaving between `T₁` and `T₂`. -/
theorem exists_isInterleaving_of_le {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {ε : ℝ}
    (hε : T₁.interleavingDist T₂ ≤ ε) :
    ∃ (α : C(T₁, T₂)) (β : C(T₂, T₁)), T₁.IsInterleaving T₂ ε α β :=
  let ⟨_, _, h⟩ := exists_isInterleaving_of_interleavingDist T₁ T₂
  ⟨_, _, h.weaken hε⟩

/-- Two merge trees have interleaving distance `0` if and only if they are isomorphic. -/
theorem interleavingDist_eq_zero_iff_nonempty_iso (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    T₁.interleavingDist T₂ = 0 ↔ Nonempty (T₁.Iso T₂) := by
  refine ⟨fun h ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · obtain ⟨α, β, h0⟩ := exists_isInterleaving_of_interleavingDist T₁ T₂
    rw [h] at h0
    exact ⟨h0.toIso⟩
  · exact le_antisymm (interleavingDist_le φ.isInterleaving) (interleavingDist_nonneg T₁ T₂)

/-- Left invariance of `interleavingDist` under merge tree isomorphism. -/
theorem Iso.interleavingDist_eq_left {T₁ : MergeTree V₁} {T₂ : MergeTree V₂}
    (φ : T₁.Iso T₂) (T₃ : MergeTree V₃) :
    T₁.interleavingDist T₃ = T₂.interleavingDist T₃ := by
  have h0 : T₁.interleavingDist T₂ = 0 :=
    (interleavingDist_eq_zero_iff_nonempty_iso T₁ T₂).mpr ⟨φ⟩
  refine le_antisymm ?_ ?_
  · exact (interleavingDist_triangle T₁ T₂ T₃).trans (by rw [h0, zero_add])
  · exact (interleavingDist_triangle T₂ T₁ T₃).trans
      (by rw [interleavingDist_symm T₂ T₁, h0, zero_add])

/-- Right invariance of `interleavingDist` under merge tree isomorphism. -/
theorem Iso.interleavingDist_eq_right (T₁ : MergeTree V₁) {T₂ : MergeTree V₂} {T₃ : MergeTree V₃}
    (φ : T₂.Iso T₃) :
    T₁.interleavingDist T₂ = T₁.interleavingDist T₃ := by
  rw [interleavingDist_symm T₁ T₂, interleavingDist_symm T₁ T₃]
  exact φ.interleavingDist_eq_left T₁

end InterleavingDistance

/-! ### 3. `δ`-Good Maps -/

section GoodMaps

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- A `δ`-good map `α : C(T₁, T₂)` from `T₁` to `T₂` in the sense of Touli–Wang (2022): a
continuous map shifting heights by `δ ≥ 0` whose fibers merge within `2δ` and whose complement
points lie within `2δ` below `Set.range α`. -/
structure IsGoodMap (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) (δ : ℝ) (α : C(T₁, T₂)) : Prop where
  /-- Nonnegativity of the tolerance parameter `δ`. -/
  nonneg : 0 ≤ δ
  /-- Height-shift condition `T₂ (α x) = T₁ x + δ`. -/
  map_toFun : ∀ x : T₁, T₂ (α x) = T₁ x + δ
  /-- Any two points in a common fiber `α⁻¹(w)` merge within `2δ` above their height. -/
  lca_fiber_le :
    ∀ w ∈ Set.range α, ∀ u v : T₁, α u = w → α v = w → T₁ (T₁.lca u v) - T₁ u ≤ 2 * δ
  /-- Every point outside `Set.range α` has an ancestor in `Set.range α` within height `2δ`. -/
  notMem_range_le :
    ∀ w : T₂, w ∉ Set.range α → ∃ x ∈ Set.range α, w ≤ x ∧ T₂ x - T₂ w ≤ 2 * δ

lemma isGoodMap_iff {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {δ : ℝ} {α : C(T₁, T₂)} :
    T₁.IsGoodMap T₂ δ α ↔
      0 ≤ δ ∧
      (∀ x : T₁, T₂ (α x) = T₁ x + δ) ∧
      (∀ w ∈ Set.range α, ∀ u v : T₁, α u = w → α v = w → T₁ (T₁.lca u v) - T₁ u ≤ 2 * δ) ∧
      (∀ w : T₂, w ∉ Set.range α → ∃ x ∈ Set.range α, w ≤ x ∧ T₂ x - T₂ w ≤ 2 * δ) :=
  ⟨fun h ↦ ⟨h.nonneg, h.map_toFun, h.lca_fiber_le, h.notMem_range_le⟩,
    fun ⟨h0, hf, hlca, hnot⟩ ↦ ⟨h0, hf, hlca, hnot⟩⟩

/-- The forward map `α` of any `δ`-interleaving `(α, β)` is a `δ`-good map. -/
theorem IsInterleaving.isGoodMap_fwd {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {δ : ℝ}
    {α : C(T₁, T₂)} {β : C(T₂, T₁)} (h : T₁.IsInterleaving T₂ δ α β) :
    T₁.IsGoodMap T₂ δ α where
  nonneg := h.nonneg
  map_toFun := h.map_toFun_fwd
  lca_fiber_le w _ u v hu hv := by
    have hu_le : u ≤ β w := by
      have h1 := T₁.le_iShift (2 * δ) (mul_nonneg zero_le_two h.nonneg) u
      rwa [← h.bwd_fwd u, hu] at h1
    have hv_le : v ≤ β w := by
      have h1 := T₁.le_iShift (2 * δ) (mul_nonneg zero_le_two h.nonneg) v
      rwa [← h.bwd_fwd v, hv] at h1
    have hlca := T₁.monotone_toFun (T₁.lca_le hu_le hv_le)
    rw [h.map_toFun_bwd, ← hu, h.map_toFun_fwd] at hlca
    linarith
  notMem_range_le w _ := by
    refine ⟨α (β w), ⟨β w, rfl⟩, ?_, ?_⟩
    · rw [h.fwd_bwd]; exact T₂.le_iShift _ _ w
    · rw [h.fwd_bwd, T₂.toFun_iShift]; ring_nf; exact le_rfl

end GoodMaps

/-! ### 4. Height Shift on `MergeTree` -/

section HeightShift

variable {V : Type*} [Fintype V]

/-- Shift the height function of a merge tree `T` uniformly by a constant `c : ℝ`. -/
noncomputable def shiftHeight (T : MergeTree V) (c : ℝ) : MergeTree V where
  graph := T.graph
  isTree := T.isTree
  root := T.root
  toFun x := T x + c
  continuous_toFun :=
    let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
    T.continuous.add continuous_const
  strictMono_toRay _ _ h := by dsimp only; linarith [T.strictMono_toRay h]
  tendsto_toRay_atTop := T.tendsto_toRay_atTop.atTop_add tendsto_const_nhds
  strictMono_injective_path _ γ hγ _ _ h := by
    dsimp only; linarith [T.strictMono_injective_path γ hγ h]

/-- Canonical homeomorphism between `T` and `T.shiftHeight c`. -/
noncomputable def shiftHeightHomeomorph (T : MergeTree V) (c : ℝ) : T ≃ₜ T.shiftHeight c :=
  Homeomorph.refl _

@[simp, grind =] lemma shiftHeightHomeomorph_apply (T : MergeTree V) (c : ℝ) (x : T) :
    (T.shiftHeight c) (T.shiftHeightHomeomorph c x) = T x + c := rfl

@[simp, grind =] lemma shiftHeightHomeomorph_symm_apply (T : MergeTree V) (c : ℝ)
    (x' : T.shiftHeight c) :
    T ((T.shiftHeightHomeomorph c).symm x') = (T.shiftHeight c) x' - c := by
  have h : (T.shiftHeight c) x' = T ((T.shiftHeightHomeomorph c).symm x') + c := rfl
  linarith

private lemma le_shiftHeightHomeomorph (T : MergeTree V) (c : ℝ) {u v : T} (huv : u ≤ v) :
    T.shiftHeightHomeomorph c u ≤ T.shiftHeightHomeomorph c v := by
  rw [T.le_iff] at huv
  rcases huv with rfl | ⟨γ, hγ⟩
  · exact le_rfl
  · refine ((T.shiftHeight c).le_iff _ _).mpr
      (Or.inr ⟨γ.map (T.shiftHeightHomeomorph c).continuous, fun s r hsr ↦ ?_⟩)
    simp only [Path.map_coe, Function.comp_apply, shiftHeightHomeomorph_apply]
    linarith [hγ hsr]

private lemma iShift_shiftHeight (T : MergeTree V) (c t : ℝ) (ht : 0 ≤ t) (x : T) :
    (T.shiftHeight c).iShift t ht (T.shiftHeightHomeomorph c x) =
      T.shiftHeightHomeomorph c (T.iShift t ht x) := by
  refine (T.shiftHeight c).iShift_eq_of_le ht
    (le_shiftHeightHomeomorph T c (T.le_iShift t ht x)) ?_
  rw [shiftHeightHomeomorph_apply, shiftHeightHomeomorph_apply, T.toFun_iShift]
  ring

/-- Shifting the height function of any merge tree `T` by `c` moves `T` by interleaving distance
`|c|`. -/
@[simp, grind =] theorem interleavingDist_shiftHeight_eq (T : MergeTree V) (c : ℝ) :
    T.interleavingDist (T.shiftHeight c) = |c| := by
  refine le_antisymm ?_ ?_
  · rcases le_total 0 c with hc | hc
    · let α : C(T, T.shiftHeight c) := (T.shiftHeightHomeomorph c).toContinuousMap
      let β : C(T.shiftHeight c, T) :=
        ⟨fun x' ↦ T.iShift (2 * c) (mul_nonneg zero_le_two hc)
            ((T.shiftHeightHomeomorph c).symm x'),
          (continuous_iShift_const T (2 * c) (mul_nonneg zero_le_two hc)).comp
            (T.shiftHeightHomeomorph c).symm.continuous⟩
      have h : T.IsInterleaving (T.shiftHeight c) c α β :=
        { nonneg := hc
          map_toFun_fwd := fun x ↦ shiftHeightHomeomorph_apply T c x
          map_toFun_bwd := fun x' ↦ by
            simp only [β, ContinuousMap.coe_mk, T.toFun_iShift, shiftHeightHomeomorph_symm_apply]
            ring
          bwd_fwd := fun x ↦ by
            change T.iShift (2 * c) (mul_nonneg zero_le_two hc)
              ((T.shiftHeightHomeomorph c).symm (T.shiftHeightHomeomorph c x)) = _
            rw [Homeomorph.symm_apply_apply]
          fwd_bwd := fun x' ↦ by
            change T.shiftHeightHomeomorph c (T.iShift (2 * c) (mul_nonneg zero_le_two hc)
              ((T.shiftHeightHomeomorph c).symm x')) = _
            rw [← iShift_shiftHeight, Homeomorph.apply_symm_apply] }
      exact (interleavingDist_le h).trans_eq (abs_of_nonneg hc).symm
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      let α : C(T, T.shiftHeight c) :=
        ⟨fun x ↦ T.shiftHeightHomeomorph c (T.iShift (2 * (-c)) (mul_nonneg zero_le_two hnc) x),
          (T.shiftHeightHomeomorph c).continuous.comp
            (continuous_iShift_const T (2 * (-c)) (mul_nonneg zero_le_two hnc))⟩
      let β : C(T.shiftHeight c, T) := (T.shiftHeightHomeomorph c).symm.toContinuousMap
      have h : T.IsInterleaving (T.shiftHeight c) (-c) α β :=
        { nonneg := hnc
          map_toFun_fwd := fun x ↦ by
            change (T.shiftHeight c) (T.shiftHeightHomeomorph c (T.iShift (2 * (-c)) _ x)) =
              T x + (-c)
            rw [shiftHeightHomeomorph_apply, T.toFun_iShift]; ring
          map_toFun_bwd := fun x' ↦ by
            change T ((T.shiftHeightHomeomorph c).symm x') = (T.shiftHeight c) x' + (-c)
            rw [shiftHeightHomeomorph_symm_apply]; ring
          bwd_fwd := fun x ↦ by
            change (T.shiftHeightHomeomorph c).symm
              (T.shiftHeightHomeomorph c (T.iShift (2 * (-c)) _ x)) = _
            rw [Homeomorph.symm_apply_apply]
          fwd_bwd := fun x' ↦ by
            change T.shiftHeightHomeomorph c (T.iShift (2 * (-c)) _
              ((T.shiftHeightHomeomorph c).symm x')) = _
            rw [← iShift_shiftHeight, Homeomorph.apply_symm_apply] }
      exact (interleavingDist_le h).trans_eq (abs_of_nonpos hc).symm
  · obtain ⟨α, β, h⟩ := exists_isInterleaving_of_interleavingDist T (T.shiftHeight c)
    obtain ⟨l₀, -, hl₀⟩ := exists_min_toFun T
    have hc_le : c ≤ T.interleavingDist (T.shiftHeight c) := by
      have h1 := h.map_toFun_fwd l₀
      have hmin := hl₀ ((T.shiftHeightHomeomorph c).symm (α l₀))
      rw [shiftHeightHomeomorph_symm_apply] at hmin
      linarith
    have hnc_le : -c ≤ T.interleavingDist (T.shiftHeight c) := by
      have h2 := h.map_toFun_bwd (T.shiftHeightHomeomorph c l₀)
      rw [shiftHeightHomeomorph_apply] at h2
      linarith [hl₀ (β (T.shiftHeightHomeomorph c l₀))]
    exact abs_le.mpr ⟨by linarith, hc_le⟩

@[simp, grind =] theorem interleavingDist_shiftHeight_left (T : MergeTree V) (c : ℝ) :
    (T.shiftHeight c).interleavingDist T = |c| := by
  rw [interleavingDist_symm, interleavingDist_shiftHeight_eq]

end HeightShift

end MergeTree

/-! ### 5. Metric Space Structure on `MT` and Concrete Witnesses -/

section MTMetric

/-- Interleaving distance on isomorphism classes `MT`, induced via `Quotient.lift₂` from
`MergeTree.interleavingDist`. -/
noncomputable def MT.dist : MT → MT → ℝ :=
  Quotient.lift₂ (fun a b : Σ n : ℕ, MergeTree (Fin n) ↦ a.2.interleavingDist b.2)
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      rcases ha with ⟨φ⟩
      rcases hb with ⟨ψ⟩
      exact (φ.interleavingDist_eq_left b₁.2).trans (ψ.interleavingDist_eq_right a₂.2))

/-- Evaluation of `MT.dist` on quotient representatives. -/
lemma MT.dist_mk (a b : Σ n : ℕ, MergeTree (Fin n)) :
    MT.dist (Quotient.mk mtSetoid a : MT) (Quotient.mk mtSetoid b : MT) =
      a.2.interleavingDist b.2 := rfl

/-- Canonical `MetricSpace` structure on `MT` given by the interleaving distance `MT.dist`. -/
noncomputable instance instMetricSpaceMT : MetricSpace MT where
  dist := MT.dist
  dist_self x :=
    Quotient.ind (s := mtSetoid) (motive := fun q : Quotient mtSetoid ↦ MT.dist q q = 0)
      (fun a ↦ (MT.dist_mk a a).trans (MergeTree.interleavingDist_self a.2)) x
  dist_comm x y :=
    Quotient.ind₂ (s₁ := mtSetoid) (s₂ := mtSetoid)
      (motive := fun q₁ q₂ : Quotient mtSetoid ↦ MT.dist q₁ q₂ = MT.dist q₂ q₁)
      (fun a b ↦ (MT.dist_mk a b).trans
        ((MergeTree.interleavingDist_symm a.2 b.2).trans (MT.dist_mk b a).symm)) x y
  dist_triangle x y z :=
    Quotient.ind (s := mtSetoid) (motive := fun q₁ : Quotient mtSetoid ↦
        ∀ q₂ q₃ : Quotient mtSetoid, MT.dist q₁ q₃ ≤ MT.dist q₁ q₂ + MT.dist q₂ q₃)
      (fun a ↦ Quotient.ind₂ (s₁ := mtSetoid) (s₂ := mtSetoid)
        (motive := fun q₂ q₃ : Quotient mtSetoid ↦
          MT.dist (Quotient.mk mtSetoid a : MT) q₃ ≤
            MT.dist (Quotient.mk mtSetoid a : MT) q₂ + MT.dist q₂ q₃)
        (fun b c ↦ by
          rw [MT.dist_mk, MT.dist_mk, MT.dist_mk]
          exact MergeTree.interleavingDist_triangle a.2 b.2 c.2)) x y z
  eq_of_dist_eq_zero {x y} h :=
    Quotient.ind₂ (s₁ := mtSetoid) (s₂ := mtSetoid)
      (motive := fun q₁ q₂ : Quotient mtSetoid ↦
        MT.dist q₁ q₂ = 0 → (q₁ : MT) = q₂)
      (fun a b hab ↦ by
        rw [MT.dist_mk] at hab
        exact Quotient.sound
          ((MergeTree.interleavingDist_eq_zero_iff_nonempty_iso a.2 b.2).mp hab))
      x y h

/-- Distance in `MT` between the classes of `T₁` and `T₂` equals `T₁.interleavingDist T₂`. -/
@[simp, grind =] theorem toMT_dist_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    dist T₁.toMT T₂.toMT = T₁.interleavingDist T₂ := by
  change MT.dist T₁.toMT T₂.toMT = T₁.interleavingDist T₂
  rw [MergeTree.toMT_def, MergeTree.toMT_def]
  rw [MT.dist_mk]
  exact ((MergeTree.isoReindex (Fintype.equivFin V₁) T₁).symm.interleavingDist_eq_left _).trans
    ((MergeTree.isoReindex (Fintype.equivFin V₂) T₂).symm.interleavingDist_eq_right T₁)

/-- Concrete positive-distance witness in `MT`: shifting the height function of
`starThreeLeafTree` by `c : ℝ` gives distance `|c|`. -/
theorem starThreeLeafTree_shiftHeight_dist (c : ℝ) :
    dist starThreeLeafTree.toMT (starThreeLeafTree.shiftHeight c).toMT = |c| := by
  rw [toMT_dist_eq, MergeTree.interleavingDist_shiftHeight_eq]

/-- The 1-leaf merge tree `trivialOneLeafTree` and the 3-leaf merge tree `starThreeLeafTree`
represent distinct isomorphism classes in `MT`. -/
theorem trivialOneLeafTree_toMT_ne_starThreeLeafTree :
    trivialOneLeafTree.toMT ≠ starThreeLeafTree.toMT := by
  intro h
  have hcard := congrArg MT.numLeaves h
  rw [toMT_numLeaves, toMT_numLeaves,
    trivialOneLeafTree_leaves_card, starThreeLeafTree_leaves_card] at hcard
  omega

/-- Positive distance witness between trees with different leaf counts:
`0 < dist trivialOneLeafTree.toMT starThreeLeafTree.toMT`. -/
theorem dist_pos_trivialOneLeafTree_starThreeLeafTree :
    0 < dist trivialOneLeafTree.toMT starThreeLeafTree.toMT :=
  dist_pos.mpr trivialOneLeafTree_toMT_ne_starThreeLeafTree

end MTMetric

end AlgebraicTopology
