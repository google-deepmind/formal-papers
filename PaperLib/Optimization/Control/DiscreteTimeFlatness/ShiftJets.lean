module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Multi-Index Shift-Jet Spaces for Discrete-Time Dynamical Systems

Foundational definitions and structural properties for finite-dimensional real multi-index
shift-jet spaces `y_{[A, B]}`, trajectory jet evaluation, continuous linear reindexing,
time-reflection equivalences, coordinate projections, one-step forward shift operators,
time-slice injections and evaluations, vector-space dimension formulas, and product-cylinder
neighborhoods.

All results are proved under standard Lean axioms.

## Main declarations

- `Dynamics.DiscreteTime.ShiftIndex`: multi-index set `Σ j : Fin m, Set.Icc (A j) (B j)` for
  componentwise integer shift windows `[A j, B j]`.
- `Dynamics.DiscreteTime.ShiftJet`: finite-dimensional real vector space `ShiftIndex m A B → ℝ`.
- `Dynamics.DiscreteTime.trajJet`: evaluation of a bi-infinite trajectory `y : ℤ → Fin m → ℝ` on
  a multi-index shift window `[A, B]` around time `t`.
- `Dynamics.DiscreteTime.shiftJetLinearCLE`: continuous linear pullback induced by a reindexing
  map between shift-index sets.
- `Dynamics.DiscreteTime.shiftJetReflect`: time-reflection continuous linear equivalence
  `s ↦ c - s` between mirrored shift-jet spaces.
- `Dynamics.DiscreteTime.shiftJetProj`: continuous linear coordinate projection onto a sub-window
  `[A', B'] ⊆ [A, B]`.
- `Dynamics.DiscreteTime.shiftJetStep`: one-step forward-shift continuous linear operator from
  `[A, B + 1]` to `[A, B]`.
- `Dynamics.DiscreteTime.sliceInject`, `Dynamics.DiscreteTime.sliceEval`: continuous linear
  injection into and evaluation on a multi-index time slice `k : Fin m → ℤ`.
- `Dynamics.DiscreteTime.finrank_shiftJet`, `Dynamics.DiscreteTime.finrank_shiftJet_zero_pred`:
  exact real vector-space dimensions of multi-index shift-jet spaces.
- `Dynamics.DiscreteTime.jetCylinder`: coordinatewise cylinder set in `ShiftJet m A B` induced by
  a subset `S ⊆ ℝ^m`, together with openness, monotonicity, and invariance properties.

## References

* Johannes Schrotshamer, Bernd Kolar, Markus Schöberl, *Testing Backward-Flatness of Nonlinear
  Discrete-Time Systems*, arXiv:2602.08385 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics.DiscreteTime

open Filter Function Set Topology

/-! ### 1. Multi-Index Shift-Jet Spaces and Trajectory Evaluation -/

/-- Multi-index set for shifts `y^j_{[A j, B j]}` across `m` components. -/
abbrev ShiftIndex (m : ℕ) (A B : Fin m → ℤ) : Type :=
  Σ j : Fin m, Set.Icc (A j) (B j)

/-- Finite-dimensional real vector space of shifted multi-index jets `y_{[A, B]}`. -/
abbrev ShiftJet (m : ℕ) (A B : Fin m → ℤ) : Type :=
  ShiftIndex m A B → ℝ

/-- Evaluates a bi-infinite trajectory `y` at time `t` on the multi-index shift window `[A, B]`. -/
def trajJet {m : ℕ} (y : ℤ → Fin m → ℝ) (A B : Fin m → ℤ) (t : ℤ) : ShiftJet m A B :=
  fun idx ↦ y (t + idx.2.val) idx.1

theorem trajJet_def {m : ℕ} (y : ℤ → Fin m → ℝ) (A B : Fin m → ℤ) (t : ℤ) :
    trajJet y A B t = fun idx ↦ y (t + idx.2.val) idx.1 := by
  ext idx
  rfl

@[simp]
theorem trajJet_apply {m : ℕ} (y : ℤ → Fin m → ℝ) (A B : Fin m → ℤ) (t : ℤ)
    (idx : ShiftIndex m A B) :
    trajJet y A B t idx = y (t + idx.2.val) idx.1 := by
  dsimp only [trajJet]

/-- Evaluating a constant trajectory on any shift window is independent of the base time. -/
theorem trajJet_const_eq {m : ℕ} (y₀ : Fin m → ℝ) (A B : Fin m → ℤ) (t₁ t₂ : ℤ) :
    trajJet (fun _ ↦ y₀) A B t₁ = trajJet (fun _ ↦ y₀) A B t₂ := by
  ext idx
  rfl

/-! ### 2. Reindexing, Time Reflection, Projection, and Forward Shift -/

/-- Continuous linear pullback along a reindexing map between multi-index shift sets. -/
noncomputable def shiftJetLinearCLE {m : ℕ} {A B A' B' : Fin m → ℤ}
    (σ : ShiftIndex m A' B' → ShiftIndex m A B) :
    ShiftJet m A B →L[ℝ] ShiftJet m A' B' where
  toFun w idx := w (σ idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun idx ↦ continuous_apply (σ idx)

theorem shiftJetLinearCLE_def {m : ℕ} {A B A' B' : Fin m → ℤ}
    (σ : ShiftIndex m A' B' → ShiftIndex m A B) :
    ⇑(shiftJetLinearCLE σ) = fun w idx ↦ w (σ idx) := by
  dsimp only [shiftJetLinearCLE, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem shiftJetLinearCLE_apply {m : ℕ} {A B A' B' : Fin m → ℤ}
    (σ : ShiftIndex m A' B' → ShiftIndex m A B) (w : ShiftJet m A B)
    (idx : ShiftIndex m A' B') :
    shiftJetLinearCLE σ w idx = w (σ idx) := by
  rw [shiftJetLinearCLE_def]

/-- Time-reflection equivalence `s ↦ c - s` between mirrored shift-jet spaces. -/
noncomputable def shiftJetReflect {m : ℕ} (A B : Fin m → ℤ) (c : ℤ) :
    ShiftJet m (fun j ↦ c - B j) (fun j ↦ c - A j) ≃L[ℝ] ShiftJet m A B where
  toFun w idx := w ⟨idx.1, c - idx.2.val, by
    have h1 : A idx.1 ≤ idx.2.val := idx.2.property.1
    have h2 : idx.2.val ≤ B idx.1 := idx.2.property.2
    dsimp only
    exact ⟨by omega, by omega⟩⟩
  invFun w idx := w ⟨idx.1, c - idx.2.val, by
    have h1 : c - B idx.1 ≤ idx.2.val := idx.2.property.1
    have h2 : idx.2.val ≤ c - A idx.1 := idx.2.property.2
    dsimp only
    exact ⟨by omega, by omega⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by ext ⟨j, s, hs⟩; simp [sub_sub_cancel]
  right_inv w := by ext ⟨j, s, hs⟩; simp [sub_sub_cancel]
  continuous_toFun := continuous_pi fun idx ↦
    continuous_apply (⟨idx.1, c - idx.2.val, by
      have h1 : A idx.1 ≤ idx.2.val := idx.2.property.1
      have h2 : idx.2.val ≤ B idx.1 := idx.2.property.2
      dsimp only
      exact ⟨by omega, by omega⟩⟩ : ShiftIndex m (fun j ↦ c - B j) (fun j ↦ c - A j))
  continuous_invFun := continuous_pi fun idx ↦
    continuous_apply (⟨idx.1, c - idx.2.val, by
      have h1 : c - B idx.1 ≤ idx.2.val := idx.2.property.1
      have h2 : idx.2.val ≤ c - A idx.1 := idx.2.property.2
      dsimp only
      exact ⟨by omega, by omega⟩⟩ : ShiftIndex m A B)

@[simp]
theorem shiftJetReflect_apply {m : ℕ} (A B : Fin m → ℤ) (c : ℤ)
    (w : ShiftJet m (fun j ↦ c - B j) (fun j ↦ c - A j))
    (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A j) (B j)) :
    shiftJetReflect A B c w ⟨j, s, hs⟩ =
      w ⟨j, c - s, ⟨by
        obtain ⟨_, h2⟩ : A j ≤ s ∧ s ≤ B j := hs
        dsimp only
        omega, by
        obtain ⟨h1, _⟩ : A j ≤ s ∧ s ≤ B j := hs
        dsimp only
        omega⟩⟩ := by
  dsimp only [shiftJetReflect, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]

@[simp]
theorem shiftJetReflect_symm_apply {m : ℕ} (A B : Fin m → ℤ) (c : ℤ)
    (w : ShiftJet m A B) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (c - B j) (c - A j)) :
    (shiftJetReflect A B c).symm w ⟨j, s, hs⟩ =
      w ⟨j, c - s, ⟨by
        obtain ⟨_, h2⟩ : c - B j ≤ s ∧ s ≤ c - A j := hs
        omega, by
        obtain ⟨h1, _⟩ : c - B j ≤ s ∧ s ≤ c - A j := hs
        omega⟩⟩ := by
  dsimp only [shiftJetReflect]
  rfl

/-- Time reflection intertwines `trajJet` of `y_hat t = y (2 * k - t)` with `trajJet` of `y`. -/
theorem shiftJetReflect_trajJet {m : ℕ} (y y_hat : ℤ → Fin m → ℝ)
    (A B : Fin m → ℤ) (c k l : ℤ) (hy : ∀ t j, y_hat t j = y (2 * k - t) j) :
    shiftJetReflect A B c (trajJet y_hat (fun j ↦ c - B j) (fun j ↦ c - A j) (k - l)) =
      trajJet y A B (k + l - c) := by
  ext ⟨j, s, hs⟩
  rw [shiftJetReflect_apply, trajJet_apply, trajJet_apply, hy]
  congr 1
  change 2 * k - (k - l + (c - s)) = k + l - c + s
  omega

/-- Coordinate projection from a larger shift window `[A, B]` onto a sub-window `[A', B']`. -/
noncomputable def shiftJetProj {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j) :
    ShiftJet m A B →L[ℝ] ShiftJet m A' B' :=
  shiftJetLinearCLE fun idx ↦
    ⟨idx.1, idx.2.val, le_trans (hA idx.1) idx.2.property.1, le_trans idx.2.property.2 (hB idx.1)⟩

@[simp]
theorem shiftJetProj_apply {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j)
    (w : ShiftJet m A B) (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A' j) (B' j)) :
    shiftJetProj hA hB w ⟨j, s, hs⟩ =
      w ⟨j, s, le_trans (hA j) hs.1, le_trans hs.2 (hB j)⟩ := by
  dsimp only [shiftJetProj]
  rw [shiftJetLinearCLE_apply]

/-- Coordinate projection commutes with evaluating a trajectory jet at any time `t`. -/
theorem shiftJetProj_trajJet {m : ℕ} (y : ℤ → Fin m → ℝ) {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j) (t : ℤ) :
    shiftJetProj hA hB (trajJet y A B t) = trajJet y A' B' t := by
  ext ⟨j, s, hs⟩
  rfl

/-- One-step forward-shift operator on shift-jet spaces. -/
noncomputable def shiftJetStep {m : ℕ} (A B : Fin m → ℤ) :
    ShiftJet m A (fun j ↦ B j + 1) →L[ℝ] ShiftJet m A B :=
  shiftJetLinearCLE fun idx ↦
    ⟨idx.1, idx.2.val + 1, by
      have h1 : A idx.1 ≤ idx.2.val := idx.2.property.1
      have h2 : idx.2.val ≤ B idx.1 := idx.2.property.2
      dsimp only
      exact ⟨by omega, by omega⟩⟩

@[simp]
theorem shiftJetStep_apply {m : ℕ} (A B : Fin m → ℤ)
    (w : ShiftJet m A (fun j ↦ B j + 1))
    (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A j) (B j)) :
    shiftJetStep A B w ⟨j, s, hs⟩ =
      w ⟨j, s + 1, ⟨by have := hs.1; omega, by have := hs.2; dsimp only; omega⟩⟩ := by
  dsimp only [shiftJetStep]
  rw [shiftJetLinearCLE_apply]

/-- Applying the forward-shift operator to a trajectory jet at time `t` advances time to `t + 1`. -/
theorem shiftJetStep_trajJet {m : ℕ} (y : ℤ → Fin m → ℝ) (A B : Fin m → ℤ) (t : ℤ) :
    shiftJetStep A B (trajJet y A (fun j ↦ B j + 1) t) = trajJet y A B (t + 1) := by
  ext ⟨j, s, hs⟩
  simp only [shiftJetStep_apply, trajJet_apply]
  congr 1
  omega

/-! ### 3. Time-Slice Injection, Evaluation, and Vector-Space Dimension -/

/-- Injects an `m`-vector into the multi-index time slice `k : Fin m → ℤ` of a shift-jet space. -/
noncomputable def sliceInject {m : ℕ} (A B k : Fin m → ℤ)
    (_hkA : ∀ j, A j ≤ k j) (_hkB : ∀ j, k j ≤ B j) :
    (Fin m → ℝ) →L[ℝ] ShiftJet m A B where
  toFun h idx := if idx.2.val = k idx.1 then h idx.1 else 0
  map_add' h₁ h₂ := by
    ext idx
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r h := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  cont := by
    refine continuous_pi fun idx ↦ ?_
    by_cases h : idx.2.val = k idx.1 <;> simp [h, continuous_apply, continuous_const]

theorem sliceInject_def {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j) :
    ⇑(sliceInject A B k hkA hkB) = fun h idx ↦ if idx.2.val = k idx.1 then h idx.1 else 0 := by
  dsimp only [sliceInject, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem sliceInject_apply_same {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (h : Fin m → ℝ) (j : Fin m) (hs : k j ∈ Set.Icc (A j) (B j)) :
    sliceInject A B k hkA hkB h ⟨j, k j, hs⟩ = h j := by
  rw [sliceInject_def]
  simp

@[simp]
theorem sliceInject_apply_ne {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (h : Fin m → ℝ) {j : Fin m} {s : ℤ} (hs : s ∈ Set.Icc (A j) (B j))
    (hne : s ≠ k j) :
    sliceInject A B k hkA hkB h ⟨j, s, hs⟩ = 0 := by
  rw [sliceInject_def]
  simp [hne]

/-- Evaluates a shift-jet vector on the multi-index time slice `k : Fin m → ℤ`. -/
noncomputable def sliceEval {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j) :
    ShiftJet m A B →L[ℝ] (Fin m → ℝ) where
  toFun w j := w ⟨j, k j, hkA j, hkB j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (⟨j, k j, hkA j, hkB j⟩ : ShiftIndex m A B)

@[simp]
theorem sliceEval_apply {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (w : ShiftJet m A B) (j : Fin m) :
    sliceEval A B k hkA hkB w j = w ⟨j, k j, hkA j, hkB j⟩ := by
  dsimp only [sliceEval, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem sliceEval_comp_sliceInject {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j) :
    (sliceEval A B k hkA hkB).comp (sliceInject A B k hkA hkB) =
      ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  ext h j
  simp [sliceInject_def]

/-- Projecting onto a sub-window `[A', B']` annihilates any slice `k` lying outside `[A', B']`. -/
theorem shiftJetProj_comp_sliceInject_eq_zero {m : ℕ} {A B A' B' k : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (hout : ∀ j, k j < A' j ∨ B' j < k j) :
    (shiftJetProj hA hB).comp (sliceInject A B k hkA hkB) = 0 := by
  ext h ⟨j, s, hs⟩
  have hne : s ≠ k j := by
    rcases hout j with hlt | hgt
    · exact ne_of_gt (lt_of_lt_of_le hlt hs.1)
    · exact ne_of_lt (lt_of_le_of_lt hs.2 hgt)
  simp [sliceInject_def, hne]

/-- The forward-shift operator maps the top slice `B + 1` of `[A, B + 1]` onto the top slice `B`
of `[A, B]`. -/
theorem shiftJetStep_comp_sliceInject_top {m : ℕ} (A B : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ B j) (hkA1 : ∀ j, A j ≤ B j + 1) :
    (shiftJetStep A B).comp (sliceInject A (fun j ↦ B j + 1) (fun j ↦ B j + 1)
      hkA1 (fun _ ↦ le_rfl)) =
      sliceInject A B B hkA (fun _ ↦ le_rfl) := by
  ext h ⟨j, s, hs⟩
  by_cases hEq : s = B j
  · subst hEq
    simp [sliceInject_def]
  · have hEq1 : s + 1 ≠ B j + 1 := by omega
    simp [sliceInject_def, hEq, hEq1]

/-- Exact real vector-space dimension of the shift-jet space `y_{[-A, B - 1]}`. -/
theorem finrank_shiftJet {m : ℕ} (A B : Fin m → ℕ) :
    Module.finrank ℝ (ShiftJet m (fun j ↦ -(A j : ℤ)) (fun j ↦ (B j : ℤ) - 1)) =
      ∑ j : Fin m, (A j + B j) := by
  rw [Module.finrank_pi, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_Icc, Int.card_Icc]
  dsimp only
  omega

/-- Exact real vector-space dimension of the forward shift-jet space `y_{[0, R₂ - 1]}`. -/
theorem finrank_shiftJet_zero_pred {m : ℕ} (R₂ : Fin m → ℕ) :
    Module.finrank ℝ (ShiftJet m 0 (fun j ↦ (R₂ j : ℤ) - 1)) = ∑ j : Fin m, R₂ j := by
  have h := finrank_shiftJet 0 R₂
  simp only [Pi.zero_apply, zero_add] at h
  exact h

/-! ### 4. Product-Cylinder Neighborhoods in Shift-Jet Spaces -/

/-- Coordinatewise cylinder neighborhood in a shift-jet space induced by `S ⊆ ℝ^m`. -/
def jetCylinder {m : ℕ} {A B : Fin m → ℤ} (S : Set (Fin m → ℝ)) : Set (ShiftJet m A B) :=
  { w | ∀ idx, w idx ∈ (fun v : Fin m → ℝ ↦ v idx.1) '' S }

@[simp]
theorem mem_jetCylinder_iff {m : ℕ} {A B : Fin m → ℤ} (S : Set (Fin m → ℝ))
    (w : ShiftJet m A B) :
    w ∈ jetCylinder S ↔ ∀ idx, w idx ∈ (fun v : Fin m → ℝ ↦ v idx.1) '' S :=
  Iff.rfl

/-- The cylinder set `jetCylinder S` is open whenever `S ⊆ ℝ^m` is open. -/
theorem isOpen_jetCylinder {m : ℕ} {A B : Fin m → ℤ} {S : Set (Fin m → ℝ)}
    (hS : IsOpen S) : IsOpen (jetCylinder (A := A) (B := B) S) := by
  have heq : jetCylinder (A := A) (B := B) S =
      ⋂ idx : ShiftIndex m A B,
        (fun w : ShiftJet m A B ↦ w idx) ⁻¹' ((fun v : Fin m → ℝ ↦ v idx.1) '' S) := by
    ext w
    simp [mem_jetCylinder_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun idx ↦ ?_
  exact ((isOpenMap_eval idx.1) _ hS).preimage (continuous_apply idx)

/-- Any trajectory taking values in `S` at all times has all its shift jets in `jetCylinder S`. -/
theorem trajJet_mem_jetCylinder {m : ℕ} {y : ℤ → Fin m → ℝ} {A B : Fin m → ℤ}
    {S : Set (Fin m → ℝ)} (hy : ∀ t, y t ∈ S) (t : ℤ) :
    trajJet y A B t ∈ jetCylinder S := by
  intro idx
  exact ⟨y (t + idx.2.val), hy (t + idx.2.val), rfl⟩

/-- Monotonicity of `jetCylinder` with respect to set inclusion. -/
theorem jetCylinder_mono {m : ℕ} {A B : Fin m → ℤ} {S T : Set (Fin m → ℝ)} (hST : S ⊆ T) :
    jetCylinder (A := A) (B := B) S ⊆ jetCylinder T :=
  fun _ hw idx ↦ Set.image_mono hST (hw idx)

/-- Time reflection preserves membership in `jetCylinder S`. -/
theorem shiftJetReflect_mem_jetCylinder_iff {m : ℕ} (A B : Fin m → ℤ) (c : ℤ)
    (S : Set (Fin m → ℝ)) (w : ShiftJet m (fun j ↦ c - B j) (fun j ↦ c - A j)) :
    shiftJetReflect A B c w ∈ jetCylinder S ↔ w ∈ jetCylinder S := by
  constructor
  · intro hw ⟨j, s, hs⟩
    obtain ⟨hs1, hs2⟩ := hs
    dsimp only at hs1 hs2
    obtain ⟨v, hvS, hv⟩ := hw ⟨j, c - s, ⟨by omega, by omega⟩⟩
    change v j = w ⟨j, c - (c - s), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩ at hv
    have hs' : (⟨c - (c - s), ⟨by omega, by omega⟩⟩ :
        Set.Icc (c - B j) (c - A j)) = ⟨s, ⟨hs1, hs2⟩⟩ :=
      Subtype.ext (sub_sub_cancel c s)
    have hidx : (⟨j, ⟨c - (c - s), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩ :
        ShiftIndex m (fun j ↦ c - B j) (fun j ↦ c - A j)) = ⟨j, ⟨s, ⟨hs1, hs2⟩⟩⟩ :=
      Sigma.ext rfl (heq_of_eq hs')
    exact ⟨v, hvS, hv.trans (congrArg w hidx)⟩
  · intro hw ⟨j, s, hs⟩
    obtain ⟨hs1, hs2⟩ := hs
    exact hw ⟨j, c - s, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

/-- Coordinate projection onto a sub-window preserves membership in `jetCylinder S`. -/
theorem shiftJetProj_mem_jetCylinder {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j) (S : Set (Fin m → ℝ))
    {w : ShiftJet m A B} (hw : w ∈ jetCylinder S) :
    shiftJetProj hA hB w ∈ jetCylinder S :=
  fun ⟨j, s, hs⟩ ↦ by
    simpa [shiftJetProj_apply] using hw ⟨j, s, le_trans (hA j) hs.1, le_trans hs.2 (hB j)⟩

end Dynamics.DiscreteTime
