/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Optimization.VariationalStability.EpiTightness
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sublevel Sets, Properness, Block Lifting, and Block-Slice Attainment

Foundational extended-real optimization infrastructure for cyclic block coordinate descent on
products of finite-dimensional real normed spaces:

1. **Sublevel sets, effective domains, properness, and bounded sublevels**:
   `Optimization.erealSublevelSet`, `Optimization.effectiveDomain`, `Optimization.IsProperEReal`,
   and `Optimization.HasBoundedSublevels`, together with monotonicity, additive preservation,
   closedness under lower semicontinuity, and compactness in proper and finite-dimensional normed
   spaces.
2. **Global Weierstrass attainment and constrained indicators**:
   `Optimization.exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels` (via
   `LowerSemicontinuous.exists_isMinOn_of_isCompact_sublevel`) and constrained attainment via
   `VariationalAnalysis.charIndicator`.
3. **Block lifting and block-slice attainment**: `Optimization.blockLift`
   (`LinearMap.single ℝ E i`), its continuous linear lift `Optimization.blockLiftCLM`, the
   `Function.update` bridge `Optimization.add_blockLift_sub_eq_update`, and unconditional and
   constrained block-slice attainment (`Optimization.exists_isMinOn_blockSlice`,
   `Optimization.exists_isMinOn_blockSlice_constrained`).
4. **Sharpness witnesses on `ℝ`**: non-attainment without bounded sublevels (`Real.exp`),
   non-attainment without lower semicontinuity (step jump at `0`), and a positive coercive witness.

## Main declarations

- `Optimization.erealSublevelSet`, `Optimization.effectiveDomain`, `Optimization.IsProperEReal`,
  `Optimization.HasBoundedSublevels`.
- `Optimization.isClosed_erealSublevelSet`,
  `Optimization.isCompact_erealSublevelSet_of_properSpace`,
  `Optimization.isCompact_erealSublevelSet`,
  `Optimization.exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels`,
  `Optimization.exists_isMinOn_add_charIndicator_of_isClosed`.
- `Optimization.blockLift`, `Optimization.add_blockLift_sub_eq_update`,
  `Optimization.blockLiftCLM`, `Optimization.exists_isMinOn_blockSlice`,
  `Optimization.exists_isMinOn_blockSlice_update`,
  `Optimization.exists_isMinOn_blockSlice_constrained`,
  `Optimization.exists_isMinOn_blockSlice_update_constrained`.
- `Optimization.exists_proper_lsc_not_boundedSublevels_not_isMinOn`,
  `Optimization.exists_proper_boundedSublevels_not_lsc_not_isMinOn`,
  `Optimization.exists_proper_lsc_boundedSublevels_isMinOn`.

## References

* Maryam Bagherian, Albert Hung, Ivo Dinov, Joshua Welch, *Coupled Tensor-Tensor Completion
  Method with Applications in Drug Repurposing*, arXiv:2609.03190 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Optimization

/-! ### Sublevel Sets, Effective Domains, Properness, and Bounded Sublevels -/

section SublevelAndProper

variable {X : Type*}

/-- The real sublevel set `{x : X | F x ≤ (μ : EReal)}` of `F : X → EReal` at height `μ : ℝ`. -/
def erealSublevelSet (F : X → EReal) (μ : ℝ) : Set X :=
  {x | F x ≤ (μ : EReal)}

/-- Definitional equality unfolding `Optimization.erealSublevelSet`. -/
theorem erealSublevelSet_def (F : X → EReal) (μ : ℝ) :
    erealSublevelSet F μ = {x | F x ≤ (μ : EReal)} :=
  rfl

/-- Membership characterization for `Optimization.erealSublevelSet`. -/
@[simp, grind =]
theorem mem_erealSublevelSet_iff {F : X → EReal} {μ : ℝ} {x : X} :
    x ∈ erealSublevelSet F μ ↔ F x ≤ (μ : EReal) :=
  Iff.rfl

/-- Monotonicity of `Optimization.erealSublevelSet` in the level parameter `μ`. -/
theorem erealSublevelSet_mono {F : X → EReal} {μ ν : ℝ} (hμν : μ ≤ ν) :
    erealSublevelSet F μ ⊆ erealSublevelSet F ν :=
  fun _ hx ↦ le_trans hx (EReal.coe_le_coe_iff.2 hμν)

/-- The effective domain `{x : X | F x < ⊤}` of an extended-real functional `F : X → EReal`. -/
def effectiveDomain (F : X → EReal) : Set X :=
  {x | F x < ⊤}

/-- Definitional equality unfolding `Optimization.effectiveDomain`. -/
theorem effectiveDomain_def (F : X → EReal) :
    effectiveDomain F = {x | F x < ⊤} :=
  rfl

/-- Membership characterization for `Optimization.effectiveDomain`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {F : X → EReal} {x : X} :
    x ∈ effectiveDomain F ↔ F x < ⊤ :=
  Iff.rfl

/-- Characterization of `Optimization.effectiveDomain` via `≠ ⊤`. -/
theorem mem_effectiveDomain_iff_ne_top {F : X → EReal} {x : X} :
    x ∈ effectiveDomain F ↔ F x ≠ ⊤ := by
  rw [mem_effectiveDomain_iff]
  exact lt_top_iff_ne_top

/-- Every real sublevel set lies inside `effectiveDomain F`. -/
theorem erealSublevelSet_subset_effectiveDomain (F : X → EReal) (μ : ℝ) :
    erealSublevelSet F μ ⊆ effectiveDomain F :=
  fun _ hx ↦ lt_of_le_of_lt hx (EReal.coe_lt_top μ)

/-- An extended-real functional `F : X → EReal` is *proper* if it never takes the value `⊥` and
takes at least one value strictly below `⊤`. -/
def IsProperEReal (F : X → EReal) : Prop :=
  (∀ x, F x ≠ ⊥) ∧ (∃ x, F x < ⊤)

/-- Definitional equality unfolding `Optimization.IsProperEReal`. -/
theorem isProperEReal_def (F : X → EReal) :
    IsProperEReal F = ((∀ x, F x ≠ ⊥) ∧ (∃ x, F x < ⊤)) :=
  rfl

/-- Logical characterization of `Optimization.IsProperEReal`. -/
@[simp, grind =]
theorem isProperEReal_iff {F : X → EReal} :
    IsProperEReal F ↔ (∀ x, F x ≠ ⊥) ∧ (∃ x, F x < ⊤) :=
  Iff.rfl

/-- A proper extended-real functional never takes the value `⊥`. -/
theorem IsProperEReal.ne_bot {F : X → EReal} (hF : IsProperEReal F) (x : X) :
    F x ≠ ⊥ :=
  hF.1 x

/-- A proper extended-real functional attains a value strictly below `⊤`. -/
theorem IsProperEReal.exists_lt_top {F : X → EReal} (hF : IsProperEReal F) :
    ∃ x, F x < ⊤ :=
  hF.2

/-- A proper extended-real functional has nonempty effective domain. -/
theorem IsProperEReal.nonempty_effectiveDomain {F : X → EReal} (hF : IsProperEReal F) :
    (effectiveDomain F).Nonempty :=
  hF.2

/-- Adding a finite real function preserves `Optimization.IsProperEReal`. -/
theorem IsProperEReal.add_coe {F : X → EReal} (hF : IsProperEReal F) (f : X → ℝ) :
    IsProperEReal (fun x ↦ F x + (f x : EReal)) := by
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hF.ne_bot x, EReal.coe_ne_bot (f x)⟩, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hF.exists_lt_top
  exact ⟨x₀, EReal.add_lt_top hx₀.ne (EReal.coe_ne_top (f x₀))⟩

/-- Restricting a proper extended-real functional to `S` via `VariationalAnalysis.charIndicator S`
remains proper whenever `effectiveDomain F ∩ S` is nonempty. -/
theorem IsProperEReal.add_charIndicator {F : X → EReal} (hF : IsProperEReal F) {S : Set X}
    (hne : (effectiveDomain F ∩ S).Nonempty) :
    IsProperEReal (fun x ↦ F x + VariationalAnalysis.charIndicator S x) := by
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2
    ⟨hF.ne_bot x, VariationalAnalysis.charIndicator_ne_bot S x⟩, ?_⟩
  obtain ⟨x₀, hx₀F, hx₀S⟩ := hne
  rw [mem_effectiveDomain_iff] at hx₀F
  refine ⟨x₀, ?_⟩
  simpa only [VariationalAnalysis.charIndicator_of_mem hx₀S, add_zero] using hx₀F

end SublevelAndProper

section BoundedSublevels

variable {X : Type*} [Bornology X]

/-- An extended-real functional `F : X → EReal` has *bounded sublevels* if every real sublevel set
`erealSublevelSet F μ` is bornologically bounded. -/
def HasBoundedSublevels (F : X → EReal) : Prop :=
  ∀ μ : ℝ, Bornology.IsBounded (erealSublevelSet F μ)

/-- Definitional equality unfolding `Optimization.HasBoundedSublevels`. -/
theorem hasBoundedSublevels_def (F : X → EReal) :
    HasBoundedSublevels F = ∀ μ : ℝ, Bornology.IsBounded (erealSublevelSet F μ) :=
  rfl

/-- Logical characterization of `Optimization.HasBoundedSublevels`. -/
@[simp, grind =]
theorem hasBoundedSublevels_iff {F : X → EReal} :
    HasBoundedSublevels F ↔ ∀ μ : ℝ, Bornology.IsBounded (erealSublevelSet F μ) :=
  Iff.rfl

/-- Extracting boundedness of a specific sublevel set from `Optimization.HasBoundedSublevels`. -/
theorem HasBoundedSublevels.isBounded_erealSublevelSet {F : X → EReal} (hF : HasBoundedSublevels F)
    (μ : ℝ) : Bornology.IsBounded (erealSublevelSet F μ) :=
  hF μ

/-- Boundedness of sublevel sets is upward-monotone in the functional. -/
theorem HasBoundedSublevels.mono_le {F G : X → EReal} (hF : HasBoundedSublevels F)
    (hle : ∀ x, F x ≤ G x) : HasBoundedSublevels G :=
  fun μ ↦ (hF μ).subset fun x hx ↦ (hle x).trans hx

/-- Adding a functional uniformly bounded below by a real constant `c` preserves boundedness of
sublevel sets. -/
theorem HasBoundedSublevels.add_of_coe_le {F G : X → EReal} (hF : HasBoundedSublevels F)
    {c : ℝ} (hc : ∀ x, (c : EReal) ≤ G x) :
    HasBoundedSublevels (fun x ↦ F x + G x) := by
  intro μ
  refine (hF (μ - c)).subset fun x hx ↦ ?_
  rw [mem_erealSublevelSet_iff] at hx ⊢
  have hGc : G x ≠ ⊥ := fun hbot ↦ EReal.coe_ne_bot c (le_bot_iff.1 ((hc x).trans_eq hbot))
  cases hFx : F x with
  | bot => exact bot_le
  | top =>
    rw [hFx, EReal.top_add_of_ne_bot hGc, top_le_iff] at hx
    exact absurd hx (EReal.coe_ne_top μ)
  | coe r =>
    have hsum : ((r + c : ℝ) : EReal) ≤ (μ : EReal) := by
      calc
        ((r + c : ℝ) : EReal) = (r : EReal) + (c : EReal) := EReal.coe_add r c
        _ ≤ F x + G x := add_le_add hFx.ge (hc x)
        _ ≤ (μ : EReal) := hx
    rw [EReal.coe_le_coe_iff] at hsum
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- Adding a nonnegative functional preserves boundedness of sublevel sets. -/
theorem HasBoundedSublevels.add_nonneg {F G : X → EReal} (hF : HasBoundedSublevels F)
    (hG : ∀ x, 0 ≤ G x) : HasBoundedSublevels (fun x ↦ F x + G x) :=
  hF.add_of_coe_le (c := 0) fun x ↦ by simpa only [EReal.coe_zero] using hG x

/-- Adding a characteristic indicator preserves boundedness of sublevel sets. -/
theorem HasBoundedSublevels.add_charIndicator {F : X → EReal} (hF : HasBoundedSublevels F)
    (S : Set X) : HasBoundedSublevels (fun x ↦ F x + VariationalAnalysis.charIndicator S x) :=
  hF.add_nonneg (VariationalAnalysis.charIndicator_nonneg S)

end BoundedSublevels

/-! ### Closedness, Compactness, and Global Attainment -/

section GlobalAttainment

/-- Every real sublevel set of a lower semicontinuous functional `F : X → EReal` is closed. -/
theorem isClosed_erealSublevelSet {X : Type*} [TopologicalSpace X] {F : X → EReal}
    (hF : LowerSemicontinuous F) (μ : ℝ) : IsClosed (erealSublevelSet F μ) := by
  rw [erealSublevelSet_def]
  exact hF.isClosed_preimage (μ : EReal)

/-- Every real sublevel set of a lower semicontinuous functional with bounded sublevel sets on a
proper pseudometric space is compact. -/
theorem isCompact_erealSublevelSet_of_properSpace {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {F : X → EReal} (hFlsc : LowerSemicontinuous F) (hFbdd : HasBoundedSublevels F) (μ : ℝ) :
    IsCompact (erealSublevelSet F μ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_erealSublevelSet hFlsc μ)
    (hFbdd.isBounded_erealSublevelSet μ)

/-- Every real sublevel set of a lower semicontinuous functional with bounded sublevel sets on a
finite-dimensional real normed space is compact. -/
theorem isCompact_erealSublevelSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {F : X → EReal} (hFlsc : LowerSemicontinuous F)
    (hFbdd : HasBoundedSublevels F) (μ : ℝ) :
    IsCompact (erealSublevelSet F μ) :=
  isCompact_erealSublevelSet_of_properSpace hFlsc hFbdd μ

/-- Sum of two lower semicontinuous `EReal`-valued functionals that never take `⊥` is lower
semicontinuous. -/
theorem lowerSemicontinuous_add_of_ne_bot {X : Type*} [TopologicalSpace X] {F G : X → EReal}
    (hFlsc : LowerSemicontinuous F) (hGlsc : LowerSemicontinuous G)
    (hFbot : ∀ x, F x ≠ ⊥) (hGbot : ∀ x, G x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ F x + G x) :=
  hFlsc.add' hGlsc fun x ↦ EReal.continuousAt_add (.inr (hGbot x)) (.inl (hFbot x))

/-- Global minimizer attainment on a proper pseudometric space for a proper, lower semicontinuous
functional with bounded sublevel sets. -/
theorem exists_isMinOn_of_properSpace {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {F : X → EReal} (hFprop : IsProperEReal F) (hFlsc : LowerSemicontinuous F)
    (hFbdd : HasBoundedSublevels F) :
    ∃ x₀, IsMinOn F Set.univ x₀ :=
  hFlsc.exists_isMinOn_of_isCompact_sublevel
    (fun μ ↦ isCompact_erealSublevelSet_of_properSpace hFlsc hFbdd μ) hFprop.exists_lt_top

/-- Global Weierstrass minimizer attainment on a finite-dimensional real normed space for a proper,
lower semicontinuous functional with bounded sublevel sets. -/
theorem exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → EReal} (hFprop : IsProperEReal F) (hFlsc : LowerSemicontinuous F)
    (hFbdd : HasBoundedSublevels F) :
    ∃ x₀, IsMinOn F Set.univ x₀ :=
  exists_isMinOn_of_properSpace hFprop hFlsc hFbdd

/-- Global Weierstrass minimizer attainment producing a point in `effectiveDomain F` with finite
optimal value. -/
theorem exists_isMinOn_mem_effectiveDomain
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → EReal} (hFprop : IsProperEReal F) (hFlsc : LowerSemicontinuous F)
    (hFbdd : HasBoundedSublevels F) :
    ∃ x₀ ∈ effectiveDomain F, F x₀ ≠ ⊥ ∧ IsMinOn F Set.univ x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels
    hFprop hFlsc hFbdd
  obtain ⟨x₁, hx₁⟩ := hFprop.exists_lt_top
  exact ⟨x₀, (hx₀ (mem_univ x₁)).trans_lt hx₁, hFprop.ne_bot x₀, hx₀⟩

/-- Constrained minimizer attainment on a closed subset `S` of a finite-dimensional real normed
space via `VariationalAnalysis.charIndicator`. -/
theorem exists_isMinOn_add_charIndicator_of_isClosed
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → EReal} {S : Set X} (hS : IsClosed S) (hFprop : IsProperEReal F)
    (hFlsc : LowerSemicontinuous F) (hFbdd : HasBoundedSublevels F)
    (hne : (effectiveDomain F ∩ S).Nonempty) :
    ∃ x₀ ∈ S, x₀ ∈ effectiveDomain F ∧ F x₀ ≠ ⊥ ∧ IsMinOn F S x₀ ∧
      IsMinOn (fun x ↦ F x + VariationalAnalysis.charIndicator S x) Set.univ x₀ := by
  let F_S : X → EReal := fun x ↦ F x + VariationalAnalysis.charIndicator S x
  have hF_S_prop : IsProperEReal F_S := hFprop.add_charIndicator hne
  have hF_S_lsc : LowerSemicontinuous F_S :=
    lowerSemicontinuous_add_of_ne_bot hFlsc
      (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hS)
      hFprop.ne_bot (VariationalAnalysis.charIndicator_ne_bot S)
  have hF_S_bdd : HasBoundedSublevels F_S := hFbdd.add_charIndicator S
  obtain ⟨x₀, hx₀_dom, _, hx₀_min⟩ :=
    exists_isMinOn_mem_effectiveDomain hF_S_prop hF_S_lsc hF_S_bdd
  have hx₀S : x₀ ∈ S := by
    by_contra hnot
    rw [mem_effectiveDomain_iff] at hx₀_dom
    simp only [F_S, VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (hFprop.ne_bot x₀), lt_self_iff_false] at hx₀_dom
  have hx₀F_dom : x₀ ∈ effectiveDomain F := by
    simpa only [F_S, mem_effectiveDomain_iff, VariationalAnalysis.charIndicator_of_mem hx₀S,
      add_zero] using hx₀_dom
  rw [isMinOn_iff] at hx₀_min
  refine ⟨x₀, hx₀S, hx₀F_dom, hFprop.ne_bot x₀, ?_, hx₀_min⟩
  rw [isMinOn_iff]
  intro y hyS
  have hle := hx₀_min y (mem_univ y)
  simpa only [F_S, VariationalAnalysis.charIndicator_of_mem hx₀S,
    VariationalAnalysis.charIndicator_of_mem hyS, add_zero] using hle

end GlobalAttainment

/-! ### Block Lifting and Block-Slice Attainment -/

section BlockLift

/-- The linear embedding of the `i`-th coordinate block `E i` into the product `∀ j, E j`,
defined as `LinearMap.single ℝ E i`. -/
def blockLift {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] (i : ι) :
    E i →ₗ[ℝ] (∀ j, E j) :=
  LinearMap.single ℝ E i

/-- Definitional equality unfolding `Optimization.blockLift`. -/
theorem blockLift_def {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] (i : ι) :
    blockLift E i = LinearMap.single ℝ E i :=
  rfl

/-- Evaluation of `Optimization.blockLift` yields `Pi.single`. -/
@[simp, grind =]
theorem blockLift_apply {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] (i : ι) (y : E i) :
    blockLift E i y = Pi.single i y :=
  rfl

/-- Evaluating `Optimization.blockLift E i y` at coordinate `i` yields `y`. -/
theorem blockLift_apply_same {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] (i : ι) (y : E i) :
    blockLift E i y i = y :=
  Pi.single_eq_same i y

/-- Evaluating `Optimization.blockLift E i y` at coordinate `j ≠ i` yields `0`. -/
theorem blockLift_apply_of_ne {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] {i j : ι} (hji : j ≠ i) (y : E i) :
    blockLift E i y j = 0 :=
  Pi.single_eq_of_ne hji y

/-- Replacing the `i`-th block of `xBar` via `Optimization.blockLift` coincides with
`Function.update xBar i y`. -/
theorem add_blockLift_sub_eq_update {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (xBar : ∀ j, E j) (i : ι) (y : E i) :
    xBar + blockLift E i (y - xBar i) = Function.update xBar i y := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- Continuous linear lift of the `i`-th coordinate block `E i` into `∀ j, E j`. -/
def blockLiftCLM {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) :
    E i →L[ℝ] (∀ j, E j) where
  toLinearMap := blockLift E i
  cont := continuous_single i

/-- Definitional equality unfolding `Optimization.blockLiftCLM`. -/
theorem blockLiftCLM_def {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) :
    (blockLiftCLM E i : E i → ∀ j, E j) = blockLift E i :=
  rfl

/-- Evaluation of `Optimization.blockLiftCLM` yields `Pi.single`. -/
@[simp, grind =]
theorem blockLiftCLM_apply {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) (y : E i) :
    blockLiftCLM E i y = Pi.single i y :=
  rfl

/-- The underlying linear map of `Optimization.blockLiftCLM` is `Optimization.blockLift`. -/
theorem toLinearMap_blockLiftCLM {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) :
    (blockLiftCLM E i).toLinearMap = blockLift E i :=
  rfl

/-- `Optimization.blockLiftCLM` preserves norms. -/
theorem norm_blockLiftCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) (y : E i) :
    ‖blockLiftCLM E i y‖ = ‖y‖ :=
  Pi.norm_single y

/-- Replacing the `i`-th block of `xBar` via `Optimization.blockLiftCLM` coincides with
`Function.update xBar i y`. -/
theorem add_blockLiftCLM_sub_eq_update {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (xBar : ∀ j, E j) (i : ι) (y : E i) :
    xBar + blockLiftCLM E i (y - xBar i) = Function.update xBar i y :=
  add_blockLift_sub_eq_update xBar i y

end BlockLift

section BlockSliceAttainment

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}

/-- Properness passes to every block slice anchored at `xBar ∈ effectiveDomain F`. -/
theorem IsProperEReal.blockSlice [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {F : (∀ j, E j) → EReal} (hF : IsProperEReal F) {xBar : ∀ j, E j}
    (hxBar : xBar ∈ effectiveDomain F) (i : ι) :
    IsProperEReal (fun y ↦ F (xBar + blockLift E i (y - xBar i))) := by
  rw [mem_effectiveDomain_iff] at hxBar
  refine ⟨fun y ↦ hF.ne_bot _, xBar i, ?_⟩
  simpa only [sub_self, map_zero, add_zero] using hxBar

/-- Properness passes to every `Function.update` block slice anchored at
`xBar ∈ effectiveDomain F`. -/
theorem IsProperEReal.blockSlice_update {F : (∀ j, E j) → EReal} (hF : IsProperEReal F)
    {xBar : ∀ j, E j} (hxBar : xBar ∈ effectiveDomain F) (i : ι) :
    IsProperEReal (fun y ↦ F (Function.update xBar i y)) := by
  rw [mem_effectiveDomain_iff] at hxBar
  refine ⟨fun y ↦ hF.ne_bot _, xBar i, ?_⟩
  simpa only [Function.update_eq_self] using hxBar

/-- Lower semicontinuity passes to every `Function.update` block slice. -/
theorem lowerSemicontinuous_blockSlice_update [∀ i, TopologicalSpace (E i)]
    {F : (∀ j, E j) → EReal} (hF : LowerSemicontinuous F) (xBar : ∀ j, E j) (i : ι) :
    LowerSemicontinuous (fun y ↦ F (Function.update xBar i y)) :=
  hF.comp (continuous_const.update i continuous_id)

/-- Lower semicontinuity passes to every `Optimization.blockLift` block slice. -/
theorem lowerSemicontinuous_blockSlice [∀ i, TopologicalSpace (E i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {F : (∀ j, E j) → EReal} (hF : LowerSemicontinuous F) (xBar : ∀ j, E j) (i : ι) :
    LowerSemicontinuous (fun y ↦ F (xBar + blockLift E i (y - xBar i))) := by
  simpa only [add_blockLift_sub_eq_update] using lowerSemicontinuous_blockSlice_update hF xBar i

/-- Boundedness of sublevel sets passes to every `Function.update` block slice. -/
theorem HasBoundedSublevels.blockSlice_update [Finite ι] [∀ i, SeminormedAddCommGroup (E i)]
    {F : (∀ j, E j) → EReal} (hF : HasBoundedSublevels F) (xBar : ∀ j, E j) (i : ι) :
    HasBoundedSublevels (fun y ↦ F (Function.update xBar i y)) := by
  cases nonempty_fintype ι
  intro μ
  obtain ⟨R, hR⟩ := (hF.isBounded_erealSublevelSet μ).subset_closedBall 0
  refine Metric.isBounded_iff_subset_closedBall (0 : E i) |>.2 ⟨R, fun y hy ↦ ?_⟩
  have hmem : Function.update xBar i y ∈ erealSublevelSet F μ := hy
  have hball := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢
  calc
    ‖y‖ = ‖Function.update xBar i y i‖ := by rw [Function.update_self]
    _ ≤ ‖Function.update xBar i y‖ := norm_le_pi_norm _ i
    _ ≤ R := hball

/-- Boundedness of sublevel sets passes to every `Optimization.blockLift` block slice. -/
theorem HasBoundedSublevels.blockSlice [Finite ι] [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] {F : (∀ j, E j) → EReal} (hF : HasBoundedSublevels F)
    (xBar : ∀ j, E j) (i : ι) :
    HasBoundedSublevels (fun y ↦ F (xBar + blockLift E i (y - xBar i))) := by
  simpa only [add_blockLift_sub_eq_update] using hF.blockSlice_update xBar i

/-- Block-slice regularity and minimizer attainment for `Optimization.blockLift` slices on a
finite product of finite-dimensional real normed spaces. -/
theorem exists_isMinOn_blockSlice [Finite ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {F : (∀ j, E j) → EReal} (hFprop : IsProperEReal F) (hFlsc : LowerSemicontinuous F)
    (hFbdd : HasBoundedSublevels F) {xBar : ∀ j, E j} (hxBar : xBar ∈ effectiveDomain F)
    (i : ι) :
    IsProperEReal (fun y ↦ F (xBar + blockLift E i (y - xBar i))) ∧
      LowerSemicontinuous (fun y ↦ F (xBar + blockLift E i (y - xBar i))) ∧
      HasBoundedSublevels (fun y ↦ F (xBar + blockLift E i (y - xBar i))) ∧
      ∃ yStar : E i, IsMinOn (fun y ↦ F (xBar + blockLift E i (y - xBar i))) Set.univ yStar := by
  have hprop := hFprop.blockSlice hxBar i
  have hlsc := lowerSemicontinuous_blockSlice hFlsc xBar i
  have hbdd := hFbdd.blockSlice xBar i
  exact ⟨hprop, hlsc, hbdd,
    exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels hprop hlsc hbdd⟩

/-- Block-slice regularity and minimizer attainment for `Function.update` slices on a finite
product of finite-dimensional real normed spaces. -/
theorem exists_isMinOn_blockSlice_update [Finite ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {F : (∀ j, E j) → EReal} (hFprop : IsProperEReal F) (hFlsc : LowerSemicontinuous F)
    (hFbdd : HasBoundedSublevels F) {xBar : ∀ j, E j} (hxBar : xBar ∈ effectiveDomain F)
    (i : ι) :
    IsProperEReal (fun y ↦ F (Function.update xBar i y)) ∧
      LowerSemicontinuous (fun y ↦ F (Function.update xBar i y)) ∧
      HasBoundedSublevels (fun y ↦ F (Function.update xBar i y)) ∧
      ∃ yStar : E i, IsMinOn (fun y ↦ F (Function.update xBar i y)) Set.univ yStar := by
  simpa only [← add_blockLift_sub_eq_update xBar i] using
    exists_isMinOn_blockSlice hFprop hFlsc hFbdd hxBar i

/-- Constrained block-slice attainment over closed product constraints `Set.pi Set.univ X` via
`F + VariationalAnalysis.charIndicator (Set.pi Set.univ X)`. -/
theorem exists_isMinOn_blockSlice_update_constrained [Finite ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {F : (∀ j, E j) → EReal} {X : ∀ j, Set (E j)} (hX : ∀ j, IsClosed (X j))
    (hFprop : IsProperEReal F) (hFlsc : LowerSemicontinuous F) (hFbdd : HasBoundedSublevels F)
    {xBar : ∀ j, E j} (hxBar_dom : xBar ∈ effectiveDomain F) (hxBar_mem : xBar ∈ Set.pi Set.univ X)
    (i : ι) :
    ∃ yStar ∈ X i,
      IsMinOn (fun y ↦ F (Function.update xBar i y)) (X i) yStar ∧
      IsMinOn (fun y ↦ F (Function.update xBar i y) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X) (Function.update xBar i y))
        Set.univ yStar := by
  let S : Set (∀ j, E j) := Set.pi Set.univ X
  let F_S : (∀ j, E j) → EReal := fun z ↦ F z + VariationalAnalysis.charIndicator S z
  have hS_closed : IsClosed S := isClosed_set_pi fun j _ ↦ hX j
  have hF_S_prop : IsProperEReal F_S := hFprop.add_charIndicator ⟨xBar, hxBar_dom, hxBar_mem⟩
  have hF_S_lsc : LowerSemicontinuous F_S :=
    lowerSemicontinuous_add_of_ne_bot hFlsc
      (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hS_closed)
      hFprop.ne_bot (VariationalAnalysis.charIndicator_ne_bot S)
  have hF_S_bdd : HasBoundedSublevels F_S := hFbdd.add_charIndicator S
  have hxBar_S : xBar ∈ effectiveDomain F_S := by
    rw [mem_effectiveDomain_iff] at hxBar_dom ⊢
    dsimp only [F_S]
    rw [VariationalAnalysis.charIndicator_of_mem hxBar_mem, add_zero]
    exact hxBar_dom
  obtain ⟨-, -, -, yStar, hyStar_min⟩ :=
    exists_isMinOn_blockSlice_update hF_S_prop hF_S_lsc hF_S_bdd hxBar_S i
  have hupd_mem : Function.update xBar i yStar ∈ S := by
    by_contra hnot
    have hle : F_S (Function.update xBar i yStar) ≤ F_S (Function.update xBar i (xBar i)) :=
      hyStar_min (mem_univ (xBar i))
    rw [Function.update_eq_self] at hle
    have htop : F_S (Function.update xBar i yStar) = ⊤ := by
      simp only [F_S, VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (hFprop.ne_bot _)]
    rw [htop, top_le_iff] at hle
    exact hxBar_S.ne hle
  have hyStar_Xi : yStar ∈ X i := by
    simpa only [Function.update_self] using hupd_mem i (mem_univ i)
  rw [isMinOn_iff] at hyStar_min
  refine ⟨yStar, hyStar_Xi, ?_, hyStar_min⟩
  rw [isMinOn_iff]
  intro y hyXi
  have hy_mem : Function.update xBar i y ∈ S := by
    intro j _
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hyXi
    · simpa only [Function.update_of_ne hji] using hxBar_mem j (mem_univ j)
  have hle := hyStar_min y (mem_univ y)
  simpa only [F_S, VariationalAnalysis.charIndicator_of_mem hupd_mem,
    VariationalAnalysis.charIndicator_of_mem hy_mem, add_zero] using hle

/-- Constrained block-slice attainment in `Optimization.blockLift` coordinates. -/
theorem exists_isMinOn_blockSlice_constrained [Finite ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {F : (∀ j, E j) → EReal} {X : ∀ j, Set (E j)} (hX : ∀ j, IsClosed (X j))
    (hFprop : IsProperEReal F) (hFlsc : LowerSemicontinuous F) (hFbdd : HasBoundedSublevels F)
    {xBar : ∀ j, E j} (hxBar_dom : xBar ∈ effectiveDomain F) (hxBar_mem : xBar ∈ Set.pi Set.univ X)
    (i : ι) :
    ∃ yStar ∈ X i,
      IsMinOn (fun y ↦ F (xBar + blockLift E i (y - xBar i))) (X i) yStar ∧
      IsMinOn (fun y ↦ F (xBar + blockLift E i (y - xBar i)) +
        VariationalAnalysis.charIndicator (Set.pi Set.univ X)
          (xBar + blockLift E i (y - xBar i))) Set.univ yStar := by
  simpa only [add_blockLift_sub_eq_update] using
    exists_isMinOn_blockSlice_update_constrained hX hFprop hFlsc hFbdd hxBar_dom hxBar_mem i

end BlockSliceAttainment

/-! ### Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Sharpness witness for boundedness of sublevel sets: `x ↦ (Real.exp x : EReal)` is proper and
lower semicontinuous on `ℝ`, yet has unbounded sublevels and attains no global minimum. -/
theorem exists_proper_lsc_not_boundedSublevels_not_isMinOn :
    ∃ F : ℝ → EReal,
      IsProperEReal F ∧ LowerSemicontinuous F ∧ ¬ HasBoundedSublevels F ∧
        ¬ ∃ x₀, IsMinOn F Set.univ x₀ := by
  let F : ℝ → EReal := fun x ↦ (Real.exp x : EReal)
  refine ⟨F, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_lt_top _⟩, ?_, ?_, ?_⟩
  · exact continuous_coe_real_ereal.comp Real.continuous_exp |>.lowerSemicontinuous
  · intro hbdd
    obtain ⟨R, hR⟩ := (hbdd.isBounded_erealSublevelSet 1).subset_closedBall 0
    have hmem : -(max R 0 + 1) ∈ erealSublevelSet F 1 := by
      rw [mem_erealSublevelSet_iff, EReal.coe_le_coe_iff]
      exact Real.exp_le_one_iff.2 (by linarith [le_max_right R 0])
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by linarith [le_max_right R 0])] at hball
    linarith [le_max_left R 0]
  · rintro ⟨x₀, hx₀⟩
    rw [isMinOn_iff] at hx₀
    have hle : Real.exp x₀ ≤ Real.exp (x₀ - 1) :=
      EReal.coe_le_coe_iff.1 (hx₀ (x₀ - 1) (mem_univ _))
    exact (Real.exp_lt_exp.2 (sub_one_lt x₀)).not_ge hle

/-- Sharpness witness for lower semicontinuity: the step-jump function equal to `1` at `0` and
`|x|` elsewhere is proper with bounded sublevel sets on `ℝ`, yet fails lower semicontinuity and
attains no global minimum. -/
theorem exists_proper_boundedSublevels_not_lsc_not_isMinOn :
    ∃ F : ℝ → EReal,
      IsProperEReal F ∧ HasBoundedSublevels F ∧ ¬ LowerSemicontinuous F ∧
        ¬ ∃ x₀, IsMinOn F Set.univ x₀ := by
  classical
  let F : ℝ → EReal := fun x ↦ if x = 0 then (1 : EReal) else ((|x| : ℝ) : EReal)
  have hF_bot : ∀ x, F x ≠ ⊥ := fun x ↦ by
    by_cases hx : x = 0
    · simp only [F, hx, ↓reduceIte, ← EReal.coe_one]
      exact EReal.coe_ne_bot 1
    · simp [F, hx, EReal.coe_ne_bot]
  have hF_prop : IsProperEReal F := ⟨hF_bot, 0, by simp [F, ← EReal.coe_one, EReal.coe_lt_top]⟩
  have hF_bdd : HasBoundedSublevels F := by
    intro μ
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.2 ⟨max μ 0, fun x hx ↦ ?_⟩
    rw [mem_erealSublevelSet_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp only [F, hx0, ↓reduceIte, EReal.coe_le_coe_iff] at hx
      exact hx.trans (le_max_left _ _)
  have hnot_min : ¬ ∃ x₀, IsMinOn F Set.univ x₀ := by
    rintro ⟨x₀, hx₀⟩
    rw [isMinOn_iff] at hx₀
    by_cases h0 : x₀ = 0
    · have hle := hx₀ (1 / 2 : ℝ) (mem_univ _)
      have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      simp only [F, h0, ↓reduceIte, hhalf_ne,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← EReal.coe_one, EReal.coe_le_coe_iff] at hle
      norm_num at hle
    · have hhalf : x₀ / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
      have hle := hx₀ (x₀ / 2) (mem_univ _)
      simp only [F, h0, hhalf, ↓reduceIte, EReal.coe_le_coe_iff, abs_div, abs_two] at hle
      have hpos : 0 < |x₀| := abs_pos.2 h0
      linarith
  have hnot_lsc : ¬ LowerSemicontinuous F := fun hlsc ↦
    hnot_min (exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels hF_prop hlsc hF_bdd)
  exact ⟨F, hF_prop, hF_bdd, hnot_lsc, hnot_min⟩

/-- Positive coercive witness on `ℝ`: `x ↦ (x ^ 2 : EReal)` is proper, lower semicontinuous, and
has bounded sublevel sets, attaining its unique global minimum at `0`. -/
theorem exists_proper_lsc_boundedSublevels_isMinOn :
    ∃ F : ℝ → EReal,
      IsProperEReal F ∧ LowerSemicontinuous F ∧ HasBoundedSublevels F ∧
        IsMinOn F Set.univ 0 := by
  let F : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  refine ⟨F, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_lt_top _⟩, ?_, ?_, ?_⟩
  · exact continuous_coe_real_ereal.comp (continuous_pow 2) |>.lowerSemicontinuous
  · intro μ
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.2
      ⟨max μ 1, fun x hx ↦ ?_⟩
    rw [mem_erealSublevelSet_iff] at hx
    dsimp only [F] at hx
    rw [EReal.coe_le_coe_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_cases h1 : |x| ≤ 1
    · exact h1.trans (le_max_right _ _)
    · push Not at h1
      have hx_le : |x| ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      exact (hx_le.trans hx).trans (le_max_left _ _)
  · rw [isMinOn_iff]
    intro x _
    simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, EReal.coe_zero,
      EReal.coe_nonneg]
    exact sq_nonneg x

end Witnesses

end Optimization
