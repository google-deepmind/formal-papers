module

public import PaperLib.Analysis.Holder.PreciselyHolder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Topology.MetricSpace.Holder

/-!
# Test Curves and Strong Nowhere Differentiability

Unit-speed $C^1$ curves and $C^{1,\gamma}$ test curves in real normed spaces, strong nowhere
differentiability along $C^{1,\gamma}$ test curves in Euclidean spaces, non-differentiability of
separated coordinate sums of precisely $C^{0,\alpha_j}$ functions, and open conjectures on
nowhere differentiability along general unit-speed $C^1$ curves.

All declarations in this module are proved using only standard Lean axioms.

## Main declarations

- **Unit-speed $C^1$ curves and $C^{1,\gamma}$ test curves**:
  `Analysis.IsUnitSpeedC1CurveOn`, `Analysis.IsTestCurveWithOn`, `Analysis.IsTestCurveOn`,
  `EuclideanSpace.unitLineCurve`, `EuclideanSpace.isTestCurveOn_unitLineCurve`.
- **Strong nowhere differentiability**:
  `EuclideanSpace.IsStronglyNowhereDiffOn`, `EuclideanSpace.IsStronglyNowhereDiffOnFun`,
  `ContinuousMap.IsStronglyNowhereDiffOn`, `EuclideanSpace.isStronglyNowhereDiffOn_restrict_iff`,
  `ContinuousMap.isStronglyNowhereDiffOn_iff_extend`,
  `EuclideanSpace.IsStronglyNowhereDiffOn.not_differentiableAt_line`,
  `EuclideanSpace.IsStronglyNowhereDiffOn.not_differentiableAt`.
- **Separated coordinate sums of precisely Hölder functions**:
  `EuclideanSpace.continuous_sum_of_isPreciselyHolderAt`,
  `EuclideanSpace.continuous_sum_of_isPreciselyHolder`,
  `EuclideanSpace.isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn`,
  `EuclideanSpace.isPreciselyHolderAt_sum_comp_of_isPreciselyHolder`,
  `EuclideanSpace.not_differentiableAt_sum_comp_of_isTestCurveWithOn`,
  `EuclideanSpace.not_differentiableAt_sum_comp_of_isPreciselyHolder`.
- **Open conjectures**:
  `EuclideanSpace.GirardiHowardConjectureOne`, `EuclideanSpace.GirardiHowardConjectureTwo`.

## References

* Maria Girardi, Ralph Howard, *Continuous nowhere differentiable multivariate functions*,
  arXiv:2510.13061 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

section Curves

namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b a' b' γ s₀ : ℝ} {c : ℝ → E}

/-- A curve `c : ℝ → E` in a real normed space is a unit-speed `C^1` curve on `[a, b]` if
`a < b`, `c` is `C^1` on `Icc a b`, and `‖derivWithin c (Icc a b) s‖ = 1` for all `s ∈ Icc a b`. -/
@[expose] def IsUnitSpeedC1CurveOn (a b : ℝ) (c : ℝ → E) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 c (Icc a b) ∧ ∀ s ∈ Icc a b, ‖derivWithin c (Icc a b) s‖ = 1

/-- Definitional unfolding of `Analysis.IsUnitSpeedC1CurveOn`. -/
theorem isUnitSpeedC1CurveOn_def :
    IsUnitSpeedC1CurveOn a b c =
      (a < b ∧ ContDiffOn ℝ 1 c (Icc a b) ∧
        ∀ s ∈ Icc a b, ‖derivWithin c (Icc a b) s‖ = 1) := rfl

/-- Characterization of `Analysis.IsUnitSpeedC1CurveOn`. -/
@[grind =]
theorem isUnitSpeedC1CurveOn_iff :
    IsUnitSpeedC1CurveOn a b c ↔
      a < b ∧ ContDiffOn ℝ 1 c (Icc a b) ∧
        ∀ s ∈ Icc a b, ‖derivWithin c (Icc a b) s‖ = 1 := Iff.rfl

/-- Characterization of `Analysis.IsUnitSpeedC1CurveOn` via existence of a continuous unit-norm
derivative field on `Icc a b`. -/
theorem isUnitSpeedC1CurveOn_iff_exists_deriv :
    IsUnitSpeedC1CurveOn a b c ↔
      a < b ∧ ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
        (∀ s ∈ Icc a b, HasDerivWithinAt c (v s) (Icc a b) s) ∧
        ∀ s ∈ Icc a b, ‖v s‖ = 1 := by
  constructor
  · rintro ⟨hab, hc1, hunit⟩
    refine ⟨hab, derivWithin c (Icc a b), ?_, ?_, hunit⟩
    · exact hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    · intro s hs
      have hdiff : DifferentiableOn ℝ c (Icc a b) :=
        ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hc1).1
      exact (hdiff s hs).hasDerivWithinAt
  · rintro ⟨hab, v, hv_cont, hderiv, hunit⟩
    refine ⟨hab, ?_, ?_⟩
    · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
      refine ⟨fun s hs ↦ (hderiv s hs).differentiableWithinAt, ?_⟩
      refine hv_cont.congr fun s hs ↦ ?_
      exact (hderiv s hs).derivWithin (uniqueDiffOn_Icc hab s hs)
    · intro s hs
      rw [(hderiv s hs).derivWithin (uniqueDiffOn_Icc hab s hs)]
      exact hunit s hs

/-- A unit-speed `C^1` curve on `[a, b]` satisfies `a < b`. -/
theorem IsUnitSpeedC1CurveOn.lt (hc : IsUnitSpeedC1CurveOn a b c) : a < b := hc.1

/-- A unit-speed `C^1` curve on `[a, b]` is `ContDiffOn ℝ 1` on `Icc a b`. -/
theorem IsUnitSpeedC1CurveOn.contDiffOn (hc : IsUnitSpeedC1CurveOn a b c) :
    ContDiffOn ℝ 1 c (Icc a b) := hc.2.1

/-- A unit-speed `C^1` curve on `[a, b]` is differentiable on `Icc a b`. -/
theorem IsUnitSpeedC1CurveOn.differentiableOn (hc : IsUnitSpeedC1CurveOn a b c) :
    DifferentiableOn ℝ c (Icc a b) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hc.1)).1 hc.2.1).1

/-- A unit-speed `C^1` curve on `[a, b]` is continuous on `Icc a b`. -/
theorem IsUnitSpeedC1CurveOn.continuousOn (hc : IsUnitSpeedC1CurveOn a b c) :
    ContinuousOn c (Icc a b) := hc.2.1.continuousOn

/-- The within-interval derivative of a unit-speed `C^1` curve on `[a, b]` is continuous on
`Icc a b`. -/
theorem IsUnitSpeedC1CurveOn.continuousOn_derivWithin (hc : IsUnitSpeedC1CurveOn a b c) :
    ContinuousOn (derivWithin c (Icc a b)) (Icc a b) :=
  hc.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc hc.1) le_rfl

/-- At every point of `Icc a b`, the within-interval derivative of a unit-speed `C^1` curve has
unit norm. -/
theorem IsUnitSpeedC1CurveOn.norm_derivWithin_eq_one (hc : IsUnitSpeedC1CurveOn a b c)
    {s : ℝ} (hs : s ∈ Icc a b) : ‖derivWithin c (Icc a b) s‖ = 1 :=
  hc.2.2 s hs

/-- At every point of `Icc a b`, a unit-speed `C^1` curve has `derivWithin c (Icc a b) s` as its
derivative within `Icc a b`. -/
theorem IsUnitSpeedC1CurveOn.hasDerivWithinAt (hc : IsUnitSpeedC1CurveOn a b c)
    {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt c (derivWithin c (Icc a b) s) (Icc a b) s :=
  (hc.differentiableOn s hs).hasDerivWithinAt

/-- At every interior point `s ∈ Ioo a b`, a unit-speed `C^1` curve is differentiable with
derivative `derivWithin c (Icc a b) s`. -/
theorem IsUnitSpeedC1CurveOn.hasDerivAt_of_mem_Ioo (hc : IsUnitSpeedC1CurveOn a b c)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt c (derivWithin c (Icc a b) s) s :=
  (hc.hasDerivWithinAt (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- At every interior point `s ∈ Ioo a b`, the ordinary derivative of a unit-speed `C^1` curve
has unit norm. -/
theorem IsUnitSpeedC1CurveOn.norm_deriv_eq_one_of_mem_Ioo (hc : IsUnitSpeedC1CurveOn a b c)
    {s : ℝ} (hs : s ∈ Ioo a b) : ‖deriv c s‖ = 1 := by
  rw [(hc.hasDerivAt_of_mem_Ioo hs).deriv]
  exact hc.norm_derivWithin_eq_one (Ioo_subset_Icc_self hs)

/-- Restricting a unit-speed `C^1` curve on `[a, b]` to a nondegenerate subinterval
`[a', b'] ⊆ [a, b]` yields a unit-speed `C^1` curve on `[a', b']`. -/
theorem IsUnitSpeedC1CurveOn.mono_Icc (hc : IsUnitSpeedC1CurveOn a b c)
    (ha'b' : a' < b') (hsub : Icc a' b' ⊆ Icc a b) :
    IsUnitSpeedC1CurveOn a' b' c := by
  refine ⟨ha'b', hc.2.1.mono hsub, fun s hs ↦ ?_⟩
  rw [derivWithin_subset hsub (uniqueDiffOn_Icc ha'b' s hs) (hc.differentiableOn s (hsub hs))]
  exact hc.2.2 s (hsub hs)

/-- Formula for the within-interval derivative of a shifted unit-speed `C^1` curve
`t ↦ c (t + s₀)` on `[a', b']` when `[a' + s₀, b' + s₀] ⊆ [a, b]`. -/
theorem IsUnitSpeedC1CurveOn.derivWithin_comp_add (hc : IsUnitSpeedC1CurveOn a b c)
    (ha'b' : a' < b') (hsub : Icc (a' + s₀) (b' + s₀) ⊆ Icc a b)
    {t : ℝ} (ht : t ∈ Icc a' b') :
    derivWithin (fun u ↦ c (u + s₀)) (Icc a' b') t = derivWithin c (Icc a b) (t + s₀) := by
  have hmaps : MapsTo (· + s₀) (Icc a' b') (Icc a b) :=
    fun u hu ↦ hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hadd : HasDerivWithinAt (fun u : ℝ ↦ u + s₀) 1 (Icc a' b') t :=
    ((hasDerivAt_id t).add_const s₀).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun u ↦ c (u + s₀))
      ((1 : ℝ) • derivWithin c (Icc a b) (t + s₀)) (Icc a' b') t :=
    (hc.hasDerivWithinAt (hmaps ht)).scomp t hadd hmaps
  rw [one_smul] at hcomp
  exact hcomp.derivWithin (uniqueDiffOn_Icc ha'b' t ht)

/-- Shifting a unit-speed `C^1` curve by `s₀` produces a unit-speed `C^1` curve on `[a', b']`
whenever `a' < b'` and `[a' + s₀, b' + s₀] ⊆ [a, b]`. -/
theorem IsUnitSpeedC1CurveOn.comp_add (hc : IsUnitSpeedC1CurveOn a b c)
    (ha'b' : a' < b') (hsub : Icc (a' + s₀) (b' + s₀) ⊆ Icc a b) :
    IsUnitSpeedC1CurveOn a' b' (fun t ↦ c (t + s₀)) := by
  have hmaps : MapsTo (· + s₀) (Icc a' b') (Icc a b) :=
    fun u hu ↦ hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨ha'b', hc.2.1.comp (contDiff_id.add contDiff_const).contDiffOn hmaps, fun t ht ↦ ?_⟩
  rw [hc.derivWithin_comp_add ha'b' hsub ht]
  exact hc.2.2 (t + s₀) (hmaps ht)

/-- A curve `c : ℝ → E` is a `C^{1,γ}` test curve on `[a, b]` if `γ ∈ (0, 1]`, `c` is a
unit-speed `C^1` curve on `[a, b]`, and `derivWithin c (Icc a b)` satisfies a `γ`-Hölder bound on
`Icc a b` with some nonnegative constant `ρ`. -/
@[expose] def IsTestCurveWithOn (γ a b : ℝ) (c : ℝ → E) : Prop :=
  γ ∈ Ioc 0 1 ∧ IsUnitSpeedC1CurveOn a b c ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
      ‖derivWithin c (Icc a b) s₂ - derivWithin c (Icc a b) s₁‖ ≤ ρ * |s₂ - s₁| ^ γ

/-- Definitional unfolding of `Analysis.IsTestCurveWithOn`. -/
theorem isTestCurveWithOn_def :
    IsTestCurveWithOn γ a b c =
      (γ ∈ Ioc 0 1 ∧ IsUnitSpeedC1CurveOn a b c ∧
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
          ‖derivWithin c (Icc a b) s₂ - derivWithin c (Icc a b) s₁‖ ≤ ρ * |s₂ - s₁| ^ γ) := rfl

/-- Characterization of `Analysis.IsTestCurveWithOn`. -/
@[grind =]
theorem isTestCurveWithOn_iff :
    IsTestCurveWithOn γ a b c ↔
      γ ∈ Ioc 0 1 ∧ IsUnitSpeedC1CurveOn a b c ∧
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
          ‖derivWithin c (Icc a b) s₂ - derivWithin c (Icc a b) s₁‖ ≤
            ρ * |s₂ - s₁| ^ γ := Iff.rfl

/-- Equivalence between `Analysis.IsTestCurveWithOn` and a `HolderOnWith` bound on the
within-interval derivative `derivWithin c (Icc a b)`. -/
theorem isTestCurveWithOn_iff_holderOnWith :
    IsTestCurveWithOn γ a b c ↔
      γ ∈ Ioc 0 1 ∧ IsUnitSpeedC1CurveOn a b c ∧
        ∃ ρ : ℝ≥0, HolderOnWith ρ γ.toNNReal (derivWithin c (Icc a b)) (Icc a b) := by
  constructor
  · rintro ⟨hγ, hc, ρ, hρ, hbound⟩
    refine ⟨hγ, hc, ρ.toNNReal, HolderOnWith.of_dist_le fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal ρ hρ,
      Real.coe_toNNReal γ hγ.1.le]
    exact hbound s₂ hs₂ s₁ hs₁
  · rintro ⟨hγ, hc, ρ, hhold⟩
    refine ⟨hγ, hc, ρ, ρ.coe_nonneg, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hdist := hhold.dist_le hs₂ hs₁
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal γ hγ.1.le] at hdist
    exact hdist

/-- A `C^{1,γ}` test curve on `[a, b]` is a unit-speed `C^1` curve on `[a, b]`. -/
theorem IsTestCurveWithOn.isUnitSpeedC1CurveOn (hc : IsTestCurveWithOn γ a b c) :
    IsUnitSpeedC1CurveOn a b c := hc.2.1

/-- The Hölder exponent `γ` of a `C^{1,γ}` test curve lies in `Ioc 0 1`. -/
theorem IsTestCurveWithOn.γ_mem_Ioc (hc : IsTestCurveWithOn γ a b c) : γ ∈ Ioc 0 1 := hc.1

/-- The Hölder exponent `γ` of a `C^{1,γ}` test curve is positive. -/
theorem IsTestCurveWithOn.γ_pos (hc : IsTestCurveWithOn γ a b c) : 0 < γ := hc.1.1

/-- The Hölder exponent `γ` of a `C^{1,γ}` test curve is at most `1`. -/
theorem IsTestCurveWithOn.γ_le_one (hc : IsTestCurveWithOn γ a b c) : γ ≤ 1 := hc.1.2

/-- A `C^{1,γ}` test curve on `[a, b]` satisfies `a < b`. -/
theorem IsTestCurveWithOn.lt (hc : IsTestCurveWithOn γ a b c) : a < b := hc.2.1.1

/-- A `C^{1,γ}` test curve on `[a, b]` is continuous on `Icc a b`. -/
theorem IsTestCurveWithOn.continuousOn (hc : IsTestCurveWithOn γ a b c) :
    ContinuousOn c (Icc a b) := hc.2.1.continuousOn

/-- At every point of `Icc a b`, a `C^{1,γ}` test curve has `derivWithin c (Icc a b) s` as its
derivative within `Icc a b`. -/
theorem IsTestCurveWithOn.hasDerivWithinAt (hc : IsTestCurveWithOn γ a b c)
    {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt c (derivWithin c (Icc a b) s) (Icc a b) s :=
  hc.2.1.hasDerivWithinAt hs

/-- At every interior point `s ∈ Ioo a b`, a `C^{1,γ}` test curve is differentiable with
derivative `derivWithin c (Icc a b) s`. -/
theorem IsTestCurveWithOn.hasDerivAt_of_mem_Ioo (hc : IsTestCurveWithOn γ a b c)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt c (derivWithin c (Icc a b) s) s :=
  hc.2.1.hasDerivAt_of_mem_Ioo hs

/-- At every interior point `s ∈ Ioo a b`, the ordinary derivative of a `C^{1,γ}` test curve has
unit norm. -/
theorem IsTestCurveWithOn.norm_deriv_eq_one_of_mem_Ioo (hc : IsTestCurveWithOn γ a b c)
    {s : ℝ} (hs : s ∈ Ioo a b) : ‖deriv c s‖ = 1 :=
  hc.2.1.norm_deriv_eq_one_of_mem_Ioo hs

/-- The within-interval derivative of a `C^{1,γ}` test curve is `γ`-Hölder continuous on
`Icc a b` in the sense of `HolderOnWith`. -/
theorem IsTestCurveWithOn.holderOnWith_derivWithin (hc : IsTestCurveWithOn γ a b c) :
    ∃ ρ : ℝ≥0, HolderOnWith ρ γ.toNNReal (derivWithin c (Icc a b)) (Icc a b) :=
  (isTestCurveWithOn_iff_holderOnWith.1 hc).2.2

/-- Restricting a `C^{1,γ}` test curve on `[a, b]` to a nondegenerate subinterval
`[a', b'] ⊆ [a, b]` yields a `C^{1,γ}` test curve on `[a', b']`. -/
theorem IsTestCurveWithOn.mono_Icc (hc : IsTestCurveWithOn γ a b c)
    (ha'b' : a' < b') (hsub : Icc a' b' ⊆ Icc a b) :
    IsTestCurveWithOn γ a' b' c := by
  rcases hc with ⟨hγ, hc1, ρ, hρ, hbound⟩
  refine ⟨hγ, hc1.mono_Icc ha'b' hsub, ρ, hρ, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [derivWithin_subset hsub (uniqueDiffOn_Icc ha'b' s₁ hs₁) (hc1.differentiableOn s₁ (hsub hs₁)),
    derivWithin_subset hsub (uniqueDiffOn_Icc ha'b' s₂ hs₂) (hc1.differentiableOn s₂ (hsub hs₂))]
  exact hbound s₁ (hsub hs₁) s₂ (hsub hs₂)

/-- Shifting a `C^{1,γ}` test curve by `s₀` produces a `C^{1,γ}` test curve on `[a', b']`
whenever `a' < b'` and `[a' + s₀, b' + s₀] ⊆ [a, b]`. -/
theorem IsTestCurveWithOn.comp_add (hc : IsTestCurveWithOn γ a b c)
    (ha'b' : a' < b') (hsub : Icc (a' + s₀) (b' + s₀) ⊆ Icc a b) :
    IsTestCurveWithOn γ a' b' (fun t ↦ c (t + s₀)) := by
  rcases hc with ⟨hγ, hc1, ρ, hρ, hbound⟩
  refine ⟨hγ, hc1.comp_add ha'b' hsub, ρ, hρ, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rw [hc1.derivWithin_comp_add ha'b' hsub ht₁, hc1.derivWithin_comp_add ha'b' hsub ht₂]
  have h1 : t₁ + s₀ ∈ Icc a b := hsub ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have h2 : t₂ + s₀ ∈ Icc a b := hsub ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  simpa [add_sub_add_right_eq_sub] using hbound (t₁ + s₀) h1 (t₂ + s₀) h2

/-- A curve `c : ℝ → E` is a test curve on `[a, b]` if it is a `C^{1,γ}` test curve on `[a, b]`
for some `γ ∈ (0, 1]`. -/
@[expose] def IsTestCurveOn (a b : ℝ) (c : ℝ → E) : Prop :=
  ∃ γ : ℝ, IsTestCurveWithOn γ a b c

/-- Definitional unfolding of `Analysis.IsTestCurveOn`. -/
theorem isTestCurveOn_def :
    IsTestCurveOn a b c = ∃ γ : ℝ, IsTestCurveWithOn γ a b c := rfl

/-- Characterization of `Analysis.IsTestCurveOn`. -/
@[grind =]
theorem isTestCurveOn_iff :
    IsTestCurveOn a b c ↔ ∃ γ : ℝ, IsTestCurveWithOn γ a b c := Iff.rfl

/-- Characterization of `Analysis.IsTestCurveOn` using `HolderOnWith` on `derivWithin`. -/
theorem isTestCurveOn_iff_exists_holderOnWith :
    IsTestCurveOn a b c ↔
      ∃ γ ∈ Ioc (0 : ℝ) 1, IsUnitSpeedC1CurveOn a b c ∧
        ∃ ρ : ℝ≥0, HolderOnWith ρ γ.toNNReal (derivWithin c (Icc a b)) (Icc a b) := by
  simp only [isTestCurveOn_iff, isTestCurveWithOn_iff_holderOnWith]

/-- A test curve on `[a, b]` is a unit-speed `C^1` curve on `[a, b]`. -/
theorem IsTestCurveOn.isUnitSpeedC1CurveOn (hc : IsTestCurveOn a b c) :
    IsUnitSpeedC1CurveOn a b c :=
  let ⟨_, h⟩ := hc
  h.isUnitSpeedC1CurveOn

/-- A test curve on `[a, b]` satisfies `a < b`. -/
theorem IsTestCurveOn.lt (hc : IsTestCurveOn a b c) : a < b :=
  hc.isUnitSpeedC1CurveOn.lt

/-- A test curve on `[a, b]` is continuous on `Icc a b`. -/
theorem IsTestCurveOn.continuousOn (hc : IsTestCurveOn a b c) : ContinuousOn c (Icc a b) :=
  hc.isUnitSpeedC1CurveOn.continuousOn

/-- At every point of `Icc a b`, a test curve has `derivWithin c (Icc a b) s` as its derivative
within `Icc a b`. -/
theorem IsTestCurveOn.hasDerivWithinAt (hc : IsTestCurveOn a b c)
    {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt c (derivWithin c (Icc a b) s) (Icc a b) s :=
  hc.isUnitSpeedC1CurveOn.hasDerivWithinAt hs

/-- At every interior point `s ∈ Ioo a b`, a test curve is differentiable with derivative
`derivWithin c (Icc a b) s`. -/
theorem IsTestCurveOn.hasDerivAt_of_mem_Ioo (hc : IsTestCurveOn a b c)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt c (derivWithin c (Icc a b) s) s :=
  hc.isUnitSpeedC1CurveOn.hasDerivAt_of_mem_Ioo hs

/-- At every interior point `s ∈ Ioo a b`, the ordinary derivative of a test curve has unit
norm. -/
theorem IsTestCurveOn.norm_deriv_eq_one_of_mem_Ioo (hc : IsTestCurveOn a b c)
    {s : ℝ} (hs : s ∈ Ioo a b) : ‖deriv c s‖ = 1 :=
  hc.isUnitSpeedC1CurveOn.norm_deriv_eq_one_of_mem_Ioo hs

/-- Restricting a test curve on `[a, b]` to a nondegenerate subinterval `[a', b'] ⊆ [a, b]`
yields a test curve on `[a', b']`. -/
theorem IsTestCurveOn.mono_Icc (hc : IsTestCurveOn a b c)
    (ha'b' : a' < b') (hsub : Icc a' b' ⊆ Icc a b) :
    IsTestCurveOn a' b' c :=
  let ⟨γ, h⟩ := hc
  ⟨γ, h.mono_Icc ha'b' hsub⟩

/-- Shifting a test curve by `s₀` produces a test curve on `[a', b']` whenever `a' < b'` and
`[a' + s₀, b' + s₀] ⊆ [a, b]`. -/
theorem IsTestCurveOn.comp_add (hc : IsTestCurveOn a b c)
    (ha'b' : a' < b') (hsub : Icc (a' + s₀) (b' + s₀) ⊆ Icc a b) :
    IsTestCurveOn a' b' (fun t ↦ c (t + s₀)) :=
  let ⟨γ, h⟩ := hc
  ⟨γ, h.comp_add ha'b' hsub⟩

end Analysis

namespace EuclideanSpace

variable {d : ℕ} (x v : EuclideanSpace ℝ (Fin d))

/-- The line parameterization `s ↦ x + s • v` through `x` in direction `v`. -/
@[expose] def unitLineCurve {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + s • v

/-- Definitional unfolding of `EuclideanSpace.unitLineCurve`. -/
theorem unitLineCurve_def (s : ℝ) : unitLineCurve x v s = x + s • v := rfl

/-- Evaluation of `EuclideanSpace.unitLineCurve`. -/
@[simp, grind =]
theorem unitLineCurve_apply (s : ℝ) : unitLineCurve x v s = x + s • v := rfl

/-- At `s = 0`, `EuclideanSpace.unitLineCurve x v 0 = x`. -/
theorem unitLineCurve_zero : unitLineCurve x v 0 = x := by
  simp [unitLineCurve_apply]

/-- `EuclideanSpace.unitLineCurve x v` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_unitLineCurve : ContDiff ℝ ⊤ (unitLineCurve x v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- `EuclideanSpace.unitLineCurve x v` is continuous. -/
theorem continuous_unitLineCurve : Continuous (unitLineCurve x v) :=
  (contDiff_unitLineCurve x v).continuous

/-- At every `s : ℝ`, `EuclideanSpace.unitLineCurve x v` has derivative `v`. -/
theorem hasDerivAt_unitLineCurve (s : ℝ) : HasDerivAt (unitLineCurve x v) v s := by
  have h : HasDerivAt (fun t : ℝ ↦ x + t • v) ((1 : ℝ) • v) s :=
    ((hasDerivAt_id s).smul_const v).const_add x
  rw [one_smul] at h
  exact h

/-- When `‖v‖ = 1` and `a < b`, `EuclideanSpace.unitLineCurve x v` is a unit-speed `C^1` curve
on `[a, b]`. -/
theorem isUnitSpeedC1CurveOn_unitLineCurve {x v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {a b : ℝ} (hab : a < b) :
    Analysis.IsUnitSpeedC1CurveOn a b (unitLineCurve x v) := by
  refine ⟨hab, (contDiff_unitLineCurve x v).contDiffOn.of_le le_top, fun s hs ↦ ?_⟩
  rw [((hasDerivAt_unitLineCurve x v s).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s hs)]
  exact hv

/-- When `‖v‖ = 1`, `a < b`, and `γ ∈ Ioc 0 1`, `EuclideanSpace.unitLineCurve x v` is a
`C^{1,γ}` test curve on `[a, b]`. -/
theorem isTestCurveWithOn_unitLineCurve {x v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {γ a b : ℝ} (hγ : γ ∈ Ioc 0 1) (hab : a < b) :
    Analysis.IsTestCurveWithOn γ a b (unitLineCurve x v) := by
  refine ⟨hγ, isUnitSpeedC1CurveOn_unitLineCurve hv hab, 0, le_rfl, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [((hasDerivAt_unitLineCurve x v s₁).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab s₁ hs₁),
    ((hasDerivAt_unitLineCurve x v s₂).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab s₂ hs₂)]
  simp

/-- When `‖v‖ = 1` and `a < b`, `EuclideanSpace.unitLineCurve x v` is a test curve on `[a, b]`. -/
theorem isTestCurveOn_unitLineCurve {x v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {a b : ℝ} (hab : a < b) : Analysis.IsTestCurveOn a b (unitLineCurve x v) :=
  ⟨1, isTestCurveWithOn_unitLineCurve hv (by simp) hab⟩

end EuclideanSpace

end Curves

section StronglyNowhereDiff

namespace EuclideanSpace

variable {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}

/-- A function `f : U → ℝ` on a subset `U ⊆ EuclideanSpace ℝ (Fin d)` is **strongly nowhere
differentiable** on `U` if for every `C^{1,γ}` test curve `c` mapping `Icc a b` into `U`, the
composition `(Function.extend Subtype.val f 0) ∘ c` is nowhere differentiable on `Ioo a b`. -/
@[expose] def IsStronglyNowhereDiffOn {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : U → ℝ) : Prop :=
  ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
    Analysis.IsTestCurveOn a b c → MapsTo c (Icc a b) U →
      ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s

/-- Definitional unfolding of `EuclideanSpace.IsStronglyNowhereDiffOn`. -/
theorem isStronglyNowhereDiffOn_def {f : U → ℝ} :
    IsStronglyNowhereDiffOn U f =
      (∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
        Analysis.IsTestCurveOn a b c → MapsTo c (Icc a b) U →
          ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s) := rfl

/-- Characterization of `EuclideanSpace.IsStronglyNowhereDiffOn`. -/
@[grind =]
theorem isStronglyNowhereDiffOn_iff {f : U → ℝ} :
    IsStronglyNowhereDiffOn U f ↔
      ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
        Analysis.IsTestCurveOn a b c → MapsTo c (Icc a b) U →
          ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s := Iff.rfl

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is **strongly nowhere differentiable** on `U` if
for every test curve `c` mapping `Icc a b` into `U`, the composition `f ∘ c` is nowhere
differentiable on `Ioo a b`. -/
@[expose] def IsStronglyNowhereDiffOnFun {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
    Analysis.IsTestCurveOn a b c → MapsTo c (Icc a b) U →
      ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (f ∘ c) s

/-- Definitional unfolding of `EuclideanSpace.IsStronglyNowhereDiffOnFun`. -/
theorem isStronglyNowhereDiffOnFun_def {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyNowhereDiffOnFun U f =
      (∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
        Analysis.IsTestCurveOn a b c → MapsTo c (Icc a b) U →
          ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (f ∘ c) s) := rfl

/-- Characterization of `EuclideanSpace.IsStronglyNowhereDiffOnFun`. -/
@[grind =]
theorem isStronglyNowhereDiffOnFun_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyNowhereDiffOnFun U f ↔
      ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
        Analysis.IsTestCurveOn a b c → MapsTo c (Icc a b) U →
          ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (f ∘ c) s := Iff.rfl

/-- A function `g : EuclideanSpace ℝ (Fin d) → ℝ` is strongly nowhere differentiable on `U` as a
total function if and only if its restriction `U.domRestrict g : U → ℝ` is strongly nowhere
differentiable on `U`. -/
@[simp, grind =]
theorem isStronglyNowhereDiffOn_restrict_iff {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyNowhereDiffOn U (U.domRestrict g) ↔ IsStronglyNowhereDiffOnFun U g := by
  have heq : ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
      MapsTo c (Icc a b) U → ∀ s ∈ Ioo a b,
      (Function.extend Subtype.val (U.domRestrict g) 0 ∘ c =ᶠ[𝓝 s] g ∘ c) := by
    intro a b c hc s hs
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    change Function.extend Subtype.val (U.domRestrict g) 0 (c t) = g (c t)
    exact Subtype.val_injective.extend_apply (U.domRestrict g) 0 ⟨c t, hc ht⟩
  constructor
  · intro hg a b c hc hmaps s hs hdiff
    have hdiff' : DifferentiableAt ℝ (Function.extend Subtype.val (U.domRestrict g) 0 ∘ c) s :=
      hdiff.congr_of_eventuallyEq (heq a b c hmaps s hs)
    exact hg a b c hc hmaps s hs hdiff'
  · intro hg a b c hc hmaps s hs hdiff
    have hdiff' : DifferentiableAt ℝ (g ∘ c) s :=
      hdiff.congr_of_eventuallyEq (heq a b c hmaps s hs).symm
    exact hg a b c hc hmaps s hs hdiff'

/-- If `f : U → ℝ` is strongly nowhere differentiable on an open set `U`, then for every `x ∈ U`
and unit vector `v`, the directional slice `t ↦ Function.extend Subtype.val f 0 (x + t • v)` is
not differentiable at `0`. -/
theorem IsStronglyNowhereDiffOn.not_differentiableAt_line {f : U → ℝ}
    (hf : IsStronglyNowhereDiffOn U f) (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Function.extend Subtype.val f 0 (x + t • v)) 0 := by
  have hcont : ContinuousAt (unitLineCurve x v) 0 := (continuous_unitLineCurve x v).continuousAt
  have hnhds : unitLineCurve x v ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    refine hcont.preimage_mem_nhds ?_
    simpa [unitLineCurve_zero] using hU.mem_nhds hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hmaps : MapsTo (unitLineCurve x v) (Icc (-δ) δ) U := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.2 ht) (half_lt_self hr)
  have hc : Analysis.IsTestCurveOn (-δ) δ (unitLineCurve x v) :=
    isTestCurveOn_unitLineCurve hv (by linarith)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  simpa [Function.comp_def, unitLineCurve_apply] using hf (-δ) δ (unitLineCurve x v) hc hmaps 0 h0

/-- If `g : EuclideanSpace ℝ (Fin d) → ℝ` is strongly nowhere differentiable on an open set `U`,
then for every `x ∈ U` and unit vector `v`, `t ↦ g (x + t • v)` is not differentiable at `0`. -/
theorem IsStronglyNowhereDiffOnFun.not_differentiableAt_line
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsStronglyNowhereDiffOnFun U g)
    (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ g (x + t • v)) 0 := by
  have hg' : IsStronglyNowhereDiffOn U (U.domRestrict g) :=
    isStronglyNowhereDiffOn_restrict_iff.2 hg
  have hline := hg'.not_differentiableAt_line hU hx hv
  intro hdiff
  apply hline
  refine hdiff.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
    (continuous_unitLineCurve x v).continuousAt
  have hmem : (fun t : ℝ ↦ x + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  filter_upwards [hmem] with t ht
  exact Subtype.val_injective.extend_apply (U.domRestrict g) 0 ⟨x + t • v, ht⟩

/-- If `1 ≤ d` and `f : U → ℝ` is strongly nowhere differentiable on an open set `U`, then its
zero extension `Function.extend Subtype.val f 0` is not differentiable at any `x ∈ U`. -/
theorem IsStronglyNowhereDiffOn.not_differentiableAt {f : U → ℝ}
    (hf : IsStronglyNowhereDiffOn U f) (hd : 1 ≤ d) (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0) x := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one ⟨0, hd⟩
  intro hdiff
  have hcurve : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • v) 0 :=
    (differentiableAt_const x).add (differentiableAt_id.smul_const v)
  have hdiff' : DifferentiableAt ℝ (Function.extend Subtype.val f 0) (x + (0 : ℝ) • v) := by
    simpa using hdiff
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ Function.extend Subtype.val f 0 (x + t • v)) 0 :=
    hdiff'.fun_comp' 0 hcurve
  exact hf.not_differentiableAt_line hU hx hv hline

/-- If `1 ≤ d` and `g : EuclideanSpace ℝ (Fin d) → ℝ` is strongly nowhere differentiable on an
open set `U`, then `g` is not differentiable at any `x ∈ U`. -/
theorem IsStronglyNowhereDiffOnFun.not_differentiableAt {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsStronglyNowhereDiffOnFun U g) (hd : 1 ≤ d) (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ¬ DifferentiableAt ℝ g x := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one ⟨0, hd⟩
  intro hdiff
  have hcurve : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • v) 0 :=
    (differentiableAt_const x).add (differentiableAt_id.smul_const v)
  have hdiff' : DifferentiableAt ℝ g (x + (0 : ℝ) • v) := by
    simpa using hdiff
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ g (x + t • v)) 0 :=
    hdiff'.fun_comp' 0 hcurve
  exact hg.not_differentiableAt_line hU hx hv hline

/-- Applying strong nowhere differentiability of `f : U → ℝ` along a test curve `c` into `U`. -/
theorem IsStronglyNowhereDiffOn.not_differentiableAt_comp {f : U → ℝ}
    (hf : IsStronglyNowhereDiffOn U f) {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : Analysis.IsTestCurveOn a b c) (hmaps : MapsTo c (Icc a b) U)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s :=
  hf a b c hc hmaps s hs

/-- Applying strong nowhere differentiability of `g : EuclideanSpace ℝ (Fin d) → ℝ` along a
test curve `c` into `U`. -/
theorem IsStronglyNowhereDiffOnFun.not_differentiableAt_comp
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsStronglyNowhereDiffOnFun U g) {a b : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : Analysis.IsTestCurveOn a b c)
    (hmaps : MapsTo c (Icc a b) U) {s : ℝ} (hs : s ∈ Ioo a b) :
    ¬ DifferentiableAt ℝ (g ∘ c) s :=
  hg a b c hc hmaps s hs

/-- Strong nowhere differentiability of `g : EuclideanSpace ℝ (Fin d) → ℝ` is monotone under
shrinking the domain `U`. -/
theorem IsStronglyNowhereDiffOnFun.mono {V : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsStronglyNowhereDiffOnFun U g) (hVU : V ⊆ U) :
    IsStronglyNowhereDiffOnFun V g :=
  fun a b c hc hmaps s hs ↦ hg a b c hc (hmaps.mono_right hVU) s hs

end EuclideanSpace

namespace ContinuousMap

variable {d : ℕ}

/-- A continuous function `f : C(closure U, ℝ)` is **strongly nowhere differentiable** on `U` if
its restriction to `U` is strongly nowhere differentiable on `U`. -/
@[expose] def IsStronglyNowhereDiffOn {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : C(closure U, ℝ)) : Prop :=
  EuclideanSpace.IsStronglyNowhereDiffOn U (fun x : U ↦ f ⟨x.val, subset_closure x.property⟩)

/-- Definitional unfolding of `ContinuousMap.IsStronglyNowhereDiffOn`. -/
theorem isStronglyNowhereDiffOn_def {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : C(closure U, ℝ)} :
    f.IsStronglyNowhereDiffOn U =
      EuclideanSpace.IsStronglyNowhereDiffOn U (fun x : U ↦ f ⟨x.val, subset_closure x.property⟩) :=
        rfl

/-- Characterization of `ContinuousMap.IsStronglyNowhereDiffOn` in terms of the zero extension of
`f` from `closure U` to `EuclideanSpace ℝ (Fin d)`. -/
theorem isStronglyNowhereDiffOn_iff_extend {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : C(closure U, ℝ)} :
    f.IsStronglyNowhereDiffOn U ↔
      EuclideanSpace.IsStronglyNowhereDiffOnFun U (Function.extend Subtype.val f 0) := by
  have hres : (fun x : U ↦ f ⟨x.val, subset_closure x.property⟩) =
      U.domRestrict (Function.extend Subtype.val (⇑f) 0) := by
    ext x
    exact (Subtype.val_injective.extend_apply (⇑f) 0 ⟨x.val, subset_closure x.property⟩).symm
  rw [isStronglyNowhereDiffOn_def, hres, EuclideanSpace.isStronglyNowhereDiffOn_restrict_iff]

/-- Applying strong nowhere differentiability of `f : C(closure U, ℝ)` along a test curve `c`
into `U`. -/
theorem IsStronglyNowhereDiffOn.not_differentiableAt_comp
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : C(closure U, ℝ)}
    (hf : f.IsStronglyNowhereDiffOn U) {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : Analysis.IsTestCurveOn a b c) (hmaps : MapsTo c (Icc a b) U)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s :=
  (isStronglyNowhereDiffOn_iff_extend.1 hf) a b c hc hmaps s hs

end ContinuousMap

end StronglyNowhereDiff

namespace EuclideanSpace

section SeparatedSums

/-- A separated coordinate sum `x ↦ ∑ j, f j (x j)` on `EuclideanSpace ℝ (Fin d)` is continuous
when each `f j` is pointwise precisely `C^{0,\alpha j}` everywhere on `ℝ`. -/
theorem continuous_sum_of_isPreciselyHolderAt {d : ℕ} {α : Fin d → ℝ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ j : Fin d, ∀ y : ℝ, Real.IsPreciselyHolderAt (α j) univ (f j) y) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) := by
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hfj : Continuous (f j) := continuous_iff_continuousAt.2 fun y ↦
    (hf j y).continuousAt_of_mem_interior (by simp)
  exact hfj.comp (EuclideanSpace.proj j).continuous

/-- A separated coordinate sum `x ↦ ∑ j, f j (x j)` on `EuclideanSpace ℝ (Fin d)` is continuous
when each `f j` is globally precisely `C^{0,\alpha j}`. -/
theorem continuous_sum_of_isPreciselyHolder {d : ℕ} {α : Fin d → ℝ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ j : Fin d, Real.IsPreciselyHolder (α j) (f j)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) :=
  continuous_sum_of_isPreciselyHolderAt fun j y ↦ (hf j).isPreciselyHolderAt_univ y

/-- Along any `C^{1,\gamma}` test curve `c` on `[a, b]` and at any `s₀ ∈ Ioo a b`, the composition
`(fun x ↦ ∑ j, f j (x j)) ∘ c` is precisely `C^{0,\alpha j}` at `s₀` relative to `[a, b]` for
some coordinate index `j`, provided the exponents `α j` are distinct in `(1 / (1 + γ), 1)` and each
`f j` is pointwise precisely `C^{0,\alpha j}` everywhere on `ℝ`. -/
theorem isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, ∀ y : ℝ, Real.IsPreciselyHolderAt (α j) univ (f j) y)
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : Analysis.IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ∃ j : Fin d, Real.IsPreciselyHolderAt (α j) (Icc a b)
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ := by
  classical
  have hs₀_int : s₀ ∈ interior (Icc a b) := by
    rw [interior_Icc]
    exact hs₀
  let p : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  let u : Fin d → ℝ → ℝ := fun j s ↦ c s j
  have hu_c1 : ∀ j : Fin d, ContDiffOn ℝ 1 (u j) (Icc a b) := fun j ↦
    (p j).contDiff.comp_contDiffOn hc.isUnitSpeedC1CurveOn.contDiffOn
  have hu_derivWithin : ∀ j : Fin d, ∀ s ∈ Icc a b,
      derivWithin (u j) (Icc a b) s = (derivWithin c (Icc a b) s) j := by
    intro j s hs
    have hcomp : HasDerivWithinAt (u j) ((p j) (derivWithin c (Icc a b) s)) (Icc a b) s :=
      (p j).hasFDerivAt.comp_hasDerivWithinAt s (hc.hasDerivWithinAt hs)
    exact hcomp.derivWithin (uniqueDiffOn_Icc hc.lt s hs)
  have hu_deriv_s₀ : ∀ j : Fin d, deriv (u j) s₀ = (deriv c s₀) j := by
    intro j
    have hd := hc.hasDerivAt_of_mem_Ioo hs₀
    have hc_at : HasDerivAt c (deriv c s₀) s₀ := by
      rw [hd.deriv]
      exact hd
    exact ((p j).hasFDerivAt.comp_hasDerivAt s₀ hc_at).deriv
  let A : Finset (Fin d) := Finset.univ.filter fun j ↦ deriv (u j) s₀ ≠ 0
  have hA : A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty] at hAe
    have hzero : deriv c s₀ = 0 := by
      ext j
      have hj : j ∉ A := by simp [hAe]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      simpa only [hu_deriv_s₀ j, PiLp.zero_apply] using hj
    have hnorm := hc.norm_deriv_eq_one_of_mem_Ioo hs₀
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let B : Finset (Fin d) := Finset.univ \ A
  have hAB : ∀ s : ℝ, (∑ j : Fin d, f j (c s j)) =
      (∑ j ∈ A, f j (u j s)) + (∑ j ∈ B, f j (u j s)) := by
    intro s
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ A) (f := fun j ↦ f j (u j s))
    rw [add_comm] at hsdiff
    exact hsdiff.symm
  have hfA_terms : ∀ j ∈ A, Real.IsPreciselyHolderAt (α j) (Icc a b) (f j ∘ u j) s₀ := by
    intro j hj
    have hj_ne : deriv (u j) s₀ ≠ 0 := (Finset.mem_filter.1 hj).2
    exact (hf j (u j s₀)).comp_of_deriv_ne_zero hs₀_int (mapsTo_univ _ _) (hu_c1 j) hj_ne
  have hA_pair : (A : Set (Fin d)).Pairwise (fun i j ↦ α i ≠ α j) :=
    fun i _ j _ hij ↦ hα_inj.ne hij
  have hfA : Real.IsPreciselyHolderAt (A.inf' hA α) (Icc a b)
      (fun s ↦ ∑ j ∈ A, (f j ∘ u j) s) s₀ :=
    Real.IsPreciselyHolderAt.sum hA hA_pair hfA_terms
  obtain ⟨j₀, hj₀A, hj₀_min⟩ := A.exists_min_image α hA
  have hinf_eq : A.inf' hA α = α j₀ :=
    le_antisymm (Finset.inf'_le α hj₀A) (Finset.le_inf' hA α hj₀_min)
  rw [hinf_eq] at hfA
  obtain ⟨ρ, hρ, hbound_c⟩ := (Analysis.isTestCurveWithOn_iff.1 hc).2.2
  have hfB_diff : DifferentiableAt ℝ (fun s ↦ ∑ j ∈ B, f j (u j s)) s₀ := by
    refine DifferentiableAt.fun_sum fun j hjB ↦ ?_
    have hj_eq : deriv (u j) s₀ = 0 := by
      have hjnotA : j ∉ A := (Finset.mem_sdiff.1 hjB).2
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hjnotA
    have hhold_j : ∃ ρ' : ℝ, 0 ≤ ρ' ∧ ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
        |derivWithin (u j) (Icc a b) s₁ - derivWithin (u j) (Icc a b) s₂| ≤
          ρ' * |s₁ - s₂| ^ γ := by
      refine ⟨ρ, hρ, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      rw [hu_derivWithin j s₁ hs₁, hu_derivWithin j s₂ hs₂]
      calc |(derivWithin c (Icc a b) s₁) j - (derivWithin c (Icc a b) s₂) j|
          = ‖(derivWithin c (Icc a b) s₁ - derivWithin c (Icc a b) s₂) j‖ := by
            rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖derivWithin c (Icc a b) s₁ - derivWithin c (Icc a b) s₂‖ :=
          PiLp.norm_apply_le _ j
        _ ≤ ρ * |s₁ - s₂| ^ γ := hbound_c s₂ hs₂ s₁ hs₁
    exact Real.differentiableAt_comp_of_deriv_eq_zero hs₀_int (mapsTo_univ _ _) (hu_c1 j)
      hγ (hα_mem j).1 hhold_j (hf j (u j s₀)) hj_eq
  have hsum_holder : Real.IsPreciselyHolderAt (α j₀) (Icc a b)
      (fun s ↦ (∑ j ∈ A, (f j ∘ u j) s) + ∑ j ∈ B, f j (u j s)) s₀ :=
    hfA.add_differentiableAt (hα_mem j₀).2 hfB_diff
  refine ⟨j₀, ?_⟩
  convert hsum_holder using 1
  ext s
  exact hAB s

/-- Variant of `EuclideanSpace.isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn` assuming each
coordinate function `f j` is globally precisely `C^{0,\alpha j}`. -/
theorem isPreciselyHolderAt_sum_comp_of_isPreciselyHolder {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, Real.IsPreciselyHolder (α j) (f j))
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : Analysis.IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ∃ j : Fin d, Real.IsPreciselyHolderAt (α j) (Icc a b)
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ :=
  isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn hγ hα_inj hα_mem
    (fun j y ↦ (hf j).isPreciselyHolderAt_univ y) hc hs₀

/-- Given `γ ∈ (0, 1]`, distinct `α j ∈ (1 / (1 + γ), 1)`, and pointwise precisely `C^{0,\alpha j}`
functions `f j`, the separated coordinate sum `x ↦ ∑ j, f j (x j)` is nowhere differentiable on
`(a, b)` along every `C^{1,\gamma}` test curve `c : [a, b] → EuclideanSpace ℝ (Fin d)`. -/
theorem not_differentiableAt_sum_comp_of_isTestCurveWithOn {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, ∀ y : ℝ, Real.IsPreciselyHolderAt (α j) univ (f j) y)
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : Analysis.IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ¬ DifferentiableAt ℝ ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ := by
  obtain ⟨j, hj⟩ := isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn hγ hα_inj hα_mem hf hc hs₀
  exact hj.not_differentiableAt (hα_mem j).2

/-- Variant of `EuclideanSpace.not_differentiableAt_sum_comp_of_isTestCurveWithOn` assuming each
coordinate function `f j` is globally precisely `C^{0,\alpha j}`. -/
theorem not_differentiableAt_sum_comp_of_isPreciselyHolder {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, Real.IsPreciselyHolder (α j) (f j))
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : Analysis.IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ¬ DifferentiableAt ℝ ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ :=
  not_differentiableAt_sum_comp_of_isTestCurveWithOn hγ hα_inj hα_mem
    (fun j y ↦ (hf j).isPreciselyHolderAt_univ y) hc hs₀

end SeparatedSums

section Conjectures

/-- Girardi–Howard Conjecture 1: for every `d : ℕ`, there exists a continuous function
`f : EuclideanSpace ℝ (Fin d) → ℝ` whose composition with every unit-speed `C^1` curve
`c : [a, b] → EuclideanSpace ℝ (Fin d)` is nowhere differentiable on `(a, b)`. -/
@[expose] def GirardiHowardConjectureOne (d : ℕ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f ∧
    ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
      Analysis.IsUnitSpeedC1CurveOn a b c → ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (f ∘ c) s

/-- Definitional unfolding of `EuclideanSpace.GirardiHowardConjectureOne`. -/
@[simp]
theorem girardiHowardConjectureOne_def (d : ℕ) :
    GirardiHowardConjectureOne d =
      (∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f ∧
        ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
          Analysis.IsUnitSpeedC1CurveOn a b c → ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (f ∘ c) s) :=
            rfl

/-- Girardi–Howard Conjecture 2: for every bounded open set `U ⊆ EuclideanSpace ℝ (Fin d)`, the
set of functions `f ∈ C(closure U, ℝ)` whose composition with every unit-speed `C^1` curve
`c : [a, b] → U` is nowhere differentiable on `(a, b)` contains a dense `Gδ` subset of
`C(closure U, ℝ)`. -/
@[expose] def GirardiHowardConjectureTwo {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen U → Bornology.IsBounded U →
    ∃ G : Set C(closure U, ℝ), IsGδ G ∧ Dense G ∧
      ∀ f ∈ G, ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
        Analysis.IsUnitSpeedC1CurveOn a b c → MapsTo c (Icc a b) U →
          ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s

/-- Definitional unfolding of `EuclideanSpace.GirardiHowardConjectureTwo`. -/
@[simp]
theorem girardiHowardConjectureTwo_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    GirardiHowardConjectureTwo U =
      (IsOpen U → Bornology.IsBounded U →
        ∃ G : Set C(closure U, ℝ), IsGδ G ∧ Dense G ∧
          ∀ f ∈ G, ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
            Analysis.IsUnitSpeedC1CurveOn a b c → MapsTo c (Icc a b) U →
              ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s) := rfl

end Conjectures

end EuclideanSpace
