/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Operators
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Atkinson–Fredholm Compact Integral Operators on `C(Ω, ℝ)`

Develops the theory of compact linear integral operators on `C(Ω, ℝ)` induced by `L¹`-continuous
kernels on a compact metric measure space `(Ω, μ)` (following Atkinson's framework for Fredholm
integral equations and projection methods):

1. **`L¹`-continuous kernels and kernel norm**: `MeasureTheory.IsL1ContinuousKernel` requires
   slice integrability `∀ x, Integrable (w x) μ`, uniform boundedness of the `L¹`-row norms
   `∫ y, |w x y| ∂μ`, and vanishing of the uniform `L¹`-continuity modulus as `h → 0⁺`. On compact
   metric `Ω`, this is equivalent (`isL1ContinuousKernel_iff_forall_continuous`) to slice
   integrability together with pointwise `L¹`-continuity of `x ↦ w x`. The supremum kernel norm
   `MeasureTheory.l1ContinuousKernelNorm` is attained at some `x₀ : Ω` whenever `Ω` is nonempty.
2. **Compact integral operator on `C(Ω, ℝ)`**: `MeasureTheory.l1ContinuousKernelCLM` defines the
   bounded linear operator `(T u) x = ∫ y, w x y * u y ∂μ` on `C(Ω, ℝ)` with linearity in `w`,
   agreement with `IntegralEquation.fredholmIntegralCLM` for continuous kernels `w : C(Ω × Ω, ℝ)`,
   operator norm bound `‖T‖ ≤ l1ContinuousKernelNorm μ w`, and compactness
   (`isCompactOperator_l1ContinuousKernelCLM`) via Arzelà–Ascoli.
3. **Exact operator norm identity**: on a compact metric Borel space with `[IsFiniteMeasure μ]`,
   approximating the sign of `w x₀` in `L¹(μ)` by continuous functions bounded in `[-1, 1]` yields
   the exact identity `‖l1ContinuousKernelCLM μ w hw‖ = l1ContinuousKernelNorm μ w` (including the
   empty-space case) and attainment `∃ x₀, ‖T‖ = ∫ y, |w x₀ y| ∂μ` when `Ω` is nonempty.
4. **Lagrange-projected residual kernels**: composing `IntegralEquation.lagrangeProjectorCLM x L`
   with `l1ContinuousKernelCLM μ w hw` yields the kernel `fun z y ↦ ∑ j, L j z * w (x j) y`, so
   `W - P ∘L W` has exact operator norm
   `l1ContinuousKernelNorm μ (fun z y ↦ w z y - ∑ j, L j z * w (x j) y)`.
5. **Examples on `[0, 1]`**: explicit positive (`isL1ContinuousKernel_const_unitIcc`) and negative
   (`not_isL1ContinuousKernel_step_unitIcc`) examples on `Set.Icc (0 : ℝ) 1` equipped with Lebesgue
   measure.

## Main declarations

* `MeasureTheory.IsL1ContinuousKernel`, `MeasureTheory.isL1ContinuousKernel_def`,
  `MeasureTheory.isL1ContinuousKernel_iff`, `MeasureTheory.IsL1ContinuousKernel.integrable`,
  `MeasureTheory.IsL1ContinuousKernel.bddAbove_integral_abs`,
  `MeasureTheory.IsL1ContinuousKernel.tendsto_modulus`,
  `MeasureTheory.isL1ContinuousKernel_iff_forall_continuous`,
  `MeasureTheory.IsL1ContinuousKernel.continuous_integral_abs`,
  `MeasureTheory.IsL1ContinuousKernel.congr`, `MeasureTheory.IsL1ContinuousKernel.zero`,
  `MeasureTheory.IsL1ContinuousKernel.neg`, `MeasureTheory.IsL1ContinuousKernel.add`,
  `MeasureTheory.IsL1ContinuousKernel.sub`, `MeasureTheory.IsL1ContinuousKernel.smul`,
  `MeasureTheory.IsL1ContinuousKernel.sum`, `MeasureTheory.IsL1ContinuousKernel.separable`,
  `MeasureTheory.IsL1ContinuousKernel.const_left`, `MeasureTheory.IsL1ContinuousKernel.const`,
  `MeasureTheory.IsL1ContinuousKernel.continuous`.
* `MeasureTheory.l1ContinuousKernelNorm`, `MeasureTheory.l1ContinuousKernelNorm_def`,
  `MeasureTheory.l1ContinuousKernelNorm_nonneg`, `MeasureTheory.l1ContinuousKernelNorm_zero`,
  `MeasureTheory.l1ContinuousKernelNorm_le_of_forall`,
  `MeasureTheory.IsL1ContinuousKernel.integral_abs_le`,
  `MeasureTheory.IsL1ContinuousKernel.exists_eq_integral_abs`.
* `MeasureTheory.IsL1ContinuousKernel.integrable_mul`,
  `MeasureTheory.IsL1ContinuousKernel.continuous_integral_mul`,
  `MeasureTheory.l1ContinuousKernelCLM`, `MeasureTheory.l1ContinuousKernelCLM_def`,
  `MeasureTheory.l1ContinuousKernelCLM_apply`, `MeasureTheory.l1ContinuousKernelCLM_zero`,
  `MeasureTheory.l1ContinuousKernelCLM_neg`, `MeasureTheory.l1ContinuousKernelCLM_add`,
  `MeasureTheory.l1ContinuousKernelCLM_sub`, `MeasureTheory.l1ContinuousKernelCLM_smul`,
  `MeasureTheory.l1ContinuousKernelCLM_sum`,
  `MeasureTheory.l1ContinuousKernelCLM_eq_fredholmIntegralCLM`,
  `MeasureTheory.norm_l1ContinuousKernelCLM_le`,
  `MeasureTheory.norm_l1ContinuousKernelCLM_apply_le`,
  `MeasureTheory.isCompactOperator_l1ContinuousKernelCLM`.
* `MeasureTheory.norm_l1ContinuousKernelCLM_eq`,
  `MeasureTheory.exists_norm_l1ContinuousKernelCLM_eq_integral_abs`.
* `MeasureTheory.IsL1ContinuousKernel.lagrangeProjector`,
  `MeasureTheory.IsL1ContinuousKernel.sub_lagrangeProjector`,
  `MeasureTheory.lagrangeProjectorCLM_comp_l1ContinuousKernelCLM`,
  `MeasureTheory.l1ContinuousKernelCLM_sub_lagrangeProjectorCLM_comp`,
  `MeasureTheory.norm_l1ContinuousKernelCLM_sub_lagrangeProjectorCLM_comp`.
* `MeasureTheory.isL1ContinuousKernel_const_unitIcc`,
  `MeasureTheory.not_isL1ContinuousKernel_step_unitIcc`.

## References

* Daniele Avitabile, *Projection methods for Neural Field equations*, arXiv:2112.03244 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory

/-! ### Section 1: `L¹`-continuous kernels and supremum kernel norm -/

section KernelNorm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Supremum `L¹`-row norm `sup_{x ∈ Ω} ∫ y, |w x y| ∂μ` of a kernel `w : Ω → Ω → ℝ` (defaulting
to `0` when `Ω` is empty). -/
@[expose]
def l1ContinuousKernelNorm (μ : Measure Ω) (w : Ω → Ω → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ ∫ y, |w x y| ∂μ)

/-- Definitional formula for `MeasureTheory.l1ContinuousKernelNorm`. -/
theorem l1ContinuousKernelNorm_def (μ : Measure Ω) (w : Ω → Ω → ℝ) :
    l1ContinuousKernelNorm μ w = sSup (Set.range fun x ↦ ∫ y, |w x y| ∂μ) := rfl

/-- `MeasureTheory.l1ContinuousKernelNorm` is always nonnegative. -/
theorem l1ContinuousKernelNorm_nonneg (μ : Measure Ω) (w : Ω → Ω → ℝ) :
    0 ≤ l1ContinuousKernelNorm μ w :=
  Real.sSup_nonneg <| by rintro _ ⟨_, rfl⟩; exact integral_nonneg fun _ ↦ abs_nonneg _

/-- The `L¹`-continuous kernel norm of the zero kernel is `0`. -/
theorem l1ContinuousKernelNorm_zero (μ : Measure Ω) :
    l1ContinuousKernelNorm μ (fun _ _ ↦ (0 : ℝ)) = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨_, rfl⟩; simp) le_rfl) (l1ContinuousKernelNorm_nonneg _ _)

/-- Upper bound for `MeasureTheory.l1ContinuousKernelNorm` from a uniform row `L¹` bound. -/
theorem l1ContinuousKernelNorm_le_of_forall {μ : Measure Ω} {w : Ω → Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, ∫ y, |w x y| ∂μ ≤ C) :
    l1ContinuousKernelNorm μ w ≤ C :=
  Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hC

private theorem abs_integral_abs_sub_le {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hint : ∀ x, Integrable (w x) μ) (x z : Ω) :
    |(∫ y, |w x y| ∂μ) - (∫ y, |w z y| ∂μ)| ≤ ∫ y, |w x y - w z y| ∂μ := by
  have h1 : Integrable (fun y ↦ |w x y|) μ := (hint x).abs
  have h2 : Integrable (fun y ↦ |w z y|) μ := (hint z).abs
  rw [← integral_sub h1 h2]
  calc |∫ y, (|w x y| - |w z y|) ∂μ|
      = ‖∫ y, (|w x y| - |w z y|) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖|w x y| - |w z y|‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, |w x y - w z y| ∂μ :=
        integral_mono (h1.sub h2).norm ((hint x).sub (hint z)).abs fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_abs_sub_abs_le_abs_sub (w x y) (w z y)

private theorem integral_abs_sub_triangle {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hint : ∀ x, Integrable (w x) μ) (x u z : Ω) :
    ∫ y, |w x y - w z y| ∂μ ≤
      (∫ y, |w x y - w u y| ∂μ) + (∫ y, |w u y - w z y| ∂μ) := by
  have hxu : Integrable (fun y ↦ |w x y - w u y|) μ := ((hint x).sub (hint u)).abs
  have huz : Integrable (fun y ↦ |w u y - w z y|) μ := ((hint u).sub (hint z)).abs
  rw [← integral_add hxu huz]
  exact integral_mono ((hint x).sub (hint z)).abs (hxu.add huz) fun y ↦
    abs_sub_le (w x y) (w u y) (w z y)

end KernelNorm

section L1ContinuousKernelDef

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]

/-- A real-valued kernel `w : Ω → Ω → ℝ` on a metric measure space `(Ω, μ)` is `L¹`-continuous if
every slice `w x` is `μ`-integrable, the `L¹`-row norms `∫ y, |w x y| ∂μ` are uniformly bounded
above, and the uniform `L¹`-continuity modulus
`h ↦ sSup { r | ∃ x z, dist x z ≤ h ∧ r = ∫ y, |w x y - w z y| ∂μ }` tends to `0` as `h → 0⁺`. -/
@[expose]
def IsL1ContinuousKernel (μ : Measure Ω) (w : Ω → Ω → ℝ) : Prop :=
  (∀ x, Integrable (w x) μ) ∧
  BddAbove (Set.range fun x ↦ ∫ y, |w x y| ∂μ) ∧
  Filter.Tendsto
    (fun h ↦ sSup { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧ r = ∫ y, |w x y - w z y| ∂μ })
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Definitional expansion of `MeasureTheory.IsL1ContinuousKernel`. -/
theorem isL1ContinuousKernel_def (μ : Measure Ω) (w : Ω → Ω → ℝ) :
    IsL1ContinuousKernel μ w =
      ((∀ x, Integrable (w x) μ) ∧
        BddAbove (Set.range fun x ↦ ∫ y, |w x y| ∂μ) ∧
        Filter.Tendsto
          (fun h ↦ sSup { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧ r = ∫ y, |w x y - w z y| ∂μ })
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := rfl

/-- Characterization of `MeasureTheory.IsL1ContinuousKernel` by its defining properties. -/
theorem isL1ContinuousKernel_iff {μ : Measure Ω} {w : Ω → Ω → ℝ} :
    IsL1ContinuousKernel μ w ↔
      (∀ x, Integrable (w x) μ) ∧
      BddAbove (Set.range fun x ↦ ∫ y, |w x y| ∂μ) ∧
      Filter.Tendsto
        (fun h ↦ sSup { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧ r = ∫ y, |w x y - w z y| ∂μ })
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

/-- Every slice `w x` of an `L¹`-continuous kernel is `μ`-integrable. -/
theorem IsL1ContinuousKernel.integrable {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (x : Ω) : Integrable (w x) μ :=
  hw.1 x

/-- The `L¹`-row norms `x ↦ ∫ y, |w x y| ∂μ` of an `L¹`-continuous kernel are bounded above. -/
theorem IsL1ContinuousKernel.bddAbove_integral_abs {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) : BddAbove (Set.range fun x ↦ ∫ y, |w x y| ∂μ) :=
  hw.2.1

/-- The uniform `L¹`-continuity modulus of an `L¹`-continuous kernel tends to `0` as `h → 0⁺`. -/
theorem IsL1ContinuousKernel.tendsto_modulus {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) :
    Filter.Tendsto
      (fun h ↦ sSup { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧ r = ∫ y, |w x y - w z y| ∂μ })
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  hw.2.2

/-- Every row `L¹` integral is bounded by `MeasureTheory.l1ContinuousKernelNorm`. -/
theorem IsL1ContinuousKernel.integral_abs_le {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (x : Ω) :
    ∫ y, |w x y| ∂μ ≤ l1ContinuousKernelNorm μ w :=
  le_csSup hw.bddAbove_integral_abs ⟨x, rfl⟩

private theorem bddAbove_modulus_set {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hint : ∀ x, Integrable (w x) μ) (hbdd : BddAbove (Set.range fun x ↦ ∫ y, |w x y| ∂μ))
    (h : ℝ) :
    BddAbove { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧ r = ∫ y, |w x y - w z y| ∂μ } := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M + M, ?_⟩
  rintro r ⟨x, z, -, rfl⟩
  have hx : ∫ y, |w x y| ∂μ ≤ M := hM ⟨x, rfl⟩
  have hz : ∫ y, |w z y| ∂μ ≤ M := hM ⟨z, rfl⟩
  have hle : ∫ y, |w x y - w z y| ∂μ ≤ (∫ y, |w x y| ∂μ) + (∫ y, |w z y| ∂μ) := by
    rw [← integral_add (hint x).abs (hint z).abs]
    exact integral_mono ((hint x).sub (hint z)).abs ((hint x).abs.add (hint z).abs)
      fun y ↦ abs_sub (w x y) (w z y)
  linarith

end L1ContinuousKernelDef

section CompactDomain

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]

/-- **Pointwise `ε`–`δ` equivalence on compact metric `Ω`**: a kernel `w : Ω → Ω → ℝ` satisfies
`MeasureTheory.IsL1ContinuousKernel μ w` if and only if every slice `w x` is `μ`-integrable and
`x ↦ w x` is pointwise continuous in `L¹(μ)`. -/
theorem isL1ContinuousKernel_iff_forall_continuous {μ : Measure Ω} {w : Ω → Ω → ℝ} :
    IsL1ContinuousKernel μ w ↔
      (∀ x, Integrable (w x) μ) ∧
      ∀ x₀ : Ω, ∀ ε > 0, ∃ δ > 0, ∀ x : Ω, dist x x₀ < δ → ∫ y, |w x y - w x₀ y| ∂μ < ε := by
  constructor
  · intro hw
    refine ⟨hw.integrable, fun x₀ ε hε ↦ ?_⟩
    obtain ⟨η, hη, hη_sub⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hw.tendsto_modulus (Metric.ball_mem_nhds (0 : ℝ) hε))
    refine ⟨η / 2, half_pos hη, fun x hx ↦ ?_⟩
    have hmem : η / 2 ∈ Metric.ball (0 : ℝ) η ∩ Set.Ioi (0 : ℝ) :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; linarith,
       half_pos hη⟩
    have hs_lt :
        sSup { r : ℝ | ∃ x' z' : Ω, dist x' z' ≤ η / 2 ∧ r = ∫ y, |w x' y - w z' y| ∂μ } < ε :=
      (le_abs_self _).trans_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hη_sub hmem)
    exact (le_csSup (bddAbove_modulus_set hw.integrable hw.bddAbove_integral_abs (η / 2))
      ⟨x, x₀, hx.le, rfl⟩).trans_lt hs_lt
  · rintro ⟨hint, hcont⟩
    have hcont_abs : Continuous fun x : Ω ↦ ∫ y, |w x y| ∂μ := by
      rw [Metric.continuous_iff]
      intro x₀ ε hε
      obtain ⟨δ, hδ, hb⟩ := hcont x₀ ε hε
      exact ⟨δ, hδ, fun x hx ↦ by
        rw [Real.dist_eq]; exact (abs_integral_abs_sub_le hint x x₀).trans_lt (hb x hx)⟩
    refine ⟨hint, (isCompact_range hcont_abs).bddAbove, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_cases hne : Nonempty Ω
    · choose r hr_pos hr_bound using fun x₀ : Ω ↦ hcont x₀ (ε / 4) (by linarith)
      obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
        (fun x₀ ↦ Metric.ball x₀ (r x₀ / 2)) (fun _ ↦ Metric.isOpen_ball)
        (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr_pos x))⟩)
      have hs_ne : s.Nonempty := by
        obtain ⟨x₀⟩ := hne
        obtain ⟨c, hc, _⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x₀))
        exact ⟨c, hc⟩
      let δ : ℝ := s.inf' hs_ne fun c ↦ r c / 2
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ ↦ half_pos (hr_pos c)
      refine ⟨δ, hδ_pos, fun h hh_pos hh_dist ↦ ?_⟩
      have hh_lt : h < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
      have hS_nonneg : 0 ≤ sSup { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧
          r = ∫ y, |w x y - w z y| ∂μ } :=
        Real.sSup_nonneg <| by rintro _ ⟨_, _, -, rfl⟩; exact integral_nonneg fun _ ↦ abs_nonneg _
      have hS_le : sSup { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧
          r = ∫ y, |w x y - w z y| ∂μ } ≤ ε / 2 := by
        refine Real.sSup_le ?_ (by linarith)
        rintro _ ⟨x, z, hxz, rfl⟩
        obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x))
        rw [Metric.mem_ball] at hxc
        have hδ_le : δ ≤ r c / 2 := Finset.inf'_le (f := fun c ↦ r c / 2) hcs
        have hxc' : dist x c < r c := by linarith [hr_pos c]
        have hzc : dist z c < r c := by
          have htri : dist z c ≤ dist z x + dist x c := dist_triangle z x c
          rw [dist_comm z x] at htri; linarith
        have h1 : ∫ y, |w x y - w c y| ∂μ < ε / 4 := hr_bound c x hxc'
        have h2 : ∫ y, |w c y - w z y| ∂μ < ε / 4 := by
          simpa only [abs_sub_comm (w c _)] using hr_bound c z hzc
        exact (integral_abs_sub_triangle hint x c z).trans (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nonneg]
      linarith
    · rw [not_nonempty_iff] at hne
      refine ⟨1, zero_lt_one, fun h _ _ ↦ ?_⟩
      have hemp : { r : ℝ | ∃ x z : Ω, dist x z ≤ h ∧ r = ∫ y, |w x y - w z y| ∂μ } = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro x; exact isEmptyElim x
      rw [hemp, Real.sSup_empty, dist_self]; exact hε

/-- For an `L¹`-continuous kernel `w`, the row `L¹`-norm map `x ↦ ∫ y, |w x y| ∂μ` is
continuous on `Ω`. -/
theorem IsL1ContinuousKernel.continuous_integral_abs {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) : Continuous fun x : Ω ↦ ∫ y, |w x y| ∂μ := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨δ, hδ, hb⟩ := (isL1ContinuousKernel_iff_forall_continuous.mp hw).2 x₀ ε hε
  exact ⟨δ, hδ, fun x hx ↦ by
    rw [Real.dist_eq]; exact (abs_integral_abs_sub_le hw.integrable x x₀).trans_lt (hb x hx)⟩

/-- Attainment of `MeasureTheory.l1ContinuousKernelNorm` on a nonempty compact metric space `Ω`:
there exists `x₀ : Ω` with `l1ContinuousKernelNorm μ w = ∫ y, |w x₀ y| ∂μ`. -/
theorem IsL1ContinuousKernel.exists_eq_integral_abs [Nonempty Ω] {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) :
    ∃ x₀ : Ω, l1ContinuousKernelNorm μ w = ∫ y, |w x₀ y| ∂μ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hw.continuous_integral_abs.continuousOn
  exact ⟨x₀, le_antisymm
    (l1ContinuousKernelNorm_le_of_forall (integral_nonneg fun _ ↦ abs_nonneg _)
      fun x ↦ hx₀ (Set.mem_univ x))
    (hw.integral_abs_le x₀)⟩

/-- `MeasureTheory.IsL1ContinuousKernel` is invariant under slicewise `μ`-a.e. equivalence. -/
theorem IsL1ContinuousKernel.congr {μ : Measure Ω} {w₁ w₂ : Ω → Ω → ℝ}
    (hw₁ : IsL1ContinuousKernel μ w₁) (h : ∀ x, w₁ x =ᵐ[μ] w₂ x) :
    IsL1ContinuousKernel μ w₂ := by
  rw [isL1ContinuousKernel_iff_forall_continuous] at hw₁ ⊢
  refine ⟨fun x ↦ (hw₁.1 x).congr (h x), fun x₀ ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := hw₁.2 x₀ ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have heq : ∫ y, |w₂ x y - w₂ x₀ y| ∂μ = ∫ y, |w₁ x y - w₁ x₀ y| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h x, h x₀] with y hyx hyx₀
    rw [hyx, hyx₀]
  rw [heq]; exact hb x hx

/-- The zero kernel is `L¹`-continuous. -/
theorem IsL1ContinuousKernel.zero (μ : Measure Ω) :
    IsL1ContinuousKernel μ (fun _ _ ↦ (0 : ℝ)) := by
  rw [isL1ContinuousKernel_iff_forall_continuous]
  exact ⟨fun _ ↦ integrable_zero _ _ _, fun _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simpa⟩⟩

/-- Negation preserves `MeasureTheory.IsL1ContinuousKernel`. -/
theorem IsL1ContinuousKernel.neg {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) : IsL1ContinuousKernel μ (fun x y ↦ -w x y) := by
  rw [isL1ContinuousKernel_iff_forall_continuous] at hw ⊢
  refine ⟨fun x ↦ (hw.1 x).neg, fun x₀ ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := hw.2 x₀ ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have heq : (fun y ↦ |-w x y - -w x₀ y|) = fun y ↦ |w x y - w x₀ y| :=
    funext fun y ↦ by rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
  rw [heq]; exact hb x hx

/-- Addition preserves `MeasureTheory.IsL1ContinuousKernel`. -/
theorem IsL1ContinuousKernel.add {μ : Measure Ω} {w₁ w₂ : Ω → Ω → ℝ}
    (hw₁ : IsL1ContinuousKernel μ w₁) (hw₂ : IsL1ContinuousKernel μ w₂) :
    IsL1ContinuousKernel μ (fun x y ↦ w₁ x y + w₂ x y) := by
  rw [isL1ContinuousKernel_iff_forall_continuous] at hw₁ hw₂ ⊢
  refine ⟨fun x ↦ (hw₁.1 x).add (hw₂.1 x), fun x₀ ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hw₁.2 x₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hw₂.2 x₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hi1 : Integrable (fun y ↦ |w₁ x y - w₁ x₀ y|) μ := ((hw₁.1 x).sub (hw₁.1 x₀)).abs
  have hi2 : Integrable (fun y ↦ |w₂ x y - w₂ x₀ y|) μ := ((hw₂.1 x).sub (hw₂.1 x₀)).abs
  have hmono : ∫ y, |(w₁ x y + w₂ x y) - (w₁ x₀ y + w₂ x₀ y)| ∂μ ≤
      (∫ y, |w₁ x y - w₁ x₀ y| ∂μ) + (∫ y, |w₂ x y - w₂ x₀ y| ∂μ) := by
    rw [← integral_add hi1 hi2]
    refine integral_mono (((hw₁.1 x).add (hw₂.1 x)).sub ((hw₁.1 x₀).add (hw₂.1 x₀))).abs
      (hi1.add hi2) fun y ↦ ?_
    calc |(w₁ x y + w₂ x y) - (w₁ x₀ y + w₂ x₀ y)|
        = |(w₁ x y - w₁ x₀ y) + (w₂ x y - w₂ x₀ y)| := by ring_nf
      _ ≤ |w₁ x y - w₁ x₀ y| + |w₂ x y - w₂ x₀ y| := abs_add_le _ _
  linarith [hb₁ x (hx.trans_le (min_le_left _ _)), hb₂ x (hx.trans_le (min_le_right _ _))]

/-- Subtraction preserves `MeasureTheory.IsL1ContinuousKernel`. -/
theorem IsL1ContinuousKernel.sub {μ : Measure Ω} {w₁ w₂ : Ω → Ω → ℝ}
    (hw₁ : IsL1ContinuousKernel μ w₁) (hw₂ : IsL1ContinuousKernel μ w₂) :
    IsL1ContinuousKernel μ (fun x y ↦ w₁ x y - w₂ x y) := by
  simpa only [sub_eq_add_neg] using hw₁.add hw₂.neg

/-- Scalar multiplication preserves `MeasureTheory.IsL1ContinuousKernel`. -/
theorem IsL1ContinuousKernel.smul {μ : Measure Ω} {w : Ω → Ω → ℝ} (c : ℝ)
    (hw : IsL1ContinuousKernel μ w) : IsL1ContinuousKernel μ (fun x y ↦ c * w x y) := by
  rw [isL1ContinuousKernel_iff_forall_continuous] at hw ⊢
  refine ⟨fun x ↦ (hw.1 x).const_mul c, fun x₀ ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; exact ⟨1, zero_lt_one, fun _ _ ↦ by simpa⟩
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hb⟩ := hw.2 x₀ (ε / |c|) (div_pos hε hcpos)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have heq : (fun y ↦ |c * w x y - c * w x₀ y|) = fun y ↦ |c| * |w x y - w x₀ y| :=
      funext fun y ↦ by rw [← mul_sub, abs_mul]
    rw [heq, integral_const_mul]
    exact (mul_lt_mul_of_pos_left (hb x hx) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')

/-- Finite sums preserve `MeasureTheory.IsL1ContinuousKernel`. -/
theorem IsL1ContinuousKernel.sum {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → Ω → ℝ} (hf : ∀ j ∈ s, IsL1ContinuousKernel μ (f j)) :
    IsL1ContinuousKernel μ (fun x y ↦ ∑ j ∈ s, f j x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsL1ContinuousKernel.zero μ
  | @insert a s ha ih =>
    have hsum : (fun x y ↦ ∑ j ∈ insert a s, f j x y) =
        fun x y ↦ f a x y + ∑ j ∈ s, f j x y :=
      funext fun x ↦ funext fun y ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Any separable kernel `(x, y) ↦ a x * b y` with `a : Ω → ℝ` continuous and `b : Ω → ℝ`
`μ`-integrable is `L¹`-continuous. -/
theorem IsL1ContinuousKernel.separable {μ : Measure Ω} {a b : Ω → ℝ}
    (ha : Continuous a) (hb : Integrable b μ) :
    IsL1ContinuousKernel μ (fun x y ↦ a x * b y) := by
  rw [isL1ContinuousKernel_iff_forall_continuous]
  refine ⟨fun x ↦ hb.const_mul (a x), fun x₀ ε hε ↦ ?_⟩
  set M : ℝ := (∫ y, |b y| ∂μ) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp ha x₀ (ε / M) (div_pos hε hM_pos)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have heq : (fun y ↦ |a x * b y - a x₀ * b y|) = fun y ↦ |a x - a x₀| * |b y| :=
    funext fun y ↦ by rw [← sub_mul, abs_mul]
  rw [heq, integral_const_mul]
  have ha_lt : |a x - a x₀| < ε / M := by simpa [Real.dist_eq] using hcont x hx
  calc |a x - a x₀| * ∫ y, |b y| ∂μ
      ≤ (ε / M) * ∫ y, |b y| ∂μ :=
        mul_le_mul_of_nonneg_right ha_lt.le (integral_nonneg fun _ ↦ abs_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Any `x`-independent integrable kernel `(x, y) ↦ b y` is `L¹`-continuous. -/
theorem IsL1ContinuousKernel.const_left {μ : Measure Ω} {b : Ω → ℝ} (hb : Integrable b μ) :
    IsL1ContinuousKernel μ (fun _ y ↦ b y) := by
  simpa only [one_mul] using
    IsL1ContinuousKernel.separable (a := fun _ ↦ (1 : ℝ)) continuous_const hb

/-- Any constant kernel `(x, y) ↦ c` is `L¹`-continuous under `[IsFiniteMeasure μ]`. -/
theorem IsL1ContinuousKernel.const (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) :
    IsL1ContinuousKernel μ (fun _ _ ↦ c) :=
  IsL1ContinuousKernel.const_left (integrable_const c)

/-- Any jointly continuous kernel `w : C(Ω × Ω, ℝ)` is `L¹`-continuous under
`[OpensMeasurableSpace Ω] [IsFiniteMeasure μ]`. -/
theorem IsL1ContinuousKernel.continuous [OpensMeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (w : C(Ω × Ω, ℝ)) :
    IsL1ContinuousKernel μ (fun x y ↦ w (x, y)) := by
  rw [isL1ContinuousKernel_iff_forall_continuous]
  have hint : ∀ x, Integrable (fun y ↦ w (x, y)) μ := fun x ↦ by
    let g : C(Ω, ℝ) := w.comp ((ContinuousMap.const Ω x).prodMk (ContinuousMap.id Ω))
    exact ⟨g.continuous.measurable.aestronglyMeasurable,
      .of_bounded (.of_forall (ContinuousMap.norm_coe_le_norm g))⟩
  refine ⟨hint, fun x₀ ε hε ↦ ?_⟩
  set M : ℝ := μ.real Set.univ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have hunif : UniformContinuous w := CompactSpace.uniformContinuous_of_continuous w.continuous
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuous_iff.mp hunif (ε / M) (div_pos hε hM_pos)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  calc ∫ y, |w (x, y) - w (x₀, y)| ∂μ
      ≤ ∫ _ : Ω, (ε / M) ∂μ := by
        refine integral_mono ((hint x).sub (hint x₀)).abs (integrable_const _) fun y ↦ ?_
        have hdist : dist (x, y) (x₀, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx
        simpa [Real.dist_eq] using (hb hdist).le
    _ = (ε / M) * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

end CompactDomain

/-! ### Section 2: Compact linear integral operator on `C(Ω, ℝ)` -/

section CompactKernelCLM

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- For an `L¹`-continuous kernel `w` and `u : C(Ω, ℝ)`, every slice `y ↦ w x y * u y` is
`μ`-integrable. -/
theorem IsL1ContinuousKernel.integrable_mul {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (u : C(Ω, ℝ)) (x : Ω) :
    Integrable (fun y ↦ w x y * u y) μ :=
  Integrable.mono' ((hw.integrable x).norm.mul_const ‖u‖)
    ((hw.integrable x).aestronglyMeasurable.mul u.continuous.measurable.aestronglyMeasurable)
    (.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm u y) (norm_nonneg _))

private theorem abs_integral_mul_sub_le {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (u : C(Ω, ℝ)) (x z : Ω) :
    |(∫ y, w x y * u y ∂μ) - (∫ y, w z y * u y ∂μ)| ≤
      (∫ y, |w x y - w z y| ∂μ) * ‖u‖ := by
  rw [← integral_sub (hw.integrable_mul u x) (hw.integrable_mul u z)]
  have hsub : (fun y ↦ w x y * u y - w z y * u y) = fun y ↦ (w x y - w z y) * u y :=
    funext fun y ↦ (sub_mul _ _ _).symm
  rw [hsub]
  calc |∫ y, (w x y - w z y) * u y ∂μ|
      = ‖∫ y, (w x y - w z y) * u y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖(w x y - w z y) * u y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, |w x y - w z y| * ‖u‖ ∂μ := by
        refine integral_mono ?_ (((hw.integrable x).sub (hw.integrable z)).abs.mul_const ‖u‖)
          fun y ↦ ?_
        · exact ((hw.integrable_mul u x).sub (hw.integrable_mul u z)).norm.congr
            (.of_forall fun y ↦ by simp [Pi.sub_apply, sub_mul])
        · rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm u y) (abs_nonneg _)
    _ = (∫ y, |w x y - w z y| ∂μ) * ‖u‖ := integral_mul_const _ _

/-- Continuity of `x ↦ ∫ y, w x y * u y ∂μ` for an `L¹`-continuous kernel `w` and `u : C(Ω, ℝ)`. -/
theorem IsL1ContinuousKernel.continuous_integral_mul {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (u : C(Ω, ℝ)) :
    Continuous fun x : Ω ↦ ∫ y, w x y * u y ∂μ := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  set M : ℝ := ‖u‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg u) zero_lt_one
  obtain ⟨δ, hδ, hb⟩ :=
    (isL1ContinuousKernel_iff_forall_continuous.mp hw).2 x₀ (ε / M) (div_pos hε hM_pos)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [Real.dist_eq]
  calc |(∫ y, w x y * u y ∂μ) - (∫ y, w x₀ y * u y ∂μ)|
      ≤ (∫ y, |w x y - w x₀ y| ∂μ) * ‖u‖ := abs_integral_mul_sub_le hw u x x₀
    _ ≤ (ε / M) * ‖u‖ := mul_le_mul_of_nonneg_right (hb x hx).le (norm_nonneg u)
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private theorem abs_integral_mul_le {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (u : C(Ω, ℝ)) (x : Ω) :
    |∫ y, w x y * u y ∂μ| ≤ l1ContinuousKernelNorm μ w * ‖u‖ := by
  calc |∫ y, w x y * u y ∂μ|
      = ‖∫ y, w x y * u y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖w x y * u y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, |w x y| * ‖u‖ ∂μ :=
        integral_mono (hw.integrable_mul u x).norm ((hw.integrable x).abs.mul_const ‖u‖)
          fun y ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm u y) (abs_nonneg _)
    _ = (∫ y, |w x y| ∂μ) * ‖u‖ := integral_mul_const _ _
    _ ≤ l1ContinuousKernelNorm μ w * ‖u‖ :=
        mul_le_mul_of_nonneg_right (hw.integral_abs_le x) (norm_nonneg u)

/-- The bounded linear integral operator `u ↦ (x ↦ ∫ y, w x y * u y ∂μ)` on `C(Ω, ℝ)` induced
by an `L¹`-continuous kernel `w : Ω → Ω → ℝ`. -/
@[expose]
def l1ContinuousKernelCLM (μ : Measure Ω) (w : Ω → Ω → ℝ) (hw : IsL1ContinuousKernel μ w) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ ∫ y, w x y * u y ∂μ, hw.continuous_integral_mul u⟩
      map_add' := fun u v ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, add_apply, mul_add]
        exact integral_add (hw.integrable_mul u x) (hw.integrable_mul v x)
      map_smul' := fun c u ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm (w x _) c]
        exact integral_const_mul c (fun y ↦ w x y * u y) }
    (l1ContinuousKernelNorm μ w)
    (fun u ↦ (ContinuousMap.norm_le _
      (mul_nonneg (l1ContinuousKernelNorm_nonneg μ w) (norm_nonneg u))).mpr fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_integral_mul_le hw u x)

/-- Definitional formula for `MeasureTheory.l1ContinuousKernelCLM`. -/
theorem l1ContinuousKernelCLM_def (μ : Measure Ω) (w : Ω → Ω → ℝ)
    (hw : IsL1ContinuousKernel μ w) (u : C(Ω, ℝ)) :
    (l1ContinuousKernelCLM μ w hw u : Ω → ℝ) = fun x ↦ ∫ y, w x y * u y ∂μ := rfl

@[simp, grind =]
theorem l1ContinuousKernelCLM_apply (μ : Measure Ω) (w : Ω → Ω → ℝ)
    (hw : IsL1ContinuousKernel μ w) (u : C(Ω, ℝ)) (x : Ω) :
    l1ContinuousKernelCLM μ w hw u x = ∫ y, w x y * u y ∂μ := rfl

/-- The zero kernel induces the zero operator on `C(Ω, ℝ)`. -/
theorem l1ContinuousKernelCLM_zero (μ : Measure Ω) :
    l1ContinuousKernelCLM μ (fun _ _ ↦ (0 : ℝ)) (IsL1ContinuousKernel.zero μ) = 0 := by
  ext u x; simp

/-- Linearity in the kernel: negation. -/
theorem l1ContinuousKernelCLM_neg {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) :
    l1ContinuousKernelCLM μ (fun x y ↦ -w x y) hw.neg = -l1ContinuousKernelCLM μ w hw := by
  ext u x
  simp only [l1ContinuousKernelCLM_apply, neg_apply, neg_apply, neg_mul, integral_neg]

/-- Linearity in the kernel: addition. -/
theorem l1ContinuousKernelCLM_add {μ : Measure Ω} {w₁ w₂ : Ω → Ω → ℝ}
    (hw₁ : IsL1ContinuousKernel μ w₁) (hw₂ : IsL1ContinuousKernel μ w₂) :
    l1ContinuousKernelCLM μ (fun x y ↦ w₁ x y + w₂ x y) (hw₁.add hw₂) =
      l1ContinuousKernelCLM μ w₁ hw₁ + l1ContinuousKernelCLM μ w₂ hw₂ := by
  ext u x
  simp only [l1ContinuousKernelCLM_apply, add_apply, add_apply, add_mul]
  exact integral_add (hw₁.integrable_mul u x) (hw₂.integrable_mul u x)

/-- Linearity in the kernel: subtraction. -/
theorem l1ContinuousKernelCLM_sub {μ : Measure Ω} {w₁ w₂ : Ω → Ω → ℝ}
    (hw₁ : IsL1ContinuousKernel μ w₁) (hw₂ : IsL1ContinuousKernel μ w₂) :
    l1ContinuousKernelCLM μ (fun x y ↦ w₁ x y - w₂ x y) (hw₁.sub hw₂) =
      l1ContinuousKernelCLM μ w₁ hw₁ - l1ContinuousKernelCLM μ w₂ hw₂ := by
  ext u x
  simp only [l1ContinuousKernelCLM_apply, sub_apply, sub_apply, sub_mul]
  exact integral_sub (hw₁.integrable_mul u x) (hw₂.integrable_mul u x)

/-- Linearity in the kernel: scalar multiplication. -/
theorem l1ContinuousKernelCLM_smul {μ : Measure Ω} {w : Ω → Ω → ℝ} (c : ℝ)
    (hw : IsL1ContinuousKernel μ w) :
    l1ContinuousKernelCLM μ (fun x y ↦ c * w x y) (hw.smul c) =
      c • l1ContinuousKernelCLM μ w hw := by
  ext u x
  simp only [l1ContinuousKernelCLM_apply, smul_apply, smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul]

/-- Linearity in the kernel: finite sums. -/
theorem l1ContinuousKernelCLM_sum {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → Ω → ℝ} (hf : ∀ j ∈ s, IsL1ContinuousKernel μ (f j)) :
    l1ContinuousKernelCLM μ (fun x y ↦ ∑ j ∈ s, f j x y) (IsL1ContinuousKernel.sum s hf) =
      ∑ j ∈ s.attach, l1ContinuousKernelCLM μ (f j.val) (hf j.val j.property) := by
  ext u x
  simp only [l1ContinuousKernelCLM_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_sum, Finset.sum_mul]
  rw [integral_finsetSum s fun j hj ↦ (hf j hj).integrable_mul u x, ← Finset.sum_attach s]

/-- Bridge to `IntegralEquation.fredholmIntegralCLM`: for a jointly continuous kernel
`w : C(Ω × Ω, ℝ)` and finite measure `μ`, `l1ContinuousKernelCLM` coincides with
`IntegralEquation.fredholmIntegralCLM`. -/
theorem l1ContinuousKernelCLM_eq_fredholmIntegralCLM (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : C(Ω × Ω, ℝ)) :
    l1ContinuousKernelCLM μ (fun x y ↦ w (x, y)) (IsL1ContinuousKernel.continuous μ w) =
      IntegralEquation.fredholmIntegralCLM μ w := by
  ext u x
  simp only [l1ContinuousKernelCLM_apply, IntegralEquation.fredholmIntegralCLM_apply]

/-- Operator norm upper bound: `‖l1ContinuousKernelCLM μ w hw‖ ≤ l1ContinuousKernelNorm μ w`. -/
theorem norm_l1ContinuousKernelCLM_le (μ : Measure Ω) (w : Ω → Ω → ℝ)
    (hw : IsL1ContinuousKernel μ w) :
    ‖l1ContinuousKernelCLM μ w hw‖ ≤ l1ContinuousKernelNorm μ w :=
  LinearMap.mkContinuous_norm_le _ (l1ContinuousKernelNorm_nonneg μ w) _

/-- Pointwise norm bound:
`‖l1ContinuousKernelCLM μ w hw u‖ ≤ l1ContinuousKernelNorm μ w * ‖u‖`. -/
theorem norm_l1ContinuousKernelCLM_apply_le (μ : Measure Ω) (w : Ω → Ω → ℝ)
    (hw : IsL1ContinuousKernel μ w) (u : C(Ω, ℝ)) :
    ‖l1ContinuousKernelCLM μ w hw u‖ ≤ l1ContinuousKernelNorm μ w * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (norm_l1ContinuousKernelCLM_le μ w hw) (norm_nonneg u))

/-- **Atkinson–Fredholm compactness theorem**: every `L¹`-continuous kernel on a compact metric
measure space induces a compact linear operator on `C(Ω, ℝ)` (by Arzelà–Ascoli). -/
theorem isCompactOperator_l1ContinuousKernelCLM (μ : Measure Ω) (w : Ω → Ω → ℝ)
    (hw : IsL1ContinuousKernel μ w) :
    IsCompactOperator (l1ContinuousKernelCLM μ w hw) := by
  let T : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) := l1ContinuousKernelCLM μ w hw
  change IsCompactOperator (T : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ))
    zero_lt_one]
  let e : C(Ω, ℝ) ≃ₜ (Ω →ᵇ ℝ) :=
    (ContinuousMap.linearIsometryBoundedOfCompact Ω ℝ ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  let M : ℝ := l1ContinuousKernelNorm μ w
  refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc _ ?_ ?_
  · rintro _ x ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    exact abs_le.mp <| (abs_integral_mul_le hw u x).trans <|
      (mul_le_mul_of_nonneg_left hu_norm (l1ContinuousKernelNorm_nonneg μ w)).trans_eq (mul_one M)
  · intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := (isL1ContinuousKernel_iff_forall_continuous.mp hw).2 x₀ ε hε
    refine ⟨δ, hδ, fun x hx ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hdist : dist (e (T u) x₀) (e (T u) x) = |T u x - T u x₀| := by
      rw [dist_comm]; simp [e, Real.dist_eq]
    change dist (e (T u) x₀) (e (T u) x) < ε
    rw [hdist]
    calc |T u x - T u x₀|
        ≤ (∫ y, |w x y - w x₀ y| ∂μ) * ‖u‖ := abs_integral_mul_sub_le hw u x x₀
      _ ≤ (∫ y, |w x y - w x₀ y| ∂μ) * 1 :=
          mul_le_mul_of_nonneg_left hu_norm (integral_nonneg fun _ ↦ abs_nonneg _)
      _ = ∫ y, |w x y - w x₀ y| ∂μ := mul_one _
      _ < ε := hb x hx

end CompactKernelCLM

/-! ### Section 3: Exact operator norm identity on Borel finite measure spaces -/

section ExactNorm

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private theorem abs_sub_clamp_le {a b : ℝ} (ha : |a| ≤ 1) :
    |a - max (-1) (min 1 b)| ≤ |a - b| := by
  rcases abs_le.mp ha with ⟨ha1, ha2⟩
  rcases le_total b 1 with hb1 | hb1
  · rw [min_eq_right hb1]
    rcases le_total (-1) b with hb2 | hb2
    · rw [max_eq_right hb2]
    · rw [max_eq_left hb2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_left hb1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private theorem exists_continuous_norm_le_one_integral_abs_sub_lt {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C(Ω, ℝ), ‖u‖ ≤ 1 ∧ (∫ y, |f y| ∂μ) - ε < ∫ y, f y * u y ∂μ := by
  let f₀ : Ω → ℝ := hf.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_abs_meas : Measurable (fun y ↦ |f₀ y|) := continuous_abs.measurable.comp hf₀_meas
  have hf₀_int : Integrable f₀ μ := hf.congr hf_ae
  let s : Ω → ℝ := fun y ↦ if 0 ≤ f₀ y then 1 else -1
  have hs_meas : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const hf₀_meas) measurable_const measurable_const
  have hs_abs : ∀ y, |s y| ≤ 1 := fun y ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hfs : ∀ y, f₀ y * s y = |f₀ y| := fun y ↦ by
    dsimp only [s]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  have hs_int : Integrable s μ :=
    ⟨hs_meas.aestronglyMeasurable,
      .of_bounded (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hs_abs y)⟩
  let tail : ℕ → Ω → ℝ := fun M y ↦
    ({y : Ω | (M : ℝ) < |f₀ y|}).indicator (fun y ↦ |f₀ y|) y
  have htail_meas : ∀ M, AEStronglyMeasurable (tail M) μ := fun M ↦
    hf₀_int.abs.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hf₀_abs_meas)
  have htail_bound : ∀ M, ∀ᵐ y ∂μ, ‖tail M y‖ ≤ |f₀ y| := fun M ↦ .of_forall fun y ↦ by
    dsimp only [tail]
    by_cases hy : (M : ℝ) < |f₀ y|
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_abs]
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact abs_nonneg _
  have htail_lim : ∀ᵐ y ∂μ, Filter.Tendsto (fun M ↦ tail M y) Filter.atTop (nhds 0) :=
    .of_forall fun y ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f₀ y|) fun M hM ↦ by
      exact Set.indicator_of_notMem
        (not_lt.mpr ((Nat.le_ceil |f₀ y|).trans (Nat.cast_le.mpr hM))) _
  have htail_tendsto : Filter.Tendsto (fun M ↦ ∫ y, tail M y ∂μ) Filter.atTop (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun y ↦ |f₀ y|) htail_meas hf₀_int.abs htail_bound htail_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / 4) (by linarith)
  let M : ℕ := max N 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have htail_lt : ∫ y, tail M y ∂μ < ε / 4 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN M (le_max_left N 1))
  obtain ⟨g, hg_le, hg_int⟩ :=
    hs_int.exists_boundedContinuous_integral_sub_le (ε := ε / (4 * (M : ℝ))) (by positivity)
  let u : C(Ω, ℝ) := ⟨fun y ↦ max (-1) (min 1 (g y)), by fun_prop⟩
  have hu_abs : ∀ y, |u y| ≤ 1 := fun y ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hu_norm : ‖u‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun y ↦ by
    rw [Real.norm_eq_abs]; exact hu_abs y
  have hfu_int : Integrable (fun y ↦ f₀ y * u y) μ :=
    Integrable.mono' hf₀_int.norm
      (hf₀_int.aestronglyMeasurable.mul u.continuous.measurable.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs (u y)]
        exact mul_le_of_le_one_right (norm_nonneg _) (hu_abs y))
  have htail_int : Integrable (tail M) μ :=
    hf₀_int.abs.indicator (measurableSet_lt measurable_const hf₀_abs_meas)
  have hsg_int : Integrable (fun y ↦ (M : ℝ) * ‖s y - g y‖) μ :=
    (hs_int.sub hg_int).norm.const_mul (M : ℝ)
  have hdiff_le : (∫ y, |f₀ y| ∂μ) - (∫ y, f₀ y * u y ∂μ) < ε := by
    rw [← integral_sub hf₀_int.abs hfu_int]
    have hpt : ∀ y, |f₀ y| - f₀ y * u y ≤ (M : ℝ) * ‖s y - g y‖ + 2 * tail M y := fun y ↦ by
      have h1 : |f₀ y| - f₀ y * u y = f₀ y * (s y - u y) := by rw [mul_sub, hfs y]
      rw [h1]
      have h2 : f₀ y * (s y - u y) ≤ |f₀ y| * |s y - u y| := by
        simpa only [abs_mul] using le_abs_self (f₀ y * (s y - u y))
      by_cases hy : (M : ℝ) < |f₀ y|
      · have hsu : |s y - u y| ≤ 2 :=
          (abs_sub _ _).trans ((add_le_add (hs_abs y) (hu_abs y)).trans_eq (by norm_num))
        have htail_eq : tail M y = |f₀ y| := Set.indicator_of_mem hy _
        have hnonneg : 0 ≤ (M : ℝ) * ‖s y - g y‖ := mul_nonneg hM_pos.le (norm_nonneg _)
        have hmul : |f₀ y| * |s y - u y| ≤ 2 * |f₀ y| := by
          calc |f₀ y| * |s y - u y| ≤ |f₀ y| * 2 := mul_le_mul_of_nonneg_left hsu (abs_nonneg _)
            _ = 2 * |f₀ y| := mul_comm _ _
        linarith
      · have hclamp : |s y - u y| ≤ ‖s y - g y‖ := by
          rw [Real.norm_eq_abs]; exact abs_sub_clamp_le (hs_abs y)
        have htail_nonneg : 0 ≤ tail M y := Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) y
        have hmul : |f₀ y| * |s y - u y| ≤ (M : ℝ) * ‖s y - g y‖ :=
          mul_le_mul (not_lt.mp hy) hclamp (abs_nonneg _) hM_pos.le
        linarith
    have hstep : ∫ y, (|f₀ y| - f₀ y * u y) ∂μ ≤
        (M : ℝ) * (∫ y, ‖s y - g y‖ ∂μ) + 2 * (∫ y, tail M y ∂μ) := by
      calc ∫ y, (|f₀ y| - f₀ y * u y) ∂μ
          ≤ ∫ y, ((M : ℝ) * ‖s y - g y‖ + 2 * tail M y) ∂μ :=
            integral_mono (hf₀_int.abs.sub hfu_int) (hsg_int.add (htail_int.const_mul 2)) hpt
        _ = (M : ℝ) * (∫ y, ‖s y - g y‖ ∂μ) + 2 * (∫ y, tail M y ∂μ) := by
            rw [integral_add hsg_int (htail_int.const_mul 2), integral_const_mul,
              integral_const_mul]
    have hterm1 : (M : ℝ) * (∫ y, ‖s y - g y‖ ∂μ) ≤ ε / 4 := by
      calc (M : ℝ) * (∫ y, ‖s y - g y‖ ∂μ)
          ≤ (M : ℝ) * (ε / (4 * (M : ℝ))) := mul_le_mul_of_nonneg_left hg_le hM_pos.le
        _ = ε / 4 := by field_simp [hM_pos.ne']
    linarith
  have heq_abs : ∫ y, |f y| ∂μ = ∫ y, |f₀ y| ∂μ :=
    integral_congr_ae (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have heq_mul : ∫ y, f y * u y ∂μ = ∫ y, f₀ y * u y ∂μ :=
    integral_congr_ae (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  exact ⟨u, hu_norm, by linarith⟩

/-- **Exact operator norm identity on `C(Ω, ℝ)`**: on a compact metric Borel space with a finite
measure `μ`, the operator norm of `MeasureTheory.l1ContinuousKernelCLM μ w hw` equals
`MeasureTheory.l1ContinuousKernelNorm μ w` (covering both empty and nonempty `Ω`). -/
theorem norm_l1ContinuousKernelCLM_eq (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : Ω → Ω → ℝ) (hw : IsL1ContinuousKernel μ w) :
    ‖l1ContinuousKernelCLM μ w hw‖ = l1ContinuousKernelNorm μ w := by
  refine le_antisymm (norm_l1ContinuousKernelCLM_le μ w hw) ?_
  refine l1ContinuousKernelNorm_le_of_forall (norm_nonneg _) fun x₀ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu_norm, hlt⟩ :=
    exists_continuous_norm_le_one_integral_abs_sub_lt (hw.integrable x₀) hε
  have hbound : ∫ y, w x₀ y * u y ∂μ ≤ ‖l1ContinuousKernelCLM μ w hw‖ := by
    calc ∫ y, w x₀ y * u y ∂μ
        = l1ContinuousKernelCLM μ w hw u x₀ := rfl
      _ ≤ |l1ContinuousKernelCLM μ w hw u x₀| := le_abs_self _
      _ = ‖l1ContinuousKernelCLM μ w hw u x₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖l1ContinuousKernelCLM μ w hw u‖ := ContinuousMap.norm_coe_le_norm _ x₀
      _ ≤ ‖l1ContinuousKernelCLM μ w hw‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
      _ ≤ ‖l1ContinuousKernelCLM μ w hw‖ * 1 :=
          mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
      _ = ‖l1ContinuousKernelCLM μ w hw‖ := mul_one _
  linarith

/-- On a nonempty compact metric Borel space with finite measure `μ`, the exact operator norm of
`MeasureTheory.l1ContinuousKernelCLM μ w hw` is attained as the row `L¹` integral at some
`x₀ : Ω`. -/
theorem exists_norm_l1ContinuousKernelCLM_eq_integral_abs [Nonempty Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (w : Ω → Ω → ℝ) (hw : IsL1ContinuousKernel μ w) :
    ∃ x₀ : Ω, ‖l1ContinuousKernelCLM μ w hw‖ = ∫ y, |w x₀ y| ∂μ := by
  rw [norm_l1ContinuousKernelCLM_eq μ w hw]
  exact hw.exists_eq_integral_abs

end ExactNorm

/-! ### Section 4: Lagrange-projected integral operators and residual kernels -/

section LagrangeResidual

variable {Ω ι : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [Fintype ι]

/-- The Lagrange-interpolated kernel `(z, y) ↦ ∑ j, L j z * w (x j) y` associated to an
`L¹`-continuous kernel `w` is `L¹`-continuous. -/
theorem IsL1ContinuousKernel.lagrangeProjector {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (x : ι → Ω) (L : ι → C(Ω, ℝ)) :
    IsL1ContinuousKernel μ (fun z y ↦ ∑ j, L j z * w (x j) y) :=
  IsL1ContinuousKernel.sum Finset.univ fun j _ ↦
    IsL1ContinuousKernel.separable (L j).continuous (hw.integrable (x j))

/-- The collocation residual kernel `(z, y) ↦ w z y - ∑ j, L j z * w (x j) y` associated to an
`L¹`-continuous kernel `w` is `L¹`-continuous. -/
theorem IsL1ContinuousKernel.sub_lagrangeProjector {μ : Measure Ω} {w : Ω → Ω → ℝ}
    (hw : IsL1ContinuousKernel μ w) (x : ι → Ω) (L : ι → C(Ω, ℝ)) :
    IsL1ContinuousKernel μ (fun z y ↦ w z y - ∑ j, L j z * w (x j) y) :=
  hw.sub (hw.lagrangeProjector x L)

/-- Composing `IntegralEquation.lagrangeProjectorCLM x L` on the left with
`MeasureTheory.l1ContinuousKernelCLM μ w hw` yields the `L¹`-continuous kernel operator with
kernel `(z, y) ↦ ∑ j, L j z * w (x j) y`. -/
theorem lagrangeProjectorCLM_comp_l1ContinuousKernelCLM [OpensMeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → Ω → ℝ) (hw : IsL1ContinuousKernel μ w)
    (x : ι → Ω) (L : ι → C(Ω, ℝ)) :
    (IntegralEquation.lagrangeProjectorCLM x L).comp (l1ContinuousKernelCLM μ w hw) =
      l1ContinuousKernelCLM μ (fun z y ↦ ∑ j, L j z * w (x j) y) (hw.lagrangeProjector x L) := by
  ext u z
  rw [ContinuousLinearMap.comp_apply, IntegralEquation.lagrangeProjectorCLM_apply_eval,
    l1ContinuousKernelCLM_apply]
  simp only [l1ContinuousKernelCLM_apply, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun j _ ↦ by
    simpa only [mul_assoc] using (hw.integrable_mul u (x j)).const_mul (L j z)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- Operator residual representation for a Lagrange projector `P = lagrangeProjectorCLM x L`:
`W - P ∘L W` is the `L¹`-continuous kernel operator with residual kernel
`(z, y) ↦ w z y - ∑ j, L j z * w (x j) y`. -/
theorem l1ContinuousKernelCLM_sub_lagrangeProjectorCLM_comp [OpensMeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → Ω → ℝ) (hw : IsL1ContinuousKernel μ w)
    (x : ι → Ω) (L : ι → C(Ω, ℝ)) :
    l1ContinuousKernelCLM μ w hw -
        (IntegralEquation.lagrangeProjectorCLM x L).comp (l1ContinuousKernelCLM μ w hw) =
      l1ContinuousKernelCLM μ (fun z y ↦ w z y - ∑ j, L j z * w (x j) y)
        (hw.sub_lagrangeProjector x L) := by
  rw [lagrangeProjectorCLM_comp_l1ContinuousKernelCLM, ← l1ContinuousKernelCLM_sub]

/-- **Exact collocation residual operator norm**: on a compact metric Borel space with finite
measure `μ`, `‖W - P ∘L W‖` equals the `L¹`-continuous kernel norm of the residual kernel
`(z, y) ↦ w z y - ∑ j, L j z * w (x j) y`. -/
theorem norm_l1ContinuousKernelCLM_sub_lagrangeProjectorCLM_comp [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (w : Ω → Ω → ℝ) (hw : IsL1ContinuousKernel μ w)
    (x : ι → Ω) (L : ι → C(Ω, ℝ)) :
    ‖l1ContinuousKernelCLM μ w hw -
        (IntegralEquation.lagrangeProjectorCLM x L).comp (l1ContinuousKernelCLM μ w hw)‖ =
      l1ContinuousKernelNorm μ (fun z y ↦ w z y - ∑ j, L j z * w (x j) y) := by
  rw [l1ContinuousKernelCLM_sub_lagrangeProjectorCLM_comp, norm_l1ContinuousKernelCLM_eq]

end LagrangeResidual

/-! ### Section 5: Examples on `[0, 1]` -/

section Witnesses

private theorem unitIcc_comap_volume_univ :
    ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) Set.univ = 1 := by
  have hemb := MeasurableEmbedding.subtypeVal (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

/-- On the compact interval `Set.Icc (0 : ℝ) 1` equipped with Lebesgue measure, the constant-one
kernel satisfies `MeasureTheory.IsL1ContinuousKernel`. -/
theorem isL1ContinuousKernel_const_unitIcc :
    IsL1ContinuousKernel
      ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (fun _ _ ↦ (1 : ℝ)) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) :=
    ⟨by rw [unitIcc_comap_volume_univ]; exact ENNReal.one_lt_top⟩
  exact IsL1ContinuousKernel.const _ 1

/-- On the compact interval `Set.Icc (0 : ℝ) 1` equipped with Lebesgue measure, the step kernel
`(x, y) ↦ if x ≤ 1 / 2 then 1 else 0` does not satisfy `MeasureTheory.IsL1ContinuousKernel`. -/
theorem not_isL1ContinuousKernel_step_unitIcc :
    ¬ IsL1ContinuousKernel
      ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (fun x _ ↦ if (x : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0) := by
  intro hw
  let μ : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  have hμ_univ : μ Set.univ = 1 := unitIcc_comap_volume_univ
  obtain ⟨δ, hδ, hb⟩ :=
    (isL1ContinuousKernel_iff_forall_continuous.mp hw).2 ⟨1 / 2, by norm_num⟩ (1 / 2) (by norm_num)
  let t : ℝ := min 1 (1 / 2 + δ / 2)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  let x : Set.Icc (0 : ℝ) 1 := ⟨t, ht_mem⟩
  have hx_gt : (1 / 2 : ℝ) < (x : ℝ) := lt_min (by norm_num) (by linarith)
  have hdist : dist x ⟨1 / 2, by norm_num⟩ < δ := by
    change |t - 1 / 2| < δ
    rw [abs_of_pos (sub_pos.mpr hx_gt)]
    linarith [min_le_right (1 : ℝ) (1 / 2 + δ / 2)]
  have hlt := hb x hdist
  have hconst : (fun _ : Set.Icc (0 : ℝ) 1 ↦
      |(if (x : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0) -
        (if ((⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0)|) =
      fun _ ↦ (1 : ℝ) := by
    ext _
    simp only [not_le.mpr hx_gt, le_rfl, ↓reduceIte]
    norm_num
  rw [hconst, integral_const, smul_eq_mul, mul_one, Measure.real, hμ_univ,
    ENNReal.toReal_one] at hlt
  linarith

end Witnesses

end MeasureTheory

end
