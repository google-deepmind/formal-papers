/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FreeBoundary.NormalGraph
public import PaperLib.Analysis.FreeBoundary.Torsion
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasi-Static Droplet Free-Boundary Flow

Formulates the quasi-static droplet free-boundary evolution over any smooth connected bounded
domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`) in normal-graph coordinates `Ω(ρ(t))`, defining the outward normal
velocity `TauCeti.PDE.dropletNormalVelocity`, classical solutions
`TauCeti.PDE.IsClassicalDropletSolution`, and the contact-line concavity growth condition
`TauCeti.PDE.IsConcavityGrowthSpeed`, together with initial-velocity extraction and positive and
negative power-law mobility witnesses.

## Main declarations

* `TauCeti.PDE.dropletNormalVelocity`, `TauCeti.PDE.dropletNormalVelocity_def`,
  `TauCeti.PDE.dropletNormalVelocity_eq_of_hasDerivWithinAt`,
  `TauCeti.PDE.dropletNormalVelocity_zero`: outward normal velocity `V_ρ(z, t)` of the moving
  normal-graph boundary `normalGraphDomain`.
* `TauCeti.PDE.IsClassicalDropletSolution`, `TauCeti.PDE.isClassicalDropletSolution_def`,
  `TauCeti.PDE.isClassicalDropletSolution_iff`: classical solution predicate for
  `ρ ∈ C([0, T], C^{2,α}(∂Ω₀)) ∩ C¹([0, T], C^{1,α}(∂Ω₀))` obeying `V = F(‖∇ u_t‖)`.
* `TauCeti.PDE.IsClassicalDropletSolution.pos_time`,
  `TauCeti.PDE.IsClassicalDropletSolution.init_eq_zero`,
  `TauCeti.PDE.IsClassicalDropletSolution.continuousOn`,
  `TauCeti.PDE.IsClassicalDropletSolution.boundaryC1Norm_lt_threshold`,
  `TauCeti.PDE.IsClassicalDropletSolution.boundaryC1Norm_le_threshold`,
  `TauCeti.PDE.IsClassicalDropletSolution.isC2AlphaDomain`,
  `TauCeti.PDE.hasDerivWithinAt_boundaryEval_zero_of_isClassicalDropletSolution`: extraction API
  and initial normal-velocity identity at `t = 0`.
* `TauCeti.PDE.IsConcavityGrowthSpeed`, `TauCeti.PDE.isConcavityGrowthSpeed_def`,
  `TauCeti.PDE.isConcavityGrowthSpeed_iff`: real-analytic strictly increasing speed law with
  `lim_{r → 0⁺} F''(r) / F'(r) ≥ γ > 0`.
* `TauCeti.PDE.isConcavityGrowthSpeed_cube_sub_one`,
  `TauCeti.PDE.isConcavityGrowthSpeed_sq_sub_one`,
  `TauCeti.PDE.not_isConcavityGrowthSpeed_id`,
  `TauCeti.PDE.not_isConcavityGrowthSpeed_neg`: canonical positive and negative speed-law
  witnesses (`r³ - 1`, `r² - 1`, `r`, `-r`).

## References

* Albert Chau, Ben Weinkove, *Instantaneous convexity breaking for the quasi-static droplet
  model*, arXiv:2210.12281 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

/-! ### Outward Normal Velocity and Classical Droplet Solutions -/

section ClassicalSolution

/-- Outward normal velocity `V_ρ(z, t) = ∂_t ρ(t)(z) ⟪ν₀(z), n_{ρ(t)}(z + ρ(t)(z) ν₀(z))⟫` of
the evolving normal-graph boundary `normalGraphDomain hn hΩ₀ (ρ t)` within `[0, T]`. -/
def dropletNormalVelocity {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα1 : α ≤ 1) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀)
    (T t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  boundaryEval hΩ₀.isBounded
    (derivWithin (fun s ↦ boundaryInclusionOrderL 1 hα1 Ω₀ (ρ s)) (Icc 0 T) t) z *
    ⟪c1OutwardNormal (by omega) Ω₀ z,
      c1OutwardNormal (by omega) (normalGraphDomain hn hΩ₀ (ρ t))
        (z + boundaryEval hΩ₀.isBounded (ρ t) z •
          c1OutwardNormal (by omega) Ω₀ z)⟫_ℝ

/-- Unfolding equality for `TauCeti.PDE.dropletNormalVelocity`. -/
theorem dropletNormalVelocity_def {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα1 : α ≤ 1) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀)
    (T t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    dropletNormalVelocity hn hΩ₀ hα1 ρ T t z =
      boundaryEval hΩ₀.isBounded
        (derivWithin (fun s ↦ boundaryInclusionOrderL 1 hα1 Ω₀ (ρ s)) (Icc 0 T) t) z *
        ⟪c1OutwardNormal (by omega) Ω₀ z,
          c1OutwardNormal (by omega) (normalGraphDomain hn hΩ₀ (ρ t))
            (z + boundaryEval hΩ₀.isBounded (ρ t) z •
              c1OutwardNormal (by omega) Ω₀ z)⟫_ℝ := by
  rw [dropletNormalVelocity]

/-- Evaluation of `dropletNormalVelocity` when the `C^{1,α}` derivative within `[0, T]` is
explicitly known (`0 < T`). -/
theorem dropletNormalVelocity_eq_of_hasDerivWithinAt {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα1 : α ≤ 1) {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀} {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) {v : BoundaryCkAlphaSpace 1 α Ω₀}
    (hv : HasDerivWithinAt (fun s ↦ boundaryInclusionOrderL 1 hα1 Ω₀ (ρ s)) v (Icc 0 T) t)
    (z : EuclideanSpace ℝ (Fin n)) :
    dropletNormalVelocity hn hΩ₀ hα1 ρ T t z =
      boundaryEval hΩ₀.isBounded v z *
        ⟪c1OutwardNormal (by omega) Ω₀ z,
          c1OutwardNormal (by omega) (normalGraphDomain hn hΩ₀ (ρ t))
            (z + boundaryEval hΩ₀.isBounded (ρ t) z •
              c1OutwardNormal (by omega) Ω₀ z)⟫_ℝ := by
  rw [dropletNormalVelocity_def, hv.derivWithin (uniqueDiffOn_Icc hT t ht)]

/-- At `t = 0` with `ρ 0 = 0`, the outward normal velocity at `z ∈ frontier Ω₀` reduces directly to
`boundaryEval hΩ₀.isBounded v z` because `normalGraphDomain` agrees with `Ω₀` and `‖ν₀(z)‖ = 1`. -/
theorem dropletNormalVelocity_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα1 : α ≤ 1) {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀} {T : ℝ} (hT : 0 < T)
    (h0 : ρ 0 = 0) {v : BoundaryCkAlphaSpace 1 α Ω₀}
    (hv : HasDerivWithinAt (fun s ↦ boundaryInclusionOrderL 1 hα1 Ω₀ (ρ s)) v (Icc 0 T) 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    dropletNormalVelocity hn hΩ₀ hα1 ρ T 0 z = boundaryEval hΩ₀.isBounded v z := by
  rw [dropletNormalVelocity_eq_of_hasDerivWithinAt hn hΩ₀ hα1 hT ⟨le_rfl, hT.le⟩ hv z,
    h0, normalGraphDomain_zero, boundaryEval_zero, zero_smul, add_zero,
    real_inner_self_eq_norm_sq, norm_c1OutwardNormal (hΩ₀.isC1Domain hn) hz, one_pow, mul_one]

/-- Predicate expressing that `ρ : ℝ → C^{2,α}(frontier Ω₀)` is a classical solution of the
quasi-static droplet model on `[0, T]` (`0 < T`) with initial domain `Ω₀` and speed law `F`. -/
def IsClassicalDropletSolution {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (F : ℝ → ℝ) (T : ℝ)
    (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀) : Prop :=
  0 < T ∧ ρ 0 = 0 ∧ ContinuousOn ρ (Icc 0 T) ∧
    (∃ ρ' : ℝ → BoundaryCkAlphaSpace 1 α Ω₀,
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun s ↦ boundaryInclusionOrderL 1 hα1.le Ω₀ (ρ s))
          (ρ' t) (Icc 0 T) t) ∧
      ContinuousOn ρ' (Icc 0 T)) ∧
    sSup ((fun t ↦ boundaryC1Norm Ω₀ (ρ t)) '' Icc 0 T) < normalGraphThreshold hn hΩ₀ ∧
    ∀ t ∈ Icc 0 T, ∀ ht : boundaryC1Norm Ω₀ (ρ t) ≤ normalGraphThreshold hn hΩ₀,
      ∀ z ∈ frontier Ω₀,
        dropletNormalVelocity hn hΩ₀ hα1.le ρ T t z =
          F ‖normalizedTorsionGrad (by omega) hα hα1
            (isC2AlphaDomain_normalGraphDomain hn hΩ₀ hα1.le (ρ t) ht)
            (z + boundaryEval hΩ₀.isBounded (ρ t) z • c1OutwardNormal (by omega) Ω₀ z)‖

/-- Unfolding equality for `TauCeti.PDE.IsClassicalDropletSolution`. -/
theorem isClassicalDropletSolution_def {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (F : ℝ → ℝ) (T : ℝ)
    (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀) :
    IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ =
      (0 < T ∧ ρ 0 = 0 ∧ ContinuousOn ρ (Icc 0 T) ∧
        (∃ ρ' : ℝ → BoundaryCkAlphaSpace 1 α Ω₀,
          (∀ t ∈ Icc 0 T,
            HasDerivWithinAt (fun s ↦ boundaryInclusionOrderL 1 hα1.le Ω₀ (ρ s))
              (ρ' t) (Icc 0 T) t) ∧
          ContinuousOn ρ' (Icc 0 T)) ∧
        sSup ((fun t ↦ boundaryC1Norm Ω₀ (ρ t)) '' Icc 0 T) < normalGraphThreshold hn hΩ₀ ∧
        ∀ t ∈ Icc 0 T, ∀ ht : boundaryC1Norm Ω₀ (ρ t) ≤ normalGraphThreshold hn hΩ₀,
          ∀ z ∈ frontier Ω₀,
            dropletNormalVelocity hn hΩ₀ hα1.le ρ T t z =
              F ‖normalizedTorsionGrad (by omega) hα hα1
                (isC2AlphaDomain_normalGraphDomain hn hΩ₀ hα1.le (ρ t) ht)
                (z + boundaryEval hΩ₀.isBounded (ρ t) z •
                  c1OutwardNormal (by omega) Ω₀ z)‖) := by
  rw [IsClassicalDropletSolution]

/-- Logical equivalence characterization of `TauCeti.PDE.IsClassicalDropletSolution`. -/
@[simp, grind =]
theorem isClassicalDropletSolution_iff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (F : ℝ → ℝ) (T : ℝ)
    (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀) :
    IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ ↔
      0 < T ∧ ρ 0 = 0 ∧ ContinuousOn ρ (Icc 0 T) ∧
        (∃ ρ' : ℝ → BoundaryCkAlphaSpace 1 α Ω₀,
          (∀ t ∈ Icc 0 T,
            HasDerivWithinAt (fun s ↦ boundaryInclusionOrderL 1 hα1.le Ω₀ (ρ s))
              (ρ' t) (Icc 0 T) t) ∧
          ContinuousOn ρ' (Icc 0 T)) ∧
        sSup ((fun t ↦ boundaryC1Norm Ω₀ (ρ t)) '' Icc 0 T) < normalGraphThreshold hn hΩ₀ ∧
        ∀ t ∈ Icc 0 T, ∀ ht : boundaryC1Norm Ω₀ (ρ t) ≤ normalGraphThreshold hn hΩ₀,
          ∀ z ∈ frontier Ω₀,
            dropletNormalVelocity hn hΩ₀ hα1.le ρ T t z =
              F ‖normalizedTorsionGrad (by omega) hα hα1
                (isC2AlphaDomain_normalGraphDomain hn hΩ₀ hα1.le (ρ t) ht)
                (z + boundaryEval hΩ₀.isBounded (ρ t) z •
                  c1OutwardNormal (by omega) Ω₀ z)‖ := by
  rw [isClassicalDropletSolution_def]

/-- Positive existence horizon `0 < T` of a classical droplet solution. -/
theorem IsClassicalDropletSolution.pos_time {n : ℕ} {hn : 2 ≤ n}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {hΩ₀ : IsSmoothConnectedDomain Ω₀}
    {α : ℝ≥0} {hα : 0 < α} {hα1 : α < 1} {F : ℝ → ℝ} {T : ℝ}
    {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (hsol : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ) : 0 < T :=
  (isClassicalDropletSolution_iff hn hΩ₀ hα hα1 F T ρ).mp hsol |>.1

/-- Initial vanishing `ρ 0 = 0` of a classical droplet solution. -/
theorem IsClassicalDropletSolution.init_eq_zero {n : ℕ} {hn : 2 ≤ n}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {hΩ₀ : IsSmoothConnectedDomain Ω₀}
    {α : ℝ≥0} {hα : 0 < α} {hα1 : α < 1} {F : ℝ → ℝ} {T : ℝ}
    {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (hsol : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ) : ρ 0 = 0 :=
  (isClassicalDropletSolution_iff hn hΩ₀ hα hα1 F T ρ).mp hsol |>.2.1

/-- Continuity of `ρ` in `C^{2,α}(frontier Ω₀)` on `[0, T]`. -/
theorem IsClassicalDropletSolution.continuousOn {n : ℕ} {hn : 2 ≤ n}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {hΩ₀ : IsSmoothConnectedDomain Ω₀}
    {α : ℝ≥0} {hα : 0 < α} {hα1 : α < 1} {F : ℝ → ℝ} {T : ℝ}
    {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (hsol : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ) :
    ContinuousOn ρ (Icc 0 T) :=
  (isClassicalDropletSolution_iff hn hΩ₀ hα hα1 F T ρ).mp hsol |>.2.2.1

/-- Strict `C¹`-admissibility bound along `[0, T]` for any classical droplet solution. -/
theorem IsClassicalDropletSolution.boundaryC1Norm_lt_threshold {n : ℕ} {hn : 2 ≤ n}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {hΩ₀ : IsSmoothConnectedDomain Ω₀}
    {α : ℝ≥0} {hα : 0 < α} {hα1 : α < 1} {F : ℝ → ℝ} {T : ℝ}
    {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (hsol : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    boundaryC1Norm Ω₀ (ρ t) < normalGraphThreshold hn hΩ₀ := by
  rcases (isClassicalDropletSolution_iff hn hΩ₀ hα hα1 F T ρ).mp hsol with
    ⟨_, _, hcont, _, hsup, _⟩
  have hnorm_cont : ContinuousOn (fun s ↦ boundaryC1Norm Ω₀ (ρ s)) (Icc 0 T) :=
    (continuous_boundaryC1Norm Ω₀).comp_continuousOn hcont
  have hbdd : BddAbove ((fun s ↦ boundaryC1Norm Ω₀ (ρ s)) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hnorm_cont).bddAbove
  exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hsup

/-- Non-strict `C¹`-admissibility bound along `[0, T]` for any classical droplet solution. -/
theorem IsClassicalDropletSolution.boundaryC1Norm_le_threshold {n : ℕ} {hn : 2 ≤ n}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {hΩ₀ : IsSmoothConnectedDomain Ω₀}
    {α : ℝ≥0} {hα : 0 < α} {hα1 : α < 1} {F : ℝ → ℝ} {T : ℝ}
    {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (hsol : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    boundaryC1Norm Ω₀ (ρ t) ≤ normalGraphThreshold hn hΩ₀ :=
  (hsol.boundaryC1Norm_lt_threshold ht).le

/-- Each time slice `normalGraphDomain hn hΩ₀ (ρ t)` (`t ∈ [0, T]`) of a classical droplet
solution is a bounded `C^{2,α}` domain. -/
theorem IsClassicalDropletSolution.isC2AlphaDomain {n : ℕ} {hn : 2 ≤ n}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {hΩ₀ : IsSmoothConnectedDomain Ω₀}
    {α : ℝ≥0} {hα : 0 < α} {hα1 : α < 1} {F : ℝ → ℝ} {T : ℝ}
    {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (hsol : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsC2AlphaDomain (by omega) (normalGraphDomain hn hΩ₀ (ρ t)) α :=
  isC2AlphaDomain_normalGraphDomain hn hΩ₀ hα1.le (ρ t)
    (hsol.boundaryC1Norm_le_threshold ht)

/-- Pointwise evaluation `t ↦ boundaryEval hΩ₀.isBounded (ρ t) z` of a classical droplet solution
has derivative within `[0, T]` at `t = 0` equal to `F(‖∇ u_{Ω₀}(z)‖)`. -/
theorem hasDerivWithinAt_boundaryEval_zero_of_isClassicalDropletSolution
    {n : ℕ} {hn : 2 ≤ n} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {hΩ₀ : IsSmoothConnectedDomain Ω₀}
    {α : ℝ≥0} {hα : 0 < α} {hα1 : α < 1} {F : ℝ → ℝ} {T : ℝ}
    {ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (hsol : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    HasDerivWithinAt (fun t ↦ boundaryEval hΩ₀.isBounded (ρ t) z)
      (F ‖normalizedTorsionGrad (by omega) hα hα1
        (hΩ₀.toIsC2AlphaDomain hn hα1.le) z‖)
      (Icc 0 T) 0 := by
  have hT := hsol.pos_time
  have h0 := hsol.init_eq_zero
  rcases (isClassicalDropletSolution_iff hn hΩ₀ hα hα1 F T ρ).mp hsol with
    ⟨_, _, _, ⟨ρ', hρ'_deriv, _⟩, _, hpde⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h0_norm : boundaryC1Norm Ω₀ (ρ 0) ≤ normalGraphThreshold hn hΩ₀ :=
    hsol.boundaryC1Norm_le_threshold h0_mem
  have hv0 := dropletNormalVelocity_zero hn hΩ₀ hα1.le hT h0 (hρ'_deriv 0 h0_mem) hz
  have hpde0 := hpde 0 h0_mem h0_norm z hz
  have hΩ₀_c2 : IsC2AlphaDomain (by omega) Ω₀ α := hΩ₀.toIsC2AlphaDomain hn hα1.le
  have hΩ_ρ0 : IsC2AlphaDomain (by omega) (normalGraphDomain hn hΩ₀ (ρ 0)) α :=
    isC2AlphaDomain_normalGraphDomain hn hΩ₀ hα1.le (ρ 0) h0_norm
  have hdom_eq : normalGraphDomain hn hΩ₀ (ρ 0) = Ω₀ := by
    rw [h0, normalGraphDomain_zero]
  have hpair_ρ0 : IsNormalizedTorsionPair α (normalGraphDomain hn hΩ₀ (ρ 0))
      (normalizedTorsionSol (by omega) hα hα1 hΩ₀_c2)
      (normalizedTorsionLambda (by omega) hα hα1 hΩ₀_c2) := by
    rw [hdom_eq]
    exact normalizedTorsionPair_spec (by omega) hα hα1 hΩ₀_c2
  have hg_cont : ContinuousOn (normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2)
      (closure (normalGraphDomain hn hΩ₀ (ρ 0))) := by
    rw [hdom_eq]
    exact continuousOn_normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2
  have hg_eq : Set.EqOn (normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2)
      (gradient (normalizedTorsionSol (by omega) hα hα1 hΩ₀_c2))
      (normalGraphDomain hn hΩ₀ (ρ 0)) := by
    intro x hx
    rw [hdom_eq] at hx
    exact normalizedTorsionGrad_eq_gradient_of_mem (by omega) hα hα1 hΩ₀_c2 hx
  have hgrad_eq : normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2 z =
      normalizedTorsionGrad (by omega) hα hα1 hΩ_ρ0 z :=
    normalizedTorsionGrad_eq_of_isNormalizedTorsionPair (by omega) hα hα1 hΩ_ρ0 hpair_ρ0 hg_cont
      hg_eq (by rw [hdom_eq]; exact frontier_subset_closure hz)
  have heval0 : z + boundaryEval hΩ₀.isBounded (ρ 0) z • c1OutwardNormal (by omega) Ω₀ z = z := by
    rw [h0, boundaryEval_zero, zero_smul, add_zero]
  have hspeed : boundaryEval hΩ₀.isBounded (ρ' 0) z =
      F ‖normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2 z‖ := by
    rw [← hv0, hpde0, heval0, hgrad_eq]
  have heval_deriv :
      HasDerivWithinAt
        (fun s ↦ boundaryEvalCLM (k := 1) (α := α) hΩ₀.isBounded z
          (boundaryInclusionOrderL 1 hα1.le Ω₀ (ρ s)))
        (boundaryEvalCLM (k := 1) (α := α) hΩ₀.isBounded z (ρ' 0)) (Icc 0 T) 0 :=
    ((boundaryEvalCLM (k := 1) (α := α) hΩ₀.isBounded z).hasFDerivAt.comp_hasDerivWithinAt 0
      (hρ'_deriv 0 h0_mem)).congr_deriv (by simp)
  have hfun_eq :
      (fun s ↦ boundaryEvalCLM (k := 1) (α := α) hΩ₀.isBounded z
        (boundaryInclusionOrderL 1 hα1.le Ω₀ (ρ s))) =
        fun s ↦ boundaryEval hΩ₀.isBounded (ρ s) z := funext fun s ↦ by
    simp
  rw [hfun_eq, boundaryEvalCLM_apply, hspeed] at heval_deriv
  exact heval_deriv

end ClassicalSolution

/-! ### Concavity Growth Condition and Power-Law Mobility Witnesses -/

section ConcavityGrowth

/-- Contact-line concavity growth condition for a boundary speed law `F : ℝ → ℝ` with rate
`γ > 0`: `F` is real analytic on `(0, ∞)`, `F'(r) > 0` for all `r > 0`, and
`lim_{r → 0⁺} F''(r) / F'(r) ≥ γ` in `EReal`. -/
def IsConcavityGrowthSpeed (F : ℝ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ AnalyticOnNhd ℝ F (Ioi 0) ∧ (∀ r > 0, 0 < deriv F r) ∧
    ∃ L : EReal, (γ : EReal) ≤ L ∧
      Tendsto (fun r ↦ ((deriv (deriv F) r / deriv F r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)

/-- Unfolding equality for `TauCeti.PDE.IsConcavityGrowthSpeed`. -/
theorem isConcavityGrowthSpeed_def (F : ℝ → ℝ) (γ : ℝ) :
    IsConcavityGrowthSpeed F γ =
      (0 < γ ∧ AnalyticOnNhd ℝ F (Ioi 0) ∧ (∀ r > 0, 0 < deriv F r) ∧
        ∃ L : EReal, (γ : EReal) ≤ L ∧
          Tendsto (fun r ↦ ((deriv (deriv F) r / deriv F r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)) := by
  rw [IsConcavityGrowthSpeed]

/-- Logical equivalence characterization of `TauCeti.PDE.IsConcavityGrowthSpeed`. -/
@[simp, grind =]
theorem isConcavityGrowthSpeed_iff (F : ℝ → ℝ) (γ : ℝ) :
    IsConcavityGrowthSpeed F γ ↔
      0 < γ ∧ AnalyticOnNhd ℝ F (Ioi 0) ∧ (∀ r > 0, 0 < deriv F r) ∧
        ∃ L : EReal, (γ : EReal) ≤ L ∧
          Tendsto (fun r ↦ ((deriv (deriv F) r / deriv F r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L) := by
  rw [isConcavityGrowthSpeed_def]

private lemma tendsto_ereal_top_of_const_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ ((c / r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (⊤ : EReal)) := by
  rw [tendsto_order]
  refine ⟨fun y hy ↦ ?_, fun _ hy ↦ absurd hy (not_lt_of_ge le_top)⟩
  have hM : ∃ M : ℝ, 0 < M ∧ y < (M : EReal) := by
    induction y using EReal.rec with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe 1⟩
    | coe a =>
      exact ⟨max a 0 + 1, by positivity,
        EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left a 0])⟩
    | top => exact absurd hy (lt_irrefl _)
  obtain ⟨M, hM_pos, hyM⟩ := hM
  filter_upwards [Ioo_mem_nhdsGT (div_pos hc hM_pos)] with r hr
  have hlt : M < c / r := (lt_div_iff₀ hr.1).mpr (by
    calc M * r < M * (c / M) := mul_lt_mul_of_pos_left hr.2 hM_pos
      _ = c := mul_div_cancel₀ c hM_pos.ne')
  exact hyM.trans (EReal.coe_lt_coe_iff.mpr hlt)

/-- Positive witness: `F(r) = r³ - 1` satisfies the contact-line concavity growth condition
for every rate `γ > 0`. -/
theorem isConcavityGrowthSpeed_cube_sub_one {γ : ℝ} (hγ : 0 < γ) :
    IsConcavityGrowthSpeed (fun r : ℝ ↦ r ^ 3 - 1) γ := by
  have hF_an : AnalyticOnNhd ℝ (fun r : ℝ ↦ r ^ 3 - 1) (Ioi 0) :=
    (analyticOnNhd_id.pow 3).sub analyticOnNhd_const
  have hF_d1 : (deriv fun r : ℝ ↦ r ^ 3 - 1) = fun r : ℝ ↦ 3 * r ^ 2 := by
    ext r
    exact (((hasDerivAt_pow 3 r).sub (hasDerivAt_const r 1)).congr_deriv (by ring)).deriv
  have hF_d2 : deriv (deriv fun r : ℝ ↦ r ^ 3 - 1) = fun r : ℝ ↦ 6 * r := by
    rw [hF_d1]
    ext r
    exact (((hasDerivAt_pow 2 r).const_mul 3).congr_deriv (by ring)).deriv
  refine ⟨hγ, hF_an, fun r hr ↦ ?_, ⊤, le_top, ?_⟩
  · rw [hF_d1]
    positivity
  · refine (tendsto_ereal_top_of_const_div two_pos).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    rw [hF_d2, hF_d1]
    dsimp only
    congr 1
    field_simp [hr_pos.ne']
    ring

/-- Positive witness: `F(r) = r² - 1` satisfies the contact-line concavity growth condition
for every rate `γ > 0`. -/
theorem isConcavityGrowthSpeed_sq_sub_one {γ : ℝ} (hγ : 0 < γ) :
    IsConcavityGrowthSpeed (fun r : ℝ ↦ r ^ 2 - 1) γ := by
  have hF_an : AnalyticOnNhd ℝ (fun r : ℝ ↦ r ^ 2 - 1) (Ioi 0) :=
    (analyticOnNhd_id.pow 2).sub analyticOnNhd_const
  have hF_d1 : (deriv fun r : ℝ ↦ r ^ 2 - 1) = fun r : ℝ ↦ 2 * r := by
    ext r
    exact (((hasDerivAt_pow 2 r).sub (hasDerivAt_const r 1)).congr_deriv (by ring)).deriv
  have hF_d2 : deriv (deriv fun r : ℝ ↦ r ^ 2 - 1) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hF_d1]
    ext r
    exact (((hasDerivAt_id r).const_mul 2).congr_deriv (by ring)).deriv
  refine ⟨hγ, hF_an, fun r hr ↦ ?_, ⊤, le_top, ?_⟩
  · rw [hF_d1]
    positivity
  · refine (tendsto_ereal_top_of_const_div one_pos).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    rw [hF_d2, hF_d1]
    dsimp only
    congr 1
    field_simp [hr_pos.ne']

/-- Negative witness: the linear speed `F(r) = r` fails the contact-line concavity growth
condition for every `γ : ℝ` because `F''(r) / F'(r) ≡ 0`. -/
theorem not_isConcavityGrowthSpeed_id (γ : ℝ) :
    ¬ IsConcavityGrowthSpeed (fun r : ℝ ↦ r) γ := by
  rintro ⟨hγ, -, -, L, hγL, htend⟩
  have hconst : (fun r : ℝ ↦ ((deriv (deriv fun s : ℝ ↦ s) r /
      deriv (fun s : ℝ ↦ s) r : ℝ) : EReal)) = fun _ ↦ (0 : EReal) := by
    ext r
    simp [deriv_id'']
  rw [hconst] at htend
  have hL : L = 0 := tendsto_nhds_unique htend tendsto_const_nhds
  rw [hL] at hγL
  exact absurd (EReal.coe_le_coe_iff.mp (by simpa using hγL)) (not_le.mpr hγ)

/-- Negative witness: `F(r) = -r` fails the contact-line concavity growth condition for every
`γ : ℝ` because `F'(1) = -1 < 0`. -/
theorem not_isConcavityGrowthSpeed_neg (γ : ℝ) :
    ¬ IsConcavityGrowthSpeed (fun r : ℝ ↦ -r) γ := by
  rintro ⟨-, -, hFp, -⟩
  have h1 := hFp 1 zero_lt_one
  have hd : deriv (fun r : ℝ ↦ -r) 1 = -1 := by
    simp
  linarith

end ConcavityGrowth

end TauCeti.PDE

end
