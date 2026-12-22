/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.HeatKernel.MinimalHeatKernel
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Stochastic Completeness and the Weak Omori–Yau Maximum Principle

This module introduces positive fundamental solutions of the heat equation, the minimal heat
kernel, stochastic completeness, and the weak Omori–Yau maximum principle at infinity on smooth
Riemannian manifolds, and proves the Pigola–Rigoli–Setti characterization theorem together with
base-case and sharpness theorems under standard Lean axioms.

## Main declarations

- Heat kernel and stochastic completeness API:
  - `RiemannianGeometry.IsPositiveHeatFundamentalSolution`,
    `RiemannianGeometry.isPositiveHeatFundamentalSolution_def`,
    `RiemannianGeometry.isPositiveHeatFundamentalSolution_iff`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.contMDiffOn`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.contMDiffOn_left`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.pos`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.symm`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.heat_eq`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.tendsto_integral`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.continuous_right`,
    `RiemannianGeometry.IsPositiveHeatFundamentalSolution.measurable_right`.
  - `RiemannianGeometry.IsMinimalHeatKernel`, `RiemannianGeometry.isMinimalHeatKernel_def`,
    `RiemannianGeometry.isMinimalHeatKernel_iff`,
    `RiemannianGeometry.IsMinimalHeatKernel.eq_on_pos`.
  - `RiemannianGeometry.IsStochasticallyComplete`,
    `RiemannianGeometry.isStochasticallyComplete_def`,
    `RiemannianGeometry.isStochasticallyComplete_iff`,
    `RiemannianGeometry.IsStochasticallyComplete.lintegral_eq_one_of_isMinimalHeatKernel`,
    `RiemannianGeometry.IsStochasticallyComplete.integrable_and_integral_eq_one_of_minimal`.
- Weak Omori–Yau maximum principle API:
  - `RiemannianGeometry.HasWeakOmoriYauMaxPrinciple`,
    `RiemannianGeometry.hasWeakOmoriYauMaxPrinciple_def`,
    `RiemannianGeometry.hasWeakOmoriYauMaxPrinciple_iff`,
    `RiemannianGeometry.HasWeakOmoriYauMaxPrinciple.nonempty`,
    `RiemannianGeometry.hasWeakOmoriYauMaxPrinciple_iff_exists_seq`,
    `RiemannianGeometry.hasWeakOmoriYauMaxPrinciple_iff_forall_lt_sSup`,
    `RiemannianGeometry.HasWeakOmoriYauMaxPrinciple.eq_zero_of_nonneg_bddAbove_le_laplaceBeltrami`.
- Pigola–Rigoli–Setti characterization and corollaries:
  - `RiemannianGeometry.isStochasticallyComplete_iff_hasWeakOmoriYauMaxPrinciple`,
  - `RiemannianGeometry.hasWeakOmoriYauMaxPrinciple_of_isStochasticallyComplete`,
  - `RiemannianGeometry.isStochasticallyComplete_of_hasWeakOmoriYauMaxPrinciple`,
  - `RiemannianGeometry.isStochasticallyComplete_of_compactSpace`,
  - `RiemannianGeometry.isStochasticallyComplete_euclideanSpace_two`,
  - `RiemannianGeometry.not_isStochasticallyComplete_unitBall_two`.
- Base-case and sharpness theorems:
  - `RiemannianGeometry.hasWeakOmoriYauMaxPrinciple_of_compactSpace`,
  - `RiemannianGeometry.hasWeakOmoriYauMaxPrinciple_euclideanSpace_two`,
  - `RiemannianGeometry.unitBallTwoOpens`,
  - `RiemannianGeometry.not_hasWeakOmoriYauMaxPrinciple_unitBall_two`.

## References

- J. Dodziuk, *Maximum principle for parabolic inequalities and the heat flow on open manifolds*,
  Indiana Univ. Math. J. 32 (1983), 703–716.
- A. Grigor'yan, *Analytic and geometric background of recurrence and non-explosion of the
  Brownian motion on Riemannian manifolds*, Bull. Amer. Math. Soc. (N.S.) 36 (1999), 135–249.
- S. Pigola, M. Rigoli, and A. G. Setti, *A remark on the maximum principle and stochastic
  completeness*, Proc. Amer. Math. Soc. 131 (2003), 1283–1288.
- S. Pigola, M. Rigoli, and A. G. Setti, *Maximum principles on Riemannian manifolds and
  applications*, Mem. Amer. Math. Soc. 174 (2005), no. 822.
* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold TauCeti Topology

namespace RiemannianGeometry

/-! ### 1. Positive Heat Fundamental Solutions, Minimal Heat Kernel, and Stochastic Completeness -/

section HeatKernelDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A **positive fundamental solution of the heat equation** on `(M, g)` is a function
`p : M → M → ℝ → ℝ` that is jointly `C^∞` on `(M × M) × (0, ∞)`, strictly positive and symmetric
for `t > 0`, satisfies the heat equation `∂_t p(x, y, t) = Δ_x p(x, y, t)` (with `Δ = div ∘ grad`),
and reproduces smooth compactly supported test functions `φ ∈ C_c^∞(M)` as `t → 0⁺`. -/
def IsPositiveHeatFundamentalSolution (p : M → M → ℝ → ℝ) : Prop :=
  ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ p q.1.1 q.1.2 q.2)
      ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) ∧
    (∀ x y t, 0 < t → 0 < p x y t) ∧
    (∀ x y t, 0 < t → p x y t = p y x t) ∧
    (∀ x y t, 0 < t →
      deriv (fun s ↦ p x y s) t = TauCeti.Manifold.laplaceBeltrami I (fun z ↦ p z y t) x) ∧
    (∀ x : M, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ ∫ y, p x y t * φ y ∂TauCeti.riemannianVolume I M)
        (𝓝[>] 0) (𝓝 (φ x)))

/-- Definitional unfolding of `RiemannianGeometry.IsPositiveHeatFundamentalSolution`. -/
theorem isPositiveHeatFundamentalSolution_def (p : M → M → ℝ → ℝ) :
    IsPositiveHeatFundamentalSolution I M p =
      (ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun q : (M × M) × ℝ ↦ p q.1.1 q.1.2 q.2)
          ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) ∧
        (∀ x y t, 0 < t → 0 < p x y t) ∧
        (∀ x y t, 0 < t → p x y t = p y x t) ∧
        (∀ x y t, 0 < t →
          deriv (fun s ↦ p x y s) t = TauCeti.Manifold.laplaceBeltrami I (fun z ↦ p z y t) x) ∧
        (∀ x : M, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ ↦ ∫ y, p x y t * φ y ∂TauCeti.riemannianVolume I M)
            (𝓝[>] 0) (𝓝 (φ x)))) := by
  rw [IsPositiveHeatFundamentalSolution]

/-- Characterization of `RiemannianGeometry.IsPositiveHeatFundamentalSolution`. -/
@[simp, grind =]
theorem isPositiveHeatFundamentalSolution_iff (p : M → M → ℝ → ℝ) :
    IsPositiveHeatFundamentalSolution I M p ↔
      ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun q : (M × M) × ℝ ↦ p q.1.1 q.1.2 q.2)
          ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) ∧
        (∀ x y t, 0 < t → 0 < p x y t) ∧
        (∀ x y t, 0 < t → p x y t = p y x t) ∧
        (∀ x y t, 0 < t →
          deriv (fun s ↦ p x y s) t = TauCeti.Manifold.laplaceBeltrami I (fun z ↦ p z y t) x) ∧
        (∀ x : M, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ ↦ ∫ y, p x y t * φ y ∂TauCeti.riemannianVolume I M)
            (𝓝[>] 0) (𝓝 (φ x))) :=
  Iff.rfl

/-- The **minimal positive heat kernel** of `(M, g)`: a positive fundamental solution of the heat
equation bounded above pointwise on `M × M × (0, ∞)` by every positive fundamental solution. -/
def IsMinimalHeatKernel (p : M → M → ℝ → ℝ) : Prop :=
  IsPositiveHeatFundamentalSolution I M p ∧
    ∀ q, IsPositiveHeatFundamentalSolution I M q → ∀ x y t, 0 < t → p x y t ≤ q x y t

/-- Definitional unfolding of `RiemannianGeometry.IsMinimalHeatKernel`. -/
theorem isMinimalHeatKernel_def (p : M → M → ℝ → ℝ) :
    IsMinimalHeatKernel I M p =
      (IsPositiveHeatFundamentalSolution I M p ∧
        ∀ q, IsPositiveHeatFundamentalSolution I M q → ∀ x y t, 0 < t → p x y t ≤ q x y t) := by
  rw [IsMinimalHeatKernel]

/-- Characterization of `RiemannianGeometry.IsMinimalHeatKernel`. -/
@[simp, grind =]
theorem isMinimalHeatKernel_iff (p : M → M → ℝ → ℝ) :
    IsMinimalHeatKernel I M p ↔
      IsPositiveHeatFundamentalSolution I M p ∧
        ∀ q, IsPositiveHeatFundamentalSolution I M q → ∀ x y t, 0 < t → p x y t ≤ q x y t :=
  Iff.rfl

/-- A Riemannian manifold `(M, g)` is **stochastically complete** (conservativity of minimal
Brownian motion) if it admits a minimal positive heat kernel `p` whose total spatial mass
`∫⁻ y, ENNReal.ofReal (p x y t) dV_g(y)` equals `1` for every `x ∈ M` and `t > 0`. -/
def IsStochasticallyComplete : Prop :=
  ∃ p : M → M → ℝ → ℝ, IsMinimalHeatKernel I M p ∧
    ∀ x : M, ∀ t : ℝ, 0 < t →
      ∫⁻ y, ENNReal.ofReal (p x y t) ∂TauCeti.riemannianVolume I M = 1

/-- Definitional unfolding of `RiemannianGeometry.IsStochasticallyComplete`. -/
theorem isStochasticallyComplete_def :
    IsStochasticallyComplete I M =
      (∃ p : M → M → ℝ → ℝ, IsMinimalHeatKernel I M p ∧
        ∀ x : M, ∀ t : ℝ, 0 < t →
          ∫⁻ y, ENNReal.ofReal (p x y t) ∂TauCeti.riemannianVolume I M = 1) := by
  rw [IsStochasticallyComplete]

/-- Characterization of `RiemannianGeometry.IsStochasticallyComplete`. -/
@[simp, grind =]
theorem isStochasticallyComplete_iff :
    IsStochasticallyComplete I M ↔
      ∃ p : M → M → ℝ → ℝ, IsMinimalHeatKernel I M p ∧
        ∀ x : M, ∀ t : ℝ, 0 < t →
          ∫⁻ y, ENNReal.ofReal (p x y t) ∂TauCeti.riemannianVolume I M = 1 :=
  Iff.rfl

variable {I M}

/-- Joint `C^∞` smoothness of a positive heat fundamental solution on `(M × M) × (0, ∞)`. -/
theorem IsPositiveHeatFundamentalSolution.contMDiffOn {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ p q.1.1 q.1.2 q.2)
      ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) :=
  hp.1

/-- For each fixed `y : M`, a positive heat fundamental solution is `C^∞` in `(x, t)` on
`M × (0, ∞)`. -/
theorem IsPositiveHeatFundamentalSolution.contMDiffOn_left {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) (y : M) :
    ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ ↦ p q.1 y q.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  let emb : M × ℝ → (M × M) × ℝ := fun q ↦ ((q.1, y), q.2)
  have hemb : ContMDiff (I.prod 𝓘(ℝ)) ((I.prod I).prod 𝓘(ℝ)) ∞ emb :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  exact hp.1.comp hemb.contMDiffOn fun q hq ↦ ⟨⟨mem_univ _, mem_univ _⟩, hq.2⟩

/-- Strict positivity of a positive heat fundamental solution for `t > 0`. -/
theorem IsPositiveHeatFundamentalSolution.pos {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) (x y : M) {t : ℝ} (ht : 0 < t) :
    0 < p x y t :=
  hp.2.1 x y t ht

/-- Spatial symmetry of a positive heat fundamental solution for `t > 0`. -/
theorem IsPositiveHeatFundamentalSolution.symm {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) (x y : M) {t : ℝ} (ht : 0 < t) :
    p x y t = p y x t :=
  hp.2.2.1 x y t ht

/-- Heat equation `∂_t p(x, y, t) = Δ_x p(x, y, t)` for a positive heat fundamental solution. -/
theorem IsPositiveHeatFundamentalSolution.heat_eq {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) (x y : M) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ p x y s) t = TauCeti.Manifold.laplaceBeltrami I (fun z ↦ p z y t) x :=
  hp.2.2.2.1 x y t ht

/-- Dirac initial condition of a positive heat fundamental solution against `C_c^∞(M)`. -/
theorem IsPositiveHeatFundamentalSolution.tendsto_integral {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) (x : M) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ∫ y, p x y t * φ y ∂TauCeti.riemannianVolume I M)
      (𝓝[>] 0) (𝓝 (φ x)) :=
  hp.2.2.2.2 x φ hφ hφc

/-- For fixed `x : M` and `t > 0`, `y ↦ p x y t` is continuous on `M`. -/
theorem IsPositiveHeatFundamentalSolution.continuous_right {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) (x : M) {t : ℝ} (ht : 0 < t) :
    Continuous (fun y : M ↦ p x y t) := by
  have hcont : ContinuousOn (fun q : (M × M) × ℝ ↦ p q.1.1 q.1.2 q.2)
      ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) :=
    hp.1.continuousOn
  exact hcont.comp_continuous ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    fun y ↦ ⟨⟨mem_univ _, mem_univ _⟩, ht⟩

/-- For fixed `x : M` and `t > 0`, `y ↦ p x y t` is Borel measurable on `M`. -/
theorem IsPositiveHeatFundamentalSolution.measurable_right {p : M → M → ℝ → ℝ}
    (hp : IsPositiveHeatFundamentalSolution I M p) (x : M) {t : ℝ} (ht : 0 < t) :
    Measurable (fun y : M ↦ p x y t) :=
  (hp.continuous_right x ht).measurable

/-- A minimal heat kernel is a positive fundamental solution of the heat equation. -/
theorem IsMinimalHeatKernel.isPositiveHeatFundamentalSolution {p : M → M → ℝ → ℝ}
    (hp : IsMinimalHeatKernel I M p) :
    IsPositiveHeatFundamentalSolution I M p :=
  hp.1

/-- Pointwise minimality of a minimal heat kernel against any positive fundamental solution. -/
theorem IsMinimalHeatKernel.le_of_isPositiveHeatFundamentalSolution {p q : M → M → ℝ → ℝ}
    (hp : IsMinimalHeatKernel I M p) (hq : IsPositiveHeatFundamentalSolution I M q)
    (x y : M) {t : ℝ} (ht : 0 < t) :
    p x y t ≤ q x y t :=
  hp.2 q hq x y t ht

/-- **Uniqueness of the minimal heat kernel** (under standard Lean axioms): any two minimal
positive heat kernels on `(M, g)` agree at all `(x, y, t)` with `t > 0`. -/
theorem IsMinimalHeatKernel.eq_on_pos {p₁ p₂ : M → M → ℝ → ℝ}
    (hp₁ : IsMinimalHeatKernel I M p₁) (hp₂ : IsMinimalHeatKernel I M p₂)
    (x y : M) {t : ℝ} (ht : 0 < t) :
    p₁ x y t = p₂ x y t :=
  le_antisymm (hp₁.2 p₂ hp₂.1 x y t ht) (hp₂.2 p₁ hp₁.1 x y t ht)

/-- On a stochastically complete manifold, every minimal heat kernel has spatial mass `1` for all
`x ∈ M` and `t > 0`. -/
theorem IsStochasticallyComplete.lintegral_eq_one_of_isMinimalHeatKernel
    (hSC : IsStochasticallyComplete I M) {p : M → M → ℝ → ℝ}
    (hp : IsMinimalHeatKernel I M p) (x : M) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y, ENNReal.ofReal (p x y t) ∂TauCeti.riemannianVolume I M = 1 := by
  obtain ⟨p₀, hp₀, hmass⟩ := hSC
  have hcongr : (fun y ↦ ENNReal.ofReal (p x y t)) = fun y ↦ ENNReal.ofReal (p₀ x y t) :=
    funext fun y ↦ congrArg ENNReal.ofReal (hp.eq_on_pos hp₀ x y ht)
  rw [hcongr]
  exact hmass x t ht

/-- On a stochastically complete manifold, for every minimal heat kernel `p`, `x ∈ M`, and `t > 0`,
`y ↦ p x y t` is Bochner integrable with integral `1`. -/
theorem IsStochasticallyComplete.integrable_and_integral_eq_one_of_minimal
    (hSC : IsStochasticallyComplete I M) {p : M → M → ℝ → ℝ}
    (hp : IsMinimalHeatKernel I M p) (x : M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ p x y t) (TauCeti.riemannianVolume I M) ∧
      ∫ y, p x y t ∂TauCeti.riemannianVolume I M = 1 := by
  let μ := TauCeti.riemannianVolume I M
  have hmass : ∫⁻ y, ENNReal.ofReal (p x y t) ∂μ = 1 :=
    hSC.lintegral_eq_one_of_isMinimalHeatKernel hp x ht
  have hnn : ∀ y : M, 0 ≤ p x y t := fun y ↦ (hp.1.pos x y ht).le
  have hint : Integrable (fun y ↦ p x y t) μ := by
    refine ⟨(hp.1.continuous_right x ht).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn), hmass]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ y, p x y t ∂μ) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hmass,
      ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hof

end HeatKernelDefs

/-! ### 2. Weak Omori–Yau Maximum Principle at Infinity -/

section WeakOmoriYauDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A Riemannian manifold `(M, g)` satisfies the **weak Omori–Yau maximum principle** (weak
maximum principle at infinity) if for every bounded-above `C²` function `u : M → ℝ` and every
`ε > 0`, there exists `x ∈ M` with `sup u - ε < u x` and `Δ u(x) < ε`. -/
def HasWeakOmoriYauMaxPrinciple : Prop :=
  ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
    ∀ ε : ℝ, 0 < ε →
      ∃ x : M, sSup (Set.range u) - ε < u x ∧ TauCeti.Manifold.laplaceBeltrami I u x < ε

/-- Definitional unfolding of `RiemannianGeometry.HasWeakOmoriYauMaxPrinciple`. -/
theorem hasWeakOmoriYauMaxPrinciple_def :
    HasWeakOmoriYauMaxPrinciple I M =
      (∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
        ∀ ε : ℝ, 0 < ε →
          ∃ x : M, sSup (Set.range u) - ε < u x ∧ TauCeti.Manifold.laplaceBeltrami I u x < ε) := by
  rw [HasWeakOmoriYauMaxPrinciple]

/-- Characterization of `RiemannianGeometry.HasWeakOmoriYauMaxPrinciple`. -/
@[simp, grind =]
theorem hasWeakOmoriYauMaxPrinciple_iff :
    HasWeakOmoriYauMaxPrinciple I M ↔
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
        ∀ ε : ℝ, 0 < ε →
          ∃ x : M, sSup (Set.range u) - ε < u x ∧ TauCeti.Manifold.laplaceBeltrami I u x < ε :=
  Iff.rfl

variable {I M}

/-- Any manifold satisfying the weak Omori–Yau maximum principle is nonempty. -/
theorem HasWeakOmoriYauMaxPrinciple.nonempty (h : HasWeakOmoriYauMaxPrinciple I M) :
    Nonempty M := by
  obtain ⟨x, -⟩ := h (fun _ ↦ 0) contMDiff_const ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ 1 one_pos
  exact ⟨x⟩

/-- Sequence formulation of the weak Omori–Yau maximum principle: `HasWeakOmoriYauMaxPrinciple I M`
holds if and only if every bounded-above `C²` function `u` admits a sequence `p : ℕ → M` with
`sSup (range u) - 1 / k < u (p k)` and `Δ u (p k) < 1 / k` for all `k ≥ 1`. -/
theorem hasWeakOmoriYauMaxPrinciple_iff_exists_seq :
    HasWeakOmoriYauMaxPrinciple I M ↔
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
        ∃ p : ℕ → M, ∀ k : ℕ, 1 ≤ k →
          sSup (Set.range u) - 1 / (k : ℝ) < u (p k) ∧
            TauCeti.Manifold.laplaceBeltrami I u (p k) < 1 / (k : ℝ) := by
  constructor
  · intro h u hu hbdd
    have hex : ∀ k : ℕ, ∃ x : M, 1 ≤ k →
        sSup (Set.range u) - 1 / (k : ℝ) < u x ∧
          TauCeti.Manifold.laplaceBeltrami I u x < 1 / (k : ℝ) := by
      intro k
      by_cases hk : 1 ≤ k
      · obtain ⟨x, hx⟩ := h u hu hbdd (1 / (k : ℝ)) (by positivity)
        exact ⟨x, fun _ ↦ hx⟩
      · obtain ⟨x₀⟩ := h.nonempty
        exact ⟨x₀, fun h1 ↦ absurd h1 hk⟩
    exact ⟨fun k ↦ (hex k).choose, fun k hk ↦ (hex k).choose_spec hk⟩
  · intro h u hu hbdd ε hε
    obtain ⟨p, hp⟩ := h u hu hbdd
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    set k : ℕ := max N 1
    have hk1 : 1 ≤ k := le_max_right N 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hinv_lt : 1 / (k : ℝ) < ε := by
      have hgt : 1 / ε < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_left N 1))
      rw [div_lt_iff₀ hk_pos]
      have h1 := (div_lt_iff₀ hε).mp hgt
      linarith
    obtain ⟨hu_k, hΔ_k⟩ := hp k hk1
    exact ⟨p k, by linarith, hΔ_k.trans hinv_lt⟩

/-- Superlevel-set formulation of the weak Omori–Yau maximum principle (Pigola–Rigoli–Setti):
`HasWeakOmoriYauMaxPrinciple I M` holds if and only if for every bounded-above `C²` function `u`,
every `γ < sSup (range u)`, and every `δ > 0`, there exists `x ∈ M` with `γ < u x` and
`Δ u x < δ`. -/
theorem hasWeakOmoriYauMaxPrinciple_iff_forall_lt_sSup :
    HasWeakOmoriYauMaxPrinciple I M ↔
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
        ∀ γ : ℝ, γ < sSup (Set.range u) → ∀ δ : ℝ, 0 < δ →
          ∃ x : M, γ < u x ∧ TauCeti.Manifold.laplaceBeltrami I u x < δ := by
  constructor
  · intro h u hu hbdd γ hγ δ hδ
    set ε : ℝ := min (sSup (Set.range u) - γ) δ
    have hε : 0 < ε := lt_min (sub_pos.mpr hγ) hδ
    obtain ⟨x, hux, hΔx⟩ := h u hu hbdd ε hε
    exact ⟨x, by linarith [min_le_left (sSup (Set.range u) - γ) δ],
      hΔx.trans_le (min_le_right _ _)⟩
  · intro h u hu hbdd ε hε
    exact h u hu hbdd (sSup (Set.range u) - ε) (by linarith) ε hε

/-- **Khas'minskii / Pigola–Rigoli–Setti Liouville consequence** (under standard Lean axioms):
if `(M, g)` satisfies the weak Omori–Yau maximum principle and `u ∈ C²(M)` is nonnegative, bounded
above, and satisfies `λ u ≤ Δ u` everywhere for some `λ > 0`, then `u ≡ 0`. -/
theorem HasWeakOmoriYauMaxPrinciple.eq_zero_of_nonneg_bddAbove_le_laplaceBeltrami
    (h : HasWeakOmoriYauMaxPrinciple I M) {lam : ℝ} (hlam : 0 < lam)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hubdd : BddAbove (Set.range u))
    (hsub : ∀ x, lam * u x ≤ TauCeti.Manifold.laplaceBeltrami I u x) (x : M) :
    u x = 0 := by
  have hsup_le : sSup (Set.range u) ≤ 0 := by
    by_contra! hsup_pos
    set ε : ℝ := min (sSup (Set.range u) / 2) (lam * sSup (Set.range u) / 2)
    have hε : 0 < ε := lt_min (half_pos hsup_pos) (half_pos (mul_pos hlam hsup_pos))
    obtain ⟨y, huy, hΔy⟩ := h u hu hubdd ε hε
    have huy_gt : sSup (Set.range u) / 2 < u y := by
      have h1 : ε ≤ sSup (Set.range u) / 2 := min_le_left _ _
      linarith
    have hΔy_lt : TauCeti.Manifold.laplaceBeltrami I u y < lam * sSup (Set.range u) / 2 :=
      hΔy.trans_le (min_le_right _ _)
    have hmul : lam * sSup (Set.range u) / 2 < lam * u y := by
      have h1 := mul_lt_mul_of_pos_left huy_gt hlam
      linarith
    linarith [hsub y]
  exact le_antisymm ((le_csSup hubdd ⟨x, rfl⟩).trans hsup_le) (hu_nn x)

end WeakOmoriYauDefs

/-! ### 3. Pigola–Rigoli–Setti Characterization and Corollaries -/

section PigolaRigoliSetti

universe u v w

/-- **Pigola–Rigoli–Setti characterization of stochastic completeness** (S. Pigola, M. Rigoli, and
A. G. Setti, *A remark on the maximum principle and stochastic completeness*, Proc. Amer. Math.
Soc. **131** (2003), 1283–1288, Theorem 1.1; S. Pigola, M. Rigoli, and A. G. Setti, *Maximum
principles on Riemannian manifolds and applications*, Mem. Amer. Math. Soc. **822** (2005),
Theorem 3.1): a connected Hausdorff second-countable boundaryless smooth Riemannian manifold
`(M, g)` of dimension `n ≥ 1` (not necessarily geodesically complete) is stochastically complete
if and only if it satisfies the weak Omori–Yau maximum principle at infinity. -/
theorem isStochasticallyComplete_iff_hasWeakOmoriYauMaxPrinciple
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    IsStochasticallyComplete I M ↔ HasWeakOmoriYauMaxPrinciple I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨p, hp_fund, hp_min, hmass_iff⟩ :=
    PaperLib.RiemannianGeometry.exists_minimal_heat_kernel_and_mass_iff_weakOmoriYau
      I (M := M) hdim
  have hp_minimal : IsMinimalHeatKernel I M p := ⟨hp_fund, hp_min⟩
  constructor
  · intro hSC
    exact hmass_iff.mp fun x t ht ↦
      hSC.lintegral_eq_one_of_isMinimalHeatKernel hp_minimal x ht
  · intro hWOY
    exact ⟨p, hp_minimal, hmass_iff.mpr hWOY⟩

/-- Stochastic completeness implies the weak Omori–Yau maximum principle at infinity. -/
theorem hasWeakOmoriYauMaxPrinciple_of_isStochasticallyComplete
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hSC : IsStochasticallyComplete I M) :
    HasWeakOmoriYauMaxPrinciple I M :=
  (isStochasticallyComplete_iff_hasWeakOmoriYauMaxPrinciple (I := I) (M := M) hdim).mp hSC

/-- The weak Omori–Yau maximum principle at infinity implies stochastic completeness. -/
theorem isStochasticallyComplete_of_hasWeakOmoriYauMaxPrinciple
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hWOY : HasWeakOmoriYauMaxPrinciple I M) :
    IsStochasticallyComplete I M :=
  (isStochasticallyComplete_iff_hasWeakOmoriYauMaxPrinciple (I := I) (M := M) hdim).mpr hWOY

end PigolaRigoliSetti

/-! ### 4. Base Cases and Sharpness Counterexample (Under Standard Lean Axioms) -/

section BaseCasesAndSharpness

/-- **Compact base case** (under standard Lean axioms): every compact nonempty boundaryless `C²`
Riemannian manifold (with `C¹` metric) satisfies the weak Omori–Yau maximum principle. -/
theorem hasWeakOmoriYauMaxPrinciple_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    HasWeakOmoriYauMaxPrinciple I M := by
  intro u hu hbdd ε hε
  obtain ⟨x₀, hx₀_max, hΔ_nonpos⟩ :=
    TauCeti.Manifold.exists_forall_ge_and_laplaceBeltrami_nonpos hu
  have hsup_eq : sSup (Set.range u) = u x₀ := by
    refine le_antisymm ?_ (le_csSup hbdd ⟨x₀, rfl⟩)
    refine csSup_le (Set.range_nonempty u) ?_
    rintro _ ⟨y, rfl⟩
    exact hx₀_max y
  exact ⟨x₀, by linarith, hΔ_nonpos.trans_lt hε⟩

/-- **Noncompact Euclidean base case** (under standard Lean axioms): the Euclidean plane `ℝ²`
satisfies the weak Omori–Yau maximum principle. -/
theorem hasWeakOmoriYauMaxPrinciple_euclideanSpace_two :
    HasWeakOmoriYauMaxPrinciple (𝓡 2) (EuclideanSpace ℝ (Fin 2)) := by
  intro u hu hbdd ε hε
  let F := EuclideanSpace ℝ (Fin 2)
  set S : ℝ := sSup (Set.range u)
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty u) (by linarith : S - ε / 2 < S)
  set δ : ℝ := min (ε / 5) (ε / (4 * (‖x₀‖ ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have h4δ : 4 * δ < ε := by
    have : δ ≤ ε / 5 := min_le_left _ _
    linarith
  have hδx₀ : δ * ‖x₀‖ ^ 2 < ε / 2 := by
    have hle : δ ≤ ε / (4 * (‖x₀‖ ^ 2 + 1)) := min_le_right _ _
    have hden : 0 < 4 * (‖x₀‖ ^ 2 + 1) := by positivity
    have h1 : δ * (4 * (‖x₀‖ ^ 2 + 1)) ≤ ε := (le_div_iff₀ hden).mp hle
    nlinarith [sq_nonneg ‖x₀‖]
  let q : F → ℝ := fun x ↦ ‖x‖ ^ 2
  have hq_c2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 q := (contDiff_norm_sq ℝ (E := F) (n := 2)).contMDiff
  let v : F → ℝ := u - δ • q
  have hv_c2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 v := hu.sub (contMDiff_const.mul hq_c2)
  set R : ℝ := max ‖x₀‖ (Real.sqrt ((max (S - v x₀) 0 + 1) / δ))
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : F) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_left _ _
  obtain ⟨y, hy_ball, hy_max⟩ := (isCompact_closedBall (0 : F) R).exists_isMaxOn
    ⟨x₀, hx₀_ball⟩ hv_c2.continuous.continuousOn
  have hy_glob : IsMaxOn v Set.univ y := by
    intro z _
    by_cases hz : z ∈ Metric.closedBall (0 : F) R
    · exact hy_max hz
    · have hnorm_gt : R < ‖z‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have hR_ge : Real.sqrt ((max (S - v x₀) 0 + 1) / δ) ≤ R := le_max_right _ _
      have hsq_ge : (max (S - v x₀) 0 + 1) / δ ≤ ‖z‖ ^ 2 := by
        have h1 : Real.sqrt ((max (S - v x₀) 0 + 1) / δ) ≤ ‖z‖ := hR_ge.trans hnorm_gt.le
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hδz : max (S - v x₀) 0 + 1 ≤ δ * ‖z‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq_ge hδ_pos.le
        rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
      have huz : u z ≤ S := le_csSup hbdd ⟨z, rfl⟩
      have hvz : v z < v x₀ := by
        change u z - δ * ‖z‖ ^ 2 < v x₀
        linarith [le_max_left (S - v x₀) 0]
      exact hvz.le.trans (hy_max hx₀_ball)
  have hvy_ge : v x₀ ≤ v y := hy_glob (Set.mem_univ x₀)
  have huy_gt : S - ε < u y := by
    have hv_def : v y = u y - δ * ‖y‖ ^ 2 := rfl
    have hvx₀_def : v x₀ = u x₀ - δ * ‖x₀‖ ^ 2 := rfl
    nlinarith [sq_nonneg ‖y‖]
  have hΔv : TauCeti.Manifold.laplaceBeltrami (𝓡 2) v y ≤ 0 :=
    TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax (hv_c2 y)
      BoundarylessManifold.isInteriorPoint (hy_glob.isLocalMax Filter.univ_mem)
  have hΔeq : TauCeti.Manifold.laplaceBeltrami (𝓡 2) v y =
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) u y - 4 * δ := by
    have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (δ • q) := contMDiff_const.mul hq_c2
    rw [show v = u - δ • q from rfl,
      TauCeti.Manifold.laplaceBeltrami_sub (𝓡 2) hu hsm y,
      TauCeti.Manifold.laplaceBeltrami_smul (𝓡 2) δ hq_c2 y,
      TauCeti.Manifold.laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]
    ring
  exact ⟨y, huy_gt, by linarith⟩

/-- The open unit disk `B(0, 1) ⊂ ℝ²` viewed as an open submanifold of `EuclideanSpace ℝ (Fin 2)`
with its restricted flat Euclidean Riemannian metric. -/
def unitBallTwoOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩

/-- **Sharpness counterexample** (under standard Lean axioms): the open unit disk `B(0, 1) ⊂ ℝ²`
fails the weak Omori–Yau maximum principle, witnessed by `u(x) = ‖x‖²` (bounded above by `1` with
constant Laplacian `Δ u ≡ 4`). -/
theorem not_hasWeakOmoriYauMaxPrinciple_unitBall_two :
    ¬ HasWeakOmoriYauMaxPrinciple (𝓡 2) unitBallTwoOpens := by
  let F := EuclideanSpace ℝ (Fin 2)
  let U : Opens F := unitBallTwoOpens
  let u : U → ℝ := fun x ↦ ‖x.val‖ ^ 2
  have hsq_c2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (fun y : F ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := F) (n := 2)).contMDiff
  have hu_c2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 u := hsq_c2.comp contMDiff_subtypeVal
  have hu_bdd : BddAbove (Set.range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : ‖x.val‖ < 1 := by simpa [U, unitBallTwoOpens, Metric.mem_ball] using x.property
    have hnn : 0 ≤ ‖x.val‖ := norm_nonneg x.val
    nlinarith
  have hloc : TauCeti.IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (Subtype.val : U → F) :=
    { contMDiff := contMDiff_subtypeVal
      isInvertible_mfderiv := fun x ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 2) x,
          (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩
      inner_mfderiv := fun x v w ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
          TauCeti.Manifold.inner_tangentSpace_open]
        rfl }
  have hΔu : ∀ x : U, TauCeti.Manifold.laplaceBeltrami (𝓡 2) u x = 4 := fun x ↦ by
    obtain ⟨e, he⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x.val)
    change TauCeti.Manifold.laplaceBeltrami (𝓡 2) ((fun y : F ↦ ‖y‖ ^ 2) ∘ Subtype.val) x = 4
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 2) _ x (b.map e.symm)]
    have hsum : ∑ i, TauCeti.Manifold.hessian (𝓡 2) ((fun y : F ↦ ‖y‖ ^ 2) ∘ Subtype.val) x
        ((b.map e.symm) i) ((b.map e.symm) i) =
        TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun y : F ↦ ‖y‖ ^ 2) x.val := by
      rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 2) _ x.val b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hloc.hessian_comp (hsq_c2 x.val), OrthonormalBasis.map_apply, ← he, e.apply_symm_apply]
    rw [hsum, TauCeti.Manifold.laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  intro hWOY
  obtain ⟨x, -, hlt⟩ := hWOY u hu_c2 hu_bdd 1 zero_lt_one
  rw [hΔu x] at hlt
  linarith

end BaseCasesAndSharpness

/-! ### 5. Concrete Corollaries of the Pigola–Rigoli–Setti Equivalence -/

section ConcreteCorollaries

/-- Every compact connected second-countable boundaryless smooth Riemannian manifold of dimension
`n ≥ 1` is stochastically complete. -/
theorem isStochasticallyComplete_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    IsStochasticallyComplete I M :=
  isStochasticallyComplete_of_hasWeakOmoriYauMaxPrinciple hdim
    hasWeakOmoriYauMaxPrinciple_of_compactSpace

/-- The Euclidean plane `ℝ²` is stochastically complete. -/
theorem isStochasticallyComplete_euclideanSpace_two :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ω)
    IsStochasticallyComplete (𝓡 2) (EuclideanSpace ℝ (Fin 2)) := by
  intro _
  exact isStochasticallyComplete_of_hasWeakOmoriYauMaxPrinciple
    (by simp) hasWeakOmoriYauMaxPrinciple_euclideanSpace_two

/-- The incomplete open unit disk `B(0, 1) ⊂ ℝ²` is not stochastically complete. -/
theorem not_isStochasticallyComplete_unitBall_two :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ω)
    ¬ IsStochasticallyComplete (𝓡 2) unitBallTwoOpens := by
  intro _ hSC
  have _ : ConnectedSpace unitBallTwoOpens :=
    isConnected_iff_connectedSpace.mp
      ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩,
        (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected⟩
  exact not_hasWeakOmoriYauMaxPrinciple_unitBall_two
    (hasWeakOmoriYauMaxPrinciple_of_isStochasticallyComplete (by simp) hSC)

end ConcreteCorollaries

end RiemannianGeometry

end
