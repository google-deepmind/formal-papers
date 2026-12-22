/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Nonlinear Havin–Maz'ya and Hedberg–Wolff Potentials

This module formalizes the continuous, $R$-truncated, and dyadic Hedberg–Wolff nonlinear potentials
of measures on pseudometric and metric measure spaces (`TauCeti.wolffPotential`,
`TauCeti.truncatedWolffPotential`, `TauCeti.dyadicWolffPotential`), together with their linear
Tonelli collapse to `TauCeti.rieszPotential` at $p = 2$, sharp two-sided dyadic comparability with
explicit $(\log 2)\, 2^{\pm \theta}$ constants, exact radial evaluation on Dirac point masses at and
away from the pole, local and global upper Ahlfors volume-decay bounds, and concrete active and
singular separation witnesses on $\mathbb{R}^3$.

## Main declarations

* `TauCeti.wolffIntegrand`, `TauCeti.wolffPotential`, `TauCeti.truncatedWolffPotential`,
  `TauCeti.dyadicWolffPotential`: continuous, $R$-truncated, and dyadic Hedberg–Wolff potentials.
* `TauCeti.wolffPotential_zero`, `TauCeti.wolffPotential_mono`, `TauCeti.wolffPotential_smul`,
  `TauCeti.wolffPotential_smul_ennreal`, `TauCeti.iSup_truncatedWolffPotential_of_tendsto_atTop`,
  `TauCeti.tendsto_truncatedWolffPotential_atTop`: zero-measure vanishing, measure monotonicity,
  $(p - 1)^{-1}$-homogeneity, and monotone truncation convergence along $R_m \to \infty$.
* `TauCeti.wolffPotential_two_eq_lintegral_edist`,
  `TauCeti.wolffPotential_withDensity_two_eq_rieszPotential`: exact Tonelli identity at $p = 2$ and
  specialization to $(n - 2\alpha)^{-1} I_{2\alpha} f(x)$ via `TauCeti.rieszPotential`.
* `TauCeti.dyadicWolffLowerConst`, `TauCeti.dyadicWolffUpperConst`,
  `TauCeti.dyadicWolffLowerConst_mul_le_wolffPotential`,
  `TauCeti.wolffPotential_le_dyadicWolffUpperConst_mul`, `TauCeti.wolffPotential_dyadic_bounds`:
  sharp two-sided dyadic equivalence for $1 < p$ and $\alpha p \le s$.
* `TauCeti.wolffPotential_dirac_self`, `TauCeti.truncatedWolffPotential_dirac_self`,
  `TauCeti.wolffPotential_dirac_of_ne`, `TauCeti.truncatedWolffPotential_dirac_of_dist_lt`,
  `TauCeti.truncatedWolffPotential_dirac_of_le_dist`: exact Dirac point-mass formulas.
* `TauCeti.truncatedWolffPotential_le_of_measure_ball_le`,
  `TauCeti.truncatedWolffPotential_lt_top_of_measure_ball_le`,
  `TauCeti.wolffPotential_le_of_measure_ball_le`,
  `TauCeti.wolffPotential_lt_top_of_measure_ball_le`: upper Ahlfors local and global bounds.
* `TauCeti.wolffPotential_restrict_unitBall_euclideanThree_two`,
  `TauCeti.wolffPotential_restrict_unitBall_euclideanThree_three`,
  `TauCeti.truncatedWolffPotential_restrict_unitBall_euclideanThree_three`,
  `TauCeti.wolffPotential_restrict_unitBall_euclideanThree_critical_eq_top`,
  `TauCeti.wolffPotential_dirac_euclideanThree_zero_eq_top`,
  `TauCeti.wolffPotential_dirac_euclideanThree_single_pos_lt_top`: witnesses on $\mathbb{R}^3$.

## References

* Shiguang Ma, Zijian Wang, *$N$ -Laplacian and $N/2$-Hessian type equations with exponential
  reaction term and measure data*, arXiv:2407.08266 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace TauCeti

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

/-! ### 1. Continuous, Truncated, and Dyadic Hedberg–Wolff Potentials (`def:npp-wolff-potential`) -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Radial Hedberg–Wolff integrand $(\mu(B(x, r))\, r^{\alpha p - s})^{1 / (p - 1)} / r$. -/
def wolffIntegrand (μ : Measure X) (α p s : ℝ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  (μ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) / ENNReal.ofReal r

/-- Definitional unfolding of `wolffIntegrand`. -/
theorem wolffIntegrand_def (μ : Measure X) (α p s : ℝ) (x : X) (r : ℝ) :
    wolffIntegrand μ α p s x r =
      (μ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) / ENNReal.ofReal r := (rfl)

/-- Continuous Hedberg–Wolff potential $\mathcal{W}_{\alpha, p, s}^\mu(x)$ on $(0, \infty)$. -/
def wolffPotential (μ : Measure X) (α p s : ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), wolffIntegrand μ α p s x r

/-- Definitional unfolding of `wolffPotential`. -/
theorem wolffPotential_def (μ : Measure X) (α p s : ℝ) (x : X) :
    wolffPotential μ α p s x = ∫⁻ r in Ioi (0 : ℝ), wolffIntegrand μ α p s x r := (rfl)

/-- $R$-truncated Hedberg–Wolff potential $\mathcal{W}_{\alpha, p, s}^{\mu, R}(x)$ on $(0, R]$. -/
def truncatedWolffPotential (μ : Measure X) (α p s R : ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ r in Ioc (0 : ℝ) R, wolffIntegrand μ α p s x r

/-- Definitional unfolding of `truncatedWolffPotential`. -/
theorem truncatedWolffPotential_def (μ : Measure X) (α p s R : ℝ) (x : X) :
    truncatedWolffPotential μ α p s R x = ∫⁻ r in Ioc (0 : ℝ) R, wolffIntegrand μ α p s x r := (rfl)

/-- Dyadic Hedberg–Wolff series $\mathcal{W}_{\alpha, p, s}^{\mu, \mathrm{dyad}}(x)$ (`k : ℤ`). -/
def dyadicWolffPotential (μ : Measure X) (α p s : ℝ) (x : X) : ℝ≥0∞ :=
  ∑' k : ℤ, (μ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^
    (1 / (p - 1))

/-- Definitional unfolding of `dyadicWolffPotential`. -/
theorem dyadicWolffPotential_def (μ : Measure X) (α p s : ℝ) (x : X) :
    dyadicWolffPotential μ α p s x =
      ∑' k : ℤ, (μ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^
        (1 / (p - 1)) := (rfl)

private lemma measurable_wolffIntegrand (μ : Measure X) (α p s : ℝ) (x : X) :
    Measurable (wolffIntegrand μ α p s x) := by
  have hball : Measurable fun r : ℝ ↦ μ (ball x r) :=
    Monotone.measurable fun _ _ hr ↦ measure_mono (ball_subset_ball hr)
  exact ((hball.mul (by fun_prop)).pow_const _).div (by fun_prop)

/-- For $1 < p$, the radial Hedberg–Wolff integrand of the zero measure vanishes identically. -/
@[simp, grind =]
theorem wolffIntegrand_zero (α : ℝ) {p : ℝ} (hp : 1 < p) (s : ℝ) (x : X) (r : ℝ) :
    wolffIntegrand (0 : Measure X) α p s x r = 0 := by
  rw [wolffIntegrand, FunLike.coe_zero, Pi.zero_apply, zero_mul,
    ENNReal.zero_rpow_of_pos (div_pos one_pos (sub_pos.mpr hp)), ENNReal.zero_div]

/-- For $1 < p$, the continuous Hedberg–Wolff potential of the zero measure vanishes identically. -/
@[simp, grind =]
theorem wolffPotential_zero (α : ℝ) {p : ℝ} (hp : 1 < p) (s : ℝ) (x : X) :
    wolffPotential (0 : Measure X) α p s x = 0 := by simp [wolffPotential, wolffIntegrand_zero α hp]

/-- For $1 < p$, the $R$-truncated Hedberg–Wolff potential of the zero measure vanishes. -/
@[simp, grind =]
theorem truncatedWolffPotential_zero (α : ℝ) {p : ℝ} (hp : 1 < p) (s R : ℝ) (x : X) :
    truncatedWolffPotential (0 : Measure X) α p s R x = 0 := by
  simp [truncatedWolffPotential, wolffIntegrand_zero α hp]

/-- For $1 < p$, the dyadic Hedberg–Wolff series of the zero measure vanishes. -/
@[simp, grind =]
theorem dyadicWolffPotential_zero (α : ℝ) {p : ℝ} (hp : 1 < p) (s : ℝ) (x : X) :
    dyadicWolffPotential (0 : Measure X) α p s x = 0 := by
  rw [dyadicWolffPotential, tsum_eq_zero_iff]; intro k
  rw [FunLike.coe_zero, Pi.zero_apply, zero_mul,
    ENNReal.zero_rpow_of_pos (div_pos one_pos (sub_pos.mpr hp))]

/-- For $R \le 0$, the truncation interval $(0, R]$ is empty so `truncatedWolffPotential` is `0`. -/
@[simp, grind =]
theorem truncatedWolffPotential_of_nonpos (μ : Measure X) (α p s : ℝ) {R : ℝ} (hR : R ≤ 0)
    (x : X) : truncatedWolffPotential μ α p s R x = 0 := by
  simp [truncatedWolffPotential, Ioc_eq_empty_of_le hR]

/-- Monotonicity of `wolffIntegrand` in the measure $\mu$ for $1 < p$. -/
theorem wolffIntegrand_mono {μ₁ μ₂ : Measure X} (hμ : μ₁ ≤ μ₂) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) (r : ℝ) :
    wolffIntegrand μ₁ α p s x r ≤ wolffIntegrand μ₂ α p s x r :=
  ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (mul_le_mul_left (hμ (ball x r)) _)
    (div_nonneg zero_le_one (sub_pos.mpr hp).le)) _

/-- Monotonicity of `wolffPotential` in the measure $\mu$ for $1 < p$. -/
theorem wolffPotential_mono {μ₁ μ₂ : Measure X} (hμ : μ₁ ≤ μ₂) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) :
    wolffPotential μ₁ α p s x ≤ wolffPotential μ₂ α p s x :=
  lintegral_mono fun r ↦ wolffIntegrand_mono hμ α hp s x r

/-- Monotonicity of `truncatedWolffPotential` in the measure $\mu$ for $1 < p$. -/
theorem truncatedWolffPotential_mono {μ₁ μ₂ : Measure X} (hμ : μ₁ ≤ μ₂) (α : ℝ) {p : ℝ}
    (hp : 1 < p) (s R : ℝ) (x : X) :
    truncatedWolffPotential μ₁ α p s R x ≤ truncatedWolffPotential μ₂ α p s R x :=
  lintegral_mono fun r ↦ wolffIntegrand_mono hμ α hp s x r

/-- Monotonicity of `dyadicWolffPotential` in the measure $\mu$ for $1 < p$. -/
theorem dyadicWolffPotential_mono {μ₁ μ₂ : Measure X} (hμ : μ₁ ≤ μ₂) (α : ℝ) {p : ℝ}
    (hp : 1 < p) (s : ℝ) (x : X) :
    dyadicWolffPotential μ₁ α p s x ≤ dyadicWolffPotential μ₂ α p s x :=
  tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow
    (mul_le_mul_left (hμ (ball x ((2 : ℝ) ^ k))) _) (div_nonneg zero_le_one (sub_pos.mpr hp).le)

/-- Monotonicity of `truncatedWolffPotential` in the truncation radius $R$. -/
theorem truncatedWolffPotential_mono_radius (μ : Measure X) (α p s : ℝ) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) (x : X) :
    truncatedWolffPotential μ α p s R₁ x ≤ truncatedWolffPotential μ α p s R₂ x :=
  lintegral_mono_set (Ioc_subset_Ioc_right hR)

/-- Every $R$-truncated Hedberg–Wolff potential is bounded above by the full potential. -/
theorem truncatedWolffPotential_le_wolffPotential (μ : Measure X) (α p s R : ℝ) (x : X) :
    truncatedWolffPotential μ α p s R x ≤ wolffPotential μ α p s x :=
  lintegral_mono_set Ioc_subset_Ioi_self

/-- Decomposition of `wolffPotential` at radius $R \ge 0$ into `truncatedWolffPotential` and the
tail integral over $(R, \infty)$. -/
theorem wolffPotential_eq_truncatedWolffPotential_add_tail (μ : Measure X) (α p s : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (x : X) :
    wolffPotential μ α p s x =
      truncatedWolffPotential μ α p s R x + ∫⁻ r in Ioi R, wolffIntegrand μ α p s x r := by
  rw [wolffPotential, ← Ioc_union_Ioi_eq_Ioi hR,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]; rfl

/-! ### 2. Homogeneity and Truncation Convergence (`thm:npp-wolff-properties` (a)) -/

/-- Positive $(p - 1)^{-1}$-homogeneity of `wolffIntegrand` under `ℝ≥0∞` scaling ($1 < p$). -/
@[simp, grind =]
theorem wolffIntegrand_smul_ennreal (c : ℝ≥0∞) (μ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) (r : ℝ) :
    wolffIntegrand (c • μ) α p s x r = c ^ (1 / (p - 1)) * wolffIntegrand μ α p s x r := by
  simp only [wolffIntegrand, smul_apply, smul_eq_mul, mul_assoc]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one (sub_pos.mpr hp).le), mul_div_assoc]

/-- Positive $(p - 1)^{-1}$-homogeneity of `wolffPotential` under `ℝ≥0∞` scaling ($1 < p$). -/
@[simp, grind =]
theorem wolffPotential_smul_ennreal (c : ℝ≥0∞) (μ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) :
    wolffPotential (c • μ) α p s x = c ^ (1 / (p - 1)) * wolffPotential μ α p s x := by
  simp_rw [wolffPotential, wolffIntegrand_smul_ennreal c μ α hp s x]
  exact lintegral_const_mul _ (measurable_wolffIntegrand μ α p s x)

/-- Positive $(p - 1)^{-1}$-homogeneity of `wolffPotential` under `ℝ≥0` scaling ($1 < p$). -/
@[simp, grind =]
theorem wolffPotential_smul (c : ℝ≥0) (μ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) :
    wolffPotential (c • μ) α p s x = (c : ℝ≥0∞) ^ (1 / (p - 1)) * wolffPotential μ α p s x :=
  Measure.coe_nnreal_smul c μ ▸ wolffPotential_smul_ennreal c μ α hp s x

/-- Homogeneity of `truncatedWolffPotential` under `ℝ≥0∞` measure scaling ($1 < p$). -/
@[simp, grind =]
theorem truncatedWolffPotential_smul_ennreal (c : ℝ≥0∞) (μ : Measure X) (α : ℝ) {p : ℝ}
    (hp : 1 < p) (s R : ℝ) (x : X) :
    truncatedWolffPotential (c • μ) α p s R x =
      c ^ (1 / (p - 1)) * truncatedWolffPotential μ α p s R x := by
  simp_rw [truncatedWolffPotential, wolffIntegrand_smul_ennreal c μ α hp s x]
  exact lintegral_const_mul _ (measurable_wolffIntegrand μ α p s x)

/-- Homogeneity of `truncatedWolffPotential` under `ℝ≥0` measure scaling ($1 < p$). -/
@[simp, grind =]
theorem truncatedWolffPotential_smul (c : ℝ≥0) (μ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s R : ℝ) (x : X) :
    truncatedWolffPotential (c • μ) α p s R x =
      (c : ℝ≥0∞) ^ (1 / (p - 1)) * truncatedWolffPotential μ α p s R x :=
  Measure.coe_nnreal_smul c μ ▸ truncatedWolffPotential_smul_ennreal c μ α hp s R x

/-- Positive $(p - 1)^{-1}$-homogeneity of `dyadicWolffPotential` under `ℝ≥0∞` scaling ($1 < p$). -/
@[simp, grind =]
theorem dyadicWolffPotential_smul_ennreal (c : ℝ≥0∞) (μ : Measure X) (α : ℝ) {p : ℝ}
    (hp : 1 < p) (s : ℝ) (x : X) :
    dyadicWolffPotential (c • μ) α p s x =
      c ^ (1 / (p - 1)) * dyadicWolffPotential μ α p s x := by
  simp only [dyadicWolffPotential, smul_apply, smul_eq_mul, mul_assoc]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one (sub_pos.mpr hp).le)]
  exact ENNReal.tsum_mul_left

/-- Positive $(p - 1)^{-1}$-homogeneity of `dyadicWolffPotential` under `ℝ≥0` scaling ($1 < p$). -/
@[simp, grind =]
theorem dyadicWolffPotential_smul (c : ℝ≥0) (μ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) :
    dyadicWolffPotential (c • μ) α p s x =
      (c : ℝ≥0∞) ^ (1 / (p - 1)) * dyadicWolffPotential μ α p s x :=
  Measure.coe_nnreal_smul c μ ▸ dyadicWolffPotential_smul_ennreal c μ α hp s x

/-- Along any monotone sequence $R : \mathbb{N} \to \mathbb{R}$ tending to $+\infty$, the supremum
of `truncatedWolffPotential μ α p s (R m) x` equals `wolffPotential μ α p s x`. -/
theorem iSup_truncatedWolffPotential_of_tendsto_atTop (μ : Measure X) (α p s : ℝ) (x : X)
    {R : ℕ → ℝ} (hR_mono : Monotone R) (hR_top : Tendsto R atTop atTop) :
    ⨆ m, truncatedWolffPotential μ α p s (R m) x = wolffPotential μ α p s x := by
  have hdir : Directed (· ⊆ ·) fun m : ℕ ↦ Ioc (0 : ℝ) (R m) := fun m₁ m₂ ↦
    ⟨max m₁ m₂, Ioc_subset_Ioc_right (hR_mono (le_max_left m₁ m₂)),
      Ioc_subset_Ioc_right (hR_mono (le_max_right m₁ m₂))⟩
  have hunion : (⋃ m : ℕ, Ioc (0 : ℝ) (R m)) = Ioi (0 : ℝ) := by
    ext r; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ let ⟨m, hm⟩ := (tendsto_atTop.mp hR_top r).exists
      ⟨m, hr, hm⟩⟩
  rw [wolffPotential, ← hunion, setLIntegral_iUnion_of_directed _ hdir]; rfl

/-- Along any monotone sequence $R : \mathbb{N} \to \mathbb{R}$ tending to $+\infty$,
`truncatedWolffPotential μ α p s (R m) x` converges to `wolffPotential μ α p s x` in the order
topology on $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tendsto_truncatedWolffPotential_atTop (μ : Measure X) (α p s : ℝ) (x : X)
    {R : ℕ → ℝ} (hR_mono : Monotone R) (hR_top : Tendsto R atTop atTop) :
    Tendsto (fun m ↦ truncatedWolffPotential μ α p s (R m) x) atTop
      (𝓝 (wolffPotential μ α p s x)) := by
  rw [← iSup_truncatedWolffPotential_of_tendsto_atTop μ α p s x hR_mono hR_top]
  exact tendsto_atTop_iSup fun _ _ hm ↦
    truncatedWolffPotential_mono_radius μ α p s (hR_mono hm) x

end Definitions

/-! ### 3. Tonelli Collapse at $p = 2$ and Riesz Bridge (`thm:npp-wolff-properties` (b)) -/

section LinearCollapse

/-- **Tonelli collapse of the Hedberg–Wolff potential at $p = 2$.** For $\gamma > 0$ and any
$s$-finite opens-measurable measure $\mu$ on a pseudometric space $X$,
$\mathcal{W}_{\alpha, 2, 2\alpha + \gamma}^\mu(x)$ equals
$\gamma^{-1} \int_X \mathrm{edist}(x, y)^{-\gamma}\,d\mu(y)$ at every $x \in X$ (including atoms
where $\mathrm{edist}(x, y) = 0$ gives $0^{-\gamma} = \infty$ on both sides). -/
theorem wolffPotential_two_eq_lintegral_edist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (α : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (x : X) :
    wolffPotential μ α 2 (2 * α + γ) x = ENNReal.ofReal γ⁻¹ * ∫⁻ y, edist x y ^ (-γ) ∂μ := by
  have hintegrand : ∀ r ∈ Ioi (0 : ℝ),
      wolffIntegrand μ α 2 (2 * α + γ) x r = μ (ball x r) * ENNReal.ofReal (r ^ (-γ - 1)) := by
    intro r (hr : 0 < r)
    rw [wolffIntegrand, show α * 2 - (2 * α + γ) = -γ by ring,
      show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, ENNReal.rpow_one, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos hr, mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_neg_one,
      ← Real.rpow_add hr, sub_eq_add_neg]
  rw [wolffPotential, setLIntegral_congr_fun measurableSet_Ioi hintegrand]
  let F : ℝ → X → ℝ≥0∞ := fun r y ↦
    (ball x r).indicator (1 : X → ℝ≥0∞) y * ENNReal.ofReal (r ^ (-γ - 1))
  have hpull : ∀ r : ℝ, μ (ball x r) * ENNReal.ofReal (r ^ (-γ - 1)) = ∫⁻ y, F r y ∂μ := fun r ↦ by
    rw [← Measure.restrict_apply_univ (μ := μ) (s := ball x r), ← one_mul (μ.restrict _ _),
      ← lintegral_const, ← Pi.one_def, ← lintegral_indicator measurableSet_ball]
    exact (lintegral_mul_const _ (measurable_const.indicator measurableSet_ball)).symm
  simp_rw [hpull]
  have hdist_meas : Measurable fun y : X ↦ dist y x :=
    (continuous_id.dist continuous_const).measurable
  have hF_meas : Measurable (uncurry F) := by
    have hset : MeasurableSet {q : ℝ × X | dist q.2 x < q.1} :=
      measurableSet_lt (hdist_meas.comp measurable_snd) measurable_fst
    have heq : (fun q : ℝ × X ↦ (ball x q.1).indicator (1 : X → ℝ≥0∞) q.2) =
        {q : ℝ × X | dist q.2 x < q.1}.indicator 1 := by
      ext ⟨r, y⟩; by_cases h : dist y x < r <;> simp [h]
    exact (heq ▸ measurable_const.indicator hset).mul (by fun_prop)
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  have hmeas_edist : Measurable fun y : X ↦ edist x y ^ (-γ) := by
    have hed : (fun y : X ↦ edist x y ^ (-γ)) =
        fun y : X ↦ ENNReal.ofReal (dist y x) ^ (-γ) := by
      ext y; rw [edist_dist, dist_comm]
    exact hed ▸ (ENNReal.measurable_ofReal.comp hdist_meas).pow_const (-γ)
  rw [← lintegral_const_mul _ hmeas_edist]
  refine lintegral_congr fun y ↦ ?_
  have hF_y : ∀ r ∈ Ioi (0 : ℝ),
      F r y = (Ioi (dist x y)).indicator (fun t ↦ ENNReal.ofReal (t ^ (-γ - 1))) r := fun r _ ↦ by
    by_cases h : dist x y < r
    · have h' : y ∈ ball x r := by rwa [mem_ball, dist_comm]
      rw [indicator_of_mem (mem_Ioi.mpr h)]; simp [F, indicator_of_mem h']
    · have h' : y ∉ ball x r := by rwa [mem_ball, dist_comm]
      have hr' : r ∉ Ioi (dist x y) := h
      rw [indicator_of_notMem hr']; simp [F, indicator_of_notMem h']
  rw [setLIntegral_congr_fun measurableSet_Ioi hF_y, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi dist_nonneg)]
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hd | hd
  · rw [← hd, lintegral_ofReal_rpow_Ioi, edist_dist, ← hd, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hγ),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ)).ne']
  · rw [lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hd, edist_dist,
      ENNReal.ofReal_rpow_of_pos hd, ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le)]
    congr 1; rw [show -γ - 1 + 1 = -γ by ring]; field_simp [hγ.ne']

/-- **Exact bridge from `wolffPotential` at $p = 2$ to `TauCeti.rieszPotential`.** On a Borel
real normed space $E$ with $n = \mathrm{finrank}\,\mathbb{R}\,E$ (in particular any
finite-dimensional real normed space of dimension $n$) equipped with an $s$-finite measure $m$,
whenever $2\alpha < n$ and $y \mapsto \lVert f(y)\rVert_e$ is $m$-almost-everywhere measurable,
the density measure $\mu_f = m.\mathrm{withDensity}(\lVert f(\cdot)\rVert_e)$ satisfies
$\mathcal{W}_{\alpha, 2, n}^{\mu_f}(x) = (n - 2\alpha)^{-1}\, I_{2\alpha} f(x)$. -/
theorem wolffPotential_withDensity_two_eq_rieszPotential {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [SFinite m] [ENorm F] {α : ℝ} (hαn : 2 * α < finrank ℝ E) {f : E → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) m) (x : E) :
    wolffPotential (m.withDensity fun y ↦ ‖f y‖ₑ) α 2 (finrank ℝ E) x =
      ENNReal.ofReal (((finrank ℝ E : ℝ) - 2 * α)⁻¹) * rieszPotential m (2 * α) f x := by
  have hγ : 0 < (finrank ℝ E : ℝ) - 2 * α := sub_pos.mpr hαn
  have hs : (finrank ℝ E : ℝ) = 2 * α + ((finrank ℝ E : ℝ) - 2 * α) := by ring
  rw [hs, wolffPotential_two_eq_lintegral_edist (m.withDensity fun y ↦ ‖f y‖ₑ) α hγ x, ← hs]
  congr 1
  have hmeas_k : Measurable fun y : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) - 2 * α)) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul₀ hf hmeas_k.aemeasurable, rieszPotential_def]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply, eDist_eq_eNorm_sub]
  rw [mul_comm, show -((finrank ℝ E : ℝ) - 2 * α) = 2 * α - finrank ℝ E by ring]

end LinearCollapse

/-! ### 4. Sharp Two-Sided Dyadic Equivalence (`thm:npp-wolff-properties` (c)) -/

section DyadicEquivalence

/-- Lower dyadic comparison constant $(\log 2)\, 2^{-(s - \alpha p)/(p - 1)}$ in `ℝ≥0∞`. -/
def dyadicWolffLowerConst (α p s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ (-((s - α * p) / (p - 1))))

/-- Definitional unfolding of `dyadicWolffLowerConst`. -/
theorem dyadicWolffLowerConst_def (α p s : ℝ) :
    dyadicWolffLowerConst α p s =
      ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ (-((s - α * p) / (p - 1)))) := (rfl)

/-- Upper dyadic comparison constant $(\log 2)\, 2^{(s - \alpha p)/(p - 1)}$ in `ℝ≥0∞`. -/
def dyadicWolffUpperConst (α p s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ ((s - α * p) / (p - 1)))

/-- Definitional unfolding of `dyadicWolffUpperConst`. -/
theorem dyadicWolffUpperConst_def (α p s : ℝ) :
    dyadicWolffUpperConst α p s =
      ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ ((s - α * p) / (p - 1))) := (rfl)

/-- Positivity of the lower dyadic Hedberg–Wolff comparison constant `dyadicWolffLowerConst`. -/
theorem dyadicWolffLowerConst_pos (α p s : ℝ) : 0 < dyadicWolffLowerConst α p s :=
  ENNReal.ofReal_pos.mpr (mul_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos two_pos _))

/-- The lower dyadic Hedberg–Wolff comparison constant `dyadicWolffLowerConst` is not `∞`. -/
@[simp]
theorem dyadicWolffLowerConst_ne_top (α p s : ℝ) : dyadicWolffLowerConst α p s ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- Finiteness of the lower dyadic Hedberg–Wolff comparison constant `dyadicWolffLowerConst`. -/
theorem dyadicWolffLowerConst_lt_top (α p s : ℝ) : dyadicWolffLowerConst α p s < ∞ :=
  ENNReal.ofReal_lt_top

/-- Positivity of the upper dyadic Hedberg–Wolff comparison constant `dyadicWolffUpperConst`. -/
theorem dyadicWolffUpperConst_pos (α p s : ℝ) : 0 < dyadicWolffUpperConst α p s :=
  ENNReal.ofReal_pos.mpr (mul_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos two_pos _))

/-- The upper dyadic Hedberg–Wolff comparison constant `dyadicWolffUpperConst` is not `∞`. -/
@[simp]
theorem dyadicWolffUpperConst_ne_top (α p s : ℝ) : dyadicWolffUpperConst α p s ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- Finiteness of the upper dyadic Hedberg–Wolff comparison constant `dyadicWolffUpperConst`. -/
theorem dyadicWolffUpperConst_lt_top (α p s : ℝ) : dyadicWolffUpperConst α p s < ∞ :=
  ENNReal.ofReal_lt_top

/-- Order comparison `dyadicWolffLowerConst α p s ≤ dyadicWolffUpperConst α p s` for $1 < p$ and
$\alpha p \le s$. -/
theorem dyadicWolffLowerConst_le_dyadicWolffUpperConst {α p s : ℝ} (hp : 1 < p)
    (hαps : α * p ≤ s) :
    dyadicWolffLowerConst α p s ≤ dyadicWolffUpperConst α p s := by
  have hθ : 0 ≤ (s - α * p) / (p - 1) := div_nonneg (sub_nonneg.mpr hαps) (sub_pos.mpr hp).le
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg one_le_two))
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

private lemma setLIntegral_Ico_zpow_two_inv (k : ℤ) :
    ∫⁻ r in Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (ENNReal.ofReal r)⁻¹ =
      ENNReal.ofReal (Real.log 2) := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hk1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [zpow_add_one₀ two_ne_zero]; linarith
  have hcongr : ∫⁻ r in Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (ENNReal.ofReal r)⁻¹ =
      ∫⁻ r in Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal r⁻¹ := by
    rw [setLIntegral_congr Ico_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      (ENNReal.ofReal_inv_of_pos (hk.trans hr.1)).symm
  have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact intervalIntegral.intervalIntegrable_inv
      (fun r hr ↦ (hk.trans_le ((uIcc_of_le hle ▸ hr).1)).ne') continuousOn_id
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)))] fun r : ℝ ↦ r⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      using inv_nonneg.2 (hk.trans hr.1).le
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hle,
    integral_inv_of_pos hk hk1, zpow_add_one₀ two_ne_zero, mul_div_cancel_left₀ _ hk.ne']

private lemma wolffPotential_eq_tsum_Ico {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (α p s : ℝ) (x : X) :
    wolffPotential μ α p s x =
      ∑' k : ℤ, ∫⁻ r in Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), wolffIntegrand μ α p s x r := by
  have hunion : (⋃ k : ℤ, Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = Ioi (0 : ℝ) := by
    ext r
    simp only [mem_iUnion, mem_Ico, mem_Ioi]
    exact ⟨fun ⟨k, hk, _⟩ ↦ (zpow_pos two_pos k).trans_le hk,
      fun hr ↦ exists_mem_Ico_zpow hr one_lt_two⟩
  have hlt_disj : ∀ {k₁ k₂ : ℤ}, k₁ < k₂ →
      Disjoint (Ico ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ (k₁ + 1)))
        (Ico ((2 : ℝ) ^ k₂) ((2 : ℝ) ^ (k₂ + 1))) := fun hk ↦ by
    rw [disjoint_iff_inter_eq_empty]; ext r
    simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hr1_hi⟩, hr2_lo, _⟩
    exact not_lt_of_ge
      ((zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hk)).trans hr2_lo) hr1_hi
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
    fun _ _ hne ↦ hne.lt_or_gt.elim hlt_disj fun hgt ↦ (hlt_disj hgt).symm
  rw [wolffPotential, ← hunion, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]

/-- **Lower dyadic bound for `wolffPotential`.** For $1 < p$ and $\alpha p \le s$,
`dyadicWolffLowerConst α p s * dyadicWolffPotential μ α p s x ≤ wolffPotential μ α p s x`. -/
theorem dyadicWolffLowerConst_mul_le_wolffPotential {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {α p s : ℝ} (hp : 1 < p) (hαps : α * p ≤ s) (x : X) :
    dyadicWolffLowerConst α p s * dyadicWolffPotential μ α p s x ≤ wolffPotential μ α p s x := by
  have hβ : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (sub_pos.mpr hp).le
  rw [wolffPotential_eq_tsum_Ico, dyadicWolffPotential, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hscale : dyadicWolffLowerConst α p s *
        (μ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^ (1 / (p - 1)) =
      (μ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (α * p - s))) ^
        (1 / (p - 1)) * ENNReal.ofReal (Real.log 2) := by
    have h2pow : ((2 : ℝ) ^ (k + 1)) ^ (α * p - s) =
        (2 : ℝ) ^ (α * p - s) * ((2 : ℝ) ^ k) ^ (α * p - s) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ k), Real.mul_rpow two_pos.le hk.le]
    have htheta : (2 : ℝ) ^ (-((s - α * p) / (p - 1))) =
        ((2 : ℝ) ^ (α * p - s)) ^ (1 / (p - 1)) := by
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [dyadicWolffLowerConst, ENNReal.ofReal_mul (Real.log_nonneg one_le_two), htheta,
      ← ENNReal.ofReal_rpow_of_pos (by positivity), h2pow, ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hβ, mul_comm (ENNReal.ofReal (Real.log 2))]
    congr 2; ring
  rw [hscale, ← setLIntegral_Ico_zpow_two_inv k, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ico fun r hr ↦ ?_
  rw [wolffIntegrand, div_eq_mul_inv]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul' (measure_mono (ball_subset_ball hr.1))
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hk.trans_le hr.1) hr.2.le
      (sub_nonpos.mpr hαps)))) hβ) _

/-- **Upper dyadic bound for `wolffPotential`.** For $1 < p$ and $\alpha p \le s$,
`wolffPotential μ α p s x ≤ dyadicWolffUpperConst α p s * dyadicWolffPotential μ α p s x`. -/
theorem wolffPotential_le_dyadicWolffUpperConst_mul {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {α p s : ℝ} (hp : 1 < p) (hαps : α * p ≤ s) (x : X) :
    wolffPotential μ α p s x ≤ dyadicWolffUpperConst α p s * dyadicWolffPotential μ α p s x := by
  have hβ : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (sub_pos.mpr hp).le
  let g : ℤ → ℝ≥0∞ := fun k ↦
    (μ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^ (1 / (p - 1))
  have hshift : ∑' k : ℤ, g (k + 1) = dyadicWolffPotential μ α p s x :=
    (Equiv.addRight (1 : ℤ)).tsum_eq g
  rw [wolffPotential_eq_tsum_Ico, ← hshift, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hscale : dyadicWolffUpperConst α p s * g (k + 1) =
      (μ (ball x ((2 : ℝ) ^ (k + 1))) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^
        (1 / (p - 1)) * ENNReal.ofReal (Real.log 2) := by
    have h2pow : (2 : ℝ) ^ (s - α * p) * ((2 : ℝ) ^ (k + 1)) ^ (α * p - s) =
        ((2 : ℝ) ^ k) ^ (α * p - s) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ k), Real.mul_rpow two_pos.le hk.le,
        ← mul_assoc, ← Real.rpow_add two_pos]; simp
    have htheta : (2 : ℝ) ^ ((s - α * p) / (p - 1)) =
        ((2 : ℝ) ^ (s - α * p)) ^ (1 / (p - 1)) := by
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [dyadicWolffUpperConst, ENNReal.ofReal_mul (Real.log_nonneg one_le_two), htheta,
      ← ENNReal.ofReal_rpow_of_pos (by positivity)]
    simp only [g]
    rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hβ, mul_comm (ENNReal.ofReal (Real.log 2))]
    congr 2
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), h2pow]
  rw [hscale, ← setLIntegral_Ico_zpow_two_inv k, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ico fun r hr ↦ ?_
  rw [wolffIntegrand, div_eq_mul_inv]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul' (measure_mono (ball_subset_ball hr.2.le))
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hk hr.1 (sub_nonpos.mpr hαps)))) hβ) _

/-- **Sharp two-sided dyadic equivalence** between the continuous Hedberg–Wolff potential and the
dyadic Hedberg–Wolff series for $1 < p$ and $\alpha p \le s$. -/
theorem wolffPotential_dyadic_bounds {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {α p s : ℝ} (hp : 1 < p) (hαps : α * p ≤ s) (x : X) :
    dyadicWolffLowerConst α p s * dyadicWolffPotential μ α p s x ≤ wolffPotential μ α p s x ∧
      wolffPotential μ α p s x ≤ dyadicWolffUpperConst α p s * dyadicWolffPotential μ α p s x :=
  ⟨dyadicWolffLowerConst_mul_le_wolffPotential μ hp hαps x,
    wolffPotential_le_dyadicWolffUpperConst_mul μ hp hαps x⟩

/-- Finiteness equivalence between `wolffPotential` and `dyadicWolffPotential` for $1 < p$ and
$\alpha p \le s$. -/
theorem wolffPotential_lt_top_iff_dyadicWolffPotential_lt_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {α p s : ℝ} (hp : 1 < p) (hαps : α * p ≤ s) (x : X) :
    wolffPotential μ α p s x < ∞ ↔ dyadicWolffPotential μ α p s x < ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (wolffPotential_le_dyadicWolffUpperConst_mul μ hp hαps x).trans_lt
      (ENNReal.mul_lt_top (dyadicWolffUpperConst_lt_top α p s) h)⟩
  have hmul := (dyadicWolffLowerConst_mul_le_wolffPotential μ hp hαps x).trans_lt h
  rcases eq_or_ne (dyadicWolffPotential μ α p s x) ∞ with htop | hne
  · rw [htop, ENNReal.mul_top (dyadicWolffLowerConst_pos α p s).ne'] at hmul
    exact absurd rfl hmul.ne
  · exact hne.lt_top

end DyadicEquivalence

/-! ### 5. Exact Radial Evaluation on Dirac Point Masses (`thm:npp-wolff-properties` (d)) -/

section DiracEvaluation

private lemma lintegral_ofReal_rpow_Ioc_eq_top {q R : ℝ} (hq : q ≤ -1) (hR : 0 < R) :
    ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ q) = ∞ := by
  by_contra hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] fun r : ℝ ↦ r ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using Real.rpow_nonneg hr.1.le q
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ q) (Ioo 0 R) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).mp
      (ne_top_of_le_ne_top hne (lintegral_mono_set Ioo_subset_Ioc_self))
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR] at hint
  linarith

private lemma lintegral_ofReal_rpow_Ioc_of_lt {θ a R : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (haR : a ≤ R) :
    ∫⁻ r in Ioc a R, ENNReal.ofReal (r ^ (-θ - 1)) =
      ENNReal.ofReal (θ⁻¹ * (a ^ (-θ) - R ^ (-θ))) := by
  have h0 : (0 : ℝ) ∉ uIcc a R := notMem_uIcc_of_lt ha (ha.trans_le haR)
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-θ - 1)) (Ioc a R) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le haR]
    exact intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a R)] fun r : ℝ ↦ r ^ (-θ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      using Real.rpow_nonneg (ha.trans hr.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le haR,
    integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  congr 1; rw [show -θ - 1 + 1 = -θ by ring]; field_simp [hθ.ne']; ring

private lemma wolffIntegrand_of_measure_ball_eq_one {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {α p s : ℝ} {x : X} {r : ℝ} (hr : 0 < r)
    (hball : μ (ball x r) = 1) :
    wolffIntegrand μ α p s x r = ENNReal.ofReal (r ^ (-(s - α * p) / (p - 1) - 1)) := by
  rw [wolffIntegrand, hball, one_mul, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _),
    ← Real.rpow_mul hr.le, ← Real.rpow_neg_one, ← Real.rpow_add hr]
  congr 2; ring

private lemma wolffIntegrand_dirac_eq_indicator_Ioi {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x x₀ : X) {α p s : ℝ} (hp : 1 < p)
    {r : ℝ} (hr : 0 < r) :
    wolffIntegrand (Measure.dirac x₀) α p s x r =
      (Ioi (dist x x₀)).indicator
        (fun t ↦ ENNReal.ofReal (t ^ (-((s - α * p) / (p - 1)) - 1))) r := by
  have hβ : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  by_cases hlt : dist x x₀ < r
  · have hmem : x₀ ∈ ball x r := by rwa [mem_ball, dist_comm]
    have hball : (Measure.dirac x₀) (ball x r) = 1 := by
      rw [Measure.dirac_apply' x₀ measurableSet_ball, indicator_of_mem hmem, Pi.one_apply]
    rw [indicator_of_mem (mem_Ioi.mpr hlt), wolffIntegrand_of_measure_ball_eq_one hr hball,
      neg_div]
  · have hmem : x₀ ∉ ball x r := by rwa [mem_ball, dist_comm]
    have hball : (Measure.dirac x₀) (ball x r) = 0 := by
      rw [Measure.dirac_apply' x₀ measurableSet_ball, indicator_of_notMem hmem]
    have hr' : r ∉ Ioi (dist x x₀) := hlt
    rw [indicator_of_notMem hr', wolffIntegrand, hball, zero_mul, ENNReal.zero_rpow_of_pos hβ,
      ENNReal.zero_div]

/-- At the pole $x_0$, the $R$-truncated Hedberg–Wolff potential ($R > 0$) of $\delta_{x_0}$ is
$\infty$ whenever $1 < p$ and $\alpha p \le s$ (in particular when $\alpha p < s$). -/
theorem truncatedWolffPotential_dirac_self {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {α p s R : ℝ} (hp : 1 < p) (hαps : α * p ≤ s)
    (hR : 0 < R) :
    truncatedWolffPotential (Measure.dirac x₀) α p s R x₀ = ∞ := by
  have hθ : 0 ≤ (s - α * p) / (p - 1) := div_nonneg (sub_nonneg.mpr hαps) (sub_pos.mpr hp).le
  have hcongr : ∀ r ∈ Ioc (0 : ℝ) R,
      wolffIntegrand (Measure.dirac x₀) α p s x₀ r =
        ENNReal.ofReal (r ^ (-((s - α * p) / (p - 1)) - 1)) := fun r hr ↦ by
    rw [wolffIntegrand_dirac_eq_indicator_Ioi x₀ x₀ hp hr.1, dist_self, indicator_of_mem hr.1]
  rw [truncatedWolffPotential, setLIntegral_congr_fun measurableSet_Ioc hcongr]
  exact lintegral_ofReal_rpow_Ioc_eq_top (by linarith) hR

/-- At the pole $x_0$, the continuous Hedberg–Wolff potential of $\delta_{x_0}$ is $\infty$ for
all $\alpha, p, s \in \mathbb{R}$. -/
@[simp, grind =]
theorem wolffPotential_dirac_self {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) (α p s : ℝ) :
    wolffPotential (Measure.dirac x₀) α p s x₀ = ∞ := by
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      wolffIntegrand (Measure.dirac x₀) α p s x₀ r =
        ENNReal.ofReal (r ^ (-(s - α * p) / (p - 1) - 1)) := fun r (hr : 0 < r) ↦ by
    have hball : (Measure.dirac x₀) (ball x₀ r) = 1 := by
      rw [Measure.dirac_apply' x₀ measurableSet_ball, indicator_of_mem (mem_ball_self hr),
        Pi.one_apply]
    exact wolffIntegrand_of_measure_ball_eq_one hr hball
  rw [wolffPotential, setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_ofReal_rpow_Ioi]

/-- **Exact radial formula for a Dirac point mass away from the pole.** On an opens-measurable
metric space $X$, for $x \ne x_0$, $1 < p$, and $\alpha p < s$, the potential
$\mathcal{W}_{\alpha, p, s}^{\delta_{x_0}}(x)$ equals
$\frac{p - 1}{s - \alpha p}\, d(x, x_0)^{-(s - \alpha p)/(p - 1)}$. -/
theorem wolffPotential_dirac_of_ne {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x x₀ : X} (hx : x ≠ x₀) {α p s : ℝ} (hp : 1 < p)
    (hαps : α * p < s) :
    wolffPotential (Measure.dirac x₀) α p s x =
      ENNReal.ofReal ((p - 1) / (s - α * p) * dist x x₀ ^ (-(s - α * p) / (p - 1))) := by
  have hρ : 0 < dist x x₀ := dist_pos.mpr hx
  have hθ : 0 < (s - α * p) / (p - 1) := div_pos (sub_pos.mpr hαps) (sub_pos.mpr hp)
  rw [wolffPotential, setLIntegral_congr_fun measurableSet_Ioi
      (fun r hr ↦ wolffIntegrand_dirac_eq_indicator_Ioi x x₀ hp hr),
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hρ.le),
    lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hρ]
  congr 1; rw [show -((s - α * p) / (p - 1)) - 1 + 1 = -(s - α * p) / (p - 1) by ring]
  field_simp [(sub_pos.mpr hp).ne', (sub_pos.mpr hαps).ne']

/-- **Exact $R$-truncated radial formula for a Dirac point mass** when $d(x, x_0) < R$, $x \ne x_0$,
$1 < p$, and $\alpha p < s$. -/
theorem truncatedWolffPotential_dirac_of_dist_lt {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x x₀ : X} (hx : x ≠ x₀) {α p s R : ℝ} (hp : 1 < p)
    (hαps : α * p < s) (hR : dist x x₀ < R) :
    truncatedWolffPotential (Measure.dirac x₀) α p s R x =
      ENNReal.ofReal ((p - 1) / (s - α * p) *
        (dist x x₀ ^ (-(s - α * p) / (p - 1)) - R ^ (-(s - α * p) / (p - 1)))) := by
  have hρ : 0 < dist x x₀ := dist_pos.mpr hx
  have hθ : 0 < (s - α * p) / (p - 1) := div_pos (sub_pos.mpr hαps) (sub_pos.mpr hp)
  rw [truncatedWolffPotential, setLIntegral_congr_fun measurableSet_Ioc
      (fun r hr ↦ wolffIntegrand_dirac_eq_indicator_Ioi x x₀ hp hr.1),
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Ioi (dist x x₀) ∩ Ioc 0 R = Ioc (dist x x₀) R := by
    ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hρ.trans h1, h2⟩⟩
  rw [hinter, lintegral_ofReal_rpow_Ioc_of_lt hθ hρ hR.le]
  congr 1; rw [neg_div]; field_simp [(sub_pos.mpr hp).ne', (sub_pos.mpr hαps).ne']

/-- When $R \le d(x, x_0)$ and $1 < p$, every ball $B(x, r)$ with $r \in (0, R]$ misses $x_0$, so
`truncatedWolffPotential (Measure.dirac x₀) α p s R x = 0`. -/
theorem truncatedWolffPotential_dirac_of_le_dist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {x x₀ : X} {α p s R : ℝ} (hp : 1 < p)
    (hR : R ≤ dist x x₀) :
    truncatedWolffPotential (Measure.dirac x₀) α p s R x = 0 := by
  have hcongr : ∀ r ∈ Ioc (0 : ℝ) R, wolffIntegrand (Measure.dirac x₀) α p s x r = 0 :=
    fun r hr ↦ by
      rw [wolffIntegrand_dirac_eq_indicator_Ioi x x₀ hp hr.1,
        indicator_of_notMem (not_lt.mpr (hr.2.trans hR))]
  rw [truncatedWolffPotential, setLIntegral_congr_fun measurableSet_Ioc hcongr, lintegral_zero]

end DiracEvaluation

/-! ### 6. Upper Ahlfors Local Decay and Finite-Mass Bounds (`prop:npp-wolff-ahlfors-bound`) -/

section AhlforsBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Upper Ahlfors local decay bound for `truncatedWolffPotential`.** If $1 < p$, $R > 0$,
$M \ge 0$, $\sigma > s - \alpha p$, and $\mu(B(x, r)) \le M r^\sigma$ for all $r \in (0, R]$, then
$\mathcal{W}_{\alpha, p, s}^{\mu, R}(x)$ is bounded above by
$M^{1/(p-1)} \frac{p - 1}{\sigma - (s - \alpha p)} R^{(\sigma - (s - \alpha p))/(p - 1)}$. -/
theorem truncatedWolffPotential_le_of_measure_ball_le {μ : Measure X} {α p s R M σ : ℝ} {x : X}
    (hp : 1 < p) (hR : 0 < R) (hσ : s - α * p < σ) (hM : 0 ≤ M)
    (hμ : ∀ r ∈ Ioc 0 R, μ (ball x r) ≤ ENNReal.ofReal (M * r ^ σ)) :
    truncatedWolffPotential μ α p s R x ≤
      ENNReal.ofReal (M ^ (1 / (p - 1)) * ((p - 1) / (σ - (s - α * p))) *
        R ^ ((σ - (s - α * p)) / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ : 0 < 1 / (p - 1) := div_pos one_pos hp1
  set η : ℝ := (σ - (s - α * p)) / (p - 1)
  have hη : 0 < η := div_pos (sub_pos.mpr hσ) hp1
  have hpt : ∀ r ∈ Ioc (0 : ℝ) R,
      wolffIntegrand μ α p s x r ≤
        ENNReal.ofReal (M ^ (1 / (p - 1))) * ENNReal.ofReal (r ^ (η - 1)) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    calc wolffIntegrand μ α p s x r
        ≤ (ENNReal.ofReal (M * r ^ σ) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) /
            ENNReal.ofReal r := by rw [wolffIntegrand]; gcongr; exact hμ r hr
      _ = ENNReal.ofReal (M ^ (1 / (p - 1))) * ENNReal.ofReal (r ^ (η - 1)) := by
          rw [ENNReal.ofReal_mul hM, mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le σ), ← Real.rpow_add hr0,
            ENNReal.mul_rpow_of_nonneg _ _ hβ.le,
            ← ENNReal.ofReal_rpow_of_nonneg hM hβ.le,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr0 _),
            ← Real.rpow_mul hr0.le, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hr0,
            mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
            ← Real.rpow_neg_one, ← Real.rpow_add hr0]
          congr 3; simp only [η]; ring
  calc truncatedWolffPotential μ α p s R x
      ≤ ∫⁻ r in Ioc (0 : ℝ) R,
          ENNReal.ofReal (M ^ (1 / (p - 1))) * ENNReal.ofReal (r ^ (η - 1)) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (M ^ (1 / (p - 1))) *
          ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (η - 1)) := by
        rw [lintegral_const_mul _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc]
    _ = ENNReal.ofReal (M ^ (1 / (p - 1)) * ((p - 1) / (σ - (s - α * p))) *
          R ^ ((σ - (s - α * p)) / (p - 1))) := by
        rw [lintegral_ofReal_rpow_Ioo (by linarith) hR.le, sub_add_cancel,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
        congr 1; simp only [η]
        field_simp [hp1.ne', (sub_pos.mpr hσ).ne']

/-- Under the local upper Ahlfors decay condition $\mu(B(x, r)) \le M r^\sigma$ on $(0, R]$ with
$\sigma > s - \alpha p$, the $R$-truncated Hedberg–Wolff potential is finite. -/
theorem truncatedWolffPotential_lt_top_of_measure_ball_le {μ : Measure X} {α p s R M σ : ℝ}
    {x : X} (hp : 1 < p) (hR : 0 < R) (hσ : s - α * p < σ) (hM : 0 ≤ M)
    (hμ : ∀ r ∈ Ioc 0 R, μ (ball x r) ≤ ENNReal.ofReal (M * r ^ σ)) :
    truncatedWolffPotential μ α p s R x < ∞ :=
  (truncatedWolffPotential_le_of_measure_ball_le hp hR hσ hM hμ).trans_lt ENNReal.ofReal_lt_top

/-- Tail bound on $(R, \infty)$ for the Hedberg–Wolff integrand in terms of total mass $\mu(X)$ when
$1 < p$, $\alpha p < s$, and $R > 0$. -/
theorem setLIntegral_Ioi_wolffIntegrand_le_univ (μ : Measure X) {α p s R : ℝ} (hp : 1 < p)
    (hαps : α * p < s) (hR : 0 < R) (x : X) :
    ∫⁻ r in Ioi R, wolffIntegrand μ α p s x r ≤
      (μ univ) ^ (1 / (p - 1)) *
        ENNReal.ofReal ((p - 1) / (s - α * p) * R ^ (-(s - α * p) / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ : 0 < 1 / (p - 1) := div_pos one_pos hp1
  have hθ : 0 < (s - α * p) / (p - 1) := div_pos (sub_pos.mpr hαps) hp1
  have hpt : ∀ r ∈ Ioi R,
      wolffIntegrand μ α p s x r ≤
        (μ univ) ^ (1 / (p - 1)) * ENNReal.ofReal (r ^ (-((s - α * p) / (p - 1)) - 1)) := by
    intro r (hr : R < r)
    have hr0 : 0 < r := hR.trans hr
    calc wolffIntegrand μ α p s x r
        ≤ (μ univ * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) / ENNReal.ofReal r :=
          ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
            (mul_le_mul_left (measure_mono (subset_univ (ball x r))) _) hβ.le) _
      _ = (μ univ) ^ (1 / (p - 1)) * ENNReal.ofReal (r ^ (-((s - α * p) / (p - 1)) - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr0 _),
            div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hr0, mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hr0.le _) _),
            ← Real.rpow_mul hr0.le, ← Real.rpow_neg_one, ← Real.rpow_add hr0]
          congr 3; ring
  calc ∫⁻ r in Ioi R, wolffIntegrand μ α p s x r
      ≤ ∫⁻ r in Ioi R,
          (μ univ) ^ (1 / (p - 1)) * ENNReal.ofReal (r ^ (-((s - α * p) / (p - 1)) - 1)) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = (μ univ) ^ (1 / (p - 1)) *
          ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-((s - α * p) / (p - 1)) - 1)) :=
        lintegral_const_mul _ (by fun_prop)
    _ = (μ univ) ^ (1 / (p - 1)) *
          ENNReal.ofReal ((p - 1) / (s - α * p) * R ^ (-(s - α * p) / (p - 1))) := by
        rw [lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hR]; congr 2
        rw [show -((s - α * p) / (p - 1)) - 1 + 1 = -(s - α * p) / (p - 1) by ring]
        field_simp [hp1.ne', (sub_pos.mpr hαps).ne']

/-- **Global Hedberg–Wolff potential bound under local upper Ahlfors decay.** For $1 < p$,
$\alpha p < s$, $R > 0$, $M \ge 0$, and $\sigma > s - \alpha p$, if $\mu(B(x, r)) \le M r^\sigma$
for all $r \in (0, R]$, then $\mathcal{W}_{\alpha, p, s}^\mu(x)$ is bounded by the sum of the local
$(0, R]$ Ahlfors term and the $(R, \infty)$ total-mass tail term. -/
theorem wolffPotential_le_of_measure_ball_le {μ : Measure X} {α p s R M σ : ℝ} {x : X}
    (hp : 1 < p) (hαps : α * p < s) (hR : 0 < R) (hσ : s - α * p < σ) (hM : 0 ≤ M)
    (hμ : ∀ r ∈ Ioc 0 R, μ (ball x r) ≤ ENNReal.ofReal (M * r ^ σ)) :
    wolffPotential μ α p s x ≤
      ENNReal.ofReal (M ^ (1 / (p - 1)) * ((p - 1) / (σ - (s - α * p))) *
        R ^ ((σ - (s - α * p)) / (p - 1))) +
      (μ univ) ^ (1 / (p - 1)) *
        ENNReal.ofReal ((p - 1) / (s - α * p) * R ^ (-(s - α * p) / (p - 1))) := by
  rw [wolffPotential_eq_truncatedWolffPotential_add_tail μ α p s hR.le x]
  exact add_le_add (truncatedWolffPotential_le_of_measure_ball_le hp hR hσ hM hμ)
    (setLIntegral_Ioi_wolffIntegrand_le_univ μ hp hαps hR x)

/-- **Global finiteness of `wolffPotential`** under local upper Ahlfors decay
($\sigma > s - \alpha p$) and finite mass $\mu(X) < \infty$ when $1 < p$ and $\alpha p < s$. -/
theorem wolffPotential_lt_top_of_measure_ball_le {μ : Measure X} {α p s R M σ : ℝ} {x : X}
    (hp : 1 < p) (hαps : α * p < s) (hR : 0 < R) (hσ : s - α * p < σ) (hM : 0 ≤ M)
    (hμ : ∀ r ∈ Ioc 0 R, μ (ball x r) ≤ ENNReal.ofReal (M * r ^ σ)) (huniv : μ univ < ∞) :
    wolffPotential μ α p s x < ∞ := by
  have hβ : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (sub_pos.mpr hp).le
  refine (wolffPotential_le_of_measure_ball_le hp hαps hR hσ hM hμ).trans_lt ?_
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top⟩
  exact (ENNReal.rpow_ne_top_of_nonneg hβ huniv.ne).lt_top

end AhlforsBounds

/-! ### 7. Domain-Authentic Witnesses on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) -/

section EuclideanThreeWitnesses

private lemma measure_restrict_unitBall_euclideanThree_le (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (ball (0 : EuclideanSpace ℝ (Fin 3)) r) ≤
      ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * r ^ (3 : ℝ)) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  calc (volume.restrict (ball (0 : E3) 1)) (ball (0 : E3) r)
      ≤ (volume : Measure E3) (ball (0 : E3) r) := Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (r ^ finrank ℝ E3) * (volume : Measure E3) (ball (0 : E3) 1) :=
        Measure.addHaar_ball volume 0 hr.1.le
    _ = ENNReal.ofReal (volume.real (ball (0 : E3) 1) * r ^ (3 : ℝ)) := by
        have hd : finrank ℝ E3 = 3 := by simp [E3]
        rw [hd, ← ofReal_measureReal (measure_ball_lt_top (x := (0 : E3)) (r := 1)).ne,
          ← ENNReal.ofReal_mul (pow_nonneg hr.1.le 3), mul_comm, Real.rpow_ofNat]

private lemma measure_restrict_unitBall_euclideanThree_eq_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (ball (0 : EuclideanSpace ℝ (Fin 3)) r) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [Measure.restrict_apply measurableSet_ball,
    inter_eq_self_of_subset_right (ball_subset_ball hr)]

private lemma wolffPotential_restrict_unitBall_euclideanThree_pos_lt_top {α p : ℝ}
    (hα : 0 < α) (hp : 1 < p) (hαp : α * p < 3) :
    0 < wolffPotential (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) α p 3 0 ∧
      wolffPotential (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) α p 3 0 < ∞ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let μ : Measure E3 := volume.restrict (ball (0 : E3) 1)
  have hω_pos : 0 < (volume : Measure E3) (ball (0 : E3) 1) := measure_ball_pos volume 0 one_pos
  have hω_top : (volume : Measure E3) (ball (0 : E3) 1) < ∞ := measure_ball_lt_top
  refine ⟨?_, ?_⟩
  · have hdyad := dyadicWolffLowerConst_mul_le_wolffPotential μ hp hαp.le 0
    let f : ℤ → ℝ≥0∞ := fun k ↦
      (μ (ball 0 ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - 3))) ^ (1 / (p - 1))
    have hk0 : f 0 ≤ dyadicWolffPotential μ α p 3 0 := le_tsum f 0
    have hf0_pos : 0 < f 0 := by
      have hb : μ (ball 0 ((2 : ℝ) ^ (0 : ℤ))) = (volume : Measure E3) (ball (0 : E3) 1) :=
        measure_restrict_unitBall_euclideanThree_eq_of_one_le (by norm_num)
      dsimp only [f]
      rw [hb]
      exact ENNReal.rpow_pos (ENNReal.mul_pos hω_pos.ne' (by norm_num))
        (ENNReal.mul_ne_top hω_top.ne ENNReal.ofReal_ne_top)
    exact (ENNReal.mul_pos (dyadicWolffLowerConst_pos α p 3).ne'
      (hf0_pos.trans_le hk0).ne').trans_le hdyad
  · have huniv : μ univ < ∞ := by rw [Measure.restrict_apply_univ]; exact hω_top
    have hαp_pos : 0 < α * p := mul_pos hα (zero_lt_one.trans hp)
    exact wolffPotential_lt_top_of_measure_ball_le hp hαp one_pos (σ := 3)
      (by linarith) measureReal_nonneg measure_restrict_unitBall_euclideanThree_le huniv

/-- Active positive finite witness on $\mathbb{R}^3$ at $(\alpha, p, s) = (1, 2, 3)$: for Lebesgue
measure restricted to the unit ball $B(0, 1) \subseteq \mathbb{R}^3$, the continuous Hedberg–Wolff
potential at $0$ is strictly positive and finite. -/
theorem wolffPotential_restrict_unitBall_euclideanThree_two :
    0 < wolffPotential (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 2 3 0 ∧
      wolffPotential (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 2 3 0 < ∞ :=
  wolffPotential_restrict_unitBall_euclideanThree_pos_lt_top one_pos one_lt_two (by norm_num)

/-- Active positive finite witness on $\mathbb{R}^3$ at nonlinear exponent $p = 3$ in the
subcritical regime $(\alpha, p, s) = (1/2, 3, 3)$: the continuous Hedberg–Wolff potential of
$\mathrm{volume}|_{B(0, 1)}$ at $0$ is strictly positive and finite. -/
theorem wolffPotential_restrict_unitBall_euclideanThree_three :
    0 < wolffPotential (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) (1 / 2) 3 3 0 ∧
      wolffPotential (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) (1 / 2) 3 3 0 < ∞ :=
  wolffPotential_restrict_unitBall_euclideanThree_pos_lt_top (by norm_num) (by norm_num)
    (by norm_num)

/-- At the critical exponent $(\alpha, p, s) = (1, 3, 3)$ on $\mathbb{R}^3$, the $1$-truncated
Hedberg–Wolff potential of $\mathrm{volume}|_{B(0, 1)}$ at $0$ is strictly positive and finite. -/
theorem truncatedWolffPotential_restrict_unitBall_euclideanThree_three :
    0 < truncatedWolffPotential
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 3 3 1 0 ∧
      truncatedWolffPotential
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 3 3 1 0 < ∞ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let μ : Measure E3 := volume.restrict (ball (0 : E3) 1)
  refine ⟨?_, truncatedWolffPotential_lt_top_of_measure_ball_le (by norm_num) one_pos (σ := 3)
    (by norm_num) measureReal_nonneg measure_restrict_unitBall_euclideanThree_le⟩
  have hhalf_pos : 0 < μ (ball 0 (1 / 2 : ℝ)) := by
    rw [Measure.restrict_apply measurableSet_ball,
      inter_eq_self_of_subset_left (ball_subset_ball (by norm_num))]
    exact measure_ball_pos volume 0 (by norm_num)
  have hhalf_top : μ (ball 0 (1 / 2 : ℝ)) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (Measure.restrict_apply_le _ _)
  let c : ℝ≥0∞ := (μ (ball 0 (1 / 2 : ℝ))) ^ (1 / (2 : ℝ))
  have hc_pos : 0 < c := ENNReal.rpow_pos hhalf_pos hhalf_top
  have hlower : c * ∫⁻ _ in Ioc (1 / 2 : ℝ) 1, (1 : ℝ≥0∞) ≤
      truncatedWolffPotential μ 1 3 3 1 0 := by
    rw [← lintegral_const_mul _ measurable_const]
    refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioc_left (by norm_num)))
    have hr0 : (0 : ℝ) < r := by linarith [hr.1]
    rw [wolffIntegrand, show (1 : ℝ) * 3 - 3 = 0 by norm_num, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one, show (1 : ℝ) / ((3 : ℝ) - 1) = 1 / 2 by norm_num, mul_one, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos hr0]
    have hinv : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r⁻¹ :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_inv₀ hr0).mpr hr.2)
    calc c = c * 1 := (mul_one c).symm
      _ ≤ (μ (ball 0 r)) ^ (1 / (2 : ℝ)) * ENNReal.ofReal r⁻¹ :=
          mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono (ball_subset_ball hr.1.le))
            (by norm_num)) hinv
  have hmeas_pos : 0 < ∫⁻ _ in Ioc (1 / 2 : ℝ) 1, (1 : ℝ≥0∞) := by
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact (ENNReal.mul_pos hc_pos.ne' hmeas_pos.ne').trans_le hlower

/-- Sharpness of $\alpha p < s$ for global finiteness: at the critical exponent
$(\alpha, p, s) = (1, 3, 3)$ on $\mathbb{R}^3$, even the compactly supported smooth-density measure
$\mathrm{volume}|_{B(0, 1)}$ has infinite global Hedberg–Wolff potential at $0$ due to logarithmic
divergence of $\int_1^\infty r^{-1}\,dr$. -/
theorem wolffPotential_restrict_unitBall_euclideanThree_critical_eq_top :
    wolffPotential (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 3 3 0 = ∞ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let μ : Measure E3 := volume.restrict (ball (0 : E3) 1)
  let ω : ℝ≥0∞ := (volume : Measure E3) (ball (0 : E3) 1)
  have hω_pos : 0 < ω := measure_ball_pos volume 0 one_pos
  have hω_top : ω ≠ ∞ := measure_ball_lt_top.ne
  have hc_pos : ω ^ (1 / (2 : ℝ)) ≠ 0 := (ENNReal.rpow_pos hω_pos hω_top).ne'
  let g : ℤ → ℝ≥0∞ := fun k ↦
    (μ (ball 0 ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ ((1 : ℝ) * 3 - 3))) ^
      (1 / ((3 : ℝ) - 1)) * ENNReal.ofReal (Real.log 2)
  refine top_unique ?_
  calc (∞ : ℝ≥0∞)
      = ∑' k : ℕ, ω ^ (1 / (2 : ℝ)) * ENNReal.ofReal (Real.log 2) := by
          rw [ENNReal.tsum_const_eq_top_of_ne_zero
            (ENNReal.mul_pos hc_pos (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne').ne']
    _ = ∑' k : ℕ, g (Int.ofNat k) := tsum_congr fun k ↦ by
          have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (Int.ofNat k) := by
            change (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℤ); rw [zpow_natCast]; exact one_le_pow₀ one_le_two
          dsimp only [g]
          rw [measure_restrict_unitBall_euclideanThree_eq_of_one_le h1le]
          change ω ^ (1 / (2 : ℝ)) * ENNReal.ofReal (Real.log 2) =
            (ω * ENNReal.ofReal (((2 : ℝ) ^ (Int.ofNat k)) ^ ((1 : ℝ) * 3 - 3))) ^
              (1 / ((3 : ℝ) - 1)) * ENNReal.ofReal (Real.log 2)
          norm_num
    _ ≤ ∑' k : ℤ, g k := tsum_comp_le_tsum_of_injective Int.ofNat_injective g
    _ = dyadicWolffLowerConst 1 3 3 * dyadicWolffPotential μ 1 3 3 0 := by
          have hc : dyadicWolffLowerConst 1 3 3 = ENNReal.ofReal (Real.log 2) := by
            rw [dyadicWolffLowerConst]; congr 1
            rw [show -(((3 : ℝ) - 1 * 3) / (3 - 1)) = 0 by norm_num, Real.rpow_zero, mul_one]
          rw [hc, dyadicWolffPotential, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ ↦ mul_comm _ _
    _ ≤ wolffPotential μ 1 3 3 0 :=
          dyadicWolffLowerConst_mul_le_wolffPotential μ (by norm_num) (by norm_num) 0

/-- Singular Dirac contrast on $\mathbb{R}^3$: for every $p \in \mathbb{R}$,
$\mathcal{W}_{1, p, 3}^{\delta_0}(0) = \infty$. -/
theorem wolffPotential_dirac_euclideanThree_zero_eq_top (p : ℝ) :
    wolffPotential (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3 0 = ∞ :=
  wolffPotential_dirac_self 0 1 p 3

/-- Finite strictly positive Dirac evaluation away from the pole on $\mathbb{R}^3$: for $1 < p < 3$,
at the standard unit basis vector $e_0 = \mathrm{EuclideanSpace.single}\,0\,1 \ne 0$,
$0 < \mathcal{W}_{1, p, 3}^{\delta_0}(e_0) = \frac{p - 1}{3 - p} < \infty$. -/
theorem wolffPotential_dirac_euclideanThree_single_pos_lt_top {p : ℝ} (hp1 : 1 < p) (hp3 : p < 3) :
    wolffPotential (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3
        (EuclideanSpace.single 0 1) = ENNReal.ofReal ((p - 1) / (3 - p)) ∧
      0 < wolffPotential (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3
        (EuclideanSpace.single 0 1) ∧
      wolffPotential (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3
        (EuclideanSpace.single 0 1) < ∞ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hdist : dist e₀ 0 = 1 := by
    rw [dist_zero_right, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0]
  have hne : e₀ ≠ 0 := fun h ↦ zero_ne_one (by rw [h, dist_self] at hdist; exact hdist)
  have heval : wolffPotential (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3 e₀ =
      ENNReal.ofReal ((p - 1) / (3 - p)) := by
    rw [wolffPotential_dirac_of_ne hne hp1 (by linarith), hdist, Real.one_rpow, one_mul, mul_one]
  exact ⟨heval, heval ▸ ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hp3)),
    heval.trans_lt ENNReal.ofReal_lt_top⟩

end EuclideanThreeWitnesses

end TauCeti

end
