/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Panoc.Algorithm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Adaptive Lipschitz Constant Backtracking for PANOC

Formalization of adaptive Lipschitz constant backtracking for the Proximal Averaged Newton-type
method for Optimal Control (PANOC) on a general real Hilbert space `H` for minimizing `ℓ : H → ℝ`
with unknown `L_true`-Lipschitz gradient `g` over a nonempty closed convex subset `U ⊆ H`:

1. **Dyadic parameter scaling and perturbation Lipschitz initialization**:
   `PaperLib.Optimization.lipschitzScaleL`, `PaperLib.Optimization.lipschitzScaleGamma`,
   `PaperLib.Optimization.lipschitzScaleSigma`, product invariance
   (`lipschitzScaleGamma_mul_scaleL`), tolerance preservation (`lipschitzScaleSigma_lt`), the
   explicit doubling bound (`le_lipschitzScaleL_clog`), and the finite-difference initial Lipschitz
   estimate `PaperLib.Optimization.lipschitzInitEst` (`lipschitzInitEst_nonneg`,
   `lipschitzInitEst_le`, `lipschitzInitEst_pos`).
2. **Local quadratic descent check and stateful adaptive PANOC**:
   `PaperLib.Optimization.lipschitzBacktrackCond`, automatic satisfaction above `L_true`
   (`lipschitzBacktrackCond_of_le`), inner backtracking counter
   `PaperLib.Optimization.lipschitzInnerBacktrack`, stateful iterator
   `PaperLib.Optimization.adaptivePanocStateIter`, projections
   `PaperLib.Optimization.adaptivePanocIter`, `PaperLib.Optimization.adaptivePanocDoublings`,
   `PaperLib.Optimization.adaptivePanocDirIter`, and sequence predicate
   `PaperLib.Optimization.IsAdaptivePanocSeq`.
3. **Uniform doubling cap, stabilization, global convergence, and `ℓ_∞` stopping**: monotonicity of
   cumulative doublings (`monotone_doublings_of_isAdaptivePanocSeq`), sharp uniform global doubling
   cap (`adaptivePanoc_doublings_le`), finite stabilization
   (`exists_adaptivePanoc_eventually_const`), finite dyadic line-search termination
   (`exists_panocBacktrackExp_adaptivePanoc`), square-summable vanishing residuals, cluster-set
   equality (`clusterSet_adaptivePanoc_bar_eq_clusterSet`), unconditional `γ`-criticality for every
   `γ > 0` (`isGammaCritical_of_mem_clusterSet_adaptivePanoc`,
   `isGammaCritical_of_mem_clusterSet_adaptivePanoc_bar`), and finite `ℓ_∞` residual termination
   (`exists_piLpInfNorm_fixedPointResidual_le_adaptivePanoc`,
   `exists_stackedControlInfNorm_fixedPointResidual_le_adaptivePanoc`).

## Main definitions

- `PaperLib.Optimization.lipschitzScaleL`, `PaperLib.Optimization.lipschitzScaleGamma`,
  `PaperLib.Optimization.lipschitzScaleSigma`: dyadic parameter scaling after `k` doublings.
- `PaperLib.Optimization.lipschitzInitEst`: finite-difference initial Lipschitz constant estimate.
- `PaperLib.Optimization.lipschitzBacktrackCond`, `PaperLib.Optimization.lipschitzInnerBacktrack`:
  local quadratic descent check and minimal inner doubling counter.
- `PaperLib.Optimization.adaptivePanocStateIter`, `PaperLib.Optimization.adaptivePanocIter`,
  `PaperLib.Optimization.adaptivePanocDoublings`, `PaperLib.Optimization.adaptivePanocDirIter`,
  `PaperLib.Optimization.IsAdaptivePanocSeq`: stateful adaptive-Lipschitz PANOC iterator and
  sequence predicate.

## Main results

- `PaperLib.Optimization.lipschitzScaleGamma_mul_scaleL`,
  `PaperLib.Optimization.lipschitzScaleSigma_lt`,
  `PaperLib.Optimization.le_lipschitzScaleL_clog`,
  `PaperLib.Optimization.lipschitzInitEst_le`,
  `PaperLib.Optimization.lipschitzInitEst_pos`.
- `PaperLib.Optimization.lipschitzBacktrackCond_of_le`,
  `PaperLib.Optimization.lipschitzBacktrackCond_lipschitzInnerBacktrack`,
  `PaperLib.Optimization.isAdaptivePanocSeq_adaptivePanocStateIter`,
  `PaperLib.Optimization.monotone_doublings_of_isAdaptivePanocSeq`,
  `PaperLib.Optimization.adaptivePanoc_doublings_le_of_le`,
  `PaperLib.Optimization.adaptivePanoc_doublings_le`,
  `PaperLib.Optimization.lipschitzBacktrackCond_of_isAdaptivePanocSeq`,
  `PaperLib.Optimization.exists_adaptivePanoc_eventually_const`,
  `PaperLib.Optimization.exists_panocBacktrackExp_adaptivePanoc`.
- `PaperLib.Optimization.summable_norm_residual_sq_adaptivePanoc_of_bddBelow`,
  `PaperLib.Optimization.summable_norm_residual_sq_adaptivePanoc_of_clusterSet_nonempty`,
  `PaperLib.Optimization.summable_norm_residual_sq_adaptivePanoc_of_bar_clusterSet_nonempty`,
  `PaperLib.Optimization.tendsto_norm_residual_zero_adaptivePanoc_of_bddBelow`,
  `PaperLib.Optimization.tendsto_norm_residual_zero_adaptivePanoc_of_clusterSet_nonempty`,
  `PaperLib.Optimization.tendsto_norm_residual_zero_adaptivePanoc_of_bar_clusterSet_nonempty`,
  `PaperLib.Optimization.clusterSet_adaptivePanoc_bar_eq_clusterSet`,
  `PaperLib.Optimization.isGammaCritical_of_mem_clusterSet_adaptivePanoc`,
  `PaperLib.Optimization.isGammaCritical_of_mem_clusterSet_adaptivePanoc_bar`,
  `PaperLib.Optimization.exists_piLpInfNorm_fixedPointResidual_le_adaptivePanoc`,
  `PaperLib.Optimization.exists_stackedControlInfNorm_fixedPointResidual_le_adaptivePanoc`.

## References

- Lorenzo Stella, Andreas Themelis, Pantelis Sopasakis, and Panagiotis Patrinos, *A simple and
  efficient algorithm for nonlinear model predictive control*, 2017 IEEE 56th Annual Conference
  on Decision and Control (CDC), 2017, doi:10.1109/cdc.2017.8263933.
- Andreas Themelis, Lorenzo Stella, and Panagiotis Patrinos, *Forward-backward envelope for the
  sum of two nonconvex functions: Further properties and nonmonotone linesearch algorithms*,
  SIAM J. Optim. 28 (2018), no. 3, 2274–2303, doi:10.1137/16m1080240.
- Amir Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017,
  doi:10.1137/1.9781611974997.
- Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*, 2nd ed., Springer Series in
  Operations Research and Financial Engineering, Springer, 2006, doi:10.1007/978-0-387-40065-5.
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017,
  doi:10.1007/978-3-319-48311-5.
* Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, et al.,
  *Embedded nonlinear model predictive control for obstacle avoidance using PANOC*,
  arXiv:1904.10546 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Topology RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Dyadic Parameter Scaling -/

section LipschitzScaling

/-- Dyadic Lipschitz estimate after `k` doublings: `2 ^ k * L₀`. -/
def lipschitzScaleL (L₀ : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ k * L₀

/-- Definitional unfolding of `PaperLib.Optimization.lipschitzScaleL`. -/
theorem lipschitzScaleL_def (L₀ : ℝ) (k : ℕ) : lipschitzScaleL L₀ k = (2 : ℝ) ^ k * L₀ := by rfl

/-- Zero-doubling evaluation of `PaperLib.Optimization.lipschitzScaleL`. -/
@[simp, grind =]
theorem lipschitzScaleL_zero (L₀ : ℝ) : lipschitzScaleL L₀ 0 = L₀ := by simp [lipschitzScaleL_def]

/-- Successor doubling step for `PaperLib.Optimization.lipschitzScaleL`. -/
theorem lipschitzScaleL_succ (L₀ : ℝ) (k : ℕ) :
    lipschitzScaleL L₀ (k + 1) = 2 * lipschitzScaleL L₀ k := by
  rw [lipschitzScaleL_def, lipschitzScaleL_def, pow_succ]; ring

/-- Positivity of `PaperLib.Optimization.lipschitzScaleL` when `0 < L₀`. -/
theorem lipschitzScaleL_pos {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) : 0 < lipschitzScaleL L₀ k := by
  rw [lipschitzScaleL_def]; positivity

/-- Dyadic step-size estimate after `k` halvings: `γ₀ / 2 ^ k`. -/
noncomputable def lipschitzScaleGamma (γ₀ : ℝ) (k : ℕ) : ℝ := γ₀ / (2 : ℝ) ^ k

/-- Definitional unfolding of `PaperLib.Optimization.lipschitzScaleGamma`. -/
theorem lipschitzScaleGamma_def (γ₀ : ℝ) (k : ℕ) :
    lipschitzScaleGamma γ₀ k = γ₀ / (2 : ℝ) ^ k := by rfl

/-- Zero-halving evaluation of `PaperLib.Optimization.lipschitzScaleGamma`. -/
@[simp, grind =]
theorem lipschitzScaleGamma_zero (γ₀ : ℝ) : lipschitzScaleGamma γ₀ 0 = γ₀ := by
  simp [lipschitzScaleGamma_def]

/-- Successor halving step for `PaperLib.Optimization.lipschitzScaleGamma`. -/
theorem lipschitzScaleGamma_succ (γ₀ : ℝ) (k : ℕ) :
    lipschitzScaleGamma γ₀ (k + 1) = lipschitzScaleGamma γ₀ k / 2 := by
  rw [lipschitzScaleGamma_def, lipschitzScaleGamma_def, pow_succ, div_div]

/-- Positivity of `PaperLib.Optimization.lipschitzScaleGamma` when `0 < γ₀`. -/
theorem lipschitzScaleGamma_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (k : ℕ) :
    0 < lipschitzScaleGamma γ₀ k := by
  rw [lipschitzScaleGamma_def]; positivity

/-- Dyadic line-search tolerance after `k` halvings: `σ₀ / 2 ^ k`. -/
noncomputable def lipschitzScaleSigma (σ₀ : ℝ) (k : ℕ) : ℝ := σ₀ / (2 : ℝ) ^ k

/-- Definitional unfolding of `PaperLib.Optimization.lipschitzScaleSigma`. -/
theorem lipschitzScaleSigma_def (σ₀ : ℝ) (k : ℕ) :
    lipschitzScaleSigma σ₀ k = σ₀ / (2 : ℝ) ^ k := by rfl

/-- Zero-halving evaluation of `PaperLib.Optimization.lipschitzScaleSigma`. -/
@[simp, grind =]
theorem lipschitzScaleSigma_zero (σ₀ : ℝ) : lipschitzScaleSigma σ₀ 0 = σ₀ := by
  simp [lipschitzScaleSigma_def]

/-- Successor halving step for `PaperLib.Optimization.lipschitzScaleSigma`. -/
theorem lipschitzScaleSigma_succ (σ₀ : ℝ) (k : ℕ) :
    lipschitzScaleSigma σ₀ (k + 1) = lipschitzScaleSigma σ₀ k / 2 := by
  rw [lipschitzScaleSigma_def, lipschitzScaleSigma_def, pow_succ, div_div]

/-- Positivity of `PaperLib.Optimization.lipschitzScaleSigma` when `0 < σ₀`. -/
theorem lipschitzScaleSigma_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (k : ℕ) :
    0 < lipschitzScaleSigma σ₀ k := by
  rw [lipschitzScaleSigma_def]; positivity

/-- Product invariance of adaptive Lipschitz backtracking: `(γ₀ / 2 ^ k) * (2 ^ k * L₀) = γ₀ * L₀`.
-/
theorem lipschitzScaleGamma_mul_scaleL (L₀ γ₀ : ℝ) (k : ℕ) :
    lipschitzScaleGamma γ₀ k * lipschitzScaleL L₀ k = γ₀ * L₀ := by
  rw [lipschitzScaleGamma_def, lipschitzScaleL_def]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2]

/-- Preservation of the strict PANOC line-search tolerance inequality under `k` dyadic updates. -/
theorem lipschitzScaleSigma_lt {L₀ γ₀ σ₀ : ℝ} (hσ₀ : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) (k : ℕ) :
    lipschitzScaleSigma σ₀ k <
      lipschitzScaleGamma γ₀ k * (1 - lipschitzScaleGamma γ₀ k * lipschitzScaleL L₀ k) / 2 := by
  rw [lipschitzScaleGamma_mul_scaleL, lipschitzScaleSigma_def, lipschitzScaleGamma_def]
  have hrew : γ₀ / (2 : ℝ) ^ k * (1 - γ₀ * L₀) / 2 = (γ₀ * (1 - γ₀ * L₀) / 2) / (2 : ℝ) ^ k := by
    ring
  rw [hrew]; exact div_lt_div_of_pos_right hσ₀ (by positivity)

/-- Explicit dyadic doubling bound: `LTrue ≤ lipschitzScaleL L₀ (Nat.clog 2 ⌈LTrue / L₀⌉₊)`. -/
theorem le_lipschitzScaleL_clog (LTrue : ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    LTrue ≤ lipschitzScaleL L₀ (Nat.clog 2 ⌈LTrue / L₀⌉₊) := by
  rw [lipschitzScaleL_def]
  have h1 : LTrue / L₀ ≤ (⌈LTrue / L₀⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈LTrue / L₀⌉₊ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈LTrue / L₀⌉₊ := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) ⌈LTrue / L₀⌉₊
  exact (div_le_iff₀ hL₀).1 (h1.trans h2)

/-- Finite-difference perturbation estimate for the initial gradient Lipschitz constant:
`L_0 = ‖g (u₀ + δu) - g u₀‖ / ‖δu‖`. -/
noncomputable def lipschitzInitEst {H : Type*} [SeminormedAddCommGroup H]
    (g : H → H) (u₀ δu : H) : ℝ :=
  ‖g (u₀ + δu) - g u₀‖ / ‖δu‖

/-- Definitional unfolding of `PaperLib.Optimization.lipschitzInitEst`. -/
theorem lipschitzInitEst_def {H : Type*} [SeminormedAddCommGroup H]
    (g : H → H) (u₀ δu : H) :
    lipschitzInitEst g u₀ δu = ‖g (u₀ + δu) - g u₀‖ / ‖δu‖ := by rfl

/-- Nonnegativity of `PaperLib.Optimization.lipschitzInitEst`. -/
theorem lipschitzInitEst_nonneg {H : Type*} [SeminormedAddCommGroup H]
    (g : H → H) (u₀ δu : H) : 0 ≤ lipschitzInitEst g u₀ δu := by
  rw [lipschitzInitEst_def]
  positivity

/-- Under `TauCeti.HasLipschitzGrad LTrue ℓ g`, every nonzero perturbation `δu ≠ 0` yields an
initial Lipschitz estimate bounded above by the true constant: `lipschitzInitEst g u₀ δu ≤ LTrue`.
-/
theorem lipschitzInitEst_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H} (hL : TauCeti.HasLipschitzGrad LTrue ℓ g)
    (u₀ : H) {δu : H} (hδu : δu ≠ 0) :
    lipschitzInitEst g u₀ δu ≤ LTrue := by
  rw [lipschitzInitEst_def, div_le_iff₀ (norm_pos_iff.2 hδu)]
  simpa only [add_sub_cancel_left] using hL.lipschitz (u₀ + δu) u₀

/-- Strict positivity of `PaperLib.Optimization.lipschitzInitEst` when `δu ≠ 0` and
`g (u₀ + δu) ≠ g u₀`. -/
theorem lipschitzInitEst_pos {H : Type*} [NormedAddCommGroup H]
    {g : H → H} {u₀ δu : H} (hδu : δu ≠ 0) (hg : g (u₀ + δu) ≠ g u₀) :
    0 < lipschitzInitEst g u₀ δu := by
  rw [lipschitzInitEst_def]
  exact div_pos (norm_pos_iff.2 (sub_ne_zero.2 hg)) (norm_pos_iff.2 hδu)

end LipschitzScaling

/-! ### Adaptive Lipschitz Backtracking and Global Convergence -/

section AdaptiveLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Local quadratic descent acceptance condition checked by adaptive Lipschitz backtracking:
`ℓ (T_γ(u)) ≤ ℓ u - γ * ⟪g u, R_γ(u)⟫ + (L / 2) * ‖γ • R_γ(u)‖ ^ 2`. -/
def lipschitzBacktrackCond (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L γ : ℝ) (u : H) : Prop :=
  ℓ (projGradStep g U hne hclosed hconv γ u) ≤
    ℓ u - γ * ⟪g u, fixedPointResidual g U hne hclosed hconv γ u⟫ +
      (L / 2) * ‖γ • fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.lipschitzBacktrackCond`. -/
lemma lipschitzBacktrackCond_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L γ : ℝ) (u : H) :
    lipschitzBacktrackCond ℓ g U hne hclosed hconv L γ u =
      (ℓ (projGradStep g U hne hclosed hconv γ u) ≤
        ℓ u - γ * ⟪g u, fixedPointResidual g U hne hclosed hconv γ u⟫ +
          (L / 2) * ‖γ • fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2) := by rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.lipschitzBacktrackCond`. -/
@[simp, grind =]
lemma lipschitzBacktrackCond_iff {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {L γ : ℝ} {u : H} :
    lipschitzBacktrackCond ℓ g U hne hclosed hconv L γ u ↔
      ℓ (projGradStep g U hne hclosed hconv γ u) ≤
        ℓ u - γ * ⟪g u, fixedPointResidual g U hne hclosed hconv γ u⟫ +
          (L / 2) * ‖γ • fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
  Iff.rfl

/-- Once `LTrue ≤ L`, `lipschitzBacktrackCond` holds automatically for all `u : H` and `0 < γ`. -/
theorem lipschitzBacktrackCond_of_le {LTrue L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) (hle : LTrue ≤ L) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    lipschitzBacktrackCond ℓ g U hne hclosed hconv L γ u := by
  rw [lipschitzBacktrackCond_iff]
  set p := projGradStep g U hne hclosed hconv γ u
  set r := fixedPointResidual g U hne hclosed hconv γ u
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq u p
  have hpu : p - u = -(γ • r) := by
    have hp := projGradStep_eq_sub_smul_fixedPointResidual g hne hclosed hconv hγ.ne' u
    change p = u - γ • r at hp; rw [hp]; abel
  rw [hpu, inner_neg_right, real_inner_smul_right, norm_neg] at hdesc
  nlinarith [sq_nonneg ‖γ • r‖]

/-- Inner adaptive Lipschitz backtracking while-loop counter: least `k ≥ kPrev` at which
`(2 ^ k * L₀, γ₀ / 2 ^ k)` satisfies `lipschitzBacktrackCond` at `u` (or `kPrev` if none exists).
-/
noncomputable def lipschitzInnerBacktrack (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ : ℝ) (kPrev : ℕ) (u : H) : ℕ :=
  kPrev + sInf {m : ℕ | lipschitzBacktrackCond ℓ g U hne hclosed hconv
    (lipschitzScaleL L₀ (kPrev + m)) (lipschitzScaleGamma γ₀ (kPrev + m)) u}

/-- Definitional unfolding of `PaperLib.Optimization.lipschitzInnerBacktrack`. -/
theorem lipschitzInnerBacktrack_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ : ℝ) (kPrev : ℕ) (u : H) :
    lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ kPrev u =
      kPrev + sInf {m : ℕ | lipschitzBacktrackCond ℓ g U hne hclosed hconv
        (lipschitzScaleL L₀ (kPrev + m)) (lipschitzScaleGamma γ₀ (kPrev + m)) u} := by rfl

/-- The inner Lipschitz backtracking count never decreases below `kPrev`. -/
theorem le_lipschitzInnerBacktrack (ℓ : H → ℝ) (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ : ℝ) (kPrev : ℕ) (u : H) :
    kPrev ≤ lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ kPrev u := Nat.le_add_right _ _

/-- `lipschitzInnerBacktrack` satisfies `lipschitzBacktrackCond` whenever an admissible `k ≥ kPrev`
exists. -/
theorem lipschitzBacktrackCond_lipschitzInnerBacktrack {ℓ : H → ℝ} {g : H → H} {U : Set H}
    {hne : U.Nonempty} {hclosed : IsClosed U} {hconv : Convex ℝ U} {L₀ γ₀ : ℝ} {kPrev : ℕ}
    {u : H}
    (hex : ∃ k : ℕ, kPrev ≤ k ∧ lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ k) (lipschitzScaleGamma γ₀ k) u) :
    lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ (lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ kPrev u))
      (lipschitzScaleGamma γ₀ (lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ kPrev u))
      u := by
  obtain ⟨k, hk, hcond⟩ := hex
  exact Nat.sInf_mem (s := {m : ℕ | lipschitzBacktrackCond ℓ g U hne hclosed hconv
    (lipschitzScaleL L₀ (kPrev + m)) (lipschitzScaleGamma γ₀ (kPrev + m)) u})
    ⟨k - kPrev, by change lipschitzBacktrackCond _ _ _ _ _ _ _ _ _; rwa [Nat.add_sub_of_le hk]⟩

/-- Any `k ≥ kPrev` satisfying `lipschitzBacktrackCond` upper-bounds `lipschitzInnerBacktrack`. -/
theorem lipschitzInnerBacktrack_le_of_cond {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {L₀ γ₀ : ℝ} {kPrev k : ℕ} {u : H}
    (hk : kPrev ≤ k)
    (hcond : lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ k) (lipschitzScaleGamma γ₀ k) u) :
    lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ kPrev u ≤ k := by
  rw [lipschitzInnerBacktrack_def]
  have hmem : k - kPrev ∈ {m : ℕ | lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ (kPrev + m)) (lipschitzScaleGamma γ₀ (kPrev + m)) u} := by
    change lipschitzBacktrackCond _ _ _ _ _ _ _ _ _; rwa [Nat.add_sub_of_le hk]
  have hle : sInf {m : ℕ | lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ (kPrev + m)) (lipschitzScaleGamma γ₀ (kPrev + m)) u} ≤ k - kPrev :=
    Nat.sInf_le hmem
  omega

/-- If `kPrev` already satisfies `lipschitzBacktrackCond`, no doubling occurs. -/
theorem lipschitzInnerBacktrack_eq_of_cond {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {L₀ γ₀ : ℝ} {kPrev : ℕ} {u : H}
    (hcond : lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ kPrev) (lipschitzScaleGamma γ₀ kPrev) u) :
    lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ kPrev u = kPrev :=
  le_antisymm (lipschitzInnerBacktrack_le_of_cond le_rfl hcond)
    (le_lipschitzInnerBacktrack ℓ g hne hclosed hconv L₀ γ₀ kPrev u)

/-- Minimality of `lipschitzInnerBacktrack`. -/
theorem lt_lipschitzInnerBacktrack_not_cond {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {L₀ γ₀ : ℝ} {kPrev k : ℕ} {u : H}
    (hle : kPrev ≤ k) (hlt : k < lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ kPrev u) :
    ¬ lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ k) (lipschitzScaleGamma γ₀ k) u := fun hcond ↦
  absurd (lipschitzInnerBacktrack_le_of_cond hle hcond) (not_le.2 hlt)

/-- Generic stateful adaptive-Lipschitz PANOC iterator tracking `(u_ν, k_ν, s_ν) : H × ℕ × S`. -/
noncomputable def adaptivePanocStateIter {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    ℕ → H × ℕ × S
  | 0 => (u₀, lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ 0 u₀, s₀)
  | ν + 1 =>
    let cur := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν
    let γν := lipschitzScaleGamma γ₀ cur.2.1
    let σν := lipschitzScaleSigma σ₀ cur.2.1
    let rOld := fixedPointResidual g U hne hclosed hconv γν cur.1
    let uNew := panocStep ℓ g U hne hclosed hconv γν σν cur.1 (dir cur.2.2 cur.1 rOld)
    let kNew := lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ cur.2.1 uNew
    let rNew := fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ kNew) uNew
    (uNew, kNew, nextState cur.2.2 cur.1 rOld uNew rNew)

/-- Initial state of `PaperLib.Optimization.adaptivePanocStateIter`. -/
@[simp, grind =]
theorem adaptivePanocStateIter_zero {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ 0 =
      (u₀, lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ 0 u₀, s₀) := by rfl

/-- Successor step of `PaperLib.Optimization.adaptivePanocStateIter`. -/
theorem adaptivePanocStateIter_succ {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ (ν + 1) =
      let cur := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν
      let γν := lipschitzScaleGamma γ₀ cur.2.1
      let σν := lipschitzScaleSigma σ₀ cur.2.1
      let rOld := fixedPointResidual g U hne hclosed hconv γν cur.1
      let uNew := panocStep ℓ g U hne hclosed hconv γν σν cur.1 (dir cur.2.2 cur.1 rOld)
      let kNew := lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ cur.2.1 uNew
      let rNew := fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ kNew) uNew
      (uNew, kNew, nextState cur.2.2 cur.1 rOld uNew rNew) := by rfl

/-- Iterate sequence `u_ν` extracted from `PaperLib.Optimization.adaptivePanocStateIter`. -/
noncomputable def adaptivePanocIter {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) : H :=
  (adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν).1

/-- Definitional unfolding of `PaperLib.Optimization.adaptivePanocIter`. -/
theorem adaptivePanocIter_def {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν =
      (adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν).1 := by rfl

/-- Initial iterate of `PaperLib.Optimization.adaptivePanocIter`. -/
@[simp, grind =]
theorem adaptivePanocIter_zero {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ 0 = u₀ := by rfl

/-- Cumulative doubling count `k_ν` extracted from
`PaperLib.Optimization.adaptivePanocStateIter`. -/
noncomputable def adaptivePanocDoublings {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) : ℕ :=
  (adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν).2.1

/-- Definitional unfolding of `PaperLib.Optimization.adaptivePanocDoublings`. -/
theorem adaptivePanocDoublings_def {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν =
      (adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν).2.1 := by rfl

/-- Initial doubling count of `PaperLib.Optimization.adaptivePanocDoublings`. -/
@[simp, grind =]
theorem adaptivePanocDoublings_zero {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ 0 =
      lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ 0 u₀ := by rfl

/-- Fast search direction sequence `d_ν` extracted from
`PaperLib.Optimization.adaptivePanocStateIter`. -/
noncomputable def adaptivePanocDirIter {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) : H :=
  let cur := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν
  dir cur.2.2 cur.1
    (fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ cur.2.1) cur.1)

/-- Definitional unfolding of `PaperLib.Optimization.adaptivePanocDirIter`. -/
theorem adaptivePanocDirIter_def {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    adaptivePanocDirIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν =
      let cur := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν
      dir cur.2.2 cur.1
        (fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ cur.2.1) cur.1) := by rfl

/-- Successor step of `PaperLib.Optimization.adaptivePanocIter`. -/
theorem adaptivePanocIter_succ {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ (ν + 1) =
      panocStep ℓ g U hne hclosed hconv
        (lipschitzScaleGamma γ₀
          (adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν))
        (lipschitzScaleSigma σ₀
          (adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν))
        (adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν)
        (adaptivePanocDirIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν) := by rfl

/-- Successor step of `PaperLib.Optimization.adaptivePanocDoublings`. -/
theorem adaptivePanocDoublings_succ {S : Type*} (ℓ : H → ℝ) (g : H → H) (U : Set H)
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (dir : S → H → H → H) (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) (ν : ℕ) :
    adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ (ν + 1) =
      lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀
        (adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν)
        (adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ (ν + 1)) := by rfl

/-- Predicate characterizing an adaptive-Lipschitz PANOC sequence `(u, d, k)`. -/
def IsAdaptivePanocSeq (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (u d : ℕ → H) (k : ℕ → ℕ) : Prop :=
  k 0 = lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ 0 (u 0) ∧
    (∀ ν : ℕ, k (ν + 1) =
      lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ (k ν) (u (ν + 1))) ∧
    (∀ ν : ℕ, u (ν + 1) = panocStep ℓ g U hne hclosed hconv
      (lipschitzScaleGamma γ₀ (k ν)) (lipschitzScaleSigma σ₀ (k ν)) (u ν) (d ν)) ∧
    (∀ ν : ℕ, fixedPointResidual g U hne hclosed hconv
      (lipschitzScaleGamma γ₀ (k ν)) (u ν) = 0 → d ν = 0)

/-- Definitional equality for `PaperLib.Optimization.IsAdaptivePanocSeq`. -/
lemma isAdaptivePanocSeq_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ) (u d : ℕ → H) (k : ℕ → ℕ) :
    IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k =
      (k 0 = lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ 0 (u 0) ∧
        (∀ ν : ℕ, k (ν + 1) =
          lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ (k ν) (u (ν + 1))) ∧
        (∀ ν : ℕ, u (ν + 1) = panocStep ℓ g U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (k ν)) (lipschitzScaleSigma σ₀ (k ν)) (u ν) (d ν)) ∧
        (∀ ν : ℕ, fixedPointResidual g U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (k ν)) (u ν) = 0 → d ν = 0)) := by rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsAdaptivePanocSeq`. -/
@[grind =]
lemma isAdaptivePanocSeq_iff {ℓ : H → ℝ} {g : H → H} {U : Set H} {hne : U.Nonempty}
    {hclosed : IsClosed U} {hconv : Convex ℝ U} {L₀ γ₀ σ₀ : ℝ} {u d : ℕ → H} {k : ℕ → ℕ} :
    IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k ↔
      k 0 = lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ 0 (u 0) ∧
        (∀ ν : ℕ, k (ν + 1) =
          lipschitzInnerBacktrack ℓ g U hne hclosed hconv L₀ γ₀ (k ν) (u (ν + 1))) ∧
        (∀ ν : ℕ, u (ν + 1) = panocStep ℓ g U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (k ν)) (lipschitzScaleSigma σ₀ (k ν)) (u ν) (d ν)) ∧
        (∀ ν : ℕ, fixedPointResidual g U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (k ν)) (u ν) = 0 → d ν = 0) :=
  Iff.rfl

/-- Every stateful adaptive-Lipschitz PANOC run whose direction map vanishes at zero residual
satisfies `IsAdaptivePanocSeq`. -/
theorem isAdaptivePanocSeq_adaptivePanocStateIter {S : Type*} (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    {dir : S → H → H → H} (hdir0 : ∀ s u, dir s u 0 = 0)
    (nextState : S → H → H → H → H → S) (u₀ : H) (s₀ : S) :
    IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀)
      (adaptivePanocDirIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀)
      (adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀) := by
  refine ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun ν hr ↦ ?_⟩
  rw [adaptivePanocDirIter_def]
  change dir _ _ (fixedPointResidual g U hne hclosed hconv
    (lipschitzScaleGamma γ₀
      (adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν))
    (adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀ dir nextState u₀ s₀ ν)) = 0
  rw [hr, hdir0]

/-- The cumulative doubling count `k` along any adaptive-Lipschitz PANOC sequence is monotone. -/
theorem monotone_doublings_of_isAdaptivePanocSeq {ℓ : H → ℝ} {g : H → H} {U : Set H}
    {hne : U.Nonempty} {hclosed : IsClosed U} {hconv : Convex ℝ U} {L₀ γ₀ σ₀ : ℝ}
    {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) : Monotone k :=
  monotone_nat_of_le_succ fun ν ↦ by
    rw [hseq.2.1 ν]; exact le_lipschitzInnerBacktrack ℓ g hne hclosed hconv L₀ γ₀ (k ν) (u (ν + 1))

/-- Uniform global doubling cap for any `K : ℕ` with `LTrue ≤ 2 ^ K * L₀`. -/
theorem adaptivePanoc_doublings_le_of_le {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hγ₀ : 0 < γ₀) {K : ℕ}
    (hK : LTrue ≤ lipschitzScaleL L₀ K) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) (ν : ℕ) : k ν ≤ K := by
  have hcondK : ∀ x : H, lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ K) (lipschitzScaleGamma γ₀ K) x :=
    fun x ↦ lipschitzBacktrackCond_of_le hL hK hne hclosed hconv (lipschitzScaleGamma_pos hγ₀ K) x
  induction ν with
  | zero => rw [hseq.1]; exact lipschitzInnerBacktrack_le_of_cond (Nat.zero_le K) (hcondK (u 0))
  | succ ν ih => rw [hseq.2.1 ν]; exact lipschitzInnerBacktrack_le_of_cond ih (hcondK (u (ν + 1)))

/-- Explicit sharp uniform global doubling cap `k ν ≤ Nat.clog 2 ⌈LTrue / L₀⌉₊`. -/
theorem adaptivePanoc_doublings_le {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) {u d : ℕ → H}
    {k : ℕ → ℕ} (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) (ν : ℕ) :
    k ν ≤ Nat.clog 2 ⌈LTrue / L₀⌉₊ :=
  adaptivePanoc_doublings_le_of_le hL hne hclosed hconv hγ₀ (le_lipschitzScaleL_clog LTrue hL₀)
    hseq ν

/-- At every iteration `ν`, `(L_ν, γ_ν)` satisfies `lipschitzBacktrackCond` at `u ν`. -/
theorem lipschitzBacktrackCond_of_isAdaptivePanocSeq {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) {u d : ℕ → H}
    {k : ℕ → ℕ} (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) (ν : ℕ) :
    lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ (k ν)) (lipschitzScaleGamma γ₀ (k ν)) (u ν) := by
  let K : ℕ := Nat.clog 2 ⌈LTrue / L₀⌉₊
  have hcondK : ∀ x : H, lipschitzBacktrackCond ℓ g U hne hclosed hconv
      (lipschitzScaleL L₀ K) (lipschitzScaleGamma γ₀ K) x :=
    fun x ↦ lipschitzBacktrackCond_of_le hL (le_lipschitzScaleL_clog LTrue hL₀) hne hclosed hconv
      (lipschitzScaleGamma_pos hγ₀ K) x
  cases ν with
  | zero =>
    rw [hseq.1]
    exact lipschitzBacktrackCond_lipschitzInnerBacktrack ⟨K, Nat.zero_le K, hcondK (u 0)⟩
  | succ ν =>
    rw [hseq.2.1 ν]
    exact lipschitzBacktrackCond_lipschitzInnerBacktrack
      ⟨K, adaptivePanoc_doublings_le hL hne hclosed hconv hL₀ hγ₀ hseq ν, hcondK (u (ν + 1))⟩

/-- Stabilization of adaptive Lipschitz backtracking: `∃ ν₀, ∀ ν ≥ ν₀, k ν = k ν₀`. -/
theorem exists_adaptivePanoc_eventually_const {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) {u d : ℕ → H}
    {k : ℕ → ℕ} (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) :
    ∃ ν₀ : ℕ, ∀ ν ≥ ν₀, k ν = k ν₀ := by
  have hmono := monotone_doublings_of_isAdaptivePanocSeq hseq
  let S : Set ℕ := {m : ℕ | ∀ ν : ℕ, k ν ≤ m}
  have hSne : S.Nonempty :=
    ⟨Nat.clog 2 ⌈LTrue / L₀⌉₊, adaptivePanoc_doublings_le hL hne hclosed hconv hL₀ hγ₀ hseq⟩
  set m := sInf S
  have hm_mem : ∀ ν : ℕ, k ν ≤ m := Nat.sInf_mem hSne
  have hex : ∃ ν₀ : ℕ, k ν₀ = m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · exact ⟨0, by have h0 := hm_mem 0; omega⟩
    · have hnot : ¬ ∀ ν : ℕ, k ν ≤ m - 1 :=
        Nat.notMem_of_lt_sInf (Nat.sub_lt hm_pos zero_lt_one)
      push Not at hnot
      obtain ⟨ν₀, hν₀⟩ := hnot
      exact ⟨ν₀, le_antisymm (hm_mem ν₀) (by omega)⟩
  obtain ⟨ν₀, hν₀⟩ := hex
  refine ⟨ν₀, fun ν hν ↦ le_antisymm ?_ (hmono hν)⟩
  rw [hν₀]; exact hm_mem ν

/-- Finite termination of the PANOC dyadic line search at every iteration `ν` of adaptive
Lipschitz backtracking. -/
theorem exists_panocBacktrackExp_adaptivePanoc {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) (ν : ℕ) :
    ∃ i : ℕ, PanocSufficientDecrease ℓ g U hne hclosed hconv
      (lipschitzScaleGamma γ₀ (k ν)) (lipschitzScaleSigma σ₀ (k ν)) (u ν) (d ν) ((2 : ℝ)⁻¹ ^ i) :=
  exists_panocBacktrackExp_of_local_descent hL.continuous hL.continuous_grad hne hclosed hconv
    (lipschitzScaleGamma_pos hγ₀ (k ν)) (lipschitzScaleSigma_lt hσ₀_lt (k ν))
    (lipschitzBacktrackCond_of_isAdaptivePanocSeq hL hne hclosed hconv hL₀ hγ₀ hseq ν)
    (hseq.2.2.2 ν)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma clusterSet_shift {x : ℕ → H} (ν₀ : ℕ) :
    clusterSet (fun m : ℕ ↦ x (m + ν₀)) = clusterSet x := by
  ext z
  simp only [mem_clusterSet_iff]
  change ClusterPt z (map (x ∘ (· + ν₀)) atTop) ↔ ClusterPt z (map x atTop)
  rw [← Filter.map_map, Filter.map_add_atTop_eq_nat ν₀]

private lemma adaptivePanoc_tail_descent {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) {ν₀ : ℕ}
    (hconst : ∀ ν ≥ ν₀, k ν = k ν₀) :
    (∀ m : ℕ, constrainedFBE ℓ g U (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + 1 + ν₀)) ≤
        constrainedFBE ℓ g U (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀)) -
          lipschitzScaleSigma σ₀ (k ν₀) * ‖fixedPointResidual g U hne hclosed hconv
            (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀))‖ ^ 2) ∧
      (∀ m : ℕ, ℓ (projGradStep g U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀))) ≤
        constrainedFBE ℓ g U (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀))) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · have hk := hconst (m + ν₀) (Nat.le_add_left ν₀ m)
    have hstep := constrainedFBE_panocStep_le_of_local_descent hL.continuous hL.continuous_grad hne
      hclosed hconv (lipschitzScaleGamma_pos hγ₀ (k (m + ν₀)))
      (lipschitzScaleSigma_lt hσ₀_lt (k (m + ν₀)))
      (lipschitzBacktrackCond_of_isAdaptivePanocSeq hL hne hclosed hconv hL₀ hγ₀ hseq (m + ν₀))
      (hseq.2.2.2 (m + ν₀))
    have hsucc : u (m + 1 + ν₀) = panocStep ℓ g U hne hclosed hconv
        (lipschitzScaleGamma γ₀ (k (m + ν₀))) (lipschitzScaleSigma σ₀ (k (m + ν₀)))
        (u (m + ν₀)) (d (m + ν₀)) := by
      rw [show m + 1 + ν₀ = (m + ν₀) + 1 by omega, hseq.2.2.1 (m + ν₀)]
    rw [hsucc, ← hk]; exact hstep
  · have hk := hconst (m + ν₀) (Nat.le_add_left ν₀ m)
    have hlow := apply_projGradStep_add_le_constrainedFBE_of_local_descent hne hclosed hconv
      (lipschitzScaleGamma_pos hγ₀ (k (m + ν₀)))
      (lipschitzBacktrackCond_of_isAdaptivePanocSeq hL hne hclosed hconv hL₀ hγ₀ hseq (m + ν₀))
    have hσ_pos := lipschitzScaleSigma_pos hσ₀ (k (m + ν₀))
    have hσ_lt := lipschitzScaleSigma_lt hσ₀_lt (k (m + ν₀))
    have hnn : 0 ≤ (lipschitzScaleGamma γ₀ (k (m + ν₀)) *
        (1 - lipschitzScaleGamma γ₀ (k (m + ν₀)) * lipschitzScaleL L₀ (k (m + ν₀))) / 2) *
        ‖fixedPointResidual g U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (k (m + ν₀))) (u (m + ν₀))‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    rw [← hk]; linarith

/-- Square-summability of residuals along adaptive-Lipschitz PANOC when `ℓ` is bounded below on `U`.
-/
theorem summable_norm_residual_sq_adaptivePanoc_of_bddBelow {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) (hbdd : BddBelow (ℓ '' U)) :
    Summable (fun ν : ℕ ↦
      ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖ ^ 2) := by
  obtain ⟨ν₀, hconst⟩ := exists_adaptivePanoc_eventually_const hL hne hclosed hconv hL₀ hγ₀ hseq
  obtain ⟨hdec, hlow⟩ := adaptivePanoc_tail_descent hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq
    hconst
  obtain ⟨M, hM⟩ := hbdd
  have hsum_tail : Summable (fun m : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv
      (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀))‖ ^ 2) := by
    refine summable_norm_sq_of_lower_bound
      (φ := fun m ↦ constrainedFBE ℓ g U (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀)))
      (lipschitzScaleSigma_pos hσ₀ (k ν₀)) hdec (M := M) fun m ↦ ?_
    exact (hM ⟨projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀)),
      projGradStep_mem g hne hclosed hconv _ _, rfl⟩).trans (hlow m)
  rw [← summable_nat_add_iff ν₀]
  exact hsum_tail.congr fun m ↦ by rw [hconst (m + ν₀) (Nat.le_add_left ν₀ m)]

/-- Square-summability of residuals along adaptive-Lipschitz PANOC when `{u ν}` admits a cluster
point. -/
theorem summable_norm_residual_sq_adaptivePanoc_of_clusterSet_nonempty {LTrue : ℝ} {ℓ : H → ℝ}
    {g : H → H} (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k)
    (hclust : (clusterSet u).Nonempty) :
    Summable (fun ν : ℕ ↦
      ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖ ^ 2) := by
  obtain ⟨ν₀, hconst⟩ := exists_adaptivePanoc_eventually_const hL hne hclosed hconv hL₀ hγ₀ hseq
  obtain ⟨hdec, _⟩ := adaptivePanoc_tail_descent hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq hconst
  obtain ⟨M, hM⟩ := fbe_lower_bound_of_clusterSet_nonempty hL.continuous hL.continuous_grad hne
    hclosed hconv (lipschitzScaleGamma_pos hγ₀ (k ν₀)) (lipschitzScaleSigma_pos hσ₀ (k ν₀)) hdec
    (by rwa [clusterSet_shift ν₀])
  have hsum_tail := summable_norm_sq_of_lower_bound (lipschitzScaleSigma_pos hσ₀ (k ν₀)) hdec hM
  rw [← summable_nat_add_iff ν₀]
  exact hsum_tail.congr fun m ↦ by rw [hconst (m + ν₀) (Nat.le_add_left ν₀ m)]

/-- Square-summability of residuals along adaptive-Lipschitz PANOC when `{T_{γ ν}(u ν)}` admits a
cluster point. -/
theorem summable_norm_residual_sq_adaptivePanoc_of_bar_clusterSet_nonempty {LTrue : ℝ} {ℓ : H → ℝ}
    {g : H → H} (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k)
    (hclust : (clusterSet (fun ν : ℕ ↦
      projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν))).Nonempty) :
    Summable (fun ν : ℕ ↦
      ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖ ^ 2) := by
  obtain ⟨ν₀, hconst⟩ := exists_adaptivePanoc_eventually_const hL hne hclosed hconv hL₀ hγ₀ hseq
  obtain ⟨hdec, hlow⟩ := adaptivePanoc_tail_descent hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq
    hconst
  have hcongr : clusterSet (fun ν : ℕ ↦
        projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν₀)) (u ν)) =
      clusterSet (fun ν : ℕ ↦
        projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)) :=
    clusterSet_congr (eventually_atTop.2 ⟨ν₀, fun ν hν ↦ by dsimp only; rw [hconst ν hν]⟩)
  have hbar_eq : clusterSet (fun m : ℕ ↦
        projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν₀)) (u (m + ν₀))) =
      clusterSet (fun ν : ℕ ↦
        projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)) := by
    rw [clusterSet_shift (x := fun ν : ℕ ↦
      projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν₀)) (u ν)) ν₀, hcongr]
  obtain ⟨M, hM⟩ := fbe_lower_bound_of_bar_clusterSet_nonempty hL.continuous hne hclosed hconv
    (lipschitzScaleSigma_pos hσ₀ (k ν₀)) hdec hlow (hbar_eq ▸ hclust)
  have hsum_tail := summable_norm_sq_of_lower_bound (lipschitzScaleSigma_pos hσ₀ (k ν₀)) hdec hM
  rw [← summable_nat_add_iff ν₀]
  exact hsum_tail.congr fun m ↦ by rw [hconst (m + ν₀) (Nat.le_add_left ν₀ m)]

/-- Vanishing residuals along adaptive-Lipschitz PANOC when `ℓ` is bounded below on `U`. -/
theorem tendsto_norm_residual_zero_adaptivePanoc_of_bddBelow {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) (hbdd : BddBelow (ℓ '' U)) :
    Tendsto (fun ν : ℕ ↦
      ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖)
      atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (summable_norm_residual_sq_adaptivePanoc_of_bddBelow hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt
      hseq hbdd)

/-- Vanishing residuals along adaptive-Lipschitz PANOC when `{u ν}` admits a cluster point. -/
theorem tendsto_norm_residual_zero_adaptivePanoc_of_clusterSet_nonempty {LTrue : ℝ} {ℓ : H → ℝ}
    {g : H → H} (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k)
    (hclust : (clusterSet u).Nonempty) :
    Tendsto (fun ν : ℕ ↦
      ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖)
      atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (summable_norm_residual_sq_adaptivePanoc_of_clusterSet_nonempty hL hne hclosed hconv hL₀ hγ₀
      hσ₀ hσ₀_lt hseq hclust)

/-- Vanishing residuals along adaptive-Lipschitz PANOC when `{T_{γ ν}(u ν)}` admits a cluster
point. -/
theorem tendsto_norm_residual_zero_adaptivePanoc_of_bar_clusterSet_nonempty {LTrue : ℝ} {ℓ : H → ℝ}
    {g : H → H} (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k)
    (hclust : (clusterSet (fun ν : ℕ ↦
      projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν))).Nonempty) :
    Tendsto (fun ν : ℕ ↦
      ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖)
      atTop (𝓝 0) :=
  tendsto_norm_zero_of_summable_sq
    (summable_norm_residual_sq_adaptivePanoc_of_bar_clusterSet_nonempty hL hne hclosed hconv hL₀
      hγ₀ hσ₀ hσ₀_lt hseq hclust)

/-- Equality of cluster-point sets for adaptive-Lipschitz PANOC. -/
theorem clusterSet_adaptivePanoc_bar_eq_clusterSet {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) :
    clusterSet (fun ν : ℕ ↦
        projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)) =
      clusterSet u := by
  obtain ⟨ν₀, hconst⟩ := exists_adaptivePanoc_eventually_const hL hne hclosed hconv hL₀ hγ₀ hseq
  obtain ⟨hdec, hlow⟩ := adaptivePanoc_tail_descent hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq
    hconst
  have hcore := (panoc_cluster_core hL.continuous hL.continuous_grad hne hclosed hconv
    (lipschitzScaleGamma_pos hγ₀ (k ν₀)) (lipschitzScaleSigma_pos hσ₀ (k ν₀)) hdec hlow).2
  have hcongr : clusterSet (fun ν : ℕ ↦
        projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)) =
      clusterSet (fun ν : ℕ ↦
        projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν₀)) (u ν)) :=
    clusterSet_congr (eventually_atTop.2 ⟨ν₀, fun ν hν ↦ by dsimp only; rw [hconst ν hν]⟩)
  rw [hcongr, ← clusterSet_shift (x := fun ν : ℕ ↦
    projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν₀)) (u ν)) ν₀,
    hcore, clusterSet_shift ν₀]

/-- Unconditional cluster-point criticality for adaptive-Lipschitz PANOC iterates for all `γ > 0`.
-/
theorem isGammaCritical_of_mem_clusterSet_adaptivePanoc {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) {uStar : H}
    (hclust : uStar ∈ clusterSet u) {γ : ℝ} (hγ : 0 < γ) :
    IsGammaCritical g U hne hclosed hconv γ uStar := by
  obtain ⟨ν₀, hconst⟩ := exists_adaptivePanoc_eventually_const hL hne hclosed hconv hL₀ hγ₀ hseq
  obtain ⟨hdec, hlow⟩ := adaptivePanoc_tail_descent hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq
    hconst
  have hcrit_bar := (panoc_cluster_core hL.continuous hL.continuous_grad hne hclosed hconv
    (lipschitzScaleGamma_pos hγ₀ (k ν₀)) (lipschitzScaleSigma_pos hσ₀ (k ν₀)) hdec hlow).1
    uStar (by rwa [clusterSet_shift ν₀])
  rw [isGammaCritical_iff_isVariationalInequalitySol hne hclosed hconv hγ]
  exact (isGammaCritical_iff_isVariationalInequalitySol hne hclosed hconv
    (lipschitzScaleGamma_pos hγ₀ (k ν₀))).1 hcrit_bar

/-- Unconditional cluster-point criticality for projected adaptive-Lipschitz PANOC iterates. -/
theorem isGammaCritical_of_mem_clusterSet_adaptivePanoc_bar {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → H} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k) {barStar : H}
    (hclust : barStar ∈ clusterSet (fun ν : ℕ ↦
      projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)))
    {γ : ℝ} (hγ : 0 < γ) :
    IsGammaCritical g U hne hclosed hconv γ barStar := by
  have heq :=
    clusterSet_adaptivePanoc_bar_eq_clusterSet hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq
  rw [heq] at hclust
  exact isGammaCritical_of_mem_clusterSet_adaptivePanoc hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt
    hseq hclust hγ

/-- Finite termination of the `ℓ_∞` residual stopping criterion (`piLpInfNorm (R_{γ_ν}(u ν)) ≤ ε`)
for adaptive-Lipschitz PANOC on finite `PiLp 2` spaces (including `EuclideanSpace ℝ (Fin n)`). -/
theorem exists_piLpInfNorm_fixedPointResidual_le_adaptivePanoc {ι : Type*} [Fintype ι]
    {β : ι → Type*} [(i : ι) → NormedAddCommGroup (β i)]
    [(i : ι) → InnerProductSpace ℝ (β i)] [(i : ι) → CompleteSpace (β i)]
    {LTrue : ℝ} {ℓ : PiLp 2 β → ℝ} {g : PiLp 2 β → PiLp 2 β}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set (PiLp 2 β)} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) {u d : ℕ → PiLp 2 β} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k)
    (hbdd : BddBelow (ℓ '' U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ℕ, piLpInfNorm (fixedPointResidual g U hne hclosed hconv
      (lipschitzScaleGamma γ₀ (k ν)) (u ν)) ≤ ε := by
  have htend := tendsto_norm_residual_zero_adaptivePanoc_of_bddBelow hL hne hclosed hconv hL₀ hγ₀
    hσ₀ hσ₀_lt hseq hbdd
  obtain ⟨ν, hν⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  exact ⟨ν, (piLpInfNorm_le_norm _).trans (le_of_lt hν)⟩

/-- Finite termination of the scalar coordinate `ℓ_∞` residual stopping criterion
`stackedControlInfNorm (R_{γ_ν}(u ν)) ≤ ε` for adaptive-Lipschitz PANOC on stacked Euclidean
control spaces `WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))`. -/
theorem exists_stackedControlInfNorm_fixedPointResidual_le_adaptivePanoc {N n_u : ℕ}
    {LTrue : ℝ} {ℓ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) → ℝ}
    {g : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g)
    {U : Set (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2)
    {u d : ℕ → WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))} {k : ℕ → ℕ}
    (hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k)
    (hbdd : BddBelow (ℓ '' U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ℕ, stackedControlInfNorm (fixedPointResidual g U hne hclosed hconv
      (lipschitzScaleGamma γ₀ (k ν)) (u ν)) ≤ ε := by
  have htend := tendsto_norm_residual_zero_adaptivePanoc_of_bddBelow hL hne hclosed hconv hL₀ hγ₀
    hσ₀ hσ₀_lt hseq hbdd
  obtain ⟨ν, hν⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  exact ⟨ν, (stackedControlInfNorm_le_norm _).trans (le_of_lt hν)⟩

end AdaptiveLipschitz

/-! ### Nontrivial Concrete Adaptive Witness -/

section AdaptiveWitness

/-- Nontrivial adaptive-Lipschitz PANOC witness on `ℓ(u) = Real.sin (2 * u)` over `U = [0, 2]`
with underestimated initial Lipschitz constant `L₀ = 1 < 4`, `γ₀ = 1 / 2`, and `σ₀ = 1 / 10`. -/
private theorem adaptivePanoc_sin_two_mul_witness :
    let ℓ : ℝ → ℝ := fun u ↦ Real.sin (2 * u)
    let g : ℝ → ℝ := fun u ↦ 2 * Real.cos (2 * u)
    let U : Set ℝ := Set.Icc (0 : ℝ) 2
    let hne : U.Nonempty := ⟨0, Set.left_mem_Icc.2 (by norm_num)⟩
    let u := adaptivePanocIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) 1 (1 / 2) (1 / 10)
      panocSecantDir panocSecantNextState 1 1
    let d := adaptivePanocDirIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) 1 (1 / 2) (1 / 10)
      panocSecantDir panocSecantNextState 1 1
    let k := adaptivePanocDoublings ℓ g U hne isClosed_Icc (convex_Icc 0 2) 1 (1 / 2) (1 / 10)
      panocSecantDir panocSecantNextState 1 1
    IsAdaptivePanocSeq ℓ g U hne isClosed_Icc (convex_Icc 0 2) 1 (1 / 2) (1 / 10) u d k ∧
      (∀ ν : ℕ, k ν ≤ 2) ∧
      Summable (fun ν : ℕ ↦ ‖fixedPointResidual g U hne isClosed_Icc (convex_Icc 0 2)
        (lipschitzScaleGamma (1 / 2) (k ν)) (u ν)‖ ^ 2) ∧
      (clusterSet u).Nonempty ∧
      ∀ uStar ∈ clusterSet u, ∀ γ > 0,
        IsGammaCritical g U hne isClosed_Icc (convex_Icc 0 2) γ uStar := by
  let ℓ : ℝ → ℝ := fun u ↦ Real.sin (2 * u)
  let g : ℝ → ℝ := fun u ↦ 2 * Real.cos (2 * u)
  let U : Set ℝ := Set.Icc (0 : ℝ) 2
  let hne : U.Nonempty := ⟨0, Set.left_mem_Icc.2 (by norm_num)⟩
  let u := adaptivePanocIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) 1 (1 / 2) (1 / 10)
    panocSecantDir panocSecantNextState 1 1
  let d := adaptivePanocDirIter ℓ g U hne isClosed_Icc (convex_Icc 0 2) 1 (1 / 2) (1 / 10)
    panocSecantDir panocSecantNextState 1 1
  let k := adaptivePanocDoublings ℓ g U hne isClosed_Icc (convex_Icc 0 2) 1 (1 / 2) (1 / 10)
    panocSecantDir panocSecantNextState 1 1
  have hseq := isAdaptivePanocSeq_adaptivePanocStateIter ℓ g hne isClosed_Icc (convex_Icc 0 2) 1
    (1 / 2) (1 / 10) panocSecantDir_zero panocSecantNextState 1 1
  have hbdd : BddBelow (ℓ '' U) :=
    ⟨-1, by rintro _ ⟨x, _, rfl⟩; exact Real.neg_one_le_sin (2 * x)⟩
  have hK : (4 : ℝ) ≤ lipschitzScaleL 1 2 := by rw [lipschitzScaleL_def]; norm_num
  have hbar_ne : (clusterSet (fun ν : ℕ ↦ projGradStep g U hne isClosed_Icc (convex_Icc 0 2)
      (lipschitzScaleGamma (1 / 2) (k ν)) (u ν))).Nonempty :=
    clusterSet_nonempty_of_isCompact isCompact_Icc
      (Eventually.of_forall fun ν ↦ projGradStep_mem g hne isClosed_Icc (convex_Icc 0 2) _ _)
  have hu_ne : (clusterSet u).Nonempty := by
    rwa [← clusterSet_adaptivePanoc_bar_eq_clusterSet hasLipschitzGrad_sin_two_mul hne isClosed_Icc
      (convex_Icc 0 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hseq]
  exact ⟨hseq,
    adaptivePanoc_doublings_le_of_le hasLipschitzGrad_sin_two_mul hne isClosed_Icc (convex_Icc 0 2)
      (by norm_num) hK hseq,
    summable_norm_residual_sq_adaptivePanoc_of_bddBelow hasLipschitzGrad_sin_two_mul hne
      isClosed_Icc (convex_Icc 0 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hseq
      hbdd,
    hu_ne, fun uStar huStar γ hγ ↦ isGammaCritical_of_mem_clusterSet_adaptivePanoc
      hasLipschitzGrad_sin_two_mul hne isClosed_Icc (convex_Icc 0 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hseq huStar hγ⟩

end AdaptiveWitness

end PaperLib.Optimization
