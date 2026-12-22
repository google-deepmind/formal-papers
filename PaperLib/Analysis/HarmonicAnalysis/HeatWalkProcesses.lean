module

public import PaperLib.Analysis.HarmonicAnalysis.HeatExtensionSchwartz
public import PaperLib.Analysis.HarmonicAnalysis.RademacherWalk
public import PaperLib.Analysis.HarmonicAnalysis.BurkholderWalkBound
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Backward Heat-Extension and Subordinated Rademacher Walk Martingales

This module constructs the discrete backward heat-extension martingale `heatWalkM` for Schwartz
functions `F : 𝓢(EuclideanSpace ℝ (Fin d), H)` valued in a real Banach space `H`, together with
its subordinated Rademacher martingale `heatWalkN` parameterized by an arbitrary continuous linear
step operator `Φ : (Fin d → H) →L[ℝ] (Fin d → H)`.

We establish prefix-measurability, continuity, $L^p$ membership, conditional orthogonality of
Taylor remainder terms, dimension-free Hilbert-space $L^q$ moment bounds, and the discrete
Burkholder inequality `integral_burkholder_heatWalk_ball_le` on Euclidean balls whenever `Φ` is
contractive in $\ell^2$. We then instantiate these results for the negated-transpose operator
`negTransposeOp` and increment `heatWalkB` on `EuclideanSpace ℝ (Fin d × ι)` for any finite
index type `ι`.

All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.HarmonicAnalysis.heatWalkM`: backward heat-extension martingale along the scaled
  Rademacher walk on `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.HarmonicAnalysis.heatWalkA`: spatial gradient increment vector of the backward heat
  extension.
* `PaperLib.HarmonicAnalysis.heatWalkN`: subordinated Rademacher martingale driven by a step
  operator `Φ : (Fin d → H) →L[ℝ] (Fin d → H)`.
* `PaperLib.HarmonicAnalysis.heatWalkRem`: one-step Taylor remainder of `heatWalkM`.
* `PaperLib.HarmonicAnalysis.heatWalkAvgStepErr`: one-step discrete Laplacian bias term.
* `PaperLib.HarmonicAnalysis.negTransposeOp`: negated-transpose continuous linear operator on
  `Fin d → EuclideanSpace ℝ (Fin d × ι)`.
* `PaperLib.HarmonicAnalysis.heatWalkB`: negated-transpose gradient increment vector.

## Main results

* `PaperLib.HarmonicAnalysis.heatWalk_subordination`: stepwise subordination inequality for
  contractive step operators `Φ`.
* `PaperLib.HarmonicAnalysis.heatWalkRem_orthogonal`: conditional orthogonality of the
  remainder `heatWalkRem` against prefix-adapted test functions.
* `PaperLib.HarmonicAnalysis.integral_burkholder_heatWalk_ball_le`: Burkholder inequality
  on `Metric.ball 0 R` for general contractive `Φ`, with error terms tending to `0` as `N → ∞`.
* `PaperLib.HarmonicAnalysis.negTransposeOp_norm_sq_eq`,
  `PaperLib.HarmonicAnalysis.heatWalkB_subordination`,
  `PaperLib.HarmonicAnalysis.integral_burkholder_heatWalk_negTranspose_ball_le`: isometric
  subordination and Burkholder ball inequality for the negated-transpose operator.

## References

* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), 75–94.
* R. Bañuelos and G. Wang, *Sharp inequalities for martingales with applications to the
  Beurling-Ahlfors and Riesz transforms*, Duke Math. J. 80 (1995), 575–600.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap

namespace PaperLib.HarmonicAnalysis

/-- Backward heat-extension process along a scaled Rademacher walk on
`EuclideanSpace ℝ (Fin d)`. -/
def heatWalkM {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin d) → RademacherSpace N d → H
  | 0, x, _ => heatExt F T x
  | k + 1, x, ω =>
    let h : ℝ := T / N
    if k < N then
      heatWalkM F T N k x ω +
        (heatExt F (T - ((k + 1 : ℕ) : ℝ) * h)
            (x + rademacherWalk N d (Real.sqrt (2 * h)) (k + 1) ω) -
          ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
            heatExt F (T - ((k + 1 : ℕ) : ℝ) * h)
              (x + rademacherWalk N d (Real.sqrt (2 * h)) k ω + Real.sqrt (2 * h) • signVec s))
    else heatWalkM F T N k x ω

/-- Spatial gradient increment vector for the backward heat-extension martingale. -/
def heatWalkA {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) (m : Fin d) : H :=
  let h : ℝ := T / N
  Real.sqrt (2 * h) •
    heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
      (T - (k : ℝ) * h) (x + rademacherWalk N d (Real.sqrt (2 * h)) k ω)

/-- Subordinated Rademacher martingale driven by a continuous linear step transform `Φ`. -/
def heatWalkN {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin d) → RademacherSpace N d → H
  | 0, _, _ => 0
  | k + 1, x, ω =>
    heatWalkN Φ F T N k x ω + ∑ m : Fin d, rademacherSign k m ω • Φ (heatWalkA F T N k x ω) m

/-- One-step remainder of `heatWalkM` after subtracting its first-order Rademacher
increment. -/
def heatWalkRem {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) : H :=
  (heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω) -
    ∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m

/-- One-step discrete Laplacian bias term of `heatWalkM`. -/
def heatWalkAvgStepErr {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) : H :=
  let h : ℝ := T / N
  ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
      heatExt F (T - ((k + 1 : ℕ) : ℝ) * h)
        (x + rademacherWalk N d (Real.sqrt (2 * h)) k ω + Real.sqrt (2 * h) • signVec s) -
    heatExt F (T - (k : ℝ) * h) (x + rademacherWalk N d (Real.sqrt (2 * h)) k ω)

/-- Initial value of the backward heat-extension martingale at step `0`. -/
@[simp] theorem heatWalkM_zero {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkM F T N 0 x ω = heatExt F T x := by simp [heatWalkM]

/-- One-step recurrence for `heatWalkM` when `k < N`. -/
theorem heatWalkM_succ_of_lt {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) {k : ℕ} (hk : k < N)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkM F T N (k + 1) x ω =
      heatWalkM F T N k x ω +
        (heatExt F (T - ((k + 1 : ℕ) : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) (k + 1) ω) -
          ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
            heatExt F (T - ((k + 1 : ℕ) : ℝ) * (T / N))
              (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω +
                Real.sqrt (2 * (T / N)) • signVec s)) := by simp [heatWalkM, hk]

private theorem heatWalkM_succ_of_ge {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) {k : ℕ} (hk : N ≤ k)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkM F T N (k + 1) x ω = heatWalkM F T N k x ω := by
  simp [heatWalkM, Nat.not_lt.mpr hk]

/-- Evaluation formula for the spatial gradient increment `heatWalkA`. -/
theorem heatWalkA_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) (m : Fin d) :
    heatWalkA F T N k x ω m =
      Real.sqrt (2 * (T / N)) •
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
          (T - (k : ℝ) * (T / N)) (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) := by
  rw [heatWalkA]

/-- Initial value of the subordinated Rademacher martingale `heatWalkN` at step `0`. -/
@[simp] theorem heatWalkN_zero {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkN Φ F T N 0 x ω = 0 := by simp [heatWalkN]

private theorem heatWalkN_succ {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkN Φ F T N (k + 1) x ω =
      heatWalkN Φ F T N k x ω +
        ∑ m : Fin d, rademacherSign k m ω • Φ (heatWalkA F T N k x ω) m := by simp [heatWalkN]

/-- Explicit partial-sum representation of `heatWalkN`. -/
theorem heatWalkN_eq_sum {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkN Φ F T N k x ω =
      ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • Φ (heatWalkA F T N j x ω) m := by
  induction k with
  | zero => simp
  | succ k ih => rw [heatWalkN_succ, ih, Finset.sum_range_succ]

/-- Definitional unfolding of the one-step remainder `heatWalkRem`. -/
theorem heatWalkRem_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkRem F T N k x ω =
      (heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω) -
        ∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m := by rw [heatWalkRem]

/-- Definitional unfolding of the one-step Laplacian bias `heatWalkAvgStepErr`. -/
theorem heatWalkAvgStepErr_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkAvgStepErr F T N k x ω =
      ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
          heatExt F (T - ((k + 1 : ℕ) : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω +
              Real.sqrt (2 * (T / N)) • signVec s) -
        heatExt F (T - (k : ℝ) * (T / N))
          (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) := by rw [heatWalkAvgStepErr]

/-- Decomposition of a step of `heatWalkM` into martingale increment and remainder. -/
theorem heatWalkM_step_eq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkM F T N (k + 1) x ω =
      heatWalkM F T N k x ω +
        ∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m +
        heatWalkRem F T N k x ω := by rw [heatWalkRem_apply]; abel

/-- Telescoping representation of `heatWalkM` at terminal step `N`. -/
theorem heatWalkM_final_eq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkM F T N N x ω =
      F (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω) -
        ∑ k ∈ Finset.range N, heatWalkAvgStepErr F T N k x ω := by
  have htel : ∀ m ≤ N,
      heatWalkM F T N m x ω =
        heatExt F (T - (m : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) m ω) -
          ∑ k ∈ Finset.range m, heatWalkAvgStepErr F T N k x ω := by
    intro m hm; induction m with
    | zero => simp [rademacherWalk_zero]
    | succ k ih =>
      have hk : k < N := hm
      rw [heatWalkM_succ_of_lt F T N hk, ih (Nat.le_of_lt hk),
        Finset.sum_range_succ, heatWalkAvgStepErr_apply]; abel
  have hN' := htel N le_rfl
  have hT0 : T - (N : ℝ) * (T / N) = 0 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]; ring
  rw [hT0, heatExt_zero] at hN'; exact hN'

/-- Stepwise subordination inequality for `heatWalkN` under any `ℓ²`-contractive step
operator `Φ`. -/
theorem heatWalk_subordination {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H))
    (hΦ : ∀ v : Fin d → H, ∑ m : Fin d, ‖Φ v m‖ ^ 2 ≤ ∑ m : Fin d, ‖v m‖ ^ 2)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    ∑ m : Fin d, ‖Φ (heatWalkA F T N k x ω) m‖ ^ 2 ≤ ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2 :=
  hΦ (heatWalkA F T N k x ω)

private theorem rademacherWalk_prefixEq {N d : ℕ} (step : ℝ) {k j : ℕ} (hjk : j ≤ k)
    {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k ω₁ ω₂) :
    rademacherWalk N d step j ω₁ = rademacherWalk N d step j ω₂ := by
  induction j with
  | zero => simp [rademacherWalk_zero]
  | succ i ih =>
    have hik : i < k := hjk
    rw [rademacherWalk_succ, rademacherWalk_succ, ih (Nat.le_of_lt hik)]
    congr 2; ext m; rw [rademacherStepVec_apply, rademacherStepVec_apply]
    exact rademacherSign_eq_of_prefixEq hik m h

/-- Prefix-measurability of the spatial gradient increment `heatWalkA`. -/
theorem heatWalkA_prefixEq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin d)
    {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k ω₁ ω₂) :
    heatWalkA F T N k x ω₁ m = heatWalkA F T N k x ω₂ m := by
  simp only [heatWalkA_apply]; rw [rademacherWalk_prefixEq _ le_rfl h]

private theorem heatWalkTransform_prefixEq {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d)
    {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k ω₁ ω₂) :
    Φ (heatWalkA F T N k x ω₁) m = Φ (heatWalkA F T N k x ω₂) m := by
  have hA : heatWalkA F T N k x ω₁ = heatWalkA F T N k x ω₂ :=
    funext fun j ↦ heatWalkA_prefixEq F T N k x j h
  rw [hA]

/-- Prefix-measurability of the backward heat-extension process `heatWalkM`. -/
theorem heatWalkM_prefixEq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k ω₁ ω₂) :
    heatWalkM F T N k x ω₁ = heatWalkM F T N k x ω₂ := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h' : rademacherPrefixEq j ω₁ ω₂ := rademacherPrefixEq_mono (Nat.le_succ j) h
    by_cases hj : j < N
    · rw [heatWalkM_succ_of_lt F T N hj, heatWalkM_succ_of_lt F T N hj,
        ih h', rademacherWalk_prefixEq _ le_rfl h, rademacherWalk_prefixEq _ (Nat.le_succ j) h]
    · rw [heatWalkM_succ_of_ge F T N (Nat.le_of_not_lt hj),
        heatWalkM_succ_of_ge F T N (Nat.le_of_not_lt hj)]
      exact ih h'

/-- Prefix-measurability of the subordinated Rademacher martingale `heatWalkN`. -/
theorem heatWalkN_prefixEq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k ω₁ ω₂) :
    heatWalkN Φ F T N k x ω₁ = heatWalkN Φ F T N k x ω₂ := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h' : rademacherPrefixEq j ω₁ ω₂ := rademacherPrefixEq_mono (Nat.le_succ j) h
    rw [heatWalkN_succ, heatWalkN_succ, ih h']; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [rademacherSign_eq_of_prefixEq (Nat.lt_succ_self j) m h,
      heatWalkTransform_prefixEq Φ F T N j x m h']

private theorem rademacherStepVec_eq_signVec {N d : ℕ} {k : ℕ} (hk : k < N)
    (ω : RademacherSpace N d) : rademacherStepVec k ω = signVec (ω ⟨k, hk⟩) := by
  ext m; rw [rademacherStepVec_apply, rademacherSign_of_lt hk]; rfl

private lemma sum_sign_bool_eq_zero {d : ℕ} (m : Fin d) :
    ∑ σ : Fin d → Bool, (if σ m = true then (1 : ℝ) else -1) = 0 := by
  have hbij : ∑ σ : Fin d → Bool, (if σ m = true then (1 : ℝ) else -1) =
      ∑ σ : Fin d → Bool, (if (Function.update σ m (!σ m)) m = true then (1 : ℝ) else -1) := by
    refine (Fintype.sum_equiv (Equiv.ofBijective
      (fun σ : Fin d → Bool ↦ Function.update σ m (!σ m))
      ⟨fun a b hab ↦ ?_, fun b ↦ ⟨Function.update b m (!b m), ?_⟩⟩) _ _ fun _ ↦ rfl).symm
    · ext i; by_cases hi : i = m
      · subst hi; simpa using congr_fun hab i
      · simpa [Function.update_of_ne hi] using congr_fun hab i
    · ext i; by_cases hi : i = m
      · subst hi; simp
      · simp [Function.update_of_ne hi]
  have hneg : ∑ σ : Fin d → Bool,
        (if (Function.update σ m (!σ m)) m = true then (1 : ℝ) else -1) =
      - ∑ σ : Fin d → Bool, (if σ m = true then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; cases σ m <;> simp [Function.update_self]
  linarith

/-- Conditional orthogonality of `heatWalkRem` against every prefix-invariant
test function. -/
theorem heatWalkRem_orthogonal {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) {k : ℕ} (hk : k < N)
    (x : EuclideanSpace ℝ (Fin d)) (g : RademacherSpace N d → H)
    (hg : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂) :
    ∫ ω, inner ℝ (g ω) (heatWalkRem F T N k x ω) ∂(rademacherMeasure N d) = 0 := by
  have hM : ∫ ω, inner ℝ (g ω) (heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω)
      ∂(rademacherMeasure N d) = 0 := by
    let Ψ : RademacherSpace N d → (Fin d → Bool) → H := fun ω s ↦
      heatExt F (T - ((k + 1 : ℕ) : ℝ) * (T / N))
        (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω +
          Real.sqrt (2 * (T / N)) • signVec s)
    have hΨ_pref : ∀ s ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → Ψ ω₁ s = Ψ ω₂ s := fun s ω₁ ω₂ hω ↦ by
      simp only [Ψ]; rw [rademacherWalk_prefixEq _ le_rfl hω]
    have hdiff : ∀ ω, heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω =
        Ψ ω (ω ⟨k, hk⟩) - ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool, Ψ ω s := fun ω ↦ by
      rw [heatWalkM_succ_of_lt F T N hk, show x + rademacherWalk N d (Real.sqrt (2 * (T / N)))
          (k + 1) ω = x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω +
            Real.sqrt (2 * (T / N)) • signVec (ω ⟨k, hk⟩) by
        rw [rademacherWalk_succ, rademacherStepVec_eq_signVec hk, add_assoc]]
      simp only [Ψ]; abel
    have hsplit : (fun ω ↦ inner ℝ (g ω)
          (heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω)) =
        fun ω ↦ (∑ s : Fin d → Bool,
            inner ℝ (g ω) (Ψ ω s) * (if ω ⟨k, hk⟩ = s then (1 : ℝ) else 0)) -
          ((2 : ℝ) ^ d)⁻¹ * ∑ s : Fin d → Bool, inner ℝ (g ω) (Ψ ω s) := by
      ext ω; rw [hdiff, inner_sub_right, inner_smul_right, inner_sum]; congr 1
      exact (Finset.sum_eq_single (ω ⟨k, hk⟩) (fun s _ hs ↦ by simp [hs.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp) |>.symm
    rw [hsplit, integral_sub (.of_finite) (.of_finite)]
    have h1 : ∫ ω, (∑ s : Fin d → Bool,
          inner ℝ (g ω) (Ψ ω s) * (if ω ⟨k, hk⟩ = s then (1 : ℝ) else 0))
        ∂(rademacherMeasure N d) =
        ((2 : ℝ) ^ d)⁻¹ * ∑ s : Fin d → Bool,
          ∫ ω, inner ℝ (g ω) (Ψ ω s) ∂(rademacherMeasure N d) := by
      rw [integral_finsetSum _ (fun _ _ ↦ .of_finite), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hf_pref : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ →
          inner ℝ (g ω₁) (Ψ ω₁ s) = inner ℝ (g ω₂) (Ψ ω₂ s) := fun ω₁ ω₂ hω ↦ by
        rw [hg ω₁ ω₂ hω, hΨ_pref s ω₁ ω₂ hω]
      have hcard : ∑ σ : Fin d → Bool, (if σ = s then (1 : ℝ) else 0) = 1 :=
        (Finset.sum_eq_single s (fun _ _ hσ ↦ by simp [hσ])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
      rw [rademacher_step_integral_factor hk hf_pref (fun σ ↦ if σ = s then 1 else 0),
        hcard, mul_one, mul_comm]
    have h2 : ∫ ω, ((2 : ℝ) ^ d)⁻¹ * ∑ s : Fin d → Bool, inner ℝ (g ω) (Ψ ω s)
        ∂(rademacherMeasure N d) =
        ((2 : ℝ) ^ d)⁻¹ * ∑ s : Fin d → Bool,
          ∫ ω, inner ℝ (g ω) (Ψ ω s) ∂(rademacherMeasure N d) := by
      rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ .of_finite)]
    rw [h1, h2, sub_self]
  have hA : ∫ ω, inner ℝ (g ω) (∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m)
      ∂(rademacherMeasure N d) = 0 := by
    simp_rw [inner_sum, inner_smul_right]; rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hf_pref : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ →
        inner ℝ (g ω₁) (heatWalkA F T N k x ω₁ m) =
        inner ℝ (g ω₂) (heatWalkA F T N k x ω₂ m) := fun ω₁ ω₂ hω ↦ by
      rw [hg ω₁ ω₂ hω, heatWalkA_prefixEq F T N k x m hω]
    simp_rw [show ∀ ω, rademacherSign k m ω * inner ℝ (g ω) (heatWalkA F T N k x ω m) =
        inner ℝ (g ω) (heatWalkA F T N k x ω m) *
          (if (ω ⟨k, hk⟩) m = true then (1 : ℝ) else -1) from fun ω ↦ by
        rw [mul_comm, rademacherSign_of_lt hk]]
    rw [rademacher_step_integral_factor hk hf_pref
      (fun σ : Fin d → Bool ↦ if σ m = true then (1 : ℝ) else -1),
      sum_sign_bool_eq_zero m, mul_zero, mul_zero]
  have hsub : (fun ω ↦ inner ℝ (g ω) (heatWalkRem F T N k x ω)) =
      fun ω ↦ inner ℝ (g ω) (heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω) -
        inner ℝ (g ω) (∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m) := by
    ext ω; rw [heatWalkRem_apply, inner_sub_right]
  rw [hsub, integral_sub (.of_finite) (.of_finite), hM, hA, sub_zero]

private theorem continuous_heatExt_fixed {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ) : Continuous (heatExt F t) := by
  by_cases ht : 0 ≤ t
  · exact (continuousOn_heatExt F).comp_continuous
      (continuous_const.prodMk continuous_id) (fun x ↦ ⟨ht, Set.mem_univ _⟩)
  · rw [show heatExt F t = F from by ext x; exact heatExt_of_nonpos F (le_of_not_ge ht) x]
    exact SchwartzMap.continuous F

private theorem continuous_heatWalkA {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (ω : RademacherSpace N d) (m : Fin d) : Continuous fun x ↦ heatWalkA F T N k x ω m := by
  rw [show (fun x ↦ heatWalkA F T N k x ω m) = fun x ↦ Real.sqrt (2 * (T / N)) •
      heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F) (T - (k : ℝ) * (T / N))
        (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) from
    funext fun x ↦ heatWalkA_apply F T N k x ω m]
  exact ((continuous_heatExt_fixed (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
    (T - (k : ℝ) * (T / N))).comp (continuous_id.add continuous_const)).const_smul
    (Real.sqrt (2 * (T / N)))

private theorem continuous_heatWalkTransform {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) (m : Fin d) :
    Continuous fun x ↦ Φ (heatWalkA F T N k x ω) m :=
  (continuous_apply m).comp (Φ.continuous.comp (continuous_pi fun j ↦
    continuous_heatWalkA F T N k ω j))

/-- Continuity of `heatWalkM` in the spatial variable. -/
theorem continuous_heatWalkM {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) :
    Continuous fun x ↦ heatWalkM F T N k x ω := by
  induction k with
  | zero => simpa [heatWalkM_zero] using continuous_heatExt_fixed F T
  | succ j ih =>
    by_cases hj : j < N
    · simp_rw [heatWalkM_succ_of_lt F T N hj]
      refine ih.add (((continuous_heatExt_fixed F _).comp
        (continuous_id.add continuous_const)).sub ?_)
      exact (continuous_multiset_sum (Finset.univ : Finset (Fin d → Bool)).val fun s _ ↦
        (continuous_heatExt_fixed F _).comp
          ((continuous_id.add continuous_const).add continuous_const)).const_smul ((2 : ℝ) ^ d)⁻¹
    · simp_rw [heatWalkM_succ_of_ge F T N (Nat.le_of_not_lt hj)]; exact ih

/-- Continuity of `heatWalkN` in the spatial variable. -/
theorem continuous_heatWalkN {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) : Continuous fun x ↦ heatWalkN Φ F T N k x ω := by
  induction k with
  | zero => simpa [heatWalkN_zero] using continuous_const
  | succ j ih =>
    simp_rw [heatWalkN_succ]
    exact ih.add (continuous_multiset_sum (Finset.univ : Finset (Fin d)).val fun m _ ↦
      (continuous_heatWalkTransform Φ F T N j ω m).const_smul (rademacherSign j m ω))

private theorem continuous_heatWalkRem {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) :
    Continuous fun x ↦ heatWalkRem F T N k x ω := by
  simp_rw [heatWalkRem_apply]
  exact ((continuous_heatWalkM F T N (k + 1) ω).sub (continuous_heatWalkM F T N k ω)).sub
    (continuous_multiset_sum (Finset.univ : Finset (Fin d)).val fun m _ ↦
      (continuous_heatWalkA F T N k ω m).const_smul (rademacherSign k m ω))

/-- `L^p` membership of the spatial gradient increment `heatWalkA`. -/
theorem memLp_heatWalkA {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d)
    (m : Fin d) {p : ENNReal} (hp : 1 ≤ p) :
    MemLp (fun x ↦ heatWalkA F T N k x ω m) p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [show (fun x ↦ heatWalkA F T N k x ω m) = fun x ↦ Real.sqrt (2 * (T / N)) •
      heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F) (T - (k : ℝ) * (T / N))
        (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) from
    funext fun x ↦ heatWalkA_apply F T N k x ω m]
  exact (memLp_heatExt_any_time_comp_add
    (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F) hp
    (T - (k : ℝ) * (T / N)) _).const_smul (Real.sqrt (2 * (T / N)))

/-- `L^p` membership of the transformed gradient increment
`fun x ↦ Φ (heatWalkA F T N k x ω) m`. -/
theorem memLp_heatWalkTransform {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) (m : Fin d) {p : ENNReal} (hp : 1 ≤ p) :
    MemLp (fun x ↦ Φ (heatWalkA F T N k x ω) m) p
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Φ (heatWalkA F T N k x ω) m)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (continuous_heatWalkTransform Φ F T N k ω m).aestronglyMeasurable
  have hbound : MemLp (fun x ↦ ‖Φ‖ * ∑ j : Fin d, ‖heatWalkA F T N k x ω j‖) p
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (memLp_finsetSum Finset.univ fun j _ ↦ (memLp_heatWalkA F T N k ω j hp).norm).const_mul ‖Φ‖
  refine hbound.mono hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpi : ‖heatWalkA F T N k x ω‖ ≤ ∑ j : Fin d, ‖heatWalkA F T N k x ω j‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun j ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have hle : ‖Φ (heatWalkA F T N k x ω) m‖ ≤ ‖Φ‖ * ∑ j : Fin d, ‖heatWalkA F T N k x ω j‖ :=
    (norm_le_pi_norm _ m).trans ((Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hpi
      (norm_nonneg Φ)))
  simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg Φ)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))] using hle

/-- `L^p` membership of the backward heat-extension process `heatWalkM`. -/
theorem memLp_heatWalkM {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d)
    {p : ENNReal} (hp : 1 ≤ p) :
    MemLp (fun x ↦ heatWalkM F T N k x ω) p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  induction k with
  | zero => simpa [heatWalkM_zero] using memLp_heatExt_any_time_comp_add F hp T 0
  | succ j ih =>
    by_cases hj : j < N
    · simp_rw [heatWalkM_succ_of_lt F T N hj]
      refine ih.add ((memLp_heatExt_any_time_comp_add F hp _ _).sub ?_)
      refine MemLp.const_smul (memLp_finsetSum Finset.univ fun s _ ↦ ?_) ((2 : ℝ) ^ d)⁻¹
      simpa [add_assoc] using memLp_heatExt_any_time_comp_add F hp _ _
    · simp_rw [heatWalkM_succ_of_ge F T N (Nat.le_of_not_lt hj)]; exact ih

/-- `L^p` membership of the subordinated Rademacher martingale `heatWalkN`. -/
theorem memLp_heatWalkN {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) {p : ENNReal} (hp : 1 ≤ p) :
    MemLp (fun x ↦ heatWalkN Φ F T N k x ω) p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  induction k with
  | zero => simp [heatWalkN_zero]
  | succ j ih =>
    simp_rw [heatWalkN_succ]
    exact ih.add (memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_heatWalkTransform Φ F T N j ω m hp).const_smul (rademacherSign j m ω))

/-- `L^p` membership of the one-step remainder `heatWalkRem`. -/
theorem memLp_heatWalkRem {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d)
    {p : ENNReal} (hp : 1 ≤ p) :
    MemLp (fun x ↦ heatWalkRem F T N k x ω) p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [heatWalkRem_apply]
  exact ((memLp_heatWalkM F T N (k + 1) ω hp).sub (memLp_heatWalkM F T N k ω hp)).sub
    (memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_heatWalkA F T N k ω m hp).const_smul (rademacherSign k m ω))

private lemma norm_heatWalkA_le {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) (m : Fin d) :
    ‖heatWalkA F T N k x ω m‖ ≤
      Real.sqrt (2 * (T / N)) *
        (SchwartzMap.seminorm ℝ 0 0)
          (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F) := by
  rw [heatWalkA_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_heatExt_le_seminorm _ _ _) (Real.sqrt_nonneg _)

private lemma norm_heatWalkA_sum_le {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    ‖∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m‖ ≤
      Real.sqrt (2 * (T / N)) * ∑ i : Fin d, (SchwartzMap.seminorm ℝ 0 0)
        (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) := by
  calc ‖∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m‖
      ≤ ∑ m : Fin d, ‖rademacherSign k m ω • heatWalkA F T N k x ω m‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ := Finset.sum_le_sum fun m _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_rademacherSign_le_one k m ω)
    _ ≤ ∑ m : Fin d, Real.sqrt (2 * (T / N)) * (SchwartzMap.seminorm ℝ 0 0)
          (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F) :=
        Finset.sum_le_sum fun m _ ↦ norm_heatWalkA_le F T N k x ω m
    _ = Real.sqrt (2 * (T / N)) * ∑ i : Fin d, (SchwartzMap.seminorm ℝ 0 0)
          (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) := by rw [← Finset.mul_sum]

private lemma norm_heatWalkTransform_le {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) (m : Fin d) :
    ‖Φ (heatWalkA F T N k x ω) m‖ ≤
      ‖Φ‖ * Real.sqrt (2 * (T / N)) * ∑ i : Fin d, (SchwartzMap.seminorm ℝ 0 0)
        (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) := by
  let fsem : Fin d → ℝ := fun i ↦ (SchwartzMap.seminorm ℝ 0 0)
    (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
  have hfsem : ∀ i, 0 ≤ fsem i := fun _ ↦ apply_nonneg _ _
  have hpi : ‖heatWalkA F T N k x ω‖ ≤ Real.sqrt (2 * (T / N)) * ∑ i : Fin d, fsem i :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ hfsem i))).2 fun i ↦ (norm_heatWalkA_le F T N k x ω i).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hfsem j) (Finset.mem_univ i))
        (Real.sqrt_nonneg _))
  exact ((norm_le_pi_norm _ m).trans ((Φ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hpi (norm_nonneg Φ)))).trans_eq (by ring)

private lemma norm_heatWalkTransform_sum_le {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    ‖∑ m : Fin d, rademacherSign k m ω • Φ (heatWalkA F T N k x ω) m‖ ≤
      (d : ℝ) * ‖Φ‖ * Real.sqrt (2 * (T / N)) * ∑ i : Fin d, (SchwartzMap.seminorm ℝ 0 0)
        (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) := by
  calc ‖∑ m : Fin d, rademacherSign k m ω • Φ (heatWalkA F T N k x ω) m‖
      ≤ ∑ m : Fin d, ‖rademacherSign k m ω • Φ (heatWalkA F T N k x ω) m‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin d, ‖Φ (heatWalkA F T N k x ω) m‖ := Finset.sum_le_sum fun m _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_rademacherSign_le_one k m ω)
    _ ≤ ∑ _ : Fin d, ‖Φ‖ * Real.sqrt (2 * (T / N)) * ∑ i : Fin d, (SchwartzMap.seminorm ℝ 0 0)
          (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) :=
        Finset.sum_le_sum fun m _ ↦ norm_heatWalkTransform_le Φ F T N k x ω m
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma signVec_apply_eq {d : ℕ} (s : Fin d → Bool) (m : Fin d) :
    (signVec s).ofLp m = if s m = true then 1 else -1 := rfl

private lemma sum_signVec_eq_zero {d : ℕ} : ∑ s : Fin d → Bool, signVec s = 0 := by
  ext m; simp only [PiLp.zero_apply]
  rw [show (∑ s : Fin d → Bool, signVec s).ofLp m = ∑ s : Fin d → Bool, (signVec s).ofLp m from by
    rw [WithLp.ofLp_sum]; exact Finset.sum_apply m Finset.univ (fun s ↦ (signVec s).ofLp)]
  simpa [signVec_apply_eq] using sum_sign_bool_eq_zero m

private lemma norm_heatWalkRem_le {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {N k : ℕ}, 0 ≤ T → k < N →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d),
        ‖heatWalkRem F T N k x ω‖ ≤ C * (T / N) := by
  obtain ⟨C₀, _, hC₀⟩ := heatExt_taylor_second F
  refine ⟨2 * C₀ * (2 * d + 1), by positivity, fun {T N k} hT hk x ω ↦ ?_⟩
  set h : ℝ := T / N
  have hh : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg N)
  have ht : h ≤ T - (k : ℝ) * h := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    have hkh : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right hk1 hh).trans_eq (by dsimp [h]; field_simp [hN0])
    push_cast at hkh; linarith
  set y : EuclideanSpace ℝ (Fin d) := x + rademacherWalk N d (Real.sqrt (2 * h)) k ω
  set v : EuclideanSpace ℝ (Fin d) := Real.sqrt (2 * h) • rademacherStepVec k ω
  let taylorErr : EuclideanSpace ℝ (Fin d) → H := fun w ↦
    heatExt F (T - (k : ℝ) * h - h) (y + w) - heatExt F (T - (k : ℝ) * h) y -
      fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y w
  have hstep : heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω =
      heatExt F (T - (k : ℝ) * h - h) (y + v) - ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
        heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) := by
    rw [heatWalkM_succ_of_lt F T N hk,
      show T - ((k + 1 : ℕ) : ℝ) * h = T - (k : ℝ) * h - h by push_cast; ring,
      show x + rademacherWalk N d (Real.sqrt (2 * h)) (k + 1) ω = y + v by
        rw [rademacherWalk_succ, add_assoc]]
    simp only [y, v, h]; abel
  have hlin : ∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m =
      fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y v := by
    have hv_sum : v = ∑ m : Fin d, (Real.sqrt (2 * h) * rademacherSign k m ω) •
        EuclideanSpace.single m (1 : ℝ) := by
      ext m; simp only [v, rademacherStepVec_apply, PiLp.smul_apply, smul_eq_mul]
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply, mul_comm]
    calc ∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m
        = ∑ m : Fin d, (Real.sqrt (2 * h) * rademacherSign k m ω) •
            fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y (EuclideanSpace.single m (1 : ℝ)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [heatWalkA_apply, smul_smul, mul_comm, fderiv_heatExt_apply]
      _ = fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y
            (∑ m : Fin d, (Real.sqrt (2 * h) * rademacherSign k m ω) •
              EuclideanSpace.single m (1 : ℝ)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ (map_smul _ _ _).symm
      _ = fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y v := by rw [← hv_sum]
  have havg_lin : ∑ s : Fin d → Bool,
      fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y (Real.sqrt (2 * h) • signVec s) = 0 := by
    rw [← map_sum, ← Finset.smul_sum, sum_signVec_eq_zero, smul_zero, map_zero]
  have hrem_eq : heatWalkRem F T N k x ω =
      taylorErr v -
        ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool, taylorErr (Real.sqrt (2 * h) • signVec s) := by
    rw [heatWalkRem_apply, hstep, hlin]
    have hsum_id : ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool, taylorErr (Real.sqrt (2 * h) • signVec s) =
        ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
          heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) -
        heatExt F (T - (k : ℝ) * h) y := by
      simp only [taylorErr, Finset.sum_sub_distrib, havg_lin, sub_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_sub]
      have hpow : (((2 ^ d : ℕ) : ℝ)) = (2 : ℝ) ^ d := by push_cast; rfl
      rw [← Nat.cast_smul_eq_nsmul ℝ (2 ^ d), hpow, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul]
    dsimp only [taylorErr] at hsum_id ⊢; rw [hsum_id]; abel
  have hv_sq : ‖v‖ ^ 2 = 2 * d * h := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith), norm_rademacherStepVec_sq hk]; ring
  have hs_sq : ∀ s : Fin d → Bool, ‖Real.sqrt (2 * h) • signVec s‖ ^ 2 = 2 * d * h := fun s ↦ by
    have hsn : ‖signVec s‖ ^ 2 = (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [signVec_apply_eq]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith), hsn]; ring
  have hb1 : ‖taylorErr v‖ ≤ C₀ * (2 * d + 1) * h :=
    (hC₀ y v hh ht).trans_eq (by rw [hv_sq]; ring)
  have hb2 : ‖((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
        taylorErr (Real.sqrt (2 * h) • signVec s)‖ ≤ C₀ * (2 * d + 1) * h := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ d)⁻¹ * ‖∑ s : Fin d → Bool, taylorErr (Real.sqrt (2 * h) • signVec s)‖
        ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ s : Fin d → Bool, ‖taylorErr (Real.sqrt (2 * h) • signVec s)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ _ : Fin d → Bool, C₀ * (2 * d + 1) * h := by
          gcongr with s; exact (hC₀ y _ hh ht).trans_eq (by rw [hs_sq s]; ring)
      _ = C₀ * (2 * d + 1) * h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          have hpow : (((2 ^ d : ℕ) : ℝ)) = (2 : ℝ) ^ d := by push_cast; rfl
          rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hrem_eq]; exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

private lemma regNorm_one_add_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x h : H) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    regNorm 1 (x + t • h) ≤ regNorm 1 x + ‖h‖ := by
  have hnorm : ‖x + t • h‖ ≤ ‖x‖ + ‖h‖ := by
    calc ‖x + t • h‖ ≤ ‖x‖ + ‖t • h‖ := norm_add_le _ _
      _ = ‖x‖ + |t| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x‖ + 1 * ‖h‖ := by gcongr; rw [abs_of_nonneg ht0]; exact ht1
      _ = ‖x‖ + ‖h‖ := by ring
  have hsq : regNorm 1 (x + t • h) ^ 2 ≤ (regNorm 1 x + ‖h‖) ^ 2 := by
    rw [regNorm_sq]
    have hx_le : ‖x‖ ≤ regNorm 1 x := norm_le_regNorm 1 x
    have hr_sq : regNorm 1 x ^ 2 = ‖x‖ ^ 2 + 1 ^ 2 := regNorm_sq 1 x
    have hnorm_sq : ‖x + t • h‖ ^ 2 ≤ (‖x‖ + ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [norm_nonneg x, norm_nonneg h]
  exact le_of_sq_le_sq hsq (add_nonneg (regNorm_nonneg 1 x) (norm_nonneg h))

private lemma regNorm_one_add_rpow_step_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q : ℝ} (hq : 2 ≤ q) (x h : H) :
    regNorm 1 (x + h) ^ q ≤ regNorm 1 x ^ q + inner ℝ ((q * regNorm 1 x ^ (q - 2)) • x) h +
      (1 / 2) * q * (q - 1) * (regNorm 1 x + ‖h‖) ^ (q - 2) * ‖h‖ ^ 2 := by
  let φ : ℝ → ℝ := fun τ ↦ regNorm 1 (x + τ • h) ^ q
  let φ' : ℝ → ℝ := fun τ ↦ q * (regNorm 1 (x + τ • h) ^ (q - 2) * inner ℝ (x + τ • h) h)
  let φ'' : ℝ → ℝ := fun τ ↦ q * regNorm 1 (x + τ • h) ^ (q - 2) *
    ((q - 2) * (inner ℝ (x + τ • h) h / regNorm 1 (x + τ • h)) ^ 2 + ‖h‖ ^ 2)
  let A : ℝ := q * (q - 1) * (regNorm 1 x + ‖h‖) ^ (q - 2) * ‖h‖ ^ 2
  let G' : ℝ → ℝ := fun τ ↦ φ' τ - φ' 0 - A * τ
  let G₂ : ℝ → ℝ := fun s ↦ φ s - φ 0 - φ' 0 * s - (1 / 2) * A * (s * s)
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
    have hr_pos : 0 < regNorm 1 (x + τ • h) := regNorm_pos zero_lt_one _
    have hpow : regNorm 1 (x + τ • h) ^ (q - 1) / regNorm 1 (x + τ • h) =
        regNorm 1 (x + τ • h) ^ (q - 2) := by
      rw [← Real.rpow_sub_one hr_pos.ne']; congr 1; ring
    refine ((hasDerivAt_regNorm (ε := 1) zero_lt_one x h τ).rpow_const
      (p := q) (Or.inl hr_pos.ne')).congr_deriv ?_
    dsimp only [φ']; rw [← hpow]; ring
  have hφ'_deriv : ∀ τ : ℝ, HasDerivAt φ' (φ'' τ) τ := fun τ ↦ by
    have hr_pos : 0 < regNorm 1 (x + τ • h) := regNorm_pos zero_lt_one _
    have hf : HasDerivAt (fun s : ℝ ↦ regNorm 1 (x + s • h) ^ (q - 2))
        ((q - 2) * regNorm 1 (x + τ • h) ^ (q - 3) *
          (inner ℝ (x + τ • h) h / regNorm 1 (x + τ • h))) τ :=
      ((hasDerivAt_regNorm (ε := 1) zero_lt_one x h τ).rpow_const
        (p := q - 2) (Or.inl hr_pos.ne')).congr_deriv (by rw [show q - 2 - 1 = q - 3 by ring]; ring)
    have hg : HasDerivAt (fun s : ℝ ↦ inner ℝ (x + s • h) h) (‖h‖ ^ 2) τ := by
      rw [show (fun s : ℝ ↦ inner ℝ (x + s • h) h) = fun s ↦ inner ℝ x h + s * ‖h‖ ^ 2 from by
        ext s; rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp]
      exact (((hasDerivAt_id τ).mul_const (‖h‖ ^ 2)).const_add (inner ℝ x h)).congr_deriv (by ring)
    refine ((hf.mul hg).const_mul q).congr_deriv ?_
    dsimp only [φ'']
    have hr2 : regNorm 1 (x + τ • h) ^ (q - 2) =
        regNorm 1 (x + τ • h) ^ (q - 3) * regNorm 1 (x + τ • h) := by
      rw [← Real.rpow_add_one hr_pos.ne']; congr 1; ring
    rw [hr2]; field_simp [hr_pos.ne']
  have hφ''_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ'' τ ≤ A := fun τ hτ ↦ by
    have hr_pos : 0 < regNorm 1 (x + τ • h) := regNorm_pos zero_lt_one _
    have hcs : (inner ℝ (x + τ • h) h / regNorm 1 (x + τ • h)) ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr_pos)]
      have h1 : inner ℝ (x + τ • h) h ^ 2 ≤ (‖x + τ • h‖ * ‖h‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      have h2 : ‖x + τ • h‖ ^ 2 ≤ regNorm 1 (x + τ • h) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_regNorm 1 _) 2
      nlinarith [sq_nonneg ‖h‖]
    have hr_le : regNorm 1 (x + τ • h) ^ (q - 2) ≤ (regNorm 1 x + ‖h‖) ^ (q - 2) :=
      Real.rpow_le_rpow hr_pos.le (regNorm_one_add_le x h hτ.1 hτ.2) (by linarith)
    have hquad : (q - 2) * (inner ℝ (x + τ • h) h / regNorm 1 (x + τ • h)) ^ 2 + ‖h‖ ^ 2 ≤
        (q - 1) * ‖h‖ ^ 2 := by nlinarith [show 0 ≤ q - 2 by linarith]
    have hq_nn : 0 ≤ q * regNorm 1 (x + τ • h) ^ (q - 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hr_pos.le _)
    have hA_nn : 0 ≤ (q - 1) * ‖h‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    calc φ'' τ ≤ q * regNorm 1 (x + τ • h) ^ (q - 2) * ((q - 1) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad hq_nn
      _ ≤ q * (regNorm 1 x + ‖h‖) ^ (q - 2) * ((q - 1) * ‖h‖ ^ 2) := by gcongr
      _ = A := by dsimp only [A]; ring
  have hG'_deriv : ∀ τ : ℝ, HasDerivAt G' (φ'' τ - A) τ := fun τ ↦
    (((hφ'_deriv τ).sub_const (φ' 0)).fun_sub ((hasDerivAt_id' τ).const_mul A)).congr_deriv
      (by ring)
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G₂ (G' τ) τ := fun τ ↦ by
    have ht1 : HasDerivAt (fun s : ℝ ↦ φ s - φ 0 - φ' 0 * s) (φ' τ - φ' 0) τ :=
      (((hφ_deriv τ).sub_const (φ 0)).fun_sub ((hasDerivAt_id' τ).const_mul (φ' 0))).congr_deriv
        (by ring)
    have ht2 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * A * (s * s)) (A * τ) τ :=
      (((hasDerivAt_id τ).mul (hasDerivAt_id τ)).const_mul ((1 / 2) * A)).congr_deriv
        (by simp; ring)
    exact (ht1.fun_sub ht2).congr_deriv (by dsimp only [G'])
  have hG'_anti : AntitoneOn G' (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun τ _ ↦ (hG'_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hG'_deriv τ).hasDerivWithinAt) fun τ hτ ↦ by
        rw [interior_Icc] at hτ; exact sub_nonpos.mpr (hφ''_le τ ⟨hτ.1.le, hτ.2.le⟩)
  have hG_anti : AntitoneOn G₂ (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun τ _ ↦ (hG_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hG_deriv τ).hasDerivWithinAt) fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        have hle := hG'_anti ⟨le_rfl, zero_le_one⟩ ⟨hτ.1.le, hτ.2.le⟩ hτ.1.le
        have h0 : G' 0 = 0 := by simp [G']
        linarith
  have hG1 : G₂ 1 ≤ G₂ 0 := hG_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hG0 : G₂ 0 = 0 := by simp [G₂]
  have hφ1 : φ 1 = regNorm 1 (x + h) ^ q := by simp [φ]
  have hφ0 : φ 0 = regNorm 1 x ^ q := by simp [φ]
  have hφ'0 : φ' 0 = inner ℝ ((q * regNorm 1 x ^ (q - 2)) • x) h := by
    simp only [φ', zero_smul, add_zero, inner_smul_left, conj_trivial]; ring
  rw [hG0] at hG1; dsimp only [G₂, A] at hG1; rw [hφ1, hφ0, hφ'0] at hG1; linarith

private lemma add_rpow_le_two_mul {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (u + v) ^ r ≤ 2 ^ r * (u ^ r + v ^ r) := by
  calc (u + v) ^ r ≤ (2 * max u v) ^ r :=
        Real.rpow_le_rpow (add_nonneg hu hv) (by linarith [le_max_left u v, le_max_right u v]) hr
    _ = 2 ^ r * (max u v) ^ r := Real.mul_rpow (by norm_num) (le_trans hu (le_max_left u v))
    _ = 2 ^ r * max (u ^ r) (v ^ r) := by
        congr 1; rcases le_total u v with h | h
        · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow hu h hr)]
        · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow hv h hr)]
    _ ≤ 2 ^ r * (u ^ r + v ^ r) := mul_le_mul_of_nonneg_left (max_le
        (le_add_of_nonneg_right (Real.rpow_nonneg hv r))
        (le_add_of_nonneg_left (Real.rpow_nonneg hu r))) (by positivity)

private lemma rademacher_hilbert_rpow_moment_bound {d N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X0 : H) (a : ℕ → RademacherSpace N d → Fin d → H)
    (ha : ∀ j m ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → a j ω₁ m = a j ω₂ m)
    {q : ℝ} (hq : 2 ≤ q) (hN : 1 ≤ N) (k : ℕ) (hk : k ≤ N) {M : ℝ} (hM : 0 ≤ M)
    (hstep_sq : ∀ j < k, ∀ ω, ‖∑ m : Fin d, rademacherSign j m ω • a j ω m‖ ^ 2 ≤ M / N) :
    ∫ ω, ‖X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d,
        rademacherSign j m ω • a j ω m‖ ^ q ∂(rademacherMeasure N d) ≤
      Real.exp ((1 / 2) * q * (q - 1) * 2 ^ (q - 2) * M * (1 + Real.sqrt M ^ (q - 2))) *
        (regNorm 1 X0 ^ q + 1) := by
  let X : ℕ → RademacherSpace N d → H := fun m ω ↦
    X0 + ∑ j ∈ Finset.range m, ∑ i : Fin d, rademacherSign j i ω • a j ω i
  let L : ℝ := (1 / 2) * q * (q - 1) * 2 ^ (q - 2) * M * (1 + Real.sqrt M ^ (q - 2))
  have h2q : 0 ≤ (2 : ℝ) ^ (q - 2) := Real.rpow_nonneg (by norm_num) _
  have hsM : 0 ≤ Real.sqrt M ^ (q - 2) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (by linarith)) (by linarith)) h2q) hM) (by linarith)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1LN : 0 ≤ 1 + L / N := add_nonneg zero_le_one (div_nonneg hL hN0.le)
  have hind : ∀ m ≤ k, ∫ ω, regNorm 1 (X m ω) ^ q ∂(rademacherMeasure N d) + 1 ≤
      (1 + L / N) ^ m * (regNorm 1 X0 ^ q + 1) := by
    intro m hm; induction m with
    | zero =>
      simp only [X, Finset.range_zero, Finset.sum_empty, add_zero, integral_const, probReal_univ,
        one_smul, pow_zero, one_mul, le_refl]
    | succ j ih =>
      have hj_k : j < k := hm
      have hj_N : j < N := lt_of_lt_of_le hj_k hk
      let h_step : RademacherSpace N d → H := fun ω ↦ ∑ i : Fin d, rademacherSign j i ω • a j ω i
      have hX_succ : ∀ ω, X (j + 1) ω = X j ω + h_step ω := fun ω ↦ by
        simp only [X, h_step, Finset.sum_range_succ]; abel
      have hX_pref : ∀ ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → X j ω₁ = X j ω₂ := fun ω₁ ω₂ hω ↦ by
        dsimp only [X]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hij : i < j := Finset.mem_range.mp hi
        rw [rademacherSign_eq_of_prefixEq hij l hω, ha i l _ _ (rademacherPrefixEq_mono hij.le hω)]
      have h_lin_zero : ∫ ω, inner ℝ ((q * regNorm 1 (X j ω) ^ (q - 2)) • X j ω) (h_step ω)
          ∂(rademacherMeasure N d) = 0 := by
        simp_rw [h_step, inner_sum, inner_smul_right]
        rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hf_pref : ∀ ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ →
            inner ℝ ((q * regNorm 1 (X j ω₁) ^ (q - 2)) • X j ω₁) (a j ω₁ i) =
            inner ℝ ((q * regNorm 1 (X j ω₂) ^ (q - 2)) • X j ω₂) (a j ω₂ i) :=
          fun ω₁ ω₂ hω ↦ by rw [hX_pref ω₁ ω₂ hω, ha j i ω₁ ω₂ hω]
        simp_rw [show ∀ ω, rademacherSign j i ω *
              inner ℝ ((q * regNorm 1 (X j ω) ^ (q - 2)) • X j ω) (a j ω i) =
            inner ℝ ((q * regNorm 1 (X j ω) ^ (q - 2)) • X j ω) (a j ω i) *
              (if (ω ⟨j, hj_N⟩) i = true then (1 : ℝ) else -1) from fun ω ↦ by
            rw [mul_comm, rademacherSign_of_lt hj_N]]
        rw [rademacher_step_integral_factor hj_N hf_pref
          (fun σ : Fin d → Bool ↦ if σ i = true then (1 : ℝ) else -1),
          sum_sign_bool_eq_zero i, mul_zero, mul_zero]
      have hquad_pt : ∀ ω, (1 / 2) * q * (q - 1) *
            (regNorm 1 (X j ω) + ‖h_step ω‖) ^ (q - 2) * ‖h_step ω‖ ^ 2 ≤
          (L / N) * (regNorm 1 (X j ω) ^ q + 1) := fun ω ↦ by
        have hsq_N : ‖h_step ω‖ ^ 2 ≤ M / N := hstep_sq j hj_k ω
        have hrpow_h : ‖h_step ω‖ ^ (q - 2) ≤ Real.sqrt M ^ (q - 2) :=
          Real.rpow_le_rpow (norm_nonneg _)
            (Real.le_sqrt_of_sq_le (hsq_N.trans (div_le_self hM hN1))) (by linarith)
        have hrpow_x : regNorm 1 (X j ω) ^ (q - 2) ≤ regNorm 1 (X j ω) ^ q :=
          Real.rpow_le_rpow_of_exponent_le (le_regNorm_self 1 _) (by linarith)
        have hVx : 0 ≤ regNorm 1 (X j ω) ^ q := Real.rpow_nonneg (regNorm_nonneg 1 _) _
        have hbase : (regNorm 1 (X j ω) + ‖h_step ω‖) ^ (q - 2) ≤
            2 ^ (q - 2) * ((1 + Real.sqrt M ^ (q - 2)) * (regNorm 1 (X j ω) ^ q + 1)) :=
          (add_rpow_le_two_mul (regNorm_nonneg 1 _) (norm_nonneg _) (by linarith)).trans
            (mul_le_mul_of_nonneg_left (by nlinarith) h2q)
        have hcoef : 0 ≤ (1 / 2) * q * (q - 1) :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        calc (1 / 2) * q * (q - 1) * (regNorm 1 (X j ω) + ‖h_step ω‖) ^ (q - 2) * ‖h_step ω‖ ^ 2
            ≤ ((1 / 2) * q * (q - 1) * (2 ^ (q - 2) *
                ((1 + Real.sqrt M ^ (q - 2)) * (regNorm 1 (X j ω) ^ q + 1)))) * (M / N) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbase hcoef) hsq_N (sq_nonneg _)
                (mul_nonneg hcoef (mul_nonneg h2q (mul_nonneg (by linarith) (by linarith))))
          _ = (L / N) * (regNorm 1 (X j ω) ^ q + 1) := by dsimp only [L]; ring
      have hint_step : ∫ ω, regNorm 1 (X (j + 1) ω) ^ q ∂(rademacherMeasure N d) ≤
          ∫ ω, regNorm 1 (X j ω) ^ q ∂(rademacherMeasure N d) +
            (L / N) * (∫ ω, regNorm 1 (X j ω) ^ q ∂(rademacherMeasure N d) + 1) := by
        calc ∫ ω, regNorm 1 (X (j + 1) ω) ^ q ∂(rademacherMeasure N d)
            ≤ ∫ ω, (regNorm 1 (X j ω) ^ q +
                  inner ℝ ((q * regNorm 1 (X j ω) ^ (q - 2)) • X j ω) (h_step ω) +
                  (L / N) * (regNorm 1 (X j ω) ^ q + 1)) ∂(rademacherMeasure N d) :=
              integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (regNorm_nonneg 1 _) _)
                (.of_finite) (Filter.Eventually.of_forall fun ω ↦ by
                  dsimp only; rw [hX_succ]
                  exact (regNorm_one_add_rpow_step_le hq (X j ω) (h_step ω)).trans
                    (add_le_add le_rfl (hquad_pt ω)))
          _ = (∫ ω, regNorm 1 (X j ω) ^ q ∂(rademacherMeasure N d) +
                  ∫ ω, inner ℝ ((q * regNorm 1 (X j ω) ^ (q - 2)) • X j ω) (h_step ω)
                    ∂(rademacherMeasure N d)) +
                (L / N) * ∫ ω, (regNorm 1 (X j ω) ^ q + 1) ∂(rademacherMeasure N d) := by
              rw [integral_add (.of_finite) (.of_finite), integral_add (.of_finite) (.of_finite),
                integral_const_mul]
          _ = ∫ ω, regNorm 1 (X j ω) ^ q ∂(rademacherMeasure N d) +
                (L / N) * (∫ ω, regNorm 1 (X j ω) ^ q ∂(rademacherMeasure N d) + 1) := by
              rw [h_lin_zero, add_zero, integral_add (.of_finite) (.of_finite), integral_const]
              simp [probReal_univ]
      calc ∫ ω, regNorm 1 (X (j + 1) ω) ^ q ∂(rademacherMeasure N d) + 1
          ≤ (1 + L / N) * (∫ ω, regNorm 1 (X j ω) ^ q ∂(rademacherMeasure N d) + 1) := by linarith
        _ ≤ (1 + L / N) * ((1 + L / N) ^ j * (regNorm 1 X0 ^ q + 1)) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hj_k)) h1LN
        _ = (1 + L / N) ^ (j + 1) * (regNorm 1 X0 ^ q + 1) := by rw [pow_succ']; ring
  have hnorm_le : ∫ ω, ‖X k ω‖ ^ q ∂(rademacherMeasure N d) ≤
      ∫ ω, regNorm 1 (X k ω) ^ q ∂(rademacherMeasure N d) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (.of_finite) (Filter.Eventually.of_forall fun ω ↦
        Real.rpow_le_rpow (norm_nonneg _) (norm_le_regNorm 1 _) (by linarith))
  have hexp_le : (1 + L / N) ^ k ≤ Real.exp L := by
    have hk_le : (k : ℝ) * (L / N) ≤ L := by
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
      calc (k : ℝ) * (L / N) ≤ N * (L / N) :=
            mul_le_mul_of_nonneg_right hk' (div_nonneg hL hN0.le)
        _ = L := by field_simp [hN0.ne']
    exact (pow_le_pow_left₀ h1LN (by linarith [Real.add_one_le_exp (L / N)]) k).trans
      ((Real.exp_natCast_mul k (L / N)).symm.trans_le (Real.exp_le_exp.mpr hk_le))
  calc ∫ ω, ‖X k ω‖ ^ q ∂(rademacherMeasure N d)
      ≤ ∫ ω, regNorm 1 (X k ω) ^ q ∂(rademacherMeasure N d) + 1 := by linarith
    _ ≤ (1 + L / N) ^ k * (regNorm 1 X0 ^ q + 1) := hind k le_rfl
    _ ≤ Real.exp L * (regNorm 1 X0 ^ q + 1) := mul_le_mul_of_nonneg_right hexp_le
        (add_nonneg (Real.rpow_nonneg (regNorm_nonneg 1 _) _) zero_le_one)

private lemma heatWalkM_decomp_lt {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) {k : ℕ} (hk : k ≤ N)
    (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkM F T N k x ω =
      heatExt F T x +
        (∑ j ∈ Finset.range k, ∑ m : Fin d,
          rademacherSign j m ω • heatWalkA F T N j x ω m) +
        ∑ j ∈ Finset.range k, heatWalkRem F T N j x ω := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [heatWalkM_step_eq F T N j x ω, ih (Nat.le_of_lt hk),
      Finset.sum_range_succ, Finset.sum_range_succ]; abel

private lemma integral_add_rpow_le_two {N d : ℕ}
    {f g : RademacherSpace N d → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) :
    ∫ ω, (f ω + g ω) ^ q ∂(rademacherMeasure N d) ≤
      2 ^ q * (∫ ω, (f ω) ^ q ∂(rademacherMeasure N d) +
        ∫ ω, (g ω) ^ q ∂(rademacherMeasure N d)) := by
  calc ∫ ω, (f ω + g ω) ^ q ∂(rademacherMeasure N d)
      ≤ ∫ ω, 2 ^ q * ((f ω) ^ q + (g ω) ^ q) ∂(rademacherMeasure N d) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦
          Real.rpow_nonneg (add_nonneg (hf0 ω) (hg0 ω)) q) (.of_finite)
          (Filter.Eventually.of_forall fun ω ↦ add_rpow_le_two_mul (hf0 ω) (hg0 ω) hq)
    _ = 2 ^ q * (∫ ω, (f ω) ^ q ∂(rademacherMeasure N d) +
          ∫ ω, (g ω) ^ q ∂(rademacherMeasure N d)) := by
        rw [integral_const_mul, integral_add (.of_finite) (.of_finite)]

private lemma integral_add_const_rpow_le {N d : ℕ}
    {f : RademacherSpace N d → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    {q : ℝ} (hq : 0 ≤ q) (M : ℝ) (hM : 0 ≤ M) :
    ∫ ω, (f ω + M) ^ q ∂(rademacherMeasure N d) ≤
      2 ^ q * (∫ ω, (f ω) ^ q ∂(rademacherMeasure N d) + M ^ q) := by
  simpa [integral_const, probReal_univ] using
    integral_add_rpow_le_two (N := N) (d := d) hq hf0 (fun _ ↦ hM)

private lemma probability_rpow_le_of_le_ge_two {N d : ℕ}
    {f : RademacherSpace N d → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) {r q : ℝ} (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    ∫ ω, (f ω) ^ r ∂(rademacherMeasure N d) ≤ 1 + ∫ ω, (f ω) ^ q ∂(rademacherMeasure N d) := by
  have hpt : ∀ ω, (f ω) ^ r ≤ 1 + (f ω) ^ q := fun ω ↦ by
    by_cases h1 : f ω ≤ 1
    · linarith [Real.rpow_le_one (hf0 ω) h1 hr0, Real.rpow_nonneg (hf0 ω) q]
    · linarith [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hrq]
  calc ∫ ω, (f ω) ^ r ∂(rademacherMeasure N d)
      ≤ ∫ ω, (1 + (f ω) ^ q) ∂(rademacherMeasure N d) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf0 ω) r)
          (.of_finite) (Filter.Eventually.of_forall hpt)
    _ = 1 + ∫ ω, (f ω) ^ q ∂(rademacherMeasure N d) := by
        rw [integral_add (.of_finite) (.of_finite), integral_const]; simp [probReal_univ]

private lemma heatWalk_uniform_moment_bounds {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    {T : ℝ} (hT : 0 ≤ T) {q : ℝ} (hq : 2 ≤ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N k : ℕ}, 1 ≤ N → k ≤ N →
      ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ ω, ‖heatWalkM F T N k x ω‖ ^ q ∂(rademacherMeasure N d) ≤ B ∧
        ∫ ω, ‖heatWalkN Φ F T N k x ω‖ ^ q ∂(rademacherMeasure N d) ≤ B := by
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := norm_heatWalkRem_le F
  set S₀ : ℝ := (SchwartzMap.seminorm ℝ 0 0) F
  set SA : ℝ := ∑ i : Fin d, (SchwartzMap.seminorm ℝ 0 0)
    (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
  have hS₀ : 0 ≤ S₀ := apply_nonneg _ _
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  set MA : ℝ := 2 * T * SA ^ 2
  set LA : ℝ := (1 / 2) * q * (q - 1) * 2 ^ (q - 2) * MA * (1 + Real.sqrt MA ^ (q - 2))
  set MN : ℝ := 2 * ((d : ℝ) * ‖Φ‖ * SA) ^ 2 * T
  set LN : ℝ := (1 / 2) * q * (q - 1) * 2 ^ (q - 2) * MN * (1 + Real.sqrt MN ^ (q - 2))
  set BM : ℝ := 2 ^ q * (Real.exp LA * ((S₀ + 1) ^ q + 1) + (Crem * T) ^ q)
  set BN : ℝ := 2 * Real.exp LN
  refine ⟨max BM BN, by positivity, fun {N k} hN hk x ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · have hstep_A : ∀ j < k, ∀ ω,
        ‖∑ m : Fin d, rademacherSign j m ω • heatWalkA F T N j x ω m‖ ^ 2 ≤ MA / N :=
      fun j _ ω ↦ ((pow_le_pow_left₀ (norm_nonneg _) (norm_heatWalkA_sum_le F T N j x ω) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp only [MA]; ring))
    have hM_mart : ∫ ω, ‖heatExt F T x + ∑ j ∈ Finset.range k, ∑ m : Fin d,
            rademacherSign j m ω • heatWalkA F T N j x ω m‖ ^ q ∂(rademacherMeasure N d) ≤
          Real.exp LA * ((S₀ + 1) ^ q + 1) :=
      (rademacher_hilbert_rpow_moment_bound (heatExt F T x) (fun j ω m ↦ heatWalkA F T N j x ω m)
        (fun j m ω₁ ω₂ hω ↦ heatWalkA_prefixEq F T N j x m hω) hq hN k hk (by positivity)
        hstep_A).trans (mul_le_mul_of_nonneg_left (add_le_add
          (Real.rpow_le_rpow (regNorm_nonneg 1 _) ((regNorm_le_norm_add zero_le_one _).trans
            (add_le_add (norm_heatExt_le_seminorm F T x) le_rfl)) (by linarith)) le_rfl)
          (Real.exp_nonneg _))
    have hrem_sum : ∀ ω, ‖∑ j ∈ Finset.range k, heatWalkRem F T N j x ω‖ ≤ Crem * T := fun ω ↦
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦
        hCrem hT (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) x ω).trans (by
          have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hk' (by positivity)).trans_eq
            (by field_simp [hN0.ne'])))
    have hM_bound : ∫ ω, ‖heatWalkM F T N k x ω‖ ^ q ∂(rademacherMeasure N d) ≤ BM :=
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity) (.of_finite)
        (Filter.Eventually.of_forall fun ω ↦ Real.rpow_le_rpow (norm_nonneg _) (by
          rw [heatWalkM_decomp_lt F T N hk x ω]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (hrem_sum ω))) (by linarith))).trans <|
        (integral_add_const_rpow_le (fun _ ↦ norm_nonneg _) (by linarith) (Crem * T)
          (by positivity)).trans <| mul_le_mul_of_nonneg_left (add_le_add hM_mart le_rfl)
            (by positivity)
    exact hM_bound.trans (le_max_left _ _)
  · have hstep_N : ∀ j < k, ∀ ω,
        ‖∑ m : Fin d, rademacherSign j m ω • Φ (heatWalkA F T N j x ω) m‖ ^ 2 ≤ MN / N :=
      fun j _ ω ↦ ((pow_le_pow_left₀ (norm_nonneg _)
        (norm_heatWalkTransform_sum_le Φ F T N j x ω) 2).trans_eq (by
          rw [show ((d : ℝ) * ‖Φ‖ * Real.sqrt (2 * (T / N)) * SA) ^ 2 =
            ((d : ℝ) * ‖Φ‖ * SA) ^ 2 * Real.sqrt (2 * (T / N)) ^ 2 by ring,
            Real.sq_sqrt (by positivity)]; dsimp only [MN]; ring))
    have hN_mart : ∫ ω, ‖heatWalkN Φ F T N k x ω‖ ^ q ∂(rademacherMeasure N d) ≤ BN := by
      have h1 := rademacher_hilbert_rpow_moment_bound (0 : H)
        (fun j ω m ↦ Φ (heatWalkA F T N j x ω) m)
        (fun j m ω₁ ω₂ hω ↦ heatWalkTransform_prefixEq Φ F T N j x m hω)
        hq hN k hk (by positivity) hstep_N
      simp_rw [show ∀ ω, heatWalkN Φ F T N k x ω = 0 + ∑ j ∈ Finset.range k, ∑ m : Fin d,
        rademacherSign j m ω • Φ (heatWalkA F T N j x ω) m from fun ω ↦ by
          rw [zero_add, heatWalkN_eq_sum]]
      refine h1.trans_eq ?_; rw [regNorm_zero zero_le_one, Real.one_rpow]; dsimp only [BN]; ring
    exact hN_mart.trans (le_max_right _ _)

private lemma integrable_ball_of_continuous {d : ℕ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball 0 R) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

private lemma continuous_rademacher_integral {d N : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → RademacherSpace N d → ℝ}
    (hg : ∀ ω, Continuous (fun x ↦ g x ω)) :
    Continuous fun x ↦ ∫ ω, g x ω ∂(rademacherMeasure N d) := by
  rw [show (fun x ↦ ∫ ω, g x ω ∂(rademacherMeasure N d)) =
      fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} • g x ω from by
    ext x; rw [integral_fintype .of_finite]]
  exact continuous_multiset_sum Finset.univ.val fun ω _ ↦
    (continuous_const (y := (rademacherMeasure N d).real {ω})).smul (hg ω)

private theorem integrable_heatWalkN_ball {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N : ℕ) {p : ℝ} (hp : 2 ≤ p) (R : ℝ) :
    Integrable (fun x ↦ ∫ ω, ‖heatWalkN Φ F T N N x ω‖ ^ p ∂(rademacherMeasure N d))
      (volume.restrict (Metric.ball 0 R)) :=
  integrable_ball_of_continuous <| continuous_rademacher_integral fun ω ↦
    (continuous_heatWalkN Φ F T N N ω).norm.rpow_const fun _ ↦ Or.inr (by linarith)

private theorem integrable_heatWalkM_ball {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) {p : ℝ} (hp : 2 ≤ p) (ε R : ℝ) :
    Integrable (fun x ↦ ∫ ω, (‖heatWalkM F T N N x ω‖ + ε) ^ p ∂(rademacherMeasure N d))
      (volume.restrict (Metric.ball 0 R)) :=
  integrable_ball_of_continuous <| continuous_rademacher_integral fun ω ↦
    ((continuous_heatWalkM F T N N ω).norm.add continuous_const).rpow_const
      fun _ ↦ Or.inr (by linarith)

private theorem integrable_heatWalkM0_ball {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (T : ℝ) (N : ℕ) {p : ℝ} (hp : 2 ≤ p) (ε R : ℝ) :
    Integrable
      (fun x ↦ ∫ ω, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d))
      (volume.restrict (Metric.ball 0 R)) :=
  integrable_ball_of_continuous <| continuous_rademacher_integral fun ω ↦
    ((continuous_heatWalkM F T N 0 ω).norm.add continuous_const).rpow_const
      fun _ ↦ Or.inr (by linarith)

private theorem integrable_heatWalk_quad_ball {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) {p : ℝ} (hp : 2 ≤ p) (ε R : ℝ) :
    Integrable (fun x ↦ ∫ ω,
        (‖heatWalkM F T N k x ω‖ + ‖heatWalkN Φ F T N k x ω‖ + 2 * ε) ^ (p - 2) *
          (2 * ‖∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m‖ *
              ‖heatWalkRem F T N k x ω‖ + ‖heatWalkRem F T N k x ω‖ ^ 2)
        ∂(rademacherMeasure N d)) (volume.restrict (Metric.ball 0 R)) := by
  refine integrable_ball_of_continuous <| continuous_rademacher_integral fun ω ↦ ?_
  refine Continuous.mul ?_ ?_
  · exact (((continuous_heatWalkM F T N k ω).norm.add
      (continuous_heatWalkN Φ F T N k ω).norm).add continuous_const).rpow_const
      fun _ ↦ Or.inr (by linarith)
  · refine Continuous.add (Continuous.mul (continuous_const.mul ?_)
      (continuous_heatWalkRem F T N k ω).norm) ((continuous_heatWalkRem F T N k ω).norm.pow 2)
    exact (continuous_multiset_sum (Finset.univ : Finset (Fin d)).val fun m _ ↦
      (continuous_heatWalkA F T N k ω m).const_smul (rademacherSign k m ω)).norm

private theorem integrable_heatWalk_cubic_ball {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (N k : ℕ) (p R : ℝ) :
    Integrable (fun x ↦ ∫ ω,
        (1 + ‖heatWalkM F T N k x ω‖ + ‖heatWalkN Φ F T N k x ω‖ +
            ‖heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω‖ +
            ‖heatWalkN Φ F T N (k + 1) x ω - heatWalkN Φ F T N k x ω‖) ^ max (p - 3) 0 *
          (‖heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω‖ +
            ‖heatWalkN Φ F T N (k + 1) x ω - heatWalkN Φ F T N k x ω‖) ^ 3
        ∂(rademacherMeasure N d)) (volume.restrict (Metric.ball 0 R)) := by
  refine integrable_ball_of_continuous <| continuous_rademacher_integral fun ω ↦ ?_
  refine Continuous.mul ?_ ?_
  · exact (((((continuous_const.add (continuous_heatWalkM F T N k ω).norm).add
      (continuous_heatWalkN Φ F T N k ω).norm).add
      ((continuous_heatWalkM F T N (k + 1) ω).sub
        (continuous_heatWalkM F T N k ω)).norm).add
      ((continuous_heatWalkN Φ F T N (k + 1) ω).sub
        (continuous_heatWalkN Φ F T N k ω)).norm)).rpow_const fun _ ↦ Or.inr (le_max_right _ _)
  · exact (((continuous_heatWalkM F T N (k + 1) ω).sub
      (continuous_heatWalkM F T N k ω)).norm.add
      ((continuous_heatWalkN Φ F T N (k + 1) ω).sub
        (continuous_heatWalkN Φ F T N k ω)).norm).pow 3

private lemma sum_moment_bound {d N k : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (T : ℝ) (r q B M : ℝ) (hr0 : 0 ≤ r) (hrq : r ≤ q) (hM : 0 ≤ M)
    (hB : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ ω, ‖heatWalkM F T N k x ω‖ ^ q ∂(rademacherMeasure N d) ≤ B ∧
      ∫ ω, ‖heatWalkN Φ F T N k x ω‖ ^ q ∂(rademacherMeasure N d) ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (‖heatWalkM F T N k x ω‖ + ‖heatWalkN Φ F T N k x ω‖ + M) ^ r
      ∂(rademacherMeasure N d) ≤ 2 ^ r * (2 ^ r * ((1 + B) + (1 + B)) + M ^ r) := by
  let fM : RademacherSpace N d → ℝ := fun ω ↦ ‖heatWalkM F T N k x ω‖
  let fN : RademacherSpace N d → ℝ := fun ω ↦ ‖heatWalkN Φ F T N k x ω‖
  have h1 := integral_add_const_rpow_le (f := fun ω ↦ fM ω + fN ω)
    (fun ω ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hr0 M hM
  have h2 := integral_add_rpow_le_two (N := N) (d := d) (f := fM) (g := fN) hr0
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hM_le := (probability_rpow_le_of_le_ge_two (f := fM) (fun _ ↦ norm_nonneg _) hr0 hrq).trans
    (add_le_add le_rfl (hB x).1)
  have hN_le := (probability_rpow_le_of_le_ge_two (f := fN) (fun _ ↦ norm_nonneg _) hr0 hrq).trans
    (add_le_add le_rfl (hB x).2)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add hM_le hN_le) (by positivity : (0 : ℝ) ≤ 2 ^ r)
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add (h2.trans h3) (le_refl (M ^ r)))
    (by positivity))

private lemma setIntegral_ball_le_of_omega_bound {d N : ℕ} (R : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → RademacherSpace N d → ℝ}
    {M : ℝ} (hg_nn : ∀ x ω, 0 ≤ g x ω)
    (hg_le : ∀ x : EuclideanSpace ℝ (Fin d), ∫ ω, g x ω ∂(rademacherMeasure N d) ≤ M) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ ω, g x ω ∂(rademacherMeasure N d) ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal * M := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∫ ω, g x ω ∂(rademacherMeasure N d)
      ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, M := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x ↦ integral_nonneg fun ω ↦ hg_nn x ω)
          (integrable_const M) (Filter.Eventually.of_forall hg_le)
    _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal * M := by
        rw [setIntegral_const, smul_eq_mul]; rfl

/-- Burkholder inequality for the backward heat-extension and subordinated Rademacher
martingales on `Metric.ball 0 R`, with explicit error vanishing as `N → ∞`. -/
theorem integral_burkholder_heatWalk_ball_le {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : (Fin d → H) →L[ℝ] (Fin d → H))
    (hΦ : ∀ v : Fin d → H, ∑ m : Fin d, ‖Φ v m‖ ^ 2 ≤ ∑ m : Fin d, ‖v m‖ ^ 2)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    {p ε T : ℝ} (R : ℝ) (hp : 2 ≤ p) (hε : 0 < ε) (hT : 0 < T) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ ⦃N : ℕ⦄, 1 ≤ N →
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ ω, ‖heatWalkN Φ F T N N x ω‖ ^ p ∂(rademacherMeasure N d) ≤
          (p - 1) ^ p *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
              ∫ ω, (‖heatWalkM F T N N x ω‖ + ε) ^ p ∂(rademacherMeasure N d)) +
            burkholderAlpha p * ε *
              (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
                ∫ ω, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d)) +
            err N := by
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := norm_heatWalkRem_le F
  set q : ℝ := max p 3
  have hqp : p ≤ q := le_max_left p 3
  obtain ⟨B, _, hB⟩ := heatWalk_uniform_moment_bounds Φ F hT.le (le_trans hp hqp)
  set SA : ℝ := ∑ i : Fin d, (SchwartzMap.seminorm ℝ 0 0)
    (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
  obtain ⟨C, hC, hstep⟩ := burkholderPotentialReg_step_le (E := H) hp hε
  set volR : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
  set c_quad : ℝ := 1 / 2 * burkholderAlpha p * p * (p - 1)
  have hc_quad : 0 ≤ c_quad := by
    have ha := burkholderAlpha_nonneg (by linarith : 1 ≤ p)
    have hp1 : 0 ≤ p - 1 := by linarith
    positivity
  set M_quad_mom : ℝ := 2 ^ (p - 2) * (2 ^ (p - 2) * ((1 + B) + (1 + B)) + (2 * ε) ^ (p - 2))
  set M_step1 : ℝ := (SA + (d : ℝ) * ‖Φ‖ * SA) * Real.sqrt (2 * T) + Crem * T
  have hM_step1 : 0 ≤ M_step1 := by
    have hSA : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _; positivity
  set e_cub : ℝ := max (p - 3) 0
  have he_cub : 0 ≤ e_cub := le_max_right _ _
  have he_cub_le : e_cub ≤ q := max_le (by linarith [hqp]) (by linarith)
  set M_cub_mom : ℝ := 2 ^ e_cub * (2 ^ e_cub * ((1 + B) + (1 + B)) + (1 + M_step1) ^ e_cub)
  set C_err : ℝ := volR * (c_quad * M_quad_mom *
      (2 * Real.sqrt (2 * T) * SA * Crem * T + Crem ^ 2 * T ^ 2) + C * M_cub_mom * M_step1 ^ 3)
  refine ⟨fun N : ℕ ↦ C_err / Real.sqrt (N : ℝ), ?_, ?_⟩
  · simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  · intro N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
    have hburk := integral_burkholder_rademacherWalk_le_of
      (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) hp hε hstep
      (heatWalkM F T N) (heatWalkN Φ F T N) (heatWalkA F T N)
      (fun k x ω m ↦ Φ (heatWalkA F T N k x ω) m) (heatWalkRem F T N)
      (fun x ω ↦ heatWalkN_zero Φ F T N x ω) (fun k _ x ω ↦ heatWalkM_step_eq F T N k x ω)
      (fun k _ x ω ↦ heatWalkN_succ Φ F T N k x ω)
      (fun k _ x ω₁ ω₂ hω ↦ heatWalkM_prefixEq F T N k x hω)
      (fun k _ x ω₁ ω₂ hω ↦ heatWalkN_prefixEq Φ F T N k x hω)
      (fun k _ x m ω₁ ω₂ hω ↦ heatWalkA_prefixEq F T N k x m hω)
      (fun k _ x m ω₁ ω₂ hω ↦ heatWalkTransform_prefixEq Φ F T N k x m hω)
      (fun k hk x g hg ↦ heatWalkRem_orthogonal F T N hk x g hg)
      (fun k _ x ω ↦ heatWalk_subordination Φ hΦ F T N k x ω)
      (integrable_heatWalkN_ball Φ F T N hp R) (integrable_heatWalkM_ball F T N hp ε R)
      (integrable_heatWalkM0_ball F T N hp ε R)
      (fun k _ ↦ integrable_heatWalk_quad_ball Φ F T N k hp ε R)
      (fun k _ ↦ integrable_heatWalk_cubic_ball Φ F T N k p R)
    have hsq_eq : Real.sqrt (2 * (T / N)) = Real.sqrt (2 * T) / Real.sqrt (N : ℝ) := by
      rw [mul_div_assoc', Real.sqrt_div (by positivity)]
    have hNle : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hN0.le)
    let stepSum : ℕ → EuclideanSpace ℝ (Fin d) → RademacherSpace N d → ℝ := fun k x ω ↦
      ‖heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω‖ +
        ‖heatWalkN Φ F T N (k + 1) x ω - heatWalkN Φ F T N k x ω‖
    let qTerm : ℕ → EuclideanSpace ℝ (Fin d) → RademacherSpace N d → ℝ := fun k x ω ↦
      (‖heatWalkM F T N k x ω‖ + ‖heatWalkN Φ F T N k x ω‖ + 2 * ε) ^ (p - 2) *
        (2 * ‖∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m‖ *
            ‖heatWalkRem F T N k x ω‖ + ‖heatWalkRem F T N k x ω‖ ^ 2)
    let cTerm : ℕ → EuclideanSpace ℝ (Fin d) → RademacherSpace N d → ℝ := fun k x ω ↦
      (1 + ‖heatWalkM F T N k x ω‖ + ‖heatWalkN Φ F T N k x ω‖ +
          ‖heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω‖ +
          ‖heatWalkN Φ F T N (k + 1) x ω - heatWalkN Φ F T N k x ω‖) ^ e_cub *
        stepSum k x ω ^ 3
    have hquad_k : ∀ k ∈ Finset.range N,
        c_quad * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          ∫ ω, qTerm k x ω ∂(rademacherMeasure N d) ≤
        volR * (c_quad * M_quad_mom *
          (2 * Real.sqrt (2 * T) * SA * Crem * T + Crem ^ 2 * T ^ 2)) /
            ((N : ℝ) * Real.sqrt (N : ℝ)) := by
      intro k hk_mem; have hk : k < N := Finset.mem_range.mp hk_mem
      have hfactor : ∀ x ω, 2 * ‖∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m‖ *
            ‖heatWalkRem F T N k x ω‖ + ‖heatWalkRem F T N k x ω‖ ^ 2 ≤
          (2 * Real.sqrt (2 * T) * SA * Crem * T + Crem ^ 2 * T ^ 2) /
            ((N : ℝ) * Real.sqrt (N : ℝ)) := fun x ω ↦ by
        have h1 : 2 * ‖∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m‖ *
              ‖heatWalkRem F T N k x ω‖ ≤
            2 * Real.sqrt (2 * T) * SA * Crem * T / ((N : ℝ) * Real.sqrt (N : ℝ)) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (norm_heatWalkA_sum_le F T N k x ω)
              (by positivity))
            (hCrem hT.le hk x ω) (norm_nonneg _) (by positivity)).trans_eq (by rw [hsq_eq]; ring)
        have hNsq : (N : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have h2 : ‖heatWalkRem F T N k x ω‖ ^ 2 ≤
            Crem ^ 2 * T ^ 2 / ((N : ℝ) * Real.sqrt (N : ℝ)) :=
          ((pow_le_pow_left₀ (norm_nonneg _) (hCrem hT.le hk x ω) 2).trans_eq (by ring)).trans
            (div_le_div_of_nonneg_left (by positivity) (mul_pos hN0 hsqrtN_pos) hNsq)
        rw [add_div]; exact add_le_add h1 h2
      have hx_bound : ∀ x, ∫ ω, qTerm k x ω ∂(rademacherMeasure N d) ≤ M_quad_mom *
          ((2 * Real.sqrt (2 * T) * SA * Crem * T + Crem ^ 2 * T ^ 2) /
            ((N : ℝ) * Real.sqrt (N : ℝ))) := fun x ↦
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity) (.of_finite)
          (Filter.Eventually.of_forall fun ω ↦
            mul_le_mul_of_nonneg_left (hfactor x ω) (by positivity))).trans <|
          (integral_mul_const _ _).trans_le <| mul_le_mul_of_nonneg_right
            (sum_moment_bound Φ F T (p - 2) q B (2 * ε) (by linarith) (by linarith [hqp])
              (by positivity) (fun y ↦ hB hN hk.le y) x) (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (setIntegral_ball_le_of_omega_bound R (fun _ _ ↦ by positivity) hx_bound)
        hc_quad).trans_eq (by ring)
    have hcubic_k : ∀ k ∈ Finset.range N,
        C * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          ∫ ω, cTerm k x ω ∂(rademacherMeasure N d) ≤
        volR * (C * M_cub_mom * M_step1 ^ 3) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
      intro k hk_mem; have hk : k < N := Finset.mem_range.mp hk_mem
      have hstep_norm_le : ∀ x ω, stepSum k x ω ≤ M_step1 / Real.sqrt (N : ℝ) := fun x ω ↦ by
        have hM_diff : ‖heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω‖ ≤
            Real.sqrt (2 * (T / N)) * SA + Crem * (T / N) := by
          rw [show heatWalkM F T N (k + 1) x ω - heatWalkM F T N k x ω =
            (∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m) +
              heatWalkRem F T N k x ω from by rw [heatWalkM_step_eq F T N k x ω]; abel]
          exact (norm_add_le _ _).trans
            (add_le_add (norm_heatWalkA_sum_le F T N k x ω) (hCrem hT.le hk x ω))
        have hN_diff : ‖heatWalkN Φ F T N (k + 1) x ω - heatWalkN Φ F T N k x ω‖ ≤
            (d : ℝ) * ‖Φ‖ * Real.sqrt (2 * (T / N)) * SA := by
          rw [show heatWalkN Φ F T N (k + 1) x ω - heatWalkN Φ F T N k x ω =
            ∑ m : Fin d, rademacherSign k m ω • Φ (heatWalkA F T N k x ω) m from by
              rw [heatWalkN_succ]; abel]
          exact norm_heatWalkTransform_sum_le Φ F T N k x ω
        have hTN_le : T / N ≤ T / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_left hT.le hsqrtN_pos hNle
        calc stepSum k x ω ≤ (SA + (d : ℝ) * ‖Φ‖ * SA) * Real.sqrt (2 * (T / N)) + Crem * (T / N) :=
              (add_le_add hM_diff hN_diff).trans_eq (by ring)
          _ ≤ (SA + (d : ℝ) * ‖Φ‖ * SA) * (Real.sqrt (2 * T) / Real.sqrt (N : ℝ)) +
                Crem * (T / Real.sqrt (N : ℝ)) := by gcongr; rw [hsq_eq]
          _ = M_step1 / Real.sqrt (N : ℝ) := by simp only [M_step1]; ring
      have hcube_le : ∀ x ω, stepSum k x ω ^ 3 ≤ M_step1 ^ 3 / ((N : ℝ) * Real.sqrt (N : ℝ)) :=
        fun x ω ↦ (pow_le_pow_left₀ (by positivity) (hstep_norm_le x ω) 3).trans_eq (by
          rw [div_pow, show (Real.sqrt (N : ℝ)) ^ 3 = (Real.sqrt (N : ℝ)) ^ 2 * Real.sqrt (N : ℝ)
            from by ring, Real.sq_sqrt hN0.le])
      have hx_bound : ∀ x, ∫ ω, cTerm k x ω ∂(rademacherMeasure N d) ≤
          M_cub_mom * (M_step1 ^ 3 / ((N : ℝ) * Real.sqrt (N : ℝ))) := fun x ↦
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity) (.of_finite)
          (Filter.Eventually.of_forall fun ω ↦
            mul_le_mul_of_nonneg_left (hcube_le x ω) (by positivity))).trans <|
          (integral_mul_const _ _).trans_le <| mul_le_mul_of_nonneg_right
            ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
              (.of_finite) (Filter.Eventually.of_forall fun ω ↦ Real.rpow_le_rpow (by positivity)
                (by have hM1 := (hstep_norm_le x ω).trans
                      (div_le_self hM_step1 (Real.one_le_sqrt.mpr hN1))
                    dsimp only [stepSum] at hM1; linarith) he_cub)).trans
              (sum_moment_bound Φ F T e_cub q B (1 + M_step1) he_cub he_cub_le
                (by positivity) (fun y ↦ hB hN hk.le y) x)) (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (setIntegral_ball_le_of_omega_bound R (fun _ _ ↦ by positivity) hx_bound) hC).trans_eq
        (by ring)
    have hsum_le : ∑ k ∈ Finset.range N,
        ((c_quad * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ ω, qTerm k x ω ∂(rademacherMeasure N d)) +
          (C * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ ω, cTerm k x ω ∂(rademacherMeasure N d))) ≤ C_err / Real.sqrt (N : ℝ) := by
      refine (Finset.sum_le_sum fun k hk ↦ add_le_add (hquad_k k hk) (hcubic_k k hk)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, C_err]
      field_simp [hN0.ne']
    dsimp only [c_quad, e_cub, qTerm, cTerm, stepSum] at hsum_le
    exact hburk.trans (add_le_add le_rfl hsum_le)

/-! ### Negated-transpose operator and `heatWalkB` -/

/-- Continuous linear negated-transpose operator on `Fin d → EuclideanSpace ℝ (Fin d × ι)`. -/
def negTransposeOp (d : ℕ) (ι : Type*) [Fintype ι] :
    (Fin d → EuclideanSpace ℝ (Fin d × ι)) →L[ℝ] (Fin d → EuclideanSpace ℝ (Fin d × ι)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v m ↦ WithLp.toLp 2 fun q : Fin d × ι ↦ -(v q.1).ofLp (m, q.2)
      map_add' := fun u v ↦ by ext m q; simp only [Pi.add_apply, PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by
        ext m q; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Coordinate evaluation formula for `negTransposeOp`. -/
theorem negTransposeOp_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin d → EuclideanSpace ℝ (Fin d × ι)) (m : Fin d) (q : Fin d × ι) :
    (negTransposeOp d ι v m).ofLp q = -(v q.1).ofLp (m, q.2) := by
  rw [negTransposeOp]; rfl

/-- Exact isometric subordination identity for `negTransposeOp`. -/
theorem negTransposeOp_norm_sq_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin d → EuclideanSpace ℝ (Fin d × ι)) :
    ∑ m : Fin d, ‖negTransposeOp d ι v m‖ ^ 2 = ∑ m : Fin d, ‖v m‖ ^ 2 := by
  have hL : ∀ m : Fin d,
      ‖negTransposeOp d ι v m‖ ^ 2 = ∑ i : Fin d, ∑ l : ι, ((v i).ofLp (m, l)) ^ 2 := fun m ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, negTransposeOp_apply, Fintype.sum_prod_type, neg_sq]
  have hR : ∀ m : Fin d, ‖v m‖ ^ 2 = ∑ i : Fin d, ∑ l : ι, ((v m).ofLp (i, l)) ^ 2 := fun m ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  simp_rw [hL, hR]; rw [Finset.sum_comm]

/-- Negated-transpose gradient increment vector for matrix-valued Schwartz functions. -/
def heatWalkB {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (ω : RademacherSpace N d) (m : Fin d) : EuclideanSpace ℝ (Fin d × ι) :=
  negTransposeOp d ι (heatWalkA F T N k x ω) m

/-- Coordinate evaluation formula for `heatWalkB`. -/
theorem heatWalkB_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (ω : RademacherSpace N d) (m : Fin d) (q : Fin d × ι) :
    (heatWalkB F T N k x ω m).ofLp q =
      -Real.sqrt (2 * (T / N)) *
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single q.1 (1 : ℝ)) F)
          (T - (k : ℝ) * (T / N))
          (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) (m, q.2) := by
  rw [heatWalkB, negTransposeOp_apply, heatWalkA_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]

/-- Exact subordination equality between `heatWalkB` and `heatWalkA`. -/
theorem heatWalkB_subordination {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ^ 2 = ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2 :=
  negTransposeOp_norm_sq_eq (heatWalkA F T N k x ω)

/-- Prefix-measurability of the negated-transpose gradient increment `heatWalkB`. -/
theorem heatWalkB_prefixEq {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (T : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d)
    {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k ω₁ ω₂) :
    heatWalkB F T N k x ω₁ m = heatWalkB F T N k x ω₂ m :=
  heatWalkTransform_prefixEq (negTransposeOp d ι) F T N k x m h

/-- `L^p` membership of the negated-transpose gradient increment `heatWalkB`. -/
theorem memLp_heatWalkB {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) (m : Fin d) {p : ENNReal} (hp : 1 ≤ p) :
    MemLp (fun x ↦ heatWalkB F T N k x ω m) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  memLp_heatWalkTransform (negTransposeOp d ι) F T N k ω m hp

/-- Burkholder inequality on `Metric.ball 0 R` for the negated-transpose operator
`negTransposeOp d ι`. -/
theorem integral_burkholder_heatWalk_negTranspose_ball_le {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    {p ε T : ℝ} (R : ℝ) (hp : 2 ≤ p) (hε : 0 < ε) (hT : 0 < T) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ ⦃N : ℕ⦄, 1 ≤ N →
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ ω, ‖heatWalkN (negTransposeOp d ι) F T N N x ω‖ ^ p ∂(rademacherMeasure N d) ≤
          (p - 1) ^ p *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
              ∫ ω, (‖heatWalkM F T N N x ω‖ + ε) ^ p ∂(rademacherMeasure N d)) +
            burkholderAlpha p * ε *
              (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
                ∫ ω, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d)) +
            err N :=
  integral_burkholder_heatWalk_ball_le (negTransposeOp d ι)
    (fun v ↦ le_of_eq (negTransposeOp_norm_sq_eq v)) F R hp hε hT

end PaperLib.HarmonicAnalysis

end

end
