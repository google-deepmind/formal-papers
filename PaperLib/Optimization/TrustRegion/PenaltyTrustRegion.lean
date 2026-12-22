/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.TrustRegion.PenaltyModel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Penalty Successive Linear Programming: Trust-Region Convergence

Develops global trust-region convergence and two-dimensional examples for Penalty Successive
Linear Programming (PSLP) on `EuclideanSpace ℝ ι`:

1. **Trust-region PSLP iterate sequences and level sets**: `Optimization.IsTrustRegionPSLPSeq`,
   monotonicity of the exact $\ell_1$ penalty along iterates, and compactness/nonemptiness of
   `Optimization.clusterSet`.
2. **Global cluster-point stationarity**:
   `Optimization.forall_mem_clusterSet_isL1PenaltyBoxStationary` and
   `Optimization.forall_mem_clusterSet_isL1PenaltyBoxStationary_of_box`, proving under $C^1$
   smoothness and compact constrained level sets that every cluster point is stationary for
   `l1Penalty` on `feasibleBox l u`.
3. **Two-dimensional examples**: a concrete convergent sequence on `EuclideanSpace ℝ (Fin 2)` and
   a fixed-step SLP oscillation counterexample without merit-ratio acceptance.

## Main definitions

* `Optimization.IsTrustRegionPSLPSeq`: trust-region PSLP iterate sequence `(x, s, d)` with positive
  step radii, LP subproblem minimizers on `trBox`, and merit-ratio step acceptance/radius updates.

## Main results

* `Optimization.antitone_l1Penalty_of_isTrustRegionPSLPSeq`,
  `Optimization.mem_levelSet_of_isTrustRegionPSLPSeq`,
  `Optimization.clusterSet_nonempty_and_isCompact_of_isCompact_levelSet`: monotone exact penalty
  descent, level-set invariance, and nonempty compact cluster-point set inside `feasibleBox l u`.
* `Optimization.forall_mem_clusterSet_isL1PenaltyBoxStationary`,
  `Optimization.forall_mem_clusterSet_isL1PenaltyBoxStationary_of_box`: global cluster-point
  stationarity under $C^1$ smoothness and compact constrained level sets (in particular, on any
  finite box).
* `Optimization.pslp_fin2_positive_witness`, `Optimization.pslp_fin2_seq_witness`,
  `Optimization.pslp_fin2_no_ratio_oscillation`: two-dimensional convergent examples and a
  fixed-step oscillation counterexample.

## References

* T. F. Coleman and C. Hempel, *Computing a trust region step for a penalty function*,
  SIAM J. Sci. Statist. Comput. **11** (1990), 180–201, `doi:10.1137/0911012`.
* A. R. Conn, N. I. M. Gould, and P. L. Toint, *Trust Region Methods*,
  SIAM, Philadelphia, PA, 2000, `doi:10.1137/1.9780898719857`.
* R. Fletcher, *Practical Methods of Optimization*, 2nd ed., Wiley, 2000,
  ISBN 9780471915478, `doi:10.1002/9781118723203`.
* R. Fletcher and S. Leyffer, *Nonlinear programming without a penalty function*,
  Math. Program. **91** (2002), 239–269, `doi:10.1007/s101070100244`.
* Y.-x. Yuan, *Recent advances in trust region algorithms*,
  Math. Program. **151** (2015), 249–281, `doi:10.1007/s10107-015-0893-2`.
* Rahul Ranjan Jha, Anamika Dubey, *Network-Level Optimization for Unbalanced Power Distribution
  System: Approximation and Relaxation*, arXiv:2103.00692 (2021) (source licensed under CC BY
  4.0).

## Tags

trust region, penalty SLP, exact penalty, cluster point, stationarity
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Optimization

/-! ### 1. Global Trust-Region PSLP Convergence -/

section GlobalConvergence

variable {ι κ : Type*} [Fintype κ]

/-- A trust-region PSLP iterate sequence `(x, s, d)` with step radius `s k > 0`, LP subproblem
minimizer `d k ∈ trBox l u (x k) (s k)`, and sufficient-decrease merit-ratio update rule
(`η, β ∈ (0, 1)`). -/
structure IsTrustRegionPSLPSeq (l u : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W η β : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (s : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ ι) : Prop where
  /-- Merit-ratio acceptance threshold `η` is positive. -/
  eta_pos : 0 < η
  /-- Merit-ratio acceptance threshold `η` is strictly less than `1`. -/
  eta_lt_one : η < 1
  /-- Radius contraction factor `β` is positive. -/
  beta_pos : 0 < β
  /-- Radius contraction factor `β` is strictly less than `1`. -/
  beta_lt_one : β < 1
  /-- Every iterate `x k` remains in the feasible box `feasibleBox l u`. -/
  mem_box : ∀ k, x k ∈ feasibleBox l u
  /-- Every trust-region radius `s k` is strictly positive. -/
  radius_pos : ∀ k, 0 < s k
  /-- Every step `d k` lies in the trust-region box `trBox l u (x k) (s k)`. -/
  step_mem : ∀ k, d k ∈ trBox l u (x k) (s k)
  /-- Every step `d k` minimizes the piecewise-linear penalty model on `trBox l u (x k) (s k)`. -/
  step_opt : ∀ k, IsMinOn (l1PenaltyModel f g b W (x k)) (trBox l u (x k) (s k)) (d k)
  /-- Merit-ratio acceptance rule updating `(x (k + 1), s (k + 1))`. -/
  step_update : ∀ k,
    let actual := l1Penalty f g b W (x k) - l1Penalty f g b W (x k + d k)
    let pred := pslpPredRed f g b W (x k) (d k)
    if η * pred ≤ actual then
      x (k + 1) = x k + d k ∧ s k ≤ s (k + 1)
    else
      x (k + 1) = x k ∧ s (k + 1) = β * s k

/-- Monotone nonincreasing exact $\ell_1$ penalty along any trust-region PSLP sequence. -/
theorem antitone_l1Penalty_of_isTrustRegionPSLPSeq [Finite ι] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W η β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {s : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ ι}
    (hseq : IsTrustRegionPSLPSeq l u f g b W η β x s d) :
    Antitone (fun k ↦ l1Penalty f g b W (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hpred : 0 ≤ pslpPredRed f g b W (x k) (d k) := by
    rw [← pslpOptPredRed_eq_pslpPredRed_of_isMinOn (hseq.step_mem k) (hseq.step_opt k)]
    exact pslpOptPredRed_nonneg f g b W (hseq.mem_box k) (hseq.radius_pos k).le
  have hupd := hseq.step_update k
  dsimp only at hupd
  split_ifs at hupd with hacc
  · rw [hupd.1]
    have hη := mul_nonneg hseq.eta_pos.le hpred
    linarith
  · rw [hupd.1]

/-- Every iterate of a trust-region PSLP sequence lies in the constrained initial level set. -/
theorem mem_levelSet_of_isTrustRegionPSLPSeq [Finite ι] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W η β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {s : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ ι}
    (hseq : IsTrustRegionPSLPSeq l u f g b W η β x s d) (k : ℕ) :
    x k ∈ {y ∈ feasibleBox l u | l1Penalty f g b W y ≤ l1Penalty f g b W (x 0)} :=
  ⟨hseq.mem_box k, antitone_l1Penalty_of_isTrustRegionPSLPSeq hseq (Nat.zero_le k)⟩

/-- Nonemptiness, compactness, and box containment of `clusterSet x` when the constrained level set
at `x 0` is compact. -/
theorem clusterSet_nonempty_and_isCompact_of_isCompact_levelSet [Finite ι] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W η β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {s : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ ι}
    (hseq : IsTrustRegionPSLPSeq l u f g b W η β x s d)
    (hK : IsCompact {y ∈ feasibleBox l u | l1Penalty f g b W y ≤ l1Penalty f g b W (x 0)}) :
    (clusterSet x).Nonempty ∧ IsCompact (clusterSet x) ∧
      clusterSet x ⊆ feasibleBox l u :=
  ⟨clusterSet_nonempty_of_isCompact hK
      (Eventually.of_forall (mem_levelSet_of_isTrustRegionPSLPSeq hseq)),
   isCompact_clusterSet_of_isCompact hK
      (Eventually.of_forall (mem_levelSet_of_isTrustRegionPSLPSeq hseq)),
   clusterSet_subset_of_eventually_mem (isClosed_feasibleBox l u)
      (Eventually.of_forall hseq.mem_box)⟩

private lemma mvt_taylor_remainder_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {y d : E} {ε : ℝ}
    (hdiff_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ φ (y + τ • d) - fderiv ℝ φ y‖ ≤ ε) :
    |φ (y + d) - φ y - fderiv ℝ φ y d| ≤ ε * ‖d‖ := by
  let ψ : ℝ → ℝ := fun τ ↦ φ (y + τ • d) - τ * fderiv ℝ φ y d
  have hψ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (fderiv ℝ φ (y + τ • d) d - fderiv ℝ φ y d) τ := fun τ _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • d) d τ := by
      simpa using ((hasDerivAt_id τ).smul_const d).const_add y
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (y + s • d)) (fderiv ℝ φ (y + τ • d) d) τ :=
      (hφ.differentiable (by norm_num) (y + τ • d)).hasFDerivAt.comp_hasDerivAt τ hline
    exact hcomp.sub (by simpa using (hasDerivAt_id τ).mul_const (fderiv ℝ φ y d))
  have hnorm : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ φ (y + τ • d) d - fderiv ℝ φ y d‖ ≤ ε * ‖d‖ := fun τ hτ ↦ by
    change ‖(fderiv ℝ φ (y + τ • d) - fderiv ℝ φ y) d‖ ≤ ε * ‖d‖
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hdiff_bound τ hτ) (norm_nonneg d))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
    (f' := fun τ ↦ fderiv ℝ φ (y + τ • d) d - fderiv ℝ φ y d)
    (fun τ hτ ↦ (hψ_deriv τ hτ).hasDerivWithinAt) hnorm (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [ψ, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, Real.norm_eq_abs,
    abs_one, mul_one] at hmv
  rwa [show φ (y + d) - fderiv ℝ φ y d - φ y = φ (y + d) - φ y - fderiv ℝ φ y d by ring] at hmv

private lemma abs_fderiv_sub_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {y xStar dStar : E} {ε M : ℝ}
    (hdf : ‖fderiv ℝ φ y - fderiv ℝ φ xStar‖ ≤ ε) (hd_norm : ‖dStar‖ ≤ M) :
    |fderiv ℝ φ y (xStar + dStar - y) - fderiv ℝ φ xStar dStar| ≤
      ε * (M + ‖y - xStar‖) + ‖fderiv ℝ φ xStar‖ * ‖y - xStar‖ := by
  have hlin : fderiv ℝ φ y (xStar + dStar - y) - fderiv ℝ φ xStar dStar =
      (fderiv ℝ φ y - fderiv ℝ φ xStar) (dStar - (y - xStar)) -
        fderiv ℝ φ xStar (y - xStar) := by
    have heq : xStar + dStar - y = dStar - (y - xStar) := by abel
    rw [heq, sub_apply, map_sub, map_sub, map_sub]
    ring
  rw [hlin]
  have h1 : ‖(fderiv ℝ φ y - fderiv ℝ φ xStar) (dStar - (y - xStar))‖ ≤
      ε * (M + ‖y - xStar‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hnorm : ‖dStar - (y - xStar)‖ ≤ M + ‖y - xStar‖ :=
      (norm_sub_le dStar (y - xStar)).trans (add_le_add hd_norm le_rfl)
    have hε : 0 ≤ ε := (norm_nonneg _).trans hdf
    exact mul_le_mul hdf hnorm (norm_nonneg _) hε
  have h2 : ‖fderiv ℝ φ xStar (y - xStar)‖ ≤ ‖fderiv ℝ φ xStar‖ * ‖y - xStar‖ :=
    ContinuousLinearMap.le_opNorm _ _
  calc
    |(fderiv ℝ φ y - fderiv ℝ φ xStar) (dStar - (y - xStar)) -
        fderiv ℝ φ xStar (y - xStar)|
        ≤ ‖(fderiv ℝ φ y - fderiv ℝ φ xStar) (dStar - (y - xStar))‖ +
            ‖fderiv ℝ φ xStar (y - xStar)‖ := by
          simpa [Real.norm_eq_abs] using norm_sub_le
            ((fderiv ℝ φ y - fderiv ℝ φ xStar) (dStar - (y - xStar)))
            (fderiv ℝ φ xStar (y - xStar))
    _ ≤ ε * (M + ‖y - xStar‖) + ‖fderiv ℝ φ xStar‖ * ‖y - xStar‖ := add_le_add h1 h2

private lemma abs_sub_abs_le_of_sub_le {a b ε : ℝ} (h : |a - b| ≤ ε) : |a| - |b| ≤ ε :=
  (abs_sub_abs_le_abs_sub a b).trans h

private lemma predRed_lower_near_point [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W δ ε rGap : ℝ}
    {xStar dStar y : EuclideanSpace ℝ ι}
    (hW : 0 ≤ W) (hδ : 0 < δ) (hε : 0 < ε)
    (hδ_eq : pslpPredRed f g b W xStar dStar = δ)
    (hdStar_norm : ‖dStar‖ ≤ √(Fintype.card ι : ℝ))
    (hy_1 : ‖y - xStar‖ ≤ 1)
    (hy_rGap : ‖y - xStar‖ ≤ rGap)
    (hfy : |f y - f xStar| ≤ ε)
    (hdfy : ‖fderiv ℝ f y - fderiv ℝ f xStar‖ ≤ ε)
    (hgy : ∀ i, |g i y - g i xStar| ≤ ε)
    (hdgy : ∀ i, ‖fderiv ℝ (g i) y - fderiv ℝ (g i) xStar‖ ≤ ε)
    (hε_bound : ε * (1 + W * ((Fintype.card κ : ℝ) + 1)) *
      (√(Fintype.card ι : ℝ) + 3) ≤ δ / 4)
    (hrGap_bound : rGap * (1 + W) *
      (‖fderiv ℝ f xStar‖ + ∑ i : κ, ‖fderiv ℝ (g i) xStar‖ + 1) ≤ δ / 16) :
    δ / 2 ≤ pslpPredRed f g b W y (xStar + dStar - y) := by
  let M : ℝ := √(Fintype.card ι : ℝ) + 1
  let κCard : ℝ := (Fintype.card κ : ℝ) + 1
  let Gnorm : ℝ := ‖fderiv ℝ f xStar‖ + ∑ i : κ, ‖fderiv ℝ (g i) xStar‖
  let zStar := xStar + dStar
  have hG0 : 0 ≤ Gnorm := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hdiff_obj : l1Penalty f g b W xStar - l1Penalty f g b W y ≤
      ε + W * (Fintype.card κ : ℝ) * ε := by
    rw [l1Penalty_apply, l1Penalty_apply]
    have hsum_g : ∑ i : κ, |g i xStar - b i| - ∑ i : κ, |g i y - b i| ≤
        (Fintype.card κ : ℝ) * ε := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ i : κ, (|g i xStar - b i| - |g i y - b i|)
            ≤ ∑ _i : κ, ε := Finset.sum_le_sum fun i _ ↦ by
              refine abs_sub_abs_le_of_sub_le ?_
              rw [sub_sub_sub_cancel_right, abs_sub_comm]
              exact hgy i
        _ = (Fintype.card κ : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
    have hW_g := mul_le_mul_of_nonneg_left hsum_g hW
    linarith [(abs_le.mp hfy).1, hW_g]
  have hdf' : |fderiv ℝ f y (zStar - y) - fderiv ℝ f xStar dStar| ≤
      ε * M + ‖fderiv ℝ f xStar‖ * ‖y - xStar‖ := by
    have h1 := abs_fderiv_sub_apply_le hdfy hdStar_norm
    have h2 : ε * (√(Fintype.card ι : ℝ) + ‖y - xStar‖) ≤ ε * M :=
      mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hε.le
    linarith
  have hdg' : ∀ i, |fderiv ℝ (g i) y (zStar - y) - fderiv ℝ (g i) xStar dStar| ≤
      ε * M + ‖fderiv ℝ (g i) xStar‖ * ‖y - xStar‖ := fun i ↦ by
    have h1 := abs_fderiv_sub_apply_le (hdgy i) hdStar_norm
    have h2 : ε * (√(Fintype.card ι : ℝ) + ‖y - xStar‖) ≤ ε * M :=
      mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hε.le
    linarith
  have hsum_m :
      ∑ i : κ, |g i y + fderiv ℝ (g i) y (zStar - y) - b i| -
        ∑ i : κ, |g i xStar + fderiv ℝ (g i) xStar dStar - b i| ≤
        ∑ i : κ, (ε + ε * M + ‖fderiv ℝ (g i) xStar‖ * ‖y - xStar‖) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub :
        (g i y + fderiv ℝ (g i) y (zStar - y) - b i) -
          (g i xStar + fderiv ℝ (g i) xStar dStar - b i) =
          (g i y - g i xStar) +
            (fderiv ℝ (g i) y (zStar - y) - fderiv ℝ (g i) xStar dStar) := by ring
    have htri : |g i y + fderiv ℝ (g i) y (zStar - y) - b i| -
        |g i xStar + fderiv ℝ (g i) xStar dStar - b i| ≤
        |g i y - g i xStar| +
          |fderiv ℝ (g i) y (zStar - y) - fderiv ℝ (g i) xStar dStar| :=
      abs_sub_abs_le_of_sub_le (hsub ▸ abs_add_le _ _)
    linarith [hgy i, hdg' i]
  have hdiff_mod :
      l1PenaltyModel f g b W y (zStar - y) - l1PenaltyModel f g b W xStar dStar ≤
        (ε + ε * M + ‖fderiv ℝ f xStar‖ * ‖y - xStar‖) +
          W * ∑ i : κ, (ε + ε * M + ‖fderiv ℝ (g i) xStar‖ * ‖y - xStar‖) := by
    rw [l1PenaltyModel_def, l1PenaltyModel_def]
    have hW_m := mul_le_mul_of_nonneg_left hsum_m hW
    linarith [(abs_le.mp hfy).2, (abs_le.mp hdf').2, hW_m]
  have hrGap0 : 0 ≤ rGap := (norm_nonneg (y - xStar)).trans hy_rGap
  have hsum_G :
      ‖fderiv ℝ f xStar‖ * ‖y - xStar‖ +
        W * ∑ i : κ, ‖fderiv ℝ (g i) xStar‖ * ‖y - xStar‖ ≤ δ / 8 := by
    rw [← Finset.sum_mul, mul_comm (∑ i : κ, ‖fderiv ℝ (g i) xStar‖) ‖y - xStar‖]
    have hG_step1 : ‖y - xStar‖ * Gnorm ≤ rGap * (1 + W) * (Gnorm + 1) := by
      have h1 : ‖y - xStar‖ * Gnorm ≤ rGap * Gnorm := mul_le_mul_of_nonneg_right hy_rGap hG0
      have h2 : Gnorm ≤ (1 + W) * (Gnorm + 1) := by nlinarith
      exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hrGap0)
    have hG_step2 : W * (‖y - xStar‖ * ∑ i : κ, ‖fderiv ℝ (g i) xStar‖) ≤
        rGap * (1 + W) * (Gnorm + 1) := by
      have hsum_le : ∑ i : κ, ‖fderiv ℝ (g i) xStar‖ ≤ Gnorm := by
        dsimp [Gnorm]; linarith [norm_nonneg (fderiv ℝ f xStar)]
      have h1 : ‖y - xStar‖ * ∑ i : κ, ‖fderiv ℝ (g i) xStar‖ ≤ rGap * Gnorm :=
        mul_le_mul hy_rGap hsum_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hrGap0
      have h2 : W * (rGap * Gnorm) ≤ rGap * (1 + W) * (Gnorm + 1) := by
        have hW_le : W * Gnorm ≤ (1 + W) * (Gnorm + 1) := by nlinarith
        calc
          W * (rGap * Gnorm) = rGap * (W * Gnorm) := by ring
          _ ≤ rGap * ((1 + W) * (Gnorm + 1)) := mul_le_mul_of_nonneg_left hW_le hrGap0
          _ = rGap * (1 + W) * (Gnorm + 1) := by ring
      exact (mul_le_mul_of_nonneg_left h1 hW).trans h2
    have hgn : ‖y - xStar‖ * Gnorm ≤ δ / 16 := hG_step1.trans hrGap_bound
    have hW_gn : W * (‖y - xStar‖ * ∑ i : κ, ‖fderiv ℝ (g i) xStar‖) ≤ δ / 16 :=
      hG_step2.trans hrGap_bound
    have hsum_neg : ∀ i : κ, 0 ≤ ‖fderiv ℝ (g i) xStar‖ := fun _ ↦ norm_nonneg _
    have hf_le : ‖fderiv ℝ f xStar‖ * ‖y - xStar‖ ≤ ‖y - xStar‖ * Gnorm := by
      have hf_le' : ‖fderiv ℝ f xStar‖ ≤ Gnorm := by
        dsimp [Gnorm]
        linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hsum_neg i]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hf_le' (norm_nonneg _)
    linarith [hgn, hW_gn, hf_le]
  have hsum_eps :
      ε + W * (Fintype.card κ : ℝ) * ε +
        (ε + ε * M + W * ∑ _i : κ, (ε + ε * M)) ≤ δ / 4 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hM0 : 0 ≤ M := by dsimp [M]; positivity
    have hk_le : (Fintype.card κ : ℝ) ≤ κCard := by dsimp [κCard]; linarith
    have h1 : W * (Fintype.card κ : ℝ) * ε ≤ W * κCard * ε := by
      nlinarith [mul_le_mul_of_nonneg_left hk_le hW, hε.le]
    have h2 : W * ((Fintype.card κ : ℝ) * (ε + ε * M)) ≤ W * (κCard * (ε + ε * M)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk_le (by nlinarith [hε.le, hM0])) hW
    have hbound :
        ε + W * (Fintype.card κ : ℝ) * ε +
          (ε + ε * M + W * ((Fintype.card κ : ℝ) * (ε + ε * M))) ≤
          ε * (1 + W * κCard) * (M + 2) := by
      nlinarith [h1, h2, hε.le, hM0, hW]
    have hε' : ε * (1 + W * κCard) * (M + 2) ≤ δ / 4 := by
      dsimp [κCard, M]
      rw [show √(Fintype.card ι : ℝ) + 1 + 2 = √(Fintype.card ι : ℝ) + 3 by ring]
      exact hε_bound
    exact hbound.trans hε'
  have hsum_split :
      (ε + ε * M + ‖fderiv ℝ f xStar‖ * ‖y - xStar‖) +
        W * ∑ i : κ, (ε + ε * M + ‖fderiv ℝ (g i) xStar‖ * ‖y - xStar‖) =
        (ε + ε * M + W * ∑ _i : κ, (ε + ε * M)) +
          (‖fderiv ℝ f xStar‖ * ‖y - xStar‖ +
            W * ∑ i : κ, ‖fderiv ℝ (g i) xStar‖ * ‖y - xStar‖) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [pslpPredRed_def] at hδ_eq ⊢
  linarith

private lemma exists_local_acceptance_bounds [Fintype ι] {l u : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W η : ℝ} (hW : 0 ≤ W)
    (hη : η < 1) (hf : ContDiff ℝ 1 f) (hg : ∀ i, ContDiff ℝ 1 (g i))
    {xStar dStar : EuclideanSpace ℝ ι} (hdStar : dStar ∈ trBox l u xStar 1)
    (hgap : 0 < pslpPredRed f g b W xStar dStar) :
    ∃ r > 0, ∃ s₀ > 0, s₀ ≤ 1 ∧ ∃ c > 0,
      (∀ y ∈ Metric.ball xStar r ∩ feasibleBox l u, ∀ s, 0 < s → s ≤ s₀ →
        c * s ≤ pslpOptPredRed l u f g b W y s) ∧
      (∀ y ∈ Metric.ball xStar r ∩ feasibleBox l u, ∀ s, 0 < s → s ≤ s₀ →
        ∀ d ∈ trBox l u y s,
          |(l1Penalty f g b W y - l1Penalty f g b W (y + d)) -
            pslpPredRed f g b W y d| ≤ (1 - η) * c * s) := by
  -- Step 1: Choose spatial radius `r` and Taylor step threshold `s₀` by continuity.
  let zStar := xStar + dStar
  have hzStar : zStar ∈ feasibleBox l u := hdStar.2
  have hdStar_norm : ‖dStar‖ ≤ √(Fintype.card ι : ℝ) := by
    simpa using norm_le_sqrt_card_mul_of_mem_trBox zero_le_one hdStar
  have hcont_f := hf.continuous
  have hcont_df := hf.continuous_fderiv (by norm_num)
  have hcont_g : ∀ i, Continuous (g i) := fun i ↦ (hg i).continuous
  have hcont_dg : ∀ i, Continuous (fderiv ℝ (g i)) := fun i ↦
    (hg i).continuous_fderiv (by norm_num)
  let δ := pslpPredRed f g b W xStar dStar
  have hδ : 0 < δ := hgap
  let c := δ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  let M : ℝ := √(Fintype.card ι : ℝ) + 1
  have hM : 0 < M := by positivity
  let κCard : ℝ := (Fintype.card κ : ℝ) + 1
  have hκ : 0 < κCard := by positivity
  let Gnorm : ℝ := ‖fderiv ℝ f xStar‖ + ∑ i : κ, ‖fderiv ℝ (g i) xStar‖
  let ε : ℝ := δ / (4 * (1 + W * κCard) * (M + 2))
  have hε : 0 < ε := by positivity
  have hball_f : ∀ᶠ y in 𝓝 xStar, |f y - f xStar| < ε := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hcont_f.tendsto xStar)) ε hε
  have hball_df : ∀ᶠ y in 𝓝 xStar, ‖fderiv ℝ f y - fderiv ℝ f xStar‖ < ε := by
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp (hcont_df.tendsto xStar)) ε hε
  have hball_g : ∀ᶠ y in 𝓝 xStar, ∀ i, |g i y - g i xStar| < ε :=
    Filter.eventually_all.mpr fun i ↦ by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp ((hcont_g i).tendsto xStar)) ε hε
  have hball_dg : ∀ᶠ y in 𝓝 xStar, ∀ i, ‖fderiv ℝ (g i) y - fderiv ℝ (g i) xStar‖ < ε :=
    Filter.eventually_all.mpr fun i ↦ by
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp ((hcont_dg i).tendsto xStar)) ε hε
  obtain ⟨r₁, hr₁, hr₁_spec⟩ :=
    Metric.mem_nhds_iff.mp ((hball_f.and hball_df).and (hball_g.and hball_dg))
  let rGap : ℝ := δ / (16 * (1 + W) * (Gnorm + 1))
  have hrGap_pos : 0 < rGap := by positivity
  let r : ℝ := min r₁ (min rGap (1 / 2))
  have hr : 0 < r := lt_min hr₁ (lt_min hrGap_pos (by norm_num))
  have hr_le_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr_le1 : r ≤ 1 := hr_le_half.trans (by norm_num)
  have hf_uc : UniformContinuousOn (fderiv ℝ f) (Metric.closedBall xStar 2) :=
    (isCompact_closedBall xStar 2).uniformContinuousOn_of_continuous hcont_df.continuousOn
  have hg_uc : ∀ i, UniformContinuousOn (fderiv ℝ (g i)) (Metric.closedBall xStar 2) :=
    fun i ↦ (isCompact_closedBall xStar 2).uniformContinuousOn_of_continuous
      (hcont_dg i).continuousOn
  let ε_t : ℝ := (1 - η) * c / (M * (1 + W * κCard))
  have hε_t : 0 < ε_t := div_pos (mul_pos (sub_pos.mpr hη) hc) (by positivity)
  obtain ⟨δf, hδf_pos, hδf⟩ := (Metric.uniformContinuousOn_iff.mp hf_uc) ε_t hε_t
  have hδg_all : ∀ i : κ, ∃ δg > 0, ∀ a ∈ Metric.closedBall xStar 2,
      ∀ b' ∈ Metric.closedBall xStar 2,
        dist a b' < δg → ‖fderiv ℝ (g i) a - fderiv ℝ (g i) b'‖ < ε_t := fun i ↦ by
    simpa only [dist_eq_norm] using (Metric.uniformContinuousOn_iff.mp (hg_uc i)) ε_t hε_t
  choose δg hδg_pos hδg using hδg_all
  let Sδ : Finset ℝ := insert δf (Finset.univ.image δg)
  have hSδ_ne : Sδ.Nonempty := ⟨δf, Finset.mem_insert_self _ _⟩
  let δmin : ℝ := min (Sδ.min' hSδ_ne) 1
  have hδmin_pos : 0 < δmin := by
    refine lt_min ?_ zero_lt_one
    rw [Finset.lt_min'_iff]
    rintro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact hδf_pos
    · rcases Finset.mem_image.mp ht' with ⟨i, _, rfl⟩
      exact hδg_pos i
  let s₀ : ℝ := min 1 (min (δmin / (2 * M)) (1 / M))
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (lt_min (div_pos hδmin_pos (by positivity))
    (by positivity))
  have hs₀_le : s₀ ≤ 1 := min_le_left _ _
  refine ⟨r, hr, s₀, hs₀_pos, hs₀_le, c, hc, fun y hy s hs0 hs_le ↦ ?_,
    fun y hy s hs0 hs_le d hd ↦ ?_⟩
  · -- Step 2: Lower-bound `pslpOptPredRed` via the scaled feasible step `(s / 2) • (zStar - y)`.
    have hy_r₁ : y ∈ Metric.ball xStar r₁ := Metric.ball_subset_ball (min_le_left _ _) hy.1
    have hy_rGap : ‖y - xStar‖ ≤ rGap := by
      rw [← dist_eq_norm]
      exact (hy.1).le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hy_1 : ‖y - xStar‖ ≤ 1 := by rw [← dist_eq_norm]; exact (hy.1).le.trans hr_le1
    have hy_half : ∀ j, |xStar j - y j| ≤ 1 / 2 := fun j ↦ by
      have hj : |(y - xStar) j| ≤ ‖y - xStar‖ := PiLp.norm_apply_le (y - xStar) j
      rw [← dist_eq_norm, PiLp.sub_apply, abs_sub_comm] at hj
      exact hj.trans ((hy.1).le.trans hr_le_half)
    have hprops := hr₁_spec hy_r₁
    let t : ℝ := s / 2
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by dsimp [t]; linarith [hs_le.trans hs₀_le]
    let d' : EuclideanSpace ℝ ι := t • (zStar - y)
    have hd'_mem : d' ∈ trBox l u y s := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · simp only [d', PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, zStar, PiLp.add_apply]
        have h1 := (hdStar.1 j).1
        have h2 := (hdStar.1 j).2
        have h3 := abs_le.mp (hy_half j)
        have hsum1 : -2 ≤ xStar j + dStar j - y j := by linarith
        have hsum2 : xStar j + dStar j - y j ≤ 2 := by linarith
        exact ⟨by dsimp [t]; nlinarith [hsum1, hsum2], by dsimp [t]; nlinarith [hsum1, hsum2]⟩
      · simp only [d', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hcomb := convex_comb_bounds (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
          (hy.2 j) (hzStar j)
        have hlin : (1 - t) * y j + t * zStar j = y j + t * (zStar j - y j) := by ring
        rwa [hlin] at hcomb
    have hred := pslpPredRed_le_pslpOptPredRed f g b W hs0.le hy.2 hd'_mem
    suffices h_lower : c * s ≤ pslpPredRed f g b W y d' from h_lower.trans hred
    have hε_eq : ε * (1 + W * κCard) * (√(Fintype.card ι : ℝ) + 3) ≤ δ / 4 := by
      dsimp [ε, M]
      rw [show √(Fintype.card ι : ℝ) + 3 = (√(Fintype.card ι : ℝ) + 1) + 2 by ring]
      have hne1 : 1 + W * κCard ≠ 0 := by positivity
      have hne2 : √(Fintype.card ι : ℝ) + 1 + 2 ≠ 0 := by positivity
      calc
        δ / (4 * (1 + W * κCard) * (√(Fintype.card ι : ℝ) + 1 + 2)) * (1 + W * κCard) *
            (√(Fintype.card ι : ℝ) + 1 + 2)
            = δ / 4 := by field_simp [hne1, hne2]
        _ ≤ δ / 4 := le_rfl
    have hrGap_eq : rGap * (1 + W) * (Gnorm + 1) ≤ δ / 16 := by
      dsimp [rGap]
      have hne1 : 1 + W ≠ 0 := by positivity
      have hG0 : 0 ≤ Gnorm := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hne2 : Gnorm + 1 ≠ 0 := by linarith
      calc
        δ / (16 * (1 + W) * (Gnorm + 1)) * (1 + W) * (Gnorm + 1)
            = δ / 16 := by field_simp [hne1, hne2]
        _ ≤ δ / 16 := le_rfl
    have h_gap_y := predRed_lower_near_point hW hδ hε rfl hdStar_norm hy_1 hy_rGap
      hprops.1.1.le hprops.1.2.le (fun i ↦ (hprops.2.1 i).le) (fun i ↦ (hprops.2.2 i).le)
      hε_eq hrGap_eq
    have h_mconv := (convexOn_l1PenaltyModel f g b hW y univ convex_univ).2
      (mem_univ (0 : EuclideanSpace ℝ ι)) (mem_univ (zStar - y)) (sub_nonneg.mpr ht1) ht0.le
      (sub_add_cancel 1 t)
    have heq0 : (1 - t) • (0 : EuclideanSpace ℝ ι) + t • (zStar - y) = d' := by simp [d']
    rw [heq0, smul_eq_mul, smul_eq_mul, l1PenaltyModel_zero] at h_mconv
    have h_scale : t * pslpPredRed f g b W y (zStar - y) ≤ pslpPredRed f g b W y d' := by
      rw [pslpPredRed_def, pslpPredRed_def]; linarith
    have hc_eq : c * s = t * (δ / 2) := by dsimp [c, t]; ring
    nlinarith
  · -- Step 3: Upper-bound actual vs. predicted reduction error via `mvt_taylor_remainder_bound`.
    have hd_norm : ‖d‖ ≤ M * s := by
      have hle := norm_le_sqrt_card_mul_of_mem_trBox hs0.le hd
      have hsM : √(Fintype.card ι : ℝ) * s ≤ M * s :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hs0.le
      exact hle.trans hsM
    have hd_lt_δmin : ‖d‖ < δmin := by
      have hs_bound : s ≤ δmin / (2 * M) :=
        hs_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h1 : M * s ≤ δmin / 2 := by
        calc
          M * s ≤ M * (δmin / (2 * M)) := mul_le_mul_of_nonneg_left hs_bound hM.le
          _ = δmin / 2 := by field_simp
      linarith
    have hs_M1 : M * s ≤ 1 := by
      have hs_bound : s ≤ 1 / M := hs_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc
        M * s ≤ M * (1 / M) := mul_le_mul_of_nonneg_left hs_bound hM.le
        _ = 1 := by field_simp
    let S : Set (EuclideanSpace ℝ ι) := Metric.closedBall xStar 2
    have hyx : ‖y - xStar‖ ≤ 1 := by rw [← dist_eq_norm]; exact (hy.1).le.trans hr_le1
    have hyS : y ∈ S := Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
    have hd1 : ‖d‖ ≤ 1 := hd_norm.trans hs_M1
    have hseg_S : ∀ τ ∈ Set.Icc (0 : ℝ) 1, y + τ • d ∈ S := fun τ hτ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show y + τ • d - xStar = (y - xStar) + τ • d by abel]
      have hτd : ‖τ • d‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (norm_nonneg d) hτ.2).trans hd1
      exact (norm_add_le _ _).trans (by linarith)
    have hseg_dist : ∀ τ ∈ Set.Icc (0 : ℝ) 1, dist (y + τ • d) y < δmin := fun τ hτ ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg d) hτ.2).trans_lt hd_lt_δmin
    have hδmin_le_f : δmin ≤ δf :=
      (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    have hδmin_le_g : ∀ i, δmin ≤ δg i := fun i ↦
      (min_le_left _ _).trans (Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hmvt_f : |f (y + d) - f y - fderiv ℝ f y d| ≤ ε_t * ‖d‖ :=
      mvt_taylor_remainder_bound hf fun τ hτ ↦ by
        rw [← dist_eq_norm]
        exact (hδf _ (hseg_S τ hτ) y hyS ((hseg_dist τ hτ).trans_le hδmin_le_f)).le
    have hmvt_g : ∀ i, |g i (y + d) - g i y - fderiv ℝ (g i) y d| ≤ ε_t * ‖d‖ := fun i ↦
      mvt_taylor_remainder_bound (hg i) fun τ hτ ↦
        (hδg i _ (hseg_S τ hτ) y hyS ((hseg_dist τ hτ).trans_le (hδmin_le_g i))).le
    have htri_sum :
        |(∑ i : κ, |g i y + fderiv ℝ (g i) y d - b i|) -
            (∑ i : κ, |g i (y + d) - b i|)| ≤
          (Fintype.card κ : ℝ) * (ε_t * ‖d‖) := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ i : κ, (|g i y + fderiv ℝ (g i) y d - b i| - |g i (y + d) - b i|)|
            ≤ ∑ i : κ, (|(|g i y + fderiv ℝ (g i) y d - b i| - |g i (y + d) - b i|)|) :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : κ, ε_t * ‖d‖ := Finset.sum_le_sum fun i _ ↦ by
          have h1 := abs_abs_sub_abs_le_abs_sub (g i y + fderiv ℝ (g i) y d - b i)
            (g i (y + d) - b i)
          rw [show (g i y + fderiv ℝ (g i) y d - b i) - (g i (y + d) - b i) =
            -(g i (y + d) - g i y - fderiv ℝ (g i) y d) by ring, abs_neg] at h1
          exact h1.trans (hmvt_g i)
        _ = (Fintype.card κ : ℝ) * (ε_t * ‖d‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hdiff_model :
        |(l1Penalty f g b W y - l1Penalty f g b W (y + d)) - pslpPredRed f g b W y d| ≤
          ε_t * ‖d‖ + W * ((Fintype.card κ : ℝ) * (ε_t * ‖d‖)) := by
      have heq_sub :
          (l1Penalty f g b W y - l1Penalty f g b W (y + d)) - pslpPredRed f g b W y d =
            l1PenaltyModel f g b W y d - l1Penalty f g b W (y + d) := by
        rw [pslpPredRed_def]; ring
      rw [heq_sub, l1PenaltyModel_def, l1Penalty_apply]
      have hsplit :
          (f y + fderiv ℝ f y d + W * ∑ i : κ, |g i y + fderiv ℝ (g i) y d - b i|) -
            (f (y + d) + W * ∑ i : κ, |g i (y + d) - b i|) =
            (-(f (y + d) - f y - fderiv ℝ f y d)) +
              W * ((∑ i : κ, |g i y + fderiv ℝ (g i) y d - b i|) -
                (∑ i : κ, |g i (y + d) - b i|)) := by ring
      rw [hsplit]
      calc
        |(-(f (y + d) - f y - fderiv ℝ f y d)) +
            W * ((∑ i : κ, |g i y + fderiv ℝ (g i) y d - b i|) -
              (∑ i : κ, |g i (y + d) - b i|))|
            ≤ |-(f (y + d) - f y - fderiv ℝ f y d)| +
                |W * ((∑ i : κ, |g i y + fderiv ℝ (g i) y d - b i|) -
                  (∑ i : κ, |g i (y + d) - b i|))| := abs_add_le _ _
        _ = |f (y + d) - f y - fderiv ℝ f y d| +
              W * |(∑ i : κ, |g i y + fderiv ℝ (g i) y d - b i|) -
                (∑ i : κ, |g i (y + d) - b i|)| := by
            rw [abs_neg, abs_mul, abs_of_nonneg hW]
        _ ≤ ε_t * ‖d‖ + W * ((Fintype.card κ : ℝ) * (ε_t * ‖d‖)) :=
            add_le_add hmvt_f (mul_le_mul_of_nonneg_left htri_sum hW)
    have hfinal : ε_t * ‖d‖ + W * ((Fintype.card κ : ℝ) * (ε_t * ‖d‖)) ≤ (1 - η) * c * s := by
      have hk_le : (Fintype.card κ : ℝ) ≤ κCard := by dsimp [κCard]; linarith
      have h1 : ε_t * ‖d‖ ≤ ε_t * (M * s) := mul_le_mul_of_nonneg_left hd_norm hε_t.le
      have h2 : W * ((Fintype.card κ : ℝ) * (ε_t * ‖d‖)) ≤ W * (κCard * (ε_t * (M * s))) := by
        have h2a : (Fintype.card κ : ℝ) * (ε_t * ‖d‖) ≤ κCard * (ε_t * (M * s)) :=
          mul_le_mul hk_le h1 (mul_nonneg hε_t.le (norm_nonneg _)) hκ.le
        exact mul_le_mul_of_nonneg_left h2a hW
      calc
        ε_t * ‖d‖ + W * ((Fintype.card κ : ℝ) * (ε_t * ‖d‖))
            ≤ ε_t * (M * s) + W * (κCard * (ε_t * (M * s))) := add_le_add h1 h2
        _ = ε_t * M * (1 + W * κCard) * s := by ring
        _ = (1 - η) * c * s := by dsimp [ε_t]; field_simp
    exact hdiff_model.trans hfinal

private lemma dist_sum_ge_of_excursion {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {xStar : E} {r : ℝ} {N M : ℕ} (hNM : N < M)
    (hxN : x N ∈ Metric.ball xStar (r / 2)) (hxM : x M ∉ Metric.ball xStar r) :
    r / 2 ≤ ∑ k ∈ Finset.Ico N M, ‖x (k + 1) - x k‖ := by
  have htri : ∀ M', N ≤ M' → dist (x N) (x M') ≤ ∑ k ∈ Finset.Ico N M', dist (x k) (x (k + 1)) := by
    intro M' hle
    induction M', hle using Nat.le_induction with
    | base => simp
    | succ M' hNM' ih =>
      rw [Finset.sum_Ico_succ_top hNM']
      exact (dist_triangle (x N) (x M') (x (M' + 1))).trans
        (add_le_add ih le_rfl)
  have hxN' : dist (x N) xStar < r / 2 := hxN
  have hxM' : r ≤ dist (x M) xStar := not_lt.mp hxM
  have hdist : r / 2 ≤ dist (x N) (x M) := by
    have := dist_triangle (x M) (x N) xStar
    rw [dist_comm (x M) (x N)] at this
    linarith
  have hsum : ∑ k ∈ Finset.Ico N M, dist (x k) (x (k + 1)) =
      ∑ k ∈ Finset.Ico N M, ‖x (k + 1) - x k‖ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dist_comm, dist_eq_norm]
  exact hdist.trans ((htri M hNM.le).trans_eq hsum)

private lemma sum_Ico_sub_succ {φ : ℕ → ℝ} {m q : ℕ} (hmq : m ≤ q) :
    ∑ k ∈ Finset.Ico m q, (φ k - φ (k + 1)) = φ m - φ q := by
  induction q, hmq using Nat.le_induction with
  | base => simp
  | succ q hmq' ih => rw [Finset.sum_Ico_succ_top hmq', ih]; ring

/-- Global cluster-point stationarity for trust-region PSLP: if `f` and `g` are `C¹`, `W ≥ 0`,
and the constrained level set at `x 0` is compact, then `clusterSet x` is nonempty, compact, and
contained in `feasibleBox l u`, and every cluster point `xStar ∈ clusterSet x` is stationary for
`l1Penalty f g b W` on `feasibleBox l u`. -/
theorem forall_mem_clusterSet_isL1PenaltyBoxStationary [Fintype ι] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ}
    {W η β : ℝ} (hW : 0 ≤ W) (hf : ContDiff ℝ 1 f) (hg : ∀ i, ContDiff ℝ 1 (g i))
    {x : ℕ → EuclideanSpace ℝ ι} {s : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ ι}
    (hseq : IsTrustRegionPSLPSeq l u f g b W η β x s d)
    (hK : IsCompact {y ∈ feasibleBox l u | l1Penalty f g b W y ≤ l1Penalty f g b W (x 0)}) :
    (clusterSet x).Nonempty ∧ IsCompact (clusterSet x) ∧ clusterSet x ⊆ feasibleBox l u ∧
      ∀ xStar ∈ clusterSet x, IsL1PenaltyBoxStationary l u f g b W xStar := by
  -- Step 1: Assume a nonstationary cluster point `xStar` and extract local acceptance bounds.
  obtain ⟨hne, hcomp_C, hsub_C⟩ := clusterSet_nonempty_and_isCompact_of_isCompact_levelSet hseq hK
  refine ⟨hne, hcomp_C, hsub_C, fun xStar hxStar ↦ ?_⟩
  by_contra hnot_stat
  have hxStar_box : xStar ∈ feasibleBox l u := hsub_C hxStar
  rw [isL1PenaltyBoxStationary_iff] at hnot_stat
  push Not at hnot_stat
  obtain ⟨dStar, hdStar, hgap_lt⟩ := hnot_stat hxStar_box
  have hgap : 0 < pslpPredRed f g b W xStar dStar := by
    rw [pslpPredRed_def]; linarith
  obtain ⟨r, hr, s₀, hs₀_pos, _, c, hc, hpred_lb, herr_bd⟩ :=
    exists_local_acceptance_bounds hW hseq.eta_lt_one hf hg hdStar hgap
  have hφ_cont : Continuous (l1Penalty f g b W) :=
    continuous_l1Penalty b W hf.continuous fun i ↦ (hg i).continuous
  have hK_ne : {y ∈ feasibleBox l u | l1Penalty f g b W y ≤ l1Penalty f g b W (x 0)}.Nonempty :=
    ⟨x 0, mem_levelSet_of_isTrustRegionPSLPSeq hseq 0⟩
  obtain ⟨yMin, _, hyMin⟩ := hK.exists_isMinOn hK_ne hφ_cont.continuousOn
  have hφ_bdd : ∀ k, l1Penalty f g b W yMin ≤ l1Penalty f g b W (x k) := fun k ↦
    hyMin (mem_levelSet_of_isTrustRegionPSLPSeq hseq k)
  let L : ℝ := ⨅ k, l1Penalty f g b W (x k)
  have hφ_lim : Tendsto (fun k ↦ l1Penalty f g b W (x k)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (antitone_l1Penalty_of_isTrustRegionPSLPSeq hseq)
      ⟨l1Penalty f g b W yMin, Set.forall_mem_range.mpr hφ_bdd⟩
  have hdiff_lim : Tendsto (fun k ↦ l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1)))
      atTop (𝓝 0) := by
    simpa using hφ_lim.sub (hφ_lim.comp (tendsto_add_atTop_nat 1))
  let R₀ : ℝ := √(Fintype.card ι : ℝ) + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hdrop_nonneg : ∀ k, 0 ≤ l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1)) := fun k ↦
    sub_nonneg.mpr (antitone_l1Penalty_of_isTrustRegionPSLPSeq hseq (Nat.le_succ k))
  have h_accept_in_ball : ∀ k, x k ∈ Metric.ball xStar r →
      (s k ≤ s₀ → x (k + 1) = x k + d k ∧ s k ≤ s (k + 1) ∧
        η * (c * s k) ≤ l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1))) ∧
      (s₀ < s k → x (k + 1) = x k + d k →
        η * (c * s₀) ≤ l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1))) := by
    intro k hxk
    refine ⟨fun hs_le ↦ ?_, fun hs_gt hxeq ↦ ?_⟩
    · have hopt_pred := hpred_lb (x k) ⟨hxk, hseq.mem_box k⟩ (s k) (hseq.radius_pos k) hs_le
      have hpred_eq : pslpOptPredRed l u f g b W (x k) (s k) = pslpPredRed f g b W (x k) (d k) :=
        pslpOptPredRed_eq_pslpPredRed_of_isMinOn (hseq.step_mem k) (hseq.step_opt k)
      have herr := herr_bd (x k) ⟨hxk, hseq.mem_box k⟩ (s k) (hseq.radius_pos k) hs_le
        (d k) (hseq.step_mem k)
      have hdiff_le := (abs_le.mp herr).1
      have hpred_c : c * s k ≤ pslpPredRed f g b W (x k) (d k) := hpred_eq ▸ hopt_pred
      have hη_acc : η * pslpPredRed f g b W (x k) (d k) ≤
          l1Penalty f g b W (x k) - l1Penalty f g b W (x k + d k) := by
        have h1η := sub_pos.mpr hseq.eta_lt_one
        nlinarith [hpred_c, hdiff_le, h1η]
      have hupd := hseq.step_update k
      dsimp only at hupd
      rw [ite_eq_left hη_acc] at hupd
      refine ⟨hupd.1, hupd.2, ?_⟩
      rw [hupd.1]
      nlinarith [hpred_c, hη_acc, hseq.eta_pos]
    · have hmono := pslpOptPredRed_mono_radius f g b W (hseq.mem_box k) hs₀_pos.le hs_gt.le
      have hopt0 := hpred_lb (x k) ⟨hxk, hseq.mem_box k⟩ s₀ hs₀_pos le_rfl
      have hpred_eq : pslpOptPredRed l u f g b W (x k) (s k) = pslpPredRed f g b W (x k) (d k) :=
        pslpOptPredRed_eq_pslpPredRed_of_isMinOn (hseq.step_mem k) (hseq.step_opt k)
      have hupd := hseq.step_update k
      dsimp only at hupd
      split_ifs at hupd with hacc
      · rw [hupd.1]
        nlinarith [hmono, hopt0, hpred_eq, hacc, hseq.eta_pos]
      · exfalso
        have hd0 : d k = 0 := by
          have hadd : x k + d k = x k := hxeq.symm.trans hupd.1
          simpa using add_left_cancel (by simpa using hadd : x k + d k = x k + 0)
        rw [hd0, pslpPredRed_zero] at hpred_eq
        linarith [mul_pos hc hs₀_pos]
  have hstep_norm : ∀ k, ‖x (k + 1) - x k‖ ≤ R₀ * s k := fun k ↦ by
    have hupd := hseq.step_update k
    dsimp only at hupd
    split_ifs at hupd
    · rw [hupd.1, add_sub_cancel_left]
      exact (norm_le_sqrt_card_mul_of_mem_trBox (hseq.radius_pos k).le (hseq.step_mem k)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [R₀]; linarith) (hseq.radius_pos k).le)
    · rw [hupd.1, sub_self, norm_zero]
      exact mul_nonneg hR₀_pos.le (hseq.radius_pos k).le
  let sMin : ℝ := min s₀ (r / (2 * R₀))
  have hsMin_pos : 0 < sMin := lt_min hs₀_pos (by positivity)
  have hη_pos := hseq.eta_pos
  have hβ_pos := hseq.beta_pos
  by_cases hev_ball : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar r
  · -- Step 2: Case 1 (`x k ∈ ball xStar r` eventually): positive lower bound on `s k` contradicts
    -- `l1Penalty (x k) - l1Penalty (x (k + 1)) → 0`.
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_ball
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hdiff_lim.eventually (Iio_mem_nhds (by positivity : 0 < η * (c * s₀))))
    have hk_rej : ∀ k ≥ max N K, s₀ < s k →
        x (k + 1) = x k ∧ s (k + 1) = β * s k := by
      intro k hk hs_gt
      have hupd := hseq.step_update k
      dsimp only at hupd
      split_ifs at hupd
      · exfalso
        have h1 := hK k ((le_max_right _ _).trans hk)
        have h2 := (h_accept_in_ball k (hN k ((le_max_left _ _).trans hk))).2 hs_gt hupd.1
        linarith
      · exact hupd
    have h_exists_small : ∀ M ≥ max N K, ∃ m ≥ M, s m ≤ s₀ := by
      intro M hM
      by_contra hno
      push Not at hno
      have hpow : ∀ t, s (M + t) = β ^ t * s M := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show M + (t + 1) = (M + t) + 1 by ring,
            (hk_rej (M + t) (hM.trans (by omega)) (hno (M + t) (by omega))).2, ih, pow_succ']
          ring
      obtain ⟨t₀, ht₀⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le
        hseq.beta_lt_one).const_mul (s M)).eventually
        (Iio_mem_nhds (by simpa [mul_zero] using hs₀_pos))).exists
      have h1 := hno (M + t₀) (by omega)
      rw [hpow t₀] at h1
      linarith
    obtain ⟨m, hmNK, _⟩ := h_exists_small (max N K) le_rfl
    let δm : ℝ := min (s m) (β * s₀)
    have hδm_pos : 0 < δm := lt_min (hseq.radius_pos m) (mul_pos hβ_pos hs₀_pos)
    have h_s_lower : ∀ t ≥ m, δm ≤ s t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact min_le_left _ _
      | succ t ht ih =>
        by_cases hts : s t ≤ s₀
        · exact ih.trans ((h_accept_in_ball t (hN t ((le_max_left _ _).trans
            (hmNK.trans ht)))).1 hts).2.1
        · push Not at hts
          rw [(hk_rej t (hmNK.trans ht) hts).2]
          exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hts.le hβ_pos.le)
    obtain ⟨K', hK'⟩ := eventually_atTop.mp
      (hdiff_lim.eventually (Iio_mem_nhds (by positivity : 0 < η * (c * δm))))
    obtain ⟨t, htm, hts₀⟩ := h_exists_small (max m K') (hmNK.trans (le_max_left _ _))
    have h_acc := (h_accept_in_ball t (hN t ((le_max_left _ _).trans
      (hmNK.trans ((le_max_left _ _).trans htm))))).1 hts₀
    have h_lb := h_s_lower t ((le_max_left _ _).trans htm)
    have h_drop := hK' t ((le_max_right _ _).trans htm)
    have hηc : η * (c * δm) ≤ η * (c * s t) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h_lb hc.le) hη_pos.le
    linarith [h_acc.2.2, h_drop, hηc]
  · -- Step 3: Case 2 (`x k` exits `ball xStar r` infinitely often): telescoping excursion drop.
    classical
    have hfreq_out : ∃ᶠ k in atTop, x k ∉ Metric.ball xStar r :=
      Filter.not_eventually.mp hev_ball
    have hfreq_in : ∃ᶠ k in atTop, x k ∈ Metric.ball xStar (r / 2) :=
      hxStar.frequently (Metric.ball_mem_nhds xStar (by positivity))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      (hdiff_lim.eventually (Iio_mem_nhds (by positivity : 0 < η * (c * sMin))))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      (hφ_lim.eventually (Iio_mem_nhds (by linarith [mul_pos hη_pos (mul_pos hc hsMin_pos)] :
        L < L + η * (c * sMin))))
    let K := max K₁ K₂
    obtain ⟨m, hmK, hm_in⟩ := Filter.frequently_atTop.mp hfreq_in K
    obtain ⟨n, hmn, hn_out⟩ := Filter.frequently_atTop.mp hfreq_out m
    let q : ℕ := Nat.find (p := fun j ↦ m ≤ j ∧ x j ∉ Metric.ball xStar r) ⟨n, hmn, hn_out⟩
    have hq_spec : m ≤ q ∧ x q ∉ Metric.ball xStar r :=
      Nat.find_spec (⟨n, hmn, hn_out⟩ : ∃ j, m ≤ j ∧ x j ∉ Metric.ball xStar r)
    have hmq_lt : m < q := lt_of_le_of_ne hq_spec.1 fun h ↦ by
      rw [← h] at hq_spec
      exact hq_spec.2 (Metric.ball_subset_ball (by linarith) hm_in)
    have h_in_ball : ∀ k ∈ Finset.Ico m q, x k ∈ Metric.ball xStar r := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      by_contra hk_out
      exact (Nat.find_min (⟨n, hmn, hn_out⟩ : ∃ j, m ≤ j ∧ x j ∉ Metric.ball xStar r) hk.2)
        ⟨hk.1, hk_out⟩
    have hex : r / 2 ≤ ∑ k ∈ Finset.Ico m q, ‖x (k + 1) - x k‖ :=
      dist_sum_ge_of_excursion hmq_lt hm_in hq_spec.2
    have htele :
        l1Penalty f g b W (x m) - l1Penalty f g b W (x q) =
          ∑ k ∈ Finset.Ico m q, (l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1))) :=
      (sum_Ico_sub_succ (φ := fun k ↦ l1Penalty f g b W (x k)) hmq_lt.le).symm
    have hφ_m : l1Penalty f g b W (x m) < L + η * (c * sMin) :=
      hK₂ m ((le_max_right _ _).trans hmK)
    have hφ_q : L ≤ l1Penalty f g b W (x q) :=
      ciInf_le ⟨l1Penalty f g b W yMin, Set.forall_mem_range.mpr hφ_bdd⟩ q
    by_cases hbig : ∃ k ∈ Finset.Ico m q, s₀ < s k ∧ x (k + 1) = x k + d k
    · obtain ⟨k, hkmq, hks_gt, hkeq⟩ := hbig
      have hdrop := (h_accept_in_ball k (h_in_ball k hkmq)).2 hks_gt hkeq
      have h1 := hK₁ k ((le_max_left _ _).trans (hmK.trans (Finset.mem_Ico.mp hkmq).1))
      have h2 : η * (c * sMin) ≤ η * (c * s₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le) hη_pos.le
      linarith
    · push Not at hbig
      have h_each : ∀ k ∈ Finset.Ico m q,
          η * (c / R₀) * ‖x (k + 1) - x k‖ ≤
            l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1)) := fun k hk ↦ by
        by_cases hks : s k ≤ s₀
        · have hacc := (h_accept_in_ball k (h_in_ball k hk)).1 hks
          have hnorm := hstep_norm k
          have hcR : η * (c / R₀) * ‖x (k + 1) - x k‖ ≤ η * (c / R₀) * (R₀ * s k) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
          have hsimp : η * (c / R₀) * (R₀ * s k) = η * (c * s k) := by field_simp
          linarith [hacc.2.2]
        · push Not at hks
          have hupd := hseq.step_update k
          dsimp only at hupd
          split_ifs at hupd
          · exact absurd hupd.1 (hbig k hk hks)
          · have hd_k : l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1)) ≥ 0 :=
              hdrop_nonneg k
            rw [hupd.1, sub_self, norm_zero, mul_zero]
            exact hupd.1 ▸ hd_k
      have hsum_drop : η * (c / R₀) * (r / 2) ≤
          l1Penalty f g b W (x m) - l1Penalty f g b W (x q) := by
        calc
          η * (c / R₀) * (r / 2)
              ≤ η * (c / R₀) * ∑ k ∈ Finset.Ico m q, ‖x (k + 1) - x k‖ :=
                mul_le_mul_of_nonneg_left hex (by positivity)
          _ = ∑ k ∈ Finset.Ico m q, η * (c / R₀) * ‖x (k + 1) - x k‖ := by
                rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ Finset.Ico m q, (l1Penalty f g b W (x k) - l1Penalty f g b W (x (k + 1))) :=
                Finset.sum_le_sum h_each
          _ = l1Penalty f g b W (x m) - l1Penalty f g b W (x q) := htele.symm
      have hdrop_min : η * (c * sMin) ≤ η * (c / R₀) * (r / 2) := by
        have hle : sMin ≤ r / (2 * R₀) := min_le_right _ _
        calc
          η * (c * sMin) ≤ η * (c * (r / (2 * R₀))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hc.le) hη_pos.le
          _ = η * (c / R₀) * (r / 2) := by
            have hR0_ne : R₀ ≠ 0 := hR₀_pos.ne'
            field_simp [hR0_ne]
      linarith

/-- Box-compact specialization of `forall_mem_clusterSet_isL1PenaltyBoxStationary`: on any finite
box `feasibleBox l u`, the constrained level set is automatically compact. -/
theorem forall_mem_clusterSet_isL1PenaltyBoxStationary_of_box [Fintype ι] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ}
    {W η β : ℝ} (hW : 0 ≤ W) (hf : ContDiff ℝ 1 f) (hg : ∀ i, ContDiff ℝ 1 (g i))
    {x : ℕ → EuclideanSpace ℝ ι} {s : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ ι}
    (hseq : IsTrustRegionPSLPSeq l u f g b W η β x s d) :
    (clusterSet x).Nonempty ∧ IsCompact (clusterSet x) ∧ clusterSet x ⊆ feasibleBox l u ∧
      ∀ xStar ∈ clusterSet x, IsL1PenaltyBoxStationary l u f g b W xStar := by
  have hcont : Continuous (l1Penalty f g b W) :=
    continuous_l1Penalty b W hf.continuous fun i ↦ (hg i).continuous
  have hK : IsCompact {y ∈ feasibleBox l u | l1Penalty f g b W y ≤ l1Penalty f g b W (x 0)} :=
    (isCompact_feasibleBox l u).of_isClosed_subset
      ((isClosed_feasibleBox l u).inter (isClosed_le hcont continuous_const))
      (fun _ hy ↦ hy.1)
  exact forall_mem_clusterSet_isL1PenaltyBoxStationary hW hf hg hseq hK

end GlobalConvergence

/-! ### 2. Two-Dimensional Examples and Counterexample -/

section FinTwoWitnesses

private lemma hasFDerivAt_proj_fin2 (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y k)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).hasFDerivAt

private lemma hasFDerivAt_sq_proj_fin2 (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y k ^ 2)
      ((2 * x k) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) x := by
  have hmul := (hasFDerivAt_proj_fin2 k x).fun_mul (hasFDerivAt_proj_fin2 k x)
  have hsmul : x k • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k +
      x k • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k =
      (2 * x k) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k := by
    rw [← add_smul]; congr 1; ring
  have hconv : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y k ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ y k * y k := by
    ext y; exact sq (y k)
  rw [hconv, ← hsmul]
  exact hmul

/-- Two-dimensional PSLP example on `[0, 2]²` with `f(x) = x₀² + x₁²`, `g(x) = x₀ + x₁ - 1`,
`b = 0`, `W = 4`:
1. At `x₀ = (0, 0)` with radius `s = 1/2`, step `d* = (1/2, 1/2)` solves the LP slack subproblem
   with strictly positive predicted reduction `pslpPredRed = 4 > 0`.
2. At `x* = (1/2, 1/2)`, `x*` is stationary for `l1Penalty` on `feasibleBox [0, 2]²`
   (`pslpOptPredRed = 0`). -/
theorem pslp_fin2_positive_witness :
    let l : Fin 2 → ℝ := fun _ ↦ 0
    let u : Fin 2 → ℝ := fun _ ↦ 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 + x 1 - 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let dStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    pslpPredRed f g b 4 x₀ dStar = 4 ∧
      IsMinOn (l1PenaltyModel f g b 4 x₀) (trBox l u x₀ (1 / 2)) dStar ∧
      IsL1PenaltyBoxStationary l u f g b 4 xStar ∧
      pslpOptPredRed l u f g b 4 xStar (1 / 2) = 0 := by
  intro l u f g b x₀ dStar xStar
  have hf_x₀ : fderiv ℝ f x₀ = 0 := by
    have h0 := hasFDerivAt_sq_proj_fin2 0 x₀
    have h1 := hasFDerivAt_sq_proj_fin2 1 x₀
    simp only [x₀, PiLp.zero_apply, mul_zero, zero_smul] at h0 h1
    simpa [f] using (h0.fun_add h1).fderiv
  have hg_deriv : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (g 0) z =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := fun z ↦
    (((hasFDerivAt_proj_fin2 0 z).add (hasFDerivAt_proj_fin2 1 z)).sub_const 1).fderiv
  have hf_xStar :
      fderiv ℝ f xStar =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
    have h0 := hasFDerivAt_sq_proj_fin2 0 xStar
    have h1 := hasFDerivAt_sq_proj_fin2 1 xStar
    have hx0 : 2 * xStar 0 = 1 := by simp [xStar]
    have hx1 : 2 * xStar 1 = 1 := by simp [xStar]
    rw [hx0, one_smul] at h0
    rw [hx1, one_smul] at h1
    exact (h0.fun_add h1).fderiv
  have hpred : pslpPredRed f g b 4 x₀ dStar = 4 := by
    rw [pslpPredRed_def, l1Penalty_apply, l1PenaltyModel_def, hf_x₀]
    have hgd : fderiv ℝ (g 0) x₀ =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := hg_deriv x₀
    simp [f, g, b, x₀, dStar, hgd]
    norm_num
  have hmin0 : IsMinOn (l1PenaltyModel f g b 4 x₀) (trBox l u x₀ (1 / 2)) dStar := by
    intro d _
    change l1PenaltyModel f g b 4 x₀ dStar ≤ l1PenaltyModel f g b 4 x₀ d
    rw [l1PenaltyModel_def, l1PenaltyModel_def, hf_x₀]
    have hgd : fderiv ℝ (g 0) x₀ =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := hg_deriv x₀
    have hm_star :
        f x₀ + (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) dStar +
          4 * ∑ i : Fin 1, |g i x₀ + fderiv ℝ (g i) x₀ dStar - b i| = 0 := by
      simp [f, g, b, x₀, dStar, hgd]
      norm_num
    have hm_d :
        0 ≤ f x₀ + (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) d +
          4 * ∑ i : Fin 1, |g i x₀ + fderiv ℝ (g i) x₀ d - b i| := by
      simp only [f, x₀, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, zero_apply]
      positivity
    linarith
  have hxStar_mem : xStar ∈ feasibleBox l u := fun _ ↦ by
    simp only [xStar, l, u]
    norm_num
  have hstat : IsL1PenaltyBoxStationary l u f g b 4 xStar := by
    refine ⟨hxStar_mem, fun d _ ↦ ?_⟩
    rw [l1Penalty_apply, l1PenaltyModel_def, hf_xStar]
    have hgd : fderiv ℝ (g 0) xStar =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := hg_deriv xStar
    have hfd : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) d = d 0 + d 1 := rfl
    simp only [f, g, b, Fin.sum_univ_one, Fin.isValue, sub_zero, hgd, hfd, xStar]
    norm_num
    linarith [neg_abs_le (d 0 + d 1), abs_nonneg (d 0 + d 1)]
  have hopt0 : pslpOptPredRed l u f g b 4 xStar (1 / 2) = 0 :=
    (isL1PenaltyBoxStationary_iff_pslpOptPredRed_eq_zero (by norm_num) hxStar_mem
      (by norm_num)).mp hstat
  exact ⟨hpred, hmin0, hstat, hopt0⟩

/-- Explicit one-step-to-stationary `IsTrustRegionPSLPSeq` example on `EuclideanSpace ℝ (Fin 2)`:
starting at `(0, 0)` with step `d₀ = (1/2, 1/2)` and constant radius `s = 1/2`, the iterate
sequence satisfies `IsTrustRegionPSLPSeq` and reaches the stationary point `(1/2, 1/2)` in one
step. -/
theorem pslp_fin2_seq_witness :
    let l : Fin 2 → ℝ := fun _ ↦ 0
    let u : Fin 2 → ℝ := fun _ ↦ 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 + x 1 - 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then 0 else xStar
    let s : ℕ → ℝ := fun _ ↦ 1 / 2
    let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then xStar else 0
    IsTrustRegionPSLPSeq l u f g b 4 (1 / 2) (1 / 2) x s d := by
  intro l u f g b xStar x s d
  obtain ⟨hpred, hmin0, hstat, _⟩ := pslp_fin2_positive_witness
  have hx0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleBox l u := fun _ ↦ by
    simp only [PiLp.zero_apply, l, u]; norm_num
  have hxStar_mem : xStar ∈ feasibleBox l u := hstat.1
  have hd0_mem : xStar ∈ trBox l u 0 (1 / 2) := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> simp [xStar, l, u]; norm_num
  have hmin_stat : IsMinOn (l1PenaltyModel f g b 4 xStar) (trBox l u xStar (1 / 2)) 0 := by
    intro d' hd'
    change l1PenaltyModel f g b 4 xStar 0 ≤ l1PenaltyModel f g b 4 xStar d'
    rw [l1PenaltyModel_zero]
    exact ((isL1PenaltyBoxStationary_iff_forall_trBox (by norm_num) (by norm_num)).mp hstat).2
      d' hd'
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun k ↦ ?_, fun _ ↦ by norm_num,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k <;> simp [x, hx0_mem, hxStar_mem]
  · cases k with
    | zero => dsimp only [x, d, s]; exact hd0_mem
    | succ k => dsimp only [x, d, s]; exact zero_mem_trBox hxStar_mem (by norm_num)
  · cases k with
    | zero => dsimp only [x, d, s]; exact hmin0
    | succ k => dsimp only [x, d, s]; exact hmin_stat
  · cases k with
    | zero =>
      dsimp only
      have hact : l1Penalty f g b 4 (x 0) - l1Penalty f g b 4 (x 0 + d 0) = 7 / 2 := by
        simp [x, d, xStar, f, g, b]; norm_num
      have hpr : pslpPredRed f g b 4 (x 0) (d 0) = 4 := by
        dsimp only [x, d]; exact hpred
      rw [hact, hpr, ite_eq_left (by norm_num)]
      simp [x, d, s]
    | succ k =>
      dsimp only
      have hzero : d (k + 1) = 0 := rfl
      rw [hzero, add_zero, sub_self, pslpPredRed_zero, mul_zero, ite_eq_left le_rfl]
      simp [x, s]

/-- **Negative sharpness witness (fixed-step SLP oscillation without merit-ratio shrinking)**:
with `f(x) = x₀²`, `g(x) = x₀`, `b = 0`, `W = 0`, box `[-1, 1] × {0}`, and fixed radius `s = 2`
starting at `x₀ = (1, 0)`, exact minimization of `l1PenaltyModel` alternates between `(1, 0)` and
`(-1, 0)` forever without converging to any stationary point (e.g. `(0, 0)`). -/
theorem pslp_fin2_no_ratio_oscillation :
    let l : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 0
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let pPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    let pNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -1 else 0)
    let dNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -2 else 0)
    let dPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 else 0)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if Even k then pPos else pNeg
    (∀ k, x k ∈ feasibleBox l u) ∧
    (∀ k, IsMinOn (l1PenaltyModel f g b 0 (x k)) (trBox l u (x k) 2)
      (if Even k then dNeg else dPos)) ∧
    (∀ k, x (k + 1) = x k + (if Even k then dNeg else dPos)) ∧
    (∀ y ∈ clusterSet x, ¬ IsL1PenaltyBoxStationary l u f g b 0 y) := by
  intro l u f g b pPos pNeg dNeg dPos x
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f z = (2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := fun z ↦
    (hasFDerivAt_sq_proj_fin2 0 z).fderiv
  have hx_mem : ∀ k, x k ∈ feasibleBox l u := fun k j ↦ by
    dsimp [x]
    split_ifs <;> fin_cases j <;> simp [pPos, pNeg, l, u]
  have hstep_eq : ∀ k, x (k + 1) = x k + (if Even k then dNeg else dPos) := fun k ↦ by
    dsimp [x]
    have hpar : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [hpar] using hk
      rw [ite_eq_right hk1, ite_eq_left hk, ite_eq_left hk]
      ext j; fin_cases j <;> simp [pPos, pNeg, dNeg]; norm_num
    · have hk1 : Even (k + 1) := by simpa [hpar] using hk
      rw [ite_eq_left hk1, ite_eq_right hk, ite_eq_right hk]
      ext j; fin_cases j <;> simp [pPos, pNeg, dPos]; norm_num
  have hmin : ∀ k, IsMinOn (l1PenaltyModel f g b 0 (x k)) (trBox l u (x k) 2)
      (if Even k then dNeg else dPos) := fun k d hd ↦ by
    change l1PenaltyModel f g b 0 (x k) (if Even k then dNeg else dPos) ≤
      l1PenaltyModel f g b 0 (x k) d
    rw [l1PenaltyModel_def, l1PenaltyModel_def, zero_mul, zero_mul, add_zero, add_zero, hf_grad]
    dsimp only [x]
    have hp0 : pPos 0 = 1 := by simp [pPos]
    have hn0 : pNeg 0 = -1 := by simp [pNeg]
    have hd_neg0 : dNeg 0 = -2 := by simp [dNeg]
    have hd_pos0 : dPos 0 = 2 := by simp [dPos]
    have hd_box := hd.2 0
    simp only [PiLp.add_apply, l, u, Fin.isValue, ↓reduceIte] at hd_box
    by_cases hk : Even k
    · simp_rw [ite_eq_left hk]
      change -1 ≤ (if Even k then pPos else pNeg) 0 + d 0 ∧
        (if Even k then pPos else pNeg) 0 + d 0 ≤ 1 at hd_box
      rw [ite_eq_left hk, hp0] at hd_box
      simp only [f, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, hp0, hd_neg0]
      linarith [hd_box.1]
    · simp_rw [ite_eq_right hk]
      change -1 ≤ (if Even k then pPos else pNeg) 0 + d 0 ∧
        (if Even k then pPos else pNeg) 0 + d 0 ≤ 1 at hd_box
      rw [ite_eq_right hk, hn0] at hd_box
      simp only [f, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, hn0, hd_pos0]
      linarith [hd_box.2]
  have hnot_stat : ∀ y ∈ clusterSet x, ¬ IsL1PenaltyBoxStationary l u f g b 0 y := by
    intro y hy hstat
    have hmem_pair : ∀ k, x k ∈ ({pPos, pNeg} : Set (EuclideanSpace ℝ (Fin 2))) := fun k ↦ by
      dsimp [x]; split_ifs <;> simp
    have hcl : IsClosed ({pPos, pNeg} : Set (EuclideanSpace ℝ (Fin 2))) :=
      isClosed_singleton.union isClosed_singleton
    have hy_pair := clusterSet_subset_of_eventually_mem hcl (Eventually.of_forall hmem_pair) hy
    rcases hy_pair with rfl | rfl
    · have h0 := hstat.2 (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0)) ?_
      · rw [l1Penalty_apply, l1PenaltyModel_def, hf_grad] at h0
        simp [f, pPos] at h0
        norm_num at h0
      · refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp [pPos, l, u]
    · have h0 := hstat.2 (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) ?_
      · rw [l1Penalty_apply, l1PenaltyModel_def, hf_grad] at h0
        simp [f, pNeg] at h0
        norm_num at h0
      · refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp [pNeg, l, u]
  exact ⟨hx_mem, hmin, hstep_eq, hnot_stat⟩

end FinTwoWitnesses

end Optimization
