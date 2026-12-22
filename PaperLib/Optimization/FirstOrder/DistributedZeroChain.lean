/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ZeroChain
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Distributed Cyclic Zero-Chain Partition and Strict Pre-Discovery Lower Bounds

Extends `PaperLib.Optimization.FirstOrder.ZeroChain` with zero-threshold support-progress
lemmas, the strict unit gradient lower bound `1 < ‖gradient (arjevaniHardChain d) x‖` prior to
full coordinate discovery, and the cyclic `n`-worker block decomposition `arjevaniHardChainWorker`
of `arjevaniHardChain` on `EuclideanSpace ℝ (Fin d)` (Carmon, Duchi, Hinder, and Sidford 2020;
Arjevani, Carmon, Duchi, Foster, Srebro, and Woodworth 2022).

## Main declarations

- **Zero-threshold progress & strict gradient lower bound**:
  `Optimization.progressIndex_zero_le_iff`, `Optimization.apply_eq_zero_of_progressIndex_zero_le`,
  `Optimization.gradient_arjevaniHardChain`, `Optimization.norm_gradient_arjevaniHardChain_sub_le`,
  `Optimization.one_lt_norm_gradient_arjevaniHardChain_of_progressIndex_lt`.
- **Pairwise link & cyclic `n`-worker partition**: `Optimization.arjevaniLink`,
  `Optimization.arjevaniHardChainWorker`, `Optimization.arjevaniHardChainWorkerGrad`,
  `Optimization.sum_arjevaniHardChainWorker`, `Optimization.avg_mul_arjevaniHardChainWorker`,
  `Optimization.hasFDerivAt_arjevaniHardChainWorker`,
  `Optimization.gradient_arjevaniHardChainWorker`,
  `Optimization.hasLipschitzGrad_arjevaniHardChainWorker`,
  `Optimization.norm_gradient_arjevaniHardChainWorker_sub_le`,
  `Optimization.abs_gradient_arjevaniHardChainWorker_apply_le`,
  `Optimization.progressIndex_gradient_arjevaniHardChainWorker_le_of_mod_ne`,
  `Optimization.mapsTo_gradient_arjevaniHardChainWorker_pred_of_two_le`.
- **Non-vacuity & sharpness witnesses**:
  `Optimization.exists_arjevaniHardChainWorker_selective_witness`,
  `Optimization.exists_arjevaniHardChain_strict_unit_witness`.

## References

* Kaja Gruntkowska, Alexander Tyurin, Peter Richtárik, *Improving the Worst-Case Bidirectional
  Communication Complexity for Nonconvex Distributed Optimization under Function Similarity*,
  arXiv:2402.06412 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators RealInnerProductSpace

namespace Optimization

/-! ### 1. Zero-Threshold Coordinate Progress Helpers -/

/-- Every coordinate at or past `progressIndex 0 x` vanishes. -/
theorem apply_eq_zero_of_progressIndex_zero_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (h : progressIndex 0 x ≤ i.val) : x i = 0 :=
  abs_nonpos_iff.mp (abs_le_of_progressIndex_le i h)

/-- `progressIndex 0 x ≤ q` holds iff every coordinate with index `≥ q` vanishes. -/
theorem progressIndex_zero_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {q : ℕ} :
    progressIndex 0 x ≤ q ↔ ∀ i : Fin d, q ≤ i.val → x i = 0 := by
  refine ⟨fun h i hi ↦ apply_eq_zero_of_progressIndex_zero_le (le_trans h hi), fun h ↦ ?_⟩
  exact progressIndex_le_of_support_lt le_rfl fun i hne ↦ by
    by_contra! hge; exact hne (h i hge)

/-- `progressIndex 0 x = 0` holds iff `x = 0`. -/
@[simp]
theorem progressIndex_zero_eq_zero_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    progressIndex 0 x = 0 ↔ x = 0 := by
  rw [progressIndex_eq_zero_iff]
  exact ⟨fun h ↦ by ext i; exact abs_nonpos_iff.mp (h i), fun h i ↦ by simp [h]⟩

/-- Scalar multiplication never increases `progressIndex 0`. -/
theorem progressIndex_zero_smul_le {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    progressIndex 0 (c • x) ≤ progressIndex 0 x :=
  progressIndex_zero_le_iff.mpr fun i hi ↦ by
    simp [apply_eq_zero_of_progressIndex_zero_le hi]

/-- Nonzero scalar multiplication preserves `progressIndex 0`. -/
@[simp]
theorem progressIndex_zero_smul_of_ne_zero {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : progressIndex 0 (c • x) = progressIndex 0 x := by
  refine le_antisymm (progressIndex_zero_smul_le c x) ?_
  have h := progressIndex_zero_smul_le c⁻¹ (c • x)
  rwa [inv_smul_smul₀ hc] at h

/-- Subadditivity of `progressIndex 0` under vector addition. -/
theorem progressIndex_zero_add_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    progressIndex 0 (x + y) ≤ max (progressIndex 0 x) (progressIndex 0 y) :=
  progressIndex_zero_le_iff.mpr fun _ hi ↦ by
    simp [apply_eq_zero_of_progressIndex_zero_le (le_trans (le_max_left _ _) hi),
      apply_eq_zero_of_progressIndex_zero_le (le_trans (le_max_right _ _) hi)]

/-! ### 2. Gradient Bridge and Strict Pre-Discovery Lower Bound for `arjevaniHardChain` -/

/-- `arjevaniHardChain d` is everywhere differentiable on `EuclideanSpace ℝ (Fin d)`. -/
theorem differentiable_arjevaniHardChain (d : ℕ) : Differentiable ℝ (arjevaniHardChain d) :=
  fun x ↦ (hasFDerivAt_arjevaniHardChain d x).differentiableAt

/-- Explicit gradient identity `gradient (arjevaniHardChain d) x = arjevaniHardChainGrad d x`. -/
theorem gradient_arjevaniHardChain (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (arjevaniHardChain d) x = arjevaniHardChainGrad d x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hasFDerivAt_arjevaniHardChain d x using 1
  ext v; simp

/-- `152`-smoothness of `arjevaniHardChain d` in terms of Mathlib `gradient`. -/
theorem norm_gradient_arjevaniHardChain_sub_le (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (arjevaniHardChain d) x - gradient (arjevaniHardChain d) y‖ ≤ 152 * ‖x - y‖ := by
  rw [gradient_arjevaniHardChain, gradient_arjevaniHardChain]
  exact (hasLipschitzGrad_arjevaniHardChain d).lipschitz x y

private lemma one_lt_arjevaniPhiDeriv_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    1 < arjevaniPhiDeriv t := by
  have ht2 : t ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  rw [arjevaniPhiDeriv_def, show Real.sqrt (Real.exp 1) = Real.exp (1 / 2) by
    rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, ← Real.exp_natCast_mul]; norm_num, ← Real.exp_add]
  exact Real.one_lt_exp_iff.mpr (by linarith)

private lemma one_le_arjevaniPsi_of_one_le {t : ℝ} (ht : 1 ≤ t) : 1 ≤ arjevaniPsi t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · exact (one_lt_arjevaniPsi_of_one_lt hlt).le

private lemma arjevaniPsi_eq_zero_or_neg_eq_zero (t : ℝ) :
    arjevaniPsi t = 0 ∨ arjevaniPsi (-t) = 0 :=
  (le_or_gt t (1 / 2)).elim (fun h ↦ Or.inl (arjevaniPsi_of_le_half h))
    fun h ↦ Or.inr (arjevaniPsi_of_le_half (by linarith))

private lemma arjevaniPsiDeriv_eq_zero_or_neg_eq_zero (t : ℝ) :
    arjevaniPsiDeriv t = 0 ∨ arjevaniPsiDeriv (-t) = 0 :=
  (le_or_gt t (1 / 2)).elim (fun h ↦ Or.inl (arjevaniPsiDeriv_of_le_half h))
    fun h ↦ Or.inr (arjevaniPsiDeriv_of_le_half (by linarith))

private lemma arjevaniPsiDeriv2_eq_zero_or_neg_eq_zero (t : ℝ) :
    arjevaniPsiDeriv2 t = 0 ∨ arjevaniPsiDeriv2 (-t) = 0 :=
  (le_or_gt t (1 / 2)).elim (fun h ↦ Or.inl (arjevaniPsiDeriv2_of_le_half h))
    fun h ↦ Or.inr (arjevaniPsiDeriv2_of_le_half (by linarith))

/-- Strict unit Euclidean gradient lower bound `1 < ‖arjevaniHardChainGrad d x‖` whenever
`progressIndex 0 x < d`. -/
theorem one_lt_norm_arjevaniHardChainGrad_of_progressIndex_lt {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (h : progressIndex 0 x < d) :
    1 < ‖arjevaniHardChainGrad d x‖ := by
  classical
  have hxp0 : x ⟨progressIndex 0 x, h⟩ = 0 :=
    apply_eq_zero_of_progressIndex_zero_le (i := ⟨progressIndex 0 x, h⟩) le_rfl
  have hex : ∃ j : ℕ, ∃ hj : j < d, |x ⟨j, hj⟩| < 1 := ⟨progressIndex 0 x, h, by simp [hxp0]⟩
  set j := Nat.find hex
  obtain ⟨hj, hxj⟩ := Nat.find_spec hex
  have hmin : ∀ m < j, ∀ hm : m < d, 1 ≤ |x ⟨m, hm⟩| := fun m hm hmd ↦ by
    by_contra! hlt
    exact Nat.find_min hex hm ⟨hmd, hlt⟩
  have hcoord_lt : arjevaniHardChainGrad d x ⟨j, hj⟩ < -1 := by
    rw [arjevaniHardChainGrad_apply]; dsimp only
    have hright_nonpos :
        (if hj1 : j + 1 < d then
          -arjevaniPsiDeriv (-x ⟨j, hj⟩) * arjevaniPhi (-x ⟨j + 1, hj1⟩) -
            arjevaniPsiDeriv (x ⟨j, hj⟩) * arjevaniPhi (x ⟨j + 1, hj1⟩)
        else 0) ≤ 0 := by
      split_ifs with hj1
      · linarith [mul_nonneg (arjevaniPsiDeriv_nonneg (-x ⟨j, hj⟩))
            (arjevaniPhi_pos (-x ⟨j + 1, hj1⟩)).le,
          mul_nonneg (arjevaniPsiDeriv_nonneg (x ⟨j, hj⟩))
            (arjevaniPhi_pos (x ⟨j + 1, hj1⟩)).le]
      · exact le_rfl
    have hleft_lt :
        (if j = 0 then -arjevaniPhiDeriv (x ⟨j, hj⟩)
        else -arjevaniPsi (-x ⟨j - 1, by omega⟩) * arjevaniPhiDeriv (-x ⟨j, hj⟩) -
          arjevaniPsi (x ⟨j - 1, by omega⟩) * arjevaniPhiDeriv (x ⟨j, hj⟩)) < -1 := by
      split_ifs with hj0
      · linarith [one_lt_arjevaniPhiDeriv_of_abs_lt_one hxj]
      · have hw : 1 ≤ |x ⟨j - 1, by omega⟩| := hmin (j - 1) (by omega) (by omega)
        have hdp := one_lt_arjevaniPhiDeriv_of_abs_lt_one hxj
        have hdn : 1 < arjevaniPhiDeriv (-x ⟨j, hj⟩) :=
          one_lt_arjevaniPhiDeriv_of_abs_lt_one (by simpa using hxj)
        rcases le_abs.mp hw with hw1 | hw1
        · nlinarith [one_le_arjevaniPsi_of_one_le hw1,
            mul_nonneg (arjevaniPsi_nonneg (-x ⟨j - 1, by omega⟩))
              (arjevaniPhiDeriv_pos (-x ⟨j, hj⟩)).le]
        · nlinarith [one_le_arjevaniPsi_of_one_le hw1,
            mul_nonneg (arjevaniPsi_nonneg (x ⟨j - 1, by omega⟩))
              (arjevaniPhiDeriv_pos (x ⟨j, hj⟩)).le]
    linarith
  have hle := PiLp.norm_apply_le (arjevaniHardChainGrad d x) ⟨j, hj⟩
  rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at hle
  linarith

/-- Strict unit Euclidean gradient lower bound `1 < ‖gradient (arjevaniHardChain d) x‖` whenever
`progressIndex 0 x < d`. -/
theorem one_lt_norm_gradient_arjevaniHardChain_of_progressIndex_lt {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (h : progressIndex 0 x < d) :
    1 < ‖gradient (arjevaniHardChain d) x‖ := by
  rw [gradient_arjevaniHardChain]
  exact one_lt_norm_arjevaniHardChainGrad_of_progressIndex_lt h

/-! ### 3. Pairwise Coupling Link and Cyclic `n`-Worker Block Partition -/

/-- Pairwise zero-chain coupling link `Ψ(-u) Φ(-v) - Ψ(u) Φ(v)`. -/
def arjevaniLink (u v : ℝ) : ℝ :=
  arjevaniPsi (-u) * arjevaniPhi (-v) - arjevaniPsi u * arjevaniPhi v

theorem arjevaniLink_def (u v : ℝ) :
    arjevaniLink u v = arjevaniPsi (-u) * arjevaniPhi (-v) - arjevaniPsi u * arjevaniPhi v := by
  unfold arjevaniLink; rfl

@[simp]
theorem arjevaniLink_apply (u v : ℝ) :
    arjevaniLink u v = arjevaniPsi (-u) * arjevaniPhi (-v) - arjevaniPsi u * arjevaniPhi v := by
  unfold arjevaniLink; rfl

theorem arjevaniLink_zero_left (v : ℝ) : arjevaniLink 0 v = 0 := by
  simp

/-- Cyclic `n`-worker block-partitioned component `F_{n, d, i}` of `arjevaniHardChain d`. -/
def arjevaniHardChainWorker (n d : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 0 < d then
    (if i.val = 0 then -arjevaniPsi 1 * arjevaniPhi (x ⟨0, hd⟩) else 0) +
      ∑ j : Fin (d - 1),
        if (j.val + 1) % n = i.val then
          arjevaniLink (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩)
        else 0
  else 0

theorem arjevaniHardChainWorker_def (n d : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    arjevaniHardChainWorker n d i x =
      if hd : 0 < d then
        (if i.val = 0 then -arjevaniPsi 1 * arjevaniPhi (x ⟨0, hd⟩) else 0) +
          ∑ j : Fin (d - 1),
            if (j.val + 1) % n = i.val then
              arjevaniLink (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩)
            else 0
      else 0 := by
  unfold arjevaniHardChainWorker; rfl

@[simp]
theorem arjevaniHardChainWorker_zero_dim (n : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin 0)) : arjevaniHardChainWorker n 0 i x = 0 := by
  simp [arjevaniHardChainWorker_def]

private def workerGradLeft (n d : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ℝ :=
  if k.val = 0 then
    if i.val = 0 then -arjevaniPhiDeriv (x k) else 0
  else if k.val % n = i.val then
    -arjevaniPsi (-x ⟨k.val - 1, by omega⟩) * arjevaniPhiDeriv (-x k) -
      arjevaniPsi (x ⟨k.val - 1, by omega⟩) * arjevaniPhiDeriv (x k)
  else 0

private def workerGradRight (n d : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ℝ :=
  if hk1 : k.val + 1 < d then
    if (k.val + 1) % n = i.val then
      -arjevaniPsiDeriv (-x k) * arjevaniPhi (-x ⟨k.val + 1, hk1⟩) -
        arjevaniPsiDeriv (x k) * arjevaniPhi (x ⟨k.val + 1, hk1⟩)
    else 0
  else 0

/-- Explicit gradient vector field of `arjevaniHardChainWorker n d i`. -/
def arjevaniHardChainWorkerGrad (n d : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ workerGradLeft n d i x k + workerGradRight n d i x k

theorem arjevaniHardChainWorkerGrad_def (n d : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    arjevaniHardChainWorkerGrad n d i x =
      WithLp.toLp 2 fun k : Fin d ↦
        (if k.val = 0 then
          if i.val = 0 then -arjevaniPsi 1 * arjevaniPhiDeriv (x k) else 0
        else if k.val % n = i.val then
          -arjevaniPsi (-x ⟨k.val - 1, by omega⟩) * arjevaniPhiDeriv (-x k) -
            arjevaniPsi (x ⟨k.val - 1, by omega⟩) * arjevaniPhiDeriv (x k)
        else 0) +
        (if hk1 : k.val + 1 < d then
          if (k.val + 1) % n = i.val then
            -arjevaniPsiDeriv (-x k) * arjevaniPhi (-x ⟨k.val + 1, hk1⟩) -
              arjevaniPsiDeriv (x k) * arjevaniPhi (x ⟨k.val + 1, hk1⟩)
          else 0
        else 0) := by
  ext k; simp [arjevaniHardChainWorkerGrad, workerGradLeft, workerGradRight]

/-- Coordinatewise formula for `arjevaniHardChainWorkerGrad n d i x k`. -/
@[simp]
theorem arjevaniHardChainWorkerGrad_apply (n d : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    arjevaniHardChainWorkerGrad n d i x k =
      (if k.val = 0 then
        if i.val = 0 then -arjevaniPhiDeriv (x k) else 0
      else if k.val % n = i.val then
        -arjevaniPsi (-x ⟨k.val - 1, by omega⟩) * arjevaniPhiDeriv (-x k) -
          arjevaniPsi (x ⟨k.val - 1, by omega⟩) * arjevaniPhiDeriv (x k)
      else 0) +
      (if hk1 : k.val + 1 < d then
        if (k.val + 1) % n = i.val then
          -arjevaniPsiDeriv (-x k) * arjevaniPhi (-x ⟨k.val + 1, hk1⟩) -
            arjevaniPsiDeriv (x k) * arjevaniPhi (x ⟨k.val + 1, hk1⟩)
        else 0
      else 0) := by
  unfold arjevaniHardChainWorkerGrad workerGradLeft workerGradRight; rfl

private lemma arjevaniHardChainWorkerGrad_eq_add (n d : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    arjevaniHardChainWorkerGrad n d i x k =
      workerGradLeft n d i x k + workerGradRight n d i x k := by
  unfold arjevaniHardChainWorkerGrad; rfl

private lemma hasDerivAt_neg_comp' {f f' : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (u : ℝ) : HasDerivAt (fun w : ℝ ↦ f (-w)) (-f' (-u)) u := by
  simpa [Function.comp_def, mul_neg_one] using (hf (-u)).comp u (hasDerivAt_id u).neg

/-- Summing `arjevaniHardChainWorker n d i x` across all `n > 0` workers recovers
`arjevaniHardChain d x`. -/
theorem sum_arjevaniHardChainWorker {n : ℕ} (hn : 0 < n) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, arjevaniHardChainWorker n d i x = arjevaniHardChain d x := by
  by_cases hd : 0 < d
  · simp only [arjevaniHardChainWorker_def, arjevaniHardChain_def, hd, dite_true,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · exact fun i _ hne ↦ ite_eq_right_iff.mpr fun hi0 ↦ absurd (Fin.ext hi0) hne
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩]
      · simp [arjevaniLink]
      · exact fun i _ hne ↦ ite_eq_right_iff.mpr fun hmod ↦ absurd (Fin.ext hmod.symm) hne
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · simp [arjevaniHardChainWorker_def, arjevaniHardChain_def, hd]

/-- Empirical worker average identity `(1 / n) ∑ (n * F_{n, d, i}(x)) = arjevaniHardChain d x`. -/
theorem avg_mul_arjevaniHardChainWorker {n : ℕ} (hn : 0 < n) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (n : ℝ) * arjevaniHardChainWorker n d i x =
      arjevaniHardChain d x := by
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne'),
    sum_arjevaniHardChainWorker hn]

/-- `arjevaniHardChainWorker n d i` is everywhere Fréchet differentiable with gradient
`arjevaniHardChainWorkerGrad n d i`. -/
theorem hasFDerivAt_arjevaniHardChainWorker (n d : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (arjevaniHardChainWorker n d i)
      (innerSL ℝ (arjevaniHardChainWorkerGrad n d i x)) x := by
  cases d with
  | zero =>
    have hfun : arjevaniHardChainWorker n 0 i = fun _ ↦ (0 : ℝ) :=
      funext (arjevaniHardChainWorker_zero_dim n i)
    have hgrad : arjevaniHardChainWorkerGrad n 0 i x = 0 := by ext k; exact Fin.elim0 k
    rw [hfun, hgrad, map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  | succ m =>
    have hcoord : ∀ k : Fin (m + 1),
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z k)
          (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have h0 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
          if i.val = 0 then -arjevaniPsi 1 * arjevaniPhi (z 0) else 0)
        ((if i.val = 0 then -arjevaniPsi 1 * arjevaniPhiDeriv (x 0) else 0) •
          EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
      by_cases hi0 : i.val = 0
      · simp only [hi0, ite_true]
        simpa [Function.comp_def, smul_smul] using
          ((hasDerivAt_arjevaniPhi (x 0)).comp_hasFDerivAt x (hcoord 0)).const_mul
            (-arjevaniPsi 1)
      · simp only [hi0, ite_false, zero_smul]
        exact hasFDerivAt_const (0 : ℝ) x
    have hpair : ∀ j : Fin m, HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
          if (j.val + 1) % n = i.val then
            arjevaniLink (z j.castSucc) (z j.succ)
          else 0)
        ((if (j.val + 1) % n = i.val then workerGradRight n (m + 1) i x j.castSucc else 0) •
            EuclideanSpace.proj (𝕜 := ℝ) j.castSucc +
          (if (j.val + 1) % n = i.val then workerGradLeft n (m + 1) i x j.succ else 0) •
            EuclideanSpace.proj (𝕜 := ℝ) j.succ) x := fun j ↦ by
      by_cases hmod : (j.val + 1) % n = i.val
      · simp only [hmod, ite_true]
        have hpn := (hasDerivAt_neg_comp' hasDerivAt_arjevaniPsi (x j.castSucc)).comp_hasFDerivAt
          x (hcoord j.castSucc)
        have hfn := (hasDerivAt_neg_comp' hasDerivAt_arjevaniPhi (x j.succ)).comp_hasFDerivAt
          x (hcoord j.succ)
        have hpp := (hasDerivAt_arjevaniPsi (x j.castSucc)).comp_hasFDerivAt x
          (hcoord j.castSucc)
        have hfp := (hasDerivAt_arjevaniPhi (x j.succ)).comp_hasFDerivAt x (hcoord j.succ)
        refine (((hpn.mul hfn).sub (hpp.mul hfp)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
        ext v
        have hj_cast : j.castSucc.val + 1 < m + 1 := by simp [Fin.val_castSucc]
        have hmod' : (j.castSucc.val + 1) % n = i.val := by simpa using hmod
        have hmod_s : j.succ.val % n = i.val := by simpa using hmod
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
          workerGradRight, workerGradLeft, dite_eq_left hj_cast, hmod', ite_true,
          Function.comp_apply]
        rw [ite_eq_right (by simp : j.succ.val ≠ 0), ite_eq_left hmod_s]
        change _ = (-arjevaniPsiDeriv (-x j.castSucc) * arjevaniPhi (-x ⟨j.castSucc.val + 1,
            hj_cast⟩) - arjevaniPsiDeriv (x j.castSucc) * arjevaniPhi (x ⟨j.castSucc.val + 1,
            hj_cast⟩)) * v j.castSucc +
          (-arjevaniPsi (-x ⟨j.succ.val - 1, by omega⟩) * arjevaniPhiDeriv (-x j.succ) -
            arjevaniPsi (x ⟨j.succ.val - 1, by omega⟩) * arjevaniPhiDeriv (x j.succ)) * v j.succ
        have hs : (⟨j.castSucc.val + 1, hj_cast⟩ : Fin (m + 1)) = j.succ := rfl
        have hp : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
        rw [hs, hp]; ring
      · simp only [hmod, ite_false, zero_smul, add_zero]
        exact hasFDerivAt_const (0 : ℝ) x
    have htot :=
      (h0.add (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hpair j)).congr_of_eventuallyEq
      (f₁ := arjevaniHardChainWorker n (m + 1) i)
      (Eventually.of_forall fun z ↦ by
        simp only [Pi.add_apply, Finset.sum_apply, arjevaniHardChainWorker_def, Nat.succ_pos,
          dite_true]
        rfl)
    refine htot.congr_fderiv ?_
    ext v
    simp only [add_apply, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      arjevaniHardChainWorkerGrad_eq_add]
    have hcomm : ∑ k : Fin (m + 1),
          v k * (workerGradLeft n (m + 1) i x k + workerGradRight n (m + 1) i x k) =
        ∑ k : Fin (m + 1),
          (workerGradLeft n (m + 1) i x k + workerGradRight n (m + 1) i x k) * v k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hsplit : ∑ k : Fin (m + 1),
          (workerGradLeft n (m + 1) i x k + workerGradRight n (m + 1) i x k) * v k =
        (∑ k : Fin (m + 1), workerGradLeft n (m + 1) i x k * v k) +
          ∑ k : Fin (m + 1), workerGradRight n (m + 1) i x k * v k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hleft_sum : ∑ k : Fin (m + 1), workerGradLeft n (m + 1) i x k * v k =
        (if i.val = 0 then -arjevaniPsi 1 * arjevaniPhiDeriv (x 0) else 0) * v 0 +
          ∑ j : Fin m,
            (if (j.val + 1) % n = i.val then workerGradLeft n (m + 1) i x j.succ else 0) *
              v j.succ := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp [workerGradLeft]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hmod : (j.val + 1) % n = i.val
        · simp [hmod]
        · simp [hmod, workerGradLeft]
    have hright_sum : ∑ k : Fin (m + 1), workerGradRight n (m + 1) i x k * v k =
        ∑ j : Fin m,
          (if (j.val + 1) % n = i.val then workerGradRight n (m + 1) i x j.castSucc else 0) *
            v j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      have hlast : workerGradRight n (m + 1) i x (Fin.last m) = 0 := by
        simp [workerGradRight]
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hmod : (j.val + 1) % n = i.val
      · simp [hmod]
      · simp [hmod, workerGradRight]
    rw [hcomm, hsplit, hleft_sum, hright_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem differentiable_arjevaniHardChainWorker (n d : ℕ) (i : Fin n) :
    Differentiable ℝ (arjevaniHardChainWorker n d i) :=
  fun x ↦ (hasFDerivAt_arjevaniHardChainWorker n d i x).differentiableAt

/-- Explicit Euclidean gradient identity for `arjevaniHardChainWorker n d i`. -/
theorem gradient_arjevaniHardChainWorker (n d : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (arjevaniHardChainWorker n d i) x = arjevaniHardChainWorkerGrad n d i x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hasFDerivAt_arjevaniHardChainWorker n d i x using 1
  ext v; simp

/-- Summing worker gradients across all `n > 0` workers recovers `gradient (arjevaniHardChain d) x`.
-/
theorem sum_gradient_arjevaniHardChainWorker {n : ℕ} (hn : 0 < n) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, gradient (arjevaniHardChainWorker n d i) x =
      gradient (arjevaniHardChain d) x := by
  have hsum : HasGradientAt (fun y ↦ ∑ i : Fin n, arjevaniHardChainWorker n d i y)
      (∑ i : Fin n, gradient (arjevaniHardChainWorker n d i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      hasGradientAt_iff_hasFDerivAt.mp
        (differentiable_arjevaniHardChainWorker n d i x).hasGradientAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  rw [show (fun y ↦ ∑ i : Fin n, arjevaniHardChainWorker n d i y) = arjevaniHardChain d from
    funext (sum_arjevaniHardChainWorker hn d)] at hsum
  exact hsum.gradient.symm

/-! ### 4. Smoothness (`152`) and Coordinatewise Gradient Bound (`23`) for Workers -/

private lemma sqrt_two_pi_exp_le' :
    Real.sqrt (2 * Real.pi * Real.exp 1) ≤ 4133 / 1000 := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hmul : 2 * Real.pi * Real.exp 1 ≤ (4133 / 1000 : ℝ) ^ 2 := by
    have h1 : 2 * Real.pi * Real.exp 1 < 2 * (31416 / 10000) * (27182818286 / 10000000000) :=
      (mul_lt_mul_of_pos_left he (by positivity)).trans (by gcongr)
    linarith [show (2 * (31416 / 10000 : ℝ) * (27182818286 / 10000000000)) ≤
      (4133 / 1000 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hmul⟩

private lemma sqrt_fifty_four_le' : Real.sqrt 54 ≤ 735 / 100 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma sqrt_exp_one_le' : Real.sqrt (Real.exp 1) ≤ 165 / 100 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩

private lemma psiDeriv_mul_phiDeriv_le' (a b : ℝ) :
    arjevaniPsiDeriv a * arjevaniPhiDeriv b ≤ 735 / 100 := by
  have hmul : arjevaniPsiDeriv a * arjevaniPhiDeriv b ≤ Real.sqrt 54 :=
    (mul_le_mul (arjevaniPsiDeriv_le a) (arjevaniPhiDeriv_le b)
      (arjevaniPhiDeriv_pos b).le (by positivity)).trans_eq
      (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne')
  exact hmul.trans sqrt_fifty_four_le'

private lemma psiDeriv_mul_phi_le' (a b : ℝ) :
    arjevaniPsiDeriv a * arjevaniPhi b ≤ 1843 / 100 := by
  have hsqrt_e : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hprod_sqrt : (Real.sqrt 54 / Real.sqrt (Real.exp 1)) * Real.sqrt (2 * Real.pi * Real.exp 1) =
      Real.sqrt (108 * Real.pi) := by
    rw [show 2 * Real.pi * Real.exp 1 = (2 * Real.pi) * Real.exp 1 by ring,
      Real.sqrt_mul (by positivity), div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ _ hsqrt_e.ne', ← Real.sqrt_mul (by norm_num)]
    congr 1; ring
  have hmul : arjevaniPsiDeriv a * arjevaniPhi b ≤ Real.sqrt (108 * Real.pi) :=
    (mul_le_mul (arjevaniPsiDeriv_le a) (arjevaniPhi_lt b).le (arjevaniPhi_pos b).le
      (by positivity)).trans_eq hprod_sqrt
  exact hmul.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d4]⟩)

private lemma mvt_abs_le' (f f' : ℝ → ℝ) {C : ℝ} (hd : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hbd : ∀ u : ℝ, |f' u| ≤ C) (s t : ℝ) : |f s - f t| ≤ C * |s - t| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f)
    (fun u _ ↦ (hd u).differentiableAt)
    (fun u _ ↦ by rw [(hd u).deriv, Real.norm_eq_abs]; exact hbd u) (mem_univ t) (mem_univ s)

private def pairA' (u v : ℝ) : ℝ :=
  arjevaniPsi (-u) * arjevaniPhiDeriv (-v) + arjevaniPsi u * arjevaniPhiDeriv v

private def pairB' (u v : ℝ) : ℝ :=
  arjevaniPsiDeriv (-u) * arjevaniPhi (-v) + arjevaniPsiDeriv u * arjevaniPhi v

private lemma abs_sub_le_max_of_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |b - a| ≤ max a b :=
  abs_le.mpr ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩

private lemma abs_pairA_sub_le' (u₁ u₂ v₁ v₂ : ℝ) :
    |pairA' u₁ v₁ - pairA' u₂ v₂| ≤ (735 / 100) * |u₁ - u₂| + Real.exp 1 * |v₁ - v₂| := by
  have hu : |pairA' u₁ v₁ - pairA' u₂ v₁| ≤ (735 / 100) * |u₁ - u₂| := by
    refine mvt_abs_le' (fun w ↦ pairA' w v₁) (fun u ↦ arjevaniPsiDeriv u * arjevaniPhiDeriv v₁ -
        arjevaniPsiDeriv (-u) * arjevaniPhiDeriv (-v₁)) (fun u ↦ ?_) (fun u ↦ ?_) u₁ u₂
    · convert ((hasDerivAt_neg_comp' hasDerivAt_arjevaniPsi u).mul_const
          (arjevaniPhiDeriv (-v₁))).add
        ((hasDerivAt_arjevaniPsi u).mul_const (arjevaniPhiDeriv v₁)) using 1
      · ext w; rfl
      · ring
    · exact (abs_sub_le_max_of_nonneg' (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le) (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le)).trans
        (max_le (psiDeriv_mul_phiDeriv_le' _ _) (psiDeriv_mul_phiDeriv_le' _ _))
  have hv : |pairA' u₂ v₁ - pairA' u₂ v₂| ≤ Real.exp 1 * |v₁ - v₂| := by
    rcases arjevaniPsi_eq_zero_or_neg_eq_zero u₂ with hz | hz
    · simp only [pairA', hz, zero_mul, add_zero, ← mul_sub, abs_mul,
        abs_of_nonneg (arjevaniPsi_nonneg (-u₂))]
      have hlip : |arjevaniPhiDeriv (-v₁) - arjevaniPhiDeriv (-v₂)| ≤ |v₁ - v₂| :=
        (abs_arjevaniPhiDeriv_sub_le (-v₁) (-v₂)).trans_eq
          (by rw [show -v₁ - -v₂ = -(v₁ - v₂) by ring, abs_neg])
      exact mul_le_mul (arjevaniPsi_lt_exp_one (-u₂)).le hlip (abs_nonneg _) (Real.exp_pos 1).le
    · simp only [pairA', hz, zero_mul, zero_add, ← mul_sub, abs_mul,
        abs_of_nonneg (arjevaniPsi_nonneg u₂)]
      exact mul_le_mul (arjevaniPsi_lt_exp_one u₂).le (abs_arjevaniPhiDeriv_sub_le v₁ v₂)
        (abs_nonneg _) (Real.exp_pos 1).le
  exact (abs_sub_le _ _ _).trans (add_le_add hu hv)

private lemma abs_pairB_sub_le' (u₁ u₂ v₁ v₂ : ℝ) :
    |pairB' u₁ v₁ - pairB' u₂ v₂| ≤
      (8 * Real.exp 1 * (1493 / 1000)) * (4133 / 1000) * |u₁ - u₂| + (735 / 100) * |v₁ - v₂| := by
  have hu : |pairB' u₁ v₁ - pairB' u₂ v₁| ≤
      (8 * Real.exp 1 * (1493 / 1000)) * (4133 / 1000) * |u₁ - u₂| := by
    refine mvt_abs_le' (fun w ↦ pairB' w v₁) (fun u ↦ -arjevaniPsiDeriv2 (-u) * arjevaniPhi (-v₁) +
        arjevaniPsiDeriv2 u * arjevaniPhi v₁) (fun u ↦ ?_) (fun u ↦ ?_) u₁ u₂
    · exact ((hasDerivAt_neg_comp' hasDerivAt_arjevaniPsiDeriv u).mul_const
        (arjevaniPhi (-v₁))).add ((hasDerivAt_arjevaniPsiDeriv u).mul_const (arjevaniPhi v₁))
    · have hphi : ∀ s : ℝ, |arjevaniPhi s| ≤ 4133 / 1000 := fun s ↦ by
        rw [abs_of_pos (arjevaniPhi_pos s)]
        exact (arjevaniPhi_lt s).le.trans sqrt_two_pi_exp_le'
      rcases arjevaniPsiDeriv2_eq_zero_or_neg_eq_zero u with hz | hz
      · simp only [hz, zero_mul, add_zero, neg_mul, abs_neg, abs_mul]
        exact mul_le_mul (abs_arjevaniPsiDeriv2_le (-u)) (hphi (-v₁)) (abs_nonneg _)
          (by positivity)
      · simp only [hz, zero_mul, neg_zero, zero_add, abs_mul]
        exact mul_le_mul (abs_arjevaniPsiDeriv2_le u) (hphi v₁) (abs_nonneg _) (by positivity)
  have hv : |pairB' u₂ v₁ - pairB' u₂ v₂| ≤ (735 / 100) * |v₁ - v₂| := by
    refine mvt_abs_le' (fun w ↦ pairB' u₂ w) (fun v ↦ arjevaniPsiDeriv u₂ * arjevaniPhiDeriv v -
        arjevaniPsiDeriv (-u₂) * arjevaniPhiDeriv (-v)) (fun v ↦ ?_) (fun v ↦ ?_) v₁ v₂
    · convert ((hasDerivAt_neg_comp' hasDerivAt_arjevaniPhi v).const_mul
          (arjevaniPsiDeriv (-u₂))).add ((hasDerivAt_arjevaniPhi v).const_mul
          (arjevaniPsiDeriv u₂)) using 1
      · ext w; rfl
      · ring
    · exact (abs_sub_le_max_of_nonneg' (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le) (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le)).trans
        (max_le (psiDeriv_mul_phiDeriv_le' _ _) (psiDeriv_mul_phiDeriv_le' _ _))
  exact (abs_sub_le _ _ _).trans (add_le_add hu hv)

private lemma sum_ite_val_eq' {d : ℕ} (m : ℕ) (f : Fin d → ℝ) :
    ∑ k : Fin d, (if k.val = m then f k else 0) = if hm : m < d then f ⟨m, hm⟩ else 0 := by
  classical
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hk; exact ite_eq_right (fun h : k.val = m ↦ hk (Fin.ext h))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun h : k.val = m ↦ hm (h ▸ k.isLt))

private lemma sum_ite_pred_val' {d : ℕ} (j : Fin d) (f : Fin d → ℝ) :
    ∑ k : Fin d, (if k.val + 1 = j.val then f k else 0) =
      if hj : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0 := by
  by_cases hj : 0 < j.val
  · have heq : ∑ k : Fin d, (if k.val + 1 = j.val then f k else 0) =
        ∑ k : Fin d, (if k.val = j.val - 1 then f k else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [show k.val + 1 = j.val ↔ k.val = j.val - 1 by omega]
    rw [heq, sum_ite_val_eq', dite_eq_left (by omega), dite_eq_left hj]
  · rw [dite_eq_right hj, Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)]

private lemma sum_ite_succ_val' {d : ℕ} (j : Fin d) (f : Fin d → ℝ) :
    ∑ k : Fin d, (if j.val + 1 = k.val then f k else 0) =
      if hj : j.val + 1 < d then f ⟨j.val + 1, hj⟩ else 0 := by
  have heq : ∑ k : Fin d, (if j.val + 1 = k.val then f k else 0) =
      ∑ k : Fin d, (if k.val = j.val + 1 then f k else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [eq_comm]
  rw [heq, sum_ite_val_eq']

private lemma schur_tridiag_l2_bound' {d : ℕ} {D O M : ℝ} (hD : 0 ≤ D) (hO : 0 ≤ O)
    (hM : D + 2 * O ≤ M) (u v : Fin d → ℝ)
    (hrow : ∀ j : Fin d, |v j| ≤ D * |u j| +
      (if h0 : 0 < j.val then O * |u ⟨j.val - 1, by omega⟩| else 0) +
      (if h1 : j.val + 1 < d then O * |u ⟨j.val + 1, h1⟩| else 0)) :
    ∑ j : Fin d, (v j) ^ 2 ≤ M ^ 2 * ∑ k : Fin d, (u k) ^ 2 := by
  classical
  let w : Fin d → Fin d → ℝ := fun j k ↦
    (if j = k then D else 0) + (if k.val + 1 = j.val then O else 0) +
      (if j.val + 1 = k.val then O else 0)
  have hw_nn : ∀ j k, 0 ≤ w j k := fun j k ↦ by dsimp [w]; positivity
  have hw_symm : ∀ j k, w j k = w k j := fun j k ↦ by
    dsimp [w]; simp only [eq_comm (a := j) (b := k)]; ring
  have hw_row_sum : ∀ j : Fin d, ∑ k : Fin d, w j k ≤ M := fun j ↦ by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sum_ite_pred_val', sum_ite_succ_val']
    split_ifs <;> linarith
  have hpoint : ∀ j : Fin d, |v j| ≤ ∑ k : Fin d, w j k * |u k| := fun j ↦ by
    have hsplit : ∑ k : Fin d, w j k * |u k| = (∑ k : Fin d, if j = k then D * |u k| else 0) +
        (∑ k : Fin d, if k.val + 1 = j.val then O * |u k| else 0) +
        (∑ k : Fin d, if j.val + 1 = k.val then O * |u k| else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j), sum_ite_pred_val',
      sum_ite_succ_val']
    exact hrow j
  have hM_nn : 0 ≤ M := by linarith
  have hj_sq : ∀ j : Fin d, (v j) ^ 2 ≤ M * ∑ k : Fin d, w j k * (u k) ^ 2 := fun j ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun k ↦ Real.sqrt (w j k)) (fun k ↦ Real.sqrt (w j k) * |u k|)
    simp only [← mul_assoc, Real.mul_self_sqrt (hw_nn j _), mul_pow, Real.sq_sqrt (hw_nn j _),
      sq_abs] at hcs
    have hv_sq : (v j) ^ 2 ≤ (∑ k : Fin d, w j k * |u k|) ^ 2 := by
      rw [← sq_abs (v j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpoint j) 2
    exact (hv_sq.trans hcs).trans (mul_le_mul_of_nonneg_right (hw_row_sum j)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn j k) (sq_nonneg _)))
  calc ∑ j : Fin d, (v j) ^ 2
        ≤ ∑ j : Fin d, M * ∑ k : Fin d, w j k * (u k) ^ 2 := Finset.sum_le_sum fun j _ ↦ hj_sq j
    _ = M * ∑ k : Fin d, (∑ j : Fin d, w j k) * (u k) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ M * ∑ k : Fin d, M * (u k) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hM_nn
      have hcol : ∑ j : Fin d, w j k ≤ M := by
        rw [Finset.sum_congr rfl fun j _ ↦ hw_symm j k]; exact hw_row_sum k
      exact mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
    _ = M ^ 2 * ∑ k : Fin d, (u k) ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Each cyclic worker objective `arjevaniHardChainWorker n d i` has `152`-Lipschitz gradient
`arjevaniHardChainWorkerGrad n d i`. -/
theorem hasLipschitzGrad_arjevaniHardChainWorker (n d : ℕ) (i : Fin n) :
    TauCeti.HasLipschitzGrad 152 (arjevaniHardChainWorker n d i)
      (arjevaniHardChainWorkerGrad n d i) := by
  refine ⟨by norm_num, hasFDerivAt_arjevaniHardChainWorker n d i, fun x y ↦ ?_⟩
  have hdiag : Real.exp 1 + 8 * Real.exp 1 * (1493 / 1000) * (4133 / 1000) ≤ 1373 / 10 := by
    linarith [Real.exp_one_lt_d9]
  have hone : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hrow : ∀ k : Fin d,
      |arjevaniHardChainWorkerGrad n d i x k - arjevaniHardChainWorkerGrad n d i y k| ≤
        (1373 / 10 : ℝ) * |x k - y k| +
          (if h0 : 0 < k.val then
            (735 / 100 : ℝ) * |x ⟨k.val - 1, by omega⟩ - y ⟨k.val - 1, by omega⟩|
          else 0) +
          (if h1 : k.val + 1 < d then
            (735 / 100 : ℝ) * |x ⟨k.val + 1, h1⟩ - y ⟨k.val + 1, h1⟩|
          else 0) := fun k ↦ by
    rw [arjevaniHardChainWorkerGrad_eq_add, arjevaniHardChainWorkerGrad_eq_add]
    have hleft : |workerGradLeft n d i x k - workerGradLeft n d i y k| ≤
        Real.exp 1 * |x k - y k| +
          (if h0 : 0 < k.val then
            (735 / 100 : ℝ) * |x ⟨k.val - 1, by omega⟩ - y ⟨k.val - 1, by omega⟩|
          else 0) := by
      by_cases hk0 : k.val = 0
      · rw [workerGradLeft, workerGradLeft, ite_eq_left hk0, ite_eq_left hk0,
          dite_eq_right (by omega), add_zero]
        by_cases hi0 : i.val = 0
        · rw [ite_eq_left hi0, ite_eq_left hi0, neg_sub_neg]
          calc |arjevaniPhiDeriv (y k) - arjevaniPhiDeriv (x k)|
                ≤ |y k - x k| := abs_arjevaniPhiDeriv_sub_le (y k) (x k)
            _ = |x k - y k| := abs_sub_comm (y k) (x k)
            _ ≤ Real.exp 1 * |x k - y k| := le_mul_of_one_le_left (abs_nonneg _) hone
        · rw [ite_eq_right hi0, ite_eq_right hi0, sub_zero, abs_zero]
          positivity
      · rw [workerGradLeft, workerGradLeft, ite_eq_right hk0, ite_eq_right hk0,
          dite_eq_left (Nat.pos_of_ne_zero hk0)]
        by_cases hmod : k.val % n = i.val
        · rw [ite_eq_left hmod, ite_eq_left hmod]
          let kp : Fin d := ⟨k.val - 1, by omega⟩
          rw [show (-arjevaniPsi (-x kp) * arjevaniPhiDeriv (-x k) - arjevaniPsi (x kp) *
              arjevaniPhiDeriv (x k)) - (-arjevaniPsi (-y kp) * arjevaniPhiDeriv (-y k) -
              arjevaniPsi (y kp) * arjevaniPhiDeriv (y k)) =
              -(pairA' (x kp) (x k) - pairA' (y kp) (y k)) by simp only [pairA']; ring, abs_neg]
          linarith [abs_pairA_sub_le' (x kp) (y kp) (x k) (y k)]
        · rw [ite_eq_right hmod, ite_eq_right hmod, sub_zero, abs_zero]
          positivity
    have hright : |workerGradRight n d i x k - workerGradRight n d i y k| ≤
        (8 * Real.exp 1 * (1493 / 1000)) * (4133 / 1000) * |x k - y k| +
          (if h1 : k.val + 1 < d then
            (735 / 100 : ℝ) * |x ⟨k.val + 1, h1⟩ - y ⟨k.val + 1, h1⟩|
          else 0) := by
      by_cases hk1 : k.val + 1 < d
      · rw [workerGradRight, workerGradRight, dite_eq_left hk1, dite_eq_left hk1,
          dite_eq_left hk1]
        by_cases hmod : (k.val + 1) % n = i.val
        · rw [ite_eq_left hmod, ite_eq_left hmod]
          let kn : Fin d := ⟨k.val + 1, hk1⟩
          rw [show (-arjevaniPsiDeriv (-x k) * arjevaniPhi (-x kn) - arjevaniPsiDeriv (x k) *
              arjevaniPhi (x kn)) - (-arjevaniPsiDeriv (-y k) * arjevaniPhi (-y kn) -
              arjevaniPsiDeriv (y k) * arjevaniPhi (y kn)) =
              -(pairB' (x k) (x kn) - pairB' (y k) (y kn)) by simp only [pairB']; ring, abs_neg]
          exact abs_pairB_sub_le' (x k) (y k) (x kn) (y kn)
        · rw [ite_eq_right hmod, ite_eq_right hmod, sub_zero, abs_zero]
          positivity
      · rw [workerGradRight, workerGradRight, dite_eq_right hk1, dite_eq_right hk1,
          dite_eq_right hk1, sub_zero, abs_zero, add_zero]
        positivity
    have hadd := abs_add_le (workerGradLeft n d i x k - workerGradLeft n d i y k)
      (workerGradRight n d i x k - workerGradRight n d i y k)
    rw [show (workerGradLeft n d i x k + workerGradRight n d i x k) -
        (workerGradLeft n d i y k + workerGradRight n d i y k) =
        (workerGradLeft n d i x k - workerGradLeft n d i y k) +
          (workerGradRight n d i x k - workerGradRight n d i y k) by ring]
    nlinarith [abs_nonneg (x k - y k)]
  have hschur := schur_tridiag_l2_bound' (by norm_num) (by norm_num)
    (by norm_num : (1373 / 10 : ℝ) + 2 * (735 / 100) ≤ 152)
    (fun k ↦ x k - y k)
    (fun k ↦ arjevaniHardChainWorkerGrad n d i x k - arjevaniHardChainWorkerGrad n d i y k) hrow
  have hsq : ‖arjevaniHardChainWorkerGrad n d i x - arjevaniHardChainWorkerGrad n d i y‖ ^ 2 ≤
      (152 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at hschur ⊢
    exact hschur
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

/-- Each cyclic worker objective `arjevaniHardChainWorker n d i` is `152`-smooth in terms of
Mathlib `gradient`. -/
theorem norm_gradient_arjevaniHardChainWorker_sub_le (n d : ℕ) (i : Fin n)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (arjevaniHardChainWorker n d i) x -
        gradient (arjevaniHardChainWorker n d i) y‖ ≤ 152 * ‖x - y‖ := by
  rw [gradient_arjevaniHardChainWorker, gradient_arjevaniHardChainWorker]
  exact (hasLipschitzGrad_arjevaniHardChainWorker n d i).lipschitz x y

/-- Coordinatewise `ℓ_∞` gradient bound `|(∇ F_{n, d, i}(x))_k| ≤ 23`. -/
theorem abs_gradient_arjevaniHardChainWorker_apply_le (n d : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |gradient (arjevaniHardChainWorker n d i) x k| ≤ 23 := by
  rw [gradient_arjevaniHardChainWorker, arjevaniHardChainWorkerGrad_eq_add]
  have hleft : |workerGradLeft n d i x k| ≤ Real.exp 1 * Real.sqrt (Real.exp 1) := by
    by_cases hk0 : k.val = 0
    · rw [workerGradLeft, ite_eq_left hk0]
      split_ifs
      · rw [abs_neg, abs_of_pos (arjevaniPhiDeriv_pos _)]
        have hone : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith [arjevaniPhiDeriv_le (x k), Real.sqrt_nonneg (Real.exp 1)]
      · rw [abs_zero]; positivity
    · rw [workerGradLeft, ite_eq_right hk0]
      split_ifs
      · let kp : Fin d := ⟨k.val - 1, by omega⟩
        have hnn : 0 ≤ arjevaniPsi (-x kp) * arjevaniPhiDeriv (-x k) +
            arjevaniPsi (x kp) * arjevaniPhiDeriv (x k) :=
          add_nonneg (mul_nonneg (arjevaniPsi_nonneg _) (arjevaniPhiDeriv_pos _).le)
            (mul_nonneg (arjevaniPsi_nonneg _) (arjevaniPhiDeriv_pos _).le)
        rw [show -arjevaniPsi (-x kp) * arjevaniPhiDeriv (-x k) -
              arjevaniPsi (x kp) * arjevaniPhiDeriv (x k) =
            -(arjevaniPsi (-x kp) * arjevaniPhiDeriv (-x k) +
              arjevaniPsi (x kp) * arjevaniPhiDeriv (x k)) by ring, abs_neg, abs_of_nonneg hnn]
        have hp : ∀ a b : ℝ,
            arjevaniPsi a * arjevaniPhiDeriv b ≤ Real.exp 1 * Real.sqrt (Real.exp 1) :=
          fun a b ↦ mul_le_mul (arjevaniPsi_lt_exp_one a).le (arjevaniPhiDeriv_le b)
            (arjevaniPhiDeriv_pos b).le (Real.exp_pos 1).le
        rcases arjevaniPsi_eq_zero_or_neg_eq_zero (x kp) with hz | hz <;> simp [hz, hp]
      · rw [abs_zero]; positivity
  have hright : |workerGradRight n d i x k| ≤ 1843 / 100 := by
    by_cases hk1 : k.val + 1 < d
    · rw [workerGradRight, dite_eq_left hk1]
      split_ifs
      · let kn : Fin d := ⟨k.val + 1, hk1⟩
        have hnn : 0 ≤ arjevaniPsiDeriv (-x k) * arjevaniPhi (-x kn) +
            arjevaniPsiDeriv (x k) * arjevaniPhi (x kn) :=
          add_nonneg (mul_nonneg (arjevaniPsiDeriv_nonneg _) (arjevaniPhi_pos _).le)
            (mul_nonneg (arjevaniPsiDeriv_nonneg _) (arjevaniPhi_pos _).le)
        rw [show -arjevaniPsiDeriv (-x k) * arjevaniPhi (-x kn) -
              arjevaniPsiDeriv (x k) * arjevaniPhi (x kn) =
            -(arjevaniPsiDeriv (-x k) * arjevaniPhi (-x kn) +
              arjevaniPsiDeriv (x k) * arjevaniPhi (x kn)) by ring, abs_neg, abs_of_nonneg hnn]
        rcases arjevaniPsiDeriv_eq_zero_or_neg_eq_zero (x k) with hz | hz <;>
          simp [hz, psiDeriv_mul_phi_le']
      · rw [abs_zero]; norm_num
    · rw [workerGradRight, dite_eq_right hk1, abs_zero]; norm_num
  have h1 := mul_le_mul Real.exp_one_lt_d9.le sqrt_exp_one_le' (Real.sqrt_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add hleft hright).trans (by linarith))

/-! ### 5. Selective Coordinate Unlocking and Subspace Invariance -/

/-- One-step coordinate progress bound for each worker gradient `∇ F_{n, d, i}`. -/
theorem progressIndex_gradient_arjevaniHardChainWorker_le_succ (n d : ℕ) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin d)} {q : ℕ} (hx : progressIndex 0 x ≤ q) :
    progressIndex 0 (gradient (arjevaniHardChainWorker n d i) x) ≤ q + 1 := by
  refine progressIndex_zero_le_iff.mpr fun k hk ↦ ?_
  rw [gradient_arjevaniHardChainWorker, arjevaniHardChainWorkerGrad_eq_add]
  have hk0 : k.val ≠ 0 := by omega
  have hprev : x ⟨k.val - 1, by omega⟩ = 0 :=
    apply_eq_zero_of_progressIndex_zero_le (i := ⟨k.val - 1, by omega⟩) (by dsimp only; omega)
  have hcur : x k = 0 := apply_eq_zero_of_progressIndex_zero_le (le_trans hx (by omega))
  have hl : workerGradLeft n d i x k = 0 := by
    rw [workerGradLeft, ite_eq_right hk0]
    split_ifs <;> simp [hprev]
  have hr : workerGradRight n d i x k = 0 := by
    rw [workerGradRight]
    split_ifs <;> simp [hcur]
  linarith

/-- Non-active worker progress preservation (`q % n ≠ i.val`). -/
theorem progressIndex_gradient_arjevaniHardChainWorker_le_of_mod_ne (n d : ℕ) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin d)} {q : ℕ} (hx : progressIndex 0 x ≤ q) (hi : q % n ≠ i.val) :
    progressIndex 0 (gradient (arjevaniHardChainWorker n d i) x) ≤ q := by
  refine progressIndex_zero_le_iff.mpr fun k hk ↦ ?_
  rcases eq_or_lt_of_le hk with hkeq | hklt
  · rw [gradient_arjevaniHardChainWorker, arjevaniHardChainWorkerGrad_eq_add]
    have hcur : x k = 0 := apply_eq_zero_of_progressIndex_zero_le (le_trans hx hk)
    have hr : workerGradRight n d i x k = 0 := by
      rw [workerGradRight]
      split_ifs <;> simp [hcur]
    have hl : workerGradLeft n d i x k = 0 := by
      rw [workerGradLeft]
      split_ifs with hk0 hi0 hmod
      · exfalso; obtain rfl : q = 0 := by omega
        exact hi (by simpa using hi0.symm)
      · rfl
      · exfalso; exact hi (hkeq ▸ hmod)
      · rfl
    linarith
  · exact apply_eq_zero_of_progressIndex_zero_le
      (le_trans (progressIndex_gradient_arjevaniHardChainWorker_le_succ n d i hx) (by omega))

/-- Subspace invariance `{y | progressIndex 0 y ≤ q}` under `∇ F_{n, d, i}` when
`q % n ≠ i.val`. -/
theorem mapsTo_gradient_arjevaniHardChainWorker_of_mod_ne (n d : ℕ) (i : Fin n) {q : ℕ}
    (hi : q % n ≠ i.val) :
    MapsTo (gradient (arjevaniHardChainWorker n d i))
      {y | progressIndex 0 y ≤ q} {y | progressIndex 0 y ≤ q} :=
  fun _ hy ↦ progressIndex_gradient_arjevaniHardChainWorker_le_of_mod_ne n d i hy hi

/-- For `2 ≤ n`, `1 ≤ q`, and `q % n = i.val`, `{y | progressIndex 0 y ≤ q - 1}` is invariant
under `∇ F_{n, d, i}` (no single worker can unlock two consecutive coordinates). -/
theorem mapsTo_gradient_arjevaniHardChainWorker_pred_of_two_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (i : Fin n) {q : ℕ} (hq : 1 ≤ q) (hi : q % n = i.val) :
    MapsTo (gradient (arjevaniHardChainWorker n d i))
      {y | progressIndex 0 y ≤ q - 1} {y | progressIndex 0 y ≤ q - 1} := by
  refine mapsTo_gradient_arjevaniHardChainWorker_of_mod_ne n d i fun hmod ↦ ?_
  have hsame : (q - 1) % n = ((q - 1) % n + 1) % n := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hq, hmod, hi]
  have hlt : (q - 1) % n < n := Nat.mod_lt _ (by omega)
  by_cases hwrap : (q - 1) % n + 1 < n
  · rw [Nat.mod_eq_of_lt hwrap] at hsame; omega
  · rw [show (q - 1) % n + 1 = n by omega, Nat.mod_self] at hsame; omega

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- **Non-vacuity and selective cyclic unlocking witness**: for `n = 2` workers on
`EuclideanSpace ℝ (Fin 3)`, at `x₀ = 0` worker `0` unlocks coordinate `0` (`progressIndex = 1`)
while worker `1` has zero gradient; at `x₁ = !₂[2, 0, 0]` (`progressIndex = 1`), worker `1` unlocks
coordinate `1` (`progressIndex = 2`) while worker `0` preserves `{y | progressIndex 0 y ≤ 1}`. -/
theorem exists_arjevaniHardChainWorker_selective_witness :
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let x₁ : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0]
    progressIndex 0 (gradient (arjevaniHardChainWorker 2 3 0) x₀) = 1 ∧
      gradient (arjevaniHardChainWorker 2 3 1) x₀ = 0 ∧
      progressIndex 0 (gradient (arjevaniHardChainWorker 2 3 0) x₁) ≤ 1 ∧
      progressIndex 0 (gradient (arjevaniHardChainWorker 2 3 1) x₁) = 2 := by
  intro x₀ x₁
  have hx0_le : progressIndex 0 x₀ ≤ 0 := by simp [x₀]
  have hx1_le : progressIndex 0 x₁ ≤ 1 := progressIndex_zero_le_iff.mpr fun k hk ↦ by
    fin_cases k <;> simp_all [x₁]
  have hg0_0 : progressIndex 0 (gradient (arjevaniHardChainWorker 2 3 0) x₀) = 1 := by
    refine le_antisymm
      (progressIndex_gradient_arjevaniHardChainWorker_le_succ 2 3 0 hx0_le)
      (le_progressIndex_of_abs_lt (x := gradient (arjevaniHardChainWorker 2 3 0) x₀) (i := 0) ?_)
    rw [gradient_arjevaniHardChainWorker, arjevaniHardChainWorkerGrad_apply]
    simp only [Fin.val_zero, ↓reduceIte, Nat.zero_add, show (1 : ℕ) < 3 by decide, ↓reduceDIte,
      Nat.one_mod, show (1 : ℕ) ≠ 0 by decide, add_zero, show x₀ 0 = 0 from rfl,
      abs_neg, abs_of_pos (arjevaniPhiDeriv_pos 0)]
    exact arjevaniPhiDeriv_pos 0
  have hg1_0 : gradient (arjevaniHardChainWorker 2 3 1) x₀ = 0 := by
    rw [← progressIndex_zero_eq_zero_iff, ← Nat.le_zero]
    exact progressIndex_gradient_arjevaniHardChainWorker_le_of_mod_ne 2 3 1 hx0_le (by decide)
  have hg0_1 : progressIndex 0 (gradient (arjevaniHardChainWorker 2 3 0) x₁) ≤ 1 :=
    progressIndex_gradient_arjevaniHardChainWorker_le_of_mod_ne 2 3 0 hx1_le (by decide)
  have hg1_1 : progressIndex 0 (gradient (arjevaniHardChainWorker 2 3 1) x₁) = 2 := by
    refine le_antisymm
      (progressIndex_gradient_arjevaniHardChainWorker_le_succ 2 3 1 hx1_le)
      (le_progressIndex_of_abs_lt (x := gradient (arjevaniHardChainWorker 2 3 1) x₁) (i := 1) ?_)
    rw [gradient_arjevaniHardChainWorker, arjevaniHardChainWorkerGrad_apply]
    have h0 : x₁ ⟨0, by decide⟩ = 2 := by simp [x₁]
    have h1 : x₁ 1 = 0 := by simp [x₁]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
      Nat.add_one_sub_one, show (1 : ℕ) + 1 < 3 by decide, ↓reduceDIte, show (2 : ℕ) % 2 = 0 by
      decide, show (0 : ℕ) ≠ 1 by decide, add_zero, h0, h1, neg_zero,
      arjevaniPsi_of_le_half (by norm_num : (-2 : ℝ) ≤ 1 / 2), zero_mul, zero_sub, abs_neg]
    have hp := mul_pos (arjevaniPsi_pos_of_half_lt (t := 2) (by norm_num)) (arjevaniPhiDeriv_pos 0)
    rwa [abs_of_pos hp]
  exact ⟨hg0_0, hg1_0, hg0_1, hg1_1⟩

/-- **Strictness and sharpness witness** for
`one_lt_norm_gradient_arjevaniHardChain_of_progressIndex_lt`: in dimension `d = 1`, `x = 0` has
`progressIndex 0 x = 0 < 1` and `1 < ‖gradient (arjevaniHardChain 1) x‖`, whereas `y = !₂[2]` has
`progressIndex 0 y = 1` and `‖gradient (arjevaniHardChain 1) y‖ < 1`. -/
theorem exists_arjevaniHardChain_strict_unit_witness :
    let y : EuclideanSpace ℝ (Fin 1) := !₂[2]
    1 < ‖gradient (arjevaniHardChain 1) (0 : EuclideanSpace ℝ (Fin 1))‖ ∧
      progressIndex 0 y = 1 ∧ ‖gradient (arjevaniHardChain 1) y‖ < 1 := by
  intro y
  refine ⟨one_lt_norm_gradient_arjevaniHardChain_of_progressIndex_lt (by simp),
    le_antisymm (progressIndex_le_dim 0 y)
      (le_progressIndex_of_abs_lt (x := y) (i := 0) (by norm_num [y])), ?_⟩
  have h0 : gradient (arjevaniHardChain 1) y 0 = -arjevaniPhiDeriv 2 := by
    rw [gradient_arjevaniHardChain, arjevaniHardChainGrad_apply]
    simp [y]
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, h0, sq_abs, neg_sq,
    Real.sqrt_sq (arjevaniPhiDeriv_pos 2).le, arjevaniPhiDeriv_def,
    show Real.sqrt (Real.exp 1) = Real.exp (1 / 2) by
      rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, ← Real.exp_natCast_mul]; norm_num,
    ← Real.exp_add]
  exact (Real.exp_lt_exp.mpr (by norm_num)).trans_eq Real.exp_zero

end Optimization

end
