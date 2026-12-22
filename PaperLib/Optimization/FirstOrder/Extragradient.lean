/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.Minimax.TangentResidual
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong

/-!
# Korpelevich Extragradient, Mirror-Prox, Saddle-Point Gap, and Block-Weighted Splitting

Coordinate-free Hilbert-space theory of Korpelevich (1976) extragradient / Nemirovski (2004)
Euclidean Mirror-Prox for monotone variational inequalities, smooth convex-concave saddle points,
and block-weighted product-space splitting without finite-dimensionality assumptions.

## Main declarations

- **Unweighted**: `mirrorProxHalf`, `mirrorProxStep`, `mirrorProxSeq`--`mirrorProxAvg`,
  `two_mul_step_inner_mirrorProxHalf_sub_add_le`, `norm_mirrorProxStep_sub_sq_le`,
  `mirrorProxAvg_minty_gap_le`, `mirrorProxAvg_vi_gap_le`.
- **Saddle-point**: `convexOn_inner_sub_le_of_hasGradientAt`,
  `concaveOn_inner_sub_le_of_hasGradientAt`, `mirrorProxAvg_saddle_gap_le`.
- **Block-weighted**: `piLpBlockWeightedInner`, `piLpBlockWeightedNormSq`,
  `blockWeightedDualNormSq`, `blockScaleCLM`, `blockScaleCLE`, `weightedProjStep`,
  `weightedExtragradientHalf`--`weightedExtragradientAvg`,
  `two_mul_step_inner_weightedExtragradientHalf_sub_add_le`, `weightedExtragradientAvg_vi_gap_le`,
  `sumLeftPiLp`--`sumProductSet`, `weightedExtragradientAvg_saddle_gap_le`.
- **Witnesses**: `bilinearSaddle_witness`, `mirrorProx_three_point_sharpness_planarSkew`,
  `mirrorProxStep_fixed_not_vi_at_one`, `mirrorProxAvg_vi_gap_fails_without_monotone`,
  `weightedExtragradient_finTwo_witness`.

## Formalization Notes

None.

## References

* Demyan Yarmoshik, Alexander Rogozin, Oleg. O. Khamisov, Pavel Dvurechensky, Alexander
  Gasnikov, *Decentralized convex optimization under affine constraints for power systems
  control*, arXiv:2203.16686 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### 1. Unweighted Euclidean Korpelevich Extragradient / Mirror-Prox -/
section UnweightedExtragradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Extragradient half-step (prediction step): `Π_K(x - γ • F x)`. -/
noncomputable def mirrorProxHalf (K : Set H) (γ : ℝ) (F : H → H) (x : H) : H :=
  metricProj K (x - γ • F x)

/-- Definitional unfolding of `Optimization.mirrorProxHalf`. -/
theorem mirrorProxHalf_def (K : Set H) (γ : ℝ) (F : H → H) (x : H) :
    mirrorProxHalf K γ F x = metricProj K (x - γ • F x) := rfl

/-- Extragradient full step (correction step): `Π_K(x - γ • F (mirrorProxHalf K γ F x))`. -/
noncomputable def mirrorProxStep (K : Set H) (γ : ℝ) (F : H → H) (x : H) : H :=
  metricProj K (x - γ • F (mirrorProxHalf K γ F x))

/-- Definitional unfolding of `Optimization.mirrorProxStep`. -/
theorem mirrorProxStep_def (K : Set H) (γ : ℝ) (F : H → H) (x : H) :
    mirrorProxStep K γ F x = metricProj K (x - γ • F (mirrorProxHalf K γ F x)) := rfl

/-- Full-step Korpelevich extragradient iterate sequence starting at `x₀`. -/
noncomputable def mirrorProxSeq (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun _ x ↦ mirrorProxStep K γ F x

/-- Definitional unfolding of `Optimization.mirrorProxSeq`. -/
theorem mirrorProxSeq_def (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) :
    mirrorProxSeq K γ F x₀ = Nat.rec x₀ fun _ x ↦ mirrorProxStep K γ F x := rfl

/-- Initial iterate of `Optimization.mirrorProxSeq` equals `x₀`. -/
@[simp, grind =] theorem mirrorProxSeq_zero (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) :
    mirrorProxSeq K γ F x₀ 0 = x₀ := rfl

/-- Recursive step of `Optimization.mirrorProxSeq`. -/
@[simp, grind =] theorem mirrorProxSeq_succ (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) (k : ℕ) :
    mirrorProxSeq K γ F x₀ (k + 1) =
      mirrorProxStep K γ F (mirrorProxSeq K γ F x₀ k) := rfl

/-- Half-step Korpelevich extragradient iterate sequence `y_k = mirrorProxHalf K γ F x_k`. -/
noncomputable def mirrorProxHalfSeq (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) (k : ℕ) : H :=
  mirrorProxHalf K γ F (mirrorProxSeq K γ F x₀ k)

/-- Definitional unfolding of `Optimization.mirrorProxHalfSeq`. -/
theorem mirrorProxHalfSeq_def (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) (k : ℕ) :
    mirrorProxHalfSeq K γ F x₀ k =
      mirrorProxHalf K γ F (mirrorProxSeq K γ F x₀ k) := rfl

/-- Cesàro ergodic average of the first `N` half-step extragradient iterates. -/
noncomputable def mirrorProxAvg (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) (N : ℕ) : H :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, mirrorProxHalfSeq K γ F x₀ k

/-- Definitional unfolding of `Optimization.mirrorProxAvg`. -/
theorem mirrorProxAvg_def (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) (N : ℕ) :
    mirrorProxAvg K γ F x₀ N =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, mirrorProxHalfSeq K γ F x₀ k := rfl

/-- At `N = 0`, `Optimization.mirrorProxAvg` equals `0`. -/
@[simp, grind =] theorem mirrorProxAvg_zero (K : Set H) (γ : ℝ) (F : H → H) (x₀ : H) :
    mirrorProxAvg K γ F x₀ 0 = 0 := by simp [mirrorProxAvg_def]

/-- Half-step extragradient iterates lie in any nonempty closed convex constraint set `K`. -/
theorem mirrorProxHalf_mem {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (γ : ℝ) (F : H → H) (x : H) : mirrorProxHalf K γ F x ∈ K :=
  metricProj_mem hne hclosed hconv _

/-- Full-step extragradient iterates lie in any nonempty closed convex constraint set `K`. -/
theorem mirrorProxStep_mem {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (γ : ℝ) (F : H → H) (x : H) : mirrorProxStep K γ F x ∈ K :=
  metricProj_mem hne hclosed hconv _

/-- Every full-step iterate `mirrorProxSeq K γ F x₀ k` stays in `K` when `x₀ ∈ K`. -/
theorem mirrorProxSeq_mem {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (γ : ℝ) (F : H → H) {x₀ : H} (hx₀ : x₀ ∈ K) (k : ℕ) : mirrorProxSeq K γ F x₀ k ∈ K :=
  Nat.rec hx₀ (fun _ _ ↦ mirrorProxStep_mem ⟨x₀, hx₀⟩ hclosed hconv γ F _) k

/-- Every half-step iterate `mirrorProxHalfSeq K γ F x₀ k` stays in `K` when `x₀ ∈ K`. -/
theorem mirrorProxHalfSeq_mem {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (γ : ℝ) (F : H → H) {x₀ : H} (hx₀ : x₀ ∈ K) (k : ℕ) :
    mirrorProxHalfSeq K γ F x₀ k ∈ K := mirrorProxHalf_mem ⟨x₀, hx₀⟩ hclosed hconv γ F _

/-- For `0 < N` and `x₀ ∈ K`, the Cesàro average `mirrorProxAvg K γ F x₀ N` lies in `K`. -/
theorem mirrorProxAvg_mem {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (γ : ℝ) (F : H → H) {x₀ : H} (hx₀ : x₀ ∈ K) {N : ℕ} (hN : 0 < N) :
    mirrorProxAvg K γ F x₀ N ∈ K := by
  rw [mirrorProxAvg_def, Finset.smul_sum]; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne'])
    (fun k _ ↦ mirrorProxHalfSeq_mem hclosed hconv γ F hx₀ k)

/-- Fixed-point characterization of variational inequality solutions via `mirrorProxHalf`. -/
theorem isVariationalInequalitySol_iff_mirrorProxHalf_eq {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {F : H → H} {γ : ℝ} (hγ : 0 < γ) {x : H} :
    GameTheory.IsVariationalInequalitySol K F x ↔ mirrorProxHalf K γ F x = x := by
  rw [GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hclosed.isComplete
    hconv hγ, ← metricProj_eq_hilbertProjection hne hclosed hconv]; rfl

/-- Any fixed point of `mirrorProxHalf K γ F` is also a fixed point of `mirrorProxStep`. -/
theorem mirrorProxStep_eq_self_of_mirrorProxHalf_eq {K : Set H} {γ : ℝ} {F : H → H} {x : H}
    (hx : mirrorProxHalf K γ F x = x) : mirrorProxStep K γ F x = x := by
  rw [mirrorProxStep_def, hx]; exact hx

/-- Every variational inequality solution is a fixed point of `mirrorProxStep`. -/
theorem mirrorProxStep_eq_self_of_isVariationalInequalitySol {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {F : H → H} {γ : ℝ} (hγ : 0 < γ) {x : H}
    (hx : GameTheory.IsVariationalInequalitySol K F x) : mirrorProxStep K γ F x = x :=
  mirrorProxStep_eq_self_of_mirrorProxHalf_eq
    ((isVariationalInequalitySol_iff_mirrorProxHalf_eq hne hclosed hconv hγ).mp hx)

/-- Starting at a variational inequality solution, all extragradient iterates remain constant. -/
theorem mirrorProxSeq_eq_const_of_isVariationalInequalitySol {K : Set H} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {F : H → H} {γ : ℝ} (hγ : 0 < γ) {x₀ : H}
    (hx₀ : GameTheory.IsVariationalInequalitySol K F x₀) (k : ℕ) :
    mirrorProxSeq K γ F x₀ k = x₀ :=
  Nat.rec rfl (fun _ ih ↦ by
    rw [mirrorProxSeq_succ, ih]
    exact mirrorProxStep_eq_self_of_isVariationalInequalitySol ⟨x₀, hx₀.1⟩ hclosed hconv hγ hx₀)
    k

private lemma proj_step_bound {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (γ : ℝ) (x q u : H) (hu : u ∈ K) :
    2 * γ * ⟪q, metricProj K (x - γ • q) - u⟫_ℝ ≤
      ‖x - u‖ ^ 2 - ‖metricProj K (x - γ • q) - u‖ ^ 2 - ‖metricProj K (x - γ • q) - x‖ ^ 2 := by
  set p := metricProj K (x - γ • q)
  have h := inner_sub_metricProj_le_zero hne hclosed hconv (x - γ • q) hu
  change ⟪(x - γ • q) - p, u - p⟫_ℝ ≤ 0 at h
  rw [show (x - γ • q) - p = (x - p) - γ • q by abel, show u - p = -(p - u) by abel,
    inner_neg_right, inner_sub_left, real_inner_smul_left] at h
  have hsq : ‖x - u‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, p - u⟫_ℝ + ‖p - u‖ ^ 2 := by
    rw [show x - u = (x - p) + (p - u) by abel, norm_add_sq_real]
  rw [norm_sub_rev x p] at hsq; linarith only [h, hsq]

/-- **Three-point Korpelevich–Nemirovski one-step telescope inequality** (sharp form). -/
theorem two_mul_step_inner_mirrorProxHalf_sub_add_le {K : Set H} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {F : H → H} {γ L : ℝ} {x u : H} (hx : x ∈ K) (hu : u ∈ K) (hγ : 0 ≤ γ)
    (hlip : ‖F (mirrorProxHalf K γ F x) - F x‖ ≤ L * ‖mirrorProxHalf K γ F x - x‖) :
    2 * γ * ⟪F (mirrorProxHalf K γ F x), mirrorProxHalf K γ F x - u⟫_ℝ ≤
      ‖x - u‖ ^ 2 - ‖mirrorProxStep K γ F x - u‖ ^ 2 -
        (1 - (γ * L) ^ 2) * ‖mirrorProxHalf K γ F x - x‖ ^ 2 := by
  set y := mirrorProxHalf K γ F x; set z := mirrorProxStep K γ F x
  have hstep_z := proj_step_bound ⟨x, hx⟩ hclosed hconv γ x (F y) u hu
  have hstep_y := proj_step_bound ⟨x, hx⟩ hclosed hconv γ x (F x) z
    (mirrorProxStep_mem ⟨x, hx⟩ hclosed hconv γ F x)
  have hcs : 2 * γ * ⟪F y - F x, y - z⟫_ℝ ≤ (γ * L) ^ 2 * ‖y - x‖ ^ 2 + ‖y - z‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (F y - F x) (y - z))
      (show 0 ≤ 2 * γ by linarith)
    have hsq : ‖F y - F x‖ ^ 2 ≤ (L * ‖y - x‖) ^ 2 := by
      have hnn := (norm_nonneg _).trans hlip; nlinarith [norm_nonneg (F y - F x)]
    nlinarith [h1, sq_nonneg (γ * ‖F y - F x‖ - ‖y - z‖),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)]
  change 2 * γ * ⟪F y, z - u⟫_ℝ ≤ ‖x - u‖ ^ 2 - ‖z - u‖ ^ 2 - ‖z - x‖ ^ 2 at hstep_z
  change 2 * γ * ⟪F x, y - z⟫_ℝ ≤ ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 - ‖y - x‖ ^ 2 at hstep_y
  rw [show ⟪F y, y - u⟫_ℝ = ⟪F y, z - u⟫_ℝ + ⟪F y - F x, y - z⟫_ℝ + ⟪F x, y - z⟫_ℝ from by
    rw [inner_sub_left, add_assoc, sub_add_cancel, ← inner_add_right]; congr 1; abel]
  linarith only [hstep_z, hstep_y, hcs, show ‖z - x‖ ^ 2 = ‖x - z‖ ^ 2 from by rw [norm_sub_rev]]

/-- **Three-point Korpelevich–Nemirovski one-step telescope inequality** (dropped-residual form). -/
theorem two_mul_step_inner_mirrorProxHalf_sub_le {K : Set H} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {F : H → H} {γ L : ℝ} {x u : H} (hx : x ∈ K) (hu : u ∈ K)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    (hlip : ‖F (mirrorProxHalf K γ F x) - F x‖ ≤ L * ‖mirrorProxHalf K γ F x - x‖) :
    2 * γ * ⟪F (mirrorProxHalf K γ F x), mirrorProxHalf K γ F x - u⟫_ℝ ≤
      ‖x - u‖ ^ 2 - ‖mirrorProxStep K γ F x - u‖ ^ 2 := by
  have hsharp := two_mul_step_inner_mirrorProxHalf_sub_add_le hclosed hconv hx hu hγ hlip
  linarith [mul_nonneg (sub_nonneg.mpr (show (γ * L) ^ 2 ≤ 1 by nlinarith [mul_nonneg hγ hL]))
    (sq_nonneg ‖mirrorProxHalf K γ F x - x‖)]

/-- For `γ * L < 1`, a point `x ∈ K` solves `VI(K, F)` iff `mirrorProxStep K γ F x = x`. -/
theorem isVariationalInequalitySol_iff_mirrorProxStep_eq_of_lt {K : Set H} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L < 1)
    {x : H} (hx : x ∈ K)
    (hlip : ‖F (mirrorProxHalf K γ F x) - F x‖ ≤ L * ‖mirrorProxHalf K γ F x - x‖) :
    GameTheory.IsVariationalInequalitySol K F x ↔ mirrorProxStep K γ F x = x := by
  refine ⟨mirrorProxStep_eq_self_of_isVariationalInequalitySol ⟨x, hx⟩ hclosed hconv hγ, ?_⟩
  intro hfix; set y := mirrorProxHalf K γ F x
  have hvi_z := inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv (x - γ • F y)
    (mirrorProxHalf_mem ⟨x, hx⟩ hclosed hconv γ F x)
  change ⟪(x - γ • F y) - mirrorProxStep K γ F x, y - mirrorProxStep K γ F x⟫_ℝ ≤ 0 at hvi_z
  rw [hfix, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos] at hvi_z
  have hinner_nn : 0 ≤ ⟪F y, y - x⟫_ℝ := (mul_nonneg_iff_of_pos_left hγ).mp hvi_z
  have hthree := two_mul_step_inner_mirrorProxHalf_sub_add_le hclosed hconv hx hx hγ.le hlip
  change 2 * γ * ⟪F y, y - x⟫_ℝ ≤ ‖x - x‖ ^ 2 - ‖mirrorProxStep K γ F x - x‖ ^ 2 -
    (1 - (γ * L) ^ 2) * ‖y - x‖ ^ 2 at hthree
  simp only [hfix, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_sub] at hthree
  have hnorm_sq : ‖y - x‖ ^ 2 ≤ 0 := by
    have hpos : 0 < 1 - (γ * L) ^ 2 := by nlinarith [mul_nonneg hγ.le hL]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * γ) hinner_nn]
  have hyx : y = x := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - x)]))
  exact (isVariationalInequalitySol_iff_mirrorProxHalf_eq ⟨x, hx⟩ hclosed hconv hγ).mpr hyx

/-- **Fejér monotonicity** of `mirrorProxStep` at any variational inequality solution `u` for a
monotone operator `F`. -/
theorem norm_mirrorProxStep_sub_sq_le {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} (hmono : GameTheory.IsMonotoneOperatorOn K F) {γ L : ℝ} {x u : H}
    (hx : x ∈ K) (hu : GameTheory.IsVariationalInequalitySol K F u) (hγ : 0 ≤ γ)
    (hlip : ‖F (mirrorProxHalf K γ F x) - F x‖ ≤ L * ‖mirrorProxHalf K γ F x - x‖) :
    ‖mirrorProxStep K γ F x - u‖ ^ 2 ≤
      ‖x - u‖ ^ 2 - (1 - (γ * L) ^ 2) * ‖mirrorProxHalf K γ F x - x‖ ^ 2 := by
  have hy_mem := mirrorProxHalf_mem ⟨x, hx⟩ hclosed hconv γ F x
  have hminty : 0 ≤ ⟪F (mirrorProxHalf K γ F x), mirrorProxHalf K γ F x - u⟫_ℝ := by
    have hm := hmono _ hy_mem u hu.1; rw [inner_sub_left] at hm; linarith [hu.2 _ hy_mem]
  have hthree := two_mul_step_inner_mirrorProxHalf_sub_add_le hclosed hconv hx hu.1 hγ hlip
  linarith [mul_nonneg (show 0 ≤ 2 * γ by linarith) hminty]

/-- **Ergodic $O(1 / N)$ Minty gap bound** for unweighted extragradient (without monotonicity). -/
theorem mirrorProxAvg_minty_gap_le {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} {γ L : ℝ} (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {x₀ u : H} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ⟪F (mirrorProxHalfSeq K γ F x₀ k), mirrorProxHalfSeq K γ F x₀ k - u⟫_ℝ ≤
      (1 / (2 * γ * (N : ℝ))) * ‖x₀ - u‖ ^ 2 := by
  have hsum : 2 * γ * ∑ k ∈ Finset.range N,
      ⟪F (mirrorProxHalfSeq K γ F x₀ k), mirrorProxHalfSeq K γ F x₀ k - u⟫_ℝ ≤
      ‖x₀ - u‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ two_mul_step_inner_mirrorProxHalf_sub_le hclosed hconv
      (mirrorProxSeq_mem hclosed hconv γ F hx₀ k) hu hγ.le hL hγL
      (hlip _ (mirrorProxHalfSeq_mem hclosed hconv γ F hx₀ k) _
        (mirrorProxSeq_mem hclosed hconv γ F hx₀ k))).trans ?_
    simp_rw [← mirrorProxSeq_succ]
    rw [Finset.sum_range_sub' (fun k ↦ ‖mirrorProxSeq K γ F x₀ k - u‖ ^ 2) N,
      mirrorProxSeq_zero]; linarith [sq_nonneg ‖mirrorProxSeq K γ F x₀ N - u‖]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [show (1 / (2 * γ * (N : ℝ))) * ‖x₀ - u‖ ^ 2 = (N : ℝ)⁻¹ * ((2 * γ)⁻¹ * ‖x₀ - u‖ ^ 2) by
    field_simp [hγ.ne', hN_pos.ne']]
  exact mul_le_mul_of_nonneg_left (by rw [le_inv_mul_iff₀ (by positivity)]; exact hsum)
    (inv_nonneg.mpr hN_pos.le)

/-- **Ergodic $O(1 / N)$ dual variational-inequality gap convergence** for unweighted
extragradient on monotone `L`-Lipschitz operators. -/
theorem mirrorProxAvg_vi_gap_le {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} (hmono : GameTheory.IsMonotoneOperatorOn K F) {γ L : ℝ}
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {x₀ u : H} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    ⟪F u, mirrorProxAvg K γ F x₀ N - u⟫_ℝ ≤ (1 / (2 * γ * (N : ℝ))) * ‖x₀ - u‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have havg_eq : ⟪F u, mirrorProxAvg K γ F x₀ N - u⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪F u, mirrorProxHalfSeq K γ F x₀ k - u⟫_ℝ := by
    rw [mirrorProxAvg_def, Finset.smul_sum, inner_sub_right, inner_sum]
    simp_rw [real_inner_smul_right, inner_sub_right]; rw [Finset.mul_sum]; simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hN_pos.ne', one_mul]
  refine havg_eq.le.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
    have hm := hmono _ (mirrorProxHalfSeq_mem hclosed hconv γ F hx₀ k) u hu
    rw [inner_sub_left] at hm; linarith) (inv_nonneg.mpr hN_pos.le)).trans
    (mirrorProxAvg_minty_gap_le hclosed hconv hlip hx₀ hu hγ hL hγL hN))

end UnweightedExtragradient

/-! ### 2. Convex/Concave Gradient Bounds and Smooth Saddle-Point Gap Convergence -/
section ConvexConcaveGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order tangent inequality for a convex function differentiable within `S` at `x ∈ S`. -/
theorem convexOn_inner_sub_le_of_hasGradientWithinAt {S : Set H} {f : H → ℝ} {g x y : H}
    (hf : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hg : HasGradientWithinAt f g S x) :
    f x - f y ≤ ⟪g, x - y⟫_ℝ := by
  have hs := (strongConvexOn_zero.mpr hf).add_add_le_of_hasFDerivWithinAt hx hy
    hg.hasFDerivWithinAt
  rw [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at hs
  rw [show x - y = -(y - x) by abel, inner_neg_right]; linarith

/-- First-order tangent inequality for a convex function `f` on `S` with `HasGradientAt f g x`. -/
theorem convexOn_inner_sub_le_of_hasGradientAt {S : Set H} {f : H → ℝ} {g x y : H}
    (hf : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hg : HasGradientAt f g x) :
    f x - f y ≤ ⟪g, x - y⟫_ℝ :=
  convexOn_inner_sub_le_of_hasGradientWithinAt hf hx hy hg.hasFDerivAt.hasFDerivWithinAt

/-- First-order tangent inequality for a concave function `f` on `S` where `-f` has gradient `g`. -/
theorem concaveOn_inner_sub_le_of_hasGradientAt {S : Set H} {f : H → ℝ} {g x y : H}
    (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S)
    (hg : HasGradientAt (fun z ↦ -f z) g x) : f y - f x ≤ ⟪g, x - y⟫_ℝ := by
  have hle := convexOn_inner_sub_le_of_hasGradientAt hf.neg hx hy hg
  change -f x - -f y ≤ ⟪g, x - y⟫_ℝ at hle; linarith

/-- Global `Set.univ` tangent inequality via `ConvexOn.inner_gradient_sub_le`. -/
theorem convexOn_univ_inner_sub_le {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : H}
    (hd : DifferentiableAt ℝ f x) (y : H) : f x - f y ≤ ⟪gradient f x, x - y⟫_ℝ := by
  have h := hf.inner_gradient_sub_le hd y
  rw [show x - y = -(y - x) by abel, inner_neg_right]; linarith

end ConvexConcaveGradient
section SaddlePointExtragradient

variable {Hx Hy : Type*}
  [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
  [NormedAddCommGroup Hy] [InnerProductSpace ℝ Hy] [CompleteSpace Hy]

omit [CompleteSpace Hx] [CompleteSpace Hy] in
private lemma saddle_avg_jensen_sub_le {Kx : Set Hx} {Ky : Set Hy} {Φ : Hx → Hy → ℝ}
    (hconv_x : ∀ y ∈ Ky, ConvexOn ℝ Kx (fun x ↦ Φ x y))
    (hconv_y : ∀ x ∈ Kx, ConcaveOn ℝ Ky (fun y ↦ Φ x y))
    {N : ℕ} (hN : 0 < N) {xs : ℕ → Hx} {ys : ℕ → Hy}
    (hxs : ∀ k, xs k ∈ Kx) (hys : ∀ k, ys k ∈ Ky) {x : Hx} (hx : x ∈ Kx) {y : Hy} (hy : y ∈ Ky) :
    Φ ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, xs k) y -
        Φ x ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, ys k) ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (Φ (xs k) y - Φ x (ys k)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw_sum : ∑ _k ∈ Finset.range N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
  have hjen_x := (hconv_x y hy).map_sum_le (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) hw_sum
    (fun k _ ↦ hxs k)
  have hjen_y := (hconv_y x hx).le_map_sum (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) hw_sum
    (fun k _ ↦ hys k)
  simp only [smul_eq_mul, ← Finset.smul_sum, ← Finset.mul_sum] at hjen_x hjen_y
  rw [Finset.sum_sub_distrib, mul_sub]; linarith

/-- **Smooth saddle-point ergodic $O(1 / N)$ duality-gap convergence** on `prodSetLp Kx Ky`. -/
theorem mirrorProxAvg_saddle_gap_le {Kx : Set Hx} {Ky : Set Hy}
    (hKx_cl : IsClosed Kx) (hKy_cl : IsClosed Ky)
    {Φ : Hx → Hy → ℝ} {gx : Hx → Hy → Hx} {gy : Hx → Hy → Hy}
    (hconv_x : ∀ y ∈ Ky, ConvexOn ℝ Kx (fun x ↦ Φ x y))
    (hconv_y : ∀ x ∈ Kx, ConcaveOn ℝ Ky (fun y ↦ Φ x y))
    (hgx : ∀ x ∈ Kx, ∀ y ∈ Ky, HasGradientAt (fun u ↦ Φ u y) (gx x y) x)
    (hgy : ∀ x ∈ Kx, ∀ y ∈ Ky, HasGradientAt (fun v ↦ Φ x v) (gy x y) y) {γ L : ℝ}
    (hlip : ∀ z₁ ∈ prodSetLp Kx Ky, ∀ z₂ ∈ prodSetLp Kx Ky,
      ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ≤ L * ‖z₁ - z₂‖)
    {x₀ : Hx} {y₀ : Hy} (hx₀ : x₀ ∈ Kx) (hy₀ : y₀ ∈ Ky)
    (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1) {N : ℕ} (hN : 0 < N) :
    let K := prodSetLp Kx Ky; let F := saddleGradOp gx gy
    let avg := mirrorProxAvg K γ F (WithLp.toLp 2 (x₀, y₀)) N
    avg.fst ∈ Kx ∧ avg.snd ∈ Ky ∧ ∀ x ∈ Kx, ∀ y ∈ Ky,
      Φ avg.fst y - Φ x avg.snd ≤ (1 / (2 * γ * (N : ℝ))) * (‖x₀ - x‖ ^ 2 + ‖y₀ - y‖ ^ 2) := by
  intro K F avg
  have hK_cl := isClosed_prodSetLp hKx_cl hKy_cl
  have hK_cv := convex_prodSetLp (hconv_x y₀ hy₀).1 (hconv_y x₀ hx₀).1
  have havg_mem := mirrorProxAvg_mem hK_cl hK_cv γ F (⟨hx₀, hy₀⟩ : WithLp.toLp 2 (x₀, y₀) ∈ K) hN
  refine ⟨havg_mem.1, havg_mem.2, fun x hx y hy ↦ ?_⟩
  let zseq := mirrorProxHalfSeq K γ F (WithLp.toLp 2 (x₀, y₀))
  have hzs : ∀ k, zseq k ∈ K := fun k ↦
    mirrorProxHalfSeq_mem hK_cl hK_cv γ F (⟨hx₀, hy₀⟩ : WithLp.toLp 2 (x₀, y₀) ∈ K) k
  have hjen := saddle_avg_jensen_sub_le hconv_x hconv_y hN
    (fun k ↦ (hzs k).1) (fun k ↦ (hzs k).2) hx hy
  rw [show ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (zseq k).fst) = avg.fst from by
      change _ = (mirrorProxAvg K γ F (WithLp.toLp 2 (x₀, y₀)) N).ofLp.1
      rw [mirrorProxAvg_def, WithLp.ofLp_smul, Prod.smul_fst, WithLp.ofLp_sum,
        Prod.fst_sum]; rfl,
    show ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (zseq k).snd) = avg.snd from by
      change _ = (mirrorProxAvg K γ F (WithLp.toLp 2 (x₀, y₀)) N).ofLp.2
      rw [mirrorProxAvg_def, WithLp.ofLp_smul, Prod.smul_snd, WithLp.ofLp_sum,
        Prod.snd_sum]; rfl] at hjen
  have hlin : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (Φ (zseq k).fst y - Φ x (zseq k).snd) ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪F (zseq k), zseq k - WithLp.toLp 2 (x, y)⟫_ℝ :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
      rw [real_inner_comm]
      exact saddle_gap_le_inner_saddleGradOp (hzs k) (⟨hx, hy⟩ : WithLp.toLp 2 (x, y) ∈ K)
        (hconv_x _ (hzs k).2) (hconv_y _ (hzs k).1) (hgx _ (hzs k).1 _ (hzs k).2).hasFDerivAt
        (hgy _ (hzs k).1 _ (hzs k).2).hasFDerivAt) (inv_nonneg.mpr (Nat.cast_pos.mpr hN).le)
  have hminty := mirrorProxAvg_minty_gap_le hK_cl hK_cv hlip
    (⟨hx₀, hy₀⟩ : WithLp.toLp 2 (x₀, y₀) ∈ K) (⟨hx, hy⟩ : WithLp.toLp 2 (x, y) ∈ K) hγ hL hγL hN
  rw [show ‖WithLp.toLp 2 (x₀, y₀) - WithLp.toLp 2 (x, y)‖ ^ 2 =
    ‖x₀ - x‖ ^ 2 + ‖y₀ - y‖ ^ 2 by rw [WithLp.prod_norm_sq_eq_of_L2]; rfl] at hminty
  exact hjen.trans (hlin.trans hminty)

end SaddlePointExtragradient

/-! ### 3. Block-Weighted Extragradient / Mirror-Prox on `PiLp 2 H` -/
section BlockWeightedNorms

variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]

/-- Block-weighted squared norm `∑ i, w i * ‖x i‖ ^ 2` on `PiLp 2 H`. -/
def piLpBlockWeightedNormSq (w : ι → ℝ) (x : PiLp 2 H) : ℝ := ∑ i : ι, w i * ‖x i‖ ^ 2

/-- Definitional unfolding of `Optimization.piLpBlockWeightedNormSq`. -/
theorem piLpBlockWeightedNormSq_def (w : ι → ℝ) (x : PiLp 2 H) :
    piLpBlockWeightedNormSq w x = ∑ i : ι, w i * ‖x i‖ ^ 2 := rfl

/-- Block-weighted dual squared norm `∑ i, (w i)⁻¹ * ‖g i‖ ^ 2` on `PiLp 2 H`. -/
noncomputable def blockWeightedDualNormSq (w : ι → ℝ) (g : PiLp 2 H) : ℝ :=
  ∑ i : ι, (w i)⁻¹ * ‖g i‖ ^ 2

/-- Definitional unfolding of `Optimization.blockWeightedDualNormSq`. -/
theorem blockWeightedDualNormSq_def (w : ι → ℝ) (g : PiLp 2 H) :
    blockWeightedDualNormSq w g = ∑ i : ι, (w i)⁻¹ * ‖g i‖ ^ 2 := rfl

/-- Nonnegativity of `Optimization.piLpBlockWeightedNormSq` under nonnegative weights. -/
theorem piLpBlockWeightedNormSq_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : PiLp 2 H) :
    0 ≤ piLpBlockWeightedNormSq w x := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Nonnegativity of `Optimization.blockWeightedDualNormSq` under nonnegative weights. -/
theorem blockWeightedDualNormSq_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (g : PiLp 2 H) :
    0 ≤ blockWeightedDualNormSq w g :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hw i)) (sq_nonneg _)

/-- Unit weights reduce `Optimization.piLpBlockWeightedNormSq` to `‖x‖ ^ 2`. -/
@[simp, grind =] theorem piLpBlockWeightedNormSq_one (x : PiLp 2 H) :
    piLpBlockWeightedNormSq 1 x = ‖x‖ ^ 2 := by
  simp [piLpBlockWeightedNormSq_def, PiLp.norm_sq_eq_of_L2]

end BlockWeightedNorms
section BlockWeightedGeometry

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Block-weighted inner product `∑ i, w i * ⟪x i, y i⟫_ℝ` on `PiLp 2 H`. -/
def piLpBlockWeightedInner (w : ι → ℝ) (x y : PiLp 2 H) : ℝ := ∑ i : ι, w i * ⟪x i, y i⟫_ℝ

/-- Definitional unfolding of `Optimization.piLpBlockWeightedInner`. -/
theorem piLpBlockWeightedInner_def (w : ι → ℝ) (x y : PiLp 2 H) :
    piLpBlockWeightedInner w x y = ∑ i : ι, w i * ⟪x i, y i⟫_ℝ := rfl

/-- Continuous linear map scaling coordinate `i` of `PiLp 2 H` by `Real.sqrt (w i)`. -/
noncomputable def blockScaleCLM (w : ι → ℝ) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ Real.sqrt (w i) • x i)
      map_add' := fun x y ↦ by ext i; exact smul_add (Real.sqrt (w i)) (x i) (y i)
      map_smul' := fun c x ↦ by ext i; exact smul_comm (Real.sqrt (w i)) c (x i) }
    (⨆ i : ι, Real.sqrt (w i))
    (fun x ↦ by
      have hnn : 0 ≤ ⨆ i : ι, Real.sqrt (w i) := (isEmpty_or_nonempty ι).elim (fun _ ↦ by simp)
        fun ⟨i⟩ ↦ le_ciSup_of_le (Finite.bddAbove_range _) i (Real.sqrt_nonneg _)
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg x)), mul_pow,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖Real.sqrt (w i) • x i‖ ^ 2 ≤ (⨆ j : ι, Real.sqrt (w j)) ^ 2 * ‖x i‖ ^ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      gcongr; exact le_ciSup (f := fun j : ι ↦ Real.sqrt (w j)) (Finite.bddAbove_range _) i)

/-- Coordinate evaluation of `Optimization.blockScaleCLM`. -/
@[simp, grind =] theorem blockScaleCLM_apply (w : ι → ℝ) (x : PiLp 2 H) (i : ι) :
    blockScaleCLM w x i = Real.sqrt (w i) • x i := rfl

/-- Continuous linear equivalence scaling coordinate `i` of `PiLp 2 H` by `Real.sqrt (w i)`. -/
noncomputable def blockScaleCLE {w : ι → ℝ} (hw : ∀ i, 0 < w i) : PiLp 2 H ≃L[ℝ] PiLp 2 H :=
  ContinuousLinearEquiv.ofContinuousLinearMap (blockScaleCLM w) (blockScaleCLM (fun i ↦ (w i)⁻¹))
    (by
      ext y i
      change Real.sqrt (w i) • (Real.sqrt (w i)⁻¹ • y i) = y i
      rw [smul_smul, ← Real.sqrt_mul (hw i).le, mul_inv_cancel₀ (hw i).ne',
        Real.sqrt_one, one_smul])
    (by
      ext x i
      change Real.sqrt (w i)⁻¹ • (Real.sqrt (w i) • x i) = x i
      rw [smul_smul, ← Real.sqrt_mul (inv_nonneg.mpr (hw i).le), inv_mul_cancel₀ (hw i).ne',
        Real.sqrt_one, one_smul])

/-- Forward coordinate evaluation of `Optimization.blockScaleCLE`. -/
@[simp, grind =] theorem blockScaleCLE_apply {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (x : PiLp 2 H) (i : ι) : blockScaleCLE hw x i = Real.sqrt (w i) • x i := rfl

/-- Inverse coordinate evaluation of `Optimization.blockScaleCLE`. -/
@[simp, grind =] theorem blockScaleCLE_symm_apply {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (y : PiLp 2 H) (i : ι) : (blockScaleCLE hw).symm y i = (Real.sqrt (w i))⁻¹ • y i := by
  change Real.sqrt (w i)⁻¹ • y i = _; rw [Real.sqrt_inv]

/-- `‖blockScaleCLE hw x‖ ^ 2` equals `piLpBlockWeightedNormSq w x`. -/
@[simp] theorem norm_blockScaleCLE_sq {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x : PiLp 2 H) :
    ‖blockScaleCLE hw x‖ ^ 2 = piLpBlockWeightedNormSq w x := by
  rw [PiLp.norm_sq_eq_of_L2, piLpBlockWeightedNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [blockScaleCLE_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hw i).le]

/-- `‖(blockScaleCLE hw).symm g‖ ^ 2` equals `blockWeightedDualNormSq w g`. -/
@[simp] theorem norm_blockScaleCLE_symm_sq {w : ι → ℝ} (hw : ∀ i, 0 < w i) (g : PiLp 2 H) :
    ‖(blockScaleCLE hw).symm g‖ ^ 2 = blockWeightedDualNormSq w g := by
  rw [PiLp.norm_sq_eq_of_L2, blockWeightedDualNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [blockScaleCLE_symm_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt (hw i).le]

/-- `blockScaleCLE hw` turns `piLpBlockWeightedInner w` into the standard `PiLp 2` inner product. -/
theorem inner_blockScaleCLE {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x y : PiLp 2 H) :
    ⟪blockScaleCLE hw x, blockScaleCLE hw y⟫_ℝ = piLpBlockWeightedInner w x y := by
  rw [PiLp.inner_apply, piLpBlockWeightedInner_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪Real.sqrt (w i) • x i, Real.sqrt (w i) • y i⟫_ℝ = w i * ⟪x i, y i⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt (hw i).le]

/-- Duality cancellation: `⟪(blockScaleCLE hw).symm g, blockScaleCLE hw y⟫_ℝ = ⟪g, y⟫_ℝ`. -/
theorem inner_blockScaleCLE_symm_left {w : ι → ℝ} (hw : ∀ i, 0 < w i) (g y : PiLp 2 H) :
    ⟪(blockScaleCLE hw).symm g, blockScaleCLE hw y⟫_ℝ = ⟪g, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockScaleCLE_symm_apply, blockScaleCLE_apply, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne', one_mul]

/-- Symmetric duality cancellation:
`⟪blockScaleCLE hw y, (blockScaleCLE hw).symm g⟫_ℝ = ⟪y, g⟫_ℝ`. -/
theorem inner_blockScaleCLE_symm_right {w : ι → ℝ} (hw : ∀ i, 0 < w i) (y g : PiLp 2 H) :
    ⟪blockScaleCLE hw y, (blockScaleCLE hw).symm g⟫_ℝ = ⟪y, g⟫_ℝ := by
  rw [real_inner_comm, inner_blockScaleCLE_symm_left, real_inner_comm]

private lemma weighted_lip_conj {w : ι → ℝ} (hw : ∀ i, 0 < w i) {F : PiLp 2 H → PiLp 2 H}
    {L : ℝ} (hL : 0 ≤ L) {x y : PiLp 2 H}
    (hlip : blockWeightedDualNormSq w (F x - F y) ≤ L ^ 2 * piLpBlockWeightedNormSq w (x - y)) :
    ‖(blockScaleCLE hw).symm (F ((blockScaleCLE hw).symm (blockScaleCLE hw x))) -
        (blockScaleCLE hw).symm (F ((blockScaleCLE hw).symm (blockScaleCLE hw y)))‖ ≤
      L * ‖blockScaleCLE hw x - blockScaleCLE hw y‖ := by
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rwa [← map_sub (blockScaleCLE hw).symm, ← map_sub (blockScaleCLE hw),
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow,
    norm_blockScaleCLE_symm_sq hw, norm_blockScaleCLE_sq hw]

end BlockWeightedGeometry

section BlockWeightedExtragradient

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]

/-- Proof-irrelevant block-weighted projection step minimizing
`⟪g, y⟫_ℝ + (1 / 2) * piLpBlockWeightedNormSq w (y - x)` over `y ∈ K`, defaulting to `x` outside
`∀ i, 0 < w i`. -/
noncomputable def weightedProjStep (K : Set (PiLp 2 H)) (w : ι → ℝ) (x g : PiLp 2 H) : PiLp 2 H :=
  @dite (PiLp 2 H) (∀ i, 0 < w i) (Classical.propDecidable _)
    (fun hw ↦ (blockScaleCLE hw).symm
      (metricProj (blockScaleCLE hw '' K) (blockScaleCLE hw x - (blockScaleCLE hw).symm g)))
    (fun _ ↦ x)

/-- Definitional unfolding of `Optimization.weightedProjStep`. -/
theorem weightedProjStep_def (K : Set (PiLp 2 H)) (w : ι → ℝ) (x g : PiLp 2 H) :
    weightedProjStep K w x g = @dite (PiLp 2 H) (∀ i, 0 < w i) (Classical.propDecidable _)
      (fun hw ↦ (blockScaleCLE hw).symm
        (metricProj (blockScaleCLE hw '' K) (blockScaleCLE hw x - (blockScaleCLE hw).symm g)))
      (fun _ ↦ x) := rfl

/-- Reduction of `Optimization.weightedProjStep` to `metricProj` on `blockScaleCLE hw '' K`. -/
theorem weightedProjStep_eq_symm_metricProj {K : Set (PiLp 2 H)} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (x g : PiLp 2 H) :
    weightedProjStep K w x g = (blockScaleCLE hw).symm
      (metricProj (blockScaleCLE hw '' K) (blockScaleCLE hw x - (blockScaleCLE hw).symm g)) := by
  rw [weightedProjStep_def, dite_eq_left hw]

/-- Outside the positive-weight locus, `Optimization.weightedProjStep` defaults to `x`. -/
theorem weightedProjStep_of_not {K : Set (PiLp 2 H)} {w : ι → ℝ} (hw : ¬ ∀ i, 0 < w i)
    (x g : PiLp 2 H) : weightedProjStep K w x g = x := by
  rw [weightedProjStep_def, dite_eq_right hw]

/-- For nonempty closed convex `K` and positive weights, `weightedProjStep K w x g` lies in `K`. -/
theorem weightedProjStep_mem {K : Set (PiLp 2 H)} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x g : PiLp 2 H) :
    weightedProjStep K w x g ∈ K := by
  rw [weightedProjStep_eq_symm_metricProj hw]
  rcases metricProj_mem (hne.image _) ((blockScaleCLE hw).isClosed_image.mpr hclosed)
    (hconv.linear_image (blockScaleCLE hw).toLinearMap)
    (blockScaleCLE hw x - (blockScaleCLE hw).symm g) with ⟨p, hp, hpeq⟩
  simpa [← hpeq] using hp

/-- Variational inequality characterization of `Optimization.weightedProjStep`. -/
theorem eq_weightedProjStep_iff {K : Set (PiLp 2 H)} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {x g p : PiLp 2 H} :
    p = weightedProjStep K w x g ↔
      p ∈ K ∧ ∀ y ∈ K, piLpBlockWeightedInner w (x - p) (y - p) - ⟪g, y - p⟫_ℝ ≤ 0 := by
  rw [weightedProjStep_eq_symm_metricProj hw, (blockScaleCLE hw).eq_symm_apply,
    eq_metricProj_iff (hne.image _) ((blockScaleCLE hw).isClosed_image.mpr hclosed)
      (hconv.linear_image (blockScaleCLE hw).toLinearMap)]
  have hrew (y : PiLp 2 H) : ⟪blockScaleCLE hw x - (blockScaleCLE hw).symm g - blockScaleCLE hw p,
        blockScaleCLE hw y - blockScaleCLE hw p⟫_ℝ =
      piLpBlockWeightedInner w (x - p) (y - p) - ⟪g, y - p⟫_ℝ := by
    rw [sub_right_comm (blockScaleCLE hw x), ← map_sub (blockScaleCLE hw),
      ← map_sub (blockScaleCLE hw), inner_sub_left, inner_blockScaleCLE hw,
      inner_blockScaleCLE_symm_left hw]
  constructor
  · rintro ⟨⟨q, hq, hqp⟩, hle⟩; have hpq : q = p := (blockScaleCLE hw).injective hqp; subst hpq
    exact ⟨hq, fun y hy ↦ by simpa [hrew y] using hle (blockScaleCLE hw y) ⟨y, hy, rfl⟩⟩
  · rintro ⟨hp, hle⟩; exact ⟨⟨p, hp, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; rw [hrew y]; exact hle y hy⟩

/-- Zero perturbation `g = 0` leaves points of `K` fixed under `weightedProjStep`. -/
@[simp] theorem weightedProjStep_zero_of_mem {K : Set (PiLp 2 H)} {w : ι → ℝ} {x : PiLp 2 H}
    (hx : x ∈ K) : weightedProjStep K w x 0 = x := by
  by_cases hw : ∀ i, 0 < w i
  · rw [weightedProjStep_eq_symm_metricProj hw, map_zero, sub_zero,
      metricProj_eq_self (⟨x, hx, rfl⟩ : blockScaleCLE hw x ∈ blockScaleCLE hw '' K),
      ContinuousLinearEquiv.symm_apply_apply]
  · exact weightedProjStep_of_not hw x 0

private noncomputable def smulCLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (c • ContinuousLinearMap.id ℝ E) (c⁻¹ • ContinuousLinearMap.id ℝ E)
    (by ext v; change c • (c⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul])
    (by ext v; change c⁻¹ • (c • v) = v; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul])

private lemma metricProj_smul_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S) (hconv : Convex ℝ S)
    {c : ℝ} (hc : 0 < c) (z : E) :
    metricProj ((fun v : E ↦ c • v) '' S) (c • z) = c • metricProj S z := by
  let e := smulCLE (E := E) hc; change metricProj (⇑e '' S) (c • z) = c • metricProj S z; symm
  rw [eq_metricProj_iff (hne.image _) (e.isClosed_image.mpr hclosed)
    (hconv.linear_image e.toLinearMap)]
  refine ⟨⟨metricProj S z, metricProj_mem hne hclosed hconv z, rfl⟩, fun _ ⟨y, hy, hy_eq⟩ ↦ ?_⟩
  rw [← hy_eq]; change ⟪c • z - c • metricProj S z, c • y - c • metricProj S z⟫_ℝ ≤ 0
  rw [← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le hc.le)
    (inner_sub_metricProj_le_zero hne hclosed hconv z hy)

/-- **Block-product splitting theorem**: on `productSet B` with positive weights,
`weightedProjStep (productSet B) w x g i = metricProj (B i) (x i - (w i)⁻¹ • g i)`. -/
theorem weightedProjStep_productSet_apply {B : ∀ i, Set (H i)}
    (hne : ∀ i, (B i).Nonempty) (hclosed : ∀ i, IsClosed (B i)) (hconv : ∀ i, Convex ℝ (B i))
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x g : PiLp 2 H) (i : ι) :
    weightedProjStep (productSet B) w x g i = metricProj (B i) (x i - (w i)⁻¹ • g i) := by
  rw [weightedProjStep_eq_symm_metricProj hw]
  have himg : blockScaleCLE hw '' productSet B =
      productSet (fun j ↦ (fun v : H j ↦ Real.sqrt (w j) • v) '' B j) := by
    ext y; simp only [mem_image, mem_productSet_iff]
    refine ⟨by rintro ⟨z, hz, rfl⟩ j; exact ⟨z j, hz j, rfl⟩, fun hy ↦ ?_⟩
    refine ⟨(blockScaleCLE hw).symm y, fun j ↦ ?_, (blockScaleCLE hw).apply_symm_apply y⟩
    rcases hy j with ⟨vj, hvj, hvjeq⟩
    rw [blockScaleCLE_symm_apply, ← hvjeq, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw j)).ne', one_smul]; exact hvj
  let ej (j : ι) := smulCLE (E := H j) (Real.sqrt_pos.mpr (hw j))
  have hmp := metricProj_productSet (fun j ↦ (hne j).image _)
    (fun j ↦ (ej j).isClosed_image.mpr (hclosed j))
    (fun j ↦ (hconv j).linear_image (ej j).toLinearMap)
    (blockScaleCLE hw x - (blockScaleCLE hw).symm g) i
  change (metricProj (productSet fun j ↦ (fun v : H j ↦ Real.sqrt (w j) • v) '' B j) _).ofLp i =
    metricProj ((fun v : H i ↦ Real.sqrt (w i) • v) '' B i) _ at hmp
  rw [himg, blockScaleCLE_symm_apply, hmp,
    show ((blockScaleCLE hw x - (blockScaleCLE hw).symm g) : PiLp 2 H) i =
      Real.sqrt (w i) • (x i - (w i)⁻¹ • g i) from by
      change blockScaleCLE hw x i - (blockScaleCLE hw).symm g i = _
      rw [blockScaleCLE_apply, blockScaleCLE_symm_apply, smul_sub, smul_smul,
        show Real.sqrt (w i) * (w i)⁻¹ = (Real.sqrt (w i))⁻¹ from mul_right_cancel₀
          (Real.sqrt_pos.mpr (hw i)).ne' (by
            rw [mul_right_comm, Real.mul_self_sqrt (hw i).le, mul_inv_cancel₀ (hw i).ne',
              inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne'])],
    metricProj_smul_image (hne i) (hclosed i) (hconv i) (Real.sqrt_pos.mpr (hw i)),
    smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne', one_smul]

/-- Block-weighted extragradient half-step `weightedProjStep K w x (γ • F x)`. -/
noncomputable def weightedExtragradientHalf (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : PiLp 2 H := weightedProjStep K w x (γ • F x)

/-- Definitional unfolding of `Optimization.weightedExtragradientHalf`. -/
theorem weightedExtragradientHalf_def (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    weightedExtragradientHalf K w γ F x = weightedProjStep K w x (γ • F x) := rfl

/-- Block-weighted extragradient full step. -/
noncomputable def weightedExtragradientStep (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : PiLp 2 H :=
  weightedProjStep K w x (γ • F (weightedExtragradientHalf K w γ F x))

/-- Definitional unfolding of `Optimization.weightedExtragradientStep`. -/
theorem weightedExtragradientStep_def (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : weightedExtragradientStep K w γ F x =
      weightedProjStep K w x (γ • F (weightedExtragradientHalf K w γ F x)) := rfl

/-- Block-weighted extragradient iterate sequence starting at `x₀`. -/
noncomputable def weightedExtragradientSeq (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) : ℕ → PiLp 2 H :=
  Nat.rec x₀ fun _ x ↦ weightedExtragradientStep K w γ F x

/-- Definitional unfolding of `Optimization.weightedExtragradientSeq`. -/
theorem weightedExtragradientSeq_def (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) : weightedExtragradientSeq K w γ F x₀ =
      Nat.rec x₀ fun _ x ↦ weightedExtragradientStep K w γ F x := rfl

/-- Initial iterate of `Optimization.weightedExtragradientSeq` equals `x₀`. -/
@[simp, grind =] theorem weightedExtragradientSeq_zero (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) : weightedExtragradientSeq K w γ F x₀ 0 = x₀ := rfl

/-- Recursive step of `Optimization.weightedExtragradientSeq`. -/
@[simp, grind =] theorem weightedExtragradientSeq_succ (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) (k : ℕ) :
    weightedExtragradientSeq K w γ F x₀ (k + 1) =
      weightedExtragradientStep K w γ F (weightedExtragradientSeq K w γ F x₀ k) := rfl

/-- Block-weighted extragradient half-step iterate sequence. -/
noncomputable def weightedExtragradientHalfSeq (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) (k : ℕ) : PiLp 2 H :=
  weightedExtragradientHalf K w γ F (weightedExtragradientSeq K w γ F x₀ k)

/-- Definitional unfolding of `Optimization.weightedExtragradientHalfSeq`. -/
theorem weightedExtragradientHalfSeq_def (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) (k : ℕ) :
    weightedExtragradientHalfSeq K w γ F x₀ k =
      weightedExtragradientHalf K w γ F (weightedExtragradientSeq K w γ F x₀ k) := rfl

/-- Cesàro ergodic average of the first `N` block-weighted extragradient half-steps. -/
noncomputable def weightedExtragradientAvg (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) (N : ℕ) : PiLp 2 H :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, weightedExtragradientHalfSeq K w γ F x₀ k

/-- Definitional unfolding of `Optimization.weightedExtragradientAvg`. -/
theorem weightedExtragradientAvg_def (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) (N : ℕ) : weightedExtragradientAvg K w γ F x₀ N =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, weightedExtragradientHalfSeq K w γ F x₀ k := rfl

/-- At `N = 0`, `Optimization.weightedExtragradientAvg` equals `0`. -/
@[simp, grind =] theorem weightedExtragradientAvg_zero (K : Set (PiLp 2 H)) (w : ι → ℝ) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) :
    weightedExtragradientAvg K w γ F x₀ 0 = 0 := by simp [weightedExtragradientAvg_def]

/-- Coordinatewise formula for `weightedExtragradientHalf` on `productSet B`. -/
theorem weightedExtragradientHalf_productSet_apply {B : ∀ i, Set (H i)}
    (hne : ∀ i, (B i).Nonempty) (hclosed : ∀ i, IsClosed (B i)) (hconv : ∀ i, Convex ℝ (B i))
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (γ : ℝ) (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (i : ι) :
    weightedExtragradientHalf (productSet B) w γ F x i =
      metricProj (B i) (x i - (γ / w i) • F x i) := by
  rw [weightedExtragradientHalf_def, weightedProjStep_productSet_apply hne hclosed hconv hw]
  change metricProj (B i) (x i - (w i)⁻¹ • (γ • F x i)) = _
  rw [smul_smul, div_eq_mul_inv, mul_comm]

/-- Coordinatewise formula for `weightedExtragradientStep` on `productSet B`. -/
theorem weightedExtragradientStep_productSet_apply {B : ∀ i, Set (H i)}
    (hne : ∀ i, (B i).Nonempty) (hclosed : ∀ i, IsClosed (B i)) (hconv : ∀ i, Convex ℝ (B i))
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (γ : ℝ) (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (i : ι) :
    weightedExtragradientStep (productSet B) w γ F x i =
      metricProj (B i) (x i - (γ / w i) •
        F (weightedExtragradientHalf (productSet B) w γ F x) i) := by
  rw [weightedExtragradientStep_def, weightedProjStep_productSet_apply hne hclosed hconv hw]
  change metricProj (B i) (x i - (w i)⁻¹ • (γ • F _ i)) = _
  rw [smul_smul, div_eq_mul_inv, mul_comm]

private noncomputable def blockScaleConj {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (F : PiLp 2 H → PiLp 2 H) (u : PiLp 2 H) : PiLp 2 H :=
  (blockScaleCLE hw).symm (F ((blockScaleCLE hw).symm u))

private lemma blockScaleCLE_weightedExtragradientHalf {K : Set (PiLp 2 H)} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (γ : ℝ) (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    blockScaleCLE hw (weightedExtragradientHalf K w γ F x) =
      mirrorProxHalf (blockScaleCLE hw '' K) γ (blockScaleConj hw F) (blockScaleCLE hw x) := by
  rw [weightedExtragradientHalf_def, weightedProjStep_eq_symm_metricProj hw,
    ContinuousLinearEquiv.apply_symm_apply, mirrorProxHalf_def, blockScaleConj,
    ContinuousLinearEquiv.symm_apply_apply, map_smul]

private lemma blockScaleCLE_weightedExtragradientStep {K : Set (PiLp 2 H)} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (γ : ℝ) (F : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    blockScaleCLE hw (weightedExtragradientStep K w γ F x) =
      mirrorProxStep (blockScaleCLE hw '' K) γ (blockScaleConj hw F) (blockScaleCLE hw x) := by
  rw [weightedExtragradientStep_def, weightedProjStep_eq_symm_metricProj hw,
    ContinuousLinearEquiv.apply_symm_apply, mirrorProxStep_def,
    ← blockScaleCLE_weightedExtragradientHalf hw, blockScaleConj,
    ContinuousLinearEquiv.symm_apply_apply, map_smul]

private lemma blockScaleCLE_weightedExtragradientHalfSeq {K : Set (PiLp 2 H)} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (γ : ℝ) (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) (k : ℕ) :
    blockScaleCLE hw (weightedExtragradientHalfSeq K w γ F x₀ k) = mirrorProxHalfSeq
      (blockScaleCLE hw '' K) γ (blockScaleConj hw F) (blockScaleCLE hw x₀) k := by
  have hseq : ∀ n, blockScaleCLE hw (weightedExtragradientSeq K w γ F x₀ n) = mirrorProxSeq
      (blockScaleCLE hw '' K) γ (blockScaleConj hw F) (blockScaleCLE hw x₀) n := fun n ↦ by
    induction n with
    | zero => simp
    | succ _ ih => rw [weightedExtragradientSeq_succ, mirrorProxSeq_succ,
        blockScaleCLE_weightedExtragradientStep hw, ih]
  rw [weightedExtragradientHalfSeq_def, mirrorProxHalfSeq_def,
    blockScaleCLE_weightedExtragradientHalf hw, hseq k]

private lemma blockScaleCLE_weightedExtragradientAvg {K : Set (PiLp 2 H)} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (γ : ℝ) (F : PiLp 2 H → PiLp 2 H) (x₀ : PiLp 2 H) (N : ℕ) :
    blockScaleCLE hw (weightedExtragradientAvg K w γ F x₀ N) = mirrorProxAvg
      (blockScaleCLE hw '' K) γ (blockScaleConj hw F) (blockScaleCLE hw x₀) N := by
  rw [weightedExtragradientAvg_def, mirrorProxAvg_def, map_smul, map_sum]
  exact congr_arg ((N : ℝ)⁻¹ • ·)
    (Finset.sum_congr rfl fun k _ ↦ blockScaleCLE_weightedExtragradientHalfSeq hw γ F x₀ k)

/-- Every full-step block-weighted extragradient iterate lies in `K` when `x₀ ∈ K`. -/
theorem weightedExtragradientSeq_mem {K : Set (PiLp 2 H)} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) {x₀ : PiLp 2 H} (hx₀ : x₀ ∈ K) (k : ℕ) :
    weightedExtragradientSeq K w γ F x₀ k ∈ K :=
  Nat.rec hx₀ (fun _ _ ↦ weightedProjStep_mem ⟨x₀, hx₀⟩ hclosed hconv hw _ _) k

/-- Every half-step block-weighted extragradient iterate lies in `K` when `x₀ ∈ K`. -/
theorem weightedExtragradientHalfSeq_mem {K : Set (PiLp 2 H)} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) {x₀ : PiLp 2 H} (hx₀ : x₀ ∈ K) (k : ℕ) :
    weightedExtragradientHalfSeq K w γ F x₀ k ∈ K :=
  weightedProjStep_mem ⟨x₀, hx₀⟩ hclosed hconv hw _ _

/-- For `0 < N` and `x₀ ∈ K`, `weightedExtragradientAvg K w γ F x₀ N` lies in `K`. -/
theorem weightedExtragradientAvg_mem {K : Set (PiLp 2 H)} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (γ : ℝ)
    (F : PiLp 2 H → PiLp 2 H) {x₀ : PiLp 2 H} (hx₀ : x₀ ∈ K) {N : ℕ} (hN : 0 < N) :
    weightedExtragradientAvg K w γ F x₀ N ∈ K := by
  have hD : blockScaleCLE hw (weightedExtragradientAvg K w γ F x₀ N) ∈ blockScaleCLE hw '' K := by
    rw [blockScaleCLE_weightedExtragradientAvg hw]
    exact mirrorProxAvg_mem ((blockScaleCLE hw).isClosed_image.mpr hclosed)
      (hconv.linear_image (blockScaleCLE hw).toLinearMap) γ _ ⟨x₀, hx₀, rfl⟩ hN
  rcases hD with ⟨y, hy, hy_eq⟩; rwa [← (blockScaleCLE hw).injective hy_eq]

/-- **Block-weighted three-point Korpelevich–Nemirovski one-step inequality** (sharp form). -/
theorem two_mul_step_inner_weightedExtragradientHalf_sub_add_le {K : Set (PiLp 2 H)}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {F : PiLp 2 H → PiLp 2 H} {γ L : ℝ} {x u : PiLp 2 H} (hx : x ∈ K) (hu : u ∈ K) (hγ : 0 ≤ γ)
    (hlip : blockWeightedDualNormSq w (F (weightedExtragradientHalf K w γ F x) - F x) ≤
      L ^ 2 * piLpBlockWeightedNormSq w (weightedExtragradientHalf K w γ F x - x)) :
    2 * γ * ⟪F (weightedExtragradientHalf K w γ F x),
        weightedExtragradientHalf K w γ F x - u⟫_ℝ ≤
      piLpBlockWeightedNormSq w (x - u) -
        piLpBlockWeightedNormSq w (weightedExtragradientStep K w γ F x - u) -
        (1 - (γ * L) ^ 2) * piLpBlockWeightedNormSq w (weightedExtragradientHalf K w γ F x -
          x) := by
  let D := blockScaleCLE (H := H) hw
  have hthree := two_mul_step_inner_mirrorProxHalf_sub_add_le (D.isClosed_image.mpr hclosed)
    (hconv.linear_image D.toLinearMap) (F := blockScaleConj hw F) (⟨x, hx, rfl⟩ : D x ∈ D '' K)
    (⟨u, hu, rfl⟩ : D u ∈ D '' K) hγ (L := |L|) (by
      rw [← blockScaleCLE_weightedExtragradientHalf hw]
      refine weighted_lip_conj hw (abs_nonneg L) ?_; simpa [sq_abs] using hlip)
  have hinner : ⟪blockScaleConj hw F (D (weightedExtragradientHalf K w γ F x)),
        D (weightedExtragradientHalf K w γ F x) - D u⟫_ℝ =
      ⟪F (weightedExtragradientHalf K w γ F x), weightedExtragradientHalf K w γ F x - u⟫_ℝ := by
    rw [blockScaleConj, ContinuousLinearEquiv.symm_apply_apply, ← map_sub D]
    exact inner_blockScaleCLE_symm_left hw _ _
  rwa [← blockScaleCLE_weightedExtragradientHalf hw, ← blockScaleCLE_weightedExtragradientStep hw,
    hinner, ← map_sub D x u, ← map_sub D _ u, ← map_sub D _ x, norm_blockScaleCLE_sq hw,
    norm_blockScaleCLE_sq hw, norm_blockScaleCLE_sq hw, mul_pow, sq_abs, ← mul_pow] at hthree

/-- **Block-weighted three-point Korpelevich–Nemirovski one-step inequality** (dropped-residual
form). -/
theorem two_mul_step_inner_weightedExtragradientHalf_sub_le {K : Set (PiLp 2 H)}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {F : PiLp 2 H → PiLp 2 H} {γ L : ℝ} {x u : PiLp 2 H} (hx : x ∈ K) (hu : u ∈ K)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    (hlip : blockWeightedDualNormSq w (F (weightedExtragradientHalf K w γ F x) - F x) ≤
      L ^ 2 * piLpBlockWeightedNormSq w (weightedExtragradientHalf K w γ F x - x)) :
    2 * γ * ⟪F (weightedExtragradientHalf K w γ F x),
        weightedExtragradientHalf K w γ F x - u⟫_ℝ ≤
      piLpBlockWeightedNormSq w (x - u) -
        piLpBlockWeightedNormSq w (weightedExtragradientStep K w γ F x - u) := by
  have hsharp := two_mul_step_inner_weightedExtragradientHalf_sub_add_le hclosed hconv hw hx hu
    hγ hlip
  linarith [mul_nonneg (sub_nonneg.mpr (show (γ * L) ^ 2 ≤ 1 by nlinarith [mul_nonneg hγ hL]))
    (piLpBlockWeightedNormSq_nonneg (fun i ↦ (hw i).le) (weightedExtragradientHalf K w γ F x - x))]

/-- **Block-weighted ergodic $O(1 / N)$ Minty gap bound** (without monotonicity). -/
theorem weightedExtragradientAvg_minty_gap_le {K : Set (PiLp 2 H)} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {F : PiLp 2 H → PiLp 2 H} {γ L : ℝ}
    (hlip : ∀ x ∈ K, ∀ y ∈ K,
      blockWeightedDualNormSq w (F x - F y) ≤ L ^ 2 * piLpBlockWeightedNormSq w (x - y))
    {x₀ u : PiLp 2 H} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ⟪F (weightedExtragradientHalfSeq K w γ F x₀ k),
          weightedExtragradientHalfSeq K w γ F x₀ k - u⟫_ℝ ≤
      (1 / (2 * γ * (N : ℝ))) * piLpBlockWeightedNormSq w (x₀ - u) := by
  let D := blockScaleCLE (H := H) hw
  have hminty := mirrorProxAvg_minty_gap_le (D.isClosed_image.mpr hclosed)
    (hconv.linear_image D.toLinearMap) (F := blockScaleConj hw F)
    (fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ ↦ hxe ▸ hye ▸ weighted_lip_conj hw hL (hlip x hx y hy))
    ⟨x₀, hx₀, rfl⟩ ⟨u, hu, rfl⟩ hγ hL hγL hN
  rw [← map_sub D x₀ u, norm_blockScaleCLE_sq hw, show ∑ k ∈ Finset.range N,
      ⟪blockScaleConj hw F (mirrorProxHalfSeq (D '' K) γ (blockScaleConj hw F) (D x₀) k),
        mirrorProxHalfSeq (D '' K) γ (blockScaleConj hw F) (D x₀) k - D u⟫_ℝ =
      ∑ k ∈ Finset.range N, ⟪F (weightedExtragradientHalfSeq K w γ F x₀ k),
        weightedExtragradientHalfSeq K w γ F x₀ k - u⟫_ℝ from Finset.sum_congr rfl fun k _ ↦ by
      rw [← blockScaleCLE_weightedExtragradientHalfSeq hw, blockScaleConj,
        ContinuousLinearEquiv.symm_apply_apply, ← map_sub D]
      exact inner_blockScaleCLE_symm_left hw _ _] at hminty
  exact hminty

/-- **Block-weighted ergodic $O(1 / N)$ dual variational-inequality gap convergence** on monotone
weighted-Lipschitz operators. -/
theorem weightedExtragradientAvg_vi_gap_le {K : Set (PiLp 2 H)} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {F : PiLp 2 H → PiLp 2 H}
    (hmono : GameTheory.IsMonotoneOperatorOn K F) {γ L : ℝ}
    (hlip : ∀ x ∈ K, ∀ y ∈ K,
      blockWeightedDualNormSq w (F x - F y) ≤ L ^ 2 * piLpBlockWeightedNormSq w (x - y))
    {x₀ u : PiLp 2 H} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hγL : γ * L ≤ 1) {N : ℕ} (hN : 0 < N) :
    ⟪F u, weightedExtragradientAvg K w γ F x₀ N - u⟫_ℝ ≤
      (1 / (2 * γ * (N : ℝ))) * piLpBlockWeightedNormSq w (x₀ - u) := by
  let D := blockScaleCLE (H := H) hw
  have hvi := mirrorProxAvg_vi_gap_le (D.isClosed_image.mpr hclosed)
    (hconv.linear_image D.toLinearMap) (F := blockScaleConj hw F) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      dsimp only [blockScaleConj, D]
      rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
        ← map_sub (blockScaleCLE hw).symm, ← map_sub (blockScaleCLE hw),
        inner_blockScaleCLE_symm_left hw]; exact hmono x hx y hy)
    (fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ ↦ hxe ▸ hye ▸ weighted_lip_conj hw hL (hlip x hx y hy))
    ⟨x₀, hx₀, rfl⟩ ⟨u, hu, rfl⟩ hγ hL hγL hN
  rwa [← blockScaleCLE_weightedExtragradientAvg hw, blockScaleConj,
    ContinuousLinearEquiv.symm_apply_apply, ← map_sub D, inner_blockScaleCLE_symm_left hw,
    ← map_sub D x₀ u, norm_blockScaleCLE_sq hw] at hvi

end BlockWeightedExtragradient

section SumBlockBasic

variable {ι₁ ι₂ : Type*} {H : ι₁ ⊕ ι₂ → Type*}

/-- Left block projection from `PiLp 2 H` (`H : ι₁ ⊕ ι₂ → Type*`) to the primal block space. -/
def sumLeftPiLp (z : PiLp 2 H) : PiLp 2 (fun i : ι₁ ↦ H (.inl i)) :=
  WithLp.toLp 2 (fun i ↦ z (.inl i))

/-- Right block projection from `PiLp 2 H` (`H : ι₁ ⊕ ι₂ → Type*`) to the dual block space. -/
def sumRightPiLp (z : PiLp 2 H) : PiLp 2 (fun j : ι₂ ↦ H (.inr j)) :=
  WithLp.toLp 2 (fun j ↦ z (.inr j))

/-- Block concatenation into `PiLp 2 H` (`H : ι₁ ⊕ ι₂ → Type*`). -/
def sumJoinPiLp (x : PiLp 2 (fun i : ι₁ ↦ H (.inl i))) (y : PiLp 2 (fun j : ι₂ ↦ H (.inr j))) :
    PiLp 2 H := WithLp.toLp 2 (fun k ↦ match k with | .inl i => x i | .inr j => y j)

/-- Left projection recovers `x` from `sumJoinPiLp x y`. -/
@[simp, grind =] theorem sumLeftPiLp_sumJoinPiLp (x : PiLp 2 (fun i : ι₁ ↦ H (.inl i)))
    (y : PiLp 2 (fun j : ι₂ ↦ H (.inr j))) : sumLeftPiLp (sumJoinPiLp x y) = x := by ext i; rfl

/-- Right projection recovers `y` from `sumJoinPiLp x y`. -/
@[simp, grind =] theorem sumRightPiLp_sumJoinPiLp (x : PiLp 2 (fun i : ι₁ ↦ H (.inl i)))
    (y : PiLp 2 (fun j : ι₂ ↦ H (.inr j))) : sumRightPiLp (sumJoinPiLp x y) = y := by ext j; rfl

/-- Reconstruction of `z : PiLp 2 H` from `sumLeftPiLp z` and `sumRightPiLp z`. -/
@[simp, grind =] theorem sumJoinPiLp_sumLeftPiLp_sumRightPiLp (z : PiLp 2 H) :
    sumJoinPiLp (sumLeftPiLp z) (sumRightPiLp z) = z := by ext k; cases k <;> rfl

/-- Product constraint set `{z | sumLeftPiLp z ∈ Kx ∧ sumRightPiLp z ∈ Ky}` inside `PiLp 2 H`. -/
def sumProductSet (Kx : Set (PiLp 2 (fun i : ι₁ ↦ H (.inl i))))
    (Ky : Set (PiLp 2 (fun j : ι₂ ↦ H (.inr j)))) : Set (PiLp 2 H) :=
  {z | sumLeftPiLp z ∈ Kx ∧ sumRightPiLp z ∈ Ky}

/-- Definitional unfolding of `Optimization.sumProductSet`. -/
theorem sumProductSet_def (Kx : Set (PiLp 2 (fun i : ι₁ ↦ H (.inl i))))
    (Ky : Set (PiLp 2 (fun j : ι₂ ↦ H (.inr j)))) :
    sumProductSet Kx Ky = {z : PiLp 2 H | sumLeftPiLp z ∈ Kx ∧ sumRightPiLp z ∈ Ky} := rfl

/-- Membership characterization for `Optimization.sumProductSet`. -/
@[simp, grind =] theorem mem_sumProductSet_iff {Kx : Set (PiLp 2 (fun i : ι₁ ↦ H (.inl i)))}
    {Ky : Set (PiLp 2 (fun j : ι₂ ↦ H (.inr j)))} {z : PiLp 2 H} :
    z ∈ sumProductSet Kx Ky ↔ sumLeftPiLp z ∈ Kx ∧ sumRightPiLp z ∈ Ky := Iff.rfl

/-- `sumProductSet` of two `productSet`s equals `productSet (Sum.rec Bx By)`. -/
theorem sumProductSet_productSet (Bx : ∀ i : ι₁, Set (H (.inl i)))
    (By : ∀ j : ι₂, Set (H (.inr j))) : sumProductSet (productSet Bx) (productSet By) =
      productSet (Sum.rec (motive := fun k ↦ Set (H k)) Bx By) := by
  ext z; simp only [mem_sumProductSet_iff, mem_productSet_iff, Sum.forall]; rfl

end SumBlockBasic

section BlockWeightedSaddlePoint

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {H : ι₁ ⊕ ι₂ → Type*}
  [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)] [∀ k, CompleteSpace (H k)]

/-- **Block-weighted smooth saddle-point ergodic $O(1 / N)$ duality-gap convergence** on
`sumProductSet Kx Ky`. -/
theorem weightedExtragradientAvg_sumProductSet_saddle_gap_le
    {Kx : Set (PiLp 2 (fun i : ι₁ ↦ H (.inl i)))} {Ky : Set (PiLp 2 (fun j : ι₂ ↦ H (.inr j)))}
    (hKx_cl : IsClosed Kx) (hKy_cl : IsClosed Ky) {w : ι₁ ⊕ ι₂ → ℝ} (hw : ∀ k, 0 < w k)
    {Φ : PiLp 2 (fun i : ι₁ ↦ H (.inl i)) → PiLp 2 (fun j : ι₂ ↦ H (.inr j)) → ℝ}
    {gx : PiLp 2 (fun i : ι₁ ↦ H (.inl i)) → PiLp 2 (fun j : ι₂ ↦ H (.inr j)) →
      PiLp 2 (fun i : ι₁ ↦ H (.inl i))}
    {gy : PiLp 2 (fun i : ι₁ ↦ H (.inl i)) → PiLp 2 (fun j : ι₂ ↦ H (.inr j)) →
      PiLp 2 (fun j : ι₂ ↦ H (.inr j))}
    (hconv_x : ∀ y ∈ Ky, ConvexOn ℝ Kx (fun x ↦ Φ x y))
    (hconv_y : ∀ x ∈ Kx, ConcaveOn ℝ Ky (fun y ↦ Φ x y))
    (hgx : ∀ x ∈ Kx, ∀ y ∈ Ky, HasGradientAt (fun u ↦ Φ u y) (gx x y) x)
    (hgy : ∀ x ∈ Kx, ∀ y ∈ Ky, HasGradientAt (fun v ↦ -Φ x v) (gy x y) y) {γ L : ℝ}
    (hlip : ∀ x₁ ∈ Kx, ∀ y₁ ∈ Ky, ∀ x₂ ∈ Kx, ∀ y₂ ∈ Ky,
      blockWeightedDualNormSq (fun i ↦ w (.inl i)) (gx x₁ y₁ - gx x₂ y₂) +
        blockWeightedDualNormSq (fun j ↦ w (.inr j)) (gy x₁ y₁ - gy x₂ y₂) ≤
        L ^ 2 * (piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) (x₁ - x₂) +
          piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) (y₁ - y₂)))
    {x₀ : PiLp 2 (fun i : ι₁ ↦ H (.inl i))} {y₀ : PiLp 2 (fun j : ι₂ ↦ H (.inr j))}
    (hx₀ : x₀ ∈ Kx) (hy₀ : y₀ ∈ Ky) (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    let K := sumProductSet Kx Ky
    let F : PiLp 2 H → PiLp 2 H := fun z ↦
      sumJoinPiLp (gx (sumLeftPiLp z) (sumRightPiLp z)) (gy (sumLeftPiLp z) (sumRightPiLp z))
    let avg := weightedExtragradientAvg K w γ F (sumJoinPiLp x₀ y₀) N
    sumLeftPiLp avg ∈ Kx ∧ sumRightPiLp avg ∈ Ky ∧ ∀ x ∈ Kx, ∀ y ∈ Ky,
      Φ (sumLeftPiLp avg) y - Φ x (sumRightPiLp avg) ≤ (1 / (2 * γ * (N : ℝ))) *
        (piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) (x₀ - x) +
          piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) (y₀ - y)) := by
  intro K F avg
  have hK_cl : IsClosed K :=
    (hKx_cl.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      PiLp.continuous_apply 2 H (.inl i)))).inter (hKy_cl.preimage
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 H (.inr j))))
  have hK_cv : Convex ℝ K := fun _ hz₁ _ hz₂ _ _ ha hb hab ↦
    ⟨(hconv_x y₀ hy₀).1 hz₁.1 hz₂.1 ha hb hab, (hconv_y x₀ hx₀).1 hz₁.2 hz₂.2 ha hb hab⟩
  have hz₀ : sumJoinPiLp x₀ y₀ ∈ K := ⟨by simp [hx₀], by simp [hy₀]⟩
  have hsub (x₁ x₂ : PiLp 2 (fun i : ι₁ ↦ H (.inl i))) (y₁ y₂ : PiLp 2 (fun j : ι₂ ↦ H (.inr j))) :
      sumJoinPiLp x₁ y₁ - sumJoinPiLp x₂ y₂ = sumJoinPiLp (x₁ - x₂) (y₁ - y₂) := by
    ext k; cases k <;> rfl
  have hbn (x : PiLp 2 (fun i : ι₁ ↦ H (.inl i))) (y : PiLp 2 (fun j : ι₂ ↦ H (.inr j))) :
      piLpBlockWeightedNormSq w (sumJoinPiLp x y) = piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) x +
        piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) y := by simp [piLpBlockWeightedNormSq_def]; rfl
  have hdn (x : PiLp 2 (fun i : ι₁ ↦ H (.inl i))) (y : PiLp 2 (fun j : ι₂ ↦ H (.inr j))) :
      blockWeightedDualNormSq w (sumJoinPiLp x y) = blockWeightedDualNormSq (fun i ↦ w (.inl i)) x +
        blockWeightedDualNormSq (fun j ↦ w (.inr j)) y := by simp [blockWeightedDualNormSq_def]; rfl
  have hlip_F : ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      blockWeightedDualNormSq w (F z₁ - F z₂) ≤ L ^ 2 * piLpBlockWeightedNormSq w (z₁ - z₂) := by
    intro z₁ hz₁ z₂ hz₂; dsimp only [F]
    rw [hsub, hdn, ← sumJoinPiLp_sumLeftPiLp_sumRightPiLp z₁,
      ← sumJoinPiLp_sumLeftPiLp_sumRightPiLp z₂, hsub, hbn]
    simp only [sumLeftPiLp_sumJoinPiLp, sumRightPiLp_sumJoinPiLp]
    exact hlip _ hz₁.1 _ hz₁.2 _ hz₂.1 _ hz₂.2
  have havg_mem := weightedExtragradientAvg_mem hK_cl hK_cv hw γ F hz₀ hN
  refine ⟨havg_mem.1, havg_mem.2, fun x hx y hy ↦ ?_⟩
  let zseq := weightedExtragradientHalfSeq K w γ F (sumJoinPiLp x₀ y₀)
  have hzs : ∀ k, zseq k ∈ K := fun k ↦ weightedExtragradientHalfSeq_mem hK_cl hK_cv hw γ F hz₀ k
  have hjen := saddle_avg_jensen_sub_le hconv_x hconv_y hN (fun k ↦ (hzs k).1)
    (fun k ↦ (hzs k).2) hx hy
  rw [show ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, sumLeftPiLp (zseq k)) = sumLeftPiLp avg from by
      ext i; simp [avg, zseq, weightedExtragradientAvg_def, sumLeftPiLp, Finset.sum_apply],
    show ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, sumRightPiLp (zseq k)) = sumRightPiLp avg from by
      ext j; simp [avg, zseq, weightedExtragradientAvg_def, sumRightPiLp, Finset.sum_apply]] at hjen
  have hlin : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      (Φ (sumLeftPiLp (zseq k)) y - Φ x (sumRightPiLp (zseq k))) ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪F (zseq k), zseq k - sumJoinPiLp x y⟫_ℝ :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
      rw [show ⟪F (zseq k), zseq k - sumJoinPiLp x y⟫_ℝ =
          ⟪gx (sumLeftPiLp (zseq k)) (sumRightPiLp (zseq k)), sumLeftPiLp (zseq k) - x⟫_ℝ +
            ⟪gy (sumLeftPiLp (zseq k)) (sumRightPiLp (zseq k)), sumRightPiLp (zseq k) - y⟫_ℝ
        from by nth_rw 2 [← sumJoinPiLp_sumLeftPiLp_sumRightPiLp (zseq k)]; rw [hsub,
          PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]; rfl]
      linarith only [convexOn_inner_sub_le_of_hasGradientAt (hconv_x _ (hzs k).2)
          (hzs k).1 hx (hgx _ (hzs k).1 _ (hzs k).2),
        concaveOn_inner_sub_le_of_hasGradientAt (hconv_y _ (hzs k).1) (hzs k).2 hy
          (hgy _ (hzs k).1 _ (hzs k).2)]) (inv_nonneg.mpr (Nat.cast_pos.mpr hN).le)
  have hminty := weightedExtragradientAvg_minty_gap_le hK_cl hK_cv hw hlip_F hz₀
    (⟨by simp [hx], by simp [hy]⟩ : sumJoinPiLp x y ∈ K) hγ hL hγL hN
  rw [hsub, hbn] at hminty; exact hjen.trans (hlin.trans hminty)

/-- **Block-partitioned weighted smooth saddle-point ergodic $O(1 / N)$ duality-gap convergence**
on `productSet Bx × productSet By` (`productSet (Sum.rec Bx By)`). -/
theorem weightedExtragradientAvg_saddle_gap_le
    {Bx : ∀ i : ι₁, Set (H (.inl i))} {By : ∀ j : ι₂, Set (H (.inr j))}
    (hBx_cl : ∀ i, IsClosed (Bx i)) (hBy_cl : ∀ j, IsClosed (By j))
    {w : ι₁ ⊕ ι₂ → ℝ} (hw : ∀ k, 0 < w k)
    {Φ : PiLp 2 (fun i : ι₁ ↦ H (.inl i)) → PiLp 2 (fun j : ι₂ ↦ H (.inr j)) → ℝ}
    {gx : PiLp 2 (fun i : ι₁ ↦ H (.inl i)) → PiLp 2 (fun j : ι₂ ↦ H (.inr j)) →
      PiLp 2 (fun i : ι₁ ↦ H (.inl i))}
    {gy : PiLp 2 (fun i : ι₁ ↦ H (.inl i)) → PiLp 2 (fun j : ι₂ ↦ H (.inr j)) →
      PiLp 2 (fun j : ι₂ ↦ H (.inr j))}
    (hconv_x : ∀ y ∈ productSet By, ConvexOn ℝ (productSet Bx) (fun x ↦ Φ x y))
    (hconv_y : ∀ x ∈ productSet Bx, ConcaveOn ℝ (productSet By) (fun y ↦ Φ x y))
    (hgx : ∀ x ∈ productSet Bx, ∀ y ∈ productSet By, HasGradientAt (fun u ↦ Φ u y) (gx x y) x)
    (hgy : ∀ x ∈ productSet Bx, ∀ y ∈ productSet By, HasGradientAt (fun v ↦ -Φ x v) (gy x y) y)
    {γ L : ℝ} (hlip : ∀ x₁ ∈ productSet Bx, ∀ y₁ ∈ productSet By,
      ∀ x₂ ∈ productSet Bx, ∀ y₂ ∈ productSet By,
      blockWeightedDualNormSq (fun i ↦ w (.inl i)) (gx x₁ y₁ - gx x₂ y₂) +
        blockWeightedDualNormSq (fun j ↦ w (.inr j)) (gy x₁ y₁ - gy x₂ y₂) ≤
        L ^ 2 * (piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) (x₁ - x₂) +
          piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) (y₁ - y₂)))
    {x₀ : PiLp 2 (fun i : ι₁ ↦ H (.inl i))} {y₀ : PiLp 2 (fun j : ι₂ ↦ H (.inr j))}
    (hx₀ : x₀ ∈ productSet Bx) (hy₀ : y₀ ∈ productSet By) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hγL : γ * L ≤ 1) {N : ℕ} (hN : 0 < N) :
    let K := productSet (Sum.rec (motive := fun k ↦ Set (H k)) Bx By)
    let F : PiLp 2 H → PiLp 2 H := fun z ↦
      sumJoinPiLp (gx (sumLeftPiLp z) (sumRightPiLp z)) (gy (sumLeftPiLp z) (sumRightPiLp z))
    let avg := weightedExtragradientAvg K w γ F (sumJoinPiLp x₀ y₀) N
    sumLeftPiLp avg ∈ productSet Bx ∧ sumRightPiLp avg ∈ productSet By ∧
      ∀ x ∈ productSet Bx, ∀ y ∈ productSet By,
        Φ (sumLeftPiLp avg) y - Φ x (sumRightPiLp avg) ≤ (1 / (2 * γ * (N : ℝ))) *
          (piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) (x₀ - x) +
            piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) (y₀ - y)) := by
  have hres := weightedExtragradientAvg_sumProductSet_saddle_gap_le
    (isClosed_productSet hBx_cl) (isClosed_productSet hBy_cl) hw hconv_x hconv_y hgx hgy hlip
    hx₀ hy₀ hγ hL hγL hN
  rw [sumProductSet_productSet] at hres; exact hres

end BlockWeightedSaddlePoint

/-! ### 4. Nontrivial and Sharpness Witnesses -/

section Witnesses

private lemma metricProj_Icc_eq {a b t : ℝ} (hab : a ≤ b) :
    metricProj (Set.Icc a b) t = max a (min b t) := by
  symm; rw [eq_metricProj_iff ⟨a, left_mem_Icc.mpr hab⟩ isClosed_Icc (convex_Icc a b)]
  refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, fun y ⟨hya, hyb⟩ ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total t a with hta | hat
  · rw [max_eq_left (by rw [min_eq_right (hta.trans hab)]; exact hta)]; nlinarith
  · rcases le_total t b with htb | hbt
    · rw [max_eq_right (by rw [min_eq_right htb]; exact hat), min_eq_right htb, sub_self, mul_zero]
    · rw [max_eq_right (by rw [min_eq_left hbt]; exact hab), min_eq_left hbt]; nlinarith

/-- Concrete bilinear saddle-point convergence witness on `[-1, 1] × [-1, 1] ⊆ WithLp 2 (ℝ × ℝ)`. -/
theorem bilinearSaddle_witness :
    let Kx : Set ℝ := Set.Icc (-1) 1; let Ky : Set ℝ := Set.Icc (-1) 1
    let Φ : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ y; let gy : ℝ → ℝ → ℝ := fun x _ ↦ x
    let K := prodSetLp Kx Ky; let F := saddleGradOp gx gy
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    IsSaddlePointOn Kx Ky Φ 0 0 ∧ mirrorProxHalf K 1 F z₀ = WithLp.toLp 2 (1, 1) ∧
      mirrorProxStep K 1 F z₀ = WithLp.toLp 2 (0, 1) ∧ mirrorProxAvg K 1 F z₀ 4 = 0 ∧
      ∀ N : ℕ, 0 < N → ∀ x ∈ Kx, ∀ y ∈ Ky,
        Φ (mirrorProxAvg K 1 F z₀ N).fst y - Φ x (mirrorProxAvg K 1 F z₀ N).snd ≤
          (1 / (2 * (1 : ℝ) * (N : ℝ))) * ((1 - x) ^ 2 + (0 - y) ^ 2) := by
  intro Kx Ky Φ gx gy K F z₀
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hconv_x : ∀ y ∈ Ky, ConvexOn ℝ Kx (fun x ↦ Φ x y) := fun y _ ↦ ⟨convex_Icc (-1) 1,
    fun x₁ _ x₂ _ a b _ _ _ ↦ by simp only [Φ, smul_eq_mul]; exact le_of_eq (by ring)⟩
  have hconv_y : ∀ x ∈ Kx, ConcaveOn ℝ Ky (fun y ↦ Φ x y) := fun x _ ↦ ⟨convex_Icc (-1) 1,
    fun y₁ _ y₂ _ a b _ _ _ ↦ by simp only [Φ, smul_eq_mul]; exact le_of_eq (by ring)⟩
  have hgx : ∀ x ∈ Kx, ∀ y ∈ Ky, HasGradientAt (fun u ↦ Φ u y) (gx x y) x := fun x _ y _ ↦ by
    simpa [Φ, gx] using ((hasDerivAt_id x).mul_const y).hasGradientAt'
  have hgy : ∀ x ∈ Kx, ∀ y ∈ Ky, HasGradientAt (fun v ↦ Φ x v) (gy x y) y := fun x _ y _ ↦ by
    simpa [Φ, gy] using ((hasDerivAt_id y).const_mul x).hasGradientAt'
  have hlip : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖F z₁ - F z₂‖ ≤ 1 * ‖z₁ - z₂‖ := fun z₁ _ z₂ _ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖z₁.snd - z₂.snd‖ ^ 2 + ‖-z₁.fst - -z₂.fst‖ ^ 2 ≤
      ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]; linarith only
  have hproj (u v : ℝ) : metricProj K (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (max (-1) (min 1 u), max (-1) (min 1 v)) := by
    rw [metricProj_prodSetLp hne isClosed_Icc (convex_Icc (-1) 1)
      hne isClosed_Icc (convex_Icc (-1) 1), metricProj_Icc_eq (by norm_num),
      metricProj_Icc_eq (by norm_num)]; rfl
  have hhalf (a b : ℝ) : mirrorProxHalf K 1 F (WithLp.toLp 2 (a, b)) =
      WithLp.toLp 2 (max (-1) (min 1 (a - b)), max (-1) (min 1 (b + a))) := by
    rw [mirrorProxHalf_def, show WithLp.toLp 2 (a, b) - (1 : ℝ) • F (WithLp.toLp 2 (a, b)) =
      WithLp.toLp 2 (a - b, b + a) from congrArg (WithLp.toLp 2)
        (Prod.ext (by simp [F, gx]) (by simp [F, gy, sub_neg_eq_add])), hproj]
  have hstep (a b : ℝ) : mirrorProxStep K 1 F (WithLp.toLp 2 (a, b)) =
      WithLp.toLp 2 (max (-1) (min 1 (a - max (-1) (min 1 (b + a)))),
        max (-1) (min 1 (b + max (-1) (min 1 (a - b))))) := by
    rw [mirrorProxStep_def, hhalf, show WithLp.toLp 2 (a, b) - (1 : ℝ) •
        F (WithLp.toLp 2 (max (-1) (min 1 (a - b)), max (-1) (min 1 (b + a)))) =
        WithLp.toLp 2 (a - max (-1) (min 1 (b + a)), b + max (-1) (min 1 (a - b))) from
      congrArg (WithLp.toLp 2) (Prod.ext (by simp [F, gx]) (by simp [F, gy, sub_neg_eq_add])),
      hproj]
  have hz0_h : mirrorProxHalf K 1 F z₀ = WithLp.toLp 2 (1, 1) :=
    (hhalf 1 0).trans (congrArg _ (Prod.ext (by norm_num) (by norm_num)))
  have hz0_s : mirrorProxStep K 1 F z₀ = WithLp.toLp 2 (0, 1) :=
    (hstep 1 0).trans (congrArg _ (Prod.ext (by norm_num) (by norm_num)))
  have havg4 : mirrorProxAvg K 1 F z₀ 4 = 0 := by
    have hs2 : mirrorProxSeq K 1 F z₀ 2 = WithLp.toLp 2 (-1, 0) := by
      rw [mirrorProxSeq_succ, show mirrorProxSeq K 1 F z₀ 1 = WithLp.toLp 2 (0, 1) from hz0_s,
        hstep]; exact congrArg _ (Prod.ext (by norm_num) (by norm_num))
    have hs3 : mirrorProxSeq K 1 F z₀ 3 = WithLp.toLp 2 (0, -1) := by
      rw [mirrorProxSeq_succ, hs2, hstep]
      exact congrArg _ (Prod.ext (by norm_num) (by norm_num))
    rw [mirrorProxAvg_def, show ∑ k ∈ Finset.range 4, mirrorProxHalfSeq K 1 F z₀ k = 0 by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      simp only [mirrorProxHalfSeq_def, mirrorProxSeq_zero,
        show mirrorProxSeq K 1 F z₀ 1 = WithLp.toLp 2 (0, 1) from hz0_s, hs2, hs3, hz0_h,
        hhalf]
      apply WithLp.ofLp_injective; ext <;> norm_num, smul_zero]
  refine ⟨fun x _ y _ ↦ by simp [Φ], hz0_h, hz0_s, havg4, fun N hN x hx y hy ↦ ?_⟩
  simpa [K, F, z₀] using (mirrorProxAvg_saddle_gap_le isClosed_Icc isClosed_Icc hconv_x hconv_y
    hgx hgy hlip (show (1 : ℝ) ∈ Kx by simp [Kx]) (show (0 : ℝ) ∈ Ky by simp [Ky])
    one_pos zero_le_one (by norm_num) hN).2.2 x hx y hy

/-- Sharpness of `γ * L ≤ 1` in the three-point inequality and Fejér monotonicity via
`r • GameTheory.planarSkew` (`r > 1`). -/
theorem mirrorProx_three_point_sharpness_planarSkew {r : ℝ} (hr : 1 < r) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ r • GameTheory.planarSkew x
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let y := mirrorProxHalf Set.univ 1 F x₀
    let z := mirrorProxStep Set.univ 1 F x₀
    GameTheory.IsMonotoneOperatorOn Set.univ F ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2), ‖F u - F v‖ ≤ r * ‖u - v‖) ∧
      GameTheory.IsVariationalInequalitySol Set.univ F 0 ∧
      y = WithLp.toLp 2 ![(1 : ℝ), -r] ∧ z = WithLp.toLp 2 ![(1 - r ^ 2 : ℝ), -r] ∧
      ‖x₀ - 0‖ ^ 2 - ‖z - 0‖ ^ 2 < 2 * (1 : ℝ) * ⟪F y, y - 0⟫_ℝ ∧
      ‖x₀ - 0‖ ^ 2 < ‖z - 0‖ ^ 2 := by
  intro F x₀ y z; have hr_pos : 0 < r := zero_lt_one.trans hr
  have hy_eq : y = WithLp.toLp 2 ![(1 : ℝ), -r] := by
    change mirrorProxHalf Set.univ 1 F x₀ = _
    rw [mirrorProxHalf_def, metricProj_eq_self (mem_univ _), one_smul]
    ext i; fin_cases i <;> simp [F, GameTheory.planarSkew_apply_zero,
      GameTheory.planarSkew_apply_one, x₀]
  have hz_eq : z = WithLp.toLp 2 ![(1 - r ^ 2 : ℝ), -r] := by
    change mirrorProxStep Set.univ 1 F x₀ = _
    rw [mirrorProxStep_def, metricProj_eq_self (mem_univ _), one_smul]
    change x₀ - F y = _; rw [hy_eq]; ext i; fin_cases i
    · simp [F, GameTheory.planarSkew_apply_zero, x₀]; ring
    · simp [F, GameTheory.planarSkew_apply_one, x₀]
  have hinner_y : ⟪F y, y - 0⟫_ℝ = 0 := by
    rw [sub_zero, hy_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [F, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]
  have hnorm_x₀ : ‖x₀ - 0‖ ^ 2 = 1 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [x₀]
  have hnorm_z : ‖z - 0‖ ^ 2 = 1 + r ^ 2 * (r ^ 2 - 1) := by
    rw [sub_zero, hz_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp; ring
  have hgap_pos : 0 < r ^ 2 * (r ^ 2 - 1) := mul_pos (by positivity) (by nlinarith)
  refine ⟨fun u _ v _ ↦ by
    change 0 ≤ ⟪r • GameTheory.planarSkew u - r • GameTheory.planarSkew v, u - v⟫_ℝ
    rw [← smul_sub, real_inner_smul_left]; exact mul_nonneg hr_pos.le
      (GameTheory.isMonotoneOperatorOn_planarSkew Set.univ u (mem_univ u) v (mem_univ v)),
    fun u v ↦ by
      change ‖r • GameTheory.planarSkew u - r • GameTheory.planarSkew v‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have h1 := GameTheory.lipschitzWith_one_planarSkew.dist_le_mul u v
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
      exact mul_le_mul_of_nonneg_left h1 hr_pos.le,
    ⟨mem_univ 0, fun w _ ↦ by
      have hs0 : GameTheory.planarSkew 0 = 0 := by ext i; fin_cases i <;> simp
      simp [F, hs0]⟩, hy_eq, hz_eq, ?_, ?_⟩ <;>
    linarith only [hinner_y, hnorm_x₀, hnorm_z, hgap_pos]

/-- Sharpness of `γ * L < 1` for full-step fixed points on `[-1, 1]`. -/
theorem mirrorProxStep_fixed_not_vi_at_one :
    let K : Set ℝ := Set.Icc (-1) 1; let F : ℝ → ℝ := id
    mirrorProxHalf K 1 F 1 = 0 ∧ mirrorProxStep K 1 F 1 = 1 ∧
      ¬ GameTheory.IsVariationalInequalitySol K F 1 := by
  intro K F
  have hh : mirrorProxHalf K 1 F 1 = 0 := by
    rw [mirrorProxHalf_def, metricProj_Icc_eq (by norm_num)]; norm_num [F]
  exact ⟨hh, by rw [mirrorProxStep_def, hh, metricProj_Icc_eq (by norm_num)]; norm_num [F],
    fun ⟨_, h⟩ ↦ by have h0 := h 0 (by norm_num [K]); simp [F] at h0; linarith⟩

/-- Failure of the ergodic dual VI gap bound without monotonicity on `[-1, 1]` with `F x = -x`. -/
theorem mirrorProxAvg_vi_gap_fails_without_monotone :
    let K : Set ℝ := Set.Icc (-1) 1; let F : ℝ → ℝ := fun x ↦ -x
    ¬ GameTheory.IsMonotoneOperatorOn K F ∧ (∀ x y : ℝ, ‖F x - F y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ N : ℕ, 0 < N → mirrorProxAvg K (1 / 2) F 1 N = 1) ∧
      ∀ N : ℕ, 3 ≤ N → (1 / (2 * (1 / 2 : ℝ) * (N : ℝ))) * ‖(1 : ℝ) - (-1)‖ ^ 2 <
        ⟪F (-1), mirrorProxAvg K (1 / 2) F 1 N - (-1)⟫_ℝ := by
  intro K F
  have hh1 : mirrorProxHalf K (1 / 2) F 1 = 1 := by
    rw [mirrorProxHalf_def, metricProj_Icc_eq (by norm_num)]; norm_num [F]
  have hs1 : mirrorProxStep K (1 / 2) F 1 = 1 := by
    rw [mirrorProxStep_def, hh1, metricProj_Icc_eq (by norm_num)]; norm_num [F]
  have hseq : ∀ k : ℕ, mirrorProxSeq K (1 / 2) F 1 k = 1 :=
    Nat.rec rfl fun _ ih ↦ by rw [mirrorProxSeq_succ, ih, hs1]
  have havg : ∀ N : ℕ, 0 < N → mirrorProxAvg K (1 / 2) F 1 N = 1 := fun N hN ↦ by
    rw [mirrorProxAvg_def]; simp_rw [mirrorProxHalfSeq_def, hseq, hh1]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hN).ne']
  refine ⟨GameTheory.not_isMonotoneOperatorOn_Icc_neg, fun x y ↦ by
    simp only [F, one_mul, Real.norm_eq_abs]; rw [show -x - -y = -(x - y) by ring, abs_neg],
    havg, fun N hN ↦ ?_⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [havg N (by omega), show (1 / (2 * (1 / 2 : ℝ) * (N : ℝ))) * ‖(1 : ℝ) - (-1)‖ ^ 2 =
      4 / (N : ℝ) by norm_num; ring,
    show ⟪F (-1), (1 : ℝ) - (-1)⟫_ℝ = 2 by simp [F]; norm_num,
    div_lt_iff₀ (by linarith only [hN3])]; linarith only [hN3]

/-- Heterogeneous two-block weighted extragradient witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem weightedExtragradient_finTwo_witness :
    let B : Fin 2 → Set ℝ := ![Set.Icc 0 2, Set.Icc (-1) 1]; let w : Fin 2 → ℝ := ![1, 4]
    let F : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
      fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1]
    let x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(1 : ℝ), 1]
    weightedExtragradientHalf (productSet B) w 1 F x₀ = WithLp.toLp 2 ![(0 : ℝ), 1 / 2] ∧
      weightedExtragradientStep (productSet B) w 1 F x₀ = WithLp.toLp 2 ![(1 : ℝ), 3 / 4] ∧
      ∀ N : ℕ, 0 < N → ∀ u ∈ productSet B,
        ⟪F u, weightedExtragradientAvg (productSet B) w 1 F x₀ N - u⟫_ℝ ≤
          (1 / (2 * (1 : ℝ) * (N : ℝ))) * piLpBlockWeightedNormSq w (x₀ - u) := by
  intro B w F x₀
  have hB_ne : ∀ i, (B i).Nonempty := fun i ↦ by fin_cases i <;> exact ⟨0, by simp [B]⟩
  have hB_cl : ∀ i, IsClosed (B i) := fun i ↦ by fin_cases i <;> exact isClosed_Icc
  have hB_cv : ∀ i, Convex ℝ (B i) := fun i ↦ by fin_cases i <;> exact convex_Icc _ _
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hy₀ : weightedExtragradientHalf (productSet B) w 1 F x₀ =
      WithLp.toLp 2 ![(0 : ℝ), 1 / 2] := by
    ext i; rw [weightedExtragradientHalf_productSet_apply hB_ne hB_cl hB_cv hw]
    fin_cases i
    · simp [B, w, F, x₀]
    · simp [B, w, F, x₀, metricProj_Icc_eq]; norm_num
  have hz₁ : weightedExtragradientStep (productSet B) w 1 F x₀ =
      WithLp.toLp 2 ![(1 : ℝ), 3 / 4] := by
    ext i; rw [weightedExtragradientStep_productSet_apply hB_ne hB_cl hB_cv hw, hy₀]
    fin_cases i
    · simp [B, w, F, x₀]
    · simp [B, w, F, x₀, metricProj_Icc_eq]; norm_num
  refine ⟨hy₀, hz₁, fun N hN u hu ↦ weightedExtragradientAvg_vi_gap_le (isClosed_productSet hB_cl)
    (convex_productSet hB_cv) hw (fun x _ y _ ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [F, WithLp.ofLp_sub, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)])
    (fun x _ y _ ↦ by
      rw [blockWeightedDualNormSq_def, piLpBlockWeightedNormSq_def, Fin.sum_univ_two,
        Fin.sum_univ_two, one_pow, one_mul]
      simp only [w, F, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]; linarith only [sq_nonneg (x 1 - y 1)])
    (fun i ↦ by fin_cases i <;> simp [B, x₀]) hu one_pos zero_le_one (by norm_num) hN⟩

end Witnesses

end Optimization
