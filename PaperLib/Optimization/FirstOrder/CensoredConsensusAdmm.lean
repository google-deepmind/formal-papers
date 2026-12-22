/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.CensoredConsensusStep
public import PaperLib.Optimization.FirstOrder.GraphLaplacianOperators
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Optimization.FirstOrder.MultiBlockAdmm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Monoid

/-!
# Communication-Censored Consensus ADMM on Connected Graphs

Global convergence analysis of Communication-Censored Consensus ADMM (CC-ADMM) for decentralized
optimization $\min_{x_v \in E} \sum_{v \in V} f_v(x_v)$ subject to $x_u = x_v$ on a finite
connected undirected graph $G = (V, E)$, for proper, lower semicontinuous, convex extended-real
objectives $f_v \colon E \to \overline{\mathbb{R}}$ and summable censoring thresholds
$(\delta_k)_{k \in \mathbb{N}}$, built on `CensoredConsensusStep` and
`GraphLaplacianOperators`.

## Main declarations

* **One-step Lyapunov & quasi-Fejér estimates (`Optimization`)**: `ccAdmm_one_step_ineq`,
  `ccAdmm_quasiFejer_setup`.
* **Global convergence (`Optimization`)**: `tendsto_ccAdmmIter`,
  `tendsto_ccAdmmIter_isConsensusMin`.
* **Non-vacuity & sharpness witnesses**: `exists_ccAdmm_convergent_fin2`,
  `exists_ccAdmm_disconnected_nonconsensus_fin4`, `exists_not_isConsensusKKT_fin2`.

## References

* Abhishek Bhardwaj, Wilhiam de Carvalho, Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin,
  *Communication-Censored-ADMM for Electric Vehicle Charging in Unbalanced Distribution Grids*,
  arXiv:2207.12664 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. One-step Lyapunov inequality and global convergence of CC-ADMM -/

private lemma tendsto_zero_of_norm_sq_le {E : Type*} [NormedAddCommGroup E] {g : ℕ → E}
    {u : ℕ → ℝ} {C : ℝ} (hle : ∀ k, ‖g k‖ ^ 2 ≤ C * u k) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖g k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hle
      (by simpa only [smul_eq_mul, mul_zero] using hu.const_mul C)
  have hn : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsq.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

section Convergence

variable {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cauchy_schwarz_dart_am_gm {α : Type*} [Fintype α] (u w : α → E) {t : ℝ}
    (ht : 0 < t) :
    ∑ d : α, ⟪u d, w d⟫ ≤
      (t / 2) * ∑ d : α, ‖u d‖ ^ 2 + (1 / (2 * t)) * ∑ d : α, ‖w d‖ ^ 2 := by
  let A : ℝ := ∑ d : α, ‖u d‖ ^ 2
  let B : ℝ := ∑ d : α, ‖w d‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ∑ d : α, ⟪u d, w d⟫ ≤ Real.sqrt A * Real.sqrt B :=
    (le_abs_self _).trans (((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun d _ ↦ abs_real_inner_le_norm (u d) (w d))).trans
      (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))
  have hprod : Real.sqrt t * Real.sqrt (1 / t) = 1 := by
    rw [← Real.sqrt_mul ht.le, one_div, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
  have hsq : 0 ≤ (Real.sqrt t * Real.sqrt A - Real.sqrt (1 / t) * Real.sqrt B) ^ 2 := sq_nonneg _
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (one_div_nonneg.mpr ht.le),
    Real.sq_sqrt hA, Real.sq_sqrt hB, show 2 * (Real.sqrt t * Real.sqrt A) *
      (Real.sqrt (1 / t) * Real.sqrt B) = 2 * (Real.sqrt t * Real.sqrt (1 / t)) *
        (Real.sqrt A * Real.sqrt B) by ring, hprod, mul_one] at hsq
  have hdiv : (t * A + (1 / t) * B) / 2 = (t / 2) * A + (1 / (2 * t)) * B := by
    field_simp [ht.ne']
  linarith

private lemma sum_two_mul_inner_eq {α : Type*} [Fintype α] (u v : α → E) :
    2 * ∑ d : α, ⟪u d, v d⟫ =
      ∑ d : α, ‖u d‖ ^ 2 - ∑ d : α, ‖u d - v d‖ ^ 2 + ∑ d : α, ‖v d‖ ^ 2 := by
  have hpol : ∀ d : α, 2 * ⟪u d, v d⟫ = ‖u d‖ ^ 2 - ‖u d - v d‖ ^ 2 + ‖v d‖ ^ 2 := fun d ↦ by
    have hsq := norm_sub_sq_real (u d) (v d); linarith
  rw [Finset.mul_sum]; simp_rw [hpol, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma norm_sq_sub_le_ccAdmmLyapunov {c : ℝ} (hc : 0 < c) (xStar : E)
    (qStar : G.Dart → E) (xHat : V → E) (q : G.Dart → E) (d : G.Dart) :
    ‖q d - qStar d‖ ^ 2 ≤ (4 * c) * ccAdmmLyapunov G c xStar qStar xHat q := by
  rw [ccAdmmLyapunov_def, sum_inner_graphSignlessLapOp]
  have hle := mul_le_mul_of_nonneg_left (Finset.single_le_sum (s := Finset.univ)
    (f := fun d' : G.Dart ↦ ‖q d' - qStar d'‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)) (by positivity : 0 ≤ 1 / (4 * c))
  have h1 := hle.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (c / 2) *
    ((1 / 2 : ℝ) * ∑ d' : G.Dart, ‖(xHat d'.fst - xStar) + (xHat d'.snd - xStar)‖ ^ 2)))
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * c)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : 4 * c ≠ 0), one_mul] at hm

private lemma norm_sq_add_le_ccAdmmLyapunov {c : ℝ} (hc : 0 < c) (xStar : E)
    (qStar : G.Dart → E) (xHat : V → E) (q : G.Dart → E) (d : G.Dart) :
    ‖(xHat d.fst - xStar) + (xHat d.snd - xStar)‖ ^ 2 ≤
      (4 / c) * ccAdmmLyapunov G c xStar qStar xHat q := by
  rw [ccAdmmLyapunov_def, sum_inner_graphSignlessLapOp]
  have hle := mul_le_mul_of_nonneg_left (Finset.single_le_sum (s := Finset.univ)
    (f := fun d' : G.Dart ↦ ‖(xHat d'.fst - xStar) + (xHat d'.snd - xStar)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)) (by positivity : 0 ≤ c / 4)
  have hsum_eq : (c / 4) * ∑ d' : G.Dart, ‖(xHat d'.fst - xStar) + (xHat d'.snd - xStar)‖ ^ 2 =
      (c / 2) * ((1 / 2 : ℝ) * ∑ d' : G.Dart,
        ‖(xHat d'.fst - xStar) + (xHat d'.snd - xStar)‖ ^ 2) := by ring
  have h1 := (hle.trans_eq hsum_eq).trans (le_add_of_nonneg_left (by positivity :
    0 ≤ (1 / (4 * c)) * ∑ d' : G.Dart, ‖q d' - qStar d'‖ ^ 2))
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / c)
  rwa [← mul_assoc, show (4 / c) * (c / 4) = 1 by field_simp [hc.ne'], one_mul] at hm

/-- One-step multiplicative-perturbation Lyapunov inequality for CC-ADMM:
at threshold `δ ≥ 0`, with dual lift `q' = q + c • dartIncidence G s'.xHat`,
`(1 - δ) * V(s'.xHat, q') + (1 / (4 * c)) * ΔQ + (c / 4) * ΔP ≤ V(s.xHat, q) + 2 c N (δ + δ²)`. -/
theorem ccAdmm_one_step_ineq [DecidableEq V] [CompleteSpace E] {f : V → E → EReal}
    (hf_prop : ∀ v, TauCeti.IsProper (f v))
    (hf_conv : ∀ v, Convex ℝ {p : E × ℝ | f v p.1 ≤ p.2})
    (hf_lsc : ∀ v, LowerSemicontinuous (f v))
    {c : ℝ} (hc : 0 < c) (hdeg : ∀ v : V, 0 < G.degree v)
    {xStar : E} {nuStar : V → E} {qStar : G.Dart → E}
    (hqStar : dartBoundary G qStar = nuStar)
    (hsub_star : ∀ v : V, -nuStar v ∈ TauCeti.subdifferential (innerₗ E) (f v) xStar)
    {δ : ℝ} (hδ : 0 ≤ δ) (s : CcAdmmIterate V E) (q : G.Dart → E)
    (hq : dartBoundary G q = s.nu) :
    let s' := ccAdmmStep G f c δ s
    let q' : G.Dart → E := q + c • dartIncidence G s'.xHat
    let ΔQ : ℝ := (1 / 2 : ℝ) * ∑ d : G.Dart, ‖q' d - q d‖ ^ 2
    let ΔP : ℝ := ∑ v : V, ⟪graphSignlessLapOp G (s'.xHat - s.xHat) v, s'.xHat v - s.xHat v⟫
    let N : ℝ := Fintype.card G.Dart
    (1 - δ) * ccAdmmLyapunov G c xStar qStar s'.xHat q' +
      (1 / (4 * c)) * ΔQ + (c / 4) * ΔP ≤
      ccAdmmLyapunov G c xStar qStar s.xHat q +
        (2 * c * N) * δ + (2 * c * N) * δ ^ 2 := by
  intro s' q' ΔQ ΔP N
  let e : V → E := s'.xHat - s'.x
  have hmono_sum : 0 ≤ ∑ v : V,
      ⟪-(s'.nu v - nuStar v) - c • graphSignlessLapOp G (s'.xHat - s.xHat) v +
        (2 * c) • graphDegOp G e v, (s'.xHat v - xStar) - e v⟫ := by
    refine Finset.sum_nonneg fun v _ ↦ ?_
    have hm := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ E) (hsub_star v)
      (ccAdmmStep_subdifferential G hf_prop hf_conv hf_lsc hc hdeg δ s v)
    simp only [innerₗ_apply_apply] at hm
    rw [show -(s'.nu v - nuStar v) - c • graphSignlessLapOp G (s'.xHat - s.xHat) v +
        (2 * c) • graphDegOp G e v = (-s'.nu v - c • graphSignlessLapOp G (s'.xHat - s.xHat) v +
          (2 * c) • graphDegOp G e v) - (-nuStar v) by abel,
      show (s'.xHat v - xStar) - e v = s'.x v - xStar by dsimp only [e]; rw [Pi.sub_apply]; abel,
      inner_sub_left, real_inner_comm (s'.x v - xStar), real_inner_comm (s'.x v - xStar)]
    exact sub_nonneg.mpr hm
  have hq'_bound : dartBoundary G q' = s'.nu := by
    dsimp only [q', s']
    rw [dartBoundary_add, dartBoundary_smul, hq, dartBoundary_dartIncidence, ccAdmmStep_nu]
  have hq_diff : q' - q = c • dartIncidence G (fun w ↦ s'.xHat w - xStar) := by
    ext d; simp [q', dartIncidence_apply, sub_sub_sub_cancel_right]
  have hnu_inner : ∑ v : V, ⟪s'.nu v - nuStar v, s'.xHat v - xStar⟫ =
      (1 / (4 * c)) * (∑ d : G.Dart, ‖q' d - qStar d‖ ^ 2 - ∑ d : G.Dart, ‖q d - qStar d‖ ^ 2 +
        ∑ d : G.Dart, ‖q' d - q d‖ ^ 2) := by
    rw [show ∑ v : V, ⟪s'.nu v - nuStar v, s'.xHat v - xStar⟫ =
        ∑ v : V, ⟪dartBoundary G (q' - qStar) v, s'.xHat v - xStar⟫ from by
      rw [dartBoundary_sub, hq'_bound, hqStar]; rfl, sum_inner_dartBoundary]
    simp only [Pi.sub_apply]
    have hdart_eq : ∑ d : G.Dart, ⟪q' d - qStar d,
          dartIncidence G (fun w ↦ s'.xHat w - xStar) d⟫ =
        (1 / c) * ∑ d : G.Dart, ⟪q' d - qStar d, q' d - q d⟫ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd := congr_fun hq_diff d; simp only [Pi.sub_apply, Pi.smul_apply] at hd
      rw [← show c⁻¹ • (q' d - q d) = dartIncidence G (fun w ↦ s'.xHat w - xStar) d by
        rw [hd, smul_smul, inv_mul_cancel₀ hc.ne', one_smul], real_inner_smul_right, one_div]
    rw [hdart_eq, show (1 / 2 : ℝ) * ((1 / c) * ∑ d : G.Dart, ⟪q' d - qStar d, q' d - q d⟫) =
        (1 / (4 * c)) * (2 * ∑ d : G.Dart, ⟪q' d - qStar d, q' d - q d⟫) by ring,
      sum_two_mul_inner_eq]
    simp_rw [show ∀ d : G.Dart, (q' d - qStar d) - (q' d - q d) = q d - qStar d from
      fun _ ↦ by abel]
  have hP_inner : c * ∑ v : V, ⟪graphSignlessLapOp G (s'.xHat - s.xHat) v, s'.xHat v - xStar⟫ =
      (c / 2) * (∑ v : V, ⟪graphSignlessLapOp G (fun w ↦ s'.xHat w - xStar) v,
          s'.xHat v - xStar⟫ -
        ∑ v : V, ⟪graphSignlessLapOp G (fun w ↦ s.xHat w - xStar) v, s.xHat v - xStar⟫ + ΔP) := by
    have hΔP_form : ΔP = (1 / 2 : ℝ) * ∑ d : G.Dart,
        ‖(s'.xHat - s.xHat) d.fst + (s'.xHat - s.xHat) d.snd‖ ^ 2 := by
      dsimp only [ΔP]
      simpa only [Pi.sub_apply] using sum_inner_graphSignlessLapOp G (s'.xHat - s.xHat)
    rw [sum_inner_graphSignlessLapOp_bilin, sum_inner_graphSignlessLapOp,
      sum_inner_graphSignlessLapOp, hΔP_form,
      show ∑ d : G.Dart, ⟪(s'.xHat - s.xHat) d.fst + (s'.xHat - s.xHat) d.snd,
          (s'.xHat d.fst - xStar) + (s'.xHat d.snd - xStar)⟫ =
        ∑ d : G.Dart, ⟪(s'.xHat d.fst - xStar) + (s'.xHat d.snd - xStar),
          (s'.xHat - s.xHat) d.fst + (s'.xHat - s.xHat) d.snd⟫ from
        Finset.sum_congr rfl fun d _ ↦ real_inner_comm _ _,
      show c * ((1 / 2 : ℝ) * ∑ d : G.Dart, ⟪(s'.xHat d.fst - xStar) + (s'.xHat d.snd - xStar),
          (s'.xHat - s.xHat) d.fst + (s'.xHat - s.xHat) d.snd⟫) =
        (c / 2) * ((1 / 2 : ℝ) * (2 * ∑ d : G.Dart, ⟪(s'.xHat d.fst - xStar) +
          (s'.xHat d.snd - xStar), (s'.xHat - s.xHat) d.fst + (s'.xHat - s.xHat) d.snd⟫)) by ring,
      sum_two_mul_inner_eq]
    simp_rw [show ∀ d : G.Dart, ((s'.xHat d.fst - xStar) + (s'.xHat d.snd - xStar)) -
        ((s'.xHat - s.xHat) d.fst + (s'.xHat - s.xHat) d.snd) =
        (s.xHat d.fst - xStar) + (s.xHat d.snd - xStar) from
      fun d ↦ by rw [Pi.sub_apply, Pi.sub_apply]; abel]
    ring
  have hmain_split : ccAdmmLyapunov G c xStar qStar s'.xHat q' -
      ccAdmmLyapunov G c xStar qStar s.xHat q + (1 / (2 * c)) * ΔQ + (c / 2) * ΔP ≤
      ∑ v : V, ⟪s'.nu v - nuStar v, e v⟫ +
        c * ∑ v : V, ⟪graphSignlessLapOp G (s'.xHat - s.xHat) v, e v⟫ +
        2 * c * ∑ v : V, ⟪graphDegOp G e v, s'.xHat v - xStar⟫ -
        2 * c * ∑ v : V, ⟪graphDegOp G e v, e v⟫ := by
    have hsplit : ∀ v : V,
        ⟪-(s'.nu v - nuStar v) - c • graphSignlessLapOp G (s'.xHat - s.xHat) v +
          (2 * c) • graphDegOp G e v, (s'.xHat v - xStar) - e v⟫ =
        -⟪s'.nu v - nuStar v, s'.xHat v - xStar⟫ -
          c * ⟪graphSignlessLapOp G (s'.xHat - s.xHat) v, s'.xHat v - xStar⟫ +
        (⟪s'.nu v - nuStar v, e v⟫ + c * ⟪graphSignlessLapOp G (s'.xHat - s.xHat) v, e v⟫ +
          2 * c * ⟪graphDegOp G e v, s'.xHat v - xStar⟫ - 2 * c * ⟪graphDegOp G e v, e v⟫) :=
      fun v ↦ by
        simp only [inner_sub_right, inner_add_left, inner_sub_left, inner_neg_left,
          real_inner_smul_left]; ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at hmono_sum
    rw [hnu_inner, hP_inner] at hmono_sum; simp only [mul_add, mul_sub] at hmono_sum
    rw [ccAdmmLyapunov_def, ccAdmmLyapunov_def, show (1 / (2 * c)) * ΔQ =
      (1 / (4 * c)) * ∑ d : G.Dart, ‖q' d - q d‖ ^ 2 by dsimp only [ΔQ]; ring]
    linarith
  let De : ℝ := ∑ d : G.Dart, ‖e d.fst - e d.snd‖ ^ 2
  let Se : ℝ := ∑ d : G.Dart, ‖e d.fst + e d.snd‖ ^ 2
  have hterm4_eq : 2 * c * ∑ v : V, ⟪graphDegOp G e v, e v⟫ = (c / 2) * De + (c / 2) * Se := by
    have hline : ∀ v : V, 2 * ⟪graphDegOp G e v, e v⟫ =
        ⟪graphLapOp G e v, e v⟫ + ⟪graphSignlessLapOp G e v, e v⟫ := fun v ↦ by
      have hv := congr_arg (fun z ↦ ⟪z, e v⟫) (congr_fun (two_smul_graphDegOp_eq G e) v)
      rwa [Pi.smul_apply, Pi.add_apply, real_inner_smul_left, inner_add_left] at hv
    calc 2 * c * ∑ v : V, ⟪graphDegOp G e v, e v⟫ =
          c * ∑ v : V, 2 * ⟪graphDegOp G e v, e v⟫ := by
          rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext v; ring
      _ = (c / 2) * De + (c / 2) * Se := by
          simp_rw [hline, Finset.sum_add_distrib, sum_inner_graphLapOp,
            sum_inner_graphSignlessLapOp]
          ring
  have hQ_half : (1 / (2 * c)) * ΔQ = (1 / (4 * c)) * ΔQ + (1 / (4 * c)) * ΔQ := by ring
  have hP_half : (c / 2) * ΔP = (c / 4) * ΔP + (c / 4) * ΔP := by ring
  by_cases hδ0 : δ = 0
  · have he0 : e = 0 := by
      ext v; change (ccAdmmStep G f c δ s).xHat v - (ccAdmmStep G f c δ s).x v = 0
      rw [hδ0]; exact norm_le_zero_iff.mp (ccAdmmStep_censor_error_norm_le G le_rfl s v)
    have hzero : ∑ v : V, ⟪s'.nu v - nuStar v, e v⟫ = 0 ∧
        ∑ v : V, ⟪graphSignlessLapOp G (s'.xHat - s.xHat) v, e v⟫ = 0 ∧
        ∑ v : V, ⟪graphDegOp G e v, s'.xHat v - xStar⟫ = 0 ∧
        2 * c * ∑ v : V, ⟪graphDegOp G e v, e v⟫ = 0 := by simp [he0, graphDegOp_apply]
    rw [hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2] at hmain_split; rw [hδ0, sub_zero, one_mul]
    have hΔQ_nn : 0 ≤ (1 / (4 * c)) * ΔQ := mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hΔP_nn : 0 ≤ (c / 4) * ΔP := by
      have h := sum_inner_graphSignlessLapOp G (s'.xHat - s.xHat)
      simp only [Pi.sub_apply] at h; dsimp only [ΔP]; rw [h]; positivity
    linarith [hmain_split, hQ_half, hP_half]
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  have he_bd : ∀ v : V, ‖e v‖ ≤ δ := ccAdmmStep_censor_error_norm_le G hδ s
  have hDe_le : De ≤ 4 * N * δ ^ 2 := by
    simpa [N] using (Finset.sum_le_sum (s := Finset.univ) fun (d : G.Dart) _ ↦
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (e d.fst) (e d.snd)).trans
        ((add_le_add (he_bd d.fst) (he_bd d.snd)).trans_eq (two_mul δ).symm)) 2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hSe_le : Se ≤ 4 * N * δ ^ 2 := by
    simpa [N] using (Finset.sum_le_sum (s := Finset.univ) fun (d : G.Dart) _ ↦
      pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (e d.fst) (e d.snd)).trans
        ((add_le_add (he_bd d.fst) (he_bd d.snd)).trans_eq (two_mul δ).symm)) 2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hterm1 : ∑ v : V, ⟪s'.nu v - nuStar v, e v⟫ ≤
      (δ / (4 * c)) * (∑ d : G.Dart, ‖q' d - qStar d‖ ^ 2) + (c / (4 * δ)) * De := by
    rw [show ∑ v : V, ⟪s'.nu v - nuStar v, e v⟫ = ∑ v : V, ⟪dartBoundary G (q' - qStar) v, e v⟫
      from by rw [dartBoundary_sub, hq'_bound, hqStar]; rfl, sum_inner_dartBoundary]
    have hcs := cauchy_schwarz_dart_am_gm (q' - qStar) (dartIncidence G e) (div_pos hδ_pos hc)
    simp only [Pi.sub_apply, dartIncidence_apply] at hcs ⊢
    linarith [mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * (((δ / c) / 2) * ∑ d : G.Dart, ‖q' d - qStar d‖ ^ 2 +
        (1 / (2 * (δ / c))) * De) = (δ / (4 * c)) * ∑ d : G.Dart, ‖q' d - qStar d‖ ^ 2 +
        (c / (4 * δ)) * De by field_simp [hc.ne', hδ_pos.ne']; ring]
  have hterm2 : c * ∑ v : V, ⟪graphSignlessLapOp G (s'.xHat - s.xHat) v, e v⟫ ≤
      (c / 4) * ΔP + (c / 2) * Se := by
    rw [sum_inner_graphSignlessLapOp_bilin]; simp only [Pi.sub_apply]
    have hcs := cauchy_schwarz_dart_am_gm
      (fun d : G.Dart ↦ s'.xHat d.fst - s.xHat d.fst + (s'.xHat d.snd - s.xHat d.snd))
      (fun d : G.Dart ↦ e d.fst + e d.snd) (by norm_num : (0 : ℝ) < 1 / 2)
    have hΔP_eq := sum_inner_graphSignlessLapOp G (s'.xHat - s.xHat)
    simp only [Pi.sub_apply] at hΔP_eq
    linarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ c / 2),
      show (c / 2) * (((1 / 2 : ℝ) / 2) * ∑ d : G.Dart,
        ‖s'.xHat d.fst - s.xHat d.fst + (s'.xHat d.snd - s.xHat d.snd)‖ ^ 2 +
        (1 / (2 * (1 / 2 : ℝ))) * Se) = (c / 4) * ΔP + (c / 2) * Se by
        dsimp only [ΔP]; rw [hΔP_eq]; ring]
  have hterm3 : 2 * c * ∑ v : V, ⟪graphDegOp G e v, s'.xHat v - xStar⟫ ≤
      (c * δ / 2) * ∑ v : V,
          ⟪graphSignlessLapOp G (fun w ↦ s'.xHat w - xStar) v, s'.xHat v - xStar⟫ +
        (c / (4 * δ)) * Se + (1 / (4 * c)) * ΔQ + (c / 2) * De := by
    have hline : ∀ v : V, ⟪graphDegOp G e v, s'.xHat v - xStar⟫ =
        (1 / 2 : ℝ) * (⟪graphLapOp G e v, s'.xHat v - xStar⟫ +
          ⟪graphSignlessLapOp G e v, s'.xHat v - xStar⟫) := fun v ↦ by
      have hv := congr_arg (fun z ↦ ⟪z, s'.xHat v - xStar⟫)
        (congr_fun (two_smul_graphDegOp_eq G e) v)
      simp only [Pi.smul_apply, Pi.add_apply, real_inner_smul_left, inner_add_left] at hv
      linarith
    have hsplit : 2 * c * ∑ v : V, ⟪graphDegOp G e v, s'.xHat v - xStar⟫ =
        c * ∑ v : V, ⟪graphSignlessLapOp G e v, s'.xHat v - xStar⟫ +
          c * ∑ v : V, ⟪graphLapOp G e v, s'.xHat v - xStar⟫ := by
      simp_rw [hline, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    have h3a : c * ∑ v : V, ⟪graphSignlessLapOp G e v, s'.xHat v - xStar⟫ ≤
        (c * δ / 2) * ∑ v : V,
          ⟪graphSignlessLapOp G (fun w ↦ s'.xHat w - xStar) v, s'.xHat v - xStar⟫ +
          (c / (4 * δ)) * Se := by
      rw [sum_inner_graphSignlessLapOp_bilin, sum_inner_graphSignlessLapOp]
      have hcs := cauchy_schwarz_dart_am_gm (fun d : G.Dart ↦ e d.fst + e d.snd)
        (fun d : G.Dart ↦ (s'.xHat d.fst - xStar) + (s'.xHat d.snd - xStar))
        (div_pos one_pos hδ_pos)
      linarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ c / 2),
        show (c / 2) * (((1 / δ) / 2) * Se + (1 / (2 * (1 / δ))) * ∑ d : G.Dart,
          ‖(s'.xHat d.fst - xStar) + (s'.xHat d.snd - xStar)‖ ^ 2) =
          (c * δ / 2) * ((1 / 2 : ℝ) * ∑ d : G.Dart,
            ‖(s'.xHat d.fst - xStar) + (s'.xHat d.snd - xStar)‖ ^ 2) + (c / (4 * δ)) * Se by
          field_simp [hδ_pos.ne']; ring]
    have h3b : c * ∑ v : V, ⟪graphLapOp G e v, s'.xHat v - xStar⟫ ≤
        (1 / (4 * c)) * ΔQ + (c / 2) * De := by
      rw [sum_inner_graphLapOp_bilin]
      have hsum_eq : ∑ d : G.Dart, ⟪e d.fst - e d.snd,
          (s'.xHat d.fst - xStar) - (s'.xHat d.snd - xStar)⟫ =
          (1 / c) * ∑ d : G.Dart, ⟪e d.fst - e d.snd, q' d - q d⟫ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hd := congr_fun hq_diff d; simp only [Pi.sub_apply, Pi.smul_apply,
          dartIncidence_apply] at hd
        rw [show (s'.xHat d.fst - xStar) - (s'.xHat d.snd - xStar) = (1 / c) • (q' d - q d) by
          rw [hd, smul_smul, one_div_mul_cancel hc.ne', one_smul], real_inner_smul_right]
      rw [hsum_eq]
      have hcs := cauchy_schwarz_dart_am_gm (fun d : G.Dart ↦ e d.fst - e d.snd)
        (q' - q) (mul_pos two_pos hc)
      simp only [Pi.sub_apply] at hcs
      have hle := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show c * ((1 / 2 : ℝ) * ((1 / c) * ∑ d : G.Dart, ⟪e d.fst - e d.snd, q' d - q d⟫)) =
          (1 / 2 : ℝ) * ∑ d : G.Dart, ⟪e d.fst - e d.snd, q' d - q d⟫ by field_simp [hc.ne'],
        show (1 / (4 * c)) * ΔQ = (1 / (8 * c)) * ∑ d : G.Dart, ‖q' d - q d‖ ^ 2 by
          dsimp only [ΔQ]; ring]
      linarith [show (1 / 2 : ℝ) * (((2 * c) / 2) * De +
        (1 / (2 * (2 * c))) * ∑ d : G.Dart, ‖q' d - q d‖ ^ 2) =
        (1 / (8 * c)) * ∑ d : G.Dart, ‖q' d - q d‖ ^ 2 + (c / 2) * De by ring]
    linarith
  have hm := mul_le_mul_of_nonneg_left (show De + Se ≤ 8 * N * δ ^ 2 by linarith)
    (by positivity : 0 ≤ c / (4 * δ))
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hDeSe : (c / (4 * δ)) * De + (c / (4 * δ)) * Se ≤ (2 * c * N) * δ + (2 * c * N) * δ ^ 2 := by
    linarith [hm.trans_eq (show (c / (4 * δ)) * (8 * N * δ ^ 2) = (2 * c * N) * δ by
      field_simp [hδ_pos.ne']; ring), show 0 ≤ (2 * c * N) * δ ^ 2 by positivity]
  have hLyap_δ : (δ / (4 * c)) * (∑ d : G.Dart, ‖q' d - qStar d‖ ^ 2) +
      (c * δ / 2) * ∑ v : V, ⟪graphSignlessLapOp G (fun w ↦ s'.xHat w - xStar) v,
        s'.xHat v - xStar⟫ = δ * ccAdmmLyapunov G c xStar qStar s'.xHat q' := by
    rw [ccAdmmLyapunov_def]; ring
  rw [sub_mul, one_mul]; linarith

/-- Quasi-Fejér setup for CC-ADMM along a summable nonnegative censoring schedule `δ`:
the Lyapunov energy converges and the quadratic step increments are summable. -/
theorem ccAdmm_quasiFejer_setup [DecidableEq V] [CompleteSpace E] {f : V → E → EReal}
    (hf_prop : ∀ v, TauCeti.IsProper (f v))
    (hf_conv : ∀ v, Convex ℝ {p : E × ℝ | f v p.1 ≤ p.2})
    (hf_lsc : ∀ v, LowerSemicontinuous (f v))
    {c : ℝ} (hc : 0 < c) (hdeg : ∀ v : V, 0 < G.degree v)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (s₀ : CcAdmmIterate V E) (q : ℕ → G.Dart → E)
    (hq_bd : ∀ k, dartBoundary G (q k) = (ccAdmmIter G f c δ s₀ k).nu)
    (hq_step : ∀ k, q (k + 1) =
      q k + c • dartIncidence G (ccAdmmIter G f c δ s₀ (k + 1)).xHat)
    {xStar : E} {nuStar : V → E} {qStar : G.Dart → E}
    (hqStar : dartBoundary G qStar = nuStar)
    (hsub_star : ∀ v : V, -nuStar v ∈ TauCeti.subdifferential (innerₗ E) (f v) xStar) :
    (∃ L : ℝ, Tendsto (fun k ↦
      ccAdmmLyapunov G c xStar qStar (ccAdmmIter G f c δ s₀ k).xHat (q k)) atTop (𝓝 L)) ∧
      Summable (fun k ↦ match k with
        | 0 => 0
        | k + 1 => (1 / (4 * c)) * ((1 / 2 : ℝ) * ∑ d : G.Dart, ‖q (k + 1) d - q k d‖ ^ 2) +
            (c / 4) * ∑ v : V, ⟪graphSignlessLapOp G
              ((ccAdmmIter G f c δ s₀ (k + 1)).xHat - (ccAdmmIter G f c δ s₀ k).xHat) v,
              (ccAdmmIter G f c δ s₀ (k + 1)).xHat v -
                (ccAdmmIter G f c δ s₀ k).xHat v⟫) := by
  let N : ℝ := Fintype.card G.Dart
  have hδsq_sum : Summable (fun k ↦ δ k ^ 2) := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hδ_sum.tendsto_atTop_zero.eventually_le_const one_pos)
    refine (summable_nat_add_iff K).mp
      ((hδ_sum.comp_injective (add_left_injective K)).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) fun m ↦ ?_)
    dsimp only [Function.comp_def]; nlinarith [hδ (m + K), hK (m + K) (Nat.le_add_left K m)]
  refine quasiFejer_of_one_sub_le (fun k ↦ ccAdmmLyapunov_nonneg G hc.le xStar qStar _ _)
    (fun k ↦ match k with
      | 0 => le_rfl
      | k + 1 => by
        have h := sum_inner_graphSignlessLapOp G
          ((ccAdmmIter G f c δ s₀ (k + 1)).xHat - (ccAdmmIter G f c δ s₀ k).xHat)
        simp only [Pi.sub_apply] at h
        refine add_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) ?_
        rw [h]; positivity)
    hδ (fun k ↦ add_nonneg (mul_nonneg (by positivity) (hδ k))
      (mul_nonneg (by positivity) (sq_nonneg _)))
    hδ_sum ((hδ_sum.const_smul (2 * c * N)).add (hδsq_sum.const_smul (2 * c * N))) fun k ↦ ?_
  have hstep := ccAdmm_one_step_ineq G hf_prop hf_conv hf_lsc hc hdeg hqStar hsub_star (hδ k)
    (ccAdmmIter G f c δ s₀ k) (q k) (hq_bd k)
  simpa only [ccAdmmIter_succ, hq_step k, add_assoc] using hstep

/-- **Global convergence of Communication-Censored Consensus ADMM**:
On a finite connected graph `G` with `2 ≤ Fintype.card V`, finite-dimensional Hilbert space `E`,
proper lower semicontinuous convex objectives `f v : E → EReal`, stepsize `0 < c`, nonnegative
summable censoring schedule `Summable δ`, balanced initial dual `∑ v, s₀.nu v = 0`, and any
consensus KKT saddle point `(xStar, nuStar)`, every trajectory converges to a consensus KKT
optimal limit `(xLim, nuLim)` (`s_k.x v → xLim`, `s_k.xHat v → xLim`, `s_k.nu → nuLim`). -/
theorem tendsto_ccAdmmIter [FiniteDimensional ℝ E] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {f : V → E → EReal}
    (hf_prop : ∀ v, TauCeti.IsProper (f v))
    (hf_conv : ∀ v, Convex ℝ {p : E × ℝ | f v p.1 ≤ p.2})
    (hf_lsc : ∀ v, LowerSemicontinuous (f v))
    {c : ℝ} (hc : 0 < c) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    {s₀ : CcAdmmIterate V E} (hnu₀ : ∑ v : V, s₀.nu v = 0)
    {xStar : E} {nuStar : V → E} (hkkt : IsConsensusKKT f xStar nuStar) :
    ∃ (xLim : E) (nuLim : V → E), IsConsensusKKT f xLim nuLim ∧
      (∀ v : V, Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).x v) atTop (𝓝 xLim)) ∧
      (∀ v : V, Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).xHat v) atTop (𝓝 xLim)) ∧
      Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).nu) atTop (𝓝 nuLim) := by
  classical
  have hadj_ex : ∀ v : V, ∃ u : V, G.Adj v u := fun v ↦ by
    obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card hcard v
    obtain ⟨w⟩ := hconn v u
    rcases w with _ | ⟨h, _⟩
    · exact absurd rfl hu
    · exact ⟨_, h⟩
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by
    obtain ⟨b, hb⟩ := hadj_ex v
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset v b).mpr hb⟩
  have hkkt_p := (isConsensusKKT_iff f xStar nuStar).mp hkkt
  obtain ⟨qStar, _, hqStar⟩ := exists_dartBoundary_eq_of_sum_eq_zero G hconn hkkt_p.1
  obtain ⟨q₀, _, hq₀⟩ := exists_dartBoundary_eq_of_sum_eq_zero G hconn hnu₀
  let s : ℕ → CcAdmmIterate V E := ccAdmmIter G f c δ s₀
  let q : ℕ → G.Dart → E := Nat.rec q₀ fun k qk ↦
    qk + c • dartIncidence G (s (k + 1)).xHat
  have hq_step : ∀ k, q (k + 1) = q k + c • dartIncidence G (s (k + 1)).xHat := fun _ ↦ rfl
  have hq_bd : ∀ k, dartBoundary G (q k) = (s k).nu := fun k ↦ by
    induction k with
    | zero => rw [show s 0 = s₀ from ccAdmmIter_zero G f c δ s₀]; exact hq₀
    | succ k ih =>
      rw [hq_step k, dartBoundary_add, dartBoundary_smul, ih, dartBoundary_dartIncidence,
        show s (k + 1) = ccAdmmStep G f c (δ k) (s k) from ccAdmmIter_succ G f c δ s₀ k,
        ccAdmmStep_nu]
  let aseq : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | k + 1 => (1 / (4 * c)) * ((1 / 2 : ℝ) * ∑ d : G.Dart, ‖q (k + 1) d - q k d‖ ^ 2) +
        (c / 4) * ∑ v : V, ⟪graphSignlessLapOp G ((s (k + 1)).xHat - (s k).xHat) v,
          (s (k + 1)).xHat v - (s k).xHat v⟫
  obtain ⟨⟨L, hVL⟩, haseq_sum⟩ := ccAdmm_quasiFejer_setup G hf_prop hf_conv hf_lsc hc hdeg hδ
    hδ_sum s₀ q hq_bd hq_step hqStar hkkt_p.2
  have ha_tend := haseq_sum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hΔQ_tend : Tendsto (fun k ↦ (1 / 2 : ℝ) * ∑ d : G.Dart, ‖q (k + 1) d - q k d‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa only [smul_eq_mul, mul_zero] using ha_tend.const_mul (4 * c))
    have hP := sum_inner_graphSignlessLapOp G ((s (k + 1)).xHat - (s k).xHat)
    simp only [Pi.sub_apply] at hP
    have hle : (1 / (4 * c)) * ((1 / 2 : ℝ) * ∑ d : G.Dart, ‖q (k + 1) d - q k d‖ ^ 2) ≤
        aseq (k + 1) := by dsimp only [aseq]; rw [hP]; exact le_add_of_nonneg_right (by positivity)
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * c)
    dsimp only [aseq] at hm
    rwa [← mul_assoc, show (4 * c) * (1 / (4 * c)) = 1 by field_simp [hc.ne'], one_mul] at hm
  have hΔP_tend : Tendsto (fun k ↦ (1 / 2 : ℝ) * ∑ d : G.Dart,
      ‖((s (k + 1)).xHat d.fst - (s k).xHat d.fst) +
        ((s (k + 1)).xHat d.snd - (s k).xHat d.snd)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa only [smul_eq_mul, mul_zero] using ha_tend.const_mul (4 / c))
    have hP := sum_inner_graphSignlessLapOp G ((s (k + 1)).xHat - (s k).xHat)
    simp only [Pi.sub_apply] at hP
    have hle : (c / 4) * ((1 / 2 : ℝ) * ∑ d : G.Dart, ‖((s (k + 1)).xHat d.fst -
        (s k).xHat d.fst) + ((s (k + 1)).xHat d.snd - (s k).xHat d.snd)‖ ^ 2) ≤
        aseq (k + 1) := by dsimp only [aseq]; rw [hP]; exact le_add_of_nonneg_left (by positivity)
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 / c)
    rwa [← mul_assoc, show (4 / c) * (c / 4) = 1 by field_simp [hc.ne'], one_mul] at hm
  have hdart_diff_tend : ∀ d : G.Dart,
      Tendsto (fun k ↦ (s k).xHat d.fst - (s k).xHat d.snd) atTop (𝓝 0) := fun d ↦ by
    refine (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_of_norm_sq_le (C := 2 / c ^ 2)
      (fun k ↦ ?_) hΔQ_tend)
    have hsum := Finset.single_le_sum (s := Finset.univ)
      (f := fun d' : G.Dart ↦ ‖q (k + 1) d' - q k d'‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)
    rw [hq_step k, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, dartIncidence_apply,
      norm_smul, Real.norm_of_nonneg hc.le, mul_pow] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (c ^ 2)⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc.ne'), one_mul,
      show (c ^ 2)⁻¹ * ∑ d' : G.Dart, ‖q (k + 1) d' - q k d'‖ ^ 2 =
        (2 / c ^ 2) * ((1 / 2 : ℝ) * ∑ d' : G.Dart, ‖q (k + 1) d' - q k d'‖ ^ 2) by ring] at hm
  have hdart_add_step_tend : ∀ d : G.Dart,
      Tendsto (fun k ↦ ((s (k + 1)).xHat d.fst - (s k).xHat d.fst) +
        ((s (k + 1)).xHat d.snd - (s k).xHat d.snd)) atTop (𝓝 0) := fun d ↦ by
    refine tendsto_zero_of_norm_sq_le (C := 2) (fun k ↦ ?_) hΔP_tend
    linarith [Finset.single_le_sum (s := Finset.univ)
      (f := fun d' : G.Dart ↦ ‖((s (k + 1)).xHat d'.fst - (s k).xHat d'.fst) +
        ((s (k + 1)).xHat d'.snd - (s k).xHat d'.snd)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)]
  have hxHat_step_tend : ∀ v : V,
      Tendsto (fun k ↦ (s (k + 1)).xHat v - (s k).xHat v) atTop (𝓝 0) := fun v ↦ by
    obtain ⟨u, huv⟩ := hadj_ex v
    let d : G.Dart := ⟨(v, u), huv⟩
    have hsub : Tendsto (fun k ↦ ((s (k + 1)).xHat v - (s k).xHat v) -
        ((s (k + 1)).xHat u - (s k).xHat u)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_zero] using
        (((hdart_diff_tend d).comp (tendsto_add_atTop_nat 1)).sub
          (hdart_diff_tend d)).congr fun k ↦ by
          change ((s (k + 1)).xHat v - (s (k + 1)).xHat u) - ((s k).xHat v - (s k).xHat u) = _
          abel
    have h2 : Tendsto (fun k ↦ (2 : ℝ) • ((s (k + 1)).xHat v - (s k).xHat v)) atTop (𝓝 0) := by
      simpa only [add_zero] using (hsub.add (hdart_add_step_tend d)).congr fun k ↦ by
        rw [two_smul]; dsimp only [d]; abel
    have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    simpa only [smul_smul, hhalf, one_smul, smul_zero] using h2.const_smul (1 / 2 : ℝ)
  have hxHat_sub_x_tend : ∀ v : V,
      Tendsto (fun k ↦ (s (k + 1)).xHat v - (s (k + 1)).x v) atTop (𝓝 0) := fun v ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [show s (k + 1) = ccAdmmStep G f c (δ k) (s k) from ccAdmmIter_succ G f c δ s₀ k]
      exact ccAdmmStep_censor_error_norm_le G (hδ k) (s k) v) hδ_sum.tendsto_atTop_zero)
  obtain ⟨M, hM⟩ := hVL.bddAbove_range
  have hq_bdd : ∃ Bq : ℝ, ∀ k (d : G.Dart), ‖q k d‖ ≤ Bq := by
    refine ⟨Real.sqrt (4 * c * max M 0) + ∑ d : G.Dart, ‖qStar d‖, fun k d ↦ ?_⟩
    have hnorm_sub := Real.sqrt_le_sqrt ((norm_sq_sub_le_ccAdmmLyapunov G hc xStar qStar
      (s k).xHat (q k) d).trans (mul_le_mul_of_nonneg_left
        ((hM ⟨k, rfl⟩).trans (le_max_left M 0)) (by positivity)))
    rw [Real.sqrt_sq (norm_nonneg _)] at hnorm_sub
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hnorm_sub
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ d)))
  have hxHat_bdd : ∃ Bx : ℝ, ∀ k (v : V), ‖(s k).xHat v‖ ≤ Bx := by
    obtain ⟨Bq', hBq'⟩ := hΔQ_tend.bddAbove_range
    let Bdiff : ℝ := (∑ d : G.Dart, ‖(s 0).xHat d.fst - (s 0).xHat d.snd‖) +
      Real.sqrt (2 * max Bq' 0) / c
    let Bsum : ℝ := Real.sqrt ((4 / c) * max M 0)
    refine ⟨(Bsum + Bdiff) / 2 + ‖xStar‖, fun k v ↦ ?_⟩
    have hdiff_k : ∀ d : G.Dart, ‖(s k).xHat d.fst - (s k).xHat d.snd‖ ≤ Bdiff := fun d ↦ by
      cases k with
      | zero =>
        exact (Finset.single_le_sum (s := Finset.univ)
          (f := fun d' : G.Dart ↦ ‖(s 0).xHat d'.fst - (s 0).xHat d'.snd‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ d)).trans
          (le_add_of_nonneg_right (by positivity))
      | succ k =>
        have h1 := Finset.single_le_sum (s := Finset.univ)
          (f := fun d' : G.Dart ↦ ‖q (k + 1) d' - q k d'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)
        have hle := mul_le_mul_of_nonneg_left
          ((hBq' ⟨k, rfl⟩).trans (le_max_left Bq' 0)) zero_le_two
        rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at hle
        have h2 := h1.trans hle
        rw [hq_step k, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, dartIncidence_apply,
          norm_smul, Real.norm_of_nonneg hc.le, mul_pow] at h2
        have hsub : ‖(s (k + 1)).xHat d.fst - (s (k + 1)).xHat d.snd‖ ≤
            Real.sqrt (2 * max Bq' 0) / c := by
          rw [le_div_iff₀ hc, mul_comm, ← Real.sqrt_sq (mul_nonneg hc.le (norm_nonneg _))]
          exact Real.sqrt_le_sqrt (by simpa [mul_pow] using h2)
        exact hsub.trans (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.univ)
          fun (d' : G.Dart) _ ↦ norm_nonneg _))
    obtain ⟨u, huv⟩ := hadj_ex v
    let d : G.Dart := ⟨(v, u), huv⟩
    have hsum_d : ‖((s k).xHat v - xStar) + ((s k).xHat u - xStar)‖ ≤ Bsum := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt ((norm_sq_add_le_ccAdmmLyapunov G hc xStar qStar
        (s k).xHat (q k) d).trans (mul_le_mul_of_nonneg_left
          ((hM ⟨k, rfl⟩).trans (le_max_left M 0)) (by positivity)))
    have htri : ‖(2 : ℝ) • ((s k).xHat v - xStar)‖ ≤
        ‖((s k).xHat v - xStar) + ((s k).xHat u - xStar)‖ + ‖(s k).xHat v - (s k).xHat u‖ := by
      rw [show (2 : ℝ) • ((s k).xHat v - xStar) = (((s k).xHat v - xStar) +
        ((s k).xHat u - xStar)) + ((s k).xHat v - (s k).xHat u) by rw [two_smul]; abel]
      exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    exact (norm_le_norm_sub_add ((s k).xHat v) xStar).trans
      (add_le_add (by linarith [hdiff_k d]) le_rfl)
  obtain ⟨v₀⟩ := hconn.nonempty; obtain ⟨Bq, hBq⟩ := hq_bdd; obtain ⟨Bx, hBx⟩ := hxHat_bdd
  let B : ℝ := max Bx Bq
  have hB_nn : 0 ≤ B := (norm_nonneg ((s 0).xHat v₀)).trans ((hBx 0 v₀).trans (le_max_left _ _))
  let zseq : ℕ → (V → E) × (G.Dart → E) := fun k ↦ ((s (k + 1)).xHat, q (k + 1))
  have hz_mem : ∀ k, zseq k ∈ Metric.closedBall (0 : (V → E) × (G.Dart → E)) B := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le
      ((pi_norm_le_iff_of_nonneg hB_nn).mpr fun v ↦ (hBx (k + 1) v).trans (le_max_left _ _))
      ((pi_norm_le_iff_of_nonneg hB_nn).mpr fun d ↦ (hBq (k + 1) d).trans (le_max_right _ _))
  obtain ⟨⟨xHatLim, qLim⟩, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : (V → E) × (G.Dart → E)) B).tendsto_subseq hz_mem
  have hxHatLim_tend : Tendsto (fun j ↦ (s (φ j + 1)).xHat) atTop (𝓝 xHatLim) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hqLim_tend : Tendsto (fun j ↦ q (φ j + 1)) atTop (𝓝 qLim) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have hφ1 : Tendsto (fun j ↦ φ j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
  have hconst_xHatLim : ∀ u v : V, xHatLim u = xHatLim v := by
    rw [← graphLapOp_eq_zero_iff_const G hconn]
    ext v; simp only [graphLapOp_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    let d : G.Dart := ⟨(v, u), (G.mem_neighborFinset v u).mp hu⟩
    exact tendsto_nhds_unique (((continuous_apply d.fst).tendsto _ |>.comp hxHatLim_tend).sub
      ((continuous_apply d.snd).tendsto _ |>.comp hxHatLim_tend)) ((hdart_diff_tend d).comp hφ1)
  let xLim : E := xHatLim v₀
  have hxHatLim_eq : xHatLim = fun _ ↦ xLim := funext fun v ↦ hconst_xHatLim v v₀
  let nuLim : V → E := dartBoundary G qLim
  have hcont_bd : Continuous (dartBoundary G : (G.Dart → E) → V → E) :=
    continuous_pi fun v ↦ continuous_const.smul <| continuous_finsetSum _ fun d _ ↦ by
      split_ifs
      · exact (continuous_apply d).sub (continuous_apply d.symm)
      · exact continuous_const
  have hnuLim_tend : Tendsto (fun j ↦ (s (φ j + 1)).nu) atTop (𝓝 nuLim) :=
    ((hcont_bd.tendsto _).comp hqLim_tend).congr fun j ↦ hq_bd (φ j + 1)
  have hnuLim_sum : ∑ v : V, nuLim v = 0 := by
    have hsum_tend : Tendsto (fun j ↦ ∑ v : V, (s (φ j + 1)).nu v)
        atTop (𝓝 (∑ v : V, nuLim v)) :=
      tendsto_finsetSum _ fun v _ ↦ (continuous_apply v).tendsto _ |>.comp hnuLim_tend
    rw [show (fun j ↦ ∑ v : V, (s (φ j + 1)).nu v) = fun _ ↦ (0 : E) from
      funext fun j ↦ ccAdmmIter_nu_sum_eq_zero G f c δ hnu₀ (φ j + 1)] at hsum_tend
    exact tendsto_nhds_unique hsum_tend (tendsto_const_nhds (x := (0 : E)))
  have hkkt_lim : IsConsensusKKT f xLim nuLim := by
    rw [isConsensusKKT_iff]; refine ⟨hnuLim_sum, fun v ↦ ?_⟩
    have hx_sub : Tendsto (fun j ↦ (s (φ j + 1)).x v) atTop (𝓝 xLim) := by
      have hxHat_v : Tendsto (fun j ↦ (s (φ j + 1)).xHat v) atTop (𝓝 xLim) := by
        simpa only [Function.comp_def, hxHatLim_eq] using
          (continuous_apply v).tendsto _ |>.comp hxHatLim_tend
      simpa only [sub_zero] using
        (hxHat_v.sub ((hxHat_sub_x_tend v).comp hφ_mono.tendsto_atTop)).congr fun j ↦ by
          dsimp only [Function.comp_def]; rw [sub_sub_cancel]
    have hg_sub : Tendsto (fun j ↦ -(s (φ j + 1)).nu v -
        c • graphSignlessLapOp G ((s (φ j + 1)).xHat - (s (φ j)).xHat) v +
        (2 * c) • graphDegOp G ((s (φ j + 1)).xHat - (s (φ j + 1)).x) v)
        atTop (𝓝 (-nuLim v)) := by
      have hnu_v : Tendsto (fun j ↦ -(s (φ j + 1)).nu v) atTop (𝓝 (-nuLim v)) :=
        ((continuous_apply v).tendsto _ |>.comp hnuLim_tend).neg
      have hsum0 : Tendsto (fun k ↦ ∑ u ∈ G.neighborFinset v,
          (((s (k + 1)).xHat v - (s k).xHat v) + ((s (k + 1)).xHat u - (s k).xHat u)))
          atTop (𝓝 (∑ _u ∈ G.neighborFinset v, (0 : E))) :=
        tendsto_finsetSum (G.neighborFinset v) fun u _ ↦
          by simpa only [add_zero] using (hxHat_step_tend v).add (hxHat_step_tend u)
      rw [Finset.sum_const, smul_zero] at hsum0
      have hLplus : Tendsto (fun j ↦ c • graphSignlessLapOp G
          ((s (φ j + 1)).xHat - (s (φ j)).xHat) v) atTop (𝓝 0) := by
        simpa only [Function.comp_def, graphSignlessLapOp_apply, Pi.sub_apply, smul_zero] using
          (hsum0.comp hφ_mono.tendsto_atTop).const_smul c
      have hDeg : Tendsto (fun j ↦ (2 * c) • graphDegOp G
          ((s (φ j + 1)).xHat - (s (φ j + 1)).x) v) atTop (𝓝 0) := by
        simpa only [Function.comp_def, smul_zero, graphDegOp_apply, Pi.sub_apply, smul_smul]
          using ((hxHat_sub_x_tend v).comp hφ_mono.tendsto_atTop).const_smul
            ((2 * c) * (G.degree v : ℝ))
      simpa only [sub_zero, add_zero] using (hnu_v.sub hLplus).add hDeg
    exact mem_subdifferential_of_tendsto (hf_prop v) (hf_lsc v) hx_sub hg_sub fun j ↦ by
      rw [show s (φ j + 1) = ccAdmmStep G f c (δ (φ j)) (s (φ j)) from
        ccAdmmIter_succ G f c δ s₀ (φ j)]
      exact ccAdmmStep_subdifferential G hf_prop hf_conv hf_lsc hc hdeg (δ (φ j)) (s (φ j)) v
  obtain ⟨L', hVlim_tend⟩ := (ccAdmm_quasiFejer_setup G hf_prop hf_conv hf_lsc hc hdeg hδ
    hδ_sum s₀ q hq_bd hq_step rfl ((isConsensusKKT_iff f xLim nuLim).mp hkkt_lim).2).1
  have hVlim_sub_zero : Tendsto (fun j ↦ ccAdmmLyapunov G c xLim qLim
      (s (φ j + 1)).xHat (q (φ j + 1))) atTop (𝓝 0) := by
    have hcont : Continuous (fun p : (V → E) × (G.Dart → E) ↦
        ccAdmmLyapunov G c xLim qLim p.1 p.2) := by
      simp_rw [ccAdmmLyapunov_def, sum_inner_graphSignlessLapOp]
      refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun d _ ↦
          (((continuous_apply d).comp continuous_snd).sub continuous_const).norm.pow 2))
        (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun d _ ↦
          ((((continuous_apply d.fst).comp continuous_fst).sub continuous_const).add
            (((continuous_apply d.snd).comp continuous_fst).sub continuous_const)).norm.pow 2)))
    rw [← show ccAdmmLyapunov G c xLim qLim xHatLim qLim = 0 from by
      rw [ccAdmmLyapunov_def, sum_inner_graphSignlessLapOp, hxHatLim_eq]; simp [sub_self]]
    exact (hcont.tendsto _).comp hφ_tend
  rw [tendsto_nhds_unique (hVlim_tend.comp hφ1) hVlim_sub_zero] at hVlim_tend
  have hq_full : Tendsto q atTop (𝓝 qLim) := tendsto_pi_nhds.mpr fun d ↦
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_of_norm_sq_le (C := 4 * c)
      (fun k ↦ norm_sq_sub_le_ccAdmmLyapunov G hc xLim qLim (s k).xHat (q k) d) hVlim_tend)
  have hxHat_full : ∀ v : V, Tendsto (fun k ↦ (s k).xHat v) atTop (𝓝 xLim) := fun v ↦ by
    obtain ⟨u, huv⟩ := hadj_ex v; let d : G.Dart := ⟨(v, u), huv⟩
    have hadd0 := tendsto_zero_of_norm_sq_le (C := 4 / c)
      (fun k ↦ norm_sq_add_le_ccAdmmLyapunov G hc xLim qLim (s k).xHat (q k) d) hVlim_tend
    have hsub0 : Tendsto (fun k ↦ ((s k).xHat v - xLim) - ((s k).xHat u - xLim)) atTop (𝓝 0) :=
      (hdart_diff_tend d).congr fun k ↦ by dsimp only [d]; abel
    have h2 : Tendsto (fun k ↦ (2 : ℝ) • ((s k).xHat v - xLim)) atTop (𝓝 0) := by
      simpa only [add_zero] using (hadd0.add hsub0).congr fun k ↦ by rw [two_smul]; abel
    have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    exact tendsto_sub_nhds_zero_iff.mp
      (by simpa only [smul_smul, hhalf, one_smul, smul_zero] using h2.const_smul (1 / 2 : ℝ))
  have hx_full : ∀ v : V, Tendsto (fun k ↦ (s k).x v) atTop (𝓝 xLim) := fun v ↦ by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [sub_zero] using
      (((hxHat_full v).comp (tendsto_add_atTop_nat 1)).sub (hxHat_sub_x_tend v)).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [sub_sub_cancel]
  exact ⟨xLim, nuLim, hkkt_lim, hx_full, hxHat_full,
    ((hcont_bd.tendsto _).comp hq_full).congr fun k ↦ hq_bd k⟩

/-- Every limit point `xLim` produced by CC-ADMM under the hypotheses of `tendsto_ccAdmmIter`
is a global consensus minimizer of `z ↦ ∑ v, f v z`. -/
theorem tendsto_ccAdmmIter_isConsensusMin [FiniteDimensional ℝ E] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {f : V → E → EReal}
    (hf_prop : ∀ v, TauCeti.IsProper (f v))
    (hf_conv : ∀ v, Convex ℝ {p : E × ℝ | f v p.1 ≤ p.2})
    (hf_lsc : ∀ v, LowerSemicontinuous (f v))
    {c : ℝ} (hc : 0 < c) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    {s₀ : CcAdmmIterate V E} (hnu₀ : ∑ v : V, s₀.nu v = 0)
    {xStar : E} {nuStar : V → E} (hkkt : IsConsensusKKT f xStar nuStar) :
    ∃ xLim : E, IsConsensusMin f xLim ∧
      (∀ v : V, Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).x v) atTop (𝓝 xLim)) ∧
      (∀ v : V, Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).xHat v) atTop (𝓝 xLim)) := by
  obtain ⟨xLim, _, hkkt_lim, hx, hxHat, _⟩ :=
    tendsto_ccAdmmIter G hconn hcard hf_prop hf_conv hf_lsc hc hδ hδ_sum hnu₀ hkkt
  exact ⟨xLim, hkkt_lim.isConsensusMin, hx, hxHat⟩

end Convergence

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isProper_quadShift (a : ℝ) :
    TauCeti.IsProper fun z : ℝ ↦ (((z - a) ^ 2 : ℝ) : EReal) :=
  TauCeti.isProper_coe fun z ↦ (z - a) ^ 2

private lemma convex_epigraph_quadShift (a : ℝ) :
    Convex ℝ {p : ℝ × ℝ | (((p.1 - a) ^ 2 : ℝ) : EReal) ≤ p.2} := by
  intro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ t u ht hu htu
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at h₁ h₂ ⊢
  have hx : t * x₁ + u * x₂ - a = t * (x₁ - a) + u * (x₂ - a) := by
    calc t * x₁ + u * x₂ - a = t * x₁ + u * x₂ - (t + u) * a := by rw [htu, one_mul]
      _ = t * (x₁ - a) + u * (x₂ - a) := by ring
  have hdiff : (t * (x₁ - a) + u * (x₂ - a)) ^ 2 + t * u * (x₁ - x₂) ^ 2 =
      (t + u) * (t * (x₁ - a) ^ 2 + u * (x₂ - a) ^ 2) := by ring
  rw [hx]; nlinarith [mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_left h₂ hu,
    show 0 ≤ t * u * (x₁ - x₂) ^ 2 by positivity]

private lemma lsc_quadShift (a : ℝ) :
    LowerSemicontinuous fun z : ℝ ↦ (((z - a) ^ 2 : ℝ) : EReal) :=
  (continuous_coe_real_ereal.comp
    ((continuous_id.sub continuous_const).pow 2)).lowerSemicontinuous

private lemma mem_subdifferential_quadShift {a x g : ℝ} (hg : g = 2 * (x - a)) :
    g ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ (((z - a) ^ 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff]
  subst hg; nlinarith [sq_nonneg (z - x)]

/-- Non-degenerate positive witness on `K_2` (`Fin 2`): for `f 0 z = (z - 1)^2` and
`f 1 z = (z + 1)^2`, `(0, ![2, -2])` is a consensus KKT pair with nonzero dual multipliers,
and CC-ADMM with geometric schedule `δ k = (1 / 2) ^ k` converges to a consensus KKT limit. -/
theorem exists_ccAdmm_convergent_fin2 :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (f : Fin 2 → ℝ → EReal) (c : ℝ)
      (δ : ℕ → ℝ) (s₀ : CcAdmmIterate (Fin 2) ℝ) (xLim : ℝ) (nuLim : Fin 2 → ℝ),
      G.Connected ∧ 0 < c ∧ (∀ k, 0 ≤ δ k) ∧ Summable δ ∧ IsConsensusKKT f xLim nuLim ∧
        (∀ v : Fin 2, Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).x v) atTop (𝓝 xLim)) ∧
        (∀ v : Fin 2, Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).xHat v) atTop (𝓝 xLim)) ∧
        Tendsto (fun k ↦ (ccAdmmIter G f c δ s₀ k).nu) atTop (𝓝 nuLim) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hconn : G.Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ .refl u else SimpleGraph.Adj.reachable (by simp [G, h])⟩
  let c0 : Fin 2 → ℝ := fun v ↦ if v = 0 then 1 else -1
  let f : Fin 2 → ℝ → EReal := fun v z ↦ (((z - c0 v) ^ 2 : ℝ) : EReal)
  let nuStar : Fin 2 → ℝ := ![2, -2]
  have hkkt : IsConsensusKKT f 0 nuStar := by
    rw [isConsensusKKT_iff]
    refine ⟨by simp [nuStar, Fin.sum_univ_two], fun v ↦ mem_subdifferential_quadShift ?_⟩
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1) with rfl | rfl <;> norm_num [nuStar, c0]
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hδ : ∀ k, 0 ≤ δ k := fun k ↦ by positivity
  have hδ_sum : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let s₀ : CcAdmmIterate (Fin 2) ℝ := ⟨0, 0, 0⟩
  obtain ⟨xLim, nuLim, hkkt_lim, hx, hxHat, hnu⟩ := tendsto_ccAdmmIter G hconn (by decide)
    (fun v ↦ isProper_quadShift (c0 v)) (fun v ↦ convex_epigraph_quadShift (c0 v))
    (fun v ↦ lsc_quadShift (c0 v)) one_pos hδ hδ_sum (s₀ := s₀) (by simp [s₀]) hkkt
  exact ⟨G, inferInstance, f, 1, δ, s₀, xLim, nuLim, hconn, one_pos, hδ, hδ_sum,
    hkkt_lim, hx, hxHat, hnu⟩

/-- Sharpness witness: on the disconnected 4-vertex graph `K_2 ⊔ K_2`, every vertex has positive
degree and a consensus KKT solution exists, yet CC-ADMM iterates fail to reach consensus
(`x 0` and `x 2` remain separated), proving `G.Connected` is necessary in
`tendsto_ccAdmmIter`. -/
theorem exists_ccAdmm_disconnected_nonconsensus_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (f : Fin 4 → ℝ → EReal)
      (s₀ : CcAdmmIterate (Fin 4) ℝ) (xStar : ℝ) (nuStar : Fin 4 → ℝ),
      (∀ v : Fin 4, 0 < G.degree v) ∧ IsConsensusKKT f xStar nuStar ∧
        ∀ k ≥ 1, (ccAdmmIter G f 1 0 s₀ k).x 2 ≤ -1 / 2 ∧
          1 / 2 ≤ (ccAdmmIter G f 1 0 s₀ k).x 0 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.val / 2 = v.val / 2
      symm := ⟨fun _ _ ⟨hne, hd⟩ ↦ ⟨hne.symm, hd.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let instDec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ u.val / 2 = v.val / 2))
  have hnb0 : G.neighborFinset 0 = {1} := by decide +revert
  have hnb1 : G.neighborFinset 1 = {0} := by decide +revert
  have hnb2 : G.neighborFinset 2 = {3} := by decide +revert
  have hnb3 : G.neighborFinset 3 = {2} := by decide +revert
  have hdeg : ∀ v : Fin 4, G.degree v = 1 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with
      rfl | rfl | rfl | rfl <;> simp [hnb0, hnb1, hnb2, hnb3]
  let c0 : Fin 4 → ℝ := fun v ↦ if v.val < 2 then 1 else -1
  let f : Fin 4 → ℝ → EReal := fun v z ↦ (((z - c0 v) ^ 2 : ℝ) : EReal)
  have hkkt : IsConsensusKKT f 0 ![2, 2, -2, -2] := by
    rw [isConsensusKKT_iff]
    refine ⟨by simp [Fin.sum_univ_four], fun v ↦ mem_subdifferential_quadShift ?_⟩
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with
      rfl | rfl | rfl | rfl <;> simp [c0]
  let s₀ : CcAdmmIterate (Fin 4) ℝ := ⟨0, 0, 0⟩
  have hinv : ∀ k : ℕ,
      (ccAdmmIter G f 1 0 s₀ k).xHat 0 = (ccAdmmIter G f 1 0 s₀ k).xHat 1 ∧
      (ccAdmmIter G f 1 0 s₀ k).xHat 2 = (ccAdmmIter G f 1 0 s₀ k).xHat 3 ∧
      (ccAdmmIter G f 1 0 s₀ k).nu = 0 ∧
      0 ≤ (ccAdmmIter G f 1 0 s₀ k).xHat 0 ∧ (ccAdmmIter G f 1 0 s₀ k).xHat 2 ≤ 0 ∧
      (1 ≤ k → 1 / 2 ≤ (ccAdmmIter G f 1 0 s₀ k).xHat 0 ∧
        (ccAdmmIter G f 1 0 s₀ k).xHat 2 ≤ -1 / 2) := by
    intro k; induction k with
    | zero => rw [ccAdmmIter_zero]; refine ⟨rfl, rfl, rfl, le_rfl, le_rfl, fun h ↦ by omega⟩
    | succ k ih =>
      rcases ih with ⟨h01, h23, hnu, h0_nn, h2_np, _⟩
      set sk := ccAdmmIter G f 1 0 s₀ k
      have hupd : ∀ (v : Fin 4) (z' : ℝ),
          (∀ z : ℝ, ccAdmmPrimalObj G f 1 sk v z' ≤ ccAdmmPrimalObj G f 1 sk v z) ↔
            z' = ccAdmmPrimalUpdate G f 1 sk v := fun v z' ↦
        isMin_ccAdmmPrimalObj_iff_eq_ccAdmmPrimalUpdate G (isProper_quadShift (c0 v))
          (convex_epigraph_quadShift (c0 v)) (lsc_quadShift (c0 v))
          one_pos (by rw [hdeg v]; exact one_pos) z'
      have hx01 : ∀ v : Fin 4, v = 0 ∨ v = 1 →
          ccAdmmPrimalUpdate G f 1 sk v = (1 + sk.xHat 0) / 2 := fun v hv ↦ by
        rw [eq_comm, ← hupd v _]; intro z
        rcases hv with rfl | rfl <;>
          · simp only [ccAdmmPrimalObj_apply, f, c0, hnb0, hnb1, h01, hnu, hdeg,
              Finset.sum_singleton, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
              sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
            norm_num; nlinarith [sq_nonneg (z - (1 + sk.xHat 0) / 2)]
      have hx23 : ∀ v : Fin 4, v = 2 ∨ v = 3 →
          ccAdmmPrimalUpdate G f 1 sk v = (-1 + sk.xHat 2) / 2 := fun v hv ↦ by
        rw [eq_comm, ← hupd v _]; intro z
        rcases hv with rfl | rfl <;>
          · simp only [ccAdmmPrimalObj_apply, f, c0, hnb2, hnb3, h23, hnu, hdeg,
              Finset.sum_singleton, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
              sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
            norm_num; nlinarith [sq_nonneg (z - (-1 + sk.xHat 2) / 2)]
      have hxHat_next : ∀ v : Fin 4,
          (ccAdmmStep G f 1 0 sk).xHat v = ccAdmmPrimalUpdate G f 1 sk v := fun v ↦ by
        simp [ccAdmmStep_xHat]
      have h01' : (ccAdmmStep G f 1 0 sk).xHat 0 = (ccAdmmStep G f 1 0 sk).xHat 1 := by
        rw [hxHat_next 0, hxHat_next 1, hx01 0 (.inl rfl), hx01 1 (.inr rfl)]
      have h23' : (ccAdmmStep G f 1 0 sk).xHat 2 = (ccAdmmStep G f 1 0 sk).xHat 3 := by
        rw [hxHat_next 2, hxHat_next 3, hx23 2 (.inl rfl), hx23 3 (.inr rfl)]
      have hlap0 : graphLapOp G (ccAdmmStep G f 1 0 sk).xHat = 0 := by
        ext v
        rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with
          rfl | rfl | rfl | rfl <;>
          simp only [graphLapOp_apply, hnb0, hnb1, hnb2, hnb3, Finset.sum_singleton,
            Pi.zero_apply, h01', h23', sub_self]
      have hnu' : (ccAdmmStep G f 1 0 sk).nu = 0 := by
        rw [ccAdmmStep_nu, hnu, hlap0, smul_zero, add_zero]
      simp only [ccAdmmIter_succ, Pi.zero_apply]
      refine ⟨h01', h23', hnu', ?_, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [hxHat_next 0, hx01 0 (.inl rfl)]; linarith
      · rw [hxHat_next 2, hx23 2 (.inl rfl)]; linarith
      · rw [hxHat_next 0, hx01 0 (.inl rfl)]; linarith
      · rw [hxHat_next 2, hx23 2 (.inl rfl)]; linarith
  refine ⟨G, instDec, f, s₀, 0, ![2, 2, -2, -2],
    fun v ↦ by rw [hdeg v]; exact one_pos, hkkt, fun k hk ↦ ?_⟩
  obtain ⟨h0, h2⟩ := (hinv k).2.2.2.2.2 hk
  have heq : (ccAdmmIter G f 1 0 s₀ k).x = (ccAdmmIter G f 1 0 s₀ k).xHat := by
    cases k with
    | zero => omega
    | succ m => ext v; simp [ccAdmmStep_x, ccAdmmStep_xHat]
  rw [heq]; exact ⟨h2, h0⟩

/-- Negative non-tautology witness on `Fin 2`: unbalanced dual multipliers fail
`IsConsensusKKT`. -/
theorem exists_not_isConsensusKKT_fin2 :
    ∃ (f : Fin 2 → ℝ → EReal) (x : ℝ) (nu : Fin 2 → ℝ), ¬ IsConsensusKKT f x nu :=
  ⟨fun _ z ↦ ((z ^ 2 : ℝ) : EReal), 0, ![1, 0], fun h ↦ by
    have hs := ((isConsensusKKT_iff (fun _ z ↦ ((z ^ 2 : ℝ) : EReal)) 0 ![1, 0]).mp h).1
    simp [Fin.sum_univ_two] at hs⟩

end Witnesses

end Optimization
