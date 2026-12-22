/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.PerturbedInclusion
import PaperLib.Analysis.ODE.TonelliSemicontinuity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Filippov's Perturbation Estimate for Differential Inclusions

This module extends `PaperLib.Analysis.ODE.FilippovSignum` and
`PaperLib.Analysis.ODE.TonelliSemicontinuity` with Filippov's perturbation and relaxation
stability theorem for locally Lipschitz Marchaud differential inclusions via piecewise-constant
Euler–Hilbert projection, Grönwall estimates, Arzelà–Ascoli compactness, and weak-$L^2$ velocity
convergence.

## Main declarations

- `ODE.exists_isNonautDiffInclusionSolOn_dist_le`: Filippov's perturbation theorem on a
  finite-dimensional real Hilbert space `H`. Given an autonomous Marchaud map `F : H → Set H`
  that is `L`-Lipschitz on a compact set `K`, an absolutely continuous pseudo-trajectory `y` on
  `[0, T]` (`0 < T`) with derivative `dy`, and an initial state `x₀` whose Grönwall-grown
  defect stays inside an `R`-tube of `y` contained in `K`, there exists an exact solution
  `(x, dx)` of `\dot{x} ∈ F(x)` starting at `x₀` obeying
  `‖x t - y t‖ ≤ exp (L * t) * (‖x₀ - y 0‖ + ∫ s in 0..t, infDist (dy s) (F (y s)))`
  and `‖dx t - dy t‖ ≤ L * ‖x t - y t‖ + infDist (dy t) (F (y t))` a.e.
- `ODE.exists_filippovPerturbation_witness`: nontrivial example with `L = 1`, `x₀ ≠ y 0`,
  and strictly positive pseudo-trajectory defect.
- `ODE.exists_filippovPerturbation_sharpness`: exponential Grönwall growth sharpness for the
  linear inclusion `F(x) = {L * x}`.

## References

* Niles Armstrong, Jory Denny, Jeremy LeCrone, *Kinodynamic Control Systems and Discontinuities
  in Clearance*, arXiv:2208.07488 (2022) (source licensed under CC BY 4.0).
-/

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## 1. Hilbert Projection and Euler Grid Helpers -/

section Helpers

private lemma dist_min_le_dist (a b c : ℝ) : dist (min a c) (min b c) ≤ dist a b := by
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · rw [min_eq_left hac, min_eq_left hbc]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
  · rw [min_eq_left hac, min_eq_right hcb]
    have h : |a - b| = b - a :=
      (abs_of_nonpos (sub_nonpos.mpr (hac.trans hcb))).trans (neg_sub a b)
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hca, min_eq_left hbc]
    have h : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr (hbc.trans hca))
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hca, min_eq_right hcb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

/-- Metric projection onto a subset `C` of a Hilbert space, returning `0` off nonempty closed
convex sets. -/
private noncomputable def hilbertProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (C : Set H) (u : H) : H := by
  classical
  exact if h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C then
    (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 u).choose
  else 0

private lemma hilbertProj_eq_choose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (u : H) :
    hilbertProj C u =
      (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hC u).choose := by
  have h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := ⟨hCne, hCcl, hC⟩
  unfold hilbertProj
  split_ifs
  rfl

private lemma hilbertProj_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) (u : H) : hilbertProj C u ∈ C := by
  rw [hilbertProj_eq_choose hCne hCcl hC u]
  exact (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hC u).choose_spec.1

private lemma norm_sub_hilbertProj_eq_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hC : Convex ℝ C) (u : H) :
    ‖u - hilbertProj C u‖ = Metric.infDist u C := by
  have hmem : hilbertProj C u ∈ C := hilbertProj_mem hCne hCcl hC u
  have hmin : ‖u - hilbertProj C u‖ = ⨅ w : C, ‖u - w‖ := by
    rw [hilbertProj_eq_choose hCne hCcl hC u]
    exact (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hC u).choose_spec.2
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hCne).mpr fun w hw ↦ ?_
    rw [dist_eq_norm, hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨w, hw⟩ : C)
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hmem

private lemma hilbertProj_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) : LipschitzWith 1 (hilbertProj C) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p₁ := hilbertProj C u₁
  set p₂ := hilbertProj C u₂
  have hp₁ : p₁ ∈ C := hilbertProj_mem hCne hCcl hC u₁
  have hp₂ : p₂ ∈ C := hilbertProj_mem hCne hCcl hC u₂
  have hmin₁ : ‖u₁ - p₁‖ = ⨅ w : C, ‖u₁ - w‖ := by
    dsimp only [p₁]
    rw [hilbertProj_eq_choose hCne hCcl hC u₁]
    exact (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hC u₁).choose_spec.2
  have hmin₂ : ‖u₂ - p₂‖ = ⨅ w : C, ‖u₂ - w‖ := by
    dsimp only [p₂]
    rw [hilbertProj_eq_choose hCne hCcl hC u₂]
    exact (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hC u₂).choose_spec.2
  have hi₁ := (norm_eq_iInf_iff_real_inner_le_zero hC hp₁).mp hmin₁ p₂ hp₂
  have hi₂ := (norm_eq_iInf_iff_real_inner_le_zero hC hp₂).mp hmin₂ p₁ hp₁
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ⟪u₁ - u₂, p₁ - p₂⟫_ℝ := by
    have heq : ‖p₁ - p₂‖ ^ 2 - ⟪u₁ - u₂, p₁ - p₂⟫_ℝ =
        ⟪u₁ - p₁, p₂ - p₁⟫_ℝ + ⟪u₂ - p₂, p₁ - p₂⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left,
        show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left]
      congr 1; abel
    linarith
  have hcs : ⟪u₁ - u₂, p₁ - p₂⟫_ℝ ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ := real_inner_le_norm _ _
  by_cases hp : p₁ = p₂
  · simp [hp]
  · have hpos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    nlinarith

private lemma infDist_lipschitz_of_setValued_lipschitz {H : Type*} [NormedAddCommGroup H]
    {F : H → Set H} {K : Set H} {L : ℝ} (hFne : ∀ x, (F x).Nonempty)
    (hLip : ∀ x ∈ K, ∀ y ∈ K, ∀ v ∈ F x, ∃ w ∈ F y, ‖v - w‖ ≤ L * ‖x - y‖)
    {x₁ x₂ : H} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (v₁ v₂ : H) :
    |Metric.infDist v₁ (F x₁) - Metric.infDist v₂ (F x₂)| ≤ ‖v₁ - v₂‖ + L * ‖x₁ - x₂‖ := by
  have one_side : ∀ a b : H, a ∈ K → b ∈ K → ∀ u₁ u₂ : H,
      Metric.infDist u₁ (F a) - Metric.infDist u₂ (F b) ≤ ‖u₁ - u₂‖ + L * ‖a - b‖ := by
    intro a b ha hb u₁ u₂
    suffices Metric.infDist u₁ (F a) ≤ Metric.infDist u₂ (F b) + (‖u₁ - u₂‖ + L * ‖a - b‖) by
      linarith
    have hbd : ∀ w ∈ F b, Metric.infDist u₁ (F a) - (‖u₁ - u₂‖ + L * ‖a - b‖) ≤ dist u₂ w := by
      intro w hw
      obtain ⟨z, hz, hwz⟩ := hLip b hb a ha w hw
      have hi : Metric.infDist u₁ (F a) ≤ dist u₁ z := Metric.infDist_le_dist_of_mem hz
      have htri : dist u₁ z ≤ dist u₁ u₂ + dist u₂ w + dist w z := by
        linarith [dist_triangle u₁ u₂ z, dist_triangle u₂ w z]
      rw [dist_eq_norm u₁ u₂, dist_eq_norm w z] at htri
      rw [norm_sub_rev b a] at hwz
      linarith
    have hle := (Metric.le_infDist (hFne b)).mpr hbd
    linarith
  rw [abs_sub_le_iff]
  refine ⟨one_side x₁ x₂ hx₁ hx₂ v₁ v₂, ?_⟩
  rw [norm_sub_rev v₁ v₂, norm_sub_rev x₁ x₂]
  exact one_side x₂ x₁ hx₂ hx₁ v₂ v₁

private noncomputable def fpEulerIdx (T : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min n ⌊((n : ℝ) + 1) * s / T⌋₊

private lemma measurable_fpEulerIdx (T : ℝ) (n : ℕ) : Measurable (fpEulerIdx T n) :=
  measurable_const.min (((measurable_const.mul measurable_id).div_const T).nat_floor)

private lemma fpEulerIdx_le (T : ℝ) (n : ℕ) (s : ℝ) : fpEulerIdx T n s ≤ n := min_le_left _ _

private lemma fpEulerIdx_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) (n k : ℕ) (hk : k ≤ n) {s : ℝ}
    (hs1 : (k : ℝ) * (T / ((n : ℝ) + 1)) ≤ s)
    (hs2 : s < ((k + 1 : ℕ) : ℝ) * (T / ((n : ℝ) + 1))) :
    fpEulerIdx T n s = k := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := ((n : ℝ) + 1) * s / T
  have hu1 : (k : ℝ) ≤ u := by
    rw [le_div_iff₀ hT]
    have hcancel : ((n : ℝ) + 1) * ((k : ℝ) * (T / ((n : ℝ) + 1))) = (k : ℝ) * T := by
      field_simp [hn1.ne']
    nlinarith [mul_le_mul_of_nonneg_left hs1 hn1.le]
  have hu2 : u < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hT]
    have hsub : s < ((k : ℝ) + 1) * (T / ((n : ℝ) + 1)) := by push_cast at hs2; exact hs2
    have hcancel : ((n : ℝ) + 1) * (((k : ℝ) + 1) * (T / ((n : ℝ) + 1))) =
        ((k : ℝ) + 1) * T := by field_simp [hn1.ne']
    linarith [mul_lt_mul_of_pos_left hsub hn1]
  have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hu1)).mpr ⟨hu1, hu2⟩
  simp only [fpEulerIdx, u] at hfl ⊢; rw [hfl, min_eq_right hk]

private lemma fpEulerIdx_lt_of_lt {T : ℝ} (hT : 0 < T) (n k : ℕ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs_lt : s < ((k + 1 : ℕ) : ℝ) * (T / ((n : ℝ) + 1))) :
    fpEulerIdx T n s ≤ k := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := ((n : ℝ) + 1) * s / T
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hn1.le hs0) hT.le
  have hu_lt : u < (k.succ : ℝ) := by
    rw [div_lt_iff₀ hT]
    push_cast at hs_lt ⊢
    have hcancel : ((n : ℝ) + 1) * (((k : ℝ) + 1) * (T / ((n : ℝ) + 1))) =
        ((k : ℝ) + 1) * T := by field_simp [hn1.ne']
    linarith [mul_lt_mul_of_pos_left hs_lt hn1]
  exact (min_le_right _ _).trans (Nat.lt_succ_iff.mp ((Nat.floor_lt hu0).mpr hu_lt))

private lemma fpGrid_le_of_mem_Icc {T : ℝ} (hT : 0 < T) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    (fpEulerIdx T n s : ℝ) * (T / ((n : ℝ) + 1)) ≤ s := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh : 0 < T / ((n : ℝ) + 1) := div_pos hT hn1
  set u : ℝ := ((n : ℝ) + 1) * s / T
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hn1.le hs.1) hT.le
  have hidx_le : (fpEulerIdx T n s : ℝ) ≤ u :=
    le_trans (by exact_mod_cast min_le_right n ⌊u⌋₊) (Nat.floor_le hu0)
  have hs_eq : s = u * (T / ((n : ℝ) + 1)) := by
    dsimp only [u]; field_simp [hT.ne', hn1.ne']
  calc (fpEulerIdx T n s : ℝ) * (T / ((n : ℝ) + 1))
      ≤ u * (T / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right hidx_le hh.le
    _ = s := hs_eq.symm

private lemma dist_fpGrid_le {T : ℝ} (hT : 0 < T) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    dist s ((fpEulerIdx T n s : ℝ) * (T / ((n : ℝ) + 1))) ≤ T / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := T / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hT hn1
  set u : ℝ := ((n : ℝ) + 1) * s / T
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hn1.le hs.1) hT.le
  have hu_le : u ≤ (n : ℝ) + 1 := by rw [div_le_iff₀ hT]; nlinarith [hs.2]
  have hidx_le : (fpEulerIdx T n s : ℝ) ≤ u :=
    le_trans (by exact_mod_cast min_le_right n ⌊u⌋₊) (Nat.floor_le hu0)
  have hu_sub : u - (fpEulerIdx T n s : ℝ) ≤ 1 := by
    dsimp only [fpEulerIdx]
    by_cases hfl : ⌊u⌋₊ ≤ n
    · rw [min_eq_right hfl]; linarith [Nat.lt_floor_add_one u]
    · rw [min_eq_left (le_of_not_ge hfl)]; linarith
  have hs_eq : s = u * h := by dsimp only [u, h]; field_simp [hT.ne', hn1.ne']
  rw [Real.dist_eq, show s - (fpEulerIdx T n s : ℝ) * h = (u - fpEulerIdx T n s) * h by linarith,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hidx_le) hh.le)]
  exact (mul_le_mul_of_nonneg_right hu_sub hh.le).trans (one_mul h).le

private lemma fpGrid_mem_Icc {T : ℝ} (hT : 0 < T) {n k : ℕ} (hk : k ≤ n + 1) :
    (k : ℝ) * (T / ((n : ℝ) + 1)) ∈ Set.Icc 0 T := by
  have hh : 0 < T / ((n : ℝ) + 1) := div_pos hT (by positivity)
  have hmul : (k : ℝ) * (T / ((n : ℝ) + 1)) ≤ T := by
    calc (k : ℝ) * (T / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * (T / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
      _ = T := by field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  exact ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, hmul⟩

private lemma fpGrid_step_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T M : ℝ} (hT : 0 < T) (hM0 : 0 ≤ M) (n : ℕ)
    {v : ℝ → H} (hv_int : IntervalIntegrable v volume 0 T)
    (x₀ : H) {s b : ℝ} (hs0 : 0 ≤ s) (hsb : s < b) (hbT : b ≤ T)
    (hv_bd : ∀ u ∈ Set.Ico 0 b, ‖v u‖ ≤ M) :
    let x := fun t ↦ x₀ + ∫ u in (0 : ℝ)..t, v u
    ‖x ((fpEulerIdx T n s : ℝ) * (T / ((n : ℝ) + 1))) - x s‖ ≤ M * (T / ((n : ℝ) + 1)) := by
  intro x
  have hsT : s ∈ Set.Icc 0 T := ⟨hs0, hsb.le.trans hbT⟩
  set tm : ℝ := (fpEulerIdx T n s : ℝ) * (T / ((n : ℝ) + 1))
  have hgm : tm ≤ s := fpGrid_le_of_mem_Icc hT n hsT
  have h0m : 0 ≤ tm := (fpGrid_mem_Icc hT ((fpEulerIdx_le T n s).trans (Nat.le_succ n))).1
  have hsub0m : Set.uIcc 0 tm ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le h0m, uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc_right
      ((fpGrid_mem_Icc hT ((fpEulerIdx_le T n s).trans (Nat.le_succ n))).2)
  have hsubms : Set.uIcc tm s ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le hgm, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc h0m hsT.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hv_int.mono_set hsub0m) (hv_int.mono_set hsubms)
  have hdiff_x : x s - x tm = ∫ u in tm..s, v u := by
    dsimp only [x]
    rw [add_sub_add_left_eq_sub, ← hadj, add_sub_cancel_left]
  have hae_M : ∀ᵐ u ∂volume, u ∈ Set.uIoc tm s → ‖v u‖ ≤ M :=
    Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le hgm] at hu
      exact hv_bd u ⟨h0m.trans hu.1.le, hu.2.trans_lt hsb⟩
  have hintM := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_M
  rw [← hdiff_x, norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hgm)] at hintM
  have hdist := dist_fpGrid_le hT n hsT
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgm)] at hdist
  exact hintM.trans (mul_le_mul_of_nonneg_left hdist hM0)

private lemma ae_ne_right_fp (T : ℝ) : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ≠ T := by
  rw [ae_restrict_iff' measurableSet_Icc]
  exact (show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht

private lemma deriv_mem_marchaud_of_euler_proj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {F : H → Set H} (hF : IsMarchaudMap F) {T M : ℝ} (hT : 0 < T) (hM0 : 0 ≤ M)
    {x dx : ℝ → H} {x_seq z_pw v_seq : ℕ → ℝ → H} {hstep : ℕ → ℝ}
    (hvn_int : ∀ k, IntervalIntegrable (v_seq k) volume 0 T)
    (hx_rep : ∀ k, ∀ t ∈ Set.Icc 0 T, x_seq k t = x_seq k 0 + ∫ s in (0 : ℝ)..t, v_seq k s)
    (hv_mem : ∀ k, ∀ s ∈ Set.Ico 0 T, v_seq k s ∈ F (z_pw k s))
    (hgrid : ∀ k, ∀ s ∈ Set.Ico 0 T, dist (z_pw k s) (x_seq k s) ≤ M * hstep k)
    (hh_lim : Tendsto hstep atTop (𝓝 0))
    (hunif : TendstoUniformlyOn x_seq x atTop (Set.Icc 0 T))
    (hx_lip : LipschitzOnWith ⟨M, hM0⟩ x (Set.Icc 0 T))
    {t : ℝ} (htmem : t ∈ Set.Icc 0 T) (htT : t ≠ T) (hdt : HasDerivAt x (dx t) t) :
    dx t ∈ F (x t) := by
  rw [(hF.isClosed_apply (x t)).mem_iff_infDist_zero (hF.nonempty (x t))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hF_uhc⟩ := hF.exists_delta_subset_thickening (x t) (half_pos hε)
  have ht_lt : t < T := htmem.2.lt_of_ne htT
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 (T - t) := Ioo_mem_nhdsGT (sub_pos.mpr ht_lt)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 ((δ / 3) / (M + 1)) :=
    Ioo_mem_nhdsGT (by positivity)
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (x (t + h) - x t)) (dx t) < ε / 2 :=
    (HasDerivAt.tendsto_slope_zero_right hdt).eventually (Metric.ball_mem_nhds (dx t) (half_pos hε))
      |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh_slope⟩ := (h1.and (h2.and h3)).exists
  have hh_pos : 0 < h := hh1.1
  have hth_lt : t + h < T := by linarith [hh1.2]
  have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [htmem.1], hth_lt.le⟩
  have hMh_lim : Tendsto (fun k ↦ M * hstep k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hh_lim.const_mul M
  have havg_lim : Tendsto (fun k ↦ h⁻¹ • (x_seq k (t + h) - x_seq k t)) atTop
      (𝓝 (h⁻¹ • (x (t + h) - x t))) :=
    ((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹
  have hmem_clos :
      h⁻¹ • (x (t + h) - x t) ∈ closure (Metric.thickening (ε / 2) (F (x t))) := by
    refine isClosed_closure.mem_of_tendsto havg_lim ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (δ / 3) (by positivity),
      hMh_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))] with k hk_u hk_h
    have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
    have hvol_top : volume (Set.Ioc t (t + h)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hsub_at : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [uIcc_of_le htmem.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right htmem.2
    have hsub_th : Set.uIcc t (t + h) ⊆ Set.uIcc 0 T := by
      rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc htmem.1 hth_mem.2
    have hv_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
        v_seq k s ∈ Metric.thickening (ε / 2) (F (x t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsmem
      have hsIco : s ∈ Set.Ico 0 T := ⟨htmem.1.trans hsmem.1.le, hsmem.2.trans_lt hth_lt⟩
      have hsIcc : s ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hsIco
      have hst : dist s t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsmem.1.le)]; linarith [hsmem.2]
      have hdist_x : dist (x s) (x t) < δ / 3 := by
        have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hx_lip) s hsIcc t htmem
        have hpos : 0 < M + 1 := by positivity
        have hM_h : M * h < δ / 3 :=
          (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans_lt <|
            (mul_lt_mul_of_pos_left hh2.2 hpos).trans_eq (by field_simp [hpos.ne'])
        exact h1.trans_lt ((mul_le_mul_of_nonneg_left hst hM0).trans_lt hM_h)
      have hdist_u : dist (x_seq k s) (x s) < δ / 3 := by
        rw [dist_comm]; exact hk_u s hsIcc
      have hdist_tot : dist (z_pw k s) (x t) < δ :=
        (dist_triangle (z_pw k s) (x_seq k s) (x t)).trans_lt <| by
          linarith [dist_triangle (x_seq k s) (x s) (x t), hgrid k s hsIco]
      exact hF_uhc _ hdist_tot (hv_mem k s hsIco)
    have havg := ((hF.convex (x t)).thickening (ε / 2)).set_average_mem_closure
      hvol_ne0 hvol_top hv_thick ((hvn_int k).mono_set hsub_th).1
    have hdiff_eq : x_seq k (t + h) - x_seq k t = ∫ s in t..(t + h), v_seq k s := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hvn_int k).mono_set hsub_at) ((hvn_int k).mono_set hsub_th)
      rw [hx_rep k (t + h) hth_mem, hx_rep k t htmem]
      rw [add_sub_add_left_eq_sub, ← hadj, add_sub_cancel_left]
    have havg_eq : ⨍ s in Set.Ioc t (t + h), v_seq k s ∂volume =
        h⁻¹ • (x_seq k (t + h) - x_seq k t) := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, ← intervalIntegral.integral_of_le (by linarith : t ≤ t + h),
        hdiff_eq]
    rwa [← havg_eq]
  have hinf1 : Metric.infDist (h⁻¹ • (x (t + h) - x t)) (F (x t)) ≤ ε / 2 := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| Metric.mem_cthickening_iff.mp <|
      closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
        hmem_clos
  have hinf2 : Metric.infDist (dx t) (F (x t)) ≤
      Metric.infDist (h⁻¹ • (x (t + h) - x t)) (F (x t)) +
        dist (dx t) (h⁻¹ • (x (t + h) - x t)) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hinf2
  linarith

end Helpers

end ODE

public section

namespace ODE

/-! ## 2. Filippov's Perturbation Theorem -/

section FilippovPerturbation

/-- **Filippov's perturbation theorem**: on a finite-dimensional real Hilbert space `H`, let `F` be
a Marchaud map that is `L`-Lipschitz on a compact set `K`, let `y` be an absolutely continuous curve
on `[0, T]` (`0 < T`) with integrable derivative `dy`, and assume the closed `R`-tube around `y`
lies in `K`. For any initial state `x₀` satisfying
`exp (L * T) * (‖x₀ - y 0‖ + ∫ s in 0..T, infDist (dy s) (F (y s))) < R`,
there exist an absolutely continuous trajectory `x` in `K` with `x 0 = x₀` and integrable velocity
`dx t ∈ F (x t)` a.e. satisfying both the Grönwall trajectory distance estimate and the a.e.
velocity deviation estimate. -/
theorem exists_isNonautDiffInclusionSolOn_dist_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {F : H → Set H} (hF : IsMarchaudMap F)
    {K : Set H} (hK : IsCompact K)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ K, ∀ y ∈ K, ∀ v ∈ F x, ∃ w ∈ F y, ‖v - w‖ ≤ L * ‖x - y‖)
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {y dy : ℝ → H}
    (hdy_int : IntervalIntegrable dy volume 0 T)
    (hy_rep : ∀ t ∈ Set.Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, dy s)
    (hR_tube : ∀ t ∈ Set.Icc 0 T, Metric.closedBall (y t) R ⊆ K)
    {x₀ : H}
    (hδ_bound : Real.exp (L * T) *
      (‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..T, Metric.infDist (dy s) (F (y s))) < R) :
    ∃ x dx : ℝ → H,
      x 0 = x₀ ∧
      IntervalIntegrable dx volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, dx s) ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ K) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), dx t ∈ F (x t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        ‖x t - y t‖ ≤ Real.exp (L * t) *
          (‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..t, Metric.infDist (dy s) (F (y s)))) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ‖dx t - dy t‖ ≤ L * ‖x t - y t‖ + Metric.infDist (dy t) (F (y t))) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hy_mem : ∀ t ∈ Set.Icc 0 T, y t ∈ K :=
    fun t ht ↦ hR_tube t ht (Metric.mem_closedBall_self hR.le)
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT.le ⟨dy, hdy_int, hy_rep⟩
  obtain ⟨M, hM0, hM⟩ := hF.isLocallyBounded.exists_bound_on_isCompact hK
  let Mnn : ℝ≥0 := ⟨M, hM0⟩
  let g : ℝ → ℝ := fun s ↦ Metric.infDist (dy s) (F (y s))
  have hg_meas : AEStronglyMeasurable g μ := by
    have hdy_aesm : AEStronglyMeasurable dy μ :=
      hdy_int.1.aestronglyMeasurable.mono_measure (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm.le
    let dy' : ℝ → H := hdy_aesm.mk dy
    have hdy_ae : dy =ᵐ[μ] dy' := hdy_aesm.ae_eq_mk
    let u : ℕ → SimpleFunc ℝ H := hdy_aesm.stronglyMeasurable_mk.approx
    have hcont_v : ∀ v : H, ContinuousOn (fun s ↦ Metric.infDist v (F (y s))) (Set.Icc 0 T) := by
      intro v
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      obtain ⟨δ, hδ_pos, hδ_y⟩ := Metric.continuousOn_iff.mp hy_cont t ht ((ε / 2) / (L + 1))
        (by positivity)
      refine ⟨δ, hδ_pos, fun s hs hst ↦ ?_⟩
      have hbd := infDist_lipschitz_of_setValued_lipschitz hF.nonempty hLip
        (hy_mem s hs) (hy_mem t ht) v v
      rw [sub_self, norm_zero, zero_add, ← dist_eq_norm] at hbd
      have hys := hδ_y s hs hst
      have hpos : 0 < L + 1 := by positivity
      have hL_lt : L * dist (y s) (y t) < ε := by
        calc L * dist (y s) (y t)
            ≤ (L + 1) * dist (y s) (y t) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ < (L + 1) * ((ε / 2) / (L + 1)) := mul_lt_mul_of_pos_left hys hpos
          _ = ε / 2 := by field_simp [hpos.ne']
          _ < ε := half_lt_self hε
      rw [Real.dist_eq]
      exact hbd.trans_lt hL_lt
    have hu_meas : ∀ n : ℕ, AEStronglyMeasurable (fun s ↦ Metric.infDist (u n s) (F (y s))) μ := by
      intro n
      have hsum : (fun s ↦ Metric.infDist (u n s) (F (y s))) = fun s ↦
          ∑ v ∈ (u n).range,
            ((u n) ⁻¹' {v}).indicator (fun t ↦ Metric.infDist v (F (y t))) s := by
        ext s
        rw [Finset.sum_indicator_eq_sum_filter]
        have hmem : u n s ∈ (u n).range.filter (fun v ↦ s ∈ (u n) ⁻¹' {v}) :=
          Finset.mem_filter.mpr ⟨(u n).mem_range_self s, rfl⟩
        rw [Finset.sum_eq_single (u n s)
          (fun v hv hne ↦ by
            simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff] at hv
            exact absurd hv.2.symm hne)
          (fun habs ↦ absurd hmem habs)]
      rw [hsum]
      refine Finset.aestronglyMeasurable_fun_sum (u n).range fun v _ ↦ ?_
      exact ((hcont_v v).aestronglyMeasurable measurableSet_Icc).indicator
        ((u n).measurableSet_fiber v)
    refine aestronglyMeasurable_of_tendsto_ae atTop hu_meas ?_
    filter_upwards [hdy_ae] with s hs
    have hlim : Tendsto (fun n ↦ u n s) atTop (𝓝 (dy s)) := by
      rw [hs]; exact hdy_aesm.stronglyMeasurable_mk.tendsto_approx s
    exact (Metric.continuous_infDist_pt (F (y s))).continuousAt.tendsto.comp hlim
  have hg_int_Icc : IntegrableOn g (Set.Icc 0 T) := by
    have h1 : Integrable (fun s ↦ ‖dy s‖) (volume.restrict (Set.Icc 0 T)) :=
      Integrable.mono_measure hdy_int.norm.1 (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm.le
    have h2 : Integrable (fun _ : ℝ ↦ M) (volume.restrict (Set.Icc 0 T)) :=
      integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)
    refine (h1.add h2).mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    obtain ⟨v₀, hv₀⟩ := hF.nonempty (y s)
    have hle1 : 0 ≤ g s := Metric.infDist_nonneg
    have hle2 : g s ≤ dist (dy s) v₀ := Metric.infDist_le_dist_of_mem hv₀
    have hle3 : dist (dy s) v₀ ≤ ‖dy s‖ + M := by
      rw [dist_eq_norm]
      have hM0 : ‖v₀‖ ≤ M := hM (y s) (hy_mem s hs) v₀ hv₀
      linarith [norm_sub_le (dy s) v₀]
    rw [Real.norm_of_nonneg hle1]
    exact hle2.trans hle3
  have hg_int : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hg_int_Icc
  let P : H → H → H := fun z u ↦ hilbertProj (F z) u
  have hP_mem : ∀ z u, P z u ∈ F z := fun z u ↦
    hilbertProj_mem (hF.nonempty z) (hF.isClosed_apply z) (hF.convex z) u
  have hP_dist : ∀ z u, ‖u - P z u‖ = Metric.infDist u (F z) := fun z u ↦
    norm_sub_hilbertProj_eq_infDist (hF.nonempty z) (hF.isClosed_apply z) (hF.convex z) u
  let hstep (n : ℕ) : ℝ := T / ((n : ℝ) + 1)
  have hh_pos (n : ℕ) : 0 < hstep n := div_pos hT (by positivity)
  let tGrid (n k : ℕ) : ℝ := (k : ℝ) * hstep n
  let zGrid (n : ℕ) : ℕ → H :=
    Nat.rec x₀ fun k zk ↦ zk + ∫ s in (tGrid n k)..(tGrid n (k + 1)), P zk (dy s)
  let z_pw (n : ℕ) (s : ℝ) : H := zGrid n (fpEulerIdx T n s)
  let v_n (n : ℕ) (s : ℝ) : H := P (z_pw n s) (dy s)
  have hvn_int (n : ℕ) : IntervalIntegrable (v_n n) volume 0 T := by
    have hv_sum : v_n n = fun s ↦ ∑ k ∈ Finset.range (n + 1),
        (fpEulerIdx T n ⁻¹' {k}).indicator (fun t ↦ P (zGrid n k) (dy t)) s := by
      ext s
      rw [Finset.sum_indicator_eq_sum_filter]
      have hmem : fpEulerIdx T n s ∈ (Finset.range (n + 1)).filter
          (fun k ↦ s ∈ fpEulerIdx T n ⁻¹' {k}) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (fpEulerIdx_le T n s)), rfl⟩
      rw [Finset.sum_eq_single (fpEulerIdx T n s)
        (fun k hk hne ↦ by
          simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff] at hk
          exact absurd hk.2.symm hne)
        (fun habs ↦ absurd hmem habs)]
    have hdy_aesm : AEStronglyMeasurable dy (volume.restrict (Set.Ioc 0 T)) :=
      hdy_int.1.aestronglyMeasurable
    have hv_meas : AEStronglyMeasurable (v_n n) (volume.restrict (Set.Ioc 0 T)) := by
      rw [hv_sum]
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range (n + 1)) fun k _ ↦ ?_
      have hcontP : Continuous (P (zGrid n k)) :=
        (hilbertProj_lipschitz (hF.nonempty _) (hF.isClosed_apply _) (hF.convex _)).continuous
      exact (hcontP.comp_aestronglyMeasurable hdy_aesm).indicator
        ((measurable_fpEulerIdx T n) (measurableSet_singleton k))
    let B : ℝ := (Finset.range (n + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k ↦ ‖P (zGrid n k) 0‖)
    have hB_mem : ∀ s, ‖v_n n s‖ ≤ B + ‖dy s‖ := fun s ↦ by
      have hk : fpEulerIdx T n s ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (fpEulerIdx_le T n s))
      have hLipP := hilbertProj_lipschitz (hF.nonempty (z_pw n s)) (hF.isClosed_apply _)
        (hF.convex _)
      have h1 : ‖P (z_pw n s) (dy s) - P (z_pw n s) 0‖ ≤ ‖dy s‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero] using
          hLipP.dist_le_mul (dy s) 0
      have h2 : ‖P (z_pw n s) 0‖ ≤ B := Finset.le_sup' (fun k ↦ ‖P (zGrid n k) 0‖) hk
      have htri := norm_sub_norm_le (P (z_pw n s) (dy s)) (P (z_pw n s) 0)
      linarith
    rw [← uIoc_of_le hT.le] at hv_meas
    exact ((intervalIntegrable_const (c := B)).add hdy_int.norm).mono_fun' hv_meas
      (Eventually.of_forall fun s ↦ by simpa only [norm_norm] using hB_mem s)
  let x_n (n : ℕ) (t : ℝ) : H := x₀ + ∫ s in (0 : ℝ)..t, v_n n s
  have hxn_grid : ∀ n k, k ≤ n + 1 → x_n n (tGrid n k) = zGrid n k := fun n k hk ↦ by
    induction k with
    | zero => simp [x_n, tGrid, zGrid]
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hk1 : tGrid n k ≤ tGrid n (k + 1) := by
        dsimp only [tGrid]; push_cast; nlinarith [hh_pos n]
      have h0_k : 0 ≤ tGrid n k := (fpGrid_mem_Icc hT (hkn.trans (Nat.le_succ n))).1
      have hsub1 : Set.uIcc 0 (tGrid n k) ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le h0_k, uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_right (fpGrid_mem_Icc hT (hkn.trans (Nat.le_succ n))).2
      have hsub2 : Set.uIcc (tGrid n k) (tGrid n (k + 1)) ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le hk1, uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc h0_k (fpGrid_mem_Icc hT hk).2
      have hcongr : ∫ s in (tGrid n k)..(tGrid n (k + 1)), v_n n s =
          ∫ s in (tGrid n k)..(tGrid n (k + 1)), P (zGrid n k) (dy s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ tGrid n (k + 1) by simp [ae_iff, measure_singleton]]
          with s hsne hsmem
        rw [uIoc_of_le hk1] at hsmem
        have hidx := fpEulerIdx_eq_of_mem_Ico hT n k hkn hsmem.1.le (lt_of_le_of_ne hsmem.2 hsne)
        simp only [v_n, z_pw, hidx]
      have ih' := ih (hkn.trans (Nat.le_succ n))
      dsimp only [x_n] at ih' ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hvn_int n).mono_set hsub1)
        ((hvn_int n).mono_set hsub2), ← add_assoc, ih', hcongr]
  have hgap : 0 < R - Real.exp (L * T) * (‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..T, g s) :=
    sub_pos.mpr hδ_bound
  have hex_N₀ : ∃ N₀ : ℕ,
      Real.exp (L * T) * (L * M * T * hstep N₀) <
        R - Real.exp (L * T) * (‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..T, g s) := by
    have htend0 : Tendsto (fun n : ℕ ↦ Real.exp (L * T) * (L * M * T * hstep n)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have hh0 : Tendsto hstep atTop (𝓝 0) := by
        simpa only [hstep, div_eq_mul_inv, mul_zero] using hinv.const_mul T
      simpa only [mul_zero] using (hh0.const_mul (L * M * T)).const_mul (Real.exp (L * T))
    exact (htend0.eventually (gt_mem_nhds hgap)).exists
  obtain ⟨N₀, hN₀⟩ := hex_N₀
  have hmain_n : ∀ n ≥ N₀,
      (∀ t ∈ Set.Icc 0 T, x_n n t ∈ K) ∧
      (∀ s ∈ Set.Ico 0 T, z_pw n s ∈ K ∧ ‖v_n n s‖ ≤ M ∧
        ‖v_n n s - dy s‖ ≤ L * ‖x_n n s - y s‖ + g s + L * M * hstep n) := by
    intro n hn
    have hstep_le : hstep n ≤ hstep N₀ := by
      refine div_le_div_of_nonneg_left hT.le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hn 1
    let Cn : ℝ := ‖x₀ - y 0‖ + (∫ s in (0 : ℝ)..T, g s) + L * M * T * hstep n
    have hCn_exp : Cn * Real.exp (L * T) < R := by
      have hle : Real.exp (L * T) * (L * M * T * hstep n) ≤
          Real.exp (L * T) * (L * M * T * hstep N₀) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep_le (mul_nonneg (mul_nonneg hL hM0) hT.le))
          (Real.exp_pos _).le
      dsimp only [Cn]
      linarith
    have hind : ∀ k ≤ n + 1, ∀ t ∈ Set.Icc 0 (tGrid n k),
        ‖x_n n t - y t‖ ≤ Cn * Real.exp (L * t) := by
      intro k hk
      induction k with
      | zero =>
        intro t ht
        have hteq : t = 0 := le_antisymm (by simpa [tGrid] using ht.2) ht.1
        subst hteq
        have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..T, g s :=
          intervalIntegral.integral_nonneg hT.le fun _ _ ↦ Metric.infDist_nonneg
        have hadd_nn : 0 ≤ (∫ s in (0 : ℝ)..T, g s) + L * M * T * hstep n :=
          add_nonneg hg_nn (mul_nonneg (mul_nonneg (mul_nonneg hL hM0) hT.le) (hh_pos n).le)
        simp only [x_n, integral_same, add_zero, mul_zero, Real.exp_zero, mul_one, Cn, add_assoc]
        exact le_add_of_nonneg_right hadd_nn
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le_succ hk
        have ih' := ih (hk_le.trans (Nat.le_succ n))
        have hgrid_k_mem : ∀ m ≤ k, zGrid n m ∈ K := fun m hm ↦ by
          have htm : tGrid n m ∈ Set.Icc 0 (tGrid n k) :=
            ⟨(fpGrid_mem_Icc hT (hm.trans (hk_le.trans (Nat.le_succ n)))).1,
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (hh_pos n).le⟩
          have htm_T : tGrid n m ∈ Set.Icc 0 T :=
            ⟨htm.1, htm.2.trans (fpGrid_mem_Icc hT (hk_le.trans (Nat.le_succ n))).2⟩
          have hdist_m : ‖x_n n (tGrid n m) - y (tGrid n m)‖ ≤ R := by
            calc ‖x_n n (tGrid n m) - y (tGrid n m)‖
                ≤ Cn * Real.exp (L * tGrid n m) := ih' (tGrid n m) htm
              _ ≤ Cn * Real.exp (L * T) := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
                  · exact mul_le_mul_of_nonneg_left htm_T.2 hL
                  · have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..T, g s :=
                      intervalIntegral.integral_nonneg hT.le fun _ _ ↦ Metric.infDist_nonneg
                    exact add_nonneg (add_nonneg (norm_nonneg _) hg_nn)
                      (mul_nonneg (mul_nonneg (mul_nonneg hL hM0) hT.le) (hh_pos n).le)
              _ ≤ R := hCn_exp.le
          rw [← hxn_grid n m (hm.trans (hk_le.trans (Nat.le_succ n)))]
          exact hR_tube (tGrid n m) htm_T
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist_m)
        have hIco_bdd : ∀ s ∈ Set.Ico 0 (tGrid n (k + 1)),
            z_pw n s ∈ K ∧ ‖v_n n s‖ ≤ M := fun s hs ↦ by
          have hs_lt : s < ((k + 1 : ℕ) : ℝ) * hstep n := by simpa [tGrid] using hs.2
          have hidx_le := fpEulerIdx_lt_of_lt hT n k hs.1 hs_lt
          have hz_mem : z_pw n s ∈ K := hgrid_k_mem (fpEulerIdx T n s) hidx_le
          exact ⟨hz_mem, hM (z_pw n s) hz_mem (v_n n s) (hP_mem _ _)⟩
        have hdiff_Ico : ∀ s ∈ Set.Ico 0 (tGrid n (k + 1)),
            ‖v_n n s - dy s‖ ≤ L * ‖x_n n s - y s‖ + g s + L * M * hstep n := fun s hs ↦ by
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans (fpGrid_mem_Icc hT hk).2⟩
          obtain ⟨hz_mem, _⟩ := hIco_bdd s hs
          have h_dist_lip := infDist_lipschitz_of_setValued_lipschitz hF.nonempty hLip
            hz_mem (hy_mem s hsT) (dy s) (dy s)
          have hP_eq : ‖v_n n s - dy s‖ = Metric.infDist (dy s) (F (z_pw n s)) := by
            rw [norm_sub_rev, hP_dist]
          have hinf_le : ‖v_n n s - dy s‖ ≤ g s + L * ‖z_pw n s - y s‖ := by
            rw [hP_eq]
            have := (abs_sub_le_iff.mp h_dist_lip).1
            simp only [sub_self, norm_zero, zero_add] at this
            linarith
          have hz_eq_x : z_pw n s = x_n n (tGrid n (fpEulerIdx T n s)) :=
            (hxn_grid n _ ((fpEulerIdx_le T n s).trans (Nat.le_succ n))).symm
          have hxz_norm : ‖z_pw n s - x_n n s‖ ≤ M * hstep n := by
            rw [hz_eq_x]
            exact fpGrid_step_norm_le hT hM0 n (hvn_int n) x₀ hs.1 hs.2
              (fpGrid_mem_Icc hT hk).2 (fun u hu ↦ (hIco_bdd u hu).2)
          have htri : ‖z_pw n s - y s‖ ≤ ‖z_pw n s - x_n n s‖ + ‖x_n n s - y s‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have hadd : ‖z_pw n s - y s‖ ≤ M * hstep n + ‖x_n n s - y s‖ :=
            htri.trans (add_le_add hxz_norm le_rfl)
          nlinarith [mul_le_mul_of_nonneg_left hadd hL]
        have hk1_T : tGrid n (k + 1) ≤ T := (fpGrid_mem_Icc hT hk).2
        have hsub_k1 : Set.Icc 0 (tGrid n (k + 1)) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hk1_T
        have hxn_cont : ContinuousOn (x_n n) (Set.Icc 0 (tGrid n (k + 1))) :=
          (IsAbsolutelyContinuousOn.continuousOn hT.le
            ⟨v_n n, hvn_int n, fun t _ ↦ by simp [x_n]⟩).mono hsub_k1
        have hu_cont : ContinuousOn (fun t ↦ ‖x_n n t - y t‖) (Set.Icc 0 (tGrid n (k + 1))) :=
          (hxn_cont.sub (hy_cont.mono hsub_k1)).norm
        have hL_int : IntegrableOn (fun _ : ℝ ↦ L) (Set.Icc 0 (tGrid n (k + 1))) :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        have hL_nn : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 (tGrid n (k + 1)))), 0 ≤ L :=
          Eventually.of_forall fun _ ↦ hL
        have hle_gr : ∀ t ∈ Set.Icc 0 (tGrid n (k + 1)),
            ‖x_n n t - y t‖ ≤ Cn + ∫ s in (0 : ℝ)..t, L * ‖x_n n s - y s‖ := by
          intro t ht
          have htT : t ∈ Set.Icc 0 T := hsub_k1 ht
          have hsub0t : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
            rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right htT.2
          have hsubtT : Set.uIcc t T ⊆ Set.uIcc 0 T := by
            rw [uIcc_of_le htT.2, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_left ht.1
          have hv_sub : IntervalIntegrable (v_n n) volume 0 t := (hvn_int n).mono_set hsub0t
          have hdy_sub : IntervalIntegrable dy volume 0 t := hdy_int.mono_set hsub0t
          have hdiff_t : x_n n t - y t = (x₀ - y 0) + ∫ s in (0 : ℝ)..t, (v_n n s - dy s) := by
            rw [hy_rep t htT, intervalIntegral.integral_sub hv_sub hdy_sub]
            dsimp only [x_n]; abel
          have hnorm_t : ‖x_n n t - y t‖ ≤
              ‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..t, ‖v_n n s - dy s‖ := by
            rw [hdiff_t]
            exact (norm_add_le _ _).trans
              (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
          have hnorm_int : IntervalIntegrable (fun s ↦ ‖v_n n s - dy s‖) volume 0 t :=
            (hv_sub.sub hdy_sub).norm
          have hu_int : IntervalIntegrable (fun s ↦ ‖x_n n s - y s‖) volume 0 t := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
            exact (hu_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc
          have hrhs_int : IntervalIntegrable (fun s ↦ L * ‖x_n n s - y s‖ + g s + L * M * hstep n)
              volume 0 t :=
            ((hu_int.const_mul L).add (hg_int.mono_set hsub0t)).add intervalIntegrable_const
          have hae_diff : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
              ‖v_n n s - dy s‖ ≤ L * ‖x_n n s - y s‖ + g s + L * M * hstep n := by
            rw [ae_restrict_iff' measurableSet_Icc]
            have hne_end : ∀ᵐ s : ℝ, s ≠ tGrid n (k + 1) := by simp [ae_iff, measure_singleton]
            filter_upwards [hne_end] with s hsne hs
            exact hdiff_Ico s ⟨hs.1, (hs.2.trans ht.2).lt_of_ne hsne⟩
          have hint_mono := intervalIntegral.integral_mono_ae_restrict ht.1 hnorm_int hrhs_int
            hae_diff
          have hsum_eq : (∫ s in (0 : ℝ)..t, (L * ‖x_n n s - y s‖ + g s + L * M * hstep n)) =
              (∫ s in (0 : ℝ)..t, L * ‖x_n n s - y s‖) + (∫ s in (0 : ℝ)..t, g s) +
                t * (L * M * hstep n) := by
            have h1 := hu_int.const_mul L
            have h2 := hg_int.mono_set hsub0t
            rw [intervalIntegral.integral_add (h1.add h2) intervalIntegrable_const,
              intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
              sub_zero, smul_eq_mul]
          have hg_le_T : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in (0 : ℝ)..T, g s := by
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hg_int.mono_set hsub0t) (hg_int.mono_set hsubtT)
            have hnn : 0 ≤ ∫ s in t..T, g s :=
              intervalIntegral.integral_nonneg htT.2 fun _ _ ↦ Metric.infDist_nonneg
            linarith
          have ht_mul_le : t * (L * M * hstep n) ≤ L * M * T * hstep n := by
            calc t * (L * M * hstep n) ≤ T * (L * M * hstep n) :=
                  mul_le_mul_of_nonneg_right htT.2 (mul_nonneg (mul_nonneg hL hM0) (hh_pos n).le)
              _ = L * M * T * hstep n := by ring
          dsimp only [Cn]
          linarith
        have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hL_int hL_nn hle_gr
        intro t ht
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          mul_comm t L] using hgr t ht
    have hT_eq : tGrid n (n + 1) = T := by
      dsimp only [tGrid, hstep]
      push_cast
      field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    have hind_T := hind (n + 1) le_rfl
    rw [hT_eq] at hind_T
    have hmem_T : ∀ t ∈ Set.Icc 0 T, x_n n t ∈ K := fun t ht ↦ by
      have hdist : ‖x_n n t - y t‖ ≤ R := by
        calc ‖x_n n t - y t‖ ≤ Cn * Real.exp (L * t) := hind_T t ht
          _ ≤ Cn * Real.exp (L * T) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
              · exact mul_le_mul_of_nonneg_left ht.2 hL
              · have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..T, g s :=
                  intervalIntegral.integral_nonneg hT.le fun _ _ ↦ Metric.infDist_nonneg
                exact add_nonneg (add_nonneg (norm_nonneg _) hg_nn)
                  (mul_nonneg (mul_nonneg (mul_nonneg hL hM0) hT.le) (hh_pos n).le)
          _ ≤ R := hCn_exp.le
      exact hR_tube t ht (by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist)
    have hgrid_all : ∀ m ≤ n, zGrid n m ∈ K := fun m hm ↦ by
      have hm_mem := fpGrid_mem_Icc hT (hm.trans (Nat.le_succ n))
      rw [← hxn_grid n m (hm.trans (Nat.le_succ n))]
      exact hmem_T _ hm_mem
    refine ⟨hmem_T, fun s hs ↦ ?_⟩
    have hz_mem : z_pw n s ∈ K := hgrid_all (fpEulerIdx T n s) (fpEulerIdx_le T n s)
    have hv_bd : ‖v_n n s‖ ≤ M := hM (z_pw n s) hz_mem (v_n n s) (hP_mem _ _)
    refine ⟨hz_mem, hv_bd, ?_⟩
    have hsT : s ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hs
    have h_dist_lip := infDist_lipschitz_of_setValued_lipschitz hF.nonempty hLip
      hz_mem (hy_mem s hsT) (dy s) (dy s)
    have hP_eq : ‖v_n n s - dy s‖ = Metric.infDist (dy s) (F (z_pw n s)) := by
      rw [norm_sub_rev, hP_dist]
    have hinf_le : ‖v_n n s - dy s‖ ≤ g s + L * ‖z_pw n s - y s‖ := by
      rw [hP_eq]
      have := (abs_sub_le_iff.mp h_dist_lip).1
      simp only [sub_self, norm_zero, zero_add] at this
      linarith
    have hz_eq_x : z_pw n s = x_n n (tGrid n (fpEulerIdx T n s)) :=
      (hxn_grid n _ ((fpEulerIdx_le T n s).trans (Nat.le_succ n))).symm
    have hxz_norm : ‖z_pw n s - x_n n s‖ ≤ M * hstep n := by
      rw [hz_eq_x]
      exact fpGrid_step_norm_le hT hM0 n (hvn_int n) x₀ hs.1 hs.2 le_rfl fun u hu ↦
        hM (z_pw n u) (hgrid_all (fpEulerIdx T n u) (fpEulerIdx_le T n u)) (v_n n u) (hP_mem _ _)
    have htri : ‖z_pw n s - y s‖ ≤ ‖z_pw n s - x_n n s‖ + ‖x_n n s - y s‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hadd : ‖z_pw n s - y s‖ ≤ M * hstep n + ‖x_n n s - y s‖ :=
      htri.trans (add_le_add hxz_norm le_rfl)
    nlinarith [mul_le_mul_of_nonneg_left hadd hL]
  let x_s (k : ℕ) : ℝ → H := x_n (k + N₀)
  let v_s (k : ℕ) : ℝ → H := v_n (k + N₀)
  let z_s (k : ℕ) : ℝ → H := z_pw (k + N₀)
  let h_s (k : ℕ) : ℝ := hstep (k + N₀)
  have hk_all : ∀ k,
      (∀ t ∈ Set.Icc 0 T, x_s k t ∈ K) ∧
      (∀ s ∈ Set.Ico 0 T, z_s k s ∈ K ∧ ‖v_s k s‖ ≤ M ∧
        ‖v_s k s - dy s‖ ≤ L * ‖x_s k s - y s‖ + g s + L * M * h_s k) := fun k ↦
    hmain_n (k + N₀) (Nat.le_add_left N₀ k)
  have hvs_ae_M : ∀ k, ∀ᵐ s ∂μ, ‖v_s k s‖ ≤ M := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_right_fp T] with s hs hsT
    exact ((hk_all k).2 s ⟨hs.1, hs.2.lt_of_ne hsT⟩).2.1
  let xext (k : ℕ) (t : ℝ) : H := x_s k (min t T)
  have hxext_mem : ∀ k, ∀ t ≥ (0 : ℝ), xext k t ∈ K := fun k t ht ↦
    (hk_all k).1 (min t T) ⟨le_min ht hT.le, min_le_right _ _⟩
  have hx_lip_k : ∀ k, LipschitzOnWith Mnn (x_s k) (Set.Icc 0 T) := fun k ↦
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hvn_int (k + N₀))
      (fun t _ ↦ by simp [x_s, x_n]) (hvs_ae_M k)
  have hxext_lip : ∀ k, LipschitzOnWith Mnn (xext k) (Set.Ici 0) := fun k ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hx_lip_k k))
      (min a T) ⟨le_min ha hT.le, min_le_right _ _⟩ (min b T) ⟨le_min hb hT.le, min_le_right _ _⟩
    exact h1.trans (mul_le_mul_of_nonneg_left (dist_min_le_dist a b T) hM0)
  obtain ⟨φ, x, hφ_mono, hx_mem_Ici, hx_lip_Ici, hunif_Ici⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK hxext_mem hxext_lip
  have hunif : TendstoUniformlyOn (fun k ↦ x_s (φ k)) x atTop (Set.Icc 0 T) :=
    (hunif_Ici T hT.le).congr (Eventually.of_forall fun k t ht ↦ by simp [xext, min_eq_left ht.2])
  have hx_mem_T : ∀ t ∈ Set.Icc 0 T, x t ∈ K := fun t ht ↦ hx_mem_Ici t ht.1
  have hx_lip_T : LipschitzOnWith Mnn x (Set.Icc 0 T) := hx_lip_Ici.mono fun _ ht ↦ ht.1
  have hx0 : x 0 = x₀ := by
    refine tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr hT.le)) ?_
    simpa only [show ∀ k, x_s (φ k) 0 = x₀ from fun _ ↦ by simp [x_s, x_n]]
      using tendsto_const_nhds
  obtain ⟨dx, hdx_int, hx_rep, hae_dx⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hT.le hx_lip_T
  rw [hx0] at hx_rep
  have hx_rep_all : ∀ t ∈ Set.Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, dx s := fun t ht ↦ by
    rw [hx0]; exact hx_rep t ht
  have hh_lim_φ : Tendsto (fun k ↦ h_s (φ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k + N₀ : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_atTop_add_const_right atTop (N₀ : ℝ)
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
    simpa only [h_s, hstep, div_eq_mul_inv, Nat.cast_add, mul_zero] using hinv.const_mul T
  have hgrid_φ : ∀ k, ∀ s ∈ Set.Ico 0 T,
      dist (z_s (φ k) s) (x_s (φ k) s) ≤ M * h_s (φ k) := fun k s hs ↦ by
    set n := φ k + N₀
    have hz_eq_x : z_s (φ k) s = x_s (φ k) (tGrid n (fpEulerIdx T n s)) :=
      (hxn_grid n _ ((fpEulerIdx_le T n s).trans (Nat.le_succ n))).symm
    rw [dist_eq_norm, hz_eq_x]
    exact fpGrid_step_norm_le hT hM0 n (hvn_int n) x₀ hs.1 hs.2 le_rfl fun u hu ↦
      ((hk_all (φ k)).2 u hu).2.1
  have hae_inc : ∀ᵐ t ∂μ, dx t ∈ F (x t) := by
    filter_upwards [hae_dx, ae_restrict_mem measurableSet_Icc, ae_ne_right_fp T]
      with t ⟨hdt, _⟩ ht htT
    exact deriv_mem_marchaud_of_euler_proj hF hT hM0 (fun k ↦ hvn_int (φ k + N₀))
      (fun k s _ ↦ by simp [x_s, x_n]) (fun k s _ ↦ hP_mem _ _) hgrid_φ hh_lim_φ hunif
      hx_lip_T ht htT hdt
  obtain ⟨ψ, hv_memLp, hdx_memLp, hψ_mono, hw_weak⟩ :=
    exists_subseq_tendstoUniformlyOn_weak_L2 hT hM0 hunif (fun k ↦ hvn_int (φ k + N₀))
      (fun k t _ ↦ by simp [x_s, x_n]) (fun k ↦ hvs_ae_M (φ k)) hdx_int hx_rep_all
  have hvel_eps : ∀ ε > (0 : ℝ), ∀ᵐ t ∂μ, ‖dx t - dy t‖ ≤ L * ‖x t - y t‖ + g t + ε := by
    intro ε hε
    let Sε : Set (Lp H 2 μ) :=
      {w | ∀ᵐ s ∂μ, ‖(w : ℝ → H) s - dy s‖ ≤ L * ‖x s - y s‖ + g s + ε}
    have hS_conv : Convex ℝ Sε := by
      intro u₁ hu₁ u₂ hu₂ a₁ a₂ ha₁ ha₂ ha12
      change ∀ᵐ s ∂μ, ‖((a₁ • u₁ + a₂ • u₂ : Lp H 2 μ) : ℝ → H) s - dy s‖ ≤
        L * ‖x s - y s‖ + g s + ε
      filter_upwards [Lp.coeFn_add (a₁ • u₁) (a₂ • u₂), Lp.coeFn_smul a₁ u₁,
        Lp.coeFn_smul a₂ u₂, hu₁, hu₂] with s hadd hs1 hs2 h1 h2
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply]
      have heq : a₁ • (u₁ : ℝ → H) s + a₂ • (u₂ : ℝ → H) s - dy s =
          a₁ • ((u₁ : ℝ → H) s - dy s) + a₂ • ((u₂ : ℝ → H) s - dy s) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, ha12, one_smul]
      rw [heq]
      calc ‖a₁ • ((u₁ : ℝ → H) s - dy s) + a₂ • ((u₂ : ℝ → H) s - dy s)‖
          ≤ ‖a₁ • ((u₁ : ℝ → H) s - dy s)‖ + ‖a₂ • ((u₂ : ℝ → H) s - dy s)‖ := norm_add_le _ _
        _ = a₁ * ‖(u₁ : ℝ → H) s - dy s‖ + a₂ * ‖(u₂ : ℝ → H) s - dy s‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂]
        _ ≤ (a₁ + a₂) * (L * ‖x s - y s‖ + g s + ε) := by
            nlinarith
        _ = L * ‖x s - y s‖ + g s + ε := by rw [ha12, one_mul]
    have hS_cl : IsClosed Sε := by
      rw [← isSeqClosed_iff_isClosed]
      intro u_seq u hu_mem hu_tend
      obtain ⟨ns, _, hns_ae⟩ :=
        (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hu_tend).exists_seq_tendsto_ae
      filter_upwards [hns_ae, ae_all_iff.mpr fun j ↦ hu_mem (ns j)] with s hst hbd
      exact le_of_tendsto (hst.sub tendsto_const_nhds).norm (Eventually.of_forall hbd)
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif
      ((ε / 2) / (L + 1)) (by positivity))
    have hMh_lim : Tendsto (fun k ↦ L * M * h_s (φ k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hh_lim_φ.const_mul (L * M)
    obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hMh_lim.eventually (gt_mem_nhds (half_pos hε)))
    set J := max J₁ J₂
    have hshift_mem : ∀ j : ℕ, (hv_memLp (ψ (j + J))).toLp (v_s (φ (ψ (j + J)))) ∈ Sε := fun j ↦ by
      set k := ψ (j + J)
      have hk_ge : J ≤ k := (Nat.le_add_left J j).trans (hψ_mono.id_le (j + J))
      filter_upwards [(hv_memLp k).coeFn_toLp, ae_restrict_mem measurableSet_Icc,
        ae_ne_right_fp T] with s hvs hs hsT
      rw [hvs]
      have h1 := ((hk_all (φ k)).2 s ⟨hs.1, hs.2.lt_of_ne hsT⟩).2.2
      have hdist_x : ‖x_s (φ k) s - x s‖ < (ε / 2) / (L + 1) := by
        rw [← dist_eq_norm, dist_comm]; exact hJ₁ k ((le_max_left J₁ J₂).trans hk_ge) s hs
      have hLx : L * ‖x_s (φ k) s - x s‖ < ε / 2 := by
        have hpos : 0 < L + 1 := by positivity
        calc L * ‖x_s (φ k) s - x s‖ ≤ (L + 1) * ‖x_s (φ k) s - x s‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (L + 1) * ((ε / 2) / (L + 1)) := mul_lt_mul_of_pos_left hdist_x hpos
          _ = ε / 2 := by field_simp [hpos.ne']
      have htri_xy : ‖x_s (φ k) s - y s‖ ≤ ‖x_s (φ k) s - x s‖ + ‖x s - y s‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hMh_lt : L * M * h_s (φ k) < ε / 2 := hJ₂ k ((le_max_right J₁ J₂).trans hk_ge)
      nlinarith [mul_le_mul_of_nonneg_left htri_xy hL]
    have hdx_in : hdx_memLp.toLp dx ∈ Sε :=
      TauCeti.isSeqClosed_toWeakSpace_image_iff.mp
        (hS_conv.isClosed_toWeakSpace_image ℝ hS_cl).isSeqClosed hshift_mem
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
          (hw_weak f).comp (tendsto_add_atTop_nat J))
    filter_upwards [hdx_in, hdx_memLp.coeFn_toLp] with s hs hcoe
    rwa [← hcoe]
  have hae_vel : ∀ᵐ t ∂μ, ‖dx t - dy t‖ ≤ L * ‖x t - y t‖ + g t := by
    have hseq := ae_all_iff.mpr fun m : ℕ ↦ hvel_eps (1 / ((m : ℝ) + 1)) (by positivity)
    filter_upwards [hseq] with t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact (ht m).trans (by linarith)
  have hdist_final : ∀ t₀ ∈ Set.Icc 0 T,
      ‖x t₀ - y t₀‖ ≤ Real.exp (L * t₀) * (‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..t₀, g s) := by
    intro t₀ ht₀
    let C₀ : ℝ := ‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..t₀, g s
    have hsub0 : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₀.2
    have hx_cont0 : ContinuousOn x (Set.Icc 0 t₀) := hx_lip_T.continuousOn.mono hsub0
    have hu_cont0 : ContinuousOn (fun t ↦ ‖x t - y t‖) (Set.Icc 0 t₀) :=
      (hx_cont0.sub (hy_cont.mono hsub0)).norm
    have hL_int0 : IntegrableOn (fun _ : ℝ ↦ L) (Set.Icc 0 t₀) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hL_nn0 : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 t₀)), 0 ≤ L := Eventually.of_forall fun _ ↦ hL
    have hle0 : ∀ t ∈ Set.Icc 0 t₀,
        ‖x t - y t‖ ≤ C₀ + ∫ s in (0 : ℝ)..t, L * ‖x s - y s‖ := by
      intro t ht
      have htT : t ∈ Set.Icc 0 T := hsub0 ht
      have hsub0t : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right htT.2
      have hsubtt0 : Set.uIcc t t₀ ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le ht.2, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc htT.1 ht₀.2
      have hdx_sub : IntervalIntegrable dx volume 0 t := hdx_int.mono_set hsub0t
      have hdy_sub : IntervalIntegrable dy volume 0 t := hdy_int.mono_set hsub0t
      have hdiff_t : x t - y t = (x₀ - y 0) + ∫ s in (0 : ℝ)..t, (dx s - dy s) := by
        rw [hx_rep t htT, hy_rep t htT, intervalIntegral.integral_sub hdx_sub hdy_sub]
        abel
      have hnorm_t : ‖x t - y t‖ ≤ ‖x₀ - y 0‖ + ∫ s in (0 : ℝ)..t, ‖dx s - dy s‖ := by
        rw [hdiff_t]
        exact (norm_add_le _ _).trans
          (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
      have hnorm_int : IntervalIntegrable (fun s ↦ ‖dx s - dy s‖) volume 0 t :=
        (hdx_sub.sub hdy_sub).norm
      have hu_int : IntervalIntegrable (fun s ↦ ‖x s - y s‖) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        exact (hu_cont0.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc
      have hrhs_int : IntervalIntegrable (fun s ↦ L * ‖x s - y s‖ + g s) volume 0 t :=
        (hu_int.const_mul L).add (hg_int.mono_set hsub0t)
      have hae_res : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
          ‖dx s - dy s‖ ≤ L * ‖x s - y s‖ + g s := by
        rw [ae_restrict_iff' measurableSet_Icc] at hae_vel ⊢
        filter_upwards [hae_vel] with s hs hsmem
        exact hs ⟨hsmem.1, hsmem.2.trans htT.2⟩
      have hint_mono := intervalIntegral.integral_mono_ae_restrict ht.1 hnorm_int hrhs_int hae_res
      rw [intervalIntegral.integral_add (hu_int.const_mul L) (hg_int.mono_set hsub0t)] at hint_mono
      have hg_le_t₀ : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in (0 : ℝ)..t₀, g s := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hg_int.mono_set hsub0t) (hg_int.mono_set hsubtt0)
        have hnn : 0 ≤ ∫ s in t..t₀, g s :=
          intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ Metric.infDist_nonneg
        linarith
      dsimp only [C₀]
      linarith
    have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont0 hL_int0 hL_nn0 hle0 t₀
      ⟨ht₀.1, le_rfl⟩
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hgr
    simpa only [mul_comm C₀, mul_comm t₀ L] using hgr
  exact ⟨x, dx, hx0, hdx_int, hx_rep_all, hx_mem_T, hae_inc, hdist_final, hae_vel⟩

end FilippovPerturbation

/-! ## 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active nontrivial witness for `ODE.exists_isNonautDiffInclusionSolOn_dist_le` with positive
Lipschitz constant `L = 1`, nonzero initial offset `x₀ ≠ y 0`, and positive pseudo-trajectory
defect `infDist (dy s) (F (y s)) > 0`. -/
theorem exists_filippovPerturbation_witness :
    ∃ x dx : ℝ → ℝ,
      x 0 = (1 / 4 : ℝ) ∧
      IntervalIntegrable dx volume 0 (1 / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), x t = x 0 + ∫ s in (0 : ℝ)..t, dx s) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (1 / 2))),
        dx t ∈ Set.Icc (x t - 1 / 2) (x t + 1 / 2)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖x t - 2 * t‖ ≤ Real.exp t * (1 / 4 + ∫ s in (0 : ℝ)..t,
          Metric.infDist (2 : ℝ) (Set.Icc (2 * s - 1 / 2) (2 * s + 1 / 2)))) := by
  let F : ℝ → Set ℝ := fun x ↦ Set.Icc (x - 1 / 2) (x + 1 / 2)
  have hF : IsMarchaudMap F := by
    refine ⟨fun x ↦ ⟨x, by simp [F]⟩, fun x ↦ convex_Icc _ _, ?_, ?_⟩
    · have heq : {p : ℝ × ℝ | p.2 ∈ F p.1} =
          {p : ℝ × ℝ | p.1 - 1 / 2 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1 + 1 / 2} := by
        ext p; simp [F]
      rw [hasClosedGraphSetValued_iff, heq]
      exact (isClosed_le (continuous_fst.sub continuous_const) continuous_snd).inter
        (isClosed_le continuous_snd (continuous_fst.add continuous_const))
    · intro x
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, |x| + 3 / 2, fun y hy v hv ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [Real.norm_eq_abs, abs_le]
      rcases hv with ⟨hv1, hv2⟩
      constructor <;> linarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2, neg_abs_le x, le_abs_self x]
  let K : Set ℝ := Set.Icc (-10) 11
  have hK : IsCompact K := isCompact_Icc
  have hLip : ∀ x ∈ K, ∀ z ∈ K, ∀ v ∈ F x, ∃ w ∈ F z, ‖v - w‖ ≤ 1 * ‖x - z‖ := by
    intro x _ z _ v hv
    refine ⟨v - x + z, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have harith : v - (v - x + z) = x - z := by ring
    rw [harith]
  have hR_tube : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), Metric.closedBall (2 * t) 10 ⊆ K :=
    fun t ht u hu ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq] at hu
      exact ⟨by linarith [(abs_le.mp hu).1, ht.1], by linarith [(abs_le.mp hu).2, ht.2]⟩
  have hbound : Real.exp (1 * (1 / 2)) * ((1 / 4 : ℝ) +
      ∫ s in (0 : ℝ)..(1 / 2), Metric.infDist (2 : ℝ) (F (2 * s))) < 10 := by
    have hinf : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), Metric.infDist (2 : ℝ) (F (2 * s)) ≤ 2 :=
      fun s hs ↦ by
        have hmem : 2 * s ∈ F (2 * s) := ⟨by linarith, by linarith⟩
        calc Metric.infDist (2 : ℝ) (F (2 * s)) ≤ dist (2 : ℝ) (2 * s) :=
              Metric.infDist_le_dist_of_mem hmem
          _ ≤ 2 := by rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
    have hint_le : ∫ s in (0 : ℝ)..(1 / 2), Metric.infDist (2 : ℝ) (F (2 * s)) ≤ 1 := by
      have hint1 : IntervalIntegrable (fun s ↦ Metric.infDist (2 : ℝ) (F (2 * s)))
          volume 0 (1 / 2) := by
        have hF_eq : ∀ z, Metric.infDist (2 : ℝ) (F z) = max 0 (|(2 : ℝ) - z| - 1 / 2) :=
          fun z ↦ by
            by_cases hmem : (2 : ℝ) ∈ F z
            · rw [Metric.infDist_zero_of_mem hmem, eq_comm, max_eq_left_iff]
              rw [sub_nonpos, abs_le]; constructor <;> linarith [hmem.1, hmem.2]
            · rcases lt_or_ge (2 : ℝ) (z - 1 / 2) with hlt | hge
              · have hval : Metric.infDist (2 : ℝ) (F z) = (z - 1 / 2) - 2 := by
                  refine le_antisymm ?_ ?_
                  · have hle := Metric.infDist_le_dist_of_mem (s := F z) (x := (2 : ℝ))
                      (y := z - 1 / 2) ⟨le_rfl, by linarith⟩
                    rw [Real.dist_eq, abs_of_neg (by linarith : 2 - (z - 1 / 2) < 0)] at hle
                    linarith
                  · refine (Metric.le_infDist ⟨z, by simp [F]⟩).mpr fun w hw ↦ ?_
                    rw [Real.dist_eq, abs_of_neg (by linarith [hw.1, hlt])]; linarith [hw.1]
                rw [hval, abs_of_neg (by linarith : 2 - z < 0), eq_comm, max_eq_right (by linarith)]
                ring
              · have hgt : z + 1 / 2 < 2 := by
                  by_contra hle; exact hmem ⟨hge, le_of_not_gt hle⟩
                have hval : Metric.infDist (2 : ℝ) (F z) = 2 - (z + 1 / 2) := by
                  refine le_antisymm ?_ ?_
                  · have hle := Metric.infDist_le_dist_of_mem (s := F z) (x := (2 : ℝ))
                      (y := z + 1 / 2) ⟨by linarith, le_rfl⟩
                    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ 2 - (z + 1 / 2))] at hle
                    linarith
                  · refine (Metric.le_infDist ⟨z, by simp [F]⟩).mpr fun w hw ↦ ?_
                    rw [Real.dist_eq, abs_of_nonneg (by linarith [hw.2, hgt])]; linarith [hw.2]
                rw [hval, abs_of_nonneg (by linarith : 0 ≤ 2 - z), eq_comm,
                  max_eq_right (by linarith)]
                ring
        have hfun : (fun s : ℝ ↦ Metric.infDist (2 : ℝ) (F (2 * s))) =
            fun s ↦ max 0 (|(2 : ℝ) - 2 * s| - 1 / 2) := funext fun s ↦ hF_eq (2 * s)
        rw [hfun]
        exact (continuous_const.max (((continuous_const.sub
          (continuous_const.mul continuous_id)).abs).sub
            continuous_const)).intervalIntegrable 0 (1 / 2)
      have hint_c : (∫ _s in (0 : ℝ)..(1 / 2), (2 : ℝ)) = 1 := by simp
      exact (intervalIntegral.integral_mono_on (by norm_num) hint1 intervalIntegrable_const
        hinf).trans_eq hint_c
    have hexp : Real.exp (1 * (1 / 2)) < 2 := by
      have h1 := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 3) (by positivity)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
      norm_num [Nat.factorial] at h1
      linarith [(abs_le.mp h1).2]
    nlinarith [Real.exp_pos (1 * (1 / 2))]
  obtain ⟨x, dx, hx0, hdx_int, hx_rep, _, hae_F, hdist, _⟩ :=
    exists_isNonautDiffInclusionSolOn_dist_le hF hK zero_le_one hLip
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 10)
      (y := fun t ↦ 2 * t) (dy := fun _ ↦ (2 : ℝ))
      intervalIntegrable_const (fun t _ ↦ by simp [smul_eq_mul]; ring) hR_tube
      (x₀ := (1 / 4 : ℝ)) (by
        simpa only [mul_zero, sub_zero, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using hbound)
  refine ⟨x, dx, hx0, hdx_int, hx_rep, hae_F, fun t ht ↦ ?_⟩
  simpa [hx0, one_mul, F] using hdist t ht

/-- Sharpness of the Grönwall factor `exp (L * T)` in
`ODE.exists_isNonautDiffInclusionSolOn_dist_le`: for `F(x) = {L * x}`, `y ≡ 0`, and `x₀ > 0`, any
solution achieves equality `‖x T - 0‖ = exp (L * T) * ‖x₀ - 0‖`. -/
theorem exists_filippovPerturbation_sharpness {L T x₀ : ℝ} (hx₀ : 0 < x₀) :
    let x : ℝ → ℝ := fun t ↦ x₀ * Real.exp (L * t)
    x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (L * x t) t) ∧
      ‖x T - 0‖ = Real.exp (L * T) * (‖x₀ - 0‖ + ∫ _s in (0 : ℝ)..T, Metric.infDist (0 : ℝ) {0}) :=
  by
  intro x
  refine ⟨by simp [x], fun t _ ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun u : ℝ ↦ L * u) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    exact (hlin.exp.const_mul x₀).congr_deriv (by dsimp [x]; ring)
  · simp only [sub_zero, Metric.infDist_zero_of_mem (Set.mem_singleton (0 : ℝ)),
      intervalIntegral.integral_zero, add_zero, x, Real.norm_eq_abs,
      abs_of_pos (mul_pos hx₀ (Real.exp_pos _)), abs_of_pos hx₀]
    ring

end Witnesses

end ODE
