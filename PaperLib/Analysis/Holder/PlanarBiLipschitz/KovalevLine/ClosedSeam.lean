/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Quantitative derivative gluing across a closed seam

Only the first and last intersections of a segment with the closed seam are needed. No
finite-crossing or rectifiability assumption is required.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Metric
open scoped NNReal

namespace PaperLib.EuclideanSpace.KovalevLine

/-- Extend the derivative bound on an open interval across its two endpoints. -/
private lemma off_closed_interval_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {S : Set ℝ} {K : ℝ≥0} (hF : Continuous F)
    (hD : ∀ t ∉ S, DifferentiableAt ℝ F t ∧ ‖deriv F t‖₊ ≤ K)
    (p q : ℝ) (hpq : p ≤ q) (hdisj : ∀ t ∈ Ioo p q, t ∉ S) :
    dist (F p) (F q) ≤ (K : ℝ) * (q - p) := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  have hLip : LipschitzOnWith K F (Ioo p q) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun t ht ↦ (hD t (hdisj t ht)).1)
      (fun t ht ↦ (hD t (hdisj t ht)).2) (convex_Ioo p q)
  have hLip' := LipschitzOnWith.closure hF.continuousOn hLip
  rw [closure_Ioo hlt.ne] at hLip'
  have h := hLip'.dist_le_mul p (left_mem_Icc.mpr hpq) q (right_mem_Icc.mpr hpq)
  simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub] using h

private theorem lipschitzWith_of_deriv_bound_off_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {S : Set ℝ} {K : ℝ≥0}
    (hF : Continuous F) (hS : IsClosed S)
    (hSbound : LipschitzOnWith K F S)
    (hD : ∀ t ∉ S, DifferentiableAt ℝ F t ∧ ‖deriv F t‖₊ ≤ K) :
    LipschitzWith K F := by
  have intervalBound := off_closed_interval_dist_le hF hD
  apply LipschitzWith.of_dist_le_mul
  intro a b
  wlog hab : a ≤ b generalizing a b with ih
  · rw [dist_comm (F a) (F b), dist_comm a b]
    exact ih b a (le_of_not_ge hab)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  let A := Icc a b ∩ S
  by_cases hA : A.Nonempty
  · have hc : IsCompact A := isCompact_Icc.inter_right hS
    obtain ⟨p, hp⟩ := hc.exists_isLeast hA
    obtain ⟨q, hq⟩ := hc.exists_isGreatest hA
    have hpI : p ∈ Icc a b := hp.1.1
    have hqI : q ∈ Icc a b := hq.1.1
    have hap : a ≤ p := hpI.1
    have hpb : p ≤ b := hpI.2
    have haq : a ≤ q := hqI.1
    have hqb : q ≤ b := hqI.2
    have hpq : p ≤ q := hp.2 hq.1
    have hleft : dist (F a) (F p) ≤ (K : ℝ) * (p - a) := by
      apply intervalBound a p hap
      intro t ht hts
      have htA : t ∈ A := ⟨⟨ht.1.le, ht.2.le.trans hpb⟩, hts⟩
      exact (not_le_of_gt ht.2) (hp.2 htA)
    have hright : dist (F q) (F b) ≤ (K : ℝ) * (b - q) := by
      apply intervalBound q b hqb
      intro t ht hts
      have htA : t ∈ A := ⟨⟨haq.trans ht.1.le, ht.2.le⟩, hts⟩
      exact (not_le_of_gt ht.1) (hq.2 htA)
    have hmiddle := hSbound.dist_le_mul p hp.1.2 q hq.1.2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub] at hmiddle
    calc
      dist (F a) (F b) ≤ dist (F a) (F p) + dist (F p) (F b) := dist_triangle _ _ _
      _ ≤ dist (F a) (F p) + (dist (F p) (F q) + dist (F q) (F b)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
      _ ≤ (K : ℝ) * (p - a) + ((K : ℝ) * (q - p) + (K : ℝ) * (b - q)) :=
        add_le_add hleft (add_le_add hmiddle hright)
      _ = (K : ℝ) * (b - a) := by ring
  · apply intervalBound a b hab
    intro t ht hts
    exact hA ⟨t, ⟨⟨ht.1.le, ht.2.le⟩, hts⟩⟩

/-- Norm-bounded differentiability away from a closed set, with the same
Lipschitz bound on the set itself, implies the global bound. -/
theorem lipschitzWith_of_fderiv_bound_off_closed
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {K : ℝ≥0}
    (hf : Continuous f) (hS : IsClosed S)
    (hSbound : LipschitzOnWith K f S)
    (hD : ∀ x ∉ S, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖₊ ≤ K) :
    LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hγd (t : ℝ) : HasDerivAt γ (y - x) t := by
    simpa [γ] using (((hasDerivAt_id t).smul_const (y - x)).const_add x)
  have hγdist (t u : ℝ) : dist (γ t) (γ u) = dist t u * dist x y := by
    have hsub : γ t - γ u = (t - u) • (y - x) := by
      dsimp [γ]
      module
    calc
      dist (γ t) (γ u) = ‖γ t - γ u‖ := dist_eq_norm _ _
      _ = ‖t - u‖ * ‖y - x‖ := by rw [hsub, norm_smul]
      _ = dist t u * dist x y := by
        rw [dist_eq_norm t u, dist_comm x y, dist_eq_norm y x]
  let A := γ ⁻¹' S
  let K' : ℝ≥0 := K * ‖y - x‖₊
  have hA : IsClosed A := hS.preimage hγ
  have hAlip : LipschitzOnWith K' (f ∘ γ) A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    have h := hSbound.dist_le_mul (γ t) ht (γ u) hu
    change dist (f (γ t)) (f (γ u)) ≤ (K' : ℝ) * dist t u
    rw [hγdist] at h
    simpa only [K', NNReal.coe_mul, coe_nnNorm, ← dist_eq_norm, dist_comm y x, mul_assoc] using
      (show dist (f (γ t)) (f (γ u)) ≤ (K : ℝ) * (dist x y * dist t u) by
        rw [mul_comm (dist x y) (dist t u)]
        exact h)
  have hD' (t : ℝ) (ht : t ∉ A) :
      DifferentiableAt ℝ (f ∘ γ) t ∧ ‖deriv (f ∘ γ) t‖₊ ≤ K' := by
    have ht' : γ t ∉ S := ht
    have hd := (hD _ ht').1.hasFDerivAt.comp_hasDerivAt t (hγd t)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact ((fderiv ℝ f (γ t)).le_opNNNorm _).trans
      (mul_le_mul_of_nonneg_right (hD _ ht').2 (by positivity))
  have hLip := lipschitzWith_of_deriv_bound_off_closed (hf.comp hγ) hA hAlip hD'
  have h01 := hLip.dist_le_mul (0 : ℝ) 1
  simpa [γ, K', ← dist_eq_norm, dist_comm y x] using h01

end PaperLib.EuclideanSpace.KovalevLine
